use crate::reader::{OleanError, OleanReader, RawModule};
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::process::Command;

/// Fast zero-subprocess discovery of Lean search roots:
/// 1. `$LEAN_PATH`
/// 2. `$ELAN_HOME/settings.toml` (or `~/.elan/settings.toml`) `default_toolchain` -> `lib/lean` (~0.05 ms!)
/// 3. Fallback to `lean --print-prefix` ONLY if elan settings didn't locate a toolchain.
pub fn default_lean_search_paths() -> Vec<PathBuf> {
    let mut paths = Vec::new();
    if let Ok(lp) = std::env::var("LEAN_PATH") {
        for p in std::env::split_paths(&lp) {
            if p.exists() && !paths.contains(&p) {
                paths.push(p);
            }
        }
    }
    if let Some(lib) = elan_default_lib_dir() {
        if lib.exists() && !paths.contains(&lib) {
            paths.push(lib);
        }
        return paths;
    }
    if let Ok(out) = Command::new("lean").arg("--print-prefix").output() {
        if out.status.success() {
            let prefix = String::from_utf8_lossy(&out.stdout).trim().to_string();
            let lib = PathBuf::from(prefix).join("lib").join("lean");
            if lib.exists() && !paths.contains(&lib) {
                paths.push(lib);
            }
        }
    }
    paths
}

fn elan_default_lib_dir() -> Option<PathBuf> {
    let elan_home = std::env::var_os("ELAN_HOME")
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".elan")))?;
    let toolchains = elan_home.join("toolchains");
    if let Ok(settings) = std::fs::read_to_string(elan_home.join("settings.toml")) {
        for line in settings.lines() {
            let trimmed = line.trim();
            if let Some(rest) = trimmed.strip_prefix("default_toolchain") {
                if let Some(eq) = rest.trim().strip_prefix('=') {
                    let val = eq.trim().trim_matches('"');
                    let dir_name = val.replace('/', "--").replace(':', "---");
                    let lib = toolchains.join(dir_name).join("lib").join("lean");
                    if lib.exists() {
                        return Some(lib);
                    }
                }
            }
        }
    }
    // Channel alias (e.g. "stable"): pick the lexicographically newest installed toolchain directly (~0.05 ms, no subprocess!).
    let mut best: Option<PathBuf> = None;
    if let Ok(entries) = std::fs::read_dir(&toolchains) {
        for ent in entries.flatten() {
            let lib = ent.path().join("lib").join("lean");
            if lib.exists() {
                if best.as_ref().is_none_or(|b| lib > *b) {
                    best = Some(lib);
                }
            }
        }
    }
    best
}

#[derive(Debug, Clone)]
pub struct LoadedModule {
    pub module_name: String,
    pub path: PathBuf,
    pub public: RawModule,
    pub private: Option<RawModule>,
}

/// Resolves and loads Lean 4.36 `.olean` + `.olean.private` module graphs in topological order.
pub struct ModuleLoader {
    search_paths: Vec<PathBuf>,
}

impl ModuleLoader {
    pub fn new(search_paths: Vec<PathBuf>) -> Self {
        Self { search_paths }
    }

    pub fn load_single(&self, olean_path: &Path) -> Result<LoadedModule, OleanError> {
        let bytes = crate::mmap::read_file(olean_path)
            .map_err(|e| OleanError::Io(format!("{}: {e}", olean_path.display())))?;
        let public = OleanReader::parse_module(&bytes)?;

        // Check for sibling `.olean.server` (only needed as pointer parent for `.olean.private`)
        // and `.olean.private` (Lean 4.36 module system layered compacted regions).
        let priv_path = PathBuf::from(format!("{}.private", olean_path.display()));
        let private = if priv_path.exists() {
            let pbytes = crate::mmap::read_file(&priv_path)
                .map_err(|e| OleanError::Io(format!("{}: {e}", priv_path.display())))?;
            let srv_path = PathBuf::from(format!("{}.server", olean_path.display()));
            let srv_bytes = if srv_path.exists() {
                Some(
                    crate::mmap::read_file(&srv_path)
                        .map_err(|e| OleanError::Io(format!("{}: {e}", srv_path.display())))?,
                )
            } else {
                None
            };
            let mut parents: Vec<&[u8]> = vec![&bytes];
            if let Some(ref sb) = srv_bytes {
                parents.push(sb);
            }
            Some(OleanReader::parse_module_with_parents(&pbytes, &parents)?)
        } else {
            None
        };

        let module_name = olean_path
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("<module>")
            .to_string();

        Ok(LoadedModule {
            module_name,
            path: olean_path.to_path_buf(),
            public,
            private,
        })
    }

    fn resolve_module_path(&self, mod_name: &str) -> Option<PathBuf> {
        let mut rel = PathBuf::new();
        for seg in mod_name.split('.') {
            rel.push(seg);
        }
        rel.set_extension("olean");
        for root in &self.search_paths {
            let candidate = root.join(&rel);
            if candidate.exists() {
                return Some(candidate);
            }
        }
        None
    }

    /// Load `entry_olean` and all transitively imported `.olean` (+ `.olean.private`) modules
    /// in dependency-first topological order.
    pub fn load_with_imports(&self, entry_olean: &Path) -> Result<Vec<LoadedModule>, OleanError> {
        let mut visited: HashSet<PathBuf> = HashSet::new();
        let mut visiting: HashSet<PathBuf> = HashSet::new();
        let mut cache: HashMap<PathBuf, LoadedModule> = HashMap::new();
        let mut order: Vec<PathBuf> = Vec::new();

        fn dfs(
            loader: &ModuleLoader,
            path: &Path,
            visited: &mut HashSet<PathBuf>,
            visiting: &mut HashSet<PathBuf>,
            cache: &mut HashMap<PathBuf, LoadedModule>,
            order: &mut Vec<PathBuf>,
        ) -> Result<(), OleanError> {
            let canon = std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
            if visited.contains(&canon) || visiting.contains(&canon) {
                return Ok(());
            }
            visiting.insert(canon.clone());
            let loaded = loader.load_single(&canon)?;
            // Gather imports from both public and private parts.
            let mut imp_names = Vec::new();
            for imp in &loaded.public.imports {
                imp_names.push(loaded.public.format_name(imp.module));
            }
            if let Some(ref priv_mod) = loaded.private {
                for imp in &priv_mod.imports {
                    imp_names.push(priv_mod.format_name(imp.module));
                }
            }
            cache.insert(canon.clone(), loaded);
            for name in imp_names {
                if let Some(dep_path) = loader.resolve_module_path(&name) {
                    dfs(loader, &dep_path, visited, visiting, cache, order)?;
                }
            }
            visiting.remove(&canon);
            visited.insert(canon.clone());
            order.push(canon);
            Ok(())
        }

        dfs(
            self,
            entry_olean,
            &mut visited,
            &mut visiting,
            &mut cache,
            &mut order,
        )?;
        Ok(order
            .into_iter()
            .filter_map(|p| cache.remove(&p))
            .collect())
    }
}
