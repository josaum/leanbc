use arrow_array::{BooleanArray, StringArray, UInt32Array};
use arrow_ipc::reader::StreamReader;
use std::{env, fs, process::Command};

const PROGRAM: &str = env!("CARGO_BIN_EXE_leanbc-arrow");

#[test]
fn failed_verification_leaves_no_receipt() {
    let result = Command::new(PROGRAM).arg("absent.olean").output().unwrap();
    assert!(!result.status.success());
    assert!(result.stdout.is_empty());
}

#[test]
#[ignore = "requires Lean 4 on PATH"]
fn reports_entry_only_with_transitive_taint_and_multiple_batches() {
    let dir = env::temp_dir().join(format!("leanbc-arrow-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let mut source = String::from(
        "prelude\nimport Init.Prelude\naxiom externalProof : Eq 2 3\n\
        theorem usesExternal : Eq 2 3 := externalProof\n\
        theorem viaTheorem : Eq 2 3 := usesExternal\n\
        theorem unfinished : Eq 2 3 := sorryAx (Eq 2 3) true\n",
    );
    for i in 0..260 {
        source.push_str(&format!("theorem valid{i} : Eq {i} {i} := rfl\n"));
    }
    fs::write(dir.join("Example.lean"), source).unwrap();
    assert!(
        Command::new("lean")
            .current_dir(&dir)
            .args(["-j1", "-o", "Example.olean", "Example.lean"])
            .status()
            .unwrap()
            .success()
    );
    let prefix = Command::new("lean").arg("--print-prefix").output().unwrap();
    let lib = format!(
        "{}/lib/lean",
        String::from_utf8(prefix.stdout).unwrap().trim()
    );
    let result = Command::new(PROGRAM)
        .arg(dir.join("Example.olean"))
        .arg(lib)
        .output()
        .unwrap();
    fs::remove_dir_all(&dir).unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let reader = StreamReader::try_new(result.stdout.as_slice(), None).unwrap();
    assert_eq!(
        reader.schema().metadata()["leanbc.format"],
        "entry-digests-v1"
    );
    let mut count = 0;
    let mut tainted = false;
    let mut admitted = false;
    for batch in reader {
        let b = batch.unwrap();
        assert!(b.num_rows() <= 256);
        let names = b.column(1).as_any().downcast_ref::<StringArray>().unwrap();
        let nodes = b.column(3).as_any().downcast_ref::<UInt32Array>().unwrap();
        let flag = |j: usize, i| {
            b.column(j)
                .as_any()
                .downcast_ref::<BooleanArray>()
                .unwrap()
                .value(i)
        };
        for i in 0..b.num_rows() {
            match names.value(i) {
                "viaTheorem" => tainted = flag(6, i),
                "unfinished" => admitted = flag(7, i),
                name if name.starts_with("valid") => {
                    assert!(flag(2, i) && nodes.value(i) > 0);
                    assert!(!flag(5, i) && !flag(6, i) && !flag(7, i));
                }
                "usesExternal" | "externalProof" => (),
                name => panic!("unexpected entry {name}"),
            }
            count += 1;
        }
    }
    assert_eq!(count, 264);
    assert!(tainted && admitted);
}
