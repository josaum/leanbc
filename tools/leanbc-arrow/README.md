# Verified declaration digests over Arrow

Build from the LeanBC repository root. The separate Cargo workspace keeps
Arrow and Zstandard out of the kernel, default CLI and WASM dependency graphs.

```sh
manifest=tools/leanbc-arrow/Cargo.toml
cargo build --locked --release --manifest-path "$manifest"
lib="$(lean --print-prefix)/lib/lean"
tools/leanbc-arrow/target/release/leanbc-arrow "$lib/Init/Prelude.olean" "$lib" > prelude.arrows
cargo test --locked --release --manifest-path "$manifest" -- --include-ignored
```

Supply the entry `.olean` followed by its import directories in search order.
The integration test needs Lean on PATH. In a pipeline, check the producer's
exit status and read through the IPC terminator before accepting a result.

The normal streaming kernel checks the entire import closure. Its analyzer
collects digests before proof scratch space is reclaimed. Only after successful
verification does the adapter stream the entry module's digests, in batches
of up to 256 rows. Standard output contains one Zstandard-compressed IPC
stream. Diagnostics go to standard error. A failed write can leave partial
output, which must be discarded.

Schema metadata identifies `leanbc.format=entry-digests-v1`. `leanbc.verified`
counts verified declarations including imports. `leanbc.entries` counts the
output rows. All fields are required.

| Column | Arrow type | Meaning |
| --- | --- | --- |
| `const_id` | UInt32 | Declaration index within this verification session |
| `name` | Utf8 | Formatted Lean name |
| `theorem` | Boolean | The declaration is a theorem |
| `dag_nodes` | UInt32 | Analyzer DAG node count |
| `flags` | UInt16 | Raw `lbc_analyze::decl_flags` mask |
| `standard_axiom` | Boolean | Uses propext, choice or quotient soundness |
| `custom_axiom` | Boolean | Uses another axiom, including spill indices |
| `sorry` | Boolean | Depends on a proof placeholder |

Verification checks typing. An application that requires axiom-free proofs
must also check the three taint flags and the expected theorem names.
