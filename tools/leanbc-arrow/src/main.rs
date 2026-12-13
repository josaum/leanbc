//! Verify with the ordinary streaming kernel, then expose the entry module's
//! pre-apoptosis digests. No Arrow dependency enters the verifier workspace.
use arrow_array::{ArrayRef, BooleanArray, RecordBatch, StringArray, UInt16Array, UInt32Array};
use arrow_ipc::{
    CompressionType,
    writer::{IpcWriteOptions, StreamWriter},
};
use arrow_schema::{DataType, Field, Schema};
use lbc_isa::{ConstId, ConstantInfo};
use lbc_kernel::VerifyOptions;
use lbc_olean::OleanStreamSession;
use std::{collections::HashMap, env, io, path::PathBuf, sync::Arc};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
const BATCH: usize = 256;

fn schema(session: &OleanStreamSession) -> Schema {
    let columns = [
        ("const_id", DataType::UInt32),
        ("name", DataType::Utf8),
        ("theorem", DataType::Boolean),
        ("dag_nodes", DataType::UInt32),
        ("flags", DataType::UInt16),
        ("standard_axiom", DataType::Boolean),
        ("custom_axiom", DataType::Boolean),
        ("sorry", DataType::Boolean),
    ];
    Schema::new_with_metadata(
        columns
            .map(|(name, ty)| Field::new(name, ty, false))
            .to_vec(),
        HashMap::from([
            ("leanbc.format".into(), "entry-digests-v1".into()),
            (
                "leanbc.verified".into(),
                session.summary.decls_verified.to_string(),
            ),
            (
                "leanbc.entries".into(),
                session.last_module_consts.len().to_string(),
            ),
        ]),
    )
}

fn batch(
    session: &OleanStreamSession,
    schema: Arc<Schema>,
    ids: &[ConstId],
) -> Result<RecordBatch> {
    let rows = ids
        .iter()
        .map(|&id| session.corpus.get(id).ok_or("missing declaration digest"))
        .collect::<std::result::Result<Vec<_>, _>>()?;
    let decl = |id: ConstId| &session.decls[id.0 as usize];
    let cols: Vec<ArrayRef> = vec![
        Arc::new(UInt32Array::from_iter_values(ids.iter().map(|id| id.0))),
        Arc::new(StringArray::from_iter_values(
            ids.iter()
                .map(|&id| session.arena.format_name(decl(id).header().name)),
        )),
        Arc::new(BooleanArray::from_iter(
            ids.iter()
                .map(|&id| Some(matches!(decl(id), ConstantInfo::Thm(_)))),
        )),
        Arc::new(UInt32Array::from_iter_values(
            rows.iter().map(|d| d.dag_nodes),
        )),
        Arc::new(UInt16Array::from_iter_values(rows.iter().map(|d| d.flags))),
        Arc::new(BooleanArray::from_iter(
            rows.iter().map(|d| Some(d.taint.uses_std_axioms())),
        )),
        Arc::new(BooleanArray::from_iter(
            rows.iter().map(|d| Some(d.taint.uses_custom_axiom())),
        )),
        Arc::new(BooleanArray::from_iter(
            rows.iter().map(|d| Some(d.taint.uses_sorry())),
        )),
    ];
    Ok(RecordBatch::try_new(schema, cols)?)
}

fn run() -> Result<()> {
    let mut args = env::args_os().skip(1).map(PathBuf::from);
    let input = args
        .next()
        .ok_or("usage: leanbc-arrow MODULE.olean [IMPORT_DIR ...]")?;
    let paths = args.collect::<Vec<_>>();
    let mut session = OleanStreamSession::new(VerifyOptions::default());
    session.verify_enabled = true;
    session.digest_enabled = true;
    session.analyze_enabled = false;
    session.stream_module_graph(&input, &paths)?;
    if session.summary.decls_verified != session.summary.decls_compiled {
        return Err("incomplete verification".into());
    }
    // Do not emit a successful prefix for a module that fails verification.
    let schema = Arc::new(schema(&session));
    let options = IpcWriteOptions::default().try_with_compression(Some(CompressionType::ZSTD))?;
    let mut stream = StreamWriter::try_new_with_options(io::stdout().lock(), &schema, options)?;
    for ids in session.last_module_consts.chunks(BATCH) {
        stream.write(&batch(&session, schema.clone(), ids)?)?;
    }
    stream.finish()?;
    Ok(())
}

fn main() -> std::process::ExitCode {
    if let Err(err) = run() {
        eprintln!("leanbc-arrow: {err}");
        return std::process::ExitCode::FAILURE;
    }
    std::process::ExitCode::SUCCESS
}
