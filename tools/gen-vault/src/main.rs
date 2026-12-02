use std::process::ExitCode;

use gen_vault::cli::{USAGE, UsageError, parse_args, utf8_args};
use gen_vault::{generate, write_vault};

fn main() -> ExitCode {
    let args = match utf8_args(std::env::args_os().skip(1)).and_then(parse_args) {
        Ok(args) => args,
        Err(UsageError::Help) => {
            println!("{USAGE}");
            return ExitCode::SUCCESS;
        }
        Err(error) => {
            eprintln!("gen-vault: {error}\n{USAGE}");
            return ExitCode::from(2);
        }
    };
    let result = generate(&args.config).and_then(|vault| {
        write_vault(&vault, &args.out, args.force)?;
        Ok(vault.summary())
    });
    match result {
        Ok(summary) => {
            println!(
                "wrote {} notes, {} tasks, {} links in {} folders ({} bytes) to {}; most-linked note has {} inbound links",
                summary.notes,
                summary.tasks,
                summary.links,
                summary.folders,
                summary.bytes,
                args.out.display(),
                summary.max_inbound
            );
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("gen-vault: {error}");
            ExitCode::FAILURE
        }
    }
}
