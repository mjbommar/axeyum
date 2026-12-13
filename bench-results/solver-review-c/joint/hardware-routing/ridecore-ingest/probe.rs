use std::{env, fs, io::{self, Write}, time::{Duration, Instant}};

fn main() -> io::Result<()> {
    let file = env::args_os().nth(1).expect("source path");
    let bounded = env::args().nth(2).as_deref() == Some("bounded");
    let read_started = Instant::now();
    let source = fs::read_to_string(file)?;
    println!("READ bytes={} elapsed_ns={}", source.len(), read_started.elapsed().as_nanos());
    io::stdout().flush()?;
    let started = Instant::now();
    let deadline = bounded.then(|| started + Duration::from_secs(3));
    let result = axeyum_smtlib::parse_script_within(&source, deadline);
    match result {
        Ok(script) => println!("PARSE accepted assertions={} elapsed_ns={}", script.assertions.len(), started.elapsed().as_nanos()),
        Err(error) => println!("PARSE error={error} elapsed_ns={}", started.elapsed().as_nanos()),
    }
    Ok(())
}
