//! Prices hexagon values on an instance file of `r x y` lines. Prints the
//! tuple count, each relation's width, the closed walks, and one line per
//! value: its name, size, the hexagons it holds and the seconds it took.
//! `--fingerprint` keys node contents by 128-bit fingerprints.

use std::time::Instant;

use multi_base_hexagon::{
    Instance, Keying, Mode, Prepared, cycle_count, dilworth_width, fat_thin_value, joint_value, startkey_value,
};

const VALUES: [&str; 10] = [
    "fat-thin",
    "joint",
    "start-keyed",
    "start-keyed-tree",
    "opposite-rest",
    "opposite-rest-split",
    "opposite-rest-split-tree",
    "keyed-joint",
    "keyed-per-value",
    "keyed-per-value-tries",
];

fn price(p: &Prepared, name: &str) -> Result<(u64, u128), String> {
    Ok(match name {
        "fat-thin" => fat_thin_value(p),
        "joint" => joint_value(p),
        "start-keyed" => startkey_value(p, Mode::Uniform(Keying::Start)),
        "start-keyed-tree" => startkey_value(p, Mode::Uniform(Keying::StartTree)),
        "opposite-rest" => startkey_value(p, Mode::Uniform(Keying::Opposite)),
        "opposite-rest-split" => startkey_value(p, Mode::Uniform(Keying::OppositeSplit)),
        "opposite-rest-split-tree" => startkey_value(p, Mode::Uniform(Keying::OppositeSplitTree)),
        "keyed-joint" => startkey_value(p, Mode::Uniform(Keying::Joint)),
        "keyed-per-value" => startkey_value(p, Mode::PerValue),
        "keyed-per-value-tries" => startkey_value(p, Mode::PerValueTries),
        other => return Err(format!("unknown value {other}; known: {}", VALUES.join(", "))),
    })
}

fn main() -> Result<(), String> {
    let mut args: Vec<String> = std::env::args().collect();
    let fingerprint = args.iter().any(|a| a == "--fingerprint");
    args.retain(|a| a != "--fingerprint");
    if args.len() < 2 {
        return Err(format!(
            "usage: multi-base-hexagon <instance file> [--fingerprint] [value ...]; values: {}",
            VALUES.join(", ")
        ));
    }
    let text = std::fs::read_to_string(&args[1]).map_err(|e| format!("{}: {e}", args[1]))?;
    let inst = Instance::parse(&text)?;
    let widths: Vec<String> = inst.rels.iter().map(|r| dilworth_width(r).to_string()).collect();
    println!("N {}", inst.tuples());
    println!("widths {}", widths.join(" "));
    let start = Instant::now();
    println!("hexagons {} {:.3}", cycle_count(&inst.n, &inst.rels), start.elapsed().as_secs_f64());
    let p = Prepared::new(&inst, fingerprint);
    let names: Vec<&str> = if args.len() > 2 { args[2..].iter().map(String::as_str).collect() } else { VALUES.to_vec() };
    for name in names {
        let start = Instant::now();
        let (size, held) = price(&p, name)?;
        println!("value {name} {size} {held} {:.3}", start.elapsed().as_secs_f64());
    }
    Ok(())
}
