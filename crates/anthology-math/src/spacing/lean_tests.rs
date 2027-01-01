use std::fmt::Display;
use std::io::{BufRead, BufReader, Write};
use std::path::PathBuf;
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

use proptest::collection::vec;
use proptest::prelude::*;
use proptest::strategy::ValueTree;
use proptest::test_runner::TestRunner;

use super::{Class, Item, Metrics, Part, Row, Size, Style, demote, row, spacing};

const CLASSES: [(&str, Class); 8] = [
    ("ord", Class::Ord),
    ("op", Class::Op),
    ("bin", Class::Bin),
    ("rel", Class::Rel),
    ("open", Class::Open),
    ("close", Class::Close),
    ("punct", Class::Punct),
    ("inner", Class::Inner),
];

const SIZES: [(&str, Size); 4] = [
    ("D", Size::Display),
    ("T", Size::Text),
    ("S", Size::Script),
    ("SS", Size::ScriptScript),
];

const PARTS: [(&str, Part); 8] = [
    ("sup", Part::Sup),
    ("sub", Part::Sub),
    ("num", Part::Num),
    ("den", Part::Den),
    ("radical", Part::Radical),
    ("accent", Part::Accent),
    ("underline", Part::Underline),
    ("rootindex", Part::RootIndex),
];

const LONGEST_DEMOTED: u32 = 5;
const ROWS_PER_START: u32 = 1500;

struct LeanModel {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
    asked: usize,
}

impl LeanModel {
    fn spawn() -> Self {
        let lean_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../lean");
        lake_build::lake_build(&lean_dir, &["anthology-math-spacing-model"])
            .expect("lake builds the spacing model");
        let program = lean_dir.join(".lake/build/bin/anthology-math-spacing-model");
        let mut child = Command::new(program)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .expect("the spacing model starts");
        let stdin = child.stdin.take().expect("stdin is piped");
        let stdout = BufReader::new(child.stdout.take().expect("stdout is piped"));
        Self {
            child,
            stdin,
            stdout,
            asked: 0,
        }
    }

    fn check(&mut self, query: &str, rust: impl Display) {
        writeln!(self.stdin, "{query}").expect("the model reads the query");
        self.stdin.flush().expect("the model reads the query");
        let mut answer = String::new();
        self.stdout
            .read_line(&mut answer)
            .expect("the model answers");
        let answer = answer.trim_end();
        assert!(!answer.is_empty() && !answer.starts_with("BAD"), "{answer}");
        assert_eq!(rust.to_string(), answer, "{query}");
        self.asked += 1;
    }
}

impl Drop for LeanModel {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

fn name_of<T: PartialEq>(names: &[(&'static str, T)], value: &T) -> &'static str {
    names
        .iter()
        .find_map(|(name, named)| (named == value).then_some(*name))
        .expect("every value has a name")
}

fn styles() -> Vec<Style> {
    let both = |(_, size)| [false, true].map(|cramped| Style { size, cramped });
    SIZES.into_iter().flat_map(both).collect()
}

fn style_name(style: Style) -> String {
    let prime = if style.cramped { "'" } else { "" };
    format!("{}{prime}", name_of(&SIZES, &style.size))
}

fn class_names(classes: &[Class]) -> String {
    let names = classes.iter().map(|class| name_of(&CLASSES, class));
    names.fold(String::new(), |line, name| line + " " + name)
}

fn row_query(metrics: Metrics, start: Style, items: &[Item]) -> String {
    let Metrics {
        text_mu,
        script_mu,
        script_script_mu,
    } = metrics;
    let words = items.iter().map(|item| match item {
        Item::Atom { class, width } => format!(" atom:{}:{width}", name_of(&CLASSES, class)),
        Item::Mu(count) => format!(" mu:{count}"),
        Item::Kern(width) => format!(" kern:{width}"),
        Item::Style(size) => format!(" style:{}", name_of(&SIZES, size)),
    });
    let start = style_name(start);
    let head = format!("ROW {start} {text_mu}:{script_mu}:{script_script_mu}");
    words.fold(head, |line, word| line + &word)
}

fn row_answer(row: &Row) -> String {
    let words = row.placed.iter().map(|atom| {
        let (class, style) = (name_of(&CLASSES, &atom.class), style_name(atom.style));
        format!(" {class}:{style}:{}:{}:{}", atom.gap, atom.x, atom.width)
    });
    words.fold(row.width.to_string(), |line, word| line + &word)
}

fn size() -> impl Strategy<Value = Size> {
    prop::sample::select(SIZES.map(|(_, size)| size).to_vec())
}

fn amount() -> impl Strategy<Value = i64> {
    prop_oneof![-40..40_i64, -4_000_000_000..4_000_000_000_i64]
}

fn atom() -> impl Strategy<Value = Item> {
    let class = prop::sample::select(CLASSES.map(|(_, class)| class).to_vec());
    (class, amount()).prop_map(|(class, width)| Item::Atom { class, width })
}

fn spacer() -> impl Strategy<Value = Item> {
    prop_oneof![
        (-40..40_i64).prop_map(Item::Mu),
        amount().prop_map(Item::Kern),
        size().prop_map(Item::Style),
    ]
}

fn metrics() -> impl Strategy<Value = Metrics> {
    let mu = || prop_oneof![1 => Just(0), 4 => 1..20_u32, 2 => 1..200_000_u32];
    (mu(), mu(), mu()).prop_map(|(text_mu, script_mu, script_script_mu)| Metrics {
        text_mu,
        script_mu,
        script_script_mu,
    })
}

#[test]
#[ignore = "builds and runs the Lean model"]
fn lean_spacing_model_matches_rust() {
    let mut model = LeanModel::spawn();
    for style in styles() {
        for (part_name, part) in PARTS {
            let query = format!("CHILD {part_name} {}", style_name(style));
            model.check(&query, style_name(style.child(part)));
        }
        for (left_name, left) in CLASSES {
            for (right_name, right) in CLASSES {
                let query = format!("SPACE {left_name} {right_name} {}", style_name(style));
                model.check(&query, spacing(left, right, style));
            }
        }
    }
    for length in 0..=LONGEST_DEMOTED {
        for code in 0..8_usize.pow(length) {
            let digit = |place| CLASSES[code / 8_usize.pow(place) % 8].1;
            let mut classes: Vec<Class> = (0..length).map(digit).collect();
            let query = format!("DEMOTE{}", class_names(&classes));
            demote(&mut classes);
            model.check(&query, format!("OK{}", class_names(&classes)));
        }
    }
    let mut runner = TestRunner::deterministic();
    let item = || prop_oneof![3 => atom().boxed(), 1 => spacer().boxed()];
    let starts = [
        atom().boxed(),
        (-40..40_i64).prop_map(Item::Mu).boxed(),
        amount().prop_map(Item::Kern).boxed(),
        size().prop_map(Item::Style).boxed(),
    ];
    for start in starts {
        let rows = (metrics(), start, vec(item(), 0..14));
        for _ in 0..ROWS_PER_START {
            let (metrics, first, mut items) = rows
                .new_tree(&mut runner)
                .expect("the strategy makes a row")
                .current();
            items.insert(0, first);
            for style in styles() {
                let query = row_query(metrics, style, &items);
                model.check(&query, row_answer(&row(metrics, style, &items)));
            }
        }
    }
    let demoted: usize = (0..=LONGEST_DEMOTED)
        .map(|length| 8_usize.pow(length))
        .sum();
    let rows = 4 * 8 * ROWS_PER_START as usize;
    assert_eq!(model.asked, 8 * (8 + 64) + demoted + rows);
}
