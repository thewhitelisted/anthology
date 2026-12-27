use anthology_parse::{Edit, parse, reparse};
use criterion::{Criterion, black_box, criterion_group, criterion_main};

fn realistic_markdown(target_bytes: usize) -> String {
    let mut text = String::from("---\ntags: [research, ml, systems]\naliases: [Notes]\n---\n\n");
    let mut i = 0usize;
    while text.len() < target_bytes {
        let unit = match i % 9 {
            0 => format!("# Section {i} #topic{}\n\n", i % 7),
            1 => format!(
                "Paragraph {i} with $x_{i}^2 + y_{i}^2 = z^2$ inline math, a [link](<notes/Note {i}.md>) and #tag{}.\nIt wraps onto a second line with `code_{i}()` and **bold** plus *italic* text.\n\n",
                i % 13
            ),
            2 => format!(
                "- [ ] Task {i} @due(2026-12-{:02}) @sched(2026-12-01) !high #work\n- [x] Done {i} @sched(2026-11-01)\n  - nested note {i}\n  - [-] cancelled {i}\n\n",
                i % 28 + 1
            ),
            3 => format!(
                "$$\n\\begin{{aligned}}\na_{i} &= \\frac{{b + c}}{{d + {i}}} \\\\\n\\int_0^\\infty e^{{-x}} dx &= 1\n\\end{{aligned}}\n$$\n\n"
            ),
            4 => format!(
                "> Quote {i} with $\\alpha + \\beta$ and a lazy\ncontinuation line.\n> > nested {i}\n\n"
            ),
            5 => format!("```rust\nfn f{i}() -> u32 {{\n    {i}\n}}\n```\n\n"),
            6 => format!("1. First {i}\n2. Second {i}\n\n   Loose paragraph {i}.\n3. Third\n\n"),
            7 => format!("[ref{i}]: /url/{i} \"Title {i}\"\n\nSetext {i}\n---\n\n"),
            _ => format!("Text before math {i}\n$$\nx = {i}\n$$\n\n***\n\n"),
        };
        text.push_str(&unit);
        i += 1;
    }
    text
}

fn single_keystroke_edit(base: &str, needle: &str, insert: &str) -> (String, Edit) {
    let mid = base.len() / 2;
    let rel = base[mid..].find(needle).expect("needle in second half");
    let at = mid + rel + needle.len();
    let mut edited = String::with_capacity(base.len() + insert.len());
    edited.push_str(&base[..at]);
    edited.push_str(insert);
    edited.push_str(&base[at..]);
    let edit = Edit {
        start: at,
        old_end: at,
        new_end: at + insert.len(),
    };
    (edited, edit)
}

fn bench_parse(c: &mut Criterion) {
    let text = realistic_markdown(128 * 1024);
    let doc = parse(&text);
    let (edited_prose, edit_prose) = single_keystroke_edit(&text, "Paragraph ", "x");
    let (edited_task, edit_task) = single_keystroke_edit(&text, "- [ ] Task ", "z");
    let (edited_math, edit_math) = single_keystroke_edit(&text, "$x_", "2");

    let mut group = c.benchmark_group("anthology_parse");
    group.bench_function("full_parse_128kib", |b| {
        b.iter(|| parse(black_box(&text)));
    });
    group.bench_function("reparse_single_keystroke_prose", |b| {
        b.iter(|| {
            reparse(
                black_box(&doc),
                black_box(&edited_prose),
                black_box(edit_prose),
            )
            .expect("valid edit")
        });
    });
    group.bench_function("reparse_single_keystroke_task", |b| {
        b.iter(|| {
            reparse(
                black_box(&doc),
                black_box(&edited_task),
                black_box(edit_task),
            )
            .expect("valid edit")
        });
    });
    group.bench_function("reparse_single_keystroke_math", |b| {
        b.iter(|| {
            reparse(
                black_box(&doc),
                black_box(&edited_math),
                black_box(edit_math),
            )
            .expect("valid edit")
        });
    });
    group.finish();
}

criterion_group!(benches, bench_parse);
criterion_main!(benches);
