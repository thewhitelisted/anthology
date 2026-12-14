use std::fmt::Write;

use anthology_parse::{Block, BlockKind, BlockNode, Content, Document, Inline, Span, TaskState};

fn s(text: &str, span: Span) -> String {
    format!(
        "{:?}",
        span.slice(text).expect("checked spans lie inside the text")
    )
}

fn c(text: &str, content: &Content) -> String {
    format!(
        "{:?}",
        content
            .text(text)
            .expect("checked content spans lie inside the text")
    )
}

fn inline(text: &str, inline: &Inline) -> String {
    match inline {
        Inline::Code { content, .. } => format!("code {}", c(text, content)),
        Inline::Math {
            content, display, ..
        } => format!(
            "{} {}",
            if *display { "dmath" } else { "math" },
            c(text, content)
        ),
        Inline::Link {
            image,
            label,
            target,
            angle,
            title,
            ..
        } => {
            let mut out = format!(
                "{} {} -> {}{}",
                if *image { "image" } else { "link" },
                s(text, *label),
                if *angle { "<>" } else { "" },
                s(text, *target)
            );
            if let Some(title) = title {
                write!(out, " title {}", s(text, *title))
                    .expect("writing to a String does not fail");
            }
            out
        }
        Inline::Autolink { target, .. } => format!("autolink {}", s(text, *target)),
        Inline::EmailAutolink { address, .. } => format!("email {}", s(text, *address)),
        Inline::Html { span } => format!("html {}", s(text, *span)),
        Inline::Tag { normalized, .. } => format!("tag {normalized:?}"),
        Inline::TaskToken { name, arg, .. } => {
            format!("token {} {}", s(text, *name), s(text, *arg))
        }
        Inline::Priority { level, .. } => format!("prio {level:?}"),
        Inline::Emphasis {
            content, marker, ..
        } => format!("em({marker:?}) {}", s(text, *content)),
        Inline::Strong {
            content, marker, ..
        } => format!("strong({marker:?}) {}", s(text, *content)),
    }
}

fn kind(text: &str, block: &BlockNode) -> String {
    match &block.kind {
        BlockKind::Frontmatter(fm) => {
            format!("frontmatter tags={:?} aliases={:?}", fm.tags, fm.aliases)
        }
        BlockKind::Heading { level, content } => format!("h{level} {}", c(text, content)),
        BlockKind::Paragraph => "para".into(),
        BlockKind::BlockQuote => "quote".into(),
        BlockKind::List { ordered } => if *ordered { "olist" } else { "list" }.into(),
        BlockKind::ListItem(item) => {
            let mut out = format!("item d{} {}", item.depth, s(text, item.marker));
            if let Some(task) = item.task {
                let state = match task.state {
                    TaskState::Open => "open",
                    TaskState::Done => "done",
                    TaskState::Cancelled => "cancelled",
                };
                write!(out, " task={state} {}", s(text, task.checkbox))
                    .expect("writing to a String does not fail");
            }
            out
        }
        BlockKind::FencedCode { info, content } => format!(
            "fence info={} {}",
            info.map_or("-".into(), |i| s(text, i)),
            c(text, content)
        ),
        BlockKind::IndentedCode { content } => format!("indented {}", c(text, content)),
        BlockKind::DisplayMath { content, closed } => format!(
            "displaymath{} {}",
            if *closed { "" } else { " unterminated" },
            c(text, content)
        ),
        BlockKind::ThematicBreak => "rule".into(),
        BlockKind::Html => "html".into(),
        BlockKind::LinkDefinitions => "defs".into(),
    }
}

fn render_block(text: &str, block: &Block, out: &mut String) {
    let mut stack = vec![(0usize, 0usize)];
    while let Some((idx, depth)) = stack.pop() {
        let b = &block[idx];
        let pad = "  ".repeat(depth);
        writeln!(out, "{pad}{} {}", kind(text, b), s(text, b.span))
            .expect("writing to a String does not fail");
        for i in &b.inlines {
            writeln!(out, "{pad}  ~ {}", inline(text, i))
                .expect("writing to a String does not fail");
        }
        let children: Vec<usize> = block.children(idx).collect();
        for &c in children.iter().rev() {
            stack.push((c, depth + 1));
        }
    }
}

pub fn render(text: &str, doc: &Document) -> String {
    let mut out = String::new();
    for b in &doc.blocks() {
        render_block(text, b, &mut out);
    }
    for d in &doc.diagnostics {
        writeln!(out, "! {} {}", s(text, d.span), d.message)
            .expect("writing to a String does not fail");
    }
    out
}

pub fn inline_spans(inline: &Inline) -> Vec<Span> {
    match inline {
        Inline::Code { span, content } | Inline::Math { span, content, .. } => {
            let mut v = vec![*span, content.span];
            v.extend(content.lines.iter().map(|l| l.span()));
            v
        }
        Inline::Link {
            span,
            label,
            target,
            title,
            ..
        } => {
            let mut v = vec![*span, *label, *target];
            v.extend(*title);
            v
        }
        Inline::Autolink { span, target } => vec![*span, *target],
        Inline::EmailAutolink { span, address } => vec![*span, *address],
        Inline::Html { span } | Inline::Priority { span, .. } => vec![*span],
        Inline::Tag { span, name, .. } => vec![*span, *name],
        Inline::TaskToken { span, name, arg } => vec![*span, *name, *arg],
        Inline::Emphasis { span, content, .. } | Inline::Strong { span, content, .. } => {
            vec![*span, *content]
        }
    }
}

fn check_span(text: &str, span: Span, what: &str) -> Result<(), String> {
    if span.start > span.end || span.end > text.len() {
        return Err(format!(
            "{what} {span:?} out of bounds (len {})",
            text.len()
        ));
    }
    if !text.is_char_boundary(span.start) || !text.is_char_boundary(span.end) {
        return Err(format!("{what} {span:?} not on char boundaries"));
    }
    Ok(())
}

fn within(inner: Span, outer: Span) -> bool {
    outer.start <= inner.start && inner.end <= outer.end
}

pub fn contents(block: &BlockNode) -> Vec<&Content> {
    let mut v: Vec<&Content> = match &block.kind {
        BlockKind::Heading { content, .. }
        | BlockKind::DisplayMath { content, .. }
        | BlockKind::FencedCode { content, .. }
        | BlockKind::IndentedCode { content } => vec![content],
        _ => Vec::new(),
    };
    for i in &block.inlines {
        if let Inline::Code { content, .. } | Inline::Math { content, .. } = i {
            v.push(content);
        }
    }
    v
}

fn check_content(text: &str, content: &Content) -> Result<(), String> {
    let mut prev_end = content.span.start;
    for line in &content.lines {
        if line.leftover >= 4 {
            return Err(format!("content line {line:?} has leftover >= 4"));
        }
        let span = line.span();
        check_span(text, span, "content line")?;
        if span.start < prev_end || !within(span, content.span) {
            return Err(format!(
                "content line {line:?} out of order or outside {:?} in {:?}",
                content.span, content.lines
            ));
        }
        if line
            .slice(text)
            .expect("checked spans lie inside the text")
            .contains(['\n', '\r'])
        {
            return Err(format!("content line {line:?} holds a line ending"));
        }
        prev_end = span.end;
    }
    Ok(())
}

fn check_inlines(text: &str, block: &BlockNode) -> Result<(), String> {
    for content in contents(block) {
        check_content(text, content)?;
    }
    let mut frames: Vec<(Span, usize)> = vec![(block.span, block.span.start)];
    for i in &block.inlines {
        while frames.len() > 1 && frames.last().is_some_and(|f| i.span().start >= f.0.end) {
            frames.pop();
        }
        let (scope, prev_end) = *frames.last().expect("the document frame is never popped");
        if !within(i.span(), scope) {
            return Err(format!(
                "inline {:?} straddles the link label {scope:?}",
                i.span()
            ));
        }
        for s in inline_spans(i) {
            check_span(text, s, "inline span")?;
            if !within(s, i.span()) || !within(s, block.span) {
                return Err(format!(
                    "inline part {s:?} escapes {:?} in {:?}",
                    i.span(),
                    block.span
                ));
            }
        }
        if i.span().start < prev_end {
            return Err(format!(
                "inline {:?} overlaps or precedes sibling ending {prev_end}",
                i.span()
            ));
        }
        if i.span().start == i.span().end {
            return Err(format!("empty inline {:?}", i.span()));
        }
        if let Some(top) = frames.last_mut() {
            top.1 = i.span().end;
        }
        if let Inline::Link { label: inner, .. }
        | Inline::Emphasis { content: inner, .. }
        | Inline::Strong { content: inner, .. } = i
        {
            frames.push((*inner, inner.start));
        }
    }
    Ok(())
}

fn check_block(text: &str, block: &Block) -> Result<(), String> {
    if block.is_empty() {
        return Err("empty block arena".into());
    }
    if block[0].parent.is_some() || block[0].next_sibling.is_some() {
        return Err(format!("root node {:?} has parent or sibling", block[0]));
    }
    let preorder: Vec<usize> = block.preorder().collect();
    if preorder.len() != block.len() || preorder.iter().enumerate().any(|(i, &j)| i != j) {
        return Err(format!(
            "preorder traversal {:?} does not match 0..{}",
            preorder,
            block.len()
        ));
    }
    for (idx, node) in block.nodes().iter().enumerate() {
        if let Some(p) = node.parent {
            if p >= idx {
                return Err(format!("node {idx} has non-preorder parent {p}"));
            }
            if !within(node.span, block[p].span) {
                return Err(format!(
                    "child {:?} escapes parent {:?}",
                    node.span, block[p].span
                ));
            }
        }
        if let Some(fc) = node.first_child
            && (fc != idx + 1 || fc >= block.len() || block[fc].parent != Some(idx))
        {
            return Err(format!("node {idx} has invalid first_child {fc}"));
        }
        if let Some(ns) = node.next_sibling
            && (ns <= idx || ns >= block.len() || block[ns].parent != node.parent)
        {
            return Err(format!("node {idx} has invalid next_sibling {ns}"));
        }
        for s in block_spans(node) {
            check_span(text, s, "block span")?;
            if !within(s, node.span) {
                return Err(format!("block part {s:?} escapes {:?}", node.span));
            }
        }
        check_inlines(text, node)?;
        let mut prev_end = node.span.start;
        for c_idx in block.children(idx) {
            let c = &block[c_idx];
            if !within(c.span, node.span) {
                return Err(format!("child {:?} escapes parent {:?}", c.span, node.span));
            }
            if c.span.start < prev_end {
                return Err(format!(
                    "child {:?} overlaps sibling ending {prev_end}",
                    c.span
                ));
            }
            prev_end = c.span.end;
        }
    }
    Ok(())
}

pub fn check_invariants(text: &str, doc: &Document) -> Result<(), String> {
    if doc.len != text.len() {
        return Err(format!("len {} != {}", doc.len, text.len()));
    }
    let mut pieces: Vec<(Span, bool)> = doc.blocks().iter().map(|b| (b.span(), true)).collect();
    pieces.extend(doc.gaps().iter().map(|g| (*g, false)));
    pieces.sort_by_key(|(s, _)| (s.start, s.end));
    let mut pos = 0;
    for (span, is_block) in &pieces {
        if span.start != pos {
            return Err(format!("partition broken at {pos}: next piece {span:?}"));
        }
        if span.start >= span.end {
            return Err(format!("empty top-level piece {span:?}"));
        }
        check_span(text, *span, "top-level piece")?;
        let blank = span
            .slice(text)
            .expect("check_span passed for this piece")
            .chars()
            .all(|c| matches!(c, ' ' | '\t' | '\r' | '\n'));
        if !is_block && !blank {
            return Err(format!("gap {span:?} holds non-blank text"));
        }
        pos = span.end;
    }
    if pos != text.len() {
        return Err(format!("partition ends at {pos}, len {}", text.len()));
    }
    for b in &doc.blocks() {
        check_block(text, b)?;
    }
    for d in &doc.diagnostics {
        check_span(text, d.span, "diagnostic")?;
    }
    Ok(())
}

pub fn check_incremental(
    old: &str,
    start: usize,
    old_end: usize,
    insert: &str,
) -> Result<(), String> {
    let new = format!("{}{}{}", &old[..start], insert, &old[old_end..]);
    let previous = anthology_parse::parse(old);
    let edit = anthology_parse::Edit {
        start,
        old_end,
        new_end: start + insert.len(),
    };
    let incremental = anthology_parse::reparse(&previous, &new, edit)
        .map_err(|e| e.to_string())?
        .document;
    let full = anthology_parse::parse(&new);
    if incremental != full {
        return Err(format!(
            "incremental != full for {old:?} -> {new:?}\nincremental:\n{}\nfull:\n{}",
            render(&new, &incremental),
            render(&new, &full)
        ));
    }
    Ok(())
}

pub fn block_spans(block: &BlockNode) -> Vec<Span> {
    let mut v = vec![block.span];
    match &block.kind {
        BlockKind::Frontmatter(fm) => v.push(fm.yaml),
        BlockKind::Heading { content, .. }
        | BlockKind::DisplayMath { content, .. }
        | BlockKind::IndentedCode { content } => {
            v.push(content.span);
            v.extend(content.lines.iter().map(|l| l.span()));
        }
        BlockKind::FencedCode { info, content } => {
            v.push(content.span);
            v.extend(content.lines.iter().map(|l| l.span()));
            v.extend(*info);
        }
        BlockKind::ListItem(item) => {
            v.push(item.marker);
            v.extend(item.task.map(|t| t.checkbox));
        }
        _ => {}
    }
    v
}
