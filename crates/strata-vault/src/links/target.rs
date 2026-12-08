use super::path::{FilePath, Location, Volume};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Dest {
    pub angle: bool,
    pub raw: Vec<u8>,
}

impl Dest {
    pub(super) fn render(&self, out: &mut Vec<u8>) {
        if self.angle {
            out.push(b'<');
            out.extend(&self.raw);
            out.push(b'>');
        } else {
            out.extend(&self.raw);
        }
    }

    pub(super) fn reads_back(&self) -> bool {
        if self.angle {
            angle_end(&[&self.raw[..], b">"].concat()) == Some(self.raw.len())
        } else {
            !self.raw.contains(&b'\n') && !self.raw.starts_with(b"<")
        }
    }

    pub(super) fn is_canonical(&self, note: &FilePath, place: &Location) -> bool {
        self.angle && split_fragment(&self.raw).0 == target_naming(note, place).as_bytes()
    }

    pub(super) fn naming(&self, note: &FilePath, place: &Location) -> Dest {
        let mut raw = target_naming(note, place).into_bytes();
        close_fragment(split_fragment(&self.raw).1, &mut raw);
        Dest { angle: true, raw }
    }
}

pub fn locate(note: &FilePath, raw: &[u8]) -> Option<Location> {
    let path = unescape(split_fragment(raw).0);
    if path.is_empty() || path[0] == b'/' || has_scheme(&path) || starts_with_www(&path) {
        return None;
    }
    let mut place = Location {
        above: 0,
        path: note.folder().as_bytes().to_vec(),
    };
    let mut ends_in_name = false;
    for segment in path.split(|&b| b == b'/') {
        let name = percent_decode(segment);
        ends_in_name = !matches!(&name[..], b"" | b"." | b"..");
        if name.contains(&b'/') {
            return None;
        } else if ends_in_name {
            if !place.path.is_empty() {
                place.path.push(b'/');
            }
            place.path.extend(name);
        } else if name == b".." {
            match place.path.iter().rposition(|&b| b == b'/') {
                Some(end) => place.path.truncate(end),
                None if place.path.is_empty() => place.above += 1,
                None => place.path.clear(),
            }
        }
    }
    ends_in_name.then_some(place)
}

pub(super) fn path_in_vault(note: &FilePath, raw: &[u8]) -> Option<String> {
    let place = locate(note, raw)?;
    if place.above > 0 {
        return None;
    }
    String::from_utf8(place.path).ok()
}

pub fn link_key(volume: Volume, note: &FilePath, raw: &[u8]) -> Option<String> {
    path_in_vault(note, raw).map(|path| volume.key(&path))
}

pub fn target_for(note: &FilePath, file: &FilePath) -> String {
    target_naming(note, &file.into())
}

pub fn target_naming(note: &FilePath, place: &Location) -> String {
    let mut folders = note
        .folder()
        .split_terminator('/')
        .map(str::as_bytes)
        .peekable();
    let mut rest = &place.path[..];
    if place.above == 0 {
        while let Some(folder) = folders.peek()
            && let Some(below) = rest
                .strip_prefix(*folder)
                .and_then(|below| below.strip_prefix(b"/"))
        {
            rest = below;
            folders.next();
        }
    }
    let mut out = "../".repeat(folders.count() + place.above);
    for chunk in rest.utf8_chunks() {
        for c in chunk.valid().chars() {
            match c {
                '\0'..'\x20' | '\x7f' | '#' | '$' | '%' | ':' | '<' | '>' | '\\' | '`' => {
                    push_encoded(c as u8, &mut out);
                }
                _ => out.push(c),
            }
        }
        for &b in chunk.invalid() {
            push_encoded(b, &mut out);
        }
    }
    if starts_with_www(out.as_bytes()) {
        out.insert_str(0, "./");
    }
    out
}

fn push_encoded(b: u8, out: &mut String) {
    out.extend(['%', hex_digit(b / 16), hex_digit(b % 16)]);
}

fn has_scheme(path: &[u8]) -> bool {
    path[0].is_ascii_alphabetic()
        && path
            .iter()
            .find(|b| !(b.is_ascii_alphanumeric() || matches!(b, b'+' | b'-' | b'.')))
            == Some(&b':')
}

fn starts_with_www(path: &[u8]) -> bool {
    path.get(..4)
        .is_some_and(|start| start.eq_ignore_ascii_case(b"www."))
}

fn char_len(raw: &[u8]) -> usize {
    match raw {
        [b'\\', next, ..] if next.is_ascii_punctuation() => 2,
        _ => 1,
    }
}

fn unescape(mut raw: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(raw.len());
    while !raw.is_empty() {
        let (head, tail) = raw.split_at(char_len(raw));
        out.extend(head.last());
        raw = tail;
    }
    out
}

fn split_fragment(raw: &[u8]) -> (&[u8], &[u8]) {
    let mut at = 0;
    while at < raw.len() && !raw[at..].starts_with(b"#") && !raw[at..].starts_with(b"\\#") {
        at += char_len(&raw[at..]);
    }
    raw.split_at(at)
}

fn close_fragment(mut fragment: &[u8], out: &mut Vec<u8>) {
    while !fragment.is_empty() {
        let (head, tail) = fragment.split_at(char_len(fragment));
        if head == b"<" || head == b">" || (head == b"\\" && tail.is_empty()) {
            out.push(b'\\');
        }
        out.extend(head);
        fragment = tail;
    }
}

fn angle_end(text: &[u8]) -> Option<usize> {
    let mut at = 0;
    loop {
        match text.get(at)? {
            b'>' => return Some(at),
            b'<' | b'\n' => return None,
            _ => at += char_len(&text[at..]),
        }
    }
}

fn percent_decode(segment: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(segment.len());
    let mut at = 0;
    while let Some(&b) = segment.get(at) {
        let digit = |k: usize| segment.get(at + k).and_then(|&h| hex_value(h));
        if b == b'%'
            && let (Some(high), Some(low)) = (digit(1), digit(2))
        {
            out.push(high * 16 + low);
            at += 3;
        } else {
            out.push(b);
            at += 1;
        }
    }
    out
}

fn hex_value(digit: u8) -> Option<u8> {
    match digit {
        b'0'..=b'9' => Some(digit - b'0'),
        b'A'..=b'F' => Some(digit - b'A' + 10),
        b'a'..=b'f' => Some(digit - b'a' + 10),
        _ => None,
    }
}

fn hex_digit(value: u8) -> char {
    char::from(b"0123456789ABCDEF"[usize::from(value)])
}
