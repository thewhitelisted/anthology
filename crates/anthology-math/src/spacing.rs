#[cfg(test)]
mod lean_tests;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Class {
    Ord,
    Op,
    Bin,
    Rel,
    Open,
    Close,
    Punct,
    Inner,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Size {
    Display,
    Text,
    Script,
    ScriptScript,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Style {
    pub size: Size,
    pub cramped: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Part {
    Sup,
    Sub,
    Num,
    Den,
    Radical,
    Accent,
    Underline,
    RootIndex,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Metrics {
    pub text_mu: u32,
    pub script_mu: u32,
    pub script_script_mu: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Item {
    Atom { class: Class, width: i64 },
    Mu(i64),
    Kern(i64),
    Style(Size),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Placed {
    pub class: Class,
    pub style: Style,
    pub gap: u8,
    pub x: i64,
    pub width: i64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Row {
    pub placed: Vec<Placed>,
    pub width: i64,
}

impl Size {
    pub fn is_script(self) -> bool {
        matches!(self, Self::Script | Self::ScriptScript)
    }

    fn smaller(self) -> Self {
        match self {
            Self::Display | Self::Text => Self::Script,
            Self::Script | Self::ScriptScript => Self::ScriptScript,
        }
    }
}

impl Style {
    pub fn child(self, part: Part) -> Self {
        let size = match part {
            Part::Sup | Part::Sub => self.size.smaller(),
            Part::Num | Part::Den if self.size == Size::Display => Size::Text,
            Part::Num | Part::Den => self.size.smaller(),
            Part::Radical | Part::Accent | Part::Underline => self.size,
            Part::RootIndex => Size::ScriptScript,
        };
        let cramped = match part {
            Part::Sub | Part::Den | Part::Radical | Part::Accent => true,
            Part::Sup | Part::Num | Part::Underline => self.cramped,
            Part::RootIndex => false,
        };
        Self { size, cramped }
    }
}

impl Metrics {
    fn mu(self, size: Size) -> i64 {
        i64::from(match size {
            Size::Display | Size::Text => self.text_mu,
            Size::Script => self.script_mu,
            Size::ScriptScript => self.script_script_mu,
        })
    }
}

pub fn demote(classes: &mut [Class]) {
    for index in 0..classes.len() {
        if classes[index] != Class::Bin {
            continue;
        }
        let after_operand = index.checked_sub(1).is_some_and(|previous| {
            matches!(classes[previous], Class::Ord | Class::Close | Class::Inner)
        });
        let before_operand = classes
            .get(index + 1)
            .is_some_and(|next| !matches!(next, Class::Rel | Class::Close | Class::Punct));
        if !(after_operand && before_operand) {
            classes[index] = Class::Ord;
        }
    }
}

pub fn spacing(left: Class, right: Class, style: Style) -> u8 {
    use Class::{Bin, Close, Inner, Op, Open, Ord, Punct, Rel};
    let in_script = style.size.is_script();
    match (left, right) {
        (Ord | Op | Close | Inner, Op) | (Op, Ord) => 3,
        _ if in_script => 0,
        (Punct, Bin) => 0,
        (Punct, _) | (Ord | Op | Close | Inner, Inner) | (Inner, Ord | Open | Punct) => 3,
        (Ord | Close | Inner, Bin) | (Bin, Ord | Op | Open | Inner) => 4,
        (Ord | Op | Close | Inner, Rel) | (Rel, Ord | Op | Open | Inner) => 5,
        _ => 0,
    }
}

pub fn row(metrics: Metrics, start: Style, items: &[Item]) -> Row {
    let mut classes: Vec<Class> = items
        .iter()
        .filter_map(|item| match item {
            Item::Atom { class, .. } => Some(*class),
            _ => None,
        })
        .collect();
    demote(&mut classes);
    let mut classes = classes.into_iter();
    let mut placed = Vec::with_capacity(classes.len());
    let mut style = start;
    let mut previous = None;
    let mut x = 0;
    for item in items {
        match *item {
            Item::Mu(count) => x += count * metrics.mu(style.size),
            Item::Kern(width) => x += width,
            Item::Style(size) => {
                style = Style {
                    size,
                    cramped: false,
                };
            }
            Item::Atom { class, width } => {
                let class = classes.next().unwrap_or(class);
                let gap = previous.map_or(0, |left| spacing(left, class, style));
                x += i64::from(gap) * metrics.mu(style.size);
                placed.push(Placed {
                    class,
                    style,
                    gap,
                    x,
                    width,
                });
                x += width;
                previous = Some(class);
            }
        }
    }
    Row { placed, width: x }
}
