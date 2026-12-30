use anthology_layout::TokenClass;
use anthology_parse::Priority;
use anthology_vault::dates::{MONTHS, RepeatRule, Unit, parse_date, parse_interval};
use jiff::civil::{Date, Weekday};

use crate::theme::TaskTone;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PillFace {
    Scheduled(Date),
    Due(Date),
    Repeat(RepeatRule),
    Done(Date),
    Priority(Priority),
    Tag,
    Raw,
}

impl PillFace {
    pub fn of(token: &str) -> Self {
        if token.starts_with('#') {
            return Self::Tag;
        }
        match token {
            "!high" => return Self::Priority(Priority::High),
            "!med" => return Self::Priority(Priority::Med),
            "!low" => return Self::Priority(Priority::Low),
            _ => {}
        }
        let Some((name, arg)) = token
            .strip_prefix('@')
            .and_then(|rest| rest.strip_suffix(')'))
            .and_then(|rest| rest.split_once('('))
        else {
            return Self::Raw;
        };
        let face = match name {
            "sched" => parse_date(arg).ok().map(Self::Scheduled),
            "due" => parse_date(arg).ok().map(Self::Due),
            "every" => parse_interval(arg)
                .ok()
                .map(|interval| Self::Repeat(RepeatRule::Every(interval))),
            "after" => parse_interval(arg)
                .ok()
                .map(|interval| Self::Repeat(RepeatRule::After(interval))),
            "done" => parse_date(arg).ok().map(Self::Done),
            _ => None,
        };
        face.unwrap_or(Self::Raw)
    }
}

pub const TASK_TOKEN_NAMES: [&str; 5] = ["sched", "due", "every", "after", "done"];

pub fn token_class(token: &str) -> TokenClass {
    let known = token
        .strip_prefix('@')
        .and_then(|rest| rest.split_once('('))
        .is_some_and(|(name, _)| TASK_TOKEN_NAMES.contains(&name));
    match (known, PillFace::of(token)) {
        (false, _) => TokenClass::Plain,
        (true, PillFace::Raw) => TokenClass::Invalid,
        (true, _) => TokenClass::Pill,
    }
}

pub fn invalid_token_error_message(token: &str) -> Option<String> {
    let (name, arg) = token
        .strip_prefix('@')
        .and_then(|rest| rest.strip_suffix(')'))
        .and_then(|rest| rest.split_once('('))?;
    match name {
        "sched" | "due" | "done" => parse_date(arg).err().map(|err| err.to_string()),
        "every" | "after" => parse_interval(arg).err().map(|err| err.to_string()),
        _ => None,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PillIcon {
    Calendar,
    Flag,
    Repeat,
}

pub const PILL_ICON_SIZE: f32 = 9.0;
pub const PILL_ICON_GAP: f32 = 4.0;
const ICON_STROKE: f32 = 1.0;

#[derive(Debug, Clone, PartialEq)]
pub enum IconShape {
    Outline {
        x: f32,
        y: f32,
        w: f32,
        h: f32,
        radius: f32,
        stroke: f32,
    },
    Bar {
        x: f32,
        y: f32,
        w: f32,
        h: f32,
    },
    Polygon(Vec<(f32, f32)>),
}

impl PillIcon {
    pub fn shapes(self) -> Vec<IconShape> {
        let s = PILL_ICON_SIZE;
        match self {
            Self::Calendar => vec![
                IconShape::Outline {
                    x: 0.0,
                    y: 1.0,
                    w: s,
                    h: s - 1.0,
                    radius: 1.5,
                    stroke: ICON_STROKE,
                },
                IconShape::Bar {
                    x: 0.0,
                    y: 1.0,
                    w: s,
                    h: 2.5,
                },
                IconShape::Bar {
                    x: 2.0,
                    y: 0.0,
                    w: ICON_STROKE,
                    h: 2.0,
                },
                IconShape::Bar {
                    x: s - 2.0 - ICON_STROKE,
                    y: 0.0,
                    w: ICON_STROKE,
                    h: 2.0,
                },
            ],
            Self::Flag => vec![
                IconShape::Bar {
                    x: 1.0,
                    y: 0.0,
                    w: ICON_STROKE,
                    h: s,
                },
                IconShape::Polygon(vec![
                    (1.0 + ICON_STROKE, 0.5),
                    (s - 0.5, 0.5),
                    (s - 2.5, 3.0),
                    (s - 0.5, 5.5),
                    (1.0 + ICON_STROKE, 5.5),
                ]),
            ],
            Self::Repeat => vec![
                IconShape::Outline {
                    x: 0.5,
                    y: 1.5,
                    w: s - 1.0,
                    h: s - 3.0,
                    radius: 2.0,
                    stroke: ICON_STROKE,
                },
                IconShape::Polygon(vec![(s - 2.5, 0.0), (s - 0.5, 1.5), (s - 2.5, 3.0)]),
                IconShape::Polygon(vec![(2.5, s - 3.0), (0.5, s - 1.5), (2.5, s)]),
            ],
        }
    }
}

fn short_weekday(weekday: Weekday) -> &'static str {
    match weekday {
        Weekday::Monday => "Mon",
        Weekday::Tuesday => "Tue",
        Weekday::Wednesday => "Wed",
        Weekday::Thursday => "Thu",
        Weekday::Friday => "Fri",
        Weekday::Saturday => "Sat",
        Weekday::Sunday => "Sun",
    }
}

fn repeat_label(rule: RepeatRule) -> String {
    match rule {
        RepeatRule::Every(interval) => match (interval.count.get(), interval.unit) {
            (1, Unit::Day) => "Daily".to_owned(),
            (1, Unit::Week) => "Weekly".to_owned(),
            (1, Unit::Month) => "Monthly".to_owned(),
            (1, Unit::Year) => "Yearly".to_owned(),
            _ => format!("Every {interval}"),
        },
        RepeatRule::After(interval) => format!("After {interval}"),
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PillLabel {
    pub icon: Option<PillIcon>,
    pub text: String,
}

pub fn pill_label(token: &str, today: Date) -> PillLabel {
    let (icon, text) = match PillFace::of(token) {
        PillFace::Scheduled(date) => (Some(PillIcon::Calendar), date_label(date, today)),
        PillFace::Due(date) => (
            Some(PillIcon::Flag),
            format!("Due {}", date_label(date, today)),
        ),
        PillFace::Repeat(rule) => (Some(PillIcon::Repeat), repeat_label(rule)),
        PillFace::Done(date) => (None, format!("✓ {}", date_label(date, today))),
        PillFace::Priority(Priority::High) => (None, "! High".to_owned()),
        PillFace::Priority(Priority::Med) => (None, "Med".to_owned()),
        PillFace::Priority(Priority::Low) => (None, "Low".to_owned()),
        PillFace::Tag | PillFace::Raw => (None, token.to_owned()),
    };
    PillLabel { icon, text }
}

pub fn date_label(date: Date, today: Date) -> String {
    if date == today {
        return "Today".to_owned();
    }
    if today.tomorrow().ok() == Some(date) {
        return "Tomorrow".to_owned();
    }
    let wd = short_weekday(date.weekday());
    let month = MONTHS[usize::from(date.month().unsigned_abs()) - 1];
    if date.year() == today.year() {
        format!("{wd} {month} {}", date.day())
    } else {
        format!("{wd} {month} {}, {}", date.day(), date.year())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PillState {
    Rest,
    Overdue,
    Today,
    High,
    Low,
    Tag,
    Done,
}

pub fn pill_state(token: &str, today: Date, tone: TaskTone) -> PillState {
    let face = PillFace::of(token);
    match face {
        PillFace::Tag => return PillState::Tag,
        PillFace::Done(_) => return PillState::Done,
        PillFace::Priority(Priority::Low) => return PillState::Low,
        _ if tone.is_struck() => return PillState::Rest,
        _ => {}
    }
    match face {
        PillFace::Due(date) if date < today => PillState::Overdue,
        PillFace::Due(date) | PillFace::Scheduled(date) if date == today => PillState::Today,
        PillFace::Priority(Priority::High) => PillState::High,
        _ => PillState::Rest,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use jiff::civil::date;

    const TODAY: Date = date(2026, 12, 13);

    #[test]
    fn date_labels_say_today_tomorrow_month_day_and_the_year_only_when_it_differs() {
        let cases = [
            (date(2026, 12, 13), "Today"),
            (date(2026, 12, 14), "Tomorrow"),
            (date(2026, 12, 12), "Sat Dec 12"),
            (date(2026, 12, 15), "Tue Dec 15"),
            (date(2026, 1, 1), "Thu Jan 1"),
            (date(2026, 12, 31), "Thu Dec 31"),
            (date(2027, 1, 1), "Fri Jan 1, 2027"),
            (date(2027, 12, 5), "Sun Dec 5, 2027"),
            (date(2025, 12, 13), "Sat Dec 13, 2025"),
            (date(9999, 12, 31), "Fri Dec 31, 9999"),
            (date(0, 2, 29), "Tue Feb 29, 0"),
        ];
        for (day, label) in cases {
            assert_eq!(date_label(day, TODAY), label, "{day}");
        }
        assert_eq!(date_label(date(2027, 1, 1), date(2026, 12, 31)), "Tomorrow");
        assert_eq!(date_label(date(2024, 2, 29), date(2024, 2, 28)), "Tomorrow");
        assert_eq!(date_label(date(9999, 12, 31), date(9999, 12, 31)), "Today");
        assert_eq!(
            date_label(date(9999, 12, 30), date(9999, 12, 31)),
            "Thu Dec 30"
        );
    }

    #[test]
    fn labels_format_dates_and_repeats_and_keep_priorities_tags_and_invalid_tokens_raw() {
        let label = |token: &str| pill_label(token, TODAY);
        let icon = |icon, text: &str| PillLabel {
            icon,
            text: text.to_owned(),
        };
        assert_eq!(
            label("@sched(2026-12-13)"),
            icon(Some(PillIcon::Calendar), "Today")
        );
        assert_eq!(
            label("@due(2026-12-14)"),
            icon(Some(PillIcon::Flag), "Due Tomorrow")
        );
        assert_eq!(
            label("@due(2026-12-05)"),
            icon(Some(PillIcon::Flag), "Due Sat Dec 5")
        );
        assert_eq!(
            label("@sched(2027-12-05)"),
            icon(Some(PillIcon::Calendar), "Sun Dec 5, 2027")
        );
        assert_eq!(label("@every(1w)"), icon(Some(PillIcon::Repeat), "Weekly"));
        assert_eq!(label("@every(1d)"), icon(Some(PillIcon::Repeat), "Daily"));
        assert_eq!(label("@every(1m)"), icon(Some(PillIcon::Repeat), "Monthly"));
        assert_eq!(label("@every(1y)"), icon(Some(PillIcon::Repeat), "Yearly"));
        assert_eq!(
            label("@every(2w)"),
            icon(Some(PillIcon::Repeat), "Every 2w")
        );
        assert_eq!(
            label("@after(1w)"),
            icon(Some(PillIcon::Repeat), "After 1w")
        );
        assert_eq!(
            label("@every(10d)"),
            icon(Some(PillIcon::Repeat), "Every 10d")
        );
        assert_eq!(label("@done(2026-12-13)"), icon(None, "✓ Today"));
        assert_eq!(label("@done(2026-12-01)"), icon(None, "✓ Tue Dec 1"));
        assert_eq!(label("@done(2027-12-14)"), icon(None, "✓ Tue Dec 14, 2027"));
        assert_eq!(label("!high"), icon(None, "! High"));
        assert_eq!(label("!med"), icon(None, "Med"));
        assert_eq!(label("!low"), icon(None, "Low"));
        for raw in [
            "#tag",
            "#a/b",
            "@due(2026-02-30)",
            "@sched(fri)",
            "@sched()",
            "@due(2026-12-5)",
            "@every(0w)",
            "@every(02w)",
            "@after(1x)",
            "@every(1w1d)",
            "@done(2026-02-30)",
            "@done()",
            "@foo(x)",
            "@due",
            "@due(2026-12-05",
            "!urgent",
            "",
        ] {
            assert_eq!(label(raw), icon(None, raw), "{raw:?}");
        }
    }

    #[test]
    fn known_names_with_a_bad_argument_are_invalid_and_unknown_names_are_plain() {
        for pill in [
            "@sched(2026-12-03)",
            "@due(2026-12-05)",
            "@every(2w)",
            "@after(1m)",
            "@every(1y)",
            "@done(2026-12-13)",
        ] {
            assert_eq!(token_class(pill), TokenClass::Pill, "{pill}");
        }
        for invalid in [
            "@due(2026-02-30)",
            "@due(2026-12-5)",
            "@due(26-12-05)",
            "@due(2026-12-05 )",
            "@due()",
            "@sched(fri)",
            "@sched(2026-13-01)",
            "@every(0w)",
            "@every(02w)",
            "@after(1x)",
            "@every(1w1d)",
            "@every(w)",
            "@every(2)",
            "@every(-1w)",
            "@after()",
            "@every(99999999999999999999d)",
            "@done(2026-02-30)",
            "@done(today)",
            "@done()",
        ] {
            assert_eq!(token_class(invalid), TokenClass::Invalid, "{invalid}");
        }
        for plain in [
            "@foo(x)",
            "@foo()",
            "@schedule(2026-12-03)",
            "@dues(2026-12-05)",
        ] {
            assert_eq!(token_class(plain), TokenClass::Plain, "{plain}");
        }
    }

    #[test]
    fn done_pills_stay_quiet_on_every_line_and_date() {
        for tone in [TaskTone::Active, TaskTone::Done, TaskTone::Cancelled] {
            for token in [
                "@done(2026-12-13)",
                "@done(2026-12-01)",
                "@done(2027-01-01)",
            ] {
                assert_eq!(pill_state(token, TODAY, tone), PillState::Done, "{token}");
            }
        }
    }

    #[test]
    fn faces_read_each_kind_through_the_vault_parsers() {
        assert_eq!(
            PillFace::of("@sched(2026-12-03)"),
            PillFace::Scheduled(date(2026, 12, 3))
        );
        assert_eq!(
            PillFace::of("@due(2026-12-05)"),
            PillFace::Due(date(2026, 12, 5))
        );
        assert!(matches!(
            PillFace::of("@every(1w)"),
            PillFace::Repeat(RepeatRule::Every(_))
        ));
        assert!(matches!(
            PillFace::of("@after(3m)"),
            PillFace::Repeat(RepeatRule::After(_))
        ));
        assert_eq!(PillFace::of("!high"), PillFace::Priority(Priority::High));
        assert_eq!(PillFace::of("!med"), PillFace::Priority(Priority::Med));
        assert_eq!(PillFace::of("!low"), PillFace::Priority(Priority::Low));
        assert_eq!(PillFace::of("#ml"), PillFace::Tag);
        assert_eq!(
            PillFace::of("@done(2026-12-14)"),
            PillFace::Done(date(2026, 12, 14))
        );
        assert_eq!(PillFace::of("@sched(2026-13-01)"), PillFace::Raw);
        assert_eq!(PillFace::of("@Due(2026-12-05)"), PillFace::Raw);
    }

    #[test]
    fn states_colour_overdue_today_high_low_and_tags_and_nothing_else() {
        let active = |token: &str| pill_state(token, TODAY, TaskTone::Active);
        assert_eq!(active("@due(2026-12-12)"), PillState::Overdue);
        assert_eq!(active("@due(2025-01-01)"), PillState::Overdue);
        assert_eq!(active("@due(2026-12-13)"), PillState::Today);
        assert_eq!(active("@due(2026-12-14)"), PillState::Rest);
        assert_eq!(active("@sched(2026-12-13)"), PillState::Today);
        assert_eq!(active("@sched(2026-12-12)"), PillState::Rest);
        assert_eq!(active("@sched(2026-12-14)"), PillState::Rest);
        assert_eq!(active("@every(1w)"), PillState::Rest);
        assert_eq!(active("@after(1w)"), PillState::Rest);
        assert_eq!(active("!high"), PillState::High);
        assert_eq!(active("!med"), PillState::Rest);
        assert_eq!(active("!low"), PillState::Low);
        assert_eq!(active("#home"), PillState::Tag);
        assert_eq!(active("@due(2026-02-30)"), PillState::Rest);
        assert_eq!(active("@foo(x)"), PillState::Rest);
    }

    #[test]
    fn done_and_cancelled_lines_drop_state_colours_but_keep_tag_fill_and_low_dashes() {
        for tone in [TaskTone::Done, TaskTone::Cancelled] {
            let struck = |token: &str| pill_state(token, TODAY, tone);
            assert_eq!(struck("@due(2026-12-12)"), PillState::Rest);
            assert_eq!(struck("@due(2026-12-13)"), PillState::Rest);
            assert_eq!(struck("@sched(2026-12-13)"), PillState::Rest);
            assert_eq!(struck("!high"), PillState::Rest);
            assert_eq!(struck("!low"), PillState::Low);
            assert_eq!(struck("#home"), PillState::Tag);
        }
    }

    #[test]
    fn icon_shapes_stay_inside_the_icon_square() {
        for icon in [PillIcon::Calendar, PillIcon::Flag, PillIcon::Repeat] {
            let shapes = icon.shapes();
            assert!(!shapes.is_empty());
            let inside = |x: f32, y: f32| {
                (0.0..=PILL_ICON_SIZE).contains(&x) && (0.0..=PILL_ICON_SIZE).contains(&y)
            };
            for shape in shapes {
                match shape {
                    IconShape::Outline { x, y, w, h, .. } | IconShape::Bar { x, y, w, h } => {
                        assert!(w > 0.0 && h > 0.0, "{icon:?}");
                        assert!(inside(x, y) && inside(x + w, y + h), "{icon:?}");
                    }
                    IconShape::Polygon(points) => {
                        assert!(points.len() >= 3, "{icon:?}");
                        assert!(points.iter().all(|&(x, y)| inside(x, y)), "{icon:?}");
                    }
                }
            }
        }
    }

    #[test]
    fn the_day_after_a_due_date_turns_it_from_today_to_overdue() {
        let token = "@due(2026-12-13)";
        let tomorrow = date(2026, 12, 14);
        assert_eq!(pill_state(token, TODAY, TaskTone::Active), PillState::Today);
        assert_eq!(
            pill_state(token, tomorrow, TaskTone::Active),
            PillState::Overdue
        );
        assert_eq!(pill_label(token, TODAY).text, "Due Today");
        assert_eq!(pill_label(token, tomorrow).text, "Due Sun Dec 13");
    }
}
