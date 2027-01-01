use anthology_app::{DatePopoverKind, DatePopoverPreview, DatePopoverState};
use jiff::civil::{Date, date};

const TODAY: Date = date(2026, 12, 15);

fn token_state(raw: &str, sched: Option<Date>) -> DatePopoverState {
    DatePopoverState::for_token(0..raw.len(), raw, TODAY, sched)
}

#[test]
fn repeat_kind_reads_a_bare_interval_or_weekday_as_a_repeat() {
    for (query, expected) in [
        ("2w", "@every(2w) @sched(2026-12-15)"),
        ("mon", "@every(1w) @sched(2026-12-21)"),
        ("every 3d", "@every(3d) @sched(2026-12-15)"),
        ("after 1m", "@after(1m)"),
    ] {
        let mut pop = DatePopoverState::for_inline_at(0, TODAY, None);
        pop.set_kind(DatePopoverKind::Repeat);
        pop.set_query(query);
        assert_eq!(pop.canonical_token().as_deref(), Some(expected), "{query}");
    }
}

#[test]
fn repeat_kind_never_writes_a_plain_date() {
    for query in ["tomorrow", "2026-12-20", "+3d", "dec 5"] {
        let mut pop = DatePopoverState::for_inline_at(0, TODAY, None);
        pop.set_kind(DatePopoverKind::Repeat);
        pop.set_query(query);
        assert!(
            matches!(pop.preview(), DatePopoverPreview::Invalid { .. }),
            "{query}: {:?}",
            pop.preview()
        );
    }
}

#[test]
fn an_invalid_repeat_offers_no_dates() {
    for raw in ["@every(0w)", "@after(x)", "@every()"] {
        let pop = token_state(raw, None);
        assert!(matches!(pop.preview(), DatePopoverPreview::Invalid { .. }));
        assert_eq!(pop.suggestions(), Vec::new(), "{raw}");
    }
}
