use std::time::Duration;

use jiff::tz::TimeZone;
use jiff::{Timestamp, ZonedDateTime};

pub fn local_now() -> ZonedDateTime {
    #[allow(clippy::disallowed_methods)]
    let now = Timestamp::now();
    now.to_zoned_datetime(TimeZone::system())
}

pub fn until_next_local_midnight(now: &ZonedDateTime) -> Option<Duration> {
    let next_day = now.date().tomorrow().ok()?;
    let midnight = next_day.to_zoned_datetime(now.time_zone().clone()).ok()?;
    let wait = now.timestamp().duration_until(midnight.timestamp());
    Duration::try_from(wait).ok()
}

#[cfg(test)]
mod tests {
    use super::*;
    use jiff::civil::date;

    fn at(tz: &TimeZone, y: i16, mo: i8, d: i8, h: i8, mi: i8, s: i8) -> ZonedDateTime {
        date(y, mo, d)
            .at(h, mi, s, 0)
            .to_zoned_datetime(tz.clone())
            .expect("valid local time")
    }

    #[test]
    fn the_wait_ends_exactly_when_the_local_date_turns_over() {
        let zones = [
            TimeZone::UTC,
            TimeZone::posix("EST5EDT,M3.2.0,M11.1.0").expect("posix zone"),
            TimeZone::posix("<-03>3<-02>,M9.1.6/24,M4.1.6/24").expect("posix zone"),
            TimeZone::posix("<+14>-14").expect("posix zone"),
        ];
        let instants = [
            (2026, 12, 13, 23, 59, 59),
            (2026, 12, 13, 0, 0, 0),
            (2026, 12, 13, 12, 30, 0),
            (2026, 12, 31, 23, 0, 0),
            (2026, 3, 7, 22, 0, 0),
            (2026, 3, 8, 1, 0, 0),
            (2026, 10, 31, 23, 30, 0),
            (2026, 9, 5, 22, 0, 0),
            (2026, 4, 4, 23, 30, 0),
            (2024, 2, 28, 23, 0, 0),
        ];
        for tz in &zones {
            for (y, mo, d, h, mi, s) in instants {
                let now = at(tz, y, mo, d, h, mi, s);
                let wait = until_next_local_midnight(&now).expect("a next day");
                let then = now
                    .timestamp()
                    .checked_add(jiff::SignedDuration::try_from(wait).expect("fits"))
                    .expect("in range")
                    .to_zoned_datetime(tz.clone());
                let just_before = then
                    .timestamp()
                    .checked_sub(jiff::SignedDuration::from_nanos(1))
                    .expect("in range")
                    .to_zoned_datetime(tz.clone());
                assert_eq!(then.date(), now.date().tomorrow().expect("tomorrow"));
                assert_eq!(just_before.date(), now.date(), "{now}");
                assert!(wait > Duration::ZERO, "{now}");
            }
        }
    }

    #[test]
    fn one_second_before_midnight_waits_one_second() {
        let now = at(&TimeZone::UTC, 2026, 12, 13, 23, 59, 59);
        assert_eq!(
            until_next_local_midnight(&now),
            Some(Duration::from_secs(1))
        );
    }

    #[test]
    fn the_last_representable_day_has_no_next_midnight() {
        let far_east = TimeZone::posix("<+14>-14").expect("posix zone");
        let now = at(&far_east, 9999, 12, 31, 11, 0, 0);
        assert_eq!(until_next_local_midnight(&now), None);
    }
}
