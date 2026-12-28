use jiff::Timestamp;
use jiff::civil::Date;
use jiff::tz::TimeZone;

pub fn local_today() -> Date {
    #[allow(clippy::disallowed_methods)]
    let now = Timestamp::now();
    now.to_zoned_datetime(TimeZone::system()).date()
}

pub fn now_nanos() -> i128 {
    #[allow(clippy::disallowed_methods)]
    let now = Timestamp::now();
    now.as_nanosecond()
}
