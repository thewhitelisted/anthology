pub fn cluster_stops(
    glyphs: impl IntoIterator<Item = (usize, f32)>,
    line_width: f32,
    offsets: &[usize],
) -> Vec<f32> {
    let Some(clusters) = offsets.len().checked_sub(1) else {
        return Vec::new();
    };
    let mut widths = vec![None::<f64>; clusters];
    let mut glyphs = glyphs.into_iter().peekable();
    while let Some((index, x)) = glyphs.next() {
        let end = glyphs.peek().map_or(line_width, |(_, next)| *next);
        let advance = f64::from(end) - f64::from(x);
        let cluster = offsets.partition_point(|&offset| offset <= index);
        if advance.is_finite()
            && let Some(width) = cluster.checked_sub(1).and_then(|at| widths.get_mut(at))
        {
            *width = Some(width.unwrap_or(0.0) + advance);
        }
    }

    let mut stops = Vec::with_capacity(offsets.len());
    let mut pen = 0.0_f64;
    let mut last = 0.0_f32;
    stops.push(last);
    for letters in widths.chunk_by(|_, next| next.is_none()) {
        let width = letters[0].unwrap_or(0.0);
        for letter in 1..=letters.len() {
            let x = pen + width * letter as f64 / letters.len() as f64;
            last = last.max(x as f32);
            stops.push(last);
        }
        pen += width;
    }
    stops
}
