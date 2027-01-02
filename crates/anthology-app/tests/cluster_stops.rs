use anthology_app::cluster_stops;

fn widths(stops: &[f32]) -> Vec<f32> {
    stops.windows(2).map(|pair| pair[1] - pair[0]).collect()
}

#[test]
fn left_to_right_stops_are_the_glyph_positions() {
    let glyphs = [(0, 0.0), (1, 9.7), (2, 14.77), (3, 19.84)];
    let stops = cluster_stops(glyphs, 24.94, &[0, 1, 2, 3, 4]);
    assert_eq!(stops, [0.0, 9.7, 14.77, 19.84, 24.94]);
}

#[test]
fn a_mark_or_second_glyph_belongs_to_its_cluster() {
    let glyphs = [(0, 0.0), (1, 7.0), (2, 8.0), (4, 9.0)];
    let stops = cluster_stops(glyphs, 15.0, &[0, 1, 4, 5]);
    assert_eq!(stops, [0.0, 7.0, 9.0, 15.0]);
}

#[test]
fn the_letters_of_a_ligature_share_its_width() {
    let office = [(0, 0.0), (1, 10.0), (4, 28.0), (5, 36.0)];
    let stops = cluster_stops(office, 46.0, &[0, 1, 2, 3, 4, 5, 6]);
    assert_eq!(stops, [0.0, 10.0, 16.0, 22.0, 28.0, 36.0, 46.0]);
    let at_end = cluster_stops([(0, 0.0)], 10.0, &[0, 1, 2]);
    assert_eq!(at_end, [0.0, 5.0, 10.0]);
}

#[test]
fn right_to_left_letters_keep_their_own_widths() {
    let glyphs = [(6, 0.0), (4, 11.0), (2, 16.0), (0, 25.0)];
    let stops = cluster_stops(glyphs, 37.0, &[0, 2, 4, 6, 8]);
    assert_eq!(widths(&stops), [12.0, 9.0, 5.0, 11.0]);
}

#[test]
fn right_to_left_words_in_a_left_to_right_line_keep_every_width() {
    let glyphs = [
        (0, 0.0),
        (1, 9.0),
        (4, 13.0),
        (2, 20.0),
        (6, 32.0),
        (7, 36.0),
    ];
    let stops = cluster_stops(glyphs, 46.0, &[0, 1, 2, 4, 6, 7, 8]);
    assert_eq!(widths(&stops), [9.0, 4.0, 12.0, 7.0, 4.0, 10.0]);
    assert_eq!(stops.last(), Some(&46.0));
}

#[test]
fn a_right_to_left_ligature_is_shared_by_its_letters() {
    let glyphs = [(4, 0.0), (0, 8.0)];
    let stops = cluster_stops(glyphs, 20.0, &[0, 2, 4, 6]);
    assert_eq!(widths(&stops), [6.0, 6.0, 8.0]);
}

#[test]
fn stops_never_go_back_and_cover_every_offset() {
    assert!(cluster_stops([], 0.0, &[]).is_empty());
    assert_eq!(cluster_stops([], 0.0, &[0]), [0.0]);
    assert_eq!(cluster_stops([(0, 0.0)], 5.0, &[0, 1]), [0.0, 5.0]);
    let odd = [(0, 0.0), (1, 8.0), (2, 6.0), (3, f32::NAN)];
    let stops = cluster_stops(odd, 20.0, &[0, 1, 2, 3, 4]);
    assert_eq!(stops.len(), 5);
    assert!(stops.iter().all(|x| x.is_finite()));
    assert!(stops.windows(2).all(|pair| pair[0] <= pair[1]), "{stops:?}");
}

#[test]
fn a_glyph_drawn_back_does_not_move_the_stops_after_it() {
    let glyphs = [(0, 0.0), (1, 8.0), (2, 6.0), (3, 14.0)];
    let stops = cluster_stops(glyphs, 20.0, &[0, 1, 2, 3, 4]);
    assert_eq!(stops, [0.0, 8.0, 8.0, 14.0, 20.0]);
}
