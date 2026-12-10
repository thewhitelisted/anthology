use anthology_text::VisualKind;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    Normal,
    Insert,
    Visual(VisualKind),
    OperatorPending,
    Replace,
    Search,
    CommandLine,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MapMode {
    Normal,
    Insert,
    Visual,
    OperatorPending,
}

impl Mode {
    pub fn map_mode(self) -> Option<MapMode> {
        match self {
            Mode::Normal => Some(MapMode::Normal),
            Mode::Insert | Mode::Replace => Some(MapMode::Insert),
            Mode::Visual(_) => Some(MapMode::Visual),
            Mode::OperatorPending => Some(MapMode::OperatorPending),
            Mode::Search | Mode::CommandLine => None,
        }
    }
}
