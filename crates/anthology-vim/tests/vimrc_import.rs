use anthology_vim::{
    ClipboardMode, CommandName, Key, KeyCode, MapMode, MapTarget, Modifiers, VimConfig,
    import_vimrc, parse_key_sequence,
};

#[test]
fn clipboard_unnamed_and_comma_lists_map_to_unnamedplus() {
    for line in [
        "set clipboard=unnamed",
        "set clipboard=unnamedplus",
        "set clipboard=unnamed,unnamedplus",
        "set clipboard=autoselect,unnamed",
        "set clipboard=unnamedplus,autoselect",
        "set clipboard+=unnamed",
        "set clipboard+=unnamedplus",
        "set clipboard^=unnamed",
        "set cb=unnamed",
        ":set clipboard=autoselect,unnamed,exclude:.*",
    ] {
        let imported = import_vimrc(line);
        assert_eq!(
            imported.config.clipboard,
            ClipboardMode::UnnamedPlus,
            "failed for {line:?}"
        );
        assert!(
            imported.warnings.is_empty(),
            "unexpected warnings for {line:?}: {:?}",
            imported.warnings
        );
        assert!(
            imported.toml.contains("clipboard = \"unnamedplus\""),
            "toml missing unnamedplus for {line:?}:\n{}",
            imported.toml
        );
        let parsed = VimConfig::parse_toml(&imported.toml, None).expect("round-trip toml");
        assert_eq!(parsed.config.clipboard, ClipboardMode::UnnamedPlus);
    }
}

#[test]
fn clipboard_empty_resets_to_separate_and_other_values_warn_without_failing() {
    let reset = import_vimrc("set clipboard=unnamed\nset clipboard=\n");
    assert_eq!(reset.config.clipboard, ClipboardMode::Separate);
    assert!(reset.warnings.is_empty());
    assert!(reset.toml.contains("clipboard = \"separate\""));

    let unsupported = import_vimrc("set clipboard=autoselect\n");
    assert_eq!(unsupported.config.clipboard, ClipboardMode::Separate);
    assert_eq!(unsupported.warnings.len(), 1);
    assert!(unsupported.warnings[0].contains("autoselect"));
}

#[test]
fn vimrc_import_maps_options_leader_and_non_recursive_bindings_and_reports_warnings() {
    let src = "\
\" user vimrc
let mapleader = \",\"
set ignorecase nosmartcase
set number relativenumber
set timeoutlen=300
set clipboard=autoselect,unnamed
set cursorline
nnoremap <silent> j gj
nnoremap j gk
inoremap jj <Esc>
vnoremap <leader>y \"+y
onoremap p ip
nnoremap <leader>s file.save
colorscheme desert
";
    let imported = import_vimrc(src);
    let leader = Key::char(',').expect("comma");
    assert_eq!(imported.config.leader, leader);
    assert!(imported.config.ignorecase);
    assert!(!imported.config.smartcase);
    assert!(imported.config.number);
    assert!(imported.config.relativenumber);
    assert_eq!(imported.config.timeout_ms, 300);
    assert_eq!(imported.config.clipboard, ClipboardMode::UnnamedPlus);

    let normal = imported
        .config
        .maps
        .get(&MapMode::Normal)
        .expect("normal maps");
    assert_eq!(normal.len(), 2);
    assert_eq!(normal[0].lhs, parse_key_sequence("j", leader).expect("j"));
    assert_eq!(
        normal[0].rhs,
        MapTarget::Keys(parse_key_sequence("gk", leader).expect("gk"))
    );
    assert_eq!(
        normal[1].lhs,
        parse_key_sequence("<leader>s", leader).expect("leader s")
    );
    assert_eq!(
        normal[1].rhs,
        MapTarget::Command(CommandName::new("file.save").expect("cmd"))
    );

    let insert = imported
        .config
        .maps
        .get(&MapMode::Insert)
        .expect("insert maps");
    assert_eq!(insert.len(), 1);
    assert_eq!(
        insert[0].rhs,
        MapTarget::Keys(vec![Key::new(KeyCode::Esc, Modifiers::NONE).expect("esc")])
    );

    let visual = imported
        .config
        .maps
        .get(&MapMode::Visual)
        .expect("visual maps");
    assert_eq!(visual.len(), 1);

    let op = imported
        .config
        .maps
        .get(&MapMode::OperatorPending)
        .expect("op maps");
    assert_eq!(op.len(), 1);

    assert_eq!(imported.warnings.len(), 3);
    assert!(imported.warnings.iter().any(|w| w.contains("cursorline")));
    assert!(imported.warnings.iter().any(|w| w.contains("colorscheme")));
    assert!(imported.warnings.iter().any(|w| w.contains("shadowed")));

    let round_trip = VimConfig::parse_toml(&imported.toml, None).expect("canonical toml");
    assert_eq!(round_trip.config, imported.config);
}
