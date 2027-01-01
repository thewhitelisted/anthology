mod support;

use anthology_math::{MathFont, MathPrimitive, MathStyle, render_math};
use support::FONTS;

fn code_points(tex: &str) -> String {
    let rendered = render_math(tex, MathStyle::Inline, 20.0, &FONTS)
        .unwrap_or_else(|err| panic!("{tex} renders: {err:?}"));
    rendered
        .primitives
        .iter()
        .map(|primitive| match primitive {
            MathPrimitive::GlyphRun {
                text,
                font: MathFont::Math,
                ..
            } => text.as_str(),
            other => panic!("{tex} paints {other:?}"),
        })
        .collect()
}

const LETTERS: &str = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ";
const DIGITS: &str = "0123456789";
const GREEK: [&str; 42] = [
    "Gamma",
    "Delta",
    "Theta",
    "Lambda",
    "Xi",
    "Pi",
    "Sigma",
    "Upsilon",
    "Phi",
    "Psi",
    "Omega",
    "nabla",
    "alpha",
    "beta",
    "gamma",
    "delta",
    "epsilon",
    "varepsilon",
    "zeta",
    "eta",
    "theta",
    "vartheta",
    "iota",
    "kappa",
    "lambda",
    "mu",
    "nu",
    "xi",
    "pi",
    "varpi",
    "rho",
    "varrho",
    "sigma",
    "varsigma",
    "tau",
    "upsilon",
    "phi",
    "varphi",
    "chi",
    "psi",
    "omega",
    "partial",
];

const TEX_COMMANDS: [(&str, char); 129] = [
    ("Delta", '\u{0394}'),
    ("Gamma", '\u{0393}'),
    ("Im", '\u{2111}'),
    ("Lambda", '\u{039B}'),
    ("Leftarrow", '\u{21D0}'),
    ("Leftrightarrow", '\u{21D4}'),
    ("Omega", '\u{03A9}'),
    ("Phi", '\u{03A6}'),
    ("Pi", '\u{03A0}'),
    ("Psi", '\u{03A8}'),
    ("Re", '\u{211C}'),
    ("Rightarrow", '\u{21D2}'),
    ("Sigma", '\u{03A3}'),
    ("Theta", '\u{0398}'),
    ("Upsilon", '\u{03A5}'),
    ("Vert", '\u{2016}'),
    ("Xi", '\u{039E}'),
    ("aleph", '\u{2135}'),
    ("alpha", '\u{1D6FC}'),
    ("angle", '\u{2220}'),
    ("approx", '\u{2248}'),
    ("ast", '\u{2217}'),
    ("because", '\u{2235}'),
    ("beta", '\u{1D6FD}'),
    ("bot", '\u{22A5}'),
    ("bullet", '\u{2022}'),
    ("cap", '\u{2229}'),
    ("cdot", '\u{22C5}'),
    ("cdots", '\u{22EF}'),
    ("chi", '\u{1D712}'),
    ("circ", '\u{2218}'),
    ("cong", '\u{2245}'),
    ("cup", '\u{222A}'),
    ("dagger", '\u{2020}'),
    ("ddagger", '\u{2021}'),
    ("ddots", '\u{22F1}'),
    ("delta", '\u{1D6FF}'),
    ("div", '\u{00F7}'),
    ("dots", '\u{2026}'),
    ("ell", '\u{2113}'),
    ("emptyset", '\u{2205}'),
    ("epsilon", '\u{1D716}'),
    ("equiv", '\u{2261}'),
    ("eta", '\u{1D702}'),
    ("exists", '\u{2203}'),
    ("forall", '\u{2200}'),
    ("gamma", '\u{1D6FE}'),
    ("ge", '\u{2265}'),
    ("geq", '\u{2265}'),
    ("gets", '\u{2190}'),
    ("hbar", '\u{210F}'),
    ("iff", '\u{27FA}'),
    ("implies", '\u{27F9}'),
    ("in", '\u{2208}'),
    ("infty", '\u{221E}'),
    ("iota", '\u{1D704}'),
    ("kappa", '\u{1D705}'),
    ("lambda", '\u{1D706}'),
    ("land", '\u{2227}'),
    ("langle", '\u{27E8}'),
    ("lceil", '\u{2308}'),
    ("ldots", '\u{2026}'),
    ("le", '\u{2264}'),
    ("leftarrow", '\u{2190}'),
    ("leftrightarrow", '\u{2194}'),
    ("leq", '\u{2264}'),
    ("lfloor", '\u{230A}'),
    ("lnot", '\u{00AC}'),
    ("lor", '\u{2228}'),
    ("mapsto", '\u{21A6}'),
    ("mid", '\u{2223}'),
    ("mp", '\u{2213}'),
    ("mu", '\u{1D707}'),
    ("nabla", '\u{2207}'),
    ("ne", '\u{2260}'),
    ("neg", '\u{00AC}'),
    ("neq", '\u{2260}'),
    ("nexists", '\u{2204}'),
    ("ni", '\u{220B}'),
    ("notin", '\u{2209}'),
    ("nu", '\u{1D708}'),
    ("omega", '\u{1D714}'),
    ("oplus", '\u{2295}'),
    ("otimes", '\u{2297}'),
    ("parallel", '\u{2225}'),
    ("partial", '\u{1D715}'),
    ("perp", '\u{27C2}'),
    ("phi", '\u{1D719}'),
    ("pi", '\u{1D70B}'),
    ("pm", '\u{00B1}'),
    ("prime", '\u{2032}'),
    ("propto", '\u{221D}'),
    ("psi", '\u{1D713}'),
    ("rangle", '\u{27E9}'),
    ("rceil", '\u{2309}'),
    ("rfloor", '\u{230B}'),
    ("rho", '\u{1D70C}'),
    ("rightarrow", '\u{2192}'),
    ("setminus", '\u{2216}'),
    ("sigma", '\u{1D70E}'),
    ("sim", '\u{223C}'),
    ("simeq", '\u{2243}'),
    ("star", '\u{22C6}'),
    ("subset", '\u{2282}'),
    ("subseteq", '\u{2286}'),
    ("supset", '\u{2283}'),
    ("supseteq", '\u{2287}'),
    ("tau", '\u{1D70F}'),
    ("therefore", '\u{2234}'),
    ("theta", '\u{1D703}'),
    ("times", '\u{00D7}'),
    ("to", '\u{2192}'),
    ("top", '\u{22A4}'),
    ("triangle", '\u{25B3}'),
    ("upsilon", '\u{1D710}'),
    ("varepsilon", '\u{1D700}'),
    ("varnothing", '\u{2205}'),
    ("varphi", '\u{1D711}'),
    ("varpi", '\u{1D71B}'),
    ("varrho", '\u{1D71A}'),
    ("varsigma", '\u{1D70D}'),
    ("vartheta", '\u{1D717}'),
    ("vdots", '\u{22EE}'),
    ("vee", '\u{2228}'),
    ("vert", '|'),
    ("wedge", '\u{2227}'),
    ("wp", '\u{2118}'),
    ("xi", '\u{1D709}'),
    ("zeta", '\u{1D701}'),
];

const TEX_LETTERS: [(&str, &str); 8] = [
    (
        "",
        "\u{1D44E}\u{1D44F}\u{1D450}\u{1D451}\u{1D452}\u{1D453}\u{1D454}\u{210E}\u{1D456}\u{1D457}\u{1D458}\u{1D459}\u{1D45A}\u{1D45B}\u{1D45C}\u{1D45D}\u{1D45E}\u{1D45F}\u{1D460}\u{1D461}\u{1D462}\u{1D463}\u{1D464}\u{1D465}\u{1D466}\u{1D467}\u{1D434}\u{1D435}\u{1D436}\u{1D437}\u{1D438}\u{1D439}\u{1D43A}\u{1D43B}\u{1D43C}\u{1D43D}\u{1D43E}\u{1D43F}\u{1D440}\u{1D441}\u{1D442}\u{1D443}\u{1D444}\u{1D445}\u{1D446}\u{1D447}\u{1D448}\u{1D449}\u{1D44A}\u{1D44B}\u{1D44C}\u{1D44D}",
    ),
    (
        "mathbf",
        "\u{1D41A}\u{1D41B}\u{1D41C}\u{1D41D}\u{1D41E}\u{1D41F}\u{1D420}\u{1D421}\u{1D422}\u{1D423}\u{1D424}\u{1D425}\u{1D426}\u{1D427}\u{1D428}\u{1D429}\u{1D42A}\u{1D42B}\u{1D42C}\u{1D42D}\u{1D42E}\u{1D42F}\u{1D430}\u{1D431}\u{1D432}\u{1D433}\u{1D400}\u{1D401}\u{1D402}\u{1D403}\u{1D404}\u{1D405}\u{1D406}\u{1D407}\u{1D408}\u{1D409}\u{1D40A}\u{1D40B}\u{1D40C}\u{1D40D}\u{1D40E}\u{1D40F}\u{1D410}\u{1D411}\u{1D412}\u{1D413}\u{1D414}\u{1D415}\u{1D416}\u{1D417}\u{1D418}\u{1D419}",
    ),
    (
        "mathsf",
        "\u{1D5BA}\u{1D5BB}\u{1D5BC}\u{1D5BD}\u{1D5BE}\u{1D5BF}\u{1D5C0}\u{1D5C1}\u{1D5C2}\u{1D5C3}\u{1D5C4}\u{1D5C5}\u{1D5C6}\u{1D5C7}\u{1D5C8}\u{1D5C9}\u{1D5CA}\u{1D5CB}\u{1D5CC}\u{1D5CD}\u{1D5CE}\u{1D5CF}\u{1D5D0}\u{1D5D1}\u{1D5D2}\u{1D5D3}\u{1D5A0}\u{1D5A1}\u{1D5A2}\u{1D5A3}\u{1D5A4}\u{1D5A5}\u{1D5A6}\u{1D5A7}\u{1D5A8}\u{1D5A9}\u{1D5AA}\u{1D5AB}\u{1D5AC}\u{1D5AD}\u{1D5AE}\u{1D5AF}\u{1D5B0}\u{1D5B1}\u{1D5B2}\u{1D5B3}\u{1D5B4}\u{1D5B5}\u{1D5B6}\u{1D5B7}\u{1D5B8}\u{1D5B9}",
    ),
    (
        "mathtt",
        "\u{1D68A}\u{1D68B}\u{1D68C}\u{1D68D}\u{1D68E}\u{1D68F}\u{1D690}\u{1D691}\u{1D692}\u{1D693}\u{1D694}\u{1D695}\u{1D696}\u{1D697}\u{1D698}\u{1D699}\u{1D69A}\u{1D69B}\u{1D69C}\u{1D69D}\u{1D69E}\u{1D69F}\u{1D6A0}\u{1D6A1}\u{1D6A2}\u{1D6A3}\u{1D670}\u{1D671}\u{1D672}\u{1D673}\u{1D674}\u{1D675}\u{1D676}\u{1D677}\u{1D678}\u{1D679}\u{1D67A}\u{1D67B}\u{1D67C}\u{1D67D}\u{1D67E}\u{1D67F}\u{1D680}\u{1D681}\u{1D682}\u{1D683}\u{1D684}\u{1D685}\u{1D686}\u{1D687}\u{1D688}\u{1D689}",
    ),
    (
        "mathbb",
        "\u{1D552}\u{1D553}\u{1D554}\u{1D555}\u{1D556}\u{1D557}\u{1D558}\u{1D559}\u{1D55A}\u{1D55B}\u{1D55C}\u{1D55D}\u{1D55E}\u{1D55F}\u{1D560}\u{1D561}\u{1D562}\u{1D563}\u{1D564}\u{1D565}\u{1D566}\u{1D567}\u{1D568}\u{1D569}\u{1D56A}\u{1D56B}\u{1D538}\u{1D539}\u{2102}\u{1D53B}\u{1D53C}\u{1D53D}\u{1D53E}\u{210D}\u{1D540}\u{1D541}\u{1D542}\u{1D543}\u{1D544}\u{2115}\u{1D546}\u{2119}\u{211A}\u{211D}\u{1D54A}\u{1D54B}\u{1D54C}\u{1D54D}\u{1D54E}\u{1D54F}\u{1D550}\u{2124}",
    ),
    (
        "mathcal",
        "\u{1D4B6}\u{1D4B7}\u{1D4B8}\u{1D4B9}\u{212F}\u{1D4BB}\u{210A}\u{1D4BD}\u{1D4BE}\u{1D4BF}\u{1D4C0}\u{1D4C1}\u{1D4C2}\u{1D4C3}\u{2134}\u{1D4C5}\u{1D4C6}\u{1D4C7}\u{1D4C8}\u{1D4C9}\u{1D4CA}\u{1D4CB}\u{1D4CC}\u{1D4CD}\u{1D4CE}\u{1D4CF}\u{1D49C}\u{212C}\u{1D49E}\u{1D49F}\u{2130}\u{2131}\u{1D4A2}\u{210B}\u{2110}\u{1D4A5}\u{1D4A6}\u{2112}\u{2133}\u{1D4A9}\u{1D4AA}\u{1D4AB}\u{1D4AC}\u{211B}\u{1D4AE}\u{1D4AF}\u{1D4B0}\u{1D4B1}\u{1D4B2}\u{1D4B3}\u{1D4B4}\u{1D4B5}",
    ),
    (
        "mathscr",
        "\u{1D4B6}\u{1D4B7}\u{1D4B8}\u{1D4B9}\u{212F}\u{1D4BB}\u{210A}\u{1D4BD}\u{1D4BE}\u{1D4BF}\u{1D4C0}\u{1D4C1}\u{1D4C2}\u{1D4C3}\u{2134}\u{1D4C5}\u{1D4C6}\u{1D4C7}\u{1D4C8}\u{1D4C9}\u{1D4CA}\u{1D4CB}\u{1D4CC}\u{1D4CD}\u{1D4CE}\u{1D4CF}\u{1D49C}\u{212C}\u{1D49E}\u{1D49F}\u{2130}\u{2131}\u{1D4A2}\u{210B}\u{2110}\u{1D4A5}\u{1D4A6}\u{2112}\u{2133}\u{1D4A9}\u{1D4AA}\u{1D4AB}\u{1D4AC}\u{211B}\u{1D4AE}\u{1D4AF}\u{1D4B0}\u{1D4B1}\u{1D4B2}\u{1D4B3}\u{1D4B4}\u{1D4B5}",
    ),
    (
        "mathfrak",
        "\u{1D51E}\u{1D51F}\u{1D520}\u{1D521}\u{1D522}\u{1D523}\u{1D524}\u{1D525}\u{1D526}\u{1D527}\u{1D528}\u{1D529}\u{1D52A}\u{1D52B}\u{1D52C}\u{1D52D}\u{1D52E}\u{1D52F}\u{1D530}\u{1D531}\u{1D532}\u{1D533}\u{1D534}\u{1D535}\u{1D536}\u{1D537}\u{1D504}\u{1D505}\u{212D}\u{1D507}\u{1D508}\u{1D509}\u{1D50A}\u{210C}\u{2111}\u{1D50D}\u{1D50E}\u{1D50F}\u{1D510}\u{1D511}\u{1D512}\u{1D513}\u{1D514}\u{211C}\u{1D516}\u{1D517}\u{1D518}\u{1D519}\u{1D51A}\u{1D51B}\u{1D51C}\u{2128}",
    ),
];

const TEX_DIGITS: [(&str, &str); 8] = [
    ("", "0123456789"),
    (
        "mathbf",
        "\u{1D7CE}\u{1D7CF}\u{1D7D0}\u{1D7D1}\u{1D7D2}\u{1D7D3}\u{1D7D4}\u{1D7D5}\u{1D7D6}\u{1D7D7}",
    ),
    (
        "mathsf",
        "\u{1D7E2}\u{1D7E3}\u{1D7E4}\u{1D7E5}\u{1D7E6}\u{1D7E7}\u{1D7E8}\u{1D7E9}\u{1D7EA}\u{1D7EB}",
    ),
    (
        "mathtt",
        "\u{1D7F6}\u{1D7F7}\u{1D7F8}\u{1D7F9}\u{1D7FA}\u{1D7FB}\u{1D7FC}\u{1D7FD}\u{1D7FE}\u{1D7FF}",
    ),
    (
        "mathbb",
        "\u{1D7D8}\u{1D7D9}\u{1D7DA}\u{1D7DB}\u{1D7DC}\u{1D7DD}\u{1D7DE}\u{1D7DF}\u{1D7E0}\u{1D7E1}",
    ),
    ("mathcal", "0123456789"),
    ("mathscr", "0123456789"),
    ("mathfrak", "0123456789"),
];

const TEX_GREEK: [(&str, &str); 7] = [
    (
        "mathbf",
        "\u{1D6AA}\u{1D6AB}\u{1D6AF}\u{1D6B2}\u{1D6B5}\u{1D6B7}\u{1D6BA}\u{1D6BC}\u{1D6BD}\u{1D6BF}\u{1D6C0}\u{1D6C1}\u{1D736}\u{1D737}\u{1D738}\u{1D739}\u{1D750}\u{1D73A}\u{1D73B}\u{1D73C}\u{1D73D}\u{1D751}\u{1D73E}\u{1D73F}\u{1D740}\u{1D741}\u{1D742}\u{1D743}\u{1D745}\u{1D755}\u{1D746}\u{1D754}\u{1D748}\u{1D747}\u{1D749}\u{1D74A}\u{1D753}\u{1D74B}\u{1D74C}\u{1D74D}\u{1D74E}\u{1D74F}",
    ),
    (
        "mathsf",
        "\u{0393}\u{0394}\u{0398}\u{039B}\u{039E}\u{03A0}\u{03A3}\u{03A5}\u{03A6}\u{03A8}\u{03A9}\u{2207}\u{1D6FC}\u{1D6FD}\u{1D6FE}\u{1D6FF}\u{1D716}\u{1D700}\u{1D701}\u{1D702}\u{1D703}\u{1D717}\u{1D704}\u{1D705}\u{1D706}\u{1D707}\u{1D708}\u{1D709}\u{1D70B}\u{1D71B}\u{1D70C}\u{1D71A}\u{1D70E}\u{1D70D}\u{1D70F}\u{1D710}\u{1D719}\u{1D711}\u{1D712}\u{1D713}\u{1D714}\u{1D715}",
    ),
    (
        "mathtt",
        "\u{0393}\u{0394}\u{0398}\u{039B}\u{039E}\u{03A0}\u{03A3}\u{03A5}\u{03A6}\u{03A8}\u{03A9}\u{2207}\u{1D6FC}\u{1D6FD}\u{1D6FE}\u{1D6FF}\u{1D716}\u{1D700}\u{1D701}\u{1D702}\u{1D703}\u{1D717}\u{1D704}\u{1D705}\u{1D706}\u{1D707}\u{1D708}\u{1D709}\u{1D70B}\u{1D71B}\u{1D70C}\u{1D71A}\u{1D70E}\u{1D70D}\u{1D70F}\u{1D710}\u{1D719}\u{1D711}\u{1D712}\u{1D713}\u{1D714}\u{1D715}",
    ),
    (
        "mathbb",
        "\u{213E}\u{0394}\u{0398}\u{039B}\u{039E}\u{213F}\u{03A3}\u{03A5}\u{03A6}\u{03A8}\u{03A9}\u{2207}\u{1D6FC}\u{1D6FD}\u{213D}\u{1D6FF}\u{1D716}\u{1D700}\u{1D701}\u{1D702}\u{1D703}\u{1D717}\u{1D704}\u{1D705}\u{1D706}\u{1D707}\u{1D708}\u{1D709}\u{213C}\u{1D71B}\u{1D70C}\u{1D71A}\u{1D70E}\u{1D70D}\u{1D70F}\u{1D710}\u{1D719}\u{1D711}\u{1D712}\u{1D713}\u{1D714}\u{1D715}",
    ),
    (
        "mathcal",
        "\u{0393}\u{0394}\u{0398}\u{039B}\u{039E}\u{03A0}\u{03A3}\u{03A5}\u{03A6}\u{03A8}\u{03A9}\u{2207}\u{1D6FC}\u{1D6FD}\u{1D6FE}\u{1D6FF}\u{1D716}\u{1D700}\u{1D701}\u{1D702}\u{1D703}\u{1D717}\u{1D704}\u{1D705}\u{1D706}\u{1D707}\u{1D708}\u{1D709}\u{1D70B}\u{1D71B}\u{1D70C}\u{1D71A}\u{1D70E}\u{1D70D}\u{1D70F}\u{1D710}\u{1D719}\u{1D711}\u{1D712}\u{1D713}\u{1D714}\u{1D715}",
    ),
    (
        "mathscr",
        "\u{0393}\u{0394}\u{0398}\u{039B}\u{039E}\u{03A0}\u{03A3}\u{03A5}\u{03A6}\u{03A8}\u{03A9}\u{2207}\u{1D6FC}\u{1D6FD}\u{1D6FE}\u{1D6FF}\u{1D716}\u{1D700}\u{1D701}\u{1D702}\u{1D703}\u{1D717}\u{1D704}\u{1D705}\u{1D706}\u{1D707}\u{1D708}\u{1D709}\u{1D70B}\u{1D71B}\u{1D70C}\u{1D71A}\u{1D70E}\u{1D70D}\u{1D70F}\u{1D710}\u{1D719}\u{1D711}\u{1D712}\u{1D713}\u{1D714}\u{1D715}",
    ),
    (
        "mathfrak",
        "\u{0393}\u{0394}\u{0398}\u{039B}\u{039E}\u{03A0}\u{03A3}\u{03A5}\u{03A6}\u{03A8}\u{03A9}\u{2207}\u{1D6FC}\u{1D6FD}\u{1D6FE}\u{1D6FF}\u{1D716}\u{1D700}\u{1D701}\u{1D702}\u{1D703}\u{1D717}\u{1D704}\u{1D705}\u{1D706}\u{1D707}\u{1D708}\u{1D709}\u{1D70B}\u{1D71B}\u{1D70C}\u{1D71A}\u{1D70E}\u{1D70D}\u{1D70F}\u{1D710}\u{1D719}\u{1D711}\u{1D712}\u{1D713}\u{1D714}\u{1D715}",
    ),
];

const TEX_OPERATORS: [(&str, char); 20] = [
    ("+", '+'),
    ("-", '\u{2212}'),
    ("=", '='),
    ("<", '<'),
    (">", '>'),
    (":", '\u{2236}'),
    (";", ';'),
    (",", ','),
    (".", '.'),
    ("!", '!'),
    ("?", '?'),
    ("/", '/'),
    ("*", '\u{2217}'),
    ("|", '|'),
    ("(", '('),
    (")", ')'),
    ("[", '['),
    ("]", ']'),
    ("\\{", '{'),
    ("\\|", '\u{2016}'),
];

fn styled(command: &str, body: &str) -> String {
    if command.is_empty() {
        body.to_owned()
    } else {
        format!("\\{command}{{{body}}}")
    }
}

#[test]
fn commands_paint_the_code_points_tex_paints() {
    for (command, expected) in TEX_COMMANDS {
        let tex = format!("\\{command}");
        assert_eq!(code_points(&tex), expected.to_string(), "{tex}");
    }
}

#[test]
fn operators_and_primes_paint_the_code_points_tex_paints() {
    for (tex, expected) in TEX_OPERATORS {
        assert_eq!(code_points(tex), expected.to_string(), "{tex}");
    }
    for (tex, expected) in [
        ("x'", "\u{1D465}\u{2032}"),
        ("x''", "\u{1D465}\u{2033}"),
        ("x'''", "\u{1D465}\u{2034}"),
        ("x''''", "\u{1D465}\u{2057}"),
    ] {
        assert_eq!(code_points(tex), expected, "{tex}");
    }
}

#[test]
fn alphabets_paint_the_code_points_tex_paints() {
    for (source, table) in [(LETTERS, &TEX_LETTERS), (DIGITS, &TEX_DIGITS)] {
        for (command, expected) in table {
            let tex = styled(command, source);
            assert_eq!(code_points(&tex), *expected, "{tex}");
        }
    }
}

#[test]
fn alphabets_apply_to_greek_commands() {
    for (command, expected) in TEX_GREEK {
        for (name, expected) in GREEK.iter().zip(expected.chars()) {
            let tex = styled(command, &format!("\\{name}"));
            assert_eq!(code_points(&tex), expected.to_string(), "{tex}");
        }
    }
}

#[test]
fn upright_italic_and_bold_italic_alphabets_follow_unicode() {
    for (tex, expected) in [
        (r"\mathrm{dxR7\Gamma\alpha}", "dxR7\u{0393}\u{03B1}"),
        (
            r"\mathit{dhR7\Gamma\alpha}",
            "\u{1D451}\u{210E}\u{1D445}7\u{1D6E4}\u{1D6FC}",
        ),
        (
            r"\boldsymbol{dhR7\Gamma\alpha\partial}",
            "\u{1D485}\u{1D489}\u{1D479}\u{1D7D5}\u{1D6AA}\u{1D736}\u{1D74F}",
        ),
        (r"\mathbb{R}^{\mathbf{n}}", "\u{211D}\u{1D427}"),
    ] {
        assert_eq!(code_points(tex), expected, "{tex}");
    }
}

#[test]
fn function_names_are_one_upright_run_of_the_math_font() {
    for (tex, name) in [
        (r"\sin", "sin"),
        (r"\log", "log"),
        (r"\max", "max"),
        (r"\operatorname{rank}", "rank"),
    ] {
        let rendered = render_math(tex, MathStyle::Inline, 20.0, &FONTS).expect("valid TeX");
        let [
            MathPrimitive::GlyphRun {
                text,
                font: MathFont::Math,
                ..
            },
        ] = rendered.primitives.as_slice()
        else {
            panic!("{tex} paints {:?}", rendered.primitives);
        };
        assert_eq!(text, name);
    }
}

#[test]
fn text_runs_keep_the_body_font() {
    for (tex, body, body_font) in [
        ("\\text{if\tso}", "if so", MathFont::Text),
        (r"\textbf{bold}", "bold", MathFont::TextBold),
    ] {
        let rendered = render_math(tex, MathStyle::Inline, 20.0, &FONTS).expect("valid TeX");
        let [MathPrimitive::GlyphRun { text, font, .. }] = rendered.primitives.as_slice() else {
            panic!("{tex} paints {:?}", rendered.primitives);
        };
        assert_eq!((text.as_str(), *font), (body, body_font), "{tex}");
    }
}

#[test]
fn a_character_without_a_glyph_is_an_error_at_that_character() {
    for (tex, message, span) in [
        (
            "x + \u{0181}",
            "missing glyph in math font: '\u{0181}'",
            4..6,
        ),
        (
            "\\operatorname{\u{4E2D}}",
            "missing glyph in math font: '\u{4E2D}'",
            14..17,
        ),
        (
            "\\text{a\u{4E2D}}",
            "missing glyph in text font: '\u{4E2D}'",
            7..10,
        ),
        (
            "\\textbf{\u{2208} \u{4E2D}}",
            "missing glyph in text font: '\u{4E2D}'",
            12..15,
        ),
        (
            "\\text{\u{18F}\u{20D7}}",
            "missing glyph in text font: '\u{20D7}'",
            8..11,
        ),
        (
            "\\text{\u{2208}\u{345}}",
            "missing glyph in text font: '\u{345}'",
            9..11,
        ),
        ("x\u{FFFF}", "missing glyph in math font: '\u{FFFF}'", 1..4),
        (
            "\\text{\u{FFFF}}",
            "missing glyph in text font: '\u{FFFF}'",
            6..9,
        ),
        ("x\u{1}", "missing glyph in math font: '\u{1}'", 1..2),
    ] {
        let err = render_math(tex, MathStyle::Inline, 20.0, &FONTS).expect_err("no glyph");
        assert_eq!((err.message.as_str(), err.span), (message, span), "{tex:?}");
    }
}
