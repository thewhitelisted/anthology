use std::collections::HashSet;

use crate::font_tests::{SIZE, SPACING_MARKS, close, render};
use crate::parser::{MathNode, parse_tex};
use crate::spacing::Class;
use crate::symbols::lookup_sized_delimiter;
use crate::tests::FONTS;
use crate::{MathPrimitive, MathStyle, RenderedMath};

const SYMBOLS: [(Class, &str); 8] = [
    (
        Class::Ord,
        r"\alpha \beta \gamma \delta \epsilon \varepsilon \zeta \eta \theta \vartheta \iota \kappa \lambda \mu \nu \xi \pi \varpi \rho \varrho \sigma \varsigma \tau \upsilon \phi \varphi \chi \psi \omega \Gamma \Delta \Theta \Lambda \Xi \Pi \Sigma \Upsilon \Phi \Psi \Omega \vdots \infty \partial \nabla \forall \exists \nexists \emptyset \varnothing \neg \lnot \vert \Vert \ell \hbar \Re \Im \aleph \wp \prime \angle \triangle \square \top \bot \degree . / | @ a 1 \| \% \$ \& \# \_",
    ),
    (
        Class::Op,
        r"\sin \cos \tan \cot \sec \csc \arcsin \arccos \arctan \sinh \cosh \tanh \coth \log \ln \exp \det \dim \ker \gcd \arg \deg \hom \Pr \sum \prod \coprod \int \iint \iiint \oint \bigcup \bigcap \bigoplus \bigotimes \bigvee \bigwedge \lim \limsup \liminf \sup \inf \max \min ∑ ∫",
    ),
    (
        Class::Bin,
        r"\pm \mp \times \div \cdot \cup \cap \setminus \land \wedge \lor \vee \circ \bullet \oplus \otimes \dagger \ddagger \star \ast + - * ± × ⊕",
    ),
    (
        Class::Rel,
        r"\leq \le \geq \ge \neq \ne \approx \equiv \sim \simeq \cong \propto \in \notin \ni \subset \subseteq \supset \supseteq \to \rightarrow \leftarrow \gets \leftrightarrow \Rightarrow \Leftarrow \Leftrightarrow \mapsto \mid \parallel \perp \therefore \because = < > : ≤ → ∈ ⊂ ∥",
    ),
    (Class::Open, r"\langle \lfloor \lceil ( [ \{ ⟨"),
    (Class::Close, r"\rangle \rfloor \rceil ) ] ! ? \} ⟩"),
    (Class::Punct, r", ;"),
    (Class::Inner, r"\cdots \ldots \dots \ddots … ⋯ ⋱"),
];

const CONSTRUCTS: [(Class, &str); 8] = [
    (
        Class::Ord,
        r"{} {+} {{=}} {\sum} \mathrm{=} \mathit{+} \text{=} \textbf{a} \frac{a}{b} \sqrt{=} \hat{+} \overline{=} \underline{=} \boxed{=} \boldsymbol{a} \boldsymbol{a=b} \boldsymbol{\sum} \big( \Big| \begin{matrix}a\end{matrix} \begin{smallmatrix}a\end{smallmatrix} \begin{array}{c}a\end{array} \begin{aligned}a\end{aligned} \begin{gathered}a\end{gathered} x^= {+}^2",
    ),
    (
        Class::Op,
        r"\operatorname{rank} \sum_i^n \int_0 \sin^2 \sum\limits_i",
    ),
    (Class::Bin, r"+^2 \boldsymbol{+} \oplus_i"),
    (Class::Rel, r"=^2 \boldsymbol{=} \to^f"),
    (Class::Open, r"\bigl( \Bigl| (^2"),
    (Class::Close, r"\bigr) \Bigr| )^2"),
    (Class::Punct, r",_i"),
    (
        Class::Inner,
        r"\left(x\right) \left.x\right|_0 \begin{pmatrix}a\end{pmatrix} \begin{bmatrix}a\end{bmatrix} \begin{Bmatrix}a\end{Bmatrix} \begin{vmatrix}a\end{vmatrix} \begin{Vmatrix}a\end{Vmatrix} \begin{cases}a\end{cases} \ldots_i",
    ),
];

const TEX_GAPS: [(&str, &[f32]); 127] = [
    (r"x+y", &[0.232, 0.222]),
    (r"x-y=z", &[0.232, 0.222, 0.293, 0.278]),
    (r"-x", &[0.000]),
    (r"(-x)", &[0.000, 0.000, 0.010]),
    (r"x=-y", &[0.288, 0.278, 0.000]),
    (r"x,-y", &[0.010, 0.167, 0.000]),
    (r"a+b+c", &[0.222, 0.222, 0.227, 0.222]),
    (r"a\times -b", &[0.222, 0.222, 0.000]),
    (r"\sin -x", &[0.167, 0.000]),
    (r"f(x)=y", &[0.020, 0.000, 0.010, 0.278, 0.278]),
    (r"x{+}y", &[0.000, 0.000]),
    (r"x{=}y", &[0.000, 0.000]),
    (r"x{{+}}y", &[0.000, 0.000]),
    (r"x{f}y", &[0.010, 0.020]),
    (r"x\mathbf{f}y", &[0.010, 0.000]),
    (r"\mathbf{a+b}c", &[0.222, 0.222, 0.000]),
    (r"x\mathbf{=}y", &[0.288, 0.278]),
    (r"x\mathrm{=}y", &[0.000, 0.000]),
    (r"x\boldsymbol{=}y", &[0.278, 0.278]),
    (r"x\boldsymbol{+}y", &[0.222, 0.222]),
    (r"x\mid y", &[0.288, 0.278]),
    (r"x|y", &[0.010, 0.000]),
    (r"x\parallel y", &[0.288, 0.278]),
    (r"x\Vert y", &[0.010, 0.000]),
    (r"\sin x", &[0.167]),
    (r"\text{sin}x", &[0.000]),
    (r"2\sin x", &[0.167, 0.167]),
    (r"\sin\cos x", &[0.167, 0.167]),
    (r"\log(x)", &[0.000, 0.000, 0.010]),
    (r"\operatorname{rank}A", &[0.167]),
    (r"f\operatorname{rank}A", &[0.167, 0.167]),
    (r"f\colon A\to B", &[0.111, 0.333, 0.278, 0.278]),
    (r"f:A\to B", &[0.298, 0.278, 0.278, 0.278]),
    (r"f\colon+x", &[0.111, 0.556, 0.222]),
    (r"a,b;c", &[0.000, 0.167, 0.005, 0.167]),
    (r"n!+1", &[0.000, 0.222, 0.222]),
    (r"x/y", &[0.010, 0.000]),
    (r"a\in A", &[0.278, 0.278]),
    (r"a\implies b", &[0.556, 0.556]),
    (r"a\iff b", &[0.556, 0.556]),
    (r"a\mod n", &[0.667, 0.333]),
    (r"x\,y", &[0.167]),
    (r"x\:y", &[0.222]),
    (r"x\;y", &[0.278]),
    (r"x\!y", &[-0.167]),
    (r"x\ y", &[0.233]),
    (r"x~y", &[0.233]),
    (r"x\quad y", &[1.000]),
    (r"x\qquad y", &[2.000]),
    (r"a\,+\,b", &[0.389, 0.389]),
    (r"f\,x", &[0.167]),
    (r"f\sin x", &[0.167, 0.167]),
    (r"f\text{ if }x", &[0.000, 0.000]),
    (r"y\text{ if x ∈ S}z", &[0.000, 0.000, 0.000, 0.000]),
    (r"\text{a~b}x", &[0.000]),
    (r"\hat{x+f}y", &[0.232, 0.222, 0.000]),
    (r"\hat{f}f", &[0.020]),
    (r"f\hat{f}f", &[0.000, 0.020]),
    (r"\hat{f}\,x", &[0.187]),
    (r"\hat{f}\text{a}", &[0.020]),
    (r"f{x}y", &[0.020, 0.010]),
    (r"f{xy}z", &[0.000, 0.010, 0.000]),
    (r"f{12}", &[0.000, 0.000]),
    (r"f12", &[0.020, 0.000]),
    (r"{f}x", &[0.020]),
    (r"{xf}x", &[0.010, 0.000]),
    (r"f\ldots x", &[0.167, 0.167]),
    (r"a+\cdots+b", &[0.222, 0.222, 0.222, 0.222]),
    (r"a,\ldots,b", &[0.000, 0.167, 0.167, 0.167]),
    (r"\cdots x", &[0.167]),
    (r"f\mathrm{x}", &[0.000]),
    (r"f\mathrm{\top}", &[0.020]),
    (r"\ell\mathrm{\top}", &[0.025]),
    (r"f\mathrm{\top x}", &[0.000, 0.000]),
    (r"f\mathrm{2}", &[0.000]),
    (r"f\mathrm{+}", &[0.000]),
    (r"f\mathrm{/}", &[0.020]),
    (r"f\mathrm{\mathbf{x}}", &[0.020]),
    (r"f\mathrm{\mathbf{xx}}", &[0.000, 0.000]),
    (r"f\mathrm{\mathit{\top}}", &[0.020]),
    (r"f\mathbf{\mathrm{\top}}", &[0.020]),
    (r"f\mathbf{\mathrm{x}}", &[0.000]),
    (r"f\mathit{\top}", &[0.020]),
    (r"f\boldsymbol{\top}", &[0.000]),
    (r"\left(a+\right)", &[0.000, 0.000, 0.000]),
    (r"Vx_i", &[0.100, 0.000]),
    (r"x^2y", &[0.010, 0.040]),
    (r"x_1+y", &[0.000, 0.262, 0.222]),
    (r"\sin^2x", &[0.000, 0.207]),
    (r"\sum_ix", &[0.000, 0.207]),
    (r"\sum^2x", &[0.000, 0.207]),
    (r"(x)^2y", &[0.000, 0.010, 0.000, 0.040]),
    (r"fx^2", &[0.020, 0.010]),
    (r"f\mathcal{X}", &[0.020]),
    (r"\boldsymbol{f}x", &[0.000]),
    (r"\left( f \right)", &[0.000, 0.000]),
    (r"a\left(x\right)b", &[0.167, 0.000, 0.000, 0.167]),
    (r"a\left(x\right)+b", &[0.167, 0.000, 0.000, 0.222, 0.222]),
    (r"\sin\left(x\right)", &[0.167, 0.000, 0.000]),
    (r"\left(-x\right)", &[0.000, 0.000, 0.000]),
    (r"\{x\}y", &[0.000, 0.010, 0.000]),
    (
        r"\langle x,y\rangle z",
        &[0.000, 0.010, 0.167, 0.015, 0.000],
    ),
    (r"\int x", &[0.167]),
    (r"2\int x", &[0.167, 0.167]),
    (r"\sum x", &[0.167]),
    (r"f\sum x", &[0.187, 0.167]),
    (r"\limsup x", &[0.167]),
    (r"f\lim x", &[0.167, 0.167]),
    (r"\scriptstyle a+c=b", &[0.000, 0.000, 0.000, 0.000]),
    (r"\scriptstyle a,b", &[0.000, 0.000]),
    (r"\scriptstyle a\sin b", &[0.117, 0.117]),
    (r"\scriptstyle \sin\cos b", &[0.117, 0.117]),
    (r"a+b\textstyle =c", &[0.222, 0.222, 0.278, 0.278]),
    (r"\scriptstyle a\,b", &[0.117]),
    (r"\scriptstyle a\quad b", &[1.000]),
    (r"a\limits+b", &[0.222, 0.222]),
    (r"\begin{matrix} a & b \end{matrix}", &[1.000]),
    (
        r"\begin{array}{rcl} x & = & 1 \\ yy & = & 22 \end{array}",
        &[-0.034, -0.510, 1.000, -0.720, 1.000, -0.495, 0.000],
    ),
    (
        r"\begin{array}{lr} x & yyy \\ xxx & y \end{array}",
        &[-0.559, 0.010, 0.010, 1.000, 0.015, 0.015, -0.510],
    ),
    (
        r"\begin{aligned} a &= b & c &= d \\ aa &= b & cc &= d\end{aligned}",
        &[
            0.000, -0.555, 0.278, -0.720, 0.278, -0.518, 1.000, 0.000, -0.414, 0.278, -0.720,
            0.278, -0.556,
        ],
    ),
    (r"\begin{aligned} a \\ bb \end{aligned}", &[-0.032, -0.518]),
    (
        r"\begin{gathered} a \\ bb \end{gathered}",
        &[-0.275, -0.275],
    ),
    (
        r"x\begin{smallmatrix} a & b \end{smallmatrix}y",
        &[0.167, 0.278, 0.167],
    ),
    (r"x\begin{matrix} a \end{matrix}y", &[0.000, 0.000]),
    (
        r"x\begin{pmatrix} a \end{pmatrix}y",
        &[0.167, 0.000, 0.000, 0.167],
    ),
    (r"x\begin{cases} a & b \end{cases}", &[0.167, 0.000, 1.000]),
    (r"x\begin{array}{c} a \end{array}y", &[0.500, 0.500]),
];

fn class_of_only_atom(tex: &str) -> Class {
    let node = parse_tex(tex, MathStyle::Inline, &FONTS)
        .unwrap_or_else(|err| panic!("{tex} parses: {err:?}"));
    match node {
        MathNode::Row(items) if items.len() == 1 => items[0].class(),
        other => panic!("{tex} is {other:?}"),
    }
}

fn gaps(rendered: &RenderedMath) -> Vec<f32> {
    let mut runs: Vec<(f32, f32)> = rendered
        .primitives
        .iter()
        .filter_map(|primitive| match primitive {
            MathPrimitive::GlyphRun {
                x,
                text,
                font_size,
                font,
                ..
            } if !SPACING_MARKS
                .iter()
                .any(|(_, mark)| text.starts_with(*mark)) =>
            {
                Some((*x, x + FONTS.advance(*font, text) * font_size))
            }
            _ => None,
        })
        .collect();
    runs.sort_by(|a, b| a.0.total_cmp(&b.0));
    runs.windows(2)
        .map(|pair| (pair[1].0 - pair[0].1) / SIZE)
        .collect()
}

#[test]
fn atoms_have_the_class_tex_gives_them() {
    for (class, formulas) in SYMBOLS.iter().chain(&CONSTRUCTS) {
        for tex in formulas.split(' ') {
            assert_eq!(class_of_only_atom(tex), *class, "{tex}");
        }
    }
}

#[test]
fn every_symbol_command_has_an_expected_class() {
    let listed: HashSet<&str> = SYMBOLS
        .iter()
        .flat_map(|(_, commands)| commands.split(' '))
        .filter_map(|command| command.strip_prefix('\\'))
        .filter(|name| name.chars().all(|ch| ch.is_ascii_alphabetic()))
        .collect();
    let (_, tables) = include_str!("symbols.rs")
        .split_once("pub fn lookup_big_op")
        .expect("the symbol tables");
    let in_tables: HashSet<&str> = tables
        .split('"')
        .skip(1)
        .step_by(2)
        .filter(|name| name.chars().all(|ch| ch.is_ascii_alphabetic()))
        .filter(|name| lookup_sized_delimiter(name).is_none())
        .collect();
    assert_eq!(in_tables, listed);
}

#[test]
fn gaps_are_the_ones_tex_leaves() {
    for (tex, expected) in TEX_GAPS {
        let actual = gaps(&render(tex, MathStyle::Inline));
        assert_eq!(actual.len(), expected.len(), "{tex}");
        for (index, (actual, expected)) in actual.iter().zip(expected).enumerate() {
            close(*actual, *expected, &format!("{tex} gap {index}"));
        }
    }
}

#[test]
fn display_style_changes_what_tex_changes() {
    for (tex, expected) in [
        (r"a\mod n", vec![1.0, 1.0 / 3.0]),
        (r"\scriptstyle a=b", vec![0.0, 0.0]),
        (
            r"\scriptstyle a\displaystyle =b",
            vec![5.0 / 18.0, 5.0 / 18.0],
        ),
    ] {
        let actual = gaps(&render(tex, MathStyle::Display));
        assert_eq!(actual.len(), expected.len(), "{tex}");
        for (actual, expected) in actual.iter().zip(expected) {
            close(*actual, expected, tex);
        }
    }
}

#[test]
fn scripts_and_small_cells_have_no_space_around_operators() {
    for tex in [
        "x^{a+c=b}",
        "x_{a+c=b}",
        r"\frac{a+c=b}{d}",
        r"\sqrt[a+c=b]{x}",
        r"\begin{smallmatrix} a+c=b \end{smallmatrix}",
    ] {
        let rendered = render(tex, MathStyle::Inline);
        let run = |wanted: &str| {
            rendered
                .primitives
                .iter()
                .find_map(|primitive| match primitive {
                    MathPrimitive::GlyphRun {
                        x, text, font_size, ..
                    } if text == wanted => Some((*x, *font_size)),
                    _ => None,
                })
                .unwrap_or_else(|| panic!("{tex} paints {wanted}"))
        };
        let ((plus, size), (equals, _)) = (run("+"), run("="));
        let between = FONTS.advance(crate::MathFont::Math, "+\u{1D450}");
        close((equals - plus) / size, between, tex);
    }
}

#[test]
fn limits_commands_move_the_scripts_of_an_operator() {
    let sub_is_beside = |tex: &str, style| {
        let rendered = render(tex, style);
        let xs: Vec<f32> = rendered
            .primitives
            .iter()
            .map(|primitive| match primitive {
                MathPrimitive::GlyphRun { x, .. } => *x,
                other => panic!("{tex} paints {other:?}"),
            })
            .collect();
        xs[1] > xs[0] + SIZE * 0.8
    };
    assert!(sub_is_beside(r"\sum_i", MathStyle::Inline));
    assert!(!sub_is_beside(r"\sum\limits_i", MathStyle::Inline));
    assert!(!sub_is_beside(r"\sum_i", MathStyle::Display));
    assert!(sub_is_beside(r"\sum\nolimits_i", MathStyle::Display));
}

#[test]
fn explicit_space_is_reserved() {
    let space = FONTS.advance(crate::MathFont::Text, " ");
    for (tex, width) in [
        (r"\quad", 1.0),
        (r"\quad +", 1.72),
        (r"+\quad", 1.72),
        (r"+\ ", 0.72 + space),
        (r"\overline{\!}", 0.0),
        (r"+\!", 0.72),
    ] {
        let rendered = render(tex, MathStyle::Inline);
        close(rendered.width / SIZE, width, tex);
    }
}

#[test]
fn explicit_space_in_scripts_is_the_one_tex_leaves() {
    for (tex, expected) in [
        (r"x^{a\colon b}", vec![0.078, 0.233]),
        (r"x_{a\colon b}", vec![0.078, 0.233]),
        (r"x^{a\implies b}", vec![0.194, 0.194]),
        (r"x^{a\quad b}", vec![1.0]),
        (r"x^{a\ b}", vec![0.233]),
    ] {
        let actual = gaps(&render(tex, MathStyle::Inline));
        assert_eq!(actual.len(), expected.len() + 1, "{tex}");
        for (actual, expected) in actual[1..].iter().zip(expected) {
            close(*actual, expected, tex);
        }
    }
}

#[test]
fn glyphs_have_the_size_of_their_style() {
    for (tex, style, expected) in [
        (r"\scriptstyle a", MathStyle::Inline, 0.7),
        (r"\scriptstyle\textstyle a", MathStyle::Inline, 1.0),
        (r"\frac{a}{2}", MathStyle::Inline, 0.7),
        (r"\frac{a}{2}", MathStyle::Display, 1.0),
        (r"\frac{\frac{a}{2}}{2}", MathStyle::Display, 0.7),
        (r"\frac{\frac{a}{2}}{2}", MathStyle::Inline, 0.55),
        (r"{}^{x}", MathStyle::Display, 0.7),
        (r"{}^{{}^{x}}", MathStyle::Display, 0.55),
        (r"{}^{{}^{{}^{x}}}", MathStyle::Display, 0.55),
        (r"\sqrt[a]{2}", MathStyle::Display, 0.55),
    ] {
        let rendered = render(tex, style);
        let size = rendered
            .primitives
            .iter()
            .find_map(|primitive| match primitive {
                MathPrimitive::GlyphRun { font_size, .. } => Some(*font_size),
                _ => None,
            });
        close(size.unwrap_or_default() / SIZE, expected, tex);
    }
}

#[test]
fn a_rule_over_negative_space_has_no_width() {
    for tex in [r"\overline{\!}", r"\underline{\!}"] {
        let rendered = render(tex, MathStyle::Inline);
        let widths: Vec<f32> = rendered
            .primitives
            .iter()
            .filter_map(|primitive| match primitive {
                MathPrimitive::Rule { width, .. } => Some(*width),
                _ => None,
            })
            .collect();
        assert_eq!(widths, [0.0], "{tex}");
    }
}

#[test]
fn rules_have_the_thickness_of_the_font() {
    for tex in [
        r"\frac{a}{b}",
        r"\overline{a}",
        r"\underline{a}",
        r"\sqrt{a}",
    ] {
        let rendered = render(tex, MathStyle::Inline);
        let rules: Vec<(f32, f32)> = rendered
            .primitives
            .iter()
            .filter_map(|primitive| match primitive {
                MathPrimitive::Rule { y, height, .. } => Some((*y, *height)),
                MathPrimitive::StrokePath { stroke_width, .. } => Some((0.0, *stroke_width)),
                _ => None,
            })
            .collect();
        let [(y, height)] = rules.as_slice() else {
            panic!("{tex} paints {rules:?}");
        };
        close(height / SIZE, 0.068, tex);
        if tex.starts_with(r"\frac") {
            close((rendered.baseline - y - height * 0.5) / SIZE, 0.258, tex);
        }
    }
}

#[test]
fn every_part_has_the_size_of_its_style() {
    for (tex, expected) in [
        (r"\frac{a}{b}", &[0.7, 0.7][..]),
        (r"\sum_i^n", &[0.7, 0.7, 1.0]),
        (r"\sum_i", &[0.7, 1.0]),
        (r"\sum^n", &[0.7, 1.0]),
        (r"x_i^n", &[0.7, 0.7, 1.0]),
    ] {
        let mut sizes: Vec<f32> = render(tex, MathStyle::Inline)
            .primitives
            .iter()
            .filter_map(|primitive| match primitive {
                MathPrimitive::GlyphRun { font_size, .. } => Some(*font_size / SIZE),
                _ => None,
            })
            .collect();
        sizes.sort_by(f32::total_cmp);
        assert_eq!(sizes.len(), expected.len(), "{tex}");
        for (size, expected) in sizes.iter().zip(expected) {
            close(*size, *expected, tex);
        }
    }
}
