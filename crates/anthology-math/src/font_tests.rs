use crate::fonts::{Ink, MathFont};
use crate::tests::FONTS;
use crate::{MathPrimitive, MathStyle, OutlineSegment, RenderedMath, render_math};

const TOLERANCE: f32 = 0.005;
const SIZE: f32 = 100.0;

type GlyphRow = (char, i32, i32, Option<i32>, [i32; 4]);

const MATH_GLYPHS: [GlyphRow; 174] = [
    ('!', 283, 0, None, [82, -8, 201, 669]),
    ('(', 357, 0, None, [45, -196, 327, 736]),
    (')', 357, 0, None, [30, -196, 312, 736]),
    ('+', 720, 0, None, [62, -40, 658, 558]),
    (',', 245, 0, None, [55, -132, 194, 121]),
    ('.', 245, 0, None, [62, -8, 183, 114]),
    ('0', 495, 0, Some(250), [27, -11, 468, 642]),
    ('1', 495, 0, Some(240), [74, 0, 426, 639]),
    ('2', 495, 0, Some(245), [38, 0, 464, 644]),
    ('3', 495, 0, Some(240), [59, -13, 444, 644]),
    ('4', 495, 0, Some(260), [13, 0, 481, 645]),
    (';', 245, 0, None, [55, -132, 194, 478]),
    ('<', 720, 0, None, [71, -25, 650, 547]),
    ('=', 720, 0, None, [62, 123, 658, 395]),
    ('>', 720, 0, None, [71, -25, 650, 547]),
    ('[', 349, 0, None, [90, -196, 299, 736]),
    (']', 349, 0, None, [50, -196, 259, 736]),
    ('a', 480, 0, Some(230), [38, -7, 476, 485]),
    ('b', 522, 0, Some(260), [8, -10, 487, 706]),
    ('c', 446, 0, Some(250), [33, -10, 427, 485]),
    ('d', 539, 0, Some(280), [33, -8, 514, 706]),
    ('e', 464, 0, Some(240), [34, -10, 434, 485]),
    ('f', 307, 0, Some(250), [18, 0, 379, 713]),
    ('g', 484, 0, Some(250), [21, -235, 472, 485]),
    ('h', 577, 0, Some(280), [22, 0, 556, 706]),
    ('i', 285, 0, Some(145), [32, 0, 257, 673]),
    ('k', 542, 0, Some(280), [26, 0, 539, 706]),
    ('l', 283, 0, Some(140), [26, 0, 260, 706]),
    ('m', 852, 0, Some(430), [32, 0, 829, 485]),
    ('n', 576, 0, Some(290), [32, 0, 555, 485]),
    ('o', 514, 0, Some(260), [34, -10, 480, 485]),
    ('p', 537, 0, Some(280), [22, -220, 502, 485]),
    ('r', 380, 0, Some(220), [29, 0, 373, 488]),
    ('s', 395, 0, Some(205), [39, -11, 368, 485]),
    ('t', 315, 0, Some(175), [37, -10, 312, 610]),
    ('w', 749, 0, Some(380), [-17, -6, 762, 473]),
    ('x', 479, 0, Some(250), [-2, 0, 482, 473]),
    ('{', 327, 0, None, [25, -197, 282, 736]),
    ('|', 267, 0, None, [105, -220, 162, 706]),
    ('}', 327, 0, None, [45, -197, 302, 736]),
    ('\u{00AC}', 720, 0, None, [62, 83, 638, 416]),
    ('\u{00B1}', 720, 0, None, [62, -31, 658, 576]),
    ('\u{00D7}', 720, 0, None, [77, -26, 644, 541]),
    ('\u{0302}', 0, 0, Some(-230), [-371, 521, -89, 674]),
    ('\u{0303}', 0, 0, Some(-230), [-386, 533, -65, 642]),
    ('\u{0304}', 0, 0, Some(-230), [-375, 555, -85, 610]),
    ('\u{0307}', 0, 0, Some(-230), [-287, 560, -173, 673]),
    ('\u{0308}', 0, 0, Some(-230), [-396, 560, -64, 672]),
    ('\u{0393}', 569, 0, Some(330), [42, 0, 549, 657]),
    ('\u{0394}', 667, 0, Some(340), [28, 0, 629, 662]),
    ('\u{03A3}', 604, 0, Some(315), [30, 0, 576, 657]),
    ('\u{03A9}', 777, 0, Some(390), [47, 0, 731, 669]),
    ('\u{2016}', 427, 0, None, [105, -220, 322, 706]),
    ('\u{2026}', 887, 0, None, [100, -8, 787, 114]),
    ('\u{20D7}', 0, 0, Some(-230), [-438, 580, -3, 843]),
    ('\u{2102}', 695, 0, Some(380), [44, -15, 658, 669]),
    ('\u{210E}', 569, 10, Some(390), [47, -10, 549, 706]),
    ('\u{2112}', 699, 10, Some(480), [-10, -9, 606, 669]),
    ('\u{2115}', 692, 0, Some(365), [70, 0, 622, 657]),
    ('\u{211A}', 751, 0, Some(380), [44, -65, 707, 669]),
    ('\u{211D}', 729, 0, Some(330), [72, 0, 708, 657]),
    ('\u{2124}', 648, 0, Some(340), [14, 0, 634, 657]),
    ('\u{212C}', 754, 20, Some(530), [38, 0, 704, 695]),
    ('\u{2131}', 713, 60, Some(560), [7, -16, 782, 684]),
    ('\u{2190}', 948, 0, None, [72, 59, 877, 460]),
    ('\u{2192}', 948, 0, None, [71, 58, 876, 459]),
    ('\u{2194}', 948, 0, None, [39, 58, 909, 460]),
    ('\u{21A6}', 948, 0, None, [71, 58, 877, 461]),
    ('\u{21D2}', 887, 0, None, [0, -46, 826, 564]),
    ('\u{21D4}', 948, 0, None, [20, -10, 927, 529]),
    ('\u{2200}', 573, 0, None, [2, 0, 571, 678]),
    ('\u{2203}', 573, 0, None, [75, 0, 498, 678]),
    ('\u{2207}', 748, 0, None, [64, -13, 683, 678]),
    ('\u{2208}', 720, 0, None, [75, -26, 646, 543]),
    ('\u{2211}', 936, 0, None, [62, -248, 861, 782]),
    ('\u{2212}', 720, 0, None, [62, 225, 658, 293]),
    ('\u{2217}', 536, 0, None, [68, 34, 468, 482]),
    ('\u{2218}', 436, 0, None, [49, 90, 387, 428]),
    ('\u{221A}', 794, 0, None, [18, -265, 829, 922]),
    ('\u{221D}', 720, 0, None, [52, 0, 668, 440]),
    ('\u{2223}', 272, 0, None, [102, -194, 170, 706]),
    ('\u{2225}', 535, 0, None, [132, -194, 403, 706]),
    ('\u{2227}', 636, 0, None, [32, -30, 604, 549]),
    ('\u{2228}', 636, 0, None, [32, -30, 604, 549]),
    ('\u{2229}', 636, 0, None, [50, -32, 586, 549]),
    ('\u{222A}', 636, 0, None, [50, -32, 586, 549]),
    ('\u{222B}', 684, 230, None, [30, -226, 654, 727]),
    ('\u{2236}', 523, 0, None, [196, -14, 326, 533]),
    ('\u{223C}', 720, 0, None, [59, 151, 662, 370]),
    ('\u{2248}', 720, 0, None, [59, 25, 662, 486]),
    ('\u{2260}', 720, 0, None, [62, -160, 658, 678]),
    ('\u{2261}', 720, 0, None, [62, 28, 658, 489]),
    ('\u{2264}', 720, 0, None, [71, -106, 650, 623]),
    ('\u{2286}', 720, 0, None, [75, -106, 646, 621]),
    ('\u{2295}', 862, 0, None, [51, -122, 811, 638]),
    ('\u{2297}', 862, 0, None, [51, -122, 811, 638]),
    ('\u{22C5}', 293, 0, None, [85, 197, 208, 320]),
    ('\u{22EF}', 953, 0, None, [100, 199, 853, 318]),
    ('\u{230A}', 349, 0, None, [90, -190, 319, 736]),
    ('\u{230B}', 349, 0, None, [30, -190, 259, 736]),
    ('\u{27C2}', 709, 0, None, [53, 0, 656, 678]),
    ('\u{27E8}', 339, 0, None, [40, -196, 299, 736]),
    ('\u{27E9}', 339, 0, None, [40, -196, 299, 736]),
    ('\u{27F9}', 1612, 0, None, [56, -46, 1555, 564]),
    ('\u{27FA}', 1612, 0, None, [56, -10, 1555, 529]),
    ('\u{1D400}', 749, 0, Some(375), [2, 0, 740, 662]),
    ('\u{1D41B}', 566, 0, Some(280), [0, -11, 538, 706]),
    ('\u{1D431}', 555, 0, Some(285), [7, 0, 552, 473]),
    ('\u{1D434}', 681, 0, Some(480), [-62, 0, 648, 661]),
    ('\u{1D435}', 593, 30, Some(380), [-13, 0, 588, 657]),
    ('\u{1D436}', 656, 50, Some(480), [60, -11, 674, 670]),
    ('\u{1D437}', 702, 20, Some(420), [-13, 0, 680, 657]),
    ('\u{1D438}', 614, 30, Some(410), [-13, 0, 630, 657]),
    ('\u{1D439}', 583, 65, Some(410), [-13, 0, 634, 657]),
    ('\u{1D43C}', 343, 45, Some(270), [-13, 0, 395, 657]),
    ('\u{1D43D}', 398, 60, Some(335), [-31, -12, 461, 657]),
    ('\u{1D43F}', 569, 0, Some(290), [-13, 0, 541, 657]),
    ('\u{1D440}', 869, 45, Some(520), [-23, 0, 914, 657]),
    ('\u{1D442}', 707, 20, Some(450), [60, -12, 685, 669]),
    ('\u{1D443}', 569, 35, Some(380), [-9, 0, 581, 657]),
    ('\u{1D444}', 707, 20, Some(450), [60, -173, 685, 669]),
    ('\u{1D447}', 610, 65, Some(405), [80, 0, 658, 657]),
    ('\u{1D449}', 640, 100, Some(440), [68, -5, 739, 657]),
    ('\u{1D44A}', 913, 100, Some(550), [68, -6, 1010, 657]),
    ('\u{1D44B}', 637, 80, Some(430), [-55, 0, 717, 657]),
    ('\u{1D44E}', 555, 0, Some(340), [49, -12, 539, 479]),
    ('\u{1D44F}', 518, 5, Some(350), [46, -12, 483, 705]),
    ('\u{1D450}', 414, 0, Some(290), [26, -12, 404, 479]),
    ('\u{1D451}', 556, 20, Some(380), [37, -12, 530, 705]),
    ('\u{1D452}', 424, 0, Some(300), [28, -12, 404, 479]),
    ('\u{1D453}', 577, 20, Some(470), [10, -225, 571, 711]),
    ('\u{1D454}', 503, 0, Some(300), [-2, -225, 489, 479]),
    ('\u{1D456}', 274, 20, Some(220), [52, -9, 255, 665]),
    ('\u{1D457}', 431, 20, Some(360), [9, -225, 400, 665]),
    ('\u{1D458}', 533, 5, Some(350), [41, -10, 525, 705]),
    ('\u{1D459}', 278, 20, Some(220), [52, -9, 256, 705]),
    ('\u{1D45A}', 830, 0, Some(480), [47, -10, 810, 479]),
    ('\u{1D45B}', 565, 0, Some(340), [47, -10, 542, 479]),
    ('\u{1D45C}', 486, 0, Some(300), [26, -10, 460, 479]),
    ('\u{1D45D}', 598, 0, Some(410), [77, -220, 572, 479]),
    ('\u{1D45E}', 517, 0, Some(340), [41, -220, 496, 479]),
    ('\u{1D45F}', 412, 0, Some(265), [32, 0, 399, 479]),
    ('\u{1D460}', 386, 0, Some(265), [21, -11, 378, 479]),
    ('\u{1D461}', 338, 15, Some(230), [53, -9, 317, 593]),
    ('\u{1D462}', 565, 0, Some(335), [22, -10, 547, 477]),
    ('\u{1D463}', 504, 15, Some(320), [53, -9, 479, 479]),
    ('\u{1D464}', 727, 15, Some(440), [53, -9, 702, 479]),
    ('\u{1D465}', 559, 10, Some(345), [23, -10, 540, 479]),
    ('\u{1D466}', 510, 15, Some(330), [-17, -220, 496, 482]),
    ('\u{1D467}', 493, 10, Some(310), [13, 0, 481, 467]),
    ('\u{1D49C}', 778, 20, Some(640), [-32, -12, 734, 673]),
    ('\u{1D4A9}', 909, 55, Some(590), [-6, -9, 972, 675]),
    ('\u{1D53C}', 603, 0, Some(320), [72, 0, 565, 657]),
    ('\u{1D5A0}', 556, 0, Some(285), [4, 0, 554, 657]),
    ('\u{1D5A1}', 601, 0, Some(290), [92, 0, 561, 657]),
    ('\u{1D5A2}', 584, 0, Some(340), [54, -12, 551, 668]),
    ('\u{1D68A}', 540, 0, Some(270), [57, -12, 518, 465]),
    ('\u{1D68B}', 540, 0, Some(260), [15, -12, 489, 706]),
    ('\u{1D68C}', 540, 0, Some(290), [66, -12, 477, 466]),
    ('\u{1D6FC}', 585, 0, Some(330), [42, -14, 571, 479]),
    ('\u{1D6FD}', 550, 30, Some(420), [5, -216, 535, 717]),
    ('\u{1D6FE}', 500, 0, Some(315), [17, -214, 499, 475]),
    ('\u{1D6FF}', 519, 20, Some(395), [47, -14, 509, 710]),
    ('\u{1D700}', 394, 0, Some(260), [26, -14, 380, 481]),
    ('\u{1D703}', 514, 25, Some(380), [55, -14, 497, 717]),
    ('\u{1D707}', 588, 0, Some(355), [-24, -217, 550, 473]),
    ('\u{1D70B}', 634, 0, Some(395), [31, -9, 627, 473]),
    ('\u{1D70E}', 570, 0, Some(330), [41, -14, 570, 473]),
    ('\u{1D711}', 607, 0, Some(380), [36, -217, 572, 490]),
    ('\u{1D715}', 495, 15, Some(355), [36, -14, 456, 711]),
    ('\u{1D716}', 411, 0, Some(285), [36, -14, 395, 481]),
    ('\u{1D719}', 587, 0, Some(415), [34, -216, 554, 695]),
    ('\u{1D7CF}', 494, 0, Some(230), [58, 0, 441, 639]),
    ('\u{1D7D9}', 404, 0, Some(190), [33, 0, 294, 654]),
];

const TEX_ROWS: [(&str, f32, &[f32]); 23] = [
    ("n!", 0.848, &[0.000, 0.565]),
    ("3.14", 1.730, &[0.000, 0.495, 0.740, 1.235]),
    ("1{,}000", 2.225, &[0.000, 0.495, 0.740, 1.235, 1.730]),
    ("(a)", 1.269, &[0.000, 0.357, 0.912]),
    ("|x|", 1.103, &[0.000, 0.267, 0.836]),
    ("\\|x\\|", 1.423, &[0.000, 0.427, 0.996]),
    ("\\lfloor x \\rfloor", 1.267, &[0.000, 0.349, 0.918]),
    ("\\mathbb{NZQC}", 2.786, &[0.000, 0.692, 1.340, 2.091]),
    ("\\mathcal{ABF}", 2.285, &[0.000, 0.798, 1.572]),
    ("\\mathrm{d}x", 1.098, &[0.000, 0.539]),
    ("\\mathsf{ABC}", 1.741, &[0.000, 0.556, 1.157]),
    ("\\mathtt{abc}", 1.620, &[0.000, 0.540, 1.080]),
    (
        "\\alpha \\beta \\gamma \\delta",
        2.184,
        &[0.000, 0.585, 1.165, 1.665],
    ),
    (
        "\\epsilon \\varepsilon \\phi \\varphi",
        1.999,
        &[0.000, 0.411, 0.805, 1.392],
    ),
    ("\\Gamma \\Delta \\Omega", 2.013, &[0.000, 0.569, 1.236]),
    ("\\partial f", 1.087, &[0.000, 0.510]),
    (
        "abcdefg",
        3.592,
        &[0.000, 0.555, 1.078, 1.492, 2.068, 2.492, 3.089],
    ),
    (
        "hijklmn",
        3.555,
        &[0.000, 0.579, 0.873, 1.324, 1.862, 2.160, 2.990],
    ),
    (
        "opqrstu",
        3.317,
        &[0.000, 0.486, 1.084, 1.601, 2.013, 2.399, 2.752],
    ),
    ("vwxyz", 2.848, &[0.000, 0.519, 1.261, 1.830, 2.355]),
    ("WMILJQ", 4.049, &[0.000, 1.013, 1.927, 2.315, 2.884, 3.342]),
    ("f(t)", 1.664, &[0.000, 0.597, 0.954, 1.307]),
    ("\\mathcal{A} f", 1.375, &[0.000, 0.798]),
];

type TextRow = (&'static str, &'static [(MathFont, &'static str, f32)], f32);

const TEX_TEXT: [TextRow; 9] = [
    (
        r"\text{x ∈ S}",
        &[
            (MathFont::Text, "x ", 0.0),
            (MathFont::Math, "∈", 0.759),
            (MathFont::Text, " S", 1.479),
        ],
        2.224,
    ),
    (
        r"\textrm{AV ∈ AV}",
        &[
            (MathFont::Text, "AV ", 0.0),
            (MathFont::Math, "∈", 1.413),
            (MathFont::Text, " AV", 2.133),
        ],
        3.585,
    ),
    (
        r"\textbf{A ∈ B}",
        &[
            (MathFont::TextBold, "A ", 0.0),
            (MathFont::Math, "∈", 0.889),
            (MathFont::TextBold, " B", 1.609),
        ],
        2.474,
    ),
    (
        r"\textbf{A ⊆ B}",
        &[
            (MathFont::TextBold, "A ", 0.0),
            (MathFont::Math, "⊆", 0.889),
            (MathFont::TextBold, " B", 1.609),
        ],
        2.474,
    ),
    (
        r"\text{a ⇒ b}",
        &[
            (MathFont::Text, "a ", 0.0),
            (MathFont::Math, "⇒", 0.742),
            (MathFont::Text, " b", 1.629),
        ],
        2.439,
    ),
    (
        r"\text{10⁻³}",
        &[
            (MathFont::Text, "10", 0.0),
            (MathFont::Math, "⁻", 1.0),
            (MathFont::Text, "³", 1.536),
        ],
        1.906,
    ),
    (r"\text{ℝ}", &[(MathFont::Math, "ℝ", 0.0)], 0.729),
    (r"\text{∀}", &[(MathFont::Math, "∀", 0.0)], 0.573),
    (r"\text{∥}", &[(MathFont::Math, "∥", 0.0)], 0.535),
];

const TEX_ACCENTS: [(&str, [f32; 4]); 25] = [
    (r"\hat{+}", [0.219, -0.752, 0.501, -0.599]),
    (r"\hat{{+}}", [0.219, -0.752, 0.501, -0.599]),
    (r"\hat{12}", [0.354, -0.838, 0.636, -0.685]),
    (r"\hat{\underline{f}}", [0.147, -0.905, 0.429, -0.752]),
    ("\\hat{x}", [0.204, -0.674, 0.486, -0.521]),
    ("\\hat{X}", [0.289, -0.851, 0.571, -0.698]),
    ("\\hat{i}", [0.079, -0.859, 0.361, -0.706]),
    ("\\bar{x}", [0.200, -0.610, 0.490, -0.555]),
    ("\\bar{X}", [0.285, -0.787, 0.575, -0.732]),
    ("\\tilde{x}", [0.189, -0.642, 0.510, -0.533]),
    ("\\tilde{A}", [0.324, -0.823, 0.645, -0.714]),
    ("\\vec{v}", [0.112, -0.843, 0.547, -0.580]),
    ("\\vec{F}", [0.202, -1.020, 0.637, -0.757]),
    ("\\widehat{abc}", [0.245, -0.979, 1.247, -0.761]),
    ("\\widetilde{abc}", [0.245, -0.972, 1.247, -0.816]),
    ("\\hat{\\beta}", [0.279, -0.911, 0.561, -0.758]),
    (r"\bar{\cdot}", [0.002, -0.610, 0.291, -0.555]),
    (r"\hat{\hat{x}}", [0.204, -0.868, 0.486, -0.715]),
    (r"\mathring{A}", [0.383, -0.910, 0.588, -0.711]),
    (r"\dddot{x}", [0.090, -0.637, 0.599, -0.535]),
    (r"\acute{e}", [0.246, -0.674, 0.409, -0.521]),
    (r"\grave{e}", [0.192, -0.674, 0.354, -0.521]),
    (r"\breve{u}", [0.188, -0.683, 0.481, -0.529]),
    (r"\check{c}", [0.149, -0.678, 0.431, -0.525]),
    (r"\widehat{m}", [0.194, -0.754, 0.766, -0.536]),
];

const SHAPED_RUNS: [(MathFont, &str, f32); 6] = [
    (MathFont::Text, "speed", 2.594),
    (MathFont::Text, "Type AV.", 3.781),
    (MathFont::TextBold, "Type AV.", 3.871),
    (MathFont::Math, "sin", 1.256),
    (MathFont::Math, "Type AV.", 3.715),
    (MathFont::Math, "lim sup", 3.157),
];

const SPACING_MARKS: [(char, char); 10] = [
    ('\u{0300}', '\u{0060}'),
    ('\u{0301}', '\u{00B4}'),
    ('\u{0302}', '\u{02C6}'),
    ('\u{0303}', '\u{02DC}'),
    ('\u{0304}', '\u{00AF}'),
    ('\u{0306}', '\u{02D8}'),
    ('\u{0307}', '\u{02D9}'),
    ('\u{0308}', '\u{00A8}'),
    ('\u{030A}', '\u{02DA}'),
    ('\u{030C}', '\u{02C7}'),
];

const FORMULAS: [&str; 27] = [
    r"\text{x ∈ S}",
    r"\hat{+}",
    "E = mc^2",
    r"\sum_{i=1}^{n} i = \frac{n(n+1)}{2}",
    r"\hat{\Sigma} = BFB^\top + D",
    r"\hat{i}",
    r"\vec{j} + \mathring{A} + \dddot{x}",
    r"\widehat{xyz} + \widetilde{AB}",
    r"\mathcal{ABF}",
    r"\boldsymbol{\alpha} + \mathbf{\beta}",
    "f",
    "A_j^f",
    r"\frac{a}{b}",
    r"\frac{\sum_{i=1}^n x_i}{n}",
    r"\sqrt[3]{x}",
    r"\int_0^1 f(t)\,dt",
    r"\oint_C F",
    r"\int x",
    r"\bigcup_{i} A_i",
    r"\left\{ \frac{a}{b} \right\}",
    r"\begin{pmatrix} a & b \\ c & d \end{pmatrix}",
    r"\begin{cases} x^2 & x > 0 \\ 0 & \text{otherwise} \end{cases}",
    r"\boxed{E = mc^2}",
    r"x \text{ if } y",
    r"\textbf{bold}",
    r"\operatorname{rank} A",
    r"\overline{AB} \underline{x}",
];

fn close(actual: f32, expected: f32, what: &str) {
    assert!(
        (actual - expected).abs() <= TOLERANCE,
        "{what}: {actual} is not {expected}"
    );
}

fn render(tex: &str, style: MathStyle) -> RenderedMath {
    render_math(tex, style, SIZE, &FONTS).unwrap_or_else(|err| panic!("{tex} renders: {err:?}"))
}

fn outline_ink(segments: &[OutlineSegment]) -> Ink {
    let points = segments.iter().filter_map(|segment| match segment {
        OutlineSegment::MoveTo(to)
        | OutlineSegment::LineTo(to)
        | OutlineSegment::CurveTo(_, _, to) => Some(*to),
        OutlineSegment::Close => None,
    });
    points
        .map(|[x, y]| Ink {
            left: x,
            top: y,
            right: x,
            bottom: y,
        })
        .reduce(|a, b| Ink {
            left: a.left.min(b.left),
            top: a.top.min(b.top),
            right: a.right.max(b.right),
            bottom: a.bottom.max(b.bottom),
        })
        .expect("the outline has points")
}

fn painted(primitive: &MathPrimitive) -> Ink {
    let at = |x: f32, y: f32, size: f32, ink: Ink| Ink {
        left: x + ink.left * size,
        top: y + ink.top * size,
        right: x + ink.right * size,
        bottom: y + ink.bottom * size,
    };
    match primitive {
        MathPrimitive::GlyphRun {
            x,
            y,
            text,
            font_size,
            font,
        } => {
            let ink = FONTS.run(*font, text).ink.expect("the run has ink");
            at(*x, *y, *font_size, ink)
        }
        MathPrimitive::Rule {
            x,
            y,
            width,
            height,
        } => Ink {
            left: *x,
            top: *y,
            right: x + width,
            bottom: y + height,
        },
        MathPrimitive::StrokePath { points, .. } => {
            let segments: Vec<_> = points
                .iter()
                .map(|(x, y)| OutlineSegment::LineTo([*x, *y]))
                .collect();
            outline_ink(&segments)
        }
        MathPrimitive::Outline(outline) => at(
            outline.x,
            outline.y,
            outline.font_size,
            outline_ink(&outline.segments),
        ),
    }
}

#[test]
fn glyph_metrics_are_the_ones_in_the_font_file() {
    for (ch, advance, italic, accent_x, ink) in MATH_GLYPHS {
        let metrics = FONTS.run(MathFont::Math, &ch.to_string());
        let em = |units: i32| units as f32 / 1000.0;
        close(metrics.advance, em(advance), &format!("{ch} advance"));
        close(metrics.italic, em(italic), &format!("{ch} italic"));
        let accent_x = accent_x.map_or(em(advance) * 0.5, em);
        close(metrics.accent_x, accent_x, &format!("{ch} accent"));
        let actual = metrics.ink.expect("the glyph has ink");
        close(actual.left, em(ink[0]), &format!("{ch} left"));
        close(actual.bottom, -em(ink[1]), &format!("{ch} bottom"));
        close(actual.right, em(ink[2]), &format!("{ch} right"));
        close(actual.top, -em(ink[3]), &format!("{ch} top"));
    }
}

#[test]
fn shaped_runs_are_as_wide_as_harfbuzz_makes_them() {
    for (font, text, width) in SHAPED_RUNS {
        close(FONTS.run(font, text).advance, width, text);
    }
}

#[test]
fn letters_stand_where_tex_puts_them() {
    for (tex, width, positions) in TEX_ROWS {
        let rendered = render(tex, MathStyle::Inline);
        let xs: Vec<f32> = rendered
            .primitives
            .iter()
            .map(|primitive| match primitive {
                MathPrimitive::GlyphRun { x, .. } => x / SIZE,
                other => panic!("{tex} paints {other:?}"),
            })
            .collect();
        assert_eq!(xs.len(), positions.len(), "{tex}");
        for (x, expected) in xs.iter().zip(positions) {
            close(x - xs[0], *expected, tex);
        }
        let Some(MathPrimitive::GlyphRun { text, .. }) = rendered.primitives.last() else {
            panic!("{tex} ends in a glyph");
        };
        let last = FONTS.run(MathFont::Math, text).advance;
        close(xs[xs.len() - 1] - xs[0] + last, width, tex);
    }
}

#[test]
fn italic_corrections_apply_where_tex_applies_them() {
    for (tex, index, expected) in [
        ("x^2", 1, 0.569),
        ("x_2", 1, 0.559),
        ("f^2", 1, 0.597),
        ("f)", 1, 0.597),
        (r"\left( f \right)", 2, 0.934),
        (r"\hat{f}x", 2, 0.597),
        (r"\hat{\hat{f}}x", 3, 0.577),
        (r"\widehat{xf}x", 3, 1.146),
        (r"\overline{f}x", 2, 0.577),
        (r"\underline{f}x", 2, 0.577),
    ] {
        let rendered = render(tex, MathStyle::Inline);
        let MathPrimitive::GlyphRun { x, .. } = &rendered.primitives[index] else {
            panic!("{tex} paints {:?}", rendered.primitives[index]);
        };
        close(x / SIZE, expected, tex);
    }
}

#[test]
fn accents_stand_where_tex_puts_them() {
    for (tex, [left, top, right, bottom]) in TEX_ACCENTS {
        let rendered = render(tex, MathStyle::Inline);
        let (mark, base) = rendered.primitives.split_last().expect("mark and base");
        let MathPrimitive::GlyphRun { x, y, .. } = &base[0] else {
            panic!("{tex} has a glyph base");
        };
        let ink = painted(mark);
        close((ink.left - x) / SIZE, left, &format!("{tex} left"));
        close((ink.top - y) / SIZE, top, &format!("{tex} top"));
        close((ink.right - x) / SIZE, right, &format!("{tex} right"));
        close((ink.bottom - y) / SIZE, bottom, &format!("{tex} bottom"));
    }
}

#[test]
fn spacing_marks_have_the_outline_of_their_combining_mark() {
    for (combining, spacing) in SPACING_MARKS {
        let outline = |ch: char| FONTS.math_outline(FONTS.accent_glyph(ch, None).0);
        let (combining_outline, spacing_outline) = (outline(combining), outline(spacing));
        let (from, to) = (
            outline_ink(&spacing_outline),
            outline_ink(&combining_outline),
        );
        let moved = |[x, y]: [f32; 2]| [x + to.left - from.left, y + to.top - from.top];
        assert_eq!(combining_outline.len(), spacing_outline.len());
        for (a, b) in combining_outline.iter().zip(&spacing_outline) {
            let b = match *b {
                OutlineSegment::MoveTo(p) => OutlineSegment::MoveTo(moved(p)),
                OutlineSegment::LineTo(p) => OutlineSegment::LineTo(moved(p)),
                OutlineSegment::CurveTo(p, q, r) => {
                    OutlineSegment::CurveTo(moved(p), moved(q), moved(r))
                }
                OutlineSegment::Close => OutlineSegment::Close,
            };
            match (*a, b) {
                (OutlineSegment::MoveTo(a), OutlineSegment::MoveTo(b))
                | (OutlineSegment::LineTo(a), OutlineSegment::LineTo(b))
                | (OutlineSegment::CurveTo(_, _, a), OutlineSegment::CurveTo(_, _, b)) => {
                    close(a[0], b[0], "x");
                    close(a[1], b[1], "y");
                }
                (OutlineSegment::Close, OutlineSegment::Close) => {}
                other => panic!("U+{:04X}: {other:?}", u32::from(combining)),
            }
        }
    }
}

#[test]
fn a_wide_accent_takes_the_widest_variant_that_fits() {
    for (tex, width) in [
        (r"\widehat{x}", 0.282),
        (r"\widehat{p}", 0.574),
        (r"\widehat{m}", 0.574),
        (r"\widehat{abc}", 1.002),
        (r"\widehat{abcdefg}", 2.385),
        (r"\widehat{abcdefghijklmnop}", 2.385),
    ] {
        let rendered = render(tex, MathStyle::Inline);
        let ink = painted(rendered.primitives.last().expect("the hat"));
        close((ink.right - ink.left) / SIZE, width, tex);
    }
}

#[test]
fn the_reserved_box_is_exactly_what_is_painted() {
    for tex in FORMULAS {
        for style in [MathStyle::Inline, MathStyle::Display] {
            let rendered = render(tex, style);
            let mut left = f32::INFINITY;
            let mut right = f32::NEG_INFINITY;
            for primitive in &rendered.primitives {
                let ink = painted(primitive);
                assert!(ink.top >= -0.5, "{tex}: ink above the box");
                assert!(
                    ink.bottom <= rendered.height + 0.5,
                    "{tex}: ink below the box"
                );
                left = left.min(ink.left);
                right = right.max(ink.right);
                if let MathPrimitive::GlyphRun {
                    x,
                    text,
                    font_size,
                    font,
                    ..
                } = primitive
                    && !SPACING_MARKS
                        .iter()
                        .any(|(_, mark)| text.starts_with(*mark))
                {
                    left = left.min(*x);
                    right = right.max(x + FONTS.run(*font, text).advance * font_size);
                }
            }
            close(left / SIZE, 0.0, tex);
            close(right / SIZE, rendered.width / SIZE, tex);
        }
    }
}

#[test]
fn text_takes_each_character_from_the_text_font_or_else_the_math_font() {
    for (tex, expected, width) in TEX_TEXT {
        let rendered = render(tex, MathStyle::Inline);
        assert_eq!(rendered.primitives.len(), expected.len(), "{tex}");
        for (primitive, (expected_font, expected_text, expected_x)) in
            rendered.primitives.iter().zip(expected)
        {
            let MathPrimitive::GlyphRun { x, text, font, .. } = primitive else {
                panic!("{tex} paints {primitive:?}");
            };
            assert_eq!((font, text.as_str()), (expected_font, *expected_text));
            close(x / SIZE, *expected_x, tex);
        }
        close(rendered.width / SIZE, width, tex);
    }
}

#[test]
fn marks_and_joiners_stay_in_the_run_of_their_base() {
    for (tex, expected) in [
        ("\\text{e\u{301}a}", vec![(MathFont::Text, "e\u{301}a")]),
        (
            "\\text{ax\u{20D7}b}",
            vec![
                (MathFont::Text, "a"),
                (MathFont::Math, "x\u{20D7}"),
                (MathFont::Text, "b"),
            ],
        ),
        (
            "\\text{a\u{200D}b\u{200C}c}",
            vec![(MathFont::Text, "a\u{200D}b\u{200C}c")],
        ),
        ("\\text{∈\u{200D}}", vec![(MathFont::Math, "∈\u{200D}")]),
        ("\\text{\u{200D}a}", vec![(MathFont::Text, "a")]),
        ("\\text{\u{200C}\u{200D}∈}", vec![(MathFont::Math, "∈")]),
        (
            "\\text{\u{200D}\u{301}}",
            vec![(MathFont::Text, "\u{200D}\u{301}")],
        ),
        ("\\text{\u{200D}}", vec![]),
        ("\\textbf{∈\u{301}}", vec![(MathFont::Math, "∈\u{301}")]),
    ] {
        let rendered = render(tex, MathStyle::Inline);
        let runs: Vec<_> = rendered
            .primitives
            .iter()
            .map(|primitive| match primitive {
                MathPrimitive::GlyphRun { text, font, .. } => (*font, text.as_str()),
                other => panic!("{tex:?} paints {other:?}"),
            })
            .collect();
        assert_eq!(runs, expected, "{tex:?}");
    }
}

#[test]
fn stacked_marks_rise_above_each_other() {
    let ink = FONTS
        .run(MathFont::Text, "x\u{301}\u{302}")
        .ink
        .expect("the run has ink");
    close(ink.top, -1.007, "top");
    close(ink.bottom, 0.0, "bottom");
}

#[test]
fn outlines_keep_the_order_of_their_control_points() {
    let arrow = FONTS.math_outline(FONTS.accent_glyph('\u{20D7}', None).0);
    let expected = [[-0.112, -0.771], [-0.102, -0.762], [-0.102, -0.748]];
    let OutlineSegment::CurveTo(first, second, to) = arrow[4] else {
        panic!("the fifth segment is {:?}", arrow[4]);
    };
    for (actual, expected) in [first, second, to].into_iter().zip(expected) {
        assert!((actual[0] - expected[0]).abs() < 1e-4, "{arrow:?}");
        assert!((actual[1] - expected[1]).abs() < 1e-4, "{arrow:?}");
    }
}

#[test]
fn a_rule_over_an_accented_letter_clears_the_accent() {
    let rendered = render(r"\overline{\hat{X}}", MathStyle::Inline);
    let [
        MathPrimitive::GlyphRun { y: baseline, .. },
        mark,
        MathPrimitive::Rule { y, .. },
    ] = rendered.primitives.as_slice()
    else {
        panic!("paints {:?}", rendered.primitives);
    };
    close((y - baseline) / SIZE, -0.951, "rule");
    close((painted(mark).top - y) / SIZE, 0.1, "clearance");
}

#[test]
fn a_braced_operator_keeps_its_space() {
    let rendered = render("x{+}y", MathStyle::Inline);
    let MathPrimitive::GlyphRun { x, .. } = &rendered.primitives[2] else {
        panic!("paints {:?}", rendered.primitives);
    };
    close(x / SIZE, 1.449, "y");
}
