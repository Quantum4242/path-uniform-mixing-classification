# SPDX-License-Identifier: MIT
"""PathUAM CP527 — journal-oriented vector artwork.
Reproduces the same CP526 mathematical illustrations from the frozen supplement.
No Lean execution or certificate regeneration. Python 3, NumPy, Matplotlib;
Noto Sans CJK SC for Chinese text. Run from the package root.
"""
from pathlib import Path
from fractions import Fraction
import re
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib import font_manager as fm
from matplotlib.patches import Polygon, Rectangle, FancyArrowPatch
from matplotlib.lines import Line2D

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "figures"
# Restrained, print-friendly scientific palette. Symbols distinguish categories
# even in monochrome. White background; lines and labels use near-black ink.
INK = "#202B33"
SECOND = "#59646B"
BLUE = "#315E82"
TEAL = "#4C8A83"
RUST = "#B66A4F"
SLATE = "#737D85"
GRID = "#E3E8EB"
WHITE = "#FFFFFF"
plt.rcParams.update({
    "font.size": 9, "axes.titlesize": 10, "axes.labelsize": 9,
    "xtick.labelsize": 8.2, "ytick.labelsize": 8.2,
    "axes.spines.top": False, "axes.spines.right": False,
    "axes.linewidth": .7, "xtick.major.width": .65, "ytick.major.width": .65,
    "xtick.major.size": 3, "ytick.major.size": 3,
    "axes.labelcolor": INK, "axes.edgecolor": INK,
    "xtick.color": INK, "ytick.color": INK, "text.color": INK,
    "mathtext.fontset": "stix", "pdf.fonttype": 42,
    "savefig.facecolor": WHITE, "figure.facecolor": WHITE,
    "lines.solid_capstyle": "round", "lines.solid_joinstyle": "round",
})
if not any("NotoSansCJK-Regular" in p for p in fm.findSystemFonts()):
    raise RuntimeError("Install Noto Sans CJK SC to render the bilingual figures.")

# Read the exact signed-gap table, not approximate or newly computed certificates.
section = (ROOT / "supplement.md").read_text().split(
    "| q | n (b=0,1) | Nonzero relations (b=0,1) |"
)[1].split("All thirteen physical")[0]
values = []
for line in section.splitlines():
    m = re.match(r"\|\s*(\d+)\s*\|[^|]+\|[^|]+\|\s*(\d+/\d+)\s*\|\s*(\d+/\d+)\s*\|", line)
    if m:
        values.append((int(m[1]), Fraction(m[2]), Fraction(m[3])))
assert len(values) == 13 and all(a > 0 and b > 0 for _, a, b in values)
q = np.array([v[0] for v in values])
margins = np.array([[float(v[1]) / 1e6, float(v[2]) / 1e6] for v in values])

for lang in ("en", "zh"):
    zh = lang == "zh"
    plt.rcParams["font.family"] = ["sans-serif"]
    plt.rcParams["font.sans-serif"] = (
        ["Noto Sans CJK SC", "Noto Sans CJK JP", "DejaVu Sans"] if zh
        else ["Liberation Sans", "DejaVu Sans"]
    )
    # CJK outlines avoid CFF/TTC glyph-index mismatches in PDF viewers.
    plt.rcParams["pdf.fonttype"] = 3 if zh else 42

    def tr(en, cn):
        return cn if zh else en

    def save(fig, stem):
        fig.savefig(OUT / f"{stem}-{lang}.pdf",
                    metadata={"Creator": "PathUAM figure script", "Title": stem, "Author": ""})
        plt.close(fig)

    def panel(fig, x, y, letter, title):
        fig.text(x, y, f"({letter})", weight="bold", fontsize=10.2, va="center")
        fig.text(x + .043, y, title, fontsize=9.7, va="center")

    # Figure 1: protocol and exact unrestricted-time P3 illustration.
    # Put the setup at left and the actual calculation at right, on one baseline.
    fig = plt.figure(figsize=(7.1, 2.27))
    panel(fig, .025, .942, "a", tr("Readout protocol", "读出协议"))
    panel(fig, .315, .942, "b", tr("Exact three-site example", "三格点精确示例"))
    ax = fig.add_axes([.032, .085, .246, .79])
    ax.set(xlim=(0, 1), ylim=(0, 1))
    ax.axis("off")
    ax.text(.50, .96, tr("Prepare site $x$", "制备格点 $x$"), ha="center", va="top")
    nodes = np.array([.25, .50, .75])
    ax.plot(nodes, [.78]*3, color=SECOND, lw=1.25, zorder=1)
    ax.scatter(nodes, [.78]*3, s=72, fc=[BLUE, WHITE, WHITE],
               ec=BLUE, lw=.9, zorder=3)
    ax.text(.25, .69, r"$x$", ha="center", va="top", fontsize=9)
    # Deliberately minimal arrows and one mathematical block.
    def arrow(y1, y2):
        ax.add_patch(FancyArrowPatch((.5, y1), (.5, y2), color=SECOND,
                                    arrowstyle="-|>", mutation_scale=8, lw=.8))
    arrow(.70, .52)
    ax.text(.55, .62, r"$t\sim\mu$", ha="left", va="center", fontsize=10.1)
    ax.text(.5, .45, r"$e^{itA}$", ha="center", va="center", fontsize=15)
    ax.text(.5, .34, tr("Time law independent of $x$", "时间律独立于格点 $x$"),
            ha="center", va="center", fontsize=8.0, color=SECOND)
    arrow(.27, .15)
    ax.text(.5, .11, tr("Measure site $y$", "测量格点 $y$"), ha="center", va="center")
    ax.text(.5, -.018, r"$M_{yx}(t)=|[e^{itA}]_{yx}|^2$",
            ha="center", va="center", fontsize=9.5)
    # Neutral hairline between protocol and result.
    fig.add_artist(Line2D([.293,.293],[.085,.855], transform=fig.transFigure,
                          color=GRID, linewidth=.7))
    # Exact matrices. Vector rectangles instead of raster heatmap pixels.
    c = 1 / np.sqrt(3)
    a, b, u = (1+c)**2/4, (1-c)**2/4, 1/3
    M1 = np.array([[a,u,b],[u,u,u],[b,u,a]])
    M2 = np.array([[b,u,a],[u,u,u],[a,u,b]])
    U = (M1 + M2) / 2
    assert np.allclose(U, np.ones((3,3))/3)
    lefts = [.39, .595, .80]
    width = .153
    height = width * 7.1 / 2.27
    for i, (left, mat, title) in enumerate(zip(lefts, [M1, M2, U],
            [r"$M(t_1)$", r"$M(t_2)$", r"$J_3/3$"])):
        h = fig.add_axes([left, .255, width, height])
        h.set(xlim=(0,3), ylim=(3,0), aspect="equal")
        h.set_xticks([.5,1.5,2.5], ["1","2","3"])
        h.set_yticks([.5,1.5,2.5], ["1","2","3"] if i == 0 else ["","",""])
        h.tick_params(length=0, pad=2.4)
        for spine in h.spines.values(): spine.set_visible(False)
        for row in range(3):
            for col in range(3):
                v = mat[row,col]
                if abs(v-u) < 1e-8:
                    label, fill, tc = r"$\frac{1}{3}$", "#CCDFE9", INK
                elif abs(v-a) < 1e-8:
                    label, fill, tc = "$a$", BLUE, WHITE
                else:
                    label, fill, tc = "$b$", "#F0F4F6", INK
                h.add_patch(Rectangle((col,row), 1, 1, fc=fill, ec=WHITE, lw=.85))
                h.text(col+.5, row+.5, label, color=tc, fontsize=11,
                       ha="center", va="center")
        h.set_title(title, fontsize=11.2, pad=5)
        if i == 0:
            h.set_ylabel(r"$y$", rotation=0, labelpad=10)
            h.set_xlabel(r"$x$", labelpad=1)
    # One unambiguous equality gives the weights, not arithmetic marks between tiles.
    fig.text(.674, .079,
             r"$\frac{1}{2}M(t_1)+\frac{1}{2}M(t_2)=J_3/3$",
             ha="center", va="center", fontsize=12)
    save(fig, "fig1-protocol")

    # Figure 2: airy discrete residue atlas; color AND shape encode proof regime.
    arr = np.zeros((10,21), dtype=int)
    for r in range(210):
        if r % 6 == 0 or r % 15 == 0 or r % 21 == 0:
            val = 0
        elif r % 2 == 0:
            val = 3
        elif r % 3 == 0:
            val = 2
        else:
            val = 1
        arr.flat[r] = val
    fig = plt.figure(figsize=(7.1, 2.43))
    ax = fig.add_axes([.105, .13, .66, .69])
    ax.set(xlim=(-.6,20.6), ylim=(9.53,-.53))
    ax.set_xticks(range(21))
    ax.set_yticks(range(10), [str(21*i) for i in range(10)])
    ax.xaxis.tick_top()
    ax.xaxis.set_label_position("top")
    ax.tick_params(which="major", length=0, pad=3.2, labelsize=8.1)
    ax.set_xlabel(tr("Column offset", "列偏移"), labelpad=5)
    ax.set_ylabel(tr("Row base", "行基数"), labelpad=6)
    for spine in ax.spines.values(): spine.set_visible(False)
    for j in range(10):
        if j % 2 == 0:
            ax.add_patch(Rectangle((-.54,j-.40),21.08,.80,fc="#F5F7F8",ec="none",zorder=0))
    styles = {
        1: (BLUE, "o", 24), 2: (TEAL, "^", 29),
        3: (RUST, "s", 22), 0: (SLATE, "x", 18)
    }
    for v, (col, marker, size) in styles.items():
        row, off = np.where(arr == v)
        ax.scatter(off,row,c=col,marker=marker,s=size,
                   linewidths=.9 if marker == "x" else 0,zorder=3)
    ax.add_patch(Rectangle((5.58,-.42),.84,.84,fill=False,ec=INK,lw=.95,zorder=4))
    # A dedicated legend column prevents labels from competing with the atlas.
    la = fig.add_axes([.79,.135,.205,.72])
    la.set(xlim=(0,1),ylim=(0,1)); la.axis("off")
    for y,v,label in [
        (.88,1,tr("Odd, $3\u2224 q$","奇数，$3\u2224 q$")),
        (.66,2,tr("Odd, $3\u2223 q$","奇数，$3\u2223 q$")),
        (.44,3,tr("Even, $3\u2224 q$","偶数，$3\u2224 q$")),
        (.22,0,tr("Forbidden","不允许"))
    ]:
        label = label.replace("∤", r"\nmid").replace("∣",r"\mid")
        col, marker, size = styles[v]
        la.scatter([.065],[y],marker=marker,c=col,s=size*1.18,
                   linewidths=.9 if marker=="x" else 0)
        la.text(.14,y,label,ha="left",va="center",fontsize=8.8)
    fig.text(.105,.025,tr("Outlined residue: $q=6$ is the sole admitted exception.",
                           "描边剩余类：$q=6$ 为唯一允许例外。"),
             fontsize=8.2,color=SECOND)
    save(fig, "fig2-classification")

    # Figure 3: quantitative frozen evidence + schematic convex argument.
    fig=plt.figure(figsize=(7.1,2.54))
    panel(fig, .025,.95,"a",tr("Finite-sector positivity","有限扇区正性"))
    panel(fig, .60,.95,"b",tr("Actual-grid convexity","实际网格凸性"))
    ax=fig.add_axes([.087,.195,.472,.615])
    ax.set_axisbelow(True)
    ax.grid(axis="y",color=GRID,lw=.6)
    ax.scatter(q,margins[:,0],s=28,marker="o",c=BLUE,edgecolors=WHITE,lw=.5,
               label=r"$b=0$",zorder=3)
    ax.scatter(q,margins[:,1],s=33,marker="^",c=RUST,edgecolors=WHITE,lw=.5,
               label=r"$b=1$",zorder=4)
    ax.set(xlim=(13,147),ylim=(0,33))
    ax.set_xticks([20,40,60,80,100,120,140])
    ax.set_yticks([0,10,20,30])
    ax.set_xlabel(tr("Modulus $q$","模数 $q$"),labelpad=3)
    ax.set_ylabel(r"$L_{\mathrm{signed}}$ ($10^6$)",labelpad=4)
    ax.spines["bottom"].set_color(INK)
    ax.legend(loc="lower right",bbox_to_anchor=(1.015,1.014),frameon=False,ncol=2,
              fontsize=8.5,handletextpad=.27,columnspacing=1.15,borderaxespad=0)
    # Both series at actual q; no jitter, interpolation or fitted trend.
    # Schematic (not actual moment vectors): use a calm, lightly shaded convex set.
    ax=fig.add_axes([.635,.235,.325,.58])
    theta=np.linspace(0,2*np.pi,400)
    curve=np.c_[np.cos(theta),.73*np.sin(theta)]
    ax.fill(curve[:,0],curve[:,1],fc="#F4F6F7",ec=SLATE,lw=.9,zorder=0)
    th=np.arange(19)*2*np.pi/19+.06
    pts=np.c_[np.cos(th),.73*np.sin(th)]
    select=pts[[2,8,14]]
    target=select.mean(axis=0)
    ax.scatter(pts[:,0],pts[:,1],s=11,c=SLATE,edgecolor=WHITE,lw=.35,zorder=2)
    ax.add_patch(Polygon(select,closed=True,fc="#DDEAF0",ec=BLUE,lw=1.1,zorder=1))
    ax.scatter(select[:,0],select[:,1],s=31,c=BLUE,ec=WHITE,lw=.7,zorder=4)
    ax.scatter(*target,s=43,marker="D",c=RUST,ec=WHITE,lw=.7,zorder=5)
    ax.text(target[0]+.105,target[1]+.11,r"$y\in\mathrm{ri}\,C$",fontsize=10,va="center")
    ax.text(-.11,.55,"$C$",fontsize=12,color=SECOND)
    ax.set(xlim=(-1.08,1.08),ylim=(-.83,.83),aspect="equal");ax.axis("off")
    fig.text(.795,.151,tr("Schematic","示意图"),ha="center",va="center",
             fontsize=8.1,color=SECOND)
    fig.text(.795,.068,r"$L\leq\left\lfloor N^2/4\right\rfloor+1$",
             ha="center",va="center",fontsize=11.3)
    save(fig, "fig3-proof")
