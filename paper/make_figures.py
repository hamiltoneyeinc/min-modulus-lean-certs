#!/usr/bin/env python3
"""Generate Figures 1 and 2 of paper/main.tex as vector PDFs.

Run from the repository root:

    python3 paper/make_figures.py          # writes paper/figures/*.pdf
    python3 paper/make_figures.py --png    # also writes 300-DPI PNG previews

Figure 1 compares the exact minimum moduli with the proved lower bounds and draws the layer
profiles of Z_14, Z_62 and Z_254. Figure 2 plots the per-modulus prefix counts read from the
archived data/cyclic_n7_n8_results.txt. The check functions re-validate every census terminal set
and premise witness with an exact bitmask test, check zero-prefix counts and selected prefix totals
from the archived census, recompute all Table 5 fixture values and brute-force the minima for
n <= 5 against Python constants matching paper/main.tex (the script does not parse the LaTeX
source), and stop the run on any disagreement. Figures are drawn at their placed width (6.50 in),
so font sizes print at true size.
"""
from __future__ import annotations

import argparse
import math
import re
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib import font_manager  # noqa: E402
from matplotlib.lines import Line2D  # noqa: E402
from matplotlib.ticker import NullLocator  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "paper" / "figures"
DATA = ROOT / "data" / "cyclic_n7_n8_results.txt"

WIDTH = 6.50  # inches: US Letter with 1 in side margins

BLACK = "#000000"
GRID = "#5a6772"
# Okabe-Ito colors
BLUE = "#0072B2"
SKY = "#56B4E9"
ORANGE = "#E69F00"
VERMILLION = "#D55E00"
GREEN = "#009E73"

# Numbers printed in paper/main.tex.
# (n, N) -> canonical valid n-sets reported by the census
PAPER_TERMINAL = {
    (7, 124): 10, (7, 126): 4, (7, 127): 6,
    (8, 248): 12, (8, 252): 6, (8, 254): 14, (8, 255): 4,
}
# (n, N) -> doubling-injective sets with N odd or A balanced (premise of MLG_{j=4, n<=8})
PAPER_PREMISE = {(7, 127): 6, (8, 255): 4}
# n -> moduli without a valid (n-1)-element prefix
PAPER_ZERO_PREFIX_MODULI = {7: 6, 8: 21}
# (n, N) -> canonical valid (n-1)-element prefixes quoted in the caption of Figure 2
PAPER_PREFIX_EXAMPLES = {(7, 123): 103_800, (8, 247): 540_726}
# Exact minimum modulus. n <= 5: brute force below; n = 6: Lean (min_modulus_uncond_le_6) and
# Fonollosa's construction; n = 7, 8: the census.
PAPER_NMIN = {2: 2, 3: 6, 4: 12, 5: 28, 6: 60, 7: 124, 8: 248}
# Exact doubling-injective minimum (Proposition prop:dbl). n <= 5: brute force below;
# n = 6: duality bound and Z_62; n = 7, 8: the census.
PAPER_NDBL = {3: 7, 4: 14, 5: 31, 6: 62, 7: 127, 8: 254}
BRUTE_FORCE_MAX_N = 5
# name -> (modulus, set, gaps |K_j| - |S_{j-1}| for j = 2, ..., n-1, |2A + 2A|)
FIXTURES = {
    "Z14": (14, (0, 1, 4, 6), (0, 0), 7),
    "Z62": (62, (0, 1, 16, 24, 28, 30), (0, 0, 0, 0), 16),
    "Bin63": (63, (0, 1, 3, 7, 15, 31), (0, 0, 0, 0), 21),
    "N64_tight": (64, (0, 22, 30, 39, 46, 50), (0, 1, 0, 0), 16),
    "Z254": (254, (0, 1, 64, 96, 112, 120, 124, 126), (0, 0, 0, 0, 0, 0), 29),
    "Bin255": (255, (0, 1, 3, 7, 15, 31, 63, 127), (0, 0, 0, 0, 0, 0), 36),
}

VALID_RE = re.compile(r"^VALID n=(\d+) N=(\d+) A=((?: \d+)+)$")
ROW_RE = re.compile(
    r"^n=(\d+) N=(\d+) prefixes=((?: \d+)+) layer_cases=(\d+) min_gap=(-?\d+) "
    r"layer_failures=(\d+) minimum_failures=(\d+)$"
)

plt.rcParams.update({
    "font.family": "sans-serif",
    "font.sans-serif": ["Liberation Sans", "DejaVu Sans"],
    "mathtext.fontset": "custom",
    "mathtext.rm": "Liberation Sans",
    "mathtext.it": "Liberation Sans:italic",
    "mathtext.bf": "Liberation Sans:bold",
    "mathtext.cal": "Liberation Sans",
    "mathtext.sf": "Liberation Sans",
    "mathtext.tt": "DejaVu Sans",
    "mathtext.fallback": None,
    "font.size": 8.5,
    "axes.titlesize": 9,
    "axes.titlepad": 5,
    "axes.labelsize": 8.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 8.5,
    "text.color": BLACK,
    "axes.edgecolor": BLACK,
    "axes.labelcolor": BLACK,
    "xtick.color": BLACK,
    "ytick.color": BLACK,
    "axes.linewidth": 0.6,
    "xtick.major.width": 0.6,
    "ytick.major.width": 0.6,
    "xtick.major.size": 3,
    "ytick.major.size": 3,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "axes.axisbelow": True,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})


def require(condition: bool, message: str) -> None:
    if not condition:
        raise SystemExit(f"Check failed: {message}")


# Exact arithmetic on subsets of Z/NZ, stored as bitmasks (bit i is the residue i).

def popcount(mask: int) -> int:
    return bin(mask).count("1")


def rotate(mask: int, shift: int, modulus: int) -> int:
    """Translate a set of residues by shift modulo the modulus."""
    shift %= modulus
    if shift == 0:
        return mask
    full = (1 << modulus) - 1
    return ((mask << shift) | (mask >> (modulus - shift))) & full


def sumset(mask: int, A: tuple[int, ...], modulus: int, factor: int = 1) -> int:
    """Return the set (factor * A) + mask."""
    out = 0
    for a in A:
        out |= rotate(mask, factor * a, modulus)
    return out


def layers(A: tuple[int, ...], modulus: int, top: int) -> list[int]:
    """Return the multiset-sum layers [S_0, S_1, ..., S_top]."""
    S = [1]
    for _ in range(top):
        S.append(sumset(S[-1], A, modulus))
    return S


def repeat_layer(A: tuple[int, ...], modulus: int, S: list[int], k: int) -> int:
    """Return K_k = 2A + S_{k-2}, the k-multiset sums with a repeated element."""
    return sumset(S[k - 2], A, modulus, 2) if k >= 2 else 0


def is_valid(A: tuple[int, ...], modulus: int) -> bool:
    """A is valid iff its total p is not in K_n (the test of Lean checkValidMod)."""
    n = len(A)
    S = layers(A, modulus, n - 2)
    p = sum(A) % modulus
    return ((repeat_layer(A, modulus, S, n) >> p) & 1) == 0


def doubling_injective(A: tuple[int, ...], modulus: int) -> bool:
    return len({(2 * a) % modulus for a in A}) == len(A)


def parity_counts(A: tuple[int, ...]) -> tuple[int, int]:
    even = sum(1 for a in A if a % 2 == 0)
    return even, len(A) - even


def balanced(A: tuple[int, ...], modulus: int) -> bool:
    even, odd = parity_counts(A)
    return modulus % 2 == 0 and even >= 2 and odd >= 2


def layer_gap(A: tuple[int, ...], modulus: int, j: int) -> int:
    """Return |K_j| - |S_{j-1}|."""
    S = layers(A, modulus, j - 1)
    return popcount(repeat_layer(A, modulus, S, j)) - popcount(S[j - 1])


def minmod(n: int) -> int:
    """Fonollosa's conjectured minimum 2^n - 2^floor(log2 n)."""
    return 2 ** n - 2 ** (n.bit_length() - 1)


def binomial_target(n: int, k: int) -> int:
    """F(n, k) = C(n, 1) + ... + C(n, k)."""
    return sum(math.comb(n, i) for i in range(1, k + 1))


def least_modulus(n: int, doubling_injective_only: bool) -> int:
    """Brute-force the least N with a valid n-set (translate so that 0 is in A)."""
    for modulus in range(n, 2 ** n + 1):
        for rest in combinations(range(1, modulus), n - 1):
            A = (0,) + rest
            if doubling_injective_only and not doubling_injective(A, modulus):
                continue
            if is_valid(A, modulus):
                return modulus
    raise SystemExit(f"Check failed: no valid {n}-set below 2^{n}")


# Checks against the census file and the paper.

def read_census(path: Path) -> tuple[dict, dict]:
    rows: dict[tuple[int, int], dict] = {}
    sets: dict[tuple[int, int], list[tuple[int, ...]]] = defaultdict(list)
    for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        line = line.rstrip()
        if not line:
            continue
        match = VALID_RE.match(line)
        if match:
            sets[(int(match[1]), int(match[2]))].append(tuple(int(x) for x in match[3].split()))
            continue
        match = ROW_RE.match(line)
        require(match is not None, f"line {number} of {path.name} has an unknown format")
        key = (int(match[1]), int(match[2]))
        require(key not in rows, f"duplicate summary row n={key[0]} N={key[1]}")
        rows[key] = {
            "prefixes": [int(x) for x in match[3].split()],
            "layer_cases": int(match[4]),
            "min_gap": int(match[5]),
            "layer_failures": int(match[6]),
            "minimum_failures": int(match[7]),
        }
    return rows, dict(sets)


def check_census(rows: dict, sets: dict) -> dict:
    """Re-check every summary row and every reported set of the n = 7, 8 census."""
    expected_keys = [(7, N) for N in range(64, 128)] + [(8, N) for N in range(128, 256)]
    require(sorted(rows) == expected_keys, "192 summary rows: N = 64..127 for n = 7, N = 128..255 for n = 8")
    require(set(sets) <= set(rows), "every valid set belongs to a summarized modulus")
    require({key: len(family) for key, family in sets.items()} == PAPER_TERMINAL, "valid sets per modulus")
    require(sum(PAPER_TERMINAL.values()) == 56, "56 valid sets in total")

    for (n, N), row in rows.items():
        name = f"n={n} N={N}"
        prefixes = row["prefixes"]
        require(len(prefixes) == n - 1, f"{name}: prefix counts for sizes 2..n")
        require(prefixes[0] == sum(1 for d in range(1, N) if N % d == 0), f"{name}: one anchor per proper divisor")
        require(prefixes[-1] == len(sets.get((n, N), [])), f"{name}: terminal count equals the VALID lines")
        require(row["layer_failures"] == 0 and row["minimum_failures"] == 0, f"{name}: no failure")
        expected = PAPER_PREMISE.get((n, N), 0)
        require(row["layer_cases"] == expected, f"{name}: premise witnesses")
        require(row["min_gap"] == (0 if expected else -1), f"{name}: minimum gap")

    premise = Counter()
    for (n, N), family in sets.items():
        for A in family:
            name = f"n={n} N={N} A={A}"
            require(len(A) == n and list(A) == sorted(set(A)) and A[0] == 0 and A[-1] < N, f"{name}: canonical form")
            require(is_valid(A, N), f"{name}: validity")
            even, odd = parity_counts(A)
            if N % 2 == 0:
                require(min(even, odd) <= 1, f"{name}: no balanced set at even N")
            injective = doubling_injective(A, N)
            if N < PAPER_NDBL[n]:
                require(not injective, f"{name}: antipodal pair below the doubling-injective minimum")
            if injective:
                gap = layer_gap(A, N, 4)
                require(gap >= 0, f"{name}: |K_4| >= |S_3|")
                if N % 2 == 1 or balanced(A, N):
                    require(gap == 0, f"{name}: premise witness is tight")
                    premise[(n, N)] += 1
    require(dict(premise) == PAPER_PREMISE, "premise witnesses recomputed from the sets")

    for n in (7, 8):
        moduli = [N for (m, N) in sets if m == n]
        require(min(moduli) == PAPER_NMIN[n] == minmod(n), f"N_min({n})")
        injective = [N for (m, N), family in sets.items() if m == n and any(doubling_injective(A, N) for A in family)]
        require(min(injective) == PAPER_NDBL[n], f"doubling-injective minimum for n = {n}")
        zero = [N for (m, N), row in rows.items() if m == n and row["prefixes"][n - 3] == 0]
        require(len(zero) == PAPER_ZERO_PREFIX_MODULI[n], f"moduli without an ({n}-1)-prefix")
        require(max(zero) < minmod(n), f"zero-prefix moduli lie below the minimum for n = {n}")
    for (n, N), count in PAPER_PREFIX_EXAMPLES.items():
        require(rows[(n, N)]["prefixes"][n - 3] == count, f"prefix example n={n} N={N}")
    return rows


def check_fixtures() -> dict[str, list[int]]:
    """Recompute Table tab:extremizers and the layer profiles of Figure 1(b)."""
    profiles = {}
    for name, (N, A, gaps, doubled) in FIXTURES.items():
        n = len(A)
        require(len({a % N for a in A}) == n, f"{name}: distinct residues")
        require(is_valid(A, N), f"{name}: validity")
        require(doubling_injective(A, N), f"{name}: doubling injectivity")
        S = layers(A, N, n - 1)
        found = tuple(popcount(repeat_layer(A, N, S, j)) - popcount(S[j - 1]) for j in range(2, n))
        require(found == gaps, f"{name}: layer gaps {found}")
        D = sorted({(2 * a) % N for a in A})
        size = len({(x + y) % N for x, y in combinations_with_replacement(D, 2)})
        require(size == doubled, f"{name}: |2A + 2A| = {size}")
        sidon = size == math.comb(n + 1, 2)
        translate = any({(a + t) % N for a in A} == set(D) for t in range(N))
        binary = name.startswith("Bin")
        require(sidon == binary and translate == binary, f"{name}: Sidon and translate profile of 2A")
        if not any(gaps):
            require(all(popcount(S[k]) == binomial_target(n, k) for k in range(1, n)), f"{name}: |S_k| = F(n, k)")
        profiles[name] = [popcount(mask) for mask in S]

    for n in (4, 6, 8):
        N = 2 ** n - 2
        Z = (0, 1) + tuple(2 ** (n - 1) - 2 ** k for k in range(n - 2, 0, -1))
        require(Z == FIXTURES[f"Z{N}"][1], f"reflected formula for Z_{N}")
        require(profiles[f"Z{N}"][n - 1] == N, f"Z_{N}: S_(n-1) fills the group")
    for n in (3, 5, 7):
        N = 2 ** n - 2
        Z = (0, 1) + tuple(2 ** (n - 1) - 2 ** k for k in range(n - 2, 0, -1))
        require(sum(Z) == (n - 3) * 2 ** (n - 1) + 3 and sum(Z) % N == n, f"odd n = {n}: sum of the reflected set")
        require(not is_valid(Z, N), f"odd n = {n}: the reflected set is invalid")
    return profiles


def check_minima() -> None:
    """Check the exact minima of Figure 1(a) and Proposition prop:dbl."""
    for n in range(2, BRUTE_FORCE_MAX_N + 1):
        require(least_modulus(n, False) == PAPER_NMIN[n], f"brute-force N_min({n})")
        if n >= 3:
            require(least_modulus(n, True) == PAPER_NDBL[n], f"brute-force doubling-injective minimum, n = {n}")
    require(2 * binomial_target(6, 3) - math.comb(6, 3) == PAPER_NDBL[6] == FIXTURES["Z62"][0], "n = 6 bound")
    for n in range(2, 9):
        require(PAPER_NMIN[n] == minmod(n), f"N_min({n}) = minModulus({n})")
        require(2 ** (n - 1) <= PAPER_NMIN[n], f"N >= 2^(n-1) at n = {n}")
    for n in range(3, 9):
        require(PAPER_NDBL[n] == 2 ** n - (2 if n % 2 == 0 else 1), f"parity pattern at n = {n}")
        require(PAPER_NMIN[n] < PAPER_NDBL[n], f"antipodal sets attain the minimum at n = {n}")
    for n in range(4, 9):
        bound = 2 ** (n - 1) + 2 * n - 2
        require(bound <= PAPER_NDBL[n] and (bound == PAPER_NDBL[n]) == (n == 4), f"linear bound at n = {n}")


# Drawing.

def add_axes_inches(fig, left: float, bottom: float, width: float, height: float):
    """Add axes at a position given in inches."""
    fig_w, fig_h = fig.get_size_inches()
    return fig.add_axes([left / fig_w, bottom / fig_h, width / fig_w, height / fig_h])


def add_grid(ax, axis: str = "y") -> None:
    ax.grid(axis=axis, linestyle="--", linewidth=0.5, color=GRID, alpha=0.35)


def save(fig, name: str, png: bool) -> None:
    OUT.mkdir(parents=True, exist_ok=True)
    pdf_path = OUT / f"{name}.pdf"
    fig.savefig(pdf_path, metadata={"CreationDate": None})
    print(f"Generated {pdf_path.relative_to(ROOT)}")
    if png:
        png_path = OUT / f"{name}.png"
        fig.savefig(png_path, dpi=300)
        print(f"Generated {png_path.relative_to(ROOT)}")
    plt.close(fig)


def fig1_bounds_profiles(profiles: dict[str, list[int]], png: bool) -> None:
    fig = plt.figure(figsize=(WIDTH, 2.70))

    # (a) Distance 2^n - N below 2^n. Marker sizes are nested where two series share a point.
    ax = add_axes_inches(fig, 0.62, 0.50, 2.55, 1.80)
    ax.set_yscale("log", base=2)
    all_n = list(range(2, 9))
    series = [
        ("Bound, all sets", all_n, lambda n: 2 ** (n - 1), "o", SKY, 8.0, "-"),
        ("Bound, doubling-injective", list(range(4, 9)), lambda n: 2 ** (n - 1) + 2 * n - 2, "^", ORANGE, 8.0, "-"),
        ("Exact minimum", all_n, lambda n: PAPER_NMIN[n], "s", BLACK, 4.8, "-"),
        ("Exact, doubling-injective", list(range(3, 9)), lambda n: PAPER_NDBL[n], "D", VERMILLION, 4.4, "--"),
    ]
    for order, (label, ns, modulus, marker, color, size, style) in enumerate(series):
        ax.plot(ns, [2 ** n - modulus(n) for n in ns], linestyle=style, linewidth=0.9, color=color,
                marker=marker, markersize=size, markerfacecolor=color, markeredgecolor=BLACK,
                markeredgewidth=0.4, label=label, zorder=3 + order)
    ax.set_xlim(1.6, 8.4)
    ax.set_xticks(all_n)
    ax.set_ylim(0.6, 2048)
    ticks = [1, 4, 16, 64, 256, 1024]
    ax.set_yticks(ticks)
    ax.set_yticklabels([str(tick) for tick in ticks])
    ax.yaxis.set_minor_locator(NullLocator())
    ax.set_xlabel("Set size $n$")
    ax.set_ylabel("Gap $2^n - N$")
    ax.set_title("(a) Distance below $2^n$")
    add_grid(ax)
    ax.legend(loc="upper left", frameon=False, handlelength=1.8, handletextpad=0.5, labelspacing=0.3,
              borderaxespad=0.2, borderpad=0)

    # (b) Layer sizes of the reflected extremizers against the cumulative binomial target.
    ax = add_axes_inches(fig, 3.80, 0.50, 2.55, 1.80)
    handles = []
    for name, marker, color, size in (("Z14", "^", ORANGE, 6.2), ("Z62", "s", GREEN, 5.0), ("Z254", "o", BLUE, 4.8)):
        N, A = FIXTURES[name][0], FIXTURES[name][1]
        n = len(A)
        ks = list(range(1, n))
        ax.plot(ks, [binomial_target(n, k) / N for k in ks], color=BLACK, linewidth=0.8, zorder=2)
        (handle,) = ax.plot(ks, [profiles[name][k] / N for k in ks], linestyle="none", marker=marker,
                            markersize=size, markerfacecolor=color, markeredgecolor=BLACK, markeredgewidth=0.4,
                            label=f"$Z_{{{N}}}$, $n$ = {n}", zorder=3)
        handles.append(handle)
    handles.append(Line2D([], [], color=BLACK, linewidth=0.8, label="Binomial target"))
    ax.set_xlim(0.6, 7.4)
    ax.set_xticks(range(1, 8))
    ax.set_ylim(0, 1.08)
    ax.set_yticks([0, 0.25, 0.5, 0.75, 1.0])
    ax.set_yticklabels(["0", "0.25", "0.5", "0.75", "1"])
    ax.set_xlabel("Multiset size $k$")
    ax.set_ylabel("Layer size $|S_k|/N$")
    ax.set_title("(b) Layer profiles of $Z_{2^n-2}$")
    add_grid(ax)
    ax.legend(handles=handles, loc="lower right", frameon=False, handlelength=1.6, handletextpad=0.5,
              labelspacing=0.3, borderaxespad=0.2, borderpad=0)
    save(fig, "fig1_bounds_profiles", png)


def fig2_cyclic_census(rows: dict, png: bool) -> None:
    height = 2.75
    fig = plt.figure(figsize=(WIDTH, height))
    panels = [
        (7, 0.62, (62, 129), list(range(64, 129, 16)), "(a) $n$ = 7, 64 ≤ $N$ ≤ 127"),
        (8, 3.78, (125, 257), list(range(128, 257, 32)), "(b) $n$ = 8, 128 ≤ $N$ ≤ 255"),
    ]
    for n, left, xlim, xticks, title in panels:
        ax = add_axes_inches(fig, left, 0.48, 2.60, 1.72)
        ax.set_yscale("log")
        moduli = sorted(N for (m, N) in rows if m == n)
        prefix = [(N, rows[(n, N)]["prefixes"][n - 3]) for N in moduli if rows[(n, N)]["prefixes"][n - 3] > 0]
        terminal = [(N, rows[(n, N)]["prefixes"][-1]) for N in moduli if rows[(n, N)]["prefixes"][-1] > 0]
        ax.plot([N for N, _ in prefix], [c for _, c in prefix], linestyle="none", marker="o", markersize=3.0,
                markerfacecolor=BLUE, markeredgecolor=BLACK, markeredgewidth=0.3, zorder=3)
        ax.plot([N for N, _ in terminal], [c for _, c in terminal], linestyle="none", marker="D", markersize=5.0,
                markerfacecolor=VERMILLION, markeredgecolor=BLACK, markeredgewidth=0.4, zorder=4)
        ax.axvline(minmod(n), linestyle="--", linewidth=0.8, color=BLACK, zorder=2)
        counts = ", ".join(str(c) for _, c in terminal)
        where = ", ".join(str(N) for N, _ in terminal)
        ax.text(xlim[0] + 0.03 * (xlim[1] - xlim[0]), 6e7, f"Valid {n}-sets:\n{counts} at\nN = {where}",
                ha="left", va="top", linespacing=1.25)
        ax.set_xlim(*xlim)
        ax.set_xticks(xticks)
        ax.set_ylim(0.5, 1e8)
        ax.set_yticks([1, 1e2, 1e4, 1e6, 1e8])
        ax.set_yticklabels(["1", "$10^2$", "$10^4$", "$10^6$", "$10^8$"])
        ax.yaxis.set_minor_locator(NullLocator())
        ax.set_xlabel("Modulus $N$")
        if n == 7:
            ax.set_ylabel("Canonical sets")
        ax.set_title(title)
        add_grid(ax)

    handles = [
        Line2D([], [], linestyle="none", marker="o", markersize=4.0, markerfacecolor=BLUE, markeredgecolor=BLACK,
               markeredgewidth=0.3, label="Valid $(n-1)$-element prefixes"),
        Line2D([], [], linestyle="none", marker="D", markersize=5.0, markerfacecolor=VERMILLION,
               markeredgecolor=BLACK, markeredgewidth=0.4, label="Valid $n$-element sets"),
        Line2D([], [], linestyle="--", linewidth=0.8, color=BLACK, label="Conjectured minimum"),
    ]
    fig.legend(handles=handles, loc="center", bbox_to_anchor=(0.5, 2.60 / height), ncol=3, frameon=False,
               handlelength=1.6, handletextpad=0.4, columnspacing=1.6, borderpad=0)
    save(fig, "fig2_cyclic_census", png)


def main() -> None:
    parser = argparse.ArgumentParser(description="Generate the vector figures of paper/main.tex")
    parser.add_argument("--png", action="store_true", help="also write 300-DPI PNG previews")
    args = parser.parse_args()

    for family in ("Liberation Sans", "DejaVu Sans"):
        font_manager.findfont(family, fallback_to_default=False)  # raises ValueError if absent

    rows = check_census(*read_census(DATA))
    profiles = check_fixtures()
    check_minima()
    print("Checks passed: 192 census rows and 56 valid sets; 10 tight premise witnesses; "
          "6 fixtures; minima for n = 2..8")
    fig1_bounds_profiles(profiles, args.png)
    fig2_cyclic_census(rows, args.png)


if __name__ == "__main__":
    main()
