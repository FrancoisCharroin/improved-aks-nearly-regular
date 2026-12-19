# Removing the Logarithmic Factor from Almost-Regular Induced Subgraphs

**Sharp Constants, Variational Regularization, and a Graphon Barrier**

*François Charroin (December 2026)*

Companion repository for [`paper.pdf`](paper.pdf) ([LaTeX source](paper/improved_aks.tex), [BibTeX](paper/refs.bib)), containing the complete Lean 4 + Mathlib formalization of the deterministic main theorems and standalone Python certification scripts.

---

## Main Results

Following Alon, Krivelevich, and Sudakov (2008), a finite simple graph $H$ is **$c$-nearly regular** ($c = 1 + \varepsilon$, $\varepsilon > 0$) if $\Delta(H) \le c \cdot \delta(H)$ (with empty/independent graphs trivially satisfying $\Delta = \delta = 0$). Let $f(G, c)$ be the maximum order of a $c$-nearly regular induced subgraph of $G$, $f(n, c) := \min_{|V(G)| = n} f(G, c)$, and $f^+(G, c)$ the maximum order when additionally requiring $\delta(H) \ge 1$.

Define the log-free rational exponent function and its exact logarithmic counterpart on $\varepsilon \in (0, 1]$:

$$C_{\mathrm{rat}}(\varepsilon) := \frac{81(1+\varepsilon)^3 + 8\varepsilon^3}{4(3+\varepsilon)}, \qquad C_{\mathrm{sharp}}(\varepsilon) := \frac{\ln\!\left(\frac{3(1+\varepsilon)}{3+\varepsilon}\right)}{\ln\!\left(1 + \frac{8\varepsilon^3}{81(1+\varepsilon)^3}\right)}\,\varepsilon^2,$$

satisfying $C_{\mathrm{sharp}}(\varepsilon) \le C_{\mathrm{rat}}(\varepsilon)$ on $(0, 1]$, $\lim_{\varepsilon \to 0^+} C_{\mathrm{sharp}}(\varepsilon) = \lim_{\varepsilon \to 0^+} C_{\mathrm{rat}}(\varepsilon) = \frac{27}{4} = 6.75$, $C_{\mathrm{rat}}(\varepsilon) \le \frac{27}{4}(1 + 4\varepsilon) \le 20$ on $(0, 1/2]$, and $C_{\mathrm{rat}}(\varepsilon) \le 41$ on $(0, 1]$.

- **Theorem 1 (Improved Dense AKS — No $\ln(1/\varepsilon)$, Sharp Constant $27/4$):** For every $\varepsilon, p \in (0, 1]$ and every $n$-vertex simple graph $G$ with combinatorial density $d(G) \ge p$ and $n \ge \frac{240}{\varepsilon^3} p^{-C_{\mathrm{rat}}(\varepsilon)/\varepsilon^2}$, $G$ contains a $(1+\varepsilon)$-nearly regular induced subgraph $G^* = G[S^*]$ with $\delta(G^*) > \frac{p^{C_{\mathrm{rat}}(\varepsilon)/\varepsilon^2} n - 1}{1+\varepsilon} p > 0$ (hence $\delta(G^*) \ge 1$) and
  $$|S^*| > \left(1 - \frac{2\varepsilon}{3(1+\varepsilon)}\right) p^{C_{\mathrm{rat}}(\varepsilon)/\varepsilon^2} n > (1 - \varepsilon)\, p^{C_{\mathrm{rat}}(\varepsilon)/\varepsilon^2} n = (1 - \varepsilon)\, p^{\frac{27/4 + O(\varepsilon)}{\varepsilon^2}} n.$$
  In particular, $f^+(G, 1+\varepsilon) > (1-\varepsilon) p^{20/\varepsilon^2} n$ on $(0, 1/2]$ and $>(1-\varepsilon) p^{41/\varepsilon^2} n$ on $(0, 1]$ (with tighter fixed-$q = \frac{1}{2}$ envelopes $\frac{1}{2} p^{15/\varepsilon^2} n$ on $(0, 1/2]$ and $\frac{1}{2} p^{23/\varepsilon^2} n$ on $(0, 1]$).
- **Theorem 2 (Improved General AKS — Universal All-$n$ and Sharp $4/27$):**
  - *(Universal all-$n \ge 1$, all-$\varepsilon \in (0, 1]$):* $f(n, 1+\varepsilon) \ge n^{\varepsilon^2 / 100}$ (and via fixed $q = \frac{1}{2}$, $n^{\varepsilon^2/60}$ on $(0, 1]$ and $n^{\varepsilon^2/36}$ on $(0, 1/2]$).
  - *(Sharp $4/27$ form):* For all $\varepsilon \in (0, 1]$ and $n \ge (240/\varepsilon^3)^{(2 C_{\mathrm{rat}}(\varepsilon) + 3\varepsilon^2)/(3\varepsilon^2)}$, $f(n, 1+\varepsilon) \ge n^{\varepsilon^2 / (C_{\mathrm{rat}}(\varepsilon) + 2\varepsilon^2)} = n^{\frac{4}{27 + O(\varepsilon)}\varepsilon^2}$.
- **Corollary 2.1 (Sharp Dichotomy — $8/81$ vs. $(1-\varepsilon)n^{1/3}$):** For all $\varepsilon \in (0, 1]$ and $n \ge (240/\varepsilon^3)^3 = 13{,}824{,}000/\varepsilon^9$, every $n$-vertex graph has either $\alpha(G) \ge n^{2\varepsilon^2 / (3 C_{\mathrm{rat}}(\varepsilon) + \varepsilon^2)} = n^{\frac{8}{81 + O(\varepsilon)}\varepsilon^2}$ or a $(1+\varepsilon)$-nearly regular induced subgraph $G^*$ with $\delta(G^*) \ge 1$ and $|V(G^*)| > (1 - \varepsilon) n^{1/3}$.
- **Theorem 3 & Proposition 3.1 (Variational Box-QP Regularization):** An independent non-convex Box-QP + envelope integral identity method matching the sharp constant $27/4$ while strictly outperforming unweighted peeling on unbalanced bipartite graphs $K_{(1/2-\delta)n, (1/2+\delta)n}$ (exact fractional ratio $1$ vs. $1 + \Theta(\sqrt{\varepsilon_0})$).
- **Theorem 4 & Proposition 5 (Graphon, Finite-Graph, and Oscillation Barriers):** Conditionally negative-definite graphons built from the interval distance kernel ($\gamma = 1$, $\varepsilon_{\mathrm{frac}} = \Omega(\alpha \varepsilon_0^{2/3})$) and periodic Riesz kernels on $\mathbb{T} = \mathbb{R}/\mathbb{Z}$ ($\gamma \in (0, 1]$, $\varepsilon_{\mathrm{frac}} = \Omega_\gamma(\alpha^{2/(1+\gamma)} \varepsilon_0^{(1+\gamma)/(2+\gamma)}) \to \varepsilon_0^{1/2}$ as $\gamma \to 0^+$), transferred to cell-averaged $W$-random simple graphs $G_n$ w.p. $\ge 1 - 3e^{-n}$, prove that no procedure extracting a constant-fraction nearly regular induced subgraph from a one-sided density cap can break $\varepsilon_0^{1/2}$; a deterministic $4$-ary fractal family shows naive two-sided subgraph density increment fails to terminate.

---

## Comparison Against Alon–Krivelevich–Sudakov (2008)

Dense columns report $C(\varepsilon)$ in $p^{C(\varepsilon)/\varepsilon^2} n$; general columns report $D(\varepsilon)$ in $n^{\varepsilon^2 / D(\varepsilon)}$ (matching Table 1 of [`paper.pdf`](paper.pdf) verbatim):

| $\varepsilon$ | AKS (2008) $144\ln(6/\varepsilon)$ | Thm 1 $C_{\mathrm{sharp}}(\varepsilon)$ | Thm 1 $C_{\mathrm{rat}}(\varepsilon)$ | Fixed $q=\frac{1}{2}$ $C_{1/2}(\varepsilon)$ | Dense Gain | AKS (2008)$^*$ $250\ln(1/\varepsilon)$ | Thm 2(b) $C_{\mathrm{rat}}+2\varepsilon^2$ | Gen. Gain |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $0.500$ | $357.83$ | $17.21$ | $19.60$ | $14.64$ | $20.8\times$ | $173.29^*$ | $20.10$ | $8.6\times$ |
| $0.200$ | $489.77$ | $10.31$ | $10.94$ | $14.57$ | $47.5\times$ | $402.36^*$ | $11.02$ | $36.5\times$ |
| $0.100$ | $589.59$ | $8.43$ | $8.70$ | $14.56$ | $70.0\times$ | $575.65^*$ | $8.72$ | $66.1\times$ |
| $0.050$ | $689.40$ | $7.56$ | $7.69$ | $14.56$ | $91.2\times$ | $748.93^*$ | $7.69$ | $97.4\times$ |
| $0.010$ | $921.16$ | $6.91$ | $6.93$ | $14.56$ | $133.3\times$ | $1151.29^*$ | $6.93$ | $166.1\times$ |
| $0.001$ | $1252.73$ | $6.77$ | $6.77$ | $14.56$ | $185.2\times$ | $1726.94^*$ | $6.77$ | $255.2\times$ |
| $\to 0^+$ | $\to \infty$ | **$6.75$** | **$6.75$** | $7.69^{**}$ | $\Theta(\ln\frac{1}{\varepsilon})$ | $\to \infty$ | **$6.75$** | $\Theta(\ln\frac{1}{\varepsilon})$ |

$^*$ Verbatim AKS (2008) Theorem 1.3 denominator $250\ln(1/\varepsilon)$ (the proof derives $216\ln(6/\varepsilon)$, giving $1381.7$ at $\varepsilon = 0.01$ and $1879.1$ at $\varepsilon = 0.001$, i.e., $199\times$ and $278\times$ gains). Corollary 2.1 dichotomy denominator $\frac{3}{2} C_{\mathrm{rat}} + \frac{1}{2}\varepsilon^2$ takes values $29.52, 16.43, 13.05, 11.53, 10.40, 10.15 \to 10.125 = 81/8$.  
$^{**}$ Here $C_{1/2}(\varepsilon) := \frac{\ln 2}{\ln(1+\varepsilon^2/21)}\varepsilon^2$ ($\varepsilon \in (0, 1/2]$, Remark 1, approaching $14.56 < 15$ as $\varepsilon \to 0^+$); optimizing $(a_1, a_2)$ at fixed $q = \frac{1}{2}$ yields the limit $7.69$.

---

## Lean 4 Verification

The deterministic pipeline of Section 2 (Lemmas 1–4, Theorem 1(a)–(b), Theorem 2(a)–(b), and Corollary 2.1, together with the Mathlib `SimpleGraph.induce` bridge) is formally verified in Lean 4 (`v4.33.1`) with Mathlib (`v4.33.1`) across 2,970 lines with **zero `sorry`**, **zero warnings**, and **standard axioms only** (`[propext, Classical.choice, Quot.sound]`).

```bash
cd lean
lake exe cache get
lake build
lake env lean VerifyAxioms.lean
```

Main verified declarations in `ImprovedAKS`:
- `ImprovedAKS.degIn_eq_induce_degree`, `ImprovedAKS.edgeCount_eq_induce_card_edgeFinset`
- `ImprovedAKS.lemma1_density_increment`, `ImprovedAKS.lemma2a_regularize_exact`, `ImprovedAKS.lemma2b_regularize_sharp`
- `ImprovedAKS.C_sharp_le_C_rat`, `ImprovedAKS.tendsto_C_rat_27_4`, `ImprovedAKS.turan_indep_set`, `ImprovedAKS.turan_indep_set_pairDensity`
- `ImprovedAKS.theorem1a_dense_sharp`, `ImprovedAKS.theorem1b_dense_linear_half`, `ImprovedAKS.theorem1b_dense_universal_half`, `ImprovedAKS.theorem1b_dense_universal_one`
- `ImprovedAKS.theorem2a_general_universal`, `ImprovedAKS.theorem2b_general_sharp`, `ImprovedAKS.corollary2_1_dichotomy`

---

## Python Certification Scripts

Both standalone verification scripts run from the repository root (requiring Python 3.10+, `numpy`, and `scipy` for the second script; the first uses only the Python standard library):

```bash
python scripts/certify_aks_constants.py
python scripts/certify_barrier_and_qp.py
```

- `scripts/certify_aks_constants.py`: exact `fractions.Fraction` verification of all finite-$n$ discretization, floor/ceiling, rational polynomial, and exponent bounds for Lemmas 1–3, Theorems 1–2, and Corollary 2.1 (14,674 standalone grid points, 0 violations) and reproduction of Table 1.
- `scripts/certify_barrier_and_qp.py`: verification of Theorem 3 Steps 1–4 & Table 3 unbalanced bipartite comparison, Theorem 4(a)–(b) interval and periodic Riesz barrier bounds across $\gamma \in \{1.0, 0.75, 0.50, 0.25, 0.10\}$, Theorem 4(c) cell-averaged $W$-random finite-graph transfer, and Proposition 5 $4^L$ two-sided oscillation witnesses (all 4 suites, 0 violations).

---

## Repository Layout

```text
.
├── README.md
├── paper.pdf                          # Compiled 17-page manuscript (vector Type 1 fonts)
├── paper/
│   ├── improved_aks.tex               # LaTeX manuscript source
│   └── refs.bib                       # Verified bibliography (21 entries)
├── lean/
│   ├── lean-toolchain                 # leanprover/lean4:v4.33.1
│   ├── lakefile.toml                  # Lake configuration (mathlib v4.33.1)
│   ├── lake-manifest.json             # Pinned dependency revisions
│   ├── ImprovedAKS.lean               # Root module + Mathlib SimpleGraph.induce bridge
│   ├── VerifyAxioms.lean              # #print axioms audit script
│   └── ImprovedAKS/
│       ├── Defs.lean                  # Graph degree/density definitions & double counting
│       ├── Turan.lean                 # Deterministic Turán independent-set bound
│       ├── DensityIncrement.lean      # Lemma 1 (constant-shrinkage density increment)
│       ├── Regularize.lean            # Lemma 2(a)–(b) (retained-e₁ & sharp rational params)
│       └── MainTheorems.lean          # Lemma 3, Theorems 1–2, and Corollary 2.1
└── scripts/
    ├── certify_aks_constants.py       # Exact rational certification for Section 2 & Table 1
    └── certify_barrier_and_qp.py      # Analytic & numerical certification for Sections 3–4
```

---

## Companion Manuscripts & Literature Context

This manuscript is part of a three-paper Lean 4 verified suite on the Alon–Krivelevich–Sudakov (2008) almost-regular induced subgraph problem:

- **Universal Rank-$1$ Upper Bounds:** *Universal rank-$1$ upper bounds for nearly regular induced subgraphs: simultaneous improvement over Alon–Krivelevich–Sudakov and graphon variational structure* (Charroin, December 2026) — sharpens AKS (2008) Proposition 1.5 simultaneously for all $c \ge 1 + (\ln n)^{-1}$ to $f(G_n, c) \le (2 + o(1))\frac{\ln c}{\ln n} n$ and develops the graphon variational framework $\Psi^+(p, \varepsilon)$.
- **One-Sided Spectral AKS:** *Breaking the $\varepsilon^2$ barrier for almost-regular induced subgraphs via one-sided spectral control: hereditary $\mathbf{1}^\perp$-interlacing, shifted concave peeling, and non-quasirandom separation* (Charroin, December 2026) — breaks the $\varepsilon^2$ barrier to $\varepsilon/\ln(1/\varepsilon)$ under $\lambda_{\max}(P_n A P_n) \le n^{1-\beta}$ (realizing the sub-constant mass escape hatch of Section 5 while remaining distinct from bounded VC-dimension classes).

For the strictly regular case $c = 1$ (Erdős Problem #82), the bibliography cites the December 12, 2026 Lean 4 kernel-verified qualitative proof (`Erdos82.erdos_82`) by Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer (*Induced regular subgraphs of superlogarithmic order*, `conjectures.io`, strictly qualitative with no explicit quantitative rate), alongside recent 2026 preprints by Dyson–McKay (`arXiv:2604.08215`), Ramos–Hulak–de Queiroz (`arXiv:2604.23882`), Sun–Wang–Zeng (`arXiv:2607.09049`), Levy (`arXiv:2608.08169`), and Dyson (`arXiv:2612.14762`).

---

## Transparency Note

Proof exploration, refinement, and formalization used an AI-assisted workflow with large language models; all deterministic main theorems (Theorems 1–2 and Corollary 2.1) are independently machine-checked in Lean 4 + Mathlib with zero `sorry` and standard axioms only, and all analytic inequalities and numerical tables are verified by the standalone Python scripts above.
