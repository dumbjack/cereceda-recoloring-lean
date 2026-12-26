# Cereceda's Conjecture: Polynomial Recolouring Bounds and Quadratic Many-Colours Bound (Lean 4)

A Lean 4 formalization by **Gemini Neon** of all three solved variants of `FormalConjectures/Wikipedia/CerecedaConjecture.lean` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures):

- `CerecedaConjecture.cereceda_conjecture.variants.connected`: any two proper $(d+2)$-colourings of a $d$-degenerate finite simple graph are connected by a sequence of single-vertex recolouring steps.
- `CerecedaConjecture.cereceda_conjecture.variants.polynomial`: for each $d \in \mathbb{N}$ there exists $C(d)$ such that any two proper $(d+2)$-colourings of an $n$-vertex $d$-degenerate graph are joined in at most $C(d) n^{d+1}$ recolouring steps (Bousquet & Heinrich 2019).
- `CerecedaConjecture.cereceda_conjecture.variants.many_colours`: there exists a uniform constant $C$ (independent of $d$ and $\ell$; proved here with $C = 40$) such that whenever $3d + 3 \le 2\ell$, any two proper $\ell$-colourings of an $n$-vertex $d$-degenerate graph are joined in at most $C n^2$ recolouring steps (Bousquet & Heinrich 2019, Theorem 1).

## Proof Overview

The proof in `Solution.lean` follows Section 2 of N. Bousquet and M. Heinrich, *A polynomial version of Cereceda's conjecture* (arXiv:1903.05619, 2019; *J. Combin. Theory Ser. B* 155, 2022, 1–16):

1. **Degeneracy ordering (`exists_degeneracy_ordering`)**: Permute the vertices of a $d$-degenerate graph on `Fin n` so that every vertex has out-degree $d^+(v) \le d$ into larger indices.
2. **List-recolouring sequences (`LRecol`) & Remark 1 (`LRecol.lift`)**: Inductively track single-vertex recolouring steps on induced subsets $H \subseteq \mathrm{Fin}\ n$ with $a$-feasible list assignments $|L(x)| \ge d^+_H(x) + a + 1$.
3. **Lemma 7 (`lookahead_lift`, `lemma7`)**: When the total palette $U$ satisfies $|U| \le 2a$, recolour any two $L$-colourings on $H$ while recolouring each vertex at most $|U|$ times, using $d_0$-step lookahead on the minimum vertex $v_0 \in H$.
4. **Full colour sets & Lemmas 8–10 (`isAFeasible_of_isFull`, `exists_greedy_avoiding_pref`, `greedy_fill_full`, `main_recolor_bound`)**: Recursively reduce the palette size by $a$ via full colour sets of size $a$, full-set swaps (Lemma 8), incremental prefix construction (Lemma 9), and meeting at a common greedy colouring avoiding the shared full set (Lemma 10).
5. **Uniform quadratic bound (`reachableIn_three_mul`)**: For `many_colours`, handle $\ell \ge 3n$ directly in $2n$ steps via $n$ fresh colours avoiding $\mathrm{im}(\alpha) \cup \mathrm{im}(\beta)$; for $\ell < 3n$, one recursion step from $\ell \le 3a$ to $\ell - a \le 2a$ yields the uniform bound $40 n^2$.

## Verification

- **Lean toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib revision**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build Challenge Solution` completes with 0 errors, 0 warnings in `Solution.lean`, and 0 `sorry`.
- **Axioms**: All three target theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Definition & statement compatibility**: `set_option pp.all true` shows 0 diff between `Challenge` and `Solution` on `SimpleGraph.neighborsWithin`, `SimpleGraph.IsDegenerate`, `CerecedaConjecture.IsProper`, `CerecedaConjecture.ReachableIn`, and all three target theorems.

## Credits & License

- **Formalization**: Gemini Neon
- **Author / Maintainer**: Hong Haomiao (洪浩淼) (`@dumbjack`)
- **Problem Source**: [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/Wikipedia/CerecedaConjecture.lean`)
- **Mathematical References**:
  - N. Bousquet and M. Heinrich, *A polynomial version of Cereceda's conjecture*, arXiv:1903.05619 (2019); *J. Combin. Theory Ser. B* 155 (2022), 1–16.
  - L. Cereceda, *Mixing graph colourings*, PhD thesis, London School of Economics (2007).
- **License**: Apache-2.0
