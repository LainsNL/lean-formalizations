# Ghafari–Wanless Conjecture 3 (Even Orders $n \ge 14$)

Constructive, zero-Mathlib Lean `4.36.0` formalization settling **Ghafari–Wanless Conjecture 3** (`arXiv:2607.17547v1`) and strengthening its lower threshold from $n \ge 28$ down to every even integer $n \ge 14$.

## Main Results (`Challenge.lean`)

1. `GW26.conjecture3`: For every even $n \ge 28$, there exists a Latin square of order $n$ admitting at least one transversal, no two disjoint transversals, and no pinned entry.
2. `GW26.even_ge_16`: Unified two-family constructive theorem covering every even $n \ge 16$ with zero sporadic cases.
3. `GW26.even_ge_14`: Strongest gap-free theorem covering every even $n \ge 14$.
4. `GW26.family_4k_ge16_exists`: Branchless $16$-row parity-split affine-cap family covering all $n = 4k \ge 16$.
5. `GW26.family_4k2_ge18_exists`: Branchless $18$-row shifted-interval affine-cap family covering all $n = 4k + 2 \ge 18$.
6. `GW26.order_14_exists`: Explicit $5$-row perturbation of $\mathbb{Z}_{14}$ ($46$ modified cells) for $n = 14$.

Every advertised theorem in `Challenge.lean` depends strictly on `[propext, Quot.sound]` (zero `Classical.choice`, zero `sorry`, zero Mathlib dependencies).

## Accompanying Manuscripts (`paper/`)

- English manuscript: [`paper/even_order_latin_squares.pdf`](paper/even_order_latin_squares.pdf) ([TeX](paper/even_order_latin_squares.tex))
- Chinese manuscript: [`paper/even_order_latin_squares_zh.pdf`](paper/even_order_latin_squares_zh.pdf) ([TeX](paper/even_order_latin_squares_zh.tex))

## Module Layout

- `Challenge.lean`: minimal, zero-Mathlib statement surface.
- `Solution.lean`: re-exports the constructive proofs from `GW26.Main`.
- `GW26/Spec.lean`: pure-Lean definitions (`IsLatin`, `IsTransversal`, `HasNoDisjointTransversals`, `IsPinnedEntry`, `HasNoPinnedEntry`, `GoodLatinSquare`, `Conjecture3`).
- `GW26/Core.lean`: cyclic displacement-sum congruence, three-peak obstruction lemma, and unpinning lemma.
- `GW26/Family4k16.lean`, `GW26/Family4k2_18.lean`, `GW26/Order14.lean`, `GW26/Main.lean`: constructive proof development.
- `GW26/FidelityEquiv.lean`: internal equivalence proofs linking `GW26.Spec` to the orthogonal-array set-of-triples encoding (verified by `lake build`; excluded from `Challenge.lean` to keep advertised axioms strictly constructive).
- `comparator.json` & `formalization.yaml`: Palomar verification and metadata configuration.
- `paper/`: English and Chinese LaTeX manuscripts and compiled PDFs.

## Verification

```bash
python3 ../../scripts/check-lean-sources.py
ruby ../../scripts/validate-formalization.rb formalization.yaml
lake build
bash ../../scripts/verify-comparator.sh projects/gw2026-conjecture3
```

Submissions are filed via [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
