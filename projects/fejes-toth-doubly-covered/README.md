# Paths in the Doubly Covered Region of a Countable Unit Disk Covering of the Plane

Unconditional Lean `4.36.0` / Mathlib `v4.36.0` formalization resolving **Gábor Fejes Tóth's 2011 doubly covered region problem** (Oberwolfach Reports 8 (2011), no. 3, 2541–2542, Report 44/2011, Problem 11) for **arbitrary countable coverings** of $\mathbb{R}^2$ by closed unit disks (counted with multiplicity, allowing coincident centers, with **no local finiteness hypothesis**). Any two points $A, B$ in the doubly covered region $X$ (which need not be closed) can be joined by a continuous rectifiable curve contained in $X$ of length at most $\sqrt{2}\,|A - B| + K$ for an absolute constant $K$.

## Main Results (`Challenge.lean`)

1. `FejesToth.countable_main` (Theorem 1.1): Unconditional proof of `FejesToth.CountableMainStatement` with sharp asymptotic slope $\sqrt{2}$ and an absolute constant $K \ge 0$.
2. `FejesToth.finite_forbidden_bound` (Theorem 1.3): Uniform sharp $\sqrt{2}$ intrinsic-distance bound $d_{Y_F}(P, Q) \le \sqrt{2}\,|P - Q| + C$ for every countable covering, every finite forbidden index set $F$, and all $P, Q \in Y_F = \mathbb{R}^2 \setminus \bigcup_{i \in F} S_i$.
3. `FejesToth.intrinsic_dist_limit` (Theorem 1.4): Exact equality $d_X(A, B) = \sup_{n} d_{Y_n}(A, B)$ in $[0, \infty]$ without assuming $d_X(A, B) < \infty$ in advance.

All three advertised theorems depend only on `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, zero `admit`, zero custom axioms, zero `opaque`, and zero `native_decide`. The locally finite theorem `FejesToth.main` and auxiliary lattice/counterexample results in `FejesToth.Remarks` also compile as part of `FejesToth`.

## Accompanying Manuscripts (`paper/`)

- English manuscript (35 pages): [`paper/doubly_covered_paths.pdf`](paper/doubly_covered_paths.pdf) ([TeX](paper/doubly_covered_paths.tex))
- Chinese manuscript (39 pages): [`paper/doubly_covered_paths_zh.pdf`](paper/doubly_covered_paths_zh.pdf) ([TeX](paper/doubly_covered_paths_zh.tex))
- Bibliography: [`paper/refs.bib`](paper/refs.bib)

The manuscript's Section 11 examples (Propositions 1.2, 1.5, and 1.6 in the countable setting) and uncountable closure corollary (Corollary 11.1) are paper-only and outside `Challenge.lean`.

## Module Layout

- `Challenge.lean`: standalone single-file statement surface with `sorry` placeholders for the three countable theorems.
- `Solution.lean`: re-exports the complete proofs from `FejesToth`.
- `FejesToth.lean`: umbrella module importing all 45 proof modules.
- **Countable covering modules (12):** `CountableReference`, `CountablePath`, `CountableVoronoi`, `CountableCaps`, `CountableCones`, `CountableSeparation`, `CountableAuxSites`, `CountableIntrinsicLimit`, `CountableLocalBounds`, `CountableFlowTransfer`, `CountableFiniteBound`, `CountableMain`.
- **Locally finite Voronoi/flow framework (33):** `Reference`, `Remarks`, `Basic`, `AlgebraicCore`, `Coarse`, `CoarseGlobal`, `CoarseUnconditional`, `DiskPath`, `VoronoiDelaunay`, `VoronoiFinite`, `VoronoiEdges`, `EdgeTypes`, `EdgeMassBound`, `VertexConservation`, `DualCellArea`, `DualCovering`, `LinewiseIBP`, `LocalLemmaCore`, `RealEnergy`, `ScanlineCrossings`, `LocalRectangle`, `WeightedAreaBound`, `TriangleDivergence`, `DualFanDivergence`, `CubicEdgeIntegral`, `SignedFlowGraph`, `RealSignedFlow`, `RealCrossSection`, `SmoothProfile`, `SmoothProfileDeg6`, `GlobalAssembly`, `MainChain`, `FinalClosure`.
- `comparator.json` & `formalization.yaml`: Palomar verification and metadata configuration.

## Verification

```bash
python3 ../../scripts/check-lean-sources.py
ruby ../../scripts/validate-formalization.rb formalization.yaml
lake exe cache get
lake build
bash ../../scripts/verify-comparator.sh projects/fejes-toth-doubly-covered
```

Submissions are filed via [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
