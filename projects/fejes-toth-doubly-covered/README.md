# Paths in the Doubly Covered Region of a Unit Disk Covering of the Plane

Unconditional Lean `4.36.0` / Mathlib `v4.36.0` formalization resolving **Gábor Fejes Tóth's 2011 doubly covered region problem** (Oberwolfach Reports 8 (2011), no. 3, 2541–2542, Report 44/2011, Problem 11): in every locally finite covering of $\mathbb{R}^2$ by closed unit disks (counted with multiplicity), any two points $A, B$ in the doubly covered region $X$ can be joined by a continuous rectifiable path in $X$ of length at most $\sqrt{2}\,|A - B| + K$ for an absolute constant $K$.

## Main Results (`Challenge.lean`)

1. `FejesToth.main` (Theorem 1.1): Unconditional proof of `FejesToth.MainStatement.{u}` with optimal asymptotic slope $\sqrt{2}$ and an absolute constant $K \ge 0$.
2. `FejesToth.Remarks.sqLattice_covers`, `sqLattice_locallyFinite`, `sqLattice_achieves_sqrt2`, `sqLattice_path_lower_bound` (Proposition 1.2): Local finiteness, covering property, exact attainability, and matching lower bound showing that the slope $\sqrt{2}$ is sharp on the square lattice $\sqrt{2}\,\mathbb{Z}^2$.
3. `FejesToth.Remarks.non_locally_finite_counterexample`, `nonLF_uncountable`, `nonLF_not_locallyFinite` (Proposition 1.3): An uncountable non-locally-finite covering of $\mathbb{R}^2$ by closed unit disks whose doubly covered region $\{x : x_0 \ne 0\}$ is disconnected.

All eight advertised theorems depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, zero `admit`, zero custom axioms, zero `opaque`, and zero `native_decide`.

## Accompanying Manuscripts (`paper/`)

- English manuscript: [`paper/doubly_covered_paths.pdf`](paper/doubly_covered_paths.pdf) ([TeX](paper/doubly_covered_paths.tex))
- Chinese manuscript: [`paper/doubly_covered_paths_zh.pdf`](paper/doubly_covered_paths_zh.pdf) ([TeX](paper/doubly_covered_paths_zh.tex))
- Shared bibliography: [`paper/refs.bib`](paper/refs.bib)

## Module Layout

- `Challenge.lean`: self-contained statement surface with `sorry` placeholders for all eight headline theorems.
- `Solution.lean`: re-exports the complete proofs from `FejesToth`.
- `FejesToth.lean`: umbrella module importing all 33 proof modules.
- `FejesToth/Reference.lean`: core definitions (`Plane`, `twice`, `MainStatement`).
- `FejesToth/Remarks.lean`: square-lattice sharpness (Proposition 1.2) and uncountable non-locally-finite counterexample (Proposition 1.3).
- `FejesToth/{Basic,AlgebraicCore,Coarse,CoarseGlobal,CoarseUnconditional,DiskPath}.lean`: short-range coarse connectivity and intrinsic distance bounds.
- `FejesToth/{VoronoiDelaunay,VoronoiFinite,VoronoiEdges,EdgeTypes,EdgeMassBound,VertexConservation,DualCellArea,DualCovering}.lean`: Voronoi/Delaunay dual potentials, edge geometry, and local mass bounds.
- `FejesToth/{LinewiseIBP,LocalLemmaCore,RealEnergy,ScanlineCrossings,LocalRectangle,WeightedAreaBound}.lean`: linewise absolute continuity, finite-geometry rectangle flux argument, and weighted dual polygon area bounds.
- `FejesToth/{TriangleDivergence,DualFanDivergence,CubicEdgeIntegral,SignedFlowGraph,RealSignedFlow,RealCrossSection,SmoothProfile,SmoothProfileDeg6,GlobalAssembly,MainChain,FinalClosure}.lean`: cubic field divergence identity, degree-6 (`C⁵`) smooth cutoff profile, variable-width signed flow (`α = 2/5`), global assembly, and unconditional closure of `FejesToth.main`.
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
