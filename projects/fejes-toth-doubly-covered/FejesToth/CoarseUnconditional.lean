module

public import FejesToth.DiskPath
public import FejesToth.CoarseGlobal

@[expose] public section

/-!
# Unconditional Coarse Connectivity & Real-Valued Intrinsic Distance

This module wires `DiskPath.intrinsicDist_le_of_same_disk` into `CoarseGlobal` to obtain
completely unconditional theorems depending ONLY on the hypotheses of `FejesToth.MainStatement`:
a locally finite covering of `Plane` by closed unit disks.
-/

namespace FejesToth
universe u

open scoped ENNReal

/-- Unconditional coarse intrinsic distance bound with explicit absolute constant `C = 1024`:
for every locally finite covering of `Plane` by closed unit disks and any two doubly covered
points `P, Q`, `intrinsicDist p P Q ≤ ENNReal.ofReal (1024 * (1 + dist P Q))`. -/
theorem coarse_intrinsicDist_le :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ι : Type u) (p : ι → Plane),
        LocallyFinite (fun i => Metric.closedBall (p i) 1) →
        (∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1) →
        ∀ P Q : Plane, twice p P → twice p Q →
          intrinsicDist p P Q ≤ ENNReal.ofReal (C * (1 + dist P Q)) := by
  refine ⟨1024, by norm_num, fun ι p hlf hcov P Q hP hQ => ?_⟩
  have hbound :=
    coarse_intrinsicDist_le_of_disk_step hlf hcov
      (fun i x y hx hy hx2 hy2 => intrinsicDist_le_of_same_disk hlf hcov hx hy hx2 hy2)
      hP hQ
  refine hbound.trans (ENNReal.ofReal_le_ofReal ?_)
  have hd : 0 ≤ dist P Q := dist_nonneg
  linarith

/-- Unconditional finiteness of `intrinsicDist p P Q` for any two doubly covered points. -/
theorem intrinsicDist_ne_top {ι : Type u} {p : ι → Plane}
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {P Q : Plane} (hP : twice p P) (hQ : twice p Q) :
    intrinsicDist p P Q ≠ ⊤ :=
  intrinsicDist_ne_top_of_disk_step hlf hcov
    (fun i x y hx hy hx2 hy2 => intrinsicDist_le_of_same_disk hlf hcov hx hy hx2 hy2)
    hP hQ

/-- Unconditional real-valued coarse upper bound on `uReal`. -/
theorem uReal_le {ι : Type u} {p : ι → Plane}
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {P Q : Plane} (hP : twice p P) (hQ : twice p Q) :
    uReal p P Q ≤ 512 * (dist P Q + 2) :=
  uReal_le_of_disk_step hlf hcov
    (fun i x y hx hy hx2 hy2 => intrinsicDist_le_of_same_disk hlf hcov hx hy hx2 hy2)
    hP hQ

/-- Unconditional triangle inequality for the real-valued intrinsic distance `uReal`. -/
theorem uReal_triangle {ι : Type u} {p : ι → Plane}
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {A B C : Plane} (hA : twice p A) (hB : twice p B) (hC : twice p C) :
    uReal p A C ≤ uReal p A B + uReal p B C :=
  uReal_triangle_of_disk_step hlf hcov
    (fun i x y hx hy hx2 hy2 => intrinsicDist_le_of_same_disk hlf hcov hx hy hx2 hy2)
    hA hB hC

/-- Unconditional `1`-Lipschitz property of `uReal p A` on any convex set contained in `twice p`. -/
theorem uReal_lipschitzOn_convex {ι : Type u} {p : ι → Plane}
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {A : Plane} (hA : twice p A) {S : Set Plane}
    (hconv : Convex ℝ S) (hS : ∀ x ∈ S, twice p x) :
    LipschitzOnWith 1 (uReal p A) S :=
  uReal_lipschitzOnWith_of_convex hlf hcov
    (fun i x y hx hy hx2 hy2 => intrinsicDist_le_of_same_disk hlf hcov hx hy hx2 hy2)
    hA hconv hS

/-- Unconditional short-range path existence with explicit linear-plus-constant bound. -/
theorem exists_coarse_path {ι : Type u} {p : ι → Plane}
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {A B : Plane} (hA : twice p A) (hB : twice p B) :
    ∃ γ : Path A B, (∀ t : unitInterval, twice p (γ t)) ∧
      eVariationOn (fun t : unitInterval => γ t) Set.univ ≤
        ENNReal.ofReal (512 * dist A B + 1025) := by
  obtain ⟨γ, hγ, hvar⟩ :=
    exists_short_path_of_disk_step hlf hcov
      (fun i x y hx hy hx2 hy2 => intrinsicDist_le_of_same_disk hlf hcov hx hy hx2 hy2)
      hA hB (ε := 1) one_pos
  refine ⟨γ, hγ, hvar.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  linarith

end FejesToth
