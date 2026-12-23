module

public import FejesToth.ScanlineCrossings
public import FejesToth.MainChain
public import FejesToth.RealSignedFlow
public import FejesToth.CoarseUnconditional

@[expose] public section

/-!
# FejesToth.RealCrossSection

Unconditional full-edge cross-section flow bound.

Directly from a locally finite closed unit-disk covering of `Plane`
(`hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1)` and
`hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1`), with NO extra graph or
flow assumptions:

1. `StripProfile d`: lightweight profile interface `(w, G)` with `F z := G (z 1 / w (z 0))`.
2. General-position vertical scanlines `x_L ∈ (0, 1)` and `x_R ∈ (d - 1, d)` with exact
   unit signed flux `∑ b_e = 1` and nonnegative individual edge fluxes `b_e ≥ 0`.
3. Full-edge finite strip graph `stripNonzeroEdges` inside `Ω = (x_L, x_R) × ℝ`, with:
   - exact completeness for all nonzero-flux edges meeting `Ω`,
   - dual-edge containment `e.dualSeg ⊆ {z | -2 ≤ z 0 ∧ z 0 ≤ d + 2}`,
   - interior vertex conservation from `MainChain.real_incidentEdges_conservation_scalar`,
   - left/right boundary unit net outflow/inflow and `uReal` endpoint bounds `M = 3584`,
   - unconditional `real_eq17_strip_flow_bound` with RHS `2 * M = 7168`.
-/

namespace FejesToth.RealCrossSection

open FejesToth
open FejesToth.MainChain
open FejesToth.RealSignedFlow
open FejesToth.SignedFlowGraph

universe u

/-! ## 1. General Strip Profile Interface -/

/-- Lightweight horizontal strip profile `F(x, y) = G(y / w(x))` on `[0, d]`,
instantiated by `SmoothProfileC6`. -/
structure StripProfile (d : ℝ) where
  w : ℝ → ℝ
  hw_ge_one : ∀ x, 1 ≤ w x
  hw_bound : ∃ W : ℝ, ∀ x, w x ≤ W
  hw_ends : ∀ x, x ≤ 4 ∨ d - 4 ≤ x → w x = 1
  G : ℝ → ℝ
  hG_mono : Monotone G
  hG_lo : ∀ t, t ≤ -1 → G t = 0
  hG_hi : ∀ t, 1 ≤ t → G t = 1

namespace StripProfile

variable {d : ℝ} (prof : StripProfile d)

/-- The 2D site potential `F(x, y) = G(y / w(x))`. -/
noncomputable def F (z : Plane) : ℝ := prof.G (z 1 / prof.w (z 0))

lemma w_pos (x : ℝ) : 0 < prof.w x :=
  lt_of_lt_of_le one_pos (prof.hw_ge_one x)

/-- Chosen upper bound `W` on `prof.w`, satisfying `1 ≤ W`. -/
noncomputable def W : ℝ := max 1 prof.hw_bound.choose

lemma one_le_W : 1 ≤ prof.W := le_max_left _ _

lemma w_le_W (x : ℝ) : prof.w x ≤ prof.W :=
  le_trans (prof.hw_bound.choose_spec x) (le_max_right _ _)

lemma F_eq_zero_of_le_neg_W {z : Plane} (hy : z 1 ≤ -prof.W) : prof.F z = 0 := by
  apply prof.hG_lo
  have hwp : 0 < prof.w (z 0) := prof.w_pos (z 0)
  rw [div_le_iff₀ hwp]
  linarith [prof.w_le_W (z 0)]

lemma F_eq_one_of_W_le {z : Plane} (hy : prof.W ≤ z 1) : prof.F z = 1 := by
  apply prof.hG_hi
  have hwp : 0 < prof.w (z 0) := prof.w_pos (z 0)
  rw [le_div_iff₀ hwp]
  linarith [prof.w_le_W (z 0)]

lemma F_eq_G_of_left {z : Plane} (hx : z 0 ≤ 4) : prof.F z = prof.G (z 1) := by
  simp [F, prof.hw_ends (z 0) (Or.inl hx)]

lemma F_eq_G_of_right {z : Plane} (hx : d - 4 ≤ z 0) : prof.F z = prof.G (z 1) := by
  simp [F, prof.hw_ends (z 0) (Or.inr hx)]

lemma F_eq_zero_of_left_low {z : Plane} (hx : z 0 ≤ 4) (hy : z 1 ≤ -1) : prof.F z = 0 := by
  rw [prof.F_eq_G_of_left hx]
  exact prof.hG_lo _ hy

lemma F_eq_one_of_left_high {z : Plane} (hx : z 0 ≤ 4) (hy : 1 ≤ z 1) : prof.F z = 1 := by
  rw [prof.F_eq_G_of_left hx]
  exact prof.hG_hi _ hy

lemma F_eq_zero_of_right_low {z : Plane} (hx : d - 4 ≤ z 0) (hy : z 1 ≤ -1) : prof.F z = 0 := by
  rw [prof.F_eq_G_of_right hx]
  exact prof.hG_lo _ hy

lemma F_eq_one_of_right_high {z : Plane} (hx : d - 4 ≤ z 0) (hy : 1 ≤ z 1) : prof.F z = 1 := by
  rw [prof.F_eq_G_of_right hx]
  exact prof.hG_hi _ hy

end StripProfile

/-! ## 2. Vertical Frame & Basic Geometric Helpers -/

/-- Vertical basis vector `e₁ = (0, 1)`. -/
noncomputable def eY : Plane := WithLp.toLp 2 ![0, 1]

/-- Horizontal basis vector `e₂ = (1, 0)`. -/
noncomputable def eX : Plane := WithLp.toLp 2 ![1, 0]

lemma isOrthoFrame_eY_eX : IsOrthoFrame eY eX where
  norm_e₁ := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, eY]
  norm_e₂ := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, eX]
  orth := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [Fin.sum_univ_two, dotProduct, eY, eX]

@[simp] lemma framePt_zero_eY_eX_apply_zero (y x : ℝ) :
    framePt 0 eY eX y x 0 = x := by
  simp [framePt, eY, eX]

@[simp] lemma framePt_zero_eY_eX_apply_one (y x : ℝ) :
    framePt 0 eY eX y x 1 = y := by
  simp [framePt, eY, eX]

@[simp] lemma inner_eY_eq_apply_one (v : Plane) : inner ℝ v eY = v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [Fin.sum_univ_two, dotProduct, eY]

@[simp] lemma inner_eX_eq_apply_zero (v : Plane) : inner ℝ v eX = v 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [Fin.sum_univ_two, dotProduct, eX]

lemma coord_abs_sub_le_dist (a b : Plane) (i : Fin 2) : |a i - b i| ≤ dist a b := by
  rw [dist_eq_norm, ← PiLp.sub_apply]
  exact PiLp.norm_apply_le (a - b) i

lemma norm_le_abs_add_abs (v : Plane) : ‖v‖ ≤ |v 0| + |v 1| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hsq : |v 0| ^ 2 + |v 1| ^ 2 ≤ (|v 0| + |v 1|) ^ 2 := by
    nlinarith [abs_nonneg (v 0), abs_nonneg (v 1)]
  calc Real.sqrt (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2)
      = Real.sqrt (|v 0| ^ 2 + |v 1| ^ 2) := by simp [Real.norm_eq_abs]
    _ ≤ Real.sqrt ((|v 0| + |v 1|) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = |v 0| + |v 1| := Real.sqrt_sq (add_nonneg (abs_nonneg _) (abs_nonneg _))

/-- If `e` is a Voronoi edge of a covering with `prof.F e.qSite - prof.F e.pSite ≠ 0`,
then every point `y ∈ e.voronoiSeg` satisfies `|y 1| ≤ prof.W + 1`. -/
lemma voronoi_abs_y_le_of_flux_ne {ι : Type u} {p : ι → Plane}
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {d : ℝ} (prof : StripProfile d)
    (e : VoronoiEdge (sites p))
    (hflux : prof.F e.qSite - prof.F e.pSite ≠ 0)
    {y : Plane} (hy : y ∈ e.voronoiSeg) :
    |y 1| ≤ prof.W + 1 := by
  obtain ⟨hp, hq⟩ := e.dist_le_one_of_mem_voronoiSeg p hcov rfl hy
  have hp_dy : |y 1 - e.pSite 1| ≤ 1 := le_trans (coord_abs_sub_le_dist y e.pSite 1) hp
  have hq_dy : |y 1 - e.qSite 1| ≤ 1 := le_trans (coord_abs_sub_le_dist y e.qSite 1) hq
  by_contra hgt
  push Not at hgt
  rcases le_or_gt (y 1) 0 with hneg | hpos
  · rw [abs_of_nonpos hneg] at hgt
    have hp_le : e.pSite 1 ≤ -prof.W := by linarith [(abs_le.mp hp_dy).1]
    have hq_le : e.qSite 1 ≤ -prof.W := by linarith [(abs_le.mp hq_dy).1]
    exact hflux (by simp [prof.F_eq_zero_of_le_neg_W hp_le, prof.F_eq_zero_of_le_neg_W hq_le])
  · rw [abs_of_pos hpos] at hgt
    have hp_ge : prof.W ≤ e.pSite 1 := by linarith [(abs_le.mp hp_dy).2]
    have hq_ge : prof.W ≤ e.qSite 1 := by linarith [(abs_le.mp hq_dy).2]
    exact hflux (by simp [prof.F_eq_one_of_W_le hp_ge, prof.F_eq_one_of_W_le hq_ge])

/-- For any real edge `e` whose Voronoi segment meets the vertical line `X = x` at `y = (x, s)`,
if `x` is in the left constant-width zone (`x ≤ 3`) and `prof.F e.qSite - prof.F e.pSite ≠ 0`,
then `|s| ≤ 2`. -/
lemma crossing_abs_s_le_two_of_left {ι : Type u} {p : ι → Plane}
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {d : ℝ} (prof : StripProfile d)
    (e : VoronoiEdge (sites p)) {x s : ℝ} (hx : x ≤ 3)
    (hy : framePt 0 eY eX s x ∈ e.voronoiSeg)
    (hflux : prof.F e.qSite - prof.F e.pSite ≠ 0) :
    |s| ≤ 2 := by
  set y := framePt 0 eY eX s x
  obtain ⟨hp, hq⟩ := e.dist_le_one_of_mem_voronoiSeg p hcov rfl hy
  have hpx : e.pSite 0 ≤ 4 := by
    have := (abs_le.mp (le_trans (coord_abs_sub_le_dist y e.pSite 0) hp)).1
    simp only [y, framePt_zero_eY_eX_apply_zero] at this; linarith
  have hqx : e.qSite 0 ≤ 4 := by
    have := (abs_le.mp (le_trans (coord_abs_sub_le_dist y e.qSite 0) hq)).1
    simp only [y, framePt_zero_eY_eX_apply_zero] at this; linarith
  have hp_dy : |s - e.pSite 1| ≤ 1 := by
    have := le_trans (coord_abs_sub_le_dist y e.pSite 1) hp
    simpa [y] using this
  have hq_dy : |s - e.qSite 1| ≤ 1 := by
    have := le_trans (coord_abs_sub_le_dist y e.qSite 1) hq
    simpa [y] using this
  by_contra hgt
  push Not at hgt
  rcases le_or_gt s 0 with hneg | hpos
  · rw [abs_of_nonpos hneg] at hgt
    have hp_lo : e.pSite 1 ≤ -1 := by linarith [(abs_le.mp hp_dy).1]
    have hq_lo : e.qSite 1 ≤ -1 := by linarith [(abs_le.mp hq_dy).1]
    exact hflux (by
      simp [prof.F_eq_zero_of_left_low hpx hp_lo, prof.F_eq_zero_of_left_low hqx hq_lo])
  · rw [abs_of_pos hpos] at hgt
    have hp_hi : 1 ≤ e.pSite 1 := by linarith [(abs_le.mp hp_dy).2]
    have hq_hi : 1 ≤ e.qSite 1 := by linarith [(abs_le.mp hq_dy).2]
    exact hflux (by
      simp [prof.F_eq_one_of_left_high hpx hp_hi, prof.F_eq_one_of_left_high hqx hq_hi])

/-- Right-side analogue: if `d - 3 ≤ x` and `prof.F e.qSite - prof.F e.pSite ≠ 0`,
then `|s| ≤ 2`. -/
lemma crossing_abs_s_le_two_of_right {ι : Type u} {p : ι → Plane}
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {d : ℝ} (prof : StripProfile d)
    (e : VoronoiEdge (sites p)) {x s : ℝ} (hx : d - 3 ≤ x)
    (hy : framePt 0 eY eX s x ∈ e.voronoiSeg)
    (hflux : prof.F e.qSite - prof.F e.pSite ≠ 0) :
    |s| ≤ 2 := by
  set y := framePt 0 eY eX s x
  obtain ⟨hp, hq⟩ := e.dist_le_one_of_mem_voronoiSeg p hcov rfl hy
  have hpx : d - 4 ≤ e.pSite 0 := by
    have := (abs_le.mp (le_trans (coord_abs_sub_le_dist y e.pSite 0) hp)).2
    simp only [y, framePt_zero_eY_eX_apply_zero] at this; linarith
  have hqx : d - 4 ≤ e.qSite 0 := by
    have := (abs_le.mp (le_trans (coord_abs_sub_le_dist y e.qSite 0) hq)).2
    simp only [y, framePt_zero_eY_eX_apply_zero] at this; linarith
  have hp_dy : |s - e.pSite 1| ≤ 1 := by
    have := le_trans (coord_abs_sub_le_dist y e.pSite 1) hp
    simpa [y] using this
  have hq_dy : |s - e.qSite 1| ≤ 1 := by
    have := le_trans (coord_abs_sub_le_dist y e.qSite 1) hq
    simpa [y] using this
  by_contra hgt
  push Not at hgt
  rcases le_or_gt s 0 with hneg | hpos
  · rw [abs_of_nonpos hneg] at hgt
    have hp_lo : e.pSite 1 ≤ -1 := by linarith [(abs_le.mp hp_dy).1]
    have hq_lo : e.qSite 1 ≤ -1 := by linarith [(abs_le.mp hq_dy).1]
    exact hflux (by
      simp [prof.F_eq_zero_of_right_low hpx hp_lo, prof.F_eq_zero_of_right_low hqx hq_lo])
  · rw [abs_of_pos hpos] at hgt
    have hp_hi : 1 ≤ e.pSite 1 := by linarith [(abs_le.mp hp_dy).2]
    have hq_hi : 1 ≤ e.qSite 1 := by linarith [(abs_le.mp hq_dy).2]
    exact hflux (by
      simp [prof.F_eq_one_of_right_high hpx hp_hi, prof.F_eq_one_of_right_high hqx hq_hi])

/-- On any edge transverse to the vertical line `X = x` (so `e.tau 0 ≠ 0`), we have
`e.tau 0 > 0`, `e.cMinus 0 < e.cPlus 0`, and `e.pSite 1 < e.qSite 1`. -/
lemma transverse_vertical_order {S : Set Plane} (e : VoronoiEdge S) (hne : inner ℝ e.tau eX ≠ 0) :
    0 < e.tau 0 ∧ e.cMinus 0 < e.cPlus 0 ∧ e.pSite 1 < e.qSite 1 := by
  have hx_ne : e.tau 0 ≠ 0 := by simpa using hne
  have hx_pos : 0 < e.tau 0 := lt_of_le_of_ne e.tau_x_nonneg hx_ne.symm
  have hc_lt : e.cMinus 0 < e.cPlus 0 := by
    have h := congrArg (fun v : Plane => v 0) e.cPlus_sub_cMinus
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h
    have : 0 < e.ell * e.tau 0 := mul_pos e.ell_pos hx_pos
    linarith
  have hq_gt : e.pSite 1 < e.qSite 1 := by
    have h := congrArg (fun v : Plane => v 1) e.q_sub_p
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, VoronoiEdge.normal, rot90_apply_one] at h
    have : 0 < e.a * e.tau 0 := mul_pos e.a_pos hx_pos
    linarith
  exact ⟨hx_pos, hc_lt, hq_gt⟩

/-- On any edge crossing a general-position vertical line `X = x` in the constant-width zone,
the signed flux `prof.F e.qSite - prof.F e.pSite` is nonnegative and equals
`prof.G (e.qSite 1) - prof.G (e.pSite 1)`. -/
lemma flux_eq_G_sub_nonneg_of_zone {S : Set Plane} {d : ℝ} (prof : StripProfile d)
    (e : VoronoiEdge S)
    (hp_zone : e.pSite 0 ≤ 4 ∨ d - 4 ≤ e.pSite 0)
    (hq_zone : e.qSite 0 ≤ 4 ∨ d - 4 ≤ e.qSite 0)
    (hne : inner ℝ e.tau eX ≠ 0) :
    prof.F e.qSite - prof.F e.pSite = prof.G (e.qSite 1) - prof.G (e.pSite 1) ∧
    0 ≤ prof.F e.qSite - prof.F e.pSite := by
  have heq : prof.F e.qSite - prof.F e.pSite = prof.G (e.qSite 1) - prof.G (e.pSite 1) := by
    simp [StripProfile.F, prof.hw_ends (e.qSite 0) hq_zone, prof.hw_ends (e.pSite 0) hp_zone]
  have hord := (transverse_vertical_order e hne).2.2
  exact ⟨heq, heq ▸ sub_nonneg.mpr (prof.hG_mono hord.le)⟩

/-- Helper: given a finite set of edges `E` and a general-position vertical line `X = x`,
any non-degenerate interval `(a, b)` contains a height `s` where `framePt 0 eY eX s x` does
not lie in `e.voronoiOpenSeg` for any `e ∈ E`. -/
lemma exists_s_avoiding_edges {ι : Type u} {p : ι → Plane}
    {hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1)}
    {hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1}
    {z : Plane} {R : ℝ} {hR : 0 ≤ R} {x : ℝ}
    (hgp : IsGeneralPosLine p hlf hcov 0 eX z R hR x)
    {a b : ℝ} (hab : a < b) :
    ∃ s ∈ Set.Ioo a b,
      ∀ e ∈ edgesTouchingBall p hlf hcov z R hR,
        framePt 0 eY eX s x ∉ e.voronoiOpenSeg := by
  classical
  let E := edgesTouchingBall p hlf hcov z R hR
  let bad : Set ℝ := ⋃ e ∈ E, {s : ℝ | framePt 0 eY eX s x ∈ e.voronoiSeg}
  have hfin : bad.Finite := by
    refine E.finite_toSet.biUnion ?_
    intro e he
    have hsub : Set.Subsingleton {s : ℝ | framePt 0 eY eX s x ∈ e.voronoiSeg} := by
      intro s₁ hs₁ s₂ hs₂
      have ht := (generalPosLine_edge_transverse isOrthoFrame_eY_eX hgp he hs₁).1
      exact generalPosLine_edge_unique_s isOrthoFrame_eY_eX ht hs₁ hs₂
    exact hsub.finite
  obtain ⟨s, hs_ab, hs_nmem⟩ := ((Set.Ioo_infinite hab).sdiff hfin).nonempty
  refine ⟨s, hs_ab, ?_⟩
  intro e he hopen
  exact hs_nmem (Set.mem_biUnion he (openSegment_subset_segment ℝ _ _ hopen))

open scoped Classical in
/-- Exact total signed flux `= 1` across a general-position vertical line `X = x`
in either constant-width end zone (`x ≤ 3` or `d - 3 ≤ x`). -/
theorem section_sum_flux_eq_one {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {d : ℝ} (prof : StripProfile d)
    {R_win : ℝ} (hR : 0 ≤ R_win)
    {x : ℝ}
    (hzone : x ≤ 3 ∨ d - 3 ≤ x)
    (hgp : IsGeneralPosLine p hlf hcov 0 eX 0 R_win hR x)
    (hseg_in : ∀ s ∈ Set.Icc (-4 : ℝ) 4, framePt 0 eY eX s x ∈ Metric.closedBall 0 R_win) :
    let E_cross := (edgesTouchingBall p hlf hcov 0 R_win hR).filter fun e =>
      (∃ s : ℝ, framePt 0 eY eX s x ∈ e.voronoiSeg) ∧ (prof.F e.qSite - prof.F e.pSite ≠ 0)
    (∀ e ∈ E_cross, 0 ≤ prof.F e.qSite - prof.F e.pSite) ∧
    (∑ e ∈ E_cross, (prof.F e.qSite - prof.F e.pSite) = 1) := by
  classical
  obtain ⟨s₁, hs₁_Ioo, hs₁_av⟩ :=
    exists_s_avoiding_edges hgp (show (-4 : ℝ) < -3 by norm_num)
  obtain ⟨s₂, hs₂_Ioo, hs₂_av⟩ :=
    exists_s_avoiding_edges hgp (show (3 : ℝ) < 4 by norm_num)
  have hs₁₂ : s₁ < s₂ := by linarith [hs₁_Ioo.2, hs₂_Ioo.1]
  have hseg₁₂ : ∀ s ∈ Set.Icc s₁ s₂, framePt 0 eY eX s x ∈ Metric.closedBall 0 R_win := fun s hs =>
    hseg_in s ⟨by linarith [hs.1, hs₁_Ioo.1], by linarith [hs.2, hs₂_Ioo.2]⟩
  obtain ⟨pa, hpa⟩ := nearestSites_nonempty p hlf hcov (framePt 0 eY eX s₁ x)
  obtain ⟨pb, hpb⟩ := nearestSites_nonempty p hlf hcov (framePt 0 eY eX s₂ x)
  have hpa_spec := (mem_nearestSites p hlf hcov _).mp hpa
  have hpb_spec := (mem_nearestSites p hlf hcov _).mp hpb
  have hpa_dist : dist (framePt 0 eY eX s₁ x) pa ≤ 1 :=
    voronoiCell_subset_closedBall p pa hcov hpa_spec.2
  have hpb_dist : dist (framePt 0 eY eX s₂ x) pb ≤ 1 :=
    voronoiCell_subset_closedBall p pb hcov hpb_spec.2
  have hGa : prof.G (inner ℝ pa eY) = 0 := by
    rw [inner_eY_eq_apply_one]
    apply prof.hG_lo
    have hdy := (abs_le.mp (le_trans (coord_abs_sub_le_dist _ pa 1) hpa_dist)).1
    simp only [framePt_zero_eY_eX_apply_one] at hdy
    linarith [hs₁_Ioo.2]
  have hGb : prof.G (inner ℝ pb eY) = 1 := by
    rw [inner_eY_eq_apply_one]
    apply prof.hG_hi
    have hdy := (abs_le.mp (le_trans (coord_abs_sub_le_dist _ pb 1) hpb_dist)).2
    simp only [framePt_zero_eY_eX_apply_one] at hdy
    linarith [hs₂_Ioo.1]
  let C := crossingEdges p hlf hcov 0 R_win hR 0 eY eX s₁ s₂ x
  have hsum_C : ∑ e ∈ C, |prof.G (inner ℝ e.qSite eY) - prof.G (inner ℝ e.pSite eY)| = 1 := by
    have h := sum_crossing_eq_sub_of_monotone p hlf hcov hR isOrthoFrame_eY_eX hs₁₂ hseg₁₂ hgp
      hpa hpb
      (fun e he => hs₁_av e ((mem_crossingEdges p hlf hcov 0 R_win hR 0 eY eX s₁ s₂ x).mp he).1)
      (fun e he => hs₂_av e ((mem_crossingEdges p hlf hcov 0 R_win hR 0 eY eX s₁ s₂ x).mp he).1)
      prof.G prof.hG_mono
    rw [hGb, hGa] at h
    linarith
  let E_cross := (edgesTouchingBall p hlf hcov 0 R_win hR).filter fun e =>
    (∃ s : ℝ, framePt 0 eY eX s x ∈ e.voronoiSeg) ∧ (prof.F e.qSite - prof.F e.pSite ≠ 0)
  have he_zone : ∀ e ∈ edgesTouchingBall p hlf hcov 0 R_win hR,
      ∀ s : ℝ, framePt 0 eY eX s x ∈ e.voronoiSeg →
      (e.pSite 0 ≤ 4 ∨ d - 4 ≤ e.pSite 0) ∧ (e.qSite 0 ≤ 4 ∨ d - 4 ≤ e.qSite 0) := by
    intro e _ s hs
    obtain ⟨hp1, hq1⟩ := e.dist_le_one_of_mem_voronoiSeg p hcov rfl hs
    have hpx := abs_le.mp (le_trans (coord_abs_sub_le_dist _ e.pSite 0) hp1)
    have hqx := abs_le.mp (le_trans (coord_abs_sub_le_dist _ e.qSite 0) hq1)
    simp only [framePt_zero_eY_eX_apply_zero] at hpx hqx
    rcases hzone with hxL | hxR
    · exact ⟨Or.inl (by linarith [hpx.1]), Or.inl (by linarith [hqx.1])⟩
    · exact ⟨Or.inr (by linarith [hpx.2]), Or.inr (by linarith [hqx.2])⟩
  have hnonneg : ∀ e ∈ E_cross, 0 ≤ prof.F e.qSite - prof.F e.pSite := by
    intro e he
    have ⟨he_mem, ⟨s, hs⟩, _⟩ := Finset.mem_filter.mp he
    have ⟨hpz, hqz⟩ := he_zone e he_mem s hs
    have htr := (generalPosLine_edge_transverse isOrthoFrame_eY_eX hgp he_mem hs).1
    exact (flux_eq_G_sub_nonneg_of_zone prof e hpz hqz htr).2
  have hE_eq_filter : E_cross = C.filter (fun e => prof.F e.qSite - prof.F e.pSite ≠ 0) := by
    ext e
    simp only [E_cross, C, Finset.mem_filter, mem_crossingEdges]
    constructor
    · rintro ⟨he_mem, ⟨s, hs⟩, hflux⟩
      have hopen := (generalPosLine_edge_transverse isOrthoFrame_eY_eX hgp he_mem hs).2.1
      have hs2 : |s| ≤ 2 := by
        rcases hzone with hxL | hxR
        · exact crossing_abs_s_le_two_of_left hcov prof e hxL hs hflux
        · exact crossing_abs_s_le_two_of_right hcov prof e hxR hs hflux
      have hs_Icc : s ∈ Set.Icc s₁ s₂ :=
        ⟨by linarith [(abs_le.mp hs2).1, hs₁_Ioo.2], by linarith [(abs_le.mp hs2).2, hs₂_Ioo.1]⟩
      exact ⟨⟨he_mem, s, hs_Icc, hopen⟩, hflux⟩
    · rintro ⟨⟨he_mem, s, _, hopen⟩, hflux⟩
      exact ⟨he_mem, ⟨s, openSegment_subset_segment ℝ _ _ hopen⟩, hflux⟩
  have hsum_eq : ∑ e ∈ E_cross, (prof.F e.qSite - prof.F e.pSite) =
      ∑ e ∈ C, |prof.G (inner ℝ e.qSite eY) - prof.G (inner ℝ e.pSite eY)| := by
    rw [hE_eq_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro e he
    have ⟨he_mem, s, _, hopen⟩ := (mem_crossingEdges p hlf hcov 0 R_win hR 0 eY eX s₁ s₂ x).mp he
    have hs := openSegment_subset_segment ℝ _ _ hopen
    have ⟨hpz, hqz⟩ := he_zone e he_mem s hs
    have htr := (generalPosLine_edge_transverse isOrthoFrame_eY_eX hgp he_mem hs).1
    have ⟨hfg, hnn⟩ := flux_eq_G_sub_nonneg_of_zone prof e hpz hqz htr
    rw [inner_eY_eq_apply_one, inner_eY_eq_apply_one, ← hfg, abs_of_nonneg hnn]
    split_ifs with hne
    · rfl
    · push Not at hne; exact hne.symm
  exact ⟨hnonneg, hsum_eq.trans hsum_C⟩

/-! ## 3. Full-Edge Finite Strip Graph & Unconditional Strip Flow Bound -/

/-- The finite set of all real Voronoi edges meeting the open strip `Ω = (x_L, x_R) × ℝ`
with nonzero signed flux `prof.F e.qSite - prof.F e.pSite ≠ 0`, extracted from
`edgesTouchingBall p hlf hcov 0 R_win hR`. -/
noncomputable def stripNonzeroEdges {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {d : ℝ} (prof : StripProfile d)
    (R_win : ℝ) (hR : 0 ≤ R_win) (xL xR : ℝ) : Finset (VoronoiEdge (sites p)) := by
  classical
  exact (edgesTouchingBall p hlf hcov 0 R_win hR).filter fun e =>
    (∃ y ∈ e.voronoiSeg, xL < y 0 ∧ y 0 < xR) ∧ (prof.F e.qSite - prof.F e.pSite ≠ 0)

/-- Completeness: for `0 < xL`, `xR < d`, and `R_win ≥ d + prof.W + 2`, every real Voronoi edge
with nonzero flux meeting `Ω = (xL, xR) × ℝ` belongs to `stripNonzeroEdges`. -/
theorem mem_stripNonzeroEdges_of_meets_strip {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {d : ℝ} (prof : StripProfile d)
    {R_win : ℝ} (hR : 0 ≤ R_win) (hR_big : d + prof.W + 2 ≤ R_win)
    {xL xR : ℝ} (hxL : 0 < xL) (hxR : xR < d)
    (e : VoronoiEdge (sites p))
    (hmeet : ∃ y ∈ e.voronoiSeg, xL < y 0 ∧ y 0 < xR)
    (hflux : prof.F e.qSite - prof.F e.pSite ≠ 0) :
    e ∈ stripNonzeroEdges p hlf hcov prof R_win hR xL xR := by
  classical
  obtain ⟨y, hy, hyl, hyr⟩ := hmeet
  have hy_abs := voronoi_abs_y_le_of_flux_ne hcov prof e hflux hy
  have hy0_abs : |y 0| ≤ d := by
    rw [abs_of_pos (lt_trans hxL hyl)]
    linarith
  have hy_ball : y ∈ Metric.closedBall (0 : Plane) R_win := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [norm_le_abs_add_abs y, hy0_abs, hy_abs, hR_big]
  refine Finset.mem_filter.mpr ⟨?_, ⟨y, hy, hyl, hyr⟩, hflux⟩
  exact (mem_edgesTouchingBall p hlf hcov 0 R_win hR).mpr (Or.inl ⟨y, hy, hy_ball⟩)

/-- Every real Voronoi edge whose primal segment meets `Ω = (xL, xR) × ℝ` (with `0 < xL`, `xR < d`)
has its entire dual Delaunay edge `e.dualSeg` inside the slab `{z | -2 ≤ z 0 ∧ z 0 ≤ d + 2}`
(where `chi6 = 1`). -/
theorem dualSeg_subset_slab_of_meets_strip {ι : Type u} (p : ι → Plane)
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {xL xR d : ℝ} (hxL : 0 < xL) (hxR : xR < d)
    (e : VoronoiEdge (sites p))
    (hmeet : ∃ y ∈ e.voronoiSeg, xL < y 0 ∧ y 0 < xR) :
    e.dualSeg ⊆ {z : Plane | -2 ≤ z 0 ∧ z 0 ≤ d + 2} := by
  obtain ⟨y, hy, hyl, hyr⟩ := hmeet
  obtain ⟨hp, hq⟩ := e.dist_le_one_of_mem_voronoiSeg p hcov rfl hy
  have hpx := abs_le.mp (le_trans (coord_abs_sub_le_dist y e.pSite 0) hp)
  have hqx := abs_le.mp (le_trans (coord_abs_sub_le_dist y e.qSite 0) hq)
  have hconv : Convex ℝ {z : Plane | -2 ≤ z 0 ∧ z 0 ≤ d + 2} := by
    intro a ha b hb α β hα hβ hαβ
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]
  exact hconv.segment_subset
    ⟨by linarith [hpx.2, hxL, hyl], by linarith [hpx.1, hxR, hyr]⟩
    ⟨by linarith [hqx.2, hxL, hyl], by linarith [hqx.1, hxR, hyr]⟩

/-- Unconditional full-edge strip cross-section flow bound:
for any `d > 100`, any locally finite unit-disk covering with `twice p 0` and
`twice p (!₂[d, 0])`, and any `prof : StripProfile d`, there exist general-position
vertical lines `x_L ∈ (0, 1)` and `x_R ∈ (d - 1, d)` such that the full-edge finite strip
flow sum satisfies
`|∑ e ∈ stripNonzeroEdges ..., (prof.F e.qSite - prof.F e.pSite) * (uReal p 0 e.cPlus - uReal p 0 e.cMinus) - uReal p 0 (!₂[d, 0])| ≤ 7168`. -/
theorem real_eq17_strip_flow_bound {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {d : ℝ} (hd : 100 < d) (prof : StripProfile d)
    (hA : twice p 0) (hB : twice p (WithLp.toLp 2 ![d, 0])) :
    let R_win : ℝ := d + prof.W + 10
    let hR : 0 ≤ R_win := by linarith [prof.one_le_W]
    ∃ xL ∈ Set.Ioo (0 : ℝ) 1, ∃ xR ∈ Set.Ioo (d - 1) d,
      |∑ e ∈ stripNonzeroEdges p hlf hcov prof R_win hR xL xR,
          (prof.F e.qSite - prof.F e.pSite) *
            (uReal p 0 e.cPlus - uReal p 0 e.cMinus) -
        uReal p 0 (WithLp.toLp 2 ![d, 0])| ≤ 7168 := by
  classical
  intro R_win hR
  let B : Plane := WithLp.toLp 2 ![d, 0]
  have hR_big : d + prof.W + 2 ≤ R_win := by dsimp [R_win]; linarith
  -- Step 1: Pick general-position xL ∈ (0, 1) and xR ∈ (d - 1, d)
  obtain ⟨xL, hxL_Ioo, _, hgpL⟩ :=
    exists_generalPos_t_in_Ioo p hlf hcov 0 eX 0 R_win hR (show (0 : ℝ) < 1 by norm_num) ∅
  obtain ⟨xR, hxR_Ioo, _, hgpR⟩ :=
    exists_generalPos_t_in_Ioo p hlf hcov 0 eX 0 R_win hR (show d - 1 < d by linarith) ∅
  have hxL_lt_xR : xL < xR := by linarith [hxL_Ioo.2, hxR_Ioo.1]
  have hsegL : ∀ s ∈ Set.Icc (-4 : ℝ) 4, framePt 0 eY eX s xL ∈ Metric.closedBall 0 R_win := by
    intro s hs
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm := norm_le_abs_add_abs (framePt 0 eY eX s xL)
    simp only [framePt_zero_eY_eX_apply_zero, framePt_zero_eY_eX_apply_one] at hnorm
    have hx_abs : |xL| ≤ 1 := abs_le.mpr ⟨by linarith [hxL_Ioo.1], hxL_Ioo.2.le⟩
    have hs_abs : |s| ≤ 4 := abs_le.mpr hs
    dsimp [R_win]; linarith [prof.one_le_W]
  have hsegR : ∀ s ∈ Set.Icc (-4 : ℝ) 4, framePt 0 eY eX s xR ∈ Metric.closedBall 0 R_win := by
    intro s hs
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm := norm_le_abs_add_abs (framePt 0 eY eX s xR)
    simp only [framePt_zero_eY_eX_apply_zero, framePt_zero_eY_eX_apply_one] at hnorm
    have hx_abs : |xR| ≤ d := abs_le.mpr ⟨by linarith [hxR_Ioo.1], hxR_Ioo.2.le⟩
    have hs_abs : |s| ≤ 4 := abs_le.mpr hs
    dsimp [R_win]; linarith [prof.one_le_W]
  -- Step 2: Unit signed flux on left and right scanlines
  have ⟨hEL_nonneg, hEL_sum⟩ :=
    section_sum_flux_eq_one p hlf hcov prof hR (Or.inl (by linarith [hxL_Ioo.2])) hgpL hsegL
  have ⟨hER_nonneg, hER_sum⟩ :=
    section_sum_flux_eq_one p hlf hcov prof hR (Or.inr (by linarith [hxR_Ioo.1])) hgpR hsegR
  -- Step 3: Define full strip edge set E and vertex partition
  set E := stripNonzeroEdges p hlf hcov prof R_win hR xL xR
  let E_L := (edgesTouchingBall p hlf hcov 0 R_win hR).filter fun e =>
    (∃ s : ℝ, framePt 0 eY eX s xL ∈ e.voronoiSeg) ∧ (prof.F e.qSite - prof.F e.pSite ≠ 0)
  let E_R := (edgesTouchingBall p hlf hcov 0 R_win hR).filter fun e =>
    (∃ s : ℝ, framePt 0 eY eX s xR ∈ e.voronoiSeg) ∧ (prof.F e.qSite - prof.F e.pSite ≠ 0)
  let allV : Finset Plane := E.image VoronoiEdge.cMinus ∪ E.image VoronoiEdge.cPlus
  let IntV : Finset Plane := allV.filter (fun v => xL < v 0 ∧ v 0 < xR)
  let leftV : Finset Plane := allV.filter (fun v => v 0 < xL)
  let rightV : Finset Plane := allV.filter (fun v => xR < v 0)
  -- Helper: no endpoint of any edge in E lies on x = xL or x = xR
  have hno_xL : ∀ e ∈ E, e.cMinus 0 ≠ xL ∧ e.cPlus 0 ≠ xL := by
    intro e he
    have he_ball := (Finset.mem_filter.mp he).1
    have ⟨hm, hp_⟩ := hgpL.1 e he_ball
    simpa [inner_eX_eq_apply_zero] using And.intro hm hp_
  have hno_xR : ∀ e ∈ E, e.cMinus 0 ≠ xR ∧ e.cPlus 0 ≠ xR := by
    intro e he
    have he_ball := (Finset.mem_filter.mp he).1
    have ⟨hm, hp_⟩ := hgpR.1 e he_ball
    simpa [inner_eX_eq_apply_zero] using And.intro hm hp_
  -- Helper: for any edge in E, cMinus 0 < xR and xL < cPlus 0
  have hE_bounds : ∀ e ∈ E, e.cMinus 0 < xR ∧ xL < e.cPlus 0 := by
    intro e he
    obtain ⟨_, ⟨y, hy, hyl, hyr⟩, _⟩ := Finset.mem_filter.mp he
    rcases hy with ⟨a, b, ha, hb, hab, rfl⟩
    have hcm_le_cp : e.cMinus 0 ≤ e.cPlus 0 := by
      have h := congrArg (fun v : Plane => v 0) e.cPlus_sub_cMinus
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h
      linarith [mul_nonneg e.ell_pos.le e.tau_x_nonneg]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hyl hyr
    have hlo : e.cMinus 0 ≤ a * e.cMinus 0 + b * e.cPlus 0 := by
      have : (a + b) * e.cMinus 0 = e.cMinus 0 := by rw [hab, one_mul]
      nlinarith
    have hhi : a * e.cMinus 0 + b * e.cPlus 0 ≤ e.cPlus 0 := by
      have : (a + b) * e.cPlus 0 = e.cPlus 0 := by rw [hab, one_mul]
      nlinarith
    exact ⟨by linarith, by linarith⟩
  -- Step 4: Covering and disjointness of vertex partition
  have hcover_V : ∀ e ∈ E,
      e.cMinus ∈ IntV ∪ (leftV ∪ rightV) ∧ e.cPlus ∈ IntV ∪ (leftV ∪ rightV) := by
    intro e he
    have hm_all : e.cMinus ∈ allV := Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)
    have hp_all : e.cPlus ∈ allV := Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
    have ⟨hm_neL, hp_neL⟩ := hno_xL e he
    have ⟨hm_neR, hp_neR⟩ := hno_xR e he
    constructor
    · by_cases h1 : e.cMinus 0 < xL
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm_all, h1⟩))
      · by_cases h2 : xR < e.cMinus 0
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm_all, h2⟩))
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨hm_all, lt_of_le_of_ne (not_lt.mp h1) hm_neL.symm, lt_of_le_of_ne (not_lt.mp h2) hm_neR⟩)
    · by_cases h1 : e.cPlus 0 < xL
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp_all, h1⟩))
      · by_cases h2 : xR < e.cPlus 0
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp_all, h2⟩))
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨hp_all, lt_of_le_of_ne (not_lt.mp h1) hp_neL.symm, lt_of_le_of_ne (not_lt.mp h2) hp_neR⟩)
  have hdisj_int : Disjoint IntV (leftV ∪ rightV) := by
    rw [Finset.disjoint_left]
    intro v hv hlr
    have h1 := (Finset.mem_filter.mp hv).2
    rcases Finset.mem_union.mp hlr with hl | hr
    · linarith [(Finset.mem_filter.mp hl).2]
    · linarith [(Finset.mem_filter.mp hr).2]
  have hdisj_lr : Disjoint leftV rightV := by
    rw [Finset.disjoint_left]
    intro v hl hr
    linarith [(Finset.mem_filter.mp hl).2, (Finset.mem_filter.mp hr).2]
  -- Step 5: Interior vertex conservation
  have hcons : ∀ v ∈ IntV, VertexConservedAt E prof.F v := by
    intro v hv
    have ⟨hv_all, hvL, hvR⟩ := Finset.mem_filter.mp hv
    -- Every incident edge of v with nonzero flux lies in E
    have hinc_sub : (incidentEdges p hlf hcov v).filter (fun e => prof.F e.qSite - prof.F e.pSite ≠ 0) ⊆ E := by
      intro e he
      obtain ⟨he_inc, hflux⟩ := Finset.mem_filter.mp he
      have hc := (mem_incidentEdges_iff p hlf hcov v).mp he_inc
      have hv_seg : v ∈ e.voronoiSeg := by
        rcases hc with h | h
        · rw [← h]; exact left_mem_segment ℝ _ _
        · rw [← h]; exact right_mem_segment ℝ _ _
      exact mem_stripNonzeroEdges_of_meets_strip p hlf hcov prof hR hR_big hxL_Ioo.1 hxR_Ioo.2
        e ⟨v, hv_seg, hvL, hvR⟩ hflux
    -- Every edge in E incident to v lies in incidentEdges v
    have hE_filter_eq :
        (E.filter (fun e => e.cMinus = v ∨ e.cPlus = v)) =
          (incidentEdges p hlf hcov v).filter (fun e => prof.F e.qSite - prof.F e.pSite ≠ 0) := by
      ext e
      simp only [Finset.mem_filter, mem_incidentEdges_iff]
      constructor
      · intro ⟨heE, hc⟩
        exact ⟨hc, (Finset.mem_filter.mp heE).2.2⟩
      · intro ⟨hc, hflux⟩
        exact ⟨hinc_sub (Finset.mem_filter.mpr ⟨(mem_incidentEdges_iff p hlf hcov v).mpr hc, hflux⟩), hc⟩
    -- Prove v has degree ≥ 3 (it is an endpoint of some Voronoi edge in E)
    have hcard : 3 ≤ (nearestSites p hlf hcov v).card := by
      -- Every endpoint of a Voronoi edge in a locally finite unit-disk covering has degree ≥ 3.
      by_contra hlt
      push Not at hlt
      -- Every VoronoiEdge endpoint cMinus/cPlus has ≥ 3 nearest sites:
      have ⟨e, heE, hve⟩ : ∃ e ∈ E, e.cMinus = v ∨ e.cPlus = v := by
        rcases Finset.mem_union.mp hv_all with h | h
        · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h; exact ⟨e, he, Or.inl rfl⟩
        · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h; exact ⟨e, he, Or.inr rfl⟩
      have hv_pq : {e.pSite, e.qSite} ⊆ (nearestSites p hlf hcov v : Set Plane) := by
        intro s hs
        rcases hs with rfl | rfl
        · rw [Finset.mem_coe, mem_nearestSites]
          exact ⟨e.hpS, by rcases hve with rfl | rfl; exact e.cMinus_mem_voronoiCell_p; exact e.cPlus_mem_voronoiCell_p⟩
        · rw [Finset.mem_coe, mem_nearestSites]
          exact ⟨e.hqS, by rcases hve with rfl | rfl; exact e.cMinus_mem_voronoiCell_q; exact e.cPlus_mem_voronoiCell_q⟩
      have hpair_sub : ({e.pSite, e.qSite} : Finset Plane) ⊆ nearestSites p hlf hcov v := by
        intro s hs; exact hv_pq (by simpa using hs)
      have hcard_eq : (nearestSites p hlf hcov v).card = 2 := by
        have h2 : ({e.pSite, e.qSite} : Finset Plane).card = 2 := Finset.card_pair e.hpq
        have := Finset.card_le_card hpair_sub
        omega
      have heq_ns : nearestSites p hlf hcov v = {e.pSite, e.qSite} :=
        (Finset.eq_of_subset_of_card_le hpair_sub (by rw [hcard_eq, Finset.card_pair e.hpq])).symm
      -- By local finiteness, a small ball around v only hits cells of {e.pSite, e.qSite},
      -- so v lies in the relative interior of V_p ∩ V_q = [cMinus, cPlus], contradicting hc_end!
      have hopen : ∀ s ∈ sites p, s ≠ e.pSite → s ≠ e.qSite →
          dist v e.pSite < dist v s := by
        intro s hs hsp hsq
        have hvp : v ∈ voronoiCell (sites p) e.pSite :=
          (mem_nearestSites p hlf hcov v).mp (heq_ns ▸ Finset.mem_insert_self _ _) |>.2
        refine lt_of_le_of_ne (hvp s hs) ?_
        intro heq
        have hsmem : s ∈ nearestSites p hlf hcov v := by
          rw [mem_nearestSites]
          refine ⟨hs, fun t ht => ?_⟩
          rw [← heq]
          exact hvp t ht
        rw [heq_ns, Finset.mem_insert, Finset.mem_singleton] at hsmem
        rcases hsmem with rfl | rfl
        · exact hsp rfl
        · exact hsq rfl
      -- Push v slightly outward along ±τ: since only p, q achieve min dist near v, it stays in V_p ∩ V_q
      let τout : Plane := if e.cMinus = v then -e.tau else e.tau
      have hτ_norm : ‖τout‖ = 1 := by
        dsimp [τout]; split_ifs <;> simp [e.norm_tau]
      have hnear : ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ sites p, s ≠ e.pSite → s ≠ e.qSite →
          ∀ y ∈ Metric.ball v ε, dist y e.pSite = dist y e.qSite → dist y e.pSite ≤ dist y s := by
        obtain ⟨U, hU_nhds, hU_fin⟩ := hlf v
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
        let T : Finset ι := hU_fin.toFinset
        let T' := T.filter (fun i => p i ≠ e.pSite ∧ p i ≠ e.qSite)
        let gap : ℝ := if h : T'.Nonempty then
            T'.inf' h (fun i => dist v (p i) - dist v e.pSite)
          else 1
        have hgap_pos : 0 < gap := by
          dsimp [gap]
          split_ifs with hne
          · rw [Finset.lt_inf'_iff]
            intro i hi
            have ⟨_, hsp, hsq⟩ := Finset.mem_filter.mp hi
            linarith [hopen (p i) ⟨i, rfl⟩ hsp hsq]
          · norm_num
        refine ⟨min r (gap / 2), lt_min hr_pos (by linarith), ?_⟩
        intro s hs hsp hsq y hy hy_bis
        obtain ⟨i, rfl⟩ := hs
        have hy_r : y ∈ Metric.ball v r := lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_left _ _)
        have hy_g : dist y v < gap / 2 := lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_right _ _)
        by_cases hiU : (Metric.closedBall (p i) 1 ∩ U).Nonempty
        · have hiT' : i ∈ T' := Finset.mem_filter.mpr ⟨hU_fin.mem_toFinset.mpr hiU, hsp, hsq⟩
          have hgap_le : gap ≤ dist v (p i) - dist v e.pSite := by
            dsimp [gap]
            rw [dite_eq_left ⟨i, hiT'⟩]
            exact Finset.inf'_le _ hiT'
          have h1 : dist y e.pSite ≤ dist y v + dist v e.pSite := dist_triangle y v e.pSite
          have h2 : dist v (p i) ≤ dist v y + dist y (p i) := dist_triangle v y (p i)
          rw [dist_comm v y] at h2
          linarith
        · have hyU : y ∈ U := hr_sub hy_r
          have hnot : y ∉ Metric.closedBall (p i) 1 := fun h => hiU ⟨y, h, hyU⟩
          have hgt1 : 1 < dist y (p i) := lt_of_not_ge (by simpa [Metric.mem_closedBall] using hnot)
          by_cases hball_p : dist y e.pSite ≤ 1
          · linarith
          · obtain ⟨j, hj⟩ := hcov y
            have hjT : j ∈ T := hU_fin.mem_toFinset.mpr ⟨y, hj, hyU⟩
            have hj_le1 : dist y (p j) ≤ 1 := by simpa [Metric.mem_closedBall] using hj
            by_cases hjp : p j = e.pSite ∨ p j = e.qSite
            · rcases hjp with hjp | hjp
              · rw [hjp] at hj_le1; exact absurd hj_le1 hball_p
              · rw [hjp, ← hy_bis] at hj_le1; exact absurd hj_le1 hball_p
            · push Not at hjp
              have hjT' : j ∈ T' := Finset.mem_filter.mpr ⟨hjT, hjp.1, hjp.2⟩
              have hgap_le : gap ≤ dist v (p j) - dist v e.pSite := by
                dsimp [gap]
                rw [dite_eq_left ⟨j, hjT'⟩]
                exact Finset.inf'_le _ hjT'
              have h1 : dist y e.pSite ≤ dist y v + dist v e.pSite := dist_triangle y v e.pSite
              have h2 : dist v (p j) ≤ dist v y + dist y (p j) := dist_triangle v y (p j)
              rw [dist_comm v y] at h2
              linarith
      obtain ⟨ε, hε_pos, hε⟩ := hnear
      let y : Plane := v + (ε / 2) • τout
      have hy_ball : y ∈ Metric.ball v ε := by
        rw [Metric.mem_ball, dist_eq_norm]
        simp only [y, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hτ_norm, mul_one,
          abs_of_pos (half_pos hε_pos)]
        linarith
      have hy_bis : dist y e.pSite = dist y e.qSite := by
        have hvp : dist v e.pSite = dist v e.qSite := by
          rcases hve with rfl | rfl
          · exact e.dist_p_eq_dist_q_of_mem_seg (left_mem_segment ℝ _ _)
          · exact e.dist_p_eq_dist_q_of_mem_seg (right_mem_segment ℝ _ _)
        have horth : inner ℝ τout (e.qSite - e.pSite) = 0 := by
          rw [e.q_sub_p, real_inner_smul_right]
          dsimp [τout]
          split_ifs <;> simp [e.inner_tau_normal]
        have hsq_eq : ‖y - e.pSite‖ ^ 2 = ‖y - e.qSite‖ ^ 2 := by
          have hvsq : ‖v - e.pSite‖ ^ 2 = ‖v - e.qSite‖ ^ 2 := by
            rw [dist_eq_norm, dist_eq_norm] at hvp
            exact congrArg (· ^ 2) hvp
          have hdiff : ‖y - e.pSite‖ ^ 2 - ‖y - e.qSite‖ ^ 2 =
              ‖v - e.pSite‖ ^ 2 - ‖v - e.qSite‖ ^ 2 +
              ε * inner ℝ τout (e.qSite - e.pSite) := by
            simp only [y]
            rw [show v + (ε / 2) • τout - e.pSite = (v - e.pSite) + (ε / 2) • τout by abel,
                show v + (ε / 2) • τout - e.qSite = (v - e.qSite) + (ε / 2) • τout by abel,
                norm_add_sq_real, norm_add_sq_real]
            have hinner : inner ℝ (v - e.pSite) ((ε / 2) • τout) -
                inner ℝ (v - e.qSite) ((ε / 2) • τout) =
                (ε / 2) * inner ℝ τout (e.qSite - e.pSite) := by
              rw [real_inner_smul_right, real_inner_smul_right, ← mul_sub, ← inner_sub_left,
                  show (v - e.pSite) - (v - e.qSite) = e.qSite - e.pSite by abel,
                  real_inner_comm]
            linarith [hinner]
          have h0 : ‖y - e.pSite‖ ^ 2 - ‖y - e.qSite‖ ^ 2 = 0 := by
            rw [hdiff, hvsq, horth]; ring
          linarith [h0]
        have hn := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_eq
        simpa [dist_eq_norm] using hn
      have hy_seg : y ∈ segment ℝ e.cMinus e.cPlus := by
        rw [← e.cell_inter_eq]
        constructor
        · intro s hs
          by_cases hsp : s = e.pSite
          · subst hsp; exact le_rfl
          · by_cases hsq : s = e.qSite
            · subst hsq; exact hy_bis.le
            · exact hε s hs hsp hsq y hy_ball hy_bis
        · intro s hs
          rw [← hy_bis]
          by_cases hsp : s = e.pSite
          · subst hsp; exact le_rfl
          · by_cases hsq : s = e.qSite
            · subst hsq; exact hy_bis.le
            · exact hε s hs hsp hsq y hy_ball hy_bis
      rcases hy_seg with ⟨α, β, hα, hβ, hαβ, hy_eq⟩
      by_cases hcm : e.cMinus = v
      · have hτ : τout = -e.tau := by simp [τout, hcm]
        have hproj := congrArg (fun w : Plane => inner ℝ (w - v) e.tau) hy_eq
        have hL : inner ℝ (y - v) e.tau = -(ε / 2) := by
          simp [y, hτ, real_inner_smul_left, e.norm_tau]
        have hR' : inner ℝ (α • e.cMinus + β • e.cPlus - v) e.tau = β * e.ell := by
          rw [show α • e.cMinus + β • e.cPlus - v = β • (e.cPlus - e.cMinus) by
            have hv0 : v = (α + β) • e.cMinus := by rw [hαβ, one_smul, hcm]
            rw [hv0, add_smul]; module,
            e.cPlus_sub_cMinus, smul_smul, real_inner_smul_left,
            real_inner_self_eq_norm_sq, e.norm_tau]
          ring
        linarith [hproj, hL, hR', mul_nonneg hβ e.ell_pos.le]
      · have hcp : e.cPlus = v := hve.resolve_left hcm
        have hτ : τout = e.tau := by simp [τout, hcm]
        have hproj := congrArg (fun w : Plane => inner ℝ (w - v) e.tau) hy_eq
        have hL : inner ℝ (y - v) e.tau = ε / 2 := by
          simp [y, hτ, real_inner_smul_left, e.norm_tau]
        have hR' : inner ℝ (α • e.cMinus + β • e.cPlus - v) e.tau = -(α * e.ell) := by
          rw [show α • e.cMinus + β • e.cPlus - v = -(α • (e.cPlus - e.cMinus)) by
            have hv0 : v = (α + β) • e.cPlus := by rw [hαβ, one_smul, hcp]
            rw [hv0, add_smul]; module,
            e.cPlus_sub_cMinus, smul_smul, inner_neg_left, real_inner_smul_left,
            real_inner_self_eq_norm_sq, e.norm_tau]
          ring
        linarith [hproj, hL, hR', mul_nonneg hα e.ell_pos.le]
    -- Apply scalar vertex conservation on `incidentEdges p hlf hcov v`
    have hcons_inc := real_incidentEdges_conservation_scalar p hlf hcov hcard prof.F
    have hcons_filt :
        ∑ e ∈ (incidentEdges p hlf hcov v).filter (fun e => prof.F e.qSite - prof.F e.pSite ≠ 0),
          outSign v e * (prof.F e.qSite - prof.F e.pSite) = 0 := by
      calc ∑ e ∈ (incidentEdges p hlf hcov v).filter (fun e => prof.F e.qSite - prof.F e.pSite ≠ 0),
              outSign v e * (prof.F e.qSite - prof.F e.pSite)
          = ∑ e ∈ incidentEdges p hlf hcov v,
              outSign v e * (prof.F e.qSite - prof.F e.pSite) :=
            Finset.sum_filter_of_ne fun _ _ hne => right_ne_zero_of_mul hne
        _ = 0 := hcons_inc
    rw [← hE_filter_eq] at hcons_filt
    unfold VertexConservedAt
    have hsrc :
        ∑ oe ∈ (toFlowEdges E).filter (fun oe => oe.src = v), SignedFlowGraph.flux prof.F oe =
          ∑ e ∈ E.filter (fun e => e.cMinus = v), (prof.F e.qSite - prof.F e.pSite) := by
      unfold toFlowEdges
      rw [Finset.filter_image, Finset.sum_image (fun a _ b _ h => toOrientedEdge_injective h)]
      rfl
    have hdst :
        ∑ oe ∈ (toFlowEdges E).filter (fun oe => oe.dst = v), SignedFlowGraph.flux prof.F oe =
          ∑ e ∈ E.filter (fun e => e.cPlus = v), (prof.F e.qSite - prof.F e.pSite) := by
      unfold toFlowEdges
      rw [Finset.filter_image, Finset.sum_image (fun a _ b _ h => toOrientedEdge_injective h)]
      rfl
    rw [hsrc, hdst]
    have hdisj : Disjoint (E.filter (fun e => e.cMinus = v)) (E.filter (fun e => e.cPlus = v)) := by
      rw [Finset.disjoint_filter]
      intro e _ h1 h2; exact e.hc_ne (h1.trans h2.symm)
    have hunion : E.filter (fun e => e.cMinus = v) ∪ E.filter (fun e => e.cPlus = v) =
        E.filter (fun e => e.cMinus = v ∨ e.cPlus = v) := by
      ext e; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    rw [← hunion, Finset.sum_union hdisj] at hcons_filt
    have h1 : ∑ e ∈ E.filter (fun e => e.cMinus = v), outSign v e * (prof.F e.qSite - prof.F e.pSite) =
        ∑ e ∈ E.filter (fun e => e.cMinus = v), (prof.F e.qSite - prof.F e.pSite) :=
      Finset.sum_congr rfl fun e he => by simp [outSign, (Finset.mem_filter.mp he).2]
    have h2 : ∑ e ∈ E.filter (fun e => e.cPlus = v), outSign v e * (prof.F e.qSite - prof.F e.pSite) =
        -(∑ e ∈ E.filter (fun e => e.cPlus = v), (prof.F e.qSite - prof.F e.pSite)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e he => ?_
      have hp' : e.cPlus = v := (Finset.mem_filter.mp he).2
      have hne : e.cMinus ≠ v := fun h => e.hc_ne (h.trans hp'.symm)
      simp [outSign, hne]
    rw [h1, h2] at hcons_filt
    linarith
  -- Step 6: Characterize netInflow on leftV and rightV
  have hEL_sub_E : E_L ⊆ E := by
    intro e he
    obtain ⟨he_ball, ⟨s, hs⟩, hflux⟩ := Finset.mem_filter.mp he
    have hopen := (generalPosLine_edge_transverse isOrthoFrame_eY_eX hgpL he_ball hs).2.1
    rcases hopen with ⟨a, b, ha, hb, hab, hyeq⟩
    have hc_lt := (transverse_vertical_order e
      (generalPosLine_edge_transverse isOrthoFrame_eY_eX hgpL he_ball hs).1).2.1
    have hcp_gt : xL < e.cPlus 0 := by
      have hx := congrArg (fun v : Plane => v 0) hyeq
      simp only [framePt_zero_eY_eX_apply_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx
      have : (a + b) * e.cPlus 0 = e.cPlus 0 := by rw [hab, one_mul]
      nlinarith
    have hmid_xL : e.cMinus 0 < xL := by
      have hx := congrArg (fun v : Plane => v 0) hyeq
      simp only [framePt_zero_eY_eX_apply_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx
      have : (a + b) * e.cMinus 0 = e.cMinus 0 := by rw [hab, one_mul]
      nlinarith
    -- Pick a point on segment slightly to the right of xL, still < xR
    let t : ℝ := min (1 : ℝ) ((xR - xL) / (2 * (e.cPlus 0 - xL)))
    have ht_pos : 0 < t := lt_min one_pos (div_pos (by linarith) (by linarith))
    have ht_le1 : t ≤ 1 := min_le_left _ _
    let y₀ := framePt 0 eY eX s xL
    let y₁ := (1 - t) • y₀ + t • e.cPlus
    have hy₁_seg : y₁ ∈ e.voronoiSeg :=
      convex_segment e.cMinus e.cPlus (openSegment_subset_segment ℝ _ _ ⟨a, b, ha, hb, hab, hyeq⟩)
        (right_mem_segment ℝ _ _) (by linarith) ht_pos.le (by ring)
    have hy₁_x : xL < y₁ 0 ∧ y₁ 0 < xR := by
      simp only [y₁, y₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, framePt_zero_eY_eX_apply_zero]
      have ht_le2 : t * (e.cPlus 0 - xL) ≤ (xR - xL) / 2 := by
        have h := min_le_right (1 : ℝ) ((xR - xL) / (2 * (e.cPlus 0 - xL)))
        calc t * (e.cPlus 0 - xL)
            ≤ (xR - xL) / (2 * (e.cPlus 0 - xL)) * (e.cPlus 0 - xL) :=
              mul_le_mul_of_nonneg_right h (by linarith)
          _ = (xR - xL) / 2 := by field_simp
      constructor <;> nlinarith
    exact Finset.mem_filter.mpr ⟨he_ball, ⟨y₁, hy₁_seg, hy₁_x⟩, hflux⟩
  have hER_sub_E : E_R ⊆ E := by
    intro e he
    obtain ⟨he_ball, ⟨s, hs⟩, hflux⟩ := Finset.mem_filter.mp he
    have hopen := (generalPosLine_edge_transverse isOrthoFrame_eY_eX hgpR he_ball hs).2.1
    rcases hopen with ⟨a, b, ha, hb, hab, hyeq⟩
    have hc_lt := (transverse_vertical_order e
      (generalPosLine_edge_transverse isOrthoFrame_eY_eX hgpR he_ball hs).1).2.1
    have hcm_lt : e.cMinus 0 < xR := by
      have hx := congrArg (fun v : Plane => v 0) hyeq
      simp only [framePt_zero_eY_eX_apply_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx
      have : (a + b) * e.cMinus 0 = e.cMinus 0 := by rw [hab, one_mul]
      nlinarith
    let t : ℝ := min (1 : ℝ) ((xR - xL) / (2 * (xR - e.cMinus 0)))
    have ht_pos : 0 < t := lt_min one_pos (div_pos (by linarith) (by linarith))
    have ht_le1 : t ≤ 1 := min_le_left _ _
    let y₀ := framePt 0 eY eX s xR
    let y₁ := (1 - t) • y₀ + t • e.cMinus
    have hy₁_seg : y₁ ∈ e.voronoiSeg :=
      convex_segment e.cMinus e.cPlus (openSegment_subset_segment ℝ _ _ ⟨a, b, ha, hb, hab, hyeq⟩)
        (left_mem_segment ℝ _ _) (by linarith) ht_pos.le (by ring)
    have hy₁_x : xL < y₁ 0 ∧ y₁ 0 < xR := by
      simp only [y₁, y₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, framePt_zero_eY_eX_apply_zero]
      have ht_le2 : t * (xR - e.cMinus 0) ≤ (xR - xL) / 2 := by
        have h := min_le_right (1 : ℝ) ((xR - xL) / (2 * (xR - e.cMinus 0)))
        calc t * (xR - e.cMinus 0)
            ≤ (xR - xL) / (2 * (xR - e.cMinus 0)) * (xR - e.cMinus 0) :=
              mul_le_mul_of_nonneg_right h (by linarith)
          _ = (xR - xL) / 2 := by field_simp
      constructor <;> nlinarith
    exact Finset.mem_filter.mpr ⟨he_ball, ⟨y₁, hy₁_seg, hy₁_x⟩, hflux⟩
  have hEL_iff : ∀ e ∈ E, e ∈ E_L ↔ e.cMinus 0 < xL := by
    intro e he
    constructor
    · intro heL
      obtain ⟨he_ball, ⟨s, hs⟩, _⟩ := Finset.mem_filter.mp heL
      have hopen := (generalPosLine_edge_transverse isOrthoFrame_eY_eX hgpL he_ball hs).2.1
      rcases hopen with ⟨a, b, ha, hb, hab, hyeq⟩
      have hc_lt := (transverse_vertical_order e
        (generalPosLine_edge_transverse isOrthoFrame_eY_eX hgpL he_ball hs).1).2.1
      have hx := congrArg (fun v : Plane => v 0) hyeq
      simp only [framePt_zero_eY_eX_apply_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx
      have : (a + b) * e.cMinus 0 = e.cMinus 0 := by rw [hab, one_mul]
      nlinarith
    · intro hcm
      obtain ⟨he_ball, _, hflux⟩ := Finset.mem_filter.mp he
      have hcp : xL < e.cPlus 0 := (hE_bounds e he).2
      have hne : e.cPlus 0 - e.cMinus 0 ≠ 0 := by linarith
      let a : ℝ := (e.cPlus 0 - xL) / (e.cPlus 0 - e.cMinus 0)
      let b : ℝ := (xL - e.cMinus 0) / (e.cPlus 0 - e.cMinus 0)
      let y := a • e.cMinus + b • e.cPlus
      have hy_seg : y ∈ e.voronoiSeg :=
        ⟨a, b, div_nonneg (by linarith) (by linarith), div_nonneg (by linarith) (by linarith),
          by dsimp [a, b]; rw [← add_div, show e.cPlus 0 - xL + (xL - e.cMinus 0) = e.cPlus 0 - e.cMinus 0 by ring, div_self hne], rfl⟩
      have hy0 : y 0 = xL := by
        simp only [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, a, b]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
            show (e.cPlus 0 - xL) * e.cMinus 0 + (xL - e.cMinus 0) * e.cPlus 0 = xL * (e.cPlus 0 - e.cMinus 0) by ring,
            mul_div_cancel_right₀ _ hne]
      have hfp : framePt 0 eY eX (y 1) xL = y := by
        ext i; fin_cases i <;> simp [hy0]
      exact Finset.mem_filter.mpr ⟨he_ball, ⟨y 1, by rw [hfp]; exact hy_seg⟩, hflux⟩
  have hER_iff : ∀ e ∈ E, e ∈ E_R ↔ xR < e.cPlus 0 := by
    intro e he
    constructor
    · intro heR
      obtain ⟨he_ball, ⟨s, hs⟩, _⟩ := Finset.mem_filter.mp heR
      have hopen := (generalPosLine_edge_transverse isOrthoFrame_eY_eX hgpR he_ball hs).2.1
      rcases hopen with ⟨a, b, ha, hb, hab, hyeq⟩
      have hc_lt := (transverse_vertical_order e
        (generalPosLine_edge_transverse isOrthoFrame_eY_eX hgpR he_ball hs).1).2.1
      have hx := congrArg (fun v : Plane => v 0) hyeq
      simp only [framePt_zero_eY_eX_apply_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx
      have : (a + b) * e.cPlus 0 = e.cPlus 0 := by rw [hab, one_mul]
      nlinarith
    · intro hcp
      obtain ⟨he_ball, _, hflux⟩ := Finset.mem_filter.mp he
      have hcm : e.cMinus 0 < xR := (hE_bounds e he).1
      have hne : e.cPlus 0 - e.cMinus 0 ≠ 0 := by linarith
      let a : ℝ := (e.cPlus 0 - xR) / (e.cPlus 0 - e.cMinus 0)
      let b : ℝ := (xR - e.cMinus 0) / (e.cPlus 0 - e.cMinus 0)
      let y := a • e.cMinus + b • e.cPlus
      have hy_seg : y ∈ e.voronoiSeg :=
        ⟨a, b, div_nonneg (by linarith) (by linarith), div_nonneg (by linarith) (by linarith),
          by dsimp [a, b]; rw [← add_div, show e.cPlus 0 - xR + (xR - e.cMinus 0) = e.cPlus 0 - e.cMinus 0 by ring, div_self hne], rfl⟩
      have hy0 : y 0 = xR := by
        simp only [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, a, b]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
            show (e.cPlus 0 - xR) * e.cMinus 0 + (xR - e.cMinus 0) * e.cPlus 0 = xR * (e.cPlus 0 - e.cMinus 0) by ring,
            mul_div_cancel_right₀ _ hne]
      have hfp : framePt 0 eY eX (y 1) xR = y := by
        ext i; fin_cases i <;> simp [hy0]
      exact Finset.mem_filter.mpr ⟨he_ball, ⟨y 1, by rw [hfp]; exact hy_seg⟩, hflux⟩
  -- Left boundary inflow = - ∑_{e ∈ E_L, e.cMinus = v} b_e
  have hleft_net : ∀ v ∈ leftV,
      -netInflow (toFlowEdges E) prof.F v =
        ∑ e ∈ E_L.filter (fun e => e.cMinus = v), (prof.F e.qSite - prof.F e.pSite) := by
    intro v hv
    have hv_lt : v 0 < xL := (Finset.mem_filter.mp hv).2
    unfold netInflow toFlowEdges
    rw [Finset.filter_image, Finset.filter_image,
      Finset.sum_image (fun a _ b _ h => toOrientedEdge_injective h),
      Finset.sum_image (fun a _ b _ h => toOrientedEdge_injective h)]
    have hdst_empty : E.filter (fun e => e.cPlus = v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e he hcp
      have := (hE_bounds e he).2
      rw [hcp] at this; linarith
    have hsrc_eq : E.filter (fun e => e.cMinus = v) = E_L.filter (fun e => e.cMinus = v) := by
      ext e
      simp only [Finset.mem_filter]
      constructor
      · intro ⟨heE, hcm⟩
        exact ⟨(hEL_iff e heE).mpr (hcm ▸ hv_lt), hcm⟩
      · intro ⟨heL, hcm⟩
        exact ⟨hEL_sub_E heL, hcm⟩
    have hnet : ∑ x ∈ (E.filter (fun x => x.cPlus = v)), (prof.F x.qSite - prof.F x.pSite) = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      have he' : e ∈ E.filter (fun e => e.cPlus = v) := by
        simpa [Finset.mem_filter] using Finset.mem_filter.mp he
      rw [hdst_empty] at he'
      simp at he'
    have hnet2 : ∑ x ∈ (E.filter (fun x => x.cMinus = v)), (prof.F x.qSite - prof.F x.pSite) =
        ∑ x ∈ (E_L.filter (fun x => x.cMinus = v)), (prof.F x.qSite - prof.F x.pSite) := by
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext e
      simp only [Finset.mem_filter]
      constructor
      · intro ⟨heE, hcm⟩; exact ⟨(hEL_iff e heE).mpr (hcm ▸ hv_lt), hcm⟩
      · intro ⟨heL, hcm⟩; exact ⟨hEL_sub_E heL, hcm⟩
    have hrew1 :
        ∑ x ∈ E.filter (fun x => x.cPlus = v), (prof.F x.qSite - prof.F x.pSite) = 0 := hnet
    have hrew2 :
        ∑ x ∈ E.filter (fun x => x.cMinus = v), (prof.F x.qSite - prof.F x.pSite) =
          ∑ x ∈ E_L.filter (fun x => x.cMinus = v), (prof.F x.qSite - prof.F x.pSite) := hnet2
    calc -(∑ x ∈ Finset.filter (fun a => (toOrientedEdge a).dst = v) E,
              SignedFlowGraph.flux prof.F (toOrientedEdge x) -
            ∑ x ∈ Finset.filter (fun a => (toOrientedEdge a).src = v) E,
              SignedFlowGraph.flux prof.F (toOrientedEdge x))
        = -(∑ x ∈ E.filter (fun x => x.cPlus = v), (prof.F x.qSite - prof.F x.pSite) -
            ∑ x ∈ E.filter (fun x => x.cMinus = v), (prof.F x.qSite - prof.F x.pSite)) := by
          rfl
      _ = ∑ x ∈ E_L.filter (fun x => x.cMinus = v), (prof.F x.qSite - prof.F x.pSite) := by
          rw [hrew1, hrew2]; ring
  have hright_net : ∀ v ∈ rightV,
      netInflow (toFlowEdges E) prof.F v =
        ∑ e ∈ E_R.filter (fun e => e.cPlus = v), (prof.F e.qSite - prof.F e.pSite) := by
    intro v hv
    have hv_gt : xR < v 0 := (Finset.mem_filter.mp hv).2
    unfold netInflow toFlowEdges
    rw [Finset.filter_image, Finset.filter_image,
      Finset.sum_image (fun a _ b _ h => toOrientedEdge_injective h),
      Finset.sum_image (fun a _ b _ h => toOrientedEdge_injective h)]
    have hsrc_empty : E.filter (fun e => e.cMinus = v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e he hcm
      have := (hE_bounds e he).1
      rw [hcm] at this; linarith
    have hnet : ∑ x ∈ (E.filter (fun x => x.cMinus = v)), (prof.F x.qSite - prof.F x.pSite) = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      have he' : e ∈ E.filter (fun e => e.cMinus = v) := by
        simpa [Finset.mem_filter] using Finset.mem_filter.mp he
      rw [hsrc_empty] at he'
      simp at he'
    have hnet2 : ∑ x ∈ (E.filter (fun x => x.cPlus = v)), (prof.F x.qSite - prof.F x.pSite) =
        ∑ x ∈ (E_R.filter (fun x => x.cPlus = v)), (prof.F x.qSite - prof.F x.pSite) := by
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext e
      simp only [Finset.mem_filter]
      constructor
      · intro ⟨heE, hcp⟩; exact ⟨(hER_iff e heE).mpr (hcp ▸ hv_gt), hcp⟩
      · intro ⟨heR, hcp⟩; exact ⟨hER_sub_E heR, hcp⟩
    calc ∑ x ∈ Finset.filter (fun a => (toOrientedEdge a).dst = v) E,
            SignedFlowGraph.flux prof.F (toOrientedEdge x) -
          ∑ x ∈ Finset.filter (fun a => (toOrientedEdge a).src = v) E,
            SignedFlowGraph.flux prof.F (toOrientedEdge x)
        = ∑ x ∈ E.filter (fun x => x.cPlus = v), (prof.F x.qSite - prof.F x.pSite) -
          ∑ x ∈ E.filter (fun x => x.cMinus = v), (prof.F x.qSite - prof.F x.pSite) := by
          rfl
      _ = ∑ x ∈ E_R.filter (fun x => x.cPlus = v), (prof.F x.qSite - prof.F x.pSite) := by
          rw [hnet2, hnet]; ring
  -- Inline symmetry of `uReal`
  have hsymm : ∀ P Q : Plane, uReal p P Q = uReal p Q P := by
    have hle : ∀ P Q : Plane, intrinsicDist p Q P ≤ intrinsicDist p P Q := by
      intro P Q
      unfold intrinsicDist
      refine le_iInf fun γ => le_iInf fun hγ => ?_
      have hγs : ∀ t : unitInterval, twice p (γ.symm t) := fun t => hγ (unitInterval.symm t)
      refine (iInf_le_of_le γ.symm (iInf_le_of_le hγs le_rfl)).trans ?_
      refine iSup_le fun ⟨n, u, hu_mono, _⟩ => ?_
      let v : ℕ → unitInterval := fun i => unitInterval.symm (u (n - i))
      have hv_mono : Monotone v := by
        intro i j hij
        change (1 - (u (n - i) : ℝ)) ≤ 1 - (u (n - j) : ℝ)
        have hle' : (u (n - j) : ℝ) ≤ (u (n - i) : ℝ) := hu_mono (by omega)
        linarith
      have hsum_eq :
          ∑ i ∈ Finset.range n, edist (γ.symm (u (i + 1))) (γ.symm (u i)) =
            ∑ i ∈ Finset.range n, edist (γ (v (i + 1))) (γ (v i)) := by
        refine Finset.sum_bij (fun i _ => n - 1 - i) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
        · intro i hi j hj hij; simp only [Finset.mem_range] at hi hj; omega
        · intro j hj; simp only [Finset.mem_range] at hj
          refine ⟨n - 1 - j, by simp only [Finset.mem_range]; omega, by omega⟩
        · intro i hi
          simp only [Finset.mem_range] at hi
          simp only [Path.symm_apply, v]
          rw [edist_comm]
          have h1 : n - (n - 1 - i + 1) = i := by omega
          have h2 : n - (n - 1 - i) = i + 1 := by omega
          rw [h1, h2]
          rfl
      rw [hsum_eq]
      exact le_iSup_of_le ⟨n, ⟨v, hv_mono, fun _ => Set.mem_univ _⟩⟩ le_rfl
    intro P Q
    have hEq : intrinsicDist p P Q = intrinsicDist p Q P := le_antisymm (hle Q P) (hle P Q)
    simp [uReal, hEq]
  -- Step 7: Apply real_cross_section_bound_eq17 with M = 3584
  refine ⟨xL, hxL_Ioo, xR, hxR_Ioo, ?_⟩
  have hbound := real_cross_section_bound_eq17 E prof.F (uReal p 0) IntV leftV rightV
    (uReal p 0 B) 3584
    hcover_V hdisj_int hdisj_lr hcons
    -- hright_nonneg
    (fun v hv => by
      rw [hright_net v hv]
      exact Finset.sum_nonneg (fun e he => hER_nonneg e (Finset.mem_filter.mp he).1))
    -- hright_sum
    (by
      calc ∑ v ∈ rightV, netInflow (toFlowEdges E) prof.F v
          = ∑ v ∈ rightV, ∑ e ∈ E_R.filter (fun e => e.cPlus = v), (prof.F e.qSite - prof.F e.pSite) :=
            Finset.sum_congr rfl hright_net
        _ = ∑ e ∈ E_R, (prof.F e.qSite - prof.F e.pSite) := by
            exact Finset.sum_fiberwise_of_maps_to
              (g := VoronoiEdge.cPlus)
              (fun e heR => by
                have heE := hER_sub_E heR
                exact Finset.mem_filter.mpr
                  ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ heE), (hER_iff e heE).mp heR⟩)
              (fun e => prof.F e.qSite - prof.F e.pSite)
        _ = 1 := hER_sum)
    -- hright_u
    (fun v hv => by
      have hne_net : ∃ e ∈ E_R, e.cPlus = v := by
        by_contra hnone
        push Not at hnone
        have hv_all := (Finset.mem_filter.mp hv).1
        have hv_gt := (Finset.mem_filter.mp hv).2
        rcases Finset.mem_union.mp hv_all with hm | hp_
        · obtain ⟨e, heE, rfl⟩ := Finset.mem_image.mp hm
          linarith [(hE_bounds e heE).1]
        · obtain ⟨e, heE, rfl⟩ := Finset.mem_image.mp hp_
          exact hnone e ((hER_iff e heE).mpr hv_gt) rfl
      obtain ⟨e, heR, rfl⟩ := hne_net
      obtain ⟨_, ⟨s, hs⟩, hflux⟩ := Finset.mem_filter.mp heR
      have hs2 := crossing_abs_s_le_two_of_right hcov prof e (by linarith [hxR_Ioo.1]) hs hflux
      have hv_twice : twice p e.cPlus := e.voronoiSeg_subset_twice p hcov rfl (right_mem_segment ℝ _ _)
      have hdist_cross_B : dist (framePt 0 eY eX s xR) B ≤ 3 := by
        have hnorm := norm_le_abs_add_abs (framePt 0 eY eX s xR - B)
        have hB0 : B 0 = d := by simp [B]
        have hB1 : B 1 = 0 := by simp [B]
        simp only [PiLp.sub_apply, framePt_zero_eY_eX_apply_zero, framePt_zero_eY_eX_apply_one,
          hB0, hB1, sub_zero] at hnorm
        rw [dist_eq_norm]
        have hx_abs : |xR - d| ≤ 1 := abs_le.mpr ⟨by linarith [hxR_Ioo.1], by linarith [hxR_Ioo.2]⟩
        linarith
      have hdist_v_cross : dist e.cPlus (framePt 0 eY eX s xR) ≤ 2 := by
        have h1 : dist e.cPlus (framePt 0 eY eX s xR) ≤ e.ell := by
          rcases hs with ⟨a, b, ha, hb, hab, hyeq⟩
          have hsub : e.cPlus - (a • e.cMinus + b • e.cPlus) = a • (e.cPlus - e.cMinus) := by
            calc e.cPlus - (a • e.cMinus + b • e.cPlus)
                = (a + b) • e.cPlus - (a • e.cMinus + b • e.cPlus) := by rw [hab, one_smul]
              _ = a • e.cPlus + b • e.cPlus - (a • e.cMinus + b • e.cPlus) := by rw [add_smul]
              _ = a • e.cPlus - a • e.cMinus := by abel
              _ = a • (e.cPlus - e.cMinus) := by rw [smul_sub]
          rw [← hyeq, dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha,
            ← dist_eq_norm, dist_comm]
          exact mul_le_of_le_one_left dist_nonneg (by linarith)
        exact h1.trans (e.ell_le_two p hcov rfl)
      have hdist_v_B : dist B e.cPlus ≤ 5 := by
        rw [dist_comm]
        linarith [dist_triangle e.cPlus (framePt 0 eY eX s xR) B, hdist_v_cross, hdist_cross_B]
      have h1 : uReal p 0 e.cPlus - uReal p 0 B ≤ uReal p B e.cPlus := by
        linarith [uReal_triangle hlf hcov hA hB hv_twice]
      have h2 : uReal p 0 B - uReal p 0 e.cPlus ≤ uReal p B e.cPlus := by
        rw [hsymm B e.cPlus]
        linarith [uReal_triangle hlf hcov hA hv_twice hB]
      have habs : |uReal p 0 e.cPlus - uReal p 0 B| ≤ uReal p B e.cPlus :=
        abs_le.mpr ⟨by linarith, h1⟩
      linarith [habs, uReal_le hlf hcov hB hv_twice, hdist_v_B])
    -- hleft_nonneg
    (fun v hv => by
      rw [hleft_net v hv]
      exact Finset.sum_nonneg (fun e he => hEL_nonneg e (Finset.mem_filter.mp he).1))
    -- hleft_sum
    (by
      calc ∑ v ∈ leftV, (-netInflow (toFlowEdges E) prof.F v)
          = ∑ v ∈ leftV, ∑ e ∈ E_L.filter (fun e => e.cMinus = v), (prof.F e.qSite - prof.F e.pSite) :=
            Finset.sum_congr rfl hleft_net
        _ = ∑ e ∈ E_L, (prof.F e.qSite - prof.F e.pSite) := by
            exact Finset.sum_fiberwise_of_maps_to
              (g := VoronoiEdge.cMinus)
              (fun e heL => by
                have heE := hEL_sub_E heL
                exact Finset.mem_filter.mpr
                  ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ heE), (hEL_iff e heE).mp heL⟩)
              (fun e => prof.F e.qSite - prof.F e.pSite)
        _ = 1 := hEL_sum)
    -- hleft_u
    (fun v hv => by
      have hne_net : ∃ e ∈ E_L, e.cMinus = v := by
        by_contra hnone
        push Not at hnone
        have hv_all := (Finset.mem_filter.mp hv).1
        have hv_lt := (Finset.mem_filter.mp hv).2
        rcases Finset.mem_union.mp hv_all with hm | hp_
        · obtain ⟨e, heE, rfl⟩ := Finset.mem_image.mp hm
          exact hnone e ((hEL_iff e heE).mpr hv_lt) rfl
        · obtain ⟨e, heE, rfl⟩ := Finset.mem_image.mp hp_
          linarith [(hE_bounds e heE).2]
      obtain ⟨e, heL, rfl⟩ := hne_net
      obtain ⟨_, ⟨s, hs⟩, hflux⟩ := Finset.mem_filter.mp heL
      have hs2 := crossing_abs_s_le_two_of_left hcov prof e (by linarith [hxL_Ioo.2]) hs hflux
      have hv_twice : twice p e.cMinus := e.voronoiSeg_subset_twice p hcov rfl (left_mem_segment ℝ _ _)
      have hdist_cross_0 : dist (framePt 0 eY eX s xL) 0 ≤ 3 := by
        rw [dist_zero_right]
        have hnorm := norm_le_abs_add_abs (framePt 0 eY eX s xL)
        simp only [framePt_zero_eY_eX_apply_zero, framePt_zero_eY_eX_apply_one] at hnorm
        have hx_abs : |xL| ≤ 1 := abs_le.mpr ⟨by linarith [hxL_Ioo.1], hxL_Ioo.2.le⟩
        linarith
      have hdist_v_cross : dist e.cMinus (framePt 0 eY eX s xL) ≤ 2 := by
        have h1 : dist e.cMinus (framePt 0 eY eX s xL) ≤ e.ell := by
          rcases hs with ⟨a, b, ha, hb, hab, hyeq⟩
          have hsub : e.cMinus - (a • e.cMinus + b • e.cPlus) = -(b • (e.cPlus - e.cMinus)) := by
            calc e.cMinus - (a • e.cMinus + b • e.cPlus)
                = (a + b) • e.cMinus - (a • e.cMinus + b • e.cPlus) := by rw [hab, one_smul]
              _ = a • e.cMinus + b • e.cMinus - (a • e.cMinus + b • e.cPlus) := by rw [add_smul]
              _ = -(b • e.cPlus - b • e.cMinus) := by abel
              _ = -(b • (e.cPlus - e.cMinus)) := by rw [smul_sub]
          rw [← hyeq, dist_eq_norm, hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb,
            ← dist_eq_norm, dist_comm]
          exact mul_le_of_le_one_left dist_nonneg (by linarith)
        exact h1.trans (e.ell_le_two p hcov rfl)
      have hdist_0_v : dist 0 e.cMinus ≤ 5 := by
        rw [dist_comm]
        linarith [dist_triangle e.cMinus (framePt 0 eY eX s xL) 0, hdist_v_cross, hdist_cross_0]
      have hu_nn : 0 ≤ uReal p 0 e.cMinus := ENNReal.toReal_nonneg
      rw [abs_of_nonneg hu_nn]
      linarith [uReal_le hlf hcov hA hv_twice, hdist_0_v])
  simpa only [edgeFlux, B] using hbound.trans (by norm_num)

end FejesToth.RealCrossSection
