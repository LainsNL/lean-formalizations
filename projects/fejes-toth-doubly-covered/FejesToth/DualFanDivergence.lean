module

public import FejesToth.DualCovering
public import FejesToth.DualCellArea
public import FejesToth.TriangleDivergence
public import FejesToth.CubicEdgeIntegral
public import FejesToth.MainChain
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

/-!
# FejesToth.DualFanDivergence

Real unsorted fan decomposition of `realDualPolygon c`, radial flux cancellation,
the combined vector field `G_c = (E_c - 1/3) div A - A (c - z) + (φ / 6) H_c`,
its pointwise divergence and interface jump identities, and the global combined
divergence identity over `realVerticesInBall` with zero vertex atoms.

Built strictly on `DualCovering`, `DualCellArea`, `TriangleDivergence`,
`CubicEdgeIntegral`, `VertexConservation`, and `MainChain` — no cyclic sorting
of polygon vertices is required.
-/

namespace FejesToth.DualFanDivergence

open FejesToth FejesToth.TriangleDivergence FejesToth.DualCellArea
open FejesToth.CubicEdgeIntegral FejesToth.MainChain
open MeasureTheory Set

universe u

/-! ## 1. Unsorted Radial Flux Cancellation -/

/-- Convenience abbreviation for the linear equivalence `Plane ≃ₗ[ℝ] ℝ × ℝ`. -/
abbrev toP : Plane → ℝ × ℝ := planeEquivProd

lemma toP_add (x y : Plane) : toP (x + y) = toP x + toP y :=
  planeEquivProd.map_add x y

lemma toP_sub (x y : Plane) : toP (x - y) = toP x - toP y :=
  planeEquivProd.map_sub x y

lemma toP_smul (a : ℝ) (x : Plane) : toP (a • x) = a • toP x :=
  planeEquivProd.map_smul a x

/-- `toP` translates `cross2` to the 2D determinant of edge vectors. -/
lemma det2_toP_eq_cross2 (o r l : Plane) :
    det2 (toP o) (toP r) (toP l) = cross2 (r - o) (l - r) := by
  rw [det2_eq_edge_cross]
  simp only [toP, planeEquivProd, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    cross2, PiLp.sub_apply]

/-- `cross2 u (rot90 v) = inner ℝ u v`. -/
lemma cross2_rot90_right (u v : Plane) : cross2 u (rot90 v) = inner ℝ u v := by
  rw [cross2_eq_inner_rot90, inner_rot90_rot90]

/-- **Unsorted radial flux cancellation**: summing the two radial boundary fluxes
`o → outRight c e` and `outLeft c e → o` over all incident edges of a real vertex `c`
cancels identically via `real_incidentEdges_conservation_scalar`. -/
theorem radial_flux_sum_eq_zero {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {c : Plane} (hvert : IsRealVertex p hlf hcov c)
    (o : Plane) (F : ℝ × ℝ → ℝ × ℝ) :
    ∑ e ∈ incidentEdges p hlf hcov c,
      (edgeFlux F (toP o) (toP (outRight c e)) +
        edgeFlux F (toP (outLeft c e)) (toP o)) = 0 := by
  have hcons := real_incidentEdges_conservation_scalar p hlf hcov hvert
    (fun s => edgeFlux F (toP o) (toP s))
  have hrew : ∀ e ∈ incidentEdges p hlf hcov c,
      edgeFlux F (toP o) (toP (outRight c e)) +
        edgeFlux F (toP (outLeft c e)) (toP o) =
      -(outSign c e * (edgeFlux F (toP o) (toP e.qSite) -
        edgeFlux F (toP o) (toP e.pSite))) := by
    intro e _
    rw [edgeFlux_reverse F (toP o) (toP (outLeft c e))]
    rw [outSign_mul_diff c e (fun s => edgeFlux F (toP o) (toP s))]
    ring
  calc ∑ e ∈ incidentEdges p hlf hcov c,
          (edgeFlux F (toP o) (toP (outRight c e)) +
            edgeFlux F (toP (outLeft c e)) (toP o))
      = ∑ e ∈ incidentEdges p hlf hcov c,
          -(outSign c e * (edgeFlux F (toP o) (toP e.qSite) -
            edgeFlux F (toP o) (toP e.pSite))) := Finset.sum_congr rfl hrew
    _ = -(∑ e ∈ incidentEdges p hlf hcov c,
          outSign c e * (edgeFlux F (toP o) (toP e.qSite) -
            edgeFlux F (toP o) (toP e.pSite))) := Finset.sum_neg_distrib _
    _ = 0 := by rw [hcons, neg_zero]

/-! ## 2. Supporting Half-Space, Positive Orientation & Unsorted Fan Geometry -/

/-- Endpoint membership: both `outRight c e` and `outLeft c e` belong to `nearestSites c`. -/
lemma outRight_mem_nearestSites {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {c : Plane} {e : VoronoiEdge (sites p)}
    (he : e ∈ incidentEdges p hlf hcov c) :
    outRight c e ∈ nearestSites p hlf hcov c := by
  have hinc := (mem_incidentEdges_iff p hlf hcov c).mp he
  rw [mem_nearestSites]
  unfold outRight
  split_ifs with hm
  · exact ⟨e.hpS, by rw [← hm]; exact e.cMinus_mem_voronoiCell_p⟩
  · have hp : e.cPlus = c := hinc.resolve_left hm
    exact ⟨e.hqS, by rw [← hp]; exact e.cPlus_mem_voronoiCell_q⟩

lemma outLeft_mem_nearestSites {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {c : Plane} {e : VoronoiEdge (sites p)}
    (he : e ∈ incidentEdges p hlf hcov c) :
    outLeft c e ∈ nearestSites p hlf hcov c := by
  have hinc := (mem_incidentEdges_iff p hlf hcov c).mp he
  rw [mem_nearestSites]
  unfold outLeft
  split_ifs with hm
  · exact ⟨e.hqS, by rw [← hm]; exact e.cMinus_mem_voronoiCell_q⟩
  · have hp : e.cPlus = c := hinc.resolve_left hm
    exact ⟨e.hpS, by rw [← hp]; exact e.cPlus_mem_voronoiCell_p⟩

/-- Both `outRight c e` and `outLeft c e` have equal inner product with `outDir c e`. -/
lemma inner_outLeft_sub_outRight_outDir {S : Set Plane} (c : Plane) (e : VoronoiEdge S) :
    inner ℝ (outLeft c e - outRight c e) (outDir c e) = 0 := by
  rw [outLeft_sub_outRight, real_inner_smul_left, inner_self_rot90, mul_zero]

/-- Supporting half-space inequality for an incident Voronoi edge `e` at `c`:
every site `s ∈ nearestSites c` satisfies `inner ℝ (s - outRight c e) (outDir c e) ≤ 0`. -/
theorem nearestSites_halfspace_le {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {c : Plane} {e : VoronoiEdge (sites p)}
    (he : e ∈ incidentEdges p hlf hcov c)
    {s : Plane} (hs : s ∈ nearestSites p hlf hcov c) :
    inner ℝ (s - outRight c e) (outDir c e) ≤ 0 := by
  have hinc := (mem_incidentEdges_iff p hlf hcov c).mp he
  set y : Plane := c + e.ell • outDir c e
  have hy_seg : y ∈ e.voronoiSeg :=
    step_mem_voronoiSeg_of_incident hinc e.ell_pos.le le_rfl
  have hy_cell : y ∈ voronoiCell (sites p) (outRight c e) := by
    have ⟨hp_c, hq_c⟩ := e.mem_voronoiCells_of_mem_seg hy_seg
    unfold outRight; split_ifs <;> assumption
  have ⟨hs_site, hcs_cell⟩ := (mem_nearestSites p hlf hcov c).mp hs
  have hr_mem : outRight c e ∈ nearestSites p hlf hcov c := outRight_mem_nearestSites p hlf hcov he
  have ⟨hr_site, hcr_cell⟩ := (mem_nearestSites p hlf hcov c).mp hr_mem
  have hdist_c : dist c s = dist c (outRight c e) :=
    le_antisymm (hcs_cell _ hr_site) (hcr_cell _ hs_site)
  have hdist_y : dist y (outRight c e) ≤ dist y s := hy_cell s hs_site
  have hsq_c : ‖s - c‖ ^ 2 = ‖outRight c e - c‖ ^ 2 := by
    have := congrArg (fun t => t ^ 2) hdist_c
    simpa [dist_eq_norm, norm_sub_rev] using this
  have hsq_y : ‖outRight c e - y‖ ^ 2 ≤ ‖s - y‖ ^ 2 := by
    have : dist y (outRight c e) ^ 2 ≤ dist y s ^ 2 :=
      pow_le_pow_left₀ dist_nonneg hdist_y 2
    simpa [dist_eq_norm, norm_sub_rev] using this
  have hexp_r : ‖outRight c e - y‖ ^ 2 =
      ‖outRight c e - c‖ ^ 2 - 2 * e.ell * inner ℝ (outRight c e - c) (outDir c e) +
      e.ell ^ 2 * ‖outDir c e‖ ^ 2 := by
    have : outRight c e - y = (outRight c e - c) - e.ell • outDir c e := by
      dsimp [y]; abel
    rw [this, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos e.ell_pos]
    ring
  have hexp_s : ‖s - y‖ ^ 2 =
      ‖s - c‖ ^ 2 - 2 * e.ell * inner ℝ (s - c) (outDir c e) +
      e.ell ^ 2 * ‖outDir c e‖ ^ 2 := by
    have : s - y = (s - c) - e.ell • outDir c e := by
      dsimp [y]; abel
    rw [this, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos e.ell_pos]
    ring
  rw [hexp_r, hexp_s, hsq_c] at hsq_y
  have hlin : inner ℝ (s - c) (outDir c e) ≤ inner ℝ (outRight c e - c) (outDir c e) := by
    have h1 : 2 * e.ell * inner ℝ (s - c) (outDir c e) ≤
        2 * e.ell * inner ℝ (outRight c e - c) (outDir c e) := by linarith
    exact le_of_mul_le_mul_left h1 (mul_pos (by norm_num) e.ell_pos)
  have hsub : s - outRight c e = (s - c) - (outRight c e - c) := by abel
  rw [hsub, inner_sub_left]
  linarith

/-- Supporting half-space inequality extends linearly to the entire `realDualPolygon c`. -/
theorem dualPolygon_halfspace_le {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {c : Plane} {e : VoronoiEdge (sites p)}
    (he : e ∈ incidentEdges p hlf hcov c)
    {z : Plane} (hz : z ∈ realDualPolygon p hlf hcov c) :
    inner ℝ (z - outRight c e) (outDir c e) ≤ 0 := by
  let H : Set Plane := { w : Plane | inner ℝ (w - outRight c e) (outDir c e) ≤ 0 }
  have hconv : Convex ℝ H := by
    intro x hx y hy a b ha hb hab
    change inner ℝ (a • x + b • y - outRight c e) (outDir c e) ≤ 0
    have hrew : a • x + b • y - outRight c e =
        a • (x - outRight c e) + b • (y - outRight c e) := by
      have ha' : a = 1 - b := by linarith
      rw [ha']; module
    rw [hrew, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hx' : inner ℝ (x - outRight c e) (outDir c e) ≤ 0 := hx
    have hy' : inner ℝ (y - outRight c e) (outDir c e) ≤ 0 := hy
    linarith [mul_nonpos_of_nonneg_of_nonpos ha hx', mul_nonpos_of_nonneg_of_nonpos hb hy']
  have hsub : (nearestSites p hlf hcov c : Set Plane) ⊆ H :=
    fun s hs => nearestSites_halfspace_le p hlf hcov he hs
  exact convexHull_min hsub hconv hz

/-- Strict supporting half-space inequality for any strict interior point
`o ∈ interior (realDualPolygon c)`. -/
theorem interior_halfspace_lt {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {c : Plane} {e : VoronoiEdge (sites p)}
    (he : e ∈ incidentEdges p hlf hcov c)
    {o : Plane} (ho : o ∈ interior (realDualPolygon p hlf hcov c)) :
    inner ℝ (o - outRight c e) (outDir c e) < 0 := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at ho
  obtain ⟨ε, hε_pos, hball⟩ := ho
  set w : Plane := o + (ε / 2) • outDir c e
  have hw_ball : w ∈ Metric.ball o ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have : w - o = (ε / 2) • outDir c e := by dsimp [w]; abel
    rw [this, norm_smul, norm_outDir c e, mul_one, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    linarith
  have hw_le : inner ℝ (w - outRight c e) (outDir c e) ≤ 0 :=
    dualPolygon_halfspace_le p hlf hcov he (hball hw_ball)
  have hrew : w - outRight c e = (o - outRight c e) + (ε / 2) • outDir c e := by
    dsimp [w]; abel
  rw [hrew, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_outDir c e, one_pow, mul_one] at hw_le
  linarith

/-- Every fan triangle `(toP o, toP (outRight c e), toP (outLeft c e))` with interior apex `o`
is strictly positively oriented (`0 < det2`). -/
theorem fan_triangle_det_pos {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {c : Plane} {e : VoronoiEdge (sites p)}
    (he : e ∈ incidentEdges p hlf hcov c)
    {o : Plane} (ho : o ∈ interior (realDualPolygon p hlf hcov c)) :
    0 < det2 (toP o) (toP (outRight c e)) (toP (outLeft c e)) := by
  rw [det2_toP_eq_cross2, outLeft_sub_outRight, cross2_eq_inner_rot90]
  have hrot : inner ℝ (rot90 (outRight c e - o)) (e.a • rot90 (outDir c e)) =
      e.a * inner ℝ (outRight c e - o) (outDir c e) := by
    rw [real_inner_smul_right, inner_rot90_rot90]
  rw [hrot]
  have hneg : inner ℝ (o - outRight c e) (outDir c e) < 0 :=
    interior_halfspace_lt p hlf hcov he ho
  have hflip : inner ℝ (outRight c e - o) (outDir c e) =
      -inner ℝ (o - outRight c e) (outDir c e) := by
    rw [← inner_neg_left, neg_sub]
  rw [hflip]
  exact mul_pos e.a_pos (by linarith)

/-- Equality in the supporting half-space inequality on a dual edge implies membership
on the line through `outRight c e` and `outLeft c e`, hence for two distinct incident
edges `e₁ ≠ e₂` their open dual segments are disjoint. -/
lemma inner_eq_zero_iff_mem_edge_line {S : Set Plane} (c : Plane) (e : VoronoiEdge S)
    (w : Plane) :
    inner ℝ (w - outRight c e) (outDir c e) = 0 ↔
      ∃ t : ℝ, w = outRight c e + t • (outLeft c e - outRight c e) := by
  constructor
  · intro h0
    have hdec := plane_orthonormal_decomp (norm_outDir c e) (w - outRight c e)
    rw [real_inner_comm] at h0
    rw [h0, zero_smul, zero_add] at hdec
    refine ⟨inner ℝ (rot90 (outDir c e)) (w - outRight c e) / e.a, ?_⟩
    rw [outLeft_sub_outRight, smul_smul, div_mul_cancel₀ _ e.a_pos.ne']
    have : w - outRight c e = inner ℝ (rot90 (outDir c e)) (w - outRight c e) • rot90 (outDir c e) :=
      hdec
    rw [← this]; abel
  · rintro ⟨t, rfl⟩
    have : outRight c e + t • (outLeft c e - outRight c e) - outRight c e =
        t • (outLeft c e - outRight c e) := by abel
    rw [this, real_inner_smul_left, inner_outLeft_sub_outRight_outDir, mul_zero]

/-- On `realDualPolygon c`, equality in the supporting half-space of `e` forces the point
to lie on `segment ℝ (outRight c e) (outLeft c e)`. -/
lemma dual_edge_eq_zero_iff {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {c : Plane} {e : VoronoiEdge (sites p)}
    (he : e ∈ incidentEdges p hlf hcov c)
    {w : Plane} (hw : w ∈ realDualPolygon p hlf hcov c)
    (h0 : inner ℝ (w - outRight c e) (outDir c e) = 0) :
    w ∈ segment ℝ (outRight c e) (outLeft c e) := by
  -- Every site s ∈ nearestSites c \ {outRight c e, outLeft c e} has STRICT inequality < 0.
  obtain ⟨R_c, hR_pos, _, hsphere⟩ := nearestSites_subset_sphere p hlf hcov c
  have hR_eq : ∀ q ∈ nearestSites p hlf hcov c, ‖q - c‖ ^ 2 = R_c ^ 2 := by
    intro q hq
    have := hsphere hq
    rw [Metric.mem_sphere, dist_eq_norm] at this
    rw [this]
  have hstrict_site : ∀ s ∈ nearestSites p hlf hcov c,
      s ≠ outRight c e → s ≠ outLeft c e →
      inner ℝ (s - outRight c e) (outDir c e) < 0 := by
    intro s hs hsr hsl
    have hle := nearestSites_halfspace_le p hlf hcov he hs
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      obtain ⟨t, ht⟩ := (inner_eq_zero_iff_mem_edge_line c e s).mp heq
      have hr_mem := outRight_mem_nearestSites p hlf hcov he
      have hl_mem := outLeft_mem_nearestSites p hlf hcov he
      have hsr_sq := hR_eq s hs
      have hrr_sq := hR_eq (outRight c e) hr_mem
      have hlr_sq := hR_eq (outLeft c e) hl_mem
      -- Quadratic equation in t for intersection of circle and line through r, l
      set r := outRight c e
      set l := outLeft c e
      set d := l - r
      have hd_ne : d ≠ 0 := sub_ne_zero.mpr (outRight_ne_outLeft c e).symm
      have hhd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
      have h1 : ‖(r - c) + d‖ ^ 2 = R_c ^ 2 := by
        have : (r - c) + d = l - c := by dsimp [d]; abel
        rw [this, hlr_sq]
      rw [norm_add_sq_real, hrr_sq] at h1
      have h2in : 2 * inner ℝ (r - c) d = -‖d‖ ^ 2 := by linarith
      have h2 : ‖(r - c) + t • d‖ ^ 2 = R_c ^ 2 := by
        have : (r - c) + t • d = s - c := by rw [ht]; dsimp [d]; abel
        rw [this, hsr_sq]
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hrr_sq] at h2
      have hquad : (t * (t - 1)) * ‖d‖ ^ 2 = 0 := by
        have habs : |t| ^ 2 = t ^ 2 := sq_abs t
        rw [mul_pow, habs] at h2
        have ht_in : 2 * (t * inner ℝ (r - c) d) = t * (2 * inner ℝ (r - c) d) := by ring
        rw [ht_in, h2in] at h2
        linarith
      have hroots : t = 0 ∨ t = 1 := by
        have := mul_eq_zero.mp hquad |>.resolve_right hhd_pos.ne'
        rcases mul_eq_zero.mp this with h | h
        · exact Or.inl h
        · exact Or.inr (by linarith)
      rcases hroots with rfl | rfl
      · apply hsr; simpa [d] using ht
      · apply hsl; simpa [d] using ht
  -- On the convex hull of nearestSites c, any point achieving equality 0 lies in the convex hull
  -- of the subset {outRight c e, outLeft c e} = segment ℝ (outRight c e) (outLeft c e).
  rw [← convexHull_pair]
  have hmem : w ∈ convexHull ℝ (nearestSites p hlf hcov c : Set Plane) := hw
  rw [convexHull_eq] at hmem
  obtain ⟨ι', t', w', z', hwt_nn, hwt_sum, hz_mem, rfl⟩ := hmem
  have hsum_zero : ∑ i ∈ t', w' i * inner ℝ (z' i - outRight c e) (outDir c e) = 0 := by
    have hrew : (t'.centerMass w' z') - outRight c e =
        ∑ i ∈ t', w' i • (z' i - outRight c e) := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hwt_sum]
      calc (∑ i ∈ t', w' i • z' i) - outRight c e
          = (∑ i ∈ t', w' i • z' i) - (∑ i ∈ t', w' i) • outRight c e := by rw [hwt_sum, one_smul]
        _ = (∑ i ∈ t', w' i • z' i) - ∑ i ∈ t', w' i • outRight c e := by rw [Finset.sum_smul]
        _ = ∑ i ∈ t', (w' i • z' i - w' i • outRight c e) := by rw [Finset.sum_sub_distrib]
        _ = ∑ i ∈ t', w' i • (z' i - outRight c e) := by simp_rw [smul_sub]
    rw [hrew, sum_inner] at h0
    simpa [real_inner_smul_left] using h0
  have hterm_nonpos : ∀ i ∈ t', w' i * inner ℝ (z' i - outRight c e) (outDir c e) ≤ 0 :=
    fun i hi => mul_nonpos_of_nonneg_of_nonpos (hwt_nn i hi)
      (nearestSites_halfspace_le p hlf hcov he (hz_mem i hi))
  have hall_zero : ∀ i ∈ t', w' i * inner ℝ (z' i - outRight c e) (outDir c e) = 0 := by
    intro i hi
    have := Finset.sum_eq_zero_iff_of_nonpos hterm_nonpos |>.mp hsum_zero i hi
    exact this
  let t'' := t'.filter (fun i => w' i ≠ 0)
  have hsum_t'' : ∑ i ∈ t'', w' i = 1 := by
    rw [← hwt_sum]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hni
    simp only [Finset.mem_filter, hi, true_and, not_not] at hni
    exact hni
  have hcm_eq : t'.centerMass w' z' = t''.centerMass w' z' := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hwt_sum, Finset.centerMass_eq_of_sum_1 _ _ hsum_t'']
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hni
    simp only [Finset.mem_filter, hi, true_and, not_not] at hni
    simp [hni]
  rw [hcm_eq]
  refine Finset.centerMass_mem_convexHull t''
    (fun i hi => hwt_nn i (Finset.mem_of_mem_filter i hi))
    (by rw [hsum_t'']; norm_num)
    (fun i hi => ?_)
  have hwi_ne : w' i ≠ 0 := (Finset.mem_filter.mp hi).2
  have hzi_mem : z' i ∈ nearestSites p hlf hcov c :=
    hz_mem i (Finset.mem_of_mem_filter i hi)
  have hzi_zero : inner ℝ (z' i - outRight c e) (outDir c e) = 0 :=
    (mul_eq_zero.mp (hall_zero i (Finset.mem_of_mem_filter i hi))).resolve_left hwi_ne
  by_contra hnot
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
  linarith [hstrict_site (z' i) hzi_mem hnot.1 hnot.2]

/-- Two distinct incident edges have disjoint open dual segments. -/
lemma openSegment_disjoint_of_ne_incident {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {c : Plane} {e₁ e₂ : VoronoiEdge (sites p)}
    (he₁ : e₁ ∈ incidentEdges p hlf hcov c)
    (he₂ : e₂ ∈ incidentEdges p hlf hcov c)
    (hne : e₁ ≠ e₂) :
    Disjoint (openSegment ℝ (outRight c e₁) (outLeft c e₁))
      (openSegment ℝ (outRight c e₂) (outLeft c e₂)) := by
  rw [Set.disjoint_left]
  intro w hw₁ hw₂
  obtain ⟨a₁, b₁, ha₁, hb₁, hab₁, rfl⟩ := hw₁
  have hw₁_P : a₁ • outRight c e₁ + b₁ • outLeft c e₁ ∈ realDualPolygon p hlf hcov c :=
    (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (outRight_mem_nearestSites p hlf hcov he₁))
      (subset_convexHull ℝ _ (outLeft_mem_nearestSites p hlf hcov he₁))
      ⟨a₁, b₁, ha₁.le, hb₁.le, hab₁, rfl⟩
  have h0₂ : inner ℝ ((a₁ • outRight c e₁ + b₁ • outLeft c e₁) - outRight c e₂) (outDir c e₂) = 0 := by
    obtain ⟨a₂, b₂, _, _, hab₂, heq₂⟩ := hw₂
    rw [← heq₂]
    have hrew : a₂ • outRight c e₂ + b₂ • outLeft c e₂ - outRight c e₂ =
        b₂ • (outLeft c e₂ - outRight c e₂) := by
      have ha' : a₂ = 1 - b₂ := by linarith
      rw [ha']; module
    rw [hrew, real_inner_smul_left, inner_outLeft_sub_outRight_outDir, mul_zero]
  have hsum_zero : a₁ * inner ℝ (outRight c e₁ - outRight c e₂) (outDir c e₂) +
      b₁ * inner ℝ (outLeft c e₁ - outRight c e₂) (outDir c e₂) = 0 := by
    have hrew : a₁ • outRight c e₁ + b₁ • outLeft c e₁ - outRight c e₂ =
        a₁ • (outRight c e₁ - outRight c e₂) + b₁ • (outLeft c e₁ - outRight c e₂) := by
      have ha' : a₁ = 1 - b₁ := by linarith
      rw [ha']; module
    rw [hrew, inner_add_left, real_inner_smul_left, real_inner_smul_left] at h0₂
    exact h0₂
  have hr_le := nearestSites_halfspace_le p hlf hcov he₂ (outRight_mem_nearestSites p hlf hcov he₁)
  have hl_le := nearestSites_halfspace_le p hlf hcov he₂ (outLeft_mem_nearestSites p hlf hcov he₁)
  have hr_zero : inner ℝ (outRight c e₁ - outRight c e₂) (outDir c e₂) = 0 := by
    by_contra h
    have hlt : inner ℝ (outRight c e₁ - outRight c e₂) (outDir c e₂) < 0 := lt_of_le_of_ne hr_le h
    linarith [mul_neg_of_pos_of_neg ha₁ hlt, mul_nonpos_of_nonneg_of_nonpos hb₁.le hl_le]
  have hl_zero : inner ℝ (outLeft c e₁ - outRight c e₂) (outDir c e₂) = 0 := by
    by_contra h
    have hlt : inner ℝ (outLeft c e₁ - outRight c e₂) (outDir c e₂) < 0 := lt_of_le_of_ne hl_le h
    linarith [mul_neg_of_pos_of_neg hb₁ hlt, mul_nonpos_of_nonneg_of_nonpos ha₁.le hr_le]
  -- Both r₁ and l₁ lie on segment ℝ r₂ l₂, and all four are on the same circle, so {r₁, l₁} = {r₂, l₂}
  have hr_seg := dual_edge_eq_zero_iff p hlf hcov he₂
    (subset_convexHull ℝ _ (outRight_mem_nearestSites p hlf hcov he₁)) hr_zero
  have hl_seg := dual_edge_eq_zero_iff p hlf hcov he₂
    (subset_convexHull ℝ _ (outLeft_mem_nearestSites p hlf hcov he₁)) hl_zero
  have hmem_pair : ∀ s ∈ nearestSites p hlf hcov c,
      s ∈ segment ℝ (outRight c e₂) (outLeft c e₂) →
      s = outRight c e₂ ∨ s = outLeft c e₂ := by
    intro s hs hseg
    obtain ⟨R_c, _, _, hsphere⟩ := nearestSites_subset_sphere p hlf hcov c
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
    have hdist_eq : ∀ q ∈ nearestSites p hlf hcov c, ‖q - c‖ ^ 2 = R_c ^ 2 := by
      intro q hq
      have := hsphere hq; rw [Metric.mem_sphere, dist_eq_norm] at this; rw [this]
    have h1 := hdist_eq _ hs
    have h2 := hdist_eq _ (outRight_mem_nearestSites p hlf hcov he₂)
    have h3 := hdist_eq _ (outLeft_mem_nearestSites p hlf hcov he₂)
    have hd_pos : 0 < ‖outLeft c e₂ - outRight c e₂‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (outRight_ne_outLeft c e₂).symm))
    have hsub : a • outRight c e₂ + b • outLeft c e₂ - c =
        (outRight c e₂ - c) + b • (outLeft c e₂ - outRight c e₂) := by
      have ha' : a = 1 - b := by linarith
      rw [ha']; module
    have hsub1 : outLeft c e₂ - c =
        (outRight c e₂ - c) + (outLeft c e₂ - outRight c e₂) := by abel
    rw [hsub, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, h2] at h1
    rw [hsub1, norm_add_sq_real, h2] at h3
    have h2in : 2 * inner ℝ (outRight c e₂ - c) (outLeft c e₂ - outRight c e₂) =
        -‖outLeft c e₂ - outRight c e₂‖ ^ 2 := by linarith
    have hprod : b * (b - 1) * ‖outLeft c e₂ - outRight c e₂‖ ^ 2 = 0 := by
      have hbin : 2 * (b * inner ℝ (outRight c e₂ - c) (outLeft c e₂ - outRight c e₂)) =
          b * (2 * inner ℝ (outRight c e₂ - c) (outLeft c e₂ - outRight c e₂)) := by ring
      rw [hbin, h2in] at h1
      linarith
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hd_pos.ne') with hb0 | hb1
    · left; have : a = 1 := by linarith
      rw [this, hb0, one_smul, zero_smul, add_zero]
    · right; have hb' : b = 1 := by linarith
      have : a = 0 := by linarith
      rw [this, hb', zero_smul, one_smul, zero_add]
  have hr_pair := hmem_pair _ (outRight_mem_nearestSites p hlf hcov he₁) hr_seg
  have hl_pair := hmem_pair _ (outLeft_mem_nearestSites p hlf hcov he₁) hl_seg
  have hne₁ := outRight_ne_outLeft c e₁
  have hsym_eq : s(e₁.pSite, e₁.qSite) = s(e₂.pSite, e₂.qSite) := by
    have hpair_eq : (e₁.pSite = e₂.pSite ∧ e₁.qSite = e₂.qSite) ∨
        (e₁.pSite = e₂.qSite ∧ e₁.qSite = e₂.pSite) := by
      unfold outRight outLeft at hr_pair hl_pair hne₁
      by_cases h1 : e₁.cMinus = c <;> by_cases h2 : e₂.cMinus = c <;>
        simp only [h1, h2, ↓reduceIte] at hr_pair hl_pair hne₁ <;>
        rcases hr_pair with hr | hr <;> rcases hl_pair with hl | hl <;>
        first
        | exact Or.inl ⟨hr, hl⟩
        | exact Or.inr ⟨hr, hl⟩
        | exact Or.inl ⟨hl, hr⟩
        | exact Or.inr ⟨hl, hr⟩
        | exact (hne₁ (hr.trans hl.symm)).elim
    rcases hpair_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, h2]
    · simp [h1, h2, Sym2.eq_swap]
  exact hne (VoronoiEdge.eq_of_unordered_pair_eq hsym_eq)

/-- Open fan triangles with apex `o ∈ interior (realDualPolygon c)` are pairwise disjoint
for distinct incident edges `e₁ ≠ e₂`. -/
theorem openTriangle_disjoint_of_ne_incident {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {c : Plane} {o : Plane} (ho : o ∈ interior (realDualPolygon p hlf hcov c))
    {e₁ e₂ : VoronoiEdge (sites p)}
    (he₁ : e₁ ∈ incidentEdges p hlf hcov c)
    (he₂ : e₂ ∈ incidentEdges p hlf hcov c)
    (hne : e₁ ≠ e₂) :
    Disjoint (openTriangle (toP o) (toP (outRight c e₁)) (toP (outLeft c e₁)))
      (openTriangle (toP o) (toP (outRight c e₂)) (toP (outLeft c e₂))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨u₁, v₁⟩, ⟨⟨hu₁_pos, hu₁_lt⟩, ⟨hv₁_pos, hv₁_lt⟩⟩, hduf₁⟩
    ⟨⟨u₂, v₂⟩, ⟨⟨hu₂_pos, hu₂_lt⟩, ⟨hv₂_pos, hv₂_lt⟩⟩, hduf₂⟩
  -- Parameterize w_i = (1 - v_i) • r_i + v_i • l_i ∈ openSegment r_i l_i
  let w₁ : Plane := (1 - v₁) • outRight c e₁ + v₁ • outLeft c e₁
  let w₂ : Plane := (1 - v₂) • outRight c e₂ + v₂ • outLeft c e₂
  have hduf_eq : ∀ (r l : Plane) (u v : ℝ),
      duffy (toP o) (toP r) (toP l) u v =
        toP (o + u • (((1 - v) • r + v • l) - o)) := by
    intro r l u v
    simp only [duffy, toP_add, toP_sub, toP_smul]
    ext <;> simp <;> ring
  have hray : o + u₁ • (w₁ - o) = o + u₂ • (w₂ - o) := by
    apply planeEquivProd.injective
    change toP (o + u₁ • (w₁ - o)) = toP (o + u₂ • (w₂ - o))
    rw [← hduf_eq (outRight c e₁) (outLeft c e₁) u₁ v₁,
        ← hduf_eq (outRight c e₂) (outLeft c e₂) u₂ v₂]
    exact hduf₁.trans hduf₂.symm
  have hray' : u₁ • (w₁ - o) = u₂ • (w₂ - o) := add_left_cancel hray
  have hw₁_P : w₁ ∈ realDualPolygon p hlf hcov c :=
    (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (outRight_mem_nearestSites p hlf hcov he₁))
      (subset_convexHull ℝ _ (outLeft_mem_nearestSites p hlf hcov he₁))
      ⟨1 - v₁, v₁, by linarith, hv₁_pos.le, by ring, rfl⟩
  have hw₂_P : w₂ ∈ realDualPolygon p hlf hcov c :=
    (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (outRight_mem_nearestSites p hlf hcov he₂))
      (subset_convexHull ℝ _ (outLeft_mem_nearestSites p hlf hcov he₂))
      ⟨1 - v₂, v₂, by linarith, hv₂_pos.le, by ring, rfl⟩
  have hw₁_zero : inner ℝ (w₁ - outRight c e₁) (outDir c e₁) = 0 := by
    have : w₁ - outRight c e₁ = v₁ • (outLeft c e₁ - outRight c e₁) := by dsimp [w₁]; module
    rw [this, real_inner_smul_left, inner_outLeft_sub_outRight_outDir, mul_zero]
  have hw₂_zero : inner ℝ (w₂ - outRight c e₂) (outDir c e₂) = 0 := by
    have : w₂ - outRight c e₂ = v₂ • (outLeft c e₂ - outRight c e₂) := by dsimp [w₂]; module
    rw [this, real_inner_smul_left, inner_outLeft_sub_outRight_outDir, mul_zero]
  rcases lt_trichotomy u₁ u₂ with hlt | heq | hgt
  · have ht_pos : 0 < u₁ / u₂ := div_pos hu₁_pos hu₂_pos
    have ht_lt : u₁ / u₂ < 1 := (div_lt_one hu₂_pos).mpr hlt
    have hw₂_eq : w₂ = (1 - u₁ / u₂) • o + (u₁ / u₂) • w₁ := by
      have : w₂ - o = (u₁ / u₂) • (w₁ - o) := by
        have h := congrArg (fun x : Plane => u₂⁻¹ • x) hray'.symm
        simpa [smul_smul, hu₂_pos.ne', div_eq_inv_mul] using h
      rw [eq_add_of_sub_eq' this]; module
    have h1 := interior_halfspace_lt p hlf hcov he₂ ho
    have h2 := dualPolygon_halfspace_le p hlf hcov he₂ hw₁_P
    have : inner ℝ (w₂ - outRight c e₂) (outDir c e₂) < 0 := by
      have hrew : w₂ - outRight c e₂ =
          (1 - u₁ / u₂) • (o - outRight c e₂) + (u₁ / u₂) • (w₁ - outRight c e₂) := by
        rw [hw₂_eq]; module
      rw [hrew, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      linarith [mul_neg_of_pos_of_neg (by linarith : 0 < 1 - u₁ / u₂) h1,
        mul_nonpos_of_nonneg_of_nonpos ht_pos.le h2]
    linarith
  · rw [heq] at hray'
    have hw_eq : w₁ = w₂ := sub_left_injective (smul_right_injective Plane hu₂_pos.ne' hray')
    have hdisj := openSegment_disjoint_of_ne_incident p hlf hcov he₁ he₂ hne
    have hm₁ : w₁ ∈ openSegment ℝ (outRight c e₁) (outLeft c e₁) :=
      ⟨1 - v₁, v₁, by linarith, hv₁_pos, by ring, rfl⟩
    have hm₂ : w₂ ∈ openSegment ℝ (outRight c e₂) (outLeft c e₂) :=
      ⟨1 - v₂, v₂, by linarith, hv₂_pos, by ring, rfl⟩
    exact Set.disjoint_left.mp hdisj hm₁ (hw_eq ▸ hm₂)
  · have ht_pos : 0 < u₂ / u₁ := div_pos hu₂_pos hu₁_pos
    have ht_lt : u₂ / u₁ < 1 := (div_lt_one hu₁_pos).mpr hgt
    have hw₁_eq : w₁ = (1 - u₂ / u₁) • o + (u₂ / u₁) • w₂ := by
      have : w₁ - o = (u₂ / u₁) • (w₂ - o) := by
        have h := congrArg (fun x : Plane => u₁⁻¹ • x) hray'
        simpa [smul_smul, hu₁_pos.ne', div_eq_inv_mul] using h
      rw [eq_add_of_sub_eq' this]; module
    have h1 := interior_halfspace_lt p hlf hcov he₁ ho
    have h2 := dualPolygon_halfspace_le p hlf hcov he₁ hw₂_P
    have : inner ℝ (w₁ - outRight c e₁) (outDir c e₁) < 0 := by
      have hrew : w₁ - outRight c e₁ =
          (1 - u₂ / u₁) • (o - outRight c e₁) + (u₂ / u₁) • (w₂ - outRight c e₁) := by
        rw [hw₁_eq]; module
      rw [hrew, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      linarith [mul_neg_of_pos_of_neg (by linarith : 0 < 1 - u₂ / u₁) h1,
        mul_nonpos_of_nonneg_of_nonpos ht_pos.le h2]
    linarith

/-- Any line segment in `ℝ × ℝ` has zero 2D Lebesgue measure. -/
lemma volume_segment_eq_zero (a b : ℝ × ℝ) :
    volume (segment ℝ a b) = 0 := by
  let L : AffineSubspace ℝ (ℝ × ℝ) := affineSpan ℝ {a, b}
  have hsub : segment ℝ a b ⊆ (L : Set (ℝ × ℝ)) := by
    intro x hx
    exact L.convex.segment_subset
      (subset_affineSpan ℝ _ (by simp))
      (subset_affineSpan ℝ _ (by simp)) hx
  have hne : L ≠ ⊤ := by
    intro htop
    set d : ℝ × ℝ := b - a
    set n : ℝ × ℝ := if d = 0 then (1, 0) else (-d.2, d.1)
    have hn_ne : n ≠ 0 := by
      dsimp [n]
      split_ifs with h
      · intro h0; norm_num at h0
      · intro hn0
        apply h
        have h1 : -d.2 = 0 := congrArg Prod.fst hn0
        have h2 : d.1 = 0 := congrArg Prod.snd hn0
        exact Prod.ext h2 (neg_eq_zero.mp h1)
    have hperp : (b.1 - a.1) * n.1 + (b.2 - a.2) * n.2 = 0 := by
      dsimp [n, d]
      split_ifs with h
      · have h1 : b.1 - a.1 = 0 := congrArg Prod.fst h
        have h2 : b.2 - a.2 = 0 := congrArg Prod.snd h
        simp [h1, h2]
      · ring
    let K : AffineSubspace ℝ (ℝ × ℝ) :=
      { carrier := { x : ℝ × ℝ | (x.1 - a.1) * n.1 + (x.2 - a.2) * n.2 = 0 }
        smul_vsub_vadd_mem' := fun c x y z hx hy hz => by
          change ((c * (x.1 - y.1) + z.1) - a.1) * n.1 + ((c * (x.2 - y.2) + z.2) - a.2) * n.2 = 0
          change (x.1 - a.1) * n.1 + (x.2 - a.2) * n.2 = 0 at hx
          change (y.1 - a.1) * n.1 + (y.2 - a.2) * n.2 = 0 at hy
          change (z.1 - a.1) * n.1 + (z.2 - a.2) * n.2 = 0 at hz
          linear_combination c * hx - c * hy + hz }
    have hker : L ≤ K := affineSpan_le.mpr (by
      rintro x (hx | hx)
      · rw [hx]; change (a.1 - a.1) * n.1 + (a.2 - a.2) * n.2 = 0; ring
      · rw [hx]; change (b.1 - a.1) * n.1 + (b.2 - a.2) * n.2 = 0; exact hperp)
    have hmemK : a + n ∈ (K : Set (ℝ × ℝ)) := hker (by rw [htop]; trivial)
    change ((a.1 + n.1) - a.1) * n.1 + ((a.2 + n.2) - a.2) * n.2 = 0 at hmemK
    have hsq : n.1 ^ 2 + n.2 ^ 2 = 0 := by linarith
    have hn1 : n.1 = 0 := by nlinarith [sq_nonneg n.1, sq_nonneg n.2]
    have hn2 : n.2 = 0 := by nlinarith [sq_nonneg n.1, sq_nonneg n.2]
    exact hn_ne (Prod.ext hn1 hn2)
  exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume L hne)

/-- `closedTriangle v₀ v₁ v₂ \ openTriangle v₀ v₁ v₂` has zero 2D Lebesgue measure. -/
lemma volume_closedTriangle_diff_openTriangle (v₀ v₁ v₂ : ℝ × ℝ) :
    volume (closedTriangle v₀ v₁ v₂ \ openTriangle v₀ v₁ v₂) = 0 := by
  have hsub : closedTriangle v₀ v₁ v₂ \ openTriangle v₀ v₁ v₂ ⊆
      segment ℝ v₀ v₁ ∪ segment ℝ v₁ v₂ ∪ segment ℝ v₂ v₀ := by
    rintro z ⟨⟨u, ⟨hu0, hu1⟩, v, ⟨hv0, hv1⟩, rfl⟩, hnot⟩
    by_cases hu_eq0 : u = 0
    · left; left; rw [hu_eq0, duffy_zero_left]; exact left_mem_segment ℝ v₀ v₁
    · by_cases hv_eq0 : v = 0
      · left; left; rw [hv_eq0, duffy_zero_right]
        exact ⟨1 - u, u, by linarith, hu0, by ring, by ext <;> simp <;> ring⟩
      · by_cases hv_eq1 : v = 1
        · right; rw [hv_eq1, duffy_one_right]
          exact ⟨u, 1 - u, hu0, by linarith, by ring, by ext <;> simp <;> ring⟩
        · by_cases hu_eq1 : u = 1
          · left; right; rw [hu_eq1, duffy_one_left]
            exact ⟨1 - v, v, by linarith, hv0, by ring, by ext <;> simp <;> ring⟩
          · exfalso; apply hnot
            exact ⟨(u, v), ⟨⟨lt_of_le_of_ne hu0 (Ne.symm hu_eq0), lt_of_le_of_ne hu1 hu_eq1⟩,
              ⟨lt_of_le_of_ne hv0 (Ne.symm hv_eq0), lt_of_le_of_ne hv1 hv_eq1⟩⟩, rfl⟩
  refine measure_mono_null hsub (measure_union_null (measure_union_null ?_ ?_) ?_) <;>
    exact volume_segment_eq_zero _ _

/-- Ray-shooting cover: `toP '' realDualPolygon c` is contained in the union of closed fan
triangles `(toP o, toP (outRight c e), toP (outLeft c e))` over `e ∈ incidentEdges c`. -/
theorem realDualPolygon_subset_fan_closedTriangles {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {c : Plane} (hvert : IsRealVertex p hlf hcov c)
    {o : Plane} (ho : o ∈ interior (realDualPolygon p hlf hcov c)) :
    toP '' realDualPolygon p hlf hcov c ⊆
      ⋃ e ∈ incidentEdges p hlf hcov c,
        closedTriangle (toP o) (toP (outRight c e)) (toP (outLeft c e)) := by
  rintro _ ⟨z, hz_P, rfl⟩
  have hinc_ne : (incidentEdges p hlf hcov c).Nonempty := by
    obtain ⟨e, he⟩ := exists_incidentEdge_of_isRealVertex p hlf hcov hvert
    exact ⟨e, he⟩
  by_cases hzo : z = o
  · obtain ⟨e, he⟩ := hinc_ne
    refine Set.mem_biUnion he ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [hzo, duffy_zero_left]
  · -- Shoot ray t ↦ o + t • (z - o) and take maximum T ≥ 1 inside compact realDualPolygon c
    let Tset : Set ℝ := { t : ℝ | 1 ≤ t ∧ o + t • (z - o) ∈ realDualPolygon p hlf hcov c }
    have hT_ne : Tset.Nonempty := ⟨1, le_rfl, by simpa using hz_P⟩
    have hT_closed : IsClosed Tset :=
      isClosed_Ici.inter ((dualPolygon_isCompact p hlf hcov c).isClosed.preimage
        (continuous_const.add (continuous_id.smul continuous_const)))
    have hT_bdd : Bornology.IsBounded Tset := by
      have hsub_ball := realDualPolygon_subset_closedBall p hlf hcov c
      have hzo_pos : 0 < dist z o := dist_pos.mpr hzo
      refine (Metric.isBounded_Icc (0 : ℝ) (2 / dist z o)).subset ?_
      rintro t ⟨ht1, htP⟩
      refine ⟨by linarith, ?_⟩
      have hd1 : dist (o + t • (z - o)) c ≤ 1 := Metric.mem_closedBall.mp (hsub_ball htP)
      have hd2 : dist o c ≤ 1 := Metric.mem_closedBall.mp (hsub_ball (interior_subset ho))
      have hd3 : dist (o + t • (z - o)) o ≤ 2 := by
        have := dist_triangle (o + t • (z - o)) c o
        rw [dist_comm c o] at this
        linarith
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by linarith : 0 < t)] at hd3
      rw [le_div_iff₀ hzo_pos]
      simpa [dist_eq_norm] using hd3
    have hT_comp : IsCompact Tset := Metric.isCompact_of_isClosed_isBounded hT_closed hT_bdd
    obtain ⟨T, hT_mem, hT_max⟩ := hT_comp.exists_isMaxOn hT_ne continuous_id.continuousOn
    have hT1 : 1 ≤ T := hT_mem.1
    set w : Plane := o + T • (z - o)
    have hw_P : w ∈ realDualPolygon p hlf hcov c := hT_mem.2
    have hw_fr : w ∈ frontier (realDualPolygon p hlf hcov c) := by
      refine ⟨subset_closure hw_P, fun hw_int => ?_⟩
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hw_int
      obtain ⟨ε, hε_pos, hball⟩ := hw_int
      have hzo_pos : 0 < ‖z - o‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzo)
      set δ : ℝ := ε / (2 * ‖z - o‖)
      have hδ_pos : 0 < δ := by positivity
      have hw'_ball : o + (T + δ) • (z - o) ∈ Metric.ball w ε := by
        rw [Metric.mem_ball, dist_eq_norm]
        have : o + (T + δ) • (z - o) - w = δ • (z - o) := by dsimp [w]; module
        rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
        dsimp [δ]; field_simp; linarith
      have hle := hT_max ⟨by linarith, hball hw'_ball⟩
      change T + δ ≤ T at hle
      linarith
    have hseg_of_fr : ∃ e ∈ incidentEdges p hlf hcov c,
        w ∈ segment ℝ (outRight c e) (outLeft c e) := by
      rcases dualPolygon_frontier_subset_sites_or_edges p hlf hcov hvert hw_fr with hsite | ⟨e, he, hseg⟩
      · -- By surjectivity of outRight onto nearestSites c (extracted from VertexConservation)
        obtain ⟨e, he, hre⟩ : ∃ e ∈ incidentEdges p hlf hcov c, outRight c e = w := by
          -- Use vertex_site_exists_ray_min as in VertexConservation
          classical
          obtain ⟨R_c, hR_pos, _, hsphere⟩ := nearestSites_radius_pos p hlf hcov hvert
          let N := nearestSites p hlf hcov c
          have hcard : 3 ≤ (nearestSites p hlf hcov c).card := hvert
          have her_ne : (N.erase w).Nonempty := by
            have : 2 ≤ (N.erase w).card := by
              rw [Finset.card_erase_of_mem hsite]; omega
            exact Finset.card_pos.mp (by omega)
          obtain ⟨q_min, hq_min, hmin⟩ :=
            Finset.exists_min_image (N.erase w) (vertexSlope w c) her_ne
          obtain ⟨hqw, hqN⟩ := Finset.mem_erase.mp hq_min
          obtain ⟨y, hy_ne, hys, hyq⟩ :=
            vertex_site_exists_ray_min p hlf hcov hvert hR_pos hsphere hsite hq_min hmin
          obtain ⟨e, he, hsites⟩ :=
            incidentEdges_complete p hlf hcov hvert w hsite q_min hqN hqw.symm ⟨y, hy_ne, hys, hyq⟩
          refine ⟨e, he, ?_⟩
          by_contra hR
          have hpair : outLeft c e = w ∧ outRight c e = q_min := by
            unfold outRight at hR
            unfold outRight outLeft
            rcases hsites with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> by_cases hm : e.cMinus = c <;> simp_all
          have hmax_e := (outLeft_is_max_slope p hlf hcov hvert hsphere
            ((mem_incidentEdges_iff p hlf hcov c).mp he) (hpair.1.symm ▸ hsite)).2
          rw [hpair.1, hpair.2] at hmax_e
          have her2 : ((N.erase w).erase q_min).Nonempty := by
            have h1 : 2 ≤ (N.erase w).card := by rw [Finset.card_erase_of_mem hsite]; omega
            have h2 : 1 ≤ ((N.erase w).erase q_min).card := by rw [Finset.card_erase_of_mem hq_min]; omega
            exact Finset.card_pos.mp (by omega)
          obtain ⟨r, hr⟩ := her2
          obtain ⟨hrq, hr_er⟩ := Finset.mem_erase.mp hr
          have heq_sl : vertexSlope w c r = vertexSlope w c q_min :=
            le_antisymm (hmax_e r hr_er) (hmin r hr_er)
          exact hrq (vertex_slope_injective hR_pos (hsphere w hsite)
            (hsphere r (Finset.mem_erase.mp hr_er).2) (hsphere q_min hqN)
            (Finset.mem_erase.mp hr_er).1 hqw heq_sl)
        exact ⟨e, he, hre ▸ left_mem_segment ℝ _ _⟩
      · refine ⟨e, he, ?_⟩
        unfold outRight outLeft
        split_ifs
        · exact hseg
        · rwa [segment_symm]
    obtain ⟨e, he, hw_seg⟩ := hseg_of_fr
    obtain ⟨a, b, ha, hb, hab, hweq⟩ := hw_seg
    refine Set.mem_biUnion he ⟨1 / T, ⟨by positivity, (div_le_one (by linarith)).mpr hT1⟩,
      b, ⟨hb, by linarith⟩, ?_⟩
    have hz_eq : z = o + (1 / T) • (w - o) := by
      have hT_ne : T ≠ 0 := by linarith
      dsimp [w]
      rw [add_sub_cancel_left, smul_smul, one_div, inv_mul_cancel₀ hT_ne, one_smul, add_sub_cancel]
    have hduf : duffy (toP o) (toP (outRight c e)) (toP (outLeft c e)) (1 / T) b =
        toP (o + (1 / T) • (w - o)) := by
      rw [← hweq]
      have ha' : a = 1 - b := by linarith
      rw [ha']
      simp only [duffy, toP_add, toP_sub, toP_smul]
      ext <;> simp <;> ring
    rw [hduf, ← hz_eq]

/-- Every closed fan triangle `(toP o, toP (outRight c e), toP (outLeft c e))` lies inside
`toP '' realDualPolygon c`. -/
lemma fan_closedTriangle_subset_realDualPolygon {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {c : Plane} {o : Plane} (ho : o ∈ realDualPolygon p hlf hcov c)
    {e : VoronoiEdge (sites p)} (he : e ∈ incidentEdges p hlf hcov c) :
    closedTriangle (toP o) (toP (outRight c e)) (toP (outLeft c e)) ⊆
      toP '' realDualPolygon p hlf hcov c := by
  rintro _ ⟨u, ⟨hu0, hu1⟩, v, ⟨hv0, hv1⟩, rfl⟩
  let w : Plane := (1 - v) • outRight c e + v • outLeft c e
  have hw_P : w ∈ realDualPolygon p hlf hcov c :=
    (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (outRight_mem_nearestSites p hlf hcov he))
      (subset_convexHull ℝ _ (outLeft_mem_nearestSites p hlf hcov he))
      ⟨1 - v, v, by linarith, hv0, by ring, rfl⟩
  have hz_P : (1 - u) • o + u • w ∈ realDualPolygon p hlf hcov c :=
    (convex_convexHull ℝ _).segment_subset ho hw_P ⟨1 - u, u, by linarith, hu0, by ring, rfl⟩
  refine ⟨(1 - u) • o + u • w, hz_P, ?_⟩
  simp only [duffy, w, toP_add, toP_smul]
  ext <;> simp <;> ring

/-! ## 3. Unsorted Fan Area Divergence Theorem on `realDualPolygon c` -/

/-- Set-integral additivity over the unsorted fan decomposition of `realDualPolygon c`. -/
theorem setIntegral_realDualPolygon_eq_sum_openTriangles {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {c : Plane} (hvert : IsRealVertex p hlf hcov c)
    {o : Plane} (ho : o ∈ interior (realDualPolygon p hlf hcov c))
    (g : ℝ × ℝ → ℝ)
    (hg : ContinuousOn g (toP '' realDualPolygon p hlf hcov c)) :
    ∫ z in toP '' realDualPolygon p hlf hcov c, g z ∂volume =
      ∑ e ∈ incidentEdges p hlf hcov c,
        ∫ w in openTriangle (toP o) (toP (outRight c e)) (toP (outLeft c e)), g w ∂volume := by
  let E := incidentEdges p hlf hcov c
  let U : Set (ℝ × ℝ) := ⋃ e ∈ E, openTriangle (toP o) (toP (outRight c e)) (toP (outLeft c e))
  have hU_sub : U ⊆ toP '' realDualPolygon p hlf hcov c := by
    intro w hw
    obtain ⟨e, he, hw_open⟩ := Set.mem_iUnion₂.mp hw
    have hw_cl : w ∈ closedTriangle (toP o) (toP (outRight c e)) (toP (outLeft c e)) := by
      obtain ⟨⟨u, v⟩, ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩, rfl⟩ := hw_open
      exact ⟨u, ⟨hu0.le, hu1.le⟩, v, ⟨hv0.le, hv1.le⟩, rfl⟩
    exact fan_closedTriangle_subset_realDualPolygon p hlf hcov (interior_subset ho) he hw_cl
  have hdiff_null : volume ((toP '' realDualPolygon p hlf hcov c) \ U) = 0 := by
    have hsub : (toP '' realDualPolygon p hlf hcov c) \ U ⊆
        ⋃ e ∈ E, (closedTriangle (toP o) (toP (outRight c e)) (toP (outLeft c e)) \
          openTriangle (toP o) (toP (outRight c e)) (toP (outLeft c e))) := by
      rintro w ⟨hw_P, hw_notU⟩
      have hw_clU := realDualPolygon_subset_fan_closedTriangles p hlf hcov hvert ho hw_P
      obtain ⟨e, he, hw_cl⟩ := Set.mem_iUnion₂.mp hw_clU
      refine Set.mem_iUnion₂.mpr ⟨e, he, hw_cl, fun hw_op => hw_notU ?_⟩
      exact Set.mem_iUnion₂.mpr ⟨e, he, hw_op⟩
    refine measure_mono_null hsub ?_
    exact (measure_biUnion_null_iff (Finset.finite_toSet E).countable).mpr
      (fun e _ => volume_closedTriangle_diff_openTriangle _ _ _)
  have hae : toP '' realDualPolygon p hlf hcov c =ᵐ[volume] U := by
    rw [ae_eq_set]
    exact ⟨hdiff_null, by rw [Set.sdiff_eq_empty.mpr hU_sub, measure_empty]⟩
  rw [setIntegral_congr_set hae]
  have hmeas_tri : ∀ e ∈ E,
      MeasurableSet (openTriangle (toP o) (toP (outRight c e)) (toP (outLeft c e))) := by
    intro e he
    have hdet := fan_triangle_det_pos p hlf hcov he ho
    set v₀ := toP o
    set v₁ := toP (outRight c e)
    set v₂ := toP (outLeft c e)
    set D := det2 v₀ v₁ v₂
    have hD_pos : 0 < D := hdet
    -- Explicit barycentric coordinates:
    -- z = v₀ + u (v₁ - v₀) + (u v) (v₂ - v₁)
    --   = v₀ + a₁ (v₁ - v₀) + a₂ (v₂ - v₀)  with a₁ = u(1-v), a₂ = uv, u = a₁ + a₂, v = a₂ / u.
    -- So z ∈ openTriangle v₀ v₁ v₂ ↔ 0 < a₁ ∧ 0 < a₂ ∧ a₁ + a₂ < 1.
    let a₁ : ℝ × ℝ → ℝ := fun z =>
      ((z.1 - v₀.1) * (v₂.2 - v₀.2) - (z.2 - v₀.2) * (v₂.1 - v₀.1)) / D
    let a₂ : ℝ × ℝ → ℝ := fun z =>
      ((v₁.1 - v₀.1) * (z.2 - v₀.2) - (v₁.2 - v₀.2) * (z.1 - v₀.1)) / D
    have hopen_eq : openTriangle v₀ v₁ v₂ =
        { z : ℝ × ℝ | 0 < a₁ z ∧ 0 < a₂ z ∧ a₁ z + a₂ z < 1 } := by
      ext z
      constructor
      · rintro ⟨⟨u, v⟩, ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩, rfl⟩
        have ha1 : a₁ (duffy v₀ v₁ v₂ u v) = u * (1 - v) := by
          dsimp only [a₁]
          rw [div_eq_iff hD_pos.ne']
          dsimp [D, det2, duffy]
          ring
        have ha2 : a₂ (duffy v₀ v₁ v₂ u v) = u * v := by
          dsimp only [a₂]
          rw [div_eq_iff hD_pos.ne']
          dsimp [D, det2, duffy]
          ring
        change 0 < a₁ (duffy v₀ v₁ v₂ u v) ∧ 0 < a₂ (duffy v₀ v₁ v₂ u v) ∧
          a₁ (duffy v₀ v₁ v₂ u v) + a₂ (duffy v₀ v₁ v₂ u v) < 1
        rw [ha1, ha2]
        exact ⟨mul_pos hu0 (by linarith), mul_pos hu0 hv0, by linarith⟩
      · rintro ⟨h1, h2, h12⟩
        have hu_pos : 0 < a₁ z + a₂ z := by linarith
        refine ⟨(a₁ z + a₂ z, a₂ z / (a₁ z + a₂ z)),
          ⟨⟨hu_pos, h12⟩, ⟨div_pos h2 hu_pos, (div_lt_one hu_pos).mpr (by linarith)⟩⟩, ?_⟩
        dsimp [duffy]
        have hz1 : z.1 = v₀.1 + a₁ z * (v₁.1 - v₀.1) + a₂ z * (v₂.1 - v₀.1) := by
          have : (z.1 - (v₀.1 + a₁ z * (v₁.1 - v₀.1) + a₂ z * (v₂.1 - v₀.1))) * D = 0 := by
            dsimp only [a₁, a₂]
            field_simp [hD_pos.ne']
            dsimp [D, det2]
            ring
          linarith [mul_eq_zero.mp this |>.resolve_right hD_pos.ne']
        have hz2 : z.2 = v₀.2 + a₁ z * (v₁.2 - v₀.2) + a₂ z * (v₂.2 - v₀.2) := by
          have : (z.2 - (v₀.2 + a₁ z * (v₁.2 - v₀.2) + a₂ z * (v₂.2 - v₀.2))) * D = 0 := by
            dsimp only [a₁, a₂]
            field_simp [hD_pos.ne']
            dsimp [D, det2]
            ring
          linarith [mul_eq_zero.mp this |>.resolve_right hD_pos.ne']
        ext
        · change v₀.1 + (a₁ z + a₂ z) * (v₁.1 - v₀.1) +
            ((a₁ z + a₂ z) * (a₂ z / (a₁ z + a₂ z))) * (v₂.1 - v₁.1) = z.1
          rw [mul_div_cancel₀ _ hu_pos.ne', hz1]; ring
        · change v₀.2 + (a₁ z + a₂ z) * (v₁.2 - v₀.2) +
            ((a₁ z + a₂ z) * (a₂ z / (a₁ z + a₂ z))) * (v₂.2 - v₁.2) = z.2
          rw [mul_div_cancel₀ _ hu_pos.ne', hz2]; ring
    rw [hopen_eq]
    have hc1 : Continuous a₁ := by unfold a₁; fun_prop
    have hc2 : Continuous a₂ := by unfold a₂; fun_prop
    have hopen : IsOpen { z : ℝ × ℝ | 0 < a₁ z ∧ 0 < a₂ z ∧ a₁ z + a₂ z < 1 } :=
      (isOpen_lt (continuous_const (y := (0 : ℝ))) hc1).inter
        ((isOpen_lt (continuous_const (y := (0 : ℝ))) hc2).inter
          (isOpen_lt (hc1.add hc2) (continuous_const (y := (1 : ℝ)))))
    exact hopen.measurableSet
  have hcomp_P : IsCompact (toP '' realDualPolygon p hlf hcov c) :=
    (dualPolygon_isCompact p hlf hcov c).image (planeEquivProd.toContinuousLinearEquiv.continuous)
  have hint_tri : ∀ e ∈ E,
      IntegrableOn g (openTriangle (toP o) (toP (outRight c e)) (toP (outLeft c e))) volume :=
    fun e he => (hg.integrableOn_compact hcomp_P).mono_set
      (fun w hw => hU_sub (Set.mem_iUnion₂.mpr ⟨e, he, hw⟩))
  have hdisj : Set.Pairwise (E : Set (VoronoiEdge (sites p))) fun e₁ e₂ =>
      Disjoint (openTriangle (toP o) (toP (outRight c e₁)) (toP (outLeft c e₁)))
        (openTriangle (toP o) (toP (outRight c e₂)) (toP (outLeft c e₂))) :=
    fun e₁ he₁ e₂ he₂ hne => openTriangle_disjoint_of_ne_incident p hlf hcov ho he₁ he₂ hne
  exact integral_biUnion_finset E hmeas_tri hdisj hint_tri

/-- **Real Unsorted Fan Divergence Theorem on `realDualPolygon c`**:
for any real vertex `c` and any `C¹` vector field `F : ℝ × ℝ → ℝ × ℝ` on `toP '' realDualPolygon c`,
the 2D Lebesgue integral of `divOf dF` over `realDualPolygon c` equals the sum of outward
boundary fluxes over all incident dual edges `[outRight c e, outLeft c e]`. -/
theorem realDualPolygon_divergence_eq_boundary_flux {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {c : Plane} (hvert : IsRealVertex p hlf hcov c)
    (F : ℝ × ℝ → ℝ × ℝ) (dF : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ)
    (hdF : ∀ w ∈ toP '' realDualPolygon p hlf hcov c, HasFDerivAt F (dF w) w)
    (hcont : ContinuousOn dF (toP '' realDualPolygon p hlf hcov c)) :
    ∫ z in realDualPolygon p hlf hcov c, divOf dF (toP z) ∂volume =
      ∑ e ∈ incidentEdges p hlf hcov c,
        edgeFlux F (toP (outRight c e)) (toP (outLeft c e)) := by
  obtain ⟨o, ho_int, _⟩ := dualPolygon_interior_point p hlf hcov hvert
  -- Transfer integral from Plane to ℝ × ℝ via measurePreserving_planeMeasEquivProd
  have hdiv_cont : ContinuousOn (divOf dF) (toP '' realDualPolygon p hlf hcov c) := by
    unfold divOf
    have h1 : ContinuousOn (fun w => (dF w (1, 0)).1) (toP '' realDualPolygon p hlf hcov c) :=
      continuous_fst.comp_continuousOn
        ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) (1, 0)).continuous.comp_continuousOn hcont)
    have h2 : ContinuousOn (fun w => (dF w (0, 1)).2) (toP '' realDualPolygon p hlf hcov c) :=
      continuous_snd.comp_continuousOn
        ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) (0, 1)).continuous.comp_continuousOn hcont)
    exact h1.add h2
  have hplane_eq : ∫ z in realDualPolygon p hlf hcov c, divOf dF (toP z) ∂volume =
      ∫ w in toP '' realDualPolygon p hlf hcov c, divOf dF w ∂volume := by
    have hmp := measurePreserving_planeMeasEquivProd
    have heq_fn : (planeMeasEquivProd : Plane → ℝ × ℝ) = toP := by
      funext z; ext <;> rfl
    rw [← hmp.setIntegral_preimage_emb planeMeasEquivProd.measurableEmbedding (divOf dF)
      (toP '' realDualPolygon p hlf hcov c)]
    rw [heq_fn, Set.preimage_image_eq _ planeEquivProd.injective]
  rw [hplane_eq, setIntegral_realDualPolygon_eq_sum_openTriangles p hlf hcov hvert ho_int
    (divOf dF) hdiv_cont]
  have htri : ∀ e ∈ incidentEdges p hlf hcov c,
      ∫ w in openTriangle (toP o) (toP (outRight c e)) (toP (outLeft c e)), divOf dF w ∂volume =
        edgeFlux F (toP o) (toP (outRight c e)) +
          edgeFlux F (toP (outRight c e)) (toP (outLeft c e)) +
          edgeFlux F (toP (outLeft c e)) (toP o) := by
    intro e he
    have hsub := fan_closedTriangle_subset_realDualPolygon p hlf hcov (interior_subset ho_int) he
    exact triangle_area_divergence_eq_boundary_flux
      (toP o) (toP (outRight c e)) (toP (outLeft c e))
      (fan_triangle_det_pos p hlf hcov he ho_int)
      F dF (fun w hw => hdF w (hsub hw)) (hcont.mono hsub)
  rw [Finset.sum_congr rfl htri]
  have hsplit : ∑ e ∈ incidentEdges p hlf hcov c,
        (edgeFlux F (toP o) (toP (outRight c e)) +
          edgeFlux F (toP (outRight c e)) (toP (outLeft c e)) +
          edgeFlux F (toP (outLeft c e)) (toP o)) =
      (∑ e ∈ incidentEdges p hlf hcov c,
        edgeFlux F (toP (outRight c e)) (toP (outLeft c e))) +
      (∑ e ∈ incidentEdges p hlf hcov c,
        (edgeFlux F (toP o) (toP (outRight c e)) +
          edgeFlux F (toP (outLeft c e)) (toP o))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hsplit, radial_flux_sum_eq_zero p hlf hcov hvert o F, add_zero]

/-! ## 4. Combined Vector Field `G_c`, Divergence Identity & Interface Jump -/

/-- Symmetric 2×2 matrix representation for the test tensor `T` and cofactor `A = cof(T)`. -/
@[ext]
structure Sym2x2 where
  xx : ℝ
  xy : ℝ
  yy : ℝ

/-- Trace of a symmetric 2×2 matrix. -/
def Sym2x2.trace (M : Sym2x2) : ℝ := M.xx + M.yy

/-- Cofactor / adjugate of a symmetric 2×2 matrix:
`cof [[Txx, Txy], [Txy, Tyy]] = [[Tyy, -Txy], [-Txy, Txx]]`. -/
def Sym2x2.cofactor (T : Sym2x2) : Sym2x2 :=
  ⟨T.yy, -T.xy, T.xx⟩

lemma Sym2x2.trace_cofactor (T : Sym2x2) : T.cofactor.trace = T.trace := by
  simp [Sym2x2.cofactor, Sym2x2.trace, add_comm]

/-- Quadratic form `vᵀ M v`. -/
def Sym2x2.quad (M : Sym2x2) (v : ℝ × ℝ) : ℝ :=
  M.xx * v.1 ^ 2 + 2 * M.xy * v.1 * v.2 + M.yy * v.2 ^ 2

/-- Key cofactor identity: for any unit vector `τ = (τx, τy)` and `n = (-τy, τx)`,
`τᵀ cof(T) τ = nᵀ T n`. -/
lemma Sym2x2.cofactor_quad_tau_eq_normal_quad (T : Sym2x2) (τ : ℝ × ℝ) :
    T.cofactor.quad τ = T.quad (-τ.2, τ.1) := by
  simp [Sym2x2.cofactor, Sym2x2.quad]
  ring

/-- Matrix-vector product `M v`. -/
def Sym2x2.mulVec (M : Sym2x2) (v : ℝ × ℝ) : ℝ × ℝ :=
  (M.xx * v.1 + M.xy * v.2, M.xy * v.1 + M.yy * v.2)

/-- Local energy `E_c(z) = (R_c² - |z - c|²) / 2` in `ℝ × ℝ` coordinates. -/
noncomputable def energyAt (c : ℝ × ℝ) (R_c : ℝ) (z : ℝ × ℝ) : ℝ :=
  (R_c ^ 2 - ((z.1 - c.1) ^ 2 + (z.2 - c.2) ^ 2)) / 2

/-- Local cubic field `H_c(z) = E_c(z) (c - z) - (α β², β α²)` where `(α, β) = c - z`. -/
noncomputable def cubicFieldAt (c : ℝ × ℝ) (R_c : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  let α := c.1 - z.1
  let β := c.2 - z.2
  let E := energyAt c R_c z
  (E * α - α * β ^ 2, E * β - β * α ^ 2)

/-- The combined vector field on `realDualPolygon c`:
`G_c(z) = (E_c(z) - 1/3) div A(z) - A(z)(c - z) + (φ(z) / 6) H_c(z)`. -/
noncomputable def combinedField (c : ℝ × ℝ) (R_c : ℝ)
    (A : ℝ × ℝ → Sym2x2) (divA : ℝ × ℝ → ℝ × ℝ) (φ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  let E := energyAt c R_c z
  let Az := (A z).mulVec (c.1 - z.1, c.2 - z.2)
  let H := cubicFieldAt c R_c z
  ((E - 1 / 3) * (divA z).1 - Az.1 + φ z / 6 * H.1,
   (E - 1 / 3) * (divA z).2 - Az.2 + φ z / 6 * H.2)

/-- Pointwise combined divergence identity in partial-derivative form:
`div G_c = tr(T) + ((R_c² - 1) / 3) φ + (1 / 6) (H_c · ∇φ)`. -/
theorem combinedField_div_identity (c : ℝ × ℝ) (R_c : ℝ)
    (T : Sym2x2) (dA_xx_x dA_xy_y dA_xy_x dA_yy_y : ℝ)
    (divA : ℝ × ℝ) (ddivA_1_x ddivA_2_y : ℝ)
    (φ : ℝ) (dφ : ℝ × ℝ) (z : ℝ × ℝ)
    (hdiv1 : divA.1 = dA_xx_x + dA_xy_y)
    (hdiv2 : divA.2 = dA_xy_x + dA_yy_y)
    (hAxx : T.cofactor.xx = T.yy) (hAyy : T.cofactor.yy = T.xx) :
    let α := c.1 - z.1
    let β := c.2 - z.2
    let E := energyAt c R_c z
    let H := cubicFieldAt c R_c z
    -- ∂₁ G_c.1 + ∂₂ G_c.2 expanded via product rule
    (α * divA.1 + (E - 1 / 3) * ddivA_1_x -
        (dA_xx_x * α + dA_xy_x * β - T.cofactor.xx) +
        (dφ.1 / 6 * H.1 + φ / 6 * (-E + α ^ 2 + β ^ 2))) +
      (β * divA.2 + (E - 1 / 3) * ddivA_2_y -
        (dA_xy_y * α + dA_yy_y * β - T.cofactor.yy) +
        (dφ.2 / 6 * H.2 + φ / 6 * (-E + β ^ 2 + α ^ 2))) =
      T.trace + (R_c ^ 2 - 1) / 3 * φ +
        (H.1 * dφ.1 + H.2 * dφ.2) / 6 +
        (E - 1 / 3) * ((ddivA_1_x + ddivA_2_y) - φ) := by
  have _ := hAxx; have _ := hAyy
  dsimp only [energyAt, cubicFieldAt, Sym2x2.trace, Sym2x2.cofactor]
  rw [hdiv1, hdiv2]
  ring

/-- When `φ = ddivA_1_x + ddivA_2_y` (double divergence of `A = cof(T)`), the residual term
in `combinedField_div_identity` vanishes identically. -/
theorem combinedField_div_eq (c : ℝ × ℝ) (R_c : ℝ)
    (T : Sym2x2) (dA_xx_x dA_xy_y dA_xy_x dA_yy_y : ℝ)
    (divA : ℝ × ℝ) (ddivA_1_x ddivA_2_y : ℝ)
    (φ : ℝ) (dφ : ℝ × ℝ) (z : ℝ × ℝ)
    (hdiv1 : divA.1 = dA_xx_x + dA_xy_y)
    (hdiv2 : divA.2 = dA_xy_x + dA_yy_y)
    (hφ : φ = ddivA_1_x + ddivA_2_y) :
    let α := c.1 - z.1
    let β := c.2 - z.2
    let E := energyAt c R_c z
    let H := cubicFieldAt c R_c z
    (α * divA.1 + (E - 1 / 3) * ddivA_1_x -
        (dA_xx_x * α + dA_xy_x * β - T.cofactor.xx) +
        (dφ.1 / 6 * H.1 + φ / 6 * (-E + α ^ 2 + β ^ 2))) +
      (β * divA.2 + (E - 1 / 3) * ddivA_2_y -
        (dA_xy_y * α + dA_yy_y * β - T.cofactor.yy) +
        (dφ.2 / 6 * H.2 + φ / 6 * (-E + β ^ 2 + α ^ 2))) =
      T.trace + (R_c ^ 2 - 1) / 3 * φ +
        (H.1 * dφ.1 + H.2 * dφ.2) / 6 := by
  have h := combinedField_div_identity c R_c T dA_xx_x dA_xy_y dA_xy_x dA_yy_y
    divA ddivA_1_x ddivA_2_y φ dφ z hdiv1 hdiv2 rfl rfl
  dsimp only at h ⊢
  rw [hφ] at h ⊢
  linarith

/-- On any shared dual edge `e` connecting `cMinus` and `cPlus` with circumradii `R_m, R_p`
passing through `pSite` and `qSite`, `energyAt cMinus R_m z = energyAt cPlus R_p z` for all `z`
on the dual edge `segment ℝ pSite qSite`. -/
lemma energyAt_eq_on_dual_edge {S : Set Plane} (e : VoronoiEdge S)
    {R_m R_p : ℝ}
    (hm_p : dist e.cMinus e.pSite = R_m) (hm_q : dist e.cMinus e.qSite = R_m)
    (hp_p : dist e.cPlus e.pSite = R_p) (hp_q : dist e.cPlus e.qSite = R_p)
    {z : Plane} (hz : z ∈ e.dualSeg) :
    energyAt (toP e.cMinus) R_m (toP z) = energyAt (toP e.cPlus) R_p (toP z) := by
  have hsq_eq : ∀ (c : Plane) (R : ℝ), dist c e.pSite = R → dist c e.qSite = R →
      ∀ (a b : ℝ), a + b = 1 → z = a • e.pSite + b • e.qSite →
      energyAt (toP c) R (toP z) = (a * b * e.a ^ 2) / 2 := by
    intro c R hcp hcq a b hab hz_eq
    have hnorm : ‖z - c‖ ^ 2 = R ^ 2 - a * b * ‖e.qSite - e.pSite‖ ^ 2 := by
      have hp2 : ‖e.pSite - c‖ ^ 2 = R ^ 2 := by
        rw [← dist_eq_norm, dist_comm, hcp]
      have hq2 : ‖e.qSite - c‖ ^ 2 = R ^ 2 := by
        rw [← dist_eq_norm, dist_comm, hcq]
      have hrew : z - c = a • (e.pSite - c) + b • (e.qSite - c) := by
        calc z - c = (a • e.pSite + b • e.qSite) - (a + b) • c := by rw [hz_eq, hab, one_smul]
          _ = (a • e.pSite - a • c) + (b • e.qSite - b • c) := by rw [add_smul]; abel
          _ = a • (e.pSite - c) + b • (e.qSite - c) := by rw [smul_sub, smul_sub]
      have hid : ‖a • (e.pSite - c) + b • (e.qSite - c)‖ ^ 2 =
          a * ‖e.pSite - c‖ ^ 2 + b * ‖e.qSite - c‖ ^ 2 -
          a * b * ‖(e.qSite - c) - (e.pSite - c)‖ ^ 2 := by
        have h1 : ‖a • (e.pSite - c) + b • (e.qSite - c)‖ ^ 2 =
            a ^ 2 * ‖e.pSite - c‖ ^ 2 + 2 * a * b * inner ℝ (e.pSite - c) (e.qSite - c) +
            b ^ 2 * ‖e.qSite - c‖ ^ 2 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, sq_abs, sq_abs]
          ring
        have h2 : ‖(e.qSite - c) - (e.pSite - c)‖ ^ 2 =
            ‖e.qSite - c‖ ^ 2 - 2 * inner ℝ (e.pSite - c) (e.qSite - c) + ‖e.pSite - c‖ ^ 2 := by
          rw [norm_sub_sq_real, real_inner_comm (e.qSite - c) (e.pSite - c)]
        rw [h1, h2]
        have ha_b : a ^ 2 = a - a * b := by
          have ha' : a = 1 - b := by linarith
          rw [ha']; ring
        have hb_b : b ^ 2 = b - a * b := by
          have hb' : b = 1 - a := by linarith
          rw [hb']; ring
        rw [ha_b, hb_b]; ring
      rw [hrew, hid, hp2, hq2]
      have : (e.qSite - c) - (e.pSite - c) = e.qSite - e.pSite := by abel
      rw [this]; nlinarith
    have henergy_eq : energyAt (toP c) R (toP z) = (R ^ 2 - ‖z - c‖ ^ 2) / 2 := by
      unfold energyAt
      have := dist_sq_planeEquivProd z c
      rw [dist_eq_norm] at this
      have : ((toP z).1 - (toP c).1) ^ 2 + ((toP z).2 - (toP c).2) ^ 2 = ‖z - c‖ ^ 2 := by
        simpa [toP] using this.symm
      rw [this]
    rw [henergy_eq, hnorm]
    have ha_eq : ‖e.qSite - e.pSite‖ = e.a := by
      rw [VoronoiEdge.a, dist_comm, dist_eq_norm]
    rw [ha_eq]; ring
  obtain ⟨a, b, _, _, hab, hzeq⟩ := hz
  rw [hsq_eq e.cMinus R_m hm_p hm_q a b hab hzeq.symm,
      hsq_eq e.cPlus R_p hp_p hp_q a b hab hzeq.symm]

/-- **Interface jump identity** for `combinedField` across a real dual edge `e`:
when `E_{c_-}(z) = E_{c_+}(z)` and `c_+ - c_- = ℓ τ`, the tangential jump satisfies
`(G_{c_-} - G_{c_+}) · τ = ℓ · nᵀ T n - (φ / 6) · ((H_{c_+} - H_{c_-}) · τ)`. -/
theorem combinedField_interface_jump
    (cMinus cPlus : ℝ × ℝ) (R_m R_p : ℝ) (ℓ : ℝ) (τ : ℝ × ℝ)
    (hdiff : cPlus - cMinus = (ℓ * τ.1, ℓ * τ.2))
    (T : ℝ × ℝ → Sym2x2) (divA : ℝ × ℝ → ℝ × ℝ) (φ : ℝ × ℝ → ℝ) (z : ℝ × ℝ)
    (hE_eq : energyAt cMinus R_m z = energyAt cPlus R_p z) :
    let Gm := combinedField cMinus R_m (fun w => (T w).cofactor) divA φ z
    let Gp := combinedField cPlus R_p (fun w => (T w).cofactor) divA φ z
    let Hm := cubicFieldAt cMinus R_m z
    let Hp := cubicFieldAt cPlus R_p z
    (Gm.1 - Gp.1) * τ.1 + (Gm.2 - Gp.2) * τ.2 =
      ℓ * (T z).quad (-τ.2, τ.1) - (φ z / 6) * ((Hp.1 - Hm.1) * τ.1 + (Hp.2 - Hm.2) * τ.2) := by
  have h1 : cPlus.1 - cMinus.1 = ℓ * τ.1 := congrArg Prod.fst hdiff
  have h2 : cPlus.2 - cMinus.2 = ℓ * τ.2 := congrArg Prod.snd hdiff
  dsimp only [combinedField, Sym2x2.mulVec]
  rw [hE_eq, ← Sym2x2.cofactor_quad_tau_eq_normal_quad]
  dsimp only [Sym2x2.quad]
  have hsub1 : (cPlus.1 - z.1) - (cMinus.1 - z.1) = ℓ * τ.1 := by linarith
  have hsub2 : (cPlus.2 - z.2) - (cMinus.2 - z.2) = ℓ * τ.2 := by linarith
  calc ((energyAt cPlus R_p z - 1 / 3) * (divA z).1 -
          ((T z).cofactor.xx * (cMinus.1 - z.1) + (T z).cofactor.xy * (cMinus.2 - z.2)) +
          φ z / 6 * (cubicFieldAt cMinus R_m z).1 -
        ((energyAt cPlus R_p z - 1 / 3) * (divA z).1 -
          ((T z).cofactor.xx * (cPlus.1 - z.1) + (T z).cofactor.xy * (cPlus.2 - z.2)) +
          φ z / 6 * (cubicFieldAt cPlus R_p z).1)) * τ.1 +
      ((energyAt cPlus R_p z - 1 / 3) * (divA z).2 -
          ((T z).cofactor.xy * (cMinus.1 - z.1) + (T z).cofactor.yy * (cMinus.2 - z.2)) +
          φ z / 6 * (cubicFieldAt cMinus R_m z).2 -
        ((energyAt cPlus R_p z - 1 / 3) * (divA z).2 -
          ((T z).cofactor.xy * (cPlus.1 - z.1) + (T z).cofactor.yy * (cPlus.2 - z.2)) +
          φ z / 6 * (cubicFieldAt cPlus R_p z).2)) * τ.2
      = ((T z).cofactor.xx * ((cPlus.1 - z.1) - (cMinus.1 - z.1)) +
          (T z).cofactor.xy * ((cPlus.2 - z.2) - (cMinus.2 - z.2))) * τ.1 +
        ((T z).cofactor.xy * ((cPlus.1 - z.1) - (cMinus.1 - z.1)) +
          (T z).cofactor.yy * ((cPlus.2 - z.2) - (cMinus.2 - z.2))) * τ.2 -
        φ z / 6 * (((cubicFieldAt cPlus R_p z).1 - (cubicFieldAt cMinus R_m z).1) * τ.1 +
          ((cubicFieldAt cPlus R_p z).2 - (cubicFieldAt cMinus R_m z).2) * τ.2) := by ring
    _ = ((T z).cofactor.xx * (ℓ * τ.1) + (T z).cofactor.xy * (ℓ * τ.2)) * τ.1 +
        ((T z).cofactor.xy * (ℓ * τ.1) + (T z).cofactor.yy * (ℓ * τ.2)) * τ.2 -
        φ z / 6 * (((cubicFieldAt cPlus R_p z).1 - (cubicFieldAt cMinus R_m z).1) * τ.1 +
          ((cubicFieldAt cPlus R_p z).2 - (cubicFieldAt cMinus R_m z).2) * τ.2) := by
          rw [hsub1, hsub2]
    _ = ℓ * ((T z).cofactor.xx * τ.1 ^ 2 + 2 * (T z).cofactor.xy * τ.1 * τ.2 +
          (T z).cofactor.yy * τ.2 ^ 2) -
        φ z / 6 * (((cubicFieldAt cPlus R_p z).1 - (cubicFieldAt cMinus R_m z).1) * τ.1 +
          ((cubicFieldAt cPlus R_p z).2 - (cubicFieldAt cMinus R_m z).2) * τ.2) := by ring

/-- Exact pairing of opposite `edgeFlux` integrals of `G_{c_-}` and `G_{c_+}` along a dual edge
`e` into the edge-measure tensor pairing `e.ell * ∫ nᵀ T n` minus `(1/6) ∫ φ J_e`
(NO vertex atoms). -/
theorem edgeFlux_combined_pair {S : Set Plane} (e : VoronoiEdge S)
    {R_m R_p : ℝ}
    (hm_p : dist e.cMinus e.pSite = R_m) (hm_q : dist e.cMinus e.qSite = R_m)
    (hp_p : dist e.cPlus e.pSite = R_p) (hp_q : dist e.cPlus e.qSite = R_p)
    (T : ℝ × ℝ → Sym2x2) (divA : ℝ × ℝ → ℝ × ℝ) (φ : ℝ × ℝ → ℝ)
    (hIm : IntervalIntegrable
      (fun t =>
        (combinedField (toP e.cMinus) R_m (fun w => (T w).cofactor) divA φ
            (toP e.pSite + t • (toP e.qSite - toP e.pSite))).1 * ((toP e.qSite).2 - (toP e.pSite).2) -
        (combinedField (toP e.cMinus) R_m (fun w => (T w).cofactor) divA φ
            (toP e.pSite + t • (toP e.qSite - toP e.pSite))).2 * ((toP e.qSite).1 - (toP e.pSite).1))
      volume 0 1)
    (hIp : IntervalIntegrable
      (fun t =>
        (combinedField (toP e.cPlus) R_p (fun w => (T w).cofactor) divA φ
            (toP e.pSite + t • (toP e.qSite - toP e.pSite))).1 * ((toP e.qSite).2 - (toP e.pSite).2) -
        (combinedField (toP e.cPlus) R_p (fun w => (T w).cofactor) divA φ
            (toP e.pSite + t • (toP e.qSite - toP e.pSite))).2 * ((toP e.qSite).1 - (toP e.pSite).1))
      volume 0 1) :
    let Gm := combinedField (toP e.cMinus) R_m (fun w => (T w).cofactor) divA φ
    let Gp := combinedField (toP e.cPlus) R_p (fun w => (T w).cofactor) divA φ
    let Hm := cubicFieldAt (toP e.cMinus) R_m
    let Hp := cubicFieldAt (toP e.cPlus) R_p
    let γ : ℝ → ℝ × ℝ := fun t => toP e.pSite + t • (toP e.qSite - toP e.pSite)
    edgeFlux Gm (toP e.pSite) (toP e.qSite) + edgeFlux Gp (toP e.qSite) (toP e.pSite) =
      e.a * ∫ t in (0 : ℝ)..1,
        (e.ell * (T (γ t)).quad (toP e.normal) -
          (φ (γ t) / 6) * (((Hp (γ t)).1 - (Hm (γ t)).1) * (toP e.tau).1 +
            ((Hp (γ t)).2 - (Hm (γ t)).2) * (toP e.tau).2)) := by
  dsimp only
  rw [edgeFlux_pair_sub _ _ _ _ hIm hIp]
  unfold edgeFlux
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
  have hz_seg : e.pSite + t • (e.qSite - e.pSite) ∈ e.dualSeg :=
    ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, by
      ext i; simp; ring⟩
  have hγ_eq : toP e.pSite + t • (toP e.qSite - toP e.pSite) =
      toP (e.pSite + t • (e.qSite - e.pSite)) := by
    simp only [toP_add, toP_sub, toP_smul]
  have hE_eq : energyAt (toP e.cMinus) R_m (toP e.pSite + t • (toP e.qSite - toP e.pSite)) =
      energyAt (toP e.cPlus) R_p (toP e.pSite + t • (toP e.qSite - toP e.pSite)) := by
    rw [hγ_eq]
    exact energyAt_eq_on_dual_edge e hm_p hm_q hp_p hp_q hz_seg
  have hdiff : toP e.cPlus - toP e.cMinus = (e.ell * (toP e.tau).1, e.ell * (toP e.tau).2) := by
    rw [← toP_sub, e.cPlus_sub_cMinus, toP_smul]; rfl
  have hqp1 : (toP e.qSite).2 - (toP e.pSite).2 = e.a * (toP e.tau).1 := by
    have h := congrArg (fun v : Plane => v 1) e.q_sub_p
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      VoronoiEdge.normal, rot90_apply_one] at h
    exact h
  have hqp2 : -((toP e.qSite).1 - (toP e.pSite).1) = e.a * (toP e.tau).2 := by
    have h := congrArg (fun v : Plane => v 0) e.q_sub_p
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      VoronoiEdge.normal, rot90_apply_zero] at h
    change -(e.qSite.ofLp 0 - e.pSite.ofLp 0) = e.a * e.tau.ofLp 1
    linarith
  have hnorm_eq : (-(toP e.tau).2, (toP e.tau).1) = toP e.normal := by
    ext
    · change -e.tau.ofLp 1 = (rot90 e.tau).ofLp 0; rw [rot90_apply_zero]
    · change e.tau.ofLp 0 = (rot90 e.tau).ofLp 1; rw [rot90_apply_one]
  have hjump := combinedField_interface_jump (toP e.cMinus) (toP e.cPlus) R_m R_p e.ell
    (toP e.tau) hdiff T divA φ (toP e.pSite + t • (toP e.qSite - toP e.pSite)) hE_eq
  rw [hnorm_eq] at hjump
  set z := toP e.pSite + t • (toP e.qSite - toP e.pSite)
  set Gm := combinedField (toP e.cMinus) R_m (fun w => (T w).cofactor) divA φ z
  set Gp := combinedField (toP e.cPlus) R_p (fun w => (T w).cofactor) divA φ z
  calc (Gm - Gp).1 * ((toP e.qSite).2 - (toP e.pSite).2) -
        (Gm - Gp).2 * ((toP e.qSite).1 - (toP e.pSite).1)
      = (Gm.1 - Gp.1) * ((toP e.qSite).2 - (toP e.pSite).2) +
        (Gm.2 - Gp.2) * (-((toP e.qSite).1 - (toP e.pSite).1)) := by
          dsimp only [Prod.fst_sub, Prod.snd_sub]; ring
    _ = e.a * ((Gm.1 - Gp.1) * (toP e.tau).1 + (Gm.2 - Gp.2) * (toP e.tau).2) := by
          rw [hqp1, hqp2]; ring
    _ = _ := by rw [hjump]

/-! ## 5. Global Summation & Combined Divergence Identity -/

/-- Global double-counting / edge-pairing lemma for any family of vector fields `G c`
that vanish on the dual edges of any vertex outside `V := realVerticesInBall p hlf hcov z₀ (R + 1)`.
Summing outward boundary fluxes over all `c ∈ V` yields the exact paired jump sum over
`E := edgesTouchingBall p hlf hcov z₀ (R + 2)` (with ZERO vertex atoms). -/
theorem global_edge_flux_pairing {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (z₀ : Plane) (R : ℝ) (hR : 0 ≤ R)
    (G : Plane → ℝ × ℝ → ℝ × ℝ)
    (hsupp : ∀ c : Plane, c ∉ Metric.closedBall z₀ (R + 1) →
      ∀ e : VoronoiEdge (sites p), (e.cMinus = c ∨ e.cPlus = c) →
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          G c (toP e.pSite + t • (toP e.qSite - toP e.pSite)) = 0 ∧
          G e.cMinus (toP e.pSite + t • (toP e.qSite - toP e.pSite)) = 0 ∧
          G e.cPlus (toP e.pSite + t • (toP e.qSite - toP e.pSite)) = 0) :
    let V := realVerticesInBall p hlf hcov z₀ (R + 1) (by linarith)
    let E := edgesTouchingBall p hlf hcov z₀ (R + 2) (by linarith)
    ∑ c ∈ V, ∑ e ∈ incidentEdges p hlf hcov c,
        edgeFlux (G c) (toP (outRight c e)) (toP (outLeft c e)) =
      ∑ e ∈ E, (edgeFlux (G e.cMinus) (toP e.pSite) (toP e.qSite) +
        edgeFlux (G e.cPlus) (toP e.qSite) (toP e.pSite)) := by
  classical
  let V := realVerticesInBall p hlf hcov z₀ (R + 1) (by linarith)
  let E := edgesTouchingBall p hlf hcov z₀ (R + 2) (by linarith)
  -- Every incident edge of c ∈ V belongs to E
  have hinc_sub : ∀ c ∈ V, incidentEdges p hlf hcov c ⊆ E := by
    intro c hc e he
    have hc_ball : c ∈ Metric.closedBall z₀ (R + 1) := (Finset.mem_filter.mp hc).2
    have hinc := (mem_incidentEdges_iff p hlf hcov c).mp he
    rw [mem_edgesTouchingBall]
    left
    refine ⟨c, ?_, Metric.closedBall_subset_closedBall (by linarith) hc_ball⟩
    rcases hinc with hm | hp
    · rw [← hm]; exact left_mem_segment ℝ _ _
    · rw [← hp]; exact right_mem_segment ℝ _ _
  -- Rewrite each inner sum over all E with an indicator
  have hLHS : ∑ c ∈ V, ∑ e ∈ incidentEdges p hlf hcov c,
        edgeFlux (G c) (toP (outRight c e)) (toP (outLeft c e)) =
      ∑ e ∈ E, ∑ c ∈ V,
        ((if e.cMinus = c then edgeFlux (G e.cMinus) (toP e.pSite) (toP e.qSite) else 0) +
         (if e.cPlus = c then edgeFlux (G e.cPlus) (toP e.qSite) (toP e.pSite) else 0)) := by
    rw [Finset.sum_comm]
    have hstep : ∀ c ∈ V,
        ∑ e ∈ incidentEdges p hlf hcov c,
          edgeFlux (G c) (toP (outRight c e)) (toP (outLeft c e)) =
        ∑ e ∈ E,
          ((if e.cMinus = c then edgeFlux (G e.cMinus) (toP e.pSite) (toP e.qSite) else 0) +
           (if e.cPlus = c then edgeFlux (G e.cPlus) (toP e.qSite) (toP e.pSite) else 0)) := by
      intro c hc
      rw [← Finset.sum_subset (hinc_sub c hc)]
      · apply Finset.sum_congr rfl
        intro e he
        have hinc := (mem_incidentEdges_iff p hlf hcov c).mp he
        rcases hinc with hm | hp
        · have hne : e.cPlus ≠ c := fun hp => e.hc_ne (hm.trans hp.symm)
          simp [hm, hne, outRight, outLeft]
        · have hne : e.cMinus ≠ c := fun hm => e.hc_ne (hm.trans hp.symm)
          simp [hp, hne, outRight, outLeft]
      · intro e _ hnot
        have hnot_inc := mt (mem_incidentEdges_iff p hlf hcov c).mpr hnot
        push Not at hnot_inc
        simp [hnot_inc.1, hnot_inc.2]
    exact Finset.sum_congr rfl hstep
  dsimp only
  rw [hLHS]
  apply Finset.sum_congr rfl
  intro e he
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  have hzero_flux : ∀ F : ℝ × ℝ → ℝ × ℝ,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, F (toP e.pSite + t • (toP e.qSite - toP e.pSite)) = 0) →
      edgeFlux F (toP e.pSite) (toP e.qSite) = 0 := by
    intro F hF
    unfold edgeFlux
    have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        (F (toP e.pSite + t • (toP e.qSite - toP e.pSite))).1 *
            ((toP e.qSite).2 - (toP e.pSite).2) -
          (F (toP e.pSite + t • (toP e.qSite - toP e.pSite))).2 *
            ((toP e.qSite).1 - (toP e.pSite).1) = 0 := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      simp [hF t ht]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  have hzero_flux_rev : ∀ F : ℝ × ℝ → ℝ × ℝ,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, F (toP e.pSite + t • (toP e.qSite - toP e.pSite)) = 0) →
      edgeFlux F (toP e.qSite) (toP e.pSite) = 0 := by
    intro F hF
    rw [edgeFlux_reverse, hzero_flux F hF, neg_zero]
  have ⟨hm_real, hp_real⟩ := edgesTouchingBall_vertices_real p hlf hcov z₀ (R + 2) (by linarith) he
  have hterm1 : (if e.cMinus ∈ V then edgeFlux (G e.cMinus) (toP e.pSite) (toP e.qSite) else 0) =
      edgeFlux (G e.cMinus) (toP e.pSite) (toP e.qSite) := by
    split_ifs with hm
    · rfl
    · have hnot : e.cMinus ∉ Metric.closedBall z₀ (R + 1) :=
        fun hb => hm (mem_realVerticesInBall_of_isRealVertex p hlf hcov (by linarith) hb hm_real)
      exact (hzero_flux (G e.cMinus) fun t ht => (hsupp e.cMinus hnot e (Or.inl rfl) t ht).1).symm
  have hterm2 : (if e.cPlus ∈ V then edgeFlux (G e.cPlus) (toP e.qSite) (toP e.pSite) else 0) =
      edgeFlux (G e.cPlus) (toP e.qSite) (toP e.pSite) := by
    split_ifs with hp
    · rfl
    · have hnot : e.cPlus ∉ Metric.closedBall z₀ (R + 1) :=
        fun hb => hp (mem_realVerticesInBall_of_isRealVertex p hlf hcov (by linarith) hb hp_real)
      exact (hzero_flux_rev (G e.cPlus) fun t ht => (hsupp e.cPlus hnot e (Or.inr rfl) t ht).1).symm
  rw [hterm1, hterm2]

/-- **Global Combined Divergence Identity** over the real dual covering of `Plane`.
Given any real locally finite unit-disk cover `(p, hlf, hcov)` and a `C¹` combined vector field
family `G_c` with divergence `divG c z = tr(T z) + ((R_c² - 1)/3) φ z + (1/6) H_c(z) · ∇φ(z)`
supported inside `Metric.closedBall z₀ R`, the exact global identity holds with NO vertex atoms:
`∑_{e ∈ E} e.a * ∫_{0}^{1} (e.ell * nᵀ T n - (φ/6) (H_+ - H_-)·τ) dt`
`= ∑_{c ∈ V} ∫_{P_c} (tr(T) + ((R_c² - 1)/3) φ + (1/6) H_c · ∇φ) ∂volume`. -/
theorem global_combined_identity_12_20 {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (z₀ : Plane) (R : ℝ) (hR : 0 ≤ R)
    (T : ℝ × ℝ → Sym2x2) (divA : ℝ × ℝ → ℝ × ℝ) (φ : ℝ × ℝ → ℝ)
    (Rc : Plane → ℝ)
    (hRc : ∀ c : Plane, IsRealVertex p hlf hcov c →
      ∀ s ∈ nearestSites p hlf hcov c, dist c s = Rc c)
    (dG : Plane → ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ)
    (hdG : ∀ c ∈ realVerticesInBall p hlf hcov z₀ (R + 1) (by linarith),
      ∀ w ∈ toP '' realDualPolygon p hlf hcov c,
        HasFDerivAt (combinedField (toP c) (Rc c) (fun x => (T x).cofactor) divA φ) (dG c w) w)
    (hcont_dG : ∀ c ∈ realVerticesInBall p hlf hcov z₀ (R + 1) (by linarith),
      ContinuousOn (dG c) (toP '' realDualPolygon p hlf hcov c))
    (hsupp : ∀ c : Plane, c ∉ Metric.closedBall z₀ (R + 1) →
      ∀ e : VoronoiEdge (sites p), (e.cMinus = c ∨ e.cPlus = c) →
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          combinedField (toP c) (Rc c) (fun x => (T x).cofactor) divA φ
            (toP e.pSite + t • (toP e.qSite - toP e.pSite)) = 0 ∧
          combinedField (toP e.cMinus) (Rc e.cMinus) (fun x => (T x).cofactor) divA φ
            (toP e.pSite + t • (toP e.qSite - toP e.pSite)) = 0 ∧
          combinedField (toP e.cPlus) (Rc e.cPlus) (fun x => (T x).cofactor) divA φ
            (toP e.pSite + t • (toP e.qSite - toP e.pSite)) = 0) :
    let V := realVerticesInBall p hlf hcov z₀ (R + 1) (by linarith)
    let E := edgesTouchingBall p hlf hcov z₀ (R + 2) (by linarith)
    let γ : VoronoiEdge (sites p) → ℝ → ℝ × ℝ :=
      fun e t => toP e.pSite + t • (toP e.qSite - toP e.pSite)
    ∑ c ∈ V, ∫ z in realDualPolygon p hlf hcov c, divOf (dG c) (toP z) ∂volume =
      ∑ e ∈ E, e.a * ∫ t in (0 : ℝ)..1,
        (e.ell * (T (γ e t)).quad (toP e.normal) -
          (φ (γ e t) / 6) *
            (((cubicFieldAt (toP e.cPlus) (Rc e.cPlus) (γ e t)).1 -
                (cubicFieldAt (toP e.cMinus) (Rc e.cMinus) (γ e t)).1) * (toP e.tau).1 +
             ((cubicFieldAt (toP e.cPlus) (Rc e.cPlus) (γ e t)).2 -
                (cubicFieldAt (toP e.cMinus) (Rc e.cMinus) (γ e t)).2) * (toP e.tau).2)) := by
  let V := realVerticesInBall p hlf hcov z₀ (R + 1) (by linarith)
  let E := edgesTouchingBall p hlf hcov z₀ (R + 2) (by linarith)
  let G : Plane → ℝ × ℝ → ℝ × ℝ :=
    fun c => combinedField (toP c) (Rc c) (fun x => (T x).cofactor) divA φ
  have hcell : ∀ c ∈ V,
      ∫ z in realDualPolygon p hlf hcov c, divOf (dG c) (toP z) ∂volume =
        ∑ e ∈ incidentEdges p hlf hcov c,
          edgeFlux (G c) (toP (outRight c e)) (toP (outLeft c e)) :=
    fun c hc => realDualPolygon_divergence_eq_boundary_flux p hlf hcov
      (realVerticesInBall_isRealVertex p hlf hcov (by linarith) hc)
      (G c) (dG c) (hdG c hc) (hcont_dG c hc)
  dsimp only
  rw [Finset.sum_congr rfl hcell, global_edge_flux_pairing p hlf hcov z₀ R hR G hsupp]
  apply Finset.sum_congr rfl
  intro e he
  have ⟨hm_real, hp_real⟩ := edgesTouchingBall_vertices_real p hlf hcov z₀ (R + 2) (by linarith) he
  have hm_p : dist e.cMinus e.pSite = Rc e.cMinus :=
    hRc e.cMinus hm_real e.pSite
      ((mem_nearestSites p hlf hcov e.cMinus).mpr ⟨e.hpS, e.cMinus_mem_voronoiCell_p⟩)
  have hm_q : dist e.cMinus e.qSite = Rc e.cMinus :=
    hRc e.cMinus hm_real e.qSite
      ((mem_nearestSites p hlf hcov e.cMinus).mpr ⟨e.hqS, e.cMinus_mem_voronoiCell_q⟩)
  have hp_p : dist e.cPlus e.pSite = Rc e.cPlus :=
    hRc e.cPlus hp_real e.pSite
      ((mem_nearestSites p hlf hcov e.cPlus).mpr ⟨e.hpS, e.cPlus_mem_voronoiCell_p⟩)
  have hp_q : dist e.cPlus e.qSite = Rc e.cPlus :=
    hRc e.cPlus hp_real e.qSite
      ((mem_nearestSites p hlf hcov e.cPlus).mpr ⟨e.hqS, e.cPlus_mem_voronoiCell_q⟩)
  have hInt : ∀ (c : Plane), (e.cMinus = c ∨ e.cPlus = c) →
      IntervalIntegrable
        (fun t =>
          (G c (toP e.pSite + t • (toP e.qSite - toP e.pSite))).1 * ((toP e.qSite).2 - (toP e.pSite).2) -
          (G c (toP e.pSite + t • (toP e.qSite - toP e.pSite))).2 * ((toP e.qSite).1 - (toP e.pSite).1))
        volume 0 1 := by
    intro c hc_inc
    by_cases hcV : c ∈ V
    · have hcont_G : ContinuousOn (G c) (toP '' realDualPolygon p hlf hcov c) :=
        fun w hw => (hdG c hcV w hw).continuousAt.continuousWithinAt
      have hseg_sub : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          toP e.pSite + t • (toP e.qSite - toP e.pSite) ∈ toP '' realDualPolygon p hlf hcov c := by
        intro t ht
        refine ⟨e.pSite + t • (e.qSite - e.pSite), ?_, by simp only [toP_add, toP_sub, toP_smul]⟩
        have hp_mem : e.pSite ∈ realDualPolygon p hlf hcov c :=
          subset_convexHull ℝ _ ((mem_nearestSites p hlf hcov c).mpr
            ⟨e.hpS, by rcases hc_inc with rfl | rfl; exact e.cMinus_mem_voronoiCell_p; exact e.cPlus_mem_voronoiCell_p⟩)
        have hq_mem : e.qSite ∈ realDualPolygon p hlf hcov c :=
          subset_convexHull ℝ _ ((mem_nearestSites p hlf hcov c).mpr
            ⟨e.hqS, by rcases hc_inc with rfl | rfl; exact e.cMinus_mem_voronoiCell_q; exact e.cPlus_mem_voronoiCell_q⟩)
        exact (convex_convexHull ℝ _).segment_subset hp_mem hq_mem
          ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, by ext i; simp; ring⟩
      have hcont_t : ContinuousOn
          (fun t : ℝ => G c (toP e.pSite + t • (toP e.qSite - toP e.pSite)))
          (Set.uIcc (0 : ℝ) 1) := by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact hcont_G.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn hseg_sub
      exact ((continuous_fst.comp_continuousOn hcont_t).mul continuousOn_const |>.sub
        ((continuous_snd.comp_continuousOn hcont_t).mul continuousOn_const)).intervalIntegrable
    · have hc_out : c ∉ Metric.closedBall z₀ (R + 1) := by
        intro hcb
        apply hcV
        have hcr : IsRealVertex p hlf hcov c := by
          rcases hc_inc with rfl | rfl; exact hm_real; exact hp_real
        exact mem_realVerticesInBall_of_isRealVertex p hlf hcov (by linarith) hcb hcr
      have hzero : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          (G c (toP e.pSite + t • (toP e.qSite - toP e.pSite))).1 * ((toP e.qSite).2 - (toP e.pSite).2) -
          (G c (toP e.pSite + t • (toP e.qSite - toP e.pSite))).2 * ((toP e.qSite).1 - (toP e.pSite).1) = 0 := by
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        have h0 := (hsupp c hc_out e hc_inc t ht).1
        dsimp only [G]; rw [h0]; simp
      exact intervalIntegrable_const.congr (fun t ht => (hzero t (Set.uIoc_subset_uIcc ht)).symm)
  exact edgeFlux_combined_pair e hm_p hm_q hp_p hp_q T divA φ
    (hInt e.cMinus (Or.inl rfl)) (hInt e.cPlus (Or.inr rfl))

end FejesToth.DualFanDivergence
