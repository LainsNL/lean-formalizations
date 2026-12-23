module

public import FejesToth.EdgeTypes
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-!
# FejesToth.EdgeMassBound

Two-axis scanline projection bound for the weighted Voronoi/Delaunay edge mass:
For any finite collection `E` of `VoronoiEdge (sites p)` with pairwise disjoint
open Voronoi segments, where every edge satisfies
`e.voronoiSeg ∩ closedBall z L ≠ ∅ ∨ e.dualSeg ∩ closedBall z L ≠ ∅` (`L ≥ 0`),
we prove:
```
∑ e ∈ E, e.a * e.ell ≤ 8 * (L + 2) * (L + 3)
```
via the coordinate-wise bounds
```
∑ e ∈ E, e.a * e.ell * (e.tau k) ^ 2 ≤ 4 * (L + 2) * (L + 3)   (k = 0, 1).
```
-/

namespace FejesToth

open scoped MeasureTheory

section Geometry

/-- If either `e*` or `e` meets `closedBall z L`, then the entire Voronoi segment `e*`
lies inside `closedBall z (L + 2)`. -/
theorem VoronoiEdge.voronoiSeg_subset_closedBall_add_two {ι : Type*} {p : ι → Plane}
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (e : VoronoiEdge (sites p)) {z : Plane} {L : ℝ}
    (htouch : (e.voronoiSeg ∩ Metric.closedBall z L).Nonempty ∨
              (e.dualSeg ∩ Metric.closedBall z L).Nonempty) :
    e.voronoiSeg ⊆ Metric.closedBall z (L + 2) := by
  intro v hv
  rw [Metric.mem_closedBall]
  rcases htouch with ⟨w, hw, hwz⟩ | ⟨u, hu, huz⟩
  · have hwz' : dist w z ≤ L := Metric.mem_closedBall.mp hwz
    have hvw : dist v w ≤ 2 := by
      have h1 : dist v w ≤ e.ell := by
        unfold VoronoiEdge.ell
        rcases hv with ⟨a₁, b₁, ha₁, hb₁, hab₁, rfl⟩
        rcases hw with ⟨a₂, b₂, ha₂, hb₂, hab₂, rfl⟩
        have hdiff : (a₁ • e.cMinus + b₁ • e.cPlus) - (a₂ • e.cMinus + b₂ • e.cPlus) =
            (b₁ - b₂) • (e.cPlus - e.cMinus) := by
          have ha1 : a₁ = 1 - b₁ := by linarith
          have ha2 : a₂ = 1 - b₂ := by linarith
          rw [ha1, ha2, sub_smul, sub_smul]
          simp only [one_smul]
          module
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm]
        have hbd : |b₁ - b₂| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        calc |b₁ - b₂| * dist e.cMinus e.cPlus
            ≤ 1 * dist e.cMinus e.cPlus := mul_le_mul_of_nonneg_right hbd dist_nonneg
          _ = dist e.cMinus e.cPlus := one_mul _
      exact h1.trans (e.ell_le_two p hcov rfl)
    linarith [dist_triangle v w z]
  · have huz' : dist u z ≤ L := Metric.mem_closedBall.mp huz
    have hvu : dist v u ≤ 1 := by
      rw [dist_comm]; exact e.dist_dual_voronoi_le_one p hcov rfl hu hv
    linarith [dist_triangle v u z]

/-- If either `e*` or `e` meets `closedBall z L`, then both Delaunay endpoints
`e.pSite` and `e.qSite` lie inside `closedBall z (L + 3)`. -/
theorem VoronoiEdge.sites_mem_closedBall_add_three {ι : Type*} {p : ι → Plane}
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (e : VoronoiEdge (sites p)) {z : Plane} {L : ℝ}
    (htouch : (e.voronoiSeg ∩ Metric.closedBall z L).Nonempty ∨
              (e.dualSeg ∩ Metric.closedBall z L).Nonempty) :
    e.pSite ∈ Metric.closedBall z (L + 3) ∧ e.qSite ∈ Metric.closedBall z (L + 3) := by
  have hc : dist e.cMinus z ≤ L + 2 :=
    Metric.mem_closedBall.mp
      (e.voronoiSeg_subset_closedBall_add_two hcov htouch (left_mem_segment ℝ _ _))
  obtain ⟨hp, hq⟩ := e.dist_le_one_of_mem_voronoiSeg p hcov rfl (left_mem_segment ℝ _ _)
  constructor
  · rw [Metric.mem_closedBall]
    rw [dist_comm] at hp
    linarith [dist_triangle e.pSite e.cMinus z]
  · rw [Metric.mem_closedBall]
    rw [dist_comm] at hq
    linarith [dist_triangle e.qSite e.cMinus z]

/-- Coordinate form of `|q_{1-k} - p_{1-k}| = a_e * |τ_k|`. -/
private lemma VoronoiEdge.abs_site_coord_sub {S : Set Plane} (e : VoronoiEdge S) (k : Fin 2) :
    |e.qSite (1 - k) - e.pSite (1 - k)| = e.a * |e.tau k| := by
  have hqp : e.qSite (1 - k) - e.pSite (1 - k) = e.a * e.normal (1 - k) := by
    have := congrArg (fun v : Plane => v (1 - k)) e.q_sub_p
    simpa [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using this
  rw [hqp, abs_mul, abs_of_pos e.a_pos]
  congr 1
  fin_cases k
  · simp [VoronoiEdge.normal, rot90]
  · simp [VoronoiEdge.normal, rot90, abs_neg]

/-- Coordinate form of `|cPlus_k - cMinus_k| = ℓ_e * |τ_k|`. -/
private lemma VoronoiEdge.abs_vertex_coord_sub {S : Set Plane} (e : VoronoiEdge S) (k : Fin 2) :
    |e.cPlus k - e.cMinus k| = e.ell * |e.tau k| := by
  have hcc : e.cPlus k - e.cMinus k = e.ell * e.tau k := by
    have := congrArg (fun v : Plane => v k) e.cPlus_sub_cMinus
    simpa [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using this
  rw [hcc, abs_mul, abs_of_pos e.ell_pos]

/-- Helper: `max u v - min u v = |v - u|`. -/
private lemma max_sub_min_eq_abs_sub (u v : ℝ) : max u v - min u v = |v - u| := by
  rcases le_total u v with h | h
  · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring

end Geometry

section Scanline

/-- If `v₁ ∈ V_{s₁}` and `v₂ ∈ V_{s₂}` share the same `k`-th coordinate, then
`(v₂ (1 - k) - v₁ (1 - k)) * (s₂ (1 - k) - s₁ (1 - k)) ≥ 0`. -/
theorem voronoi_scanline_monotonicity {S : Set Plane}
    {s₁ s₂ v₁ v₂ : Plane} (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S)
    (hv₁ : v₁ ∈ voronoiCell S s₁) (hv₂ : v₂ ∈ voronoiCell S s₂)
    (k : Fin 2) (hcoord : v₁ k = v₂ k) :
    0 ≤ (v₂ (1 - k) - v₁ (1 - k)) * (s₂ (1 - k) - s₁ (1 - k)) := by
  have h1 : dist v₁ s₁ ^ 2 ≤ dist v₁ s₂ ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (hv₁ s₂ hs₂) 2
  have h2 : dist v₂ s₂ ^ 2 ≤ dist v₂ s₁ ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (hv₂ s₁ hs₁) 2
  have hsum : dist v₁ s₁ ^ 2 + dist v₂ s₂ ^ 2 ≤ dist v₁ s₂ ^ 2 + dist v₂ s₁ ^ 2 :=
    add_le_add h1 h2
  have hsq : ∀ u w : Plane, dist u w ^ 2 = (u 0 - w 0) ^ 2 + (u 1 - w 1) ^ 2 := by
    intro u w
    rw [dist_eq_norm, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hsq v₁ s₁, hsq v₂ s₂, hsq v₁ s₂, hsq v₂ s₁] at hsum
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue] at hcoord ⊢
    change 0 ≤ (v₂ 1 - v₁ 1) * (s₂ 1 - s₁ 1)
    rw [hcoord] at hsum
    nlinarith
  · simp only [Fin.mk_one, sub_self, Fin.isValue] at hcoord ⊢
    change v₁ 1 = v₂ 1 at hcoord
    rw [hcoord] at hsum
    nlinarith

/-- If `y` lies strictly between `e.cMinus k` and `e.cPlus k`, then there exists a point
`v ∈ e.voronoiOpenSeg` with `v k = y`. -/
private lemma exists_mem_voronoiOpenSeg_coord_eq {S : Set Plane} (e : VoronoiEdge S)
    (k : Fin 2) {y : ℝ}
    (hy : y ∈ Set.Ioo (min (e.cMinus k) (e.cPlus k)) (max (e.cMinus k) (e.cPlus k))) :
    ∃ v ∈ e.voronoiOpenSeg, v k = y := by
  rcases lt_or_gt_of_ne (show e.cMinus k ≠ e.cPlus k by
      intro heq; rw [heq, min_self, max_self] at hy; exact absurd (hy.1.trans hy.2) (lt_irrefl _))
    with hlt | hgt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hy
    let t : ℝ := (y - e.cMinus k) / (e.cPlus k - e.cMinus k)
    have hpos : 0 < e.cPlus k - e.cMinus k := sub_pos.mpr hlt
    have ht0 : 0 < t := div_pos (sub_pos.mpr hy.1) hpos
    have ht1 : t < 1 := (div_lt_one hpos).mpr (by linarith [hy.2])
    refine ⟨(1 - t) • e.cMinus + t • e.cPlus, ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩, ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
    field_simp
    ring
  · rw [min_eq_right hgt.le, max_eq_left hgt.le] at hy
    let t : ℝ := (e.cMinus k - y) / (e.cMinus k - e.cPlus k)
    have hpos : 0 < e.cMinus k - e.cPlus k := sub_pos.mpr hgt
    have ht0 : 0 < t := div_pos (sub_pos.mpr hy.2) hpos
    have ht1 : t < 1 := (div_lt_one hpos).mpr (by linarith [hy.1])
    refine ⟨(1 - t) • e.cMinus + t • e.cPlus, ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩, ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
    field_simp
    ring

/-- For two edges with disjoint open Voronoi segments that are both active at coordinate value `y`
along axis `k`, their open site-projection intervals along axis `1 - k` are disjoint. -/
private lemma disjoint_site_Ioo_of_disjoint_openSeg {S : Set Plane}
    {e₁ e₂ : VoronoiEdge S} (hdisj : Disjoint e₁.voronoiOpenSeg e₂.voronoiOpenSeg)
    (k : Fin 2) {y : ℝ}
    (hy₁ : y ∈ Set.Ioo (min (e₁.cMinus k) (e₁.cPlus k)) (max (e₁.cMinus k) (e₁.cPlus k)))
    (hy₂ : y ∈ Set.Ioo (min (e₂.cMinus k) (e₂.cPlus k)) (max (e₂.cMinus k) (e₂.cPlus k))) :
    Disjoint
      (Set.Ioo (min (e₁.pSite (1 - k)) (e₁.qSite (1 - k)))
               (max (e₁.pSite (1 - k)) (e₁.qSite (1 - k))))
      (Set.Ioo (min (e₂.pSite (1 - k)) (e₂.qSite (1 - k)))
               (max (e₂.pSite (1 - k)) (e₂.qSite (1 - k)))) := by
  obtain ⟨v₁, hv₁_open, hv₁_k⟩ := exists_mem_voronoiOpenSeg_coord_eq e₁ k hy₁
  obtain ⟨v₂, hv₂_open, hv₂_k⟩ := exists_mem_voronoiOpenSeg_coord_eq e₂ k hy₂
  have hv_ne : v₁ ≠ v₂ := fun heq =>
    Set.disjoint_left.mp hdisj hv₁_open (heq ▸ hv₂_open)
  have hm_ne : v₁ (1 - k) ≠ v₂ (1 - k) := by
    intro heq
    apply hv_ne
    ext i
    fin_cases k <;> fin_cases i <;> simp_all
  have hv₁_seg : v₁ ∈ e₁.voronoiSeg := openSegment_subset_segment ℝ _ _ hv₁_open
  have hv₂_seg : v₂ ∈ e₂.voronoiSeg := openSegment_subset_segment ℝ _ _ hv₂_open
  obtain ⟨hv₁p, hv₁q⟩ := e₁.mem_voronoiCells_of_mem_seg hv₁_seg
  obtain ⟨hv₂p, hv₂q⟩ := e₂.mem_voronoiCells_of_mem_seg hv₂_seg
  have horder : ∀ s₁ ∈ ({e₁.pSite, e₁.qSite} : Set Plane),
      ∀ s₂ ∈ ({e₂.pSite, e₂.qSite} : Set Plane),
      (v₁ (1 - k) < v₂ (1 - k) → s₁ (1 - k) ≤ s₂ (1 - k)) ∧
      (v₂ (1 - k) < v₁ (1 - k) → s₂ (1 - k) ≤ s₁ (1 - k)) := by
    intro s₁ hs₁ s₂ hs₂
    have hs₁S : s₁ ∈ S := by rcases hs₁ with rfl | rfl; exact e₁.hpS; exact e₁.hqS
    have hs₂S : s₂ ∈ S := by rcases hs₂ with rfl | rfl; exact e₂.hpS; exact e₂.hqS
    have hv₁s : v₁ ∈ voronoiCell S s₁ := by rcases hs₁ with rfl | rfl; exact hv₁p; exact hv₁q
    have hv₂s : v₂ ∈ voronoiCell S s₂ := by rcases hs₂ with rfl | rfl; exact hv₂p; exact hv₂q
    have hmono := voronoi_scanline_monotonicity hs₁S hs₂S hv₁s hv₂s k (hv₁_k.trans hv₂_k.symm)
    constructor
    · intro hlt
      have hpos : 0 < v₂ (1 - k) - v₁ (1 - k) := sub_pos.mpr hlt
      nlinarith
    · intro hgt
      have hneg : v₂ (1 - k) - v₁ (1 - k) < 0 := sub_neg.mpr hgt
      nlinarith
  rcases lt_or_gt_of_ne hm_ne with hlt | hgt
  · have hle : max (e₁.pSite (1 - k)) (e₁.qSite (1 - k)) ≤
        min (e₂.pSite (1 - k)) (e₂.qSite (1 - k)) := by
      refine max_le ?_ ?_
      · exact le_min ((horder e₁.pSite (Or.inl rfl) e₂.pSite (Or.inl rfl)).1 hlt)
                     ((horder e₁.pSite (Or.inl rfl) e₂.qSite (Or.inr rfl)).1 hlt)
      · exact le_min ((horder e₁.qSite (Or.inr rfl) e₂.pSite (Or.inl rfl)).1 hlt)
                     ((horder e₁.qSite (Or.inr rfl) e₂.qSite (Or.inr rfl)).1 hlt)
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    linarith [hx₁.2, hx₂.1]
  · have hle : max (e₂.pSite (1 - k)) (e₂.qSite (1 - k)) ≤
        min (e₁.pSite (1 - k)) (e₁.qSite (1 - k)) := by
      refine max_le ?_ ?_
      · exact le_min ((horder e₁.pSite (Or.inl rfl) e₂.pSite (Or.inl rfl)).2 hgt)
                     ((horder e₁.qSite (Or.inr rfl) e₂.pSite (Or.inl rfl)).2 hgt)
      · exact le_min ((horder e₁.pSite (Or.inl rfl) e₂.qSite (Or.inr rfl)).2 hgt)
                     ((horder e₁.qSite (Or.inr rfl) e₂.qSite (Or.inr rfl)).2 hgt)
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    linarith [hx₁.1, hx₂.2]

/-- Slice sum bound at a fixed coordinate value `y` along axis `k`:
`∑_{e active at y} a_e * |τ_{e, k}| ≤ 2 * (L + 3)`. -/
theorem scanline_slice_sum_le {ι : Type*} {p : ι → Plane}
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {z : Plane} {L : ℝ} (hL : 0 ≤ L)
    (E : Finset (VoronoiEdge (sites p)))
    (hdisj : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → Disjoint e₁.voronoiOpenSeg e₂.voronoiOpenSeg)
    (htouch : ∀ e ∈ E,
      (e.voronoiSeg ∩ Metric.closedBall z L).Nonempty ∨
      (e.dualSeg ∩ Metric.closedBall z L).Nonempty)
    (k : Fin 2) (y : ℝ) :
    ∑ e ∈ E,
      Set.indicator (Set.Ioo (min (e.cMinus k) (e.cPlus k)) (max (e.cMinus k) (e.cPlus k)))
        (fun _ => e.a * |e.tau k|) y ≤ 2 * (L + 3) := by
  classical
  let Eact := E.filter (fun e =>
    y ∈ Set.Ioo (min (e.cMinus k) (e.cPlus k)) (max (e.cMinus k) (e.cPlus k)))
  have hsum_eq :
      ∑ e ∈ E,
        Set.indicator (Set.Ioo (min (e.cMinus k) (e.cPlus k)) (max (e.cMinus k) (e.cPlus k)))
          (fun _ => e.a * |e.tau k|) y =
      ∑ e ∈ Eact, e.a * |e.tau k| := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : y ∈ Set.Ioo (min (e.cMinus k) (e.cPlus k)) (max (e.cMinus k) (e.cPlus k))
    · simp [h]
    · simp [h]
  rw [hsum_eq]
  let I : VoronoiEdge (sites p) → Set ℝ := fun e =>
    Set.Ioo (min (e.pSite (1 - k)) (e.qSite (1 - k)))
            (max (e.pSite (1 - k)) (e.qSite (1 - k)))
  have hI_meas : ∀ e ∈ Eact, MeasurableSet (I e) := fun _ _ => measurableSet_Ioo
  have hI_disj : Set.PairwiseDisjoint (Eact : Set (VoronoiEdge (sites p))) I := by
    intro e₁ he₁ e₂ he₂ hne
    have he₁' := Finset.mem_filter.mp he₁
    have he₂' := Finset.mem_filter.mp he₂
    exact disjoint_site_Ioo_of_disjoint_openSeg (hdisj e₁ he₁'.1 e₂ he₂'.1 hne) k he₁'.2 he₂'.2
  have hI_sub : (⋃ e ∈ Eact, I e) ⊆ Set.Icc (z (1 - k) - (L + 3)) (z (1 - k) + (L + 3)) := by
    intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨e, he, hxe⟩
    have heE : e ∈ E := (Finset.mem_filter.mp he).1
    obtain ⟨hp, hq⟩ := e.sites_mem_closedBall_add_three hcov (htouch e heE)
    have hcoord_le : ∀ w : Plane, w ∈ Metric.closedBall z (L + 3) →
        z (1 - k) - (L + 3) ≤ w (1 - k) ∧ w (1 - k) ≤ z (1 - k) + (L + 3) := by
      intro w hw
      have h1 : |w (1 - k) - z (1 - k)| ≤ L + 3 :=
        calc |w (1 - k) - z (1 - k)|
            = ‖(w - z) (1 - k)‖ := by simp [Real.norm_eq_abs]
          _ ≤ ‖w - z‖ := PiLp.norm_apply_le (w - z) (1 - k)
          _ = dist w z := (dist_eq_norm _ _).symm
          _ ≤ L + 3 := Metric.mem_closedBall.mp hw
      have h2 := abs_le.mp h1
      constructor <;> linarith
    have hp' := hcoord_le e.pSite hp
    have hq' := hcoord_le e.qSite hq
    exact ⟨(le_min hp'.1 hq'.1).trans hxe.1.le, hxe.2.le.trans (max_le hp'.2 hq'.2)⟩
  have hvol :
      ∑ e ∈ Eact, ENNReal.ofReal (e.a * |e.tau k|) ≤ ENNReal.ofReal (2 * (L + 3)) := by
    have hlen : ∀ e : VoronoiEdge (sites p),
        MeasureTheory.volume (I e) = ENNReal.ofReal (e.a * |e.tau k|) := by
      intro e
      simp only [I, Real.volume_Ioo, max_sub_min_eq_abs_sub, e.abs_site_coord_sub k]
    calc ∑ e ∈ Eact, ENNReal.ofReal (e.a * |e.tau k|)
        = ∑ e ∈ Eact, MeasureTheory.volume (I e) :=
            Finset.sum_congr rfl fun e _ => (hlen e).symm
      _ = MeasureTheory.volume (⋃ e ∈ Eact, I e) :=
            (MeasureTheory.measure_biUnion_finset hI_disj hI_meas).symm
      _ ≤ MeasureTheory.volume (Set.Icc (z (1 - k) - (L + 3)) (z (1 - k) + (L + 3))) :=
            MeasureTheory.measure_mono hI_sub
      _ = ENNReal.ofReal (2 * (L + 3)) := by
            rw [Real.volume_Icc]; congr 1; ring
  have hsum_nn : 0 ≤ ∑ e ∈ Eact, e.a * |e.tau k| :=
    Finset.sum_nonneg fun e _ => mul_nonneg e.a_pos.le (abs_nonneg _)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ => mul_nonneg e.a_pos.le (abs_nonneg _))] at hvol
  exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hvol

/-- Coordinate-wise weighted edge mass bound obtained by integrating the scanline slice
bound over `[z k - (L + 2), z k + (L + 2)]`:
`∑ e ∈ E, e.a * e.ell * (e.tau k) ^ 2 ≤ 4 * (L + 2) * (L + 3)`. -/
theorem edgeMass_coord_bound {ι : Type*} {p : ι → Plane}
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {z : Plane} {L : ℝ} (hL : 0 ≤ L)
    (E : Finset (VoronoiEdge (sites p)))
    (hdisj : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → Disjoint e₁.voronoiOpenSeg e₂.voronoiOpenSeg)
    (htouch : ∀ e ∈ E,
      (e.voronoiSeg ∩ Metric.closedBall z L).Nonempty ∨
      (e.dualSeg ∩ Metric.closedBall z L).Nonempty)
    (k : Fin 2) :
    ∑ e ∈ E, e.a * e.ell * (e.tau k) ^ 2 ≤ 4 * (L + 2) * (L + 3) := by
  let lo : ℝ := z k - (L + 2)
  let hi : ℝ := z k + (L + 2)
  have hlohi : lo ≤ hi := by simp only [lo, hi]; linarith
  let f : VoronoiEdge (sites p) → ℝ → ℝ := fun e y =>
    Set.indicator (Set.Ioo (min (e.cMinus k) (e.cPlus k)) (max (e.cMinus k) (e.cPlus k)))
      (fun _ => e.a * |e.tau k|) y
  have hsub_interval : ∀ e ∈ E,
      Set.Ioo (min (e.cMinus k) (e.cPlus k)) (max (e.cMinus k) (e.cPlus k)) ⊆ Set.Ioc lo hi := by
    intro e he y hy
    have hball := e.voronoiSeg_subset_closedBall_add_two hcov (htouch e he)
    have hcoord_le : ∀ w : Plane, w ∈ Metric.closedBall z (L + 2) →
        lo ≤ w k ∧ w k ≤ hi := by
      intro w hw
      have h1 : |w k - z k| ≤ L + 2 :=
        calc |w k - z k|
            = ‖(w - z) k‖ := by simp [Real.norm_eq_abs]
          _ ≤ ‖w - z‖ := PiLp.norm_apply_le (w - z) k
          _ = dist w z := (dist_eq_norm _ _).symm
          _ ≤ L + 2 := Metric.mem_closedBall.mp hw
      have h2 := abs_le.mp h1
      constructor <;> simp only [lo, hi] <;> linarith
    have hm := hcoord_le e.cMinus (hball (left_mem_segment ℝ _ _))
    have hp := hcoord_le e.cPlus (hball (right_mem_segment ℝ _ _))
    exact ⟨lt_of_le_of_lt (le_min hm.1 hp.1) hy.1, hy.2.le.trans (max_le hm.2 hp.2)⟩
  have hf_int : ∀ e ∈ E, IntervalIntegrable (f e) MeasureTheory.volume lo hi := by
    intro e _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlohi]
    have hconst : MeasureTheory.IntegrableOn (fun _ : ℝ => e.a * |e.tau k|)
        (Set.Ioo (min (e.cMinus k) (e.cPlus k)) (max (e.cMinus k) (e.cPlus k))) := by
      exact MeasureTheory.integrableOn_const (hs := measure_Ioo_lt_top.ne)
    exact (hconst.integrable_indicator measurableSet_Ioo).integrableOn
  have hf_val : ∀ e ∈ E,
      ∫ y in lo..hi, f e y = e.a * e.ell * (e.tau k) ^ 2 := by
    intro e he
    rw [intervalIntegral.integral_of_le hlohi]
    have hmeas : MeasurableSet (Set.Ioo (min (e.cMinus k) (e.cPlus k)) (max (e.cMinus k) (e.cPlus k))) :=
      measurableSet_Ioo
    have hrestrict :
        ∫ y in Set.Ioc lo hi, f e y =
        ∫ _ in Set.Ioo (min (e.cMinus k) (e.cPlus k)) (max (e.cMinus k) (e.cPlus k)),
          e.a * |e.tau k| := by
      dsimp only [f]
      rw [MeasureTheory.integral_indicator hmeas,
          MeasureTheory.Measure.restrict_restrict hmeas,
          Set.inter_eq_left.mpr (hsub_interval e he)]
    rw [hrestrict, MeasureTheory.setIntegral_const, smul_eq_mul,
        MeasureTheory.measureReal_def, Real.volume_Ioo,
        max_sub_min_eq_abs_sub, e.abs_vertex_coord_sub k,
        ENNReal.toReal_ofReal (mul_nonneg e.ell_pos.le (abs_nonneg _))]
    have hsq : |e.tau k| * |e.tau k| = (e.tau k) ^ 2 := by
      rw [← sq, sq_abs]
    calc e.ell * |e.tau k| * (e.a * |e.tau k|)
        = e.a * e.ell * (|e.tau k| * |e.tau k|) := by ring
      _ = e.a * e.ell * (e.tau k) ^ 2 := by rw [hsq]
  have hf_intOn : ∀ e ∈ E, MeasureTheory.IntegrableOn (f e) (Set.Ioc lo hi) MeasureTheory.volume :=
    fun e he => (intervalIntegrable_iff_integrableOn_Ioc_of_le hlohi).mp (hf_int e he)
  have hsum_int_and_eq : ∀ (F : Finset (VoronoiEdge (sites p))),
      (∀ e ∈ F, MeasureTheory.IntegrableOn (f e) (Set.Ioc lo hi) MeasureTheory.volume) →
      MeasureTheory.IntegrableOn (fun y => ∑ e ∈ F, f e y) (Set.Ioc lo hi) MeasureTheory.volume ∧
      ∫ y in Set.Ioc lo hi, ∑ e ∈ F, f e y = ∑ e ∈ F, ∫ y in Set.Ioc lo hi, f e y := by
    intro F
    classical
    induction F using Finset.induction_on with
    | empty =>
      intro _
      simp
    | insert a s ha ih =>
      intro hF
      have ha_int := hF a (Finset.mem_insert_self a s)
      obtain ⟨hs_int, hs_eq⟩ := ih (fun e he => hF e (Finset.mem_insert_of_mem he))
      refine ⟨?_, ?_⟩
      · simp_rw [Finset.sum_insert ha]
        exact ha_int.add hs_int
      · simp_rw [Finset.sum_insert ha]
        rw [MeasureTheory.integral_add ha_int hs_int, hs_eq]
  obtain ⟨hsum_intOn, hsum_eq⟩ := hsum_int_and_eq E hf_intOn
  have hconst_intOn : MeasureTheory.IntegrableOn (fun _ : ℝ => 2 * (L + 3))
      (Set.Ioc lo hi) MeasureTheory.volume :=
    MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne)
  calc ∑ e ∈ E, e.a * e.ell * (e.tau k) ^ 2
      = ∑ e ∈ E, ∫ y in Set.Ioc lo hi, f e y := by
          refine Finset.sum_congr rfl fun e he => ?_
          rw [← intervalIntegral.integral_of_le hlohi]
          exact (hf_val e he).symm
    _ = ∫ y in Set.Ioc lo hi, ∑ e ∈ E, f e y := hsum_eq.symm
    _ ≤ ∫ _ in Set.Ioc lo hi, 2 * (L + 3) :=
          MeasureTheory.setIntegral_mono_on hsum_intOn hconst_intOn measurableSet_Ioc
            (fun y _ => scanline_slice_sum_le hcov hL E hdisj htouch k y)
    _ = (hi - lo) * (2 * (L + 3)) := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul,
              MeasureTheory.measureReal_def, Real.volume_Ioc,
              ENNReal.toReal_ofReal (sub_nonneg.mpr hlohi)]
    _ = 4 * (L + 2) * (L + 3) := by
          simp only [lo, hi]; ring

/-- Main local edge-mass bound theorem:
Two-axis scanline projection bound on the total weighted Voronoi/Delaunay edge mass
meeting `closedBall z L`:
```
∑ e ∈ E, e.a * e.ell ≤ 8 * (L + 2) * (L + 3).
``` -/
theorem edgeMass_bound {ι : Type*} {p : ι → Plane}
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {z : Plane} {L : ℝ} (hL : 0 ≤ L)
    (E : Finset (VoronoiEdge (sites p)))
    (hdisj : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → Disjoint e₁.voronoiOpenSeg e₂.voronoiOpenSeg)
    (htouch : ∀ e ∈ E,
      (e.voronoiSeg ∩ Metric.closedBall z L).Nonempty ∨
      (e.dualSeg ∩ Metric.closedBall z L).Nonempty) :
    ∑ e ∈ E, e.a * e.ell ≤ 8 * (L + 2) * (L + 3) := by
  have h0 := edgeMass_coord_bound hcov hL E hdisj htouch 0
  have h1 := edgeMass_coord_bound hcov hL E hdisj htouch 1
  have hnorm_sq : ∀ e : VoronoiEdge (sites p), (e.tau 0) ^ 2 + (e.tau 1) ^ 2 = 1 := by
    intro e
    have h := congrArg (fun x : ℝ => x ^ 2) e.norm_tau
    rw [one_pow, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  calc ∑ e ∈ E, e.a * e.ell
      = ∑ e ∈ E, (e.a * e.ell * (e.tau 0) ^ 2 + e.a * e.ell * (e.tau 1) ^ 2) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [← mul_add, hnorm_sq e, mul_one]
    _ = (∑ e ∈ E, e.a * e.ell * (e.tau 0) ^ 2) +
        (∑ e ∈ E, e.a * e.ell * (e.tau 1) ^ 2) :=
          Finset.sum_add_distrib
    _ ≤ 4 * (L + 2) * (L + 3) + 4 * (L + 2) * (L + 3) := add_le_add h0 h1
    _ = 8 * (L + 2) * (L + 3) := by ring

end Scanline

end FejesToth
