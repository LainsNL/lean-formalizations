module

public import FejesToth.VoronoiEdges
public import FejesToth.EdgeMassBound
public import FejesToth.LocalLemmaCore

@[expose] public section

/-!
# FejesToth.ScanlineCrossings

Shared scanline geometry, general-position line selection, and interval-coverage
theorems for arbitrary orthonormal frames `(o, e₁, e₂)` on a locally finite unit-disk
covering `p : ι → Plane`.

Contents:
1. Orthonormal frame helper `framePt o e₁ e₂ s t := o + s • e₁ + t • e₂` and `IsOrthoFrame`.
2. General-position line selection:
   - `IsGeneralPosLine` (avoids all edge endpoints of `edgesTouchingBall` and all
     singleton cell intersections of pairs in `activeSitesInBall z (R + 2)`).
   - `exists_generalPos_t_in_Ioo` (with arbitrary finite `avoid : Finset ℝ`).
   - `generalPosLine_edge_transverse` and `generalPosLine_edge_unique_s`.
   - `exists_generalPos_weighted_t_in_Ioo` (finite-partition pigeonhole, no measure theory).
3. Arbitrary site-function threshold covering (no sorting of crossings needed):
   - `crossingEdges`, `mem_crossingEdges`.
   - `threshold_crossing_of_generalPos`.
   - `abs_sub_le_sum_crossing` and `span_le_sum_crossing`.
4. Monotone projection disjointness & exact sum:
   - `voronoi_frame_monotonicity`.
   - `crossing_Ioc_pairwiseDisjoint_of_monotone`.
   - `sum_crossing_eq_sub_of_monotone`.
-/

namespace FejesToth

universe u

/-! ### Section 1: Orthonormal Frame Helpers -/

-- `framePt` is imported from `FejesToth.LocalLemmaCore`.

/-- `e₁, e₂` form an orthonormal basis of `Plane`. -/
structure IsOrthoFrame (e₁ e₂ : Plane) : Prop where
  norm_e₁ : ‖e₁‖ = 1
  norm_e₂ : ‖e₂‖ = 1
  orth : inner ℝ e₁ e₂ = 0

namespace IsOrthoFrame

variable {e₁ e₂ : Plane}

lemma inner_e₁_e₁ (hf : IsOrthoFrame e₁ e₂) : inner ℝ e₁ e₁ = 1 := by
  rw [real_inner_self_eq_norm_sq, hf.norm_e₁, one_pow]

lemma inner_e₂_e₂ (hf : IsOrthoFrame e₁ e₂) : inner ℝ e₂ e₂ = 1 := by
  rw [real_inner_self_eq_norm_sq, hf.norm_e₂, one_pow]

lemma inner_e₂_e₁ (hf : IsOrthoFrame e₁ e₂) : inner ℝ e₂ e₁ = 0 := by
  rw [real_inner_comm, hf.orth]

lemma inner_framePt_sub_e₁ (hf : IsOrthoFrame e₁ e₂) (o : Plane) (s t : ℝ) :
    inner ℝ (framePt o e₁ e₂ s t - o) e₁ = s := by
  have hsub : framePt o e₁ e₂ s t - o = s • e₁ + t • e₂ := by
    unfold framePt; abel
  rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      hf.inner_e₁_e₁, hf.inner_e₂_e₁]
  ring

lemma inner_framePt_sub_e₂ (hf : IsOrthoFrame e₁ e₂) (o : Plane) (s t : ℝ) :
    inner ℝ (framePt o e₁ e₂ s t - o) e₂ = t := by
  have hsub : framePt o e₁ e₂ s t - o = s • e₁ + t • e₂ := by
    unfold framePt; abel
  rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      hf.orth, hf.inner_e₂_e₂]
  ring

lemma dist_sq_eq (hf : IsOrthoFrame e₁ e₂) (o : Plane) (s₁ t₁ s₂ t₂ : ℝ) :
    dist (framePt o e₁ e₂ s₁ t₁) (framePt o e₁ e₂ s₂ t₂) ^ 2 =
      (s₁ - s₂) ^ 2 + (t₁ - t₂) ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq]
  have hsub : framePt o e₁ e₂ s₁ t₁ - framePt o e₁ e₂ s₂ t₂ =
      (s₁ - s₂) • e₁ + (t₁ - t₂) • e₂ := by
    unfold framePt; simp only [sub_smul]; abel
  rw [hsub, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      hf.inner_e₁_e₁, hf.inner_e₂_e₂, hf.orth, hf.inner_e₂_e₁]
  ring

lemma framePt_inj_s (hf : IsOrthoFrame e₁ e₂) (o : Plane) {s₁ s₂ t : ℝ}
    (h : framePt o e₁ e₂ s₁ t = framePt o e₁ e₂ s₂ t) : s₁ = s₂ := by
  have h1 := congrArg (fun x => inner ℝ (x - o) e₁) h
  simpa only [hf.inner_framePt_sub_e₁] using h1

end IsOrthoFrame

/-! ### Section 2: General-Position Line Selection -/

/-- Lower `t`-coordinate of the endpoints of a Voronoi edge `e` in frame `(o, e₂)`. -/
noncomputable def edgeTLo {S : Set Plane} (o e₂ : Plane) (e : VoronoiEdge S) : ℝ :=
  min (inner ℝ (e.cMinus - o) e₂) (inner ℝ (e.cPlus - o) e₂)

/-- Upper `t`-coordinate of the endpoints of a Voronoi edge `e` in frame `(o, e₂)`. -/
noncomputable def edgeTHi {S : Set Plane} (o e₂ : Plane) (e : VoronoiEdge S) : ℝ :=
  max (inner ℝ (e.cMinus - o) e₂) (inner ℝ (e.cPlus - o) e₂)

lemma edgeTHi_sub_edgeTLo {S : Set Plane} (o e₂ : Plane) (e : VoronoiEdge S) :
    edgeTHi o e₂ e - edgeTLo o e₂ e = |inner ℝ (e.cPlus - e.cMinus) e₂| := by
  unfold edgeTHi edgeTLo
  have hsub : inner ℝ (e.cPlus - o) e₂ - inner ℝ (e.cMinus - o) e₂ =
      inner ℝ (e.cPlus - e.cMinus) e₂ := by
    rw [← inner_sub_left]; congr 1; abel
  rcases le_total (inner ℝ (e.cMinus - o) e₂) (inner ℝ (e.cPlus - o) e₂) with h | h
  · rw [max_eq_right h, min_eq_left h, hsub, abs_of_nonneg (by linarith)]
  · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (by linarith)]
    linarith

/-- A line `{ framePt o e₁ e₂ s t₀ | s ∈ ℝ }` is in general position with respect to
the Voronoi diagram inside `Metric.closedBall z R` if its `t`-coordinate `t₀`:
1. avoids the `t`-coordinate of every endpoint `e.cMinus, e.cPlus` of every edge in
   `edgesTouchingBall p hlf hcov z R hR`;
2. avoids the `t`-coordinate of every singleton cell intersection `{c}` of any pair of
   distinct sites in `activeSitesInBall p hlf hcov z (R + 2) _`. -/
def IsGeneralPosLine {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (o e₂ z : Plane) (R : ℝ) (hR : 0 ≤ R) (t₀ : ℝ) : Prop :=
  (∀ e ∈ edgesTouchingBall p hlf hcov z R hR,
      inner ℝ (e.cMinus - o) e₂ ≠ t₀ ∧ inner ℝ (e.cPlus - o) e₂ ≠ t₀) ∧
  (∀ p₁ ∈ activeSitesInBall p hlf hcov z (R + 2) (by linarith),
    ∀ p₂ ∈ activeSitesInBall p hlf hcov z (R + 2) (by linarith),
    p₁ ≠ p₂ →
    ∀ c : Plane, voronoiCell (sites p) p₁ ∩ voronoiCell (sites p) p₂ = {c} →
      inner ℝ (c - o) e₂ ≠ t₀)

/-- Finite set of forbidden `t`-values for `IsGeneralPosLine`. -/
noncomputable def badTValues {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (o e₂ z : Plane) (R : ℝ) (hR : 0 ≤ R) : Finset ℝ :=
  letI := Classical.decEq ℝ
  letI := Classical.decEq Plane
  letI : DecidablePred (fun q : Plane × Plane =>
      ∃ c : Plane, voronoiCell (sites p) q.1 ∩ voronoiCell (sites p) q.2 = {c}) :=
    fun _ => Classical.propDecidable _
  let E := edgesTouchingBall p hlf hcov z R hR
  let S := activeSitesInBall p hlf hcov z (R + 2) (by linarith)
  let edgeEnds : Finset ℝ :=
    E.biUnion fun e => {inner ℝ (e.cMinus - o) e₂, inner ℝ (e.cPlus - o) e₂}
  let pairPts : Finset ℝ :=
    (S ×ˢ S).biUnion fun q =>
      if h : ∃ c : Plane, voronoiCell (sites p) q.1 ∩ voronoiCell (sites p) q.2 = {c}
      then {inner ℝ (h.choose - o) e₂}
      else ∅
  edgeEnds ∪ pairPts

lemma isGeneralPosLine_of_not_mem_badTValues {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (o e₂ z : Plane) (R : ℝ) (hR : 0 ≤ R) {t₀ : ℝ}
    (ht : t₀ ∉ badTValues p hlf hcov o e₂ z R hR) :
    IsGeneralPosLine p hlf hcov o e₂ z R hR t₀ := by
  classical
  unfold badTValues at ht
  simp only [Finset.mem_union, not_or, Finset.mem_biUnion, Finset.mem_insert,
    Finset.mem_singleton, not_exists, not_and] at ht
  constructor
  · intro e he
    have h1 := ht.1 e he
    exact ⟨fun h => h1.1 h.symm, fun h => h1.2 h.symm⟩
  · intro p₁ hp₁ p₂ hp₂ _ c hc hceq
    have hmem : (p₁, p₂) ∈ activeSitesInBall p hlf hcov z (R + 2) (by linarith) ×ˢ
        activeSitesInBall p hlf hcov z (R + 2) (by linarith) :=
      Finset.mem_product.mpr ⟨hp₁, hp₂⟩
    have hex : ∃ c' : Plane, voronoiCell (sites p) p₁ ∩ voronoiCell (sites p) p₂ = {c'} := ⟨c, hc⟩
    have hchoose : hex.choose = c := by
      have h1 : ({hex.choose} : Set Plane) = {c} := hex.choose_spec.symm.trans hc
      exact Set.singleton_eq_singleton_iff.mp h1
    apply ht.2 (p₁, p₂) hmem
    simp only [dite_eq_left hex, Finset.mem_singleton, hchoose]
    exact hceq.symm

/-- Existence of a general-position line `t₀ ∈ (a, b)` avoiding any finite set `avoid`. -/
theorem exists_generalPos_t_in_Ioo {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (o e₂ z : Plane) (R : ℝ) (hR : 0 ≤ R)
    {a b : ℝ} (hab : a < b) (avoid : Finset ℝ) :
    ∃ t₀ ∈ Set.Ioo a b, t₀ ∉ avoid ∧ IsGeneralPosLine p hlf hcov o e₂ z R hR t₀ := by
  let bad := badTValues p hlf hcov o e₂ z R hR ∪ avoid
  have hinf : (Set.Ioo a b).Infinite := Set.Ioo_infinite hab
  obtain ⟨t₀, ht₀_mem, ht₀_nmem⟩ := (hinf.sdiff bad.finite_toSet).nonempty
  have ht₀_nmem' : t₀ ∉ badTValues p hlf hcov o e₂ z R hR ∧ t₀ ∉ avoid := by
    simpa [bad, Finset.mem_coe, Finset.mem_union, not_or] using ht₀_nmem
  exact ⟨t₀, ht₀_mem, ht₀_nmem'.2,
    isGeneralPosLine_of_not_mem_badTValues p hlf hcov o e₂ z R hR ht₀_nmem'.1⟩

/-- If a general-position line `s ↦ framePt o e₁ e₂ s t₀` meets an edge
`e ∈ edgesTouchingBall p hlf hcov z R hR`, then:
1. the edge is transverse (`inner ℝ e.tau e₂ ≠ 0`);
2. the intersection point lies in the relative interior `e.voronoiOpenSeg`;
3. `t₀` lies strictly between `edgeTLo o e₂ e` and `edgeTHi o e₂ e`. -/
theorem generalPosLine_edge_transverse {ι : Type u} {p : ι → Plane}
    {hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1)}
    {hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1}
    {o e₁ e₂ z : Plane} {R : ℝ} {hR : 0 ≤ R} {t₀ : ℝ}
    (hf : IsOrthoFrame e₁ e₂)
    (hgp : IsGeneralPosLine p hlf hcov o e₂ z R hR t₀)
    {e : VoronoiEdge (sites p)} (he : e ∈ edgesTouchingBall p hlf hcov z R hR)
    {s : ℝ} (hs : framePt o e₁ e₂ s t₀ ∈ e.voronoiSeg) :
    inner ℝ e.tau e₂ ≠ 0 ∧
    framePt o e₁ e₂ s t₀ ∈ e.voronoiOpenSeg ∧
    t₀ ∈ Set.Ioo (edgeTLo o e₂ e) (edgeTHi o e₂ e) := by
  have ⟨hcm, hcp⟩ := hgp.1 e he
  rcases hs with ⟨α, β, hα, hβ, hαβ, hxeq⟩
  have hlin : α * inner ℝ (e.cMinus - o) e₂ + β * inner ℝ (e.cPlus - o) e₂ = t₀ := by
    have ht_eq : inner ℝ (framePt o e₁ e₂ s t₀ - o) e₂ = t₀ :=
      hf.inner_framePt_sub_e₂ o s t₀
    have hsub : framePt o e₁ e₂ s t₀ - o = α • (e.cMinus - o) + β • (e.cPlus - o) := by
      rw [← hxeq]
      have ho : o = (α + β) • o := by rw [hαβ, one_smul]
      conv_lhs => rw [ho, add_smul]
      simp only [smul_sub]; abel
    rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left] at ht_eq
    exact ht_eq
  have hα_pos : 0 < α := by
    rcases lt_or_eq_of_le hα with h | rfl
    · exact h
    · have hβ1 : β = 1 := by linarith
      rw [hβ1, zero_mul, zero_add, one_mul] at hlin
      exact absurd hlin hcp
  have hβ_pos : 0 < β := by
    rcases lt_or_eq_of_le hβ with h | rfl
    · exact h
    · have hα1 : α = 1 := by linarith
      rw [hα1, zero_mul, add_zero, one_mul] at hlin
      exact absurd hlin hcm
  have hopen : framePt o e₁ e₂ s t₀ ∈ e.voronoiOpenSeg :=
    ⟨α, β, hα_pos, hβ_pos, hαβ, hxeq⟩
  have ht_ne : inner ℝ (e.cMinus - o) e₂ ≠ inner ℝ (e.cPlus - o) e₂ := by
    intro heq
    rw [heq, ← add_mul, hαβ, one_mul] at hlin
    exact hcp hlin
  have htau_ne : inner ℝ e.tau e₂ ≠ 0 := by
    intro h0
    apply ht_ne
    have hdiff : inner ℝ (e.cPlus - e.cMinus) e₂ = 0 := by
      rw [e.cPlus_sub_cMinus, real_inner_smul_left, h0, mul_zero]
    have hsub : inner ℝ (e.cPlus - o) e₂ - inner ℝ (e.cMinus - o) e₂ =
        inner ℝ (e.cPlus - e.cMinus) e₂ := by
      rw [← inner_sub_left]; congr 1; abel
    linarith
  have hIoo : t₀ ∈ Set.Ioo (edgeTLo o e₂ e) (edgeTHi o e₂ e) := by
    unfold edgeTLo edgeTHi
    set tm := inner ℝ (e.cMinus - o) e₂
    set tp := inner ℝ (e.cPlus - o) e₂
    rcases lt_or_gt_of_ne ht_ne with hlt | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]
      have h1 : t₀ - tm = β * (tp - tm) := by
        have hαeq : α = 1 - β := by linarith
        rw [← hlin, hαeq]; ring
      have h2 : tp - t₀ = α * (tp - tm) := by
        have hβeq : β = 1 - α := by linarith
        rw [← hlin, hβeq]; ring
      exact ⟨by linarith [mul_pos hβ_pos (sub_pos.mpr hlt)],
             by linarith [mul_pos hα_pos (sub_pos.mpr hlt)]⟩
    · rw [min_eq_right hgt.le, max_eq_left hgt.le]
      have h1 : t₀ - tp = α * (tm - tp) := by
        have hβeq : β = 1 - α := by linarith
        rw [← hlin, hβeq]; ring
      have h2 : tm - t₀ = β * (tm - tp) := by
        have hαeq : α = 1 - β := by linarith
        rw [← hlin, hαeq]; ring
      exact ⟨by linarith [mul_pos hα_pos (sub_pos.mpr hgt)],
             by linarith [mul_pos hβ_pos (sub_pos.mpr hgt)]⟩
  exact ⟨htau_ne, hopen, hIoo⟩

/-- Uniqueness of the crossing parameter `s` along a transverse line. -/
theorem generalPosLine_edge_unique_s {S : Set Plane}
    {o e₁ e₂ : Plane} (hf : IsOrthoFrame e₁ e₂)
    {e : VoronoiEdge S} (htau : inner ℝ e.tau e₂ ≠ 0)
    {s₁ s₂ t₀ : ℝ}
    (h₁ : framePt o e₁ e₂ s₁ t₀ ∈ e.voronoiSeg)
    (h₂ : framePt o e₁ e₂ s₂ t₀ ∈ e.voronoiSeg) :
    s₁ = s₂ := by
  rcases h₁ with ⟨α₁, β₁, _, _, hαβ₁, hxeq₁⟩
  rcases h₂ with ⟨α₂, β₂, _, _, hαβ₂, hxeq₂⟩
  have hdiff : framePt o e₁ e₂ s₂ t₀ - framePt o e₁ e₂ s₁ t₀ =
      (β₂ - β₁) • (e.cPlus - e.cMinus) := by
    rw [← hxeq₁, ← hxeq₂]
    have hα₁_eq : α₁ = 1 - β₁ := by linarith
    have hα₂_eq : α₂ = 1 - β₂ := by linarith
    rw [hα₁_eq, hα₂_eq]
    simp only [sub_smul, smul_sub, one_smul]; abel
  have hdiff_s : framePt o e₁ e₂ s₂ t₀ - framePt o e₁ e₂ s₁ t₀ = (s₂ - s₁) • e₁ := by
    unfold framePt; simp only [sub_smul]; abel
  have hinner₂ : inner ℝ (framePt o e₁ e₂ s₂ t₀ - framePt o e₁ e₂ s₁ t₀) e₂ = 0 := by
    rw [hdiff_s, real_inner_smul_left, hf.orth, mul_zero]
  rw [hdiff, e.cPlus_sub_cMinus, smul_smul, real_inner_smul_left] at hinner₂
  have hell_ne : e.ell ≠ 0 := by
    intro h0
    have := e.cPlus_sub_cMinus
    rw [h0, zero_smul] at this
    exact e.hc_ne (sub_eq_zero.mp this).symm
  have hβ_eq : β₂ - β₁ = 0 := by
    have hprod : (β₂ - β₁) * e.ell = 0 := (mul_eq_zero.mp hinner₂).resolve_right htau
    exact (mul_eq_zero.mp hprod).resolve_right hell_ne
  rw [hβ_eq, zero_smul] at hdiff
  have hinner₁ := congrArg (fun x => inner ℝ x e₁) (hdiff_s.symm.trans hdiff)
  simp only [real_inner_smul_left, hf.inner_e₁_e₁, mul_one, inner_zero_left] at hinner₁
  linarith

/-- Finite-partition pigeonhole lemma (no measure theory needed):
Given a sorted list `pts` containing `a`, `b`, and all endpoints `lo e, hi e` of
intervals `[lo e, hi e] ⊆ [a, b]` with nonnegative weights `w e`, some consecutive
positive-length subinterval `(pts[k], pts[k + 1])` has total covering weight at most
the average `(1 / (b - a)) * ∑ e ∈ E, w e * (hi e - lo e)`. -/
private lemma exists_subinterval_le_avg {α : Type*} [DecidableEq α]
    (E : Finset α) (w lo hi : α → ℝ)
    (hw : ∀ e ∈ E, 0 ≤ w e)
    (pts : List ℝ)
    (hsort : pts.Pairwise (· ≤ ·))
    (hhead : ∀ h : pts ≠ [], pts.head h = a)
    (hlast : ∀ h : pts ≠ [], pts.getLast h = b)
    (hlen : 2 ≤ pts.length)
    (hab : a < b)
    (hsub : ∀ e ∈ E, a ≤ lo e ∧ lo e ≤ hi e ∧ hi e ≤ b) :
    ∃ k : ℕ, ∃ hk : k + 1 < pts.length,
      pts[k] < pts[k + 1] ∧
      ∑ e ∈ E.filter (fun e => lo e ≤ pts[k] ∧ pts[k + 1] ≤ hi e), w e ≤
        (1 / (b - a)) * ∑ e ∈ E, w e * (hi e - lo e) := by
  have htele : ∀ (L : List ℝ) (hL : L ≠ []),
      ∑ k ∈ Finset.range (L.length - 1),
        (L.getD (k + 1) 0 - L.getD k 0) = L.getLast hL - L.head hL := by
    intro L
    induction L with
    | nil => intro h; exact absurd rfl h
    | cons x rest ih =>
      intro _
      cases rest with
      | nil => simp
      | cons y rest' =>
        have hne' : (y :: rest') ≠ [] := List.cons_ne_nil _ _
        simp only [List.length_cons, Nat.add_sub_cancel]
        rw [Finset.sum_range_succ']
        have hih := ih hne'
        simp only [List.length_cons, Nat.add_sub_cancel] at hih
        have hgl : (x :: y :: rest').getLast (List.cons_ne_nil _ _) =
            (y :: rest').getLast hne' := List.getLast_cons hne'
        rw [hgl, List.head_cons]
        have hh : (y :: rest').head hne' = y := rfl
        rw [hh] at hih
        have h0 : (x :: y :: rest').getD 0 0 = x := rfl
        have h1 : (x :: y :: rest').getD 1 0 = y := rfl
        have hshift : ∀ k, (x :: y :: rest').getD (k + 1) 0 = (y :: rest').getD k 0 :=
          fun _ => rfl
        have h0' : (y :: rest').getD 0 0 = y := rfl
        have hsum_eq :
            ∑ k ∈ Finset.range rest'.length,
              ((x :: y :: rest').getD (k + 1 + 1) 0 - (x :: y :: rest').getD (k + 1) 0) =
            ∑ k ∈ Finset.range rest'.length,
              ((y :: rest').getD (k + 1) 0 - (y :: rest').getD k 0) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hshift (k + 1), hshift k]
        rw [hsum_eq, h0, h1, hih]
        ring
  have getD_eq : ∀ (L : List ℝ) (k : ℕ) (hk : k < L.length), L.getD k 0 = L[k]'hk :=
    fun L k hk => by simp [List.getD, hk]
  have hsum_e : ∀ e ∈ E,
      ∑ k ∈ Finset.range (pts.length - 1),
        (if lo e ≤ pts.getD k 0 ∧ pts.getD (k + 1) 0 ≤ hi e
         then (pts.getD (k + 1) 0 - pts.getD k 0) else 0) ≤ hi e - lo e := by
    intro e he
    have hgen : ∀ (L : List ℝ), L.Pairwise (· ≤ ·) → ∀ (l h : ℝ), l ≤ h →
        ∑ k ∈ Finset.range (L.length - 1),
          (if l ≤ L.getD k 0 ∧ L.getD (k + 1) 0 ≤ h
           then (L.getD (k + 1) 0 - L.getD k 0) else 0) ≤ h - l := by
      intro L hLp l h hlh
      have hclamp : ∀ k ∈ Finset.range (L.length - 1),
          (if l ≤ L.getD k 0 ∧ L.getD (k + 1) 0 ≤ h then L.getD (k + 1) 0 - L.getD k 0 else 0) ≤
          (max l (min h (L.getD (k + 1) 0))) - (max l (min h (L.getD k 0))) := by
        intro k hk
        have hk' : k + 1 < L.length := by simp only [Finset.mem_range] at hk; omega
        have hk0 : k < L.length := by omega
        rw [getD_eq L k hk0, getD_eq L (k + 1) hk']
        have hle : L[k]'hk0 ≤ L[k + 1]'hk' :=
          (List.pairwise_iff_getElem.mp hLp) k (k + 1) hk0 hk' (Nat.lt_succ_self k)
        split_ifs with hcond
        · rw [min_eq_right hcond.2, max_eq_right (le_trans hcond.1 hle),
              min_eq_right (le_trans hle hcond.2), max_eq_right hcond.1]
        · have hmono : max l (min h (L[k]'hk0)) ≤ max l (min h (L[k + 1]'hk')) :=
            max_le_max_left l (min_le_min_left h hle)
          linarith
      by_cases hL : L = []
      · subst hL; simp; linarith
      · calc ∑ k ∈ Finset.range (L.length - 1),
              (if l ≤ L.getD k 0 ∧ L.getD (k + 1) 0 ≤ h
               then (L.getD (k + 1) 0 - L.getD k 0) else 0)
            ≤ ∑ k ∈ Finset.range (L.length - 1),
                (max l (min h (L.getD (k + 1) 0)) - max l (min h (L.getD k 0))) :=
              Finset.sum_le_sum hclamp
          _ = max l (min h (L.getLast hL)) - max l (min h (L.head hL)) := by
              have hmap := htele (L.map (fun x => max l (min h x))) (by simpa using hL)
              simp only [List.length_map, List.getLast_map, List.head_map] at hmap
              refine (Finset.sum_congr rfl fun k hk => ?_).trans hmap
              have hk' : k + 1 < L.length := by simp only [Finset.mem_range] at hk; omega
              have hk0 : k < L.length := by omega
              rw [getD_eq L k hk0, getD_eq L (k + 1) hk',
                  getD_eq (L.map _) k (by simpa using hk0),
                  getD_eq (L.map _) (k + 1) (by simpa using hk')]
              simp
          _ ≤ h - l := by
              have h1 : max l (min h (L.getLast hL)) ≤ h := max_le hlh (min_le_left _ _)
              have h2 : l ≤ max l (min h (L.head hL)) := le_max_left _ _
              linarith
    exact hgen pts hsort (lo e) (hi e) (hsub e he).2.1
  have hne : pts ≠ [] := List.ne_nil_of_length_pos (by omega)
  let step : ℕ → ℝ := fun k => pts.getD (k + 1) 0 - pts.getD k 0
  have hstep_nn : ∀ k ∈ Finset.range (pts.length - 1), 0 ≤ step k := by
    intro k hk
    have hk' : k + 1 < pts.length := by simp only [Finset.mem_range] at hk; omega
    have hk0 : k < pts.length := by omega
    simp only [step, getD_eq pts (k + 1) hk', getD_eq pts k hk0]
    exact sub_nonneg.mpr ((List.pairwise_iff_getElem.mp hsort) k (k + 1) hk0 hk' (Nat.lt_succ_self k))
  have hstep_sum : ∑ k ∈ Finset.range (pts.length - 1), step k = b - a := by
    rw [show (∑ k ∈ Finset.range (pts.length - 1), step k) =
      ∑ k ∈ Finset.range (pts.length - 1), (pts.getD (k + 1) 0 - pts.getD k 0) from rfl,
      htele pts hne, hlast hne, hhead hne]
  let W : ℕ → ℝ := fun k =>
    ∑ e ∈ E.filter (fun e => lo e ≤ pts.getD k 0 ∧ pts.getD (k + 1) 0 ≤ hi e), w e
  have hweighted_sum : ∑ k ∈ Finset.range (pts.length - 1), step k * W k ≤
      ∑ e ∈ E, w e * (hi e - lo e) := by
    calc ∑ k ∈ Finset.range (pts.length - 1), step k * W k
        = ∑ k ∈ Finset.range (pts.length - 1),
            ∑ e ∈ E, (if lo e ≤ pts.getD k 0 ∧ pts.getD (k + 1) 0 ≤ hi e
              then w e * (pts.getD (k + 1) 0 - pts.getD k 0) else 0) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [step, W, Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs <;> ring
      _ = ∑ e ∈ E, ∑ k ∈ Finset.range (pts.length - 1),
            (if lo e ≤ pts.getD k 0 ∧ pts.getD (k + 1) 0 ≤ hi e
              then w e * (pts.getD (k + 1) 0 - pts.getD k 0) else 0) := Finset.sum_comm
      _ ≤ ∑ e ∈ E, w e * (hi e - lo e) := by
          refine Finset.sum_le_sum fun e he => ?_
          have hfact : ∑ k ∈ Finset.range (pts.length - 1),
              (if lo e ≤ pts.getD k 0 ∧ pts.getD (k + 1) 0 ≤ hi e
                then w e * (pts.getD (k + 1) 0 - pts.getD k 0) else 0) =
              w e * ∑ k ∈ Finset.range (pts.length - 1),
                (if lo e ≤ pts.getD k 0 ∧ pts.getD (k + 1) 0 ≤ hi e
                 then (pts.getD (k + 1) 0 - pts.getD k 0) else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            split_ifs <;> ring
          rw [hfact]
          exact mul_le_mul_of_nonneg_left (hsum_e e he) (hw e he)
  set avg : ℝ := (1 / (b - a)) * ∑ e ∈ E, w e * (hi e - lo e)
  by_contra hcontra
  push Not at hcontra
  have hstrict : ∀ k ∈ Finset.range (pts.length - 1), 0 < step k → avg < W k := by
    intro k hk hpos
    have hk' : k + 1 < pts.length := by simp only [Finset.mem_range] at hk; omega
    have hk0 : k < pts.length := by omega
    simp only [step, getD_eq pts (k + 1) hk', getD_eq pts k hk0] at hpos
    simp only [W, getD_eq pts (k + 1) hk', getD_eq pts k hk0]
    exact hcontra k hk' (by linarith)
  have hsum_pos : 0 < ∑ k ∈ Finset.range (pts.length - 1), step k := by
    rw [hstep_sum]; linarith
  obtain ⟨k₀, hk₀_mem, hk₀_pos⟩ : ∃ k ∈ Finset.range (pts.length - 1), 0 < step k := by
    by_contra hnone
    push Not at hnone
    have : ∑ k ∈ Finset.range (pts.length - 1), step k ≤ 0 :=
      Finset.sum_nonpos fun k hk => hnone k hk
    linarith
  have hlt : ∑ k ∈ Finset.range (pts.length - 1), step k * avg <
      ∑ k ∈ Finset.range (pts.length - 1), step k * W k := by
    refine Finset.sum_lt_sum ?_ ⟨k₀, hk₀_mem, mul_lt_mul_of_pos_left (hstrict k₀ hk₀_mem hk₀_pos) hk₀_pos⟩
    intro k hk
    rcases eq_or_lt_of_le (hstep_nn k hk) with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · exact (mul_lt_mul_of_pos_left (hstrict k hk hpos) hpos).le
  rw [← Finset.sum_mul, hstep_sum] at hlt
  have hcancel : (b - a) * avg = ∑ e ∈ E, w e * (hi e - lo e) := by
    simp only [avg]; field_simp [ne_of_gt (sub_pos.mpr hab)]
  linarith

/-- General-position weighted line selection on `(a, b)` via finite partition pigeonhole:
there exists `t₀ ∈ (a, b)` avoiding `avoid`, in general position, such that the total
weight of edges in `E` whose open `t`-interval contains `t₀` is at most the average
`(1 / (b - a)) * ∑ e ∈ E, w e * (hi e - lo e)`, where `[lo e, hi e]` is the clamped
intersection of `[edgeTLo o e₂ e, edgeTHi o e₂ e]` with `[a, b]`. -/
theorem exists_generalPos_weighted_t_in_Ioo {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (o e₂ z : Plane) (R : ℝ) (hR : 0 ≤ R)
    {a b : ℝ} (hab : a < b) (avoid : Finset ℝ)
    (E : Finset (VoronoiEdge (sites p)))
    (w : VoronoiEdge (sites p) → ℝ)
    (hw : ∀ e ∈ E, 0 ≤ w e) :
    ∃ t₀ ∈ Set.Ioo a b, t₀ ∉ avoid ∧ IsGeneralPosLine p hlf hcov o e₂ z R hR t₀ ∧
      ∑ e ∈ E.filter (fun e => t₀ ∈ Set.Ioo (edgeTLo o e₂ e) (edgeTHi o e₂ e)), w e ≤
        (1 / (b - a)) * ∑ e ∈ E, w e *
          (max a (min b (edgeTHi o e₂ e)) - max a (min b (edgeTLo o e₂ e))) := by
  classical
  let lo : VoronoiEdge (sites p) → ℝ := fun e => max a (min b (edgeTLo o e₂ e))
  let hi : VoronoiEdge (sites p) → ℝ := fun e => max a (min b (edgeTHi o e₂ e))
  let bp : Finset ℝ := ({a, b} : Finset ℝ) ∪ E.biUnion fun e => {lo e, hi e}
  have hbp_sub : ∀ x ∈ bp, a ≤ x ∧ x ≤ b := by
    intro x hx
    simp only [bp, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_biUnion] at hx
    rcases hx with (rfl | rfl) | ⟨e, _, rfl | rfl⟩
    · exact ⟨le_rfl, hab.le⟩
    · exact ⟨hab.le, le_rfl⟩
    · exact ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
    · exact ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  let pts : List ℝ := bp.sort (· ≤ ·)
  have hsort : pts.Pairwise (· ≤ ·) := bp.pairwise_sort (· ≤ ·)
  have hnodup : pts.Nodup := bp.sort_nodup (· ≤ ·)
  have ha_mem : a ∈ pts := (Finset.mem_sort (· ≤ ·)).mpr (by simp [bp])
  have hb_mem : b ∈ pts := (Finset.mem_sort (· ≤ ·)).mpr (by simp [bp])
  have hlen : 2 ≤ pts.length := by
    obtain ⟨ia, hia, hia_eq⟩ := List.getElem_of_mem ha_mem
    obtain ⟨ib, hib, hib_eq⟩ := List.getElem_of_mem hb_mem
    have hne : ia ≠ ib := fun h => by subst h; linarith [hia_eq.symm.trans hib_eq]
    omega
  have hhead : ∀ h : pts ≠ [], pts.head h = a := by
    intro h
    have h1 : a ≤ pts.head h := (hbp_sub _ ((Finset.mem_sort (· ≤ ·)).mp (List.head_mem h))).1
    obtain ⟨ia, hia, hia_eq⟩ := List.getElem_of_mem ha_mem
    have h2 : pts.head h ≤ a := by
      rw [← hia_eq, List.head_eq_getElem_zero]
      rcases Nat.eq_zero_or_pos ia with rfl | hpos
      · exact le_rfl
      · exact (List.pairwise_iff_getElem.mp hsort) 0 ia (by omega) hia hpos
    linarith
  have hlast : ∀ h : pts ≠ [], pts.getLast h = b := by
    intro h
    have h1 : pts.getLast h ≤ b := (hbp_sub _ ((Finset.mem_sort (· ≤ ·)).mp (List.getLast_mem h))).2
    obtain ⟨ib, hib, hib_eq⟩ := List.getElem_of_mem hb_mem
    have h2 : b ≤ pts.getLast h := by
      rw [← hib_eq, List.getLast_eq_getElem]
      rcases eq_or_lt_of_le (Nat.le_pred_of_lt hib) with heq | hlt
      · simp [heq]
      · exact (List.pairwise_iff_getElem.mp hsort) ib (pts.length - 1) hib (by omega) hlt
    linarith
  have hsub_e : ∀ e ∈ E, a ≤ lo e ∧ lo e ≤ hi e ∧ hi e ≤ b := by
    intro e _
    have hlh : edgeTLo o e₂ e ≤ edgeTHi o e₂ e := min_le_max
    exact ⟨le_max_left _ _,
           max_le_max_left a (min_le_min_left b hlh),
           max_le hab.le (min_le_left _ _)⟩
  have hmem_lo : ∀ e ∈ E, lo e ∈ pts := fun e he =>
    (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he, by simp⟩))
  have hmem_hi : ∀ e ∈ E, hi e ∈ pts := fun e he =>
    (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he, by simp⟩))
  obtain ⟨k, hk, hlt, havg⟩ := exists_subinterval_le_avg E w lo hi hw pts hsort hhead hlast
    hlen hab hsub_e
  obtain ⟨t₀, ht₀_mem, ht₀_avoid, ht₀_gp⟩ :=
    exists_generalPos_t_in_Ioo p hlf hcov o e₂ z R hR hlt avoid
  have ht₀_ab : t₀ ∈ Set.Ioo a b := by
    have h1 : a ≤ pts[k] := (hbp_sub _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).1
    have h2 : pts[k + 1] ≤ b := (hbp_sub _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).2
    exact ⟨lt_of_le_of_lt h1 ht₀_mem.1, lt_of_lt_of_le ht₀_mem.2 h2⟩
  have hfilt_sub : E.filter (fun e => t₀ ∈ Set.Ioo (edgeTLo o e₂ e) (edgeTHi o e₂ e)) ⊆
      E.filter (fun e => lo e ≤ pts[k] ∧ pts[k + 1] ≤ hi e) := by
    intro e he
    obtain ⟨heE, ht_lo, ht_hi⟩ := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨heE, ?_, ?_⟩
    · have hlo_lt : lo e < pts[k + 1] := by
        have hlo_lt_t : lo e < t₀ := max_lt ht₀_ab.1 (lt_of_le_of_lt (min_le_right _ _) ht_lo)
        exact lt_trans hlo_lt_t ht₀_mem.2
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem (hmem_lo e heE)
      rw [← hj_eq] at hlo_lt ⊢
      have hjk : j ≤ k := by
        by_contra hgt; push Not at hgt
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq | hgt'
        · subst heq; linarith
        · have := (List.pairwise_iff_getElem.mp hsort) (k + 1) j hk hj hgt'
          linarith
      rcases eq_or_lt_of_le hjk with rfl | hlt'
      · exact le_rfl
      · exact (List.pairwise_iff_getElem.mp hsort) j k hj (by omega) hlt'
    · have hhi_gt : pts[k] < hi e := by
        have ht_lt_hi : t₀ < hi e := lt_of_lt_of_le (lt_min ht₀_ab.2 ht_hi) (le_max_right _ _)
        exact lt_trans ht₀_mem.1 ht_lt_hi
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem (hmem_hi e heE)
      rw [← hj_eq] at hhi_gt ⊢
      have hkj : k + 1 ≤ j := by
        by_contra hlt'; push Not at hlt'
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt') with hjk_eq | hjk_lt
        · subst hjk_eq; linarith
        · have := (List.pairwise_iff_getElem.mp hsort) j k hj (by omega) hjk_lt
          linarith
      rcases eq_or_lt_of_le hkj with rfl | hlt'
      · exact le_rfl
      · exact (List.pairwise_iff_getElem.mp hsort) (k + 1) j hk hj hlt'
  have hsum_le :
      ∑ e ∈ E.filter (fun e => t₀ ∈ Set.Ioo (edgeTLo o e₂ e) (edgeTHi o e₂ e)), w e ≤
      ∑ e ∈ E.filter (fun e => lo e ≤ pts[k] ∧ pts[k + 1] ≤ hi e), w e :=
    Finset.sum_le_sum_of_subset_of_nonneg hfilt_sub fun e he _ => hw e (Finset.mem_filter.mp he).1
  exact ⟨t₀, ht₀_ab, ht₀_avoid, ht₀_gp, hsum_le.trans havg⟩

/-! ### Section 3: Crossing Edges & Arbitrary Site-Function Threshold Covering -/

/-- The finite set of real Voronoi edges in `edgesTouchingBall z R` whose open Voronoi
segment meets the segment `s ↦ framePt o e₁ e₂ s t₀` for `s ∈ [s₁, s₂]`. -/
noncomputable def crossingEdges {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (z : Plane) (R : ℝ) (hR : 0 ≤ R)
    (o e₁ e₂ : Plane) (s₁ s₂ t₀ : ℝ) : Finset (VoronoiEdge (sites p)) := by
  classical
  exact (edgesTouchingBall p hlf hcov z R hR).filter fun e =>
    ∃ s ∈ Set.Icc s₁ s₂, framePt o e₁ e₂ s t₀ ∈ e.voronoiOpenSeg

lemma mem_crossingEdges {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (z : Plane) (R : ℝ) (hR : 0 ≤ R)
    (o e₁ e₂ : Plane) (s₁ s₂ t₀ : ℝ) {e : VoronoiEdge (sites p)} :
    e ∈ crossingEdges p hlf hcov z R hR o e₁ e₂ s₁ s₂ t₀ ↔
      e ∈ edgesTouchingBall p hlf hcov z R hR ∧
      ∃ s ∈ Set.Icc s₁ s₂, framePt o e₁ e₂ s t₀ ∈ e.voronoiOpenSeg := by
  classical
  simp [crossingEdges]

/-- Threshold-covering lemma (no sorting of crossings needed):
For any general-position segment `γ(s) = framePt o e₁ e₂ s t₀` (`s ∈ [s₁, s₂]`)
contained in `Metric.closedBall z R`, any nearest sites `p_a` at `s₁` and `p_b` at `s₂`,
any function `f : Plane → ℝ`, and any threshold `h` with
`min (f p_a) (f p_b) < h ≤ max (f p_a) (f p_b)`, there exists a crossing edge
`e ∈ crossingEdges` such that `h` lies in `(min (f e.pSite) (f e.qSite), max (f e.pSite) (f e.qSite)]`. -/
theorem threshold_crossing_of_generalPos {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {z : Plane} {R : ℝ} (hR : 0 ≤ R)
    {o e₁ e₂ : Plane} (hf : IsOrthoFrame e₁ e₂) {s₁ s₂ t₀ : ℝ}
    (hs₁₂ : s₁ ≤ s₂)
    (hseg_in : ∀ s ∈ Set.Icc s₁ s₂, framePt o e₁ e₂ s t₀ ∈ Metric.closedBall z R)
    (hgp : IsGeneralPosLine p hlf hcov o e₂ z R hR t₀)
    {p_a p_b : Plane}
    (hpa : p_a ∈ nearestSites p hlf hcov (framePt o e₁ e₂ s₁ t₀))
    (hpb : p_b ∈ nearestSites p hlf hcov (framePt o e₁ e₂ s₂ t₀))
    (f : Plane → ℝ) {h : ℝ}
    (hh : h ∈ Set.Ioc (min (f p_a) (f p_b)) (max (f p_a) (f p_b))) :
    ∃ e ∈ crossingEdges p hlf hcov z R hR o e₁ e₂ s₁ s₂ t₀,
      h ∈ Set.Ioc (min (f e.pSite) (f e.qSite)) (max (f e.pSite) (f e.qSite)) := by
  let S := activeSitesInBall p hlf hcov z (R + 2) (by linarith)
  let A : Set ℝ :=
    { s ∈ Set.Icc s₁ s₂ | ∃ q ∈ S, f q < h ∧ framePt o e₁ e₂ s t₀ ∈ voronoiCell (sites p) q }
  let B : Set ℝ :=
    { s ∈ Set.Icc s₁ s₂ | ∃ q ∈ S, h ≤ f q ∧ framePt o e₁ e₂ s t₀ ∈ voronoiCell (sites p) q }
  have hγ_cont : Continuous (fun s : ℝ => framePt o e₁ e₂ s t₀) := by
    unfold framePt
    exact (continuous_const.add (continuous_id.smul continuous_const)).add continuous_const
  have hA_closed : IsClosed A := by
    have hEq : A = Set.Icc s₁ s₂ ∩
        ⋃ q ∈ S.filter (fun q => f q < h),
          (fun s : ℝ => framePt o e₁ e₂ s t₀) ⁻¹' voronoiCell (sites p) q := by
      ext s; simp [A, Finset.mem_filter, and_assoc]
    rw [hEq]
    refine isClosed_Icc.inter (isClosed_biUnion_finset fun q _ => ?_)
    exact (voronoiCell_isClosed (sites p) q).preimage hγ_cont
  have hB_closed : IsClosed B := by
    have hEq : B = Set.Icc s₁ s₂ ∩
        ⋃ q ∈ S.filter (fun q => h ≤ f q),
          (fun s : ℝ => framePt o e₁ e₂ s t₀) ⁻¹' voronoiCell (sites p) q := by
      ext s; simp [B, Finset.mem_filter, and_assoc]
    rw [hEq]
    refine isClosed_Icc.inter (isClosed_biUnion_finset fun q _ => ?_)
    exact (voronoiCell_isClosed (sites p) q).preimage hγ_cont
  have hpa_spec := (mem_nearestSites p hlf hcov (framePt o e₁ e₂ s₁ t₀)).mp hpa
  have hpb_spec := (mem_nearestSites p hlf hcov (framePt o e₁ e₂ s₂ t₀)).mp hpb
  have hmem_S_of_nearest : ∀ s ∈ Set.Icc s₁ s₂, ∀ q,
      q ∈ sites p → framePt o e₁ e₂ s t₀ ∈ voronoiCell (sites p) q → q ∈ S := by
    intro s hs q hqS hqv
    rw [mem_activeSitesInBall]
    refine ⟨hqS, ?_⟩
    have hd1 : dist q (framePt o e₁ e₂ s t₀) ≤ 1 := by
      obtain ⟨i, hi⟩ := hcov (framePt o e₁ e₂ s t₀)
      have hle := hqv (p i) ⟨i, rfl⟩
      rw [dist_comm] at hle
      exact le_trans hle (by simpa [Metric.mem_closedBall, dist_comm] using hi)
    have hd2 : dist (framePt o e₁ e₂ s t₀) z ≤ R := by
      simpa [Metric.mem_closedBall] using hseg_in s hs
    linarith [dist_triangle q (framePt o e₁ e₂ s t₀) z]
  have hpa_S : p_a ∈ S := hmem_S_of_nearest s₁ ⟨le_rfl, hs₁₂⟩ p_a hpa_spec.1 hpa_spec.2
  have hpb_S : p_b ∈ S := hmem_S_of_nearest s₂ ⟨hs₁₂, le_rfl⟩ p_b hpb_spec.1 hpb_spec.2
  have hA_ne : A.Nonempty := by
    rcases le_total (f p_a) (f p_b) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at hh
      exact ⟨s₁, ⟨le_rfl, hs₁₂⟩, p_a, hpa_S, hh.1, hpa_spec.2⟩
    · rw [min_eq_right hle, max_eq_left hle] at hh
      exact ⟨s₂, ⟨hs₁₂, le_rfl⟩, p_b, hpb_S, hh.1, hpb_spec.2⟩
  have hB_ne : B.Nonempty := by
    rcases le_total (f p_a) (f p_b) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at hh
      exact ⟨s₂, ⟨hs₁₂, le_rfl⟩, p_b, hpb_S, hh.2, hpb_spec.2⟩
    · rw [min_eq_right hle, max_eq_left hle] at hh
      exact ⟨s₁, ⟨le_rfl, hs₁₂⟩, p_a, hpa_S, hh.2, hpa_spec.2⟩
  have hcover : Set.Icc s₁ s₂ ⊆ A ∪ B := by
    intro s hs
    obtain ⟨q, hq⟩ := nearestSites_nonempty p hlf hcov (framePt o e₁ e₂ s t₀)
    have hq_spec := (mem_nearestSites p hlf hcov (framePt o e₁ e₂ s t₀)).mp hq
    have hqS : q ∈ S := hmem_S_of_nearest s hs q hq_spec.1 hq_spec.2
    rcases lt_or_ge (f q) h with hlt | hge
    · exact Or.inl ⟨hs, q, hqS, hlt, hq_spec.2⟩
    · exact Or.inr ⟨hs, q, hqS, hge, hq_spec.2⟩
  have hAB_ne : (A ∩ B).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hconn : IsPreconnected (Set.Icc s₁ s₂) := isPreconnected_Icc
    have hsub_or := (isPreconnected_iff_subset_of_disjoint_closed.mp hconn)
      A B hA_closed hB_closed hcover (by rw [hempty, Set.inter_empty])
    rcases hsub_or with hsubA | hsubB
    · obtain ⟨s, hsB⟩ := hB_ne
      have hsA : s ∈ A := hsubA hsB.1
      exact Set.eq_empty_iff_forall_notMem.mp hempty s ⟨hsA, hsB⟩
    · obtain ⟨s, hsA⟩ := hA_ne
      have hsB : s ∈ B := hsubB hsA.1
      exact Set.eq_empty_iff_forall_notMem.mp hempty s ⟨hsA, hsB⟩
  obtain ⟨s₀, ⟨hs₀_Icc, q₁, hq₁S, hq₁_lt, hq₁_v⟩, ⟨_, q₂, hq₂S, hq₂_ge, hq₂_v⟩⟩ := hAB_ne
  have hq_ne : q₁ ≠ q₂ := fun heq => by subst heq; linarith
  have hq₁_sites : q₁ ∈ sites p := ((mem_activeSitesInBall p hlf hcov z (R + 2) _).mp hq₁S).1
  have hq₂_sites : q₂ ∈ sites p := ((mem_activeSitesInBall p hlf hcov z (R + 2) _).mp hq₂S).1
  have hpt_inter : framePt o e₁ e₂ s₀ t₀ ∈ voronoiCell (sites p) q₁ ∩ voronoiCell (sites p) q₂ :=
    ⟨hq₁_v, hq₂_v⟩
  rcases voronoiCell_inter_trichotomy p hcov hq₁_sites hq₂_sites hq_ne with h0 | ⟨c, hc⟩ | ⟨c₁, c₂, hc_ne, hseg⟩
  · exfalso; rw [h0] at hpt_inter; exact hpt_inter
  · exfalso
    rw [hc, Set.mem_singleton_iff] at hpt_inter
    have hforb := hgp.2 q₁ hq₁S q₂ hq₂S hq_ne c hc
    apply hforb
    rw [← hpt_inter]
    exact hf.inner_framePt_sub_e₂ o s₀ t₀
  · let e_sub := mkCanonicalVoronoiEdge hq₁_sites hq₂_sites hq_ne hc_ne hseg
    let e := e_sub.val
    have hpair : ({e.pSite, e.qSite} : Set Plane) = {q₁, q₂} := e_sub.property.1
    have hseg_eq : e.voronoiSeg = segment ℝ c₁ c₂ := e_sub.property.2
    have hmem_seg : framePt o e₁ e₂ s₀ t₀ ∈ e.voronoiSeg := by
      rw [hseg_eq, ← hseg]; exact hpt_inter
    have htouch : touchesClosedBall z R e :=
      Or.inl ⟨framePt o e₁ e₂ s₀ t₀, hmem_seg, hseg_in s₀ hs₀_Icc⟩
    have he_edges : e ∈ edgesTouchingBall p hlf hcov z R hR :=
      edgesTouchingBall_complete p hlf hcov z R hR htouch
    have hopen : framePt o e₁ e₂ s₀ t₀ ∈ e.voronoiOpenSeg :=
      (generalPosLine_edge_transverse hf hgp he_edges hmem_seg).2.1
    have he_cross : e ∈ crossingEdges p hlf hcov z R hR o e₁ e₂ s₁ s₂ t₀ :=
      (mem_crossingEdges p hlf hcov z R hR o e₁ e₂ s₁ s₂ t₀).mpr ⟨he_edges, s₀, hs₀_Icc, hopen⟩
    refine ⟨e, he_cross, ?_⟩
    have hp_mem : e.pSite ∈ ({q₁, q₂} : Set Plane) := by rw [← hpair]; exact Or.inl rfl
    have hq_mem : e.qSite ∈ ({q₁, q₂} : Set Plane) := by rw [← hpair]; exact Or.inr rfl
    rcases hp_mem with hp1 | hp2 <;> rcases hq_mem with hq1 | hq2
    · exact absurd (hp1.trans hq1.symm) e.hpq
    · rw [hp1, hq2, min_eq_left (by linarith), max_eq_right (by linarith)]
      exact ⟨hq₁_lt, hq₂_ge⟩
    · rw [hp2, hq1, min_eq_right (by linarith), max_eq_left (by linarith)]
      exact ⟨hq₁_lt, hq₂_ge⟩
    · exact absurd (hp2.trans hq2.symm) e.hpq

/-- Total variation lower bound via `threshold_crossing_of_generalPos` and Lebesgue measure
subadditivity on `Set.Ioc` (no sorting of crossings needed!):
`|f p_b - f p_a| ≤ ∑ e ∈ crossingEdges, |f e.qSite - f e.pSite|`. -/
theorem abs_sub_le_sum_crossing {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {z : Plane} {R : ℝ} (hR : 0 ≤ R)
    {o e₁ e₂ : Plane} (hf : IsOrthoFrame e₁ e₂) {s₁ s₂ t₀ : ℝ}
    (hs₁₂ : s₁ ≤ s₂)
    (hseg_in : ∀ s ∈ Set.Icc s₁ s₂, framePt o e₁ e₂ s t₀ ∈ Metric.closedBall z R)
    (hgp : IsGeneralPosLine p hlf hcov o e₂ z R hR t₀)
    {p_a p_b : Plane}
    (hpa : p_a ∈ nearestSites p hlf hcov (framePt o e₁ e₂ s₁ t₀))
    (hpb : p_b ∈ nearestSites p hlf hcov (framePt o e₁ e₂ s₂ t₀))
    (f : Plane → ℝ) :
    |f p_b - f p_a| ≤
      ∑ e ∈ crossingEdges p hlf hcov z R hR o e₁ e₂ s₁ s₂ t₀,
        |f e.qSite - f e.pSite| := by
  let C := crossingEdges p hlf hcov z R hR o e₁ e₂ s₁ s₂ t₀
  let I : VoronoiEdge (sites p) → Set ℝ := fun e =>
    Set.Ioc (min (f e.pSite) (f e.qSite)) (max (f e.pSite) (f e.qSite))
  have hsub : Set.Ioc (min (f p_a) (f p_b)) (max (f p_a) (f p_b)) ⊆ ⋃ e ∈ C, I e := by
    intro h hh
    obtain ⟨e, he, hhe⟩ :=
      threshold_crossing_of_generalPos p hlf hcov hR hf hs₁₂ hseg_in hgp hpa hpb f hh
    exact Set.mem_iUnion₂.mpr ⟨e, he, hhe⟩
  have hvol_le : MeasureTheory.volume (Set.Ioc (min (f p_a) (f p_b)) (max (f p_a) (f p_b))) ≤
      ∑ e ∈ C, MeasureTheory.volume (I e) :=
    (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_biUnion_finset_le C I)
  have hvol_lhs : MeasureTheory.volume (Set.Ioc (min (f p_a) (f p_b)) (max (f p_a) (f p_b))) =
      ENNReal.ofReal |f p_b - f p_a| := by
    rw [Real.volume_Ioc]
    congr 1
    rcases le_total (f p_a) (f p_b) with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  have hvol_rhs : ∑ e ∈ C, MeasureTheory.volume (I e) =
      ENNReal.ofReal (∑ e ∈ C, |f e.qSite - f e.pSite|) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [I, Real.volume_Ioc]
    congr 1
    rcases le_total (f e.pSite) (f e.qSite) with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  rw [hvol_lhs, hvol_rhs] at hvol_le
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mp hvol_le

/-- Span corollary: for any two points `s_a, s_b ∈ [s₁, s₂]` along a general-position
segment and any nearest sites `p_a` at `s_a` and `p_b` at `s_b`,
`|f p_b - f p_a| ≤ ∑ e ∈ crossingEdges ... s₁ s₂ t₀, |f e.qSite - f e.pSite|`. -/
theorem span_le_sum_crossing {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {z : Plane} {R : ℝ} (hR : 0 ≤ R)
    {o e₁ e₂ : Plane} (hf : IsOrthoFrame e₁ e₂) {s₁ s₂ t₀ : ℝ}
    (hseg_in : ∀ s ∈ Set.Icc s₁ s₂, framePt o e₁ e₂ s t₀ ∈ Metric.closedBall z R)
    (hgp : IsGeneralPosLine p hlf hcov o e₂ z R hR t₀)
    {s_a s_b : ℝ} (hsa : s_a ∈ Set.Icc s₁ s₂) (hsb : s_b ∈ Set.Icc s₁ s₂)
    {p_a p_b : Plane}
    (hpa : p_a ∈ nearestSites p hlf hcov (framePt o e₁ e₂ s_a t₀))
    (hpb : p_b ∈ nearestSites p hlf hcov (framePt o e₁ e₂ s_b t₀))
    (f : Plane → ℝ) :
    |f p_b - f p_a| ≤
      ∑ e ∈ crossingEdges p hlf hcov z R hR o e₁ e₂ s₁ s₂ t₀,
        |f e.qSite - f e.pSite| := by
  rcases le_total s_a s_b with hle | hle
  · have hsub_in : ∀ s ∈ Set.Icc s_a s_b, framePt o e₁ e₂ s t₀ ∈ Metric.closedBall z R :=
      fun s hs => hseg_in s ⟨le_trans hsa.1 hs.1, le_trans hs.2 hsb.2⟩
    have h1 := abs_sub_le_sum_crossing p hlf hcov hR hf hle hsub_in hgp hpa hpb f
    have hCsub : crossingEdges p hlf hcov z R hR o e₁ e₂ s_a s_b t₀ ⊆
        crossingEdges p hlf hcov z R hR o e₁ e₂ s₁ s₂ t₀ := by
      intro e he
      obtain ⟨heE, s, hs, hopen⟩ :=
        (mem_crossingEdges p hlf hcov z R hR o e₁ e₂ s_a s_b t₀).mp he
      exact (mem_crossingEdges p hlf hcov z R hR o e₁ e₂ s₁ s₂ t₀).mpr
        ⟨heE, s, ⟨le_trans hsa.1 hs.1, le_trans hs.2 hsb.2⟩, hopen⟩
    exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg hCsub fun _ _ _ => abs_nonneg _)
  · have hsub_in : ∀ s ∈ Set.Icc s_b s_a, framePt o e₁ e₂ s t₀ ∈ Metric.closedBall z R :=
      fun s hs => hseg_in s ⟨le_trans hsb.1 hs.1, le_trans hs.2 hsa.2⟩
    have h1 := abs_sub_le_sum_crossing p hlf hcov hR hf hle hsub_in hgp hpb hpa f
    rw [abs_sub_comm] at h1
    have hCsub : crossingEdges p hlf hcov z R hR o e₁ e₂ s_b s_a t₀ ⊆
        crossingEdges p hlf hcov z R hR o e₁ e₂ s₁ s₂ t₀ := by
      intro e he
      obtain ⟨heE, s, hs, hopen⟩ :=
        (mem_crossingEdges p hlf hcov z R hR o e₁ e₂ s_b s_a t₀).mp he
      exact (mem_crossingEdges p hlf hcov z R hR o e₁ e₂ s₁ s₂ t₀).mpr
        ⟨heE, s, ⟨le_trans hsb.1 hs.1, le_trans hs.2 hsa.2⟩, hopen⟩
    exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg hCsub fun _ _ _ => abs_nonneg _)

/-! ### Section 4: Monotone Projection Disjointness & Exact Sum -/

/-- Voronoi monotonicity along a line of constant `e₂`-coordinate:
If `x₁` has nearest site `r₁` and `x₂` has nearest site `r₂`, and
`inner ℝ (x₁ - o) e₂ = inner ℝ (x₂ - o) e₂`, then
`0 ≤ inner ℝ (x₂ - x₁) e₁ * inner ℝ (r₂ - r₁) e₁`. -/
theorem voronoi_frame_monotonicity {S : Set Plane}
    {o e₁ e₂ : Plane} (hf : IsOrthoFrame e₁ e₂)
    {x₁ x₂ r₁ r₂ : Plane}
    (hr₁S : r₁ ∈ S) (hr₂S : r₂ ∈ S)
    (hx₁ : x₁ ∈ voronoiCell S r₁) (hx₂ : x₂ ∈ voronoiCell S r₂)
    (ht : inner ℝ (x₁ - o) e₂ = inner ℝ (x₂ - o) e₂) :
    0 ≤ inner ℝ (x₂ - x₁) e₁ * inner ℝ (r₂ - r₁) e₁ := by
  have h1 : dist x₁ r₁ ≤ dist x₁ r₂ := hx₁ r₂ hr₂S
  have h2 : dist x₂ r₂ ≤ dist x₂ r₁ := hx₂ r₁ hr₁S
  have h1' : inner ℝ x₁ r₁ - (1 / 2 : ℝ) * ‖r₁‖ ^ 2 ≥ inner ℝ x₁ r₂ - (1 / 2 : ℝ) * ‖r₂‖ ^ 2 := by
    have := (dist_le_iff_inner_le x₁ r₁ r₂).mp h1
    rw [inner_sub_left, real_inner_comm x₁ r₂, real_inner_comm x₁ r₁] at this
    linarith
  have h2' : inner ℝ x₂ r₂ - (1 / 2 : ℝ) * ‖r₂‖ ^ 2 ≥ inner ℝ x₂ r₁ - (1 / 2 : ℝ) * ‖r₁‖ ^ 2 := by
    have := (dist_le_iff_inner_le x₂ r₂ r₁).mp h2
    rw [inner_sub_left, real_inner_comm x₂ r₁, real_inner_comm x₂ r₂] at this
    linarith
  have hsum : 0 ≤ inner ℝ (x₂ - x₁) (r₂ - r₁) := by
    have hexp : inner ℝ (x₂ - x₁) (r₂ - r₁) =
        (inner ℝ x₂ r₂ - inner ℝ x₂ r₁) + (inner ℝ x₁ r₁ - inner ℝ x₁ r₂) := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring
    linarith
  -- Decompose `x₂ - x₁ = s • e₁` using `inner (x₂ - x₁) e₂ = 0`.
  have hdiff_e₂ : inner ℝ (x₂ - x₁) e₂ = 0 := by
    have : x₂ - x₁ = (x₂ - o) - (x₁ - o) := by abel
    rw [this, inner_sub_left, ht, sub_self]
  let s : ℝ := inner ℝ (x₂ - x₁) e₁
  have hx_eq : x₂ - x₁ = s • e₁ := by
    have hv : inner ℝ ((x₂ - x₁) - s • e₁) e₁ = 0 := by
      rw [inner_sub_left, real_inner_smul_left, hf.inner_e₁_e₁, mul_one]; simp [s]
    have hw : inner ℝ ((x₂ - x₁) - s • e₁) e₂ = 0 := by
      rw [inner_sub_left, real_inner_smul_left, hf.orth, mul_zero, hdiff_e₂, sub_self]
    have hnorm_zero : ‖(x₂ - x₁) - s • e₁‖ ^ 2 = 0 := by
      set u := (x₂ - x₁) - s • e₁
      have hdecomp : u = inner ℝ u e₁ • e₁ + inner ℝ u e₂ • e₂ := by
        have hrot : e₂ = rot90 e₁ ∨ e₂ = -rot90 e₁ := by
          have hc := eq_smul_rot90_of_inner_eq_zero hf.norm_e₁ hf.orth
          set c := inner ℝ (rot90 e₁) e₂
          have hc_sq : c ^ 2 = 1 := by
            have := congrArg (fun v => ‖v‖) hc
            rw [norm_smul, Real.norm_eq_abs, norm_rot90, hf.norm_e₁, mul_one, hf.norm_e₂] at this
            nlinarith [sq_abs c]
          rcases sq_eq_one_iff.mp hc_sq with hc1 | hc1
          · left; rw [hc1, one_smul] at hc; exact hc
          · right; rw [hc1, neg_one_smul] at hc; exact hc
        rcases hrot with rfl | rfl
        · have hd := plane_orthonormal_decomp hf.norm_e₁ u
          rw [real_inner_comm u e₁, real_inner_comm u (rot90 e₁)] at hd
          exact hd
        · have hd := plane_orthonormal_decomp hf.norm_e₁ u
          rw [real_inner_comm u e₁, real_inner_comm u (rot90 e₁)] at hd
          simpa [inner_neg_right, neg_smul, smul_neg] using hd
      rw [hv, hw, zero_smul, zero_smul, add_zero] at hdecomp
      rw [hdecomp, norm_zero, zero_pow (by norm_num)]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_zero))
  rw [hx_eq, real_inner_smul_left, real_inner_comm (r₂ - r₁) e₁] at hsum
  rw [hx_eq, real_inner_smul_left, hf.inner_e₁_e₁, mul_one]
  exact hsum

/-- For any monotone function `G : ℝ → ℝ` and `f(q) = G (inner ℝ q e₁)`, the half-open
intervals `Ioc (min (f e.pSite) (f e.qSite)) (max (f e.pSite) (f e.qSite))` of distinct
crossing edges are pairwise disjoint. -/
theorem crossing_Ioc_pairwiseDisjoint_of_monotone {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {z : Plane} {R : ℝ} (hR : 0 ≤ R)
    {o e₁ e₂ : Plane} (hf : IsOrthoFrame e₁ e₂) {s₁ s₂ t₀ : ℝ}
    (G : ℝ → ℝ) (hG : Monotone G) :
    (crossingEdges p hlf hcov z R hR o e₁ e₂ s₁ s₂ t₀ : Set (VoronoiEdge (sites p))).PairwiseDisjoint
      (fun e => Set.Ioc
        (min (G (inner ℝ e.pSite e₁)) (G (inner ℝ e.qSite e₁)))
        (max (G (inner ℝ e.pSite e₁)) (G (inner ℝ e.qSite e₁)))) := by
  intro ea hea eb heb hne
  obtain ⟨_, sa, _, hsa_open⟩ :=
    (mem_crossingEdges p hlf hcov z R hR o e₁ e₂ s₁ s₂ t₀).mp hea
  obtain ⟨_, sb, _, hsb_open⟩ :=
    (mem_crossingEdges p hlf hcov z R hR o e₁ e₂ s₁ s₂ t₀).mp heb
  have hdisj_seg := voronoiOpenSeg_disjoint_of_ne p hlf hcov hne
  have hs_ne : sa ≠ sb := fun heq =>
    Set.disjoint_left.mp hdisj_seg hsa_open (heq ▸ hsb_open)
  have hva := ea.mem_voronoiCells_of_mem_seg (openSegment_subset_segment ℝ _ _ hsa_open)
  have hvb := eb.mem_voronoiCells_of_mem_seg (openSegment_subset_segment ℝ _ _ hsb_open)
  have hord : ∀ r₁ r₂ : Plane,
      r₁ ∈ ({ea.pSite, ea.qSite} : Set Plane) →
      r₂ ∈ ({eb.pSite, eb.qSite} : Set Plane) →
      (sa < sb → inner ℝ r₁ e₁ ≤ inner ℝ r₂ e₁) ∧
      (sb < sa → inner ℝ r₂ e₁ ≤ inner ℝ r₁ e₁) := by
    intro r₁ r₂ hr₁ hr₂
    have hr₁S : r₁ ∈ sites p := by rcases hr₁ with rfl | rfl; exact ea.hpS; exact ea.hqS
    have hr₂S : r₂ ∈ sites p := by rcases hr₂ with rfl | rfl; exact eb.hpS; exact eb.hqS
    have hv₁ : framePt o e₁ e₂ sa t₀ ∈ voronoiCell (sites p) r₁ := by
      rcases hr₁ with rfl | rfl; exact hva.1; exact hva.2
    have hv₂ : framePt o e₁ e₂ sb t₀ ∈ voronoiCell (sites p) r₂ := by
      rcases hr₂ with rfl | rfl; exact hvb.1; exact hvb.2
    have hmono := voronoi_frame_monotonicity hf hr₁S hr₂S hv₁ hv₂
      ((hf.inner_framePt_sub_e₂ o sa t₀).trans (hf.inner_framePt_sub_e₂ o sb t₀).symm)
    have hdiff_s : inner ℝ (framePt o e₁ e₂ sb t₀ - framePt o e₁ e₂ sa t₀) e₁ = sb - sa := by
      rw [show framePt o e₁ e₂ sb t₀ - framePt o e₁ e₂ sa t₀ =
        (framePt o e₁ e₂ sb t₀ - o) - (framePt o e₁ e₂ sa t₀ - o) by abel,
        inner_sub_left, hf.inner_framePt_sub_e₁, hf.inner_framePt_sub_e₁]
    rw [hdiff_s, inner_sub_left] at hmono
    exact ⟨fun hlt => by nlinarith, fun hgt => by nlinarith⟩
  rcases lt_or_gt_of_ne hs_ne with hlt | hgt
  · have hle : max (G (inner ℝ ea.pSite e₁)) (G (inner ℝ ea.qSite e₁)) ≤
        min (G (inner ℝ eb.pSite e₁)) (G (inner ℝ eb.qSite e₁)) := by
      refine max_le ?_ ?_
      · exact le_min (hG ((hord ea.pSite eb.pSite (Or.inl rfl) (Or.inl rfl)).1 hlt))
                     (hG ((hord ea.pSite eb.qSite (Or.inl rfl) (Or.inr rfl)).1 hlt))
      · exact le_min (hG ((hord ea.qSite eb.pSite (Or.inr rfl) (Or.inl rfl)).1 hlt))
                     (hG ((hord ea.qSite eb.qSite (Or.inr rfl) (Or.inr rfl)).1 hlt))
    show Disjoint _ _
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    linarith [hx₁.2, hx₂.1]
  · have hle : max (G (inner ℝ eb.pSite e₁)) (G (inner ℝ eb.qSite e₁)) ≤
        min (G (inner ℝ ea.pSite e₁)) (G (inner ℝ ea.qSite e₁)) := by
      refine max_le ?_ ?_
      · exact le_min (hG ((hord ea.pSite eb.pSite (Or.inl rfl) (Or.inl rfl)).2 hgt))
                     (hG ((hord ea.qSite eb.pSite (Or.inr rfl) (Or.inl rfl)).2 hgt))
      · exact le_min (hG ((hord ea.pSite eb.qSite (Or.inl rfl) (Or.inr rfl)).2 hgt))
                     (hG ((hord ea.qSite eb.qSite (Or.inr rfl) (Or.inr rfl)).2 hgt))
    show Disjoint _ _
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    linarith [hx₁.1, hx₂.2]

/-- Exact sum identity for a monotone function `f(q) = G (inner ℝ q e₁)` along a
general-position segment whose endpoints do not lie in the open Voronoi segment of
any crossing edge:
`∑ e ∈ crossingEdges, |f e.qSite - f e.pSite| = f p_b - f p_a`. -/
theorem sum_crossing_eq_sub_of_monotone {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {z : Plane} {R : ℝ} (hR : 0 ≤ R)
    {o e₁ e₂ : Plane} (hf : IsOrthoFrame e₁ e₂) {s₁ s₂ t₀ : ℝ}
    (hs₁₂ : s₁ < s₂)
    (hseg_in : ∀ s ∈ Set.Icc s₁ s₂, framePt o e₁ e₂ s t₀ ∈ Metric.closedBall z R)
    (hgp : IsGeneralPosLine p hlf hcov o e₂ z R hR t₀)
    {p_a p_b : Plane}
    (hpa : p_a ∈ nearestSites p hlf hcov (framePt o e₁ e₂ s₁ t₀))
    (hpb : p_b ∈ nearestSites p hlf hcov (framePt o e₁ e₂ s₂ t₀))
    (hend₁ : ∀ e ∈ crossingEdges p hlf hcov z R hR o e₁ e₂ s₁ s₂ t₀,
      framePt o e₁ e₂ s₁ t₀ ∉ e.voronoiOpenSeg)
    (hend₂ : ∀ e ∈ crossingEdges p hlf hcov z R hR o e₁ e₂ s₁ s₂ t₀,
      framePt o e₁ e₂ s₂ t₀ ∉ e.voronoiOpenSeg)
    (G : ℝ → ℝ) (hG : Monotone G) :
    ∑ e ∈ crossingEdges p hlf hcov z R hR o e₁ e₂ s₁ s₂ t₀,
        |G (inner ℝ e.qSite e₁) - G (inner ℝ e.pSite e₁)| =
      G (inner ℝ p_b e₁) - G (inner ℝ p_a e₁) := by
  let f : Plane → ℝ := fun q => G (inner ℝ q e₁)
  let C := crossingEdges p hlf hcov z R hR o e₁ e₂ s₁ s₂ t₀
  let I : VoronoiEdge (sites p) → Set ℝ := fun e =>
    Set.Ioc (min (f e.pSite) (f e.qSite)) (max (f e.pSite) (f e.qSite))
  have hpa_spec := (mem_nearestSites p hlf hcov (framePt o e₁ e₂ s₁ t₀)).mp hpa
  have hpb_spec := (mem_nearestSites p hlf hcov (framePt o e₁ e₂ s₂ t₀)).mp hpb
  have hab_le : f p_a ≤ f p_b := by
    have hmono := voronoi_frame_monotonicity hf hpa_spec.1 hpb_spec.1 hpa_spec.2 hpb_spec.2
      ((hf.inner_framePt_sub_e₂ o s₁ t₀).trans (hf.inner_framePt_sub_e₂ o s₂ t₀).symm)
    have hdiff_s : inner ℝ (framePt o e₁ e₂ s₂ t₀ - framePt o e₁ e₂ s₁ t₀) e₁ = s₂ - s₁ := by
      rw [show framePt o e₁ e₂ s₂ t₀ - framePt o e₁ e₂ s₁ t₀ =
        (framePt o e₁ e₂ s₂ t₀ - o) - (framePt o e₁ e₂ s₁ t₀ - o) by abel,
        inner_sub_left, hf.inner_framePt_sub_e₁, hf.inner_framePt_sub_e₁]
    rw [hdiff_s, inner_sub_left] at hmono
    exact hG (by nlinarith)
  have hge : f p_b - f p_a ≤ ∑ e ∈ C, |f e.qSite - f e.pSite| := by
    have := abs_sub_le_sum_crossing p hlf hcov hR hf hs₁₂.le hseg_in hgp hpa hpb f
    rwa [abs_of_nonneg (sub_nonneg.mpr hab_le)] at this
  have hle : ∑ e ∈ C, |f e.qSite - f e.pSite| ≤ f p_b - f p_a := by
    have hdisj := crossing_Ioc_pairwiseDisjoint_of_monotone p hlf hcov (z := z) hR (o := o) hf
      (s₁ := s₁) (s₂ := s₂) (t₀ := t₀) G hG
    have hmeas : ∀ e ∈ C, MeasurableSet (I e) := fun _ _ => measurableSet_Ioc
    have hsub : (⋃ e ∈ C, I e) ⊆ Set.Ioc (f p_a) (f p_b) := by
      intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨e, he, hxe⟩
      obtain ⟨_, s, hs, hs_open⟩ := (mem_crossingEdges p hlf hcov z R hR o e₁ e₂ s₁ s₂ t₀).mp he
      have hs_gt : s₁ < s := lt_of_le_of_ne hs.1 (fun heq => hend₁ e he (heq ▸ hs_open))
      have hs_lt : s < s₂ := lt_of_le_of_ne hs.2 (fun heq => hend₂ e he (heq ▸ hs_open))
      have hvs := e.mem_voronoiCells_of_mem_seg (openSegment_subset_segment ℝ _ _ hs_open)
      have hlo_site : ∀ r ∈ ({e.pSite, e.qSite} : Set Plane), f p_a ≤ f r := by
        intro r hr
        have hrS : r ∈ sites p := by rcases hr with rfl | rfl; exact e.hpS; exact e.hqS
        have hvr : framePt o e₁ e₂ s t₀ ∈ voronoiCell (sites p) r := by
          rcases hr with rfl | rfl; exact hvs.1; exact hvs.2
        have hm := voronoi_frame_monotonicity hf hpa_spec.1 hrS hpa_spec.2 hvr
          ((hf.inner_framePt_sub_e₂ o s₁ t₀).trans (hf.inner_framePt_sub_e₂ o s t₀).symm)
        have hdiff_s : inner ℝ (framePt o e₁ e₂ s t₀ - framePt o e₁ e₂ s₁ t₀) e₁ = s - s₁ := by
          rw [show framePt o e₁ e₂ s t₀ - framePt o e₁ e₂ s₁ t₀ =
            (framePt o e₁ e₂ s t₀ - o) - (framePt o e₁ e₂ s₁ t₀ - o) by abel,
            inner_sub_left, hf.inner_framePt_sub_e₁, hf.inner_framePt_sub_e₁]
        rw [hdiff_s, inner_sub_left] at hm
        exact hG (by nlinarith)
      have hhi_site : ∀ r ∈ ({e.pSite, e.qSite} : Set Plane), f r ≤ f p_b := by
        intro r hr
        have hrS : r ∈ sites p := by rcases hr with rfl | rfl; exact e.hpS; exact e.hqS
        have hvr : framePt o e₁ e₂ s t₀ ∈ voronoiCell (sites p) r := by
          rcases hr with rfl | rfl; exact hvs.1; exact hvs.2
        have hm := voronoi_frame_monotonicity hf hrS hpb_spec.1 hvr hpb_spec.2
          ((hf.inner_framePt_sub_e₂ o s t₀).trans (hf.inner_framePt_sub_e₂ o s₂ t₀).symm)
        have hdiff_s : inner ℝ (framePt o e₁ e₂ s₂ t₀ - framePt o e₁ e₂ s t₀) e₁ = s₂ - s := by
          rw [show framePt o e₁ e₂ s₂ t₀ - framePt o e₁ e₂ s t₀ =
            (framePt o e₁ e₂ s₂ t₀ - o) - (framePt o e₁ e₂ s t₀ - o) by abel,
            inner_sub_left, hf.inner_framePt_sub_e₁, hf.inner_framePt_sub_e₁]
        rw [hdiff_s, inner_sub_left] at hm
        exact hG (by nlinarith)
      have hmin_ge : f p_a ≤ min (f e.pSite) (f e.qSite) :=
        le_min (hlo_site e.pSite (Or.inl rfl)) (hlo_site e.qSite (Or.inr rfl))
      have hmax_le : max (f e.pSite) (f e.qSite) ≤ f p_b :=
        max_le (hhi_site e.pSite (Or.inl rfl)) (hhi_site e.qSite (Or.inr rfl))
      exact ⟨lt_of_le_of_lt hmin_ge hxe.1, le_trans hxe.2 hmax_le⟩
    have hvol_le : ∑ e ∈ C, MeasureTheory.volume (I e) ≤
        MeasureTheory.volume (Set.Ioc (f p_a) (f p_b)) := by
      rw [← MeasureTheory.measure_biUnion_finset hdisj hmeas]
      exact MeasureTheory.measure_mono hsub
    have hvol_lhs : ∑ e ∈ C, MeasureTheory.volume (I e) =
        ENNReal.ofReal (∑ e ∈ C, |f e.qSite - f e.pSite|) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [I, Real.volume_Ioc]
      congr 1
      rcases le_total (f e.pSite) (f e.qSite) with h | h
      · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
      · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    rw [hvol_lhs, Real.volume_Ioc] at hvol_le
    exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hab_le)).mp hvol_le
  exact le_antisymm hle hge

end FejesToth
