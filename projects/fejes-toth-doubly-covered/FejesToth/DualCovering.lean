module

public import FejesToth.VoronoiEdges
public import FejesToth.DualCellArea
public import FejesToth.MainChain
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# FejesToth.DualCovering

Real dual-cell covering of the plane, local finiteness, boundary classification,
and strict interior points for a locally finite unit-disk cover `p : ι → Plane`.
-/

namespace FejesToth

open FejesToth.DualCellArea FejesToth.MainChain

universe u

/-! ## 1. Real Voronoi Vertices, Dual Polygons, and Local Finiteness -/

/-- A point `c : Plane` is a real Voronoi vertex if at least `3` distinct sites
achieve the minimum distance to `c`. -/
def IsRealVertex {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (c : Plane) : Prop :=
  3 ≤ (nearestSites p hlf hcov c).card

/-- The real dual polygon (Delaunay cell) at `c`, matching `dualPolygon`. -/
noncomputable def realDualPolygon {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (c : Plane) : Set Plane :=
  dualPolygon p hlf hcov c

lemma realDualPolygon_subset_closedBall {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (c : Plane) :
    realDualPolygon p hlf hcov c ⊆ Metric.closedBall c 1 := by
  obtain ⟨R_c, _, _, hsub, hball⟩ := dualPolygon_subset_closedBall p hlf hcov c
  exact hsub.trans hball

/-- Local nearest-site lemma: near any point `c`, all nearest sites of `y`
already belong to `nearestSites c`. -/
theorem exists_ball_nearestSites_subset {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (c : Plane) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ y ∈ Metric.ball c ε, nearestSites p hlf hcov y ⊆ nearestSites p hlf hcov c := by
  classical
  obtain ⟨s₀, hs₀⟩ := nearestSites_nonempty p hlf hcov c
  obtain ⟨hs₀_site, hcs₀_v⟩ := (mem_nearestSites p hlf hcov c).mp hs₀
  have hcs₀_le : dist c s₀ ≤ 1 :=
    voronoiCell_subset_closedBall p s₀ hcov hcs₀_v
  let S := activeSitesInBall p hlf hcov c 1 (by norm_num)
  let F := S.filter (fun q => q ∉ nearestSites p hlf hcov c)
  have hgap : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∀ q ∈ F, dist c s₀ + 2 * ε ≤ dist c q := by
    by_cases hF : F.Nonempty
    · obtain ⟨q₀, hq₀, hmin⟩ := Finset.exists_min_image F (fun q => dist c q) hF
      have hq₀_mem := Finset.mem_filter.mp hq₀
      have hq₀_site : q₀ ∈ sites p :=
        ((mem_activeSitesInBall p hlf hcov c 1 (by norm_num)).mp hq₀_mem.1).1
      have hlt : dist c s₀ < dist c q₀ := by
        have hle : dist c s₀ ≤ dist c q₀ := hcs₀_v q₀ hq₀_site
        rcases lt_or_eq_of_le hle with h | heq
        · exact h
        · exfalso; apply hq₀_mem.2
          rw [mem_nearestSites]
          exact ⟨hq₀_site, fun q hq => by rw [← heq]; exact hcs₀_v q hq⟩
      refine ⟨min (1 / 2) ((dist c q₀ - dist c s₀) / 2),
        lt_min (by norm_num) (by linarith), min_le_left _ _, ?_⟩
      intro q hq
      have hle_min : min (1 / 2) ((dist c q₀ - dist c s₀) / 2) ≤
          (dist c q₀ - dist c s₀) / 2 := min_le_right _ _
      linarith [hmin q hq]
    · exact ⟨1 / 2, by norm_num, le_rfl, fun q hq => (hF ⟨q, hq⟩).elim⟩
  obtain ⟨ε, hε_pos, hε_le, hε_gap⟩ := hgap
  refine ⟨ε, hε_pos, ?_⟩
  intro y hy q hq
  rw [Metric.mem_ball] at hy
  obtain ⟨hq_site, hyq_v⟩ := (mem_nearestSites p hlf hcov y).mp hq
  have h1 : dist y q ≤ dist y s₀ := hyq_v s₀ hs₀_site
  have h2 : dist y s₀ ≤ dist y c + dist c s₀ := dist_triangle y c s₀
  have h3 : dist c q ≤ dist c y + dist y q := dist_triangle c y q
  rw [dist_comm c y] at h3
  have hcq_lt : dist c q < dist c s₀ + 2 * ε := by linarith
  have hqS : q ∈ S := by
    rw [mem_activeSitesInBall]
    refine ⟨hq_site, ?_⟩
    rw [dist_comm]
    linarith
  by_contra hnot
  have hqF : q ∈ F := Finset.mem_filter.mpr ⟨hqS, hnot⟩
  linarith [hε_gap q hqF]

/-- Every real Voronoi vertex has at least one incident real Voronoi edge. -/
theorem exists_incidentEdge_of_isRealVertex {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {c : Plane} (hvert : IsRealVertex p hlf hcov c) :
    (incidentEdges p hlf hcov c).Nonempty := by
  classical
  have hcard : 3 ≤ (nearestSites p hlf hcov c).card := hvert
  obtain ⟨R_c, hR0, _, hsphere⟩ := nearestSites_subset_sphere p hlf hcov c
  have hR_eq : ∀ q ∈ nearestSites p hlf hcov c, dist c q = R_c := by
    intro q hq
    have := hsphere hq
    rw [Metric.mem_sphere, dist_comm] at this
    exact this
  -- Pick three distinct nearest sites so we can pick a non-antipodal pair (s, t).
  obtain ⟨s, hs⟩ := nearestSites_nonempty p hlf hcov c
  have hcard_erase : 2 ≤ ((nearestSites p hlf hcov c).erase s).card := by
    rw [Finset.card_erase_of_mem hs]; omega
  obtain ⟨t₁, ht₁_e, t₂, ht₂_e, ht₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < ((nearestSites p hlf hcov c).erase s).card)
  have ht₁ : t₁ ∈ nearestSites p hlf hcov c := Finset.mem_of_mem_erase ht₁_e
  have hst₁ : s ≠ t₁ := (Finset.ne_of_mem_erase ht₁_e).symm
  have ht₂ : t₂ ∈ nearestSites p hlf hcov c := Finset.mem_of_mem_erase ht₂_e
  have hst₂ : s ≠ t₂ := (Finset.ne_of_mem_erase ht₂_e).symm
  have hR_pos : 0 < R_c := by
    by_contra hnot
    have hR0' : R_c = 0 := le_antisymm (not_lt.mp hnot) hR0
    have hs_c : s = c := dist_eq_zero.mp (by rw [dist_comm, hR_eq s hs, hR0'])
    have ht_c : t₁ = c := dist_eq_zero.mp (by rw [dist_comm, hR_eq t₁ ht₁, hR0'])
    exact hst₁ (hs_c.trans ht_c.symm)
  -- Choose t ∈ {t₁, t₂} not antipodal to s relative to c.
  have ht_ex : ∃ t ∈ nearestSites p hlf hcov c, s ≠ t ∧ (s - c) + (t - c) ≠ 0 := by
    by_cases hanti : (s - c) + (t₁ - c) = 0
    · refine ⟨t₂, ht₂, hst₂, ?_⟩
      intro hanti₂
      apply ht₁₂
      have : t₁ - c = t₂ - c := by
        calc t₁ - c = -(s - c) := eq_neg_of_add_eq_zero_right hanti
          _ = t₂ - c := (eq_neg_of_add_eq_zero_right hanti₂).symm
      exact sub_left_injective this
    · exact ⟨t₁, ht₁, hst₁, hanti⟩
  obtain ⟨t, ht, hst, hnonanti⟩ := ht_ex
  let others : Finset Plane := (nearestSites p hlf hcov c).erase s
  have hothers_ne : others.Nonempty := ⟨t, Finset.mem_erase.mpr ⟨hst.symm, ht⟩⟩
  let v : ℝ → Plane := fun θ => (1 - θ) • (s - c) + θ • (t - c)
  have hv_ne : ∀ θ ∈ Set.Icc (0 : ℝ) 1, v θ ≠ 0 := by
    intro θ ⟨h0, h1⟩ hzero
    have hnorm_s : ‖s - c‖ = R_c := by rw [← dist_eq_norm, dist_comm]; exact hR_eq s hs
    have hnorm_t : ‖t - c‖ = R_c := by rw [← dist_eq_norm, dist_comm]; exact hR_eq t ht
    have hnorm_eq : (1 - θ) * R_c = θ * R_c := by
      have : (1 - θ) • (s - c) = -(θ • (t - c)) := eq_neg_of_add_eq_zero_left hzero
      have h := congrArg norm this
      rw [norm_smul, norm_neg, norm_smul, Real.norm_of_nonneg (by linarith),
        Real.norm_of_nonneg h0, hnorm_s, hnorm_t] at h
      exact h
    have hθ_half : θ = 1 / 2 := by nlinarith
    rw [hθ_half] at hzero
    have : ((1 : ℝ) / 2) • ((s - c) + (t - c)) = 0 := by
      dsimp only [v] at hzero
      rw [smul_add]; convert hzero using 1; norm_num
    exact hnonanti ((smul_eq_zero.mp this).resolve_left (by norm_num))
  -- Define continuous function f(θ) = max_{q ∈ others} ⟪q - c, v(θ)⟫ - ⟪s - c, v(θ)⟫.
  let g : Plane → ℝ → ℝ := fun q θ => inner ℝ (q - c) (v θ)
  let f : ℝ → ℝ := fun θ => others.sup' hothers_ne (fun q => g q θ) - g s θ
  have hf_cont : Continuous f := by
    have hv_cont : Continuous v :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hgs_cont : Continuous (g s) := continuous_const.inner hv_cont
    have hsup_cont : Continuous (fun θ => others.sup' hothers_ne (fun q => g q θ)) := by
      have haux : ∀ (S : Finset Plane) (hS : S.Nonempty),
          Continuous (fun θ => S.sup' hS (fun q => g q θ)) := by
        intro S hS
        induction S using Finset.cons_induction with
        | empty => exact (Finset.not_nonempty_empty hS).elim
        | cons a u ha ih =>
          by_cases hu : u.Nonempty
          · have : (fun θ => (Finset.cons a u ha).sup' hS (fun q => g q θ)) =
                fun θ => max (g a θ) (u.sup' hu (fun q => g q θ)) := by
              ext θ; exact Finset.sup'_cons hu (fun q => g q θ)
            rw [this]
            exact (continuous_const.inner hv_cont).max (ih hu)
          · have hu_e : u = ∅ := Finset.not_nonempty_iff_eq_empty.mp hu
            subst hu_e
            have : (fun θ => (Finset.cons a ∅ ha).sup' hS (fun q => g q θ)) = g a := by
              ext θ; simp
            rw [this]; exact continuous_const.inner hv_cont
      exact haux others hothers_ne
    exact hsup_cont.sub hgs_cont
  -- Strict inequality helper on the sphere: q ≠ r → ⟪q - c, r - c⟫ < R_c^2.
  have hinner_lt : ∀ q ∈ nearestSites p hlf hcov c, ∀ r ∈ nearestSites p hlf hcov c,
      q ≠ r → inner ℝ (q - c) (r - c) < R_c ^ 2 := by
    intro q hq r hr hqr
    have hnq : ‖q - c‖ = R_c := by rw [← dist_eq_norm, dist_comm]; exact hR_eq q hq
    have hnr : ‖r - c‖ = R_c := by rw [← dist_eq_norm, dist_comm]; exact hR_eq r hr
    have hpos : 0 < ‖q - r‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hqr))
    have hsub : q - r = (q - c) - (r - c) := by abel
    rw [hsub, norm_sub_sq_real, hnq, hnr] at hpos
    linarith
  have hf0_lt : f 0 < 0 := by
    have hv0 : v 0 = s - c := by simp [v]
    have hgs0 : g s 0 = R_c ^ 2 := by
      dsimp only [g]; rw [hv0, real_inner_self_eq_norm_sq, ← dist_eq_norm, dist_comm, hR_eq s hs]
    have hsup_lt : others.sup' hothers_ne (fun q => g q 0) < R_c ^ 2 := by
      rw [Finset.sup'_lt_iff]
      intro q hq
      dsimp only [g]; rw [hv0]
      exact hinner_lt q (Finset.mem_of_mem_erase hq) s hs (Finset.ne_of_mem_erase hq)
    dsimp only [f]; linarith
  have hf1_gt : 0 < f 1 := by
    have hv1 : v 1 = t - c := by simp [v]
    have hgt1 : g t 1 = R_c ^ 2 := by
      dsimp only [g]; rw [hv1, real_inner_self_eq_norm_sq, ← dist_eq_norm, dist_comm, hR_eq t ht]
    have hgs1 : g s 1 < R_c ^ 2 := by
      dsimp only [g]; rw [hv1]
      exact hinner_lt s hs t ht hst
    have hle : g t 1 ≤ others.sup' hothers_ne (fun q => g q 1) :=
      Finset.le_sup' (fun q => g q 1) (Finset.mem_erase.mpr ⟨hst.symm, ht⟩)
    dsimp only [f]; linarith
  have h0_mem : (0 : ℝ) ∈ f '' Set.Icc 0 1 := by
    have hivt := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hf_cont.continuousOn
    exact hivt ⟨le_of_lt hf0_lt, le_of_lt hf1_gt⟩
  obtain ⟨θ, hθ_Icc, hθ_eq⟩ := h0_mem
  obtain ⟨q, hq_o, hq_sup⟩ := Finset.exists_mem_eq_sup' hothers_ne (fun q => g q θ)
  have hq : q ∈ nearestSites p hlf hcov c := Finset.mem_of_mem_erase hq_o
  have hsq : s ≠ q := (Finset.ne_of_mem_erase hq_o).symm
  have hmax_s : ∀ r ∈ nearestSites p hlf hcov c, g r θ ≤ g s θ := by
    intro r hr
    by_cases hrs : r = s
    · rw [hrs]
    · have hr_o : r ∈ others := Finset.mem_erase.mpr ⟨hrs, hr⟩
      have h1 : g r θ ≤ others.sup' hothers_ne (fun q => g q θ) :=
        Finset.le_sup' (fun q => g q θ) hr_o
      dsimp only [f] at hθ_eq
      linarith
  have hgs_eq_gq : g s θ = g q θ := by
    dsimp only [f] at hθ_eq; linarith
  -- Scale v θ into Metric.ball c ε so nearestSites y ⊆ nearestSites c.
  obtain ⟨ε, hε_pos, hε_sub⟩ := exists_ball_nearestSites_subset p hlf hcov c
  have hvθ_ne : v θ ≠ 0 := hv_ne θ hθ_Icc
  have hvθ_pos : 0 < ‖v θ‖ := norm_pos_iff.mpr hvθ_ne
  let δ : ℝ := ε / (2 * ‖v θ‖)
  have hδ_pos : 0 < δ := div_pos hε_pos (by linarith)
  let y : Plane := c + δ • v θ
  have hy_ne : y ≠ c := by
    intro heq
    have : δ • v θ = 0 := by simpa [y] using sub_eq_zero.mpr heq
    exact hvθ_ne ((smul_eq_zero.mp this).resolve_left (ne_of_gt hδ_pos))
  have hy_ball : y ∈ Metric.ball c ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : y - c = δ • v θ := by simp [y]
    rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos)]
    have : δ * ‖v θ‖ = ε / 2 := by dsimp [δ]; field_simp [hvθ_pos.ne']
    linarith
  have hdist_le : ∀ r ∈ nearestSites p hlf hcov c, dist y s ≤ dist y r := by
    intro r hr
    have hsq_ineq : ‖y - s‖ ^ 2 ≤ ‖y - r‖ ^ 2 := by
      have hys : y - s = (y - c) - (s - c) := by abel
      have hyr : y - r = (y - c) - (r - c) := by abel
      have hns : ‖s - c‖ = R_c := by rw [← dist_eq_norm, dist_comm]; exact hR_eq s hs
      have hnr : ‖r - c‖ = R_c := by rw [← dist_eq_norm, dist_comm]; exact hR_eq r hr
      have hyc : y - c = δ • v θ := by simp [y]
      have hinner_ineq : inner ℝ (y - c) (r - c) ≤ inner ℝ (y - c) (s - c) := by
        rw [hyc, real_inner_smul_left, real_inner_smul_left,
          real_inner_comm (r - c) (v θ), real_inner_comm (s - c) (v θ)]
        exact mul_le_mul_of_nonneg_left (hmax_s r hr) (le_of_lt hδ_pos)
      rw [hys, hyr, norm_sub_sq_real (y - c) (s - c), norm_sub_sq_real (y - c) (r - c), hns, hnr]
      linarith
    rw [dist_eq_norm, dist_eq_norm]
    nlinarith [norm_nonneg (y - s), norm_nonneg (y - r)]
  have hy_in_s : y ∈ voronoiCell (sites p) s := by
    obtain ⟨r₀, hr₀⟩ := nearestSites_nonempty p hlf hcov y
    obtain ⟨hr₀_site, hyr₀_v⟩ := (mem_nearestSites p hlf hcov y).mp hr₀
    have hr₀_c : r₀ ∈ nearestSites p hlf hcov c := hε_sub y hy_ball hr₀
    intro u hu
    exact le_trans (hdist_le r₀ hr₀_c) (hyr₀_v u hu)
  have hy_in_q : y ∈ voronoiCell (sites p) q := by
    have hsq_eq : dist y q = dist y s := by
      have hsq_eq' : ‖y - q‖ ^ 2 = ‖y - s‖ ^ 2 := by
        have hys : y - s = (y - c) - (s - c) := by abel
        have hyq : y - q = (y - c) - (q - c) := by abel
        have hns : ‖s - c‖ = R_c := by rw [← dist_eq_norm, dist_comm]; exact hR_eq s hs
        have hnq : ‖q - c‖ = R_c := by rw [← dist_eq_norm, dist_comm]; exact hR_eq q hq
        have hyc : y - c = δ • v θ := by simp [y]
        have hinner_eq : inner ℝ (y - c) (q - c) = inner ℝ (y - c) (s - c) := by
          rw [hyc, real_inner_smul_left, real_inner_smul_left,
            real_inner_comm (q - c) (v θ), real_inner_comm (s - c) (v θ)]
          exact congrArg (δ * ·) hgs_eq_gq.symm
        rw [hys, hyq, norm_sub_sq_real (y - c) (q - c), norm_sub_sq_real (y - c) (s - c), hns, hnq, hinner_eq]
      rw [dist_eq_norm, dist_eq_norm]
      nlinarith [norm_nonneg (y - q), norm_nonneg (y - s)]
    intro u hu
    rw [hsq_eq]; exact hy_in_s u hu
  obtain ⟨e, he, _⟩ :=
    incidentEdges_complete p hlf hcov hcard s hs q hq hsq ⟨y, hy_ne, hy_in_s, hy_in_q⟩
  exact ⟨e, he⟩

/-- All real Voronoi vertices contained in `Metric.closedBall z R`. -/
noncomputable def realVerticesInBall {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (z : Plane) (R : ℝ) (hR : 0 ≤ R) : Finset Plane := by
  classical
  exact ((edgesTouchingBall p hlf hcov z R hR).biUnion (fun e => {e.cMinus, e.cPlus})).filter
    (fun c => c ∈ Metric.closedBall z R)

/-- Every real Voronoi vertex in `Metric.closedBall z R` belongs to `realVerticesInBall`. -/
theorem mem_realVerticesInBall_of_isRealVertex {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {z c : Plane} {R : ℝ} (hR : 0 ≤ R)
    (hc_ball : c ∈ Metric.closedBall z R)
    (hc_vert : IsRealVertex p hlf hcov c) :
    c ∈ realVerticesInBall p hlf hcov z R hR := by
  classical
  obtain ⟨e, he⟩ := exists_incidentEdge_of_isRealVertex p hlf hcov hc_vert
  have hc_end : e.cMinus = c ∨ e.cPlus = c := (mem_incidentEdges_iff p hlf hcov c).mp he
  have he_ball : e ∈ edgesTouchingBall p hlf hcov z R hR := by
    rw [mem_edgesTouchingBall]
    left
    refine ⟨c, ?_, hc_ball⟩
    rcases hc_end with h | h
    · rw [← h]; exact left_mem_segment ℝ _ _
    · rw [← h]; exact right_mem_segment ℝ _ _
  simp only [realVerticesInBall, Finset.mem_filter, Finset.mem_biUnion,
    Finset.mem_insert, Finset.mem_singleton]
  exact ⟨⟨e, he_ball, by rcases hc_end with h | h <;> simp [h]⟩, hc_ball⟩

/-- Every element of `realVerticesInBall` is a real Voronoi vertex. -/
theorem realVerticesInBall_isRealVertex {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {z c : Plane} {R : ℝ} (hR : 0 ≤ R)
    (hc : c ∈ realVerticesInBall p hlf hcov z R hR) :
    IsRealVertex p hlf hcov c := by
  classical
  simp only [realVerticesInBall, Finset.mem_filter, Finset.mem_biUnion,
    Finset.mem_insert, Finset.mem_singleton] at hc
  obtain ⟨⟨e, he, hcm | hcp⟩, _⟩ := hc
  · rw [hcm]; exact (edgesTouchingBall_vertices_real p hlf hcov z R hR he).1
  · rw [hcp]; exact (edgesTouchingBall_vertices_real p hlf hcov z R hR he).2

/-- Local finiteness of real dual polygons: only finitely many real vertices `c`
have `realDualPolygon c` intersecting any closed ball `Metric.closedBall z R`. -/
theorem realDualPolygon_locallyFinite {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (z : Plane) (R : ℝ) (hR : 0 ≤ R) :
    { c : Plane | IsRealVertex p hlf hcov c ∧
      (realDualPolygon p hlf hcov c ∩ Metric.closedBall z R).Nonempty }.Finite := by
  refine (realVerticesInBall p hlf hcov z (R + 1) (by linarith)).finite_toSet.subset ?_
  rintro c ⟨hc_vert, w, hw_P, hw_ball⟩
  have hw_c : dist w c ≤ 1 := Metric.mem_closedBall.mp (realDualPolygon_subset_closedBall p hlf hcov c hw_P)
  have hw_z : dist w z ≤ R := Metric.mem_closedBall.mp hw_ball
  have hc_ball : c ∈ Metric.closedBall z (R + 1) := by
    rw [Metric.mem_closedBall]
    have htri := dist_triangle c w z
    rw [dist_comm c w] at htri
    linarith
  exact mem_realVerticesInBall_of_isRealVertex p hlf hcov (by linarith) hc_ball hc_vert

/-! ## 2. Covering of `Plane` by Real Dual Polygons -/

/-- The shifted potential minimized by centers `c` with `z ∈ realDualPolygon c`. -/
noncomputable def fz {ι : Type u} (p : ι → Plane) (z y : Plane) : ℝ :=
  V (sites p) y - inner ℝ z y

/-- Quadratic lower bound: `fz z y ≥ ‖y - z‖² / 2 - ‖z‖² / 2 - 1 / 2`. -/
lemma fz_lower_bound {ι : Type u} (p : ι → Plane)
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (z y : Plane) :
    ‖y - z‖ ^ 2 / 2 - ‖z‖ ^ 2 / 2 - 1 / 2 ≤ fz p z y := by
  obtain ⟨i, hi⟩ := hcov y
  have hV : ‖y‖ ^ 2 / 2 - 1 / 2 ≤ V (sites p) y :=
    half_norm_sq_sub_half_le_V ⟨p i, ⟨i, rfl⟩, Metric.mem_closedBall.mp hi⟩
  have hns : ‖y - z‖ ^ 2 = ‖y‖ ^ 2 - 2 * inner ℝ y z + ‖z‖ ^ 2 := norm_sub_sq_real y z
  have hcomm : inner ℝ z y = inner ℝ y z := real_inner_comm y z
  unfold fz; linarith

/-- Upper bound at `z`: `fz z z ≤ -‖z‖² / 2`. -/
lemma fz_self_le {ι : Type u} (p : ι → Plane)
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (z : Plane) :
    fz p z z ≤ -‖z‖ ^ 2 / 2 := by
  obtain ⟨i, _⟩ := hcov 0
  have hne : (sites p).Nonempty := ⟨p i, ⟨i, rfl⟩⟩
  have hV : V (sites p) z ≤ ‖z‖ ^ 2 / 2 := V_le_half_norm_sq hne z
  have hself : inner ℝ z z = ‖z‖ ^ 2 := real_inner_self_eq_norm_sq z
  unfold fz; linarith

/-- Outside `Metric.closedBall z 1`, `fz z` is strictly larger than `fz z z`. -/
lemma fz_gt_self_of_one_lt_dist {ι : Type u} (p : ι → Plane)
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {z y : Plane} (h : 1 < dist y z) :
    fz p z z < fz p z y := by
  have hlow := fz_lower_bound p hcov z y
  have hself := fz_self_le p hcov z
  have hsq : 1 < ‖y - z‖ ^ 2 := by
    rw [← dist_eq_norm]
    nlinarith [dist_nonneg (x := y) (y := z)]
  linarith

/-- Continuity of `fz p z`. -/
lemma fz_continuous {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (z : Plane) :
    Continuous (fz p z) :=
  (V_continuous p hlf hcov).sub (continuous_const.inner continuous_id)

/-- Exact characterization: `z ∈ realDualPolygon c` iff `c` is a global minimizer of `fz z`. -/
theorem mem_realDualPolygon_iff_isMin_fz {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (c z : Plane) :
    z ∈ realDualPolygon p hlf hcov c ↔ ∀ y : Plane, fz p z c ≤ fz p z y := by
  constructor
  · intro hz y
    have hsup := dualPolygon_support_ineq p hlf hcov hz y
    rw [inner_sub_right] at hsup
    unfold fz; linarith
  · intro hmin
    by_contra hnot
    have hcomp : IsCompact (realDualPolygon p hlf hcov c) :=
      dualPolygon_isCompact p hlf hcov c
    have hne : (realDualPolygon p hlf hcov c).Nonempty := by
      obtain ⟨s, hs⟩ := nearestSites_nonempty p hlf hcov c
      exact ⟨s, subset_convexHull ℝ _ hs⟩
    obtain ⟨z₀, hz₀, hz₀_min⟩ :=
      hcomp.exists_isMinOn hne (continuous_id.dist continuous_const |>.continuousOn)
    let v : Plane := z - z₀
    have hv_ne : v ≠ 0 := by
      intro h0; exact hnot (by rwa [sub_eq_zero.mp h0])
    have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    -- Separation inequality: ⟪s - z₀, v⟫ ≤ 0 for all s ∈ nearestSites c.
    have hsep : ∀ s ∈ nearestSites p hlf hcov c, inner ℝ (s - z₀) v ≤ 0 := by
      intro s hs
      by_contra hpos_in
      have hin_pos : 0 < inner ℝ (s - z₀) v := lt_of_not_ge hpos_in
      have hs_P : s ∈ realDualPolygon p hlf hcov c := subset_convexHull ℝ _ hs
      have hconv : Convex ℝ (realDualPolygon p hlf hcov c) := dualPolygon_convex p hlf hcov c
      have hs_ne : s - z₀ ≠ 0 := by
        intro h0; rw [h0, inner_zero_left] at hin_pos; linarith
      let t : ℝ := min 1 (inner ℝ (s - z₀) v / (‖s - z₀‖ ^ 2))
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hin_pos (sq_pos_of_pos (norm_pos_iff.mpr hs_ne)))
      have ht_le1 : t ≤ 1 := min_le_left _ _
      have ht_le2 : t * ‖s - z₀‖ ^ 2 ≤ inner ℝ (s - z₀) v := by
        have h := min_le_right 1 (inner ℝ (s - z₀) v / ‖s - z₀‖ ^ 2)
        have hden : 0 < ‖s - z₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs_ne)
        have := mul_le_mul_of_nonneg_right h (le_of_lt hden)
        rwa [div_mul_cancel₀ _ (ne_of_gt hden)] at this
      let w : Plane := (1 - t) • z₀ + t • s
      have hw_P : w ∈ realDualPolygon p hlf hcov c :=
        hconv hz₀ hs_P (by linarith) (le_of_lt ht_pos) (by ring)
      have hdist_le : ‖z₀ - z‖ ^ 2 ≤ ‖w - z‖ ^ 2 := by
        have := hz₀_min hw_P
        simp only [← dist_eq_norm] at *
        exact pow_le_pow_left₀ dist_nonneg this 2
      have hw_sub : w - z = t • (s - z₀) - v := by
        dsimp [w, v]; rw [sub_smul, one_smul, smul_sub]; abel
      have hnorm_z0 : ‖z₀ - z‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [show z₀ - z = -v by dsimp [v]; abel, norm_neg]
      rw [hnorm_z0, hw_sub, norm_sub_sq_real (t • (s - z₀)) v, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos),
        mul_pow, real_inner_smul_left] at hdist_le
      nlinarith
    -- Step slightly along v = z - z₀ from c to strictly decrease fz z.
    obtain ⟨ε, hε_pos, hε_sub⟩ := exists_ball_nearestSites_subset p hlf hcov c
    let δ : ℝ := ε / (2 * ‖v‖)
    have hδ_pos : 0 < δ := div_pos hε_pos (by linarith [norm_pos_iff.mpr hv_ne])
    let y : Plane := c + δ • v
    have hy_ball : y ∈ Metric.ball c ε := by
      rw [Metric.mem_ball, dist_eq_norm, show y - c = δ • v by simp [y],
        norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos)]
      have : δ * ‖v‖ = ε / 2 := by dsimp [δ]; field_simp [(norm_pos_iff.mpr hv_ne).ne']
      linarith
    obtain ⟨s, hs_y⟩ := nearestSites_nonempty p hlf hcov y
    have hs_c : s ∈ nearestSites p hlf hcov c := hε_sub y hy_ball hs_y
    obtain ⟨hs_site, hys_v⟩ := (mem_nearestSites p hlf hcov y).mp hs_y
    obtain ⟨_, hcs_v⟩ := (mem_nearestSites p hlf hcov c).mp hs_c
    have hVy : V (sites p) y = inner ℝ s y - ‖s‖ ^ 2 / 2 :=
      V_eq_affine_on_voronoiCell p hlf hcov hs_site hys_v
    have hVc : V (sites p) c = inner ℝ s c - ‖s‖ ^ 2 / 2 :=
      V_eq_affine_on_voronoiCell p hlf hcov hs_site hcs_v
    have hdiff : fz p z y - fz p z c = δ * inner ℝ (s - z) v := by
      unfold fz; rw [hVy, hVc]
      have hyc : y - c = δ • v := by simp [y]
      calc (inner ℝ s y - ‖s‖ ^ 2 / 2 - inner ℝ z y) -
           (inner ℝ s c - ‖s‖ ^ 2 / 2 - inner ℝ z c)
          = inner ℝ (s - z) (y - c) := by
            rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring
        _ = δ * inner ℝ (s - z) v := by rw [hyc, real_inner_smul_right]
    have hsz_neg : inner ℝ (s - z) v < 0 := by
      have hsplit : s - z = (s - z₀) - v := by dsimp [v]; abel
      rw [hsplit, inner_sub_left, real_inner_self_eq_norm_sq]
      linarith [hsep s hs_c]
    have hfz_lt : fz p z y < fz p z c := by
      have : δ * inner ℝ (s - z) v < 0 := mul_neg_of_pos_of_neg hδ_pos hsz_neg
      linarith
    linarith [hmin y]

/-- Every point `z : Plane` is covered by the real dual polygon of some real
Voronoi vertex `c` (`IsRealVertex p hlf hcov c`). -/
theorem exists_realDualPolygon_mem {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (z : Plane) :
    ∃ c : Plane, IsRealVertex p hlf hcov c ∧ z ∈ realDualPolygon p hlf hcov c := by
  let M : Set Plane := { y : Plane | ∀ w : Plane, fz p z y ≤ fz p z w }
  have hcont : Continuous (fz p z) := fz_continuous p hlf hcov z
  obtain ⟨y₀, hy₀_ball, hy₀_min⟩ :=
    (isCompact_closedBall z 1).exists_isMinOn
      ⟨z, Metric.mem_closedBall_self (by norm_num)⟩ hcont.continuousOn
  have hy₀_M : y₀ ∈ M := by
    intro w
    by_cases hw : w ∈ Metric.closedBall z 1
    · exact hy₀_min hw
    · have hw_gt : 1 < dist w z := lt_of_not_ge (by simpa [Metric.mem_closedBall] using hw)
      exact le_trans (hy₀_min (Metric.mem_closedBall_self (by norm_num)))
        (le_of_lt (fz_gt_self_of_one_lt_dist p hcov hw_gt))
  have hM_sub : M ⊆ Metric.closedBall z 1 := by
    intro y hy
    by_contra hnot
    have hgt : 1 < dist y z := lt_of_not_ge (by simpa [Metric.mem_closedBall] using hnot)
    linarith [hy z, fz_gt_self_of_one_lt_dist p hcov hgt]
  have hM_closed : IsClosed M := by
    have : M = ⋂ w : Plane, { y : Plane | fz p z y ≤ fz p z w } := by
      ext y; simp [M]
    rw [this]
    exact isClosed_iInter fun w => isClosed_le hcont continuous_const
  have hM_comp : IsCompact M := (isCompact_closedBall z 1).of_isClosed_subset hM_closed hM_sub
  obtain ⟨c, hc_M, hc_max⟩ :=
    hM_comp.exists_isMaxOn ⟨y₀, hy₀_M⟩ (continuous_norm.pow 2 |>.continuousOn)
  have hc_vert : IsRealVertex p hlf hcov c := by
    by_contra hnot
    have hcard_le : (nearestSites p hlf hcov c).card ≤ 2 := by
      unfold IsRealVertex at hnot; omega
    -- Pick nonzero direction v orthogonal to all differences in nearestSites c.
    have hv_ex : ∃ v : Plane, v ≠ 0 ∧
        ∀ s ∈ nearestSites p hlf hcov c, ∀ t ∈ nearestSites p hlf hcov c,
          inner ℝ (s - t) v = 0 := by
      by_cases h1 : (nearestSites p hlf hcov c).card ≤ 1
      · refine ⟨WithLp.toLp 2 ![1, 0], ?_, ?_⟩
        · intro h0
          have := congrArg (fun x : Plane => x 0) h0
          simp at this
        · intro s hs t ht
          have hst : s = t := Finset.card_le_one.mp h1 s hs t ht
          rw [hst, sub_self, inner_zero_left]
      · have hcard2 : (nearestSites p hlf hcov c).card = 2 := by omega
        obtain ⟨s₁, s₂, hs₁₂, hpair⟩ := Finset.card_eq_two.mp hcard2
        refine ⟨rot90 (s₂ - s₁), ?_, ?_⟩
        · intro h0
          have hnorm := norm_rot90 (s₂ - s₁)
          rw [h0, norm_zero] at hnorm
          exact hs₁₂ (sub_eq_zero.mp (norm_eq_zero.mp hnorm.symm)).symm
        · intro s hs t ht
          rw [hpair] at hs ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
          rcases hs with hs_eq | hs_eq <;> rcases ht with ht_eq | ht_eq
          · rw [hs_eq, ht_eq]; simp
          · rw [hs_eq, ht_eq, show s₁ - s₂ = -(s₂ - s₁) by abel, inner_neg_left, inner_rot90_self, neg_zero]
          · rw [hs_eq, ht_eq]; exact inner_rot90_self (s₂ - s₁)
          · rw [hs_eq, ht_eq]; simp
    obtain ⟨v, hv_ne, hv_orth⟩ := hv_ex
    obtain ⟨ε, hε_pos, hε_sub⟩ := exists_ball_nearestSites_subset p hlf hcov c
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let δ : ℝ := ε / (2 * ‖v‖)
    have hδ_pos : 0 < δ := div_pos hε_pos (by linarith)
    let yp : Plane := c + δ • v
    let ym : Plane := c - δ • v
    have hyp_ball : yp ∈ Metric.ball c ε := by
      rw [Metric.mem_ball, dist_eq_norm, show yp - c = δ • v by simp [yp],
        norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos)]
      have : δ * ‖v‖ = ε / 2 := by dsimp [δ]; field_simp [hv_pos.ne']
      linarith
    have hym_ball : ym ∈ Metric.ball c ε := by
      rw [Metric.mem_ball, dist_eq_norm, show ym - c = -(δ • v) by simp [ym],
        norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos)]
      have : δ * ‖v‖ = ε / 2 := by dsimp [δ]; field_simp [hv_pos.ne']
      linarith
    obtain ⟨sp, hsp_y⟩ := nearestSites_nonempty p hlf hcov yp
    obtain ⟨sm, hsm_y⟩ := nearestSites_nonempty p hlf hcov ym
    have hsp_c : sp ∈ nearestSites p hlf hcov c := hε_sub yp hyp_ball hsp_y
    have hsm_c : sm ∈ nearestSites p hlf hcov c := hε_sub ym hym_ball hsm_y
    obtain ⟨hsp_site, hsp_yv⟩ := (mem_nearestSites p hlf hcov yp).mp hsp_y
    obtain ⟨_, hsp_cv⟩ := (mem_nearestSites p hlf hcov c).mp hsp_c
    obtain ⟨hsm_site, hsm_yv⟩ := (mem_nearestSites p hlf hcov ym).mp hsm_y
    obtain ⟨_, hsm_cv⟩ := (mem_nearestSites p hlf hcov c).mp hsm_c
    have hdiff_p : fz p z yp - fz p z c = δ * inner ℝ (sp - z) v := by
      unfold fz
      rw [V_eq_affine_on_voronoiCell p hlf hcov hsp_site hsp_yv,
          V_eq_affine_on_voronoiCell p hlf hcov hsp_site hsp_cv]
      have hyc : yp - c = δ • v := by simp [yp]
      calc (inner ℝ sp yp - ‖sp‖ ^ 2 / 2 - inner ℝ z yp) -
           (inner ℝ sp c - ‖sp‖ ^ 2 / 2 - inner ℝ z c)
          = inner ℝ (sp - z) (yp - c) := by
            rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring
        _ = δ * inner ℝ (sp - z) v := by rw [hyc, real_inner_smul_right]
    have hdiff_m : fz p z ym - fz p z c = -(δ * inner ℝ (sm - z) v) := by
      unfold fz
      rw [V_eq_affine_on_voronoiCell p hlf hcov hsm_site hsm_yv,
          V_eq_affine_on_voronoiCell p hlf hcov hsm_site hsm_cv]
      have hyc : ym - c = -(δ • v) := by simp [ym]
      have heq : (inner ℝ sm ym - ‖sm‖ ^ 2 / 2 - inner ℝ z ym) -
           (inner ℝ sm c - ‖sm‖ ^ 2 / 2 - inner ℝ z c) =
           inner ℝ (sm - z) (ym - c) := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right, hyc,
          inner_neg_right, inner_neg_right]; ring
      rw [heq, hyc, inner_neg_right, real_inner_smul_right]
    have hinner_eq : inner ℝ (sp - z) v = inner ℝ (sm - z) v := by
      have h0 := hv_orth sp hsp_c sm hsm_c
      have : sp - sm = (sp - z) - (sm - z) := by abel
      rw [this, inner_sub_left] at h0
      linarith
    have hprod_eq : δ * inner ℝ (sp - z) v = δ * inner ℝ (sm - z) v :=
      congrArg (δ * ·) hinner_eq
    have hzero_p : fz p z yp = fz p z c := by
      have hp_ge : 0 ≤ δ * inner ℝ (sp - z) v := by linarith [hc_M yp, hdiff_p]
      have hm_ge : 0 ≤ -(δ * inner ℝ (sm - z) v) := by linarith [hc_M ym, hdiff_m]
      linarith [hdiff_p, hprod_eq]
    have hzero_m : fz p z ym = fz p z c := by
      have hp_ge : 0 ≤ δ * inner ℝ (sp - z) v := by linarith [hc_M yp, hdiff_p]
      have hm_ge : 0 ≤ -(δ * inner ℝ (sm - z) v) := by linarith [hc_M ym, hdiff_m]
      linarith [hdiff_m, hprod_eq]
    have hyp_M : yp ∈ M := fun w => by rw [hzero_p]; exact hc_M w
    have hym_M : ym ∈ M := fun w => by rw [hzero_m]; exact hc_M w
    have hnorm_p : ‖yp‖ ^ 2 ≤ ‖c‖ ^ 2 := hc_max hyp_M
    have hnorm_m : ‖ym‖ ^ 2 ≤ ‖c‖ ^ 2 := hc_max hym_M
    have hpar : ‖yp‖ ^ 2 + ‖ym‖ ^ 2 = 2 * ‖c‖ ^ 2 + 2 * δ ^ 2 * ‖v‖ ^ 2 := by
      dsimp only [yp, ym]
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos),
        mul_pow]
      ring
    nlinarith [sq_pos_of_pos hδ_pos, sq_pos_of_pos hv_pos]
  exact ⟨c, hc_vert, (mem_realDualPolygon_iff_isMin_fz p hlf hcov c z).mpr hc_M⟩

/-! ## 3. Strict Interior Points and Boundary Classification -/

/-- Three distinct cocircular points in `Plane` are not collinear (`cross2 ≠ 0`). -/
lemma cross2_ne_zero_of_cocircular {c s₁ s₂ s₃ : Plane} {R : ℝ}
    (h1 : dist c s₁ = R) (h2 : dist c s₂ = R) (h3 : dist c s₃ = R)
    (h12 : s₁ ≠ s₂) (h13 : s₁ ≠ s₃) (h23 : s₂ ≠ s₃) :
    cross2 (s₂ - s₁) (s₃ - s₁) ≠ 0 := by
  intro hcross
  rw [cross2_eq_inner_rot90] at hcross
  have h12_ne : s₂ - s₁ ≠ 0 := sub_ne_zero.mpr h12.symm
  have h12_pos : 0 < ‖s₂ - s₁‖ := norm_pos_iff.mpr h12_ne
  let u : Plane := ‖s₂ - s₁‖⁻¹ • (s₂ - s₁)
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h12_pos]
    exact inv_mul_cancel₀ (ne_of_gt h12_pos)
  have horth : inner ℝ (rot90 u) (s₃ - s₁) = 0 := by
    simp only [u, rot90_smul, real_inner_smul_left, hcross, mul_zero]
  have hdecomp := plane_orthonormal_decomp hu_norm (s₃ - s₁)
  rw [horth, zero_smul, add_zero] at hdecomp
  set lam : ℝ := inner ℝ u (s₃ - s₁) * ‖s₂ - s₁‖⁻¹
  have hcol : s₃ - s₁ = lam • (s₂ - s₁) := by
    rw [hdecomp]; simp only [u, lam, smul_smul]
  have hsq12 : 2 * inner ℝ (s₁ - c) (s₂ - s₁) + ‖s₂ - s₁‖ ^ 2 = 0 := by
    have hs2 : ‖s₂ - c‖ ^ 2 = ‖s₁ - c‖ ^ 2 := by
      rw [← dist_eq_norm, ← dist_eq_norm, dist_comm s₂ c, dist_comm s₁ c, h2, h1]
    have hsplit : s₂ - c = (s₁ - c) + (s₂ - s₁) := by abel
    rw [hsplit, norm_add_sq_real] at hs2
    linarith
  have hsq13 : 2 * lam * inner ℝ (s₁ - c) (s₂ - s₁) + lam ^ 2 * ‖s₂ - s₁‖ ^ 2 = 0 := by
    have hs3 : ‖s₃ - c‖ ^ 2 = ‖s₁ - c‖ ^ 2 := by
      rw [← dist_eq_norm, ← dist_eq_norm, dist_comm s₃ c, dist_comm s₁ c, h3, h1]
    have hsplit : s₃ - c = (s₁ - c) + lam • (s₂ - s₁) := by
      rw [← hcol]; abel
    rw [hsplit, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right] at hs3
    linarith
  have hfac : lam * (lam - 1) * ‖s₂ - s₁‖ ^ 2 = 0 := by linear_combination hsq13 - lam * hsq12
  have hlam : lam = 0 ∨ lam = 1 := by
    have h := (mul_eq_zero.mp hfac).resolve_right (ne_of_gt (sq_pos_of_pos h12_pos))
    rcases mul_eq_zero.mp h with h0 | h1'
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1')
  rcases hlam with h0 | h1'
  · rw [h0, zero_smul] at hcol
    exact h13 (sub_eq_zero.mp hcol).symm
  · rw [h1', one_smul] at hcol
    exact h23 (sub_left_injective hcol).symm

/-- Every real Voronoi vertex has a strict interior point in its dual polygon that
does not belong to any other dual polygon `realDualPolygon p hlf hcov d` (`d ≠ c`). -/
theorem dualPolygon_interior_point {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {c : Plane} (hvert : IsRealVertex p hlf hcov c) :
    ∃ o : Plane, o ∈ interior (realDualPolygon p hlf hcov c) ∧
      ∀ d : Plane, d ≠ c → o ∉ realDualPolygon p hlf hcov d := by
  classical
  have hcard : 3 ≤ (nearestSites p hlf hcov c).card := hvert
  obtain ⟨R_c, _, _, hsphere⟩ := nearestSites_subset_sphere p hlf hcov c
  have hR_eq : ∀ q ∈ nearestSites p hlf hcov c, dist c q = R_c := by
    intro q hq; have := hsphere hq; rw [Metric.mem_sphere, dist_comm] at this; exact this
  -- Extract 3 distinct nearest sites s₁, s₂, s₃.
  obtain ⟨s₁, hs₁⟩ := nearestSites_nonempty p hlf hcov c
  have hcard1 : 1 < ((nearestSites p hlf hcov c).erase s₁).card := by
    rw [Finset.card_erase_of_mem hs₁]; omega
  obtain ⟨s₂, hs₂_e, s₃, hs₃_e, h23⟩ := Finset.one_lt_card.mp hcard1
  have hs₂ : s₂ ∈ nearestSites p hlf hcov c := Finset.mem_of_mem_erase hs₂_e
  have hs₃ : s₃ ∈ nearestSites p hlf hcov c := Finset.mem_of_mem_erase hs₃_e
  have h12 : s₁ ≠ s₂ := (Finset.ne_of_mem_erase hs₂_e).symm
  have h13 : s₁ ≠ s₃ := (Finset.ne_of_mem_erase hs₃_e).symm
  let det : ℝ := cross2 (s₂ - s₁) (s₃ - s₁)
  have hdet_ne : det ≠ 0 :=
    cross2_ne_zero_of_cocircular (hR_eq s₁ hs₁) (hR_eq s₂ hs₂) (hR_eq s₃ hs₃) h12 h13 h23
  -- Barycentric coordinates relative to (s₁, s₂, s₃).
  let α₂ : Plane → ℝ := fun w => cross2 (w - s₁) (s₃ - s₁) / det
  let α₃ : Plane → ℝ := fun w => cross2 (s₂ - s₁) (w - s₁) / det
  let α₁ : Plane → ℝ := fun w => 1 - α₂ w - α₃ w
  let o : Plane := ((1 : ℝ) / 3) • (s₁ + s₂ + s₃)
  have ho_sub : o - s₁ = ((1 : ℝ) / 3) • (s₂ - s₁) + ((1 : ℝ) / 3) • (s₃ - s₁) := by
    dsimp [o]; ext i; fin_cases i <;> simp <;> ring
  have hα₂_o : α₂ o = 1 / 3 := by
    dsimp only [α₂]; rw [ho_sub]
    have hnum : cross2 (((1 : ℝ) / 3) • (s₂ - s₁) + ((1 : ℝ) / 3) • (s₃ - s₁)) (s₃ - s₁) =
        (1 / 3) * det := by
      dsimp only [det, cross2]; simp; ring
    rw [hnum]; field_simp [hdet_ne]
  have hα₃_o : α₃ o = 1 / 3 := by
    dsimp only [α₃]; rw [ho_sub]
    have hnum : cross2 (s₂ - s₁) (((1 : ℝ) / 3) • (s₂ - s₁) + ((1 : ℝ) / 3) • (s₃ - s₁)) =
        (1 / 3) * det := by
      dsimp only [det, cross2]; simp; ring
    rw [hnum]; field_simp [hdet_ne]
  have hα₁_o : α₁ o = 1 / 3 := by
    dsimp only [α₁]; rw [hα₂_o, hα₃_o]; norm_num
  have hα₂_cont : Continuous α₂ := by
    have : Continuous (fun w : Plane => cross2 (w - s₁) (s₃ - s₁)) := by
      dsimp [cross2]
      exact ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp (continuous_id.sub continuous_const) |>.mul continuous_const).sub
            ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp (continuous_id.sub continuous_const) |>.mul continuous_const)
    exact this.div_const det
  have hα₃_cont : Continuous α₃ := by
    have : Continuous (fun w : Plane => cross2 (s₂ - s₁) (w - s₁)) := by
      dsimp [cross2]
      exact (continuous_const.mul ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp (continuous_id.sub continuous_const))).sub
            (continuous_const.mul ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp (continuous_id.sub continuous_const)))
    exact this.div_const det
  have hα₁_cont : Continuous α₁ := (continuous_const.sub hα₂_cont).sub hα₃_cont
  let U : Set Plane := { w : Plane | 0 < α₁ w ∧ 0 < α₂ w ∧ 0 < α₃ w }
  have hU_open : IsOpen U := by
    change IsOpen ({w : Plane | 0 < α₁ w} ∩ ({w : Plane | 0 < α₂ w} ∩ {w : Plane | 0 < α₃ w}))
    exact (isOpen_lt continuous_const hα₁_cont).inter
      ((isOpen_lt continuous_const hα₂_cont).inter (isOpen_lt continuous_const hα₃_cont))
  have ho_U : o ∈ U := by
    simp only [U, Set.mem_ofPred_eq, hα₁_o, hα₂_o, hα₃_o]; norm_num
  have hU_sub : U ⊆ realDualPolygon p hlf hcov c := by
    intro w ⟨h1, h2, h3⟩
    -- Cramer's rule identity: w = α₁ w • s₁ + α₂ w • s₂ + α₃ w • s₃.
    have hrecomb : w = α₁ w • s₁ + α₂ w • s₂ + α₃ w • s₃ := by
      have hdiff : w - s₁ = α₂ w • (s₂ - s₁) + α₃ w • (s₃ - s₁) := by
        ext i; fin_cases i
        · apply mul_left_cancel₀ hdet_ne
          simp only [α₂, α₃, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hdet_ne, ← mul_assoc, mul_div_cancel₀ _ hdet_ne]
          simp only [det, cross2, PiLp.sub_apply, Fin.zero_eta, Fin.isValue]
          ring
        · apply mul_left_cancel₀ hdet_ne
          simp only [α₂, α₃, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hdet_ne, ← mul_assoc, mul_div_cancel₀ _ hdet_ne]
          simp only [det, cross2, PiLp.sub_apply, Fin.mk_one, Fin.isValue]
          ring
      dsimp only [α₁]
      calc w = s₁ + (w - s₁) := by abel
        _ = s₁ + (α₂ w • (s₂ - s₁) + α₃ w • (s₃ - s₁)) := by rw [hdiff]
        _ = (1 - α₂ w - α₃ w) • s₁ + α₂ w • s₂ + α₃ w • s₃ := by
            simp only [sub_smul, one_smul, smul_sub]; abel
    have hconv : Convex ℝ (realDualPolygon p hlf hcov c) := dualPolygon_convex p hlf hcov c
    have hs₁_P : s₁ ∈ realDualPolygon p hlf hcov c := subset_convexHull ℝ _ hs₁
    have hs₂_P : s₂ ∈ realDualPolygon p hlf hcov c := subset_convexHull ℝ _ hs₂
    have hs₃_P : s₃ ∈ realDualPolygon p hlf hcov c := subset_convexHull ℝ _ hs₃
    have h12_pos : 0 < α₁ w + α₂ w := by linarith
    let m₁₂ : Plane := (α₁ w / (α₁ w + α₂ w)) • s₁ + (α₂ w / (α₁ w + α₂ w)) • s₂
    have hm₁₂_P : m₁₂ ∈ realDualPolygon p hlf hcov c :=
      hconv hs₁_P hs₂_P (div_nonneg (le_of_lt h1) (le_of_lt h12_pos))
        (div_nonneg (le_of_lt h2) (le_of_lt h12_pos))
        (by rw [← add_div, div_self (ne_of_gt h12_pos)])
    have hw_eq : w = (α₁ w + α₂ w) • m₁₂ + α₃ w • s₃ := by
      dsimp only [m₁₂]
      rw [smul_add, smul_smul, smul_smul,
        mul_div_cancel₀ _ (ne_of_gt h12_pos), mul_div_cancel₀ _ (ne_of_gt h12_pos)]
      exact hrecomb
    rw [hw_eq]
    exact hconv hm₁₂_P hs₃_P (le_of_lt h12_pos) (le_of_lt h3) (by dsimp [α₁]; ring)
  have ho_int : o ∈ interior (realDualPolygon p hlf hcov c) :=
    mem_interior.mpr ⟨U, hU_sub, hU_open, ho_U⟩
  refine ⟨o, ho_int, ?_⟩
  intro d hdc ho_d
  have hcov' : ∀ y : Plane, ∃ s ∈ sites p, dist y s ≤ 1 := by
    intro y; obtain ⟨i, hi⟩ := hcov y; exact ⟨p i, ⟨i, rfl⟩, Metric.mem_closedBall.mp hi⟩
  have ho_c : o ∈ realDualPolygon p hlf hcov c := interior_subset ho_int
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ho_int)
  let v : Plane := c - d
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hdc.symm
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let ε : ℝ := r / (2 * ‖v‖)
  have hε_pos : 0 < ε := div_pos hr_pos (by linarith)
  let w : Plane := o - ε • v
  have hw_c : w ∈ realDualPolygon p hlf hcov c := by
    apply hr_sub
    rw [Metric.mem_ball, dist_eq_norm, show w - o = -(ε • v) by simp [w],
      norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hε_pos)]
    have : ε * ‖v‖ = r / 2 := by dsimp [ε]; field_simp [hv_pos.ne']
    linarith
  have hQo_c := Q_eq_on_dualPolygon p hlf hcov ho_c
  have hQo_d := Q_eq_on_dualPolygon p hlf hcov ho_d
  have hQw_c := Q_eq_on_dualPolygon p hlf hcov hw_c
  have hQw_d_ge : inner ℝ w d - V (sites p) d ≤ Q (sites p) w :=
    le_ciSup (Q_bddAbove hcov' w) d
  have hdiff_o : inner ℝ o c - V (sites p) c = inner ℝ o d - V (sites p) d :=
    hQo_c.symm.trans hQo_d
  have hdiff_w : inner ℝ w d - V (sites p) d ≤ inner ℝ w c - V (sites p) c := by
    linarith
  have hneg : 0 ≤ inner ℝ (w - o) (c - d) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]; linarith
  rw [show w - o = -(ε • v) by simp [w], inner_neg_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at hneg
  nlinarith [mul_pos hε_pos (sq_pos_of_pos hv_pos)]

/-- A line and a circle in `Plane` intersect in at most `2` points. -/
private lemma card_filter_line_inter_sphere_le_two
    {F : Finset Plane} {c z n : Plane} {R : ℝ} (hn : n ≠ 0)
    (hsph : ∀ s ∈ F, dist c s = R)
    (hline : ∀ s ∈ F, inner ℝ (s - z) n = 0) :
    F.card ≤ 2 := by
  by_contra hgt
  have h3 : 3 ≤ F.card := by omega
  obtain ⟨s₁, hs₁⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
  have hcard1 : 1 < (F.erase s₁).card := by rw [Finset.card_erase_of_mem hs₁]; omega
  obtain ⟨s₂, hs₂_e, s₃, hs₃_e, h23⟩ := Finset.one_lt_card.mp hcard1
  have hs₂ : s₂ ∈ F := Finset.mem_of_mem_erase hs₂_e
  have hs₃ : s₃ ∈ F := Finset.mem_of_mem_erase hs₃_e
  have h12 : s₁ ≠ s₂ := (Finset.ne_of_mem_erase hs₂_e).symm
  have h13 : s₁ ≠ s₃ := (Finset.ne_of_mem_erase hs₃_e).symm
  have hcross_ne := cross2_ne_zero_of_cocircular (hsph s₁ hs₁) (hsph s₂ hs₂) (hsph s₃ hs₃) h12 h13 h23
  have ho12 : inner ℝ (s₂ - s₁) n = 0 := by
    have : s₂ - s₁ = (s₂ - z) - (s₁ - z) := by abel
    rw [this, inner_sub_left, hline s₂ hs₂, hline s₁ hs₁, sub_self]
  have ho13 : inner ℝ (s₃ - s₁) n = 0 := by
    have : s₃ - s₁ = (s₃ - z) - (s₁ - z) := by abel
    rw [this, inner_sub_left, hline s₃ hs₃, hline s₁ hs₁, sub_self]
  have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn
  let u : Plane := ‖n‖⁻¹ • n
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn_pos]
    exact inv_mul_cancel₀ (ne_of_gt hn_pos)
  have hd12 := eq_smul_rot90_of_inner_eq_zero hu_norm (v := s₂ - s₁) (by
    dsimp only [u]; rw [real_inner_smul_left, real_inner_comm (s₂ - s₁) n, ho12, mul_zero])
  have hd13 := eq_smul_rot90_of_inner_eq_zero hu_norm (v := s₃ - s₁) (by
    dsimp only [u]; rw [real_inner_smul_left, real_inner_comm (s₃ - s₁) n, ho13, mul_zero])
  apply hcross_ne
  rw [hd12, hd13]
  simp [cross2]; ring

/-- Boundary classification: every point `z ∈ frontier (realDualPolygon c)` of a real
Voronoi vertex `c` is either a site vertex `z ∈ nearestSites c` or lies on a dual
edge `segment ℝ e.pSite e.qSite` for some incident Voronoi edge `e ∈ incidentEdges c`. -/
theorem dualPolygon_frontier_subset_sites_or_edges {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {c z : Plane} (hvert : IsRealVertex p hlf hcov c)
    (hz : z ∈ frontier (realDualPolygon p hlf hcov c)) :
    z ∈ nearestSites p hlf hcov c ∨
      ∃ e ∈ incidentEdges p hlf hcov c, z ∈ segment ℝ e.pSite e.qSite := by
  classical
  have hz_P : z ∈ realDualPolygon p hlf hcov c := by
    unfold realDualPolygon
    rw [← (dualPolygon_isCompact p hlf hcov c).isClosed.closure_eq]
    exact hz.1
  -- Step 1: By local finiteness, there exists another real vertex d ≠ c with z ∈ P_d.
  have hd_ex : ∃ d : Plane, d ≠ c ∧ IsRealVertex p hlf hcov d ∧
      z ∈ realDualPolygon p hlf hcov d := by
    let Vfin := (realVerticesInBall p hlf hcov z 2 (by norm_num)).erase c
    have hex_seq : ∀ n : ℕ, ∃ d ∈ Vfin,
        ∃ zn : Plane, dist zn z < (1 : ℝ) / ((n : ℝ) + 1) ∧
          zn ∈ realDualPolygon p hlf hcov d := by
      intro n
      have hr_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hnot_int : z ∉ interior (realDualPolygon p hlf hcov c) := hz.2
      have hnot_sub : ¬ Metric.ball z (1 / ((n : ℝ) + 1)) ⊆ realDualPolygon p hlf hcov c :=
        fun hsub => hnot_int (mem_interior.mpr ⟨_, hsub, Metric.isOpen_ball, Metric.mem_ball_self hr_pos⟩)
      obtain ⟨zn, hzn_ball, hzn_not_c⟩ := Set.not_subset.mp hnot_sub
      obtain ⟨d, hd_vert, hzn_d⟩ := exists_realDualPolygon_mem p hlf hcov zn
      have hdc : d ≠ c := fun heq => hzn_not_c (heq ▸ hzn_d)
      have hzn_dist : dist zn z < 1 / ((n : ℝ) + 1) := Metric.mem_ball.mp hzn_ball
      have h1_le : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have hd_dist : dist d z ≤ 2 := by
        have h1 : dist zn d ≤ 1 :=
          Metric.mem_closedBall.mp (realDualPolygon_subset_closedBall p hlf hcov d hzn_d)
        have htri := dist_triangle d zn z
        rw [dist_comm d zn] at htri
        linarith
      have hd_mem : d ∈ Vfin :=
        Finset.mem_erase.mpr ⟨hdc,
          mem_realVerticesInBall_of_isRealVertex p hlf hcov (by norm_num)
            (Metric.mem_closedBall.mpr hd_dist) hd_vert⟩
      exact ⟨d, hd_mem, zn, hzn_dist, hzn_d⟩
    -- Pigeonhole over the finite set Vfin.
    by_contra hall
    push Not at hall
    have hpos_dist : ∀ d ∈ Vfin, ∃ ε : ℝ, 0 < ε ∧
        ∀ w ∈ realDualPolygon p hlf hcov d, ε ≤ dist w z := by
      intro d hd
      have hdc : d ≠ c := Finset.ne_of_mem_erase hd
      have hd_vert : IsRealVertex p hlf hcov d :=
        realVerticesInBall_isRealVertex p hlf hcov (by norm_num) (Finset.mem_of_mem_erase hd)
      have hz_not_d : z ∉ realDualPolygon p hlf hcov d := hall d hdc hd_vert
      have hclosed : IsClosed (realDualPolygon p hlf hcov d) :=
        (dualPolygon_isCompact p hlf hcov d).isClosed
      obtain ⟨ε, hε_pos, hε_sub⟩ :=
        Metric.isOpen_iff.mp hclosed.isOpen_compl z hz_not_d
      refine ⟨ε, hε_pos, ?_⟩
      intro w hw
      by_contra hlt
      exact hε_sub (Metric.mem_ball.mpr (lt_of_not_ge hlt)) hw
    have hmin_pos : ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ d ∈ Vfin, ∀ w ∈ realDualPolygon p hlf hcov d, ε₀ ≤ dist w z := by
      by_cases hVne : Vfin.Nonempty
      · choose f hf using fun d : { x // x ∈ Vfin } => hpos_dist d.1 d.2
        have hpos_fin : ∃ d₀ ∈ Vfin, ∀ d ∈ Vfin,
            (if h : d ∈ Vfin then f ⟨d, h⟩ else 1) ≥ (if h : d₀ ∈ Vfin then f ⟨d₀, h⟩ else 1) :=
          Finset.exists_min_image Vfin (fun d => if h : d ∈ Vfin then f ⟨d, h⟩ else 1) hVne
        obtain ⟨d₀, hd₀, hmin⟩ := hpos_fin
        refine ⟨f ⟨d₀, hd₀⟩, (hf ⟨d₀, hd₀⟩).1, ?_⟩
        intro d hd w hw
        have hm := hmin d hd
        simp only [dite_eq_left hd, dite_eq_left hd₀] at hm
        exact le_trans hm ((hf ⟨d, hd⟩).2 w hw)
      · exact ⟨1, zero_lt_one, fun d hd => (hVne ⟨d, hd⟩).elim⟩
    obtain ⟨ε₀, hε₀_pos, hε₀⟩ := hmin_pos
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε₀)
    obtain ⟨d, hd, zn, hzn_dist, hzn_d⟩ := hex_seq n
    have hlt_ε₀ : (1 : ℝ) / ((n : ℝ) + 1) < ε₀ := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 < n * ε₀ := by
        rwa [div_lt_iff₀ hε₀_pos] at hn
      nlinarith
    linarith [hε₀ d hd zn hzn_d]
  obtain ⟨d, hdc, hd_vert, hz_d⟩ := hd_ex
  -- Step 2: Every s ∈ nearestSites c satisfies ⟪s - z, d - c⟫ ≤ 0, with equality iff s ∈ nearestSites d.
  have hfz_eq : fz p z c = fz p z d :=
    le_antisymm ((mem_realDualPolygon_iff_isMin_fz p hlf hcov c z).mp hz_P d)
                ((mem_realDualPolygon_iff_isMin_fz p hlf hcov d z).mp hz_d c)
  have hface_ineq : ∀ s ∈ nearestSites p hlf hcov c, inner ℝ (s - z) (d - c) ≤ 0 := by
    intro s hs
    have hsup := nearestSites_support_ineq p hlf hcov hs d
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    rw [inner_sub_right] at hsup
    unfold fz at hfz_eq
    linarith
  have hface_mem_d : ∀ s ∈ nearestSites p hlf hcov c,
      inner ℝ (s - z) (d - c) = 0 → s ∈ nearestSites p hlf hcov d := by
    intro s hs hzero
    obtain ⟨hs_site, hcv⟩ := (mem_nearestSites p hlf hcov c).mp hs
    have hVc : V (sites p) c = inner ℝ s c - ‖s‖ ^ 2 / 2 :=
      V_eq_affine_on_voronoiCell p hlf hcov hs_site hcv
    have hVd : V (sites p) d = inner ℝ s d - ‖s‖ ^ 2 / 2 := by
      have hsup := nearestSites_support_ineq p hlf hcov hs d
      have hle : inner ℝ s d - ‖s‖ ^ 2 / 2 ≤ V (sites p) d :=
        le_ciSup (V_bddAbove (sites p) d) ⟨s, hs_site⟩
      rw [inner_sub_left, inner_sub_right, inner_sub_right] at hzero
      rw [inner_sub_right] at hsup
      unfold fz at hfz_eq
      linarith
    rw [mem_nearestSites]
    refine ⟨hs_site, ?_⟩
    intro q hq
    have hq_le : inner ℝ q d - ‖q‖ ^ 2 / 2 ≤ V (sites p) d :=
      le_ciSup (V_bddAbove (sites p) d) ⟨q, hq⟩
    rw [hVd, inner_sub_half_norm_sq_eq, inner_sub_half_norm_sq_eq] at hq_le
    have hsq : ‖d - s‖ ^ 2 ≤ ‖d - q‖ ^ 2 := by linarith
    rw [dist_eq_norm, dist_eq_norm]
    nlinarith [norm_nonneg (d - s), norm_nonneg (d - q)]
  -- Step 3: Show z ∈ convexHull ℝ F where F = {s ∈ nearestSites c | ⟪s - z, d - c⟫ = 0}.
  let F : Finset Plane := (nearestSites p hlf hcov c).filter (fun s => inner ℝ (s - z) (d - c) = 0)
  have hz_F : z ∈ convexHull ℝ (F : Set Plane) := by
    unfold realDualPolygon dualPolygon at hz_P
    rw [Finset.mem_convexHull] at hz_P ⊢
    obtain ⟨w, hw0, hw1, hsum⟩ := hz_P
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hsum
    have hzero_sum : ∑ s ∈ nearestSites p hlf hcov c, w s * inner ℝ (s - z) (d - c) = 0 := by
      have h1 : ∑ s ∈ nearestSites p hlf hcov c, w s • (s - z) = 0 := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul, id_eq] at hsum ⊢
        rw [hsum, sub_self]
      have h2 := congrArg (fun x : Plane => inner ℝ x (d - c)) h1
      rw [inner_zero_left] at h2
      rw [← h2, sum_inner]
      exact Finset.sum_congr rfl fun s _ => by rw [real_inner_smul_left]
    have hw_zero_outside : ∀ s ∈ nearestSites p hlf hcov c,
        s ∉ F → w s = 0 := by
      intro s hs hnot
      have hne0 : inner ℝ (s - z) (d - c) ≠ 0 := by
        intro h0; exact hnot (Finset.mem_filter.mpr ⟨hs, h0⟩)
      have hlt0 : inner ℝ (s - z) (d - c) < 0 := lt_of_le_of_ne (hface_ineq s hs) hne0
      have hall_np : ∀ q ∈ nearestSites p hlf hcov c, w q * inner ℝ (q - z) (d - c) ≤ 0 :=
        fun q hq => mul_nonpos_of_nonneg_of_nonpos (hw0 q hq) (hface_ineq q hq)
      have hterm0 : w s * inner ℝ (s - z) (d - c) = 0 := by
        have hsum_eq := Finset.sum_eq_zero_iff_of_nonpos hall_np |>.mp hzero_sum s hs
        exact hsum_eq
      exact (mul_eq_zero.mp hterm0).resolve_right hne0
    have hF_sub : F ⊆ nearestSites p hlf hcov c := Finset.filter_subset _ _
    refine ⟨w, fun s hs => hw0 s (hF_sub hs), ?_, ?_⟩
    · rw [← hw1]
      exact Finset.sum_subset hF_sub (fun s hs hnot => hw_zero_outside s hs hnot)
    · have hw1_F : ∑ s ∈ F, w s = 1 := by
        rw [← hw1]
        exact Finset.sum_subset hF_sub (fun s hs hnot => hw_zero_outside s hs hnot)
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1_F, ← hsum]
      exact Finset.sum_subset hF_sub (fun s hs hnot => by simp [hw_zero_outside s hs hnot])
  -- Step 4: F lies on both a sphere around c and a line perpendicular to d - c, so |F| ≤ 2.
  obtain ⟨R_c, _, _, hsphere⟩ := nearestSites_subset_sphere p hlf hcov c
  have hF_card_le : F.card ≤ 2 :=
    card_filter_line_inter_sphere_le_two (sub_ne_zero.mpr hdc)
      (fun s hs => by
        have := hsphere (Finset.filter_subset _ _ hs)
        rw [Metric.mem_sphere, dist_comm] at this; exact this)
      (fun s hs => (Finset.mem_filter.mp hs).2)
  have hF_ne : F.Nonempty := by
    by_contra hemp
    have : (F : Set Plane) = ∅ := by
      simpa using Finset.not_nonempty_iff_eq_empty.mp hemp
    rw [this, convexHull_empty] at hz_F
    exact hz_F
  have hF_pos : 0 < F.card := Finset.card_pos.mpr hF_ne
  by_cases hcard1 : F.card = 1
  · left
    obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hcard1
    have : z = s := by
      rw [hs, Finset.coe_singleton, convexHull_singleton] at hz_F
      exact hz_F
    rw [this]
    have hsF : s ∈ F := by rw [hs]; exact Finset.mem_singleton_self s
    exact (Finset.mem_filter.mp hsF).1
  · right
    have hcard2 : F.card = 2 := by omega
    obtain ⟨s, q, hsq, hF_eq⟩ := Finset.card_eq_two.mp hcard2
    have hsF : s ∈ F := by rw [hF_eq]; simp
    have hqF : q ∈ F := by rw [hF_eq]; simp
    have hs_c : s ∈ nearestSites p hlf hcov c := (Finset.mem_filter.mp hsF).1
    have hq_c : q ∈ nearestSites p hlf hcov c := (Finset.mem_filter.mp hqF).1
    have hs_d : s ∈ nearestSites p hlf hcov d :=
      hface_mem_d s hs_c (Finset.mem_filter.mp hsF).2
    have hq_d : q ∈ nearestSites p hlf hcov d :=
      hface_mem_d q hq_c (Finset.mem_filter.mp hqF).2
    have hd_inter : d ∈ voronoiCell (sites p) s ∩ voronoiCell (sites p) q :=
      ⟨((mem_nearestSites p hlf hcov d).mp hs_d).2,
       ((mem_nearestSites p hlf hcov d).mp hq_d).2⟩
    obtain ⟨e, he, he_pair⟩ :=
      incidentEdges_complete p hlf hcov hvert s hs_c q hq_c hsq ⟨d, hdc, hd_inter⟩
    refine ⟨e, he, ?_⟩
    have hz_seg : z ∈ segment ℝ s q := by
      rw [hF_eq, Finset.coe_insert, Finset.coe_singleton, convexHull_pair] at hz_F
      exact hz_F
    rcases he_pair with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · rwa [hp, hq]
    · rw [hp, hq, segment_symm]; exact hz_seg

end FejesToth
