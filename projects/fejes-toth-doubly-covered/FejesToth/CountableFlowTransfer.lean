module

public import FejesToth.CountableLocalBounds

@[expose] public section

set_option linter.unusedVariables false

open MeasureTheory
open scoped RealInnerProductSpace BigOperators Classical

namespace FejesToth.CountableStage1Transfer

open FejesToth.RealCrossSection FejesToth.RealSignedFlow FejesToth.GlobalAssembly FejesToth.SmoothProfileC6 FejesToth.SignedFlowGraph FejesToth.DualFanDivergence FejesToth.TriangleDivergence FejesToth.DualCellArea FejesToth.CubicEdgeIntegral FejesToth.MainChain FejesToth.AlgebraicCore

universe u

/-- `1`-Lipschitz increment between endpoints of a Voronoi edge for any `u` satisfying `EdgeLip1`. -/
lemma abs_u_edge_sub_le_ell {ι : Type u} (p : ι → Plane)
    (u : Plane → ℝ) (hu_edge : EdgeLip1 p u) (e : VoronoiEdge (sites p)) :
    |u e.cPlus - u e.cMinus| ≤ e.ell := by
  have h0 : edgePt e 0 = e.cMinus := by simp [edgePt]
  have hL : edgePt e e.ell = e.cPlus := by
    have hne : dist e.cMinus e.cPlus ≠ 0 := (dist_pos.mpr e.hc_ne).ne'
    have hdiff : e.ell • e.tau = e.cPlus - e.cMinus := by
      change dist e.cMinus e.cPlus • ((dist e.cMinus e.cPlus)⁻¹ • (e.cPlus - e.cMinus)) = _
      rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
    unfold edgePt; rw [hdiff]; abel
  have h := hu_edge e (le_refl 0) e.ell_pos.le (le_refl e.ell)
  simpa only [deltaU, h0, hL, sub_zero] using h

/-! ### Section 3: Generalized `RealCrossSection` and strip-to-smooth comparison -/


theorem real_eq17_strip_flow_bound_u {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {d : ℝ} (hd : 100 < d) (prof : StripProfile d)
    (u : Plane → ℝ) {C_coarse : ℝ} (hC_coarse : 0 ≤ C_coarse)
    (hu_coarse_A : CoarseBound p u 0 C_coarse)
    (hu_coarse_B : CoarseBound p u (WithLp.toLp 2 ![d, 0]) C_coarse) :
    let R_win : ℝ := d + prof.W + 10
    let hR : 0 ≤ R_win := by linarith [prof.one_le_W]
    ∃ xL ∈ Set.Ioo (0 : ℝ) 1, ∃ xR ∈ Set.Ioo (d - 1) d,
      |∑ e ∈ stripNonzeroEdges p hlf hcov prof R_win hR xL xR,
          (prof.F e.qSite - prof.F e.pSite) *
            (u e.cPlus - u e.cMinus) -
        (u (WithLp.toLp 2 ![d, 0]) - u 0)| ≤ 12 * C_coarse := by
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
  have hbound := real_cross_section_bound_eq17 E prof.F (fun x => u x - u 0) IntV leftV rightV
    (u B - u 0) (6 * C_coarse)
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
      have h := hu_coarse_B e.cPlus hv_twice
      have hEq : (u e.cPlus - u 0) - (u B - u 0) = u e.cPlus - u B := by ring
      rw [hEq]
      calc |u e.cPlus - u B| ≤ C_coarse * (1 + dist B e.cPlus) := h
        _ ≤ C_coarse * (1 + 5) := by
            exact mul_le_mul_of_nonneg_left (by linarith) hC_coarse
        _ = 6 * C_coarse := by ring)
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
      have h := hu_coarse_A e.cMinus hv_twice
      calc |u e.cMinus - u 0| ≤ C_coarse * (1 + dist 0 e.cMinus) := h
        _ ≤ C_coarse * (1 + 5) := by nlinarith
        _ = 6 * C_coarse := by ring)
  have h2 : 2 * (6 * C_coarse) = 12 * C_coarse := by ring
  rw [h2] at hbound
  have hsum_eq :
      ∑ e ∈ stripNonzeroEdges p hlf hcov prof R_win hR xL xR,
        (prof.F e.qSite - prof.F e.pSite) * (u e.cPlus - u e.cMinus) =
      ∑ e ∈ E, RealSignedFlow.edgeFlux prof.F e * ((u e.cPlus - u 0) - (u e.cMinus - u 0)) := by
    change ∑ e ∈ E, _ = _
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [RealSignedFlow.edgeFlux]; ring
  exact ⟨xL, hxL_Ioo, xR, hxR_Ioo, by rw [hsum_eq]; exact hbound⟩

private lemma sum_ite_mem_grid_mul_le {α : Type*}
    (E : Finset α) (G : Finset (ℤ × ℤ)) (key : α → ℤ × ℤ)
    (m : α → ℝ) (g : ℤ × ℤ → ℝ) (M : ℝ)
    (hm_nn : ∀ e, 0 ≤ m e)
    (hg_nn : ∀ k ∈ G, 0 ≤ g k)
    (S : ℤ × ℤ → Finset α)
    (hS_sub : ∀ e ∈ E, key e ∈ G → e ∈ S (key e))
    (hm_le : ∀ k ∈ G, ∑ e ∈ S k, m e ≤ M) :
    (∑ e ∈ E, if key e ∈ G then m e * g (key e) else 0) ≤
      ∑ k ∈ G, M * g k := by
  classical
  have h1 : (∑ e ∈ E, if key e ∈ G then m e * g (key e) else 0) =
      ∑ e ∈ E.filter (fun e => key e ∈ G), m e * g (key e) := (Finset.sum_filter _ _).symm
  rw [h1]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := E.filter (fun e => key e ∈ G)) (t := G) (g := key)
    (fun e he => (Finset.mem_filter.mp he).2) (f := fun e => m e * g (key e))
  rw [← hfib]
  refine Finset.sum_le_sum fun k hk => ?_
  have hsub : (E.filter (fun e => key e ∈ G)).filter (fun e => key e = k) ⊆ S k := by
    intro e he
    have ⟨he1, hek⟩ := Finset.mem_filter.mp he
    have ⟨heE, heG⟩ := Finset.mem_filter.mp he1
    rw [← hek]; exact hS_sub e heE heG
  have hfact : ∑ e ∈ (E.filter (fun e => key e ∈ G)).filter (fun e => key e = k), m e * g (key e) =
      (∑ e ∈ (E.filter (fun e => key e ∈ G)).filter (fun e => key e = k), m e) * g k := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [(Finset.mem_filter.mp he).2]
  rw [hfact]
  have hsum_le : ∑ e ∈ (E.filter (fun e => key e ∈ G)).filter (fun e => key e = k), m e ≤ M :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => hm_nn e).trans (hm_le k hk)
  exact mul_le_mul_of_nonneg_right hsum_le (hg_nn k hk)

set_option linter.constructorNameAsVariable false in
theorem abs_flowSum_smooth_sub_strip_le_u {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {d : ℝ} (hd : 100 < d) (u : Plane → ℝ) (hu_edge : EdgeLip1 p u)
    {xL xR : ℝ} (hxL : xL ∈ Set.Ioo (0 : ℝ) 1) (hxR : xR ∈ Set.Ioo (d - 1) d) :
    let prof := smoothStripProfile d (by linarith)
    let R_win : ℝ := d + prof.W + 10
    let hR_win : 0 ≤ R_win := by linarith [prof.one_le_W]
    let z₀ : Plane := WithLp.toLp 2 ![d / 2, 0]
    let R : ℝ := 2 * (d / 2 + 4 + prof.W)
    let E := edgesTouchingBall p hlf hcov z₀ (R + 2) (by dsimp only [R]; linarith [prof.one_le_W])
    let S_strip := stripNonzeroEdges p hlf hcov prof R_win hR_win xL xR
    let γ : VoronoiEdge (sites p) → ℝ → Plane := fun e t => e.pSite + t • (e.qSite - e.pSite)
    let flowSmooth : ℝ := ∑ e ∈ E, e.a * (u e.cPlus - u e.cMinus) *
      ∫ t in (0 : ℝ)..1, chi6 d (γ e t 0) * rho6 d (γ e t) * b6 d e.normal (γ e t)
    let flowStrip : ℝ := ∑ e ∈ S_strip,
      (prof.F e.qSite - prof.F e.pSite) * (u e.cPlus - u e.cMinus)
    |flowSmooth - flowStrip| ≤ 2 * (8448 * 384 * 21 * 125 * 195 * 20) := by
  classical
  intro prof R_win hR_win z₀ R E S_strip γ flowSmooth flowStrip
  have hd_pos : 0 < d := by linarith
  have hS_sub : S_strip ⊆ E := by
    intro e he
    simp only [S_strip, stripNonzeroEdges, Finset.mem_filter] at he
    obtain ⟨⟨y, hy_seg, hyL, hyR⟩, hFne⟩ := he.2
    dsimp only [E]
    rw [mem_edgesTouchingBall p hlf hcov z₀ (R + 2) _]
    left
    refine ⟨y, hy_seg, ?_⟩
    rw [Metric.mem_closedBall]
    have hy_in_W : |y 1| ≤ prof.W + 2 := by
      have hW_p : |e.pSite 1| ≤ prof.W ∨ |e.qSite 1| ≤ prof.W := by
        by_contra h; push Not at h
        apply hFne
        have hdist_pq : dist e.pSite e.qSite ≤ 2 := e.a_le_two p hcov rfl
        have hdy : |e.qSite 1 - e.pSite 1| ≤ 2 := (coord_abs_sub_le_dist e.qSite e.pSite 1).trans (by rwa [dist_comm])
        have hw_le_W : ∀ x : ℝ, w6 d x ≤ prof.W := fun x => prof.w_le_W x
        have hW_ge : 1 ≤ prof.W := prof.one_le_W
        have hF_lo : ∀ z : Plane, z 1 ≤ -prof.W → prof.F z = 0 := fun z hz => by
          change G6 (z 1 / w6 d (z 0)) = 0
          apply G6_eq_zero_of_le_neg_one
          rw [div_le_iff₀ (w6_pos hd_pos)]
          linarith [hw_le_W (z 0)]
        have hF_hi : ∀ z : Plane, prof.W ≤ z 1 → prof.F z = 1 := fun z hz => by
          change G6 (z 1 / w6 d (z 0)) = 1
          apply G6_eq_one_of_one_le
          rw [one_le_div (w6_pos hd_pos)]
          linarith [hw_le_W (z 0)]
        have hp_cases : e.pSite 1 < -prof.W ∨ prof.W < e.pSite 1 := by
          rcases lt_or_ge (e.pSite 1) 0 with hneg | hnn
          · left; rw [abs_of_neg hneg] at h; linarith [h.1]
          · right; rw [abs_of_nonneg hnn] at h; linarith [h.1]
        have hq_cases : e.qSite 1 < -prof.W ∨ prof.W < e.qSite 1 := by
          rcases lt_or_ge (e.qSite 1) 0 with hneg | hnn
          · left; rw [abs_of_neg hneg] at h; linarith [h.2]
          · right; rw [abs_of_nonneg hnn] at h; linarith [h.2]
        rcases hp_cases with hp | hp <;> rcases hq_cases with hq | hq
        · rw [hF_lo e.pSite hp.le, hF_lo e.qSite hq.le, sub_self]
        · linarith [(abs_le.mp hdy).2]
        · linarith [(abs_le.mp hdy).1]
        · rw [hF_hi e.pSite hp.le, hF_hi e.qSite hq.le, sub_self]
      have ⟨hp_d, hq_d⟩ := e.dist_le_one_of_mem_voronoiSeg p hcov rfl hy_seg
      rcases hW_p with hp | hq
      · have hdy : |y 1 - e.pSite 1| ≤ 1 := (coord_abs_sub_le_dist y e.pSite 1).trans hp_d
        linarith [(by simpa using abs_sub_le (y 1) (e.pSite 1) 0 : |y 1| ≤ |y 1 - e.pSite 1| + |e.pSite 1|)]
      · have hdy : |y 1 - e.qSite 1| ≤ 1 := (coord_abs_sub_le_dist y e.qSite 1).trans hq_d
        linarith [(by simpa using abs_sub_le (y 1) (e.qSite 1) 0 : |y 1| ≤ |y 1 - e.qSite 1| + |e.qSite 1|)]
    have hx_bd : |y 0 - d / 2| ≤ d / 2 := by
      rw [abs_le]; constructor <;> linarith [hxL.1, hxR.2]
    have htri : dist y z₀ ≤ |y 0 - d / 2| + |y 1| := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      have h0 : z₀ 0 = d / 2 := rfl
      have h1 : z₀ 1 = 0 := rfl
      rw [h0, h1, Real.dist_eq, Real.dist_eq, sub_zero]
      have hsq : |y 0 - d / 2| ^ 2 + |y 1| ^ 2 ≤ (|y 0 - d / 2| + |y 1|) ^ 2 := by
        nlinarith [abs_nonneg (y 0 - d / 2), abs_nonneg (y 1)]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    dsimp only [R]; linarith [prof.one_le_W, hd]
  -- Express difference as sum over E
  let tS : VoronoiEdge (sites p) → ℝ := fun e =>
    e.a * (u e.cPlus - u e.cMinus) *
      ∫ t in (0 : ℝ)..1, chi6 d (γ e t 0) * rho6 d (γ e t) * b6 d e.normal (γ e t)
  let tP : VoronoiEdge (sites p) → ℝ := fun e =>
    if e ∈ S_strip then (prof.F e.qSite - prof.F e.pSite) * (u e.cPlus - u e.cMinus) else 0
  have hdiff_eq : flowSmooth - flowStrip = ∑ e ∈ E, (tS e - tP e) := by
    have : flowStrip = ∑ e ∈ E, tP e := by
      dsimp only [flowStrip, tP]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS_sub]
    rw [this, ← Finset.sum_sub_distrib]
  -- Define boundary columns K_end = [-6, 2] ∪ [⌊d⌋ - 3, ⌊d⌋ + 6]
  let K_end : Finset ℤ := Finset.Icc (-6 : ℤ) 2 ∪ Finset.Icc (⌊d⌋ - 3) (⌊d⌋ + 6)
  let mkG : ℤ → ℤ → Plane := fun k m => WithLp.toLp 2 ![(k : ℝ), (m : ℝ)]
  let M_y : ℤ → ℤ := fun k => ⌈w6 d (k : ℝ)⌉ + 65
  let gridEnd : Finset (ℤ × ℤ) :=
    K_end.biUnion fun k => (Finset.Icc (-M_y k) (M_y k)).image (fun m => (k, m))
  let cellEdges : ℤ × ℤ → Finset (VoronoiEdge (sites p)) := fun g =>
    E.filter fun e => ⌊e.pSite 0⌋ = g.1 ∧ ⌊e.pSite 1⌋ = g.2
  -- Bound |tS e - tP e| pointwise
  have hedge_abs : ∀ e ∈ E, |tS e - tP e| ≤
      if (⌊e.pSite 0⌋, ⌊e.pSite 1⌋) ∈ gridEnd then
        2 * (e.a * e.ell * (384 * 21 * 125 / w6 d (⌊e.pSite 0⌋ : ℝ)))
      else 0 := by
    intro e he
    have ha_le : e.a ≤ 2 := e.a_le_two p hcov rfl
    have hdu : |u e.cPlus - u e.cMinus| ≤ e.ell :=
      abs_u_edge_sub_le_ell p u hu_edge e
    have hdist_γ : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (γ e t) e.pSite ≤ 2 := fun t ht => by
      have : γ e t - e.pSite = t • (e.qSite - e.pSite) := by simp [γ]
      rw [dist_eq_norm, this, norm_smul, Real.norm_of_nonneg ht.1, ← dist_eq_norm, dist_comm e.qSite]
      exact (mul_le_of_le_one_left dist_nonneg ht.2).trans ha_le
    have hdist_k : ∀ t ∈ Set.Icc (0 : ℝ) 1, |γ e t 0 - (⌊e.pSite 0⌋ : ℝ)| ≤ 3 := fun t ht => by
      have h1 : |γ e t 0 - e.pSite 0| ≤ 2 :=
        (coord_abs_sub_le_dist (γ e t) e.pSite 0).trans (hdist_γ t ht)
      have h2 : |e.pSite 0 - (⌊e.pSite 0⌋ : ℝ)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [Int.floor_le (e.pSite 0), Int.lt_floor_add_one (e.pSite 0)]
      exact (abs_sub_le _ _ _).trans (by linarith)
    have hcont_rb : Continuous (fun t : ℝ => rho6 d (γ e t) * b6 d e.normal (γ e t)) := by
      have ⟨hg, _, _, _, _, _, _, _, hw, hw', _, _⟩ := continuous_profile6_parts hd
      have hγc : Continuous (γ e) := continuous_const.add (continuous_id.smul continuous_const)
      have h0 : Continuous (fun t => γ e t 0) := (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp hγc)
      have h1 : Continuous (fun t => γ e t 1) := (continuous_apply 1).comp ((PiLp.continuous_ofLp 2 _).comp hγc)
      have hρ : Continuous (fun t => rho6 d (γ e t)) :=
        (hg.comp (h1.div (hw.comp h0) fun _ => (w6_pos hd_pos).ne')).div (hw.comp h0)
          fun _ => (w6_pos hd_pos).ne'
      have hb : Continuous (fun t => b6 d e.normal (γ e t)) :=
        continuous_const.sub (((h1.div (hw.comp h0) fun _ => (w6_pos hd_pos).ne').mul (hw'.comp h0)).mul continuous_const)
      exact hρ.mul hb
    have hcont_crb : Continuous (fun t : ℝ => chi6 d (γ e t 0) * rho6 d (γ e t) * b6 d e.normal (γ e t)) := by
      have ⟨_, _, _, _, hχ, _, _, _, _, _, _, _⟩ := continuous_profile6_parts hd
      have hγc : Continuous (γ e) := continuous_const.add (continuous_id.smul continuous_const)
      have h0 : Continuous (fun t => γ e t 0) := (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp hγc)
      exact ((hχ.comp h0).mul hcont_rb).congr fun t => by dsimp [Function.comp]; ring
    split_ifs with hmem
    · have hpt_rb : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          |rho6 d (γ e t) * b6 d e.normal (γ e t)| ≤ 384 * 21 * 125 / w6 d (⌊e.pSite 0⌋ : ℝ) := fun t ht => by
        have hw_comp : w6 d (⌊e.pSite 0⌋ : ℝ) ≤ 125 * w6 d (γ e t 0) := by
          have := (abs_le.mp (abs_w6_sub_le hd (⌊e.pSite 0⌋ : ℝ) (γ e t 0))).2
          rw [abs_sub_comm] at this
          nlinarith [one_le_w6 hd_pos (x := γ e t 0), hdist_k t ht]
        have hinv_w : 1 / w6 d (γ e t 0) ≤ 125 / w6 d (⌊e.pSite 0⌋ : ℝ) := by
          rw [div_le_div_iff₀ (w6_pos hd_pos) (w6_pos hd_pos)]; linarith
        calc |rho6 d (γ e t) * b6 d e.normal (γ e t)|
            ≤ 384 * 21 / w6 d (γ e t 0) := abs_rho6_mul_b6_le hd e (γ e t)
          _ = 384 * 21 * (1 / w6 d (γ e t 0)) := by ring
          _ ≤ 384 * 21 * (125 / w6 d (⌊e.pSite 0⌋ : ℝ)) := by nlinarith
          _ = 384 * 21 * 125 / w6 d (⌊e.pSite 0⌋ : ℝ) := by ring
      have htS_le : |tS e| ≤ e.a * e.ell * (384 * 21 * 125 / w6 d (⌊e.pSite 0⌋ : ℝ)) := by
        dsimp only [tS]
        rw [abs_mul, abs_mul, abs_of_pos e.a_pos]
        have hint_le : |∫ t in (0 : ℝ)..1, chi6 d (γ e t 0) * rho6 d (γ e t) * b6 d e.normal (γ e t)| ≤
            384 * 21 * 125 / w6 d (⌊e.pSite 0⌋ : ℝ) := by
          have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := MeasureTheory.volume)
            (by norm_num : (0 : ℝ) ≤ 1)
            (f := fun t => chi6 d (γ e t 0) * rho6 d (γ e t) * b6 d e.normal (γ e t))
          have h2 := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
            (hcont_crb.abs.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
            (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
            (fun t ht => by
              rw [show chi6 d (γ e t 0) * rho6 d (γ e t) * b6 d e.normal (γ e t) =
                chi6 d (γ e t 0) * (rho6 d (γ e t) * b6 d e.normal (γ e t)) by ring,
                abs_mul, abs_of_nonneg (chi6_nonneg d _)]
              calc chi6 d (γ e t 0) * |rho6 d (γ e t) * b6 d e.normal (γ e t)|
                  ≤ 1 * (384 * 21 * 125 / w6 d (⌊e.pSite 0⌋ : ℝ)) :=
                    mul_le_mul (chi6_le_one d _) (hpt_rb t ht) (abs_nonneg _) (by norm_num)
                _ = 384 * 21 * 125 / w6 d (⌊e.pSite 0⌋ : ℝ) := one_mul _)
          simpa using h1.trans h2
        exact mul_le_mul (mul_le_mul_of_nonneg_left hdu e.a_pos.le) hint_le (abs_nonneg _)
          (mul_nonneg e.a_pos.le e.ell_pos.le)
      have htP_le : |tP e| ≤ e.a * e.ell * (384 * 21 * 125 / w6 d (⌊e.pSite 0⌋ : ℝ)) := by
        dsimp only [tP]; split_ifs
        · rw [show prof.F e.qSite - prof.F e.pSite = F6 d e.qSite - F6 d e.pSite from rfl,
              eq16_edge_ftc_unit e hd_pos, abs_mul, abs_mul, abs_of_pos e.a_pos]
          have hint_le : |∫ t in (0 : ℝ)..1, rho6 d (γ e t) * b6 d e.normal (γ e t)| ≤
              384 * 21 * 125 / w6 d (⌊e.pSite 0⌋ : ℝ) := by
            have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := MeasureTheory.volume)
              (by norm_num : (0 : ℝ) ≤ 1)
              (f := fun t => rho6 d (γ e t) * b6 d e.normal (γ e t))
            have h2 := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
              (hcont_rb.abs.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
              (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) 0 1) hpt_rb
            simpa using h1.trans h2
          calc e.a * |∫ t in (0 : ℝ)..1, rho6 d (γ e t) * b6 d e.normal (γ e t)| *
                |u e.cPlus - u e.cMinus|
              ≤ e.a * (384 * 21 * 125 / w6 d (⌊e.pSite 0⌋ : ℝ)) * e.ell :=
                mul_le_mul (mul_le_mul_of_nonneg_left hint_le e.a_pos.le) hdu (abs_nonneg _)
                  (mul_nonneg e.a_pos.le (div_nonneg (by norm_num) (w6_pos hd_pos).le))
            _ = e.a * e.ell * (384 * 21 * 125 / w6 d (⌊e.pSite 0⌋ : ℝ)) := by ring
        · rw [abs_zero]
          exact mul_nonneg (mul_nonneg e.a_pos.le e.ell_pos.le)
            (div_nonneg (by norm_num) (w6_pos hd_pos).le)
      exact (abs_sub (tS e) (tP e)).trans (by linarith [htS_le, htP_le])
    · -- Outside gridEnd: either interior (where tS = tP exactly) or far outside (both 0)
      have heq0 : tS e = tP e := by
        by_cases hmid : 2 < e.pSite 0 ∧ e.pSite 0 < d - 2
        · -- Interior: χ₆ = 1 along γ, and e.cMinus ∈ (xL, xR)
          have hχ1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, chi6 d (γ e t 0) = 1 := fun t ht => by
            have h1 : |γ e t 0 - e.pSite 0| ≤ 2 :=
              (coord_abs_sub_le_dist (γ e t) e.pSite 0).trans (hdist_γ t ht)
            have hlo : -2 ≤ γ e t 0 := by linarith [hmid.1, (abs_le.mp h1).1]
            have hhi : γ e t 0 ≤ d + 2 := by linarith [hmid.2, (abs_le.mp h1).2]
            exact chi6_eq_one_on_Icc hlo hhi
          have htS_eq : tS e = (prof.F e.qSite - prof.F e.pSite) * (u e.cPlus - u e.cMinus) := by
            dsimp only [tS]
            have : ∫ t in (0 : ℝ)..1, chi6 d (γ e t 0) * rho6 d (γ e t) * b6 d e.normal (γ e t) =
                ∫ t in (0 : ℝ)..1, rho6 d (γ e t) * b6 d e.normal (γ e t) :=
              intervalIntegral.integral_congr fun t ht => by
                rw [hχ1 t (by rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht), one_mul]
            rw [this, show prof.F e.qSite - prof.F e.pSite = F6 d e.qSite - F6 d e.pSite from rfl, eq16_edge_ftc_unit e hd_pos]; ring
          rw [htS_eq]; dsimp only [tP]; split_ifs with hmemS
          · rfl
          · by_contra hFne
            apply hmemS
            have hFne' : prof.F e.qSite - prof.F e.pSite ≠ 0 := fun h => hFne (by rw [h, zero_mul])
            have hc_in : xL < e.cMinus 0 ∧ e.cMinus 0 < xR := by
              have h1 : |e.cMinus 0 - e.pSite 0| ≤ 1 :=
                (coord_abs_sub_le_dist e.cMinus e.pSite 0).trans
                  (e.dist_le_one_of_mem_voronoiSeg p hcov rfl (left_mem_segment ℝ _ _)).1
              constructor <;> linarith [hmid.1, hmid.2, (abs_le.mp h1).1, (abs_le.mp h1).2, hxL.2, hxR.1]
            exact mem_stripNonzeroEdges_of_meets_strip p hlf hcov prof hR_win
              (by dsimp only [R_win]; linarith [prof.one_le_W]) hxL.1 hxR.2 e
              ⟨e.cMinus, left_mem_segment ℝ _ _, hc_in.1, hc_in.2⟩ hFne'
        · -- Outside interior: either y is beyond w6 + 63 (both 0) or x is beyond [-5, d+5] (both 0)
          have hfar : (e.pSite 0 ≤ -5 ∨ d + 5 ≤ e.pSite 0) ∨
              w6 d (⌊e.pSite 0⌋ : ℝ) + 63 < |(⌊e.pSite 1⌋ : ℝ)| := by
            by_contra h; push Not at h
            apply hmem
            simp only [gridEnd, K_end, Finset.mem_biUnion, Finset.mem_image, Finset.mem_union,
              Finset.mem_Icc, Prod.mk.injEq]
            refine ⟨⌊e.pSite 0⌋, ?_, ⌊e.pSite 1⌋, ?_, rfl, rfl⟩
            · have hle2 : e.pSite 0 ≤ 2 ∨ d - 2 ≤ e.pSite 0 := by
                by_cases h1 : e.pSite 0 ≤ 2
                · exact Or.inl h1
                · exact Or.inr (by linarith [not_and.mp (fun h' => hmid h') (lt_of_not_ge h1)])
              rcases hle2 with hle | hge
              · left; constructor
                · exact_mod_cast (show (-6 : ℝ) ≤ (⌊e.pSite 0⌋ : ℝ) by linarith [h.1.1, Int.lt_floor_add_one (e.pSite 0)])
                · exact_mod_cast (show (⌊e.pSite 0⌋ : ℝ) ≤ 2 by linarith [hle, Int.floor_le (e.pSite 0)])
              · right; constructor
                · exact_mod_cast (show (⌊d⌋ : ℝ) - 3 ≤ (⌊e.pSite 0⌋ : ℝ) by linarith [hge, Int.floor_le d, Int.lt_floor_add_one (e.pSite 0)])
                · exact_mod_cast (show (⌊e.pSite 0⌋ : ℝ) ≤ (⌊d⌋ : ℝ) + 6 by linarith [h.1.2, Int.lt_floor_add_one d, Int.floor_le (e.pSite 0)])
            · have hMy : w6 d (⌊e.pSite 0⌋ : ℝ) + 63 ≤ (M_y ⌊e.pSite 0⌋ : ℝ) := by
                dsimp only [M_y]; push_cast; linarith [Int.le_ceil (w6 d (⌊e.pSite 0⌋ : ℝ))]
              have ⟨hl, hr⟩ := abs_le.mp (h.2.trans hMy)
              exact ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩
          have htS0 : tS e = 0 := by
            dsimp only [tS]
            have hzero : ∀ t ∈ Set.Icc (0 : ℝ) 1,
                chi6 d (γ e t 0) * rho6 d (γ e t) * b6 d e.normal (γ e t) = 0 := fun t ht => by
              rcases hfar with hx | hy
              · have hx_out : γ e t 0 ≤ -3 ∨ d + 3 ≤ γ e t 0 := by
                  have h1 : |γ e t 0 - e.pSite 0| ≤ 2 :=
                    (coord_abs_sub_le_dist (γ e t) e.pSite 0).trans (hdist_γ t ht)
                  rcases hx with hxl | hxr
                  · left; linarith [(abs_le.mp h1).2]
                  · right; linarith [(abs_le.mp h1).1]
                rw [(chi6_derivs_zero_outside hd hx_out).1, zero_mul, zero_mul]
              · have hdy : |γ e t 1 - (⌊e.pSite 1⌋ : ℝ)| ≤ 3 := by
                  have h1 : |γ e t 1 - e.pSite 1| ≤ 2 :=
                    (coord_abs_sub_le_dist (γ e t) e.pSite 1).trans (hdist_γ t ht)
                  have h2 : |e.pSite 1 - (⌊e.pSite 1⌋ : ℝ)| ≤ 1 := by
                    rw [abs_le]; constructor <;>
                      linarith [Int.floor_le (e.pSite 1), Int.lt_floor_add_one (e.pSite 1)]
                  exact (abs_sub_le _ _ _).trans (by linarith)
                have hw_diff : w6 d (γ e t 0) ≤ w6 d (⌊e.pSite 0⌋ : ℝ) + 60 := by
                  have := (abs_le.mp (abs_w6_sub_le hd (γ e t 0) (⌊e.pSite 0⌋ : ℝ))).2
                  linarith [hdist_k t ht]
                have hy_ge : w6 d (γ e t 0) ≤ |γ e t 1| := by
                  have := abs_sub_le (⌊e.pSite 1⌋ : ℝ) (γ e t 1) 0
                  simp only [sub_zero] at this
                  rw [abs_sub_comm (⌊e.pSite 1⌋ : ℝ) (γ e t 1)] at this
                  linarith
                rw [rho6_eq_zero_of_abs_ge hd_pos hy_ge, mul_zero, zero_mul]
            rw [intervalIntegral.integral_congr (fun t ht => hzero t (by
              rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht))]
            simp
          have htP0 : tP e = 0 := by
            dsimp only [tP]; split_ifs with hmemS
            · rcases hfar with hx | hy
              · exfalso
                simp only [S_strip, stripNonzeroEdges, Finset.mem_filter] at hmemS
                obtain ⟨y, hy_seg, hyL, hyR⟩ := hmemS.2.1
                have h1 : |y 0 - e.pSite 0| ≤ 1 :=
                  (coord_abs_sub_le_dist y e.pSite 0).trans
                    (e.dist_le_one_of_mem_voronoiSeg p hcov rfl hy_seg).1
                rcases hx with hxl | hxr
                · linarith [(abs_le.mp h1).2, hxL.1]
                · linarith [(abs_le.mp h1).1, hxR.2]
              · have hdy_pq : ∀ z : Plane, dist z e.pSite ≤ 2 → w6 d (z 0) ≤ |z 1| := fun z hz => by
                  have h1 : |z 1 - e.pSite 1| ≤ 2 := (coord_abs_sub_le_dist z e.pSite 1).trans hz
                  have h2 : |e.pSite 1 - (⌊e.pSite 1⌋ : ℝ)| ≤ 1 := by
                    rw [abs_le]; constructor <;>
                      linarith [Int.floor_le (e.pSite 1), Int.lt_floor_add_one (e.pSite 1)]
                  have hdy : |z 1 - (⌊e.pSite 1⌋ : ℝ)| ≤ 3 := (abs_sub_le _ _ _).trans (by linarith)
                  have hdx : |z 0 - (⌊e.pSite 0⌋ : ℝ)| ≤ 3 := by
                    have h1' : |z 0 - e.pSite 0| ≤ 2 := (coord_abs_sub_le_dist z e.pSite 0).trans hz
                    have h2' : |e.pSite 0 - (⌊e.pSite 0⌋ : ℝ)| ≤ 1 := by
                      rw [abs_le]; constructor <;>
                        linarith [Int.floor_le (e.pSite 0), Int.lt_floor_add_one (e.pSite 0)]
                    exact (abs_sub_le _ _ _).trans (by linarith)
                  have hw_diff : w6 d (z 0) ≤ w6 d (⌊e.pSite 0⌋ : ℝ) + 60 := by
                    have := (abs_le.mp (abs_w6_sub_le hd (z 0) (⌊e.pSite 0⌋ : ℝ))).2
                    linarith
                  have := abs_sub_le (⌊e.pSite 1⌋ : ℝ) (z 1) 0
                  simp only [sub_zero] at this
                  rw [abs_sub_comm (⌊e.pSite 1⌋ : ℝ) (z 1)] at this
                  linarith
                have hF0 : prof.F e.qSite - prof.F e.pSite = 0 := by
                  rw [show prof.F e.qSite - prof.F e.pSite = F6 d e.qSite - F6 d e.pSite from rfl, eq16_edge_ftc_unit e hd_pos]
                  have hz : ∀ t ∈ Set.Icc (0 : ℝ) 1, rho6 d (γ e t) * b6 d e.normal (γ e t) = 0 :=
                    fun t ht => by
                      rw [rho6_eq_zero_of_abs_ge hd_pos (hdy_pq (γ e t) (hdist_γ t ht)), zero_mul]
                  rw [intervalIntegral.integral_congr (fun t ht => hz t (by
                    rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht))]
                  simp
                rw [hF0, zero_mul]
            · rfl
          rw [htS0, htP0]
      rw [heq0, sub_self, abs_zero]
  -- Group by gridEnd cells and apply ballEdges30_mass_le
  have hmass_cell : ∀ g ∈ gridEnd, ∑ e ∈ cellEdges g, e.a * e.ell ≤ 8448 := fun g _ => by
    have hsub : cellEdges g ⊆ ballEdges p hlf hcov (mkG g.1 g.2) 30 (by norm_num) := by
      intro e he
      simp only [cellEdges, Finset.mem_filter] at he
      dsimp only [ballEdges]
      rw [mem_edgesTouchingBall p hlf hcov (mkG g.1 g.2) 30 (by norm_num)]
      left
      refine ⟨e.cMinus, left_mem_segment ℝ _ _, ?_⟩
      rw [Metric.mem_closedBall]
      have h1 : dist e.cMinus e.pSite ≤ 1 :=
        (e.dist_le_one_of_mem_voronoiSeg p hcov rfl (left_mem_segment ℝ _ _)).1
      have h2 : dist e.pSite (mkG g.1 g.2) ≤ 2 := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
        have hx : dist (e.pSite 0) (g.1 : ℝ) ≤ 1 := by
          rw [Real.dist_eq, abs_le, ← he.2.1]; constructor <;>
            linarith [Int.floor_le (e.pSite 0), Int.lt_floor_add_one (e.pSite 0)]
        have hy : dist (e.pSite 1) (g.2 : ℝ) ≤ 1 := by
          rw [Real.dist_eq, abs_le, ← he.2.2]; constructor <;>
            linarith [Int.floor_le (e.pSite 1), Int.lt_floor_add_one (e.pSite 1)]
        calc Real.sqrt (dist (e.pSite 0) (mkG g.1 g.2 0) ^ 2 + dist (e.pSite 1) (mkG g.1 g.2 1) ^ 2)
            ≤ Real.sqrt (1 ^ 2 + 1 ^ 2) := by
              apply Real.sqrt_le_sqrt
              have h0 : mkG g.1 g.2 0 = (g.1 : ℝ) := rfl
              have h1' : mkG g.1 g.2 1 = (g.2 : ℝ) := rfl
              rw [h0, h1']
              nlinarith [hx, hy, dist_nonneg (x := e.pSite 0) (y := (g.1 : ℝ)),
                dist_nonneg (x := e.pSite 1) (y := (g.2 : ℝ))]
          _ ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
          _ = 2 := by norm_num
      linarith [dist_triangle e.cMinus e.pSite (mkG g.1 g.2)]
    calc ∑ e ∈ cellEdges g, e.a * e.ell
        ≤ ∑ e ∈ ballEdges p hlf hcov (mkG g.1 g.2) 30 (by norm_num), e.a * e.ell :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ =>
            mul_nonneg e.a_pos.le e.ell_pos.le
      _ ≤ 8448 := ballEdges30_mass_le p hlf hcov (mkG g.1 g.2)
  have hsum_step : |flowSmooth - flowStrip| ≤
      ∑ g ∈ gridEnd, 2 * (8448 * (384 * 21 * 125 / w6 d (g.1 : ℝ))) := by
    let key : VoronoiEdge (sites p) → ℤ × ℤ := fun e => (⌊e.pSite 0⌋, ⌊e.pSite 1⌋)
    let gW : ℤ × ℤ → ℝ := fun g => 2 * (384 * 21 * 125 / w6 d (g.1 : ℝ))
    have hstep1 : |flowSmooth - flowStrip| ≤
        ∑ e ∈ E, if key e ∈ gridEnd then (e.a * e.ell) * gW (key e) else 0 := by
      rw [hdiff_eq]
      calc |∑ e ∈ E, (tS e - tP e)|
          ≤ ∑ e ∈ E, |tS e - tP e| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ e ∈ E, if key e ∈ gridEnd then (e.a * e.ell) * gW (key e) else 0 := by
            refine Finset.sum_le_sum fun e he => ?_
            have h := hedge_abs e he
            dsimp only [key, gW]
            by_cases hmem : (⌊e.pSite 0⌋, ⌊e.pSite 1⌋) ∈ gridEnd
            · simp only [hmem, ite_true] at h ⊢; linarith
            · simp only [hmem, ite_false] at h ⊢; exact h
    have hstep2 := sum_ite_mem_grid_mul_le E gridEnd key (fun e => e.a * e.ell) gW 8448
      (fun e => mul_nonneg e.a_pos.le e.ell_pos.le)
      (fun g _ => mul_nonneg (by norm_num) (div_nonneg (by norm_num) (w6_pos hd_pos).le))
      cellEdges
      (fun e he _ => Finset.mem_filter.mpr ⟨he, rfl, rfl⟩)
      hmass_cell
    have hstep3 : (∑ k ∈ gridEnd, 8448 * gW k) =
        ∑ g ∈ gridEnd, 2 * (8448 * (384 * 21 * 125 / w6 d (g.1 : ℝ))) :=
      Finset.sum_congr rfl fun g _ => by dsimp only [gW]; ring
    exact hstep1.trans (hstep2.trans_eq hstep3)
  -- Sum over y ∈ [-M_y k, M_y k], cancelling w6 d k, then bound card K_end ≤ 20
  have hsum_y : ∑ g ∈ gridEnd, 2 * (8448 * (384 * 21 * 125 / w6 d (g.1 : ℝ))) ≤
      (K_end.card : ℝ) * (2 * (8448 * 384 * 21 * 125 * 195)) := by
    have hdisj_k : (K_end : Set ℤ).PairwiseDisjoint
        (fun k => (Finset.Icc (-M_y k) (M_y k)).image (fun m => (k, m))) := by
      intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro g h1 h2
      simp only [Finset.mem_image] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
    change ∑ g ∈ K_end.biUnion (fun k => (Finset.Icc (-M_y k) (M_y k)).image (fun m => (k, m))), _ ≤ _
    rw [Finset.sum_biUnion hdisj_k]
    calc ∑ k ∈ K_end, ∑ g ∈ (Finset.Icc (-M_y k) (M_y k)).image (fun m => (k, m)),
            2 * (8448 * (384 * 21 * 125 / w6 d (g.1 : ℝ)))
        ≤ ∑ _k ∈ K_end, (2 * (8448 * 384 * 21 * 125 * 195)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
          have hconst : ∑ m ∈ Finset.Icc (-M_y k) (M_y k),
              2 * (8448 * (384 * 21 * 125 / w6 d ((k, m).1 : ℝ))) =
              ((Finset.Icc (-M_y k) (M_y k)).card : ℝ) *
                (2 * (8448 * (384 * 21 * 125 / w6 d (k : ℝ)))) := by
            simp [Finset.sum_const, nsmul_eq_mul]
          rw [hconst]
          have hcard : ((Finset.Icc (-M_y k) (M_y k)).card : ℝ) ≤ 195 * w6 d (k : ℝ) := by
            rw [Int.card_Icc]
            have hMnn : 0 ≤ M_y k := by dsimp [M_y]; linarith [Int.ceil_pos.mpr (w6_pos hd_pos (x := (k : ℝ)))]
            have hto : ((M_y k + 1 - -M_y k).toNat : ℝ) = (2 * M_y k + 1 : ℝ) := by
              have : M_y k + 1 - -M_y k = 2 * M_y k + 1 := by ring
              rw [this]; exact_mod_cast Int.toNat_of_nonneg (by omega)
            rw [hto]
            have hceil : (⌈w6 d (k : ℝ)⌉ : ℝ) ≤ w6 d (k : ℝ) + 1 := (Int.ceil_lt_add_one _).le
            dsimp only [M_y]; push_cast
            nlinarith [one_le_w6 hd_pos (x := (k : ℝ))]
          have hw_p : 0 < w6 d (k : ℝ) := w6_pos hd_pos
          calc ((Finset.Icc (-M_y k) (M_y k)).card : ℝ) * (2 * (8448 * (384 * 21 * 125 / w6 d (k : ℝ))))
              ≤ (195 * w6 d (k : ℝ)) * (2 * (8448 * (384 * 21 * 125 / w6 d (k : ℝ)))) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
            _ = 2 * (8448 * 384 * 21 * 125 * 195) := by field_simp [hw_p.ne']
      _ = (K_end.card : ℝ) * (2 * (8448 * 384 * 21 * 125 * 195)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hK_card : (K_end.card : ℝ) ≤ 20 := by
    have h1 : (Finset.Icc (-6 : ℤ) 2).card = 9 := by decide
    have h2 : (Finset.Icc (⌊d⌋ - 3) (⌊d⌋ + 6)).card = 10 := by
      rw [Int.card_Icc]; omega
    have hu : K_end.card ≤ 19 :=
      (Finset.card_union_le _ _).trans (by omega)
    exact_mod_cast hu.trans (by norm_num)
  calc |flowSmooth - flowStrip|
      ≤ (K_end.card : ℝ) * (2 * (8448 * 384 * 21 * 125 * 195)) := hsum_step.trans hsum_y
    _ ≤ 20 * (2 * (8448 * 384 * 21 * 125 * 195)) := mul_le_mul_of_nonneg_right hK_card (by norm_num)
    _ = 2 * (8448 * 384 * 21 * 125 * 195 * 20) := by norm_num

/-! ## Section 6d: Shared Case A/B/C Grid Absorption Framework -/


/-! ### Section 4: Generalized `GlobalAssembly` with shrinkage `β` -/


theorem sum_mCell_macroD'_le_surplus_u {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {d : ℝ} (hd : 100 < d) (u : Plane → ℝ) (hu_edge : EdgeLip1 p u)
    (W : ℝ) (hW_pos : 0 < W) (hW : ∀ x : ℝ, w6 d x ≤ W)
    (G : Finset (ℤ × ℤ))
    (hG : ∀ g ∈ G, (-6 ≤ g.1 ∧ (g.1 : ℝ) ≤ d + 6) ∧
      |(g.2 : ℝ)| ≤ w6 d (g.1 : ℝ) + 66) :
    let c₂ : ℝ := c6 / (2 * (4 : ℝ) ^ 6)
    let G_B := G.filter fun g => 10000 ≤ w6 d (g.1 : ℝ) ∧ |(g.2 : ℝ)| < w6 d (g.1 : ℝ) - 1500
    let mCell : ℤ × ℤ → ℝ := fun g => c₂ * hCell d g ^ 6 / w6 d (g.1 : ℝ)
    let mkG : ℤ × ℤ → Plane := fun g => WithLp.toLp 2 ![(g.1 : ℝ), (g.2 : ℝ)]
    let z₀ : Plane := WithLp.toLp 2 ![d / 2, 0]
    let R : ℝ := 2 * (d / 2 + 4 + W)
    let E := edgesTouchingBall p hlf hcov z₀ (R + 2) (by dsimp only [R]; linarith)
    let γ : VoronoiEdge (sites p) → ℝ → Plane := fun e t => e.pSite + t • (e.qSite - e.pSite)
    ∑ g ∈ G_B, mCell g * macroD' p hlf hcov (u) (mkG g) ≤
      4356 * ∑ e ∈ E, segS (u) e 0 e.ell *
        ∫ t in (0 : ℝ)..1, chi6 d (γ e t 0) * rho6 d (γ e t) := by
  classical
  intro c₂ G_B mCell mkG z₀ R E γ
  have hd_pos : 0 < d := by linarith
  have hc₂_pos : 0 < c₂ := by dsimp [c₂]; positivity [c6_pos]
  -- Helper: every edge touching closedBall (mkG g) 30 for g ∈ G_B lies in E
  have hsubE : ∀ g ∈ G_B, ballEdges p hlf hcov (mkG g) 30 (by norm_num) ⊆ E := by
    intro g hg e he
    have ⟨hgG, hw, hm⟩ := Finset.mem_filter.mp hg
    have ⟨⟨hk_lo, hk_hi⟩, _⟩ := hG g hgG
    have hgz : dist (mkG g) z₀ ≤ |(g.1 : ℝ) - d / 2| + |(g.2 : ℝ)| := by
      have h0 : dist (mkG g) z₀ = Real.sqrt (((g.1 : ℝ) - d / 2) ^ 2 + ((g.2 : ℝ) - 0) ^ 2) := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
        simp [mkG, z₀, Real.dist_eq]
      rw [h0]
      have hsq : ((g.1 : ℝ) - d / 2) ^ 2 + ((g.2 : ℝ) - 0) ^ 2 ≤
          (|(g.1 : ℝ) - d / 2| + |(g.2 : ℝ)|) ^ 2 := by
        nlinarith [sq_abs ((g.1 : ℝ) - d / 2), sq_abs (g.2 : ℝ),
                   abs_nonneg ((g.1 : ℝ) - d / 2), abs_nonneg (g.2 : ℝ)]
      calc Real.sqrt (((g.1 : ℝ) - d / 2) ^ 2 + ((g.2 : ℝ) - 0) ^ 2)
          ≤ Real.sqrt ((|(g.1 : ℝ) - d / 2| + |(g.2 : ℝ)|) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = |(g.1 : ℝ) - d / 2| + |(g.2 : ℝ)| :=
            Real.sqrt_sq (add_nonneg (abs_nonneg _) (abs_nonneg _))
    have hgx : |(g.1 : ℝ) - d / 2| ≤ d / 2 + 6 := by
      rw [abs_le]; constructor <;> linarith [show (-6 : ℝ) ≤ (g.1 : ℝ) by exact_mod_cast hk_lo]
    have hgy : |(g.2 : ℝ)| ≤ W := by linarith [hW (g.1 : ℝ)]
    have htouch := (mem_edgesTouchingBall p hlf hcov (mkG g) 30 (by norm_num)).mp he
    rw [mem_edgesTouchingBall p hlf hcov z₀ (R + 2) _]
    rcases htouch with ⟨y, hy_seg, hy_ball⟩ | ⟨y, hy_seg, hy_ball⟩
    · left; refine ⟨y, hy_seg, ?_⟩
      rw [Metric.mem_closedBall] at hy_ball ⊢
      have htri := dist_triangle y (mkG g) z₀
      dsimp only [R]; linarith
    · right; refine ⟨y, hy_seg, ?_⟩
      rw [Metric.mem_closedBall] at hy_ball ⊢
      have htri := dist_triangle y (mkG g) z₀
      dsimp only [R]; linarith
  -- Pointwise lower bound on the edge integral for each g ∈ G_B and e ∈ ballEdges (mkG g) 30
  have hint_ge : ∀ g ∈ G_B, ∀ e ∈ ballEdges p hlf hcov (mkG g) 30 (by norm_num),
      mCell g ≤ ∫ t in (0 : ℝ)..1, chi6 d (γ e t 0) * rho6 d (γ e t) := by
    intro g hg e he
    have ⟨_, hw, hm⟩ := Finset.mem_filter.mp hg
    have htouch := (mem_edgesTouchingBall p hlf hcov (mkG g) 30 (by norm_num)).mp he
    obtain ⟨y, hy_or, hy_ball⟩ : ∃ y, (y ∈ e.voronoiSeg ∨ y ∈ e.dualSeg) ∧ dist y (mkG g) ≤ 30 := by
      rcases htouch with ⟨y, h1, h2⟩ | ⟨y, h1, h2⟩
      · exact ⟨y, Or.inl h1, by simpa [Metric.mem_closedBall] using h2⟩
      · exact ⟨y, Or.inr h1, by simpa [Metric.mem_closedBall] using h2⟩
    have ⟨_, _, _, _, hχ, _, _, _, hw_c, _, _, _⟩ := continuous_profile6_parts hd
    have hg_c : Continuous g6 :=
      continuous_iff_continuousAt.mpr fun x => (hasDerivAt_g6 x).continuousAt
    have hγ_c : Continuous (γ e) := by dsimp [γ]; fun_prop
    have hw_ne : ∀ z : Plane, w6 d (z 0) ≠ 0 := fun z => (w6_pos hd_pos).ne'
    have hf_c : Continuous (fun t : ℝ => chi6 d (γ e t 0) * rho6 d (γ e t)) := by
      have hc0 : Continuous (fun t : ℝ => γ e t 0) :=
        (EuclideanSpace.proj (0 : Fin 2)).continuous.comp hγ_c
      have hc1 : Continuous (fun t : ℝ => γ e t 1) :=
        (EuclideanSpace.proj (1 : Fin 2)).continuous.comp hγ_c
      have hξ : Continuous (fun t : ℝ => γ e t 1 / w6 d (γ e t 0)) :=
        hc1.div (hw_c.comp hc0) (fun t => hw_ne (γ e t))
      exact (hχ.comp hc0).mul ((hg_c.comp hξ).div (hw_c.comp hc0) (fun t => hw_ne (γ e t)))
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        mCell g ≤ chi6 d (γ e t 0) * rho6 d (γ e t) := by
      intro t ht
      have hdt : dist (γ e t) (mkG g) ≤ 35 :=
        (dist_triangle (γ e t) y (mkG g)).trans
          (by linarith [(dist_dualPt_and_pSite_le_two p hcov e hy_or ht).1])
      exact chi6_rho6_ge_on_interior_ball hd hw hm hdt
    calc mCell g = ∫ _ in (0 : ℝ)..1, mCell g := by simp
      _ ≤ ∫ t in (0 : ℝ)..1, chi6 d (γ e t 0) * rho6 d (γ e t) :=
          intervalIntegral.integral_mono_on (by norm_num)
            (intervalIntegrable_const) (hf_c.intervalIntegrable 0 1) hpt
  -- For each edge e ∈ E, at most 4356 grid points g ∈ G_B have e ∈ ballEdges (mkG g) 30
  have hcard_g : ∀ e ∈ E,
      ((G_B.filter fun g => e ∈ ballEdges p hlf hcov (mkG g) 30 (by norm_num)).card : ℝ) ≤ 4356 := by
    intro e _
    let box : Finset (ℤ × ℤ) :=
      Finset.Icc (⌊e.pSite 0⌋ - 32) (⌊e.pSite 0⌋ + 33) ×ˢ
      Finset.Icc (⌊e.pSite 1⌋ - 32) (⌊e.pSite 1⌋ + 33)
    have hsub : (G_B.filter fun g => e ∈ ballEdges p hlf hcov (mkG g) 30 (by norm_num)) ⊆ box := by
      intro g hg
      have he := (Finset.mem_filter.mp hg).2
      have htouch := (mem_edgesTouchingBall p hlf hcov (mkG g) 30 (by norm_num)).mp he
      obtain ⟨y, hy_or, hy_ball⟩ : ∃ y, (y ∈ e.voronoiSeg ∨ y ∈ e.dualSeg) ∧ dist y (mkG g) ≤ 30 := by
        rcases htouch with ⟨y, h1, h2⟩ | ⟨y, h1, h2⟩
        · exact ⟨y, Or.inl h1, by simpa [Metric.mem_closedBall] using h2⟩
        · exact ⟨y, Or.inr h1, by simpa [Metric.mem_closedBall] using h2⟩
      have hp_y : dist e.pSite y ≤ 2 :=
        (dist_dualPt_and_pSite_le_two p hcov e hy_or ⟨le_rfl, zero_le_one⟩).2
      have hp_g : dist e.pSite (mkG g) ≤ 32 :=
        (dist_triangle e.pSite y (mkG g)).trans (by linarith)
      have hx : |e.pSite 0 - (g.1 : ℝ)| ≤ 32 :=
        (coord_abs_sub_le_dist e.pSite (mkG g) 0).trans hp_g
      have hy : |e.pSite 1 - (g.2 : ℝ)| ≤ 32 :=
        (coord_abs_sub_le_dist e.pSite (mkG g) 1).trans hp_g
      simp only [box, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · exact_mod_cast (by linarith [(abs_le.mp hx).2, Int.floor_le (e.pSite 0)] :
          (⌊e.pSite 0⌋ : ℝ) - 32 ≤ (g.1 : ℝ))
      · exact_mod_cast (by linarith [(abs_le.mp hx).1, Int.lt_floor_add_one (e.pSite 0)] :
          (g.1 : ℝ) ≤ (⌊e.pSite 0⌋ : ℝ) + 33)
      · exact_mod_cast (by linarith [(abs_le.mp hy).2, Int.floor_le (e.pSite 1)] :
          (⌊e.pSite 1⌋ : ℝ) - 32 ≤ (g.2 : ℝ))
      · exact_mod_cast (by linarith [(abs_le.mp hy).1, Int.lt_floor_add_one (e.pSite 1)] :
          (g.2 : ℝ) ≤ (⌊e.pSite 1⌋ : ℝ) + 33)
    have hcard_box : box.card ≤ 4356 := by
      have h1 : (Finset.Icc (⌊e.pSite 0⌋ - 32) (⌊e.pSite 0⌋ + 33)).card = 66 := by
        rw [Int.card_Icc]; omega
      have h2 : (Finset.Icc (⌊e.pSite 1⌋ - 32) (⌊e.pSite 1⌋ + 33)).card = 66 := by
        rw [Int.card_Icc]; omega
      rw [Finset.card_product, h1, h2]
    exact_mod_cast (Finset.card_le_card hsub).trans hcard_box
  -- Exchange sums
  let I_e : VoronoiEdge (sites p) → ℝ :=
    fun e => ∫ t in (0 : ℝ)..1, chi6 d (γ e t 0) * rho6 d (γ e t)
  have hI_nn : ∀ e : VoronoiEdge (sites p), 0 ≤ I_e e := fun e =>
    intervalIntegral.integral_nonneg (by norm_num) fun t _ => chi6_rho6_nonneg hd_pos (γ e t)
  calc ∑ g ∈ G_B, mCell g * macroD' p hlf hcov (u) (mkG g)
      = ∑ g ∈ G_B, ∑ e ∈ ballEdges p hlf hcov (mkG g) 30 (by norm_num),
          mCell g * segS (u) e 0 e.ell :=
        Finset.sum_congr rfl fun g _ => Finset.mul_sum _ _ _
    _ ≤ ∑ g ∈ G_B, ∑ e ∈ ballEdges p hlf hcov (mkG g) 30 (by norm_num),
          I_e e * segS (u) e 0 e.ell :=
        Finset.sum_le_sum fun g hg => Finset.sum_le_sum fun e he =>
          mul_le_mul_of_nonneg_right (hint_ge g hg e he)
            (segS_nonneg_u hlf hcov u hu_edge e le_rfl le_rfl)
    _ ≤ ∑ g ∈ G_B, ∑ e ∈ E,
          if e ∈ ballEdges p hlf hcov (mkG g) 30 (by norm_num) then
            I_e e * segS (u) e 0 e.ell
          else 0 := by
        refine Finset.sum_le_sum fun g hg => ?_
        rw [← Finset.sum_filter,
            show E.filter (fun e => e ∈ ballEdges p hlf hcov (mkG g) 30 (by norm_num)) =
              ballEdges p hlf hcov (mkG g) 30 (by norm_num) from
              Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (hsubE g hg))]
    _ = ∑ e ∈ E, ∑ g ∈ G_B,
          if e ∈ ballEdges p hlf hcov (mkG g) 30 (by norm_num) then
            I_e e * segS (u) e 0 e.ell
          else 0 := Finset.sum_comm
    _ = ∑ e ∈ E, ((G_B.filter fun g => e ∈ ballEdges p hlf hcov (mkG g) 30 (by norm_num)).card : ℝ) *
          (I_e e * segS (u) e 0 e.ell) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ e ∈ E, 4356 * (I_e e * segS (u) e 0 e.ell) :=
        Finset.sum_le_sum fun e he =>
          mul_le_mul_of_nonneg_right (hcard_g e he)
            (mul_nonneg (hI_nn e) (segS_nonneg_u hlf hcov u hu_edge e le_rfl le_rfl))
    _ = 4356 * ∑ e ∈ E, segS (u) e 0 e.ell * I_e e := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring

set_option maxHeartbeats 1200000 in

theorem sum_vertex_weak_error_le_beta {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {d : ℝ} (hd : 100 < d) {β : ℝ} (hβ_nn : 0 ≤ β) (u : Plane → ℝ) (hu_edge : EdgeLip1 p u) (hu_safe : SafeSquareLip1 p β u)
    (W : ℝ) (hW_pos : 0 < W) (hW : ∀ x : ℝ, w6 d x ≤ W)
    (V : Finset Plane) (hV : ∀ c ∈ V, IsRealVertex p hlf hcov c) :
    let C_L : ℝ := Real.sqrt 25344 + Real.sqrt 8448
    let C_rect : ℝ := max 2560 (1050 * 81 * C_L)
    let C₄ : ℝ := max (2 * C_rect) 6400
    let C_w : ℝ := 5000000 * (10000 : ℝ) ^ 3 / 3
    let C_A : ℝ := C_w * C₄
    let c₁ : ℝ := 1 / (4356 * 64)
    let c₂ : ℝ := c6 / (2 * (4 : ℝ) ^ 6)
    let S16 : ℝ := ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(16 : ℝ) / 15))
    let S14 : ℝ := ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(14 : ℝ) / 5))
    let C_B : ℝ := (3 / 4) * (C_A ^ ((4 : ℝ) / 3) / (2 * c₁ * c₂) ^ ((1 : ℝ) / 3))
    let C_A_tot : ℝ := C_A * (25344 : ℝ) ^ ((1 : ℝ) / 4) * ((12 * 10 ^ 10 + 18) * 20134)
    let C_B_tot : ℝ := 5 * C_B * (6 : ℝ) ^ ((16 : ℝ) / 15) * (2 * (S16 + 9))
    let C_C_tot : ℝ := C_A * (25344 : ℝ) ^ ((1 : ℝ) / 4) * (1563 : ℝ) ^ 4 * 3140 *
      (6 : ℝ) ^ ((14 : ℝ) / 5) * (2 * (S14 + 9))
    let z₀ : Plane := WithLp.toLp 2 ![d / 2, 0]
    let R : ℝ := 2 * (d / 2 + 4 + W)
    let E := edgesTouchingBall p hlf hcov z₀ (R + 2) (by dsimp only [R]; linarith)
    let γ : VoronoiEdge (sites p) → ℝ → Plane := fun e t => e.pSite + t • (e.qSite - e.pSite)
    ∑ c ∈ V, |∫ z in realDualPolygon p hlf hcov c,
        ((nearestDist p hlf hcov c) ^ 2 - 1) / 3 * phi6_prod d (toP z) ∂volume| ≤
      (1 / 128) * (∑ e ∈ E, segS (u) e 0 e.ell *
        ∫ t in (0 : ℝ)..1, chi6 d (γ e t 0) * rho6 d (γ e t)) +
      (C_A_tot + C_B_tot + C_C_tot) + 1729 * C_A * β * (d + 1) := by
  classical
  intro C_L C_rect C₄ C_w C_A c₁ c₂ S16 S14 C_B C_A_tot C_B_tot C_C_tot z₀ R E γ
  have hd_pos : 0 < d := by linarith
  have hC₄_pos : 0 < C₄ := by dsimp [C₄]; positivity
  have hCw_pos : 0 < C_w := by dsimp [C_w]; positivity
  have hCA_pos : 0 < C_A := mul_pos hCw_pos hC₄_pos
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  let mkG : ℤ × ℤ → Plane := fun g => WithLp.toLp 2 ![(g.1 : ℝ), (g.2 : ℝ)]
  let K_grid : Finset ℤ := Finset.Icc (-6 : ℤ) (⌊d⌋ + 6)
  let M_y : ℤ → ℤ := fun k => ⌈w6 d (k : ℝ)⌉ + 64
  let G : Finset (ℤ × ℤ) :=
    K_grid.biUnion fun k => (Finset.Icc (-M_y k) (M_y k)).image (fun m => (k, m))
  have hG : ∀ g ∈ G, (-6 ≤ g.1 ∧ (g.1 : ℝ) ≤ d + 6) ∧
      |(g.2 : ℝ)| ≤ w6 d (g.1 : ℝ) + 66 := by
    intro g hg
    simp only [G, K_grid, M_y, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc] at hg
    rcases hg with ⟨k, ⟨hk1, hk2⟩, m, ⟨hm1, hm2⟩, rfl⟩
    refine ⟨⟨hk1, ?_⟩, ?_⟩
    · have : (k : ℝ) ≤ (⌊d⌋ : ℝ) + 6 := by exact_mod_cast hk2
      linarith [Int.floor_le d]
    · have hceil := Int.ceil_lt_add_one (w6 d (k : ℝ))
      have hm1' : -((⌈w6 d (k : ℝ)⌉ : ℝ) + 64) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hm2' : (m : ℝ) ≤ (⌈w6 d (k : ℝ)⌉ : ℝ) + 64 := by exact_mod_cast hm2
      change |(m : ℝ)| ≤ w6 d (k : ℝ) + 66
      rw [abs_le]
      constructor <;> linarith [Int.le_ceil (w6 d (k : ℝ))]
  -- Bound each vertex c ∈ V by its cell g = (⌊c 0⌋, ⌊c 1⌋)
  have hcell_pt : ∀ c : Plane,
      dist c (mkG (⌊c 0⌋, ⌊c 1⌋)) ≤ 2 := by
    intro c
    have h0 : |c 0 - (⌊c 0⌋ : ℝ)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [Int.floor_le (c 0), Int.lt_floor_add_one (c 0)]
    have h1 : |c 1 - (⌊c 1⌋ : ℝ)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [Int.floor_le (c 1), Int.lt_floor_add_one (c 1)]
    have hsq : dist c (mkG (⌊c 0⌋, ⌊c 1⌋)) =
        Real.sqrt ((c 0 - (⌊c 0⌋ : ℝ)) ^ 2 + (c 1 - (⌊c 1⌋ : ℝ)) ^ 2) := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [mkG, Real.dist_eq]
    rw [hsq]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by
      have ha : (c 0 - (⌊c 0⌋ : ℝ)) ^ 2 ≤ 1 := by
        have := sq_le_sq' (by linarith [(abs_le.mp h0).1]) (abs_le.mp h0).2; linarith
      have hb : (c 1 - (⌊c 1⌋ : ℝ)) ^ 2 ≤ 1 := by
        have := sq_le_sq' (by linarith [(abs_le.mp h1).1]) (abs_le.mp h1).2; linarith
      linarith⟩
  have hvertex_le : ∀ c ∈ V,
      |∫ z in realDualPolygon p hlf hcov c,
          ((nearestDist p hlf hcov c) ^ 2 - 1) / 3 * phi6_prod d (toP z) ∂volume| ≤
        if (⌊c 0⌋, ⌊c 1⌋) ∈ G then
          (volume (interior (realDualPolygon p hlf hcov c))).toReal *
            (1 - nearestDist p hlf hcov c ^ 2) *
            (C_w * (w6 d (⌊c 0⌋ : ℝ)) ^ (-3 : ℝ) * hCell d (⌊c 0⌋, ⌊c 1⌋) ^ 4)
        else 0 := by
    intro c hc
    set g : ℤ × ℤ := (⌊c 0⌋, ⌊c 1⌋)
    by_cases hgG : g ∈ G
    · simp only [hgG, ↓reduceIte]
      have hRc_lo : 0 ≤ nearestDist p hlf hcov c := nearestDist_nonneg p hlf hcov c
      have hRc_hi : nearestDist p hlf hcov c ≤ 1 := nearestDist_le_one p hlf hcov c
      have h1_sub : 0 ≤ 1 - nearestDist p hlf hcov c ^ 2 := by nlinarith
      rw [setIntegral_realDualPolygon_eq_interior p hlf hcov (hV c hc)]
      have hfin : volume (interior (realDualPolygon p hlf hcov c)) ≠ ⊤ := by
        have hsub : interior (realDualPolygon p hlf hcov c) ⊆ Metric.closedBall c 1 :=
          interior_subset.trans (realDualPolygon_subset_closedBall p hlf hcov c)
        exact ne_top_of_le_ne_top (MeasureTheory.measure_closedBall_lt_top.ne)
          (MeasureTheory.measure_mono hsub)
      have hpt : ∀ z ∈ interior (realDualPolygon p hlf hcov c),
          ‖((nearestDist p hlf hcov c) ^ 2 - 1) / 3 * phi6_prod d (toP z)‖ ≤
            (1 - nearestDist p hlf hcov c ^ 2) *
              (C_w * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * hCell d g ^ 4) := by
        intro z hz
        have hdz : dist z c ≤ 1 := by
          simpa [Metric.mem_closedBall] using
            realDualPolygon_subset_closedBall p hlf hcov c (interior_subset hz)
        have hdg : dist z (mkG g) ≤ 3 :=
          (dist_triangle z c (mkG g)).trans (by linarith [hcell_pt c])
        have hphi := abs_phi6_le_w_h hd z
        have hw3 := w6_neg3_le_on_dist_le_3 hd hdg
        have hh := hDist_le_hCell hd g z hdg
        have hh4 : hDist (z 1 / w6 d (z 0)) ^ 4 ≤ hCell d g ^ 4 :=
          pow_le_pow_left₀ (hDist_nonneg _) hh 4
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3),
            show |(nearestDist p hlf hcov c) ^ 2 - 1| = 1 - nearestDist p hlf hcov c ^ 2 by
              rw [abs_of_nonpos (by nlinarith)]; ring]
        change (1 - nearestDist p hlf hcov c ^ 2) / 3 * |phi6 d z| ≤ _
        have hphi_le : |phi6 d z| ≤
            5000000 * ((10000 : ℝ) ^ 3 * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ)) * hCell d g ^ 4 := by
          calc |phi6 d z|
              ≤ 5000000 * (w6 d (z 0)) ^ (-3 : ℝ) * hDist (z 1 / w6 d (z 0)) ^ 4 := hphi
            _ ≤ 5000000 * ((10000 : ℝ) ^ 3 * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ)) * hCell d g ^ 4 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hw3 (by norm_num)) hh4
                  (pow_nonneg (hDist_nonneg _) 4) (by positivity [w6_pos hd_pos (x := (g.1 : ℝ))])
        calc (1 - nearestDist p hlf hcov c ^ 2) / 3 * |phi6 d z|
            ≤ (1 - nearestDist p hlf hcov c ^ 2) / 3 *
                (5000000 * ((10000 : ℝ) ^ 3 * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ)) * hCell d g ^ 4) :=
              mul_le_mul_of_nonneg_left hphi_le (by positivity)
          _ = (1 - nearestDist p hlf hcov c ^ 2) *
                (C_w * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * hCell d g ^ 4) := by dsimp [C_w]; ring
      have hbd := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := volume)
        (s := interior (realDualPolygon p hlf hcov c)) hfin.lt_top hpt
      rw [Real.norm_eq_abs] at hbd
      exact hbd.trans_eq (by
        rw [show (volume (interior (realDualPolygon p hlf hcov c))).toReal =
            volume.real (interior (realDualPolygon p hlf hcov c)) from rfl]
        ring)
    · simp only [hgG, ↓reduceIte]
      have hzero : ∀ z ∈ realDualPolygon p hlf hcov c, phi6_prod d (toP z) = 0 := by
        intro z hz
        have hdz : dist z c ≤ 1 := by
          simpa [Metric.mem_closedBall] using realDualPolygon_subset_closedBall p hlf hcov c hz
        have hdg : dist z (mkG g) ≤ 3 :=
          (dist_triangle z c (mkG g)).trans (by linarith [hcell_pt c])
        have hx : |z 0 - (g.1 : ℝ)| ≤ 3 := (coord_abs_sub_le_dist z (mkG g) 0).trans hdg
        have hy : |z 1 - (g.2 : ℝ)| ≤ 3 := (coord_abs_sub_le_dist z (mkG g) 1).trans hdg
        have hwd := abs_w6_sub_le hd (z 0) (g.1 : ℝ)
        have hnot : ¬ ((-6 ≤ g.1 ∧ g.1 ≤ ⌊d⌋ + 6) ∧
            (-M_y g.1 ≤ g.2 ∧ g.2 ≤ M_y g.1)) := by
          intro ⟨⟨hk1, hk2⟩, ⟨hm1, hm2⟩⟩
          exact hgG (by
            simp only [G, K_grid, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc]
            exact ⟨g.1, ⟨hk1, hk2⟩, g.2, ⟨hm1, hm2⟩, rfl⟩)
        change phi6 d z = 0
        have ⟨_, _, hφ0⟩ := fields6_zero_outside hd (toP z) (by
          by_contra h
          push Not at h
          have hx_in : -3 ≤ z 0 ∧ z 0 ≤ d + 3 := ⟨h.1.1.le, h.1.2.le⟩
          have hy_in : |z 1| < w6 d (z 0) := h.2
          apply hnot
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
          · exact_mod_cast (by linarith [(abs_le.mp hx).2] : (-6 : ℝ) ≤ (g.1 : ℝ))
          · have hlt : (g.1 : ℝ) < (⌊d⌋ : ℝ) + 7 := by
              linarith [(abs_le.mp hx).1, Int.lt_floor_add_one d]
            have hltZ : g.1 < ⌊d⌋ + 7 := by exact_mod_cast hlt
            omega
          · change -(⌈w6 d (g.1 : ℝ)⌉ + 64) ≤ g.2
            exact_mod_cast (by
              have h1 := (abs_le.mp hy).2
              have h2 := (abs_le.mp hy_in.le).1
              have h3 := (abs_le.mp hwd).2
              have hwd60 : w6 d (z 0) - w6 d (g.1 : ℝ) ≤ 60 := by linarith
              linarith [Int.le_ceil (w6 d (g.1 : ℝ))] :
              -((⌈w6 d (g.1 : ℝ)⌉ : ℝ) + 64) ≤ (g.2 : ℝ))
          · change g.2 ≤ ⌈w6 d (g.1 : ℝ)⌉ + 64
            exact_mod_cast (by
              have h1 := (abs_le.mp hy).1
              have h2 := (abs_le.mp hy_in.le).2
              have h3 := (abs_le.mp hwd).2
              have hwd60 : w6 d (z 0) - w6 d (g.1 : ℝ) ≤ 60 := by linarith
              linarith [Int.le_ceil (w6 d (g.1 : ℝ))] :
              (g.2 : ℝ) ≤ (⌈w6 d (g.1 : ℝ)⌉ : ℝ) + 64))
        exact hφ0
      have hint_zero : ∫ z in realDualPolygon p hlf hcov c,
          ((nearestDist p hlf hcov c) ^ 2 - 1) / 3 * phi6_prod d (toP z) ∂volume = 0 := by
        rw [MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero]
        intro z hz; simp [hzero z hz]
      simp [hint_zero]
  -- Group by cell g ∈ G and apply real_weighted_area_bound_eq4
  let D : ℤ × ℤ → ℝ := fun g => macroD' p hlf hcov (u) (mkG g)
  let Vcell : ℤ × ℤ → Finset Plane := fun g => V.filter fun c => (⌊c 0⌋, ⌊c 1⌋) = g
  let fV : Plane → ℝ := fun c =>
    (volume (interior (realDualPolygon p hlf hcov c))).toReal *
      (1 - nearestDist p hlf hcov c ^ 2)
  have hfV_nn : ∀ c : Plane, 0 ≤ fV c := fun c => by
    have h1 := nearestDist_le_one p hlf hcov c
    have h0 := nearestDist_nonneg p hlf hcov c
    exact mul_nonneg ENNReal.toReal_nonneg (by nlinarith)
  have hgroup : ∑ c ∈ V, |∫ z in realDualPolygon p hlf hcov c,
      ((nearestDist p hlf hcov c) ^ 2 - 1) / 3 * phi6_prod d (toP z) ∂volume| ≤
      ∑ g ∈ G, C_A * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * hCell d g ^ 4 * ((D g) ^ ((1 : ℝ) / 4) + β) := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := V.filter fun c => (⌊c 0⌋, ⌊c 1⌋) ∈ G) (t := G)
      (g := fun c => (⌊c 0⌋, ⌊c 1⌋))
      (fun c hc => (Finset.mem_filter.mp hc).2)
      (f := fun c => fV c * (C_w * (w6 d (⌊c 0⌋ : ℝ)) ^ (-3 : ℝ) * hCell d (⌊c 0⌋, ⌊c 1⌋) ^ 4))
    calc ∑ c ∈ V, |∫ z in realDualPolygon p hlf hcov c,
          ((nearestDist p hlf hcov c) ^ 2 - 1) / 3 * phi6_prod d (toP z) ∂volume|
        ≤ ∑ c ∈ V, if (⌊c 0⌋, ⌊c 1⌋) ∈ G then
            fV c * (C_w * (w6 d (⌊c 0⌋ : ℝ)) ^ (-3 : ℝ) * hCell d (⌊c 0⌋, ⌊c 1⌋) ^ 4)
          else 0 := Finset.sum_le_sum hvertex_le
      _ = ∑ c ∈ V.filter fun c => (⌊c 0⌋, ⌊c 1⌋) ∈ G,
            fV c * (C_w * (w6 d (⌊c 0⌋ : ℝ)) ^ (-3 : ℝ) * hCell d (⌊c 0⌋, ⌊c 1⌋) ^ 4) :=
          (Finset.sum_filter _ _).symm
      _ = ∑ g ∈ G, ∑ c ∈ (V.filter fun c => (⌊c 0⌋, ⌊c 1⌋) ∈ G).filter (fun c => (⌊c 0⌋, ⌊c 1⌋) = g),
            fV c * (C_w * (w6 d (⌊c 0⌋ : ℝ)) ^ (-3 : ℝ) * hCell d (⌊c 0⌋, ⌊c 1⌋) ^ 4) := hfib.symm
      _ ≤ ∑ g ∈ G, C_A * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * hCell d g ^ 4 * ((D g) ^ ((1 : ℝ) / 4) + β) := by
          refine Finset.sum_le_sum fun g hg => ?_
          have hfact : ∑ c ∈ (V.filter fun c => (⌊c 0⌋, ⌊c 1⌋) ∈ G).filter (fun c => (⌊c 0⌋, ⌊c 1⌋) = g),
              fV c * (C_w * (w6 d (⌊c 0⌋ : ℝ)) ^ (-3 : ℝ) * hCell d (⌊c 0⌋, ⌊c 1⌋) ^ 4) =
              (∑ c ∈ (V.filter fun c => (⌊c 0⌋, ⌊c 1⌋) ∈ G).filter (fun c => (⌊c 0⌋, ⌊c 1⌋) = g), fV c) *
                (C_w * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * hCell d g ^ 4) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun c hc => ?_
            have hcg := (Finset.mem_filter.mp hc).2
            rw [← hcg]
          rw [hfact]
          have hsubV : (V.filter fun c => (⌊c 0⌋, ⌊c 1⌋) ∈ G).filter (fun c => (⌊c 0⌋, ⌊c 1⌋) = g) ⊆
              realVerticesInBall p hlf hcov (mkG g) 3 (by norm_num) := by
            intro c hc
            have ⟨hc1, hcg⟩ := Finset.mem_filter.mp hc
            have hcV := (Finset.mem_filter.mp hc1).1
            exact mem_realVerticesInBall_of_isRealVertex p hlf hcov (by norm_num)
              (by rw [Metric.mem_closedBall, ← hcg]; exact (hcell_pt c).trans (by norm_num))
              (hV c hcV)
          have harea : ∑ c ∈ (V.filter fun c => (⌊c 0⌋, ⌊c 1⌋) ∈ G).filter (fun c => (⌊c 0⌋, ⌊c 1⌋) = g),
              fV c ≤ C₄ * ((D g) ^ ((1 : ℝ) / 4) + β) :=
            (Finset.sum_le_sum_of_subset_of_nonneg hsubV fun c _ _ => hfV_nn c).trans
              (real_weighted_area_bound_eq4_beta p hlf hcov hβ_nn u hu_edge hu_safe (mkG g))
          calc (∑ c ∈ (V.filter fun c => (⌊c 0⌋, ⌊c 1⌋) ∈ G).filter (fun c => (⌊c 0⌋, ⌊c 1⌋) = g), fV c) *
                (C_w * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * hCell d g ^ 4)
              ≤ (C₄ * ((D g) ^ ((1 : ℝ) / 4) + β)) *
                  (C_w * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * hCell d g ^ 4) :=
                mul_le_mul_of_nonneg_right harea
                  (by positivity [w6_pos hd_pos (x := (g.1 : ℝ)), hCell_nonneg d g])
            _ = C_A * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * hCell d g ^ 4 * ((D g) ^ ((1 : ℝ) / 4) + β) := by
                dsimp [C_A]; ring
  have hsplit : ∑ g ∈ G, C_A * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * hCell d g ^ 4 * ((D g) ^ ((1 : ℝ) / 4) + β) =
      (∑ g ∈ G, C_A * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * hCell d g ^ 4 * (D g) ^ ((1 : ℝ) / 4)) +
      (∑ g ∈ G, C_A * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * hCell d g ^ 4 * β) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ => by ring
  have hbeta_err : ∑ g ∈ G, C_A * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * hCell d g ^ 4 * β ≤
      1729 * C_A * β * (d + 1) := by
    have hterm : ∀ g ∈ G, C_A * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * hCell d g ^ 4 * β ≤
        (C_A * β) * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) := fun g _ => by
      have hh0 := hCell_nonneg d g
      have hh1 := hCell_le_one d g
      have hh4 : hCell d g ^ 4 ≤ 1 := pow_le_one₀ hh0 hh1
      have hw_nn : 0 ≤ (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) := Real.rpow_nonneg (w6_pos hd_pos).le _
      have hcoef : 0 ≤ C_A * β * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) := by positivity
      calc C_A * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * hCell d g ^ 4 * β
          = (C_A * β * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ)) * hCell d g ^ 4 := by ring
        _ ≤ (C_A * β * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hh4 hcoef
        _ = (C_A * β) * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) := by ring
    have hcol : ∀ k : ℤ, ∑ m ∈ Finset.Icc (-M_y k) (M_y k),
        (w6 d (k : ℝ)) ^ (-3 : ℝ) ≤ 133 := fun k => by
      have hw1 : 1 ≤ w6 d (k : ℝ) := one_le_w6 (x := (k : ℝ)) hd_pos
      have hw_pos : 0 < w6 d (k : ℝ) := by linarith
      have hcard : ((Finset.Icc (-M_y k) (M_y k)).card : ℝ) ≤ 133 * w6 d (k : ℝ) := by
        have hM_nn : 0 ≤ M_y k := by
          dsimp [M_y]
          have : (0 : ℤ) ≤ ⌈w6 d (k : ℝ)⌉ := Int.ceil_nonneg hw_pos.le
          omega
        have hc : (Finset.Icc (-M_y k) (M_y k)).card = (2 * M_y k + 1).toNat := by
          rw [Int.card_Icc]; congr 1; omega
        rw [hc]
        have hcast : ((2 * M_y k + 1).toNat : ℝ) = (2 * M_y k + 1 : ℤ) := by
          exact_mod_cast Int.toNat_of_nonneg (by omega)
        rw [hcast]
        push_cast
        have hceil : (⌈w6 d (k : ℝ)⌉ : ℝ) ≤ w6 d (k : ℝ) + 1 := (Int.ceil_lt_add_one _).le
        dsimp [M_y]; push_cast; linarith
      have hrp : w6 d (k : ℝ) * (w6 d (k : ℝ)) ^ (-3 : ℝ) = (w6 d (k : ℝ)) ^ (-2 : ℝ) := by
        have h := Real.rpow_add hw_pos (1 : ℝ) (-3 : ℝ)
        rw [Real.rpow_one] at h
        rw [← h]; norm_num
      have hw_m2 : (w6 d (k : ℝ)) ^ (-2 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hw1 (by norm_num)
      calc ∑ _m ∈ Finset.Icc (-M_y k) (M_y k), (w6 d (k : ℝ)) ^ (-3 : ℝ)
          = ((Finset.Icc (-M_y k) (M_y k)).card : ℝ) * (w6 d (k : ℝ)) ^ (-3 : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (133 * w6 d (k : ℝ)) * (w6 d (k : ℝ)) ^ (-3 : ℝ) :=
              mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hw_pos.le _)
        _ = 133 * (w6 d (k : ℝ)) ^ (-2 : ℝ) := by rw [mul_assoc, hrp]
        _ ≤ 133 * 1 := mul_le_mul_of_nonneg_left hw_m2 (by norm_num)
        _ = 133 := by norm_num
    have hsum_G : ∑ g ∈ G, (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) ≤ 133 * (13 * (d + 1)) := by
      have hG_eq : ∑ g ∈ G, (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) =
          ∑ k ∈ K_grid, ∑ _m ∈ Finset.Icc (-M_y k) (M_y k), (w6 d (k : ℝ)) ^ (-3 : ℝ) := by
        dsimp only [G]
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_image]
          intro a _ b _ hab
          exact (Prod.ext_iff.mp hab).2
        · intro k₁ _ k₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro g hg1 hg2
          simp only [Finset.mem_image] at hg1 hg2
          obtain ⟨_, _, rfl⟩ := hg1
          obtain ⟨_, _, heq⟩ := hg2
          exact hne (Prod.ext_iff.mp heq).1.symm
      rw [hG_eq]
      have hK_card : (K_grid.card : ℝ) ≤ 13 * (d + 1) := by
        have hc : K_grid.card = (⌊d⌋ + 13).toNat := by
          dsimp [K_grid]; rw [Int.card_Icc]; congr 1; omega
        rw [hc]
        have hf_nn : 0 ≤ ⌊d⌋ := Int.floor_nonneg.mpr hd_pos.le
        have hcast : ((⌊d⌋ + 13).toNat : ℝ) = (⌊d⌋ + 13 : ℤ) := by
          exact_mod_cast Int.toNat_of_nonneg (by omega)
        rw [hcast]; push_cast
        linarith [Int.floor_le d]
      calc ∑ k ∈ K_grid, ∑ _m ∈ Finset.Icc (-M_y k) (M_y k), (w6 d (k : ℝ)) ^ (-3 : ℝ)
          ≤ ∑ _k ∈ K_grid, (133 : ℝ) := Finset.sum_le_sum fun k _ => hcol k
        _ = (K_grid.card : ℝ) * 133 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (13 * (d + 1)) * 133 := mul_le_mul_of_nonneg_right hK_card (by norm_num)
        _ = 133 * (13 * (d + 1)) := by ring
    calc ∑ g ∈ G, C_A * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * hCell d g ^ 4 * β
        ≤ ∑ g ∈ G, (C_A * β) * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) := Finset.sum_le_sum hterm
      _ = (C_A * β) * ∑ g ∈ G, (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) := by rw [Finset.mul_sum]
      _ ≤ (C_A * β) * (133 * (13 * (d + 1))) :=
          mul_le_mul_of_nonneg_left hsum_G (by positivity)
      _ = 1729 * C_A * β * (d + 1) := by ring
  have habs := sum_cell_absorption_grid_le hd hCA_pos hc₁_pos G hG D
    (fun g _ => macroD'_nonneg_u p hlf hcov u hu_edge (mkG g))
    (fun g _ => macroD'_le_const_u p hlf hcov u hu_edge (mkG g))
  have hov := sum_mCell_macroD'_le_surplus_u p hlf hcov hd u hu_edge W hW_pos hW G hG
  calc ∑ c ∈ V, |∫ z in realDualPolygon p hlf hcov c,
        ((nearestDist p hlf hcov c) ^ 2 - 1) / 3 * phi6_prod d (toP z) ∂volume|
      ≤ ∑ g ∈ G, C_A * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * hCell d g ^ 4 * ((D g) ^ ((1 : ℝ) / 4) + β) :=
        hgroup
    _ = (∑ g ∈ G, C_A * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * hCell d g ^ 4 * (D g) ^ ((1 : ℝ) / 4)) +
        (∑ g ∈ G, C_A * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * hCell d g ^ 4 * β) := hsplit
    _ ≤ ((c₁ / 2) * (∑ g ∈ G.filter fun g => 10000 ≤ w6 d (g.1 : ℝ) ∧ |(g.2 : ℝ)| < w6 d (g.1 : ℝ) - 1500,
          c₂ * hCell d g ^ 6 / w6 d (g.1 : ℝ) * D g) + (C_A_tot + C_B_tot + C_C_tot)) +
        1729 * C_A * β * (d + 1) := add_le_add habs hbeta_err
    _ ≤ ((c₁ / 2) * (4356 * ∑ e ∈ E, segS u e 0 e.ell *
          ∫ t in (0 : ℝ)..1, chi6 d (γ e t 0) * rho6 d (γ e t)) +
        (C_A_tot + C_B_tot + C_C_tot)) + 1729 * C_A * β * (d + 1) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hov (by positivity : (0 : ℝ) ≤ c₁ / 2)) le_rfl) le_rfl
    _ = (1 / 128) * (∑ e ∈ E, segS u e 0 e.ell *
          ∫ t in (0 : ℝ)..1, chi6 d (γ e t 0) * rho6 d (γ e t)) +
        (C_A_tot + C_B_tot + C_C_tot) + 1729 * C_A * β * (d + 1) := by dsimp [c₁]; ring


/-! ### Section 5: Generalized `FinalClosure` edge jump bound and transfer theorems -/


noncomputable def rot45 (z : ℝ × ℝ) : ℝ × ℝ :=
  ((z.1 + z.2) / Real.sqrt 2, (z.1 - z.2) / Real.sqrt 2)

private lemma rot45_invol (z : ℝ × ℝ) : rot45 (rot45 z) = z := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  ext <;> simp only [rot45] <;> field_simp [hpos.ne'] <;> rw [hsq] <;> ring

private lemma rot45_dot (a b : ℝ × ℝ) :
    (rot45 a).1 * (rot45 b).1 + (rot45 a).2 * (rot45 b).2 = a.1 * b.1 + a.2 * b.2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  simp only [rot45]
  field_simp [hpos.ne']
  rw [hsq]; ring

private lemma rot45_norm_sq (a : ℝ × ℝ) :
    (rot45 a).1 ^ 2 + (rot45 a).2 ^ 2 = a.1 ^ 2 + a.2 ^ 2 := by
  simpa only [sq] using rot45_dot a a

private lemma rot45_sub (a b : ℝ × ℝ) : rot45 (a - b) = rot45 a - rot45 b := by
  ext <;> simp only [rot45, Prod.fst_sub, Prod.snd_sub] <;> ring

private lemma energyAt_rot45 (c : ℝ × ℝ) (Rc : ℝ) (z : ℝ × ℝ) :
    energyAt (rot45 c) Rc (rot45 z) = energyAt c Rc z := by
  unfold energyAt
  have h := rot45_norm_sq (z - c)
  rw [rot45_sub] at h
  simp only [Prod.fst_sub, Prod.snd_sub] at h
  rw [h]

/-- The cubic field `H_c` rotated into the 45° frame where `θ_e = |τ_x - 1/√2|`. -/
noncomputable def cubicFieldAt45 (c : ℝ × ℝ) (Rc : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  rot45 (cubicFieldAt (rot45 c) Rc (rot45 z))

private lemma cubicFieldAt45_dot_eq (c : ℝ × ℝ) (Rc : ℝ) (z v : ℝ × ℝ) :
    (cubicFieldAt45 c Rc z).1 * v.1 + (cubicFieldAt45 c Rc z).2 * v.2 =
      (cubicFieldAt (rot45 c) Rc (rot45 z)).1 * (rot45 v).1 +
      (cubicFieldAt (rot45 c) Rc (rot45 z)).2 * (rot45 v).2 := by
  unfold cubicFieldAt45
  calc (rot45 (cubicFieldAt (rot45 c) Rc (rot45 z))).1 * v.1 +
        (rot45 (cubicFieldAt (rot45 c) Rc (rot45 z))).2 * v.2
      = (rot45 (cubicFieldAt (rot45 c) Rc (rot45 z))).1 * (rot45 (rot45 v)).1 +
        (rot45 (cubicFieldAt (rot45 c) Rc (rot45 z))).2 * (rot45 (rot45 v)).2 := by
        rw [rot45_invol]
    _ = _ := rot45_dot _ _

private lemma norm_cubicFieldAt45_le_three (c : ℝ × ℝ) (Rc : ℝ) (z : ℝ × ℝ)
    (hRc_lo : 0 ≤ Rc) (hRc_hi : Rc ≤ 1)
    (hdist : (c.1 - z.1) ^ 2 + (c.2 - z.2) ^ 2 ≤ 1) :
    Real.sqrt ((cubicFieldAt45 c Rc z).1 ^ 2 + (cubicFieldAt45 c Rc z).2 ^ 2) ≤ 3 := by
  unfold cubicFieldAt45
  rw [rot45_norm_sq]
  have hdist45 : ((rot45 c).1 - (rot45 z).1) ^ 2 + ((rot45 c).2 - (rot45 z).2) ^ 2 ≤ 1 := by
    have h := rot45_norm_sq (c - z)
    rw [rot45_sub] at h
    simp only [Prod.fst_sub, Prod.snd_sub] at h
    linarith
  exact norm_cubicFieldAt_le_three hRc_lo hRc_hi hdist45

/-- Exact Fréchet derivative of `z ↦ cubicFieldAt c Rc z` (as a `ℝ × ℝ → ℝ × ℝ` map). -/
private noncomputable def dCubicFieldAt (c : ℝ × ℝ) (Rc : ℝ) (z : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let α := c.1 - z.1
  let β := c.2 - z.2
  let E := energyAt c Rc z
  let dx1 := α ^ 2 - E + β ^ 2
  let dy1 := 3 * α * β
  let dx2 := 3 * α * β
  let dy2 := β ^ 2 - E + α ^ 2
  (dx1 • ContinuousLinearMap.fst ℝ ℝ ℝ + dy1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (dx2 • ContinuousLinearMap.fst ℝ ℝ ℝ + dy2 • ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma hasFDerivAt_cubicFieldAt (c : ℝ × ℝ) (Rc : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (cubicFieldAt c Rc) (dCubicFieldAt c Rc z) z := by
  have h1 : HasFDerivAt (fun w : ℝ × ℝ => w.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun w : ℝ × ℝ => w.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasFDerivAt_snd
  have hα : HasFDerivAt (fun w : ℝ × ℝ => c.1 - w.1) (-ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    convert (hasFDerivAt_const c.1 z).sub h1 using 1
    simp only [zero_sub]
  have hβ : HasFDerivAt (fun w : ℝ × ℝ => c.2 - w.2) (-ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    convert (hasFDerivAt_const c.2 z).sub h2 using 1
    simp only [zero_sub]
  have hα2 : HasFDerivAt (fun w : ℝ × ℝ => (w.1 - c.1) ^ 2)
      ((2 * (z.1 - c.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    have := (h1.sub (hasFDerivAt_const c.1 z)).pow 2
    convert this using 1
    apply ContinuousLinearMap.ext; intro v; simp
  have hβ2 : HasFDerivAt (fun w : ℝ × ℝ => (w.2 - c.2) ^ 2)
      ((2 * (z.2 - c.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    have := (h2.sub (hasFDerivAt_const c.2 z)).pow 2
    convert this using 1
    apply ContinuousLinearMap.ext; intro v; simp
  have hE : HasFDerivAt (energyAt c Rc)
      ((c.1 - z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (c.2 - z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    have := ((hasFDerivAt_const (Rc ^ 2) z).sub (hα2.add hβ2)).const_mul ((2 : ℝ)⁻¹)
    convert this using 1
    · funext w; simp only [energyAt, Pi.sub_apply, Pi.add_apply]; ring
    · apply ContinuousLinearMap.ext; intro v; simp; ring
  have hcβ2 : HasFDerivAt (fun w : ℝ × ℝ => (c.2 - w.2) ^ 2)
      (-(2 * (c.2 - z.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    have := hβ.pow 2
    convert this using 1
    apply ContinuousLinearMap.ext; intro v; simp
  have hcα2 : HasFDerivAt (fun w : ℝ × ℝ => (c.1 - w.1) ^ 2)
      (-(2 * (c.1 - z.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    have := hα.pow 2
    convert this using 1
    apply ContinuousLinearMap.ext; intro v; simp
  have hH1 : HasFDerivAt (fun w : ℝ × ℝ => (cubicFieldAt c Rc w).1)
      (((c.1 - z.1) ^ 2 - energyAt c Rc z + (c.2 - z.2) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (3 * (c.1 - z.1) * (c.2 - z.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    have := (hE.mul hα).sub (hα.mul hcβ2)
    have hfun : (energyAt c Rc * (fun w => c.1 - w.1) - (fun w => c.1 - w.1) * fun w => (c.2 - w.2) ^ 2) =
        fun w => (cubicFieldAt c Rc w).1 := funext fun w => by
      simp only [Pi.sub_apply, Pi.mul_apply, cubicFieldAt]
    rw [hfun] at this
    convert this using 1
    apply ContinuousLinearMap.ext; intro v; simp; ring
  have hH2 : HasFDerivAt (fun w : ℝ × ℝ => (cubicFieldAt c Rc w).2)
      ((3 * (c.1 - z.1) * (c.2 - z.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       ((c.2 - z.2) ^ 2 - energyAt c Rc z + (c.1 - z.1) ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    have := (hE.mul hβ).sub (hβ.mul hcα2)
    have hfun : (energyAt c Rc * (fun w => c.2 - w.2) - (fun w => c.2 - w.2) * fun w => (c.1 - w.1) ^ 2) =
        fun w => (cubicFieldAt c Rc w).2 := funext fun w => by
      simp only [Pi.sub_apply, Pi.mul_apply, cubicFieldAt]
    rw [hfun] at this
    convert this using 1
    apply ContinuousLinearMap.ext; intro v; simp; ring
  exact hH1.prodMk hH2

/-- Linear map corresponding to `rot45`. -/
private noncomputable def rot45CLM : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((Real.sqrt 2)⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
    ((Real.sqrt 2)⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ))

private lemma rot45CLM_apply (z : ℝ × ℝ) : rot45CLM z = rot45 z := by
  ext <;> simp [rot45CLM, rot45, div_eq_inv_mul]
  ring

private lemma hasFDerivAt_cubicFieldAt45 (c : ℝ × ℝ) (Rc : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (cubicFieldAt45 c Rc)
      (rot45CLM.comp ((dCubicFieldAt (rot45 c) Rc (rot45 z)).comp rot45CLM)) z := by
  have hrot : HasFDerivAt rot45 rot45CLM z := by
    have heq : rot45 = rot45CLM := funext fun w => (rot45CLM_apply w).symm
    rw [heq]; exact rot45CLM.hasFDerivAt
  have h := rot45CLM.hasFDerivAt.comp z
    ((hasFDerivAt_cubicFieldAt (rot45 c) Rc (rot45 z)).comp z hrot)
  have hfun : (⇑rot45CLM ∘ cubicFieldAt (rot45 c) Rc ∘ rot45) = cubicFieldAt45 c Rc :=
    funext fun w => by simp [Function.comp_apply, cubicFieldAt45, rot45CLM_apply]
  rwa [hfun] at h

/-- Divergence of `cubicFieldAt45 - cubicFieldAt` vanishes identically! -/
private lemma div_cubicFieldAt45_sub_eq_zero (c : ℝ × ℝ) (Rc : ℝ) (z : ℝ × ℝ) :
    let dΔ := (rot45CLM.comp ((dCubicFieldAt (rot45 c) Rc (rot45 z)).comp rot45CLM)) -
      dCubicFieldAt c Rc z
    (dΔ (1, 0)).1 + (dΔ (0, 1)).2 = 0 := by
  intro dΔ
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hE := energyAt_rot45 c Rc z
  have hnorm := rot45_norm_sq (c - z)
  rw [rot45_sub] at hnorm
  simp only [Prod.fst_sub, Prod.snd_sub] at hnorm
  dsimp only [dΔ, dCubicFieldAt, rot45CLM]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
    Prod.fst_sub, Prod.snd_sub, add_apply, sub_apply, smul_apply, smul_eq_mul]
  rw [hE]
  field_simp [hpos.ne']
  rw [hsq]
  linarith [hnorm]

private noncomputable def dualMid {S : Set Plane} (e : VoronoiEdge S) : Plane :=
  ((1 : ℝ) / 2) • (e.pSite + e.qSite)

private lemma e_tau_unit {S : Set Plane} (e : VoronoiEdge S) :
    e.tau 0 ^ 2 + e.tau 1 ^ 2 = 1 := by
  have hsq : ‖e.tau‖ ^ 2 = 1 := by rw [e.norm_tau]; norm_num
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
  simpa [Real.norm_eq_abs, sq_abs] using hsq

private lemma e_normal_coords {S : Set Plane} (e : VoronoiEdge S) :
    e.normal 0 = -e.tau 1 ∧ e.normal 1 = e.tau 0 := by
  constructor <;> simp [VoronoiEdge.normal, rot90]

private lemma e_q_sub_p_eq_a_smul_normal {S : Set Plane} (e : VoronoiEdge S) :
    e.qSite - e.pSite = e.a • e.normal := by
  have ha : e.a ≠ 0 := e.a_pos.ne'
  have h : (e.a)⁻¹ • (e.qSite - e.pSite) = e.normal := e.normal_eq
  rw [← h, smul_smul, mul_inv_cancel₀ ha, one_smul]

private lemma e_q_sub_p_coords {S : Set Plane} (e : VoronoiEdge S) :
    e.qSite 0 - e.pSite 0 = e.a * (-e.tau 1) ∧
    e.qSite 1 - e.pSite 1 = e.a * e.tau 0 := by
  have hqp := e_q_sub_p_eq_a_smul_normal e
  have ⟨hn0, hn1⟩ := e_normal_coords e
  constructor
  · have h0 := congrArg (fun v : Plane => v 0) hqp
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h0
    rw [h0, hn0]
  · have h1 := congrArg (fun v : Plane => v 1) hqp
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h1
    rw [h1, hn1]

private lemma vertex_sub_dualMid_decomp {S : Set Plane}
    (e : VoronoiEdge S) {c : Plane}
    (hc_p : c ∈ voronoiCell S e.pSite)
    (hc_q : c ∈ voronoiCell S e.qSite) :
    let h := (c 0 - dualMid e 0) * e.tau 0 + (c 1 - dualMid e 1) * e.tau 1
    c 0 - dualMid e 0 = h * e.tau 0 ∧
    c 1 - dualMid e 1 = h * e.tau 1 := by
  intro h
  have hdist_eq : dist c e.pSite = dist c e.qSite :=
    le_antisymm (hc_p e.qSite e.hqS) (hc_q e.pSite e.hpS)
  have hsq_eq : (c 0 - e.pSite 0) ^ 2 + (c 1 - e.pSite 1) ^ 2 =
      (c 0 - e.qSite 0) ^ 2 + (c 1 - e.qSite 1) ^ 2 := by
    have h1 : dist c e.pSite ^ 2 = dist c e.qSite ^ 2 := by rw [hdist_eq]
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Fin.sum_univ_two, Fin.sum_univ_two] at h1
    simpa [Real.dist_eq, sq_abs] using h1
  have horth_qp : (c 0 - dualMid e 0) * (e.qSite 0 - e.pSite 0) +
      (c 1 - dualMid e 1) * (e.qSite 1 - e.pSite 1) = 0 := by
    simp only [dualMid, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply]
    linarith
  have ⟨hqp0, hqp1⟩ := e_q_sub_p_coords e
  have horth : (c 0 - dualMid e 0) * (-e.tau 1) + (c 1 - dualMid e 1) * e.tau 0 = 0 := by
    rw [hqp0, hqp1] at horth_qp
    have : e.a * ((c 0 - dualMid e 0) * (-e.tau 1) + (c 1 - dualMid e 1) * e.tau 0) = 0 := by
      linarith
    exact (mul_eq_zero.mp this).resolve_left e.a_pos.ne'
  have hunit := e_tau_unit e
  set dx := c 0 - dualMid e 0
  set dy := c 1 - dualMid e 1
  set u := e.tau 0
  set v := e.tau 1
  constructor
  · change dx = (dx * u + dy * v) * u
    linear_combination -dx * hunit - v * horth
  · change dy = (dx * u + dy * v) * v
    linear_combination -dy * hunit + u * horth

private lemma dualMid_sub_pSite_coords {S : Set Plane} (e : VoronoiEdge S) (i : Fin 2) :
    dualMid e i - e.pSite i = (e.qSite i - e.pSite i) / 2 := by
  simp only [dualMid, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply]
  ring

private lemma dist_dualMid_le_one {ι : Type u} (p : ι → Plane)
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (e : VoronoiEdge (sites p)) {c : Plane}
    (hc_p : c ∈ voronoiCell (sites p) e.pSite)
    (hc_q : c ∈ voronoiCell (sites p) e.qSite) :
    let h := (c 0 - dualMid e 0) * e.tau 0 + (c 1 - dualMid e 1) * e.tau 1
    |h| ≤ 1 := by
  intro h
  have hdist_le1 : dist c e.pSite ≤ 1 := by
    obtain ⟨i, hi⟩ := hcov c
    exact (hc_p (p i) ⟨i, rfl⟩).trans (by simpa [Metric.mem_closedBall] using hi)
  have ⟨hd0, hd1⟩ := vertex_sub_dualMid_decomp e hc_p hc_q
  have ⟨hqp0, hqp1⟩ := e_q_sub_p_coords e
  have hunit := e_tau_unit e
  have hsq : dist c e.pSite ^ 2 = h ^ 2 + (e.a / 2) ^ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs]
    have hm0 : c 0 - e.pSite 0 = h * e.tau 0 + e.a * (-e.tau 1) / 2 := by
      rw [← hqp0, ← hd0]; linarith [dualMid_sub_pSite_coords e 0]
    have hm1 : c 1 - e.pSite 1 = h * e.tau 1 + e.a * e.tau 0 / 2 := by
      rw [← hqp1, ← hd1]; linarith [dualMid_sub_pSite_coords e 1]
    rw [hm0, hm1]
    linear_combination (h ^ 2 + (e.a / 2) ^ 2) * hunit
  have hh_sq : h ^ 2 ≤ 1 := by
    have : dist c e.pSite ^ 2 ≤ 1 := by nlinarith [dist_nonneg (x := c) (y := e.pSite)]
    nlinarith [sq_nonneg (e.a / 2)]
  exact abs_le_of_sq_le_sq (by linarith) (by norm_num)

private lemma hp_sub_hm_eq_ell {S : Set Plane} (e : VoronoiEdge S) :
    let hp := (e.cPlus 0 - dualMid e 0) * e.tau 0 + (e.cPlus 1 - dualMid e 1) * e.tau 1
    let hm := (e.cMinus 0 - dualMid e 0) * e.tau 0 + (e.cMinus 1 - dualMid e 1) * e.tau 1
    hp - hm = e.ell := by
  intro hp hm
  have hunit := e_tau_unit e
  have hdiff0 : e.cPlus 0 - e.cMinus 0 = e.ell * e.tau 0 := by
    simp only [VoronoiEdge.tau, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
    field_simp [e.ell_pos.ne']
  have hdiff1 : e.cPlus 1 - e.cMinus 1 = e.ell * e.tau 1 := by
    simp only [VoronoiEdge.tau, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
    field_simp [e.ell_pos.ne']
  change ((e.cPlus 0 - dualMid e 0) * e.tau 0 + (e.cPlus 1 - dualMid e 1) * e.tau 1) -
      ((e.cMinus 0 - dualMid e 0) * e.tau 0 + (e.cMinus 1 - dualMid e 1) * e.tau 1) = e.ell
  have : ((e.cPlus 0 - dualMid e 0) * e.tau 0 + (e.cPlus 1 - dualMid e 1) * e.tau 1) -
      ((e.cMinus 0 - dualMid e 0) * e.tau 0 + (e.cMinus 1 - dualMid e 1) * e.tau 1) =
      (e.cPlus 0 - e.cMinus 0) * e.tau 0 + (e.cPlus 1 - e.cMinus 1) * e.tau 1 := by ring
  rw [this, hdiff0, hdiff1]
  linear_combination e.ell * hunit

/-- Pure algebraic identity matching `cubicFieldAt · τ` with `CubicEdgeIntegral.traceNormal`. -/
private lemma traceNormal_alg (u v h l a : ℝ) (hunit : u ^ 2 + v ^ 2 = 1) :
    let α := h * u - l * v
    let β := h * v + l * u
    let E := a ^ 2 / 8 - l ^ 2 / 2
    (E * α - α * β ^ 2) * u + (E * β - β * α ^ 2) * v =
      traceNormal u v a h l := by
  intro α β E
  unfold traceNormal cubicDot
  dsimp only [α, β, E]
  linear_combination (a ^ 2 / 8 - l ^ 2 / 2) * h * hunit

private lemma cubicFieldAt45_dot_tau_eq_traceNormal {S : Set Plane}
    (e : VoronoiEdge S) {c : Plane} {Rc : ℝ}
    (hc_p : c ∈ voronoiCell S e.pSite)
    (hc_q : c ∈ voronoiCell S e.qSite)
    (hRc : dist c e.pSite = Rc) (t : ℝ) :
    let γt : ℝ × ℝ := toP e.pSite + t • (toP e.qSite - toP e.pSite)
    let h := (c 0 - dualMid e 0) * e.tau 0 + (c 1 - dualMid e 1) * e.tau 1
    let l := (t - 1 / 2) * e.a
    let u1 := (e.tau 0 + e.tau 1) / Real.sqrt 2
    let u2 := (e.tau 0 - e.tau 1) / Real.sqrt 2
    (cubicFieldAt45 (toP c) Rc γt).1 * (toP e.tau).1 +
    (cubicFieldAt45 (toP c) Rc γt).2 * (toP e.tau).2 =
      traceNormal u1 u2 e.a h l := by
  intro γt h l u1 u2
  have ⟨hd0, hd1⟩ := vertex_sub_dualMid_decomp e hc_p hc_q
  have ⟨hqp0, hqp1⟩ := e_q_sub_p_coords e
  have hunit := e_tau_unit e
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hu_unit : u1 ^ 2 + u2 ^ 2 = 1 := by
    dsimp only [u1, u2]; field_simp [hpos.ne']; nlinarith [hsq, hunit]
  have hm0 : c 0 - e.pSite 0 = h * e.tau 0 + e.a * (-e.tau 1) / 2 := by
    rw [← hqp0, ← hd0]; linarith [dualMid_sub_pSite_coords e 0]
  have hm1 : c 1 - e.pSite 1 = h * e.tau 1 + e.a * e.tau 0 / 2 := by
    rw [← hqp1, ← hd1]; linarith [dualMid_sub_pSite_coords e 1]
  have hRc_sq : Rc ^ 2 = h ^ 2 + (e.a / 2) ^ 2 := by
    rw [← hRc, EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs]
    rw [hm0, hm1]
    linear_combination (h ^ 2 + (e.a / 2) ^ 2) * hunit
  have hα0 : (toP c).1 - γt.1 = h * e.tau 0 + l * e.tau 1 := by
    change c 0 - (e.pSite 0 + t * (e.qSite 0 - e.pSite 0)) = _
    rw [show c 0 - (e.pSite 0 + t * (e.qSite 0 - e.pSite 0)) =
        (c 0 - e.pSite 0) - t * (e.qSite 0 - e.pSite 0) by ring, hm0, hqp0]
    dsimp only [l]; ring
  have hβ0 : (toP c).2 - γt.2 = h * e.tau 1 - l * e.tau 0 := by
    change c 1 - (e.pSite 1 + t * (e.qSite 1 - e.pSite 1)) = _
    rw [show c 1 - (e.pSite 1 + t * (e.qSite 1 - e.pSite 1)) =
        (c 1 - e.pSite 1) - t * (e.qSite 1 - e.pSite 1) by ring, hm1, hqp1]
    dsimp only [l]; ring
  have hα : (rot45 (toP c)).1 - (rot45 γt).1 = h * u1 - l * u2 := by
    simp only [rot45, u1, u2]
    have : ((toP c).1 + (toP c).2) / Real.sqrt 2 - (γt.1 + γt.2) / Real.sqrt 2 =
        (((toP c).1 - γt.1) + ((toP c).2 - γt.2)) / Real.sqrt 2 := by ring
    rw [this, hα0, hβ0]; ring
  have hβ : (rot45 (toP c)).2 - (rot45 γt).2 = h * u2 + l * u1 := by
    simp only [rot45, u1, u2]
    have : ((toP c).1 - (toP c).2) / Real.sqrt 2 - (γt.1 - γt.2) / Real.sqrt 2 =
        (((toP c).1 - γt.1) - ((toP c).2 - γt.2)) / Real.sqrt 2 := by ring
    rw [this, hα0, hβ0]; ring
  have hE : energyAt (rot45 (toP c)) Rc (rot45 γt) = e.a ^ 2 / 8 - l ^ 2 / 2 := by
    rw [energyAt_rot45]
    unfold energyAt
    have h1 : γt.1 - (toP c).1 = -(h * e.tau 0 + l * e.tau 1) := by linarith
    have h2 : γt.2 - (toP c).2 = -(h * e.tau 1 - l * e.tau 0) := by linarith
    rw [hRc_sq, h1, h2]
    linear_combination -(h ^ 2 + l ^ 2) / 2 * hunit
  rw [cubicFieldAt45_dot_eq]
  have hru1 : (rot45 (toP e.tau)).1 = u1 := rfl
  have hru2 : (rot45 (toP e.tau)).2 = u2 := rfl
  unfold cubicFieldAt
  simp only [hru1, hru2]
  rw [hE, hα, hβ]
  exact traceNormal_alg u1 u2 h l e.a hu_unit

set_option maxHeartbeats 400000 in
/-- Edge-jump integral bound for the 45°-rotated cubic field `cubicFieldAt45`:
`|∫_0^1 (H45_{c_+} - H45_{c_-})(γ_e(t)) · τ_e dt| ≤ 6 * ℓ_e * θ_e`. -/
private theorem eq13_edge_jump_integral_le45 {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (e : VoronoiEdge (sites p)) :
    let γt : ℝ → ℝ × ℝ := fun t => toP e.pSite + t • (toP e.qSite - toP e.pSite)
    let Rc := nearestDist p hlf hcov
    |∫ t in (0 : ℝ)..1,
      (((cubicFieldAt45 (toP e.cPlus) (Rc e.cPlus) (γt t)).1 -
          (cubicFieldAt45 (toP e.cMinus) (Rc e.cMinus) (γt t)).1) * (toP e.tau).1 +
       ((cubicFieldAt45 (toP e.cPlus) (Rc e.cPlus) (γt t)).2 -
          (cubicFieldAt45 (toP e.cMinus) (Rc e.cMinus) (γt t)).2) * (toP e.tau).2)| ≤
      6 * e.ell * theta e := by
  intro γt Rc
  set hp := (e.cPlus 0 - dualMid e 0) * e.tau 0 + (e.cPlus 1 - dualMid e 1) * e.tau 1
  set hm := (e.cMinus 0 - dualMid e 0) * e.tau 0 + (e.cMinus 1 - dualMid e 1) * e.tau 1
  set u1 := (e.tau 0 + e.tau 1) / Real.sqrt 2
  set u2 := (e.tau 0 - e.tau 1) / Real.sqrt 2
  have hRc_p : dist e.cPlus e.pSite = Rc e.cPlus :=
    (nearestDist_eq_of_mem p hlf hcov ((mem_nearestSites p hlf hcov e.cPlus).mpr
      ⟨e.hpS, e.cPlus_mem_voronoiCell_p⟩)).symm
  have hRc_m : dist e.cMinus e.pSite = Rc e.cMinus :=
    (nearestDist_eq_of_mem p hlf hcov ((mem_nearestSites p hlf hcov e.cMinus).mpr
      ⟨e.hpS, e.cMinus_mem_voronoiCell_p⟩)).symm
  have hcongr : ∀ t : ℝ,
      (((cubicFieldAt45 (toP e.cPlus) (Rc e.cPlus) (γt t)).1 -
          (cubicFieldAt45 (toP e.cMinus) (Rc e.cMinus) (γt t)).1) * (toP e.tau).1 +
       ((cubicFieldAt45 (toP e.cPlus) (Rc e.cPlus) (γt t)).2 -
          (cubicFieldAt45 (toP e.cMinus) (Rc e.cMinus) (γt t)).2) * (toP e.tau).2) =
      J_e u1 u2 e.a hp hm ((t - 1 / 2) * e.a) := by
    intro t
    have h1 := cubicFieldAt45_dot_tau_eq_traceNormal e e.cPlus_mem_voronoiCell_p
      e.cPlus_mem_voronoiCell_q hRc_p t
    have h2 := cubicFieldAt45_dot_tau_eq_traceNormal e e.cMinus_mem_voronoiCell_p
      e.cMinus_mem_voronoiCell_q hRc_m t
    unfold J_e
    rw [sub_mul, sub_mul]
    linarith only [h1, h2]
  have hcov_int :
      ∫ t in (0 : ℝ)..1, J_e u1 u2 e.a hp hm ((t - 1 / 2) * e.a) =
      (e.a)⁻¹ * ∫ l in (-e.a / 2)..(e.a / 2), J_e u1 u2 e.a hp hm l := by
    have ha : e.a ≠ 0 := e.a_pos.ne'
    have heq_f : ∀ t : ℝ, (t - 1 / 2) * e.a = e.a * t + (-e.a / 2) := fun t => by ring
    simp_rw [heq_f]
    have hcomp := intervalIntegral.integral_comp_mul_add
      (f := fun l => J_e u1 u2 e.a hp hm l)
      (a := (0 : ℝ)) (b := (1 : ℝ)) (c := e.a) (d := -e.a / 2) ha
    rw [hcomp]
    have hlo : e.a * (0 : ℝ) + -e.a / 2 = -e.a / 2 := by ring
    have hhi : e.a * (1 : ℝ) + -e.a / 2 = e.a / 2 := by ring
    rw [hlo, hhi]
    simp [smul_eq_mul]
  rw [intervalIntegral.integral_congr (fun t _ => hcongr t), hcov_int, abs_mul,
    abs_of_pos (inv_pos.mpr e.a_pos)]
  have ha_le : e.a ≤ 2 := e.a_le_two p hcov rfl
  have hhp : |hp| ≤ 1 := dist_dualMid_le_one p hcov e e.cPlus_mem_voronoiCell_p e.cPlus_mem_voronoiCell_q
  have hhm : |hm| ≤ 1 := dist_dualMid_le_one p hcov e e.cMinus_mem_voronoiCell_p e.cMinus_mem_voronoiCell_q
  have h13 := eq13_integral_J_e_theta_bound (e_tau_unit e) e.tau_x_nonneg e.a_pos.le ha_le hhp hhm
  have hdiff : |hp - hm| = e.ell := by
    rw [hp_sub_hm_eq_ell e, abs_of_pos e.ell_pos]
  rw [hdiff] at h13
  calc (e.a)⁻¹ * |∫ l in (-e.a / 2)..(e.a / 2), J_e u1 u2 e.a hp hm l|
      ≤ (e.a)⁻¹ * (6 * e.a * e.ell * theta e) :=
        mul_le_mul_of_nonneg_left h13 (inv_nonneg.mpr e.a_pos.le)
    _ = 6 * e.ell * theta e := by field_simp [e.a_pos.ne']

/-- Pointwise bound on `J_e(l)` for `|hp|, |hm| ≤ 1`, `0 ≤ a ≤ 2`, `|l| ≤ a / 2`:
`|J_e(l)| ≤ 14 * |hp - hm|`. -/
private lemma abs_J_e_le {u1 u2 a hp hm l : ℝ}
    (hunit : u1 ^ 2 + u2 ^ 2 = 1) (ha_lo : 0 ≤ a) (ha_hi : a ≤ 2)
    (hhp : |hp| ≤ 1) (hhm : |hm| ≤ 1) (hl : |l| ≤ a / 2) :
    |J_e u1 u2 a hp hm l| ≤ 14 * |hp - hm| := by
  have hu1 : |u1| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg u2]) (by norm_num)
  have hu2 : |u2| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg u1]) (by norm_num)
  have hl1 : |l| ≤ 1 := by linarith
  have hdot_le : |cubicDot u1 u2 hp l - cubicDot u1 u2 hm l| ≤ 13 * |hp - hm| := by
    have hdiff : cubicDot u1 u2 hp l - cubicDot u1 u2 hm l =
        (hp - hm) * ((hp ^ 2 + hp * hm + hm ^ 2) * (2 * u1 ^ 2 * u2 ^ 2) +
          (hp + hm) * l * (u1 * u2 * (u1 ^ 2 - u2 ^ 2) * 3) +
          l ^ 2 * (u1 ^ 4 + u2 ^ 4 - 4 * u1 ^ 2 * u2 ^ 2)) := by
      unfold cubicDot; ring
    rw [hdiff, abs_mul]
    have h1 : |hp ^ 2 + hp * hm + hm ^ 2| ≤ 3 := by
      have hp' := abs_le.mp hhp; have hm' := abs_le.mp hhm
      rw [abs_le]; constructor <;> nlinarith
    have h2 : |2 * u1 ^ 2 * u2 ^ 2| ≤ 2 := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith [sq_nonneg u1, sq_nonneg u2]
    have h3 : |hp + hm| ≤ 2 := by
      have hp' := abs_le.mp hhp; have hm' := abs_le.mp hhm
      rw [abs_le]; constructor <;> linarith
    have h4 : |u1 * u2 * (u1 ^ 2 - u2 ^ 2) * 3| ≤ 3 := by
      have hu12 : |u1 * u2| ≤ 1 := by
        rw [abs_mul]; nlinarith [abs_nonneg u1, abs_nonneg u2]
      have hsqd : |u1 ^ 2 - u2 ^ 2| ≤ 1 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg u1, sq_nonneg u2]
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      nlinarith [abs_nonneg (u1 * u2), abs_nonneg (u1 ^ 2 - u2 ^ 2)]
    have h5 : |l ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg l)]; nlinarith [abs_le.mp hl1]
    have h6 : |u1 ^ 4 + u2 ^ 4 - 4 * u1 ^ 2 * u2 ^ 2| ≤ 1 := by
      rw [abs_le]
      have hsq1 : (u1 ^ 2 + u2 ^ 2) ^ 2 = 1 := by rw [hunit]; norm_num
      constructor <;> nlinarith [sq_nonneg (u1 ^ 2 - u2 ^ 2), sq_nonneg u1, sq_nonneg u2]
    have htri : |(hp ^ 2 + hp * hm + hm ^ 2) * (2 * u1 ^ 2 * u2 ^ 2) +
          (hp + hm) * l * (u1 * u2 * (u1 ^ 2 - u2 ^ 2) * 3) +
          l ^ 2 * (u1 ^ 4 + u2 ^ 4 - 4 * u1 ^ 2 * u2 ^ 2)| ≤ 13 := by
      calc _ ≤ |(hp ^ 2 + hp * hm + hm ^ 2) * (2 * u1 ^ 2 * u2 ^ 2) +
              (hp + hm) * l * (u1 * u2 * (u1 ^ 2 - u2 ^ 2) * 3)| +
              |l ^ 2 * (u1 ^ 4 + u2 ^ 4 - 4 * u1 ^ 2 * u2 ^ 2)| := abs_add_le _ _
        _ ≤ |(hp ^ 2 + hp * hm + hm ^ 2) * (2 * u1 ^ 2 * u2 ^ 2)| +
              |(hp + hm) * l * (u1 * u2 * (u1 ^ 2 - u2 ^ 2) * 3)| +
              |l ^ 2 * (u1 ^ 4 + u2 ^ 4 - 4 * u1 ^ 2 * u2 ^ 2)| := by
            linarith [abs_add_le ((hp ^ 2 + hp * hm + hm ^ 2) * (2 * u1 ^ 2 * u2 ^ 2))
              ((hp + hm) * l * (u1 * u2 * (u1 ^ 2 - u2 ^ 2) * 3))]
        _ = |hp ^ 2 + hp * hm + hm ^ 2| * |2 * u1 ^ 2 * u2 ^ 2| +
              |hp + hm| * |l| * |u1 * u2 * (u1 ^ 2 - u2 ^ 2) * 3| +
              |l ^ 2| * |u1 ^ 4 + u2 ^ 4 - 4 * u1 ^ 2 * u2 ^ 2| := by
            simp only [abs_mul]
        _ ≤ 3 * 2 + 2 * 1 * 3 + 1 * 1 := by
            have ha := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
            have hb := mul_le_mul (mul_le_mul h3 hl1 (abs_nonneg _) (by norm_num)) h4
              (abs_nonneg _) (by norm_num)
            have hc := mul_le_mul h5 h6 (abs_nonneg _) (by norm_num)
            linarith
        _ = 13 := by norm_num
    linarith [mul_le_mul_of_nonneg_left htri (abs_nonneg (hp - hm))]
  have hmain : J_e u1 u2 a hp hm l =
      (hp - hm) * (a ^ 2 / 8 - l ^ 2 / 2) - (cubicDot u1 u2 hp l - cubicDot u1 u2 hm l) := by
    unfold J_e traceNormal; ring
  have hE : |a ^ 2 / 8 - l ^ 2 / 2| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [abs_le.mp hl1]
  rw [hmain]
  calc |(hp - hm) * (a ^ 2 / 8 - l ^ 2 / 2) - (cubicDot u1 u2 hp l - cubicDot u1 u2 hm l)|
      ≤ |(hp - hm) * (a ^ 2 / 8 - l ^ 2 / 2)| + |cubicDot u1 u2 hp l - cubicDot u1 u2 hm l| :=
        abs_sub _ _
    _ = |hp - hm| * |a ^ 2 / 8 - l ^ 2 / 2| + |cubicDot u1 u2 hp l - cubicDot u1 u2 hm l| := by
        rw [abs_mul]
    _ ≤ |hp - hm| * 1 + 13 * |hp - hm| := by
        linarith [mul_le_mul_of_nonneg_left hE (abs_nonneg (hp - hm))]
    _ = 14 * |hp - hm| := by ring

/-! ## Section 2: 45°-Rotated Global Combined Divergence Identity -/

private noncomputable def deltaG (d : ℝ) (Rc : Plane → ℝ) (c : Plane) (z : ℝ × ℝ) : ℝ × ℝ :=
  let s := phi6_prod d z / 6
  (s * ((cubicFieldAt45 (toP c) (Rc c) z).1 - (cubicFieldAt (toP c) (Rc c) z).1),
   s * ((cubicFieldAt45 (toP c) (Rc c) z).2 - (cubicFieldAt (toP c) (Rc c) z).2))

private noncomputable def dDeltaH (c : ℝ × ℝ) (Rc : ℝ) (z : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (rot45CLM.comp ((dCubicFieldAt (rot45 c) Rc (rot45 z)).comp rot45CLM)) - dCubicFieldAt c Rc z

private noncomputable def dDeltaG (d : ℝ) (Rc : Plane → ℝ) (c : Plane) (z : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let s := phi6_prod d z / 6
  let ds : (ℝ × ℝ) →L[ℝ] ℝ :=
    (6 : ℝ)⁻¹ • lin2 (phi6_dx d (WithLp.toLp 2 ![z.1, z.2]))
      (phi6_dy d (WithLp.toLp 2 ![z.1, z.2]))
  let dh : ℝ × ℝ :=
    ((cubicFieldAt45 (toP c) (Rc c) z).1 - (cubicFieldAt (toP c) (Rc c) z).1,
     (cubicFieldAt45 (toP c) (Rc c) z).2 - (cubicFieldAt (toP c) (Rc c) z).2)
  let dH := dDeltaH (toP c) (Rc c) z
  ((dh.1 • ds) + s • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp dH)).prod
    ((dh.2 • ds) + s • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp dH))

private lemma hasFDerivAt_deltaG {d : ℝ} (hd : 100 < d) (Rc : Plane → ℝ) (c : Plane) (z : ℝ × ℝ) :
    HasFDerivAt (deltaG d Rc c) (dDeltaG d Rc c z) z := by
  have hs : HasFDerivAt (fun w => phi6_prod d w / 6)
      ((6 : ℝ)⁻¹ • lin2 (phi6_dx d (WithLp.toLp 2 ![z.1, z.2]))
        (phi6_dy d (WithLp.toLp 2 ![z.1, z.2]))) z := by
    have h := (hasFDerivAt_phi6_prod hd z).const_mul (6 : ℝ)⁻¹
    convert h using 1
    funext w; simp [div_eq_inv_mul]
  have hΔ : HasFDerivAt (fun w => (cubicFieldAt45 (toP c) (Rc c) w).1 - (cubicFieldAt (toP c) (Rc c) w).1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (dDeltaH (toP c) (Rc c) z)) z := by
    have h := (hasFDerivAt_cubicFieldAt45 (toP c) (Rc c) z).sub
      (hasFDerivAt_cubicFieldAt (toP c) (Rc c) z)
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp z h
  have hΔ2 : HasFDerivAt (fun w => (cubicFieldAt45 (toP c) (Rc c) w).2 - (cubicFieldAt (toP c) (Rc c) w).2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (dDeltaH (toP c) (Rc c) z)) z := by
    have h := (hasFDerivAt_cubicFieldAt45 (toP c) (Rc c) z).sub
      (hasFDerivAt_cubicFieldAt (toP c) (Rc c) z)
    exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp z h
  have h1 := hs.mul hΔ
  have h2 := hs.mul hΔ2
  convert h1.prodMk h2 using 1
  · funext w; rfl
  · apply ContinuousLinearMap.ext; intro v; ext <;> simp [dDeltaG, smul_eq_mul] <;> ring

private lemma divOf_dDeltaG (d : ℝ) (Rc : Plane → ℝ) (c : Plane) (z : ℝ × ℝ) :
    divOf (dDeltaG d Rc c) z =
      (((cubicFieldAt45 (toP c) (Rc c) z).1 - (cubicFieldAt (toP c) (Rc c) z).1) *
          phi6_dx d (WithLp.toLp 2 ![z.1, z.2]) +
       ((cubicFieldAt45 (toP c) (Rc c) z).2 - (cubicFieldAt (toP c) (Rc c) z).2) *
          phi6_dy d (WithLp.toLp 2 ![z.1, z.2])) / 6 := by
  have h0 : divOf (dDeltaH (toP c) (Rc c)) z = 0 :=
    div_cubicFieldAt45_sub_eq_zero (toP c) (Rc c) z
  unfold divOf at h0 ⊢
  simp only [dDeltaG, dDeltaH, lin2, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    add_apply, smul_apply, sub_apply, smul_eq_mul] at h0 ⊢
  linear_combination (phi6_prod d z / 6) * h0

private lemma continuous_cubicFieldAt (c0 : ℝ × ℝ) (Rc : ℝ) :
    Continuous (cubicFieldAt c0 Rc) := by
  have hE : Continuous (energyAt c0 Rc) := by unfold energyAt; fun_prop
  have h1 : Continuous (fun q : ℝ × ℝ => (cubicFieldAt c0 Rc q).1) := by
    change Continuous fun q => energyAt c0 Rc q * (c0.1 - q.1) - (c0.1 - q.1) * (c0.2 - q.2) ^ 2
    fun_prop
  have h2 : Continuous (fun q : ℝ × ℝ => (cubicFieldAt c0 Rc q).2) := by
    change Continuous fun q => energyAt c0 Rc q * (c0.2 - q.2) - (c0.2 - q.2) * (c0.1 - q.1) ^ 2
    fun_prop
  exact h1.prodMk h2

private lemma continuous_cubicFieldAt45 (c0 : ℝ × ℝ) (Rc : ℝ) :
    Continuous (cubicFieldAt45 c0 Rc) := by
  have hrot : Continuous rot45 := by unfold rot45; fun_prop
  exact hrot.comp ((continuous_cubicFieldAt (rot45 c0) Rc).comp hrot)

private lemma continuous_dDeltaG {d : ℝ} (hd : 100 < d) (Rc : Plane → ℝ) (c : Plane) :
    Continuous (dDeltaG d Rc c) := by
  have hφ : Continuous (phi6_prod d) :=
    Differentiable.continuous fun w => (hasFDerivAt_phi6_prod hd w).differentiableAt
  have ⟨hφx_p, hφy_p⟩ := continuous_phi6_grad hd
  have htoLp : Continuous (fun q : ℝ × ℝ => (WithLp.toLp 2 ![q.1, q.2] : Plane)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> fun_prop)
  have hφx : Continuous (fun q : ℝ × ℝ => phi6_dx d (WithLp.toLp 2 ![q.1, q.2])) := hφx_p.comp htoLp
  have hφy : Continuous (fun q : ℝ × ℝ => phi6_dy d (WithLp.toLp 2 ![q.1, q.2])) := hφy_p.comp htoLp
  have hlin : ∀ {f g : ℝ × ℝ → ℝ}, Continuous f → Continuous g →
      Continuous (fun q => lin2 (f q) (g q)) := fun hf hg => by
    unfold lin2; exact (hf.smul continuous_const).add (hg.smul continuous_const)
  have hprod : ∀ {f g : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ)},
      Continuous f → Continuous g → Continuous (fun q => (f q).prod (g q)) := fun hf hg =>
    (ContinuousLinearMap.prodL (𝕜 := ℝ) (S := ℝ) (E := ℝ × ℝ) (F := ℝ) (G := ℝ)).continuous.comp
      (hf.prodMk hg)
  have hdC : ∀ c0 : ℝ × ℝ, Continuous (fun q : ℝ × ℝ => dCubicFieldAt c0 (Rc c) q) := fun c0 => by
    unfold dCubicFieldAt
    exact hprod (hlin (by unfold energyAt; fun_prop) (by fun_prop))
      (hlin (by fun_prop) (by unfold energyAt; fun_prop))
  have hdH : Continuous (dDeltaH (toP c) (Rc c)) := by
    unfold dDeltaH
    have hcomp : Continuous (fun q : ℝ × ℝ =>
        rot45CLM.comp ((dCubicFieldAt (rot45 (toP c)) (Rc c) (rot45 q)).comp rot45CLM)) := by
      have h1 : Continuous (fun q : ℝ × ℝ => dCubicFieldAt (rot45 (toP c)) (Rc c) (rot45 q)) :=
        (hdC (rot45 (toP c))).comp (by unfold rot45; fun_prop)
      have h2 := (ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ)).flip rot45CLM |>.continuous.comp h1
      exact (ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) rot45CLM).continuous.comp h2
    exact hcomp.sub (hdC (toP c))
  have h45 := continuous_cubicFieldAt45 (toP c) (Rc c)
  have hc0 := continuous_cubicFieldAt (toP c) (Rc c)
  have hh1 : Continuous (fun q : ℝ × ℝ => (cubicFieldAt45 (toP c) (Rc c) q).1 - (cubicFieldAt (toP c) (Rc c) q).1) :=
    (continuous_fst.comp h45).sub (continuous_fst.comp hc0)
  have hh2 : Continuous (fun q : ℝ × ℝ => (cubicFieldAt45 (toP c) (Rc c) q).2 - (cubicFieldAt (toP c) (Rc c) q).2) :=
    (continuous_snd.comp h45).sub (continuous_snd.comp hc0)
  have hds : Continuous (fun q : ℝ × ℝ =>
      (6 : ℝ)⁻¹ • lin2 (phi6_dx d (WithLp.toLp 2 ![q.1, q.2])) (phi6_dy d (WithLp.toLp 2 ![q.1, q.2]))) :=
    (hlin hφx hφy).const_smul (6 : ℝ)⁻¹
  have hs : Continuous (fun q : ℝ × ℝ => phi6_prod d q / 6) := hφ.div_const 6
  have hf1 : Continuous (fun q : ℝ × ℝ => (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (dDeltaH (toP c) (Rc c) q)) :=
    (ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × ℝ) ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ)).continuous.comp hdH
  have hf2 : Continuous (fun q : ℝ × ℝ => (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (dDeltaH (toP c) (Rc c) q)) :=
    (ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × ℝ) ℝ (ContinuousLinearMap.snd ℝ ℝ ℝ)).continuous.comp hdH
  exact hprod ((hh1.smul hds).add (hs.smul hf1)) ((hh2.smul hds).add (hs.smul hf2))

private lemma dist_site_le_one_of_voronoi {ι : Type u} (p : ι → Plane)
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {c s : Plane} (h : c ∈ voronoiCell (sites p) s) : dist c s ≤ 1 := by
  obtain ⟨i, hi⟩ := hcov c
  have h1 : dist c s ≤ dist c (p i) := h (p i) ⟨i, rfl⟩
  have h2 : dist c (p i) ≤ 1 := by simpa [Metric.mem_closedBall] using hi
  exact h1.trans h2

/-- **45°-rotated Global Combined Divergence Identity** for `(T₆, divA₆, φ₆)`.
Replaces `cubicFieldAt` with `cubicFieldAt45` on both sides while preserving the exact same
identity, since `div(cubicFieldAt45 - cubicFieldAt) = 0` everywhere. -/
theorem real_global_combined_identity_12_20_6_rot45 {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {d : ℝ} (hd : 100 < d)
    (Rc : Plane → ℝ)
    (hRc : ∀ c : Plane, IsRealVertex p hlf hcov c →
      ∀ s ∈ nearestSites p hlf hcov c, dist c s = Rc c)
    (W : ℝ) (hW_pos : 0 < W) (hW : ∀ x : ℝ, w6 d x ≤ W) :
    let z₀ : Plane := WithLp.toLp 2 ![d / 2, 0]
    let R : ℝ := 2 * (d / 2 + 4 + W)
    let V := realVerticesInBall p hlf hcov z₀ (R + 1) (by dsimp only [R]; linarith)
    let E := edgesTouchingBall p hlf hcov z₀ (R + 2) (by dsimp only [R]; linarith)
    let γ : VoronoiEdge (sites p) → ℝ → ℝ × ℝ :=
      fun e t => toP e.pSite + t • (toP e.qSite - toP e.pSite)
    ∑ c ∈ V, ∫ z in realDualPolygon p hlf hcov c,
        ((T6_sym d (toP z)).trace + ((Rc c) ^ 2 - 1) / 3 * phi6_prod d (toP z) +
          ((cubicFieldAt45 (toP c) (Rc c) (toP z)).1 * phi6_dx d z +
           (cubicFieldAt45 (toP c) (Rc c) (toP z)).2 * phi6_dy d z) / 6) ∂volume =
      ∑ e ∈ E, e.a * ∫ t in (0 : ℝ)..1,
        (e.ell * (T6_sym d (γ e t)).quad (toP e.normal) -
          (phi6_prod d (γ e t) / 6) *
            (((cubicFieldAt45 (toP e.cPlus) (Rc e.cPlus) (γ e t)).1 -
                (cubicFieldAt45 (toP e.cMinus) (Rc e.cMinus) (γ e t)).1) * (toP e.tau).1 +
             ((cubicFieldAt45 (toP e.cPlus) (Rc e.cPlus) (γ e t)).2 -
                (cubicFieldAt45 (toP e.cMinus) (Rc e.cMinus) (γ e t)).2) * (toP e.tau).2)) := by
  intro z₀ R V E γ
  have hR : 0 ≤ R := by dsimp only [R]; linarith
  have hbase := real_global_combined_identity_12_20_6 p hlf hcov hd Rc hRc W hW_pos hW
  have hsupp : ∀ c : Plane, c ∉ Metric.closedBall z₀ (R + 1) →
      ∀ e : VoronoiEdge (sites p), (e.cMinus = c ∨ e.cPlus = c) →
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          deltaG d Rc c (γ e t) = 0 ∧
          deltaG d Rc e.cMinus (γ e t) = 0 ∧
          deltaG d Rc e.cPlus (γ e t) = 0 := by
    intro c hc_out e he_inc t ht
    have hzero_φ : phi6_prod d (γ e t) = 0 := by
      have hdist_c : R + 1 < dist c z₀ := lt_of_not_ge (by simpa [Metric.mem_closedBall] using hc_out)
      have hc_p_le : dist c e.pSite ≤ 1 := by
        rcases he_inc with rfl | rfl
        · exact dist_site_le_one_of_voronoi p hcov e.cMinus_mem_voronoiCell_p
        · exact dist_site_le_one_of_voronoi p hcov e.cPlus_mem_voronoiCell_p
      have hc_q_le : dist c e.qSite ≤ 1 := by
        rcases he_inc with rfl | rfl
        · exact dist_site_le_one_of_voronoi p hcov e.cMinus_mem_voronoiCell_q
        · exact dist_site_le_one_of_voronoi p hcov e.cPlus_mem_voronoiCell_q
      let z_pt : Plane := e.pSite + t • (e.qSite - e.pSite)
      have hdist_cz : dist c z_pt ≤ 1 := by
        have hmem : z_pt ∈ Metric.closedBall c 1 :=
          (convex_closedBall c 1).segment_subset
            (by simpa [Metric.mem_closedBall, dist_comm] using hc_p_le)
            (by simpa [Metric.mem_closedBall, dist_comm] using hc_q_le)
            ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, by ext i; simp [z_pt]; ring⟩
        simpa [Metric.mem_closedBall, dist_comm] using hmem
      have hz_gt : R < dist z_pt z₀ := by
        have htri := dist_triangle c z_pt z₀; linarith
      have hout : z_pt 0 < -3 ∨ d + 3 < z_pt 0 ∨ w6 d (z_pt 0) < |z_pt 1| := by
        by_contra h; push Not at h
        have hsq : dist z_pt z₀ ^ 2 = (z_pt 0 - d / 2) ^ 2 + (z_pt 1) ^ 2 := by
          rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
          simp [Real.dist_eq, z₀]
        have hx : |z_pt 0 - d / 2| ≤ d / 2 + 4 := by
          rw [abs_le]; constructor <;> linarith [h.1, h.2.1]
        have hy : |z_pt 1| ≤ W := h.2.2.trans (hW (z_pt 0))
        have hle : dist z_pt z₀ ≤ d / 2 + 4 + W := by
          have h1 : (z_pt 0 - d / 2) ^ 2 ≤ (d / 2 + 4) ^ 2 := by
            have := abs_le.mp hx; nlinarith
          have h2 : (z_pt 1) ^ 2 ≤ W ^ 2 := by
            have := abs_le.mp hy; nlinarith
          nlinarith [dist_nonneg (x := z_pt) (y := z₀), hW_pos]
        dsimp only [R] at hz_gt; linarith
      have hγ_eq : γ e t = toP z_pt := by
        simp only [γ, z_pt, toP_add, toP_sub, toP_smul]
      rw [hγ_eq]
      exact (fields6_zero_outside hd (toP z_pt) (by
        rcases hout with h1 | h2 | h3
        · exact Or.inl (Or.inl h1.le)
        · exact Or.inl (Or.inr h2.le)
        · exact Or.inr h3.le)).2.2
    refine ⟨?_, ?_, ?_⟩ <;> simp [deltaG, hzero_φ]
  have hdiff_id :
      ∑ c ∈ V, ∫ z in realDualPolygon p hlf hcov c, divOf (dDeltaG d Rc c) (toP z) ∂volume =
        ∑ e ∈ E, e.a * ∫ t in (0 : ℝ)..1,
          (-(phi6_prod d (γ e t) / 6) *
            (((cubicFieldAt45 (toP e.cPlus) (Rc e.cPlus) (γ e t)).1 -
                (cubicFieldAt (toP e.cPlus) (Rc e.cPlus) (γ e t)).1 -
                ((cubicFieldAt45 (toP e.cMinus) (Rc e.cMinus) (γ e t)).1 -
                 (cubicFieldAt (toP e.cMinus) (Rc e.cMinus) (γ e t)).1)) * (toP e.tau).1 +
             ((cubicFieldAt45 (toP e.cPlus) (Rc e.cPlus) (γ e t)).2 -
                (cubicFieldAt (toP e.cPlus) (Rc e.cPlus) (γ e t)).2 -
                ((cubicFieldAt45 (toP e.cMinus) (Rc e.cMinus) (γ e t)).2 -
                 (cubicFieldAt (toP e.cMinus) (Rc e.cMinus) (γ e t)).2)) * (toP e.tau).2)) := by
    have hcell : ∀ c ∈ V,
        ∫ z in realDualPolygon p hlf hcov c, divOf (dDeltaG d Rc c) (toP z) ∂volume =
          ∑ e ∈ incidentEdges p hlf hcov c,
            edgeFlux (deltaG d Rc c) (toP (outRight c e)) (toP (outLeft c e)) :=
      fun c hc => realDualPolygon_divergence_eq_boundary_flux p hlf hcov
        (realVerticesInBall_isRealVertex p hlf hcov (by linarith) hc)
        (deltaG d Rc c) (dDeltaG d Rc c)
        (fun w _ => hasFDerivAt_deltaG hd Rc c w)
        (continuous_dDeltaG hd Rc c).continuousOn
    rw [Finset.sum_congr rfl hcell, global_edge_flux_pairing p hlf hcov z₀ R hR (deltaG d Rc) hsupp]
    apply Finset.sum_congr rfl
    intro e _
    have ⟨hn0, hn1⟩ := e_q_sub_p_coords e
    have hcont_G : ∀ c : Plane, Continuous (deltaG d Rc c) :=
      fun c => Differentiable.continuous fun w => (hasFDerivAt_deltaG hd Rc c w).differentiableAt
    have hInt : ∀ c : Plane,
        IntervalIntegrable (fun t =>
          (deltaG d Rc c (γ e t)).1 * ((toP e.qSite).2 - (toP e.pSite).2) -
          (deltaG d Rc c (γ e t)).2 * ((toP e.qSite).1 - (toP e.pSite).1)) volume 0 1 := by
      intro c
      have hc_t : Continuous (fun t : ℝ => deltaG d Rc c (γ e t)) :=
        (hcont_G c).comp (by unfold γ; fun_prop)
      exact ((continuous_fst.comp hc_t).mul continuous_const |>.sub
        ((continuous_snd.comp hc_t).mul continuous_const)).intervalIntegrable 0 1
    have hrev : TriangleDivergence.edgeFlux (deltaG d Rc e.cPlus) (toP e.qSite) (toP e.pSite) =
        -TriangleDivergence.edgeFlux (deltaG d Rc e.cPlus) (toP e.pSite) (toP e.qSite) := by
      unfold TriangleDivergence.edgeFlux
      have h1 : ∀ t : ℝ, toP e.qSite + t • (toP e.pSite - toP e.qSite) = γ e (1 - t) := by
        intro t; ext <;> (simp only [γ, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul]; ring)
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun s => (deltaG d Rc e.cPlus (γ e s)).1 * ((toP e.qSite).2 - (toP e.pSite).2) -
          (deltaG d Rc e.cPlus (γ e s)).2 * ((toP e.qSite).1 - (toP e.pSite).1)) (1 : ℝ) (a := 0) (b := 1)
      have h2 : ∫ t in (0 : ℝ)..1,
            ((deltaG d Rc e.cPlus (γ e (1 - t))).1 * ((toP e.pSite).2 - (toP e.qSite).2) -
             (deltaG d Rc e.cPlus (γ e (1 - t))).2 * ((toP e.pSite).1 - (toP e.qSite).1)) =
          -(∫ t in (0 : ℝ)..1,
            ((deltaG d Rc e.cPlus (γ e (1 - t))).1 * ((toP e.qSite).2 - (toP e.pSite).2) -
             (deltaG d Rc e.cPlus (γ e (1 - t))).2 * ((toP e.qSite).1 - (toP e.pSite).1))) := by
        rw [← intervalIntegral.integral_neg]; congr 1; funext t; ring
      simp_rw [h1]; rw [h2]; simp only [sub_zero, sub_self] at hsub; rw [hsub]
    rw [hrev]; unfold TriangleDivergence.edgeFlux
    rw [← sub_eq_add_neg, ← intervalIntegral.integral_sub (hInt e.cMinus) (hInt e.cPlus),
      ← intervalIntegral.integral_const_mul]
    congr 1; funext t
    change (deltaG d Rc e.cMinus (γ e t)).1 * (e.qSite 1 - e.pSite 1) -
        (deltaG d Rc e.cMinus (γ e t)).2 * (e.qSite 0 - e.pSite 0) -
        ((deltaG d Rc e.cPlus (γ e t)).1 * (e.qSite 1 - e.pSite 1) -
         (deltaG d Rc e.cPlus (γ e t)).2 * (e.qSite 0 - e.pSite 0)) = _
    rw [hn0, hn1]
    have ht0 : (toP e.tau).1 = e.tau 0 := rfl
    have ht1 : (toP e.tau).2 = e.tau 1 := rfl
    rw [ht0, ht1]; dsimp only [deltaG]; ring
  have hLHS :
      (∑ c ∈ V, ∫ z in realDualPolygon p hlf hcov c,
        ((T6_sym d (toP z)).trace + ((Rc c) ^ 2 - 1) / 3 * phi6_prod d (toP z) +
          ((cubicFieldAt (toP c) (Rc c) (toP z)).1 * phi6_dx d z +
           (cubicFieldAt (toP c) (Rc c) (toP z)).2 * phi6_dy d z) / 6) ∂volume) +
      (∑ c ∈ V, ∫ z in realDualPolygon p hlf hcov c, divOf (dDeltaG d Rc c) (toP z) ∂volume) =
      ∑ c ∈ V, ∫ z in realDualPolygon p hlf hcov c,
        ((T6_sym d (toP z)).trace + ((Rc c) ^ 2 - 1) / 3 * phi6_prod d (toP z) +
          ((cubicFieldAt45 (toP c) (Rc c) (toP z)).1 * phi6_dx d z +
           (cubicFieldAt45 (toP c) (Rc c) (toP z)).2 * phi6_dy d z) / 6) ∂volume := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro c _
    have hcomp : IsCompact (realDualPolygon p hlf hcov c) :=
      (nearestSites p hlf hcov c).finite_toSet.isCompact_convexHull ℝ
    have htoP_cont : Continuous (toP : Plane → ℝ × ℝ) :=
      (continuous_apply 0 |>.comp (PiLp.continuous_ofLp 2 _)).prodMk
        (continuous_apply 1 |>.comp (PiLp.continuous_ofLp 2 _))
    have ⟨hφx_c, hφy_c⟩ := continuous_phi6_grad hd
    have hInt1 : IntegrableOn (fun z =>
        (T6_sym d (toP z)).trace + ((Rc c) ^ 2 - 1) / 3 * phi6_prod d (toP z) +
          ((cubicFieldAt (toP c) (Rc c) (toP z)).1 * phi6_dx d z +
           (cubicFieldAt (toP c) (Rc c) (toP z)).2 * phi6_dy d z) / 6)
        (realDualPolygon p hlf hcov c) volume := by
      have htr : Continuous (fun z => (T6_sym d (toP z)).trace) :=
        (continuous_trace_T6_sym hd).comp htoP_cont
      have hφ : Continuous (fun z => phi6_prod d (toP z)) :=
        (Differentiable.continuous fun w => (hasFDerivAt_phi6_prod hd w).differentiableAt).comp htoP_cont
      have hHc := (continuous_cubicFieldAt (toP c) (Rc c)).comp htoP_cont
      exact (((htr.add (hφ.const_mul _)).add
        ((((continuous_fst.comp hHc).mul hφx_c).add
          ((continuous_snd.comp hHc).mul hφy_c)).div_const 6)).continuousOn).integrableOn_compact hcomp
    have hInt2 : IntegrableOn (fun z => divOf (dDeltaG d Rc c) (toP z))
        (realDualPolygon p hlf hcov c) volume := by
      have hd_c := (continuous_dDeltaG hd Rc c).comp htoP_cont
      have h1 := continuous_fst.comp
        ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) (1, 0)).continuous.comp hd_c)
      have h2 := continuous_snd.comp
        ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) (0, 1)).continuous.comp hd_c)
      exact (h1.add h2).continuousOn.integrableOn_compact hcomp
    rw [← integral_add hInt1 hInt2]
    congr 1; funext z
    rw [divOf_dDeltaG]
    have hzp : (WithLp.toLp 2 ![(toP z).1, (toP z).2] : Plane) = z := by
      ext i; fin_cases i <;> rfl
    rw [hzp]; ring
  have hRHS :
      (∑ e ∈ E, e.a * ∫ t in (0 : ℝ)..1,
        (e.ell * (T6_sym d (γ e t)).quad (toP e.normal) -
          (phi6_prod d (γ e t) / 6) *
            (((cubicFieldAt (toP e.cPlus) (Rc e.cPlus) (γ e t)).1 -
                (cubicFieldAt (toP e.cMinus) (Rc e.cMinus) (γ e t)).1) * (toP e.tau).1 +
             ((cubicFieldAt (toP e.cPlus) (Rc e.cPlus) (γ e t)).2 -
                (cubicFieldAt (toP e.cMinus) (Rc e.cMinus) (γ e t)).2) * (toP e.tau).2))) +
      (∑ e ∈ E, e.a * ∫ t in (0 : ℝ)..1,
        (-(phi6_prod d (γ e t) / 6) *
          (((cubicFieldAt45 (toP e.cPlus) (Rc e.cPlus) (γ e t)).1 -
              (cubicFieldAt (toP e.cPlus) (Rc e.cPlus) (γ e t)).1 -
              ((cubicFieldAt45 (toP e.cMinus) (Rc e.cMinus) (γ e t)).1 -
               (cubicFieldAt (toP e.cMinus) (Rc e.cMinus) (γ e t)).1)) * (toP e.tau).1 +
           ((cubicFieldAt45 (toP e.cPlus) (Rc e.cPlus) (γ e t)).2 -
              (cubicFieldAt (toP e.cPlus) (Rc e.cPlus) (γ e t)).2 -
              ((cubicFieldAt45 (toP e.cMinus) (Rc e.cMinus) (γ e t)).2 -
               (cubicFieldAt (toP e.cMinus) (Rc e.cMinus) (γ e t)).2)) * (toP e.tau).2))) =
      ∑ e ∈ E, e.a * ∫ t in (0 : ℝ)..1,
        (e.ell * (T6_sym d (γ e t)).quad (toP e.normal) -
          (phi6_prod d (γ e t) / 6) *
            (((cubicFieldAt45 (toP e.cPlus) (Rc e.cPlus) (γ e t)).1 -
                (cubicFieldAt45 (toP e.cMinus) (Rc e.cMinus) (γ e t)).1) * (toP e.tau).1 +
             ((cubicFieldAt45 (toP e.cPlus) (Rc e.cPlus) (γ e t)).2 -
                (cubicFieldAt45 (toP e.cMinus) (Rc e.cMinus) (γ e t)).2) * (toP e.tau).2)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro e _
    rw [← mul_add]; congr 1
    have hγ_c : Continuous (γ e) := by unfold γ; fun_prop
    have hφ_c : Continuous (phi6_prod d) :=
      Differentiable.continuous fun w => (hasFDerivAt_phi6_prod hd w).differentiableAt
    have hφt := hφ_c.comp hγ_c
    have hHp := (continuous_cubicFieldAt (toP e.cPlus) (Rc e.cPlus)).comp hγ_c
    have hHm := (continuous_cubicFieldAt (toP e.cMinus) (Rc e.cMinus)).comp hγ_c
    have hHp45 := (continuous_cubicFieldAt45 (toP e.cPlus) (Rc e.cPlus)).comp hγ_c
    have hHm45 := (continuous_cubicFieldAt45 (toP e.cMinus) (Rc e.cMinus)).comp hγ_c
    have hI1 : IntervalIntegrable (fun t =>
        e.ell * (T6_sym d (γ e t)).quad (toP e.normal) -
          (phi6_prod d (γ e t) / 6) *
            (((cubicFieldAt (toP e.cPlus) (Rc e.cPlus) (γ e t)).1 -
                (cubicFieldAt (toP e.cMinus) (Rc e.cMinus) (γ e t)).1) * (toP e.tau).1 +
             ((cubicFieldAt (toP e.cPlus) (Rc e.cPlus) (γ e t)).2 -
                (cubicFieldAt (toP e.cMinus) (Rc e.cMinus) (γ e t)).2) * (toP e.tau).2)) volume 0 1 := by
      have ⟨hg, hg', hg'', _, hχ, _, _, _, hw, hw', _, _⟩ := continuous_profile6_parts hd
      have hw_ne : ∀ q : ℝ × ℝ, w6 d q.1 ≠ 0 := fun _ => (w6_pos (by linarith : 0 < d)).ne'
      have hTxx : Continuous (fun t => (T6_sym d (γ e t)).xx) :=
        (by unfold T6_sym T6_xx; fun_prop (disch := intro q; exact hw_ne q) : Continuous fun q => (T6_sym d q).xx).comp hγ_c
      have hTxy : Continuous (fun t => (T6_sym d (γ e t)).xy) :=
        (by unfold T6_sym T6_xy; fun_prop (disch := intro q; exact hw_ne q) : Continuous fun q => (T6_sym d q).xy).comp hγ_c
      have hTyy : Continuous (fun t => (T6_sym d (γ e t)).yy) :=
        (by unfold T6_sym T6_yy; fun_prop (disch := intro q; exact hw_ne q) : Continuous fun q => (T6_sym d q).yy).comp hγ_c
      have hq : Continuous (fun t => (T6_sym d (γ e t)).quad (toP e.normal)) := by
        change Continuous fun t =>
          (T6_sym d (γ e t)).xx * (toP e.normal).1 ^ 2 +
            2 * (T6_sym d (γ e t)).xy * (toP e.normal).1 * (toP e.normal).2 +
            (T6_sym d (γ e t)).yy * (toP e.normal).2 ^ 2
        exact ((hTxx.mul continuous_const).add ((hTxy.const_mul 2).mul continuous_const |>.mul continuous_const)).add
          (hTyy.mul continuous_const)
      exact ((hq.const_mul e.ell).sub ((hφt.div_const 6).mul
        ((((continuous_fst.comp hHp).sub (continuous_fst.comp hHm)).mul continuous_const).add
         (((continuous_snd.comp hHp).sub (continuous_snd.comp hHm)).mul continuous_const)))).intervalIntegrable 0 1
    have hI2 : IntervalIntegrable (fun t =>
        -(phi6_prod d (γ e t) / 6) *
          (((cubicFieldAt45 (toP e.cPlus) (Rc e.cPlus) (γ e t)).1 -
              (cubicFieldAt (toP e.cPlus) (Rc e.cPlus) (γ e t)).1 -
              ((cubicFieldAt45 (toP e.cMinus) (Rc e.cMinus) (γ e t)).1 -
               (cubicFieldAt (toP e.cMinus) (Rc e.cMinus) (γ e t)).1)) * (toP e.tau).1 +
           ((cubicFieldAt45 (toP e.cPlus) (Rc e.cPlus) (γ e t)).2 -
              (cubicFieldAt (toP e.cPlus) (Rc e.cPlus) (γ e t)).2 -
              ((cubicFieldAt45 (toP e.cMinus) (Rc e.cMinus) (γ e t)).2 -
               (cubicFieldAt (toP e.cMinus) (Rc e.cMinus) (γ e t)).2)) * (toP e.tau).2)) volume 0 1 := by
      exact ((hφt.div_const 6).neg.mul
        (((((continuous_fst.comp hHp45).sub (continuous_fst.comp hHp)).sub
           ((continuous_fst.comp hHm45).sub (continuous_fst.comp hHm))).mul continuous_const).add
         ((((continuous_snd.comp hHp45).sub (continuous_snd.comp hHp)).sub
           ((continuous_snd.comp hHm45).sub (continuous_snd.comp hHm))).mul continuous_const))).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_add hI1 hI2]
    congr 1; funext t; ring
  rw [← hLHS, hbase, hdiff_id, hRHS]

/-! ## Section 3: 45°-Rotated `H45_c · ∇φ₆` Error Bound -/

/-- **Global `H45_c · ∇φ₆` error bound over any finite set of real vertices**:
`|∑ c ∈ V, ∫_{P_c} (H45_c · ∇φ₆) / 6| ≤ 81760000000`. -/
theorem abs_sum_cubicField45_grad_phi6_le {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {d : ℝ} (hd : 100 < d)
    (V : Finset Plane) (hV : ∀ c ∈ V, IsRealVertex p hlf hcov c) :
    |∑ c ∈ V, ∫ z in realDualPolygon p hlf hcov c,
        ((cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).1 * phi6_dx d z +
         (cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).2 * phi6_dy d z) / 6 ∂volume| ≤
      81760000000 := by
  have hd_pos : 0 < d := by linarith
  let C_g : ℝ := 5110000000 / 2
  have hpoint : ∀ c ∈ V, ∀ z ∈ realDualPolygon p hlf hcov c,
      |((cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).1 * phi6_dx d z +
        (cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).2 * phi6_dy d z) / 6| ≤
        C_g * (rx d (z 0)) ^ (-(8 : ℝ) / 5) := by
    intro c _ z hz
    have hdz : dist z c ≤ 1 := by
      simpa [Metric.mem_closedBall] using realDualPolygon_subset_closedBall p hlf hcov c hz
    have hsq : ((toP c).1 - (toP z).1) ^ 2 + ((toP c).2 - (toP z).2) ^ 2 ≤ 1 := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two] at hdz
      have h0 : ((toP c).1 - (toP z).1) ^ 2 + ((toP c).2 - (toP z).2) ^ 2 =
          (dist (z 0) (c 0)) ^ 2 + (dist (z 1) (c 1)) ^ 2 := by
        simp only [Real.dist_eq, toP, TriangleDivergence.planeEquivProd]
        change (c 0 - z 0) ^ 2 + (c 1 - z 1) ^ 2 = (|z 0 - c 0|) ^ 2 + (|z 1 - c 1|) ^ 2
        rw [sq_abs, sq_abs]; ring
      rw [h0]
      have hsr := Real.sq_sqrt (add_nonneg (sq_nonneg (dist (z 0) (c 0)))
        (sq_nonneg (dist (z 1) (c 1))))
      nlinarith [Real.sqrt_nonneg (dist (z 0) (c 0) ^ 2 + dist (z 1) (c 1) ^ 2)]
    have hH := norm_cubicFieldAt45_le_three (toP c) (nearestDist p hlf hcov c) (toP z)
      (nearestDist_nonneg p hlf hcov c) (nearestDist_le_one p hlf hcov c) hsq
    have hgrad := norm_grad_phi6_le hd z
    have hcs :
        |(cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).1 * phi6_dx d z +
         (cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).2 * phi6_dy d z| ≤
          Real.sqrt ((cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).1 ^ 2 +
            (cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).2 ^ 2) *
          Real.sqrt ((phi6_dx d z) ^ 2 + (phi6_dy d z) ^ 2) := by
      set a1 := (cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).1
      set a2 := (cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).2
      set b1 := phi6_dx d z
      set b2 := phi6_dy d z
      have hsq_cs : (a1 * b1 + a2 * b2) ^ 2 ≤ (a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2) := by
        nlinarith [sq_nonneg (a1 * b2 - a2 * b1)]
      calc |a1 * b1 + a2 * b2|
          = Real.sqrt ((a1 * b1 + a2 * b2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt ((a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2)) := Real.sqrt_le_sqrt hsq_cs
        _ = Real.sqrt (a1 ^ 2 + a2 ^ 2) * Real.sqrt (b1 ^ 2 + b2 ^ 2) :=
            Real.sqrt_mul (by positivity) _
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have := mul_le_mul hH hgrad (Real.sqrt_nonneg _) (by norm_num)
    dsimp only [C_g]; linarith
  have hrx_pos : ∀ x : ℝ, 0 < rx d x := fun x => by
    unfold rx; linarith [le_min (le_max_right x 0) (le_max_right (d - x) 0)]
  have hcont_rx : Continuous (rx d) := by unfold rx; fun_prop
  have hcont_dom : Continuous (fun q : ℝ × ℝ =>
      C_g * (rx d q.1) ^ (-(8 : ℝ) / 5)) :=
    ((hcont_rx.comp continuous_fst).rpow_const (fun q => Or.inl (hrx_pos q.1).ne')).const_mul C_g
  have ⟨W, _, hW⟩ := exists_w6_upper_bound hd
  let S_box : Set (ℝ × ℝ) := Set.Icc (-3) (d + 3) ×ˢ Set.Icc (-W) W
  let K_strip : Set (ℝ × ℝ) := {q | q.1 ∈ Set.Icc (-3) (d + 3) ∧ |q.2| ≤ w6 d q.1}
  have hK_closed : IsClosed K_strip := by
    have hw_cont : Continuous (w6 d) :=
      Differentiable.continuous fun x => (hasDerivAt_w6 hd_pos x).differentiableAt
    exact (isClosed_Icc.preimage continuous_fst).inter
      (isClosed_le (continuous_abs.comp continuous_snd) (hw_cont.comp continuous_fst))
  have hK_sub : K_strip ⊆ S_box := fun q hq =>
    ⟨hq.1, abs_le.mp (hq.2.trans (hW q.1))⟩
  have hK_compact : IsCompact K_strip :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hK_closed hK_sub
  let g_strip : ℝ × ℝ → ℝ := K_strip.indicator fun q => C_g * (rx d q.1) ^ (-(8 : ℝ) / 5)
  have hg_int_prod : MeasureTheory.Integrable g_strip volume :=
    (hcont_dom.continuousOn.integrableOn_compact hK_compact)
      |>.integrable_indicator hK_closed.measurableSet
  have hg_int : MeasureTheory.Integrable (fun z : Plane => g_strip (toP z)) volume :=
    integrable_comp_toP hg_int_prod
  have hpoint_K : ∀ c ∈ V, ∀ z ∈ realDualPolygon p hlf hcov c,
      |((cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).1 * phi6_dx d z +
        (cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).2 * phi6_dy d z) / 6| ≤
        g_strip (toP z) := by
    intro c hc z hz
    by_cases hmem : toP z ∈ K_strip
    · simp only [g_strip, Set.indicator_of_mem hmem]; exact hpoint c hc z hz
    · simp only [g_strip, Set.indicator_of_notMem hmem]
      have hout : (z 0 ≤ -3 ∨ d + 3 ≤ z 0) ∨ w6 d (z 0) ≤ |z 1| := by
        by_contra h; push Not at h
        exact hmem ⟨⟨le_of_lt h.1.1, le_of_lt h.1.2⟩, le_of_lt h.2⟩
      have ⟨hφx, hφy⟩ := phi6_grad_zero_outside hd z hout
      simp [hφx, hφy]
  have ⟨hcont_φx, hcont_φy⟩ := continuous_phi6_grad hd
  have htoP_cont : Continuous (toP : Plane → ℝ × ℝ) :=
    (continuous_apply 0 |>.comp (PiLp.continuous_ofLp 2 _)).prodMk
      (continuous_apply 1 |>.comp (PiLp.continuous_ofLp 2 _))
  have hsum_le : |∑ c ∈ V, ∫ z in realDualPolygon p hlf hcov c,
        ((cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).1 * phi6_dx d z +
         (cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).2 * phi6_dy d z) / 6 ∂volume| ≤
      ∫ q : ℝ × ℝ, g_strip q ∂volume := by
    calc _ ≤ ∑ c ∈ V, |∫ z in realDualPolygon p hlf hcov c,
            ((cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).1 * phi6_dx d z +
             (cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).2 * phi6_dy d z) / 6 ∂volume| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c ∈ V, ∫ z in realDualPolygon p hlf hcov c,
            |((cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).1 * phi6_dx d z +
              (cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).2 * phi6_dy d z) / 6| ∂volume :=
          Finset.sum_le_sum fun c _ => MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∑ c ∈ V, ∫ z in realDualPolygon p hlf hcov c, g_strip (toP z) ∂volume := by
          refine Finset.sum_le_sum fun c hc => ?_
          have hcl : IsClosed (realDualPolygon p hlf hcov c) :=
            ((nearestSites p hlf hcov c).finite_toSet.isCompact_convexHull ℝ).isClosed
          have hHc := (continuous_cubicFieldAt45 (toP c) (nearestDist p hlf hcov c)).comp htoP_cont
          have hcont_f : Continuous (fun z : Plane =>
              |((cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).1 * phi6_dx d z +
                (cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).2 * phi6_dy d z) / 6|) :=
            ((((continuous_fst.comp hHc).mul hcont_φx).add
              ((continuous_snd.comp hHc).mul hcont_φy)).div_const 6).abs
          exact MeasureTheory.setIntegral_mono_on
            (hcont_f.continuousOn.integrableOn_compact
              ((nearestSites p hlf hcov c).finite_toSet.isCompact_convexHull ℝ))
            hg_int.integrableOn hcl.measurableSet (hpoint_K c hc)
      _ ≤ ∫ z : Plane, g_strip (toP z) ∂volume :=
          sum_setIntegral_realDualPolygon_le p hlf hcov V hV
            (fun z => Set.indicator_nonneg (fun q _ => mul_nonneg (by dsimp [C_g]; positivity)
              (Real.rpow_nonneg (hrx_pos q.1).le _)) _) hg_int
      _ = ∫ q : ℝ × ℝ, g_strip q ∂volume := by
          have := measurePreserving_toP.integral_comp toPEquiv.measurableEmbedding g_strip
          simpa [toPEquiv_apply] using this
  have hfub : ∫ q : ℝ × ℝ, g_strip q ∂volume ≤
      2 * C_g * ∫ x in (-3 : ℝ)..(d + 3), (rx d x) ^ (-(6 : ℝ) / 5) := by
    have hg_int_prod' : MeasureTheory.Integrable g_strip (volume.prod volume) := hg_int_prod
    rw [show (volume : MeasureTheory.Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      MeasureTheory.integral_prod g_strip hg_int_prod']
    have houter : ∫ x : ℝ, (∫ y : ℝ, g_strip (x, y)) =
        ∫ x in Set.Icc (-3) (d + 3), (∫ y : ℝ, g_strip (x, y)) := by
      rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx
      have : ∀ y : ℝ, g_strip (x, y) = 0 := fun y =>
        Set.indicator_of_notMem (fun (h : (x, y) ∈ K_strip) => hx h.1) _
      simp [this]
    rw [houter, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : (-3 : ℝ) ≤ d + 3)]
    have hinner : ∀ x ∈ Set.Icc (-3 : ℝ) (d + 3),
        ∫ y : ℝ, g_strip (x, y) = 2 * w6 d x * (C_g * (rx d x) ^ (-(8 : ℝ) / 5)) := by
      intro x hx
      have heq_fn : (fun y : ℝ => g_strip (x, y)) =
          (Set.Icc (-w6 d x) (w6 d x)).indicator (fun _ => C_g * (rx d x) ^ (-(8 : ℝ) / 5)) := by
        funext y
        simp only [g_strip, Set.indicator, K_strip, Set.mem_ofPred_eq, Set.mem_Icc, abs_le,
          hx.1, hx.2, and_self, true_and]
      rw [heq_fn, MeasureTheory.integral_indicator isClosed_Icc.measurableSet,
        MeasureTheory.setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (by linarith [w6_pos hd_pos (x := x)])]
      ring
    have hmono : ∀ x ∈ Set.Icc (-3 : ℝ) (d + 3),
        ∫ y : ℝ, g_strip (x, y) ≤ 2 * C_g * (rx d x) ^ (-(6 : ℝ) / 5) := by
      intro x hx
      rw [hinner x hx]
      have hrx_p : 0 < rx d x := hrx_pos x
      have hw_le := (w6_equiv_rx hd (x := x)).2
      have hmul_eq : (rx d x) ^ ((2 : ℝ) / 5) * (rx d x) ^ (-(8 : ℝ) / 5) =
          (rx d x) ^ (-(6 : ℝ) / 5) := by
        rw [← Real.rpow_add hrx_p]; norm_num
      have hnn : 0 ≤ C_g * (rx d x) ^ (-(8 : ℝ) / 5) :=
        mul_nonneg (by dsimp [C_g]; positivity) (Real.rpow_nonneg hrx_p.le _)
      calc 2 * w6 d x * (C_g * (rx d x) ^ (-(8 : ℝ) / 5))
          ≤ 2 * (rx d x) ^ ((2 : ℝ) / 5) * (C_g * (rx d x) ^ (-(8 : ℝ) / 5)) := by nlinarith
        _ = 2 * C_g * ((rx d x) ^ ((2 : ℝ) / 5) * (rx d x) ^ (-(8 : ℝ) / 5)) := by ring
        _ = 2 * C_g * (rx d x) ^ (-(6 : ℝ) / 5) := by rw [hmul_eq]
    have hcont_rxp : Continuous (fun x => (rx d x) ^ (-(6 : ℝ) / 5)) :=
      hcont_rx.rpow_const fun x => Or.inl (hrx_pos x).ne'
    have hint_lhs : IntervalIntegrable (fun x => ∫ y : ℝ, g_strip (x, y)) volume (-3) (d + 3) := by
      have hw_cont : Continuous (w6 d) :=
        Differentiable.continuous fun x => (hasDerivAt_w6 hd_pos x).differentiableAt
      have hcr : Continuous (fun x => 2 * w6 d x * (C_g * (rx d x) ^ (-(8 : ℝ) / 5))) :=
        (hw_cont.const_mul 2).mul
          ((hcont_rx.rpow_const fun x => Or.inl (hrx_pos x).ne').const_mul C_g)
      exact (hcr.intervalIntegrable _ _).congr fun x hx => by
        rw [Set.uIoc_of_le (by linarith : (-3 : ℝ) ≤ d + 3)] at hx
        exact (hinner x ⟨le_of_lt hx.1, hx.2⟩).symm
    calc ∫ x in (-3 : ℝ)..(d + 3), ∫ y : ℝ, g_strip (x, y)
        ≤ ∫ x in (-3 : ℝ)..(d + 3), 2 * C_g * (rx d x) ^ (-(6 : ℝ) / 5) :=
          intervalIntegral.integral_mono_on (by linarith) hint_lhs
            ((hcont_rxp.const_mul (2 * C_g)).intervalIntegrable _ _) hmono
      _ = 2 * C_g * ∫ x in (-3 : ℝ)..(d + 3), (rx d x) ^ (-(6 : ℝ) / 5) :=
          intervalIntegral.integral_const_mul _ _
  calc |∑ c ∈ V, ∫ z in realDualPolygon p hlf hcov c,
          ((cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).1 * phi6_dx d z +
           (cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).2 * phi6_dy d z) / 6 ∂volume|
      ≤ 2 * C_g * ∫ x in (-3 : ℝ)..(d + 3), (rx d x) ^ (-(6 : ℝ) / 5) := hsum_le.trans hfub
    _ ≤ 2 * C_g * 16 := by
        have := integral_rx_m65_le_16 hd
        dsimp only [C_g]; linarith
    _ = 81760000000 := by dsimp only [C_g]; norm_num

/-! ## Section 4: Edge Cubic Jump Bound `I_jump` -/

private lemma e_a_le_two {ι : Type u} (p : ι → Plane)
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (e : VoronoiEdge (sites p)) : e.a ≤ 2 := by
  have hp := dist_site_le_one_of_voronoi p hcov e.cMinus_mem_voronoiCell_p
  have hq := dist_site_le_one_of_voronoi p hcov e.cMinus_mem_voronoiCell_q
  calc e.a = dist e.pSite e.qSite := rfl
    _ ≤ dist e.pSite e.cMinus + dist e.cMinus e.qSite := dist_triangle _ _ _
    _ = dist e.cMinus e.pSite + dist e.cMinus e.qSite := by rw [dist_comm]
    _ ≤ 1 + 1 := add_le_add hp hq
    _ = 2 := by norm_num

private lemma e_ell_le_two {ι : Type u} (p : ι → Plane)
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (e : VoronoiEdge (sites p)) : e.ell ≤ 2 := by
  have hm := dist_site_le_one_of_voronoi p hcov e.cMinus_mem_voronoiCell_p
  have hp := dist_site_le_one_of_voronoi p hcov e.cPlus_mem_voronoiCell_p
  calc e.ell = dist e.cMinus e.cPlus := rfl
    _ ≤ dist e.cMinus e.pSite + dist e.pSite e.cPlus := dist_triangle _ _ _
    _ = dist e.cMinus e.pSite + dist e.cPlus e.pSite := by rw [dist_comm e.pSite e.cPlus]
    _ ≤ 1 + 1 := add_le_add hm hp
    _ = 2 := by norm_num

private lemma a_ell_theta_sq_le_segS_u {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (u : Plane → ℝ) (hu_edge : EdgeLip1 p u) (e : VoronoiEdge (sites p)) :
    e.a * e.ell * theta e ^ 2 ≤ segS (u) e 0 e.ell := by
  rw [segS_eq_mul _ e e.ell_pos.le]
  have hdu := (abs_le.mp (hu_edge e le_rfl e.ell_pos.le le_rfl)).2
  have hinner : e.ell * theta e ^ 2 ≤ (1 + theta e ^ 2) * (e.ell - 0) - deltaU (u) e 0 e.ell := by
    linarith
  calc e.a * e.ell * theta e ^ 2 = e.a * (e.ell * theta e ^ 2) := by ring
    _ ≤ e.a * ((1 + theta e ^ 2) * (e.ell - 0) - deltaU (u) e 0 e.ell) :=
        mul_le_mul_of_nonneg_left hinner e.a_pos.le

private lemma sum_a_ell_theta_le_macroD'_u {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (u : Plane → ℝ) (hu_edge : EdgeLip1 p u) (z : Plane) :
    ∑ e ∈ ballEdges p hlf hcov z 30 (by norm_num), e.a * e.ell * theta e ≤
      Real.sqrt 8448 * (25344 : ℝ) ^ ((1 : ℝ) / 4) *
        (macroD' p hlf hcov (u) z) ^ ((1 : ℝ) / 4) := by
  set E30 := ballEdges p hlf hcov z 30 (by norm_num)
  set D := macroD' p hlf hcov (u) z
  have hD_nn : 0 ≤ D := macroD'_nonneg_u p hlf hcov u hu_edge z
  have hD_le : D ≤ 25344 := macroD'_le_const_u p hlf hcov u hu_edge z
  have hcs :
      (∑ e ∈ E30, e.a * e.ell * theta e) ^ 2 ≤
        (∑ e ∈ E30, e.a * e.ell) * (∑ e ∈ E30, e.a * e.ell * theta e ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq E30
      (fun e => Real.sqrt (e.a * e.ell))
      (fun e => Real.sqrt (e.a * e.ell) * theta e)
    have hL : ∀ e ∈ E30, Real.sqrt (e.a * e.ell) * (Real.sqrt (e.a * e.ell) * theta e) =
        e.a * e.ell * theta e := fun e _ => by
      have hae : 0 ≤ e.a * e.ell := mul_nonneg e.a_pos.le e.ell_pos.le
      calc Real.sqrt (e.a * e.ell) * (Real.sqrt (e.a * e.ell) * theta e)
          = (Real.sqrt (e.a * e.ell) * Real.sqrt (e.a * e.ell)) * theta e := by ring
        _ = e.a * e.ell * theta e := by rw [Real.mul_self_sqrt hae]
    have hR1 : ∀ e ∈ E30, (Real.sqrt (e.a * e.ell)) ^ 2 = e.a * e.ell := fun e _ =>
      Real.sq_sqrt (mul_nonneg e.a_pos.le e.ell_pos.le)
    have hR2 : ∀ e ∈ E30, (Real.sqrt (e.a * e.ell) * theta e) ^ 2 = e.a * e.ell * theta e ^ 2 :=
      fun e _ => by rw [mul_pow, Real.sq_sqrt (mul_nonneg e.a_pos.le e.ell_pos.le)]
    simpa only [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR1, Finset.sum_congr rfl hR2] using h
  have hM : ∑ e ∈ E30, e.a * e.ell ≤ 8448 := ballEdges30_mass_le p hlf hcov z
  have hS : ∑ e ∈ E30, e.a * e.ell * theta e ^ 2 ≤ D :=
    Finset.sum_le_sum fun e _ => a_ell_theta_sq_le_segS_u p hlf hcov u hu_edge e
  have hsq : (∑ e ∈ E30, e.a * e.ell * theta e) ^ 2 ≤ 8448 * D :=
    hcs.trans (mul_le_mul hM hS
      (Finset.sum_nonneg fun e _ => mul_nonneg (mul_nonneg e.a_pos.le e.ell_pos.le) (sq_nonneg _))
      (by norm_num))
  have hsum_nn : 0 ≤ ∑ e ∈ E30, e.a * e.ell * theta e :=
    Finset.sum_nonneg fun e _ => mul_nonneg (mul_nonneg e.a_pos.le e.ell_pos.le) (theta_nonneg e)
  have hsqrt : ∑ e ∈ E30, e.a * e.ell * theta e ≤ Real.sqrt 8448 * Real.sqrt D := by
    calc ∑ e ∈ E30, e.a * e.ell * theta e
        = Real.sqrt ((∑ e ∈ E30, e.a * e.ell * theta e) ^ 2) := (Real.sqrt_sq hsum_nn).symm
      _ ≤ Real.sqrt (8448 * D) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt 8448 * Real.sqrt D := Real.sqrt_mul (by norm_num) D
  have hD_pow : Real.sqrt D ≤ (25344 : ℝ) ^ ((1 : ℝ) / 4) * D ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow]
    have hsplit : D ^ ((1 : ℝ) / 2) = D ^ ((1 : ℝ) / 4) * D ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add' hD_nn (by norm_num)]; norm_num
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hD_nn hD_le (by norm_num)) (Real.rpow_nonneg hD_nn _)
  calc ∑ e ∈ E30, e.a * e.ell * theta e
      ≤ Real.sqrt 8448 * Real.sqrt D := hsqrt
    _ ≤ Real.sqrt 8448 * ((25344 : ℝ) ^ ((1 : ℝ) / 4) * D ^ ((1 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left hD_pow (Real.sqrt_nonneg _)
    _ = Real.sqrt 8448 * (25344 : ℝ) ^ ((1 : ℝ) / 4) * D ^ ((1 : ℝ) / 4) := by ring

/-- Pointwise Lipschitz bound on `phi6_prod` along a dual segment `γ e`:
if `|γ e s 0 - k| ≤ 3` for all `s ∈ [0, 1]`, then
`|phi6_prod d (γ e t) - phi6_prod d (γ e (1/2))| ≤ 5110000000 * 4^(8/5) * (rx d k)^(-8/5) * e.a`. -/
private lemma abs_phi6_sub_mid_le {d : ℝ} (hd : 100 < d) {S : Set Plane} (e : VoronoiEdge S)
    {k : ℝ} (hdist_x : ∀ s ∈ Set.Icc (0 : ℝ) 1, |(e.pSite + s • (e.qSite - e.pSite)) 0 - k| ≤ 3)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |phi6_prod d (toP e.pSite + t • (toP e.qSite - toP e.pSite)) -
     phi6_prod d (toP e.pSite + (1 / 2 : ℝ) • (toP e.qSite - toP e.pSite))| ≤
      5110000000 * (4 : ℝ) ^ ((8 : ℝ) / 5) * (rx d k) ^ (-(8 : ℝ) / 5) * e.a := by
  let f : ℝ → ℝ := fun s => phi6_prod d (toP e.pSite + s • (toP e.qSite - toP e.pSite))
  let f' : ℝ → ℝ := fun s =>
    let z := e.pSite + s • (e.qSite - e.pSite)
    phi6_dx d z * (e.qSite 0 - e.pSite 0) + phi6_dy d z * (e.qSite 1 - e.pSite 1)
  have hf_deriv : ∀ s : ℝ, HasDerivAt f (f' s) s := by
    intro s
    let γs : ℝ × ℝ := toP e.pSite + s • (toP e.qSite - toP e.pSite)
    have hγ : HasDerivAt (fun u : ℝ => toP e.pSite + u • (toP e.qSite - toP e.pSite))
        (toP e.qSite - toP e.pSite) s := by
      simpa using (hasDerivAt_id s |>.smul_const (toP e.qSite - toP e.pSite)).const_add (toP e.pSite)
    have hφ := (hasFDerivAt_phi6_prod hd γs).comp_hasDerivAt s hγ
    have hzp : (WithLp.toLp 2 ![γs.1, γs.2] : Plane) = e.pSite + s • (e.qSite - e.pSite) := by
      ext i; fin_cases i <;> simp [γs, toP, TriangleDivergence.planeEquivProd]
    change HasDerivAt (phi6_prod d ∘ fun u : ℝ => toP e.pSite + u • (toP e.qSite - toP e.pSite))
      (phi6_dx d (e.pSite + s • (e.qSite - e.pSite)) * (e.qSite 0 - e.pSite 0) +
       phi6_dy d (e.pSite + s • (e.qSite - e.pSite)) * (e.qSite 1 - e.pSite 1)) s
    rw [← hzp]
    exact by simpa [lin2, toP, TriangleDivergence.planeEquivProd] using hφ
  have hf'_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖f' s‖ ≤ 5110000000 * (4 : ℝ) ^ ((8 : ℝ) / 5) * (rx d k) ^ (-(8 : ℝ) / 5) * e.a := by
    intro s hs
    rw [Real.norm_eq_abs]
    let z := e.pSite + s • (e.qSite - e.pSite)
    have hgrad := norm_grad_phi6_le hd z
    have hsq_qp : (e.qSite 0 - e.pSite 0) ^ 2 + (e.qSite 1 - e.pSite 1) ^ 2 = e.a ^ 2 := by
      have ⟨hn0, hn1⟩ := e_q_sub_p_coords e
      rw [hn0, hn1]
      have hu := e_tau_unit e
      nlinarith
    have hcs : |f' s| ≤ Real.sqrt (phi6_dx d z ^ 2 + phi6_dy d z ^ 2) * e.a := by
      have hsq_cs : (f' s) ^ 2 ≤ (phi6_dx d z ^ 2 + phi6_dy d z ^ 2) * e.a ^ 2 := by
        rw [← hsq_qp]; dsimp only [f']
        nlinarith [sq_nonneg (phi6_dx d z * (e.qSite 1 - e.pSite 1) -
          phi6_dy d z * (e.qSite 0 - e.pSite 0))]
      calc |f' s| = Real.sqrt ((f' s) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt ((phi6_dx d z ^ 2 + phi6_dy d z ^ 2) * e.a ^ 2) := Real.sqrt_le_sqrt hsq_cs
        _ = Real.sqrt (phi6_dx d z ^ 2 + phi6_dy d z ^ 2) * Real.sqrt (e.a ^ 2) :=
            Real.sqrt_mul (by positivity) _
        _ = Real.sqrt (phi6_dx d z ^ 2 + phi6_dy d z ^ 2) * e.a := by rw [Real.sqrt_sq e.a_pos.le]
    have hrx_ge1 : 1 ≤ rx d (z 0) := by
      unfold rx; linarith [le_min (le_max_right (z 0) 0) (le_max_right (d - z 0) 0)]
    have hrx_k_pos : 0 < rx d k := by
      unfold rx; linarith [le_min (le_max_right k 0) (le_max_right (d - k) 0)]
    have hrx_cmp : rx d k ≤ 4 * rx d (z 0) := by
      have hx := abs_le.mp (hdist_x s hs)
      have hdiff : rx d k ≤ rx d (z 0) + 3 := by
        unfold rx
        have h1 : min (max k 0) (max (d - k) 0) ≤ min (max (z 0) 0) (max (d - z 0) 0) + 3 := by
          rw [min_add]
          apply le_min
          · exact le_trans (min_le_left _ _) (max_le
              (by linarith [le_max_left (z 0) 0, hx.2])
              (by linarith [le_max_right (z 0) 0]))
          · exact le_trans (min_le_right _ _) (max_le
              (by linarith [le_max_left (d - z 0) 0, hx.1])
              (by linarith [le_max_right (d - z 0) 0]))
        linarith
      linarith
    have hrpow : (rx d (z 0)) ^ (-(8 : ℝ) / 5) ≤
        (4 : ℝ) ^ ((8 : ℝ) / 5) * (rx d k) ^ (-(8 : ℝ) / 5) := by
      have h1 : rx d k / 4 ≤ rx d (z 0) := by linarith
      have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num : -(8 : ℝ) / 5 ≤ 0)
      calc (rx d (z 0)) ^ (-(8 : ℝ) / 5)
          ≤ (rx d k / 4) ^ (-(8 : ℝ) / 5) := h2
        _ = (rx d k) ^ (-(8 : ℝ) / 5) / (4 : ℝ) ^ (-(8 : ℝ) / 5) :=
            Real.div_rpow hrx_k_pos.le (by norm_num) _
        _ = (4 : ℝ) ^ ((8 : ℝ) / 5) * (rx d k) ^ (-(8 : ℝ) / 5) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]; norm_num; ring
    have hgrad' : Real.sqrt (phi6_dx d z ^ 2 + phi6_dy d z ^ 2) ≤
        5110000000 * (4 : ℝ) ^ ((8 : ℝ) / 5) * (rx d k) ^ (-(8 : ℝ) / 5) := by
      calc _ ≤ 5110000000 * (rx d (z 0)) ^ (-(8 : ℝ) / 5) := hgrad
        _ ≤ 5110000000 * ((4 : ℝ) ^ ((8 : ℝ) / 5) * (rx d k) ^ (-(8 : ℝ) / 5)) :=
            mul_le_mul_of_nonneg_left hrpow (by norm_num)
        _ = _ := by ring
    exact hcs.trans (mul_le_mul_of_nonneg_right hgrad' e.a_pos.le)
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hf_deriv s).hasDerivWithinAt) hf'_bound
    (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by norm_num) ht
  have hdist_t : ‖t - (1 / 2 : ℝ)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [ht.1, ht.2]
  have hrx_k_pos : 0 < rx d k := by
    unfold rx; linarith [le_min (le_max_right k 0) (le_max_right (d - k) 0)]
  calc |f t - f (1 / 2)| = ‖f t - f (1 / 2)‖ := (Real.norm_eq_abs _).symm
    _ ≤ (5110000000 * (4 : ℝ) ^ ((8 : ℝ) / 5) * (rx d k) ^ (-(8 : ℝ) / 5) * e.a) * ‖t - 1 / 2‖ := hmvt
    _ ≤ (5110000000 * (4 : ℝ) ^ ((8 : ℝ) / 5) * (rx d k) ^ (-(8 : ℝ) / 5) * e.a) * 1 :=
        mul_le_mul_of_nonneg_left hdist_t (by positivity [e.a_pos])
    _ = _ := by ring

private lemma sq_dist_dualMid_le_one {ι : Type u} (p : ι → Plane)
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (e : VoronoiEdge (sites p)) {c : Plane}
    (hcp : c ∈ voronoiCell (sites p) e.pSite)
    (hcq : c ∈ voronoiCell (sites p) e.qSite) :
    (c 0 - dualMid e 0) ^ 2 + (c 1 - dualMid e 1) ^ 2 ≤ 1 := by
  have h1 := dist_site_le_one_of_voronoi p hcov hcp
  have h2 : dist c e.pSite = dist c e.qSite := by
    have ha := hcp e.qSite e.hqS
    have hb := hcq e.pSite e.hpS
    linarith
  have h1_sq : (c 0 - e.pSite 0) ^ 2 + (c 1 - e.pSite 1) ^ 2 ≤ 1 := by
    have hsq : dist c e.pSite ^ 2 ≤ 1 := by nlinarith [dist_nonneg (x := c) (y := e.pSite)]
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)] at hsq
    simpa [Real.dist_eq, sq_abs] using hsq
  have h2_sq : (c 0 - e.qSite 0) ^ 2 + (c 1 - e.qSite 1) ^ 2 =
      (c 0 - e.pSite 0) ^ 2 + (c 1 - e.pSite 1) ^ 2 := by
    have hsq : dist c e.qSite ^ 2 = dist c e.pSite ^ 2 := by rw [h2]
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two, Fin.sum_univ_two,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
    simpa [Real.dist_eq, sq_abs] using hsq
  have h0 : dualMid e 0 = (e.pSite 0 + e.qSite 0) / 2 := by simp [dualMid]; ring
  have h1' : dualMid e 1 = (e.pSite 1 + e.qSite 1) / 2 := by simp [dualMid]; ring
  rw [h0, h1']
  nlinarith [sq_nonneg ((e.qSite 0 - e.pSite 0) / 2), sq_nonneg ((e.qSite 1 - e.pSite 1) / 2)]

private lemma abs_dot_unit_le_one {a b u v : ℝ} (hab : a ^ 2 + b ^ 2 ≤ 1)
    (huv : u ^ 2 + v ^ 2 = 1) : |a * u + b * v| ≤ 1 := by
  have hcs : (a * u + b * v) ^ 2 ≤ (a ^ 2 + b ^ 2) * (u ^ 2 + v ^ 2) := by
    nlinarith [sq_nonneg (a * v - b * u)]
  rw [huv, mul_one] at hcs
  rw [abs_le]
  constructor <;> nlinarith

set_option maxHeartbeats 800000 in
/-- **Global edge cubic jump bound `I_jump`** over `E`:
absorbs the constant edge-jump contribution into `(1 / 128) * surplus` (using
`sum_cell_absorption_grid_le` with `c₁ := 1 / (4356 * 64)`) and bounds the variation part
by an explicit absolute constant via `abs_phi6_sub_mid_le` + `sum_rx_neg_rpow_le_const`. -/
theorem sum_edge_cubic_jump45_le_u {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {d : ℝ} (hd : 100 < d) (u : Plane → ℝ) (hu_edge : EdgeLip1 p u)
    (W : ℝ) (hW_pos : 0 < W) (hW : ∀ x : ℝ, w6 d x ≤ W) :
    let z₀ : Plane := WithLp.toLp 2 ![d / 2, 0]
    let R : ℝ := 2 * (d / 2 + 4 + W)
    let E := edgesTouchingBall p hlf hcov z₀ (R + 2) (by dsimp only [R]; linarith)
    let γ : VoronoiEdge (sites p) → ℝ → ℝ × ℝ :=
      fun e t => toP e.pSite + t • (toP e.qSite - toP e.pSite)
    let γP : VoronoiEdge (sites p) → ℝ → Plane :=
      fun e t => e.pSite + t • (e.qSite - e.pSite)
    let C_w : ℝ := 5000000 * (10000 : ℝ) ^ 3
    let C_A : ℝ := C_w * (Real.sqrt 8448 * (25344 : ℝ) ^ ((1 : ℝ) / 4))
    let c₁ : ℝ := 1 / (4356 * 64)
    let c₂ : ℝ := c6 / (2 * (4 : ℝ) ^ 6)
    let S16 : ℝ := ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(16 : ℝ) / 15))
    let S14 : ℝ := ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(14 : ℝ) / 5))
    let S65 : ℝ := ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(6 : ℝ) / 5))
    let C_B : ℝ := (3 / 4) * (C_A ^ ((4 : ℝ) / 3) / (2 * c₁ * c₂) ^ ((1 : ℝ) / 3))
    let C_A_tot : ℝ := C_A * (25344 : ℝ) ^ ((1 : ℝ) / 4) * ((12 * 10 ^ 10 + 18) * 20134)
    let C_B_tot : ℝ := 5 * C_B * (6 : ℝ) ^ ((16 : ℝ) / 15) * (2 * (S16 + 9))
    let C_C_tot : ℝ := C_A * (25344 : ℝ) ^ ((1 : ℝ) / 4) * (1563 : ℝ) ^ 4 * 3140 *
      (6 : ℝ) ^ ((14 : ℝ) / 5) * (2 * (S14 + 9))
    let C_var : ℝ :=
      (14 / 6 : ℝ) * (5110000000 * (4 : ℝ) ^ ((8 : ℝ) / 5)) * 16896 * 137 * (2 * (S65 + 9))
    ∑ e ∈ E, e.a * |∫ t in (0 : ℝ)..1,
        (phi6_prod d (γ e t) / 6) *
          (((cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus) (γ e t)).1 -
              (cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus) (γ e t)).1) * (toP e.tau).1 +
           ((cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus) (γ e t)).2 -
              (cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus) (γ e t)).2) * (toP e.tau).2)| ≤
      (1 / 128) * (∑ e ∈ E, segS (u) e 0 e.ell *
        ∫ t in (0 : ℝ)..1, chi6 d (γP e t 0) * rho6 d (γP e t)) +
      (C_A_tot + C_B_tot + C_C_tot + C_var) := by
  classical
  intro z₀ R E γ γP C_w C_A c₁ c₂ S16 S14 S65 C_B C_A_tot C_B_tot C_C_tot C_var
  have hd_pos : 0 < d := by linarith
  have hCw_pos : 0 < C_w := by dsimp [C_w]; positivity
  have hCA_pos : 0 < C_A := by dsimp [C_A]; positivity
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  let mkG : ℤ × ℤ → Plane := fun g => WithLp.toLp 2 ![(g.1 : ℝ), (g.2 : ℝ)]
  let gridOf : VoronoiEdge (sites p) → ℤ × ℤ := fun e => (⌊dualMid e 0⌋, ⌊dualMid e 1⌋)
  -- Active edges: those where phi6_prod doesn't vanish everywhere on γ e [0,1]
  let E_act := E.filter fun e => ∃ t ∈ Set.Icc (0 : ℝ) 1, phi6_prod d (γ e t) ≠ 0
  let G : Finset (ℤ × ℤ) := E_act.image gridOf
  -- Every g ∈ G satisfies the strip bounds of sum_cell_absorption_grid_le
  have hdist_mid_g : ∀ e : VoronoiEdge (sites p), dist (dualMid e) (mkG (gridOf e)) ≤ 2 := by
    intro e
    have h0 : |dualMid e 0 - (⌊dualMid e 0⌋ : ℝ)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [Int.floor_le (dualMid e 0), Int.lt_floor_add_one (dualMid e 0)]
    have h1 : |dualMid e 1 - (⌊dualMid e 1⌋ : ℝ)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [Int.floor_le (dualMid e 1), Int.lt_floor_add_one (dualMid e 1)]
    have hsq : dist (dualMid e) (mkG (gridOf e)) ^ 2 =
        (dualMid e 0 - (⌊dualMid e 0⌋ : ℝ)) ^ 2 + (dualMid e 1 - (⌊dualMid e 1⌋ : ℝ)) ^ 2 := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
      simp [Real.dist_eq, mkG, gridOf]
    nlinarith [dist_nonneg (x := dualMid e) (y := mkG (gridOf e)), abs_le.mp h0, abs_le.mp h1]
  have hdist_γ_mid : ∀ e : VoronoiEdge (sites p), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist (γP e t) (dualMid e) ≤ 1 := by
    intro e t ht
    have hsq_qp : (e.qSite 0 - e.pSite 0) ^ 2 + (e.qSite 1 - e.pSite 1) ^ 2 = e.a ^ 2 := by
      have ⟨hn0, hn1⟩ := e_q_sub_p_coords e
      rw [hn0, hn1]; nlinarith [e_tau_unit e]
    have hsq : dist (γP e t) (dualMid e) ^ 2 = (t - 1 / 2) ^ 2 * e.a ^ 2 := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
      simp only [Real.dist_eq, γP, dualMid]
      have hd0 : (e.pSite + t • (e.qSite - e.pSite)) 0 - ((1 / 2 : ℝ) • (e.pSite + e.qSite)) 0 =
          (t - 1 / 2) * (e.qSite 0 - e.pSite 0) := by simp; ring
      have hd1 : (e.pSite + t • (e.qSite - e.pSite)) 1 - ((1 / 2 : ℝ) • (e.pSite + e.qSite)) 1 =
          (t - 1 / 2) * (e.qSite 1 - e.pSite 1) := by simp; ring
      rw [sq_abs, sq_abs, hd0, hd1]; nlinarith [hsq_qp]
    have ht12 : |t - 1 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have ha2 : e.a ≤ 2 := e_a_le_two p hcov e
    have hta : (t - 1 / 2) ^ 2 * e.a ^ 2 ≤ 1 := by
      have ht_sq : (t - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp ht12]
      have ha_sq : e.a ^ 2 ≤ 4 := by nlinarith [e.a_pos]
      nlinarith [sq_nonneg (t - 1 / 2), sq_nonneg e.a]
    nlinarith [dist_nonneg (x := γP e t) (y := dualMid e)]
  have hdist_γ_g : ∀ e : VoronoiEdge (sites p), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist (γP e t) (mkG (gridOf e)) ≤ 3 := fun e t ht => by
    calc dist (γP e t) (mkG (gridOf e))
        ≤ dist (γP e t) (dualMid e) + dist (dualMid e) (mkG (gridOf e)) := dist_triangle _ _ _
      _ ≤ 1 + 2 := add_le_add (hdist_γ_mid e t ht) (hdist_mid_g e)
      _ = 3 := by norm_num
  have hG : ∀ g ∈ G, (-6 ≤ g.1 ∧ (g.1 : ℝ) ≤ d + 6) ∧ |(g.2 : ℝ)| ≤ w6 d (g.1 : ℝ) + 66 := by
    intro g hg
    obtain ⟨e, he_act, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨_, t, ht, hne⟩ := Finset.mem_filter.mp he_act
    have hγ_eq : γ e t = toP (γP e t) := by simp only [γ, γP, toP_add, toP_sub, toP_smul]
    have hin : -3 ≤ γP e t 0 ∧ γP e t 0 ≤ d + 3 ∧ |γP e t 1| ≤ w6 d (γP e t 0) := by
      by_contra h
      apply hne; rw [hγ_eq]
      exact (fields6_zero_outside hd (toP (γP e t)) (by
        by_cases h1 : γP e t 0 ≤ -3; · exact Or.inl (Or.inl h1)
        by_cases h2 : d + 3 ≤ γP e t 0; · exact Or.inl (Or.inr h2)
        exact Or.inr (le_of_not_gt fun hlt => h ⟨by linarith, by linarith, le_of_lt hlt⟩))).2.2
    have hdg := hdist_γ_g e t ht
    have hmk0 : mkG (gridOf e) 0 = ((gridOf e).1 : ℝ) := by simp [mkG]
    have hmk1 : mkG (gridOf e) 1 = ((gridOf e).2 : ℝ) := by simp [mkG]
    have hdx : |γP e t 0 - ((gridOf e).1 : ℝ)| ≤ 3 := by
      have hsq : (γP e t 0 - ((gridOf e).1 : ℝ)) ^ 2 ≤ dist (γP e t) (mkG (gridOf e)) ^ 2 := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
        simp only [Real.dist_eq, hmk0, hmk1, sq_abs]; nlinarith [sq_nonneg (γP e t 1 - ((gridOf e).2 : ℝ))]
      rw [abs_le]; constructor <;> nlinarith [dist_nonneg (x := γP e t) (y := mkG (gridOf e))]
    have hdy : |γP e t 1 - ((gridOf e).2 : ℝ)| ≤ 3 := by
      have hsq : (γP e t 1 - ((gridOf e).2 : ℝ)) ^ 2 ≤ dist (γP e t) (mkG (gridOf e)) ^ 2 := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
        simp only [Real.dist_eq, hmk0, hmk1, sq_abs]; nlinarith [sq_nonneg (γP e t 0 - ((gridOf e).1 : ℝ))]
      rw [abs_le]; constructor <;> nlinarith [dist_nonneg (x := γP e t) (y := mkG (gridOf e))]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have : (-6 : ℝ) ≤ ((gridOf e).1 : ℝ) := by linarith [(abs_le.mp hdx).1, (abs_le.mp hdx).2, hin.1]
      exact_mod_cast this
    · linarith [(abs_le.mp hdx).1, (abs_le.mp hdx).2, hin.2.1]
    · have hw_diff : |w6 d (γP e t 0) - w6 d ((gridOf e).1 : ℝ)| ≤ 3 * 20 := by
        have := abs_w6_sub_le hd (γP e t 0) ((gridOf e).1 : ℝ)
        calc |w6 d (γP e t 0) - w6 d ((gridOf e).1 : ℝ)|
            ≤ 20 * |γP e t 0 - ((gridOf e).1 : ℝ)| := this
          _ ≤ 20 * 3 := by linarith
          _ = 3 * 20 := by norm_num
      have hsub_y : |((gridOf e).2 : ℝ)| - |γP e t 1| ≤ 3 := by
        calc |((gridOf e).2 : ℝ)| - |γP e t 1|
            ≤ |((gridOf e).2 : ℝ) - γP e t 1| := abs_sub_abs_le_abs_sub _ _
          _ = |γP e t 1 - ((gridOf e).2 : ℝ)| := abs_sub_comm _ _
          _ ≤ 3 := hdy
      have hwd := abs_le.mp hw_diff
      linarith [hin.2.2, hsub_y, hwd.2]
  -- Drop inactive edges where phi6_prod vanishes identically on γ e [0,1]
  have hdrop :
      ∑ e ∈ E, e.a * |∫ t in (0 : ℝ)..1,
        (phi6_prod d (γ e t) / 6) *
          (((cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus) (γ e t)).1 -
              (cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus) (γ e t)).1) * (toP e.tau).1 +
           ((cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus) (γ e t)).2 -
              (cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus) (γ e t)).2) * (toP e.tau).2)| =
      ∑ e ∈ E_act, e.a * |∫ t in (0 : ℝ)..1,
        (phi6_prod d (γ e t) / 6) *
          (((cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus) (γ e t)).1 -
              (cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus) (γ e t)).1) * (toP e.tau).1 +
           ((cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus) (γ e t)).2 -
              (cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus) (γ e t)).2) * (toP e.tau).2)| := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ E)
    intro e he hnot
    have hzero : ∀ t ∈ Set.Icc (0 : ℝ) 1, phi6_prod d (γ e t) = 0 := by
      intro t ht; by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨he, t, ht, hne⟩)
    have hcongr : ∫ t in (0 : ℝ)..1,
        (phi6_prod d (γ e t) / 6) *
          (((cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus) (γ e t)).1 -
              (cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus) (γ e t)).1) * (toP e.tau).1 +
           ((cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus) (γ e t)).2 -
              (cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus) (γ e t)).2) * (toP e.tau).2) =
        ∫ t in (0 : ℝ)..1, (0 : ℝ) := by
      apply intervalIntegral.integral_congr; intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      simp [hzero t ht]
    rw [hcongr]; simp
  rw [hdrop]
  -- Split each active edge into constant part (at t = 1/2) + variation part
  have hsplit_edge : ∀ e ∈ E_act,
      e.a * |∫ t in (0 : ℝ)..1,
        (phi6_prod d (γ e t) / 6) *
          (((cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus) (γ e t)).1 -
              (cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus) (γ e t)).1) * (toP e.tau).1 +
           ((cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus) (γ e t)).2 -
              (cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus) (γ e t)).2) * (toP e.tau).2)| ≤
      (C_w * (w6 d ((gridOf e).1 : ℝ)) ^ (-3 : ℝ) * hCell d (gridOf e) ^ 4) * (e.a * e.ell * theta e) +
      ((14 / 6 : ℝ) * (5110000000 * (4 : ℝ) ^ ((8 : ℝ) / 5)) *
        (rx d ((gridOf e).1 : ℝ)) ^ (-(8 : ℝ) / 5)) * (e.a * e.a * e.ell) := by
    intro e he_act
    have he := (Finset.mem_filter.mp he_act).1
    have ⟨hm_real, hp_real⟩ := edgesTouchingBall_vertices_real p hlf hcov z₀ (R + 2) (by dsimp [R]; linarith) he
    have hm_p := nearestDist_eq_of_mem p hlf hcov
      ((mem_nearestSites p hlf hcov e.cMinus).mpr ⟨e.hpS, e.cMinus_mem_voronoiCell_p⟩)
    have hp_p := nearestDist_eq_of_mem p hlf hcov
      ((mem_nearestSites p hlf hcov e.cPlus).mpr ⟨e.hpS, e.cPlus_mem_voronoiCell_p⟩)
    let dotFn : ℝ → ℝ := fun t =>
      ((cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus) (γ e t)).1 -
         (cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus) (γ e t)).1) * (toP e.tau).1 +
      ((cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus) (γ e t)).2 -
         (cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus) (γ e t)).2) * (toP e.tau).2
    have hdot_cont : Continuous dotFn := by
      have hγ_c : Continuous (γ e) := by unfold γ; fun_prop
      have hHp := (continuous_cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus)).comp hγ_c
      have hHm := (continuous_cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus)).comp hγ_c
      exact (((continuous_fst.comp hHp).sub (continuous_fst.comp hHm)).mul continuous_const).add
        (((continuous_snd.comp hHp).sub (continuous_snd.comp hHm)).mul continuous_const)
    have hφ_cont : Continuous (fun t => phi6_prod d (γ e t)) :=
      (Differentiable.continuous fun w => (hasFDerivAt_phi6_prod hd w).differentiableAt).comp
        (by unfold γ; fun_prop)
    have hdecomp : ∫ t in (0 : ℝ)..1, (phi6_prod d (γ e t) / 6) * dotFn t =
        (phi6_prod d (γ e (1 / 2)) / 6) * (∫ t in (0 : ℝ)..1, dotFn t) +
        ∫ t in (0 : ℝ)..1, ((phi6_prod d (γ e t) - phi6_prod d (γ e (1 / 2))) / 6) * dotFn t := by
      have hi1 : IntervalIntegrable (fun t => (phi6_prod d (γ e (1 / 2)) / 6) * dotFn t) volume 0 1 :=
        (hdot_cont.const_mul _).intervalIntegrable 0 1
      have hi2 : IntervalIntegrable
          (fun t => ((phi6_prod d (γ e t) - phi6_prod d (γ e (1 / 2))) / 6) * dotFn t) volume 0 1 :=
        (((hφ_cont.sub continuous_const).div_const 6).mul hdot_cont).intervalIntegrable 0 1
      calc ∫ t in (0 : ℝ)..1, (phi6_prod d (γ e t) / 6) * dotFn t
          = ∫ t in (0 : ℝ)..1,
              ((phi6_prod d (γ e (1 / 2)) / 6) * dotFn t +
               ((phi6_prod d (γ e t) - phi6_prod d (γ e (1 / 2))) / 6) * dotFn t) := by
            apply intervalIntegral.integral_congr; intro t _; ring
        _ = (∫ t in (0 : ℝ)..1, (phi6_prod d (γ e (1 / 2)) / 6) * dotFn t) +
            ∫ t in (0 : ℝ)..1, ((phi6_prod d (γ e t) - phi6_prod d (γ e (1 / 2))) / 6) * dotFn t :=
            intervalIntegral.integral_add hi1 hi2
        _ = (phi6_prod d (γ e (1 / 2)) / 6) * (∫ t in (0 : ℝ)..1, dotFn t) +
            ∫ t in (0 : ℝ)..1, ((phi6_prod d (γ e t) - phi6_prod d (γ e (1 / 2))) / 6) * dotFn t := by
            rw [intervalIntegral.integral_const_mul]
    have hγ_half : γ e (1 / 2) = toP (dualMid e) := by
      ext <;> (simp [dualMid, γ, toP, TriangleDivergence.planeEquivProd]; ring)
    have hφ_mid : |phi6_prod d (γ e (1 / 2))| ≤
        C_w * (w6 d ((gridOf e).1 : ℝ)) ^ (-3 : ℝ) * hCell d (gridOf e) ^ 4 := by
      have hdg : dist (dualMid e) (mkG (gridOf e)) ≤ 3 := (hdist_mid_g e).trans (by norm_num)
      have h1 := abs_phi6_le_w_h hd (dualMid e)
      have hw3 := w6_neg3_le_on_dist_le_3 hd hdg
      have hh := hDist_le_hCell hd (gridOf e) (dualMid e) hdg
      have hpow4 : hDist (dualMid e 1 / w6 d (dualMid e 0)) ^ 4 ≤ hCell d (gridOf e) ^ 4 :=
        pow_le_pow_left₀ (by unfold hDist; exact le_max_left 0 _) hh 4
      have hphi_eq : phi6_prod d (γ e (1 / 2)) = phi6 d (dualMid e) := by
        rw [hγ_half]; simp only [phi6_prod, toP, TriangleDivergence.planeEquivProd]
        congr 1; ext i; fin_cases i <;> simp
      rw [hphi_eq]
      calc |phi6 d (dualMid e)|
          ≤ 5000000 * (w6 d (dualMid e 0)) ^ (-3 : ℝ) * hDist (dualMid e 1 / w6 d (dualMid e 0)) ^ 4 := h1
        _ ≤ 5000000 * (10000 ^ 3 * (w6 d ((gridOf e).1 : ℝ)) ^ (-3 : ℝ)) * hCell d (gridOf e) ^ 4 := by
            have hnn_h : 0 ≤ hDist (dualMid e 1 / w6 d (dualMid e 0)) ^ 4 := by positivity
            have hnn_w : 0 ≤ (w6 d ((gridOf e).1 : ℝ)) ^ (-3 : ℝ) :=
              Real.rpow_nonneg (w6_pos hd_pos).le _
            nlinarith
        _ = C_w * (w6 d ((gridOf e).1 : ℝ)) ^ (-3 : ℝ) * hCell d (gridOf e) ^ 4 := by
            dsimp only [C_w]; ring
    -- Constant part bound via eq13_edge_jump_integral_le45
    have hconst : e.a * |(phi6_prod d (γ e (1 / 2)) / 6) * (∫ t in (0 : ℝ)..1, dotFn t)| ≤
        (C_w * (w6 d ((gridOf e).1 : ℝ)) ^ (-3 : ℝ) * hCell d (gridOf e) ^ 4) * (e.a * e.ell * theta e) := by
      have heq13 : |∫ t in (0 : ℝ)..1, dotFn t| ≤ 6 * e.ell * theta e := by
        simpa [dotFn, γ] using eq13_edge_jump_integral_le45 p hlf hcov e
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      have h1 := mul_le_mul hφ_mid heq13 (abs_nonneg _)
        (by positivity [w6_pos hd_pos (x := ((gridOf e).1 : ℝ)), hCell_nonneg d (gridOf e)])
      have h2 := mul_le_mul_of_nonneg_left h1 e.a_pos.le
      have hgoal : e.a * (|phi6_prod d (γ e (1 / 2))| / 6 * |∫ t in (0 : ℝ)..1, dotFn t|) =
          e.a * (|phi6_prod d (γ e (1 / 2))| * |∫ t in (0 : ℝ)..1, dotFn t|) / 6 := by ring
      rw [hgoal]; linarith
    -- Variation part bound via abs_phi6_sub_mid_le + abs_J_e_le
    have hvar : e.a * |∫ t in (0 : ℝ)..1, ((phi6_prod d (γ e t) - phi6_prod d (γ e (1 / 2))) / 6) * dotFn t| ≤
        ((14 / 6 : ℝ) * (5110000000 * (4 : ℝ) ^ ((8 : ℝ) / 5)) *
          (rx d ((gridOf e).1 : ℝ)) ^ (-(8 : ℝ) / 5)) * (e.a * e.a * e.ell) := by
      have hdist_x : ∀ s ∈ Set.Icc (0 : ℝ) 1, |γP e s 0 - ((gridOf e).1 : ℝ)| ≤ 3 := by
        intro s hs
        have hdg := hdist_γ_g e s hs
        have hmk0 : mkG (gridOf e) 0 = ((gridOf e).1 : ℝ) := by simp [mkG]
        have hmk1 : mkG (gridOf e) 1 = ((gridOf e).2 : ℝ) := by simp [mkG]
        have hsq : (γP e s 0 - ((gridOf e).1 : ℝ)) ^ 2 ≤ dist (γP e s) (mkG (gridOf e)) ^ 2 := by
          rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
          simp only [Real.dist_eq, hmk0, hmk1, sq_abs]; nlinarith [sq_nonneg (γP e s 1 - ((gridOf e).2 : ℝ))]
        rw [abs_le]; constructor <;> nlinarith [dist_nonneg (x := γP e s) (y := mkG (gridOf e))]
      have hdot_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, |dotFn t| ≤ 14 * e.ell := by
        intro t ht
        let hp := (e.cPlus 0 - dualMid e 0) * e.tau 0 + (e.cPlus 1 - dualMid e 1) * e.tau 1
        let hm := (e.cMinus 0 - dualMid e 0) * e.tau 0 + (e.cMinus 1 - dualMid e 1) * e.tau 1
        let l := (t - 1 / 2) * e.a
        let u1 := (e.tau 0 + e.tau 1) / Real.sqrt 2
        let u2 := (e.tau 0 - e.tau 1) / Real.sqrt 2
        have hhp_hm : hp - hm = e.ell := hp_sub_hm_eq_ell e
        have hdot_eq : dotFn t = J_e u1 u2 e.a hp hm l := by
          have htrp := cubicFieldAt45_dot_tau_eq_traceNormal e
            e.cPlus_mem_voronoiCell_p e.cPlus_mem_voronoiCell_q hp_p.symm t
          have htrm := cubicFieldAt45_dot_tau_eq_traceNormal e
            e.cMinus_mem_voronoiCell_p e.cMinus_mem_voronoiCell_q hm_p.symm t
          dsimp only [dotFn, J_e, γ, hp, hm, l, u1, u2] at htrp htrm ⊢
          linarith
        have hunit : u1 ^ 2 + u2 ^ 2 = 1 := by
          have hu := e_tau_unit e
          dsimp only [u1, u2]
          have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          field_simp; nlinarith
        have hhp_le : |hp| ≤ 1 :=
          abs_dot_unit_le_one
            (sq_dist_dualMid_le_one p hcov e e.cPlus_mem_voronoiCell_p e.cPlus_mem_voronoiCell_q)
            (e_tau_unit e)
        have hhm_le : |hm| ≤ 1 :=
          abs_dot_unit_le_one
            (sq_dist_dualMid_le_one p hcov e e.cMinus_mem_voronoiCell_p e.cMinus_mem_voronoiCell_q)
            (e_tau_unit e)
        have hl_le : |l| ≤ e.a / 2 := by
          dsimp only [l]; rw [abs_mul, abs_of_pos e.a_pos]
          have : |t - 1 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
          nlinarith [e.a_pos]
        rw [hdot_eq]
        have hJ := abs_J_e_le hunit e.a_pos.le (e_a_le_two p hcov e) hhp_le hhm_le hl_le
        rwa [hhp_hm, abs_of_pos e.ell_pos] at hJ
      let Mv := (14 / 6 : ℝ) * (5110000000 * (4 : ℝ) ^ ((8 : ℝ) / 5)) *
        (rx d ((gridOf e).1 : ℝ)) ^ (-(8 : ℝ) / 5) * (e.a * e.ell)
      have hint_le : |∫ t in (0 : ℝ)..1, ((phi6_prod d (γ e t) - phi6_prod d (γ e (1 / 2))) / 6) * dotFn t| ≤ Mv := by
        calc _ ≤ ∫ t in (0 : ℝ)..1, |((phi6_prod d (γ e t) - phi6_prod d (γ e (1 / 2))) / 6) * dotFn t| :=
              intervalIntegral.abs_integral_le_integral_abs (by norm_num)
          _ ≤ ∫ _ in (0 : ℝ)..1, Mv := by
              apply intervalIntegral.integral_mono_on (by norm_num)
                ((((hφ_cont.sub continuous_const).div_const 6).mul hdot_cont).abs.intervalIntegrable 0 1)
                (continuous_const.intervalIntegrable 0 1)
              intro t ht
              simp only [Pi.mul_apply, Pi.sub_apply]
              rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
              have hφv := abs_phi6_sub_mid_le hd e hdist_x ht
              have hdv := hdot_le t ht
              have hrx_p : 0 < rx d ((gridOf e).1 : ℝ) := by
                unfold rx; linarith [le_min (le_max_right ((gridOf e).1 : ℝ) 0) (le_max_right (d - ((gridOf e).1 : ℝ)) 0)]
              have := mul_le_mul hφv hdv (abs_nonneg _) (by positivity [e.a_pos])
              dsimp only [Mv]; linarith
          _ = Mv := by simp
      have := mul_le_mul_of_nonneg_left hint_le e.a_pos.le
      dsimp only [Mv] at this; linarith
    rw [hdecomp]
    calc e.a * |(phi6_prod d (γ e (1 / 2)) / 6) * (∫ t in (0 : ℝ)..1, dotFn t) +
            ∫ t in (0 : ℝ)..1, ((phi6_prod d (γ e t) - phi6_prod d (γ e (1 / 2))) / 6) * dotFn t|
        ≤ e.a * (|(phi6_prod d (γ e (1 / 2)) / 6) * (∫ t in (0 : ℝ)..1, dotFn t)| +
            |∫ t in (0 : ℝ)..1, ((phi6_prod d (γ e t) - phi6_prod d (γ e (1 / 2))) / 6) * dotFn t|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) e.a_pos.le
      _ = e.a * |(phi6_prod d (γ e (1 / 2)) / 6) * (∫ t in (0 : ℝ)..1, dotFn t)| +
          e.a * |∫ t in (0 : ℝ)..1, ((phi6_prod d (γ e t) - phi6_prod d (γ e (1 / 2))) / 6) * dotFn t| :=
          mul_add _ _ _
      _ ≤ _ := add_le_add hconst hvar
  -- Group E_act by gridOf e ∈ G
  have hgroup_const :
      ∑ e ∈ E_act, (C_w * (w6 d ((gridOf e).1 : ℝ)) ^ (-3 : ℝ) * hCell d (gridOf e) ^ 4) *
          (e.a * e.ell * theta e) ≤
        (1 / 128) * (∑ e ∈ E, segS (u) e 0 e.ell *
          ∫ t in (0 : ℝ)..1, chi6 d (γP e t 0) * rho6 d (γP e t)) +
        (C_A_tot + C_B_tot + C_C_tot) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := gridOf) (t := G)
      (fun e he => Finset.mem_image_of_mem _ he)]
    have hcell : ∀ g ∈ G,
        ∑ e ∈ E_act.filter (fun e => gridOf e = g),
          (C_w * (w6 d ((gridOf e).1 : ℝ)) ^ (-3 : ℝ) * hCell d (gridOf e) ^ 4) *
            (e.a * e.ell * theta e) ≤
        C_A * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * hCell d g ^ 4 *
          (macroD' p hlf hcov (u) (mkG g)) ^ ((1 : ℝ) / 4) := by
      intro g _
      have heq : ∑ e ∈ E_act.filter (fun e => gridOf e = g),
          (C_w * (w6 d ((gridOf e).1 : ℝ)) ^ (-3 : ℝ) * hCell d (gridOf e) ^ 4) *
            (e.a * e.ell * theta e) =
          (C_w * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * hCell d g ^ 4) *
            ∑ e ∈ E_act.filter (fun e => gridOf e = g), e.a * e.ell * theta e := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e he
        rw [(Finset.mem_filter.mp he).2]
      rw [heq]
      have hsub : E_act.filter (fun e => gridOf e = g) ⊆ ballEdges p hlf hcov (mkG g) 30 (by norm_num) := by
        intro e he
        have hg_eq : gridOf e = g := (Finset.mem_filter.mp he).2
        rw [ballEdges, mem_edgesTouchingBall]
        exact Or.inr ⟨dualMid e, ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
            ext i; simp [dualMid]⟩,
          by simpa [Metric.mem_closedBall, hg_eq] using (hdist_mid_g e).trans (by norm_num : (2 : ℝ) ≤ 30)⟩
      have hsum_le : ∑ e ∈ E_act.filter (fun e => gridOf e = g), e.a * e.ell * theta e ≤
          Real.sqrt 8448 * (25344 : ℝ) ^ ((1 : ℝ) / 4) *
            (macroD' p hlf hcov (u) (mkG g)) ^ ((1 : ℝ) / 4) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ =>
          mul_nonneg (mul_nonneg e.a_pos.le e.ell_pos.le) (theta_nonneg e)).trans
          (sum_a_ell_theta_le_macroD'_u p hlf hcov u hu_edge (mkG g))
      calc (C_w * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * hCell d g ^ 4) *
              ∑ e ∈ E_act.filter (fun e => gridOf e = g), e.a * e.ell * theta e
          ≤ (C_w * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * hCell d g ^ 4) *
              (Real.sqrt 8448 * (25344 : ℝ) ^ ((1 : ℝ) / 4) *
                (macroD' p hlf hcov (u) (mkG g)) ^ ((1 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity [w6_pos hd_pos (x := (g.1 : ℝ))])
        _ = C_A * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * hCell d g ^ 4 *
              (macroD' p hlf hcov (u) (mkG g)) ^ ((1 : ℝ) / 4) := by
            dsimp only [C_A]; ring
    have hgrid := sum_cell_absorption_grid_le hd hCA_pos hc₁_pos G hG
      (fun g => macroD' p hlf hcov (u) (mkG g))
      (fun g _ => macroD'_nonneg_u p hlf hcov u hu_edge (mkG g))
      (fun g _ => macroD'_le_const_u p hlf hcov u hu_edge (mkG g))
    have hsurp := sum_mCell_macroD'_le_surplus_u p hlf hcov hd u hu_edge W hW_pos hW G hG
    calc _ ≤ ∑ g ∈ G, C_A * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * hCell d g ^ 4 *
              (macroD' p hlf hcov (u) (mkG g)) ^ ((1 : ℝ) / 4) :=
            Finset.sum_le_sum hcell
      _ ≤ (c₁ / 2) * (∑ g ∈ G.filter fun g => 10000 ≤ w6 d (g.1 : ℝ) ∧ |(g.2 : ℝ)| < w6 d (g.1 : ℝ) - 1500,
              (c₂ * hCell d g ^ 6 / w6 d (g.1 : ℝ)) * macroD' p hlf hcov (u) (mkG g)) +
            (C_A_tot + C_B_tot + C_C_tot) := hgrid
      _ ≤ (c₁ / 2) * (4356 * ∑ e ∈ E, segS (u) e 0 e.ell *
              ∫ t in (0 : ℝ)..1, chi6 d (γP e t 0) * rho6 d (γP e t)) +
            (C_A_tot + C_B_tot + C_C_tot) := by gcongr
      _ = (1 / 128) * (∑ e ∈ E, segS (u) e 0 e.ell *
              ∫ t in (0 : ℝ)..1, chi6 d (γP e t 0) * rho6 d (γP e t)) +
            (C_A_tot + C_B_tot + C_C_tot) := by
          dsimp only [c₁]; ring
  have hgroup_var :
      ∑ e ∈ E_act, ((14 / 6 : ℝ) * (5110000000 * (4 : ℝ) ^ ((8 : ℝ) / 5)) *
          (rx d ((gridOf e).1 : ℝ)) ^ (-(8 : ℝ) / 5)) * (e.a * e.a * e.ell) ≤ C_var := by
    let Kv : ℝ := (14 / 6 : ℝ) * (5110000000 * (4 : ℝ) ^ ((8 : ℝ) / 5))
    rw [← Finset.sum_fiberwise_of_maps_to (g := gridOf) (t := G)
      (fun e he => Finset.mem_image_of_mem _ he)]
    have hcell : ∀ g ∈ G,
        ∑ e ∈ E_act.filter (fun e => gridOf e = g),
          (Kv * (rx d ((gridOf e).1 : ℝ)) ^ (-(8 : ℝ) / 5)) * (e.a * e.a * e.ell) ≤
        Kv * 16896 * (rx d (g.1 : ℝ)) ^ (-(8 : ℝ) / 5) := by
      intro g _
      have heq : ∑ e ∈ E_act.filter (fun e => gridOf e = g),
          (Kv * (rx d ((gridOf e).1 : ℝ)) ^ (-(8 : ℝ) / 5)) * (e.a * e.a * e.ell) =
          (Kv * (rx d (g.1 : ℝ)) ^ (-(8 : ℝ) / 5)) *
            ∑ e ∈ E_act.filter (fun e => gridOf e = g), e.a * e.a * e.ell := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e he
        rw [(Finset.mem_filter.mp he).2]
      rw [heq]
      have hsub : E_act.filter (fun e => gridOf e = g) ⊆ ballEdges p hlf hcov (mkG g) 30 (by norm_num) := by
        intro e he
        have hg_eq : gridOf e = g := (Finset.mem_filter.mp he).2
        rw [ballEdges, mem_edgesTouchingBall]
        exact Or.inr ⟨dualMid e, ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
            ext i; simp [dualMid]⟩,
          by simpa [Metric.mem_closedBall, hg_eq] using (hdist_mid_g e).trans (by norm_num : (2 : ℝ) ≤ 30)⟩
      have hmass : ∑ e ∈ E_act.filter (fun e => gridOf e = g), e.a * e.a * e.ell ≤ 16896 := by
        calc _ ≤ ∑ e ∈ E_act.filter (fun e => gridOf e = g), 2 * (e.a * e.ell) := by
                apply Finset.sum_le_sum; intro e _
                have ha := e_a_le_two p hcov e
                have := mul_le_mul_of_nonneg_right ha (mul_nonneg e.a_pos.le e.ell_pos.le)
                linarith
          _ = 2 * ∑ e ∈ E_act.filter (fun e => gridOf e = g), e.a * e.ell := by rw [← Finset.mul_sum]
          _ ≤ 2 * ∑ e ∈ ballEdges p hlf hcov (mkG g) 30 (by norm_num), e.a * e.ell :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
                  fun e _ _ => mul_nonneg e.a_pos.le e.ell_pos.le) (by norm_num)
          _ ≤ 2 * 8448 := mul_le_mul_of_nonneg_left (ballEdges30_mass_le p hlf hcov (mkG g)) (by norm_num)
          _ = 16896 := by norm_num
      have hrx_p : 0 < rx d (g.1 : ℝ) := by
        unfold rx; linarith [le_min (le_max_right (g.1 : ℝ) 0) (le_max_right (d - (g.1 : ℝ)) 0)]
      calc (Kv * (rx d (g.1 : ℝ)) ^ (-(8 : ℝ) / 5)) *
              ∑ e ∈ E_act.filter (fun e => gridOf e = g), e.a * e.a * e.ell
          ≤ (Kv * (rx d (g.1 : ℝ)) ^ (-(8 : ℝ) / 5)) * 16896 :=
            mul_le_mul_of_nonneg_left hmass (by positivity)
        _ = Kv * 16896 * (rx d (g.1 : ℝ)) ^ (-(8 : ℝ) / 5) := by ring
    let K_set : Finset ℤ := G.image Prod.fst
    refine (Finset.sum_le_sum hcell).trans ?_
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := K_set)
      (fun g hg => Finset.mem_image_of_mem _ hg)]
    have hrow : ∀ k ∈ K_set,
        ∑ g ∈ G.filter (fun g => g.1 = k), Kv * 16896 * (rx d (g.1 : ℝ)) ^ (-(8 : ℝ) / 5) ≤
        Kv * 16896 * 137 * (rx d (k : ℝ)) ^ (-(6 : ℝ) / 5) := by
      intro k _
      have hrx_p : 0 < rx d (k : ℝ) := by
        unfold rx; linarith [le_min (le_max_right (k : ℝ) 0) (le_max_right (d - (k : ℝ)) 0)]
      have hrx_ge1 : 1 ≤ rx d (k : ℝ) := by
        unfold rx; linarith [le_min (le_max_right (k : ℝ) 0) (le_max_right (d - (k : ℝ)) 0)]
      have hw_le : w6 d (k : ℝ) ≤ (rx d (k : ℝ)) ^ ((2 : ℝ) / 5) := (w6_equiv_rx hd (x := (k : ℝ))).2
      have hcard : ((G.filter (fun g => g.1 = k)).card : ℝ) ≤ 137 * (rx d (k : ℝ)) ^ ((2 : ℝ) / 5) := by
        let M : ℤ := ⌈w6 d (k : ℝ) + 66⌉
        have hsub : G.filter (fun g => g.1 = k) ⊆ (Finset.Icc (-M) M).image (fun m => (k, m)) := by
          intro g hg
          have ⟨hgG, hgk⟩ := Finset.mem_filter.mp hg
          have hm : |(g.2 : ℝ)| ≤ w6 d (k : ℝ) + 66 := by simpa [hgk] using (hG g hgG).2
          refine Finset.mem_image.mpr ⟨g.2, Finset.mem_Icc.mpr ⟨?_, ?_⟩, by ext <;> [exact hgk.symm; rfl]⟩
          · have : -(M : ℝ) ≤ (g.2 : ℝ) := by linarith [(abs_le.mp hm).1, Int.le_ceil (w6 d (k : ℝ) + 66)]
            exact_mod_cast this
          · have : (g.2 : ℝ) ≤ (M : ℝ) := by linarith [(abs_le.mp hm).2, Int.le_ceil (w6 d (k : ℝ) + 66)]
            exact_mod_cast this
        have hM_nn : 0 ≤ M := by
          have : (0 : ℝ) ≤ (M : ℝ) := by linarith [Int.le_ceil (w6 d (k : ℝ) + 66), w6_pos hd_pos (x := (k : ℝ))]
          exact_mod_cast this
        have hc : (G.filter (fun g => g.1 = k)).card ≤ (2 * M + 1).toNat := by
          calc _ ≤ ((Finset.Icc (-M) M).image (fun m => (k, m))).card := Finset.card_le_card hsub
            _ ≤ (Finset.Icc (-M) M).card := Finset.card_image_le
            _ = (2 * M + 1).toNat := by rw [Int.card_Icc]; congr 1; omega
        have hc_r : ((G.filter (fun g => g.1 = k)).card : ℝ) ≤ 2 * (M : ℝ) + 1 := by
          have h1 : ((G.filter (fun g => g.1 = k)).card : ℝ) ≤ ((2 * M + 1).toNat : ℝ) := by exact_mod_cast hc
          have h2 : ((2 * M + 1).toNat : ℝ) = (2 * M + 1 : ℝ) := by
            have := Int.toNat_of_nonneg (by omega : 0 ≤ 2 * M + 1)
            exact_mod_cast this
          linarith
        have hM_le : (M : ℝ) < w6 d (k : ℝ) + 67 := by
          have := Int.ceil_lt_add_one (w6 d (k : ℝ) + 66); linarith
        have hrp_ge1 : 1 ≤ (rx d (k : ℝ)) ^ ((2 : ℝ) / 5) :=
          Real.one_le_rpow hrx_ge1 (by norm_num)
        linarith
      have hcongr : ∑ g ∈ G.filter (fun g => g.1 = k), Kv * 16896 * (rx d (g.1 : ℝ)) ^ (-(8 : ℝ) / 5) =
          ((G.filter (fun g => g.1 = k)).card : ℝ) * (Kv * 16896 * (rx d (k : ℝ)) ^ (-(8 : ℝ) / 5)) := by
        calc _ = ∑ _ ∈ G.filter (fun g => g.1 = k), Kv * 16896 * (rx d (k : ℝ)) ^ (-(8 : ℝ) / 5) := by
              apply Finset.sum_congr rfl; intro g hg; rw [(Finset.mem_filter.mp hg).2]
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [hcongr]
      have hmul := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ Kv * 16896 * (rx d (k : ℝ)) ^ (-(8 : ℝ) / 5))
      have hrp : (rx d (k : ℝ)) ^ ((2 : ℝ) / 5) * (rx d (k : ℝ)) ^ (-(8 : ℝ) / 5) =
          (rx d (k : ℝ)) ^ (-(6 : ℝ) / 5) := by
        rw [← Real.rpow_add hrx_p]; norm_num
      calc _ ≤ (137 * (rx d (k : ℝ)) ^ ((2 : ℝ) / 5)) * (Kv * 16896 * (rx d (k : ℝ)) ^ (-(8 : ℝ) / 5)) := hmul
        _ = Kv * 16896 * 137 * ((rx d (k : ℝ)) ^ ((2 : ℝ) / 5) * (rx d (k : ℝ)) ^ (-(8 : ℝ) / 5)) := by ring
        _ = Kv * 16896 * 137 * (rx d (k : ℝ)) ^ (-(6 : ℝ) / 5) := by rw [hrp]
    have hK_sub : ∀ k ∈ K_set, -7 ≤ k ∧ (k : ℝ) ≤ d + 7 := by
      intro k hk
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hk
      have ⟨h1, h2⟩ := (hG g hg).1
      constructor <;> [omega; linarith]
    have hsum_rx := sum_rx_m65_grid_le hd K_set hK_sub
    calc _ ≤ ∑ k ∈ K_set, Kv * 16896 * 137 * (rx d (k : ℝ)) ^ (-(6 : ℝ) / 5) := Finset.sum_le_sum hrow
      _ = Kv * 16896 * 137 * ∑ k ∈ K_set, (rx d (k : ℝ)) ^ (-(6 : ℝ) / 5) := by rw [← Finset.mul_sum]
      _ ≤ Kv * 16896 * 137 * (2 * (S65 + 9)) :=
          mul_le_mul_of_nonneg_left hsum_rx (by positivity)
      _ = C_var := rfl
  calc _ ≤ ∑ e ∈ E_act,
          ((C_w * (w6 d ((gridOf e).1 : ℝ)) ^ (-3 : ℝ) * hCell d (gridOf e) ^ 4) * (e.a * e.ell * theta e) +
           ((14 / 6 : ℝ) * (5110000000 * (4 : ℝ) ^ ((8 : ℝ) / 5)) *
             (rx d ((gridOf e).1 : ℝ)) ^ (-(8 : ℝ) / 5)) * (e.a * e.a * e.ell)) :=
        Finset.sum_le_sum hsplit_edge
    _ = (∑ e ∈ E_act, (C_w * (w6 d ((gridOf e).1 : ℝ)) ^ (-3 : ℝ) * hCell d (gridOf e) ^ 4) * (e.a * e.ell * theta e)) +
        (∑ e ∈ E_act, ((14 / 6 : ℝ) * (5110000000 * (4 : ℝ) ^ ((8 : ℝ) / 5)) *
          (rx d ((gridOf e).1 : ℝ)) ^ (-(8 : ℝ) / 5)) * (e.a * e.a * e.ell)) :=
        Finset.sum_add_distrib
    _ ≤ ((1 / 128) * (∑ e ∈ E, segS (u) e 0 e.ell *
            ∫ t in (0 : ℝ)..1, chi6 d (γP e t 0) * rho6 d (γP e t)) +
          (C_A_tot + C_B_tot + C_C_tot)) + C_var :=
        add_le_add hgroup_const hgroup_var
    _ = _ := by ring

/-! ## Section 5: Final Closure — `LargeDistFlowEstimate` and `FejesToth.main` -/

/-! ### Section 6: Parametric Transfer Estimates (Normalized and General Endpoints) -/

set_option maxHeartbeats 1200000 in
/-- **Normalized parametric transfer estimate**:
for any locally finite unit-disk covering `(p, hlf, hcov)`, shrinkage `β ∈ [0, 1/10]`,
coarse constant `C_coarse ≥ 0`, `d > 100`, and real potential `u : Plane → ℝ` satisfying
`EdgeLip1`, `SafeSquareLip1` (at scale `β`), and `CoarseBound` at `0` and `!₂[d, 0]`,
we have
`u (!₂[d, 0]) - u 0 ≤ √2 * d + C₀(C_coarse) + C_β * β * (d + 1)`. -/
theorem countableStage1_normalized_estimate {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {β C_coarse d : ℝ} (hβ_nn : 0 ≤ β) (_hβ_le : β ≤ 1 / 10)
    (hC_coarse : 0 ≤ C_coarse) (hd : 100 < d)
    (u : Plane → ℝ)
    (hu_edge : EdgeLip1 p u)
    (hu_safe : SafeSquareLip1 p β u)
    (hu_coarse_A : CoarseBound p u 0 C_coarse)
    (hu_coarse_B : CoarseBound p u (WithLp.toLp 2 ![d, 0]) C_coarse) :
    let C_L : ℝ := Real.sqrt 25344 + Real.sqrt 8448
    let C_rect : ℝ := max 2560 (1050 * 81 * C_L)
    let C₄ : ℝ := max (2 * C_rect) 6400
    let C_w_v : ℝ := 5000000 * (10000 : ℝ) ^ 3 / 3
    let C_A_v : ℝ := C_w_v * C₄
    let c₁ : ℝ := 1 / (4356 * 64)
    let c₂ : ℝ := c6 / (2 * (4 : ℝ) ^ 6)
    let S16 : ℝ := ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(16 : ℝ) / 15))
    let S14 : ℝ := ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(14 : ℝ) / 5))
    let S65 : ℝ := ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(6 : ℝ) / 5))
    let C_B_v : ℝ := (3 / 4) * (C_A_v ^ ((4 : ℝ) / 3) / (2 * c₁ * c₂) ^ ((1 : ℝ) / 3))
    let C_weak : ℝ :=
      (Real.sqrt 2 * 6 + 200 * Real.sqrt 2 * 16) +
      81760000000 +
      (C_A_v * (25344 : ℝ) ^ ((1 : ℝ) / 4) * ((12 * 10 ^ 10 + 18) * 20134) +
       5 * C_B_v * (6 : ℝ) ^ ((16 : ℝ) / 15) * (2 * (S16 + 9)) +
       C_A_v * (25344 : ℝ) ^ ((1 : ℝ) / 4) * (1563 : ℝ) ^ 4 * 3140 *
         (6 : ℝ) ^ ((14 : ℝ) / 5) * (2 * (S14 + 9)))
    let C_w_e : ℝ := 5000000 * (10000 : ℝ) ^ 3
    let C_A_e : ℝ := C_w_e * (Real.sqrt 8448 * (25344 : ℝ) ^ ((1 : ℝ) / 4))
    let C_B_e : ℝ := (3 / 4) * (C_A_e ^ ((4 : ℝ) / 3) / (2 * c₁ * c₂) ^ ((1 : ℝ) / 3))
    let C_abs : ℝ :=
      C_A_e * (25344 : ℝ) ^ ((1 : ℝ) / 4) * ((12 * 10 ^ 10 + 18) * 20134) +
      5 * C_B_e * (6 : ℝ) ^ ((16 : ℝ) / 15) * (2 * (S16 + 9)) +
      C_A_e * (25344 : ℝ) ^ ((1 : ℝ) / 4) * (1563 : ℝ) ^ 4 * 3140 *
        (6 : ℝ) ^ ((14 : ℝ) / 5) * (2 * (S14 + 9)) +
      (14 / 6 : ℝ) * (5110000000 * (4 : ℝ) ^ ((8 : ℝ) / 5)) * 16896 * 137 * (2 * (S65 + 9))
    let C_wprime : ℝ := (8448 * 12800 * 384 * 16 * 125 * 195) * (2 * (S65 + 9))
    let C_end : ℝ := 12 * C_coarse + 2 * (8448 * 384 * 21 * 125 * 195 * 20)
    let C_0 : ℝ := C_weak + C_wprime + C_abs + C_end
    let C_beta : ℝ := 1729 * C_A_v
    u (WithLp.toLp 2 ![d, 0]) - u 0 ≤ Real.sqrt 2 * d + C_0 + C_beta * β * (d + 1) := by
  intro C_L C_rect C₄ C_w_v C_A_v c₁ c₂ S16 S14 S65 C_B_v C_weak C_w_e C_A_e C_B_e C_abs C_wprime C_end C_0 C_beta
  let prof := smoothStripProfile d (by linarith)
  have hW_pos : 0 < prof.W := by linarith [prof.one_le_W]
  have hW : ∀ x : ℝ, w6 d x ≤ prof.W := prof.w_le_W
  let z₀ : Plane := WithLp.toLp 2 ![d / 2, 0]
  let R : ℝ := 2 * (d / 2 + 4 + prof.W)
  let V := realVerticesInBall p hlf hcov z₀ (R + 1) (by dsimp only [R]; linarith)
  let E := edgesTouchingBall p hlf hcov z₀ (R + 2) (by dsimp only [R]; linarith)
  let γ : VoronoiEdge (sites p) → ℝ → ℝ × ℝ :=
    fun e t => toP e.pSite + t • (toP e.qSite - toP e.pSite)
  let γP : VoronoiEdge (sites p) → ℝ → Plane :=
    fun e t => e.pSite + t • (e.qSite - e.pSite)
  let flowSmooth : ℝ := ∑ e ∈ E, e.a * (u e.cPlus - u e.cMinus) *
    ∫ t in (0 : ℝ)..1, chi6 d (γP e t 0) * rho6 d (γP e t) * b6 d e.normal (γP e t)
  -- Part 1: Endpoint bound |flowSmooth - (u B - u 0)| ≤ C_end
  have hend : |flowSmooth - (u (WithLp.toLp 2 ![d, 0]) - u 0)| ≤ C_end := by
    obtain ⟨xL, hxL, xR, hxR, hstrip⟩ :=
      real_eq17_strip_flow_bound_u p hlf hcov hd prof u hC_coarse hu_coarse_A hu_coarse_B
    have hdiff := abs_flowSum_smooth_sub_strip_le_u p hlf hcov hd u hu_edge hxL hxR
    dsimp only [C_end]
    have htri := abs_sub_le flowSmooth
      (∑ e ∈ RealCrossSection.stripNonzeroEdges p hlf hcov prof (d + prof.W + 10) (by linarith [prof.one_le_W]) xL xR,
        (prof.F e.qSite - prof.F e.pSite) * (u e.cPlus - u e.cMinus))
      (u (WithLp.toLp 2 ![d, 0]) - u 0)
    linarith
  -- Part 2: Flow upper bound flowSmooth ≤ √2 * d + C_weak + C_wprime + C_abs + C_beta * β * (d + 1)
  have hflow : flowSmooth ≤ Real.sqrt 2 * d + C_weak + C_wprime + C_abs + C_beta * β * (d + 1) := by
    have hV_real : ∀ c ∈ V, IsRealVertex p hlf hcov c := fun c hc =>
      realVerticesInBall_isRealVertex p hlf hcov (by dsimp only [R]; linarith) hc
    have hcomb := real_global_combined_identity_12_20_6_rot45 p hlf hcov hd
      (nearestDist p hlf hcov)
      (fun c _ s hs => (nearestDist_eq_of_mem p hlf hcov hs).symm)
      prof.W hW_pos hW
    -- Split LHS of combined identity into trace + vertex weak error + cubic grad error
    let I_trace : ℝ := ∑ c ∈ V, ∫ z in realDualPolygon p hlf hcov c,
      (T6_sym d (toP z)).trace ∂volume
    let I_vert : ℝ := ∑ c ∈ V, ∫ z in realDualPolygon p hlf hcov c,
      ((nearestDist p hlf hcov c) ^ 2 - 1) / 3 * phi6_prod d (toP z) ∂volume
    let I_grad : ℝ := ∑ c ∈ V, ∫ z in realDualPolygon p hlf hcov c,
      ((cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).1 * phi6_dx d z +
       (cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).2 * phi6_dy d z) / 6 ∂volume
    let I_quad : ℝ := ∑ e ∈ E, e.a * ∫ t in (0 : ℝ)..1,
      e.ell * (T6_sym d (γ e t)).quad (toP e.normal)
    let I_jump : ℝ := ∑ e ∈ E, e.a * ∫ t in (0 : ℝ)..1,
      (phi6_prod d (γ e t) / 6) *
        (((cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus) (γ e t)).1 -
            (cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus) (γ e t)).1) * (toP e.tau).1 +
         ((cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus) (γ e t)).2 -
            (cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus) (γ e t)).2) * (toP e.tau).2)
    let surplus : ℝ := ∑ e ∈ E, segS (u) e 0 e.ell *
      ∫ t in (0 : ℝ)..1, chi6 d (γP e t 0) * rho6 d (γP e t)
    let I_wprime : ℝ := ∑ e ∈ E, e.a * e.ell * ∫ t in (0 : ℝ)..1,
      chi6 d (γP e t 0) * rho6 d (γP e t) * (32 * w6' d (γP e t 0) ^ 2)
    have hsurp_nn : 0 ≤ surplus := by
      apply Finset.sum_nonneg; intro e _
      apply mul_nonneg
      · rw [segS_eq_mul (u) e e.ell_pos.le]
        have hdu := hu_edge e (le_refl 0) e.ell_pos.le (le_refl e.ell)
        have h1 := (abs_le.mp hdu).2
        have hsq : 0 ≤ theta e ^ 2 * e.ell := mul_nonneg (sq_nonneg (theta e)) e.ell_pos.le
        exact mul_nonneg e.a_pos.le (by linarith)
      · apply intervalIntegral.integral_nonneg (by norm_num); intro t _
        exact chi6_rho6_nonneg (by linarith) (γP e t)
    have hcomb_eq : I_trace + I_vert + I_grad = I_quad - I_jump := by
      have hL : ∑ c ∈ V, ∫ z in realDualPolygon p hlf hcov c,
          ((T6_sym d (toP z)).trace + ((nearestDist p hlf hcov c) ^ 2 - 1) / 3 * phi6_prod d (toP z) +
            ((cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).1 * phi6_dx d z +
             (cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).2 * phi6_dy d z) / 6) ∂volume =
          I_trace + I_vert + I_grad := by
        dsimp only [I_trace, I_vert, I_grad]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro c _
        have hT_int : IntegrableOn (fun z => (T6_sym d (toP z)).trace)
            (realDualPolygon p hlf hcov c) volume :=
          (integrable_trace_T6_sym hd).integrableOn
        have htoP_c : Continuous toP :=
          ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).prodMk
            ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _))
        have hφ_int : IntegrableOn (fun z => ((nearestDist p hlf hcov c) ^ 2 - 1) / 3 * phi6_prod d (toP z))
            (realDualPolygon p hlf hcov c) volume := by
          have hc : Continuous (fun z : Plane => ((nearestDist p hlf hcov c) ^ 2 - 1) / 3 * phi6_prod d (toP z)) :=
            continuous_const.mul ((Differentiable.continuous fun w => (hasFDerivAt_phi6_prod hd w).differentiableAt).comp htoP_c)
          exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall c 1)).mono_set
            (realDualPolygon_subset_closedBall p hlf hcov c)
        have hg_int : IntegrableOn (fun z =>
            ((cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).1 * phi6_dx d z +
             (cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).2 * phi6_dy d z) / 6)
            (realDualPolygon p hlf hcov c) volume := by
          have hH : Continuous (fun z : Plane => cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)) :=
            (continuous_cubicFieldAt45 _ _).comp htoP_c
          have hdx : Continuous (fun z : Plane => phi6_dx d z) := (continuous_phi6_grad hd).1
          have hdy : Continuous (fun z : Plane => phi6_dy d z) := (continuous_phi6_grad hd).2
          have hc := (((continuous_fst.comp hH).mul hdx).add ((continuous_snd.comp hH).mul hdy)).div_const 6
          exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall c 1)).mono_set
            (realDualPolygon_subset_closedBall p hlf hcov c)
        have h1 := integral_add (hT_int.add hφ_int) hg_int
        have h2 := integral_add hT_int hφ_int
        exact h1.trans (congrArg (· + _) h2)
      have hR : ∑ e ∈ E, e.a * ∫ t in (0 : ℝ)..1,
          (e.ell * (T6_sym d (γ e t)).quad (toP e.normal) -
            (phi6_prod d (γ e t) / 6) *
              (((cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus) (γ e t)).1 -
                  (cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus) (γ e t)).1) * (toP e.tau).1 +
               ((cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus) (γ e t)).2 -
                  (cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus) (γ e t)).2) * (toP e.tau).2)) =
          I_quad - I_jump := by
        dsimp only [I_quad, I_jump]
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro e _
        rw [← mul_sub]
        congr 1
        have hγ_c : Continuous (γ e) := by unfold γ; fun_prop
        have hγP_c : Continuous (γP e) := by unfold γP; fun_prop
        have ⟨hg_c, _, _, _, hχ_c, _, _, _, hw_c, hw'_c, _, _⟩ := continuous_profile6_parts hd
        have hc0 : Continuous (fun t => γP e t 0) :=
          (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp hγP_c)
        have hc1 : Continuous (fun t => γP e t 1) :=
          (continuous_apply 1).comp ((PiLp.continuous_ofLp 2 _).comp hγP_c)
        have hw_ne : ∀ t, w6 d (γP e t 0) ≠ 0 := fun _ => (w6_pos (by linarith)).ne'
        have hξ_c : Continuous (fun t => γP e t 1 / w6 d (γP e t 0)) := hc1.div (hw_c.comp hc0) hw_ne
        have hrho_c : Continuous (fun t => rho6 d (γP e t)) := by
          unfold rho6; exact (hg_c.comp hξ_c).div (hw_c.comp hc0) hw_ne
        have hb_only_c : Continuous (fun t => b6 d e.normal (γP e t)) := by
          unfold b6; exact continuous_const.sub ((hξ_c.mul (hw'_c.comp hc0)).mul continuous_const)
        have hcr_c : Continuous (fun t => chi6 d (γP e t 0) * rho6 d (γP e t)) :=
          (hχ_c.comp hc0).mul hrho_c
        have hunit : e.normal 0 ^ 2 + e.normal 1 ^ 2 = 1 := by
          have hsq : ‖e.normal‖ ^ 2 = 1 := by rw [e.norm_normal]; norm_num
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
          simpa [Real.norm_eq_abs, sq_abs] using hsq
        have hq_c : Continuous (fun t => e.ell * (T6_sym d (γ e t)).quad (toP e.normal)) := by
          have heq : ∀ t, (T6_sym d (γ e t)).quad (toP e.normal) =
              (chi6 d (γP e t 0) * rho6 d (γP e t) / Real.sqrt 2) * (b6 d e.normal (γP e t) ^ 2 + 1 / 2) := by
            intro t
            have hγt : γ e t = toP (γP e t) := by simp [γ, γP, toP_add, toP_sub]
            rw [hγt]; exact T6_sym_quad_unit d e.normal (γP e t) hunit
          simp_rw [heq]
          exact continuous_const.mul ((hcr_c.div_const _).mul ((hb_only_c.pow 2).add continuous_const))
        have hφ_c : Continuous (fun t => phi6_prod d (γ e t)) :=
          (Differentiable.continuous fun w => (hasFDerivAt_phi6_prod hd w).differentiableAt).comp hγ_c
        have hHp := (continuous_cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus)).comp hγ_c
        have hHm := (continuous_cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus)).comp hγ_c
        have hJ_c : Continuous (fun t => (phi6_prod d (γ e t) / 6) *
            (((cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus) (γ e t)).1 -
                (cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus) (γ e t)).1) * (toP e.tau).1 +
             ((cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus) (γ e t)).2 -
                (cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus) (γ e t)).2) * (toP e.tau).2)) :=
          (hφ_c.div_const 6).mul ((((continuous_fst.comp hHp).sub (continuous_fst.comp hHm)).mul continuous_const).add
            (((continuous_snd.comp hHp).sub (continuous_snd.comp hHm)).mul continuous_const))
        exact intervalIntegral.integral_sub (hq_c.intervalIntegrable 0 1) (hJ_c.intervalIntegrable 0 1)
      rw [← hL, ← hR]; exact hcomb
    -- Pointwise surplus lower bound on I_quad
    have hquad_ge : flowSmooth + (1 / 32) * surplus - I_wprime ≤ I_quad := by
      dsimp only [flowSmooth, surplus, I_wprime, I_quad]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum; intro e _
      let z0 : ℝ := (u e.cPlus - u e.cMinus) / e.ell
      have hdu_eq_end : deltaU (u) e 0 e.ell = u e.cPlus - u e.cMinus := by
        unfold deltaU edgePt
        have h1 : e.cMinus + e.ell • e.tau = e.cPlus := by
          unfold VoronoiEdge.tau
          rw [smul_smul, mul_inv_cancel₀ e.ell_pos.ne', one_smul, add_sub_cancel]
        simp [h1]
      have hz0_abs : |z0| ≤ 1 := by
        dsimp only [z0]; rw [abs_div, abs_of_pos e.ell_pos, div_le_one e.ell_pos, ← hdu_eq_end]
        simpa using hu_edge e (le_refl 0) e.ell_pos.le (le_refl e.ell)
      have hz0_lo : -1 ≤ z0 := (abs_le.mp hz0_abs).1
      have hz0_hi : z0 ≤ 1 := (abs_le.mp hz0_abs).2
      have hsegS : segS (u) e 0 e.ell = e.a * e.ell * (theta e ^ 2 + (1 - z0)) := by
        rw [segS_eq_mul (u) e e.ell_pos.le, hdu_eq_end]
        dsimp only [z0]; field_simp [e.ell_pos.ne']; ring
      have hγ_eq : ∀ t, γ e t = toP (γP e t) := fun t => by simp [γ, γP, toP_add, toP_sub]
      have hγP_c : Continuous (γP e) := by unfold γP; fun_prop
      have ⟨hg_c, _, _, _, hχ_c, _, _, _, hw_c, hw'_c, _, _⟩ := continuous_profile6_parts hd
      have hc0 : Continuous (fun t => γP e t 0) :=
        (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp hγP_c)
      have hc1 : Continuous (fun t => γP e t 1) :=
        (continuous_apply 1).comp ((PiLp.continuous_ofLp 2 _).comp hγP_c)
      have hw_ne : ∀ t, w6 d (γP e t 0) ≠ 0 := fun _ => (w6_pos (by linarith)).ne'
      have hξ_c : Continuous (fun t => γP e t 1 / w6 d (γP e t 0)) := hc1.div (hw_c.comp hc0) hw_ne
      have hrho_c : Continuous (fun t => rho6 d (γP e t)) := by
        unfold rho6; exact (hg_c.comp hξ_c).div (hw_c.comp hc0) hw_ne
      have hb_only_c : Continuous (fun t => b6 d e.normal (γP e t)) := by
        unfold b6; exact continuous_const.sub ((hξ_c.mul (hw'_c.comp hc0)).mul continuous_const)
      have hcr_c : Continuous (fun t => chi6 d (γP e t 0) * rho6 d (γP e t)) :=
        (hχ_c.comp hc0).mul hrho_c
      have hb_c : Continuous (fun t => chi6 d (γP e t 0) * rho6 d (γP e t) * b6 d e.normal (γP e t)) :=
        hcr_c.mul hb_only_c
      have hw_term_c : Continuous (fun t => chi6 d (γP e t 0) * rho6 d (γP e t) * (32 * w6' d (γP e t 0) ^ 2)) :=
        hcr_c.mul (continuous_const.mul ((hw'_c.comp hc0).pow 2))
      have hunit : e.normal 0 ^ 2 + e.normal 1 ^ 2 = 1 := by
        have hsq : ‖e.normal‖ ^ 2 = 1 := by rw [e.norm_normal]; norm_num
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
        simpa [Real.norm_eq_abs, sq_abs] using hsq
      have hq_c : Continuous (fun t => e.ell * (T6_sym d (γ e t)).quad (toP e.normal)) := by
        have heq : ∀ t, (T6_sym d (γ e t)).quad (toP e.normal) =
            (chi6 d (γP e t 0) * rho6 d (γP e t) / Real.sqrt 2) * (b6 d e.normal (γP e t) ^ 2 + 1 / 2) := by
          intro t; rw [hγ_eq t]; exact T6_sym_quad_unit d e.normal (γP e t) hunit
        simp_rw [heq]
        exact continuous_const.mul ((hcr_c.div_const _).mul ((hb_only_c.pow 2).add continuous_const))
      have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          (u e.cPlus - u e.cMinus) * (chi6 d (γP e t 0) * rho6 d (γP e t) * b6 d e.normal (γP e t)) +
          (1 / 32) * (e.ell * (theta e ^ 2 + (1 - z0)) * (chi6 d (γP e t 0) * rho6 d (γP e t))) -
          e.ell * (chi6 d (γP e t 0) * rho6 d (γP e t) * (32 * w6' d (γP e t 0) ^ 2)) ≤
          e.ell * (T6_sym d (γ e t)).quad (toP e.normal) := by
        intro t _
        rw [hγ_eq t]
        by_cases hy : |γP e t 1| ≤ w6 d (γP e t 0)
        · have h18 := T6_sym_quad_ge_surplus (by linarith) e hy hz0_lo hz0_hi
          have hmul := mul_le_mul_of_nonneg_left h18 e.ell_pos.le
          have hdu_eq : u e.cPlus - u e.cMinus = e.ell * z0 := by
            dsimp only [z0]; field_simp [e.ell_pos.ne']
          rw [hdu_eq]; linarith
        · have hrho0 : rho6 d (γP e t) = 0 := by
            unfold rho6
            have hge : 1 ≤ |γP e t 1 / w6 d (γP e t 0)| := by
              rw [abs_div, abs_of_pos (w6_pos (by linarith)), one_le_div (w6_pos (by linarith))]
              exact le_of_not_ge hy
            rw [g6_eq_zero_of_one_le hge, zero_div]
          have hT0 : T6_sym d (toP (γP e t)) = ⟨0, 0, 0⟩ :=
            (fields6_zero_outside hd (toP (γP e t)) (Or.inr (le_of_not_ge hy))).1
          simp [hrho0, hT0, Sym2x2.quad]
      have h1_int : IntervalIntegrable (fun s =>
          (u e.cPlus - u e.cMinus) *
            (chi6 d (γP e s 0) * rho6 d (γP e s) * b6 d e.normal (γP e s))) volume 0 1 :=
        (hb_c.const_mul _).intervalIntegrable 0 1
      have h2_int : IntervalIntegrable (fun s =>
          (1 / 32) * (e.ell * (theta e ^ 2 + (1 - z0))) *
            (chi6 d (γP e s 0) * rho6 d (γP e s))) volume 0 1 :=
        (hcr_c.const_mul _).intervalIntegrable 0 1
      have h3_int : IntervalIntegrable (fun s =>
          e.ell * (chi6 d (γP e s 0) * rho6 d (γP e s) * (32 * w6' d (γP e s 0) ^ 2))) volume 0 1 :=
        (hw_term_c.const_mul _).intervalIntegrable 0 1
      have hLHS_int := intervalIntegral.integral_mono_on (by norm_num)
        ((h1_int.add h2_int).sub h3_int)
        (hq_c.intervalIntegrable (μ := volume) 0 1)
        (fun t ht => by have := hpt t ht; linarith)
      rw [intervalIntegral.integral_sub (h1_int.add h2_int) h3_int,
        intervalIntegral.integral_add h1_int h2_int,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at hLHS_int
      have hmul := mul_le_mul_of_nonneg_left hLHS_int e.a_pos.le
      rw [hsegS]; linarith
    -- Gather all 5 bounds
    have htrace := sum_trace_realDualPolygon_le p hlf hcov hd V hV_real
    have hgrad := (le_abs_self I_grad).trans (abs_sum_cubicField45_grad_phi6_le p hlf hcov hd V hV_real)
    have hweak := (Finset.sum_le_sum fun c _ => le_abs_self _).trans
      (sum_vertex_weak_error_le_beta p hlf hcov hd hβ_nn u hu_edge hu_safe prof.W hW_pos hW V hV_real)
    have hjump : I_jump ≤ _ := (le_abs_self I_jump).trans <| by
      have hthis := sum_edge_cubic_jump45_le_u p hlf hcov hd u hu_edge prof.W hW_pos hW
      have hstep : |I_jump| ≤ ∑ e ∈ E, e.a * |∫ t in (0 : ℝ)..1,
          (phi6_prod d (γ e t) / 6) *
            (((cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus) (γ e t)).1 -
                (cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus) (γ e t)).1) * (toP e.tau).1 +
             ((cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus) (γ e t)).2 -
                (cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus) (γ e t)).2) * (toP e.tau).2)| := by
        dsimp only [I_jump]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
        rw [abs_mul, abs_of_pos e.a_pos]
      exact hstep.trans hthis
    have hwprime := sum_wprime_error_le p hlf hcov hd E
    dsimp only [C_weak, C_abs, C_wprime, C_beta, C_B_v, C_B_e, C_A_v, C_A_e, C_w_v, C_w_e, C₄, C_rect, C_L,
      c₁, c₂, S16, S14, S65] at *
    linarith
  have h1 := (abs_le.mp hend).1
  dsimp only [C_0]
  linarith

set_option maxHeartbeats 800000 in
/-- **General parametric transfer estimate** for arbitrary endpoints `A B : Plane`
with `100 < dist A B`, obtained by applying a rigid Euclidean isometry sending
`A ↦ 0` and `B ↦ !₂[dist A B, 0]`. -/
theorem countableStage1_transfer_estimate {ι : Type u} (q : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (q i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (q i) 1)
    {β C_coarse : ℝ} (hβ_nn : 0 ≤ β) (hβ_le : β ≤ 1 / 10)
    (hC_coarse : 0 ≤ C_coarse)
    (u : Plane → ℝ) (A B : Plane) (hAB : 100 < dist A B)
    (hu_edge : EdgeLip1 q u)
    (hu_safe : SafeSquareLip1 q β u)
    (hu_coarse_A : CoarseBound q u A C_coarse)
    (hu_coarse_B : CoarseBound q u B C_coarse) :
    ∃ (C_0 C_beta : ℝ), 0 < C_0 ∧ 0 < C_beta ∧
      u B - u A ≤ Real.sqrt 2 * dist A B + C_0 + C_beta * β * (dist A B + 1) := by
  let C_L : ℝ := Real.sqrt 25344 + Real.sqrt 8448
  let C_rect : ℝ := max 2560 (1050 * 81 * C_L)
  let C₄ : ℝ := max (2 * C_rect) 6400
  let C_w_v : ℝ := 5000000 * (10000 : ℝ) ^ 3 / 3
  let C_A_v : ℝ := C_w_v * C₄
  let c₁ : ℝ := 1 / (4356 * 64)
  let c₂ : ℝ := c6 / (2 * (4 : ℝ) ^ 6)
  let S16 : ℝ := ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(16 : ℝ) / 15))
  let S14 : ℝ := ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(14 : ℝ) / 5))
  let S65 : ℝ := ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(6 : ℝ) / 5))
  let C_B_v : ℝ := (3 / 4) * (C_A_v ^ ((4 : ℝ) / 3) / (2 * c₁ * c₂) ^ ((1 : ℝ) / 3))
  let C_weak : ℝ :=
    (Real.sqrt 2 * 6 + 200 * Real.sqrt 2 * 16) +
    81760000000 +
    (C_A_v * (25344 : ℝ) ^ ((1 : ℝ) / 4) * ((12 * 10 ^ 10 + 18) * 20134) +
     5 * C_B_v * (6 : ℝ) ^ ((16 : ℝ) / 15) * (2 * (S16 + 9)) +
     C_A_v * (25344 : ℝ) ^ ((1 : ℝ) / 4) * (1563 : ℝ) ^ 4 * 3140 *
       (6 : ℝ) ^ ((14 : ℝ) / 5) * (2 * (S14 + 9)))
  let C_w_e : ℝ := 5000000 * (10000 : ℝ) ^ 3
  let C_A_e : ℝ := C_w_e * (Real.sqrt 8448 * (25344 : ℝ) ^ ((1 : ℝ) / 4))
  let C_B_e : ℝ := (3 / 4) * (C_A_e ^ ((4 : ℝ) / 3) / (2 * c₁ * c₂) ^ ((1 : ℝ) / 3))
  let C_abs : ℝ :=
    C_A_e * (25344 : ℝ) ^ ((1 : ℝ) / 4) * ((12 * 10 ^ 10 + 18) * 20134) +
    5 * C_B_e * (6 : ℝ) ^ ((16 : ℝ) / 15) * (2 * (S16 + 9)) +
    C_A_e * (25344 : ℝ) ^ ((1 : ℝ) / 4) * (1563 : ℝ) ^ 4 * 3140 *
      (6 : ℝ) ^ ((14 : ℝ) / 5) * (2 * (S14 + 9)) +
    (14 / 6 : ℝ) * (5110000000 * (4 : ℝ) ^ ((8 : ℝ) / 5)) * 16896 * 137 * (2 * (S65 + 9))
  let C_wprime : ℝ := (8448 * 12800 * 384 * 16 * 125 * 195) * (2 * (S65 + 9))
  let C_end : ℝ := 12 * C_coarse + 2 * (8448 * 384 * 21 * 125 * 195 * 20)
  let C_0 : ℝ := C_weak + C_wprime + C_abs + C_end
  let C_beta : ℝ := 1729 * C_A_v
  have hS16_nn : 0 ≤ S16 := tsum_nonneg fun n => Real.rpow_nonneg (by positivity) _
  have hS14_nn : 0 ≤ S14 := tsum_nonneg fun n => Real.rpow_nonneg (by positivity) _
  have hS65_nn : 0 ≤ S65 := tsum_nonneg fun n => Real.rpow_nonneg (by positivity) _
  have hC0_pos : 0 < C_0 := by
    dsimp only [C_0, C_weak, C_wprime, C_abs, C_end, C_B_v, C_B_e, C_A_v, C_A_e,
      C_w_v, C_w_e, C₄, C_rect, C_L, c₁, c₂]
    have := c6_pos
    positivity
  have hCb_pos : 0 < C_beta := by
    dsimp only [C_beta, C_A_v, C_w_v, C₄, C_rect, C_L]
    positivity
  refine ⟨C_0, C_beta, hC0_pos, hCb_pos, ?_⟩
  -- Rigid isometry `T` sending `A ↦ 0` and `B ↦ !₂[dist A B, 0]`
  let d : ℝ := dist A B
  have hd_pos : 0 < d := by linarith
  let e : Plane := (d⁻¹) • (B - A)
  have he_norm : ‖e‖ = 1 := by
    simp only [e, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos)]
    rw [← dist_eq_norm, dist_comm]; exact inv_mul_cancel₀ hd_pos.ne'
  let f : Plane := rot90 e
  have hf_norm : ‖f‖ = 1 := by rw [norm_rot90, he_norm]
  have hef : inner ℝ e f = 0 := inner_rot90_self e
  have hfe : inner ℝ f e = 0 := by rw [real_inner_comm]; exact hef
  have he_inner : inner ℝ e e = 1 := by
    rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
  have hf_inner : inner ℝ f f = 1 := by
    rw [real_inner_self_eq_norm_sq, hf_norm, one_pow]
  let lin : Plane → Plane := fun v => (v 0) • e + (v 1) • f
  have hlin_add : ∀ v w : Plane, lin (v + w) = lin v + lin w := fun v w => by
    dsimp only [lin]
    simp only [PiLp.add_apply, add_smul]
    abel
  have hlin_sub : ∀ v w : Plane, lin (v - w) = lin v - lin w := fun v w => by
    dsimp only [lin]
    simp only [PiLp.sub_apply, sub_smul]
    abel
  have hlin_smul : ∀ (c : ℝ) (v : Plane), lin (c • v) = c • lin v := fun c v => by
    dsimp only [lin]
    simp only [PiLp.smul_apply, smul_eq_mul, smul_add, mul_smul]
  have hlin_zero : lin 0 = 0 := by
    dsimp only [lin]; simp
  have hlin_inner : ∀ v w : Plane, inner ℝ (lin v) (lin w) = inner ℝ v w := fun v w => by
    have h1 : inner ℝ ((v 0) • e) ((w 0) • e) = v 0 * w 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, he_inner]; ring
    have h2 : inner ℝ ((v 0) • e) ((w 1) • f) = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, hef]; ring
    have h3 : inner ℝ ((v 1) • f) ((w 0) • e) = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, hfe]; ring
    have h4 : inner ℝ ((v 1) • f) ((w 1) • f) = v 1 * w 1 := by
      rw [real_inner_smul_left, real_inner_smul_right, hf_inner]; ring
    change inner ℝ ((v 0) • e + (v 1) • f) ((w 0) • e + (w 1) • f) = inner ℝ v w
    rw [inner_add_left, inner_add_right, inner_add_right, h1, h2, h3, h4]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two]; ring
  have hlin_norm : ∀ v : Plane, ‖lin v‖ = ‖v‖ := fun v => by
    have hsq : ‖lin v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hlin_inner]
    nlinarith [norm_nonneg (lin v), norm_nonneg v]
  have hlin_rot90 : ∀ v : Plane, lin (rot90 v) = rot90 (lin v) := fun v => by
    ext i; fin_cases i <;> simp [lin, f, rot90] <;> ring
  let T : Plane → Plane := fun x => WithLp.toLp 2 ![inner ℝ (x - A) e, inner ℝ (x - A) f]
  let Tinv : Plane → Plane := fun y => A + lin y
  have hTinv_sub : ∀ a b : Plane, Tinv a - Tinv b = lin (a - b) := fun a b => by
    dsimp only [Tinv]
    rw [show A + lin a - (A + lin b) = lin a - lin b by abel, ← hlin_sub]
  have hTinv_add_smul : ∀ (a : Plane) (t : ℝ) (v : Plane), Tinv (a + t • v) = Tinv a + t • lin v :=
    fun a t v => by
      dsimp only [Tinv]
      rw [hlin_add, hlin_smul]; abel
  have hT_left : ∀ x : Plane, Tinv (T x) = x := fun x => by
    have h := plane_orthonormal_decomp he_norm (x - A)
    have hsub : Tinv (T x) - A = x - A := by
      simp only [Tinv, T, lin, Matrix.cons_val_zero, Matrix.cons_val_one, f, add_sub_cancel_left]
      have h1 : inner ℝ (x - A) e = inner ℝ e (x - A) := real_inner_comm _ _
      have h2 : inner ℝ (x - A) (rot90 e) = inner ℝ (rot90 e) (x - A) := real_inner_comm _ _
      rw [h1, h2]
      exact h.symm
    calc Tinv (T x) = (Tinv (T x) - A) + A := by abel
      _ = (x - A) + A := by rw [hsub]
      _ = x := by abel
  have hT_right : ∀ y : Plane, T (Tinv y) = y := fun y => by
    have hye : inner ℝ (lin y) e = y 0 := by
      have h1 : inner ℝ ((y 0) • e) e = y 0 := by
        rw [real_inner_smul_left, he_inner]; ring
      have h2 : inner ℝ ((y 1) • f) e = 0 := by
        rw [real_inner_smul_left, hfe]; ring
      change inner ℝ ((y 0) • e + (y 1) • f) e = y 0
      rw [inner_add_left, h1, h2, add_zero]
    have hyf : inner ℝ (lin y) f = y 1 := by
      have h1 : inner ℝ ((y 0) • e) f = 0 := by
        rw [real_inner_smul_left, hef]; ring
      have h2 : inner ℝ ((y 1) • f) f = y 1 := by
        rw [real_inner_smul_left, hf_inner]; ring
      change inner ℝ ((y 0) • e + (y 1) • f) f = y 1
      rw [inner_add_left, h1, h2, zero_add]
    ext i; fin_cases i
    · change inner ℝ ((A + lin y) - A) e = y 0
      rw [add_sub_cancel_left]; exact hye
    · change inner ℝ ((A + lin y) - A) f = y 1
      rw [add_sub_cancel_left]; exact hyf
  have hTinv_dist : ∀ y₁ y₂ : Plane, dist (Tinv y₁) (Tinv y₂) = dist y₁ y₂ := fun y₁ y₂ => by
    rw [dist_eq_norm, dist_eq_norm, hTinv_sub, hlin_norm]
  have hT_dist : ∀ x₁ x₂ : Plane, dist (T x₁) (T x₂) = dist x₁ x₂ := fun x₁ x₂ => by
    rw [← hTinv_dist (T x₁) (T x₂), hT_left, hT_left]
  have hTA : T A = 0 := by ext i; fin_cases i <;> simp [T]
  have hTB : T B = WithLp.toLp 2 ![d, 0] := by
    have hBA : B - A = d • e := by
      dsimp [e]; rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
    ext i; fin_cases i
    · change inner ℝ (B - A) e = d
      rw [hBA, real_inner_smul_left, he_inner]; ring
    · change inner ℝ (B - A) f = 0
      rw [hBA, real_inner_smul_left, hef, mul_zero]
  let p : ι → Plane := fun i => T (q i)
  have hTinv_cont : Continuous Tinv := by
    dsimp [Tinv, lin]
    exact continuous_const.add
      ((((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).smul continuous_const).add
       (((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)).smul continuous_const))
  have hlf' : LocallyFinite (fun i => Metric.closedBall (p i) 1) := by
    intro y
    obtain ⟨U, hU, hfin⟩ := hlf (Tinv y)
    refine ⟨Tinv ⁻¹' U, hTinv_cont.continuousAt.preimage_mem_nhds hU, ?_⟩
    refine hfin.subset fun i hi => ?_
    obtain ⟨z, hz1, hz2⟩ := hi
    refine ⟨Tinv z, ?_, hz2⟩
    rw [Metric.mem_closedBall] at hz1 ⊢
    rwa [← hTinv_dist z (p i), hT_left] at hz1
  have hcov' : ∀ y : Plane, ∃ i : ι, y ∈ Metric.closedBall (p i) 1 := fun y => by
    obtain ⟨i, hi⟩ := hcov (Tinv y)
    refine ⟨i, ?_⟩
    rw [Metric.mem_closedBall] at hi ⊢
    rwa [← hT_dist (Tinv y) (q i), hT_right] at hi
  let u' : Plane → ℝ := fun y => u (Tinv y)
  have htwice_back : ∀ z : Plane, twice p z → twice q (Tinv z) := fun z hz => by
    obtain ⟨i, j, hij, hi, hj⟩ := hz
    refine ⟨i, j, fun h => hij (by simp [h]), ?_, ?_⟩
    · rw [Metric.mem_closedBall] at hi ⊢
      have : dist (Tinv z) (q i) = dist z (p i) := by
        rw [← hT_dist (Tinv z) (q i), hT_right]
      linarith
    · rw [Metric.mem_closedBall] at hj ⊢
      have : dist (Tinv z) (q j) = dist z (p j) := by
        rw [← hT_dist (Tinv z) (q j), hT_right]
      linarith
  have h0_eq : Tinv 0 = A := by dsimp only [Tinv]; rw [hlin_zero, add_zero]
  have hd_eq : Tinv (WithLp.toLp 2 ![d, 0]) = B := by rw [← hTB, hT_left]
  have hu'_coarse_A : CoarseBound p u' 0 C_coarse := fun z hz => by
    have h := hu_coarse_A (Tinv z) (htwice_back z hz)
    rwa [← h0_eq, hTinv_dist] at h
  have hu'_coarse_B : CoarseBound p u' (WithLp.toLp 2 ![d, 0]) C_coarse := fun z hz => by
    have h := hu_coarse_B (Tinv z) (htwice_back z hz)
    rwa [← hd_eq, hTinv_dist] at h
  have hmem_sites : ∀ s ∈ sites p, Tinv s ∈ sites q := fun s hs => by
    obtain ⟨i, rfl⟩ := hs; exact ⟨i, (hT_left (q i)).symm⟩
  have hcell_map : ∀ s x : Plane, x ∈ voronoiCell (sites p) s ↔ Tinv x ∈ voronoiCell (sites q) (Tinv s) := by
    intro s x
    constructor
    · intro hx t ht
      obtain ⟨i, rfl⟩ := ht
      have h := hx (p i) ⟨i, rfl⟩
      calc dist (Tinv x) (Tinv s) = dist x s := hTinv_dist x s
        _ ≤ dist x (p i) := h
        _ = dist (Tinv x) (Tinv (p i)) := (hTinv_dist x (p i)).symm
        _ = dist (Tinv x) (q i) := by rw [show Tinv (p i) = q i from hT_left (q i)]
    · intro hx t ht
      obtain ⟨i, rfl⟩ := ht
      have h := hx (q i) ⟨i, rfl⟩
      calc dist x s = dist (Tinv x) (Tinv s) := (hTinv_dist x s).symm
        _ ≤ dist (Tinv x) (q i) := h
        _ = dist (Tinv x) (Tinv (p i)) := by rw [show Tinv (p i) = q i from hT_left (q i)]
        _ = dist x (p i) := hTinv_dist x (p i)
  have hTinv_comb : ∀ (α β : ℝ) (a b : Plane), α + β = 1 →
      Tinv (α • a + β • b) = α • Tinv a + β • Tinv b := fun α β a b hαβ => by
    dsimp only [Tinv]
    rw [hlin_add, hlin_smul, hlin_smul]
    calc A + (α • lin a + β • lin b)
        = (α + β) • A + (α • lin a + β • lin b) := by rw [hαβ, one_smul]
      _ = α • A + β • A + α • lin a + β • lin b := by rw [add_smul]; abel
      _ = (α • A + α • lin a) + (β • A + β • lin b) := by abel
      _ = α • (A + lin a) + β • (A + lin b) := by rw [← smul_add, ← smul_add]
  have hTinv_seg : ∀ a b : Plane, Tinv '' segment ℝ a b = segment ℝ (Tinv a) (Tinv b) := by
    intro a b
    ext z; constructor
    · rintro ⟨w, ⟨α, β, hα, hβ, hαβ, rfl⟩, rfl⟩
      exact ⟨α, β, hα, hβ, hαβ, (hTinv_comb α β a b hαβ).symm⟩
    · rintro ⟨α, β, hα, hβ, hαβ, rfl⟩
      exact ⟨α • a + β • b, ⟨α, β, hα, hβ, hαβ, rfl⟩, hTinv_comb α β a b hαβ⟩
  have hu'_edge : EdgeLip1 p u' := by
    intro e' t₁ t₂ ht₁ ht₁₂ ht₂
    have hcell_eq : voronoiCell (sites q) (Tinv e'.pSite) ∩ voronoiCell (sites q) (Tinv e'.qSite) =
        segment ℝ (Tinv e'.cMinus) (Tinv e'.cPlus) := by
      rw [← hTinv_seg]
      ext z; constructor
      · rintro ⟨hp, hq⟩
        refine ⟨T z, ?_, hT_left z⟩
        have hmem : T z ∈ voronoiCell (sites p) e'.pSite ∩ voronoiCell (sites p) e'.qSite :=
          ⟨(hcell_map e'.pSite (T z)).mpr (by rwa [hT_left]),
           (hcell_map e'.qSite (T z)).mpr (by rwa [hT_left])⟩
        rwa [e'.cell_inter_eq] at hmem
      · rintro ⟨w, hw, rfl⟩
        rw [← e'.cell_inter_eq] at hw
        exact ⟨(hcell_map _ _).mp hw.1, (hcell_map _ _).mp hw.2⟩
    let τ_q : Plane := (dist (Tinv e'.cMinus) (Tinv e'.cPlus))⁻¹ • (Tinv e'.cPlus - Tinv e'.cMinus)
    have hτ_unit : ‖τ_q‖ = 1 := by
      have hdpos : 0 < dist (Tinv e'.cMinus) (Tinv e'.cPlus) := by
        rw [hTinv_dist]; exact dist_pos.mpr e'.hc_ne
      simp only [τ_q, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hdpos),
        ← dist_eq_norm, dist_comm]
      exact inv_mul_cancel₀ hdpos.ne'
    have hτ_ne : τ_q ≠ 0 := fun h => by rw [h, norm_zero] at hτ_unit; norm_num at hτ_unit
    have hτ_cases : CanonTauOriented τ_q ∨ CanonTauOriented (-τ_q) := by
      unfold CanonTauOriented
      by_cases hx : 0 < τ_q 0
      · left; exact Or.inl hx
      · by_cases hx0 : τ_q 0 = 0
        · by_cases hy : 0 < τ_q 1
          · left; exact Or.inr ⟨hx0, hy⟩
          · right; refine Or.inr ⟨by simp [hx0], ?_⟩
            have hy0 : τ_q 1 ≠ 0 := fun h => hτ_ne (by ext i; fin_cases i <;> simp [hx0, h])
            simp; linarith [lt_of_le_of_ne (le_of_not_gt hy) hy0]
        · right; left; simp; linarith [lt_of_le_of_ne (le_of_not_gt hx) hx0]
    have hτ_eq_lin : τ_q = lin e'.tau := by
      dsimp only [τ_q, VoronoiEdge.tau, VoronoiEdge.ell]
      rw [hTinv_dist, hTinv_sub, hlin_smul]
    have he_norm_eq : (dist (Tinv e'.pSite) (Tinv e'.qSite))⁻¹ • (Tinv e'.qSite - Tinv e'.pSite) = rot90 τ_q := by
      rw [hτ_eq_lin, ← hlin_rot90, hTinv_dist, hTinv_sub, ← hlin_smul]
      congr 1
      simpa only [VoronoiEdge.tau, VoronoiEdge.ell] using e'.normal_eq
    have hTinv_inj : Function.Injective Tinv := Function.LeftInverse.injective hT_right
    rcases hτ_cases with hpos | hneg
    · let e_q : VoronoiEdge (sites q) := {
        pSite := Tinv e'.pSite
        qSite := Tinv e'.qSite
        cMinus := Tinv e'.cMinus
        cPlus := Tinv e'.cPlus
        hpS := hmem_sites _ e'.hpS
        hqS := hmem_sites _ e'.hqS
        hpq := fun h => e'.hpq (hTinv_inj h)
        hc_ne := fun h => e'.hc_ne (hTinv_inj h)
        cell_inter_eq := hcell_eq
        tau_oriented := hpos
        normal_eq := he_norm_eq
      }
      have hpt : ∀ t : ℝ, Tinv (edgePt e' t) = edgePt e_q t := fun t => by
        unfold edgePt
        rw [hTinv_add_smul, ← hτ_eq_lin]
        rfl
      have heq_ell : e_q.ell = e'.ell := by simp [VoronoiEdge.ell, e_q, hTinv_dist]
      simpa [deltaU, u', hpt] using hu_edge e_q ht₁ ht₁₂ (by rwa [heq_ell])
    · let e_q : VoronoiEdge (sites q) := {
        pSite := Tinv e'.qSite
        qSite := Tinv e'.pSite
        cMinus := Tinv e'.cPlus
        cPlus := Tinv e'.cMinus
        hpS := hmem_sites _ e'.hqS
        hqS := hmem_sites _ e'.hpS
        hpq := fun h => e'.hpq (hTinv_inj h).symm
        hc_ne := fun h => e'.hc_ne (hTinv_inj h).symm
        cell_inter_eq := by rw [Set.inter_comm, hcell_eq, segment_symm]
        tau_oriented := by
          have : (dist (Tinv e'.cPlus) (Tinv e'.cMinus))⁻¹ • (Tinv e'.cMinus - Tinv e'.cPlus) = -τ_q := by
            dsimp [τ_q]; rw [dist_comm, ← smul_neg, neg_sub]
          rwa [this]
        normal_eq := by
          have h1 : (dist (Tinv e'.qSite) (Tinv e'.pSite))⁻¹ • (Tinv e'.pSite - Tinv e'.qSite) =
              -((dist (Tinv e'.pSite) (Tinv e'.qSite))⁻¹ • (Tinv e'.qSite - Tinv e'.pSite)) := by
            rw [dist_comm, ← smul_neg, neg_sub]
          have h2 : (dist (Tinv e'.cPlus) (Tinv e'.cMinus))⁻¹ • (Tinv e'.cMinus - Tinv e'.cPlus) = -τ_q := by
            dsimp [τ_q]; rw [dist_comm, ← smul_neg, neg_sub]
          rw [h1, h2, he_norm_eq]
          ext i; fin_cases i <;> simp [rot90]
      }
      have heq_ell : e_q.ell = e'.ell := by simp [VoronoiEdge.ell, e_q, dist_comm, hTinv_dist]
      have hpt : ∀ t : ℝ, Tinv (edgePt e' t) = edgePt e_q (e'.ell - t) := fun t => by
        have hτ : e_q.tau = -lin e'.tau := by
          unfold VoronoiEdge.tau
          have : (dist (Tinv e'.cPlus) (Tinv e'.cMinus))⁻¹ • (Tinv e'.cMinus - Tinv e'.cPlus) = -τ_q := by
            dsimp [τ_q]; rw [dist_comm, ← smul_neg, neg_sub]
          change (dist (Tinv e'.cPlus) (Tinv e'.cMinus))⁻¹ • (Tinv e'.cMinus - Tinv e'.cPlus) = -lin e'.tau
          rw [this, hτ_eq_lin]
        have hcp : Tinv e'.cPlus = Tinv e'.cMinus + e'.ell • lin e'.tau := by
          have h1 : e'.cPlus - e'.cMinus = e'.ell • e'.tau := by
            unfold VoronoiEdge.tau
            change e'.cPlus - e'.cMinus = e'.ell • (e'.ell⁻¹ • (e'.cPlus - e'.cMinus))
            rw [smul_smul, mul_inv_cancel₀ e'.ell_pos.ne', one_smul]
          have h2 : Tinv e'.cPlus - Tinv e'.cMinus = e'.ell • lin e'.tau := by
            rw [hTinv_sub, h1, hlin_smul]
          calc Tinv e'.cPlus = (Tinv e'.cPlus - Tinv e'.cMinus) + Tinv e'.cMinus := by abel
            _ = e'.ell • lin e'.tau + Tinv e'.cMinus := by rw [h2]
            _ = Tinv e'.cMinus + e'.ell • lin e'.tau := by abel
        unfold edgePt
        rw [hTinv_add_smul, hτ]
        change Tinv e'.cMinus + t • lin e'.tau = Tinv e'.cPlus + (e'.ell - t) • (-lin e'.tau)
        rw [hcp, smul_neg, sub_smul]
        abel
      have h := hu_edge e_q (t₁ := e'.ell - t₂) (t₂ := e'.ell - t₁)
        (by linarith) (by linarith) (by rw [heq_ell]; linarith)
      have hswap : deltaU u' e' t₁ t₂ = -deltaU u e_q (e'.ell - t₂) (e'.ell - t₁) := by
        simp only [deltaU, u', hpt]; ring
      rw [hswap, abs_neg]
      calc |deltaU u e_q (e'.ell - t₂) (e'.ell - t₁)|
          ≤ (e'.ell - t₁) - (e'.ell - t₂) := h
        _ = t₂ - t₁ := by ring
  have hu'_safe : SafeSquareLip1 p β u' := by
    intro o e₁ e₂ hf r hr hβr hsub
    let e₁' : Plane := lin e₁
    let e₂' : Plane := lin e₂
    have hf' : IsOrthoFrame e₁' e₂' :=
      ⟨by rw [hlin_norm, hf.norm_e₁], by rw [hlin_norm, hf.norm_e₂], by rw [hlin_inner, hf.orth]⟩
    have hTinv_frame : ∀ s t : ℝ, Tinv (framePt o e₁ e₂ s t) = framePt (Tinv o) e₁' e₂' s t :=
      fun s t => by
        unfold framePt
        dsimp only [Tinv, e₁', e₂']
        rw [hlin_add, hlin_add, hlin_smul, hlin_smul]
        abel
    have hmap : ∀ z ∈ rotSquare o e₁ e₂ (8 * r), Tinv z ∈ rotSquare (Tinv o) e₁' e₂' (8 * r) := by
      rintro z ⟨s, t, hs, ht, rfl⟩
      exact ⟨s, t, hs, ht, hTinv_frame s t⟩
    have hsub' : ∀ z' ∈ rotSquare (Tinv o) e₁' e₂' (8 * r), twiceShrunk q β z' := by
      rintro z' ⟨s, t, hs, ht, rfl⟩
      rw [← hTinv_frame s t]
      obtain ⟨i, j, hij, hi, hj⟩ := hsub _ ⟨s, t, hs, ht, rfl⟩
      refine ⟨i, j, fun h => hij (congrArg T h), ?_, ?_⟩
      · rw [Metric.mem_closedBall] at hi ⊢
        have : dist (Tinv (framePt o e₁ e₂ s t)) (q i) = dist (framePt o e₁ e₂ s t) (p i) := by
          rw [← hT_dist (Tinv _) (q i), hT_right]
        linarith
      · rw [Metric.mem_closedBall] at hj ⊢
        have : dist (Tinv (framePt o e₁ e₂ s t)) (q j) = dist (framePt o e₁ e₂ s t) (p j) := by
          rw [← hT_dist (Tinv _) (q j), hT_right]
        linarith
    have hlip_q := hu_safe (Tinv o) e₁' e₂' hf' r hr hβr hsub'
    intro x hx y hy
    have h := hlip_q (hmap x hx) (hmap y hy)
    rw [edist_dist, edist_dist, hTinv_dist] at h
    simpa [u', edist_dist] using h
  have hmain := countableStage1_normalized_estimate p hlf' hcov' hβ_nn hβ_le hC_coarse hAB
    u' hu'_edge hu'_safe hu'_coarse_A hu'_coarse_B
  change u' (WithLp.toLp 2 ![d, 0]) - u' 0 ≤ Real.sqrt 2 * d + C_0 + C_beta * β * (d + 1) at hmain
  rw [show u' (WithLp.toLp 2 ![d, 0]) = u B by dsimp [u']; rw [hd_eq],
      show u' 0 = u A by dsimp [u']; rw [h0_eq]] at hmain
  exact hmain

end FejesToth.CountableStage1Transfer
