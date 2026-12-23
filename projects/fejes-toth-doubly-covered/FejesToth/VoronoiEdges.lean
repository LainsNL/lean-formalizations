module

public import FejesToth.EdgeTypes
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# FejesToth.VoronoiEdges

Real Voronoi/Delaunay edges constructed from a locally finite unit-disk cover
`p : ι → Plane`:
1. Characterization and trichotomy (empty / singleton / positive-length segment)
   of `voronoiCell (sites p) s ∩ voronoiCell (sites p) t` for distinct sites `s ≠ t`,
   together with canonical `VoronoiEdge` construction and uniqueness.
2. Interior characterization (`nearestSites ... y = {e.pSite, e.qSite}` for
   `y ∈ e.voronoiOpenSeg`), vertex degree bound (`3 ≤ (nearestSites ... c_±).card`),
   and pairwise disjointness of distinct relative interiors.
3. Finite, duplicate-free, complete window enumeration `edgesTouchingBall` of all
   real Voronoi edges whose primal or dual segment meets `Metric.closedBall z L`.
-/

namespace FejesToth

universe u

/-! ### Section 1: 2D Orthonormal Decomposition and Bisector Geometry -/

/-- Any vector in `Plane` decomposes in the orthonormal basis `{u, rot90 u}`. -/
lemma plane_orthonormal_decomp {u : Plane} (hu : ‖u‖ = 1) (v : Plane) :
    v = inner ℝ u v • u + inner ℝ (rot90 u) v • rot90 u := by
  have h01 : inner ℝ u (rot90 u) = 0 := inner_rot90_self u
  have hu2 : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_eq u
    rw [hu] at this
    have hsq : (1 : ℝ) ^ 2 = (Real.sqrt (∑ i : Fin 2, ‖u i‖ ^ 2)) ^ 2 := by rw [← this]
    rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))] at hsq
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at hsq
    linarith
  ext i
  fin_cases i
  · simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct, rot90]
    linear_combination -v.ofLp 0 * hu2
  · simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct, rot90]
    linear_combination -v.ofLp 1 * hu2

/-- Any vector orthogonal to a unit vector `u` is a scalar multiple of `rot90 u`. -/
lemma eq_smul_rot90_of_inner_eq_zero {u v : Plane} (hu : ‖u‖ = 1) (h : inner ℝ u v = 0) :
    v = inner ℝ (rot90 u) v • rot90 u := by
  have hd := plane_orthonormal_decomp hu v
  rw [h, zero_smul, zero_add] at hd
  exact hd

/-- If two distinct sites `s, t` satisfy `‖t - s‖⁻¹ • (t - s)` orthogonal to a unit
vector `τ`, then `(dist s t)⁻¹ • (t - s) = rot90 τ` or `(dist t s)⁻¹ • (s - t) = rot90 τ`. -/
lemma unit_dir_eq_rot90_or_neg {s t τ : Plane}
    (hst : s ≠ t) (hτ : ‖τ‖ = 1) (horth : inner ℝ τ (t - s) = 0) :
    (dist s t)⁻¹ • (t - s) = rot90 τ ∨ (dist t s)⁻¹ • (s - t) = rot90 τ := by
  have hd := eq_smul_rot90_of_inner_eq_zero hτ horth
  set c : ℝ := inner ℝ (rot90 τ) (t - s)
  have hnorm_ts : ‖t - s‖ = |c| := by
    rw [hd, norm_smul, Real.norm_eq_abs, norm_rot90, hτ, mul_one]
  have hdist : dist s t = |c| := by
    rw [dist_comm, dist_eq_norm, hnorm_ts]
  have hdist_pos : 0 < dist s t := dist_pos.mpr hst
  have hc_ne : c ≠ 0 := by
    intro hc0; rw [hc0, abs_zero] at hdist; linarith
  rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
  · right
    rw [dist_comm, hdist, abs_of_neg hc_neg]
    have hst_sub : s - t = -(t - s) := by abel
    rw [hst_sub, hd, ← neg_smul, smul_smul]
    rw [inv_mul_cancel₀ (by linarith : -c ≠ 0), one_smul]
  · left
    rw [hdist, abs_of_pos hc_pos, hd, smul_smul]
    rw [inv_mul_cancel₀ (ne_of_gt hc_pos), one_smul]

/-- Closedness of a single Voronoi cell. -/
lemma voronoiCell_isClosed (S : Set Plane) (s : Plane) :
    IsClosed (voronoiCell S s) := by
  have h : voronoiCell S s = ⋂ q ∈ S, { z : Plane | dist z s ≤ dist z q } := by
    ext z; simp [voronoiCell]
  rw [h]
  exact isClosed_biInter fun q _ =>
    isClosed_le (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)

/-- Convexity of the intersection of two Voronoi cells. -/
lemma voronoiCell_inter_convex (S : Set Plane) (s t : Plane) :
    Convex ℝ (voronoiCell S s ∩ voronoiCell S t) :=
  (voronoiCell_convex S s).inter (voronoiCell_convex S t)

/-- Closedness of the intersection of two Voronoi cells. -/
lemma voronoiCell_inter_isClosed (S : Set Plane) (s t : Plane) :
    IsClosed (voronoiCell S s ∩ voronoiCell S t) :=
  (voronoiCell_isClosed S s).inter (voronoiCell_isClosed S t)

/-- Compactness of the intersection of two Voronoi cells under a unit-disk covering. -/
theorem voronoiCell_inter_isCompact {ι : Type u} (p : ι → Plane)
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (s t : Plane) :
    IsCompact (voronoiCell (sites p) s ∩ voronoiCell (sites p) t) :=
  (isCompact_closedBall s 1).of_isClosed_subset
    (voronoiCell_inter_isClosed (sites p) s t)
    (Set.inter_subset_left.trans (voronoiCell_subset_closedBall p s hcov))

/-- Every point of `voronoiCell S s ∩ voronoiCell S t` (for `s, t ∈ S`) lies on the
perpendicular bisector of `s` and `t`. -/
theorem voronoiCell_inter_subset_bisector {S : Set Plane} {s t : Plane}
    (hs : s ∈ S) (ht : t ∈ S) {z : Plane}
    (hz : z ∈ voronoiCell S s ∩ voronoiCell S t) :
    dist z s = dist z t ∧
      inner ℝ (t - s) (z - ((1 : ℝ) / 2) • (s + t)) = 0 := by
  have heq : dist z s = dist z t := le_antisymm (hz.1 t ht) (hz.2 s hs)
  refine ⟨heq, ?_⟩
  have h1 : inner ℝ (t - s) z ≤ (‖t‖ ^ 2 - ‖s‖ ^ 2) / 2 :=
    (dist_le_iff_inner_le z s t).mp (hz.1 t ht)
  have h2 : inner ℝ (s - t) z ≤ (‖s‖ ^ 2 - ‖t‖ ^ 2) / 2 :=
    (dist_le_iff_inner_le z t s).mp (hz.2 s hs)
  have hneg : inner ℝ (s - t) z = -inner ℝ (t - s) z := by
    rw [show s - t = -(t - s) by abel, inner_neg_left]
  have hinner_z : inner ℝ (t - s) z = (‖t‖ ^ 2 - ‖s‖ ^ 2) / 2 := by linarith
  have hmid : inner ℝ (t - s) (((1 : ℝ) / 2) • (s + t)) = (‖t‖ ^ 2 - ‖s‖ ^ 2) / 2 := by
    rw [inner_smul_right, inner_add_right, inner_sub_left, inner_sub_left,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm t s]
    ring
  rw [inner_sub_right, hinner_z, hmid, sub_self]

/-- Helper: every point on the perpendicular bisector of `s, t` equals `m + u • τ`,
where `m = (s + t)/2` and `τ = -rot90 ((dist s t)⁻¹ • (t - s))`. -/
private lemma bisector_param {s t z : Plane} (hst : s ≠ t)
    (horth : inner ℝ (t - s) (z - ((1 : ℝ) / 2) • (s + t)) = 0) :
    let m : Plane := ((1 : ℝ) / 2) • (s + t)
    let n : Plane := (dist s t)⁻¹ • (t - s)
    let τ : Plane := -rot90 n
    z = m + inner ℝ τ (z - m) • τ := by
  intro m n τ
  have hd_pos : 0 < dist s t := dist_pos.mpr hst
  have hn_norm : ‖n‖ = 1 := by
    dsimp only [n]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd_pos, dist_comm s t, dist_eq_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hst.symm))
  have hnz : inner ℝ n (z - m) = 0 := by
    dsimp only [n]
    rw [real_inner_smul_left, horth, mul_zero]
  have hd := eq_smul_rot90_of_inner_eq_zero hn_norm hnz
  have hrot : inner ℝ (rot90 n) (z - m) • rot90 n = inner ℝ τ (z - m) • τ := by
    simp only [τ, inner_neg_left, neg_smul, smul_neg, neg_neg]
  rw [hrot] at hd
  calc z = m + (z - m) := by abel
    _ = m + inner ℝ τ (z - m) • τ := by conv_lhs => rw [hd]

/-- Trichotomy for the intersection of two distinct Voronoi cells:
it is empty, a singleton, or a nondegenerate closed line segment `[c₁, c₂]`. -/
theorem voronoiCell_inter_trichotomy {ι : Type u} (p : ι → Plane)
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {s t : Plane} (hs : s ∈ sites p) (ht : t ∈ sites p) (hst : s ≠ t) :
    voronoiCell (sites p) s ∩ voronoiCell (sites p) t = ∅ ∨
    (∃ c : Plane, voronoiCell (sites p) s ∩ voronoiCell (sites p) t = {c}) ∨
    (∃ c₁ c₂ : Plane, c₁ ≠ c₂ ∧
      voronoiCell (sites p) s ∩ voronoiCell (sites p) t = segment ℝ c₁ c₂) := by
  let K : Set Plane := voronoiCell (sites p) s ∩ voronoiCell (sites p) t
  by_cases hK : K.Nonempty
  · right
    let m : Plane := ((1 : ℝ) / 2) • (s + t)
    let n : Plane := (dist s t)⁻¹ • (t - s)
    let τ : Plane := -rot90 n
    let f : Plane → ℝ := fun z => inner ℝ τ (z - m)
    let T : Set ℝ := f '' K
    have hf_cont : Continuous f :=
      continuous_const.inner (continuous_id.sub continuous_const)
    have hK_comp : IsCompact K := voronoiCell_inter_isCompact p hcov s t
    have hK_conv : Convex ℝ K := voronoiCell_inter_convex (sites p) s t
    have hT_comp : IsCompact T := hK_comp.image hf_cont
    have hT_ne : T.Nonempty := hK.image f
    have hT_conv : Convex ℝ T := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
      refine ⟨a • x + b • y, hK_conv hx hy ha hb hab, ?_⟩
      change inner ℝ τ (a • x + b • y - m) =
        a * inner ℝ τ (x - m) + b * inner ℝ τ (y - m)
      have hsub : a • x + b • y - m = a • (x - m) + b • (y - m) := by
        have hm : m = (a + b) • m := by rw [hab, one_smul]
        conv_lhs => rw [hm, add_smul]
        simp only [smul_sub]; abel
      rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    obtain ⟨u₁, hu₁_mem, hu₁_min⟩ := hT_comp.exists_isLeast hT_ne
    obtain ⟨u₂, hu₂_mem, hu₂_max⟩ := hT_comp.exists_isGreatest hT_ne
    have hT_eq : T = Set.Icc u₁ u₂ := by
      apply Set.Subset.antisymm
      · intro u hu; exact ⟨hu₁_min hu, hu₂_max hu⟩
      · intro u ⟨h1, h2⟩
        have hconv_Icc : segment ℝ u₁ u₂ ⊆ T := hT_conv.segment_subset hu₁_mem hu₂_mem
        rw [segment_eq_Icc (le_trans h1 h2)] at hconv_Icc
        exact hconv_Icc ⟨h1, h2⟩
    have hτ_norm : ‖τ‖ = 1 := by
      have hd_pos : 0 < dist s t := dist_pos.mpr hst
      dsimp only [τ, n]
      rw [norm_neg, norm_rot90, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hd_pos, dist_comm s t, dist_eq_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hst.symm))
    have hτ_ne : τ ≠ 0 := by intro h0; rw [h0, norm_zero] at hτ_norm; norm_num at hτ_norm
    let c₁ : Plane := m + u₁ • τ
    let c₂ : Plane := m + u₂ • τ
    have hK_eq_seg : K = segment ℝ c₁ c₂ := by
      apply Set.Subset.antisymm
      · intro z hz
        have hbz : inner ℝ (t - s) (z - m) = 0 :=
          (voronoiCell_inter_subset_bisector hs ht hz).2
        have hzp : z = m + f z • τ := bisector_param hst hbz
        have hfz : f z ∈ Set.Icc u₁ u₂ := by
          rw [← hT_eq]; exact ⟨z, hz, rfl⟩
        rw [hzp]
        have hu_mem : f z ∈ segment ℝ u₁ u₂ := by
          rw [segment_eq_Icc (le_trans hfz.1 hfz.2)]; exact hfz
        obtain ⟨a, b, ha, hb, hab, hfzeq⟩ := hu_mem
        rw [← hfzeq]
        refine ⟨a, b, ha, hb, hab, ?_⟩
        simp only [c₁, c₂, smul_add, smul_smul, add_smul, smul_eq_mul]
        have hm : a • m + b • m = m := by rw [← add_smul, hab, one_smul]
        calc a • m + (a * u₁) • τ + (b • m + (b * u₂) • τ)
            = (a • m + b • m) + ((a * u₁) • τ + (b * u₂) • τ) := by abel
          _ = m + ((a * u₁) • τ + (b * u₂) • τ) := by rw [hm]
      · have hc₁_K : c₁ ∈ K := by
          obtain ⟨z₁, hz₁, hfz₁⟩ := hu₁_mem
          have hbz := (voronoiCell_inter_subset_bisector hs ht hz₁).2
          have hzp : z₁ = m + f z₁ • τ := bisector_param hst hbz
          have : c₁ = z₁ := by simpa [c₁, hfz₁] using hzp.symm
          rwa [this]
        have hc₂_K : c₂ ∈ K := by
          obtain ⟨z₂, hz₂, hfz₂⟩ := hu₂_mem
          have hbz := (voronoiCell_inter_subset_bisector hs ht hz₂).2
          have hzp : z₂ = m + f z₂ • τ := bisector_param hst hbz
          have : c₂ = z₂ := by simpa [c₂, hfz₂] using hzp.symm
          rwa [this]
        exact hK_conv.segment_subset hc₁_K hc₂_K
    by_cases hu_eq : u₁ = u₂
    · left
      refine ⟨c₁, ?_⟩
      change K = {c₁}
      rw [hK_eq_seg]
      have : c₁ = c₂ := by simp [c₁, c₂, hu_eq]
      rw [← this, segment_same]
    · right
      have hc_ne : c₁ ≠ c₂ := by
        intro heq
        have : (u₁ - u₂) • τ = 0 := by
          have : (m + u₁ • τ) - (m + u₂ • τ) = 0 := sub_eq_zero.mpr heq
          simpa [sub_smul] using this
        rcases smul_eq_zero.mp this with hsub | h0
        · exact hu_eq (sub_eq_zero.mp hsub)
        · exact hτ_ne h0
      exact ⟨c₁, c₂, hc_ne, hK_eq_seg⟩
  · left
    exact Set.not_nonempty_iff_eq_empty.mp hK

/-- Construct the canonical `VoronoiEdge` when `V_s ∩ V_t = segment ℝ c₁ c₂` with `c₁ ≠ c₂`. -/
noncomputable def mkCanonicalVoronoiEdge {S : Set Plane}
    {s t c₁ c₂ : Plane} (hs : s ∈ S) (ht : t ∈ S) (hst : s ≠ t) (hc : c₁ ≠ c₂)
    (hseg : voronoiCell S s ∩ voronoiCell S t = segment ℝ c₁ c₂) :
    { e : VoronoiEdge S //
      ({e.pSite, e.qSite} : Set Plane) = {s, t} ∧
      e.voronoiSeg = segment ℝ c₁ c₂ } := by
  let τ₀ : Plane := (dist c₁ c₂)⁻¹ • (c₂ - c₁)
  have hτ₀_norm : ‖τ₀‖ = 1 := by
    dsimp only [τ₀]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (dist_pos.mpr hc),
      dist_comm c₁ c₂, dist_eq_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hc.symm))
  have hτ₀_ne : τ₀ ≠ 0 := by intro h; rw [h, norm_zero] at hτ₀_norm; norm_num at hτ₀_norm
  -- First orient the segment endpoints so `CanonTauOriented τ`.
  have hstep1 : ∃ cMinus cPlus : Plane,
      cMinus ≠ cPlus ∧
      voronoiCell S s ∩ voronoiCell S t = segment ℝ cMinus cPlus ∧
      CanonTauOriented ((dist cMinus cPlus)⁻¹ • (cPlus - cMinus)) := by
    rcases canonTauOriented_or_neg hτ₀_ne with hpos | hneg
    · exact ⟨c₁, c₂, hc, hseg, hpos⟩
    · refine ⟨c₂, c₁, hc.symm, by rw [segment_symm]; exact hseg, ?_⟩
      have hneg_eq : (dist c₂ c₁)⁻¹ • (c₁ - c₂) = -τ₀ := by
        simp only [τ₀, dist_comm c₂ c₁, show c₁ - c₂ = -(c₂ - c₁) by abel, smul_neg]
      rwa [hneg_eq]
  let cMinus := Classical.choose hstep1
  let cPlus := Classical.choose (Classical.choose_spec hstep1)
  have hc_spec := Classical.choose_spec (Classical.choose_spec hstep1)
  have hc_ne : cMinus ≠ cPlus := hc_spec.1
  have hseg' : voronoiCell S s ∩ voronoiCell S t = segment ℝ cMinus cPlus := hc_spec.2.1
  have htau_or : CanonTauOriented ((dist cMinus cPlus)⁻¹ • (cPlus - cMinus)) := hc_spec.2.2
  let τ : Plane := (dist cMinus cPlus)⁻¹ • (cPlus - cMinus)
  have hτ_norm : ‖τ‖ = 1 := by
    dsimp only [τ]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (dist_pos.mpr hc_ne),
      dist_comm cMinus cPlus, dist_eq_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hc_ne.symm))
  have hm_mem : cMinus ∈ voronoiCell S s ∩ voronoiCell S t := by
    rw [hseg']; exact left_mem_segment ℝ cMinus cPlus
  have hp_mem : cPlus ∈ voronoiCell S s ∩ voronoiCell S t := by
    rw [hseg']; exact right_mem_segment ℝ cMinus cPlus
  have horth_diff : inner ℝ (t - s) (cPlus - cMinus) = 0 := by
    have h1 := (voronoiCell_inter_subset_bisector hs ht hm_mem).2
    have h2 := (voronoiCell_inter_subset_bisector hs ht hp_mem).2
    have hsub : (cPlus - ((1 : ℝ) / 2) • (s + t)) - (cMinus - ((1 : ℝ) / 2) • (s + t)) =
        cPlus - cMinus := by abel
    rw [← hsub, inner_sub_right, h2, h1, sub_self]
  have horth_τ : inner ℝ τ (t - s) = 0 := by
    rw [real_inner_comm]
    simp only [τ, real_inner_smul_right, horth_diff, mul_zero]
  have hdir := unit_dir_eq_rot90_or_neg hst hτ_norm horth_τ
  by_cases hleft : (dist s t)⁻¹ • (t - s) = rot90 τ
  · refine ⟨⟨s, t, cMinus, cPlus, hs, ht, hst, hc_ne, hseg', htau_or, hleft⟩, rfl, ?_⟩
    show segment ℝ cMinus cPlus = segment ℝ c₁ c₂
    rw [← hseg', hseg]
  · have hright : (dist t s)⁻¹ • (s - t) = rot90 τ := hdir.resolve_left hleft
    refine ⟨⟨t, s, cMinus, cPlus, ht, hs, hst.symm, hc_ne,
      by rw [Set.inter_comm]; exact hseg', htau_or, hright⟩, ?_, ?_⟩
    · simp [Set.pair_comm]
    · show segment ℝ cMinus cPlus = segment ℝ c₁ c₂
      rw [← hseg', hseg]

/-- Equality of nondegenerate closed segments implies equal unordered endpoint pairs. -/
lemma segment_eq_endpoints {a b c d : Plane} (hab : a ≠ b)
    (h : segment ℝ a b = segment ℝ c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a ∈ segment ℝ c d := h ▸ left_mem_segment ℝ a b
  have hb : b ∈ segment ℝ c d := h ▸ right_mem_segment ℝ a b
  have hc : c ∈ segment ℝ a b := h.symm ▸ left_mem_segment ℝ c d
  have hd : d ∈ segment ℝ a b := h.symm ▸ right_mem_segment ℝ c d
  -- Write c and d as convex combinations of a, b
  obtain ⟨u₁, u₂, hu₁, hu₂, hu_sum, hc_eq⟩ := hc
  obtain ⟨v₁, v₂, hv₁, hv₂, hv_sum, hd_eq⟩ := hd
  obtain ⟨s₁, s₂, hs₁, hs₂, hs_sum, ha_eq⟩ := ha
  obtain ⟨t₁, t₂, ht₁, ht₂, ht_sum, hb_eq⟩ := hb
  have ba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hlin : ∀ α β : ℝ, α • a + β • b = (α + β) • a + β • (b - a) := by
    intro α β; rw [add_smul, smul_sub]; abel
  -- Express a in terms of a, b via ha_eq, hc_eq, hd_eq
  have ha_coeff : s₁ * u₂ + s₂ * v₂ = 0 := by
    have h1 : s₁ • c + s₂ • d = a + (s₁ * u₂ + s₂ * v₂) • (b - a) := by
      rw [← hc_eq, ← hd_eq, hlin u₁ u₂, hlin v₁ v₂, hu_sum, hv_sum]
      simp only [one_smul, smul_add, smul_smul]
      calc s₁ • a + (s₁ * u₂) • (b - a) + (s₂ • a + (s₂ * v₂) • (b - a))
          = (s₁ + s₂) • a + (s₁ * u₂ + s₂ * v₂) • (b - a) := by
            rw [add_smul, add_smul]; abel
        _ = a + (s₁ * u₂ + s₂ * v₂) • (b - a) := by rw [hs_sum, one_smul]
    rw [ha_eq] at h1
    have : (s₁ * u₂ + s₂ * v₂) • (b - a) = 0 := by
      have := sub_eq_zero.mpr h1.symm; simpa using this
    exact (smul_eq_zero.mp this).resolve_right ba_ne
  have hb_coeff : t₁ * u₂ + t₂ * v₂ = 1 := by
    have h1 : t₁ • c + t₂ • d = a + (t₁ * u₂ + t₂ * v₂) • (b - a) := by
      rw [← hc_eq, ← hd_eq, hlin u₁ u₂, hlin v₁ v₂, hu_sum, hv_sum]
      simp only [one_smul, smul_add, smul_smul]
      calc t₁ • a + (t₁ * u₂) • (b - a) + (t₂ • a + (t₂ * v₂) • (b - a))
          = (t₁ + t₂) • a + (t₁ * u₂ + t₂ * v₂) • (b - a) := by
            rw [add_smul, add_smul]; abel
        _ = a + (t₁ * u₂ + t₂ * v₂) • (b - a) := by rw [ht_sum, one_smul]
    rw [hb_eq] at h1
    have : (t₁ * u₂ + t₂ * v₂ - 1) • (b - a) = 0 := by
      rw [sub_smul, one_smul]
      have : b - a = (t₁ * u₂ + t₂ * v₂) • (b - a) := by
        calc b - a = (a + (t₁ * u₂ + t₂ * v₂) • (b - a)) - a := by rw [← h1]
          _ = (t₁ * u₂ + t₂ * v₂) • (b - a) := by abel
      rw [← this, sub_self]
    linarith [(smul_eq_zero.mp this).resolve_right ba_ne]
  -- Since u₂, v₂ ∈ [0, 1] and convex combinations hit 0 and 1, {u₂, v₂} = {0, 1}.
  have hcases : (u₂ = 0 ∧ v₂ = 1) ∨ (u₂ = 1 ∧ v₂ = 0) := by
    have hu₂_le : u₂ ≤ 1 := by linarith
    have hv₂_le : v₂ ≤ 1 := by linarith
    by_cases hs₁0 : s₁ = 0
    · have hs₂1 : s₂ = 1 := by linarith
      have hv0 : v₂ = 0 := by nlinarith
      right; exact ⟨by nlinarith, hv0⟩
    · have hs₁p : 0 < s₁ := lt_of_le_of_ne hs₁ (Ne.symm hs₁0)
      have hu0 : u₂ = 0 := by nlinarith
      left; exact ⟨hu0, by nlinarith⟩
  rcases hcases with ⟨hu0, hv1⟩ | ⟨hu1, hv0⟩
  · left
    have hu1' : u₁ = 1 := by linarith
    have hv0' : v₁ = 0 := by linarith
    constructor
    · rw [← hc_eq, hu1', hu0, one_smul, zero_smul, add_zero]
    · rw [← hd_eq, hv0', hv1, zero_smul, one_smul, zero_add]
  · right
    have hu0' : u₁ = 0 := by linarith
    have hv1' : v₁ = 1 := by linarith
    constructor
    · rw [← hd_eq, hv1', hv0, one_smul, zero_smul, add_zero]
    · rw [← hc_eq, hu0', hu1, zero_smul, one_smul, zero_add]

/-- Uniqueness of canonical `VoronoiEdge`: two edges with the same unordered site pair
are literally equal. -/
theorem VoronoiEdge.eq_of_unordered_pair_eq {S : Set Plane}
    {e₁ e₂ : VoronoiEdge S}
    (hp : s(e₁.pSite, e₁.qSite) = s(e₂.pSite, e₂.qSite)) :
    e₁ = e₂ := by
  have hpair : (e₁.pSite = e₂.pSite ∧ e₁.qSite = e₂.qSite) ∨
               (e₁.pSite = e₂.qSite ∧ e₁.qSite = e₂.pSite) := by
    simpa [Sym2.eq_iff] using hp
  have hseg : segment ℝ e₁.cMinus e₁.cPlus = segment ℝ e₂.cMinus e₂.cPlus := by
    rw [← e₁.cell_inter_eq, ← e₂.cell_inter_eq]
    rcases hpair with ⟨hp1, hq1⟩ | ⟨hp1, hq1⟩
    · rw [hp1, hq1]
    · rw [hp1, hq1]; exact Set.inter_comm _ _
  have hc_eq : e₁.cMinus = e₂.cMinus ∧ e₁.cPlus = e₂.cPlus := by
    rcases segment_eq_endpoints e₁.hc_ne hseg with h | ⟨h1, h2⟩
    · exact h
    · exfalso
      have hneg : (dist e₂.cMinus e₂.cPlus)⁻¹ • (e₂.cPlus - e₂.cMinus) =
          -((dist e₁.cMinus e₁.cPlus)⁻¹ • (e₁.cPlus - e₁.cMinus)) := by
        rw [h1, h2, dist_comm e₂.cPlus e₂.cMinus,
          show e₂.cMinus - e₂.cPlus = -(e₂.cPlus - e₂.cMinus) by abel, smul_neg, neg_neg]
      have htor := e₂.tau_oriented
      rw [hneg] at htor
      exact e₁.tau_oriented.not_neg htor
  have htau_eq : e₁.tau = e₂.tau := by
    simp only [VoronoiEdge.tau, VoronoiEdge.ell, hc_eq.1, hc_eq.2]
  have hnorm_eq : e₁.normal = e₂.normal := by
    simp only [VoronoiEdge.normal, htau_eq]
  have hpq_eq : e₁.pSite = e₂.pSite ∧ e₁.qSite = e₂.qSite := by
    rcases hpair with h | ⟨h1, h2⟩
    · exact h
    · exfalso
      have hneg : e₂.normal = -e₁.normal := by
        rw [e₂.normal_eq_site_dir, e₁.normal_eq_site_dir]
        simp only [VoronoiEdge.a, h1, h2, dist_comm e₂.qSite e₂.pSite,
          show e₂.pSite - e₂.qSite = -(e₂.qSite - e₂.pSite) by abel, smul_neg, neg_neg]
      have h1norm : ‖e₁.normal‖ = 1 := e₁.norm_normal
      have hzero : (2 : ℝ) • e₁.normal = 0 := by
        calc (2 : ℝ) • e₁.normal = e₁.normal + e₁.normal := two_smul ℝ e₁.normal
          _ = e₁.normal - (-e₁.normal) := by abel
          _ = e₁.normal - e₂.normal := by rw [hneg]
          _ = 0 := by rw [hnorm_eq, sub_self]
      have hn0 : e₁.normal = 0 := (smul_eq_zero.mp hzero).resolve_left (by norm_num)
      rw [hn0, norm_zero] at h1norm
      norm_num at h1norm
  cases e₁; cases e₂
  dsimp only at hc_eq hpq_eq
  obtain ⟨rfl, rfl⟩ := hc_eq
  obtain ⟨rfl, rfl⟩ := hpq_eq
  rfl

/-! ### Section 2: Relative Interiors, Vertex Degrees, and Disjointness -/

/-- Every relative interior point `y ∈ e.voronoiOpenSeg` has **exactly** two nearest
sites: `{e.pSite, e.qSite}`. -/
theorem nearestSites_eq_pair_of_mem_openSeg {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (e : VoronoiEdge (sites p)) {y : Plane} (hy : y ∈ e.voronoiOpenSeg) :
    nearestSites p hlf hcov y = {e.pSite, e.qSite} := by
  have hy_seg : y ∈ e.voronoiSeg := openSegment_subset_segment ℝ _ _ hy
  obtain ⟨hyp, hyq⟩ := e.mem_voronoiCells_of_mem_seg hy_seg
  ext r
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hr
    obtain ⟨hrS, hry⟩ := (mem_nearestSites p hlf hcov y).mp hr
    obtain ⟨a, b, ha, hb, hab, hy_eq⟩ := hy
    -- Write the half-space inequalities for r vs e.pSite
    set c : ℝ := (‖r‖ ^ 2 - ‖e.pSite‖ ^ 2) / 2
    have hm_le : inner ℝ (r - e.pSite) e.cMinus ≤ c :=
      (dist_le_iff_inner_le e.cMinus e.pSite r).mp (e.cMinus_mem_voronoiCell_p r hrS)
    have hp_le : inner ℝ (r - e.pSite) e.cPlus ≤ c :=
      (dist_le_iff_inner_le e.cPlus e.pSite r).mp (e.cPlus_mem_voronoiCell_p r hrS)
    have hy_ge : c ≤ inner ℝ (r - e.pSite) y := by
      have := (dist_le_iff_inner_le y r e.pSite).mp (hry e.pSite e.hpS)
      rw [show e.pSite - r = -(r - e.pSite) by abel, inner_neg_left] at this
      dsimp only [c]
      linarith
    have hy_lin : inner ℝ (r - e.pSite) y =
        a * inner ℝ (r - e.pSite) e.cMinus + b * inner ℝ (r - e.pSite) e.cPlus := by
      rw [← hy_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hm_eq : inner ℝ (r - e.pSite) e.cMinus = c := by
      have h1 : a * inner ℝ (r - e.pSite) e.cMinus ≤ a * c := mul_le_mul_of_nonneg_left hm_le (le_of_lt ha)
      have h2 : b * inner ℝ (r - e.pSite) e.cPlus ≤ b * c := mul_le_mul_of_nonneg_left hp_le (le_of_lt hb)
      have hsum : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      have ha_eq : a * inner ℝ (r - e.pSite) e.cMinus = a * c := by linarith
      exact mul_left_cancel₀ (ne_of_gt ha) ha_eq
    have hp_eq : inner ℝ (r - e.pSite) e.cPlus = c := by
      have h1 : a * inner ℝ (r - e.pSite) e.cMinus = a * c := by rw [hm_eq]
      have h2 : b * inner ℝ (r - e.pSite) e.cPlus ≤ b * c := mul_le_mul_of_nonneg_left hp_le (le_of_lt hb)
      have hsum : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      have hb_eq : b * inner ℝ (r - e.pSite) e.cPlus = b * c := by linarith
      exact mul_left_cancel₀ (ne_of_gt hb) hb_eq
    have hy_eq_c : inner ℝ (r - e.pSite) y = c := by
      rw [hy_lin, hm_eq, hp_eq, ← add_mul, hab, one_mul]
    have horth_diff : inner ℝ (r - e.pSite) (e.cPlus - e.cMinus) = 0 := by
      rw [inner_sub_right, hp_eq, hm_eq, sub_self]
    have horth_τ : inner ℝ e.tau (r - e.pSite) = 0 := by
      rw [real_inner_comm]
      simp only [VoronoiEdge.tau, real_inner_smul_right, horth_diff, mul_zero]
    have hdecomp : r - e.pSite = inner ℝ e.normal (r - e.pSite) • e.normal :=
      eq_smul_rot90_of_inner_eq_zero e.norm_tau horth_τ
    set μ : ℝ := inner ℝ e.normal (r - e.pSite)
    have hnorm_r_sq : ‖r‖ ^ 2 - ‖e.pSite‖ ^ 2 =
        2 * μ * inner ℝ e.normal e.pSite + μ ^ 2 := by
      have hr_eq : r = e.pSite + μ • e.normal := by
        calc r = e.pSite + (r - e.pSite) := by abel
          _ = e.pSite + μ • e.normal := by rw [hdecomp]
      rw [hr_eq, norm_add_sq_real, norm_smul, Real.norm_eq_abs, e.norm_normal, mul_one,
        sq_abs, real_inner_smul_right, real_inner_comm e.normal e.pSite]
      ring
    have hinner_n_y : inner ℝ e.normal (y - e.pSite) = e.a / 2 := by
      have h1 : inner ℝ (e.qSite - e.pSite) y ≤ (‖e.qSite‖ ^ 2 - ‖e.pSite‖ ^ 2) / 2 :=
        (dist_le_iff_inner_le y e.pSite e.qSite).mp (hyp e.qSite e.hqS)
      have h2 : inner ℝ (e.pSite - e.qSite) y ≤ (‖e.pSite‖ ^ 2 - ‖e.qSite‖ ^ 2) / 2 :=
        (dist_le_iff_inner_le y e.qSite e.pSite).mp (hyq e.pSite e.hpS)
      have hneg : inner ℝ (e.pSite - e.qSite) y = -inner ℝ (e.qSite - e.pSite) y := by
        rw [show e.pSite - e.qSite = -(e.qSite - e.pSite) by abel, inner_neg_left]
      have hy_bis : inner ℝ (e.qSite - e.pSite) y = (‖e.qSite‖ ^ 2 - ‖e.pSite‖ ^ 2) / 2 := by
        linarith
      have hqp : e.qSite - e.pSite = e.a • e.normal := e.q_sub_p
      have hq_sq : ‖e.qSite‖ ^ 2 - ‖e.pSite‖ ^ 2 =
          2 * e.a * inner ℝ e.normal e.pSite + e.a ^ 2 := by
        have hq_eq : e.qSite = e.pSite + e.a • e.normal := by
          calc e.qSite = e.pSite + (e.qSite - e.pSite) := by abel
            _ = e.pSite + e.a • e.normal := by rw [hqp]
        rw [hq_eq, norm_add_sq_real, norm_smul, Real.norm_eq_abs, e.norm_normal, mul_one,
          sq_abs, real_inner_smul_right, real_inner_comm e.normal e.pSite]
        ring
      rw [hqp, real_inner_smul_left] at hy_bis
      have hsub : inner ℝ e.normal (y - e.pSite) =
          inner ℝ e.normal y - inner ℝ e.normal e.pSite := inner_sub_right _ _ _
      have ha_pos : 0 < e.a := e.a_pos
      nlinarith
    have hμ_eq : μ * (μ - e.a) = 0 := by
      have hlhs : inner ℝ (r - e.pSite) y = μ * inner ℝ e.normal y := by
        rw [hdecomp, real_inner_smul_left]
      have hsub : inner ℝ e.normal (y - e.pSite) =
          inner ℝ e.normal y - inner ℝ e.normal e.pSite := inner_sub_right _ _ _
      rw [hlhs] at hy_eq_c
      dsimp only [c] at hy_eq_c
      rw [hnorm_r_sq] at hy_eq_c
      have hy_val : inner ℝ e.normal y = inner ℝ e.normal e.pSite + e.a / 2 := by linarith
      rw [hy_val] at hy_eq_c
      linarith
    rcases mul_eq_zero.mp hμ_eq with hμ0 | hμa
    · left
      have : r - e.pSite = 0 := by rw [hdecomp, hμ0, zero_smul]
      exact sub_eq_zero.mp this
    · right
      have hμ_val : μ = e.a := sub_eq_zero.mp hμa
      have : r - e.pSite = e.qSite - e.pSite := by
        rw [hdecomp, hμ_val, ← e.q_sub_p]
      exact sub_left_injective this
  · rintro (rfl | rfl)
    · exact (mem_nearestSites p hlf hcov y).mpr ⟨e.hpS, hyp⟩
    · exact (mem_nearestSites p hlf hcov y).mpr ⟨e.hqS, hyq⟩

/-- Helper lemma: if `segment ℝ c₀ c₁ = voronoiCell (sites p) s ∩ voronoiCell (sites p) t`
with `c₀ ≠ c₁`, then `c₀` has at least `3` nearest sites. -/
private lemma card_nearestSites_endpoint_ge_three {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {s t c₀ c₁ : Plane} (hs : s ∈ sites p) (ht : t ∈ sites p) (hst : s ≠ t)
    (hc : c₀ ≠ c₁)
    (hseg : voronoiCell (sites p) s ∩ voronoiCell (sites p) t = segment ℝ c₀ c₁) :
    3 ≤ (nearestSites p hlf hcov c₀).card := by
  classical
  have hc₀_mem : c₀ ∈ voronoiCell (sites p) s ∩ voronoiCell (sites p) t := by
    rw [hseg]; exact left_mem_segment ℝ c₀ c₁
  have hc₁_mem : c₁ ∈ voronoiCell (sites p) s ∩ voronoiCell (sites p) t := by
    rw [hseg]; exact right_mem_segment ℝ c₀ c₁
  have hs_n : s ∈ nearestSites p hlf hcov c₀ :=
    (mem_nearestSites p hlf hcov c₀).mpr ⟨hs, hc₀_mem.1⟩
  have ht_n : t ∈ nearestSites p hlf hcov c₀ :=
    (mem_nearestSites p hlf hcov c₀).mpr ⟨ht, hc₀_mem.2⟩
  have hsub : ({s, t} : Finset Plane) ⊆ nearestSites p hlf hcov c₀ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  by_contra hnot
  have hcard_eq : (nearestSites p hlf hcov c₀).card = 2 := by
    have hge : 2 ≤ (nearestSites p hlf hcov c₀).card := by
      have : ({s, t} : Finset Plane).card = 2 := Finset.card_pair hst
      linarith [Finset.card_le_card hsub]
    omega
  have hpair_eq : nearestSites p hlf hcov c₀ = {s, t} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [hcard_eq, Finset.card_pair hst])).symm
  -- Find a positive gap δ to all other active sites near c₀
  let S := activeSitesInBall p hlf hcov c₀ 1 (by norm_num)
  let F := S.filter (fun q => q ≠ s ∧ q ≠ t)
  have hgap_ex : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ q ∈ F, dist c₀ s + 2 * δ ≤ dist c₀ q := by
    by_cases hF : F.Nonempty
    · obtain ⟨q₀, hq₀, hmin⟩ := Finset.exists_min_image F (fun q => dist c₀ q) hF
      have hq₀_mem := Finset.mem_filter.mp hq₀
      have hq₀_site : q₀ ∈ sites p :=
        ((mem_activeSitesInBall p hlf hcov c₀ 1 (by norm_num)).mp hq₀_mem.1).1
      have hq₀_not_n : q₀ ∉ nearestSites p hlf hcov c₀ := by
        rw [hpair_eq]; simp [hq₀_mem.2.1, hq₀_mem.2.2]
      have hlt : dist c₀ s < dist c₀ q₀ := by
        have hle : dist c₀ s ≤ dist c₀ q₀ := hc₀_mem.1 q₀ hq₀_site
        rcases lt_or_eq_of_le hle with h | heq
        · exact h
        · exfalso; apply hq₀_not_n
          rw [mem_nearestSites]
          refine ⟨hq₀_site, ?_⟩
          intro q hq; rw [← heq]; exact hc₀_mem.1 q hq
      refine ⟨min (1 / 2) ((dist c₀ q₀ - dist c₀ s) / 2),
        lt_min (by norm_num) (by linarith), min_le_left _ _, ?_⟩
      intro q hq
      have hle_min : min (1 / 2) ((dist c₀ q₀ - dist c₀ s) / 2) ≤
          (dist c₀ q₀ - dist c₀ s) / 2 := min_le_right _ _
      linarith [hmin q hq]
    · exact ⟨1 / 2, by norm_num, le_rfl, fun q hq => (hF ⟨q, hq⟩).elim⟩
  obtain ⟨δ, hδ_pos, hδ_le, hδ_gap⟩ := hgap_ex
  -- Step distance δ past c₀ away from c₁
  have hd_pos : 0 < dist c₀ c₁ := dist_pos.mpr hc
  let w : Plane := c₀ + (δ / dist c₀ c₁) • (c₀ - c₁)
  have hw_dist : dist w c₀ = δ := by
    rw [dist_eq_norm]
    have hsubw : w - c₀ = (δ / dist c₀ c₁) • (c₀ - c₁) := by simp [w]
    rw [hsubw, norm_smul, Real.norm_of_nonneg (div_nonneg (le_of_lt hδ_pos) (le_of_lt hd_pos)),
      ← dist_eq_norm]
    exact div_mul_cancel₀ δ (ne_of_gt hd_pos)
  have hw_not_seg : w ∉ segment ℝ c₀ c₁ := by
    rintro ⟨a, b, ha, hb, hab, hweq⟩
    have hinner_seg : inner ℝ (c₁ - c₀) (w - c₀) = b * dist c₀ c₁ ^ 2 := by
      have : w - c₀ = b • (c₁ - c₀) := by
        calc w - c₀ = (a • c₀ + b • c₁) - (a + b) • c₀ := by rw [← hweq, hab, one_smul]
          _ = b • (c₁ - c₀) := by rw [add_smul, smul_sub]; abel
      rw [this, real_inner_smul_right, real_inner_self_eq_norm_sq, dist_comm, dist_eq_norm]
    have hinner_w : inner ℝ (c₁ - c₀) (w - c₀) = -δ * dist c₀ c₁ := by
      have : w - c₀ = (δ / dist c₀ c₁) • (c₀ - c₁) := by simp [w]
      rw [this, real_inner_smul_right, show c₀ - c₁ = -(c₁ - c₀) by abel,
        inner_neg_right, real_inner_self_eq_norm_sq, dist_comm, dist_eq_norm]
      field_simp
    have hnonneg : 0 ≤ b * dist c₀ c₁ ^ 2 := mul_nonneg hb (sq_nonneg _)
    have hneg : -δ * dist c₀ c₁ < 0 := by nlinarith
    linarith
  -- Show w lies on the perpendicular bisector of s, t
  have hw_bis : dist w s = dist w t := by
    have h0 := (voronoiCell_inter_subset_bisector hs ht hc₀_mem).2
    have h1 := (voronoiCell_inter_subset_bisector hs ht hc₁_mem).2
    have hw_orth : inner ℝ (t - s) (w - ((1 : ℝ) / 2) • (s + t)) = 0 := by
      have hsplit : w - ((1 : ℝ) / 2) • (s + t) =
          (c₀ - ((1 : ℝ) / 2) • (s + t)) +
          (δ / dist c₀ c₁) • ((c₀ - ((1 : ℝ) / 2) • (s + t)) -
                              (c₁ - ((1 : ℝ) / 2) • (s + t))) := by
        dsimp only [w]; abel_nf
      rw [hsplit, inner_add_right, real_inner_smul_right, h0, inner_sub_right, h0, h1]
      ring
    have hw_inner : inner ℝ (t - s) w = (‖t‖ ^ 2 - ‖s‖ ^ 2) / 2 := by
      have hmid : inner ℝ (t - s) (((1 : ℝ) / 2) • (s + t)) = (‖t‖ ^ 2 - ‖s‖ ^ 2) / 2 := by
        rw [inner_smul_right, inner_add_right, inner_sub_left, inner_sub_left,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm t s]
        ring
      rw [inner_sub_right, hmid] at hw_orth
      linarith
    have hle1 : dist w s ≤ dist w t := (dist_le_iff_inner_le w s t).mpr (le_of_eq hw_inner)
    have hle2 : dist w t ≤ dist w s := by
      rw [dist_le_iff_inner_le, show s - t = -(t - s) by abel, inner_neg_left, hw_inner]
      linarith
    exact le_antisymm hle1 hle2
  -- Show w ∈ voronoiCell (sites p) s ∩ voronoiCell (sites p) t
  have hc₀_s_le : dist c₀ s ≤ 1 :=
    voronoiCell_subset_closedBall p s hcov hc₀_mem.1
  have hw_s_le : dist w s ≤ dist c₀ s + δ := by
    have := dist_triangle w c₀ s; linarith [hw_dist]
  have hw_in_s : w ∈ voronoiCell (sites p) s := by
    intro q hq
    by_cases hqs : q = s
    · rw [hqs]
    · by_cases hqt : q = t
      · rw [hqt, hw_bis]
      · by_cases hqS : q ∈ S
        · have hqF : q ∈ F := Finset.mem_filter.mpr ⟨hqS, hqs, hqt⟩
          have hgap := hδ_gap q hqF
          have htri : dist c₀ q ≤ dist c₀ w + dist w q := dist_triangle c₀ w q
          rw [dist_comm c₀ w, hw_dist] at htri
          linarith
        · have hq_gt : 3 < dist q c₀ := by
            by_contra hnot
            exact hqS ((mem_activeSitesInBall p hlf hcov c₀ 1 (by norm_num)).mpr
              ⟨hq, by linarith⟩)
          have htri : dist q c₀ ≤ dist q w + dist w c₀ := dist_triangle q w c₀
          rw [dist_comm q w, hw_dist] at htri
          linarith
  have hw_in_t : w ∈ voronoiCell (sites p) t := by
    intro q hq; rw [← hw_bis]; exact hw_in_s q hq
  have hw_in_seg : w ∈ segment ℝ c₀ c₁ := by
    rw [← hseg]; exact ⟨hw_in_s, hw_in_t⟩
  exact hw_not_seg hw_in_seg

/-- The starting vertex `e.cMinus` of any real Voronoi edge has at least `3` nearest sites. -/
theorem card_nearestSites_cMinus_ge_three {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (e : VoronoiEdge (sites p)) :
    3 ≤ (nearestSites p hlf hcov e.cMinus).card :=
  card_nearestSites_endpoint_ge_three p hlf hcov e.hpS e.hqS e.hpq e.hc_ne e.cell_inter_eq

/-- The ending vertex `e.cPlus` of any real Voronoi edge has at least `3` nearest sites. -/
theorem card_nearestSites_cPlus_ge_three {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (e : VoronoiEdge (sites p)) :
    3 ≤ (nearestSites p hlf hcov e.cPlus).card :=
  card_nearestSites_endpoint_ge_three p hlf hcov e.hpS e.hqS e.hpq e.hc_ne.symm
    (by rw [segment_symm]; exact e.cell_inter_eq)

/-- Distinct real Voronoi edges have pairwise disjoint relative interiors. -/
theorem voronoiOpenSeg_disjoint_of_ne {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {e₁ e₂ : VoronoiEdge (sites p)} (hne : e₁ ≠ e₂) :
    Disjoint e₁.voronoiOpenSeg e₂.voronoiOpenSeg := by
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  have h1 := nearestSites_eq_pair_of_mem_openSeg p hlf hcov e₁ hy₁
  have h2 := nearestSites_eq_pair_of_mem_openSeg p hlf hcov e₂ hy₂
  have hset : ({e₁.pSite, e₁.qSite} : Set Plane) = {e₂.pSite, e₂.qSite} := by
    have hfin : ({e₁.pSite, e₁.qSite} : Finset Plane) = {e₂.pSite, e₂.qSite} :=
      h1.symm.trans h2
    simpa only [Finset.coe_insert, Finset.coe_singleton] using
      congrArg (fun F : Finset Plane => (F : Set Plane)) hfin
  have hsym : s(e₁.pSite, e₁.qSite) = s(e₂.pSite, e₂.qSite) := by
    have hmem1 : e₁.pSite ∈ ({e₂.pSite, e₂.qSite} : Set Plane) := hset ▸ Set.mem_insert _ _
    have hmem2 : e₁.qSite ∈ ({e₂.pSite, e₂.qSite} : Set Plane) :=
      hset ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem1 hmem2
    rw [Sym2.eq_iff]
    rcases hmem1 with hp1 | hp1 <;> rcases hmem2 with hq1 | hq1
    · exact (e₁.hpq (hp1.trans hq1.symm)).elim
    · exact Or.inl ⟨hp1, hq1⟩
    · exact Or.inr ⟨hp1, hq1⟩
    · exact (e₁.hpq (hp1.trans hq1.symm)).elim
  exact hne (VoronoiEdge.eq_of_unordered_pair_eq hsym)

/-! ### Section 3: Finite, Duplicate-Free, Complete Window Edge Table -/

/-- Predicate saying a real Voronoi edge touches `closedBall z L` via its primal
Voronoi segment or its dual Delaunay segment. -/
def touchesClosedBall {S : Set Plane} (z : Plane) (L : ℝ) (e : VoronoiEdge S) : Prop :=
  (e.voronoiSeg ∩ Metric.closedBall z L).Nonempty ∨
  (e.dualSeg ∩ Metric.closedBall z L).Nonempty

/-- Any real Voronoi edge touching `closedBall z L` has both sites in
`activeSitesInBall p hlf hcov z L hL`. -/
theorem sites_mem_activeSitesInBall_of_touches {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {z : Plane} {L : ℝ} (hL : 0 ≤ L)
    {e : VoronoiEdge (sites p)} (htouch : touchesClosedBall z L e) :
    e.pSite ∈ activeSitesInBall p hlf hcov z L hL ∧
    e.qSite ∈ activeSitesInBall p hlf hcov z L hL := by
  rcases htouch with ⟨y, hy_seg, hy_ball⟩ | ⟨w, hw_seg, hw_ball⟩
  · obtain ⟨hp, hq⟩ := e.dist_le_one_of_mem_voronoiSeg p hcov rfl hy_seg
    rw [Metric.mem_closedBall] at hy_ball
    constructor
    · rw [mem_activeSitesInBall]
      refine ⟨e.hpS, ?_⟩
      have htri := dist_triangle e.pSite y z
      rw [dist_comm e.pSite y] at htri
      linarith
    · rw [mem_activeSitesInBall]
      refine ⟨e.hqS, ?_⟩
      have htri := dist_triangle e.qSite y z
      rw [dist_comm e.qSite y] at htri
      linarith
  · have ha : e.a ≤ 2 := e.a_le_two p hcov rfl
    rw [Metric.mem_closedBall] at hw_ball
    obtain ⟨α, β, hα, hβ, hαβ, hw_eq⟩ := hw_seg
    have hwp : dist w e.pSite ≤ 2 := by
      rw [dist_eq_norm, ← hw_eq]
      have : α • e.pSite + β • e.qSite - e.pSite = β • (e.qSite - e.pSite) := by
        calc α • e.pSite + β • e.qSite - e.pSite
            = α • e.pSite + β • e.qSite - (α + β) • e.pSite := by rw [hαβ, one_smul]
          _ = β • (e.qSite - e.pSite) := by rw [add_smul, smul_sub]; abel
      rw [this, norm_smul, Real.norm_of_nonneg hβ, ← dist_eq_norm, dist_comm]
      have hβ1 : β ≤ 1 := by linarith
      unfold VoronoiEdge.a at ha
      nlinarith [dist_nonneg (x := e.pSite) (y := e.qSite)]
    have hwq : dist w e.qSite ≤ 2 := by
      rw [dist_eq_norm, ← hw_eq]
      have : α • e.pSite + β • e.qSite - e.qSite = α • (e.pSite - e.qSite) := by
        calc α • e.pSite + β • e.qSite - e.qSite
            = α • e.pSite + β • e.qSite - (α + β) • e.qSite := by rw [hαβ, one_smul]
          _ = α • (e.pSite - e.qSite) := by rw [add_smul, smul_sub]; abel
      rw [this, norm_smul, Real.norm_of_nonneg hα, ← dist_eq_norm]
      have hα1 : α ≤ 1 := by linarith
      unfold VoronoiEdge.a at ha
      nlinarith [dist_nonneg (x := e.pSite) (y := e.qSite)]
    constructor
    · rw [mem_activeSitesInBall]
      refine ⟨e.hpS, ?_⟩
      have htri := dist_triangle e.pSite w z
      rw [dist_comm e.pSite w] at htri
      linarith
    · rw [mem_activeSitesInBall]
      refine ⟨e.hqS, ?_⟩
      have htri := dist_triangle e.qSite w z
      rw [dist_comm e.qSite w] at htri
      linarith

/-- The set of all real Voronoi edges touching `closedBall z L` is finite. -/
lemma edgesTouchingBall_set_finite {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (z : Plane) (L : ℝ) (hL : 0 ≤ L) :
    { e : VoronoiEdge (sites p) | touchesClosedBall z L e }.Finite := by
  let S := activeSitesInBall p hlf hcov z L hL
  let pairs : Set (Plane × Plane) := (S ×ˢ S : Finset (Plane × Plane))
  have hinj : Set.InjOn (fun e : VoronoiEdge (sites p) => (e.pSite, e.qSite))
      { e : VoronoiEdge (sites p) | touchesClosedBall z L e } := by
    intro e₁ _ e₂ _ heq
    have hp : e₁.pSite = e₂.pSite := congrArg Prod.fst heq
    have hq : e₁.qSite = e₂.qSite := congrArg Prod.snd heq
    exact VoronoiEdge.eq_of_unordered_pair_eq (by rw [hp, hq])
  refine Set.Finite.of_finite_image ?_ hinj
  refine ((S ×ˢ S).finite_toSet).subset ?_
  rintro _ ⟨e, he, rfl⟩
  have hmem := sites_mem_activeSitesInBall_of_touches p hlf hcov hL he
  exact Finset.mem_product.mpr hmem

/-- The finite, duplicate-free, complete table of all real Voronoi edges whose primal
or dual segment meets `Metric.closedBall z L`. -/
noncomputable def edgesTouchingBall {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (z : Plane) (L : ℝ) (hL : 0 ≤ L) : Finset (VoronoiEdge (sites p)) :=
  (edgesTouchingBall_set_finite p hlf hcov z L hL).toFinset

/-- Exact membership characterization (completeness + soundness) of `edgesTouchingBall`. -/
@[simp]
theorem mem_edgesTouchingBall {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (z : Plane) (L : ℝ) (hL : 0 ≤ L) {e : VoronoiEdge (sites p)} :
    e ∈ edgesTouchingBall p hlf hcov z L hL ↔ touchesClosedBall z L e := by
  simp [edgesTouchingBall]

/-- Completeness: every real Voronoi edge touching `closedBall z L` is listed. -/
theorem edgesTouchingBall_complete {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (z : Plane) (L : ℝ) (hL : 0 ≤ L) {e : VoronoiEdge (sites p)}
    (htouch : touchesClosedBall z L e) :
    e ∈ edgesTouchingBall p hlf hcov z L hL :=
  (mem_edgesTouchingBall p hlf hcov z L hL).mpr htouch

/-- Duplicate-freeness: distinct entries in `edgesTouchingBall` correspond to distinct
unordered site pairs `s(e.pSite, e.qSite)`. -/
theorem edgesTouchingBall_pair_inj {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (z : Plane) (L : ℝ) (hL : 0 ≤ L)
    {e₁ e₂ : VoronoiEdge (sites p)}
    (_he₁ : e₁ ∈ edgesTouchingBall p hlf hcov z L hL)
    (_he₂ : e₂ ∈ edgesTouchingBall p hlf hcov z L hL)
    (hp : s(e₁.pSite, e₁.qSite) = s(e₂.pSite, e₂.qSite)) :
    e₁ = e₂ :=
  VoronoiEdge.eq_of_unordered_pair_eq hp

/-- Window boundary property: every edge in `edgesTouchingBall` has both sites in
`activeSitesInBall p hlf hcov z L hL`, so sites outside the window introduce no edges. -/
theorem edgesTouchingBall_sites_subset {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (z : Plane) (L : ℝ) (hL : 0 ≤ L)
    {e : VoronoiEdge (sites p)}
    (he : e ∈ edgesTouchingBall p hlf hcov z L hL) :
    e.pSite ∈ activeSitesInBall p hlf hcov z L hL ∧
    e.qSite ∈ activeSitesInBall p hlf hcov z L hL :=
  sites_mem_activeSitesInBall_of_touches p hlf hcov hL
    ((mem_edgesTouchingBall p hlf hcov z L hL).mp he)

/-- Every endpoint of every edge in `edgesTouchingBall` is a true Voronoi vertex of the
full site set `sites p` (having at least `3` nearest sites); windowing creates no
spurious vertices. -/
theorem edgesTouchingBall_vertices_real {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (z : Plane) (L : ℝ) (hL : 0 ≤ L)
    {e : VoronoiEdge (sites p)}
    (_he : e ∈ edgesTouchingBall p hlf hcov z L hL) :
    3 ≤ (nearestSites p hlf hcov e.cMinus).card ∧
    3 ≤ (nearestSites p hlf hcov e.cPlus).card :=
  ⟨card_nearestSites_cMinus_ge_three p hlf hcov e,
   card_nearestSites_cPlus_ge_three p hlf hcov e⟩

end FejesToth
