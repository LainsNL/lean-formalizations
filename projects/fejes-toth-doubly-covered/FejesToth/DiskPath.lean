module

public import FejesToth.Coarse

@[expose] public section

namespace FejesToth
universe u

open scoped ENNReal

/-- Variation bound for Lipschitz maps on the unit interval. -/
private theorem eVariationOn_le_of_lipschitz {f : unitInterval → Plane} {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ s t : unitInterval, dist (f t) (f s) ≤ K * |(t : ℝ) - (s : ℝ)|) :
    eVariationOn f Set.univ ≤ ENNReal.ofReal K := by
  refine iSup_le fun ⟨n, u, hu, _⟩ => ?_
  calc ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))
      ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (K * ((u (i + 1) : ℝ) - (u i : ℝ))) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [edist_dist]
        refine ENNReal.ofReal_le_ofReal ?_
        have hle : (u i : ℝ) ≤ (u (i + 1) : ℝ) := hu (Nat.le_succ i)
        simpa [abs_of_nonneg (sub_nonneg.mpr hle)] using hlip (u i) (u (i + 1))
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, K * ((u (i + 1) : ℝ) - (u i : ℝ))) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro i _
        exact mul_nonneg hK (sub_nonneg.mpr (hu (Nat.le_succ i)))
    _ = ENNReal.ofReal (K * ∑ i ∈ Finset.range n, ((u (i + 1) : ℝ) - (u i : ℝ))) := by
        rw [Finset.mul_sum]
    _ = ENNReal.ofReal (K * ((u n : ℝ) - (u 0 : ℝ))) := by
        rw [Finset.sum_range_sub (fun i => (u i : ℝ)) n]
    _ ≤ ENNReal.ofReal (K * 1) := by
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_left _ hK
        linarith [(u 0).2.1, (u n).2.2]
    _ = ENNReal.ofReal K := by rw [mul_one]

/-- Normalization Lipschitz estimate away from the origin. -/
private theorem norm_inv_smul_sub_le {a b : Plane} {r : ℝ}
    (hr : 0 < r) (ha : r ≤ ‖a‖) (hb : r ≤ ‖b‖) :
    ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 2 * ‖a - b‖ / r := by
  have ha_pos : 0 < ‖a‖ := lt_of_lt_of_le hr ha
  have hb_pos : 0 < ‖b‖ := lt_of_lt_of_le hr hb
  have h1 : ‖a‖⁻¹ • a - ‖b‖⁻¹ • b =
      ‖a‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • b := by
    rw [smul_sub, sub_smul]; abel
  have h2 : ‖(‖a‖⁻¹ - ‖b‖⁻¹) • b‖ = |‖b‖ - ‖a‖| / ‖a‖ := by
    rw [norm_smul, Real.norm_eq_abs, inv_sub_inv ha_pos.ne' hb_pos.ne',
      abs_div, abs_mul, abs_of_pos ha_pos, abs_of_pos hb_pos]
    field_simp
  calc ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖
      ≤ ‖‖a‖⁻¹ • (a - b)‖ + ‖(‖a‖⁻¹ - ‖b‖⁻¹) • b‖ := by
        rw [h1]; exact norm_add_le _ _
    _ = ‖a‖⁻¹ * ‖a - b‖ + |‖b‖ - ‖a‖| / ‖a‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha_pos), h2]
    _ ≤ ‖a‖⁻¹ * ‖a - b‖ + ‖a - b‖ / ‖a‖ := by
        gcongr
        rw [abs_sub_comm]
        exact abs_norm_sub_norm_le a b
    _ = 2 * ‖a - b‖ / ‖a‖ := by ring
    _ ≤ 2 * ‖a - b‖ / r := by gcongr

/-- Short arc on a unit circle connecting two points forming a non-obtuse angle at the center. -/
private theorem circle_arc_path_nonobtuse (c x y : Plane)
    (hx : x ∈ Metric.sphere c 1) (hy : y ∈ Metric.sphere c 1)
    (hinner : 0 ≤ inner ℝ (x - c) (y - c)) :
    ∃ γ : Path x y, (∀ t : unitInterval, γ t ∈ Metric.sphere c 1) ∧
      eVariationOn (fun t : unitInterval => γ t) Set.univ ≤ ENNReal.ofReal 6 := by
  let u : Plane := x - c
  let v : Plane := y - c
  have hu : ‖u‖ = 1 := by simpa [u, Metric.mem_sphere, dist_eq_norm] using hx
  have hv : ‖v‖ = 1 := by simpa [v, Metric.mem_sphere, dist_eq_norm] using hy
  let w : unitInterval → Plane := fun t => (1 - (t : ℝ)) • u + (t : ℝ) • v
  have hw_cont : Continuous w :=
    ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  have hw_lb : ∀ t : unitInterval, 1 / Real.sqrt 2 ≤ ‖w t‖ := by
    intro t
    have hsq : 1 / 2 ≤ ‖w t‖ ^ 2 := by
      have hexp : ‖w t‖ ^ 2 =
          (1 - (t : ℝ)) ^ 2 * ‖u‖ ^ 2 +
            2 * ((1 - (t : ℝ)) * (t : ℝ)) * inner ℝ u v +
            (t : ℝ) ^ 2 * ‖v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, show w t = (1 - (t : ℝ)) • u + (t : ℝ) • v from rfl,
          inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
          inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm v u]
        simp only [conj_trivial]
        ring
      have hterm : 0 ≤ 2 * ((1 - (t : ℝ)) * (t : ℝ)) * inner ℝ u v :=
        mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr t.2.2) t.2.1)) hinner
      rw [hexp, hu, hv]
      nlinarith [sq_nonneg (1 - 2 * (t : ℝ))]
    have hr_pos : 0 < 1 / Real.sqrt 2 := by positivity
    have hsq_r : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [norm_nonneg (w t)]
  have hw_ne : ∀ t : unitInterval, ‖w t‖ ≠ 0 := by
    intro t
    have : 0 < 1 / Real.sqrt 2 := by positivity
    linarith [hw_lb t]
  let γ : Path x y := {
    toFun := fun t => c + ‖w t‖⁻¹ • w t
    continuous_toFun :=
      continuous_const.add (((continuous_norm.comp hw_cont).inv₀ hw_ne).smul hw_cont)
    source' := by
      have hw0 : w 0 = u := by simp [w]
      change c + ‖w 0‖⁻¹ • w 0 = x
      rw [hw0, hu, inv_one, one_smul]
      exact add_sub_cancel c x
    target' := by
      have hw1 : w 1 = v := by simp [w]
      change c + ‖w 1‖⁻¹ • w 1 = y
      rw [hw1, hv, inv_one, one_smul]
      exact add_sub_cancel c y
  }
  refine ⟨γ, ?_, ?_⟩
  · intro t
    rw [Metric.mem_sphere, dist_eq_norm]
    change ‖(c + ‖w t‖⁻¹ • w t) - c‖ = 1
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (lt_of_lt_of_le (by positivity) (hw_lb t))),
      inv_mul_cancel₀ (hw_ne t)]
  · refine eVariationOn_le_of_lipschitz (by norm_num : (0 : ℝ) ≤ 6) ?_
    intro s t
    have hdist : dist (γ t) (γ s) = ‖‖w t‖⁻¹ • w t - ‖w s‖⁻¹ • w s‖ := by
      rw [dist_eq_norm]
      change ‖(c + ‖w t‖⁻¹ • w t) - (c + ‖w s‖⁻¹ • w s)‖ = _
      congr 1; abel
    have hws : ‖w t - w s‖ ≤ 2 * |(t : ℝ) - (s : ℝ)| := by
      have hdiff : w t - w s = ((t : ℝ) - (s : ℝ)) • (v - u) := by
        simp only [w, sub_smul, smul_sub, one_smul]; abel
      rw [hdiff, norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((norm_sub_le v u).trans (by rw [hv, hu]; norm_num)) (abs_nonneg _)
    have hcoef : 4 * Real.sqrt 2 ≤ 6 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    calc dist (γ t) (γ s)
        = ‖‖w t‖⁻¹ • w t - ‖w s‖⁻¹ • w s‖ := hdist
      _ ≤ 2 * ‖w t - w s‖ / (1 / Real.sqrt 2) :=
          norm_inv_smul_sub_le (by positivity) (hw_lb t) (hw_lb s)
      _ = (2 * Real.sqrt 2) * ‖w t - w s‖ := by rw [one_div, div_inv_eq_mul]; ring
      _ ≤ (2 * Real.sqrt 2) * (2 * |(t : ℝ) - (s : ℝ)|) :=
          mul_le_mul_of_nonneg_left hws (by positivity)
      _ = (4 * Real.sqrt 2) * |(t : ℝ) - (s : ℝ)| := by ring
      _ ≤ 6 * |(t : ℝ) - (s : ℝ)| :=
          mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)

/-- Any two points on a unit circle can be joined by a path staying on the circle with total
variation at most `12`. -/
theorem circle_arc_path_in_sphere (c x y : Plane)
    (hx : x ∈ Metric.sphere c 1) (hy : y ∈ Metric.sphere c 1) :
    ∃ γ : Path x y, (∀ t : unitInterval, γ t ∈ Metric.sphere c 1) ∧
      eVariationOn (fun t : unitInterval => γ t) Set.univ ≤ ENNReal.ofReal 12 := by
  by_cases hinner : 0 ≤ inner ℝ (x - c) (y - c)
  · obtain ⟨γ, hmem, hvar⟩ := circle_arc_path_nonobtuse c x y hx hy hinner
    exact ⟨γ, hmem, hvar.trans (ENNReal.ofReal_le_ofReal (by norm_num))⟩
  · let u : Plane := x - c
    let v : Plane := y - c
    have hu : ‖u‖ = 1 := by simpa [u, Metric.mem_sphere, dist_eq_norm] using hx
    let uPerp : Plane := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-(u 1), u 0]
    have huPerp_0 : uPerp 0 = -(u 1) := rfl
    have huPerp_1 : uPerp 1 = u 0 := rfl
    have huPerp_norm : ‖uPerp‖ = 1 := by
      have hsq : ‖uPerp‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have husq : ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [Real.norm_eq_abs, sq_abs]
        simp only [Real.norm_eq_abs, sq_abs]
        rw [huPerp_0, huPerp_1]
        nlinarith [hu, husq]
      nlinarith [norm_nonneg uPerp]
    have hu_uPerp : inner ℝ u uPerp = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial]
      rw [huPerp_0, huPerp_1]
      ring
    let m : Plane := if 0 ≤ inner ℝ uPerp v then uPerp else -uPerp
    have hm_norm : ‖m‖ = 1 := by
      by_cases h : 0 ≤ inner ℝ uPerp v <;> simp [m, h, huPerp_norm]
    have hm_u : 0 ≤ inner ℝ u m := by
      by_cases h : 0 ≤ inner ℝ uPerp v
      · simp [m, h, hu_uPerp]
      · simp [m, h, inner_neg_right, hu_uPerp]
    have hm_v : 0 ≤ inner ℝ m v := by
      by_cases h : 0 ≤ inner ℝ uPerp v
      · simp [m, h]
      · simp only [m, h, ↓reduceIte, inner_neg_left]
        linarith
    have hm_sphere : c + m ∈ Metric.sphere c 1 := by
      rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, hm_norm]
    have h1_in : 0 ≤ inner ℝ (x - c) ((c + m) - c) := by
      simpa [u, add_sub_cancel_left] using hm_u
    have h2_in : 0 ≤ inner ℝ ((c + m) - c) (y - c) := by
      simpa [v, add_sub_cancel_left] using hm_v
    obtain ⟨γ₁, hγ₁_sph, hγ₁_var⟩ := circle_arc_path_nonobtuse c x (c + m) hx hm_sphere h1_in
    obtain ⟨γ₂, hγ₂_sph, hγ₂_var⟩ := circle_arc_path_nonobtuse c (c + m) y hm_sphere hy h2_in
    refine ⟨γ₁.trans γ₂, ?_, ?_⟩
    · intro t
      rw [Path.trans_apply]
      split_ifs
      · exact hγ₁_sph _
      · exact hγ₂_sph _
    · calc eVariationOn (fun t : unitInterval => (γ₁.trans γ₂) t) Set.univ
          ≤ eVariationOn (fun t : unitInterval => γ₁ t) Set.univ +
              eVariationOn (fun t : unitInterval => γ₂ t) Set.univ :=
            path_trans_eVariationOn_le γ₁ γ₂
        _ ≤ ENNReal.ofReal 6 + ENNReal.ofReal 6 := add_le_add hγ₁_var hγ₂_var
        _ = ENNReal.ofReal 12 := by
            rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
            norm_num

/-- Helper returning both directions of the intrinsic distance bound from a doubly covered point
in a unit disk to a point on its boundary circle. -/
private theorem point_to_sphere_in_twice_both {ι : Type u} {p : ι → Plane}
    {i : ι} {x : Plane} (hxi : x ∈ Metric.closedBall (p i) 1) (hx : twice p x) :
    ∃ y ∈ Metric.sphere (p i) 1,
      intrinsicDist p x y ≤ ENNReal.ofReal 2 ∧ intrinsicDist p y x ≤ ENNReal.ofReal 2 := by
  have hother : ∃ j : ι, j ≠ i ∧ x ∈ Metric.closedBall (p j) 1 := by
    rcases hx with ⟨a, b, hab, ha, hb⟩
    by_cases hai : a = i
    · exact ⟨b, by intro hbi; exact hab (hai.trans hbi.symm), hb⟩
    · exact ⟨a, hai, ha⟩
  rcases hother with ⟨j, hji, hxj⟩
  by_cases hp : p j = p i
  · let e₀ : Plane := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    have he₀ : ‖e₀‖ = 1 := by
      have hsq : ‖e₀‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [e₀]
      nlinarith [norm_nonneg e₀]
    let y : Plane := p i + e₀
    have hy_sph : y ∈ Metric.sphere (p i) 1 := by
      rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, he₀]
    have hy_ball : y ∈ Metric.closedBall (p i) 1 := Metric.sphere_subset_closedBall hy_sph
    have hS : ∀ z ∈ Metric.closedBall (p i) 1, twice p z :=
      fun _ hz => twice_of_coincident hji.symm hp.symm hz
    have hdist_xy : dist x y ≤ 2 := by
      have h1 : dist x (p i) ≤ 1 := Metric.mem_closedBall.mp hxi
      have h2 : dist (p i) y = 1 := by rw [dist_comm]; exact Metric.mem_sphere.mp hy_sph
      linarith [dist_triangle x (p i) y]
    refine ⟨y, hy_sph, ?_, ?_⟩
    · exact (intrinsicDist_le_dist_of_convex (convex_closedBall (p i) 1) hS hxi hy_ball).trans
        (ENNReal.ofReal_le_ofReal hdist_xy)
    · exact (intrinsicDist_le_dist_of_convex (convex_closedBall (p i) 1) hS hy_ball hxi).trans
        (ENNReal.ofReal_le_ofReal (by rwa [dist_comm]))
  · let v : Plane := p j - p i
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
    let d : Plane := ‖v‖⁻¹ • v
    have hd_norm : ‖d‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
        inv_mul_cancel₀ hv_pos.ne']
    let u : Plane := x - p i
    have hu_le : ‖u‖ ≤ 1 := by simpa [u, Metric.mem_closedBall, dist_eq_norm] using hxi
    let b : ℝ := inner ℝ u d
    let s : ℝ := Real.sqrt (b ^ 2 + (1 - ‖u‖ ^ 2))
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
    have hdisc_nonneg : 0 ≤ b ^ 2 + (1 - ‖u‖ ^ 2) := by
      have : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
      linarith [sq_nonneg b]
    have hs_sq : s ^ 2 = b ^ 2 + (1 - ‖u‖ ^ 2) := Real.sq_sqrt hdisc_nonneg
    have hs_ge_abs : |b| ≤ s := by
      calc |b| = Real.sqrt (b ^ 2) := (Real.sqrt_sq_eq_abs b).symm
        _ ≤ s := Real.sqrt_le_sqrt (by nlinarith [norm_nonneg u])
    let t₀ : ℝ := -b + s
    have ht₀_nonneg : 0 ≤ t₀ := by linarith [neg_le_of_abs_le hs_ge_abs, le_abs_self b]
    let y : Plane := x + t₀ • d
    have hy_minus_pi : y - p i = u + t₀ • d := by simp [y, u]; abel
    have hy_sph : y ∈ Metric.sphere (p i) 1 := by
      rw [Metric.mem_sphere, dist_eq_norm]
      have hsq : ‖y - p i‖ ^ 2 = 1 := by
        rw [hy_minus_pi, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
          hd_norm, mul_one, sq_abs]
        change ‖u‖ ^ 2 + 2 * (t₀ * b) + t₀ ^ 2 = 1
        nlinarith [hs_sq]
      nlinarith [norm_nonneg (y - p i)]
    have hy_ball_i : y ∈ Metric.closedBall (p i) 1 := Metric.sphere_subset_closedBall hy_sph
    have hxj_sq : ‖u‖ ^ 2 - 2 * ‖v‖ * b + ‖v‖ ^ 2 ≤ 1 := by
      have hle : ‖x - p j‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hxj
      have hv_eq : v = ‖v‖ • d := by
        simp [d, smul_smul, mul_inv_cancel₀ hv_pos.ne']
      have hsub : x - p j = u - ‖v‖ • d := by
        rw [← hv_eq]; simp [u, v]
      have hsq_le : ‖u - ‖v‖ • d‖ ^ 2 ≤ 1 := by
        rw [← hsub]; nlinarith [norm_nonneg (x - p j)]
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
        hd_norm, mul_one, sq_abs] at hsq_le
      change ‖u‖ ^ 2 - 2 * (‖v‖ * b) + ‖v‖ ^ 2 ≤ 1 at hsq_le
      linarith
    have hv_le : ‖v‖ ≤ 2 * s := by
      have hvb_sq : (‖v‖ - b) ^ 2 ≤ s ^ 2 := by nlinarith [hs_sq, hxj_sq]
      have hvb_le : ‖v‖ - b ≤ s := by nlinarith [hs_nonneg]
      have hb_le_s : b ≤ s := le_trans (le_abs_self b) hs_ge_abs
      linarith
    have hy_ball_j : y ∈ Metric.closedBall (p j) 1 := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hv_eq : v = ‖v‖ • d := by
        simp [d, smul_smul, mul_inv_cancel₀ hv_pos.ne']
      have hsub : y - p j = (y - p i) - ‖v‖ • d := by
        rw [← hv_eq]; simp [v]
      have hinner_y : inner ℝ (y - p i) d = s := by
        rw [hy_minus_pi, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hd_norm]
        simp only [conj_trivial, one_pow, mul_one]
        change b + t₀ = s
        ring
      have hnorm_y : ‖y - p i‖ = 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hy_sph
      have hsq_le : ‖y - p j‖ ^ 2 ≤ 1 := by
        rw [hsub, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
          hd_norm, mul_one, sq_abs, hinner_y, hnorm_y]
        nlinarith [hv_pos, hv_le]
      nlinarith [norm_nonneg (y - p j)]
    let S : Set Plane := Metric.closedBall (p i) 1 ∩ Metric.closedBall (p j) 1
    have hconv : Convex ℝ S := (convex_closedBall (p i) 1).inter (convex_closedBall (p j) 1)
    have hS : ∀ z ∈ S, twice p z := fun _ hz => ⟨i, j, hji.symm, hz.1, hz.2⟩
    have hdist_xy : dist x y ≤ 2 := by
      have h1 : dist x (p i) ≤ 1 := Metric.mem_closedBall.mp hxi
      have h2 : dist (p i) y = 1 := by rw [dist_comm]; exact Metric.mem_sphere.mp hy_sph
      linarith [dist_triangle x (p i) y]
    refine ⟨y, hy_sph, ?_, ?_⟩
    · exact (intrinsicDist_le_dist_of_convex hconv hS ⟨hxi, hxj⟩ ⟨hy_ball_i, hy_ball_j⟩).trans
        (ENNReal.ofReal_le_ofReal hdist_xy)
    · exact (intrinsicDist_le_dist_of_convex hconv hS ⟨hy_ball_i, hy_ball_j⟩ ⟨hxi, hxj⟩).trans
        (ENNReal.ofReal_le_ofReal (by rwa [dist_comm]))

/-- Any doubly covered point inside a unit disk can be connected to a point on its boundary circle
within `twice p` at intrinsic distance at most `2`. -/
theorem point_to_sphere_in_twice {ι : Type u} {p : ι → Plane}
    (_hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (_hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {i : ι} {x : Plane} (hxi : x ∈ Metric.closedBall (p i) 1) (hx : twice p x) :
    ∃ y ∈ Metric.sphere (p i) 1, intrinsicDist p x y ≤ ENNReal.ofReal 2 := by
  obtain ⟨y, hy, hxy, _⟩ := point_to_sphere_in_twice_both hxi hx
  exact ⟨y, hy, hxy⟩

/-- Uniform constant bound inside a single unit disk: any two doubly covered points in the same
closed unit disk have intrinsic distance at most `16`. -/
theorem intrinsicDist_le_of_same_disk {ι : Type u} {p : ι → Plane}
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {i : ι} {P Q : Plane}
    (hPi : P ∈ Metric.closedBall (p i) 1) (hQi : Q ∈ Metric.closedBall (p i) 1)
    (hP : twice p P) (hQ : twice p Q) :
    intrinsicDist p P Q ≤ ENNReal.ofReal 16 := by
  obtain ⟨x, hx_sph, hPx, _⟩ := point_to_sphere_in_twice_both hPi hP
  obtain ⟨y, hy_sph, _, hyQ⟩ := point_to_sphere_in_twice_both hQi hQ
  obtain ⟨γ, hγ_sph, hγ_var⟩ := circle_arc_path_in_sphere (p i) x y hx_sph hy_sph
  have hγ_twice : ∀ t : unitInterval, twice p (γ t) :=
    fun t => sphere_subset_twice hlf hcov (hγ_sph t)
  have hxy : intrinsicDist p x y ≤ ENNReal.ofReal 12 :=
    (iInf_le_of_le γ (iInf_le_of_le hγ_twice le_rfl)).trans hγ_var
  calc intrinsicDist p P Q
      ≤ intrinsicDist p P x + intrinsicDist p x Q := intrinsicDist_triangle P x Q
    _ ≤ intrinsicDist p P x + (intrinsicDist p x y + intrinsicDist p y Q) :=
        add_le_add le_rfl (intrinsicDist_triangle x y Q)
    _ ≤ ENNReal.ofReal 2 + (ENNReal.ofReal 12 + ENNReal.ofReal 2) :=
        add_le_add hPx (add_le_add hxy hyQ)
    _ = ENNReal.ofReal 16 := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num

end FejesToth
