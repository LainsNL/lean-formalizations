module

public import FejesToth.CoarseUnconditional
public import FejesToth.SignedFlowGraph
public import FejesToth.AlgebraicCore
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

/-!
# Fejes-Toth Doubly Covered Plane: Smooth Profile, Isometry Reduction & Assembly

This module formalizes:
1. **Standard-frame Euclidean isometry reduction & small-distance branch**:
   - `rotMap`, `rotEquiv`, `standardFrame A B : Plane ≃ᵢ Plane` mapping `A ↦ 0`, `B ↦ !₂[dist A B, 0]`
   - Invariance of `twice`, `LocallyFinite (closedBall · 1)`, plane covering, `eVariationOn`,
     and `intrinsicDist` under any `Plane ≃ᵢ Plane`
   - `small_distance_branch`: unconditional `√2 * dist A B + K₀` path bound for `dist A B ≤ D₀`
   - `standard_frame_reduction`: reduces `MainStatement` to standard-frame large-distance bounds
2. **Explicit compactly supported smooth profile (`bumpUnnorm`, `profileRho`, `profileG`, `profileW`, `profileF`)**:
   - Exact normalization `∫_{-1}^1 (1 - ξ²)^5 dξ = 512 / 693`
   - `profileRho` nonnegative, even, continuous, globally differentiable, supported on `[-1, 1]`,
     strictly positive iff `|ξ| < 1`, total integral `1`
   - `profileG ξ = ∫_{-1}^ξ profileRho`: `0` on `(-∞, -1]`, `1` on `[1, ∞)`, monotone, `G' = profileRho`
   - `profileW d x = (max 1 (min x (d - x)))^(2/5)` and `profileF d x y = profileG (y / profileW d x)`
     with exact cross-section boundary conditions `y ≤ -w(x) ⇒ F = 0`, `y ≥ w(x) ⇒ F = 1`
3. **Real-distance two-end shifted sums and algebraic assembly**:
   - `rDistReal`, `shifted_two_end_sum_le_real`, `uniform_sum_6_5_real`, `uniform_sum_16_15_real`
   - `eq20_phi`, `eq20_tensor_trace_identity`
   - `eq22_absorption_bound`, `eq23_length_closure`
   - `mainStatement_of_large_dist_bound`
-/

namespace FejesToth.SmoothProfile
universe u

open FejesToth
open scoped ENNReal

/-! ### 1. Euclidean isometry invariance, `standardFrame`, and small-distance branch -/

/-- Map a continuous path through a Euclidean isometry equivalence. -/
def mapPath {A B : Plane} (e : Plane ≃ᵢ Plane) (γ : Path A B) : Path (e A) (e B) where
  toFun t := e (γ t)
  continuous_toFun := e.continuous.comp γ.continuous
  source' := by simp
  target' := by simp

theorem twice_comp_isometryEquiv {ι : Type u} {p : ι → Plane}
    (e : Plane ≃ᵢ Plane) (x : Plane) :
    twice (fun i => e (p i)) (e x) ↔ twice p x := by
  constructor
  · rintro ⟨i, j, hij, hi, hj⟩
    refine ⟨i, j, hij, ?_, ?_⟩
    · simpa [Metric.mem_closedBall, e.dist_eq] using hi
    · simpa [Metric.mem_closedBall, e.dist_eq] using hj
  · rintro ⟨i, j, hij, hi, hj⟩
    refine ⟨i, j, hij, ?_, ?_⟩
    · simpa [Metric.mem_closedBall, e.dist_eq] using hi
    · simpa [Metric.mem_closedBall, e.dist_eq] using hj

theorem locallyFinite_closedBall_comp_isometryEquiv {ι : Type u} {p : ι → Plane}
    (e : Plane ≃ᵢ Plane) :
    LocallyFinite (fun i => Metric.closedBall (e (p i)) 1) ↔
      LocallyFinite (fun i => Metric.closedBall (p i) 1) := by
  constructor
  · intro hlf x
    obtain ⟨U, hU, hfin⟩ := hlf (e x)
    refine ⟨e ⁻¹' U, e.continuous.continuousAt.preimage_mem_nhds hU, ?_⟩
    refine hfin.subset ?_
    rintro i ⟨y, hy1, hy2⟩
    exact ⟨e y, by simpa [Metric.mem_closedBall, e.dist_eq] using hy1, hy2⟩
  · intro hlf y
    obtain ⟨U, hU, hfin⟩ := hlf (e.symm y)
    refine ⟨e.symm ⁻¹' U, e.symm.continuous.continuousAt.preimage_mem_nhds hU, ?_⟩
    refine hfin.subset ?_
    rintro i ⟨x, hx1, hx2⟩
    exact ⟨e.symm x, by
      have : dist (e.symm x) (p i) = dist x (e (p i)) := by
        simpa using (e.dist_eq (e.symm x) (p i)).symm
      rw [Metric.mem_closedBall, this]
      exact Metric.mem_closedBall.mp hx1, hx2⟩

theorem cover_closedBall_comp_isometryEquiv {ι : Type u} {p : ι → Plane}
    (e : Plane ≃ᵢ Plane) :
    (∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (e (p i)) 1) ↔
      (∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1) := by
  constructor
  · intro h x
    obtain ⟨i, hi⟩ := h (e x)
    exact ⟨i, by simpa [Metric.mem_closedBall, e.dist_eq] using hi⟩
  · intro h y
    obtain ⟨i, hi⟩ := h (e.symm y)
    refine ⟨i, ?_⟩
    have : dist y (e (p i)) = dist (e.symm y) (p i) := by
      simpa using e.dist_eq (e.symm y) (p i)
    rw [Metric.mem_closedBall, this]
    exact Metric.mem_closedBall.mp hi

theorem eVariationOn_comp_isometryEquiv {A B : Plane}
    (e : Plane ≃ᵢ Plane) (γ : Path A B) :
    eVariationOn (fun t : unitInterval => e (γ t)) Set.univ =
      eVariationOn (fun t : unitInterval => γ t) Set.univ := by
  simp only [eVariationOn, e.edist_eq]

theorem intrinsicDist_comp_isometryEquiv {ι : Type u} {p : ι → Plane}
    (e : Plane ≃ᵢ Plane) (A B : Plane) :
    intrinsicDist (fun i => e (p i)) (e A) (e B) = intrinsicDist p A B := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun γ => le_iInf fun hγ => ?_
    refine iInf_le_of_le (mapPath e γ) (iInf_le_of_le ?_ ?_)
    · intro t
      exact (twice_comp_isometryEquiv e (γ t)).mpr (hγ t)
    · simpa [mapPath] using (eVariationOn_comp_isometryEquiv e γ).le
  · refine le_iInf fun γ => le_iInf fun hγ => ?_
    let γ₀ : Path A B :=
      { toFun := fun t => e.symm (γ t)
        continuous_toFun := e.symm.continuous.comp γ.continuous
        source' := by simp
        target' := by simp }
    refine iInf_le_of_le γ₀ (iInf_le_of_le ?_ ?_)
    · intro t
      have ht := hγ t
      rw [← e.apply_symm_apply (γ t)] at ht
      exact (twice_comp_isometryEquiv e (e.symm (γ t))).mp ht
    · simpa [γ₀] using (eVariationOn_comp_isometryEquiv e.symm γ).le

/-- Rotation map `(x, y) ↦ (ux * x + uy * y, -uy * x + ux * y)` on `Plane`. -/
noncomputable def rotFun (ux uy : ℝ) (v : Plane) : Plane :=
  !₂[ux * v 0 + uy * v 1, -uy * v 0 + ux * v 1]

/-- For a unit vector `(ux, uy)`, `rotFun ux uy` is a Euclidean isometry equivalence. -/
noncomputable def rotEquiv {ux uy : ℝ} (hunit : ux ^ 2 + uy ^ 2 = 1) : Plane ≃ᵢ Plane where
  toFun := rotFun ux uy
  invFun := rotFun ux (-uy)
  left_inv v := by
    ext i
    fin_cases i
    · change rotFun ux (-uy) (rotFun ux uy v) 0 = v 0
      simp only [rotFun, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination v 0 * hunit
    · change rotFun ux (-uy) (rotFun ux uy v) 1 = v 1
      simp only [rotFun, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination v 1 * hunit
  right_inv v := by
    ext i
    fin_cases i
    · change rotFun ux uy (rotFun ux (-uy) v) 0 = v 0
      simp only [rotFun, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination v 0 * hunit
    · change rotFun ux uy (rotFun ux (-uy) v) 1 = v 1
      simp only [rotFun, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination v 1 * hunit
  isometry_toFun := by
    refine Isometry.of_dist_eq fun v w => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsq : ‖rotFun ux uy v - rotFun ux uy w‖ ^ 2 = ‖v - w‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply,
        Real.norm_eq_abs, sq_abs, rotFun, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [hunit]
    nlinarith [norm_nonneg (rotFun ux uy v - rotFun ux uy w), norm_nonneg (v - w)]

/-- Explicit Euclidean isometry sending `A ↦ 0` and (when `A ≠ B`) `B ↦ !₂[dist A B, 0]`. -/
noncomputable def standardFrame (A B : Plane) : Plane ≃ᵢ Plane :=
  if h : A = B then
    IsometryEquiv.vaddConst (-A)
  else
    let d := dist A B
    let ux := (B 0 - A 0) / d
    let uy := (B 1 - A 1) / d
    have hd_pos : 0 < d := dist_pos.mpr h
    have hunit : ux ^ 2 + uy ^ 2 = 1 := by
      have hnorm : (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 = d ^ 2 := by
        have := EuclideanSpace.norm_sq_eq (B - A)
        rw [Fin.sum_univ_two] at this
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] at this
        have hdn : ‖B - A‖ = d := by
          simp only [d, dist_comm A B, dist_eq_norm]
        rw [hdn] at this
        linarith
      simp only [ux, uy]
      field_simp
      linarith
    (IsometryEquiv.vaddConst (-A)).trans (rotEquiv hunit)

theorem standardFrame_self (A B : Plane) : standardFrame A B A = 0 := by
  unfold standardFrame
  split_ifs with h
  · simp [IsometryEquiv.vaddConst]
  · ext i
    fin_cases i <;> simp [IsometryEquiv.trans_apply, IsometryEquiv.vaddConst, rotEquiv, rotFun]

theorem standardFrame_target (A B : Plane) :
    standardFrame A B B = !₂[dist A B, 0] := by
  unfold standardFrame
  split_ifs with h
  · subst h
    ext i
    fin_cases i <;> simp [IsometryEquiv.vaddConst]
  · set d := dist A B
    have hd_pos : 0 < d := dist_pos.mpr h
    have hnorm : (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 = d ^ 2 := by
      have := EuclideanSpace.norm_sq_eq (B - A)
      rw [Fin.sum_univ_two] at this
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] at this
      have hdn : ‖B - A‖ = d := by
        simp only [d, dist_comm A B, dist_eq_norm]
      rw [hdn] at this
      linarith
    ext i
    fin_cases i
    · change rotFun ((B 0 - A 0) / d) ((B 1 - A 1) / d) (B - A) 0 = d
      simp only [rotFun, Matrix.cons_val_zero, PiLp.sub_apply]
      have hd_ne : d ≠ 0 := ne_of_gt hd_pos
      field_simp
      linarith
    · change rotFun ((B 0 - A 0) / d) ((B 1 - A 1) / d) (B - A) 1 = 0
      simp only [rotFun, Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.sub_apply]
      have hd_ne : d ≠ 0 := ne_of_gt hd_pos
      field_simp
      ring

/-- Unconditional small-distance branch: for any threshold `D₀ ≥ 0`, whenever `dist A B ≤ D₀`,
`CoarseUnconditional.exists_coarse_path` gives a path in `twice p` with variation at most
`ENNReal.ofReal (√2 * dist A B + (512 * D₀ + 1025))`. -/
theorem small_distance_branch {ι : Type u} {p : ι → Plane}
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {A B : Plane} (hA : twice p A) (hB : twice p B)
    {D₀ : ℝ} (hdist : dist A B ≤ D₀) :
    ∃ γ : Path A B, (∀ t : unitInterval, twice p (γ t)) ∧
      eVariationOn (fun t : unitInterval => γ t) Set.univ ≤
        ENNReal.ofReal (Real.sqrt 2 * dist A B + (512 * D₀ + 1025)) := by
  obtain ⟨γ, hγ, hvar⟩ := exists_coarse_path hlf hcov hA hB
  refine ⟨γ, hγ, hvar.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hsqrt_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hd_nn : 0 ≤ dist A B := dist_nonneg
  nlinarith

/-- Standard-frame reduction: to prove `MainStatement`, it suffices to establish a uniform
`√2 * d + K_large` bound on `intrinsicDist` for standard-frame endpoints `0` and `!₂[d, 0]`
with `d > D₀`. -/
theorem standard_frame_reduction (D₀ K_large : ℝ) (hD₀ : 0 ≤ D₀) (hK : 0 ≤ K_large)
    (hlarge : ∀ (ι : Type u) (p : ι → Plane),
      LocallyFinite (fun i => Metric.closedBall (p i) 1) →
      (∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1) →
      ∀ d : ℝ, D₀ < d → twice p 0 → twice p (!₂[d, 0]) →
        intrinsicDist p 0 (!₂[d, 0]) ≤ ENNReal.ofReal (Real.sqrt 2 * d + K_large)) :
    MainStatement.{u} := by
  refine ⟨max (512 * D₀ + 1025) (K_large + 1), by positivity, ?_⟩
  intro ι p hlf hcov A B hA hB
  by_cases hsmall : dist A B ≤ D₀
  · obtain ⟨γ, hγ, hvar⟩ := small_distance_branch hlf hcov hA hB hsmall
    refine ⟨γ, hγ, hvar.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    linarith [le_max_left (512 * D₀ + 1025) (K_large + 1)]
  · push Not at hsmall
    let e := standardFrame A B
    let p' : ι → Plane := fun i => e (p i)
    have hlf' : LocallyFinite (fun i => Metric.closedBall (p' i) 1) :=
      (locallyFinite_closedBall_comp_isometryEquiv e).mpr hlf
    have hcov' : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p' i) 1 :=
      (cover_closedBall_comp_isometryEquiv e).mpr hcov
    have h0 : twice p' 0 := by
      have : twice p' (e A) := (twice_comp_isometryEquiv e A).mpr hA
      have heA : e A = 0 := standardFrame_self A B
      rwa [heA] at this
    have hd : twice p' (!₂[dist A B, 0]) := by
      have : twice p' (e B) := (twice_comp_isometryEquiv e B).mpr hB
      have heB : e B = !₂[dist A B, 0] := standardFrame_target A B
      rwa [heB] at this
    have hint' : intrinsicDist p' 0 (!₂[dist A B, 0]) ≤
        ENNReal.ofReal (Real.sqrt 2 * dist A B + K_large) :=
      hlarge ι p' hlf' hcov' (dist A B) hsmall h0 hd
    have hint : intrinsicDist p A B ≤
        ENNReal.ofReal (Real.sqrt 2 * dist A B + K_large) := by
      have heq := intrinsicDist_comp_isometryEquiv (p := p) e A B
      have heA : e A = 0 := standardFrame_self A B
      have heB : e B = !₂[dist A B, 0] := standardFrame_target A B
      rw [heA, heB] at heq
      exact heq.symm.le.trans hint'
    have hL_nn : 0 ≤ Real.sqrt 2 * dist A B + K_large := by positivity
    obtain ⟨γ, hγ, hvar⟩ := exists_path_of_intrinsicDist_le_add_one hL_nn hint
    refine ⟨γ, hγ, hvar.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    linarith [le_max_right (512 * D₀ + 1025) (K_large + 1)]

/-! ### 2. Explicit compactly supported smooth profile (`ρ, G, w, F`) -/

/-- Unnormalized compactly supported bump `(1 - ξ²)^5` on `(-1, 1)`, zero outside. -/
noncomputable def bumpUnnorm (ξ : ℝ) : ℝ :=
  if |ξ| < 1 then (1 - ξ ^ 2) ^ 5 else 0

theorem bumpUnnorm_nonneg (ξ : ℝ) : 0 ≤ bumpUnnorm ξ := by
  unfold bumpUnnorm
  split_ifs with h
  · have h1 : ξ ^ 2 ≤ 1 := by
      have := sq_le_sq.mpr (show |ξ| ≤ |1| by simpa using h.le)
      simpa using this
    exact pow_nonneg (by linarith) 5
  · exact le_rfl

theorem bumpUnnorm_pos_iff (ξ : ℝ) : 0 < bumpUnnorm ξ ↔ |ξ| < 1 := by
  unfold bumpUnnorm
  split_ifs with h
  · constructor
    · intro _; exact h
    · intro _
      have h1 : ξ ^ 2 < 1 := by nlinarith [abs_lt.mp h]
      exact pow_pos (by linarith) 5
  · constructor
    · intro h0; linarith
    · intro hlt; exact absurd hlt h

theorem bumpUnnorm_eq_zero_of_one_le {ξ : ℝ} (h : 1 ≤ |ξ|) : bumpUnnorm ξ = 0 := by
  unfold bumpUnnorm
  rw [if_neg (not_lt.mpr h)]

theorem bumpUnnorm_even (ξ : ℝ) : bumpUnnorm (-ξ) = bumpUnnorm ξ := by
  simp only [bumpUnnorm, abs_neg, neg_sq]

theorem bumpUnnorm_continuous : Continuous bumpUnnorm := by
  have heq : bumpUnnorm = fun ξ => (max 0 (1 - ξ ^ 2)) ^ 5 := by
    funext ξ
    unfold bumpUnnorm
    split_ifs with h
    · have h1 : 0 ≤ 1 - ξ ^ 2 := by nlinarith [abs_lt.mp h]
      rw [max_eq_right h1]
    · push Not at h
      have h1 : 1 - ξ ^ 2 ≤ 0 := by
        rcases le_abs.mp h with hpos | hneg <;> nlinarith
      rw [max_eq_left h1]
      norm_num
  rw [heq]
  exact (continuous_const.max (continuous_const.sub (continuous_pow 2))).pow 5

/-- Exact derivative of `bumpUnnorm` on the entire real line. -/
noncomputable def bumpUnnormDeriv (ξ : ℝ) : ℝ :=
  if |ξ| < 1 then -10 * ξ * (1 - ξ ^ 2) ^ 4 else 0

theorem bumpUnnorm_hasDerivAt (ξ : ℝ) :
    HasDerivAt bumpUnnorm (bumpUnnormDeriv ξ) ξ := by
  unfold bumpUnnormDeriv
  by_cases h : |ξ| < 1
  · rw [if_pos h]
    have hev : ∀ᶠ x in nhds ξ, bumpUnnorm x = (1 - x ^ 2) ^ 5 := by
      have hopen : IsOpen {x : ℝ | |x| < 1} := isOpen_lt continuous_abs continuous_const
      filter_upwards [hopen.mem_nhds h] with x hx
      unfold bumpUnnorm
      rw [if_pos hx]
    have hpoly : HasDerivAt (fun x : ℝ => (1 - x ^ 2) ^ 5) (-10 * ξ * (1 - ξ ^ 2) ^ 4) ξ := by
      have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * ξ) ξ := by
        have := (hasDerivAt_const ξ (1 : ℝ)).sub (hasDerivAt_pow 2 ξ)
        convert (by simpa [Pi.sub_def] using this) using 1
        ring
      convert h1.pow 5 using 1
      ring
    exact hpoly.congr_of_eventuallyEq hev
  · rw [if_neg h]
    by_cases hgt : 1 < |ξ|
    · have hev : ∀ᶠ x in nhds ξ, bumpUnnorm x = 0 := by
        have hopen : IsOpen {x : ℝ | 1 < |x|} := isOpen_lt continuous_const continuous_abs
        filter_upwards [hopen.mem_nhds hgt] with x hx
        exact bumpUnnorm_eq_zero_of_one_le hx.le
      exact (hasDerivAt_const ξ (0 : ℝ)).congr_of_eventuallyEq hev
    · have habs : |ξ| = 1 := le_antisymm (not_lt.mp hgt) (not_lt.mp h)
      have hsq : ξ ^ 2 = 1 := by
        have : |ξ| ^ 2 = 1 := by rw [habs]; norm_num
        simpa [sq_abs] using this
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hbound : ∀ t : ℝ, ‖t⁻¹ • (bumpUnnorm (ξ + t) - bumpUnnorm ξ)‖ ≤
          (16 : ℝ) ^ 4 * |t| ^ 4 * (2 + |t|) ^ 5 / (16 ^ 4) := by
        intro t
        have h0 : bumpUnnorm ξ = 0 := bumpUnnorm_eq_zero_of_one_le habs.ge
        rw [h0, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
        by_cases ht : t = 0
        · simp [ht]
        · have htpos : 0 < |t| := abs_pos.mpr ht
          by_cases hin : |ξ + t| < 1
          · unfold bumpUnnorm
            have hnn : 0 ≤ 1 - (ξ + t) ^ 2 := by have := abs_lt.mp hin; nlinarith
            rw [if_pos hin, abs_of_nonneg (pow_nonneg hnn 5)]
            have hfac : 1 - (ξ + t) ^ 2 = -t * (2 * ξ + t) := by linarith [hsq]
            have h2ξt : |2 * ξ + t| ≤ 2 + |t| := by
              calc |2 * ξ + t| ≤ |2 * ξ| + |t| := abs_add_le _ _
                _ = 2 * |ξ| + |t| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                _ = 2 + |t| := by rw [habs]; ring
            have hpow : (1 - (ξ + t) ^ 2) ^ 5 ≤ (|t| * (2 + |t|)) ^ 5 := by
              have hle : 1 - (ξ + t) ^ 2 ≤ |t| * (2 + |t|) := by
                calc 1 - (ξ + t) ^ 2 = |1 - (ξ + t) ^ 2| := (abs_of_nonneg hnn).symm
                  _ = |-t * (2 * ξ + t)| := by rw [hfac]
                  _ = |t| * |2 * ξ + t| := by rw [abs_mul, abs_neg]
                  _ ≤ |t| * (2 + |t|) := mul_le_mul_of_nonneg_left h2ξt htpos.le
              exact pow_le_pow_left₀ hnn hle 5
            have hrhs_eq : (16 : ℝ) ^ 4 * |t| ^ 4 * (2 + |t|) ^ 5 / (16 ^ 4) =
                |t| ^ 4 * (2 + |t|) ^ 5 := by ring
            rw [hrhs_eq]
            have hdiv : |t|⁻¹ * (|t| * (2 + |t|)) ^ 5 = |t| ^ 4 * (2 + |t|) ^ 5 := by
              field_simp
            calc |t|⁻¹ * (1 - (ξ + t) ^ 2) ^ 5
                ≤ |t|⁻¹ * (|t| * (2 + |t|)) ^ 5 :=
                  mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr htpos.le)
              _ = |t| ^ 4 * (2 + |t|) ^ 5 := hdiv
          · rw [bumpUnnorm_eq_zero_of_one_le (not_lt.mp hin), abs_zero, mul_zero]
            positivity
      refine squeeze_zero_norm hbound ?_
      have hc : Continuous (fun t : ℝ => (16 : ℝ) ^ 4 * |t| ^ 4 * (2 + |t|) ^ 5 / (16 ^ 4)) := by
        continuity
      have h0 : (16 : ℝ) ^ 4 * |(0 : ℝ)| ^ 4 * (2 + |(0 : ℝ)|) ^ 5 / (16 ^ 4) = 0 := by
        norm_num
      simpa only [h0] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

/-- Exact integral `∫_{-1}^1 (1 - ξ²)^5 dξ = 512 / 693`. -/
theorem integral_bumpUnnorm :
    ∫ ξ in (-1 : ℝ)..1, bumpUnnorm ξ = 512 / 693 := by
  have heq : Set.EqOn bumpUnnorm (fun ξ : ℝ => (1 - ξ ^ 2) ^ 5) (Set.uIcc (-1) 1) := by
    intro ξ hξ
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hξ
    unfold bumpUnnorm
    by_cases h : |ξ| < 1
    · rw [if_pos h]
    · rw [if_neg h]
      have habs : |ξ| = 1 := le_antisymm (abs_le.mpr hξ) (not_lt.mp h)
      have hsq : ξ ^ 2 = 1 := by
        have : |ξ| ^ 2 = 1 := by rw [habs]; norm_num
        simpa [sq_abs] using this
      dsimp only
      rw [hsq]; norm_num
  rw [intervalIntegral.integral_congr heq]
  let P : ℝ → ℝ := fun x =>
    x - 5 / 3 * x ^ 3 + 2 * x ^ 5 - 10 / 7 * x ^ 7 + 5 / 9 * x ^ 9 - 1 / 11 * x ^ 11
  have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt P ((1 - x ^ 2) ^ 5) x := by
    intro x _
    have h1 := hasDerivAt_id x
    have h3 : HasDerivAt (fun y : ℝ => 5 / 3 * y ^ 3) (5 * x ^ 2) x := by
      convert (hasDerivAt_pow 3 x).const_mul (5 / 3 : ℝ) using 1
      ring
    have h5 : HasDerivAt (fun y : ℝ => 2 * y ^ 5) (10 * x ^ 4) x := by
      convert (hasDerivAt_pow 5 x).const_mul (2 : ℝ) using 1
      ring
    have h7 : HasDerivAt (fun y : ℝ => 10 / 7 * y ^ 7) (10 * x ^ 6) x := by
      convert (hasDerivAt_pow 7 x).const_mul (10 / 7 : ℝ) using 1
      ring
    have h9 : HasDerivAt (fun y : ℝ => 5 / 9 * y ^ 9) (5 * x ^ 8) x := by
      convert (hasDerivAt_pow 9 x).const_mul (5 / 9 : ℝ) using 1
      ring
    have h11 : HasDerivAt (fun y : ℝ => 1 / 11 * y ^ 11) (x ^ 10) x := by
      convert (hasDerivAt_pow 11 x).const_mul (1 / 11 : ℝ) using 1
      ring
    have hall := ((((h1.sub h3).add h5).sub h7).add h9).sub h11
    have hval : 1 - 5 * x ^ 2 + 10 * x ^ 4 - 10 * x ^ 6 + 5 * x ^ 8 - x ^ 10 =
        (1 - x ^ 2) ^ 5 := by ring
    rw [hval] at hall
    exact hall
  have hint : IntervalIntegrable (fun x : ℝ => (1 - x ^ 2) ^ 5) MeasureTheory.volume (-1) 1 :=
    (by continuity : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [P]
  norm_num

/-- Normalized compactly supported smooth density `ρ(ξ) = (693 / 512) * bumpUnnorm ξ`. -/
noncomputable def profileRho (ξ : ℝ) : ℝ :=
  (693 / 512 : ℝ) * bumpUnnorm ξ

theorem profileRho_nonneg (ξ : ℝ) : 0 ≤ profileRho ξ :=
  mul_nonneg (by norm_num) (bumpUnnorm_nonneg ξ)

theorem profileRho_pos_iff (ξ : ℝ) : 0 < profileRho ξ ↔ |ξ| < 1 := by
  unfold profileRho
  rw [mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 693 / 512)]
  exact bumpUnnorm_pos_iff ξ

theorem profileRho_eq_zero_of_one_le {ξ : ℝ} (h : 1 ≤ |ξ|) : profileRho ξ = 0 := by
  unfold profileRho
  rw [bumpUnnorm_eq_zero_of_one_le h, mul_zero]

theorem profileRho_even (ξ : ℝ) : profileRho (-ξ) = profileRho ξ := by
  simp only [profileRho, bumpUnnorm_even]

theorem profileRho_continuous : Continuous profileRho :=
  continuous_const.mul bumpUnnorm_continuous

theorem profileRho_le (ξ : ℝ) : profileRho ξ ≤ 693 / 512 := by
  unfold profileRho bumpUnnorm
  split_ifs with h
  · have h1 : 1 - ξ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ξ]
    have h0 : 0 ≤ 1 - ξ ^ 2 := by nlinarith [abs_lt.mp h]
    have hpow : (1 - ξ ^ 2) ^ 5 ≤ 1 := by nlinarith [pow_le_pow_left₀ h0 h1 5]
    linarith
  · norm_num

theorem profileRho_hasDerivAt (ξ : ℝ) :
    HasDerivAt profileRho ((693 / 512 : ℝ) * bumpUnnormDeriv ξ) ξ :=
  (bumpUnnorm_hasDerivAt ξ).const_mul (693 / 512 : ℝ)

theorem integral_profileRho : ∫ ξ in (-1 : ℝ)..1, profileRho ξ = 1 := by
  unfold profileRho
  rw [intervalIntegral.integral_const_mul, integral_bumpUnnorm]
  norm_num

/-- Smooth monotone transition function `G(ξ) = ∫_{-1}^ξ ρ(t) dt`. -/
noncomputable def profileG (ξ : ℝ) : ℝ :=
  ∫ t in (-1 : ℝ)..ξ, profileRho t

theorem profileG_hasDerivAt (ξ : ℝ) : HasDerivAt profileG (profileRho ξ) ξ := by
  unfold profileG
  have hint : IntervalIntegrable profileRho MeasureTheory.volume (-1) ξ :=
    profileRho_continuous.intervalIntegrable _ _
  have hmeas : StronglyMeasurableAtFilter profileRho (nhds ξ) MeasureTheory.volume :=
    profileRho_continuous.stronglyMeasurableAtFilter MeasureTheory.volume (nhds ξ)
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas
    profileRho_continuous.continuousAt

theorem profileG_eq_zero_of_le_neg_one {ξ : ℝ} (h : ξ ≤ -1) : profileG ξ = 0 := by
  unfold profileG
  have hcongr : Set.EqOn profileRho (fun _ => (0 : ℝ)) (Set.uIcc (-1) ξ) := by
    intro t ht
    rw [Set.uIcc_of_ge h] at ht
    have hle : 1 ≤ |t| := by
      have : t ≤ -1 := ht.2
      exact le_trans (by linarith) (neg_le_abs t)
    exact profileRho_eq_zero_of_one_le hle
  rw [intervalIntegral.integral_congr hcongr]
  simp

theorem profileG_eq_one_of_one_le {ξ : ℝ} (h : 1 ≤ ξ) : profileG ξ = 1 := by
  unfold profileG
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (profileRho_continuous.intervalIntegrable (μ := MeasureTheory.volume) (-1) 1)
    (profileRho_continuous.intervalIntegrable (μ := MeasureTheory.volume) 1 ξ)
  rw [← hsplit, integral_profileRho]
  have hcongr : Set.EqOn profileRho (fun _ => (0 : ℝ)) (Set.uIcc 1 ξ) := by
    intro t ht
    rw [Set.uIcc_of_le h] at ht
    have hle : 1 ≤ |t| := le_trans ht.1 (le_abs_self t)
    exact profileRho_eq_zero_of_one_le hle
  rw [intervalIntegral.integral_congr hcongr]
  simp

theorem profileG_monotone : Monotone profileG := by
  intro a b hab
  unfold profileG
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (profileRho_continuous.intervalIntegrable (μ := MeasureTheory.volume) (-1) a)
    (profileRho_continuous.intervalIntegrable (μ := MeasureTheory.volume) a b)
  rw [← hsplit]
  have hnn : 0 ≤ ∫ t in a..b, profileRho t :=
    intervalIntegral.integral_nonneg hab (fun t _ => profileRho_nonneg t)
  linarith

theorem profileG_nonneg (ξ : ℝ) : 0 ≤ profileG ξ := by
  by_cases h : ξ ≤ -1
  · rw [profileG_eq_zero_of_le_neg_one h]
  · push Not at h
    calc (0 : ℝ) = profileG (-1) := (profileG_eq_zero_of_le_neg_one le_rfl).symm
      _ ≤ profileG ξ := profileG_monotone h.le

theorem profileG_le_one (ξ : ℝ) : profileG ξ ≤ 1 := by
  by_cases h : 1 ≤ ξ
  · rw [profileG_eq_one_of_one_le h]
  · push Not at h
    calc profileG ξ ≤ profileG 1 := profileG_monotone h.le
      _ = 1 := profileG_eq_one_of_one_le le_rfl

/-- Width profile `w(x) = (max 1 (min x (d - x)))^(2/5)`. -/
noncomputable def profileW (d x : ℝ) : ℝ :=
  (max 1 (min x (d - x))) ^ ((2 : ℝ) / 5)

theorem one_le_profileW (d x : ℝ) : 1 ≤ profileW d x :=
  Real.one_le_rpow (le_max_left 1 _) (by norm_num)

theorem profileW_pos (d x : ℝ) : 0 < profileW d x :=
  lt_of_lt_of_le zero_lt_one (one_le_profileW d x)

theorem profileW_symm (d x : ℝ) : profileW d (d - x) = profileW d x := by
  unfold profileW
  rw [sub_sub_cancel, min_comm]

theorem profileW_eq_one_of_le_one {d x : ℝ} (h : x ≤ 1) : profileW d x = 1 := by
  unfold profileW
  have : min x (d - x) ≤ 1 := le_trans (min_le_left _ _) h
  rw [max_eq_left this, Real.one_rpow]

theorem profileW_eq_one_of_ge_sub_one {d x : ℝ} (h : d - 1 ≤ x) : profileW d x = 1 := by
  rw [← profileW_symm d x]
  exact profileW_eq_one_of_le_one (by linarith)

/-- Flow potential `F(x, y) = G(y / w(x))` with exact cross-section boundary conditions. -/
noncomputable def profileF (d x y : ℝ) : ℝ :=
  profileG (y / profileW d x)

theorem profileF_nonneg (d x y : ℝ) : 0 ≤ profileF d x y :=
  profileG_nonneg _

theorem profileF_le_one (d x y : ℝ) : profileF d x y ≤ 1 :=
  profileG_le_one _

theorem profileF_eq_zero_of_le_neg_w {d x y : ℝ} (h : y ≤ -profileW d x) :
    profileF d x y = 0 := by
  apply profileG_eq_zero_of_le_neg_one
  rw [div_le_iff₀ (profileW_pos d x)]
  linarith

theorem profileF_eq_one_of_ge_w {d x y : ℝ} (h : profileW d x ≤ y) :
    profileF d x y = 1 := by
  apply profileG_eq_one_of_one_le
  rw [le_div_iff₀ (profileW_pos d x)]
  linarith

theorem profileF_hasDerivAt_y (d x y : ℝ) :
    HasDerivAt (fun y' => profileF d x y') (profileRho (y / profileW d x) / profileW d x) y := by
  unfold profileF
  have hy : HasDerivAt (fun y' : ℝ => y' / profileW d x) (1 / profileW d x) y := by
    simpa [id_eq] using (hasDerivAt_id y).div_const (profileW d x)
  have hcomp := (profileG_hasDerivAt (y / profileW d x)).comp y hy
  rw [← div_eq_mul_one_div] at hcomp
  exact hcomp

/-! ### 3. Real-distance two-end shifted sums and algebraic assembly -/

/-- Real-distance analogue of `SignedFlowGraph.rDist`: `1 + min(max(k, 0), max(d - k, 0))`. -/
def rDistReal (d : ℝ) (k : ℤ) : ℝ :=
  1 + min (max (k : ℝ) 0) (max (d - (k : ℝ)) 0)

theorem one_le_rDistReal (d : ℝ) (k : ℤ) : 1 ≤ rDistReal d k := by
  unfold rDistReal
  have : 0 ≤ min (max (k : ℝ) 0) (max (d - (k : ℝ)) 0) :=
    le_min (le_max_right _ _) (le_max_right _ _)
  linarith

theorem rDistReal_pos (d : ℝ) (k : ℤ) : 0 < rDistReal d k :=
  lt_of_lt_of_le zero_lt_one (one_le_rDistReal d k)

theorem rDist_floor_le_rDistReal {d : ℝ} (hd : 0 ≤ d) (k : ℤ) :
    SignedFlowGraph.rDist ⌊d⌋₊ k ≤ rDistReal d k := by
  unfold SignedFlowGraph.rDist rDistReal
  have hfl : (⌊d⌋₊ : ℝ) ≤ d := Nat.floor_le hd
  push_cast
  have hmin : min (max (k : ℝ) 0) (max ((⌊d⌋₊ : ℝ) - (k : ℝ)) 0) ≤
      min (max (k : ℝ) 0) (max (d - (k : ℝ)) 0) :=
    min_le_min_left _ (max_le_max_right _ (by linarith))
  linarith

/-- Uniform two-end shifted p-series bound for arbitrary **real** distance `d ≥ 2`. -/
theorem shifted_two_end_sum_le_real {p : ℝ} (hp : 1 < p) (pad : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 2 ≤ d →
      ∑ k ∈ Finset.Icc (-(pad : ℤ)) ((⌊d⌋₊ : ℤ) + pad), (rDistReal d k) ^ (-p) ≤ C := by
  obtain ⟨C, hC_pos, hC⟩ := SignedFlowGraph.shifted_two_end_sum_le hp pad
  refine ⟨C, hC_pos, fun d hd => ?_⟩
  have hle : ∑ k ∈ Finset.Icc (-(pad : ℤ)) ((⌊d⌋₊ : ℤ) + pad), (rDistReal d k) ^ (-p) ≤
      ∑ k ∈ Finset.Icc (-(pad : ℤ)) ((⌊d⌋₊ : ℤ) + pad),
        (SignedFlowGraph.rDist ⌊d⌋₊ k) ^ (-p) := by
    refine Finset.sum_le_sum fun k _ => ?_
    exact Real.rpow_le_rpow_of_nonpos (SignedFlowGraph.rDist_pos ⌊d⌋₊ k)
      (rDist_floor_le_rDistReal (by linarith) k) (by linarith)
  exact hle.trans (hC ⌊d⌋₊)

/-- Real-distance uniform sum (`p = 6/5, pad = 2`). -/
theorem uniform_sum_6_5_real :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 2 ≤ d →
      ∑ k ∈ Finset.Icc (-(2 : ℤ)) ((⌊d⌋₊ : ℤ) + 2), (rDistReal d k) ^ (-(6 : ℝ) / 5) ≤ C := by
  simpa [neg_div] using shifted_two_end_sum_le_real (p := (6 : ℝ) / 5) (by norm_num) 2

/-- Real-distance uniform sum (`p = 16/15, pad = 7`). -/
theorem uniform_sum_16_15_real :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 2 ≤ d →
      ∑ k ∈ Finset.Icc (-(7 : ℤ)) ((⌊d⌋₊ : ℤ) + 7), (rDistReal d k) ^ (-(16 : ℝ) / 15) ≤ C := by
  simpa [neg_div] using shifted_two_end_sum_le_real (p := (16 : ℝ) / 15) (by norm_num) 7

/-- Test function expression `φ = T_{xx,yy} + T_{yy,xx} - 2 T_{xy,xy}`. -/
def eq20_phi (Txx_yy Tyy_xx Txy_xy : ℝ) : ℝ :=
  Txx_yy + Tyy_xx - 2 * Txy_xy

/-- Pointwise algebraic identity for the symmetric rank-one-plus-half-identity tensor
`T = (χ ρ / √2) (I/2 + v ⊗ v)` paired with a unit edge normal `n = (-τy, τx)`. -/
theorem eq20_tensor_pairing_identity (χ ρ vx vy nx ny : ℝ) :
    let Txx := (χ * ρ / Real.sqrt 2) * (1 / 2 + vx ^ 2)
    let Txy := (χ * ρ / Real.sqrt 2) * (vx * vy)
    let Tyy := (χ * ρ / Real.sqrt 2) * (1 / 2 + vy ^ 2)
    Txx * nx ^ 2 + 2 * Txy * nx * ny + Tyy * ny ^ 2 =
      (χ * ρ / Real.sqrt 2) * ((nx ^ 2 + ny ^ 2) / 2 + (vx * nx + vy * ny) ^ 2) := by
  intro Txx Txy Tyy
  dsimp only [Txx, Txy, Tyy]
  ring

/-- Young `(4, 4/3)` absorption step derived from
`FejesToth.AlgebraicCore.eq22_young_4_4_3`. -/
theorem eq22_absorption_bound {c₀ D B : ℝ} (hc₀ : 0 < c₀) (hD : 0 ≤ D) (hB : 0 ≤ B) :
    B * D ^ ((1 : ℝ) / 4) ≤
      c₀ * D + (3 / 4 : ℝ) * (c₀ ^ (-(1 : ℝ) / 3)) * B ^ ((4 : ℝ) / 3) := by
  have ha_nn : 0 ≤ (4 * c₀) ^ ((1 : ℝ) / 4) * D ^ ((1 : ℝ) / 4) := by positivity
  have hb_nn : 0 ≤ (4 * c₀) ^ (-(1 : ℝ) / 4) * B := by positivity
  have hprod : ((4 * c₀) ^ ((1 : ℝ) / 4) * D ^ ((1 : ℝ) / 4)) *
      ((4 * c₀) ^ (-(1 : ℝ) / 4) * B) = B * D ^ ((1 : ℝ) / 4) := by
    have h4 : (4 * c₀) ^ ((1 : ℝ) / 4) * (4 * c₀) ^ (-(1 : ℝ) / 4) = 1 := by
      rw [← Real.rpow_add (by positivity : 0 < 4 * c₀)]
      norm_num
    calc ((4 * c₀) ^ ((1 : ℝ) / 4) * D ^ ((1 : ℝ) / 4)) * ((4 * c₀) ^ (-(1 : ℝ) / 4) * B)
        = ((4 * c₀) ^ ((1 : ℝ) / 4) * (4 * c₀) ^ (-(1 : ℝ) / 4)) * (B * D ^ ((1 : ℝ) / 4)) := by
            ring
      _ = B * D ^ ((1 : ℝ) / 4) := by rw [h4, one_mul]
  have hy := AlgebraicCore.eq22_young_4_4_3 ha_nn hb_nn
  rw [hprod] at hy
  have hA4 : ((4 * c₀) ^ ((1 : ℝ) / 4) * D ^ ((1 : ℝ) / 4)) ^ 4 / 4 = c₀ * D := by
    have h1 : ((4 * c₀) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = 4 * c₀ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 4 * c₀)]
      norm_num
    have h2 : (D ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = D := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hD]
      norm_num
    rw [mul_pow, h1, h2]
    ring
  have hB43 : 3 * ((4 * c₀) ^ (-(1 : ℝ) / 4) * B) ^ ((4 : ℝ) / 3) / 4 ≤
      (3 / 4 : ℝ) * (c₀ ^ (-(1 : ℝ) / 3)) * B ^ ((4 : ℝ) / 3) := by
    rw [Real.mul_rpow (by positivity) hB]
    have h1 : ((4 * c₀) ^ (-(1 : ℝ) / 4)) ^ ((4 : ℝ) / 3) = (4 * c₀) ^ (-(1 : ℝ) / 3) := by
      rw [← Real.rpow_mul (by positivity : 0 ≤ 4 * c₀)]
      norm_num
    rw [h1]
    have h2 : (4 * c₀) ^ (-(1 : ℝ) / 3) ≤ c₀ ^ (-(1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_nonpos hc₀ (by linarith) (by norm_num)
    have hBpow_nn : 0 ≤ B ^ ((4 : ℝ) / 3) := Real.rpow_nonneg hB _
    nlinarith
  linarith

/-- Algebraic length closure:
if `flowSum ≤ √2 * d + C_weak + C_wprime + C_abs` and `|flowSum - uB| ≤ C_end`,
then `uB ≤ √2 * d + (C_weak + C_wprime + C_abs + C_end)`. -/
theorem eq23_length_closure {uB flowSum d C_weak C_wprime C_abs C_end : ℝ}
    (hend : |flowSum - uB| ≤ C_end)
    (hupper : flowSum ≤ Real.sqrt 2 * d + C_weak + C_wprime + C_abs) :
    uB ≤ Real.sqrt 2 * d + (C_weak + C_wprime + C_abs + C_end) := by
  have := (abs_le.mp hend).1
  linarith

/-- **Master assembly lemma:**
given a uniform large-distance upper bound on `intrinsicDist` in standard frame `(0, !₂[d, 0])`
for `d > D₀`, combine `standard_frame_reduction`, `small_distance_branch`, and
`exists_path_of_intrinsicDist_le_add_one` to conclude `FejesToth.MainStatement` with an explicit
absolute constant `K = max (512 * D₀ + 1025) (K_large + 1)`. -/
theorem mainStatement_of_large_dist_bound {D₀ K_large : ℝ}
    (hD₀ : 0 ≤ D₀) (hK : 0 ≤ K_large)
    (hflow : ∀ (ι : Type u) (p : ι → Plane),
      LocallyFinite (fun i => Metric.closedBall (p i) 1) →
      (∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1) →
      ∀ d : ℝ, D₀ < d → twice p 0 → twice p (!₂[d, 0]) →
        ∃ (flowSum C_weak C_wprime C_abs C_end : ℝ),
          C_weak + C_wprime + C_abs + C_end ≤ K_large ∧
          |flowSum - uReal p 0 (!₂[d, 0])| ≤ C_end ∧
          flowSum ≤ Real.sqrt 2 * d + C_weak + C_wprime + C_abs) :
    MainStatement.{u} := by
  refine standard_frame_reduction D₀ K_large hD₀ hK ?_
  intro ι p hlf hcov d hd h0 hB
  obtain ⟨flowSum, C_weak, C_wprime, C_abs, C_end, hsum, hend, hupper⟩ :=
    hflow ι p hlf hcov d hd h0 hB
  have hu : uReal p 0 (!₂[d, 0]) ≤ Real.sqrt 2 * d + K_large := by
    have h := eq23_length_closure hend hupper
    linarith
  have hfin : intrinsicDist p 0 (!₂[d, 0]) ≠ ⊤ :=
    intrinsicDist_ne_top hlf hcov h0 hB
  have htoReal : intrinsicDist p 0 (!₂[d, 0]) = ENNReal.ofReal (uReal p 0 (!₂[d, 0])) :=
    (ENNReal.ofReal_toReal hfin).symm
  rw [htoReal]
  exact ENNReal.ofReal_le_ofReal hu

end FejesToth.SmoothProfile
