module

public import FejesToth.SmoothProfile
public import FejesToth.EdgeTypes
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-!
# Fejes-Toth Doubly Covered Plane: Degree-6 Smooth Cutoff Profile (`C⁵`), 1D FTC & Cofactor Divergence

This module constructs and proves unconditionally (for any real `d > 100`):
1. **Normalized `C⁵` kernel `g6 = c6 (1 - ξ²)₊⁶` (`c6 = 3003 / 2048`) and CDF `G6`**:
   - Global `HasDerivAt` for `g6, g6', g6'', g6''', g6⁴, g6⁵` via a single reusable lemma
     `hasDerivAt_cutoff_poly`, yielding `ContDiff ℝ 5 g6`.
   - Exact normalization `∫ ξ in (-1)..1, g6 ξ = 1`, evenness, nonnegativity, compact support.
   - `G6 t = ∫ ξ in (-1)..t, g6 ξ`: `0` on `(-∞, -1]`, `1` on `[1, ∞)`, monotone,
     `HasDerivAt G6 (g6 t) t`, `ContDiff ℝ 5 G6`.
2. **Smooth platform `zeta6`, cutoff `chi6`, and width `w6`**:
   - `zeta6 x = G6 (2 * x - 9)`: `0` on `(-∞, 4]`, `1` on `[5, ∞)`.
   - `chi6 d x = G6 (2 * x + 5) * G6 (2 * (d - x) + 5)`: `0` outside `[-3, d + 3]`,
     `1` on `[-2, d + 2]`, with bounded derivatives supported in `[-3, -2] ∪ [d + 2, d + 3]`.
   - `w6 d x = (1 + zeta6 x * zeta6 (d - x) * x * (d - x) / d) ^ (2/5)`:
     `1 ≤ w6 d x`, `w6 d x = 1` outside `(4, d - 4)`, `w6 d x ≤ (1 + d / 4) ^ (2/5)`,
     `w6 d x ≍ r_x ^ (2/5)`, and explicit decay bounds on `|w6'|`, `|w6''|`, `|w6'''|`.
3. **2D Potential `F6`, density `rho6`, and 1D FTC along any dual edge**:
   - `F6 d z = G6 (z 1 / w6 d (z 0))`, `rho6 d z = g6 (z 1 / w6 d (z 0)) / w6 d (z 0)`.
   - `eq16_edge_ftc`: exact 1D Fundamental Theorem of Calculus along any `e : VoronoiEdge S`.
4. **Symmetric Tensor `T6`, cofactor `A6 = cof T6`, and cofactor divergence formula for `√2 * φ6`**:
   - `B6 ξ = g6 ξ + ξ * g6' ξ`, `Cg6 ξ = 2 * g6 ξ + 4 * ξ * g6' ξ + ξ² * g6'' ξ`.
   - Exact differential identity `div (div (cof T6)) = phi6`, plus compact support,
     pointwise `|phi6|` decay bound, and trace integral bound.
-/

namespace FejesToth.SmoothProfileC6

open FejesToth
open scoped ENNReal

/-! ### Auxiliary reusable lemma for compactly supported polynomial cutoffs -/

/-- For any polynomial `q` (differentiable everywhere with derivative `q'`) and exponent `p ≥ 2`,
the cutoff function `ξ ↦ if |ξ| < 1 then q ξ * (1 - ξ²) ^ p else 0` is differentiable everywhere
on `ℝ` with derivative `ξ ↦ if |ξ| < 1 then (q' ξ * (1 - ξ²) - 2 * p * ξ * q ξ) * (1 - ξ²) ^ (p - 1) else 0`. -/
lemma hasDerivAt_cutoff_poly (q q' : ℝ → ℝ) (hq : ∀ x, HasDerivAt q (q' x) x)
    {p : ℕ} (hp : 2 ≤ p) (ξ : ℝ) :
    HasDerivAt (fun x => if |x| < 1 then q x * (1 - x ^ 2) ^ p else 0)
      (if |ξ| < 1 then (q' ξ * (1 - ξ ^ 2) - 2 * (p : ℝ) * ξ * q ξ) * (1 - ξ ^ 2) ^ (p - 1) else 0)
      ξ := by
  let f : ℝ → ℝ := fun x => if |x| < 1 then q x * (1 - x ^ 2) ^ p else 0
  change HasDerivAt f _ ξ
  by_cases h : |ξ| < 1
  · rw [ite_eq_left h]
    have hev : ∀ᶠ x in nhds ξ, f x = q x * (1 - x ^ 2) ^ p := by
      have hopen : IsOpen {x : ℝ | |x| < 1} := isOpen_lt continuous_abs continuous_const
      filter_upwards [hopen.mem_nhds h] with x hx
      simp only [f, ite_eq_left hx]
    have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * ξ) ξ := by
      have := (hasDerivAt_const ξ (1 : ℝ)).sub (hasDerivAt_pow 2 ξ)
      convert (by simpa [Pi.sub_def] using this) using 1
      ring
    have hpow : HasDerivAt (fun x : ℝ => (1 - x ^ 2) ^ p)
        ((p : ℝ) * (1 - ξ ^ 2) ^ (p - 1) * (-2 * ξ)) ξ := by
      have hp' := h1.pow p
      convert (by simpa [Pi.pow_def] using hp') using 1
      ring
    have hprod : HasDerivAt (fun x : ℝ => q x * (1 - x ^ 2) ^ p)
        ((q' ξ * (1 - ξ ^ 2) - 2 * (p : ℝ) * ξ * q ξ) * (1 - ξ ^ 2) ^ (p - 1)) ξ := by
      convert (hq ξ).mul hpow using 1
      cases p with
      | zero => omega
      | succ k => simp [pow_succ]; ring
    exact hprod.congr_of_eventuallyEq hev
  · rw [ite_eq_right h]
    by_cases hgt : 1 < |ξ|
    · have hev : ∀ᶠ x in nhds ξ, f x = 0 := by
        have hopen : IsOpen {x : ℝ | 1 < |x|} := isOpen_lt continuous_const continuous_abs
        filter_upwards [hopen.mem_nhds hgt] with x hx
        simp only [f, ite_eq_right (not_lt.mpr hx.le)]
      exact (hasDerivAt_const ξ (0 : ℝ)).congr_of_eventuallyEq hev
    · have habs : |ξ| = 1 := le_antisymm (not_lt.mp hgt) (not_lt.mp h)
      have hsq : ξ ^ 2 = 1 := by
        have : |ξ| ^ 2 = 1 := by rw [habs]; norm_num
        simpa [sq_abs] using this
      have hqcont : Continuous q := continuous_iff_continuousAt.mpr fun x => (hq x).continuousAt
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Set.Icc (-1 : ℝ) 1) hqcont.continuousOn
      have hM_nn : 0 ≤ M := le_trans (norm_nonneg (q 0)) (hM 0 ⟨by norm_num, by norm_num⟩)
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hbound : ∀ t : ℝ, ‖t⁻¹ • (f (ξ + t) - f ξ)‖ ≤
          M * |t| ^ (p - 1) * (2 + |t|) ^ p := by
        intro t
        have hf0 : f ξ = 0 := by simp only [f, ite_eq_right h]
        rw [hf0, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
        by_cases ht : t = 0
        · simp [ht]; positivity
        · have htpos : 0 < |t| := abs_pos.mpr ht
          by_cases hin : |ξ + t| < 1
          · have hmem : ξ + t ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hin.le
            have hqM : |q (ξ + t)| ≤ M := by
              simpa [Real.norm_eq_abs] using hM (ξ + t) hmem
            have hnn : 0 ≤ 1 - (ξ + t) ^ 2 := by have := abs_lt.mp hin; nlinarith
            have hfac : 1 - (ξ + t) ^ 2 = -t * (2 * ξ + t) := by linarith [hsq]
            have h2ξt : |2 * ξ + t| ≤ 2 + |t| := by
              calc |2 * ξ + t| ≤ |2 * ξ| + |t| := abs_add_le _ _
                _ = 2 * |ξ| + |t| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                _ = 2 + |t| := by rw [habs]; ring
            have hle : 1 - (ξ + t) ^ 2 ≤ |t| * (2 + |t|) := by
              calc 1 - (ξ + t) ^ 2 = |1 - (ξ + t) ^ 2| := (abs_of_nonneg hnn).symm
                _ = |-t * (2 * ξ + t)| := by rw [hfac]
                _ = |t| * |2 * ξ + t| := by rw [abs_mul, abs_neg]
                _ ≤ |t| * (2 + |t|) := mul_le_mul_of_nonneg_left h2ξt htpos.le
            have hpow : (1 - (ξ + t) ^ 2) ^ p ≤ (|t| * (2 + |t|)) ^ p :=
              pow_le_pow_left₀ hnn hle p
            simp only [f, ite_eq_left hin, abs_mul, abs_of_nonneg (pow_nonneg hnn p)]
            have hdiv : |t|⁻¹ * (|t| * (2 + |t|)) ^ p = |t| ^ (p - 1) * (2 + |t|) ^ p := by
              cases p with
              | zero => omega
              | succ k =>
                rw [mul_pow, pow_succ]
                simp only [Nat.add_sub_cancel]
                field_simp
            calc |t|⁻¹ * (|q (ξ + t)| * (1 - (ξ + t) ^ 2) ^ p)
                ≤ |t|⁻¹ * (M * (|t| * (2 + |t|)) ^ p) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul hqM hpow (pow_nonneg hnn p) hM_nn)
                    (inv_nonneg.mpr htpos.le)
              _ = M * (|t|⁻¹ * (|t| * (2 + |t|)) ^ p) := by ring
              _ = M * |t| ^ (p - 1) * (2 + |t|) ^ p := by rw [hdiv]; ring
          · simp only [f, ite_eq_right hin, abs_zero, mul_zero]
            positivity
      refine squeeze_zero_norm hbound ?_
      have hc : Continuous (fun t : ℝ => M * |t| ^ (p - 1) * (2 + |t|) ^ p) := by continuity
      have h0 : M * |(0 : ℝ)| ^ (p - 1) * (2 + |(0 : ℝ)|) ^ p = 0 := by
        have hp1 : p - 1 ≠ 0 := by omega
        simp [zero_pow hp1]
      simpa only [h0] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

/-! ### 1. Normalized `C⁵` kernel `g6 = c6 (1 - ξ²)₊⁶` and CDF `G6` -/

/-- Exact normalization constant `c₆ = 3003 / 2048` so `∫_{-1}^1 c₆ (1 - ξ²)⁶ dξ = 1`. -/
noncomputable def c6 : ℝ := 3003 / 2048

lemma c6_pos : 0 < c6 := by unfold c6; norm_num

/-- Normalized `C⁵` compactly supported kernel `g₆(ξ) = c₆ (1 - ξ²)₊⁶`. -/
noncomputable def g6 (ξ : ℝ) : ℝ :=
  if |ξ| < 1 then c6 * (1 - ξ ^ 2) ^ 6 else 0

/-- First derivative `g₆'(ξ) = -12 c₆ ξ (1 - ξ²)₊⁵`. -/
noncomputable def g6' (ξ : ℝ) : ℝ :=
  if |ξ| < 1 then c6 * (-12 * ξ) * (1 - ξ ^ 2) ^ 5 else 0

/-- Second derivative `g₆''(ξ) = c₆ (132 ξ² - 12) (1 - ξ²)₊⁴`. -/
noncomputable def g6'' (ξ : ℝ) : ℝ :=
  if |ξ| < 1 then c6 * (132 * ξ ^ 2 - 12) * (1 - ξ ^ 2) ^ 4 else 0

/-- Third derivative `g₆'''(ξ) = c₆ (-1320 ξ³ + 360 ξ) (1 - ξ²)₊³`. -/
noncomputable def g6''' (ξ : ℝ) : ℝ :=
  if |ξ| < 1 then c6 * (-1320 * ξ ^ 3 + 360 * ξ) * (1 - ξ ^ 2) ^ 3 else 0

/-- Fourth derivative `g₆''''(ξ) = c₆ (11880 ξ⁴ - 6480 ξ² + 360) (1 - ξ²)₊²`. -/
noncomputable def g6'''' (ξ : ℝ) : ℝ :=
  if |ξ| < 1 then c6 * (11880 * ξ ^ 4 - 6480 * ξ ^ 2 + 360) * (1 - ξ ^ 2) ^ 2 else 0

/-- Fifth derivative `g₆'''''(ξ) = c₆ (-95040 ξ⁵ + 86400 ξ³ - 14400 ξ) (1 - ξ²)₊`. -/
noncomputable def g6''''' (ξ : ℝ) : ℝ :=
  if |ξ| < 1 then c6 * (-95040 * ξ ^ 5 + 86400 * ξ ^ 3 - 14400 * ξ) * (1 - ξ ^ 2) else 0

theorem g6_nonneg (ξ : ℝ) : 0 ≤ g6 ξ := by
  unfold g6
  split_ifs with h
  · have hnn : 0 ≤ 1 - ξ ^ 2 := by have := abs_lt.mp h; nlinarith
    exact mul_nonneg c6_pos.le (pow_nonneg hnn 6)
  · exact le_rfl

theorem g6_pos_iff (ξ : ℝ) : 0 < g6 ξ ↔ |ξ| < 1 := by
  unfold g6
  split_ifs with h
  · constructor
    · intro _; exact h
    · intro _
      have hpos : 0 < 1 - ξ ^ 2 := by have := abs_lt.mp h; nlinarith
      exact mul_pos c6_pos (pow_pos hpos 6)
  · constructor
    · intro h0; linarith
    · intro hlt; exact absurd hlt h

theorem g6_eq_zero_of_one_le {ξ : ℝ} (h : 1 ≤ |ξ|) : g6 ξ = 0 := by
  unfold g6; rw [ite_eq_right (not_lt.mpr h)]

theorem g6'_eq_zero_of_one_le {ξ : ℝ} (h : 1 ≤ |ξ|) : g6' ξ = 0 := by
  unfold g6'; rw [ite_eq_right (not_lt.mpr h)]

theorem g6''_eq_zero_of_one_le {ξ : ℝ} (h : 1 ≤ |ξ|) : g6'' ξ = 0 := by
  unfold g6''; rw [ite_eq_right (not_lt.mpr h)]

theorem g6'''_eq_zero_of_one_le {ξ : ℝ} (h : 1 ≤ |ξ|) : g6''' ξ = 0 := by
  unfold g6'''; rw [ite_eq_right (not_lt.mpr h)]

theorem g6_even (ξ : ℝ) : g6 (-ξ) = g6 ξ := by
  simp only [g6, abs_neg, neg_sq]

theorem hasDerivAt_g6 (ξ : ℝ) : HasDerivAt g6 (g6' ξ) ξ := by
  have h := hasDerivAt_cutoff_poly (fun _ => c6) (fun _ => 0)
    (fun x => hasDerivAt_const x c6) (by norm_num : 2 ≤ 6) ξ
  convert h using 1
  · funext x; unfold g6; rfl
  · unfold g6'
    split_ifs <;> ring

theorem hasDerivAt_g6' (ξ : ℝ) : HasDerivAt g6' (g6'' ξ) ξ := by
  have h := hasDerivAt_cutoff_poly (fun x => c6 * (-12 * x)) (fun _ => c6 * (-12))
    (fun x => by simpa using ((hasDerivAt_id x).const_mul (-12 : ℝ)).const_mul c6)
    (by norm_num : 2 ≤ 5) ξ
  convert h using 1
  · funext x; unfold g6'; rfl
  · unfold g6''
    split_ifs <;> ring

theorem hasDerivAt_g6'' (ξ : ℝ) : HasDerivAt g6'' (g6''' ξ) ξ := by
  have h := hasDerivAt_cutoff_poly
    (fun x => c6 * (132 * x ^ 2 - 12))
    (fun x => c6 * (264 * x))
    (fun x => by
      have h1 : HasDerivAt (fun y : ℝ => 132 * y ^ 2) (264 * x) x := by
        convert (hasDerivAt_pow 2 x).const_mul (132 : ℝ) using 1; ring
      have h2 : HasDerivAt (fun y : ℝ => 132 * y ^ 2 - 12) (264 * x) x := by
        convert h1.sub (hasDerivAt_const x (12 : ℝ)) using 1; ring
      exact h2.const_mul c6)
    (by norm_num : 2 ≤ 4) ξ
  convert h using 1
  · funext x; unfold g6''; rfl
  · unfold g6'''
    split_ifs <;> ring

theorem hasDerivAt_g6''' (ξ : ℝ) : HasDerivAt g6''' (g6'''' ξ) ξ := by
  have h := hasDerivAt_cutoff_poly
    (fun x => c6 * (-1320 * x ^ 3 + 360 * x))
    (fun x => c6 * (-3960 * x ^ 2 + 360))
    (fun x => by
      have h1 : HasDerivAt (fun y : ℝ => -1320 * y ^ 3) (-3960 * x ^ 2) x := by
        convert (hasDerivAt_pow 3 x).const_mul (-1320 : ℝ) using 1; ring
      have h2 : HasDerivAt (fun y : ℝ => 360 * y) (360 : ℝ) x := by
        simpa [id_eq, mul_one] using (hasDerivAt_id x).const_mul (360 : ℝ)
      exact (h1.add h2).const_mul c6)
    (by norm_num : 2 ≤ 3) ξ
  convert h using 1
  · funext x; unfold g6'''; rfl
  · unfold g6''''
    split_ifs <;> ring

theorem hasDerivAt_g6'''' (ξ : ℝ) : HasDerivAt g6'''' (g6''''' ξ) ξ := by
  have h := hasDerivAt_cutoff_poly
    (fun x => c6 * (11880 * x ^ 4 - 6480 * x ^ 2 + 360))
    (fun x => c6 * (47520 * x ^ 3 - 12960 * x))
    (fun x => by
      have h1 : HasDerivAt (fun y : ℝ => 11880 * y ^ 4) (47520 * x ^ 3) x := by
        convert (hasDerivAt_pow 4 x).const_mul (11880 : ℝ) using 1; ring
      have h2 : HasDerivAt (fun y : ℝ => 6480 * y ^ 2) (12960 * x) x := by
        convert (hasDerivAt_pow 2 x).const_mul (6480 : ℝ) using 1; ring
      have h3 : HasDerivAt (fun y : ℝ => 11880 * y ^ 4 - 6480 * y ^ 2 + 360)
          (47520 * x ^ 3 - 12960 * x) x := by
        convert (h1.sub h2).add (hasDerivAt_const x (360 : ℝ)) using 1; ring
      exact h3.const_mul c6)
    (by norm_num : 2 ≤ 2) ξ
  convert h using 1
  · funext x; unfold g6''''; rfl
  · unfold g6'''''
    split_ifs <;> ring

theorem continuous_g6 : Continuous g6 :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_g6 x).continuousAt

theorem continuous_g6' : Continuous g6' :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_g6' x).continuousAt

theorem continuous_g6'' : Continuous g6'' :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_g6'' x).continuousAt

theorem continuous_g6''' : Continuous g6''' :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_g6''' x).continuousAt

theorem continuous_g6'''' : Continuous g6'''' :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_g6'''' x).continuousAt

theorem continuous_g6''''' : Continuous g6''''' := by
  have heq : g6''''' = fun ξ =>
      c6 * (-95040 * ξ ^ 5 + 86400 * ξ ^ 3 - 14400 * ξ) * max 0 (1 - ξ ^ 2) := by
    funext ξ
    unfold g6'''''
    split_ifs with h
    · have hnn : 0 ≤ 1 - ξ ^ 2 := by have := abs_lt.mp h; nlinarith
      rw [max_eq_right hnn]
    · push Not at h
      have hle : 1 - ξ ^ 2 ≤ 0 := by rcases le_abs.mp h with hp | hn <;> nlinarith
      rw [max_eq_left hle, mul_zero]
  rw [heq]
  have hp : Continuous (fun ξ : ℝ => c6 * (-95040 * ξ ^ 5 + 86400 * ξ ^ 3 - 14400 * ξ)) := by
    continuity
  have hm : Continuous (fun ξ : ℝ => max (0 : ℝ) (1 - ξ ^ 2)) :=
    continuous_const.max (continuous_const.sub (continuous_pow 2))
  exact hp.mul hm

theorem contDiff_g6 : ContDiff ℝ 5 g6 := by
  rw [show (5 : WithTop ℕ∞) = (4 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x => (hasDerivAt_g6 x).differentiableAt, ?_, ?_⟩
  · simp
  · have hd : deriv g6 = g6' := funext fun x => (hasDerivAt_g6 x).deriv
    rw [hd, show ((4 : ℕ) : WithTop ℕ∞) = (3 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun x => (hasDerivAt_g6' x).differentiableAt, ?_, ?_⟩
    · simp
    · have hd1 : deriv g6' = g6'' := funext fun x => (hasDerivAt_g6' x).deriv
      rw [hd1, show ((3 : ℕ) : WithTop ℕ∞) = (2 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
      refine ⟨fun x => (hasDerivAt_g6'' x).differentiableAt, ?_, ?_⟩
      · simp
      · have hd2 : deriv g6'' = g6''' := funext fun x => (hasDerivAt_g6'' x).deriv
        rw [hd2, show ((2 : ℕ) : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
        refine ⟨fun x => (hasDerivAt_g6''' x).differentiableAt, ?_, ?_⟩
        · simp
        · have hd3 : deriv g6''' = g6'''' := funext fun x => (hasDerivAt_g6''' x).deriv
          rw [hd3, show ((1 : ℕ) : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
          refine ⟨fun x => (hasDerivAt_g6'''' x).differentiableAt, ?_, ?_⟩
          · simp
          · have hd4 : deriv g6'''' = g6''''' := funext fun x => (hasDerivAt_g6'''' x).deriv
            rw [hd4]
            exact contDiff_zero.mpr continuous_g6'''''

/-- Exact normalization `∫_{-1}^1 g₆(ξ) dξ = 1`. -/
theorem integral_g6 : ∫ ξ in (-1 : ℝ)..1, g6 ξ = 1 := by
  have heq : Set.EqOn g6 (fun ξ : ℝ => c6 * (1 - ξ ^ 2) ^ 6) (Set.uIcc (-1) 1) := by
    intro ξ hξ
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hξ
    unfold g6
    by_cases h : |ξ| < 1
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      have habs : |ξ| = 1 := le_antisymm (abs_le.mpr hξ) (not_lt.mp h)
      have hsq : ξ ^ 2 = 1 := by
        have : |ξ| ^ 2 = 1 := by rw [habs]; norm_num
        simpa [sq_abs] using this
      dsimp only
      rw [hsq]; norm_num
  rw [intervalIntegral.integral_congr heq]
  let P : ℝ → ℝ := fun x =>
    c6 * (x - 2 * x ^ 3 + 3 * x ^ 5 - 20 / 7 * x ^ 7 + 5 / 3 * x ^ 9 -
          6 / 11 * x ^ 11 + 1 / 13 * x ^ 13)
  have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt P (c6 * (1 - x ^ 2) ^ 6) x := by
    intro x _
    have h1 := hasDerivAt_id x
    have h3 : HasDerivAt (fun y : ℝ => 2 * y ^ 3) (6 * x ^ 2) x := by
      convert (hasDerivAt_pow 3 x).const_mul (2 : ℝ) using 1; ring
    have h5 : HasDerivAt (fun y : ℝ => 3 * y ^ 5) (15 * x ^ 4) x := by
      convert (hasDerivAt_pow 5 x).const_mul (3 : ℝ) using 1; ring
    have h7 : HasDerivAt (fun y : ℝ => 20 / 7 * y ^ 7) (20 * x ^ 6) x := by
      convert (hasDerivAt_pow 7 x).const_mul (20 / 7 : ℝ) using 1; ring
    have h9 : HasDerivAt (fun y : ℝ => 5 / 3 * y ^ 9) (15 * x ^ 8) x := by
      convert (hasDerivAt_pow 9 x).const_mul (5 / 3 : ℝ) using 1; ring
    have h11 : HasDerivAt (fun y : ℝ => 6 / 11 * y ^ 11) (6 * x ^ 10) x := by
      convert (hasDerivAt_pow 11 x).const_mul (6 / 11 : ℝ) using 1; ring
    have h13 : HasDerivAt (fun y : ℝ => 1 / 13 * y ^ 13) (x ^ 12) x := by
      convert (hasDerivAt_pow 13 x).const_mul (1 / 13 : ℝ) using 1; ring
    have hall := (((((h1.sub h3).add h5).sub h7).add h9).sub h11).add h13
    have hval : 1 - 6 * x ^ 2 + 15 * x ^ 4 - 20 * x ^ 6 + 15 * x ^ 8 - 6 * x ^ 10 + x ^ 12 =
        (1 - x ^ 2) ^ 6 := by ring
    rw [hval] at hall
    exact hall.const_mul c6
  have hint : IntervalIntegrable (fun x : ℝ => c6 * (1 - x ^ 2) ^ 6)
      MeasureTheory.volume (-1) 1 :=
    (by continuity : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [P, c6]
  norm_num

/-- Smooth monotone transition function `G₆(t) = ∫_{-1}^t g₆(ξ) dξ`. -/
noncomputable def G6 (t : ℝ) : ℝ :=
  ∫ ξ in (-1 : ℝ)..t, g6 ξ

theorem hasDerivAt_G6 (t : ℝ) : HasDerivAt G6 (g6 t) t := by
  unfold G6
  have hint : IntervalIntegrable g6 MeasureTheory.volume (-1) t :=
    continuous_g6.intervalIntegrable _ _
  have hmeas : StronglyMeasurableAtFilter g6 (nhds t) MeasureTheory.volume :=
    continuous_g6.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t)
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas continuous_g6.continuousAt

theorem G6_eq_zero_of_le_neg_one {t : ℝ} (h : t ≤ -1) : G6 t = 0 := by
  unfold G6
  have hcongr : Set.EqOn g6 (fun _ => (0 : ℝ)) (Set.uIcc (-1) t) := by
    intro ξ hξ
    rw [Set.uIcc_of_ge h] at hξ
    exact g6_eq_zero_of_one_le (le_trans (by linarith [hξ.2]) (neg_le_abs ξ))
  rw [intervalIntegral.integral_congr hcongr]
  simp

theorem G6_eq_one_of_one_le {t : ℝ} (h : 1 ≤ t) : G6 t = 1 := by
  unfold G6
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (continuous_g6.intervalIntegrable (μ := MeasureTheory.volume) (-1) 1)
    (continuous_g6.intervalIntegrable (μ := MeasureTheory.volume) 1 t)
  rw [← hsplit, integral_g6]
  have hcongr : Set.EqOn g6 (fun _ => (0 : ℝ)) (Set.uIcc 1 t) := by
    intro ξ hξ
    rw [Set.uIcc_of_le h] at hξ
    exact g6_eq_zero_of_one_le (le_trans hξ.1 (le_abs_self ξ))
  rw [intervalIntegral.integral_congr hcongr]
  simp

theorem G6_monotone : Monotone G6 := by
  intro a b hab
  unfold G6
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (continuous_g6.intervalIntegrable (μ := MeasureTheory.volume) (-1) a)
    (continuous_g6.intervalIntegrable (μ := MeasureTheory.volume) a b)
  rw [← hsplit]
  have hnn : 0 ≤ ∫ ξ in a..b, g6 ξ :=
    intervalIntegral.integral_nonneg hab (fun ξ _ => g6_nonneg ξ)
  linarith

theorem G6_nonneg (t : ℝ) : 0 ≤ G6 t := by
  by_cases h : t ≤ -1
  · rw [G6_eq_zero_of_le_neg_one h]
  · push Not at h
    calc (0 : ℝ) = G6 (-1) := (G6_eq_zero_of_le_neg_one le_rfl).symm
      _ ≤ G6 t := G6_monotone h.le

theorem G6_le_one (t : ℝ) : G6 t ≤ 1 := by
  by_cases h : 1 ≤ t
  · rw [G6_eq_one_of_one_le h]
  · push Not at h
    calc G6 t ≤ G6 1 := G6_monotone h.le
      _ = 1 := G6_eq_one_of_one_le le_rfl

theorem contDiff_G6 : ContDiff ℝ 5 G6 := by
  rw [show (5 : WithTop ℕ∞) = (4 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x => (hasDerivAt_G6 x).differentiableAt, by simp, ?_⟩
  have hd : deriv G6 = g6 := funext fun x => (hasDerivAt_G6 x).deriv
  rw [hd]
  exact contDiff_g6.of_le (by norm_num)

/-! ### Pointwise uniform bounds on `g6`, `g6'`, `g6''`, `g6'''` -/

theorem abs_g6_le (ξ : ℝ) : g6 ξ ≤ c6 := by
  unfold g6
  split_ifs with h
  · have hnn : 0 ≤ 1 - ξ ^ 2 := by have := abs_lt.mp h; nlinarith
    have hle : 1 - ξ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ξ]
    have hpow : (1 - ξ ^ 2) ^ 6 ≤ 1 := by simpa using pow_le_pow_left₀ hnn hle 6
    nlinarith [c6_pos]
  · exact c6_pos.le

theorem abs_g6'_le (ξ : ℝ) : |g6' ξ| ≤ 12 * c6 := by
  unfold g6'
  split_ifs with h
  · have hnn : 0 ≤ 1 - ξ ^ 2 := by have := abs_lt.mp h; nlinarith
    have hle : 1 - ξ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ξ]
    have hpow : (1 - ξ ^ 2) ^ 5 ≤ 1 := by simpa using pow_le_pow_left₀ hnn hle 5
    rw [abs_mul, abs_mul, abs_of_pos c6_pos, abs_of_nonneg (pow_nonneg hnn 5),
        abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
    have habs : |ξ| ≤ 1 := h.le
    calc c6 * (12 * |ξ|) * (1 - ξ ^ 2) ^ 5
        ≤ c6 * (12 * 1) * 1 := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left (by linarith) c6_pos.le
          · exact hpow
          · exact pow_nonneg hnn 5
          · exact mul_nonneg c6_pos.le (by norm_num)
      _ = 12 * c6 := by ring
  · simp [c6_pos.le]

theorem abs_g6''_le (ξ : ℝ) : |g6'' ξ| ≤ 132 * c6 := by
  unfold g6''
  split_ifs with h
  · have hnn : 0 ≤ 1 - ξ ^ 2 := by have := abs_lt.mp h; nlinarith
    have hle : 1 - ξ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ξ]
    have hpow : (1 - ξ ^ 2) ^ 4 ≤ 1 := by simpa using pow_le_pow_left₀ hnn hle 4
    have hq : |132 * ξ ^ 2 - 12| ≤ 132 := by
      have : ξ ^ 2 ≤ 1 := by have := abs_lt.mp h; nlinarith
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg ξ]
    rw [abs_mul, abs_mul, abs_of_pos c6_pos, abs_of_nonneg (pow_nonneg hnn 4)]
    calc c6 * |132 * ξ ^ 2 - 12| * (1 - ξ ^ 2) ^ 4
        ≤ c6 * 132 * 1 := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hq c6_pos.le
          · exact hpow
          · exact pow_nonneg hnn 4
          · exact mul_nonneg c6_pos.le (by norm_num)
      _ = 132 * c6 := by ring
  · simp [c6_pos.le]

theorem abs_g6'''_le (ξ : ℝ) : |g6''' ξ| ≤ 1680 * c6 := by
  unfold g6'''
  split_ifs with h
  · have hnn : 0 ≤ 1 - ξ ^ 2 := by have := abs_lt.mp h; nlinarith
    have hle : 1 - ξ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ξ]
    have hpow : (1 - ξ ^ 2) ^ 3 ≤ 1 := by simpa using pow_le_pow_left₀ hnn hle 3
    have habs : |ξ| ≤ 1 := h.le
    have hq : |-1320 * ξ ^ 3 + 360 * ξ| ≤ 1680 := by
      have h3 : |ξ ^ 3| ≤ 1 := by rw [abs_pow]; simpa using pow_le_pow_left₀ (abs_nonneg ξ) habs 3
      calc |-1320 * ξ ^ 3 + 360 * ξ|
          ≤ |-1320 * ξ ^ 3| + |360 * ξ| := abs_add_le _ _
        _ = 1320 * |ξ ^ 3| + 360 * |ξ| := by
            rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1320),
                abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 360)]
        _ ≤ 1680 := by linarith
    rw [abs_mul, abs_mul, abs_of_pos c6_pos, abs_of_nonneg (pow_nonneg hnn 3)]
    calc c6 * |-1320 * ξ ^ 3 + 360 * ξ| * (1 - ξ ^ 2) ^ 3
        ≤ c6 * 1680 * 1 := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hq c6_pos.le
          · exact hpow
          · exact pow_nonneg hnn 3
          · exact mul_nonneg c6_pos.le (by norm_num)
      _ = 1680 * c6 := by ring
  · simp [c6_pos.le]

/-! ### 2. Smooth platform `zeta6`, cutoff `chi6`, and width `w6` -/

/-- Smooth ramp `ζ(x) = G₆(2x - 9)`: `0` on `(-∞, 4]`, `1` on `[5, ∞)`. -/
noncomputable def zeta6 (x : ℝ) : ℝ := G6 (2 * x - 9)

noncomputable def zeta6' (x : ℝ) : ℝ := 2 * g6 (2 * x - 9)
noncomputable def zeta6'' (x : ℝ) : ℝ := 4 * g6' (2 * x - 9)
noncomputable def zeta6''' (x : ℝ) : ℝ := 8 * g6'' (2 * x - 9)

theorem zeta6_eq_zero_of_le_four {x : ℝ} (h : x ≤ 4) : zeta6 x = 0 :=
  G6_eq_zero_of_le_neg_one (by linarith)

theorem zeta6_eq_one_of_five_le {x : ℝ} (h : 5 ≤ x) : zeta6 x = 1 :=
  G6_eq_one_of_one_le (by linarith)

theorem zeta6_nonneg (x : ℝ) : 0 ≤ zeta6 x := G6_nonneg _
theorem zeta6_le_one (x : ℝ) : zeta6 x ≤ 1 := G6_le_one _

private lemma hasDerivAt_comp_real {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' (f x)) :
    HasDerivAt (fun y : ℝ => g (f y)) (g' * f') x :=
  hg.comp x hf

private lemma hasDerivAt_zeta_arg (x : ℝ) :
    HasDerivAt (fun y : ℝ => 2 * y - 9) 2 x := by
  have h1 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
    simpa [id_eq, mul_one] using (hasDerivAt_id x).const_mul (2 : ℝ)
  have h2 := h1.sub (hasDerivAt_const x (9 : ℝ))
  simpa [Pi.sub_def] using h2

theorem hasDerivAt_zeta6 (x : ℝ) : HasDerivAt zeta6 (zeta6' x) x := by
  have hc := hasDerivAt_comp_real (hasDerivAt_zeta_arg x) (hasDerivAt_G6 (2 * x - 9))
  have hval : zeta6' x = g6 (2 * x - 9) * 2 := by unfold zeta6'; ring
  rw [hval]
  exact hc

theorem hasDerivAt_zeta6' (x : ℝ) : HasDerivAt zeta6' (zeta6'' x) x := by
  have hc := (hasDerivAt_comp_real (hasDerivAt_zeta_arg x) (hasDerivAt_g6 (2 * x - 9))).const_mul (2 : ℝ)
  have hval : zeta6'' x = 2 * (g6' (2 * x - 9) * 2) := by unfold zeta6''; ring
  rw [hval]
  exact hc

theorem hasDerivAt_zeta6'' (x : ℝ) : HasDerivAt zeta6'' (zeta6''' x) x := by
  have hc := (hasDerivAt_comp_real (hasDerivAt_zeta_arg x) (hasDerivAt_g6' (2 * x - 9))).const_mul (4 : ℝ)
  have hval : zeta6''' x = 4 * (g6'' (2 * x - 9) * 2) := by unfold zeta6'''; ring
  rw [hval]
  exact hc

theorem zeta6'_eq_zero_outside {x : ℝ} (h : x ≤ 4 ∨ 5 ≤ x) : zeta6' x = 0 := by
  unfold zeta6'
  have : 1 ≤ |2 * x - 9| := by
    rcases h with h1 | h2
    · exact le_trans (by linarith) (neg_le_abs _)
    · exact le_trans (by linarith) (le_abs_self _)
  rw [g6_eq_zero_of_one_le this, mul_zero]

theorem zeta6''_eq_zero_outside {x : ℝ} (h : x ≤ 4 ∨ 5 ≤ x) : zeta6'' x = 0 := by
  unfold zeta6''
  have : 1 ≤ |2 * x - 9| := by
    rcases h with h1 | h2
    · exact le_trans (by linarith) (neg_le_abs _)
    · exact le_trans (by linarith) (le_abs_self _)
  rw [g6'_eq_zero_of_one_le this, mul_zero]

theorem zeta6'''_eq_zero_outside {x : ℝ} (h : x ≤ 4 ∨ 5 ≤ x) : zeta6''' x = 0 := by
  unfold zeta6'''
  have : 1 ≤ |2 * x - 9| := by
    rcases h with h1 | h2
    · exact le_trans (by linarith) (neg_le_abs _)
    · exact le_trans (by linarith) (le_abs_self _)
  rw [g6''_eq_zero_of_one_le this, mul_zero]

theorem abs_zeta6'_le (x : ℝ) : |zeta6' x| ≤ 2 * c6 := by
  unfold zeta6'
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (g6_nonneg _)]
  linarith [abs_g6_le (2 * x - 9)]

theorem abs_zeta6''_le (x : ℝ) : |zeta6'' x| ≤ 48 * c6 := by
  unfold zeta6''
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith [abs_g6'_le (2 * x - 9)]

theorem abs_zeta6'''_le (x : ℝ) : |zeta6''' x| ≤ 1056 * c6 := by
  unfold zeta6'''
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  linarith [abs_g6''_le (2 * x - 9)]

/-- Smooth cutoff `χ(x) = G₆(2x + 5) * G₆(2(d - x) + 5)`: supported in `[-3, d + 3]`,
identically `1` on `[-2, d + 2]`. -/
noncomputable def chi6 (d x : ℝ) : ℝ :=
  G6 (2 * x + 5) * G6 (2 * (d - x) + 5)

noncomputable def chi6' (d x : ℝ) : ℝ :=
  2 * g6 (2 * x + 5) * G6 (2 * (d - x) + 5) -
    2 * G6 (2 * x + 5) * g6 (2 * (d - x) + 5)

noncomputable def chi6'' (d x : ℝ) : ℝ :=
  4 * g6' (2 * x + 5) * G6 (2 * (d - x) + 5) -
    8 * g6 (2 * x + 5) * g6 (2 * (d - x) + 5) +
    4 * G6 (2 * x + 5) * g6' (2 * (d - x) + 5)

theorem chi6_nonneg (d x : ℝ) : 0 ≤ chi6 d x :=
  mul_nonneg (G6_nonneg _) (G6_nonneg _)

theorem chi6_le_one (d x : ℝ) : chi6 d x ≤ 1 := by
  unfold chi6
  nlinarith [G6_nonneg (2 * x + 5), G6_le_one (2 * x + 5),
             G6_nonneg (2 * (d - x) + 5), G6_le_one (2 * (d - x) + 5)]

theorem chi6_eq_zero_of_le {d x : ℝ} (h : x ≤ -3) : chi6 d x = 0 := by
  unfold chi6
  rw [G6_eq_zero_of_le_neg_one (by linarith), zero_mul]

theorem chi6_eq_zero_of_ge {d x : ℝ} (h : d + 3 ≤ x) : chi6 d x = 0 := by
  unfold chi6
  rw [G6_eq_zero_of_le_neg_one (t := 2 * (d - x) + 5) (by linarith), mul_zero]

theorem chi6_eq_one_on_Icc {d x : ℝ} (hlo : -2 ≤ x) (hhi : x ≤ d + 2) : chi6 d x = 1 := by
  unfold chi6
  rw [G6_eq_one_of_one_le (by linarith), G6_eq_one_of_one_le (by linarith), mul_one]

private lemma hasDerivAt_chi_arg1 (x : ℝ) :
    HasDerivAt (fun y : ℝ => 2 * y + 5) 2 x := by
  have h1 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
    simpa [id_eq, mul_one] using (hasDerivAt_id x).const_mul (2 : ℝ)
  have h2 := h1.add (hasDerivAt_const x (5 : ℝ))
  simpa [Pi.add_def] using h2

private lemma hasDerivAt_chi_arg2 (d x : ℝ) :
    HasDerivAt (fun y : ℝ => 2 * (d - y) + 5) (-2) x := by
  have hsub : HasDerivAt (fun y : ℝ => d - y) (-1) x := by
    have := (hasDerivAt_const x d).sub (hasDerivAt_id x)
    simpa [Pi.sub_def] using this
  have h2 := (hsub.const_mul (2 : ℝ)).add (hasDerivAt_const x (5 : ℝ))
  have hfeq : ((fun y : ℝ => 2 * (d - y)) + fun _ : ℝ => (5 : ℝ)) =
      fun y : ℝ => 2 * (d - y) + 5 := rfl
  have hveq : 2 * (-1 : ℝ) + 0 = -2 := by norm_num
  exact hfeq ▸ hveq ▸ h2

theorem hasDerivAt_chi6 (d x : ℝ) : HasDerivAt (chi6 d) (chi6' d x) x := by
  have hc1 := hasDerivAt_comp_real (hasDerivAt_chi_arg1 x) (hasDerivAt_G6 (2 * x + 5))
  have hc2 := hasDerivAt_comp_real (hasDerivAt_chi_arg2 d x) (hasDerivAt_G6 (2 * (d - x) + 5))
  have hm := hc1.mul hc2
  have hval : chi6' d x = g6 (2 * x + 5) * 2 * G6 (2 * (d - x) + 5) +
      G6 (2 * x + 5) * (g6 (2 * (d - x) + 5) * (-2)) := by
    unfold chi6'; ring
  rw [hval]
  exact hm

theorem hasDerivAt_chi6' (d x : ℝ) : HasDerivAt (chi6' d) (chi6'' d x) x := by
  have hG1 := hasDerivAt_comp_real (hasDerivAt_chi_arg1 x) (hasDerivAt_G6 (2 * x + 5))
  have hG2 := hasDerivAt_comp_real (hasDerivAt_chi_arg2 d x) (hasDerivAt_G6 (2 * (d - x) + 5))
  have hg1 := hasDerivAt_comp_real (hasDerivAt_chi_arg1 x) (hasDerivAt_g6 (2 * x + 5))
  have hg2 := hasDerivAt_comp_real (hasDerivAt_chi_arg2 d x) (hasDerivAt_g6 (2 * (d - x) + 5))
  have hs := ((hg1.const_mul (2 : ℝ)).mul hG2).sub ((hG1.const_mul (2 : ℝ)).mul hg2)
  have hval : chi6'' d x = (2 * (g6' (2 * x + 5) * 2) * G6 (2 * (d - x) + 5) +
      2 * g6 (2 * x + 5) * (g6 (2 * (d - x) + 5) * (-2))) -
      (2 * (g6 (2 * x + 5) * 2) * g6 (2 * (d - x) + 5) +
      2 * G6 (2 * x + 5) * (g6' (2 * (d - x) + 5) * (-2))) := by
    unfold chi6''; ring
  have hfeq : chi6' d =
      (fun y => 2 * g6 (2 * y + 5)) * (fun y => G6 (2 * (d - y) + 5)) -
      (fun y => 2 * G6 (2 * y + 5)) * (fun y => g6 (2 * (d - y) + 5)) := by
    funext y; simp only [Pi.sub_apply, Pi.mul_apply, chi6']
  rw [hfeq, hval]
  exact hs

/-- Explicit third derivative of `chi6`. -/
noncomputable def chi6''' (d x : ℝ) : ℝ :=
  8 * g6'' (2 * x + 5) * G6 (2 * (d - x) + 5) -
    24 * g6' (2 * x + 5) * g6 (2 * (d - x) + 5) +
    24 * g6 (2 * x + 5) * g6' (2 * (d - x) + 5) -
    8 * G6 (2 * x + 5) * g6'' (2 * (d - x) + 5)

theorem hasDerivAt_chi6'' (d x : ℝ) : HasDerivAt (chi6'' d) (chi6''' d x) x := by
  have hG1 := hasDerivAt_comp_real (hasDerivAt_chi_arg1 x) (hasDerivAt_G6 (2 * x + 5))
  have hG2 := hasDerivAt_comp_real (hasDerivAt_chi_arg2 d x) (hasDerivAt_G6 (2 * (d - x) + 5))
  have hg1 := hasDerivAt_comp_real (hasDerivAt_chi_arg1 x) (hasDerivAt_g6 (2 * x + 5))
  have hg2 := hasDerivAt_comp_real (hasDerivAt_chi_arg2 d x) (hasDerivAt_g6 (2 * (d - x) + 5))
  have hg1' := hasDerivAt_comp_real (hasDerivAt_chi_arg1 x) (hasDerivAt_g6' (2 * x + 5))
  have hg2' := hasDerivAt_comp_real (hasDerivAt_chi_arg2 d x) (hasDerivAt_g6' (2 * (d - x) + 5))
  have h1 := (hg1'.const_mul (4 : ℝ)).mul hG2
  have h2 := (hg1.const_mul (8 : ℝ)).mul hg2
  have h3 := (hG1.const_mul (4 : ℝ)).mul hg2'
  have hs := (h1.sub h2).add h3
  have hfeq : chi6'' d =
      (((fun y => 4 * g6' (2 * y + 5)) * (fun y => G6 (2 * (d - y) + 5)) -
      (fun y => 8 * g6 (2 * y + 5)) * (fun y => g6 (2 * (d - y) + 5))) +
      (fun y => 4 * G6 (2 * y + 5)) * (fun y => g6' (2 * (d - y) + 5))) := by
    funext y; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, chi6'']
  have hval : chi6''' d x = (4 * (g6'' (2 * x + 5) * 2) * G6 (2 * (d - x) + 5) +
      4 * g6' (2 * x + 5) * (g6 (2 * (d - x) + 5) * (-2))) -
      (8 * (g6' (2 * x + 5) * 2) * g6 (2 * (d - x) + 5) +
      8 * g6 (2 * x + 5) * (g6' (2 * (d - x) + 5) * (-2))) +
      (4 * (g6 (2 * x + 5) * 2) * g6' (2 * (d - x) + 5) +
      4 * G6 (2 * x + 5) * (g6'' (2 * (d - x) + 5) * (-2))) := by
    unfold chi6'''; ring
  rw [hfeq, hval]
  exact hs

theorem chi6'_eq_zero_on_Icc {d x : ℝ} (hlo : -2 ≤ x) (hhi : x ≤ d + 2) :
    chi6' d x = 0 := by
  unfold chi6'
  rw [g6_eq_zero_of_one_le (ξ := 2 * x + 5) (le_trans (by linarith) (le_abs_self _)),
      g6_eq_zero_of_one_le (ξ := 2 * (d - x) + 5) (le_trans (by linarith) (le_abs_self _))]
  ring

theorem chi6''_eq_zero_on_Icc {d x : ℝ} (hlo : -2 ≤ x) (hhi : x ≤ d + 2) :
    chi6'' d x = 0 := by
  unfold chi6''
  rw [g6_eq_zero_of_one_le (ξ := 2 * x + 5) (le_trans (by linarith) (le_abs_self _)),
      g6_eq_zero_of_one_le (ξ := 2 * (d - x) + 5) (le_trans (by linarith) (le_abs_self _)),
      g6'_eq_zero_of_one_le (ξ := 2 * x + 5) (le_trans (by linarith) (le_abs_self _)),
      g6'_eq_zero_of_one_le (ξ := 2 * (d - x) + 5) (le_trans (by linarith) (le_abs_self _))]
  ring

theorem chi6'''_eq_zero_on_Icc {d x : ℝ} (hlo : -2 ≤ x) (hhi : x ≤ d + 2) :
    chi6''' d x = 0 := by
  unfold chi6'''
  rw [g6_eq_zero_of_one_le (ξ := 2 * x + 5) (le_trans (by linarith) (le_abs_self _)),
      g6_eq_zero_of_one_le (ξ := 2 * (d - x) + 5) (le_trans (by linarith) (le_abs_self _)),
      g6'_eq_zero_of_one_le (ξ := 2 * x + 5) (le_trans (by linarith) (le_abs_self _)),
      g6'_eq_zero_of_one_le (ξ := 2 * (d - x) + 5) (le_trans (by linarith) (le_abs_self _)),
      g6''_eq_zero_of_one_le (ξ := 2 * x + 5) (le_trans (by linarith) (le_abs_self _)),
      g6''_eq_zero_of_one_le (ξ := 2 * (d - x) + 5) (le_trans (by linarith) (le_abs_self _))]
  ring

theorem chi6'_eq_zero_outside {d x : ℝ} (hd : 0 < d) (h : x ≤ -3 ∨ d + 3 ≤ x) :
    chi6' d x = 0 := by
  unfold chi6'
  rcases h with h1 | h2
  · rw [g6_eq_zero_of_one_le (ξ := 2 * x + 5) (le_trans (by linarith) (neg_le_abs _)),
        g6_eq_zero_of_one_le (ξ := 2 * (d - x) + 5) (le_trans (by linarith) (le_abs_self _))]
    ring
  · rw [g6_eq_zero_of_one_le (ξ := 2 * x + 5) (le_trans (by linarith) (le_abs_self _)),
        g6_eq_zero_of_one_le (ξ := 2 * (d - x) + 5) (le_trans (by linarith) (neg_le_abs _))]
    ring

theorem chi6''_eq_zero_outside {d x : ℝ} (hd : 0 < d) (h : x ≤ -3 ∨ d + 3 ≤ x) :
    chi6'' d x = 0 := by
  unfold chi6''
  rcases h with h1 | h2
  · rw [g6_eq_zero_of_one_le (ξ := 2 * x + 5) (le_trans (by linarith) (neg_le_abs _)),
        g6_eq_zero_of_one_le (ξ := 2 * (d - x) + 5) (le_trans (by linarith) (le_abs_self _)),
        g6'_eq_zero_of_one_le (ξ := 2 * x + 5) (le_trans (by linarith) (neg_le_abs _)),
        g6'_eq_zero_of_one_le (ξ := 2 * (d - x) + 5) (le_trans (by linarith) (le_abs_self _))]
    ring
  · rw [g6_eq_zero_of_one_le (ξ := 2 * x + 5) (le_trans (by linarith) (le_abs_self _)),
        g6_eq_zero_of_one_le (ξ := 2 * (d - x) + 5) (le_trans (by linarith) (neg_le_abs _)),
        g6'_eq_zero_of_one_le (ξ := 2 * x + 5) (le_trans (by linarith) (le_abs_self _)),
        g6'_eq_zero_of_one_le (ξ := 2 * (d - x) + 5) (le_trans (by linarith) (neg_le_abs _))]
    ring

theorem chi6'''_eq_zero_outside {d x : ℝ} (hd : 0 < d) (h : x ≤ -3 ∨ d + 3 ≤ x) :
    chi6''' d x = 0 := by
  unfold chi6'''
  rcases h with h1 | h2
  · rw [g6_eq_zero_of_one_le (ξ := 2 * x + 5) (le_trans (by linarith) (neg_le_abs _)),
        g6_eq_zero_of_one_le (ξ := 2 * (d - x) + 5) (le_trans (by linarith) (le_abs_self _)),
        g6'_eq_zero_of_one_le (ξ := 2 * x + 5) (le_trans (by linarith) (neg_le_abs _)),
        g6'_eq_zero_of_one_le (ξ := 2 * (d - x) + 5) (le_trans (by linarith) (le_abs_self _)),
        g6''_eq_zero_of_one_le (ξ := 2 * x + 5) (le_trans (by linarith) (neg_le_abs _)),
        g6''_eq_zero_of_one_le (ξ := 2 * (d - x) + 5) (le_trans (by linarith) (le_abs_self _))]
    ring
  · rw [g6_eq_zero_of_one_le (ξ := 2 * x + 5) (le_trans (by linarith) (le_abs_self _)),
        g6_eq_zero_of_one_le (ξ := 2 * (d - x) + 5) (le_trans (by linarith) (neg_le_abs _)),
        g6'_eq_zero_of_one_le (ξ := 2 * x + 5) (le_trans (by linarith) (le_abs_self _)),
        g6'_eq_zero_of_one_le (ξ := 2 * (d - x) + 5) (le_trans (by linarith) (neg_le_abs _)),
        g6''_eq_zero_of_one_le (ξ := 2 * x + 5) (le_trans (by linarith) (le_abs_self _)),
        g6''_eq_zero_of_one_le (ξ := 2 * (d - x) + 5) (le_trans (by linarith) (neg_le_abs _))]
    ring

theorem abs_chi6'_le (d x : ℝ) : |chi6' d x| ≤ 4 * c6 := by
  unfold chi6'
  have h1 : |2 * g6 (2 * x + 5) * G6 (2 * (d - x) + 5)| ≤ 2 * c6 := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (g6_nonneg _)) (G6_nonneg _))]
    calc 2 * g6 (2 * x + 5) * G6 (2 * (d - x) + 5)
        ≤ 2 * c6 * 1 := by
          apply mul_le_mul
          · linarith [abs_g6_le (2 * x + 5)]
          · exact G6_le_one _
          · exact G6_nonneg _
          · exact mul_nonneg (by norm_num) c6_pos.le
      _ = 2 * c6 := by ring
  have h2 : |2 * G6 (2 * x + 5) * g6 (2 * (d - x) + 5)| ≤ 2 * c6 := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (G6_nonneg _)) (g6_nonneg _))]
    calc 2 * G6 (2 * x + 5) * g6 (2 * (d - x) + 5)
        ≤ 2 * 1 * c6 := by
          apply mul_le_mul
          · linarith [G6_le_one (2 * x + 5)]
          · exact abs_g6_le _
          · exact g6_nonneg _
          · positivity
      _ = 2 * c6 := by ring
  calc |2 * g6 (2 * x + 5) * G6 (2 * (d - x) + 5) -
          2 * G6 (2 * x + 5) * g6 (2 * (d - x) + 5)|
      ≤ |2 * g6 (2 * x + 5) * G6 (2 * (d - x) + 5)| +
          |2 * G6 (2 * x + 5) * g6 (2 * (d - x) + 5)| := abs_sub _ _
    _ ≤ 4 * c6 := by linarith

theorem abs_chi6''_le (d x : ℝ) : |chi6'' d x| ≤ 112 * c6 := by
  unfold chi6''
  set a := 4 * g6' (2 * x + 5) * G6 (2 * (d - x) + 5)
  set b := 8 * g6 (2 * x + 5) * g6 (2 * (d - x) + 5)
  set c := 4 * G6 (2 * x + 5) * g6' (2 * (d - x) + 5)
  have h1 : |a| ≤ 48 * c6 := by
    rw [show a = 4 * g6' (2 * x + 5) * G6 (2 * (d - x) + 5) from rfl,
        abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_nonneg (G6_nonneg _)]
    calc 4 * |g6' (2 * x + 5)| * G6 (2 * (d - x) + 5)
        ≤ 4 * (12 * c6) * 1 := by
          apply mul_le_mul
          · linarith [abs_g6'_le (2 * x + 5)]
          · exact G6_le_one _
          · exact G6_nonneg _
          · exact mul_nonneg (by norm_num) (mul_nonneg (by norm_num) c6_pos.le)
      _ = 48 * c6 := by ring
  have hc6_le : c6 ≤ 2 := by unfold c6; norm_num
  have h2 : |b| ≤ 16 * c6 := by
    rw [show b = 8 * g6 (2 * x + 5) * g6 (2 * (d - x) + 5) from rfl,
        abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (g6_nonneg _)) (g6_nonneg _))]
    calc 8 * g6 (2 * x + 5) * g6 (2 * (d - x) + 5)
        ≤ 8 * c6 * c6 := by
          apply mul_le_mul
          · linarith [abs_g6_le (2 * x + 5)]
          · exact abs_g6_le _
          · exact g6_nonneg _
          · exact mul_nonneg (by norm_num) c6_pos.le
      _ ≤ 8 * c6 * 2 := mul_le_mul_of_nonneg_left hc6_le (mul_nonneg (by norm_num) c6_pos.le)
      _ = 16 * c6 := by ring
  have h3 : |c| ≤ 48 * c6 := by
    rw [show c = 4 * G6 (2 * x + 5) * g6' (2 * (d - x) + 5) from rfl,
        abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_nonneg (G6_nonneg _)]
    calc 4 * G6 (2 * x + 5) * |g6' (2 * (d - x) + 5)|
        ≤ 4 * 1 * (12 * c6) := by
          apply mul_le_mul
          · linarith [G6_le_one (2 * x + 5)]
          · exact abs_g6'_le _
          · exact abs_nonneg _
          · norm_num
      _ = 48 * c6 := by ring
  have htri1 : |a - b + c| ≤ |a - b| + |c| := abs_add_le (a - b) c
  have htri2 : |a - b| ≤ |a| + |b| := abs_sub a b
  linarith

theorem abs_chi6'''_le (d x : ℝ) : |chi6''' d x| ≤ 3264 * c6 := by
  unfold chi6'''
  have hc6_le : c6 ≤ 2 := by unfold c6; norm_num
  have h1 : |8 * g6'' (2 * x + 5) * G6 (2 * (d - x) + 5)| ≤ 1056 * c6 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
        abs_of_nonneg (G6_nonneg _)]
    calc 8 * |g6'' (2 * x + 5)| * G6 (2 * (d - x) + 5)
        ≤ 8 * (132 * c6) * 1 := by
          apply mul_le_mul
          · linarith [abs_g6''_le (2 * x + 5)]
          · exact G6_le_one _
          · exact G6_nonneg _
          · exact mul_nonneg (by norm_num) (mul_nonneg (by norm_num) c6_pos.le)
      _ = 1056 * c6 := by ring
  have h2 : |24 * g6' (2 * x + 5) * g6 (2 * (d - x) + 5)| ≤ 576 * c6 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24),
        abs_of_nonneg (g6_nonneg _)]
    calc 24 * |g6' (2 * x + 5)| * g6 (2 * (d - x) + 5)
        ≤ 24 * (12 * c6) * c6 := by
          apply mul_le_mul
          · linarith [abs_g6'_le (2 * x + 5)]
          · exact abs_g6_le _
          · exact g6_nonneg _
          · exact mul_nonneg (by norm_num) (mul_nonneg (by norm_num) c6_pos.le)
      _ ≤ 24 * (12 * c6) * 2 := by nlinarith [c6_pos]
      _ = 576 * c6 := by ring
  have h3 : |24 * g6 (2 * x + 5) * g6' (2 * (d - x) + 5)| ≤ 576 * c6 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24),
        abs_of_nonneg (g6_nonneg _)]
    calc 24 * g6 (2 * x + 5) * |g6' (2 * (d - x) + 5)|
        ≤ 24 * c6 * (12 * c6) := by
          apply mul_le_mul
          · linarith [abs_g6_le (2 * x + 5)]
          · exact abs_g6'_le _
          · exact abs_nonneg _
          · exact mul_nonneg (by norm_num) c6_pos.le
      _ ≤ 24 * 2 * (12 * c6) := by nlinarith [c6_pos]
      _ = 576 * c6 := by ring
  have h4 : |8 * G6 (2 * x + 5) * g6'' (2 * (d - x) + 5)| ≤ 1056 * c6 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
        abs_of_nonneg (G6_nonneg _)]
    calc 8 * G6 (2 * x + 5) * |g6'' (2 * (d - x) + 5)|
        ≤ 8 * 1 * (132 * c6) := by
          apply mul_le_mul
          · linarith [G6_le_one (2 * x + 5)]
          · exact abs_g6''_le _
          · exact abs_nonneg _
          · positivity
      _ = 1056 * c6 := by ring
  have ha := abs_sub (8 * g6'' (2 * x + 5) * G6 (2 * (d - x) + 5) -
      24 * g6' (2 * x + 5) * g6 (2 * (d - x) + 5) +
      24 * g6 (2 * x + 5) * g6' (2 * (d - x) + 5))
      (8 * G6 (2 * x + 5) * g6'' (2 * (d - x) + 5))
  have hb := abs_add_le (8 * g6'' (2 * x + 5) * G6 (2 * (d - x) + 5) -
      24 * g6' (2 * x + 5) * g6 (2 * (d - x) + 5))
      (24 * g6 (2 * x + 5) * g6' (2 * (d - x) + 5))
  have hc := abs_sub (8 * g6'' (2 * x + 5) * G6 (2 * (d - x) + 5))
      (24 * g6' (2 * x + 5) * g6 (2 * (d - x) + 5))
  linarith

/-- Base function `h₆(x) = 1 + ζ(x) ζ(d - x) x (d - x) / d` inside `w₆ = h₆^(2/5)`. -/
noncomputable def h6 (d x : ℝ) : ℝ :=
  1 + zeta6 x * zeta6 (d - x) * x * (d - x) / d

/-- Width profile `w₆(x) = h₆(x)^(2/5)`. -/
noncomputable def w6 (d x : ℝ) : ℝ :=
  (h6 d x) ^ ((2 : ℝ) / 5)

/-- Distance scale `r_x = 1 + min(max(x, 0), max(d - x, 0))`. -/
def rx (d x : ℝ) : ℝ :=
  1 + min (max x 0) (max (d - x) 0)

theorem one_le_rx (d x : ℝ) : 1 ≤ rx d x := by
  unfold rx
  have : 0 ≤ min (max x 0) (max (d - x) 0) :=
    le_min (le_max_right _ _) (le_max_right _ _)
  linarith

theorem rx_pos (d x : ℝ) : 0 < rx d x :=
  lt_of_lt_of_le zero_lt_one (one_le_rx d x)

theorem h6_symm (d x : ℝ) : h6 d (d - x) = h6 d x := by
  unfold h6; rw [sub_sub_cancel]; ring

theorem w6_symm (d x : ℝ) : w6 d (d - x) = w6 d x := by
  unfold w6; rw [h6_symm]

theorem h6_eq_one_of_le_four {d x : ℝ} (h : x ≤ 4) : h6 d x = 1 := by
  unfold h6; rw [zeta6_eq_zero_of_le_four h]; ring

theorem h6_eq_one_of_ge_sub_four {d x : ℝ} (h : d - 4 ≤ x) : h6 d x = 1 := by
  rw [← h6_symm d x]; exact h6_eq_one_of_le_four (by linarith)

theorem one_le_h6 {d x : ℝ} (hd : 0 < d) : 1 ≤ h6 d x := by
  by_cases h1 : x ≤ 4
  · rw [h6_eq_one_of_le_four h1]
  · by_cases h2 : d - 4 ≤ x
    · rw [h6_eq_one_of_ge_sub_four h2]
    · push Not at h1 h2
      unfold h6
      have hterm : 0 ≤ zeta6 x * zeta6 (d - x) * x * (d - x) / d :=
        div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (zeta6_nonneg _) (zeta6_nonneg _))
          (by linarith)) (by linarith)) hd.le
      linarith

theorem h6_pos {d x : ℝ} (hd : 0 < d) : 0 < h6 d x :=
  lt_of_lt_of_le zero_lt_one (one_le_h6 hd)

theorem one_le_w6 {d x : ℝ} (hd : 0 < d) : 1 ≤ w6 d x :=
  Real.one_le_rpow (one_le_h6 hd) (by norm_num)

theorem w6_pos {d x : ℝ} (hd : 0 < d) : 0 < w6 d x :=
  lt_of_lt_of_le zero_lt_one (one_le_w6 hd)

theorem w6_eq_one_of_le_four {d x : ℝ} (h : x ≤ 4) : w6 d x = 1 := by
  unfold w6; rw [h6_eq_one_of_le_four h, Real.one_rpow]

theorem w6_eq_one_of_ge_sub_four {d x : ℝ} (h : d - 4 ≤ x) : w6 d x = 1 := by
  unfold w6; rw [h6_eq_one_of_ge_sub_four h, Real.one_rpow]

theorem h6_le_quarter {d x : ℝ} (hd : 0 < d) : h6 d x ≤ 1 + d / 4 := by
  by_cases h1 : x ≤ 4
  · rw [h6_eq_one_of_le_four h1]; linarith
  · by_cases h2 : d - 4 ≤ x
    · rw [h6_eq_one_of_ge_sub_four h2]; linarith
    · push Not at h1 h2
      unfold h6
      have hz : zeta6 x * zeta6 (d - x) ≤ 1 := by
        nlinarith [zeta6_nonneg x, zeta6_le_one x, zeta6_nonneg (d - x), zeta6_le_one (d - x)]
      have hprod : x * (d - x) ≤ d ^ 2 / 4 := by nlinarith [sq_nonneg (x - d / 2)]
      have hfrac : zeta6 x * zeta6 (d - x) * x * (d - x) / d ≤ d / 4 := by
        rw [div_le_iff₀ hd]
        calc zeta6 x * zeta6 (d - x) * x * (d - x)
            = (zeta6 x * zeta6 (d - x)) * (x * (d - x)) := by ring
          _ ≤ 1 * (x * (d - x)) := mul_le_mul_of_nonneg_right hz (by nlinarith)
          _ = x * (d - x) := one_mul _
          _ ≤ d ^ 2 / 4 := hprod
          _ = d / 4 * d := by ring
      linarith

theorem w6_le_quarter {d x : ℝ} (hd : 0 < d) :
    w6 d x ≤ (1 + d / 4) ^ ((2 : ℝ) / 5) :=
  Real.rpow_le_rpow (h6_pos hd).le (h6_le_quarter hd) (by norm_num)

theorem h6_le_rx {d x : ℝ} (hd : 0 < d) : h6 d x ≤ rx d x := by
  by_cases h1 : x ≤ 4
  · rw [h6_eq_one_of_le_four h1]; exact one_le_rx d x
  · by_cases h2 : d - 4 ≤ x
    · rw [h6_eq_one_of_ge_sub_four h2]; exact one_le_rx d x
    · push Not at h1 h2
      unfold h6 rx
      have hz : zeta6 x * zeta6 (d - x) ≤ 1 := by
        nlinarith [zeta6_nonneg x, zeta6_le_one x, zeta6_nonneg (d - x), zeta6_le_one (d - x)]
      have hx_le : x * (d - x) / d ≤ x := by
        rw [div_le_iff₀ hd]; nlinarith
      have hdx_le : x * (d - x) / d ≤ d - x := by
        rw [div_le_iff₀ hd]; nlinarith
      have hmin : x * (d - x) / d ≤ min (max x 0) (max (d - x) 0) :=
        le_min (le_trans hx_le (le_max_left _ _)) (le_trans hdx_le (le_max_left _ _))
      have hmul : zeta6 x * zeta6 (d - x) * x * (d - x) / d ≤ x * (d - x) / d := by
        rw [div_le_div_iff_of_pos_right hd]
        calc zeta6 x * zeta6 (d - x) * x * (d - x)
            = (zeta6 x * zeta6 (d - x)) * (x * (d - x)) := by ring
          _ ≤ 1 * (x * (d - x)) := mul_le_mul_of_nonneg_right hz (by nlinarith)
          _ = x * (d - x) := one_mul _
      linarith

theorem rx_div_six_le_h6 {d x : ℝ} (hd : 100 < d) : rx d x / 6 ≤ h6 d x := by
  by_cases h1 : x ≤ 5
  · have hr_le : rx d x ≤ 6 := by
      unfold rx
      have hmin : min (max x 0) (max (d - x) 0) ≤ 5 :=
        le_trans (min_le_left _ _) (max_le h1 (by norm_num))
      linarith
    linarith [one_le_h6 (x := x) (show 0 < d by linarith)]
  · by_cases h2 : d - 5 ≤ x
    · have hr_le : rx d x ≤ 6 := by
        unfold rx
        have hmin : min (max x 0) (max (d - x) 0) ≤ 5 :=
          le_trans (min_le_right _ _) (max_le (by linarith) (by norm_num))
        linarith
      linarith [one_le_h6 (x := x) (show 0 < d by linarith)]
    · push Not at h1 h2
      unfold h6 rx
      rw [zeta6_eq_one_of_five_le h1.le, zeta6_eq_one_of_five_le (by linarith)]
      by_cases hmid : x ≤ d / 2
      · have hmin_eq : min (max x 0) (max (d - x) 0) = x := by
          rw [max_eq_left (by linarith), max_eq_left (by linarith), min_eq_left (by linarith)]
        rw [hmin_eq]
        have : x / 2 ≤ x * (d - x) / d := by
          rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
        have : 1 * 1 * x * (d - x) / d = x * (d - x) / d := by ring
        linarith
      · push Not at hmid
        have hmin_eq : min (max x 0) (max (d - x) 0) = d - x := by
          rw [max_eq_left (by linarith), max_eq_left (by linarith), min_eq_right (by linarith)]
        rw [hmin_eq]
        have : (d - x) / 2 ≤ x * (d - x) / d := by
          rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
        have : 1 * 1 * x * (d - x) / d = x * (d - x) / d := by ring
        linarith

/-- Explicit first derivative of `h₆`. -/
noncomputable def h6' (d x : ℝ) : ℝ :=
  ((zeta6' x * zeta6 (d - x) - zeta6 x * zeta6' (d - x)) * x * (d - x) +
    zeta6 x * zeta6 (d - x) * (d - 2 * x)) / d

/-- Explicit second derivative of `h₆`. -/
noncomputable def h6'' (d x : ℝ) : ℝ :=
  ((zeta6'' x * zeta6 (d - x) - 2 * zeta6' x * zeta6' (d - x) +
      zeta6 x * zeta6'' (d - x)) * x * (d - x) +
    2 * (zeta6' x * zeta6 (d - x) - zeta6 x * zeta6' (d - x)) * (d - 2 * x) -
    2 * zeta6 x * zeta6 (d - x)) / d

/-- Explicit third derivative of `h₆`. -/
noncomputable def h6''' (d x : ℝ) : ℝ :=
  ((zeta6''' x * zeta6 (d - x) - 3 * zeta6'' x * zeta6' (d - x) +
      3 * zeta6' x * zeta6'' (d - x) - zeta6 x * zeta6''' (d - x)) * x * (d - x) +
    3 * (zeta6'' x * zeta6 (d - x) - 2 * zeta6' x * zeta6' (d - x) +
      zeta6 x * zeta6'' (d - x)) * (d - 2 * x) -
    6 * (zeta6' x * zeta6 (d - x) - zeta6 x * zeta6' (d - x))) / d

private lemma hasDerivAt_sub_id (d x : ℝ) :
    HasDerivAt (fun y : ℝ => d - y) (-1) x := by
  simpa [Pi.sub_def] using (hasDerivAt_const x d).sub (hasDerivAt_id x)

private lemma hasDerivAt_quad (d x : ℝ) :
    HasDerivAt (fun y : ℝ => y * (d - y)) (d - 2 * x) x := by
  have h := (hasDerivAt_id x).mul (hasDerivAt_sub_id d x)
  have hval : 1 * (d - x) + id x * (-1) = d - 2 * x := by simp only [id_eq]; ring
  exact hval ▸ h

private lemma hasDerivAt_quad' (d x : ℝ) :
    HasDerivAt (fun y : ℝ => d - 2 * y) (-2) x := by
  have h2 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
    simpa [id_eq, mul_one] using (hasDerivAt_id x).const_mul (2 : ℝ)
  have h := (hasDerivAt_const x d).sub h2
  have hval : (0 : ℝ) - 2 = -2 := by norm_num
  exact hval ▸ h

theorem hasDerivAt_h6 (d x : ℝ) : HasDerivAt (h6 d) (h6' d x) x := by
  have hz1 := hasDerivAt_zeta6 x
  have hz2 : HasDerivAt (fun y : ℝ => zeta6 (d - y)) (-zeta6' (d - x)) x := by
    have h := (hasDerivAt_zeta6 (d - x)).comp x (hasDerivAt_sub_id d x)
    have hval : zeta6' (d - x) * (-1) = -zeta6' (d - x) := by ring
    exact hval ▸ h
  have hq := hasDerivAt_quad d x
  have hfull := (hasDerivAt_const x (1 : ℝ)).add (((hz1.mul hz2).mul hq).div_const d)
  have hfeq : ((fun _ : ℝ => (1 : ℝ)) +
      fun y : ℝ => ((zeta6 * fun y => zeta6 (d - y)) * fun y => y * (d - y)) y / d) = h6 d := by
    funext y; simp only [Pi.add_apply, Pi.mul_apply, h6]; ring
  have hveq : 0 + ((zeta6' x * zeta6 (d - x) + zeta6 x * -zeta6' (d - x)) * (x * (d - x)) +
      (zeta6 * fun y => zeta6 (d - y)) x * (d - 2 * x)) / d = h6' d x := by
    simp only [Pi.mul_apply, h6']; ring
  exact hfeq ▸ hveq ▸ hfull

theorem hasDerivAt_h6' (d x : ℝ) : HasDerivAt (h6' d) (h6'' d x) x := by
  have hz1 := hasDerivAt_zeta6 x
  have hz1' := hasDerivAt_zeta6' x
  have hz2 : HasDerivAt (fun y : ℝ => zeta6 (d - y)) (-zeta6' (d - x)) x := by
    have h := (hasDerivAt_zeta6 (d - x)).comp x (hasDerivAt_sub_id d x)
    have hval : zeta6' (d - x) * (-1) = -zeta6' (d - x) := by ring
    exact hval ▸ h
  have hz2' : HasDerivAt (fun y : ℝ => zeta6' (d - y)) (-zeta6'' (d - x)) x := by
    have h := (hasDerivAt_zeta6' (d - x)).comp x (hasDerivAt_sub_id d x)
    have hval : zeta6'' (d - x) * (-1) = -zeta6'' (d - x) := by ring
    exact hval ▸ h
  have hq := hasDerivAt_quad d x
  have hq' := hasDerivAt_quad' d x
  have hA := (hz1'.mul hz2).sub (hz1.mul hz2')
  have hB := hz1.mul hz2
  have hdiv := ((hA.mul hq).add (hB.mul hq')).div_const d
  have hfeq : (fun y : ℝ => ((((zeta6' * fun y => zeta6 (d - y)) -
      zeta6 * fun y => zeta6' (d - y)) * fun y => y * (d - y)) +
      (zeta6 * fun y => zeta6 (d - y)) * fun y => d - 2 * y) y / d) = h6' d := by
    funext y; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, h6']; ring
  have hveq : ((zeta6'' x * zeta6 (d - x) + zeta6' x * -zeta6' (d - x) -
        (zeta6' x * zeta6' (d - x) + zeta6 x * -zeta6'' (d - x))) * (x * (d - x)) +
      ((zeta6' * fun y => zeta6 (d - y)) - zeta6 * fun y => zeta6' (d - y)) x * (d - 2 * x) +
      ((zeta6' x * zeta6 (d - x) + zeta6 x * -zeta6' (d - x)) * (d - 2 * x) +
        (zeta6 * fun y => zeta6 (d - y)) x * -2)) / d = h6'' d x := by
    simp only [Pi.sub_apply, Pi.mul_apply, h6'']; ring
  exact hfeq ▸ hveq ▸ hdiv

theorem hasDerivAt_h6'' (d x : ℝ) : HasDerivAt (h6'' d) (h6''' d x) x := by
  have hz1 := hasDerivAt_zeta6 x
  have hz1' := hasDerivAt_zeta6' x
  have hz1'' := hasDerivAt_zeta6'' x
  have hz2 : HasDerivAt (fun y : ℝ => zeta6 (d - y)) (-zeta6' (d - x)) x := by
    have h := (hasDerivAt_zeta6 (d - x)).comp x (hasDerivAt_sub_id d x)
    have hval : zeta6' (d - x) * (-1) = -zeta6' (d - x) := by ring
    exact hval ▸ h
  have hz2' : HasDerivAt (fun y : ℝ => zeta6' (d - y)) (-zeta6'' (d - x)) x := by
    have h := (hasDerivAt_zeta6' (d - x)).comp x (hasDerivAt_sub_id d x)
    have hval : zeta6'' (d - x) * (-1) = -zeta6'' (d - x) := by ring
    exact hval ▸ h
  have hz2'' : HasDerivAt (fun y : ℝ => zeta6'' (d - y)) (-zeta6''' (d - x)) x := by
    have h := (hasDerivAt_zeta6'' (d - x)).comp x (hasDerivAt_sub_id d x)
    have hval : zeta6''' (d - x) * (-1) = -zeta6''' (d - x) := by ring
    exact hval ▸ h
  have hq := hasDerivAt_quad d x
  have hq' := hasDerivAt_quad' d x
  have hP := ((hz1''.mul hz2).sub ((hz1'.const_mul 2).mul hz2')).add (hz1.mul hz2'')
  have hA := (hz1'.mul hz2).sub (hz1.mul hz2')
  have hB := hz1.mul hz2
  have hdiv := (((hP.mul hq).add ((hA.const_mul 2).mul hq')).sub (hB.const_mul 2)).div_const d
  have hfeq : (fun y : ℝ =>
      ((((((zeta6'' * fun y => zeta6 (d - y)) -
          (fun y => 2 * zeta6' y) * fun y => zeta6' (d - y)) +
          zeta6 * fun y => zeta6'' (d - y)) * fun y => y * (d - y)) +
          (fun y => 2 * ((zeta6' * fun y => zeta6 (d - y)) -
            zeta6 * fun y => zeta6' (d - y)) y) * fun y => d - 2 * y) -
          fun y => 2 * (zeta6 * fun y => zeta6 (d - y)) y) y / d) = h6'' d := by
    funext y; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, h6'']; ring
  have hveq : (((zeta6''' x * zeta6 (d - x) + zeta6'' x * -zeta6' (d - x) -
        (2 * zeta6'' x * zeta6' (d - x) + 2 * zeta6' x * -zeta6'' (d - x)) +
        (zeta6' x * zeta6'' (d - x) + zeta6 x * -zeta6''' (d - x))) * (x * (d - x)) +
      (((zeta6'' * fun y => zeta6 (d - y)) -
        (fun y => 2 * zeta6' y) * fun y => zeta6' (d - y)) +
        zeta6 * fun y => zeta6'' (d - y)) x * (d - 2 * x) +
      (2 * (zeta6'' x * zeta6 (d - x) + zeta6' x * -zeta6' (d - x) -
        (zeta6' x * zeta6' (d - x) + zeta6 x * -zeta6'' (d - x))) * (d - 2 * x) +
        2 * ((zeta6' * fun y => zeta6 (d - y)) -
          zeta6 * fun y => zeta6' (d - y)) x * -2) -
      2 * (zeta6' x * zeta6 (d - x) + zeta6 x * -zeta6' (d - x))) / d) = h6''' d x := by
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, h6''']; ring
  exact hfeq ▸ hveq ▸ hdiv

/-- Explicit first derivative of `w₆`. -/
noncomputable def w6' (d x : ℝ) : ℝ :=
  (2 / 5 : ℝ) * (h6 d x) ^ (-(3 : ℝ) / 5) * h6' d x

/-- Explicit second derivative of `w₆`. -/
noncomputable def w6'' (d x : ℝ) : ℝ :=
  (2 / 5 : ℝ) * (h6 d x) ^ (-(3 : ℝ) / 5) * h6'' d x -
    (6 / 25 : ℝ) * (h6 d x) ^ (-(8 : ℝ) / 5) * (h6' d x) ^ 2

/-- Explicit third derivative of `w₆`. -/
noncomputable def w6''' (d x : ℝ) : ℝ :=
  (2 / 5 : ℝ) * (h6 d x) ^ (-(3 : ℝ) / 5) * h6''' d x -
    (18 / 25 : ℝ) * (h6 d x) ^ (-(8 : ℝ) / 5) * h6' d x * h6'' d x +
    (48 / 125 : ℝ) * (h6 d x) ^ (-(13 : ℝ) / 5) * (h6' d x) ^ 3

theorem hasDerivAt_w6 {d : ℝ} (hd : 0 < d) (x : ℝ) :
    HasDerivAt (w6 d) (w6' d x) x := by
  have hne : h6 d x ≠ 0 := ne_of_gt (h6_pos hd)
  have hc := (hasDerivAt_h6 d x).rpow_const (Or.inl hne) (p := (2 : ℝ) / 5)
  have hval : h6' d x * (2 / 5 : ℝ) * (h6 d x) ^ ((2 : ℝ) / 5 - 1) = w6' d x := by
    unfold w6'; norm_num; ring
  exact hval ▸ hc

theorem hasDerivAt_w6' {d : ℝ} (hd : 0 < d) (x : ℝ) :
    HasDerivAt (w6' d) (w6'' d x) x := by
  have hne : h6 d x ≠ 0 := ne_of_gt (h6_pos hd)
  have hrp := (hasDerivAt_h6 d x).rpow_const (Or.inl hne) (p := -(3 : ℝ) / 5)
  have hprod := (hrp.const_mul (2 / 5 : ℝ)).mul (hasDerivAt_h6' d x)
  have hval : (2 / 5 : ℝ) * (h6' d x * (-(3 : ℝ) / 5) * (h6 d x) ^ (-(3 : ℝ) / 5 - 1)) * h6' d x +
      (2 / 5 : ℝ) * (h6 d x) ^ (-(3 : ℝ) / 5) * h6'' d x = w6'' d x := by
    unfold w6''; norm_num; ring
  exact hval ▸ hprod

theorem hasDerivAt_w6'' {d : ℝ} (hd : 0 < d) (x : ℝ) :
    HasDerivAt (w6'' d) (w6''' d x) x := by
  have hne : h6 d x ≠ 0 := ne_of_gt (h6_pos hd)
  have hrp1 := (hasDerivAt_h6 d x).rpow_const (Or.inl hne) (p := -(3 : ℝ) / 5)
  have hrp2 := (hasDerivAt_h6 d x).rpow_const (Or.inl hne) (p := -(8 : ℝ) / 5)
  have hh'2 : HasDerivAt (fun y => (h6' d y) ^ 2) (2 * h6' d x * h6'' d x) x := by
    have h := (hasDerivAt_h6' d x).pow 2
    have hval : ((2 : ℕ) : ℝ) * (h6' d x) ^ (2 - 1) * h6'' d x = 2 * h6' d x * h6'' d x := by
      simp [pow_one]
    exact hval ▸ (by simpa [Pi.pow_def] using h)
  have ht1 := (hrp1.const_mul (2 / 5 : ℝ)).mul (hasDerivAt_h6'' d x)
  have ht2 := (hrp2.const_mul (6 / 25 : ℝ)).mul hh'2
  have hs := ht1.sub ht2
  have hfeq : ((fun y => 2 / 5 * (h6 d y) ^ (-(3 : ℝ) / 5)) * h6'' d -
      (fun y => 6 / 25 * (h6 d y) ^ (-(8 : ℝ) / 5)) * fun y => (h6' d y) ^ 2) = w6'' d := by
    funext y; simp only [Pi.sub_apply, Pi.mul_apply, w6'']
  have hval : (2 / 5 : ℝ) * (h6' d x * (-(3 : ℝ) / 5) * (h6 d x) ^ (-(3 : ℝ) / 5 - 1)) * h6'' d x +
      (2 / 5 : ℝ) * (h6 d x) ^ (-(3 : ℝ) / 5) * h6''' d x -
      ((6 / 25 : ℝ) * (h6' d x * (-(8 : ℝ) / 5) * (h6 d x) ^ (-(8 : ℝ) / 5 - 1)) * (h6' d x) ^ 2 +
      (6 / 25 : ℝ) * (h6 d x) ^ (-(8 : ℝ) / 5) * (2 * h6' d x * h6'' d x)) = w6''' d x := by
    unfold w6'''; norm_num; ring
  exact hfeq ▸ hval ▸ hs

theorem w6'_eq_zero_outside {d x : ℝ} (h : x ≤ 4 ∨ d - 4 ≤ x) : w6' d x = 0 := by
  unfold w6' h6'
  rcases h with h1 | h2
  · rw [zeta6_eq_zero_of_le_four (x := x) h1,
        zeta6'_eq_zero_outside (x := x) (Or.inl h1)]; ring
  · rw [zeta6_eq_zero_of_le_four (x := d - x) (by linarith),
        zeta6'_eq_zero_outside (x := d - x) (Or.inl (by linarith))]; ring

theorem w6''_eq_zero_outside {d x : ℝ} (h : x ≤ 4 ∨ d - 4 ≤ x) : w6'' d x = 0 := by
  unfold w6'' h6'' h6'
  rcases h with h1 | h2
  · rw [zeta6_eq_zero_of_le_four (x := x) h1,
        zeta6'_eq_zero_outside (x := x) (Or.inl h1),
        zeta6''_eq_zero_outside (x := x) (Or.inl h1)]; ring
  · rw [zeta6_eq_zero_of_le_four (x := d - x) (by linarith),
        zeta6'_eq_zero_outside (x := d - x) (Or.inl (by linarith)),
        zeta6''_eq_zero_outside (x := d - x) (Or.inl (by linarith))]; ring

theorem w6'''_eq_zero_outside {d x : ℝ} (h : x ≤ 4 ∨ d - 4 ≤ x) : w6''' d x = 0 := by
  unfold w6''' h6''' h6'' h6'
  rcases h with h1 | h2
  · rw [zeta6_eq_zero_of_le_four (x := x) h1,
        zeta6'_eq_zero_outside (x := x) (Or.inl h1),
        zeta6''_eq_zero_outside (x := x) (Or.inl h1),
        zeta6'''_eq_zero_outside (x := x) (Or.inl h1)]; ring
  · rw [zeta6_eq_zero_of_le_four (x := d - x) (by linarith),
        zeta6'_eq_zero_outside (x := d - x) (Or.inl (by linarith)),
        zeta6''_eq_zero_outside (x := d - x) (Or.inl (by linarith)),
        zeta6'''_eq_zero_outside (x := d - x) (Or.inl (by linarith))]; ring

/-- Uniform bound on `|h6'|` for `d > 100`. -/
theorem abs_h6'_le {d x : ℝ} (hd : 100 < d) : |h6' d x| ≤ 16 := by
  by_cases h1 : x ≤ 4
  · unfold h6'
    rw [zeta6_eq_zero_of_le_four (x := x) h1,
        zeta6'_eq_zero_outside (x := x) (Or.inl h1)]; norm_num
  · by_cases h2 : d - 4 ≤ x
    · unfold h6'
      rw [zeta6_eq_zero_of_le_four (x := d - x) (by linarith),
          zeta6'_eq_zero_outside (x := d - x) (Or.inl (by linarith))]; norm_num
    · push Not at h1 h2
      have hmid_le : |d - 2 * x| ≤ d := by rw [abs_le]; constructor <;> linarith
      have hc6_le : c6 ≤ 3 / 2 := by unfold c6; norm_num
      have hz1_le : zeta6 x ≤ 1 := zeta6_le_one x
      have hz2_le : zeta6 (d - x) ≤ 1 := zeta6_le_one (d - x)
      have hz1_nn : 0 ≤ zeta6 x := zeta6_nonneg x
      have hz2_nn : 0 ≤ zeta6 (d - x) := zeta6_nonneg (d - x)
      have hdx_bound : ∀ y : ℝ, 4 < y → y < d - 4 →
          |zeta6' y * zeta6 (d - y) - zeta6 y * zeta6' (d - y)| * y * (d - y) ≤ 10 * c6 * d := by
        intro y hy1 hy2
        by_cases hy5 : y ≤ 5
        · have hdy : 5 ≤ d - y := by linarith
          rw [zeta6_eq_one_of_five_le (x := d - y) hdy,
              zeta6'_eq_zero_outside (x := d - y) (Or.inr hdy)]
          have hz1' := abs_zeta6'_le y
          simp only [mul_one, mul_zero, sub_zero]
          calc |zeta6' y| * y * (d - y)
              ≤ (2 * c6) * 5 * d := by
                apply mul_le_mul
                · apply mul_le_mul hz1' hy5 (by linarith) (mul_nonneg (by norm_num) c6_pos.le)
                · linarith
                · linarith
                · exact mul_nonneg (mul_nonneg (by norm_num) c6_pos.le) (by norm_num)
            _ = 10 * c6 * d := by ring
        · by_cases hdy5 : d - 5 ≤ y
          · have hy5' : 5 ≤ y := by linarith
            rw [zeta6_eq_one_of_five_le (x := y) hy5',
                zeta6'_eq_zero_outside (x := y) (Or.inr hy5')]
            have hz2' := abs_zeta6'_le (d - y)
            simp only [zero_mul, one_mul, zero_sub, abs_neg]
            calc |zeta6' (d - y)| * y * (d - y)
                ≤ (2 * c6) * d * 5 := by
                  apply mul_le_mul
                  · apply mul_le_mul hz2' (by linarith) (by linarith) (mul_nonneg (by norm_num) c6_pos.le)
                  · linarith
                  · linarith
                  · exact mul_nonneg (mul_nonneg (by norm_num) c6_pos.le) (by linarith)
              _ = 10 * c6 * d := by ring
          · push Not at hy5 hdy5
            rw [zeta6'_eq_zero_outside (x := y) (Or.inr hy5.le),
                zeta6'_eq_zero_outside (x := d - y) (Or.inr (by linarith))]
            simp only [zero_mul, mul_zero, sub_self, abs_zero]
            exact mul_nonneg (mul_nonneg (by norm_num) c6_pos.le) (by linarith)
      unfold h6'
      rw [abs_div, abs_of_pos (by linarith : 0 < d), div_le_iff₀ (by linarith : 0 < d)]
      have hterm1 : |(zeta6' x * zeta6 (d - x) - zeta6 x * zeta6' (d - x)) * x * (d - x)| ≤
          10 * c6 * d := by
        rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < x), abs_of_pos (by linarith : 0 < d - x)]
        exact hdx_bound x h1 h2
      have hterm2 : |zeta6 x * zeta6 (d - x) * (d - 2 * x)| ≤ d := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg hz1_nn hz2_nn)]
        calc zeta6 x * zeta6 (d - x) * |d - 2 * x|
            ≤ 1 * d := by
              apply mul_le_mul
              · nlinarith
              · exact hmid_le
              · exact abs_nonneg _
              · norm_num
          _ = d := one_mul d
      calc |(zeta6' x * zeta6 (d - x) - zeta6 x * zeta6' (d - x)) * x * (d - x) +
              zeta6 x * zeta6 (d - x) * (d - 2 * x)|
          ≤ |(zeta6' x * zeta6 (d - x) - zeta6 x * zeta6' (d - x)) * x * (d - x)| +
              |zeta6 x * zeta6 (d - x) * (d - 2 * x)| := abs_add_le _ _
        _ ≤ 10 * c6 * d + d := add_le_add hterm1 hterm2
        _ ≤ 16 * d := by nlinarith

/-- Uniform bound on `|h6''|` for `d > 100`. -/
theorem abs_h6''_le {d x : ℝ} (hd : 100 < d) : |h6'' d x| ≤ 400 := by
  by_cases h1 : x ≤ 4
  · unfold h6''
    rw [zeta6_eq_zero_of_le_four (x := x) h1,
        zeta6'_eq_zero_outside (x := x) (Or.inl h1),
        zeta6''_eq_zero_outside (x := x) (Or.inl h1)]; norm_num
  · by_cases h2 : d - 4 ≤ x
    · unfold h6''
      rw [zeta6_eq_zero_of_le_four (x := d - x) (by linarith),
          zeta6'_eq_zero_outside (x := d - x) (Or.inl (by linarith)),
          zeta6''_eq_zero_outside (x := d - x) (Or.inl (by linarith))]; norm_num
    · push Not at h1 h2
      have hc6_le : c6 ≤ 3 / 2 := by unfold c6; norm_num
      have hmid_le : |d - 2 * x| ≤ d := by rw [abs_le]; constructor <;> linarith
      have hz1_le : zeta6 x ≤ 1 := zeta6_le_one x
      have hz2_le : zeta6 (d - x) ≤ 1 := zeta6_le_one (d - x)
      have hz1_nn : 0 ≤ zeta6 x := zeta6_nonneg x
      have hz2_nn : 0 ≤ zeta6 (d - x) := zeta6_nonneg (d - x)
      have ht1 : |(zeta6'' x * zeta6 (d - x) - 2 * zeta6' x * zeta6' (d - x) +
            zeta6 x * zeta6'' (d - x)) * x * (d - x)| ≤ 240 * c6 * d := by
        rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < x), abs_of_pos (by linarith : 0 < d - x)]
        by_cases hx5 : x ≤ 5
        · have hdy : 5 ≤ d - x := by linarith
          rw [zeta6_eq_one_of_five_le (x := d - x) hdy,
              zeta6'_eq_zero_outside (x := d - x) (Or.inr hdy),
              zeta6''_eq_zero_outside (x := d - x) (Or.inr hdy)]
          simp only [mul_one, mul_zero, sub_zero, add_zero]
          calc |zeta6'' x| * x * (d - x)
              ≤ (48 * c6) * 5 * d := by
                apply mul_le_mul
                · apply mul_le_mul (abs_zeta6''_le x) hx5 (by linarith) (mul_nonneg (by norm_num) c6_pos.le)
                · linarith
                · linarith
                · exact mul_nonneg (mul_nonneg (by norm_num) c6_pos.le) (by norm_num)
            _ = 240 * c6 * d := by ring
        · by_cases hdx5 : d - 5 ≤ x
          · have hx5' : 5 ≤ x := by linarith
            rw [zeta6_eq_one_of_five_le (x := x) hx5',
                zeta6'_eq_zero_outside (x := x) (Or.inr hx5'),
                zeta6''_eq_zero_outside (x := x) (Or.inr hx5')]
            simp only [zero_mul, one_mul, mul_zero, sub_zero, zero_add]
            calc |zeta6'' (d - x)| * x * (d - x)
                ≤ (48 * c6) * d * 5 := by
                  apply mul_le_mul
                  · apply mul_le_mul (abs_zeta6''_le (d - x)) (by linarith) (by linarith) (mul_nonneg (by norm_num) c6_pos.le)
                  · linarith
                  · linarith
                  · exact mul_nonneg (mul_nonneg (by norm_num) c6_pos.le) (by linarith)
              _ = 240 * c6 * d := by ring
          · push Not at hx5 hdx5
            rw [zeta6'_eq_zero_outside (x := x) (Or.inr hx5.le),
                zeta6''_eq_zero_outside (x := x) (Or.inr hx5.le),
                zeta6'_eq_zero_outside (x := d - x) (Or.inr (by linarith)),
                zeta6''_eq_zero_outside (x := d - x) (Or.inr (by linarith))]
            simp only [zero_mul, mul_zero, sub_self, add_zero, abs_zero]
            exact mul_nonneg (mul_nonneg (by norm_num) c6_pos.le) (by linarith)
      have ht2 : |2 * (zeta6' x * zeta6 (d - x) - zeta6 x * zeta6' (d - x)) * (d - 2 * x)| ≤
          8 * c6 * d := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hdiff : |zeta6' x * zeta6 (d - x) - zeta6 x * zeta6' (d - x)| ≤ 4 * c6 := by
          have ha : |zeta6' x * zeta6 (d - x)| ≤ 2 * c6 := by
            rw [abs_mul, abs_of_nonneg hz2_nn]
            calc |zeta6' x| * zeta6 (d - x) ≤ (2 * c6) * 1 :=
                  mul_le_mul (abs_zeta6'_le x) hz2_le hz2_nn (mul_nonneg (by norm_num) c6_pos.le)
              _ = 2 * c6 := mul_one _
          have hb : |zeta6 x * zeta6' (d - x)| ≤ 2 * c6 := by
            rw [abs_mul, abs_of_nonneg hz1_nn]
            calc zeta6 x * |zeta6' (d - x)| ≤ 1 * (2 * c6) :=
                  mul_le_mul hz1_le (abs_zeta6'_le (d - x)) (abs_nonneg _) (by norm_num)
              _ = 2 * c6 := one_mul _
          linarith [abs_sub (zeta6' x * zeta6 (d - x)) (zeta6 x * zeta6' (d - x))]
        calc 2 * |zeta6' x * zeta6 (d - x) - zeta6 x * zeta6' (d - x)| * |d - 2 * x|
            ≤ 2 * (4 * c6) * d := by
              apply mul_le_mul (by linarith) hmid_le (abs_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) c6_pos.le))
          _ = 8 * c6 * d := by ring
      have ht3 : |2 * zeta6 x * zeta6 (d - x)| ≤ 2 := by
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hz1_nn) hz2_nn)]
        nlinarith
      unfold h6''
      rw [abs_div, abs_of_pos (by linarith : 0 < d), div_le_iff₀ (by linarith : 0 < d)]
      have h12 := abs_sub ((zeta6'' x * zeta6 (d - x) - 2 * zeta6' x * zeta6' (d - x) +
          zeta6 x * zeta6'' (d - x)) * x * (d - x) +
          2 * (zeta6' x * zeta6 (d - x) - zeta6 x * zeta6' (d - x)) * (d - 2 * x))
          (2 * zeta6 x * zeta6 (d - x))
      have h11 := abs_add_le ((zeta6'' x * zeta6 (d - x) - 2 * zeta6' x * zeta6' (d - x) +
          zeta6 x * zeta6'' (d - x)) * x * (d - x))
          (2 * (zeta6' x * zeta6 (d - x) - zeta6 x * zeta6' (d - x)) * (d - 2 * x))
      nlinarith

/-- Uniform bound on `|h6'''|` for `d > 100`. -/
theorem abs_h6'''_le {d x : ℝ} (hd : 100 < d) : |h6''' d x| ≤ 8500 := by
  by_cases h1 : x ≤ 4
  · unfold h6'''
    rw [zeta6_eq_zero_of_le_four (x := x) h1,
        zeta6'_eq_zero_outside (x := x) (Or.inl h1),
        zeta6''_eq_zero_outside (x := x) (Or.inl h1),
        zeta6'''_eq_zero_outside (x := x) (Or.inl h1)]; norm_num
  · by_cases h2 : d - 4 ≤ x
    · unfold h6'''
      rw [zeta6_eq_zero_of_le_four (x := d - x) (by linarith),
          zeta6'_eq_zero_outside (x := d - x) (Or.inl (by linarith)),
          zeta6''_eq_zero_outside (x := d - x) (Or.inl (by linarith)),
          zeta6'''_eq_zero_outside (x := d - x) (Or.inl (by linarith))]; norm_num
    · push Not at h1 h2
      have hc6_le : c6 ≤ 3 / 2 := by unfold c6; norm_num
      have hmid_le : |d - 2 * x| ≤ d := by rw [abs_le]; constructor <;> linarith
      have hz1_le : zeta6 x ≤ 1 := zeta6_le_one x
      have hz2_le : zeta6 (d - x) ≤ 1 := zeta6_le_one (d - x)
      have hz1_nn : 0 ≤ zeta6 x := zeta6_nonneg x
      have hz2_nn : 0 ≤ zeta6 (d - x) := zeta6_nonneg (d - x)
      have ht1 : |(zeta6''' x * zeta6 (d - x) - 3 * zeta6'' x * zeta6' (d - x) +
            3 * zeta6' x * zeta6'' (d - x) - zeta6 x * zeta6''' (d - x)) * x * (d - x)| ≤
          5280 * c6 * d := by
        rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < x), abs_of_pos (by linarith : 0 < d - x)]
        by_cases hx5 : x ≤ 5
        · have hdy : 5 ≤ d - x := by linarith
          rw [zeta6_eq_one_of_five_le (x := d - x) hdy,
              zeta6'_eq_zero_outside (x := d - x) (Or.inr hdy),
              zeta6''_eq_zero_outside (x := d - x) (Or.inr hdy),
              zeta6'''_eq_zero_outside (x := d - x) (Or.inr hdy)]
          simp only [mul_one, mul_zero, sub_zero, add_zero]
          calc |zeta6''' x| * x * (d - x)
              ≤ (1056 * c6) * 5 * d := by
                apply mul_le_mul
                · apply mul_le_mul (abs_zeta6'''_le x) hx5 (by linarith) (mul_nonneg (by norm_num) c6_pos.le)
                · linarith
                · linarith
                · exact mul_nonneg (mul_nonneg (by norm_num) c6_pos.le) (by norm_num)
            _ = 5280 * c6 * d := by ring
        · by_cases hdx5 : d - 5 ≤ x
          · have hx5' : 5 ≤ x := by linarith
            rw [zeta6_eq_one_of_five_le (x := x) hx5',
                zeta6'_eq_zero_outside (x := x) (Or.inr hx5'),
                zeta6''_eq_zero_outside (x := x) (Or.inr hx5'),
                zeta6'''_eq_zero_outside (x := x) (Or.inr hx5')]
            simp only [zero_mul, one_mul, mul_zero, sub_zero, add_zero, zero_sub, abs_neg]
            calc |zeta6''' (d - x)| * x * (d - x)
                ≤ (1056 * c6) * d * 5 := by
                  apply mul_le_mul
                  · apply mul_le_mul (abs_zeta6'''_le (d - x)) (by linarith) (by linarith) (mul_nonneg (by norm_num) c6_pos.le)
                  · linarith
                  · linarith
                  · exact mul_nonneg (mul_nonneg (by norm_num) c6_pos.le) (by linarith)
              _ = 5280 * c6 * d := by ring
          · push Not at hx5 hdx5
            rw [zeta6'_eq_zero_outside (x := x) (Or.inr hx5.le),
                zeta6''_eq_zero_outside (x := x) (Or.inr hx5.le),
                zeta6'''_eq_zero_outside (x := x) (Or.inr hx5.le),
                zeta6'_eq_zero_outside (x := d - x) (Or.inr (by linarith)),
                zeta6''_eq_zero_outside (x := d - x) (Or.inr (by linarith)),
                zeta6'''_eq_zero_outside (x := d - x) (Or.inr (by linarith))]
            simp only [zero_mul, mul_zero, sub_self, add_zero, abs_zero]
            exact mul_nonneg (mul_nonneg (by norm_num) c6_pos.le) (by linarith)
      have ht2 : |3 * (zeta6'' x * zeta6 (d - x) - 2 * zeta6' x * zeta6' (d - x) +
            zeta6 x * zeta6'' (d - x)) * (d - 2 * x)| ≤ 324 * c6 * d := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        have hP : |zeta6'' x * zeta6 (d - x) - 2 * zeta6' x * zeta6' (d - x) +
            zeta6 x * zeta6'' (d - x)| ≤ 108 * c6 := by
          have ha : |zeta6'' x * zeta6 (d - x)| ≤ 48 * c6 := by
            rw [abs_mul, abs_of_nonneg hz2_nn]
            calc |zeta6'' x| * zeta6 (d - x) ≤ (48 * c6) * 1 :=
                  mul_le_mul (abs_zeta6''_le x) hz2_le hz2_nn (mul_nonneg (by norm_num) c6_pos.le)
              _ = 48 * c6 := mul_one _
          have hb : |2 * zeta6' x * zeta6' (d - x)| ≤ 12 * c6 := by
            have h := abs_zeta6'_le x
            have h' := abs_zeta6'_le (d - x)
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            calc 2 * |zeta6' x| * |zeta6' (d - x)|
                ≤ 2 * (2 * c6) * (2 * c6) := by
                  apply mul_le_mul (by linarith) h' (abs_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) c6_pos.le))
              _ ≤ 2 * (2 * c6) * 3 := by nlinarith [c6_pos]
              _ = 12 * c6 := by ring
          have hc : |zeta6 x * zeta6'' (d - x)| ≤ 48 * c6 := by
            rw [abs_mul, abs_of_nonneg hz1_nn]
            calc zeta6 x * |zeta6'' (d - x)| ≤ 1 * (48 * c6) :=
                  mul_le_mul hz1_le (abs_zeta6''_le (d - x)) (abs_nonneg _) (by norm_num)
              _ = 48 * c6 := one_mul _
          have hs1 := abs_add_le (zeta6'' x * zeta6 (d - x) - 2 * zeta6' x * zeta6' (d - x))
            (zeta6 x * zeta6'' (d - x))
          have hs2 := abs_sub (zeta6'' x * zeta6 (d - x)) (2 * zeta6' x * zeta6' (d - x))
          linarith
        calc 3 * |zeta6'' x * zeta6 (d - x) - 2 * zeta6' x * zeta6' (d - x) +
              zeta6 x * zeta6'' (d - x)| * |d - 2 * x|
            ≤ 3 * (108 * c6) * d := by
              apply mul_le_mul (by linarith) hmid_le (abs_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) c6_pos.le))
          _ = 324 * c6 * d := by ring
      have ht3 : |6 * (zeta6' x * zeta6 (d - x) - zeta6 x * zeta6' (d - x))| ≤ 24 * c6 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
        have ha : |zeta6' x * zeta6 (d - x)| ≤ 2 * c6 := by
          rw [abs_mul, abs_of_nonneg hz2_nn]
          calc |zeta6' x| * zeta6 (d - x) ≤ (2 * c6) * 1 :=
                mul_le_mul (abs_zeta6'_le x) hz2_le hz2_nn (mul_nonneg (by norm_num) c6_pos.le)
            _ = 2 * c6 := mul_one _
        have hb : |zeta6 x * zeta6' (d - x)| ≤ 2 * c6 := by
          rw [abs_mul, abs_of_nonneg hz1_nn]
          calc zeta6 x * |zeta6' (d - x)| ≤ 1 * (2 * c6) :=
                mul_le_mul hz1_le (abs_zeta6'_le (d - x)) (abs_nonneg _) (by norm_num)
            _ = 2 * c6 := one_mul _
        linarith [abs_sub (zeta6' x * zeta6 (d - x)) (zeta6 x * zeta6' (d - x))]
      unfold h6'''
      rw [abs_div, abs_of_pos (by linarith : 0 < d), div_le_iff₀ (by linarith : 0 < d)]
      have h12 := abs_sub ((zeta6''' x * zeta6 (d - x) - 3 * zeta6'' x * zeta6' (d - x) +
          3 * zeta6' x * zeta6'' (d - x) - zeta6 x * zeta6''' (d - x)) * x * (d - x) +
          3 * (zeta6'' x * zeta6 (d - x) - 2 * zeta6' x * zeta6' (d - x) +
            zeta6 x * zeta6'' (d - x)) * (d - 2 * x))
          (6 * (zeta6' x * zeta6 (d - x) - zeta6 x * zeta6' (d - x)))
      have h11 := abs_add_le ((zeta6''' x * zeta6 (d - x) - 3 * zeta6'' x * zeta6' (d - x) +
          3 * zeta6' x * zeta6'' (d - x) - zeta6 x * zeta6''' (d - x)) * x * (d - x))
          (3 * (zeta6'' x * zeta6 (d - x) - 2 * zeta6' x * zeta6' (d - x) +
            zeta6 x * zeta6'' (d - x)) * (d - 2 * x))
      nlinarith

/-- Sharp uniform decay bound `|w₆'(x)| ≤ 20 * r_x ^ (-3/5)` for `d > 100`. -/
theorem abs_w6'_le_decay {d x : ℝ} (hd : 100 < d) :
    |w6' d x| ≤ 20 * (rx d x) ^ (-(3 : ℝ) / 5) := by
  have hd_pos : 0 < d := by linarith
  have hhr : rx d x / 6 ≤ h6 d x := rx_div_six_le_h6 hd
  have hpow_le : (h6 d x) ^ (-(3 : ℝ) / 5) ≤ (rx d x / 6) ^ (-(3 : ℝ) / 5) :=
    Real.rpow_le_rpow_of_nonpos (div_pos (rx_pos d x) (by norm_num)) hhr (by norm_num)
  have hscale : (rx d x / 6) ^ (-(3 : ℝ) / 5) = 6 ^ ((3 : ℝ) / 5) * (rx d x) ^ (-(3 : ℝ) / 5) := by
    rw [div_eq_mul_inv, Real.mul_rpow (rx_pos d x).le (by norm_num),
        Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 6), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 6)]
    ring_nf
  have h6pow : (6 : ℝ) ^ ((3 : ℝ) / 5) ≤ 3 := by
    have hpow5 : ((6 : ℝ) ^ ((3 : ℝ) / 5)) ^ (5 : ℕ) ≤ (3 : ℝ) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hpow5
  have hh' : |h6' d x| ≤ 16 := abs_h6'_le hd
  unfold w6'
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5),
      abs_of_pos (Real.rpow_pos_of_pos (h6_pos hd_pos) _)]
  have hrp_nn : 0 ≤ (rx d x) ^ (-(3 : ℝ) / 5) := Real.rpow_nonneg (rx_pos d x).le _
  have hh_pow : (h6 d x) ^ (-(3 : ℝ) / 5) ≤ 3 * (rx d x) ^ (-(3 : ℝ) / 5) := by
    calc (h6 d x) ^ (-(3 : ℝ) / 5)
        ≤ (rx d x / 6) ^ (-(3 : ℝ) / 5) := hpow_le
      _ = 6 ^ ((3 : ℝ) / 5) * (rx d x) ^ (-(3 : ℝ) / 5) := hscale
      _ ≤ 3 * (rx d x) ^ (-(3 : ℝ) / 5) := mul_le_mul_of_nonneg_right h6pow hrp_nn
  calc (2 / 5 : ℝ) * (h6 d x) ^ (-(3 : ℝ) / 5) * |h6' d x|
      ≤ (2 / 5 : ℝ) * (3 * (rx d x) ^ (-(3 : ℝ) / 5)) * 16 := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hh_pow (by norm_num)
        · exact hh'
        · exact abs_nonneg _
        · positivity
    _ = (96 / 5 : ℝ) * (rx d x) ^ (-(3 : ℝ) / 5) := by ring
    _ ≤ 20 * (rx d x) ^ (-(3 : ℝ) / 5) := by linarith

private lemma rx_le_d {d x : ℝ} (hd : 100 < d) : rx d x ≤ d := by
  unfold rx
  have h1 : max x 0 + max (d - x) 0 ≤ d + 2 * max 0 (max (-x) (x - d)) := by
    by_cases hx0 : x ≤ 0
    · rw [max_eq_right hx0, max_eq_left (by linarith)]
      have : -x ≤ max 0 (max (-x) (x - d)) := le_trans (le_max_left _ _) (le_max_right _ _)
      linarith
    · by_cases hxd : d ≤ x
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
        have : x - d ≤ max 0 (max (-x) (x - d)) := le_trans (le_max_right _ _) (le_max_right _ _)
        linarith
      · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
        have : 0 ≤ max 0 (max (-x) (x - d)) := le_max_left _ _
        linarith
  by_cases hx0 : x ≤ 0
  · have : min (max x 0) (max (d - x) 0) ≤ 0 := le_trans (min_le_left _ _) (max_le hx0 le_rfl)
    linarith
  · by_cases hxd : d ≤ x
    · have : min (max x 0) (max (d - x) 0) ≤ 0 := le_trans (min_le_right _ _) (max_le (by linarith) le_rfl)
      linarith
    · have hm : min (max x 0) (max (d - x) 0) ≤ d / 2 := by
        by_cases hmid : x ≤ d / 2
        · exact le_trans (min_le_left _ _) (max_le hmid (by linarith))
        · exact le_trans (min_le_right _ _) (max_le (by linarith) (by linarith))
      linarith

/-- Decay bound `|h₆''(x)| ≤ 1800 / r_x` for `d > 100`. -/
theorem abs_h6''_le_inv_rx {d x : ℝ} (hd : 100 < d) :
    |h6'' d x| ≤ 2400 / rx d x := by
  have hr_pos : 0 < rx d x := rx_pos d x
  by_cases hx5 : x ≤ 5
  · have hr_le : rx d x ≤ 6 := by
      unfold rx
      have : min (max x 0) (max (d - x) 0) ≤ 5 := le_trans (min_le_left _ _) (max_le hx5 (by norm_num))
      linarith
    rw [le_div_iff₀ hr_pos]
    calc |h6'' d x| * rx d x ≤ 400 * 6 :=
          mul_le_mul (abs_h6''_le hd) hr_le hr_pos.le (by norm_num)
      _ = 2400 := by norm_num
  · by_cases hdx5 : d - 5 ≤ x
    · have hr_le : rx d x ≤ 6 := by
        unfold rx
        have : min (max x 0) (max (d - x) 0) ≤ 5 :=
          le_trans (min_le_right _ _) (max_le (by linarith) (by norm_num))
        linarith
      rw [le_div_iff₀ hr_pos]
      calc |h6'' d x| * rx d x ≤ 400 * 6 :=
            mul_le_mul (abs_h6''_le hd) hr_le hr_pos.le (by norm_num)
        _ = 2400 := by norm_num
    · push Not at hx5 hdx5
      have heq : h6'' d x = -2 / d := by
        unfold h6''
        rw [zeta6_eq_one_of_five_le (x := x) hx5.le,
            zeta6_eq_one_of_five_le (x := d - x) (by linarith),
            zeta6'_eq_zero_outside (x := x) (Or.inr hx5.le),
            zeta6''_eq_zero_outside (x := x) (Or.inr hx5.le),
            zeta6'_eq_zero_outside (x := d - x) (Or.inr (by linarith)),
            zeta6''_eq_zero_outside (x := d - x) (Or.inr (by linarith))]
        ring
      rw [heq, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (by linarith : 0 < d)]
      calc 2 / d ≤ 2 / rx d x := div_le_div_of_nonneg_left (by norm_num) hr_pos (rx_le_d hd)
        _ ≤ 2400 / rx d x := div_le_div_of_nonneg_right (by norm_num) hr_pos.le

/-- Decay bound `|h₆'''(x)| ≤ 306000 / r_x²` for `d > 100`. -/
theorem abs_h6'''_le_inv_rx_sq {d x : ℝ} (hd : 100 < d) :
    |h6''' d x| ≤ 306000 / (rx d x) ^ 2 := by
  have hr_pos : 0 < rx d x := rx_pos d x
  by_cases hx5 : x ≤ 5
  · have hr_le : rx d x ≤ 6 := by
      unfold rx
      have : min (max x 0) (max (d - x) 0) ≤ 5 := le_trans (min_le_left _ _) (max_le hx5 (by norm_num))
      linarith
    rw [le_div_iff₀ (pow_pos hr_pos 2)]
    have hr2 : (rx d x) ^ 2 ≤ 36 := by nlinarith
    calc |h6''' d x| * (rx d x) ^ 2 ≤ 8500 * 36 :=
          mul_le_mul (abs_h6'''_le hd) hr2 (sq_nonneg _) (by norm_num)
      _ = 306000 := by norm_num
  · by_cases hdx5 : d - 5 ≤ x
    · have hr_le : rx d x ≤ 6 := by
        unfold rx
        have : min (max x 0) (max (d - x) 0) ≤ 5 :=
          le_trans (min_le_right _ _) (max_le (by linarith) (by norm_num))
        linarith
      rw [le_div_iff₀ (pow_pos hr_pos 2)]
      have hr2 : (rx d x) ^ 2 ≤ 36 := by nlinarith
      calc |h6''' d x| * (rx d x) ^ 2 ≤ 8500 * 36 :=
            mul_le_mul (abs_h6'''_le hd) hr2 (sq_nonneg _) (by norm_num)
        _ = 306000 := by norm_num
    · push Not at hx5 hdx5
      have heq : h6''' d x = 0 := by
        unfold h6'''
        rw [zeta6_eq_one_of_five_le (x := x) hx5.le,
            zeta6_eq_one_of_five_le (x := d - x) (by linarith),
            zeta6'_eq_zero_outside (x := x) (Or.inr hx5.le),
            zeta6''_eq_zero_outside (x := x) (Or.inr hx5.le),
            zeta6'''_eq_zero_outside (x := x) (Or.inr hx5.le),
            zeta6'_eq_zero_outside (x := d - x) (Or.inr (by linarith)),
            zeta6''_eq_zero_outside (x := d - x) (Or.inr (by linarith)),
            zeta6'''_eq_zero_outside (x := d - x) (Or.inr (by linarith))]
        ring
      rw [heq, abs_zero]
      exact div_nonneg (by norm_num) (sq_nonneg _)

/-- Uniform decay bound `|w₆''(x)| ≤ 3300 * r_x ^ (-8/5)` for `d > 100`. -/
theorem abs_w6''_le_decay {d x : ℝ} (hd : 100 < d) :
    |w6'' d x| ≤ 4100 * (rx d x) ^ (-(8 : ℝ) / 5) := by
  have hd_pos : 0 < d := by linarith
  have hr_pos : 0 < rx d x := rx_pos d x
  have hhr : rx d x / 6 ≤ h6 d x := rx_div_six_le_h6 hd
  have hp1 : (h6 d x) ^ (-(3 : ℝ) / 5) ≤ 3 * (rx d x) ^ (-(3 : ℝ) / 5) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (div_pos hr_pos (by norm_num)) hhr (by norm_num : -(3 : ℝ) / 5 ≤ 0)
    have hs : (rx d x / 6) ^ (-(3 : ℝ) / 5) = 6 ^ ((3 : ℝ) / 5) * (rx d x) ^ (-(3 : ℝ) / 5) := by
      rw [div_eq_mul_inv, Real.mul_rpow hr_pos.le (by norm_num),
          Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 6), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 6)]
      ring_nf
    have h6p : (6 : ℝ) ^ ((3 : ℝ) / 5) ≤ 3 :=
      le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num)
        (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]; norm_num)
    exact le_trans h1 (hs ▸ mul_le_mul_of_nonneg_right h6p (Real.rpow_nonneg hr_pos.le _))
  have hp2 : (h6 d x) ^ (-(8 : ℝ) / 5) ≤ 18 * (rx d x) ^ (-(8 : ℝ) / 5) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (div_pos hr_pos (by norm_num)) hhr (by norm_num : -(8 : ℝ) / 5 ≤ 0)
    have hs : (rx d x / 6) ^ (-(8 : ℝ) / 5) = 6 ^ ((8 : ℝ) / 5) * (rx d x) ^ (-(8 : ℝ) / 5) := by
      rw [div_eq_mul_inv, Real.mul_rpow hr_pos.le (by norm_num),
          Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 6), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 6)]
      ring_nf
    have h6p : (6 : ℝ) ^ ((8 : ℝ) / 5) ≤ 18 :=
      le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num)
        (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]; norm_num)
    exact le_trans h1 (hs ▸ mul_le_mul_of_nonneg_right h6p (Real.rpow_nonneg hr_pos.le _))
  have hmul_rpow : (rx d x) ^ (-(3 : ℝ) / 5) * (rx d x)⁻¹ = (rx d x) ^ (-(8 : ℝ) / 5) := by
    rw [← Real.rpow_neg_one (rx d x), ← Real.rpow_add hr_pos]; norm_num
  have ht1 : |(2 / 5 : ℝ) * (h6 d x) ^ (-(3 : ℝ) / 5) * h6'' d x| ≤
      2880 * (rx d x) ^ (-(8 : ℝ) / 5) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5),
        abs_of_pos (Real.rpow_pos_of_pos (h6_pos hd_pos) _)]
    calc (2 / 5 : ℝ) * (h6 d x) ^ (-(3 : ℝ) / 5) * |h6'' d x|
        ≤ (2 / 5 : ℝ) * (3 * (rx d x) ^ (-(3 : ℝ) / 5)) * (2400 / rx d x) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hp1 (by norm_num)
          · exact abs_h6''_le_inv_rx hd
          · exact abs_nonneg _
          · positivity
      _ = 2880 * ((rx d x) ^ (-(3 : ℝ) / 5) * (rx d x)⁻¹) := by ring
      _ = 2880 * (rx d x) ^ (-(8 : ℝ) / 5) := by rw [hmul_rpow]
  have ht2 : |(6 / 25 : ℝ) * (h6 d x) ^ (-(8 : ℝ) / 5) * (h6' d x) ^ 2| ≤
      1140 * (rx d x) ^ (-(8 : ℝ) / 5) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6 / 25),
        abs_of_pos (Real.rpow_pos_of_pos (h6_pos hd_pos) _), abs_of_nonneg (sq_nonneg _)]
    have hh'2 : (h6' d x) ^ 2 ≤ 256 := by
      have h := abs_h6'_le (x := x) hd
      nlinarith [sq_abs (h6' d x), abs_nonneg (h6' d x)]
    calc (6 / 25 : ℝ) * (h6 d x) ^ (-(8 : ℝ) / 5) * (h6' d x) ^ 2
        ≤ (6 / 25 : ℝ) * (18 * (rx d x) ^ (-(8 : ℝ) / 5)) * 256 := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hp2 (by norm_num)
          · exact hh'2
          · exact sq_nonneg _
          · positivity
      _ = (27648 / 25 : ℝ) * (rx d x) ^ (-(8 : ℝ) / 5) := by ring
      _ ≤ 1140 * (rx d x) ^ (-(8 : ℝ) / 5) := by
          nlinarith [Real.rpow_nonneg hr_pos.le (-(8 : ℝ) / 5)]
  unfold w6''
  have hsub := abs_sub ((2 / 5 : ℝ) * (h6 d x) ^ (-(3 : ℝ) / 5) * h6'' d x)
    ((6 / 25 : ℝ) * (h6 d x) ^ (-(8 : ℝ) / 5) * (h6' d x) ^ 2)
  linarith [Real.rpow_nonneg hr_pos.le (-(8 : ℝ) / 5)]

/-- Uniform decay bound `|w₆'''(x)| ≤ 1000000 * r_x ^ (-13/5)` for `d > 100`. -/
theorem abs_w6'''_le_decay {d x : ℝ} (hd : 100 < d) :
    |w6''' d x| ≤ 1200000 * (rx d x) ^ (-(13 : ℝ) / 5) := by
  have hd_pos : 0 < d := by linarith
  have hr_pos : 0 < rx d x := rx_pos d x
  have hhr : rx d x / 6 ≤ h6 d x := rx_div_six_le_h6 hd
  have hp1 : (h6 d x) ^ (-(3 : ℝ) / 5) ≤ 3 * (rx d x) ^ (-(3 : ℝ) / 5) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (div_pos hr_pos (by norm_num)) hhr (by norm_num : -(3 : ℝ) / 5 ≤ 0)
    have hs : (rx d x / 6) ^ (-(3 : ℝ) / 5) = 6 ^ ((3 : ℝ) / 5) * (rx d x) ^ (-(3 : ℝ) / 5) := by
      rw [div_eq_mul_inv, Real.mul_rpow hr_pos.le (by norm_num),
          Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 6), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 6)]
      ring_nf
    have h6p : (6 : ℝ) ^ ((3 : ℝ) / 5) ≤ 3 :=
      le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num)
        (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]; norm_num)
    exact le_trans h1 (hs ▸ mul_le_mul_of_nonneg_right h6p (Real.rpow_nonneg hr_pos.le _))
  have hp2 : (h6 d x) ^ (-(8 : ℝ) / 5) ≤ 18 * (rx d x) ^ (-(8 : ℝ) / 5) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (div_pos hr_pos (by norm_num)) hhr (by norm_num : -(8 : ℝ) / 5 ≤ 0)
    have hs : (rx d x / 6) ^ (-(8 : ℝ) / 5) = 6 ^ ((8 : ℝ) / 5) * (rx d x) ^ (-(8 : ℝ) / 5) := by
      rw [div_eq_mul_inv, Real.mul_rpow hr_pos.le (by norm_num),
          Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 6), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 6)]
      ring_nf
    have h6p : (6 : ℝ) ^ ((8 : ℝ) / 5) ≤ 18 :=
      le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num)
        (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]; norm_num)
    exact le_trans h1 (hs ▸ mul_le_mul_of_nonneg_right h6p (Real.rpow_nonneg hr_pos.le _))
  have hp3 : (h6 d x) ^ (-(13 : ℝ) / 5) ≤ 106 * (rx d x) ^ (-(13 : ℝ) / 5) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (div_pos hr_pos (by norm_num)) hhr (by norm_num : -(13 : ℝ) / 5 ≤ 0)
    have hs : (rx d x / 6) ^ (-(13 : ℝ) / 5) = 6 ^ ((13 : ℝ) / 5) * (rx d x) ^ (-(13 : ℝ) / 5) := by
      rw [div_eq_mul_inv, Real.mul_rpow hr_pos.le (by norm_num),
          Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 6), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 6)]
      ring_nf
    have h6p : (6 : ℝ) ^ ((13 : ℝ) / 5) ≤ 106 :=
      le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num)
        (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]; norm_num)
    exact le_trans h1 (hs ▸ mul_le_mul_of_nonneg_right h6p (Real.rpow_nonneg hr_pos.le _))
  have hmul1 : (rx d x) ^ (-(3 : ℝ) / 5) * ((rx d x) ^ 2)⁻¹ = (rx d x) ^ (-(13 : ℝ) / 5) := by
    rw [show ((rx d x) ^ 2)⁻¹ = (rx d x) ^ (-(2 : ℝ)) by
          rw [← Real.rpow_natCast, ← Real.rpow_neg hr_pos.le]; norm_num,
        ← Real.rpow_add hr_pos]; norm_num
  have hmul2 : (rx d x) ^ (-(8 : ℝ) / 5) * (rx d x)⁻¹ = (rx d x) ^ (-(13 : ℝ) / 5) := by
    rw [← Real.rpow_neg_one (rx d x), ← Real.rpow_add hr_pos]; norm_num
  have ht1 : |(2 / 5 : ℝ) * (h6 d x) ^ (-(3 : ℝ) / 5) * h6''' d x| ≤
      367200 * (rx d x) ^ (-(13 : ℝ) / 5) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5),
        abs_of_pos (Real.rpow_pos_of_pos (h6_pos hd_pos) _)]
    calc (2 / 5 : ℝ) * (h6 d x) ^ (-(3 : ℝ) / 5) * |h6''' d x|
        ≤ (2 / 5 : ℝ) * (3 * (rx d x) ^ (-(3 : ℝ) / 5)) * (306000 / (rx d x) ^ 2) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hp1 (by norm_num)
          · exact abs_h6'''_le_inv_rx_sq hd
          · exact abs_nonneg _
          · positivity
      _ = 367200 * ((rx d x) ^ (-(3 : ℝ) / 5) * ((rx d x) ^ 2)⁻¹) := by ring
      _ = 367200 * (rx d x) ^ (-(13 : ℝ) / 5) := by rw [hmul1]
  have ht2 : |(18 / 25 : ℝ) * (h6 d x) ^ (-(8 : ℝ) / 5) * h6' d x * h6'' d x| ≤
      497664 * (rx d x) ^ (-(13 : ℝ) / 5) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 18 / 25),
        abs_of_pos (Real.rpow_pos_of_pos (h6_pos hd_pos) _)]
    calc (18 / 25 : ℝ) * (h6 d x) ^ (-(8 : ℝ) / 5) * |h6' d x| * |h6'' d x|
        ≤ (18 / 25 : ℝ) * (18 * (rx d x) ^ (-(8 : ℝ) / 5)) * 16 * (2400 / rx d x) := by
          apply mul_le_mul
          · apply mul_le_mul
            · exact mul_le_mul_of_nonneg_left hp2 (by norm_num)
            · exact abs_h6'_le hd
            · exact abs_nonneg _
            · positivity
          · exact abs_h6''_le_inv_rx hd
          · exact abs_nonneg _
          · positivity
      _ = 497664 * ((rx d x) ^ (-(8 : ℝ) / 5) * (rx d x)⁻¹) := by ring
      _ = 497664 * (rx d x) ^ (-(13 : ℝ) / 5) := by rw [hmul2]
  have ht3 : |(48 / 125 : ℝ) * (h6 d x) ^ (-(13 : ℝ) / 5) * (h6' d x) ^ 3| ≤
      200000 * (rx d x) ^ (-(13 : ℝ) / 5) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 48 / 125),
        abs_of_pos (Real.rpow_pos_of_pos (h6_pos hd_pos) _), abs_pow]
    have hh'3 : |h6' d x| ^ 3 ≤ 4096 := by
      have h := abs_h6'_le (x := x) hd
      calc |h6' d x| ^ 3 ≤ 16 ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h 3
        _ = 4096 := by norm_num
    calc (48 / 125 : ℝ) * (h6 d x) ^ (-(13 : ℝ) / 5) * |h6' d x| ^ 3
        ≤ (48 / 125 : ℝ) * (106 * (rx d x) ^ (-(13 : ℝ) / 5)) * 4096 := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hp3 (by norm_num)
          · exact hh'3
          · exact pow_nonneg (abs_nonneg _) 3
          · positivity
      _ = (20840448 / 125 : ℝ) * (rx d x) ^ (-(13 : ℝ) / 5) := by ring
      _ ≤ 200000 * (rx d x) ^ (-(13 : ℝ) / 5) := by
          nlinarith [Real.rpow_nonneg hr_pos.le (-(13 : ℝ) / 5)]
  unfold w6'''
  have h12 := abs_add_le
    ((2 / 5 : ℝ) * (h6 d x) ^ (-(3 : ℝ) / 5) * h6''' d x -
      (18 / 25 : ℝ) * (h6 d x) ^ (-(8 : ℝ) / 5) * h6' d x * h6'' d x)
    ((48 / 125 : ℝ) * (h6 d x) ^ (-(13 : ℝ) / 5) * (h6' d x) ^ 3)
  have h11 := abs_sub
    ((2 / 5 : ℝ) * (h6 d x) ^ (-(3 : ℝ) / 5) * h6''' d x)
    ((18 / 25 : ℝ) * (h6 d x) ^ (-(8 : ℝ) / 5) * h6' d x * h6'' d x)
  nlinarith [Real.rpow_nonneg hr_pos.le (-(13 : ℝ) / 5)]

/-! ### 3. 2D Potential `F6`, density `rho6`, and 1D FTC along any dual edge -/

/-- 2D potential `F₆(z) = G₆(y / w₆(x))`. -/
noncomputable def F6 (d : ℝ) (z : Plane) : ℝ :=
  G6 (z 1 / w6 d (z 0))

/-- 2D density `ρ₆(z) = g₆(y / w₆(x)) / w₆(x)`. -/
noncomputable def rho6 (d : ℝ) (z : Plane) : ℝ :=
  g6 (z 1 / w6 d (z 0)) / w6 d (z 0)

theorem F6_nonneg (d : ℝ) (z : Plane) : 0 ≤ F6 d z := G6_nonneg _
theorem F6_le_one (d : ℝ) (z : Plane) : F6 d z ≤ 1 := G6_le_one _

theorem F6_eq_G6_of_le_four {d : ℝ} {z : Plane} (h : z 0 ≤ 4) : F6 d z = G6 (z 1) := by
  unfold F6; rw [w6_eq_one_of_le_four h, div_one]

theorem F6_eq_G6_of_ge_sub_four {d : ℝ} {z : Plane} (h : d - 4 ≤ z 0) : F6 d z = G6 (z 1) := by
  unfold F6; rw [w6_eq_one_of_ge_sub_four h, div_one]

theorem F6_eq_zero_of_le_neg_w {d : ℝ} (hd : 0 < d) {z : Plane} (h : z 1 ≤ -w6 d (z 0)) :
    F6 d z = 0 := by
  apply G6_eq_zero_of_le_neg_one
  rw [div_le_iff₀ (w6_pos hd)]; linarith

theorem F6_eq_one_of_ge_w {d : ℝ} (hd : 0 < d) {z : Plane} (h : w6 d (z 0) ≤ z 1) :
    F6 d z = 1 := by
  apply G6_eq_one_of_one_le
  rw [le_div_iff₀ (w6_pos hd)]; linarith

theorem rho6_nonneg {d : ℝ} (hd : 0 < d) (z : Plane) : 0 ≤ rho6 d z :=
  div_nonneg (g6_nonneg _) (w6_pos hd).le

theorem rho6_eq_zero_of_abs_ge {d : ℝ} (hd : 0 < d) {z : Plane}
    (h : w6 d (z 0) ≤ |z 1|) : rho6 d z = 0 := by
  unfold rho6
  have hge : 1 ≤ |z 1 / w6 d (z 0)| := by
    rw [abs_div, abs_of_pos (w6_pos hd), le_div_iff₀ (w6_pos hd)]
    linarith
  rw [g6_eq_zero_of_one_le hge, zero_div]

/-- Exact 1D Fundamental Theorem of Calculus along any dual Delaunay edge `e`:
along the unit-speed parameterization `γ(s) = e.pSite + s • e.normal` (`s ∈ [0, e.a]`),
`F6 d e.qSite - F6 d e.pSite = ∫ s in 0..e.a, rho6 d (γ s) * (e.normal 1 - (γ s 1 / w6 d (γ s 0)) * w6' d (γ s 0) * e.normal 0)`. -/
theorem eq16_edge_ftc {S : Set Plane} (e : VoronoiEdge S) {d : ℝ} (hd : 0 < d) :
    let γ : ℝ → Plane := fun s => e.pSite + s • e.normal
    F6 d e.qSite - F6 d e.pSite =
      ∫ s in (0 : ℝ)..e.a,
        rho6 d (γ s) * (e.normal 1 - (γ s 1 / w6 d (γ s 0)) * w6' d (γ s 0) * e.normal 0) := by
  intro γ
  have ha_pos : 0 < e.a := dist_pos.mpr e.hpq
  have hγ0 : γ 0 = e.pSite := by simp [γ]
  have hγa : γ e.a = e.qSite := by
    have hn : e.normal = (dist e.pSite e.qSite)⁻¹ • (e.qSite - e.pSite) := by
      unfold VoronoiEdge.normal VoronoiEdge.tau
      exact e.normal_eq.symm
    have ha_ne : dist e.pSite e.qSite ≠ 0 := ne_of_gt ha_pos
    change e.pSite + dist e.pSite e.qSite • e.normal = e.qSite
    rw [hn, smul_smul, mul_inv_cancel₀ ha_ne, one_smul, add_sub_cancel]
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) e.a,
      HasDerivAt (fun t => F6 d (γ t))
        (rho6 d (γ s) * (e.normal 1 - (γ s 1 / w6 d (γ s 0)) * w6' d (γ s 0) * e.normal 0)) s := by
    intro s _
    have hx : HasDerivAt (fun t : ℝ => γ t 0) (e.normal 0) s := by
      have h1 : HasDerivAt (fun t : ℝ => t * e.normal 0) (1 * e.normal 0) s :=
        (hasDerivAt_id s).mul_const (e.normal 0)
      have h2 := (hasDerivAt_const s (e.pSite 0)).add h1
      have hfeq : (fun t : ℝ => γ t 0) = (fun _ : ℝ => e.pSite 0) + fun t : ℝ => t * e.normal 0 := by
        funext t; simp [γ]
      rw [hfeq]
      exact h2.congr_deriv (by ring)
    have hy : HasDerivAt (fun t : ℝ => γ t 1) (e.normal 1) s := by
      have h1 : HasDerivAt (fun t : ℝ => t * e.normal 1) (1 * e.normal 1) s :=
        (hasDerivAt_id s).mul_const (e.normal 1)
      have h2 := (hasDerivAt_const s (e.pSite 1)).add h1
      have hfeq : (fun t : ℝ => γ t 1) = (fun _ : ℝ => e.pSite 1) + fun t : ℝ => t * e.normal 1 := by
        funext t; simp [γ]
      rw [hfeq]
      exact h2.congr_deriv (by ring)
    have hw : HasDerivAt (fun t : ℝ => w6 d (γ t 0)) (w6' d (γ s 0) * e.normal 0) s := by
      exact (hasDerivAt_w6 hd (γ s 0)).comp s hx
    have hne : w6 d (γ s 0) ≠ 0 := ne_of_gt (w6_pos hd)
    have hdiv := hy.div hw hne
    have hcomp := hasDerivAt_comp_real hdiv (hasDerivAt_G6 (γ s 1 / w6 d (γ s 0)))
    have hveq : rho6 d (γ s) * (e.normal 1 - (γ s 1 / w6 d (γ s 0)) * w6' d (γ s 0) * e.normal 0) =
        g6 (γ s 1 / w6 d (γ s 0)) *
        ((e.normal 1 * w6 d (γ s 0) - γ s 1 * (w6' d (γ s 0) * e.normal 0)) /
          w6 d (γ s 0) ^ 2) := by
      unfold rho6; field_simp [hne]
    rw [hveq]
    exact hcomp
  have hcont_w : Continuous (w6 d) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_w6 hd x).continuousAt
  have hcont_w' : Continuous (w6' d) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_w6' hd x).continuousAt
  have hcont_γ0 : Continuous (fun s => γ s 0) := by
    have : (fun s => γ s 0) = fun s => e.pSite 0 + s * e.normal 0 := by funext s; simp [γ]
    rw [this]; exact continuous_const.add (continuous_id.mul continuous_const)
  have hcont_γ1 : Continuous (fun s => γ s 1) := by
    have : (fun s => γ s 1) = fun s => e.pSite 1 + s * e.normal 1 := by funext s; simp [γ]
    rw [this]; exact continuous_const.add (continuous_id.mul continuous_const)
  have hcont_integrand : Continuous (fun s =>
      rho6 d (γ s) * (e.normal 1 - (γ s 1 / w6 d (γ s 0)) * w6' d (γ s 0) * e.normal 0)) := by
    unfold rho6
    have hw_ne : ∀ s, w6 d (γ s 0) ≠ 0 := fun s => ne_of_gt (w6_pos hd)
    exact ((continuous_g6.comp (hcont_γ1.div (hcont_w.comp hcont_γ0) hw_ne)).div
      (hcont_w.comp hcont_γ0) hw_ne).mul
      (continuous_const.sub
        (((hcont_γ1.div (hcont_w.comp hcont_γ0) hw_ne).mul (hcont_w'.comp hcont_γ0)).mul
          continuous_const))
  have hint : IntervalIntegrable
      (fun s => rho6 d (γ s) * (e.normal 1 - (γ s 1 / w6 d (γ s 0)) * w6' d (γ s 0) * e.normal 0))
      MeasureTheory.volume 0 e.a :=
    hcont_integrand.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, hγ0, hγa]

/-! ### 4. Symmetric Tensor `T6`, Cofactor `A6`, and Cofactor Divergence Formula for `√2 * φ6` -/

/-- Auxiliary kernel `B₆(ξ) = g₆(ξ) + ξ g₆'(ξ)`. -/
noncomputable def B6 (ξ : ℝ) : ℝ := g6 ξ + ξ * g6' ξ

/-- Auxiliary kernel `C_g₆(ξ) = 2 g₆(ξ) + 4 ξ g₆'(ξ) + ξ² g₆''(ξ)`. -/
noncomputable def Cg6 (ξ : ℝ) : ℝ := 2 * g6 ξ + 4 * ξ * g6' ξ + ξ ^ 2 * g6'' ξ

theorem hasDerivAt_B6 (ξ : ℝ) :
    HasDerivAt B6 (2 * g6' ξ + ξ * g6'' ξ) ξ := by
  have h := (hasDerivAt_g6 ξ).add ((hasDerivAt_id ξ).mul (hasDerivAt_g6' ξ))
  have hfeq : (g6 + id * g6') = B6 := by funext y; simp [B6]
  have hveq : g6' ξ + (1 * g6' ξ + id ξ * g6'' ξ) = 2 * g6' ξ + ξ * g6'' ξ := by
    simp only [id_eq]; ring
  exact hfeq ▸ hveq ▸ h

theorem Cg6_eq_B6_identity (ξ : ℝ) : Cg6 ξ = 2 * B6 ξ + ξ * (2 * g6' ξ + ξ * g6'' ξ) := by
  unfold Cg6 B6; ring

theorem B6_eq_zero_of_one_le {ξ : ℝ} (h : 1 ≤ |ξ|) : B6 ξ = 0 := by
  unfold B6; rw [g6_eq_zero_of_one_le h, g6'_eq_zero_of_one_le h]; ring

theorem Cg6_eq_zero_of_one_le {ξ : ℝ} (h : 1 ≤ |ξ|) : Cg6 ξ = 0 := by
  unfold Cg6
  rw [g6_eq_zero_of_one_le h, g6'_eq_zero_of_one_le h, g6''_eq_zero_of_one_le h]
  ring

theorem abs_B6_le (ξ : ℝ) : |B6 ξ| ≤ 13 * c6 := by
  by_cases h : 1 ≤ |ξ|
  · rw [B6_eq_zero_of_one_le h, abs_zero]; linarith [c6_pos]
  · push Not at h
    unfold B6
    have h1 : |g6 ξ| ≤ c6 := by rw [abs_of_nonneg (g6_nonneg _)]; exact abs_g6_le _
    have h2 : |ξ * g6' ξ| ≤ 12 * c6 := by
      rw [abs_mul]
      calc |ξ| * |g6' ξ| ≤ 1 * (12 * c6) :=
            mul_le_mul h.le (abs_g6'_le ξ) (abs_nonneg _) (by norm_num)
        _ = 12 * c6 := one_mul _
    linarith [abs_add_le (g6 ξ) (ξ * g6' ξ)]

theorem abs_Cg6_le (ξ : ℝ) : |Cg6 ξ| ≤ 182 * c6 := by
  by_cases h : 1 ≤ |ξ|
  · rw [Cg6_eq_zero_of_one_le h, abs_zero]; linarith [c6_pos]
  · push Not at h
    unfold Cg6
    have h1 : |2 * g6 ξ| ≤ 2 * c6 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (g6_nonneg _)]
      linarith [abs_g6_le ξ]
    have h2 : |4 * ξ * g6' ξ| ≤ 48 * c6 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      calc 4 * |ξ| * |g6' ξ| ≤ 4 * 1 * (12 * c6) := by
            apply mul_le_mul (by linarith) (abs_g6'_le ξ) (abs_nonneg _) (by norm_num)
        _ = 48 * c6 := by ring
    have h3 : |ξ ^ 2 * g6'' ξ| ≤ 132 * c6 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ξ)]
      have hsq : ξ ^ 2 ≤ 1 := by have := abs_lt.mp h; nlinarith
      calc ξ ^ 2 * |g6'' ξ| ≤ 1 * (132 * c6) :=
            mul_le_mul hsq (abs_g6''_le ξ) (abs_nonneg _) (by norm_num)
        _ = 132 * c6 := one_mul _
    have ha := abs_add_le (2 * g6 ξ + 4 * ξ * g6' ξ) (ξ ^ 2 * g6'' ξ)
    have hb := abs_add_le (2 * g6 ξ) (4 * ξ * g6' ξ)
    linarith

/-- Components of the symmetric tensor `T₆ = (χ ρ / √2) (I/2 + v ⊗ v)`. -/
noncomputable def T6_xx (d x y : ℝ) : ℝ :=
  (chi6 d x * (g6 (y / w6 d x) / w6 d x) / Real.sqrt 2) * (1 / 2 + (y / w6 d x) ^ 2 * (w6' d x) ^ 2)

noncomputable def T6_xy (d x y : ℝ) : ℝ :=
  (chi6 d x * (g6 (y / w6 d x) / w6 d x) / Real.sqrt 2) * (-(y / w6 d x) * w6' d x)

noncomputable def T6_yy (d x y : ℝ) : ℝ :=
  (chi6 d x * (g6 (y / w6 d x) / w6 d x) / Real.sqrt 2) * (3 / 2)

/-- The test function `φ₆ = div (div (cof T₆))`. -/
noncomputable def phi6 (d : ℝ) (z : Plane) : ℝ :=
  let x := z 0
  let y := z 1
  let w := w6 d x
  let w' := w6' d x
  let w'' := w6'' d x
  let ξ := y / w
  let ρ := g6 ξ / w
  (1 / Real.sqrt 2) * (
    (3 / 2) * chi6'' d x * ρ -
    chi6' d x * (w' / w ^ 2) * B6 ξ +
    (chi6 d x / (2 * w ^ 3)) * (g6'' ξ + w' ^ 2 * Cg6 ξ + w * w'' * B6 ξ))

/-- Compact support of `phi6 d`: vanishes whenever `x ∉ (-3, d + 3)` or `|y| ≥ w₆(x)`. -/
theorem phi6_eq_zero_of_x_le {d : ℝ} (hd : 0 < d) {z : Plane} (h : z 0 ≤ -3) : phi6 d z = 0 := by
  unfold phi6; dsimp only
  rw [chi6_eq_zero_of_le h, chi6'_eq_zero_outside hd (Or.inl h),
      chi6''_eq_zero_outside hd (Or.inl h)]
  ring

theorem phi6_eq_zero_of_x_ge {d : ℝ} (hd : 0 < d) {z : Plane} (h : d + 3 ≤ z 0) : phi6 d z = 0 := by
  unfold phi6; dsimp only
  rw [chi6_eq_zero_of_ge h, chi6'_eq_zero_outside hd (Or.inr h),
      chi6''_eq_zero_outside hd (Or.inr h)]
  ring

theorem phi6_eq_zero_of_abs_y_ge {d : ℝ} (hd : 0 < d) {z : Plane}
    (h : w6 d (z 0) ≤ |z 1|) : phi6 d z = 0 := by
  unfold phi6; dsimp only
  have hge : 1 ≤ |z 1 / w6 d (z 0)| := by
    rw [abs_div, abs_of_pos (w6_pos hd), le_div_iff₀ (w6_pos hd)]; linarith
  rw [g6_eq_zero_of_one_le hge, g6''_eq_zero_of_one_le hge,
      B6_eq_zero_of_one_le hge, Cg6_eq_zero_of_one_le hge]
  ring

/-- Pointwise decay bound on `|φ₆(z)|` for `d > 100`:
`|phi6 d z| ≤ 400000 * (rx d (z 0)) ^ (-(6 : ℝ) / 5)`. -/
theorem abs_phi6_le {d : ℝ} (hd : 100 < d) (z : Plane) :
    |phi6 d z| ≤ 3000000 * (rx d (z 0)) ^ (-(6 : ℝ) / 5) := by
  have hd_pos : 0 < d := by linarith
  have hr_pos : 0 < rx d (z 0) := rx_pos d (z 0)
  have hw_pos : 0 < w6 d (z 0) := w6_pos hd_pos
  have hrx_ge1 : 1 ≤ rx d (z 0) := one_le_rx d (z 0)
  have hc6_le : c6 ≤ 3 / 2 := by unfold c6; norm_num
  have hinv_s2 : 1 / Real.sqrt 2 ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
    exact Real.one_le_sqrt.mpr (by norm_num)
  have hw_lower : (rx d (z 0)) ^ ((2 : ℝ) / 5) / 3 ≤ w6 d (z 0) := by
    have h1 := Real.rpow_le_rpow (div_nonneg hr_pos.le (by norm_num))
      (rx_div_six_le_h6 (x := z 0) hd) (by norm_num : (0 : ℝ) ≤ 2 / 5)
    have h6p : (6 : ℝ) ^ ((2 : ℝ) / 5) ≤ 3 :=
      le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num)
        (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]; norm_num)
    have hdiv : (rx d (z 0) / 6) ^ ((2 : ℝ) / 5) =
        (rx d (z 0)) ^ ((2 : ℝ) / 5) / 6 ^ ((2 : ℝ) / 5) :=
      Real.div_rpow hr_pos.le (by norm_num) _
    have hle : (rx d (z 0)) ^ ((2 : ℝ) / 5) / 3 ≤
        (rx d (z 0)) ^ ((2 : ℝ) / 5) / 6 ^ ((2 : ℝ) / 5) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hr_pos.le _)
        (Real.rpow_pos_of_pos (by norm_num) _) h6p
    exact le_trans hle (hdiv ▸ h1)
  have hw_inv_le : (w6 d (z 0))⁻¹ ≤ 3 * (rx d (z 0)) ^ (-(2 : ℝ) / 5) := by
    have hpos : 0 < (rx d (z 0)) ^ ((2 : ℝ) / 5) / 3 := by positivity
    calc (w6 d (z 0))⁻¹ ≤ ((rx d (z 0)) ^ ((2 : ℝ) / 5) / 3)⁻¹ :=
          inv_anti₀ hpos hw_lower
      _ = 3 * ((rx d (z 0)) ^ ((2 : ℝ) / 5))⁻¹ := by rw [inv_div]; ring
      _ = 3 * (rx d (z 0)) ^ (-(2 : ℝ) / 5) := by
          rw [← Real.rpow_neg hr_pos.le]; norm_num
  have hw_inv3_le : (w6 d (z 0)) ^ (-(3 : ℝ)) ≤ 27 * (rx d (z 0)) ^ (-(6 : ℝ) / 5) := by
    calc (w6 d (z 0)) ^ (-(3 : ℝ))
        = ((w6 d (z 0))⁻¹) ^ (3 : ℕ) := by
          rw [Real.rpow_neg hw_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
      _ ≤ (3 * (rx d (z 0)) ^ (-(2 : ℝ) / 5)) ^ (3 : ℕ) :=
          pow_le_pow_left₀ (inv_nonneg.mpr hw_pos.le) hw_inv_le 3
      _ = 27 * ((rx d (z 0)) ^ (-(2 : ℝ) / 5)) ^ (3 : ℕ) := by ring
      _ = 27 * (rx d (z 0)) ^ (-(6 : ℝ) / 5) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]; norm_num
  have hrx_m65_pos : 0 < (rx d (z 0)) ^ (-(6 : ℝ) / 5) := Real.rpow_pos_of_pos hr_pos _
  -- Term 1: (3/2) * chi6'' * ρ (supported where r_x ≤ 4!)
  have ht1 : |(3 / 2 : ℝ) * chi6'' d (z 0) * (g6 (z 1 / w6 d (z 0)) / w6 d (z 0))| ≤
      400 * (rx d (z 0)) ^ (-(6 : ℝ) / 5) := by
    by_cases hin : -2 ≤ z 0 ∧ z 0 ≤ d + 2
    · rw [chi6''_eq_zero_on_Icc hin.1 hin.2]; simp [hrx_m65_pos.le]
    · by_cases hout : z 0 ≤ -3 ∨ d + 3 ≤ z 0
      · rw [chi6''_eq_zero_outside hd_pos hout]; simp [hrx_m65_pos.le]
      · push Not at hin hout
        have hr_eq : rx d (z 0) = 1 := by
          unfold rx
          by_cases h0 : z 0 < -2
          · rw [max_eq_right (by linarith), min_eq_left (le_max_right _ _)]; ring
          · have hgt : d + 2 < z 0 := hin (by linarith)
            rw [max_eq_right (by linarith : d - z 0 ≤ 0), min_eq_right (le_max_right _ _)]; ring
        rw [hr_eq, Real.one_rpow, mul_one]
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
            abs_of_nonneg (div_nonneg (g6_nonneg _) hw_pos.le)]
        have hrho : g6 (z 1 / w6 d (z 0)) / w6 d (z 0) ≤ c6 := by
          calc g6 (z 1 / w6 d (z 0)) / w6 d (z 0)
              ≤ c6 / 1 := div_le_div₀ c6_pos.le (abs_g6_le _) zero_lt_one (one_le_w6 hd_pos)
            _ = c6 := div_one _
        calc (3 / 2 : ℝ) * |chi6'' d (z 0)| * (g6 (z 1 / w6 d (z 0)) / w6 d (z 0))
            ≤ (3 / 2 : ℝ) * (112 * c6) * c6 := by
              apply mul_le_mul (by linarith [abs_chi6''_le d (z 0)]) hrho
                (div_nonneg (g6_nonneg _) hw_pos.le) (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) c6_pos.le))
          _ ≤ 400 := by nlinarith [c6_pos]
  -- Term 2: chi6' * (w'/w²) * B6 (identically 0 because supports are disjoint!)
  have ht2 : chi6' d (z 0) * (w6' d (z 0) / (w6 d (z 0)) ^ 2) * B6 (z 1 / w6 d (z 0)) = 0 := by
    by_cases h4 : z 0 ≤ 4 ∨ d - 4 ≤ z 0
    · rw [w6'_eq_zero_outside h4]; ring
    · push Not at h4
      rw [chi6'_eq_zero_on_Icc (by linarith) (by linarith)]; ring
  -- Term 3: (chi6 / (2 w³)) * (g6'' + w'² Cg6 + w w'' B6)
  have ht3 : |(chi6 d (z 0) / (2 * (w6 d (z 0)) ^ 3)) *
      (g6'' (z 1 / w6 d (z 0)) + (w6' d (z 0)) ^ 2 * Cg6 (z 1 / w6 d (z 0)) +
        w6 d (z 0) * w6'' d (z 0) * B6 (z 1 / w6 d (z 0)))| ≤
      2800000 * (rx d (z 0)) ^ (-(6 : ℝ) / 5) := by
    have hpref : |chi6 d (z 0) / (2 * (w6 d (z 0)) ^ 3)| ≤
        (27 / 2 : ℝ) * (rx d (z 0)) ^ (-(6 : ℝ) / 5) := by
      rw [abs_of_nonneg (div_nonneg (chi6_nonneg d (z 0)) (by positivity))]
      have h1 : chi6 d (z 0) / (2 * (w6 d (z 0)) ^ 3) ≤ (1 / 2 : ℝ) * (w6 d (z 0)) ^ (-(3 : ℝ)) := by
        rw [Real.rpow_neg hw_pos.le, show (w6 d (z 0)) ^ (3 : ℝ) = (w6 d (z 0)) ^ (3 : ℕ) by
              exact_mod_cast Real.rpow_natCast _ 3]
        have := chi6_le_one d (z 0)
        rw [div_le_iff₀ (by positivity)]
        field_simp [ne_of_gt hw_pos]
        linarith
      calc chi6 d (z 0) / (2 * (w6 d (z 0)) ^ 3)
          ≤ (1 / 2 : ℝ) * (w6 d (z 0)) ^ (-(3 : ℝ)) := h1
        _ ≤ (1 / 2 : ℝ) * (27 * (rx d (z 0)) ^ (-(6 : ℝ) / 5)) :=
            mul_le_mul_of_nonneg_left hw_inv3_le (by norm_num)
        _ = (27 / 2 : ℝ) * (rx d (z 0)) ^ (-(6 : ℝ) / 5) := by ring
    have hw'_bd : (w6' d (z 0)) ^ 2 ≤ 400 := by
      have h1 : (rx d (z 0)) ^ (-(3 : ℝ) / 5) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hrx_ge1 (by norm_num)
      have h2 := abs_w6'_le_decay (x := z 0) hd
      have h3 : |w6' d (z 0)| ≤ 20 := by linarith
      nlinarith [sq_abs (w6' d (z 0)), abs_nonneg (w6' d (z 0))]
    have hww''_bd : |w6 d (z 0) * w6'' d (z 0)| ≤ 4100 := by
      rw [abs_mul, abs_of_pos hw_pos]
      have hw_le : w6 d (z 0) ≤ (rx d (z 0)) ^ ((2 : ℝ) / 5) :=
        Real.rpow_le_rpow (h6_pos hd_pos).le (h6_le_rx hd_pos) (by norm_num)
      have hprod : (rx d (z 0)) ^ ((2 : ℝ) / 5) * (rx d (z 0)) ^ (-(8 : ℝ) / 5) =
          (rx d (z 0)) ^ (-(6 : ℝ) / 5) := by
        rw [← Real.rpow_add hr_pos]; norm_num
      have hle1 : (rx d (z 0)) ^ (-(6 : ℝ) / 5) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hrx_ge1 (by norm_num)
      calc w6 d (z 0) * |w6'' d (z 0)|
          ≤ (rx d (z 0)) ^ ((2 : ℝ) / 5) * (4100 * (rx d (z 0)) ^ (-(8 : ℝ) / 5)) :=
            mul_le_mul hw_le (abs_w6''_le_decay hd) (abs_nonneg _) (Real.rpow_nonneg hr_pos.le _)
        _ = 4100 * ((rx d (z 0)) ^ ((2 : ℝ) / 5) * (rx d (z 0)) ^ (-(8 : ℝ) / 5)) := by ring
        _ = 4100 * (rx d (z 0)) ^ (-(6 : ℝ) / 5) := by rw [hprod]
        _ ≤ 4100 := by nlinarith
    have hinner : |g6'' (z 1 / w6 d (z 0)) + (w6' d (z 0)) ^ 2 * Cg6 (z 1 / w6 d (z 0)) +
        w6 d (z 0) * w6'' d (z 0) * B6 (z 1 / w6 d (z 0))| ≤ 200000 := by
      have ha : |g6'' (z 1 / w6 d (z 0))| ≤ 132 * c6 := abs_g6''_le _
      have hb : |(w6' d (z 0)) ^ 2 * Cg6 (z 1 / w6 d (z 0))| ≤ 400 * (182 * c6) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul hw'_bd (abs_Cg6_le _) (abs_nonneg _) (by norm_num)
      have hc : |w6 d (z 0) * w6'' d (z 0) * B6 (z 1 / w6 d (z 0))| ≤ 4100 * (13 * c6) := by
        rw [abs_mul]
        exact mul_le_mul hww''_bd (abs_B6_le _) (abs_nonneg _) (by norm_num)
      have hs1 := abs_add_le
        (g6'' (z 1 / w6 d (z 0)) + (w6' d (z 0)) ^ 2 * Cg6 (z 1 / w6 d (z 0)))
        (w6 d (z 0) * w6'' d (z 0) * B6 (z 1 / w6 d (z 0)))
      have hs2 := abs_add_le
        (g6'' (z 1 / w6 d (z 0))) ((w6' d (z 0)) ^ 2 * Cg6 (z 1 / w6 d (z 0)))
      nlinarith [c6_pos]
    rw [abs_mul]
    calc |chi6 d (z 0) / (2 * (w6 d (z 0)) ^ 3)| *
          |g6'' (z 1 / w6 d (z 0)) + (w6' d (z 0)) ^ 2 * Cg6 (z 1 / w6 d (z 0)) +
            w6 d (z 0) * w6'' d (z 0) * B6 (z 1 / w6 d (z 0))|
        ≤ ((27 / 2 : ℝ) * (rx d (z 0)) ^ (-(6 : ℝ) / 5)) * 200000 :=
          mul_le_mul hpref hinner (abs_nonneg _) (by positivity)
      _ = 2700000 * (rx d (z 0)) ^ (-(6 : ℝ) / 5) := by ring
      _ ≤ 2800000 * (rx d (z 0)) ^ (-(6 : ℝ) / 5) := by linarith
  unfold phi6; dsimp only
  rw [ht2, sub_zero, abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.sqrt 2)]
  have hsum := abs_add_le
    ((3 / 2 : ℝ) * chi6'' d (z 0) * (g6 (z 1 / w6 d (z 0)) / w6 d (z 0)))
    ((chi6 d (z 0) / (2 * (w6 d (z 0)) ^ 3)) *
      (g6'' (z 1 / w6 d (z 0)) + (w6' d (z 0)) ^ 2 * Cg6 (z 1 / w6 d (z 0)) +
        w6 d (z 0) * w6'' d (z 0) * B6 (z 1 / w6 d (z 0))))
  calc (1 / Real.sqrt 2) * |_ + _|
      ≤ 1 * (400 * (rx d (z 0)) ^ (-(6 : ℝ) / 5) + 2800000 * (rx d (z 0)) ^ (-(6 : ℝ) / 5)) :=
        mul_le_mul hinv_s2 (by linarith) (abs_nonneg _) (by norm_num)
    _ ≤ 3000000 * (rx d (z 0)) ^ (-(6 : ℝ) / 5) := by linarith

/-- Exact algebraic/differential cofactor divergence identity:
for `T₆ = (χ ρ / √2) (I/2 + v ⊗ v)`, the second-order divergence of `cof T₆`
`∂_yy T₆_xx + ∂_xx T₆_yy - 2 ∂_xy T₆_xy` equals `phi6 d z` identically. -/
theorem eq20_div_div_cof_T6 {d : ℝ} (hd : 0 < d) (x y : ℝ) :
    let w := w6 d x
    let w' := w6' d x
    let w'' := w6'' d x
    let ξ := y / w
    let dyy_xx := (chi6 d x / Real.sqrt 2) *
      (g6'' ξ / (2 * w ^ 3) + w' ^ 2 * Cg6 ξ / w ^ 3)
    let dxx_yy := (3 / (2 * Real.sqrt 2)) *
      (chi6'' d x * (g6 ξ / w) - 2 * chi6' d x * (w' / w ^ 2) * B6 ξ -
       chi6 d x * (w'' / w ^ 2) * B6 ξ + chi6 d x * (w' ^ 2 / w ^ 3) * Cg6 ξ)
    let dxy_xy := -(1 / Real.sqrt 2) *
      (chi6' d x * (w' / w ^ 2) * B6 ξ + chi6 d x * (w'' / w ^ 2) * B6 ξ -
       chi6 d x * (w' ^ 2 / w ^ 3) * Cg6 ξ)
    dyy_xx + dxx_yy - 2 * dxy_xy = phi6 d (WithLp.toLp 2 ![x, y]) := by
  intro w w' w'' ξ dyy_xx dxx_yy dxy_xy
  have hw_ne : w ≠ 0 := ne_of_gt (w6_pos hd)
  have hs_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  dsimp only [dyy_xx, dxx_yy, dxy_xy, phi6]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  dsimp only [w, w', w'', ξ]
  field_simp [hw_ne, hs_ne]
  ring

/-- True partial derivative `∂_yy (T6_xx) = (χ / √2) (g₆'' / (2 w³) + (w')² C_g₆ / w³)`
(applied to the first `y`-derivative `∂_y T6_xx`). -/
theorem hasDerivAt_T6_xx_yy {d : ℝ} (hd : 0 < d) (x y : ℝ) :
    HasDerivAt
      (fun y' => (chi6 d x * (g6' (y' / w6 d x) / (2 * (w6 d x) ^ 2) +
        (w6' d x) ^ 2 * (2 * (y' / w6 d x) * g6 (y' / w6 d x) +
          (y' / w6 d x) ^ 2 * g6' (y' / w6 d x)) / (w6 d x) ^ 2) / Real.sqrt 2))
      ((chi6 d x / Real.sqrt 2) *
        (g6'' (y / w6 d x) / (2 * (w6 d x) ^ 3) +
          (w6' d x) ^ 2 * Cg6 (y / w6 d x) / (w6 d x) ^ 3)) y := by
  set w := w6 d x
  have hw_ne : w ≠ 0 := ne_of_gt (w6_pos hd)
  have hξ : HasDerivAt (fun y' : ℝ => y' / w) (1 / w) y := by
    simpa [id_eq] using (hasDerivAt_id y).div_const w
  have hg : HasDerivAt (fun y' : ℝ => g6 (y' / w)) (g6' (y / w) * (1 / w)) y := by
    simpa [Function.comp_def] using (hasDerivAt_g6 (y / w)).comp y hξ
  have hg' : HasDerivAt (fun y' : ℝ => g6' (y' / w)) (g6'' (y / w) * (1 / w)) y := by
    simpa [Function.comp_def] using (hasDerivAt_g6' (y / w)).comp y hξ
  have hterm1 : HasDerivAt (fun y' : ℝ => g6' (y' / w) / (2 * w ^ 2))
      (g6'' (y / w) / (2 * w ^ 3)) y := by
    have h := hg'.div_const (2 * w ^ 2)
    have hval : g6'' (y / w) * (1 / w) / (2 * w ^ 2) = g6'' (y / w) / (2 * w ^ 3) := by
      field_simp [hw_ne]
    exact hval ▸ h
  have hsq : HasDerivAt (fun y' : ℝ => (y' / w) ^ 2) (2 * (y / w) * (1 / w)) y := by
    have h := hξ.pow 2
    have hval : ((2 : ℕ) : ℝ) * (y / w) ^ (2 - 1) * (1 / w) = 2 * (y / w) * (1 / w) := by
      simp [pow_one]
    exact hval ▸ (by simpa [Pi.pow_def] using h)
  have h2ξg := (hξ.const_mul (2 : ℝ)).mul hg
  have hξ2g' := hsq.mul hg'
  have hterm2 := ((h2ξg.add hξ2g').div_const (w ^ 2)).const_mul ((w6' d x) ^ 2)
  have hsum := ((hterm1.add hterm2).const_mul (chi6 d x)).div_const (Real.sqrt 2)
  have hveq : (chi6 d x / Real.sqrt 2) *
      (g6'' (y / w) / (2 * w ^ 3) + w6' d x ^ 2 * Cg6 (y / w) / w ^ 3) =
      chi6 d x * (g6'' (y / w) / (2 * w ^ 3) +
        w6' d x ^ 2 * ((2 * (1 / w) * g6 (y / w) + 2 * (y / w) * (g6' (y / w) * (1 / w)) +
          (2 * (y / w) * (1 / w) * g6' (y / w) + (y / w) ^ 2 * (g6'' (y / w) * (1 / w)))) /
          w ^ 2)) / Real.sqrt 2 := by
    unfold Cg6; field_simp [hw_ne]; ring
  rw [hveq]
  simpa only [Pi.add_apply, Pi.mul_apply, mul_div_assoc] using hsum

/-- True trace integral bound: for every `x : ℝ`,
`∫ y in (-w₆(x))..(w₆(x)), (T6_xx d x y + T6_yy d x y) ≤ √2 * chi6 d x * (1 + (w6' d x)² / 2)`. -/
theorem trace_integral_x_le {d : ℝ} (hd : 0 < d) (x : ℝ) :
    ∫ y in (-w6 d x)..(w6 d x), (T6_xx d x y + T6_yy d x y) ≤
      Real.sqrt 2 * chi6 d x * (1 + (w6' d x) ^ 2 / 2) := by
  set w := w6 d x
  have hw_pos : 0 < w := w6_pos hd
  have hw_ne : w ≠ 0 := ne_of_gt hw_pos
  have hpoint : ∀ y ∈ Set.Icc (-w) w,
      T6_xx d x y + T6_yy d x y ≤
        (chi6 d x * (g6 (y / w) / w) / Real.sqrt 2) * (2 + (w6' d x) ^ 2) := by
    intro y hy
    have hξsq : (y / w) ^ 2 ≤ 1 := by
      have : |y / w| ≤ 1 := by rw [abs_div, abs_of_pos hw_pos, div_le_one hw_pos]; exact abs_le.mpr hy
      nlinarith [sq_abs (y / w), abs_nonneg (y / w)]
    have hfac_nn : 0 ≤ chi6 d x * (g6 (y / w) / w) / Real.sqrt 2 :=
      div_nonneg (mul_nonneg (chi6_nonneg d x) (div_nonneg (g6_nonneg _) hw_pos.le))
        (Real.sqrt_nonneg 2)
    unfold T6_xx T6_yy
    change (chi6 d x * (g6 (y / w) / w) / Real.sqrt 2) * (1 / 2 + (y / w) ^ 2 * (w6' d x) ^ 2) +
        (chi6 d x * (g6 (y / w) / w) / Real.sqrt 2) * (3 / 2) ≤
      (chi6 d x * (g6 (y / w) / w) / Real.sqrt 2) * (2 + (w6' d x) ^ 2)
    have hinner : 1 / 2 + (y / w) ^ 2 * (w6' d x) ^ 2 + 3 / 2 ≤ 2 + (w6' d x) ^ 2 := by
      nlinarith [sq_nonneg (w6' d x)]
    calc (chi6 d x * (g6 (y / w) / w) / Real.sqrt 2) * (1 / 2 + (y / w) ^ 2 * (w6' d x) ^ 2) +
            (chi6 d x * (g6 (y / w) / w) / Real.sqrt 2) * (3 / 2)
        = (chi6 d x * (g6 (y / w) / w) / Real.sqrt 2) *
            (1 / 2 + (y / w) ^ 2 * (w6' d x) ^ 2 + 3 / 2) := by ring
      _ ≤ (chi6 d x * (g6 (y / w) / w) / Real.sqrt 2) * (2 + (w6' d x) ^ 2) :=
          mul_le_mul_of_nonneg_left hinner hfac_nn
  have hcont_l : Continuous (fun y => T6_xx d x y + T6_yy d x y) := by
    unfold T6_xx T6_yy
    exact (continuous_const.mul (continuous_g6.comp (continuous_id.div_const w) |>.div_const w)
      |>.div_const _ |>.mul (continuous_const.add ((continuous_id.div_const w).pow 2 |>.mul continuous_const))).add
      (continuous_const.mul (continuous_g6.comp (continuous_id.div_const w) |>.div_const w)
        |>.div_const _ |>.mul continuous_const)
  have hcont_r : Continuous (fun y =>
      (chi6 d x * (g6 (y / w) / w) / Real.sqrt 2) * (2 + (w6' d x) ^ 2)) :=
    (continuous_const.mul ((continuous_g6.comp (continuous_id.div_const w)).div_const w)
      |>.div_const _).mul continuous_const
  have hle : ∫ y in (-w)..w, (T6_xx d x y + T6_yy d x y) ≤
      ∫ y in (-w)..w, (chi6 d x * (g6 (y / w) / w) / Real.sqrt 2) * (2 + (w6' d x) ^ 2) :=
    intervalIntegral.integral_mono_on (by linarith)
      (hcont_l.intervalIntegrable _ _) (hcont_r.intervalIntegrable _ _) hpoint
  have hmass : ∫ y in (-w)..w, g6 (y / w) / w = 1 := by
    have hcomp : ∫ y in (-w)..w, g6 (y / w) = w * ∫ ξ in (-1 : ℝ)..1, g6 ξ := by
      have h := intervalIntegral.integral_comp_div (f := g6) hw_ne (a := -w) (b := w)
      rw [show -w / w = -1 by field_simp [hw_ne], show w / w = 1 by field_simp [hw_ne]] at h
      simpa [smul_eq_mul] using h
    rw [intervalIntegral.integral_div, hcomp, integral_g6, mul_one, div_self hw_ne]
  have heval : ∫ y in (-w)..w,
      (chi6 d x * (g6 (y / w) / w) / Real.sqrt 2) * (2 + (w6' d x) ^ 2) =
      Real.sqrt 2 * chi6 d x * (1 + (w6' d x) ^ 2 / 2) := by
    have hrw : (fun y => (chi6 d x * (g6 (y / w) / w) / Real.sqrt 2) * (2 + (w6' d x) ^ 2)) =
        fun y => (chi6 d x / Real.sqrt 2 * (2 + (w6' d x) ^ 2)) * (g6 (y / w) / w) := by
      funext y; ring
    rw [hrw, intervalIntegral.integral_const_mul, hmass, mul_one]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [hs_ne]
    rw [hsq]
  linarith

/-! ### 6.4 Pointwise `‖∇φ₆(z)‖` bounds -/

/-- Explicit derivative of `B₆(ξ) = g₆(ξ) + ξ g₆'(ξ)`. -/
noncomputable def B6' (ξ : ℝ) : ℝ := 2 * g6' ξ + ξ * g6'' ξ

/-- Explicit derivative of `Cg₆(ξ) = 2 g₆(ξ) + 4 ξ g₆'(ξ) + ξ² g₆''(ξ)`. -/
noncomputable def Cg6' (ξ : ℝ) : ℝ := 6 * g6' ξ + 6 * ξ * g6'' ξ + ξ ^ 2 * g6''' ξ

theorem B6'_eq_zero_of_one_le {ξ : ℝ} (h : 1 ≤ |ξ|) : B6' ξ = 0 := by
  unfold B6'; rw [g6'_eq_zero_of_one_le h, g6''_eq_zero_of_one_le h]; ring

theorem Cg6'_eq_zero_of_one_le {ξ : ℝ} (h : 1 ≤ |ξ|) : Cg6' ξ = 0 := by
  unfold Cg6'
  rw [g6'_eq_zero_of_one_le h, g6''_eq_zero_of_one_le h, g6'''_eq_zero_of_one_le h]
  ring

theorem hasDerivAt_Cg6 (ξ : ℝ) : HasDerivAt Cg6 (Cg6' ξ) ξ := by
  have h1 := (hasDerivAt_g6 ξ).const_mul (2 : ℝ)
  have h2 := ((hasDerivAt_id ξ).const_mul (4 : ℝ)).mul (hasDerivAt_g6' ξ)
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * ξ) ξ := by
    have h := (hasDerivAt_id ξ).pow 2
    have hval : ((2 : ℕ) : ℝ) * ξ ^ (2 - 1) * 1 = 2 * ξ := by simp [pow_one]
    exact hval ▸ (by simpa [Pi.pow_def] using h)
  have h3 := hsq.mul (hasDerivAt_g6'' ξ)
  have hsum := (h1.add h2).add h3
  have hfeq : Cg6 = ((fun t : ℝ => 2 * g6 t) +
      (fun t : ℝ => 4 * t) * g6') + (fun t : ℝ => t ^ 2) * g6'' := by
    funext t; simp only [Pi.add_apply, Pi.mul_apply, Cg6]
  have hveq : Cg6' ξ = (2 * g6' ξ + (4 * 1 * g6' ξ + 4 * ξ * g6'' ξ)) +
      (2 * ξ * g6'' ξ + ξ ^ 2 * g6''' ξ) := by
    unfold Cg6'; ring
  rw [hfeq, hveq]
  exact hsum

theorem abs_B6'_le (ξ : ℝ) : |B6' ξ| ≤ 156 * c6 := by
  by_cases h : 1 ≤ |ξ|
  · rw [B6'_eq_zero_of_one_le h, abs_zero]; linarith [c6_pos]
  · push Not at h
    unfold B6'
    have h1 : |2 * g6' ξ| ≤ 24 * c6 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [abs_g6'_le ξ]
    have h2 : |ξ * g6'' ξ| ≤ 132 * c6 := by
      rw [abs_mul]
      calc |ξ| * |g6'' ξ| ≤ 1 * (132 * c6) :=
            mul_le_mul h.le (abs_g6''_le ξ) (abs_nonneg _) (by norm_num)
        _ = 132 * c6 := one_mul _
    linarith [abs_add_le (2 * g6' ξ) (ξ * g6'' ξ)]

theorem abs_Cg6'_le (ξ : ℝ) : |Cg6' ξ| ≤ 2544 * c6 := by
  by_cases h : 1 ≤ |ξ|
  · rw [Cg6'_eq_zero_of_one_le h, abs_zero]; linarith [c6_pos]
  · push Not at h
    unfold Cg6'
    have h1 : |6 * g6' ξ| ≤ 72 * c6 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; linarith [abs_g6'_le ξ]
    have h2 : |6 * ξ * g6'' ξ| ≤ 792 * c6 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      calc 6 * |ξ| * |g6'' ξ| ≤ 6 * 1 * (132 * c6) :=
            mul_le_mul (by linarith) (abs_g6''_le ξ) (abs_nonneg _) (by norm_num)
        _ = 792 * c6 := by ring
    have h3 : |ξ ^ 2 * g6''' ξ| ≤ 1680 * c6 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ξ)]
      have hsq : ξ ^ 2 ≤ 1 := by have := abs_lt.mp h; nlinarith
      calc ξ ^ 2 * |g6''' ξ| ≤ 1 * (1680 * c6) :=
            mul_le_mul hsq (abs_g6'''_le ξ) (abs_nonneg _) (by norm_num)
        _ = 1680 * c6 := one_mul _
    have ha := abs_add_le (6 * g6' ξ + 6 * ξ * g6'' ξ) (ξ ^ 2 * g6''' ξ)
    have hb := abs_add_le (6 * g6' ξ) (6 * ξ * g6'' ξ)
    linarith

/-- Disjoint-support simplification of `phi6` for `d > 100`. -/
theorem phi6_eq_simplified {d : ℝ} (hd : 100 < d) (x y : ℝ) :
    phi6 d (WithLp.toLp 2 ![x, y]) =
      (1 / Real.sqrt 2) * (
        (3 / 2) * chi6'' d x * (g6 (y / w6 d x) / w6 d x) +
        (chi6 d x / (2 * (w6 d x) ^ 3)) *
          (g6'' (y / w6 d x) + (w6' d x) ^ 2 * Cg6 (y / w6 d x) +
            w6 d x * w6'' d x * B6 (y / w6 d x))) := by
  unfold phi6; dsimp only
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hz : chi6' d x * (w6' d x / (w6 d x) ^ 2) * B6 (y / w6 d x) = 0 := by
    by_cases h4 : x ≤ 4 ∨ d - 4 ≤ x
    · rw [w6'_eq_zero_outside h4]; ring
    · push Not at h4
      rw [chi6'_eq_zero_on_Icc (by linarith) (by linarith)]; ring
  rw [hz, sub_zero]

/-- Explicit partial derivative `∂_y φ₆(z)` (exact for `d > 100`). -/
noncomputable def phi6_dy (d : ℝ) (z : Plane) : ℝ :=
  let x := z 0
  let y := z 1
  let w := w6 d x
  let w' := w6' d x
  let w'' := w6'' d x
  let ξ := y / w
  (1 / Real.sqrt 2) * (
    (3 / 2) * chi6'' d x * (g6' ξ / w ^ 2) +
    (chi6 d x / (2 * w ^ 4)) * (g6''' ξ + w' ^ 2 * Cg6' ξ + w * w'' * B6' ξ))

/-- Explicit partial derivative `∂_x φ₆(z)` (exact for `d > 100`). -/
noncomputable def phi6_dx (d : ℝ) (z : Plane) : ℝ :=
  let x := z 0
  let y := z 1
  let w := w6 d x
  let w' := w6' d x
  let w'' := w6'' d x
  let w''' := w6''' d x
  let ξ := y / w
  let S := g6'' ξ + w' ^ 2 * Cg6 ξ + w * w'' * B6 ξ
  let S_x := -(ξ * w' / w) * (g6''' ξ + w' ^ 2 * Cg6' ξ + w * w'' * B6' ξ) +
    2 * w' * w'' * Cg6 ξ + (w' * w'' + w * w''') * B6 ξ
  (1 / Real.sqrt 2) * (
    (3 / 2) * chi6''' d x * (g6 ξ / w) +
    ((chi6' d x / (2 * w ^ 3)) - (3 * chi6 d x * w' / (2 * w ^ 4))) * S +
    (chi6 d x / (2 * w ^ 3)) * S_x)

/-- True partial derivative `∂_y φ₆(x, y) = phi6_dy d (x, y)` for `d > 100`. -/
theorem hasDerivAt_phi6_y {d : ℝ} (hd : 100 < d) (x y : ℝ) :
    HasDerivAt (fun y' : ℝ => phi6 d (WithLp.toLp 2 ![x, y']))
      (phi6_dy d (WithLp.toLp 2 ![x, y])) y := by
  have hd_pos : 0 < d := by linarith
  set w := w6 d x
  have hw_ne : w ≠ 0 := ne_of_gt (w6_pos hd_pos)
  have hξ : HasDerivAt (fun y' : ℝ => y' / w) (1 / w) y := by
    simpa [id_eq] using (hasDerivAt_id y).div_const w
  have hg := hasDerivAt_comp_real hξ (hasDerivAt_g6 (y / w))
  have hg'' := hasDerivAt_comp_real hξ (hasDerivAt_g6'' (y / w))
  have hCg := hasDerivAt_comp_real hξ (hasDerivAt_Cg6 (y / w))
  have hB := hasDerivAt_comp_real hξ (hasDerivAt_B6 (y / w))
  have hA := (hg.div_const w).const_mul ((3 / 2 : ℝ) * chi6'' d x)
  have hS := (hg''.add (hCg.const_mul ((w6' d x) ^ 2))).add (hB.const_mul (w * w6'' d x))
  have hBpart := hS.const_mul (chi6 d x / (2 * w ^ 3))
  have htot := (hA.add hBpart).const_mul (1 / Real.sqrt 2)
  have hfeq : (fun y' : ℝ => phi6 d (WithLp.toLp 2 ![x, y'])) =
      fun y' : ℝ => (1 / Real.sqrt 2) * (
        (3 / 2) * chi6'' d x * (g6 (y' / w) / w) +
        (chi6 d x / (2 * w ^ 3)) *
          (g6'' (y' / w) + (w6' d x) ^ 2 * Cg6 (y' / w) +
            w * w6'' d x * B6 (y' / w))) := by
    funext y'; exact phi6_eq_simplified hd x y'
  rw [hfeq]
  refine htot.congr_deriv ?_
  unfold phi6_dy; dsimp only
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  change (1 / Real.sqrt 2) * (
      (3 / 2) * chi6'' d x * (g6' (y / w) * (1 / w) / w) +
      (chi6 d x / (2 * w ^ 3)) *
        (g6''' (y / w) * (1 / w) + w6' d x ^ 2 * (Cg6' (y / w) * (1 / w)) +
          w * w6'' d x * (B6' (y / w) * (1 / w)))) =
    (1 / Real.sqrt 2) * (
      (3 / 2) * chi6'' d x * (g6' (y / w) / w ^ 2) +
      (chi6 d x / (2 * w ^ 4)) *
        (g6''' (y / w) + w6' d x ^ 2 * Cg6' (y / w) +
          w * w6'' d x * B6' (y / w)))
  field_simp [hw_ne]

/-- True partial derivative `∂_x φ₆(x, y) = phi6_dx d (x, y)` for `d > 100`. -/
theorem hasDerivAt_phi6_x {d : ℝ} (hd : 100 < d) (x y : ℝ) :
    HasDerivAt (fun x' : ℝ => phi6 d (WithLp.toLp 2 ![x', y]))
      (phi6_dx d (WithLp.toLp 2 ![x, y])) x := by
  have hd_pos : 0 < d := by linarith
  set w := w6 d x
  have hw_ne : w ≠ 0 := ne_of_gt (w6_pos hd_pos)
  have hχ := hasDerivAt_chi6 d x
  have hχ'' := hasDerivAt_chi6'' d x
  have hw := hasDerivAt_w6 hd_pos x
  have hw' := hasDerivAt_w6' hd_pos x
  have hw'' := hasDerivAt_w6'' hd_pos x
  have hξ : HasDerivAt (fun x' : ℝ => y / w6 d x') (-(y / w) * w6' d x / w) x := by
    have h := (hasDerivAt_const x y).div hw hw_ne
    refine h.congr_deriv ?_
    change (0 * w - y * w6' d x) / w ^ 2 = -(y / w) * w6' d x / w
    field_simp [hw_ne]
    ring
  have hg := hasDerivAt_comp_real hξ (hasDerivAt_g6 (y / w))
  have hg'' := hasDerivAt_comp_real hξ (hasDerivAt_g6'' (y / w))
  have hCg := hasDerivAt_comp_real hξ (hasDerivAt_Cg6 (y / w))
  have hB := hasDerivAt_comp_real hξ (hasDerivAt_B6 (y / w))
  -- First term: (3/2) * chi6''(x') * (g6(y/w(x')) / w(x'))
  have hA := (hχ''.const_mul (3 / 2 : ℝ)).mul (hg.div hw hw_ne)
  -- Prefactor chi6(x') / (2 * w(x')^3)
  have hw3 : HasDerivAt (fun x' : ℝ => 2 * (w6 d x') ^ 3) (6 * w ^ 2 * w6' d x) x := by
    have h := (hw.pow 3).const_mul (2 : ℝ)
    have hval : 2 * (((3 : ℕ) : ℝ) * w ^ (3 - 1) * w6' d x) = 6 * w ^ 2 * w6' d x := by
      norm_num; ring
    exact hval ▸ (by simpa [Pi.pow_def] using h)
  have hpref := hχ.div hw3 (by positivity : 2 * w ^ 3 ≠ 0)
  -- Inner sum S(x')
  have hw'2 : HasDerivAt (fun x' : ℝ => (w6' d x') ^ 2) (2 * w6' d x * w6'' d x) x := by
    have h := hw'.pow 2
    have hval : ((2 : ℕ) : ℝ) * w6' d x ^ (2 - 1) * w6'' d x = 2 * w6' d x * w6'' d x := by
      simp [pow_one]
    exact hval ▸ (by simpa [Pi.pow_def] using h)
  have hww'' := hw.mul hw''
  have hS := (hg''.add (hw'2.mul hCg)).add (hww''.mul hB)
  have htot := (hA.add (hpref.mul hS)).const_mul (1 / Real.sqrt 2)
  have hfeq : (fun x' : ℝ => phi6 d (WithLp.toLp 2 ![x', y])) =
      fun x' : ℝ => (1 / Real.sqrt 2) * (
        (3 / 2) * chi6'' d x' * (g6 (y / w6 d x') / w6 d x') +
        (chi6 d x' / (2 * (w6 d x') ^ 3)) *
          (g6'' (y / w6 d x') + (w6' d x') ^ 2 * Cg6 (y / w6 d x') +
            w6 d x' * w6'' d x' * B6 (y / w6 d x'))) := by
    funext x'; exact phi6_eq_simplified hd x' y
  rw [hfeq]
  refine htot.congr_deriv ?_
  -- On support of chi6'', w' = 0 so the derivative of g6(y/w)/w vanishes!
  have hA_zero : chi6'' d x * (g6' (y / w) * (-(y / w) * w6' d x / w) * w -
      g6 (y / w) * w6' d x) = 0 := by
    by_cases h4 : x ≤ 4 ∨ d - 4 ≤ x
    · rw [w6'_eq_zero_outside h4]; ring
    · push Not at h4
      rw [chi6''_eq_zero_on_Icc (by linarith) (by linarith)]; ring
  unfold phi6_dx; dsimp only
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  change (1 / Real.sqrt 2) * (
      (3 / 2 * chi6''' d x * (g6 (y / w) / w) +
        3 / 2 * chi6'' d x *
          ((g6' (y / w) * (-(y / w) * w6' d x / w) * w - g6 (y / w) * w6' d x) / w ^ 2)) +
      ((chi6' d x * (2 * w ^ 3) - chi6 d x * (6 * w ^ 2 * w6' d x)) / (2 * w ^ 3) ^ 2 *
          (g6'' (y / w) + w6' d x ^ 2 * Cg6 (y / w) + w * w6'' d x * B6 (y / w)) +
        chi6 d x / (2 * w ^ 3) *
          (g6''' (y / w) * (-(y / w) * w6' d x / w) +
            (2 * w6' d x * w6'' d x * Cg6 (y / w) + w6' d x ^ 2 * (Cg6' (y / w) * (-(y / w) * w6' d x / w))) +
            ((w6' d x * w6'' d x + w * w6''' d x) * B6 (y / w) +
              w * w6'' d x * (B6' (y / w) * (-(y / w) * w6' d x / w)))))) = _
  have hmid : 3 / 2 * chi6'' d x *
      ((g6' (y / w) * (-(y / w) * w6' d x / w) * w - g6 (y / w) * w6' d x) / w ^ 2) = 0 := by
    rw [show 3 / 2 * chi6'' d x *
        ((g6' (y / w) * (-(y / w) * w6' d x / w) * w - g6 (y / w) * w6' d x) / w ^ 2) =
        (3 / 2 / w ^ 2) * (chi6'' d x *
          (g6' (y / w) * (-(y / w) * w6' d x / w) * w - g6 (y / w) * w6' d x)) by ring,
        hA_zero, mul_zero]
  rw [hmid, add_zero]
  simp only [show w6 d x = w from rfl]
  field_simp [hw_ne]
  ring

private lemma w6_lower_bound {d x : ℝ} (hd : 100 < d) :
    (rx d x) ^ ((2 : ℝ) / 5) / 3 ≤ w6 d x := by
  have hr_pos : 0 < rx d x := rx_pos d x
  have h1 := Real.rpow_le_rpow (div_nonneg hr_pos.le (by norm_num))
    (rx_div_six_le_h6 (x := x) hd) (by norm_num : (0 : ℝ) ≤ 2 / 5)
  have h6p : (6 : ℝ) ^ ((2 : ℝ) / 5) ≤ 3 :=
    le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num)
      (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]; norm_num)
  have hdiv : (rx d x / 6) ^ ((2 : ℝ) / 5) =
      (rx d x) ^ ((2 : ℝ) / 5) / 6 ^ ((2 : ℝ) / 5) :=
    Real.div_rpow hr_pos.le (by norm_num) _
  have hle : (rx d x) ^ ((2 : ℝ) / 5) / 3 ≤
      (rx d x) ^ ((2 : ℝ) / 5) / 6 ^ ((2 : ℝ) / 5) :=
    div_le_div_of_nonneg_left (Real.rpow_nonneg hr_pos.le _)
      (Real.rpow_pos_of_pos (by norm_num) _) h6p
  exact le_trans hle (hdiv ▸ h1)

private lemma w6_inv_le_bound {d x : ℝ} (hd : 100 < d) :
    (w6 d x)⁻¹ ≤ 3 * (rx d x) ^ (-(2 : ℝ) / 5) := by
  have hr_pos : 0 < rx d x := rx_pos d x
  have hpos : 0 < (rx d x) ^ ((2 : ℝ) / 5) / 3 := by positivity
  calc (w6 d x)⁻¹ ≤ ((rx d x) ^ ((2 : ℝ) / 5) / 3)⁻¹ :=
        inv_anti₀ hpos (w6_lower_bound hd)
    _ = 3 * ((rx d x) ^ ((2 : ℝ) / 5))⁻¹ := by rw [inv_div]; ring
    _ = 3 * (rx d x) ^ (-(2 : ℝ) / 5) := by
        rw [← Real.rpow_neg hr_pos.le]; norm_num

private lemma w6_inv4_le_bound {d x : ℝ} (hd : 100 < d) :
    ((w6 d x) ^ 4)⁻¹ ≤ 81 * (rx d x) ^ (-(8 : ℝ) / 5) := by
  have hd_pos : 0 < d := by linarith
  have hr_pos : 0 < rx d x := rx_pos d x
  have hw_pos : 0 < w6 d x := w6_pos hd_pos
  calc ((w6 d x) ^ 4)⁻¹
      = ((w6 d x)⁻¹) ^ (4 : ℕ) := by rw [inv_pow]
    _ ≤ (3 * (rx d x) ^ (-(2 : ℝ) / 5)) ^ (4 : ℕ) :=
        pow_le_pow_left₀ (inv_nonneg.mpr hw_pos.le) (w6_inv_le_bound hd) 4
    _ = 81 * ((rx d x) ^ (-(2 : ℝ) / 5)) ^ (4 : ℕ) := by ring
    _ = 81 * (rx d x) ^ (-(8 : ℝ) / 5) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]; norm_num

/-- Pointwise bound on `|∂_y φ₆(z)|` for `d > 100`:
`|phi6_dy d z| ≤ 110000000 * (rx d (z 0)) ^ (-(8 : ℝ) / 5)`. -/
theorem abs_phi6_dy_le {d : ℝ} (hd : 100 < d) (z : Plane) :
    |phi6_dy d z| ≤ 110000000 * (rx d (z 0)) ^ (-(8 : ℝ) / 5) := by
  have hd_pos : 0 < d := by linarith
  have hr_pos : 0 < rx d (z 0) := rx_pos d (z 0)
  have hw_pos : 0 < w6 d (z 0) := w6_pos hd_pos
  have hrx_ge1 : 1 ≤ rx d (z 0) := one_le_rx d (z 0)
  have hc6_le : c6 ≤ 3 / 2 := by unfold c6; norm_num
  have hinv_s2 : 1 / Real.sqrt 2 ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
    exact Real.one_le_sqrt.mpr (by norm_num)
  have hrx_m85_pos : 0 < (rx d (z 0)) ^ (-(8 : ℝ) / 5) := Real.rpow_pos_of_pos hr_pos _
  -- Term 1: (3/2) * chi6'' * g6' / w^2 (supported where rx = 1)
  have ht1 : |(3 / 2 : ℝ) * chi6'' d (z 0) * (g6' (z 1 / w6 d (z 0)) / (w6 d (z 0)) ^ 2)| ≤
      4600 * (rx d (z 0)) ^ (-(8 : ℝ) / 5) := by
    by_cases hin : -2 ≤ z 0 ∧ z 0 ≤ d + 2
    · rw [chi6''_eq_zero_on_Icc hin.1 hin.2]; simp [hrx_m85_pos.le]
    · by_cases hout : z 0 ≤ -3 ∨ d + 3 ≤ z 0
      · rw [chi6''_eq_zero_outside hd_pos hout]; simp [hrx_m85_pos.le]
      · push Not at hin hout
        have hr_eq : rx d (z 0) = 1 := by
          unfold rx
          by_cases h0 : z 0 < -2
          · rw [max_eq_right (by linarith), min_eq_left (le_max_right _ _)]; ring
          · have hgt : d + 2 < z 0 := hin (by linarith)
            rw [max_eq_right (by linarith : d - z 0 ≤ 0), min_eq_right (le_max_right _ _)]; ring
        rw [hr_eq, Real.one_rpow, mul_one,
            abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
            abs_div, abs_of_pos (pow_pos hw_pos 2)]
        have hw1 : 1 ≤ (w6 d (z 0)) ^ 2 := by nlinarith [one_le_w6 (x := z 0) hd_pos]
        have hg1 : |g6' (z 1 / w6 d (z 0))| / (w6 d (z 0)) ^ 2 ≤ 12 * c6 := by
          calc |g6' (z 1 / w6 d (z 0))| / (w6 d (z 0)) ^ 2
              ≤ (12 * c6) / 1 := div_le_div₀ (by linarith [c6_pos]) (abs_g6'_le _) zero_lt_one hw1
            _ = 12 * c6 := div_one _
        calc (3 / 2 : ℝ) * |chi6'' d (z 0)| * (|g6' (z 1 / w6 d (z 0))| / (w6 d (z 0)) ^ 2)
            ≤ (3 / 2 : ℝ) * (112 * c6) * (12 * c6) :=
              mul_le_mul (by linarith [abs_chi6''_le d (z 0)]) hg1
                (div_nonneg (abs_nonneg _) (sq_nonneg _))
                (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) c6_pos.le))
          _ ≤ 4600 := by nlinarith [c6_pos]
  -- Term 2: (chi6 / (2 w^4)) * (g6''' + w'^2 Cg6' + w w'' B6')
  have ht2 : |(chi6 d (z 0) / (2 * (w6 d (z 0)) ^ 4)) *
      (g6''' (z 1 / w6 d (z 0)) + (w6' d (z 0)) ^ 2 * Cg6' (z 1 / w6 d (z 0)) +
        w6 d (z 0) * w6'' d (z 0) * B6' (z 1 / w6 d (z 0)))| ≤
      102000000 * (rx d (z 0)) ^ (-(8 : ℝ) / 5) := by
    have hpref : |chi6 d (z 0) / (2 * (w6 d (z 0)) ^ 4)| ≤
        (81 / 2 : ℝ) * (rx d (z 0)) ^ (-(8 : ℝ) / 5) := by
      rw [abs_of_nonneg (div_nonneg (chi6_nonneg d (z 0)) (by positivity))]
      have h1 : chi6 d (z 0) / (2 * (w6 d (z 0)) ^ 4) ≤ (1 / 2 : ℝ) * ((w6 d (z 0)) ^ 4)⁻¹ := by
        rw [show (1 / 2 : ℝ) * ((w6 d (z 0)) ^ 4)⁻¹ = 1 / (2 * (w6 d (z 0)) ^ 4) by ring]
        exact div_le_div_of_nonneg_right (chi6_le_one d (z 0)) (by positivity)
      calc chi6 d (z 0) / (2 * (w6 d (z 0)) ^ 4)
          ≤ (1 / 2 : ℝ) * ((w6 d (z 0)) ^ 4)⁻¹ := h1
        _ ≤ (1 / 2 : ℝ) * (81 * (rx d (z 0)) ^ (-(8 : ℝ) / 5)) :=
            mul_le_mul_of_nonneg_left (w6_inv4_le_bound hd) (by norm_num)
        _ = (81 / 2 : ℝ) * (rx d (z 0)) ^ (-(8 : ℝ) / 5) := by ring
    have hw'_bd : (w6' d (z 0)) ^ 2 ≤ 400 := by
      have h1 : (rx d (z 0)) ^ (-(3 : ℝ) / 5) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hrx_ge1 (by norm_num)
      have h2 := abs_w6'_le_decay (x := z 0) hd
      have h3 : |w6' d (z 0)| ≤ 20 := by linarith
      nlinarith [sq_abs (w6' d (z 0)), abs_nonneg (w6' d (z 0))]
    have hww''_bd : |w6 d (z 0) * w6'' d (z 0)| ≤ 4100 := by
      rw [abs_mul, abs_of_pos hw_pos]
      have hw_le : w6 d (z 0) ≤ (rx d (z 0)) ^ ((2 : ℝ) / 5) :=
        Real.rpow_le_rpow (h6_pos hd_pos).le (h6_le_rx hd_pos) (by norm_num)
      have hprod : (rx d (z 0)) ^ ((2 : ℝ) / 5) * (rx d (z 0)) ^ (-(8 : ℝ) / 5) =
          (rx d (z 0)) ^ (-(6 : ℝ) / 5) := by
        rw [← Real.rpow_add hr_pos]; norm_num
      have hle1 : (rx d (z 0)) ^ (-(6 : ℝ) / 5) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hrx_ge1 (by norm_num)
      calc w6 d (z 0) * |w6'' d (z 0)|
          ≤ (rx d (z 0)) ^ ((2 : ℝ) / 5) * (4100 * (rx d (z 0)) ^ (-(8 : ℝ) / 5)) :=
            mul_le_mul hw_le (abs_w6''_le_decay hd) (abs_nonneg _) (Real.rpow_nonneg hr_pos.le _)
        _ = 4100 * (rx d (z 0)) ^ (-(6 : ℝ) / 5) := by rw [← hprod]; ring
        _ ≤ 4100 := by nlinarith
    have hinner : |g6''' (z 1 / w6 d (z 0)) + (w6' d (z 0)) ^ 2 * Cg6' (z 1 / w6 d (z 0)) +
        w6 d (z 0) * w6'' d (z 0) * B6' (z 1 / w6 d (z 0))| ≤ 2500000 := by
      have ha : |g6''' (z 1 / w6 d (z 0))| ≤ 1680 * c6 := abs_g6'''_le _
      have hb : |(w6' d (z 0)) ^ 2 * Cg6' (z 1 / w6 d (z 0))| ≤ 400 * (2544 * c6) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul hw'_bd (abs_Cg6'_le _) (abs_nonneg _) (by norm_num)
      have hc : |w6 d (z 0) * w6'' d (z 0) * B6' (z 1 / w6 d (z 0))| ≤ 4100 * (156 * c6) := by
        rw [abs_mul]
        exact mul_le_mul hww''_bd (abs_B6'_le _) (abs_nonneg _) (by norm_num)
      have hs1 := abs_add_le
        (g6''' (z 1 / w6 d (z 0)) + (w6' d (z 0)) ^ 2 * Cg6' (z 1 / w6 d (z 0)))
        (w6 d (z 0) * w6'' d (z 0) * B6' (z 1 / w6 d (z 0)))
      have hs2 := abs_add_le
        (g6''' (z 1 / w6 d (z 0))) ((w6' d (z 0)) ^ 2 * Cg6' (z 1 / w6 d (z 0)))
      linarith
    rw [abs_mul]
    calc |chi6 d (z 0) / (2 * (w6 d (z 0)) ^ 4)| *
          |g6''' (z 1 / w6 d (z 0)) + (w6' d (z 0)) ^ 2 * Cg6' (z 1 / w6 d (z 0)) +
            w6 d (z 0) * w6'' d (z 0) * B6' (z 1 / w6 d (z 0))|
        ≤ ((81 / 2 : ℝ) * (rx d (z 0)) ^ (-(8 : ℝ) / 5)) * 2500000 :=
          mul_le_mul hpref hinner (abs_nonneg _) (by positivity)
      _ = 101250000 * (rx d (z 0)) ^ (-(8 : ℝ) / 5) := by ring
      _ ≤ 102000000 * (rx d (z 0)) ^ (-(8 : ℝ) / 5) := by linarith
  unfold phi6_dy; dsimp only
  rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.sqrt 2)]
  have hsum := abs_add_le
    ((3 / 2 : ℝ) * chi6'' d (z 0) * (g6' (z 1 / w6 d (z 0)) / (w6 d (z 0)) ^ 2))
    ((chi6 d (z 0) / (2 * (w6 d (z 0)) ^ 4)) *
      (g6''' (z 1 / w6 d (z 0)) + (w6' d (z 0)) ^ 2 * Cg6' (z 1 / w6 d (z 0)) +
        w6 d (z 0) * w6'' d (z 0) * B6' (z 1 / w6 d (z 0))))
  calc (1 / Real.sqrt 2) * |_ + _|
      ≤ 1 * (4600 * (rx d (z 0)) ^ (-(8 : ℝ) / 5) +
          102000000 * (rx d (z 0)) ^ (-(8 : ℝ) / 5)) :=
        mul_le_mul hinv_s2 (by linarith) (abs_nonneg _) (by norm_num)
    _ ≤ 110000000 * (rx d (z 0)) ^ (-(8 : ℝ) / 5) := by linarith

set_option maxHeartbeats 400000 in
/-- Pointwise bound on `|∂_x φ₆(z)|` for `d > 100`:
`|phi6_dx d z| ≤ 5000000000 * (rx d (z 0)) ^ (-(8 : ℝ) / 5)`. -/
theorem abs_phi6_dx_le {d : ℝ} (hd : 100 < d) (z : Plane) :
    |phi6_dx d z| ≤ 5000000000 * (rx d (z 0)) ^ (-(8 : ℝ) / 5) := by
  have hd_pos : 0 < d := by linarith
  have hr_pos : 0 < rx d (z 0) := rx_pos d (z 0)
  have hw_pos : 0 < w6 d (z 0) := w6_pos hd_pos
  have hrx_ge1 : 1 ≤ rx d (z 0) := one_le_rx d (z 0)
  have hc6_le : c6 ≤ 3 / 2 := by unfold c6; norm_num
  have hinv_s2 : 1 / Real.sqrt 2 ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
    exact Real.one_le_sqrt.mpr (by norm_num)
  have hrx_m85_pos : 0 < (rx d (z 0)) ^ (-(8 : ℝ) / 5) := Real.rpow_pos_of_pos hr_pos _
  set x := z 0
  set y := z 1
  set w := w6 d x
  set w' := w6' d x
  set w'' := w6'' d x
  set w''' := w6''' d x
  set ξ := y / w
  set r := rx d x
  have hw_le : w ≤ r ^ ((2 : ℝ) / 5) :=
    Real.rpow_le_rpow (h6_pos hd_pos).le (h6_le_rx hd_pos) (by norm_num)
  have hw'_le : |w'| ≤ 20 * r ^ (-(3 : ℝ) / 5) := abs_w6'_le_decay hd
  have hw''_le : |w''| ≤ 4100 * r ^ (-(8 : ℝ) / 5) := abs_w6''_le_decay hd
  have hw'''_le : |w'''| ≤ 1200000 * r ^ (-(13 : ℝ) / 5) := abs_w6'''_le_decay hd
  have hw_inv_le : w⁻¹ ≤ 3 * r ^ (-(2 : ℝ) / 5) := w6_inv_le_bound hd
  have hw_inv4_le : (w ^ 4)⁻¹ ≤ 81 * r ^ (-(8 : ℝ) / 5) := w6_inv4_le_bound hd
  have hw_inv3_le : (w ^ 3)⁻¹ ≤ 27 * r ^ (-(6 : ℝ) / 5) := by
    calc (w ^ 3)⁻¹ = (w⁻¹) ^ 3 := (inv_pow w 3).symm
      _ ≤ (3 * r ^ (-(2 : ℝ) / 5)) ^ 3 := pow_le_pow_left₀ (inv_nonneg.mpr hw_pos.le) hw_inv_le 3
      _ = 27 * (r ^ (-(2 : ℝ) / 5)) ^ 3 := by ring
      _ = 27 * r ^ (-(6 : ℝ) / 5) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]; norm_num
  have hrm35_le1 : r ^ (-(3 : ℝ) / 5) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hrx_ge1 (by norm_num)
  have hrm65_le1 : r ^ (-(6 : ℝ) / 5) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hrx_ge1 (by norm_num)
  have hw'_bd20 : |w'| ≤ 20 := by linarith
  have hw'_sq : w' ^ 2 ≤ 400 := by nlinarith [sq_abs w', abs_nonneg w']
  have hww''_bd : |w * w''| ≤ 4100 := by
    rw [abs_mul, abs_of_pos hw_pos]
    have hp : r ^ ((2 : ℝ) / 5) * r ^ (-(8 : ℝ) / 5) = r ^ (-(6 : ℝ) / 5) := by
      rw [← Real.rpow_add hr_pos]; norm_num
    calc w * |w''| ≤ r ^ ((2 : ℝ) / 5) * (4100 * r ^ (-(8 : ℝ) / 5)) :=
          mul_le_mul hw_le hw''_le (abs_nonneg _) (Real.rpow_nonneg hr_pos.le _)
      _ = 4100 * r ^ (-(6 : ℝ) / 5) := by rw [← hp]; ring
      _ ≤ 4100 := by nlinarith
  have hw'w''_bd : |w' * w''| ≤ 82000 * r ^ (-(11 : ℝ) / 5) := by
    rw [abs_mul]
    have hp : r ^ (-(3 : ℝ) / 5) * r ^ (-(8 : ℝ) / 5) = r ^ (-(11 : ℝ) / 5) := by
      rw [← Real.rpow_add hr_pos]; norm_num
    calc |w'| * |w''| ≤ (20 * r ^ (-(3 : ℝ) / 5)) * (4100 * r ^ (-(8 : ℝ) / 5)) :=
          mul_le_mul hw'_le hw''_le (abs_nonneg _) (by positivity)
      _ = 82000 * r ^ (-(11 : ℝ) / 5) := by rw [← hp]; ring
  have hww'''_bd : |w * w'''| ≤ 1200000 * r ^ (-(11 : ℝ) / 5) := by
    rw [abs_mul, abs_of_pos hw_pos]
    have hp : r ^ ((2 : ℝ) / 5) * r ^ (-(13 : ℝ) / 5) = r ^ (-(11 : ℝ) / 5) := by
      rw [← Real.rpow_add hr_pos]; norm_num
    calc w * |w'''| ≤ r ^ ((2 : ℝ) / 5) * (1200000 * r ^ (-(13 : ℝ) / 5)) :=
          mul_le_mul hw_le hw'''_le (abs_nonneg _) (Real.rpow_nonneg hr_pos.le _)
      _ = 1200000 * r ^ (-(11 : ℝ) / 5) := by rw [← hp]; ring
  have hrm11_le_m2 : r ^ (-(11 : ℝ) / 5) ≤ r ^ (-(2 : ℝ) / 5) :=
    Real.rpow_le_rpow_of_exponent_le hrx_ge1 (by norm_num)
  have hrm11_le1 : r ^ (-(11 : ℝ) / 5) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hrx_ge1 (by norm_num)
  -- Term 1: (3/2) * chi6''' * (g6 / w) (supported where r = 1)
  have ht1 : |(3 / 2 : ℝ) * chi6''' d x * (g6 ξ / w)| ≤ 12000 * r ^ (-(8 : ℝ) / 5) := by
    by_cases hin : -2 ≤ x ∧ x ≤ d + 2
    · rw [chi6'''_eq_zero_on_Icc hin.1 hin.2]; simp [hrx_m85_pos.le]
    · by_cases hout : x ≤ -3 ∨ d + 3 ≤ x
      · rw [chi6'''_eq_zero_outside hd_pos hout]; simp [hrx_m85_pos.le]
      · push Not at hin hout
        have hr_eq : r = 1 := by
          change rx d x = 1; unfold rx
          by_cases h0 : x < -2
          · rw [max_eq_right (by linarith), min_eq_left (le_max_right _ _)]; ring
          · have hgt : d + 2 < x := hin (by linarith)
            rw [max_eq_right (by linarith : d - x ≤ 0), min_eq_right (le_max_right _ _)]; ring
        rw [hr_eq, Real.one_rpow, mul_one,
            abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
            abs_of_nonneg (div_nonneg (g6_nonneg _) hw_pos.le)]
        have hrho : g6 ξ / w ≤ c6 := by
          calc g6 ξ / w ≤ c6 / 1 := div_le_div₀ c6_pos.le (abs_g6_le _) zero_lt_one (one_le_w6 hd_pos)
            _ = c6 := div_one _
        calc (3 / 2 : ℝ) * |chi6''' d x| * (g6 ξ / w)
            ≤ (3 / 2 : ℝ) * (3264 * c6) * c6 :=
              mul_le_mul (by linarith [abs_chi6'''_le d x]) hrho
                (div_nonneg (g6_nonneg _) hw_pos.le)
                (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) c6_pos.le))
          _ ≤ 12000 := by nlinarith [c6_pos]
  -- Bound on S = g6'' + w'^2 Cg6 + w w'' B6
  set S := g6'' ξ + w' ^ 2 * Cg6 ξ + w * w'' * B6 ξ
  have hS_le : |S| ≤ 200000 := by
    have ha : |g6'' ξ| ≤ 132 * c6 := abs_g6''_le _
    have hb : |w' ^ 2 * Cg6 ξ| ≤ 400 * (182 * c6) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul hw'_sq (abs_Cg6_le _) (abs_nonneg _) (by norm_num)
    have hc : |w * w'' * B6 ξ| ≤ 4100 * (13 * c6) := by
      rw [abs_mul]
      exact mul_le_mul hww''_bd (abs_B6_le _) (abs_nonneg _) (by norm_num)
    have hs1 := abs_add_le (g6'' ξ + w' ^ 2 * Cg6 ξ) (w * w'' * B6 ξ)
    have hs2 := abs_add_le (g6'' ξ) (w' ^ 2 * Cg6 ξ)
    nlinarith [c6_pos]
  -- Term 2: (chi6'/(2 w^3) - 3 chi6 w'/(2 w^4)) * S
  have ht2 : |(chi6' d x / (2 * w ^ 3) - 3 * chi6 d x * w' / (2 * w ^ 4)) * S| ≤
      490000000 * r ^ (-(8 : ℝ) / 5) := by
    have h2a : |(chi6' d x / (2 * w ^ 3)) * S| ≤ 2000000 * r ^ (-(8 : ℝ) / 5) := by
      by_cases hin : -2 ≤ x ∧ x ≤ d + 2
      · rw [chi6'_eq_zero_on_Icc hin.1 hin.2]; simp [hrx_m85_pos.le]
      · by_cases hout : x ≤ -3 ∨ d + 3 ≤ x
        · rw [chi6'_eq_zero_outside hd_pos hout]; simp [hrx_m85_pos.le]
        · push Not at hin hout
          have hr_eq : r = 1 := by
            change rx d x = 1; unfold rx
            by_cases h0 : x < -2
            · rw [max_eq_right (by linarith), min_eq_left (le_max_right _ _)]; ring
            · have hgt : d + 2 < x := hin (by linarith)
              rw [max_eq_right (by linarith : d - x ≤ 0), min_eq_right (le_max_right _ _)]; ring
          rw [hr_eq, Real.one_rpow, mul_one, abs_mul, abs_div,
              abs_of_pos (by positivity : 0 < 2 * w ^ 3)]
          have hw3 : 1 ≤ 2 * w ^ 3 := by
            have : 1 ≤ w ^ 3 := by
              simpa using pow_le_pow_left₀ zero_le_one (one_le_w6 (x := x) hd_pos) 3
            linarith
          have hc1 : |chi6' d x| / (2 * w ^ 3) ≤ 4 * c6 := by
            calc |chi6' d x| / (2 * w ^ 3)
                ≤ (4 * c6) / 1 := div_le_div₀ (by linarith [c6_pos]) (abs_chi6'_le d x) zero_lt_one hw3
              _ = 4 * c6 := div_one _
          calc (|chi6' d x| / (2 * w ^ 3)) * |S|
              ≤ (4 * c6) * 200000 :=
                mul_le_mul hc1 hS_le (abs_nonneg _) (mul_nonneg (by norm_num) c6_pos.le)
            _ ≤ 2000000 := by nlinarith [c6_pos]
    have h2b : |(3 * chi6 d x * w' / (2 * w ^ 4)) * S| ≤ 486000000 * r ^ (-(8 : ℝ) / 5) := by
      rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * w ^ 4),
          abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
          abs_of_nonneg (chi6_nonneg d x)]
      have hnum : 3 * chi6 d x * |w'| ≤ 60 := by
        have h1 : 3 * chi6 d x ≤ 3 := by linarith [chi6_le_one d x]
        calc 3 * chi6 d x * |w'| ≤ 3 * 20 := mul_le_mul h1 hw'_bd20 (abs_nonneg _) (by norm_num)
          _ = 60 := by norm_num
      have hfac : 3 * chi6 d x * |w'| / (2 * w ^ 4) ≤ 2430 * r ^ (-(8 : ℝ) / 5) := by
        calc 3 * chi6 d x * |w'| / (2 * w ^ 4)
            = (3 * chi6 d x * |w'| / 2) * (w ^ 4)⁻¹ := by ring
          _ ≤ 30 * (81 * r ^ (-(8 : ℝ) / 5)) :=
              mul_le_mul (by linarith) hw_inv4_le (inv_nonneg.mpr (by positivity)) (by norm_num)
          _ = 2430 * r ^ (-(8 : ℝ) / 5) := by ring
      calc (3 * chi6 d x * |w'| / (2 * w ^ 4)) * |S|
          ≤ (2430 * r ^ (-(8 : ℝ) / 5)) * 200000 :=
            mul_le_mul hfac hS_le (abs_nonneg _) (by positivity)
        _ = 486000000 * r ^ (-(8 : ℝ) / 5) := by ring
    have heq : (chi6' d x / (2 * w ^ 3) - 3 * chi6 d x * w' / (2 * w ^ 4)) * S =
        (chi6' d x / (2 * w ^ 3)) * S - (3 * chi6 d x * w' / (2 * w ^ 4)) * S := by ring
    rw [heq]
    linarith [abs_sub ((chi6' d x / (2 * w ^ 3)) * S) ((3 * chi6 d x * w' / (2 * w ^ 4)) * S)]
  -- Term 3: (chi6 / (2 w^3)) * S_x
  set S_x := -(ξ * w' / w) * (g6''' ξ + w' ^ 2 * Cg6' ξ + w * w'' * B6' ξ) +
    2 * w' * w'' * Cg6 ξ + (w' * w'' + w * w''') * B6 ξ
  have ht3 : |(chi6 d x / (2 * w ^ 3)) * S_x| ≤ 4000000000 * r ^ (-(8 : ℝ) / 5) := by
    have hpref : |chi6 d x / (2 * w ^ 3)| ≤ (27 / 2 : ℝ) * r ^ (-(6 : ℝ) / 5) := by
      rw [abs_of_nonneg (div_nonneg (chi6_nonneg d x) (by positivity))]
      calc chi6 d x / (2 * w ^ 3)
          = (chi6 d x / 2) * (w ^ 3)⁻¹ := by ring
        _ ≤ (1 / 2 : ℝ) * (27 * r ^ (-(6 : ℝ) / 5)) :=
            mul_le_mul (by linarith [chi6_le_one d x]) hw_inv3_le
              (inv_nonneg.mpr (by positivity)) (by norm_num)
        _ = (27 / 2 : ℝ) * r ^ (-(6 : ℝ) / 5) := by ring
    have hS_x_le : |S_x| ≤ 250000000 * r ^ (-(2 : ℝ) / 5) := by
      have hp1 : |-(ξ * w' / w) * (g6''' ξ + w' ^ 2 * Cg6' ξ + w * w'' * B6' ξ)| ≤
          150000000 * r ^ (-(2 : ℝ) / 5) := by
        by_cases hξ1 : 1 ≤ |ξ|
        · rw [g6'''_eq_zero_of_one_le hξ1, Cg6'_eq_zero_of_one_le hξ1, B6'_eq_zero_of_one_le hξ1]
          simp [Real.rpow_nonneg hr_pos.le]
        · push Not at hξ1
          have hfac : |-(ξ * w' / w)| ≤ 60 * r ^ (-(2 : ℝ) / 5) := by
            rw [abs_neg, abs_div, abs_mul, abs_of_pos hw_pos]
            calc |ξ| * |w'| / w = (|ξ| * |w'|) * w⁻¹ := by ring
              _ ≤ (1 * 20) * (3 * r ^ (-(2 : ℝ) / 5)) :=
                  mul_le_mul
                    (mul_le_mul hξ1.le hw'_bd20 (abs_nonneg _) (by norm_num))
                    hw_inv_le (inv_nonneg.mpr hw_pos.le) (by norm_num)
              _ = 60 * r ^ (-(2 : ℝ) / 5) := by ring
          have hG : |g6''' ξ + w' ^ 2 * Cg6' ξ + w * w'' * B6' ξ| ≤ 2500000 := by
            have ha : |g6''' ξ| ≤ 1680 * c6 := abs_g6'''_le _
            have hb : |w' ^ 2 * Cg6' ξ| ≤ 400 * (2544 * c6) := by
              rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
              exact mul_le_mul hw'_sq (abs_Cg6'_le _) (abs_nonneg _) (by norm_num)
            have hc : |w * w'' * B6' ξ| ≤ 4100 * (156 * c6) := by
              rw [abs_mul]
              exact mul_le_mul hww''_bd (abs_B6'_le _) (abs_nonneg _) (by norm_num)
            have hs1 := abs_add_le (g6''' ξ + w' ^ 2 * Cg6' ξ) (w * w'' * B6' ξ)
            have hs2 := abs_add_le (g6''' ξ) (w' ^ 2 * Cg6' ξ)
            linarith
          rw [abs_mul]
          calc |-(ξ * w' / w)| * |g6''' ξ + w' ^ 2 * Cg6' ξ + w * w'' * B6' ξ|
              ≤ (60 * r ^ (-(2 : ℝ) / 5)) * 2500000 :=
                mul_le_mul hfac hG (abs_nonneg _) (by positivity)
            _ = 150000000 * r ^ (-(2 : ℝ) / 5) := by ring
      have hp2 : |2 * w' * w'' * Cg6 ξ| ≤ 50000000 * r ^ (-(2 : ℝ) / 5) := by
        rw [show 2 * w' * w'' * Cg6 ξ = 2 * (w' * w'') * Cg6 ξ by ring,
            abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hrm25_nn : 0 ≤ r ^ (-(2 : ℝ) / 5) := Real.rpow_nonneg hr_pos.le _
        calc 2 * |w' * w''| * |Cg6 ξ|
            ≤ 2 * (82000 * r ^ (-(11 : ℝ) / 5)) * (182 * c6) :=
              mul_le_mul (by linarith only [hw'w''_bd]) (abs_Cg6_le ξ) (abs_nonneg _)
                (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (Real.rpow_nonneg hr_pos.le _)))
          _ ≤ 2 * (82000 * r ^ (-(2 : ℝ) / 5)) * (182 * (3 / 2)) := by
              apply mul_le_mul
              · linarith only [hrm11_le_m2]
              · linarith only [hc6_le]
              · exact mul_nonneg (by norm_num) c6_pos.le
              · exact mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hrm25_nn)
          _ = 44772000 * r ^ (-(2 : ℝ) / 5) := by ring
          _ ≤ 50000000 * r ^ (-(2 : ℝ) / 5) := by linarith only [hrm25_nn]
      have hp3 : |(w' * w'' + w * w''') * B6 ξ| ≤ 50000000 * r ^ (-(2 : ℝ) / 5) := by
        rw [abs_mul]
        have hrm25_nn : 0 ≤ r ^ (-(2 : ℝ) / 5) := Real.rpow_nonneg hr_pos.le _
        have hsum_w : |w' * w'' + w * w'''| ≤ 1282000 * r ^ (-(2 : ℝ) / 5) := by
          have ht := abs_add_le (w' * w'') (w * w''')
          linarith only [ht, hw'w''_bd, hww'''_bd, hrm11_le_m2]
        calc |w' * w'' + w * w'''| * |B6 ξ|
            ≤ (1282000 * r ^ (-(2 : ℝ) / 5)) * (13 * c6) :=
              mul_le_mul hsum_w (abs_B6_le ξ) (abs_nonneg _)
                (mul_nonneg (by norm_num) hrm25_nn)
          _ ≤ (1282000 * r ^ (-(2 : ℝ) / 5)) * (13 * (3 / 2)) :=
              mul_le_mul_of_nonneg_left (by linarith only [hc6_le])
                (mul_nonneg (by norm_num) hrm25_nn)
          _ = 24999000 * r ^ (-(2 : ℝ) / 5) := by ring
          _ ≤ 50000000 * r ^ (-(2 : ℝ) / 5) := by linarith only [hrm25_nn]
      have hs1 := abs_add_le (-(ξ * w' / w) * (g6''' ξ + w' ^ 2 * Cg6' ξ + w * w'' * B6' ξ) +
        2 * w' * w'' * Cg6 ξ) ((w' * w'' + w * w''') * B6 ξ)
      have hs2 := abs_add_le (-(ξ * w' / w) * (g6''' ξ + w' ^ 2 * Cg6' ξ + w * w'' * B6' ξ))
        (2 * w' * w'' * Cg6 ξ)
      linarith only [hs1, hs2, hp1, hp2, hp3]
    have hp : r ^ (-(6 : ℝ) / 5) * r ^ (-(2 : ℝ) / 5) = r ^ (-(8 : ℝ) / 5) := by
      rw [← Real.rpow_add hr_pos]; norm_num
    rw [abs_mul]
    calc |chi6 d x / (2 * w ^ 3)| * |S_x|
        ≤ ((27 / 2 : ℝ) * r ^ (-(6 : ℝ) / 5)) * (250000000 * r ^ (-(2 : ℝ) / 5)) :=
          mul_le_mul hpref hS_x_le (abs_nonneg _)
            (mul_nonneg (by norm_num) (Real.rpow_nonneg hr_pos.le _))
      _ = 3375000000 * (r ^ (-(6 : ℝ) / 5) * r ^ (-(2 : ℝ) / 5)) := by ring
      _ = 3375000000 * r ^ (-(8 : ℝ) / 5) := by rw [hp]
      _ ≤ 4000000000 * r ^ (-(8 : ℝ) / 5) := by linarith only [hrx_m85_pos]
  unfold phi6_dx; dsimp only
  rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.sqrt 2)]
  have hs1 := abs_add_le
    ((3 / 2 : ℝ) * chi6''' d x * (g6 ξ / w) +
      (chi6' d x / (2 * w ^ 3) - 3 * chi6 d x * w' / (2 * w ^ 4)) * S)
    ((chi6 d x / (2 * w ^ 3)) * S_x)
  have hs2 := abs_add_le
    ((3 / 2 : ℝ) * chi6''' d x * (g6 ξ / w))
    ((chi6' d x / (2 * w ^ 3) - 3 * chi6 d x * w' / (2 * w ^ 4)) * S)
  calc (1 / Real.sqrt 2) * |_ + _ + _|
      ≤ 1 * (12000 * r ^ (-(8 : ℝ) / 5) + 490000000 * r ^ (-(8 : ℝ) / 5) +
          4000000000 * r ^ (-(8 : ℝ) / 5)) :=
        mul_le_mul hinv_s2 (by linarith only [hs1, hs2, ht1, ht2, ht3]) (abs_nonneg _) (by norm_num)
    _ ≤ 5000000000 * r ^ (-(8 : ℝ) / 5) := by linarith only [hrx_m85_pos]

/-- Pointwise gradient norm bound `‖∇φ₆(z)‖ ≤ 5110000000 * (rx d (z 0)) ^ (-8/5)` for `d > 100`. -/
theorem norm_grad_phi6_le {d : ℝ} (hd : 100 < d) (z : Plane) :
    Real.sqrt ((phi6_dx d z) ^ 2 + (phi6_dy d z) ^ 2) ≤
      5110000000 * (rx d (z 0)) ^ (-(8 : ℝ) / 5) := by
  have hx := abs_phi6_dx_le hd z
  have hy := abs_phi6_dy_le hd z
  have hsq : (phi6_dx d z) ^ 2 + (phi6_dy d z) ^ 2 ≤
      (|phi6_dx d z| + |phi6_dy d z|) ^ 2 := by
    nlinarith [sq_abs (phi6_dx d z), sq_abs (phi6_dy d z),
               abs_nonneg (phi6_dx d z), abs_nonneg (phi6_dy d z)]
  have hroot : Real.sqrt ((phi6_dx d z) ^ 2 + (phi6_dy d z) ^ 2) ≤
      |phi6_dx d z| + |phi6_dy d z| := by
    calc Real.sqrt ((phi6_dx d z) ^ 2 + (phi6_dy d z) ^ 2)
        ≤ Real.sqrt ((|phi6_dx d z| + |phi6_dy d z|) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = |phi6_dx d z| + |phi6_dy d z| := Real.sqrt_sq (by positivity)
  linarith

end FejesToth.SmoothProfileC6
