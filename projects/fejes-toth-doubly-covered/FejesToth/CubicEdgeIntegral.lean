module

public import FejesToth.AlgebraicCore
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-!
# Fejes-Toth Doubly Covered Plane: Cubic Vector Field & Edge Jump Integrals

This module lifts the algebraic identities in `FejesToth.AlgebraicCore` to calculus
statements using `HasDerivAt` and `intervalIntegral`:
1. Partial derivatives and divergence of the piecewise cubic
   vector field `H = (H1, H2) = E ∇E - (α β², β α²)`:
   `∂_s H1 + ∂_t H2 = -6 (E - Rc² / 3)`.
2. Normal trace `traceNormal` and edge jump `J_e` on `[-a/2, a/2]`,
   explicit zero-mean integral of `a²/8 - 3l²/2`, exact `intervalIntegral` formula
   for `∫ l in (-a/2)..(a/2), J_e u1 u2 a hp hm l`, axis-aligned vanishing, and
   explicit error bounds (including the `θ_e` form).
-/

namespace FejesToth.CubicEdgeIntegral

open FejesToth.AlgebraicCore

/-! ### 1. Cubic vector field, partial derivatives, and divergence -/

/-- The energy function `E(s, t) = (Rc² - (s - cs)² - (t - ct)²) / 2` on a Voronoi cell. -/
noncomputable def energy (cs ct Rc s t : ℝ) : ℝ :=
  (Rc ^ 2 - (s - cs) ^ 2 - (t - ct) ^ 2) / 2

/-- First component `H₁ = α (E - β²)` of the cubic vector field `H = E ∇E - (α β², β α²)`. -/
noncomputable def H1 (cs ct Rc s t : ℝ) : ℝ :=
  (cs - s) * (energy cs ct Rc s t - (ct - t) ^ 2)

/-- Second component `H₂ = β (E - α²)` of the cubic vector field `H = E ∇E - (α β², β α²)`. -/
noncomputable def H2 (cs ct Rc s t : ℝ) : ℝ :=
  (ct - t) * (energy cs ct Rc s t - (cs - s) ^ 2)

/-- Exact partial derivative `∂_s H₁ = (cs - s)² + (ct - t)² - E`. -/
theorem hasDerivAt_H1_s (cs ct Rc s t : ℝ) :
    HasDerivAt (fun s => H1 cs ct Rc s t)
      (((cs - s) ^ 2 - energy cs ct Rc s t) + (ct - t) ^ 2) s := by
  have hα : HasDerivAt (fun s => cs - s) (-1 : ℝ) s := by
    have := (hasDerivAt_const s cs).sub (hasDerivAt_id s)
    exact (by simpa [Pi.sub_def] using this)
  have hE : HasDerivAt (fun s => energy cs ct Rc s t) (cs - s) s := by
    unfold energy
    have hsub : HasDerivAt (fun s => s - cs) (1 : ℝ) s := by
      have := (hasDerivAt_id s).sub (hasDerivAt_const s cs)
      exact (by simpa [Pi.sub_def] using this)
    have hsq : HasDerivAt (fun s => (s - cs) ^ 2) (2 * (s - cs)) s := by
      convert hsub.pow 2 using 1
      ring
    have hnum : HasDerivAt (fun s => Rc ^ 2 - (s - cs) ^ 2 - (t - ct) ^ 2)
        (-(2 * (s - cs))) s := by
      convert ((hasDerivAt_const s (Rc ^ 2)).sub hsq).sub (hasDerivAt_const s ((t - ct) ^ 2))
        using 1
      ring
    convert hnum.div_const 2 using 1
    ring
  have hfac : HasDerivAt (fun s => energy cs ct Rc s t - (ct - t) ^ 2) (cs - s) s := by
    convert hE.sub (hasDerivAt_const s ((ct - t) ^ 2)) using 1
    ring
  unfold H1
  convert hα.mul hfac using 1
  ring

/-- Exact partial derivative `∂_t H₂ = (ct - t)² + (cs - s)² - E`. -/
theorem hasDerivAt_H2_t (cs ct Rc s t : ℝ) :
    HasDerivAt (fun t => H2 cs ct Rc s t)
      (((ct - t) ^ 2 - energy cs ct Rc s t) + (cs - s) ^ 2) t := by
  have hβ : HasDerivAt (fun t => ct - t) (-1 : ℝ) t := by
    have := (hasDerivAt_const t ct).sub (hasDerivAt_id t)
    exact (by simpa [Pi.sub_def] using this)
  have hE : HasDerivAt (fun t => energy cs ct Rc s t) (ct - t) t := by
    unfold energy
    have hsub : HasDerivAt (fun t => t - ct) (1 : ℝ) t := by
      have := (hasDerivAt_id t).sub (hasDerivAt_const t ct)
      exact (by simpa [Pi.sub_def] using this)
    have hsq : HasDerivAt (fun t => (t - ct) ^ 2) (2 * (t - ct)) t := by
      convert hsub.pow 2 using 1
      ring
    have hnum : HasDerivAt (fun t => Rc ^ 2 - (s - cs) ^ 2 - (t - ct) ^ 2)
        (-(2 * (t - ct))) t := by
      convert (hasDerivAt_const t (Rc ^ 2 - (s - cs) ^ 2)).sub hsq using 1
      ring
    convert hnum.div_const 2 using 1
    ring
  have hfac : HasDerivAt (fun t => energy cs ct Rc s t - (cs - s) ^ 2) (ct - t) t := by
    convert hE.sub (hasDerivAt_const t ((cs - s) ^ 2)) using 1
    ring
  unfold H2
  convert hβ.mul hfac using 1
  ring

/-- The divergence of `H = (H₁, H₂)` equals
`-6 * (E - Rc² / 3)` everywhere on a cell. -/
theorem eq12_divergence (cs ct Rc s t : ℝ) :
    ∃ d1 d2 : ℝ,
      HasDerivAt (fun s' => H1 cs ct Rc s' t) d1 s ∧
      HasDerivAt (fun t' => H2 cs ct Rc s t') d2 t ∧
      d1 + d2 = -6 * (energy cs ct Rc s t - Rc ^ 2 / 3) := by
  refine ⟨((cs - s) ^ 2 - energy cs ct Rc s t) + (ct - t) ^ 2,
          ((ct - t) ^ 2 - energy cs ct Rc s t) + (cs - s) ^ 2,
          hasDerivAt_H1_s cs ct Rc s t,
          hasDerivAt_H2_t cs ct Rc s t, ?_⟩
  have h := eq12_div_identity s t cs ct Rc
  dsimp only at h
  unfold energy
  linarith

/-! ### 2. Edge normal trace, jump `J_e`, and exact `intervalIntegral` -/

/-- The cubic term `(α β², β α²) · m` along an edge with normal `m = (u₁, u₂)` and
tangent `n = (u₂, -u₁)`, evaluated at `(α, β) = h m - l n`. -/
def cubicDot (u1 u2 h l : ℝ) : ℝ :=
  ((h * u1 - l * u2) * (h * u2 + l * u1) ^ 2) * u1 +
  ((h * u2 + l * u1) * (h * u1 - l * u2) ^ 2) * u2

/-- Normal trace `H · m` on one side of an edge of length `a` at signed distance `l`. -/
noncomputable def traceNormal (u1 u2 a h l : ℝ) : ℝ :=
  (a ^ 2 / 8 - l ^ 2 / 2) * h - cubicDot u1 u2 h l

/-- Jump `J_e(l) = (H_+ - H_-) · m` across an edge of length `a` with normal slopes `hp, hm`. -/
noncomputable def J_e (u1 u2 a hp hm l : ℝ) : ℝ :=
  traceNormal u1 u2 a hp l - traceNormal u1 u2 a hm l

/-- Pointwise even part of `J_e`: decomposes into a zero-mean quadratic term plus the `b₀²` term. -/
theorem J_e_even_part {u1 u2 : ℝ} (hunit : u1 ^ 2 + u2 ^ 2 = 1) (a hp hm l : ℝ) :
    (J_e u1 u2 a hp hm l + J_e u1 u2 a hp hm (-l)) / 2 =
      (hp - hm) * (a ^ 2 / 8 - 3 * l ^ 2 / 2) +
      2 * (u1 * u2) ^ 2 * (hp - hm) * (3 * l ^ 2 - (hp ^ 2 + hp * hm + hm ^ 2)) := by
  have hp_even := eq13_cubic_even_part (u1 := u1) (u2 := u2) (h := hp) (l := l) hunit
  have hm_even := eq13_cubic_even_part (u1 := u1) (u2 := u2) (h := hm) (l := l) hunit
  dsimp only at hp_even hm_even
  unfold J_e traceNormal cubicDot
  linarith

/-- Explicit zero-mean integral: `∫ l in (-a/2)..(a/2), (a² / 8 - 3 * l² / 2) = 0`. -/
theorem integral_zero_mean_term (a : ℝ) :
    ∫ l in (-a / 2)..(a / 2), (a ^ 2 / 8 - 3 * l ^ 2 / 2) = 0 := by
  let G : ℝ → ℝ := fun l => a ^ 2 / 8 * l - l ^ 3 / 2
  have hderiv : ∀ l ∈ Set.uIcc (-a / 2) (a / 2),
      HasDerivAt G (a ^ 2 / 8 - 3 * l ^ 2 / 2) l := by
    intro l _
    have h1 : HasDerivAt (fun x => a ^ 2 / 8 * x) (a ^ 2 / 8) l := by
      simpa [id_eq, mul_one] using (hasDerivAt_id l).const_mul (a ^ 2 / 8)
    have h2 : HasDerivAt (fun x => x ^ 3 / 2) (3 * l ^ 2 / 2) l := by
      have hp : HasDerivAt (fun x => x ^ 3) (3 * l ^ 2) l := by
        simpa using (hasDerivAt_pow 3 l)
      exact hp.div_const 2
    exact h1.sub h2
  have hint : IntervalIntegrable (fun l => a ^ 2 / 8 - 3 * l ^ 2 / 2)
      MeasureTheory.volume (-a / 2) (a / 2) :=
    (by continuity : Continuous (fun l => a ^ 2 / 8 - 3 * l ^ 2 / 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [G]
  ring

/-- The `b₀²` part of `evenPart(J_e)` integrates explicitly to
`2 * a * (hp - hm) * (u1 * u2)² * (a² / 4 - hp² - hp * hm - hm²)`. -/
theorem integral_b0_term (a hp hm b0 : ℝ) :
    ∫ l in (-a / 2)..(a / 2),
        2 * b0 ^ 2 * (hp - hm) * (3 * l ^ 2 - (hp ^ 2 + hp * hm + hm ^ 2)) =
      2 * a * (hp - hm) * b0 ^ 2 * (a ^ 2 / 4 - hp ^ 2 - hp * hm - hm ^ 2) := by
  let F : ℝ → ℝ := fun l =>
    2 * b0 ^ 2 * (hp - hm) * (l ^ 3 - (hp ^ 2 + hp * hm + hm ^ 2) * l)
  have hderiv : ∀ l ∈ Set.uIcc (-a / 2) (a / 2),
      HasDerivAt F (2 * b0 ^ 2 * (hp - hm) * (3 * l ^ 2 - (hp ^ 2 + hp * hm + hm ^ 2))) l := by
    intro l _
    have h1 : HasDerivAt (fun x => x ^ 3) (3 * l ^ 2) l := by
      simpa using (hasDerivAt_pow 3 l)
    have h2 : HasDerivAt (fun x => (hp ^ 2 + hp * hm + hm ^ 2) * x)
        (hp ^ 2 + hp * hm + hm ^ 2) l := by
      simpa [id_eq, mul_one] using (hasDerivAt_id l).const_mul (hp ^ 2 + hp * hm + hm ^ 2)
    exact (h1.sub h2).const_mul (2 * b0 ^ 2 * (hp - hm))
  have hint : IntervalIntegrable
      (fun l => 2 * b0 ^ 2 * (hp - hm) * (3 * l ^ 2 - (hp ^ 2 + hp * hm + hm ^ 2)))
      MeasureTheory.volume (-a / 2) (a / 2) :=
    (by continuity : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  exact eq13_edge_integral_algebra a hp hm b0

/-- Exact `intervalIntegral` identity for the edge jump `J_e`:
for any unit edge normal `(u₁, u₂)`,
`∫ l in (-a/2)..(a/2), J_e u1 u2 a hp hm l = 2 * a * (hp - hm) * (u1 * u2)² * (a²/4 - hp² - hp*hm - hm²)`. -/
theorem eq13_integral_J_e {u1 u2 : ℝ} (hunit : u1 ^ 2 + u2 ^ 2 = 1) (a hp hm : ℝ) :
    ∫ l in (-a / 2)..(a / 2), J_e u1 u2 a hp hm l =
      2 * a * (hp - hm) * (u1 * u2) ^ 2 * (a ^ 2 / 4 - hp ^ 2 - hp * hm - hm ^ 2) := by
  have hcont : Continuous (J_e u1 u2 a hp hm) := by
    unfold J_e traceNormal cubicDot
    continuity
  have hcont_neg : Continuous (fun l => J_e u1 u2 a hp hm (-l)) :=
    hcont.comp continuous_neg
  have hint : IntervalIntegrable (J_e u1 u2 a hp hm) MeasureTheory.volume (-a / 2) (a / 2) :=
    hcont.intervalIntegrable _ _
  have hint_neg : IntervalIntegrable (fun l => J_e u1 u2 a hp hm (-l))
      MeasureTheory.volume (-a / 2) (a / 2) :=
    hcont_neg.intervalIntegrable _ _
  have hsym : ∫ l in (-a / 2)..(a / 2), J_e u1 u2 a hp hm (-l) =
      ∫ l in (-a / 2)..(a / 2), J_e u1 u2 a hp hm l := by
    have h := intervalIntegral.integral_comp_neg (J_e u1 u2 a hp hm)
      (a := -a / 2) (b := a / 2)
    have h1 : -(a / 2) = -a / 2 := by ring
    have h2 : -(-a / 2) = a / 2 := by ring
    simpa only [h1, h2] using h
  have havg : ∫ l in (-a / 2)..(a / 2), J_e u1 u2 a hp hm l =
      ∫ l in (-a / 2)..(a / 2), (J_e u1 u2 a hp hm l + J_e u1 u2 a hp hm (-l)) / 2 := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add hint hint_neg, hsym]
    ring
  rw [havg]
  have heq : (fun l => (J_e u1 u2 a hp hm l + J_e u1 u2 a hp hm (-l)) / 2) =
      (fun l => (hp - hm) * (a ^ 2 / 8 - 3 * l ^ 2 / 2) +
        2 * (u1 * u2) ^ 2 * (hp - hm) * (3 * l ^ 2 - (hp ^ 2 + hp * hm + hm ^ 2))) := by
    funext l
    exact J_e_even_part hunit a hp hm l
  rw [heq]
  have hi1 : IntervalIntegrable (fun l => (hp - hm) * (a ^ 2 / 8 - 3 * l ^ 2 / 2))
      MeasureTheory.volume (-a / 2) (a / 2) :=
    (by continuity : Continuous _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun l => 2 * (u1 * u2) ^ 2 * (hp - hm) * (3 * l ^ 2 - (hp ^ 2 + hp * hm + hm ^ 2)))
      MeasureTheory.volume (-a / 2) (a / 2) :=
    (by continuity : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      integral_zero_mean_term a, mul_zero, zero_add,
      integral_b0_term a hp hm (u1 * u2)]

/-- **Axis-aligned vanishing:** when `u₁ * u₂ = 0`, the true `intervalIntegral` of `J_e` is `0`. -/
theorem eq13_integral_J_e_axis {u1 u2 : ℝ} (hunit : u1 ^ 2 + u2 ^ 2 = 1)
    (haxis : u1 * u2 = 0) (a hp hm : ℝ) :
    ∫ l in (-a / 2)..(a / 2), J_e u1 u2 a hp hm l = 0 := by
  rw [eq13_integral_J_e hunit a hp hm, haxis]
  ring

/-- **Sharp `b₀²` error bound** on `|∫_e J_e|` when `0 ≤ a ≤ 2` and `|hp|, |hm| ≤ 1`. -/
theorem eq13_integral_J_e_abs_bound {u1 u2 a hp hm : ℝ}
    (hunit : u1 ^ 2 + u2 ^ 2 = 1)
    (ha_lo : 0 ≤ a) (ha_hi : a ≤ 2)
    (hhp : |hp| ≤ 1) (hhm : |hm| ≤ 1) :
    |∫ l in (-a / 2)..(a / 2), J_e u1 u2 a hp hm l| ≤
      6 * a * |hp - hm| * (u1 * u2) ^ 2 := by
  rw [eq13_integral_J_e hunit a hp hm]
  have hp_le := abs_le.mp hhp
  have hm_le := abs_le.mp hhm
  have hquad_nn : 0 ≤ hp ^ 2 + hp * hm + hm ^ 2 := by nlinarith
  have hquad_le : hp ^ 2 + hp * hm + hm ^ 2 ≤ 3 := by nlinarith
  have ha_sq_nn : 0 ≤ a ^ 2 / 4 := by positivity
  have ha_sq_le : a ^ 2 / 4 ≤ 1 := by nlinarith
  have hfactor : |a ^ 2 / 4 - hp ^ 2 - hp * hm - hm ^ 2| ≤ 3 := by
    rw [abs_le]
    constructor <;> linarith
  rw [show 2 * a * (hp - hm) * (u1 * u2) ^ 2 * (a ^ 2 / 4 - hp ^ 2 - hp * hm - hm ^ 2) =
      (2 * a) * (hp - hm) * (u1 * u2) ^ 2 * (a ^ 2 / 4 - hp ^ 2 - hp * hm - hm ^ 2) by ring,
    abs_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * a),
    abs_of_nonneg (sq_nonneg (u1 * u2))]
  have hcoef_nn : 0 ≤ 2 * a * |hp - hm| * (u1 * u2) ^ 2 := by positivity
  nlinarith

/-- Angular (`θ_e`) error bound on `|∫_e J_e|` using `eq5_cross_term`:
`|∫_e J_e| ≤ 6 * a * |hp - hm| * θ_e` for `0 ≤ a ≤ 2`, `|hp|, |hm| ≤ 1`, and `0 ≤ tx`. -/
theorem eq13_integral_J_e_theta_bound {tx ty a hp hm : ℝ}
    (hunit : tx ^ 2 + ty ^ 2 = 1) (htx : 0 ≤ tx)
    (ha_lo : 0 ≤ a) (ha_hi : a ≤ 2)
    (hhp : |hp| ≤ 1) (hhm : |hm| ≤ 1) :
    let u1 := (tx + ty) / Real.sqrt 2
    let u2 := (tx - ty) / Real.sqrt 2
    let θ := |tx - 1 / Real.sqrt 2|
    |∫ l in (-a / 2)..(a / 2), J_e u1 u2 a hp hm l| ≤
      6 * a * |hp - hm| * θ := by
  intro u1 u2 θ
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hu_unit : u1 ^ 2 + u2 ^ 2 = 1 := by
    simp only [u1, u2]
    field_simp
    nlinarith [hsq, hunit]
  have hbase := eq13_integral_J_e_abs_bound hu_unit ha_lo ha_hi hhp hhm
  have hcross : |u1 * u2| ≤ (1 + 1 / Real.sqrt 2) * θ :=
    eq5_cross_term hunit htx
  have hb0_abs_le : |u1 * u2| ≤ 1 / 2 := by
    have h1 : (u1 * u2) ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (u1 - u2), sq_nonneg (u1 + u2)]
    exact abs_le_of_sq_le_sq (by linarith) (by norm_num)
  have hb0_sq_le_θ : (u1 * u2) ^ 2 ≤ θ := by
    have h1 : (u1 * u2) ^ 2 = |u1 * u2| * |u1 * u2| := by rw [← sq, sq_abs]
    have hinv_le : 1 / Real.sqrt 2 ≤ 1 := by
      rw [div_le_one hspos]
      nlinarith [hsq, Real.sqrt_nonneg 2]
    have hθ_nn : 0 ≤ θ := abs_nonneg _
    nlinarith [abs_nonneg (u1 * u2)]
  have hcoef_nn : 0 ≤ 6 * a * |hp - hm| := by positivity
  nlinarith

end FejesToth.CubicEdgeIntegral
