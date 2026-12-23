module

public import FejesToth.Reference
public import FejesToth.VoronoiDelaunay
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace FejesToth

universe u

/-- Point with coordinates `(s, t)` in the frame `(o, e₁, e₂)`. -/
def framePt (o e₁ e₂ : Plane) (s t : ℝ) : Plane :=
  o + s • e₁ + t • e₂

/-- Rotated square of half-side `a` centered at `o` in the frame `(e₁, e₂)`. -/
def rotSquare (o e₁ e₂ : Plane) (a : ℝ) : Set Plane :=
  { w : Plane | ∃ s t : ℝ, |s| ≤ a ∧ |t| ≤ a ∧ w = framePt o e₁ e₂ s t }

/-- Squared norm of a linear combination of orthonormal vectors. -/
lemma orthonormal_comb_norm_sq {e₁ e₂ : Plane}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : inner ℝ e₁ e₂ = 0)
    (a b : ℝ) :
    ‖a • e₁ + b • e₂‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    he₁, he₂, mul_one, mul_one, sq_abs, sq_abs,
    real_inner_smul_left, real_inner_smul_right, horth]
  ring

/-- Distance between two points in an orthonormal frame. -/
lemma dist_framePt_sq {o e₁ e₂ : Plane}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : inner ℝ e₁ e₂ = 0)
    (s₁ t₁ s₂ t₂ : ℝ) :
    dist (framePt o e₁ e₂ s₁ t₁) (framePt o e₁ e₂ s₂ t₂) ^ 2 =
      (s₁ - s₂) ^ 2 + (t₁ - t₂) ^ 2 := by
  rw [dist_eq_norm]
  have hsub : framePt o e₁ e₂ s₁ t₁ - framePt o e₁ e₂ s₂ t₂ =
      (s₁ - s₂) • e₁ + (t₁ - t₂) • e₂ := by
    unfold framePt
    simp [sub_smul]
    abel
  rw [hsub]
  exact orthonormal_comb_norm_sq he₁ he₂ horth (s₁ - s₂) (t₁ - t₂)

/-- Coordinate projection along `e₂` in an orthonormal frame. -/
lemma inner_e₂_framePt_sub {o e₁ e₂ : Plane}
    (he₂ : ‖e₂‖ = 1) (horth : inner ℝ e₁ e₂ = 0) (s t : ℝ) :
    inner ℝ e₂ (framePt o e₁ e₂ s t - o) = t := by
  have hsub : framePt o e₁ e₂ s t - o = s • e₁ + t • e₂ := by
    unfold framePt
    abel
  have horth' : inner ℝ e₂ e₁ = 0 := by
    rw [real_inner_comm]
    exact horth
  rw [hsub, inner_add_right, inner_smul_right, inner_smul_right, horth',
    real_inner_self_eq_norm_sq, he₂]
  ring

/-- Safe square inclusion lemma:
if `c ∈ I` has two distinct sites within distance `R_c` and `1 - R_c > 20 * r`
with `0 < r`, then the enlarged rotated square `8I` is completely contained
in `twice p`. -/
theorem safe_square_subset_twice {ι : Type u} (p : ι → Plane)
    {o e₁ e₂ c : Plane} {r R_c : ℝ}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : inner ℝ e₁ e₂ = 0)
    (hr : 0 < r) (hR : 1 - R_c > 20 * r)
    (hc : c ∈ rotSquare o e₁ e₂ r)
    (hvert : ∃ i j : ι, i ≠ j ∧ dist c (p i) ≤ R_c ∧ dist c (p j) ≤ R_c) :
    rotSquare o e₁ e₂ (8 * r) ⊆ {z | twice p z} := by
  obtain ⟨sc, tc, hsc, htc, rfl⟩ := hc
  obtain ⟨i, j, hij, hi, hj⟩ := hvert
  intro w hw
  obtain ⟨sw, tw, hsw, htw, rfl⟩ := hw
  have hds : |sw - sc| ≤ 9 * r :=
    le_trans (abs_sub sw sc) (by linarith)
  have hdt : |tw - tc| ≤ 9 * r :=
    le_trans (abs_sub tw tc) (by linarith)
  have hdist_sq : dist (framePt o e₁ e₂ sw tw) (framePt o e₁ e₂ sc tc) ^ 2 ≤
      (9 * Real.sqrt 2 * r) ^ 2 := by
    rw [dist_framePt_sq he₁ he₂ horth sw tw sc tc]
    have hs2 : (sw - sc) ^ 2 ≤ (9 * r) ^ 2 := by nlinarith [abs_le.mp hds]
    have ht2 : (tw - tc) ^ 2 ≤ (9 * r) ^ 2 := by nlinarith [abs_le.mp hdt]
    have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hdist_le : dist (framePt o e₁ e₂ sw tw) (framePt o e₁ e₂ sc tc) ≤
      9 * Real.sqrt 2 * r := by
    have hrhs : 0 ≤ 9 * Real.sqrt 2 * r := by positivity
    nlinarith [dist_nonneg (x := framePt o e₁ e₂ sw tw) (y := framePt o e₁ e₂ sc tc)]
  have h9sqrt2 : 9 * Real.sqrt 2 * r < 20 * r := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
  have hdist_lt : dist (framePt o e₁ e₂ sw tw) (framePt o e₁ e₂ sc tc) < 1 - R_c :=
    lt_trans (lt_of_le_of_lt hdist_le h9sqrt2) hR
  refine ⟨i, j, hij, ?_, ?_⟩
  · rw [Metric.mem_closedBall]
    have := dist_triangle (framePt o e₁ e₂ sw tw) (framePt o e₁ e₂ sc tc) (p i)
    linarith
  · rw [Metric.mem_closedBall]
    have := dist_triangle (framePt o e₁ e₂ sw tw) (framePt o e₁ e₂ sc tc) (p j)
    linarith

/-- Crossing-segments contradiction:
a `1`-Lipschitz function on `8I` cannot increase by more than `4r/5` along both
`[s₀ - r, s₀] × {t₀}` and `{s₀} × [t₀, t₀ + r]` when `s₀, t₀ ∈ [-2r, 2r]`. -/
theorem dual_direction_lipschitz_contradiction
    {o e₁ e₂ : Plane} {r s₀ t₀ : ℝ} {u : Plane → ℝ}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : inner ℝ e₁ e₂ = 0)
    (hr : 0 < r)
    (hs₀ : |s₀| ≤ 2 * r) (ht₀ : |t₀| ≤ 2 * r)
    (hlip : ∀ x ∈ rotSquare o e₁ e₂ (8 * r), ∀ y ∈ rotSquare o e₁ e₂ (8 * r),
      |u x - u y| ≤ dist x y)
    (hhoriz : u (framePt o e₁ e₂ s₀ t₀) - u (framePt o e₁ e₂ (s₀ - r) t₀) > 4 * r / 5)
    (hvert : u (framePt o e₁ e₂ s₀ (t₀ + r)) - u (framePt o e₁ e₂ s₀ t₀) > 4 * r / 5) :
    False := by
  let a := framePt o e₁ e₂ (s₀ - r) t₀
  let c := framePt o e₁ e₂ s₀ (t₀ + r)
  have ha : a ∈ rotSquare o e₁ e₂ (8 * r) := by
    refine ⟨s₀ - r, t₀, ?_, by linarith, rfl⟩
    have : |s₀ - r| ≤ |s₀| + |r| := abs_sub s₀ r
    rw [abs_of_pos hr] at this
    linarith
  have hc : c ∈ rotSquare o e₁ e₂ (8 * r) := by
    refine ⟨s₀, t₀ + r, by linarith, ?_, rfl⟩
    have : |t₀ + r| ≤ |t₀| + |r| := abs_add_le t₀ r
    rw [abs_of_pos hr] at this
    linarith
  have hgain : 8 * r / 5 < u c - u a := by linarith
  have hlip_ca : u c - u a ≤ dist c a :=
    le_trans (le_abs_self (u c - u a)) (hlip c hc a ha)
  have hdist_sq : dist c a ^ 2 = 2 * r ^ 2 := by
    change dist (framePt o e₁ e₂ s₀ (t₀ + r)) (framePt o e₁ e₂ (s₀ - r) t₀) ^ 2 = 2 * r ^ 2
    rw [dist_framePt_sq he₁ he₂ horth s₀ (t₀ + r) (s₀ - r) t₀]
    ring
  have hlt : 8 * r / 5 < dist c a := lt_of_lt_of_le hgain hlip_ca
  have hlt_sq : (8 * r / 5) ^ 2 < dist c a ^ 2 :=
    by nlinarith [dist_nonneg (x := c) (y := a)]
  nlinarith [sq_pos_of_pos hr]

/-- Bounding-rectangle span in the orthogonal direction:
for any two points `q₁, q₂` within distance `1` of points in the square `I`
(`|s|, |t| ≤ r`, `0 < r ≤ 1/100`), their `e₂`-coordinate span is at most
`2 + 2r ≤ 3`. -/
theorem subgrad_other_span_le_three
    {o e₁ e₂ q₁ q₂ : Plane} {r s₁ t₁ s₂ t₂ : ℝ}
    (he₂ : ‖e₂‖ = 1) (horth : inner ℝ e₁ e₂ = 0)
    (hr_pos : 0 < r) (hr_le : r ≤ 1 / 100)
    (ht₁ : |t₁| ≤ r) (ht₂ : |t₂| ≤ r)
    (hq₁ : dist q₁ (framePt o e₁ e₂ s₁ t₁) ≤ 1)
    (hq₂ : dist q₂ (framePt o e₁ e₂ s₂ t₂) ≤ 1) :
    |inner ℝ e₂ (q₁ - q₂)| ≤ 2 + 2 * r ∧ 2 + 2 * r ≤ 3 := by
  have bound : ∀ (q : Plane) (s t : ℝ), |t| ≤ r →
      dist q (framePt o e₁ e₂ s t) ≤ 1 → |inner ℝ e₂ (q - o)| ≤ 1 + r := by
    intro q s t ht hq
    have hsplit : q - o = (q - framePt o e₁ e₂ s t) + (framePt o e₁ e₂ s t - o) := by
      abel
    have hcs : |inner ℝ e₂ (q - framePt o e₁ e₂ s t)| ≤ 1 := by
      calc
        |inner ℝ e₂ (q - framePt o e₁ e₂ s t)|
            ≤ ‖e₂‖ * ‖q - framePt o e₁ e₂ s t‖ := abs_real_inner_le_norm _ _
        _ = dist q (framePt o e₁ e₂ s t) := by rw [he₂, one_mul, dist_eq_norm]
        _ ≤ 1 := hq
    rw [hsplit, inner_add_right, inner_e₂_framePt_sub he₂ horth s t]
    exact le_trans (abs_add_le _ _) (by linarith)
  have h1 : |inner ℝ e₂ (q₁ - o)| ≤ 1 + r := bound q₁ s₁ t₁ ht₁ hq₁
  have h2 : |inner ℝ e₂ (q₂ - o)| ≤ 1 + r := bound q₂ s₂ t₂ ht₂ hq₂
  have hsub : q₁ - q₂ = (q₁ - o) - (q₂ - o) := by abel
  refine ⟨?_, by linarith⟩
  rw [hsub, inner_sub_right]
  exact le_trans (abs_sub _ _) (by linarith)

/-- Quarter-power scale optimization:
if `0 ≤ L ≤ C * (r + √D / r)` for all `0 < r ≤ 1/100` and `L ≤ 16 * π`,
then `L ≤ max (2 * C) (1600 * π) * D^(1/4)`. -/
theorem optimize_r_quarter_power {L C D : ℝ}
    (hL0 : 0 ≤ L) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hLpi : L ≤ 16 * Real.pi)
    (hbound : ∀ r : ℝ, 0 < r → r ≤ 1 / 100 → L ≤ C * (r + Real.sqrt D / r)) :
    L ≤ max (2 * C) (1600 * Real.pi) * D ^ (1 / 4 : ℝ) := by
  have hquarter_eq : D ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt D) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hD]
    norm_num
  by_cases hD0 : D = 0
  · subst hD0
    have hL_eq : L = 0 := by
      by_contra hne
      have hLpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hne)
      let r : ℝ := min (1 / 100) (L / (2 * (C + 1)))
      have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
      have hr_le : r ≤ 1 / 100 := min_le_left _ _
      have hr_small : r ≤ L / (2 * (C + 1)) := min_le_right _ _
      have hb := hbound r hr_pos hr_le
      rw [Real.sqrt_zero, zero_div, add_zero] at hb
      have hCr : C * r < L := by
        have : C * r ≤ C * (L / (2 * (C + 1))) := mul_le_mul_of_nonneg_left hr_small hC
        have hlt : C * (L / (2 * (C + 1))) < L := by
          have hden : 0 < 2 * (C + 1) := by positivity
          rw [mul_div_assoc', div_lt_iff₀ hden]
          nlinarith
        exact lt_of_le_of_lt this hlt
      linarith
    simp [hL_eq]
  · have hDpos : 0 < D := lt_of_le_of_ne hD (Ne.symm hD0)
    let r : ℝ := Real.sqrt (Real.sqrt D)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hDpos)
    have hpi_nonneg : 0 ≤ 16 * Real.pi := le_trans hL0 hLpi
    by_cases hr_le : r ≤ 1 / 100
    · have hb := hbound r hr_pos hr_le
      have hr_sq : r ^ 2 = Real.sqrt D := Real.sq_sqrt (Real.sqrt_nonneg D)
      have hdiv : Real.sqrt D / r = r := by
        rw [← hr_sq, sq, mul_div_cancel_right₀ r (ne_of_gt hr_pos)]
      rw [hdiv] at hb
      have hC_le : 2 * C ≤ max (2 * C) (1600 * Real.pi) := le_max_left _ _
      rw [hquarter_eq]
      calc
        L ≤ C * (r + r) := hb
        _ = (2 * C) * r := by ring
        _ ≤ max (2 * C) (1600 * Real.pi) * r :=
            mul_le_mul_of_nonneg_right hC_le (le_of_lt hr_pos)
    · have hr_gt : 1 / 100 < r := lt_of_not_ge hr_le
      have hpi_le : 1600 * Real.pi ≤ max (2 * C) (1600 * Real.pi) := le_max_right _ _
      rw [hquarter_eq]
      calc
        L ≤ 16 * Real.pi := hLpi
        _ ≤ (1600 * Real.pi) * r := by nlinarith
        _ ≤ max (2 * C) (1600 * Real.pi) * r :=
            mul_le_mul_of_nonneg_right hpi_le (le_of_lt hr_pos)

end FejesToth
