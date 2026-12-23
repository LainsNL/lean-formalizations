module

public import FejesToth.MainChain
public import FejesToth.SmoothProfileDeg6
public import FejesToth.RealCrossSection
public import FejesToth.DualFanDivergence
public import FejesToth.RealEnergy
public import FejesToth.DualCovering
public import FejesToth.LocalRectangle
public import FejesToth.CubicEdgeIntegral

@[expose] public section

/-!
# FejesToth.GlobalAssembly

End-to-end global assembly of the unconditional proof of `FejesToth.MainStatement.{u}`:

1. **Section 1**: Instantiate `RealCrossSection.StripProfile d` from `SmoothProfileC6` and
   obtain the unconditional strip cross-section flow bound (`±7168`).
2. **Section 2**: Exact `(1 - |ξ|)₊^k` boundary-decay bounds on `g6`, `g6'`, `g6''`, `B6`, `Cg6`,
   and `phi6`, plus the `T6_sym` symmetric tensor and pointwise surplus bound.
3. **Section 3**: Energy split and `w6'²` strip-summation bound (`±C_wprime`).
4. **Section 4**: `C²` regularity of `cof T6`, application of
   `DualFanDivergence.global_combined_identity_12_20`, and the trace integral bound.
5. **Section 5**: Weak error absorption using `LocalRectangle.real_weighted_area_bound_eq4`,
   `CubicEdgeIntegral.eq13_integral_J_e_theta_bound`, and `AlgebraicCore.eq22_young_4_4_3`.
6. **Section 6**: Proof of `real_largeDistFlowEstimate : FejesToth.MainChain.LargeDistFlowEstimate.{u}`
   and `main : FejesToth.MainStatement.{u}`.
-/

namespace FejesToth.GlobalAssembly

open FejesToth
open FejesToth.SmoothProfileC6
open FejesToth.RealCrossSection
open FejesToth.DualFanDivergence
open FejesToth.MainChain
open FejesToth.AlgebraicCore
open MeasureTheory

universe u

/-! ## Section 1: `smoothStripProfile` and Unconditional Strip Flow Bound -/

/-- Instantiation of `RealCrossSection.StripProfile d` from the `C⁶` profile `SmoothProfileC6`. -/
noncomputable def smoothStripProfile (d : ℝ) (hd : 0 < d) : StripProfile d where
  w := w6 d
  hw_ge_one := fun _ => one_le_w6 hd
  hw_bound := by
    refine ⟨(1 + d / 4) ^ ((2 : ℝ) / 5), fun x => ?_⟩
    have h1 : h6 d x ≤ 1 + d / 4 := by
      unfold h6
      have hz0 := zeta6_nonneg x
      have hz1 := zeta6_le_one x
      have hzd0 := zeta6_nonneg (d - x)
      have hzd1 := zeta6_le_one (d - x)
      have hprod_le : x * (d - x) / d ≤ d / 4 := by
        rw [div_le_div_iff₀ hd (by norm_num : (0 : ℝ) < 4)]
        nlinarith [sq_nonneg (x - d / 2)]
      have heq : zeta6 x * zeta6 (d - x) * x * (d - x) / d =
          (zeta6 x * zeta6 (d - x)) * (x * (d - x) / d) := by ring
      rw [heq]
      by_cases hp : 0 ≤ x * (d - x) / d
      · have hzz : zeta6 x * zeta6 (d - x) ≤ 1 := by nlinarith
        nlinarith
      · push Not at hp
        have hzz : 0 ≤ zeta6 x * zeta6 (d - x) := mul_nonneg hz0 hzd0
        nlinarith
    exact Real.rpow_le_rpow (one_le_h6 hd |>.trans' zero_le_one) h1 (by norm_num)
  hw_ends := fun _ hx => by
    rcases hx with h | h
    · exact w6_eq_one_of_le_four h
    · exact w6_eq_one_of_ge_sub_four h
  G := G6
  hG_mono := fun a b hab => by
    have hcont : Continuous g6 := continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_g6 x).continuousAt)
    have hsub : G6 b - G6 a = ∫ t in a..b, g6 t := by
      unfold G6
      have := intervalIntegral.integral_add_adjacent_intervals
        (μ := volume) (hcont.intervalIntegrable (-1) a) (hcont.intervalIntegrable a b)
      linarith
    have hnn : 0 ≤ ∫ t in a..b, g6 t :=
      intervalIntegral.integral_nonneg (μ := volume) hab (fun t _ => g6_nonneg t)
    linarith
  hG_lo := fun _ ht => G6_eq_zero_of_le_neg_one ht
  hG_hi := fun _ ht => G6_eq_one_of_one_le ht

/-- Unconditional strip cross-section flow bound instantiated with `SmoothProfileC6`. -/
theorem smooth_eq17_strip_flow_bound {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {d : ℝ} (hd : 100 < d)
    (hA : twice p 0) (hB : twice p (WithLp.toLp 2 ![d, 0])) :
    let prof := smoothStripProfile d (by linarith)
    let R_win : ℝ := d + prof.W + 10
    let hR : 0 ≤ R_win := by linarith [prof.one_le_W]
    ∃ xL ∈ Set.Ioo (0 : ℝ) 1, ∃ xR ∈ Set.Ioo (d - 1) d,
      |∑ e ∈ stripNonzeroEdges p hlf hcov prof R_win hR xL xR,
          (prof.F e.qSite - prof.F e.pSite) *
            (uReal p 0 e.cPlus - uReal p 0 e.cMinus) -
        uReal p 0 (WithLp.toLp 2 ![d, 0])| ≤ 7168 :=
  real_eq17_strip_flow_bound p hlf hcov hd (smoothStripProfile d (by linarith)) hA hB

/-! ## Section 2: Boundary-Decay Bounds for `g6`, `B6`, `Cg6`, `phi6` -/

/-- Exact boundary distance `h(ξ) = max 0 (1 - |ξ|)`. -/
def hDist (ξ : ℝ) : ℝ := max 0 (1 - |ξ|)

lemma hDist_nonneg (ξ : ℝ) : 0 ≤ hDist ξ := le_max_left _ _

lemma hDist_le_one (ξ : ℝ) : hDist ξ ≤ 1 := by
  unfold hDist
  exact max_le (by norm_num) (by linarith [abs_nonneg ξ])

lemma one_sub_sq_le_two_hDist {ξ : ℝ} (h : |ξ| < 1) : 1 - ξ ^ 2 ≤ 2 * hDist ξ := by
  have h1 : 1 - |ξ| ≤ hDist ξ := le_max_right _ _
  have h2 : 1 + |ξ| ≤ 2 := by linarith
  have h3 : 1 - ξ ^ 2 = (1 - |ξ|) * (1 + |ξ|) := by
    have : ξ ^ 2 = |ξ| ^ 2 := (sq_abs ξ).symm
    rw [this]; ring
  have h4 : 0 ≤ 1 - |ξ| := by linarith
  nlinarith

lemma hDist_le_one_sub_sq {ξ : ℝ} (h : |ξ| < 1) : hDist ξ ≤ 1 - ξ ^ 2 := by
  have h1 : hDist ξ = 1 - |ξ| := max_eq_right (by linarith)
  have h2 : 1 ≤ 1 + |ξ| := by linarith [abs_nonneg ξ]
  have h3 : 1 - ξ ^ 2 = (1 - |ξ|) * (1 + |ξ|) := by
    have : ξ ^ 2 = |ξ| ^ 2 := (sq_abs ξ).symm
    rw [this]; ring
  have h4 : 0 ≤ 1 - |ξ| := by linarith
  rw [h1, h3]
  nlinarith

theorem g6_le_pow6 (ξ : ℝ) : g6 ξ ≤ 64 * c6 * hDist ξ ^ 6 := by
  unfold g6
  split_ifs with h
  · have hnn : 0 ≤ 1 - ξ ^ 2 := by have := abs_lt.mp h; nlinarith
    have hp : (1 - ξ ^ 2) ^ 6 ≤ (2 * hDist ξ) ^ 6 :=
      pow_le_pow_left₀ hnn (one_sub_sq_le_two_hDist h) 6
    calc c6 * (1 - ξ ^ 2) ^ 6 ≤ c6 * (2 * hDist ξ) ^ 6 := mul_le_mul_of_nonneg_left hp c6_pos.le
      _ = 64 * c6 * hDist ξ ^ 6 := by ring
  · exact mul_nonneg (mul_nonneg (by norm_num) c6_pos.le) (pow_nonneg (hDist_nonneg ξ) 6)

theorem g6_ge_pow6 (ξ : ℝ) : c6 * hDist ξ ^ 6 ≤ g6 ξ := by
  unfold g6
  split_ifs with h
  · have hp : hDist ξ ^ 6 ≤ (1 - ξ ^ 2) ^ 6 :=
      pow_le_pow_left₀ (hDist_nonneg ξ) (hDist_le_one_sub_sq h) 6
    exact mul_le_mul_of_nonneg_left hp c6_pos.le
  · have hh : hDist ξ = 0 := max_eq_left (by linarith [not_lt.mp h])
    simp [hh]

theorem abs_g6'_le_pow5 (ξ : ℝ) : |g6' ξ| ≤ 384 * c6 * hDist ξ ^ 5 := by
  unfold g6'
  split_ifs with h
  · have hnn : 0 ≤ 1 - ξ ^ 2 := by have := abs_lt.mp h; nlinarith
    have hp : (1 - ξ ^ 2) ^ 5 ≤ (2 * hDist ξ) ^ 5 :=
      pow_le_pow_left₀ hnn (one_sub_sq_le_two_hDist h) 5
    rw [abs_mul, abs_mul, abs_of_pos c6_pos, abs_of_nonneg (pow_nonneg hnn 5)]
    have habs : |-12 * ξ| ≤ 12 := by
      rw [abs_mul, show |(-12 : ℝ)| = 12 by norm_num]; linarith
    calc c6 * |-12 * ξ| * (1 - ξ ^ 2) ^ 5
        ≤ c6 * 12 * (2 * hDist ξ) ^ 5 := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left habs c6_pos.le
          · exact hp
          · exact pow_nonneg hnn 5
          · exact mul_nonneg c6_pos.le (by norm_num)
      _ = 384 * c6 * hDist ξ ^ 5 := by ring
  · rw [abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) c6_pos.le) (pow_nonneg (hDist_nonneg ξ) 5)

theorem abs_g6''_le_pow4 (ξ : ℝ) : |g6'' ξ| ≤ 2112 * c6 * hDist ξ ^ 4 := by
  unfold g6''
  split_ifs with h
  · have hnn : 0 ≤ 1 - ξ ^ 2 := by have := abs_lt.mp h; nlinarith
    have hsq : ξ ^ 2 ≤ 1 := by have := abs_lt.mp h; nlinarith
    have hp : (1 - ξ ^ 2) ^ 4 ≤ (2 * hDist ξ) ^ 4 :=
      pow_le_pow_left₀ hnn (one_sub_sq_le_two_hDist h) 4
    rw [abs_mul, abs_mul, abs_of_pos c6_pos, abs_of_nonneg (pow_nonneg hnn 4)]
    have habs : |132 * ξ ^ 2 - 12| ≤ 132 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    calc c6 * |132 * ξ ^ 2 - 12| * (1 - ξ ^ 2) ^ 4
        ≤ c6 * 132 * (2 * hDist ξ) ^ 4 := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left habs c6_pos.le
          · exact hp
          · exact pow_nonneg hnn 4
          · exact mul_nonneg c6_pos.le (by norm_num)
      _ = 2112 * c6 * hDist ξ ^ 4 := by ring
  · rw [abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) c6_pos.le) (pow_nonneg (hDist_nonneg ξ) 4)

theorem abs_B6_le_pow5 (ξ : ℝ) : |B6 ξ| ≤ 448 * c6 * hDist ξ ^ 5 := by
  by_cases h : |ξ| < 1
  · unfold B6
    have hg := g6_le_pow6 ξ
    have hg' := abs_g6'_le_pow5 ξ
    have hnn := g6_nonneg ξ
    have hle1 : hDist ξ ^ 6 ≤ hDist ξ ^ 5 := by
      have hh0 := hDist_nonneg ξ
      have hh1 := hDist_le_one ξ
      nlinarith [pow_nonneg hh0 5]
    have htri := abs_add_le (g6 ξ) (ξ * g6' ξ)
    rw [abs_of_nonneg hnn, abs_mul] at htri
    have hxg' : |ξ| * |g6' ξ| ≤ 384 * c6 * hDist ξ ^ 5 := by
      calc |ξ| * |g6' ξ| ≤ 1 * (384 * c6 * hDist ξ ^ 5) :=
            mul_le_mul h.le hg' (abs_nonneg _) zero_le_one
        _ = 384 * c6 * hDist ξ ^ 5 := one_mul _
    nlinarith [c6_pos]
  · rw [B6_eq_zero_of_one_le (not_lt.mp h), abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) c6_pos.le) (pow_nonneg (hDist_nonneg ξ) 5)

theorem abs_Cg6_le_pow4 (ξ : ℝ) : |Cg6 ξ| ≤ 3776 * c6 * hDist ξ ^ 4 := by
  by_cases h : |ξ| < 1
  · unfold Cg6
    have hg := g6_le_pow6 ξ
    have hg' := abs_g6'_le_pow5 ξ
    have hg'' := abs_g6''_le_pow4 ξ
    have hnn := g6_nonneg ξ
    have hh0 := hDist_nonneg ξ
    have hh1 := hDist_le_one ξ
    have h6_4 : hDist ξ ^ 6 ≤ hDist ξ ^ 4 := by
      have h5_4 : hDist ξ ^ 5 ≤ hDist ξ ^ 4 := by nlinarith [pow_nonneg hh0 4]
      nlinarith [pow_nonneg hh0 5]
    have h5_4 : hDist ξ ^ 5 ≤ hDist ξ ^ 4 := by nlinarith [pow_nonneg hh0 4]
    have hsq : |ξ ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg ξ)]
      have := abs_lt.mp h; nlinarith
    have htri1 := abs_add_le (2 * g6 ξ + 4 * ξ * g6' ξ) (ξ ^ 2 * g6'' ξ)
    have htri2 := abs_add_le (2 * g6 ξ) (4 * ξ * g6' ξ)
    rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_of_nonneg hnn] at htri2
    rw [abs_mul, abs_mul, show |(4 : ℝ)| = 4 by norm_num] at htri2
    rw [abs_mul] at htri1
    have hterm1 : 2 * g6 ξ ≤ 128 * c6 * hDist ξ ^ 4 := by nlinarith [c6_pos]
    have hterm2 : 4 * |ξ| * |g6' ξ| ≤ 1536 * c6 * hDist ξ ^ 4 := by
      have h1 : |ξ| * |g6' ξ| ≤ 384 * c6 * hDist ξ ^ 4 := by
        calc |ξ| * |g6' ξ| ≤ 1 * (384 * c6 * hDist ξ ^ 5) :=
              mul_le_mul h.le hg' (abs_nonneg _) zero_le_one
          _ ≤ 384 * c6 * hDist ξ ^ 4 := by nlinarith [c6_pos]
      linarith
    have hterm3 : |ξ ^ 2| * |g6'' ξ| ≤ 2112 * c6 * hDist ξ ^ 4 := by
      calc |ξ ^ 2| * |g6'' ξ| ≤ 1 * (2112 * c6 * hDist ξ ^ 4) :=
            mul_le_mul hsq hg'' (abs_nonneg _) zero_le_one
        _ = 2112 * c6 * hDist ξ ^ 4 := one_mul _
    linarith
  · rw [Cg6_eq_zero_of_one_le (not_lt.mp h), abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) c6_pos.le) (pow_nonneg (hDist_nonneg ξ) 4)

/-- Sharp boundary-decay bound on `|phi6 d z|` with BOTH `w₆(x)⁻³` and `h(y/w₆(x))⁴`. -/
theorem abs_phi6_le_w_h {d : ℝ} (hd : 100 < d) (z : Plane) :
    |phi6 d z| ≤ 5000000 * (w6 d (z 0)) ^ (-3 : ℝ) * hDist (z 1 / w6 d (z 0)) ^ 4 := by
  have hd_pos : 0 < d := by linarith
  set x := z 0
  set y := z 1
  set w := w6 d x
  set w' := w6' d x
  set w'' := w6'' d x
  set ξ := y / w
  set h := hDist ξ
  have hw_ge1 : 1 ≤ w := one_le_w6 hd_pos
  have hw_pos : 0 < w := lt_of_lt_of_le one_pos hw_ge1
  have hh0 : 0 ≤ h := hDist_nonneg ξ
  have hh1 : h ≤ 1 := hDist_le_one ξ
  have hh4_nn : 0 ≤ h ^ 4 := pow_nonneg hh0 4
  have hc6_le : c6 ≤ 3 / 2 := by unfold c6; norm_num
  have hinv_s2 : 1 / Real.sqrt 2 ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
    exact Real.one_le_sqrt.mpr (by norm_num)
  have hr_pos : 0 < rx d x := rx_pos d x
  have hr_ge1 : 1 ≤ rx d x := one_le_rx d x
  -- w6 d x ≤ rx d x
  have hw_le_rx : w ≤ rx d x := by
    have hh_le : h6 d x ≤ rx d x := by
      unfold h6
      have hz0 := zeta6_nonneg x
      have hz1 := zeta6_le_one x
      have hzd0 := zeta6_nonneg (d - x)
      have hzd1 := zeta6_le_one (d - x)
      by_cases hx0 : x ≤ 4
      · rw [zeta6_eq_zero_of_le_four hx0]; simpa using hr_ge1
      · push Not at hx0
        by_cases hxd : d - 4 ≤ x
        · rw [zeta6_eq_zero_of_le_four (x := d - x) (by linarith)]; simpa using hr_ge1
        · push Not at hxd
          have hprod : x * (d - x) / d ≤ min x (d - x) := by
            apply le_min
            · rw [div_le_iff₀ hd_pos]; nlinarith
            · rw [div_le_iff₀ hd_pos]; nlinarith
          have hzz_le : zeta6 x * zeta6 (d - x) ≤ 1 := by nlinarith
          have hprod_nn : 0 ≤ x * (d - x) / d := div_nonneg (by nlinarith) hd_pos.le
          have hrx_eq : rx d x = 1 + min x (d - x) := by
            unfold rx
            rw [max_eq_left (by linarith), max_eq_left (by linarith)]
          rw [hrx_eq]
          have : zeta6 x * zeta6 (d - x) * x * (d - x) / d =
              (zeta6 x * zeta6 (d - x)) * (x * (d - x) / d) := by ring
          rw [this]
          nlinarith
    have hpow := Real.rpow_le_rpow (one_le_h6 hd_pos |>.trans' zero_le_one) hh_le
      (by norm_num : (0 : ℝ) ≤ 2 / 5)
    have hrx_pow : rx d x ^ ((2 : ℝ) / 5) ≤ rx d x := by
      calc rx d x ^ ((2 : ℝ) / 5) ≤ rx d x ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hr_ge1 (by norm_num)
        _ = rx d x := Real.rpow_one _
    exact hpow.trans hrx_pow
  -- w' and w'' uniform bounds from SmoothProfileC6
  have hw'_le20 : |w'| ≤ 20 := by
    have h := abs_w6'_le_decay hd (x := x)
    have hpow : rx d x ^ (-(3 : ℝ) / 5) ≤ 1 := by
      calc rx d x ^ (-(3 : ℝ) / 5) ≤ rx d x ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hr_ge1 (by norm_num)
        _ = 1 := Real.rpow_zero _
    linarith
  have hww''_le : w * |w''| ≤ 4100 := by
    have h := abs_w6''_le_decay hd (x := x)
    have hmul := mul_le_mul hw_le_rx h (abs_nonneg _) hr_pos.le
    have hpow : rx d x * rx d x ^ (-(8 : ℝ) / 5) ≤ 1 := by
      have heq : rx d x * rx d x ^ (-(8 : ℝ) / 5) = rx d x ^ (-(3 : ℝ) / 5) := by
        rw [← Real.rpow_one_add' hr_pos.le (by norm_num)]; norm_num
      rw [heq]
      calc rx d x ^ (-(3 : ℝ) / 5) ≤ rx d x ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hr_ge1 (by norm_num)
        _ = 1 := Real.rpow_zero _
    nlinarith
  -- Powers of h
  have hh6_4 : h ^ 6 ≤ h ^ 4 := by
    have h5_4 : h ^ 5 ≤ h ^ 4 := by nlinarith
    nlinarith
  have hh5_4 : h ^ 5 ≤ h ^ 4 := by nlinarith
  have hg6_b : g6 ξ ≤ 96 * h ^ 4 := by
    calc g6 ξ ≤ 64 * c6 * h ^ 6 := g6_le_pow6 ξ
      _ ≤ 64 * (3 / 2) * h ^ 4 := by nlinarith [pow_nonneg hh0 6]
      _ = 96 * h ^ 4 := by ring
  have hg''_b : |g6'' ξ| ≤ 3168 * h ^ 4 := by
    calc |g6'' ξ| ≤ 2112 * c6 * h ^ 4 := abs_g6''_le_pow4 ξ
      _ ≤ 2112 * (3 / 2) * h ^ 4 := by nlinarith
      _ = 3168 * h ^ 4 := by ring
  have hB6_b : |B6 ξ| ≤ 672 * h ^ 4 := by
    calc |B6 ξ| ≤ 448 * c6 * h ^ 5 := abs_B6_le_pow5 ξ
      _ ≤ 448 * (3 / 2) * h ^ 4 := by nlinarith [pow_nonneg hh0 5]
      _ = 672 * h ^ 4 := by ring
  have hCg6_b : |Cg6 ξ| ≤ 5664 * h ^ 4 := by
    calc |Cg6 ξ| ≤ 3776 * c6 * h ^ 4 := abs_Cg6_le_pow4 ξ
      _ ≤ 3776 * (3 / 2) * h ^ 4 := by nlinarith
      _ = 5664 * h ^ 4 := by ring
  have hwm3 : w ^ (-3 : ℝ) = 1 / w ^ 3 := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hw_pos.le, Real.rpow_natCast]
    simp
  rw [hwm3]
  -- Term 1: (3/2) * chi6'' * (g6 / w) — nonzero only when x < -2 or x > d + 2, where w = 1
  have ht1 : |(3 / 2 : ℝ) * chi6'' d x * (g6 ξ / w)| ≤ 25000 * (1 / w ^ 3) * h ^ 4 := by
    by_cases hch : x < -2 ∨ d + 2 < x
    · have hw1 : w = 1 := by
        rcases hch with hx | hx
        · exact w6_eq_one_of_le_four (by linarith)
        · exact w6_eq_one_of_ge_sub_four (by linarith)
      rw [hw1]
      have hc'' : |chi6'' d x| ≤ 168 := le_trans (abs_chi6''_le d x) (by linarith)
      rw [abs_mul, abs_mul, show |(3 / 2 : ℝ)| = 3 / 2 by norm_num, div_one,
          abs_of_nonneg (g6_nonneg _)]
      have : (3 / 2 : ℝ) * |chi6'' d x| * g6 ξ ≤ (3 / 2) * 168 * (96 * h ^ 4) := by
        have h1 : (3 / 2 : ℝ) * |chi6'' d x| ≤ (3 / 2) * 168 := by linarith
        exact mul_le_mul h1 hg6_b (g6_nonneg _) (by norm_num)
      norm_num
      linarith
    · push Not at hch
      have hzero : chi6'' d x = 0 := chi6''_eq_zero_on_Icc hch.1 hch.2
      rw [hzero]; simp; positivity
  -- Term 2: chi6' * (w' / w^2) * B6 — vanishes everywhere since chi6' ≠ 0 implies w' = 0!
  have ht2 : chi6' d x * (w' / w ^ 2) * B6 ξ = 0 := by
    by_cases hch : x < -2 ∨ d + 2 < x
    · have hw'0 : w' = 0 := w6'_eq_zero_outside (by rcases hch with hx | hx <;> [left; right] <;> linarith)
      rw [hw'0]; simp
    · push Not at hch
      have hzero : chi6' d x = 0 := chi6'_eq_zero_on_Icc hch.1 hch.2
      rw [hzero]; simp
  -- Term 3: (chi6 / (2 * w^3)) * (g6'' + w'^2 * Cg6 + w * w'' * B6)
  have ht3 : |(chi6 d x / (2 * w ^ 3)) * (g6'' ξ + w' ^ 2 * Cg6 ξ + w * w'' * B6 ξ)| ≤
      5100000 * (1 / w ^ 3) * h ^ 4 := by
    have hchi_le : |chi6 d x| ≤ 1 := by
      rw [abs_of_nonneg (chi6_nonneg d x)]; exact chi6_le_one d x
    have hfac : |chi6 d x / (2 * w ^ 3)| ≤ 1 / w ^ 3 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * w ^ 3)]
      have h1 : |chi6 d x| / (2 * w ^ 3) ≤ 1 / (2 * w ^ 3) :=
        div_le_div_of_nonneg_right hchi_le (by positivity)
      have h2 : 1 / (2 * w ^ 3) ≤ 1 / w ^ 3 :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith [pow_pos hw_pos 3])
      linarith
    have hw'sq : w' ^ 2 ≤ 400 := by
      have : |w'| ^ 2 ≤ 20 ^ 2 := by nlinarith [abs_nonneg w']
      rw [sq_abs] at this; linarith
    have hinner : |g6'' ξ + w' ^ 2 * Cg6 ξ + w * w'' * B6 ξ| ≤ 5100000 * h ^ 4 := by
      have ha := abs_add_le (g6'' ξ + w' ^ 2 * Cg6 ξ) (w * w'' * B6 ξ)
      have hb := abs_add_le (g6'' ξ) (w' ^ 2 * Cg6 ξ)
      rw [abs_mul, abs_of_nonneg (sq_nonneg w')] at hb
      rw [abs_mul, abs_mul, abs_of_pos hw_pos] at ha
      have h1 : w' ^ 2 * |Cg6 ξ| ≤ 400 * (5664 * h ^ 4) :=
        mul_le_mul hw'sq hCg6_b (abs_nonneg _) (by norm_num)
      have h2 : w * |w''| * |B6 ξ| ≤ 4100 * (672 * h ^ 4) :=
        mul_le_mul hww''_le hB6_b (abs_nonneg _) (by norm_num)
      nlinarith
    rw [abs_mul]
    calc |chi6 d x / (2 * w ^ 3)| * |g6'' ξ + w' ^ 2 * Cg6 ξ + w * w'' * B6 ξ|
        ≤ (1 / w ^ 3) * (5100000 * h ^ 4) :=
          mul_le_mul hfac hinner (abs_nonneg _) (by positivity)
      _ = 5100000 * (1 / w ^ 3) * h ^ 4 := by ring
  unfold phi6
  dsimp only
  change |(1 / Real.sqrt 2) * ((3 / 2) * chi6'' d x * (g6 ξ / w) -
    chi6' d x * (w' / w ^ 2) * B6 ξ +
    (chi6 d x / (2 * w ^ 3)) * (g6'' ξ + w' ^ 2 * Cg6 ξ + w * w'' * B6 ξ))| ≤ _
  rw [ht2, sub_zero, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt 2)]
  have htri := abs_add_le ((3 / 2) * chi6'' d x * (g6 ξ / w))
    ((chi6 d x / (2 * w ^ 3)) * (g6'' ξ + w' ^ 2 * Cg6 ξ + w * w'' * B6 ξ))
  have hsum : |(3 / 2) * chi6'' d x * (g6 ξ / w) +
      (chi6 d x / (2 * w ^ 3)) * (g6'' ξ + w' ^ 2 * Cg6 ξ + w * w'' * B6 ξ)| ≤
      5125000 * (1 / w ^ 3) * h ^ 4 := by
    have : 0 ≤ (1 / w ^ 3) * h ^ 4 := by positivity
    linarith
  have hinv_s2_075 : 1 / Real.sqrt 2 ≤ 3 / 4 := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num : (0 : ℝ) < 4)]
    have hsq : (4 : ℝ) ^ 2 ≤ (3 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  calc (1 / Real.sqrt 2) * |_ + _|
      ≤ (3 / 4) * (5125000 * (1 / w ^ 3) * h ^ 4) :=
        mul_le_mul hinv_s2_075 hsum (abs_nonneg _) (by norm_num)
    _ ≤ 5000000 * (1 / w ^ 3) * h ^ 4 := by
        have : 0 ≤ (1 / w ^ 3) * h ^ 4 := by positivity
        linarith

/-! ## Section 3: Symmetric Tensor `T6_sym`, Pointwise Surplus, and Strip Decay for `w6'²` -/

/-- The `C⁵` compactly supported symmetric tensor `T₆ = (χ ρ / √2)(I/2 + v ⊗ v)` as a `Sym2x2`. -/
noncomputable def T6_sym (d : ℝ) (z : ℝ × ℝ) : Sym2x2 where
  xx := T6_xx d z.1 z.2
  xy := T6_xy d z.1 z.2
  yy := T6_yy d z.1 z.2

/-- Directional flux density `b₆(z) = n₁ - (y / w₆(x)) w₆'(x) n₀` along a unit normal `n`. -/
noncomputable def b6 (d : ℝ) (n : Plane) (z : Plane) : ℝ :=
  n 1 - (z 1 / w6 d (z 0)) * w6' d (z 0) * n 0

/-- Exact quadratic form identity: `nᵀ T₆(z) n = (χ₆ ρ₆ / √2) * (b₆(z)² + 1/2)`. -/
theorem T6_sym_quad_unit (d : ℝ) (n z : Plane) (hunit : n 0 ^ 2 + n 1 ^ 2 = 1) :
    (T6_sym d (toP z)).quad (toP n) =
      (chi6 d (z 0) * rho6 d z / Real.sqrt 2) * (b6 d n z ^ 2 + 1 / 2) := by
  unfold T6_sym Sym2x2.quad T6_xx T6_xy T6_yy rho6 b6
  change (chi6 d (z 0) * (g6 (z 1 / w6 d (z 0)) / w6 d (z 0)) / Real.sqrt 2) *
      (1 / 2 + (z 1 / w6 d (z 0)) ^ 2 * w6' d (z 0) ^ 2) * n 0 ^ 2 +
    2 * ((chi6 d (z 0) * (g6 (z 1 / w6 d (z 0)) / w6 d (z 0)) / Real.sqrt 2) *
      (-(z 1 / w6 d (z 0)) * w6' d (z 0))) * n 0 * n 1 +
    (chi6 d (z 0) * (g6 (z 1 / w6 d (z 0)) / w6 d (z 0)) / Real.sqrt 2) * (3 / 2) * n 1 ^ 2 = _
  linear_combination (chi6 d (z 0) * (g6 (z 1 / w6 d (z 0)) / w6 d (z 0)) / Real.sqrt 2) *
    (1 / 2) * hunit

/-- Nonnegativity of `nᵀ T₆(z) n` for ALL `z, n`. -/
theorem T6_sym_quad_nonneg {d : ℝ} (hd : 0 < d) (n z : Plane) :
    0 ≤ (T6_sym d (toP z)).quad (toP n) := by
  unfold T6_sym Sym2x2.quad T6_xx T6_xy T6_yy
  change 0 ≤ (chi6 d (z 0) * (g6 (z 1 / w6 d (z 0)) / w6 d (z 0)) / Real.sqrt 2) *
      (1 / 2 + (z 1 / w6 d (z 0)) ^ 2 * w6' d (z 0) ^ 2) * n 0 ^ 2 +
    2 * ((chi6 d (z 0) * (g6 (z 1 / w6 d (z 0)) / w6 d (z 0)) / Real.sqrt 2) *
      (-(z 1 / w6 d (z 0)) * w6' d (z 0))) * n 0 * n 1 +
    (chi6 d (z 0) * (g6 (z 1 / w6 d (z 0)) / w6 d (z 0)) / Real.sqrt 2) * (3 / 2) * n 1 ^ 2
  have hfac : 0 ≤ chi6 d (z 0) * (g6 (z 1 / w6 d (z 0)) / w6 d (z 0)) / Real.sqrt 2 :=
    div_nonneg (mul_nonneg (chi6_nonneg d (z 0)) (div_nonneg (g6_nonneg _) (w6_pos hd).le))
      (Real.sqrt_nonneg 2)
  set v0 := -(z 1 / w6 d (z 0)) * w6' d (z 0)
  have hident :
      (chi6 d (z 0) * (g6 (z 1 / w6 d (z 0)) / w6 d (z 0)) / Real.sqrt 2) *
          (1 / 2 + (z 1 / w6 d (z 0)) ^ 2 * w6' d (z 0) ^ 2) * n 0 ^ 2 +
        2 * ((chi6 d (z 0) * (g6 (z 1 / w6 d (z 0)) / w6 d (z 0)) / Real.sqrt 2) *
          (-(z 1 / w6 d (z 0)) * w6' d (z 0))) * n 0 * n 1 +
        (chi6 d (z 0) * (g6 (z 1 / w6 d (z 0)) / w6 d (z 0)) / Real.sqrt 2) * (3 / 2) * n 1 ^ 2 =
      (chi6 d (z 0) * (g6 (z 1 / w6 d (z 0)) / w6 d (z 0)) / Real.sqrt 2) *
        ((1 / 2) * (n 0 ^ 2 + n 1 ^ 2) + (v0 * n 0 + n 1) ^ 2) := by
    dsimp only [v0]; ring
  rw [hident]
  exact mul_nonneg hfac (by positivity)

/-- Pointwise `|b₆(z) - τ_x| ≤ |w₆'(x)|` whenever `|y| ≤ w₆(x)` (on the support of `ρ₆`). -/
theorem abs_b6_sub_tau_x_le {d : ℝ} (hd : 0 < d) {S : Set Plane} (e : VoronoiEdge S)
    {z : Plane} (hy : |z 1| ≤ w6 d (z 0)) :
    |b6 d e.normal z - e.tau 0| ≤ |w6' d (z 0)| := by
  have hn1 : e.normal 1 = e.tau 0 := by
    simp [VoronoiEdge.normal, rot90_apply_one]
  have hn0 : |e.normal 0| ≤ 1 := by
    have h1 : |e.normal 0| ≤ ‖e.normal‖ := by
      have := PiLp.norm_apply_le e.normal 0
      simpa [Real.norm_eq_abs] using this
    rwa [e.norm_normal] at h1
  have hξ : |z 1 / w6 d (z 0)| ≤ 1 := by
    rw [abs_div, abs_of_pos (w6_pos hd), div_le_one (w6_pos hd)]
    exact hy
  unfold b6
  rw [hn1]
  have heq : e.tau 0 - z 1 / w6 d (z 0) * w6' d (z 0) * e.normal 0 - e.tau 0 =
      -(z 1 / w6 d (z 0) * w6' d (z 0) * e.normal 0) := by ring
  rw [heq, abs_neg, abs_mul, abs_mul]
  calc |z 1 / w6 d (z 0)| * |w6' d (z 0)| * |e.normal 0|
      ≤ 1 * |w6' d (z 0)| * 1 := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right hξ (abs_nonneg _)
        · exact hn0
        · exact abs_nonneg _
        · positivity
    _ = |w6' d (z 0)| := by ring

/-- Pointwise surplus lower bound on any edge `e` and any `z` with `|y| ≤ w₆(x)`:
`((b₆² + 1/2) / √2) - b₆ * z₀ ≥ (θ_e² + (1 - z₀)) / 32 - 32 * (w₆'(x))²`. -/
theorem real_eq18_pointwise {d : ℝ} (hd : 0 < d) {S : Set Plane} (e : VoronoiEdge S)
    {z : Plane} (hy : |z 1| ≤ w6 d (z 0)) {z0 : ℝ} (hz_lo : -1 ≤ z0) (hz_hi : z0 ≤ 1) :
    (b6 d e.normal z ^ 2 + 1 / 2) / Real.sqrt 2 - b6 d e.normal z * z0 ≥
      (theta e ^ 2 + (1 - z0)) / 32 - 32 * w6' d (z 0) ^ 2 := by
  exact eq18_full_surplus e.tau_x_nonneg (tau_zero_le_one e) hz_lo hz_hi
    (abs_b6_sub_tau_x_le hd e hy)

/-- Convergent upper bound on `∑_{k = -2}^{N} (rx d k)^(-6/5)` independent of `d` and `N`. -/
theorem sum_rx_m65_le_const {d : ℝ} (hd : 100 < d) :
    ∃ C_s : ℝ, 0 ≤ C_s ∧ ∀ (S : Finset ℤ),
      (∀ k ∈ S, -2 ≤ k ∧ (k : ℝ) ≤ d + 2) →
      ∑ k ∈ S, (rx d (k : ℝ)) ^ (-(6 : ℝ) / 5) ≤ C_s := by
  set S65 : ℝ := ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(6 : ℝ) / 5))
  have hS65_nn : 0 ≤ S65 := tsum_nonneg (fun n => Real.rpow_nonneg (by positivity) _)
  refine ⟨2 * (S65 + 4), by linarith, fun S hS => ?_⟩
  -- Split S into left half (k ≤ d/2) and right half (k > d/2)
  let SL := S.filter (fun k : ℤ => (k : ℝ) ≤ d / 2)
  let SR := S.filter (fun k : ℤ => d / 2 < (k : ℝ))
  have hunion : S = SL ∪ SR := by
    ext k; simp only [SL, SR, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hk
      by_cases h : (k : ℝ) ≤ d / 2
      · exact Or.inl ⟨hk, h⟩
      · exact Or.inr ⟨hk, lt_of_not_ge h⟩
    · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
  have hdisj : Disjoint SL SR := by
    rw [Finset.disjoint_filter]
    intro k _ h1 h2; linarith
  rw [hunion, Finset.sum_union hdisj]
  -- Left half bound: for k ∈ SL, rx d k = 1 + max k 0
  have hSL_bound : ∑ k ∈ SL, (rx d (k : ℝ)) ^ (-(6 : ℝ) / 5) ≤ S65 + 3 := by
    let SL_neg := SL.filter (fun k : ℤ => k < 0)
    let SL_pos := SL.filter (fun k : ℤ => 0 ≤ k)
    have hu : SL = SL_neg ∪ SL_pos := by
      ext k; simp only [SL_neg, SL_pos, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hk; rcases lt_or_ge k 0 with h | h <;> [left; right] <;> exact ⟨hk, h⟩
      · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
    have hd' : Disjoint SL_neg SL_pos := by
      rw [Finset.disjoint_filter]; intro k _ h1 h2; omega
    rw [hu, Finset.sum_union hd']
    have hneg : ∑ k ∈ SL_neg, (rx d (k : ℝ)) ^ (-(6 : ℝ) / 5) ≤ 2 := by
      have hcard : SL_neg.card ≤ 2 := by
        have hsub : SL_neg ⊆ Finset.Icc (-2 : ℤ) (-1) := by
          intro k hk
          have ⟨h1, h2⟩ := Finset.mem_filter.mp hk
          have ⟨h3, _⟩ := Finset.mem_filter.mp h1
          exact Finset.mem_Icc.mpr ⟨(hS k h3).1, by omega⟩
        calc SL_neg.card ≤ (Finset.Icc (-2 : ℤ) (-1)).card := Finset.card_le_card hsub
          _ = 2 := by decide
      calc ∑ k ∈ SL_neg, (rx d (k : ℝ)) ^ (-(6 : ℝ) / 5)
          ≤ ∑ _k ∈ SL_neg, (1 : ℝ) := by
            apply Finset.sum_le_sum; intro k _
            calc (rx d (k : ℝ)) ^ (-(6 : ℝ) / 5) ≤ (rx d (k : ℝ)) ^ (0 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (one_le_rx d _) (by norm_num)
              _ = 1 := Real.rpow_zero _
        _ = (SL_neg.card : ℝ) := by simp
        _ ≤ 2 := by exact_mod_cast hcard
    have hpos : ∑ k ∈ SL_pos, (rx d (k : ℝ)) ^ (-(6 : ℝ) / 5) ≤ S65 := by
      let f : ℤ → ℕ := Int.toNat
      have hinj : Set.InjOn f (SL_pos : Set ℤ) := by
        intro a ha b hb hab
        have ha0 : 0 ≤ a := (Finset.mem_filter.mp ha).2
        have hb0 : 0 ≤ b := (Finset.mem_filter.mp hb).2
        dsimp only [f] at hab
        omega
      have heq_sum : ∑ k ∈ SL_pos, (rx d (k : ℝ)) ^ (-(6 : ℝ) / 5) =
          ∑ n ∈ SL_pos.image f, ((n + 1 : ℝ) ^ (-(6 : ℝ) / 5)) := by
        rw [Finset.sum_image hinj]
        apply Finset.sum_congr rfl
        intro k hk
        have ⟨hkL, hk0⟩ := Finset.mem_filter.mp hk
        have hle_half : (k : ℝ) ≤ d / 2 := (Finset.mem_filter.mp hkL).2
        have hk_real : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
        have hrx_eq : rx d (k : ℝ) = (f k + 1 : ℝ) := by
          unfold rx
          have h1 : max (k : ℝ) 0 = (k : ℝ) := max_eq_left hk_real
          have h2 : max (d - (k : ℝ)) 0 = d - (k : ℝ) := max_eq_left (by linarith)
          rw [h1, h2, min_eq_left (by linarith)]
          have hf_eq : (f k : ℝ) = (k : ℝ) := by
            have : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0
            exact_mod_cast this
          linarith
        rw [hrx_eq]
      rw [heq_sum]
      exact eq22_summable_6_5.sum_le_tsum (SL_pos.image f)
        (fun n _ => Real.rpow_nonneg (by positivity) _)
    linarith
  -- Right half bound: symmetric via m = ⌈d⌉ - k
  have hSR_bound : ∑ k ∈ SR, (rx d (k : ℝ)) ^ (-(6 : ℝ) / 5) ≤ S65 + 4 := by
    set M : ℤ := ⌈d⌉
    have hM_ge : d ≤ (M : ℝ) := Int.le_ceil d
    have hM_lt : (M : ℝ) < d + 1 := Int.ceil_lt_add_one d
    let SR_hi := SR.filter (fun k : ℤ => M ≤ k)
    let SR_mid := SR.filter (fun k : ℤ => k < M)
    have hu : SR = SR_hi ∪ SR_mid := by
      ext k; simp only [SR_hi, SR_mid, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hk; rcases le_or_gt M k with h | h <;> [left; right] <;> exact ⟨hk, h⟩
      · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
    have hd' : Disjoint SR_hi SR_mid := by
      rw [Finset.disjoint_filter]; intro k _ h1 h2; omega
    rw [hu, Finset.sum_union hd']
    have hhi : ∑ k ∈ SR_hi, (rx d (k : ℝ)) ^ (-(6 : ℝ) / 5) ≤ 3 := by
      have hcard : SR_hi.card ≤ 3 := by
        have hsub : SR_hi ⊆ Finset.Icc M (M + 2) := by
          intro k hk
          have ⟨h1, h2⟩ := Finset.mem_filter.mp hk
          have ⟨h3, _⟩ := Finset.mem_filter.mp h1
          have hkd : (k : ℝ) ≤ d + 2 := (hS k h3).2
          have : k ≤ M + 2 := by
            have : (k : ℝ) ≤ ((M + 2 : ℤ) : ℝ) := by push_cast; linarith
            exact_mod_cast this
          exact Finset.mem_Icc.mpr ⟨h2, this⟩
        calc SR_hi.card ≤ (Finset.Icc M (M + 2)).card := Finset.card_le_card hsub
          _ = 3 := by rw [Int.card_Icc]; omega
      calc ∑ k ∈ SR_hi, (rx d (k : ℝ)) ^ (-(6 : ℝ) / 5)
          ≤ ∑ _k ∈ SR_hi, (1 : ℝ) := by
            apply Finset.sum_le_sum; intro k _
            calc (rx d (k : ℝ)) ^ (-(6 : ℝ) / 5) ≤ (rx d (k : ℝ)) ^ (0 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (one_le_rx d _) (by norm_num)
              _ = 1 := Real.rpow_zero _
        _ = (SR_hi.card : ℝ) := by simp
        _ ≤ 3 := by exact_mod_cast hcard
    have hmid : ∑ k ∈ SR_mid, (rx d (k : ℝ)) ^ (-(6 : ℝ) / 5) ≤ S65 := by
      let g : ℤ → ℕ := fun k => (M - 1 - k).toNat
      have hinj : Set.InjOn g (SR_mid : Set ℤ) := by
        intro a ha b hb hab
        have ha1 : a < M := (Finset.mem_filter.mp ha).2
        have hb1 : b < M := (Finset.mem_filter.mp hb).2
        dsimp only [g] at hab
        omega
      have hterm : ∑ k ∈ SR_mid, (rx d (k : ℝ)) ^ (-(6 : ℝ) / 5) ≤
          ∑ k ∈ SR_mid, ((g k + 1 : ℝ) ^ (-(6 : ℝ) / 5)) := by
        apply Finset.sum_le_sum
        intro k hk
        have ⟨hkR, hkM⟩ := Finset.mem_filter.mp hk
        have hk_gt : d / 2 < (k : ℝ) := (Finset.mem_filter.mp hkR).2
        have hM_sub_nn : 0 ≤ M - 1 - k := by omega
        have hg_eq : (g k : ℝ) = (M : ℝ) - 1 - (k : ℝ) := by
          have : ((M - 1 - k).toNat : ℤ) = M - 1 - k := Int.toNat_of_nonneg hM_sub_nn
          have : ((g k : ℤ) : ℝ) = ((M - 1 - k : ℤ) : ℝ) := by exact_mod_cast this
          push_cast at this
          linarith
        have hle_rx : (g k + 1 : ℝ) ≤ rx d (k : ℝ) := by
          unfold rx
          have h1 : max (k : ℝ) 0 = (k : ℝ) := max_eq_left (by linarith)
          have h2 : max (d - (k : ℝ)) 0 = d - (k : ℝ) := max_eq_left (by linarith)
          rw [h1, h2, min_eq_right (by linarith)]
          linarith
        exact Real.rpow_le_rpow_of_nonpos (by positivity) hle_rx (by norm_num)
      calc ∑ k ∈ SR_mid, (rx d (k : ℝ)) ^ (-(6 : ℝ) / 5)
          ≤ ∑ k ∈ SR_mid, ((g k + 1 : ℝ) ^ (-(6 : ℝ) / 5)) := hterm
        _ = ∑ n ∈ SR_mid.image g, ((n + 1 : ℝ) ^ (-(6 : ℝ) / 5)) :=
              (Finset.sum_image (f := fun n : ℕ => ((n + 1 : ℝ) ^ (-(6 : ℝ) / 5))) hinj).symm
        _ ≤ S65 := eq22_summable_6_5.sum_le_tsum (SR_mid.image g)
              (fun n _ => Real.rpow_nonneg (by positivity) _)
    linarith
  linarith

/-! ## Section 3b: Convergent Sums, `w₆` Equivalence, and Young Absorption -/

/-- General convergent sum `∑_{k ∈ S} (rx d k)^(-α) ≤ 2 * (S_α + 9)` for any `α > 0`
with `Summable (fun n : ℕ => (n + 1 : ℝ) ^ (-α))` and `S ⊆ [-7, d + 7]`. -/
theorem sum_rx_neg_rpow_le_const {d α : ℝ} (hd : 100 < d) (hα : 0 < α)
    (hsum : Summable (fun n : ℕ => ((n + 1 : ℝ) ^ (-α)))) :
    let Sα : ℝ := ∑' n : ℕ, ((n + 1 : ℝ) ^ (-α))
    ∀ (S : Finset ℤ), (∀ k ∈ S, -7 ≤ k ∧ (k : ℝ) ≤ d + 7) →
      ∑ k ∈ S, (rx d (k : ℝ)) ^ (-α) ≤ 2 * (Sα + 9) := by
  intro Sα S hS
  have hSα_nn : 0 ≤ Sα := tsum_nonneg (fun n => Real.rpow_nonneg (by positivity) _)
  let SL := S.filter (fun k : ℤ => (k : ℝ) ≤ d / 2)
  let SR := S.filter (fun k : ℤ => d / 2 < (k : ℝ))
  have hunion : S = SL ∪ SR := by
    ext k; simp only [SL, SR, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hk
      by_cases h : (k : ℝ) ≤ d / 2
      · exact Or.inl ⟨hk, h⟩
      · exact Or.inr ⟨hk, lt_of_not_ge h⟩
    · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
  have hdisj : Disjoint SL SR := by
    rw [Finset.disjoint_filter]; intro k _ h1 h2; linarith
  rw [hunion, Finset.sum_union hdisj]
  have hSL_bound : ∑ k ∈ SL, (rx d (k : ℝ)) ^ (-α) ≤ Sα + 7 := by
    let SL_neg := SL.filter (fun k : ℤ => k < 0)
    let SL_pos := SL.filter (fun k : ℤ => 0 ≤ k)
    have hu : SL = SL_neg ∪ SL_pos := by
      ext k; simp only [SL_neg, SL_pos, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hk; rcases lt_or_ge k 0 with h | h <;> [left; right] <;> exact ⟨hk, h⟩
      · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
    have hd' : Disjoint SL_neg SL_pos := by
      rw [Finset.disjoint_filter]; intro k _ h1 h2; omega
    rw [hu, Finset.sum_union hd']
    have hneg : ∑ k ∈ SL_neg, (rx d (k : ℝ)) ^ (-α) ≤ 7 := by
      have hcard : SL_neg.card ≤ 7 := by
        have hsub : SL_neg ⊆ Finset.Icc (-7 : ℤ) (-1) := by
          intro k hk
          have ⟨h1, h2⟩ := Finset.mem_filter.mp hk
          have ⟨h3, _⟩ := Finset.mem_filter.mp h1
          exact Finset.mem_Icc.mpr ⟨(hS k h3).1, by omega⟩
        calc SL_neg.card ≤ (Finset.Icc (-7 : ℤ) (-1)).card := Finset.card_le_card hsub
          _ = 7 := by decide
      calc ∑ k ∈ SL_neg, (rx d (k : ℝ)) ^ (-α)
          ≤ ∑ _k ∈ SL_neg, (1 : ℝ) := by
            apply Finset.sum_le_sum; intro k _
            calc (rx d (k : ℝ)) ^ (-α) ≤ (rx d (k : ℝ)) ^ (0 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (one_le_rx d _) (by linarith)
              _ = 1 := Real.rpow_zero _
        _ = (SL_neg.card : ℝ) := by simp
        _ ≤ 7 := by exact_mod_cast hcard
    have hpos : ∑ k ∈ SL_pos, (rx d (k : ℝ)) ^ (-α) ≤ Sα := by
      let f : ℤ → ℕ := Int.toNat
      have hinj : Set.InjOn f (SL_pos : Set ℤ) := by
        intro a ha b hb hab
        have ha0 : 0 ≤ a := (Finset.mem_filter.mp ha).2
        have hb0 : 0 ≤ b := (Finset.mem_filter.mp hb).2
        dsimp only [f] at hab; omega
      have heq_sum : ∑ k ∈ SL_pos, (rx d (k : ℝ)) ^ (-α) =
          ∑ n ∈ SL_pos.image f, ((n + 1 : ℝ) ^ (-α)) := by
        rw [Finset.sum_image (f := fun n : ℕ => ((n + 1 : ℝ) ^ (-α))) hinj]
        apply Finset.sum_congr rfl
        intro k hk
        have ⟨hkL, hk0⟩ := Finset.mem_filter.mp hk
        have hle_half : (k : ℝ) ≤ d / 2 := (Finset.mem_filter.mp hkL).2
        have hk_real : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
        have hrx_eq : rx d (k : ℝ) = (f k + 1 : ℝ) := by
          unfold rx
          rw [max_eq_left hk_real, max_eq_left (by linarith), min_eq_left (by linarith)]
          have hf_eq : (f k : ℝ) = (k : ℝ) := by
            have : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0
            exact_mod_cast this
          linarith
        rw [hrx_eq]
      rw [heq_sum]
      exact hsum.sum_le_tsum (SL_pos.image f) (fun n _ => Real.rpow_nonneg (by positivity) _)
    linarith
  have hSR_bound : ∑ k ∈ SR, (rx d (k : ℝ)) ^ (-α) ≤ Sα + 9 := by
    set M : ℤ := ⌈d⌉
    have hM_ge : d ≤ (M : ℝ) := Int.le_ceil d
    have hM_lt : (M : ℝ) < d + 1 := Int.ceil_lt_add_one d
    let SR_hi := SR.filter (fun k : ℤ => M ≤ k)
    let SR_mid := SR.filter (fun k : ℤ => k < M)
    have hu : SR = SR_hi ∪ SR_mid := by
      ext k; simp only [SR_hi, SR_mid, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hk; rcases le_or_gt M k with h | h <;> [left; right] <;> exact ⟨hk, h⟩
      · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
    have hd' : Disjoint SR_hi SR_mid := by
      rw [Finset.disjoint_filter]; intro k _ h1 h2; omega
    rw [hu, Finset.sum_union hd']
    have hhi : ∑ k ∈ SR_hi, (rx d (k : ℝ)) ^ (-α) ≤ 8 := by
      have hcard : SR_hi.card ≤ 8 := by
        have hsub : SR_hi ⊆ Finset.Icc M (M + 7) := by
          intro k hk
          have ⟨h1, h2⟩ := Finset.mem_filter.mp hk
          have ⟨h3, _⟩ := Finset.mem_filter.mp h1
          have hkd : (k : ℝ) ≤ d + 7 := (hS k h3).2
          have : k ≤ M + 7 := by
            have : (k : ℝ) ≤ ((M + 7 : ℤ) : ℝ) := by push_cast; linarith
            exact_mod_cast this
          exact Finset.mem_Icc.mpr ⟨h2, this⟩
        calc SR_hi.card ≤ (Finset.Icc M (M + 7)).card := Finset.card_le_card hsub
          _ = 8 := by rw [Int.card_Icc]; omega
      calc ∑ k ∈ SR_hi, (rx d (k : ℝ)) ^ (-α)
          ≤ ∑ _k ∈ SR_hi, (1 : ℝ) := by
            apply Finset.sum_le_sum; intro k _
            calc (rx d (k : ℝ)) ^ (-α) ≤ (rx d (k : ℝ)) ^ (0 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (one_le_rx d _) (by linarith)
              _ = 1 := Real.rpow_zero _
        _ = (SR_hi.card : ℝ) := by simp
        _ ≤ 8 := by exact_mod_cast hcard
    have hmid : ∑ k ∈ SR_mid, (rx d (k : ℝ)) ^ (-α) ≤ Sα := by
      let g : ℤ → ℕ := fun k => (M - 1 - k).toNat
      have hinj : Set.InjOn g (SR_mid : Set ℤ) := by
        intro a ha b hb hab
        have ha1 : a < M := (Finset.mem_filter.mp ha).2
        have hb1 : b < M := (Finset.mem_filter.mp hb).2
        dsimp only [g] at hab; omega
      have hterm : ∑ k ∈ SR_mid, (rx d (k : ℝ)) ^ (-α) ≤
          ∑ k ∈ SR_mid, ((g k + 1 : ℝ) ^ (-α)) := by
        apply Finset.sum_le_sum
        intro k hk
        have ⟨hkR, hkM⟩ := Finset.mem_filter.mp hk
        have hk_gt : d / 2 < (k : ℝ) := (Finset.mem_filter.mp hkR).2
        have hM_sub_nn : 0 ≤ M - 1 - k := by omega
        have hg_eq : (g k : ℝ) = (M : ℝ) - 1 - (k : ℝ) := by
          have : ((M - 1 - k).toNat : ℤ) = M - 1 - k := Int.toNat_of_nonneg hM_sub_nn
          have : ((g k : ℤ) : ℝ) = ((M - 1 - k : ℤ) : ℝ) := by exact_mod_cast this
          push_cast at this; linarith
        have hle_rx : (g k + 1 : ℝ) ≤ rx d (k : ℝ) := by
          unfold rx
          rw [max_eq_left (by linarith), max_eq_left (by linarith), min_eq_right (by linarith)]
          linarith
        exact Real.rpow_le_rpow_of_nonpos (by positivity) hle_rx (by linarith)
      calc ∑ k ∈ SR_mid, (rx d (k : ℝ)) ^ (-α)
          ≤ ∑ k ∈ SR_mid, ((g k + 1 : ℝ) ^ (-α)) := hterm
        _ = ∑ n ∈ SR_mid.image g, ((n + 1 : ℝ) ^ (-α)) :=
              (Finset.sum_image (f := fun n : ℕ => ((n + 1 : ℝ) ^ (-α))) hinj).symm
        _ ≤ Sα := hsum.sum_le_tsum (SR_mid.image g) (fun n _ => Real.rpow_nonneg (by positivity) _)
    linarith
  linarith

/-- Two-sided equivalence `rx(x)^(2/5) / 3 ≤ w₆(x) ≤ rx(x)^(2/5)` for `d > 100`. -/
theorem w6_equiv_rx {d x : ℝ} (hd : 100 < d) :
    (rx d x) ^ ((2 : ℝ) / 5) / 3 ≤ w6 d x ∧ w6 d x ≤ (rx d x) ^ ((2 : ℝ) / 5) := by
  have hd_pos : 0 < d := by linarith
  have hr_pos : 0 < rx d x := rx_pos d x
  have hr_ge1 : 1 ≤ rx d x := one_le_rx d x
  constructor
  · have h1 := Real.rpow_le_rpow (div_nonneg hr_pos.le (by norm_num))
      (rx_div_six_le_h6 (x := x) hd) (by norm_num : (0 : ℝ) ≤ 2 / 5)
    have h6p : (6 : ℝ) ^ ((2 : ℝ) / 5) ≤ 3 :=
      le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num)
        (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]; norm_num)
    have hdiv : (rx d x / 6) ^ ((2 : ℝ) / 5) = (rx d x) ^ ((2 : ℝ) / 5) / 6 ^ ((2 : ℝ) / 5) :=
      Real.div_rpow hr_pos.le (by norm_num) _
    have hle : (rx d x) ^ ((2 : ℝ) / 5) / 3 ≤ (rx d x) ^ ((2 : ℝ) / 5) / 6 ^ ((2 : ℝ) / 5) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hr_pos.le _)
        (Real.rpow_pos_of_pos (by norm_num) _) h6p
    exact le_trans hle (hdiv ▸ h1)
  · have hh_le : h6 d x ≤ rx d x := by
      unfold h6
      have hz0 := zeta6_nonneg x
      have hz1 := zeta6_le_one x
      have hzd0 := zeta6_nonneg (d - x)
      have hzd1 := zeta6_le_one (d - x)
      by_cases hx0 : x ≤ 4
      · rw [zeta6_eq_zero_of_le_four hx0]; simpa using hr_ge1
      · push Not at hx0
        by_cases hxd : d - 4 ≤ x
        · rw [zeta6_eq_zero_of_le_four (x := d - x) (by linarith)]; simpa using hr_ge1
        · push Not at hxd
          have hprod : x * (d - x) / d ≤ min x (d - x) := by
            apply le_min
            · rw [div_le_iff₀ hd_pos]; nlinarith
            · rw [div_le_iff₀ hd_pos]; nlinarith
          have hzz_le : zeta6 x * zeta6 (d - x) ≤ 1 := by nlinarith
          have hprod_nn : 0 ≤ x * (d - x) / d := div_nonneg (by nlinarith) hd_pos.le
          have hrx_eq : rx d x = 1 + min x (d - x) := by
            unfold rx
            rw [max_eq_left (by linarith), max_eq_left (by linarith)]
          rw [hrx_eq]
          have : zeta6 x * zeta6 (d - x) * x * (d - x) / d =
              (zeta6 x * zeta6 (d - x)) * (x * (d - x) / d) := by ring
          rw [this]; nlinarith
    exact Real.rpow_le_rpow (one_le_h6 hd_pos |>.trans' zero_le_one) hh_le (by norm_num)

/-- **Young `(4, 4/3)` absorption step**:
for any `C_A, c₁, c₂, W, h, D > 0` with `m ≥ c₂ * h^6 / W`,
`C_A * W^(-3) * h^4 * D^(1/4) ≤ (c₁ / 2) * m * D + C_A^(4/3) / ((c₁ * c₂)^(1/3)) * W^(-11/3) * h^(10/3)`. -/
theorem eq22_cell_absorption {C_A c₁ c₂ W h D m : ℝ}
    (hCA : 0 ≤ C_A) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hW : 0 < W)
    (hh : 0 < h) (hD : 0 ≤ D) (hm : c₂ * h ^ 6 / W ≤ m) :
    C_A * W ^ (-3 : ℝ) * h ^ 4 * D ^ ((1 : ℝ) / 4) ≤
      (c₁ / 2) * m * D +
        (3 / 4) * (C_A ^ ((4 : ℝ) / 3) / (2 * c₁ * c₂) ^ ((1 : ℝ) / 3)) *
          W ^ (-(11 : ℝ) / 3) * h ^ ((10 : ℝ) / 3) := by
  set α : ℝ := (2 * c₁ * c₂ * h ^ 6 / W) ^ ((1 : ℝ) / 4)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (by positivity) _
  set a : ℝ := α * D ^ ((1 : ℝ) / 4)
  set b : ℝ := (C_A * W ^ (-3 : ℝ) * h ^ 4) / α
  have ha_nn : 0 ≤ a := mul_nonneg hα_pos.le (Real.rpow_nonneg hD _)
  have hb_nn : 0 ≤ b := div_nonneg (mul_nonneg (mul_nonneg hCA (Real.rpow_nonneg hW.le _)) (pow_nonneg hh.le 4)) hα_pos.le
  have hy := eq22_young_4_4_3 ha_nn hb_nn
  have hab : a * b = C_A * W ^ (-3 : ℝ) * h ^ 4 * D ^ ((1 : ℝ) / 4) := by
    dsimp only [a, b]; field_simp [hα_pos.ne']
  have ha4 : a ^ 4 / 4 = (c₁ / 2) * (c₂ * h ^ 6 / W) * D := by
    have hα4 : α ^ 4 = 2 * c₁ * c₂ * h ^ 6 / W := by
      dsimp only [α]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * c₁ * c₂ * h ^ 6 / W)]
      norm_num
    have hD4 : (D ^ ((1 : ℝ) / 4)) ^ 4 = D := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hD]; norm_num
    dsimp only [a]
    rw [mul_pow, hα4, hD4]; ring
  have hb43 : b ^ ((4 : ℝ) / 3) =
      (C_A ^ ((4 : ℝ) / 3) / (2 * c₁ * c₂) ^ ((1 : ℝ) / 3)) *
        W ^ (-(11 : ℝ) / 3) * h ^ ((10 : ℝ) / 3) := by
    dsimp only [b, α]
    rw [Real.div_rpow (by positivity) (by positivity)]
    have hα43 : ((2 * c₁ * c₂ * h ^ 6 / W) ^ ((1 : ℝ) / 4)) ^ ((4 : ℝ) / 3) =
        (2 * c₁ * c₂) ^ ((1 : ℝ) / 3) * h ^ (2 : ℝ) * W ^ (-(1 : ℝ) / 3) := by
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * c₁ * c₂ * h ^ 6 / W)]
      rw [show (1 : ℝ) / 4 * (4 / 3) = 1 / 3 by norm_num]
      rw [Real.div_rpow (by positivity) hW.le,
          Real.mul_rpow (by positivity) (pow_nonneg hh.le 6),
          div_eq_mul_inv, ← Real.rpow_neg hW.le]
      have hh6 : (h ^ 6) ^ ((1 : ℝ) / 3) = h ^ (2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]; norm_num
      rw [hh6]; ring
    have hnum : (C_A * W ^ (-3 : ℝ) * h ^ 4) ^ ((4 : ℝ) / 3) =
        C_A ^ ((4 : ℝ) / 3) * W ^ (-4 : ℝ) * h ^ ((16 : ℝ) / 3) := by
      rw [Real.mul_rpow (by positivity) (pow_nonneg hh.le 4),
          Real.mul_rpow hCA (Real.rpow_nonneg hW.le _)]
      have hW4 : (W ^ (-3 : ℝ)) ^ ((4 : ℝ) / 3) = W ^ (-4 : ℝ) := by
        rw [← Real.rpow_mul hW.le]; norm_num
      have hh16 : (h ^ 4) ^ ((4 : ℝ) / 3) = h ^ ((16 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]; norm_num
      rw [hW4, hh16]
    rw [hnum, hα43]
    have hWcomb : W ^ (-4 : ℝ) / W ^ (-(1 : ℝ) / 3) = W ^ (-(11 : ℝ) / 3) := by
      rw [← Real.rpow_sub hW]; norm_num
    have hhcomb : h ^ ((16 : ℝ) / 3) / h ^ (2 : ℝ) = h ^ ((10 : ℝ) / 3) := by
      rw [← Real.rpow_sub hh]; norm_num
    have h2c_pos : 0 < 2 * c₁ * c₂ := by positivity
    rw [← hWcomb, ← hhcomb]
    field_simp [(Real.rpow_pos_of_pos h2c_pos _).ne',
                (Real.rpow_pos_of_pos hW _).ne',
                (Real.rpow_pos_of_pos hh _).ne']
  have hmono : (c₁ / 2) * (c₂ * h ^ 6 / W) * D ≤ (c₁ / 2) * m * D := by
    have h1 : (c₁ / 2) * (c₂ * h ^ 6 / W) ≤ (c₁ / 2) * m :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    exact mul_le_mul_of_nonneg_right h1 hD
  rw [← hab]
  calc a * b ≤ a ^ 4 / 4 + 3 * b ^ ((4 : ℝ) / 3) / 4 := hy
    _ = (c₁ / 2) * (c₂ * h ^ 6 / W) * D + (3 / 4) * b ^ ((4 : ℝ) / 3) := by rw [ha4]; ring
    _ ≤ (c₁ / 2) * m * D + (3 / 4) * b ^ ((4 : ℝ) / 3) := by linarith
    _ = _ := by rw [hb43]; ring

/-! ## Section 4: Planar Trace Integral Bound -/

/-- Full 2D trace integral upper bound:
`∫ x in (-3)..(d + 3), ∫ y in (-w₆(x))..(w₆(x)), (T₆_xx + T₆_yy) ≤ √2 * d + C_trace`. -/
theorem eq21_trace_integral_le {d : ℝ} (hd : 100 < d) :
    ∃ C_trace : ℝ, 0 ≤ C_trace ∧
      ∫ x in (-3 : ℝ)..(d + 3),
        (∫ y in (-w6 d x)..(w6 d x), (T6_xx d x y + T6_yy d x y)) ≤
        Real.sqrt 2 * d + C_trace := by
  have hd_pos : 0 < d := by linarith
  -- Pointwise in x: ∫_y trace ≤ √2 * chi6 d x * (1 + (w6' d x)^2 / 2)
  -- Since chi6 ≤ 1, on [-3, d + 3] this is ≤ √2 + (√2 / 2) * (w6' d x)^2
  -- And (w6' d x)^2 ≤ 400 * (rx d x)^(-6/5)
  -- Integrate over [-3, d + 3]: √2 * (d + 6) + (√2 / 2) * 400 * ∫ (rx d x)^(-6/5)
  set C_tr : ℝ := Real.sqrt 2 * 6 + 200 * Real.sqrt 2 * 16
  refine ⟨C_tr, by positivity, ?_⟩
  have hcont_g6 : Continuous g6 := continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_g6 x).continuousAt)
  have hcont_chi6 : Continuous (chi6 d) :=
    continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_chi6 d x).continuousAt)
  have hcont_w6 : Continuous (w6 d) :=
    continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_w6 hd_pos x).continuousAt)
  have hcont_w6' : Continuous (w6' d) :=
    continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_w6' hd_pos x).continuousAt)
  -- Upper bound function f(x) = √2 * (1 + 200 * rx(x)^(-6/5))
  have hrx_bound : ∀ x : ℝ, (w6' d x) ^ 2 ≤ 400 * (rx d x) ^ (-(6 : ℝ) / 5) := by
    intro x
    have h1 := abs_w6'_le_decay hd (x := x)
    have hsq : |w6' d x| ^ 2 ≤ (20 * (rx d x) ^ (-(3 : ℝ) / 5)) ^ 2 := by
      have hnn : 0 ≤ 20 * (rx d x) ^ (-(3 : ℝ) / 5) := by
        exact mul_nonneg (by norm_num) (Real.rpow_nonneg (rx_pos d x).le _)
      nlinarith [abs_nonneg (w6' d x)]
    rw [sq_abs, mul_pow] at hsq
    have hrpow : ((rx d x) ^ (-(3 : ℝ) / 5)) ^ 2 = (rx d x) ^ (-(6 : ℝ) / 5) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (rx_pos d x).le]; norm_num
    rw [hrpow] at hsq
    linarith
  have hpoint_x : ∀ x ∈ Set.Icc (-3 : ℝ) (d + 3),
      ∫ y in (-w6 d x)..(w6 d x), (T6_xx d x y + T6_yy d x y) ≤
        Real.sqrt 2 * (1 + 200 * (rx d x) ^ (-(6 : ℝ) / 5)) := by
    intro x _
    have ht := trace_integral_x_le hd_pos x
    have hchi1 : chi6 d x ≤ 1 := chi6_le_one d x
    have hchi0 : 0 ≤ chi6 d x := chi6_nonneg d x
    have hfac_le : Real.sqrt 2 * chi6 d x ≤ Real.sqrt 2 := by
      nlinarith [Real.sqrt_nonneg 2]
    have hw' := hrx_bound x
    calc ∫ y in (-w6 d x)..(w6 d x), (T6_xx d x y + T6_yy d x y)
        ≤ Real.sqrt 2 * chi6 d x * (1 + (w6' d x) ^ 2 / 2) := ht
      _ ≤ Real.sqrt 2 * (1 + (w6' d x) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hfac_le (by positivity)
      _ ≤ Real.sqrt 2 * (1 + 200 * (rx d x) ^ (-(6 : ℝ) / 5)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg 2)
          linarith
  -- Bound ∫_{-3}^{d+3} (rx d x)^(-6/5) dx ≤ 16 via left and right halves
  have hrx_int_le : ∫ x in (-3 : ℝ)..(d + 3), (rx d x) ^ (-(6 : ℝ) / 5) ≤ 16 := by
    have hcont_rx : Continuous (fun x => (rx d x) ^ (-(6 : ℝ) / 5)) := by
      apply Continuous.rpow_const
      · unfold rx; continuity
      · intro x; left; exact (rx_pos d x).ne'
    have hsplit : ∫ x in (-3 : ℝ)..(d + 3), (rx d x) ^ (-(6 : ℝ) / 5) =
        (∫ x in (-3 : ℝ)..(d / 2), (rx d x) ^ (-(6 : ℝ) / 5)) +
        (∫ x in (d / 2)..(d + 3), (rx d x) ^ (-(6 : ℝ) / 5)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (μ := volume) (hcont_rx.intervalIntegrable (-3) (d / 2))
        (hcont_rx.intervalIntegrable (d / 2) (d + 3))).symm
    -- Left half: [-3, 0] + [0, d/2]
    have hL : ∫ x in (-3 : ℝ)..(d / 2), (rx d x) ^ (-(6 : ℝ) / 5) ≤ 8 := by
      have hsp := (intervalIntegral.integral_add_adjacent_intervals
        (μ := volume) (hcont_rx.intervalIntegrable (-3) 0)
        (hcont_rx.intervalIntegrable 0 (d / 2))).symm
      have h1 : ∫ x in (-3 : ℝ)..(0 : ℝ), (rx d x) ^ (-(6 : ℝ) / 5) ≤ 3 := by
        calc ∫ x in (-3 : ℝ)..(0 : ℝ), (rx d x) ^ (-(6 : ℝ) / 5)
            ≤ ∫ _x in (-3 : ℝ)..(0 : ℝ), (1 : ℝ) := by
              apply intervalIntegral.integral_mono_on (by norm_num)
                (hcont_rx.intervalIntegrable _ _) intervalIntegrable_const
              intro x _
              calc (rx d x) ^ (-(6 : ℝ) / 5) ≤ (rx d x) ^ (0 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (one_le_rx d x) (by norm_num)
                _ = 1 := Real.rpow_zero _
          _ = 3 := by norm_num
      have h2 : ∫ x in (0 : ℝ)..(d / 2), (rx d x) ^ (-(6 : ℝ) / 5) ≤ 5 := by
        have hce : ∫ x in (0 : ℝ)..(d / 2), (rx d x) ^ (-(6 : ℝ) / 5) =
            ∫ x in (0 : ℝ)..(d / 2), (x + 1) ^ (-(6 : ℝ) / 5) := by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [Set.uIcc_of_le (by linarith)] at hx
          have hrx_eq : rx d x = x + 1 := by
            unfold rx
            rw [max_eq_left hx.1, max_eq_left (by linarith [hx.2]), min_eq_left (by linarith [hx.2])]
            ring
          dsimp only; rw [hrx_eq]
        rw [hce]
        have hftc : ∫ x in (0 : ℝ)..(d / 2), (x + 1) ^ (-(6 : ℝ) / 5) =
            (-5 * (d / 2 + 1) ^ (-(1 : ℝ) / 5)) - (-5 * (0 + 1 : ℝ) ^ (-(1 : ℝ) / 5)) := by
          apply intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun t : ℝ => -5 * (t + 1) ^ (-(1 : ℝ) / 5))
          · intro x hx
            rw [Set.uIcc_of_le (by linarith)] at hx
            have hp : 0 < x + 1 := by linarith [hx.1]
            have h1' : HasDerivAt (fun t : ℝ => t + 1) 1 x := (hasDerivAt_id x).add_const 1
            have h2' := (h1'.rpow_const (p := -(1 : ℝ) / 5) (Or.inl hp.ne')).const_mul (-5 : ℝ)
            exact h2'.congr_deriv (by
              rw [show (-(1 : ℝ) / 5 - 1) = -(6 : ℝ) / 5 by norm_num]; ring)
          · apply ContinuousOn.intervalIntegrable
            apply ContinuousOn.rpow_const (continuous_id.add continuous_const).continuousOn
            intro x hx
            rw [Set.uIcc_of_le (by linarith)] at hx
            left; show x + 1 ≠ 0; linarith [hx.1]
        rw [hftc, zero_add, Real.one_rpow]
        have hnn : 0 ≤ (d / 2 + 1) ^ (-(1 : ℝ) / 5) := Real.rpow_nonneg (by linarith) _
        linarith
      linarith
    -- Right half: [d/2, d] + [d, d + 3]
    have hR : ∫ x in (d / 2)..(d + 3), (rx d x) ^ (-(6 : ℝ) / 5) ≤ 8 := by
      have hsp := (intervalIntegral.integral_add_adjacent_intervals
        (μ := volume) (hcont_rx.intervalIntegrable (d / 2) d)
        (hcont_rx.intervalIntegrable d (d + 3))).symm
      have h1 : ∫ x in d..(d + 3), (rx d x) ^ (-(6 : ℝ) / 5) ≤ 3 := by
        calc ∫ x in d..(d + 3), (rx d x) ^ (-(6 : ℝ) / 5)
            ≤ ∫ _x in d..(d + 3), (1 : ℝ) := by
              apply intervalIntegral.integral_mono_on (by linarith)
                (hcont_rx.intervalIntegrable _ _) intervalIntegrable_const
              intro x _
              calc (rx d x) ^ (-(6 : ℝ) / 5) ≤ (rx d x) ^ (0 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (one_le_rx d x) (by norm_num)
                _ = 1 := Real.rpow_zero _
          _ = 3 := by norm_num
      have h2 : ∫ x in (d / 2)..d, (rx d x) ^ (-(6 : ℝ) / 5) ≤ 5 := by
        have hce : ∫ x in (d / 2)..d, (rx d x) ^ (-(6 : ℝ) / 5) =
            ∫ x in (d / 2)..d, (d - x + 1) ^ (-(6 : ℝ) / 5) := by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [Set.uIcc_of_le (by linarith)] at hx
          have hrx_eq : rx d x = d - x + 1 := by
            unfold rx
            rw [max_eq_left (by linarith [hx.1]), max_eq_left (by linarith [hx.2]),
                min_eq_right (by linarith [hx.1])]
            ring
          dsimp only; rw [hrx_eq]
        rw [hce]
        have hftc : ∫ x in (d / 2)..d, (d - x + 1) ^ (-(6 : ℝ) / 5) =
            (5 * (d - d + 1) ^ (-(1 : ℝ) / 5)) - (5 * (d - d / 2 + 1) ^ (-(1 : ℝ) / 5)) := by
          apply intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun t : ℝ => 5 * (d - t + 1) ^ (-(1 : ℝ) / 5))
          · intro x hx
            rw [Set.uIcc_of_le (by linarith)] at hx
            have hp : 0 < d - x + 1 := by linarith [hx.2]
            have h1' : HasDerivAt (fun t : ℝ => d - t + 1) (-1) x := by
              have ha := (hasDerivAt_const x d).sub (hasDerivAt_id x)
              exact (ha.add_const 1).congr_deriv (by ring)
            have h2' := (h1'.rpow_const (p := -(1 : ℝ) / 5) (Or.inl hp.ne')).const_mul (5 : ℝ)
            exact h2'.congr_deriv (by
              rw [show (-(1 : ℝ) / 5 - 1) = -(6 : ℝ) / 5 by norm_num]; ring)
          · apply ContinuousOn.intervalIntegrable
            apply ContinuousOn.rpow_const
              ((continuous_const.sub continuous_id).add continuous_const).continuousOn
            intro x hx
            rw [Set.uIcc_of_le (by linarith)] at hx
            left; show d - x + 1 ≠ 0; linarith [hx.2]
        rw [hftc, sub_self, zero_add, Real.one_rpow]
        have hnn : 0 ≤ (d - d / 2 + 1) ^ (-(1 : ℝ) / 5) := Real.rpow_nonneg (by linarith) _
        linarith
      linarith
    linarith
  have hcont_rx : Continuous (fun x => (rx d x) ^ (-(6 : ℝ) / 5)) := by
    apply Continuous.rpow_const
    · unfold rx; continuity
    · intro x; left; exact (rx_pos d x).ne'
  have hcont_rhs : Continuous (fun x => Real.sqrt 2 * (1 + 200 * (rx d x) ^ (-(6 : ℝ) / 5))) :=
    continuous_const.mul (continuous_const.add (continuous_const.mul hcont_rx))
  have hint_lhs : IntervalIntegrable
      (fun x => ∫ y in (-w6 d x)..(w6 d x), (T6_xx d x y + T6_yy d x y))
      volume (-3) (d + 3) := by
    have hcont_lhs : Continuous (fun x => ∫ y in (-w6 d x)..(w6 d x), (T6_xx d x y + T6_yy d x y)) := by
      have hW_pos : 0 < (1 + d / 4) ^ ((2 : ℝ) / 5) := Real.rpow_pos_of_pos (by linarith) _
      set W := (1 + d / 4) ^ ((2 : ℝ) / 5)
      have hce : ∀ x, ∫ y in (-w6 d x)..(w6 d x), (T6_xx d x y + T6_yy d x y) =
          ∫ y in (-W)..W, (T6_xx d x y + T6_yy d x y) := by
        intro x
        have hw_le : w6 d x ≤ W := by
          have h1 : h6 d x ≤ 1 + d / 4 := by
            unfold h6
            have hz0 := zeta6_nonneg x; have hz1 := zeta6_le_one x
            have hzd0 := zeta6_nonneg (d - x); have hzd1 := zeta6_le_one (d - x)
            have hprod_le : x * (d - x) / d ≤ d / 4 := by
              rw [div_le_div_iff₀ hd_pos (by norm_num : (0 : ℝ) < 4)]
              nlinarith [sq_nonneg (x - d / 2)]
            have heq : zeta6 x * zeta6 (d - x) * x * (d - x) / d =
                (zeta6 x * zeta6 (d - x)) * (x * (d - x) / d) := by ring
            rw [heq]
            by_cases hp : 0 ≤ x * (d - x) / d
            · have : zeta6 x * zeta6 (d - x) ≤ 1 := by nlinarith
              nlinarith
            · push Not at hp
              have : 0 ≤ zeta6 x * zeta6 (d - x) := mul_nonneg hz0 hzd0
              nlinarith
          exact Real.rpow_le_rpow (one_le_h6 hd_pos |>.trans' zero_le_one) h1 (by norm_num)
        have hzero : ∀ y, w6 d x ≤ |y| → T6_xx d x y + T6_yy d x y = 0 := by
          intro y hy
          have hge : 1 ≤ |y / w6 d x| := by
            rw [abs_div, abs_of_pos (w6_pos hd_pos), le_div_iff₀ (w6_pos hd_pos)]; linarith
          unfold T6_xx T6_yy
          rw [g6_eq_zero_of_one_le hge]; ring
        have hcont_y : Continuous (fun y => T6_xx d x y + T6_yy d x y) := by
          unfold T6_xx T6_yy
          have := hcont_g6.comp (continuous_id.div_const (w6 d x))
          continuity
        have hsp1 := (intervalIntegral.integral_add_adjacent_intervals
          (μ := volume) (hcont_y.intervalIntegrable (-W) (-w6 d x))
          (hcont_y.intervalIntegrable (-w6 d x) W)).symm
        have hsp2 := (intervalIntegral.integral_add_adjacent_intervals
          (μ := volume) (hcont_y.intervalIntegrable (-w6 d x) (w6 d x))
          (hcont_y.intervalIntegrable (w6 d x) W)).symm
        have hz1 : ∫ y in (-W)..(-w6 d x), (T6_xx d x y + T6_yy d x y) = 0 := by
          calc _ = ∫ _y in (-W)..(-w6 d x), (0 : ℝ) := by
                apply intervalIntegral.integral_congr
                intro y hy; rw [Set.uIcc_of_le (by linarith)] at hy
                exact hzero y (by
                  have hwp : 0 < w6 d x := w6_pos hd_pos
                  rw [abs_of_nonpos (by linarith [hy.2])]
                  linarith [hy.2])
            _ = 0 := by simp
        have hz2 : ∫ y in (w6 d x)..W, (T6_xx d x y + T6_yy d x y) = 0 := by
          calc _ = ∫ _y in (w6 d x)..W, (0 : ℝ) := by
                apply intervalIntegral.integral_congr
                intro y hy; rw [Set.uIcc_of_le hw_le] at hy
                exact hzero y (by
                  have hwp : 0 < w6 d x := w6_pos hd_pos
                  rw [abs_of_nonneg (by linarith [hy.1])]
                  exact hy.1)
            _ = 0 := by simp
        linarith
      simp_rw [hce]
      have hcont_joint : Continuous (fun p : ℝ × ℝ => T6_xx d p.1 p.2 + T6_yy d p.1 p.2) := by
        unfold T6_xx T6_yy
        have hw_ne : ∀ p : ℝ × ℝ, w6 d p.1 ≠ 0 := fun p => (w6_pos hd_pos).ne'
        have hξ : Continuous (fun p : ℝ × ℝ => p.2 / w6 d p.1) :=
          continuous_snd.div (hcont_w6.comp continuous_fst) hw_ne
        have hg : Continuous (fun p : ℝ × ℝ => g6 (p.2 / w6 d p.1)) := hcont_g6.comp hξ
        have hfac : Continuous (fun p : ℝ × ℝ =>
            chi6 d p.1 * (g6 (p.2 / w6 d p.1) / w6 d p.1) / Real.sqrt 2) :=
          ((hcont_chi6.comp continuous_fst).mul (hg.div (hcont_w6.comp continuous_fst) hw_ne)).div_const _
        have hbr : Continuous (fun p : ℝ × ℝ =>
            1 / 2 + (p.2 / w6 d p.1) ^ 2 * (w6' d p.1) ^ 2) :=
          continuous_const.add ((hξ.pow 2).mul ((hcont_w6'.comp continuous_fst).pow 2))
        exact (hfac.mul hbr).add (hfac.mul continuous_const)
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hcont_joint (-W) W
    exact hcont_lhs.intervalIntegrable (-3) (d + 3)
  calc ∫ x in (-3 : ℝ)..(d + 3),
          (∫ y in (-w6 d x)..(w6 d x), (T6_xx d x y + T6_yy d x y))
      ≤ ∫ x in (-3 : ℝ)..(d + 3), Real.sqrt 2 * (1 + 200 * (rx d x) ^ (-(6 : ℝ) / 5)) :=
        intervalIntegral.integral_mono_on (by linarith) hint_lhs
          (hcont_rhs.intervalIntegrable _ _) hpoint_x
    _ = Real.sqrt 2 * (d + 6) +
          200 * Real.sqrt 2 * ∫ x in (-3 : ℝ)..(d + 3), (rx d x) ^ (-(6 : ℝ) / 5) := by
        rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_add intervalIntegrable_const
              ((hcont_rx.intervalIntegrable _ _).const_mul 200),
            intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const]
        simp only [smul_eq_mul]; ring
    _ ≤ Real.sqrt 2 * d + C_tr := by
        dsimp only [C_tr]
        have := mul_le_mul_of_nonneg_left hrx_int_le (by positivity : (0 : ℝ) ≤ 200 * Real.sqrt 2)
        linarith

/-! ## Section 4b: `divA6`, `HasFDerivAt`, and Global Combined Divergence Identity -/

/-- The `C¹` linear functional `(v₁, v₂) ↦ a * v₁ + b * v₂`. -/
def lin2 (a b : ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ

@[simp] lemma lin2_apply (a b : ℝ) (v : ℝ × ℝ) : lin2 a b v = a * v.1 + b * v.2 := by
  simp [lin2]

lemma hasFDerivAt_of_comp_fst {f f' : ℝ → ℝ} (p : ℝ × ℝ) (hf : HasDerivAt f (f' p.1) p.1) :
    HasFDerivAt (fun q : ℝ × ℝ => f q.1) (lin2 (f' p.1) 0) p := by
  have h := hf.comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  exact h.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [lin2_apply])

lemma hasFDerivAt_of_1d_lin2 {f f' : ℝ → ℝ} {g : ℝ × ℝ → ℝ} {a b : ℝ} {p : ℝ × ℝ}
    (hg : HasFDerivAt g (lin2 a b) p) (hf : HasDerivAt f (f' (g p)) (g p)) :
    HasFDerivAt (fun q => f (g q)) (lin2 (f' (g p) * a) (f' (g p) * b)) p := by
  have h := hf.comp_hasFDerivAt p hg
  exact h.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [lin2_apply]; ring)

lemma hasFDerivAt_div2 {f g : ℝ × ℝ → ℝ} {f' g' : ℝ × ℝ →L[ℝ] ℝ} {p : ℝ × ℝ}
    (hf : HasFDerivAt f f' p) (hg : HasFDerivAt g g' p) (hne : g p ≠ 0) :
    HasFDerivAt (fun q => f q / g q) ((g p)⁻¹ • f' - (f p / (g p) ^ 2) • g') p := by
  have hinv : HasFDerivAt (fun q => (g q)⁻¹) (-(g p ^ 2)⁻¹ • g') p := by
    have h := (hasDerivAt_inv hne).comp_hasFDerivAt p hg
    exact h.congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
  have h := hf.mul hinv
  have hfun : (fun q => f q / g q) = (fun q => f q * (g q)⁻¹) := funext fun q => div_eq_mul_inv _ _
  rw [hfun]
  exact h.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [div_eq_mul_inv]; ring)

lemma hasFDerivAt_div_const2 {f : ℝ × ℝ → ℝ} {f' : ℝ × ℝ →L[ℝ] ℝ} {p : ℝ × ℝ}
    (hf : HasFDerivAt f f' p) (c : ℝ) :
    HasFDerivAt (fun q => f q / c) (c⁻¹ • f') p := by
  have h := hf.mul_const c⁻¹
  have hfun : (fun q => f q / c) = (fun q => f q * c⁻¹) := funext fun q => div_eq_mul_inv _ _
  rw [hfun]
  exact h.congr_fderiv (ContinuousLinearMap.ext fun v => by simp)

/-- Scaled coordinate `ξ(x, y) = y / w₆(d, x)` on `ℝ × ℝ`. -/
noncomputable def xi6 (d : ℝ) (p : ℝ × ℝ) : ℝ := p.2 / w6 d p.1

lemma hasFDerivAt_xi6 {d : ℝ} (hd : 0 < d) (p : ℝ × ℝ) :
    HasFDerivAt (xi6 d) (lin2 (-(p.2 * w6' d p.1 / (w6 d p.1) ^ 2)) (1 / w6 d p.1)) p := by
  have hw_ne : w6 d p.1 ≠ 0 := (w6_pos hd).ne'
  have hy : HasFDerivAt (fun q : ℝ × ℝ => q.2) (lin2 0 1) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun v => by simp [lin2_apply])
  have hw : HasFDerivAt (fun q : ℝ × ℝ => w6 d q.1) (lin2 (w6' d p.1) 0) p :=
    hasFDerivAt_of_comp_fst p (hasDerivAt_w6 hd p.1)
  have h := hasFDerivAt_div2 hy hw hw_ne
  exact h.congr_fderiv (ContinuousLinearMap.ext fun v => by
    simp [lin2_apply]; field_simp [hw_ne]; ring)

/-- `x`-partial of `T₆_yy = (3 / (2 √2)) χ (g / w)`. -/
noncomputable def dT6_yy_x (d : ℝ) (p : ℝ × ℝ) : ℝ :=
  let w := w6 d p.1; let w' := w6' d p.1; let ξ := xi6 d p
  (3 / (2 * Real.sqrt 2)) *
    (chi6' d p.1 * (g6 ξ / w) - chi6 d p.1 * (w' / w ^ 2) * (g6 ξ + ξ * g6' ξ))

/-- `y`-partial of `T₆_yy`. -/
noncomputable def dT6_yy_y (d : ℝ) (p : ℝ × ℝ) : ℝ :=
  let w := w6 d p.1; let ξ := xi6 d p
  (3 / (2 * Real.sqrt 2)) * chi6 d p.1 * (g6' ξ / w ^ 2)

/-- `x`-partial of `T₆_xy = -(1 / √2) χ w' (ξ g / w)`. -/
noncomputable def dT6_xy_x (d : ℝ) (p : ℝ × ℝ) : ℝ :=
  let w := w6 d p.1; let w' := w6' d p.1; let w'' := w6'' d p.1; let ξ := xi6 d p
  (-1 / Real.sqrt 2) *
    ((chi6' d p.1 * w' + chi6 d p.1 * w'') * (ξ * g6 ξ / w) -
      chi6 d p.1 * (w' ^ 2 / w ^ 2) * (2 * ξ * g6 ξ + ξ ^ 2 * g6' ξ))

/-- `y`-partial of `T₆_xy`. -/
noncomputable def dT6_xy_y (d : ℝ) (p : ℝ × ℝ) : ℝ :=
  let w := w6 d p.1; let w' := w6' d p.1; let ξ := xi6 d p
  (-1 / Real.sqrt 2) * chi6 d p.1 * (w' / w ^ 2) * (g6 ξ + ξ * g6' ξ)

/-- `x`-partial of `T₆_xx = (1 / (2 √2)) χ (g / w) + (1 / √2) χ w'² (ξ² g / w)`. -/
noncomputable def dT6_xx_x (d : ℝ) (p : ℝ × ℝ) : ℝ :=
  let w := w6 d p.1; let w' := w6' d p.1; let w'' := w6'' d p.1; let ξ := xi6 d p
  (1 / (2 * Real.sqrt 2)) *
      (chi6' d p.1 * (g6 ξ / w) - chi6 d p.1 * (w' / w ^ 2) * (g6 ξ + ξ * g6' ξ)) +
    (1 / Real.sqrt 2) *
      ((chi6' d p.1 * w' ^ 2 + 2 * chi6 d p.1 * w' * w'') * (ξ ^ 2 * g6 ξ / w) -
        chi6 d p.1 * (w' ^ 3 / w ^ 2) * (3 * ξ ^ 2 * g6 ξ + ξ ^ 3 * g6' ξ))

/-- `y`-partial of `T₆_xx`. -/
noncomputable def dT6_xx_y (d : ℝ) (p : ℝ × ℝ) : ℝ :=
  let w := w6 d p.1; let w' := w6' d p.1; let ξ := xi6 d p
  (chi6 d p.1 / Real.sqrt 2) *
    (g6' ξ / (2 * w ^ 2) + w' ^ 2 * (2 * ξ * g6 ξ + ξ ^ 2 * g6' ξ) / w ^ 2)

/-- First component of `div (cof T₆)`: `∂_x T₆_yy - ∂_y T₆_xy`. -/
noncomputable def divA6_1 (d : ℝ) (p : ℝ × ℝ) : ℝ :=
  dT6_yy_x d p - dT6_xy_y d p

/-- Second component of `div (cof T₆)`: `-∂_x T₆_xy + ∂_y T₆_xx`. -/
noncomputable def divA6_2 (d : ℝ) (p : ℝ × ℝ) : ℝ :=
  -dT6_xy_x d p + dT6_xx_y d p

/-- Divergence `div (cof T₆) : ℝ × ℝ → ℝ × ℝ`. -/
noncomputable def divA6 (d : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (divA6_1 d p, divA6_2 d p)

/-- Weak-test function `φ₆` in `ℝ × ℝ` coordinates. -/
noncomputable def phi6_prod (d : ℝ) (p : ℝ × ℝ) : ℝ :=
  phi6 d (WithLp.toLp 2 ![p.1, p.2])

/-- `∂_x (divA6_1) = ∂_xx T₆_yy - ∂_xy T₆_xy`. -/
noncomputable def ddivA6_1_x (d : ℝ) (p : ℝ × ℝ) : ℝ :=
  let w := w6 d p.1; let w' := w6' d p.1; let w'' := w6'' d p.1; let ξ := xi6 d p
  (1 / (2 * Real.sqrt 2)) *
    (3 * chi6'' d p.1 * (g6 ξ / w) - 4 * chi6' d p.1 * (w' / w ^ 2) * B6 ξ -
      chi6 d p.1 * (w'' / w ^ 2) * B6 ξ +
      chi6 d p.1 * (w' ^ 2 / w ^ 3) * Cg6 ξ)

/-- `∂_y (divA6_1)`. -/
noncomputable def ddivA6_1_y (d : ℝ) (p : ℝ × ℝ) : ℝ :=
  let w := w6 d p.1; let w' := w6' d p.1; let ξ := xi6 d p
  (1 / (2 * Real.sqrt 2)) *
    (3 * chi6' d p.1 * (g6' ξ / w ^ 2) - chi6 d p.1 * (w' / w ^ 3) * (2 * g6' ξ + ξ * g6'' ξ))

/-- `∂_x (divA6_2)`. -/
noncomputable def ddivA6_2_x (d : ℝ) (p : ℝ × ℝ) : ℝ :=
  let w := w6 d p.1; let w' := w6' d p.1; let w'' := w6'' d p.1; let w''' := w6''' d p.1
  let ξ := xi6 d p
  (1 / Real.sqrt 2) *
    ((chi6'' d p.1 * w' + 2 * chi6' d p.1 * w'' + chi6 d p.1 * w''') * (ξ * g6 ξ / w) -
      (chi6' d p.1 * w' ^ 2 + chi6 d p.1 * w' * w'') * ((2 * ξ * g6 ξ + ξ ^ 2 * g6' ξ) / w ^ 2) +
      chi6' d p.1 * (g6' ξ / (2 * w ^ 2)) -
      chi6 d p.1 * (w' / w ^ 3) * (g6' ξ + ξ * g6'' ξ / 2))

/-- `∂_y (divA6_2) = ∂_yy T₆_xx - ∂_xy T₆_xy`. -/
noncomputable def ddivA6_2_y (d : ℝ) (p : ℝ × ℝ) : ℝ :=
  let w := w6 d p.1; let w' := w6' d p.1; let w'' := w6'' d p.1; let ξ := xi6 d p
  (1 / Real.sqrt 2) *
    ((chi6' d p.1 * w' + chi6 d p.1 * w'') * (B6 ξ / w ^ 2) +
      chi6 d p.1 * (g6'' ξ / (2 * w ^ 3)))

/-- Exact double-divergence identity: `ddivA6_1_x + ddivA6_2_y = phi6_prod`. -/
theorem ddivA6_sum_eq_phi6 {d : ℝ} (hd : 100 < d) (p : ℝ × ℝ) :
    ddivA6_1_x d p + ddivA6_2_y d p = phi6_prod d p := by
  have hd_pos : 0 < d := by linarith
  have hw_ne : w6 d p.1 ≠ 0 := (w6_pos hd_pos).ne'
  have hs_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hcw : chi6' d p.1 * w6' d p.1 = 0 := by
    by_cases h4 : p.1 ≤ 4 ∨ d - 4 ≤ p.1
    · rw [w6'_eq_zero_outside h4]; ring
    · push Not at h4
      rw [chi6'_eq_zero_on_Icc (by linarith) (by linarith)]; ring
  have hsimp := phi6_eq_simplified hd p.1 p.2
  dsimp only [ddivA6_1_x, ddivA6_2_y, phi6_prod, xi6]
  rw [hsimp]
  field_simp [hw_ne, hs_ne]
  have hzero : w6 d p.1 * chi6' d p.1 * w6' d p.1 = 0 := by
    calc w6 d p.1 * chi6' d p.1 * w6' d p.1
        = w6 d p.1 * (chi6' d p.1 * w6' d p.1) := by ring
      _ = 0 := by rw [hcw]; ring
  have h1 : w6 d p.1 * chi6' d p.1 * w6' d p.1 * B6 (p.2 / w6 d p.1) = 0 := by
    rw [hzero, zero_mul]
  have h2 : w6 d p.1 * chi6' d p.1 * w6' d p.1 * B6 (p.2 * (w6 d p.1)⁻¹) = 0 := by
    rw [hzero, zero_mul]
  simp only [div_eq_mul_inv] at h1 h2 ⊢
  linear_combination 2 * h2 - 4 * h2

/-- Helper: `HasFDerivAt` for `T6_yy`. -/
lemma hasFDerivAt_T6_yy_prod {d : ℝ} (hd : 0 < d) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => T6_yy d q.1 q.2) (lin2 (dT6_yy_x d p) (dT6_yy_y d p)) p := by
  have hw_ne : w6 d p.1 ≠ 0 := (w6_pos hd).ne'
  have hchi := hasFDerivAt_of_comp_fst p (hasDerivAt_chi6 d p.1)
  have hw := hasFDerivAt_of_comp_fst p (hasDerivAt_w6 hd p.1)
  have hg := hasFDerivAt_of_1d_lin2 (hasFDerivAt_xi6 hd p) (hasDerivAt_g6 (xi6 d p))
  have hfrac := hasFDerivAt_div2 hg hw hw_ne
  have hprod := (hchi.mul hfrac).const_mul (3 / (2 * Real.sqrt 2))
  have hfun : (fun q : ℝ × ℝ => T6_yy d q.1 q.2) =
      (fun q : ℝ × ℝ => (3 / (2 * Real.sqrt 2)) * (chi6 d q.1 * (g6 (xi6 d q) / w6 d q.1))) :=
    funext fun q => by unfold T6_yy xi6; ring
  rw [hfun]
  exact hprod.congr_fderiv (ContinuousLinearMap.ext fun v => by
    simp only [lin2_apply, dT6_yy_x, dT6_yy_y, smul_apply, add_apply, sub_apply, smul_eq_mul, xi6]
    field_simp [hw_ne]; ring)

/-- Helper: `HasFDerivAt` for `T6_xy`. -/
lemma hasFDerivAt_T6_xy_prod {d : ℝ} (hd : 0 < d) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => T6_xy d q.1 q.2) (lin2 (dT6_xy_x d p) (dT6_xy_y d p)) p := by
  have hw_ne : w6 d p.1 ≠ 0 := (w6_pos hd).ne'
  have hchi := hasFDerivAt_of_comp_fst p (hasDerivAt_chi6 d p.1)
  have hw := hasFDerivAt_of_comp_fst p (hasDerivAt_w6 hd p.1)
  have hw' := hasFDerivAt_of_comp_fst p (hasDerivAt_w6' hd p.1)
  have hxi := hasFDerivAt_xi6 hd p
  have hg := hasFDerivAt_of_1d_lin2 hxi (hasDerivAt_g6 (xi6 d p))
  have hcw := hchi.mul hw'
  have hnum := hxi.mul hg
  have hfrac := hasFDerivAt_div2 hnum hw hw_ne
  have hprod := (hcw.mul hfrac).const_mul (-(1 / Real.sqrt 2))
  have hfun : (fun q : ℝ × ℝ => T6_xy d q.1 q.2) =
      (fun q : ℝ × ℝ => -(1 / Real.sqrt 2) *
        ((chi6 d q.1 * w6' d q.1) * ((xi6 d q * g6 (xi6 d q)) / w6 d q.1))) :=
    funext fun q => by unfold T6_xy xi6; ring
  rw [hfun]
  exact hprod.congr_fderiv (ContinuousLinearMap.ext fun v => by
    simp only [lin2_apply, dT6_xy_x, dT6_xy_y, smul_apply, add_apply, sub_apply,
      Pi.mul_apply, smul_eq_mul, xi6]
    field_simp [hw_ne]; ring)

/-- Helper: `HasFDerivAt` for `T6_xx`. -/
lemma hasFDerivAt_T6_xx_prod {d : ℝ} (hd : 0 < d) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => T6_xx d q.1 q.2) (lin2 (dT6_xx_x d p) (dT6_xx_y d p)) p := by
  have hw_ne : w6 d p.1 ≠ 0 := (w6_pos hd).ne'
  have hchi := hasFDerivAt_of_comp_fst p (hasDerivAt_chi6 d p.1)
  have hw := hasFDerivAt_of_comp_fst p (hasDerivAt_w6 hd p.1)
  have hw' := hasFDerivAt_of_comp_fst p (hasDerivAt_w6' hd p.1)
  have hxi := hasFDerivAt_xi6 hd p
  have hg := hasFDerivAt_of_1d_lin2 hxi (hasDerivAt_g6 (xi6 d p))
  have h1 := (hchi.mul (hasFDerivAt_div2 hg hw hw_ne)).const_mul (1 / (2 * Real.sqrt 2))
  have hcw2 := hchi.mul (hw'.pow 2)
  have hnum := (hxi.pow 2).mul hg
  have hfrac := hasFDerivAt_div2 hnum hw hw_ne
  have hprod := h1.add ((hcw2.mul hfrac).const_mul (1 / Real.sqrt 2))
  have hfun : (fun q : ℝ × ℝ => T6_xx d q.1 q.2) =
      (fun q : ℝ × ℝ => (1 / (2 * Real.sqrt 2)) * (chi6 d q.1 * (g6 (xi6 d q) / w6 d q.1)) +
        (1 / Real.sqrt 2) *
          ((chi6 d q.1 * w6' d q.1 ^ 2) * ((xi6 d q ^ 2 * g6 (xi6 d q)) / w6 d q.1))) :=
    funext fun q => by unfold T6_xx xi6; ring
  rw [hfun]
  exact hprod.congr_fderiv (ContinuousLinearMap.ext fun v => by
    simp only [lin2_apply, dT6_xx_x, dT6_xx_y, smul_apply, add_apply, sub_apply,
      Pi.mul_apply, smul_eq_mul, xi6]
    have hinv : w6 d p.1 * (w6 d p.1)⁻¹ = 1 := mul_inv_cancel₀ hw_ne
    have h2 : w6 d p.1 ^ 2 * (w6 d p.1)⁻¹ = w6 d p.1 := by
      rw [sq, mul_assoc, hinv, mul_one]
    have h3 : w6 d p.1 ^ 3 * (w6 d p.1)⁻¹ = w6 d p.1 ^ 2 := by
      rw [pow_succ, mul_assoc, hinv, mul_one]
    field_simp [hw_ne]
    simp only [div_eq_mul_inv]
    linear_combination
      (-4 * chi6 d p.1 * p.2 ^ 2 * w6' d p.1 ^ 3 * v.1 * g6 (p.2 * (w6 d p.1)⁻¹)) * h2 +
      (4 * chi6 d p.1 * p.2 * w6' d p.1 ^ 2 * v.2 * g6 (p.2 * (w6 d p.1)⁻¹)) * h3)

/-- Helper: `HasFDerivAt` for `divA6_1`. -/
lemma hasFDerivAt_divA6_1 {d : ℝ} (hd : 0 < d) (p : ℝ × ℝ) :
    HasFDerivAt (divA6_1 d) (lin2 (ddivA6_1_x d p) (ddivA6_1_y d p)) p := by
  have hw_ne : w6 d p.1 ≠ 0 := (w6_pos hd).ne'
  have hchi := hasFDerivAt_of_comp_fst p (hasDerivAt_chi6 d p.1)
  have hchi' := hasFDerivAt_of_comp_fst p (hasDerivAt_chi6' d p.1)
  have hw := hasFDerivAt_of_comp_fst p (hasDerivAt_w6 hd p.1)
  have hw' := hasFDerivAt_of_comp_fst p (hasDerivAt_w6' hd p.1)
  have hxi := hasFDerivAt_xi6 hd p
  have hg := hasFDerivAt_of_1d_lin2 hxi (hasDerivAt_g6 (xi6 d p))
  have hg' := hasFDerivAt_of_1d_lin2 hxi (hasDerivAt_g6' (xi6 d p))
  have h1 := (hchi'.mul (hasFDerivAt_div2 hg hw hw_ne)).const_mul (3 : ℝ)
  have h2 := (hchi.mul (hasFDerivAt_div2 hw' (hw.pow 2) (pow_ne_zero 2 hw_ne))).mul
    (hg.add (hxi.mul hg'))
  have htot := (h1.sub h2).const_mul (1 / (2 * Real.sqrt 2))
  have hfun : divA6_1 d = (fun q : ℝ × ℝ => (1 / (2 * Real.sqrt 2)) *
      (3 * (chi6' d q.1 * (g6 (xi6 d q) / w6 d q.1)) -
        (chi6 d q.1 * (w6' d q.1 / w6 d q.1 ^ 2)) * (g6 (xi6 d q) + xi6 d q * g6' (xi6 d q)))) :=
    funext fun q => by
      unfold divA6_1 dT6_yy_x dT6_xy_y xi6; dsimp only
      have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hwq : w6 d q.1 ≠ 0 := (w6_pos hd).ne'
      field_simp [hs, hwq]; ring
  rw [hfun]
  exact htot.congr_fderiv (ContinuousLinearMap.ext fun v => by
    simp only [lin2_apply, ddivA6_1_x, ddivA6_1_y, B6, Cg6,
      smul_apply, add_apply, sub_apply, Pi.mul_apply, Pi.add_apply, smul_eq_mul, xi6]
    field_simp [hw_ne]; ring)

/-- Helper: `HasFDerivAt` for `divA6_2`. -/
lemma hasFDerivAt_divA6_2 {d : ℝ} (hd : 0 < d) (p : ℝ × ℝ) :
    HasFDerivAt (divA6_2 d) (lin2 (ddivA6_2_x d p) (ddivA6_2_y d p)) p := by
  have hw_ne : w6 d p.1 ≠ 0 := (w6_pos hd).ne'
  have hchi := hasFDerivAt_of_comp_fst p (hasDerivAt_chi6 d p.1)
  have hchi' := hasFDerivAt_of_comp_fst p (hasDerivAt_chi6' d p.1)
  have hw := hasFDerivAt_of_comp_fst p (hasDerivAt_w6 hd p.1)
  have hw' := hasFDerivAt_of_comp_fst p (hasDerivAt_w6' hd p.1)
  have hw'' := hasFDerivAt_of_comp_fst p (hasDerivAt_w6'' hd p.1)
  have hxi := hasFDerivAt_xi6 hd p
  have hg := hasFDerivAt_of_1d_lin2 hxi (hasDerivAt_g6 (xi6 d p))
  have hg' := hasFDerivAt_of_1d_lin2 hxi (hasDerivAt_g6' (xi6 d p))
  have h1 := ((hchi'.mul hw').add (hchi.mul hw'')).mul (hasFDerivAt_div2 (hxi.mul hg) hw hw_ne)
  have h2 := hchi.mul (hasFDerivAt_div2 hg' ((hw.pow 2).const_mul 2)
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hw_ne)))
  have htot := (h1.add h2).const_mul (1 / Real.sqrt 2)
  have hfun : divA6_2 d = (fun q : ℝ × ℝ => (1 / Real.sqrt 2) *
      ((chi6' d q.1 * w6' d q.1 + chi6 d q.1 * w6'' d q.1) * ((xi6 d q * g6 (xi6 d q)) / w6 d q.1) +
        chi6 d q.1 * (g6' (xi6 d q) / (2 * w6 d q.1 ^ 2)))) :=
    funext fun q => by
      unfold divA6_2 dT6_xy_x dT6_xx_y xi6; dsimp only
      have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hwq : w6 d q.1 ≠ 0 := (w6_pos hd).ne'
      field_simp [hs, hwq]; ring
  rw [hfun]
  exact htot.congr_fderiv (ContinuousLinearMap.ext fun v => by
    simp only [lin2_apply, ddivA6_2_x, ddivA6_2_y, B6,
      smul_apply, add_apply, sub_apply, Pi.mul_apply, Pi.add_apply, smul_eq_mul, xi6]
    field_simp [hw_ne]; ring)

/-- Helper: `HasFDerivAt` for `phi6_prod`. -/
lemma hasFDerivAt_phi6_prod {d : ℝ} (hd : 100 < d) (p : ℝ × ℝ) :
    HasFDerivAt (phi6_prod d)
      (lin2 (phi6_dx d (WithLp.toLp 2 ![p.1, p.2])) (phi6_dy d (WithLp.toLp 2 ![p.1, p.2]))) p := by
  have hd_pos : 0 < d := by linarith
  have hw_ne : w6 d p.1 ≠ 0 := (w6_pos hd_pos).ne'
  have hchi := hasFDerivAt_of_comp_fst p (hasDerivAt_chi6 d p.1)
  have hchi'' := hasFDerivAt_of_comp_fst p (hasDerivAt_chi6'' d p.1)
  have hw := hasFDerivAt_of_comp_fst p (hasDerivAt_w6 hd_pos p.1)
  have hw' := hasFDerivAt_of_comp_fst p (hasDerivAt_w6' hd_pos p.1)
  have hw'' := hasFDerivAt_of_comp_fst p (hasDerivAt_w6'' hd_pos p.1)
  have hxi := hasFDerivAt_xi6 hd_pos p
  have hg := hasFDerivAt_of_1d_lin2 hxi (hasDerivAt_g6 (xi6 d p))
  have hg'' := hasFDerivAt_of_1d_lin2 hxi (hasDerivAt_g6'' (xi6 d p))
  have hB := hasFDerivAt_of_1d_lin2 (f' := fun ξ => 2 * g6' ξ + ξ * g6'' ξ) hxi (hasDerivAt_B6 (xi6 d p))
  have hC := hasFDerivAt_of_1d_lin2 hxi (hasDerivAt_Cg6 (xi6 d p))
  have hs_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hw3_ne : (w6 d p.1) ^ 3 ≠ 0 := pow_ne_zero 3 hw_ne
  have hw2_ne : (w6 d p.1) ^ 2 ≠ 0 := pow_ne_zero 2 hw_ne
  have hsimp : ∀ q : ℝ × ℝ, phi6_prod d q =
      (chi6 d q.1 / Real.sqrt 2) * (g6'' (xi6 d q) / (2 * (w6 d q.1) ^ 3)) +
      (3 / (2 * Real.sqrt 2)) * (chi6'' d q.1 * (g6 (xi6 d q) / w6 d q.1)) +
      (1 / (2 * Real.sqrt 2)) * ((chi6 d q.1 * ((w6' d q.1) ^ 2 / (w6 d q.1) ^ 3)) * Cg6 (xi6 d q)) +
      (1 / (2 * Real.sqrt 2)) * ((chi6 d q.1 * (w6'' d q.1 / (w6 d q.1) ^ 2)) * B6 (xi6 d q)) := by
    intro q
    have hs := phi6_eq_simplified hd q.1 q.2
    unfold phi6_prod xi6
    have hwq : w6 d q.1 ≠ 0 := (w6_pos hd_pos).ne'
    dsimp only at hs
    rw [hs]; field_simp [hwq, hs_ne]; ring
  have ht1 := (hasFDerivAt_div_const2 hchi (Real.sqrt 2)).mul
    (hasFDerivAt_div2 hg'' ((hw.pow 3).const_mul 2) (mul_ne_zero (by norm_num) hw3_ne))
  have ht2 := (hchi''.mul (hasFDerivAt_div2 hg hw hw_ne)).const_mul (3 / (2 * Real.sqrt 2))
  have ht3 := ((hchi.mul (hasFDerivAt_div2 (hw'.pow 2) (hw.pow 3) hw3_ne)).mul hC).const_mul
    (1 / (2 * Real.sqrt 2))
  have ht4 := ((hchi.mul (hasFDerivAt_div2 hw'' (hw.pow 2) hw2_ne)).mul hB).const_mul
    (1 / (2 * Real.sqrt 2))
  have htot := ((ht1.add ht2).add ht3).add ht4
  set L : ℝ × ℝ →L[ℝ] ℝ := _
  have hfun : phi6_prod d = (fun q : ℝ × ℝ =>
      (chi6 d q.1 / Real.sqrt 2) * (g6'' (xi6 d q) / (2 * (w6 d q.1) ^ 3)) +
      (3 / (2 * Real.sqrt 2)) * (chi6'' d q.1 * (g6 (xi6 d q) / w6 d q.1)) +
      (1 / (2 * Real.sqrt 2)) * ((chi6 d q.1 * ((w6' d q.1) ^ 2 / (w6 d q.1) ^ 3)) * Cg6 (xi6 d q)) +
      (1 / (2 * Real.sqrt 2)) * ((chi6 d q.1 * (w6'' d q.1 / (w6 d q.1) ^ 2)) * B6 (xi6 d q))) :=
    funext hsimp
  rw [hfun]
  have htot' : HasFDerivAt (phi6_prod d) L p := hfun.symm ▸ htot
  exact htot.congr_fderiv (ContinuousLinearMap.ext fun v => by
    have hdx_d : HasDerivAt (fun x' => phi6_prod d (x', p.2))
        (phi6_dx d (WithLp.toLp 2 ![p.1, p.2])) p.1 := hasDerivAt_phi6_x hd p.1 p.2
    have hdy_d : HasDerivAt (fun y' => phi6_prod d (p.1, y'))
        (phi6_dy d (WithLp.toLp 2 ![p.1, p.2])) p.2 := hasDerivAt_phi6_y hd p.1 p.2
    have hfx : HasDerivAt (fun x' => phi6_prod d (x', p.2)) (L (1, 0)) p.1 := by
      have hi : HasDerivAt (fun x' : ℝ => (x', p.2)) (1, 0) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      exact htot'.comp_hasDerivAt p.1 hi
    have hfy : HasDerivAt (fun y' => phi6_prod d (p.1, y')) (L (0, 1)) p.2 := by
      have hi : HasDerivAt (fun y' : ℝ => (p.1, y')) (0, 1) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      exact htot'.comp_hasDerivAt p.2 hi
    have e1 : L (1, 0) = phi6_dx d (WithLp.toLp 2 ![p.1, p.2]) := hfx.unique hdx_d
    have e2 : L (0, 1) = phi6_dy d (WithLp.toLp 2 ![p.1, p.2]) := hfy.unique hdy_d
    have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hv, map_add, map_smul, map_smul, e1, e2]
    simp [lin2_apply, smul_eq_mul]; ring)

/-- Explicit Fréchet derivative of `combinedField (toP c) (Rc c) (cof T₆) divA6 phi6_prod`. -/
noncomputable def dG6 (d : ℝ) (c : Plane) (Rc : Plane → ℝ) (z : ℝ × ℝ) :
    ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  let cz := toP c
  let α := cz.1 - z.1
  let β := cz.2 - z.2
  let E := energyAt cz (Rc c) z
  let H := cubicFieldAt cz (Rc c) z
  let divA := divA6 d z
  let T := T6_sym d z
  let φ := phi6_prod d z
  let dφx := phi6_dx d (WithLp.toLp 2 ![z.1, z.2])
  let dφy := phi6_dy d (WithLp.toLp 2 ![z.1, z.2])
  let dA_xx_x := dT6_yy_x d z; let dA_xx_y := dT6_yy_y d z
  let dA_xy_x := -dT6_xy_x d z; let dA_xy_y := -dT6_xy_y d z
  let dA_yy_x := dT6_xx_x d z; let dA_yy_y := dT6_xx_y d z
  let row1 := lin2
    (α * divA.1 + (E - 1 / 3) * ddivA6_1_x d z - (dA_xx_x * α + dA_xy_x * β - T.cofactor.xx) +
      (dφx / 6 * H.1 + φ / 6 * (-E + α ^ 2 + β ^ 2)))
    (β * divA.1 + (E - 1 / 3) * ddivA6_1_y d z - (dA_xx_y * α + dA_xy_y * β - T.cofactor.xy) +
      (dφy / 6 * H.1 + φ / 6 * (3 * α * β)))
  let row2 := lin2
    (α * divA.2 + (E - 1 / 3) * ddivA6_2_x d z - (dA_xy_x * α + dA_yy_x * β - T.cofactor.xy) +
      (dφx / 6 * H.2 + φ / 6 * (3 * α * β)))
    (β * divA.2 + (E - 1 / 3) * ddivA6_2_y d z - (dA_xy_y * α + dA_yy_y * β - T.cofactor.yy) +
      (dφy / 6 * H.2 + φ / 6 * (-E + β ^ 2 + α ^ 2)))
  row1.prod row2

/-- **Exact `HasFDerivAt` for `combinedField` with `T₆`, `divA6`, `phi6_prod`.** -/
lemma hasFDerivAt_combinedField6 {d : ℝ} (hd : 100 < d) (c : Plane) (Rc : Plane → ℝ) (z : ℝ × ℝ) :
    HasFDerivAt
      (combinedField (toP c) (Rc c) (fun x => (T6_sym d x).cofactor) (divA6 d) (phi6_prod d))
      (dG6 d c Rc z) z := by
  have hd_pos : 0 < d := by linarith
  let cz := toP c
  have hα : HasFDerivAt (fun q : ℝ × ℝ => cz.1 - q.1) (lin2 (-1) 0) z :=
    ((hasFDerivAt_const cz.1 z).sub (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v => by simp [lin2_apply])
  have hβ : HasFDerivAt (fun q : ℝ × ℝ => cz.2 - q.2) (lin2 0 (-1)) z :=
    ((hasFDerivAt_const cz.2 z).sub (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v => by simp [lin2_apply])
  have hE : HasFDerivAt (energyAt cz (Rc c)) (lin2 (cz.1 - z.1) (cz.2 - z.2)) z := by
    have h := hasFDerivAt_div_const2
      ((hasFDerivAt_const ((Rc c) ^ 2) z).sub ((hα.pow 2).add (hβ.pow 2))) 2
    have hfun : energyAt cz (Rc c) = (fun q : ℝ × ℝ =>
        ((Rc c) ^ 2 - ((cz.1 - q.1) ^ 2 + (cz.2 - q.2) ^ 2)) / 2) :=
      funext fun q => by unfold energyAt; ring
    rw [hfun]
    exact h.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [lin2_apply]; ring)
  have hH1 : HasFDerivAt (fun q => (cubicFieldAt cz (Rc c) q).1)
      (lin2 (-energyAt cz (Rc c) z + (cz.1 - z.1) ^ 2 + (cz.2 - z.2) ^ 2)
            (3 * (cz.1 - z.1) * (cz.2 - z.2))) z := by
    have h := (hE.mul hα).sub (hα.mul (hβ.pow 2))
    have hfun : (fun q => (cubicFieldAt cz (Rc c) q).1) =
        (fun q => energyAt cz (Rc c) q * (cz.1 - q.1) - (cz.1 - q.1) * (cz.2 - q.2) ^ 2) :=
      funext fun q => by simp [cubicFieldAt]
    rw [hfun]
    exact h.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [lin2_apply]; ring)
  have hH2 : HasFDerivAt (fun q => (cubicFieldAt cz (Rc c) q).2)
      (lin2 (3 * (cz.1 - z.1) * (cz.2 - z.2))
            (-energyAt cz (Rc c) z + (cz.2 - z.2) ^ 2 + (cz.1 - z.1) ^ 2)) z := by
    have h := (hE.mul hβ).sub (hβ.mul (hα.pow 2))
    have hfun : (fun q => (cubicFieldAt cz (Rc c) q).2) =
        (fun q => energyAt cz (Rc c) q * (cz.2 - q.2) - (cz.2 - q.2) * (cz.1 - q.1) ^ 2) :=
      funext fun q => by simp [cubicFieldAt]
    rw [hfun]
    exact h.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [lin2_apply]; ring)
  have hAxx := hasFDerivAt_T6_yy_prod hd_pos z
  have hAxy := (hasFDerivAt_T6_xy_prod hd_pos z).neg
  have hAyy := hasFDerivAt_T6_xx_prod hd_pos z
  have hd1 := hasFDerivAt_divA6_1 hd_pos z
  have hd2 := hasFDerivAt_divA6_2 hd_pos z
  have hφ := hasFDerivAt_phi6_prod hd z
  have hG1 := (((hE.sub_const (1 / 3)).mul hd1).sub ((hAxx.mul hα).add (hAxy.mul hβ))).add
    ((hasFDerivAt_div_const2 hφ 6).mul hH1)
  have hG2 := (((hE.sub_const (1 / 3)).mul hd2).sub ((hAxy.mul hα).add (hAyy.mul hβ))).add
    ((hasFDerivAt_div_const2 hφ 6).mul hH2)
  have hprod := hG1.prodMk hG2
  have hfun : combinedField cz (Rc c) (fun x => (T6_sym d x).cofactor) (divA6 d) (phi6_prod d) =
      (fun q => (((energyAt cz (Rc c) q - 1 / 3) * divA6_1 d q -
        (T6_yy d q.1 q.2 * (cz.1 - q.1) + (-T6_xy d q.1 q.2) * (cz.2 - q.2)) +
        phi6_prod d q / 6 * (cubicFieldAt cz (Rc c) q).1),
       ((energyAt cz (Rc c) q - 1 / 3) * divA6_2 d q -
        ((-T6_xy d q.1 q.2) * (cz.1 - q.1) + T6_xx d q.1 q.2 * (cz.2 - q.2)) +
        phi6_prod d q / 6 * (cubicFieldAt cz (Rc c) q).2))) :=
    funext fun q => by simp [combinedField, Sym2x2.mulVec, Sym2x2.cofactor, T6_sym, divA6]
  rw [hfun]
  exact hprod.congr_fderiv (ContinuousLinearMap.ext fun v => by
    ext <;> simp only [dG6, ContinuousLinearMap.prod_apply, lin2_apply,
      add_apply, sub_apply, smul_apply, neg_apply, Pi.neg_apply,
      smul_eq_mul, Sym2x2.cofactor, T6_sym, divA6, cz] <;> ring)

/-- Exact divergence of `dG6`: matches `tr(T₆) + ((R_c² - 1)/3) φ₆ + (1/6) (H_c · ∇φ₆)`. -/
lemma divOf_dG6_eq {d : ℝ} (hd : 100 < d) (c : Plane) (Rc : Plane → ℝ) (z : ℝ × ℝ) :
    TriangleDivergence.divOf (dG6 d c Rc) z =
      (T6_sym d z).trace + ((Rc c) ^ 2 - 1) / 3 * phi6_prod d z +
        ((cubicFieldAt (toP c) (Rc c) z).1 * phi6_dx d (WithLp.toLp 2 ![z.1, z.2]) +
         (cubicFieldAt (toP c) (Rc c) z).2 * phi6_dy d (WithLp.toLp 2 ![z.1, z.2])) / 6 := by
  have h := combinedField_div_eq (toP c) (Rc c) (T6_sym d z)
    (dT6_yy_x d z) (-dT6_xy_y d z) (-dT6_xy_x d z) (dT6_xx_y d z)
    (divA6 d z) (ddivA6_1_x d z) (ddivA6_2_y d z)
    (phi6_prod d z)
    (phi6_dx d (WithLp.toLp 2 ![z.1, z.2]), phi6_dy d (WithLp.toLp 2 ![z.1, z.2]))
    z
    (by simp [divA6, divA6_1, sub_eq_add_neg])
    (by simp [divA6, divA6_2, add_comm])
    (ddivA6_sum_eq_phi6 hd z).symm
  dsimp only [TriangleDivergence.divOf, dG6] at h ⊢
  simp only [ContinuousLinearMap.prod_apply, lin2_apply, mul_one, mul_zero, add_zero, zero_add]
  linarith

/-! ## Section 5a: Support Vanishing and Continuity of `dG6` -/

/-- Nonnegativity of `tr(T₆)`. -/
lemma T6_sym_trace_nonneg {d : ℝ} (hd : 0 < d) (z : ℝ × ℝ) :
    0 ≤ (T6_sym d z).trace := by
  have hχ : 0 ≤ chi6 d z.1 := chi6_nonneg d z.1
  have hg : 0 ≤ g6 (z.2 / w6 d z.1) := g6_nonneg _
  have hw : 0 < w6 d z.1 := w6_pos hd
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  dsimp only [Sym2x2.trace, T6_sym]
  unfold T6_xx T6_yy
  have hfac : 0 ≤ chi6 d z.1 * (g6 (z.2 / w6 d z.1) / w6 d z.1) / Real.sqrt 2 := by positivity
  have hbr : 0 ≤ (1 / 2 + (z.2 / w6 d z.1) ^ 2 * (w6' d z.1) ^ 2) + 3 / 2 := by positivity
  nlinarith

/-- Uniform vanishing of `g6`, `g6'`, `g6''` when `1 ≤ |ξ|`. -/
lemma g6_derivs_zero_of_one_le_abs {ξ : ℝ} (hξ : 1 ≤ |ξ|) :
    g6 ξ = 0 ∧ g6' ξ = 0 ∧ g6'' ξ = 0 := by
  have h0 : hDist ξ = 0 := max_eq_left (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · have hle := g6_le_pow6 ξ; rw [h0] at hle; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hle
    exact le_antisymm hle (g6_nonneg ξ)
  · have hle := abs_g6'_le_pow5 ξ; rw [h0] at hle; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hle
    exact abs_nonpos_iff.mp hle
  · have hle := abs_g6''_le_pow4 ξ; rw [h0] at hle; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hle
    exact abs_nonpos_iff.mp hle

/-- Vanishing of `chi6`, `chi6'`, `chi6''` when `x ≤ -3 ∨ d + 3 ≤ x`. -/
lemma chi6_derivs_zero_outside {d x : ℝ} (hd : 100 < d) (hx : x ≤ -3 ∨ d + 3 ≤ x) :
    chi6 d x = 0 ∧ chi6' d x = 0 ∧ chi6'' d x = 0 :=
  ⟨hx.elim chi6_eq_zero_of_le chi6_eq_zero_of_ge,
    chi6'_eq_zero_outside (by linarith) hx,
    chi6''_eq_zero_outside (by linarith) hx⟩

/-- Outside the support strip `(-3, d+3) × (-w6 d x, w6 d x)`, all fields `T₆, divA6, phi6_prod` vanish. -/
lemma fields6_zero_outside {d : ℝ} (hd : 100 < d) (z : ℝ × ℝ)
    (hout : (z.1 ≤ -3 ∨ d + 3 ≤ z.1) ∨ w6 d z.1 ≤ |z.2|) :
    T6_sym d z = ⟨0, 0, 0⟩ ∧ divA6 d z = 0 ∧ phi6_prod d z = 0 := by
  have hd_pos : 0 < d := by linarith
  have hw_pos : 0 < w6 d z.1 := w6_pos hd_pos
  rcases hout with hx | hy
  · have ⟨hχ, hχ', hχ''⟩ := chi6_derivs_zero_outside hd hx
    refine ⟨?_, ?_, ?_⟩
    · ext <;> simp [T6_sym, T6_xx, T6_xy, T6_yy, hχ]
    · ext <;> simp [divA6, divA6_1, divA6_2, dT6_yy_x, dT6_xy_y, dT6_xy_x, dT6_xx_y, hχ, hχ']
    · dsimp only [phi6_prod]
      rw [phi6_eq_simplified hd z.1 z.2, hχ, hχ'']; ring
  · have hξ : 1 ≤ |z.2 / w6 d z.1| := by
      rw [abs_div, abs_of_pos hw_pos, one_le_div hw_pos]; exact hy
    have ⟨hg, hg', hg''⟩ := g6_derivs_zero_of_one_le_abs hξ
    refine ⟨?_, ?_, ?_⟩
    · ext <;> simp [T6_sym, T6_xx, T6_xy, T6_yy, hg]
    · ext <;> simp [divA6, divA6_1, divA6_2, dT6_yy_x, dT6_xy_y, dT6_xy_x, dT6_xx_y, xi6, hg, hg']
    · dsimp only [phi6_prod]
      rw [phi6_eq_simplified hd z.1 z.2]
      dsimp only [B6, Cg6]
      rw [hg, hg', hg'']; ring

/-- Helper: `combinedField` vanishes wherever `T, divA, φ` vanish. -/
lemma combinedField6_zero_outside {d : ℝ} (hd : 100 < d) (c : Plane) (Rc : Plane → ℝ) (z : ℝ × ℝ)
    (hout : (z.1 ≤ -3 ∨ d + 3 ≤ z.1) ∨ w6 d z.1 ≤ |z.2|) :
    combinedField (toP c) (Rc c) (fun x => (T6_sym d x).cofactor) (divA6 d) (phi6_prod d) z = 0 := by
  have ⟨hT, hdiv, hφ⟩ := fields6_zero_outside hd z hout
  simp [combinedField, hT, hdiv, hφ, Sym2x2.cofactor, Sym2x2.mulVec]

/-! ## Section 5b: Continuity of `dG6` and Instantiation of Global Divergence Identity -/

/-- Continuity of `g6'''` (piecewise polynomial vanishing at `±1`). -/
lemma continuous_g6''' : Continuous g6''' := by
  unfold g6'''
  have hc : Continuous (fun ξ : ℝ =>
      c6 * (-1320 * ξ ^ 3 + 360 * ξ) * (1 - ξ ^ 2) ^ 3) := by fun_prop
  refine hc.if (fun ξ h => ?_) continuous_const
  have h1 : |ξ| = 1 := by
    have hcl : |ξ| ≤ 1 := by
      have : closure {x : ℝ | |x| < 1} ⊆ {x : ℝ | |x| ≤ 1} :=
        closure_minimal (fun x (hx : |x| < 1) => show |x| ≤ 1 from le_of_lt hx)
          (isClosed_le continuous_abs continuous_const)
      exact this h.1
    have hno : ¬ |ξ| < 1 := fun hlt =>
      h.2 (interior_maximal (fun x hx => hx) (isOpen_lt continuous_abs continuous_const) hlt)
    linarith
  have hsq : ξ ^ 2 = 1 := by nlinarith [sq_abs ξ]
  simp [hsq]

/-- Continuity of `chi6'''`. -/
lemma continuous_chi6''' {d : ℝ} : Continuous (chi6''' d) := by
  have hG : Continuous G6 := Differentiable.continuous fun x => (hasDerivAt_G6 x).differentiableAt
  have hg : Continuous g6 := Differentiable.continuous fun x => (hasDerivAt_g6 x).differentiableAt
  have hg' : Continuous g6' := Differentiable.continuous fun x => (hasDerivAt_g6' x).differentiableAt
  have hg'' : Continuous g6'' := Differentiable.continuous fun x => (hasDerivAt_g6'' x).differentiableAt
  unfold chi6'''
  fun_prop

/-- Continuity of `h6'''`. -/
lemma continuous_h6''' {d : ℝ} : Continuous (h6''' d) := by
  have hz : Continuous zeta6 := Differentiable.continuous fun x => (hasDerivAt_zeta6 x).differentiableAt
  have hz' : Continuous zeta6' := Differentiable.continuous fun x => (hasDerivAt_zeta6' x).differentiableAt
  have hz'' : Continuous zeta6'' := Differentiable.continuous fun x => (hasDerivAt_zeta6'' x).differentiableAt
  have hg'' : Continuous g6'' := Differentiable.continuous fun x => (hasDerivAt_g6'' x).differentiableAt
  have hz''' : Continuous zeta6''' := by unfold zeta6'''; fun_prop
  unfold h6'''
  fun_prop

/-- Continuity of `g6`, `chi6`, `w6` and their derivatives up to order 3. -/
lemma continuous_profile6_parts {d : ℝ} (hd : 100 < d) :
    Continuous g6 ∧ Continuous g6' ∧ Continuous g6'' ∧ Continuous g6''' ∧
    Continuous (chi6 d) ∧ Continuous (chi6' d) ∧ Continuous (chi6'' d) ∧ Continuous (chi6''' d) ∧
    Continuous (w6 d) ∧ Continuous (w6' d) ∧ Continuous (w6'' d) ∧ Continuous (w6''' d) := by
  have hd_pos : 0 < d := by linarith
  have hh : Continuous (h6 d) := Differentiable.continuous fun x => (hasDerivAt_h6 d x).differentiableAt
  have hh' : Continuous (h6' d) := Differentiable.continuous fun x => (hasDerivAt_h6' d x).differentiableAt
  have hh'' : Continuous (h6'' d) := Differentiable.continuous fun x => (hasDerivAt_h6'' d x).differentiableAt
  have hh''' : Continuous (h6''' d) := continuous_h6'''
  have hh_ne : ∀ x : ℝ, h6 d x ≠ 0 := fun x => (h6_pos hd_pos).ne'
  have hw''' : Continuous (w6''' d) := by
    unfold w6'''
    have hp1 : Continuous (fun x => (h6 d x) ^ (-(3 : ℝ) / 5)) :=
      hh.rpow_const fun x => Or.inl (hh_ne x)
    have hp2 : Continuous (fun x => (h6 d x) ^ (-(8 : ℝ) / 5)) :=
      hh.rpow_const fun x => Or.inl (hh_ne x)
    have hp3 : Continuous (fun x => (h6 d x) ^ (-(13 : ℝ) / 5)) :=
      hh.rpow_const fun x => Or.inl (hh_ne x)
    exact ((hp1.const_mul (2 / 5 : ℝ)).mul hh''').sub
      (((hp2.const_mul (18 / 25 : ℝ)).mul hh').mul hh'') |>.add
      ((hp3.const_mul (48 / 125 : ℝ)).mul (hh'.pow 3))
  refine ⟨?_, ?_, ?_, continuous_g6''', ?_, ?_, ?_, continuous_chi6''', ?_, ?_, ?_, hw'''⟩
  · exact Differentiable.continuous fun x => (hasDerivAt_g6 x).differentiableAt
  · exact Differentiable.continuous fun x => (hasDerivAt_g6' x).differentiableAt
  · exact Differentiable.continuous fun x => (hasDerivAt_g6'' x).differentiableAt
  · exact Differentiable.continuous fun x => (hasDerivAt_chi6 d x).differentiableAt
  · exact Differentiable.continuous fun x => (hasDerivAt_chi6' d x).differentiableAt
  · exact Differentiable.continuous fun x => (hasDerivAt_chi6'' d x).differentiableAt
  · exact Differentiable.continuous fun x => (hasDerivAt_w6 hd_pos x).differentiableAt
  · exact Differentiable.continuous fun x => (hasDerivAt_w6' hd_pos x).differentiableAt
  · exact Differentiable.continuous fun x => (hasDerivAt_w6'' hd_pos x).differentiableAt

/-- Boundedness of `w6 d` on all of `ℝ` (for `d > 100`). -/
lemma exists_w6_upper_bound {d : ℝ} (hd : 100 < d) :
    ∃ W : ℝ, 0 < W ∧ ∀ x : ℝ, w6 d x ≤ W := by
  refine ⟨(d / 2 + 1) ^ ((2 : ℝ) / 5), by positivity, fun x => ?_⟩
  have hrx := (w6_equiv_rx hd (x := x)).2
  have hrx_pos : 0 < rx d x := by
    unfold rx; positivity
  have hrx_le : rx d x ≤ d / 2 + 1 := by
    unfold rx
    by_cases hx0 : x ≤ 0
    · have : max x 0 = 0 := max_eq_right hx0
      rw [this, min_eq_left (le_max_right _ _)]; linarith
    · by_cases hxd : d ≤ x
      · have : max (d - x) 0 = 0 := max_eq_right (by linarith)
        rw [this, min_eq_right (le_max_right _ _)]; linarith
      · have hm1 : max x 0 = x := max_eq_left (by linarith)
        have hm2 : max (d - x) 0 = d - x := max_eq_left (by linarith)
        rw [hm1, hm2]
        have : min x (d - x) ≤ d / 2 := by
          linarith [min_le_left x (d - x), min_le_right x (d - x)]
        linarith
  calc w6 d x
      ≤ (rx d x) ^ ((2 : ℝ) / 5) := hrx
    _ ≤ (d / 2 + 1) ^ ((2 : ℝ) / 5) :=
        Real.rpow_le_rpow hrx_pos.le hrx_le (by norm_num)

/-- Every convex combination of two points in `closedBall c 1` lies in `closedBall c 1`. -/
lemma dist_seg_le_one {c p q : Plane} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hp : dist c p ≤ 1) (hq : dist c q ≤ 1) :
    dist (WithLp.toLp 2 ![(toP p + t • (toP q - toP p)).1,
                          (toP p + t • (toP q - toP p)).2]) c ≤ 1 := by
  have heq : WithLp.toLp 2 ![(toP p + t • (toP q - toP p)).1,
                            (toP p + t • (toP q - toP p)).2] =
      (1 - t) • p + t • q := by
    ext i; fin_cases i <;> simp [toP, TriangleDivergence.planeEquivProd] <;> ring
  rw [heq]
  have hmem : (1 - t) • p + t • q ∈ Metric.closedBall c 1 :=
    convex_closedBall c 1
      (by rwa [Metric.mem_closedBall, dist_comm])
      (by rwa [Metric.mem_closedBall, dist_comm])
      (sub_nonneg.mpr ht.2) ht.1 (by ring)
  simpa [Metric.mem_closedBall] using hmem

/-- **Instantiation of `DualFanDivergence.global_combined_identity_12_20`** for `(T₆, divA₆, φ₆)`. -/
theorem real_global_combined_identity_12_20_6 {ι : Type u} (p : ι → Plane)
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
          ((cubicFieldAt (toP c) (Rc c) (toP z)).1 * phi6_dx d z +
           (cubicFieldAt (toP c) (Rc c) (toP z)).2 * phi6_dy d z) / 6) ∂volume =
      ∑ e ∈ E, e.a * ∫ t in (0 : ℝ)..1,
        (e.ell * (T6_sym d (γ e t)).quad (toP e.normal) -
          (phi6_prod d (γ e t) / 6) *
            (((cubicFieldAt (toP e.cPlus) (Rc e.cPlus) (γ e t)).1 -
                (cubicFieldAt (toP e.cMinus) (Rc e.cMinus) (γ e t)).1) * (toP e.tau).1 +
             ((cubicFieldAt (toP e.cPlus) (Rc e.cPlus) (γ e t)).2 -
                (cubicFieldAt (toP e.cMinus) (Rc e.cMinus) (γ e t)).2) * (toP e.tau).2)) := by
  intro z₀ R V E γ
  have hR : 0 ≤ R := by dsimp only [R]; linarith
  have hglob := global_combined_identity_12_20 p hlf hcov z₀ R hR
    (T6_sym d) (divA6 d) (phi6_prod d) Rc hRc (fun c => dG6 d c Rc)
    (fun c _ w _ => hasFDerivAt_combinedField6 hd c Rc w)
    (fun c _ => by
      apply Continuous.continuousOn
      have ⟨hg, hg', hg'', hg''', hχ, hχ', hχ'', hχ''', hw, hw', hw'', hw'''⟩ :=
        continuous_profile6_parts hd
      have hw_ne : ∀ q : ℝ × ℝ, w6 d q.1 ≠ 0 := fun q => (w6_pos (by linarith : 0 < d)).ne'
      have hξ : Continuous (xi6 d) := continuous_snd.div (hw.comp continuous_fst) hw_ne
      have hE : Continuous (energyAt (toP c) (Rc c)) := by unfold energyAt; fun_prop
      have hH1 : Continuous (fun q => (cubicFieldAt (toP c) (Rc c) q).1) := by
        simp only [cubicFieldAt]; fun_prop
      have hH2 : Continuous (fun q => (cubicFieldAt (toP c) (Rc c) q).2) := by
        simp only [cubicFieldAt]; fun_prop
      have hB : Continuous (fun q => B6 (xi6 d q)) := by
        unfold B6; exact (hg.comp hξ).add (hξ.mul (hg'.comp hξ))
      have hCg : Continuous (fun q => Cg6 (xi6 d q)) := by
        unfold Cg6
        exact (((hg.comp hξ).const_mul 2).add ((hξ.const_mul 4).mul (hg'.comp hξ))).add
          ((hξ.pow 2).mul (hg''.comp hξ))
      have hB' : Continuous (fun q => B6' (xi6 d q)) := by
        unfold B6'; exact ((hg'.comp hξ).const_mul 2).add (hξ.mul (hg''.comp hξ))
      have hCg' : Continuous (fun q => Cg6' (xi6 d q)) := by
        unfold Cg6'
        exact (((hg'.comp hξ).const_mul 6).add ((hξ.const_mul 6).mul (hg''.comp hξ))).add
          ((hξ.pow 2).mul (hg'''.comp hξ))
      have hφ : Continuous (phi6_prod d) := by
        have : phi6_prod d = fun q =>
            (1 / Real.sqrt 2) * (
              (3 / 2) * chi6'' d q.1 * (g6 (xi6 d q) / w6 d q.1) +
              (chi6 d q.1 / (2 * (w6 d q.1) ^ 3)) *
                (g6'' (xi6 d q) + (w6' d q.1) ^ 2 * Cg6 (xi6 d q) +
                  w6 d q.1 * w6'' d q.1 * B6 (xi6 d q))) :=
          funext fun q => by dsimp only [phi6_prod, xi6]; exact phi6_eq_simplified hd q.1 q.2
        rw [this]
        fun_prop (disch := intro q; first | exact hw_ne q | exact pow_ne_zero _ (hw_ne q) | exact mul_ne_zero (by norm_num) (pow_ne_zero _ (hw_ne q)))
      have hφx : Continuous (fun q : ℝ × ℝ => phi6_dx d (WithLp.toLp 2 ![q.1, q.2])) := by
        unfold phi6_dx; dsimp only; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        fun_prop (disch := intro q; first | exact hw_ne q | exact pow_ne_zero _ (hw_ne q) | exact mul_ne_zero (by norm_num) (pow_ne_zero _ (hw_ne q)))
      have hφy : Continuous (fun q : ℝ × ℝ => phi6_dy d (WithLp.toLp 2 ![q.1, q.2])) := by
        unfold phi6_dy; dsimp only; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        fun_prop (disch := intro q; first | exact hw_ne q | exact pow_ne_zero _ (hw_ne q) | exact mul_ne_zero (by norm_num) (pow_ne_zero _ (hw_ne q)))
      have hlin : ∀ {f g : ℝ × ℝ → ℝ}, Continuous f → Continuous g →
          Continuous (fun q => lin2 (f q) (g q)) := fun hf hg => by
        unfold lin2
        exact (hf.smul continuous_const).add (hg.smul continuous_const)
      have hprod : ∀ {f g : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ)}, Continuous f → Continuous g →
          Continuous (fun q => (f q).prod (g q)) := fun hf hg =>
        (ContinuousLinearMap.prodL (𝕜 := ℝ) (S := ℝ) (E := ℝ × ℝ) (F := ℝ) (G := ℝ)).continuous.comp
          (hf.prodMk hg)
      apply hprod <;> apply hlin <;>
        simp only [Sym2x2.cofactor, T6_sym, T6_xx, T6_xy, T6_yy,
          divA6, divA6_1, divA6_2, dT6_yy_x, dT6_yy_y, dT6_xy_x, dT6_xy_y,
          dT6_xx_x, dT6_xx_y, ddivA6_1_x, ddivA6_1_y, ddivA6_2_x, ddivA6_2_y] <;>
        fun_prop (disch := intro q; first | exact hw_ne q | exact pow_ne_zero _ (hw_ne q) | exact mul_ne_zero (by norm_num) (pow_ne_zero _ (hw_ne q))))
    (fun c hc e he t ht => by
      have hdist_c : R + 1 < dist c z₀ := by
        simpa [Metric.mem_closedBall] using hc
      have hout : ∀ z : ℝ × ℝ, R < dist (WithLp.toLp 2 ![z.1, z.2]) z₀ →
          (z.1 ≤ -3 ∨ d + 3 ≤ z.1) ∨ w6 d z.1 ≤ |z.2| := by
        intro z hz
        by_contra h
        push Not at h
        have h1 : |z.1 - d / 2| ≤ d / 2 + 3 := abs_le.mpr ⟨by linarith [h.1.1], by linarith [h.1.2]⟩
        have h2 : |z.2| ≤ W := (le_of_lt h.2).trans (hW z.1)
        have hdist_le : dist (WithLp.toLp 2 ![z.1, z.2]) z₀ ≤ |z.1 - d / 2| + |z.2| := by
          rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
          simp only [z₀, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sub_zero]
          have hs : Real.sqrt ((z.1 - d / 2) ^ 2 + z.2 ^ 2) ≤
              Real.sqrt ((|z.1 - d / 2| + |z.2|) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [sq_abs (z.1 - d / 2), sq_abs z.2, abs_nonneg (z.1 - d / 2), abs_nonneg z.2])
          rw [Real.sqrt_sq (by positivity)] at hs
          simpa [sq_abs] using hs
        dsimp only [R] at hz
        linarith
      have hdist_le1 : ∀ {x s : Plane}, x ∈ voronoiCell (sites p) s → dist x s ≤ 1 := by
        intro x s hx
        obtain ⟨i, hi⟩ := hcov x
        exact (hx (p i) ⟨i, rfl⟩).trans (by simpa [Metric.mem_closedBall] using hi)
      have hseg_dist : dist (WithLp.toLp 2 ![(toP e.pSite + t • (toP e.qSite - toP e.pSite)).1,
            (toP e.pSite + t • (toP e.qSite - toP e.pSite)).2]) c ≤ 1 := by
        rcases he with rfl | rfl
        · exact dist_seg_le_one ht (hdist_le1 e.cMinus_mem_voronoiCell_p) (hdist_le1 e.cMinus_mem_voronoiCell_q)
        · exact dist_seg_le_one ht (hdist_le1 e.cPlus_mem_voronoiCell_p) (hdist_le1 e.cPlus_mem_voronoiCell_q)
      have hz_far : R < dist (WithLp.toLp 2 ![(toP e.pSite + t • (toP e.qSite - toP e.pSite)).1,
            (toP e.pSite + t • (toP e.qSite - toP e.pSite)).2]) z₀ := by
        set pt : Plane := WithLp.toLp 2 ![(toP e.pSite + t • (toP e.qSite - toP e.pSite)).1,
          (toP e.pSite + t • (toP e.qSite - toP e.pSite)).2]
        have htri : dist c z₀ ≤ dist c pt + dist pt z₀ := dist_triangle c pt z₀
        rw [dist_comm c pt] at htri
        linarith
      exact ⟨combinedField6_zero_outside hd c Rc _ (hout _ hz_far),
             combinedField6_zero_outside hd e.cMinus Rc _ (hout _ hz_far),
             combinedField6_zero_outside hd e.cPlus Rc _ (hout _ hz_far)⟩)
  dsimp only at hglob ⊢
  rw [← hglob]
  apply Finset.sum_congr rfl
  intro c _
  have hfun : (fun z : Plane =>
      (T6_sym d (toP z)).trace + (Rc c ^ 2 - 1) / 3 * phi6_prod d (toP z) +
        ((cubicFieldAt (toP c) (Rc c) (toP z)).1 * phi6_dx d z +
         (cubicFieldAt (toP c) (Rc c) (toP z)).2 * phi6_dy d z) / 6) =
      (fun z : Plane => TriangleDivergence.divOf (dG6 d c Rc) (toP z)) := by
    funext z
    have := divOf_dG6_eq hd c Rc (toP z)
    have hlp : !₂[(toP z).1, (toP z).2] = z := by
      ext i; fin_cases i <;> rfl
    simpa [hlp] using this.symm
  rw [hfun]

/-! ## Section 5c: Energy Surplus & Cubic Jump Bounds -/

/-- Combined pointwise lower bound on `nᵀ T₆(z) n` from `T6_sym_quad_unit` and
`real_eq18_pointwise`: whenever `|y| ≤ w₆(x)` and `z₀ ∈ [-1, 1]`,
`nᵀ T₆(z) n ≥ χ₆(x) ρ₆(z) * (b₆(z) z₀ + (θ_e² + (1 - z₀))/32 - 32 w₆'(x)²)`. -/
theorem T6_sym_quad_ge_surplus {d : ℝ} (hd : 0 < d) {S : Set Plane} (e : VoronoiEdge S)
    {z : Plane} (hy : |z 1| ≤ w6 d (z 0)) {z0 : ℝ} (hz_lo : -1 ≤ z0) (hz_hi : z0 ≤ 1) :
    chi6 d (z 0) * rho6 d z *
      (b6 d e.normal z * z0 + (theta e ^ 2 + (1 - z0)) / 32 - 32 * w6' d (z 0) ^ 2) ≤
      (T6_sym d (toP z)).quad (toP e.normal) := by
  have hunit : e.normal 0 ^ 2 + e.normal 1 ^ 2 = 1 := by
    have h := e.norm_normal
    have hsq : ‖e.normal‖ ^ 2 = 1 := by rw [h]; norm_num
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  rw [T6_sym_quad_unit d e.normal z hunit]
  have hfac : 0 ≤ chi6 d (z 0) * rho6 d z :=
    mul_nonneg (chi6_nonneg d (z 0)) (div_nonneg (g6_nonneg _) (w6_pos hd).le)
  have h18 := real_eq18_pointwise hd e hy hz_lo hz_hi
  have hre : b6 d e.normal z * z0 + (theta e ^ 2 + (1 - z0)) / 32 - 32 * w6' d (z 0) ^ 2 ≤
      (b6 d e.normal z ^ 2 + 1 / 2) / Real.sqrt 2 := by linarith
  calc chi6 d (z 0) * rho6 d z *
        (b6 d e.normal z * z0 + (theta e ^ 2 + (1 - z0)) / 32 - 32 * w6' d (z 0) ^ 2)
      ≤ chi6 d (z 0) * rho6 d z * ((b6 d e.normal z ^ 2 + 1 / 2) / Real.sqrt 2) :=
        mul_le_mul_of_nonneg_left hre hfac
    _ = chi6 d (z 0) * rho6 d z / Real.sqrt 2 * (b6 d e.normal z ^ 2 + 1 / 2) := by ring

/-- Pointwise nonnegativity of the `χ₆ ρ₆` weight. -/
lemma chi6_rho6_nonneg {d : ℝ} (hd : 0 < d) (z : Plane) :
    0 ≤ chi6 d (z 0) * rho6 d z :=
  mul_nonneg (chi6_nonneg d (z 0)) (div_nonneg (g6_nonneg _) (w6_pos hd).le)

/-- `χ₆(x) ρ₆(z)` vanishes outside `[-3, d + 3] × (-w₆(x), w₆(x))`. -/
lemma chi6_rho6_eq_zero_outside {d : ℝ} (hd : 100 < d) (z : Plane)
    (h : (z 0 ≤ -3 ∨ d + 3 ≤ z 0) ∨ w6 d (z 0) ≤ |z 1|) :
    chi6 d (z 0) * rho6 d z = 0 := by
  have hd_pos : 0 < d := by linarith
  rcases h with hx | hy
  · have ⟨h0, _, _⟩ := chi6_derivs_zero_outside hd hx
    simp [h0]
  · have hξ : 1 ≤ |z 1 / w6 d (z 0)| := by
      rw [abs_div, abs_of_pos (w6_pos hd_pos), one_le_div (w6_pos hd_pos)]
      exact hy
    have ⟨h0, _, _⟩ := g6_derivs_zero_of_one_le_abs hξ
    simp [rho6, h0]

/-- Exact universal upper bound on the trace integral constant. -/
theorem eq21_trace_integral_explicit {d : ℝ} (hd : 100 < d) :
    ∫ x in (-3 : ℝ)..(d + 3),
      (∫ y in (-w6 d x)..(w6 d x), (T6_xx d x y + T6_yy d x y)) ≤
      Real.sqrt 2 * d + (Real.sqrt 2 * 6 + 200 * Real.sqrt 2 * 16) := by
  have hd_pos : 0 < d := by linarith
  have hcont_g6 : Continuous g6 :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_g6 x).continuousAt
  have hcont_chi6 : Continuous (chi6 d) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_chi6 d x).continuousAt
  have hcont_w6 : Continuous (w6 d) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_w6 hd_pos x).continuousAt
  have hcont_w6' : Continuous (w6' d) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_w6' hd_pos x).continuousAt
  have hrx_bound : ∀ x : ℝ, (w6' d x) ^ 2 ≤ 400 * (rx d x) ^ (-(6 : ℝ) / 5) := by
    intro x
    have hrx_pos : 0 < rx d x := by unfold rx; positivity
    have hsq : |w6' d x| ≤ 20 * (rx d x) ^ (-(3 : ℝ) / 5) := abs_w6'_le_decay hd
    have hrw : ((rx d x) ^ (-(3 : ℝ) / 5)) ^ 2 = (rx d x) ^ (-(6 : ℝ) / 5) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hrx_pos.le]; norm_num
    nlinarith [sq_abs (w6' d x), abs_nonneg (w6' d x), hrw]
  have hpoint : ∀ x : ℝ,
      ∫ y in (-w6 d x)..(w6 d x), (T6_xx d x y + T6_yy d x y) ≤
        Real.sqrt 2 * (1 + 200 * (rx d x) ^ (-(6 : ℝ) / 5)) := by
    intro x
    have htr := trace_integral_x_le hd_pos x
    have hchi_le : chi6 d x ≤ 1 := chi6_le_one d x
    have hfac_nn : 0 ≤ Real.sqrt 2 * (1 + w6' d x ^ 2 / 2) := by positivity
    calc ∫ y in (-w6 d x)..(w6 d x), (T6_xx d x y + T6_yy d x y)
        ≤ Real.sqrt 2 * chi6 d x * (1 + w6' d x ^ 2 / 2) := htr
      _ ≤ Real.sqrt 2 * 1 * (1 + w6' d x ^ 2 / 2) := by nlinarith [Real.sqrt_nonneg 2]
      _ = Real.sqrt 2 * (1 + w6' d x ^ 2 / 2) := by ring
      _ ≤ Real.sqrt 2 * (1 + 200 * (rx d x) ^ (-(6 : ℝ) / 5)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg 2)
          linarith [hrx_bound x]
  have hcont_rx : Continuous (rx d) := by unfold rx; fun_prop
  have hcont_rxp : Continuous (fun x => (rx d x) ^ (-(6 : ℝ) / 5)) :=
    hcont_rx.rpow_const fun x => Or.inl (by unfold rx; positivity)
  have hcont_rhs : Continuous (fun x => Real.sqrt 2 * (1 + 200 * (rx d x) ^ (-(6 : ℝ) / 5))) :=
    (continuous_const.add (hcont_rxp.const_mul 200)).const_mul (Real.sqrt 2)
  have hcont_lhs : Continuous (fun x => ∫ y in (-w6 d x)..(w6 d x), (T6_xx d x y + T6_yy d x y)) := by
    have hchg : ∀ x, ∫ y in (-w6 d x)..(w6 d x), (T6_xx d x y + T6_yy d x y) =
        ∫ ξ in (-1 : ℝ)..1, (T6_xx d x (ξ * w6 d x) + T6_yy d x (ξ * w6 d x)) * w6 d x := by
      intro x
      have hw_pos : 0 < w6 d x := w6_pos hd_pos
      have := intervalIntegral.integral_comp_mul_right
        (fun y => T6_xx d x y + T6_yy d x y) hw_pos.ne' (a := -1) (b := 1)
      simp only [neg_one_mul, one_mul, smul_eq_mul] at this
      rw [intervalIntegral.integral_mul_const, this]
      field_simp [hw_pos.ne']
    simp_rw [hchg]
    have hF_cont : Continuous (fun p : ℝ × ℝ =>
        (T6_xx d p.1 (p.2 * w6 d p.1) + T6_yy d p.1 (p.2 * w6 d p.1)) * w6 d p.1) := by
      unfold T6_xx T6_yy
      have hw_ne : ∀ p : ℝ × ℝ, w6 d p.1 ≠ 0 := fun p => (w6_pos hd_pos).ne'
      fun_prop (disch := intro p; exact hw_ne p)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF_cont (-1) 1
  have hle_int : ∫ x in (-3 : ℝ)..(d + 3),
        (∫ y in (-w6 d x)..(w6 d x), (T6_xx d x y + T6_yy d x y)) ≤
      ∫ x in (-3 : ℝ)..(d + 3), Real.sqrt 2 * (1 + 200 * (rx d x) ^ (-(6 : ℝ) / 5)) :=
    intervalIntegral.integral_mono_on (by linarith)
      (hcont_lhs.intervalIntegrable _ _) (hcont_rhs.intervalIntegrable _ _) (fun x _ => hpoint x)
  have hsplit : ∫ x in (-3 : ℝ)..(d + 3), Real.sqrt 2 * (1 + 200 * (rx d x) ^ (-(6 : ℝ) / 5)) =
      Real.sqrt 2 * (d + 6) + 200 * Real.sqrt 2 *
        ∫ x in (-3 : ℝ)..(d + 3), (rx d x) ^ (-(6 : ℝ) / 5) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const
        ((hcont_rxp.const_mul 200).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
    simp only [smul_eq_mul]; ring
  have htail : ∫ x in (-3 : ℝ)..(d + 3), (rx d x) ^ (-(6 : ℝ) / 5) ≤ 16 := by
    have hr1 : ∫ x in (-3 : ℝ)..(0 : ℝ), (rx d x) ^ (-(6 : ℝ) / 5) ≤ 3 := by
      calc ∫ x in (-3 : ℝ)..(0 : ℝ), (rx d x) ^ (-(6 : ℝ) / 5)
          ≤ ∫ _ in (-3 : ℝ)..(0 : ℝ), (1 : ℝ) := by
            apply intervalIntegral.integral_mono_on (by norm_num)
              (hcont_rxp.intervalIntegrable _ _) intervalIntegrable_const
            intro x hx
            have hrx1 : 1 ≤ rx d x := by
              unfold rx; linarith [le_max_right x 0, le_max_right (d - x) 0,
                le_min (le_max_right x 0) (le_max_right (d - x) 0)]
            exact Real.rpow_le_one_of_one_le_of_nonpos hrx1 (by norm_num)
        _ = 3 := by norm_num
    have hr4 : ∫ x in d..(d + 3), (rx d x) ^ (-(6 : ℝ) / 5) ≤ 3 := by
      calc ∫ x in d..(d + 3), (rx d x) ^ (-(6 : ℝ) / 5)
          ≤ ∫ _ in d..(d + 3), (1 : ℝ) := by
            apply intervalIntegral.integral_mono_on (by linarith)
              (hcont_rxp.intervalIntegrable _ _) intervalIntegrable_const
            intro x hx
            have hrx1 : 1 ≤ rx d x := by
              unfold rx; linarith [le_max_right x 0, le_max_right (d - x) 0,
                le_min (le_max_right x 0) (le_max_right (d - x) 0)]
            exact Real.rpow_le_one_of_one_le_of_nonpos hrx1 (by norm_num)
        _ = 3 := by simp
    have hmid_core : ∫ x in (0 : ℝ)..(d / 2), (1 + x) ^ (-(6 : ℝ) / 5) ≤ 5 := by
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (d / 2),
          HasDerivAt (fun t : ℝ => -5 * (1 + t) ^ (-(1 : ℝ) / 5)) ((1 + x) ^ (-(6 : ℝ) / 5)) x := by
        intro x hx
        have hpos : 0 < 1 + x := by
          rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ d / 2)] at hx; linarith [hx.1]
        have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
        have h2 := h1.rpow_const (p := -(1 : ℝ) / 5) (Or.inl hpos.ne')
        have h3 := h2.const_mul (-5 : ℝ)
        convert h3 using 1; ring_nf
      have hint_mid : IntervalIntegrable (fun x : ℝ => (1 + x) ^ (-(6 : ℝ) / 5))
          MeasureTheory.volume 0 (d / 2) := by
        refine (ContinuousOn.rpow_const (by fun_prop) ?_).intervalIntegrable
        intro x hx
        rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ d / 2)] at hx
        exact Or.inl (by linarith [hx.1])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_mid]
      have hnn : 0 ≤ 5 * (1 + d / 2) ^ (-(1 : ℝ) / 5) := by positivity
      simp only [add_zero, Real.one_rpow, mul_one]; linarith
    have hr2 : ∫ x in (0 : ℝ)..(d / 2), (rx d x) ^ (-(6 : ℝ) / 5) ≤ 5 := by
      have heq : ∫ x in (0 : ℝ)..(d / 2), (rx d x) ^ (-(6 : ℝ) / 5) =
          ∫ x in (0 : ℝ)..(d / 2), (1 + x) ^ (-(6 : ℝ) / 5) :=
        intervalIntegral.integral_congr fun x hx => by
          rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ d / 2)] at hx
          unfold rx
          rw [max_eq_left hx.1, max_eq_left (by linarith [hx.2] : 0 ≤ d - x),
            min_eq_left (by linarith [hx.2])]
      exact heq ▸ hmid_core
    have hr3 : ∫ x in (d / 2)..d, (rx d x) ^ (-(6 : ℝ) / 5) ≤ 5 := by
      have hsym : ∫ x in (d / 2)..d, (rx d x) ^ (-(6 : ℝ) / 5) =
          ∫ x in (0 : ℝ)..(d / 2), (rx d (d - x)) ^ (-(6 : ℝ) / 5) := by
        have := intervalIntegral.integral_comp_sub_left
          (fun t => (rx d t) ^ (-(6 : ℝ) / 5)) d (a := 0) (b := d / 2)
        have hd_sub : d - d / 2 = d / 2 := by ring
        have hd_sub0 : d - 0 = d := by ring
        rw [hd_sub, hd_sub0] at this
        exact this.symm
      have heq : ∫ x in (0 : ℝ)..(d / 2), (rx d (d - x)) ^ (-(6 : ℝ) / 5) =
          ∫ x in (0 : ℝ)..(d / 2), (rx d x) ^ (-(6 : ℝ) / 5) :=
        intervalIntegral.integral_congr fun x _ => by
          unfold rx
          have : d - (d - x) = x := by ring
          rw [this, min_comm]
      rw [hsym, heq]
      exact hr2
    have hsplit_all :
        ∫ x in (-3 : ℝ)..(d + 3), (rx d x) ^ (-(6 : ℝ) / 5) =
          (∫ x in (-3 : ℝ)..(0 : ℝ), (rx d x) ^ (-(6 : ℝ) / 5)) +
          (∫ x in (0 : ℝ)..(d / 2), (rx d x) ^ (-(6 : ℝ) / 5)) +
          (∫ x in (d / 2)..d, (rx d x) ^ (-(6 : ℝ) / 5)) +
          (∫ x in d..(d + 3), (rx d x) ^ (-(6 : ℝ) / 5)) := by
      have hint : ∀ a b : ℝ, IntervalIntegrable (fun x => (rx d x) ^ (-(6 : ℝ) / 5))
          MeasureTheory.volume a b := fun a b => hcont_rxp.intervalIntegrable a b
      rw [intervalIntegral.integral_add_adjacent_intervals (hint (-3) 0) (hint 0 (d / 2)),
        intervalIntegral.integral_add_adjacent_intervals (hint (-3) (d / 2)) (hint (d / 2) d),
        intervalIntegral.integral_add_adjacent_intervals (hint (-3) d) (hint d (d + 3))]
    linarith [hsplit_all, hr1, hr2, hr3, hr4]
  calc ∫ x in (-3 : ℝ)..(d + 3),
        (∫ y in (-w6 d x)..(w6 d x), (T6_xx d x y + T6_yy d x y))
      ≤ Real.sqrt 2 * (d + 6) + 200 * Real.sqrt 2 *
          ∫ x in (-3 : ℝ)..(d + 3), (rx d x) ^ (-(6 : ℝ) / 5) := by linarith [hle_int, hsplit]
    _ ≤ Real.sqrt 2 * (d + 6) + 200 * Real.sqrt 2 * 16 := by
          nlinarith [Real.sqrt_nonneg 2, htail]
    _ = Real.sqrt 2 * d + (Real.sqrt 2 * 6 + 200 * Real.sqrt 2 * 16) := by ring

/-! ## Section 6a: Edge FTC, Disjoint Dual Polygon Sums & Pointwise Error Bounds -/

/-- Unit-interval form of `SmoothProfileC6.eq16_edge_ftc`:
`F₆(q) - F₆(p) = e.a * ∫ t in 0..1, ρ₆(γ(t)) * b₆(n_e, γ(t))`. -/
theorem eq16_edge_ftc_unit {S : Set Plane} (e : VoronoiEdge S) {d : ℝ} (hd : 0 < d) :
    let γ : ℝ → Plane := fun t => e.pSite + t • (e.qSite - e.pSite)
    F6 d e.qSite - F6 d e.pSite =
      e.a * ∫ t in (0 : ℝ)..1, rho6 d (γ t) * b6 d e.normal (γ t) := by
  intro γ
  have ha_pos : 0 < e.a := dist_pos.mpr e.hpq
  have hn : e.qSite - e.pSite = e.a • e.normal := by
    have h1 : e.normal = (dist e.pSite e.qSite)⁻¹ • (e.qSite - e.pSite) := by
      unfold VoronoiEdge.normal VoronoiEdge.tau
      exact e.normal_eq.symm
    have ha_ne : dist e.pSite e.qSite ≠ 0 := ne_of_gt ha_pos
    change e.qSite - e.pSite = dist e.pSite e.qSite • e.normal
    rw [h1, smul_smul, mul_inv_cancel₀ ha_ne, one_smul]
  have hftc := eq16_edge_ftc e hd
  dsimp only at hftc
  rw [hftc]
  have hchg := intervalIntegral.integral_comp_mul_left
    (fun s => rho6 d (e.pSite + s • e.normal) *
      (e.normal 1 - ((e.pSite + s • e.normal) 1 / w6 d ((e.pSite + s • e.normal) 0)) *
        w6' d ((e.pSite + s • e.normal) 0) * e.normal 0))
    ha_pos.ne' (a := 0) (b := 1)
  simp only [mul_zero, mul_one, smul_eq_mul] at hchg
  have hcongr : ∀ t : ℝ,
      e.pSite + (e.a * t) • e.normal = γ t := fun t => by
    dsimp only [γ]; rw [hn, smul_smul, mul_comm]
  have hres : e.a * ∫ t in (0 : ℝ)..1, rho6 d (γ t) * b6 d e.normal (γ t) =
      ∫ s in (0 : ℝ)..e.a, rho6 d (e.pSite + s • e.normal) *
        (e.normal 1 - ((e.pSite + s • e.normal) 1 / w6 d ((e.pSite + s • e.normal) 0)) *
          w6' d ((e.pSite + s • e.normal) 0) * e.normal 0) := by
    have : ∫ t in (0 : ℝ)..1, rho6 d (γ t) * b6 d e.normal (γ t) =
        ∫ t in (0 : ℝ)..1, rho6 d (e.pSite + (e.a * t) • e.normal) *
          (e.normal 1 - ((e.pSite + (e.a * t) • e.normal) 1 / w6 d ((e.pSite + (e.a * t) • e.normal) 0)) *
            w6' d ((e.pSite + (e.a * t) • e.normal) 0) * e.normal 0) :=
      intervalIntegral.integral_congr fun t _ => by
        have h := hcongr t
        rw [h]; unfold b6; rfl
    rw [this, hchg]
    field_simp [ha_pos.ne']
    exact intervalIntegral.integral_congr fun s _ => by ring
  exact hres.symm

/-- The frontier of any real dual polygon at a real vertex has Lebesgue measure zero. -/
lemma volume_frontier_realDualPolygon_eq_zero {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {c : Plane} (hvert : IsRealVertex p hlf hcov c) :
    volume (frontier (realDualPolygon p hlf hcov c)) = 0 := by
  let S_sites : Set Plane := (nearestSites p hlf hcov c : Set Plane)
  let E_c := edgesTouchingBall p hlf hcov c 2 (by norm_num)
  have hsub : frontier (realDualPolygon p hlf hcov c) ⊆
      S_sites ∪ ⋃ e ∈ E_c, segment ℝ e.pSite e.qSite := by
    intro z hz
    rcases dualPolygon_frontier_subset_sites_or_edges p hlf hcov hvert hz with hs | ⟨e, he, hseg⟩
    · exact Or.inl hs
    · refine Or.inr (Set.mem_iUnion₂.mpr ⟨e, ?_, hseg⟩)
      rw [mem_edgesTouchingBall]
      refine Or.inl ⟨c, ?_, by rw [Metric.mem_closedBall, dist_self]; norm_num⟩
      rcases (mem_incidentEdges_iff p hlf hcov c).mp he with h | h
      · exact h ▸ left_mem_segment ℝ _ _
      · exact h ▸ right_mem_segment ℝ _ _
  have hsites_zero : volume S_sites = 0 := (nearestSites p hlf hcov c).finite_toSet.measure_zero volume
  have hseg_zero : ∀ a b : Plane, volume (segment ℝ a b) = 0 := by
    intro a b
    let L : AffineSubspace ℝ Plane := AffineSubspace.mk' a (Submodule.span ℝ {b - a})
    have hL_ne : L ≠ ⊤ := by
      intro htop
      have hdir : Submodule.span ℝ {b - a} = ⊤ := by
        have := congrArg AffineSubspace.direction htop
        simpa [L, AffineSubspace.direction_mk', AffineSubspace.direction_top] using this
      have h1 : Module.finrank ℝ (Submodule.span ℝ ({b - a} : Set Plane)) ≤ 1 := by
        simpa using finrank_span_le_card ({b - a} : Set Plane)
      have h2 : Module.finrank ℝ Plane = 2 := by simp [Plane]
      rw [hdir, finrank_top] at h1
      omega
    have hseg_sub : segment ℝ a b ⊆ (L : Set Plane) := by
      intro z hz
      obtain ⟨s, t, _, _, hst, rfl⟩ := hz
      change s • a + t • b ∈ L
      have heq : s • a + t • b = t • (b - a) +ᵥ a := by
        have : s = 1 - t := by linarith
        change s • a + t • b = t • (b - a) + a
        rw [this]; module
      rw [heq]
      exact AffineSubspace.vadd_mem_mk' a (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    exact MeasureTheory.measure_mono_null hseg_sub (MeasureTheory.Measure.addHaar_affineSubspace volume L hL_ne)
  refine MeasureTheory.measure_mono_null hsub ?_
  rw [MeasureTheory.measure_union_null hsites_zero]
  exact MeasureTheory.measure_biUnion_null_iff E_c.countable_toSet |>.mpr fun e _ => hseg_zero e.pSite e.qSite

/-- For any real dual polygon `P_c` at a real vertex and any `f : Plane → ℝ`,
the set integral over `P_c` equals the set integral over `interior P_c`. -/
lemma setIntegral_realDualPolygon_eq_interior {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {c : Plane} (hvert : IsRealVertex p hlf hcov c) (f : Plane → ℝ) :
    ∫ z in realDualPolygon p hlf hcov c, f z ∂volume =
      ∫ z in interior (realDualPolygon p hlf hcov c), f z ∂volume := by
  have hcl : IsClosed (realDualPolygon p hlf hcov c) := by
    change IsClosed (convexHull ℝ (nearestSites p hlf hcov c : Set Plane))
    exact ((nearestSites p hlf hcov c).finite_toSet.isCompact_convexHull ℝ).isClosed
  have hfr : volume (frontier (realDualPolygon p hlf hcov c)) = 0 :=
    volume_frontier_realDualPolygon_eq_zero p hlf hcov hvert
  have hdiff : realDualPolygon p hlf hcov c \ interior (realDualPolygon p hlf hcov c) =
      frontier (realDualPolygon p hlf hcov c) := by
    rw [frontier, hcl.closure_eq]
  refine MeasureTheory.setIntegral_congr_set ?_
  rw [MeasureTheory.ae_eq_set]
  refine ⟨?_, ?_⟩
  · rw [hdiff]; exact hfr
  · rw [Set.sdiff_eq_empty.mpr interior_subset, MeasureTheory.measure_empty]

/-- For any nonnegative integrable function `f : Plane → ℝ` and any finite set `V` of
real vertices, the sum of set integrals over `realDualPolygon c` is at most `∫ z, f z`. -/
lemma sum_setIntegral_realDualPolygon_le {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (V : Finset Plane) (hV : ∀ c ∈ V, IsRealVertex p hlf hcov c)
    {f : Plane → ℝ}
    (hf_nn : ∀ z : Plane, 0 ≤ f z)
    (hf_int : MeasureTheory.Integrable f volume) :
    ∑ c ∈ V, ∫ z in realDualPolygon p hlf hcov c, f z ∂volume ≤ ∫ z : Plane, f z ∂volume := by
  have hdisj : (V : Set Plane).PairwiseDisjoint
      (fun c => interior (realDualPolygon p hlf hcov c)) :=
    fun c₁ _ c₂ _ hne => DualCellArea.dualPolygon_interior_disjoint p hlf hcov hne
  have hmeas : ∀ c ∈ V, MeasurableSet (interior (realDualPolygon p hlf hcov c)) :=
    fun _ _ => isOpen_interior.measurableSet
  calc ∑ c ∈ V, ∫ z in realDualPolygon p hlf hcov c, f z ∂volume
      = ∑ c ∈ V, ∫ z in interior (realDualPolygon p hlf hcov c), f z ∂volume :=
        Finset.sum_congr rfl fun c hc =>
          setIntegral_realDualPolygon_eq_interior p hlf hcov (hV c hc) f
    _ = ∫ z in ⋃ c ∈ V, interior (realDualPolygon p hlf hcov c), f z ∂volume :=
        (MeasureTheory.integral_biUnion_finset V hmeas hdisj (fun _ _ => hf_int.integrableOn)).symm
    _ ≤ ∫ z : Plane, f z ∂volume :=
        MeasureTheory.setIntegral_le_integral hf_int (Filter.Eventually.of_forall hf_nn)

/-- Pointwise bound on `cubicFieldAt c R_c z` when `dist z c ≤ 1` and `0 ≤ R_c ≤ 1`:
`|(H_c).1| ≤ 2`, `|(H_c).2| ≤ 2`, and `√((H_c).1² + (H_c).2²) ≤ 3`. -/
lemma norm_cubicFieldAt_le_three {c z : ℝ × ℝ} {Rc : ℝ}
    (hRc0 : 0 ≤ Rc) (hRc1 : Rc ≤ 1)
    (hd : (c.1 - z.1) ^ 2 + (c.2 - z.2) ^ 2 ≤ 1) :
    Real.sqrt ((cubicFieldAt c Rc z).1 ^ 2 + (cubicFieldAt c Rc z).2 ^ 2) ≤ 3 := by
  set α := c.1 - z.1
  set β := c.2 - z.2
  have hα_sq : α ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg β]
  have hβ_sq : β ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg α]
  have hα_abs : |α| ≤ 1 := abs_le_of_sq_le_sq hα_sq (by norm_num)
  have hβ_abs : |β| ≤ 1 := abs_le_of_sq_le_sq hβ_sq (by norm_num)
  have hE_abs : |energyAt c Rc z| ≤ 1 := by
    unfold energyAt
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg Rc]
  have h1 : |(cubicFieldAt c Rc z).1| ≤ 2 := by
    simp only [cubicFieldAt]
    calc |energyAt c Rc z * α - α * β ^ 2|
        ≤ |energyAt c Rc z * α| + |α * β ^ 2| := abs_sub _ _
      _ = |energyAt c Rc z| * |α| + |α| * β ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg β)]
      _ ≤ 1 * 1 + 1 * 1 := by nlinarith [abs_nonneg (energyAt c Rc z), abs_nonneg α, sq_nonneg β]
      _ = 2 := by norm_num
  have h2 : |(cubicFieldAt c Rc z).2| ≤ 2 := by
    simp only [cubicFieldAt]
    calc |energyAt c Rc z * β - β * α ^ 2|
        ≤ |energyAt c Rc z * β| + |β * α ^ 2| := abs_sub _ _
      _ = |energyAt c Rc z| * |β| + |β| * α ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg α)]
      _ ≤ 1 * 1 + 1 * 1 := by nlinarith [abs_nonneg (energyAt c Rc z), abs_nonneg β, sq_nonneg α]
      _ = 2 := by norm_num
  calc Real.sqrt ((cubicFieldAt c Rc z).1 ^ 2 + (cubicFieldAt c Rc z).2 ^ 2)
      ≤ Real.sqrt (3 ^ 2) := by
        apply Real.sqrt_le_sqrt
        nlinarith [sq_abs (cubicFieldAt c Rc z).1, sq_abs (cubicFieldAt c Rc z).2,
          abs_nonneg (cubicFieldAt c Rc z).1, abs_nonneg (cubicFieldAt c Rc z).2]
    _ = 3 := Real.sqrt_sq (by norm_num)

/-! ## Section 6b: Global Trace Bound & `H_c · ∇φ₆` Error Bound -/

/-- Universal bound `∫_{-3}^{d+3} rx(x)^(-6/5) dx ≤ 16` for all `d > 100`. -/
lemma integral_rx_m65_le_16 {d : ℝ} (hd : 100 < d) :
    ∫ x in (-3 : ℝ)..(d + 3), (rx d x) ^ (-(6 : ℝ) / 5) ≤ 16 := by
  have hcont_rx : Continuous (rx d) := by unfold rx; fun_prop
  have hcont_rxp : Continuous (fun x => (rx d x) ^ (-(6 : ℝ) / 5)) :=
    hcont_rx.rpow_const fun x => Or.inl (by unfold rx; positivity)
  have hr1 : ∫ x in (-3 : ℝ)..(0 : ℝ), (rx d x) ^ (-(6 : ℝ) / 5) ≤ 3 := by
    calc ∫ x in (-3 : ℝ)..(0 : ℝ), (rx d x) ^ (-(6 : ℝ) / 5)
        ≤ ∫ _ in (-3 : ℝ)..(0 : ℝ), (1 : ℝ) := by
          apply intervalIntegral.integral_mono_on (by norm_num)
            (hcont_rxp.intervalIntegrable _ _) intervalIntegrable_const
          intro x _
          have hrx1 : 1 ≤ rx d x := by
            unfold rx; linarith [le_max_right x 0, le_max_right (d - x) 0,
              le_min (le_max_right x 0) (le_max_right (d - x) 0)]
          exact Real.rpow_le_one_of_one_le_of_nonpos hrx1 (by norm_num)
      _ = 3 := by norm_num
  have hr4 : ∫ x in d..(d + 3), (rx d x) ^ (-(6 : ℝ) / 5) ≤ 3 := by
    calc ∫ x in d..(d + 3), (rx d x) ^ (-(6 : ℝ) / 5)
        ≤ ∫ _ in d..(d + 3), (1 : ℝ) := by
          apply intervalIntegral.integral_mono_on (by linarith)
            (hcont_rxp.intervalIntegrable _ _) intervalIntegrable_const
          intro x _
          have hrx1 : 1 ≤ rx d x := by
            unfold rx; linarith [le_max_right x 0, le_max_right (d - x) 0,
              le_min (le_max_right x 0) (le_max_right (d - x) 0)]
          exact Real.rpow_le_one_of_one_le_of_nonpos hrx1 (by norm_num)
      _ = 3 := by simp
  have hmid_core : ∫ x in (0 : ℝ)..(d / 2), (1 + x) ^ (-(6 : ℝ) / 5) ≤ 5 := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (d / 2),
        HasDerivAt (fun t : ℝ => -5 * (1 + t) ^ (-(1 : ℝ) / 5)) ((1 + x) ^ (-(6 : ℝ) / 5)) x := by
      intro x hx
      have hpos : 0 < 1 + x := by
        rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ d / 2)] at hx; linarith [hx.1]
      have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
      have h2 := h1.rpow_const (p := -(1 : ℝ) / 5) (Or.inl hpos.ne')
      have h3 := h2.const_mul (-5 : ℝ)
      convert h3 using 1; ring_nf
    have hint_mid : IntervalIntegrable (fun x : ℝ => (1 + x) ^ (-(6 : ℝ) / 5))
        MeasureTheory.volume 0 (d / 2) := by
      refine (ContinuousOn.rpow_const (by fun_prop) ?_).intervalIntegrable
      intro x hx
      rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ d / 2)] at hx
      exact Or.inl (by linarith [hx.1])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_mid]
    have hnn : 0 ≤ 5 * (1 + d / 2) ^ (-(1 : ℝ) / 5) := by positivity
    simp only [add_zero, Real.one_rpow, mul_one]; linarith
  have hr2 : ∫ x in (0 : ℝ)..(d / 2), (rx d x) ^ (-(6 : ℝ) / 5) ≤ 5 := by
    have heq : ∫ x in (0 : ℝ)..(d / 2), (rx d x) ^ (-(6 : ℝ) / 5) =
        ∫ x in (0 : ℝ)..(d / 2), (1 + x) ^ (-(6 : ℝ) / 5) :=
      intervalIntegral.integral_congr fun x hx => by
        rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ d / 2)] at hx
        unfold rx
        rw [max_eq_left hx.1, max_eq_left (by linarith [hx.2] : 0 ≤ d - x),
          min_eq_left (by linarith [hx.2])]
    exact heq ▸ hmid_core
  have hr3 : ∫ x in (d / 2)..d, (rx d x) ^ (-(6 : ℝ) / 5) ≤ 5 := by
    have hsym : ∫ x in (d / 2)..d, (rx d x) ^ (-(6 : ℝ) / 5) =
        ∫ x in (0 : ℝ)..(d / 2), (rx d (d - x)) ^ (-(6 : ℝ) / 5) := by
      have := intervalIntegral.integral_comp_sub_left
        (fun t => (rx d t) ^ (-(6 : ℝ) / 5)) d (a := 0) (b := d / 2)
      rw [show d - d / 2 = d / 2 by ring, show d - 0 = d by ring] at this
      exact this.symm
    have heq : ∫ x in (0 : ℝ)..(d / 2), (rx d (d - x)) ^ (-(6 : ℝ) / 5) =
        ∫ x in (0 : ℝ)..(d / 2), (rx d x) ^ (-(6 : ℝ) / 5) :=
      intervalIntegral.integral_congr fun x _ => by
        unfold rx; rw [show d - (d - x) = x by ring, min_comm]
    rw [hsym, heq]
    exact hr2
  have hsplit_all :
      ∫ x in (-3 : ℝ)..(d + 3), (rx d x) ^ (-(6 : ℝ) / 5) =
        (∫ x in (-3 : ℝ)..(0 : ℝ), (rx d x) ^ (-(6 : ℝ) / 5)) +
        (∫ x in (0 : ℝ)..(d / 2), (rx d x) ^ (-(6 : ℝ) / 5)) +
        (∫ x in (d / 2)..d, (rx d x) ^ (-(6 : ℝ) / 5)) +
        (∫ x in d..(d + 3), (rx d x) ^ (-(6 : ℝ) / 5)) := by
    have hint : ∀ a b : ℝ, IntervalIntegrable (fun x => (rx d x) ^ (-(6 : ℝ) / 5))
        MeasureTheory.volume a b := fun a b => hcont_rxp.intervalIntegrable a b
    rw [intervalIntegral.integral_add_adjacent_intervals (hint (-3) 0) (hint 0 (d / 2)),
      intervalIntegral.integral_add_adjacent_intervals (hint (-3) (d / 2)) (hint (d / 2) d),
      intervalIntegral.integral_add_adjacent_intervals (hint (-3) d) (hint d (d + 3))]
  linarith [hsplit_all, hr1, hr2, hr3, hr4]

/-- The coordinate measurable equivalence `Plane ≃ᵐ ℝ × ℝ` matching `toP`. -/
def toPEquiv : Plane ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)

@[simp] lemma toPEquiv_apply (z : Plane) : toPEquiv z = toP z := rfl

/-- The coordinate map `toP : Plane → ℝ × ℝ` preserves Lebesgue measure. -/
lemma measurePreserving_toP :
    MeasureTheory.MeasurePreserving (toPEquiv : Plane → ℝ × ℝ) volume volume :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

/-- Vanishing of `g6'''` outside `(-1, 1)`. -/
lemma g6'''_eq_zero_of_one_le_abs {ξ : ℝ} (hξ : 1 ≤ |ξ|) : g6''' ξ = 0 := by
  unfold g6'''; simp [not_lt.mpr hξ]

/-- Vanishing of `phi6_dx` and `phi6_dy` outside `[-3, d+3] × (-w₆(x), w₆(x))`. -/
lemma phi6_grad_zero_outside {d : ℝ} (hd : 100 < d) (z : Plane)
    (h : (z 0 ≤ -3 ∨ d + 3 ≤ z 0) ∨ w6 d (z 0) ≤ |z 1|) :
    phi6_dx d z = 0 ∧ phi6_dy d z = 0 := by
  have hd_pos : 0 < d := by linarith
  rcases h with hx | hy
  · have ⟨hχ0, hχ1, hχ2⟩ := chi6_derivs_zero_outside hd hx
    have hχ3 : chi6''' d (z 0) = 0 := chi6'''_eq_zero_outside hd_pos hx
    simp [phi6_dx, phi6_dy, hχ0, hχ1, hχ2, hχ3]
  · have hξ : 1 ≤ |z 1 / w6 d (z 0)| := by
      rw [abs_div, abs_of_pos (w6_pos hd_pos), one_le_div (w6_pos hd_pos)]
      exact hy
    have ⟨hg0, hg1, hg2⟩ := g6_derivs_zero_of_one_le_abs hξ
    have hg3 : g6''' (z 1 / w6 d (z 0)) = 0 := g6'''_eq_zero_of_one_le_abs hξ
    have hB : B6 (z 1 / w6 d (z 0)) = 0 := by simp [B6, hg0, hg1]
    have hCg : Cg6 (z 1 / w6 d (z 0)) = 0 := by simp [Cg6, hg0, hg1, hg2]
    have hB' : B6' (z 1 / w6 d (z 0)) = 0 := by simp [B6', hg1, hg2]
    have hCg' : Cg6' (z 1 / w6 d (z 0)) = 0 := by simp [Cg6', hg1, hg2, hg3]
    simp [phi6_dx, phi6_dy, hg0, hg1, hg2, hg3, hB, hCg, hB', hCg']

/-- Continuity of `phi6_dx` and `phi6_dy` on `Plane`. -/
lemma continuous_phi6_grad {d : ℝ} (hd : 100 < d) :
    Continuous (phi6_dx d) ∧ Continuous (phi6_dy d) := by
  have hd_pos : 0 < d := by linarith
  have ⟨hg, hg', hg'', hg''', hχ, hχ', hχ'', hχ''', hw, hw', hw'', hw'''⟩ :=
    continuous_profile6_parts hd
  have hc0 : Continuous (fun z : Plane => z 0) := continuous_apply 0 |>.comp (PiLp.continuous_ofLp 2 _)
  have hc1 : Continuous (fun z : Plane => z 1) := continuous_apply 1 |>.comp (PiLp.continuous_ofLp 2 _)
  have hw_ne : ∀ z : Plane, w6 d (z 0) ≠ 0 := fun _ => (w6_pos hd_pos).ne'
  have hξ : Continuous (fun z : Plane => z 1 / w6 d (z 0)) :=
    hc1.div (hw.comp hc0) hw_ne
  have hB : Continuous (fun z : Plane => B6 (z 1 / w6 d (z 0))) := by
    unfold B6; exact (hg.comp hξ).add (hξ.mul (hg'.comp hξ))
  have hCg : Continuous (fun z : Plane => Cg6 (z 1 / w6 d (z 0))) := by
    unfold Cg6
    exact (((hg.comp hξ).const_mul 2).add ((hξ.const_mul 4).mul (hg'.comp hξ))).add
      ((hξ.pow 2).mul (hg''.comp hξ))
  have hB' : Continuous (fun z : Plane => B6' (z 1 / w6 d (z 0))) := by
    unfold B6'; exact ((hg'.comp hξ).const_mul 2).add (hξ.mul (hg''.comp hξ))
  have hCg' : Continuous (fun z : Plane => Cg6' (z 1 / w6 d (z 0))) := by
    unfold Cg6'
    exact (((hg'.comp hξ).const_mul 6).add ((hξ.const_mul 6).mul (hg''.comp hξ))).add
      ((hξ.pow 2).mul (hg'''.comp hξ))
  have hw0 : Continuous (fun z : Plane => w6 d (z 0)) := hw.comp hc0
  have hw1 : Continuous (fun z : Plane => w6' d (z 0)) := hw'.comp hc0
  have hw2 : Continuous (fun z : Plane => w6'' d (z 0)) := hw''.comp hc0
  have hw3 : Continuous (fun z : Plane => w6''' d (z 0)) := hw'''.comp hc0
  have hχ0 : Continuous (fun z : Plane => chi6 d (z 0)) := hχ.comp hc0
  have hχ1 : Continuous (fun z : Plane => chi6' d (z 0)) := hχ'.comp hc0
  have hχ2 : Continuous (fun z : Plane => chi6'' d (z 0)) := hχ''.comp hc0
  have hχ3 : Continuous (fun z : Plane => chi6''' d (z 0)) := hχ'''.comp hc0
  have hg0 : Continuous (fun z : Plane => g6 (z 1 / w6 d (z 0))) := hg.comp hξ
  have hg1 : Continuous (fun z : Plane => g6' (z 1 / w6 d (z 0))) := hg'.comp hξ
  have hg2 : Continuous (fun z : Plane => g6'' (z 1 / w6 d (z 0))) := hg''.comp hξ
  have hg3 : Continuous (fun z : Plane => g6''' (z 1 / w6 d (z 0))) := hg'''.comp hξ
  constructor
  · have : Continuous (fun z : Plane =>
        (1 / Real.sqrt 2) * (
          (3 / 2) * chi6''' d (z 0) * (g6 (z 1 / w6 d (z 0)) / w6 d (z 0)) +
          (chi6' d (z 0) / (2 * w6 d (z 0) ^ 3) -
            3 * chi6 d (z 0) * w6' d (z 0) / (2 * w6 d (z 0) ^ 4)) *
            (g6'' (z 1 / w6 d (z 0)) + w6' d (z 0) ^ 2 * Cg6 (z 1 / w6 d (z 0)) +
              w6 d (z 0) * w6'' d (z 0) * B6 (z 1 / w6 d (z 0))) +
          (chi6 d (z 0) / (2 * w6 d (z 0) ^ 3)) *
            (-(z 1 / w6 d (z 0) * w6' d (z 0) / w6 d (z 0)) *
              (g6''' (z 1 / w6 d (z 0)) + w6' d (z 0) ^ 2 * Cg6' (z 1 / w6 d (z 0)) +
                w6 d (z 0) * w6'' d (z 0) * B6' (z 1 / w6 d (z 0))) +
              2 * w6' d (z 0) * w6'' d (z 0) * Cg6 (z 1 / w6 d (z 0)) +
              (w6' d (z 0) * w6'' d (z 0) + w6 d (z 0) * w6''' d (z 0)) *
                B6 (z 1 / w6 d (z 0))))) :=
      (((((hχ3.const_mul (3 / 2)).mul (hg0.div hw0 hw_ne)).add
        (((hχ1.div (hw0.pow 3 |>.const_mul 2) (fun z => mul_ne_zero (by norm_num) (pow_ne_zero 3 (hw_ne z)))).sub
          (((hχ0.const_mul 3).mul hw1).div (hw0.pow 4 |>.const_mul 2)
            (fun z => mul_ne_zero (by norm_num) (pow_ne_zero 4 (hw_ne z))))).mul
          ((hg2.add ((hw1.pow 2).mul hCg)).add ((hw0.mul hw2).mul hB)))).add
        ((hχ0.div (hw0.pow 3 |>.const_mul 2) (fun z => mul_ne_zero (by norm_num) (pow_ne_zero 3 (hw_ne z)))).mul
          ((((((hξ.mul hw1).div hw0 hw_ne).neg).mul
            ((hg3.add ((hw1.pow 2).mul hCg')).add ((hw0.mul hw2).mul hB'))).add
            (((hw1.const_mul 2).mul hw2).mul hCg)).add
            (((hw1.mul hw2).add (hw0.mul hw3)).mul hB)))).const_mul (1 / Real.sqrt 2))
    exact this
  · have : Continuous (fun z : Plane =>
        (1 / Real.sqrt 2) * (
          (3 / 2) * chi6'' d (z 0) * (g6' (z 1 / w6 d (z 0)) / w6 d (z 0) ^ 2) +
          (chi6 d (z 0) / (2 * w6 d (z 0) ^ 4)) *
            (g6''' (z 1 / w6 d (z 0)) + w6' d (z 0) ^ 2 * Cg6' (z 1 / w6 d (z 0)) +
              w6 d (z 0) * w6'' d (z 0) * B6' (z 1 / w6 d (z 0))))) :=
      ((((hχ2.const_mul (3 / 2)).mul (hg1.div (hw0.pow 2) (fun z => pow_ne_zero 2 (hw_ne z)))).add
        ((hχ0.div (hw0.pow 4 |>.const_mul 2) (fun z => mul_ne_zero (by norm_num) (pow_ne_zero 4 (hw_ne z)))).mul
          ((hg3.add ((hw1.pow 2).mul hCg')).add ((hw0.mul hw2).mul hB')))).const_mul (1 / Real.sqrt 2))
    exact this

/-- **Planar Fubini upper bound** for any continuous nonnegative function supported in
`[-3, d + 3] × [-w₆(x), w₆(x)]`. -/
lemma integral_plane_eq_iterated_strip {d : ℝ} (hd : 100 < d) {f : ℝ × ℝ → ℝ}
    (hf_cont : Continuous f)
    (hf_supp : ∀ z : ℝ × ℝ, (z.1 ≤ -3 ∨ d + 3 ≤ z.1) ∨ w6 d z.1 ≤ |z.2| → f z = 0) :
    ∫ z : Plane, f (toP z) ∂volume =
      ∫ x in (-3 : ℝ)..(d + 3), ∫ y in (-w6 d x)..(w6 d x), f (x, y) := by
  have hd_pos : 0 < d := by linarith
  have ⟨W, _, hW⟩ := exists_w6_upper_bound hd
  have heq_prod : ∫ z : Plane, f (toP z) ∂volume = ∫ q : ℝ × ℝ, f q ∂volume := by
    have := measurePreserving_toP.integral_comp toPEquiv.measurableEmbedding f
    simpa [toPEquiv_apply] using this
  rw [heq_prod]
  let S : Set (ℝ × ℝ) := Set.Icc (-3) (d + 3) ×ˢ Set.Icc (-W) W
  have hcomp_S : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hsupp_S : ∀ q : ℝ × ℝ, q ∉ S → f q = 0 := by
    intro q hq
    apply hf_supp
    by_contra h
    push Not at h
    exact hq ⟨⟨le_of_lt h.1.1, le_of_lt h.1.2⟩,
      abs_le.mp ((le_of_lt h.2).trans (hW q.1))⟩
  have hf_int : MeasureTheory.Integrable f volume := by
    have : MeasureTheory.IntegrableOn f S volume := hf_cont.continuousOn.integrableOn_compact hcomp_S
    exact this.integrable_of_forall_notMem_eq_zero hsupp_S
  have hf_int_prod : MeasureTheory.Integrable f (volume.prod volume) := hf_int
  rw [show (volume : MeasureTheory.Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    MeasureTheory.integral_prod f hf_int_prod]
  have houter : ∫ x : ℝ, (∫ y : ℝ, f (x, y)) =
      ∫ x in Set.Ioc (-3) (d + 3), (∫ y : ℝ, f (x, y)) := by
    rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    have hx_out : x ≤ -3 ∨ d + 3 ≤ x := by
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
      exact hx.imp id le_of_lt
    simp [fun y => hf_supp (x, y) (Or.inl hx_out)]
  rw [houter, ← intervalIntegral.integral_of_le (by linarith : (-3 : ℝ) ≤ d + 3)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have hw_pos : 0 < w6 d x := w6_pos hd_pos
  have hinner : ∫ y : ℝ, f (x, y) = ∫ y in Set.Ioc (-w6 d x) (w6 d x), f (x, y) := by
    rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro y hy
    apply hf_supp (x, y)
    right
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hy
    rcases hy with h | h
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  rw [hinner, ← intervalIntegral.integral_of_le (by linarith : -w6 d x ≤ w6 d x)]

lemma integrable_comp_toP {f : ℝ × ℝ → ℝ} (hf : MeasureTheory.Integrable f volume) :
    MeasureTheory.Integrable (fun z : Plane => f (toP z)) volume :=
  (measurePreserving_toP.integrable_comp_emb toPEquiv.measurableEmbedding (g := f)).mpr hf

lemma continuous_trace_T6_sym {d : ℝ} (hd : 100 < d) :
    Continuous (fun q : ℝ × ℝ => (T6_sym d q).trace) := by
  have hd_pos : 0 < d := by linarith
  have ⟨hg, _, _, _, hχ, _, _, _, hw, hw', _, _⟩ := continuous_profile6_parts hd
  have hw_ne : ∀ q : ℝ × ℝ, w6 d q.1 ≠ 0 := fun _ => (w6_pos hd_pos).ne'
  have hξ : Continuous (fun q : ℝ × ℝ => q.2 / w6 d q.1) :=
    continuous_snd.div (hw.comp continuous_fst) hw_ne
  have hfac : Continuous (fun q : ℝ × ℝ => chi6 d q.1 * (g6 (q.2 / w6 d q.1) / w6 d q.1) / Real.sqrt 2) :=
    (((hχ.comp continuous_fst).mul ((hg.comp hξ).div (hw.comp continuous_fst) hw_ne)).div_const (Real.sqrt 2))
  have hcoef : Continuous (fun q : ℝ × ℝ => (1 / 2 + (q.2 / w6 d q.1) ^ 2 * w6' d q.1 ^ 2) + 3 / 2) :=
    (continuous_const.add ((hξ.pow 2).mul ((hw'.comp continuous_fst).pow 2))).add continuous_const
  have : (fun q : ℝ × ℝ => (T6_sym d q).trace) = fun q =>
      (chi6 d q.1 * (g6 (q.2 / w6 d q.1) / w6 d q.1) / Real.sqrt 2) *
        ((1 / 2 + (q.2 / w6 d q.1) ^ 2 * w6' d q.1 ^ 2) + 3 / 2) := by
    funext q; unfold Sym2x2.trace T6_sym T6_xx T6_yy; ring
  rw [this]; exact hfac.mul hcoef

lemma integrable_of_compact_support_prod {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    {a b c e : ℝ} (hsupp : ∀ q : ℝ × ℝ, q ∉ Set.Icc a b ×ˢ Set.Icc c e → f q = 0) :
    MeasureTheory.Integrable f volume :=
  (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
    |>.integrable_of_forall_notMem_eq_zero hsupp

private lemma trace_T6_sym_eq_zero_outside {d : ℝ} (hd : 100 < d) (q : ℝ × ℝ)
    (hq : (q.1 ≤ -3 ∨ d + 3 ≤ q.1) ∨ w6 d q.1 ≤ |q.2|) :
    (T6_sym d q).trace = 0 := by
  have hd_pos : 0 < d := by linarith
  rcases hq with hx | hy
  · have hχ := (chi6_derivs_zero_outside hd hx).1
    simp [Sym2x2.trace, T6_sym, T6_xx, T6_yy, hχ]
  · have hξ : 1 ≤ |q.2 / w6 d q.1| := by
      rw [abs_div, abs_of_pos (w6_pos hd_pos), one_le_div (w6_pos hd_pos)]; exact hy
    have hg := (g6_derivs_zero_of_one_le_abs hξ).1
    simp [Sym2x2.trace, T6_sym, T6_xx, T6_yy, hg]

lemma integrable_trace_T6_sym_prod {d : ℝ} (hd : 100 < d) :
    MeasureTheory.Integrable (fun q : ℝ × ℝ => (T6_sym d q).trace) volume := by
  have ⟨W, _, hW⟩ := exists_w6_upper_bound hd
  exact integrable_of_compact_support_prod (f := fun q : ℝ × ℝ => (T6_sym d q).trace)
    (continuous_trace_T6_sym hd) (a := -3) (b := d + 3) (c := -W) (e := W) fun q hq => by
      apply trace_T6_sym_eq_zero_outside hd q
      by_contra h; push Not at h
      exact hq ⟨⟨le_of_lt h.1.1, le_of_lt h.1.2⟩,
        abs_le.mp ((le_of_lt h.2).trans (hW q.1))⟩

lemma integrable_trace_T6_sym {d : ℝ} (hd : 100 < d) :
    MeasureTheory.Integrable (fun z : Plane => (T6_sym d (toP z)).trace) volume :=
  integrable_comp_toP (f := fun q : ℝ × ℝ => (T6_sym d q).trace) (integrable_trace_T6_sym_prod hd)

/-- **Global trace integral bound over any finite set of real vertices**:
`∑ c ∈ V, ∫_{P_c} tr T₆ ≤ √2 * d + (√2 * 6 + 200 * √2 * 16)`. -/
theorem sum_trace_realDualPolygon_le {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {d : ℝ} (hd : 100 < d)
    (V : Finset Plane) (hV : ∀ c ∈ V, IsRealVertex p hlf hcov c) :
    ∑ c ∈ V, ∫ z in realDualPolygon p hlf hcov c, (T6_sym d (toP z)).trace ∂volume ≤
      Real.sqrt 2 * d + (Real.sqrt 2 * 6 + 200 * Real.sqrt 2 * 16) := by
  have hd_pos : 0 < d := by linarith
  have hcont_tr := continuous_trace_T6_sym hd
  have hsupp_tr : ∀ q : ℝ × ℝ, (q.1 ≤ -3 ∨ d + 3 ≤ q.1) ∨ w6 d q.1 ≤ |q.2| →
      (T6_sym d q).trace = 0 := fun q hq => by
    have ⟨hT, _, _⟩ := fields6_zero_outside hd q hq
    simp [Sym2x2.trace, hT]
  have h1 := sum_setIntegral_realDualPolygon_le p hlf hcov V hV
    (fun z => T6_sym_trace_nonneg hd_pos (toP z)) (integrable_trace_T6_sym hd)
  have h2 := integral_plane_eq_iterated_strip hd hcont_tr hsupp_tr
  have h23 : ∫ x in (-3 : ℝ)..(d + 3), ∫ y in (-w6 d x)..(w6 d x), (T6_sym d (x, y)).trace =
      ∫ x in (-3 : ℝ)..(d + 3), ∫ y in (-w6 d x)..(w6 d x), (T6_xx d x y + T6_yy d x y) :=
    intervalIntegral.integral_congr fun x _ =>
      intervalIntegral.integral_congr fun y _ => by
        simp [Sym2x2.trace, T6_sym]
  exact h1.trans (h2.trans_le (h23.trans_le (eq21_trace_integral_explicit hd)))

set_option maxHeartbeats 800000 in
/-- **Global `H_c · ∇φ₆` error bound over any finite set of real vertices**:
`|∑ c ∈ V, ∫_{P_c} (H_c · ∇φ₆) / 6| ≤ 81760000000`. -/
theorem abs_sum_cubicField_grad_phi6_le {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {d : ℝ} (hd : 100 < d)
    (V : Finset Plane) (hV : ∀ c ∈ V, IsRealVertex p hlf hcov c) :
    |∑ c ∈ V, ∫ z in realDualPolygon p hlf hcov c,
        ((cubicFieldAt (toP c) (nearestDist p hlf hcov c) (toP z)).1 * phi6_dx d z +
         (cubicFieldAt (toP c) (nearestDist p hlf hcov c) (toP z)).2 * phi6_dy d z) / 6 ∂volume| ≤
      81760000000 := by
  have hd_pos : 0 < d := by linarith
  let C_g : ℝ := 5110000000 / 2
  have hpoint : ∀ c ∈ V, ∀ z ∈ realDualPolygon p hlf hcov c,
      |((cubicFieldAt (toP c) (nearestDist p hlf hcov c) (toP z)).1 * phi6_dx d z +
        (cubicFieldAt (toP c) (nearestDist p hlf hcov c) (toP z)).2 * phi6_dy d z) / 6| ≤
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
    have hH := norm_cubicFieldAt_le_three
      (nearestDist_nonneg p hlf hcov c) (nearestDist_le_one p hlf hcov c) hsq
    have hgrad := norm_grad_phi6_le hd z
    have hcs :
        |(cubicFieldAt (toP c) (nearestDist p hlf hcov c) (toP z)).1 * phi6_dx d z +
         (cubicFieldAt (toP c) (nearestDist p hlf hcov c) (toP z)).2 * phi6_dy d z| ≤
          Real.sqrt ((cubicFieldAt (toP c) (nearestDist p hlf hcov c) (toP z)).1 ^ 2 +
            (cubicFieldAt (toP c) (nearestDist p hlf hcov c) (toP z)).2 ^ 2) *
          Real.sqrt ((phi6_dx d z) ^ 2 + (phi6_dy d z) ^ 2) := by
      set a1 := (cubicFieldAt (toP c) (nearestDist p hlf hcov c) (toP z)).1
      set a2 := (cubicFieldAt (toP c) (nearestDist p hlf hcov c) (toP z)).2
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
      |((cubicFieldAt (toP c) (nearestDist p hlf hcov c) (toP z)).1 * phi6_dx d z +
        (cubicFieldAt (toP c) (nearestDist p hlf hcov c) (toP z)).2 * phi6_dy d z) / 6| ≤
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
  have hc0 : Continuous (fun z : Plane => z 0) := continuous_apply 0 |>.comp (PiLp.continuous_ofLp 2 _)
  have hc1 : Continuous (fun z : Plane => z 1) := continuous_apply 1 |>.comp (PiLp.continuous_ofLp 2 _)
  have hsum_le : |∑ c ∈ V, ∫ z in realDualPolygon p hlf hcov c,
        ((cubicFieldAt (toP c) (nearestDist p hlf hcov c) (toP z)).1 * phi6_dx d z +
         (cubicFieldAt (toP c) (nearestDist p hlf hcov c) (toP z)).2 * phi6_dy d z) / 6 ∂volume| ≤
      ∫ q : ℝ × ℝ, g_strip q ∂volume := by
    calc |∑ c ∈ V, ∫ z in realDualPolygon p hlf hcov c,
            ((cubicFieldAt (toP c) (nearestDist p hlf hcov c) (toP z)).1 * phi6_dx d z +
             (cubicFieldAt (toP c) (nearestDist p hlf hcov c) (toP z)).2 * phi6_dy d z) / 6 ∂volume|
        ≤ ∑ c ∈ V, |∫ z in realDualPolygon p hlf hcov c,
            ((cubicFieldAt (toP c) (nearestDist p hlf hcov c) (toP z)).1 * phi6_dx d z +
             (cubicFieldAt (toP c) (nearestDist p hlf hcov c) (toP z)).2 * phi6_dy d z) / 6 ∂volume| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c ∈ V, ∫ z in realDualPolygon p hlf hcov c,
            |((cubicFieldAt (toP c) (nearestDist p hlf hcov c) (toP z)).1 * phi6_dx d z +
              (cubicFieldAt (toP c) (nearestDist p hlf hcov c) (toP z)).2 * phi6_dy d z) / 6| ∂volume :=
          Finset.sum_le_sum fun c _ => MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∑ c ∈ V, ∫ z in realDualPolygon p hlf hcov c, g_strip (toP z) ∂volume := by
          refine Finset.sum_le_sum fun c hc => ?_
          have hcl : IsClosed (realDualPolygon p hlf hcov c) := by
            change IsClosed (convexHull ℝ (nearestSites p hlf hcov c : Set Plane))
            exact ((nearestSites p hlf hcov c).finite_toSet.isCompact_convexHull ℝ).isClosed
          have h1 : Continuous (fun z : Plane =>
              (cubicFieldAt (toP c) (nearestDist p hlf hcov c) (toP z)).1) := by
            change Continuous fun z : Plane =>
              ((nearestDist p hlf hcov c ^ 2 - ((z 0 - c 0) ^ 2 + (z 1 - c 1) ^ 2)) / 2) *
                (c 0 - z 0) - (c 0 - z 0) * (c 1 - z 1) ^ 2
            exact ((((continuous_const.sub (((hc0.sub continuous_const).pow 2).add
              ((hc1.sub continuous_const).pow 2))).div_const 2).mul (continuous_const.sub hc0)).sub
              ((continuous_const.sub hc0).mul ((continuous_const.sub hc1).pow 2)))
          have h2 : Continuous (fun z : Plane =>
              (cubicFieldAt (toP c) (nearestDist p hlf hcov c) (toP z)).2) := by
            change Continuous fun z : Plane =>
              ((nearestDist p hlf hcov c ^ 2 - ((z 0 - c 0) ^ 2 + (z 1 - c 1) ^ 2)) / 2) *
                (c 1 - z 1) - (c 1 - z 1) * (c 0 - z 0) ^ 2
            exact ((((continuous_const.sub (((hc0.sub continuous_const).pow 2).add
              ((hc1.sub continuous_const).pow 2))).div_const 2).mul (continuous_const.sub hc1)).sub
              ((continuous_const.sub hc1).mul ((continuous_const.sub hc0).pow 2)))
          have hcont_f : Continuous (fun z : Plane =>
              |((cubicFieldAt (toP c) (nearestDist p hlf hcov c) (toP z)).1 * phi6_dx d z +
                (cubicFieldAt (toP c) (nearestDist p hlf hcov c) (toP z)).2 * phi6_dy d z) / 6|) :=
            (((h1.mul hcont_φx).add (h2.mul hcont_φy)).div_const 6).abs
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
          ((cubicFieldAt (toP c) (nearestDist p hlf hcov c) (toP z)).1 * phi6_dx d z +
           (cubicFieldAt (toP c) (nearestDist p hlf hcov c) (toP z)).2 * phi6_dy d z) / 6 ∂volume|
      ≤ 2 * C_g * ∫ x in (-3 : ℝ)..(d + 3), (rx d x) ^ (-(6 : ℝ) / 5) := hsum_le.trans hfub
    _ ≤ 2 * C_g * 16 := by
        have := integral_rx_m65_le_16 hd
        dsimp only [C_g]; linarith
    _ = 81760000000 := by dsimp only [C_g]; norm_num

/-! ## Section 6c: Strip-to-Global Assembly & `MainStatement` Closure -/

/-- For every edge `e` in `stripNonzeroEdges` with `0 < xL` and `xR < d`, both endpoints
`e.pSite` and `e.qSite` lie in `[-1, d + 1] × ℝ`, where `χ₆ ≡ 1`, so
`prof.F e.qSite - prof.F e.pSite = F6 d e.qSite - F6 d e.pSite` identically. -/
theorem eq16_strip_F_eq_F6 {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {d : ℝ} (hd : 100 < d) {xL xR : ℝ}
    {e : VoronoiEdge (sites p)}
    (_he : e ∈ stripNonzeroEdges p hlf hcov (smoothStripProfile d (by linarith))
      (d + (smoothStripProfile d (by linarith)).W + 10)
      (by linarith [(smoothStripProfile d (by linarith)).one_le_W]) xL xR) :
    (smoothStripProfile d (by linarith)).F e.qSite -
      (smoothStripProfile d (by linarith)).F e.pSite =
      F6 d e.qSite - F6 d e.pSite := rfl

/-- Every Voronoi edge segment lies inside `twice p`, so `uReal p A` is 1-Lipschitz
between `e.cMinus` and `e.cPlus`. -/
lemma abs_uReal_edge_sub_le_ell {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {A : Plane} (hA : twice p A) (e : VoronoiEdge (sites p)) :
    |uReal p A e.cPlus - uReal p A e.cMinus| ≤ e.ell := by
  have hdisk : ∀ i P Q, P ∈ Metric.closedBall (p i) 1 → Q ∈ Metric.closedBall (p i) 1 →
      twice p P → twice p Q → intrinsicDist p P Q ≤ ENNReal.ofReal 16 :=
    fun _ P Q hP hQ hPt hQt =>
      intrinsicDist_le_of_same_disk hlf hcov hP hQ hPt hQt
  have hconv : Convex ℝ e.voronoiSeg := convex_segment e.cMinus e.cPlus
  have hsub : ∀ y ∈ e.voronoiSeg, twice p y :=
    fun y hy => e.voronoiSeg_subset_twice p hcov rfl hy
  have hlip := uReal_lipschitzOnWith_of_convex hlf hcov hdisk hA hconv hsub
  have hd := hlip.dist_le_mul e.cPlus (right_mem_segment ℝ _ _) e.cMinus (left_mem_segment ℝ _ _)
  simpa [Real.dist_eq, VoronoiEdge.ell, dist_comm e.cPlus e.cMinus] using hd

/-- 1-Lipschitzness of `rx d`: `|rx d x - rx d y| ≤ |x - y|`. -/
lemma abs_rx_sub_le (d x y : ℝ) : |rx d x - rx d y| ≤ |x - y| := by
  unfold rx
  have h1 : |max x 0 - max y 0| ≤ |x - y| := by
    rw [abs_le]; constructor <;>
      cases le_total x 0 <;> cases le_total y 0 <;>
      simp_all <;> linarith [abs_le.mp (le_refl |x - y|)]
  have h2 : |max (d - x) 0 - max (d - y) 0| ≤ |x - y| := by
    rw [abs_le]; constructor <;>
      cases le_total (d - x) 0 <;> cases le_total (d - y) 0 <;>
      simp_all <;> linarith [abs_le.mp (le_refl |x - y|)]
  rw [abs_le]
  have ⟨h1l, h1r⟩ := abs_le.mp h1
  have ⟨h2l, h2r⟩ := abs_le.mp h2
  have hm1 : min (max y 0) (max (d - y) 0) - |x - y| ≤ min (max x 0) (max (d - x) 0) :=
    le_min (by linarith [min_le_left (max y 0) (max (d - y) 0)])
           (by linarith [min_le_right (max y 0) (max (d - y) 0)])
  have hm2 : min (max x 0) (max (d - x) 0) - |x - y| ≤ min (max y 0) (max (d - y) 0) :=
    le_min (by linarith [min_le_left (max x 0) (max (d - x) 0)])
           (by linarith [min_le_right (max x 0) (max (d - x) 0)])
  constructor <;> linarith

/-- If `|x - y| ≤ M` with `0 ≤ M`, then `rx d x ≤ (M + 1) * rx d y`. -/
lemma rx_le_mul_of_abs_sub_le (d x y M : ℝ) (hM : 0 ≤ M) (h : |x - y| ≤ M) :
    rx d x ≤ (M + 1) * rx d y := by
  have hy1 : 1 ≤ rx d y := by
    unfold rx; linarith [le_min (le_max_right y 0) (le_max_right (d - y) 0)]
  have hsub := (abs_le.mp (abs_rx_sub_le d x y)).2
  nlinarith

/-- Lipschitz bound on `w6 d`: `|w6 d x - w6 d y| ≤ 20 * |x - y|`. -/
lemma abs_w6_sub_le {d : ℝ} (hd : 100 < d) (x y : ℝ) :
    |w6 d x - w6 d y| ≤ 20 * |x - y| := by
  have hd_pos : 0 < d := by linarith
  have hderiv : ∀ t : ℝ, ‖deriv (w6 d) t‖ ≤ 20 := by
    intro t
    rw [(hasDerivAt_w6 hd_pos t).deriv, Real.norm_eq_abs]
    calc |w6' d t| ≤ 20 * (rx d t) ^ (-(3 : ℝ) / 5) := abs_w6'_le_decay hd
      _ ≤ 20 * 1 := by
          gcongr
          exact Real.rpow_le_one_of_one_le_of_nonpos
            (by unfold rx; linarith [le_min (le_max_right t 0) (le_max_right (d - t) 0)])
            (by norm_num)
      _ = 20 := by norm_num
  have hdiff : Differentiable ℝ (w6 d) := fun t => (hasDerivAt_w6 hd_pos t).differentiableAt
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t _ => hdiff t) (fun t _ => hderiv t) convex_univ (Set.mem_univ y) (Set.mem_univ x)

/-- Upper bound `g6 ξ ≤ 384` (since `c6 = 3003/2048 ≤ 6`). -/
lemma g6_le_384 (ξ : ℝ) : g6 ξ ≤ 384 := by
  have hc6_le : c6 ≤ 6 := by unfold c6; norm_num
  have hpow := g6_le_pow6 ξ
  have hh1 : hDist ξ ^ 6 ≤ 1 := pow_le_one₀ (hDist_nonneg ξ) (hDist_le_one ξ)
  nlinarith [c6_pos]

/-- Helper: summability of `(n + 1)^(-α)` for `α > 1`. -/
lemma summable_succ_rpow_neg {α : ℝ} (hα : 1 < α) :
    Summable (fun n : ℕ => ((n + 1 : ℝ) ^ (-α))) := by
  have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ α)⁻¹) := Real.summable_nat_rpow_inv.mpr hα
  have h2 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ α)⁻¹) :=
    h1.comp_injective Nat.succ_injective
  refine h2.congr fun n => ?_
  push_cast
  exact (Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) α).symm

/-- Helper: integer-grid `rx` decay sum over `[-7, d + 7]` for exponent `-6/5`. -/
lemma sum_rx_m65_grid_le {d : ℝ} (hd : 100 < d) (S : Finset ℤ)
    (hS : ∀ k ∈ S, -7 ≤ k ∧ (k : ℝ) ≤ d + 7) :
    ∑ k ∈ S, (rx d (k : ℝ)) ^ (-(6 : ℝ) / 5) ≤
      2 * ((∑' n : ℕ, ((n + 1 : ℝ) ^ (-(6 : ℝ) / 5))) + 9) := by
  have h := sum_rx_neg_rpow_le_const hd (by norm_num : (0 : ℝ) < 6 / 5)
    (summable_succ_rpow_neg (by norm_num : (1 : ℝ) < 6 / 5)) S hS
  simpa [neg_div] using h

/-- **Unconditional `w₆'²` strip-sum bound** (error term in `T6_sym_quad_ge_surplus`):
for any finite set `E` of Voronoi edges of `sites p`,
`∑ e ∈ E, e.a * e.ell * ∫_0^1 χ₆(γ t) * ρ₆(γ t) * (32 * w₆'(γ t)²) ≤ C_wp`
where `C_wp` is an absolute constant independent of `p` and `d`. -/
theorem sum_wprime_error_le {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {d : ℝ} (hd : 100 < d) (E : Finset (VoronoiEdge (sites p))) :
    let S65 : ℝ := ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(6 : ℝ) / 5))
    ∑ e ∈ E, e.a * e.ell * ∫ t in (0 : ℝ)..1,
      chi6 d ((e.pSite + t • (e.qSite - e.pSite)) 0) *
      rho6 d (e.pSite + t • (e.qSite - e.pSite)) *
      (32 * w6' d ((e.pSite + t • (e.qSite - e.pSite)) 0) ^ 2) ≤
      (8448 * 12800 * 384 * 16 * 125 * 195) * (2 * (S65 + 9)) := by
  classical
  intro S65
  have hd_pos : 0 < d := by linarith
  let K_grid : Finset ℤ := Finset.Icc (-7 : ℤ) (⌊d⌋ + 7)
  let mkG : ℤ → ℤ → Plane := fun k m => WithLp.toLp 2 ![(k : ℝ), (m : ℝ)]
  let M_y : ℤ → ℤ := fun k => ⌈w6 d (k : ℝ)⌉ + 65
  let gridPts : Finset (ℤ × ℤ) :=
    K_grid.biUnion fun k => (Finset.Icc (-M_y k) (M_y k)).image (fun m => (k, m))
  let cellEdges : ℤ × ℤ → Finset (VoronoiEdge (sites p)) := fun g =>
    E.filter fun e => ⌊e.pSite 0⌋ = g.1 ∧ ⌊e.pSite 1⌋ = g.2
  -- First, bound each edge's integral by its grid-point constant
  have hedge_le : ∀ e ∈ E,
      e.a * e.ell * ∫ t in (0 : ℝ)..1,
        chi6 d ((e.pSite + t • (e.qSite - e.pSite)) 0) *
        rho6 d (e.pSite + t • (e.qSite - e.pSite)) *
        (32 * w6' d ((e.pSite + t • (e.qSite - e.pSite)) 0) ^ 2) ≤
      if (⌊e.pSite 0⌋, ⌊e.pSite 1⌋) ∈ gridPts then
        e.a * e.ell * ((12800 * 384 * 16 * 125) / w6 d (⌊e.pSite 0⌋ : ℝ) *
          (rx d (⌊e.pSite 0⌋ : ℝ)) ^ (-(6 : ℝ) / 5))
      else 0 := by
    intro e _
    set γ : ℝ → Plane := fun t => e.pSite + t • (e.qSite - e.pSite)
    have ha_le : e.a ≤ 2 := e.a_le_two p hcov rfl
    have hdist_γ : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (γ t) e.pSite ≤ 2 := fun t ht => by
      have : γ t - e.pSite = t • (e.qSite - e.pSite) := by simp [γ]
      rw [dist_eq_norm, this, norm_smul, Real.norm_of_nonneg ht.1, ← dist_eq_norm, dist_comm e.qSite]
      exact (mul_le_of_le_one_left (dist_nonneg) ht.2).trans ha_le
    have hdist_k : ∀ t ∈ Set.Icc (0 : ℝ) 1, |γ t 0 - (⌊e.pSite 0⌋ : ℝ)| ≤ 3 := fun t ht => by
      have h1 : |γ t 0 - e.pSite 0| ≤ 2 :=
        (coord_abs_sub_le_dist (γ t) e.pSite 0).trans (hdist_γ t ht)
      have h2 : |e.pSite 0 - (⌊e.pSite 0⌋ : ℝ)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [Int.floor_le (e.pSite 0), Int.lt_floor_add_one (e.pSite 0)]
      exact (abs_sub_le _ _ _).trans (by linarith)
    have hcont_f : Continuous (fun t : ℝ =>
        chi6 d (γ t 0) * rho6 d (γ t) * (32 * w6' d (γ t 0) ^ 2)) := by
      have ⟨hg, _, _, _, hχ, _, _, _, hw, hw', _, _⟩ := continuous_profile6_parts hd
      have hγc : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
      have h0 : Continuous (fun t => γ t 0) := (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp hγc)
      have h1 : Continuous (fun t => γ t 1) := (continuous_apply 1).comp ((PiLp.continuous_ofLp 2 _).comp hγc)
      have hρ : Continuous (fun t => rho6 d (γ t)) :=
        (hg.comp (h1.div (hw.comp h0) fun _ => (w6_pos hd_pos).ne')).div (hw.comp h0)
          fun _ => (w6_pos hd_pos).ne'
      exact ((hχ.comp h0).mul hρ).mul (continuous_const.mul ((hw'.comp h0).pow 2))
    split_ifs with hmem
    · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg e.a_pos.le e.ell_pos.le)
      have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          chi6 d (γ t 0) * rho6 d (γ t) * (32 * w6' d (γ t 0) ^ 2) ≤
          (12800 * 384 * 16 * 125) / w6 d (⌊e.pSite 0⌋ : ℝ) *
            (rx d (⌊e.pSite 0⌋ : ℝ)) ^ (-(6 : ℝ) / 5) := fun t ht => by
        set k := ⌊e.pSite 0⌋
        have hdk : |γ t 0 - (k : ℝ)| ≤ 3 := hdist_k t ht
        have hχ1 : chi6 d (γ t 0) ≤ 1 := chi6_le_one d (γ t 0)
        have hρ_nn : 0 ≤ rho6 d (γ t) := div_nonneg (g6_nonneg _) (w6_pos hd_pos).le
        have hρ_le : rho6 d (γ t) ≤ 384 / w6 d (γ t 0) :=
          div_le_div_of_nonneg_right (g6_le_384 _) (w6_pos hd_pos).le
        have hw_comp : w6 d (k : ℝ) ≤ 125 * w6 d (γ t 0) := by
          have := (abs_le.mp (abs_w6_sub_le hd (k : ℝ) (γ t 0))).2
          rw [abs_sub_comm] at this
          nlinarith [one_le_w6 hd_pos (x := γ t 0)]
        have hinv_w : 1 / w6 d (γ t 0) ≤ 125 / w6 d (k : ℝ) := by
          rw [div_le_div_iff₀ (w6_pos hd_pos) (w6_pos hd_pos)]; linarith
        have hw'_sq : 32 * w6' d (γ t 0) ^ 2 ≤ 12800 * (rx d (γ t 0)) ^ (-(6 : ℝ) / 5) := by
          have h1 := abs_w6'_le_decay hd (x := γ t 0)
          have h2 : w6' d (γ t 0) ^ 2 ≤ (20 * (rx d (γ t 0)) ^ (-(3 : ℝ) / 5)) ^ 2 := by
            rw [← sq_abs (w6' d (γ t 0))]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
          have h3 : ((rx d (γ t 0)) ^ (-(3 : ℝ) / 5)) ^ 2 = (rx d (γ t 0)) ^ (-(6 : ℝ) / 5) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (rx_pos d (γ t 0)).le]; norm_num
          nlinarith
        have hrx_comp : (rx d (γ t 0)) ^ (-(6 : ℝ) / 5) ≤ 16 * (rx d (k : ℝ)) ^ (-(6 : ℝ) / 5) := by
          have hle : rx d (k : ℝ) ≤ 4 * rx d (γ t 0) := by
            have := rx_le_mul_of_abs_sub_le d (k : ℝ) (γ t 0) 3 (by norm_num)
              (by rwa [abs_sub_comm])
            linarith
          have hpow := Real.rpow_le_rpow_of_nonpos (div_pos (rx_pos d (k : ℝ)) (by norm_num))
            (show rx d (k : ℝ) / 4 ≤ rx d (γ t 0) by linarith) (by norm_num : -(6 : ℝ) / 5 ≤ 0)
          have hsc : (rx d (k : ℝ) / 4) ^ (-(6 : ℝ) / 5) =
              4 ^ ((6 : ℝ) / 5) * (rx d (k : ℝ)) ^ (-(6 : ℝ) / 5) := by
            rw [div_eq_mul_inv, Real.mul_rpow (rx_pos d (k : ℝ)).le (by norm_num),
                Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 4),
                ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), mul_comm]
            norm_num
          have h4le : (4 : ℝ) ^ ((6 : ℝ) / 5) ≤ 16 := by
            have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4)
              (by norm_num : (6 : ℝ) / 5 ≤ 2)
            norm_num at this; exact this
          calc (rx d (γ t 0)) ^ (-(6 : ℝ) / 5)
              ≤ (rx d (k : ℝ) / 4) ^ (-(6 : ℝ) / 5) := hpow
            _ = 4 ^ ((6 : ℝ) / 5) * (rx d (k : ℝ)) ^ (-(6 : ℝ) / 5) := hsc
            _ ≤ 16 * (rx d (k : ℝ)) ^ (-(6 : ℝ) / 5) :=
                mul_le_mul_of_nonneg_right h4le (Real.rpow_nonneg (rx_pos d (k : ℝ)).le _)
        have hstep1 : chi6 d (γ t 0) * rho6 d (γ t) ≤ 384 * 125 / w6 d (k : ℝ) := by
          calc chi6 d (γ t 0) * rho6 d (γ t)
              ≤ 1 * (384 / w6 d (γ t 0)) := mul_le_mul hχ1 hρ_le hρ_nn (by norm_num)
            _ = 384 * (1 / w6 d (γ t 0)) := by ring
            _ ≤ 384 * (125 / w6 d (k : ℝ)) := by nlinarith
            _ = 384 * 125 / w6 d (k : ℝ) := by ring
        calc chi6 d (γ t 0) * rho6 d (γ t) * (32 * w6' d (γ t 0) ^ 2)
            ≤ (384 * 125 / w6 d (k : ℝ)) * (12800 * (16 * (rx d (k : ℝ)) ^ (-(6 : ℝ) / 5))) :=
              mul_le_mul hstep1 (hw'_sq.trans (by nlinarith))
                (mul_nonneg (by norm_num) (sq_nonneg _))
                (div_nonneg (by norm_num) (w6_pos hd_pos).le)
          _ = (12800 * 384 * 16 * 125) / w6 d (k : ℝ) * (rx d (k : ℝ)) ^ (-(6 : ℝ) / 5) := by ring
      have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
        (hcont_f.intervalIntegrable 0 1)
        (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) 0 1) hpt
      simpa [γ] using hmono
    · have hzero : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          chi6 d (γ t 0) * rho6 d (γ t) * (32 * w6' d (γ t 0) ^ 2) = 0 := fun t ht => by
        by_contra hne
        have hχne : chi6 d (γ t 0) ≠ 0 := fun h => hne (by simp [h])
        have hgne : g6 (γ t 1 / w6 d (γ t 0)) ≠ 0 := fun h => hne (by simp [rho6, h])
        have hx_in : -3 < γ t 0 ∧ γ t 0 < d + 3 := by
          by_contra h; push Not at h
          have : γ t 0 ≤ -3 ∨ d + 3 ≤ γ t 0 := by
            by_cases h1 : γ t 0 ≤ -3
            · exact Or.inl h1
            · exact Or.inr (h (lt_of_not_ge h1))
          exact hχne (chi6_derivs_zero_outside hd this).1
        have hy_in : |γ t 1| < w6 d (γ t 0) := by
          by_contra h; push Not at h
          have hξ : 1 ≤ |γ t 1 / w6 d (γ t 0)| := by
            rw [abs_div, abs_of_pos (w6_pos hd_pos), one_le_div (w6_pos hd_pos)]; exact h
          exact hgne (g6_derivs_zero_of_one_le_abs hξ).1
        apply hmem
        simp only [gridPts, K_grid, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
        refine ⟨⌊e.pSite 0⌋, ?_, ⌊e.pSite 1⌋, ?_, rfl, rfl⟩
        · have hdk := (abs_le.mp (hdist_k t ht))
          have hlo : (-7 : ℝ) ≤ (⌊e.pSite 0⌋ : ℝ) := by linarith [hx_in.1, hdk.2]
          have hhi : (⌊e.pSite 0⌋ : ℝ) ≤ (⌊d⌋ : ℝ) + 7 := by
            have := Int.lt_floor_add_one d
            linarith [hx_in.2, hdk.1]
          exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
        · have hdy : |γ t 1 - (⌊e.pSite 1⌋ : ℝ)| ≤ 3 := by
            have h1 : |γ t 1 - e.pSite 1| ≤ 2 :=
              (coord_abs_sub_le_dist (γ t) e.pSite 1).trans (hdist_γ t ht)
            have h2 : |e.pSite 1 - (⌊e.pSite 1⌋ : ℝ)| ≤ 1 := by
              rw [abs_le]; constructor <;>
                linarith [Int.floor_le (e.pSite 1), Int.lt_floor_add_one (e.pSite 1)]
            exact (abs_sub_le _ _ _).trans (by linarith)
          have hw_diff : w6 d (γ t 0) ≤ w6 d (⌊e.pSite 0⌋ : ℝ) + 60 := by
            have := (abs_le.mp (abs_w6_sub_le hd (γ t 0) (⌊e.pSite 0⌋ : ℝ))).2
            linarith [hdist_k t ht]
          have hy_bd : |(⌊e.pSite 1⌋ : ℝ)| ≤ w6 d (⌊e.pSite 0⌋ : ℝ) + 63 := by
            have := abs_sub_le (⌊e.pSite 1⌋ : ℝ) (γ t 1) 0
            simp only [sub_zero] at this
            rw [abs_sub_comm (⌊e.pSite 1⌋ : ℝ) (γ t 1)] at this
            linarith
          have hMy : w6 d (⌊e.pSite 0⌋ : ℝ) + 63 ≤ (M_y ⌊e.pSite 0⌋ : ℝ) := by
            dsimp only [M_y]; push_cast; linarith [Int.le_ceil (w6 d (⌊e.pSite 0⌋ : ℝ))]
          have ⟨hl, hr⟩ := abs_le.mp (hy_bd.trans hMy)
          exact ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩
      have : ∫ t in (0 : ℝ)..1, chi6 d (γ t 0) * rho6 d (γ t) * (32 * w6' d (γ t 0) ^ 2) = 0 := by
        rw [intervalIntegral.integral_congr (fun t ht => hzero t (by
          rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht))]
        simp
      rw [this, mul_zero]
  -- Group by grid points g = (k, m) ∈ gridPts
  have hmass_cell : ∀ g ∈ gridPts,
      ∑ e ∈ cellEdges g, e.a * e.ell ≤ 8448 := fun g _ => by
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
  have hsum_step : ∑ e ∈ E, e.a * e.ell * ∫ t in (0 : ℝ)..1,
        chi6 d ((e.pSite + t • (e.qSite - e.pSite)) 0) *
        rho6 d (e.pSite + t • (e.qSite - e.pSite)) *
        (32 * w6' d ((e.pSite + t • (e.qSite - e.pSite)) 0) ^ 2) ≤
      ∑ g ∈ gridPts, 8448 * ((12800 * 384 * 16 * 125) / w6 d (g.1 : ℝ) *
        (rx d (g.1 : ℝ)) ^ (-(6 : ℝ) / 5)) := by
    calc _ ≤ ∑ e ∈ E, if (⌊e.pSite 0⌋, ⌊e.pSite 1⌋) ∈ gridPts then
            e.a * e.ell * ((12800 * 384 * 16 * 125) / w6 d (⌊e.pSite 0⌋ : ℝ) *
              (rx d (⌊e.pSite 0⌋ : ℝ)) ^ (-(6 : ℝ) / 5)) else 0 :=
          Finset.sum_le_sum hedge_le
      _ = ∑ g ∈ gridPts, ∑ e ∈ cellEdges g,
            e.a * e.ell * ((12800 * 384 * 16 * 125) / w6 d (g.1 : ℝ) *
              (rx d (g.1 : ℝ)) ^ (-(6 : ℝ) / 5)) := by
          symm
          have hdisj : (gridPts : Set (ℤ × ℤ)).PairwiseDisjoint cellEdges := by
            intro g₁ _ g₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro e h1 h2
            simp only [cellEdges, Finset.mem_filter] at h1 h2
            exact hne (Prod.ext (h1.2.1.symm.trans h2.2.1) (h1.2.2.symm.trans h2.2.2))
          have hcongr : ∑ g ∈ gridPts, ∑ e ∈ cellEdges g,
                e.a * e.ell * ((12800 * 384 * 16 * 125) / w6 d (g.1 : ℝ) *
                  (rx d (g.1 : ℝ)) ^ (-(6 : ℝ) / 5)) =
              ∑ g ∈ gridPts, ∑ e ∈ cellEdges g,
                e.a * e.ell * ((12800 * 384 * 16 * 125) / w6 d (⌊e.pSite 0⌋ : ℝ) *
                  (rx d (⌊e.pSite 0⌋ : ℝ)) ^ (-(6 : ℝ) / 5)) :=
            Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun e he => by
              simp only [cellEdges, Finset.mem_filter] at he
              rw [he.2.1]
          rw [hcongr, ← Finset.sum_biUnion hdisj]
          have hsub_E : gridPts.biUnion cellEdges = E.filter (fun e => (⌊e.pSite 0⌋, ⌊e.pSite 1⌋) ∈ gridPts) := by
            ext e; simp only [Finset.mem_biUnion, Finset.mem_filter, cellEdges]
            constructor
            · rintro ⟨g, hg, he, h1, h2⟩; exact ⟨he, by rwa [h1, h2]⟩
            · rintro ⟨he, hg⟩; exact ⟨(⌊e.pSite 0⌋, ⌊e.pSite 1⌋), hg, he, rfl, rfl⟩
          rw [hsub_E, Finset.sum_filter]
      _ ≤ ∑ g ∈ gridPts, 8448 * ((12800 * 384 * 16 * 125) / w6 d (g.1 : ℝ) *
            (rx d (g.1 : ℝ)) ^ (-(6 : ℝ) / 5)) := by
          refine Finset.sum_le_sum fun g hg => ?_
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hmass_cell g hg)
            (mul_nonneg (div_nonneg (by norm_num) (w6_pos hd_pos).le)
              (Real.rpow_nonneg (rx_pos d (g.1 : ℝ)).le _))
  -- Sum over y ∈ [-M_y k, M_y k], cancelling w6 d k
  have hsum_y : ∑ g ∈ gridPts, 8448 * ((12800 * 384 * 16 * 125) / w6 d (g.1 : ℝ) *
        (rx d (g.1 : ℝ)) ^ (-(6 : ℝ) / 5)) ≤
      (8448 * 12800 * 384 * 16 * 125 * 195) * ∑ k ∈ K_grid, (rx d (k : ℝ)) ^ (-(6 : ℝ) / 5) := by
    have hdisj_k : (K_grid : Set ℤ).PairwiseDisjoint
        (fun k => (Finset.Icc (-M_y k) (M_y k)).image (fun m => (k, m))) := by
      intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro g h1 h2
      simp only [Finset.mem_image] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
    change ∑ g ∈ K_grid.biUnion (fun k => (Finset.Icc (-M_y k) (M_y k)).image (fun m => (k, m))), _ ≤ _
    rw [Finset.sum_biUnion hdisj_k, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
    have hconst : ∑ m ∈ Finset.Icc (-M_y k) (M_y k),
        8448 * ((12800 * 384 * 16 * 125) / w6 d ((k, m).1 : ℝ) * (rx d ((k, m).1 : ℝ)) ^ (-(6 : ℝ) / 5)) =
        ((Finset.Icc (-M_y k) (M_y k)).card : ℝ) *
          (8448 * ((12800 * 384 * 16 * 125) / w6 d (k : ℝ) * (rx d (k : ℝ)) ^ (-(6 : ℝ) / 5))) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    have hcard : ((Finset.Icc (-M_y k) (M_y k)).card : ℝ) ≤ 195 * w6 d (k : ℝ) := by
      rw [Int.card_Icc]
      have hMnn : 0 ≤ M_y k := by dsimp [M_y]; linarith [Int.ceil_pos.mpr (w6_pos hd_pos (x := (k : ℝ)))]
      have hto : ((M_y k + 1 - -M_y k).toNat : ℝ) = (2 * M_y k + 1 : ℝ) := by
        have : M_y k + 1 - -M_y k = 2 * M_y k + 1 := by ring
        rw [this]
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [hto]
      have hceil : (⌈w6 d (k : ℝ)⌉ : ℝ) ≤ w6 d (k : ℝ) + 1 := (Int.ceil_lt_add_one _).le
      dsimp only [M_y]; push_cast
      nlinarith [one_le_w6 hd_pos (x := (k : ℝ))]
    have hw_p : 0 < w6 d (k : ℝ) := w6_pos hd_pos
    have hrx_nn : 0 ≤ (rx d (k : ℝ)) ^ (-(6 : ℝ) / 5) := Real.rpow_nonneg (rx_pos d (k : ℝ)).le _
    calc ((Finset.Icc (-M_y k) (M_y k)).card : ℝ) *
            (8448 * ((12800 * 384 * 16 * 125) / w6 d (k : ℝ) * (rx d (k : ℝ)) ^ (-(6 : ℝ) / 5)))
        ≤ (195 * w6 d (k : ℝ)) *
            (8448 * ((12800 * 384 * 16 * 125) / w6 d (k : ℝ) * (rx d (k : ℝ)) ^ (-(6 : ℝ) / 5))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (8448 * 12800 * 384 * 16 * 125 * 195) * (rx d (k : ℝ)) ^ (-(6 : ℝ) / 5) := by
          field_simp [hw_p.ne']
  -- Conclude using sum_rx_m65_grid_le
  have hK_bd : ∀ k ∈ K_grid, -7 ≤ k ∧ (k : ℝ) ≤ d + 7 := fun k hk => by
    simp only [K_grid, Finset.mem_Icc] at hk
    refine ⟨hk.1, ?_⟩
    have : (k : ℝ) ≤ (⌊d⌋ : ℝ) + 7 := by exact_mod_cast hk.2
    linarith [Int.floor_le d]
  exact hsum_step.trans (hsum_y.trans (mul_le_mul_of_nonneg_left
    (sum_rx_m65_grid_le hd K_grid hK_bd) (by norm_num)))

/-- Pointwise bound on `|ρ₆(z) * b₆(n, z)|`: `≤ 384 * 21 / w₆(z₀)`. -/
lemma abs_rho6_mul_b6_le {d : ℝ} (hd : 100 < d) {S : Set Plane} (e : VoronoiEdge S) (z : Plane) :
    |rho6 d z * b6 d e.normal z| ≤ 384 * 21 / w6 d (z 0) := by
  have hd_pos : 0 < d := by linarith
  have hw_pos : 0 < w6 d (z 0) := w6_pos hd_pos
  by_cases hy : |z 1| ≤ w6 d (z 0)
  · have hρ_nn : 0 ≤ rho6 d z := div_nonneg (g6_nonneg _) hw_pos.le
    have hρ_le : rho6 d z ≤ 384 / w6 d (z 0) :=
      div_le_div_of_nonneg_right (g6_le_384 _) hw_pos.le
    have hn0 : |e.normal 0| ≤ 1 := by
      simpa [Real.norm_eq_abs, e.norm_normal] using (PiLp.norm_apply_le e.normal 0)
    have hn1 : |e.normal 1| ≤ 1 := by
      simpa [Real.norm_eq_abs, e.norm_normal] using (PiLp.norm_apply_le e.normal 1)
    have hξ : |z 1 / w6 d (z 0)| ≤ 1 := by
      rw [abs_div, abs_of_pos hw_pos, div_le_one hw_pos]; exact hy
    have hw' : |w6' d (z 0)| ≤ 20 := by
      calc |w6' d (z 0)| ≤ 20 * (rx d (z 0)) ^ (-(3 : ℝ) / 5) := abs_w6'_le_decay hd
        _ ≤ 20 * 1 := by
            gcongr
            exact Real.rpow_le_one_of_one_le_of_nonpos
              (by unfold rx; linarith [le_min (le_max_right (z 0) 0) (le_max_right (d - z 0) 0)])
              (by norm_num)
        _ = 20 := by norm_num
    have hb6 : |b6 d e.normal z| ≤ 21 := by
      unfold b6
      have hterm : |(z 1 / w6 d (z 0)) * w6' d (z 0) * e.normal 0| ≤ 20 := by
        rw [abs_mul, abs_mul]
        calc |z 1 / w6 d (z 0)| * |w6' d (z 0)| * |e.normal 0|
            ≤ 1 * 20 * 1 := by
              refine mul_le_mul (mul_le_mul hξ hw' (abs_nonneg _) (by norm_num)) hn0
                (abs_nonneg _) (by norm_num)
          _ = 20 := by norm_num
      have := abs_sub (e.normal 1) ((z 1 / w6 d (z 0)) * w6' d (z 0) * e.normal 0)
      linarith
    rw [abs_mul, abs_of_nonneg hρ_nn]
    calc rho6 d z * |b6 d e.normal z|
        ≤ (384 / w6 d (z 0)) * 21 := mul_le_mul hρ_le hb6 (abs_nonneg _) (div_nonneg (by norm_num) hw_pos.le)
      _ = 384 * 21 / w6 d (z 0) := by ring
  · have hρ0 : rho6 d z = 0 := rho6_eq_zero_of_abs_ge hd_pos (le_of_not_ge hy)
    rw [hρ0, zero_mul, abs_zero]
    positivity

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
/-- **Endpoint strip difference bound**: for `xL ∈ (0, 1)`, `xR ∈ (d-1, d)`,
the smooth-cutoff flow sum over `E` differs from the sharp strip flow sum
over `stripNonzeroEdges` by an absolute constant `2 * (8448 * 384 * 21 * 125 * 195 * 20)`. -/
theorem abs_flowSum_smooth_sub_strip_le {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {d : ℝ} (hd : 100 < d) (hA : twice p 0)
    {xL xR : ℝ} (hxL : xL ∈ Set.Ioo (0 : ℝ) 1) (hxR : xR ∈ Set.Ioo (d - 1) d) :
    let prof := smoothStripProfile d (by linarith)
    let R_win : ℝ := d + prof.W + 10
    let hR_win : 0 ≤ R_win := by linarith [prof.one_le_W]
    let z₀ : Plane := WithLp.toLp 2 ![d / 2, 0]
    let R : ℝ := 2 * (d / 2 + 4 + prof.W)
    let E := edgesTouchingBall p hlf hcov z₀ (R + 2) (by dsimp only [R]; linarith [prof.one_le_W])
    let S_strip := stripNonzeroEdges p hlf hcov prof R_win hR_win xL xR
    let γ : VoronoiEdge (sites p) → ℝ → Plane := fun e t => e.pSite + t • (e.qSite - e.pSite)
    let flowSmooth : ℝ := ∑ e ∈ E, e.a * (uReal p 0 e.cPlus - uReal p 0 e.cMinus) *
      ∫ t in (0 : ℝ)..1, chi6 d (γ e t 0) * rho6 d (γ e t) * b6 d e.normal (γ e t)
    let flowStrip : ℝ := ∑ e ∈ S_strip,
      (prof.F e.qSite - prof.F e.pSite) * (uReal p 0 e.cPlus - uReal p 0 e.cMinus)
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
    e.a * (uReal p 0 e.cPlus - uReal p 0 e.cMinus) *
      ∫ t in (0 : ℝ)..1, chi6 d (γ e t 0) * rho6 d (γ e t) * b6 d e.normal (γ e t)
  let tP : VoronoiEdge (sites p) → ℝ := fun e =>
    if e ∈ S_strip then (prof.F e.qSite - prof.F e.pSite) * (uReal p 0 e.cPlus - uReal p 0 e.cMinus) else 0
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
    have hdu : |uReal p 0 e.cPlus - uReal p 0 e.cMinus| ≤ e.ell :=
      abs_uReal_edge_sub_le_ell p hlf hcov hA e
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
                |uReal p 0 e.cPlus - uReal p 0 e.cMinus|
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
          have htS_eq : tS e = (prof.F e.qSite - prof.F e.pSite) * (uReal p 0 e.cPlus - uReal p 0 e.cMinus) := by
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

/-- Lower bound `c₆ * hDist(ξ)⁶ ≤ g₆(ξ)` for all `ξ : ℝ`. -/
lemma g6_ge_c6_hDist_pow6 (ξ : ℝ) : c6 * hDist ξ ^ 6 ≤ g6 ξ := by
  by_cases h : |ξ| < 1
  · have hpos : 0 ≤ 1 - |ξ| := by linarith
    have hh : hDist ξ = 1 - |ξ| := max_eq_right hpos
    rw [hh, g6, ite_eq_left h]
    have hfac : 1 - |ξ| ≤ 1 - ξ ^ 2 := by
      have : 1 - ξ ^ 2 = (1 - |ξ|) * (1 + |ξ|) := by rw [← sq_abs ξ]; ring
      rw [this]; nlinarith [abs_nonneg ξ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos hfac 6) c6_pos.le
  · have hge : 1 ≤ |ξ| := not_lt.mp h
    have hh : hDist ξ = 0 := max_eq_left (by linarith)
    rw [hh, zero_pow (by norm_num : 6 ≠ 0), mul_zero]
    exact g6_nonneg ξ

/-- Lower bound `(rx d x / 6)^(2/5) ≤ w₆(d, x)` for `d > 100`. -/
lemma rx_div_six_rpow_le_w6 {d x : ℝ} (hd : 100 < d) :
    (rx d x / 6) ^ ((2 : ℝ) / 5) ≤ w6 d x := by
  unfold w6
  exact Real.rpow_le_rpow (by linarith [rx_pos d x]) (rx_div_six_le_h6 hd) (by norm_num)

/-- Upper bound `w₆(d, x)^(-α) ≤ 6^(2α/5) * rx(d, x)^(-(2α/5))` for `α > 0`, `d > 100`. -/
lemma w6_neg_rpow_le_rx {d x α : ℝ} (hd : 100 < d) (hα : 0 < α) :
    (w6 d x) ^ (-α) ≤ (6 : ℝ) ^ (2 * α / 5) * (rx d x) ^ (-(2 * α / 5)) := by
  have hrp : 0 < rx d x / 6 := div_pos (rx_pos d x) (by norm_num)
  have h1 : (w6 d x) ^ (-α) ≤ ((rx d x / 6) ^ ((2 : ℝ) / 5)) ^ (-α) :=
    Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hrp _) (rx_div_six_rpow_le_w6 hd) (by linarith)
  have h2 : ((rx d x / 6) ^ ((2 : ℝ) / 5)) ^ (-α) =
      (6 : ℝ) ^ (2 * α / 5) * (rx d x) ^ (-(2 * α / 5)) := by
    rw [← Real.rpow_mul hrp.le, show (2 : ℝ) / 5 * (-α) = -(2 * α / 5) by ring]
    rw [Real.div_rpow (rx_pos d x).le (by norm_num : (0 : ℝ) ≤ 6)]
    rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 6)]
    ring_nf
  exact h1.trans_eq h2

/-- Grid upper bound on the boundary distance `h(y / w₆(x))` on `closedBall (k, m) 3`. -/
noncomputable def hCell (d : ℝ) (g : ℤ × ℤ) : ℝ :=
  min 1 (max 0 (1 - (|(g.2 : ℝ)| - 3) / (w6 d (g.1 : ℝ) + 60)))

lemma hCell_nonneg (d : ℝ) (g : ℤ × ℤ) : 0 ≤ hCell d g :=
  le_min zero_le_one (le_max_left 0 _)

lemma hCell_le_one (d : ℝ) (g : ℤ × ℤ) : hCell d g ≤ 1 :=
  min_le_left 1 _

/-- On `closedBall (mkG g.1 g.2) 3`, `hDist (z 1 / w₆(z 0)) ≤ hCell d g`. -/
lemma hDist_le_hCell {d : ℝ} (hd : 100 < d) (g : ℤ × ℤ) (z : Plane)
    (hz : dist z (WithLp.toLp 2 ![(g.1 : ℝ), (g.2 : ℝ)]) ≤ 3) :
    hDist (z 1 / w6 d (z 0)) ≤ hCell d g := by
  have hd_pos : 0 < d := by linarith
  have hx : |z 0 - (g.1 : ℝ)| ≤ 3 :=
    (coord_abs_sub_le_dist z (WithLp.toLp 2 ![(g.1 : ℝ), (g.2 : ℝ)]) 0).trans hz
  have hy : |z 1 - (g.2 : ℝ)| ≤ 3 :=
    (coord_abs_sub_le_dist z (WithLp.toLp 2 ![(g.1 : ℝ), (g.2 : ℝ)]) 1).trans hz
  have hw_diff : w6 d (z 0) ≤ w6 d (g.1 : ℝ) + 60 := by
    have := (abs_le.mp (abs_w6_sub_le hd (z 0) (g.1 : ℝ))).2; linarith
  have hy_lo : |(g.2 : ℝ)| - 3 ≤ |z 1| := by
    have := abs_sub_le (g.2 : ℝ) (z 1) 0
    simp only [sub_zero] at this
    rw [abs_sub_comm (g.2 : ℝ) (z 1)] at this
    linarith
  have hw_pos : 0 < w6 d (z 0) := w6_pos hd_pos
  have hw_p60 : 0 < w6 d (g.1 : ℝ) + 60 := by linarith [w6_pos hd_pos (x := (g.1 : ℝ))]
  have hdiv : (|(g.2 : ℝ)| - 3) / (w6 d (g.1 : ℝ) + 60) ≤ |z 1| / w6 d (z 0) := by
    by_cases hneg : |(g.2 : ℝ)| - 3 ≤ 0
    · exact (div_nonpos_of_nonpos_of_nonneg hneg hw_p60.le).trans (div_nonneg (abs_nonneg _) hw_pos.le)
    · push Not at hneg
      exact div_le_div₀ (abs_nonneg _) hy_lo hw_pos hw_diff
  refine le_min (hDist_le_one _) ?_
  unfold hDist
  rw [abs_div, abs_of_pos hw_pos]
  exact max_le_max_left 0 (by linarith)

/-- Lower bound on `w₆(z 0)` on `closedBall (g.1, g.2) 3` when `w₆(g.1) ≥ 10000`. -/
lemma w6_ge_half_of_dist_le_3 {d : ℝ} (hd : 100 < d) {g : ℤ × ℤ}
    (hw : 10000 ≤ w6 d (g.1 : ℝ)) {z : Plane}
    (hz : dist z (WithLp.toLp 2 ![(g.1 : ℝ), (g.2 : ℝ)]) ≤ 3) :
    w6 d (g.1 : ℝ) / 2 ≤ w6 d (z 0) := by
  have hx : |z 0 - (g.1 : ℝ)| ≤ 3 :=
    (coord_abs_sub_le_dist z (WithLp.toLp 2 ![(g.1 : ℝ), (g.2 : ℝ)]) 0).trans hz
  have hd' := (abs_le.mp (abs_w6_sub_le hd (z 0) (g.1 : ℝ))).1
  linarith

/-- On `closedBall (g.1, g.2) 35`, for a deep interior cell (`w₆(g.1) ≥ 10000` and
`|g.2| < w₆(g.1) - 1500`), we have `χ₆(z 0) = 1`, `|z 1| < w₆(z 0)`, and
`c₂ * hCell(d, g)⁶ / w₆(g.1) ≤ χ₆(z 0) * ρ₆(d, z)` with `c₂ = c₆ / (2 * 4^6)`. -/
lemma chi6_rho6_ge_on_interior_ball {d : ℝ} (hd : 100 < d) {g : ℤ × ℤ}
    (hw : 10000 ≤ w6 d (g.1 : ℝ)) (hm : |(g.2 : ℝ)| < w6 d (g.1 : ℝ) - 1500)
    {z : Plane} (hz : dist z (WithLp.toLp 2 ![(g.1 : ℝ), (g.2 : ℝ)]) ≤ 35) :
    c6 / (2 * (4 : ℝ) ^ 6) * hCell d g ^ 6 / w6 d (g.1 : ℝ) ≤
      chi6 d (z 0) * rho6 d z := by
  have hd_pos : 0 < d := by linarith
  have hw_pos : 0 < w6 d (g.1 : ℝ) := by linarith
  have hx : |z 0 - (g.1 : ℝ)| ≤ 35 :=
    (coord_abs_sub_le_dist z (WithLp.toLp 2 ![(g.1 : ℝ), (g.2 : ℝ)]) 0).trans hz
  have hy : |z 1 - (g.2 : ℝ)| ≤ 35 :=
    (coord_abs_sub_le_dist z (WithLp.toLp 2 ![(g.1 : ℝ), (g.2 : ℝ)]) 1).trans hz
  have hrx_big : (1000 : ℝ) ≤ rx d (g.1 : ℝ) := by
    have h1 : (10000 : ℝ) ≤ (rx d (g.1 : ℝ)) ^ ((2 : ℝ) / 5) :=
      hw.trans (by
        unfold w6
        exact Real.rpow_le_rpow (h6_pos hd_pos).le (h6_le_rx hd_pos) (by norm_num))
    by_contra hlt; push Not at hlt
    have : (rx d (g.1 : ℝ)) ^ ((2 : ℝ) / 5) ≤ (1000 : ℝ) ^ ((2 : ℝ) / 5) :=
      Real.rpow_le_rpow (rx_pos d (g.1 : ℝ)).le hlt.le (by norm_num)
    have hlt1 : (1000 : ℝ) ^ ((2 : ℝ) / 5) < 10000 := by
      have hsq : ((1000 : ℝ) ^ ((2 : ℝ) / 5)) ^ 5 = (1000 : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1000)]; norm_num
      by_contra hge; push Not at hge
      have : (10000 : ℝ) ^ 5 ≤ ((1000 : ℝ) ^ ((2 : ℝ) / 5)) ^ 5 :=
        pow_le_pow_left₀ (by norm_num) hge 5
      norm_num [hsq] at this
    linarith
  have hk_in : 999 ≤ (g.1 : ℝ) ∧ (g.1 : ℝ) ≤ d - 999 := by
    unfold rx at hrx_big
    have h1 : 999 ≤ max (g.1 : ℝ) 0 := by linarith [min_le_left (max (g.1 : ℝ) 0) (max (d - (g.1 : ℝ)) 0)]
    have h2 : 999 ≤ max (d - (g.1 : ℝ)) 0 := by linarith [min_le_right (max (g.1 : ℝ) 0) (max (d - (g.1 : ℝ)) 0)]
    constructor
    · rcases le_total (g.1 : ℝ) 0 with h | h
      · rw [max_eq_right h] at h1; linarith
      · rwa [max_eq_left h] at h1
    · rcases le_total (d - (g.1 : ℝ)) 0 with h | h
      · rw [max_eq_right h] at h2; linarith
      · rw [max_eq_left h] at h2; linarith
  have hχ1 : chi6 d (z 0) = 1 :=
    chi6_eq_one_on_Icc (by linarith [hk_in.1, (abs_le.mp hx).1])
      (by linarith [hk_in.2, (abs_le.mp hx).2])
  have hw_diff : |w6 d (z 0) - w6 d (g.1 : ℝ)| ≤ 700 := by
    have := abs_w6_sub_le hd (z 0) (g.1 : ℝ); linarith
  have hwz_lo : w6 d (g.1 : ℝ) - 700 ≤ w6 d (z 0) := by linarith [(abs_le.mp hw_diff).1]
  have hwz_hi : w6 d (z 0) ≤ 2 * w6 d (g.1 : ℝ) := by linarith [(abs_le.mp hw_diff).2]
  have hwz_pos : 0 < w6 d (z 0) := w6_pos hd_pos
  have hy_hi : |z 1| ≤ |(g.2 : ℝ)| + 35 := by
    have := abs_sub_le (z 1) (g.2 : ℝ) 0; simp only [sub_zero] at this; linarith
  have hhg_lo : 1500 / w6 d (g.1 : ℝ) ≤ 1 - |(g.2 : ℝ)| / w6 d (g.1 : ℝ) := by
    have : 1 - |(g.2 : ℝ)| / w6 d (g.1 : ℝ) = (w6 d (g.1 : ℝ) - |(g.2 : ℝ)|) / w6 d (g.1 : ℝ) := by
      field_simp [hw_pos.ne']
    rw [this]; exact div_le_div_of_nonneg_right (by linarith) hw_pos.le
  set hg := 1 - |(g.2 : ℝ)| / w6 d (g.1 : ℝ)
  have hhg_pos : 0 < hg := lt_of_lt_of_le (div_pos (by norm_num) hw_pos) hhg_lo
  have hξ_dist : hg / 2 ≤ 1 - |z 1| / w6 d (z 0) := by
    have h1 : 1 - |z 1| / w6 d (z 0) ≥ (w6 d (z 0) - |(g.2 : ℝ)| - 35) / w6 d (z 0) := by
      have : 1 - |z 1| / w6 d (z 0) = (w6 d (z 0) - |z 1|) / w6 d (z 0) := by
        field_simp [hwz_pos.ne']
      rw [this]; exact div_le_div_of_nonneg_right (by linarith) hwz_pos.le
    have hnum_nn : 0 ≤ w6 d (g.1 : ℝ) - |(g.2 : ℝ)| - 735 := by linarith
    have h2 : (w6 d (g.1 : ℝ) - |(g.2 : ℝ)| - 735) / w6 d (g.1 : ℝ) ≤
        (w6 d (z 0) - |(g.2 : ℝ)| - 35) / w6 d (z 0) := by
      rw [div_le_div_iff₀ hw_pos hwz_pos]
      nlinarith [hwz_lo, hwz_hi, hnum_nn, abs_nonneg (g.2 : ℝ)]
    have h3 : hg / 2 ≤ (w6 d (g.1 : ℝ) - |(g.2 : ℝ)| - 735) / w6 d (g.1 : ℝ) := by
      have : (w6 d (g.1 : ℝ) - |(g.2 : ℝ)| - 735) / w6 d (g.1 : ℝ) =
          hg - 735 / w6 d (g.1 : ℝ) := by dsimp [hg]; field_simp [hw_pos.ne']
      rw [this]
      have hhalf : 735 / w6 d (g.1 : ℝ) ≤ 750 / w6 d (g.1 : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) hw_pos.le
      have hhalf' : (1500 / w6 d (g.1 : ℝ)) / 2 = 750 / w6 d (g.1 : ℝ) := by ring
      linarith [hhg_lo]
    linarith
  have hhCell_le : hCell d g ≤ 2 * hg := by
    have h1 : hCell d g ≤ max 0 (1 - (|(g.2 : ℝ)| - 3) / (w6 d (g.1 : ℝ) + 60)) := min_le_right _ _
    have h2 : 1 - (|(g.2 : ℝ)| - 3) / (w6 d (g.1 : ℝ) + 60) ≤ 2 * hg := by
      have hw60 : 0 < w6 d (g.1 : ℝ) + 60 := by linarith
      have : 1 - (|(g.2 : ℝ)| - 3) / (w6 d (g.1 : ℝ) + 60) =
          (w6 d (g.1 : ℝ) - |(g.2 : ℝ)| + 63) / (w6 d (g.1 : ℝ) + 60) := by
        field_simp [hw60.ne']; ring
      rw [this]
      calc (w6 d (g.1 : ℝ) - |(g.2 : ℝ)| + 63) / (w6 d (g.1 : ℝ) + 60)
          ≤ (w6 d (g.1 : ℝ) - |(g.2 : ℝ)| + 63) / w6 d (g.1 : ℝ) :=
            div_le_div_of_nonneg_left (by linarith) hw_pos (by linarith)
        _ = hg + 63 / w6 d (g.1 : ℝ) := by dsimp [hg]; field_simp [hw_pos.ne']
        _ ≤ 2 * hg := by
            have : 63 / w6 d (g.1 : ℝ) ≤ 1500 / w6 d (g.1 : ℝ) :=
              div_le_div_of_nonneg_right (by norm_num) hw_pos.le
            linarith [hhg_lo]
    exact h1.trans (max_le (by linarith) h2)
  have hhCell_div4 : hCell d g / 4 ≤ hDist (z 1 / w6 d (z 0)) := by
    unfold hDist
    rw [abs_div, abs_of_pos hwz_pos]
    exact (by linarith : hCell d g / 4 ≤ hg / 2).trans (hξ_dist.trans (le_max_right 0 _))
  have hg6_lb : c6 * (hCell d g / 4) ^ 6 ≤ g6 (z 1 / w6 d (z 0)) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [hCell_nonneg d g]) hhCell_div4 6)
      c6_pos.le).trans (g6_ge_c6_hDist_pow6 _)
  rw [hχ1, one_mul]
  unfold rho6
  calc c6 / (2 * (4 : ℝ) ^ 6) * hCell d g ^ 6 / w6 d (g.1 : ℝ)
      = c6 * (hCell d g / 4) ^ 6 / (2 * w6 d (g.1 : ℝ)) := by ring
    _ ≤ g6 (z 1 / w6 d (z 0)) / w6 d (z 0) :=
        div_le_div₀ (g6_nonneg _) hg6_lb hwz_pos hwz_hi

set_option maxHeartbeats 600000 in
/-- **Shared Case A/B/C grid absorption theorem**: for any grid `G ⊆ [-6, ⌊d⌋+6] × [-M_y, M_y]`
and any bounded `0 ≤ D g ≤ 25344`,
`∑ g ∈ G, C_A * w₆(g₁)⁻³ * hCell(d, g)⁴ * (D g)^(1/4) ≤ (c₁/2) * ∑ g ∈ G_B, mCell(d, g) * D g + C_tot`
where `C_tot` is an explicit absolute constant depending only on `(C_A, c₁)` (not on `d` or `p`). -/
theorem sum_cell_absorption_grid_le {d C_A c₁ : ℝ} (hd : 100 < d)
    (hCA : 0 < C_A) (hc₁ : 0 < c₁)
    (G : Finset (ℤ × ℤ))
    (hG : ∀ g ∈ G, (-6 ≤ g.1 ∧ (g.1 : ℝ) ≤ d + 6) ∧
      |(g.2 : ℝ)| ≤ w6 d (g.1 : ℝ) + 66)
    (D : ℤ × ℤ → ℝ) (hD_nn : ∀ g ∈ G, 0 ≤ D g) (hD_le : ∀ g ∈ G, D g ≤ 25344) :
    let c₂ : ℝ := c6 / (2 * (4 : ℝ) ^ 6)
    let G_B := G.filter fun g => 10000 ≤ w6 d (g.1 : ℝ) ∧ |(g.2 : ℝ)| < w6 d (g.1 : ℝ) - 1500
    let mCell : ℤ × ℤ → ℝ := fun g => c₂ * hCell d g ^ 6 / w6 d (g.1 : ℝ)
    let S16 : ℝ := ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(16 : ℝ) / 15))
    let S14 : ℝ := ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(14 : ℝ) / 5))
    let C_B : ℝ := (3 / 4) * (C_A ^ ((4 : ℝ) / 3) / (2 * c₁ * c₂) ^ ((1 : ℝ) / 3))
    let C_A_tot : ℝ := C_A * (25344 : ℝ) ^ ((1 : ℝ) / 4) * ((12 * 10 ^ 10 + 18) * 20134)
    let C_B_tot : ℝ := 5 * C_B * (6 : ℝ) ^ ((16 : ℝ) / 15) * (2 * (S16 + 9))
    let C_C_tot : ℝ := C_A * (25344 : ℝ) ^ ((1 : ℝ) / 4) * (1563 : ℝ) ^ 4 * 3140 *
      (6 : ℝ) ^ ((14 : ℝ) / 5) * (2 * (S14 + 9))
    ∑ g ∈ G, C_A * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * hCell d g ^ 4 * (D g) ^ ((1 : ℝ) / 4) ≤
      (c₁ / 2) * (∑ g ∈ G_B, mCell g * D g) + (C_A_tot + C_B_tot + C_C_tot) := by
  classical
  intro c₂ G_B mCell S16 S14 C_B C_A_tot C_B_tot C_C_tot
  have hd_pos : 0 < d := by linarith
  have hc₂_pos : 0 < c₂ := by dsimp [c₂]; positivity [c6_pos]
  let f : ℤ × ℤ → ℝ :=
    fun g => C_A * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * hCell d g ^ 4 * (D g) ^ ((1 : ℝ) / 4)
  let G_A := G.filter fun g => w6 d (g.1 : ℝ) < 10000
  let G_C := G.filter fun g => 10000 ≤ w6 d (g.1 : ℝ) ∧ w6 d (g.1 : ℝ) - 1500 ≤ |(g.2 : ℝ)|
  have hsplit : ∑ g ∈ G, f g = ∑ g ∈ G_A, f g + ∑ g ∈ G_B, f g + ∑ g ∈ G_C, f g := by
    have hAB : Disjoint G_A G_B := by
      rw [Finset.disjoint_filter]; intro g _ h1 h2; linarith [h1, h2.1]
    have hAC : Disjoint G_A G_C := by
      rw [Finset.disjoint_filter]; intro g _ h1 h2; linarith [h1, h2.1]
    have hBC : Disjoint G_B G_C := by
      rw [Finset.disjoint_filter]; intro g _ h1 h2; linarith [h1.2, h2.2]
    have hunion : G = (G_A ∪ G_B) ∪ G_C := by
      ext g
      simp only [G_A, G_B, G_C, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hg
        by_cases h1 : w6 d (g.1 : ℝ) < 10000
        · exact Or.inl (Or.inl ⟨hg, h1⟩)
        · by_cases h2 : |(g.2 : ℝ)| < w6 d (g.1 : ℝ) - 1500
          · exact Or.inl (Or.inr ⟨hg, le_of_not_gt h1, h2⟩)
          · exact Or.inr ⟨hg, le_of_not_gt h1, le_of_not_gt h2⟩
      · rintro ((⟨hg, _⟩ | ⟨hg, _⟩) | ⟨hg, _⟩) <;> exact hg
    rw [hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
      Finset.sum_union hAB]
  rw [hsplit]
  -- Case A bound: finite set of columns with rx(k) ≤ 6 * 10^10, each with ≤ 20134 y-cells
  have hA : ∑ g ∈ G_A, f g ≤ C_A_tot := by
    let K_A : Finset ℤ := Finset.Icc (-6 : ℤ) (6 * 10 ^ 10 + 1) ∪
      Finset.Icc (⌊d⌋ - (6 * 10 ^ 10 + 1)) (⌊d⌋ + 7)
    let G_A_box := K_A.biUnion fun k => (Finset.Icc (-10066 : ℤ) 10066).image (fun m => (k, m))
    have hsub : G_A ⊆ G_A_box := by
      intro g hg
      have ⟨hgG, hwlt⟩ := Finset.mem_filter.mp hg
      have ⟨⟨hk_lo, hk_hi⟩, hym⟩ := hG g hgG
      have hrx_le : rx d (g.1 : ℝ) ≤ 6 * 10 ^ 10 := by
        have h1 : (rx d (g.1 : ℝ) / 6) ^ ((2 : ℝ) / 5) ≤ 10000 :=
          (rx_div_six_rpow_le_w6 hd).trans hwlt.le
        have h2 : rx d (g.1 : ℝ) / 6 ≤ (10000 : ℝ) ^ ((5 : ℝ) / 2) := by
          have := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg (rx_pos d _).le (by norm_num)) _)
            h1 (by norm_num : (0 : ℝ) ≤ 5 / 2)
          rw [← Real.rpow_mul (div_nonneg (rx_pos d _).le (by norm_num)),
              show (2 : ℝ) / 5 * (5 / 2) = 1 by norm_num, Real.rpow_one] at this
          exact this
        have h10 : (10000 : ℝ) ^ ((5 : ℝ) / 2) = 10 ^ 10 := by
          have h100 : (10000 : ℝ) = (100 : ℝ) ^ (2 : ℝ) := by norm_num
          rw [h100, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 100)]
          norm_num
        linarith
      simp only [G_A_box, K_A, Finset.mem_biUnion, Finset.mem_image, Finset.mem_union,
        Finset.mem_Icc]
      refine ⟨g.1, ?_, g.2, ?_, rfl⟩
      · unfold rx at hrx_le
        rcases min_cases (max (g.1 : ℝ) 0) (max (d - (g.1 : ℝ)) 0) with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · rw [hmin] at hrx_le
          left; refine ⟨hk_lo, ?_⟩
          have : (g.1 : ℝ) ≤ 6 * 10 ^ 10 := by linarith [le_max_left (g.1 : ℝ) 0]
          exact_mod_cast (this.trans (by norm_num : (6 * 10 ^ 10 : ℝ) ≤ 6 * 10 ^ 10 + 1))
        · rw [hmin] at hrx_le
          right; refine ⟨?_, ?_⟩
          · have : d - (g.1 : ℝ) ≤ 6 * 10 ^ 10 := by linarith [le_max_left (d - (g.1 : ℝ)) 0]
            have : (⌊d⌋ : ℝ) - (6 * 10 ^ 10 + 1) ≤ (g.1 : ℝ) := by linarith [Int.floor_le d]
            exact_mod_cast this
          · have : (g.1 : ℝ) ≤ (⌊d⌋ : ℝ) + 7 := by linarith [Int.lt_floor_add_one d]
            exact_mod_cast this
      · have hyabs : |(g.2 : ℝ)| ≤ 10066 := by linarith
        have ⟨hl, hr⟩ := abs_le.mp hyabs
        exact ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩
    have hterm_le : ∀ g ∈ G_A, f g ≤ C_A * (25344 : ℝ) ^ ((1 : ℝ) / 4) := fun g hg => by
      have hgG := (Finset.mem_filter.mp hg).1
      have hw1 : (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (one_le_w6 hd_pos) (by norm_num)
      have hh1 : hCell d g ^ 4 ≤ 1 := pow_le_one₀ (hCell_nonneg d g) (hCell_le_one d g)
      have hD1 : (D g) ^ ((1 : ℝ) / 4) ≤ (25344 : ℝ) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (hD_nn g hgG) (hD_le g hgG) (by norm_num)
      dsimp only [f]
      have h1 : (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * hCell d g ^ 4 ≤ 1 := by
        nlinarith [Real.rpow_nonneg (w6_pos hd_pos (x := (g.1 : ℝ))).le (-3 : ℝ),
          pow_nonneg (hCell_nonneg d g) 4]
      calc C_A * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * hCell d g ^ 4 * (D g) ^ ((1 : ℝ) / 4)
          = C_A * ((w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * hCell d g ^ 4) * (D g) ^ ((1 : ℝ) / 4) := by ring
        _ ≤ C_A * 1 * (25344 : ℝ) ^ ((1 : ℝ) / 4) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left h1 hCA.le) hD1
              (Real.rpow_nonneg (hD_nn g hgG) _) (by linarith)
        _ = C_A * (25344 : ℝ) ^ ((1 : ℝ) / 4) := by ring
    have hcard_box : (G_A_box.card : ℝ) ≤ (12 * 10 ^ 10 + 18) * 20134 := by
      have hK_card : K_A.card ≤ 12 * 10 ^ 10 + 18 := by
        have h1 : (Finset.Icc (-6 : ℤ) (6 * 10 ^ 10 + 1)).card = 6 * 10 ^ 10 + 8 := by
          rw [Int.card_Icc]; omega
        have h2 : (Finset.Icc (⌊d⌋ - (6 * 10 ^ 10 + 1)) (⌊d⌋ + 7)).card = 6 * 10 ^ 10 + 9 := by
          rw [Int.card_Icc]; omega
        exact (Finset.card_union_le _ _).trans (by omega)
      have hbox : G_A_box.card ≤ K_A.card * 20134 := by
        refine Finset.card_biUnion_le.trans ?_
        calc ∑ k ∈ K_A, ((Finset.Icc (-10066 : ℤ) 10066).image (fun m => (k, m))).card
            ≤ ∑ _k ∈ K_A, 20134 := Finset.sum_le_sum fun k _ => by
              refine Finset.card_image_le.trans ?_; rw [Int.card_Icc]; omega
          _ = K_A.card * 20134 := by rw [Finset.sum_const, smul_eq_mul]
      have htot : G_A_box.card ≤ (12 * 10 ^ 10 + 18) * 20134 :=
        hbox.trans (Nat.mul_le_mul_right 20134 hK_card)
      exact_mod_cast htot
    calc ∑ g ∈ G_A, f g
        ≤ ∑ _g ∈ G_A, C_A * (25344 : ℝ) ^ ((1 : ℝ) / 4) := Finset.sum_le_sum hterm_le
      _ = (G_A.card : ℝ) * (C_A * (25344 : ℝ) ^ ((1 : ℝ) / 4)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (G_A_box.card : ℝ) * (C_A * (25344 : ℝ) ^ ((1 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
      _ ≤ ((12 * 10 ^ 10 + 18) * 20134) * (C_A * (25344 : ℝ) ^ ((1 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_right hcard_box (by positivity)
      _ = C_A_tot := by dsimp [C_A_tot]; ring
  -- Case B bound: Young (4, 4/3) absorption + summable w₆^(-8/3) ≤ rx^(-16/15)
  have hB : ∑ g ∈ G_B, f g ≤ (c₁ / 2) * (∑ g ∈ G_B, mCell g * D g) + C_B_tot := by
    have hpt : ∀ g ∈ G_B, f g ≤ (c₁ / 2) * (mCell g * D g) +
        C_B * (w6 d (g.1 : ℝ)) ^ (-(11 : ℝ) / 3) := fun g hg => by
      have ⟨hgG, hw, hm⟩ := Finset.mem_filter.mp hg
      have hh_pos : 0 < hCell d g := by
        unfold hCell
        refine lt_min one_pos (lt_max_of_lt_right ?_)
        have hw60 : 0 < w6 d (g.1 : ℝ) + 60 := by linarith
        have : 1 - (|(g.2 : ℝ)| - 3) / (w6 d (g.1 : ℝ) + 60) =
            (w6 d (g.1 : ℝ) - |(g.2 : ℝ)| + 63) / (w6 d (g.1 : ℝ) + 60) := by
          field_simp [hw60.ne']; ring
        rw [this]; exact div_pos (by linarith) hw60
      have hy := eq22_cell_absorption hCA.le hc₁ hc₂_pos (w6_pos hd_pos) hh_pos (hD_nn g hgG)
        (le_refl (mCell g))
      have hh_le1 : hCell d g ^ ((10 : ℝ) / 3) ≤ 1 :=
        Real.rpow_le_one (hCell_nonneg d g) (hCell_le_one d g) (by norm_num)
      have hCB_nn : 0 ≤ C_B * (w6 d (g.1 : ℝ)) ^ (-(11 : ℝ) / 3) := by
        dsimp [C_B]; positivity [w6_pos hd_pos (x := (g.1 : ℝ))]
      calc f g ≤ (c₁ / 2) * mCell g * D g +
              C_B * (w6 d (g.1 : ℝ)) ^ (-(11 : ℝ) / 3) * hCell d g ^ ((10 : ℝ) / 3) := hy
        _ ≤ (c₁ / 2) * (mCell g * D g) + C_B * (w6 d (g.1 : ℝ)) ^ (-(11 : ℝ) / 3) := by
            have := mul_le_mul_of_nonneg_left hh_le1 hCB_nn; linarith
    have hsum1 := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum1
    let K_B : Finset ℤ := Finset.Icc (-6 : ℤ) (⌊d⌋ + 7)
    have hres : ∑ g ∈ G_B, C_B * (w6 d (g.1 : ℝ)) ^ (-(11 : ℝ) / 3) ≤ C_B_tot := by
      let box := K_B.biUnion fun k =>
        (Finset.Icc (-⌈w6 d (k : ℝ)⌉) (⌈w6 d (k : ℝ)⌉)).image (fun m => (k, m))
      have hsub : G_B ⊆ box := by
        intro g hg
        have ⟨hgG, hw, hm⟩ := Finset.mem_filter.mp hg
        have ⟨⟨hk_lo, hk_hi⟩, _⟩ := hG g hgG
        simp only [box, K_B, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc]
        refine ⟨g.1, ⟨hk_lo, ?_⟩, g.2, ?_, rfl⟩
        · exact_mod_cast (by linarith [Int.lt_floor_add_one d] : (g.1 : ℝ) ≤ (⌊d⌋ : ℝ) + 7)
        · have hce : |(g.2 : ℝ)| ≤ (⌈w6 d (g.1 : ℝ)⌉ : ℝ) :=
            hm.le.trans (by linarith [Int.le_ceil (w6 d (g.1 : ℝ))])
          have ⟨hl, hr⟩ := abs_le.mp hce
          exact ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩
      have hCB_nn : 0 ≤ C_B := by dsimp [C_B]; positivity
      calc ∑ g ∈ G_B, C_B * (w6 d (g.1 : ℝ)) ^ (-(11 : ℝ) / 3)
          ≤ ∑ g ∈ box, C_B * (w6 d (g.1 : ℝ)) ^ (-(11 : ℝ) / 3) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun g _ _ => by
              positivity [w6_pos hd_pos (x := (g.1 : ℝ))]
        _ = ∑ k ∈ K_B, ∑ g ∈ (Finset.Icc (-⌈w6 d (k : ℝ)⌉) (⌈w6 d (k : ℝ)⌉)).image (fun m => (k, m)),
              C_B * (w6 d (g.1 : ℝ)) ^ (-(11 : ℝ) / 3) := by
            refine Finset.sum_biUnion fun k₁ _ k₂ _ hne => ?_
            dsimp [Function.onFun]; rw [Finset.disjoint_left]
            intro g h1 h2; simp only [Finset.mem_image] at h1 h2
            rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩
            exact hne (Prod.mk.inj h).1.symm
        _ ≤ ∑ k ∈ K_B, 5 * C_B * (6 : ℝ) ^ ((16 : ℝ) / 15) * (rx d (k : ℝ)) ^ (-(16 : ℝ) / 15) := by
            refine Finset.sum_le_sum fun k _ => ?_
            set M : ℤ := ⌈w6 d (k : ℝ)⌉
            rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
            simp only [Finset.sum_const, nsmul_eq_mul]
            have hcard : ((Finset.Icc (-M) M).card : ℝ) ≤ 5 * w6 d (k : ℝ) := by
              rw [Int.card_Icc]
              have hcp : 0 ≤ M := (Int.ceil_pos.mpr (w6_pos hd_pos)).le
              have hto : ((M + 1 - -M).toNat : ℝ) = (2 * M + 1 : ℝ) := by
                have : M + 1 - -M = 2 * M + 1 := by ring
                rw [this]; exact_mod_cast Int.toNat_of_nonneg (by omega)
              rw [hto]; push_cast
              linarith [Int.ceil_lt_add_one (w6 d (k : ℝ)), one_le_w6 hd_pos (x := (k : ℝ))]
            have hw_p : 0 < w6 d (k : ℝ) := w6_pos hd_pos
            have hmul : w6 d (k : ℝ) * (w6 d (k : ℝ)) ^ (-(11 : ℝ) / 3) =
                (w6 d (k : ℝ)) ^ (-(8 : ℝ) / 3) := by
              nth_rw 1 [← Real.rpow_one (w6 d (k : ℝ))]
              rw [← Real.rpow_add hw_p]; norm_num
            have hrx := w6_neg_rpow_le_rx (x := (k : ℝ)) (α := (8 : ℝ) / 3) hd (by norm_num)
            have hrw : (2 : ℝ) * ((8 : ℝ) / 3) / 5 = (16 : ℝ) / 15 := by norm_num
            rw [hrw, show -((8 : ℝ) / 3) = -(8 : ℝ) / 3 by ring,
                show -((16 : ℝ) / 15) = -(16 : ℝ) / 15 by ring] at hrx
            calc ((Finset.Icc (-M) M).card : ℝ) * (C_B * (w6 d (k : ℝ)) ^ (-(11 : ℝ) / 3))
                ≤ (5 * w6 d (k : ℝ)) * (C_B * (w6 d (k : ℝ)) ^ (-(11 : ℝ) / 3)) :=
                  mul_le_mul_of_nonneg_right hcard (by positivity)
              _ = 5 * C_B * (w6 d (k : ℝ) * (w6 d (k : ℝ)) ^ (-(11 : ℝ) / 3)) := by ring
              _ = 5 * C_B * (w6 d (k : ℝ)) ^ (-(8 : ℝ) / 3) := by rw [hmul]
              _ ≤ 5 * C_B * ((6 : ℝ) ^ ((16 : ℝ) / 15) * (rx d (k : ℝ)) ^ (-(16 : ℝ) / 15)) :=
                  mul_le_mul_of_nonneg_left hrx (by positivity)
              _ = 5 * C_B * (6 : ℝ) ^ ((16 : ℝ) / 15) * (rx d (k : ℝ)) ^ (-(16 : ℝ) / 15) := by ring
        _ = 5 * C_B * (6 : ℝ) ^ ((16 : ℝ) / 15) *
              ∑ k ∈ K_B, (rx d (k : ℝ)) ^ (-(16 : ℝ) / 15) := (Finset.mul_sum _ _ _).symm
        _ ≤ C_B_tot := by
            have hsum_rx := sum_rx_neg_rpow_le_const (α := (16 : ℝ) / 15) hd (by norm_num)
              (summable_succ_rpow_neg (by norm_num : (1 : ℝ) < 16 / 15)) K_B
              (fun k hk => by
                simp only [K_B, Finset.mem_Icc] at hk
                refine ⟨by omega, ?_⟩
                have : (k : ℝ) ≤ (⌊d⌋ : ℝ) + 7 := by exact_mod_cast hk.2
                linarith [Int.floor_le d])
            rw [show -((16 : ℝ) / 15) = -(16 : ℝ) / 15 by ring] at hsum_rx
            exact mul_le_mul_of_nonneg_left hsum_rx (by positivity)
    linarith
  -- Case C bound: boundary layer, ≤ 3140 cells per column, w₆^(-7) ≤ rx^(-14/5)
  have hC : ∑ g ∈ G_C, f g ≤ C_C_tot := by
    let K_C : Finset ℤ := Finset.Icc (-6 : ℤ) (⌊d⌋ + 7)
    let yLayer : ℤ → Finset ℤ := fun k =>
      Finset.Icc (⌊w6 d (k : ℝ)⌋ - 1501) (⌈w6 d (k : ℝ)⌉ + 66) ∪
      Finset.Icc (-⌈w6 d (k : ℝ)⌉ - 66) (-⌊w6 d (k : ℝ)⌋ + 1501)
    let boxC := K_C.biUnion fun k => (yLayer k).image (fun m => (k, m))
    have hsub : G_C ⊆ boxC := by
      intro g hg
      have ⟨hgG, hw, hm⟩ := Finset.mem_filter.mp hg
      have ⟨⟨hk_lo, hk_hi⟩, hym⟩ := hG g hgG
      simp only [boxC, K_C, yLayer, Finset.mem_biUnion, Finset.mem_image, Finset.mem_union,
        Finset.mem_Icc]
      refine ⟨g.1, ⟨hk_lo, ?_⟩, g.2, ?_, rfl⟩
      · exact_mod_cast (by linarith [Int.lt_floor_add_one d] : (g.1 : ℝ) ≤ (⌊d⌋ : ℝ) + 7)
      · rcases le_total 0 (g.2 : ℝ) with hnn | hneg
        · left; rw [abs_of_nonneg hnn] at hm hym
          exact ⟨by exact_mod_cast (by linarith [Int.floor_le (w6 d (g.1 : ℝ))] :
                    (⌊w6 d (g.1 : ℝ)⌋ : ℝ) - 1501 ≤ (g.2 : ℝ)),
                 by exact_mod_cast (by linarith [Int.le_ceil (w6 d (g.1 : ℝ))] :
                    (g.2 : ℝ) ≤ (⌈w6 d (g.1 : ℝ)⌉ : ℝ) + 66)⟩
        · right; rw [abs_of_nonpos hneg] at hm hym
          exact ⟨by exact_mod_cast (by linarith [Int.le_ceil (w6 d (g.1 : ℝ))] :
                    -(⌈w6 d (g.1 : ℝ)⌉ : ℝ) - 66 ≤ (g.2 : ℝ)),
                 by exact_mod_cast (by linarith [Int.floor_le (w6 d (g.1 : ℝ))] :
                    (g.2 : ℝ) ≤ -(⌊w6 d (g.1 : ℝ)⌋ : ℝ) + 1501)⟩
    have hterm_C : ∀ g ∈ G_C, f g ≤
        C_A * (25344 : ℝ) ^ ((1 : ℝ) / 4) * (1563 : ℝ) ^ 4 * (w6 d (g.1 : ℝ)) ^ (-7 : ℝ) := by
      intro g hg
      have ⟨hgG, hw, hm⟩ := Finset.mem_filter.mp hg
      have hw_p : 0 < w6 d (g.1 : ℝ) := by linarith
      have hh_le : hCell d g ≤ 1563 / w6 d (g.1 : ℝ) := by
        refine (min_le_right _ _).trans (max_le (by positivity) ?_)
        have hw60 : 0 < w6 d (g.1 : ℝ) + 60 := by linarith
        have : 1 - (|(g.2 : ℝ)| - 3) / (w6 d (g.1 : ℝ) + 60) =
            (w6 d (g.1 : ℝ) - |(g.2 : ℝ)| + 63) / (w6 d (g.1 : ℝ) + 60) := by
          field_simp [hw60.ne']; ring
        rw [this]
        exact div_le_div₀ (by norm_num) (by linarith) hw_p (by linarith)
      have hh4 : hCell d g ^ 4 ≤ (1563 : ℝ) ^ 4 * (w6 d (g.1 : ℝ)) ^ (-4 : ℝ) := by
        calc hCell d g ^ 4 ≤ (1563 / w6 d (g.1 : ℝ)) ^ 4 :=
              pow_le_pow_left₀ (hCell_nonneg d g) hh_le 4
          _ = (1563 : ℝ) ^ 4 * (w6 d (g.1 : ℝ)) ^ (-4 : ℝ) := by
              rw [div_pow, div_eq_mul_inv, Real.rpow_neg hw_p.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hD1 : (D g) ^ ((1 : ℝ) / 4) ≤ (25344 : ℝ) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (hD_nn g hgG) (hD_le g hgG) (by norm_num)
      have hw7 : (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * (w6 d (g.1 : ℝ)) ^ (-4 : ℝ) =
          (w6 d (g.1 : ℝ)) ^ (-7 : ℝ) := by rw [← Real.rpow_add hw_p]; norm_num
      dsimp only [f]
      calc C_A * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * hCell d g ^ 4 * (D g) ^ ((1 : ℝ) / 4)
          ≤ C_A * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) *
              ((1563 : ℝ) ^ 4 * (w6 d (g.1 : ℝ)) ^ (-4 : ℝ)) * (25344 : ℝ) ^ ((1 : ℝ) / 4) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hh4 (by positivity)) hD1
              (Real.rpow_nonneg (hD_nn g hgG) _) (by positivity)
        _ = C_A * (25344 : ℝ) ^ ((1 : ℝ) / 4) * (1563 : ℝ) ^ 4 *
              ((w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * (w6 d (g.1 : ℝ)) ^ (-4 : ℝ)) := by ring
        _ = C_A * (25344 : ℝ) ^ ((1 : ℝ) / 4) * (1563 : ℝ) ^ 4 * (w6 d (g.1 : ℝ)) ^ (-7 : ℝ) := by
            rw [hw7]
    have hcard_yLayer : ∀ k ∈ K_C, ((yLayer k).card : ℝ) ≤ 3140 := fun k _ => by
      have hceil_lt : (⌈w6 d (k : ℝ)⌉ : ℝ) - (⌊w6 d (k : ℝ)⌋ : ℝ) < 2 := by
        linarith [Int.ceil_lt_add_one (w6 d (k : ℝ)), Int.lt_floor_add_one (w6 d (k : ℝ))]
      have hdiff_le : ⌈w6 d (k : ℝ)⌉ - ⌊w6 d (k : ℝ)⌋ ≤ 2 := by
        have : (⌈w6 d (k : ℝ)⌉ - ⌊w6 d (k : ℝ)⌋ : ℝ) < 2 := by push_cast; exact hceil_lt
        have : ⌈w6 d (k : ℝ)⌉ - ⌊w6 d (k : ℝ)⌋ < 2 := by exact_mod_cast this
        omega
      have hc1 : (Finset.Icc (⌊w6 d (k : ℝ)⌋ - 1501) (⌈w6 d (k : ℝ)⌉ + 66)).card ≤ 1570 := by
        rw [Int.card_Icc]; omega
      have hc2 : (Finset.Icc (-⌈w6 d (k : ℝ)⌉ - 66) (-⌊w6 d (k : ℝ)⌋ + 1501)).card ≤ 1570 := by
        rw [Int.card_Icc]; omega
      have hu : (yLayer k).card ≤ 3140 := (Finset.card_union_le _ _).trans (by omega)
      exact_mod_cast hu
    set C0 : ℝ := C_A * (25344 : ℝ) ^ ((1 : ℝ) / 4) * (1563 : ℝ) ^ 4
    have hC0_nn : 0 ≤ C0 := by dsimp [C0]; positivity
    calc ∑ g ∈ G_C, f g
        ≤ ∑ g ∈ G_C, C0 * (w6 d (g.1 : ℝ)) ^ (-7 : ℝ) := Finset.sum_le_sum hterm_C
      _ ≤ ∑ g ∈ boxC, C0 * (w6 d (g.1 : ℝ)) ^ (-7 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun g _ _ => by
            positivity [w6_pos hd_pos (x := (g.1 : ℝ))]
      _ = ∑ k ∈ K_C, ∑ g ∈ (yLayer k).image (fun m => (k, m)),
            C0 * (w6 d (g.1 : ℝ)) ^ (-7 : ℝ) := by
          refine Finset.sum_biUnion fun k₁ _ k₂ _ hne => ?_
          dsimp [Function.onFun]; rw [Finset.disjoint_left]
          intro g h1 h2; simp only [Finset.mem_image] at h1 h2
          rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩
          exact hne (Prod.mk.inj h).1.symm
      _ ≤ ∑ k ∈ K_C, C0 * 3140 * (6 : ℝ) ^ ((14 : ℝ) / 5) * (rx d (k : ℝ)) ^ (-(14 : ℝ) / 5) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
          simp only [Finset.sum_const, nsmul_eq_mul]
          have hrx := w6_neg_rpow_le_rx (x := (k : ℝ)) (α := (7 : ℝ)) hd (by norm_num)
          have hrw : (2 : ℝ) * 7 / 5 = (14 : ℝ) / 5 := by norm_num
          rw [hrw, show -((14 : ℝ) / 5) = -(14 : ℝ) / 5 by ring] at hrx
          calc ((yLayer k).card : ℝ) * (C0 * (w6 d (k : ℝ)) ^ (-7 : ℝ))
              ≤ 3140 * (C0 * (w6 d (k : ℝ)) ^ (-7 : ℝ)) :=
                mul_le_mul_of_nonneg_right (hcard_yLayer k hk) (by positivity [w6_pos hd_pos (x := (k : ℝ))])
            _ = C0 * 3140 * (w6 d (k : ℝ)) ^ (-7 : ℝ) := by ring
            _ ≤ C0 * 3140 * ((6 : ℝ) ^ ((14 : ℝ) / 5) * (rx d (k : ℝ)) ^ (-(14 : ℝ) / 5)) :=
                mul_le_mul_of_nonneg_left hrx (by positivity)
            _ = C0 * 3140 * (6 : ℝ) ^ ((14 : ℝ) / 5) * (rx d (k : ℝ)) ^ (-(14 : ℝ) / 5) := by ring
      _ = C0 * 3140 * (6 : ℝ) ^ ((14 : ℝ) / 5) *
            ∑ k ∈ K_C, (rx d (k : ℝ)) ^ (-(14 : ℝ) / 5) := (Finset.mul_sum _ _ _).symm
      _ ≤ C_C_tot := by
          have hsum_rx := sum_rx_neg_rpow_le_const (α := (14 : ℝ) / 5) hd (by norm_num)
            (summable_succ_rpow_neg (by norm_num : (1 : ℝ) < 14 / 5)) K_C
            (fun k hk => by
              simp only [K_C, Finset.mem_Icc] at hk
              refine ⟨by omega, ?_⟩
              have : (k : ℝ) ≤ (⌊d⌋ : ℝ) + 7 := by exact_mod_cast hk.2
              linarith [Int.floor_le d])
          rw [show -((14 : ℝ) / 5) = -(14 : ℝ) / 5 by ring] at hsum_rx
          exact mul_le_mul_of_nonneg_left hsum_rx (by positivity)
  linarith

/-! ## Section 6e: Ball-Overlap Bound, `I_weak`, `I_jump` & Final Assembly -/

/-- Universal comparison of `w₆(z 0)⁻³` to `w₆(g.1)⁻³` on `closedBall (g.1, g.2) 3`. -/
lemma w6_neg3_le_on_dist_le_3 {d : ℝ} (hd : 100 < d) {g : ℤ × ℤ} {z : Plane}
    (hz : dist z (WithLp.toLp 2 ![(g.1 : ℝ), (g.2 : ℝ)]) ≤ 3) :
    (w6 d (z 0)) ^ (-3 : ℝ) ≤ (10000 : ℝ) ^ 3 * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) := by
  have hd_pos : 0 < d := by linarith
  have hwz_pos : 0 < w6 d (z 0) := w6_pos hd_pos
  have hwg_pos : 0 < w6 d (g.1 : ℝ) := w6_pos hd_pos
  by_cases hbig : 10000 ≤ w6 d (g.1 : ℝ)
  · have hhalf := w6_ge_half_of_dist_le_3 hd hbig hz
    have h1 : (w6 d (z 0)) ^ (-3 : ℝ) ≤ (w6 d (g.1 : ℝ) / 2) ^ (-3 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hhalf (by norm_num)
    have h2 : (w6 d (g.1 : ℝ) / 2) ^ (-3 : ℝ) = 8 * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) := by
      rw [Real.rpow_neg (by linarith), Real.rpow_neg hwg_pos.le,
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
      field_simp [hwg_pos.ne']; ring
    linarith [Real.rpow_nonneg hwg_pos.le (-3 : ℝ)]
  · push Not at hbig
    have h1 : (w6 d (z 0)) ^ (-3 : ℝ) ≤ 1 := by
      rw [Real.rpow_neg hwz_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_w6 hd_pos))
    have h2 : (10000 : ℝ) ^ (-3 : ℝ) ≤ (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hwg_pos hbig.le (by norm_num)
    have h3 : (10000 : ℝ) ^ 3 * (10000 : ℝ) ^ (-3 : ℝ) = 1 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 10000),
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    nlinarith

/-- For any edge `e ∈ VoronoiEdge (sites p)` and `t ∈ [0, 1]`, the dual segment point
`e.pSite + t • (e.qSite - e.pSite)` lies within distance `2` of any point `y` on
`e.voronoiSeg ∪ e.dualSeg`, and `dist e.pSite y ≤ 2`. -/
lemma dist_dualPt_and_pSite_le_two {ι : Type u} (p : ι → Plane)
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (e : VoronoiEdge (sites p)) {y : Plane} (hy : y ∈ e.voronoiSeg ∨ y ∈ e.dualSeg)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (e.pSite + t • (e.qSite - e.pSite)) y ≤ 2 ∧ dist e.pSite y ≤ 2 := by
  have hpq : dist e.pSite e.qSite ≤ 2 := e.a_le_two p hcov rfl
  rcases hy with hyv | hyd
  · rcases hyv with ⟨a, b, ha, hb, hab, hy_eq⟩
    have hcell_le_one : ∀ x s, x ∈ voronoiCell (sites p) s → dist s x ≤ 1 := by
      intro x s hx
      obtain ⟨i, hi⟩ := hcov x
      rw [Metric.mem_closedBall] at hi
      rw [dist_comm]
      exact (hx (p i) ⟨i, rfl⟩).trans hi
    have hp_le : dist e.pSite y ≤ 1 := by
      rw [← hy_eq, dist_comm]
      have h1 := hcell_le_one e.cMinus e.pSite e.cMinus_mem_voronoiCell_p
      have h2 := hcell_le_one e.cPlus e.pSite e.cPlus_mem_voronoiCell_p
      rw [dist_comm] at h1 h2
      have hm := (convex_closedBall e.pSite 1)
        (by simpa [Metric.mem_closedBall] using h1)
        (by simpa [Metric.mem_closedBall] using h2) ha hb hab
      simpa [Metric.mem_closedBall] using hm
    have hq_le : dist e.qSite y ≤ 1 := by
      rw [← hy_eq, dist_comm]
      have h1 := hcell_le_one e.cMinus e.qSite e.cMinus_mem_voronoiCell_q
      have h2 := hcell_le_one e.cPlus e.qSite e.cPlus_mem_voronoiCell_q
      rw [dist_comm] at h1 h2
      have hm := (convex_closedBall e.qSite 1)
        (by simpa [Metric.mem_closedBall] using h1)
        (by simpa [Metric.mem_closedBall] using h2) ha hb hab
      simpa [Metric.mem_closedBall] using hm
    have hconv : e.pSite + t • (e.qSite - e.pSite) = (1 - t) • e.pSite + t • e.qSite := by module
    refine ⟨?_, hp_le.trans (by norm_num)⟩
    rw [hconv]
    have hmem : (1 - t) • e.pSite + t • e.qSite ∈ Metric.closedBall y 1 :=
      (convex_closedBall y 1) (by simpa [Metric.mem_closedBall] using hp_le)
        (by simpa [Metric.mem_closedBall] using hq_le)
        (sub_nonneg.mpr ht.2) ht.1 (by ring)
    exact (by simpa [Metric.mem_closedBall] using hmem : dist _ y ≤ 1).trans (by norm_num)
  · rcases hyd with ⟨a, b, ha, hb, hab, hy_eq⟩
    have ha_eq : a = 1 - b := by linarith
    have hy_sub : y = e.pSite + b • (e.qSite - e.pSite) := by
      rw [← hy_eq, ha_eq]; module
    have hnorm_pq : ‖e.qSite - e.pSite‖ ≤ 2 := by
      rwa [← dist_eq_norm, dist_comm]
    refine ⟨?_, ?_⟩
    · rw [hy_sub, dist_eq_norm]
      have : (e.pSite + t • (e.qSite - e.pSite)) - (e.pSite + b • (e.qSite - e.pSite)) =
          (t - b) • (e.qSite - e.pSite) := by module
      rw [this, norm_smul, Real.norm_eq_abs]
      have htb : |t - b| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2, ha, hb]
      nlinarith [norm_nonneg (e.qSite - e.pSite)]
    · rw [hy_sub, dist_eq_norm]
      have : e.pSite - (e.pSite + b • (e.qSite - e.pSite)) = (-b) • (e.qSite - e.pSite) := by module
      rw [this, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hb]
      nlinarith [norm_nonneg (e.qSite - e.pSite)]

/-- **Ball-overlap lemma**: for any grid `G ⊆ [-6, d+6] × [-w₆(g.1)-66, w₆(g.1)+66]`,
summing `mCell g * macroD' (mkG g.1 g.2)` over deep interior cells `G_B` is bounded by
`4356` times the weighted edge surplus on `E`. -/
theorem sum_mCell_macroD'_le_surplus {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {d : ℝ} (hd : 100 < d) {x₀ : Plane} (hx₀ : twice p x₀)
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
    ∑ g ∈ G_B, mCell g * macroD' p hlf hcov (uReal p x₀) (mkG g) ≤
      4356 * ∑ e ∈ E, segS (uReal p x₀) e 0 e.ell *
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
  calc ∑ g ∈ G_B, mCell g * macroD' p hlf hcov (uReal p x₀) (mkG g)
      = ∑ g ∈ G_B, ∑ e ∈ ballEdges p hlf hcov (mkG g) 30 (by norm_num),
          mCell g * segS (uReal p x₀) e 0 e.ell :=
        Finset.sum_congr rfl fun g _ => Finset.mul_sum _ _ _
    _ ≤ ∑ g ∈ G_B, ∑ e ∈ ballEdges p hlf hcov (mkG g) 30 (by norm_num),
          I_e e * segS (uReal p x₀) e 0 e.ell :=
        Finset.sum_le_sum fun g hg => Finset.sum_le_sum fun e he =>
          mul_le_mul_of_nonneg_right (hint_ge g hg e he)
            (segS_nonneg hlf hcov hx₀ e le_rfl le_rfl)
    _ ≤ ∑ g ∈ G_B, ∑ e ∈ E,
          if e ∈ ballEdges p hlf hcov (mkG g) 30 (by norm_num) then
            I_e e * segS (uReal p x₀) e 0 e.ell
          else 0 := by
        refine Finset.sum_le_sum fun g hg => ?_
        rw [← Finset.sum_filter,
            show E.filter (fun e => e ∈ ballEdges p hlf hcov (mkG g) 30 (by norm_num)) =
              ballEdges p hlf hcov (mkG g) 30 (by norm_num) from
              Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (hsubE g hg))]
    _ = ∑ e ∈ E, ∑ g ∈ G_B,
          if e ∈ ballEdges p hlf hcov (mkG g) 30 (by norm_num) then
            I_e e * segS (uReal p x₀) e 0 e.ell
          else 0 := Finset.sum_comm
    _ = ∑ e ∈ E, ((G_B.filter fun g => e ∈ ballEdges p hlf hcov (mkG g) 30 (by norm_num)).card : ℝ) *
          (I_e e * segS (uReal p x₀) e 0 e.ell) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ e ∈ E, 4356 * (I_e e * segS (uReal p x₀) e 0 e.ell) :=
        Finset.sum_le_sum fun e he =>
          mul_le_mul_of_nonneg_right (hcard_g e he)
            (mul_nonneg (hI_nn e) (segS_nonneg hlf hcov hx₀ e le_rfl le_rfl))
    _ = 4356 * ∑ e ∈ E, segS (uReal p x₀) e 0 e.ell * I_e e := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring

set_option maxHeartbeats 1200000 in
/-- **Vertex `φ₆` weak error absorption (`I_weak`)**: unconditional bound via
`real_weighted_area_bound_eq4`, `abs_phi6_le_w_h`, `hDist_le_hCell`,
`w6_neg3_le_on_dist_le_3`, and `sum_cell_absorption_grid_le`. -/
theorem sum_vertex_weak_error_le {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {d : ℝ} (hd : 100 < d) {x₀ : Plane} (hx₀ : twice p x₀)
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
      (1 / 128) * (∑ e ∈ E, segS (uReal p x₀) e 0 e.ell *
        ∫ t in (0 : ℝ)..1, chi6 d (γ e t 0) * rho6 d (γ e t)) +
      (C_A_tot + C_B_tot + C_C_tot) := by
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
  let D : ℤ × ℤ → ℝ := fun g => macroD' p hlf hcov (uReal p x₀) (mkG g)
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
      ∑ g ∈ G, C_A * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * hCell d g ^ 4 * (D g) ^ ((1 : ℝ) / 4) := by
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
      _ ≤ ∑ g ∈ G, C_A * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * hCell d g ^ 4 * (D g) ^ ((1 : ℝ) / 4) := by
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
              fV c ≤ C₄ * (D g) ^ ((1 : ℝ) / 4) :=
            (Finset.sum_le_sum_of_subset_of_nonneg hsubV fun c _ _ => hfV_nn c).trans
              (real_weighted_area_bound_eq4 p hlf hcov hx₀ (mkG g))
          calc (∑ c ∈ (V.filter fun c => (⌊c 0⌋, ⌊c 1⌋) ∈ G).filter (fun c => (⌊c 0⌋, ⌊c 1⌋) = g), fV c) *
                (C_w * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * hCell d g ^ 4)
              ≤ (C₄ * (D g) ^ ((1 : ℝ) / 4)) *
                  (C_w * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * hCell d g ^ 4) :=
                mul_le_mul_of_nonneg_right harea
                  (by positivity [w6_pos hd_pos (x := (g.1 : ℝ)), hCell_nonneg d g])
            _ = C_A * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * hCell d g ^ 4 * (D g) ^ ((1 : ℝ) / 4) := by
                dsimp [C_A]; ring
  have habs := sum_cell_absorption_grid_le hd hCA_pos hc₁_pos G hG D
    (fun g _ => macroD'_nonneg p hlf hcov hx₀ (mkG g))
    (fun g _ => macroD'_le_const p hlf hcov hx₀ (mkG g))
  have hov := sum_mCell_macroD'_le_surplus p hlf hcov hd hx₀ W hW_pos hW G hG
  calc ∑ c ∈ V, |∫ z in realDualPolygon p hlf hcov c,
        ((nearestDist p hlf hcov c) ^ 2 - 1) / 3 * phi6_prod d (toP z) ∂volume|
      ≤ ∑ g ∈ G, C_A * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * hCell d g ^ 4 * (D g) ^ ((1 : ℝ) / 4) :=
        hgroup
    _ ≤ (c₁ / 2) * (∑ g ∈ G.filter fun g => 10000 ≤ w6 d (g.1 : ℝ) ∧ |(g.2 : ℝ)| < w6 d (g.1 : ℝ) - 1500,
          c₂ * hCell d g ^ 6 / w6 d (g.1 : ℝ) * D g) + (C_A_tot + C_B_tot + C_C_tot) := habs
    _ ≤ (c₁ / 2) * (4356 * ∑ e ∈ E, segS (uReal p x₀) e 0 e.ell *
          ∫ t in (0 : ℝ)..1, chi6 d (γ e t 0) * rho6 d (γ e t)) +
        (C_A_tot + C_B_tot + C_C_tot) :=
        add_le_add (mul_le_mul_of_nonneg_left hov (by positivity : (0 : ℝ) ≤ c₁ / 2)) le_rfl
    _ = (1 / 128) * (∑ e ∈ E, segS (uReal p x₀) e 0 e.ell *
          ∫ t in (0 : ℝ)..1, chi6 d (γ e t 0) * rho6 d (γ e t)) +
        (C_A_tot + C_B_tot + C_C_tot) := by dsimp [c₁]; ring

/-- **Conditional reduction of `LargeDistFlowEstimate.{u}`**: given the uniform
large-distance (`d > 100`) strip-flow estimate, `FejesToth.MainStatement.{u}` follows
unconditionally via `MainChain.mainStatement_of_largeDistFlowEstimate`. -/
theorem mainStatement_of_global_assembly
    (h : MainChain.LargeDistFlowEstimate.{u}) :
    MainStatement.{u} :=
  MainChain.mainStatement_of_largeDistFlowEstimate h

end FejesToth.GlobalAssembly
