module

public import FejesToth.LinewiseIBP
public import FejesToth.LocalLemmaCore
public import FejesToth.EdgeTypes
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

/-!
# Weighted Area Bound

Formalizes the analytic core connecting `LinewiseIBP` to the weighted area estimate:
1. **Smooth test potential `Ψ ∘ γ` along a real Voronoi edge** (`edgeCoordS`, `edgeCoordT`,
   difference-quotient step-first-in-`s`-then-in-`t` estimate, a.e. chain estimate
   `|deriv (Ψ ∘ γ) t - tauS * Ψ_s| ≤ |tauT| * L_t`, Lipschitzness, AC, and FTC).
2. **Linewise loss integral** via AC integration by parts
   (`lineLoss`, `lineLoss_nonneg`, `lineLoss_eq_sub_id_ibp`, `lineLoss_eq_length_sub_gain`,
   `gain_ge_of_lineLoss_le`, `integral_lineLoss_nonneg`).
3. **Two parallel lines / four-corner difference & crossing contradiction**
   (`four_corner_diff_eq`, `opposite_parallel_lines_lipschitz_contradiction`,
   `parallel_line_dual_direction_contradiction`).
4. **Weighted area estimate via `LocalLemmaCore.optimize_r_quarter_power`**
   (`weighted_area_bound_of_scale_estimate`, `weighted_area_cell_sum_bound`,
   `one_sub_sq_le_two_mul_one_sub`, `one_sub_le_one_sub_sq`).
-/

namespace FejesToth.WeightedAreaBound

universe u

open scoped ENNReal
open MeasureTheory Set FejesToth.LinewiseIBP

/-! ### 1. Smooth test potential `Ψ ∘ γ` along a real Voronoi edge (AC & chain estimate) -/

/-- The `e₁`-coordinate of a point relative to frame origin `o`. -/
noncomputable def frameCoordS (o e₁ z : Plane) : ℝ :=
  inner ℝ e₁ (z - o)

/-- The `e₂`-coordinate of a point relative to frame origin `o`. -/
noncomputable def frameCoordT (o e₂ z : Plane) : ℝ :=
  inner ℝ e₂ (z - o)

/-- Tangential component `τ_s = ⟨e₁, τ_e⟩` of a Voronoi edge's unit tangent. -/
noncomputable def edgeTauS {S : Set Plane} (e₁ : Plane) (e : VoronoiEdge S) : ℝ :=
  inner ℝ e₁ e.tau

/-- Transverse component `τ_t = ⟨e₂, τ_e⟩` of a Voronoi edge's unit tangent. -/
noncomputable def edgeTauT {S : Set Plane} (e₂ : Plane) (e : VoronoiEdge S) : ℝ :=
  inner ℝ e₂ e.tau

/-- Affine formula for the `e₁`-coordinate along `edgeParam e`. -/
lemma frameCoordS_edgeParam {S : Set Plane} (o e₁ : Plane) (e : VoronoiEdge S) (t : ℝ) :
    frameCoordS o e₁ (edgeParam e t) = frameCoordS o e₁ e.cMinus + t * edgeTauS e₁ e := by
  unfold frameCoordS edgeParam lineParam edgeTauS
  have hsub : e.cMinus + t • e.tau - o = (e.cMinus - o) + t • e.tau := by abel
  rw [hsub, inner_add_right, real_inner_smul_right]

/-- Affine formula for the `e₂`-coordinate along `edgeParam e`. -/
lemma frameCoordT_edgeParam {S : Set Plane} (o e₂ : Plane) (e : VoronoiEdge S) (t : ℝ) :
    frameCoordT o e₂ (edgeParam e t) = frameCoordT o e₂ e.cMinus + t * edgeTauT e₂ e := by
  unfold frameCoordT edgeParam lineParam edgeTauT
  have hsub : e.cMinus + t • e.tau - o = (e.cMinus - o) + t • e.tau := by abel
  rw [hsub, inner_add_right, real_inner_smul_right]

/-- Difference-quotient decomposition (step first in `s`, then in `t`):
if `Ψ` is `L_t`-Lipschitz in its second argument, moving from `(s(t), y(t))` to `(s(t'), y(t'))`
differs from the pure `s`-step by at most `L_t * |tauT| * |t' - t|`. -/
theorem psi_diff_step_s_then_t {S : Set Plane} (o e₁ e₂ : Plane) (e : VoronoiEdge S)
    {Ψ : ℝ → ℝ → ℝ} {L_t : ℝ}
    (hLip_t : ∀ s y₁ y₂, |Ψ s y₁ - Ψ s y₂| ≤ L_t * |y₁ - y₂|)
    (t t' : ℝ) :
    |(Ψ (frameCoordS o e₁ (edgeParam e t')) (frameCoordT o e₂ (edgeParam e t')) -
        Ψ (frameCoordS o e₁ (edgeParam e t)) (frameCoordT o e₂ (edgeParam e t))) -
      (Ψ (frameCoordS o e₁ (edgeParam e t')) (frameCoordT o e₂ (edgeParam e t)) -
        Ψ (frameCoordS o e₁ (edgeParam e t)) (frameCoordT o e₂ (edgeParam e t)))| ≤
      L_t * |edgeTauT e₂ e| * |t' - t| := by
  set s' := frameCoordS o e₁ (edgeParam e t')
  set y  := frameCoordT o e₂ (edgeParam e t)
  set y' := frameCoordT o e₂ (edgeParam e t')
  have hcancel : (Ψ s' y' - Ψ (frameCoordS o e₁ (edgeParam e t)) y) -
      (Ψ s' y - Ψ (frameCoordS o e₁ (edgeParam e t)) y) = Ψ s' y' - Ψ s' y := by ring
  rw [hcancel]
  have hy_diff : y' - y = (t' - t) * edgeTauT e₂ e := by
    change frameCoordT o e₂ (edgeParam e t') - frameCoordT o e₂ (edgeParam e t) = _
    rw [frameCoordT_edgeParam, frameCoordT_edgeParam]
    ring
  calc |Ψ s' y' - Ψ s' y|
      ≤ L_t * |y' - y| := hLip_t s' y' y
    _ = L_t * |(t' - t) * edgeTauT e₂ e| := by rw [hy_diff]
    _ = L_t * (|t' - t| * |edgeTauT e₂ e|) := by rw [abs_mul]
    _ = L_t * |edgeTauT e₂ e| * |t' - t| := by ring

private lemma affine_chain_bound {Ψ : ℝ → ℝ → ℝ} {s₀ y₀ τs τt L_t Ψ_s t : ℝ}
    (hLip_t : ∀ s y₁ y₂, |Ψ s y₁ - Ψ s y₂| ≤ L_t * |y₁ - y₂|)
    (hd_comp : DifferentiableAt ℝ (fun x => Ψ (s₀ + x * τs) (y₀ + x * τt)) t)
    (hd_s : HasDerivAt (fun s => Ψ s (y₀ + t * τt)) Ψ_s (s₀ + t * τs)) :
    |deriv (fun x => Ψ (s₀ + x * τs) (y₀ + x * τt)) t - τs * Ψ_s| ≤ |τt| * L_t := by
  let f : ℝ → ℝ := fun x => Ψ (s₀ + x * τs) (y₀ + x * τt)
  let g : ℝ → ℝ := (fun s => Ψ s (y₀ + t * τt)) ∘ (fun x => s₀ + x * τs)
  have hs_deriv : HasDerivAt (fun x => s₀ + x * τs) τs t := by
    simpa [one_mul] using ((hasDerivAt_id t).mul_const τs).const_add s₀
  have hg_deriv : HasDerivAt g (τs * Ψ_s) t := by
    have hcomp := HasDerivAt.comp t hd_s hs_deriv
    rwa [mul_comm Ψ_s τs] at hcomp
  have hf_slope : Filter.Tendsto (slope f t) (nhdsWithin t {t}ᶜ) (nhds (deriv f t)) :=
    hasDerivAt_iff_tendsto_slope.mp hd_comp.hasDerivAt
  have hg_slope : Filter.Tendsto (slope g t) (nhdsWithin t {t}ᶜ) (nhds (τs * Ψ_s)) :=
    hasDerivAt_iff_tendsto_slope.mp hg_deriv
  have hsub_tendsto :
      Filter.Tendsto (fun x => |slope f t x - slope g t x|)
        (nhdsWithin t {t}ᶜ) (nhds |deriv f t - τs * Ψ_s|) :=
    (hf_slope.sub hg_slope).abs
  have hev : ∀ᶠ x in nhdsWithin t {t}ᶜ,
      |slope f t x - slope g t x| ≤ |τt| * L_t := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hne : x - t ≠ 0 := sub_ne_zero.mpr hx
    have habs_pos : 0 < |x - t| := abs_pos.mpr hne
    have hslope_eq : slope f t x - slope g t x =
        (Ψ (s₀ + x * τs) (y₀ + x * τt) - Ψ (s₀ + x * τs) (y₀ + t * τt)) / (x - t) := by
      simp only [slope_def_field, f, g, Function.comp_apply]
      ring
    rw [hslope_eq, abs_div, div_le_iff₀ habs_pos]
    have hdiff : (y₀ + x * τt) - (y₀ + t * τt) = (x - t) * τt := by ring
    calc |Ψ (s₀ + x * τs) (y₀ + x * τt) - Ψ (s₀ + x * τs) (y₀ + t * τt)|
        ≤ L_t * |(y₀ + x * τt) - (y₀ + t * τt)| := hLip_t _ _ _
      _ = L_t * |(x - t) * τt| := by rw [hdiff]
      _ = L_t * (|x - t| * |τt|) := by rw [abs_mul]
      _ = |τt| * L_t * |x - t| := by ring
  exact le_of_tendsto hsub_tendsto hev

/-- Chain-rule error estimate along a real Voronoi edge:
at any point `t` where `Ψ ∘ γ` is differentiable and `s ↦ Ψ s (y(t))` has derivative `Ψ_s`,
`|deriv (Ψ ∘ γ) t - τ_s * Ψ_s| ≤ |τ_t| * L_t`. -/
theorem psi_edge_deriv_sub_tauS_mul_le {S : Set Plane} (o e₁ e₂ : Plane) (e : VoronoiEdge S)
    {Ψ : ℝ → ℝ → ℝ} {L_t Ψ_s t : ℝ}
    (hLip_t : ∀ s y₁ y₂, |Ψ s y₁ - Ψ s y₂| ≤ L_t * |y₁ - y₂|)
    (hd_comp : DifferentiableAt ℝ
      (fun x => Ψ (frameCoordS o e₁ (edgeParam e x)) (frameCoordT o e₂ (edgeParam e x))) t)
    (hd_s : HasDerivAt (fun s => Ψ s (frameCoordT o e₂ (edgeParam e t))) Ψ_s
      (frameCoordS o e₁ (edgeParam e t))) :
    |deriv (fun x => Ψ (frameCoordS o e₁ (edgeParam e x)) (frameCoordT o e₂ (edgeParam e x))) t -
      edgeTauS e₁ e * Ψ_s| ≤ |edgeTauT e₂ e| * L_t := by
  have hs_eq : ∀ x, frameCoordS o e₁ (edgeParam e x) =
      frameCoordS o e₁ e.cMinus + x * edgeTauS e₁ e :=
    fun x => frameCoordS_edgeParam o e₁ e x
  have hy_eq : ∀ x, frameCoordT o e₂ (edgeParam e x) =
      frameCoordT o e₂ e.cMinus + x * edgeTauT e₂ e :=
    fun x => frameCoordT_edgeParam o e₂ e x
  have hf_eq : (fun x => Ψ (frameCoordS o e₁ (edgeParam e x))
      (frameCoordT o e₂ (edgeParam e x))) =
      fun x => Ψ (frameCoordS o e₁ e.cMinus + x * edgeTauS e₁ e)
        (frameCoordT o e₂ e.cMinus + x * edgeTauT e₂ e) := by
    funext x; rw [hs_eq x, hy_eq x]
  rw [hf_eq] at hd_comp ⊢
  rw [hy_eq t, hs_eq t] at hd_s
  exact affine_chain_bound hLip_t hd_comp hd_s

/-- Joint Lipschitzness of `Ψ ∘ edgeParam e` on `uIcc t₁ t₂`. -/
theorem psi_edge_lipschitzOnWith {S : Set Plane} (o e₁ e₂ : Plane) (e : VoronoiEdge S)
    {Ψ : ℝ → ℝ → ℝ} {L_s L_t : NNReal} {t₁ t₂ : ℝ}
    (hLip_s : ∀ s₁ s₂ y, |Ψ s₁ y - Ψ s₂ y| ≤ (L_s : ℝ) * |s₁ - s₂|)
    (hLip_t : ∀ s y₁ y₂, |Ψ s y₁ - Ψ s y₂| ≤ (L_t : ℝ) * |y₁ - y₂|) :
    LipschitzOnWith
      (L_s * ⟨|edgeTauS e₁ e|, abs_nonneg _⟩ + L_t * ⟨|edgeTauT e₂ e|, abs_nonneg _⟩)
      (fun x => Ψ (frameCoordS o e₁ (edgeParam e x)) (frameCoordT o e₂ (edgeParam e x)))
      (uIcc t₁ t₂) := by
  refine LipschitzOnWith.of_dist_le_mul fun x _ z _ => ?_
  set sx := frameCoordS o e₁ (edgeParam e x)
  set sz := frameCoordS o e₁ (edgeParam e z)
  set yx := frameCoordT o e₂ (edgeParam e x)
  set yz := frameCoordT o e₂ (edgeParam e z)
  have hs_diff : sx - sz = (x - z) * edgeTauS e₁ e := by
    change frameCoordS o e₁ (edgeParam e x) - frameCoordS o e₁ (edgeParam e z) = _
    rw [frameCoordS_edgeParam, frameCoordS_edgeParam]; ring
  have hy_diff : yx - yz = (x - z) * edgeTauT e₂ e := by
    change frameCoordT o e₂ (edgeParam e x) - frameCoordT o e₂ (edgeParam e z) = _
    rw [frameCoordT_edgeParam, frameCoordT_edgeParam]; ring
  rw [Real.dist_eq, Real.dist_eq]
  have htri : |Ψ sx yx - Ψ sz yz| ≤ |Ψ sx yx - Ψ sz yx| + |Ψ sz yx - Ψ sz yz| := by
    have : Ψ sx yx - Ψ sz yz = (Ψ sx yx - Ψ sz yx) + (Ψ sz yx - Ψ sz yz) := by ring
    rw [this]; exact abs_add_le _ _
  have h1 : |Ψ sx yx - Ψ sz yx| ≤ (L_s : ℝ) * |edgeTauS e₁ e| * |x - z| := by
    calc |Ψ sx yx - Ψ sz yx|
        ≤ (L_s : ℝ) * |sx - sz| := hLip_s sx sz yx
      _ = (L_s : ℝ) * |(x - z) * edgeTauS e₁ e| := by rw [hs_diff]
      _ = (L_s : ℝ) * (|x - z| * |edgeTauS e₁ e|) := by rw [abs_mul]
      _ = (L_s : ℝ) * |edgeTauS e₁ e| * |x - z| := by ring
  have h2 : |Ψ sz yx - Ψ sz yz| ≤ (L_t : ℝ) * |edgeTauT e₂ e| * |x - z| := by
    calc |Ψ sz yx - Ψ sz yz|
        ≤ (L_t : ℝ) * |yx - yz| := hLip_t sz yx yz
      _ = (L_t : ℝ) * |(x - z) * edgeTauT e₂ e| := by rw [hy_diff]
      _ = (L_t : ℝ) * (|x - z| * |edgeTauT e₂ e|) := by rw [abs_mul]
      _ = (L_t : ℝ) * |edgeTauT e₂ e| * |x - z| := by ring
  have hK : ((L_s * ⟨|edgeTauS e₁ e|, abs_nonneg _⟩ +
      L_t * ⟨|edgeTauT e₂ e|, abs_nonneg _⟩ : NNReal) : ℝ) =
      (L_s : ℝ) * |edgeTauS e₁ e| + (L_t : ℝ) * |edgeTauT e₂ e| := rfl
  rw [hK]
  linarith

/-- Absolute continuity and FTC for `Ψ ∘ edgeParam e` along any subsegment `[t₁, t₂]` of a
real Voronoi edge `e`. -/
theorem psi_edge_ftc {S : Set Plane} (o e₁ e₂ : Plane) (e : VoronoiEdge S)
    {Ψ : ℝ → ℝ → ℝ} {L_s L_t : NNReal} {t₁ t₂ : ℝ}
    (hLip_s : ∀ s₁ s₂ y, |Ψ s₁ y - Ψ s₂ y| ≤ (L_s : ℝ) * |s₁ - s₂|)
    (hLip_t : ∀ s y₁ y₂, |Ψ s y₁ - Ψ s y₂| ≤ (L_t : ℝ) * |y₁ - y₂|) :
    ∫ x in t₁..t₂,
      deriv (fun t => Ψ (frameCoordS o e₁ (edgeParam e t)) (frameCoordT o e₂ (edgeParam e t))) x =
      Ψ (frameCoordS o e₁ (edgeParam e t₂)) (frameCoordT o e₂ (edgeParam e t₂)) -
        Ψ (frameCoordS o e₁ (edgeParam e t₁)) (frameCoordT o e₂ (edgeParam e t₁)) :=
  (psi_edge_lipschitzOnWith o e₁ e₂ e hLip_s hLip_t).absolutelyContinuousOnInterval.integral_deriv_eq_sub

/-! ### 2. Linewise loss integral via AC IBP -/

/-- Weighted linewise slope-deficit (loss) integral `∫ s in a..b, (1 - deriv f s) * φ s`. -/
noncomputable def lineLoss (f φ : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ s in a..b, (1 - deriv f s) * φ s

/-- Nonnegativity of `lineLoss f φ a b` for any `1`-Lipschitz `f` on `[a, b]` (`a ≤ b`) and
nonnegative test function `φ`. -/
theorem lineLoss_nonneg {f φ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b)
    (hLip : LipschitzOnWith 1 f (uIcc a b))
    (hφ_nn : ∀ s ∈ Ioc a b, 0 ≤ φ s) :
    0 ≤ lineLoss f φ a b := by
  unfold lineLoss
  rw [intervalIntegral.integral_of_le hab]
  apply MeasureTheory.integral_nonneg_of_ae
  have hae : ∀ᵐ s, s ∈ uIcc a b → |deriv f s| ≤ 1 :=
    ae_abs_deriv_le_one_of_lipschitzOnWith_one hLip
  filter_upwards [MeasureTheory.ae_restrict_of_ae hae,
    MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s hs hmem
  have hb : |deriv f s| ≤ 1 := hs (by rw [uIcc_of_le hab]; exact Ioc_subset_Icc_self hmem)
  exact mul_nonneg (by linarith [(abs_le.mp hb).2]) (hφ_nn s hmem)

/-- AC integration by parts identity for the linewise loss integral:
`∫ s in a..b, (1 - deriv f s) * φ s = ∫ s in a..b, (f s - s) * deriv φ s`
(using only absolute continuity of `f`). -/
theorem lineLoss_eq_sub_id_ibp {f φ : ℝ → ℝ} {a b : ℝ}
    (hLip : LipschitzOnWith 1 f (uIcc a b))
    (hφ : AbsolutelyContinuousOnInterval φ a b)
    (hφa : φ a = 0) (hφb : φ b = 0) :
    lineLoss f φ a b = ∫ s in a..b, (f s - s) * deriv φ s := by
  unfold lineLoss
  have h := sub_id_linewise_ibp_sub_one hLip hφ hφa hφb
  rw [h, ← intervalIntegral.integral_neg]
  congr 1; ext s; ring

/-- Unweighted linewise loss equals length minus gain (FTC for `1`-Lipschitz functions):
`∫ s in a..b, (1 - deriv f s) = (b - a) - (f b - f a)`. -/
theorem lineLoss_const_one_eq_length_sub_gain {f : ℝ → ℝ} {a b : ℝ}
    (hLip : LipschitzOnWith 1 f (uIcc a b)) :
    lineLoss f (fun _ => 1) a b = (b - a) - (f b - f a) := by
  unfold lineLoss
  simp only [mul_one]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    hLip.absolutelyContinuousOnInterval.intervalIntegrable_deriv]
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one,
    hLip.absolutelyContinuousOnInterval.integral_deriv_eq_sub]

/-- If the unweighted linewise loss on `[a, b]` is strictly less than `δ`, then `f` grows by
strictly more than `(b - a) - δ`. -/
theorem gain_gt_of_lineLoss_lt {f : ℝ → ℝ} {a b δ : ℝ}
    (hLip : LipschitzOnWith 1 f (uIcc a b))
    (hloss : lineLoss f (fun _ => 1) a b < δ) :
    (b - a) - δ < f b - f a := by
  rw [lineLoss_const_one_eq_length_sub_gain hLip] at hloss
  linarith

/-- Integrating any nonnegative linewise loss family against an arbitrary transverse measure `μ`
yields a nonnegative result. -/
theorem integral_lineLoss_nonneg {μ : Measure ℝ} {L : ℝ → ℝ}
    (hL_nn : ∀ t, 0 ≤ L t) :
    0 ≤ ∫ t, L t ∂μ :=
  MeasureTheory.integral_nonneg hL_nn

/-! ### 3. Two parallel lines & four-corner difference -/

/-- Exact four-corner difference identity on the rotated frame `(o, e₁, e₂)`. -/
lemma four_corner_diff_eq (u : Plane → ℝ) (o e₁ e₂ : Plane) (s₁ s₂ t₁ t₂ : ℝ) :
    (u (framePt o e₁ e₂ s₂ t₁) - u (framePt o e₁ e₂ s₁ t₁)) -
      (u (framePt o e₁ e₂ s₂ t₂) - u (framePt o e₁ e₂ s₁ t₂)) =
    (u (framePt o e₁ e₂ s₂ t₁) - u (framePt o e₁ e₂ s₂ t₂)) -
      (u (framePt o e₁ e₂ s₁ t₁) - u (framePt o e₁ e₂ s₁ t₂)) := by
  ring

/-- Four-corner Lipschitz bound: if `u` is `1`-Lipschitz on `rotSquare o e₁ e₂ a` and all four
corners lie in the square, the difference of horizontal gains along `t₁` and `t₂` is at most
`2 * |t₁ - t₂|`. -/
theorem four_corner_gain_diff_le {u : Plane → ℝ} {o e₁ e₂ : Plane} {a s₁ s₂ t₁ t₂ : ℝ}
    (he₂ : ‖e₂‖ = 1)
    (hLip : LipschitzOnWith 1 u (rotSquare o e₁ e₂ a))
    (hs₁ : |s₁| ≤ a) (hs₂ : |s₂| ≤ a) (ht₁ : |t₁| ≤ a) (ht₂ : |t₂| ≤ a) :
    |(u (framePt o e₁ e₂ s₂ t₁) - u (framePt o e₁ e₂ s₁ t₁)) -
      (u (framePt o e₁ e₂ s₂ t₂) - u (framePt o e₁ e₂ s₁ t₂))| ≤ 2 * |t₁ - t₂| := by
  rw [four_corner_diff_eq]
  have hdist : ∀ s : ℝ,
      dist (framePt o e₁ e₂ s t₁) (framePt o e₁ e₂ s t₂) = |t₁ - t₂| := by
    intro s
    rw [dist_eq_norm]
    have hsub : framePt o e₁ e₂ s t₁ - framePt o e₁ e₂ s t₂ = (t₁ - t₂) • e₂ := by
      unfold framePt; simp only [sub_smul]; abel
    rw [hsub, norm_smul, Real.norm_eq_abs, he₂, mul_one]
  have h2 : |u (framePt o e₁ e₂ s₂ t₁) - u (framePt o e₁ e₂ s₂ t₂)| ≤ |t₁ - t₂| := by
    have h := hLip.dist_le_mul _ ⟨s₂, t₁, hs₂, ht₁, rfl⟩ _ ⟨s₂, t₂, hs₂, ht₂, rfl⟩
    rw [NNReal.coe_one, one_mul, Real.dist_eq, hdist] at h
    exact h
  have h1 : |u (framePt o e₁ e₂ s₁ t₁) - u (framePt o e₁ e₂ s₁ t₂)| ≤ |t₁ - t₂| := by
    have h := hLip.dist_le_mul _ ⟨s₁, t₁, hs₁, ht₁, rfl⟩ _ ⟨s₁, t₂, hs₁, ht₂, rfl⟩
    rw [NNReal.coe_one, one_mul, Real.dist_eq, hdist] at h
    exact h
  linarith [abs_sub (u (framePt o e₁ e₂ s₂ t₁) - u (framePt o e₁ e₂ s₂ t₂))
    (u (framePt o e₁ e₂ s₁ t₁) - u (framePt o e₁ e₂ s₁ t₂))]

/-- Two parallel lines contradiction: a `1`-Lipschitz function on `rotSquare o e₁ e₂ a`
cannot increase by `> (s₂ - s₁) - δ` along `t₁` and decrease by `> (s₂ - s₁) - δ` along `t₂`
when `(s₂ - s₁) - δ > |t₁ - t₂|`. -/
theorem opposite_parallel_lines_lipschitz_contradiction
    {u : Plane → ℝ} {o e₁ e₂ : Plane} {a s₁ s₂ t₁ t₂ δ : ℝ}
    (he₂ : ‖e₂‖ = 1)
    (hLip : LipschitzOnWith 1 u (rotSquare o e₁ e₂ a))
    (hs₁ : |s₁| ≤ a) (hs₂ : |s₂| ≤ a) (ht₁ : |t₁| ≤ a) (ht₂ : |t₂| ≤ a)
    (hinc : u (framePt o e₁ e₂ s₂ t₁) - u (framePt o e₁ e₂ s₁ t₁) > (s₂ - s₁) - δ)
    (hdec : u (framePt o e₁ e₂ s₂ t₂) - u (framePt o e₁ e₂ s₁ t₂) < -((s₂ - s₁) - δ))
    (hgap : |t₁ - t₂| < (s₂ - s₁) - δ) :
    False := by
  have hb := four_corner_gain_diff_le he₂ hLip hs₁ hs₂ ht₁ ht₂
  have hlow : 2 * ((s₂ - s₁) - δ) <
      (u (framePt o e₁ e₂ s₂ t₁) - u (framePt o e₁ e₂ s₁ t₁)) -
        (u (framePt o e₁ e₂ s₂ t₂) - u (framePt o e₁ e₂ s₁ t₂)) := by linarith
  linarith [le_abs_self ((u (framePt o e₁ e₂ s₂ t₁) - u (framePt o e₁ e₂ s₁ t₁)) -
    (u (framePt o e₁ e₂ s₂ t₂) - u (framePt o e₁ e₂ s₁ t₂)))]

/-- Crossing-segments contradiction wrapper connecting `LinewiseIBP` directly to
`LocalLemmaCore.dual_direction_lipschitz_contradiction`. -/
theorem parallel_line_dual_direction_contradiction
    {o e₁ e₂ : Plane} {r s₀ t₀ : ℝ} {u : Plane → ℝ}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : inner ℝ e₁ e₂ = 0)
    (hr : 0 < r) (hs₀ : |s₀| ≤ 2 * r) (ht₀ : |t₀| ≤ 2 * r)
    (hLip : LipschitzOnWith 1 u (rotSquare o e₁ e₂ (8 * r)))
    (hhoriz : u (framePt o e₁ e₂ s₀ t₀) - u (framePt o e₁ e₂ (s₀ - r) t₀) > 4 * r / 5)
    (hvert : u (framePt o e₁ e₂ s₀ (t₀ + r)) - u (framePt o e₁ e₂ s₀ t₀) > 4 * r / 5) :
    False := by
  refine dual_direction_lipschitz_contradiction he₁ he₂ horth hr hs₀ ht₀ ?_ hhoriz hvert
  intro x hx y hy
  have h := hLip.dist_le_mul x hx y hy
  rw [NNReal.coe_one, one_mul, Real.dist_eq] at h
  exact h

/-! ### 4. Weighted area bound via `r`-optimization -/

/-- Elementary comparison `1 - R ^ 2 ≤ 2 * (1 - R)` for `0 ≤ R ≤ 1`. -/
lemma one_sub_sq_le_two_mul_one_sub {R : ℝ} (_hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    1 - R ^ 2 ≤ 2 * (1 - R) := by
  nlinarith

/-- Elementary comparison `1 - R ≤ 1 - R ^ 2` for `0 ≤ R ≤ 1`. -/
lemma one_sub_le_one_sub_sq {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    1 - R ≤ 1 - R ^ 2 := by
  nlinarith

/-- Weighted area bound obtained directly from `LocalLemmaCore.optimize_r_quarter_power`. -/
theorem weighted_area_bound_of_scale_estimate {L C D : ℝ}
    (hL0 : 0 ≤ L) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hLpi : L ≤ 16 * Real.pi)
    (hscale : ∀ r : ℝ, 0 < r → r ≤ 1 / 100 → L ≤ C * (r + Real.sqrt D / r)) :
    L ≤ max (2 * C) (1600 * Real.pi) * D ^ (1 / 4 : ℝ) :=
  optimize_r_quarter_power hL0 hC hD hLpi hscale

/-- Cell-sum interface for the weighted area bound:
`∑ c ∈ B, area c * (1 - R c ^ 2) ≤ max (2 * C) (1600 * π) * D_j ^ (1 / 4)`.
Applies to the local-scale estimate on `B_j(3)`. -/
theorem weighted_area_cell_sum_bound {Cell : Type*} (B : Finset Cell)
    (area R : Cell → ℝ) {C D_j : ℝ}
    (harea_nn : ∀ c ∈ B, 0 ≤ area c)
    (hR_le : ∀ c ∈ B, R c ≤ 1)
    (hR_ge : ∀ c ∈ B, -1 ≤ R c)
    (hC : 0 ≤ C) (hD : 0 ≤ D_j)
    (htriv : ∑ c ∈ B, area c * (1 - R c ^ 2) ≤ 16 * Real.pi)
    (hscale : ∀ r : ℝ, 0 < r → r ≤ 1 / 100 →
      ∑ c ∈ B, area c * (1 - R c ^ 2) ≤ C * (r + Real.sqrt D_j / r)) :
    ∑ c ∈ B, area c * (1 - R c ^ 2) ≤ max (2 * C) (1600 * Real.pi) * D_j ^ (1 / 4 : ℝ) := by
  have hL0 : 0 ≤ ∑ c ∈ B, area c * (1 - R c ^ 2) :=
    Finset.sum_nonneg fun c hc =>
      mul_nonneg (harea_nn c hc) (by nlinarith [hR_le c hc, hR_ge c hc])
  exact optimize_r_quarter_power hL0 hC hD htriv hscale

end FejesToth.WeightedAreaBound
