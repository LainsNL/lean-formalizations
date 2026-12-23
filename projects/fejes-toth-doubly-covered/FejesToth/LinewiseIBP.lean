module

public import FejesToth.CoarseUnconditional
public import FejesToth.LocalLemmaCore
public import FejesToth.EdgeTypes
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

@[expose] public section

/-!
# Linewise Lipschitz Regularity, Absolute Continuity, and 1D Integration by Parts

Establishes linewise regularity using Mathlib's
`AbsolutelyContinuousFun` API (`LipschitzOnWith.absolutelyContinuousOnInterval`,
`AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`, and
`AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`).

1. For any convex set `S ⊆ {z | twice p}` (in particular, a rotated square
   `rotSquare o e₁ e₂ (8 * r)` or a real Voronoi edge `e.voronoiSeg`),
   `uReal_lipschitzOn_convex` gives `LipschitzOnWith 1 (uReal p A) S`.
2. Along any unit-speed segment `lineParam p₀ dir s = p₀ + s • dir` contained in `S`,
   `u_line s := uReal p A (lineParam p₀ dir s)` is `1`-Lipschitz, hence
   `AbsolutelyContinuousOnInterval u_line a b`, a.e. differentiable with `|deriv u_line s| ≤ 1`,
   has interval-integrable derivative, and satisfies FTC and unconditional 1D IBP.
3. For any real Voronoi edge `e : VoronoiEdge (sites p)`, any subsegment `[t₁, t₂] ⊆ [0, e.ell]`,
   and any `η : ℝ → ℝ` with `AbsolutelyContinuousOnInterval η t₁ t₂` (in particular, any `C¹` or
   Lipschitz weight function), `uReal_voronoiEdge_ibp` proves:
   `∫ t in t₁..t₂, deriv (uReal p A ∘ edgeParam e) t * η t
     = uReal p A (edgeParam e t₂) * η t₂ - uReal p A (edgeParam e t₁) * η t₁
       - ∫ t in t₁..t₂, uReal p A (edgeParam e t) * deriv η t`.
4. Auxiliary functions `h(s) = u_line s - s` and `g(s) = u_line s + s` satisfy `2`-Lipschitz,
   monotonicity, difference-quotient, derivative, and AC integration-by-parts results.
-/

namespace FejesToth.LinewiseIBP

universe u

open scoped ENNReal
open MeasureTheory Set

/-! ### 1. Unit-speed line parameterization, convexity of `rotSquare`, and `1`-Lipschitz restriction -/

/-- Unit-speed line parameterization through `p₀` in direction `dir`. -/
def lineParam (p₀ dir : Plane) (s : ℝ) : Plane :=
  p₀ + s • dir

/-- Unit-speed parameterization along a real Voronoi edge `e : VoronoiEdge S` starting at `cMinus`. -/
noncomputable def edgeParam {S : Set Plane} (e : VoronoiEdge S) (t : ℝ) : Plane :=
  lineParam e.cMinus e.tau t

/-- Along a unit-speed line, Euclidean distance equals parameter difference. -/
lemma dist_lineParam {p₀ dir : Plane} (hdir : ‖dir‖ = 1) (s t : ℝ) :
    dist (lineParam p₀ dir s) (lineParam p₀ dir t) = |s - t| := by
  rw [dist_eq_norm]
  have hsub : lineParam p₀ dir s - lineParam p₀ dir t = (s - t) • dir := by
    simp only [lineParam, sub_smul]
    abel
  rw [hsub, norm_smul, Real.norm_eq_abs, hdir, mul_one]

/-- A unit-speed line parameterization is globally `1`-Lipschitz. -/
lemma lineParam_lipschitzWith {p₀ dir : Plane} (hdir : ‖dir‖ = 1) :
    LipschitzWith 1 (lineParam p₀ dir) := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [NNReal.coe_one, one_mul, dist_lineParam hdir, Real.dist_eq]

/-- Every rotated square `rotSquare o e₁ e₂ a` is convex. -/
lemma convex_rotSquare (o e₁ e₂ : Plane) (a : ℝ) :
    Convex ℝ (rotSquare o e₁ e₂ a) := by
  intro x hx y hy c d hc hd hcd
  obtain ⟨sx, tx, hsx, htx, rfl⟩ := hx
  obtain ⟨sy, ty, hsy, hty, rfl⟩ := hy
  refine ⟨c * sx + d * sy, c * tx + d * ty, ?_, ?_, ?_⟩
  · calc |c * sx + d * sy|
        ≤ |c * sx| + |d * sy| := abs_add_le _ _
      _ = c * |sx| + d * |sy| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hd]
      _ ≤ c * a + d * a := by
          exact add_le_add (mul_le_mul_of_nonneg_left hsx hc) (mul_le_mul_of_nonneg_left hsy hd)
      _ = a := by rw [← add_mul, hcd, one_mul]
  · calc |c * tx + d * ty|
        ≤ |c * tx| + |d * ty| := abs_add_le _ _
      _ = c * |tx| + d * |ty| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hd]
      _ ≤ c * a + d * a := by
          exact add_le_add (mul_le_mul_of_nonneg_left htx hc) (mul_le_mul_of_nonneg_left hty hd)
      _ = a := by rw [← add_mul, hcd, one_mul]
  · unfold framePt
    simp only [smul_add, add_smul, mul_smul]
    calc c • o + c • sx • e₁ + c • tx • e₂ + (d • o + d • sy • e₁ + d • ty • e₂)
        = (c • o + d • o) + c • sx • e₁ + d • sy • e₁ + c • tx • e₂ + d • ty • e₂ := by abel
      _ = o + c • sx • e₁ + d • sy • e₁ + c • tx • e₂ + d • ty • e₂ := by
          rw [← add_smul, hcd, one_smul]
      _ = o + (c • sx • e₁ + d • sy • e₁) + (c • tx • e₂ + d • ty • e₂) := by abel

/-- Horizontal line segment in the frame `(o, e₁, e₂)` stays inside `rotSquare o e₁ e₂ a`. -/
lemma lineParam_mem_rotSquare_of_horiz {o e₁ e₂ : Plane} {a t₀ s₁ s₂ s : ℝ}
    (ht₀ : |t₀| ≤ a) (hs : |s| ≤ a) (_hs_mem : s ∈ uIcc s₁ s₂) :
    lineParam (o + t₀ • e₂) e₁ s ∈ rotSquare o e₁ e₂ a := by
  refine ⟨s, t₀, hs, ht₀, ?_⟩
  simp only [lineParam, framePt]
  abel

/-- Vertical line segment in the frame `(o, e₁, e₂)` stays inside `rotSquare o e₁ e₂ a`. -/
lemma lineParam_mem_rotSquare_of_vert {o e₁ e₂ : Plane} {a s₀ t₁ t₂ t : ℝ}
    (hs₀ : |s₀| ≤ a) (ht : |t| ≤ a) (_ht_mem : t ∈ uIcc t₁ t₂) :
    lineParam (o + s₀ • e₁) e₂ t ∈ rotSquare o e₁ e₂ a := by
  refine ⟨s₀, t, hs₀, ht, ?_⟩
  simp only [lineParam, framePt]

/-- For `t ∈ [0, e.ell]`, `edgeParam e t` lies on the closed Voronoi edge segment `e.voronoiSeg`. -/
lemma edgeParam_mem_voronoiSeg {S : Set Plane} (e : VoronoiEdge S) {t : ℝ}
    (ht0 : 0 ≤ t) (htl : t ≤ e.ell) :
    edgeParam e t ∈ e.voronoiSeg := by
  have hell : 0 < e.ell := e.ell_pos
  have hs0 : 0 ≤ t / e.ell := div_nonneg ht0 (le_of_lt hell)
  have hs1 : t / e.ell ≤ 1 := (div_le_one hell).mpr htl
  refine ⟨1 - t / e.ell, t / e.ell, sub_nonneg.mpr hs1, hs0, by ring, ?_⟩
  unfold edgeParam lineParam
  have htau : e.tau = (e.ell)⁻¹ • (e.cPlus - e.cMinus) := rfl
  rw [htau, smul_smul, div_eq_mul_inv, smul_sub, sub_smul, one_smul]
  abel

/-- Restricting a `1`-Lipschitz function on `S` to a unit-speed line segment inside `S`
yields a `1`-Lipschitz function on `Set.uIcc a b`. -/
theorem lipschitzOnWith_comp_lineParam {u : Plane → ℝ} {S : Set Plane}
    {p₀ dir : Plane} {a b : ℝ}
    (hdir : ‖dir‖ = 1)
    (hseg : ∀ s ∈ uIcc a b, lineParam p₀ dir s ∈ S)
    (hLip : LipschitzOnWith 1 u S) :
    LipschitzOnWith 1 (fun s => u (lineParam p₀ dir s)) (uIcc a b) := by
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
  rw [NNReal.coe_one, one_mul]
  have h := hLip.dist_le_mul (lineParam p₀ dir s) (hseg s hs) (lineParam p₀ dir t) (hseg t ht)
  rw [NNReal.coe_one, one_mul, dist_lineParam hdir] at h
  simpa [Real.dist_eq] using h

/-- Specialization to `FejesToth.uReal p A` given `LipschitzOnWith 1 (uReal p A) S`. -/
theorem uReal_linewise_lipschitzOnWith {ι : Type u} {p : ι → Plane} {A : Plane}
    {S : Set Plane} {p₀ dir : Plane} {a b : ℝ}
    (hdir : ‖dir‖ = 1)
    (hseg : ∀ s ∈ uIcc a b, lineParam p₀ dir s ∈ S)
    (hLip : LipschitzOnWith 1 (uReal p A) S) :
    LipschitzOnWith 1 (fun s => uReal p A (lineParam p₀ dir s)) (uIcc a b) :=
  lipschitzOnWith_comp_lineParam hdir hseg hLip

/-- Unconditional `1`-Lipschitzness of `uReal p A ∘ lineParam p₀ dir` on `uIcc a b` when the
segment stays in a convex set `S ⊆ {z | twice p z}`. -/
theorem uReal_linewise_lipschitzOnWith_of_convex {ι : Type u} {p : ι → Plane}
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {A : Plane} (hA : twice p A) {S : Set Plane}
    (hconv : Convex ℝ S) (hS : ∀ x ∈ S, twice p x)
    {p₀ dir : Plane} {a b : ℝ}
    (hdir : ‖dir‖ = 1)
    (hseg : ∀ s ∈ uIcc a b, lineParam p₀ dir s ∈ S) :
    LipschitzOnWith 1 (fun s => uReal p A (lineParam p₀ dir s)) (uIcc a b) :=
  uReal_linewise_lipschitzOnWith hdir hseg (uReal_lipschitzOn_convex hlf hcov hA hconv hS)

/-! ### 2. Absolute continuity, continuity, total variation, and derivative bounds -/

/-- A `1`-Lipschitz function on `uIcc a b` satisfies `|f t - f s| ≤ |t - s|`. -/
lemma abs_sub_le_of_lipschitzOnWith_one {f : ℝ → ℝ} {a b : ℝ}
    (hLip : LipschitzOnWith 1 f (uIcc a b))
    {s t : ℝ} (hs : s ∈ uIcc a b) (ht : t ∈ uIcc a b) :
    |f t - f s| ≤ |t - s| := by
  have h := hLip.dist_le_mul t ht s hs
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h
  exact h

/-- A `1`-Lipschitz function on `uIcc a b` is continuous on `uIcc a b`. -/
lemma continuousOn_of_lipschitzOnWith_one {f : ℝ → ℝ} {a b : ℝ}
    (hLip : LipschitzOnWith 1 f (uIcc a b)) :
    ContinuousOn f (uIcc a b) :=
  hLip.continuousOn

/-- Continuity of `uReal p A ∘ lineParam p₀ dir` on `uIcc a b`. -/
theorem uReal_linewise_continuousOn {ι : Type u} {p : ι → Plane} {A : Plane}
    {S : Set Plane} {p₀ dir : Plane} {a b : ℝ}
    (hdir : ‖dir‖ = 1)
    (hseg : ∀ s ∈ uIcc a b, lineParam p₀ dir s ∈ S)
    (hLip : LipschitzOnWith 1 (uReal p A) S) :
    ContinuousOn (fun s => uReal p A (lineParam p₀ dir s)) (uIcc a b) :=
  (uReal_linewise_lipschitzOnWith hdir hseg hLip).continuousOn

/-- True Mathlib `AbsolutelyContinuousOnInterval` for any `1`-Lipschitz line restriction of
`uReal p A`, directly from `LipschitzOnWith.absolutelyContinuousOnInterval`. -/
theorem uReal_linewise_absolutelyContinuousOnInterval {ι : Type u} {p : ι → Plane}
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {A : Plane} (hA : twice p A) {S : Set Plane}
    (hconv : Convex ℝ S) (hS : ∀ x ∈ S, twice p x)
    {p₀ dir : Plane} {a b : ℝ}
    (hdir : ‖dir‖ = 1)
    (hseg : ∀ s ∈ uIcc a b, lineParam p₀ dir s ∈ S) :
    AbsolutelyContinuousOnInterval (fun s => uReal p A (lineParam p₀ dir s)) a b :=
  (uReal_linewise_lipschitzOnWith_of_convex hlf hcov hA hconv hS hdir hseg).absolutelyContinuousOnInterval

/-- Almost-everywhere differentiability of `uReal p A ∘ lineParam p₀ dir` on `uIcc a b`. -/
theorem uReal_linewise_ae_differentiableAt {ι : Type u} {p : ι → Plane}
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {A : Plane} (hA : twice p A) {S : Set Plane}
    (hconv : Convex ℝ S) (hS : ∀ x ∈ S, twice p x)
    {p₀ dir : Plane} {a b : ℝ}
    (hdir : ‖dir‖ = 1)
    (hseg : ∀ s ∈ uIcc a b, lineParam p₀ dir s ∈ S) :
    ∀ᵐ s, s ∈ uIcc a b →
      DifferentiableAt ℝ (fun t => uReal p A (lineParam p₀ dir t)) s :=
  (uReal_linewise_absolutelyContinuousOnInterval hlf hcov hA hconv hS hdir hseg).ae_differentiableAt

/-- Interval integrability of `deriv (uReal p A ∘ lineParam p₀ dir)` on `a..b`. -/
theorem uReal_linewise_intervalIntegrable_deriv {ι : Type u} {p : ι → Plane}
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {A : Plane} (hA : twice p A) {S : Set Plane}
    (hconv : Convex ℝ S) (hS : ∀ x ∈ S, twice p x)
    {p₀ dir : Plane} {a b : ℝ}
    (hdir : ‖dir‖ = 1)
    (hseg : ∀ s ∈ uIcc a b, lineParam p₀ dir s ∈ S) :
    IntervalIntegrable (deriv (fun t => uReal p A (lineParam p₀ dir t))) volume a b :=
  (uReal_linewise_absolutelyContinuousOnInterval hlf hcov hA hconv hS hdir hseg).intervalIntegrable_deriv

/-- Fundamental Theorem of Calculus along a unit-speed segment inside a convex `S ⊆ twice p`
(zero extra differentiability or integrability hypotheses). -/
theorem uReal_linewise_ftc {ι : Type u} {p : ι → Plane}
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {A : Plane} (hA : twice p A) {S : Set Plane}
    (hconv : Convex ℝ S) (hS : ∀ x ∈ S, twice p x)
    {p₀ dir : Plane} {a b : ℝ}
    (hdir : ‖dir‖ = 1)
    (hseg : ∀ s ∈ uIcc a b, lineParam p₀ dir s ∈ S) :
    ∫ s in a..b, deriv (fun t => uReal p A (lineParam p₀ dir t)) s =
      uReal p A (lineParam p₀ dir b) - uReal p A (lineParam p₀ dir a) :=
  (uReal_linewise_absolutelyContinuousOnInterval hlf hcov hA hconv hS hdir hseg).integral_deriv_eq_sub

/-- `ε`-`δ` absolute continuity of any `1`-Lipschitz function on `uIcc a b`. -/
theorem lipschitzOnWith_one_absCont_eps_delta {f : ℝ → ℝ} {a b : ℝ}
    (hLip : LipschitzOnWith 1 f (uIcc a b)) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (n : ℕ) (x y : Fin n → ℝ),
        (∀ i, x i ∈ uIcc a b) →
        (∀ i, y i ∈ uIcc a b) →
        (∑ i : Fin n, |y i - x i|) < δ →
        (∑ i : Fin n, |f (y i) - f (x i)|) < ε := by
  intro ε hε
  refine ⟨ε, hε, fun n x y hx hy hsum => ?_⟩
  refine lt_of_le_of_lt ?_ hsum
  exact Finset.sum_le_sum fun i _ => abs_sub_le_of_lipschitzOnWith_one hLip (hx i) (hy i)

/-- Total variation bound on `uIcc a b` for a `1`-Lipschitz function. -/
theorem eVariationOn_le_of_lipschitzOnWith_one {f : ℝ → ℝ} {a b : ℝ}
    (hLip : LipschitzOnWith 1 f (uIcc a b)) :
    eVariationOn f (uIcc a b) ≤ ENNReal.ofReal |b - a| := by
  refine iSup_le fun ⟨n, u, hu, hmem⟩ => ?_
  have hterm : ∀ i : ℕ,
      edist (f (u (i + 1))) (f (u i)) ≤ ENNReal.ofReal (u (i + 1) - u i) := by
    intro i
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    calc |f (u (i + 1)) - f (u i)|
        ≤ |u (i + 1) - u i| := abs_sub_le_of_lipschitzOnWith_one hLip (hmem i) (hmem (i + 1))
      _ = u (i + 1) - u i := abs_of_nonneg (sub_nonneg.mpr (hu (Nat.le_succ i)))
  calc ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))
      ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (u (i + 1) - u i) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, (u (i + 1) - u i)) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro i _
        exact sub_nonneg.mpr (hu (Nat.le_succ i))
    _ = ENNReal.ofReal (u n - u 0) := by
        rw [Finset.sum_range_sub u n]
    _ ≤ ENNReal.ofReal |b - a| := by
        apply ENNReal.ofReal_le_ofReal
        have hn := hmem n
        have h0 := hmem 0
        rw [mem_uIcc] at hn h0
        rcases le_total a b with hab | hba
        · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
          rcases hn with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h0 with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
        · rw [abs_of_nonpos (sub_nonpos.mpr hba)]
          rcases hn with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h0 with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

/-- Specialization of the total variation bound to `uReal p A` along a unit-speed line segment. -/
theorem uReal_linewise_eVariationOn_le {ι : Type u} {p : ι → Plane} {A : Plane}
    {S : Set Plane} {p₀ dir : Plane} {a b : ℝ}
    (hdir : ‖dir‖ = 1)
    (hseg : ∀ s ∈ uIcc a b, lineParam p₀ dir s ∈ S)
    (hLip : LipschitzOnWith 1 (uReal p A) S) :
    eVariationOn (fun s => uReal p A (lineParam p₀ dir s)) (uIcc a b) ≤
      ENNReal.ofReal |b - a| :=
  eVariationOn_le_of_lipschitzOnWith_one (uReal_linewise_lipschitzOnWith hdir hseg hLip)

/-- Unconditional derivative bound: for any `1`-Lipschitz function `f` on `uIcc a b` and any
interior point `s ∈ Ioo (min a b) (max a b)`, `|deriv f s| ≤ 1` (if `f` is not differentiable
at `s`, `deriv f s = 0`). -/
theorem abs_deriv_le_one_of_lipschitzOnWith_one {f : ℝ → ℝ} {a b s : ℝ}
    (hLip : LipschitzOnWith 1 f (uIcc a b))
    (hs : s ∈ Ioo (min a b) (max a b)) :
    |deriv f s| ≤ 1 := by
  by_cases hd : DifferentiableAt ℝ f s
  · have hmem_nhds : uIcc a b ∈ nhds s := by
      have hopen : IsOpen (Ioo (min a b) (max a b)) := isOpen_Ioo
      have hsub : Ioo (min a b) (max a b) ⊆ uIcc a b := Ioo_subset_Icc_self
      exact Filter.mem_of_superset (hopen.mem_nhds hs) hsub
    have hnorm : ‖deriv f s‖ ≤ 1 := by
      have hslope : Filter.Tendsto (slope f s) (nhdsWithin s {s}ᶜ) (nhds (deriv f s)) :=
        hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt
      have hev : ∀ᶠ t in nhdsWithin s {s}ᶜ, ‖slope f s t‖ ≤ 1 := by
        have hnhds : uIcc a b ∈ nhdsWithin s {s}ᶜ :=
          nhdsWithin_le_nhds hmem_nhds
        filter_upwards [hnhds, self_mem_nhdsWithin] with t ht hts
        have hne : t ≠ s := hts
        have hdiff_ne : t - s ≠ 0 := sub_ne_zero.mpr hne
        have hs_uIcc : s ∈ uIcc a b := Ioo_subset_Icc_self hs
        have hbound : |f t - f s| ≤ |t - s| :=
          abs_sub_le_of_lipschitzOnWith_one hLip hs_uIcc ht
        simp only [slope_def_field, Real.norm_eq_abs, abs_div]
        exact (div_le_one (abs_pos.mpr hdiff_ne)).mpr hbound
      exact le_of_tendsto hslope.norm hev
    simpa [Real.norm_eq_abs] using hnorm
  · rw [deriv_zero_of_not_differentiableAt hd, abs_zero]
    norm_num

/-- Almost-everywhere derivative bound `|deriv f s| ≤ 1` on `uIcc a b` for any `1`-Lipschitz
function `f` (endpoints form a null set). -/
theorem ae_abs_deriv_le_one_of_lipschitzOnWith_one {f : ℝ → ℝ} {a b : ℝ}
    (hLip : LipschitzOnWith 1 f (uIcc a b)) :
    ∀ᵐ s, s ∈ uIcc a b → |deriv f s| ≤ 1 := by
  have hnull : volume ({min a b, max a b} : Set ℝ) = 0 :=
    ((Set.finite_singleton (max a b)).insert (min a b)).measure_zero volume
  rw [MeasureTheory.ae_iff]
  refine measure_mono_null ?_ hnull
  intro s hs
  push Not at hs
  obtain ⟨hmem, hgt⟩ := hs
  rw [mem_uIcc] at hmem
  by_contra hnot
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
  have hmin : min a b < s := lt_of_le_of_ne (by
    rcases hmem with ⟨ha, _⟩ | ⟨hb, _⟩
    · exact le_trans (min_le_left a b) ha
    · exact le_trans (min_le_right a b) hb) (Ne.symm hnot.1)
  have hmax : s < max a b := lt_of_le_of_ne (by
    rcases hmem with ⟨_, hb⟩ | ⟨_, ha⟩
    · exact le_trans hb (le_max_right a b)
    · exact le_trans ha (le_max_left a b)) hnot.2
  exact not_le_of_gt hgt (abs_deriv_le_one_of_lipschitzOnWith_one hLip ⟨hmin, hmax⟩)

/-- Specialization of the derivative bound to `uReal p A` along a unit-speed line segment. -/
theorem uReal_linewise_abs_deriv_le_one {ι : Type u} {p : ι → Plane} {A : Plane}
    {S : Set Plane} {p₀ dir : Plane} {a b s : ℝ}
    (hdir : ‖dir‖ = 1)
    (hseg : ∀ t ∈ uIcc a b, lineParam p₀ dir t ∈ S)
    (hLip : LipschitzOnWith 1 (uReal p A) S)
    (hs : s ∈ Ioo (min a b) (max a b)) :
    |deriv (fun t => uReal p A (lineParam p₀ dir t)) s| ≤ 1 :=
  abs_deriv_le_one_of_lipschitzOnWith_one (uReal_linewise_lipschitzOnWith hdir hseg hLip) hs

/-- Unconditional a.e. derivative bound `|deriv (uReal p A ∘ lineParam)| ≤ 1` on `uIcc a b`. -/
theorem uReal_linewise_ae_abs_deriv_le_one {ι : Type u} {p : ι → Plane}
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {A : Plane} (hA : twice p A) {S : Set Plane}
    (hconv : Convex ℝ S) (hS : ∀ x ∈ S, twice p x)
    {p₀ dir : Plane} {a b : ℝ}
    (hdir : ‖dir‖ = 1)
    (hseg : ∀ t ∈ uIcc a b, lineParam p₀ dir t ∈ S) :
    ∀ᵐ s, s ∈ uIcc a b →
      |deriv (fun t => uReal p A (lineParam p₀ dir t)) s| ≤ 1 :=
  ae_abs_deriv_le_one_of_lipschitzOnWith_one
    (uReal_linewise_lipschitzOnWith_of_convex hlf hcov hA hconv hS hdir hseg)

/-! ### 3. AC 1D integration by parts -/

/-- Integration by parts with boundary terms for two absolutely continuous functions on `uIcc a b`. -/
theorem linewise_ibp_ac_with_boundary {a b : ℝ} {f g : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b) :
    ∫ s in a..b, f s * deriv g s = f b * g b - f a * g a - ∫ s in a..b, deriv f s * g s :=
  hf.integral_mul_deriv_eq_deriv_mul hg

/-- Integration by parts for two absolutely continuous functions when `g` vanishes at `a` and `b`. -/
theorem linewise_ibp_ac {a b : ℝ} {f g : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hga : g a = 0) (hgb : g b = 0) :
    ∫ s in a..b, f s * deriv g s = - ∫ s in a..b, deriv f s * g s := by
  have h := hf.integral_mul_deriv_eq_deriv_mul hg
  rw [hga, hgb, mul_zero, mul_zero, sub_zero, zero_sub] at h
  exact h

/-- Unconditional 1D integration by parts with boundary terms for `uReal p A ∘ lineParam p₀ dir`
along a segment inside any convex set `S ⊆ {z | twice p}`. No `hu_diff` or `hu'_int` assumed! -/
theorem uReal_linewise_ibp_with_boundary {ι : Type u} {p : ι → Plane}
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {A : Plane} (hA : twice p A) {S : Set Plane}
    (hconv : Convex ℝ S) (hS : ∀ x ∈ S, twice p x)
    {p₀ dir : Plane} {a b : ℝ} {φ : ℝ → ℝ}
    (hdir : ‖dir‖ = 1)
    (hseg : ∀ s ∈ uIcc a b, lineParam p₀ dir s ∈ S)
    (hφ : AbsolutelyContinuousOnInterval φ a b) :
    ∫ s in a..b, uReal p A (lineParam p₀ dir s) * deriv φ s =
      uReal p A (lineParam p₀ dir b) * φ b - uReal p A (lineParam p₀ dir a) * φ a -
        ∫ s in a..b, deriv (fun t => uReal p A (lineParam p₀ dir t)) s * φ s :=
  (uReal_linewise_absolutelyContinuousOnInterval hlf hcov hA hconv hS hdir hseg).integral_mul_deriv_eq_deriv_mul hφ

/-- Unconditional 1D integration by parts for `uReal p A ∘ lineParam p₀ dir` against an AC test
function `φ` vanishing at `a` and `b`. -/
theorem uReal_linewise_ibp {ι : Type u} {p : ι → Plane}
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {A : Plane} (hA : twice p A) {S : Set Plane}
    (hconv : Convex ℝ S) (hS : ∀ x ∈ S, twice p x)
    {p₀ dir : Plane} {a b : ℝ} {φ : ℝ → ℝ}
    (hdir : ‖dir‖ = 1)
    (hseg : ∀ s ∈ uIcc a b, lineParam p₀ dir s ∈ S)
    (hφ : AbsolutelyContinuousOnInterval φ a b)
    (hφa : φ a = 0) (hφb : φ b = 0) :
    ∫ s in a..b, uReal p A (lineParam p₀ dir s) * deriv φ s =
      - ∫ s in a..b, deriv (fun t => uReal p A (lineParam p₀ dir t)) s * φ s :=
  linewise_ibp_ac
    (uReal_linewise_absolutelyContinuousOnInterval hlf hcov hA hconv hS hdir hseg)
    hφ hφa hφb

/-- Unconditional 1D integration by parts on the safe rotated square
`8I = rotSquare o e₁ e₂ (8 * r) ⊆ {z | twice p z}`. -/
theorem uReal_linewise_ibp_on_rotSquare {ι : Type u} {p : ι → Plane}
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {A : Plane} (hA : twice p A)
    {o e₁ e₂ p₀ dir : Plane} {r a b : ℝ} {φ : ℝ → ℝ}
    (hsquare : rotSquare o e₁ e₂ (8 * r) ⊆ {z | twice p z})
    (hdir : ‖dir‖ = 1)
    (hseg : ∀ s ∈ uIcc a b, lineParam p₀ dir s ∈ rotSquare o e₁ e₂ (8 * r))
    (hφ : AbsolutelyContinuousOnInterval φ a b)
    (hφa : φ a = 0) (hφb : φ b = 0) :
    ∫ s in a..b, uReal p A (lineParam p₀ dir s) * deriv φ s =
      - ∫ s in a..b, deriv (fun t => uReal p A (lineParam p₀ dir t)) s * φ s :=
  uReal_linewise_ibp hlf hcov hA (convex_rotSquare o e₁ e₂ (8 * r)) hsquare hdir hseg hφ hφa hφb

/-- Unconditional AC integration by parts along any subsegment `[t₁, t₂] ⊆ [0, e.ell]` of a real
Voronoi edge `e : VoronoiEdge (sites p)` with weight function `η` satisfying
`AbsolutelyContinuousOnInterval η t₁ t₂`. -/
theorem uReal_voronoiEdge_ibp {ι : Type u} {p : ι → Plane}
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {A : Plane} (hA : twice p A)
    (e : VoronoiEdge (sites p))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 e.ell) (ht₂ : t₂ ∈ Icc 0 e.ell)
    {η : ℝ → ℝ} (hη : AbsolutelyContinuousOnInterval η t₁ t₂) :
    ∫ t in t₁..t₂, deriv (fun s => uReal p A (edgeParam e s)) t * η t =
      uReal p A (edgeParam e t₂) * η t₂ - uReal p A (edgeParam e t₁) * η t₁ -
        ∫ t in t₁..t₂, uReal p A (edgeParam e t) * deriv η t := by
  have hseg : ∀ t ∈ uIcc t₁ t₂, lineParam e.cMinus e.tau t ∈ e.voronoiSeg := by
    intro t ht
    rw [mem_uIcc] at ht
    have h0 : 0 ≤ t := by rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith [ht₁.1, ht₂.1]
    have hl : t ≤ e.ell := by rcases ht with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith [ht₁.2, ht₂.2]
    exact edgeParam_mem_voronoiSeg e h0 hl
  have hconv : Convex ℝ e.voronoiSeg := convex_segment e.cMinus e.cPlus
  have hS : ∀ x ∈ e.voronoiSeg, twice p x :=
    e.voronoiSeg_subset_twice p hcov rfl
  have hu_ac : AbsolutelyContinuousOnInterval (fun t => uReal p A (edgeParam e t)) t₁ t₂ :=
    uReal_linewise_absolutelyContinuousOnInterval hlf hcov hA hconv hS e.norm_tau hseg
  have h := hu_ac.integral_mul_deriv_eq_deriv_mul hη
  linarith

/-! ### 4. Auxiliary functions `h(s) = u_line s - s` and `g(s) = u_line s + s` -/

/-- If `f` is `1`-Lipschitz on `S`, then `h(s) = f s - s` is `2`-Lipschitz on `S`. -/
theorem sub_id_lipschitzOnWith_two {f : ℝ → ℝ} {S : Set ℝ}
    (hLip : LipschitzOnWith 1 f S) :
    LipschitzOnWith 2 (fun s => f s - s) S := by
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
  have hf := hLip.dist_le_mul s hs t ht
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hf
  rw [NNReal.coe_ofNat, Real.dist_eq, Real.dist_eq]
  have heq : (f s - s) - (f t - t) = (f s - f t) - (s - t) := by ring
  rw [heq]
  linarith [abs_sub (f s - f t) (s - t)]

/-- If `f` is `1`-Lipschitz on `S`, then `g(s) = f s + s` is `2`-Lipschitz on `S`. -/
theorem add_id_lipschitzOnWith_two {f : ℝ → ℝ} {S : Set ℝ}
    (hLip : LipschitzOnWith 1 f S) :
    LipschitzOnWith 2 (fun s => f s + s) S := by
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
  have hf := hLip.dist_le_mul s hs t ht
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hf
  rw [NNReal.coe_ofNat, Real.dist_eq, Real.dist_eq]
  have heq : (f s + s) - (f t + t) = (f s - f t) + (s - t) := by ring
  rw [heq]
  linarith [abs_add_le (f s - f t) (s - t)]

/-- If `f` is `1`-Lipschitz on `S`, then `h(s) = f s - s` is antitone (non-increasing) on `S`. -/
theorem sub_id_antitoneOn {f : ℝ → ℝ} {S : Set ℝ}
    (hLip : LipschitzOnWith 1 f S) :
    AntitoneOn (fun s => f s - s) S := by
  intro s hs t ht hst
  have hf := hLip.dist_le_mul t ht s hs
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)] at hf
  linarith [(abs_le.mp hf).2]

/-- If `f` is `1`-Lipschitz on `S`, then `g(s) = f s + s` is monotone (non-decreasing) on `S`. -/
theorem add_id_monotoneOn {f : ℝ → ℝ} {S : Set ℝ}
    (hLip : LipschitzOnWith 1 f S) :
    MonotoneOn (fun s => f s + s) S := by
  intro s hs t ht hst
  have hf := hLip.dist_le_mul t ht s hs
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)] at hf
  linarith [(abs_le.mp hf).1]

/-- Difference quotient bounds for `h(s) = f s - s`:
`-2 ≤ ((f t - t) - (f s - s)) / (t - s) ≤ 0`. -/
theorem sub_id_slope_bounds {f : ℝ → ℝ} {a b s t : ℝ}
    (hLip : LipschitzOnWith 1 f (uIcc a b))
    (hs : s ∈ uIcc a b) (ht : t ∈ uIcc a b) (hst : s < t) :
    -2 ≤ ((f t - t) - (f s - s)) / (t - s) ∧ ((f t - t) - (f s - s)) / (t - s) ≤ 0 := by
  have hpos : 0 < t - s := sub_pos.mpr hst
  have hf := abs_sub_le_of_lipschitzOnWith_one hLip hs ht
  rw [abs_of_pos hpos, abs_le] at hf
  constructor
  · rw [le_div_iff₀ hpos]; linarith
  · rw [div_le_iff₀ hpos]; linarith

/-- Difference quotient bounds for `g(s) = f s + s`:
`0 ≤ ((f t + t) - (f s + s)) / (t - s) ≤ 2`. -/
theorem add_id_slope_bounds {f : ℝ → ℝ} {a b s t : ℝ}
    (hLip : LipschitzOnWith 1 f (uIcc a b))
    (hs : s ∈ uIcc a b) (ht : t ∈ uIcc a b) (hst : s < t) :
    0 ≤ ((f t + t) - (f s + s)) / (t - s) ∧ ((f t + t) - (f s + s)) / (t - s) ≤ 2 := by
  have hpos : 0 < t - s := sub_pos.mpr hst
  have hf := abs_sub_le_of_lipschitzOnWith_one hLip hs ht
  rw [abs_of_pos hpos, abs_le] at hf
  constructor
  · rw [le_div_iff₀ hpos]; linarith
  · rw [div_le_iff₀ hpos]; linarith

/-- Derivative bounds for `h(s) = f s - s` at any interior point where `f` is differentiable. -/
theorem sub_id_deriv_bounds {f : ℝ → ℝ} {a b s : ℝ}
    (hLip : LipschitzOnWith 1 f (uIcc a b))
    (hs : s ∈ Ioo (min a b) (max a b))
    (hd : DifferentiableAt ℝ f s) :
    -2 ≤ deriv (fun x => f x - x) s ∧ deriv (fun x => f x - x) s ≤ 0 := by
  have hderiv : deriv (fun x => f x - x) s = deriv f s - 1 :=
    (hd.hasDerivAt.sub (hasDerivAt_id s)).deriv
  have hb : |deriv f s| ≤ 1 := abs_deriv_le_one_of_lipschitzOnWith_one hLip hs
  rw [abs_le] at hb
  rw [hderiv]
  exact ⟨by linarith, by linarith⟩

/-- Derivative bounds for `g(s) = f s + s` at any interior point where `f` is differentiable. -/
theorem add_id_deriv_bounds {f : ℝ → ℝ} {a b s : ℝ}
    (hLip : LipschitzOnWith 1 f (uIcc a b))
    (hs : s ∈ Ioo (min a b) (max a b))
    (hd : DifferentiableAt ℝ f s) :
    0 ≤ deriv (fun x => f x + x) s ∧ deriv (fun x => f x + x) s ≤ 2 := by
  have hderiv : deriv (fun x => f x + x) s = deriv f s + 1 :=
    (hd.hasDerivAt.add (hasDerivAt_id s)).deriv
  have hb : |deriv f s| ≤ 1 := abs_deriv_le_one_of_lipschitzOnWith_one hLip hs
  rw [abs_le] at hb
  rw [hderiv]
  exact ⟨by linarith, by linarith⟩

/-- 1D integration by parts for `h(s) = u_line s - s`. -/
theorem sub_id_linewise_ibp {a b : ℝ} {u_line φ : ℝ → ℝ}
    (hLip : LipschitzOnWith 1 u_line (uIcc a b))
    (hφ : AbsolutelyContinuousOnInterval φ a b)
    (hφa : φ a = 0) (hφb : φ b = 0) :
    ∫ s in a..b, (u_line s - s) * deriv φ s =
      - ∫ s in a..b, deriv (fun x => u_line x - x) s * φ s :=
  linewise_ibp_ac (sub_id_lipschitzOnWith_two hLip).absolutelyContinuousOnInterval hφ hφa hφb

/-- Unconditional 1D integration by parts for `h(s) = u_line s - s` expressed in terms of
`deriv u_line s - 1`. -/
theorem sub_id_linewise_ibp_sub_one {a b : ℝ} {u_line φ : ℝ → ℝ}
    (hLip : LipschitzOnWith 1 u_line (uIcc a b))
    (hφ : AbsolutelyContinuousOnInterval φ a b)
    (hφa : φ a = 0) (hφb : φ b = 0) :
    ∫ s in a..b, (u_line s - s) * deriv φ s =
      - ∫ s in a..b, (deriv u_line s - 1) * φ s := by
  rw [sub_id_linewise_ibp hLip hφ hφa hφb]
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hLip.absolutelyContinuousOnInterval.ae_differentiableAt] with s hs hmem
  have hd : DifferentiableAt ℝ u_line s := hs (uIoc_subset_uIcc hmem)
  have heq : deriv (fun x => u_line x - x) s = deriv u_line s - 1 :=
    (hd.hasDerivAt.sub (hasDerivAt_id s)).deriv
  rw [heq]

end FejesToth.LinewiseIBP
