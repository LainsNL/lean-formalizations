module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod
public import FejesToth.Reference

@[expose] public section

/-!
# 2D Triangle Divergence Theorem and Fan-Polygon Aggregation

This module proves:
1. A coordinate bridge between `FejesToth.Plane` (`EuclideanSpace ℝ (Fin 2)`) and `ℝ × ℝ`.
2. `triangle_divergence_eq_boundary_flux`: For any positively oriented nondegenerate triangle
   `(v₀, v₁, v₂)` in `ℝ × ℝ` and any vector field `F : ℝ × ℝ → ℝ × ℝ` that is `C¹` on the closed
   triangle (given by a continuous `HasFDerivAt` witness `dF`), the Duffy-parameterized area
   integral of `div F` equals the sum of outward normal fluxes along the three oriented edges
   `v₀ → v₁`, `v₁ → v₂`, and `v₂ → v₀`.
3. `edgeFlux_reverse`: Reversing an edge negates its flux (`edgeFlux F b a = - edgeFlux F a b`).
4. `fan_polygon_divergence`: Summing the divergence formula over a fan triangulation of a
   polygon centered at `c` with cyclic vertices `v : Fin n → ℝ × ℝ` (`n ≥ 3`) telescopes all
   interior edges and yields the outer boundary flux.

The proof pulls the divergence theorem back along the Duffy map
`(u, v) ↦ v₀ + u • (v₁ - v₀) + (u * v) • (v₂ - v₁)` to the unit square `[0, 1] × [0, 1]`, where
it reduces directly to two 1D fundamental theorem of calculus evaluations and Fubini swap.
-/

namespace FejesToth.TriangleDivergence

open MeasureTheory intervalIntegral

/-! ### Coordinate bridge between `FejesToth.Plane` and `ℝ × ℝ` -/

/-- Linear equivalence identifying `FejesToth.Plane = EuclideanSpace ℝ (Fin 2)` with `ℝ × ℝ`. -/
def planeEquivProd : Plane ≃ₗ[ℝ] ℝ × ℝ where
  toFun p := (p 0, p 1)
  invFun q := WithLp.toLp 2 ![q.1, q.2]
  left_inv p := by
    ext i
    fin_cases i <;> simp
  right_inv q := by
    ext <;> simp
  map_add' p q := by
    ext <;> simp
  map_smul' r p := by
    ext <;> simp

/-- Squared Euclidean distance on `Plane` in terms of `planeEquivProd` coordinates. -/
lemma dist_sq_planeEquivProd (p q : Plane) :
    dist p q ^ 2 =
      ((planeEquivProd p).1 - (planeEquivProd q).1) ^ 2 +
        ((planeEquivProd p).2 - (planeEquivProd q).2) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [Fin.sum_univ_two, planeEquivProd, Real.dist_eq, sq_abs]

/-- Euclidean distance on `Plane` in terms of `planeEquivProd` coordinates. -/
lemma dist_planeEquivProd (p q : Plane) :
    dist p q =
      Real.sqrt (((planeEquivProd p).1 - (planeEquivProd q).1) ^ 2 +
        ((planeEquivProd p).2 - (planeEquivProd q).2) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, planeEquivProd, Real.dist_eq, sq_abs]

/-- Inner product on `Plane` equals the standard dot product in `planeEquivProd` coordinates. -/
lemma inner_planeEquivProd (p q : Plane) :
    inner ℝ p q =
      (planeEquivProd p).1 * (planeEquivProd q).1 +
        (planeEquivProd p).2 * (planeEquivProd q).2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, planeEquivProd,
    mul_comm]

/-! ### Triangle geometry and Duffy parameterization -/

/-- Twice the signed area of the triangle `(v₀, v₁, v₂)`. -/
def det2 (v₀ v₁ v₂ : ℝ × ℝ) : ℝ :=
  (v₁.1 - v₀.1) * (v₂.2 - v₀.2) - (v₁.2 - v₀.2) * (v₂.1 - v₀.1)

/-- The determinant in terms of edge vectors `v₁ - v₀` and `v₂ - v₁`. -/
lemma det2_eq_edge_cross (v₀ v₁ v₂ : ℝ × ℝ) :
    det2 v₀ v₁ v₂ = (v₁.1 - v₀.1) * (v₂.2 - v₁.2) - (v₁.2 - v₀.2) * (v₂.1 - v₁.1) := by
  unfold det2
  ring

/-- Duffy parameterization mapping `[0, 1] × [0, 1]` onto the closed triangle `(v₀, v₁, v₂)`.
At `u = 0` it collapses to `v₀`; at `u = 1` it traverses `v₁ → v₂`;
at `v = 0` it traverses `v₀ → v₁`; at `v = 1` it traverses `v₀ → v₂`. -/
def duffy (v₀ v₁ v₂ : ℝ × ℝ) (u v : ℝ) : ℝ × ℝ :=
  v₀ + u • (v₁ - v₀) + (u * v) • (v₂ - v₁)

/-- Closed triangle `(v₀, v₁, v₂)` defined as the image of `[0, 1] × [0, 1]` under `duffy`. -/
def closedTriangle (v₀ v₁ v₂ : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1, p = duffy v₀ v₁ v₂ u v}

lemma duffy_mem_closedTriangle (v₀ v₁ v₂ : ℝ × ℝ) {u v : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    duffy v₀ v₁ v₂ u v ∈ closedTriangle v₀ v₁ v₂ :=
  ⟨u, hu, v, hv, rfl⟩

lemma duffy_zero_left (v₀ v₁ v₂ : ℝ × ℝ) (v : ℝ) :
    duffy v₀ v₁ v₂ 0 v = v₀ := by
  simp [duffy]

lemma duffy_one_left (v₀ v₁ v₂ : ℝ × ℝ) (v : ℝ) :
    duffy v₀ v₁ v₂ 1 v = v₁ + v • (v₂ - v₁) := by
  simp [duffy]

lemma duffy_zero_right (v₀ v₁ v₂ : ℝ × ℝ) (u : ℝ) :
    duffy v₀ v₁ v₂ u 0 = v₀ + u • (v₁ - v₀) := by
  simp [duffy]

lemma duffy_one_right (v₀ v₁ v₂ : ℝ × ℝ) (u : ℝ) :
    duffy v₀ v₁ v₂ u 1 = v₀ + u • (v₂ - v₀) := by
  ext <;> simp [duffy] <;> ring

lemma continuous_duffy (v₀ v₁ v₂ : ℝ × ℝ) :
    Continuous (fun p : ℝ × ℝ => duffy v₀ v₁ v₂ p.1 p.2) := by
  unfold duffy
  fun_prop

/-- Divergence computed from the Fréchet derivative `dF` of `F : ℝ × ℝ → ℝ × ℝ`. -/
def divOf (dF : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ) (p : ℝ × ℝ) : ℝ :=
  (dF p (1, 0)).1 + (dF p (0, 1)).2

/-- Outward normal flux of `F` along the oriented segment `a → b`
(with outward normal `(b.2 - a.2, -(b.1 - a.1))` for CCW-oriented boundaries). -/
noncomputable def edgeFlux (F : ℝ × ℝ → ℝ × ℝ) (a b : ℝ × ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    (F (a + t • (b - a))).1 * (b.2 - a.2) - (F (a + t • (b - a))).2 * (b.1 - a.1)

/-! ### Partial derivatives of `duffy` and the pullback vector field -/

private lemma hasDerivAt_duffy_u (v₀ v₁ v₂ : ℝ × ℝ) (u v : ℝ) :
    HasDerivAt (fun u' => duffy v₀ v₁ v₂ u' v)
      ((v₁.1 - v₀.1 + v * (v₂.1 - v₁.1)), (v₁.2 - v₀.2 + v * (v₂.2 - v₁.2))) u := by
  unfold duffy
  have h1 : HasDerivAt (fun u' => v₀.1 + u' * (v₁.1 - v₀.1) + u' * v * (v₂.1 - v₁.1))
      (v₁.1 - v₀.1 + v * (v₂.1 - v₁.1)) u := by
    have := (((hasDerivAt_const u v₀.1).add ((hasDerivAt_id u).mul_const (v₁.1 - v₀.1))).add
      (((hasDerivAt_id u).mul_const v).mul_const (v₂.1 - v₁.1)))
    convert this using 1
    · funext u'; simp [Pi.add_apply]
    · ring
  have h2 : HasDerivAt (fun u' => v₀.2 + u' * (v₁.2 - v₀.2) + u' * v * (v₂.2 - v₁.2))
      (v₁.2 - v₀.2 + v * (v₂.2 - v₁.2)) u := by
    have := (((hasDerivAt_const u v₀.2).add ((hasDerivAt_id u).mul_const (v₁.2 - v₀.2))).add
      (((hasDerivAt_id u).mul_const v).mul_const (v₂.2 - v₁.2)))
    convert this using 1
    · funext u'; simp [Pi.add_apply]
    · ring
  exact h1.prodMk h2

private lemma hasDerivAt_duffy_v (v₀ v₁ v₂ : ℝ × ℝ) (u v : ℝ) :
    HasDerivAt (fun v' => duffy v₀ v₁ v₂ u v')
      ((u * (v₂.1 - v₁.1)), (u * (v₂.2 - v₁.2))) v := by
  unfold duffy
  have h1 : HasDerivAt (fun v' => v₀.1 + u * (v₁.1 - v₀.1) + u * v' * (v₂.1 - v₁.1))
      (u * (v₂.1 - v₁.1)) v := by
    have := (hasDerivAt_const v (v₀.1 + u * (v₁.1 - v₀.1))).add
      (((hasDerivAt_id v).const_mul u).mul_const (v₂.1 - v₁.1))
    convert this using 1
    · funext v'; simp [Pi.add_apply]
    · ring
  have h2 : HasDerivAt (fun v' => v₀.2 + u * (v₁.2 - v₀.2) + u * v' * (v₂.2 - v₁.2))
      (u * (v₂.2 - v₁.2)) v := by
    have := (hasDerivAt_const v (v₀.2 + u * (v₁.2 - v₀.2))).add
      (((hasDerivAt_id v).const_mul u).mul_const (v₂.2 - v₁.2))
    convert this using 1
    · funext v'; simp [Pi.add_apply]
    · ring
  exact h1.prodMk h2

private lemma clm_apply_pair (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (x y : ℝ) :
    L (x, y) = x • L (1, 0) + y • L (0, 1) := by
  have h : (x, y) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [h, map_add, map_smul, map_smul]

/-! ### Edge flux reversal -/

/-- Reversing an oriented edge negates its outward normal flux. -/
theorem edgeFlux_reverse (F : ℝ × ℝ → ℝ × ℝ) (a b : ℝ × ℝ) :
    edgeFlux F b a = -edgeFlux F a b := by
  unfold edgeFlux
  let g : ℝ → ℝ := fun t =>
    (F (a + t • (b - a))).1 * (b.2 - a.2) - (F (a + t • (b - a))).2 * (b.1 - a.1)
  have hrew : ∀ t : ℝ,
      (F (b + t • (a - b))).1 * (a.2 - b.2) - (F (b + t • (a - b))).2 * (a.1 - b.1) =
        -g (1 - t) := by
    intro t
    have hpt : b + t • (a - b) = a + (1 - t) • (b - a) := by
      ext <;> simp <;> ring
    rw [hpt]
    dsimp only [g]
    ring
  simp_rw [hrew]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left g 1]
  norm_num
  rfl

/-! ### 2D Triangle Divergence Theorem -/

/-- Pullback divergence formula on any triangle `(v₀, v₁, v₂)` without requiring `det2 > 0`. -/
theorem triangle_divergence_eq_boundary_flux_general
    (v₀ v₁ v₂ : ℝ × ℝ)
    (F : ℝ × ℝ → ℝ × ℝ) (dF : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ)
    (hdF : ∀ p ∈ closedTriangle v₀ v₁ v₂, HasFDerivAt F (dF p) p)
    (hcont : ContinuousOn dF (closedTriangle v₀ v₁ v₂)) :
    det2 v₀ v₁ v₂ *
        ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, u * divOf dF (duffy v₀ v₁ v₂ u v) =
      edgeFlux F v₀ v₁ + edgeFlux F v₁ v₂ + edgeFlux F v₂ v₀ := by
  let a : ℝ × ℝ := v₁ - v₀
  let b : ℝ × ℝ := v₂ - v₁
  let φ : ℝ → ℝ → ℝ × ℝ := duffy v₀ v₁ v₂
  let G₁ : ℝ → ℝ → ℝ := fun u v =>
    u * ((F (φ u v)).1 * b.2 - (F (φ u v)).2 * b.1)
  let G₂ : ℝ → ℝ → ℝ := fun u v =>
    (F (φ u v)).2 * (a.1 + v * b.1) - (F (φ u v)).1 * (a.2 + v * b.2)
  let g₁ : ℝ → ℝ → ℝ := fun u v =>
    ((F (φ u v)).1 * b.2 - (F (φ u v)).2 * b.1) +
      u * ((dF (φ u v) (a.1 + v * b.1, a.2 + v * b.2)).1 * b.2 -
        (dF (φ u v) (a.1 + v * b.1, a.2 + v * b.2)).2 * b.1)
  let g₂ : ℝ → ℝ → ℝ := fun u v =>
    ((F (φ u v)).2 * b.1 - (F (φ u v)).1 * b.2) +
      ((dF (φ u v) (u * b.1, u * b.2)).2 * (a.1 + v * b.1) -
        (dF (φ u v) (u * b.1, u * b.2)).1 * (a.2 + v * b.2))
  -- Pointwise algebraic identity: g₁ u v + g₂ u v = det2 * (u * divOf dF (φ u v))
  have hsum_pt : ∀ u v : ℝ,
      det2 v₀ v₁ v₂ * (u * divOf dF (φ u v)) = g₁ u v + g₂ u v := by
    intro u v
    have hL₁ := clm_apply_pair (dF (φ u v)) (a.1 + v * b.1) (a.2 + v * b.2)
    have hL₂ := clm_apply_pair (dF (φ u v)) (u * b.1) (u * b.2)
    have hdet := det2_eq_edge_cross v₀ v₁ v₂
    dsimp only [g₁, g₂, divOf]
    rw [hL₁, hL₂, hdet]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      a, b, Prod.fst_sub, Prod.snd_sub]
    ring
  -- Partial derivatives of G₁ and G₂ on [0, 1] × [0, 1]
  have hderiv₁ : ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun u' => G₁ u' v) (g₁ u v) u := by
    intro v hv u hu
    have hφ : HasDerivAt (fun u' => φ u' v) (a.1 + v * b.1, a.2 + v * b.2) u :=
      hasDerivAt_duffy_u v₀ v₁ v₂ u v
    have hFφ : HasDerivAt (fun u' => F (φ u' v))
        (dF (φ u v) (a.1 + v * b.1, a.2 + v * b.2)) u :=
      (hdF (φ u v) (duffy_mem_closedTriangle v₀ v₁ v₂ hu hv)).comp_hasDerivAt u hφ
    have hF₁ := hasFDerivAt_fst.comp_hasDerivAt u hFφ
    have hF₂ := hasFDerivAt_snd.comp_hasDerivAt u hFφ
    have hcomb := (hF₁.mul_const b.2).sub (hF₂.mul_const b.1)
    have hmul := (hasDerivAt_id u).mul hcomb
    convert hmul using 1
    · funext u'; simp [G₁, Pi.sub_apply, Pi.mul_apply]
    · simp only [g₁, Function.comp_apply, Pi.sub_apply, id_eq,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
      ring
  have hderiv₂ : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun v' => G₂ u v') (g₂ u v) v := by
    intro u hu v hv
    have hφ : HasDerivAt (fun v' => φ u v') (u * b.1, u * b.2) v :=
      hasDerivAt_duffy_v v₀ v₁ v₂ u v
    have hFφ : HasDerivAt (fun v' => F (φ u v')) (dF (φ u v) (u * b.1, u * b.2)) v :=
      (hdF (φ u v) (duffy_mem_closedTriangle v₀ v₁ v₂ hu hv)).comp_hasDerivAt v hφ
    have hF₁ := hasFDerivAt_fst.comp_hasDerivAt v hFφ
    have hF₂ := hasFDerivAt_snd.comp_hasDerivAt v hFφ
    have hlin₁ : HasDerivAt (fun v' => a.1 + v' * b.1) b.1 v := by
      have h := (hasDerivAt_const v a.1).add ((hasDerivAt_id v).mul_const b.1)
      convert h using 1
      · funext v'; simp [Pi.add_apply]
      · ring
    have hlin₂ : HasDerivAt (fun v' => a.2 + v' * b.2) b.2 v := by
      have h := (hasDerivAt_const v a.2).add ((hasDerivAt_id v).mul_const b.2)
      convert h using 1
      · funext v'; simp [Pi.add_apply]
      · ring
    have hsub := (hF₂.mul hlin₁).sub (hF₁.mul hlin₂)
    convert hsub using 1
    · funext v'; simp [G₂, Pi.sub_apply, Pi.mul_apply]
    · simp only [g₂, Function.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
      ring
  -- Continuity of F ∘ φ and dF ∘ φ on the compact square [0, 1] × [0, 1]
  have hF_cont : ContinuousOn F (closedTriangle v₀ v₁ v₂) :=
    fun p hp => (hdF p hp).continuousAt.continuousWithinAt
  have hmaps : Set.MapsTo (fun p : ℝ × ℝ => φ p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (closedTriangle v₀ v₁ v₂) := by
    intro p hp
    exact duffy_mem_closedTriangle v₀ v₁ v₂ hp.1 hp.2
  have hφ_cont : ContinuousOn (fun p : ℝ × ℝ => φ p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (continuous_duffy v₀ v₁ v₂).continuousOn
  have hFφ_cont : ContinuousOn (fun p : ℝ × ℝ => F (φ p.1 p.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    hF_cont.comp hφ_cont hmaps
  have hdFφ_cont : ContinuousOn (fun p : ℝ × ℝ => dF (φ p.1 p.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    hcont.comp hφ_cont hmaps
  have hg₁_cont : ContinuousOn (fun p : ℝ × ℝ => g₁ p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hvec : ContinuousOn (fun p : ℝ × ℝ => (a.1 + p.2 * b.1, a.2 + p.2 * b.2))
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by fun_prop
    have happly : ContinuousOn (fun p : ℝ × ℝ =>
        dF (φ p.1 p.2) (a.1 + p.2 * b.1, a.2 + p.2 * b.2))
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      hdFφ_cont.clm_apply hvec
    exact ((hFφ_cont.fst.mul continuousOn_const).sub
        (hFφ_cont.snd.mul continuousOn_const)).add
      (continuous_fst.continuousOn.mul
        ((happly.fst.mul continuousOn_const).sub (happly.snd.mul continuousOn_const)))
  have hg₂_cont : ContinuousOn (fun p : ℝ × ℝ => g₂ p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hvec : ContinuousOn (fun p : ℝ × ℝ => (p.1 * b.1, p.1 * b.2))
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by fun_prop
    have happly : ContinuousOn (fun p : ℝ × ℝ =>
        dF (φ p.1 p.2) (p.1 * b.1, p.1 * b.2))
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      hdFφ_cont.clm_apply hvec
    have hlin₁ : ContinuousOn (fun p : ℝ × ℝ => a.1 + p.2 * b.1)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by fun_prop
    have hlin₂ : ContinuousOn (fun p : ℝ × ℝ => a.2 + p.2 * b.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by fun_prop
    exact ((hFφ_cont.snd.mul continuousOn_const).sub
        (hFφ_cont.fst.mul continuousOn_const)).add
      ((happly.snd.mul hlin₁).sub (happly.fst.mul hlin₂))
  -- Joint integrability on the unit square for Fubini swap and outer interval integrability
  have hg₁_int : IntegrableOn (fun p : ℝ × ℝ => g₁ p.1 p.2)
      (Set.uIoc (0 : ℝ) 1 ×ˢ Set.uIoc (0 : ℝ) 1) (volume.prod volume) := by
    have hcomp : IntegrableOn (fun p : ℝ × ℝ => g₁ p.1 p.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (volume.prod volume) :=
      hg₁_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    refine hcomp.mono_set ?_
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  have hg₂_int : IntegrableOn (fun p : ℝ × ℝ => g₂ p.1 p.2)
      (Set.uIoc (0 : ℝ) 1 ×ˢ Set.uIoc (0 : ℝ) 1) (volume.prod volume) := by
    have hcomp : IntegrableOn (fun p : ℝ × ℝ => g₂ p.1 p.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (volume.prod volume) :=
      hg₂_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    refine hcomp.mono_set ?_
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  -- Interval integrability of slices
  have hg₁_uI : ∀ v ∈ Set.Icc (0 : ℝ) 1, IntervalIntegrable (fun u => g₁ u v) volume 0 1 := by
    intro v hv
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num : (0 : ℝ) ≤ 1) ?_
    exact ContinuousOn.comp (g := fun p : ℝ × ℝ => g₁ p.1 p.2) (f := fun u : ℝ => (u, v))
      hg₁_cont (continuousOn_id.prodMk continuousOn_const) (fun u hu => ⟨hu, hv⟩)
  have hg₁_vI : ∀ u ∈ Set.Icc (0 : ℝ) 1, IntervalIntegrable (fun v => g₁ u v) volume 0 1 := by
    intro u hu
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num : (0 : ℝ) ≤ 1) ?_
    exact ContinuousOn.comp (g := fun p : ℝ × ℝ => g₁ p.1 p.2) (f := fun v : ℝ => (u, v))
      hg₁_cont (continuousOn_const.prodMk continuousOn_id) (fun v hv => ⟨hu, hv⟩)
  have hg₂_vI : ∀ u ∈ Set.Icc (0 : ℝ) 1, IntervalIntegrable (fun v => g₂ u v) volume 0 1 := by
    intro u hu
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num : (0 : ℝ) ≤ 1) ?_
    exact ContinuousOn.comp (g := fun p : ℝ × ℝ => g₂ p.1 p.2) (f := fun v : ℝ => (u, v))
      hg₂_cont (continuousOn_const.prodMk continuousOn_id) (fun v hv => ⟨hu, hv⟩)
  -- Move det2 inside the double integral and split g₁ + g₂
  have hLHS :
      det2 v₀ v₁ v₂ *
          ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, u * divOf dF (duffy v₀ v₁ v₂ u v) =
        (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, g₁ u v) +
          (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, g₂ u v) := by
    rw [← intervalIntegral.integral_const_mul]
    have hinner : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        det2 v₀ v₁ v₂ * (∫ v in (0 : ℝ)..1, u * divOf dF (φ u v)) =
          (∫ v in (0 : ℝ)..1, g₁ u v) + (∫ v in (0 : ℝ)..1, g₂ u v) := by
      intro u hu
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      rw [← intervalIntegral.integral_const_mul]
      simp_rw [hsum_pt u]
      exact intervalIntegral.integral_add (hg₁_vI u hu) (hg₂_vI u hu)
    rw [intervalIntegral.integral_congr hinner]
    have hI₁ : IntervalIntegrable (fun u => ∫ v in (0 : ℝ)..1, g₁ u v) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      have h : Integrable (fun p : ℝ × ℝ => g₁ p.1 p.2)
          ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
        rw [Measure.prod_restrict]
        simpa [IntegrableOn, Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hg₁_int
      exact h.integral_prod_left
    have hI₂ : IntervalIntegrable (fun u => ∫ v in (0 : ℝ)..1, g₂ u v) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      have h : Integrable (fun p : ℝ × ℝ => g₂ p.1 p.2)
          ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
        rw [Measure.prod_restrict]
        simpa [IntegrableOn, Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hg₂_int
      exact h.integral_prod_left
    exact intervalIntegral.integral_add hI₁ hI₂
  have hswap :
      (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, g₁ u v) =
        ∫ v in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, g₁ u v := by
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have h : Integrable (fun p : ℝ × ℝ => g₁ p.1 p.2)
        ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
      rw [Measure.prod_restrict]
      simpa [IntegrableOn, Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hg₁_int
    exact MeasureTheory.integral_integral_swap (f := g₁) h
  -- Evaluate the first integral via FTC in u
  have hpart₁ : (∫ v in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, g₁ u v) = edgeFlux F v₁ v₂ := by
    have hcongr : ∀ v ∈ Set.uIcc (0 : ℝ) 1,
        (∫ u in (0 : ℝ)..1, g₁ u v) =
          (F (v₁ + v • (v₂ - v₁))).1 * (v₂.2 - v₁.2) -
            (F (v₁ + v • (v₂ - v₁))).2 * (v₂.1 - v₁.1) := by
      intro v hv
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hv
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu => hderiv₁ v hv u (by rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu))
        (hg₁_uI v hv)
      rw [hftc]
      simp [G₁, φ, b, duffy_one_left]
    rw [intervalIntegral.integral_congr hcongr]
    rfl
  -- Evaluate the second integral via FTC in v
  have hpart₂ : (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, g₂ u v) =
      edgeFlux F v₀ v₁ + edgeFlux F v₂ v₀ := by
    have hcongr : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        (∫ v in (0 : ℝ)..1, g₂ u v) =
          ((F (v₀ + u • (v₁ - v₀))).1 * (v₁.2 - v₀.2) -
              (F (v₀ + u • (v₁ - v₀))).2 * (v₁.1 - v₀.1)) -
            ((F (v₀ + u • (v₂ - v₀))).1 * (v₂.2 - v₀.2) -
              (F (v₀ + u • (v₂ - v₀))).2 * (v₂.1 - v₀.1)) := by
      intro u hu
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun v hv => hderiv₂ u hu v (by rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hv))
        (hg₂_vI u hu)
      rw [hftc]
      dsimp only [G₂, φ, a, b]
      rw [duffy_one_right, duffy_zero_right]
      simp only [Prod.fst_sub, Prod.snd_sub]
      ring
    rw [intervalIntegral.integral_congr hcongr]
    have hF_seg₁ : ContinuousOn (fun u : ℝ =>
        (F (v₀ + u • (v₁ - v₀))).1 * (v₁.2 - v₀.2) -
          (F (v₀ + u • (v₁ - v₀))).2 * (v₁.1 - v₀.1)) (Set.Icc (0 : ℝ) 1) := by
      have hF₁ : ContinuousOn (fun u : ℝ => F (φ u 0)) (Set.Icc (0 : ℝ) 1) :=
        ContinuousOn.comp (g := fun p : ℝ × ℝ => F (φ p.1 p.2)) (f := fun u : ℝ => (u, (0 : ℝ)))
          hFφ_cont (continuousOn_id.prodMk continuousOn_const)
          (fun u hu => ⟨hu, ⟨by norm_num, by norm_num⟩⟩)
      have h : ContinuousOn (fun u : ℝ =>
          (F (φ u 0)).1 * (v₁.2 - v₀.2) - (F (φ u 0)).2 * (v₁.1 - v₀.1)) (Set.Icc (0 : ℝ) 1) :=
        (hF₁.fst.mul continuousOn_const).sub (hF₁.snd.mul continuousOn_const)
      refine h.congr ?_
      intro u _
      simp [φ, duffy_zero_right]
    have hF_seg₂ : ContinuousOn (fun u : ℝ =>
        (F (v₀ + u • (v₂ - v₀))).1 * (v₂.2 - v₀.2) -
          (F (v₀ + u • (v₂ - v₀))).2 * (v₂.1 - v₀.1)) (Set.Icc (0 : ℝ) 1) := by
      have hF₂ : ContinuousOn (fun u : ℝ => F (φ u 1)) (Set.Icc (0 : ℝ) 1) :=
        ContinuousOn.comp (g := fun p : ℝ × ℝ => F (φ p.1 p.2)) (f := fun u : ℝ => (u, (1 : ℝ)))
          hFφ_cont (continuousOn_id.prodMk continuousOn_const)
          (fun u hu => ⟨hu, ⟨by norm_num, by norm_num⟩⟩)
      have h : ContinuousOn (fun u : ℝ =>
          (F (φ u 1)).1 * (v₂.2 - v₀.2) - (F (φ u 1)).2 * (v₂.1 - v₀.1)) (Set.Icc (0 : ℝ) 1) :=
        (hF₂.fst.mul continuousOn_const).sub (hF₂.snd.mul continuousOn_const)
      refine h.congr ?_
      intro u _
      simp [φ, duffy_one_right]
    have hI_seg₁ : IntervalIntegrable (fun u : ℝ =>
        (F (v₀ + u • (v₁ - v₀))).1 * (v₁.2 - v₀.2) -
          (F (v₀ + u • (v₁ - v₀))).2 * (v₁.1 - v₀.1)) volume 0 1 :=
      hF_seg₁.intervalIntegrable_of_Icc (by norm_num)
    have hI_seg₂ : IntervalIntegrable (fun u : ℝ =>
        (F (v₀ + u • (v₂ - v₀))).1 * (v₂.2 - v₀.2) -
          (F (v₀ + u • (v₂ - v₀))).2 * (v₂.1 - v₀.1)) volume 0 1 :=
      hF_seg₂.intervalIntegrable_of_Icc (by norm_num)
    rw [intervalIntegral.integral_sub hI_seg₁ hI_seg₂]
    change edgeFlux F v₀ v₁ - edgeFlux F v₀ v₂ = edgeFlux F v₀ v₁ + edgeFlux F v₂ v₀
    rw [edgeFlux_reverse F v₀ v₂]
    ring
  rw [hLHS, hswap, hpart₁, hpart₂]
  ring

/-- **2D Triangle Divergence Theorem** (positively oriented nondegenerate triangle). -/
theorem triangle_divergence_eq_boundary_flux
    (v₀ v₁ v₂ : ℝ × ℝ)
    (_hdet : 0 < det2 v₀ v₁ v₂)
    (F : ℝ × ℝ → ℝ × ℝ) (dF : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ)
    (hdF : ∀ p ∈ closedTriangle v₀ v₁ v₂, HasFDerivAt F (dF p) p)
    (hcont : ContinuousOn dF (closedTriangle v₀ v₁ v₂)) :
    det2 v₀ v₁ v₂ *
        ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, u * divOf dF (duffy v₀ v₁ v₂ u v) =
      edgeFlux F v₀ v₁ + edgeFlux F v₁ v₂ + edgeFlux F v₂ v₀ :=
  triangle_divergence_eq_boundary_flux_general v₀ v₁ v₂ F dF hdF hcont

/-! ### Fan-polygon aggregation -/

/-- **Fan-Polygon Divergence Theorem**: summing the triangle divergence formula over the `n`
triangles `(c, v i, v (i + 1))` (`n ≥ 3`, indices modulo `n`) cancels all interior radial edges
`c → v i` and `v i → c`, leaving only the outer boundary flux. -/
theorem fan_polygon_divergence
    {n : ℕ} (hn : 3 ≤ n) [NeZero n]
    (c : ℝ × ℝ) (v : Fin n → ℝ × ℝ)
    (hdet : ∀ i : Fin n, 0 < det2 c (v i) (v (i + 1)))
    (F : ℝ × ℝ → ℝ × ℝ) (dF : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ)
    (hdF : ∀ i : Fin n, ∀ p ∈ closedTriangle c (v i) (v (i + 1)), HasFDerivAt F (dF p) p)
    (hcont : ∀ i : Fin n, ContinuousOn dF (closedTriangle c (v i) (v (i + 1)))) :
    ∑ i : Fin n,
        det2 c (v i) (v (i + 1)) *
          ∫ u in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1, u * divOf dF (duffy c (v i) (v (i + 1)) u w) =
      ∑ i : Fin n, edgeFlux F (v i) (v (i + 1)) := by
  have _ := hn
  have htri : ∀ i : Fin n,
      det2 c (v i) (v (i + 1)) *
          ∫ u in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1, u * divOf dF (duffy c (v i) (v (i + 1)) u w) =
        edgeFlux F c (v i) + edgeFlux F (v i) (v (i + 1)) + edgeFlux F (v (i + 1)) c :=
    fun i => triangle_divergence_eq_boundary_flux c (v i) (v (i + 1)) (hdet i) F dF (hdF i) (hcont i)
  simp_rw [htri]
  calc
    ∑ i : Fin n, (edgeFlux F c (v i) + edgeFlux F (v i) (v (i + 1)) + edgeFlux F (v (i + 1)) c)
        = (∑ i : Fin n, edgeFlux F (v i) (v (i + 1))) +
            ((∑ i : Fin n, edgeFlux F c (v i)) + (∑ i : Fin n, edgeFlux F (v (i + 1)) c)) := by
          simp_rw [Finset.sum_add_distrib]
          ring
    _ = (∑ i : Fin n, edgeFlux F (v i) (v (i + 1))) +
            ((∑ i : Fin n, edgeFlux F c (v i)) + (∑ i : Fin n, edgeFlux F (v i) c)) := by
          congr 2
          exact Equiv.sum_comp (Equiv.addRight (1 : Fin n)) (fun i : Fin n => edgeFlux F (v i) c)
    _ = (∑ i : Fin n, edgeFlux F (v i) (v (i + 1))) +
            ((∑ i : Fin n, edgeFlux F c (v i)) + (∑ i : Fin n, -edgeFlux F c (v i))) := by
          simp_rw [edgeFlux_reverse F c]
    _ = ∑ i : Fin n, edgeFlux F (v i) (v (i + 1)) := by
          simp [Finset.sum_neg_distrib]

end FejesToth.TriangleDivergence
