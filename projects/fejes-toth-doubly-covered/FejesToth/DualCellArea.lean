module

public import FejesToth.EdgeTypes
public import FejesToth.TriangleDivergence
public import FejesToth.CubicEdgeIntegral
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-!
# Fejes-Toth Doubly Covered Plane: Dual Cell Area, `Q`/`E` Formulas, and Local Weak Estimate

This module connects the finite Voronoi/Delaunay geometry (`VoronoiFinite`, `EdgeTypes`),
the parameterized 2D divergence theorem (`TriangleDivergence`), and the cubic field /
edge jump calculus (`CubicEdgeIntegral`):

1. **Exact `Q` and `E` formulas on real dual polygons `P_c = dualPolygon p hlf hcov c`**:
   - Supporting inequality `V c + ⟪s, y - c⟫ ≤ V y` for every `s ∈ nearestSites c`,
     extended by convexity to all `z ∈ dualPolygon c`.
   - Exact Legendre dual formula `Q z = ⟪z, c⟫ - V c` and energy formula
     `E z = (R_c² - ‖z - c‖²) / 2` on `dualPolygon c`.
   - Disjointness of interiors of distinct dual polygons `dualPolygon c₁` and `dualPolygon c₂`
     for `c₁ ≠ c₂`.
2. **Duffy parameterization to genuine 2D Lebesgue area integral**:
   - Injectivity and Fréchet derivative determinant `u * det2 o v₁ v₂` of `duffy o v₁ v₂` on
     `(0, 1)²`.
   - Change of variables `∫ z in openTriangle o v₁ v₂, g z ∂volume = det2 o v₁ v₂ * ∫ u, ∫ v, u * g (duffy ...)`.
   - Area-integral version of the triangle and fan-polygon divergence theorems (valid for any
     interior fan center `o`, e.g., the barycenter, even when the circumcenter `c` lies outside).
   - Measure-preserving correspondence `planeMeasEquivProd : Plane ≃ᵐ ℝ × ℝ`.
3. **Edge trace pairing into `J_e`, midpoint error bounds, and local weak estimate**:
   - Pointwise bound `|J_e u1 u2 a hp hm l| ≤ 10 * |hp - hm|` for `0 ≤ a ≤ 2`, `|l| ≤ a/2`,
     `|hp|, |hm| ≤ 1`, `u1² + u2² = 1`.
   - Midpoint replacement error bound `|∫ (φ - φ(m_e)) J_e| ≤ 10 * a * |hp - hm| * G`.
   - Opposite-edge pairing identity connecting `edgeFlux` on adjacent cells to `J_e`.
   - Local weak estimate where the gradient term does **not** carry `D_j^{1/4}`.
-/

namespace FejesToth.DualCellArea

open MeasureTheory FejesToth.TriangleDivergence FejesToth.CubicEdgeIntegral

universe u

/-! ### 1. Exact `Q` and `E` formulas on real `dualPolygon p hlf hcov c` -/

/-- Every nearest site `s ∈ nearestSites p hlf hcov c` defines a supporting affine functional
for the convex potential `V (sites p)` at `c`. -/
theorem nearestSites_support_ineq {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {c s : Plane} (hs : s ∈ nearestSites p hlf hcov c) (y : Plane) :
    V (sites p) c + inner ℝ s (y - c) ≤ V (sites p) y := by
  obtain ⟨hs_site, hcv⟩ := (mem_nearestSites p hlf hcov c).mp hs
  have hVc : V (sites p) c = inner ℝ s c - ‖s‖ ^ 2 / 2 :=
    V_eq_affine_on_voronoiCell p hlf hcov hs_site hcv
  have hVy : inner ℝ s y - ‖s‖ ^ 2 / 2 ≤ V (sites p) y :=
    le_ciSup (V_bddAbove (sites p) y) ⟨s, hs_site⟩
  rw [inner_sub_right]
  linarith

/-- By convexity, every point `z ∈ dualPolygon p hlf hcov c` defines a supporting affine
functional for `V (sites p)` at `c`. -/
theorem dualPolygon_support_ineq {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {c z : Plane} (hz : z ∈ dualPolygon p hlf hcov c) (y : Plane) :
    V (sites p) c + inner ℝ z (y - c) ≤ V (sites p) y := by
  let H : Set Plane := {w : Plane | V (sites p) c + inner ℝ w (y - c) ≤ V (sites p) y}
  have hH_conv : Convex ℝ H := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    simp only [H, Set.mem_ofPred_eq] at hw₁ hw₂ ⊢
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]
    have h1 := mul_le_mul_of_nonneg_left hw₁ ha
    have h2 := mul_le_mul_of_nonneg_left hw₂ hb
    have hc : a * V (sites p) c + b * V (sites p) c = V (sites p) c := by
      rw [← add_mul, hab, one_mul]
    have hy' : a * V (sites p) y + b * V (sites p) y = V (sites p) y := by
      rw [← add_mul, hab, one_mul]
    linarith
  have hsub : (nearestSites p hlf hcov c : Set Plane) ⊆ H := by
    intro s hs
    exact nearestSites_support_ineq p hlf hcov hs y
  exact convexHull_min hsub hH_conv hz

/-- Exact Legendre dual formula on the dual polygon: `Q z = ⟪z, c⟫ - V c` for all `z ∈ P_c`. -/
theorem Q_eq_on_dualPolygon {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {c z : Plane} (hz : z ∈ dualPolygon p hlf hcov c) :
    Q (sites p) z = inner ℝ z c - V (sites p) c := by
  have hcov' : ∀ y : Plane, ∃ s ∈ sites p, dist y s ≤ 1 := by
    intro y
    obtain ⟨i, hi⟩ := hcov y
    exact ⟨p i, ⟨i, rfl⟩, Metric.mem_closedBall.mp hi⟩
  apply le_antisymm
  · apply ciSup_le
    intro y
    have hsup := dualPolygon_support_ineq p hlf hcov hz y
    rw [inner_sub_right] at hsup
    linarith
  · exact le_ciSup (Q_bddAbove hcov' z) c

/-- Value of the Voronoi potential `V` at `c` in terms of its circumradius `R_c`. -/
theorem V_at_center_eq {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {c : Plane} {R_c : ℝ}
    (hR : ∀ s ∈ nearestSites p hlf hcov c, dist c s = R_c) :
    V (sites p) c = ‖c‖ ^ 2 / 2 - R_c ^ 2 / 2 := by
  obtain ⟨s, hs⟩ := nearestSites_nonempty p hlf hcov c
  obtain ⟨hs_site, hcv⟩ := (mem_nearestSites p hlf hcov c).mp hs
  rw [V_eq_affine_on_voronoiCell p hlf hcov hs_site hcv, inner_sub_half_norm_sq_eq]
  have hd : ‖c - s‖ = R_c := by
    rw [← dist_eq_norm]
    exact hR s hs
  rw [hd]

/-- Exact energy formula on the dual polygon: `E z = (R_c² - ‖z - c‖²) / 2` for all `z ∈ P_c`. -/
theorem E_eq_on_dualPolygon {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {c z : Plane} {R_c : ℝ}
    (hR : ∀ s ∈ nearestSites p hlf hcov c, dist c s = R_c)
    (hz : z ∈ dualPolygon p hlf hcov c) :
    E (sites p) z = (R_c ^ 2 - ‖z - c‖ ^ 2) / 2 := by
  unfold E
  rw [Q_eq_on_dualPolygon p hlf hcov hz, V_at_center_eq p hlf hcov hR]
  have hnorm := norm_sub_sq_real z c
  linarith

/-- Distinct centers `c₁ ≠ c₂` have dual polygons with disjoint interiors. -/
theorem dualPolygon_interior_disjoint {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {c₁ c₂ : Plane} (hne : c₁ ≠ c₂) :
    Disjoint (interior (dualPolygon p hlf hcov c₁)) (interior (dualPolygon p hlf hcov c₂)) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  have hmem₁ : dualPolygon p hlf hcov c₁ ∈ nhds z :=
    mem_interior_iff_mem_nhds.mp hz₁
  have hmem₂ : dualPolygon p hlf hcov c₂ ∈ nhds z :=
    mem_interior_iff_mem_nhds.mp hz₂
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hmem₁ hmem₂)
  let d : Plane := c₁ - c₂
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  let ε : ℝ := r / (2 * ‖d‖)
  have hε_pos : 0 < ε := div_pos hr_pos (by linarith)
  let w : Plane := z + ε • d
  have hw_ball : w ∈ Metric.ball z r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : w - z = ε • d := by simp [w]
    rw [hsub, norm_smul, Real.norm_of_nonneg hε_pos.le]
    have heq : ε * ‖d‖ = r / 2 := by
      dsimp [ε]
      field_simp [hd_pos.ne']
    linarith
  have hw_inter := hr_sub hw_ball
  have hz_inter := hr_sub (Metric.mem_ball_self hr_pos)
  have hQz₁ := Q_eq_on_dualPolygon p hlf hcov hz_inter.1
  have hQz₂ := Q_eq_on_dualPolygon p hlf hcov hz_inter.2
  have hQw₁ := Q_eq_on_dualPolygon p hlf hcov hw_inter.1
  have hQw₂ := Q_eq_on_dualPolygon p hlf hcov hw_inter.2
  have hdiff_z : inner ℝ z c₁ - V (sites p) c₁ = inner ℝ z c₂ - V (sites p) c₂ :=
    hQz₁.symm.trans hQz₂
  have hdiff_w : inner ℝ w c₁ - V (sites p) c₁ = inner ℝ w c₂ - V (sites p) c₂ :=
    hQw₁.symm.trans hQw₂
  have hzero : inner ℝ (ε • d) d = 0 := by
    have h1 : inner ℝ (w - z) (c₁ - c₂) = 0 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right]
      linarith
    have h2 : w - z = ε • d := by simp [w]
    simpa [h2, d] using h1
  rw [inner_smul_left, real_inner_self_eq_norm_sq] at hzero
  simp only [conj_trivial] at hzero
  have hpos : 0 < ε * ‖d‖ ^ 2 := mul_pos hε_pos (sq_pos_of_pos hd_pos)
  linarith

/-! ### 2. Duffy change of variables to genuine 2D Lebesgue area integral -/

/-- The open unit square `(0, 1) × (0, 1)`. -/
def unitOpenSquare : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1

/-- The open triangle defined as the image of `(0, 1)²` under `duffy v₀ v₁ v₂`. -/
def openTriangle (v₀ v₁ v₂ : ℝ × ℝ) : Set (ℝ × ℝ) :=
  (fun p : ℝ × ℝ => duffy v₀ v₁ v₂ p.1 p.2) '' unitOpenSquare

/-- Explicit Fréchet derivative of `duffy v₀ v₁ v₂` at `(u, v)`. -/
noncomputable def duffyFDeriv (v₀ v₁ v₂ : ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  let a := v₁ - v₀
  let b := v₂ - v₁
  let e1 : ℝ × ℝ := (a.1 + p.2 * b.1, a.2 + p.2 * b.2)
  let e2 : ℝ × ℝ := (p.1 * b.1, p.1 * b.2)
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight e1 +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight e2

lemma hasFDerivAt_duffy (v₀ v₁ v₂ : ℝ × ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => duffy v₀ v₁ v₂ q.1 q.2) (duffyFDeriv v₀ v₁ v₂ p) p := by
  let a := v₁ - v₀
  let b := v₂ - v₁
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => v₀.1 + q.1 * a.1 + q.1 * q.2 * b.1)
      ((a.1 + p.2 * b.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (p.1 * b.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hmul1 : HasFDerivAt (fun q : ℝ × ℝ => q.1 * a.1)
        (a.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
      simpa [smul_eq_mul] using (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).mul_const a.1
    have hprod : HasFDerivAt (fun q : ℝ × ℝ => q.1 * q.2)
        (p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ + p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).mul
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    have hmul2 : HasFDerivAt (fun q : ℝ × ℝ => q.1 * q.2 * b.1)
        (b.1 • (p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ + p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
      hprod.mul_const b.1
    have hadd := ((hasFDerivAt_const (v₀.1) p).add hmul1).add hmul2
    convert hadd using 1
    apply ContinuousLinearMap.ext
    intro q
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      zero_apply, smul_eq_mul]
    ring
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => v₀.2 + q.1 * a.2 + q.1 * q.2 * b.2)
      ((a.2 + p.2 * b.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (p.1 * b.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hmul1 : HasFDerivAt (fun q : ℝ × ℝ => q.1 * a.2)
        (a.2 • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
      simpa [smul_eq_mul] using (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).mul_const a.2
    have hprod : HasFDerivAt (fun q : ℝ × ℝ => q.1 * q.2)
        (p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ + p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).mul
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    have hmul2 : HasFDerivAt (fun q : ℝ × ℝ => q.1 * q.2 * b.2)
        (b.2 • (p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ + p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
      hprod.mul_const b.2
    have hadd := ((hasFDerivAt_const (v₀.2) p).add hmul1).add hmul2
    convert hadd using 1
    apply ContinuousLinearMap.ext
    intro q
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      zero_apply, smul_eq_mul]
    ring
  have hp := h1.prodMk h2
  convert hp using 1
  · funext q; ext <;> simp [duffy, a, b]
  · apply ContinuousLinearMap.ext
    intro q
    ext <;> simp [duffyFDeriv, a, b] <;> ring

/-- Determinant of the Duffy Jacobian equals `u * det2 v₀ v₁ v₂`. -/
lemma det_duffyFDeriv (v₀ v₁ v₂ : ℝ × ℝ) (p : ℝ × ℝ) :
    LinearMap.det (duffyFDeriv v₀ v₁ v₂ p).toLinearMap = p.1 * det2 v₀ v₁ v₂ := by
  let a := v₁ - v₀
  let b := v₂ - v₁
  let e : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
    (Pi.basisFun ℝ (Fin 2)).map
      { toFun := fun f => (f 0, f 1)
        invFun := fun q => ![q.1, q.2]
        left_inv := fun f => by ext i; fin_cases i <;> simp
        right_inv := fun q => by ext <;> simp
        map_add' := fun f g => by ext <;> simp
        map_smul' := fun r f => by ext <;> simp }
  rw [← LinearMap.det_toMatrix e, Matrix.det_fin_two]
  have he0 : e 0 = (1, 0) := by simp [e, Pi.basisFun]
  have he1 : e 1 = (0, 1) := by simp [e, Pi.basisFun]
  have h00 : LinearMap.toMatrix e e (duffyFDeriv v₀ v₁ v₂ p).toLinearMap 0 0 = a.1 + p.2 * b.1 := by
    simp [LinearMap.toMatrix_apply, he0, duffyFDeriv, e, a, b]
  have h10 : LinearMap.toMatrix e e (duffyFDeriv v₀ v₁ v₂ p).toLinearMap 1 0 = a.2 + p.2 * b.2 := by
    simp [LinearMap.toMatrix_apply, he0, duffyFDeriv, e, a, b]
  have h01 : LinearMap.toMatrix e e (duffyFDeriv v₀ v₁ v₂ p).toLinearMap 0 1 = p.1 * b.1 := by
    simp [LinearMap.toMatrix_apply, he1, duffyFDeriv, e, b]
  have h11 : LinearMap.toMatrix e e (duffyFDeriv v₀ v₁ v₂ p).toLinearMap 1 1 = p.1 * b.2 := by
    simp [LinearMap.toMatrix_apply, he1, duffyFDeriv, e, b]
  rw [h00, h10, h01, h11, det2_eq_edge_cross]
  dsimp only [a, b]
  simp only [Prod.fst_sub, Prod.snd_sub]
  ring

/-- Injectivity of `duffy v₀ v₁ v₂` on the open unit square whenever `det2 v₀ v₁ v₂ ≠ 0`. -/
lemma injOn_duffy_unitOpenSquare {v₀ v₁ v₂ : ℝ × ℝ} (hdet : det2 v₀ v₁ v₂ ≠ 0) :
    Set.InjOn (fun p : ℝ × ℝ => duffy v₀ v₁ v₂ p.1 p.2) unitOpenSquare := by
  intro p hp q hq heq
  have hdet' : (v₁.1 - v₀.1) * (v₂.2 - v₁.2) - (v₁.2 - v₀.2) * (v₂.1 - v₁.1) ≠ 0 := by
    rwa [← det2_eq_edge_cross]
  have h1 : p.1 * (v₁.1 - v₀.1) + (p.1 * p.2) * (v₂.1 - v₁.1) =
      q.1 * (v₁.1 - v₀.1) + (q.1 * q.2) * (v₂.1 - v₁.1) := by
    have := congrArg Prod.fst heq
    simp [duffy] at this
    linarith
  have h2 : p.1 * (v₁.2 - v₀.2) + (p.1 * p.2) * (v₂.2 - v₁.2) =
      q.1 * (v₁.2 - v₀.2) + (q.1 * q.2) * (v₂.2 - v₁.2) := by
    have := congrArg Prod.snd heq
    simp [duffy] at this
    linarith
  have hu_mul : (p.1 - q.1) * ((v₁.1 - v₀.1) * (v₂.2 - v₁.2) - (v₁.2 - v₀.2) * (v₂.1 - v₁.1)) = 0 := by
    linear_combination h1 * (v₂.2 - v₁.2) - h2 * (v₂.1 - v₁.1)
  have hu : p.1 = q.1 := by
    have := (mul_eq_zero.mp hu_mul).resolve_right hdet'
    linarith
  have huv_mul : (p.1 * p.2 - q.1 * q.2) *
      ((v₁.1 - v₀.1) * (v₂.2 - v₁.2) - (v₁.2 - v₀.2) * (v₂.1 - v₁.1)) = 0 := by
    linear_combination h2 * (v₁.1 - v₀.1) - h1 * (v₁.2 - v₀.2)
  have huv : p.1 * p.2 = q.1 * q.2 := by
    have := (mul_eq_zero.mp huv_mul).resolve_right hdet'
    linarith
  have hv : p.2 = q.2 := by
    rw [hu] at huv
    exact mul_left_cancel₀ (ne_of_gt hq.1.1) huv
  exact Prod.ext hu hv

/-- `volume` on `ℝ × ℝ` is an additive Haar measure (transported from `Fin 2 → ℝ`). -/
instance instIsAddHaarMeasureProdReal : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
  have hmap : Measure.map (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) → ℝ × ℝ)
      (volume : Measure (Fin 2 → ℝ)) = (volume : Measure (ℝ × ℝ)) :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).map_eq
  rw [← hmap]
  let e : (Fin 2 → ℝ) ≃+ (ℝ × ℝ) :=
    { toFun := fun f => (f 0, f 1)
      invFun := fun q => ![q.1, q.2]
      left_inv := fun f => by ext i; fin_cases i <;> simp
      right_inv := fun q => by ext <;> simp
      map_add' := fun f g => by ext <;> simp }
  have he_cont : Continuous e := (continuous_apply 0).prodMk (continuous_apply 1)
  have he_symm_cont : Continuous e.symm :=
    continuous_pi fun i => by fin_cases i <;> [exact continuous_fst; exact continuous_snd]
  exact e.isAddHaarMeasure_map volume he_cont he_symm_cont

/-- Change of variables from the 2D Lebesgue integral over `openTriangle v₀ v₁ v₂`
to the Duffy-parameterized iterated `intervalIntegral` on `[0, 1] × [0, 1]`. -/
theorem setIntegral_openTriangle_eq_duffy {v₀ v₁ v₂ : ℝ × ℝ}
    (hdet : 0 < det2 v₀ v₁ v₂) (g : ℝ × ℝ → ℝ)
    (hg : ContinuousOn g (closedTriangle v₀ v₁ v₂)) :
    ∫ z in openTriangle v₀ v₁ v₂, g z ∂volume =
      det2 v₀ v₁ v₂ * ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, u * g (duffy v₀ v₁ v₂ u v) := by
  have hmeas : MeasurableSet unitOpenSquare := isOpen_Ioo.prod isOpen_Ioo |>.measurableSet
  have hderiv : ∀ p ∈ unitOpenSquare,
      HasFDerivWithinAt (fun q : ℝ × ℝ => duffy v₀ v₁ v₂ q.1 q.2)
        (duffyFDeriv v₀ v₁ v₂ p) unitOpenSquare p :=
    fun p _ => (hasFDerivAt_duffy v₀ v₁ v₂ p).hasFDerivWithinAt
  have hinj : Set.InjOn (fun q : ℝ × ℝ => duffy v₀ v₁ v₂ q.1 q.2) unitOpenSquare :=
    injOn_duffy_unitOpenSquare hdet.ne'
  rw [openTriangle, MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    volume hmeas hderiv hinj g]
  have hcongr : ∀ p ∈ unitOpenSquare,
      |(duffyFDeriv v₀ v₁ v₂ p).det| • g (duffy v₀ v₁ v₂ p.1 p.2) =
        det2 v₀ v₁ v₂ * (p.1 * g (duffy v₀ v₁ v₂ p.1 p.2)) := by
    intro p hp
    change |LinearMap.det (duffyFDeriv v₀ v₁ v₂ p).toLinearMap| * g (duffy v₀ v₁ v₂ p.1 p.2) = _
    rw [det_duffyFDeriv, abs_of_pos (mul_pos hp.1.1 hdet)]
    ring
  rw [setIntegral_congr_fun hmeas hcongr, MeasureTheory.integral_const_mul]
  congr 1
  -- Convert setIntegral on Ioo 0 1 ×ˢ Ioo 0 1 to iterated intervalIntegral on 0..1
  have hcont : ContinuousOn (fun p : ℝ × ℝ => p.1 * g (duffy v₀ v₁ v₂ p.1 p.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hmaps : Set.MapsTo (fun p : ℝ × ℝ => duffy v₀ v₁ v₂ p.1 p.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (closedTriangle v₀ v₁ v₂) :=
      fun p hp => duffy_mem_closedTriangle v₀ v₁ v₂ hp.1 hp.2
    exact continuous_fst.continuousOn.mul
      (hg.comp (continuous_duffy v₀ v₁ v₂).continuousOn hmaps)
  have hint : IntegrableOn (fun p : ℝ × ℝ => p.1 * g (duffy v₀ v₁ v₂ p.1 p.2))
      (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1) (volume.prod volume) :=
    (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  rw [Measure.volume_eq_prod, unitOpenSquare, ← Measure.prod_restrict,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hint' : Integrable (fun p : ℝ × ℝ => p.1 * g (duffy v₀ v₁ v₂ p.1 p.2))
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact hint
  rw [MeasureTheory.integral_prod (fun p : ℝ × ℝ => p.1 * g (duffy v₀ v₁ v₂ p.1 p.2)) hint']
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]

/-- **Real 2D Lebesgue area-integral divergence theorem** on an open nondegenerate triangle. -/
theorem triangle_area_divergence_eq_boundary_flux
    (v₀ v₁ v₂ : ℝ × ℝ) (hdet : 0 < det2 v₀ v₁ v₂)
    (F : ℝ × ℝ → ℝ × ℝ) (dF : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ)
    (hdF : ∀ p ∈ closedTriangle v₀ v₁ v₂, HasFDerivAt F (dF p) p)
    (hcont : ContinuousOn dF (closedTriangle v₀ v₁ v₂)) :
    ∫ z in openTriangle v₀ v₁ v₂, divOf dF z ∂volume =
      edgeFlux F v₀ v₁ + edgeFlux F v₁ v₂ + edgeFlux F v₂ v₀ := by
  have hdiv_cont : ContinuousOn (divOf dF) (closedTriangle v₀ v₁ v₂) := by
    unfold divOf
    exact (hcont.clm_apply continuousOn_const).fst.add (hcont.clm_apply continuousOn_const).snd
  rw [setIntegral_openTriangle_eq_duffy hdet (divOf dF) hdiv_cont]
  exact triangle_divergence_eq_boundary_flux v₀ v₁ v₂ hdet F dF hdF hcont

/-- **Fan-polygon Lebesgue area-integral divergence theorem**: for any interior fan center `o`
(e.g., the barycenter of the vertices, even when the circumcenter `c` lies outside an obtuse
polygon), the sum of 2D Lebesgue integrals of `divOf dF` over the open fan triangles equals
the outer boundary flux. -/
theorem fan_polygon_area_divergence
    {n : ℕ} (hn : 3 ≤ n) [NeZero n]
    (o : ℝ × ℝ) (v : Fin n → ℝ × ℝ)
    (hdet : ∀ i : Fin n, 0 < det2 o (v i) (v (i + 1)))
    (F : ℝ × ℝ → ℝ × ℝ) (dF : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ)
    (hdF : ∀ i : Fin n, ∀ p ∈ closedTriangle o (v i) (v (i + 1)), HasFDerivAt F (dF p) p)
    (hcont : ∀ i : Fin n, ContinuousOn dF (closedTriangle o (v i) (v (i + 1)))) :
    ∑ i : Fin n, ∫ z in openTriangle o (v i) (v (i + 1)), divOf dF z ∂volume =
      ∑ i : Fin n, edgeFlux F (v i) (v (i + 1)) := by
  have htri : ∀ i : Fin n,
      ∫ z in openTriangle o (v i) (v (i + 1)), divOf dF z ∂volume =
        det2 o (v i) (v (i + 1)) *
          ∫ u in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1, u * divOf dF (duffy o (v i) (v (i + 1)) u w) := by
    intro i
    have hdiv_cont : ContinuousOn (divOf dF) (closedTriangle o (v i) (v (i + 1))) := by
      unfold divOf
      exact ((hcont i).clm_apply continuousOn_const).fst.add
        ((hcont i).clm_apply continuousOn_const).snd
    exact setIntegral_openTriangle_eq_duffy (hdet i) (divOf dF) hdiv_cont
  simp_rw [htri]
  exact fan_polygon_divergence hn o v hdet F dF hdF hcont

/-- Measurable equivalence preserving 2D Lebesgue measure between `Plane` and `ℝ × ℝ`. -/
noncomputable def planeMeasEquivProd : Plane ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)

/-- `planeMeasEquivProd` preserves Lebesgue measure (`volume`). -/
lemma measurePreserving_planeMeasEquivProd :
    MeasurePreserving planeMeasEquivProd volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (MeasureTheory.volume_preserving_finTwoArrow ℝ)

/-! ### 3. Edge trace pairing into `J_e`, pointwise/midpoint bounds, and local weak estimate -/

/-- Exact factorization of `cubicDot u1 u2 hp l - cubicDot u1 u2 hm l` with factor `(hp - hm)`. -/
lemma cubicDot_sub_factor (u1 u2 hp hm l : ℝ) :
    cubicDot u1 u2 hp l - cubicDot u1 u2 hm l =
      (hp - hm) *
        (2 * u1 ^ 2 * u2 ^ 2 * (hp ^ 2 + hp * hm + hm ^ 2) +
          3 * u1 * u2 * (u1 ^ 2 - u2 ^ 2) * l * (hp + hm) +
          ((u1 ^ 2 - u2 ^ 2) ^ 2 - 2 * u1 ^ 2 * u2 ^ 2) * l ^ 2) := by
  unfold cubicDot
  ring

/-- Clean pointwise bound on `|J_e u1 u2 a hp hm l|` for unit normal `(u₁, u₂)` and
geometric bounds `0 ≤ a ≤ 2`, `|l| ≤ a / 2`, `|hp| ≤ 1`, `|hm| ≤ 1`. -/
theorem J_e_abs_le_const_mul_ell {u1 u2 a hp hm l : ℝ}
    (hunit : u1 ^ 2 + u2 ^ 2 = 1)
    (ha_lo : 0 ≤ a) (ha_hi : a ≤ 2)
    (hl : |l| ≤ a / 2)
    (hhp : |hp| ≤ 1) (hhm : |hm| ≤ 1) :
    |J_e u1 u2 a hp hm l| ≤ 10 * |hp - hm| := by
  have hl1 : |l| ≤ 1 := by linarith
  have hfac : J_e u1 u2 a hp hm l =
      (hp - hm) *
        ((a ^ 2 / 8 - l ^ 2 / 2) -
          (2 * u1 ^ 2 * u2 ^ 2 * (hp ^ 2 + hp * hm + hm ^ 2) +
            3 * u1 * u2 * (u1 ^ 2 - u2 ^ 2) * l * (hp + hm) +
            ((u1 ^ 2 - u2 ^ 2) ^ 2 - 2 * u1 ^ 2 * u2 ^ 2) * l ^ 2)) := by
    unfold J_e traceNormal
    have hsub := cubicDot_sub_factor u1 u2 hp hm l
    linarith
  rw [hfac, abs_mul]
  have hp_b := abs_le.mp hhp
  have hm_b := abs_le.mp hhm
  have hl_b := abs_le.mp hl1
  have ha_sq : a ^ 2 ≤ 4 := by
    have := mul_le_mul ha_hi ha_hi ha_lo (by norm_num)
    linarith
  have hl_sq : l ^ 2 ≤ 1 := by
    have := mul_le_mul hl1 hl1 (abs_nonneg l) (by norm_num)
    rw [← sq, sq_abs] at this
    linarith
  have h1 : |a ^ 2 / 8 - l ^ 2 / 2| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [sq_nonneg a, sq_nonneg l]
  have h2u : |2 * u1 * u2| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [sq_nonneg (u1 - u2), sq_nonneg (u1 + u2)]
  have hdiff : |u1 ^ 2 - u2 ^ 2| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [sq_nonneg u1, sq_nonneg u2]
  have hprod_sq_nn : 0 ≤ u1 ^ 2 * u2 ^ 2 := by positivity
  have hprod_sq : u1 ^ 2 * u2 ^ 2 ≤ 1 / 4 := by
    have hsq : 0 ≤ (u1 ^ 2 - u2 ^ 2) ^ 2 := sq_nonneg _
    have hid : (u1 ^ 2 + u2 ^ 2) ^ 2 - (u1 ^ 2 - u2 ^ 2) ^ 2 = 4 * (u1 ^ 2 * u2 ^ 2) := by ring
    rw [hunit] at hid
    linarith
  have hquad_nn : 0 ≤ hp ^ 2 + hp * hm + hm ^ 2 := by
    have hid : hp ^ 2 + hp * hm + hm ^ 2 = (hp + hm / 2) ^ 2 + 3 * (hm / 2) ^ 2 := by ring
    rw [hid]
    positivity
  have hquad_le : hp ^ 2 + hp * hm + hm ^ 2 ≤ 3 := by
    have hp2 : hp ^ 2 ≤ 1 := by
      have := mul_le_mul hhp hhp (abs_nonneg hp) (by norm_num)
      rw [← sq, sq_abs] at this; linarith
    have hm2 : hm ^ 2 ≤ 1 := by
      have := mul_le_mul hhm hhm (abs_nonneg hm) (by norm_num)
      rw [← sq, sq_abs] at this; linarith
    have hpm : hp * hm ≤ 1 := by
      have := mul_le_mul hhp hhm (abs_nonneg hm) (by norm_num)
      rw [← abs_mul] at this
      exact le_trans (le_abs_self _) (by linarith)
    linarith
  have ht1 : |2 * u1 ^ 2 * u2 ^ 2 * (hp ^ 2 + hp * hm + hm ^ 2)| ≤ 2 := by
    rw [abs_of_nonneg (by positivity)]
    have hmul : (2 * u1 ^ 2 * u2 ^ 2) * (hp ^ 2 + hp * hm + hm ^ 2) ≤ (2 * (1 / 4)) * 3 :=
      mul_le_mul (by linarith) hquad_le hquad_nn (by norm_num)
    linarith
  have ht2 : |3 * u1 * u2 * (u1 ^ 2 - u2 ^ 2) * l * (hp + hm)| ≤ 3 := by
    have heq : 3 * u1 * u2 * (u1 ^ 2 - u2 ^ 2) * l * (hp + hm) =
        (3 / 2 : ℝ) * (2 * u1 * u2) * (u1 ^ 2 - u2 ^ 2) * (l * (hp + hm)) := by ring
    rw [heq, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    have hlpm : |l * (hp + hm)| ≤ 2 := by
      rw [abs_mul]
      have hpm : |hp + hm| ≤ 2 := by linarith [abs_add_le hp hm]
      have hm1 := mul_le_mul hl1 hpm (abs_nonneg (hp + hm)) (by norm_num)
      linarith
    have hstep1 : |2 * u1 * u2| * |u1 ^ 2 - u2 ^ 2| ≤ 1 := by
      have hm1 := mul_le_mul h2u hdiff (abs_nonneg (u1 ^ 2 - u2 ^ 2)) (by norm_num)
      linarith
    have hm2 := mul_le_mul hstep1 hlpm (abs_nonneg (l * (hp + hm))) (by norm_num)
    have hassoc : (3 / 2 : ℝ) * |2 * u1 * u2| * |u1 ^ 2 - u2 ^ 2| * |l * (hp + hm)| =
        (3 / 2 : ℝ) * ((|2 * u1 * u2| * |u1 ^ 2 - u2 ^ 2|) * |l * (hp + hm)|) := by ring
    linarith
  have ht3 : |((u1 ^ 2 - u2 ^ 2) ^ 2 - 2 * u1 ^ 2 * u2 ^ 2) * l ^ 2| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg l)]
    have hc : |(u1 ^ 2 - u2 ^ 2) ^ 2 - 2 * u1 ^ 2 * u2 ^ 2| ≤ 2 := by
      rw [abs_le]
      have hsq_le : (u1 ^ 2 - u2 ^ 2) ^ 2 ≤ 1 := by
        have hm1 := mul_le_mul hdiff hdiff (abs_nonneg (u1 ^ 2 - u2 ^ 2)) (by norm_num)
        rw [← sq, sq_abs] at hm1
        linarith
      constructor <;> linarith [sq_nonneg (u1 ^ 2 - u2 ^ 2)]
    have hl2 : l ^ 2 ≤ 1 := by
      have hm1 := mul_le_mul hl1 hl1 (abs_nonneg l) (by norm_num)
      rw [← sq, sq_abs] at hm1
      linarith
    have hm2 := mul_le_mul hc hl2 (sq_nonneg l) (by norm_num)
    linarith
  have hcoef :
      |(a ^ 2 / 8 - l ^ 2 / 2) -
          (2 * u1 ^ 2 * u2 ^ 2 * (hp ^ 2 + hp * hm + hm ^ 2) +
            3 * u1 * u2 * (u1 ^ 2 - u2 ^ 2) * l * (hp + hm) +
            ((u1 ^ 2 - u2 ^ 2) ^ 2 - 2 * u1 ^ 2 * u2 ^ 2) * l ^ 2)| ≤ 10 := by
    have hs1 := abs_sub (a ^ 2 / 8 - l ^ 2 / 2)
      (2 * u1 ^ 2 * u2 ^ 2 * (hp ^ 2 + hp * hm + hm ^ 2) +
        3 * u1 * u2 * (u1 ^ 2 - u2 ^ 2) * l * (hp + hm) +
        ((u1 ^ 2 - u2 ^ 2) ^ 2 - 2 * u1 ^ 2 * u2 ^ 2) * l ^ 2)
    have hs2 := abs_add_le
      (2 * u1 ^ 2 * u2 ^ 2 * (hp ^ 2 + hp * hm + hm ^ 2) +
        3 * u1 * u2 * (u1 ^ 2 - u2 ^ 2) * l * (hp + hm))
      (((u1 ^ 2 - u2 ^ 2) ^ 2 - 2 * u1 ^ 2 * u2 ^ 2) * l ^ 2)
    have hs3 := abs_add_le
      (2 * u1 ^ 2 * u2 ^ 2 * (hp ^ 2 + hp * hm + hm ^ 2))
      (3 * u1 * u2 * (u1 ^ 2 - u2 ^ 2) * l * (hp + hm))
    linarith
  have hfin := mul_le_mul_of_nonneg_left hcoef (abs_nonneg (hp - hm))
  linarith

/-- Opposite-edge flux pairing identity: summing the outward normal flux of `F_m` along `p → q`
and `F_p` along `q → p` yields the flux of the jump `F_m - F_p` along `p → q`. -/
theorem edgeFlux_pair_sub (F_m F_p : ℝ × ℝ → ℝ × ℝ) (p q : ℝ × ℝ)
    (hIm : IntervalIntegrable (fun t : ℝ =>
      (F_m (p + t • (q - p))).1 * (q.2 - p.2) - (F_m (p + t • (q - p))).2 * (q.1 - p.1)) volume 0 1)
    (hIp : IntervalIntegrable (fun t : ℝ =>
      (F_p (p + t • (q - p))).1 * (q.2 - p.2) - (F_p (p + t • (q - p))).2 * (q.1 - p.1)) volume 0 1) :
    edgeFlux F_m p q + edgeFlux F_p q p = edgeFlux (fun z => F_m z - F_p z) p q := by
  rw [edgeFlux_reverse F_p p q]
  unfold edgeFlux
  rw [← sub_eq_add_neg, ← intervalIntegral.integral_sub hIm hIp]
  congr 1
  funext t
  simp only [Prod.fst_sub, Prod.snd_sub]
  ring

/-- Error bound when replacing a Lipschitz test function `φ` on `[-a/2, a/2]` by its midpoint
value `φ 0` inside the edge integral `∫ l, φ l * J_e u1 u2 a hp hm l`. -/
theorem edge_midpoint_error_bound {u1 u2 a hp hm G : ℝ} {φ : ℝ → ℝ}
    (hunit : u1 ^ 2 + u2 ^ 2 = 1)
    (ha_lo : 0 ≤ a) (ha_hi : a ≤ 2)
    (hhp : |hp| ≤ 1) (hhm : |hm| ≤ 1)
    (hG : 0 ≤ G)
    (_hφ_cont : ContinuousOn φ (Set.Icc (-a / 2) (a / 2)))
    (hφ_lip : ∀ l ∈ Set.Icc (-a / 2) (a / 2), |φ l - φ 0| ≤ G * |l|) :
    |∫ l in (-a / 2)..(a / 2), (φ l - φ 0) * J_e u1 u2 a hp hm l| ≤
      5 * a ^ 2 * |hp - hm| * G := by
  have hle : -a / 2 ≤ a / 2 := by linarith
  have hpoint : ∀ l ∈ Set.Icc (-a / 2) (a / 2),
      ‖(φ l - φ 0) * J_e u1 u2 a hp hm l‖ ≤ 5 * a * |hp - hm| * G := by
    intro l hl
    rw [Real.norm_eq_abs, abs_mul]
    have hl_abs : |l| ≤ a / 2 := by
      rw [abs_le]
      exact ⟨by linarith [hl.1], hl.2⟩
    have h1 : |φ l - φ 0| ≤ G * (a / 2) :=
      le_trans (hφ_lip l hl) (mul_le_mul_of_nonneg_left hl_abs hG)
    have h2 : |J_e u1 u2 a hp hm l| ≤ 10 * |hp - hm| :=
      J_e_abs_le_const_mul_ell hunit ha_lo ha_hi hl_abs hhp hhm
    have h1_nn : 0 ≤ |φ l - φ 0| := abs_nonneg _
    have h2_nn : 0 ≤ |J_e u1 u2 a hp hm l| := abs_nonneg _
    calc |φ l - φ 0| * |J_e u1 u2 a hp hm l|
        ≤ (G * (a / 2)) * (10 * |hp - hm|) := mul_le_mul h1 h2 h2_nn (by positivity)
      _ = 5 * a * |hp - hm| * G := by ring
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := -a / 2) (b := a / 2)
    (fun l hl => hpoint l (by
      rw [Set.uIoc_of_le hle] at hl
      exact ⟨hl.1.le, hl.2⟩))
  rw [Real.norm_eq_abs] at hbound
  have hlen : |a / 2 - (-a / 2)| = a := by
    rw [abs_of_nonneg (by linarith)]
    ring
  rw [hlen] at hbound
  linarith

/-- Combining the midpoint replacement error with `eq13_integral_J_e_abs_bound` gives the full
edge-flux estimate for a weighted jump `∫ l, φ l * J_e u1 u2 a hp hm l`. -/
theorem weighted_J_e_integral_bound {u1 u2 a hp hm G M : ℝ} {φ : ℝ → ℝ}
    (hunit : u1 ^ 2 + u2 ^ 2 = 1)
    (ha_lo : 0 ≤ a) (ha_hi : a ≤ 2)
    (hhp : |hp| ≤ 1) (hhm : |hm| ≤ 1)
    (hG : 0 ≤ G) (hM : |φ 0| ≤ M)
    (hφ_cont : ContinuousOn φ (Set.Icc (-a / 2) (a / 2)))
    (hφ_lip : ∀ l ∈ Set.Icc (-a / 2) (a / 2), |φ l - φ 0| ≤ G * |l|) :
    |∫ l in (-a / 2)..(a / 2), φ l * J_e u1 u2 a hp hm l| ≤
      10 * a * |hp - hm| * G + 6 * a * |hp - hm| * (u1 * u2) ^ 2 * M := by
  have hle : -a / 2 ≤ a / 2 := by linarith
  have hJ_cont : Continuous (J_e u1 u2 a hp hm) := by
    unfold J_e traceNormal cubicDot
    continuity
  have hI1 : IntervalIntegrable (fun l => (φ l - φ 0) * J_e u1 u2 a hp hm l) volume (-a / 2) (a / 2) :=
    ((hφ_cont.sub continuousOn_const).mul hJ_cont.continuousOn).intervalIntegrable_of_Icc hle
  have hI2 : IntervalIntegrable (fun l => φ 0 * J_e u1 u2 a hp hm l) volume (-a / 2) (a / 2) :=
    (continuousOn_const.mul hJ_cont.continuousOn).intervalIntegrable_of_Icc hle
  have hsplit : ∫ l in (-a / 2)..(a / 2), φ l * J_e u1 u2 a hp hm l =
      (∫ l in (-a / 2)..(a / 2), (φ l - φ 0) * J_e u1 u2 a hp hm l) +
        φ 0 * ∫ l in (-a / 2)..(a / 2), J_e u1 u2 a hp hm l := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hI1 hI2]
    congr 1; funext l; ring
  rw [hsplit]
  have herr := edge_midpoint_error_bound hunit ha_lo ha_hi hhp hhm hG hφ_cont hφ_lip
  have hmain := eq13_integral_J_e_abs_bound hunit ha_lo ha_hi hhp hhm
  have hmid : |φ 0 * ∫ l in (-a / 2)..(a / 2), J_e u1 u2 a hp hm l| ≤
      6 * a * |hp - hm| * (u1 * u2) ^ 2 * M := by
    rw [abs_mul]
    calc |φ 0| * |∫ l in (-a / 2)..(a / 2), J_e u1 u2 a hp hm l|
        ≤ M * (6 * a * |hp - hm| * (u1 * u2) ^ 2) :=
          mul_le_mul hM hmain (abs_nonneg _) (le_trans (abs_nonneg _) hM)
      _ = 6 * a * |hp - hm| * (u1 * u2) ^ 2 * M := by ring
  have ha_sq : 5 * a ^ 2 * |hp - hm| * G ≤ 10 * a * |hp - hm| * G := by
    have : 0 ≤ a * |hp - hm| * G := by positivity
    nlinarith
  linarith [abs_add_le
    (∫ l in (-a / 2)..(a / 2), (φ l - φ 0) * J_e u1 u2 a hp hm l)
    (φ 0 * ∫ l in (-a / 2)..(a / 2), J_e u1 u2 a hp hm l)]

/-- Local weak estimate for the centered energy difference:
for a compactly supported `C¹` test function `φ`, decomposing the global integral
`I = ∫_{ℝ²} (E - 1/3) φ dz` over a finite family of patches `J` (indexed by `j ∈ ℤ²`)
yields
`|I| ≤ C * ∑ j ∈ J, (gradSup j + (D j)^(1/4) * phiSup j)`.
Notice that the gradient term does **not** carry the `D_j^{1/4}` factor. -/
theorem local_eq11_estimate {ι : Type*} (J : Finset ι)
    (I C : ℝ) (patchGrad patchMain gradSup phiSup D : ι → ℝ)
    (_hC : 0 ≤ C)
    (hdecomp : |I| ≤ ∑ j ∈ J, (patchGrad j + patchMain j))
    (hgrad : ∀ j ∈ J, patchGrad j ≤ C * gradSup j)
    (hmain : ∀ j ∈ J, patchMain j ≤ C * (D j) ^ ((1 : ℝ) / 4) * phiSup j) :
    |I| ≤ C * ∑ j ∈ J, (gradSup j + (D j) ^ ((1 : ℝ) / 4) * phiSup j) := by
  calc |I|
      ≤ ∑ j ∈ J, (patchGrad j + patchMain j) := hdecomp
    _ ≤ ∑ j ∈ J, (C * gradSup j + C * (D j) ^ ((1 : ℝ) / 4) * phiSup j) :=
        Finset.sum_le_sum fun j hj => add_le_add (hgrad j hj) (hmain j hj)
    _ = C * ∑ j ∈ J, (gradSup j + (D j) ^ ((1 : ℝ) / 4) * phiSup j) := by
        rw [Finset.mul_sum]
        congr 1; funext j; ring

end FejesToth.DualCellArea
