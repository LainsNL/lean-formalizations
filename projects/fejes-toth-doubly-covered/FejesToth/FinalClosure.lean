module

public import FejesToth.GlobalAssembly
public import FejesToth.CubicEdgeIntegral

@[expose] public section

/-!
# Fejes-Toth Doubly Covered Plane: Final Closure

This module closes **`FejesToth.MainChain.LargeDistFlowEstimate.{u}`** and hence the
unconditional theorem **`FejesToth.main : FejesToth.MainStatement.{u}`** directly
directly from local finiteness and unit-disk covering hypotheses `(hlf, hcov)`.
-/

open MeasureTheory
open FejesToth
open FejesToth.SmoothProfileC6
open FejesToth.TriangleDivergence
open FejesToth.DualCellArea
open FejesToth.DualFanDivergence
open FejesToth.CubicEdgeIntegral
open FejesToth.MainChain
open FejesToth.GlobalAssembly

namespace FejesToth.FinalClosure

universe u

/-! ## Section 1: 45°-Rotated Cubic Field `cubicFieldAt45` & Jump Bound Bridge -/

/-- Orthogonal involution rotating by 45° so the `√2 ℤ²` lattice axes match `(±1/√2, ±1/√2)`. -/
noncomputable def rot45 (z : ℝ × ℝ) : ℝ × ℝ :=
  ((z.1 + z.2) / Real.sqrt 2, (z.1 - z.2) / Real.sqrt 2)

private lemma rot45_invol (z : ℝ × ℝ) : rot45 (rot45 z) = z := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  ext <;> simp only [rot45] <;> field_simp [hpos.ne'] <;> rw [hsq] <;> ring

private lemma rot45_dot (a b : ℝ × ℝ) :
    (rot45 a).1 * (rot45 b).1 + (rot45 a).2 * (rot45 b).2 = a.1 * b.1 + a.2 * b.2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  simp only [rot45]
  field_simp [hpos.ne']
  rw [hsq]; ring

private lemma rot45_norm_sq (a : ℝ × ℝ) :
    (rot45 a).1 ^ 2 + (rot45 a).2 ^ 2 = a.1 ^ 2 + a.2 ^ 2 := by
  simpa only [sq] using rot45_dot a a

private lemma rot45_sub (a b : ℝ × ℝ) : rot45 (a - b) = rot45 a - rot45 b := by
  ext <;> simp only [rot45, Prod.fst_sub, Prod.snd_sub] <;> ring

private lemma energyAt_rot45 (c : ℝ × ℝ) (Rc : ℝ) (z : ℝ × ℝ) :
    energyAt (rot45 c) Rc (rot45 z) = energyAt c Rc z := by
  unfold energyAt
  have h := rot45_norm_sq (z - c)
  rw [rot45_sub] at h
  simp only [Prod.fst_sub, Prod.snd_sub] at h
  rw [h]

/-- The cubic field `H_c` rotated into the 45° frame where `θ_e = |τ_x - 1/√2|`. -/
noncomputable def cubicFieldAt45 (c : ℝ × ℝ) (Rc : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  rot45 (cubicFieldAt (rot45 c) Rc (rot45 z))

private lemma cubicFieldAt45_dot_eq (c : ℝ × ℝ) (Rc : ℝ) (z v : ℝ × ℝ) :
    (cubicFieldAt45 c Rc z).1 * v.1 + (cubicFieldAt45 c Rc z).2 * v.2 =
      (cubicFieldAt (rot45 c) Rc (rot45 z)).1 * (rot45 v).1 +
      (cubicFieldAt (rot45 c) Rc (rot45 z)).2 * (rot45 v).2 := by
  unfold cubicFieldAt45
  calc (rot45 (cubicFieldAt (rot45 c) Rc (rot45 z))).1 * v.1 +
        (rot45 (cubicFieldAt (rot45 c) Rc (rot45 z))).2 * v.2
      = (rot45 (cubicFieldAt (rot45 c) Rc (rot45 z))).1 * (rot45 (rot45 v)).1 +
        (rot45 (cubicFieldAt (rot45 c) Rc (rot45 z))).2 * (rot45 (rot45 v)).2 := by
        rw [rot45_invol]
    _ = _ := rot45_dot _ _

private lemma norm_cubicFieldAt45_le_three (c : ℝ × ℝ) (Rc : ℝ) (z : ℝ × ℝ)
    (hRc_lo : 0 ≤ Rc) (hRc_hi : Rc ≤ 1)
    (hdist : (c.1 - z.1) ^ 2 + (c.2 - z.2) ^ 2 ≤ 1) :
    Real.sqrt ((cubicFieldAt45 c Rc z).1 ^ 2 + (cubicFieldAt45 c Rc z).2 ^ 2) ≤ 3 := by
  unfold cubicFieldAt45
  rw [rot45_norm_sq]
  have hdist45 : ((rot45 c).1 - (rot45 z).1) ^ 2 + ((rot45 c).2 - (rot45 z).2) ^ 2 ≤ 1 := by
    have h := rot45_norm_sq (c - z)
    rw [rot45_sub] at h
    simp only [Prod.fst_sub, Prod.snd_sub] at h
    linarith
  exact norm_cubicFieldAt_le_three hRc_lo hRc_hi hdist45

/-- Exact Fréchet derivative of `z ↦ cubicFieldAt c Rc z` (as a `ℝ × ℝ → ℝ × ℝ` map). -/
private noncomputable def dCubicFieldAt (c : ℝ × ℝ) (Rc : ℝ) (z : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let α := c.1 - z.1
  let β := c.2 - z.2
  let E := energyAt c Rc z
  let dx1 := α ^ 2 - E + β ^ 2
  let dy1 := 3 * α * β
  let dx2 := 3 * α * β
  let dy2 := β ^ 2 - E + α ^ 2
  (dx1 • ContinuousLinearMap.fst ℝ ℝ ℝ + dy1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (dx2 • ContinuousLinearMap.fst ℝ ℝ ℝ + dy2 • ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma hasFDerivAt_cubicFieldAt (c : ℝ × ℝ) (Rc : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (cubicFieldAt c Rc) (dCubicFieldAt c Rc z) z := by
  have h1 : HasFDerivAt (fun w : ℝ × ℝ => w.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun w : ℝ × ℝ => w.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasFDerivAt_snd
  have hα : HasFDerivAt (fun w : ℝ × ℝ => c.1 - w.1) (-ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    convert (hasFDerivAt_const c.1 z).sub h1 using 1
    simp only [zero_sub]
  have hβ : HasFDerivAt (fun w : ℝ × ℝ => c.2 - w.2) (-ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    convert (hasFDerivAt_const c.2 z).sub h2 using 1
    simp only [zero_sub]
  have hα2 : HasFDerivAt (fun w : ℝ × ℝ => (w.1 - c.1) ^ 2)
      ((2 * (z.1 - c.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    have := (h1.sub (hasFDerivAt_const c.1 z)).pow 2
    convert this using 1
    apply ContinuousLinearMap.ext; intro v; simp
  have hβ2 : HasFDerivAt (fun w : ℝ × ℝ => (w.2 - c.2) ^ 2)
      ((2 * (z.2 - c.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    have := (h2.sub (hasFDerivAt_const c.2 z)).pow 2
    convert this using 1
    apply ContinuousLinearMap.ext; intro v; simp
  have hE : HasFDerivAt (energyAt c Rc)
      ((c.1 - z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (c.2 - z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    have := ((hasFDerivAt_const (Rc ^ 2) z).sub (hα2.add hβ2)).const_mul ((2 : ℝ)⁻¹)
    convert this using 1
    · funext w; simp only [energyAt, Pi.sub_apply, Pi.add_apply]; ring
    · apply ContinuousLinearMap.ext; intro v; simp; ring
  have hcβ2 : HasFDerivAt (fun w : ℝ × ℝ => (c.2 - w.2) ^ 2)
      (-(2 * (c.2 - z.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    have := hβ.pow 2
    convert this using 1
    apply ContinuousLinearMap.ext; intro v; simp
  have hcα2 : HasFDerivAt (fun w : ℝ × ℝ => (c.1 - w.1) ^ 2)
      (-(2 * (c.1 - z.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    have := hα.pow 2
    convert this using 1
    apply ContinuousLinearMap.ext; intro v; simp
  have hH1 : HasFDerivAt (fun w : ℝ × ℝ => (cubicFieldAt c Rc w).1)
      (((c.1 - z.1) ^ 2 - energyAt c Rc z + (c.2 - z.2) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (3 * (c.1 - z.1) * (c.2 - z.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    have := (hE.mul hα).sub (hα.mul hcβ2)
    have hfun : (energyAt c Rc * (fun w => c.1 - w.1) - (fun w => c.1 - w.1) * fun w => (c.2 - w.2) ^ 2) =
        fun w => (cubicFieldAt c Rc w).1 := funext fun w => by
      simp only [Pi.sub_apply, Pi.mul_apply, cubicFieldAt]
    rw [hfun] at this
    convert this using 1
    apply ContinuousLinearMap.ext; intro v; simp; ring
  have hH2 : HasFDerivAt (fun w : ℝ × ℝ => (cubicFieldAt c Rc w).2)
      ((3 * (c.1 - z.1) * (c.2 - z.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       ((c.2 - z.2) ^ 2 - energyAt c Rc z + (c.1 - z.1) ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    have := (hE.mul hβ).sub (hβ.mul hcα2)
    have hfun : (energyAt c Rc * (fun w => c.2 - w.2) - (fun w => c.2 - w.2) * fun w => (c.1 - w.1) ^ 2) =
        fun w => (cubicFieldAt c Rc w).2 := funext fun w => by
      simp only [Pi.sub_apply, Pi.mul_apply, cubicFieldAt]
    rw [hfun] at this
    convert this using 1
    apply ContinuousLinearMap.ext; intro v; simp; ring
  exact hH1.prodMk hH2

/-- Linear map corresponding to `rot45`. -/
private noncomputable def rot45CLM : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((Real.sqrt 2)⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
    ((Real.sqrt 2)⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ))

private lemma rot45CLM_apply (z : ℝ × ℝ) : rot45CLM z = rot45 z := by
  ext <;> simp [rot45CLM, rot45, div_eq_inv_mul]
  ring

private lemma hasFDerivAt_cubicFieldAt45 (c : ℝ × ℝ) (Rc : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (cubicFieldAt45 c Rc)
      (rot45CLM.comp ((dCubicFieldAt (rot45 c) Rc (rot45 z)).comp rot45CLM)) z := by
  have hrot : HasFDerivAt rot45 rot45CLM z := by
    have heq : rot45 = rot45CLM := funext fun w => (rot45CLM_apply w).symm
    rw [heq]; exact rot45CLM.hasFDerivAt
  have h := rot45CLM.hasFDerivAt.comp z
    ((hasFDerivAt_cubicFieldAt (rot45 c) Rc (rot45 z)).comp z hrot)
  have hfun : (⇑rot45CLM ∘ cubicFieldAt (rot45 c) Rc ∘ rot45) = cubicFieldAt45 c Rc :=
    funext fun w => by simp [Function.comp_apply, cubicFieldAt45, rot45CLM_apply]
  rwa [hfun] at h

/-- Divergence of `cubicFieldAt45 - cubicFieldAt` vanishes identically! -/
private lemma div_cubicFieldAt45_sub_eq_zero (c : ℝ × ℝ) (Rc : ℝ) (z : ℝ × ℝ) :
    let dΔ := (rot45CLM.comp ((dCubicFieldAt (rot45 c) Rc (rot45 z)).comp rot45CLM)) -
      dCubicFieldAt c Rc z
    (dΔ (1, 0)).1 + (dΔ (0, 1)).2 = 0 := by
  intro dΔ
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hE := energyAt_rot45 c Rc z
  have hnorm := rot45_norm_sq (c - z)
  rw [rot45_sub] at hnorm
  simp only [Prod.fst_sub, Prod.snd_sub] at hnorm
  dsimp only [dΔ, dCubicFieldAt, rot45CLM]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
    Prod.fst_sub, Prod.snd_sub, add_apply, sub_apply, smul_apply, smul_eq_mul]
  rw [hE]
  field_simp [hpos.ne']
  rw [hsq]
  linarith [hnorm]

private noncomputable def dualMid {S : Set Plane} (e : VoronoiEdge S) : Plane :=
  ((1 : ℝ) / 2) • (e.pSite + e.qSite)

private lemma e_tau_unit {S : Set Plane} (e : VoronoiEdge S) :
    e.tau 0 ^ 2 + e.tau 1 ^ 2 = 1 := by
  have hsq : ‖e.tau‖ ^ 2 = 1 := by rw [e.norm_tau]; norm_num
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
  simpa [Real.norm_eq_abs, sq_abs] using hsq

private lemma e_normal_coords {S : Set Plane} (e : VoronoiEdge S) :
    e.normal 0 = -e.tau 1 ∧ e.normal 1 = e.tau 0 := by
  constructor <;> simp [VoronoiEdge.normal, rot90]

private lemma e_q_sub_p_eq_a_smul_normal {S : Set Plane} (e : VoronoiEdge S) :
    e.qSite - e.pSite = e.a • e.normal := by
  have ha : e.a ≠ 0 := e.a_pos.ne'
  have h : (e.a)⁻¹ • (e.qSite - e.pSite) = e.normal := e.normal_eq
  rw [← h, smul_smul, mul_inv_cancel₀ ha, one_smul]

private lemma e_q_sub_p_coords {S : Set Plane} (e : VoronoiEdge S) :
    e.qSite 0 - e.pSite 0 = e.a * (-e.tau 1) ∧
    e.qSite 1 - e.pSite 1 = e.a * e.tau 0 := by
  have hqp := e_q_sub_p_eq_a_smul_normal e
  have ⟨hn0, hn1⟩ := e_normal_coords e
  constructor
  · have h0 := congrArg (fun v : Plane => v 0) hqp
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h0
    rw [h0, hn0]
  · have h1 := congrArg (fun v : Plane => v 1) hqp
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h1
    rw [h1, hn1]

private lemma vertex_sub_dualMid_decomp {S : Set Plane}
    (e : VoronoiEdge S) {c : Plane}
    (hc_p : c ∈ voronoiCell S e.pSite)
    (hc_q : c ∈ voronoiCell S e.qSite) :
    let h := (c 0 - dualMid e 0) * e.tau 0 + (c 1 - dualMid e 1) * e.tau 1
    c 0 - dualMid e 0 = h * e.tau 0 ∧
    c 1 - dualMid e 1 = h * e.tau 1 := by
  intro h
  have hdist_eq : dist c e.pSite = dist c e.qSite :=
    le_antisymm (hc_p e.qSite e.hqS) (hc_q e.pSite e.hpS)
  have hsq_eq : (c 0 - e.pSite 0) ^ 2 + (c 1 - e.pSite 1) ^ 2 =
      (c 0 - e.qSite 0) ^ 2 + (c 1 - e.qSite 1) ^ 2 := by
    have h1 : dist c e.pSite ^ 2 = dist c e.qSite ^ 2 := by rw [hdist_eq]
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Fin.sum_univ_two, Fin.sum_univ_two] at h1
    simpa [Real.dist_eq, sq_abs] using h1
  have horth_qp : (c 0 - dualMid e 0) * (e.qSite 0 - e.pSite 0) +
      (c 1 - dualMid e 1) * (e.qSite 1 - e.pSite 1) = 0 := by
    simp only [dualMid, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply]
    linarith
  have ⟨hqp0, hqp1⟩ := e_q_sub_p_coords e
  have horth : (c 0 - dualMid e 0) * (-e.tau 1) + (c 1 - dualMid e 1) * e.tau 0 = 0 := by
    rw [hqp0, hqp1] at horth_qp
    have : e.a * ((c 0 - dualMid e 0) * (-e.tau 1) + (c 1 - dualMid e 1) * e.tau 0) = 0 := by
      linarith
    exact (mul_eq_zero.mp this).resolve_left e.a_pos.ne'
  have hunit := e_tau_unit e
  set dx := c 0 - dualMid e 0
  set dy := c 1 - dualMid e 1
  set u := e.tau 0
  set v := e.tau 1
  constructor
  · change dx = (dx * u + dy * v) * u
    linear_combination -dx * hunit - v * horth
  · change dy = (dx * u + dy * v) * v
    linear_combination -dy * hunit + u * horth

private lemma dualMid_sub_pSite_coords {S : Set Plane} (e : VoronoiEdge S) (i : Fin 2) :
    dualMid e i - e.pSite i = (e.qSite i - e.pSite i) / 2 := by
  simp only [dualMid, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply]
  ring

private lemma dist_dualMid_le_one {ι : Type u} (p : ι → Plane)
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (e : VoronoiEdge (sites p)) {c : Plane}
    (hc_p : c ∈ voronoiCell (sites p) e.pSite)
    (hc_q : c ∈ voronoiCell (sites p) e.qSite) :
    let h := (c 0 - dualMid e 0) * e.tau 0 + (c 1 - dualMid e 1) * e.tau 1
    |h| ≤ 1 := by
  intro h
  have hdist_le1 : dist c e.pSite ≤ 1 := by
    obtain ⟨i, hi⟩ := hcov c
    exact (hc_p (p i) ⟨i, rfl⟩).trans (by simpa [Metric.mem_closedBall] using hi)
  have ⟨hd0, hd1⟩ := vertex_sub_dualMid_decomp e hc_p hc_q
  have ⟨hqp0, hqp1⟩ := e_q_sub_p_coords e
  have hunit := e_tau_unit e
  have hsq : dist c e.pSite ^ 2 = h ^ 2 + (e.a / 2) ^ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs]
    have hm0 : c 0 - e.pSite 0 = h * e.tau 0 + e.a * (-e.tau 1) / 2 := by
      rw [← hqp0, ← hd0]; linarith [dualMid_sub_pSite_coords e 0]
    have hm1 : c 1 - e.pSite 1 = h * e.tau 1 + e.a * e.tau 0 / 2 := by
      rw [← hqp1, ← hd1]; linarith [dualMid_sub_pSite_coords e 1]
    rw [hm0, hm1]
    linear_combination (h ^ 2 + (e.a / 2) ^ 2) * hunit
  have hh_sq : h ^ 2 ≤ 1 := by
    have : dist c e.pSite ^ 2 ≤ 1 := by nlinarith [dist_nonneg (x := c) (y := e.pSite)]
    nlinarith [sq_nonneg (e.a / 2)]
  exact abs_le_of_sq_le_sq (by linarith) (by norm_num)

private lemma hp_sub_hm_eq_ell {S : Set Plane} (e : VoronoiEdge S) :
    let hp := (e.cPlus 0 - dualMid e 0) * e.tau 0 + (e.cPlus 1 - dualMid e 1) * e.tau 1
    let hm := (e.cMinus 0 - dualMid e 0) * e.tau 0 + (e.cMinus 1 - dualMid e 1) * e.tau 1
    hp - hm = e.ell := by
  intro hp hm
  have hunit := e_tau_unit e
  have hdiff0 : e.cPlus 0 - e.cMinus 0 = e.ell * e.tau 0 := by
    simp only [VoronoiEdge.tau, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
    field_simp [e.ell_pos.ne']
  have hdiff1 : e.cPlus 1 - e.cMinus 1 = e.ell * e.tau 1 := by
    simp only [VoronoiEdge.tau, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
    field_simp [e.ell_pos.ne']
  change ((e.cPlus 0 - dualMid e 0) * e.tau 0 + (e.cPlus 1 - dualMid e 1) * e.tau 1) -
      ((e.cMinus 0 - dualMid e 0) * e.tau 0 + (e.cMinus 1 - dualMid e 1) * e.tau 1) = e.ell
  have : ((e.cPlus 0 - dualMid e 0) * e.tau 0 + (e.cPlus 1 - dualMid e 1) * e.tau 1) -
      ((e.cMinus 0 - dualMid e 0) * e.tau 0 + (e.cMinus 1 - dualMid e 1) * e.tau 1) =
      (e.cPlus 0 - e.cMinus 0) * e.tau 0 + (e.cPlus 1 - e.cMinus 1) * e.tau 1 := by ring
  rw [this, hdiff0, hdiff1]
  linear_combination e.ell * hunit

/-- Pure algebraic identity matching `cubicFieldAt · τ` with `CubicEdgeIntegral.traceNormal`. -/
private lemma traceNormal_alg (u v h l a : ℝ) (hunit : u ^ 2 + v ^ 2 = 1) :
    let α := h * u - l * v
    let β := h * v + l * u
    let E := a ^ 2 / 8 - l ^ 2 / 2
    (E * α - α * β ^ 2) * u + (E * β - β * α ^ 2) * v =
      traceNormal u v a h l := by
  intro α β E
  unfold traceNormal cubicDot
  dsimp only [α, β, E]
  linear_combination (a ^ 2 / 8 - l ^ 2 / 2) * h * hunit

private lemma cubicFieldAt45_dot_tau_eq_traceNormal {S : Set Plane}
    (e : VoronoiEdge S) {c : Plane} {Rc : ℝ}
    (hc_p : c ∈ voronoiCell S e.pSite)
    (hc_q : c ∈ voronoiCell S e.qSite)
    (hRc : dist c e.pSite = Rc) (t : ℝ) :
    let γt : ℝ × ℝ := toP e.pSite + t • (toP e.qSite - toP e.pSite)
    let h := (c 0 - dualMid e 0) * e.tau 0 + (c 1 - dualMid e 1) * e.tau 1
    let l := (t - 1 / 2) * e.a
    let u1 := (e.tau 0 + e.tau 1) / Real.sqrt 2
    let u2 := (e.tau 0 - e.tau 1) / Real.sqrt 2
    (cubicFieldAt45 (toP c) Rc γt).1 * (toP e.tau).1 +
    (cubicFieldAt45 (toP c) Rc γt).2 * (toP e.tau).2 =
      traceNormal u1 u2 e.a h l := by
  intro γt h l u1 u2
  have ⟨hd0, hd1⟩ := vertex_sub_dualMid_decomp e hc_p hc_q
  have ⟨hqp0, hqp1⟩ := e_q_sub_p_coords e
  have hunit := e_tau_unit e
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hu_unit : u1 ^ 2 + u2 ^ 2 = 1 := by
    dsimp only [u1, u2]; field_simp [hpos.ne']; nlinarith [hsq, hunit]
  have hm0 : c 0 - e.pSite 0 = h * e.tau 0 + e.a * (-e.tau 1) / 2 := by
    rw [← hqp0, ← hd0]; linarith [dualMid_sub_pSite_coords e 0]
  have hm1 : c 1 - e.pSite 1 = h * e.tau 1 + e.a * e.tau 0 / 2 := by
    rw [← hqp1, ← hd1]; linarith [dualMid_sub_pSite_coords e 1]
  have hRc_sq : Rc ^ 2 = h ^ 2 + (e.a / 2) ^ 2 := by
    rw [← hRc, EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs]
    rw [hm0, hm1]
    linear_combination (h ^ 2 + (e.a / 2) ^ 2) * hunit
  have hα0 : (toP c).1 - γt.1 = h * e.tau 0 + l * e.tau 1 := by
    change c 0 - (e.pSite 0 + t * (e.qSite 0 - e.pSite 0)) = _
    rw [show c 0 - (e.pSite 0 + t * (e.qSite 0 - e.pSite 0)) =
        (c 0 - e.pSite 0) - t * (e.qSite 0 - e.pSite 0) by ring, hm0, hqp0]
    dsimp only [l]; ring
  have hβ0 : (toP c).2 - γt.2 = h * e.tau 1 - l * e.tau 0 := by
    change c 1 - (e.pSite 1 + t * (e.qSite 1 - e.pSite 1)) = _
    rw [show c 1 - (e.pSite 1 + t * (e.qSite 1 - e.pSite 1)) =
        (c 1 - e.pSite 1) - t * (e.qSite 1 - e.pSite 1) by ring, hm1, hqp1]
    dsimp only [l]; ring
  have hα : (rot45 (toP c)).1 - (rot45 γt).1 = h * u1 - l * u2 := by
    simp only [rot45, u1, u2]
    have : ((toP c).1 + (toP c).2) / Real.sqrt 2 - (γt.1 + γt.2) / Real.sqrt 2 =
        (((toP c).1 - γt.1) + ((toP c).2 - γt.2)) / Real.sqrt 2 := by ring
    rw [this, hα0, hβ0]; ring
  have hβ : (rot45 (toP c)).2 - (rot45 γt).2 = h * u2 + l * u1 := by
    simp only [rot45, u1, u2]
    have : ((toP c).1 - (toP c).2) / Real.sqrt 2 - (γt.1 - γt.2) / Real.sqrt 2 =
        (((toP c).1 - γt.1) - ((toP c).2 - γt.2)) / Real.sqrt 2 := by ring
    rw [this, hα0, hβ0]; ring
  have hE : energyAt (rot45 (toP c)) Rc (rot45 γt) = e.a ^ 2 / 8 - l ^ 2 / 2 := by
    rw [energyAt_rot45]
    unfold energyAt
    have h1 : γt.1 - (toP c).1 = -(h * e.tau 0 + l * e.tau 1) := by linarith
    have h2 : γt.2 - (toP c).2 = -(h * e.tau 1 - l * e.tau 0) := by linarith
    rw [hRc_sq, h1, h2]
    linear_combination -(h ^ 2 + l ^ 2) / 2 * hunit
  rw [cubicFieldAt45_dot_eq]
  have hru1 : (rot45 (toP e.tau)).1 = u1 := rfl
  have hru2 : (rot45 (toP e.tau)).2 = u2 := rfl
  unfold cubicFieldAt
  simp only [hru1, hru2]
  rw [hE, hα, hβ]
  exact traceNormal_alg u1 u2 h l e.a hu_unit

set_option maxHeartbeats 400000 in
/-- Edge-jump integral bound for the 45°-rotated cubic field `cubicFieldAt45`:
`|∫_0^1 (H45_{c_+} - H45_{c_-})(γ_e(t)) · τ_e dt| ≤ 6 * ℓ_e * θ_e`. -/
private theorem eq13_edge_jump_integral_le45 {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (e : VoronoiEdge (sites p)) :
    let γt : ℝ → ℝ × ℝ := fun t => toP e.pSite + t • (toP e.qSite - toP e.pSite)
    let Rc := nearestDist p hlf hcov
    |∫ t in (0 : ℝ)..1,
      (((cubicFieldAt45 (toP e.cPlus) (Rc e.cPlus) (γt t)).1 -
          (cubicFieldAt45 (toP e.cMinus) (Rc e.cMinus) (γt t)).1) * (toP e.tau).1 +
       ((cubicFieldAt45 (toP e.cPlus) (Rc e.cPlus) (γt t)).2 -
          (cubicFieldAt45 (toP e.cMinus) (Rc e.cMinus) (γt t)).2) * (toP e.tau).2)| ≤
      6 * e.ell * theta e := by
  intro γt Rc
  set hp := (e.cPlus 0 - dualMid e 0) * e.tau 0 + (e.cPlus 1 - dualMid e 1) * e.tau 1
  set hm := (e.cMinus 0 - dualMid e 0) * e.tau 0 + (e.cMinus 1 - dualMid e 1) * e.tau 1
  set u1 := (e.tau 0 + e.tau 1) / Real.sqrt 2
  set u2 := (e.tau 0 - e.tau 1) / Real.sqrt 2
  have hRc_p : dist e.cPlus e.pSite = Rc e.cPlus :=
    (nearestDist_eq_of_mem p hlf hcov ((mem_nearestSites p hlf hcov e.cPlus).mpr
      ⟨e.hpS, e.cPlus_mem_voronoiCell_p⟩)).symm
  have hRc_m : dist e.cMinus e.pSite = Rc e.cMinus :=
    (nearestDist_eq_of_mem p hlf hcov ((mem_nearestSites p hlf hcov e.cMinus).mpr
      ⟨e.hpS, e.cMinus_mem_voronoiCell_p⟩)).symm
  have hcongr : ∀ t : ℝ,
      (((cubicFieldAt45 (toP e.cPlus) (Rc e.cPlus) (γt t)).1 -
          (cubicFieldAt45 (toP e.cMinus) (Rc e.cMinus) (γt t)).1) * (toP e.tau).1 +
       ((cubicFieldAt45 (toP e.cPlus) (Rc e.cPlus) (γt t)).2 -
          (cubicFieldAt45 (toP e.cMinus) (Rc e.cMinus) (γt t)).2) * (toP e.tau).2) =
      J_e u1 u2 e.a hp hm ((t - 1 / 2) * e.a) := by
    intro t
    have h1 := cubicFieldAt45_dot_tau_eq_traceNormal e e.cPlus_mem_voronoiCell_p
      e.cPlus_mem_voronoiCell_q hRc_p t
    have h2 := cubicFieldAt45_dot_tau_eq_traceNormal e e.cMinus_mem_voronoiCell_p
      e.cMinus_mem_voronoiCell_q hRc_m t
    unfold J_e
    rw [sub_mul, sub_mul]
    linarith only [h1, h2]
  have hcov_int :
      ∫ t in (0 : ℝ)..1, J_e u1 u2 e.a hp hm ((t - 1 / 2) * e.a) =
      (e.a)⁻¹ * ∫ l in (-e.a / 2)..(e.a / 2), J_e u1 u2 e.a hp hm l := by
    have ha : e.a ≠ 0 := e.a_pos.ne'
    have heq_f : ∀ t : ℝ, (t - 1 / 2) * e.a = e.a * t + (-e.a / 2) := fun t => by ring
    simp_rw [heq_f]
    have hcomp := intervalIntegral.integral_comp_mul_add
      (f := fun l => J_e u1 u2 e.a hp hm l)
      (a := (0 : ℝ)) (b := (1 : ℝ)) (c := e.a) (d := -e.a / 2) ha
    rw [hcomp]
    have hlo : e.a * (0 : ℝ) + -e.a / 2 = -e.a / 2 := by ring
    have hhi : e.a * (1 : ℝ) + -e.a / 2 = e.a / 2 := by ring
    rw [hlo, hhi]
    simp [smul_eq_mul]
  rw [intervalIntegral.integral_congr (fun t _ => hcongr t), hcov_int, abs_mul,
    abs_of_pos (inv_pos.mpr e.a_pos)]
  have ha_le : e.a ≤ 2 := e.a_le_two p hcov rfl
  have hhp : |hp| ≤ 1 := dist_dualMid_le_one p hcov e e.cPlus_mem_voronoiCell_p e.cPlus_mem_voronoiCell_q
  have hhm : |hm| ≤ 1 := dist_dualMid_le_one p hcov e e.cMinus_mem_voronoiCell_p e.cMinus_mem_voronoiCell_q
  have h13 := eq13_integral_J_e_theta_bound (e_tau_unit e) e.tau_x_nonneg e.a_pos.le ha_le hhp hhm
  have hdiff : |hp - hm| = e.ell := by
    rw [hp_sub_hm_eq_ell e, abs_of_pos e.ell_pos]
  rw [hdiff] at h13
  calc (e.a)⁻¹ * |∫ l in (-e.a / 2)..(e.a / 2), J_e u1 u2 e.a hp hm l|
      ≤ (e.a)⁻¹ * (6 * e.a * e.ell * theta e) :=
        mul_le_mul_of_nonneg_left h13 (inv_nonneg.mpr e.a_pos.le)
    _ = 6 * e.ell * theta e := by field_simp [e.a_pos.ne']

/-- Pointwise bound on `J_e(l)` for `|hp|, |hm| ≤ 1`, `0 ≤ a ≤ 2`, `|l| ≤ a / 2`:
`|J_e(l)| ≤ 14 * |hp - hm|`. -/
private lemma abs_J_e_le {u1 u2 a hp hm l : ℝ}
    (hunit : u1 ^ 2 + u2 ^ 2 = 1) (ha_lo : 0 ≤ a) (ha_hi : a ≤ 2)
    (hhp : |hp| ≤ 1) (hhm : |hm| ≤ 1) (hl : |l| ≤ a / 2) :
    |J_e u1 u2 a hp hm l| ≤ 14 * |hp - hm| := by
  have hu1 : |u1| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg u2]) (by norm_num)
  have hu2 : |u2| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg u1]) (by norm_num)
  have hl1 : |l| ≤ 1 := by linarith
  have hdot_le : |cubicDot u1 u2 hp l - cubicDot u1 u2 hm l| ≤ 13 * |hp - hm| := by
    have hdiff : cubicDot u1 u2 hp l - cubicDot u1 u2 hm l =
        (hp - hm) * ((hp ^ 2 + hp * hm + hm ^ 2) * (2 * u1 ^ 2 * u2 ^ 2) +
          (hp + hm) * l * (u1 * u2 * (u1 ^ 2 - u2 ^ 2) * 3) +
          l ^ 2 * (u1 ^ 4 + u2 ^ 4 - 4 * u1 ^ 2 * u2 ^ 2)) := by
      unfold cubicDot; ring
    rw [hdiff, abs_mul]
    have h1 : |hp ^ 2 + hp * hm + hm ^ 2| ≤ 3 := by
      have hp' := abs_le.mp hhp; have hm' := abs_le.mp hhm
      rw [abs_le]; constructor <;> nlinarith
    have h2 : |2 * u1 ^ 2 * u2 ^ 2| ≤ 2 := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith [sq_nonneg u1, sq_nonneg u2]
    have h3 : |hp + hm| ≤ 2 := by
      have hp' := abs_le.mp hhp; have hm' := abs_le.mp hhm
      rw [abs_le]; constructor <;> linarith
    have h4 : |u1 * u2 * (u1 ^ 2 - u2 ^ 2) * 3| ≤ 3 := by
      have hu12 : |u1 * u2| ≤ 1 := by
        rw [abs_mul]; nlinarith [abs_nonneg u1, abs_nonneg u2]
      have hsqd : |u1 ^ 2 - u2 ^ 2| ≤ 1 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg u1, sq_nonneg u2]
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      nlinarith [abs_nonneg (u1 * u2), abs_nonneg (u1 ^ 2 - u2 ^ 2)]
    have h5 : |l ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg l)]; nlinarith [abs_le.mp hl1]
    have h6 : |u1 ^ 4 + u2 ^ 4 - 4 * u1 ^ 2 * u2 ^ 2| ≤ 1 := by
      rw [abs_le]
      have hsq1 : (u1 ^ 2 + u2 ^ 2) ^ 2 = 1 := by rw [hunit]; norm_num
      constructor <;> nlinarith [sq_nonneg (u1 ^ 2 - u2 ^ 2), sq_nonneg u1, sq_nonneg u2]
    have htri : |(hp ^ 2 + hp * hm + hm ^ 2) * (2 * u1 ^ 2 * u2 ^ 2) +
          (hp + hm) * l * (u1 * u2 * (u1 ^ 2 - u2 ^ 2) * 3) +
          l ^ 2 * (u1 ^ 4 + u2 ^ 4 - 4 * u1 ^ 2 * u2 ^ 2)| ≤ 13 := by
      calc _ ≤ |(hp ^ 2 + hp * hm + hm ^ 2) * (2 * u1 ^ 2 * u2 ^ 2) +
              (hp + hm) * l * (u1 * u2 * (u1 ^ 2 - u2 ^ 2) * 3)| +
              |l ^ 2 * (u1 ^ 4 + u2 ^ 4 - 4 * u1 ^ 2 * u2 ^ 2)| := abs_add_le _ _
        _ ≤ |(hp ^ 2 + hp * hm + hm ^ 2) * (2 * u1 ^ 2 * u2 ^ 2)| +
              |(hp + hm) * l * (u1 * u2 * (u1 ^ 2 - u2 ^ 2) * 3)| +
              |l ^ 2 * (u1 ^ 4 + u2 ^ 4 - 4 * u1 ^ 2 * u2 ^ 2)| := by
            linarith [abs_add_le ((hp ^ 2 + hp * hm + hm ^ 2) * (2 * u1 ^ 2 * u2 ^ 2))
              ((hp + hm) * l * (u1 * u2 * (u1 ^ 2 - u2 ^ 2) * 3))]
        _ = |hp ^ 2 + hp * hm + hm ^ 2| * |2 * u1 ^ 2 * u2 ^ 2| +
              |hp + hm| * |l| * |u1 * u2 * (u1 ^ 2 - u2 ^ 2) * 3| +
              |l ^ 2| * |u1 ^ 4 + u2 ^ 4 - 4 * u1 ^ 2 * u2 ^ 2| := by
            simp only [abs_mul]
        _ ≤ 3 * 2 + 2 * 1 * 3 + 1 * 1 := by
            have ha := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
            have hb := mul_le_mul (mul_le_mul h3 hl1 (abs_nonneg _) (by norm_num)) h4
              (abs_nonneg _) (by norm_num)
            have hc := mul_le_mul h5 h6 (abs_nonneg _) (by norm_num)
            linarith
        _ = 13 := by norm_num
    linarith [mul_le_mul_of_nonneg_left htri (abs_nonneg (hp - hm))]
  have hmain : J_e u1 u2 a hp hm l =
      (hp - hm) * (a ^ 2 / 8 - l ^ 2 / 2) - (cubicDot u1 u2 hp l - cubicDot u1 u2 hm l) := by
    unfold J_e traceNormal; ring
  have hE : |a ^ 2 / 8 - l ^ 2 / 2| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [abs_le.mp hl1]
  rw [hmain]
  calc |(hp - hm) * (a ^ 2 / 8 - l ^ 2 / 2) - (cubicDot u1 u2 hp l - cubicDot u1 u2 hm l)|
      ≤ |(hp - hm) * (a ^ 2 / 8 - l ^ 2 / 2)| + |cubicDot u1 u2 hp l - cubicDot u1 u2 hm l| :=
        abs_sub _ _
    _ = |hp - hm| * |a ^ 2 / 8 - l ^ 2 / 2| + |cubicDot u1 u2 hp l - cubicDot u1 u2 hm l| := by
        rw [abs_mul]
    _ ≤ |hp - hm| * 1 + 13 * |hp - hm| := by
        linarith [mul_le_mul_of_nonneg_left hE (abs_nonneg (hp - hm))]
    _ = 14 * |hp - hm| := by ring

/-! ## Section 2: 45°-Rotated Global Combined Divergence Identity -/

private noncomputable def deltaG (d : ℝ) (Rc : Plane → ℝ) (c : Plane) (z : ℝ × ℝ) : ℝ × ℝ :=
  let s := phi6_prod d z / 6
  (s * ((cubicFieldAt45 (toP c) (Rc c) z).1 - (cubicFieldAt (toP c) (Rc c) z).1),
   s * ((cubicFieldAt45 (toP c) (Rc c) z).2 - (cubicFieldAt (toP c) (Rc c) z).2))

private noncomputable def dDeltaH (c : ℝ × ℝ) (Rc : ℝ) (z : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (rot45CLM.comp ((dCubicFieldAt (rot45 c) Rc (rot45 z)).comp rot45CLM)) - dCubicFieldAt c Rc z

private noncomputable def dDeltaG (d : ℝ) (Rc : Plane → ℝ) (c : Plane) (z : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let s := phi6_prod d z / 6
  let ds : (ℝ × ℝ) →L[ℝ] ℝ :=
    (6 : ℝ)⁻¹ • lin2 (phi6_dx d (WithLp.toLp 2 ![z.1, z.2]))
      (phi6_dy d (WithLp.toLp 2 ![z.1, z.2]))
  let dh : ℝ × ℝ :=
    ((cubicFieldAt45 (toP c) (Rc c) z).1 - (cubicFieldAt (toP c) (Rc c) z).1,
     (cubicFieldAt45 (toP c) (Rc c) z).2 - (cubicFieldAt (toP c) (Rc c) z).2)
  let dH := dDeltaH (toP c) (Rc c) z
  ((dh.1 • ds) + s • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp dH)).prod
    ((dh.2 • ds) + s • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp dH))

private lemma hasFDerivAt_deltaG {d : ℝ} (hd : 100 < d) (Rc : Plane → ℝ) (c : Plane) (z : ℝ × ℝ) :
    HasFDerivAt (deltaG d Rc c) (dDeltaG d Rc c z) z := by
  have hs : HasFDerivAt (fun w => phi6_prod d w / 6)
      ((6 : ℝ)⁻¹ • lin2 (phi6_dx d (WithLp.toLp 2 ![z.1, z.2]))
        (phi6_dy d (WithLp.toLp 2 ![z.1, z.2]))) z := by
    have h := (hasFDerivAt_phi6_prod hd z).const_mul (6 : ℝ)⁻¹
    convert h using 1
    funext w; simp [div_eq_inv_mul]
  have hΔ : HasFDerivAt (fun w => (cubicFieldAt45 (toP c) (Rc c) w).1 - (cubicFieldAt (toP c) (Rc c) w).1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (dDeltaH (toP c) (Rc c) z)) z := by
    have h := (hasFDerivAt_cubicFieldAt45 (toP c) (Rc c) z).sub
      (hasFDerivAt_cubicFieldAt (toP c) (Rc c) z)
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp z h
  have hΔ2 : HasFDerivAt (fun w => (cubicFieldAt45 (toP c) (Rc c) w).2 - (cubicFieldAt (toP c) (Rc c) w).2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (dDeltaH (toP c) (Rc c) z)) z := by
    have h := (hasFDerivAt_cubicFieldAt45 (toP c) (Rc c) z).sub
      (hasFDerivAt_cubicFieldAt (toP c) (Rc c) z)
    exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp z h
  have h1 := hs.mul hΔ
  have h2 := hs.mul hΔ2
  convert h1.prodMk h2 using 1
  · funext w; rfl
  · apply ContinuousLinearMap.ext; intro v; ext <;> simp [dDeltaG, smul_eq_mul] <;> ring

private lemma divOf_dDeltaG (d : ℝ) (Rc : Plane → ℝ) (c : Plane) (z : ℝ × ℝ) :
    divOf (dDeltaG d Rc c) z =
      (((cubicFieldAt45 (toP c) (Rc c) z).1 - (cubicFieldAt (toP c) (Rc c) z).1) *
          phi6_dx d (WithLp.toLp 2 ![z.1, z.2]) +
       ((cubicFieldAt45 (toP c) (Rc c) z).2 - (cubicFieldAt (toP c) (Rc c) z).2) *
          phi6_dy d (WithLp.toLp 2 ![z.1, z.2])) / 6 := by
  have h0 : divOf (dDeltaH (toP c) (Rc c)) z = 0 :=
    div_cubicFieldAt45_sub_eq_zero (toP c) (Rc c) z
  unfold divOf at h0 ⊢
  simp only [dDeltaG, dDeltaH, lin2, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    add_apply, smul_apply, sub_apply, smul_eq_mul] at h0 ⊢
  linear_combination (phi6_prod d z / 6) * h0

private lemma continuous_cubicFieldAt (c0 : ℝ × ℝ) (Rc : ℝ) :
    Continuous (cubicFieldAt c0 Rc) := by
  have hE : Continuous (energyAt c0 Rc) := by unfold energyAt; fun_prop
  have h1 : Continuous (fun q : ℝ × ℝ => (cubicFieldAt c0 Rc q).1) := by
    change Continuous fun q => energyAt c0 Rc q * (c0.1 - q.1) - (c0.1 - q.1) * (c0.2 - q.2) ^ 2
    fun_prop
  have h2 : Continuous (fun q : ℝ × ℝ => (cubicFieldAt c0 Rc q).2) := by
    change Continuous fun q => energyAt c0 Rc q * (c0.2 - q.2) - (c0.2 - q.2) * (c0.1 - q.1) ^ 2
    fun_prop
  exact h1.prodMk h2

private lemma continuous_cubicFieldAt45 (c0 : ℝ × ℝ) (Rc : ℝ) :
    Continuous (cubicFieldAt45 c0 Rc) := by
  have hrot : Continuous rot45 := by unfold rot45; fun_prop
  exact hrot.comp ((continuous_cubicFieldAt (rot45 c0) Rc).comp hrot)

private lemma continuous_dDeltaG {d : ℝ} (hd : 100 < d) (Rc : Plane → ℝ) (c : Plane) :
    Continuous (dDeltaG d Rc c) := by
  have hφ : Continuous (phi6_prod d) :=
    Differentiable.continuous fun w => (hasFDerivAt_phi6_prod hd w).differentiableAt
  have ⟨hφx_p, hφy_p⟩ := continuous_phi6_grad hd
  have htoLp : Continuous (fun q : ℝ × ℝ => (WithLp.toLp 2 ![q.1, q.2] : Plane)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> fun_prop)
  have hφx : Continuous (fun q : ℝ × ℝ => phi6_dx d (WithLp.toLp 2 ![q.1, q.2])) := hφx_p.comp htoLp
  have hφy : Continuous (fun q : ℝ × ℝ => phi6_dy d (WithLp.toLp 2 ![q.1, q.2])) := hφy_p.comp htoLp
  have hlin : ∀ {f g : ℝ × ℝ → ℝ}, Continuous f → Continuous g →
      Continuous (fun q => lin2 (f q) (g q)) := fun hf hg => by
    unfold lin2; exact (hf.smul continuous_const).add (hg.smul continuous_const)
  have hprod : ∀ {f g : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ)},
      Continuous f → Continuous g → Continuous (fun q => (f q).prod (g q)) := fun hf hg =>
    (ContinuousLinearMap.prodL (𝕜 := ℝ) (S := ℝ) (E := ℝ × ℝ) (F := ℝ) (G := ℝ)).continuous.comp
      (hf.prodMk hg)
  have hdC : ∀ c0 : ℝ × ℝ, Continuous (fun q : ℝ × ℝ => dCubicFieldAt c0 (Rc c) q) := fun c0 => by
    unfold dCubicFieldAt
    exact hprod (hlin (by unfold energyAt; fun_prop) (by fun_prop))
      (hlin (by fun_prop) (by unfold energyAt; fun_prop))
  have hdH : Continuous (dDeltaH (toP c) (Rc c)) := by
    unfold dDeltaH
    have hcomp : Continuous (fun q : ℝ × ℝ =>
        rot45CLM.comp ((dCubicFieldAt (rot45 (toP c)) (Rc c) (rot45 q)).comp rot45CLM)) := by
      have h1 : Continuous (fun q : ℝ × ℝ => dCubicFieldAt (rot45 (toP c)) (Rc c) (rot45 q)) :=
        (hdC (rot45 (toP c))).comp (by unfold rot45; fun_prop)
      have h2 := (ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ)).flip rot45CLM |>.continuous.comp h1
      exact (ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) rot45CLM).continuous.comp h2
    exact hcomp.sub (hdC (toP c))
  have h45 := continuous_cubicFieldAt45 (toP c) (Rc c)
  have hc0 := continuous_cubicFieldAt (toP c) (Rc c)
  have hh1 : Continuous (fun q : ℝ × ℝ => (cubicFieldAt45 (toP c) (Rc c) q).1 - (cubicFieldAt (toP c) (Rc c) q).1) :=
    (continuous_fst.comp h45).sub (continuous_fst.comp hc0)
  have hh2 : Continuous (fun q : ℝ × ℝ => (cubicFieldAt45 (toP c) (Rc c) q).2 - (cubicFieldAt (toP c) (Rc c) q).2) :=
    (continuous_snd.comp h45).sub (continuous_snd.comp hc0)
  have hds : Continuous (fun q : ℝ × ℝ =>
      (6 : ℝ)⁻¹ • lin2 (phi6_dx d (WithLp.toLp 2 ![q.1, q.2])) (phi6_dy d (WithLp.toLp 2 ![q.1, q.2]))) :=
    (hlin hφx hφy).const_smul (6 : ℝ)⁻¹
  have hs : Continuous (fun q : ℝ × ℝ => phi6_prod d q / 6) := hφ.div_const 6
  have hf1 : Continuous (fun q : ℝ × ℝ => (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (dDeltaH (toP c) (Rc c) q)) :=
    (ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × ℝ) ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ)).continuous.comp hdH
  have hf2 : Continuous (fun q : ℝ × ℝ => (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (dDeltaH (toP c) (Rc c) q)) :=
    (ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × ℝ) ℝ (ContinuousLinearMap.snd ℝ ℝ ℝ)).continuous.comp hdH
  exact hprod ((hh1.smul hds).add (hs.smul hf1)) ((hh2.smul hds).add (hs.smul hf2))

private lemma dist_site_le_one_of_voronoi {ι : Type u} (p : ι → Plane)
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {c s : Plane} (h : c ∈ voronoiCell (sites p) s) : dist c s ≤ 1 := by
  obtain ⟨i, hi⟩ := hcov c
  have h1 : dist c s ≤ dist c (p i) := h (p i) ⟨i, rfl⟩
  have h2 : dist c (p i) ≤ 1 := by simpa [Metric.mem_closedBall] using hi
  exact h1.trans h2

/-- **45°-rotated Global Combined Divergence Identity** for `(T₆, divA₆, φ₆)`.
Replaces `cubicFieldAt` with `cubicFieldAt45` on both sides while preserving the exact same
identity, since `div(cubicFieldAt45 - cubicFieldAt) = 0` everywhere. -/
theorem real_global_combined_identity_12_20_6_rot45 {ι : Type u} (p : ι → Plane)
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
          ((cubicFieldAt45 (toP c) (Rc c) (toP z)).1 * phi6_dx d z +
           (cubicFieldAt45 (toP c) (Rc c) (toP z)).2 * phi6_dy d z) / 6) ∂volume =
      ∑ e ∈ E, e.a * ∫ t in (0 : ℝ)..1,
        (e.ell * (T6_sym d (γ e t)).quad (toP e.normal) -
          (phi6_prod d (γ e t) / 6) *
            (((cubicFieldAt45 (toP e.cPlus) (Rc e.cPlus) (γ e t)).1 -
                (cubicFieldAt45 (toP e.cMinus) (Rc e.cMinus) (γ e t)).1) * (toP e.tau).1 +
             ((cubicFieldAt45 (toP e.cPlus) (Rc e.cPlus) (γ e t)).2 -
                (cubicFieldAt45 (toP e.cMinus) (Rc e.cMinus) (γ e t)).2) * (toP e.tau).2)) := by
  intro z₀ R V E γ
  have hR : 0 ≤ R := by dsimp only [R]; linarith
  have hbase := real_global_combined_identity_12_20_6 p hlf hcov hd Rc hRc W hW_pos hW
  have hsupp : ∀ c : Plane, c ∉ Metric.closedBall z₀ (R + 1) →
      ∀ e : VoronoiEdge (sites p), (e.cMinus = c ∨ e.cPlus = c) →
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          deltaG d Rc c (γ e t) = 0 ∧
          deltaG d Rc e.cMinus (γ e t) = 0 ∧
          deltaG d Rc e.cPlus (γ e t) = 0 := by
    intro c hc_out e he_inc t ht
    have hzero_φ : phi6_prod d (γ e t) = 0 := by
      have hdist_c : R + 1 < dist c z₀ := lt_of_not_ge (by simpa [Metric.mem_closedBall] using hc_out)
      have hc_p_le : dist c e.pSite ≤ 1 := by
        rcases he_inc with rfl | rfl
        · exact dist_site_le_one_of_voronoi p hcov e.cMinus_mem_voronoiCell_p
        · exact dist_site_le_one_of_voronoi p hcov e.cPlus_mem_voronoiCell_p
      have hc_q_le : dist c e.qSite ≤ 1 := by
        rcases he_inc with rfl | rfl
        · exact dist_site_le_one_of_voronoi p hcov e.cMinus_mem_voronoiCell_q
        · exact dist_site_le_one_of_voronoi p hcov e.cPlus_mem_voronoiCell_q
      let z_pt : Plane := e.pSite + t • (e.qSite - e.pSite)
      have hdist_cz : dist c z_pt ≤ 1 := by
        have hmem : z_pt ∈ Metric.closedBall c 1 :=
          (convex_closedBall c 1).segment_subset
            (by simpa [Metric.mem_closedBall, dist_comm] using hc_p_le)
            (by simpa [Metric.mem_closedBall, dist_comm] using hc_q_le)
            ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, by ext i; simp [z_pt]; ring⟩
        simpa [Metric.mem_closedBall, dist_comm] using hmem
      have hz_gt : R < dist z_pt z₀ := by
        have htri := dist_triangle c z_pt z₀; linarith
      have hout : z_pt 0 < -3 ∨ d + 3 < z_pt 0 ∨ w6 d (z_pt 0) < |z_pt 1| := by
        by_contra h; push Not at h
        have hsq : dist z_pt z₀ ^ 2 = (z_pt 0 - d / 2) ^ 2 + (z_pt 1) ^ 2 := by
          rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
          simp [Real.dist_eq, z₀]
        have hx : |z_pt 0 - d / 2| ≤ d / 2 + 4 := by
          rw [abs_le]; constructor <;> linarith [h.1, h.2.1]
        have hy : |z_pt 1| ≤ W := h.2.2.trans (hW (z_pt 0))
        have hle : dist z_pt z₀ ≤ d / 2 + 4 + W := by
          have h1 : (z_pt 0 - d / 2) ^ 2 ≤ (d / 2 + 4) ^ 2 := by
            have := abs_le.mp hx; nlinarith
          have h2 : (z_pt 1) ^ 2 ≤ W ^ 2 := by
            have := abs_le.mp hy; nlinarith
          nlinarith [dist_nonneg (x := z_pt) (y := z₀), hW_pos]
        dsimp only [R] at hz_gt; linarith
      have hγ_eq : γ e t = toP z_pt := by
        simp only [γ, z_pt, toP_add, toP_sub, toP_smul]
      rw [hγ_eq]
      exact (fields6_zero_outside hd (toP z_pt) (by
        rcases hout with h1 | h2 | h3
        · exact Or.inl (Or.inl h1.le)
        · exact Or.inl (Or.inr h2.le)
        · exact Or.inr h3.le)).2.2
    refine ⟨?_, ?_, ?_⟩ <;> simp [deltaG, hzero_φ]
  have hdiff_id :
      ∑ c ∈ V, ∫ z in realDualPolygon p hlf hcov c, divOf (dDeltaG d Rc c) (toP z) ∂volume =
        ∑ e ∈ E, e.a * ∫ t in (0 : ℝ)..1,
          (-(phi6_prod d (γ e t) / 6) *
            (((cubicFieldAt45 (toP e.cPlus) (Rc e.cPlus) (γ e t)).1 -
                (cubicFieldAt (toP e.cPlus) (Rc e.cPlus) (γ e t)).1 -
                ((cubicFieldAt45 (toP e.cMinus) (Rc e.cMinus) (γ e t)).1 -
                 (cubicFieldAt (toP e.cMinus) (Rc e.cMinus) (γ e t)).1)) * (toP e.tau).1 +
             ((cubicFieldAt45 (toP e.cPlus) (Rc e.cPlus) (γ e t)).2 -
                (cubicFieldAt (toP e.cPlus) (Rc e.cPlus) (γ e t)).2 -
                ((cubicFieldAt45 (toP e.cMinus) (Rc e.cMinus) (γ e t)).2 -
                 (cubicFieldAt (toP e.cMinus) (Rc e.cMinus) (γ e t)).2)) * (toP e.tau).2)) := by
    have hcell : ∀ c ∈ V,
        ∫ z in realDualPolygon p hlf hcov c, divOf (dDeltaG d Rc c) (toP z) ∂volume =
          ∑ e ∈ incidentEdges p hlf hcov c,
            edgeFlux (deltaG d Rc c) (toP (outRight c e)) (toP (outLeft c e)) :=
      fun c hc => realDualPolygon_divergence_eq_boundary_flux p hlf hcov
        (realVerticesInBall_isRealVertex p hlf hcov (by linarith) hc)
        (deltaG d Rc c) (dDeltaG d Rc c)
        (fun w _ => hasFDerivAt_deltaG hd Rc c w)
        (continuous_dDeltaG hd Rc c).continuousOn
    rw [Finset.sum_congr rfl hcell, global_edge_flux_pairing p hlf hcov z₀ R hR (deltaG d Rc) hsupp]
    apply Finset.sum_congr rfl
    intro e _
    have ⟨hn0, hn1⟩ := e_q_sub_p_coords e
    have hcont_G : ∀ c : Plane, Continuous (deltaG d Rc c) :=
      fun c => Differentiable.continuous fun w => (hasFDerivAt_deltaG hd Rc c w).differentiableAt
    have hInt : ∀ c : Plane,
        IntervalIntegrable (fun t =>
          (deltaG d Rc c (γ e t)).1 * ((toP e.qSite).2 - (toP e.pSite).2) -
          (deltaG d Rc c (γ e t)).2 * ((toP e.qSite).1 - (toP e.pSite).1)) volume 0 1 := by
      intro c
      have hc_t : Continuous (fun t : ℝ => deltaG d Rc c (γ e t)) :=
        (hcont_G c).comp (by unfold γ; fun_prop)
      exact ((continuous_fst.comp hc_t).mul continuous_const |>.sub
        ((continuous_snd.comp hc_t).mul continuous_const)).intervalIntegrable 0 1
    have hrev : edgeFlux (deltaG d Rc e.cPlus) (toP e.qSite) (toP e.pSite) =
        -edgeFlux (deltaG d Rc e.cPlus) (toP e.pSite) (toP e.qSite) := by
      unfold edgeFlux
      have h1 : ∀ t : ℝ, toP e.qSite + t • (toP e.pSite - toP e.qSite) = γ e (1 - t) := by
        intro t; ext <;> (simp only [γ, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul]; ring)
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun s => (deltaG d Rc e.cPlus (γ e s)).1 * ((toP e.qSite).2 - (toP e.pSite).2) -
          (deltaG d Rc e.cPlus (γ e s)).2 * ((toP e.qSite).1 - (toP e.pSite).1)) (1 : ℝ) (a := 0) (b := 1)
      have h2 : ∫ t in (0 : ℝ)..1,
            ((deltaG d Rc e.cPlus (γ e (1 - t))).1 * ((toP e.pSite).2 - (toP e.qSite).2) -
             (deltaG d Rc e.cPlus (γ e (1 - t))).2 * ((toP e.pSite).1 - (toP e.qSite).1)) =
          -(∫ t in (0 : ℝ)..1,
            ((deltaG d Rc e.cPlus (γ e (1 - t))).1 * ((toP e.qSite).2 - (toP e.pSite).2) -
             (deltaG d Rc e.cPlus (γ e (1 - t))).2 * ((toP e.qSite).1 - (toP e.pSite).1))) := by
        rw [← intervalIntegral.integral_neg]; congr 1; funext t; ring
      simp_rw [h1]; rw [h2]; simp only [sub_zero, sub_self] at hsub; rw [hsub]
    rw [hrev]; unfold edgeFlux
    rw [← sub_eq_add_neg, ← intervalIntegral.integral_sub (hInt e.cMinus) (hInt e.cPlus),
      ← intervalIntegral.integral_const_mul]
    congr 1; funext t
    change (deltaG d Rc e.cMinus (γ e t)).1 * (e.qSite 1 - e.pSite 1) -
        (deltaG d Rc e.cMinus (γ e t)).2 * (e.qSite 0 - e.pSite 0) -
        ((deltaG d Rc e.cPlus (γ e t)).1 * (e.qSite 1 - e.pSite 1) -
         (deltaG d Rc e.cPlus (γ e t)).2 * (e.qSite 0 - e.pSite 0)) = _
    rw [hn0, hn1]
    have ht0 : (toP e.tau).1 = e.tau 0 := rfl
    have ht1 : (toP e.tau).2 = e.tau 1 := rfl
    rw [ht0, ht1]; dsimp only [deltaG]; ring
  have hLHS :
      (∑ c ∈ V, ∫ z in realDualPolygon p hlf hcov c,
        ((T6_sym d (toP z)).trace + ((Rc c) ^ 2 - 1) / 3 * phi6_prod d (toP z) +
          ((cubicFieldAt (toP c) (Rc c) (toP z)).1 * phi6_dx d z +
           (cubicFieldAt (toP c) (Rc c) (toP z)).2 * phi6_dy d z) / 6) ∂volume) +
      (∑ c ∈ V, ∫ z in realDualPolygon p hlf hcov c, divOf (dDeltaG d Rc c) (toP z) ∂volume) =
      ∑ c ∈ V, ∫ z in realDualPolygon p hlf hcov c,
        ((T6_sym d (toP z)).trace + ((Rc c) ^ 2 - 1) / 3 * phi6_prod d (toP z) +
          ((cubicFieldAt45 (toP c) (Rc c) (toP z)).1 * phi6_dx d z +
           (cubicFieldAt45 (toP c) (Rc c) (toP z)).2 * phi6_dy d z) / 6) ∂volume := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro c _
    have hcomp : IsCompact (realDualPolygon p hlf hcov c) :=
      (nearestSites p hlf hcov c).finite_toSet.isCompact_convexHull ℝ
    have htoP_cont : Continuous (toP : Plane → ℝ × ℝ) :=
      (continuous_apply 0 |>.comp (PiLp.continuous_ofLp 2 _)).prodMk
        (continuous_apply 1 |>.comp (PiLp.continuous_ofLp 2 _))
    have ⟨hφx_c, hφy_c⟩ := continuous_phi6_grad hd
    have hInt1 : IntegrableOn (fun z =>
        (T6_sym d (toP z)).trace + ((Rc c) ^ 2 - 1) / 3 * phi6_prod d (toP z) +
          ((cubicFieldAt (toP c) (Rc c) (toP z)).1 * phi6_dx d z +
           (cubicFieldAt (toP c) (Rc c) (toP z)).2 * phi6_dy d z) / 6)
        (realDualPolygon p hlf hcov c) volume := by
      have htr : Continuous (fun z => (T6_sym d (toP z)).trace) :=
        (continuous_trace_T6_sym hd).comp htoP_cont
      have hφ : Continuous (fun z => phi6_prod d (toP z)) :=
        (Differentiable.continuous fun w => (hasFDerivAt_phi6_prod hd w).differentiableAt).comp htoP_cont
      have hHc := (continuous_cubicFieldAt (toP c) (Rc c)).comp htoP_cont
      exact (((htr.add (hφ.const_mul _)).add
        ((((continuous_fst.comp hHc).mul hφx_c).add
          ((continuous_snd.comp hHc).mul hφy_c)).div_const 6)).continuousOn).integrableOn_compact hcomp
    have hInt2 : IntegrableOn (fun z => divOf (dDeltaG d Rc c) (toP z))
        (realDualPolygon p hlf hcov c) volume := by
      have hd_c := (continuous_dDeltaG hd Rc c).comp htoP_cont
      have h1 := continuous_fst.comp
        ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) (1, 0)).continuous.comp hd_c)
      have h2 := continuous_snd.comp
        ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) (0, 1)).continuous.comp hd_c)
      exact (h1.add h2).continuousOn.integrableOn_compact hcomp
    rw [← integral_add hInt1 hInt2]
    congr 1; funext z
    rw [divOf_dDeltaG]
    have hzp : (WithLp.toLp 2 ![(toP z).1, (toP z).2] : Plane) = z := by
      ext i; fin_cases i <;> rfl
    rw [hzp]; ring
  have hRHS :
      (∑ e ∈ E, e.a * ∫ t in (0 : ℝ)..1,
        (e.ell * (T6_sym d (γ e t)).quad (toP e.normal) -
          (phi6_prod d (γ e t) / 6) *
            (((cubicFieldAt (toP e.cPlus) (Rc e.cPlus) (γ e t)).1 -
                (cubicFieldAt (toP e.cMinus) (Rc e.cMinus) (γ e t)).1) * (toP e.tau).1 +
             ((cubicFieldAt (toP e.cPlus) (Rc e.cPlus) (γ e t)).2 -
                (cubicFieldAt (toP e.cMinus) (Rc e.cMinus) (γ e t)).2) * (toP e.tau).2))) +
      (∑ e ∈ E, e.a * ∫ t in (0 : ℝ)..1,
        (-(phi6_prod d (γ e t) / 6) *
          (((cubicFieldAt45 (toP e.cPlus) (Rc e.cPlus) (γ e t)).1 -
              (cubicFieldAt (toP e.cPlus) (Rc e.cPlus) (γ e t)).1 -
              ((cubicFieldAt45 (toP e.cMinus) (Rc e.cMinus) (γ e t)).1 -
               (cubicFieldAt (toP e.cMinus) (Rc e.cMinus) (γ e t)).1)) * (toP e.tau).1 +
           ((cubicFieldAt45 (toP e.cPlus) (Rc e.cPlus) (γ e t)).2 -
              (cubicFieldAt (toP e.cPlus) (Rc e.cPlus) (γ e t)).2 -
              ((cubicFieldAt45 (toP e.cMinus) (Rc e.cMinus) (γ e t)).2 -
               (cubicFieldAt (toP e.cMinus) (Rc e.cMinus) (γ e t)).2)) * (toP e.tau).2))) =
      ∑ e ∈ E, e.a * ∫ t in (0 : ℝ)..1,
        (e.ell * (T6_sym d (γ e t)).quad (toP e.normal) -
          (phi6_prod d (γ e t) / 6) *
            (((cubicFieldAt45 (toP e.cPlus) (Rc e.cPlus) (γ e t)).1 -
                (cubicFieldAt45 (toP e.cMinus) (Rc e.cMinus) (γ e t)).1) * (toP e.tau).1 +
             ((cubicFieldAt45 (toP e.cPlus) (Rc e.cPlus) (γ e t)).2 -
                (cubicFieldAt45 (toP e.cMinus) (Rc e.cMinus) (γ e t)).2) * (toP e.tau).2)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro e _
    rw [← mul_add]; congr 1
    have hγ_c : Continuous (γ e) := by unfold γ; fun_prop
    have hφ_c : Continuous (phi6_prod d) :=
      Differentiable.continuous fun w => (hasFDerivAt_phi6_prod hd w).differentiableAt
    have hφt := hφ_c.comp hγ_c
    have hHp := (continuous_cubicFieldAt (toP e.cPlus) (Rc e.cPlus)).comp hγ_c
    have hHm := (continuous_cubicFieldAt (toP e.cMinus) (Rc e.cMinus)).comp hγ_c
    have hHp45 := (continuous_cubicFieldAt45 (toP e.cPlus) (Rc e.cPlus)).comp hγ_c
    have hHm45 := (continuous_cubicFieldAt45 (toP e.cMinus) (Rc e.cMinus)).comp hγ_c
    have hI1 : IntervalIntegrable (fun t =>
        e.ell * (T6_sym d (γ e t)).quad (toP e.normal) -
          (phi6_prod d (γ e t) / 6) *
            (((cubicFieldAt (toP e.cPlus) (Rc e.cPlus) (γ e t)).1 -
                (cubicFieldAt (toP e.cMinus) (Rc e.cMinus) (γ e t)).1) * (toP e.tau).1 +
             ((cubicFieldAt (toP e.cPlus) (Rc e.cPlus) (γ e t)).2 -
                (cubicFieldAt (toP e.cMinus) (Rc e.cMinus) (γ e t)).2) * (toP e.tau).2)) volume 0 1 := by
      have ⟨hg, hg', hg'', _, hχ, _, _, _, hw, hw', _, _⟩ := continuous_profile6_parts hd
      have hw_ne : ∀ q : ℝ × ℝ, w6 d q.1 ≠ 0 := fun _ => (w6_pos (by linarith : 0 < d)).ne'
      have hTxx : Continuous (fun t => (T6_sym d (γ e t)).xx) :=
        (by unfold T6_sym T6_xx; fun_prop (disch := intro q; exact hw_ne q) : Continuous fun q => (T6_sym d q).xx).comp hγ_c
      have hTxy : Continuous (fun t => (T6_sym d (γ e t)).xy) :=
        (by unfold T6_sym T6_xy; fun_prop (disch := intro q; exact hw_ne q) : Continuous fun q => (T6_sym d q).xy).comp hγ_c
      have hTyy : Continuous (fun t => (T6_sym d (γ e t)).yy) :=
        (by unfold T6_sym T6_yy; fun_prop (disch := intro q; exact hw_ne q) : Continuous fun q => (T6_sym d q).yy).comp hγ_c
      have hq : Continuous (fun t => (T6_sym d (γ e t)).quad (toP e.normal)) := by
        change Continuous fun t =>
          (T6_sym d (γ e t)).xx * (toP e.normal).1 ^ 2 +
            2 * (T6_sym d (γ e t)).xy * (toP e.normal).1 * (toP e.normal).2 +
            (T6_sym d (γ e t)).yy * (toP e.normal).2 ^ 2
        exact ((hTxx.mul continuous_const).add ((hTxy.const_mul 2).mul continuous_const |>.mul continuous_const)).add
          (hTyy.mul continuous_const)
      exact ((hq.const_mul e.ell).sub ((hφt.div_const 6).mul
        ((((continuous_fst.comp hHp).sub (continuous_fst.comp hHm)).mul continuous_const).add
         (((continuous_snd.comp hHp).sub (continuous_snd.comp hHm)).mul continuous_const)))).intervalIntegrable 0 1
    have hI2 : IntervalIntegrable (fun t =>
        -(phi6_prod d (γ e t) / 6) *
          (((cubicFieldAt45 (toP e.cPlus) (Rc e.cPlus) (γ e t)).1 -
              (cubicFieldAt (toP e.cPlus) (Rc e.cPlus) (γ e t)).1 -
              ((cubicFieldAt45 (toP e.cMinus) (Rc e.cMinus) (γ e t)).1 -
               (cubicFieldAt (toP e.cMinus) (Rc e.cMinus) (γ e t)).1)) * (toP e.tau).1 +
           ((cubicFieldAt45 (toP e.cPlus) (Rc e.cPlus) (γ e t)).2 -
              (cubicFieldAt (toP e.cPlus) (Rc e.cPlus) (γ e t)).2 -
              ((cubicFieldAt45 (toP e.cMinus) (Rc e.cMinus) (γ e t)).2 -
               (cubicFieldAt (toP e.cMinus) (Rc e.cMinus) (γ e t)).2)) * (toP e.tau).2)) volume 0 1 := by
      exact ((hφt.div_const 6).neg.mul
        (((((continuous_fst.comp hHp45).sub (continuous_fst.comp hHp)).sub
           ((continuous_fst.comp hHm45).sub (continuous_fst.comp hHm))).mul continuous_const).add
         ((((continuous_snd.comp hHp45).sub (continuous_snd.comp hHp)).sub
           ((continuous_snd.comp hHm45).sub (continuous_snd.comp hHm))).mul continuous_const))).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_add hI1 hI2]
    congr 1; funext t; ring
  rw [← hLHS, hbase, hdiff_id, hRHS]

/-! ## Section 3: 45°-Rotated `H45_c · ∇φ₆` Error Bound -/

/-- **Global `H45_c · ∇φ₆` error bound over any finite set of real vertices**:
`|∑ c ∈ V, ∫_{P_c} (H45_c · ∇φ₆) / 6| ≤ 81760000000`. -/
theorem abs_sum_cubicField45_grad_phi6_le {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {d : ℝ} (hd : 100 < d)
    (V : Finset Plane) (hV : ∀ c ∈ V, IsRealVertex p hlf hcov c) :
    |∑ c ∈ V, ∫ z in realDualPolygon p hlf hcov c,
        ((cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).1 * phi6_dx d z +
         (cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).2 * phi6_dy d z) / 6 ∂volume| ≤
      81760000000 := by
  have hd_pos : 0 < d := by linarith
  let C_g : ℝ := 5110000000 / 2
  have hpoint : ∀ c ∈ V, ∀ z ∈ realDualPolygon p hlf hcov c,
      |((cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).1 * phi6_dx d z +
        (cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).2 * phi6_dy d z) / 6| ≤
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
    have hH := norm_cubicFieldAt45_le_three (toP c) (nearestDist p hlf hcov c) (toP z)
      (nearestDist_nonneg p hlf hcov c) (nearestDist_le_one p hlf hcov c) hsq
    have hgrad := norm_grad_phi6_le hd z
    have hcs :
        |(cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).1 * phi6_dx d z +
         (cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).2 * phi6_dy d z| ≤
          Real.sqrt ((cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).1 ^ 2 +
            (cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).2 ^ 2) *
          Real.sqrt ((phi6_dx d z) ^ 2 + (phi6_dy d z) ^ 2) := by
      set a1 := (cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).1
      set a2 := (cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).2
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
      |((cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).1 * phi6_dx d z +
        (cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).2 * phi6_dy d z) / 6| ≤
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
  have htoP_cont : Continuous (toP : Plane → ℝ × ℝ) :=
    (continuous_apply 0 |>.comp (PiLp.continuous_ofLp 2 _)).prodMk
      (continuous_apply 1 |>.comp (PiLp.continuous_ofLp 2 _))
  have hsum_le : |∑ c ∈ V, ∫ z in realDualPolygon p hlf hcov c,
        ((cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).1 * phi6_dx d z +
         (cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).2 * phi6_dy d z) / 6 ∂volume| ≤
      ∫ q : ℝ × ℝ, g_strip q ∂volume := by
    calc _ ≤ ∑ c ∈ V, |∫ z in realDualPolygon p hlf hcov c,
            ((cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).1 * phi6_dx d z +
             (cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).2 * phi6_dy d z) / 6 ∂volume| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c ∈ V, ∫ z in realDualPolygon p hlf hcov c,
            |((cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).1 * phi6_dx d z +
              (cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).2 * phi6_dy d z) / 6| ∂volume :=
          Finset.sum_le_sum fun c _ => MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∑ c ∈ V, ∫ z in realDualPolygon p hlf hcov c, g_strip (toP z) ∂volume := by
          refine Finset.sum_le_sum fun c hc => ?_
          have hcl : IsClosed (realDualPolygon p hlf hcov c) :=
            ((nearestSites p hlf hcov c).finite_toSet.isCompact_convexHull ℝ).isClosed
          have hHc := (continuous_cubicFieldAt45 (toP c) (nearestDist p hlf hcov c)).comp htoP_cont
          have hcont_f : Continuous (fun z : Plane =>
              |((cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).1 * phi6_dx d z +
                (cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).2 * phi6_dy d z) / 6|) :=
            ((((continuous_fst.comp hHc).mul hcont_φx).add
              ((continuous_snd.comp hHc).mul hcont_φy)).div_const 6).abs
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
          ((cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).1 * phi6_dx d z +
           (cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).2 * phi6_dy d z) / 6 ∂volume|
      ≤ 2 * C_g * ∫ x in (-3 : ℝ)..(d + 3), (rx d x) ^ (-(6 : ℝ) / 5) := hsum_le.trans hfub
    _ ≤ 2 * C_g * 16 := by
        have := integral_rx_m65_le_16 hd
        dsimp only [C_g]; linarith
    _ = 81760000000 := by dsimp only [C_g]; norm_num

/-! ## Section 4: Edge Cubic Jump Bound `I_jump` -/

private lemma e_a_le_two {ι : Type u} (p : ι → Plane)
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (e : VoronoiEdge (sites p)) : e.a ≤ 2 := by
  have hp := dist_site_le_one_of_voronoi p hcov e.cMinus_mem_voronoiCell_p
  have hq := dist_site_le_one_of_voronoi p hcov e.cMinus_mem_voronoiCell_q
  calc e.a = dist e.pSite e.qSite := rfl
    _ ≤ dist e.pSite e.cMinus + dist e.cMinus e.qSite := dist_triangle _ _ _
    _ = dist e.cMinus e.pSite + dist e.cMinus e.qSite := by rw [dist_comm]
    _ ≤ 1 + 1 := add_le_add hp hq
    _ = 2 := by norm_num

private lemma e_ell_le_two {ι : Type u} (p : ι → Plane)
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (e : VoronoiEdge (sites p)) : e.ell ≤ 2 := by
  have hm := dist_site_le_one_of_voronoi p hcov e.cMinus_mem_voronoiCell_p
  have hp := dist_site_le_one_of_voronoi p hcov e.cPlus_mem_voronoiCell_p
  calc e.ell = dist e.cMinus e.cPlus := rfl
    _ ≤ dist e.cMinus e.pSite + dist e.pSite e.cPlus := dist_triangle _ _ _
    _ = dist e.cMinus e.pSite + dist e.cPlus e.pSite := by rw [dist_comm e.pSite e.cPlus]
    _ ≤ 1 + 1 := add_le_add hm hp
    _ = 2 := by norm_num

private lemma a_ell_theta_sq_le_segS {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {x₀ : Plane} (hx₀ : twice p x₀) (e : VoronoiEdge (sites p)) :
    e.a * e.ell * theta e ^ 2 ≤ segS (uReal p x₀) e 0 e.ell := by
  rw [segS_eq_mul _ e e.ell_pos.le]
  have hdu := (abs_le.mp (abs_deltaU_uReal_le hlf hcov hx₀ e le_rfl e.ell_pos.le le_rfl)).2
  have hinner : e.ell * theta e ^ 2 ≤ (1 + theta e ^ 2) * (e.ell - 0) - deltaU (uReal p x₀) e 0 e.ell := by
    linarith
  calc e.a * e.ell * theta e ^ 2 = e.a * (e.ell * theta e ^ 2) := by ring
    _ ≤ e.a * ((1 + theta e ^ 2) * (e.ell - 0) - deltaU (uReal p x₀) e 0 e.ell) :=
        mul_le_mul_of_nonneg_left hinner e.a_pos.le

private lemma sum_a_ell_theta_le_macroD' {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {x₀ : Plane} (hx₀ : twice p x₀) (z : Plane) :
    ∑ e ∈ ballEdges p hlf hcov z 30 (by norm_num), e.a * e.ell * theta e ≤
      Real.sqrt 8448 * (25344 : ℝ) ^ ((1 : ℝ) / 4) *
        (macroD' p hlf hcov (uReal p x₀) z) ^ ((1 : ℝ) / 4) := by
  set E30 := ballEdges p hlf hcov z 30 (by norm_num)
  set D := macroD' p hlf hcov (uReal p x₀) z
  have hD_nn : 0 ≤ D := macroD'_nonneg p hlf hcov hx₀ z
  have hD_le : D ≤ 25344 := macroD'_le_const p hlf hcov hx₀ z
  have hcs :
      (∑ e ∈ E30, e.a * e.ell * theta e) ^ 2 ≤
        (∑ e ∈ E30, e.a * e.ell) * (∑ e ∈ E30, e.a * e.ell * theta e ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq E30
      (fun e => Real.sqrt (e.a * e.ell))
      (fun e => Real.sqrt (e.a * e.ell) * theta e)
    have hL : ∀ e ∈ E30, Real.sqrt (e.a * e.ell) * (Real.sqrt (e.a * e.ell) * theta e) =
        e.a * e.ell * theta e := fun e _ => by
      have hae : 0 ≤ e.a * e.ell := mul_nonneg e.a_pos.le e.ell_pos.le
      calc Real.sqrt (e.a * e.ell) * (Real.sqrt (e.a * e.ell) * theta e)
          = (Real.sqrt (e.a * e.ell) * Real.sqrt (e.a * e.ell)) * theta e := by ring
        _ = e.a * e.ell * theta e := by rw [Real.mul_self_sqrt hae]
    have hR1 : ∀ e ∈ E30, (Real.sqrt (e.a * e.ell)) ^ 2 = e.a * e.ell := fun e _ =>
      Real.sq_sqrt (mul_nonneg e.a_pos.le e.ell_pos.le)
    have hR2 : ∀ e ∈ E30, (Real.sqrt (e.a * e.ell) * theta e) ^ 2 = e.a * e.ell * theta e ^ 2 :=
      fun e _ => by rw [mul_pow, Real.sq_sqrt (mul_nonneg e.a_pos.le e.ell_pos.le)]
    simpa only [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR1, Finset.sum_congr rfl hR2] using h
  have hM : ∑ e ∈ E30, e.a * e.ell ≤ 8448 := ballEdges30_mass_le p hlf hcov z
  have hS : ∑ e ∈ E30, e.a * e.ell * theta e ^ 2 ≤ D :=
    Finset.sum_le_sum fun e _ => a_ell_theta_sq_le_segS p hlf hcov hx₀ e
  have hsq : (∑ e ∈ E30, e.a * e.ell * theta e) ^ 2 ≤ 8448 * D :=
    hcs.trans (mul_le_mul hM hS
      (Finset.sum_nonneg fun e _ => mul_nonneg (mul_nonneg e.a_pos.le e.ell_pos.le) (sq_nonneg _))
      (by norm_num))
  have hsum_nn : 0 ≤ ∑ e ∈ E30, e.a * e.ell * theta e :=
    Finset.sum_nonneg fun e _ => mul_nonneg (mul_nonneg e.a_pos.le e.ell_pos.le) (theta_nonneg e)
  have hsqrt : ∑ e ∈ E30, e.a * e.ell * theta e ≤ Real.sqrt 8448 * Real.sqrt D := by
    calc ∑ e ∈ E30, e.a * e.ell * theta e
        = Real.sqrt ((∑ e ∈ E30, e.a * e.ell * theta e) ^ 2) := (Real.sqrt_sq hsum_nn).symm
      _ ≤ Real.sqrt (8448 * D) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt 8448 * Real.sqrt D := Real.sqrt_mul (by norm_num) D
  have hD_pow : Real.sqrt D ≤ (25344 : ℝ) ^ ((1 : ℝ) / 4) * D ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow]
    have hsplit : D ^ ((1 : ℝ) / 2) = D ^ ((1 : ℝ) / 4) * D ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add' hD_nn (by norm_num)]; norm_num
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hD_nn hD_le (by norm_num)) (Real.rpow_nonneg hD_nn _)
  calc ∑ e ∈ E30, e.a * e.ell * theta e
      ≤ Real.sqrt 8448 * Real.sqrt D := hsqrt
    _ ≤ Real.sqrt 8448 * ((25344 : ℝ) ^ ((1 : ℝ) / 4) * D ^ ((1 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left hD_pow (Real.sqrt_nonneg _)
    _ = Real.sqrt 8448 * (25344 : ℝ) ^ ((1 : ℝ) / 4) * D ^ ((1 : ℝ) / 4) := by ring

/-- Pointwise Lipschitz bound on `phi6_prod` along a dual segment `γ e`:
if `|γ e s 0 - k| ≤ 3` for all `s ∈ [0, 1]`, then
`|phi6_prod d (γ e t) - phi6_prod d (γ e (1/2))| ≤ 5110000000 * 4^(8/5) * (rx d k)^(-8/5) * e.a`. -/
private lemma abs_phi6_sub_mid_le {d : ℝ} (hd : 100 < d) {S : Set Plane} (e : VoronoiEdge S)
    {k : ℝ} (hdist_x : ∀ s ∈ Set.Icc (0 : ℝ) 1, |(e.pSite + s • (e.qSite - e.pSite)) 0 - k| ≤ 3)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |phi6_prod d (toP e.pSite + t • (toP e.qSite - toP e.pSite)) -
     phi6_prod d (toP e.pSite + (1 / 2 : ℝ) • (toP e.qSite - toP e.pSite))| ≤
      5110000000 * (4 : ℝ) ^ ((8 : ℝ) / 5) * (rx d k) ^ (-(8 : ℝ) / 5) * e.a := by
  let f : ℝ → ℝ := fun s => phi6_prod d (toP e.pSite + s • (toP e.qSite - toP e.pSite))
  let f' : ℝ → ℝ := fun s =>
    let z := e.pSite + s • (e.qSite - e.pSite)
    phi6_dx d z * (e.qSite 0 - e.pSite 0) + phi6_dy d z * (e.qSite 1 - e.pSite 1)
  have hf_deriv : ∀ s : ℝ, HasDerivAt f (f' s) s := by
    intro s
    let γs : ℝ × ℝ := toP e.pSite + s • (toP e.qSite - toP e.pSite)
    have hγ : HasDerivAt (fun u : ℝ => toP e.pSite + u • (toP e.qSite - toP e.pSite))
        (toP e.qSite - toP e.pSite) s := by
      simpa using (hasDerivAt_id s |>.smul_const (toP e.qSite - toP e.pSite)).const_add (toP e.pSite)
    have hφ := (hasFDerivAt_phi6_prod hd γs).comp_hasDerivAt s hγ
    have hzp : (WithLp.toLp 2 ![γs.1, γs.2] : Plane) = e.pSite + s • (e.qSite - e.pSite) := by
      ext i; fin_cases i <;> simp [γs, toP, TriangleDivergence.planeEquivProd]
    change HasDerivAt (phi6_prod d ∘ fun u : ℝ => toP e.pSite + u • (toP e.qSite - toP e.pSite))
      (phi6_dx d (e.pSite + s • (e.qSite - e.pSite)) * (e.qSite 0 - e.pSite 0) +
       phi6_dy d (e.pSite + s • (e.qSite - e.pSite)) * (e.qSite 1 - e.pSite 1)) s
    rw [← hzp]
    exact by simpa [lin2, toP, TriangleDivergence.planeEquivProd] using hφ
  have hf'_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖f' s‖ ≤ 5110000000 * (4 : ℝ) ^ ((8 : ℝ) / 5) * (rx d k) ^ (-(8 : ℝ) / 5) * e.a := by
    intro s hs
    rw [Real.norm_eq_abs]
    let z := e.pSite + s • (e.qSite - e.pSite)
    have hgrad := norm_grad_phi6_le hd z
    have hsq_qp : (e.qSite 0 - e.pSite 0) ^ 2 + (e.qSite 1 - e.pSite 1) ^ 2 = e.a ^ 2 := by
      have ⟨hn0, hn1⟩ := e_q_sub_p_coords e
      rw [hn0, hn1]
      have hu := e_tau_unit e
      nlinarith
    have hcs : |f' s| ≤ Real.sqrt (phi6_dx d z ^ 2 + phi6_dy d z ^ 2) * e.a := by
      have hsq_cs : (f' s) ^ 2 ≤ (phi6_dx d z ^ 2 + phi6_dy d z ^ 2) * e.a ^ 2 := by
        rw [← hsq_qp]; dsimp only [f']
        nlinarith [sq_nonneg (phi6_dx d z * (e.qSite 1 - e.pSite 1) -
          phi6_dy d z * (e.qSite 0 - e.pSite 0))]
      calc |f' s| = Real.sqrt ((f' s) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt ((phi6_dx d z ^ 2 + phi6_dy d z ^ 2) * e.a ^ 2) := Real.sqrt_le_sqrt hsq_cs
        _ = Real.sqrt (phi6_dx d z ^ 2 + phi6_dy d z ^ 2) * Real.sqrt (e.a ^ 2) :=
            Real.sqrt_mul (by positivity) _
        _ = Real.sqrt (phi6_dx d z ^ 2 + phi6_dy d z ^ 2) * e.a := by rw [Real.sqrt_sq e.a_pos.le]
    have hrx_ge1 : 1 ≤ rx d (z 0) := by
      unfold rx; linarith [le_min (le_max_right (z 0) 0) (le_max_right (d - z 0) 0)]
    have hrx_k_pos : 0 < rx d k := by
      unfold rx; linarith [le_min (le_max_right k 0) (le_max_right (d - k) 0)]
    have hrx_cmp : rx d k ≤ 4 * rx d (z 0) := by
      have hx := abs_le.mp (hdist_x s hs)
      have hdiff : rx d k ≤ rx d (z 0) + 3 := by
        unfold rx
        have h1 : min (max k 0) (max (d - k) 0) ≤ min (max (z 0) 0) (max (d - z 0) 0) + 3 := by
          rw [min_add]
          apply le_min
          · exact le_trans (min_le_left _ _) (max_le
              (by linarith [le_max_left (z 0) 0, hx.2])
              (by linarith [le_max_right (z 0) 0]))
          · exact le_trans (min_le_right _ _) (max_le
              (by linarith [le_max_left (d - z 0) 0, hx.1])
              (by linarith [le_max_right (d - z 0) 0]))
        linarith
      linarith
    have hrpow : (rx d (z 0)) ^ (-(8 : ℝ) / 5) ≤
        (4 : ℝ) ^ ((8 : ℝ) / 5) * (rx d k) ^ (-(8 : ℝ) / 5) := by
      have h1 : rx d k / 4 ≤ rx d (z 0) := by linarith
      have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num : -(8 : ℝ) / 5 ≤ 0)
      calc (rx d (z 0)) ^ (-(8 : ℝ) / 5)
          ≤ (rx d k / 4) ^ (-(8 : ℝ) / 5) := h2
        _ = (rx d k) ^ (-(8 : ℝ) / 5) / (4 : ℝ) ^ (-(8 : ℝ) / 5) :=
            Real.div_rpow hrx_k_pos.le (by norm_num) _
        _ = (4 : ℝ) ^ ((8 : ℝ) / 5) * (rx d k) ^ (-(8 : ℝ) / 5) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]; norm_num; ring
    have hgrad' : Real.sqrt (phi6_dx d z ^ 2 + phi6_dy d z ^ 2) ≤
        5110000000 * (4 : ℝ) ^ ((8 : ℝ) / 5) * (rx d k) ^ (-(8 : ℝ) / 5) := by
      calc _ ≤ 5110000000 * (rx d (z 0)) ^ (-(8 : ℝ) / 5) := hgrad
        _ ≤ 5110000000 * ((4 : ℝ) ^ ((8 : ℝ) / 5) * (rx d k) ^ (-(8 : ℝ) / 5)) :=
            mul_le_mul_of_nonneg_left hrpow (by norm_num)
        _ = _ := by ring
    exact hcs.trans (mul_le_mul_of_nonneg_right hgrad' e.a_pos.le)
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hf_deriv s).hasDerivWithinAt) hf'_bound
    (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by norm_num) ht
  have hdist_t : ‖t - (1 / 2 : ℝ)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [ht.1, ht.2]
  have hrx_k_pos : 0 < rx d k := by
    unfold rx; linarith [le_min (le_max_right k 0) (le_max_right (d - k) 0)]
  calc |f t - f (1 / 2)| = ‖f t - f (1 / 2)‖ := (Real.norm_eq_abs _).symm
    _ ≤ (5110000000 * (4 : ℝ) ^ ((8 : ℝ) / 5) * (rx d k) ^ (-(8 : ℝ) / 5) * e.a) * ‖t - 1 / 2‖ := hmvt
    _ ≤ (5110000000 * (4 : ℝ) ^ ((8 : ℝ) / 5) * (rx d k) ^ (-(8 : ℝ) / 5) * e.a) * 1 :=
        mul_le_mul_of_nonneg_left hdist_t (by positivity [e.a_pos])
    _ = _ := by ring

private lemma sq_dist_dualMid_le_one {ι : Type u} (p : ι → Plane)
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (e : VoronoiEdge (sites p)) {c : Plane}
    (hcp : c ∈ voronoiCell (sites p) e.pSite)
    (hcq : c ∈ voronoiCell (sites p) e.qSite) :
    (c 0 - dualMid e 0) ^ 2 + (c 1 - dualMid e 1) ^ 2 ≤ 1 := by
  have h1 := dist_site_le_one_of_voronoi p hcov hcp
  have h2 : dist c e.pSite = dist c e.qSite := by
    have ha := hcp e.qSite e.hqS
    have hb := hcq e.pSite e.hpS
    linarith
  have h1_sq : (c 0 - e.pSite 0) ^ 2 + (c 1 - e.pSite 1) ^ 2 ≤ 1 := by
    have hsq : dist c e.pSite ^ 2 ≤ 1 := by nlinarith [dist_nonneg (x := c) (y := e.pSite)]
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)] at hsq
    simpa [Real.dist_eq, sq_abs] using hsq
  have h2_sq : (c 0 - e.qSite 0) ^ 2 + (c 1 - e.qSite 1) ^ 2 =
      (c 0 - e.pSite 0) ^ 2 + (c 1 - e.pSite 1) ^ 2 := by
    have hsq : dist c e.qSite ^ 2 = dist c e.pSite ^ 2 := by rw [h2]
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two, Fin.sum_univ_two,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
    simpa [Real.dist_eq, sq_abs] using hsq
  have h0 : dualMid e 0 = (e.pSite 0 + e.qSite 0) / 2 := by simp [dualMid]; ring
  have h1' : dualMid e 1 = (e.pSite 1 + e.qSite 1) / 2 := by simp [dualMid]; ring
  rw [h0, h1']
  nlinarith [sq_nonneg ((e.qSite 0 - e.pSite 0) / 2), sq_nonneg ((e.qSite 1 - e.pSite 1) / 2)]

private lemma abs_dot_unit_le_one {a b u v : ℝ} (hab : a ^ 2 + b ^ 2 ≤ 1)
    (huv : u ^ 2 + v ^ 2 = 1) : |a * u + b * v| ≤ 1 := by
  have hcs : (a * u + b * v) ^ 2 ≤ (a ^ 2 + b ^ 2) * (u ^ 2 + v ^ 2) := by
    nlinarith [sq_nonneg (a * v - b * u)]
  rw [huv, mul_one] at hcs
  rw [abs_le]
  constructor <;> nlinarith

set_option maxHeartbeats 800000 in
/-- **Global edge cubic jump bound `I_jump`** over `E`:
absorbs the constant edge-jump contribution into `(1 / 128) * surplus` (using
`sum_cell_absorption_grid_le` with `c₁ := 1 / (4356 * 64)`) and bounds the variation part
by an explicit absolute constant via `abs_phi6_sub_mid_le` + `sum_rx_neg_rpow_le_const`. -/
theorem sum_edge_cubic_jump45_le {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {d : ℝ} (hd : 100 < d) {x₀ : Plane} (hx₀ : twice p x₀)
    (W : ℝ) (hW_pos : 0 < W) (hW : ∀ x : ℝ, w6 d x ≤ W) :
    let z₀ : Plane := WithLp.toLp 2 ![d / 2, 0]
    let R : ℝ := 2 * (d / 2 + 4 + W)
    let E := edgesTouchingBall p hlf hcov z₀ (R + 2) (by dsimp only [R]; linarith)
    let γ : VoronoiEdge (sites p) → ℝ → ℝ × ℝ :=
      fun e t => toP e.pSite + t • (toP e.qSite - toP e.pSite)
    let γP : VoronoiEdge (sites p) → ℝ → Plane :=
      fun e t => e.pSite + t • (e.qSite - e.pSite)
    let C_w : ℝ := 5000000 * (10000 : ℝ) ^ 3
    let C_A : ℝ := C_w * (Real.sqrt 8448 * (25344 : ℝ) ^ ((1 : ℝ) / 4))
    let c₁ : ℝ := 1 / (4356 * 64)
    let c₂ : ℝ := c6 / (2 * (4 : ℝ) ^ 6)
    let S16 : ℝ := ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(16 : ℝ) / 15))
    let S14 : ℝ := ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(14 : ℝ) / 5))
    let S65 : ℝ := ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(6 : ℝ) / 5))
    let C_B : ℝ := (3 / 4) * (C_A ^ ((4 : ℝ) / 3) / (2 * c₁ * c₂) ^ ((1 : ℝ) / 3))
    let C_A_tot : ℝ := C_A * (25344 : ℝ) ^ ((1 : ℝ) / 4) * ((12 * 10 ^ 10 + 18) * 20134)
    let C_B_tot : ℝ := 5 * C_B * (6 : ℝ) ^ ((16 : ℝ) / 15) * (2 * (S16 + 9))
    let C_C_tot : ℝ := C_A * (25344 : ℝ) ^ ((1 : ℝ) / 4) * (1563 : ℝ) ^ 4 * 3140 *
      (6 : ℝ) ^ ((14 : ℝ) / 5) * (2 * (S14 + 9))
    let C_var : ℝ :=
      (14 / 6 : ℝ) * (5110000000 * (4 : ℝ) ^ ((8 : ℝ) / 5)) * 16896 * 137 * (2 * (S65 + 9))
    ∑ e ∈ E, e.a * |∫ t in (0 : ℝ)..1,
        (phi6_prod d (γ e t) / 6) *
          (((cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus) (γ e t)).1 -
              (cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus) (γ e t)).1) * (toP e.tau).1 +
           ((cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus) (γ e t)).2 -
              (cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus) (γ e t)).2) * (toP e.tau).2)| ≤
      (1 / 128) * (∑ e ∈ E, segS (uReal p x₀) e 0 e.ell *
        ∫ t in (0 : ℝ)..1, chi6 d (γP e t 0) * rho6 d (γP e t)) +
      (C_A_tot + C_B_tot + C_C_tot + C_var) := by
  classical
  intro z₀ R E γ γP C_w C_A c₁ c₂ S16 S14 S65 C_B C_A_tot C_B_tot C_C_tot C_var
  have hd_pos : 0 < d := by linarith
  have hCw_pos : 0 < C_w := by dsimp [C_w]; positivity
  have hCA_pos : 0 < C_A := by dsimp [C_A]; positivity
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  let mkG : ℤ × ℤ → Plane := fun g => WithLp.toLp 2 ![(g.1 : ℝ), (g.2 : ℝ)]
  let gridOf : VoronoiEdge (sites p) → ℤ × ℤ := fun e => (⌊dualMid e 0⌋, ⌊dualMid e 1⌋)
  -- Active edges: those where phi6_prod doesn't vanish everywhere on γ e [0,1]
  let E_act := E.filter fun e => ∃ t ∈ Set.Icc (0 : ℝ) 1, phi6_prod d (γ e t) ≠ 0
  let G : Finset (ℤ × ℤ) := E_act.image gridOf
  -- Every g ∈ G satisfies the strip bounds of sum_cell_absorption_grid_le
  have hdist_mid_g : ∀ e : VoronoiEdge (sites p), dist (dualMid e) (mkG (gridOf e)) ≤ 2 := by
    intro e
    have h0 : |dualMid e 0 - (⌊dualMid e 0⌋ : ℝ)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [Int.floor_le (dualMid e 0), Int.lt_floor_add_one (dualMid e 0)]
    have h1 : |dualMid e 1 - (⌊dualMid e 1⌋ : ℝ)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [Int.floor_le (dualMid e 1), Int.lt_floor_add_one (dualMid e 1)]
    have hsq : dist (dualMid e) (mkG (gridOf e)) ^ 2 =
        (dualMid e 0 - (⌊dualMid e 0⌋ : ℝ)) ^ 2 + (dualMid e 1 - (⌊dualMid e 1⌋ : ℝ)) ^ 2 := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
      simp [Real.dist_eq, mkG, gridOf]
    nlinarith [dist_nonneg (x := dualMid e) (y := mkG (gridOf e)), abs_le.mp h0, abs_le.mp h1]
  have hdist_γ_mid : ∀ e : VoronoiEdge (sites p), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist (γP e t) (dualMid e) ≤ 1 := by
    intro e t ht
    have hsq_qp : (e.qSite 0 - e.pSite 0) ^ 2 + (e.qSite 1 - e.pSite 1) ^ 2 = e.a ^ 2 := by
      have ⟨hn0, hn1⟩ := e_q_sub_p_coords e
      rw [hn0, hn1]; nlinarith [e_tau_unit e]
    have hsq : dist (γP e t) (dualMid e) ^ 2 = (t - 1 / 2) ^ 2 * e.a ^ 2 := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
      simp only [Real.dist_eq, γP, dualMid]
      have hd0 : (e.pSite + t • (e.qSite - e.pSite)) 0 - ((1 / 2 : ℝ) • (e.pSite + e.qSite)) 0 =
          (t - 1 / 2) * (e.qSite 0 - e.pSite 0) := by simp; ring
      have hd1 : (e.pSite + t • (e.qSite - e.pSite)) 1 - ((1 / 2 : ℝ) • (e.pSite + e.qSite)) 1 =
          (t - 1 / 2) * (e.qSite 1 - e.pSite 1) := by simp; ring
      rw [sq_abs, sq_abs, hd0, hd1]; nlinarith [hsq_qp]
    have ht12 : |t - 1 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have ha2 : e.a ≤ 2 := e_a_le_two p hcov e
    have hta : (t - 1 / 2) ^ 2 * e.a ^ 2 ≤ 1 := by
      have ht_sq : (t - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp ht12]
      have ha_sq : e.a ^ 2 ≤ 4 := by nlinarith [e.a_pos]
      nlinarith [sq_nonneg (t - 1 / 2), sq_nonneg e.a]
    nlinarith [dist_nonneg (x := γP e t) (y := dualMid e)]
  have hdist_γ_g : ∀ e : VoronoiEdge (sites p), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist (γP e t) (mkG (gridOf e)) ≤ 3 := fun e t ht => by
    calc dist (γP e t) (mkG (gridOf e))
        ≤ dist (γP e t) (dualMid e) + dist (dualMid e) (mkG (gridOf e)) := dist_triangle _ _ _
      _ ≤ 1 + 2 := add_le_add (hdist_γ_mid e t ht) (hdist_mid_g e)
      _ = 3 := by norm_num
  have hG : ∀ g ∈ G, (-6 ≤ g.1 ∧ (g.1 : ℝ) ≤ d + 6) ∧ |(g.2 : ℝ)| ≤ w6 d (g.1 : ℝ) + 66 := by
    intro g hg
    obtain ⟨e, he_act, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨_, t, ht, hne⟩ := Finset.mem_filter.mp he_act
    have hγ_eq : γ e t = toP (γP e t) := by simp only [γ, γP, toP_add, toP_sub, toP_smul]
    have hin : -3 ≤ γP e t 0 ∧ γP e t 0 ≤ d + 3 ∧ |γP e t 1| ≤ w6 d (γP e t 0) := by
      by_contra h
      apply hne; rw [hγ_eq]
      exact (fields6_zero_outside hd (toP (γP e t)) (by
        by_cases h1 : γP e t 0 ≤ -3; · exact Or.inl (Or.inl h1)
        by_cases h2 : d + 3 ≤ γP e t 0; · exact Or.inl (Or.inr h2)
        exact Or.inr (le_of_not_gt fun hlt => h ⟨by linarith, by linarith, le_of_lt hlt⟩))).2.2
    have hdg := hdist_γ_g e t ht
    have hmk0 : mkG (gridOf e) 0 = ((gridOf e).1 : ℝ) := by simp [mkG]
    have hmk1 : mkG (gridOf e) 1 = ((gridOf e).2 : ℝ) := by simp [mkG]
    have hdx : |γP e t 0 - ((gridOf e).1 : ℝ)| ≤ 3 := by
      have hsq : (γP e t 0 - ((gridOf e).1 : ℝ)) ^ 2 ≤ dist (γP e t) (mkG (gridOf e)) ^ 2 := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
        simp only [Real.dist_eq, hmk0, hmk1, sq_abs]; nlinarith [sq_nonneg (γP e t 1 - ((gridOf e).2 : ℝ))]
      rw [abs_le]; constructor <;> nlinarith [dist_nonneg (x := γP e t) (y := mkG (gridOf e))]
    have hdy : |γP e t 1 - ((gridOf e).2 : ℝ)| ≤ 3 := by
      have hsq : (γP e t 1 - ((gridOf e).2 : ℝ)) ^ 2 ≤ dist (γP e t) (mkG (gridOf e)) ^ 2 := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
        simp only [Real.dist_eq, hmk0, hmk1, sq_abs]; nlinarith [sq_nonneg (γP e t 0 - ((gridOf e).1 : ℝ))]
      rw [abs_le]; constructor <;> nlinarith [dist_nonneg (x := γP e t) (y := mkG (gridOf e))]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have : (-6 : ℝ) ≤ ((gridOf e).1 : ℝ) := by linarith [(abs_le.mp hdx).1, (abs_le.mp hdx).2, hin.1]
      exact_mod_cast this
    · linarith [(abs_le.mp hdx).1, (abs_le.mp hdx).2, hin.2.1]
    · have hw_diff : |w6 d (γP e t 0) - w6 d ((gridOf e).1 : ℝ)| ≤ 3 * 20 := by
        have := abs_w6_sub_le hd (γP e t 0) ((gridOf e).1 : ℝ)
        calc |w6 d (γP e t 0) - w6 d ((gridOf e).1 : ℝ)|
            ≤ 20 * |γP e t 0 - ((gridOf e).1 : ℝ)| := this
          _ ≤ 20 * 3 := by linarith
          _ = 3 * 20 := by norm_num
      have hsub_y : |((gridOf e).2 : ℝ)| - |γP e t 1| ≤ 3 := by
        calc |((gridOf e).2 : ℝ)| - |γP e t 1|
            ≤ |((gridOf e).2 : ℝ) - γP e t 1| := abs_sub_abs_le_abs_sub _ _
          _ = |γP e t 1 - ((gridOf e).2 : ℝ)| := abs_sub_comm _ _
          _ ≤ 3 := hdy
      have hwd := abs_le.mp hw_diff
      linarith [hin.2.2, hsub_y, hwd.2]
  -- Drop inactive edges where phi6_prod vanishes identically on γ e [0,1]
  have hdrop :
      ∑ e ∈ E, e.a * |∫ t in (0 : ℝ)..1,
        (phi6_prod d (γ e t) / 6) *
          (((cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus) (γ e t)).1 -
              (cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus) (γ e t)).1) * (toP e.tau).1 +
           ((cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus) (γ e t)).2 -
              (cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus) (γ e t)).2) * (toP e.tau).2)| =
      ∑ e ∈ E_act, e.a * |∫ t in (0 : ℝ)..1,
        (phi6_prod d (γ e t) / 6) *
          (((cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus) (γ e t)).1 -
              (cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus) (γ e t)).1) * (toP e.tau).1 +
           ((cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus) (γ e t)).2 -
              (cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus) (γ e t)).2) * (toP e.tau).2)| := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ E)
    intro e he hnot
    have hzero : ∀ t ∈ Set.Icc (0 : ℝ) 1, phi6_prod d (γ e t) = 0 := by
      intro t ht; by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨he, t, ht, hne⟩)
    have hcongr : ∫ t in (0 : ℝ)..1,
        (phi6_prod d (γ e t) / 6) *
          (((cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus) (γ e t)).1 -
              (cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus) (γ e t)).1) * (toP e.tau).1 +
           ((cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus) (γ e t)).2 -
              (cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus) (γ e t)).2) * (toP e.tau).2) =
        ∫ t in (0 : ℝ)..1, (0 : ℝ) := by
      apply intervalIntegral.integral_congr; intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      simp [hzero t ht]
    rw [hcongr]; simp
  rw [hdrop]
  -- Split each active edge into constant part (at t = 1/2) + variation part
  have hsplit_edge : ∀ e ∈ E_act,
      e.a * |∫ t in (0 : ℝ)..1,
        (phi6_prod d (γ e t) / 6) *
          (((cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus) (γ e t)).1 -
              (cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus) (γ e t)).1) * (toP e.tau).1 +
           ((cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus) (γ e t)).2 -
              (cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus) (γ e t)).2) * (toP e.tau).2)| ≤
      (C_w * (w6 d ((gridOf e).1 : ℝ)) ^ (-3 : ℝ) * hCell d (gridOf e) ^ 4) * (e.a * e.ell * theta e) +
      ((14 / 6 : ℝ) * (5110000000 * (4 : ℝ) ^ ((8 : ℝ) / 5)) *
        (rx d ((gridOf e).1 : ℝ)) ^ (-(8 : ℝ) / 5)) * (e.a * e.a * e.ell) := by
    intro e he_act
    have he := (Finset.mem_filter.mp he_act).1
    have ⟨hm_real, hp_real⟩ := edgesTouchingBall_vertices_real p hlf hcov z₀ (R + 2) (by dsimp [R]; linarith) he
    have hm_p := nearestDist_eq_of_mem p hlf hcov
      ((mem_nearestSites p hlf hcov e.cMinus).mpr ⟨e.hpS, e.cMinus_mem_voronoiCell_p⟩)
    have hp_p := nearestDist_eq_of_mem p hlf hcov
      ((mem_nearestSites p hlf hcov e.cPlus).mpr ⟨e.hpS, e.cPlus_mem_voronoiCell_p⟩)
    let dotFn : ℝ → ℝ := fun t =>
      ((cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus) (γ e t)).1 -
         (cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus) (γ e t)).1) * (toP e.tau).1 +
      ((cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus) (γ e t)).2 -
         (cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus) (γ e t)).2) * (toP e.tau).2
    have hdot_cont : Continuous dotFn := by
      have hγ_c : Continuous (γ e) := by unfold γ; fun_prop
      have hHp := (continuous_cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus)).comp hγ_c
      have hHm := (continuous_cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus)).comp hγ_c
      exact (((continuous_fst.comp hHp).sub (continuous_fst.comp hHm)).mul continuous_const).add
        (((continuous_snd.comp hHp).sub (continuous_snd.comp hHm)).mul continuous_const)
    have hφ_cont : Continuous (fun t => phi6_prod d (γ e t)) :=
      (Differentiable.continuous fun w => (hasFDerivAt_phi6_prod hd w).differentiableAt).comp
        (by unfold γ; fun_prop)
    have hdecomp : ∫ t in (0 : ℝ)..1, (phi6_prod d (γ e t) / 6) * dotFn t =
        (phi6_prod d (γ e (1 / 2)) / 6) * (∫ t in (0 : ℝ)..1, dotFn t) +
        ∫ t in (0 : ℝ)..1, ((phi6_prod d (γ e t) - phi6_prod d (γ e (1 / 2))) / 6) * dotFn t := by
      have hi1 : IntervalIntegrable (fun t => (phi6_prod d (γ e (1 / 2)) / 6) * dotFn t) volume 0 1 :=
        (hdot_cont.const_mul _).intervalIntegrable 0 1
      have hi2 : IntervalIntegrable
          (fun t => ((phi6_prod d (γ e t) - phi6_prod d (γ e (1 / 2))) / 6) * dotFn t) volume 0 1 :=
        (((hφ_cont.sub continuous_const).div_const 6).mul hdot_cont).intervalIntegrable 0 1
      calc ∫ t in (0 : ℝ)..1, (phi6_prod d (γ e t) / 6) * dotFn t
          = ∫ t in (0 : ℝ)..1,
              ((phi6_prod d (γ e (1 / 2)) / 6) * dotFn t +
               ((phi6_prod d (γ e t) - phi6_prod d (γ e (1 / 2))) / 6) * dotFn t) := by
            apply intervalIntegral.integral_congr; intro t _; ring
        _ = (∫ t in (0 : ℝ)..1, (phi6_prod d (γ e (1 / 2)) / 6) * dotFn t) +
            ∫ t in (0 : ℝ)..1, ((phi6_prod d (γ e t) - phi6_prod d (γ e (1 / 2))) / 6) * dotFn t :=
            intervalIntegral.integral_add hi1 hi2
        _ = (phi6_prod d (γ e (1 / 2)) / 6) * (∫ t in (0 : ℝ)..1, dotFn t) +
            ∫ t in (0 : ℝ)..1, ((phi6_prod d (γ e t) - phi6_prod d (γ e (1 / 2))) / 6) * dotFn t := by
            rw [intervalIntegral.integral_const_mul]
    have hγ_half : γ e (1 / 2) = toP (dualMid e) := by
      ext <;> (simp [dualMid, γ, toP, TriangleDivergence.planeEquivProd]; ring)
    have hφ_mid : |phi6_prod d (γ e (1 / 2))| ≤
        C_w * (w6 d ((gridOf e).1 : ℝ)) ^ (-3 : ℝ) * hCell d (gridOf e) ^ 4 := by
      have hdg : dist (dualMid e) (mkG (gridOf e)) ≤ 3 := (hdist_mid_g e).trans (by norm_num)
      have h1 := abs_phi6_le_w_h hd (dualMid e)
      have hw3 := w6_neg3_le_on_dist_le_3 hd hdg
      have hh := hDist_le_hCell hd (gridOf e) (dualMid e) hdg
      have hpow4 : hDist (dualMid e 1 / w6 d (dualMid e 0)) ^ 4 ≤ hCell d (gridOf e) ^ 4 :=
        pow_le_pow_left₀ (by unfold hDist; exact le_max_left 0 _) hh 4
      have hphi_eq : phi6_prod d (γ e (1 / 2)) = phi6 d (dualMid e) := by
        rw [hγ_half]; simp only [phi6_prod, toP, TriangleDivergence.planeEquivProd]
        congr 1; ext i; fin_cases i <;> simp
      rw [hphi_eq]
      calc |phi6 d (dualMid e)|
          ≤ 5000000 * (w6 d (dualMid e 0)) ^ (-3 : ℝ) * hDist (dualMid e 1 / w6 d (dualMid e 0)) ^ 4 := h1
        _ ≤ 5000000 * (10000 ^ 3 * (w6 d ((gridOf e).1 : ℝ)) ^ (-3 : ℝ)) * hCell d (gridOf e) ^ 4 := by
            have hnn_h : 0 ≤ hDist (dualMid e 1 / w6 d (dualMid e 0)) ^ 4 := by positivity
            have hnn_w : 0 ≤ (w6 d ((gridOf e).1 : ℝ)) ^ (-3 : ℝ) :=
              Real.rpow_nonneg (w6_pos hd_pos).le _
            nlinarith
        _ = C_w * (w6 d ((gridOf e).1 : ℝ)) ^ (-3 : ℝ) * hCell d (gridOf e) ^ 4 := by
            dsimp only [C_w]; ring
    -- Constant part bound via eq13_edge_jump_integral_le45
    have hconst : e.a * |(phi6_prod d (γ e (1 / 2)) / 6) * (∫ t in (0 : ℝ)..1, dotFn t)| ≤
        (C_w * (w6 d ((gridOf e).1 : ℝ)) ^ (-3 : ℝ) * hCell d (gridOf e) ^ 4) * (e.a * e.ell * theta e) := by
      have heq13 : |∫ t in (0 : ℝ)..1, dotFn t| ≤ 6 * e.ell * theta e := by
        simpa [dotFn, γ] using eq13_edge_jump_integral_le45 p hlf hcov e
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      have h1 := mul_le_mul hφ_mid heq13 (abs_nonneg _)
        (by positivity [w6_pos hd_pos (x := ((gridOf e).1 : ℝ)), hCell_nonneg d (gridOf e)])
      have h2 := mul_le_mul_of_nonneg_left h1 e.a_pos.le
      have hgoal : e.a * (|phi6_prod d (γ e (1 / 2))| / 6 * |∫ t in (0 : ℝ)..1, dotFn t|) =
          e.a * (|phi6_prod d (γ e (1 / 2))| * |∫ t in (0 : ℝ)..1, dotFn t|) / 6 := by ring
      rw [hgoal]; linarith
    -- Variation part bound via abs_phi6_sub_mid_le + abs_J_e_le
    have hvar : e.a * |∫ t in (0 : ℝ)..1, ((phi6_prod d (γ e t) - phi6_prod d (γ e (1 / 2))) / 6) * dotFn t| ≤
        ((14 / 6 : ℝ) * (5110000000 * (4 : ℝ) ^ ((8 : ℝ) / 5)) *
          (rx d ((gridOf e).1 : ℝ)) ^ (-(8 : ℝ) / 5)) * (e.a * e.a * e.ell) := by
      have hdist_x : ∀ s ∈ Set.Icc (0 : ℝ) 1, |γP e s 0 - ((gridOf e).1 : ℝ)| ≤ 3 := by
        intro s hs
        have hdg := hdist_γ_g e s hs
        have hmk0 : mkG (gridOf e) 0 = ((gridOf e).1 : ℝ) := by simp [mkG]
        have hmk1 : mkG (gridOf e) 1 = ((gridOf e).2 : ℝ) := by simp [mkG]
        have hsq : (γP e s 0 - ((gridOf e).1 : ℝ)) ^ 2 ≤ dist (γP e s) (mkG (gridOf e)) ^ 2 := by
          rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
          simp only [Real.dist_eq, hmk0, hmk1, sq_abs]; nlinarith [sq_nonneg (γP e s 1 - ((gridOf e).2 : ℝ))]
        rw [abs_le]; constructor <;> nlinarith [dist_nonneg (x := γP e s) (y := mkG (gridOf e))]
      have hdot_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, |dotFn t| ≤ 14 * e.ell := by
        intro t ht
        let hp := (e.cPlus 0 - dualMid e 0) * e.tau 0 + (e.cPlus 1 - dualMid e 1) * e.tau 1
        let hm := (e.cMinus 0 - dualMid e 0) * e.tau 0 + (e.cMinus 1 - dualMid e 1) * e.tau 1
        let l := (t - 1 / 2) * e.a
        let u1 := (e.tau 0 + e.tau 1) / Real.sqrt 2
        let u2 := (e.tau 0 - e.tau 1) / Real.sqrt 2
        have hhp_hm : hp - hm = e.ell := hp_sub_hm_eq_ell e
        have hdot_eq : dotFn t = J_e u1 u2 e.a hp hm l := by
          have htrp := cubicFieldAt45_dot_tau_eq_traceNormal e
            e.cPlus_mem_voronoiCell_p e.cPlus_mem_voronoiCell_q hp_p.symm t
          have htrm := cubicFieldAt45_dot_tau_eq_traceNormal e
            e.cMinus_mem_voronoiCell_p e.cMinus_mem_voronoiCell_q hm_p.symm t
          dsimp only [dotFn, J_e, γ, hp, hm, l, u1, u2] at htrp htrm ⊢
          linarith
        have hunit : u1 ^ 2 + u2 ^ 2 = 1 := by
          have hu := e_tau_unit e
          dsimp only [u1, u2]
          have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          field_simp; nlinarith
        have hhp_le : |hp| ≤ 1 :=
          abs_dot_unit_le_one
            (sq_dist_dualMid_le_one p hcov e e.cPlus_mem_voronoiCell_p e.cPlus_mem_voronoiCell_q)
            (e_tau_unit e)
        have hhm_le : |hm| ≤ 1 :=
          abs_dot_unit_le_one
            (sq_dist_dualMid_le_one p hcov e e.cMinus_mem_voronoiCell_p e.cMinus_mem_voronoiCell_q)
            (e_tau_unit e)
        have hl_le : |l| ≤ e.a / 2 := by
          dsimp only [l]; rw [abs_mul, abs_of_pos e.a_pos]
          have : |t - 1 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
          nlinarith [e.a_pos]
        rw [hdot_eq]
        have hJ := abs_J_e_le hunit e.a_pos.le (e_a_le_two p hcov e) hhp_le hhm_le hl_le
        rwa [hhp_hm, abs_of_pos e.ell_pos] at hJ
      let Mv := (14 / 6 : ℝ) * (5110000000 * (4 : ℝ) ^ ((8 : ℝ) / 5)) *
        (rx d ((gridOf e).1 : ℝ)) ^ (-(8 : ℝ) / 5) * (e.a * e.ell)
      have hint_le : |∫ t in (0 : ℝ)..1, ((phi6_prod d (γ e t) - phi6_prod d (γ e (1 / 2))) / 6) * dotFn t| ≤ Mv := by
        calc _ ≤ ∫ t in (0 : ℝ)..1, |((phi6_prod d (γ e t) - phi6_prod d (γ e (1 / 2))) / 6) * dotFn t| :=
              intervalIntegral.abs_integral_le_integral_abs (by norm_num)
          _ ≤ ∫ _ in (0 : ℝ)..1, Mv := by
              apply intervalIntegral.integral_mono_on (by norm_num)
                ((((hφ_cont.sub continuous_const).div_const 6).mul hdot_cont).abs.intervalIntegrable 0 1)
                (continuous_const.intervalIntegrable 0 1)
              intro t ht
              simp only [Pi.mul_apply, Pi.sub_apply]
              rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
              have hφv := abs_phi6_sub_mid_le hd e hdist_x ht
              have hdv := hdot_le t ht
              have hrx_p : 0 < rx d ((gridOf e).1 : ℝ) := by
                unfold rx; linarith [le_min (le_max_right ((gridOf e).1 : ℝ) 0) (le_max_right (d - ((gridOf e).1 : ℝ)) 0)]
              have := mul_le_mul hφv hdv (abs_nonneg _) (by positivity [e.a_pos])
              dsimp only [Mv]; linarith
          _ = Mv := by simp
      have := mul_le_mul_of_nonneg_left hint_le e.a_pos.le
      dsimp only [Mv] at this; linarith
    rw [hdecomp]
    calc e.a * |(phi6_prod d (γ e (1 / 2)) / 6) * (∫ t in (0 : ℝ)..1, dotFn t) +
            ∫ t in (0 : ℝ)..1, ((phi6_prod d (γ e t) - phi6_prod d (γ e (1 / 2))) / 6) * dotFn t|
        ≤ e.a * (|(phi6_prod d (γ e (1 / 2)) / 6) * (∫ t in (0 : ℝ)..1, dotFn t)| +
            |∫ t in (0 : ℝ)..1, ((phi6_prod d (γ e t) - phi6_prod d (γ e (1 / 2))) / 6) * dotFn t|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) e.a_pos.le
      _ = e.a * |(phi6_prod d (γ e (1 / 2)) / 6) * (∫ t in (0 : ℝ)..1, dotFn t)| +
          e.a * |∫ t in (0 : ℝ)..1, ((phi6_prod d (γ e t) - phi6_prod d (γ e (1 / 2))) / 6) * dotFn t| :=
          mul_add _ _ _
      _ ≤ _ := add_le_add hconst hvar
  -- Group E_act by gridOf e ∈ G
  have hgroup_const :
      ∑ e ∈ E_act, (C_w * (w6 d ((gridOf e).1 : ℝ)) ^ (-3 : ℝ) * hCell d (gridOf e) ^ 4) *
          (e.a * e.ell * theta e) ≤
        (1 / 128) * (∑ e ∈ E, segS (uReal p x₀) e 0 e.ell *
          ∫ t in (0 : ℝ)..1, chi6 d (γP e t 0) * rho6 d (γP e t)) +
        (C_A_tot + C_B_tot + C_C_tot) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := gridOf) (t := G)
      (fun e he => Finset.mem_image_of_mem _ he)]
    have hcell : ∀ g ∈ G,
        ∑ e ∈ E_act.filter (fun e => gridOf e = g),
          (C_w * (w6 d ((gridOf e).1 : ℝ)) ^ (-3 : ℝ) * hCell d (gridOf e) ^ 4) *
            (e.a * e.ell * theta e) ≤
        C_A * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * hCell d g ^ 4 *
          (macroD' p hlf hcov (uReal p x₀) (mkG g)) ^ ((1 : ℝ) / 4) := by
      intro g _
      have heq : ∑ e ∈ E_act.filter (fun e => gridOf e = g),
          (C_w * (w6 d ((gridOf e).1 : ℝ)) ^ (-3 : ℝ) * hCell d (gridOf e) ^ 4) *
            (e.a * e.ell * theta e) =
          (C_w * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * hCell d g ^ 4) *
            ∑ e ∈ E_act.filter (fun e => gridOf e = g), e.a * e.ell * theta e := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e he
        rw [(Finset.mem_filter.mp he).2]
      rw [heq]
      have hsub : E_act.filter (fun e => gridOf e = g) ⊆ ballEdges p hlf hcov (mkG g) 30 (by norm_num) := by
        intro e he
        have hg_eq : gridOf e = g := (Finset.mem_filter.mp he).2
        rw [ballEdges, mem_edgesTouchingBall]
        exact Or.inr ⟨dualMid e, ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
            ext i; simp [dualMid]⟩,
          by simpa [Metric.mem_closedBall, hg_eq] using (hdist_mid_g e).trans (by norm_num : (2 : ℝ) ≤ 30)⟩
      have hsum_le : ∑ e ∈ E_act.filter (fun e => gridOf e = g), e.a * e.ell * theta e ≤
          Real.sqrt 8448 * (25344 : ℝ) ^ ((1 : ℝ) / 4) *
            (macroD' p hlf hcov (uReal p x₀) (mkG g)) ^ ((1 : ℝ) / 4) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ =>
          mul_nonneg (mul_nonneg e.a_pos.le e.ell_pos.le) (theta_nonneg e)).trans
          (sum_a_ell_theta_le_macroD' p hlf hcov hx₀ (mkG g))
      calc (C_w * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * hCell d g ^ 4) *
              ∑ e ∈ E_act.filter (fun e => gridOf e = g), e.a * e.ell * theta e
          ≤ (C_w * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * hCell d g ^ 4) *
              (Real.sqrt 8448 * (25344 : ℝ) ^ ((1 : ℝ) / 4) *
                (macroD' p hlf hcov (uReal p x₀) (mkG g)) ^ ((1 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity [w6_pos hd_pos (x := (g.1 : ℝ))])
        _ = C_A * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * hCell d g ^ 4 *
              (macroD' p hlf hcov (uReal p x₀) (mkG g)) ^ ((1 : ℝ) / 4) := by
            dsimp only [C_A]; ring
    have hgrid := sum_cell_absorption_grid_le hd hCA_pos hc₁_pos G hG
      (fun g => macroD' p hlf hcov (uReal p x₀) (mkG g))
      (fun g _ => macroD'_nonneg p hlf hcov hx₀ (mkG g))
      (fun g _ => macroD'_le_const p hlf hcov hx₀ (mkG g))
    have hsurp := sum_mCell_macroD'_le_surplus p hlf hcov hd hx₀ W hW_pos hW G hG
    calc _ ≤ ∑ g ∈ G, C_A * (w6 d (g.1 : ℝ)) ^ (-3 : ℝ) * hCell d g ^ 4 *
              (macroD' p hlf hcov (uReal p x₀) (mkG g)) ^ ((1 : ℝ) / 4) :=
            Finset.sum_le_sum hcell
      _ ≤ (c₁ / 2) * (∑ g ∈ G.filter fun g => 10000 ≤ w6 d (g.1 : ℝ) ∧ |(g.2 : ℝ)| < w6 d (g.1 : ℝ) - 1500,
              (c₂ * hCell d g ^ 6 / w6 d (g.1 : ℝ)) * macroD' p hlf hcov (uReal p x₀) (mkG g)) +
            (C_A_tot + C_B_tot + C_C_tot) := hgrid
      _ ≤ (c₁ / 2) * (4356 * ∑ e ∈ E, segS (uReal p x₀) e 0 e.ell *
              ∫ t in (0 : ℝ)..1, chi6 d (γP e t 0) * rho6 d (γP e t)) +
            (C_A_tot + C_B_tot + C_C_tot) := by gcongr
      _ = (1 / 128) * (∑ e ∈ E, segS (uReal p x₀) e 0 e.ell *
              ∫ t in (0 : ℝ)..1, chi6 d (γP e t 0) * rho6 d (γP e t)) +
            (C_A_tot + C_B_tot + C_C_tot) := by
          dsimp only [c₁]; ring
  have hgroup_var :
      ∑ e ∈ E_act, ((14 / 6 : ℝ) * (5110000000 * (4 : ℝ) ^ ((8 : ℝ) / 5)) *
          (rx d ((gridOf e).1 : ℝ)) ^ (-(8 : ℝ) / 5)) * (e.a * e.a * e.ell) ≤ C_var := by
    let Kv : ℝ := (14 / 6 : ℝ) * (5110000000 * (4 : ℝ) ^ ((8 : ℝ) / 5))
    rw [← Finset.sum_fiberwise_of_maps_to (g := gridOf) (t := G)
      (fun e he => Finset.mem_image_of_mem _ he)]
    have hcell : ∀ g ∈ G,
        ∑ e ∈ E_act.filter (fun e => gridOf e = g),
          (Kv * (rx d ((gridOf e).1 : ℝ)) ^ (-(8 : ℝ) / 5)) * (e.a * e.a * e.ell) ≤
        Kv * 16896 * (rx d (g.1 : ℝ)) ^ (-(8 : ℝ) / 5) := by
      intro g _
      have heq : ∑ e ∈ E_act.filter (fun e => gridOf e = g),
          (Kv * (rx d ((gridOf e).1 : ℝ)) ^ (-(8 : ℝ) / 5)) * (e.a * e.a * e.ell) =
          (Kv * (rx d (g.1 : ℝ)) ^ (-(8 : ℝ) / 5)) *
            ∑ e ∈ E_act.filter (fun e => gridOf e = g), e.a * e.a * e.ell := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e he
        rw [(Finset.mem_filter.mp he).2]
      rw [heq]
      have hsub : E_act.filter (fun e => gridOf e = g) ⊆ ballEdges p hlf hcov (mkG g) 30 (by norm_num) := by
        intro e he
        have hg_eq : gridOf e = g := (Finset.mem_filter.mp he).2
        rw [ballEdges, mem_edgesTouchingBall]
        exact Or.inr ⟨dualMid e, ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
            ext i; simp [dualMid]⟩,
          by simpa [Metric.mem_closedBall, hg_eq] using (hdist_mid_g e).trans (by norm_num : (2 : ℝ) ≤ 30)⟩
      have hmass : ∑ e ∈ E_act.filter (fun e => gridOf e = g), e.a * e.a * e.ell ≤ 16896 := by
        calc _ ≤ ∑ e ∈ E_act.filter (fun e => gridOf e = g), 2 * (e.a * e.ell) := by
                apply Finset.sum_le_sum; intro e _
                have ha := e_a_le_two p hcov e
                have := mul_le_mul_of_nonneg_right ha (mul_nonneg e.a_pos.le e.ell_pos.le)
                linarith
          _ = 2 * ∑ e ∈ E_act.filter (fun e => gridOf e = g), e.a * e.ell := by rw [← Finset.mul_sum]
          _ ≤ 2 * ∑ e ∈ ballEdges p hlf hcov (mkG g) 30 (by norm_num), e.a * e.ell :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
                  fun e _ _ => mul_nonneg e.a_pos.le e.ell_pos.le) (by norm_num)
          _ ≤ 2 * 8448 := mul_le_mul_of_nonneg_left (ballEdges30_mass_le p hlf hcov (mkG g)) (by norm_num)
          _ = 16896 := by norm_num
      have hrx_p : 0 < rx d (g.1 : ℝ) := by
        unfold rx; linarith [le_min (le_max_right (g.1 : ℝ) 0) (le_max_right (d - (g.1 : ℝ)) 0)]
      calc (Kv * (rx d (g.1 : ℝ)) ^ (-(8 : ℝ) / 5)) *
              ∑ e ∈ E_act.filter (fun e => gridOf e = g), e.a * e.a * e.ell
          ≤ (Kv * (rx d (g.1 : ℝ)) ^ (-(8 : ℝ) / 5)) * 16896 :=
            mul_le_mul_of_nonneg_left hmass (by positivity)
        _ = Kv * 16896 * (rx d (g.1 : ℝ)) ^ (-(8 : ℝ) / 5) := by ring
    let K_set : Finset ℤ := G.image Prod.fst
    refine (Finset.sum_le_sum hcell).trans ?_
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := K_set)
      (fun g hg => Finset.mem_image_of_mem _ hg)]
    have hrow : ∀ k ∈ K_set,
        ∑ g ∈ G.filter (fun g => g.1 = k), Kv * 16896 * (rx d (g.1 : ℝ)) ^ (-(8 : ℝ) / 5) ≤
        Kv * 16896 * 137 * (rx d (k : ℝ)) ^ (-(6 : ℝ) / 5) := by
      intro k _
      have hrx_p : 0 < rx d (k : ℝ) := by
        unfold rx; linarith [le_min (le_max_right (k : ℝ) 0) (le_max_right (d - (k : ℝ)) 0)]
      have hrx_ge1 : 1 ≤ rx d (k : ℝ) := by
        unfold rx; linarith [le_min (le_max_right (k : ℝ) 0) (le_max_right (d - (k : ℝ)) 0)]
      have hw_le : w6 d (k : ℝ) ≤ (rx d (k : ℝ)) ^ ((2 : ℝ) / 5) := (w6_equiv_rx hd (x := (k : ℝ))).2
      have hcard : ((G.filter (fun g => g.1 = k)).card : ℝ) ≤ 137 * (rx d (k : ℝ)) ^ ((2 : ℝ) / 5) := by
        let M : ℤ := ⌈w6 d (k : ℝ) + 66⌉
        have hsub : G.filter (fun g => g.1 = k) ⊆ (Finset.Icc (-M) M).image (fun m => (k, m)) := by
          intro g hg
          have ⟨hgG, hgk⟩ := Finset.mem_filter.mp hg
          have hm : |(g.2 : ℝ)| ≤ w6 d (k : ℝ) + 66 := by simpa [hgk] using (hG g hgG).2
          refine Finset.mem_image.mpr ⟨g.2, Finset.mem_Icc.mpr ⟨?_, ?_⟩, by ext <;> [exact hgk.symm; rfl]⟩
          · have : -(M : ℝ) ≤ (g.2 : ℝ) := by linarith [(abs_le.mp hm).1, Int.le_ceil (w6 d (k : ℝ) + 66)]
            exact_mod_cast this
          · have : (g.2 : ℝ) ≤ (M : ℝ) := by linarith [(abs_le.mp hm).2, Int.le_ceil (w6 d (k : ℝ) + 66)]
            exact_mod_cast this
        have hM_nn : 0 ≤ M := by
          have : (0 : ℝ) ≤ (M : ℝ) := by linarith [Int.le_ceil (w6 d (k : ℝ) + 66), w6_pos hd_pos (x := (k : ℝ))]
          exact_mod_cast this
        have hc : (G.filter (fun g => g.1 = k)).card ≤ (2 * M + 1).toNat := by
          calc _ ≤ ((Finset.Icc (-M) M).image (fun m => (k, m))).card := Finset.card_le_card hsub
            _ ≤ (Finset.Icc (-M) M).card := Finset.card_image_le
            _ = (2 * M + 1).toNat := by rw [Int.card_Icc]; congr 1; omega
        have hc_r : ((G.filter (fun g => g.1 = k)).card : ℝ) ≤ 2 * (M : ℝ) + 1 := by
          have h1 : ((G.filter (fun g => g.1 = k)).card : ℝ) ≤ ((2 * M + 1).toNat : ℝ) := by exact_mod_cast hc
          have h2 : ((2 * M + 1).toNat : ℝ) = (2 * M + 1 : ℝ) := by
            have := Int.toNat_of_nonneg (by omega : 0 ≤ 2 * M + 1)
            exact_mod_cast this
          linarith
        have hM_le : (M : ℝ) < w6 d (k : ℝ) + 67 := by
          have := Int.ceil_lt_add_one (w6 d (k : ℝ) + 66); linarith
        have hrp_ge1 : 1 ≤ (rx d (k : ℝ)) ^ ((2 : ℝ) / 5) :=
          Real.one_le_rpow hrx_ge1 (by norm_num)
        linarith
      have hcongr : ∑ g ∈ G.filter (fun g => g.1 = k), Kv * 16896 * (rx d (g.1 : ℝ)) ^ (-(8 : ℝ) / 5) =
          ((G.filter (fun g => g.1 = k)).card : ℝ) * (Kv * 16896 * (rx d (k : ℝ)) ^ (-(8 : ℝ) / 5)) := by
        calc _ = ∑ _ ∈ G.filter (fun g => g.1 = k), Kv * 16896 * (rx d (k : ℝ)) ^ (-(8 : ℝ) / 5) := by
              apply Finset.sum_congr rfl; intro g hg; rw [(Finset.mem_filter.mp hg).2]
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [hcongr]
      have hmul := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ Kv * 16896 * (rx d (k : ℝ)) ^ (-(8 : ℝ) / 5))
      have hrp : (rx d (k : ℝ)) ^ ((2 : ℝ) / 5) * (rx d (k : ℝ)) ^ (-(8 : ℝ) / 5) =
          (rx d (k : ℝ)) ^ (-(6 : ℝ) / 5) := by
        rw [← Real.rpow_add hrx_p]; norm_num
      calc _ ≤ (137 * (rx d (k : ℝ)) ^ ((2 : ℝ) / 5)) * (Kv * 16896 * (rx d (k : ℝ)) ^ (-(8 : ℝ) / 5)) := hmul
        _ = Kv * 16896 * 137 * ((rx d (k : ℝ)) ^ ((2 : ℝ) / 5) * (rx d (k : ℝ)) ^ (-(8 : ℝ) / 5)) := by ring
        _ = Kv * 16896 * 137 * (rx d (k : ℝ)) ^ (-(6 : ℝ) / 5) := by rw [hrp]
    have hK_sub : ∀ k ∈ K_set, -7 ≤ k ∧ (k : ℝ) ≤ d + 7 := by
      intro k hk
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hk
      have ⟨h1, h2⟩ := (hG g hg).1
      constructor <;> [omega; linarith]
    have hsum_rx := sum_rx_m65_grid_le hd K_set hK_sub
    calc _ ≤ ∑ k ∈ K_set, Kv * 16896 * 137 * (rx d (k : ℝ)) ^ (-(6 : ℝ) / 5) := Finset.sum_le_sum hrow
      _ = Kv * 16896 * 137 * ∑ k ∈ K_set, (rx d (k : ℝ)) ^ (-(6 : ℝ) / 5) := by rw [← Finset.mul_sum]
      _ ≤ Kv * 16896 * 137 * (2 * (S65 + 9)) :=
          mul_le_mul_of_nonneg_left hsum_rx (by positivity)
      _ = C_var := rfl
  calc _ ≤ ∑ e ∈ E_act,
          ((C_w * (w6 d ((gridOf e).1 : ℝ)) ^ (-3 : ℝ) * hCell d (gridOf e) ^ 4) * (e.a * e.ell * theta e) +
           ((14 / 6 : ℝ) * (5110000000 * (4 : ℝ) ^ ((8 : ℝ) / 5)) *
             (rx d ((gridOf e).1 : ℝ)) ^ (-(8 : ℝ) / 5)) * (e.a * e.a * e.ell)) :=
        Finset.sum_le_sum hsplit_edge
    _ = (∑ e ∈ E_act, (C_w * (w6 d ((gridOf e).1 : ℝ)) ^ (-3 : ℝ) * hCell d (gridOf e) ^ 4) * (e.a * e.ell * theta e)) +
        (∑ e ∈ E_act, ((14 / 6 : ℝ) * (5110000000 * (4 : ℝ) ^ ((8 : ℝ) / 5)) *
          (rx d ((gridOf e).1 : ℝ)) ^ (-(8 : ℝ) / 5)) * (e.a * e.a * e.ell)) :=
        Finset.sum_add_distrib
    _ ≤ ((1 / 128) * (∑ e ∈ E, segS (uReal p x₀) e 0 e.ell *
            ∫ t in (0 : ℝ)..1, chi6 d (γP e t 0) * rho6 d (γP e t)) +
          (C_A_tot + C_B_tot + C_C_tot)) + C_var :=
        add_le_add hgroup_const hgroup_var
    _ = _ := by ring

/-! ## Section 5: Final Closure — `LargeDistFlowEstimate` and `FejesToth.main` -/

set_option maxHeartbeats 1200000 in
/-- **Unconditional large-distance flow estimate** establishing
`FejesToth.MainChain.LargeDistFlowEstimate.{u}` directly from `(hlf, hcov)`. -/
theorem real_largeDistFlowEstimate : MainChain.LargeDistFlowEstimate.{u} := by
  let C_L : ℝ := Real.sqrt 25344 + Real.sqrt 8448
  let C_rect : ℝ := max 2560 (1050 * 81 * C_L)
  let C₄ : ℝ := max (2 * C_rect) 6400
  let C_w_v : ℝ := 5000000 * (10000 : ℝ) ^ 3 / 3
  let C_A_v : ℝ := C_w_v * C₄
  let c₁ : ℝ := 1 / (4356 * 64)
  let c₂ : ℝ := c6 / (2 * (4 : ℝ) ^ 6)
  let S16 : ℝ := ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(16 : ℝ) / 15))
  let S14 : ℝ := ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(14 : ℝ) / 5))
  let S65 : ℝ := ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(6 : ℝ) / 5))
  let C_B_v : ℝ := (3 / 4) * (C_A_v ^ ((4 : ℝ) / 3) / (2 * c₁ * c₂) ^ ((1 : ℝ) / 3))
  let C_weak : ℝ :=
    (Real.sqrt 2 * 6 + 200 * Real.sqrt 2 * 16) +
    81760000000 +
    (C_A_v * (25344 : ℝ) ^ ((1 : ℝ) / 4) * ((12 * 10 ^ 10 + 18) * 20134) +
     5 * C_B_v * (6 : ℝ) ^ ((16 : ℝ) / 15) * (2 * (S16 + 9)) +
     C_A_v * (25344 : ℝ) ^ ((1 : ℝ) / 4) * (1563 : ℝ) ^ 4 * 3140 *
       (6 : ℝ) ^ ((14 : ℝ) / 5) * (2 * (S14 + 9)))
  let C_w_e : ℝ := 5000000 * (10000 : ℝ) ^ 3
  let C_A_e : ℝ := C_w_e * (Real.sqrt 8448 * (25344 : ℝ) ^ ((1 : ℝ) / 4))
  let C_B_e : ℝ := (3 / 4) * (C_A_e ^ ((4 : ℝ) / 3) / (2 * c₁ * c₂) ^ ((1 : ℝ) / 3))
  let C_abs : ℝ :=
    C_A_e * (25344 : ℝ) ^ ((1 : ℝ) / 4) * ((12 * 10 ^ 10 + 18) * 20134) +
    5 * C_B_e * (6 : ℝ) ^ ((16 : ℝ) / 15) * (2 * (S16 + 9)) +
    C_A_e * (25344 : ℝ) ^ ((1 : ℝ) / 4) * (1563 : ℝ) ^ 4 * 3140 *
      (6 : ℝ) ^ ((14 : ℝ) / 5) * (2 * (S14 + 9)) +
    (14 / 6 : ℝ) * (5110000000 * (4 : ℝ) ^ ((8 : ℝ) / 5)) * 16896 * 137 * (2 * (S65 + 9))
  let C_wprime : ℝ := (8448 * 12800 * 384 * 16 * 125 * 195) * (2 * (S65 + 9))
  let C_end : ℝ := 7168 + 2 * (8448 * 384 * 21 * 125 * 195 * 20)
  let K_large : ℝ := C_weak + C_wprime + C_abs + C_end
  have hS16_nn : 0 ≤ S16 := tsum_nonneg fun n => Real.rpow_nonneg (by positivity) _
  have hS14_nn : 0 ≤ S14 := tsum_nonneg fun n => Real.rpow_nonneg (by positivity) _
  have hS65_nn : 0 ≤ S65 := tsum_nonneg fun n => Real.rpow_nonneg (by positivity) _
  have hK_nn : 0 ≤ K_large := by
    dsimp only [K_large, C_weak, C_wprime, C_abs, C_end, C_B_v, C_B_e, C_A_v, C_A_e,
      C_w_v, C_w_e, C₄, C_rect, C_L, c₁, c₂]
    have hc6_pos : 0 < c6 := c6_pos
    positivity
  refine ⟨K_large, hK_nn, ?_⟩
  intro ι p hlf hcov d hd hA hB
  let prof := smoothStripProfile d (by linarith)
  have hW_pos : 0 < prof.W := by linarith [prof.one_le_W]
  have hW : ∀ x : ℝ, w6 d x ≤ prof.W := prof.w_le_W
  let z₀ : Plane := WithLp.toLp 2 ![d / 2, 0]
  let R : ℝ := 2 * (d / 2 + 4 + prof.W)
  let V := realVerticesInBall p hlf hcov z₀ (R + 1) (by dsimp only [R]; linarith)
  let E := edgesTouchingBall p hlf hcov z₀ (R + 2) (by dsimp only [R]; linarith)
  let γ : VoronoiEdge (sites p) → ℝ → ℝ × ℝ :=
    fun e t => toP e.pSite + t • (toP e.qSite - toP e.pSite)
  let γP : VoronoiEdge (sites p) → ℝ → Plane :=
    fun e t => e.pSite + t • (e.qSite - e.pSite)
  let flowSmooth : ℝ := ∑ e ∈ E, e.a * (uReal p 0 e.cPlus - uReal p 0 e.cMinus) *
    ∫ t in (0 : ℝ)..1, chi6 d (γP e t 0) * rho6 d (γP e t) * b6 d e.normal (γP e t)
  refine ⟨flowSmooth, C_weak, C_wprime, C_abs, C_end, le_rfl, ?_, ?_⟩
  -- Part 1: Endpoint bound |flowSmooth - u(B)| ≤ C_end
  · obtain ⟨xL, hxL, xR, hxR, hstrip⟩ := smooth_eq17_strip_flow_bound p hlf hcov hd hA hB
    have hdiff := abs_flowSum_smooth_sub_strip_le p hlf hcov hd hA hxL hxR
    dsimp only [C_end]
    have htri := abs_sub_le flowSmooth
      (∑ e ∈ RealCrossSection.stripNonzeroEdges p hlf hcov prof (d + prof.W + 10) (by linarith [prof.one_le_W]) xL xR,
        (prof.F e.qSite - prof.F e.pSite) * (uReal p 0 e.cPlus - uReal p 0 e.cMinus))
      (uReal p 0 (WithLp.toLp 2 ![d, 0]))
    have h1 := hdiff.trans le_rfl
    have h2 := hstrip.trans le_rfl
    linarith
  -- Part 2: Flow upper bound flowSmooth ≤ √2 * d + C_weak + C_wprime + C_abs
  · have hV_real : ∀ c ∈ V, IsRealVertex p hlf hcov c := fun c hc =>
      realVerticesInBall_isRealVertex p hlf hcov (by dsimp only [R]; linarith) hc
    have hcomb := real_global_combined_identity_12_20_6_rot45 p hlf hcov hd
      (nearestDist p hlf hcov)
      (fun c _ s hs => (nearestDist_eq_of_mem p hlf hcov hs).symm)
      prof.W hW_pos hW
    -- Split LHS of combined identity into trace + vertex weak error + cubic grad error
    let I_trace : ℝ := ∑ c ∈ V, ∫ z in realDualPolygon p hlf hcov c,
      (T6_sym d (toP z)).trace ∂volume
    let I_vert : ℝ := ∑ c ∈ V, ∫ z in realDualPolygon p hlf hcov c,
      ((nearestDist p hlf hcov c) ^ 2 - 1) / 3 * phi6_prod d (toP z) ∂volume
    let I_grad : ℝ := ∑ c ∈ V, ∫ z in realDualPolygon p hlf hcov c,
      ((cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).1 * phi6_dx d z +
       (cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).2 * phi6_dy d z) / 6 ∂volume
    let I_quad : ℝ := ∑ e ∈ E, e.a * ∫ t in (0 : ℝ)..1,
      e.ell * (T6_sym d (γ e t)).quad (toP e.normal)
    let I_jump : ℝ := ∑ e ∈ E, e.a * ∫ t in (0 : ℝ)..1,
      (phi6_prod d (γ e t) / 6) *
        (((cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus) (γ e t)).1 -
            (cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus) (γ e t)).1) * (toP e.tau).1 +
         ((cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus) (γ e t)).2 -
            (cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus) (γ e t)).2) * (toP e.tau).2)
    let surplus : ℝ := ∑ e ∈ E, segS (uReal p 0) e 0 e.ell *
      ∫ t in (0 : ℝ)..1, chi6 d (γP e t 0) * rho6 d (γP e t)
    let I_wprime : ℝ := ∑ e ∈ E, e.a * e.ell * ∫ t in (0 : ℝ)..1,
      chi6 d (γP e t 0) * rho6 d (γP e t) * (32 * w6' d (γP e t 0) ^ 2)
    have hsurp_nn : 0 ≤ surplus := by
      apply Finset.sum_nonneg; intro e _
      apply mul_nonneg
      · rw [segS_eq_mul (uReal p 0) e e.ell_pos.le]
        have hdu := abs_deltaU_uReal_le hlf hcov hA e (le_refl 0) e.ell_pos.le (le_refl e.ell)
        have h1 := (abs_le.mp hdu).2
        have hsq : 0 ≤ theta e ^ 2 * e.ell := mul_nonneg (sq_nonneg (theta e)) e.ell_pos.le
        exact mul_nonneg e.a_pos.le (by linarith)
      · apply intervalIntegral.integral_nonneg (by norm_num); intro t _
        exact chi6_rho6_nonneg (by linarith) (γP e t)
    have hcomb_eq : I_trace + I_vert + I_grad = I_quad - I_jump := by
      have hL : ∑ c ∈ V, ∫ z in realDualPolygon p hlf hcov c,
          ((T6_sym d (toP z)).trace + ((nearestDist p hlf hcov c) ^ 2 - 1) / 3 * phi6_prod d (toP z) +
            ((cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).1 * phi6_dx d z +
             (cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).2 * phi6_dy d z) / 6) ∂volume =
          I_trace + I_vert + I_grad := by
        dsimp only [I_trace, I_vert, I_grad]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro c _
        have hT_int : IntegrableOn (fun z => (T6_sym d (toP z)).trace)
            (realDualPolygon p hlf hcov c) volume :=
          (integrable_trace_T6_sym hd).integrableOn
        have htoP_c : Continuous toP :=
          ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).prodMk
            ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _))
        have hφ_int : IntegrableOn (fun z => ((nearestDist p hlf hcov c) ^ 2 - 1) / 3 * phi6_prod d (toP z))
            (realDualPolygon p hlf hcov c) volume := by
          have hc : Continuous (fun z : Plane => ((nearestDist p hlf hcov c) ^ 2 - 1) / 3 * phi6_prod d (toP z)) :=
            continuous_const.mul ((Differentiable.continuous fun w => (hasFDerivAt_phi6_prod hd w).differentiableAt).comp htoP_c)
          exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall c 1)).mono_set
            (realDualPolygon_subset_closedBall p hlf hcov c)
        have hg_int : IntegrableOn (fun z =>
            ((cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).1 * phi6_dx d z +
             (cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)).2 * phi6_dy d z) / 6)
            (realDualPolygon p hlf hcov c) volume := by
          have hH : Continuous (fun z : Plane => cubicFieldAt45 (toP c) (nearestDist p hlf hcov c) (toP z)) :=
            (continuous_cubicFieldAt45 _ _).comp htoP_c
          have hdx : Continuous (fun z : Plane => phi6_dx d z) := (continuous_phi6_grad hd).1
          have hdy : Continuous (fun z : Plane => phi6_dy d z) := (continuous_phi6_grad hd).2
          have hc := (((continuous_fst.comp hH).mul hdx).add ((continuous_snd.comp hH).mul hdy)).div_const 6
          exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall c 1)).mono_set
            (realDualPolygon_subset_closedBall p hlf hcov c)
        have h1 := integral_add (hT_int.add hφ_int) hg_int
        have h2 := integral_add hT_int hφ_int
        exact h1.trans (congrArg (· + _) h2)
      have hR : ∑ e ∈ E, e.a * ∫ t in (0 : ℝ)..1,
          (e.ell * (T6_sym d (γ e t)).quad (toP e.normal) -
            (phi6_prod d (γ e t) / 6) *
              (((cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus) (γ e t)).1 -
                  (cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus) (γ e t)).1) * (toP e.tau).1 +
               ((cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus) (γ e t)).2 -
                  (cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus) (γ e t)).2) * (toP e.tau).2)) =
          I_quad - I_jump := by
        dsimp only [I_quad, I_jump]
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro e _
        rw [← mul_sub]
        congr 1
        have hγ_c : Continuous (γ e) := by unfold γ; fun_prop
        have hγP_c : Continuous (γP e) := by unfold γP; fun_prop
        have ⟨hg_c, _, _, _, hχ_c, _, _, _, hw_c, hw'_c, _, _⟩ := continuous_profile6_parts hd
        have hc0 : Continuous (fun t => γP e t 0) :=
          (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp hγP_c)
        have hc1 : Continuous (fun t => γP e t 1) :=
          (continuous_apply 1).comp ((PiLp.continuous_ofLp 2 _).comp hγP_c)
        have hw_ne : ∀ t, w6 d (γP e t 0) ≠ 0 := fun _ => (w6_pos (by linarith)).ne'
        have hξ_c : Continuous (fun t => γP e t 1 / w6 d (γP e t 0)) := hc1.div (hw_c.comp hc0) hw_ne
        have hrho_c : Continuous (fun t => rho6 d (γP e t)) := by
          unfold rho6; exact (hg_c.comp hξ_c).div (hw_c.comp hc0) hw_ne
        have hb_only_c : Continuous (fun t => b6 d e.normal (γP e t)) := by
          unfold b6; exact continuous_const.sub ((hξ_c.mul (hw'_c.comp hc0)).mul continuous_const)
        have hcr_c : Continuous (fun t => chi6 d (γP e t 0) * rho6 d (γP e t)) :=
          (hχ_c.comp hc0).mul hrho_c
        have hunit : e.normal 0 ^ 2 + e.normal 1 ^ 2 = 1 := by
          have hsq : ‖e.normal‖ ^ 2 = 1 := by rw [e.norm_normal]; norm_num
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
          simpa [Real.norm_eq_abs, sq_abs] using hsq
        have hq_c : Continuous (fun t => e.ell * (T6_sym d (γ e t)).quad (toP e.normal)) := by
          have heq : ∀ t, (T6_sym d (γ e t)).quad (toP e.normal) =
              (chi6 d (γP e t 0) * rho6 d (γP e t) / Real.sqrt 2) * (b6 d e.normal (γP e t) ^ 2 + 1 / 2) := by
            intro t
            have hγt : γ e t = toP (γP e t) := by simp [γ, γP, toP_add, toP_sub]
            rw [hγt]; exact T6_sym_quad_unit d e.normal (γP e t) hunit
          simp_rw [heq]
          exact continuous_const.mul ((hcr_c.div_const _).mul ((hb_only_c.pow 2).add continuous_const))
        have hφ_c : Continuous (fun t => phi6_prod d (γ e t)) :=
          (Differentiable.continuous fun w => (hasFDerivAt_phi6_prod hd w).differentiableAt).comp hγ_c
        have hHp := (continuous_cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus)).comp hγ_c
        have hHm := (continuous_cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus)).comp hγ_c
        have hJ_c : Continuous (fun t => (phi6_prod d (γ e t) / 6) *
            (((cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus) (γ e t)).1 -
                (cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus) (γ e t)).1) * (toP e.tau).1 +
             ((cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus) (γ e t)).2 -
                (cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus) (γ e t)).2) * (toP e.tau).2)) :=
          (hφ_c.div_const 6).mul ((((continuous_fst.comp hHp).sub (continuous_fst.comp hHm)).mul continuous_const).add
            (((continuous_snd.comp hHp).sub (continuous_snd.comp hHm)).mul continuous_const))
        exact intervalIntegral.integral_sub (hq_c.intervalIntegrable 0 1) (hJ_c.intervalIntegrable 0 1)
      rw [← hL, ← hR]; exact hcomb
    -- Pointwise surplus lower bound on I_quad
    have hquad_ge : flowSmooth + (1 / 32) * surplus - I_wprime ≤ I_quad := by
      dsimp only [flowSmooth, surplus, I_wprime, I_quad]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum; intro e _
      let z0 : ℝ := (uReal p 0 e.cPlus - uReal p 0 e.cMinus) / e.ell
      have hdu_eq_end : deltaU (uReal p 0) e 0 e.ell = uReal p 0 e.cPlus - uReal p 0 e.cMinus := by
        unfold deltaU edgePt
        have h1 : e.cMinus + e.ell • e.tau = e.cPlus := by
          unfold VoronoiEdge.tau
          rw [smul_smul, mul_inv_cancel₀ e.ell_pos.ne', one_smul, add_sub_cancel]
        simp [h1]
      have hz0_abs : |z0| ≤ 1 := by
        dsimp only [z0]; rw [abs_div, abs_of_pos e.ell_pos, div_le_one e.ell_pos, ← hdu_eq_end]
        simpa using abs_deltaU_uReal_le hlf hcov hA e (le_refl 0) e.ell_pos.le (le_refl e.ell)
      have hz0_lo : -1 ≤ z0 := (abs_le.mp hz0_abs).1
      have hz0_hi : z0 ≤ 1 := (abs_le.mp hz0_abs).2
      have hsegS : segS (uReal p 0) e 0 e.ell = e.a * e.ell * (theta e ^ 2 + (1 - z0)) := by
        rw [segS_eq_mul (uReal p 0) e e.ell_pos.le, hdu_eq_end]
        dsimp only [z0]; field_simp [e.ell_pos.ne']; ring
      have hγ_eq : ∀ t, γ e t = toP (γP e t) := fun t => by simp [γ, γP, toP_add, toP_sub]
      have hγP_c : Continuous (γP e) := by unfold γP; fun_prop
      have ⟨hg_c, _, _, _, hχ_c, _, _, _, hw_c, hw'_c, _, _⟩ := continuous_profile6_parts hd
      have hc0 : Continuous (fun t => γP e t 0) :=
        (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp hγP_c)
      have hc1 : Continuous (fun t => γP e t 1) :=
        (continuous_apply 1).comp ((PiLp.continuous_ofLp 2 _).comp hγP_c)
      have hw_ne : ∀ t, w6 d (γP e t 0) ≠ 0 := fun _ => (w6_pos (by linarith)).ne'
      have hξ_c : Continuous (fun t => γP e t 1 / w6 d (γP e t 0)) := hc1.div (hw_c.comp hc0) hw_ne
      have hrho_c : Continuous (fun t => rho6 d (γP e t)) := by
        unfold rho6; exact (hg_c.comp hξ_c).div (hw_c.comp hc0) hw_ne
      have hb_only_c : Continuous (fun t => b6 d e.normal (γP e t)) := by
        unfold b6; exact continuous_const.sub ((hξ_c.mul (hw'_c.comp hc0)).mul continuous_const)
      have hcr_c : Continuous (fun t => chi6 d (γP e t 0) * rho6 d (γP e t)) :=
        (hχ_c.comp hc0).mul hrho_c
      have hb_c : Continuous (fun t => chi6 d (γP e t 0) * rho6 d (γP e t) * b6 d e.normal (γP e t)) :=
        hcr_c.mul hb_only_c
      have hw_term_c : Continuous (fun t => chi6 d (γP e t 0) * rho6 d (γP e t) * (32 * w6' d (γP e t 0) ^ 2)) :=
        hcr_c.mul (continuous_const.mul ((hw'_c.comp hc0).pow 2))
      have hunit : e.normal 0 ^ 2 + e.normal 1 ^ 2 = 1 := by
        have hsq : ‖e.normal‖ ^ 2 = 1 := by rw [e.norm_normal]; norm_num
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
        simpa [Real.norm_eq_abs, sq_abs] using hsq
      have hq_c : Continuous (fun t => e.ell * (T6_sym d (γ e t)).quad (toP e.normal)) := by
        have heq : ∀ t, (T6_sym d (γ e t)).quad (toP e.normal) =
            (chi6 d (γP e t 0) * rho6 d (γP e t) / Real.sqrt 2) * (b6 d e.normal (γP e t) ^ 2 + 1 / 2) := by
          intro t; rw [hγ_eq t]; exact T6_sym_quad_unit d e.normal (γP e t) hunit
        simp_rw [heq]
        exact continuous_const.mul ((hcr_c.div_const _).mul ((hb_only_c.pow 2).add continuous_const))
      have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          (uReal p 0 e.cPlus - uReal p 0 e.cMinus) * (chi6 d (γP e t 0) * rho6 d (γP e t) * b6 d e.normal (γP e t)) +
          (1 / 32) * (e.ell * (theta e ^ 2 + (1 - z0)) * (chi6 d (γP e t 0) * rho6 d (γP e t))) -
          e.ell * (chi6 d (γP e t 0) * rho6 d (γP e t) * (32 * w6' d (γP e t 0) ^ 2)) ≤
          e.ell * (T6_sym d (γ e t)).quad (toP e.normal) := by
        intro t _
        rw [hγ_eq t]
        by_cases hy : |γP e t 1| ≤ w6 d (γP e t 0)
        · have h18 := T6_sym_quad_ge_surplus (by linarith) e hy hz0_lo hz0_hi
          have hmul := mul_le_mul_of_nonneg_left h18 e.ell_pos.le
          have hdu_eq : uReal p 0 e.cPlus - uReal p 0 e.cMinus = e.ell * z0 := by
            dsimp only [z0]; field_simp [e.ell_pos.ne']
          rw [hdu_eq]; linarith
        · have hrho0 : rho6 d (γP e t) = 0 := by
            unfold rho6
            have hge : 1 ≤ |γP e t 1 / w6 d (γP e t 0)| := by
              rw [abs_div, abs_of_pos (w6_pos (by linarith)), one_le_div (w6_pos (by linarith))]
              exact le_of_not_ge hy
            rw [g6_eq_zero_of_one_le hge, zero_div]
          have hT0 : T6_sym d (toP (γP e t)) = ⟨0, 0, 0⟩ :=
            (fields6_zero_outside hd (toP (γP e t)) (Or.inr (le_of_not_ge hy))).1
          simp [hrho0, hT0, Sym2x2.quad]
      have h1_int : IntervalIntegrable (fun u =>
          (uReal p 0 e.cPlus - uReal p 0 e.cMinus) *
            (chi6 d (γP e u 0) * rho6 d (γP e u) * b6 d e.normal (γP e u))) volume 0 1 :=
        (hb_c.const_mul _).intervalIntegrable 0 1
      have h2_int : IntervalIntegrable (fun u =>
          (1 / 32) * (e.ell * (theta e ^ 2 + (1 - z0))) *
            (chi6 d (γP e u 0) * rho6 d (γP e u))) volume 0 1 :=
        (hcr_c.const_mul _).intervalIntegrable 0 1
      have h3_int : IntervalIntegrable (fun u =>
          e.ell * (chi6 d (γP e u 0) * rho6 d (γP e u) * (32 * w6' d (γP e u 0) ^ 2))) volume 0 1 :=
        (hw_term_c.const_mul _).intervalIntegrable 0 1
      have hLHS_int := intervalIntegral.integral_mono_on (by norm_num)
        ((h1_int.add h2_int).sub h3_int)
        (hq_c.intervalIntegrable (μ := volume) 0 1)
        (fun t ht => by have := hpt t ht; linarith)
      rw [intervalIntegral.integral_sub (h1_int.add h2_int) h3_int,
        intervalIntegral.integral_add h1_int h2_int,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at hLHS_int
      have hmul := mul_le_mul_of_nonneg_left hLHS_int e.a_pos.le
      rw [hsegS]; linarith
    -- Gather all 5 bounds
    have htrace := sum_trace_realDualPolygon_le p hlf hcov hd V hV_real
    have hgrad := (le_abs_self I_grad).trans (abs_sum_cubicField45_grad_phi6_le p hlf hcov hd V hV_real)
    have hweak := (Finset.sum_le_sum fun c _ => le_abs_self _).trans
      (sum_vertex_weak_error_le p hlf hcov hd hA prof.W hW_pos hW V hV_real)
    have hjump : I_jump ≤ _ := (le_abs_self I_jump).trans <| by
      have hthis := sum_edge_cubic_jump45_le p hlf hcov hd hA prof.W hW_pos hW
      have hstep : |I_jump| ≤ ∑ e ∈ E, e.a * |∫ t in (0 : ℝ)..1,
          (phi6_prod d (γ e t) / 6) *
            (((cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus) (γ e t)).1 -
                (cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus) (γ e t)).1) * (toP e.tau).1 +
             ((cubicFieldAt45 (toP e.cPlus) (nearestDist p hlf hcov e.cPlus) (γ e t)).2 -
                (cubicFieldAt45 (toP e.cMinus) (nearestDist p hlf hcov e.cMinus) (γ e t)).2) * (toP e.tau).2)| := by
        dsimp only [I_jump]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
        rw [abs_mul, abs_of_pos e.a_pos]
      exact hstep.trans hthis
    have hwprime := sum_wprime_error_le p hlf hcov hd E
    dsimp only [C_weak, C_abs, C_wprime, C_B_v, C_B_e, C_A_v, C_A_e, C_w_v, C_w_e, C₄, C_rect, C_L,
      c₁, c₂, S16, S14, S65] at *
    linarith

end FejesToth.FinalClosure

/-- **Main Theorem (Fejes Tóth, 2011 — doubly covered plane)**:
unconditional linear upper bound with slope `√2` and absolute constant `K`. -/
theorem FejesToth.main : FejesToth.MainStatement.{u} :=
  FejesToth.MainChain.mainStatement_of_largeDistFlowEstimate
    FejesToth.FinalClosure.real_largeDistFlowEstimate
