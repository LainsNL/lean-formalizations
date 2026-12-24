module

public import FejesToth.CountableAuxSites
public import FejesToth.CountableFlowTransfer

@[expose] public section

set_option linter.unusedVariables false

/-!
# Independent Theorem 1: Uniform Sharp `√2`-Bound on `Y_F` (`FiniteForbiddenBoundStatement`)

Combines:
- `CountableAuxSites` (locally finite rescaled auxiliary sites `auxSite`, scale `1 + η`,
  shrinkage `β = η / (1 + η)`, Voronoi skeleton & safe balls in `avoidFinset p F`,
  rescaled intrinsic potential `auxScaledDist`),
- `CountableCaps.uniform_coarse_bound_avoidFinset` (coarse bound `C₁ = 40000`, handles
  short distances `dist P Q ≤ 110` and supplies uniform endpoint growth bounds),
- `CountableStage1Transfer.countableStage1_normalized_estimate` (parametrized analytic estimate with explicit constants independent of `p, F, η, P, Q`).

Proves `theorem FejesToth.finite_forbidden_bound : FejesToth.FiniteForbiddenBoundStatement`.
-/

open MeasureTheory
open scoped ENNReal RealInnerProductSpace BigOperators Classical

namespace FejesToth

open FejesToth.CountableStage1Transfer
open FejesToth.SmoothProfileC6

/-! ### 1. Rigid isometry invariance of `setIntrinsicDist` on `avoidFinset` -/

private lemma eVariationOn_comp_isometry {f : Plane → Plane} (hf : Isometry f)
    {A B : Plane} (γ : Path A B) :
    eVariationOn (fun t : unitInterval => f (γ t)) Set.univ =
      eVariationOn (fun t : unitInterval => γ t) Set.univ := by
  unfold eVariationOn
  refine iSup_congr fun p => Finset.sum_congr rfl fun i _ => hf.edist_eq _ _

private lemma setIntrinsicDist_avoidFinset_comp_isometryEquiv
    (e : Plane ≃ᵢ Plane) (p : ℕ → Plane) (F : Finset ℕ) (P Q : Plane) :
    setIntrinsicDist (avoidFinset (fun i => e (p i)) F) (e P) (e Q) =
      setIntrinsicDist (avoidFinset p F) P Q := by
  have hmem_ball : ∀ (i : ℕ) (x : Plane),
      e x ∈ Metric.closedBall (e (p i)) 1 ↔ x ∈ Metric.closedBall (p i) 1 := by
    intro i x
    simp only [Metric.mem_closedBall, e.dist_eq]
  have hsingly : ∀ (i : ℕ) (x : Plane),
      singlyCovered (fun k => e (p k)) i (e x) ↔ singlyCovered p i x := by
    intro i x
    simp only [singlyCovered, hmem_ball]
  have havoid : ∀ x : Plane,
      e x ∈ avoidFinset (fun k => e (p k)) F ↔ x ∈ avoidFinset p F := by
    intro x
    simp only [avoidFinset, Set.mem_ofPred_eq, hsingly]
  apply le_antisymm
  · refine le_iInf fun γ => le_iInf fun hγ => ?_
    let γ' : Path (e P) (e Q) := γ.map e.continuous
    have hγ' : ∀ t : unitInterval, γ' t ∈ avoidFinset (fun k => e (p k)) F := fun t =>
      (havoid (γ t)).mpr (hγ t)
    have hvar : eVariationOn (fun t : unitInterval => γ' t) Set.univ =
        eVariationOn (fun t : unitInterval => γ t) Set.univ :=
      eVariationOn_comp_isometry e.isometry γ
    exact (iInf₂_le γ' hγ').trans_eq hvar
  · refine le_iInf fun γ' => le_iInf fun hγ' => ?_
    let γ : Path P Q :=
      { toFun := fun t => e.symm (γ' t)
        continuous_toFun := e.symm.continuous.comp γ'.continuous
        source' := by simp [γ'.source]
        target' := by simp [γ'.target] }
    have hγ : ∀ t : unitInterval, γ t ∈ avoidFinset p F := fun t => by
      have h1 := hγ' t
      have h2 : e (γ t) = γ' t := e.apply_symm_apply (γ' t)
      exact (havoid (γ t)).mp (h2.symm ▸ h1)
    have hvar : eVariationOn (fun t : unitInterval => γ t) Set.univ =
        eVariationOn (fun t : unitInterval => γ' t) Set.univ :=
      eVariationOn_comp_isometry e.symm.isometry γ'
    exact (iInf₂_le γ hγ).trans_eq hvar

/-- Construct an orientation-preserving rigid isometry `e : Plane ≃ᵢ Plane`
mapping `P ↦ 0` and `Q ↦ !₂[dist P Q, 0]` when `P ≠ Q`. -/
private noncomputable def normalizeEndpointsIsometry {P Q : Plane} (hPQ : P ≠ Q) :
    Plane ≃ᵢ Plane := by
  let d : ℝ := dist P Q
  have hd_pos : 0 < d := dist_pos.mpr hPQ
  let e₁ : Plane := d⁻¹ • (Q - P)
  have he₁_norm : ‖e₁‖ = 1 := by
    dsimp only [e₁]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos),
      ← dist_eq_norm, dist_comm Q P]
    exact inv_mul_cancel₀ hd_pos.ne'
  let e₂ : Plane := rot90 e₁
  have he₂_norm : ‖e₂‖ = 1 := by
    dsimp only [e₂]; rw [norm_rot90, he₁_norm]
  have he₁e₂ : inner ℝ e₁ e₂ = 0 := inner_rot90_self e₁
  have he₂e₁ : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact he₁e₂
  have he₁_inner : inner ℝ e₁ e₁ = 1 := by
    rw [real_inner_self_eq_norm_sq, he₁_norm, one_pow]
  have he₂_inner : inner ℝ e₂ e₂ = 1 := by
    rw [real_inner_self_eq_norm_sq, he₂_norm, one_pow]
  let lin : Plane → Plane := fun v => (v 0) • e₁ + (v 1) • e₂
  have hlin_sub : ∀ v w : Plane, lin (v - w) = lin v - lin w := fun v w => by
    dsimp only [lin]; simp only [PiLp.sub_apply, sub_smul]; abel
  have hlin_inner : ∀ v w : Plane, inner ℝ (lin v) (lin w) = inner ℝ v w := fun v w => by
    have h1 : inner ℝ ((v 0) • e₁) ((w 0) • e₁) = v 0 * w 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, he₁_inner]; ring
    have h2 : inner ℝ ((v 0) • e₁) ((w 1) • e₂) = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, he₁e₂]; ring
    have h3 : inner ℝ ((v 1) • e₂) ((w 0) • e₁) = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, he₂e₁]; ring
    have h4 : inner ℝ ((v 1) • e₂) ((w 1) • e₂) = v 1 * w 1 := by
      rw [real_inner_smul_left, real_inner_smul_right, he₂_inner]; ring
    change inner ℝ ((v 0) • e₁ + (v 1) • e₂) ((w 0) • e₁ + (w 1) • e₂) = inner ℝ v w
    rw [inner_add_left, inner_add_right, inner_add_right, h1, h2, h3, h4]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two]; ring
  have hlin_norm : ∀ v : Plane, ‖lin v‖ = ‖v‖ := fun v => by
    have hsq : ‖lin v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hlin_inner]
    nlinarith [norm_nonneg (lin v), norm_nonneg v]
  let T : Plane → Plane := fun x => WithLp.toLp 2 ![inner ℝ (x - P) e₁, inner ℝ (x - P) e₂]
  let Tinv : Plane → Plane := fun y => P + lin y
  have hT_left : ∀ x : Plane, Tinv (T x) = x := fun x => by
    have h := plane_orthonormal_decomp he₁_norm (x - P)
    have hsub : Tinv (T x) - P = x - P := by
      simp only [Tinv, T, lin, Matrix.cons_val_zero, Matrix.cons_val_one, e₂, add_sub_cancel_left]
      have h1 : inner ℝ (x - P) e₁ = inner ℝ e₁ (x - P) := real_inner_comm _ _
      have h2 : inner ℝ (x - P) (rot90 e₁) = inner ℝ (rot90 e₁) (x - P) := real_inner_comm _ _
      rw [h1, h2]
      exact h.symm
    calc Tinv (T x) = (Tinv (T x) - P) + P := by abel
      _ = (x - P) + P := by rw [hsub]
      _ = x := by abel
  have hT_right : ∀ y : Plane, T (Tinv y) = y := fun y => by
    have hye₁ : inner ℝ (lin y) e₁ = y 0 := by
      have h1 : inner ℝ ((y 0) • e₁) e₁ = y 0 := by
        rw [real_inner_smul_left, he₁_inner]; ring
      have h2 : inner ℝ ((y 1) • e₂) e₁ = 0 := by
        rw [real_inner_smul_left, he₂e₁]; ring
      change inner ℝ ((y 0) • e₁ + (y 1) • e₂) e₁ = y 0
      rw [inner_add_left, h1, h2, add_zero]
    have hye₂ : inner ℝ (lin y) e₂ = y 1 := by
      have h1 : inner ℝ ((y 0) • e₁) e₂ = 0 := by
        rw [real_inner_smul_left, he₁e₂]; ring
      have h2 : inner ℝ ((y 1) • e₂) e₂ = y 1 := by
        rw [real_inner_smul_left, he₂_inner]; ring
      change inner ℝ ((y 0) • e₁ + (y 1) • e₂) e₂ = y 1
      rw [inner_add_left, h1, h2, zero_add]
    ext i; fin_cases i
    · simp only [T, Tinv, add_sub_cancel_left]; exact hye₁
    · simp only [T, Tinv, add_sub_cancel_left]; exact hye₂
  have hTinv_dist : ∀ a b : Plane, dist (Tinv a) (Tinv b) = dist a b := fun a b => by
    rw [dist_eq_norm, dist_eq_norm]
    have : Tinv a - Tinv b = lin (a - b) := by
      dsimp only [Tinv]; rw [show P + lin a - (P + lin b) = lin a - lin b by abel, ← hlin_sub]
    rw [this, hlin_norm]
  have hT_dist : ∀ a b : Plane, dist (T a) (T b) = dist a b := fun a b => by
    have h := hTinv_dist (T a) (T b)
    rw [hT_left, hT_left] at h
    exact h.symm
  exact
    { toFun := T
      invFun := Tinv
      left_inv := hT_left
      right_inv := hT_right
      isometry_toFun := Isometry.of_dist_eq hT_dist }

private lemma normalizeEndpointsIsometry_apply_left {P Q : Plane} (hPQ : P ≠ Q) :
    normalizeEndpointsIsometry hPQ P = 0 := by
  ext i; fin_cases i <;>
    simp [normalizeEndpointsIsometry, sub_self, inner_zero_left]

private lemma normalizeEndpointsIsometry_apply_right {P Q : Plane} (hPQ : P ≠ Q) :
    normalizeEndpointsIsometry hPQ Q = WithLp.toLp 2 ![dist P Q, 0] := by
  have hd_pos : 0 < dist P Q := dist_pos.mpr hPQ
  ext i; fin_cases i
  · change inner ℝ (Q - P) ((dist P Q)⁻¹ • (Q - P)) = dist P Q
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, ← dist_eq_norm', dist_comm]
    field_simp [hd_pos.ne']
  · change inner ℝ (Q - P) (rot90 ((dist P Q)⁻¹ • (Q - P))) = 0
    set v : Plane := (dist P Q)⁻¹ • (Q - P)
    have hsmul : Q - P = dist P Q • v := by
      dsimp only [v]
      rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
    rw [hsmul, real_inner_smul_left, inner_rot90_self, mul_zero]

/-! ### 2. Extended rescaled potential `uExt` satisfying the parametric hypotheses -/

/-- Extended rescaled intrinsic potential on `ℝ²`: agrees with `auxScaledDist` whenever
`auxScale η • z ∈ avoidFinset p F`, and uses a bounded clamp outside `avoidFinset p F`
so that `CoarseBound` holds uniformly at both `0` and `B'` for every `z : Plane`. -/
private noncomputable def uExt (p : ℕ → Plane) (F : Finset ℕ) (η C₁ : ℝ)
    (B' z : Plane) : ℝ :=
  if auxScale η • z ∈ avoidFinset p F then
    auxScaledDist p F η 0 z
  else
    min (auxScaledDist p F η 0 B') (C₁ * (1 + dist (0 : Plane) z))

private lemma edgePt_mem_segment_of_le {S : Set Plane} (e : VoronoiEdge S)
    {t : ℝ} (ht0 : 0 ≤ t) (htl : t ≤ e.ell) :
    edgePt e t ∈ segment ℝ e.cMinus e.cPlus := by
  have hell_pos : 0 < e.ell := dist_pos.mpr e.hc_ne
  refine ⟨1 - t / e.ell, t / e.ell, ?_, ?_, ?_, ?_⟩
  · have : t / e.ell ≤ 1 := (div_le_one hell_pos).mpr htl
    linarith
  · exact div_nonneg ht0 hell_pos.le
  · ring
  · unfold edgePt VoronoiEdge.tau VoronoiEdge.ell
    rw [div_eq_mul_inv]
    simp only [sub_smul, one_smul, smul_sub, smul_smul]
    abel

private lemma dist_edgePt_eq {S : Set Plane} (e : VoronoiEdge S) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    dist (edgePt e t₂) (edgePt e t₁) = t₂ - t₁ := by
  have hnorm_tau : ‖e.tau‖ = 1 := by
    have hell_pos : 0 < dist e.cMinus e.cPlus := dist_pos.mpr e.hc_ne
    unfold VoronoiEdge.tau VoronoiEdge.ell
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hell_pos),
      ← dist_eq_norm, dist_comm e.cPlus e.cMinus, inv_mul_cancel₀ hell_pos.ne']
  rw [dist_eq_norm]
  unfold edgePt
  have hsub : e.cMinus + t₂ • e.tau - (e.cMinus + t₁ • e.tau) = (t₂ - t₁) • e.tau := by
    rw [sub_smul]; abel
  rw [hsub, norm_smul, hnorm_tau, mul_one, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h)]

private lemma uExt_edgeLip1 (p : ℕ → Plane)
    (hcov : ∀ x : Plane, ∃ i : ℕ, x ∈ Metric.closedBall (p i) 1)
    (F : Finset ℕ) {η C₁ : ℝ} (hη : 0 < η)
    (h0 : (0 : Plane) ∈ avoidFinset p F) (B' : Plane) :
    EdgeLip1 (auxSite p hcov F η) (uExt p F η C₁ B') := by
  intro e t₁ t₂ ht₁ ht₁₂ ht₂
  let q := auxSite p hcov F η
  have hseg_avoid : ∀ w ∈ segment ℝ e.cMinus e.cPlus, auxScale η • w ∈ avoidFinset p F := by
    intro w hw
    rw [← e.cell_inter_eq] at hw
    rcases e.hpS with ⟨a, ha⟩
    rcases e.hqS with ⟨b, hb⟩
    have hab : a ≠ b := by
      intro h; apply e.hpq; rw [← ha, ← hb, h]
    have hmin : ∀ c : auxIdx p hcov F η, dist w (q a) ≤ dist w (q c) := by
      intro c
      have hmem : q c ∈ sites q := ⟨c, rfl⟩
      have hwa : w ∈ voronoiCell (sites q) (q a) := by
        dsimp only [q]; rw [ha]; exact hw.1
      exact hwa (q c) hmem
    have heq : dist w (q a) = dist w (q b) := by
      have h1 : dist w (q a) ≤ dist w (q b) := hmin b
      have hwb : w ∈ voronoiCell (sites q) (q b) := by
        dsimp only [q]; rw [hb]; exact hw.2
      have h2 : dist w (q b) ≤ dist w (q a) := hwb (q a) ⟨a, rfl⟩
      exact le_antisymm h1 h2
    exact auxSites_voronoi_edge_subset_avoidFinset p hcov F hη hab hmin heq
  have hpt1 : edgePt e t₁ ∈ segment ℝ e.cMinus e.cPlus :=
    edgePt_mem_segment_of_le e ht₁ (ht₁₂.trans ht₂)
  have hpt2 : edgePt e t₂ ∈ segment ℝ e.cMinus e.cPlus :=
    edgePt_mem_segment_of_le e (ht₁.trans ht₁₂) ht₂
  unfold deltaU uExt
  simp only [hseg_avoid _ hpt2, hseg_avoid _ hpt1, ↓reduceIte]
  have hlip := auxScaledDist_abs_sub_le_dist_of_convex p hcov F hη h0
    (convex_segment e.cMinus e.cPlus) hseg_avoid hpt2 hpt1
  rwa [dist_edgePt_eq e ht₁₂] at hlip

private lemma uExt_safeSquareLip1 (p : ℕ → Plane)
    (hcov : ∀ x : Plane, ∃ i : ℕ, x ∈ Metric.closedBall (p i) 1)
    (F : Finset ℕ) {η C₁ : ℝ} (hη : 0 < η)
    (h0 : (0 : Plane) ∈ avoidFinset p F) (B' : Plane) :
    SafeSquareLip1 (auxSite p hcov F η) (auxBeta η) (uExt p F η C₁ B') := by
  intro o e₁ e₂ hf r _ _ hsub
  have hsq_avoid : ∀ w ∈ rotSquare o e₁ e₂ (8 * r), auxScale η • w ∈ avoidFinset p F := by
    intro w hw
    rcases hsub w hw with ⟨a, b, hab_site, ha, hb⟩
    have hab : a ≠ b := fun h => hab_site (congrArg _ h)
    exact auxSites_safe_ball_mem_avoidFinset p hcov F hη hab
      (Metric.mem_closedBall.mp ha) (Metric.mem_closedBall.mp hb)
  have hconv : Convex ℝ (rotSquare o e₁ e₂ (8 * r)) := convex_rotSquare o e₁ e₂ (8 * r)
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  unfold uExt
  simp only [hsq_avoid x hx, hsq_avoid y hy, ↓reduceIte]
  exact auxScaledDist_abs_sub_le_dist_of_convex p hcov F hη h0 hconv hsq_avoid hx hy

/-! ### 3. Main Theorem 1: `FejesToth.finite_forbidden_bound` -/

set_option maxHeartbeats 800000 in
theorem finite_forbidden_bound : FiniteForbiddenBoundStatement := by
  obtain ⟨C₁, hC₁_pos, hC₁_coarse⟩ := auxScaledDist_coarse_endpoint_bounds
  -- Explicit constants depending ONLY on `C₁` (independent of `p, F, P, Q`):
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
  let C_end : ℝ := 12 * C₁ + 2 * (8448 * 384 * 21 * 125 * 195 * 20)
  let C_0 : ℝ := C_weak + C_wprime + C_abs + C_end
  let C_beta : ℝ := 1729 * C_A_v
  have hS16_nn : 0 ≤ S16 := tsum_nonneg fun n => Real.rpow_nonneg (by positivity) _
  have hS14_nn : 0 ≤ S14 := tsum_nonneg fun n => Real.rpow_nonneg (by positivity) _
  have hS65_nn : 0 ≤ S65 := tsum_nonneg fun n => Real.rpow_nonneg (by positivity) _
  have hCL_pos : 0 < C_L := by positivity
  have hCrect_pos : 0 < C_rect := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hC4_pos : 0 < C₄ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hCAv_pos : 0 < C_A_v := mul_pos (by positivity) hC4_pos
  have hc1_pos : 0 < c₁ := by positivity
  have hc2_pos : 0 < c₂ := div_pos c6_pos (by positivity)
  have hCBv_pos : 0 < C_B_v := by positivity
  have hCAe_pos : 0 < C_A_e := by positivity
  have hCBe_pos : 0 < C_B_e := by positivity
  have hCweak_pos : 0 < C_weak := by positivity
  have hCabs_pos : 0 < C_abs := by positivity
  have hCwprime_pos : 0 < C_wprime := by positivity
  have hCend_pos : 0 < C_end := by positivity
  have hC0_pos : 0 < C_0 := by positivity
  have hCbeta_pos : 0 < C_beta := by positivity
  -- Choose the uniform constant `C`:
  obtain ⟨C₁', hC₁'_pos, hC₁'_unif⟩ := uniform_coarse_bound_avoidFinset
  let C : ℝ := max (111 * C₁') (2 * (C_0 + C_beta))
  have hC_nn : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  refine ⟨C, hC_nn, fun p hcov F P Q hP hQ => ?_⟩
  by_cases hd_le : dist P Q ≤ 110
  · -- Short-distance regime (`dist P Q ≤ 110`): direct from `uniform_coarse_bound_avoidFinset`.
    have h1 := hC₁'_unif p hcov F P Q hP hQ
    have h2 : C₁' * (1 + dist P Q) ≤ Real.sqrt 2 * dist P Q + C := by
      have hC_ge : 111 * C₁' ≤ C := le_max_left _ _
      have hsq2 : 0 ≤ Real.sqrt 2 * dist P Q := mul_nonneg (Real.sqrt_nonneg _) dist_nonneg
      nlinarith
    exact h1.trans (ENNReal.ofReal_le_ofReal h2)
  · -- Long-distance regime (`dist P Q > 110`): normalize `(P, Q)` to `(0, !₂[d, 0])`.
    have hd_gt : 110 < dist P Q := lt_of_not_ge hd_le
    let d : ℝ := dist P Q
    have hPQ : P ≠ Q := fun h => by
      have : dist P Q = 0 := by rw [h, dist_self]
      linarith
    let e := normalizeEndpointsIsometry hPQ
    let p' : ℕ → Plane := fun i => e (p i)
    have hcov' : ∀ x : Plane, ∃ i : ℕ, x ∈ Metric.closedBall (p' i) 1 := by
      intro x
      obtain ⟨i, hi⟩ := hcov (e.symm x)
      refine ⟨i, ?_⟩
      rw [Metric.mem_closedBall] at hi ⊢
      have hdist := e.dist_eq (e.symm x) (p i)
      rw [e.apply_symm_apply] at hdist
      dsimp only [p']
      rwa [hdist]
    have heP : e P = 0 := normalizeEndpointsIsometry_apply_left hPQ
    have heQ : e Q = WithLp.toLp 2 ![d, 0] := normalizeEndpointsIsometry_apply_right hPQ
    have h0_mem : (0 : Plane) ∈ avoidFinset p' F := by
      rw [← heP]
      intro i hi hsing
      apply hP i hi
      refine ⟨?_, fun k hk hmem => hsing.2 k hk ?_⟩
      · have h1 := hsing.1
        rw [Metric.mem_closedBall, e.dist_eq] at h1
        exact Metric.mem_closedBall.mpr h1
      · rw [Metric.mem_closedBall, e.dist_eq]
        exact Metric.mem_closedBall.mp hmem
    have hB_mem : WithLp.toLp 2 ![d, 0] ∈ avoidFinset p' F := by
      rw [← heQ]
      intro i hi hsing
      apply hQ i hi
      refine ⟨?_, fun k hk hmem => hsing.2 k hk ?_⟩
      · have h1 := hsing.1
        rw [Metric.mem_closedBall, e.dist_eq] at h1
        exact Metric.mem_closedBall.mpr h1
      · rw [Metric.mem_closedBall, e.dist_eq]
        exact Metric.mem_closedBall.mp hmem
    -- Reduce goal to `setIntrinsicDist (avoidFinset p' F) 0 !₂[d, 0]`.
    rw [← setIntrinsicDist_avoidFinset_comp_isometryEquiv e p F P Q, heP, heQ]
    -- Choose `η = min (1 / 20) (1 / (1 + d))` so that `η < 1 / 10`, `d' = d / (1 + η) > 100`,
    -- and `β * (d' + 1) ≤ 1`.
    let η : ℝ := min (1 / 20) (1 / (1 + d))
    have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
    have hη_le_20 : η ≤ 1 / 20 := min_le_left _ _
    have hη_lt_10 : η < 1 / 10 := lt_of_le_of_lt hη_le_20 (by norm_num)
    have hη_le_inv : η ≤ 1 / (1 + d) := min_le_right _ _
    let R : ℝ := auxScale η
    have hR_pos : 0 < R := auxScale_pos hη_pos
    have hR_ge1 : 1 ≤ R := auxScale_ge_one hη_pos
    have hR_le : R ≤ 21 / 20 := by
      dsimp only [R, auxScale]; linarith
    let β : ℝ := auxBeta η
    have hβ_nn : 0 ≤ β := by
      dsimp only [β, auxBeta]; exact div_nonneg hη_pos.le hR_pos.le
    have hβ_le_η : β ≤ η := by
      dsimp only [β, auxBeta]
      exact div_le_self hη_pos.le hR_ge1
    have hβ_le : β ≤ 1 / 10 := hβ_le_η.trans hη_lt_10.le
    let d' : ℝ := R⁻¹ * d
    have hd'_gt : 100 < d' := by
      dsimp only [d']
      rw [inv_mul_eq_div, lt_div_iff₀ hR_pos]
      nlinarith
    have hβ_prod : β * (d' + 1) ≤ 1 := by
      have hd'_le : d' ≤ d := by
        dsimp only [d']
        have hinv_le : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR_ge1
        calc R⁻¹ * d ≤ 1 * d := mul_le_mul_of_nonneg_right hinv_le (by linarith)
          _ = d := one_mul d
      calc β * (d' + 1) ≤ η * (d + 1) :=
            mul_le_mul hβ_le_η (by linarith) (by linarith) hη_pos.le
        _ ≤ (1 / (1 + d)) * (d + 1) :=
            mul_le_mul_of_nonneg_right hη_le_inv (by linarith)
        _ = 1 := by field_simp [show (1 + d) ≠ 0 by linarith]; ring
    let B : Plane := WithLp.toLp 2 ![d, 0]
    let B' : Plane := WithLp.toLp 2 ![d', 0]
    have hB'_eq : R⁻¹ • B = B' := by
      ext i; fin_cases i <;> simp [B, B', d']
    have hRB' : R • B' = B := by
      rw [← hB'_eq, smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul]
    let q := auxSite p' hcov' F η
    let u := uExt p' F η C₁ B'
    have hlf_q : LocallyFinite (fun i => Metric.closedBall (q i) 1) :=
      auxSites_locallyFinite p' hcov' F hη_pos
    have hcov_q : ∀ x : Plane, ∃ i, x ∈ Metric.closedBall (q i) 1 :=
      auxSites_covering p' hcov' F hη_pos
    have hu_edge : EdgeLip1 q u := uExt_edgeLip1 p' hcov' F hη_pos h0_mem B'
    have hu_safe : SafeSquareLip1 q β u := uExt_safeSquareLip1 p' hcov' F hη_pos h0_mem B'
    -- Values of `u` at `0` and `B'`:
    have hR0 : R • (0 : Plane) = 0 := smul_zero R
    have h0_val : auxScaledDist p' F η 0 0 = 0 := by
      unfold auxScaledDist
      rw [hR0, setIntrinsicDist_self h0_mem, ENNReal.toReal_zero, mul_zero]
    have hu0 : u 0 = 0 := by
      dsimp only [u, uExt]
      simp only [show auxScale η • (0 : Plane) ∈ avoidFinset p' F by rwa [hR0], ↓reduceIte]
      exact h0_val
    have huB' : u B' = auxScaledDist p' F η 0 B' := by
      dsimp only [u, uExt]
      simp only [show auxScale η • B' ∈ avoidFinset p' F by rwa [hRB'], ↓reduceIte]
    have huB'_nn : 0 ≤ auxScaledDist p' F η 0 B' := by
      unfold auxScaledDist
      exact mul_nonneg (inv_nonneg.mpr hR_pos.le) ENNReal.toReal_nonneg
    have huB'_le : auxScaledDist p' F η 0 B' ≤ C₁ * (1 + dist (0 : Plane) B') := by
      have h := (hC₁_coarse p' hcov' F hη_pos hη_lt_10 h0_mem hB_mem
        (by rwa [hRB'])).1
      rw [smul_zero, h0_val, sub_zero, abs_of_nonneg huB'_nn] at h
      exact h
    -- Verify `CoarseBound q u 0 C₁` and `CoarseBound q u B' C₁`:
    have hu_coarse_A : CoarseBound q u 0 C₁ := by
      intro z _
      rw [hu0, sub_zero]
      by_cases hz : auxScale η • z ∈ avoidFinset p' F
      · dsimp only [u, uExt]
        simp only [hz, ↓reduceIte]
        have h := (hC₁_coarse p' hcov' F hη_pos hη_lt_10 h0_mem hB_mem hz).1
        rw [smul_zero, h0_val, sub_zero] at h
        exact h
      · dsimp only [u, uExt]
        simp only [hz, ↓reduceIte]
        have hmin_nn : 0 ≤ min (auxScaledDist p' F η 0 B') (C₁ * (1 + dist (0 : Plane) z)) :=
          le_min huB'_nn (mul_nonneg hC₁_pos.le (by linarith [dist_nonneg (x := (0 : Plane)) (y := z)]))
        rw [abs_of_nonneg hmin_nn]
        exact min_le_right _ _
    have hu_coarse_B : CoarseBound q u B' C₁ := by
      intro z _
      rw [huB']
      by_cases hz : auxScale η • z ∈ avoidFinset p' F
      · dsimp only [u, uExt]
        simp only [hz, ↓reduceIte]
        have h := (hC₁_coarse p' hcov' F hη_pos hη_lt_10 h0_mem hB_mem hz).2
        rw [hB'_eq] at h
        rw [abs_sub_comm, dist_comm]
        exact h
      · dsimp only [u, uExt]
        simp only [hz, ↓reduceIte]
        have hle : min (auxScaledDist p' F η 0 B') (C₁ * (1 + dist (0 : Plane) z)) ≤
            auxScaledDist p' F η 0 B' := min_le_left _ _
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
        rcases le_total (auxScaledDist p' F η 0 B') (C₁ * (1 + dist (0 : Plane) z)) with h1 | h1
        · rw [min_eq_left h1, sub_self]
          exact mul_nonneg hC₁_pos.le (by linarith [dist_nonneg (x := B') (y := z)])
        · rw [min_eq_right h1]
          have htri : dist (0 : Plane) B' ≤ dist (0 : Plane) z + dist z B' :=
            dist_triangle 0 z B'
          rw [dist_comm z B'] at htri
          nlinarith
    -- Apply `countableStage1_normalized_estimate`!
    have hstage1 : u B' - u 0 ≤ Real.sqrt 2 * d' + C_0 + C_beta * β * (d' + 1) :=
      countableStage1_normalized_estimate q hlf_q hcov_q hβ_nn hβ_le
        hC₁_pos.le hd'_gt u hu_edge hu_safe hu_coarse_A hu_coarse_B
    rw [hu0, sub_zero, huB'] at hstage1
    unfold auxScaledDist at hstage1
    rw [hRB'] at hstage1
    -- Multiply both sides by `R = auxScale η > 0`:
    have hreal_bound :
        (setIntrinsicDist (avoidFinset p' F) 0 B).toReal ≤ Real.sqrt 2 * d + C := by
      have h1 : (setIntrinsicDist (avoidFinset p' F) 0 B).toReal ≤
          R * (Real.sqrt 2 * d' + C_0 + C_beta * β * (d' + 1)) := by
        have hm := mul_le_mul_of_nonneg_left hstage1 hR_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hR_pos.ne', one_mul] at hm
      have h2 : R * (Real.sqrt 2 * d') = Real.sqrt 2 * d := by
        dsimp only [d']
        rw [← mul_assoc, mul_comm R (Real.sqrt 2), mul_assoc, ← mul_assoc R R⁻¹ d, mul_inv_cancel₀ hR_pos.ne', one_mul]
      have h3 : C_beta * β * (d' + 1) ≤ C_beta := by
        calc C_beta * β * (d' + 1) = C_beta * (β * (d' + 1)) := by ring
          _ ≤ C_beta * 1 := mul_le_mul_of_nonneg_left hβ_prod hCbeta_pos.le
          _ = C_beta := mul_one C_beta
      have hR_le2 : R ≤ 2 := by linarith
      have hC_ge2 : 2 * (C_0 + C_beta) ≤ C := le_max_right _ _
      calc (setIntrinsicDist (avoidFinset p' F) 0 B).toReal
          ≤ R * (Real.sqrt 2 * d' + C_0 + C_beta * β * (d' + 1)) := h1
        _ = R * (Real.sqrt 2 * d') + R * (C_0 + C_beta * β * (d' + 1)) := by ring
        _ ≤ Real.sqrt 2 * d + R * (C_0 + C_beta) := by
            rw [h2]; nlinarith
        _ ≤ Real.sqrt 2 * d + 2 * (C_0 + C_beta) := by nlinarith
        _ ≤ Real.sqrt 2 * d + C := by linarith
    have hfin := setIntrinsicDist_avoidFinset_ne_top p' hcov' F h0_mem hB_mem
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hreal_bound

end FejesToth
