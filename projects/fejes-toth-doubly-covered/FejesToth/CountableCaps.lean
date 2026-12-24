module

public import FejesToth.CountableReference
public import FejesToth.CountablePath
public import FejesToth.CountableVoronoi
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

open scoped ENNReal BigOperators RealInnerProductSpace
open MeasureTheory Metric Set

namespace FejesToth

/-! ### 1. Helper lemmas on `Plane` coordinates -/

private lemma norm_sq_eq_coords_cap (v : Plane) : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma inner_eq_coords_cap (u v : Plane) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial]
  ring

private lemma dist_lt_dist_iff_inner (z a b : Plane) :
    dist z a < dist z b ↔ ⟪z - midpoint ℝ a b, b - a⟫ < 0 := by
  have hsq : dist z a < dist z b ↔ ‖z - a‖ ^ 2 < ‖z - b‖ ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm]
    exact ⟨fun h => pow_lt_pow_left₀ h (norm_nonneg _) (by norm_num),
      fun h => by nlinarith [norm_nonneg (z - a), norm_nonneg (z - b)]⟩
  rw [hsq, norm_sq_eq_coords_cap, norm_sq_eq_coords_cap, inner_eq_coords_cap]
  have hmid0 : (midpoint ℝ a b) 0 = (a 0 + b 0) / 2 := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
  have hmid1 : (midpoint ℝ a b) 1 = (a 1 + b 1) / 2 := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
  simp only [PiLp.sub_apply, hmid0, hmid1]
  constructor <;> intro h <;> linarith

/-! ### 2. Open convex caps and separation properties -/

/-- Open convex cap associated with disk `i`, finite comparison set `J`, and ball `B(c, b)`. -/
noncomputable def openCap (p : ℕ → Plane) (i : ℕ) (J : Finset ℕ) (c : Plane) (b : ℝ) : Set Plane :=
  Metric.ball c b ∩ ⋂ k ∈ J.erase i, {z : Plane | dist z (p i) < dist z (p k)}

lemma openCap_isOpen (p : ℕ → Plane) (i : ℕ) (J : Finset ℕ) (c : Plane) (b : ℝ) :
    IsOpen (openCap p i J c b) := by
  refine Metric.isOpen_ball.inter ?_
  refine (J.erase i).finite_toSet.isOpen_biInter fun k _ => ?_
  exact isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)

lemma openCap_convex (p : ℕ → Plane) (i : ℕ) (J : Finset ℕ) (c : Plane) (b : ℝ) :
    Convex ℝ (openCap p i J c b) := by
  refine (convex_ball c b).inter (convex_iInter fun k => convex_iInter fun _ => ?_)
  intro x hx y hy a s ha hs hab
  simp only [mem_ofPred_eq, dist_lt_dist_iff_inner] at hx hy ⊢
  have hcomb : a • x + s • y - midpoint ℝ (p i) (p k) =
      a • (x - midpoint ℝ (p i) (p k)) + s • (y - midpoint ℝ (p i) (p k)) := by
    calc a • x + s • y - midpoint ℝ (p i) (p k)
        = a • x + s • y - (a + s) • midpoint ℝ (p i) (p k) := by rw [hab, one_smul]
      _ = a • (x - midpoint ℝ (p i) (p k)) + s • (y - midpoint ℝ (p i) (p k)) := by module
  rw [hcomb, inner_add_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial]
  by_cases ha0 : a = 0
  · have hs1 : s = 1 := by linarith
    simp [ha0, hs1, hy]
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    nlinarith

lemma openCap_subset_ball (p : ℕ → Plane) (i : ℕ) (J : Finset ℕ) (c : Plane) (b : ℝ) :
    openCap p i J c b ⊆ Metric.ball c b :=
  inter_subset_left

lemma closure_openCap_subset_closedBall (p : ℕ → Plane) (i : ℕ) (J : Finset ℕ) (c : Plane) (b : ℝ) :
    closure (openCap p i J c b) ⊆ Metric.closedBall c b :=
  (closure_mono (openCap_subset_ball p i J c b)).trans Metric.closure_ball_subset_closedBall

lemma dist_le_of_mem_closure_openCap (p : ℕ → Plane) (i : ℕ) (J : Finset ℕ) (c : Plane) (b : ℝ)
    {z : Plane} (hz : z ∈ closure (openCap p i J c b)) {k : ℕ} (hk : k ∈ J.erase i) :
    dist z (p i) ≤ dist z (p k) := by
  have hcl : IsClosed {w : Plane | dist w (p i) ≤ dist w (p k)} :=
    isClosed_le (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
  have hsub : openCap p i J c b ⊆ {w : Plane | dist w (p i) ≤ dist w (p k)} := by
    intro w hw
    have hlt : dist w (p i) < dist w (p k) := by
      have := mem_iInter₂.mp hw.2 k hk
      exact this
    exact hlt.le
  exact (closure_minimal hsub hcl) hz

lemma mem_openCap_of_singlyCovered (p : ℕ → Plane) (i : ℕ) (J : Finset ℕ) (c : Plane) (b : ℝ)
    {z : Plane} (hz : singlyCovered p i z) (hball : z ∈ Metric.ball c b) :
    z ∈ openCap p i J c b := by
  refine ⟨hball, mem_iInter₂.mpr fun k hk => ?_⟩
  have hki : k ≠ i := (Finset.mem_erase.mp hk).1
  have h1 : dist z (p i) ≤ 1 := Metric.mem_closedBall.mp hz.1
  have h2 : 1 < dist z (p k) := by
    have := hz.2 k hki
    rwa [Metric.mem_closedBall, not_le] at this
  exact lt_of_le_of_lt h1 h2

lemma closure_openCap_not_singlyCovered_of_mem_erase (p : ℕ → Plane) (i : ℕ) (J : Finset ℕ)
    (c : Plane) (b : ℝ) {z : Plane} (hz : z ∈ closure (openCap p i J c b))
    {k : ℕ} (hk : k ∈ J.erase i) :
    ¬ singlyCovered p k z := by
  intro hsing
  have hle : dist z (p i) ≤ dist z (p k) := dist_le_of_mem_closure_openCap p i J c b hz hk
  have hki : i ≠ k := (Finset.mem_erase.mp hk).1.symm
  have hk1 : dist z (p k) ≤ 1 := Metric.mem_closedBall.mp hsing.1
  have hi1 : 1 < dist z (p i) := by
    have := hsing.2 i hki
    rwa [Metric.mem_closedBall, not_le] at this
  linarith

lemma frontier_openCap_not_singlyCovered_self (p : ℕ → Plane) (i : ℕ) (J : Finset ℕ)
    (c : Plane) (b : ℝ)
    (hball_cov : ∀ z, singlyCovered p i z → z ∈ Metric.closedBall c b → z ∈ Metric.ball c b)
    {z : Plane} (hz : z ∈ frontier (openCap p i J c b)) :
    ¬ singlyCovered p i z := by
  intro hsing
  have hnot : z ∉ openCap p i J c b := by
    have hfr : z ∉ interior (openCap p i J c b) := hz.2
    rwa [(openCap_isOpen p i J c b).interior_eq] at hfr
  have hz_cb : z ∈ Metric.closedBall c b := closure_openCap_subset_closedBall p i J c b hz.1
  exact hnot (mem_openCap_of_singlyCovered p i J c b hsing (hball_cov z hsing hz_cb))

lemma frontier_openCap_avoidFinset (p : ℕ → Plane) (i : ℕ) (J : Finset ℕ)
    (c : Plane) (b : ℝ)
    (hball_cov : ∀ z, singlyCovered p i z → z ∈ Metric.closedBall c b → z ∈ Metric.ball c b)
    {z : Plane} (hz : z ∈ frontier (openCap p i J c b)) :
    z ∈ avoidFinset p J := by
  intro j hj
  by_cases hji : j = i
  · exact hji ▸ frontier_openCap_not_singlyCovered_self p i J c b hball_cov hz
  · exact closure_openCap_not_singlyCovered_of_mem_erase p i J c b hz.1
      (Finset.mem_erase.mpr ⟨hji, hj⟩)

lemma closure_openCap_disjoint_other_openCap (p : ℕ → Plane) {i₁ i₂ : ℕ} (hne : i₁ ≠ i₂)
    (J : Finset ℕ) (hi₁ : i₁ ∈ J) (hi₂ : i₂ ∈ J) (c₁ c₂ : Plane) (b₁ b₂ : ℝ) :
    Disjoint (closure (openCap p i₁ J c₁ b₁)) (openCap p i₂ J c₂ b₂) := by
  rw [Set.disjoint_iff]
  intro z ⟨hz₁, hz₂⟩
  have hle : dist z (p i₁) ≤ dist z (p i₂) :=
    dist_le_of_mem_closure_openCap p i₁ J c₁ b₁ hz₁ (Finset.mem_erase.mpr ⟨hne.symm, hi₂⟩)
  have hlt : dist z (p i₂) < dist z (p i₁) :=
    mem_iInter₂.mp hz₂.2 i₁ (Finset.mem_erase.mpr ⟨hne, hi₁⟩)
  linarith

lemma closure_openCap_disjoint_of_disjoint_closedBall (p : ℕ → Plane) (i : ℕ) (J : Finset ℕ)
    (c₁ c₂ : Plane) (b₁ b₂ : ℝ)
    (hdisj : Disjoint (Metric.closedBall c₁ b₁) (Metric.closedBall c₂ b₂)) :
    Disjoint (closure (openCap p i J c₁ b₁)) (openCap p i J c₂ b₂) :=
  hdisj.mono (closure_openCap_subset_closedBall p i J c₁ b₁)
    ((openCap_subset_ball p i J c₂ b₂).trans Metric.ball_subset_closedBall)

/-! ### 3. Nearest-point projection to a closed convex set in `Plane` -/

private noncomputable def projConvex {C : Set Plane}
    (hne : C.Nonempty) (hcl : IsClosed C) (hconv : Convex ℝ C) (x : Plane) : Plane :=
  (exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hconv x).choose

private lemma projConvex_mem {C : Set Plane}
    (hne : C.Nonempty) (hcl : IsClosed C) (hconv : Convex ℝ C) (x : Plane) :
    projConvex hne hcl hconv x ∈ C :=
  (exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hconv x).choose_spec.1

private lemma projConvex_norm_eq_iInf {C : Set Plane}
    (hne : C.Nonempty) (hcl : IsClosed C) (hconv : Convex ℝ C) (x : Plane) :
    ‖x - projConvex hne hcl hconv x‖ = ⨅ w : C, ‖x - w‖ :=
  (exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hconv x).choose_spec.2

private lemma projConvex_inner_le_zero {C : Set Plane}
    (hne : C.Nonempty) (hcl : IsClosed C) (hconv : Convex ℝ C) (x : Plane)
    {z : Plane} (hz : z ∈ C) :
    ⟪x - projConvex hne hcl hconv x, z - projConvex hne hcl hconv x⟫ ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero hconv (projConvex_mem hne hcl hconv x)).mp
    (projConvex_norm_eq_iInf hne hcl hconv x) z hz

private lemma projConvex_eq_of_inner_le_zero {C : Set Plane}
    (hne : C.Nonempty) (hcl : IsClosed C) (hconv : Convex ℝ C) (x q : Plane)
    (hq : q ∈ C) (hinner : ∀ z ∈ C, ⟪x - q, z - q⟫ ≤ 0) :
    projConvex hne hcl hconv x = q := by
  set y := projConvex hne hcl hconv x
  have hy : y ∈ C := projConvex_mem hne hcl hconv x
  have h1 : ⟪x - y, q - y⟫ ≤ 0 := projConvex_inner_le_zero hne hcl hconv x hq
  have h2 : ⟪x - q, y - q⟫ ≤ 0 := hinner y hy
  have hsum : ‖y - q‖ ^ 2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq]
    have heq : ⟪y - q, y - q⟫ = ⟪x - q, y - q⟫ + ⟪x - y, q - y⟫ := by
      rw [show q - y = -(y - q) by abel, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left]
      congr 1; abel
    linarith
  have h0 : ‖y - q‖ = 0 := by nlinarith [norm_nonneg (y - q)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

private lemma projConvex_lipschitz {C : Set Plane}
    (hne : C.Nonempty) (hcl : IsClosed C) (hconv : Convex ℝ C) :
    LipschitzWith 1 (projConvex hne hcl hconv) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  set y₁ := projConvex hne hcl hconv x₁
  set y₂ := projConvex hne hcl hconv x₂
  have h1 : ⟪x₁ - y₁, y₂ - y₁⟫ ≤ 0 :=
    projConvex_inner_le_zero hne hcl hconv x₁ (projConvex_mem hne hcl hconv x₂)
  have h2 : ⟪x₂ - y₂, y₁ - y₂⟫ ≤ 0 :=
    projConvex_inner_le_zero hne hcl hconv x₂ (projConvex_mem hne hcl hconv x₁)
  have hle_inner : ‖y₁ - y₂‖ ^ 2 ≤ ⟪x₁ - x₂, y₁ - y₂⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    have h1' : ⟪y₁ - x₁, y₁ - y₂⟫ ≤ 0 := by
      have := h1
      rw [show x₁ - y₁ = -(y₁ - x₁) by abel, show y₂ - y₁ = -(y₁ - y₂) by abel,
        inner_neg_left, inner_neg_right, neg_neg] at this
      exact this
    have heq : ⟪y₁ - y₂, y₁ - y₂⟫ - ⟪x₁ - x₂, y₁ - y₂⟫ =
        ⟪y₁ - x₁, y₁ - y₂⟫ + ⟪x₂ - y₂, y₁ - y₂⟫ := by
      rw [← inner_sub_left, ← inner_add_left]
      congr 1; abel
    linarith
  have hcs : ⟪x₁ - x₂, y₁ - y₂⟫ ≤ ‖x₁ - x₂‖ * ‖y₁ - y₂‖ := real_inner_le_norm _ _
  by_cases h0 : ‖y₁ - y₂‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hpos : 0 < ‖y₁ - y₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

private lemma projConvex_mem_frontier_of_not_mem {H : Set Plane}
    (hopen : IsOpen H) (hconv : Convex ℝ H) (hne : H.Nonempty)
    {x : Plane} (hx : x ∉ H) :
    projConvex hne.closure isClosed_closure hconv.closure x ∈ frontier H := by
  set y := projConvex hne.closure isClosed_closure hconv.closure x
  have hy_cl : y ∈ closure H := projConvex_mem hne.closure isClosed_closure hconv.closure x
  refine ⟨hy_cl, ?_⟩
  rw [hopen.interior_eq]
  intro hyH
  have hxy : x ≠ y := fun h => hx (h ▸ hyH)
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hopen y hyH
  let t : ℝ := r / (2 * ‖x - y‖)
  have ht_pos : 0 < t := by positivity
  let z : Plane := y + t • (x - y)
  have hz_ball : z ∈ Metric.ball y r := by
    rw [Metric.mem_ball, dist_eq_norm, show z - y = t • (x - y) by simp [z],
      norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    have : t * ‖x - y‖ = r / 2 := by
      simp only [t]; field_simp
    linarith
  have hz_cl : z ∈ closure H := subset_closure (hr_ball hz_ball)
  have hinner : ⟪x - y, z - y⟫ ≤ 0 :=
    projConvex_inner_le_zero hne.closure isClosed_closure hconv.closure x hz_cl
  have hval : ⟪x - y, z - y⟫ = t * ‖x - y‖ ^ 2 := by
    rw [show z - y = t • (x - y) by simp [z], inner_smul_right, real_inner_self_eq_norm_sq]
  have : 0 < t * ‖x - y‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hpos)
  linarith

/-! ### 4. Square boundary projection detour lemma -/

private def sqBoundary (c : Plane) (b : ℝ) : Set Plane :=
  {x : Plane | max |x 0 - c 0| |x 1 - c 1| = b}

private lemma sqBoundary_not_mem_ball {c : Plane} {b : ℝ} {x : Plane}
    (hx : x ∈ sqBoundary c b) : x ∉ Metric.ball c b := by
  intro hball
  rw [Metric.mem_ball, dist_eq_norm] at hball
  have h0 : |x 0 - c 0| ≤ ‖x - c‖ := by
    have hsq : |x 0 - c 0| ^ 2 ≤ ‖x - c‖ ^ 2 := by
      rw [norm_sq_eq_coords_cap, PiLp.sub_apply, PiLp.sub_apply, sq_abs]
      nlinarith [sq_nonneg (x 1 - c 1)]
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq
  have h1 : |x 1 - c 1| ≤ ‖x - c‖ := by
    have hsq : |x 1 - c 1| ^ 2 ≤ ‖x - c‖ ^ 2 := by
      rw [norm_sq_eq_coords_cap, PiLp.sub_apply, PiLp.sub_apply, sq_abs]
      nlinarith [sq_nonneg (x 0 - c 0)]
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq
  have hmax : max |x 0 - c 0| |x 1 - c 1| ≤ ‖x - c‖ := max_le h0 h1
  have : max |x 0 - c 0| |x 1 - c 1| = b := hx
  linarith

private lemma exists_sqBoundary_preimage {H : Set Plane} {c : Plane} {b : ℝ}
    (hb : 0 < b) (hopen : IsOpen H) (hconv : Convex ℝ H) (hne : H.Nonempty)
    (hsub : H ⊆ Metric.ball c b) {q : Plane} (hq : q ∈ frontier H) :
    ∃ x ∈ sqBoundary c b, projConvex hne.closure isClosed_closure hconv.closure x = q := by
  have hq_not_H : q ∉ H := by
    have := hq.2; rwa [hopen.interior_eq] at this
  obtain ⟨f, hf_lt⟩ := geometric_hahn_banach_open_point hconv hopen hq_not_H
  let e₀ : Plane := WithLp.toLp 2 ![1, 0]
  let e₁ : Plane := WithLp.toLp 2 ![0, 1]
  let v : Plane := WithLp.toLp 2 ![f e₀, f e₁]
  have hv_eq : ∀ z : Plane, ⟪v, z⟫ = f z := fun z => by
    have hz : z = z 0 • e₀ + z 1 • e₁ := by
      ext j; fin_cases j <;> simp [e₀, e₁]
    conv_rhs => rw [hz, map_add, map_smul, map_smul]
    rw [inner_eq_coords_cap]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    ring
  have hv_ne : v ≠ 0 := by
    intro hv0
    obtain ⟨w, hw⟩ := hne
    have hlt := hf_lt w hw
    rw [← hv_eq w, ← hv_eq q, hv0, inner_zero_left, inner_zero_left] at hlt
    exact lt_irrefl 0 hlt
  have hinner_cl : ∀ z ∈ closure H, ⟪v, z - q⟫ ≤ 0 := by
    have hcl_sub : closure H ⊆ {z : Plane | ⟪v, z - q⟫ ≤ 0} := by
      refine closure_minimal ?_ (isClosed_le ((continuous_const.inner (continuous_id.sub continuous_const))) continuous_const)
      intro z hz
      have hlt := hf_lt z hz
      rw [← hv_eq z, ← hv_eq q] at hlt
      show ⟪v, z - q⟫ ≤ 0
      rw [inner_sub_right]
      linarith
    exact fun z hz => hcl_sub hz
  have hq_cb : q ∈ Metric.closedBall c b :=
    (closure_mono hsub |>.trans Metric.closure_ball_subset_closedBall) hq.1
  let g : ℝ → ℝ := fun t => max |(q + t • v) 0 - c 0| |(q + t • v) 1 - c 1|
  have hg_cont : Continuous g := by
    have hcoord : ∀ j : Fin 2, Continuous fun t : ℝ => (q + t • v) j := fun j =>
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) j).comp
        (continuous_const.add (continuous_id.smul continuous_const)))
    exact ((hcoord 0).sub continuous_const).abs.max ((hcoord 1).sub continuous_const).abs
  have hg0 : g 0 ≤ b := by
    simp only [g, zero_smul, add_zero]
    have hdist : ‖q - c‖ ≤ b := by simpa [Metric.mem_closedBall, dist_eq_norm] using hq_cb
    refine max_le ?_ ?_
    · have : |q 0 - c 0| ^ 2 ≤ ‖q - c‖ ^ 2 := by
        rw [norm_sq_eq_coords_cap, PiLp.sub_apply, PiLp.sub_apply, sq_abs]
        nlinarith [sq_nonneg (q 1 - c 1)]
      nlinarith [abs_nonneg (q 0 - c 0), norm_nonneg (q - c)]
    · have : |q 1 - c 1| ^ 2 ≤ ‖q - c‖ ^ 2 := by
        rw [norm_sq_eq_coords_cap, PiLp.sub_apply, PiLp.sub_apply, sq_abs]
        nlinarith [sq_nonneg (q 0 - c 0)]
      nlinarith [abs_nonneg (q 1 - c 1), norm_nonneg (q - c)]
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let T : ℝ := 4 * b / ‖v‖
  have hT_nonneg : 0 ≤ T := by positivity
  have hgT : b ≤ g T := by
    have hnorm_v : max |v 0| |v 1| ≥ ‖v‖ / 2 := by
      have hsq : ‖v‖ ^ 2 = |v 0| ^ 2 + |v 1| ^ 2 := by
        rw [norm_sq_eq_coords_cap, sq_abs, sq_abs]
      have h1 : |v 0| ^ 2 ≤ (max |v 0| |v 1|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
      have h2 : |v 1| ^ 2 ≤ (max |v 0| |v 1|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
      nlinarith [le_max_left |v 0| |v 1|, abs_nonneg (v 0)]
    have hq_le : max |q 0 - c 0| |q 1 - c 1| ≤ b := by simpa [g] using hg0
    by_cases hcmp : |v 1| ≤ |v 0|
    · have hv0_ge : ‖v‖ / 2 ≤ |v 0| := by simpa [max_eq_left hcmp] using hnorm_v
      have hT_mul : 2 * b ≤ T * |v 0| := by
        have : T * (‖v‖ / 2) = 2 * b := by simp only [T]; field_simp; ring
        nlinarith
      have hq0 : |q 0 - c 0| ≤ b := (le_max_left _ _).trans hq_le
      have htri : T * |v 0| - |q 0 - c 0| ≤ |(q + T • v) 0 - c 0| := by
        have heq : (q + T • v) 0 - c 0 = T * v 0 + (q 0 - c 0) := by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [heq]
        have h := abs_add_le (T * v 0 + (q 0 - c 0)) (-(q 0 - c 0))
        simp only [add_neg_cancel_right, abs_mul, abs_of_nonneg hT_nonneg, abs_neg] at h
        linarith
      exact (show b ≤ |(q + T • v) 0 - c 0| by linarith).trans (le_max_left _ _)
    · push Not at hcmp
      have hv1_ge : ‖v‖ / 2 ≤ |v 1| := by simpa [max_eq_right hcmp.le] using hnorm_v
      have hT_mul : 2 * b ≤ T * |v 1| := by
        have : T * (‖v‖ / 2) = 2 * b := by simp only [T]; field_simp; ring
        nlinarith
      have hq1 : |q 1 - c 1| ≤ b := (le_max_right _ _).trans hq_le
      have htri : T * |v 1| - |q 1 - c 1| ≤ |(q + T • v) 1 - c 1| := by
        have heq : (q + T • v) 1 - c 1 = T * v 1 + (q 1 - c 1) := by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [heq]
        have h := abs_add_le (T * v 1 + (q 1 - c 1)) (-(q 1 - c 1))
        simp only [add_neg_cancel_right, abs_mul, abs_of_nonneg hT_nonneg, abs_neg] at h
        linarith
      exact (show b ≤ |(q + T • v) 1 - c 1| by linarith).trans (le_max_right _ _)
  obtain ⟨t, ht_mem, hgt⟩ :=
    intermediate_value_Icc hT_nonneg hg_cont.continuousOn ⟨hg0, hgT⟩
  refine ⟨q + t • v, hgt, ?_⟩
  refine projConvex_eq_of_inner_le_zero hne.closure isClosed_closure hconv.closure (q + t • v) q
    hq.1 fun z hz => ?_
  rw [show (q + t • v) - q = t • v by abel, inner_smul_left]
  simp only [conj_trivial]
  exact mul_nonpos_of_nonneg_of_nonpos ht_mem.1 (hinner_cl z hz)

/-- Explicit 1-Lipschitz parameterization of the square boundary of half-side `b` around `c`
on `[0, 8b]`. -/
private noncomputable def sqLoop (c : Plane) (b : ℝ) (s : ℝ) : Plane :=
  if s ≤ 2 * b then
    WithLp.toLp 2 ![c 0 - b + s, c 1 - b]
  else if s ≤ 4 * b then
    WithLp.toLp 2 ![c 0 + b, c 1 - b + (s - 2 * b)]
  else if s ≤ 6 * b then
    WithLp.toLp 2 ![c 0 + b - (s - 4 * b), c 1 + b]
  else
    WithLp.toLp 2 ![c 0 - b, c 1 + b - (s - 6 * b)]

private lemma sqLoop_mem_sqBoundary (c : Plane) {b : ℝ} (hb : 0 < b) {s : ℝ}
    (hs : s ∈ Set.Icc 0 (8 * b)) :
    sqLoop c b s ∈ sqBoundary c b := by
  unfold sqBoundary sqLoop
  simp only [mem_ofPred_eq]
  split_ifs with h1 h2 h3
  · change max |(c 0 - b + s) - c 0| |(c 1 - b) - c 1| = b
    rw [show (c 0 - b + s) - c 0 = s - b by ring, show (c 1 - b) - c 1 = -b by ring,
      abs_neg, abs_of_pos hb, max_eq_right]
    exact abs_le.mpr ⟨by linarith [hs.1], by linarith⟩
  · change max |(c 0 + b) - c 0| |(c 1 - b + (s - 2 * b)) - c 1| = b
    rw [show (c 0 + b) - c 0 = b by ring, show (c 1 - b + (s - 2 * b)) - c 1 = s - 3 * b by ring,
      abs_of_pos hb, max_eq_left]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · change max |(c 0 + b - (s - 4 * b)) - c 0| |(c 1 + b) - c 1| = b
    rw [show (c 0 + b - (s - 4 * b)) - c 0 = 5 * b - s by ring, show (c 1 + b) - c 1 = b by ring,
      abs_of_pos hb, max_eq_right]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · change max |(c 0 - b) - c 0| |(c 1 + b - (s - 6 * b)) - c 1| = b
    rw [show (c 0 - b) - c 0 = -b by ring, show (c 1 + b - (s - 6 * b)) - c 1 = 7 * b - s by ring,
      abs_neg, abs_of_pos hb, max_eq_left]
    exact abs_le.mpr ⟨by linarith [hs.2], by linarith⟩

private lemma sqLoop_zero (c : Plane) {b : ℝ} (hb : 0 < b) :
    sqLoop c b 0 = WithLp.toLp 2 ![c 0 - b, c 1 - b] := by
  unfold sqLoop; rw [if_pos (by linarith)]; congr 1; ext j; fin_cases j <;> simp

private lemma sqLoop_end (c : Plane) {b : ℝ} (hb : 0 < b) :
    sqLoop c b (8 * b) = sqLoop c b 0 := by
  rw [sqLoop_zero c hb]
  unfold sqLoop
  rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
  congr 1; ext j; fin_cases j <;> simp <;> ring

private lemma sqLoop_lipschitzOn (c : Plane) {b : ℝ} (hb : 0 < b) :
    LipschitzOnWith 1 (sqLoop c b) (Set.Icc 0 (8 * b)) := by
  -- Proof via L1 bound: each coordinate is 1-Lipschitz and pieces agree at endpoints.
  have hcoord_lip : ∀ s₁ s₂, s₁ ∈ Set.Icc 0 (8 * b) → s₂ ∈ Set.Icc 0 (8 * b) →
      |(sqLoop c b s₁) 0 - (sqLoop c b s₂) 0| + |(sqLoop c b s₁) 1 - (sqLoop c b s₂) 1| ≤
        |s₁ - s₂| := by
    have hstep : ∀ s₁ s₂, 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ 8 * b →
        |(sqLoop c b s₁) 0 - (sqLoop c b s₂) 0| + |(sqLoop c b s₁) 1 - (sqLoop c b s₂) 1| ≤
          s₂ - s₁ := by
      -- Prove the bound on adjacent pairs by splitting on the 4 segments.
      have hseg1 : ∀ a d, 0 ≤ a → a ≤ d → d ≤ 2 * b →
          |(sqLoop c b a) 0 - (sqLoop c b d) 0| + |(sqLoop c b a) 1 - (sqLoop c b d) 1| ≤ d - a := by
        intro a d _ had hd
        unfold sqLoop
        rw [if_pos (by linarith), if_pos hd]
        change |(c 0 - b + a) - (c 0 - b + d)| + |(c 1 - b) - (c 1 - b)| ≤ d - a
        rw [show (c 0 - b + a) - (c 0 - b + d) = a - d by ring, sub_self, abs_zero, add_zero,
          abs_of_nonpos (by linarith)]; linarith
      have hseg2 : ∀ a d, 2 * b ≤ a → a ≤ d → d ≤ 4 * b →
          |(sqLoop c b a) 0 - (sqLoop c b d) 0| + |(sqLoop c b a) 1 - (sqLoop c b d) 1| ≤ d - a := by
        intro a d ha had hd
        have heq_a : sqLoop c b a = WithLp.toLp 2 ![c 0 + b, c 1 - b + (a - 2 * b)] := by
          unfold sqLoop
          split_ifs with h1 _
          · have : a = 2 * b := le_antisymm h1 ha; subst this; ext j; fin_cases j <;> simp <;> ring
          · rfl
          · exfalso; linarith
          · exfalso; linarith
        have heq_d : sqLoop c b d = WithLp.toLp 2 ![c 0 + b, c 1 - b + (d - 2 * b)] := by
          unfold sqLoop
          split_ifs with h1 _
          · have : d = 2 * b := le_antisymm h1 (by linarith); subst this; ext j; fin_cases j <;> simp <;> ring
          · rfl
        rw [heq_a, heq_d]
        change |(c 0 + b) - (c 0 + b)| + |(c 1 - b + (a - 2 * b)) - (c 1 - b + (d - 2 * b))| ≤ d - a
        rw [sub_self, abs_zero, zero_add,
          show (c 1 - b + (a - 2 * b)) - (c 1 - b + (d - 2 * b)) = a - d by ring,
          abs_of_nonpos (by linarith)]; linarith
      have hseg3 : ∀ a d, 4 * b ≤ a → a ≤ d → d ≤ 6 * b →
          |(sqLoop c b a) 0 - (sqLoop c b d) 0| + |(sqLoop c b a) 1 - (sqLoop c b d) 1| ≤ d - a := by
        intro a d ha had hd
        have heq_a : sqLoop c b a = WithLp.toLp 2 ![c 0 + b - (a - 4 * b), c 1 + b] := by
          unfold sqLoop
          split_ifs with h1 h2 _
          · exfalso; linarith
          · have : a = 4 * b := le_antisymm h2 ha; subst this; ext j; fin_cases j <;> simp <;> ring
          · rfl
          · exfalso; linarith
        have heq_d : sqLoop c b d = WithLp.toLp 2 ![c 0 + b - (d - 4 * b), c 1 + b] := by
          unfold sqLoop
          split_ifs with h1 h2 _
          · exfalso; linarith
          · have : d = 4 * b := le_antisymm h2 (by linarith); subst this; ext j; fin_cases j <;> simp <;> ring
          · rfl
        rw [heq_a, heq_d]
        change |(c 0 + b - (a - 4 * b)) - (c 0 + b - (d - 4 * b))| + |(c 1 + b) - (c 1 + b)| ≤ d - a
        rw [sub_self, abs_zero, add_zero,
          show (c 0 + b - (a - 4 * b)) - (c 0 + b - (d - 4 * b)) = d - a by ring,
          abs_of_nonneg (by linarith)]
      have hseg4 : ∀ a d, 6 * b ≤ a → a ≤ d → d ≤ 8 * b →
          |(sqLoop c b a) 0 - (sqLoop c b d) 0| + |(sqLoop c b a) 1 - (sqLoop c b d) 1| ≤ d - a := by
        intro a d ha had hd
        have heq_a : sqLoop c b a = WithLp.toLp 2 ![c 0 - b, c 1 + b - (a - 6 * b)] := by
          unfold sqLoop
          split_ifs with h1 h2 h3
          · exfalso; linarith
          · exfalso; linarith
          · have : a = 6 * b := le_antisymm h3 ha; subst this; ext j; fin_cases j <;> simp <;> ring
          · rfl
        have heq_d : sqLoop c b d = WithLp.toLp 2 ![c 0 - b, c 1 + b - (d - 6 * b)] := by
          unfold sqLoop
          split_ifs with h1 h2 h3
          · exfalso; linarith
          · exfalso; linarith
          · have : d = 6 * b := le_antisymm h3 (by linarith); subst this; ext j; fin_cases j <;> simp <;> ring
          · rfl
        rw [heq_a, heq_d]
        change |(c 0 - b) - (c 0 - b)| + |(c 1 + b - (a - 6 * b)) - (c 1 + b - (d - 6 * b))| ≤ d - a
        rw [sub_self, abs_zero, zero_add,
          show (c 1 + b - (a - 6 * b)) - (c 1 + b - (d - 6 * b)) = d - a by ring,
          abs_of_nonneg (by linarith)]
      have htri : ∀ x y z : Plane,
          |x 0 - z 0| + |x 1 - z 1| ≤ (|x 0 - y 0| + |x 1 - y 1|) + (|y 0 - z 0| + |y 1 - z 1|) := by
        intro x y z
        linarith [abs_sub_le (x 0) (y 0) (z 0), abs_sub_le (x 1) (y 1) (z 1)]
      intro s₁ s₂ h0 h12 h8
      by_cases ha1 : s₁ ≤ 2 * b
      · by_cases hd1 : s₂ ≤ 2 * b
        · exact hseg1 s₁ s₂ h0 h12 hd1
        · by_cases hd2 : s₂ ≤ 4 * b
          · linarith [htri (sqLoop c b s₁) (sqLoop c b (2 * b)) (sqLoop c b s₂),
              hseg1 s₁ (2 * b) h0 ha1 le_rfl, hseg2 (2 * b) s₂ le_rfl (by linarith) hd2]
          · by_cases hd3 : s₂ ≤ 6 * b
            · linarith [htri (sqLoop c b s₁) (sqLoop c b (2 * b)) (sqLoop c b s₂),
                htri (sqLoop c b (2 * b)) (sqLoop c b (4 * b)) (sqLoop c b s₂),
                hseg1 s₁ (2 * b) h0 ha1 le_rfl, hseg2 (2 * b) (4 * b) le_rfl (by linarith) le_rfl,
                hseg3 (4 * b) s₂ le_rfl (by linarith) hd3]
            · linarith [htri (sqLoop c b s₁) (sqLoop c b (2 * b)) (sqLoop c b s₂),
                htri (sqLoop c b (2 * b)) (sqLoop c b (4 * b)) (sqLoop c b s₂),
                htri (sqLoop c b (4 * b)) (sqLoop c b (6 * b)) (sqLoop c b s₂),
                hseg1 s₁ (2 * b) h0 ha1 le_rfl, hseg2 (2 * b) (4 * b) le_rfl (by linarith) le_rfl,
                hseg3 (4 * b) (6 * b) le_rfl (by linarith) le_rfl,
                hseg4 (6 * b) s₂ le_rfl (by linarith) h8]
      · by_cases ha2 : s₁ ≤ 4 * b
        · by_cases hd2 : s₂ ≤ 4 * b
          · exact hseg2 s₁ s₂ (by linarith) h12 hd2
          · by_cases hd3 : s₂ ≤ 6 * b
            · linarith [htri (sqLoop c b s₁) (sqLoop c b (4 * b)) (sqLoop c b s₂),
                hseg2 s₁ (4 * b) (by linarith) ha2 le_rfl, hseg3 (4 * b) s₂ le_rfl (by linarith) hd3]
            · linarith [htri (sqLoop c b s₁) (sqLoop c b (4 * b)) (sqLoop c b s₂),
                htri (sqLoop c b (4 * b)) (sqLoop c b (6 * b)) (sqLoop c b s₂),
                hseg2 s₁ (4 * b) (by linarith) ha2 le_rfl,
                hseg3 (4 * b) (6 * b) le_rfl (by linarith) le_rfl,
                hseg4 (6 * b) s₂ le_rfl (by linarith) h8]
        · by_cases ha3 : s₁ ≤ 6 * b
          · by_cases hd3 : s₂ ≤ 6 * b
            · exact hseg3 s₁ s₂ (by linarith) h12 hd3
            · linarith [htri (sqLoop c b s₁) (sqLoop c b (6 * b)) (sqLoop c b s₂),
                hseg3 s₁ (6 * b) (by linarith) ha3 le_rfl, hseg4 (6 * b) s₂ le_rfl (by linarith) h8]
          · exact hseg4 s₁ s₂ (by linarith) h12 h8
    intro s₁ s₂ hs₁ hs₂
    by_cases h : s₁ ≤ s₂
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [hstep s₁ s₂ hs₁.1 h hs₂.2]
    · push Not at h
      rw [abs_sub_comm ((sqLoop c b s₁) 0), abs_sub_comm ((sqLoop c b s₁) 1),
        abs_of_nonneg (sub_nonneg.mpr h.le)]
      exact hstep s₂ s₁ hs₂.1 h.le hs₁.2
  refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq]
  have hnorm_l1 : ∀ v : Plane, ‖v‖ ≤ |v 0| + |v 1| := fun v => by
    have hsq : ‖v‖ ^ 2 ≤ (|v 0| + |v 1|) ^ 2 := by
      rw [norm_sq_eq_coords_cap, ← sq_abs (v 0), ← sq_abs (v 1)]
      nlinarith [mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1))]
    nlinarith [norm_nonneg v, abs_nonneg (v 0), abs_nonneg (v 1)]
  exact (hnorm_l1 _).trans (hcoord_lip s₁ s₂ hs₁ hs₂)

private lemma sqLoop_surj (c : Plane) {b : ℝ} (hb : 0 < b) {x : Plane}
    (hx : x ∈ sqBoundary c b) :
    ∃ s ∈ Set.Icc 0 (8 * b), sqLoop c b s = x := by
  have hmax : max |x 0 - c 0| |x 1 - c 1| = b := hx
  have h0b : |x 0 - c 0| ≤ b := (le_max_left _ _).trans_eq hmax
  have h1b : |x 1 - c 1| ≤ b := (le_max_right _ _).trans_eq hmax
  have h0_lo : c 0 - b ≤ x 0 := by linarith [(abs_le.mp h0b).1]
  have h0_hi : x 0 ≤ c 0 + b := by linarith [(abs_le.mp h0b).2]
  have h1_lo : c 1 - b ≤ x 1 := by linarith [(abs_le.mp h1b).1]
  have h1_hi : x 1 ≤ c 1 + b := by linarith [(abs_le.mp h1b).2]
  by_cases hbot : x 1 = c 1 - b
  · refine ⟨x 0 - (c 0 - b), ⟨by linarith, by linarith⟩, ?_⟩
    unfold sqLoop; rw [ite_eq_left (by linarith)]
    ext j; fin_cases j <;> simp [hbot]
  · by_cases hright : x 0 = c 0 + b
    · refine ⟨2 * b + (x 1 - (c 1 - b)), ⟨by linarith, by linarith⟩, ?_⟩
      unfold sqLoop
      split_ifs with h1 h2
      · have heq : x 1 = c 1 - b := by linarith
        exact absurd heq hbot
      · ext j; fin_cases j <;> simp [hright] <;> ring
      · exfalso; linarith
      · exfalso; linarith
    · by_cases htop : x 1 = c 1 + b
      · refine ⟨4 * b + (c 0 + b - x 0), ⟨by linarith, by linarith⟩, ?_⟩
        unfold sqLoop
        split_ifs with h1 h2 h3
        · exfalso; linarith
        · have heq : x 0 = c 0 + b := by linarith
          exact absurd heq hright
        · ext j; fin_cases j <;> simp [htop] <;> ring
        · exfalso; linarith
      · have hleft : x 0 = c 0 - b := by
          rcases max_choice |x 0 - c 0| |x 1 - c 1| with h | h
          · rcases eq_or_eq_neg_of_abs_eq (h.symm.trans hmax) with h' | h'
            · exact absurd (by linarith) hright
            · linarith
          · rcases eq_or_eq_neg_of_abs_eq (h.symm.trans hmax) with h' | h'
            · exact absurd (by linarith) htop
            · exact absurd (by linarith) hbot
        refine ⟨6 * b + (c 1 + b - x 1), ⟨by linarith, by linarith⟩, ?_⟩
        unfold sqLoop
        split_ifs with h1 h2 h3
        · exfalso; linarith
        · exfalso; linarith
        · have heq : x 1 = c 1 + b := by linarith
          exact absurd heq htop
        · ext j; fin_cases j <;> simp [hleft] <;> ring

private noncomputable def sqPer (c : Plane) (b : ℝ) (s : ℝ) : Plane :=
  sqLoop c b (s - (8 * b) * ⌊s / (8 * b)⌋)

private lemma sqPer_mem_sqBoundary (c : Plane) {b : ℝ} (hb : 0 < b) (s : ℝ) :
    sqPer c b s ∈ sqBoundary c b := by
  have hP : 0 < 8 * b := by linarith
  refine sqLoop_mem_sqBoundary c hb ⟨?_, ?_⟩
  · have h := Int.floor_le (s / (8 * b))
    have := (le_div_iff₀ hP).mp h
    linarith
  · have h := Int.lt_floor_add_one (s / (8 * b))
    have := (div_lt_iff₀ hP).mp h
    linarith

private lemma sqPer_eq_sqLoop (c : Plane) {b : ℝ} (hb : 0 < b) {s : ℝ}
    (hs : s ∈ Set.Icc 0 (8 * b)) :
    sqPer c b s = sqLoop c b s := by
  have hP : 0 < 8 * b := by linarith
  unfold sqPer
  by_cases hend : s = 8 * b
  · rw [hend, div_self hP.ne', Int.floor_one, Int.cast_one, mul_one, sub_self, sqLoop_end c hb]
  · have hlt : s / (8 * b) < 1 := (div_lt_one hP).mpr (lt_of_le_of_ne hs.2 hend)
    have hnn : 0 ≤ s / (8 * b) := div_nonneg hs.1 hP.le
    have hfl : ⌊s / (8 * b)⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hnn, hlt⟩
    rw [hfl, Int.cast_zero, mul_zero, sub_zero]

private lemma sqPer_add_period (c : Plane) {b : ℝ} (hb : 0 < b) (s : ℝ) :
    sqPer c b (s + 8 * b) = sqPer c b s := by
  have hP : 0 < 8 * b := by linarith
  unfold sqPer
  have hdiv : (s + 8 * b) / (8 * b) = s / (8 * b) + 1 := by field_simp
  rw [hdiv, Int.floor_add_one, Int.cast_add, Int.cast_one]
  congr 1; ring

private lemma sqPer_lipschitz_Icc (c : Plane) {b : ℝ} (hb : 0 < b) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Set.Icc 0 (8 * b)) :
    LipschitzOnWith 1 (fun t => sqPer c b (s₀ + t)) (Set.Icc 0 (8 * b)) := by
  have hP : 0 < 8 * b := by linarith
  have hper := sqPer_add_period c hb
  have hlip_loop := sqLoop_lipschitzOn c hb
  have hlip_aux : ∀ u v : ℝ, u ≤ v → u ∈ Set.Icc 0 (16 * b) → v ∈ Set.Icc 0 (16 * b) →
      dist (sqPer c b u) (sqPer c b v) ≤ v - u := by
    intro u v huv hu hv
    by_cases h1 : u ≤ 8 * b
    · by_cases h2 : v ≤ 8 * b
      · rw [sqPer_eq_sqLoop c hb ⟨hu.1, h1⟩, sqPer_eq_sqLoop c hb ⟨hv.1, h2⟩]
        have := hlip_loop.dist_le_mul u ⟨hu.1, h1⟩ v ⟨hv.1, h2⟩
        rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr huv)] at this
        exact this
      · have hv' : v - 8 * b ∈ Set.Icc 0 (8 * b) := ⟨by linarith, by linarith [hv.2]⟩
        have hmid_u : dist (sqPer c b u) (sqPer c b (8 * b)) ≤ 8 * b - u := by
          rw [sqPer_eq_sqLoop c hb ⟨hu.1, h1⟩, sqPer_eq_sqLoop c hb ⟨hP.le, le_rfl⟩]
          have := hlip_loop.dist_le_mul u ⟨hu.1, h1⟩ (8 * b) ⟨hP.le, le_rfl⟩
          rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr h1)] at this
          exact this
        have hmid_v : dist (sqPer c b (8 * b)) (sqPer c b v) ≤ v - 8 * b := by
          rw [show sqPer c b v = sqPer c b (v - 8 * b) by rw [← hper (v - 8 * b)]; ring_nf,
            sqPer_eq_sqLoop c hb ⟨hP.le, le_rfl⟩, sqLoop_end c hb,
            sqPer_eq_sqLoop c hb hv']
          have := hlip_loop.dist_le_mul 0 ⟨le_rfl, hP.le⟩ (v - 8 * b) hv'
          rw [NNReal.coe_one, one_mul, Real.dist_eq, zero_sub, abs_neg,
            abs_of_nonneg hv'.1] at this
          exact this
        exact (dist_triangle _ _ _).trans (by linarith)
    · have hu' : u - 8 * b ∈ Set.Icc 0 (8 * b) := ⟨by linarith, by linarith [hu.2]⟩
      have hv' : v - 8 * b ∈ Set.Icc 0 (8 * b) := ⟨by linarith, by linarith [hv.2]⟩
      rw [show sqPer c b u = sqPer c b (u - 8 * b) by rw [← hper (u - 8 * b)]; ring_nf,
        show sqPer c b v = sqPer c b (v - 8 * b) by rw [← hper (v - 8 * b)]; ring_nf,
        sqPer_eq_sqLoop c hb hu', sqPer_eq_sqLoop c hb hv']
      have := hlip_loop.dist_le_mul (u - 8 * b) hu' (v - 8 * b) hv'
      rw [NNReal.coe_one, one_mul, Real.dist_eq] at this
      have habs : |(u - 8 * b) - (v - 8 * b)| = v - u := by
        rw [show (u - 8 * b) - (v - 8 * b) = -(v - u) by ring, abs_neg,
          abs_of_nonneg (sub_nonneg.mpr huv)]
      rwa [habs] at this
  refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  have h1 : s₀ + t₁ ∈ Set.Icc 0 (16 * b) := ⟨by linarith [hs₀.1, ht₁.1], by linarith [hs₀.2, ht₁.2]⟩
  have h2 : s₀ + t₂ ∈ Set.Icc 0 (16 * b) := ⟨by linarith [hs₀.1, ht₂.1], by linarith [hs₀.2, ht₂.2]⟩
  by_cases h : t₁ ≤ t₂
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    have := hlip_aux (s₀ + t₁) (s₀ + t₂) (by linarith) h1 h2
    linarith
  · push Not at h
    rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr h.le)]
    have := hlip_aux (s₀ + t₂) (s₀ + t₁) (by linarith) h2 h1
    linarith

/-- Square Projection Detour Theorem: any two points `q₁, q₂ ∈ frontier H` of a nonempty
bounded open convex set `H ⊆ Metric.ball c b` (`b > 0`) can be joined by a 1-Lipschitz curve
staying in `frontier H` with duration `d ∈ [0, 8b]`. -/
theorem exists_frontier_detour_curve {H : Set Plane} {c : Plane} {b : ℝ}
    (hb : 0 < b) (hopen : IsOpen H) (hconv : Convex ℝ H) (hne : H.Nonempty)
    (hsub : H ⊆ Metric.ball c b) {q₁ q₂ : Plane}
    (hq₁ : q₁ ∈ frontier H) (hq₂ : q₂ ∈ frontier H) :
    ∃ (d : ℝ) (σ : ℝ → Plane),
      0 ≤ d ∧ d ≤ 8 * b ∧
      LipschitzOnWith 1 σ (Set.Icc 0 d) ∧
      σ 0 = q₁ ∧ σ d = q₂ ∧
      ∀ s ∈ Set.Icc 0 d, σ s ∈ frontier H := by
  obtain ⟨x₁, hx₁_sq, hx₁_pr⟩ := exists_sqBoundary_preimage hb hopen hconv hne hsub hq₁
  obtain ⟨x₂, hx₂_sq, hx₂_pr⟩ := exists_sqBoundary_preimage hb hopen hconv hne hsub hq₂
  obtain ⟨s₁, hs₁_mem, hs₁_eq⟩ := sqLoop_surj c hb hx₁_sq
  obtain ⟨s₂, hs₂_mem, hs₂_eq⟩ := sqLoop_surj c hb hx₂_sq
  let d : ℝ := if s₁ ≤ s₂ then s₂ - s₁ else s₂ + 8 * b - s₁
  have hd_nonneg : 0 ≤ d := by
    simp only [d]; split_ifs <;> linarith [hs₁_mem.2, hs₂_mem.1]
  have hd_le : d ≤ 8 * b := by
    simp only [d]; split_ifs <;> linarith [hs₁_mem.1, hs₁_mem.2, hs₂_mem.1, hs₂_mem.2]
  let π := projConvex hne.closure isClosed_closure hconv.closure
  let σ : ℝ → Plane := fun s => π (sqPer c b (s₁ + s))
  refine ⟨d, σ, hd_nonneg, hd_le, ?_, ?_, ?_, ?_⟩
  · have hlip_sq := (sqPer_lipschitz_Icc c hb hs₁_mem).mono (Set.Icc_subset_Icc_right hd_le)
    have hlip_pr := projConvex_lipschitz hne.closure isClosed_closure hconv.closure
    refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ => ?_
    have h1 := hlip_pr.dist_le_mul (sqPer c b (s₁ + t₁)) (sqPer c b (s₁ + t₂))
    have h2 := hlip_sq.dist_le_mul t₁ ht₁ t₂ ht₂
    rw [NNReal.coe_one, one_mul] at h1 h2 ⊢
    exact h1.trans h2
  · simp only [σ, add_zero, sqPer_eq_sqLoop c hb hs₁_mem, hs₁_eq, π, hx₁_pr]
  · simp only [σ, d, π]
    split_ifs with h
    · rw [show s₁ + (s₂ - s₁) = s₂ by ring, sqPer_eq_sqLoop c hb hs₂_mem, hs₂_eq, hx₂_pr]
    · rw [show s₁ + (s₂ + 8 * b - s₁) = s₂ + 8 * b by ring, sqPer_add_period c hb s₂,
        sqPer_eq_sqLoop c hb hs₂_mem, hs₂_eq, hx₂_pr]
  · intro s _
    exact projConvex_mem_frontier_of_not_mem hopen hconv hne
      (fun hmem => sqBoundary_not_mem_ball (sqPer_mem_sqBoundary c hb (s₁ + s)) (hsub hmem))

/-! ### 5. Endpoint exit segment lemma -/

lemma exists_endpoint_exit_segment (p : ℕ → Plane) (i : ℕ) (J : Finset ℕ) (c : Plane) (b : ℝ)
    (hb : 0 < b) {P : Plane} (hP : P ∈ openCap p i J c b)
    {k : ℕ} (hk : k ∈ J.erase i) (hPk : P ∈ Metric.closedBall (p k) 1) :
    ∃ q ∈ frontier (openCap p i J c b),
      dist P q ≤ 2 * b ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • P + t • q ∈ twiceRegion p := by
  let H := openCap p i J c b
  let seg : ℝ → Plane := fun t => (1 - t) • P + t • p k
  have hseg_cont : Continuous seg :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | seg t ∉ H}
  have h1_mem : (1 : ℝ) ∈ S := by
    refine ⟨⟨by norm_num, le_rfl⟩, ?_⟩
    intro hmem
    have hlt : dist (seg 1) (p i) < dist (seg 1) (p k) := mem_iInter₂.mp hmem.2 k hk
    simp only [seg, sub_self, zero_smul, one_smul, zero_add, dist_self] at hlt
    exact not_lt_of_ge dist_nonneg hlt
  have hS_ne : S.Nonempty := ⟨1, h1_mem⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht => ht.1.1⟩
  let t₀ : ℝ := sInf S
  have ht₀_mem_Icc : t₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_csInf hS_ne fun _ ht => ht.1.1, csInf_le hS_bdd h1_mem⟩
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter ((openCap_isOpen p i J c b).isClosed_compl.preimage hseg_cont)
  have ht₀_in_S : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₀_pos : 0 < t₀ := by
    by_contra h0
    have heq : t₀ = 0 := le_antisymm (le_of_not_gt h0) ht₀_mem_Icc.1
    have : seg 0 ∉ H := heq ▸ ht₀_in_S.2
    simp only [seg, sub_zero, one_smul, zero_smul, add_zero] at this
    exact this hP
  let q : Plane := seg t₀
  have hq_not_H : q ∉ H := ht₀_in_S.2
  have hseg_in_H : ∀ t ∈ Set.Ico (0 : ℝ) t₀, seg t ∈ H := by
    intro t ht
    by_contra hnot
    have ht_in_S : t ∈ S := ⟨⟨ht.1, ht.2.le.trans ht₀_mem_Icc.2⟩, hnot⟩
    exact not_lt_of_ge (csInf_le hS_bdd ht_in_S) ht.2
  have hseg_in_cl : ∀ t ∈ Set.Icc (0 : ℝ) t₀, seg t ∈ closure H := by
    intro t ht
    by_cases heq : t = t₀
    · rw [heq]
      have hseq : Filter.Tendsto (fun n : ℕ => seg (t₀ * (1 - 1 / (n + 1 : ℝ))))
          Filter.atTop (nhds (seg t₀)) := by
        refine (hseg_cont.tendsto t₀).comp ?_
        have h1 : Filter.Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using (tendsto_const_nhds (x := t₀)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h1)
      refine mem_closure_of_tendsto hseq (Filter.Eventually.of_forall fun n => hseg_in_H _ ?_)
      have hinv_pos : 0 < (1 : ℝ) / (n + 1 : ℝ) := by positivity
      have hinv_le : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      exact ⟨mul_nonneg ht₀_pos.le (by linarith), by nlinarith⟩
    · exact subset_closure (hseg_in_H t ⟨ht.1, lt_of_le_of_ne ht.2 heq⟩)
  have hq_fr : q ∈ frontier H := by
    refine ⟨hseg_in_cl t₀ ⟨ht₀_mem_Icc.1, le_rfl⟩, ?_⟩
    rwa [(openCap_isOpen p i J c b).interior_eq]
  have hdist_Pq : dist P q ≤ 2 * b := by
    have hP_cb : P ∈ Metric.closedBall c b := Metric.ball_subset_closedBall hP.1
    have hq_cb : q ∈ Metric.closedBall c b := closure_openCap_subset_closedBall p i J c b hq_fr.1
    have h1 : dist P c ≤ b := Metric.mem_closedBall.mp hP_cb
    have h2 : dist c q ≤ b := by rw [dist_comm]; exact Metric.mem_closedBall.mp hq_cb
    linarith [dist_triangle P c q]
  refine ⟨q, hq_fr, hdist_Pq, fun t ht => ?_⟩
  have heq : (1 - t) • P + t • q = seg (t * t₀) := by
    simp only [seg, q]; module
  rw [heq]
  have hs_mem : t * t₀ ∈ Set.Icc (0 : ℝ) t₀ :=
    ⟨mul_nonneg ht.1 ht₀_pos.le, mul_le_of_le_one_left ht₀_pos.le ht.2⟩
  have hs_Icc1 : t * t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hs_mem.1, hs_mem.2.trans ht₀_mem_Icc.2⟩
  have h_in_Dk : seg (t * t₀) ∈ Metric.closedBall (p k) 1 :=
    (convex_closedBall (p k) 1) hPk (Metric.mem_closedBall_self (by norm_num))
      (sub_nonneg.mpr hs_Icc1.2) hs_Icc1.1 (by ring)
  have h_in_cl : seg (t * t₀) ∈ closure H := hseg_in_cl (t * t₀) hs_mem
  have h_in_Di : seg (t * t₀) ∈ Metric.closedBall (p i) 1 := by
    rw [Metric.mem_closedBall]
    exact (dist_le_of_mem_closure_openCap p i J c b h_in_cl hk).trans
      (Metric.mem_closedBall.mp h_in_Dk)
  have hki : k ≠ i := (Finset.mem_erase.mp hk).1
  exact ⟨i, k, hki.symm, h_in_Di, h_in_Dk⟩

/-- Unit-speed straight-line parameterization from `x` to `y` on `[0, dist x y]`. -/
private noncomputable def segCurve (x y : Plane) (t : ℝ) : Plane :=
  if dist x y = 0 then x else (1 - t / dist x y) • x + (t / dist x y) • y

private lemma segCurve_zero (x y : Plane) : segCurve x y 0 = x := by
  unfold segCurve; split_ifs <;> simp

private lemma segCurve_end (x y : Plane) : segCurve x y (dist x y) = y := by
  unfold segCurve
  split_ifs with h
  · exact dist_eq_zero.mp h
  · rw [div_self h]; simp

private lemma segCurve_lipschitzOn (x y : Plane) :
    LipschitzOnWith 1 (segCurve x y) (Set.Icc 0 (dist x y)) := by
  refine LipschitzOnWith.of_dist_le_mul fun t₁ _ t₂ _ => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  unfold segCurve
  split_ifs with h
  · simp [dist_self]
  · rw [dist_eq_norm]
    have hdiff : ((1 - t₁ / dist x y) • x + (t₁ / dist x y) • y) -
        ((1 - t₂ / dist x y) • x + (t₂ / dist x y) • y) =
        ((t₁ - t₂) / dist x y) • (y - x) := by
      have : t₁ / dist x y - t₂ / dist x y = (t₁ - t₂) / dist x y := by ring
      module
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_le_of_ne dist_nonneg (Ne.symm h)),
      ← dist_eq_norm, dist_comm y x, div_mul_cancel₀ _ h]

private lemma segCurve_mem_of_seg (x y : Plane) {Z : Set Plane}
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • x + s • y ∈ Z)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (dist x y)) :
    segCurve x y t ∈ Z := by
  unfold segCurve
  split_ifs with hd
  · simpa using h 0 ⟨le_rfl, by norm_num⟩
  · have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hd)
    exact h (t / dist x y) ⟨div_nonneg ht.1 hpos.le, (div_le_one hpos).mpr ht.2⟩

/-- Concatenation of two 1-Lipschitz curves on `[0, d₁]` and `[0, d₂]`. -/
private noncomputable def concatCurve (d₁ : ℝ) (f₁ f₂ : ℝ → Plane) (t : ℝ) : Plane :=
  if t ≤ d₁ then f₁ t else f₂ (t - d₁)

private lemma concatCurve_lipschitzOn {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    {f₁ f₂ : ℝ → Plane}
    (hf₁ : LipschitzOnWith 1 f₁ (Set.Icc 0 d₁))
    (hf₂ : LipschitzOnWith 1 f₂ (Set.Icc 0 d₂))
    (hglue : f₁ d₁ = f₂ 0) :
    LipschitzOnWith 1 (concatCurve d₁ f₁ f₂) (Set.Icc 0 (d₁ + d₂)) := by
  refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  have hstep : ∀ a b, 0 ≤ a → a ≤ b → b ≤ d₁ + d₂ →
      dist (concatCurve d₁ f₁ f₂ a) (concatCurve d₁ f₁ f₂ b) ≤ b - a := by
    intro a b ha hab hb
    unfold concatCurve
    split_ifs with h1 h2
    · have := hf₁.dist_le_mul a ⟨ha, h1⟩ b ⟨by linarith, h2⟩
      rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr hab)] at this
      exact this
    · have hleft : dist (f₁ a) (f₁ d₁) ≤ d₁ - a := by
        have := hf₁.dist_le_mul a ⟨ha, h1⟩ d₁ ⟨hd₁, le_rfl⟩
        rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr h1)] at this
        exact this
      have hright : dist (f₂ 0) (f₂ (b - d₁)) ≤ b - d₁ := by
        have := hf₂.dist_le_mul 0 ⟨le_rfl, hd₂⟩ (b - d₁) ⟨by linarith, by linarith⟩
        rw [NNReal.coe_one, one_mul, Real.dist_eq, zero_sub, abs_neg,
          abs_of_nonneg (by linarith)] at this
        exact this
      rw [← hglue] at hright
      exact (dist_triangle _ (f₁ d₁) _).trans (by linarith)
    · exfalso; linarith
    · have := hf₂.dist_le_mul (a - d₁) ⟨by linarith, by linarith⟩ (b - d₁) ⟨by linarith, by linarith⟩
      rw [NNReal.coe_one, one_mul, Real.dist_eq] at this
      have habs : |(a - d₁) - (b - d₁)| = b - a := by
        rw [show (a - d₁) - (b - d₁) = -(b - a) by ring, abs_neg,
          abs_of_nonneg (sub_nonneg.mpr hab)]
      rwa [habs] at this
  by_cases h : t₁ ≤ t₂
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact hstep t₁ t₂ ht₁.1 h ht₂.2
  · push Not at h
    rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr h.le)]
    exact hstep t₂ t₁ ht₂.1 h.le ht₁.2

private lemma concatCurve_zero {d₁ : ℝ} (hd₁ : 0 ≤ d₁) (f₁ f₂ : ℝ → Plane) :
    concatCurve d₁ f₁ f₂ 0 = f₁ 0 := by
  unfold concatCurve; rw [if_pos hd₁]

private lemma concatCurve_end {d₁ d₂ : ℝ} (hd₂ : 0 ≤ d₂) {f₁ f₂ : ℝ → Plane}
    (hglue : f₁ d₁ = f₂ 0) :
    concatCurve d₁ f₁ f₂ (d₁ + d₂) = f₂ d₂ := by
  unfold concatCurve
  split_ifs with h
  · have : d₂ = 0 := by linarith
    subst this; simpa using hglue
  · rw [add_sub_cancel_left]

private lemma concatCurve_mem {d₁ d₂ : ℝ} {f₁ f₂ : ℝ → Plane} {Z : Set Plane}
    (h₁ : ∀ t ∈ Set.Icc 0 d₁, f₁ t ∈ Z)
    (h₂ : ∀ t ∈ Set.Icc 0 d₂, f₂ t ∈ Z)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (d₁ + d₂)) :
    concatCurve d₁ f₁ f₂ t ∈ Z := by
  unfold concatCurve
  split_ifs with h
  · exact h₁ t ⟨ht.1, h⟩
  · exact h₂ (t - d₁) ⟨by linarith, by linarith [ht.2]⟩

/-! ### 6. Active-duration 1-Lipschitz curves & single-cap surgery -/

/-- A 1-Lipschitz curve on `[0, L]` from `A` to `B` that reaches `B` by time `L_act`
and waits at `B` on `[L_act, L]`. -/
def IsActiveCurve (A B : Plane) (L L_act : ℝ) (f : ℝ → Plane) : Prop :=
  0 ≤ L_act ∧ L_act ≤ L ∧
  LipschitzOnWith 1 f (Set.Icc 0 L) ∧
  f 0 = A ∧
  ∀ t ∈ Set.Icc L_act L, f t = B

/-- Single-cap surgery preserving prefix/suffix original clock speed and controlling
the bad-time Lebesgue measure by an additive `24 * b` (in fact `12 * b`). -/
theorem single_cap_d2_surgery (p : ℕ → Plane) (i : ℕ) (J : Finset ℕ) (c : Plane) (b : ℝ)
    (hb : 0 < b) {A B : Plane} {L L_act : ℝ} {f : ℝ → Plane}
    (hf : IsActiveCurve A B L L_act f)
    (hA_wit : A ∈ openCap p i J c b → ∃ k ∈ J.erase i, A ∈ Metric.closedBall (p k) 1)
    (hB_wit : B ∈ openCap p i J c b → ∃ k ∈ J.erase i, B ∈ Metric.closedBall (p k) 1)
    (hbudget : L_act + 24 * b ≤ L) :
    ∃ (L'_act : ℝ) (g : ℝ → Plane),
      IsActiveCurve A B L L'_act g ∧
      L'_act ≤ L_act + 24 * b ∧
      (∀ t ∈ Set.Icc 0 L,
        g t ∈ (f '' Set.Icc 0 L \ openCap p i J c b) ∪
          (frontier (openCap p i J c b) ∪ twiceRegion p)) ∧
      (∀ K : Set Plane, B ∈ K →
        volume {t ∈ Set.Icc 0 L | g t ∉ K} ≤
          volume {t ∈ Set.Icc 0 L | f t ∉ K} + ENNReal.ofReal (24 * b)) := by
  let H := openCap p i J c b
  have hH_open : IsOpen H := openCap_isOpen p i J c b
  have hH_conv : Convex ℝ H := openCap_convex p i J c b
  have hH_sub : H ⊆ Metric.ball c b := openCap_subset_ball p i J c b
  rcases hf with ⟨hLact_nn, hLact_le, hf_lip, hf0, hf_wait⟩
  by_cases hhit : ∃ t ∈ Set.Icc 0 L, f t ∈ H
  · -- Curve hits H: perform time-shift surgery.
    have hH_ne : H.Nonempty := ⟨f hhit.choose, hhit.choose_spec.2⟩
    let S : Set ℝ := {t ∈ Set.Icc 0 L_act | f t ∈ H}
    have hS_ne : S.Nonempty := by
      obtain ⟨t, ht, hft⟩ := hhit
      by_cases htle : t ≤ L_act
      · exact ⟨t, ⟨ht.1, htle⟩, hft⟩
      · have hB : B ∈ H := by rwa [hf_wait t ⟨by linarith, ht.2⟩] at hft
        exact ⟨L_act, ⟨hLact_nn, le_rfl⟩, by rwa [hf_wait L_act ⟨le_rfl, hLact_le⟩]⟩
    let t_minus : ℝ := sInf S
    let t_plus : ℝ := sSup S
    have ht_m_nn : 0 ≤ t_minus := le_csInf hS_ne fun _ ht => ht.1.1
    have ht_p_le : t_plus ≤ L_act := csSup_le hS_ne fun _ ht => ht.1.2
    have ht_mp : t_minus ≤ t_plus := by
      obtain ⟨t, ht⟩ := hS_ne
      exact (csInf_le (show BddBelow S from ⟨0, fun _ h => h.1.1⟩) ht).trans
        (le_csSup (show BddAbove S from ⟨L_act, fun _ h => h.1.2⟩) ht)
    have ht_m_Icc : t_minus ∈ Set.Icc 0 L := ⟨ht_m_nn, ht_mp.trans (ht_p_le.trans hLact_le)⟩
    have ht_p_Icc : t_plus ∈ Set.Icc 0 L := ⟨ht_m_nn.trans ht_mp, ht_p_le.trans hLact_le⟩
    have hf_before : ∀ t ∈ Set.Ico 0 t_minus, f t ∉ H := fun t ht hft =>
      not_lt_of_ge (csInf_le (show BddBelow S from ⟨0, fun _ h => h.1.1⟩)
        ⟨⟨ht.1, (ht.2.le.trans ht_mp).trans ht_p_le⟩, hft⟩) ht.2
    have hf_after : ∀ t ∈ Set.Ioc t_plus L_act, f t ∉ H := fun t ht hft =>
      not_lt_of_ge (le_csSup (show BddAbove S from ⟨L_act, fun _ h => h.1.2⟩)
        ⟨⟨ht_m_nn.trans (ht_mp.trans ht.1.le), ht.2⟩, hft⟩) ht.1
    have hf_m_cl : f t_minus ∈ closure H := by
      obtain ⟨u, huS, hu_lt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_one t_minus)
      have hseq_exists : ∀ n : ℕ, ∃ s ∈ S, s < t_minus + 1 / (n + 1 : ℝ) := fun n =>
        exists_lt_of_csInf_lt hS_ne (by linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity])
      choose seq hseq_S hseq_lt using hseq_exists
      have hseq_tend : Filter.Tendsto seq Filter.atTop (nhds t_minus) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
          (fun n => csInf_le ⟨0, fun _ h => h.1.1⟩ (hseq_S n)) (fun n => (hseq_lt n).le)
        simpa using (tendsto_const_nhds (x := t_minus)).add tendsto_one_div_add_atTop_nhds_zero_nat
      have hf_tend : Filter.Tendsto (fun n => f (seq n)) Filter.atTop (nhds (f t_minus)) :=
        (hf_lip.continuousOn.continuousWithinAt ht_m_Icc).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend
            (Filter.Eventually.of_forall fun n => ⟨(hseq_S n).1.1, (hseq_S n).1.2.trans hLact_le⟩))
      exact mem_closure_of_tendsto hf_tend (Filter.Eventually.of_forall fun n => (hseq_S n).2)
    have hf_p_cl : f t_plus ∈ closure H := by
      have hseq_exists : ∀ n : ℕ, ∃ s ∈ S, t_plus - 1 / (n + 1 : ℝ) < s := fun n =>
        exists_lt_of_lt_csSup hS_ne (by linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity])
      choose seq hseq_S hseq_gt using hseq_exists
      have hseq_tend : Filter.Tendsto seq Filter.atTop (nhds t_plus) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
          (fun n => (hseq_gt n).le) (fun n => le_csSup ⟨L_act, fun _ h => h.1.2⟩ (hseq_S n))
        simpa using (tendsto_const_nhds (x := t_plus)).sub tendsto_one_div_add_atTop_nhds_zero_nat
      have hf_tend : Filter.Tendsto (fun n => f (seq n)) Filter.atTop (nhds (f t_plus)) :=
        (hf_lip.continuousOn.continuousWithinAt ht_p_Icc).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend
            (Filter.Eventually.of_forall fun n => ⟨(hseq_S n).1.1, (hseq_S n).1.2.trans hLact_le⟩))
      exact mem_closure_of_tendsto hf_tend (Filter.Eventually.of_forall fun n => (hseq_S n).2)
    -- Left exit segment [f t_minus, q_minus]
    have hex_left : ∃ (q_m : Plane) (d_L : ℝ) (σ_L : ℝ → Plane),
        q_m ∈ frontier H ∧ 0 ≤ d_L ∧ d_L ≤ 2 * b ∧
        LipschitzOnWith 1 σ_L (Set.Icc 0 d_L) ∧
        σ_L 0 = f t_minus ∧ σ_L d_L = q_m ∧
        ∀ s ∈ Set.Icc 0 d_L, σ_L s ∈ frontier H ∪ twiceRegion p := by
      by_cases hA : A ∈ H
      · have htm0 : t_minus = 0 :=
          le_antisymm (csInf_le ⟨0, fun _ h => h.1.1⟩ ⟨⟨le_rfl, hLact_nn⟩, by rwa [hf0]⟩) ht_m_nn
        obtain ⟨kA, hkA, hAkA⟩ := hA_wit hA
        obtain ⟨q_m, hqm_fr, hdist_Aqm, hseg_twice⟩ :=
          exists_endpoint_exit_segment p i J c b hb hA hkA hAkA
        refine ⟨q_m, dist A q_m, segCurve A q_m, hqm_fr, dist_nonneg, hdist_Aqm,
          segCurve_lipschitzOn A q_m, ?_, segCurve_end A q_m,
          fun s hs => Or.inr (segCurve_mem_of_seg A q_m hseg_twice hs)⟩
        rw [htm0, hf0, segCurve_zero]
      · have hfm_not_H : f t_minus ∉ H := by
          by_cases htm0 : t_minus = 0
          · rwa [htm0, hf0]
          · intro hmem
            have htm_pos : 0 < t_minus := lt_of_le_of_ne ht_m_nn (Ne.symm htm0)
            obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
              (hf_lip.continuousOn.continuousWithinAt ht_m_Icc)
              (Metric.isOpen_iff.mp hH_open (f t_minus) hmem).choose
              (Metric.isOpen_iff.mp hH_open (f t_minus) hmem).choose_spec.1
            let s : ℝ := max 0 (t_minus - δ / 2)
            have hs_lt : s < t_minus := max_lt htm_pos (by linarith)
            have hs_dist : dist s t_minus < δ := by
              rw [Real.dist_eq, abs_of_neg (by linarith)]
              linarith [le_max_right (0 : ℝ) (t_minus - δ / 2)]
            have hs_in : s ∈ Set.Icc 0 L := ⟨le_max_left _ _, hs_lt.le.trans ht_m_Icc.2⟩
            have hfs_in : f s ∈ H :=
              (Metric.isOpen_iff.mp hH_open (f t_minus) hmem).choose_spec.2 (hδ hs_in hs_dist)
            exact hf_before s ⟨le_max_left _ _, hs_lt⟩ hfs_in
        have hfm_fr : f t_minus ∈ frontier H := ⟨hf_m_cl, by rwa [hH_open.interior_eq]⟩
        exact ⟨f t_minus, 0, fun _ => f t_minus, hfm_fr, le_rfl, by linarith,
          (LipschitzOnWith.of_dist_le_mul fun _ _ _ _ => by simp), rfl, rfl, fun _ _ => Or.inl hfm_fr⟩
    -- Right exit segment [q_plus, f t_plus]
    have hex_right : ∃ (q_p : Plane) (d_R : ℝ) (σ_R : ℝ → Plane),
        q_p ∈ frontier H ∧ 0 ≤ d_R ∧ d_R ≤ 2 * b ∧
        LipschitzOnWith 1 σ_R (Set.Icc 0 d_R) ∧
        σ_R 0 = q_p ∧ σ_R d_R = f t_plus ∧
        ∀ s ∈ Set.Icc 0 d_R, σ_R s ∈ frontier H ∪ twiceRegion p := by
      by_cases hB : B ∈ H
      · have htpL : t_plus = L_act :=
          le_antisymm ht_p_le
            (le_csSup ⟨L_act, fun _ h => h.1.2⟩ ⟨⟨hLact_nn, le_rfl⟩, by rwa [hf_wait L_act ⟨le_rfl, hLact_le⟩]⟩)
        obtain ⟨kB, hkB, hBkB⟩ := hB_wit hB
        obtain ⟨q_p, hqp_fr, hdist_Bqp, hseg_twice⟩ :=
          exists_endpoint_exit_segment p i J c b hb hB hkB hBkB
        refine ⟨q_p, dist q_p B, segCurve q_p B, hqp_fr, dist_nonneg,
          by rwa [dist_comm], segCurve_lipschitzOn q_p B, segCurve_zero q_p B, ?_,
          fun s hs => Or.inr (segCurve_mem_of_seg q_p B (fun t ht => by
            have := hseg_twice (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
            convert this using 1; module) hs)⟩
        rw [htpL, hf_wait L_act ⟨le_rfl, hLact_le⟩, segCurve_end]
      · have hfp_not_H : f t_plus ∉ H := by
          by_cases htpL : t_plus = L_act
          · rwa [htpL, hf_wait L_act ⟨le_rfl, hLact_le⟩]
          · intro hmem
            have htp_lt : t_plus < L_act := lt_of_le_of_ne ht_p_le htpL
            obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
              (hf_lip.continuousOn.continuousWithinAt ht_p_Icc)
              (Metric.isOpen_iff.mp hH_open (f t_plus) hmem).choose
              (Metric.isOpen_iff.mp hH_open (f t_plus) hmem).choose_spec.1
            let s : ℝ := min L_act (t_plus + δ / 2)
            have hs_gt : t_plus < s := lt_min htp_lt (by linarith)
            have hs_dist : dist s t_plus < δ := by
              rw [Real.dist_eq, abs_of_pos (by linarith)]
              linarith [min_le_right L_act (t_plus + δ / 2)]
            have hs_in : s ∈ Set.Icc 0 L :=
              ⟨ht_p_Icc.1.trans hs_gt.le, (min_le_left _ _).trans hLact_le⟩
            have hfs_in : f s ∈ H :=
              (Metric.isOpen_iff.mp hH_open (f t_plus) hmem).choose_spec.2 (hδ hs_in hs_dist)
            exact hf_after s ⟨hs_gt, min_le_left _ _⟩ hfs_in
        have hfp_fr : f t_plus ∈ frontier H := ⟨hf_p_cl, by rwa [hH_open.interior_eq]⟩
        exact ⟨f t_plus, 0, fun _ => f t_plus, hfp_fr, le_rfl, by linarith,
          (LipschitzOnWith.of_dist_le_mul fun _ _ _ _ => by simp), rfl, rfl, fun _ _ => Or.inl hfp_fr⟩
    obtain ⟨q_m, d_L, σ_L, hqm_fr, hdL_nn, hdL_le, hσL_lip, hσL0, hσLd, hσL_mem⟩ := hex_left
    obtain ⟨q_p, d_R, σ_R, hqp_fr, hdR_nn, hdR_le, hσR_lip, hσR0, hσRd, hσR_mem⟩ := hex_right
    obtain ⟨d_M, σ_M, hdM_nn, hdM_le, hσM_lip, hσM0, hσMd, hσM_mem⟩ :=
      exists_frontier_detour_curve hb hH_open hH_conv hH_ne hH_sub hqm_fr hqp_fr
    -- Combine σ_L, σ_M, σ_R into a single replacement curve r on [0, d_rep].
    let d_rep : ℝ := d_L + d_M + d_R
    have hd_rep_nn : 0 ≤ d_rep := by linarith
    have hd_rep_le : d_rep ≤ 24 * b := by linarith
    let r₁ := concatCurve d_L σ_L σ_M
    let r := concatCurve (d_L + d_M) r₁ σ_R
    have hr₁_lip : LipschitzOnWith 1 r₁ (Set.Icc 0 (d_L + d_M)) :=
      concatCurve_lipschitzOn hdL_nn hdM_nn hσL_lip hσM_lip (hσLd.trans hσM0.symm)
    have hr_lip : LipschitzOnWith 1 r (Set.Icc 0 d_rep) :=
      concatCurve_lipschitzOn (by linarith) hdR_nn hr₁_lip hσR_lip
        ((concatCurve_end hdM_nn (hσLd.trans hσM0.symm)).trans (hσMd.trans hσR0.symm))
    have hr0 : r 0 = f t_minus := by
      simp only [r, r₁]
      rw [concatCurve_zero (by linarith), concatCurve_zero hdL_nn, hσL0]
    have hrend : r d_rep = f t_plus := by
      simp only [r, r₁, d_rep]
      rw [concatCurve_end hdR_nn
        ((concatCurve_end hdM_nn (hσLd.trans hσM0.symm)).trans (hσMd.trans hσR0.symm)), hσRd]
    have hr_mem : ∀ s ∈ Set.Icc 0 d_rep, r s ∈ frontier H ∪ twiceRegion p := fun s hs =>
      concatCurve_mem
        (fun u hu => concatCurve_mem hσL_mem (fun v hv => Or.inl (hσM_mem v hv)) hu)
        hσR_mem hs
    -- Build g on [0, L] by preserving prefix [0, t_minus], inserting r, shifting suffix [t_plus, L_act].
    let d_suf : ℝ := L_act - t_plus
    have hd_suf_nn : 0 ≤ d_suf := sub_nonneg.mpr ht_p_le
    let L'_act : ℝ := t_minus + d_rep + d_suf
    have hL'_le : L'_act ≤ L_act + 24 * b := by simp only [L'_act, d_suf]; linarith
    have hL'_le_L : L'_act ≤ L := hL'_le.trans hbudget
    let g_pre := concatCurve t_minus f r
    let g_act := concatCurve (t_minus + d_rep) g_pre (fun s => f (t_plus + s))
    let g : ℝ → Plane := fun t => if t ≤ L'_act then g_act t else B
    have hf_pre_lip : LipschitzOnWith 1 f (Set.Icc 0 t_minus) :=
      hf_lip.mono (Set.Icc_subset_Icc_right ht_m_Icc.2)
    have hf_suf_lip : LipschitzOnWith 1 (fun s => f (t_plus + s)) (Set.Icc 0 d_suf) := by
      refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ => ?_
      have h1 : t_plus + s₁ ∈ Set.Icc 0 L :=
        ⟨by linarith [ht_p_Icc.1, hs₁.1], by linarith [hs₁.2, hLact_le]⟩
      have h2 : t_plus + s₂ ∈ Set.Icc 0 L :=
        ⟨by linarith [ht_p_Icc.1, hs₂.1], by linarith [hs₂.2, hLact_le]⟩
      have := hf_lip.dist_le_mul (t_plus + s₁) h1 (t_plus + s₂) h2
      simpa [Real.dist_eq, add_sub_add_left_eq_sub] using this
    have hg_pre_lip : LipschitzOnWith 1 g_pre (Set.Icc 0 (t_minus + d_rep)) :=
      concatCurve_lipschitzOn ht_m_nn hd_rep_nn hf_pre_lip hr_lip hr0.symm
    have hg_act_lip : LipschitzOnWith 1 g_act (Set.Icc 0 L'_act) :=
      concatCurve_lipschitzOn (by linarith) hd_suf_nn hg_pre_lip hf_suf_lip
        ((concatCurve_end hd_rep_nn hr0.symm).trans (by simpa using hrend))
    have hg_act_end : g_act L'_act = B := by
      simp only [g_act, g_pre, L'_act]
      rw [concatCurve_end hd_suf_nn
        ((concatCurve_end hd_rep_nn hr0.symm).trans (by simpa using hrend))]
      have : t_plus + d_suf = L_act := by simp only [d_suf]; ring
      rw [this, hf_wait L_act ⟨le_rfl, hLact_le⟩]
    have hg_lip : LipschitzOnWith 1 g (Set.Icc 0 L) := by
      have hB_lip : LipschitzOnWith 1 (fun _ : ℝ => B) (Set.Icc 0 (L - L'_act)) :=
        LipschitzOnWith.of_dist_le_mul fun _ _ _ _ => by simp
      have := concatCurve_lipschitzOn (by linarith : 0 ≤ L'_act) (sub_nonneg.mpr hL'_le_L)
        hg_act_lip hB_lip hg_act_end
      rw [add_sub_cancel] at this
      exact this
    have hg0 : g 0 = A := by
      change (if (0 : ℝ) ≤ L'_act then g_act 0 else B) = A
      rw [ite_eq_left (by linarith)]
      simp only [g_act, g_pre]
      rw [concatCurve_zero (by linarith), concatCurve_zero ht_m_nn, hf0]
    have hg_wait : ∀ t ∈ Set.Icc L'_act L, g t = B := by
      intro t ht
      change (if t ≤ L'_act then g_act t else B) = B
      split_ifs with h
      · rw [le_antisymm h ht.1, hg_act_end]
      · rfl
    refine ⟨L'_act, g, ⟨by linarith, hL'_le_L, hg_lip, hg0, hg_wait⟩, hL'_le, ?_, ?_⟩
    · intro t ht
      by_cases hwait : L'_act < t
      · rw [hg_wait t ⟨hwait.le, ht.2⟩]
        by_cases hB : B ∈ H
        · obtain ⟨kB, hkB, hBkB⟩ := hB_wit hB
          have hBi : B ∈ Metric.closedBall (p i) 1 := by
            rw [Metric.mem_closedBall]
            exact (mem_iInter₂.mp hB.2 kB hkB).le.trans (Metric.mem_closedBall.mp hBkB)
          exact Or.inr (Or.inr ⟨i, kB, (Finset.mem_erase.mp hkB).1.symm, hBi, hBkB⟩)
        · exact Or.inl ⟨⟨L, ⟨by linarith, le_rfl⟩, hf_wait L ⟨hLact_le, le_rfl⟩⟩, hB⟩
      · have ht_le : t ≤ L'_act := le_of_not_gt hwait
        have hgt_eq : g t = g_act t := ite_eq_left ht_le
        rw [hgt_eq]
        unfold g_act g_pre concatCurve
        split_ifs with h1 h2
        · by_cases heq : t = t_minus
          · rw [heq, ← hr0]
            exact Or.inr (hr_mem 0 ⟨le_rfl, hd_rep_nn⟩)
          · exact Or.inl ⟨⟨t, ⟨ht.1, (lt_of_le_of_ne h2 heq).le.trans ht_m_Icc.2⟩, rfl⟩,
              hf_before t ⟨ht.1, lt_of_le_of_ne h2 heq⟩⟩
        · exact Or.inr (hr_mem (t - t_minus) ⟨by linarith, by linarith⟩)
        · have hs_gt : t_plus < t_plus + (t - (t_minus + d_rep)) := by linarith
          have hs_le : t_plus + (t - (t_minus + d_rep)) ≤ L_act := by
            simp only [L'_act, d_suf] at ht_le; linarith
          exact Or.inl ⟨⟨t_plus + (t - (t_minus + d_rep)),
            ⟨ht_p_Icc.1.trans hs_gt.le, hs_le.trans hLact_le⟩, rfl⟩,
            hf_after _ ⟨hs_gt, hs_le⟩⟩
    · intro K hBK
      let bad_f : Set ℝ := {t ∈ Set.Icc 0 L | f t ∉ K}
      let bad_g : Set ℝ := {t ∈ Set.Icc 0 L | g t ∉ K}
      let P1 : Set ℝ := bad_f ∩ Set.Ico 0 t_minus
      let P2 : Set ℝ := Set.Icc t_minus (t_minus + d_rep)
      let P3_src : Set ℝ := bad_f ∩ Set.Ioc t_plus L_act
      let P3 : Set ℝ := (fun s => s + (t_minus + d_rep - t_plus)) '' P3_src
      have hsub_bad : bad_g ⊆ P1 ∪ (P2 ∪ P3) := by
        intro t ⟨ht, hgt⟩
        have htle : t ≤ L'_act := by
          by_contra h
          exact hgt (by rw [hg_wait t ⟨by linarith, ht.2⟩]; exact hBK)
        have hact : g_act t ∉ K := by
          change (if t ≤ L'_act then g_act t else B) ∉ K at hgt
          rwa [if_pos htle] at hgt
        by_cases h1 : t < t_minus
        · left
          have hft : g_act t = f t := by
            unfold g_act g_pre concatCurve
            rw [if_pos (by linarith), if_pos h1.le]
          rw [hft] at hact
          exact ⟨⟨ht, hact⟩, ⟨ht.1, h1⟩⟩
        · right
          by_cases h2 : t ≤ t_minus + d_rep
          · left; exact ⟨le_of_not_gt h1, h2⟩
          · right
            have hft : g_act t = f (t_plus + (t - (t_minus + d_rep))) := by
              unfold g_act concatCurve
              rw [if_neg (by linarith)]
            rw [hft] at hact
            refine ⟨t_plus + (t - (t_minus + d_rep)), ⟨⟨⟨by linarith [ht_p_Icc.1], by
              simp only [L'_act, d_suf] at htle; linarith⟩, hact⟩,
              ⟨by linarith, by simp only [L'_act, d_suf] at htle; linarith⟩⟩, by ring⟩
      have hvol_P3 : volume P3 = volume P3_src := by
        have : P3 = (· + (t_minus + d_rep - t_plus)) '' P3_src := rfl
        rw [this, Set.image_add_right, measure_preimage_add_right]
      have hP13_disj : Disjoint P1 P3_src := by
        rw [Set.disjoint_iff]
        intro t ⟨⟨_, _, hlt⟩, ⟨_, hgt, _⟩⟩
        linarith
      have hP13_sub : P1 ∪ P3_src ⊆ bad_f :=
        union_subset inter_subset_left inter_subset_left
      have hmeas_P13 : volume P1 + volume P3_src ≤ volume bad_f := by
        have hdisj_I : Disjoint (Set.Ico 0 t_minus) (Set.Ioc t_plus L_act) :=
          Set.disjoint_iff.mpr fun t ⟨h1, h2⟩ => by linarith [h1.2, h2.1]
        have h1 : volume (bad_f ∩ Set.Ico 0 t_minus) + volume (bad_f \ Set.Ico 0 t_minus) =
            volume bad_f :=
          measure_inter_add_diff bad_f measurableSet_Ico
        have h2 : P3_src ⊆ bad_f \ Set.Ico 0 t_minus := fun t ⟨ht_bad, ht_Ioc⟩ =>
          ⟨ht_bad, fun ht_Ico => Set.disjoint_left.mp hdisj_I ht_Ico ht_Ioc⟩
        calc volume P1 + volume P3_src
            ≤ volume (bad_f ∩ Set.Ico 0 t_minus) + volume (bad_f \ Set.Ico 0 t_minus) :=
              add_le_add le_rfl (measure_mono h2)
          _ = volume bad_f := h1
      have hvol_P2 : volume P2 ≤ ENNReal.ofReal (24 * b) := by
        rw [Real.volume_Icc]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      calc volume bad_g
          ≤ volume (P1 ∪ (P2 ∪ P3)) := measure_mono hsub_bad
        _ ≤ volume P1 + volume (P2 ∪ P3) := measure_union_le _ _
        _ ≤ volume P1 + (volume P2 + volume P3) := add_le_add le_rfl (measure_union_le _ _)
        _ = (volume P1 + volume P3_src) + volume P2 := by rw [hvol_P3]; ring
        _ ≤ volume bad_f + ENNReal.ofReal (24 * b) := add_le_add hmeas_P13 hvol_P2
  · -- Curve does not hit H: keep f unchanged.
    push Not at hhit
    exact ⟨L_act, f, ⟨hLact_nn, hLact_le, hf_lip, hf0, hf_wait⟩, by linarith,
      fun t ht => Or.inl ⟨⟨t, ht, rfl⟩, hhit t ht⟩,
      fun _ _ => le_self_add⟩

/-! ### 7. Two-cap step & `d2_single_step_avoidRange` -/

/-- Absolute constant for single-step duration growth: `C₂ = 24 * 96 = 2304`. -/
def C₂_const : ℝ := 2304

lemma C₂_const_pos : 0 < C₂_const := by unfold C₂_const; norm_num

/-- Single-step surgery from `avoidRange p i` to `avoidRange p (i + 1)` with duration
growth at most `C₂ * (voronoiArea p i + epsSeq i)` and bad-time measure growth controlled
by the same bound. -/
theorem d2_single_step_avoidRange
    (p : ℕ → Plane)
    (hcov : ∀ x : Plane, ∃ k : ℕ, x ∈ Metric.closedBall (p k) 1)
    {A B : Plane} {N i : ℕ} (hi : N ≤ i)
    (hA_wit : ∃ k₁ k₂ : ℕ, k₁ ∈ Finset.range N ∧ k₂ ∈ Finset.range N ∧ k₁ ≠ k₂ ∧
      A ∈ Metric.closedBall (p k₁) 1 ∧ A ∈ Metric.closedBall (p k₂) 1)
    (hB_wit : ∃ k₁ k₂ : ℕ, k₁ ∈ Finset.range N ∧ k₂ ∈ Finset.range N ∧ k₁ ≠ k₂ ∧
      B ∈ Metric.closedBall (p k₁) 1 ∧ B ∈ Metric.closedBall (p k₂) 1)
    {L L_act : ℝ} {f : ℝ → Plane}
    (hf : IsActiveCurve A B L L_act f)
    (himg : ∀ t ∈ Set.Icc 0 L, f t ∈ avoidRange p i)
    (hbudget : L_act + C₂_const * (voronoiArea p i + epsSeq i) ≤ L) :
    ∃ (L'_act : ℝ) (g : ℝ → Plane),
      IsActiveCurve A B L L'_act g ∧
      L'_act ≤ L_act + C₂_const * (voronoiArea p i + epsSeq i) ∧
      (∀ t ∈ Set.Icc 0 L, g t ∈ avoidRange p (i + 1)) ∧
      (∀ t ∈ Set.Icc 0 L, g t ∈ Metric.closedBall A L) ∧
      (∀ K : Set Plane, B ∈ K →
        volume {t ∈ Set.Icc 0 L | g t ∉ K} ≤
          volume {t ∈ Set.Icc 0 L | f t ∉ K} +
            ENNReal.ofReal (C₂_const * (voronoiArea p i + epsSeq i))) := by
  let J : Finset ℕ := Finset.range (i + 1)
  have hAi : ∃ k ∈ J.erase i, A ∈ Metric.closedBall (p k) 1 := by
    obtain ⟨k₁, k₂, hk₁, hk₂, hne, h1, h2⟩ := hA_wit
    by_cases h : k₁ = i
    · refine ⟨k₂, Finset.mem_erase.mpr ⟨by intro he; exact hne (h.trans he.symm),
        Finset.mem_range.mpr (by have := Finset.mem_range.mp hk₂; omega)⟩, h2⟩
    · refine ⟨k₁, Finset.mem_erase.mpr ⟨h,
        Finset.mem_range.mpr (by have := Finset.mem_range.mp hk₁; omega)⟩, h1⟩
  have hBi : ∃ k ∈ J.erase i, B ∈ Metric.closedBall (p k) 1 := by
    obtain ⟨k₁, k₂, hk₁, hk₂, hne, h1, h2⟩ := hB_wit
    by_cases h : k₁ = i
    · refine ⟨k₂, Finset.mem_erase.mpr ⟨by intro he; exact hne (h.trans he.symm),
        Finset.mem_range.mpr (by have := Finset.mem_range.mp hk₂; omega)⟩, h2⟩
    · refine ⟨k₁, Finset.mem_erase.mpr ⟨h,
        Finset.mem_range.mpr (by have := Finset.mem_range.mp hk₁; omega)⟩, h1⟩
  have hgrow_nn : 0 ≤ C₂_const * (voronoiArea p i + epsSeq i) := by
    unfold C₂_const
    linarith [voronoiArea_nonneg p i, epsSeq_pos i]
  have hball_mem : ∀ {g : ℝ → Plane}, LipschitzOnWith 1 g (Set.Icc 0 L) → g 0 = A →
      ∀ t ∈ Set.Icc 0 L, g t ∈ Metric.closedBall A L := by
    intro g hglip hg0 t ht
    rw [Metric.mem_closedBall, ← hg0]
    have := hglip.dist_le_mul t ht 0 ⟨le_rfl, ht.1.trans ht.2⟩
    rw [NNReal.coe_one, one_mul, Real.dist_eq, sub_zero, abs_of_nonneg ht.1] at this
    exact this.trans ht.2
  by_cases hhit_S : ∃ t ∈ Set.Icc 0 L, singlyCovered p i (f t)
  · obtain ⟨x_hit, _, hx_hit⟩ := hhit_S
    obtain ⟨cover⟩ := exists_two_balls_covering_singlyCovered p hcov i ⟨f x_hit, hx_hit⟩
    cases cover with
    | one c b hb hcover hrad =>
      have hb_le : 24 * b ≤ C₂_const * (voronoiArea p i + epsSeq i) := by
        unfold C₂_const; linarith
      obtain ⟨L'_act, g, hg, hL'_le, hg_img, hg_meas⟩ :=
        single_cap_d2_surgery p i J c b hb hf (fun _ => hAi) (fun _ => hBi) (by linarith)
      have hball_cov : ∀ z, singlyCovered p i z → z ∈ Metric.closedBall c b → z ∈ Metric.ball c b :=
        fun z hz _ => hcover hz
      refine ⟨L'_act, g, hg, hL'_le.trans (by linarith), ?_,
        hball_mem hg.2.2.1 hg.2.2.2.1,
        fun K hBK => (hg_meas K hBK).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hb_le))⟩
      intro t ht
      rcases hg_img t ht with ⟨⟨s, hs, hfs⟩, hnotH⟩ | hfr | htw
      · intro j hj
        by_cases hji : j = i
        · rw [hji]
          intro hsing
          exact hnotH (mem_openCap_of_singlyCovered p i J c b hsing (hcover hsing))
        · rw [← hfs]
          exact himg s hs j (Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
      · exact frontier_openCap_avoidFinset p i J c b hball_cov hfr
      · exact twiceRegion_subset_avoidFinset p J htw
    | two c₁ c₂ b₁ b₂ hb₁ hb₂ hcover hdisj hrad =>
      have hsum_le : 24 * b₁ + 24 * b₂ ≤ C₂_const * (voronoiArea p i + epsSeq i) := by
        unfold C₂_const; linarith
      have hball_cov₁ : ∀ z, singlyCovered p i z → z ∈ Metric.closedBall c₁ b₁ → z ∈ Metric.ball c₁ b₁ := by
        intro z hz hcb₁
        rcases hcover hz with h1 | h2
        · exact h1
        · exact False.elim (Set.disjoint_left.mp hdisj hcb₁ (Metric.ball_subset_closedBall h2))
      have hball_cov₂ : ∀ z, singlyCovered p i z → z ∈ Metric.closedBall c₂ b₂ → z ∈ Metric.ball c₂ b₂ := by
        intro z hz hcb₂
        rcases hcover hz with h1 | h2
        · exact False.elim (Set.disjoint_left.mp hdisj (Metric.ball_subset_closedBall h1) hcb₂)
        · exact h2
      obtain ⟨L₁, g₁, hg₁, hL₁_le, hg₁_img, hg₁_meas⟩ :=
        single_cap_d2_surgery p i J c₁ b₁ hb₁ hf (fun _ => hAi) (fun _ => hBi) (by linarith)
      obtain ⟨L₂, g₂, hg₂, hL₂_le, hg₂_img, hg₂_meas⟩ :=
        single_cap_d2_surgery p i J c₂ b₂ hb₂ hg₁ (fun _ => hAi) (fun _ => hBi) (by linarith)
      refine ⟨L₂, g₂, hg₂, by linarith, ?_, hball_mem hg₂.2.2.1 hg₂.2.2.2.1, ?_⟩
      · intro t ht
        rcases hg₂_img t ht with ⟨⟨s, hs, hgs⟩, hnotH₂⟩ | hfr₂ | htw₂
        · rw [← hgs]
          rcases hg₁_img s hs with ⟨⟨u, hu, hfu⟩, hnotH₁⟩ | hfr₁ | htw₁
          · intro j hj
            by_cases hji : j = i
            · rw [hji]
              intro hsing
              rcases hcover hsing with h1 | h2
              · exact hnotH₁ (mem_openCap_of_singlyCovered p i J c₁ b₁ hsing h1)
              · rw [hgs] at hsing h2
                exact hnotH₂ (mem_openCap_of_singlyCovered p i J c₂ b₂ hsing h2)
            · rw [← hfu]
              exact himg u hu j (Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
          · exact frontier_openCap_avoidFinset p i J c₁ b₁ hball_cov₁ hfr₁
          · exact twiceRegion_subset_avoidFinset p J htw₁
        · exact frontier_openCap_avoidFinset p i J c₂ b₂ hball_cov₂ hfr₂
        · exact twiceRegion_subset_avoidFinset p J htw₂
      · intro K hBK
        calc volume {t ∈ Set.Icc 0 L | g₂ t ∉ K}
            ≤ volume {t ∈ Set.Icc 0 L | g₁ t ∉ K} + ENNReal.ofReal (24 * b₂) := hg₂_meas K hBK
          _ ≤ (volume {t ∈ Set.Icc 0 L | f t ∉ K} + ENNReal.ofReal (24 * b₁)) +
                ENNReal.ofReal (24 * b₂) := add_le_add (hg₁_meas K hBK) le_rfl
          _ = volume {t ∈ Set.Icc 0 L | f t ∉ K} + ENNReal.ofReal (24 * b₁ + 24 * b₂) := by
                rw [add_assoc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
          _ ≤ volume {t ∈ Set.Icc 0 L | f t ∉ K} +
                ENNReal.ofReal (C₂_const * (voronoiArea p i + epsSeq i)) :=
                add_le_add le_rfl (ENNReal.ofReal_le_ofReal hsum_le)
  · push Not at hhit_S
    refine ⟨L_act, f, hf, by linarith, ?_, hball_mem hf.2.2.1 hf.2.2.2.1,
      fun _ _ => le_self_add⟩
    intro t ht j hj
    by_cases hji : j = i
    · exact hji ▸ hhit_S t ht
    · exact himg t ht j (Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))

/-! ### 8. Uniform coarse bound on `avoidFinset p F` -/

/-- Area sum of Voronoi cells whose singly-covered piece intersects the segment `[P, Q]`
is at most `4 * dist P Q + 16`. -/
private lemma voronoiArea_segment_finset_sum_le (p : ℕ → Plane)
    (hcov : ∀ x : Plane, ∃ k : ℕ, x ∈ Metric.closedBall (p k) 1)
    (P Q : Plane) (F : Finset ℕ)
    (hF : ∀ i ∈ F, ∃ s ∈ Set.Icc (0 : ℝ) 1, singlyCovered p i ((1 - s) • P + s • Q)) :
    ∑ i ∈ F, voronoiArea p i ≤ 4 * dist P Q + 16 := by
  let D : ℝ := dist P Q
  by_cases hD0 : D = 0
  · have hPQ : P = Q := dist_eq_zero.mp hD0
    have hsub : ∀ i ∈ F, ∃ x, singlyCovered p i x ∧ x ∈ Metric.closedBall P 0 := by
      intro i hi
      obtain ⟨s, _, hs⟩ := hF i hi
      refine ⟨P, ?_, Metric.mem_closedBall_self le_rfl⟩
      convert hs using 1; rw [hPQ]; module
    have hle := voronoiArea_window_finset_sum_le p hcov (Subset.refl (Metric.closedBall P 0)) F hsub
    have hvol : volume.real (Metric.closedBall P (0 + 2)) ≤ 16 := by
      rw [zero_add]
      have hsub_box : Metric.closedBall P 2 ⊆
          (MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))) ''
            (Set.Icc (P 0 - 2) (P 0 + 2) ×ˢ Set.Icc (P 1 - 2) (P 1 + 2)) := by
        intro z hz
        rw [Metric.mem_closedBall, dist_eq_norm] at hz
        refine ⟨(z 0, z 1), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
        · have : |z 0 - P 0| ≤ ‖z - P‖ := by
            have hsq : |z 0 - P 0| ^ 2 ≤ ‖z - P‖ ^ 2 := by
              rw [norm_sq_eq_coords_cap, PiLp.sub_apply, PiLp.sub_apply, sq_abs]
              nlinarith [sq_nonneg (z 1 - P 1)]
            exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq
          linarith [(abs_le.mp (this.trans hz)).1]
        · have : |z 0 - P 0| ≤ ‖z - P‖ := by
            have hsq : |z 0 - P 0| ^ 2 ≤ ‖z - P‖ ^ 2 := by
              rw [norm_sq_eq_coords_cap, PiLp.sub_apply, PiLp.sub_apply, sq_abs]
              nlinarith [sq_nonneg (z 1 - P 1)]
            exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq
          linarith [(abs_le.mp (this.trans hz)).2]
        · have : |z 1 - P 1| ≤ ‖z - P‖ := by
            have hsq : |z 1 - P 1| ^ 2 ≤ ‖z - P‖ ^ 2 := by
              rw [norm_sq_eq_coords_cap, PiLp.sub_apply, PiLp.sub_apply, sq_abs]
              nlinarith [sq_nonneg (z 0 - P 0)]
            exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq
          linarith [(abs_le.mp (this.trans hz)).1]
        · have : |z 1 - P 1| ≤ ‖z - P‖ := by
            have hsq : |z 1 - P 1| ^ 2 ≤ ‖z - P‖ ^ 2 := by
              rw [norm_sq_eq_coords_cap, PiLp.sub_apply, PiLp.sub_apply, sq_abs]
              nlinarith [sq_nonneg (z 0 - P 0)]
            exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq
          linarith [(abs_le.mp (this.trans hz)).2]
        · ext j; fin_cases j <;> rfl
      let ψ := (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
      have hmp : MeasurePreserving ψ volume volume :=
        (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
      let box := Set.Icc (P 0 - 2) (P 0 + 2) ×ˢ Set.Icc (P 1 - 2) (P 1 + 2)
      have hbox_meas : MeasurableSet box := measurableSet_Icc.prod measurableSet_Icc
      have hvol_box : volume box = ENNReal.ofReal 16 := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring
      have hvol_img : volume (ψ '' box) = ENNReal.ofReal 16 := by
        have himg_eq : ψ '' box = ψ.symm ⁻¹' box := by
          ext y; exact ⟨fun ⟨x, hx, hxy⟩ => by rw [← hxy]; simpa using hx,
            fun hy => ⟨ψ.symm y, hy, ψ.apply_symm_apply y⟩⟩
        rw [himg_eq, hmp.symm.measure_preimage hbox_meas.nullMeasurableSet, hvol_box]
      have hmono : volume (Metric.closedBall P 2) ≤ ENNReal.ofReal 16 :=
        hvol_img ▸ measure_mono hsub_box
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmono
      rwa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 16)] at this
    linarith
  · have hD_pos : 0 < D := lt_of_le_of_ne dist_nonneg (Ne.symm hD0)
    let e : Plane := D⁻¹ • (Q - P)
    have he : ‖e‖ = 1 := by
      simp only [e, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hD_pos]
      rw [← dist_eq_norm, dist_comm]; exact inv_mul_cancel₀ hD_pos.ne'
    let e_perp : Plane := WithLp.toLp 2 ![-e 1, e 0]
    have he2 : (e 0) ^ 2 + (e 1) ^ 2 = 1 := by
      have := norm_sq_eq_coords_cap e; rw [he, one_pow] at this; linarith
    let iso : Plane ≃ₗᵢ[ℝ] Plane :=
      { toFun := fun x => x 0 • e + x 1 • e_perp
        invFun := fun z => WithLp.toLp 2 ![⟪z, e⟫, ⟪z, e_perp⟫]
        map_add' := fun x y => by ext j; fin_cases j <;> simp <;> ring
        map_smul' := fun a x => by ext j; fin_cases j <;> simp <;> ring
        left_inv := fun x => by
          ext j; fin_cases j
          · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
              inner_eq_coords_cap, e_perp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              Matrix.cons_val_one]; linear_combination x 0 * he2
          · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
              inner_eq_coords_cap, e_perp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              Matrix.cons_val_zero]; linear_combination x 1 * he2
        right_inv := fun z => by
          ext j; fin_cases j
          · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
              inner_eq_coords_cap, e_perp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            linear_combination z 0 * he2
          · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
              inner_eq_coords_cap, e_perp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            linear_combination z 1 * he2
        norm_map' := fun x => by
          have hsq : ‖x 0 • e + x 1 • e_perp‖ ^ 2 = ‖x‖ ^ 2 := by
            rw [norm_sq_eq_coords_cap, norm_sq_eq_coords_cap]
            simp only [e_perp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              Matrix.cons_val_zero, Matrix.cons_val_one]
            nlinarith
          exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
    let φ : (ℝ × ℝ) ≃ᵐ Plane :=
      (MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))).trans
        (iso.toHomeomorph.toMeasurableEquiv.trans (Homeomorph.addLeft P).toMeasurableEquiv)
    have hmp : MeasurePreserving φ volume volume :=
      (measurePreserving_add_left volume P).comp
        (iso.measurePreserving.comp
          ((PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm))
    let rect : Set (ℝ × ℝ) := Set.Icc (-2) (D + 2) ×ˢ Set.Icc (-2) 2
    have hrect_meas : MeasurableSet rect := measurableSet_Icc.prod measurableSet_Icc
    have hvol_rect : volume (φ '' rect) = ENNReal.ofReal (4 * D + 16) := by
      have himg_eq : φ '' rect = φ.symm ⁻¹' rect := by
        ext y; exact ⟨fun ⟨x, hx, hxy⟩ => by rw [← hxy]; simpa using hx,
          fun hy => ⟨φ.symm y, hy, φ.apply_symm_apply y⟩⟩
      rw [himg_eq, hmp.symm.measure_preimage hrect_meas.nullMeasurableSet,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
        ← ENNReal.ofReal_mul (by linarith)]
      congr 1; ring
    have hsub : ∀ i ∈ F, countableVoronoiCell p i ⊆ φ '' rect := by
      intro i hi z hz
      obtain ⟨s, hs, hsing⟩ := hF i hi
      let w : Plane := (1 - s) • P + s • Q
      have hw_diff : w - P = (s * D) • e := by
        have hQP : Q - P = D • e := by
          simp only [e, smul_smul, mul_inv_cancel₀ hD_pos.ne', one_smul]
        calc w - P = s • (Q - P) := by simp only [w]; module
          _ = s • (D • e) := by rw [hQP]
          _ = (s * D) • e := by rw [smul_smul]
      have hzw : dist z w ≤ 2 := by
        have h1 : dist z (p i) ≤ 1 := Metric.mem_closedBall.mp (countableVoronoiCell_subset_closedBall p hcov i hz)
        have h2 : dist (p i) w ≤ 1 := by rw [dist_comm]; exact Metric.mem_closedBall.mp hsing.1
        linarith [dist_triangle z (p i) w]
      let u := ⟪z - P, e⟫
      let v := ⟪z - P, e_perp⟫
      have hdiff_eq : (z - P) - (w - P) = z - w := by abel
      have hu_sub : |u - s * D| ≤ 2 := by
        have h1 : ⟪z - w, e⟫ = u - s * D := by
          rw [← hdiff_eq, inner_sub_left, hw_diff, inner_smul_left, real_inner_self_eq_norm_sq, he]
          simp [u]
        have hcs : |⟪z - w, e⟫| ≤ ‖z - w‖ * ‖e‖ := abs_real_inner_le_norm _ _
        rw [h1, he, mul_one, ← dist_eq_norm] at hcs
        exact hcs.trans hzw
      have hv_abs : |v| ≤ 2 := by
        have he_perp_norm : ‖e_perp‖ = 1 := by
          have hsq : ‖e_perp‖ ^ 2 = 1 := by
            rw [norm_sq_eq_coords_cap]; simp only [e_perp, Matrix.cons_val_zero, Matrix.cons_val_one]
            linarith
          nlinarith [norm_nonneg e_perp]
        have h1 : ⟪z - w, e_perp⟫ = v := by
          have horth : ⟪e, e_perp⟫ = 0 := by
            rw [inner_eq_coords_cap]; simp only [e_perp, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
          rw [← hdiff_eq, inner_sub_left, hw_diff, inner_smul_left, horth]; simp [v]
        have hcs : |⟪z - w, e_perp⟫| ≤ ‖z - w‖ * ‖e_perp‖ := abs_real_inner_le_norm _ _
        rw [h1, he_perp_norm, mul_one, ← dist_eq_norm] at hcs
        exact hcs.trans hzw
      refine ⟨(u, v), ⟨⟨?_, ?_⟩, abs_le.mp hv_abs⟩, ?_⟩
      · have := (abs_le.mp hu_sub).1; nlinarith [hs.1, hD_pos]
      · have := (abs_le.mp hu_sub).2; nlinarith [hs.2, hD_pos]
      · change P + iso (WithLp.toLp 2 ![u, v]) = z
        have hinv : iso (iso.symm (z - P)) = z - P := iso.apply_symm_apply (z - P)
        change P + iso (iso.symm (z - P)) = z
        rw [hinv, add_sub_cancel]
    have hae : (F : Set ℕ).Pairwise fun i j =>
        AEDisjoint volume (countableVoronoiCell p i) (countableVoronoiCell p j) := by
      intro i hi j hj hij
      obtain ⟨_, _, hx⟩ := hF i hi
      exact volume_voronoiCell_inter_eq_zero p
        (center_ne_of_singlyCovered_nonempty p i ⟨_, hx⟩ j hij.symm).symm
    have hmeas : ∀ i ∈ F, NullMeasurableSet (countableVoronoiCell p i) volume :=
      fun i _ => (countableVoronoiCell_isClosed p i).measurableSet.nullMeasurableSet
    have hunion : volume (⋃ i ∈ F, countableVoronoiCell p i) = ∑ i ∈ F, volume (countableVoronoiCell p i) :=
      measure_biUnion_finset₀ hae hmeas
    have hle : ∑ i ∈ F, volume (countableVoronoiCell p i) ≤ ENNReal.ofReal (4 * D + 16) :=
      hunion ▸ hvol_rect ▸ measure_mono (iUnion₂_subset hsub)
    have hsum_eq : ∑ i ∈ F, voronoiArea p i = (∑ i ∈ F, volume (countableVoronoiCell p i)).toReal :=
      (ENNReal.toReal_sum fun i _ => volume_voronoiCell_lt_top p hcov i).symm
    rw [hsum_eq]
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (by linarith)] at hto

/-- Uniform coarse intrinsic distance bound on `avoidFinset p F` for all countable coverings
`p` and all finite excluded sets `F`. -/
theorem uniform_coarse_bound_avoidFinset :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (p : ℕ → Plane)
        (hcov : ∀ x : Plane, ∃ i : ℕ, x ∈ Metric.closedBall (p i) 1)
        (F : Finset ℕ) (P Q : Plane),
        P ∈ avoidFinset p F → Q ∈ avoidFinset p F →
        setIntrinsicDist (avoidFinset p F) P Q ≤ ENNReal.ofReal (C₁ * (1 + dist P Q)) := by
  refine ⟨40000, by norm_num, fun p hcov F P Q hP hQ => ?_⟩
  classical
  -- For each endpoint: either it has a witness k ∉ F (so it lies in NO cap of any i ∈ F),
  -- or it lies in some D_i (i ∈ F), in which case since P ∈ avoidFinset p F it has a witness k ≠ i.
  obtain ⟨kP, hkP⟩ := hcov P
  obtain ⟨kQ, hkQ⟩ := hcov Q
  have hP_second : ∀ i ∈ F, P ∈ Metric.closedBall (p i) 1 → ∃ k ≠ i, P ∈ Metric.closedBall (p k) 1 := by
    intro i hi hPi
    by_contra h
    push Not at h
    exact hP i hi ⟨hPi, fun k hki hk => h k hki hk⟩
  have hQ_second : ∀ i ∈ F, Q ∈ Metric.closedBall (p i) 1 → ∃ k ≠ i, Q ∈ Metric.closedBall (p k) 1 := by
    intro i hi hQi
    by_contra h
    push Not at h
    exact hQ i hi ⟨hQi, fun k hki hk => h k hki hk⟩
  -- Collect one witness per endpoint for each i ∈ F where the endpoint is in D_i (or kP, kQ).
  let wP : ℕ → ℕ := fun i =>
    if h : i ∈ F ∧ P ∈ Metric.closedBall (p i) 1 then (hP_second i h.1 h.2).choose else kP
  let wQ : ℕ → ℕ := fun i =>
    if h : i ∈ F ∧ Q ∈ Metric.closedBall (p i) 1 then (hQ_second i h.1 h.2).choose else kQ
  let J : Finset ℕ := F ∪ (F.image wP ∪ F.image wQ)
  have hFJ : F ⊆ J := Finset.subset_union_left
  -- Include kP and kQ in J directly.
  let J' : Finset ℕ := insert kP (insert kQ J)
  have hFJ' : F ⊆ J' := hFJ.trans (by intro x hx; simp [J', hx])
  have hP_cap_wit : ∀ i ∈ F, ∀ c b, P ∈ openCap p i J' c b →
      ∃ k ∈ J'.erase i, P ∈ Metric.closedBall (p k) 1 := by
    intro i hi c b _
    by_cases hPi : P ∈ Metric.closedBall (p i) 1
    · refine ⟨wP i, Finset.mem_erase.mpr ⟨?_, ?_⟩, ?_⟩
      · change (if h : i ∈ F ∧ P ∈ Metric.closedBall (p i) 1 then (hP_second i h.1 h.2).choose else kP) ≠ i
        rw [dite_eq_left ⟨hi, hPi⟩]; exact (hP_second i hi hPi).choose_spec.1
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_right F (Finset.mem_union_left _ (Finset.mem_image_of_mem wP hi))))
      · change P ∈ Metric.closedBall (p (if h : i ∈ F ∧ P ∈ Metric.closedBall (p i) 1 then (hP_second i h.1 h.2).choose else kP)) 1
        rw [dite_eq_left ⟨hi, hPi⟩]; exact (hP_second i hi hPi).choose_spec.2
    · exact ⟨kP, Finset.mem_erase.mpr ⟨fun he => hPi (he ▸ hkP), Finset.mem_insert_self _ _⟩, hkP⟩
  have hQ_cap_wit : ∀ i ∈ F, ∀ c b, Q ∈ openCap p i J' c b →
      ∃ k ∈ J'.erase i, Q ∈ Metric.closedBall (p k) 1 := by
    intro i hi c b _
    by_cases hQi : Q ∈ Metric.closedBall (p i) 1
    · refine ⟨wQ i, Finset.mem_erase.mpr ⟨?_, ?_⟩, ?_⟩
      · change (if h : i ∈ F ∧ Q ∈ Metric.closedBall (p i) 1 then (hQ_second i h.1 h.2).choose else kQ) ≠ i
        rw [dite_eq_left ⟨hi, hQi⟩]; exact (hQ_second i hi hQi).choose_spec.1
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_right F (Finset.mem_union_right _ (Finset.mem_image_of_mem wQ hi))))
      · change Q ∈ Metric.closedBall (p (if h : i ∈ F ∧ Q ∈ Metric.closedBall (p i) 1 then (hQ_second i h.1 h.2).choose else kQ)) 1
        rw [dite_eq_left ⟨hi, hQi⟩]; exact (hQ_second i hi hQi).choose_spec.2
    · exact ⟨kQ, Finset.mem_erase.mpr ⟨fun he => hQi (he ▸ hkQ),
        Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩, hkQ⟩
  -- Restrict to the subset F_hit of F whose S_i hits the straight segment [P, Q].
  let F_hit : Finset ℕ := F.filter fun i =>
    ∃ s ∈ Set.Icc (0 : ℝ) 1, singlyCovered p i ((1 - s) • P + s • Q)
  have harea_le : ∑ i ∈ F_hit, voronoiArea p i ≤ 4 * dist P Q + 16 :=
    voronoiArea_segment_finset_sum_le p hcov P Q F_hit fun i hi => (Finset.mem_filter.mp hi).2
  have heps_le : ∑ i ∈ F_hit, epsSeq i ≤ 1 / 32 :=
    (summable_epsSeq.sum_le_tsum F_hit fun i _ => (epsSeq_pos i).le).trans_eq tsum_epsSeq
  let budget : ℝ := C₂_const * ∑ i ∈ F_hit, (voronoiArea p i + epsSeq i)
  have hbudget_nn : 0 ≤ budget :=
    mul_nonneg C₂_const_pos.le
      (Finset.sum_nonneg fun i _ => add_nonneg (voronoiArea_nonneg p i) (epsSeq_pos i).le)
  have hbudget_le : budget ≤ C₂_const * (4 * dist P Q + 16 + 1 / 32) := by
    simp only [budget, Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (by linarith) C₂_const_pos.le
  let L : ℝ := dist P Q + budget
  have hL_le : L ≤ 40000 * (1 + dist P Q) := by
    have hd : 0 ≤ dist P Q := dist_nonneg
    unfold C₂_const at hbudget_le
    linarith
  -- Inductively clear every i ∈ G ⊆ F_hit using fixed comparison set J'.
  have hclear : ∀ G : Finset ℕ, G ⊆ F_hit →
      ∃ (L_act : ℝ) (f : ℝ → Plane),
        IsActiveCurve P Q L L_act f ∧
        L_act ≤ dist P Q + C₂_const * ∑ i ∈ G, (voronoiArea p i + epsSeq i) ∧
        ∀ t ∈ Set.Icc 0 L,
          (∀ i ∈ G, ¬ singlyCovered p i (f t)) ∧
          (∀ i ∈ F \ G, singlyCovered p i (f t) →
            ∃ s ∈ Set.Icc (0 : ℝ) 1, f t = (1 - s) • P + s • Q) := by
    intro G
    induction G using Finset.induction_on with
    | empty =>
      intro _
      let f0 : ℝ → Plane := concatCurve (dist P Q) (segCurve P Q) (fun _ => Q)
      have hQ_lip : LipschitzOnWith 1 (fun _ : ℝ => Q) (Set.Icc 0 budget) :=
        LipschitzOnWith.of_dist_le_mul fun _ _ _ _ => by simp
      have hf0_lip : LipschitzOnWith 1 f0 (Set.Icc 0 L) :=
        concatCurve_lipschitzOn (dist_nonneg : 0 ≤ dist P Q) hbudget_nn
          (segCurve_lipschitzOn P Q) hQ_lip (segCurve_end P Q)
      refine ⟨dist P Q, f0,
        ⟨dist_nonneg, le_add_of_nonneg_right hbudget_nn,
          hf0_lip, by simp only [f0]; rw [concatCurve_zero (dist_nonneg : 0 ≤ dist P Q), segCurve_zero],
          fun t ht => by
            change (if t ≤ dist P Q then segCurve P Q t else Q) = Q
            split_ifs with h
            · rw [le_antisymm h ht.1, segCurve_end]
            · rfl⟩,
        by simp, ?_⟩
      intro t ht
      refine ⟨fun _ hi => absurd hi (Finset.notMem_empty _), fun i _ _ => ?_⟩
      by_cases hle : t ≤ dist P Q
      · have hft : f0 t = segCurve P Q t := ite_eq_left hle
        rw [hft]
        by_cases h0 : dist P Q = 0
        · refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
          simp [segCurve, h0]
        · have hpos : 0 < dist P Q := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
          refine ⟨t / dist P Q, ⟨div_nonneg ht.1 hpos.le, (div_le_one hpos).mpr hle⟩, ?_⟩
          simp [segCurve, h0]
      · have hft : f0 t = Q := ite_eq_right hle
        rw [hft]
        exact ⟨1, ⟨by norm_num, le_rfl⟩, by simp⟩
    | @insert i G hi_not_G ih =>
      intro hsub
      have hi_Fhit : i ∈ F_hit := hsub (Finset.mem_insert_self i G)
      have hi_F : i ∈ F := (Finset.mem_filter.mp hi_Fhit).1
      have hG_sub : G ⊆ F_hit := (Finset.subset_insert i G).trans hsub
      obtain ⟨L_act, f, hf, hL_act_le, hf_img⟩ := ih hG_sub
      have hsum_le : C₂_const * (∑ j ∈ G, (voronoiArea p j + epsSeq j) + (voronoiArea p i + epsSeq i)) ≤ budget := by
        have hsum_eq : ∑ j ∈ G, (voronoiArea p j + epsSeq j) + (voronoiArea p i + epsSeq i) =
            ∑ j ∈ insert i G, (voronoiArea p j + epsSeq j) := by
          rw [Finset.sum_insert hi_not_G, add_comm]
        rw [hsum_eq]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ =>
            add_nonneg (voronoiArea_nonneg p j) (epsSeq_pos j).le)
          C₂_const_pos.le
      have hstep_budget : L_act + C₂_const * (voronoiArea p i + epsSeq i) ≤ L := by
        change L_act + C₂_const * (voronoiArea p i + epsSeq i) ≤ dist P Q + budget
        linarith
      have hsingle : ∀ (c : Plane) (b : ℝ) (hb : 0 < b)
          (hball_cov : ∀ z, singlyCovered p i z → z ∈ Metric.closedBall c b → z ∈ Metric.ball c b)
          (hL0 : ℝ) (f0 : ℝ → Plane) (hf0 : IsActiveCurve P Q L hL0 f0)
          (hb0 : hL0 + 24 * b ≤ L),
          ∃ (L1 : ℝ) (f1 : ℝ → Plane),
            IsActiveCurve P Q L L1 f1 ∧ L1 ≤ hL0 + 24 * b ∧
            ∀ t ∈ Set.Icc 0 L,
              f1 t ∈ (f0 '' Set.Icc 0 L \ openCap p i J' c b) ∪
                (frontier (openCap p i J' c b) ∪ twiceRegion p) := by
        intro c b hb _ hL0 f0 hf0 hb0
        obtain ⟨L1, f1, hf1, hL1, hmem, _⟩ :=
          single_cap_d2_surgery p i J' c b hb hf0
            (hP_cap_wit i hi_F c b) (hQ_cap_wit i hi_F c b) hb0
        exact ⟨L1, f1, hf1, hL1, hmem⟩
      -- Helper: points in frontier (openCap p i J' c b) ∪ twiceRegion p avoid ALL S_k (k ∈ F).
      have hnew_avoid : ∀ c b,
          (∀ z, singlyCovered p i z → z ∈ Metric.closedBall c b → z ∈ Metric.ball c b) →
          ∀ z ∈ frontier (openCap p i J' c b) ∪ twiceRegion p, ∀ k ∈ F, ¬ singlyCovered p k z := by
        intro c b hbc z hz k hk
        rcases hz with hfr | htw
        · exact frontier_openCap_avoidFinset p i J' c b hbc hfr k (hFJ' hk)
        · exact twiceRegion_subset_avoidFinset p F htw k hk
      by_cases hne_i : ∃ x : Plane, singlyCovered p i x
      · obtain ⟨cover⟩ := exists_two_balls_covering_singlyCovered p hcov i hne_i
        cases cover with
        | one c b hb hcover hrad =>
          have hb_le : 24 * b ≤ C₂_const * (voronoiArea p i + epsSeq i) := by
            unfold C₂_const; linarith
          have hbc : ∀ z, singlyCovered p i z → z ∈ Metric.closedBall c b → z ∈ Metric.ball c b :=
            fun z hz _ => hcover hz
          obtain ⟨L1, f1, hf1, hL1, hmem1⟩ :=
            hsingle c b hb hbc L_act f hf (by linarith)
          refine ⟨L1, f1, hf1, ?_, ?_⟩
          · rw [Finset.sum_insert hi_not_G]; linarith
          · intro t ht
            rcases hmem1 t ht with ⟨⟨s, hs, hfs⟩, hnotH⟩ | hnew
            · refine ⟨fun j hj => ?_, fun j hj hsing => ?_⟩
              · rcases Finset.mem_insert.mp hj with hji | hjG
                · rw [hji]
                  intro hsing
                  exact hnotH (mem_openCap_of_singlyCovered p i J' c b hsing (hcover hsing))
                · rw [← hfs]
                  exact (hf_img s hs).1 j hjG
              · rw [← hfs]
                have hj' : j ∈ F \ G := by
                  simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hj ⊢
                  exact ⟨hj.1, hj.2.2⟩
                exact (hf_img s hs).2 j hj' (hfs.symm ▸ hsing)
            · exact ⟨fun j hj => hnew_avoid c b hbc _ hnew j (hsub hj |> fun h => (Finset.mem_filter.mp h).1),
                fun j hj hsing => absurd hsing (hnew_avoid c b hbc _ hnew j (Finset.mem_sdiff.mp hj).1)⟩
        | two c₁ c₂ b₁ b₂ hb₁ hb₂ hcover hdisj hrad =>
          have hsum_b : 24 * b₁ + 24 * b₂ ≤ C₂_const * (voronoiArea p i + epsSeq i) := by
            unfold C₂_const; linarith
          have hbc₁ : ∀ z, singlyCovered p i z → z ∈ Metric.closedBall c₁ b₁ → z ∈ Metric.ball c₁ b₁ := by
            intro z hz hcb₁; rcases hcover hz with h1 | h2
            · exact h1
            · exact False.elim (Set.disjoint_left.mp hdisj hcb₁ (Metric.ball_subset_closedBall h2))
          have hbc₂ : ∀ z, singlyCovered p i z → z ∈ Metric.closedBall c₂ b₂ → z ∈ Metric.ball c₂ b₂ := by
            intro z hz hcb₂; rcases hcover hz with h1 | h2
            · exact False.elim (Set.disjoint_left.mp hdisj (Metric.ball_subset_closedBall h1) hcb₂)
            · exact h2
          obtain ⟨L1, f1, hf1, hL1, hmem1⟩ :=
            hsingle c₁ b₁ hb₁ hbc₁ L_act f hf (by linarith)
          obtain ⟨L2, f2, hf2, hL2, hmem2⟩ :=
            hsingle c₂ b₂ hb₂ hbc₂ L1 f1 hf1 (by linarith)
          refine ⟨L2, f2, hf2, ?_, ?_⟩
          · rw [Finset.sum_insert hi_not_G]; linarith
          · intro t ht
            rcases hmem2 t ht with ⟨⟨s, hs, hfs⟩, hnotH₂⟩ | hnew₂
            · rcases hmem1 s hs with ⟨⟨u, hu, hfu⟩, hnotH₁⟩ | hnew₁
              · refine ⟨fun j hj => ?_, fun j hj hsing => ?_⟩
                · rcases Finset.mem_insert.mp hj with hji | hjG
                  · rw [hji]
                    intro hsing
                    rcases hcover hsing with h1 | h2
                    · rw [← hfs] at hsing h1
                      exact hnotH₁ (mem_openCap_of_singlyCovered p i J' c₁ b₁ hsing h1)
                    · exact hnotH₂ (mem_openCap_of_singlyCovered p i J' c₂ b₂ hsing h2)
                  · rw [← hfs, ← hfu]
                    exact (hf_img u hu).1 j hjG
                · rw [← hfs, ← hfu]
                  have hj' : j ∈ F \ G := by
                    simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hj ⊢
                    exact ⟨hj.1, hj.2.2⟩
                  exact (hf_img u hu).2 j hj' (by rwa [hfu, hfs])
              · exact ⟨fun j hj => hnew_avoid c₁ b₁ hbc₁ _ (hfs ▸ hnew₁) j ((Finset.mem_filter.mp (hsub hj)).1),
                  fun j hj hsing => absurd hsing (hnew_avoid c₁ b₁ hbc₁ _ (hfs ▸ hnew₁) j (Finset.mem_sdiff.mp hj).1)⟩
            · exact ⟨fun j hj => hnew_avoid c₂ b₂ hbc₂ _ hnew₂ j ((Finset.mem_filter.mp (hsub hj)).1),
                fun j hj hsing => absurd hsing (hnew_avoid c₂ b₂ hbc₂ _ hnew₂ j (Finset.mem_sdiff.mp hj).1)⟩
      · push Not at hne_i
        refine ⟨L_act, f, hf, ?_, fun t ht => ⟨fun j hj => ?_, fun j hj hsing => ?_⟩⟩
        · rw [Finset.sum_insert hi_not_G]
          have : 0 ≤ C₂_const * (voronoiArea p i + epsSeq i) :=
            mul_nonneg C₂_const_pos.le (add_nonneg (voronoiArea_nonneg p i) (epsSeq_pos i).le)
          linarith
        · rcases Finset.mem_insert.mp hj with rfl | hjG
          · exact hne_i (f t)
          · exact (hf_img t ht).1 j hjG
        · have hj' : j ∈ F \ G := by
            simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hj ⊢
            exact ⟨hj.1, hj.2.2⟩
          exact (hf_img t ht).2 j hj' hsing
  obtain ⟨L_act, f, hf, _, hf_img⟩ := hclear F_hit (Finset.Subset.refl F_hit)
  have hf_avoid : ∀ t ∈ Set.Icc 0 L, f t ∈ avoidFinset p F := by
    intro t ht i hi hsing
    by_cases hhit : i ∈ F_hit
    · exact (hf_img t ht).1 i hhit hsing
    · obtain ⟨s, hs, hfs⟩ := (hf_img t ht).2 i (Finset.mem_sdiff.mpr ⟨hi, hhit⟩) hsing
      exact hhit (Finset.mem_filter.mpr ⟨hi, ⟨s, hs, hfs ▸ hsing⟩⟩)
  obtain ⟨γ, hγ_mem, hγ_var⟩ :=
    path_of_lipschitzOn_Icc (hf.1.trans hf.2.1) hf.2.2.1 hf.2.2.2.1
      (hf.2.2.2.2 L ⟨hf.2.1, le_rfl⟩) hf_avoid
  exact (iInf_le_of_le γ (iInf_le_of_le hγ_mem le_rfl)).trans
    (hγ_var.trans (ENNReal.ofReal_le_ofReal hL_le))

end FejesToth
