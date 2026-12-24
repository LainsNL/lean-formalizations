module

public import FejesToth.CountableReference
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Connected.Basic

@[expose] public section

open scoped ENNReal BigOperators RealInnerProductSpace
open MeasureTheory Metric Set

namespace FejesToth

/-! ### 1. Definitions -/

/-- Closed Voronoi cell of disk center `p i` with respect to all other indices `k ≠ i`. -/
def countableVoronoiCell (p : ℕ → Plane) (i : ℕ) : Set Plane :=
  ⋂ (k : ℕ) (_ : k ≠ i), {z : Plane | dist z (p i) ≤ dist z (p k)}

/-- Two-dimensional Lebesgue area of the Voronoi cell `countableVoronoiCell p i`. -/
noncomputable def voronoiArea (p : ℕ → Plane) (i : ℕ) : ℝ :=
  (volume (countableVoronoiCell p i)).toReal

/-- Summable padding sequence `ε_i = 2^(-i - 6)` (0-indexed), with `∑' i, ε_i = 1/32`. -/
noncomputable def epsSeq (i : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(i : ℤ) - 6)

lemma epsSeq_eq (i : ℕ) : epsSeq i = (1 / 64 : ℝ) * ((1 / 2 : ℝ) ^ i) := by
  unfold epsSeq
  have h : -(i : ℤ) - 6 = (-6 : ℤ) + (-(i : ℤ)) := by ring
  rw [h, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg, zpow_neg, zpow_natCast]
  rw [show (2 : ℝ) ^ (6 : ℤ) = 64 by norm_num, one_div_pow, one_div, one_div]

lemma epsSeq_pos (i : ℕ) : 0 < epsSeq i := by
  rw [epsSeq_eq]; positivity

lemma epsSeq_le (i : ℕ) : epsSeq i ≤ 1 / 64 := by
  rw [epsSeq_eq]
  have h : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  linarith

lemma summable_epsSeq : Summable epsSeq := by
  have h : epsSeq = fun i : ℕ => (1 / 64 : ℝ) * ((1 / 2 : ℝ) ^ i) := funext epsSeq_eq
  rw [h]
  exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _

lemma tsum_epsSeq : ∑' i : ℕ, epsSeq i = 1 / 32 := by
  have h : epsSeq = fun i : ℕ => (1 / 64 : ℝ) * ((1 / 2 : ℝ) ^ i) := funext epsSeq_eq
  rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
  norm_num

lemma voronoiArea_nonneg (p : ℕ → Plane) (i : ℕ) : 0 ≤ voronoiArea p i :=
  ENNReal.toReal_nonneg

/-! ### 2. Basic Voronoi cell properties -/

private lemma norm_sq_eq_coords (v : Plane) : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma inner_eq_coords (u v : Plane) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial]
  ring

theorem singlyCovered_subset_voronoiCell (p : ℕ → Plane) (i : ℕ) :
    {x : Plane | singlyCovered p i x} ⊆ countableVoronoiCell p i := by
  intro x hx
  simp only [countableVoronoiCell, mem_iInter, mem_ofPred_eq]
  intro k hki
  have hi : dist x (p i) ≤ 1 := Metric.mem_closedBall.mp hx.1
  have hk : 1 < dist x (p k) := by
    have := hx.2 k hki
    rw [Metric.mem_closedBall, not_le] at this
    exact this
  linarith

theorem countableVoronoiCell_isClosed (p : ℕ → Plane) (i : ℕ) :
    IsClosed (countableVoronoiCell p i) := by
  refine isClosed_iInter fun k => isClosed_iInter fun _ => ?_
  exact isClosed_le (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)

private lemma dist_le_dist_iff_inner (z a b : Plane) :
    dist z a ≤ dist z b ↔ ⟪z - midpoint ℝ a b, b - a⟫ ≤ 0 := by
  have hsq : dist z a ≤ dist z b ↔ ‖z - a‖ ^ 2 ≤ ‖z - b‖ ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm]
    exact ⟨fun h => pow_le_pow_left₀ (norm_nonneg _) h 2,
      fun h => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h⟩
  rw [hsq, norm_sq_eq_coords, norm_sq_eq_coords, inner_eq_coords]
  have hmid0 : (midpoint ℝ a b) 0 = (a 0 + b 0) / 2 := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  have hmid1 : (midpoint ℝ a b) 1 = (a 1 + b 1) / 2 := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  simp only [PiLp.sub_apply, hmid0, hmid1]
  constructor <;> intro h <;> linarith

theorem countableVoronoiCell_convex (p : ℕ → Plane) (i : ℕ) :
    Convex ℝ (countableVoronoiCell p i) := by
  refine convex_iInter fun k => convex_iInter fun _ => ?_
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, dist_le_dist_iff_inner] at hx hy ⊢
  have hcomb : a • x + b • y - midpoint ℝ (p i) (p k) =
      a • (x - midpoint ℝ (p i) (p k)) + b • (y - midpoint ℝ (p i) (p k)) := by
    calc a • x + b • y - midpoint ℝ (p i) (p k)
        = a • x + b • y - (a + b) • midpoint ℝ (p i) (p k) := by rw [hab, one_smul]
      _ = a • (x - midpoint ℝ (p i) (p k)) + b • (y - midpoint ℝ (p i) (p k)) := by module
  rw [hcomb, inner_add_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial]
  nlinarith

theorem countableVoronoiCell_subset_closedBall (p : ℕ → Plane)
    (hcov : ∀ x : Plane, ∃ k : ℕ, x ∈ Metric.closedBall (p k) 1) (i : ℕ) :
    countableVoronoiCell p i ⊆ Metric.closedBall (p i) 1 := by
  intro z hz
  obtain ⟨m, hm⟩ := hcov z
  rw [Metric.mem_closedBall] at hm ⊢
  by_cases hmi : m = i
  · rwa [← hmi]
  · have hle : dist z (p i) ≤ dist z (p m) := by
      simp only [countableVoronoiCell, mem_iInter, mem_ofPred_eq] at hz
      exact hz m hmi
    linarith

theorem center_mem_voronoiCell (p : ℕ → Plane) (i : ℕ) :
    p i ∈ countableVoronoiCell p i := by
  simp only [countableVoronoiCell, mem_iInter, mem_ofPred_eq, dist_self]
  intro _ _; exact dist_nonneg

theorem center_ne_of_singlyCovered_nonempty (p : ℕ → Plane) (i : ℕ)
    (hne : ∃ x : Plane, singlyCovered p i x) :
    ∀ k : ℕ, k ≠ i → p k ≠ p i := by
  obtain ⟨x, hx⟩ := hne
  intro k hki heq
  apply hx.2 k hki
  rw [heq]
  exact hx.1

theorem volume_voronoiCell_inter_eq_zero (p : ℕ → Plane) {i j : ℕ} (hp : p i ≠ p j) :
    volume (countableVoronoiCell p i ∩ countableVoronoiCell p j) = 0 := by
  have hij : i ≠ j := fun h => hp (h ▸ rfl)
  let m : Plane := midpoint ℝ (p i) (p j)
  let v : Plane := p j - p i
  have hv : v ≠ 0 := sub_ne_zero.mpr hp.symm
  let L : Submodule ℝ Plane := (Submodule.span ℝ {v})ᗮ
  have hL_ne_top : L ≠ ⊤ := by
    intro htop
    have hv_mem : v ∈ L := htop ▸ Submodule.mem_top
    have : ⟪v, v⟫ = 0 := hv_mem v (Submodule.subset_span rfl)
    exact hv (inner_self_eq_zero.mp this)
  let S : AffineSubspace ℝ Plane := AffineSubspace.mk' m L
  have hS_ne_top : S ≠ ⊤ := by
    intro htop
    have hdir : S.direction = L := AffineSubspace.direction_mk' m L
    rw [htop, AffineSubspace.direction_top] at hdir
    exact hL_ne_top hdir.symm
  have hsub : countableVoronoiCell p i ∩ countableVoronoiCell p j ⊆ (S : Set Plane) := by
    intro z ⟨hzi, hzj⟩
    simp only [countableVoronoiCell, mem_iInter, mem_ofPred_eq] at hzi hzj
    have h1 : dist z (p i) ≤ dist z (p j) := hzi j hij.symm
    have h2 : dist z (p j) ≤ dist z (p i) := hzj i hij
    have h1' := (dist_le_dist_iff_inner z (p i) (p j)).mp h1
    have h2' : 0 ≤ ⟪z - m, v⟫ := by
      have := (dist_le_dist_iff_inner z (p j) (p i)).mp h2
      have hmid_sym : midpoint ℝ (p j) (p i) = m := midpoint_comm (p j) (p i)
      have hv_sym : p i - p j = -v := by simp [v]
      rw [hmid_sym, hv_sym, inner_neg_right] at this
      linarith
    have h0 : ⟪z - m, v⟫ = 0 := le_antisymm h1' h2'
    change z ∈ AffineSubspace.mk' m L
    rw [AffineSubspace.mem_mk', vsub_eq_sub]
    intro w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [inner_smul_left]
    simp only [conj_trivial]
    have h0' : ⟪v, z - m⟫ = 0 := by rw [real_inner_comm]; exact h0
    rw [h0', mul_zero]
  exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume S hS_ne_top)

/-! ### 3. Window area additivity -/

lemma voronoiCell_subset_window_closedBall (p : ℕ → Plane)
    (hcov : ∀ x : Plane, ∃ k : ℕ, x ∈ Metric.closedBall (p k) 1)
    {W : Set Plane} {x₀ : Plane} {R_W : ℝ}
    (hW : W ⊆ Metric.closedBall x₀ R_W) {i : ℕ}
    (hi : ∃ x : Plane, singlyCovered p i x ∧ x ∈ W) :
    countableVoronoiCell p i ⊆ Metric.closedBall x₀ (R_W + 2) := by
  obtain ⟨x, hxS, hxW⟩ := hi
  intro z hz
  have hzD : dist z (p i) ≤ 1 :=
    Metric.mem_closedBall.mp (countableVoronoiCell_subset_closedBall p hcov i hz)
  have hxD : dist x (p i) ≤ 1 := Metric.mem_closedBall.mp hxS.1
  have hxR : dist x x₀ ≤ R_W := Metric.mem_closedBall.mp (hW hxW)
  rw [Metric.mem_closedBall]
  calc dist z x₀ ≤ dist z x + dist x x₀ := dist_triangle z x x₀
    _ ≤ (dist z (p i) + dist (p i) x) + dist x x₀ := by linarith [dist_triangle z (p i) x]
    _ = dist z (p i) + dist x (p i) + dist x x₀ := by rw [dist_comm (p i) x]
    _ ≤ 1 + 1 + R_W := by linarith
    _ = R_W + 2 := by ring

lemma volume_voronoiCell_lt_top (p : ℕ → Plane)
    (hcov : ∀ x : Plane, ∃ k : ℕ, x ∈ Metric.closedBall (p k) 1) (i : ℕ) :
    volume (countableVoronoiCell p i) ≠ ⊤ := by
  have hsub := countableVoronoiCell_subset_closedBall p hcov i
  exact ne_top_of_le_ne_top (measure_closedBall_lt_top.ne) (measure_mono hsub)

theorem voronoiArea_window_finset_sum_le (p : ℕ → Plane)
    (hcov : ∀ x : Plane, ∃ k : ℕ, x ∈ Metric.closedBall (p k) 1)
    {W : Set Plane} {x₀ : Plane} {R_W : ℝ}
    (hW : W ⊆ Metric.closedBall x₀ R_W)
    (F : Finset ℕ) (hF : ∀ i ∈ F, ∃ x : Plane, singlyCovered p i x ∧ x ∈ W) :
    ∑ i ∈ F, voronoiArea p i ≤ volume.real (Metric.closedBall x₀ (R_W + 2)) := by
  have hae : (F : Set ℕ).Pairwise fun i j =>
      AEDisjoint volume (countableVoronoiCell p i) (countableVoronoiCell p j) := by
    intro i hi j hj hij
    obtain ⟨x, hx, _⟩ := hF i hi
    have hp : p j ≠ p i := center_ne_of_singlyCovered_nonempty p i ⟨x, hx⟩ j hij.symm
    exact volume_voronoiCell_inter_eq_zero p hp.symm
  have hmeas : ∀ i ∈ F, NullMeasurableSet (countableVoronoiCell p i) volume :=
    fun i _ => (countableVoronoiCell_isClosed p i).measurableSet.nullMeasurableSet
  have hunion : volume (⋃ i ∈ F, countableVoronoiCell p i) = ∑ i ∈ F, volume (countableVoronoiCell p i) :=
    measure_biUnion_finset₀ hae hmeas
  have hsub : (⋃ i ∈ F, countableVoronoiCell p i) ⊆ Metric.closedBall x₀ (R_W + 2) :=
    iUnion₂_subset fun i hi => voronoiCell_subset_window_closedBall p hcov hW (hF i hi)
  have hle : ∑ i ∈ F, volume (countableVoronoiCell p i) ≤ volume (Metric.closedBall x₀ (R_W + 2)) :=
    hunion ▸ measure_mono hsub
  have hsum_eq : ∑ i ∈ F, voronoiArea p i = (∑ i ∈ F, volume (countableVoronoiCell p i)).toReal := by
    unfold voronoiArea
    exact (ENNReal.toReal_sum fun i _ => volume_voronoiCell_lt_top p hcov i).symm
  rw [hsum_eq, Measure.real]
  exact ENNReal.toReal_mono (measure_closedBall_lt_top.ne) hle

theorem voronoiArea_window_summable (p : ℕ → Plane)
    (hcov : ∀ x : Plane, ∃ k : ℕ, x ∈ Metric.closedBall (p k) 1)
    {W : Set Plane} {x₀ : Plane} {R_W : ℝ}
    (hW : W ⊆ Metric.closedBall x₀ R_W) :
    Summable (fun i : {i : ℕ // ∃ x : Plane, singlyCovered p i x ∧ x ∈ W} =>
      voronoiArea p i.1) := by
  refine summable_of_sum_le (fun i => voronoiArea_nonneg p i.1)
    (c := volume.real (Metric.closedBall x₀ (R_W + 2))) fun s => ?_
  have hinj : Function.Injective (Subtype.val : {i : ℕ // ∃ x, singlyCovered p i x ∧ x ∈ W} → ℕ) :=
    Subtype.val_injective
  rw [← Finset.sum_image (fun a _ b _ h => hinj h)]
  exact voronoiArea_window_finset_sum_le p hcov hW (s.image Subtype.val) fun j hj => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    exact i.2

theorem voronoiArea_window_tsum_le (p : ℕ → Plane)
    (hcov : ∀ x : Plane, ∃ k : ℕ, x ∈ Metric.closedBall (p k) 1)
    {W : Set Plane} {x₀ : Plane} {R_W : ℝ}
    (hW : W ⊆ Metric.closedBall x₀ R_W) :
    ∑' i : {i : ℕ // ∃ x : Plane, singlyCovered p i x ∧ x ∈ W}, voronoiArea p i.1 ≤
      volume.real (Metric.closedBall x₀ (R_W + 2)) := by
  refine (voronoiArea_window_summable p hcov hW).tsum_le_of_sum_le fun s => ?_
  have hinj : Function.Injective (Subtype.val : {i : ℕ // ∃ x, singlyCovered p i x ∧ x ∈ W} → ℕ) :=
    Subtype.val_injective
  rw [← Finset.sum_image (fun a _ b _ h => hinj h)]
  exact voronoiArea_window_finset_sum_le p hcov hW (s.image Subtype.val) fun j hj => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    exact i.2

/-! ### 4. Small ball inside `countableVoronoiCell` and triangle area bounds -/

lemma closedBall_subset_voronoiCell (p : ℕ → Plane) {i : ℕ} {x : Plane}
    (hx : singlyCovered p i x) :
    Metric.closedBall (p i) ((1 - dist x (p i)) / 2) ⊆ countableVoronoiCell p i := by
  intro z hz
  simp only [countableVoronoiCell, mem_iInter, mem_ofPred_eq]
  intro k hki
  have hk : 1 < dist x (p k) := by
    have := hx.2 k hki
    rw [Metric.mem_closedBall, not_le] at this
    exact this
  have hpk : 1 - dist x (p i) < dist (p k) (p i) := by
    have htri : dist x (p k) ≤ dist x (p i) + dist (p i) (p k) := dist_triangle x (p i) (p k)
    rw [dist_comm (p i) (p k)] at htri
    linarith
  have hzp : dist z (p i) ≤ (1 - dist x (p i)) / 2 := Metric.mem_closedBall.mp hz
  have htri2 : dist (p k) (p i) ≤ dist (p k) z + dist z (p i) := dist_triangle (p k) z (p i)
  rw [dist_comm (p k) z] at htri2
  linarith

/-- Rotate a vector in `Plane` by `+π/2`. -/
def cvRot90 (e : Plane) : Plane :=
  WithLp.toLp 2 ![-e 1, e 0]

private lemma norm_rot90 (e : Plane) : ‖cvRot90 e‖ = ‖e‖ := by
  have h : ‖cvRot90 e‖ ^ 2 = ‖e‖ ^ 2 := by
    rw [norm_sq_eq_coords, norm_sq_eq_coords]
    simp only [cvRot90, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

private lemma inner_rot90_self (e : Plane) : ⟪e, cvRot90 e⟫ = 0 := by
  rw [inner_eq_coords]
  simp only [cvRot90, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Linear isometry equivalence sending `(u, v)` to `u • e + v • (sgn • cvRot90 e)`. -/
private noncomputable def frameIso (e : Plane) (he : ‖e‖ = 1) (sgn : ℝ)
    (hsgn : sgn = 1 ∨ sgn = -1) : Plane ≃ₗᵢ[ℝ] Plane := by
  have he2 : (e 0) ^ 2 + (e 1) ^ 2 = 1 := by
    have := norm_sq_eq_coords e
    rw [he, one_pow] at this
    linarith
  have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  refine
    { toFun := fun x => x 0 • e + x 1 • (sgn • cvRot90 e)
      invFun := fun z => WithLp.toLp 2 ![⟪z, e⟫, sgn * ⟪z, cvRot90 e⟫]
      map_add' := fun x y => by ext j; fin_cases j <;> simp <;> ring
      map_smul' := fun c x => by ext j; fin_cases j <;> simp <;> ring
      left_inv := fun x => by
        ext j
        fin_cases j
        · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
            inner_eq_coords, cvRot90, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_one]
          rcases hsgn with rfl | rfl <;> linear_combination x 0 * he2
        · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
            inner_eq_coords, cvRot90, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero]
          rcases hsgn with rfl | rfl <;> linear_combination x 1 * he2
      right_inv := fun z => by
        ext j
        fin_cases j
        · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            inner_eq_coords, cvRot90, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rcases hsgn with rfl | rfl <;> linear_combination z 0 * he2
        · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            inner_eq_coords, cvRot90, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rcases hsgn with rfl | rfl <;> linear_combination z 1 * he2
      norm_map' := fun x => by
        have hsq : ‖x 0 • e + x 1 • (sgn • cvRot90 e)‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [norm_sq_eq_coords, norm_sq_eq_coords]
          simp only [cvRot90, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          rcases hsgn with rfl | rfl <;> nlinarith
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

/-- Measurable equivalence `(ℝ × ℝ) ≃ᵐ Plane` preserving Lebesgue measure, mapping
`(u, v) ↦ o + u • e + v • (sgn • cvRot90 e)`. -/
private noncomputable def frameMeasEquiv (o e : Plane) (he : ‖e‖ = 1) (sgn : ℝ)
    (hsgn : sgn = 1 ∨ sgn = -1) : (ℝ × ℝ) ≃ᵐ Plane :=
  (MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))).trans
    ((frameIso e he sgn hsgn).toHomeomorph.toMeasurableEquiv.trans
      (Homeomorph.addLeft o).toMeasurableEquiv)

private lemma frameMeasEquiv_apply (o e : Plane) (he : ‖e‖ = 1) (sgn : ℝ)
    (hsgn : sgn = 1 ∨ sgn = -1) (uv : ℝ × ℝ) :
    frameMeasEquiv o e he sgn hsgn uv = o + uv.1 • e + uv.2 • (sgn • cvRot90 e) := by
  simp [frameMeasEquiv, frameIso, add_assoc]

private lemma measurePreserving_frameMeasEquiv (o e : Plane) (he : ‖e‖ = 1) (sgn : ℝ)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    MeasurePreserving (frameMeasEquiv o e he sgn hsgn) volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)).symm volume volume :=
    (volume_preserving_finTwoArrow ℝ).symm
  have h2 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2))
  have h3 : MeasurePreserving (frameIso e he sgn hsgn) volume volume :=
    (frameIso e he sgn hsgn).measurePreserving
  have h4 : MeasurePreserving (Homeomorph.addLeft o) volume volume :=
    measurePreserving_add_left volume o
  exact h4.comp (h3.comp (h2.comp h1))

private lemma volume_image_frameMeasEquiv (o e : Plane) (he : ‖e‖ = 1) (sgn : ℝ)
    (hsgn : sgn = 1 ∨ sgn = -1) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    volume (frameMeasEquiv o e he sgn hsgn '' S) = volume S := by
  let φ := frameMeasEquiv o e he sgn hsgn
  have hmp := measurePreserving_frameMeasEquiv o e he sgn hsgn
  have himg_eq : φ '' S = φ.symm ⁻¹' S := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hy; exact ⟨φ.symm y, hy, φ.apply_symm_apply y⟩
  rw [himg_eq]
  exact hmp.symm.measure_preimage hS.nullMeasurableSet

private lemma integral_one_sub_div {L : ℝ} (hL : 0 < L) :
    ∫ u in (0 : ℝ)..L, (1 - u / L) = L / 2 := by
  have hrew : (fun u : ℝ => 1 - u / L) = fun u => 1 - L⁻¹ * u := by
    ext u; rw [div_eq_inv_mul]
  have hint : IntervalIntegrable (fun u : ℝ => L⁻¹ * u) volume 0 L :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 L
  rw [hrew, intervalIntegral.integral_sub intervalIntegrable_const hint]
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul]
  field_simp
  ring

/-- First triangle area bound: `voronoiArea p i ≥ (1 - r) * R / 2`. -/
lemma voronoiArea_ge_sym_triangle (p : ℕ → Plane)
    (hcov : ∀ x : Plane, ∃ k : ℕ, x ∈ Metric.closedBall (p k) 1)
    {i : ℕ} {x y : Plane}
    (hx : singlyCovered p i x) (hy : singlyCovered p i y)
    (hR : 0 < dist y (p i)) :
    (1 - dist x (p i)) * dist y (p i) / 2 ≤ voronoiArea p i := by
  set r := dist x (p i)
  set R := dist y (p i)
  set d := (1 - r) / 2
  have hd : 0 ≤ d := by
    have : r ≤ 1 := Metric.mem_closedBall.mp hx.1
    change 0 ≤ (1 - r) / 2; linarith
  by_cases hd0 : d = 0
  · have : 1 - r = 0 := by
      have : (1 - r) / 2 = 0 := hd0; linarith
    rw [this, zero_mul, zero_div]
    exact voronoiArea_nonneg p i
  have hd_pos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
  let e : Plane := R⁻¹ • (y - p i)
  have he : ‖e‖ = 1 := by
    simp only [e, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR]
    rw [← dist_eq_norm]
    exact inv_mul_cancel₀ hR.ne'
  have hRe : R • e = y - p i := by
    simp only [e, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  let φ := frameMeasEquiv (p i) e he 1 (Or.inl rfl)
  let T : Set (ℝ × ℝ) := {uv | 0 ≤ uv.1 ∧ uv.1 ≤ R ∧ |uv.2| ≤ (1 - uv.1 / R) * d}
  have hT_meas : MeasurableSet T :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
        (isClosed_le continuous_snd.abs
          ((continuous_const.sub (continuous_fst.div_const R)).mul continuous_const)))
    |>.measurableSet
  have hT_sub : φ '' T ⊆ countableVoronoiCell p i := by
    rintro z ⟨⟨u, v⟩, ⟨hu0, huR, hv⟩, rfl⟩
    rw [frameMeasEquiv_apply, one_smul]
    have hVconv : Convex ℝ (countableVoronoiCell p i) := countableVoronoiCell_convex p i
    have hyV : y ∈ countableVoronoiCell p i := singlyCovered_subset_voronoiCell p i hy
    have hplus : p i + d • cvRot90 e ∈ countableVoronoiCell p i :=
      closedBall_subset_voronoiCell p hx <| by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg hd, norm_rot90, he, mul_one]
    have hminus : p i - d • cvRot90 e ∈ countableVoronoiCell p i :=
      closedBall_subset_voronoiCell p hx <| by
        rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg hd, norm_rot90, he, mul_one]
    set t := u / R
    have ht0 : 0 ≤ t := div_nonneg hu0 hR.le
    have ht1 : t ≤ 1 := (div_le_one hR).mpr huR
    by_cases ht_eq : t = 1
    · have hu_eq : u = R := by
        have := congrArg (· * R) ht_eq
        simp only [t, div_mul_cancel₀ _ hR.ne', one_mul] at this
        exact this
      have hv_eq : v = 0 := by
        rw [ht_eq, sub_self, zero_mul] at hv
        exact abs_nonpos_iff.mp hv
      rw [hu_eq, hv_eq, zero_smul, add_zero, hRe, add_sub_cancel]
      exact hyV
    · have h1t_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht1 ht_eq)
      have hden_pos : 0 < (1 - t) * d := mul_pos h1t_pos hd_pos
      set s := v / ((1 - t) * d)
      have hs_abs : |s| ≤ 1 := by
        rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos]
        exact hv
      have hs_bounds := abs_le.mp hs_abs
      set w₁ := (1 - t) * ((1 + s) / 2)
      set w₂ := (1 - t) * ((1 - s) / 2)
      have hw1 : 0 ≤ w₁ := mul_nonneg h1t_pos.le (by linarith)
      have hw2 : 0 ≤ w₂ := mul_nonneg h1t_pos.le (by linarith)
      have hmid : w₁ • (p i + d • cvRot90 e) + w₂ • (p i - d • cvRot90 e) + t • y =
          p i + u • e + v • cvRot90 e := by
        have hy_eq : y = p i + R • e := by rw [hRe, add_sub_cancel]
        have hsum : w₁ + w₂ + t = 1 := by simp only [w₁, w₂]; ring
        have hu_eq : t * R = u := div_mul_cancel₀ u hR.ne'
        have hv_eq : (w₁ - w₂) * d = v := by
          have hs_mul : s * ((1 - t) * d) = v := div_mul_cancel₀ v hden_pos.ne'
          calc (w₁ - w₂) * d = s * ((1 - t) * d) := by simp only [w₁, w₂]; ring
            _ = v := hs_mul
        rw [hy_eq]
        calc w₁ • (p i + d • cvRot90 e) + w₂ • (p i - d • cvRot90 e) + t • (p i + R • e)
            = (w₁ + w₂ + t) • p i + (t * R) • e + ((w₁ - w₂) * d) • cvRot90 e := by module
          _ = p i + u • e + v • cvRot90 e := by rw [hsum, one_smul, hu_eq, hv_eq]
      rw [← hmid]
      have h12 : w₁ + w₂ = 1 - t := by simp only [w₁, w₂]; ring
      have hcomb12 : (w₁ / (1 - t)) • (p i + d • cvRot90 e) +
          (w₂ / (1 - t)) • (p i - d • cvRot90 e) ∈ countableVoronoiCell p i :=
        hVconv hplus hminus (div_nonneg hw1 h1t_pos.le) (div_nonneg hw2 h1t_pos.le)
          (by rw [← add_div, h12, div_self h1t_pos.ne'])
      have hfinal := hVconv hcomb12 hyV h1t_pos.le ht0 (by ring)
      have h1 : (1 - t) * (w₁ / (1 - t)) = w₁ := mul_div_cancel₀ _ h1t_pos.ne'
      have h2 : (1 - t) * (w₂ / (1 - t)) = w₂ := mul_div_cancel₀ _ h1t_pos.ne'
      have heq : (1 - t) • ((w₁ / (1 - t)) • (p i + d • cvRot90 e) +
          (w₂ / (1 - t)) • (p i - d • cvRot90 e)) + t • y =
          w₁ • (p i + d • cvRot90 e) + w₂ • (p i - d • cvRot90 e) + t • y := by
        rw [smul_add, smul_smul, smul_smul, h1, h2]
      rwa [heq] at hfinal
  have hvol_T : volume T = ENNReal.ofReal (R * d) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hT_meas]
    calc ∫⁻ u : ℝ, volume (Prod.mk u ⁻¹' T)
        = ∫⁻ u in Icc (0 : ℝ) R, ENNReal.ofReal (2 * ((1 - u / R) * d)) := by
          rw [← lintegral_indicator measurableSet_Icc]
          refine lintegral_congr fun u => ?_
          by_cases hu : u ∈ Icc (0 : ℝ) R
          · simp only [Set.indicator_of_mem hu]
            have hpre : Prod.mk u ⁻¹' T = Icc (-((1 - u / R) * d)) ((1 - u / R) * d) := by
              ext v; simp [T, hu.1, hu.2, abs_le]
            rw [hpre, Real.volume_Icc]
            congr 1; ring
          · simp only [Set.indicator_of_notMem hu]
            have hpre : Prod.mk u ⁻¹' T = ∅ := by
              ext v; simp only [T, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
              intro h0 hR'; exact absurd ⟨h0, hR'⟩ hu
            rw [hpre, measure_empty]
      _ = ENNReal.ofReal (∫ u in (0 : ℝ)..R, 2 * ((1 - u / R) * d)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal]
          · rw [intervalIntegral.integral_of_le hR.le, MeasureTheory.integral_Icc_eq_integral_Ioc]
          · exact Continuous.integrableOn_Icc (by fun_prop)
          · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
            have : 0 ≤ 1 - u / R := by
              rw [sub_nonneg, div_le_one hR]; exact hu.2
            positivity
      _ = ENNReal.ofReal (R * d) := by
          congr 1
          have h : ∫ u in (0 : ℝ)..R, 2 * ((1 - u / R) * d) =
              (2 * d) * (∫ u in (0 : ℝ)..R, (1 - u / R)) := by
            rw [← intervalIntegral.integral_const_mul]
            congr 1; ext u; ring
          rw [h, integral_one_sub_div hR]
          ring
  have hvol_le : ENNReal.ofReal (R * d) ≤ volume (countableVoronoiCell p i) := by
    rw [← hvol_T, ← volume_image_frameMeasEquiv (p i) e he 1 (Or.inl rfl) hT_meas]
    exact measure_mono hT_sub
  have hle_real := ENNReal.toReal_mono (volume_voronoiCell_lt_top p hcov i) hvol_le
  rw [ENNReal.toReal_ofReal (mul_nonneg hR.le hd)] at hle_real
  change R * ((1 - r) / 2) ≤ voronoiArea p i at hle_real
  linarith

/-- Second triangle area bound: `voronoiArea p i ≥ R * |⟪x - p i, cvRot90 e⟫| / 2`. -/
lemma voronoiArea_ge_perp_triangle (p : ℕ → Plane)
    (hcov : ∀ x : Plane, ∃ k : ℕ, x ∈ Metric.closedBall (p k) 1)
    {i : ℕ} {x y : Plane}
    (hx : singlyCovered p i x) (hy : singlyCovered p i y)
    (hR : 0 < dist y (p i)) :
    dist y (p i) * |⟪x - p i, cvRot90 ((dist y (p i))⁻¹ • (y - p i))⟫| / 2 ≤
      voronoiArea p i := by
  set R := dist y (p i)
  let e : Plane := R⁻¹ • (y - p i)
  have he : ‖e‖ = 1 := by
    simp only [e, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR]
    rw [← dist_eq_norm]
    exact inv_mul_cancel₀ hR.ne'
  have hRe : R • e = y - p i := by
    simp only [e, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  set α := ⟪x - p i, e⟫
  set β₀ := ⟪x - p i, cvRot90 e⟫
  by_cases hβ0 : β₀ = 0
  · rw [hβ0, abs_zero, mul_zero, zero_div]
    exact voronoiArea_nonneg p i
  let sgn : ℝ := if 0 ≤ β₀ then 1 else -1
  have hsgn : sgn = 1 ∨ sgn = -1 := by
    simp only [sgn]; split_ifs <;> simp
  set β := sgn * β₀
  have hβ_eq_abs : β = |β₀| := by
    simp only [β, sgn]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  have hβ_pos : 0 < β := by
    rw [hβ_eq_abs]
    exact abs_pos.mpr hβ0
  let φ := frameMeasEquiv (p i) e he sgn hsgn
  have hx_eq : x = p i + α • e + β • (sgn • cvRot90 e) := by
    have hinv : frameIso e he sgn hsgn ((frameIso e he sgn hsgn).symm (x - p i)) = x - p i :=
      (frameIso e he sgn hsgn).apply_symm_apply (x - p i)
    have hval : frameIso e he sgn hsgn ((frameIso e he sgn hsgn).symm (x - p i)) =
        α • e + β • (sgn • cvRot90 e) := rfl
    calc x = p i + (x - p i) := by abel
      _ = p i + (α • e + β • (sgn • cvRot90 e)) := by rw [← hinv, hval]
      _ = p i + α • e + β • (sgn • cvRot90 e) := by abel
  let T : Set (ℝ × ℝ) :=
    {uv | 0 ≤ uv.2 ∧ uv.2 ≤ β ∧ (uv.2 / β) * α ≤ uv.1 ∧ uv.1 ≤ (uv.2 / β) * α + (1 - uv.2 / β) * R}
  have hT_meas : MeasurableSet T :=
    (isClosed_le continuous_const continuous_snd).inter
      ((isClosed_le continuous_snd continuous_const).inter
        ((isClosed_le ((continuous_snd.div_const β).mul continuous_const) continuous_fst).inter
          (isClosed_le continuous_fst
            (((continuous_snd.div_const β).mul continuous_const).add
              ((continuous_const.sub (continuous_snd.div_const β)).mul continuous_const)))))
    |>.measurableSet
  have hT_sub : φ '' T ⊆ countableVoronoiCell p i := by
    rintro z ⟨⟨u, v⟩, ⟨hv0, hvβ, hu1, hu2⟩, rfl⟩
    rw [frameMeasEquiv_apply]
    have hVconv := countableVoronoiCell_convex p i
    have hpV : p i ∈ countableVoronoiCell p i := center_mem_voronoiCell p i
    have hxV : x ∈ countableVoronoiCell p i := singlyCovered_subset_voronoiCell p i hx
    have hyV : y ∈ countableVoronoiCell p i := singlyCovered_subset_voronoiCell p i hy
    set c := v / β
    set b := (u - c * α) / R
    set a := 1 - b - c
    have hc0 : 0 ≤ c := div_nonneg hv0 hβ_pos.le
    have hc1 : c ≤ 1 := (div_le_one hβ_pos).mpr hvβ
    have hb0 : 0 ≤ b := div_nonneg (sub_nonneg.mpr hu1) hR.le
    have hbc : b + c ≤ 1 := by
      have : b ≤ 1 - c := (div_le_iff₀ hR).mpr (by linarith)
      linarith
    have ha0 : 0 ≤ a := by linarith
    have hsum : a + b + c = 1 := by simp only [a]; ring
    have hmid : a • p i + b • y + c • x = p i + u • e + v • (sgn • cvRot90 e) := by
      have hy_eq : y = p i + R • e := by rw [hRe, add_sub_cancel]
      have hbR : b * R + c * α = u := by
        simp only [b]; rw [div_mul_cancel₀ _ hR.ne']; ring
      have hcβ : c * β = v := div_mul_cancel₀ v hβ_pos.ne'
      rw [hy_eq, hx_eq]
      calc a • p i + b • (p i + R • e) + c • (p i + α • e + β • (sgn • cvRot90 e))
          = (a + b + c) • p i + (b * R + c * α) • e + (c * β) • (sgn • cvRot90 e) := by module
        _ = p i + u • e + v • (sgn • cvRot90 e) := by rw [hsum, one_smul, hbR, hcβ]
    rw [← hmid]
    by_cases h1c : 1 - c = 0
    · have hc_eq : c = 1 := by linarith
      have hb_eq : b = 0 := by linarith
      have ha_eq : a = 0 := by linarith
      rw [ha_eq, hb_eq, hc_eq, zero_smul, zero_smul, one_smul, zero_add, zero_add]
      exact hxV
    · have h1c_pos : 0 < 1 - c := lt_of_le_of_ne (sub_nonneg.mpr hc1) (Ne.symm h1c)
      have hab : a + b = 1 - c := by simp only [a]; ring
      have hcomb_ab : (a / (1 - c)) • p i + (b / (1 - c)) • y ∈ countableVoronoiCell p i :=
        hVconv hpV hyV (div_nonneg ha0 h1c_pos.le) (div_nonneg hb0 h1c_pos.le)
          (by rw [← add_div, hab, div_self h1c_pos.ne'])
      have hfinal := hVconv hcomb_ab hxV h1c_pos.le hc0 (by ring)
      convert hfinal using 1
      have h1 : (1 - c) * (a / (1 - c)) = a := mul_div_cancel₀ _ h1c_pos.ne'
      have h2 : (1 - c) * (b / (1 - c)) = b := mul_div_cancel₀ _ h1c_pos.ne'
      rw [smul_add, smul_smul, smul_smul, h1, h2]
  have hvol_T : volume T = ENNReal.ofReal (R * β / 2) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hT_meas]
    calc ∫⁻ v : ℝ, volume ((fun u => (u, v)) ⁻¹' T)
        = ∫⁻ v in Icc (0 : ℝ) β, ENNReal.ofReal ((1 - v / β) * R) := by
          rw [← lintegral_indicator measurableSet_Icc]
          refine lintegral_congr fun v => ?_
          by_cases hv : v ∈ Icc (0 : ℝ) β
          · simp only [Set.indicator_of_mem hv]
            have hpre : (fun u => (u, v)) ⁻¹' T =
                Icc ((v / β) * α) ((v / β) * α + (1 - v / β) * R) := by
              ext u; simp [T, hv.1, hv.2]
            rw [hpre, Real.volume_Icc]
            congr 1; ring
          · simp only [Set.indicator_of_notMem hv]
            have hpre : (fun u => (u, v)) ⁻¹' T = ∅ := by
              ext u; simp only [T, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
              intro h0 hβ'; exact absurd ⟨h0, hβ'⟩ hv
            rw [hpre, measure_empty]
      _ = ENNReal.ofReal (∫ v in (0 : ℝ)..β, (1 - v / β) * R) := by
          rw [← ofReal_integral_eq_lintegral_ofReal]
          · rw [intervalIntegral.integral_of_le hβ_pos.le, MeasureTheory.integral_Icc_eq_integral_Ioc]
          · exact Continuous.integrableOn_Icc (by fun_prop)
          · filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
            have : 0 ≤ 1 - v / β := by
              rw [sub_nonneg, div_le_one hβ_pos]; exact hv.2
            positivity
      _ = ENNReal.ofReal (R * β / 2) := by
          congr 1
          have h : ∫ v in (0 : ℝ)..β, (1 - v / β) * R =
              R * (∫ v in (0 : ℝ)..β, (1 - v / β)) := by
            rw [← intervalIntegral.integral_const_mul]
            congr 1; ext v; ring
          rw [h, integral_one_sub_div hβ_pos]
          ring
  have hvol_le : ENNReal.ofReal (R * β / 2) ≤ volume (countableVoronoiCell p i) := by
    rw [← hvol_T, ← volume_image_frameMeasEquiv (p i) e he sgn hsgn hT_meas]
    exact measure_mono hT_sub
  have hle_real := ENNReal.toReal_mono (volume_voronoiCell_lt_top p hcov i) hvol_le
  rw [ENNReal.toReal_ofReal (by positivity)] at hle_real
  rwa [hβ_eq_abs] at hle_real

/-! ### 5. Two-ball cover theorem -/

/-- At most two open balls covering `{x | singlyCovered p i x}` with disjoint closures
(in the two-ball case) and total radius at most `96 * (voronoiArea p i + epsSeq i)`. -/
inductive TwoBallCover (p : ℕ → Plane) (i : ℕ) : Type
  | one (c : Plane) (b : ℝ)
      (hb : 0 < b)
      (hcover : {x : Plane | singlyCovered p i x} ⊆ Metric.ball c b)
      (hradius : b ≤ 96 * (voronoiArea p i + epsSeq i))
  | two (c₁ c₂ : Plane) (b₁ b₂ : ℝ)
      (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
      (hcover : {x : Plane | singlyCovered p i x} ⊆ Metric.ball c₁ b₁ ∪ Metric.ball c₂ b₂)
      (hdisj : Disjoint (Metric.closedBall c₁ b₁) (Metric.closedBall c₂ b₂))
      (hradius : b₁ + b₂ ≤ 96 * (voronoiArea p i + epsSeq i))

/-- Key distance inequality in the orthonormal frame `(e, cvRot90 e)`:
if `1 - r ≤ 4a`, `|β| ≤ 4a`, and `a < 1/48`, then `dist x (p_i ± e) ≤ 12a`. -/
private lemma dist_to_pole_le {a r α β : ℝ} (ha_nonneg : 0 ≤ a) (ha_lt : a < 1 / 48)
    (hr_le : r ≤ 1) (hr_eq : α ^ 2 + β ^ 2 = r ^ 2)
    (h1r : 1 - r ≤ 4 * a) (hβ : |β| ≤ 4 * a) :
    Real.sqrt ((|α| - 1) ^ 2 + β ^ 2) ≤ 12 * a := by
  have hr_ge : 1 / 2 ≤ r := by linarith
  have hr_nonneg : 0 ≤ r := by linarith
  have hα_le_r : |α| ≤ r := by
    have : |α| ^ 2 ≤ r ^ 2 := by
      rw [sq_abs]; nlinarith [sq_nonneg β]
    exact (sq_le_sq₀ (abs_nonneg _) hr_nonneg).mp this
  have h1α_nonneg : 0 ≤ 1 - |α| := by linarith
  have htri : Real.sqrt ((|α| - 1) ^ 2 + β ^ 2) ≤ (1 - |α|) + |β| := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have : (|α| - 1) ^ 2 = (1 - |α|) ^ 2 := by ring
    rw [this]
    have : β ^ 2 = |β| ^ 2 := (sq_abs β).symm
    rw [this]
    nlinarith [mul_nonneg h1α_nonneg (abs_nonneg β)]
  have hdiff : r - |α| ≤ 4 * a := by
    have hprod : (r - |α|) * (r + |α|) = β ^ 2 := by
      nlinarith [sq_abs α]
    have hβsq : β ^ 2 ≤ (4 * a) ^ 2 := by
      have := sq_abs β
      nlinarith [abs_nonneg β]
    have h1 : (r - |α|) * (1 / 2) ≤ (r - |α|) * (r + |α|) :=
      mul_le_mul_of_nonneg_left (by linarith [abs_nonneg α]) (by linarith)
    nlinarith
  linarith

theorem exists_two_balls_covering_singlyCovered (p : ℕ → Plane)
    (hcov : ∀ x : Plane, ∃ k : ℕ, x ∈ Metric.closedBall (p k) 1)
    (i : ℕ) (hne : ∃ x : Plane, singlyCovered p i x) :
    Nonempty (TwoBallCover p i) := by
  set a := voronoiArea p i
  have ha_nonneg : 0 ≤ a := voronoiArea_nonneg p i
  have hε_pos : 0 < epsSeq i := epsSeq_pos i
  have hε_le : epsSeq i ≤ 1 / 64 := epsSeq_le i
  by_cases ha_big : 1 / 48 ≤ a
  · refine ⟨TwoBallCover.one (p i) 2 (by norm_num) ?_ ?_⟩
    · intro x hx
      rw [Metric.mem_ball]
      have : dist x (p i) ≤ 1 := Metric.mem_closedBall.mp hx.1
      linarith
    · linarith
  · push Not at ha_big
    -- Must have some y ∈ S_i with dist y (p i) ≥ 1/2, else area ≥ π/16 ≥ 1/8 > 1/48.
    have hex_y : ∃ y : Plane, singlyCovered p i y ∧ 1 / 2 ≤ dist y (p i) := by
      by_contra h
      push Not at h
      obtain ⟨x₀, hx₀⟩ := hne
      have hx₀_lt : dist x₀ (p i) < 1 / 2 := h x₀ hx₀
      have hball : Metric.closedBall (p i) (1 / 4) ⊆ countableVoronoiCell p i :=
        (Metric.closedBall_subset_closedBall (by linarith)).trans
          (closedBall_subset_voronoiCell p hx₀)
      have hvol : volume (Metric.closedBall (p i) (1 / 4)) =
          ENNReal.ofReal ((1 / 4 : ℝ) ^ 2 * Real.pi) := by
        rw [EuclideanSpace.volume_closedBall]
        simp only [Fintype.card_fin, Nat.cast_ofNat]
        rw [show (2 : ℝ) / 2 + 1 = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
          Real.Gamma_one, mul_one, div_one,
          ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 1 / 4),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.sq_sqrt Real.pi_pos.le]
      have hle : (1 / 4 : ℝ) ^ 2 * Real.pi ≤ a := by
        have := ENNReal.toReal_mono (volume_voronoiCell_lt_top p hcov i)
          (hvol ▸ measure_mono hball)
        rwa [ENNReal.toReal_ofReal (by positivity)] at this
      have hpi : 2 ≤ Real.pi := Real.two_le_pi
      linarith
    obtain ⟨y, hy, hR_ge⟩ := hex_y
    set R := dist y (p i)
    have hR_pos : 0 < R := by linarith
    let e : Plane := R⁻¹ • (y - p i)
    have he : ‖e‖ = 1 := by
      simp only [e, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR_pos]
      rw [← dist_eq_norm]
      exact inv_mul_cancel₀ hR_pos.ne'
    set b := 16 * a + epsSeq i
    have hb_pos : 0 < b := by linarith
    refine ⟨TwoBallCover.two (p i + e) (p i - e) b b hb_pos hb_pos ?_ ?_ ?_⟩
    · intro x hx
      set r := dist x (p i)
      have hr_le : r ≤ 1 := Metric.mem_closedBall.mp hx.1
      have h1r_area : (1 - r) * R / 2 ≤ a :=
        voronoiArea_ge_sym_triangle p hcov hx hy hR_pos
      have h1r : 1 - r ≤ 4 * a := by nlinarith
      set α := ⟪x - p i, e⟫
      set β := ⟪x - p i, cvRot90 e⟫
      have hβ_area : R * |β| / 2 ≤ a :=
        voronoiArea_ge_perp_triangle p hcov hx hy hR_pos
      have hβ : |β| ≤ 4 * a := by nlinarith
      have hr_eq : α ^ 2 + β ^ 2 = r ^ 2 := by
        have hsym := (frameIso e he 1 (Or.inl rfl)).symm.norm_map (x - p i)
        have hsq : ‖(frameIso e he 1 (Or.inl rfl)).symm (x - p i)‖ ^ 2 = ‖x - p i‖ ^ 2 := by
          rw [hsym]
        rw [norm_sq_eq_coords] at hsq
        have hc0 : ((frameIso e he 1 (Or.inl rfl)).symm (x - p i)) 0 = α := rfl
        have hc1 : ((frameIso e he 1 (Or.inl rfl)).symm (x - p i)) 1 = β := by
          change 1 * ⟪x - p i, cvRot90 e⟫ = β; ring
        rw [hc0, hc1, ← dist_eq_norm] at hsq
        exact hsq
      have hdist_pole : Real.sqrt ((|α| - 1) ^ 2 + β ^ 2) ≤ 12 * a :=
        dist_to_pole_le ha_nonneg ha_big hr_le hr_eq h1r hβ
      by_cases hα0 : 0 ≤ α
      · left
        rw [Metric.mem_ball, dist_eq_norm]
        have hnorm_pole : ‖x - (p i + e)‖ = Real.sqrt ((|α| - 1) ^ 2 + β ^ 2) := by
          have hsym := (frameIso e he 1 (Or.inl rfl)).symm.norm_map (x - (p i + e))
          rw [← hsym, EuclideanSpace.norm_eq, Fin.sum_univ_two]
          congr 1
          have h0 : ⟪x - (p i + e), e⟫ = α - 1 := by
            rw [show x - (p i + e) = (x - p i) - e by abel, inner_sub_left,
              real_inner_self_eq_norm_sq, he, one_pow]
          have h1 : ⟪x - (p i + e), cvRot90 e⟫ = β := by
            rw [show x - (p i + e) = (x - p i) - e by abel, inner_sub_left,
              inner_rot90_self, sub_zero]
          change |⟪x - (p i + e), e⟫| ^ 2 + |1 * ⟪x - (p i + e), cvRot90 e⟫| ^ 2 = _
          rw [h0, h1, one_mul, sq_abs, sq_abs, abs_of_nonneg hα0]
        rw [hnorm_pole]
        linarith
      · right
        push Not at hα0
        rw [Metric.mem_ball, dist_eq_norm]
        have hnorm_pole : ‖x - (p i - e)‖ = Real.sqrt ((|α| - 1) ^ 2 + β ^ 2) := by
          have hsym := (frameIso e he 1 (Or.inl rfl)).symm.norm_map (x - (p i - e))
          rw [← hsym, EuclideanSpace.norm_eq, Fin.sum_univ_two]
          congr 1
          have h0 : ⟪x - (p i - e), e⟫ = α + 1 := by
            rw [show x - (p i - e) = (x - p i) + e by abel, inner_add_left,
              real_inner_self_eq_norm_sq, he, one_pow]
          have h1 : ⟪x - (p i - e), cvRot90 e⟫ = β := by
            rw [show x - (p i - e) = (x - p i) + e by abel, inner_add_left,
              inner_rot90_self, add_zero]
          change |⟪x - (p i - e), e⟫| ^ 2 + |1 * ⟪x - (p i - e), cvRot90 e⟫| ^ 2 = _
          rw [h0, h1, one_mul, sq_abs, sq_abs, abs_of_neg hα0]
          ring
        rw [hnorm_pole]
        linarith
    · rw [Set.disjoint_iff]
      intro z ⟨hz1, hz2⟩
      rw [Metric.mem_closedBall] at hz1 hz2
      have hdist_centers : dist (p i + e) (p i - e) = 2 := by
        rw [dist_eq_norm, show (p i + e) - (p i - e) = (2 : ℝ) • e by module,
          norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), he, mul_one]
      have htri : dist (p i + e) (p i - e) ≤ dist (p i + e) z + dist z (p i - e) :=
        dist_triangle _ _ _
      rw [dist_comm (p i + e) z] at htri
      linarith
    · linarith

/-! ### 6. Window finiteness of large connected singly-covered subsets -/

theorem finite_large_connected_singlyCovered (p : ℕ → Plane)
    (hcov : ∀ x : Plane, ∃ k : ℕ, x ∈ Metric.closedBall (p k) 1)
    (x₀ : Plane) (R_W : ℝ) (ρ : ℝ) (hρ : 0 < ρ) :
    Set.Finite {i : ℕ | ∃ K : Set Plane, IsConnected K ∧
      K ⊆ {x : Plane | singlyCovered p i x} ∩ Metric.closedBall x₀ R_W ∧
      ∃ x ∈ K, ∃ y ∈ K, ρ ≤ dist x y} := by
  let W := Metric.closedBall x₀ R_W
  let P : ℕ → Prop := fun i => ∃ x : Plane, singlyCovered p i x ∧ x ∈ W
  have hsum_a : Summable (fun i : {i : ℕ // P i} => voronoiArea p i.1) :=
    voronoiArea_window_summable p hcov (Subset.refl W)
  have hsum_e : Summable (fun i : {i : ℕ // P i} => epsSeq i.1) :=
    summable_epsSeq.comp_injective Subtype.val_injective
  have hsum : Summable (fun i : {i : ℕ // P i} => voronoiArea p i.1 + epsSeq i.1) :=
    hsum_a.add hsum_e
  have hδ_pos : 0 < ρ / 192 := by linarith
  have hfin_sub : {i : {i : ℕ // P i} | ρ / 192 ≤ voronoiArea p i.1 + epsSeq i.1}.Finite := by
    have hcof := hsum.tendsto_cofinite_zero
    have hmem : ∀ᶠ i : {i : ℕ // P i} in Filter.cofinite,
        dist (voronoiArea p i.1 + epsSeq i.1) 0 < ρ / 192 :=
      (Metric.tendsto_nhds.mp hcof) _ hδ_pos
    refine hmem.subset fun i hi => ?_
    simp only [mem_ofPred_eq, mem_compl_iff] at hi ⊢
    rw [Real.dist_0_eq_abs, abs_of_nonneg (add_nonneg (voronoiArea_nonneg p i.1) (epsSeq_pos i.1).le)]
    exact not_lt.mpr hi
  have hfin_img : (Subtype.val '' {i : {i : ℕ // P i} |
      ρ / 192 ≤ voronoiArea p i.1 + epsSeq i.1}).Finite := hfin_sub.image Subtype.val
  refine hfin_img.subset fun i ⟨K, hKconn, hKsub, x, hxK, y, hyK, hxy⟩ => ?_
  have hiP : P i := ⟨x, (hKsub hxK).1, (hKsub hxK).2⟩
  refine ⟨⟨i, hiP⟩, ?_, rfl⟩
  simp only [mem_ofPred_eq]
  obtain ⟨cover⟩ := exists_two_balls_covering_singlyCovered p hcov i ⟨x, (hKsub hxK).1⟩
  cases cover with
  | one c b hb hcover hrad =>
    have hx' := Metric.mem_ball.mp (hcover (hKsub hxK).1)
    have hy' := Metric.mem_ball.mp (hcover (hKsub hyK).1)
    have htri : dist x y ≤ dist x c + dist c y := dist_triangle x c y
    rw [dist_comm c y] at htri
    linarith
  | two c₁ c₂ b₁ b₂ hb₁ hb₂ hcover hdisj hrad =>
    have hK_cov : K ⊆ Metric.ball c₁ b₁ ∪ Metric.ball c₂ b₂ :=
      fun z hz => hcover (hKsub hz).1
    have hdisj_open : Disjoint (Metric.ball c₁ b₁) (Metric.ball c₂ b₂) :=
      hdisj.mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall
    have hsub_one : K ⊆ Metric.ball c₁ b₁ ∨ K ⊆ Metric.ball c₂ b₂ := by
      by_contra h
      push Not at h
      have hn1 : (K ∩ Metric.ball c₁ b₁).Nonempty := by
        obtain ⟨z, hzK, hz2⟩ := Set.not_subset.mp h.2
        rcases hK_cov hzK with h1 | h2
        · exact ⟨z, hzK, h1⟩
        · exact absurd h2 hz2
      have hn2 : (K ∩ Metric.ball c₂ b₂).Nonempty := by
        obtain ⟨z, hzK, hz1⟩ := Set.not_subset.mp h.1
        rcases hK_cov hzK with h1 | h2
        · exact absurd h1 hz1
        · exact ⟨z, hzK, h2⟩
      obtain ⟨z, _, hz1, hz2⟩ := hKconn.isPreconnected (Metric.ball c₁ b₁) (Metric.ball c₂ b₂)
        Metric.isOpen_ball Metric.isOpen_ball hK_cov hn1 hn2
      exact Set.disjoint_left.mp hdisj_open hz1 hz2
    rcases hsub_one with h1 | h2
    · have hx' := Metric.mem_ball.mp (h1 hxK)
      have hy' := Metric.mem_ball.mp (h1 hyK)
      have htri : dist x y ≤ dist x c₁ + dist c₁ y := dist_triangle x c₁ y
      rw [dist_comm c₁ y] at htri
      linarith
    · have hx' := Metric.mem_ball.mp (h2 hxK)
      have hy' := Metric.mem_ball.mp (h2 hyK)
      have htri : dist x y ≤ dist x c₂ + dist c₂ y := dist_triangle x c₂ y
      rw [dist_comm c₂ y] at htri
      linarith

end FejesToth
