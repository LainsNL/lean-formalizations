module

public import FejesToth.CountableReference
public import FejesToth.CountablePath
public import FejesToth.CountableCaps

@[expose] public section

open scoped ENNReal

namespace FejesToth

/-!
# Auxiliary Locally Finite Site Family and Rescaled Intrinsic Potential

Given an arbitrary countable covering `p : ℕ → Plane` of `ℝ²` by closed unit disks,
a finite forbidden set `F : Finset ℕ`, and a slack parameter `η ∈ (0, 1/10)`, set
`R := 1 + η` and `β := η / (1 + η)` (so `1 - β = R⁻¹`).

We construct a locally finite set of distinct centers `auxIdx p hcov F η` containing
all centers of `F` together with one covering center for each point of the lattice
`(η / 2) • ℤ²`, and define the rescaled sites `auxSite a := R⁻¹ • a.1`.
We prove:
1. `auxSites_locallyFinite`
2. `auxSites_covering`
3. `auxSites_voronoi_edge_subset_avoidFinset`
4. `auxSites_safe_ball_twice` (and `auxSites_safe_ball_mem_avoidFinset`)
5. Lipschitz bound along convex subsets (hence Voronoi edges / safe squares) and
   uniform coarse endpoint bounds for `auxScaledDist`.
-/

/-- Scale factor `R = 1 + η`. -/
def auxScale (η : ℝ) : ℝ := 1 + η

/-- Radius deficit `β = η / (1 + η)` satisfying `1 - β = R⁻¹`. -/
noncomputable def auxBeta (η : ℝ) : ℝ := η / (1 + η)

lemma auxScale_pos {η : ℝ} (hη : 0 < η) : 0 < auxScale η := by
  unfold auxScale; linarith

lemma auxScale_ge_one {η : ℝ} (hη : 0 < η) : 1 ≤ auxScale η := by
  unfold auxScale; linarith

lemma auxBeta_pos {η : ℝ} (hη : 0 < η) : 0 < auxBeta η := by
  unfold auxBeta
  exact div_pos hη (by linarith)

lemma one_sub_auxBeta {η : ℝ} (hη : 0 < η) : 1 - auxBeta η = (auxScale η)⁻¹ := by
  unfold auxBeta auxScale
  have hne : (1 : ℝ) + η ≠ 0 := by linarith
  field_simp [hne]
  ring

/-- The lattice point `(k.1 * (η / 2), k.2 * (η / 2))` in `Plane`. -/
noncomputable def auxGridPt (η : ℝ) (k : ℤ × ℤ) : Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    (fun i : Fin 2 => if i = 0 then (k.1 : ℝ) * (η / 2) else (k.2 : ℝ) * (η / 2))

@[simp] lemma auxGridPt_apply_zero (η : ℝ) (k : ℤ × ℤ) :
    auxGridPt η k 0 = (k.1 : ℝ) * (η / 2) := rfl

@[simp] lemma auxGridPt_apply_one (η : ℝ) (k : ℤ × ℤ) :
    auxGridPt η k 1 = (k.2 : ℝ) * (η / 2) := rfl

/-- Every point `x : Plane` lies within distance `η` of some grid point `auxGridPt η k`. -/
lemma exists_auxGridPt_dist_le {η : ℝ} (hη : 0 < η) (x : Plane) :
    ∃ k : ℤ × ℤ, dist x (auxGridPt η k) ≤ η := by
  have hδ : 0 < η / 2 := by linarith
  let k : ℤ × ℤ := (⌊x 0 / (η / 2)⌋, ⌊x 1 / (η / 2)⌋)
  refine ⟨k, ?_⟩
  have hcoord0 : |x 0 - auxGridPt η k 0| ≤ η / 2 := by
    simp only [auxGridPt_apply_zero, k]
    have h1 : (⌊x 0 / (η / 2)⌋ : ℝ) ≤ x 0 / (η / 2) := Int.floor_le _
    have h2 : x 0 / (η / 2) < (⌊x 0 / (η / 2)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hlo : (⌊x 0 / (η / 2)⌋ : ℝ) * (η / 2) ≤ x 0 := (le_div_iff₀ hδ).mp h1
    have hhi : x 0 < (⌊x 0 / (η / 2)⌋ : ℝ) * (η / 2) + η / 2 := by
      have := (div_lt_iff₀ hδ).mp h2
      linarith
    rw [abs_le]
    constructor <;> linarith
  have hcoord1 : |x 1 - auxGridPt η k 1| ≤ η / 2 := by
    simp only [auxGridPt_apply_one, k]
    have h1 : (⌊x 1 / (η / 2)⌋ : ℝ) ≤ x 1 / (η / 2) := Int.floor_le _
    have h2 : x 1 / (η / 2) < (⌊x 1 / (η / 2)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hlo : (⌊x 1 / (η / 2)⌋ : ℝ) * (η / 2) ≤ x 1 := (le_div_iff₀ hδ).mp h1
    have hhi : x 1 < (⌊x 1 / (η / 2)⌋ : ℝ) * (η / 2) + η / 2 := by
      have := (div_lt_iff₀ hδ).mp h2
      linarith
    rw [abs_le]
    constructor <;> linarith
  have hsq : dist x (auxGridPt η k) ^ 2 ≤ η ^ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Fin.sum_univ_two]
    have h0sq : (x 0 - auxGridPt η k 0) ^ 2 ≤ (η / 2) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcoord0 2
    have h1sq : (x 1 - auxGridPt η k 1) ^ 2 ≤ (η / 2) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcoord1 2
    simp only [Real.dist_eq, sq_abs]
    nlinarith
  nlinarith [dist_nonneg (x := x) (y := auxGridPt η k)]

/-- Chosen covering disk index for each lattice point `auxGridPt η k`. -/
noncomputable def auxGridIdx (p : ℕ → Plane)
    (hcov : ∀ x : Plane, ∃ i : ℕ, x ∈ Metric.closedBall (p i) 1)
    (η : ℝ) (k : ℤ × ℤ) : ℕ :=
  (hcov (auxGridPt η k)).choose

lemma auxGridPt_mem_closedBall (p : ℕ → Plane)
    (hcov : ∀ x : Plane, ∃ i : ℕ, x ∈ Metric.closedBall (p i) 1)
    (η : ℝ) (k : ℤ × ℤ) :
    auxGridPt η k ∈ Metric.closedBall (p (auxGridIdx p hcov η k)) 1 :=
  (hcov (auxGridPt η k)).choose_spec

/-- Raw set of distinct centers: all centers of `F` together with the grid-covering centers. -/
def auxRawCenters (p : ℕ → Plane)
    (hcov : ∀ x : Plane, ∃ i : ℕ, x ∈ Metric.closedBall (p i) 1)
    (F : Finset ℕ) (η : ℝ) : Set Plane :=
  {c : Plane | (∃ i ∈ F, p i = c) ∨ ∃ k : ℤ × ℤ, p (auxGridIdx p hcov η k) = c}

/-- Deduplicated index type of auxiliary sites (distinct centers in `auxRawCenters`). -/
abbrev auxIdx (p : ℕ → Plane)
    (hcov : ∀ x : Plane, ∃ i : ℕ, x ∈ Metric.closedBall (p i) 1)
    (F : Finset ℕ) (η : ℝ) : Type :=
  {c : Plane // c ∈ auxRawCenters p hcov F η}

lemma auxOrigIdx_exists (p : ℕ → Plane)
    (hcov : ∀ x : Plane, ∃ i : ℕ, x ∈ Metric.closedBall (p i) 1)
    (F : Finset ℕ) (η : ℝ) (a : auxIdx p hcov F η) :
    ∃ i : ℕ, p i = a.1 := by
  rcases a.2 with ⟨i, _, hi⟩ | ⟨k, hk⟩
  · exact ⟨i, hi⟩
  · exact ⟨auxGridIdx p hcov η k, hk⟩

/-- An original index in `ℕ` realizing each auxiliary site center. -/
noncomputable def auxOrigIdx (p : ℕ → Plane)
    (hcov : ∀ x : Plane, ∃ i : ℕ, x ∈ Metric.closedBall (p i) 1)
    (F : Finset ℕ) (η : ℝ) (a : auxIdx p hcov F η) : ℕ :=
  Classical.choose (auxOrigIdx_exists p hcov F η a)

lemma auxOrigIdx_spec (p : ℕ → Plane)
    (hcov : ∀ x : Plane, ∃ i : ℕ, x ∈ Metric.closedBall (p i) 1)
    (F : Finset ℕ) (η : ℝ) (a : auxIdx p hcov F η) :
    p (auxOrigIdx p hcov F η a) = a.1 :=
  Classical.choose_spec (auxOrigIdx_exists p hcov F η a)

lemma auxOrigIdx_ne_of_ne (p : ℕ → Plane)
    (hcov : ∀ x : Plane, ∃ i : ℕ, x ∈ Metric.closedBall (p i) 1)
    (F : Finset ℕ) (η : ℝ) {a b : auxIdx p hcov F η} (hab : a ≠ b) :
    auxOrigIdx p hcov F η a ≠ auxOrigIdx p hcov F η b := by
  intro heq
  apply hab
  apply Subtype.ext
  rw [← auxOrigIdx_spec p hcov F η a, ← auxOrigIdx_spec p hcov F η b, heq]

/-- Rescaled auxiliary site positions `q(a) = (1 + η)⁻¹ • a.1`. -/
noncomputable def auxSite (p : ℕ → Plane)
    (hcov : ∀ x : Plane, ∃ i : ℕ, x ∈ Metric.closedBall (p i) 1)
    (F : Finset ℕ) (η : ℝ) (a : auxIdx p hcov F η) : Plane :=
  (auxScale η)⁻¹ • a.1

/-- Distance scaling identity for `auxScale η`. -/
lemma dist_auxScale_smul {η : ℝ} (hη : 0 < η) (x y : Plane) :
    dist (auxScale η • x) (auxScale η • y) = auxScale η * dist x y := by
  have hR : 0 < auxScale η := auxScale_pos hη
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR]

lemma dist_auxScale_inv_smul {η : ℝ} (hη : 0 < η) (x y : Plane) :
    dist ((auxScale η)⁻¹ • x) ((auxScale η)⁻¹ • y) = (auxScale η)⁻¹ * dist x y := by
  have hR : 0 < (auxScale η)⁻¹ := inv_pos.mpr (auxScale_pos hη)
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR]

/-! ### Property 1: Local finiteness -/

theorem auxSites_locallyFinite (p : ℕ → Plane)
    (hcov : ∀ x : Plane, ∃ i : ℕ, x ∈ Metric.closedBall (p i) 1)
    (F : Finset ℕ) {η : ℝ} (hη : 0 < η) :
    LocallyFinite (fun a : auxIdx p hcov F η => Metric.closedBall (auxSite p hcov F η a) 1) := by
  intro x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩
  have hRpos : 0 < auxScale η := auxScale_pos hη
  have hδpos : 0 < η / 2 := by linarith
  let c : Plane := auxScale η • x
  let B : ℝ := 1 + 2 * auxScale η
  let m0 : ℤ := ⌊(c 0 - B) / (η / 2)⌋
  let m1 : ℤ := ⌈(c 0 + B) / (η / 2)⌉
  let n0 : ℤ := ⌊(c 1 - B) / (η / 2)⌋
  let n1 : ℤ := ⌈(c 1 + B) / (η / 2)⌉
  let box : Finset (ℤ × ℤ) := Finset.Icc m0 m1 ×ˢ Finset.Icc n0 n1
  let allowed : Set Plane :=
    (↑(F.image p) : Set Plane) ∪ (↑(box.image (fun k => p (auxGridIdx p hcov η k))) : Set Plane)
  have hfin_allowed : allowed.Finite :=
    (Finset.finite_toSet _).union (Finset.finite_toSet _)
  have hsub :
      Subtype.val '' {a : auxIdx p hcov F η |
        (Metric.closedBall (auxSite p hcov F η a) 1 ∩ Metric.ball x 1).Nonempty} ⊆ allowed := by
    rintro _ ⟨a, ⟨y, hy1, hy2⟩, rfl⟩
    have hdist_site : dist (auxSite p hcov F η a) x ≤ 2 := by
      have h1 : dist (auxSite p hcov F η a) y ≤ 1 := by
        simpa [dist_comm] using Metric.mem_closedBall.mp hy1
      have h2 : dist y x < 1 := Metric.mem_ball.mp hy2
      linarith [dist_triangle (auxSite p hcov F η a) y x]
    have hdist_raw : dist a.1 c ≤ 2 * auxScale η := by
      have hscale := dist_auxScale_smul hη (auxSite p hcov F η a) x
      have hsimp : auxScale η • auxSite p hcov F η a = a.1 := by
        unfold auxSite
        rw [smul_smul, mul_inv_cancel₀ hRpos.ne', one_smul]
      rw [hsimp] at hscale
      rw [hscale]
      nlinarith
    rcases a.2 with ⟨i, hiF, hi⟩ | ⟨k, hk⟩
    · left
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, hiF, hi⟩)
    · right
      have hdist_grid : dist (auxGridPt η k) c ≤ B := by
        have hg : dist (auxGridPt η k) a.1 ≤ 1 := by
          rw [← hk]
          exact Metric.mem_closedBall.mp (auxGridPt_mem_closedBall p hcov η k)
        calc dist (auxGridPt η k) c
            ≤ dist (auxGridPt η k) a.1 + dist a.1 c := dist_triangle _ _ _
          _ ≤ 1 + 2 * auxScale η := add_le_add hg hdist_raw
      have hcoord0 : |auxGridPt η k 0 - c 0| ≤ B := by
        calc |auxGridPt η k 0 - c 0|
            = ‖(auxGridPt η k - c) 0‖ := by simp [Real.norm_eq_abs]
          _ ≤ ‖auxGridPt η k - c‖ := PiLp.norm_apply_le _ 0
          _ = dist (auxGridPt η k) c := (dist_eq_norm _ _).symm
          _ ≤ B := hdist_grid
      have hcoord1 : |auxGridPt η k 1 - c 1| ≤ B := by
        calc |auxGridPt η k 1 - c 1|
            = ‖(auxGridPt η k - c) 1‖ := by simp [Real.norm_eq_abs]
          _ ≤ ‖auxGridPt η k - c‖ := PiLp.norm_apply_le _ 1
          _ = dist (auxGridPt η k) c := (dist_eq_norm _ _).symm
          _ ≤ B := hdist_grid
      have hk_mem : k ∈ box := by
        rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        have h0 := abs_le.mp hcoord0
        have h1 := abs_le.mp hcoord1
        simp only [auxGridPt_apply_zero, auxGridPt_apply_one] at h0 h1
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · have hle : (m0 : ℝ) ≤ (k.1 : ℝ) :=
            (Int.floor_le _).trans ((div_le_iff₀ hδpos).mpr (by linarith))
          exact_mod_cast hle
        · have hle : (k.1 : ℝ) ≤ (m1 : ℝ) :=
            ((le_div_iff₀ hδpos).mpr (by linarith)).trans (Int.le_ceil _)
          exact_mod_cast hle
        · have hle : (n0 : ℝ) ≤ (k.2 : ℝ) :=
            (Int.floor_le _).trans ((div_le_iff₀ hδpos).mpr (by linarith))
          exact_mod_cast hle
        · have hle : (k.2 : ℝ) ≤ (n1 : ℝ) :=
            ((le_div_iff₀ hδpos).mpr (by linarith)).trans (Int.le_ceil _)
          exact_mod_cast hle
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, hk_mem, hk⟩)
  exact Set.Finite.of_finite_image (hfin_allowed.subset hsub) Subtype.val_injective.injOn

/-! ### Property 2: Covering radius `≤ 1` -/

theorem auxSites_covering (p : ℕ → Plane)
    (hcov : ∀ x : Plane, ∃ i : ℕ, x ∈ Metric.closedBall (p i) 1)
    (F : Finset ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ z : Plane, ∃ a : auxIdx p hcov F η, z ∈ Metric.closedBall (auxSite p hcov F η a) 1 := by
  intro z
  have hRpos : 0 < auxScale η := auxScale_pos hη
  obtain ⟨k, hk⟩ := exists_auxGridPt_dist_le hη (auxScale η • z)
  let a : auxIdx p hcov F η := ⟨p (auxGridIdx p hcov η k), Or.inr ⟨k, rfl⟩⟩
  refine ⟨a, ?_⟩
  rw [Metric.mem_closedBall]
  have hraw : dist (auxScale η • z) a.1 ≤ auxScale η := by
    calc dist (auxScale η • z) a.1
        ≤ dist (auxScale η • z) (auxGridPt η k) + dist (auxGridPt η k) a.1 :=
          dist_triangle _ _ _
      _ ≤ η + 1 := add_le_add hk (Metric.mem_closedBall.mp (auxGridPt_mem_closedBall p hcov η k))
      _ = auxScale η := by unfold auxScale; ring
  have hscale := dist_auxScale_inv_smul hη (auxScale η • z) a.1
  have hsimp : (auxScale η)⁻¹ • (auxScale η • z) = z := by
    rw [smul_smul, inv_mul_cancel₀ hRpos.ne', one_smul]
  rw [hsimp] at hscale
  change dist z ((auxScale η)⁻¹ • a.1) ≤ 1
  rw [hscale]
  calc (auxScale η)⁻¹ * dist (auxScale η • z) a.1
      ≤ (auxScale η)⁻¹ * auxScale η :=
        mul_le_mul_of_nonneg_left hraw (inv_nonneg.mpr hRpos.le)
    _ = 1 := inv_mul_cancel₀ hRpos.ne'

/-! ### Property 3: Voronoi skeleton lies in `avoidFinset p F` -/

theorem auxSites_voronoi_edge_subset_avoidFinset (p : ℕ → Plane)
    (hcov : ∀ x : Plane, ∃ i : ℕ, x ∈ Metric.closedBall (p i) 1)
    (F : Finset ℕ) {η : ℝ} (hη : 0 < η)
    {z : Plane} {a b : auxIdx p hcov F η} (hab : a ≠ b)
    (hmin : ∀ c : auxIdx p hcov F η,
      dist z (auxSite p hcov F η a) ≤ dist z (auxSite p hcov F η c))
    (heq : dist z (auxSite p hcov F η a) = dist z (auxSite p hcov F η b)) :
    auxScale η • z ∈ avoidFinset p F := by
  intro i hiF hsingly
  have hRpos : 0 < auxScale η := auxScale_pos hη
  let c : auxIdx p hcov F η := ⟨p i, Or.inl ⟨i, hiF, rfl⟩⟩
  have hda_raw : dist (auxScale η • z) a.1 ≤ 1 := by
    have h1 : dist z (auxSite p hcov F η a) ≤ dist z (auxSite p hcov F η c) := hmin c
    have hsc := mul_le_mul_of_nonneg_left h1 hRpos.le
    have hl : auxScale η * dist z (auxSite p hcov F η a) = dist (auxScale η • z) a.1 := by
      have := dist_auxScale_smul hη z (auxSite p hcov F η a)
      unfold auxSite at this
      rw [smul_smul, mul_inv_cancel₀ hRpos.ne', one_smul] at this
      exact this.symm
    have hr : auxScale η * dist z (auxSite p hcov F η c) = dist (auxScale η • z) (p i) := by
      have := dist_auxScale_smul hη z (auxSite p hcov F η c)
      unfold auxSite at this
      rw [smul_smul, mul_inv_cancel₀ hRpos.ne', one_smul] at this
      exact this.symm
    rw [hl, hr] at hsc
    exact hsc.trans (Metric.mem_closedBall.mp hsingly.1)
  have hdb_raw : dist (auxScale η • z) b.1 ≤ 1 := by
    have hsc := congrArg (fun t => auxScale η * t) heq
    have hl : auxScale η * dist z (auxSite p hcov F η a) = dist (auxScale η • z) a.1 := by
      have := dist_auxScale_smul hη z (auxSite p hcov F η a)
      unfold auxSite at this
      rw [smul_smul, mul_inv_cancel₀ hRpos.ne', one_smul] at this
      exact this.symm
    have hr : auxScale η * dist z (auxSite p hcov F η b) = dist (auxScale η • z) b.1 := by
      have := dist_auxScale_smul hη z (auxSite p hcov F η b)
      unfold auxSite at this
      rw [smul_smul, mul_inv_cancel₀ hRpos.ne', one_smul] at this
      exact this.symm
    rw [hl, hr] at hsc
    exact hsc ▸ hda_raw
  have ha_mem : auxScale η • z ∈ Metric.closedBall (p (auxOrigIdx p hcov F η a)) 1 := by
    rw [Metric.mem_closedBall, auxOrigIdx_spec p hcov F η a]
    exact hda_raw
  have hb_mem : auxScale η • z ∈ Metric.closedBall (p (auxOrigIdx p hcov F η b)) 1 := by
    rw [Metric.mem_closedBall, auxOrigIdx_spec p hcov F η b]
    exact hdb_raw
  have hne_orig := auxOrigIdx_ne_of_ne p hcov F η hab
  by_cases ha_i : auxOrigIdx p hcov F η a = i
  · exact hsingly.2 (auxOrigIdx p hcov F η b) (by rwa [← ha_i, ne_comm]) hb_mem
  · exact hsingly.2 (auxOrigIdx p hcov F η a) ha_i ha_mem

/-! ### Property 4: Safe balls are doubly covered -/

theorem auxSites_safe_ball_twice (p : ℕ → Plane)
    (hcov : ∀ x : Plane, ∃ i : ℕ, x ∈ Metric.closedBall (p i) 1)
    (F : Finset ℕ) {η : ℝ} (hη : 0 < η)
    {w : Plane} {a b : auxIdx p hcov F η} (hab : a ≠ b)
    (ha : dist w (auxSite p hcov F η a) ≤ 1 - auxBeta η)
    (hb : dist w (auxSite p hcov F η b) ≤ 1 - auxBeta η) :
    twice p (auxScale η • w) := by
  have hRpos : 0 < auxScale η := auxScale_pos hη
  have hinv := one_sub_auxBeta hη
  rw [hinv] at ha hb
  have hda : dist (auxScale η • w) (p (auxOrigIdx p hcov F η a)) ≤ 1 := by
    rw [auxOrigIdx_spec p hcov F η a]
    have hsc := dist_auxScale_smul hη w (auxSite p hcov F η a)
    unfold auxSite at hsc
    rw [smul_smul, mul_inv_cancel₀ hRpos.ne', one_smul] at hsc
    rw [hsc]
    calc auxScale η * dist w ((auxScale η)⁻¹ • a.1)
        ≤ auxScale η * (auxScale η)⁻¹ :=
          mul_le_mul_of_nonneg_left ha hRpos.le
      _ = 1 := mul_inv_cancel₀ hRpos.ne'
  have hdb : dist (auxScale η • w) (p (auxOrigIdx p hcov F η b)) ≤ 1 := by
    rw [auxOrigIdx_spec p hcov F η b]
    have hsc := dist_auxScale_smul hη w (auxSite p hcov F η b)
    unfold auxSite at hsc
    rw [smul_smul, mul_inv_cancel₀ hRpos.ne', one_smul] at hsc
    rw [hsc]
    calc auxScale η * dist w ((auxScale η)⁻¹ • b.1)
        ≤ auxScale η * (auxScale η)⁻¹ :=
          mul_le_mul_of_nonneg_left hb hRpos.le
      _ = 1 := mul_inv_cancel₀ hRpos.ne'
  exact ⟨auxOrigIdx p hcov F η a, auxOrigIdx p hcov F η b,
    auxOrigIdx_ne_of_ne p hcov F η hab,
    Metric.mem_closedBall.mpr hda, Metric.mem_closedBall.mpr hdb⟩

theorem auxSites_safe_ball_mem_avoidFinset (p : ℕ → Plane)
    (hcov : ∀ x : Plane, ∃ i : ℕ, x ∈ Metric.closedBall (p i) 1)
    (F : Finset ℕ) {η : ℝ} (hη : 0 < η)
    {w : Plane} {a b : auxIdx p hcov F η} (hab : a ≠ b)
    (ha : dist w (auxSite p hcov F η a) ≤ 1 - auxBeta η)
    (hb : dist w (auxSite p hcov F η b) ≤ 1 - auxBeta η) :
    auxScale η • w ∈ avoidFinset p F :=
  twiceRegion_subset_avoidFinset p F (auxSites_safe_ball_twice p hcov F hη hab ha hb)

/-! ### Property 5: Rescaled intrinsic potential `u_aux` -/

/-- Rescaled intrinsic distance potential on `avoidFinset p F`. -/
noncomputable def auxScaledDist (p : ℕ → Plane) (F : Finset ℕ) (η : ℝ) (A z : Plane) : ℝ :=
  (auxScale η)⁻¹ * (setIntrinsicDist (avoidFinset p F) A (auxScale η • z)).toReal

/-- Helper: `setIntrinsicDist (avoidFinset p F) P Q ≠ ⊤` for all `P, Q ∈ avoidFinset p F`. -/
lemma setIntrinsicDist_avoidFinset_ne_top (p : ℕ → Plane)
    (hcov : ∀ x : Plane, ∃ i : ℕ, x ∈ Metric.closedBall (p i) 1)
    (F : Finset ℕ) {P Q : Plane} (hP : P ∈ avoidFinset p F) (hQ : Q ∈ avoidFinset p F) :
    setIntrinsicDist (avoidFinset p F) P Q ≠ ⊤ := by
  obtain ⟨C₁, _, hC₁⟩ := uniform_coarse_bound_avoidFinset
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hC₁ p hcov F P Q hP hQ)

/-- (i) `auxScaledDist` is `1`-Lipschitz on every convex subset whose `R`-image lies
in `avoidFinset p F` (in particular, along every Voronoi edge and every safe square). -/
theorem auxScaledDist_abs_sub_le_dist_of_convex (p : ℕ → Plane)
    (hcov : ∀ x : Plane, ∃ i : ℕ, x ∈ Metric.closedBall (p i) 1)
    (F : Finset ℕ) {η : ℝ} (hη : 0 < η)
    {A : Plane} (hA : A ∈ avoidFinset p F)
    {S : Set Plane} (hconv : Convex ℝ S)
    (hS : ∀ w ∈ S, auxScale η • w ∈ avoidFinset p F)
    {x y : Plane} (hx : x ∈ S) (hy : y ∈ S) :
    |auxScaledDist p F η A x - auxScaledDist p F η A y| ≤ dist x y := by
  have hRpos : 0 < auxScale η := auxScale_pos hη
  have hS' : (fun w => auxScale η • w) '' S ⊆ avoidFinset p F := by
    rintro _ ⟨w, hw, rfl⟩
    exact hS w hw
  have hconv' : Convex ℝ ((fun w => auxScale η • w) '' S) :=
    hconv.linear_image (auxScale η • LinearMap.id)
  have hx' : auxScale η • x ∈ (fun w => auxScale η • w) '' S := ⟨x, hx, rfl⟩
  have hy' : auxScale η • y ∈ (fun w => auxScale η • w) '' S := ⟨y, hy, rfl⟩
  have hfin_x := setIntrinsicDist_avoidFinset_ne_top p hcov F hA (hS x hx)
  have hfin_y := setIntrinsicDist_avoidFinset_ne_top p hcov F hA (hS y hy)
  have hxy_enn := setIntrinsicDist_diff_le_dist_of_convex hconv' hS' (A := A) hx' hy'
  have hyx_enn := setIntrinsicDist_diff_le_dist_of_convex hconv' hS' (A := A) hy' hx'
  have hxy_real :
      (setIntrinsicDist (avoidFinset p F) A (auxScale η • x)).toReal -
      (setIntrinsicDist (avoidFinset p F) A (auxScale η • y)).toReal ≤
        dist (auxScale η • x) (auxScale η • y) := by
    have hle := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hfin_y, ENNReal.ofReal_ne_top⟩) hxy_enn
    rw [ENNReal.toReal_add hfin_y ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal dist_nonneg, dist_comm] at hle
    linarith
  have hyx_real :
      (setIntrinsicDist (avoidFinset p F) A (auxScale η • y)).toReal -
      (setIntrinsicDist (avoidFinset p F) A (auxScale η • x)).toReal ≤
        dist (auxScale η • x) (auxScale η • y) := by
    have hle := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hfin_x, ENNReal.ofReal_ne_top⟩) hyx_enn
    rw [ENNReal.toReal_add hfin_x ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal dist_nonneg] at hle
    linarith
  have habs_raw :
      |(setIntrinsicDist (avoidFinset p F) A (auxScale η • x)).toReal -
       (setIntrinsicDist (avoidFinset p F) A (auxScale η • y)).toReal| ≤
        auxScale η * dist x y := by
    rw [← dist_auxScale_smul hη x y]
    exact abs_sub_le_iff.mpr ⟨hxy_real, hyx_real⟩
  unfold auxScaledDist
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hRpos)]
  calc (auxScale η)⁻¹ *
        |(setIntrinsicDist (avoidFinset p F) A (auxScale η • x)).toReal -
         (setIntrinsicDist (avoidFinset p F) A (auxScale η • y)).toReal|
      ≤ (auxScale η)⁻¹ * (auxScale η * dist x y) :=
        mul_le_mul_of_nonneg_left habs_raw (inv_nonneg.mpr hRpos.le)
    _ = dist x y := by rw [← mul_assoc, inv_mul_cancel₀ hRpos.ne', one_mul]

/-- (ii) Uniform coarse endpoint bounds for `auxScaledDist`, with an absolute constant
`C₁ > 0` independent of `p`, `F`, `η`, `A`, `B`, `z`. -/
theorem auxScaledDist_coarse_endpoint_bounds :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (p : ℕ → Plane)
        (_hcov : ∀ x : Plane, ∃ i : ℕ, x ∈ Metric.closedBall (p i) 1)
        (F : Finset ℕ) {η : ℝ}, 0 < η → η < 1 / 10 →
        ∀ {A B z : Plane},
          A ∈ avoidFinset p F →
          B ∈ avoidFinset p F →
          auxScale η • z ∈ avoidFinset p F →
          |auxScaledDist p F η A z - auxScaledDist p F η A ((auxScale η)⁻¹ • A)| ≤
            C₁ * (1 + dist ((auxScale η)⁻¹ • A) z) ∧
          |auxScaledDist p F η A ((auxScale η)⁻¹ • B) - auxScaledDist p F η A z| ≤
            C₁ * (1 + dist z ((auxScale η)⁻¹ • B)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := uniform_coarse_bound_avoidFinset
  refine ⟨C₁, hC₁_pos, fun p hcov F η hη _ A B z hA hB hz => ?_⟩
  have hRpos : 0 < auxScale η := auxScale_pos hη
  have hRge1 : 1 ≤ auxScale η := auxScale_ge_one hη
  have hcancel : ∀ w : Plane, auxScale η • ((auxScale η)⁻¹ • w) = w := fun w => by
    rw [smul_smul, mul_inv_cancel₀ hRpos.ne', one_smul]
  have hbound_toReal : ∀ {P Q : Plane}, P ∈ avoidFinset p F → Q ∈ avoidFinset p F →
      (setIntrinsicDist (avoidFinset p F) P Q).toReal ≤ C₁ * (1 + dist P Q) := by
    intro P Q hP hQ
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hC₁ p hcov F P Q hP hQ)
    rwa [ENNReal.toReal_ofReal (mul_nonneg hC₁_pos.le (by linarith [dist_nonneg (x := P) (y := Q)]))] at hle
  have hrescale_bound : ∀ {P Q : Plane},
      (auxScale η)⁻¹ * (C₁ * (1 + dist (auxScale η • P) (auxScale η • Q))) ≤
        C₁ * (1 + dist P Q) := by
    intro P Q
    rw [dist_auxScale_smul hη P Q]
    have h1 : (auxScale η)⁻¹ ≤ 1 := by
      exact inv_le_one_of_one_le₀ hRge1
    calc (auxScale η)⁻¹ * (C₁ * (1 + auxScale η * dist P Q))
        = C₁ * ((auxScale η)⁻¹ + (auxScale η)⁻¹ * auxScale η * dist P Q) := by ring
      _ = C₁ * ((auxScale η)⁻¹ + dist P Q) := by
          rw [inv_mul_cancel₀ hRpos.ne', one_mul]
      _ ≤ C₁ * (1 + dist P Q) :=
          mul_le_mul_of_nonneg_left (by linarith) hC₁_pos.le
  constructor
  · have hA_self : auxScaledDist p F η A ((auxScale η)⁻¹ • A) = 0 := by
      unfold auxScaledDist
      rw [hcancel A, setIntrinsicDist_self hA, ENNReal.toReal_zero, mul_zero]
    rw [hA_self, sub_zero]
    unfold auxScaledDist
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hRpos.le) ENNReal.toReal_nonneg)]
    have hle := hbound_toReal hA hz
    calc (auxScale η)⁻¹ * (setIntrinsicDist (avoidFinset p F) A (auxScale η • z)).toReal
        ≤ (auxScale η)⁻¹ * (C₁ * (1 + dist A (auxScale η • z))) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hRpos.le)
      _ = (auxScale η)⁻¹ * (C₁ * (1 + dist (auxScale η • ((auxScale η)⁻¹ • A)) (auxScale η • z))) := by
          rw [hcancel A]
      _ ≤ C₁ * (1 + dist ((auxScale η)⁻¹ • A) z) := hrescale_bound
  · have hfin_B := setIntrinsicDist_avoidFinset_ne_top p hcov F hA hB
    have hfin_z := setIntrinsicDist_avoidFinset_ne_top p hcov F hA hz
    have hfin_zB := setIntrinsicDist_avoidFinset_ne_top p hcov F hz hB
    have hfin_Bz := setIntrinsicDist_avoidFinset_ne_top p hcov F hB hz
    have htri1 : (setIntrinsicDist (avoidFinset p F) A B).toReal -
        (setIntrinsicDist (avoidFinset p F) A (auxScale η • z)).toReal ≤
        (setIntrinsicDist (avoidFinset p F) (auxScale η • z) B).toReal := by
      have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_z, hfin_zB⟩)
        (setIntrinsicDist_triangle (avoidFinset p F) A (auxScale η • z) B)
      rw [ENNReal.toReal_add hfin_z hfin_zB] at hle
      linarith
    have htri2 : (setIntrinsicDist (avoidFinset p F) A (auxScale η • z)).toReal -
        (setIntrinsicDist (avoidFinset p F) A B).toReal ≤
        (setIntrinsicDist (avoidFinset p F) (auxScale η • z) B).toReal := by
      have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_B, hfin_Bz⟩)
        (setIntrinsicDist_triangle (avoidFinset p F) A B (auxScale η • z))
      rw [ENNReal.toReal_add hfin_B hfin_Bz, setIntrinsicDist_symm (avoidFinset p F) B] at hle
      linarith
    have habs :
        |(setIntrinsicDist (avoidFinset p F) A B).toReal -
         (setIntrinsicDist (avoidFinset p F) A (auxScale η • z)).toReal| ≤
          C₁ * (1 + dist (auxScale η • z) B) :=
      (abs_sub_le_iff.mpr ⟨htri1, htri2⟩).trans (hbound_toReal hz hB)
    unfold auxScaledDist
    rw [hcancel B, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hRpos)]
    calc (auxScale η)⁻¹ *
          |(setIntrinsicDist (avoidFinset p F) A B).toReal -
           (setIntrinsicDist (avoidFinset p F) A (auxScale η • z)).toReal|
        ≤ (auxScale η)⁻¹ * (C₁ * (1 + dist (auxScale η • z) B)) :=
          mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr hRpos.le)
      _ = (auxScale η)⁻¹ * (C₁ * (1 + dist (auxScale η • z) (auxScale η • ((auxScale η)⁻¹ • B)))) := by
          rw [hcancel B]
      _ ≤ C₁ * (1 + dist z ((auxScale η)⁻¹ • B)) := hrescale_bound

end FejesToth
