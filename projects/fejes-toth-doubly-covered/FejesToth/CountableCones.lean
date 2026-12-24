module

public import FejesToth.CountableReference
public import FejesToth.Coarse
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Sequences
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Nat.Pairing

@[expose] public section

open scoped ENNReal NNReal RealInnerProductSpace
open Filter Topology MeasureTheory

namespace FejesToth

/-! ### 1. Truncated intrinsic distance and uniform cone classes -/

/-- Truncated intrinsic distance `u(z) = min(T, d_X(A, z))` as a real number. -/
noncomputable def truncU (p : ℕ → Plane) (T : ℝ) (A z : Plane) : ℝ :=
  (min (ENNReal.ofReal T) (intrinsicDist p A z)).toReal

/-- Uniform open-cone class `G(v, c)`. -/
def coneClass (p : ℕ → Plane) (v : Plane) (c : ℝ) : Set Plane :=
  {x : Plane | twice p x ∧
    ∀ t ∈ Set.Ioo 0 c, Metric.ball (x + t • v) (c * t) ⊆ twiceRegion p}

theorem truncU_nonneg (p : ℕ → Plane) (T : ℝ) (A z : Plane) :
    0 ≤ truncU p T A z :=
  ENNReal.toReal_nonneg

theorem truncU_le {p : ℕ → Plane} {T : ℝ} (hT : 0 ≤ T) (A z : Plane) :
    truncU p T A z ≤ T := by
  unfold truncU
  calc (min (ENNReal.ofReal T) (intrinsicDist p A z)).toReal
      ≤ (ENNReal.ofReal T).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_left _ _)
    _ = T := ENNReal.toReal_ofReal hT

/-- Helper: `s ↦ (min (ofReal T) s).toReal` is 1-Lipschitz with respect to `add` in `ℝ≥0∞`. -/
private lemma trunc_sub_le_of_le_add {T d : ℝ} (_hT : 0 ≤ T) (hd : 0 ≤ d)
    {a b : ℝ≥0∞} (hab : a ≤ b + ENNReal.ofReal d) :
    (min (ENNReal.ofReal T) a).toReal - (min (ENNReal.ofReal T) b).toReal ≤ d := by
  have h1 : min (ENNReal.ofReal T) a ≤ min (ENNReal.ofReal T) b + ENNReal.ofReal d := by
    calc min (ENNReal.ofReal T) a
        ≤ min (ENNReal.ofReal T + ENNReal.ofReal d) (b + ENNReal.ofReal d) :=
          le_min ((min_le_left _ _).trans le_self_add) ((min_le_right _ _).trans hab)
      _ = min (ENNReal.ofReal T) b + ENNReal.ofReal d := by
          rcases le_total (ENNReal.ofReal T) b with h | h
          · rw [min_eq_left h, min_eq_left (by gcongr)]
          · rw [min_eq_right h, min_eq_right (by gcongr)]
  have hfin_b : min (ENNReal.ofReal T) b ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _)
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_b, ENNReal.ofReal_ne_top⟩) h1
  rw [ENNReal.toReal_add hfin_b ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hd] at h2
  linarith

/-- If the straight-line segment between `x` and `y` lies in `twiceRegion p`, then
`|u(x) - u(y)| ≤ dist x y`, even if either intrinsic distance is `+∞`. -/
theorem abs_truncU_sub_le_dist_of_convex {p : ℕ → Plane} {T : ℝ} (hT : 0 ≤ T)
    {S : Set Plane} (hconv : Convex ℝ S) (hS : S ⊆ twiceRegion p)
    {A x y : Plane} (hx : x ∈ S) (hy : y ∈ S) :
    |truncU p T A x - truncU p T A y| ≤ dist x y := by
  have hsub : ∀ u v : Plane, u ∈ S → v ∈ S →
      truncU p T A u - truncU p T A v ≤ dist u v := by
    intro u v hu hv
    have hle : intrinsicDist p A u ≤ intrinsicDist p A v + ENNReal.ofReal (dist v u) :=
      intrinsicDist_diff_le_dist_of_convex hconv (fun w hw => hS hw) hu hv
    rw [dist_comm] at hle
    exact trunc_sub_le_of_le_add hT dist_nonneg hle
  rw [abs_sub_le_iff]
  exact ⟨hsub x y hx hy, by rw [dist_comm]; exact hsub y x hy hx⟩

/-- Segment version of `abs_truncU_sub_le_dist_of_convex`. -/
theorem abs_truncU_sub_le_dist_of_segment {p : ℕ → Plane} {T : ℝ} (hT : 0 ≤ T)
    {A x y : Plane} (hseg : segment ℝ x y ⊆ twiceRegion p) :
    |truncU p T A x - truncU p T A y| ≤ dist x y :=
  abs_truncU_sub_le_dist_of_convex hT (convex_segment x y) hseg
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)

/-! ### 2. Lipschitz bound on uniform cone classes -/

/-- `truncU p T A` is globally Lipschitz on `coneClass p v c` with constant
`max (4 / c + 1) (2 * T / c^2)`. -/
theorem lipschitzOn_truncU_coneClass {p : ℕ → Plane} {T : ℝ} {A v : Plane} {c : ℝ}
    (hT : 0 ≤ T) (hv : ‖v‖ = 1) (hc0 : 0 < c) (_hc1 : c < 1) :
    LipschitzOnWith (Real.toNNReal (max (4 / c + 1) (2 * T / c ^ 2)))
      (truncU p T A) (coneClass p v c) := by
  let L : ℝ := max (4 / c + 1) (2 * T / c ^ 2)
  have hL_nonneg : 0 ≤ L := by
    exact le_trans (by positivity) (le_max_left _ _)
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Real.coe_toNNReal L hL_nonneg, Real.dist_eq]
  set h := dist x y
  by_cases hh0 : h = 0
  · have hxy : x = y := dist_eq_zero.mp hh0
    simp [hxy, hh0]
  have hh_pos : 0 < h := lt_of_le_of_ne dist_nonneg (Ne.symm hh0)
  by_cases hh : h < c ^ 2 / 2
  · let t : ℝ := 2 * h / c
    have ht_pos : 0 < t := by positivity
    have ht_lt : t < c := by
      rw [show t = 2 * h / c from rfl, div_lt_iff₀ hc0]
      nlinarith
    let w : Plane := x + t • v
    have hseg_xw : segment ℝ x w ⊆ twiceRegion p := by
      rintro z ⟨a, b, ha, hb, hab, rfl⟩
      by_cases hb0 : b = 0
      · subst hb0
        simp only [zero_smul, add_zero] at hab ⊢
        subst hab
        simpa [twiceRegion] using hx.1
      have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have hbt : b * t ∈ Set.Ioo 0 c := ⟨mul_pos hb_pos ht_pos, by nlinarith⟩
      apply hx.2 (b * t) hbt
      have heq : a • x + b • w = x + (b * t) • v := by
        simp only [w, smul_add, smul_smul]
        rw [← add_assoc, ← add_smul, hab, one_smul]
      rw [heq, Metric.mem_ball, dist_self]
      exact mul_pos hc0 hbt.1
    have hseg_yw : segment ℝ y w ⊆ twiceRegion p := by
      rintro z ⟨a, b, ha, hb, hab, rfl⟩
      by_cases hb0 : b = 0
      · subst hb0
        simp only [zero_smul, add_zero] at hab ⊢
        subst hab
        simpa [twiceRegion] using hy.1
      have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have hbt : b * t ∈ Set.Ioo 0 c := ⟨mul_pos hb_pos ht_pos, by nlinarith⟩
      apply hy.2 (b * t) hbt
      have hdiff : (a • y + b • w) - (y + (b * t) • v) = b • (x - y) := by
        have ha_eq : a = 1 - b := by linarith
        rw [ha_eq]
        simp only [w, sub_smul, one_smul, smul_add, smul_sub, smul_smul]
        abel
      rw [Metric.mem_ball, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
        abs_of_pos hb_pos, ← dist_eq_norm]
      have : c * (b * t) = b * (2 * h) := by
        simp only [t]; field_simp
      rw [this]
      nlinarith
    have hd_xw : dist x w = t := by
      simp [w, dist_eq_norm, norm_smul, abs_of_pos ht_pos, hv]
    have hd_yw : dist w y ≤ t + h := by
      calc dist w y ≤ dist w x + dist x y := dist_triangle w x y
        _ = t + h := by rw [dist_comm w x, hd_xw]
    calc |truncU p T A x - truncU p T A y|
        ≤ |truncU p T A x - truncU p T A w| + |truncU p T A w - truncU p T A y| :=
          abs_sub_le _ _ _
      _ ≤ dist x w + dist w y :=
          add_le_add (abs_truncU_sub_le_dist_of_segment hT hseg_xw)
            (abs_truncU_sub_le_dist_of_segment hT (by rwa [segment_symm]))
      _ ≤ t + (t + h) := add_le_add hd_xw.le hd_yw
      _ = (4 / c + 1) * h := by simp only [t]; field_simp; ring
      _ ≤ L * h := mul_le_mul_of_nonneg_right (le_max_left _ _) hh_pos.le
  · push Not at hh
    have hux : 0 ≤ truncU p T A x ∧ truncU p T A x ≤ T := ⟨truncU_nonneg .., truncU_le hT ..⟩
    have huy : 0 ≤ truncU p T A y ∧ truncU p T A y ≤ T := ⟨truncU_nonneg .., truncU_le hT ..⟩
    have habs : |truncU p T A x - truncU p T A y| ≤ T :=
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hT_le : T ≤ (2 * T / c ^ 2) * h := by
      have hc2 : 0 < c ^ 2 := by positivity
      calc T = (2 * T / c ^ 2) * (c ^ 2 / 2) := by field_simp
        _ ≤ (2 * T / c ^ 2) * h := mul_le_mul_of_nonneg_left hh (by positivity)
    exact habs.trans (hT_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hh_pos.le))

/-! ### 3. Countable dense subset of the unit circle -/

/-- A fixed countable dense subset of the unit circle `Metric.sphere (0 : Plane) 1`. -/
noncomputable def denseUnitDirs : Set Plane :=
  (Subtype.val : Metric.sphere (0 : Plane) 1 → Plane) ''
    (TopologicalSpace.exists_countable_dense (Metric.sphere (0 : Plane) 1)).choose

theorem denseUnitDirs_countable : denseUnitDirs.Countable :=
  (TopologicalSpace.exists_countable_dense (Metric.sphere (0 : Plane) 1)).choose_spec.1.image _

theorem denseUnitDirs_norm {v : Plane} (hv : v ∈ denseUnitDirs) : ‖v‖ = 1 := by
  rcases hv with ⟨⟨w, hw⟩, _, rfl⟩
  simpa [Metric.mem_sphere, dist_zero_right] using hw

/-- Any finite collection of at most two unit vectors that are not opposite admits a direction
in `denseUnitDirs` having strictly positive inner product with both. -/
private lemma exists_denseUnitDir_inner_pos {u₁ u₂ : Plane}
    (hu₁ : ‖u₁‖ ≤ 1) (hu₂ : ‖u₂‖ ≤ 1)
    (hnant : ¬ (‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ u₁ + u₂ = 0)) :
    ∃ v ∈ denseUnitDirs,
      (‖u₁‖ = 1 → 0 < ⟪v, u₁⟫) ∧ (‖u₂‖ = 1 → 0 < ⟪v, u₂⟫) := by
  have hdense :=
    (TopologicalSpace.exists_countable_dense (Metric.sphere (0 : Plane) 1)).choose_spec.2
  have hpick : ∀ w : Plane, ‖w‖ = 1 →
      (‖u₁‖ = 1 → 0 < ⟪w, u₁⟫) → (‖u₂‖ = 1 → 0 < ⟪w, u₂⟫) →
      ∃ v ∈ denseUnitDirs,
        (‖u₁‖ = 1 → 0 < ⟪v, u₁⟫) ∧ (‖u₂‖ = 1 → 0 < ⟪v, u₂⟫) := by
    intro w hw h1 h2
    have hopen : IsOpen {x : Metric.sphere (0 : Plane) 1 |
        (‖u₁‖ = 1 → 0 < ⟪(x : Plane), u₁⟫) ∧ (‖u₂‖ = 1 → 0 < ⟪(x : Plane), u₂⟫)} := by
      have ho1 : IsOpen {x : Metric.sphere (0 : Plane) 1 | ‖u₁‖ = 1 → 0 < ⟪(x : Plane), u₁⟫} := by
        by_cases h : ‖u₁‖ = 1
        · have hc : Continuous (fun x : Metric.sphere (0 : Plane) 1 => ⟪(x : Plane), u₁⟫) :=
            continuous_subtype_val.inner continuous_const
          simpa [h] using isOpen_lt (continuous_const : Continuous fun _ : Metric.sphere (0 : Plane) 1 => (0 : ℝ)) hc
        · simp [h, isOpen_univ]
      have ho2 : IsOpen {x : Metric.sphere (0 : Plane) 1 | ‖u₂‖ = 1 → 0 < ⟪(x : Plane), u₂⟫} := by
        by_cases h : ‖u₂‖ = 1
        · have hc : Continuous (fun x : Metric.sphere (0 : Plane) 1 => ⟪(x : Plane), u₂⟫) :=
            continuous_subtype_val.inner continuous_const
          simpa [h] using isOpen_lt (continuous_const : Continuous fun _ : Metric.sphere (0 : Plane) 1 => (0 : ℝ)) hc
        · simp [h, isOpen_univ]
      exact ho1.inter ho2
    have hne : ({x : Metric.sphere (0 : Plane) 1 |
        (‖u₁‖ = 1 → 0 < ⟪(x : Plane), u₁⟫) ∧
          (‖u₂‖ = 1 → 0 < ⟪(x : Plane), u₂⟫)}).Nonempty :=
      ⟨⟨w, by simpa [Metric.mem_sphere, dist_zero_right] using hw⟩, h1, h2⟩
    obtain ⟨x, hxU, hxD⟩ := hdense.inter_open_nonempty _ hopen hne
    exact ⟨x.1, ⟨x, hxD, rfl⟩, hxU.1, hxU.2⟩
  by_cases h1 : ‖u₁‖ = 1
  · by_cases h2 : ‖u₂‖ = 1
    · have hsum_ne : u₁ + u₂ ≠ 0 := fun hs => hnant ⟨h1, h2, hs⟩
      have hpos : 0 < ‖u₁ + u₂‖ := norm_pos_iff.mpr hsum_ne
      let w : Plane := ‖u₁ + u₂‖⁻¹ • (u₁ + u₂)
      have hw : ‖w‖ = 1 := by
        show ‖‖u₁ + u₂‖⁻¹ • (u₁ + u₂)‖ = 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
      have hsq : 0 < ‖u₁ + u₂‖ ^ 2 := by positivity
      have hnorm_sum : ‖u₁ + u₂‖ ^ 2 = 2 + 2 * ⟪u₁, u₂⟫ := by
        rw [norm_add_sq_real, h1, h2]; ring
      have hinner_gt : 0 < 1 + ⟪u₁, u₂⟫ := by linarith
      refine hpick w hw (fun _ => ?_) (fun _ => ?_)
      · rw [show w = ‖u₁ + u₂‖⁻¹ • (u₁ + u₂) from rfl, real_inner_smul_left, inner_add_left,
          real_inner_self_eq_norm_sq, h1, real_inner_comm u₁ u₂]
        simpa [one_pow] using mul_pos (inv_pos.mpr hpos) hinner_gt
      · rw [show w = ‖u₁ + u₂‖⁻¹ • (u₁ + u₂) from rfl, real_inner_smul_left, inner_add_left,
          real_inner_self_eq_norm_sq, h2]
        simpa [one_pow, add_comm] using mul_pos (inv_pos.mpr hpos) hinner_gt
    · refine hpick u₁ h1 (fun _ => ?_) (fun hc => absurd hc h2)
      rw [real_inner_self_eq_norm_sq, h1]; norm_num
  · by_cases h2 : ‖u₂‖ = 1
    · refine hpick u₂ h2 (fun hc => absurd hc h1) (fun _ => ?_)
      rw [real_inner_self_eq_norm_sq, h2]; norm_num
    · have hne : (Metric.sphere (0 : Plane) 1).Nonempty :=
        ⟨EuclideanSpace.single 0 1, by simp⟩
      obtain ⟨w, hw⟩ := hne
      exact hpick w (by simpa [Metric.mem_sphere, dist_zero_right] using hw)
        (fun hc => absurd hc h1) (fun hc => absurd hc h2)

/-- Single-witness uniform open-cone containment. -/
private lemma exists_rat_cone_in_ball {z pa : Plane} {y a : ℕ → Plane} {v : Plane}
    (hv : ‖v‖ = 1)
    (hy : Tendsto y atTop (nhds z))
    (ha : Tendsto a atTop (nhds pa))
    (hya : ∀ n, dist (y n) (a n) ≤ 1)
    (hpa_le : ‖pa - z‖ ≤ 1)
    (hact : ‖pa - z‖ = 1 → 0 < ⟪v, pa - z⟫) :
    ∃ (c : ℚ) (N : ℕ), (0 : ℝ) < (c : ℝ) ∧ (c : ℝ) < 1 ∧
      ∀ n ≥ N, ∀ t ∈ Set.Ioo (0 : ℝ) (c : ℝ),
        Metric.ball (y n + t • v) ((c : ℝ) * t) ⊆ Metric.ball (a n) 1 := by
  by_cases h1 : ‖pa - z‖ = 1
  · set η := ⟪v, pa - z⟫ with hη_def
    have hη_pos : 0 < η := hact h1
    have hlim : Tendsto (fun n => ⟪v, y n - a n⟫) atTop (nhds (-η)) := by
      have hsub : Tendsto (fun n => y n - a n) atTop (nhds (z - pa)) := hy.sub ha
      have hinner : Tendsto (fun n => ⟪v, y n - a n⟫) atTop (nhds ⟪v, z - pa⟫) :=
        tendsto_const_nhds.inner hsub
      have : ⟪v, z - pa⟫ = -η := by
        rw [show z - pa = -(pa - z) by abel, inner_neg_right, ← hη_def]
      rwa [this] at hinner
    have hev : ∀ᶠ n in atTop, ⟪v, y n - a n⟫ < -(3 * η / 4) :=
      hlim.eventually (gt_mem_nhds (by linarith))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    obtain ⟨c, hc0, hc1⟩ := exists_rat_btwn (lt_min (show (0 : ℝ) < 1 by norm_num)
      (show (0 : ℝ) < η / 4 by positivity))
    refine ⟨c, N, hc0, hc1.trans_le (min_le_left _ _), fun n hn t ht w hw => ?_⟩
    have hc_lt1 : (c : ℝ) < 1 := hc1.trans_le (min_le_left _ _)
    have hc_ltη : (c : ℝ) < η / 4 := hc1.trans_le (min_le_right _ _)
    have ht_pos : 0 < t := ht.1
    have ht_lt : t < (c : ℝ) := ht.2
    let h : Plane := t⁻¹ • (w - (y n + t • v))
    have hh_norm : ‖h‖ < (c : ℝ) := by
      rw [Metric.mem_ball, dist_eq_norm] at hw
      simp only [h, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos)]
      calc t⁻¹ * ‖w - (y n + t • v)‖ < t⁻¹ * ((c : ℝ) * t) :=
            mul_lt_mul_of_pos_left hw (inv_pos.mpr ht_pos)
        _ = (c : ℝ) := by field_simp
    have hw_eq : w - a n = (y n - a n) + t • (v + h) := by
      simp only [h, smul_add, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
      abel
    have hya_n : ‖y n - a n‖ ≤ 1 := by simpa [dist_eq_norm] using hya n
    have hinner_vh : ⟪v + h, y n - a n⟫ < -(3 * η / 4) + (c : ℝ) := by
      rw [inner_add_left]
      have h1' : ⟪v, y n - a n⟫ < -(3 * η / 4) := hN n hn
      have h2' : ⟪h, y n - a n⟫ ≤ (c : ℝ) := by
        calc ⟪h, y n - a n⟫ ≤ ‖h‖ * ‖y n - a n‖ := real_inner_le_norm _ _
          _ ≤ (c : ℝ) * 1 := mul_le_mul hh_norm.le hya_n (norm_nonneg _) (by positivity)
          _ = (c : ℝ) := mul_one _
      linarith
    have hvh_norm : ‖v + h‖ ^ 2 < 4 := by
      have : ‖v + h‖ < 2 := by
        calc ‖v + h‖ ≤ ‖v‖ + ‖h‖ := norm_add_le _ _
          _ < 1 + (c : ℝ) := by rw [hv]; linarith
          _ < 2 := by linarith
      nlinarith [norm_nonneg (v + h)]
    have hsq_lt : ‖w - a n‖ ^ 2 < 1 := by
      rw [hw_eq, norm_add_sq_real, real_inner_smul_right,
        real_inner_comm (v + h) (y n - a n),
        norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, mul_pow]
      have hya_sq : ‖y n - a n‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (y n - a n)]
      have ht_sq : t ^ 2 * ‖v + h‖ ^ 2 < t * (4 * (c : ℝ)) := by
        have h1' : t * ‖v + h‖ ^ 2 < (c : ℝ) * 4 :=
          (mul_lt_mul_of_pos_left hvh_norm ht_pos).trans (by nlinarith)
        calc t ^ 2 * ‖v + h‖ ^ 2 = t * (t * ‖v + h‖ ^ 2) := by ring
          _ < t * ((c : ℝ) * 4) := mul_lt_mul_of_pos_left h1' ht_pos
          _ = t * (4 * (c : ℝ)) := by ring
      nlinarith
    rw [Metric.mem_ball, dist_eq_norm]
    nlinarith [norm_nonneg (w - a n)]
  · have hlt1 : ‖pa - z‖ < 1 := lt_of_le_of_ne hpa_le h1
    set σ := 1 - ‖pa - z‖ with hσ_def
    have hσ_pos : 0 < σ := by linarith
    have hlim : Tendsto (fun n => dist (y n) (a n)) atTop (nhds (dist z pa)) := hy.dist ha
    have hdist_eq : dist z pa = ‖pa - z‖ := by rw [dist_comm, dist_eq_norm]
    rw [hdist_eq] at hlim
    have hev : ∀ᶠ n in atTop, dist (y n) (a n) < 1 - σ / 2 :=
      hlim.eventually (gt_mem_nhds (by linarith))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    obtain ⟨c, hc0, hc1⟩ := exists_rat_btwn (lt_min (show (0 : ℝ) < 1 by norm_num)
      (show (0 : ℝ) < σ / 4 by positivity))
    refine ⟨c, N, hc0, hc1.trans_le (min_le_left _ _), fun n hn t ht w hw => ?_⟩
    have hc_lt1 : (c : ℝ) < 1 := hc1.trans_le (min_le_left _ _)
    have hc_ltσ : (c : ℝ) < σ / 4 := hc1.trans_le (min_le_right _ _)
    have hw_lt : dist w (y n + t • v) < (c : ℝ) * t := Metric.mem_ball.mp hw
    have hshift : dist (y n + t • v) (y n) = t := by
      simp [dist_eq_norm, norm_smul, abs_of_pos ht.1, hv]
    rw [Metric.mem_ball]
    calc dist w (a n)
        ≤ dist w (y n + t • v) + dist (y n + t • v) (y n) + dist (y n) (a n) := by
          linarith [dist_triangle w (y n + t • v) (a n),
            dist_triangle (y n + t • v) (y n) (a n)]
      _ < (c : ℝ) * t + t + (1 - σ / 2) := by linarith [hN n hn]
      _ < 1 := by nlinarith [ht.1, ht.2]

/-- Combined non-antipodal acute-angle cone lemma for two sequences of disks. -/
private lemma exists_cone_of_non_antipodal {z pa pb : Plane} {y a b : ℕ → Plane}
    (hy : Tendsto y atTop (nhds z))
    (ha : Tendsto a atTop (nhds pa))
    (hb : Tendsto b atTop (nhds pb))
    (hya : ∀ n, dist (y n) (a n) ≤ 1)
    (hyb : ∀ n, dist (y n) (b n) ≤ 1)
    (hnant : ¬ (‖pa - z‖ = 1 ∧ ‖pb - z‖ = 1 ∧ (pa - z) + (pb - z) = 0)) :
    ∃ (v : Plane) (c : ℚ) (N : ℕ),
      v ∈ denseUnitDirs ∧ (0 : ℝ) < (c : ℝ) ∧ (c : ℝ) < 1 ∧
      ∀ n ≥ N, ∀ t ∈ Set.Ioo (0 : ℝ) (c : ℝ),
        Metric.ball (y n + t • v) ((c : ℝ) * t) ⊆
          Metric.ball (a n) 1 ∩ Metric.ball (b n) 1 := by
  have hpa_le : ‖pa - z‖ ≤ 1 := by
    have : dist pa z ≤ 1 := le_of_tendsto (ha.dist hy) (Eventually.of_forall fun n => by
      rw [dist_comm]; exact hya n)
    rwa [dist_eq_norm] at this
  have hpb_le : ‖pb - z‖ ≤ 1 := by
    have : dist pb z ≤ 1 := le_of_tendsto (hb.dist hy) (Eventually.of_forall fun n => by
      rw [dist_comm]; exact hyb n)
    rwa [dist_eq_norm] at this
  obtain ⟨v, hv, hact_a, hact_b⟩ := exists_denseUnitDir_inner_pos hpa_le hpb_le hnant
  have hv_norm : ‖v‖ = 1 := denseUnitDirs_norm hv
  obtain ⟨ca, Na, hca0, hca1, hca⟩ :=
    exists_rat_cone_in_ball hv_norm hy ha hya hpa_le hact_a
  obtain ⟨cb, Nb, hcb0, hcb1, hcb⟩ :=
    exists_rat_cone_in_ball hv_norm hy hb hyb hpb_le hact_b
  let c : ℚ := min ca cb
  have hc0 : (0 : ℝ) < (c : ℝ) := by
    simp only [c, Rat.cast_min]; exact lt_min hca0 hcb0
  have hc1 : (c : ℝ) < 1 := by
    simp only [c, Rat.cast_min]; exact (min_le_left _ _).trans_lt hca1
  have hcle_a : (c : ℝ) ≤ (ca : ℝ) := by simp [c, Rat.cast_min]
  have hcle_b : (c : ℝ) ≤ (cb : ℝ) := by simp [c, Rat.cast_min]
  refine ⟨v, c, max Na Nb, hv, hc0, hc1, fun n hn t ht => ?_⟩
  have hta : t ∈ Set.Ioo (0 : ℝ) (ca : ℝ) := ⟨ht.1, ht.2.trans_le hcle_a⟩
  have htb : t ∈ Set.Ioo (0 : ℝ) (cb : ℝ) := ⟨ht.1, ht.2.trans_le hcle_b⟩
  intro w hw
  have hwa : w ∈ Metric.ball (y n + t • v) ((ca : ℝ) * t) := by
    rw [Metric.mem_ball] at hw ⊢
    exact hw.trans_le (mul_le_mul_of_nonneg_right hcle_a ht.1.le)
  have hwb : w ∈ Metric.ball (y n + t • v) ((cb : ℝ) * t) := by
    rw [Metric.mem_ball] at hw ⊢
    exact hw.trans_le (mul_le_mul_of_nonneg_right hcle_b ht.1.le)
  exact ⟨hca n ((le_max_left _ _).trans hn) t hta hwa,
         hcb n ((le_max_right _ _).trans hn) t htb hwb⟩

/-! ### 4. Antipodal / tangent-lens helper lemmas -/

/-- If two unit circles have center distance `d ∈ (0, 2]`, they have a common boundary point
and a sequence of points converging to it that lie strictly outside both closed unit disks. -/
private lemma exists_common_sphere_pt_and_outside {p₁ p₂ : Plane}
    (hd_pos : 0 < dist p₁ p₂) (hd_le : dist p₁ p₂ ≤ 2) :
    ∃ b : Plane, b ∈ Metric.sphere p₁ 1 ∧ b ∈ Metric.sphere p₂ 1 ∧
      ∀ m : ℕ, ∃ y : Plane, dist y b ≤ 1 / ((m : ℝ) + 1) ∧
        y ∉ Metric.closedBall p₁ 1 ∧ y ∉ Metric.closedBall p₂ 1 := by
  set d := dist p₁ p₂ with hd_def
  let e : Plane := d⁻¹ • (p₂ - p₁)
  have he_norm : ‖e‖ = 1 := by
    show ‖d⁻¹ • (p₂ - p₁)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos), ← dist_eq_norm,
      dist_comm p₂ p₁, ← hd_def, inv_mul_cancel₀ hd_pos.ne']
  let perp : Plane := WithLp.toLp 2 ![-(e 1), e 0]
  have hperp_norm : ‖perp‖ = 1 := by
    have hsq : ‖perp‖ ^ 2 = ‖e‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, perp, add_comm]
    rw [he_norm] at hsq
    nlinarith [norm_nonneg perp]
  have hperp_inner : ⟪e, perp⟫ = 0 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, perp]
    ring
  have hrad_nn : 0 ≤ 1 - (d / 2) ^ 2 := by nlinarith
  let b : Plane := p₁ + (d / 2) • e + Real.sqrt (1 - (d / 2) ^ 2) • perp
  have hbp1 : b - p₁ = (d / 2) • e + Real.sqrt (1 - (d / 2) ^ 2) • perp := by
    show (p₁ + (d / 2) • e + Real.sqrt (1 - (d / 2) ^ 2) • perp) - p₁ = _
    abel
  have hbp2 : b - p₂ = -(d / 2) • e + Real.sqrt (1 - (d / 2) ^ 2) • perp := by
    have hp21 : p₂ - p₁ = d • e := by simp [e, smul_smul, mul_inv_cancel₀ hd_pos.ne']
    have : b - p₂ = (b - p₁) - (p₂ - p₁) := by abel
    rw [this, hbp1, hp21]
    simp only [neg_smul]
    module
  have hdp_norm : ‖p₂ - p₁‖ = d := by rw [← dist_eq_norm, dist_comm]
  have hdp_perp : ⟪p₂ - p₁, perp⟫ = 0 := by
    have h1 : ⟪e, perp⟫ = 0 := hperp_inner
    simp only [e, real_inner_smul_left] at h1
    exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hd_pos.ne')
  have hperp_sq : ⟪perp, perp⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hperp_norm, one_pow]
  have h1_norm : ‖(d / 2) • e‖ = d / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < d / 2), he_norm, mul_one]
  have h2_norm : ‖Real.sqrt (1 - (d / 2) ^ 2) • perp‖ = Real.sqrt (1 - (d / 2) ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), hperp_norm, mul_one]
  have h1_dp : ‖(d / 2) • (d⁻¹ • (p₂ - p₁))‖ = d / 2 := by
    simpa [e] using h1_norm
  have hb1 : b ∈ Metric.sphere p₁ 1 := by
    rw [Metric.mem_sphere, dist_eq_norm]
    have hsq : ‖b - p₁‖ ^ 2 = 1 := by
      rw [hbp1, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
        show ⟪d⁻¹ • (p₂ - p₁), perp⟫ = 0 from hperp_inner,
        h1_dp, h2_norm, Real.sq_sqrt hrad_nn]
      ring
    nlinarith [norm_nonneg (b - p₁)]
  have hb2 : b ∈ Metric.sphere p₂ 1 := by
    rw [Metric.mem_sphere, dist_eq_norm]
    have hsq : ‖b - p₂‖ ^ 2 = 1 := by
      rw [hbp2, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
        hperp_inner,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity : 0 < d / 2),
        he_norm, mul_one, h2_norm, Real.sq_sqrt hrad_nn]
      ring
    nlinarith [norm_nonneg (b - p₂)]
  refine ⟨b, hb1, hb2, fun m => ?_⟩
  let s : ℝ := 1 / ((m : ℝ) + 1)
  have hs_pos : 0 < s := by positivity
  let y : Plane := b + s • perp
  refine ⟨y, ?_, ?_, ?_⟩
  · show dist (b + s • perp) b ≤ s
    simp [dist_eq_norm, norm_smul, abs_of_pos hs_pos, hperp_norm]
  · rw [Metric.mem_closedBall, dist_eq_norm, not_le]
    have hsq : ‖y - p₁‖ ^ 2 = 1 + 2 * s * Real.sqrt (1 - (d / 2) ^ 2) + s ^ 2 := by
      have : y - p₁ = (b - p₁) + s • perp := by simp [y]; abel
      have hnb : ‖b - p₁‖ = 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hb1
      have hbp_inner : ⟪b - p₁, perp⟫ = Real.sqrt (1 - (d / 2) ^ 2) := by
        rw [hbp1, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_left, hdp_perp, hperp_sq]
        ring
      rw [this, norm_add_sq_real, real_inner_smul_right, hnb, hbp_inner,
        norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, hperp_norm]
      ring
    have : 1 < ‖y - p₁‖ ^ 2 := by
      rw [hsq]; nlinarith [Real.sqrt_nonneg (1 - (d / 2) ^ 2)]
    nlinarith [norm_nonneg (y - p₁)]
  · rw [Metric.mem_closedBall, dist_eq_norm, not_le]
    have hsq : ‖y - p₂‖ ^ 2 = 1 + 2 * s * Real.sqrt (1 - (d / 2) ^ 2) + s ^ 2 := by
      have : y - p₂ = (b - p₂) + s • perp := by simp [y]; abel
      have hnb : ‖b - p₂‖ = 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hb2
      have hbp_inner : ⟪b - p₂, perp⟫ = Real.sqrt (1 - (d / 2) ^ 2) := by
        rw [hbp2, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_left, hdp_perp, hperp_sq]
        ring
      rw [this, norm_add_sq_real, real_inner_smul_right, hnb, hbp_inner,
        norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, hperp_norm]
      ring
    have : 1 < ‖y - p₂‖ ^ 2 := by
      rw [hsq]; nlinarith [Real.sqrt_nonneg (1 - (d / 2) ^ 2)]
    nlinarith [norm_nonneg (y - p₂)]

/-- Diameter bound for the intersection of two closed unit disks: every two points `x, b`
in `closedBall p₁ 1 ∩ closedBall p₂ 1` satisfy `dist x b ≤ √(4 - dist p₁ p₂ ^ 2)`. -/
private lemma dist_le_of_mem_lens {p₁ p₂ x b : Plane}
    (hx1 : x ∈ Metric.closedBall p₁ 1) (hx2 : x ∈ Metric.closedBall p₂ 1)
    (hb1 : b ∈ Metric.closedBall p₁ 1) (hb2 : b ∈ Metric.closedBall p₂ 1) :
    dist x b ≤ Real.sqrt (4 - dist p₁ p₂ ^ 2) := by
  let m : Plane := (1 / 2 : ℝ) • (p₁ + p₂)
  have hmid : ∀ w : Plane, w ∈ Metric.closedBall p₁ 1 → w ∈ Metric.closedBall p₂ 1 →
      ‖w - m‖ ^ 2 ≤ 1 - (dist p₁ p₂ / 2) ^ 2 := by
    intro w hw1 hw2
    have h1 : ‖w - p₁‖ ^ 2 ≤ 1 := by
      have : ‖w - p₁‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw1
      nlinarith [norm_nonneg (w - p₁)]
    have h2 : ‖w - p₂‖ ^ 2 ≤ 1 := by
      have : ‖w - p₂‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw2
      nlinarith [norm_nonneg (w - p₂)]
    have hpar := parallelogram_law_with_norm ℝ (w - p₁) (w - p₂)
    have hsum : (w - p₁) + (w - p₂) = (2 : ℝ) • (w - m) := by simp [m]; module
    have hdiff : (w - p₁) - (w - p₂) = p₂ - p₁ := by abel
    rw [hsum, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      ← dist_eq_norm w m, ← dist_eq_norm p₂ p₁, dist_comm p₂ p₁] at hpar
    have hwm : ‖w - m‖ = dist w m := (dist_eq_norm w m).symm
    rw [hwm]
    nlinarith
  have hx_m : ‖x - m‖ ≤ Real.sqrt (1 - (dist p₁ p₂ / 2) ^ 2) :=
    Real.le_sqrt_of_sq_le (hmid x hx1 hx2)
  have hb_m : ‖b - m‖ ≤ Real.sqrt (1 - (dist p₁ p₂ / 2) ^ 2) :=
    Real.le_sqrt_of_sq_le (hmid b hb1 hb2)
  calc dist x b ≤ dist x m + dist m b := dist_triangle x m b
    _ = ‖x - m‖ + ‖b - m‖ := by rw [dist_eq_norm, dist_comm m b, dist_eq_norm]
    _ ≤ 2 * Real.sqrt (1 - (dist p₁ p₂ / 2) ^ 2) := by linarith
    _ = Real.sqrt (4 - dist p₁ p₂ ^ 2) := by
      have : 4 - dist p₁ p₂ ^ 2 = 2 ^ 2 * (1 - (dist p₁ p₂ / 2) ^ 2) := by ring
      rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- Third-disk limit ball: given `b ∈ sphere p₁ 1 ∩ sphere p₂ 1` and a covering `hcov` of `ℝ²`,
there exists `q' ∈ closedBall b 1` such that `ball q' 1 ⊆ ⋃ k ∉ {i, j}, closedBall (p k) 1`. -/
private lemma exists_third_limit_ball {p : ℕ → Plane}
    (hcov : ∀ x : Plane, ∃ i : ℕ, x ∈ Metric.closedBall (p i) 1)
    {i j : ℕ} {b : Plane}
    (hpts : ∀ m : ℕ, ∃ y : Plane, dist y b ≤ 1 / ((m : ℝ) + 1) ∧
      y ∉ Metric.closedBall (p i) 1 ∧ y ∉ Metric.closedBall (p j) 1) :
    ∃ q' : Plane, dist q' b ≤ 1 ∧
      Metric.ball q' 1 ⊆ ⋃ k : ℕ, if k ≠ i ∧ k ≠ j then Metric.closedBall (p k) 1 else ∅ := by
  choose y hy_dist hy_ni hy_nj using hpts
  choose k hk_mem using fun m : ℕ => hcov (y m)
  have hk_ne : ∀ m : ℕ, k m ≠ i ∧ k m ≠ j := fun m =>
    ⟨fun h => hy_ni m (h ▸ hk_mem m), fun h => hy_nj m (h ▸ hk_mem m)⟩
  have hbdd : ∀ m : ℕ, p (k m) ∈ Metric.closedBall b 2 := by
    intro m
    rw [Metric.mem_closedBall]
    have h1 : dist (p (k m)) (y m) ≤ 1 := by
      rw [dist_comm]; exact Metric.mem_closedBall.mp (hk_mem m)
    have h2 : dist (y m) b ≤ 1 := (hy_dist m).trans (by
      rw [div_le_one (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
      linarith [Nat.cast_nonneg (α := ℝ) m])
    linarith [dist_triangle (p (k m)) (y m) b]
  obtain ⟨q', hq'_mem, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall b 2).tendsto_subseq hbdd
  have hqb : dist q' b ≤ 1 := by
    have hy_lim : Tendsto (fun n => y (φ n)) atTop (nhds b) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun n hn => (hy_dist (φ n)).trans_lt ?_⟩
      have hge : (N : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hn.trans (hφ_mono.id_le n)
      calc 1 / ((φ n : ℝ) + 1) < 1 / (N : ℝ) := by
            apply one_div_lt_one_div_of_lt
            · exact (one_div_pos.mpr hε).trans hN
            · linarith
        _ < ε := by
            rw [div_lt_iff₀ ((one_div_pos.mpr hε).trans hN)]
            have := (div_lt_iff₀ hε).mp hN
            linarith
    have hle : ∀ n, dist (p (k (φ n))) (y (φ n)) ≤ 1 := fun n => by
      rw [dist_comm]; exact Metric.mem_closedBall.mp (hk_mem (φ n))
    exact le_of_tendsto (hφ_lim.dist hy_lim) (Eventually.of_forall hle)
  refine ⟨q', hqb, fun w hw => ?_⟩
  rw [Metric.mem_ball] at hw
  set ε := 1 - dist w q'
  have hε_pos : 0 < ε := by linarith
  obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp hφ_lim ε hε_pos)
  refine Set.mem_iUnion.mpr ⟨k (φ n), ?_⟩
  rw [ite_eq_left (hk_ne (φ n)), Metric.mem_closedBall]
  have hdist : dist (p (k (φ n))) q' < ε := hn n le_rfl
  linarith [dist_triangle w q' (p (k (φ n))), dist_comm q' (p (k (φ n)))]

/-! ### 5. Main sequential reduction lemma (Lemma 5.2) -/

/-- Helper: `k ↦ N + k` tends to `atTop` on `ℕ`. -/
private lemma tendsto_add_left_atTop (N : ℕ) : Tendsto (fun k : ℕ => N + k) atTop atTop :=
  tendsto_atTop_atTop.mpr fun M => ⟨M, fun _ hn => by omega⟩

/-- **Sequential reduction**: for any sequence `x_n ∈ twiceRegion p` converging to `z ∈ ℝ²`,
there exist a subsequence `x ∘ φ`, a direction `v ∈ denseUnitDirs`, a rational `c ∈ (0, 1)`,
and an approximating sequence `y_k ∈ coneClass p v c` such that `y_k → z` and
`|truncU p T A (y_k) - truncU p T A (x (φ k))| → 0`. -/
theorem exists_coneClass_subseq {p : ℕ → Plane}
    (hcov : ∀ x : Plane, ∃ i : ℕ, x ∈ Metric.closedBall (p i) 1)
    {T : ℝ} (hT : 0 ≤ T) {A z : Plane} {x : ℕ → Plane}
    (hx : ∀ n, twice p (x n))
    (hxz : Tendsto x atTop (nhds z)) :
    ∃ (φ : ℕ → ℕ) (v : Plane) (c : ℚ) (y : ℕ → Plane),
      StrictMono φ ∧
      v ∈ denseUnitDirs ∧
      (0 : ℝ) < (c : ℝ) ∧ (c : ℝ) < 1 ∧
      (∀ k, y k ∈ coneClass p v (c : ℝ)) ∧
      Tendsto y atTop (nhds z) ∧
      Tendsto (fun k => |truncU p T A (y k) - truncU p T A (x (φ k))|) atTop (nhds 0) := by
  have hx' := hx
  choose idx₁ idx₂ hne hmem₁ hmem₂ using hx
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hxz 1 one_pos
  have hbdd₁ : ∀ m : ℕ, p (idx₁ (N₀ + m)) ∈ Metric.closedBall z 2 := by
    intro m
    rw [Metric.mem_closedBall]
    have h1 : dist (p (idx₁ (N₀ + m))) (x (N₀ + m)) ≤ 1 := by
      rw [dist_comm]; exact Metric.mem_closedBall.mp (hmem₁ (N₀ + m))
    have h2 : dist (x (N₀ + m)) z < 1 := hN₀ (N₀ + m) (Nat.le_add_right _ _)
    linarith [dist_triangle (p (idx₁ (N₀ + m))) (x (N₀ + m)) z]
  obtain ⟨pa, _, φ₁, hφ₁_mono, hφ₁_lim⟩ :=
    (isCompact_closedBall z 2).tendsto_subseq hbdd₁
  have hbdd₂ : ∀ m : ℕ, p (idx₂ (N₀ + φ₁ m)) ∈ Metric.closedBall z 2 := by
    intro m
    rw [Metric.mem_closedBall]
    have h1 : dist (p (idx₂ (N₀ + φ₁ m))) (x (N₀ + φ₁ m)) ≤ 1 := by
      rw [dist_comm]; exact Metric.mem_closedBall.mp (hmem₂ (N₀ + φ₁ m))
    have h2 : dist (x (N₀ + φ₁ m)) z < 1 := hN₀ (N₀ + φ₁ m) (Nat.le_add_right _ _)
    linarith [dist_triangle (p (idx₂ (N₀ + φ₁ m))) (x (N₀ + φ₁ m)) z]
  obtain ⟨pb, _, φ₂, hφ₂_mono, hφ₂_lim⟩ :=
    (isCompact_closedBall z 2).tendsto_subseq hbdd₂
  let ψ : ℕ → ℕ := fun n => N₀ + φ₁ (φ₂ n)
  have hψ_mono : StrictMono ψ := fun a b hab =>
    Nat.add_lt_add_left (hφ₁_mono (hφ₂_mono hab)) N₀
  have hψ_x : Tendsto (fun n => x (ψ n)) atTop (nhds z) :=
    hxz.comp hψ_mono.tendsto_atTop
  have hψ_a : Tendsto (fun n => p (idx₁ (ψ n))) atTop (nhds pa) :=
    hφ₁_lim.comp hφ₂_mono.tendsto_atTop
  have hψ_b : Tendsto (fun n => p (idx₂ (ψ n))) atTop (nhds pb) := hφ₂_lim
  have hxa : ∀ n, dist (x (ψ n)) (p (idx₁ (ψ n))) ≤ 1 :=
    fun n => Metric.mem_closedBall.mp (hmem₁ (ψ n))
  have hxb : ∀ n, dist (x (ψ n)) (p (idx₂ (ψ n))) ≤ 1 :=
    fun n => Metric.mem_closedBall.mp (hmem₂ (ψ n))
  -- Case split: non-antipodal vs antipodal
  by_cases hnant : ¬ (‖pa - z‖ = 1 ∧ ‖pb - z‖ = 1 ∧ (pa - z) + (pb - z) = 0)
  · obtain ⟨v, c, N, hv, hc0, hc1, hcone⟩ :=
      exists_cone_of_non_antipodal hψ_x hψ_a hψ_b hxa hxb hnant
    let φ : ℕ → ℕ := fun k => ψ (N + k)
    refine ⟨φ, v, c, fun k => x (φ k),
      fun a b hab => hψ_mono (Nat.add_lt_add_left hab N),
      hv, hc0, hc1, ?_,
      hψ_x.comp (tendsto_add_left_atTop N),
      by simp⟩
    intro k
    refine ⟨hx' (φ k), fun t ht w hw => ?_⟩
    have hmem := hcone (N + k) (Nat.le_add_right N k) t ht hw
    exact ⟨idx₁ (φ k), idx₂ (φ k), hne (φ k),
      Metric.ball_subset_closedBall hmem.1,
      Metric.ball_subset_closedBall hmem.2⟩
  · -- Antipodal case: pa - z and pb - z are opposite unit vectors
    push Not at hnant
    obtain ⟨hpa_norm, hpb_norm, hsum⟩ := hnant
    have hdist_papb : dist pa pb = 2 := by
      rw [dist_eq_norm]
      have : pa - pb = (2 : ℝ) • (pa - z) := by
        have hpb_eq : pb - z = -(pa - z) := eq_neg_of_add_eq_zero_right hsum
        have : pa - pb = (pa - z) - (pb - z) := by abel
        rw [this, hpb_eq]; module
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        hpa_norm, mul_one]
    have hd_lim : Tendsto (fun n => dist (p (idx₁ (ψ n))) (p (idx₂ (ψ n)))) atTop (nhds 2) := by
      rw [← hdist_papb]; exact hψ_a.dist hψ_b
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hd_lim.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) < 2)))
    have hd_pos : ∀ m : ℕ, 0 < dist (p (idx₁ (ψ (N₁ + m)))) (p (idx₂ (ψ (N₁ + m)))) :=
      fun m => (by norm_num : (0 : ℝ) < 1).trans (hN₁ (N₁ + m) (Nat.le_add_right _ _))
    have hd_le : ∀ m : ℕ, dist (p (idx₁ (ψ (N₁ + m)))) (p (idx₂ (ψ (N₁ + m)))) ≤ 2 :=
      fun m => (dist_triangle _ (x (ψ (N₁ + m))) _).trans (by
        have h1 : dist (p (idx₁ (ψ (N₁ + m)))) (x (ψ (N₁ + m))) ≤ 1 := by
          rw [dist_comm]; exact hxa (N₁ + m)
        have h2 : dist (x (ψ (N₁ + m))) (p (idx₂ (ψ (N₁ + m)))) ≤ 1 := hxb (N₁ + m)
        linarith)
    -- Choose common sphere point b_m and third-disk limit center q'_m
    have hex : ∀ m : ℕ, ∃ b q' : Plane,
        b ∈ Metric.sphere (p (idx₁ (ψ (N₁ + m)))) 1 ∧
        b ∈ Metric.sphere (p (idx₂ (ψ (N₁ + m)))) 1 ∧
        dist q' b ≤ 1 ∧
        Metric.ball q' 1 ⊆
          ⋃ k : ℕ, if k ≠ idx₁ (ψ (N₁ + m)) ∧ k ≠ idx₂ (ψ (N₁ + m))
            then Metric.closedBall (p k) 1 else ∅ := by
      intro m
      obtain ⟨b, hb1, hb2, hpts⟩ :=
        exists_common_sphere_pt_and_outside (hd_pos m) (hd_le m)
      obtain ⟨q', hqb, hball⟩ := exists_third_limit_ball hcov hpts
      exact ⟨b, q', hb1, hb2, hqb, hball⟩
    choose b q' hb1 hb2 hqb hqball using hex
    have hbx_le : ∀ m : ℕ,
        dist (x (ψ (N₁ + m))) (b m) ≤
          Real.sqrt (4 - dist (p (idx₁ (ψ (N₁ + m)))) (p (idx₂ (ψ (N₁ + m)))) ^ 2) :=
      fun m => dist_le_of_mem_lens (hmem₁ (ψ (N₁ + m))) (hmem₂ (ψ (N₁ + m)))
        (Metric.sphere_subset_closedBall (hb1 m)) (Metric.sphere_subset_closedBall (hb2 m))
    have hrad_lim : Tendsto (fun m =>
        Real.sqrt (4 - dist (p (idx₁ (ψ (N₁ + m)))) (p (idx₂ (ψ (N₁ + m)))) ^ 2))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun m => dist (p (idx₁ (ψ (N₁ + m)))) (p (idx₂ (ψ (N₁ + m)))))
          atTop (nhds 2) := hd_lim.comp (tendsto_add_left_atTop N₁)
      have h2 : Tendsto (fun m => Real.sqrt (4 - dist (p (idx₁ (ψ (N₁ + m)))) (p (idx₂ (ψ (N₁ + m)))) ^ 2))
          atTop (nhds (Real.sqrt (4 - 2 ^ 2))) := (tendsto_const_nhds.sub (h1.pow 2)).sqrt
      rwa [show (4 : ℝ) - 2 ^ 2 = 0 by norm_num, Real.sqrt_zero] at h2
    have hbx_lim : Tendsto (fun m => dist (x (ψ (N₁ + m))) (b m)) atTop (nhds 0) :=
      squeeze_zero (fun _ => dist_nonneg) hbx_le hrad_lim
    have hb_lim : Tendsto b atTop (nhds z) := by
      rw [Metric.tendsto_atTop] at hbx_lim ⊢
      intro ε hε
      have hxN₁ : Tendsto (fun m => x (ψ (N₁ + m))) atTop (nhds z) :=
        hψ_x.comp (tendsto_add_left_atTop N₁)
      obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp hxN₁ (ε / 2) (by positivity)
      obtain ⟨M₂, hM₂⟩ := hbx_lim (ε / 2) (by positivity)
      refine ⟨max M₁ M₂, fun m hm => ?_⟩
      have h1 : dist (x (ψ (N₁ + m))) z < ε / 2 := hM₁ m ((le_max_left _ _).trans hm)
      have h2 : dist (x (ψ (N₁ + m))) (b m) < ε / 2 := by
        simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hM₂ m ((le_max_right _ _).trans hm)
      linarith [dist_triangle (b m) (x (ψ (N₁ + m))) z, dist_comm (b m) (x (ψ (N₁ + m)))]
    -- Extract convergent subsequence of q'_m
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hb_lim 1 one_pos
    have hq_bdd : ∀ m : ℕ, q' (M₀ + m) ∈ Metric.closedBall z 2 := by
      intro m
      rw [Metric.mem_closedBall]
      have h1 : dist (q' (M₀ + m)) (b (M₀ + m)) ≤ 1 := hqb (M₀ + m)
      have h2 : dist (b (M₀ + m)) z < 1 := hM₀ (M₀ + m) (Nat.le_add_right _ _)
      linarith [dist_triangle (q' (M₀ + m)) (b (M₀ + m)) z]
    obtain ⟨pq, _, χ, hχ_mono, hχ_lim⟩ :=
      (isCompact_closedBall z 2).tendsto_subseq hq_bdd
    let ρ : ℕ → ℕ := fun k => M₀ + χ k
    have hρ_mono : StrictMono ρ := fun a b hab => Nat.add_lt_add_left (hχ_mono hab) M₀
    have hρ_b : Tendsto (fun k => b (ρ k)) atTop (nhds z) := hb_lim.comp hρ_mono.tendsto_atTop
    have hρ_q : Tendsto (fun k => q' (ρ k)) atTop (nhds pq) := hχ_lim
    have hρ_bq : ∀ k, dist (b (ρ k)) (q' (ρ k)) ≤ 1 := fun k => by
      rw [dist_comm]; exact hqb (ρ k)
    have hρ_u : Tendsto (fun k => |truncU p T A (b (ρ k)) - truncU p T A (x (ψ (N₁ + ρ k)))|)
        atTop (nhds 0) := by
      refine squeeze_zero (fun _ => abs_nonneg _) (fun k => ?_)
        (hbx_lim.comp hρ_mono.tendsto_atTop)
      have hseg : segment ℝ (b (ρ k)) (x (ψ (N₁ + ρ k))) ⊆ twiceRegion p := by
        have hconv := (convex_closedBall (p (idx₁ (ψ (N₁ + ρ k)))) 1).inter
          (convex_closedBall (p (idx₂ (ψ (N₁ + ρ k)))) 1)
        exact (hconv.segment_subset
          ⟨Metric.sphere_subset_closedBall (hb1 (ρ k)),
           Metric.sphere_subset_closedBall (hb2 (ρ k))⟩
          ⟨hmem₁ (ψ (N₁ + ρ k)), hmem₂ (ψ (N₁ + ρ k))⟩).trans fun w hw =>
            ⟨idx₁ (ψ (N₁ + ρ k)), idx₂ (ψ (N₁ + ρ k)), hne (ψ (N₁ + ρ k)), hw.1, hw.2⟩
      exact (abs_truncU_sub_le_dist_of_segment hT hseg).trans_eq (dist_comm _ _)
    have haddρ : Tendsto (fun k => N₁ + ρ k) atTop atTop :=
      (tendsto_add_left_atTop N₁).comp hρ_mono.tendsto_atTop
    -- pq - z cannot be antipodal to both pa - z and pb - z
    by_cases hanti : ‖pa - z‖ = 1 ∧ ‖pq - z‖ = 1 ∧ (pa - z) + (pq - z) = 0
    · -- Then pq - z = pb - z, so NOT antipodal to pb - z
      have hnant2 : ¬ (‖pb - z‖ = 1 ∧ ‖pq - z‖ = 1 ∧ (pb - z) + (pq - z) = 0) := by
        rintro ⟨_, _, hsum2⟩
        have h1 : pq - z = -(pa - z) := eq_neg_of_add_eq_zero_right hanti.2.2
        have h2 : pb - z = -(pa - z) := eq_neg_of_add_eq_zero_right hsum
        rw [h1, h2] at hsum2
        have : (2 : ℝ) • (pa - z) = 0 := by
          have : (-(pa - z)) + (-(pa - z)) = -((2 : ℝ) • (pa - z)) := by module
          rw [this] at hsum2
          exact neg_eq_zero.mp hsum2
        have hzero : pa - z = 0 := (smul_eq_zero.mp this).resolve_left (by norm_num)
        simp [hzero] at hpa_norm
      have hρ_p2 : Tendsto (fun k => p (idx₂ (ψ (N₁ + ρ k)))) atTop (nhds pb) :=
        hψ_b.comp haddρ
      have hρ_bp2 : ∀ k, dist (b (ρ k)) (p (idx₂ (ψ (N₁ + ρ k)))) ≤ 1 := fun k =>
        Metric.mem_closedBall.mp (Metric.sphere_subset_closedBall (hb2 (ρ k)))
      obtain ⟨v, c, N, hv, hc0, hc1, hcone⟩ :=
        exists_cone_of_non_antipodal hρ_b hρ_p2 hρ_q hρ_bp2 hρ_bq hnant2
      let φ : ℕ → ℕ := fun k => ψ (N₁ + ρ (N + k))
      refine ⟨φ, v, c, fun k => b (ρ (N + k)),
        fun a b hab => hψ_mono (Nat.add_lt_add_left (hρ_mono (Nat.add_lt_add_left hab N)) N₁),
        hv, hc0, hc1, ?_,
        hρ_b.comp (tendsto_add_left_atTop N),
        hρ_u.comp (tendsto_add_left_atTop N)⟩
      intro k
      have hb_tw : twice p (b (ρ (N + k))) :=
        ⟨idx₁ (φ k), idx₂ (φ k), hne (φ k),
          Metric.sphere_subset_closedBall (hb1 (ρ (N + k))),
          Metric.sphere_subset_closedBall (hb2 (ρ (N + k)))⟩
      refine ⟨hb_tw, fun t ht w hw => ?_⟩
      have hmem := hcone (N + k) (Nat.le_add_right N k) t ht hw
      have h3 := hqball (ρ (N + k)) hmem.2
      rcases Set.mem_iUnion.mp h3 with ⟨j, hj⟩
      by_cases hcond : j ≠ idx₁ (φ k) ∧ j ≠ idx₂ (φ k)
      · rw [ite_eq_left hcond] at hj
        exact ⟨idx₂ (φ k), j, hcond.2.symm, Metric.ball_subset_closedBall hmem.1, hj⟩
      · rw [ite_eq_right hcond] at hj; exact hj.elim
    · -- pq - z is NOT antipodal to pa - z
      have hρ_p1 : Tendsto (fun k => p (idx₁ (ψ (N₁ + ρ k)))) atTop (nhds pa) :=
        hψ_a.comp haddρ
      have hρ_bp1 : ∀ k, dist (b (ρ k)) (p (idx₁ (ψ (N₁ + ρ k)))) ≤ 1 := fun k =>
        Metric.mem_closedBall.mp (Metric.sphere_subset_closedBall (hb1 (ρ k)))
      obtain ⟨v, c, N, hv, hc0, hc1, hcone⟩ :=
        exists_cone_of_non_antipodal hρ_b hρ_p1 hρ_q hρ_bp1 hρ_bq hanti
      let φ : ℕ → ℕ := fun k => ψ (N₁ + ρ (N + k))
      refine ⟨φ, v, c, fun k => b (ρ (N + k)),
        fun a b hab => hψ_mono (Nat.add_lt_add_left (hρ_mono (Nat.add_lt_add_left hab N)) N₁),
        hv, hc0, hc1, ?_,
        hρ_b.comp (tendsto_add_left_atTop N),
        hρ_u.comp (tendsto_add_left_atTop N)⟩
      intro k
      have hb_tw : twice p (b (ρ (N + k))) :=
        ⟨idx₁ (φ k), idx₂ (φ k), hne (φ k),
          Metric.sphere_subset_closedBall (hb1 (ρ (N + k))),
          Metric.sphere_subset_closedBall (hb2 (ρ (N + k)))⟩
      refine ⟨hb_tw, fun t ht w hw => ?_⟩
      have hmem := hcone (N + k) (Nat.le_add_right N k) t ht hw
      have h3 := hqball (ρ (N + k)) hmem.2
      rcases Set.mem_iUnion.mp h3 with ⟨j, hj⟩
      by_cases hcond : j ≠ idx₁ (φ k) ∧ j ≠ idx₂ (φ k)
      · rw [ite_eq_left hcond] at hj
        exact ⟨idx₁ (φ k), j, hcond.1.symm, Metric.ball_subset_closedBall hmem.1, hj⟩
      · rw [ite_eq_right hcond] at hj; exact hj.elim

/-! ### 6. Relative continuity of `truncU` on `twiceRegion p` -/

/-- A point `z ∈ twiceRegion p` that is a limit of points in `coneClass p v c` belongs to
`coneClass p v c`. -/
private lemma mem_coneClass_of_tendsto {p : ℕ → Plane} {v : Plane} {c : ℝ} {z : Plane}
    {y : ℕ → Plane} (hz : twice p z)
    (hy : ∀ k, y k ∈ coneClass p v c)
    (hlim : Tendsto y atTop (nhds z)) :
    z ∈ coneClass p v c := by
  refine ⟨hz, fun t ht w hw => ?_⟩
  rw [Metric.mem_ball] at hw
  set ε := c * t - dist w (z + t • v)
  have hε_pos : 0 < ε := by linarith
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hlim ε hε_pos
  have hdist : dist (y k) z < ε := hk k le_rfl
  apply (hy k).2 t ht
  rw [Metric.mem_ball]
  have hshift : dist (z + t • v) (y k + t • v) = dist z (y k) := by
    simp [dist_eq_norm]
  linarith [dist_triangle w (z + t • v) (y k + t • v), dist_comm z (y k)]

/-- Relative continuity of `truncU p T A` on `twiceRegion p` for arbitrary countable closed
unit-disk coverings (without assuming `twiceRegion p` is closed). -/
theorem continuousOn_truncU_twiceRegion {p : ℕ → Plane}
    (hcov : ∀ x : Plane, ∃ i : ℕ, x ∈ Metric.closedBall (p i) 1)
    {T : ℝ} (hT : 0 ≤ T) (A : Plane) :
    ContinuousOn (truncU p T A) (twiceRegion p) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_seqContinuous.mpr fun x z hxz => ?_
  have hlim : Tendsto (fun n => (x n : Plane)) atTop (nhds (z : Plane)) :=
    continuous_subtype_val.tendsto z |>.comp hxz
  refine tendsto_of_subseq_tendsto fun ψ hψ => ?_
  obtain ⟨φ, v, c, y, hφ_mono, hv, hc0, hc1, hy_mem, hy_lim, hdiff_lim⟩ :=
    exists_coneClass_subseq hcov hT (fun n => (x (ψ n)).2) (hlim.comp hψ)
  have hz_mem : (z : Plane) ∈ coneClass p v (c : ℝ) :=
    mem_coneClass_of_tendsto z.2 hy_mem hy_lim
  have hlip := lipschitzOn_truncU_coneClass (p := p) (A := A) hT
    (denseUnitDirs_norm hv) hc0 hc1
  have huy_lim : Tendsto (fun k => truncU p T A (y k)) atTop (nhds (truncU p T A z)) :=
    (hlip.continuousOn.continuousWithinAt hz_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within y hy_lim
        (Eventually.of_forall hy_mem))
  refine ⟨φ, ?_⟩
  rw [Metric.tendsto_atTop] at huy_lim hdiff_lim ⊢
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := huy_lim (ε / 2) (by positivity)
  obtain ⟨K₂, hK₂⟩ := hdiff_lim (ε / 2) (by positivity)
  refine ⟨max K₁ K₂, fun k hk => ?_⟩
  have h1 : |truncU p T A (y k) - truncU p T A z| < ε / 2 := by
    simpa [Real.dist_eq] using hK₁ k ((le_max_left _ _).trans hk)
  have h2 : |truncU p T A (y k) - truncU p T A (x (ψ (φ k)))| < ε / 2 := by
    simpa [Real.dist_eq, abs_abs] using hK₂ k ((le_max_right _ _).trans hk)
  rw [Real.dist_eq]
  change |truncU p T A (x (ψ (φ k))) - truncU p T A z| < ε
  have htri := abs_sub_le (truncU p T A (x (ψ (φ k)))) (truncU p T A (y k)) (truncU p T A z)
  rw [abs_sub_comm (truncU p T A (x (ψ (φ k)))) (truncU p T A (y k))] at htri
  linarith

/-! ### 7. 1D Lebesgue Lipschitz image bound, cluster values, and Borel slicing -/

/-- A `K`-Lipschitz map `g : ℝ → ℝ` scales 1D Lebesgue outer measure by at most `K`. -/
private lemma volume_image_le_of_lipschitzWith {g : ℝ → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) (s : Set ℝ) :
    volume (g '' s) ≤ K * volume s := by
  by_cases hK0 : K = 0
  · subst hK0
    by_cases hs : s.Nonempty
    · obtain ⟨x₀, _⟩ := hs
      have hsub : g '' s ⊆ {g x₀} := by
        rintro _ ⟨x, _, rfl⟩
        have h := hg.dist_le_mul x x₀
        simp only [NNReal.coe_zero, zero_mul, dist_le_zero] at h
        exact Set.mem_singleton_iff.mpr h
      calc volume (g '' s) ≤ volume ({g x₀} : Set ℝ) := measure_mono hsub
        _ = 0 := Real.volume_singleton
        _ ≤ _ := zero_le
    · rw [Set.not_nonempty_iff_eq_empty.mp hs, Set.image_empty, measure_empty]
      exact zero_le
  have hK_pos : (0 : ℝ≥0∞) < K := by exact_mod_cast pos_iff_ne_zero.mpr hK0
  by_cases htop : volume s = ⊤
  · rw [htop, ENNReal.mul_top hK_pos.ne']
    exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hεK_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε : ℝ) / K :=
    ENNReal.div_pos (ENNReal.ofReal_pos.mpr hε).ne' ENNReal.coe_ne_top
  obtain ⟨U, hsU, hU_open, hU_lt⟩ :=
    Set.exists_isOpen_lt_of_lt s (volume s + ENNReal.ofReal (ε : ℝ) / K)
      (ENNReal.lt_add_right htop hεK_pos.ne')
  have hU_ne_top : volume U ≠ ⊤ :=
    ne_top_of_lt (hU_lt.trans_le (by
      exact le_of_lt (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr htop,
        ENNReal.div_lt_top ENNReal.ofReal_ne_top hK_pos.ne'⟩)))
  -- Connected components of U form a countable pairwise-disjoint family of bounded open intervals
  let comps : Set (Set ℝ) := (fun x => connectedComponentIn U x) '' U
  have hC_open : ∀ C ∈ comps, IsOpen C := by
    rintro _ ⟨x, _, rfl⟩; exact hU_open.connectedComponentIn
  have hC_ne : ∀ C ∈ comps, C.Nonempty := by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨x, mem_connectedComponentIn hx⟩
  have hC_sub : ∀ C ∈ comps, C ⊆ U := by
    rintro _ ⟨x, _, rfl⟩; exact connectedComponentIn_subset U x
  have hC_disj : comps.PairwiseDisjoint id := by
    rintro C₁ ⟨x₁, hx₁, rfl⟩ C₂ ⟨x₂, hx₂, rfl⟩ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy₁ hy₂
    apply hne
    dsimp only at hy₁ hy₂ ⊢
    rw [connectedComponentIn_eq hy₁, connectedComponentIn_eq hy₂]
  have hC_count : comps.Countable := by
    have hex : ∀ C : comps, ∃ q : ℚ, (q : ℝ) ∈ C.1 := fun C => by
      obtain ⟨x, hx⟩ := hC_ne C.1 C.2
      obtain ⟨r, hr_pos, hr⟩ := Metric.isOpen_iff.mp (hC_open C.1 C.2) x hx
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x - r < x + r by linarith)
      exact ⟨q, hr (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)⟩
    choose q hq using hex
    have hinj : Function.Injective q := by
      intro C₁ C₂ hqq
      apply Subtype.ext
      by_contra hne
      have hdisj := hC_disj C₁.2 C₂.2 hne
      exact Set.disjoint_left.mp hdisj (hq C₁) (hqq ▸ hq C₂)
    exact Function.Injective.countable hinj
  have hC_img_le : ∀ C ∈ comps, volume (g '' C) ≤ K * volume C := by
    rintro C ⟨x, hx, rfl⟩
    let C' := connectedComponentIn U x
    have hpre : IsPreconnected C' := isPreconnected_connectedComponentIn
    have hopen' : IsOpen C' := hU_open.connectedComponentIn
    have hne' : C'.Nonempty := ⟨x, mem_connectedComponentIn hx⟩
    have hvol_fin : volume C' ≠ ⊤ :=
      ne_top_of_le_ne_top hU_ne_top (measure_mono (connectedComponentIn_subset U x))
    have hbdd_hi : BddAbove C' := by
      by_contra hunb
      have hIoi : Set.Ioi x ⊆ C' := by
        intro y hy
        obtain ⟨z, hz, hzy⟩ := not_bddAbove_iff.mp hunb y
        exact hpre.ordConnected.out (mem_connectedComponentIn hx) hz ⟨hy.le, hzy.le⟩
      have : volume C' = ⊤ := eq_top_iff.mpr (by
        calc ⊤ = volume (Set.Ioi x) := Real.volume_Ioi.symm
          _ ≤ volume C' := measure_mono hIoi)
      exact hvol_fin this
    have hbdd_lo : BddBelow C' := by
      by_contra hunb
      have hIio : Set.Iio x ⊆ C' := by
        intro y hy
        obtain ⟨z, hz, hzy⟩ := not_bddBelow_iff.mp hunb y
        exact hpre.ordConnected.out hz (mem_connectedComponentIn hx) ⟨hzy.le, hy.le⟩
      have : volume C' = ⊤ := eq_top_iff.mpr (by
        calc ⊤ = volume (Set.Iio x) := Real.volume_Iio.symm
          _ ≤ volume C' := measure_mono hIio)
      exact hvol_fin this
    set a := sInf C'
    set b := sSup C'
    have hC'_sub : C' ⊆ Set.Icc a b := fun y hy => ⟨csInf_le hbdd_lo hy, le_csSup hbdd_hi hy⟩
    have hIoo_sub : Set.Ioo a b ⊆ C' := by
      intro y hy
      obtain ⟨y₁, hy₁, h1⟩ := exists_lt_of_csInf_lt hne' hy.1
      obtain ⟨y₂, hy₂, h2⟩ := exists_lt_of_lt_csSup hne' hy.2
      exact hpre.ordConnected.out hy₁ hy₂ ⟨h1.le, h2.le⟩
    have hvol_C' : volume C' = ENNReal.ofReal (b - a) := by
      refine le_antisymm ?_ ?_
      · calc volume C' ≤ volume (Set.Icc a b) := measure_mono hC'_sub
          _ = ENNReal.ofReal (b - a) := Real.volume_Icc
      · calc ENNReal.ofReal (b - a) = volume (Set.Ioo a b) := Real.volume_Ioo.symm
          _ ≤ volume C' := measure_mono hIoo_sub
    have hg_bdd_lo : BddBelow (g '' C') :=
      ⟨g x - K * (b - a), by
        rintro _ ⟨y, hy, rfl⟩
        have hd : |g y - g x| ≤ K * |y - x| := by simpa [Real.dist_eq] using hg.dist_le_mul y x
        have hyx : |y - x| ≤ b - a := by
          have ha1 := (hC'_sub hy).1; have hb1 := (hC'_sub hy).2
          have ha2 := (hC'_sub (mem_connectedComponentIn hx)).1
          have hb2 := (hC'_sub (mem_connectedComponentIn hx)).2
          exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
        have := (abs_sub_le_iff.mp (hd.trans (mul_le_mul_of_nonneg_left hyx K.coe_nonneg))).2
        linarith⟩
    have hg_bdd_hi : BddAbove (g '' C') :=
      ⟨g x + K * (b - a), by
        rintro _ ⟨y, hy, rfl⟩
        have hd : |g y - g x| ≤ K * |y - x| := by simpa [Real.dist_eq] using hg.dist_le_mul y x
        have hyx : |y - x| ≤ b - a := by
          have ha1 := (hC'_sub hy).1; have hb1 := (hC'_sub hy).2
          have ha2 := (hC'_sub (mem_connectedComponentIn hx)).1
          have hb2 := (hC'_sub (mem_connectedComponentIn hx)).2
          exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
        have := (abs_sub_le_iff.mp (hd.trans (mul_le_mul_of_nonneg_left hyx K.coe_nonneg))).1
        linarith⟩
    have hg_diff : sSup (g '' C') - sInf (g '' C') ≤ K * (b - a) := by
      have hsup : sSup (g '' C') ≤ sInf (g '' C') + K * (b - a) := by
        refine csSup_le (hne'.image g) ?_
        rintro _ ⟨y, hy, rfl⟩
        have hinf : g y - K * (b - a) ≤ sInf (g '' C') := by
          refine le_csInf (hne'.image g) ?_
          rintro _ ⟨z, hz, rfl⟩
          have hd : |g y - g z| ≤ K * |y - z| := by
            simpa [Real.dist_eq] using hg.dist_le_mul y z
          have hyz : |y - z| ≤ b - a :=
            abs_sub_le_iff.mpr ⟨by linarith [(hC'_sub hy).2, (hC'_sub hz).1],
                                by linarith [(hC'_sub hz).2, (hC'_sub hy).1]⟩
          have := (abs_sub_le_iff.mp (hd.trans (mul_le_mul_of_nonneg_left hyz K.coe_nonneg))).1
          linarith
        linarith
      linarith
    have hg_sub : g '' C' ⊆ Set.Icc (sInf (g '' C')) (sSup (g '' C')) :=
      fun _ hy => ⟨csInf_le hg_bdd_lo hy, le_csSup hg_bdd_hi hy⟩
    calc volume (g '' C')
        ≤ volume (Set.Icc (sInf (g '' C')) (sSup (g '' C'))) := measure_mono hg_sub
      _ = ENNReal.ofReal (sSup (g '' C') - sInf (g '' C')) := Real.volume_Icc
      _ ≤ ENNReal.ofReal ((K : ℝ) * (b - a)) := ENNReal.ofReal_le_ofReal hg_diff
      _ = (K : ℝ≥0∞) * ENNReal.ofReal (b - a) := by
          rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      _ = K * volume C' := by rw [hvol_C']
  have hU_eq : (⋃ C ∈ comps, C) = U := by
    ext y
    constructor
    · intro hy
      obtain ⟨C, hC, hyC⟩ := Set.mem_iUnion₂.mp hy
      exact hC_sub C hC hyC
    · intro hy
      exact Set.mem_biUnion ⟨y, hy, rfl⟩ (mem_connectedComponentIn hy)
  have : Countable comps := hC_count.to_subtype
  have hvol_U : volume U = ∑' C : comps, volume C.1 := by
    have : U = ⋃ C : comps, C.1 := by rw [← hU_eq, Set.biUnion_eq_iUnion]
    rw [this, measure_iUnion]
    · intro C₁ C₂ hne; exact hC_disj C₁.2 C₂.2 (fun h => hne (Subtype.ext h))
    · intro C; exact (hC_open C.1 C.2).measurableSet
  calc volume (g '' s)
      ≤ volume (g '' U) := measure_mono (Set.image_mono hsU)
    _ = volume (⋃ C : comps, g '' C.1) := by
        rw [← hU_eq, Set.biUnion_eq_iUnion, Set.image_iUnion]
    _ ≤ ∑' C : comps, volume (g '' C.1) := measure_iUnion_le _
    _ ≤ ∑' C : comps, (K : ℝ≥0∞) * volume C.1 :=
        tsum_le_tsum fun C => hC_img_le C.1 C.2
    _ = (K : ℝ≥0∞) * ∑' C : comps, volume C.1 := ENNReal.tsum_mul_left
    _ = (K : ℝ≥0∞) * volume U := by rw [hvol_U]
    _ ≤ (K : ℝ≥0∞) * (volume s + ENNReal.ofReal (ε : ℝ) / K) := by gcongr
    _ = (K : ℝ≥0∞) * volume s + (K : ℝ≥0∞) * (ENNReal.ofReal (ε : ℝ) / K) := mul_add _ _ _
    _ = (K : ℝ≥0∞) * volume s + ENNReal.ofReal (ε : ℝ) := by
        congr 1; exact ENNReal.mul_div_cancel hK_pos.ne' ENNReal.coe_ne_top
    _ = (K : ℝ≥0∞) * volume s + (ε : ℝ≥0∞) := by
        rw [ENNReal.ofReal_coe_nnreal]

/-- Local version: `volume (f '' s) ≤ K * volume s` for `LipschitzOnWith K f s`. -/
private lemma volume_image_le_of_lipschitzOn {f : ℝ → ℝ} {s : Set ℝ} {K : ℝ≥0}
    (hf : LipschitzOnWith K f s) :
    volume (f '' s) ≤ K * volume s := by
  obtain ⟨g, hg, hEq⟩ := hf.extend_real
  have himg : f '' s = g '' s := Set.image_congr hEq
  rw [himg]
  exact volume_image_le_of_lipschitzWith hg s

/-- The set of all cluster values of `truncU p T A` along `twiceRegion p` at points `γ t`
for bad times `t ∈ [0, L]` with `¬ twice p (γ t)`. -/
def badClusterValues (p : ℕ → Plane) (T : ℝ) (A : Plane) (γ : ℝ → Plane) (L : ℝ) : Set ℝ :=
  {s : ℝ | ∃ t ∈ Set.Icc 0 L, ¬ twice p (γ t) ∧
    ∃ x : ℕ → Plane, (∀ n, twice p (x n)) ∧
      Tendsto x atTop (nhds (γ t)) ∧
      Tendsto (fun n => truncU p T A (x n)) atTop (nhds s)}

/-- If the bad times `{t ∈ [0, L] | ¬ twice p (γ t)}` have 1D Lebesgue measure 0 and `γ` is
1-Lipschitz, then the set of all cluster values along `twiceRegion p` at those bad times has
1D Lebesgue measure 0. -/
theorem volume_badClusterValues_eq_zero {p : ℕ → Plane}
    (hcov : ∀ x : Plane, ∃ i : ℕ, x ∈ Metric.closedBall (p i) 1)
    {T : ℝ} (hT : 0 ≤ T) {A : Plane} {γ : ℝ → Plane} {L : ℝ}
    (hγ_lip : LipschitzWith 1 γ)
    (hnull : volume {t ∈ Set.Icc 0 L | ¬ twice p (γ t)} = 0) :
    volume (badClusterValues p T A γ L) = 0 := by
  let E : Set ℝ := {t ∈ Set.Icc 0 L | ¬ twice p (γ t)}
  have : Countable denseUnitDirs := denseUnitDirs_countable.to_subtype
  let extFn : denseUnitDirs → {c : ℚ // (0 : ℝ) < (c : ℝ) ∧ (c : ℝ) < 1} → (Plane → ℝ) :=
    fun v c => (lipschitzOn_truncU_coneClass (p := p) (A := A) hT
      (denseUnitDirs_norm v.2) c.2.1 c.2.2).extend_real.choose
  have hext_lip : ∀ v c, LipschitzWith
      (Real.toNNReal (max (4 / (c.1 : ℝ) + 1) (2 * T / (c.1 : ℝ) ^ 2))) (extFn v c) :=
    fun v c => (lipschitzOn_truncU_coneClass (p := p) (A := A) hT
      (denseUnitDirs_norm v.2) c.2.1 c.2.2).extend_real.choose_spec.1
  have hext_eq : ∀ v c, Set.EqOn (extFn v c) (truncU p T A) (coneClass p v.1 (c.1 : ℝ)) :=
    fun v c => (lipschitzOn_truncU_coneClass (p := p) (A := A) hT
      (denseUnitDirs_norm v.2) c.2.1 c.2.2).extend_real.choose_spec.2.symm
  have hsub : badClusterValues p T A γ L ⊆
      ⋃ (v : denseUnitDirs) (c : {c : ℚ // (0 : ℝ) < (c : ℝ) ∧ (c : ℝ) < 1}),
        (fun t => extFn v c (γ t)) '' E := by
    rintro s ⟨t, htL, htbad, x, hx, hxlim, hslim⟩
    obtain ⟨φ, v, c, y, hφ_mono, hv, hc0, hc1, hy_mem, hy_lim, hdiff_lim⟩ :=
      exists_coneClass_subseq hcov hT hx hxlim
    have huy_lim : Tendsto (fun k => truncU p T A (y k)) atTop (nhds s) := by
      have hs_sub : Tendsto (fun k => truncU p T A (x (φ k))) atTop (nhds s) :=
        hslim.comp hφ_mono.tendsto_atTop
      rw [Metric.tendsto_atTop] at hs_sub hdiff_lim ⊢
      intro ε hε
      obtain ⟨K₁, hK₁⟩ := hs_sub (ε / 2) (by positivity)
      obtain ⟨K₂, hK₂⟩ := hdiff_lim (ε / 2) (by positivity)
      refine ⟨max K₁ K₂, fun k hk => ?_⟩
      have h1 : |truncU p T A (x (φ k)) - s| < ε / 2 := by
        simpa [Real.dist_eq] using hK₁ k ((le_max_left _ _).trans hk)
      have h2 : |truncU p T A (y k) - truncU p T A (x (φ k))| < ε / 2 := by
        simpa [Real.dist_eq, abs_abs] using hK₂ k ((le_max_right _ _).trans hk)
      rw [Real.dist_eq]
      linarith [abs_sub_le (truncU p T A (y k)) (truncU p T A (x (φ k))) s]
    let v' : denseUnitDirs := ⟨v, hv⟩
    let c' : {c : ℚ // (0 : ℝ) < (c : ℝ) ∧ (c : ℝ) < 1} := ⟨c, hc0, hc1⟩
    have hext_lim : Tendsto (fun k => extFn v' c' (y k)) atTop (nhds (extFn v' c' (γ t))) :=
      (hext_lip v' c').continuous.tendsto (γ t) |>.comp hy_lim
    have hext_eq_seq : (fun k => extFn v' c' (y k)) = (fun k => truncU p T A (y k)) :=
      funext fun k => hext_eq v' c' (hy_mem k)
    rw [hext_eq_seq] at hext_lim
    have hs_eq : extFn v' c' (γ t) = s := tendsto_nhds_unique hext_lim huy_lim
    exact Set.mem_iUnion.mpr ⟨v', Set.mem_iUnion.mpr ⟨c', ⟨t, ⟨htL, htbad⟩, hs_eq⟩⟩⟩
  refine measure_mono_null hsub ?_
  refine measure_iUnion_null fun v => measure_iUnion_null fun c => ?_
  have hcomp_lip : LipschitzWith
      (Real.toNNReal (max (4 / (c.1 : ℝ) + 1) (2 * T / (c.1 : ℝ) ^ 2)) * 1)
      (fun t => extFn v c (γ t)) :=
    (hext_lip v c).comp hγ_lip
  have hle := volume_image_le_of_lipschitzWith hcomp_lip E
  rw [show E = {t ∈ Set.Icc 0 L | ¬ twice p (γ t)} from rfl, hnull, mul_zero] at hle
  exact le_antisymm hle zero_le

/-- On the good times `{t ∈ [0, L] | twice p (γ t)}`, the image under `truncU p T A ∘ γ`
has 1D Lebesgue measure at most `ENNReal.ofReal L` (proved via first-membership Borel slicing
of the countable closed convex lenses `D_i ∩ D_j`). -/
theorem volume_goodValues_le {p : ℕ → Plane}
    {T : ℝ} (hT : 0 ≤ T) {A : Plane} {γ : ℝ → Plane} {L : ℝ}
    (hγ_lip : LipschitzWith 1 γ) :
    volume ((fun t => truncU p T A (γ t)) '' {t ∈ Set.Icc 0 L | twice p (γ t)}) ≤
      ENNReal.ofReal L := by
  let Lset : ℕ → Set Plane := fun m =>
    if (Nat.unpair m).1 ≠ (Nat.unpair m).2 then
      Metric.closedBall (p (Nat.unpair m).1) 1 ∩ Metric.closedBall (p (Nat.unpair m).2) 1
    else ∅
  have hL_closed : ∀ m, IsClosed (Lset m) := fun m => by
    dsimp only [Lset]
    split_ifs
    · exact Metric.isClosed_closedBall.inter Metric.isClosed_closedBall
    · exact isClosed_empty
  have hL_conv : ∀ m, Convex ℝ (Lset m) := fun m => by
    dsimp only [Lset]
    split_ifs
    · exact (convex_closedBall _ _).inter (convex_closedBall _ _)
    · exact convex_empty
  have hL_sub : ∀ m, Lset m ⊆ twiceRegion p := fun m w hw => by
    dsimp only [Lset] at hw
    split_ifs at hw with hne
    · exact ⟨(Nat.unpair m).1, (Nat.unpair m).2, hne, hw.1, hw.2⟩
    · exact hw.elim
  have hL_union : (⋃ m : ℕ, Lset m) = twiceRegion p := by
    ext w
    constructor
    · intro hw
      rcases Set.mem_iUnion.mp hw with ⟨m, hm⟩
      exact hL_sub m hm
    · rintro ⟨i, j, hij, hi, hj⟩
      refine Set.mem_iUnion.mpr ⟨Nat.pair i j, ?_⟩
      simp [Lset, Nat.unpair_pair, hij, hi, hj]
  -- First-membership Borel partition of `twiceRegion p` pulled back along γ to [0, L]
  let E : ℕ → Set Plane := fun m => Lset m \ ⋃ r < m, Lset r
  have hE_disj : ∀ m₁ m₂, m₁ ≠ m₂ → Disjoint (E m₁) (E m₂) := by
    intro m₁ m₂ hne
    rw [Set.disjoint_left]
    intro w hw1 hw2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hw2.2 (Set.mem_iUnion.mpr ⟨m₁, Set.mem_iUnion.mpr ⟨hlt, hw1.1⟩⟩)
    · exact hw1.2 (Set.mem_iUnion.mpr ⟨m₂, Set.mem_iUnion.mpr ⟨hgt, hw2.1⟩⟩)
  have hE_union : (⋃ m : ℕ, E m) = twiceRegion p := by
    rw [← hL_union]
    ext w
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, hm⟩; exact Set.mem_iUnion.mpr ⟨m, hm.1⟩
    · intro hw
      classical
      have hex : ∃ m : ℕ, w ∈ Lset m := Set.mem_iUnion.mp hw
      let m₀ := Nat.find hex
      exact Set.mem_iUnion.mpr ⟨m₀, Nat.find_spec hex, fun h => by
        rcases Set.mem_iUnion.mp h with ⟨r, hr⟩
        rcases Set.mem_iUnion.mp hr with ⟨hrlt, hrmem⟩
        exact Nat.find_min hex hrlt hrmem⟩
  let B : ℕ → Set ℝ := fun m => Set.Icc 0 L ∩ γ ⁻¹' E m
  have hB_meas : ∀ m, MeasurableSet (B m) := fun m => by
    have hpre_eq : γ ⁻¹' E m = (γ ⁻¹' Lset m) \ ⋃ r < m, γ ⁻¹' Lset r := by
      ext t; simp [E]
    rw [show B m = Set.Icc 0 L ∩ ((γ ⁻¹' Lset m) \ ⋃ r < m, γ ⁻¹' Lset r) from by rw [← hpre_eq]]
    exact measurableSet_Icc.inter
      (((hL_closed m).preimage hγ_lip.continuous).measurableSet.diff
        (MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ =>
          ((hL_closed r).preimage hγ_lip.continuous).measurableSet))
  have hB_disj : Pairwise (Function.onFun Disjoint B) := fun m₁ m₂ hne =>
    (hE_disj m₁ m₂ hne).preimage γ |>.mono Set.inter_subset_right Set.inter_subset_right
  have hB_union : (⋃ m : ℕ, B m) = {t ∈ Set.Icc 0 L | twice p (γ t)} := by
    ext t
    simp only [B, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨m, ht, hE⟩
      have : γ t ∈ twiceRegion p := hE_union ▸ Set.mem_iUnion.mpr ⟨m, hE⟩
      exact ⟨ht, this⟩
    · rintro ⟨ht, htw⟩
      have : γ t ∈ ⋃ m : ℕ, E m := hE_union.symm ▸ htw
      rcases Set.mem_iUnion.mp this with ⟨m, hE⟩
      exact ⟨m, ht, hE⟩
  have hpiece_lip : ∀ m : ℕ,
      LipschitzOnWith 1 (fun t => truncU p T A (γ t)) (B m) := by
    intro m
    refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ => ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    have h1 : |truncU p T A (γ t₁) - truncU p T A (γ t₂)| ≤ dist (γ t₁) (γ t₂) :=
      abs_truncU_sub_le_dist_of_convex hT (hL_conv m) (hL_sub m) ht₁.2.1 ht₂.2.1
    have h2 : dist (γ t₁) (γ t₂) ≤ dist t₁ t₂ := by
      simpa using hγ_lip.dist_le_mul t₁ t₂
    exact h1.trans h2
  rw [← hB_union, Set.image_iUnion]
  calc volume (⋃ m : ℕ, (fun t => truncU p T A (γ t)) '' B m)
      ≤ ∑' m : ℕ, volume ((fun t => truncU p T A (γ t)) '' B m) :=
        measure_iUnion_le _
    _ ≤ ∑' m : ℕ, volume (B m) :=
        tsum_le_tsum fun m => by
          simpa using volume_image_le_of_lipschitzOn (hpiece_lip m)
    _ = volume (⋃ m : ℕ, B m) := (measure_iUnion hB_disj hB_meas).symm
    _ ≤ volume (Set.Icc 0 L) := measure_mono (Set.iUnion_subset fun _ => Set.inter_subset_left)
    _ = ENNReal.ofReal L := by rw [Real.volume_Icc, sub_zero]

/-- **Missing level theorem**: if `γ` is a 1-Lipschitz curve on `[0, L]`
(`0 ≤ L`) ending at `B` with `L < truncU p T A B` and null bad times
`{t ∈ [0, L] | ¬ twice p (γ t)}`, then there exists `t₀ ∈ (0, truncU p T A B)` such that
`γ([0, L])` is disjoint from the planar closure of `{x ∈ twiceRegion p | truncU p T A x = t₀}`. -/
theorem exists_missing_level_of_null_bad_times {p : ℕ → Plane}
    (hcov : ∀ x : Plane, ∃ i : ℕ, x ∈ Metric.closedBall (p i) 1)
    {T : ℝ} (hT : 0 ≤ T) {A B : Plane} {γ : ℝ → Plane} {L : ℝ} (hL : 0 ≤ L)
    (hγ_lip : LipschitzWith 1 γ)
    (hnull : volume {t ∈ Set.Icc 0 L | ¬ twice p (γ t)} = 0)
    (hLT : L < truncU p T A B) :
    ∃ t₀ ∈ Set.Ioo 0 (truncU p T A B),
      (γ '' Set.Icc 0 L) ∩ closure {x ∈ twiceRegion p | truncU p T A x = t₀} = ∅ := by
  let G : Set ℝ := (fun t => truncU p T A (γ t)) '' {t ∈ Set.Icc 0 L | twice p (γ t)}
  let C : Set ℝ := badClusterValues p T A γ L
  have hG : volume G ≤ ENNReal.ofReal L := volume_goodValues_le hT hγ_lip
  have hC : volume C = 0 := volume_badClusterValues_eq_zero hcov hT hγ_lip hnull
  have hGC_lt : volume (G ∪ C) < volume (Set.Ioo 0 (truncU p T A B)) := by
    calc volume (G ∪ C)
        ≤ volume G + volume C := measure_union_le G C
      _ ≤ ENNReal.ofReal L + 0 := add_le_add hG hC.le
      _ = ENNReal.ofReal L := add_zero _
      _ < ENNReal.ofReal (truncU p T A B) :=
        (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hL hLT)).mpr hLT
      _ = volume (Set.Ioo 0 (truncU p T A B)) := by rw [Real.volume_Ioo, sub_zero]
  have hne : (Set.Ioo 0 (truncU p T A B) \ (G ∪ C)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hGC_lt.not_ge (measure_mono hemp)
  obtain ⟨t₀, ht₀_mem, ht₀_not⟩ := hne
  have ht₀_not_G : t₀ ∉ G := fun h => ht₀_not (Or.inl h)
  have ht₀_not_C : t₀ ∉ C := fun h => ht₀_not (Or.inr h)
  refine ⟨t₀, ht₀_mem, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  rintro z ⟨⟨t, htL, rfl⟩, hz_cl⟩
  rw [Metric.mem_closure_iff] at hz_cl
  have hex : ∀ n : ℕ, ∃ x : Plane, twice p x ∧ truncU p T A x = t₀ ∧
      dist (γ t) x < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨x, ⟨hx_tw, hx_val⟩, hx_dist⟩ := hz_cl (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨x, hx_tw, hx_val, hx_dist⟩
  choose x hx_tw hx_val hx_dist using hex
  have hx_lim : Tendsto x atTop (nhds (γ t)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_comm]
    calc dist (γ t) (x n) < 1 / ((n : ℝ) + 1) := hx_dist n
      _ < 1 / (N : ℝ) := by
          apply one_div_lt_one_div_of_lt
          · exact (one_div_pos.mpr hε).trans hN
          · linarith [show (N : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
      _ < ε := by
          rw [div_lt_iff₀ ((one_div_pos.mpr hε).trans hN)]
          linarith [(div_lt_iff₀ hε).mp hN]
  by_cases htw : twice p (γ t)
  · -- Case 1: γ t ∈ twiceRegion p -> relative continuity gives truncU(γ t) = t₀
    have hcont := continuousOn_truncU_twiceRegion hcov hT A
    have hlim_u : Tendsto (fun n => truncU p T A (x n)) atTop (nhds (truncU p T A (γ t))) :=
      (hcont.continuousWithinAt htw).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within x hx_lim
          (Eventually.of_forall hx_tw))
    have hconst : (fun n => truncU p T A (x n)) = fun _ => t₀ := funext hx_val
    rw [hconst] at hlim_u
    have heq : truncU p T A (γ t) = t₀ := tendsto_nhds_unique hlim_u tendsto_const_nhds
    exact ht₀_not_G ⟨t, ⟨htL, htw⟩, heq⟩
  · -- Case 2: γ t ∉ twiceRegion p -> t₀ ∈ badClusterValues
    exact ht₀_not_C ⟨t, htL, htw, x, hx_tw, hx_lim, by simp [hx_val]⟩

end FejesToth
