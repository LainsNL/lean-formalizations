module

public import FejesToth.CountableReference
public import FejesToth.CountablePath
public import FejesToth.CountableVoronoi
public import FejesToth.CountableCaps
public import FejesToth.CountableCones
public import FejesToth.CountableSeparation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# Intrinsic Distance Limit: `IntrinsicDistLimitStatement`

Proves Independent Theorem 2 (`intrinsic_dist_limit : IntrinsicDistLimitStatement`):
for every countable closed unit-disk covering `(p, hcov)` of `ℝ²` and every `A, B ∈ twiceRegion p`,

  `setIntrinsicDist (twiceRegion p) A B = ⨆ n : ℕ, setIntrinsicDist (avoidRange p n) A B`.

Structure:
1. Finiteness of `M = (⨆ n, d_{Y_n}(A, B)).toReal` from `uniform_coarse_bound_avoidFinset`.
2. Cantor diagonalization for a uniformly convergent subsequence of 1-Lipschitz curves on `[0, L]`.
3. `exists_limit_curve_null_bad_times`: inductive cap surgery + Arzelà–Ascoli limit with null bad times.
4. `truncU_le_M_add_two_delta`: missing level + `2`-Lipschitz separator + minimal blocker +
   boundary bumping + `finite_large_connected_singlyCovered` contradiction.
5. `intrinsic_dist_limit`: let `δ ↓ 0`, then `T ↑ ∞`, and combine with `iSup_avoidRange_le_twiceRegion`.
-/

open scoped ENNReal NNReal
open Filter Topology MeasureTheory Set Metric

namespace FejesToth

/-! ### 1. Finiteness of the monotone limit `M = ⨆ n, d_{Y_n}(A, B)` -/

lemma iSup_avoidRange_lt_top
    (p : ℕ → Plane)
    (hcov : ∀ x : Plane, ∃ i : ℕ, x ∈ Metric.closedBall (p i) 1)
    {A B : Plane} (hA : twice p A) (hB : twice p B) :
    (⨆ n : ℕ, setIntrinsicDist (avoidRange p n) A B) < ⊤ := by
  obtain ⟨C₁, _, hC₁⟩ := uniform_coarse_bound_avoidFinset
  have hle : (⨆ n : ℕ, setIntrinsicDist (avoidRange p n) A B) ≤
      ENNReal.ofReal (C₁ * (1 + dist A B)) :=
    iSup_le fun n =>
      hC₁ p hcov (Finset.range n) A B
        (twiceRegion_subset_avoidRange p n hA)
        (twiceRegion_subset_avoidRange p n hB)
  exact hle.trans_lt ENNReal.ofReal_lt_top

lemma setIntrinsicDist_avoidRange_mono
    (p : ℕ → Plane) {m n : ℕ} (hmn : m ≤ n) (A B : Plane) :
    setIntrinsicDist (avoidRange p m) A B ≤ setIntrinsicDist (avoidRange p n) A B :=
  setIntrinsicDist_mono (avoidRange_anti p hmn) A B

/-! ### 2. Arzelà–Ascoli diagonal extraction for 1-Lipschitz curves on `[0, L]` -/

/-- From a sequence of `1`-Lipschitz functions on `[0, L]` mapping into a closed ball
`closedBall A R`, extract a strictly increasing subsequence converging **uniformly** on `[0, L]`
to a `1`-Lipschitz function `γ : ℝ → Plane`. -/
lemma exists_uniform_subseq_lipschitz
    {A : Plane} {L R : ℝ} (hL : 0 ≤ L) (_hR : 0 ≤ R)
    {f : ℕ → ℝ → Plane}
    (hlip : ∀ n, LipschitzOnWith 1 (f n) (Icc 0 L))
    (hbdd : ∀ n, ∀ t ∈ Icc 0 L, f n t ∈ closedBall A R) :
    ∃ (φ : ℕ → ℕ) (γ : ℝ → Plane),
      StrictMono φ ∧
      LipschitzWith 1 γ ∧
      (∀ t ∈ Icc 0 L, γ t ∈ closedBall A R) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K, ∀ t ∈ Icc 0 L, dist (f (φ k) t) (γ t) < ε := by
  -- Enumerate a countable dense subset of `Icc 0 L` (rationals in `[0, L]`, plus `0`).
  have hQ_enum : ∃ q : ℕ → ℝ, (∀ j, q j ∈ Icc 0 L) ∧
      ∀ t ∈ Icc 0 L, ∀ ε > 0, ∃ j, |t - q j| < ε := by
    let g : ℚ → ℝ := fun r => max 0 (min L (r : ℝ))
    obtain ⟨e, he⟩ := exists_surjective_nat ℚ
    refine ⟨fun j => g (e j), fun j => ?_, fun t ht ε hε => ?_⟩
    · exact ⟨le_max_left _ _, max_le hL (min_le_left _ _)⟩
    · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show t - ε < t + ε by linarith)
      obtain ⟨j, hj⟩ := he r
      refine ⟨j, ?_⟩
      change |t - max 0 (min L (e j : ℝ))| < ε
      rw [hj]
      have hlo : t - ε < max 0 (min L (r : ℝ)) := by
        calc t - ε < min L (r : ℝ) := lt_min (by linarith [ht.2]) hr1
          _ ≤ max 0 (min L (r : ℝ)) := le_max_right _ _
      have hhi : max 0 (min L (r : ℝ)) < t + ε :=
        max_lt (by linarith [ht.1]) ((min_le_right _ _).trans_lt hr2)
      rw [abs_lt]; constructor <;> linarith
  obtain ⟨q, hq_mem, hq_dense⟩ := hQ_enum
  -- Diagonal construction of nested strictly increasing subsequences `sub j : ℕ → ℕ`.
  have hstep : ∀ (j : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ χ : ℕ → ℕ, StrictMono χ ∧
        ∃ y : Plane, y ∈ closedBall A R ∧
          Tendsto (fun k => f (ψ (χ k)) (q j)) atTop (nhds y) := by
    intro j ψ _
    obtain ⟨y, hy, χ, hχ, hlim⟩ :=
      (isCompact_closedBall A R).tendsto_subseq (fun k => hbdd (ψ k) (q j) (hq_mem j))
    exact ⟨χ, hχ, y, hy, hlim⟩
  let build : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} :=
    Nat.rec ⟨id, strictMono_id⟩ fun j cur =>
      let ex := hstep j cur.1 cur.2
      let χ := Classical.choose ex
      ⟨cur.1 ∘ χ, cur.2.comp (Classical.choose_spec ex).1⟩
  have hlim_sub : ∀ j : ℕ, ∃ y ∈ closedBall A R,
      Tendsto (fun k => f ((build (j + 1)).1 k) (q j)) atTop (nhds y) := fun j =>
    (Classical.choose_spec (hstep j (build j).1 (build j).2)).2
  have hfactor : ∀ {i j : ℕ}, i ≤ j → ∃ α : ℕ → ℕ, StrictMono α ∧
      ∀ k, (build j).1 k = (build i).1 (α k) := by
    intro i j hij
    induction hij with
    | refl => exact ⟨id, strictMono_id, fun _ => rfl⟩
    | @step m _ ih =>
      obtain ⟨α, hα, heq⟩ := ih
      let χ := Classical.choose (hstep m (build m).1 (build m).2)
      have hχ : StrictMono χ := (Classical.choose_spec (hstep m (build m).1 (build m).2)).1
      refine ⟨α ∘ χ, hα.comp hχ, fun k => ?_⟩
      change (build m).1 (χ k) = (build i).1 (α (χ k))
      exact heq (χ k)
  let φ : ℕ → ℕ := fun k => (build k).1 k
  have hφ_mono : StrictMono φ := by
    intro a b hab
    obtain ⟨α, hα, heq⟩ := hfactor (Nat.le_of_lt hab)
    calc φ a = (build a).1 a := rfl
      _ < (build a).1 (α b) := (build a).2 (lt_of_lt_of_le hab (hα.id_le b))
      _ = (build b).1 b := (heq b).symm
  -- Pointwise convergence at every `q j`.
  have hconv_q : ∀ j : ℕ, ∃ y ∈ closedBall A R,
      Tendsto (fun k => f (φ k) (q j)) atTop (nhds y) := by
    intro j
    obtain ⟨y, hy, hlim⟩ := hlim_sub j
    refine ⟨y, hy, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim ε hε
    refine ⟨max (j + 1) K, fun k hk => ?_⟩
    obtain ⟨α, hα, heq⟩ := hfactor (le_trans (le_max_left _ _) hk)
    have hα_ge : K ≤ α k := (le_trans (le_max_right _ _) hk).trans (hα.id_le k)
    have : φ k = (build (j + 1)).1 (α k) := heq k
    rw [this]
    exact hK (α k) hα_ge
  -- Pointwise Cauchy at every `t ∈ Icc 0 L` by equicontinuity.
  have hcauchy : ∀ t ∈ Icc 0 L, CauchySeq (fun k => f (φ k) t) := by
    intro t ht
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨j, hj⟩ := hq_dense t ht (ε / 3) (by linarith)
    obtain ⟨y, _, hlim⟩ := hconv_q j
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim (ε / 6) (by linarith)
    refine ⟨K, fun m hm n hn => ?_⟩
    have h1 : dist (f (φ m) t) (f (φ m) (q j)) ≤ |t - q j| := by
      simpa [Real.dist_eq] using (hlip (φ m)).dist_le_mul t ht (q j) (hq_mem j)
    have h2 : dist (f (φ n) (q j)) (f (φ n) t) ≤ |t - q j| := by
      rw [dist_comm]
      simpa [Real.dist_eq] using (hlip (φ n)).dist_le_mul t ht (q j) (hq_mem j)
    have h3 : dist (f (φ m) (q j)) (f (φ n) (q j)) < ε / 3 := by
      linarith [dist_triangle (f (φ m) (q j)) y (f (φ n) (q j)),
        dist_comm y (f (φ n) (q j)), hK m hm, hK n hn]
    calc dist (f (φ m) t) (f (φ n) t)
        ≤ dist (f (φ m) t) (f (φ m) (q j)) + dist (f (φ m) (q j)) (f (φ n) (q j)) +
            dist (f (φ n) (q j)) (f (φ n) t) := by
          linarith [dist_triangle (f (φ m) t) (f (φ m) (q j)) (f (φ n) t),
            dist_triangle (f (φ m) (q j)) (f (φ n) (q j)) (f (φ n) t)]
      _ < ε := by linarith
  let γ₀ : ℝ → Plane := fun t =>
    if ht : t ∈ Icc 0 L then
      (cauchySeq_tendsto_of_complete (hcauchy t ht)).choose
    else A
  have hconv_pt : ∀ t ∈ Icc 0 L, Tendsto (fun k => f (φ k) t) atTop (nhds (γ₀ t)) := by
    intro t ht
    simp only [γ₀, dite_eq_left ht]
    exact (cauchySeq_tendsto_of_complete (hcauchy t ht)).choose_spec
  have hγ₀_lip : LipschitzOnWith 1 γ₀ (Icc 0 L) := by
    refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ => ?_
    rw [NNReal.coe_one, one_mul]
    exact le_of_tendsto ((hconv_pt t₁ ht₁).dist (hconv_pt t₂ ht₂))
      (Eventually.of_forall fun k => by simpa using (hlip (φ k)).dist_le_mul t₁ ht₁ t₂ ht₂)
  -- Clamp `γ₀` to `[0, L]` to get a globally `1`-Lipschitz curve `γ : ℝ → Plane`.
  let clamp : ℝ → ℝ := fun t => max 0 (min L t)
  have hclamp_mem : ∀ t : ℝ, clamp t ∈ Icc 0 L := fun t =>
    ⟨le_max_left _ _, max_le hL (min_le_left _ _)⟩
  have hclamp_eq : ∀ t ∈ Icc 0 L, clamp t = t := fun t ht => by
    simp [clamp, min_eq_right ht.2, max_eq_right ht.1]
  have hclamp_lip : LipschitzWith 1 clamp := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    have h1 : |min L x - min L y| ≤ |x - y| := by
      simpa [Real.dist_eq] using (LipschitzWith.id.const_min L).dist_le_mul x y
    have h2 : |max 0 (min L x) - max 0 (min L y)| ≤ |min L x - min L y| := by
      simpa [Real.dist_eq] using (LipschitzWith.id.const_max 0).dist_le_mul (min L x) (min L y)
    exact h2.trans h1
  let γ : ℝ → Plane := fun t => γ₀ (clamp t)
  have hγ_lip : LipschitzWith 1 γ := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul]
    have h1 := hγ₀_lip.dist_le_mul (clamp x) (hclamp_mem x) (clamp y) (hclamp_mem y)
    have h2 := hclamp_lip.dist_le_mul x y
    rw [NNReal.coe_one, one_mul] at h1 h2
    exact h1.trans h2
  have hγ_eq : ∀ t ∈ Icc 0 L, γ t = γ₀ t := fun t ht => by
    simp only [γ, hclamp_eq t ht]
  have hγ_bdd : ∀ t ∈ Icc 0 L, γ t ∈ closedBall A R := fun t ht => by
    rw [hγ_eq t ht]
    exact isClosed_closedBall.mem_of_tendsto (hconv_pt t ht)
      (Eventually.of_forall fun k => hbdd (φ k) t ht)
  -- Upgrade pointwise convergence on the dense set to uniform convergence on `Icc 0 L`.
  have hunif : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K, ∀ t ∈ Icc 0 L, dist (f (φ k) t) (γ t) < ε := by
    intro ε hε
    obtain ⟨J, hJ_cov⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).elim_finite_subcover
      (fun j : ℕ => Metric.ball (q j) (ε / 3))
      (fun _ => isOpen_ball)
      (fun t ht => by
        obtain ⟨j, hj⟩ := hq_dense t ht (ε / 3) (by linarith)
        exact mem_iUnion.mpr ⟨j, by rwa [Metric.mem_ball, Real.dist_eq]⟩)
    have hK_each : ∀ j : ℕ, ∃ K : ℕ, ∀ k ≥ K, dist (f (φ k) (q j)) (γ (q j)) < ε / 3 := by
      intro j
      have htend : Tendsto (fun k => f (φ k) (q j)) atTop (nhds (γ (q j))) := by
        rw [hγ_eq (q j) (hq_mem j)]; exact hconv_pt (q j) (hq_mem j)
      exact Metric.tendsto_atTop.mp htend (ε / 3) (by linarith)
    choose K_j hK_j using hK_each
    refine ⟨J.sup K_j, fun k hk t ht => ?_⟩
    obtain ⟨j, hjJ, htj⟩ := mem_iUnion₂.mp (hJ_cov ht)
    rw [Metric.mem_ball, Real.dist_eq] at htj
    have hk_j : K_j j ≤ k := (Finset.le_sup (f := K_j) hjJ).trans hk
    have h1 : dist (f (φ k) t) (f (φ k) (q j)) ≤ |t - q j| := by
      simpa [Real.dist_eq] using (hlip (φ k)).dist_le_mul t ht (q j) (hq_mem j)
    have h2 : dist (γ (q j)) (γ t) ≤ |t - q j| := by
      rw [dist_comm]
      simpa [Real.dist_eq] using hγ_lip.dist_le_mul t (q j)
    have h3 : dist (f (φ k) (q j)) (γ (q j)) < ε / 3 := hK_j j k hk_j
    linarith [dist_triangle (f (φ k) t) (f (φ k) (q j)) (γ t),
      dist_triangle (f (φ k) (q j)) (γ (q j)) (γ t)]
  exact ⟨φ, γ, hφ_mono, hγ_lip, hγ_bdd, hunif⟩

/-! ### 3. Limit curve with null bad times -/

theorem exists_limit_curve_null_bad_times
    (p : ℕ → Plane)
    (hcov : ∀ x : Plane, ∃ i : ℕ, x ∈ Metric.closedBall (p i) 1)
    {A B : Plane} (hA : twice p A) (hB : twice p B)
    {δ : ℝ} (hδ : 0 < δ) :
    let M : ℝ := (⨆ n : ℕ, setIntrinsicDist (avoidRange p n) A B).toReal
    let L : ℝ := M + 2 * δ
    ∃ (N : ℕ) (φ : ℕ → ℕ) (f : ℕ → ℝ → Plane) (γ : ℝ → Plane),
      StrictMono φ ∧
      (∀ k, N ≤ φ k) ∧
      LipschitzWith 1 γ ∧
      γ 0 = A ∧ γ L = B ∧
      (∀ k, LipschitzOnWith 1 (f (φ k)) (Icc 0 L) ∧
        f (φ k) 0 = A ∧ f (φ k) L = B ∧
        ∀ t ∈ Icc 0 L, f (φ k) t ∈ avoidRange p (φ k) ∩ closedBall A L) ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K, ∀ t ∈ Icc 0 L, dist (f (φ k) t) (γ t) < ε) ∧
      volume {t ∈ Icc 0 L | ¬ twice p (γ t)} = 0 := by
  intro M L
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hL_pos : 0 < L := by linarith
  have hM_fin : (⨆ n : ℕ, setIntrinsicDist (avoidRange p n) A B) ≠ ⊤ :=
    (iSup_avoidRange_lt_top p hcov hA hB).ne
  have hM_eq : ENNReal.ofReal M = ⨆ n : ℕ, setIntrinsicDist (avoidRange p n) A B :=
    ENNReal.ofReal_toReal hM_fin
  -- Window summability of `w i := if hits W then C₂ * (voronoiArea p i + epsSeq i) else 0`.
  let W : Set Plane := closedBall A L
  let hits : ℕ → Prop := fun i => ∃ x : Plane, singlyCovered p i x ∧ x ∈ W
  let w : ℕ → ℝ := fun i =>
    @ite _ (hits i) (Classical.propDecidable _) (C₂_const * (voronoiArea p i + epsSeq i)) 0
  have hw_nn : ∀ i, 0 ≤ w i := fun i => by
    dsimp only [w]; split_ifs
    · exact mul_nonneg C₂_const_pos.le (add_nonneg (voronoiArea_nonneg p i) (epsSeq_pos i).le)
    · exact le_rfl
  have hw_sum : Summable w := by
    have hwin := voronoiArea_window_summable p hcov (Subset.refl W)
    have hterm : Summable (Set.indicator {i : ℕ | hits i} (fun i => voronoiArea p i)) :=
      (summable_subtype_iff_indicator (s := {i : ℕ | hits i}) (f := fun i => voronoiArea p i)).mp hwin
    have htot := (hterm.add summable_epsSeq).mul_left C₂_const
    refine Summable.of_nonneg_of_le hw_nn (fun i => ?_) htot
    dsimp only [w]
    by_cases h : hits i
    · simp only [h, ite_true, Set.indicator_of_mem (show i ∈ {i : ℕ | hits i} from h), le_rfl]
    · simp only [h, ite_false, Set.indicator_of_notMem (show i ∉ {i : ℕ | hits i} from h), zero_add]
      exact mul_nonneg C₂_const_pos.le (epsSeq_pos i).le
  -- Tail sum `T m := ∑' k, w (m + k)` tends to `0`.
  let T : ℕ → ℝ := fun m => ∑' k : ℕ, w (m + k)
  have hT_nn : ∀ m, 0 ≤ T m := fun m => tsum_nonneg fun k => hw_nn (m + k)
  have hT_tend : Tendsto T atTop (nhds 0) := by
    have h1 := tendsto_sum_nat_add w
    simpa only [T, add_comm] using h1
  -- Pick `N` large enough for endpoint witnesses and `T N < δ`.
  obtain ⟨a₁, a₂, hane, ha₁, ha₂⟩ := hA
  have hB' := hB
  obtain ⟨b₁, b₂, hbne, hb₁, hb₂⟩ := hB'
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hT_tend.eventually (gt_mem_nhds hδ))
  let N : ℕ := max N₀ (max (max a₁ a₂) (max b₁ b₂) + 1)
  have hTN_lt : T N < δ := hN₀ N (le_max_left _ _)
  have hA_wit : ∃ k₁ k₂ : ℕ, k₁ ∈ Finset.range N ∧ k₂ ∈ Finset.range N ∧ k₁ ≠ k₂ ∧
      A ∈ closedBall (p k₁) 1 ∧ A ∈ closedBall (p k₂) 1 := by
    refine ⟨a₁, a₂, Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_, hane, ha₁, ha₂⟩ <;>
    exact lt_of_le_of_lt (by omega) (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
  have hB_wit : ∃ k₁ k₂ : ℕ, k₁ ∈ Finset.range N ∧ k₂ ∈ Finset.range N ∧ k₁ ≠ k₂ ∧
      B ∈ closedBall (p k₁) 1 ∧ B ∈ closedBall (p k₂) 1 := by
    refine ⟨b₁, b₂, Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_, hbne, hb₁, hb₂⟩ <;>
    exact lt_of_le_of_lt (by omega) (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
  -- Initial curve `f_N` on `[0, L]` with active duration `≤ M + δ`.
  have hdN_le : setIntrinsicDist (avoidRange p N) A B ≤ ENNReal.ofReal M := by
    rw [hM_eq]; exact le_iSup (fun n => setIntrinsicDist (avoidRange p n) A B) N
  obtain ⟨σ₀, hσ₀_mem, hσ₀_var⟩ := exists_path_of_setIntrinsicDist_le hM_nn hδ hdN_le
  obtain ⟨g₀, hg₀_lip, hg₀_0, hg₀_end, hg₀_mem⟩ :=
    exists_lipschitzOn_Icc_of_path (by linarith : 0 ≤ M + δ) σ₀ hσ₀_mem hσ₀_var
  let f₀ : ℝ → Plane := fun t => if t ≤ M + δ then g₀ t else B
  have hf₀_act : IsActiveCurve A B L (M + δ) f₀ := by
    refine ⟨by linarith, by linarith, ?_, ?_, ?_⟩
    · refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ => ?_
      rw [NNReal.coe_one, one_mul]
      dsimp only [f₀]
      by_cases h1 : t₁ ≤ M + δ <;> by_cases h2 : t₂ ≤ M + δ
      · simp only [h1, h2, ite_true]
        simpa using hg₀_lip.dist_le_mul t₁ ⟨ht₁.1, h1⟩ t₂ ⟨ht₂.1, h2⟩
      · simp only [h1, h2, ite_true, ite_false]
        rw [← hg₀_end]
        have hle := hg₀_lip.dist_le_mul t₁ ⟨ht₁.1, h1⟩ (M + δ) ⟨by linarith, le_rfl⟩
        rw [NNReal.coe_one, one_mul] at hle
        rw [Real.dist_eq] at hle ⊢
        exact hle.trans (by rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith)
      · simp only [h1, h2, ite_true, ite_false]
        rw [← hg₀_end]
        have hle := hg₀_lip.dist_le_mul (M + δ) ⟨by linarith, le_rfl⟩ t₂ ⟨ht₂.1, h2⟩
        rw [NNReal.coe_one, one_mul] at hle
        rw [Real.dist_eq] at hle ⊢
        exact hle.trans (by rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith)
      · simp only [h1, h2, ite_false, dist_self]; exact dist_nonneg
    · simp only [f₀, ite_eq_left (by linarith : (0 : ℝ) ≤ M + δ), hg₀_0]
    · intro t ht; dsimp only [f₀]; split_ifs with h
      · rw [le_antisymm h ht.1, hg₀_end]
      · rfl
  have hf₀_avoid : ∀ t ∈ Icc 0 L, f₀ t ∈ avoidRange p N := fun t ht => by
    dsimp only [f₀]; split_ifs with h
    · exact hg₀_mem t ⟨ht.1, h⟩
    · exact twiceRegion_subset_avoidRange p N hB
  -- Inductive step state at offset `k` (`i = N + k`).
  let prefixSum : ℕ → ℝ := fun k => ∑ r ∈ Finset.range k, w (N + r)
  have hprefix_add_tail : ∀ k, prefixSum k + T (N + k) = T N := by
    intro k
    have h := (hw_sum.comp_injective (add_right_injective N)).sum_add_tsum_nat_add k
    simp only [Function.comp_def, T] at h ⊢
    have heq : (∑' i, w (N + (i + k))) = ∑' i, w (N + k + i) := by
      congr 1; ext i; congr 1; omega
    rw [heq] at h
    simpa only [prefixSum] using h
  have hstep_exists : ∀ (k : ℕ) (L_act : ℝ) (fn : ℝ → Plane),
      IsActiveCurve A B L L_act fn →
      L_act ≤ M + δ + prefixSum k →
      (∀ t ∈ Icc 0 L, fn t ∈ avoidRange p (N + k)) →
      ∃ (L'_act : ℝ) (g : ℝ → Plane),
        IsActiveCurve A B L L'_act g ∧
        L'_act ≤ M + δ + prefixSum (k + 1) ∧
        (∀ t ∈ Icc 0 L, g t ∈ avoidRange p (N + (k + 1))) ∧
        (∀ t ∈ Icc 0 L, g t ∈ W) ∧
        (∀ K : Set Plane, B ∈ K →
          volume {t ∈ Icc 0 L | g t ∉ K} ≤
            volume {t ∈ Icc 0 L | fn t ∉ K} + ENNReal.ofReal (w (N + k))) := by
    intro k L_act fn hfn hL_le hfn_avoid
    have hfn_W : ∀ t ∈ Icc 0 L, fn t ∈ W := fun t ht => by
      rw [Metric.mem_closedBall]
      calc dist (fn t) A = dist (fn t) (fn 0) := by rw [hfn.2.2.2.1]
        _ ≤ dist t 0 := by simpa using hfn.2.2.1.dist_le_mul t ht 0 ⟨le_rfl, hL_pos.le⟩
        _ = t := by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
        _ ≤ L := ht.2
    by_cases hhit : hits (N + k)
    · have hw_eq : w (N + k) = C₂_const * (voronoiArea p (N + k) + epsSeq (N + k)) := by
        simp only [w, ite_eq_left hhit]
      have hbud : L_act + C₂_const * (voronoiArea p (N + k) + epsSeq (N + k)) ≤ L := by
        have htail_nn : 0 ≤ T (N + (k + 1)) := hT_nn _
        have hsum_eq : prefixSum (k + 1) = prefixSum k + w (N + k) := Finset.sum_range_succ _ k
        have hpt := hprefix_add_tail (k + 1)
        linarith
      obtain ⟨L'_act, g, hg, hL'_le, hg_avoid, hg_W, hg_meas⟩ :=
        d2_single_step_avoidRange p hcov (Nat.le_add_right N k) hA_wit hB_wit hfn hfn_avoid hbud
      refine ⟨L'_act, g, hg, ?_, ?_, hg_W, ?_⟩
      · have hsum_eq : prefixSum (k + 1) = prefixSum k + w (N + k) := Finset.sum_range_succ _ k
        linarith
      · simpa only [Nat.add_assoc] using hg_avoid
      · rwa [hw_eq]
    · have hw_eq : w (N + k) = 0 := by simp only [w, ite_eq_right hhit]
      refine ⟨L_act, fn, hfn, ?_, ?_, hfn_W, fun K _ => by rw [hw_eq, ENNReal.ofReal_zero, add_zero]⟩
      · have hsum_eq : prefixSum (k + 1) = prefixSum k + w (N + k) := Finset.sum_range_succ _ k
        linarith
      · intro t ht j hj
        by_cases hji : j = N + k
        · rw [hji]
          intro hsing
          exact hhit ⟨fn t, hsing, hfn_W t ht⟩
        · exact hfn_avoid t ht j (Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
  let State (k : ℕ) := { p_ : ℝ × (ℝ → Plane) //
    IsActiveCurve A B L p_.1 p_.2 ∧
    p_.1 ≤ M + δ + prefixSum k ∧
    (∀ t ∈ Icc 0 L, p_.2 t ∈ avoidRange p (N + k)) ∧
    (∀ t ∈ Icc 0 L, p_.2 t ∈ W) }
  have hf₀_W : ∀ t ∈ Icc 0 L, f₀ t ∈ W := fun t ht => by
    rw [Metric.mem_closedBall]
    calc dist (f₀ t) A = dist (f₀ t) (f₀ 0) := by rw [hf₀_act.2.2.2.1]
      _ ≤ dist t 0 := by simpa using hf₀_act.2.2.1.dist_le_mul t ht 0 ⟨le_rfl, hL_pos.le⟩
      _ = t := by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      _ ≤ L := ht.2
  let seq : ∀ k, State k :=
    Nat.rec ⟨(M + δ, f₀), hf₀_act, by simp [prefixSum], hf₀_avoid, hf₀_W⟩ fun k cur =>
      let ex := hstep_exists k cur.1.1 cur.1.2 cur.2.1 cur.2.2.1 cur.2.2.2.1
      ⟨(Classical.choose ex, Classical.choose (Classical.choose_spec ex)),
        let hs := Classical.choose_spec (Classical.choose_spec ex)
        ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩⟩
  have hmeas_step : ∀ k (K : Set Plane), B ∈ K →
      volume {t ∈ Icc 0 L | (seq (k + 1)).1.2 t ∉ K} ≤
        volume {t ∈ Icc 0 L | (seq k).1.2 t ∉ K} + ENNReal.ofReal (w (N + k)) := fun k K hBK =>
    (Classical.choose_spec (Classical.choose_spec
      (hstep_exists k (seq k).1.1 (seq k).1.2 (seq k).2.1 (seq k).2.2.1 (seq k).2.2.2.1))).2.2.2.2 K hBK
  -- Telescoping bad-time measure bound for all `m ≤ n`.
  have hmeas_diff : ∀ (m d : ℕ) (K : Set Plane), B ∈ K →
      volume {t ∈ Icc 0 L | (seq (m + d)).1.2 t ∉ K} ≤
        volume {t ∈ Icc 0 L | (seq m).1.2 t ∉ K} +
          ENNReal.ofReal (∑ r ∈ Finset.range d, w (N + m + r)) := by
    intro m d K hBK
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := hmeas_step (m + d) K hBK
      calc volume {t ∈ Icc 0 L | (seq (m + (d + 1))).1.2 t ∉ K}
          ≤ volume {t ∈ Icc 0 L | (seq (m + d)).1.2 t ∉ K} + ENNReal.ofReal (w (N + (m + d))) := by
            exact h1
        _ ≤ (volume {t ∈ Icc 0 L | (seq m).1.2 t ∉ K} +
              ENNReal.ofReal (∑ r ∈ Finset.range d, w (N + m + r))) +
              ENNReal.ofReal (w (N + m + d)) := by
            simpa only [Nat.add_assoc] using add_le_add ih le_rfl
        _ = volume {t ∈ Icc 0 L | (seq m).1.2 t ∉ K} +
              ENNReal.ofReal (∑ r ∈ Finset.range (d + 1), w (N + m + r)) := by
            rw [add_assoc, ← ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => hw_nn _) (hw_nn _),
              Finset.sum_range_succ]
  -- Define `f n` for all `n : ℕ` (shifting by `N` for `n ≥ N`).
  let f : ℕ → ℝ → Plane := fun n => if h : N ≤ n then (seq (n - N)).1.2 else fun _ => A
  have hf_eq_seq : ∀ k, f (N + k) = (seq k).1.2 := fun k => by
    simp only [f, dite_eq_left (Nat.le_add_right N k)]
    have : N + k - N = k := Nat.add_sub_cancel_left N k
    exact congrArg (fun j => (seq j).1.2) this
  have hf_lip_k : ∀ k, LipschitzOnWith 1 (f (N + k)) (Icc 0 L) := fun k => by
    rw [hf_eq_seq k]; exact (seq k).2.1.2.2.1
  have hf_bdd_k : ∀ k, ∀ t ∈ Icc 0 L, f (N + k) t ∈ closedBall A L := fun k t ht => by
    rw [hf_eq_seq k]; exact (seq k).2.2.2.2 t ht
  obtain ⟨ψ, γ, hψ_mono, hγ_lip, _, hunif⟩ :=
    exists_uniform_subseq_lipschitz hL_pos.le hL_pos.le hf_lip_k hf_bdd_k
  let φ : ℕ → ℕ := fun k => N + ψ k
  have hφ_mono : StrictMono φ := fun a b hab => Nat.add_lt_add_left (hψ_mono hab) N
  have hφ_ge : ∀ k, N ≤ φ k := fun k => Nat.le_add_right N (ψ k)
  have hf_props : ∀ k, LipschitzOnWith 1 (f (φ k)) (Icc 0 L) ∧
      f (φ k) 0 = A ∧ f (φ k) L = B ∧
      ∀ t ∈ Icc 0 L, f (φ k) t ∈ avoidRange p (φ k) ∩ closedBall A L := by
    intro k
    rw [show f (φ k) = (seq (ψ k)).1.2 from hf_eq_seq (ψ k)]
    exact ⟨(seq (ψ k)).2.1.2.2.1, (seq (ψ k)).2.1.2.2.2.1,
      (seq (ψ k)).2.1.2.2.2.2 L ⟨(seq (ψ k)).2.1.2.1, le_rfl⟩,
      fun t ht => ⟨(seq (ψ k)).2.2.2.1 t ht, (seq (ψ k)).2.2.2.2 t ht⟩⟩
  have hγ0 : γ 0 = A := by
    have htend : Tendsto (fun k => f (φ k) 0) atTop (nhds (γ 0)) :=
      Metric.tendsto_atTop.mpr fun ε hε => by
        obtain ⟨K, hK⟩ := hunif ε hε
        exact ⟨K, fun k hk => hK k hk 0 ⟨le_rfl, hL_pos.le⟩⟩
    have hc : (fun k => f (φ k) 0) = fun _ => A := funext fun k => (hf_props k).2.1
    rw [hc] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  have hγL : γ L = B := by
    have htend : Tendsto (fun k => f (φ k) L) atTop (nhds (γ L)) :=
      Metric.tendsto_atTop.mpr fun ε hε => by
        obtain ⟨K, hK⟩ := hunif ε hε
        exact ⟨K, fun k hk => hK k hk L ⟨hL_pos.le, le_rfl⟩⟩
    have hc : (fun k => f (φ k) L) = fun _ => B := funext fun k => (hf_props k).2.2.1
    rw [hc] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  -- Bad times `{t ∈ [0, L] | ¬ twice p (γ t)}` have 1D Lebesgue measure 0.
  have hnull : volume {t ∈ Icc 0 L | ¬ twice p (γ t)} = 0 := by
    have hsub : {t ∈ Icc 0 L | ¬ twice p (γ t)} ⊆
        ⋃ i : ℕ, {t ∈ Icc 0 L | singlyCovered p i (γ t)} := by
      rintro t ⟨ht, hnot⟩
      obtain ⟨i, hi⟩ := hcov (γ t)
      exact mem_iUnion.mpr ⟨i, ht, hi, fun k hki hk => hnot ⟨i, k, hki.symm, hi, hk⟩⟩
    refine measure_mono_null hsub (measure_iUnion_null fun i => ?_)
    have hle_m : ∀ m : ℕ, i < N + m →
        volume {t ∈ Icc 0 L | singlyCovered p i (γ t)} ≤ ENNReal.ofReal (T (N + m)) := by
      intro m him
      let Km : Set Plane := (seq m).1.2 '' Icc 0 L
      have hKm_closed : IsClosed Km :=
        (isCompact_Icc.image_of_continuousOn (seq m).2.1.2.2.1.continuousOn).isClosed
      have hB_Km : B ∈ Km := ⟨L, ⟨hL_pos.le, le_rfl⟩,
        (seq m).2.1.2.2.2.2 L ⟨(seq m).2.1.2.1, le_rfl⟩⟩
      have hKm_avoid : ∀ z ∈ Km, ¬ singlyCovered p i z := by
        rintro _ ⟨s, hs, rfl⟩
        exact (seq m).2.2.2.1 s hs i (Finset.mem_range.mpr him)
      have hsub_compl : {t ∈ Icc 0 L | singlyCovered p i (γ t)} ⊆
          {t ∈ Icc 0 L | γ t ∉ Km} := by
        rintro t ⟨ht, hsing⟩
        exact ⟨ht, fun hmem => hKm_avoid (γ t) hmem hsing⟩
      have hbad_m : volume {t ∈ Icc 0 L | γ t ∉ Km} ≤ ENNReal.ofReal (T (N + m)) := by
        -- For every `ε > 0` use `liminf` on open set `Kmᶜ`: if `γ t ∉ Km` then `f (φ k) t ∉ Km` eventually.
        let Em : ℕ → Set ℝ := fun k => {t ∈ Icc 0 L | (seq (ψ k)).1.2 t ∉ Km}
        have hEm_le : ∀ k, m ≤ ψ k → volume (Em k) ≤ ENNReal.ofReal (T (N + m)) := by
          intro k hmk
          have hd := hmeas_diff m (ψ k - m) Km hB_Km
          have hself : {t ∈ Icc 0 L | (seq m).1.2 t ∉ Km} = ∅ :=
            Set.eq_empty_iff_forall_notMem.mpr fun t ⟨ht, hn⟩ => hn ⟨t, ht, rfl⟩
          rw [hself, measure_empty, zero_add, Nat.add_sub_cancel' hmk] at hd
          have hsum_le : ∑ r ∈ Finset.range (ψ k - m), w (N + m + r) ≤ T (N + m) :=
            (hw_sum.comp_injective (add_right_injective (N + m))).sum_le_tsum
              (Finset.range (ψ k - m)) (fun r _ => hw_nn _)
          exact hd.trans (ENNReal.ofReal_le_ofReal hsum_le)
        -- Use Fatou via `⋂_{k ≥ K} Em k`:
        let Am : ℕ → Set ℝ := fun K => ⋂ k ≥ K, Em k
        have hmono : Monotone Am := fun K₁ K₂ hK t ht =>
          mem_iInter₂.mpr fun k hk => mem_iInter₂.mp ht k (hK.trans hk)
        have hinc : {t ∈ Icc 0 L | γ t ∉ Km} ⊆ ⋃ K : ℕ, Am K := by
          intro t ⟨ht, hnot⟩
          have hpos : 0 < Metric.infDist (γ t) Km :=
            (Metric.infDist_pos_iff_notMem_closure ⟨B, hB_Km⟩).mp
              (by rwa [hKm_closed.closure_eq])
          obtain ⟨K, hK⟩ := hunif (Metric.infDist (γ t) Km) hpos
          refine mem_iUnion.mpr ⟨K, mem_iInter₂.mpr fun k hk => ⟨ht, fun hmem => ?_⟩⟩
          have h1 : dist (f (φ k) t) (γ t) < Metric.infDist (γ t) Km := hK k hk t ht
          have heq : f (φ k) t = (seq (ψ k)).1.2 t := congrFun (hf_eq_seq (ψ k)) t
          rw [heq] at h1
          have h2 : Metric.infDist (γ t) Km ≤ dist (γ t) ((seq (ψ k)).1.2 t) :=
            Metric.infDist_le_dist_of_mem hmem
          rw [dist_comm] at h1
          linarith
        calc volume {t ∈ Icc 0 L | γ t ∉ Km}
            ≤ volume (⋃ K : ℕ, Am K) := measure_mono hinc
          _ = ⨆ K : ℕ, volume (Am K) := hmono.measure_iUnion
          _ ≤ ENNReal.ofReal (T (N + m)) := iSup_le fun K => by
              let K' := max K m
              have hm_le : m ≤ ψ K' := (le_max_right K m).trans (hψ_mono.id_le K')
              calc volume (Am K) ≤ volume (Am K') := measure_mono (hmono (le_max_left K m))
                _ ≤ volume (Em K') := measure_mono (Set.iInter₂_subset K' le_rfl)
                _ ≤ ENNReal.ofReal (T (N + m)) := hEm_le K' hm_le
      exact (measure_mono hsub_compl).trans hbad_m
    have htend0 : Tendsto (fun m => ENNReal.ofReal (T (N + m))) atTop (nhds 0) := by
      have h1 : Tendsto (fun m => T (N + m)) atTop (nhds 0) := by
        simpa only [Function.comp_def, add_comm] using hT_tend.comp (tendsto_add_atTop_nat N)
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp h1
    exact le_antisymm
      (ge_of_tendsto htend0 (eventually_atTop.mpr ⟨i + 1, fun m hm => hle_m m (by omega)⟩))
      zero_le
  exact ⟨N, φ, f, γ, hφ_mono, hφ_ge, hγ_lip, hγ0, hγL, hf_props, hunif, hnull⟩

/-! ### 4. Truncated distance upper bound `truncU p T A B ≤ M + 2 * δ` -/

theorem truncU_le_M_add_two_delta
    (p : ℕ → Plane)
    (hcov : ∀ x : Plane, ∃ i : ℕ, x ∈ Metric.closedBall (p i) 1)
    {A B : Plane} (hA : twice p A) (hB : twice p B)
    {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) :
    truncU p T A B ≤ (⨆ n : ℕ, setIntrinsicDist (avoidRange p n) A B).toReal + 2 * δ := by
  let M : ℝ := (⨆ n : ℕ, setIntrinsicDist (avoidRange p n) A B).toReal
  let L : ℝ := M + 2 * δ
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hL_nn : 0 ≤ L := by linarith
  by_contra hgt
  push Not at hgt
  obtain ⟨N, φ, f, γ, hφ_mono, _, hγ_lip, hγ0, hγL, hf_props, hunif, hnull⟩ :=
    exists_limit_curve_null_bad_times p hcov hA hB hδ
  obtain ⟨t₀, ht₀_mem, hmiss⟩ :=
    exists_missing_level_of_null_bad_times hcov hT.le hL_nn hγ_lip hnull hgt
  -- Sublevel and superlevel sets inside `twiceRegion p`.
  let U : Set Plane := {x ∈ twiceRegion p | truncU p T A x < t₀}
  let V : Set Plane := {x ∈ twiceRegion p | t₀ < truncU p T A x}
  let Lev : Set Plane := {x ∈ twiceRegion p | truncU p T A x = t₀}
  have hA_U : A ∈ U := by
    refine ⟨hA, ?_⟩
    have h0 : truncU p T A A = 0 := by
      unfold truncU
      have hd : intrinsicDist p A A = 0 := by
        rw [← setIntrinsicDist_twice_eq_intrinsicDist]; exact setIntrinsicDist_self hA
      simp [hd]
    rw [h0]; exact ht₀_mem.1
  have hB_V : B ∈ V := ⟨hB, ht₀_mem.2⟩
  have hU_ne : U.Nonempty := ⟨A, hA_U⟩
  have hV_ne : V.Nonempty := ⟨B, hB_V⟩
  -- Continuous separating function `sepFn z = infDist z U - infDist z V`.
  let sepFn : Plane → ℝ := fun z => Metric.infDist z U - Metric.infDist z V
  have hsep_cont : Continuous sepFn :=
    (Metric.continuous_infDist_pt U).sub (Metric.continuous_infDist_pt V)
  have hcont_u : ContinuousOn (truncU p T A) (twiceRegion p) :=
    continuousOn_truncU_twiceRegion hcov hT.le A
  have hnot_cl_V : ∀ z ∈ twiceRegion p, truncU p T A z < t₀ → z ∉ closure V := by
    intro z hz hlt hcl
    obtain ⟨seq, hseq_V, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hcl
    have htend := (hcont_u.continuousWithinAt hz).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_lim
        (Eventually.of_forall fun k => (hseq_V k).1))
    have hge : t₀ ≤ truncU p T A z := ge_of_tendsto htend (Eventually.of_forall fun k => (hseq_V k).2.le)
    linarith
  have hnot_cl_U : ∀ z ∈ twiceRegion p, t₀ < truncU p T A z → z ∉ closure U := by
    intro z hz hgt' hcl
    obtain ⟨seq, hseq_U, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hcl
    have htend := (hcont_u.continuousWithinAt hz).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_lim
        (Eventually.of_forall fun k => (hseq_U k).1))
    have hle : truncU p T A z ≤ t₀ := le_of_tendsto htend (Eventually.of_forall fun k => (hseq_U k).2.le)
    linarith
  have hsep_neg : ∀ z ∈ twiceRegion p, truncU p T A z < t₀ → sepFn z < 0 := by
    intro z hz hlt
    have h1 : Metric.infDist z U = 0 := Metric.infDist_zero_of_mem ⟨hz, hlt⟩
    have h2 : 0 < Metric.infDist z V :=
      (Metric.infDist_pos_iff_notMem_closure hV_ne).mp (hnot_cl_V z hz hlt)
    change Metric.infDist z U - Metric.infDist z V < 0
    linarith
  have hsep_pos : ∀ z ∈ twiceRegion p, t₀ < truncU p T A z → 0 < sepFn z := by
    intro z hz hgt'
    have h1 : 0 < Metric.infDist z U :=
      (Metric.infDist_pos_iff_notMem_closure hU_ne).mp (hnot_cl_U z hz hgt')
    have h2 : Metric.infDist z V = 0 := Metric.infDist_zero_of_mem ⟨hz, hgt'⟩
    change 0 < Metric.infDist z U - Metric.infDist z V
    linarith
  -- Big closed box `Q` containing `closedBall A (L + 2)`.
  let Q : Set Plane := {z : Plane | dist z A ≤ L + 2}
  let bdQ : Set Plane := {z : Plane | dist z A = L + 2}
  let K : Set Plane := (Q ∩ {z : Plane | sepFn z = 0}) ∪ bdQ
  have hK_compact : IsCompact K := by
    have hQ_cp : IsCompact Q := isCompact_closedBall A (L + 2)
    have h1 : IsCompact (Q ∩ {z : Plane | sepFn z = 0}) :=
      hQ_cp.of_isClosed_subset (isClosed_closedBall.inter (isClosed_eq hsep_cont continuous_const))
        inter_subset_left
    have h2 : IsCompact bdQ := isCompact_sphere A (L + 2)
    exact h1.union h2
  -- `K` blocks every continuous path from `A` to `B`.
  have hblock : BlocksPaths A B K := by
    intro σ
    by_cases hout : ∃ t : unitInterval, L + 2 ≤ dist (σ t) A
    · obtain ⟨t₁, ht₁⟩ := hout
      have h0 : dist (σ 0) A = 0 := by simp [dist_self]
      have hcont_d : Continuous (fun t : unitInterval => dist (σ t) A) :=
        σ.continuous.dist continuous_const
      obtain ⟨t, _, hdt⟩ := intermediate_value_Icc (show (0 : unitInterval) ≤ t₁ from t₁.2.1)
        hcont_d.continuousOn ⟨by linarith, ht₁⟩
      exact ⟨t, Or.inr hdt⟩
    · push Not at hout
      have hA_neg : sepFn (σ 0) < 0 := by simpa using hsep_neg A hA hA_U.2
      have hB_pos : 0 < sepFn (σ 1) := by simpa using hsep_pos B hB hB_V.2
      obtain ⟨t, _, hst⟩ := intermediate_value_Icc (show (0 : unitInterval) ≤ (1 : unitInterval) by norm_num)
        (hsep_cont.comp σ.continuous).continuousOn ⟨hA_neg.le, hB_pos.le⟩
      exact ⟨t, Or.inl ⟨(hout t).le, hst⟩⟩
  -- Minimal compact connected blocker `C ⊆ K`.
  obtain ⟨C, hC_sub_K, _, hC_compact, hC_conn, hC_block⟩ :=
    exists_minimal_compact_connected_blocker hK_compact hblock
  -- `K ∩ twiceRegion p` is contained in `L_Q := Q ∩ closure Lev`, disjoint from compact `γ '' Icc 0 L`.
  let G_img : Set Plane := γ '' Icc 0 L
  let L_Q : Set Plane := Q ∩ closure Lev
  have hG_compact : IsCompact G_img := isCompact_Icc.image hγ_lip.continuous
  have hLQ_compact : IsCompact L_Q :=
    (isCompact_closedBall A (L + 2)).of_isClosed_subset
      (isClosed_closedBall.inter isClosed_closure) inter_subset_left
  have hG_ne : G_img.Nonempty := ⟨γ 0, 0, ⟨le_rfl, hL_nn⟩, rfl⟩
  -- Choose `ρ > 0` such that `∀ z ∈ G_img, ∀ w ∈ L_Q, 2 * ρ ≤ dist z w`.
  have hρ_exists : ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ G_img, ∀ w ∈ L_Q, 2 * ρ ≤ dist z w := by
    by_cases hLQ_ne : L_Q.Nonempty
    · obtain ⟨z₀, hz₀, hmin⟩ :=
        hG_compact.exists_isMinOn hG_ne (Metric.continuous_infDist_pt L_Q).continuousOn
      have hnot : z₀ ∉ closure L_Q := by
        rw [hLQ_compact.isClosed.closure_eq]
        intro hmem
        have h := Set.eq_empty_iff_forall_notMem.mp hmiss z₀
        exact h ⟨hz₀, hmem.2⟩
      have hd_pos : 0 < Metric.infDist z₀ L_Q :=
        (Metric.infDist_pos_iff_notMem_closure hLQ_ne).mp hnot
      exact ⟨Metric.infDist z₀ L_Q / 2, by linarith, fun z hz w hw => by
        have := (hmin hz).trans (Metric.infDist_le_dist_of_mem hw)
        linarith⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hLQ_ne
      exact ⟨1 / 2, by norm_num, fun _ _ w hw => by rw [hLQ_ne] at hw; exact hw.elim⟩
  obtain ⟨ρ, hρ_pos, hρ_sep⟩ := hρ_exists
  -- Cap `ρ` at `1 / 2` so `closedBall z_k ρ ⊆ Q` whenever `z_k ∈ closedBall A L`.
  let ρ' : ℝ := min ρ (1 / 2)
  have hρ'_pos : 0 < ρ' := lt_min hρ_pos (by norm_num)
  have hρ'_le_ρ : ρ' ≤ ρ := min_le_left _ _
  have hρ'_le_half : ρ' ≤ 1 / 2 := min_le_right _ _
  -- From uniform convergence, pick `K₀` so `∀ k ≥ K₀, ∀ t ∈ [0, L], dist (f (φ k) t) (γ t) < ρ'`.
  obtain ⟨K₀, hK₀⟩ := hunif ρ' hρ'_pos
  -- For every `k ≥ K₀`, construct a large connected subset of `S_{i_k}` inside `closedBall A (L + ρ')`.
  have hlarge : ∀ k ≥ K₀, ∃ i : ℕ, φ k ≤ i ∧
      ∃ Kk : Set Plane, IsConnected Kk ∧
        Kk ⊆ {x : Plane | singlyCovered p i x} ∩ closedBall A (L + ρ') ∧
        ∃ x ∈ Kk, ∃ y ∈ Kk, ρ' ≤ dist x y := by
    intro k hk
    -- Convert `f (φ k)` to a continuous `Path A B` to hit `C`.
    have hfk := hf_props k
    have hfk_cont : Continuous (fun t : unitInterval => f (φ k) (L * (t : ℝ))) :=
      hfk.1.continuousOn.comp_continuous (continuous_const.mul continuous_subtype_val)
        (fun t => ⟨mul_nonneg hL_nn t.2.1, by nlinarith [t.2.2]⟩)
    let σk : Path A B :=
      { toFun := fun t => f (φ k) (L * (t : ℝ))
        continuous_toFun := hfk_cont
        source' := by simp [hfk.2.1]
        target' := by simp; exact hfk.2.2.1 }
    obtain ⟨tk, htk_C⟩ := hC_block σk
    let t_real : ℝ := L * (tk : ℝ)
    have ht_real_mem : t_real ∈ Icc 0 L :=
      ⟨mul_nonneg hL_nn tk.2.1, by nlinarith [tk.2.2]⟩
    let zk : Plane := f (φ k) t_real
    have hzk_C : zk ∈ C := htk_C
    have hzk_avoid : zk ∈ avoidRange p (φ k) := (hfk.2.2.2 t_real ht_real_mem).1
    have hzk_ball : zk ∈ closedBall A L := (hfk.2.2.2 t_real ht_real_mem).2
    -- `C ∩ closedBall zk ρ' ⊆ singleRegion p`.
    have hball_single : C ∩ closedBall zk ρ' ⊆ singleRegion p := by
      rintro w ⟨hwC, hw_ball⟩ htw
      have hdist_wA : dist w A ≤ L + ρ' := by
        linarith [dist_triangle w zk A, Metric.mem_closedBall.mp hw_ball,
          Metric.mem_closedBall.mp hzk_ball]
      have hwK : w ∈ K := hC_sub_K hwC
      have hw_sep : sepFn w = 0 := by
        rcases hwK with ⟨_, hs⟩ | hbd
        · exact hs
        · change dist w A = L + 2 at hbd; linarith
      have hw_lev : w ∈ Lev := by
        refine ⟨htw, ?_⟩
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt'
        · exact (hsep_neg w htw hlt).ne hw_sep
        · exact (hsep_pos w htw hgt').ne' hw_sep
      have hw_LQ : w ∈ L_Q := ⟨by change dist w A ≤ L + 2; linarith, subset_closure hw_lev⟩
      have h1 : 2 * ρ ≤ dist (γ t_real) w := hρ_sep (γ t_real) ⟨t_real, ht_real_mem, rfl⟩ w hw_LQ
      have h2 : dist zk (γ t_real) < ρ' := hK₀ k hk t_real ht_real_mem
      have h3 : dist w zk ≤ ρ' := Metric.mem_closedBall.mp hw_ball
      have h4 : dist (γ t_real) w ≤ dist (γ t_real) zk + dist zk w := dist_triangle _ _ _
      rw [dist_comm (γ t_real) zk] at h4
      rw [dist_comm zk w] at h4
      linarith
    -- `C` cannot lie wholly inside `closedBall zk ρ'`.
    have hnot_sub : ∃ q ∈ C, ρ' < dist q zk := by
      by_contra hno
      push Not at hno
      have hC_single : C ⊆ singleRegion p := fun w hw =>
        hball_single ⟨hw, Metric.mem_closedBall.mpr (hno w hw)⟩
      obtain ⟨i, hi⟩ := compact_connected_subset_singlyCovered_single p hcov hC_compact hC_conn hC_single
      exact singlyCovered_not_blocksPaths p i hi hA hB hC_block
    -- Boundary-bump `C` at `zk` with radius `ρ'`.
    obtain ⟨_, hKk_cp, hKk_conn, hKk_sub, wk, hwk_Kk, hwk_dist⟩ :=
      connectedComponent_hits_sphere hC_compact hC_conn hzk_C hρ'_pos hnot_sub
    let Kk : Set Plane := connectedComponentIn (C ∩ closedBall zk ρ') zk
    have hKk_single : Kk ⊆ singleRegion p := hKk_sub.trans hball_single
    obtain ⟨i, hi⟩ :=
      compact_connected_subset_singlyCovered_single p hcov hKk_cp hKk_conn hKk_single
    have hzk_Kk : zk ∈ Kk := mem_connectedComponentIn ⟨hzk_C, mem_closedBall_self hρ'_pos.le⟩
    have hφ_le_i : φ k ≤ i := by
      by_contra hlt
      push Not at hlt
      exact hzk_avoid i (Finset.mem_range.mpr hlt) (hi hzk_Kk)
    have hKk_win : Kk ⊆ {x : Plane | singlyCovered p i x} ∩ closedBall A (L + ρ') := by
      intro w hw
      refine ⟨hi hw, ?_⟩
      rw [Metric.mem_closedBall]
      linarith [dist_triangle w zk A, Metric.mem_closedBall.mp (hKk_sub hw).2,
        Metric.mem_closedBall.mp hzk_ball]
    exact ⟨i, hφ_le_i, Kk, hKk_conn, hKk_win, zk, hzk_Kk, wk, hwk_Kk, by rw [dist_comm]; exact hwk_dist.ge⟩
  choose idx hidx_ge hidx_large using fun m : ℕ => hlarge (K₀ + m) (Nat.le_add_right K₀ m)
  have hfin := finite_large_connected_singlyCovered p hcov A (L + ρ') ρ' hρ'_pos
  have hinf : Set.Infinite {i : ℕ | ∃ Kk : Set Plane, IsConnected Kk ∧
      Kk ⊆ {x : Plane | singlyCovered p i x} ∩ closedBall A (L + ρ') ∧
      ∃ x ∈ Kk, ∃ y ∈ Kk, ρ' ≤ dist x y} := by
    refine Set.infinite_of_not_bddAbove ?_
    rintro ⟨B_bd, hB_bd⟩
    have hle : φ (K₀ + (B_bd + 1)) ≤ B_bd :=
      (hidx_ge (B_bd + 1)).trans (hB_bd (hidx_large (B_bd + 1)))
    have hge : B_bd + 1 ≤ φ (K₀ + (B_bd + 1)) :=
      (Nat.le_add_left _ K₀).trans (hφ_mono.id_le _)
    omega
  exact hinf hfin

/-! ### 5. Independent Theorem 2: `IntrinsicDistLimitStatement` -/

theorem intrinsic_dist_limit : IntrinsicDistLimitStatement := by
  intro p hcov A B hA hB
  apply le_antisymm _ (iSup_avoidRange_le_twiceRegion p A B)
  rw [setIntrinsicDist_twice_eq_intrinsicDist]
  let S : ℝ≥0∞ := ⨆ n : ℕ, setIntrinsicDist (avoidRange p n) A B
  have hS_fin : S ≠ ⊤ := (iSup_avoidRange_lt_top p hcov hA hB).ne
  let M : ℝ := S.toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hM_eq : ENNReal.ofReal M = S := ENNReal.ofReal_toReal hS_fin
  -- First show `min (ofReal T) (intrinsicDist p A B) ≤ S` for every `T > 0`.
  have htrunc_le : ∀ T : ℝ, 0 < T → min (ENNReal.ofReal T) (intrinsicDist p A B) ≤ S := by
    intro T hT
    have hreal : truncU p T A B ≤ M := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have := truncU_le_M_add_two_delta p hcov hA hB hT (half_pos hε)
      linarith
    have hfin_lhs : min (ENNReal.ofReal T) (intrinsicDist p A B) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _)
    rw [← ENNReal.ofReal_toReal hfin_lhs, ← hM_eq]
    exact ENNReal.ofReal_le_ofReal hreal
  -- Let `T = M + 1 > 0`: then `min (ofReal (M + 1)) d ≤ ofReal M` forces `d ≤ ofReal M = S`.
  have h1 := htrunc_le (M + 1) (by linarith)
  rw [← hM_eq] at h1
  rcases le_total (ENNReal.ofReal (M + 1)) (intrinsicDist p A B) with hle | hle
  · rw [min_eq_left hle] at h1
    have hcontra : M + 1 ≤ M := (ENNReal.ofReal_le_ofReal_iff hM_nn).mp h1
    linarith
  · rw [min_eq_right hle] at h1
    exact h1.trans_eq hM_eq

end FejesToth
