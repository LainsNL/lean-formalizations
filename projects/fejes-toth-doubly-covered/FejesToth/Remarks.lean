module

public import FejesToth.Reference
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# Auxiliary Theorems for Fejes Tóth's Doubly Covered Region Theorem

This module proves two self-contained auxiliary results building on `FejesToth.Reference`:

1. **Uncountable non-locally-finite counterexample** (`non_locally_finite_counterexample`):
   The family of closed unit disks centered at `{ c : Plane | c 0 < -1 ∨ 1 ≤ c 0 }`
   covers the entire plane, has doubly covered region `{ x : Plane | x 0 ≠ 0 }`,
   and admits no continuous path inside the doubly covered region crossing the line `x 0 = 0`.

2. **Square-lattice covering infrastructure** (`sqLattice_*`):
   The lattice `√2 • ℤ²` yields a locally finite covering of the plane by closed unit disks
   whose triple intersections occur solely at fundamental square centers `((m + 1/2)√2, (n + 1/2)√2)`.
   This also certifies that the hypotheses of `FejesToth.MainStatement` are non-vacuously realizable
   (`sqLattice_exists_realizable`).
-/

namespace FejesToth.Remarks

open Set Metric

/-! ### Basic plane helpers -/

/-- Construct a point in `Plane = EuclideanSpace ℝ (Fin 2)` from its two coordinates. -/
def mkPlane (a b : ℝ) : Plane :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b]

@[simp] lemma mkPlane_zero (a b : ℝ) : mkPlane a b 0 = a := rfl
@[simp] lemma mkPlane_one (a b : ℝ) : mkPlane a b 1 = b := rfl

/-- Squared Euclidean distance on `Plane` in coordinates. -/
lemma dist_sq_eq (x y : Plane) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- Characterization of membership in a closed unit disk on `Plane`. -/
lemma mem_closedBall_one_iff (x y : Plane) :
    x ∈ Metric.closedBall y 1 ↔ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 ≤ 1 := by
  rw [Metric.mem_closedBall, ← dist_sq_eq]
  constructor
  · intro h
    have h0 : 0 ≤ dist x y := dist_nonneg
    nlinarith
  · intro h
    have h0 : 0 ≤ dist x y := dist_nonneg
    nlinarith

/-- Coordinate bound from an upper bound on Euclidean distance. -/
lemma abs_coord_le_of_dist_le {x y : Plane} {r : ℝ} (hr : 0 ≤ r)
    (h : dist x y ≤ r) (i : Fin 2) : |x i - y i| ≤ r := by
  have hsq : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 ≤ r ^ 2 := by
    rw [← dist_sq_eq]
    have h0 : 0 ≤ dist x y := dist_nonneg
    nlinarith
  fin_cases i
  · change |x 0 - y 0| ≤ r
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x 1 - y 1)], by nlinarith [sq_nonneg (x 1 - y 1)]⟩
  · change |x 1 - y 1| ≤ r
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x 0 - y 0)], by nlinarith [sq_nonneg (x 0 - y 0)]⟩

/-! ### 1. Non-locally-finite uncountable counterexample -/

/-- Index set of disk centers `{ c : Plane | c 0 < -1 ∨ 1 ≤ c 0 }`. -/
abbrev NonLFIdx : Type := { c : Plane // c 0 < -1 ∨ 1 ≤ c 0 }

/-- Center map for the non-locally-finite counterexample. -/
def nonLFCenters (i : NonLFIdx) : Plane := i.1

/-- The family of unit disks centered at `NonLFIdx` covers the entire plane. -/
theorem nonLF_covers :
    ∀ x : Plane, ∃ i : NonLFIdx, x ∈ Metric.closedBall (nonLFCenters i) 1 := by
  intro x
  by_cases hx : x 0 < 0
  · refine ⟨⟨mkPlane (x 0 - 1) (x 1), Or.inl (by simp; linarith)⟩, ?_⟩
    rw [mem_closedBall_one_iff]
    simp [nonLFCenters]
  · refine ⟨⟨mkPlane (x 0 + 1) (x 1), Or.inr (by simp; linarith)⟩, ?_⟩
    rw [mem_closedBall_one_iff]
    simp [nonLFCenters]

/-- A point is doubly covered by `nonLFCenters` if and only if its first coordinate is nonzero. -/
theorem nonLF_twice_iff :
    ∀ x : Plane, twice nonLFCenters x ↔ x 0 ≠ 0 := by
  intro x
  constructor
  · rintro ⟨i, j, hij, hi, hj⟩ hx0
    have h_eq : ∀ k : NonLFIdx, x ∈ Metric.closedBall (nonLFCenters k) 1 →
        k.1 = mkPlane 1 (x 1) := by
      intro k hk
      rw [mem_closedBall_one_iff] at hk
      simp only [nonLFCenters, hx0, zero_sub, neg_sq] at hk
      rcases k.2 with hkL | hkR
      · nlinarith [sq_nonneg (x 1 - k.1 1)]
      · have h0 : k.1 0 = 1 := by nlinarith [sq_nonneg (x 1 - k.1 1)]
        have h1 : k.1 1 = x 1 := by nlinarith [sq_nonneg (x 1 - k.1 1)]
        ext idx
        fin_cases idx
        · simp [h0]
        · simp [h1]
    exact hij (Subtype.ext ((h_eq i hi).trans (h_eq j hj).symm))
  · intro hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · by_cases hlt : x 0 < -1
      · refine ⟨⟨mkPlane (x 0) (x 1), Or.inl (by simp [hlt])⟩,
                ⟨mkPlane (x 0 - 1 / 2) (x 1), Or.inl (by simp; linarith)⟩, ?_, ?_, ?_⟩
        · intro heq
          have h0 : x 0 = x 0 - 1 / 2 := by
            have := congrArg (fun k : NonLFIdx => k.1 0) heq
            simpa using this
          linarith
        · rw [mem_closedBall_one_iff]; simp [nonLFCenters]
        · rw [mem_closedBall_one_iff]; simp [nonLFCenters]; norm_num
      · push_neg at hlt
        refine ⟨⟨mkPlane (x 0 - 1) (x 1), Or.inl (by simp; linarith)⟩,
                ⟨mkPlane (x 0 / 2 - 1) (x 1), Or.inl (by simp; linarith)⟩, ?_, ?_, ?_⟩
        · intro heq
          have h0 : x 0 - 1 = x 0 / 2 - 1 := by
            have := congrArg (fun k : NonLFIdx => k.1 0) heq
            simpa using this
          linarith
        · rw [mem_closedBall_one_iff]; simp [nonLFCenters]
        · rw [mem_closedBall_one_iff]; simp only [nonLFCenters, mkPlane_zero, mkPlane_one, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]; nlinarith
    · by_cases hge : 1 ≤ x 0
      · refine ⟨⟨mkPlane (x 0) (x 1), Or.inr (by simp [hge])⟩,
                ⟨mkPlane (x 0 + 1 / 2) (x 1), Or.inr (by simp; linarith)⟩, ?_, ?_, ?_⟩
        · intro heq
          have h0 : x 0 = x 0 + 1 / 2 := by
            have := congrArg (fun k : NonLFIdx => k.1 0) heq
            simpa using this
          linarith
        · rw [mem_closedBall_one_iff]; simp [nonLFCenters]
        · rw [mem_closedBall_one_iff]; simp [nonLFCenters]; norm_num
      · push_neg at hge
        refine ⟨⟨mkPlane (x 0 + 1) (x 1), Or.inr (by simp; linarith)⟩,
                ⟨mkPlane (x 0 / 2 + 1) (x 1), Or.inr (by simp; linarith)⟩, ?_, ?_, ?_⟩
        · intro heq
          have h0 : x 0 + 1 = x 0 / 2 + 1 := by
            have := congrArg (fun k : NonLFIdx => k.1 0) heq
            simpa using this
          linarith
        · rw [mem_closedBall_one_iff]; simp [nonLFCenters]
        · rw [mem_closedBall_one_iff]; simp only [nonLFCenters, mkPlane_zero, mkPlane_one, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]; nlinarith

/-- No continuous path inside the doubly covered region connects opposite sides of `x 0 = 0`. -/
theorem nonLF_no_path (A B : Plane) (hA : A 0 < 0) (hB : 0 < B 0) :
    ¬ ∃ γ : Path A B, ∀ t : unitInterval, twice nonLFCenters (γ t) := by
  rintro ⟨γ, hγ⟩
  let f : ℝ → ℝ := fun t => (γ.extend t) 0
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1) :=
    ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp γ.continuous_extend).continuousOn
  have hf0 : f 0 = A 0 := by simp [f]
  have hf1 : f 1 = B 0 := by simp [f]
  have hmem : (0 : ℝ) ∈ Set.Icc (f 0) (f 1) := by
    rw [hf0, hf1]
    exact ⟨hA.le, hB.le⟩
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hf_cont hmem
  have hne : (γ ⟨t, ht⟩) 0 ≠ 0 := (nonLF_twice_iff (γ ⟨t, ht⟩)).mp (hγ ⟨t, ht⟩)
  have heq : (γ ⟨t, ht⟩) 0 = 0 := by
    have : γ.extend t = γ ⟨t, ht⟩ := Path.extend_apply γ ht
    simpa [f, this] using hft
  exact hne heq

/-- Complete statement of the non-locally-finite counterexample. -/
theorem non_locally_finite_counterexample :
    (∀ x : Plane, ∃ i : NonLFIdx, x ∈ Metric.closedBall (nonLFCenters i) 1) ∧
    (∀ x : Plane, twice nonLFCenters x ↔ x 0 ≠ 0) ∧
    (∀ A B : Plane, A 0 < 0 → 0 < B 0 →
      ¬ ∃ γ : Path A B, ∀ t : unitInterval, twice nonLFCenters (γ t)) :=
  ⟨nonLF_covers, nonLF_twice_iff, nonLF_no_path⟩

/-- The index set `NonLFIdx` is uncountable (proved directly by nested closed intervals). -/
theorem nonLF_uncountable : Uncountable NonLFIdx := by
  have : Nonempty NonLFIdx := ⟨⟨mkPlane 1 0, Or.inr (by simp)⟩⟩
  refine ⟨fun hcount => ?_⟩
  obtain ⟨g, hg⟩ := exists_surjective_nat NonLFIdx
  let h : ℕ → ℝ := fun n => (g n).1 1
  have hh_surj : Function.Surjective h := by
    intro y
    obtain ⟨n, hn⟩ := hg ⟨mkPlane 1 y, Or.inr (by simp)⟩
    exact ⟨n, by simp [h, hn]⟩
  let step : ℕ → ℝ × ℝ := fun n =>
    Nat.rec (0, 1) (fun k p =>
      let m₁ := (2 * p.1 + p.2) / 3
      let m₂ := (p.1 + 2 * p.2) / 3
      if h k ≤ (p.1 + p.2) / 2 then (m₂, p.2) else (p.1, m₁)) n
  have hstep_lt : ∀ n, (step n).1 < (step n).2 := by
    intro n
    induction n with
    | zero => norm_num [step]
    | succ k ih =>
      simp only [step, Nat.rec_add_one]
      split_ifs <;> linarith
  have hstep_mono_l : Monotone (fun n => (step n).1) := by
    refine monotone_nat_of_le_succ fun k => ?_
    have ih := hstep_lt k
    simp only [step, Nat.rec_add_one]
    split_ifs <;> linarith
  have hstep_anti_r : Antitone (fun n => (step n).2) := by
    refine antitone_nat_of_succ_le fun k => ?_
    have ih := hstep_lt k
    simp only [step, Nat.rec_add_one]
    split_ifs <;> linarith
  have hle_all : ∀ m n, (step m).1 ≤ (step n).2 := by
    intro m n
    rcases le_total m n with hmn | hnm
    · exact le_trans (hstep_mono_l hmn) (hstep_lt n).le
    · exact le_trans (hstep_lt m).le (hstep_anti_r hnm)
  have hbdd : BddAbove (Set.range fun n => (step n).1) :=
    ⟨(step 0).2, by rintro _ ⟨m, rfl⟩; exact hle_all m 0⟩
  let y : ℝ := sSup (Set.range fun n => (step n).1)
  have hy_mem : ∀ n, (step n).1 ≤ y ∧ y ≤ (step n).2 := fun n =>
    ⟨le_csSup hbdd ⟨n, rfl⟩, csSup_le ⟨(step 0).1, 0, rfl⟩ (by rintro _ ⟨m, rfl⟩; exact hle_all m n)⟩
  obtain ⟨n, hn⟩ := hh_surj y
  have hnot := hy_mem (n + 1)
  have hlt := hstep_lt n
  simp only [step, Nat.rec_add_one] at hnot
  split_ifs at hnot with hc
  · linarith
  · linarith

/-- The unit disk family `nonLFCenters` is not locally finite. -/
theorem nonLF_not_locallyFinite :
    ¬ LocallyFinite (fun i : NonLFIdx => Metric.closedBall (nonLFCenters i) 1) := by
  intro hlf
  obtain ⟨U, hU, hfin⟩ := hlf (mkPlane 1 0)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  let g : ℕ → NonLFIdx := fun n =>
    ⟨mkPlane (1 + ε / ((n : ℝ) + 2)) 0, Or.inr (by simp; positivity)⟩
  have hg_inj : Function.Injective g := by
    intro m n h
    have h0 : 1 + ε / ((m : ℝ) + 2) = 1 + ε / ((n : ℝ) + 2) := by
      have := congrArg (fun k : NonLFIdx => k.1 0) h
      simpa [g] using this
    have hdiv : ε / ((m : ℝ) + 2) = ε / ((n : ℝ) + 2) := by linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hmn : ((m : ℝ) + 2) = ((n : ℝ) + 2) := by
      have := (div_eq_div_iff hm_pos.ne' hn_pos.ne').mp hdiv
      nlinarith
    have : (m : ℝ) = (n : ℝ) := by linarith
    exact_mod_cast this
  have hsub : Set.range g ⊆ {i : NonLFIdx | (Metric.closedBall (nonLFCenters i) 1 ∩ U).Nonempty} := by
    rintro _ ⟨n, rfl⟩
    refine ⟨mkPlane (1 + ε / ((n : ℝ) + 2)) 0, ?_, hball ?_⟩
    · rw [mem_closedBall_one_iff]; simp [nonLFCenters, g]
    · rw [Metric.mem_ball]
      have hsq : dist (mkPlane (1 + ε / ((n : ℝ) + 2)) 0) (mkPlane 1 0) ^ 2 =
          (ε / ((n : ℝ) + 2)) ^ 2 := by
        rw [dist_sq_eq]; simp
      have hpos_d : 0 ≤ dist (mkPlane (1 + ε / ((n : ℝ) + 2)) 0) (mkPlane 1 0) := dist_nonneg
      have hdiv_nn : 0 ≤ ε / ((n : ℝ) + 2) := by positivity
      have hlt : ε / ((n : ℝ) + 2) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      nlinarith [hsq, hpos_d, hdiv_nn, hlt]
  exact (Set.infinite_range_of_injective hg_inj) (hfin.subset hsub)


/-! ### 2. The `√2 · ℤ²` square-lattice covering infrastructure -/

/-- Lattice point map `(m, n) ↦ (√2 · m, √2 · n)`. -/
noncomputable def sqLattice (k : ℤ × ℤ) : Plane :=
  mkPlane (Real.sqrt 2 * (k.1 : ℝ)) (Real.sqrt 2 * (k.2 : ℝ))

@[simp] lemma sqLattice_zero (k : ℤ × ℤ) : sqLattice k 0 = Real.sqrt 2 * (k.1 : ℝ) := rfl
@[simp] lemma sqLattice_one (k : ℤ × ℤ) : sqLattice k 1 = Real.sqrt 2 * (k.2 : ℝ) := rfl

private lemma sqrt_two_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
private lemma sqrt_two_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private lemma floor_half_sq_le (t : ℝ) : (t - (⌊t + 1 / 2⌋ : ℝ)) ^ 2 ≤ 1 / 4 := by
  have h1 : (⌊t + 1 / 2⌋ : ℝ) ≤ t + 1 / 2 := Int.floor_le (t + 1 / 2)
  have h2 : t + 1 / 2 < (⌊t + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one (t + 1 / 2)
  nlinarith

/-- The closed unit disks centered at `sqLattice` cover the entire plane. -/
theorem sqLattice_covers :
    ∀ x : Plane, ∃ k : ℤ × ℤ, x ∈ Metric.closedBall (sqLattice k) 1 := by
  intro x
  set s := Real.sqrt 2
  have hs_ne : s ≠ 0 := sqrt_two_pos.ne'
  have hs2 : s ^ 2 = 2 := sqrt_two_sq
  let m : ℤ := ⌊x 0 / s + 1 / 2⌋
  let n : ℤ := ⌊x 1 / s + 1 / 2⌋
  refine ⟨(m, n), ?_⟩
  rw [mem_closedBall_one_iff]
  have hm : (x 0 - s * (m : ℝ)) ^ 2 ≤ 1 / 2 := by
    have h := floor_half_sq_le (x 0 / s)
    have hfac : x 0 - s * (m : ℝ) = s * (x 0 / s - (m : ℝ)) := by field_simp [hs_ne]
    rw [hfac, mul_pow, hs2]
    linarith
  have hn : (x 1 - s * (n : ℝ)) ^ 2 ≤ 1 / 2 := by
    have h := floor_half_sq_le (x 1 / s)
    have hfac : x 1 - s * (n : ℝ) = s * (x 1 / s - (n : ℝ)) := by field_simp [hs_ne]
    rw [hfac, mul_pow, hs2]
    linarith
  simp only [sqLattice_zero, sqLattice_one]
  linarith

/-- The family of closed unit disks centered at `sqLattice` is locally finite. -/
theorem sqLattice_locallyFinite :
    LocallyFinite (fun k : ℤ × ℤ => Metric.closedBall (sqLattice k) 1) := by
  intro x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩
  set s := Real.sqrt 2
  have hs_pos : 0 < s := sqrt_two_pos
  let S₁ : Set ℤ := Set.Icc ⌈(x 0 - 2) / s⌉ ⌊(x 0 + 2) / s⌋
  let S₂ : Set ℤ := Set.Icc ⌈(x 1 - 2) / s⌉ ⌊(x 1 + 2) / s⌋
  have hfin : (S₁ ×ˢ S₂).Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  refine hfin.subset ?_
  intro k hk
  rcases hk with ⟨y, hy_ball, hy_open⟩
  have hdist : dist (sqLattice k) x ≤ 2 := by
    calc dist (sqLattice k) x
        ≤ dist (sqLattice k) y + dist y x := dist_triangle _ _ _
      _ = dist y (sqLattice k) + dist y x := by rw [dist_comm (sqLattice k) y]
      _ ≤ 1 + 1 := add_le_add (Metric.mem_closedBall.mp hy_ball) (Metric.mem_ball.mp hy_open).le
      _ = 2 := by norm_num
  have h0 : |s * (k.1 : ℝ) - x 0| ≤ 2 := by
    simpa [sqLattice_zero] using abs_coord_le_of_dist_le (by norm_num) hdist 0
  have h1 : |s * (k.2 : ℝ) - x 1| ≤ 2 := by
    simpa [sqLattice_one] using abs_coord_le_of_dist_le (by norm_num) hdist 1
  have hb0 := abs_le.mp h0
  have hb1 := abs_le.mp h1
  constructor
  · exact ⟨Int.ceil_le.mpr ((div_le_iff₀ hs_pos).mpr (by linarith)),
           Int.le_floor.mpr ((le_div_iff₀ hs_pos).mpr (by linarith))⟩
  · exact ⟨Int.ceil_le.mpr ((div_le_iff₀ hs_pos).mpr (by linarith)),
           Int.le_floor.mpr ((le_div_iff₀ hs_pos).mpr (by linarith))⟩

private lemma int_diff_le_one_of_sq_le_half {u : ℝ} {a b : ℤ}
    (ha : (u - (a : ℝ)) ^ 2 ≤ 1 / 2) (hb : (u - (b : ℝ)) ^ 2 ≤ 1 / 2) :
    a ≤ b + 1 ∧ b ≤ a + 1 := by
  have hdiff_sq : ((a : ℝ) - (b : ℝ)) ^ 2 ≤ 2 := by
    nlinarith [sq_nonneg ((u - (b : ℝ)) + (u - (a : ℝ)))]
  have hlt : -2 < (a : ℝ) - (b : ℝ) ∧ (a : ℝ) - (b : ℝ) < 2 := by
    constructor <;> nlinarith
  have hlt_int : (-2 : ℤ) < a - b ∧ a - b < 2 := by
    constructor
    · exact_mod_cast hlt.1
    · exact_mod_cast hlt.2
  omega

private lemma three_in_square_has_diag {m n : ℤ} {k₁ k₂ k₃ : ℤ × ℤ}
    (h12 : k₁ ≠ k₂) (h13 : k₁ ≠ k₃) (h23 : k₂ ≠ k₃)
    (hk1 : (k₁.1 = m ∨ k₁.1 = m + 1) ∧ (k₁.2 = n ∨ k₁.2 = n + 1))
    (hk2 : (k₂.1 = m ∨ k₂.1 = m + 1) ∧ (k₂.2 = n ∨ k₂.2 = n + 1))
    (hk3 : (k₃.1 = m ∨ k₃.1 = m + 1) ∧ (k₃.2 = n ∨ k₃.2 = n + 1)) :
    (((m, n) = k₁ ∨ (m, n) = k₂ ∨ (m, n) = k₃) ∧
     ((m + 1, n + 1) = k₁ ∨ (m + 1, n + 1) = k₂ ∨ (m + 1, n + 1) = k₃)) ∨
    (((m + 1, n) = k₁ ∨ (m + 1, n) = k₂ ∨ (m + 1, n) = k₃) ∧
     ((m, n + 1) = k₁ ∨ (m, n + 1) = k₂ ∨ (m, n + 1) = k₃)) := by
  have no_three_same_fst : ∀ c : ℤ, ¬ (k₁.1 = c ∧ k₂.1 = c ∧ k₃.1 = c) := by
    intro c ⟨e1, e2, e3⟩
    rcases hk1.2 with y1 | y1 <;> rcases hk2.2 with y2 | y2 <;> rcases hk3.2 with y3 | y3
    · exact h12 (Prod.ext (e1.trans e2.symm) (y1.trans y2.symm))
    · exact h12 (Prod.ext (e1.trans e2.symm) (y1.trans y2.symm))
    · exact h13 (Prod.ext (e1.trans e3.symm) (y1.trans y3.symm))
    · exact h23 (Prod.ext (e2.trans e3.symm) (y2.trans y3.symm))
    · exact h23 (Prod.ext (e2.trans e3.symm) (y2.trans y3.symm))
    · exact h13 (Prod.ext (e1.trans e3.symm) (y1.trans y3.symm))
    · exact h12 (Prod.ext (e1.trans e2.symm) (y1.trans y2.symm))
    · exact h12 (Prod.ext (e1.trans e2.symm) (y1.trans y2.symm))
  have no_three_same_snd : ∀ c : ℤ, ¬ (k₁.2 = c ∧ k₂.2 = c ∧ k₃.2 = c) := by
    intro c ⟨e1, e2, e3⟩
    rcases hk1.1 with x1 | x1 <;> rcases hk2.1 with x2 | x2 <;> rcases hk3.1 with x3 | x3
    · exact h12 (Prod.ext (x1.trans x2.symm) (e1.trans e2.symm))
    · exact h12 (Prod.ext (x1.trans x2.symm) (e1.trans e2.symm))
    · exact h13 (Prod.ext (x1.trans x3.symm) (e1.trans e3.symm))
    · exact h23 (Prod.ext (x2.trans x3.symm) (e2.trans e3.symm))
    · exact h23 (Prod.ext (x2.trans x3.symm) (e2.trans e3.symm))
    · exact h13 (Prod.ext (x1.trans x3.symm) (e1.trans e3.symm))
    · exact h12 (Prod.ext (x1.trans x2.symm) (e1.trans e2.symm))
    · exact h12 (Prod.ext (x1.trans x2.symm) (e1.trans e2.symm))
  by_cases h00 : (m, n) = k₁ ∨ (m, n) = k₂ ∨ (m, n) = k₃
  · by_cases h11 : (m + 1, n + 1) = k₁ ∨ (m + 1, n + 1) = k₂ ∨ (m + 1, n + 1) = k₃
    · exact Or.inl ⟨h00, h11⟩
    · right
      constructor
      · by_contra h10
        apply no_three_same_fst m
        refine ⟨?_, ?_, ?_⟩
        · rcases hk1.1 with x1 | x1
          · exact x1
          · rcases hk1.2 with y1 | y1
            · exact absurd (Or.inl (Prod.ext x1.symm y1.symm)) h10
            · exact absurd (Or.inl (Prod.ext x1.symm y1.symm)) h11
        · rcases hk2.1 with x2 | x2
          · exact x2
          · rcases hk2.2 with y2 | y2
            · exact absurd (Or.inr (Or.inl (Prod.ext x2.symm y2.symm))) h10
            · exact absurd (Or.inr (Or.inl (Prod.ext x2.symm y2.symm))) h11
        · rcases hk3.1 with x3 | x3
          · exact x3
          · rcases hk3.2 with y3 | y3
            · exact absurd (Or.inr (Or.inr (Prod.ext x3.symm y3.symm))) h10
            · exact absurd (Or.inr (Or.inr (Prod.ext x3.symm y3.symm))) h11
      · by_contra h01
        apply no_three_same_snd n
        refine ⟨?_, ?_, ?_⟩
        · rcases hk1.2 with y1 | y1
          · exact y1
          · rcases hk1.1 with x1 | x1
            · exact absurd (Or.inl (Prod.ext x1.symm y1.symm)) h01
            · exact absurd (Or.inl (Prod.ext x1.symm y1.symm)) h11
        · rcases hk2.2 with y2 | y2
          · exact y2
          · rcases hk2.1 with x2 | x2
            · exact absurd (Or.inr (Or.inl (Prod.ext x2.symm y2.symm))) h01
            · exact absurd (Or.inr (Or.inl (Prod.ext x2.symm y2.symm))) h11
        · rcases hk3.2 with y3 | y3
          · exact y3
          · rcases hk3.1 with x3 | x3
            · exact absurd (Or.inr (Or.inr (Prod.ext x3.symm y3.symm))) h01
            · exact absurd (Or.inr (Or.inr (Prod.ext x3.symm y3.symm))) h11
  · right
    constructor
    · by_contra h10
      apply no_three_same_snd (n + 1)
      refine ⟨?_, ?_, ?_⟩
      · rcases hk1.2 with y1 | y1
        · rcases hk1.1 with x1 | x1
          · exact absurd (Or.inl (Prod.ext x1.symm y1.symm)) h00
          · exact absurd (Or.inl (Prod.ext x1.symm y1.symm)) h10
        · exact y1
      · rcases hk2.2 with y2 | y2
        · rcases hk2.1 with x2 | x2
          · exact absurd (Or.inr (Or.inl (Prod.ext x2.symm y2.symm))) h00
          · exact absurd (Or.inr (Or.inl (Prod.ext x2.symm y2.symm))) h10
        · exact y2
      · rcases hk3.2 with y3 | y3
        · rcases hk3.1 with x3 | x3
          · exact absurd (Or.inr (Or.inr (Prod.ext x3.symm y3.symm))) h00
          · exact absurd (Or.inr (Or.inr (Prod.ext x3.symm y3.symm))) h10
        · exact y3
    · by_contra h01
      apply no_three_same_fst (m + 1)
      refine ⟨?_, ?_, ?_⟩
      · rcases hk1.1 with x1 | x1
        · rcases hk1.2 with y1 | y1
          · exact absurd (Or.inl (Prod.ext x1.symm y1.symm)) h00
          · exact absurd (Or.inl (Prod.ext x1.symm y1.symm)) h01
        · exact x1
      · rcases hk2.1 with x2 | x2
        · rcases hk2.2 with y2 | y2
          · exact absurd (Or.inr (Or.inl (Prod.ext x2.symm y2.symm))) h00
          · exact absurd (Or.inr (Or.inl (Prod.ext x2.symm y2.symm))) h01
        · exact x2
      · rcases hk3.1 with x3 | x3
        · rcases hk3.2 with y3 | y3
          · exact absurd (Or.inr (Or.inr (Prod.ext x3.symm y3.symm))) h00
          · exact absurd (Or.inr (Or.inr (Prod.ext x3.symm y3.symm))) h01
        · exact x3

/-- Any common point of three pairwise distinct closed unit disks in `sqLattice`
    must be the center of a fundamental square: `((m + 1/2)√2, (n + 1/2)√2)`. -/
theorem sqLattice_triple_inter_is_node {k₁ k₂ k₃ : ℤ × ℤ} {x : Plane}
    (h12 : k₁ ≠ k₂) (h13 : k₁ ≠ k₃) (h23 : k₂ ≠ k₃)
    (hx1 : x ∈ Metric.closedBall (sqLattice k₁) 1)
    (hx2 : x ∈ Metric.closedBall (sqLattice k₂) 1)
    (hx3 : x ∈ Metric.closedBall (sqLattice k₃) 1) :
    ∃ m n : ℤ, x 0 = ((m : ℝ) + 1 / 2) * Real.sqrt 2 ∧
               x 1 = ((n : ℝ) + 1 / 2) * Real.sqrt 2 := by
  set s := Real.sqrt 2
  have hs_ne : s ≠ 0 := sqrt_two_pos.ne'
  have hs2 : s ^ 2 = 2 := sqrt_two_sq
  set u := x 0 / s
  set v := x 1 / s
  have hnorm : ∀ k : ℤ × ℤ, x ∈ Metric.closedBall (sqLattice k) 1 →
      (u - (k.1 : ℝ)) ^ 2 + (v - (k.2 : ℝ)) ^ 2 ≤ 1 / 2 := by
    intro k hk
    rw [mem_closedBall_one_iff] at hk
    simp only [sqLattice_zero, sqLattice_one] at hk
    have h0 : x 0 - s * (k.1 : ℝ) = s * (u - (k.1 : ℝ)) := by simp [u]; field_simp [hs_ne]
    have h1 : x 1 - s * (k.2 : ℝ) = s * (v - (k.2 : ℝ)) := by simp [v]; field_simp [hs_ne]
    rw [h0, h1, mul_pow, mul_pow, hs2] at hk
    linarith
  have hd1 := hnorm k₁ hx1
  have hd2 := hnorm k₂ hx2
  have hd3 := hnorm k₃ hx3
  let m : ℤ := min (min k₁.1 k₂.1) k₃.1
  let n : ℤ := min (min k₁.2 k₂.2) k₃.2
  have hm_mem : ∃ k : ℤ × ℤ, k.1 = m ∧ (u - (k.1 : ℝ)) ^ 2 ≤ 1 / 2 := by
    by_cases h1 : k₁.1 ≤ k₂.1
    · by_cases h2 : k₁.1 ≤ k₃.1
      · exact ⟨k₁, by dsimp only [m]; omega, by nlinarith [sq_nonneg (v - k₁.2)]⟩
      · exact ⟨k₃, by dsimp only [m]; omega, by nlinarith [sq_nonneg (v - k₃.2)]⟩
    · by_cases h2 : k₂.1 ≤ k₃.1
      · exact ⟨k₂, by dsimp only [m]; omega, by nlinarith [sq_nonneg (v - k₂.2)]⟩
      · exact ⟨k₃, by dsimp only [m]; omega, by nlinarith [sq_nonneg (v - k₃.2)]⟩
  have hn_mem : ∃ k : ℤ × ℤ, k.2 = n ∧ (v - (k.2 : ℝ)) ^ 2 ≤ 1 / 2 := by
    by_cases h1 : k₁.2 ≤ k₂.2
    · by_cases h2 : k₁.2 ≤ k₃.2
      · exact ⟨k₁, by dsimp only [n]; omega, by nlinarith [sq_nonneg (u - k₁.1)]⟩
      · exact ⟨k₃, by dsimp only [n]; omega, by nlinarith [sq_nonneg (u - k₃.1)]⟩
    · by_cases h2 : k₂.2 ≤ k₃.2
      · exact ⟨k₂, by dsimp only [n]; omega, by nlinarith [sq_nonneg (u - k₂.1)]⟩
      · exact ⟨k₃, by dsimp only [n]; omega, by nlinarith [sq_nonneg (u - k₃.1)]⟩
  obtain ⟨km, hkm_eq, hkm_bd⟩ := hm_mem
  obtain ⟨kn, hkn_eq, hkn_bd⟩ := hn_mem
  have in_sq : ∀ k : ℤ × ℤ, m ≤ k.1 → n ≤ k.2 →
      (u - (k.1 : ℝ)) ^ 2 + (v - (k.2 : ℝ)) ^ 2 ≤ 1 / 2 →
      (k.1 = m ∨ k.1 = m + 1) ∧ (k.2 = n ∨ k.2 = n + 1) := by
    intro k hkx hky hk
    have hku : (u - (k.1 : ℝ)) ^ 2 ≤ 1 / 2 := by linarith only [hk, sq_nonneg (v - (k.2 : ℝ))]
    have hkv : (v - (k.2 : ℝ)) ^ 2 ≤ 1 / 2 := by linarith only [hk, sq_nonneg (u - (k.1 : ℝ))]
    have bx := int_diff_le_one_of_sq_le_half hku hkm_bd
    have by_ := int_diff_le_one_of_sq_le_half hkv hkn_bd
    omega
  have hk1_sq := in_sq k₁ (le_trans (min_le_left _ _) (min_le_left _ _))
    (le_trans (min_le_left _ _) (min_le_left _ _)) hd1
  have hk2_sq := in_sq k₂ (le_trans (min_le_left _ _) (min_le_right _ _))
    (le_trans (min_le_left _ _) (min_le_right _ _)) hd2
  have hk3_sq := in_sq k₃ (min_le_right _ _) (min_le_right _ _) hd3
  have hdiag := three_in_square_has_diag h12 h13 h23 hk1_sq hk2_sq hk3_sq
  have hmem_bd : ∀ a b : ℤ, ((a, b) = k₁ ∨ (a, b) = k₂ ∨ (a, b) = k₃) →
      (u - (a : ℝ)) ^ 2 + (v - (b : ℝ)) ^ 2 ≤ 1 / 2 := by
    rintro a b (h | h | h) <;> subst h <;> assumption
  have hnode : u = (m : ℝ) + 1 / 2 ∧ v = (n : ℝ) + 1 / 2 := by
    rcases hdiag with ⟨h00, h11⟩ | ⟨h10, h01⟩
    · have a := hmem_bd m n h00
      have b := hmem_bd (m + 1) (n + 1) h11
      push_cast at b
      constructor <;> nlinarith only [a, b, sq_nonneg (u - (m : ℝ) - 1 / 2), sq_nonneg (v - (n : ℝ) - 1 / 2)]
    · have a := hmem_bd (m + 1) n h10
      have b := hmem_bd m (n + 1) h01
      push_cast at a b
      constructor <;> nlinarith only [a, b, sq_nonneg (u - (m : ℝ) - 1 / 2), sq_nonneg (v - (n : ℝ) - 1 / 2)]
  refine ⟨m, n, ?_, ?_⟩
  · have := congrArg (· * s) hnode.1
    simpa [u, div_mul_cancel₀ _ hs_ne] using this
  · have := congrArg (· * s) hnode.2
    simpa [v, div_mul_cancel₀ _ hs_ne] using this

/-- Non-vacuous realizability witness for the hypotheses of `FejesToth.MainStatement`. -/
theorem sqLattice_exists_realizable :
    ∃ (ι : Type) (p : ι → Plane),
      LocallyFinite (fun i => Metric.closedBall (p i) 1) ∧
      (∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1) ∧
      ∃ A B : Plane, A ≠ B ∧ twice p A ∧ twice p B := by
  refine ⟨ℤ × ℤ, sqLattice, sqLattice_locallyFinite, sqLattice_covers, ?_⟩
  let A : Plane := mkPlane (Real.sqrt 2 / 2) (Real.sqrt 2 / 2)
  let B : Plane := mkPlane (-(Real.sqrt 2 / 2)) (Real.sqrt 2 / 2)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := sqrt_two_sq
  refine ⟨A, B, ?_, ?_, ?_⟩
  · intro heq
    have h0 : Real.sqrt 2 / 2 = -(Real.sqrt 2 / 2) := by
      have := congrArg (fun p : Plane => p 0) heq
      simpa [A, B] using this
    linarith [sqrt_two_pos]
  · refine ⟨(0, 0), (1, 0), by decide, ?_, ?_⟩
    · rw [mem_closedBall_one_iff]; simp [A, sqLattice]; nlinarith [hs2]
    · rw [mem_closedBall_one_iff]; simp [A, sqLattice]; nlinarith [hs2]
  · refine ⟨(0, 0), (-1, 0), by decide, ?_, ?_⟩
    · rw [mem_closedBall_one_iff]; simp [B, sqLattice]; nlinarith [hs2]
    · rw [mem_closedBall_one_iff]; simp [B, sqLattice]; nlinarith [hs2]

/-! ### 3. Sharpness of the slope `√2` on the `√2 · ℤ²` square lattice -/

/-- Fundamental square center (node) `((m + 1/2)√2, (n + 1/2)√2)`. -/
noncomputable def sqNode (p : ℤ × ℤ) : Plane :=
  mkPlane (((p.1 : ℝ) + 1 / 2) * Real.sqrt 2) (((p.2 : ℝ) + 1 / 2) * Real.sqrt 2)

@[simp] lemma sqNode_zero (p : ℤ × ℤ) :
    sqNode p 0 = ((p.1 : ℝ) + 1 / 2) * Real.sqrt 2 := rfl

@[simp] lemma sqNode_one (p : ℤ × ℤ) :
    sqNode p 1 = ((p.2 : ℝ) + 1 / 2) * Real.sqrt 2 := rfl

/-- Predicate stating that `x` is a fundamental square center of `sqLattice`. -/
def isSqNode (x : Plane) : Prop := ∃ p : ℤ × ℤ, x = sqNode p

lemma sqNode_injective : Function.Injective sqNode := by
  intro p q h
  have hs : Real.sqrt 2 ≠ 0 := sqrt_two_pos.ne'
  have h0 : (p.1 : ℝ) = (q.1 : ℝ) := by
    have := congrArg (fun x : Plane => x 0) h
    simp only [sqNode_zero] at this
    have := mul_right_cancel₀ hs this
    linarith
  have h1 : (p.2 : ℝ) = (q.2 : ℝ) := by
    have := congrArg (fun x : Plane => x 1) h
    simp only [sqNode_one] at this
    have := mul_right_cancel₀ hs this
    linarith
  exact Prod.ext (by exact_mod_cast h0) (by exact_mod_cast h1)

lemma sqNode_dist_sq (p q : ℤ × ℤ) :
    dist (sqNode p) (sqNode q) ^ 2 =
      2 * (((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 + ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2) := by
  rw [dist_sq_eq]
  simp only [sqNode_zero, sqNode_one]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := sqrt_two_sq
  nlinarith [hs2]

lemma sqNode_dist_ge {p q : ℤ × ℤ} (h : p ≠ q) :
    Real.sqrt 2 ≤ dist (sqNode p) (sqNode q) := by
  have hne : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
    by_contra hall
    push_neg at hall
    exact h (Prod.ext hall.1 hall.2)
  have hsq_int : (1 : ℤ) ≤ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
    rcases hne with h1 | h2
    · have : 1 ≤ (p.1 - q.1) ^ 2 := by
        rcases lt_or_gt_of_ne (sub_ne_zero.mpr h1) with hl | hg <;> nlinarith
      nlinarith [sq_nonneg (p.2 - q.2)]
    · have : 1 ≤ (p.2 - q.2) ^ 2 := by
        rcases lt_or_gt_of_ne (sub_ne_zero.mpr h2) with hl | hg <;> nlinarith
      nlinarith [sq_nonneg (p.1 - q.1)]
  have hsq_real : (1 : ℝ) ≤ ((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 + ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2 := by
    exact_mod_cast hsq_int
  have hd : 2 ≤ dist (sqNode p) (sqNode q) ^ 2 := by
    rw [sqNode_dist_sq]
    linarith
  have h0 : 0 ≤ dist (sqNode p) (sqNode q) := dist_nonneg
  nlinarith [sqrt_two_sq, sqrt_two_pos]

lemma sqNode_dist_eq_sqrt2_of_adj {p q : ℤ × ℤ}
    (hadj : (p.1 = q.1 ∧ (p.2 = q.2 + 1 ∨ q.2 = p.2 + 1)) ∨
            (p.2 = q.2 ∧ (p.1 = q.1 + 1 ∨ q.1 = p.1 + 1))) :
    dist (sqNode p) (sqNode q) = Real.sqrt 2 := by
  have hd : dist (sqNode p) (sqNode q) ^ 2 = Real.sqrt 2 ^ 2 := by
    rw [sqNode_dist_sq, sqrt_two_sq]
    rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩ <;> simp [h1, h2]
  have h0 : 0 ≤ dist (sqNode p) (sqNode q) := dist_nonneg
  nlinarith [sqrt_two_pos]

lemma sqLattice_triple_isSqNode {k₁ k₂ k₃ : ℤ × ℤ} {x : Plane}
    (h12 : k₁ ≠ k₂) (h13 : k₁ ≠ k₃) (h23 : k₂ ≠ k₃)
    (hx1 : x ∈ Metric.closedBall (sqLattice k₁) 1)
    (hx2 : x ∈ Metric.closedBall (sqLattice k₂) 1)
    (hx3 : x ∈ Metric.closedBall (sqLattice k₃) 1) :
    isSqNode x := by
  obtain ⟨m, n, h0, h1⟩ := sqLattice_triple_inter_is_node h12 h13 h23 hx1 hx2 hx3
  refine ⟨(m, n), ?_⟩
  ext i
  fin_cases i
  · simpa [sqNode_zero] using h0
  · simpa [sqNode_one] using h1

lemma sqNode_mem_closedBall_sqLattice_iff (p k : ℤ × ℤ) :
    sqNode p ∈ Metric.closedBall (sqLattice k) 1 ↔
      (k.1 = p.1 ∨ k.1 = p.1 + 1) ∧ (k.2 = p.2 ∨ k.2 = p.2 + 1) := by
  rw [mem_closedBall_one_iff]
  simp only [sqNode_zero, sqNode_one, sqLattice_zero, sqLattice_one]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := sqrt_two_sq
  constructor
  · intro h
    have hfac : (((p.1 : ℝ) + 1 / 2) - (k.1 : ℝ)) ^ 2 +
        (((p.2 : ℝ) + 1 / 2) - (k.2 : ℝ)) ^ 2 ≤ 1 / 2 := by
      nlinarith [hs2]
    have h1 : (((p.1 : ℝ) + 1 / 2) - (k.1 : ℝ)) ^ 2 ≤ 1 / 2 := by
      linarith [sq_nonneg (((p.2 : ℝ) + 1 / 2) - (k.2 : ℝ))]
    have h2 : (((p.2 : ℝ) + 1 / 2) - (k.2 : ℝ)) ^ 2 ≤ 1 / 2 := by
      linarith [sq_nonneg (((p.1 : ℝ) + 1 / 2) - (k.1 : ℝ))]
    have bx : (-1 : ℝ) < (k.1 : ℝ) - (p.1 : ℝ) ∧ (k.1 : ℝ) - (p.1 : ℝ) < 2 := by
      constructor <;> nlinarith
    have by_ : (-1 : ℝ) < (k.2 : ℝ) - (p.2 : ℝ) ∧ (k.2 : ℝ) - (p.2 : ℝ) < 2 := by
      constructor <;> nlinarith
    have bxi : (-1 : ℤ) < k.1 - p.1 ∧ k.1 - p.1 < 2 := by
      exact ⟨by exact_mod_cast bx.1, by exact_mod_cast bx.2⟩
    have byi : (-1 : ℤ) < k.2 - p.2 ∧ k.2 - p.2 < 2 := by
      exact ⟨by exact_mod_cast by_.1, by exact_mod_cast by_.2⟩
    omega
  · rintro ⟨hx, hy⟩
    rcases hx with hx | hx <;> rcases hy with hy | hy <;>
    · simp only [hx, hy]; push_cast; nlinarith [hs2]

/-! #### Straight-line segments and path variation bounds -/

/-- Straight-line path between two points in `Plane`. -/
def segPath (p q : Plane) : Path p q where
  toFun t := mkPlane ((1 - (t : ℝ)) * p 0 + (t : ℝ) * q 0)
                     ((1 - (t : ℝ)) * p 1 + (t : ℝ) * q 1)
  continuous_toFun := by
    have h : Continuous (fun t : unitInterval =>
        ((1 - (t : ℝ)) • p + (t : ℝ) • q)) :=
      ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)
    convert h using 1
    ext t i
    fin_cases i <;> simp [mkPlane]
  source' := by
    ext i
    fin_cases i <;> simp [mkPlane]
  target' := by
    ext i
    fin_cases i <;> simp [mkPlane]

lemma segPath_dist_le (p q : Plane) {a b : unitInterval} (hab : a ≤ b) :
    dist (segPath p q b) (segPath p q a) = ((b : ℝ) - (a : ℝ)) * dist p q := by
  have hba : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr hab
  have hd_sq : dist (segPath p q b) (segPath p q a) ^ 2 =
      (((b : ℝ) - (a : ℝ)) * dist p q) ^ 2 := by
    rw [dist_sq_eq, mul_pow, dist_sq_eq]
    simp only [segPath, Path.coe_mk_mk, ContinuousMap.coe_mk, mkPlane_zero, mkPlane_one]
    ring
  have h0 : 0 ≤ dist (segPath p q b) (segPath p q a) := dist_nonneg
  have h1 : 0 ≤ ((b : ℝ) - (a : ℝ)) * dist p q := mul_nonneg hba dist_nonneg
  nlinarith

lemma eVariationOn_segPath_le (p q : Plane) :
    eVariationOn (fun t : unitInterval => segPath p q t) Set.univ ≤
      ENNReal.ofReal (dist p q) := by
  unfold eVariationOn
  refine iSup_le ?_
  rintro ⟨n, u, hu, _⟩
  have hterm : ∀ i ∈ Finset.range n,
      edist (segPath p q (u (i + 1))) (segPath p q (u i)) =
        ENNReal.ofReal (((u (i + 1) : ℝ) - (u i : ℝ)) * dist p q) := by
    intro i _
    rw [edist_dist, segPath_dist_le p q (hu (Nat.le_succ i))]
  rw [Finset.sum_congr rfl hterm,
      ← ENNReal.ofReal_sum_of_nonneg (fun i _ =>
        mul_nonneg (sub_nonneg.mpr (hu (Nat.le_succ i))) dist_nonneg)]
  rw [← Finset.sum_mul, Finset.sum_range_sub (fun i => (u i : ℝ)) n]
  apply ENNReal.ofReal_le_ofReal
  have h0 : (0 : ℝ) ≤ (u 0 : ℝ) := (u 0).2.1
  have h1 : (u n : ℝ) ≤ 1 := (u n).2.2
  nlinarith [dist_nonneg (x := p) (y := q)]

lemma eVariationOn_path_eq_extend {A B : Plane} (γ : Path A B) :
    eVariationOn (fun t : unitInterval => γ t) Set.univ =
      eVariationOn γ.extend (Set.Icc (0 : ℝ) 1) := by
  apply le_antisymm
  · unfold eVariationOn
    refine iSup_le ?_
    rintro ⟨n, u, hu, _⟩
    refine le_iSup_of_le ⟨n, fun i => (u i : ℝ), hu, fun i => (u i).2⟩ ?_
    refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
    rw [Path.extend_apply γ (u (i + 1)).2, Path.extend_apply γ (u i).2]
  · unfold eVariationOn
    refine iSup_le ?_
    rintro ⟨n, u, hu, hmem⟩
    refine le_iSup_of_le ⟨n, fun i => ⟨u i, hmem i⟩, hu, fun _ => Set.mem_univ _⟩ ?_
    refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
    rw [Path.extend_apply γ (hmem (i + 1)), Path.extend_apply γ (hmem i)]

lemma eVariationOn_path_trans_le {A B C : Plane} (γ₁ : Path A B) (γ₂ : Path B C) :
    eVariationOn (fun t : unitInterval => (γ₁.trans γ₂) t) Set.univ ≤
      eVariationOn (fun t : unitInterval => γ₁ t) Set.univ +
      eVariationOn (fun t : unitInterval => γ₂ t) Set.univ := by
  rw [eVariationOn_path_eq_extend (γ₁.trans γ₂),
      eVariationOn_path_eq_extend γ₁,
      eVariationOn_path_eq_extend γ₂]
  have hsplit : eVariationOn (γ₁.trans γ₂).extend (Set.Icc (0 : ℝ) 1) =
      eVariationOn (γ₁.trans γ₂).extend (Set.Icc (0 : ℝ) (1 / 2)) +
      eVariationOn (γ₁.trans γ₂).extend (Set.Icc (1 / 2 : ℝ) 1) := by
    have h := eVariationOn.Icc_add_Icc (γ₁.trans γ₂).extend
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (s := Set.univ) (Set.mem_univ _)
    simpa [Set.univ_inter] using h.symm
  rw [hsplit]
  apply add_le_add
  · unfold eVariationOn
    refine iSup_le ?_
    rintro ⟨n, u, hu, hmem⟩
    have hv_mono : Monotone (fun i => 2 * u i) := fun i j hij => by linarith [hu hij]
    have hv_mem : ∀ i, 2 * u i ∈ Set.Icc (0 : ℝ) 1 := fun i =>
      ⟨by linarith [(hmem i).1], by linarith [(hmem i).2]⟩
    refine le_iSup_of_le ⟨n, fun i => 2 * u i, hv_mono, hv_mem⟩ ?_
    refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
    have hval : ∀ j, (γ₁.trans γ₂).extend (u j) = γ₁.extend (2 * u j) := by
      intro j
      have huj : u j ∈ Set.Icc (0 : ℝ) 1 := ⟨(hmem j).1, by linarith [(hmem j).2]⟩
      rw [Path.extend_apply _ huj, Path.extend_apply _ (hv_mem j), Path.trans_apply]
      rw [dite_eq_left (by linarith [(hmem j).2])]
    rw [hval (i + 1), hval i]
  · unfold eVariationOn
    refine iSup_le ?_
    rintro ⟨n, u, hu, hmem⟩
    have hv_mono : Monotone (fun i => 2 * u i - 1) := fun i j hij => by linarith [hu hij]
    have hv_mem : ∀ i, 2 * u i - 1 ∈ Set.Icc (0 : ℝ) 1 := fun i =>
      ⟨by linarith [(hmem i).1], by linarith [(hmem i).2]⟩
    refine le_iSup_of_le ⟨n, fun i => 2 * u i - 1, hv_mono, hv_mem⟩ ?_
    refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
    have hval : ∀ j, (γ₁.trans γ₂).extend (u j) = γ₂.extend (2 * u j - 1) := by
      intro j
      have huj : u j ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [(hmem j).1], (hmem j).2⟩
      rw [Path.extend_apply _ huj, Path.extend_apply _ (hv_mem j), Path.trans_apply]
      by_cases heq : u j = 1 / 2
      · rw [dite_eq_left (by linarith)]; simp [heq]
      · have hgt : ¬ u j ≤ 1 / 2 := by
          have : (1 / 2 : ℝ) < u j := lt_of_le_of_ne (hmem j).1 (Ne.symm heq)
          linarith
        rw [dite_eq_right hgt]
    rw [hval (i + 1), hval i]

lemma seg_horiz_twice (m n : ℤ) (t : unitInterval) :
    twice sqLattice (segPath (sqNode (m, n)) (sqNode (m + 1, n)) t) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := sqrt_two_sq
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have hsq : ((t : ℝ) - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
  refine ⟨(m + 1, n), (m + 1, n + 1), by intro h; have := congrArg Prod.snd h; omega, ?_, ?_⟩
  · rw [mem_closedBall_one_iff]
    simp only [segPath, Path.coe_mk_mk, mkPlane_zero, mkPlane_one,
               sqNode_zero, sqNode_one, sqLattice_zero, sqLattice_one]
    push_cast
    nlinarith [hs2, hsq]
  · rw [mem_closedBall_one_iff]
    simp only [segPath, Path.coe_mk_mk, mkPlane_zero, mkPlane_one,
               sqNode_zero, sqNode_one, sqLattice_zero, sqLattice_one]
    push_cast
    nlinarith [hs2, hsq]

lemma seg_vert_twice (m n : ℤ) (t : unitInterval) :
    twice sqLattice (segPath (sqNode (m, n)) (sqNode (m, n + 1)) t) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := sqrt_two_sq
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have hsq : ((t : ℝ) - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
  refine ⟨(m, n + 1), (m + 1, n + 1), by intro h; have := congrArg Prod.fst h; omega, ?_, ?_⟩
  · rw [mem_closedBall_one_iff]
    simp only [segPath, Path.coe_mk_mk, mkPlane_zero, mkPlane_one,
               sqNode_zero, sqNode_one, sqLattice_zero, sqLattice_one]
    push_cast
    nlinarith [hs2, hsq]
  · rw [mem_closedBall_one_iff]
    simp only [segPath, Path.coe_mk_mk, mkPlane_zero, mkPlane_one,
               sqNode_zero, sqNode_one, sqLattice_zero, sqLattice_one]
    push_cast
    nlinarith [hs2, hsq]

/-- Equality `len(γ) = √2 · dist A B` is attained on `sqLattice` for every `N : ℕ`
    by alternating horizontal and vertical segments between adjacent nodes. -/
theorem sqLattice_achieves_sqrt2 (N : ℕ) :
    dist (sqNode (0, 0)) (sqNode (N, N)) = 2 * (N : ℝ) ∧
    ∃ γ : Path (sqNode (0, 0)) (sqNode (N, N)),
      (∀ t : unitInterval, twice sqLattice (γ t)) ∧
      eVariationOn (fun t : unitInterval => γ t) Set.univ ≤
        ENNReal.ofReal (Real.sqrt 2 * dist (sqNode (0, 0)) (sqNode (N, N))) := by
  have hdist : ∀ M : ℕ, dist (sqNode (0, 0)) (sqNode (M, M)) = 2 * (M : ℝ) := by
    intro M
    have hd : dist (sqNode (0, 0)) (sqNode (M, M)) ^ 2 = (2 * (M : ℝ)) ^ 2 := by
      rw [sqNode_dist_sq]
      simp only [Int.cast_zero, Int.cast_natCast]
      ring
    have h0 : 0 ≤ dist (sqNode (0, 0)) (sqNode (M, M)) := dist_nonneg
    have h1 : 0 ≤ 2 * (M : ℝ) := by positivity
    nlinarith
  refine ⟨hdist N, ?_⟩
  induction N with
  | zero =>
    refine ⟨Path.refl (sqNode (0, 0)), ?_, ?_⟩
    · intro _
      refine ⟨(0, 0), (1, 0), by decide, ?_, ?_⟩
      · exact (sqNode_mem_closedBall_sqLattice_iff (0, 0) (0, 0)).mpr (by omega)
      · exact (sqNode_mem_closedBall_sqLattice_iff (0, 0) (1, 0)).mpr (by omega)
    · rw [hdist 0]
      simp only [Nat.cast_zero, mul_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero]
      unfold eVariationOn
      simp
  | succ k ih =>
    obtain ⟨γk, hγk_twice, hγk_var⟩ := ih
    let hseg : Path (sqNode ((k : ℤ), (k : ℤ))) (sqNode ((k : ℤ) + 1, (k : ℤ))) :=
      segPath (sqNode ((k : ℤ), (k : ℤ))) (sqNode ((k : ℤ) + 1, (k : ℤ)))
    let vseg : Path (sqNode ((k : ℤ) + 1, (k : ℤ))) (sqNode ((k : ℤ) + 1, (k : ℤ) + 1)) :=
      segPath (sqNode ((k : ℤ) + 1, (k : ℤ))) (sqNode ((k : ℤ) + 1, (k : ℤ) + 1))
    let step : Path (sqNode ((k : ℤ), (k : ℤ))) (sqNode ((k : ℤ) + 1, (k : ℤ) + 1)) :=
      hseg.trans vseg
    let γ : Path (sqNode (0, 0)) (sqNode ((k + 1 : ℕ), (k + 1 : ℕ))) :=
      (γk.trans step).cast rfl (by simp [Nat.cast_add, Nat.cast_one])
    refine ⟨γ, ?_, ?_⟩
    · intro t
      change twice sqLattice ((γk.trans step) t)
      simp only [step, Path.trans_apply]
      split_ifs with h1 h2
      · exact hγk_twice _
      · exact seg_horiz_twice (k : ℤ) (k : ℤ) _
      · exact seg_vert_twice ((k : ℤ) + 1) (k : ℤ) _
    · have hγ_eq : (fun t : unitInterval => γ t) = (fun t : unitInterval => (γk.trans step) t) := rfl
      rw [hγ_eq]
      calc eVariationOn (fun t : unitInterval => (γk.trans step) t) Set.univ
          ≤ eVariationOn (fun t : unitInterval => γk t) Set.univ +
            eVariationOn (fun t : unitInterval => step t) Set.univ :=
            eVariationOn_path_trans_le γk step
        _ ≤ ENNReal.ofReal (Real.sqrt 2 * dist (sqNode (0, 0)) (sqNode (k, k))) +
            (eVariationOn (fun t : unitInterval => hseg t) Set.univ +
             eVariationOn (fun t : unitInterval => vseg t) Set.univ) :=
            add_le_add hγk_var (eVariationOn_path_trans_le hseg vseg)
        _ ≤ ENNReal.ofReal (Real.sqrt 2 * (2 * (k : ℝ))) +
            (ENNReal.ofReal (Real.sqrt 2) + ENNReal.ofReal (Real.sqrt 2)) := by
            rw [hdist k]
            have hh : eVariationOn (fun t : unitInterval => hseg t) Set.univ ≤
                ENNReal.ofReal (Real.sqrt 2) := by
              have h := eVariationOn_segPath_le (sqNode ((k : ℤ), (k : ℤ))) (sqNode ((k : ℤ) + 1, (k : ℤ)))
              have hd : dist (sqNode ((k : ℤ), (k : ℤ))) (sqNode ((k : ℤ) + 1, (k : ℤ))) = Real.sqrt 2 :=
                sqNode_dist_eq_sqrt2_of_adj (Or.inr ⟨rfl, Or.inr rfl⟩)
              rwa [hd] at h
            have hv : eVariationOn (fun t : unitInterval => vseg t) Set.univ ≤
                ENNReal.ofReal (Real.sqrt 2) := by
              have h := eVariationOn_segPath_le (sqNode ((k : ℤ) + 1, (k : ℤ))) (sqNode ((k : ℤ) + 1, (k : ℤ) + 1))
              have hd : dist (sqNode ((k : ℤ) + 1, (k : ℤ))) (sqNode ((k : ℤ) + 1, (k : ℤ) + 1)) = Real.sqrt 2 :=
                sqNode_dist_eq_sqrt2_of_adj (Or.inl ⟨rfl, Or.inr rfl⟩)
              rwa [hd] at h
            exact add_le_add le_rfl (add_le_add hh hv)
        _ = ENNReal.ofReal (Real.sqrt 2 * dist (sqNode (0, 0)) (sqNode ((k + 1 : ℕ), (k + 1 : ℕ)))) := by
            rw [hdist (k + 1),
                ← ENNReal.ofReal_add sqrt_two_pos.le sqrt_two_pos.le,
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            push_cast
            ring

/-! #### Lower bound: every path in `twice sqLattice` has variation ≥ `√2 · dist A B` -/

private lemma sqLattice_pair_adj_or_node {i j : ℤ × ℤ} {x : Plane} (hij : i ≠ j)
    (hi : x ∈ Metric.closedBall (sqLattice i) 1)
    (hj : x ∈ Metric.closedBall (sqLattice j) 1) :
    ((i.1 = j.1 ∧ (i.2 = j.2 + 1 ∨ j.2 = i.2 + 1)) ∨
     (i.2 = j.2 ∧ (i.1 = j.1 + 1 ∨ j.1 = i.1 + 1))) ∨ isSqNode x := by
  set s := Real.sqrt 2
  have hs_ne : s ≠ 0 := sqrt_two_pos.ne'
  have hs2 : s ^ 2 = 2 := sqrt_two_sq
  set u := x 0 / s
  set v := x 1 / s
  have hnorm : ∀ k : ℤ × ℤ, x ∈ Metric.closedBall (sqLattice k) 1 →
      (u - (k.1 : ℝ)) ^ 2 + (v - (k.2 : ℝ)) ^ 2 ≤ 1 / 2 := by
    intro k hk
    rw [mem_closedBall_one_iff] at hk
    simp only [sqLattice_zero, sqLattice_one] at hk
    have h0 : x 0 - s * (k.1 : ℝ) = s * (u - (k.1 : ℝ)) := by simp [u]; field_simp [hs_ne]
    have h1 : x 1 - s * (k.2 : ℝ) = s * (v - (k.2 : ℝ)) := by simp [v]; field_simp [hs_ne]
    rw [h0, h1, mul_pow, mul_pow, hs2] at hk
    linarith
  have hdi := hnorm i hi
  have hdj := hnorm j hj
  have bx := int_diff_le_one_of_sq_le_half (u := u) (a := i.1) (b := j.1)
    (by linarith only [hdi, sq_nonneg (v - (i.2 : ℝ))])
    (by linarith only [hdj, sq_nonneg (v - (j.2 : ℝ))])
  have by_ := int_diff_le_one_of_sq_le_half (u := v) (a := i.2) (b := j.2)
    (by linarith only [hdi, sq_nonneg (u - (i.1 : ℝ))])
    (by linarith only [hdj, sq_nonneg (u - (j.1 : ℝ))])
  by_cases hx : i.1 = j.1
  · left; left
    refine ⟨hx, ?_⟩
    have hy : i.2 ≠ j.2 := fun h => hij (Prod.ext hx h)
    omega
  · by_cases hy : i.2 = j.2
    · left; right
      exact ⟨hy, by omega⟩
    · right
      have hdx : i.1 = j.1 + 1 ∨ j.1 = i.1 + 1 := by omega
      have hdy : i.2 = j.2 + 1 ∨ j.2 = i.2 + 1 := by omega
      have hnode : ∃ m n : ℤ, u = (m : ℝ) + 1 / 2 ∧ v = (n : ℝ) + 1 / 2 := by
        rcases hdx with hdx | hdx <;> rcases hdy with hdy | hdy
        · refine ⟨j.1, j.2, ?_⟩
          rw [hdx, hdy] at hdi; push_cast at hdi
          constructor <;> nlinarith only [hdi, hdj, sq_nonneg (u - (j.1 : ℝ) - 1 / 2), sq_nonneg (v - (j.2 : ℝ) - 1 / 2)]
        · refine ⟨j.1, i.2, ?_⟩
          rw [hdx] at hdi; rw [hdy] at hdj; push_cast at hdi hdj
          constructor <;> nlinarith only [hdi, hdj, sq_nonneg (u - (j.1 : ℝ) - 1 / 2), sq_nonneg (v - (i.2 : ℝ) - 1 / 2)]
        · refine ⟨i.1, j.2, ?_⟩
          rw [hdy] at hdi; rw [hdx] at hdj; push_cast at hdi hdj
          constructor <;> nlinarith only [hdi, hdj, sq_nonneg (u - (i.1 : ℝ) - 1 / 2), sq_nonneg (v - (j.2 : ℝ) - 1 / 2)]
        · refine ⟨i.1, i.2, ?_⟩
          rw [hdx, hdy] at hdj; push_cast at hdj
          constructor <;> nlinarith only [hdi, hdj, sq_nonneg (u - (i.1 : ℝ) - 1 / 2), sq_nonneg (v - (i.2 : ℝ) - 1 / 2)]
      obtain ⟨m, n, hu, hv⟩ := hnode
      refine ⟨(m, n), ?_⟩
      ext idx
      fin_cases idx
      · simpa [sqNode_zero, u, div_mul_cancel₀ _ hs_ne] using congrArg (· * s) hu
      · simpa [sqNode_one, v, div_mul_cancel₀ _ hs_ne] using congrArg (· * s) hv

private lemma sqLattice_lens_nodes_adj {i j p q : ℤ × ℤ} (hpq : p ≠ q)
    (hadj : (i.1 = j.1 ∧ (i.2 = j.2 + 1 ∨ j.2 = i.2 + 1)) ∨
            (i.2 = j.2 ∧ (i.1 = j.1 + 1 ∨ j.1 = i.1 + 1)))
    (hpi : sqNode p ∈ Metric.closedBall (sqLattice i) 1)
    (hpj : sqNode p ∈ Metric.closedBall (sqLattice j) 1)
    (hqi : sqNode q ∈ Metric.closedBall (sqLattice i) 1)
    (hqj : sqNode q ∈ Metric.closedBall (sqLattice j) 1) :
    (p.1 = q.1 ∧ (p.2 = q.2 + 1 ∨ q.2 = p.2 + 1)) ∨
    (p.2 = q.2 ∧ (p.1 = q.1 + 1 ∨ q.1 = p.1 + 1)) := by
  rw [sqNode_mem_closedBall_sqLattice_iff] at hpi hpj hqi hqj
  have hne : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
    by_contra h; push_neg at h; exact hpq (Prod.ext h.1 h.2)
  rcases hadj with ⟨hx, hy | hy⟩ | ⟨hy, hx | hx⟩ <;> omega

private lemma isClosed_isSqNode_diff (S : Set (ℤ × ℤ)) :
    IsClosed { x : Plane | ∃ p ∈ S, x = sqNode p } := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  have hx' : ∀ p ∈ S, x ≠ sqNode p := fun p hp heq => hx ⟨p, hp, heq⟩
  by_cases hnear : ∃ p ∈ S, dist x (sqNode p) < Real.sqrt 2 / 2
  · obtain ⟨p, hpS, hp_lt⟩ := hnear
    have hpos : 0 < dist x (sqNode p) := dist_pos.mpr (hx' p hpS)
    refine ⟨dist x (sqNode p), hpos, fun y hy ⟨q, hqS, hyq⟩ => ?_⟩
    subst hyq
    by_cases hqp : q = p
    · subst hqp
      rw [Metric.mem_ball, dist_comm] at hy
      exact lt_irrefl _ hy
    · have h1 : Real.sqrt 2 ≤ dist (sqNode q) (sqNode p) := sqNode_dist_ge hqp
      have h2 : dist (sqNode q) (sqNode p) ≤ dist (sqNode q) x + dist x (sqNode p) :=
        dist_triangle _ _ _
      rw [Metric.mem_ball] at hy
      linarith
  · push Not at hnear
    refine ⟨Real.sqrt 2 / 2, by linarith [sqrt_two_pos], fun y hy ⟨q, hqS, hyq⟩ => ?_⟩
    subst hyq
    rw [Metric.mem_ball, dist_comm] at hy
    linarith [hnear q hqS]

private lemma sqLattice_single_lens_step {a b : ℝ} (hab : a < b) {σ : ℝ → Plane}
    (hcont : ContinuousOn σ (Set.Icc a b))
    {p q : ℤ × ℤ} (hpq : p ≠ q)
    (hsa : σ a = sqNode p) (hsb : σ b = sqNode q)
    (htwice : ∀ t ∈ Set.Icc a b, twice sqLattice (σ t))
    (hno_node : ∀ t ∈ Set.Ioo a b, ¬ isSqNode (σ t)) :
    (p.1 = q.1 ∧ (p.2 = q.2 + 1 ∨ q.2 = p.2 + 1)) ∨
    (p.2 = q.2 ∧ (p.1 = q.1 + 1 ∨ q.1 = p.1 + 1)) := by
  let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Set.Ioo a b := ⟨by dsimp only [t₀]; linarith, by dsimp only [t₀]; linarith⟩
  have ht₀_cc : t₀ ∈ Set.Icc a b := Set.Ioo_subset_Icc_self ht₀
  obtain ⟨i₀, j₀, hij₀, hi₀, hj₀⟩ := htwice t₀ ht₀_cc
  have hadj : (i₀.1 = j₀.1 ∧ (i₀.2 = j₀.2 + 1 ∨ j₀.2 = i₀.2 + 1)) ∨
              (i₀.2 = j₀.2 ∧ (i₀.1 = j₀.1 + 1 ∨ j₀.1 = i₀.1 + 1)) := by
    rcases sqLattice_pair_adj_or_node hij₀ hi₀ hj₀ with h | hnode
    · exact h
    · exact absurd hnode (hno_node t₀ ht₀)
  let L : Set Plane := Metric.closedBall (sqLattice i₀) 1 ∩ Metric.closedBall (sqLattice j₀) 1
  have hL_closed : IsClosed L := Metric.isClosed_closedBall.inter Metric.isClosed_closedBall
  let K : Set Plane := ⋃ k ∈ ({i₀, j₀} : Set (ℤ × ℤ))ᶜ, Metric.closedBall (sqLattice k) 1
  have hK_closed : IsClosed K := by
    have hlf : LocallyFinite (fun k : {k : ℤ × ℤ // k ∉ ({i₀, j₀} : Set (ℤ × ℤ))} =>
        Metric.closedBall (sqLattice k.1) 1) :=
      sqLattice_locallyFinite.comp_injective Subtype.val_injective
    have heq : K = ⋃ k : {k : ℤ × ℤ // k ∉ ({i₀, j₀} : Set (ℤ × ℤ))},
        Metric.closedBall (sqLattice k.1) 1 := by
      ext x; simp [K]
    rw [heq]
    exact hlf.isClosed_iUnion (fun _ => Metric.isClosed_closedBall)
  let U : Set (Set.Ioo a b) := { t | σ t.1 ∈ L }
  have hU_ne : U.Nonempty := ⟨⟨t₀, ht₀⟩, hi₀, hj₀⟩
  have hcont_oo : Continuous (fun t : Set.Ioo a b => σ t.1) :=
    (hcont.mono Set.Ioo_subset_Icc_self).comp_continuous continuous_subtype_val (fun t => t.2)
  have hU_closed : IsClosed U := hL_closed.preimage hcont_oo
  have hU_open : IsOpen U := by
    have heq : U = (fun t : Set.Ioo a b => σ t.1) ⁻¹' Kᶜ := by
      ext t
      constructor
      · intro ht hmem
        simp only [K, Set.mem_iUnion, Set.mem_compl_iff, Set.mem_insert_iff,
                   Set.mem_singleton_iff, not_or] at hmem
        obtain ⟨k, ⟨hki, hkj⟩, hkball⟩ := hmem
        exact hno_node t.1 t.2 (sqLattice_triple_isSqNode hij₀ (Ne.symm hki) (Ne.symm hkj) ht.1 ht.2 hkball)
      · intro ht
        obtain ⟨i, j, hij, hi, hj⟩ := htwice t.1 (Set.Ioo_subset_Icc_self t.2)
        have hi_in : i = i₀ ∨ i = j₀ := by
          by_contra h
          push Not at h
          exact ht (Set.mem_biUnion (by simp [h]) hi)
        have hj_in : j = i₀ ∨ j = j₀ := by
          by_contra h
          push Not at h
          exact ht (Set.mem_biUnion (by simp [h]) hj)
        rcases hi_in with rfl | rfl <;> rcases hj_in with rfl | rfl
        · exact absurd rfl hij
        · exact ⟨hi, hj⟩
        · exact ⟨hj, hi⟩
        · exact absurd rfl hij
    rw [heq]
    exact hK_closed.isOpen_compl.preimage hcont_oo
  have : ConnectedSpace (Set.Ioo a b) := isConnected_iff_connectedSpace.mp (isConnected_Ioo hab)
  have hU_univ : U = Set.univ := IsClopen.eq_univ ⟨hU_closed, hU_open⟩ hU_ne
  have hIoo_sub : ∀ t ∈ Set.Ioo a b, σ t ∈ L := fun t ht => by
    have : (⟨t, ht⟩ : Set.Ioo a b) ∈ U := by rw [hU_univ]; trivial
    exact this
  have hIcc_sub : ∀ t ∈ Set.Icc a b, σ t ∈ L := by
    have hclosed_pre : IsClosed (Set.Icc a b ∩ σ ⁻¹' L) :=
      hcont.preimage_isClosed_of_isClosed isClosed_Icc hL_closed
    intro t ht
    have ht_cl : t ∈ closure (Set.Ioo a b) := by rwa [closure_Ioo hab.ne]
    have ht_pre : t ∈ closure (Set.Icc a b ∩ σ ⁻¹' L) := by
      have : Set.Ioo a b ⊆ Set.Icc a b ∩ σ ⁻¹' L :=
        fun s hs => ⟨Set.Ioo_subset_Icc_self hs, hIoo_sub s hs⟩
      exact closure_mono this ht_cl
    rw [hclosed_pre.closure_eq] at ht_pre
    exact ht_pre.2
  have hpa : sqNode p ∈ L := by simpa [hsa] using hIcc_sub a (Set.left_mem_Icc.mpr hab.le)
  have hqb : sqNode q ∈ L := by simpa [hsb] using hIcc_sub b (Set.right_mem_Icc.mpr hab.le)
  exact sqLattice_lens_nodes_adj hpq hadj hpa.1 hpa.2 hqb.1 hqb.2

/-- Every continuous path in `twice sqLattice` from `sqNode (0, 0)` to `sqNode (N, N)`
    has total variation at least `√2 · dist (sqNode (0, 0)) (sqNode (N, N))`. -/
theorem sqLattice_path_lower_bound (N : ℕ)
    (γ : Path (sqNode (0, 0)) (sqNode (N, N)))
    (hγ : ∀ t : unitInterval, twice sqLattice (γ t)) :
    ENNReal.ofReal (Real.sqrt 2 * dist (sqNode (0, 0)) (sqNode (N, N))) ≤
      eVariationOn (fun t : unitInterval => γ t) Set.univ := by
  by_cases htop : eVariationOn (fun t : unitInterval => γ t) Set.univ = ⊤
  · rw [htop]; exact le_top
  rw [eVariationOn_path_eq_extend γ] at htop ⊢
  let V : ℝ := (eVariationOn γ.extend (Set.Icc (0 : ℝ) 1)).toReal
  have hV_eq : eVariationOn γ.extend (Set.Icc (0 : ℝ) 1) = ENNReal.ofReal V :=
    (ENNReal.ofReal_toReal htop).symm
  have htwice_ext : ∀ t ∈ Set.Icc (0 : ℝ) 1, twice sqLattice (γ.extend t) := fun t ht => by
    rw [Path.extend_apply γ ht]; exact hγ ⟨t, ht⟩
  have hstep : ∀ (t : ℝ) (p : ℤ × ℤ), t ∈ Set.Icc (0 : ℝ) 1 → γ.extend t = sqNode p →
      p ≠ ((N : ℤ), (N : ℤ)) →
      ∃ (t' : ℝ) (q : ℤ × ℤ), t < t' ∧ t' ∈ Set.Icc (0 : ℝ) 1 ∧
        γ.extend t' = sqNode q ∧
        ((p.1 = q.1 ∧ (p.2 = q.2 + 1 ∨ q.2 = p.2 + 1)) ∨
         (p.2 = q.2 ∧ (p.1 = q.1 + 1 ∨ q.1 = p.1 + 1))) := by
    intro t p ht hpt hpne
    let S₁ : Set ℝ := { s | s ∈ Set.Icc t 1 ∧ ∃ q : ℤ × ℤ, q ≠ p ∧ γ.extend s = sqNode q }
    have hS₁_ne : S₁.Nonempty := ⟨1, ⟨ht.2, le_rfl⟩, (N, N), hpne.symm, by simp⟩
    have hS₁_closed : IsClosed S₁ := by
      have hset : IsClosed { x : Plane | ∃ q ∈ ({p}ᶜ : Set (ℤ × ℤ)), x = sqNode q } :=
        isClosed_isSqNode_diff ({p}ᶜ)
      exact isClosed_Icc.inter (hset.preimage γ.continuous_extend)
    have hS₁_bdd : BddBelow S₁ := ⟨t, fun _ hs => hs.1.1⟩
    let t' : ℝ := sInf S₁
    have ht'_mem : t' ∈ S₁ := hS₁_closed.csInf_mem hS₁_ne hS₁_bdd
    obtain ⟨ht'_cc, q, hqp, hqt'⟩ := ht'_mem
    have ht'_01 : t' ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ht.1 ht'_cc.1, ht'_cc.2⟩
    let S₀ : Set ℝ := { s | s ∈ Set.Icc t t' ∧ γ.extend s = sqNode p }
    have hS₀_ne : S₀.Nonempty := ⟨t, ⟨le_rfl, ht'_cc.1⟩, hpt⟩
    have hS₀_closed : IsClosed S₀ :=
      isClosed_Icc.inter (isClosed_singleton.preimage γ.continuous_extend)
    have hS₀_bdd : BddAbove S₀ := ⟨t', fun _ hs => hs.1.2⟩
    let s : ℝ := sSup S₀
    have hs_mem : s ∈ S₀ := hS₀_closed.csSup_mem hS₀_ne hS₀_bdd
    have hs_lt : s < t' := lt_of_le_of_ne hs_mem.1.2 (fun heq => by
      have : sqNode p = sqNode q := by rw [← hs_mem.2, heq, hqt']
      exact hqp (sqNode_injective this).symm)
    have hno_node : ∀ r ∈ Set.Ioo s t', ¬ isSqNode (γ.extend r) := by
      intro r hr ⟨w, hw⟩
      by_cases hwp : w = p
      · subst hwp
        have : r ∈ S₀ := ⟨⟨le_trans hs_mem.1.1 hr.1.le, hr.2.le⟩, hw⟩
        exact not_le_of_gt hr.1 (le_csSup hS₀_bdd this)
      · have : r ∈ S₁ := ⟨⟨le_trans (le_trans hs_mem.1.1 hr.1.le) le_rfl,
                            le_trans hr.2.le ht'_cc.2⟩, w, hwp, hw⟩
        exact not_le_of_gt hr.2 (csInf_le hS₁_bdd this)
    have hadj := sqLattice_single_lens_step hs_lt
      γ.continuous_extend.continuousOn hqp.symm hs_mem.2 hqt'
      (fun r hr => htwice_ext r ⟨le_trans ht.1 (le_trans hs_mem.1.1 hr.1),
                                 le_trans hr.2 ht'_cc.2⟩)
      hno_node
    exact ⟨t', q, lt_of_le_of_lt hs_mem.1.1 hs_lt, ht'_01, hqt', hadj⟩
  -- Build a finite sequence reaching (N, N) bounded by V / √2 steps
  have hchain : ∀ (M : ℕ), ∃ (k : ℕ) (ts : ℕ → ℝ) (ps : ℕ → ℤ × ℤ),
      Monotone ts ∧ (∀ i ≤ k, ts i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i ≤ k, γ.extend (ts i) = sqNode (ps i)) ∧
      ps 0 = (0, 0) ∧
      (∀ i < k,
        ((ps i).1 = (ps (i + 1)).1 ∧ ((ps i).2 = (ps (i + 1)).2 + 1 ∨ (ps (i + 1)).2 = (ps i).2 + 1)) ∨
        ((ps i).2 = (ps (i + 1)).2 ∧ ((ps i).1 = (ps (i + 1)).1 + 1 ∨ (ps (i + 1)).1 = (ps i).1 + 1))) ∧
      (ps k = ((N : ℤ), (N : ℤ)) ∨ k = M) := by
    intro M
    induction M with
    | zero =>
      exact ⟨0, fun _ => 0, fun _ => (0, 0), monotone_const,
             fun _ _ => ⟨le_rfl, by norm_num⟩,
             fun _ _ => by simp, rfl, fun _ h => absurd h (Nat.not_lt_zero _), Or.inr rfl⟩
    | succ m ih =>
      obtain ⟨k, ts, ps, hmono, hmem, hval, h0, hadj, hstop⟩ := ih
      rcases hstop with hdone | hkm
      · exact ⟨k, ts, ps, hmono, hmem, hval, h0, hadj, Or.inl hdone⟩
      · by_cases hdone : ps k = ((N : ℤ), (N : ℤ))
        · exact ⟨k, ts, ps, hmono, hmem, hval, h0, hadj, Or.inl hdone⟩
        · obtain ⟨t', q, hlt, ht'_mem, hqt', hstep_adj⟩ :=
            hstep (ts k) (ps k) (hmem k le_rfl) (hval k le_rfl) hdone
          let ts' : ℕ → ℝ := fun i => if i ≤ k then ts i else t'
          let ps' : ℕ → ℤ × ℤ := fun i => if i ≤ k then ps i else q
          have hmono' : Monotone ts' := by
            intro i j hij
            simp only [ts']
            split_ifs with hi hj
            · exact hmono hij
            · exact le_trans (hmono hi) hlt.le
            · omega
            · exact le_rfl
          have hmem' : ∀ i ≤ k + 1, ts' i ∈ Set.Icc (0 : ℝ) 1 := by
            intro i hi; simp only [ts']; split_ifs with h
            · exact hmem i h
            · exact ht'_mem
          have hval' : ∀ i ≤ k + 1, γ.extend (ts' i) = sqNode (ps' i) := by
            intro i hi; simp only [ts', ps']; split_ifs with h
            · exact hval i h
            · exact hqt'
          have h0' : ps' 0 = (0, 0) := by simp [ps', h0]
          have hadj' : ∀ i < k + 1,
              ((ps' i).1 = (ps' (i + 1)).1 ∧ ((ps' i).2 = (ps' (i + 1)).2 + 1 ∨ (ps' (i + 1)).2 = (ps' i).2 + 1)) ∨
              ((ps' i).2 = (ps' (i + 1)).2 ∧ ((ps' i).1 = (ps' (i + 1)).1 + 1 ∨ (ps' (i + 1)).1 = (ps' i).1 + 1)) := by
            intro i hi
            by_cases hik : i < k
            · have hi1 : i ≤ k := hik.le
              have hi2 : i + 1 ≤ k := hik
              simp only [ps', hi1, hi2, ↓reduceIte]
              exact hadj i hik
            · have hieq : i = k := by omega
              subst hieq
              have hle : i ≤ i := le_rfl
              have hnot : ¬ (i + 1 ≤ i) := Nat.not_succ_le_self i
              simp only [ps', hle, hnot, ↓reduceIte]
              exact hstep_adj
          exact ⟨k + 1, ts', ps', hmono', hmem', hval', h0', hadj', Or.inr (by omega)⟩
  let M : ℕ := Nat.floor (V / Real.sqrt 2) + 1
  obtain ⟨k, ts, ps, hmono, hmem, hval, h0, hadj, hstop⟩ := hchain M
  have hvar_ge_k : ENNReal.ofReal ((k : ℝ) * Real.sqrt 2) ≤
      eVariationOn γ.extend (Set.Icc (0 : ℝ) 1) := by
    let u : ℕ → ℝ := fun i => if i ≤ k then ts i else ts k
    have hu_mono : Monotone u := by
      intro i j hij
      simp only [u]
      split_ifs with hi hj
      · exact hmono hij
      · exact hmono hi
      · omega
      · exact le_rfl
    have hu_mem : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1 := fun i => by
      simp only [u]; split_ifs with h
      · exact hmem i h
      · exact hmem k le_rfl
    have hsum : ∑ i ∈ Finset.range k, edist (γ.extend (u (i + 1))) (γ.extend (u i)) =
        ENNReal.ofReal ((k : ℝ) * Real.sqrt 2) := by
      have hterm : ∀ i ∈ Finset.range k,
          edist (γ.extend (u (i + 1))) (γ.extend (u i)) = ENNReal.ofReal (Real.sqrt 2) := by
        intro i hi
        have hik : i < k := Finset.mem_range.mp hi
        have hi1 : i ≤ k := hik.le
        have hi2 : i + 1 ≤ k := hik
        simp only [u, hi1, hi2, ↓reduceIte, hval (i + 1) hi2, hval i hi1]
        rw [edist_dist, dist_comm, sqNode_dist_eq_sqrt2_of_adj (hadj i hik)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
    rw [← hsum]
    unfold eVariationOn
    exact le_iSup_of_le ⟨k, u, hu_mono, hu_mem⟩ le_rfl
  have hdone : ps k = ((N : ℤ), (N : ℤ)) := by
    rcases hstop with h | hkm
    · exact h
    · exfalso
      have hkV : (k : ℝ) * Real.sqrt 2 ≤ V := by
        rw [hV_eq] at hvar_ge_k
        exact (ENNReal.ofReal_le_ofReal_iff (ENNReal.toReal_nonneg)).mp hvar_ge_k
      have hM_gt : V / Real.sqrt 2 < (M : ℝ) := by
        simp only [M, Nat.cast_add, Nat.cast_one]
        exact Nat.lt_floor_add_one (V / Real.sqrt 2)
      rw [hkm] at hkV
      have : (M : ℝ) ≤ V / Real.sqrt 2 := (le_div_iff₀ sqrt_two_pos).mpr hkV
      linarith
  have hl1 : ∀ j ≤ k, |((ps j).1 : ℝ)| + |((ps j).2 : ℝ)| ≤ (j : ℝ) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [h0]
    | succ i ih =>
      intro hi
      have hprev := ih (Nat.le_of_succ_le hi)
      have hstep_l1 : |((ps (i + 1)).1 : ℝ) - ((ps i).1 : ℝ)| +
          |((ps (i + 1)).2 : ℝ) - ((ps i).2 : ℝ)| = 1 := by
        rcases hadj i hi with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩ <;> simp [h1, h2]
      have htri1 : |((ps (i + 1)).1 : ℝ)| ≤ |((ps i).1 : ℝ)| +
          |((ps (i + 1)).1 : ℝ) - ((ps i).1 : ℝ)| := by
        calc |((ps (i + 1)).1 : ℝ)|
            = |((ps i).1 : ℝ) + (((ps (i + 1)).1 : ℝ) - ((ps i).1 : ℝ))| := by ring_nf
          _ ≤ |((ps i).1 : ℝ)| + |((ps (i + 1)).1 : ℝ) - ((ps i).1 : ℝ)| := abs_add_le _ _
      have htri2 : |((ps (i + 1)).2 : ℝ)| ≤ |((ps i).2 : ℝ)| +
          |((ps (i + 1)).2 : ℝ) - ((ps i).2 : ℝ)| := by
        calc |((ps (i + 1)).2 : ℝ)|
            = |((ps i).2 : ℝ) + (((ps (i + 1)).2 : ℝ) - ((ps i).2 : ℝ))| := by ring_nf
          _ ≤ |((ps i).2 : ℝ)| + |((ps (i + 1)).2 : ℝ) - ((ps i).2 : ℝ)| := abs_add_le _ _
      push_cast
      linarith
  have h2N_le_k : (2 * (N : ℝ)) ≤ (k : ℝ) := by
    have := hl1 k le_rfl
    rw [hdone] at this
    simp only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)] at this
    linarith
  have hdist_eq : dist (sqNode (0, 0)) (sqNode (N, N)) = 2 * (N : ℝ) := by
    have hd : dist (sqNode (0, 0)) (sqNode (N, N)) ^ 2 = (2 * (N : ℝ)) ^ 2 := by
      rw [sqNode_dist_sq]
      simp only [Int.cast_zero, Int.cast_natCast]
      ring
    have h0 : 0 ≤ dist (sqNode (0, 0)) (sqNode (N, N)) := dist_nonneg
    have h1 : 0 ≤ 2 * (N : ℝ) := by positivity
    nlinarith
  calc ENNReal.ofReal (Real.sqrt 2 * dist (sqNode (0, 0)) (sqNode (N, N)))
      = ENNReal.ofReal (2 * (N : ℝ) * Real.sqrt 2) := by rw [hdist_eq]; ring_nf
    _ ≤ ENNReal.ofReal ((k : ℝ) * Real.sqrt 2) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h2N_le_k sqrt_two_pos.le)
    _ ≤ eVariationOn γ.extend (Set.Icc (0 : ℝ) 1) := hvar_ge_k

end FejesToth.Remarks
