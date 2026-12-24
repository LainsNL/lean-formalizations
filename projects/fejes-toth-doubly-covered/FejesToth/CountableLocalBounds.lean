module

public import FejesToth.FinalClosure

@[expose] public section

set_option linter.unusedVariables false

/-!
# Parametric Local Analytic Bounds

Parametric generalization of the analytic proof (`RealEnergy`,
`LocalRectangle`, `RealCrossSection`, `GlobalAssembly`, `FinalClosure`) to an
arbitrary real potential `u : Plane → ℝ` with radius-shrinkage parameter
`β ∈ [0, 1/10]`.

-/

open MeasureTheory
open scoped RealInnerProductSpace BigOperators Classical

namespace FejesToth.CountableStage1Transfer

universe u

/-! ### Section 0: Assumptions on an arbitrary real potential `u` -/

/-- `x` is covered by at least two distinct disks of radius `1 - β`. -/
def twiceShrunk {ι : Type u} (p : ι → Plane) (β : ℝ) (x : Plane) : Prop :=
  ∃ i j : ι, p i ≠ p j ∧ x ∈ Metric.closedBall (p i) (1 - β) ∧ x ∈ Metric.closedBall (p j) (1 - β)

/-- `u` is `1`-Lipschitz along every real Voronoi edge segment (parameter form). -/
def EdgeLip1 {ι : Type u} (p : ι → Plane) (u : Plane → ℝ) : Prop :=
  ∀ (e : VoronoiEdge (sites p)) {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ e.ell →
    |deltaU u e t₁ t₂| ≤ t₂ - t₁

/-- `u` is `1`-Lipschitz on every closed `8r`-square lying inside `twiceShrunk p β`
(for `0 < r` and `β ≤ r`). -/
def SafeSquareLip1 {ι : Type u} (p : ι → Plane) (β : ℝ) (u : Plane → ℝ) : Prop :=
  ∀ (o e₁ e₂ : Plane) (_hf : IsOrthoFrame e₁ e₂) (r : ℝ), 0 < r → β ≤ r →
    (∀ z ∈ rotSquare o e₁ e₂ (8 * r), twiceShrunk p β z) →
    LipschitzOnWith 1 u (rotSquare o e₁ e₂ (8 * r))

/-- Coarse linear growth bound from a reference endpoint `P`. -/
def CoarseBound {ι : Type u} (p : ι → Plane) (u : Plane → ℝ) (P : Plane) (C : ℝ) : Prop :=
  ∀ z : Plane, twice p z → |u z - u P| ≤ C * (1 + dist P z)

/-! ### Section 1: Generalized `RealEnergy` lemmas -/


/-- Nonnegativity of `segS (u) e t₁ t₂`. -/
theorem segS_nonneg_u {ι : Type u} {p : ι → Plane}
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (u : Plane → ℝ) (hu_edge : EdgeLip1 p u)
    (e : VoronoiEdge (sites p)) {t₁ t₂ : ℝ}
    (ht₁0 : 0 ≤ t₁) (ht₂l : t₂ ≤ e.ell) :
    0 ≤ segS (u) e t₁ t₂ := by
  unfold segS
  split_ifs with hlt
  · have hdu := hu_edge e ht₁0 hlt.le ht₂l
    have hdu_le : deltaU (u) e t₁ t₂ ≤ t₂ - t₁ := (abs_le.mp hdu).2
    have hlen : 0 ≤ t₂ - t₁ := sub_nonneg.mpr hlt.le
    exact mul_nonneg e.a_pos.le (by nlinarith [sq_nonneg (theta e)])
  · exact le_rfl

/-- Nonnegativity of `segD (u) e t₁ t₂`. -/
theorem segD_nonneg_u {ι : Type u} {p : ι → Plane}
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (u : Plane → ℝ) (hu_edge : EdgeLip1 p u)
    (e : VoronoiEdge (sites p)) {t₁ t₂ : ℝ}
    (ht₁0 : 0 ≤ t₁) (ht₂l : t₂ ≤ e.ell) :
    0 ≤ segD (u) e t₁ t₂ := by
  unfold segD
  split_ifs with hlt
  · have hdu := hu_edge e ht₁0 hlt.le ht₂l
    have hdu_le : deltaU (u) e t₁ t₂ ≤ t₂ - t₁ := (abs_le.mp hdu).2
    have hlen : 0 ≤ t₂ - t₁ := sub_nonneg.mpr hlt.le
    exact mul_nonneg e.a_pos.le (by nlinarith [theta_nonneg e])
  · exact le_rfl

/-- Comparison `segS ≤ segD` since `0 ≤ θ_e ≤ 1`. -/
theorem segS_le_segD {S : Set Plane} (u : Plane → ℝ) (e : VoronoiEdge S) (t₁ t₂ : ℝ) :
    segS u e t₁ t₂ ≤ segD u e t₁ t₂ := by
  unfold segS segD
  split_ifs with hlt
  · apply mul_le_mul_of_nonneg_left _ e.a_pos.le
    nlinarith [theta_sq_le_theta e, sub_nonneg.mpr hlt.le]
  · exact le_rfl

/-- Upper bound `segS ≤ 3 * a_e * (t₂ - t₁)`. -/
theorem segS_le_three_mul_u {ι : Type u} {p : ι → Plane}
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (u : Plane → ℝ) (hu_edge : EdgeLip1 p u)
    (e : VoronoiEdge (sites p)) {t₁ t₂ : ℝ}
    (ht₁0 : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂l : t₂ ≤ e.ell) :
    segS (u) e t₁ t₂ ≤ 3 * e.a * (t₂ - t₁) := by
  rw [segS_eq_mul _ e ht₁₂]
  have hdu := (abs_le.mp (hu_edge e ht₁0 ht₁₂ ht₂l)).1
  have hth2 : theta e ^ 2 ≤ 1 := by nlinarith [theta_sq_le_theta e, theta_le_one e]
  have hlen : 0 ≤ t₂ - t₁ := sub_nonneg.mpr ht₁₂
  have hinner : (1 + theta e ^ 2) * (t₂ - t₁) - deltaU (u) e t₁ t₂ ≤ 3 * (t₂ - t₁) := by
    nlinarith
  calc e.a * ((1 + theta e ^ 2) * (t₂ - t₁) - deltaU (u) e t₁ t₂)
      ≤ e.a * (3 * (t₂ - t₁)) := mul_le_mul_of_nonneg_left hinner e.a_pos.le
    _ = 3 * e.a * (t₂ - t₁) := by ring

/-- Exact additivity of `segS` on ordered subintervals. -/
theorem segS_add {S : Set Plane} (u : Plane → ℝ) (e : VoronoiEdge S)
    {t₁ t₂ t₃ : ℝ} (h₁₂ : t₁ ≤ t₂) (h₂₃ : t₂ ≤ t₃) :
    segS u e t₁ t₂ + segS u e t₂ t₃ = segS u e t₁ t₃ := by
  rw [segS_eq_mul u e h₁₂, segS_eq_mul u e h₂₃, segS_eq_mul u e (h₁₂.trans h₂₃)]
  simp only [deltaU]
  ring

/-- Exact additivity of `segD` on ordered subintervals. -/
theorem segD_add {S : Set Plane} (u : Plane → ℝ) (e : VoronoiEdge S)
    {t₁ t₂ t₃ : ℝ} (h₁₂ : t₁ ≤ t₂) (h₂₃ : t₂ ≤ t₃) :
    segD u e t₁ t₂ + segD u e t₂ t₃ = segD u e t₁ t₃ := by
  rw [segD_eq_mul u e h₁₂, segD_eq_mul u e h₂₃, segD_eq_mul u e (h₁₂.trans h₂₃)]
  simp only [deltaU]
  ring

/-- Monotonicity of `segS` under subinterval inclusion. -/
theorem segS_mono_u {ι : Type u} {p : ι → Plane}
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (u : Plane → ℝ) (hu_edge : EdgeLip1 p u)
    (e : VoronoiEdge (sites p)) {a b c d : ℝ}
    (hc0 : 0 ≤ c) (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d) (hdl : d ≤ e.ell) :
    segS (u) e a b ≤ segS (u) e c d := by
  have h1 := segS_add (u) e hca hab
  have h2 := segS_add (u) e (hca.trans hab) hbd
  have hn1 := segS_nonneg_u hlf hcov u hu_edge e hc0 (hab.trans (hbd.trans hdl))
  have hn2 := segS_nonneg_u hlf hcov u hu_edge e (hc0.trans (hca.trans hab)) hdl
  linarith

/-- Monotonicity of `segD` under subinterval inclusion. -/
theorem segD_mono_u {ι : Type u} {p : ι → Plane}
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (u : Plane → ℝ) (hu_edge : EdgeLip1 p u)
    (e : VoronoiEdge (sites p)) {a b c d : ℝ}
    (hc0 : 0 ≤ c) (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d) (hdl : d ≤ e.ell) :
    segD (u) e a b ≤ segD (u) e c d := by
  have h1 := segD_add (u) e hca hab
  have h2 := segD_add (u) e (hca.trans hab) hbd
  have hn1 := segD_nonneg_u hlf hcov u hu_edge e hc0 (hab.trans (hbd.trans hdl))
  have hn2 := segD_nonneg_u hlf hcov u hu_edge e (hc0.trans (hca.trans hab)) hdl
  linarith

/-- Sum of `segD` over any finite family of pairwise disjoint closed subintervals of `[0, L]`
is at most `segD ... 0 L`. -/
theorem sum_segD_disjoint_le_u {ι : Type u} {p : ι → Plane}
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (u : Plane → ℝ) (hu_edge : EdgeLip1 p u)
    (e : VoronoiEdge (sites p)) {α : Type*} [DecidableEq α]
    (lo hi : α → ℝ) (F : Finset α) {L : ℝ} (hL0 : 0 ≤ L) (hLl : L ≤ e.ell)
    (hsub : ∀ i ∈ F, 0 ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ L)
    (hdisj : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (Set.Icc (lo i) (hi i)) (Set.Icc (lo j) (hi j))) :
    ∑ i ∈ F, segD (u) e (lo i) (hi i) ≤ segD (u) e 0 L := by
  induction hn : F.card generalizing F L with
  | zero =>
    rw [Finset.card_eq_zero.mp hn, Finset.sum_empty]
    exact segD_nonneg_u hlf hcov u hu_edge e le_rfl hLl
  | succ k ih =>
    have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨m, hmF, hm_max⟩ := F.exists_max_image hi hFne
    have hm_b := hsub m hmF
    have hrest_sub : ∀ i ∈ F.erase m, 0 ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ lo m := by
      intro i hiF
      have hi_mem : i ∈ F := Finset.mem_of_mem_erase hiF
      have hne : i ≠ m := Finset.ne_of_mem_erase hiF
      have hi_b := hsub i hi_mem
      refine ⟨hi_b.1, hi_b.2.1, ?_⟩
      by_contra hgt
      push Not at hgt
      have hhi_le : hi i ≤ hi m := hm_max i hi_mem
      have hinter : hi i ∈ Set.Icc (lo i) (hi i) ∩ Set.Icc (lo m) (hi m) :=
        ⟨⟨hi_b.2.1, le_rfl⟩, ⟨hgt.le, hhi_le⟩⟩
      exact (Set.disjoint_left.mp (hdisj i hi_mem m hmF hne)) hinter.1 hinter.2
    have hrest_disj : ∀ i ∈ F.erase m, ∀ j ∈ F.erase m, i ≠ j →
        Disjoint (Set.Icc (lo i) (hi i)) (Set.Icc (lo j) (hi j)) :=
      fun i hi j hj hij => hdisj i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) hij
    have hcard_erase : (F.erase m).card = k := by
      rw [Finset.card_erase_of_mem hmF, hn]; omega
    have hIH := ih (F.erase m) hm_b.1 (hm_b.2.1.trans (hm_b.2.2.trans hLl))
      hrest_sub hrest_disj hcard_erase
    have hsplit : ∑ i ∈ F, segD (u) e (lo i) (hi i) =
        segD (u) e (lo m) (hi m) +
          ∑ i ∈ F.erase m, segD (u) e (lo i) (hi i) :=
      (Finset.add_sum_erase F _ hmF).symm
    have hadd1 := segD_add (u) e hm_b.1 hm_b.2.1
    have hadd2 := segD_add (u) e (hm_b.1.trans hm_b.2.1) hm_b.2.2
    have htail := segD_nonneg_u hlf hcov u hu_edge e (hm_b.1.trans hm_b.2.1) hLl
    linarith

/-- Sum of clipped `D`-energies over any finite family of pairwise disjoint closed convex sets
is bounded by the full-edge energy `segD (u) e 0 e.ell`. -/
theorem sum_clipD_disjoint_le_u {ι : Type u} {p : ι → Plane}
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (u : Plane → ℝ) (hu_edge : EdgeLip1 p u)
    (e : VoronoiEdge (sites p)) {α : Type*} [DecidableEq α]
    (F : Finset α) (K : α → Set Plane)
    (hclosed : ∀ i ∈ F, IsClosed (K i))
    (hconv : ∀ i ∈ F, Convex ℝ (K i))
    (hdisj : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (K i) (K j)) :
    ∑ i ∈ F, clipD (u) e (K i) ≤ segD (u) e 0 e.ell := by
  classical
  let G := F.filter (fun i => (clipParamSet e (K i)).Nonempty)
  have hsum_eq : ∑ i ∈ F, clipD (u) e (K i) =
      ∑ i ∈ G, segD (u) e (clipParamLo e (K i)) (clipParamHi e (K i)) := by
    rw [← Finset.sum_filter_add_sum_filter_not F (fun i => (clipParamSet e (K i)).Nonempty)]
    have hzero : ∑ i ∈ F.filter (fun i => ¬ (clipParamSet e (K i)).Nonempty),
        clipD (u) e (K i) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        simp [clipD, (Finset.mem_filter.mp hi).2]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [clipD, (Finset.mem_filter.mp hi).2]
  rw [hsum_eq]
  refine sum_segD_disjoint_le_u hlf hcov u hu_edge e
    (fun i => clipParamLo e (K i)) (fun i => clipParamHi e (K i)) G
    e.ell_pos.le le_rfl ?_ ?_
  · intro i hi
    have hiF := (Finset.mem_filter.mp hi).1
    have hne := (Finset.mem_filter.mp hi).2
    have h := clipParamSet_eq_Icc e (hclosed i hiF) (hconv i hiF) hne
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · intro i hi j hj hij
    rw [Set.disjoint_left]
    intro t hti htj
    have hiF := (Finset.mem_filter.mp hi).1
    have hjF := (Finset.mem_filter.mp hj).1
    have hni := (Finset.mem_filter.mp hi).2
    have hnj := (Finset.mem_filter.mp hj).2
    have hti' := ((clipParamSet_eq_Icc e (hclosed i hiF) (hconv i hiF) hni).2.2.2 t).mpr hti
    have htj' := ((clipParamSet_eq_Icc e (hclosed j hjF) (hconv j hjF) hnj).2.2.2 t).mpr htj
    exact Set.disjoint_left.mp (hdisj i hiF j hjF hij) hti'.2 htj'.2

/-- Nonnegativity of `macroD'`. -/
theorem macroD'_nonneg_u {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (u : Plane → ℝ) (hu_edge : EdgeLip1 p u) (z : Plane) :
    0 ≤ macroD' p hlf hcov (u) z :=
  Finset.sum_nonneg fun e _ => segS_nonneg_u hlf hcov u hu_edge e le_rfl le_rfl

/-- Equation (3a): uniform upper bound `macroD' ≤ 25344`. -/
theorem macroD'_le_const_u {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (u : Plane → ℝ) (hu_edge : EdgeLip1 p u) (z : Plane) :
    macroD' p hlf hcov (u) z ≤ 25344 := by
  unfold macroD'
  calc ∑ e ∈ ballEdges p hlf hcov z 30 (by norm_num), segS (u) e 0 e.ell
      ≤ ∑ e ∈ ballEdges p hlf hcov z 30 (by norm_num), 3 * e.a * (e.ell - 0) :=
        Finset.sum_le_sum fun e _ =>
          segS_le_three_mul_u hlf hcov u hu_edge e le_rfl e.ell_pos.le le_rfl
    _ = 3 * ∑ e ∈ ballEdges p hlf hcov z 30 (by norm_num), e.a * e.ell := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => by ring
    _ ≤ 3 * 8448 := by linarith [ballEdges30_mass_le p hlf hcov z]
    _ = 25344 := by norm_num

/-- Equation (3b): Cauchy–Schwarz bound
`macroLambda' ≤ (√25344 + √8448) * √macroD'`. -/
theorem macroLambda'_le_sqrt_macroD'_u {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (u : Plane → ℝ) (hu_edge : EdgeLip1 p u) (z : Plane) :
    macroLambda' p hlf hcov (u) z ≤
      (Real.sqrt 25344 + Real.sqrt 8448) *
        Real.sqrt (macroD' p hlf hcov (u) z) := by
  set E := ballEdges p hlf hcov z 30 (by norm_num)
  set D := macroD' p hlf hcov (u) z
  have hD_nn : 0 ≤ D := macroD'_nonneg_u p hlf hcov u hu_edge z
  have hD_le : D ≤ 25344 := macroD'_le_const_u p hlf hcov u hu_edge z
  have hmass : ∑ e ∈ E, e.a * e.ell ≤ 8448 := ballEdges30_mass_le p hlf hcov z
  have hterm_diff_nn : ∀ e : VoronoiEdge (sites p),
      0 ≤ e.a * (e.ell - deltaU (u) e 0 e.ell) := fun e => by
    have hdu := (abs_le.mp (hu_edge e le_rfl e.ell_pos.le le_rfl)).2
    exact mul_nonneg e.a_pos.le (by linarith)
  have hsplit_S : ∀ e : VoronoiEdge (sites p),
      segS (u) e 0 e.ell =
        e.a * (e.ell - deltaU (u) e 0 e.ell) + e.a * e.ell * theta e ^ 2 := fun e => by
    rw [segS_eq_mul _ e e.ell_pos.le]; ring
  have hsplit_D : ∀ e : VoronoiEdge (sites p),
      segD (u) e 0 e.ell =
        e.a * (e.ell - deltaU (u) e 0 e.ell) + e.a * e.ell * theta e := fun e => by
    rw [segD_eq_mul _ e e.ell_pos.le]; ring
  have hsum_theta2_le_D : ∑ e ∈ E, e.a * e.ell * theta e ^ 2 ≤ D := by
    calc ∑ e ∈ E, e.a * e.ell * theta e ^ 2
        ≤ ∑ e ∈ E, segS (u) e 0 e.ell :=
          Finset.sum_le_sum fun e _ => by linarith [hsplit_S e, hterm_diff_nn e]
      _ = D := rfl
  have hsum_diff_le_D :
      ∑ e ∈ E, e.a * (e.ell - deltaU (u) e 0 e.ell) ≤ D := by
    calc ∑ e ∈ E, e.a * (e.ell - deltaU (u) e 0 e.ell)
        ≤ ∑ e ∈ E, segS (u) e 0 e.ell :=
          Finset.sum_le_sum fun e _ => by
            have hnn : 0 ≤ e.a * e.ell * theta e ^ 2 :=
              mul_nonneg (mul_nonneg e.a_pos.le e.ell_pos.le) (sq_nonneg _)
            linarith [hsplit_S e]
      _ = D := rfl
  have hcs_sq : (∑ e ∈ E, e.a * e.ell * theta e) ^ 2 ≤
      (∑ e ∈ E, e.a * e.ell) * (∑ e ∈ E, e.a * e.ell * theta e ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq E
      (fun e => Real.sqrt (e.a * e.ell))
      (fun e => Real.sqrt (e.a * e.ell) * theta e)
    have hlhs : ∑ e ∈ E, Real.sqrt (e.a * e.ell) * (Real.sqrt (e.a * e.ell) * theta e) =
        ∑ e ∈ E, e.a * e.ell * theta e := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (mul_nonneg e.a_pos.le e.ell_pos.le)]
    have hr1 : ∑ e ∈ E, Real.sqrt (e.a * e.ell) ^ 2 = ∑ e ∈ E, e.a * e.ell := by
      refine Finset.sum_congr rfl fun e _ => ?_
      exact Real.sq_sqrt (mul_nonneg e.a_pos.le e.ell_pos.le)
    have hr2 : ∑ e ∈ E, (Real.sqrt (e.a * e.ell) * theta e) ^ 2 =
        ∑ e ∈ E, e.a * e.ell * theta e ^ 2 := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [mul_pow, Real.sq_sqrt (mul_nonneg e.a_pos.le e.ell_pos.le)]
    rwa [hlhs, hr1, hr2] at h
  have hsum_theta_le : ∑ e ∈ E, e.a * e.ell * theta e ≤ Real.sqrt 8448 * Real.sqrt D := by
    have hsq : (∑ e ∈ E, e.a * e.ell * theta e) ^ 2 ≤ (Real.sqrt 8448 * Real.sqrt D) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hD_nn]
      exact hcs_sq.trans (mul_le_mul hmass hsum_theta2_le_D
        (Finset.sum_nonneg fun e _ =>
          mul_nonneg (mul_nonneg e.a_pos.le e.ell_pos.le) (sq_nonneg _))
        (by norm_num))
    have hlhs_nn : 0 ≤ ∑ e ∈ E, e.a * e.ell * theta e :=
      Finset.sum_nonneg fun e _ =>
        mul_nonneg (mul_nonneg e.a_pos.le e.ell_pos.le) (theta_nonneg e)
    have hrhs_nn : 0 ≤ Real.sqrt 8448 * Real.sqrt D := by positivity
    nlinarith
  have hD_le_sqrt : D ≤ Real.sqrt 25344 * Real.sqrt D := by
    have h1 : Real.sqrt D ≤ Real.sqrt 25344 := Real.sqrt_le_sqrt hD_le
    calc D = Real.sqrt D * Real.sqrt D := (Real.mul_self_sqrt hD_nn).symm
      _ ≤ Real.sqrt 25344 * Real.sqrt D :=
        mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg D)
  calc macroLambda' p hlf hcov (u) z
      = (∑ e ∈ E, e.a * (e.ell - deltaU (u) e 0 e.ell)) +
          (∑ e ∈ E, e.a * e.ell * theta e) := by
          unfold macroLambda'
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun e _ => hsplit_D e
    _ ≤ D + Real.sqrt 8448 * Real.sqrt D := add_le_add hsum_diff_le_D hsum_theta_le
    _ ≤ Real.sqrt 25344 * Real.sqrt D + Real.sqrt 8448 * Real.sqrt D :=
        add_le_add_left hD_le_sqrt _
    _ = (Real.sqrt 25344 + Real.sqrt 8448) * Real.sqrt D := by ring

/-- A finite family of `8I` squares on the `2r ℤ²` grid is bounded by `81 * macroLambda'`. -/
theorem sum_clipD_grid_le_81_macroLambda'_u {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (u : Plane → ℝ) (hu_edge : EdgeLip1 p u)
    (o e₁ e₂ z : Plane) {r : ℝ}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : inner ℝ e₁ e₂ = 0) (hr : 0 < r)
    (S : Finset (ℤ × ℤ)) :
    ∑ cell ∈ S, ∑ e ∈ ballEdges p hlf hcov z 30 (by norm_num),
      clipD (u) e (rotSquare (gridCenter o e₁ e₂ r cell) e₁ e₂ (8 * r)) ≤
      81 * macroLambda' p hlf hcov (u) z := by
  classical
  set E := ballEdges p hlf hcov z 30 (by norm_num)
  let K : ℤ × ℤ → Set Plane := fun cell =>
    rotSquare (gridCenter o e₁ e₂ r cell) e₁ e₂ (8 * r)
  have hK_closed : ∀ cell, IsClosed (K cell) :=
    fun cell => isClosed_rotSquare he₁ he₂ horth (8 * r)
  have hK_conv : ∀ cell, Convex ℝ (K cell) := fun cell => by
    intro x hx y hy a b ha hb hab
    obtain ⟨sx, tx, hsx, htx, rfl⟩ := hx
    obtain ⟨sy, ty, hsy, hty, rfl⟩ := hy
    refine ⟨a * sx + b * sy, a * tx + b * ty, ?_, ?_, ?_⟩
    · calc |a * sx + b * sy|
          ≤ |a * sx| + |b * sy| := abs_add_le _ _
        _ = a * |sx| + b * |sy| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * (8 * r) + b * (8 * r) :=
            add_le_add (mul_le_mul_of_nonneg_left hsx ha) (mul_le_mul_of_nonneg_left hsy hb)
        _ = 8 * r := by rw [← add_mul, hab, one_mul]
    · calc |a * tx + b * ty|
          ≤ |a * tx| + |b * ty| := abs_add_le _ _
        _ = a * |tx| + b * |ty| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * (8 * r) + b * (8 * r) :=
            add_le_add (mul_le_mul_of_nonneg_left htx ha) (mul_le_mul_of_nonneg_left hty hb)
        _ = 8 * r := by rw [← add_mul, hab, one_mul]
    · unfold framePt
      simp only [smul_add, add_smul, mul_smul]
      set c := gridCenter o e₁ e₂ r cell
      calc a • c + a • sx • e₁ + a • tx • e₂ + (b • c + b • sy • e₁ + b • ty • e₂)
          = (a • c + b • c) + a • sx • e₁ + b • sy • e₁ + a • tx • e₂ + b • ty • e₂ := by abel
        _ = c + a • sx • e₁ + b • sy • e₁ + a • tx • e₂ + b • ty • e₂ := by
            rw [← add_smul, hab, one_smul]
        _ = c + (a • sx • e₁ + b • sy • e₁) + (a • tx • e₂ + b • ty • e₂) := by abel
  calc ∑ cell ∈ S, ∑ e ∈ E, clipD (u) e (K cell)
      = ∑ e ∈ E, ∑ cell ∈ S, clipD (u) e (K cell) := Finset.sum_comm
    _ ≤ ∑ e ∈ E, 81 * segD (u) e 0 e.ell := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [← Finset.sum_fiberwise_of_maps_to
          (t := (Finset.univ : Finset (Fin 9 × Fin 9)))
          (g := gridClass) (fun _ _ => Finset.mem_univ _)]
        calc ∑ c : Fin 9 × Fin 9,
              ∑ cell ∈ S.filter (fun cell => gridClass cell = c),
                clipD (u) e (K cell)
            ≤ ∑ _c : Fin 9 × Fin 9, segD (u) e 0 e.ell := by
              refine Finset.sum_le_sum fun c _ => ?_
              exact sum_clipD_disjoint_le_u hlf hcov u hu_edge e
                (S.filter (fun cell => gridClass cell = c)) K
                (fun cell _ => hK_closed cell)
                (fun cell _ => hK_conv cell)
                (fun cell₁ h₁ cell₂ h₂ hne =>
                  disjoint_rotSquare_of_same_gridClass he₁ he₂ horth hr
                    ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) hne)
          _ = 81 * segD (u) e 0 e.ell := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              norm_num
    _ = 81 * macroLambda' p hlf hcov (u) z := by
        unfold macroLambda'; rw [Finset.mul_sum]



/-! ### Section 2: Safe squares and generalized `LocalRectangle` with shrinkage `β` -/

/-- If `c ∈ rotSquare o e₁Rot e₂Rot r` is a real vertex with `20 * r < 1 - nearestDist c`
and `β ≤ r`, then the entire closed square `8I = rotSquare o e₁Rot e₂Rot (8 * r)` lies in
`twiceShrunk p β` (since `9√2 * r < 18 * r`, so `dist z sᵢ < 1 - 2r ≤ 1 - β`). -/
theorem rotSquare_eight_subset_twiceShrunk {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {β : ℝ} {o c : Plane} {r : ℝ} (hr : 0 < r) (hβr : β ≤ r)
    (hc_mem : c ∈ rotSquare o e₁Rot e₂Rot r)
    (hc_vert : IsRealVertex p hlf hcov c)
    (hsafe : 20 * r < 1 - nearestDist p hlf hcov c) :
    ∀ z ∈ rotSquare o e₁Rot e₂Rot (8 * r), twiceShrunk p β z := by
  intro z hz
  have hdz : dist z o ≤ Real.sqrt 2 * (8 * r) :=
    dist_le_of_mem_rotSquare isOrthoFrame_rot (by positivity) hz
  have hdc : dist c o ≤ Real.sqrt 2 * r :=
    dist_le_of_mem_rotSquare isOrthoFrame_rot hr.le hc_mem
  have hzc : dist z c ≤ 18 * r := by
    have htri : dist z c ≤ dist z o + dist o c := dist_triangle z o c
    rw [dist_comm o c] at htri
    have hsq : Real.sqrt 2 < 2 := by
      have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 2]
    nlinarith
  have hcard : 2 ≤ (nearestSites p hlf hcov c).card := le_trans (by norm_num) hc_vert
  obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (nearestSites p hlf hcov c).card)
  have h1 := (mem_nearestSites p hlf hcov c).mp hs₁
  have h2 := (mem_nearestSites p hlf hcov c).mp hs₂
  obtain ⟨i₁, hi₁⟩ := h1.1
  obtain ⟨i₂, hi₂⟩ := h2.1
  refine ⟨i₁, i₂, ?_, ?_, ?_⟩
  · rw [hi₁, hi₂]; exact hne
  · rw [Metric.mem_closedBall, hi₁]
    have hd1 := nearestDist_eq_of_mem p hlf hcov hs₁
    have := dist_triangle z c s₁
    linarith
  · rw [Metric.mem_closedBall, hi₂]
    have hd2 := nearestDist_eq_of_mem p hlf hcov hs₂
    have := dist_triangle z c s₂
    linarith

theorem u_lipschitzOn_rotSquare_eight {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {β : ℝ} (u : Plane → ℝ) (hu_safe : SafeSquareLip1 p β u)
    {o c : Plane} {r : ℝ} (hr : 0 < r) (hβr : β ≤ r)
    (hc_mem : c ∈ rotSquare o e₁Rot e₂Rot r)
    (hc_vert : IsRealVertex p hlf hcov c)
    (hsafe : 20 * r < 1 - nearestDist p hlf hcov c) :
    LipschitzOnWith 1 u (rotSquare o e₁Rot e₂Rot (8 * r)) :=
  hu_safe o e₁Rot e₂Rot isOrthoFrame_rot r hr hβr (rotSquare_eight_subset_twiceShrunk p hlf hcov hr hβr hc_mem hc_vert hsafe)



lemma clipD_mono_of_subset_u {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (u : Plane → ℝ) (hu_edge : EdgeLip1 p u)
    (e : VoronoiEdge (sites p)) {K₁ K₂ : Set Plane}
    (hsub : K₁ ⊆ K₂)
    (hc₁ : IsClosed K₁) (hcv₁ : Convex ℝ K₁)
    (hc₂ : IsClosed K₂) (hcv₂ : Convex ℝ K₂) :
    clipD (u) e K₁ ≤ clipD (u) e K₂ := by
  classical
  dsimp only [clipD]
  by_cases h1 : (clipParamSet e K₁).Nonempty
  · have h2 : (clipParamSet e K₂).Nonempty :=
      let ⟨t, ht⟩ := h1; ⟨t, ht.1, hsub ht.2⟩
    simp only [ite_eq_left h1, ite_eq_left h2]
    have hSsub : clipParamSet e K₁ ⊆ clipParamSet e K₂ := fun t ht => ⟨ht.1, hsub ht.2⟩
    have hi1 := clipParamSet_eq_Icc e hc₁ hcv₁ h1
    have hi2 := clipParamSet_eq_Icc e hc₂ hcv₂ h2
    have hlo_mem : clipParamLo e K₁ ∈ clipParamSet e K₂ :=
      hSsub ((hi1.2.2.2 _).mpr ⟨le_rfl, hi1.2.1⟩)
    have hhi_mem : clipParamHi e K₁ ∈ clipParamSet e K₂ :=
      hSsub ((hi1.2.2.2 _).mpr ⟨hi1.2.1, le_rfl⟩)
    have hlo_le : clipParamLo e K₂ ≤ clipParamLo e K₁ := ((hi2.2.2.2 _).mp hlo_mem).1
    have hhi_le : clipParamHi e K₁ ≤ clipParamHi e K₂ := ((hi2.2.2.2 _).mp hhi_mem).2
    exact segD_mono_u hlf hcov u hu_edge e hi2.1 hlo_le hi1.2.1 hhi_le hi2.2.2.1
  · simp only [ite_eq_right h1]
    by_cases h2 : (clipParamSet e K₂).Nonempty
    · simp only [ite_eq_left h2]
      exact segD_nonneg_u hlf hcov u hu_edge e
        (clipParamSet_eq_Icc e hc₂ hcv₂ h2).1
        (clipParamSet_eq_Icc e hc₂ hcv₂ h2).2.2.1
    · simp only [ite_eq_right h2, le_refl]

/-- Every point of `rotSquare o e₁ e₂ (8 * r)` lies in `closedBall o (12 * r + 2)` for `r ≥ 0`. -/
lemma rotSquare_eight_subset_closedBall {o e₁ e₂ : Plane} {r : ℝ}
    (hf : IsOrthoFrame e₁ e₂) (hr : 0 ≤ r) :
    rotSquare o e₁ e₂ (8 * r) ⊆ Metric.closedBall o (12 * r + 2) := by
  intro z hz
  rw [Metric.mem_closedBall]
  have hd := dist_le_of_mem_rotSquare hf (by positivity) hz
  have hsq : Real.sqrt 2 ≤ 3 / 2 := by
    have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  nlinarith

/-- Key `segD` lower bound for `|τ_s * τ_t|` along any clipped segment `J = [t₁, t₂]`:
`e.a * |τ_s * τ_t| * (t₂ - t₁) ≤ 2 * segD u e t₁ t₂`. -/
lemma seg_cross_weight_le_two_segD_u {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (u : Plane → ℝ) (hu_edge : EdgeLip1 p u)
    (e : VoronoiEdge (sites p)) {e₁ e₂ : Plane}
    (h_cross : |inner ℝ e.tau e₁ * inner ℝ e.tau e₂| ≤ 2 * theta e)
    {t₁ t₂ : ℝ} (ht₁0 : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂l : t₂ ≤ e.ell) :
    e.a * |inner ℝ e.tau e₁ * inner ℝ e.tau e₂| * (t₂ - t₁) ≤
      2 * segD (u) e t₁ t₂ := by
  rw [segD_eq_mul _ e ht₁₂]
  have hdu := (abs_le.mp (hu_edge e ht₁0 ht₁₂ ht₂l)).2
  have hlen : 0 ≤ t₂ - t₁ := sub_nonneg.mpr ht₁₂
  have hθ : theta e * (t₂ - t₁) ≤ (1 + theta e) * (t₂ - t₁) - deltaU (u) e t₁ t₂ := by
    nlinarith
  have h1 : |inner ℝ e.tau e₁ * inner ℝ e.tau e₂| * (t₂ - t₁) ≤
      2 * ((1 + theta e) * (t₂ - t₁) - deltaU (u) e t₁ t₂) := by
    nlinarith [h_cross, hθ]
  have h2 := mul_le_mul_of_nonneg_left h1 e.a_pos.le
  linarith

/-- Key Step 3 estimate on the test function `H(s, t) := (s - s_-) - u(framePt o e₁ e₂ s t) + u(framePt o e₁ e₂ s_- t)`:
for every subsegment `[t₁, t₂] ⊆ [0, e.ell]` contained in `R ⊆ 8I`,
`e.a * |τ_s| * |H(t₂) - H(t₁)| ≤ 5 * segD u e t₁ t₂`. -/
theorem testFunc_H_edge_bound_u {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {o e₁ e₂ : Plane} (u : Plane → ℝ) (hu_edge : EdgeLip1 p u) (hf : IsOrthoFrame e₁ e₂)
    (h_diag : ∀ (e : VoronoiEdge (sites p)) {z : ℝ}, -1 ≤ z → z ≤ 1 →
      |inner ℝ e.tau e₁ ^ 2 - inner ℝ e.tau e₁ * z| ≤ 3 * (theta e + (1 - z)))
    (h_cross : ∀ e : VoronoiEdge (sites p),
      |inner ℝ e.tau e₁ * inner ℝ e.tau e₂| ≤ 2 * theta e)
    {s_lo a : ℝ} (hLip : LipschitzOnWith 1 (u) (rotSquare o e₁ e₂ a))
    (hs_lo : |s_lo| ≤ a)
    (e : VoronoiEdge (sites p)) {t₁ t₂ : ℝ}
    (ht₁0 : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂l : t₂ ≤ e.ell)
    (hin1 : edgePt e t₁ ∈ rotSquare o e₁ e₂ a)
    (hin2 : edgePt e t₂ ∈ rotSquare o e₁ e₂ a) :
    let H : Plane → ℝ := fun w =>
      (inner ℝ e₁ (w - o) - s_lo) - u w + u (framePt o e₁ e₂ s_lo (inner ℝ e₂ (w - o)))
    e.a * |inner ℝ e.tau e₁| * |H (edgePt e t₂) - H (edgePt e t₁)| ≤
      5 * segD u e t₁ t₂ := by
  intro H
  rcases eq_or_lt_of_le ht₁₂ with rfl | hlt
  · simp [segD]
  have hL : 0 < t₂ - t₁ := sub_pos.mpr hlt
  set τs := inner ℝ e.tau e₁
  set τt := inner ℝ e.tau e₂
  have hs_diff : inner ℝ e₁ (edgePt e t₂ - o) - inner ℝ e₁ (edgePt e t₁ - o) = τs * (t₂ - t₁) := by
    have : edgePt e t₂ - edgePt e t₁ = (t₂ - t₁) • e.tau := by
      unfold edgePt; rw [sub_smul]; abel
    rw [← inner_sub_right, show edgePt e t₂ - o - (edgePt e t₁ - o) = edgePt e t₂ - edgePt e t₁ by abel,
      this, real_inner_smul_right, real_inner_comm]
    dsimp only [τs]; ring
  have ht_diff : inner ℝ e₂ (edgePt e t₂ - o) - inner ℝ e₂ (edgePt e t₁ - o) = τt * (t₂ - t₁) := by
    have : edgePt e t₂ - edgePt e t₁ = (t₂ - t₁) • e.tau := by
      unfold edgePt; rw [sub_smul]; abel
    rw [← inner_sub_right, show edgePt e t₂ - o - (edgePt e t₁ - o) = edgePt e t₂ - edgePt e t₁ by abel,
      this, real_inner_smul_right, real_inner_comm]
    dsimp only [τt]; ring
  set z : ℝ := deltaU u e t₁ t₂ / (t₂ - t₁)
  have hdu_abs : |deltaU u e t₁ t₂| ≤ t₂ - t₁ := hu_edge e ht₁0 ht₁₂ ht₂l
  have hz_abs : |z| ≤ 1 := by
    simp only [z, abs_div, abs_of_pos hL]
    exact (div_le_one hL).mpr hdu_abs
  have hz_lo : -1 ≤ z := (abs_le.mp hz_abs).1
  have hz_hi : z ≤ 1 := (abs_le.mp hz_abs).2
  have hleft_mem : ∀ w ∈ rotSquare o e₁ e₂ a,
      framePt o e₁ e₂ s_lo (inner ℝ e₂ (w - o)) ∈ rotSquare o e₁ e₂ a := by
    intro w hw
    obtain ⟨sw, tw, _, htw, rfl⟩ := hw
    refine ⟨s_lo, tw, hs_lo, htw, ?_⟩
    rw [real_inner_comm (framePt o e₁ e₂ sw tw - o) e₂, hf.inner_framePt_sub_e₂]
  have hleft_lip :
      |u (framePt o e₁ e₂ s_lo (inner ℝ e₂ (edgePt e t₂ - o))) -
       u (framePt o e₁ e₂ s_lo (inner ℝ e₂ (edgePt e t₁ - o)))| ≤ |τt| * (t₂ - t₁) := by
    have h := hLip.dist_le_mul _ (hleft_mem _ hin2) _ (hleft_mem _ hin1)
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at h
    have hdist : dist (framePt o e₁ e₂ s_lo (inner ℝ e₂ (edgePt e t₂ - o)))
        (framePt o e₁ e₂ s_lo (inner ℝ e₂ (edgePt e t₁ - o))) = |τt| * (t₂ - t₁) := by
      have hsq := hf.dist_sq_eq o s_lo (inner ℝ e₂ (edgePt e t₂ - o))
        s_lo (inner ℝ e₂ (edgePt e t₁ - o))
      rw [sub_self, zero_pow two_ne_zero, zero_add, ht_diff] at hsq
      have hsq' : dist (framePt o e₁ e₂ s_lo (inner ℝ e₂ (edgePt e t₂ - o)))
          (framePt o e₁ e₂ s_lo (inner ℝ e₂ (edgePt e t₁ - o))) ^ 2 = (|τt| * (t₂ - t₁)) ^ 2 := by
        rw [hsq, mul_pow, mul_pow, sq_abs]
      nlinarith [dist_nonneg (x := framePt o e₁ e₂ s_lo (inner ℝ e₂ (edgePt e t₂ - o)))
          (y := framePt o e₁ e₂ s_lo (inner ℝ e₂ (edgePt e t₁ - o))),
        mul_nonneg (abs_nonneg τt) hL.le]
    rwa [hdist] at h
  have hΔH : H (edgePt e t₂) - H (edgePt e t₁) =
      (τs - z) * (t₂ - t₁) +
      (u (framePt o e₁ e₂ s_lo (inner ℝ e₂ (edgePt e t₂ - o))) -
       u (framePt o e₁ e₂ s_lo (inner ℝ e₂ (edgePt e t₁ - o)))) := by
    have hzu : z * (t₂ - t₁) = deltaU u e t₁ t₂ := div_mul_cancel₀ _ hL.ne'
    simp only [H, deltaU] at hzu ⊢
    linarith [hs_diff, hzu]
  have htri : |τs| * |H (edgePt e t₂) - H (edgePt e t₁)| ≤
      |τs ^ 2 - τs * z| * (t₂ - t₁) + |τs * τt| * (t₂ - t₁) := by
    rw [hΔH]
    set du_l := u (framePt o e₁ e₂ s_lo (inner ℝ e₂ (edgePt e t₂ - o))) -
      u (framePt o e₁ e₂ s_lo (inner ℝ e₂ (edgePt e t₁ - o)))
    calc |τs| * |(τs - z) * (t₂ - t₁) + du_l|
        ≤ |τs| * (|(τs - z) * (t₂ - t₁)| + |du_l|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
      _ ≤ |τs| * (|(τs - z) * (t₂ - t₁)| + |τt| * (t₂ - t₁)) :=
          mul_le_mul_of_nonneg_left (add_le_add_right hleft_lip _) (abs_nonneg _)
      _ = |τs| * |τs - z| * (t₂ - t₁) + |τs| * |τt| * (t₂ - t₁) := by
          rw [abs_mul, abs_of_pos hL]; ring
      _ = |τs ^ 2 - τs * z| * (t₂ - t₁) + |τs * τt| * (t₂ - t₁) := by
          have hsq_eq : |τs| * |τs - z| = |τs ^ 2 - τs * z| := by
            rw [← abs_mul]; congr 1; ring
          rw [hsq_eq, ← abs_mul τs τt]
  have hd := h_diag e hz_lo hz_hi
  have hc := h_cross e
  have hsum : |τs ^ 2 - τs * z| + |τs * τt| ≤ 5 * (theta e + (1 - z)) := by
    have hθ : 0 ≤ theta e := theta_nonneg e
    nlinarith
  have hsegD_eq : segD u e t₁ t₂ = e.a * (theta e + (1 - z)) * (t₂ - t₁) := by
    rw [segD_eq_mul u e ht₁₂]
    have hzu : z * (t₂ - t₁) = deltaU u e t₁ t₂ := div_mul_cancel₀ _ hL.ne'
    have hinner : (1 + theta e) * (t₂ - t₁) - deltaU u e t₁ t₂ = (theta e + (1 - z)) * (t₂ - t₁) := by
      rw [← hzu]; ring
    rw [hinner]; ring
  rw [hsegD_eq]
  have hcomb : |τs| * |H (edgePt e t₂) - H (edgePt e t₁)| ≤ 5 * (theta e + (1 - z)) * (t₂ - t₁) :=
    calc |τs| * |H (edgePt e t₂) - H (edgePt e t₁)|
        ≤ |τs ^ 2 - τs * z| * (t₂ - t₁) + |τs * τt| * (t₂ - t₁) := htri
      _ = (|τs ^ 2 - τs * z| + |τs * τt|) * (t₂ - t₁) := by ring
      _ ≤ 5 * (theta e + (1 - z)) * (t₂ - t₁) := mul_le_mul_of_nonneg_right hsum hL.le
  calc e.a * |τs| * |H (edgePt e t₂) - H (edgePt e t₁)|
      = e.a * (|τs| * |H (edgePt e t₂) - H (edgePt e t₁)|) := by ring
    _ ≤ e.a * (5 * (theta e + (1 - z)) * (t₂ - t₁)) :=
        mul_le_mul_of_nonneg_left hcomb e.a_pos.le
    _ = 5 * (e.a * (theta e + (1 - z)) * (t₂ - t₁)) := by ring

/-- the average bound is `(2 / (b - a)) * δ`. -/
lemma exists_generalPos_cross_line_in_Ioo_u {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {o e₁ e₂ z : Plane} (u : Plane → ℝ) (hu_edge : EdgeLip1 p u) {r R : ℝ} (_hr : 0 < r) (hR : 0 ≤ R)
    (hf : IsOrthoFrame e₁ e₂)
    (h_cross : ∀ e : VoronoiEdge (sites p),
      |inner ℝ e.tau e₁ * inner ℝ e.tau e₂| ≤ 2 * theta e)
    {a b : ℝ} (hab : a < b) (avoid : Finset ℝ)
    (E : Finset (VoronoiEdge (sites p)))
    (hE_sub : E ⊆ edgesTouchingBall p hlf hcov z R hR) :
    ∃ t₀ ∈ Set.Ioo a b, t₀ ∉ avoid ∧ IsGeneralPosLine p hlf hcov o e₂ z R hR t₀ ∧
      ∑ e ∈ E.filter (fun e =>
        ∃ s : ℝ, framePt o e₁ e₂ s t₀ ∈ e.voronoiOpenSeg ∧
          framePt o e₁ e₂ s t₀ ∈ interior (rotSquare o e₁ e₂ (8 * r))),
        e.a * |inner ℝ e.tau e₁| ≤
        (2 / (b - a)) * ∑ e ∈ E, clipD (u) e (rotSquare o e₁ e₂ (8 * r)) := by
  classical
  let K := rotSquare o e₁ e₂ (8 * r)
  have hKc : IsClosed K := isClosed_rotSquare hf.norm_e₁ hf.norm_e₂ hf.orth (8 * r)
  have hKcv : Convex ℝ K := convex_rotSquare o e₁ e₂ (8 * r)
  let w : VoronoiEdge (sites p) → ℝ := fun e => e.a * |inner ℝ e.tau e₁|
  have hw : ∀ e ∈ E, 0 ≤ w e := fun e _ => mul_nonneg e.a_pos.le (abs_nonneg _)
  obtain ⟨t₀, ht₀_Ioo, ht₀_avoid, hgp, hsum⟩ :=
    exists_generalPos_weighted_t_clipped p hlf hcov hR hf hKc hKcv hab avoid E hE_sub w hw
  refine ⟨t₀, ht₀_Ioo, ht₀_avoid, hgp, hsum.trans ?_⟩
  have hbound : ∑ e ∈ E,
      (if (clipParamSet e K).Nonempty then
        w e * |inner ℝ e.tau e₂| * (clipParamHi e K - clipParamLo e K)
      else 0) ≤
      2 * ∑ e ∈ E, clipD (u) e K := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    dsimp only [clipD]
    split_ifs with hne
    · have hi := clipParamSet_eq_Icc e hKc hKcv hne
      have hseg := seg_cross_weight_le_two_segD_u p hlf hcov u hu_edge e (h_cross e) hi.1 hi.2.1 hi.2.2.1
      rw [abs_mul] at hseg
      simpa only [w, mul_assoc] using hseg
    · simp
  have hpos : 0 ≤ 1 / (b - a) := by positivity
  calc (1 / (b - a)) * ∑ e ∈ E,
        (if (clipParamSet e K).Nonempty then
          w e * |inner ℝ e.tau e₂| * (clipParamHi e K - clipParamLo e K)
        else 0)
      ≤ (1 / (b - a)) * (2 * ∑ e ∈ E, clipD (u) e K) :=
        mul_le_mul_of_nonneg_left hbound hpos
    _ = (2 / (b - a)) * ∑ e ∈ E, clipD (u) e K := by ring

set_option maxHeartbeats 1600000 in
/-- **Single-direction rectangle flux bound**:
for any orthonormal frame `(o, e₁, e₂)` with `h_diag`, `h_cross`, and `u = u`
`1`-Lipschitz on `8I = rotSquare o e₁ e₂ (8 * r)`, if the `e₂`-span of sites nearest to
points of `I = rotSquare o e₁ e₂ r` exceeds `350 * δ / r`, then there exist
`s_lo ∈ (-5r, -4r)`, `s_hi ∈ (4r, 5r)`, `t_lo ∈ (-3r, -r)`, `t_hi ∈ (r, 3r)`, and
`t_R ∈ (t_lo, t_hi)` such that
`(s_hi - s_lo) - (u(s_hi, t_R) - u(s_lo, t_R)) < r / 5`. -/
theorem exists_right_crossing_H_lt_u {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {o e₁ e₂ z : Plane} (u : Plane → ℝ) (hu_edge : EdgeLip1 p u) {r : ℝ} (hr : 0 < r)
    (hf : IsOrthoFrame e₁ e₂)
    (h_diag : ∀ (e : VoronoiEdge (sites p)) {y : ℝ}, -1 ≤ y → y ≤ 1 →
      |inner ℝ e.tau e₁ ^ 2 - inner ℝ e.tau e₁ * y| ≤ 3 * (theta e + (1 - y)))
    (h_cross : ∀ e : VoronoiEdge (sites p),
      |inner ℝ e.tau e₁ * inner ℝ e.tau e₂| ≤ 2 * theta e)
    (hK_sub : rotSquare o e₁ e₂ (8 * r) ⊆ Metric.closedBall z 30)
    (hLip : LipschitzOnWith 1 (u) (rotSquare o e₁ e₂ (8 * r)))
    (hWt_gt : ∃ x₁ ∈ rotSquare o e₁ e₂ r, ∃ x₂ ∈ rotSquare o e₁ e₂ r,
      ∃ q₁ ∈ nearestSites p hlf hcov x₁, ∃ q₂ ∈ nearestSites p hlf hcov x₂,
        350 * (∑ e ∈ ballEdges p hlf hcov z 30 (by norm_num),
          clipD (u) e (rotSquare o e₁ e₂ (8 * r))) / r <
          inner ℝ (q₂ - q₁) e₂) :
    ∃ s_lo ∈ Set.Ioo (-5 * r) (-4 * r), ∃ s_hi ∈ Set.Ioo (4 * r) (5 * r),
    ∃ t_lo ∈ Set.Ioo (-3 * r) (-r), ∃ t_hi ∈ Set.Ioo r (3 * r),
    ∃ t_R ∈ Set.Ioo t_lo t_hi,
      (s_hi - s_lo) -
        (u (framePt o e₁ e₂ s_hi t_R) - u (framePt o e₁ e₂ s_lo t_R)) < r / 5 := by
  classical
  let K := rotSquare o e₁ e₂ (8 * r)
  let E := ballEdges p hlf hcov z 30 (by norm_num)
  set δ : ℝ := ∑ e ∈ E, clipD u e K
  have hKc : IsClosed K := isClosed_rotSquare hf.norm_e₁ hf.norm_e₂ hf.orth (8 * r)
  have hKcv : Convex ℝ K := convex_rotSquare o e₁ e₂ (8 * r)
  have hδ_nn : 0 ≤ δ := Finset.sum_nonneg fun e _ => by
    dsimp only [clipD]
    split_ifs with hne
    · have hi := clipParamSet_eq_Icc e hKc hKcv hne
      exact segD_nonneg_u hlf hcov u hu_edge e hi.1 hi.2.2.1
    · exact le_rfl
  -- Step 1: Pick general-position vertical lines `s_lo ∈ (-5r, -4r)` and `s_hi ∈ (4r, 5r)`.
  obtain ⟨s_lo, hs_lo_mem, _, hgp_s_lo⟩ :=
    exists_generalPos_t_in_Ioo p hlf hcov o e₁ z 30 (by norm_num)
      (a := -5 * r) (b := -4 * r) (by linarith) ∅
  obtain ⟨s_hi, hs_hi_mem, _, hgp_s_hi⟩ :=
    exists_generalPos_t_in_Ioo p hlf hcov o e₁ z 30 (by norm_num)
      (a := 4 * r) (b := 5 * r) (by linarith) ∅
  -- Collect all `t`-coordinates where edges in `E` cross `s = s_lo` or `s = s_hi`, to avoid corners.
  let crossT : VoronoiEdge (sites p) → ℝ → Finset ℝ := fun e s0 =>
    if h : ∃ t : ℝ, framePt o e₁ e₂ s0 t ∈ e.voronoiSeg then {h.choose} else ∅
  let avoidT : Finset ℝ := E.biUnion fun e => crossT e s_lo ∪ crossT e s_hi
  -- Step 2: Pick general-position horizontal lines `t_lo ∈ (-3r, -r)` and `t_hi ∈ (r, 3r)`
  -- with cross-weight at most `δ / r` each, avoiding all corners on `s_lo` and `s_hi`.
  obtain ⟨t_lo, ht_lo_mem, ht_lo_avoid, hgp_t_lo, hbot_wt⟩ :=
    exists_generalPos_cross_line_in_Ioo_u p hlf hcov u hu_edge hr (by norm_num) hf h_cross
      (a := -3 * r) (b := -r) (by linarith) avoidT E Finset.Subset.rfl
  obtain ⟨t_hi, ht_hi_mem, ht_hi_avoid, hgp_t_hi, htop_wt⟩ :=
    exists_generalPos_cross_line_in_Ioo_u p hlf hcov u hu_edge hr (by norm_num) hf h_cross
      (a := r) (b := 3 * r) (by linarith) avoidT E Finset.Subset.rfl
  have hbot_le :
      ∑ e ∈ E.filter (fun e =>
        ∃ s : ℝ, framePt o e₁ e₂ s t_lo ∈ e.voronoiOpenSeg ∧ framePt o e₁ e₂ s t_lo ∈ interior K),
        e.a * |inner ℝ e.tau e₁| ≤ δ / r := by
    have heq : (2 : ℝ) / (-r - (-3 * r)) = 1 / r := by field_simp; ring
    rw [heq] at hbot_wt
    simpa only [δ, one_div_mul_eq_div] using hbot_wt
  have htop_le :
      ∑ e ∈ E.filter (fun e =>
        ∃ s : ℝ, framePt o e₁ e₂ s t_hi ∈ e.voronoiOpenSeg ∧ framePt o e₁ e₂ s t_hi ∈ interior K),
        e.a * |inner ℝ e.tau e₁| ≤ δ / r := by
    have heq : (2 : ℝ) / (3 * r - r) = 1 / r := by field_simp; ring
    rw [heq] at htop_wt
    simpa only [δ, one_div_mul_eq_div] using htop_wt
  -- Step 3: Rectangle `R = [s_lo, s_hi] × [t_lo, t_hi] ⊆ K` and test function `H`.
  let R_rect := frameRect o e₁ e₂ s_lo s_hi t_lo t_hi
  have hs_lo_abs : |s_lo| ≤ 8 * r := abs_le.mpr ⟨by linarith [hs_lo_mem.1], by linarith [hs_lo_mem.2]⟩
  have hs_hi_abs : |s_hi| ≤ 8 * r := abs_le.mpr ⟨by linarith [hs_hi_mem.1], by linarith [hs_hi_mem.2]⟩
  have ht_lo_abs : |t_lo| ≤ 8 * r := abs_le.mpr ⟨by linarith [ht_lo_mem.1], by linarith [ht_lo_mem.2]⟩
  have ht_hi_abs : |t_hi| ≤ 8 * r := abs_le.mpr ⟨by linarith [ht_hi_mem.1], by linarith [ht_hi_mem.2]⟩
  have hR_sub_K : R_rect ⊆ K :=
    frameRect_subset_rotSquare (by linarith [hs_lo_mem.1]) (by linarith [hs_hi_mem.2])
      (by linarith [ht_lo_mem.1]) (by linarith [ht_hi_mem.2])
  have hRc : IsClosed R_rect := isClosed_frameRect hf s_lo s_hi t_lo t_hi
  have hRcv : Convex ℝ R_rect := convex_frameRect o e₁ e₂ s_lo s_hi t_lo t_hi
  let H : Plane → ℝ := fun w =>
    (inner ℝ e₁ (w - o) - s_lo) - u w + u (framePt o e₁ e₂ s_lo (inner ℝ e₂ (w - o)))
  have hH_left : ∀ t : ℝ, H (framePt o e₁ e₂ s_lo t) = 0 := by
    intro t
    dsimp only [H]
    rw [real_inner_comm (framePt o e₁ e₂ s_lo t - o) e₁, hf.inner_framePt_sub_e₁,
        real_inner_comm (framePt o e₁ e₂ s_lo t - o) e₂, hf.inner_framePt_sub_e₂]
    ring
  have hH_bounds : ∀ w ∈ R_rect, 0 ≤ H w ∧ H w ≤ 20 * r := by
    intro w hw
    have hwK : w ∈ K := hR_sub_K hw
    obtain ⟨sw, tw, hsw, htw, rfl⟩ := hw
    have hsw_abs : |sw| ≤ 8 * r := abs_le.mpr ⟨by linarith [hs_lo_mem.1, hsw.1], by linarith [hs_hi_mem.2, hsw.2]⟩
    have htw_abs : |tw| ≤ 8 * r := abs_le.mpr ⟨by linarith [ht_lo_mem.1, htw.1], by linarith [ht_hi_mem.2, htw.2]⟩
    have hlK : framePt o e₁ e₂ s_lo tw ∈ K := ⟨s_lo, tw, hs_lo_abs, htw_abs, rfl⟩
    have hdu := hLip.dist_le_mul _ hwK _ hlK
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at hdu
    have hdist : dist (framePt o e₁ e₂ sw tw) (framePt o e₁ e₂ s_lo tw) = sw - s_lo := by
      have hsq := hf.dist_sq_eq o sw tw s_lo tw
      rw [sub_self, zero_pow two_ne_zero, add_zero] at hsq
      nlinarith [dist_nonneg (x := framePt o e₁ e₂ sw tw) (y := framePt o e₁ e₂ s_lo tw), hsw.1]
    rw [hdist] at hdu
    have hH_eq : H (framePt o e₁ e₂ sw tw) =
        (sw - s_lo) - (u (framePt o e₁ e₂ sw tw) - u (framePt o e₁ e₂ s_lo tw)) := by
      dsimp only [H]
      rw [real_inner_comm (framePt o e₁ e₂ sw tw - o) e₁, hf.inner_framePt_sub_e₁,
          real_inner_comm (framePt o e₁ e₂ sw tw - o) e₂, hf.inner_framePt_sub_e₂]
      ring
    rw [hH_eq]
    have hab := abs_le.mp hdu
    exact ⟨by linarith, by linarith [hs_lo_mem.1, hs_hi_mem.2, hsw.2]⟩
  -- Helper: no edge in `E` hits a corner of `R_rect`.
  have hno_corner : ∀ e ∈ E, ∀ s0 ∈ ({s_lo, s_hi} : Set ℝ), ∀ t0 ∈ ({t_lo, t_hi} : Set ℝ),
      framePt o e₁ e₂ s0 t0 ∉ e.voronoiSeg := by
    intro e he s0 hs0 t0 ht0 hmem
    have hgp_s : IsGeneralPosLine p hlf hcov o e₁ z 30 (by norm_num) s0 := by
      rcases hs0 with rfl | rfl <;> assumption
    have htau_s_ne : inner ℝ e.tau e₁ ≠ 0 :=
      (generalPosLine_edge_transverse hf.swap hgp_s he
        (by rwa [show framePt o e₂ e₁ t0 s0 = framePt o e₁ e₂ s0 t0 by unfold framePt; abel])).1
    have hex : ∃ t : ℝ, framePt o e₁ e₂ s0 t ∈ e.voronoiSeg := ⟨t0, hmem⟩
    have huniq : hex.choose = t0 := by
      exact generalPosLine_edge_unique_s hf.swap htau_s_ne
        (by rw [show framePt o e₂ e₁ hex.choose s0 = framePt o e₁ e₂ s0 hex.choose by unfold framePt; abel]; exact hex.choose_spec)
        (by rwa [show framePt o e₂ e₁ t0 s0 = framePt o e₁ e₂ s0 t0 by unfold framePt; abel])
    have ht_mem_avoid : t0 ∈ avoidT := by
      refine Finset.mem_biUnion.mpr ⟨e, he, ?_⟩
      rcases hs0 with rfl | rfl
      · refine Finset.mem_union_left _ ?_
        dsimp only [crossT]; simp only [dite_eq_left hex, Finset.mem_singleton, huniq]
      · refine Finset.mem_union_right _ ?_
        dsimp only [crossT]; simp only [dite_eq_left hex, Finset.mem_singleton, huniq]
    rcases ht0 with rfl | rfl
    · exact ht_lo_avoid ht_mem_avoid
    · exact ht_hi_avoid ht_mem_avoid
  -- Step 4: Right boundary crossing set `C_right` and lower bound `∑_{C_right} w_e > 348 * δ / r`.
  let C_right := crossingEdges p hlf hcov z 30 (by norm_num) o e₂ e₁ t_lo t_hi s_hi
  let w_edge : VoronoiEdge (sites p) → ℝ := fun e => e.a * |inner ℝ e.tau e₁|
  have hw_nn : ∀ e, 0 ≤ w_edge e := fun e => mul_nonneg e.a_pos.le (abs_nonneg _)
  have hright_lb : 348 * δ / r < ∑ e ∈ C_right, w_edge e := by
    obtain ⟨x₁, hx₁, x₂, hx₂, q₁, hq₁, q₂, hq₂, hgt⟩ := hWt_gt
    obtain ⟨s₁, t₁, hs₁, ht₁, rfl⟩ := hx₁
    obtain ⟨s₂, t₂, hs₂, ht₂, rfl⟩ := hx₂
    have hbot1_in : ∀ s ∈ Set.Icc (min s₁ s_hi) (max s₁ s_hi),
        framePt o e₁ e₂ s t_lo ∈ Metric.closedBall z 30 := fun s hs =>
      hK_sub ⟨s, t_lo, abs_le.mpr
        ⟨le_trans (le_min (by linarith [(abs_le.mp hs₁).1]) (by linarith [hs_hi_mem.1])) hs.1,
         le_trans hs.2 (max_le (by linarith [(abs_le.mp hs₁).2]) (by linarith [hs_hi_mem.2]))⟩,
        ht_lo_abs, rfl⟩
    have htop2_in : ∀ s ∈ Set.Icc (min s₂ s_hi) (max s₂ s_hi),
        framePt o e₁ e₂ s t_hi ∈ Metric.closedBall z 30 := fun s hs =>
      hK_sub ⟨s, t_hi, abs_le.mpr
        ⟨le_trans (le_min (by linarith [(abs_le.mp hs₂).1]) (by linarith [hs_hi_mem.1])) hs.1,
         le_trans hs.2 (max_le (by linarith [(abs_le.mp hs₂).2]) (by linarith [hs_hi_mem.2]))⟩,
        ht_hi_abs, rfl⟩
    have hright_in : ∀ t ∈ Set.Icc t_lo t_hi,
        framePt o e₂ e₁ t s_hi ∈ Metric.closedBall z 30 := fun t ht =>
      hK_sub ⟨s_hi, t, hs_hi_abs,
        abs_le.mpr ⟨by linarith [ht_lo_mem.1, ht.1], by linarith [ht_hi_mem.2, ht.2]⟩,
        by unfold framePt; abel⟩
    obtain ⟨p_b1, hpb1⟩ := nearestSites_nonempty p hlf hcov (framePt o e₁ e₂ s₁ t_lo)
    obtain ⟨p_t2, hpt2⟩ := nearestSites_nonempty p hlf hcov (framePt o e₁ e₂ s₂ t_hi)
    obtain ⟨p_rb, hprb⟩ := nearestSites_nonempty p hlf hcov (framePt o e₂ e₁ t_lo s_hi)
    obtain ⟨p_rt, hprt⟩ := nearestSites_nonempty p hlf hcov (framePt o e₂ e₁ t_hi s_hi)
    have hp_b1_s := (mem_nearestSites p hlf hcov _).mp hpb1
    have hp_t2_s := (mem_nearestSites p hlf hcov _).mp hpt2
    have hq₁_s := (mem_nearestSites p hlf hcov _).mp hq₁
    have hq₂_s := (mem_nearestSites p hlf hcov _).mp hq₂
    have hmono1 : inner ℝ p_b1 e₂ ≤ inner ℝ q₁ e₂ := by
      have hm := voronoi_frame_monotonicity hf.swap hp_b1_s.1 hq₁_s.1 hp_b1_s.2 hq₁_s.2
        ((hf.swap.inner_framePt_sub_e₂ o t_lo s₁).trans (hf.swap.inner_framePt_sub_e₂ o t₁ s₁).symm |>
          fun h => by simpa only [show framePt o e₂ e₁ t_lo s₁ = framePt o e₁ e₂ s₁ t_lo by unfold framePt; abel,
            show framePt o e₂ e₁ t₁ s₁ = framePt o e₁ e₂ s₁ t₁ by unfold framePt; abel] using h)
      have hdiff_t : inner ℝ (framePt o e₁ e₂ s₁ t₁ - framePt o e₁ e₂ s₁ t_lo) e₂ = t₁ - t_lo := by
        rw [show framePt o e₁ e₂ s₁ t₁ - framePt o e₁ e₂ s₁ t_lo =
          (framePt o e₁ e₂ s₁ t₁ - o) - (framePt o e₁ e₂ s₁ t_lo - o) by abel,
          inner_sub_left, hf.inner_framePt_sub_e₂, hf.inner_framePt_sub_e₂]
      rw [hdiff_t, inner_sub_left] at hm
      have hpos : 0 < t₁ - t_lo := by linarith [(abs_le.mp ht₁).1, ht_lo_mem.2]
      nlinarith
    have hmono2 : inner ℝ q₂ e₂ ≤ inner ℝ p_t2 e₂ := by
      have hm := voronoi_frame_monotonicity hf.swap hq₂_s.1 hp_t2_s.1 hq₂_s.2 hp_t2_s.2
        ((hf.swap.inner_framePt_sub_e₂ o t₂ s₂).trans (hf.swap.inner_framePt_sub_e₂ o t_hi s₂).symm |>
          fun h => by simpa only [show framePt o e₂ e₁ t₂ s₂ = framePt o e₁ e₂ s₂ t₂ by unfold framePt; abel,
            show framePt o e₂ e₁ t_hi s₂ = framePt o e₁ e₂ s₂ t_hi by unfold framePt; abel] using h)
      have hdiff_t : inner ℝ (framePt o e₁ e₂ s₂ t_hi - framePt o e₁ e₂ s₂ t₂) e₂ = t_hi - t₂ := by
        rw [show framePt o e₁ e₂ s₂ t_hi - framePt o e₁ e₂ s₂ t₂ =
          (framePt o e₁ e₂ s₂ t_hi - o) - (framePt o e₁ e₂ s₂ t₂ - o) by abel,
          inner_sub_left, hf.inner_framePt_sub_e₂, hf.inner_framePt_sub_e₂]
      rw [hdiff_t, inner_sub_left] at hm
      have hpos : 0 < t_hi - t₂ := by linarith [(abs_le.mp ht₂).2, ht_hi_mem.1]
      nlinarith
    have hbot_span : |inner ℝ p_rb e₂ - inner ℝ p_b1 e₂| ≤ δ / r := by
      have hs := span_le_sum_crossing p hlf hcov (by norm_num) hf
        hbot1_in hgp_t_lo
        (s_a := s₁) (s_b := s_hi)
        ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
        hpb1 (by rwa [show framePt o e₁ e₂ s_hi t_lo = framePt o e₂ e₁ t_lo s_hi by unfold framePt; abel])
        (fun q => inner ℝ q e₂)
      refine hs.trans ?_
      have hsum_eq : ∑ e ∈ crossingEdges p hlf hcov z 30 (by norm_num) o e₁ e₂ (min s₁ s_hi) (max s₁ s_hi) t_lo,
          |inner ℝ e.qSite e₂ - inner ℝ e.pSite e₂| =
          ∑ e ∈ crossingEdges p hlf hcov z 30 (by norm_num) o e₁ e₂ (min s₁ s_hi) (max s₁ s_hi) t_lo,
            e.a * |inner ℝ e.tau e₁| := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← inner_sub_left, e.q_sub_p, real_inner_smul_left, abs_mul, abs_of_pos e.a_pos]
        congr 1
        unfold VoronoiEdge.normal
        have hrot : e₂ = rot90 e₁ ∨ e₂ = -rot90 e₁ := by
          have hd := eq_smul_rot90_of_inner_eq_zero hf.norm_e₁ hf.orth
          set k := inner ℝ (rot90 e₁) e₂
          have hnorm : |k| = 1 := by
            have := congrArg norm hd
            rw [hf.norm_e₂, norm_smul, Real.norm_eq_abs, norm_rot90, hf.norm_e₁, mul_one] at this
            exact this.symm
          rcases eq_or_eq_neg_of_abs_eq hnorm with hk1 | hk1
          · left; rw [hd, hk1, one_smul]
          · right; rw [hd, hk1, neg_one_smul]
        rcases hrot with h | h
        · rw [h, inner_rot90_rot90]
        · rw [h, inner_neg_right, inner_rot90_rot90, abs_neg]
      have hsub_C : crossingEdges p hlf hcov z 30 (by norm_num) o e₁ e₂ (min s₁ s_hi) (max s₁ s_hi) t_lo ⊆
          E.filter (fun e =>
            ∃ s : ℝ, framePt o e₁ e₂ s t_lo ∈ e.voronoiOpenSeg ∧ framePt o e₁ e₂ s t_lo ∈ interior K) := by
        intro e he
        obtain ⟨heE, s, hs, hopen⟩ := (mem_crossingEdges p hlf hcov z 30 (by norm_num) o e₁ e₂ _ _ _).mp he
        exact Finset.mem_filter.mpr ⟨heE, s, hopen,
          mem_interior_rotSquare_of_abs_lt hf
            (abs_lt.mpr
              ⟨lt_of_lt_of_le (lt_min (by linarith [(abs_le.mp hs₁).1]) (by linarith [hs_hi_mem.1])) hs.1,
               lt_of_le_of_lt hs.2 (max_lt (by linarith [(abs_le.mp hs₁).2]) (by linarith [hs_hi_mem.2]))⟩)
            (abs_lt.mpr ⟨by linarith [ht_lo_mem.1], by linarith [ht_lo_mem.2]⟩)⟩
      calc ∑ e ∈ crossingEdges p hlf hcov z 30 (by norm_num) o e₁ e₂ (min s₁ s_hi) (max s₁ s_hi) t_lo,
              |inner ℝ e.qSite e₂ - inner ℝ e.pSite e₂|
          = ∑ e ∈ crossingEdges p hlf hcov z 30 (by norm_num) o e₁ e₂ (min s₁ s_hi) (max s₁ s_hi) t_lo,
              e.a * |inner ℝ e.tau e₁| := hsum_eq
        _ ≤ ∑ e ∈ E.filter (fun e =>
              ∃ s : ℝ, framePt o e₁ e₂ s t_lo ∈ e.voronoiOpenSeg ∧ framePt o e₁ e₂ s t_lo ∈ interior K),
              e.a * |inner ℝ e.tau e₁| :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_C fun e _ _ => hw_nn e
        _ ≤ δ / r := hbot_le
    have htop_span : |inner ℝ p_rt e₂ - inner ℝ p_t2 e₂| ≤ δ / r := by
      have hs := span_le_sum_crossing p hlf hcov (by norm_num) hf
        htop2_in hgp_t_hi
        (s_a := s₂) (s_b := s_hi)
        ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
        hpt2 (by rwa [show framePt o e₁ e₂ s_hi t_hi = framePt o e₂ e₁ t_hi s_hi by unfold framePt; abel])
        (fun q => inner ℝ q e₂)
      refine hs.trans ?_
      have hsub_C : crossingEdges p hlf hcov z 30 (by norm_num) o e₁ e₂ (min s₂ s_hi) (max s₂ s_hi) t_hi ⊆
          E.filter (fun e =>
            ∃ s : ℝ, framePt o e₁ e₂ s t_hi ∈ e.voronoiOpenSeg ∧ framePt o e₁ e₂ s t_hi ∈ interior K) := by
        intro e he
        obtain ⟨heE, s, hs, hopen⟩ := (mem_crossingEdges p hlf hcov z 30 (by norm_num) o e₁ e₂ _ _ _).mp he
        exact Finset.mem_filter.mpr ⟨heE, s, hopen,
          mem_interior_rotSquare_of_abs_lt hf
            (abs_lt.mpr
              ⟨lt_of_lt_of_le (lt_min (by linarith [(abs_le.mp hs₂).1]) (by linarith [hs_hi_mem.1])) hs.1,
               lt_of_le_of_lt hs.2 (max_lt (by linarith [(abs_le.mp hs₂).2]) (by linarith [hs_hi_mem.2]))⟩)
            (abs_lt.mpr ⟨by linarith [ht_hi_mem.1], by linarith [ht_hi_mem.2]⟩)⟩
      have hsum_eq : ∀ e : VoronoiEdge (sites p),
          |inner ℝ e.qSite e₂ - inner ℝ e.pSite e₂| = e.a * |inner ℝ e.tau e₁| := by
        intro e
        rw [← inner_sub_left, e.q_sub_p, real_inner_smul_left, abs_mul, abs_of_pos e.a_pos]
        congr 1
        unfold VoronoiEdge.normal
        have hrot : e₂ = rot90 e₁ ∨ e₂ = -rot90 e₁ := by
          have hd := eq_smul_rot90_of_inner_eq_zero hf.norm_e₁ hf.orth
          set k := inner ℝ (rot90 e₁) e₂
          have hnorm : |k| = 1 := by
            have := congrArg norm hd
            rw [hf.norm_e₂, norm_smul, Real.norm_eq_abs, norm_rot90, hf.norm_e₁, mul_one] at this
            exact this.symm
          rcases eq_or_eq_neg_of_abs_eq hnorm with hk1 | hk1
          · left; rw [hd, hk1, one_smul]
          · right; rw [hd, hk1, neg_one_smul]
        rcases hrot with h | h
        · rw [h, inner_rot90_rot90]
        · rw [h, inner_neg_right, inner_rot90_rot90, abs_neg]
      calc ∑ e ∈ crossingEdges p hlf hcov z 30 (by norm_num) o e₁ e₂ (min s₂ s_hi) (max s₂ s_hi) t_hi,
              |inner ℝ e.qSite e₂ - inner ℝ e.pSite e₂|
          = ∑ e ∈ crossingEdges p hlf hcov z 30 (by norm_num) o e₁ e₂ (min s₂ s_hi) (max s₂ s_hi) t_hi,
              e.a * |inner ℝ e.tau e₁| := Finset.sum_congr rfl fun e _ => hsum_eq e
        _ ≤ ∑ e ∈ E.filter (fun e =>
              ∃ s : ℝ, framePt o e₁ e₂ s t_hi ∈ e.voronoiOpenSeg ∧ framePt o e₁ e₂ s t_hi ∈ interior K),
              e.a * |inner ℝ e.tau e₁| :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_C fun e _ _ => hw_nn e
        _ ≤ δ / r := htop_le
    have hright_span : |inner ℝ p_rt e₂ - inner ℝ p_rb e₂| ≤ ∑ e ∈ C_right, w_edge e := by
      have hs := abs_sub_le_sum_crossing p hlf hcov (by norm_num) hf.swap
        (by linarith [ht_lo_mem.2, ht_hi_mem.1]) hright_in hgp_s_hi hprb hprt
        (fun q => inner ℝ q e₂)
      refine hs.trans_eq ?_
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← inner_sub_left, e.q_sub_p, real_inner_smul_left, abs_mul, abs_of_pos e.a_pos]
      congr 1
      unfold VoronoiEdge.normal
      have hrot : e₂ = rot90 e₁ ∨ e₂ = -rot90 e₁ := by
        have hd := eq_smul_rot90_of_inner_eq_zero hf.norm_e₁ hf.orth
        set k := inner ℝ (rot90 e₁) e₂
        have hnorm : |k| = 1 := by
          have := congrArg norm hd
          rw [hf.norm_e₂, norm_smul, Real.norm_eq_abs, norm_rot90, hf.norm_e₁, mul_one] at this
          exact this.symm
        rcases eq_or_eq_neg_of_abs_eq hnorm with hk1 | hk1
        · left; rw [hd, hk1, one_smul]
        · right; rw [hd, hk1, neg_one_smul]
      rcases hrot with h | h
      · rw [h, inner_rot90_rot90]
      · rw [h, inner_neg_right, inner_rot90_rot90, abs_neg]
    rw [inner_sub_left] at hgt
    have h1 := (abs_le.mp hbot_span).2
    have h2 := (abs_le.mp htop_span).1
    have h3 := (abs_le.mp hright_span).2
    have h348 : 350 * δ / r - 2 * (δ / r) = 348 * δ / r := by ring
    linarith [hmono1, hmono2, h348]
  -- Step 5: Conservation on `R_rect` gives `∑_{C_right} w_e * H(x_e) ≤ 45 * δ ≤ 69 * δ`.
  let tCross : VoronoiEdge (sites p) → ℝ := fun e =>
    if h : ∃ t ∈ Set.Icc t_lo t_hi, framePt o e₂ e₁ t s_hi ∈ e.voronoiOpenSeg then h.choose else 0
  have htCross_spec : ∀ e ∈ C_right,
      tCross e ∈ Set.Icc t_lo t_hi ∧ framePt o e₂ e₁ (tCross e) s_hi ∈ e.voronoiOpenSeg := by
    intro e he
    have hex : ∃ t ∈ Set.Icc t_lo t_hi, framePt o e₂ e₁ t s_hi ∈ e.voronoiOpenSeg :=
      ((mem_crossingEdges p hlf hcov z 30 (by norm_num) o e₂ e₁ t_lo t_hi s_hi).mp he).2
    dsimp only [tCross]
    simp only [dite_eq_left hex]
    exact hex.choose_spec
  let H_right : VoronoiEdge (sites p) → ℝ := fun e => H (framePt o e₁ e₂ s_hi (tCross e))
  have hright_flux : ∑ e ∈ C_right, w_edge e * H_right e ≤ 69 * δ := by
    -- Compute `Δ_{e ∩ R} H` summed with weight `e.a * inner ℝ e.tau e₁` over `E`.
    let term : VoronoiEdge (sites p) → ℝ := fun e =>
      if (clipParamSet e R_rect).Nonempty then
        e.a * inner ℝ e.tau e₁ *
          (H (edgePt e (clipParamHi e R_rect)) - H (edgePt e (clipParamLo e R_rect)))
      else 0
    have hint_ub : ∑ e ∈ E, term e ≤ 5 * δ := by
      calc ∑ e ∈ E, term e
          ≤ ∑ e ∈ E, 5 * clipD u e K := by
            refine Finset.sum_le_sum fun e _ => ?_
            dsimp only [term]
            split_ifs with hne
            · have hi := clipParamSet_eq_Icc e hRc hRcv hne
              have hlo_R := ((hi.2.2.2 _).mpr ⟨le_rfl, hi.2.1⟩).2
              have hhi_R := ((hi.2.2.2 _).mpr ⟨hi.2.1, le_rfl⟩).2
              have hH_bd := testFunc_H_edge_bound_u p hlf hcov u hu_edge hf h_diag h_cross hLip hs_lo_abs
                e hi.1 hi.2.1 hi.2.2.1 (hR_sub_K hlo_R) (hR_sub_K hhi_R)
              have hmono : segD u e (clipParamLo e R_rect) (clipParamHi e R_rect) ≤ clipD u e K := by
                have hK_ne : (clipParamSet e K).Nonempty := ⟨clipParamLo e R_rect,
                  ⟨hi.1, le_trans hi.2.1 hi.2.2.1⟩, hR_sub_K hlo_R⟩
                have hiK := clipParamSet_eq_Icc e hKc hKcv hK_ne
                have h1 : clipParamLo e K ≤ clipParamLo e R_rect :=
                  ((hiK.2.2.2 _).mp ⟨⟨hi.1, le_trans hi.2.1 hi.2.2.1⟩, hR_sub_K hlo_R⟩).1
                have h2 : clipParamHi e R_rect ≤ clipParamHi e K :=
                  ((hiK.2.2.2 _).mp ⟨⟨le_trans hi.1 hi.2.1, hi.2.2.1⟩, hR_sub_K hhi_R⟩).2
                dsimp only [clipD]; simp only [ite_eq_left hK_ne]
                exact segD_mono_u hlf hcov u hu_edge e hiK.1 h1 hi.2.1 h2 hiK.2.2.1
              have hle_abs : e.a * inner ℝ e.tau e₁ *
                  (H (edgePt e (clipParamHi e R_rect)) - H (edgePt e (clipParamLo e R_rect))) ≤
                  e.a * |inner ℝ e.tau e₁| *
                  |H (edgePt e (clipParamHi e R_rect)) - H (edgePt e (clipParamLo e R_rect))| := by
                calc e.a * inner ℝ e.tau e₁ *
                        (H (edgePt e (clipParamHi e R_rect)) - H (edgePt e (clipParamLo e R_rect)))
                    ≤ |e.a * inner ℝ e.tau e₁ *
                        (H (edgePt e (clipParamHi e R_rect)) - H (edgePt e (clipParamLo e R_rect)))| :=
                      le_abs_self _
                  _ = e.a * |inner ℝ e.tau e₁| *
                        |H (edgePt e (clipParamHi e R_rect)) - H (edgePt e (clipParamLo e R_rect))| := by
                      rw [abs_mul, abs_mul, abs_of_pos e.a_pos]
              linarith
            · have : 0 ≤ clipD u e K := by
                dsimp only [clipD]; split_ifs with hneK
                · have hiK := clipParamSet_eq_Icc e hKc hKcv hneK
                  exact segD_nonneg_u hlf hcov u hu_edge e hiK.1 hiK.2.2.1
                · exact le_rfl
              linarith
        _ = 5 * δ := by rw [← Finset.mul_sum]
    -- Decompose each endpoint of `e ∩ R_rect` into interior vertex vs boundary crossing.
    let endTerm : VoronoiEdge (sites p) → ℝ → ℝ := fun e τ =>
      if τ = 0 ∨ τ = e.ell then
        if τ = 0 then -(H e.cMinus * (e.a * inner ℝ e.tau e₁))
        else H e.cPlus * (e.a * inner ℝ e.tau e₁)
      else 0
    let vertIn : Finset Plane := (E.biUnion fun e => {e.cMinus, e.cPlus}).filter (· ∈ R_rect)
    have hverts_real : ∀ c ∈ vertIn, 3 ≤ (nearestSites p hlf hcov c).card := by
      intro c hc
      have hmem := (Finset.mem_filter.mp hc).1
      obtain ⟨e, _, hec⟩ := Finset.mem_biUnion.mp hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hec
      rcases hec with rfl | rfl
      · exact card_nearestSites_cMinus_ge_three p hlf hcov e
      · exact card_nearestSites_cPlus_ge_three p hlf hcov e
    have hcons : ∑ c ∈ vertIn, ∑ e ∈ MainChain.incidentEdges p hlf hcov c,
        H c * (outSign c e * (e.a * inner ℝ e.tau e₁)) = 0 :=
      rectangle_interior_conservation p hlf hcov e₁ H vertIn hverts_real
    -- Boundary term on the 4 sides:
    let C_top := E.filter (fun e =>
      ∃ s : ℝ, framePt o e₁ e₂ s t_hi ∈ e.voronoiOpenSeg ∧ framePt o e₁ e₂ s t_hi ∈ interior K)
    let C_bot := E.filter (fun e =>
      ∃ s : ℝ, framePt o e₁ e₂ s t_lo ∈ e.voronoiOpenSeg ∧ framePt o e₁ e₂ s t_lo ∈ interior K)
    have hR_sub_int : R_rect ⊆ interior K := by
      rintro _ ⟨sw, tw, hsw, htw, rfl⟩
      exact mem_interior_rotSquare_of_abs_lt hf
        (abs_lt.mpr ⟨by linarith [hs_lo_mem.1, hsw.1], by linarith [hs_hi_mem.2, hsw.2]⟩)
        (abs_lt.mpr ⟨by linarith [ht_lo_mem.1, htw.1], by linarith [ht_hi_mem.2, htw.2]⟩)
    have hterm_decomp : ∑ e ∈ C_right, w_edge e * H_right e ≤
        ∑ e ∈ E, term e + (20 * r) * (∑ e ∈ C_top, w_edge e + ∑ e ∈ C_bot, w_edge e) := by
      let f_hi : VoronoiEdge (sites p) → ℝ := fun e =>
        if (clipParamSet e R_rect).Nonempty then e.a * inner ℝ e.tau e₁ * H (edgePt e (clipParamHi e R_rect)) else 0
      let f_lo : VoronoiEdge (sites p) → ℝ := fun e =>
        if (clipParamSet e R_rect).Nonempty then -(e.a * inner ℝ e.tau e₁ * H (edgePt e (clipParamLo e R_rect))) else 0
      have hsum_split : ∑ e ∈ E, term e = ∑ e ∈ E, (f_hi e + f_lo e) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        dsimp only [term, f_hi, f_lo]
        split_ifs <;> ring
      -- For every edge `e ∈ E` and `τ ∈ {lo, hi}`, classify `edgePt e τ`:
      -- (a) vertex endpoint `τ = 0` or `τ = e.ell`,
      -- (b) right side `s = s_hi` (contributes `+ w_edge e * H_right e`),
      -- (c) left side `s = s_lo` (contributes `0` since `H = 0`),
      -- (d) top side `t = t_hi` (bounded in abs by `20 * r * w_edge e`),
      -- (e) bottom side `t = t_lo` (bounded in abs by `20 * r * w_edge e`).
      let vert_part : VoronoiEdge (sites p) → ℝ := fun e =>
        (if (clipParamSet e R_rect).Nonempty ∧ clipParamHi e R_rect = e.ell
          then e.a * inner ℝ e.tau e₁ * H e.cPlus else 0) +
        (if (clipParamSet e R_rect).Nonempty ∧ clipParamLo e R_rect = 0
          then -(e.a * inner ℝ e.tau e₁ * H e.cMinus) else 0)
      let right_part : VoronoiEdge (sites p) → ℝ := fun e =>
        if e ∈ C_right then w_edge e * H_right e else 0
      let tb_part : VoronoiEdge (sites p) → ℝ := fun e =>
        (if e ∈ C_top then 20 * r * w_edge e else 0) +
        (if e ∈ C_bot then 20 * r * w_edge e else 0)
      have hvert_zero : ∑ e ∈ E, vert_part e = 0 := by
        have hswap : ∑ e ∈ E, vert_part e =
            -(∑ c ∈ vertIn, ∑ e ∈ MainChain.incidentEdges p hlf hcov c,
              H c * (outSign c e * (e.a * inner ℝ e.tau e₁))) := by
          have h1 : ∀ e ∈ E, vert_part e =
              (if e.cPlus ∈ vertIn then -(H e.cPlus * (outSign e.cPlus e * (e.a * inner ℝ e.tau e₁))) else 0) +
              (if e.cMinus ∈ vertIn then -(H e.cMinus * (outSign e.cMinus e * (e.a * inner ℝ e.tau e₁))) else 0) := by
            intro e he
            have hcp_iff : ((clipParamSet e R_rect).Nonempty ∧ clipParamHi e R_rect = e.ell) ↔
                e.cPlus ∈ vertIn := by
              constructor
              · rintro ⟨hne, heq⟩
                have hi := clipParamSet_eq_Icc e hRc hRcv hne
                have hm := ((hi.2.2.2 e.ell).mpr ⟨heq ▸ hi.2.1, heq.symm.le⟩).2
                rw [show edgePt e e.ell = e.cPlus by unfold edgePt; rw [← e.cPlus_sub_cMinus]; abel] at hm
                exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨e, he, by simp⟩, hm⟩
              · intro hc
                have hR_mem : e.cPlus ∈ R_rect := (Finset.mem_filter.mp hc).2
                have hcp_mem : e.ell ∈ clipParamSet e R_rect :=
                  ⟨⟨e.ell_pos.le, le_rfl⟩, by
                    rwa [show edgePt e e.ell = e.cPlus by unfold edgePt; rw [← e.cPlus_sub_cMinus]; abel]⟩
                have hne : (clipParamSet e R_rect).Nonempty := ⟨e.ell, hcp_mem⟩
                have hi := clipParamSet_eq_Icc e hRc hRcv hne
                exact ⟨hne, le_antisymm hi.2.2.1 ((hi.2.2.2 _).mp hcp_mem).2⟩
            have hcm_iff : ((clipParamSet e R_rect).Nonempty ∧ clipParamLo e R_rect = 0) ↔
                e.cMinus ∈ vertIn := by
              constructor
              · rintro ⟨hne, heq⟩
                have hi := clipParamSet_eq_Icc e hRc hRcv hne
                have hm := ((hi.2.2.2 0).mpr ⟨heq.le, heq ▸ hi.2.1⟩).2
                rw [show edgePt e 0 = e.cMinus by unfold edgePt; simp] at hm
                exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨e, he, by simp⟩, hm⟩
              · intro hc
                have hR_mem : e.cMinus ∈ R_rect := (Finset.mem_filter.mp hc).2
                have hcm_mem : (0 : ℝ) ∈ clipParamSet e R_rect :=
                  ⟨⟨le_rfl, e.ell_pos.le⟩, by rwa [show edgePt e 0 = e.cMinus by unfold edgePt; simp]⟩
                have hne : (clipParamSet e R_rect).Nonempty := ⟨0, hcm_mem⟩
                have hi := clipParamSet_eq_Icc e hRc hRcv hne
                exact ⟨hne, le_antisymm ((hi.2.2.2 _).mp hcm_mem).1 hi.1⟩
            dsimp only [vert_part]
            rw [if_congr hcp_iff rfl rfl, if_congr hcm_iff rfl rfl]
            congr 1
            · split_ifs
              · simp [outSign, e.hc_ne]; ring
              · rfl
            · split_ifs
              · simp [outSign]; ring
              · rfl
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
          symm
          calc ∑ c ∈ vertIn, -(∑ e ∈ MainChain.incidentEdges p hlf hcov c,
                  H c * (outSign c e * (e.a * inner ℝ e.tau e₁)))
              = ∑ c ∈ vertIn, ∑ e ∈ E,
                  (if e.cMinus = c ∨ e.cPlus = c
                    then -(H c * (outSign c e * (e.a * inner ℝ e.tau e₁))) else 0) := by
                refine Finset.sum_congr rfl fun c hc => ?_
                rw [← Finset.sum_neg_distrib, ← Finset.sum_filter]
                have hsub : MainChain.incidentEdges p hlf hcov c = E.filter (fun e => e.cMinus = c ∨ e.cPlus = c) := by
                  ext e
                  rw [MainChain.mem_incidentEdges_iff, Finset.mem_filter]
                  constructor
                  · intro h
                    refine ⟨?_, h⟩
                    have hR_mem : c ∈ R_rect := (Finset.mem_filter.mp hc).2
                    have hc_ball : c ∈ Metric.closedBall z 30 := hK_sub (hR_sub_K hR_mem)
                    exact edgesTouchingBall_complete p hlf hcov z 30 (by norm_num)
                      (Or.inl ⟨c, by rcases h with rfl | rfl; exact left_mem_segment ℝ _ _; exact right_mem_segment ℝ _ _, hc_ball⟩)
                  · exact fun h => h.2
                rw [hsub]
            _ = ∑ e ∈ E, ∑ c ∈ vertIn,
                  (if e.cMinus = c ∨ e.cPlus = c
                    then -(H c * (outSign c e * (e.a * inner ℝ e.tau e₁))) else 0) :=
                Finset.sum_comm
            _ = (∑ e ∈ E, if e.cPlus ∈ vertIn then -(H e.cPlus * (outSign e.cPlus e * (e.a * inner ℝ e.tau e₁))) else 0) +
                (∑ e ∈ E, if e.cMinus ∈ vertIn then -(H e.cMinus * (outSign e.cMinus e * (e.a * inner ℝ e.tau e₁))) else 0) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun e _ => ?_
                have hsplit : ∀ c ∈ vertIn,
                    (if e.cMinus = c ∨ e.cPlus = c
                      then -(H c * (outSign c e * (e.a * inner ℝ e.tau e₁))) else 0) =
                    (if c = e.cPlus then -(H c * (outSign c e * (e.a * inner ℝ e.tau e₁))) else 0) +
                    (if c = e.cMinus then -(H c * (outSign c e * (e.a * inner ℝ e.tau e₁))) else 0) := by
                  intro c _
                  by_cases hm : c = e.cMinus
                  · subst hm; simp [e.hc_ne, e.hc_ne.symm]
                  · by_cases hp : c = e.cPlus
                    · subst hp; simp [e.hc_ne, e.hc_ne.symm]
                    · simp [hm, hp, Ne.symm hm, Ne.symm hp]
                rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
                simp [Finset.sum_ite_eq']
        rw [hswap, hcons, neg_zero]
      -- Pointwise bound on every edge `e ∈ E`:
      -- `right_part e ≤ (f_hi e + f_lo e) - vert_part e + tb_part e`.
      have hpw : ∀ e ∈ E, right_part e ≤ (f_hi e + f_lo e) - vert_part e + tb_part e := by
        intro e he
        dsimp only [right_part, f_hi, f_lo, vert_part, tb_part]
        by_cases hne : (clipParamSet e R_rect).Nonempty
        · simp only [ite_eq_left hne]
          have hi := clipParamSet_eq_Icc e hRc hRcv hne
          set τ₁ := clipParamLo e R_rect
          set τ₂ := clipParamHi e R_rect
          have h1_mem := ((hi.2.2.2 τ₁).mpr ⟨le_rfl, hi.2.1⟩).2
          have h2_mem := ((hi.2.2.2 τ₂).mpr ⟨hi.2.1, le_rfl⟩).2
          -- Helper: `edgePt e τ` lies in `e.voronoiOpenSeg` when `0 < τ < e.ell`.
          have hopen_of : ∀ τ : ℝ, 0 < τ → τ < e.ell → edgePt e τ ∈ e.voronoiOpenSeg := by
            intro τ h0 hlt
            refine ⟨1 - τ / e.ell, τ / e.ell, by
                rw [sub_pos, div_lt_one e.ell_pos]; exact hlt,
              div_pos h0 e.ell_pos, by ring, ?_⟩
            unfold edgePt
            have hc : e.cPlus = e.cMinus + e.ell • e.tau := by
              rw [← e.cPlus_sub_cMinus]; abel
            rw [hc, sub_smul, one_smul, smul_add, smul_smul, div_mul_cancel₀ _ e.ell_pos.ne']
            abel
          -- Helper: coordinate formulas for `edgePt e τ`.
          have hs_coord : ∀ τ : ℝ, inner ℝ (edgePt e τ - o) e₁ =
              inner ℝ (e.cMinus - o) e₁ + τ * inner ℝ e.tau e₁ := by
            intro τ; unfold edgePt
            rw [show e.cMinus + τ • e.tau - o = (e.cMinus - o) + τ • e.tau by abel,
              inner_add_left, real_inner_smul_left]
          have ht_coord : ∀ τ : ℝ, inner ℝ (edgePt e τ - o) e₂ =
              inner ℝ (e.cMinus - o) e₂ + τ * inner ℝ e.tau e₂ := by
            intro τ; unfold edgePt
            rw [show e.cMinus + τ • e.tau - o = (e.cMinus - o) + τ • e.tau by abel,
              inner_add_left, real_inner_smul_left]
          have hrect_iff : ∀ w : Plane, w ∈ R_rect ↔
              inner ℝ (w - o) e₁ ∈ Set.Icc s_lo s_hi ∧ inner ℝ (w - o) e₂ ∈ Set.Icc t_lo t_hi := by
            intro w; constructor
            · rintro ⟨s, t, hs, ht, rfl⟩
              exact ⟨by rwa [hf.inner_framePt_sub_e₁], by rwa [hf.inner_framePt_sub_e₂]⟩
            · rintro ⟨hs, ht⟩
              refine ⟨inner ℝ (w - o) e₁, inner ℝ (w - o) e₂, hs, ht, ?_⟩
              have hrot : e₂ = rot90 e₁ ∨ e₂ = -rot90 e₁ := by
                have hd := eq_smul_rot90_of_inner_eq_zero hf.norm_e₁ hf.orth
                set k := inner ℝ (rot90 e₁) e₂
                have hnorm : |k| = 1 := by
                  have := congrArg norm hd
                  rw [hf.norm_e₂, norm_smul, Real.norm_eq_abs, norm_rot90, hf.norm_e₁, mul_one] at this
                  exact this.symm
                rcases eq_or_eq_neg_of_abs_eq hnorm with hk1 | hk1
                · left; rw [hd, hk1, one_smul]
                · right; rw [hd, hk1, neg_one_smul]
              have hd := plane_orthonormal_decomp hf.norm_e₁ (w - o)
              have hsub : w - o = inner ℝ (w - o) e₁ • e₁ + inner ℝ (w - o) e₂ • e₂ := by
                rw [real_inner_comm e₁ (w - o), real_inner_comm e₂ (w - o)]
                rcases hrot with h | h
                · simpa only [h] using hd
                · simpa only [h, inner_neg_left, neg_smul, smul_neg, neg_neg] using hd
              dsimp only [framePt]
              conv_lhs => rw [show w = o + (w - o) by abel, hsub]
              abel
          -- Classify the non-vertex endpoint contributions `g_hi` and `g_lo`.
          set g_hi : ℝ := if τ₂ = e.ell then 0 else e.a * inner ℝ e.tau e₁ * H (edgePt e τ₂)
          set g_lo : ℝ := if τ₁ = 0 then 0 else -(e.a * inner ℝ e.tau e₁ * H (edgePt e τ₁))
          have hsub_eq : (e.a * inner ℝ e.tau e₁ * H (edgePt e τ₂) + -(e.a * inner ℝ e.tau e₁ * H (edgePt e τ₁))) -
              ((if τ₂ = e.ell then e.a * inner ℝ e.tau e₁ * H e.cPlus else 0) +
               (if τ₁ = 0 then -(e.a * inner ℝ e.tau e₁ * H e.cMinus) else 0)) = g_hi + g_lo := by
            dsimp only [g_hi, g_lo]
            by_cases h2 : τ₂ = e.ell <;> by_cases h1 : τ₁ = 0 <;>
              simp [h2, h1, show edgePt e e.ell = e.cPlus by unfold edgePt; rw [← e.cPlus_sub_cMinus]; abel,
                show edgePt e 0 = e.cMinus by unfold edgePt; simp]
          have h_simp_vert :
              (if (clipParamSet e R_rect).Nonempty ∧ τ₂ = e.ell then e.a * inner ℝ e.tau e₁ * H e.cPlus else 0) +
              (if (clipParamSet e R_rect).Nonempty ∧ τ₁ = 0 then -(e.a * inner ℝ e.tau e₁ * H e.cMinus) else 0) =
              (if τ₂ = e.ell then e.a * inner ℝ e.tau e₁ * H e.cPlus else 0) +
              (if τ₁ = 0 then -(e.a * inner ℝ e.tau e₁ * H e.cMinus) else 0) := by
            simp [hne]
          rw [h_simp_vert, hsub_eq]
          -- Helper: boundary point `edgePt e τ` lies on one of the 4 sides when `τ` is a clipped endpoint
          -- strictly inside `(0, e.ell)`.
          have hbdry_hi : τ₂ ≠ e.ell →
              inner ℝ (edgePt e τ₂ - o) e₁ = s_hi ∧ 0 < inner ℝ e.tau e₁ ∨
              inner ℝ (edgePt e τ₂ - o) e₁ = s_lo ∨
              inner ℝ (edgePt e τ₂ - o) e₂ = t_hi ∨
              inner ℝ (edgePt e τ₂ - o) e₂ = t_lo := by
            intro hne_ell
            have hlt_ell : τ₂ < e.ell := lt_of_le_of_ne hi.2.2.1 hne_ell
            by_contra hnot
            push Not at hnot
            have hm := (hrect_iff (edgePt e τ₂)).mp h2_mem
            have hs_lt : inner ℝ (edgePt e τ₂ - o) e₁ < s_hi := lt_of_le_of_ne hm.1.2 (fun h => by
              have htau_pos : ¬ 0 < inner ℝ e.tau e₁ := fun hp => not_lt_of_ge (hnot.1 h) hp
              -- Actually if `s = s_hi` and `τ_s < 0`, then `τ` can't be `τ₂` (moving forward enters `R`).
              have hnot_neg : ¬ inner ℝ e.tau e₁ < 0 := by
                intro hneg
                have hgt_s : s_lo < inner ℝ (edgePt e τ₂ - o) e₁ := lt_of_le_of_ne hm.1.1 (Ne.symm hnot.2.1)
                have hgt_t : t_lo < inner ℝ (edgePt e τ₂ - o) e₂ := lt_of_le_of_ne hm.2.1 (Ne.symm hnot.2.2.2)
                have hlt_t : inner ℝ (edgePt e τ₂ - o) e₂ < t_hi := lt_of_le_of_ne hm.2.2 hnot.2.2.1
                set m := min (e.ell - τ₂) (min ((inner ℝ (edgePt e τ₂ - o) e₁ - s_lo) / (-inner ℝ e.tau e₁))
                  (min ((t_hi - inner ℝ (edgePt e τ₂ - o) e₂) / (|inner ℝ e.tau e₂| + 1))
                       ((inner ℝ (edgePt e τ₂ - o) e₂ - t_lo) / (|inner ℝ e.tau e₂| + 1))))
                have hneg_pos : 0 < -inner ℝ e.tau e₁ := neg_pos.mpr hneg
                have hs_gap : 0 < inner ℝ (edgePt e τ₂ - o) e₁ - s_lo := sub_pos.mpr hgt_s
                have ht_gap1 : 0 < t_hi - inner ℝ (edgePt e τ₂ - o) e₂ := sub_pos.mpr hlt_t
                have ht_gap2 : 0 < inner ℝ (edgePt e τ₂ - o) e₂ - t_lo := sub_pos.mpr hgt_t
                have hm_pos : 0 < m :=
                  lt_min (sub_pos.mpr hlt_ell) (lt_min (div_pos hs_gap hneg_pos)
                    (lt_min (div_pos ht_gap1 (by positivity)) (div_pos ht_gap2 (by positivity))))
                set ε := m / 2
                have hε_pos : 0 < ε := div_pos hm_pos (by norm_num)
                have hε_le_m : ε ≤ m := div_le_self hm_pos.le (by norm_num)
                have hmem' : τ₂ + ε ∈ clipParamSet e R_rect := by
                  refine ⟨⟨by linarith [hi.1, hi.2.1], ?_⟩, (hrect_iff _).mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
                  · have : ε ≤ (e.ell - τ₂) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
                    linarith
                  · rw [hs_coord]
                    have : inner ℝ (edgePt e τ₂ - o) e₁ = inner ℝ (e.cMinus - o) e₁ + τ₂ * inner ℝ e.tau e₁ := hs_coord τ₂
                    have hεs : ε ≤ (inner ℝ (edgePt e τ₂ - o) e₁ - s_lo) / (-inner ℝ e.tau e₁) :=
                      hε_le_m.trans ((min_le_right _ _).trans (min_le_left _ _))
                    have hmul : ε * (-inner ℝ e.tau e₁) ≤ inner ℝ (edgePt e τ₂ - o) e₁ - s_lo :=
                      (le_div_iff₀ hneg_pos).mp hεs
                    nlinarith
                  · rw [hs_coord]
                    have : inner ℝ (edgePt e τ₂ - o) e₁ = inner ℝ (e.cMinus - o) e₁ + τ₂ * inner ℝ e.tau e₁ := hs_coord τ₂
                    nlinarith
                  · rw [ht_coord]
                    have : inner ℝ (edgePt e τ₂ - o) e₂ = inner ℝ (e.cMinus - o) e₂ + τ₂ * inner ℝ e.tau e₂ := ht_coord τ₂
                    have hεt : ε ≤ (inner ℝ (edgePt e τ₂ - o) e₂ - t_lo) / (|inner ℝ e.tau e₂| + 1) :=
                      hε_le_m.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
                    have hab : -(|inner ℝ e.tau e₂| + 1) ≤ inner ℝ e.tau e₂ := by linarith [neg_abs_le (inner ℝ e.tau e₂)]
                    have hmul : ε * (|inner ℝ e.tau e₂| + 1) ≤ inner ℝ (edgePt e τ₂ - o) e₂ - t_lo :=
                      (le_div_iff₀ (by positivity)).mp hεt
                    nlinarith
                  · rw [ht_coord]
                    have : inner ℝ (edgePt e τ₂ - o) e₂ = inner ℝ (e.cMinus - o) e₂ + τ₂ * inner ℝ e.tau e₂ := ht_coord τ₂
                    have hεt : ε ≤ (t_hi - inner ℝ (edgePt e τ₂ - o) e₂) / (|inner ℝ e.tau e₂| + 1) :=
                      hε_le_m.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
                    have hab : inner ℝ e.tau e₂ ≤ |inner ℝ e.tau e₂| + 1 := by linarith [le_abs_self (inner ℝ e.tau e₂)]
                    have hmul : ε * (|inner ℝ e.tau e₂| + 1) ≤ t_hi - inner ℝ (edgePt e τ₂ - o) e₂ :=
                      (le_div_iff₀ (by positivity)).mp hεt
                    nlinarith
                have := ((hi.2.2.2 (τ₂ + ε)).mp hmem').2
                linarith
              have hzero_s : inner ℝ e.tau e₁ = 0 := le_antisymm (not_lt.mp htau_pos) (not_lt.mp hnot_neg)
              have hmem_seg : framePt o e₂ e₁ (inner ℝ (edgePt e τ₂ - o) e₂) s_hi ∈ e.voronoiSeg := by
                have hpt : framePt o e₂ e₁ (inner ℝ (edgePt e τ₂ - o) e₂) s_hi = edgePt e τ₂ := by
                  have h1 := (hrect_iff (edgePt e τ₂)).mp h2_mem
                  have := (hrect_iff (edgePt e τ₂)).mpr h1
                  rw [← h]
                  have hsub : edgePt e τ₂ - o = inner ℝ (edgePt e τ₂ - o) e₁ • e₁ + inner ℝ (edgePt e τ₂ - o) e₂ • e₂ := by
                    have hrot : e₂ = rot90 e₁ ∨ e₂ = -rot90 e₁ := by
                      have hd := eq_smul_rot90_of_inner_eq_zero hf.norm_e₁ hf.orth
                      set k := inner ℝ (rot90 e₁) e₂
                      have hnorm : |k| = 1 := by
                        have := congrArg norm hd
                        rw [hf.norm_e₂, norm_smul, Real.norm_eq_abs, norm_rot90, hf.norm_e₁, mul_one] at this
                        exact this.symm
                      rcases eq_or_eq_neg_of_abs_eq hnorm with hk1 | hk1
                      · left; rw [hd, hk1, one_smul]
                      · right; rw [hd, hk1, neg_one_smul]
                    have hd := plane_orthonormal_decomp hf.norm_e₁ (edgePt e τ₂ - o)
                    rw [real_inner_comm e₁, real_inner_comm e₂]
                    rcases hrot with h | h
                    · simpa only [h] using hd
                    · simpa only [h, inner_neg_left, neg_smul, smul_neg, neg_neg] using hd
                  dsimp only [framePt]
                  conv_rhs => rw [show edgePt e τ₂ = o + (edgePt e τ₂ - o) by abel, hsub]
                  abel
                rw [hpt]
                have hτ_mem : τ₂ ∈ Set.Icc 0 e.ell := ⟨le_trans hi.1 hi.2.1, hi.2.2.1⟩
                exact ⟨1 - τ₂ / e.ell, τ₂ / e.ell, by
                    rw [sub_nonneg, div_le_one e.ell_pos]; exact hτ_mem.2,
                  div_nonneg hτ_mem.1 e.ell_pos.le, by ring, by
                    unfold edgePt
                    have hc : e.cPlus = e.cMinus + e.ell • e.tau := by
                      rw [← e.cPlus_sub_cMinus]; abel
                    rw [hc, sub_smul, one_smul, smul_add, smul_smul, div_mul_cancel₀ _ e.ell_pos.ne']
                    abel⟩
              exact (generalPosLine_edge_transverse hf.swap hgp_s_hi he hmem_seg).1 hzero_s)
            have hgt_s : s_lo < inner ℝ (edgePt e τ₂ - o) e₁ := lt_of_le_of_ne hm.1.1 (Ne.symm hnot.2.1)
            have hgt_t : t_lo < inner ℝ (edgePt e τ₂ - o) e₂ := lt_of_le_of_ne hm.2.1 (Ne.symm hnot.2.2.2)
            have hlt_t : inner ℝ (edgePt e τ₂ - o) e₂ < t_hi := lt_of_le_of_ne hm.2.2 hnot.2.2.1
            set m := min (e.ell - τ₂)
              (min (min ((s_hi - inner ℝ (edgePt e τ₂ - o) e₁) / (|inner ℝ e.tau e₁| + 1))
                        ((inner ℝ (edgePt e τ₂ - o) e₁ - s_lo) / (|inner ℝ e.tau e₁| + 1)))
                   (min ((t_hi - inner ℝ (edgePt e τ₂ - o) e₂) / (|inner ℝ e.tau e₂| + 1))
                        ((inner ℝ (edgePt e τ₂ - o) e₂ - t_lo) / (|inner ℝ e.tau e₂| + 1))))
            have hm_pos : 0 < m :=
              lt_min (sub_pos.mpr hlt_ell)
                (lt_min
                  (lt_min (div_pos (sub_pos.mpr hs_lt) (by positivity))
                          (div_pos (sub_pos.mpr hgt_s) (by positivity)))
                  (lt_min (div_pos (sub_pos.mpr hlt_t) (by positivity))
                          (div_pos (sub_pos.mpr hgt_t) (by positivity))))
            set ε := m / 2
            have hε_pos : 0 < ε := div_pos hm_pos (by norm_num)
            have hε_le_m : ε ≤ m := div_le_self hm_pos.le (by norm_num)
            have hmem' : τ₂ + ε ∈ clipParamSet e R_rect := by
              refine ⟨⟨by linarith [hi.1, hi.2.1], ?_⟩, (hrect_iff _).mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
              · have : ε ≤ (e.ell - τ₂) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
                linarith
              · rw [hs_coord]
                have := hs_coord τ₂
                have hεs : ε ≤ (inner ℝ (edgePt e τ₂ - o) e₁ - s_lo) / (|inner ℝ e.tau e₁| + 1) :=
                  hε_le_m.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
                have hmul := (le_div_iff₀ (by positivity)).mp hεs
                nlinarith [neg_abs_le (inner ℝ e.tau e₁)]
              · rw [hs_coord]
                have := hs_coord τ₂
                have hεs : ε ≤ (s_hi - inner ℝ (edgePt e τ₂ - o) e₁) / (|inner ℝ e.tau e₁| + 1) :=
                  hε_le_m.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
                have hmul := (le_div_iff₀ (by positivity)).mp hεs
                nlinarith [le_abs_self (inner ℝ e.tau e₁)]
              · rw [ht_coord]
                have := ht_coord τ₂
                have hεt : ε ≤ (inner ℝ (edgePt e τ₂ - o) e₂ - t_lo) / (|inner ℝ e.tau e₂| + 1) :=
                  hε_le_m.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
                have hmul := (le_div_iff₀ (by positivity)).mp hεt
                nlinarith [neg_abs_le (inner ℝ e.tau e₂)]
              · rw [ht_coord]
                have := ht_coord τ₂
                have hεt : ε ≤ (t_hi - inner ℝ (edgePt e τ₂ - o) e₂) / (|inner ℝ e.tau e₂| + 1) :=
                  hε_le_m.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
                have hmul := (le_div_iff₀ (by positivity)).mp hεt
                nlinarith [le_abs_self (inner ℝ e.tau e₂)]
            have := ((hi.2.2.2 (τ₂ + ε)).mp hmem').2
            linarith
          have hbdry_lo : τ₁ ≠ 0 →
              inner ℝ (edgePt e τ₁ - o) e₁ = s_hi ∧ inner ℝ e.tau e₁ < 0 ∨
              inner ℝ (edgePt e τ₁ - o) e₁ = s_lo ∨
              inner ℝ (edgePt e τ₁ - o) e₂ = t_hi ∨
              inner ℝ (edgePt e τ₁ - o) e₂ = t_lo := by
            intro hne_0
            have hgt_0 : 0 < τ₁ := lt_of_le_of_ne hi.1 (Ne.symm hne_0)
            by_contra hnot
            push Not at hnot
            have hm := (hrect_iff (edgePt e τ₁)).mp h1_mem
            have hs_lt : inner ℝ (edgePt e τ₁ - o) e₁ < s_hi := lt_of_le_of_ne hm.1.2 (fun h => by
              have hnot_neg : ¬ inner ℝ e.tau e₁ < 0 := fun hn => not_lt_of_ge (hnot.1 h) hn
              have hnot_pos : ¬ 0 < inner ℝ e.tau e₁ := by
                intro hpos
                have hgt_s : s_lo < inner ℝ (edgePt e τ₁ - o) e₁ := lt_of_le_of_ne hm.1.1 (Ne.symm hnot.2.1)
                have hgt_t : t_lo < inner ℝ (edgePt e τ₁ - o) e₂ := lt_of_le_of_ne hm.2.1 (Ne.symm hnot.2.2.2)
                have hlt_t : inner ℝ (edgePt e τ₁ - o) e₂ < t_hi := lt_of_le_of_ne hm.2.2 hnot.2.2.1
                set m := min τ₁ (min ((inner ℝ (edgePt e τ₁ - o) e₁ - s_lo) / (inner ℝ e.tau e₁))
                  (min ((t_hi - inner ℝ (edgePt e τ₁ - o) e₂) / (|inner ℝ e.tau e₂| + 1))
                       ((inner ℝ (edgePt e τ₁ - o) e₂ - t_lo) / (|inner ℝ e.tau e₂| + 1))))
                have hm_pos : 0 < m :=
                  lt_min hgt_0 (lt_min (div_pos (sub_pos.mpr hgt_s) hpos)
                    (lt_min (div_pos (sub_pos.mpr hlt_t) (by positivity))
                      (div_pos (sub_pos.mpr hgt_t) (by positivity))))
                set ε := m / 2
                have hε_pos : 0 < ε := div_pos hm_pos (by norm_num)
                have hε_le_m : ε ≤ m := div_le_self hm_pos.le (by norm_num)
                have hmem' : τ₁ - ε ∈ clipParamSet e R_rect := by
                  refine ⟨⟨?_, by linarith [hi.2.1, hi.2.2.1]⟩, (hrect_iff _).mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
                  · have : ε ≤ τ₁ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
                    linarith
                  · rw [hs_coord]
                    have hc₁ := hs_coord τ₁
                    have hεs : ε ≤ (inner ℝ (edgePt e τ₁ - o) e₁ - s_lo) / inner ℝ e.tau e₁ :=
                      hε_le_m.trans ((min_le_right _ _).trans (min_le_left _ _))
                    have hmul := (le_div_iff₀ hpos).mp hεs
                    linarith
                  · rw [hs_coord]
                    have hc₁ := hs_coord τ₁
                    have hmul_nn : 0 ≤ ε * inner ℝ e.tau e₁ := mul_nonneg hε_pos.le hpos.le
                    linarith [hm.1.2]
                  · rw [ht_coord]
                    have hc₁ := ht_coord τ₁
                    have hεt : ε ≤ (inner ℝ (edgePt e τ₁ - o) e₂ - t_lo) / (|inner ℝ e.tau e₂| + 1) :=
                      hε_le_m.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
                    have hmul := (le_div_iff₀ (by positivity)).mp hεt
                    have hle : ε * inner ℝ e.tau e₂ ≤ ε * (|inner ℝ e.tau e₂| + 1) :=
                      mul_le_mul_of_nonneg_left (by linarith [le_abs_self (inner ℝ e.tau e₂)]) hε_pos.le
                    linarith
                  · rw [ht_coord]
                    have hc₁ := ht_coord τ₁
                    have hεt : ε ≤ (t_hi - inner ℝ (edgePt e τ₁ - o) e₂) / (|inner ℝ e.tau e₂| + 1) :=
                      hε_le_m.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
                    have hmul := (le_div_iff₀ (by positivity)).mp hεt
                    have hle : -ε * inner ℝ e.tau e₂ ≤ ε * (|inner ℝ e.tau e₂| + 1) := by
                      have := mul_le_mul_of_nonneg_left (by linarith [neg_abs_le (inner ℝ e.tau e₂)] : -inner ℝ e.tau e₂ ≤ |inner ℝ e.tau e₂| + 1) hε_pos.le
                      linarith
                    linarith
                have := ((hi.2.2.2 (τ₁ - ε)).mp hmem').1
                linarith
              have hzero_s : inner ℝ e.tau e₁ = 0 := le_antisymm (not_lt.mp hnot_pos) (not_lt.mp hnot_neg)
              have hmem_seg : framePt o e₂ e₁ (inner ℝ (edgePt e τ₁ - o) e₂) s_hi ∈ e.voronoiSeg := by
                have hpt : framePt o e₂ e₁ (inner ℝ (edgePt e τ₁ - o) e₂) s_hi = edgePt e τ₁ := by
                  rw [← h]
                  have hsub : edgePt e τ₁ - o = inner ℝ (edgePt e τ₁ - o) e₁ • e₁ + inner ℝ (edgePt e τ₁ - o) e₂ • e₂ := by
                    have hrot : e₂ = rot90 e₁ ∨ e₂ = -rot90 e₁ := by
                      have hd := eq_smul_rot90_of_inner_eq_zero hf.norm_e₁ hf.orth
                      set k := inner ℝ (rot90 e₁) e₂
                      have hnorm : |k| = 1 := by
                        have := congrArg norm hd
                        rw [hf.norm_e₂, norm_smul, Real.norm_eq_abs, norm_rot90, hf.norm_e₁, mul_one] at this
                        exact this.symm
                      rcases eq_or_eq_neg_of_abs_eq hnorm with hk1 | hk1
                      · left; rw [hd, hk1, one_smul]
                      · right; rw [hd, hk1, neg_one_smul]
                    have hd := plane_orthonormal_decomp hf.norm_e₁ (edgePt e τ₁ - o)
                    rw [real_inner_comm e₁, real_inner_comm e₂]
                    rcases hrot with h | h
                    · simpa only [h] using hd
                    · simpa only [h, inner_neg_left, neg_smul, smul_neg, neg_neg] using hd
                  dsimp only [framePt]
                  conv_rhs => rw [show edgePt e τ₁ = o + (edgePt e τ₁ - o) by abel, hsub]
                  abel
                rw [hpt]
                have hτ_mem : τ₁ ∈ Set.Icc 0 e.ell := ⟨hi.1, le_trans hi.2.1 hi.2.2.1⟩
                exact ⟨1 - τ₁ / e.ell, τ₁ / e.ell, by
                    rw [sub_nonneg, div_le_one e.ell_pos]; exact hτ_mem.2,
                  div_nonneg hτ_mem.1 e.ell_pos.le, by ring, by
                    unfold edgePt
                    have hc : e.cPlus = e.cMinus + e.ell • e.tau := by
                      rw [← e.cPlus_sub_cMinus]; abel
                    rw [hc, sub_smul, one_smul, smul_add, smul_smul, div_mul_cancel₀ _ e.ell_pos.ne']
                    abel⟩
              exact (generalPosLine_edge_transverse hf.swap hgp_s_hi he hmem_seg).1 hzero_s)
            have hgt_s : s_lo < inner ℝ (edgePt e τ₁ - o) e₁ := lt_of_le_of_ne hm.1.1 (Ne.symm hnot.2.1)
            have hgt_t : t_lo < inner ℝ (edgePt e τ₁ - o) e₂ := lt_of_le_of_ne hm.2.1 (Ne.symm hnot.2.2.2)
            have hlt_t : inner ℝ (edgePt e τ₁ - o) e₂ < t_hi := lt_of_le_of_ne hm.2.2 hnot.2.2.1
            set m := min τ₁
              (min (min ((s_hi - inner ℝ (edgePt e τ₁ - o) e₁) / (|inner ℝ e.tau e₁| + 1))
                        ((inner ℝ (edgePt e τ₁ - o) e₁ - s_lo) / (|inner ℝ e.tau e₁| + 1)))
                   (min ((t_hi - inner ℝ (edgePt e τ₁ - o) e₂) / (|inner ℝ e.tau e₂| + 1))
                        ((inner ℝ (edgePt e τ₁ - o) e₂ - t_lo) / (|inner ℝ e.tau e₂| + 1))))
            have hm_pos : 0 < m :=
              lt_min hgt_0
                (lt_min
                  (lt_min (div_pos (sub_pos.mpr hs_lt) (by positivity))
                          (div_pos (sub_pos.mpr hgt_s) (by positivity)))
                  (lt_min (div_pos (sub_pos.mpr hlt_t) (by positivity))
                          (div_pos (sub_pos.mpr hgt_t) (by positivity))))
            set ε := m / 2
            have hε_pos : 0 < ε := div_pos hm_pos (by norm_num)
            have hε_le_m : ε ≤ m := div_le_self hm_pos.le (by norm_num)
            have hmem' : τ₁ - ε ∈ clipParamSet e R_rect := by
              refine ⟨⟨?_, by linarith [hi.2.1, hi.2.2.1]⟩, (hrect_iff _).mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
              · have : ε ≤ τ₁ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
                linarith
              · rw [hs_coord]
                have hc₁ := hs_coord τ₁
                have hεs : ε ≤ (inner ℝ (edgePt e τ₁ - o) e₁ - s_lo) / (|inner ℝ e.tau e₁| + 1) :=
                  hε_le_m.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
                have hmul := (le_div_iff₀ (by positivity)).mp hεs
                have hle : ε * inner ℝ e.tau e₁ ≤ ε * (|inner ℝ e.tau e₁| + 1) :=
                  mul_le_mul_of_nonneg_left (by linarith only [le_abs_self (inner ℝ e.tau e₁)]) hε_pos.le
                linarith only [hc₁, hmul, hle]
              · rw [hs_coord]
                have hc₁ := hs_coord τ₁
                have hεs : ε ≤ (s_hi - inner ℝ (edgePt e τ₁ - o) e₁) / (|inner ℝ e.tau e₁| + 1) :=
                  hε_le_m.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
                have hmul := (le_div_iff₀ (by positivity)).mp hεs
                have hle : -ε * inner ℝ e.tau e₁ ≤ ε * (|inner ℝ e.tau e₁| + 1) := by
                  have h0 := mul_le_mul_of_nonneg_left (by linarith only [neg_abs_le (inner ℝ e.tau e₁)] : -inner ℝ e.tau e₁ ≤ |inner ℝ e.tau e₁| + 1) hε_pos.le
                  linarith only [h0]
                linarith only [hc₁, hmul, hle]
              · rw [ht_coord]
                have hc₁ := ht_coord τ₁
                have hεt : ε ≤ (inner ℝ (edgePt e τ₁ - o) e₂ - t_lo) / (|inner ℝ e.tau e₂| + 1) :=
                  hε_le_m.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
                have hmul := (le_div_iff₀ (by positivity)).mp hεt
                have hle : ε * inner ℝ e.tau e₂ ≤ ε * (|inner ℝ e.tau e₂| + 1) :=
                  mul_le_mul_of_nonneg_left (by linarith only [le_abs_self (inner ℝ e.tau e₂)]) hε_pos.le
                linarith only [hc₁, hmul, hle]
              · rw [ht_coord]
                have hc₁ := ht_coord τ₁
                have hεt : ε ≤ (t_hi - inner ℝ (edgePt e τ₁ - o) e₂) / (|inner ℝ e.tau e₂| + 1) :=
                  hε_le_m.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
                have hmul := (le_div_iff₀ (by positivity)).mp hεt
                have hle : -ε * inner ℝ e.tau e₂ ≤ ε * (|inner ℝ e.tau e₂| + 1) := by
                  have h0 := mul_le_mul_of_nonneg_left (by linarith only [neg_abs_le (inner ℝ e.tau e₂)] : -inner ℝ e.tau e₂ ≤ |inner ℝ e.tau e₂| + 1) hε_pos.le
                  linarith only [h0]
                linarith only [hc₁, hmul, hle]
            have hmem1 := ((hi.2.2.2 (τ₁ - ε)).mp hmem').1
            linarith only [hmem1, hε_pos]
          -- Helper: recover `framePt` from coordinates.
          have hfp_of_coord : ∀ w : Plane,
              framePt o e₁ e₂ (inner ℝ (w - o) e₁) (inner ℝ (w - o) e₂) = w := by
            intro w
            have hrot : e₂ = rot90 e₁ ∨ e₂ = -rot90 e₁ := by
              have hd := eq_smul_rot90_of_inner_eq_zero hf.norm_e₁ hf.orth
              set k := inner ℝ (rot90 e₁) e₂
              have hnorm : |k| = 1 := by
                have := congrArg norm hd
                rw [hf.norm_e₂, norm_smul, Real.norm_eq_abs, norm_rot90, hf.norm_e₁, mul_one] at this
                exact this.symm
              rcases eq_or_eq_neg_of_abs_eq hnorm with hk1 | hk1
              · left; rw [hd, hk1, one_smul]
              · right; rw [hd, hk1, neg_one_smul]
            have hsub : w - o = inner ℝ (w - o) e₁ • e₁ + inner ℝ (w - o) e₂ • e₂ := by
              have hd := plane_orthonormal_decomp hf.norm_e₁ (w - o)
              rw [real_inner_comm e₁ (w - o), real_inner_comm e₂ (w - o)]
              rcases hrot with h | h
              · simpa only [h] using hd
              · simpa only [h, inner_neg_left, neg_smul, smul_neg, neg_neg] using hd
            dsimp only [framePt]
            conv_rhs => rw [show w = o + (w - o) by abel, hsub]
            abel
          -- Helper: `g_hi` satisfies `0 ≤ g_hi + tb_hi` and equals `w_edge e * H_right e` when `e ∈ C_right` with `τ_s > 0`.
          have hpos_open_of : ∀ τ : ℝ, 0 ≤ τ → τ < e.ell →
              (inner ℝ (edgePt e τ - o) e₁ = s_hi ∨ inner ℝ (edgePt e τ - o) e₁ = s_lo ∨
               inner ℝ (edgePt e τ - o) e₂ = t_hi ∨ inner ℝ (edgePt e τ - o) e₂ = t_lo) →
              edgePt e τ ∈ e.voronoiOpenSeg := by
            intro τ h0 hlt hside
            refine hopen_of τ (lt_of_le_of_ne h0 ?_) hlt
            intro heq
            have hpt : edgePt e τ = e.cMinus := by rw [← heq]; unfold edgePt; simp
            rw [hpt] at hside
            rcases hside with h | h | h | h
            · exact (hgp_s_hi.1 e he).1 h
            · exact (hgp_s_lo.1 e he).1 h
            · exact (hgp_t_hi.1 e he).1 h
            · exact (hgp_t_lo.1 e he).1 h
          have hpos_open_of' : ∀ τ : ℝ, 0 < τ → τ ≤ e.ell →
              (inner ℝ (edgePt e τ - o) e₁ = s_hi ∨ inner ℝ (edgePt e τ - o) e₁ = s_lo ∨
               inner ℝ (edgePt e τ - o) e₂ = t_hi ∨ inner ℝ (edgePt e τ - o) e₂ = t_lo) →
              edgePt e τ ∈ e.voronoiOpenSeg := by
            intro τ h0 hle hside
            refine hopen_of τ h0 (lt_of_le_of_ne hle ?_)
            intro heq
            have hpt : edgePt e τ = e.cPlus := by rw [heq]; unfold edgePt; rw [← e.cPlus_sub_cMinus]; abel
            rw [hpt] at hside
            rcases hside with h | h | h | h
            · exact (hgp_s_hi.1 e he).2 h
            · exact (hgp_s_lo.1 e he).2 h
            · exact (hgp_t_hi.1 e he).2 h
            · exact (hgp_t_lo.1 e he).2 h
          -- Bound `g_hi` and `g_lo` cleanly.
          have hghi : (if e ∈ C_right ∧ 0 < inner ℝ e.tau e₁ then w_edge e * H_right e else 0) ≤
              g_hi + (if e ∈ C_top ∧ 0 < inner ℝ e.tau e₂ then 20 * r * w_edge e else 0) +
                     (if e ∈ C_bot ∧ inner ℝ e.tau e₂ < 0 then 20 * r * w_edge e else 0) := by
            by_cases h2 : τ₂ = e.ell
            · have hnr : ¬ (e ∈ C_right ∧ 0 < inner ℝ e.tau e₁) := by
                rintro ⟨hcr, hpos⟩
                have ⟨htc, hopen⟩ := htCross_spec e hcr
                have hR_m : framePt o e₁ e₂ s_hi (tCross e) ∈ R_rect :=
                  ⟨s_hi, tCross e, ⟨by linarith [hs_lo_mem.2, hs_hi_mem.1], le_rfl⟩, htc, rfl⟩
                obtain ⟨α, β, hα, hβ, hαβ, hxeq⟩ := hopen
                have hτ_lt : β * e.ell < e.ell := by nlinarith [e.ell_pos, hα]
                have hpt_eq : edgePt e (β * e.ell) = framePt o e₁ e₂ s_hi (tCross e) := by
                  have hswap : framePt o e₂ e₁ (tCross e) s_hi = framePt o e₁ e₂ s_hi (tCross e) := by
                    unfold framePt; abel
                  rw [← hswap, ← hxeq]; unfold edgePt
                  rw [mul_smul, ← e.cPlus_sub_cMinus, show α = 1 - β by linarith only [hαβ],
                    sub_smul, one_smul, smul_sub]
                  abel
                have hτ_mem : β * e.ell ∈ clipParamSet e R_rect :=
                  ⟨⟨(mul_pos hβ e.ell_pos).le, hτ_lt.le⟩, hpt_eq ▸ hR_m⟩
                have hlt_hi : β * e.ell < τ₂ := by rw [h2]; exact hτ_lt
                have hτ_s : s_hi < inner ℝ (edgePt e τ₂ - o) e₁ := by
                  have h0 : inner ℝ (edgePt e (β * e.ell) - o) e₁ = s_hi := by
                    rw [hpt_eq]; exact hf.inner_framePt_sub_e₁ o s_hi (tCross e)
                  have hs1 := hs_coord (β * e.ell)
                  have hs2 := hs_coord τ₂
                  have hmul : 0 < (τ₂ - β * e.ell) * inner ℝ e.tau e₁ := mul_pos (sub_pos.mpr hlt_hi) hpos
                  linarith only [h0, hs1, hs2, hmul]
                linarith [((hrect_iff (edgePt e τ₂)).mp h2_mem).1.2]
              dsimp only [g_hi]
              simp only [ite_eq_left h2, ite_eq_right hnr, zero_add]
              have hnn1 : 0 ≤ (if e ∈ C_top ∧ 0 < inner ℝ e.tau e₂ then 20 * r * w_edge e else 0) := by
                split_ifs; exact mul_nonneg (by positivity) (hw_nn e); exact le_rfl
              have hnn2 : 0 ≤ (if e ∈ C_bot ∧ inner ℝ e.tau e₂ < 0 then 20 * r * w_edge e else 0) := by
                split_ifs; exact mul_nonneg (by positivity) (hw_nn e); exact le_rfl
              linarith only [hnn1, hnn2]
            · dsimp only [g_hi]; simp only [ite_eq_right h2]
              have hlt_ell : τ₂ < e.ell := lt_of_le_of_ne hi.2.2.1 h2
              rcases hbdry_hi h2 with ⟨hs_eq, hpos⟩ | hs_lo_eq | ht_hi_eq | ht_lo_eq
              · have hopen := hpos_open_of τ₂ (le_trans hi.1 hi.2.1) hlt_ell (Or.inl hs_eq)
                have hm := (hrect_iff (edgePt e τ₂)).mp h2_mem
                have hfp : framePt o e₂ e₁ (inner ℝ (edgePt e τ₂ - o) e₂) s_hi = edgePt e τ₂ := by
                  rw [show framePt o e₂ e₁ (inner ℝ (edgePt e τ₂ - o) e₂) s_hi =
                      framePt o e₁ e₂ s_hi (inner ℝ (edgePt e τ₂ - o) e₂) by unfold framePt; abel,
                    ← hs_eq, hfp_of_coord]
                have hcr : e ∈ C_right :=
                  (mem_crossingEdges p hlf hcov z 30 (by norm_num) o e₂ e₁ t_lo t_hi s_hi).mpr
                    ⟨he, inner ℝ (edgePt e τ₂ - o) e₂, hm.2, hfp.symm ▸ hopen⟩
                have ht_uniq : tCross e = inner ℝ (edgePt e τ₂ - o) e₂ :=
                  generalPosLine_edge_unique_s hf.swap (generalPosLine_edge_transverse hf.swap hgp_s_hi he
                    (openSegment_subset_segment ℝ _ _ (htCross_spec e hcr).2)).1
                    (openSegment_subset_segment ℝ _ _ (htCross_spec e hcr).2)
                    (hfp.symm ▸ openSegment_subset_segment ℝ _ _ hopen)
                have hH_eq : H (edgePt e τ₂) = H_right e := by
                  dsimp only [H_right]; rw [ht_uniq, ← hs_eq, hfp_of_coord]
                have hw_eq : e.a * inner ℝ e.tau e₁ = w_edge e := by
                  dsimp only [w_edge]; rw [abs_of_pos hpos]
                rw [ite_eq_left ⟨hcr, hpos⟩, hw_eq, hH_eq]
                have hnn1 : 0 ≤ (if e ∈ C_top ∧ 0 < inner ℝ e.tau e₂ then 20 * r * w_edge e else 0) := by
                  split_ifs; exact mul_nonneg (by positivity) (hw_nn e); exact le_rfl
                have hnn2 : 0 ≤ (if e ∈ C_bot ∧ inner ℝ e.tau e₂ < 0 then 20 * r * w_edge e else 0) := by
                  split_ifs; exact mul_nonneg (by positivity) (hw_nn e); exact le_rfl
                linarith only [hnn1, hnn2]
              · have hfp := hfp_of_coord (edgePt e τ₂)
                rw [hs_lo_eq] at hfp
                have hzero : H (edgePt e τ₂) = 0 := by rw [← hfp]; exact hH_left _
                rw [hzero, mul_zero]
                have hnr : ¬ (e ∈ C_right ∧ 0 < inner ℝ e.tau e₁) := by
                  rintro ⟨hcr, hpos⟩
                  have ⟨htc, hopen⟩ := htCross_spec e hcr
                  obtain ⟨α, β, hα, hβ, hαβ, hxeq⟩ := hopen
                  have hpt_eq : edgePt e (β * e.ell) = framePt o e₁ e₂ s_hi (tCross e) := by
                    have hswap : framePt o e₂ e₁ (tCross e) s_hi = framePt o e₁ e₂ s_hi (tCross e) := by
                      unfold framePt; abel
                    rw [← hswap, ← hxeq]; unfold edgePt
                    rw [mul_smul, ← e.cPlus_sub_cMinus, show α = 1 - β by linarith only [hαβ],
                      sub_smul, one_smul, smul_sub]
                    abel
                  have hτ_mem : β * e.ell ∈ clipParamSet e R_rect :=
                    ⟨⟨(mul_pos hβ e.ell_pos).le, (by nlinarith [e.ell_pos, hα] : β * e.ell < e.ell).le⟩,
                      hpt_eq ▸ ⟨s_hi, tCross e, ⟨by linarith [hs_lo_mem.2, hs_hi_mem.1], le_rfl⟩, htc, rfl⟩⟩
                  have hle := ((hi.2.2.2 _).mp hτ_mem).2
                  have h1 := hs_coord τ₂
                  have h2' := hs_coord (β * e.ell)
                  rw [hpt_eq, hf.inner_framePt_sub_e₁] at h2'
                  nlinarith [hs_lo_mem.2, hs_hi_mem.1]
                rw [ite_eq_right hnr]
                have hnn1 : 0 ≤ (if e ∈ C_top ∧ 0 < inner ℝ e.tau e₂ then 20 * r * w_edge e else 0) := by
                  split_ifs; exact mul_nonneg (by positivity) (hw_nn e); exact le_rfl
                have hnn2 : 0 ≤ (if e ∈ C_bot ∧ inner ℝ e.tau e₂ < 0 then 20 * r * w_edge e else 0) := by
                  split_ifs; exact mul_nonneg (by positivity) (hw_nn e); exact le_rfl
                linarith only [hnn1, hnn2]
              · have hopen := hpos_open_of τ₂ (le_trans hi.1 hi.2.1) hlt_ell (Or.inr (Or.inr (Or.inl ht_hi_eq)))
                have hpos_t : 0 < inner ℝ e.tau e₂ := by
                  have hne_t : inner ℝ e.tau e₂ ≠ 0 := by
                    have hfp := hfp_of_coord (edgePt e τ₂); rw [ht_hi_eq] at hfp
                    exact (generalPosLine_edge_transverse hf hgp_t_hi he (hfp.symm ▸ openSegment_subset_segment ℝ _ _ hopen)).1
                  by_contra hnp; push Not at hnp
                  have hneg : inner ℝ e.tau e₂ < 0 := lt_of_le_of_ne hnp hne_t
                  have hlt_s : inner ℝ (edgePt e τ₂ - o) e₁ < s_hi :=
                    lt_of_le_of_ne ((hrect_iff _).mp h2_mem).1.2 (fun h => hno_corner e he s_hi (Or.inr rfl) t_hi (Or.inr rfl)
                      (by rw [← h, ← ht_hi_eq, hfp_of_coord]; exact openSegment_subset_segment ℝ _ _ hopen))
                  have hgt_s : s_lo < inner ℝ (edgePt e τ₂ - o) e₁ :=
                    lt_of_le_of_ne ((hrect_iff _).mp h2_mem).1.1 (fun h => hno_corner e he s_lo (Or.inl rfl) t_hi (Or.inr rfl)
                      (by rw [h, ← ht_hi_eq, hfp_of_coord]; exact openSegment_subset_segment ℝ _ _ hopen))
                  set m := min (e.ell - τ₂) (min ((t_hi - t_lo) / (-inner ℝ e.tau e₂))
                    (min ((s_hi - inner ℝ (edgePt e τ₂ - o) e₁) / (|inner ℝ e.tau e₁| + 1))
                         ((inner ℝ (edgePt e τ₂ - o) e₁ - s_lo) / (|inner ℝ e.tau e₁| + 1))))
                  have hm_pos : 0 < m := lt_min (by linarith only [hlt_ell]) (lt_min
                    (div_pos (by linarith only [ht_lo_mem.2, ht_hi_mem.1, hr]) (by linarith only [hneg]))
                    (lt_min (div_pos (by linarith only [hlt_s]) (by positivity))
                            (div_pos (by linarith only [hgt_s]) (by positivity))))
                  set ε := m / 2
                  have hε_pos : 0 < ε := div_pos hm_pos (by norm_num)
                  have hmem' : τ₂ + ε ∈ clipParamSet e R_rect := by
                    refine ⟨⟨by linarith only [hi.1, hi.2.1, hε_pos], ?_⟩, (hrect_iff _).mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
                    · have hε_half : ε ≤ (e.ell - τ₂) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
                      linarith only [hε_half, hlt_ell]
                    · rw [hs_coord]; have hs2 := hs_coord τ₂
                      have hεs : ε ≤ (inner ℝ (edgePt e τ₂ - o) e₁ - s_lo) / (|inner ℝ e.tau e₁| + 1) :=
                        (div_le_self hm_pos.le (by norm_num)).trans
                          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
                      have hmul := (le_div_iff₀ (by positivity : (0:ℝ) < |inner ℝ e.tau e₁| + 1)).mp hεs
                      nlinarith only [hs2, hmul, neg_abs_le (inner ℝ e.tau e₁), hε_pos]
                    · rw [hs_coord]; have hs2 := hs_coord τ₂
                      have hεs : ε ≤ (s_hi - inner ℝ (edgePt e τ₂ - o) e₁) / (|inner ℝ e.tau e₁| + 1) :=
                        (div_le_self hm_pos.le (by norm_num)).trans
                          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
                      have hmul := (le_div_iff₀ (by positivity : (0:ℝ) < |inner ℝ e.tau e₁| + 1)).mp hεs
                      nlinarith only [hs2, hmul, le_abs_self (inner ℝ e.tau e₁), hε_pos]
                    · rw [ht_coord]; have ht2 := ht_coord τ₂
                      have hεt : ε ≤ (t_hi - t_lo) / (-inner ℝ e.tau e₂) :=
                        (div_le_self hm_pos.le (by norm_num)).trans ((min_le_right _ _).trans (min_le_left _ _))
                      have hmul := (le_div_iff₀ (by linarith only [hneg] : (0:ℝ) < -inner ℝ e.tau e₂)).mp hεt
                      nlinarith only [ht2, ht_hi_eq, hmul]
                    · rw [ht_coord]; have ht2 := ht_coord τ₂
                      nlinarith only [ht2, ht_hi_eq, hε_pos, hneg]
                  linarith only [((hi.2.2.2 (τ₂ + ε)).mp hmem').2, hε_pos]
                have hct : e ∈ C_top := by
                  refine Finset.mem_filter.mpr ⟨he, inner ℝ (edgePt e τ₂ - o) e₁, ?_, ?_⟩
                  · have hfp := hfp_of_coord (edgePt e τ₂); rw [ht_hi_eq] at hfp; rwa [hfp]
                  · have hfp := hfp_of_coord (edgePt e τ₂); rw [ht_hi_eq] at hfp; rw [hfp]; exact hR_sub_int h2_mem
                have hnr : ¬ (e ∈ C_right ∧ 0 < inner ℝ e.tau e₁) := by
                  rintro ⟨hcr, hpos⟩
                  have ⟨htc, hopen_r⟩ := htCross_spec e hcr
                  obtain ⟨α, β, hα, hβ, hαβ, hxeq⟩ := hopen_r
                  have hpt_eq : edgePt e (β * e.ell) = framePt o e₁ e₂ s_hi (tCross e) := by
                    have hswap : framePt o e₂ e₁ (tCross e) s_hi = framePt o e₁ e₂ s_hi (tCross e) := by
                      unfold framePt; abel
                    rw [← hswap, ← hxeq]; unfold edgePt
                    rw [mul_smul, ← e.cPlus_sub_cMinus, show α = 1 - β by linarith only [hαβ],
                      sub_smul, one_smul, smul_sub]
                    abel
                  have hτ_mem : β * e.ell ∈ clipParamSet e R_rect :=
                    ⟨⟨(mul_pos hβ e.ell_pos).le, (by nlinarith [e.ell_pos, hα] : β * e.ell < e.ell).le⟩,
                      hpt_eq ▸ ⟨s_hi, tCross e, ⟨by linarith [hs_lo_mem.2, hs_hi_mem.1], le_rfl⟩, htc, rfl⟩⟩
                  have hle := ((hi.2.2.2 _).mp hτ_mem).2
                  have h1 := ht_coord τ₂
                  have h2' := ht_coord (β * e.ell)
                  rw [hpt_eq, hf.inner_framePt_sub_e₂] at h2'
                  have hs1 := hs_coord τ₂
                  have hs2 := hs_coord (β * e.ell)
                  rw [hpt_eq, hf.inner_framePt_sub_e₁] at hs2
                  have hτ₂_s_le : inner ℝ (edgePt e τ₂ - o) e₁ ≤ s_hi := ((hrect_iff _).mp h2_mem).1.2
                  rcases eq_or_lt_of_le htc.2 with heq_t | hlt_t
                  · exact hno_corner e he s_hi (Or.inr rfl) t_hi (Or.inr rfl)
                      ⟨α, β, hα.le, hβ.le, hαβ, by rw [hxeq, ← heq_t]; unfold framePt; abel⟩
                  · have hlt_τ : β * e.ell < τ₂ := lt_of_le_of_ne hle (fun heq => by
                      rw [← heq] at h1 ht_hi_eq; linarith only [h1, h2', ht_hi_eq, hlt_t])
                    have hmul_pos : 0 < (τ₂ - β * e.ell) * inner ℝ e.tau e₁ :=
                      mul_pos (sub_pos.mpr hlt_τ) hpos
                    linarith only [hs1, hs2, hτ₂_s_le, hmul_pos]
                have hHb := hH_bounds (edgePt e τ₂) h2_mem
                have hab : -(20 * r * w_edge e) ≤ e.a * inner ℝ e.tau e₁ * H (edgePt e τ₂) := by
                  have h1 : |e.a * inner ℝ e.tau e₁ * H (edgePt e τ₂)| ≤ 20 * r * w_edge e := by
                    rw [abs_mul, abs_mul, abs_of_pos e.a_pos, abs_of_nonneg hHb.1]
                    dsimp only [w_edge]
                    have hle := mul_le_mul_of_nonneg_left hHb.2 (mul_nonneg e.a_pos.le (abs_nonneg (inner ℝ e.tau e₁)))
                    linarith only [hle]
                  linarith [(abs_le.mp h1).1]
                rw [ite_eq_right hnr, show (if e ∈ C_top ∧ 0 < inner ℝ e.tau e₂ then 20 * r * w_edge e else 0) =
                  20 * r * w_edge e from ite_eq_left ⟨hct, hpos_t⟩]
                have hnn : 0 ≤ (if e ∈ C_bot ∧ inner ℝ e.tau e₂ < 0 then 20 * r * w_edge e else 0) := by
                  split_ifs; exact mul_nonneg (by positivity) (hw_nn e); exact le_rfl
                linarith only [hab, hnn]
              · have hopen := hpos_open_of τ₂ (le_trans hi.1 hi.2.1) hlt_ell (Or.inr (Or.inr (Or.inr ht_lo_eq)))
                have hneg_t : inner ℝ e.tau e₂ < 0 := by
                  have hne_t : inner ℝ e.tau e₂ ≠ 0 := by
                    have hfp := hfp_of_coord (edgePt e τ₂); rw [ht_lo_eq] at hfp
                    exact (generalPosLine_edge_transverse hf hgp_t_lo he (hfp.symm ▸ openSegment_subset_segment ℝ _ _ hopen)).1
                  by_contra hnn; push Not at hnn
                  have hpos : 0 < inner ℝ e.tau e₂ := lt_of_le_of_ne hnn (Ne.symm hne_t)
                  have hlt_s : inner ℝ (edgePt e τ₂ - o) e₁ < s_hi :=
                    lt_of_le_of_ne ((hrect_iff _).mp h2_mem).1.2 (fun h => hno_corner e he s_hi (Or.inr rfl) t_lo (Or.inl rfl)
                      (by rw [← h, ← ht_lo_eq, hfp_of_coord]; exact openSegment_subset_segment ℝ _ _ hopen))
                  have hgt_s : s_lo < inner ℝ (edgePt e τ₂ - o) e₁ :=
                    lt_of_le_of_ne ((hrect_iff _).mp h2_mem).1.1 (fun h => hno_corner e he s_lo (Or.inl rfl) t_lo (Or.inl rfl)
                      (by rw [h, ← ht_lo_eq, hfp_of_coord]; exact openSegment_subset_segment ℝ _ _ hopen))
                  set m := min (e.ell - τ₂) (min ((t_hi - t_lo) / inner ℝ e.tau e₂)
                    (min ((s_hi - inner ℝ (edgePt e τ₂ - o) e₁) / (|inner ℝ e.tau e₁| + 1))
                         ((inner ℝ (edgePt e τ₂ - o) e₁ - s_lo) / (|inner ℝ e.tau e₁| + 1))))
                  have hm_pos : 0 < m := lt_min (by linarith only [hlt_ell]) (lt_min
                    (div_pos (by linarith only [ht_lo_mem.2, ht_hi_mem.1, hr]) hpos)
                    (lt_min (div_pos (by linarith only [hlt_s]) (by positivity))
                            (div_pos (by linarith only [hgt_s]) (by positivity))))
                  set ε := m / 2
                  have hε_pos : 0 < ε := div_pos hm_pos (by norm_num)
                  have hmem' : τ₂ + ε ∈ clipParamSet e R_rect := by
                    refine ⟨⟨by linarith only [hi.1, hi.2.1, hε_pos], ?_⟩, (hrect_iff _).mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
                    · have hε_half : ε ≤ (e.ell - τ₂) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
                      linarith only [hε_half, hlt_ell]
                    · rw [hs_coord]; have hs2 := hs_coord τ₂
                      have hεs : ε ≤ (inner ℝ (edgePt e τ₂ - o) e₁ - s_lo) / (|inner ℝ e.tau e₁| + 1) :=
                        (div_le_self hm_pos.le (by norm_num)).trans
                          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
                      have hmul := (le_div_iff₀ (by positivity : (0:ℝ) < |inner ℝ e.tau e₁| + 1)).mp hεs
                      nlinarith only [hs2, hmul, neg_abs_le (inner ℝ e.tau e₁), hε_pos]
                    · rw [hs_coord]; have hs2 := hs_coord τ₂
                      have hεs : ε ≤ (s_hi - inner ℝ (edgePt e τ₂ - o) e₁) / (|inner ℝ e.tau e₁| + 1) :=
                        (div_le_self hm_pos.le (by norm_num)).trans
                          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
                      have hmul := (le_div_iff₀ (by positivity : (0:ℝ) < |inner ℝ e.tau e₁| + 1)).mp hεs
                      nlinarith only [hs2, hmul, le_abs_self (inner ℝ e.tau e₁), hε_pos]
                    · rw [ht_coord]; have ht2 := ht_coord τ₂
                      nlinarith only [ht2, ht_lo_eq, hε_pos, hpos]
                    · rw [ht_coord]; have ht2 := ht_coord τ₂
                      have hεt : ε ≤ (t_hi - t_lo) / inner ℝ e.tau e₂ :=
                        (div_le_self hm_pos.le (by norm_num)).trans ((min_le_right _ _).trans (min_le_left _ _))
                      have hmul := (le_div_iff₀ hpos).mp hεt
                      nlinarith only [ht2, ht_lo_eq, hmul]
                  linarith only [((hi.2.2.2 (τ₂ + ε)).mp hmem').2, hε_pos]
                have hcb : e ∈ C_bot := by
                  refine Finset.mem_filter.mpr ⟨he, inner ℝ (edgePt e τ₂ - o) e₁, ?_, ?_⟩
                  · have hfp := hfp_of_coord (edgePt e τ₂); rw [ht_lo_eq] at hfp; rwa [hfp]
                  · have hfp := hfp_of_coord (edgePt e τ₂); rw [ht_lo_eq] at hfp; rw [hfp]; exact hR_sub_int h2_mem
                have hnr : ¬ (e ∈ C_right ∧ 0 < inner ℝ e.tau e₁) := by
                  rintro ⟨hcr, hpos⟩
                  have ⟨htc, hopen_r⟩ := htCross_spec e hcr
                  obtain ⟨α, β, hα, hβ, hαβ, hxeq⟩ := hopen_r
                  have hpt_eq : edgePt e (β * e.ell) = framePt o e₁ e₂ s_hi (tCross e) := by
                    have hswap : framePt o e₂ e₁ (tCross e) s_hi = framePt o e₁ e₂ s_hi (tCross e) := by
                      unfold framePt; abel
                    rw [← hswap, ← hxeq]; unfold edgePt
                    rw [mul_smul, ← e.cPlus_sub_cMinus, show α = 1 - β by linarith only [hαβ],
                      sub_smul, one_smul, smul_sub]
                    abel
                  have hτ_mem : β * e.ell ∈ clipParamSet e R_rect :=
                    ⟨⟨(mul_pos hβ e.ell_pos).le, (by nlinarith [e.ell_pos, hα] : β * e.ell < e.ell).le⟩,
                      hpt_eq ▸ ⟨s_hi, tCross e, ⟨by linarith [hs_lo_mem.2, hs_hi_mem.1], le_rfl⟩, htc, rfl⟩⟩
                  have hle := ((hi.2.2.2 _).mp hτ_mem).2
                  have h1 := ht_coord τ₂
                  have h2' := ht_coord (β * e.ell)
                  rw [hpt_eq, hf.inner_framePt_sub_e₂] at h2'
                  have hs1 := hs_coord τ₂
                  have hs2 := hs_coord (β * e.ell)
                  rw [hpt_eq, hf.inner_framePt_sub_e₁] at hs2
                  have hτ₂_s_le : inner ℝ (edgePt e τ₂ - o) e₁ ≤ s_hi := ((hrect_iff _).mp h2_mem).1.2
                  rcases eq_or_lt_of_le htc.1 with heq_t | hlt_t
                  · exact hno_corner e he s_hi (Or.inr rfl) t_lo (Or.inl rfl)
                      ⟨α, β, hα.le, hβ.le, hαβ, by rw [hxeq, heq_t]; unfold framePt; abel⟩
                  · have hlt_τ : β * e.ell < τ₂ := lt_of_le_of_ne hle (fun heq => by
                      rw [← heq] at h1 ht_lo_eq; linarith only [h1, h2', ht_lo_eq, hlt_t])
                    have hmul_pos : 0 < (τ₂ - β * e.ell) * inner ℝ e.tau e₁ :=
                      mul_pos (sub_pos.mpr hlt_τ) hpos
                    linarith only [hs1, hs2, hτ₂_s_le, hmul_pos]
                have hHb := hH_bounds (edgePt e τ₂) h2_mem
                have hab : -(20 * r * w_edge e) ≤ e.a * inner ℝ e.tau e₁ * H (edgePt e τ₂) := by
                  have h1 : |e.a * inner ℝ e.tau e₁ * H (edgePt e τ₂)| ≤ 20 * r * w_edge e := by
                    rw [abs_mul, abs_mul, abs_of_pos e.a_pos, abs_of_nonneg hHb.1]
                    dsimp only [w_edge]
                    have hle := mul_le_mul_of_nonneg_left hHb.2 (mul_nonneg e.a_pos.le (abs_nonneg (inner ℝ e.tau e₁)))
                    linarith only [hle]
                  linarith [(abs_le.mp h1).1]
                rw [ite_eq_right hnr, show (if e ∈ C_bot ∧ inner ℝ e.tau e₂ < 0 then 20 * r * w_edge e else 0) =
                  20 * r * w_edge e from ite_eq_left ⟨hcb, hneg_t⟩]
                have hnn : 0 ≤ (if e ∈ C_top ∧ 0 < inner ℝ e.tau e₂ then 20 * r * w_edge e else 0) := by
                  split_ifs; exact mul_nonneg (by positivity) (hw_nn e); exact le_rfl
                linarith only [hab, hnn]
          have hglo : (if e ∈ C_right ∧ inner ℝ e.tau e₁ < 0 then w_edge e * H_right e else 0) ≤
              g_lo + (if e ∈ C_top ∧ inner ℝ e.tau e₂ < 0 then 20 * r * w_edge e else 0) +
                     (if e ∈ C_bot ∧ 0 < inner ℝ e.tau e₂ then 20 * r * w_edge e else 0) := by
            by_cases h1 : τ₁ = 0
            · have hnr : ¬ (e ∈ C_right ∧ inner ℝ e.tau e₁ < 0) := by
                rintro ⟨hcr, hneg⟩
                have ⟨htc, hopen⟩ := htCross_spec e hcr
                have hR_m : framePt o e₁ e₂ s_hi (tCross e) ∈ R_rect :=
                  ⟨s_hi, tCross e, ⟨by linarith [hs_lo_mem.2, hs_hi_mem.1], le_rfl⟩, htc, rfl⟩
                obtain ⟨α, β, hα, hβ, hαβ, hxeq⟩ := hopen
                have hpt_eq : edgePt e (β * e.ell) = framePt o e₁ e₂ s_hi (tCross e) := by
                  have hswap : framePt o e₂ e₁ (tCross e) s_hi = framePt o e₁ e₂ s_hi (tCross e) := by
                    unfold framePt; abel
                  rw [← hswap, ← hxeq]; unfold edgePt
                  rw [mul_smul, ← e.cPlus_sub_cMinus, show α = 1 - β by linarith only [hαβ],
                    sub_smul, one_smul, smul_sub]
                  abel
                have h0_s := hs_coord τ₁
                have hb_s := hs_coord (β * e.ell)
                rw [hpt_eq, hf.inner_framePt_sub_e₁] at hb_s
                have hpos_b : 0 < β * e.ell := mul_pos hβ e.ell_pos
                have hle_s : inner ℝ (edgePt e τ₁ - o) e₁ ≤ s_hi := ((hrect_iff _).mp h1_mem).1.2
                nlinarith
              dsimp only [g_lo]
              simp only [ite_eq_left h1, ite_eq_right hnr, zero_add]
              have hnn1 : 0 ≤ (if e ∈ C_top ∧ inner ℝ e.tau e₂ < 0 then 20 * r * w_edge e else 0) := by
                split_ifs; exact mul_nonneg (by positivity) (hw_nn e); exact le_rfl
              have hnn2 : 0 ≤ (if e ∈ C_bot ∧ 0 < inner ℝ e.tau e₂ then 20 * r * w_edge e else 0) := by
                split_ifs; exact mul_nonneg (by positivity) (hw_nn e); exact le_rfl
              linarith only [hnn1, hnn2]
            · dsimp only [g_lo]; simp only [ite_eq_right h1]
              have hgt_0 : 0 < τ₁ := lt_of_le_of_ne hi.1 (Ne.symm h1)
              rcases hbdry_lo h1 with ⟨hs_eq, hneg⟩ | hs_lo_eq | ht_hi_eq | ht_lo_eq
              · have hopen := hpos_open_of' τ₁ hgt_0 (le_trans hi.2.1 hi.2.2.1) (Or.inl hs_eq)
                have hm := (hrect_iff (edgePt e τ₁)).mp h1_mem
                have hfp : framePt o e₂ e₁ (inner ℝ (edgePt e τ₁ - o) e₂) s_hi = edgePt e τ₁ := by
                  rw [show framePt o e₂ e₁ (inner ℝ (edgePt e τ₁ - o) e₂) s_hi =
                      framePt o e₁ e₂ s_hi (inner ℝ (edgePt e τ₁ - o) e₂) by unfold framePt; abel,
                    ← hs_eq, hfp_of_coord]
                have hcr : e ∈ C_right :=
                  (mem_crossingEdges p hlf hcov z 30 (by norm_num) o e₂ e₁ t_lo t_hi s_hi).mpr
                    ⟨he, inner ℝ (edgePt e τ₁ - o) e₂, hm.2, hfp.symm ▸ hopen⟩
                have ht_uniq : tCross e = inner ℝ (edgePt e τ₁ - o) e₂ :=
                  generalPosLine_edge_unique_s hf.swap (generalPosLine_edge_transverse hf.swap hgp_s_hi he
                    (openSegment_subset_segment ℝ _ _ (htCross_spec e hcr).2)).1
                    (openSegment_subset_segment ℝ _ _ (htCross_spec e hcr).2)
                    (hfp.symm ▸ openSegment_subset_segment ℝ _ _ hopen)
                have hH_eq : H (edgePt e τ₁) = H_right e := by
                  dsimp only [H_right]; rw [ht_uniq, ← hs_eq, hfp_of_coord]
                have hw_eq : -(e.a * inner ℝ e.tau e₁) = w_edge e := by
                  dsimp only [w_edge]; rw [abs_of_neg hneg]; ring
                rw [ite_eq_left ⟨hcr, hneg⟩, hH_eq]
                have hterm : -(e.a * inner ℝ e.tau e₁ * H_right e) = w_edge e * H_right e := by
                  rw [← hw_eq]; ring
                rw [hterm]
                have hnn1 : 0 ≤ (if e ∈ C_top ∧ inner ℝ e.tau e₂ < 0 then 20 * r * w_edge e else 0) := by
                  split_ifs; exact mul_nonneg (by positivity) (hw_nn e); exact le_rfl
                have hnn2 : 0 ≤ (if e ∈ C_bot ∧ 0 < inner ℝ e.tau e₂ then 20 * r * w_edge e else 0) := by
                  split_ifs; exact mul_nonneg (by positivity) (hw_nn e); exact le_rfl
                linarith only [hnn1, hnn2]
              · have hfp := hfp_of_coord (edgePt e τ₁)
                rw [hs_lo_eq] at hfp
                have hzero : H (edgePt e τ₁) = 0 := by rw [← hfp]; exact hH_left _
                rw [hzero, mul_zero, neg_zero]
                have hnr : ¬ (e ∈ C_right ∧ inner ℝ e.tau e₁ < 0) := by
                  rintro ⟨hcr, hneg⟩
                  have ⟨htc, hopen⟩ := htCross_spec e hcr
                  obtain ⟨α, β, hα, hβ, hαβ, hxeq⟩ := hopen
                  have hpt_eq : edgePt e (β * e.ell) = framePt o e₁ e₂ s_hi (tCross e) := by
                    have hswap : framePt o e₂ e₁ (tCross e) s_hi = framePt o e₁ e₂ s_hi (tCross e) := by
                      unfold framePt; abel
                    rw [← hswap, ← hxeq]; unfold edgePt
                    rw [mul_smul, ← e.cPlus_sub_cMinus, show α = 1 - β by linarith only [hαβ],
                      sub_smul, one_smul, smul_sub]
                    abel
                  have hτ_mem : β * e.ell ∈ clipParamSet e R_rect :=
                    ⟨⟨(mul_pos hβ e.ell_pos).le, (by nlinarith [e.ell_pos, hα] : β * e.ell < e.ell).le⟩,
                      hpt_eq ▸ ⟨s_hi, tCross e, ⟨by linarith [hs_lo_mem.2, hs_hi_mem.1], le_rfl⟩, htc, rfl⟩⟩
                  have hle := ((hi.2.2.2 _).mp hτ_mem).1
                  have h1' := hs_coord τ₁
                  have h2' := hs_coord (β * e.ell)
                  rw [hpt_eq, hf.inner_framePt_sub_e₁] at h2'
                  nlinarith [hs_lo_mem.2, hs_hi_mem.1]
                simp only [ite_eq_right hnr]
                have hnn1 : 0 ≤ (if e ∈ C_top ∧ inner ℝ e.tau e₂ < 0 then 20 * r * w_edge e else 0) := by
                  split_ifs; exact mul_nonneg (by positivity) (hw_nn e); exact le_rfl
                have hnn2 : 0 ≤ (if e ∈ C_bot ∧ 0 < inner ℝ e.tau e₂ then 20 * r * w_edge e else 0) := by
                  split_ifs; exact mul_nonneg (by positivity) (hw_nn e); exact le_rfl
                linarith only [hnn1, hnn2]
              · have hopen := hpos_open_of' τ₁ hgt_0 (le_trans hi.2.1 hi.2.2.1) (Or.inr (Or.inr (Or.inl ht_hi_eq)))
                have hneg_t : inner ℝ e.tau e₂ < 0 := by
                  have hne_t : inner ℝ e.tau e₂ ≠ 0 := by
                    have hfp := hfp_of_coord (edgePt e τ₁); rw [ht_hi_eq] at hfp
                    exact (generalPosLine_edge_transverse hf hgp_t_hi he (hfp.symm ▸ openSegment_subset_segment ℝ _ _ hopen)).1
                  by_contra hnn; push Not at hnn
                  have hpos : 0 < inner ℝ e.tau e₂ := lt_of_le_of_ne hnn (Ne.symm hne_t)
                  have hlt_s : inner ℝ (edgePt e τ₁ - o) e₁ < s_hi :=
                    lt_of_le_of_ne ((hrect_iff _).mp h1_mem).1.2 (fun h => hno_corner e he s_hi (Or.inr rfl) t_hi (Or.inr rfl)
                      (by rw [← h, ← ht_hi_eq, hfp_of_coord]; exact openSegment_subset_segment ℝ _ _ hopen))
                  have hgt_s : s_lo < inner ℝ (edgePt e τ₁ - o) e₁ :=
                    lt_of_le_of_ne ((hrect_iff _).mp h1_mem).1.1 (fun h => hno_corner e he s_lo (Or.inl rfl) t_hi (Or.inr rfl)
                      (by rw [h, ← ht_hi_eq, hfp_of_coord]; exact openSegment_subset_segment ℝ _ _ hopen))
                  set m := min τ₁ (min ((t_hi - t_lo) / inner ℝ e.tau e₂)
                    (min ((s_hi - inner ℝ (edgePt e τ₁ - o) e₁) / (|inner ℝ e.tau e₁| + 1))
                         ((inner ℝ (edgePt e τ₁ - o) e₁ - s_lo) / (|inner ℝ e.tau e₁| + 1))))
                  have hm_pos : 0 < m := lt_min hgt_0 (lt_min
                    (div_pos (by linarith only [ht_lo_mem.2, ht_hi_mem.1, hr]) hpos)
                    (lt_min (div_pos (by linarith only [hlt_s]) (by positivity))
                            (div_pos (by linarith only [hgt_s]) (by positivity))))
                  set ε := m / 2
                  have hε_pos : 0 < ε := div_pos hm_pos (by norm_num)
                  have hmem' : τ₁ - ε ∈ clipParamSet e R_rect := by
                    refine ⟨⟨?_, by linarith only [hi.2.1, hi.2.2.1, hε_pos]⟩, (hrect_iff _).mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
                    · have hε_half : ε ≤ τ₁ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
                      linarith only [hε_half, hgt_0]
                    · rw [hs_coord]; have hs1 := hs_coord τ₁
                      have hεs : ε ≤ (inner ℝ (edgePt e τ₁ - o) e₁ - s_lo) / (|inner ℝ e.tau e₁| + 1) :=
                        (div_le_self hm_pos.le (by norm_num)).trans
                          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
                      have hmul := (le_div_iff₀ (by positivity : (0:ℝ) < |inner ℝ e.tau e₁| + 1)).mp hεs
                      nlinarith only [hs1, hmul, le_abs_self (inner ℝ e.tau e₁), hε_pos]
                    · rw [hs_coord]; have hs1 := hs_coord τ₁
                      have hεs : ε ≤ (s_hi - inner ℝ (edgePt e τ₁ - o) e₁) / (|inner ℝ e.tau e₁| + 1) :=
                        (div_le_self hm_pos.le (by norm_num)).trans
                          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
                      have hmul := (le_div_iff₀ (by positivity : (0:ℝ) < |inner ℝ e.tau e₁| + 1)).mp hεs
                      nlinarith only [hs1, hmul, neg_abs_le (inner ℝ e.tau e₁), hε_pos]
                    · rw [ht_coord]; have ht1 := ht_coord τ₁
                      have hεt : ε ≤ (t_hi - t_lo) / inner ℝ e.tau e₂ :=
                        (div_le_self hm_pos.le (by norm_num)).trans ((min_le_right _ _).trans (min_le_left _ _))
                      have hmul := (le_div_iff₀ hpos).mp hεt
                      nlinarith only [ht1, ht_hi_eq, hmul]
                    · rw [ht_coord]; have ht1 := ht_coord τ₁
                      nlinarith only [ht1, ht_hi_eq, hε_pos, hpos]
                  linarith only [((hi.2.2.2 (τ₁ - ε)).mp hmem').1, hε_pos]
                have hct : e ∈ C_top := by
                  refine Finset.mem_filter.mpr ⟨he, inner ℝ (edgePt e τ₁ - o) e₁, ?_, ?_⟩
                  · have hfp := hfp_of_coord (edgePt e τ₁); rw [ht_hi_eq] at hfp; rwa [hfp]
                  · have hfp := hfp_of_coord (edgePt e τ₁); rw [ht_hi_eq] at hfp; rw [hfp]; exact hR_sub_int h1_mem
                have hnr : ¬ (e ∈ C_right ∧ inner ℝ e.tau e₁ < 0) := by
                  rintro ⟨hcr, hneg⟩
                  have ⟨htc, hopen_r⟩ := htCross_spec e hcr
                  obtain ⟨α, β, hα, hβ, hαβ, hxeq⟩ := hopen_r
                  have hpt_eq : edgePt e (β * e.ell) = framePt o e₁ e₂ s_hi (tCross e) := by
                    have hswap : framePt o e₂ e₁ (tCross e) s_hi = framePt o e₁ e₂ s_hi (tCross e) := by
                      unfold framePt; abel
                    rw [← hswap, ← hxeq]; unfold edgePt
                    rw [mul_smul, ← e.cPlus_sub_cMinus, show α = 1 - β by linarith only [hαβ],
                      sub_smul, one_smul, smul_sub]
                    abel
                  have hτ_mem : β * e.ell ∈ clipParamSet e R_rect :=
                    ⟨⟨(mul_pos hβ e.ell_pos).le, (by nlinarith [e.ell_pos, hα] : β * e.ell < e.ell).le⟩,
                      hpt_eq ▸ ⟨s_hi, tCross e, ⟨by linarith only [hs_lo_mem.2, hs_hi_mem.1, hr], le_rfl⟩, htc, rfl⟩⟩
                  have hle := ((hi.2.2.2 _).mp hτ_mem).1
                  have h1' := ht_coord τ₁
                  have h2' := ht_coord (β * e.ell)
                  rw [hpt_eq, hf.inner_framePt_sub_e₂] at h2'
                  have hs1 := hs_coord τ₁
                  have hs2 := hs_coord (β * e.ell)
                  rw [hpt_eq, hf.inner_framePt_sub_e₁] at hs2
                  have hτ₁_s_le : inner ℝ (edgePt e τ₁ - o) e₁ ≤ s_hi := ((hrect_iff _).mp h1_mem).1.2
                  rcases eq_or_lt_of_le htc.2 with heq_t | hlt_t
                  · exact hno_corner e he s_hi (Or.inr rfl) t_hi (Or.inr rfl)
                      ⟨α, β, hα.le, hβ.le, hαβ, by rw [hxeq, ← heq_t]; unfold framePt; abel⟩
                  · have hlt_τ : τ₁ < β * e.ell := lt_of_le_of_ne hle (fun heq => by
                      rw [heq] at h1' ht_hi_eq; linarith only [h1', h2', ht_hi_eq, hlt_t])
                    have hmul_pos : 0 < (β * e.ell - τ₁) * (-inner ℝ e.tau e₁) :=
                      mul_pos (sub_pos.mpr hlt_τ) (neg_pos.mpr hneg)
                    linarith only [hs1, hs2, hτ₁_s_le, hmul_pos]
                have hHb := hH_bounds (edgePt e τ₁) h1_mem
                have hab : -(20 * r * w_edge e) ≤ -(e.a * inner ℝ e.tau e₁ * H (edgePt e τ₁)) := by
                  have h1' : |e.a * inner ℝ e.tau e₁ * H (edgePt e τ₁)| ≤ 20 * r * w_edge e := by
                    rw [abs_mul, abs_mul, abs_of_pos e.a_pos, abs_of_nonneg hHb.1]
                    dsimp only [w_edge]
                    have hle := mul_le_mul_of_nonneg_left hHb.2 (mul_nonneg e.a_pos.le (abs_nonneg (inner ℝ e.tau e₁)))
                    linarith only [hle]
                  linarith only [(abs_le.mp h1').2]
                rw [ite_eq_right hnr, show (if e ∈ C_top ∧ inner ℝ e.tau e₂ < 0 then 20 * r * w_edge e else 0) =
                  20 * r * w_edge e from ite_eq_left ⟨hct, hneg_t⟩]
                have hnn : 0 ≤ (if e ∈ C_bot ∧ 0 < inner ℝ e.tau e₂ then 20 * r * w_edge e else 0) := by
                  split_ifs
                  · exact mul_nonneg (by positivity) (hw_nn e)
                  · exact le_rfl
                linarith only [hab, hnn]
              · have hopen := hpos_open_of' τ₁ hgt_0 (le_trans hi.2.1 hi.2.2.1) (Or.inr (Or.inr (Or.inr ht_lo_eq)))
                have hpos_t : 0 < inner ℝ e.tau e₂ := by
                  have hne_t : inner ℝ e.tau e₂ ≠ 0 := by
                    have hfp := hfp_of_coord (edgePt e τ₁); rw [ht_lo_eq] at hfp
                    exact (generalPosLine_edge_transverse hf hgp_t_lo he (hfp.symm ▸ openSegment_subset_segment ℝ _ _ hopen)).1
                  by_contra hnp; push Not at hnp
                  have hneg : inner ℝ e.tau e₂ < 0 := lt_of_le_of_ne hnp hne_t
                  have hlt_s : inner ℝ (edgePt e τ₁ - o) e₁ < s_hi :=
                    lt_of_le_of_ne ((hrect_iff _).mp h1_mem).1.2 (fun h => hno_corner e he s_hi (Or.inr rfl) t_lo (Or.inl rfl)
                      (by rw [← h, ← ht_lo_eq, hfp_of_coord]; exact openSegment_subset_segment ℝ _ _ hopen))
                  have hgt_s : s_lo < inner ℝ (edgePt e τ₁ - o) e₁ :=
                    lt_of_le_of_ne ((hrect_iff _).mp h1_mem).1.1 (fun h => hno_corner e he s_lo (Or.inl rfl) t_lo (Or.inl rfl)
                      (by rw [h, ← ht_lo_eq, hfp_of_coord]; exact openSegment_subset_segment ℝ _ _ hopen))
                  set m := min τ₁ (min ((t_hi - t_lo) / (-inner ℝ e.tau e₂))
                    (min ((s_hi - inner ℝ (edgePt e τ₁ - o) e₁) / (|inner ℝ e.tau e₁| + 1))
                         ((inner ℝ (edgePt e τ₁ - o) e₁ - s_lo) / (|inner ℝ e.tau e₁| + 1))))
                  have hm_pos : 0 < m := lt_min hgt_0 (lt_min
                    (div_pos (by linarith only [ht_lo_mem.2, ht_hi_mem.1, hr]) (by linarith only [hneg]))
                    (lt_min (div_pos (by linarith only [hlt_s]) (by positivity))
                            (div_pos (by linarith only [hgt_s]) (by positivity))))
                  set ε := m / 2
                  have hε_pos : 0 < ε := div_pos hm_pos (by norm_num)
                  have hmem' : τ₁ - ε ∈ clipParamSet e R_rect := by
                    refine ⟨⟨?_, by linarith only [hi.2.1, hi.2.2.1, hε_pos]⟩, (hrect_iff _).mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
                    · have hε_half : ε ≤ τ₁ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
                      linarith only [hε_half, hgt_0]
                    · rw [hs_coord]; have hs1 := hs_coord τ₁
                      have hεs : ε ≤ (inner ℝ (edgePt e τ₁ - o) e₁ - s_lo) / (|inner ℝ e.tau e₁| + 1) :=
                        (div_le_self hm_pos.le (by norm_num)).trans
                          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
                      have hmul := (le_div_iff₀ (by positivity : (0:ℝ) < |inner ℝ e.tau e₁| + 1)).mp hεs
                      nlinarith only [hs1, hmul, le_abs_self (inner ℝ e.tau e₁), hε_pos]
                    · rw [hs_coord]; have hs1 := hs_coord τ₁
                      have hεs : ε ≤ (s_hi - inner ℝ (edgePt e τ₁ - o) e₁) / (|inner ℝ e.tau e₁| + 1) :=
                        (div_le_self hm_pos.le (by norm_num)).trans
                          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
                      have hmul := (le_div_iff₀ (by positivity : (0:ℝ) < |inner ℝ e.tau e₁| + 1)).mp hεs
                      nlinarith only [hs1, hmul, neg_abs_le (inner ℝ e.tau e₁), hε_pos]
                    · rw [ht_coord]; have ht1 := ht_coord τ₁
                      nlinarith only [ht1, ht_lo_eq, hε_pos, hneg]
                    · rw [ht_coord]; have ht1 := ht_coord τ₁
                      have hεt : ε ≤ (t_hi - t_lo) / (-inner ℝ e.tau e₂) :=
                        (div_le_self hm_pos.le (by norm_num)).trans ((min_le_right _ _).trans (min_le_left _ _))
                      have hmul := (le_div_iff₀ (by linarith only [hneg] : (0:ℝ) < -inner ℝ e.tau e₂)).mp hεt
                      nlinarith only [ht1, ht_lo_eq, hmul]
                  linarith only [((hi.2.2.2 (τ₁ - ε)).mp hmem').1, hε_pos]
                have hcb : e ∈ C_bot := by
                  refine Finset.mem_filter.mpr ⟨he, inner ℝ (edgePt e τ₁ - o) e₁, ?_, ?_⟩
                  · have hfp := hfp_of_coord (edgePt e τ₁); rw [ht_lo_eq] at hfp; rwa [hfp]
                  · have hfp := hfp_of_coord (edgePt e τ₁); rw [ht_lo_eq] at hfp; rw [hfp]; exact hR_sub_int h1_mem
                have hnr : ¬ (e ∈ C_right ∧ inner ℝ e.tau e₁ < 0) := by
                  rintro ⟨hcr, hneg⟩
                  have ⟨htc, hopen_r⟩ := htCross_spec e hcr
                  have hopen_r' : framePt o e₁ e₂ s_hi (tCross e) ∈ e.voronoiOpenSeg := by
                    have : framePt o e₂ e₁ (tCross e) s_hi = framePt o e₁ e₂ s_hi (tCross e) := by unfold framePt; abel
                    exact this ▸ hopen_r
                  obtain ⟨α, β, hα, hβ, hαβ, hxeq⟩ := hopen_r
                  have hpt_eq : edgePt e (β * e.ell) = framePt o e₁ e₂ s_hi (tCross e) := by
                    have hswap : framePt o e₂ e₁ (tCross e) s_hi = framePt o e₁ e₂ s_hi (tCross e) := by unfold framePt; abel
                    rw [← hswap, ← hxeq]
                    unfold edgePt
                    have hc : e.cPlus = e.cMinus + e.ell • e.tau := by rw [← e.cPlus_sub_cMinus]; abel
                    rw [hc, show α = 1 - β by linarith only [hαβ], sub_smul, one_smul, smul_add, smul_smul]
                    abel
                  have hτ_mem : β * e.ell ∈ clipParamSet e R_rect :=
                    ⟨⟨(mul_pos hβ e.ell_pos).le, (by
                      have hβ1 : β < 1 := by linarith only [hα, hαβ]
                      have hmul := mul_lt_mul_of_pos_right hβ1 e.ell_pos
                      linarith only [hmul] : β * e.ell < e.ell).le⟩,
                      hpt_eq ▸ ⟨s_hi, tCross e, ⟨by linarith only [hs_lo_mem.2, hs_hi_mem.1, hr], le_rfl⟩, htc, rfl⟩⟩
                  have hle := ((hi.2.2.2 _).mp hτ_mem).1
                  have h1' := ht_coord τ₁
                  have h2' := ht_coord (β * e.ell)
                  rw [hpt_eq, hf.inner_framePt_sub_e₂] at h2'
                  have hs1 := hs_coord τ₁
                  have hs2 := hs_coord (β * e.ell)
                  rw [hpt_eq, hf.inner_framePt_sub_e₁] at hs2
                  have hτ₁_s_le : inner ℝ (edgePt e τ₁ - o) e₁ ≤ s_hi := ((hrect_iff _).mp h1_mem).1.2
                  rcases eq_or_lt_of_le htc.1 with heq_t | hlt_t
                  · exact hno_corner e he s_hi (Or.inr rfl) t_lo (Or.inl rfl)
                      (by rw [heq_t]; exact openSegment_subset_segment ℝ _ _ hopen_r')
                  · have hlt_τ : τ₁ < β * e.ell := lt_of_le_of_ne hle (fun heq => by
                      rw [heq] at h1' ht_lo_eq; linarith only [h1', h2', ht_lo_eq, hlt_t])
                    have hmul_pos : 0 < (β * e.ell - τ₁) * (-inner ℝ e.tau e₁) :=
                      mul_pos (sub_pos.mpr hlt_τ) (neg_pos.mpr hneg)
                    linarith only [hs1, hs2, hτ₁_s_le, hmul_pos]
                have hHb := hH_bounds (edgePt e τ₁) h1_mem
                have hab : -(20 * r * w_edge e) ≤ -(e.a * inner ℝ e.tau e₁ * H (edgePt e τ₁)) := by
                  have h1' : |e.a * inner ℝ e.tau e₁ * H (edgePt e τ₁)| ≤ 20 * r * w_edge e := by
                    rw [abs_mul, abs_mul, abs_of_pos e.a_pos, abs_of_nonneg hHb.1]
                    dsimp only [w_edge]
                    have hle := mul_le_mul_of_nonneg_left hHb.2 (mul_nonneg e.a_pos.le (abs_nonneg (inner ℝ e.tau e₁)))
                    linarith only [hle]
                  linarith only [(abs_le.mp h1').2]
                rw [ite_eq_right hnr, show (if e ∈ C_bot ∧ 0 < inner ℝ e.tau e₂ then 20 * r * w_edge e else 0) =
                  20 * r * w_edge e from ite_eq_left ⟨hcb, hpos_t⟩]
                have hnn : 0 ≤ (if e ∈ C_top ∧ inner ℝ e.tau e₂ < 0 then 20 * r * w_edge e else 0) := by
                  split_ifs
                  · exact mul_nonneg (by positivity) (hw_nn e)
                  · exact le_rfl
                linarith only [hab, hnn]
          have hadd_lr : (if e ∈ C_right then w_edge e * H_right e else 0) =
              (if e ∈ C_right ∧ 0 < inner ℝ e.tau e₁ then w_edge e * H_right e else 0) +
              (if e ∈ C_right ∧ inner ℝ e.tau e₁ < 0 then w_edge e * H_right e else 0) := by
            by_cases hcr : e ∈ C_right
            · have hne_s := (generalPosLine_edge_transverse hf.swap hgp_s_hi he
                (openSegment_subset_segment ℝ _ _ (htCross_spec e hcr).2)).1
              rcases lt_or_gt_of_ne hne_s with hneg | hpos
              · simp [hcr, hneg, not_lt.mpr hneg.le]
              · simp [hcr, hpos, not_lt.mpr hpos.le]
            · simp [hcr]
          have htb_top : (if e ∈ C_top ∧ 0 < inner ℝ e.tau e₂ then 20 * r * w_edge e else 0) +
              (if e ∈ C_top ∧ inner ℝ e.tau e₂ < 0 then 20 * r * w_edge e else 0) ≤
              (if e ∈ C_top then 20 * r * w_edge e else 0) := by
            by_cases hct : e ∈ C_top
            · by_cases hp : 0 < inner ℝ e.tau e₂
              · simp [hct, hp, not_lt.mpr hp.le]
              · by_cases hn : inner ℝ e.tau e₂ < 0
                · simp [hct, hp, hn]
                · simp [hct, hp, hn]; exact mul_nonneg (by positivity) (hw_nn e)
            · simp [hct]
          have htb_bot : (if e ∈ C_bot ∧ inner ℝ e.tau e₂ < 0 then 20 * r * w_edge e else 0) +
              (if e ∈ C_bot ∧ 0 < inner ℝ e.tau e₂ then 20 * r * w_edge e else 0) ≤
              (if e ∈ C_bot then 20 * r * w_edge e else 0) := by
            by_cases hcb : e ∈ C_bot
            · by_cases hp : 0 < inner ℝ e.tau e₂
              · simp [hcb, hp, not_lt.mpr hp.le]
              · by_cases hn : inner ℝ e.tau e₂ < 0
                · simp [hcb, hp, hn]
                · simp [hcb, hp, hn]; exact mul_nonneg (by positivity) (hw_nn e)
            · simp [hcb]
          linarith
        · have hnr : e ∉ C_right := by
            intro hcr
            have ⟨htc, hopen⟩ := htCross_spec e hcr
            obtain ⟨α, β, hα, hβ, hαβ, hxeq⟩ := hopen
            have hpt_eq : edgePt e (β * e.ell) = framePt o e₁ e₂ s_hi (tCross e) := by
              have hswap : framePt o e₂ e₁ (tCross e) s_hi = framePt o e₁ e₂ s_hi (tCross e) := by unfold framePt; abel
              rw [← hswap, ← hxeq]
              unfold edgePt
              have hc : e.cPlus = e.cMinus + e.ell • e.tau := by rw [← e.cPlus_sub_cMinus]; abel
              rw [hc, show α = 1 - β by linarith only [hαβ], sub_smul, one_smul, smul_add, smul_smul]
              abel
            exact hne ⟨β * e.ell, ⟨(mul_pos hβ e.ell_pos).le, (by
              have hβ1 : β < 1 := by linarith only [hα, hαβ]
              have hmul := mul_lt_mul_of_pos_right hβ1 e.ell_pos
              linarith only [hmul] : β * e.ell < e.ell).le⟩,
              hpt_eq ▸ ⟨s_hi, tCross e, ⟨by linarith only [hs_lo_mem.2, hs_hi_mem.1, hr], le_rfl⟩, htc, rfl⟩⟩
          simp only [ite_eq_right hnr, hne, false_and, ↓reduceIte, add_zero, sub_zero]
          have h1 : 0 ≤ (if e ∈ C_top then 20 * r * w_edge e else 0) := by
            split_ifs
            · exact mul_nonneg (by positivity) (hw_nn e)
            · exact le_rfl
          have h2 : 0 ≤ (if e ∈ C_bot then 20 * r * w_edge e else 0) := by
            split_ifs
            · exact mul_nonneg (by positivity) (hw_nn e)
            · exact le_rfl
          linarith only [h1, h2]
      have hsum_pw := Finset.sum_le_sum hpw
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← hsum_split, hvert_zero, sub_zero] at hsum_pw
      have hright_eq : ∑ e ∈ E, right_part e = ∑ e ∈ C_right, w_edge e * H_right e := by
        dsimp only [right_part]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (fun e he =>
            ((mem_crossingEdges p hlf hcov z 30 (by norm_num) o e₂ e₁ t_lo t_hi s_hi).mp he).1)]
      have htb_eq : ∑ e ∈ E, tb_part e = (20 * r) * (∑ e ∈ C_top, w_edge e + ∑ e ∈ C_bot, w_edge e) := by
        dsimp only [tb_part]
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
          Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
          ← Finset.mul_sum, ← Finset.mul_sum, mul_add]
      linarith
    have htb_bd : (20 * r) * (∑ e ∈ C_top, w_edge e + ∑ e ∈ C_bot, w_edge e) ≤ 40 * δ := by
      have hadd : ∑ e ∈ C_top, w_edge e + ∑ e ∈ C_bot, w_edge e ≤ 2 * (δ / r) := by
        linarith [htop_le, hbot_le]
      calc (20 * r) * (∑ e ∈ C_top, w_edge e + ∑ e ∈ C_bot, w_edge e)
          ≤ (20 * r) * (2 * (δ / r)) := mul_le_mul_of_nonneg_left hadd (by positivity)
        _ = 40 * δ := by field_simp; ring
    linarith
  -- Step 6: Extract a crossing `e ∈ C_right` with `H_right e < r / 5`.
  obtain ⟨e_R, he_R, hH_lt⟩ := exists_lt_fifth_of_weighted_sum C_right w_edge H_right hδ_nn hr
    (fun e _ => hw_nn e)
    (lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith only [hδ_nn]) hr.le) hright_lb)
    hright_flux
  have htR_Icc := (htCross_spec e_R he_R).1
  have htR_Ioo : tCross e_R ∈ Set.Ioo t_lo t_hi :=
    ⟨lt_of_le_of_ne htR_Icc.1 (fun heq => hno_corner e_R ((mem_crossingEdges p hlf hcov z 30 (by norm_num) o e₂ e₁ t_lo t_hi s_hi).mp he_R).1
      s_hi (Or.inr rfl) t_lo (Or.inl rfl)
      (by rw [show framePt o e₁ e₂ s_hi t_lo = framePt o e₂ e₁ (tCross e_R) s_hi by rw [← heq]; unfold framePt; abel]
          exact openSegment_subset_segment ℝ _ _ (htCross_spec e_R he_R).2)),
     lt_of_le_of_ne htR_Icc.2 (fun heq => hno_corner e_R ((mem_crossingEdges p hlf hcov z 30 (by norm_num) o e₂ e₁ t_lo t_hi s_hi).mp he_R).1
      s_hi (Or.inr rfl) t_hi (Or.inr rfl)
      (by rw [show framePt o e₁ e₂ s_hi t_hi = framePt o e₂ e₁ (tCross e_R) s_hi by rw [heq]; unfold framePt; abel]
          exact openSegment_subset_segment ℝ _ _ (htCross_spec e_R he_R).2))⟩
  refine ⟨s_lo, hs_lo_mem, s_hi, hs_hi_mem, t_lo, ht_lo_mem, t_hi, ht_hi_mem, tCross e_R, htR_Ioo, ?_⟩
  dsimp only [H_right, H] at hH_lt
  rw [real_inner_comm (framePt o e₁ e₂ s_hi (tCross e_R) - o) e₁, hf.inner_framePt_sub_e₁,
      real_inner_comm (framePt o e₁ e₂ s_hi (tCross e_R) - o) e₂, hf.inner_framePt_sub_e₂] at hH_lt
  linarith


/-- from raw covering assumptions `(hlf, hcov)` and safety `hLip` on `8I = rotSquare o e₁Rot e₂Rot (8 * r)`,
either the `e₁Rot`-span or the `e₂Rot`-span of sites nearest to points of `I = rotSquare o e₁Rot e₂Rot r`
is at most `350 * δ / r`. -/
theorem local_span_bound_350_u {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {o z : Plane} (u : Plane → ℝ) (hu_edge : EdgeLip1 p u) {r : ℝ} (hr : 0 < r)
    (hK_sub : rotSquare o e₁Rot e₂Rot (8 * r) ⊆ Metric.closedBall z 30)
    (hLip : LipschitzOnWith 1 (u) (rotSquare o e₁Rot e₂Rot (8 * r))) :
    let δ := ∑ e ∈ ballEdges p hlf hcov z 30 (by norm_num),
      clipD (u) e (rotSquare o e₁Rot e₂Rot (8 * r))
    (∀ x₁ ∈ rotSquare o e₁Rot e₂Rot r, ∀ x₂ ∈ rotSquare o e₁Rot e₂Rot r,
      ∀ q₁ ∈ nearestSites p hlf hcov x₁, ∀ q₂ ∈ nearestSites p hlf hcov x₂,
        |inner ℝ (q₂ - q₁) e₁Rot| ≤ 350 * δ / r) ∨
    (∀ x₁ ∈ rotSquare o e₁Rot e₂Rot r, ∀ x₂ ∈ rotSquare o e₁Rot e₂Rot r,
      ∀ q₁ ∈ nearestSites p hlf hcov x₁, ∀ q₂ ∈ nearestSites p hlf hcov x₂,
        |inner ℝ (q₂ - q₁) e₂Rot| ≤ 350 * δ / r) := by
  intro δ
  by_contra hboth
  push Not at hboth
  obtain ⟨⟨x₁, hx₁, x₂, hx₂, q₁, hq₁, q₂, hq₂, hWs⟩,
          ⟨y₁, hy₁, y₂, hy₂, r₁, hr₁, r₂, hr₂, hWt⟩⟩ := hboth
  have hWs' : ∃ a ∈ rotSquare o e₂Rot e₁Rot r, ∃ b ∈ rotSquare o e₂Rot e₁Rot r,
      ∃ qa ∈ nearestSites p hlf hcov a, ∃ qb ∈ nearestSites p hlf hcov b,
        350 * δ / r < inner ℝ (qb - qa) e₁Rot := by
    rw [rotSquare_swap]
    rcases le_total (inner ℝ (q₂ - q₁) e₁Rot) 0 with hle | hge
    · refine ⟨x₂, hx₂, x₁, hx₁, q₂, hq₂, q₁, hq₁, ?_⟩
      rw [abs_of_nonpos hle] at hWs
      have : inner ℝ (q₁ - q₂) e₁Rot = -inner ℝ (q₂ - q₁) e₁Rot := by
        rw [show q₁ - q₂ = -(q₂ - q₁) by abel, inner_neg_left]
      linarith
    · refine ⟨x₁, hx₁, x₂, hx₂, q₁, hq₁, q₂, hq₂, ?_⟩
      rwa [abs_of_nonneg hge] at hWs
  have hWt' : ∃ a ∈ rotSquare o e₁Rot e₂Rot r, ∃ b ∈ rotSquare o e₁Rot e₂Rot r,
      ∃ qa ∈ nearestSites p hlf hcov a, ∃ qb ∈ nearestSites p hlf hcov b,
        350 * δ / r < inner ℝ (qb - qa) e₂Rot := by
    rcases le_total (inner ℝ (r₂ - r₁) e₂Rot) 0 with hle | hge
    · refine ⟨y₂, hy₂, y₁, hy₁, r₂, hr₂, r₁, hr₁, ?_⟩
      rw [abs_of_nonpos hle] at hWt
      have : inner ℝ (r₁ - r₂) e₂Rot = -inner ℝ (r₂ - r₁) e₂Rot := by
        rw [show r₁ - r₂ = -(r₂ - r₁) by abel, inner_neg_left]
      linarith
    · refine ⟨y₁, hy₁, y₂, hy₂, r₁, hr₁, r₂, hr₂, ?_⟩
      rwa [abs_of_nonneg hge] at hWt
  have h_cross_swap : ∀ e : VoronoiEdge (sites p),
      |inner ℝ e.tau e₂Rot * inner ℝ e.tau e₁Rot| ≤ 2 * theta e := fun e => by
    rw [mul_comm]; exact edge_cross_le_two_theta e
  obtain ⟨s_lo, hs_lo, s_hi, hs_hi, t_lo, ht_lo, t_hi, ht_hi, t_R, ht_R, hH1⟩ :=
    exists_right_crossing_H_lt_u p hlf hcov u hu_edge hr isOrthoFrame_rot edge_diag_e₁_le edge_cross_le_two_theta
      hK_sub hLip hWt'
  obtain ⟨t_lo', ht_lo', t_hi', ht_hi', s_lo', hs_lo', s_hi', hs_hi', s_T, hs_T, hH2⟩ :=
    exists_right_crossing_H_lt_u p hlf hcov u hu_edge hr isOrthoFrame_rot.swap edge_diag_e₂_le h_cross_swap
      (by rwa [rotSquare_swap]) (by rwa [rotSquare_swap]) (by simpa only [rotSquare_swap] using hWs')
  -- `(+1, -1)` Lipschitz contradiction at `P = (s_T, t_R)`:
  have hsT_abs : |s_T| ≤ 8 * r := abs_le.mpr ⟨by linarith [hs_lo'.1, hs_T.1], by linarith [hs_hi'.2, hs_T.2]⟩
  have htR_abs : |t_R| ≤ 8 * r := abs_le.mpr ⟨by linarith [ht_lo.1, ht_R.1], by linarith [ht_hi.2, ht_R.2]⟩
  have hsT_p_abs : |s_T + r| ≤ 8 * r := abs_le.mpr ⟨by linarith [hs_lo'.1, hs_T.1], by linarith [hs_hi'.2, hs_T.2]⟩
  have htR_m_abs : |t_R - r| ≤ 8 * r := abs_le.mpr ⟨by linarith [ht_lo.1, ht_R.1], by linarith [ht_hi.2, ht_R.2]⟩
  have hinc_s : 4 * r / 5 < u (framePt o e₁Rot e₂Rot (s_T + r) t_R) - u (framePt o e₁Rot e₂Rot s_T t_R) := by
    have h1 := hLip.dist_le_mul (framePt o e₁Rot e₂Rot s_T t_R) ⟨s_T, t_R, hsT_abs, htR_abs, rfl⟩
      (framePt o e₁Rot e₂Rot s_lo t_R) ⟨s_lo, t_R, abs_le.mpr ⟨by linarith [hs_lo.1], by linarith [hs_lo.2]⟩, htR_abs, rfl⟩
    have h2 := hLip.dist_le_mul (framePt o e₁Rot e₂Rot s_hi t_R) ⟨s_hi, t_R, abs_le.mpr ⟨by linarith [hs_hi.1], by linarith [hs_hi.2]⟩, htR_abs, rfl⟩
      (framePt o e₁Rot e₂Rot (s_T + r) t_R) ⟨s_T + r, t_R, hsT_p_abs, htR_abs, rfl⟩
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at h1 h2
    have hd1 : dist (framePt o e₁Rot e₂Rot s_T t_R) (framePt o e₁Rot e₂Rot s_lo t_R) = s_T - s_lo := by
      have hsq := isOrthoFrame_rot.dist_sq_eq o s_T t_R s_lo t_R
      rw [sub_self, zero_pow two_ne_zero, add_zero] at hsq
      nlinarith [dist_nonneg (x := framePt o e₁Rot e₂Rot s_T t_R) (y := framePt o e₁Rot e₂Rot s_lo t_R), hs_lo.2, hs_lo'.1, hs_T.1]
    have hd2 : dist (framePt o e₁Rot e₂Rot s_hi t_R) (framePt o e₁Rot e₂Rot (s_T + r) t_R) = s_hi - (s_T + r) := by
      have hsq := isOrthoFrame_rot.dist_sq_eq o s_hi t_R (s_T + r) t_R
      rw [sub_self, zero_pow two_ne_zero, add_zero] at hsq
      nlinarith [dist_nonneg (x := framePt o e₁Rot e₂Rot s_hi t_R) (y := framePt o e₁Rot e₂Rot (s_T + r) t_R), hs_hi.1, hs_hi'.2, hs_T.2]
    rw [hd1] at h1; rw [hd2] at h2
    linarith [(abs_le.mp h1).2, (abs_le.mp h2).2]
  have hinc_t : 4 * r / 5 < u (framePt o e₁Rot e₂Rot s_T t_R) - u (framePt o e₁Rot e₂Rot s_T (t_R - r)) := by
    have hsw : ∀ s t, framePt o e₂Rot e₁Rot t s = framePt o e₁Rot e₂Rot s t := fun s t => by unfold framePt; abel
    rw [hsw, hsw] at hH2
    have h1 := hLip.dist_le_mul (framePt o e₁Rot e₂Rot s_T (t_R - r)) ⟨s_T, t_R - r, hsT_abs, htR_m_abs, rfl⟩
      (framePt o e₁Rot e₂Rot s_T t_lo') ⟨s_T, t_lo', hsT_abs, abs_le.mpr ⟨by linarith [ht_lo'.1], by linarith [ht_lo'.2]⟩, rfl⟩
    have h2 := hLip.dist_le_mul (framePt o e₁Rot e₂Rot s_T t_hi') ⟨s_T, t_hi', hsT_abs, abs_le.mpr ⟨by linarith [ht_hi'.1], by linarith [ht_hi'.2]⟩, rfl⟩
      (framePt o e₁Rot e₂Rot s_T t_R) ⟨s_T, t_R, hsT_abs, htR_abs, rfl⟩
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at h1 h2
    have hd1 : dist (framePt o e₁Rot e₂Rot s_T (t_R - r)) (framePt o e₁Rot e₂Rot s_T t_lo') = (t_R - r) - t_lo' := by
      have hsq := isOrthoFrame_rot.dist_sq_eq o s_T (t_R - r) s_T t_lo'
      rw [sub_self, zero_pow two_ne_zero, zero_add] at hsq
      nlinarith [dist_nonneg (x := framePt o e₁Rot e₂Rot s_T (t_R - r)) (y := framePt o e₁Rot e₂Rot s_T t_lo'), ht_lo'.2, ht_lo.1, ht_R.1]
    have hd2 : dist (framePt o e₁Rot e₂Rot s_T t_hi') (framePt o e₁Rot e₂Rot s_T t_R) = t_hi' - t_R := by
      have hsq := isOrthoFrame_rot.dist_sq_eq o s_T t_hi' s_T t_R
      rw [sub_self, zero_pow two_ne_zero, zero_add] at hsq
      nlinarith [dist_nonneg (x := framePt o e₁Rot e₂Rot s_T t_hi') (y := framePt o e₁Rot e₂Rot s_T t_R), ht_hi'.1, ht_hi.2, ht_R.2]
    rw [hd1] at h1; rw [hd2] at h2
    linarith [(abs_le.mp h1).2, (abs_le.mp h2).2]
  have hdiag := hLip.dist_le_mul (framePt o e₁Rot e₂Rot (s_T + r) t_R) ⟨s_T + r, t_R, hsT_p_abs, htR_abs, rfl⟩
    (framePt o e₁Rot e₂Rot s_T (t_R - r)) ⟨s_T, t_R - r, hsT_abs, htR_m_abs, rfl⟩
  rw [NNReal.coe_one, one_mul, Real.dist_eq] at hdiag
  have hdist_sq : dist (framePt o e₁Rot e₂Rot (s_T + r) t_R) (framePt o e₁Rot e₂Rot s_T (t_R - r)) ^ 2 =
      2 * r ^ 2 := by
    have hsq := isOrthoFrame_rot.dist_sq_eq o (s_T + r) t_R s_T (t_R - r)
    linarith
  have hsum_gt : 8 * r / 5 <
      u (framePt o e₁Rot e₂Rot (s_T + r) t_R) - u (framePt o e₁Rot e₂Rot s_T (t_R - r)) := by
    linarith
  have hle_d : 8 * r / 5 <
      dist (framePt o e₁Rot e₂Rot (s_T + r) t_R) (framePt o e₁Rot e₂Rot s_T (t_R - r)) :=
    lt_of_lt_of_le hsum_gt (le_trans (le_abs_self _) hdiag)
  nlinarith [hr]

/-! ### Section 5: Local Rectangle Span Bound (6) & Local Area Bound (1050) -/

/-- Dual polygon of any real vertex `c ∈ I = rotSquare o e₁ e₂ r` is contained in the `8r`-square. -/

theorem local_dual_area_bound_eq6_u {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {β : ℝ} (u : Plane → ℝ) (hu_edge : EdgeLip1 p u) (hu_safe : SafeSquareLip1 p β u) {o z : Plane}
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 100) (hβr : β ≤ r)
    (hK_sub : rotSquare o e₁Rot e₂Rot (8 * r) ⊆ Metric.closedBall z 30)
    (V : Finset Plane)
    (hV_mem : ∀ c ∈ V, c ∈ rotSquare o e₁Rot e₂Rot r)
    (hsafe : ∃ c ∈ V, IsRealVertex p hlf hcov c ∧ 20 * r < 1 - nearestDist p hlf hcov c) :
    ∑ c ∈ V, (volume (interior (realDualPolygon p hlf hcov c))).toReal ≤
      1050 * (∑ e ∈ ballEdges p hlf hcov z 30 (by norm_num),
        clipD (u) e (rotSquare o e₁Rot e₂Rot (8 * r))) / r := by
  classical
  set K := rotSquare o e₁Rot e₂Rot (8 * r)
  set δ := ∑ e ∈ ballEdges p hlf hcov z 30 (by norm_num), clipD (u) e K
  have hKc : IsClosed K := isClosed_rotSquare norm_e₁Rot norm_e₂Rot inner_e₁Rot_e₂Rot (8 * r)
  have hKcv : Convex ℝ K := convex_rotSquare o e₁Rot e₂Rot (8 * r)
  have hδ : 0 ≤ δ := Finset.sum_nonneg fun e _ => by
    dsimp only [clipD]
    split_ifs with hne
    · have hi := clipParamSet_eq_Icc e hKc hKcv hne
      exact segD_nonneg_u hlf hcov u hu_edge e hi.1 hi.2.2.1
    · exact le_rfl
  obtain ⟨cs, hcs_V, hcs_vert, hcs_safe⟩ := hsafe
  have hLip : LipschitzOnWith 1 (u) K :=
    u_lipschitzOn_rotSquare_eight p hlf hcov u hu_safe hr hβr (hV_mem cs hcs_V) hcs_vert hcs_safe
  have hspan := local_span_bound_350_u p hlf hcov u hu_edge hr hK_sub hLip
  by_cases hV : V = ∅
  · subst hV; simp; positivity
  let Q : Finset Plane := V.biUnion fun c => nearestSites p hlf hcov c
  have hQ_ne : Q.Nonempty := by
    obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr hV
    obtain ⟨q, hq⟩ := nearestSites_nonempty p hlf hcov c
    exact ⟨q, Finset.mem_biUnion.mpr ⟨c, hc, hq⟩⟩
  let fs : Plane → ℝ := fun q => inner ℝ (q - o) e₁Rot
  let ft : Plane → ℝ := fun q => inner ℝ (q - o) e₂Rot
  let sMin : ℝ := Q.inf' hQ_ne fs
  let sMax : ℝ := Q.sup' hQ_ne fs
  let tMin : ℝ := Q.inf' hQ_ne ft
  let tMax : ℝ := Q.sup' hQ_ne ft
  have hs_mem : ∀ c ∈ V, ∀ q ∈ nearestSites p hlf hcov c,
      inner ℝ (q - o) e₁Rot ∈ Set.Icc sMin sMax := fun c hc q hq =>
    ⟨Finset.inf'_le fs (Finset.mem_biUnion.mpr ⟨c, hc, hq⟩),
     Finset.le_sup' fs (Finset.mem_biUnion.mpr ⟨c, hc, hq⟩)⟩
  have ht_mem : ∀ c ∈ V, ∀ q ∈ nearestSites p hlf hcov c,
      inner ℝ (q - o) e₂Rot ∈ Set.Icc tMin tMax := fun c hc q hq =>
    ⟨Finset.inf'_le ft (Finset.mem_biUnion.mpr ⟨c, hc, hq⟩),
     Finset.le_sup' ft (Finset.mem_biUnion.mpr ⟨c, hc, hq⟩)⟩
  have hs_diff_nn : 0 ≤ sMax - sMin := by
    obtain ⟨q, hq⟩ := hQ_ne
    exact sub_nonneg.mpr ((Finset.inf'_le fs hq).trans (Finset.le_sup' fs hq))
  have ht_diff_nn : 0 ≤ tMax - tMin := by
    obtain ⟨q, hq⟩ := hQ_ne
    exact sub_nonneg.mpr ((Finset.inf'_le ft hq).trans (Finset.le_sup' ft hq))
  have hQ_info : ∀ q ∈ Q, ∃ x ∈ rotSquare o e₁Rot e₂Rot r, q ∈ nearestSites p hlf hcov x := by
    intro q hq
    obtain ⟨c, hc, hqc⟩ := Finset.mem_biUnion.mp hq
    exact ⟨c, hV_mem c hc, hqc⟩
  obtain ⟨qs₁, hqs₁, hqs₁_eq⟩ := Finset.exists_mem_eq_inf' hQ_ne fs
  obtain ⟨qs₂, hqs₂, hqs₂_eq⟩ := Finset.exists_mem_eq_sup' hQ_ne fs
  obtain ⟨qt₁, hqt₁, hqt₁_eq⟩ := Finset.exists_mem_eq_inf' hQ_ne ft
  obtain ⟨qt₂, hqt₂, hqt₂_eq⟩ := Finset.exists_mem_eq_sup' hQ_ne ft
  obtain ⟨xs₁, hxs₁, hq_xs₁⟩ := hQ_info qs₁ hqs₁
  obtain ⟨xs₂, hxs₂, hq_xs₂⟩ := hQ_info qs₂ hqs₂
  obtain ⟨xt₁, hxt₁, hq_xt₁⟩ := hQ_info qt₁ hqt₁
  obtain ⟨xt₂, hxt₂, hq_xt₂⟩ := hQ_info qt₂ hqt₂
  have hbox_area : (sMax - sMin) * (tMax - tMin) ≤ 1050 * δ / r := by
    have hs3 : sMax - sMin ≤ 3 := by
      have h := (nearestSite_coord_diff_le_three p hlf hcov isOrthoFrame_rot hr hr1
        hxs₁ hxs₂ hq_xs₁ hq_xs₂).1
      have heq : inner ℝ (qs₂ - qs₁) e₁Rot = sMax - sMin := by
        simp only [sMax, sMin, hqs₂_eq, hqs₁_eq, fs, ← inner_sub_left, sub_sub_sub_cancel_right]
      rw [heq, abs_of_nonneg hs_diff_nn] at h; exact h
    have ht3 : tMax - tMin ≤ 3 := by
      have h := (nearestSite_coord_diff_le_three p hlf hcov isOrthoFrame_rot hr hr1
        hxt₁ hxt₂ hq_xt₁ hq_xt₂).2
      have heq : inner ℝ (qt₂ - qt₁) e₂Rot = tMax - tMin := by
        simp only [tMax, tMin, hqt₂_eq, hqt₁_eq, ft, ← inner_sub_left, sub_sub_sub_cancel_right]
      rw [heq, abs_of_nonneg ht_diff_nn] at h; exact h
    rcases hspan with hs_bd | ht_bd
    · have h := hs_bd xs₁ hxs₁ xs₂ hxs₂ qs₁ hq_xs₁ qs₂ hq_xs₂
      have heq : inner ℝ (qs₂ - qs₁) e₁Rot = sMax - sMin := by
        simp only [sMax, sMin, hqs₂_eq, hqs₁_eq, fs, ← inner_sub_left, sub_sub_sub_cancel_right]
      rw [heq, abs_of_nonneg hs_diff_nn] at h
      calc (sMax - sMin) * (tMax - tMin)
          ≤ (350 * δ / r) * 3 := mul_le_mul h ht3 ht_diff_nn (by positivity)
        _ = 1050 * δ / r := by ring
    · have h := ht_bd xt₁ hxt₁ xt₂ hxt₂ qt₁ hq_xt₁ qt₂ hq_xt₂
      have heq : inner ℝ (qt₂ - qt₁) e₂Rot = tMax - tMin := by
        simp only [tMax, tMin, hqt₂_eq, hqt₁_eq, ft, ← inner_sub_left, sub_sub_sub_cancel_right]
      rw [heq, abs_of_nonneg ht_diff_nn] at h
      calc (sMax - sMin) * (tMax - tMin)
          ≤ 3 * (350 * δ / r) := mul_le_mul hs3 h (by positivity) (by positivity)
        _ = 1050 * δ / r := by ring
  let box := frameRect o e₁Rot e₂Rot sMin sMax tMin tMax
  have hvol_box : volume box ≤ ENNReal.ofReal (1050 * δ / r) :=
    (volume_frameRect_le isOrthoFrame_rot (sub_nonneg.mp hs_diff_nn) (sub_nonneg.mp ht_diff_nn)).trans
      (ENNReal.ofReal_le_ofReal hbox_area)
  have hdisj : (V : Set Plane).PairwiseDisjoint (fun c => interior (realDualPolygon p hlf hcov c)) :=
    fun c₁ _ c₂ _ hne => DualCellArea.dualPolygon_interior_disjoint p hlf hcov hne
  have hsum_enn : ∑ c ∈ V, volume (interior (realDualPolygon p hlf hcov c)) ≤
      ENNReal.ofReal (1050 * δ / r) := by
    rw [← MeasureTheory.measure_biUnion_finset hdisj (fun _ _ => isOpen_interior.measurableSet)]
    refine (measure_mono ?_).trans hvol_box
    intro z hz
    obtain ⟨c, hc, hzc⟩ := Set.mem_iUnion₂.mp hz
    exact dualPolygon_subset_frameBox p hlf hcov isOrthoFrame_rot
      (hs_mem c hc) (ht_mem c hc) (interior_subset hzc)
  have hfin : ∀ c ∈ V, volume (interior (realDualPolygon p hlf hcov c)) ≠ ⊤ := by
    intro c hc
    have hsub : interior (realDualPolygon p hlf hcov c) ⊆ box :=
      fun z hz => dualPolygon_subset_frameBox p hlf hcov isOrthoFrame_rot
        (hs_mem c hc) (ht_mem c hc) (interior_subset hz)
    exact ne_top_of_le_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol_box)
      (measure_mono hsub)
  rw [← ENNReal.toReal_sum hfin]
  calc (∑ c ∈ V, volume (interior (realDualPolygon p hlf hcov c))).toReal
      ≤ (ENNReal.ofReal (1050 * δ / r)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_enn
    _ = 1050 * δ / r := ENNReal.toReal_ofReal (by positivity)

/-! ### Section 6: Global Unconditional Weighted Area Bound — Real (4) -/


theorem real_weighted_area_bound_eq4_beta {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {β : ℝ} (hβ_nn : 0 ≤ β) (u : Plane → ℝ) (hu_edge : EdgeLip1 p u) (hu_safe : SafeSquareLip1 p β u) (z : Plane) :
    let C_L : ℝ := Real.sqrt 25344 + Real.sqrt 8448
    let C : ℝ := max 2560 (1050 * 81 * C_L)
    let C₄ : ℝ := max (2 * C) 6400
    ∑ c ∈ realVerticesInBall p hlf hcov z 3 (by norm_num),
      (volume (interior (realDualPolygon p hlf hcov c))).toReal * (1 - nearestDist p hlf hcov c ^ 2) ≤
      C₄ * ((macroD' p hlf hcov u z) ^ (1 / 4 : ℝ) + β) := by
  classical
  intro C_L C C₄
  let V := realVerticesInBall p hlf hcov z 3 (by norm_num)
  set D := macroD' p hlf hcov (u) z
  set L := ∑ c ∈ V, (volume (interior (realDualPolygon p hlf hcov c))).toReal *
    (1 - nearestDist p hlf hcov c ^ 2)
  have hD_nn : 0 ≤ D := macroD'_nonneg_u p hlf hcov u hu_edge z
  have hC_nn : 0 ≤ C := le_trans (by norm_num) (le_max_left _ _)
  have harea_tot : ∑ c ∈ V, (volume (interior (realDualPolygon p hlf hcov c))).toReal ≤ 64 :=
    sum_realDualPolygon_interior_area_le_64 p hlf hcov z
  have htriv : L ≤ 64 := by
    calc L
        ≤ ∑ c ∈ V, (volume (interior (realDualPolygon p hlf hcov c))).toReal * 1 :=
          Finset.sum_le_sum fun c _ =>
            mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (nearestDist p hlf hcov c)])
              ENNReal.toReal_nonneg
      _ = ∑ c ∈ V, (volume (interior (realDualPolygon p hlf hcov c))).toReal := by simp
      _ ≤ 64 := harea_tot
  have hscale : ∀ r : ℝ, 0 < r → r ≤ 1 / 100 → β ≤ r → L ≤ C * (r + Real.sqrt D / r) := by
    intro r hr hr1 hβr
    let cellOf : Plane → ℤ × ℤ := fun c =>
      (⌊(inner ℝ (c - z) e₁Rot) / (2 * r) + 1 / 2⌋,
       ⌊(inner ℝ (c - z) e₂Rot) / (2 * r) + 1 / 2⌋)
    have hmem_cell : ∀ c : Plane, c ∈ rotSquare (gridCenter z e₁Rot e₂Rot r (cellOf c)) e₁Rot e₂Rot r := by
      intro c
      set s := inner ℝ (c - z) e₁Rot
      set t := inner ℝ (c - z) e₂Rot
      set m : ℤ := ⌊s / (2 * r) + 1 / 2⌋
      set n : ℤ := ⌊t / (2 * r) + 1 / 2⌋
      have hm_le : (m : ℝ) ≤ s / (2 * r) + 1 / 2 := Int.floor_le _
      have hm_gt : s / (2 * r) + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one _
      have hn_le : (n : ℝ) ≤ t / (2 * r) + 1 / 2 := Int.floor_le _
      have hn_gt : t / (2 * r) + 1 / 2 < (n : ℝ) + 1 := Int.lt_floor_add_one _
      have hds : |s - 2 * r * (m : ℝ)| ≤ r := by
        have hpos : 0 < 2 * r := by positivity
        have h1 : 2 * r * (m : ℝ) ≤ s + r := by
          have := mul_le_mul_of_nonneg_left hm_le hpos.le
          have : 2 * r * (s / (2 * r) + 1 / 2) = s + r := by field_simp
          linarith
        have h2 : s + r < 2 * r * (m : ℝ) + 2 * r := by
          have := mul_lt_mul_of_pos_left hm_gt hpos
          have : 2 * r * (s / (2 * r) + 1 / 2) = s + r := by field_simp
          linarith
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hdt : |t - 2 * r * (n : ℝ)| ≤ r := by
        have hpos : 0 < 2 * r := by positivity
        have h1 : 2 * r * (n : ℝ) ≤ t + r := by
          have := mul_le_mul_of_nonneg_left hn_le hpos.le
          have : 2 * r * (t / (2 * r) + 1 / 2) = t + r := by field_simp
          linarith
        have h2 : t + r < 2 * r * (n : ℝ) + 2 * r := by
          have := mul_lt_mul_of_pos_left hn_gt hpos
          have : 2 * r * (t / (2 * r) + 1 / 2) = t + r := by field_simp
          linarith
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      refine ⟨s - 2 * r * (m : ℝ), t - 2 * r * (n : ℝ), hds, hdt, ?_⟩
      have hsub_eq : c - z = s • e₁Rot + t • e₂Rot := by
        have hrot : e₂Rot = rot90 e₁Rot ∨ e₂Rot = -rot90 e₁Rot := by
          have hd := eq_smul_rot90_of_inner_eq_zero norm_e₁Rot inner_e₁Rot_e₂Rot
          set k := inner ℝ (rot90 e₁Rot) e₂Rot
          have hnorm : |k| = 1 := by
            have := congrArg norm hd
            rw [norm_e₂Rot, norm_smul, Real.norm_eq_abs, norm_rot90, norm_e₁Rot, mul_one] at this
            exact this.symm
          rcases eq_or_eq_neg_of_abs_eq hnorm with hk1 | hk1
          · left; rw [hd, hk1, one_smul]
          · right; rw [hd, hk1, neg_one_smul]
        have hd := plane_orthonormal_decomp norm_e₁Rot (c - z)
        simp only [s, t]
        rw [real_inner_comm e₁Rot (c - z), real_inner_comm e₂Rot (c - z)]
        rcases hrot with h | h
        · simpa only [h] using hd
        · simpa only [h, inner_neg_left, neg_smul, smul_neg, neg_neg] using hd
      dsimp only [cellOf, gridCenter, framePt]
      simp only [sub_smul]
      calc c = z + (c - z) := by abel
        _ = z + (s • e₁Rot + t • e₂Rot) := by rw [hsub_eq]
        _ = z + (2 * r * (m : ℝ)) • e₁Rot + (2 * r * (n : ℝ)) • e₂Rot +
              (s • e₁Rot - (2 * r * (m : ℝ)) • e₁Rot) +
              (t • e₂Rot - (2 * r * (n : ℝ)) • e₂Rot) := by abel
    let V_bad := V.filter (fun c => 1 - nearestDist p hlf hcov c ≤ 20 * r)
    let V_good := V.filter (fun c => ¬ (1 - nearestDist p hlf hcov c ≤ 20 * r))
    have hbad_le : ∑ c ∈ V_bad, (volume (interior (realDualPolygon p hlf hcov c))).toReal *
        (1 - nearestDist p hlf hcov c ^ 2) ≤ 2560 * r := by
      calc ∑ c ∈ V_bad, (volume (interior (realDualPolygon p hlf hcov c))).toReal *
              (1 - nearestDist p hlf hcov c ^ 2)
          ≤ ∑ c ∈ V_bad, (volume (interior (realDualPolygon p hlf hcov c))).toReal * (40 * r) := by
            refine Finset.sum_le_sum fun c hc => ?_
            apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
            have h1 := (Finset.mem_filter.mp hc).2
            have h2 := WeightedAreaBound.one_sub_sq_le_two_mul_one_sub
              (nearestDist_nonneg p hlf hcov c) (nearestDist_le_one p hlf hcov c)
            linarith
        _ = (∑ c ∈ V_bad, (volume (interior (realDualPolygon p hlf hcov c))).toReal) * (40 * r) := by
            rw [Finset.sum_mul]
        _ ≤ (∑ c ∈ V, (volume (interior (realDualPolygon p hlf hcov c))).toReal) * (40 * r) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => ENNReal.toReal_nonneg
        _ ≤ 64 * (40 * r) := mul_le_mul_of_nonneg_right harea_tot (by positivity)
        _ = 2560 * r := by ring
    let S : Finset (ℤ × ℤ) := V_good.image cellOf
    have hgood_le : ∑ c ∈ V_good, (volume (interior (realDualPolygon p hlf hcov c))).toReal *
        (1 - nearestDist p hlf hcov c ^ 2) ≤
        (1050 * 81 * C_L) * (Real.sqrt D / r) := by
      have hstep1 : ∑ c ∈ V_good, (volume (interior (realDualPolygon p hlf hcov c))).toReal *
          (1 - nearestDist p hlf hcov c ^ 2) ≤
          ∑ c ∈ V_good, (volume (interior (realDualPolygon p hlf hcov c))).toReal :=
        Finset.sum_le_sum fun c _ => by
          have := mul_le_mul_of_nonneg_left
            (show 1 - nearestDist p hlf hcov c ^ 2 ≤ 1 by
              nlinarith [sq_nonneg (nearestDist p hlf hcov c)])
            (ENNReal.toReal_nonneg (a := volume (interior (realDualPolygon p hlf hcov c))))
          linarith
      have hstep2 : ∑ c ∈ V_good, (volume (interior (realDualPolygon p hlf hcov c))).toReal ≤
          ∑ idx ∈ S, ∑ c ∈ V.filter (fun c => c ∈ rotSquare (gridCenter z e₁Rot e₂Rot r idx) e₁Rot e₂Rot r),
            (volume (interior (realDualPolygon p hlf hcov c))).toReal := by
        rw [← Finset.sum_fiberwise_of_maps_to (t := S) (g := cellOf)
          (fun c hc => Finset.mem_image_of_mem cellOf hc)]
        refine Finset.sum_le_sum fun idx _ => ?_
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ENNReal.toReal_nonneg)
        intro c hc
        obtain ⟨hcg, hcell⟩ := Finset.mem_filter.mp hc
        refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hcg).1, ?_⟩
        rw [← hcell]
        exact hmem_cell c
      have hstep3 : ∑ idx ∈ S,
          ∑ c ∈ V.filter (fun c => c ∈ rotSquare (gridCenter z e₁Rot e₂Rot r idx) e₁Rot e₂Rot r),
            (volume (interior (realDualPolygon p hlf hcov c))).toReal ≤
          ∑ idx ∈ S,
            1050 * (∑ e ∈ ballEdges p hlf hcov z 30 (by norm_num),
              clipD (u) e (rotSquare (gridCenter z e₁Rot e₂Rot r idx) e₁Rot e₂Rot (8 * r))) / r := by
        refine Finset.sum_le_sum fun idx hidx => ?_
        obtain ⟨c, hcg, hcell⟩ := Finset.mem_image.mp hidx
        have hsafe : 20 * r < 1 - nearestDist p hlf hcov c :=
          lt_of_not_ge (Finset.mem_filter.mp hcg).2
        have hc_V : c ∈ V := (Finset.mem_filter.mp hcg).1
        have hcmem : c ∈ V.filter
            (fun c => c ∈ rotSquare (gridCenter z e₁Rot e₂Rot r idx) e₁Rot e₂Rot r) := by
          refine Finset.mem_filter.mpr ⟨hc_V, ?_⟩
          rw [← hcell]
          exact hmem_cell c
        have hc_vert : IsRealVertex p hlf hcov c := by
          have hmem := (Finset.mem_filter.mp hc_V).1
          obtain ⟨e, _, he_end⟩ := Finset.mem_biUnion.mp hmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at he_end
          rcases he_end with rfl | rfl
          · exact card_nearestSites_cMinus_ge_three p hlf hcov e
          · exact card_nearestSites_cPlus_ge_three p hlf hcov e
        have hK_sub : rotSquare (gridCenter z e₁Rot e₂Rot r idx) e₁Rot e₂Rot (8 * r) ⊆
            Metric.closedBall z 30 := by
          intro w hw
          have hc_ball : dist c z ≤ 3 := Metric.mem_closedBall.mp (Finset.mem_filter.mp hc_V).2
          have hwc : dist w (gridCenter z e₁Rot e₂Rot r idx) ≤ Real.sqrt 2 * (8 * r) :=
            dist_le_of_mem_rotSquare isOrthoFrame_rot (by positivity) hw
          have hco : dist c (gridCenter z e₁Rot e₂Rot r idx) ≤ Real.sqrt 2 * r :=
            dist_le_of_mem_rotSquare isOrthoFrame_rot hr.le (Finset.mem_filter.mp hcmem).2
          have hsqrt : Real.sqrt 2 ≤ 2 := by
            have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
            nlinarith [Real.sqrt_nonneg 2]
          rw [Metric.mem_closedBall]
          have h1 := dist_triangle w (gridCenter z e₁Rot e₂Rot r idx) c
          rw [dist_comm (gridCenter z e₁Rot e₂Rot r idx) c] at h1
          have h2 := dist_triangle w c z
          nlinarith
        exact local_dual_area_bound_eq6_u p hlf hcov u hu_edge hu_safe hr hr1 hβr hK_sub
          (V.filter (fun c => c ∈ rotSquare (gridCenter z e₁Rot e₂Rot r idx) e₁Rot e₂Rot r))
          (fun _ hx => (Finset.mem_filter.mp hx).2)
          ⟨c, hcmem, hc_vert, hsafe⟩
      have hstep4 : ∑ idx ∈ S,
          1050 * (∑ e ∈ ballEdges p hlf hcov z 30 (by norm_num),
            clipD (u) e (rotSquare (gridCenter z e₁Rot e₂Rot r idx) e₁Rot e₂Rot (8 * r))) / r =
          (1050 / r) * ∑ idx ∈ S, ∑ e ∈ ballEdges p hlf hcov z 30 (by norm_num),
            clipD (u) e (rotSquare (gridCenter z e₁Rot e₂Rot r idx) e₁Rot e₂Rot (8 * r)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => by ring
      have h81 := sum_clipD_grid_le_81_macroLambda'_u p hlf hcov u hu_edge z e₁Rot e₂Rot z
        norm_e₁Rot norm_e₂Rot inner_e₁Rot_e₂Rot hr S
      have hCS := macroLambda'_le_sqrt_macroD'_u p hlf hcov u hu_edge z
      calc ∑ c ∈ V_good, (volume (interior (realDualPolygon p hlf hcov c))).toReal *
              (1 - nearestDist p hlf hcov c ^ 2)
          ≤ (1050 / r) * (81 * macroLambda' p hlf hcov (u) z) := by
            have := hstep1.trans (hstep2.trans hstep3)
            rw [hstep4] at this
            exact this.trans (mul_le_mul_of_nonneg_left h81 (by positivity))
        _ ≤ (1050 / r) * (81 * (C_L * Real.sqrt D)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left hCS (by norm_num)
        _ = (1050 * 81 * C_L) * (Real.sqrt D / r) := by ring
    change L ≤ C * (r + Real.sqrt D / r)
    dsimp only [L]
    rw [← Finset.sum_filter_add_sum_filter_not V (fun c => 1 - nearestDist p hlf hcov c ≤ 20 * r)]
    have hC1 : 2560 ≤ C := le_max_left _ _
    have hC2 : 1050 * 81 * C_L ≤ C := le_max_right _ _
    calc ∑ c ∈ V_bad, (volume (interior (realDualPolygon p hlf hcov c))).toReal *
              (1 - nearestDist p hlf hcov c ^ 2) +
         ∑ c ∈ V_good, (volume (interior (realDualPolygon p hlf hcov c))).toReal *
              (1 - nearestDist p hlf hcov c ^ 2)
        ≤ 2560 * r + (1050 * 81 * C_L) * (Real.sqrt D / r) := add_le_add hbad_le hgood_le
      _ ≤ C * r + C * (Real.sqrt D / r) :=
          add_le_add (mul_le_mul_of_nonneg_right hC1 hr.le)
            (mul_le_mul_of_nonneg_right hC2 (by positivity))
      _ = C * (r + Real.sqrt D / r) := by ring
  -- Optimize `r = D^(1/4) + β` (eliminates zero-energy branch when `β > 0`).
  set q : ℝ := D ^ (1 / 4 : ℝ)
  set r : ℝ := q + β
  have hq_nn : 0 ≤ q := Real.rpow_nonneg hD_nn _
  have hr_nn : 0 ≤ r := add_nonneg hq_nn hβ_nn
  by_cases hr_ge : 1 / 100 ≤ r
  · have h64 : (64 : ℝ) ≤ 6400 * r := by linarith
    have hC4 : (6400 : ℝ) ≤ C₄ := le_max_right _ _
    calc L ≤ 64 := htriv
      _ ≤ 6400 * r := h64
      _ ≤ C₄ * r := mul_le_mul_of_nonneg_right hC4 hr_nn
  · push Not at hr_ge
    by_cases hr0 : r = 0
    · have hq0 : q = 0 := by linarith
      have hβ0 : β = 0 := by linarith
      have hD0 : D = 0 := by
        by_contra hne
        have hpos : 0 < D := lt_of_le_of_ne hD_nn (Ne.symm hne)
        have := Real.rpow_pos_of_pos hpos (1 / 4 : ℝ)
        linarith
      have hL_le_zero : L ≤ 0 := by
        by_contra hpos
        push Not at hpos
        set r0 := min (1 / 100 : ℝ) (L / (2 * (C + 1)))
        have hr0_pos : 0 < r0 := lt_min (by norm_num) (by positivity)
        have hr0_le : r0 ≤ 1 / 100 := min_le_left _ _
        have h := hscale r0 hr0_pos hr0_le (by linarith)
        rw [hD0, Real.sqrt_zero, zero_div, add_zero] at h
        have hr0_ub : r0 ≤ L / (2 * (C + 1)) := min_le_right _ _
        have hmul : C * r0 ≤ (C + 1) * r0 := by nlinarith
        have hbound : (C + 1) * r0 ≤ L / 2 := by
          have := mul_le_mul_of_nonneg_left hr0_ub (by positivity : 0 ≤ C + 1)
          have heq : (C + 1) * (L / (2 * (C + 1))) = L / 2 := by field_simp
          linarith
        linarith
      calc L ≤ 0 := hL_le_zero
        _ ≤ C₄ * r := mul_nonneg (le_trans (by norm_num) (le_max_right _ _)) hr_nn
    · have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
      have hsqrt_le : Real.sqrt D ≤ r * r := by
        have hq_sq : q * q = Real.sqrt D := by
          by_cases hD0 : D = 0
          · simp [q, hD0]
          · have hD_pos : 0 < D := lt_of_le_of_ne hD_nn (Ne.symm hD0)
            rw [Real.sqrt_eq_rpow]
            dsimp only [q]
            rw [← Real.rpow_add hD_pos]
            norm_num
        rw [← hq_sq]
        have hq_le_r : q ≤ r := by linarith
        exact mul_le_mul hq_le_r hq_le_r hq_nn hr_nn
      have hdiv_le : Real.sqrt D / r ≤ r := by
        rw [div_le_iff₀ hr_pos]
        exact hsqrt_le
      have h := hscale r hr_pos hr_ge.le (by linarith)
      have hC4 : 2 * C ≤ C₄ := le_max_left _ _
      calc L ≤ C * (r + Real.sqrt D / r) := h
        _ ≤ C * (r + r) := mul_le_mul_of_nonneg_left (by linarith) hC_nn
        _ = (2 * C) * r := by ring
        _ ≤ C₄ * r := mul_le_mul_of_nonneg_right hC4 hr_nn



end FejesToth.CountableStage1Transfer
