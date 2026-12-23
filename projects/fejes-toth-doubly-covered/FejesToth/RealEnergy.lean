module

public import FejesToth.VoronoiEdges
public import FejesToth.EdgeMassBound
public import FejesToth.CoarseUnconditional
public import FejesToth.AlgebraicCore
public import FejesToth.LocalLemmaCore

@[expose] public section

/-!
# FejesToth.RealEnergy

Shared real energy functionals, subsegment additivity, uniform and Cauchy–Schwarz bounds,
and 81-class disjointness for the `2r ℤ²` grid.

All global theorems depend only on the raw covering hypotheses
`(hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))` and
`(hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)`.
-/

namespace FejesToth

universe u

/-! ### Section 1: Direction parameter, edge parameterization, and clipped energies -/

/-- Direction parameter `θ_e = |τ_x - 1 / √2|` matching `AlgebraicCore`. -/
noncomputable def theta {S : Set Plane} (e : VoronoiEdge S) : ℝ :=
  |e.tau 0 - 1 / Real.sqrt 2|

lemma theta_nonneg {S : Set Plane} (e : VoronoiEdge S) : 0 ≤ theta e :=
  abs_nonneg _

lemma tau_zero_le_one {S : Set Plane} (e : VoronoiEdge S) : e.tau 0 ≤ 1 := by
  have h1 : |e.tau 0| ≤ ‖e.tau‖ := by
    have := PiLp.norm_apply_le e.tau 0
    simpa [Real.norm_eq_abs] using this
  rw [e.norm_tau] at h1
  exact (abs_le.mp h1).2

lemma theta_le_one {S : Set Plane} (e : VoronoiEdge S) : theta e ≤ 1 := by
  unfold theta
  have h0 : 0 ≤ e.tau 0 := e.tau_x_nonneg
  have h1 : e.tau 0 ≤ 1 := tau_zero_le_one e
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_ge : 1 ≤ Real.sqrt 2 := by
    have : (1 : ℝ) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith
  have hinv_pos : 0 < 1 / Real.sqrt 2 := by positivity
  have hinv_le : 1 / Real.sqrt 2 ≤ 1 := (div_le_one hsq2_pos).mpr hsq2_ge
  rw [abs_le]
  constructor <;> linarith

lemma theta_sq_le_theta {S : Set Plane} (e : VoronoiEdge S) : theta e ^ 2 ≤ theta e := by
  nlinarith [theta_nonneg e, theta_le_one e]

/-- Unit-speed parameterization along a real Voronoi edge `e*` starting at `cMinus`. -/
noncomputable def edgePt {S : Set Plane} (e : VoronoiEdge S) (t : ℝ) : Plane :=
  e.cMinus + t • e.tau

lemma edgePt_mem_voronoiSeg {S : Set Plane} (e : VoronoiEdge S) {t : ℝ}
    (ht0 : 0 ≤ t) (htl : t ≤ e.ell) : edgePt e t ∈ e.voronoiSeg := by
  have hell : 0 < e.ell := e.ell_pos
  have hs0 : 0 ≤ t / e.ell := div_nonneg ht0 (le_of_lt hell)
  have hs1 : t / e.ell ≤ 1 := (div_le_one hell).mpr htl
  refine ⟨1 - t / e.ell, t / e.ell, sub_nonneg.mpr hs1, hs0, by ring, ?_⟩
  unfold edgePt
  have htau : e.tau = (e.ell)⁻¹ • (e.cPlus - e.cMinus) := rfl
  rw [htau, smul_smul, div_eq_mul_inv, smul_sub, sub_smul, one_smul]
  abel

lemma dist_edgePt {S : Set Plane} (e : VoronoiEdge S) (t₁ t₂ : ℝ) :
    dist (edgePt e t₁) (edgePt e t₂) = |t₁ - t₂| := by
  rw [dist_eq_norm]
  have hsub : edgePt e t₁ - edgePt e t₂ = (t₁ - t₂) • e.tau := by
    unfold edgePt; simp only [sub_smul]; abel
  rw [hsub, norm_smul, Real.norm_eq_abs, e.norm_tau, mul_one]

/-- Nonnegative length of an ordered parameter interval `[t₁, t₂]`. -/
def segLen (t₁ t₂ : ℝ) : ℝ := max 0 (t₂ - t₁)

/-- Increment `Δ_J u = u(γ(t₂)) - u(γ(t₁))` for a fixed potential `u : Plane → ℝ`. -/
noncomputable def deltaU {S : Set Plane} (u : Plane → ℝ) (e : VoronoiEdge S)
    (t₁ t₂ : ℝ) : ℝ :=
  u (edgePt e t₂) - u (edgePt e t₁)

/-- Subsegment energy `S_J = a_e * ((1 + θ_e²) * (t₂ - t₁) - Δ_J u)`. -/
noncomputable def segS {S : Set Plane} (u : Plane → ℝ) (e : VoronoiEdge S)
    (t₁ t₂ : ℝ) : ℝ :=
  if t₁ < t₂ then e.a * ((1 + theta e ^ 2) * (t₂ - t₁) - deltaU u e t₁ t₂) else 0

/-- Subsegment energy `D_J = a_e * ((1 + θ_e) * (t₂ - t₁) - Δ_J u)`. -/
noncomputable def segD {S : Set Plane} (u : Plane → ℝ) (e : VoronoiEdge S)
    (t₁ t₂ : ℝ) : ℝ :=
  if t₁ < t₂ then e.a * ((1 + theta e) * (t₂ - t₁) - deltaU u e t₁ t₂) else 0

lemma segS_eq_mul {S : Set Plane} (u : Plane → ℝ) (e : VoronoiEdge S)
    {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    segS u e t₁ t₂ = e.a * ((1 + theta e ^ 2) * (t₂ - t₁) - deltaU u e t₁ t₂) := by
  unfold segS
  split_ifs with hlt
  · rfl
  · have heq : t₁ = t₂ := le_antisymm h (not_lt.mp hlt)
    subst heq; simp [deltaU]

lemma segD_eq_mul {S : Set Plane} (u : Plane → ℝ) (e : VoronoiEdge S)
    {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    segD u e t₁ t₂ = e.a * ((1 + theta e) * (t₂ - t₁) - deltaU u e t₁ t₂) := by
  unfold segD
  split_ifs with hlt
  · rfl
  · have heq : t₁ = t₂ := le_antisymm h (not_lt.mp hlt)
    subst heq; simp [deltaU]

/-- Parameter set of `e.voronoiSeg ∩ K`. -/
def clipParamSet {S : Set Plane} (e : VoronoiEdge S) (K : Set Plane) : Set ℝ :=
  { t ∈ Set.Icc 0 e.ell | edgePt e t ∈ K }

/-- Lower clipped parameter endpoint. -/
noncomputable def clipParamLo {S : Set Plane} (e : VoronoiEdge S) (K : Set Plane) : ℝ :=
  sInf (clipParamSet e K)

/-- Upper clipped parameter endpoint. -/
noncomputable def clipParamHi {S : Set Plane} (e : VoronoiEdge S) (K : Set Plane) : ℝ :=
  sSup (clipParamSet e K)

/-- For a closed convex set `K`, a nonempty clipped parameter set is a closed subinterval
`[clipParamLo e K, clipParamHi e K] ⊆ [0, e.ell]`. -/
theorem clipParamSet_eq_Icc {S : Set Plane} (e : VoronoiEdge S) {K : Set Plane}
    (hclosed : IsClosed K) (hconv : Convex ℝ K) (hne : (clipParamSet e K).Nonempty) :
    0 ≤ clipParamLo e K ∧ clipParamLo e K ≤ clipParamHi e K ∧ clipParamHi e K ≤ e.ell ∧
      ∀ t : ℝ, t ∈ clipParamSet e K ↔ t ∈ Set.Icc (clipParamLo e K) (clipParamHi e K) := by
  have hcont : Continuous (edgePt e) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hset_closed : IsClosed (clipParamSet e K) :=
    isClosed_Icc.inter (hclosed.preimage hcont)
  have hbdd_below : BddBelow (clipParamSet e K) := ⟨0, fun _ ht => ht.1.1⟩
  have hbdd_above : BddAbove (clipParamSet e K) := ⟨e.ell, fun _ ht => ht.1.2⟩
  have hlo_mem : clipParamLo e K ∈ clipParamSet e K :=
    hset_closed.csInf_mem hne hbdd_below
  have hhi_mem : clipParamHi e K ∈ clipParamSet e K :=
    hset_closed.csSup_mem hne hbdd_above
  have hlo_le_hi : clipParamLo e K ≤ clipParamHi e K :=
    csInf_le hbdd_below hhi_mem
  refine ⟨hlo_mem.1.1, hlo_le_hi, hhi_mem.1.2, fun t => ?_⟩
  constructor
  · intro ht
    exact ⟨csInf_le hbdd_below ht, le_csSup hbdd_above ht⟩
  · intro ht
    refine ⟨⟨le_trans hlo_mem.1.1 ht.1, le_trans ht.2 hhi_mem.1.2⟩, ?_⟩
    rcases eq_or_lt_of_le hlo_le_hi with heq | hlt
    · have : t = clipParamLo e K := le_antisymm (ht.2.trans heq.symm.le) ht.1
      rw [this]; exact hlo_mem.2
    · set α : ℝ := (clipParamHi e K - t) / (clipParamHi e K - clipParamLo e K)
      set β : ℝ := (t - clipParamLo e K) / (clipParamHi e K - clipParamLo e K)
      have hden : 0 < clipParamHi e K - clipParamLo e K := sub_pos.mpr hlt
      have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr ht.2) hden.le
      have hβ : 0 ≤ β := div_nonneg (sub_nonneg.mpr ht.1) hden.le
      have hαβ : α + β = 1 := by
        simp only [α, β]; field_simp; ring
      have ht_comb : α * clipParamLo e K + β * clipParamHi e K = t := by
        simp only [α, β]; field_simp; ring
      have hpt : edgePt e t = α • edgePt e (clipParamLo e K) + β • edgePt e (clipParamHi e K) := by
        unfold edgePt
        have hc : e.cMinus = α • e.cMinus + β • e.cMinus := by
          rw [← add_smul, hαβ, one_smul]
        rw [← ht_comb, add_smul, mul_smul, mul_smul]
        simp only [smul_add]
        nth_rw 1 [hc]
        abel
      rw [hpt]
      exact hconv hlo_mem.2 hhi_mem.2 hα hβ hαβ

/-- Clipped `S`-energy of `e` on `e.voronoiSeg ∩ K`. -/
noncomputable def clipS {S : Set Plane} (u : Plane → ℝ) (e : VoronoiEdge S) (K : Set Plane) : ℝ :=
  @ite _ (clipParamSet e K).Nonempty (Classical.propDecidable _)
    (segS u e (clipParamLo e K) (clipParamHi e K)) 0

/-- Clipped `D`-energy of `e` on `e.voronoiSeg ∩ K`. -/
noncomputable def clipD {S : Set Plane} (u : Plane → ℝ) (e : VoronoiEdge S) (K : Set Plane) : ℝ :=
  @ite _ (clipParamSet e K).Nonempty (Classical.propDecidable _)
    (segD u e (clipParamLo e K) (clipParamHi e K)) 0

/-! ### Section 2: Core properties of `segS`, `segD`, and disjoint clipping sums -/

/-- `1`-Lipschitz increment bound along a real Voronoi edge for `uReal p x₀`. -/
theorem abs_deltaU_uReal_le {ι : Type u} {p : ι → Plane}
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {x₀ : Plane} (hx₀ : twice p x₀)
    (e : VoronoiEdge (sites p)) {t₁ t₂ : ℝ}
    (ht₁0 : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂l : t₂ ≤ e.ell) :
    |deltaU (uReal p x₀) e t₁ t₂| ≤ t₂ - t₁ := by
  have hconv : Convex ℝ e.voronoiSeg := convex_segment e.cMinus e.cPlus
  have htwice : ∀ x ∈ e.voronoiSeg, twice p x := e.voronoiSeg_subset_twice p hcov rfl
  have hLip : LipschitzOnWith 1 (uReal p x₀) e.voronoiSeg :=
    uReal_lipschitzOn_convex hlf hcov hx₀ hconv htwice
  have h1 : edgePt e t₁ ∈ e.voronoiSeg := edgePt_mem_voronoiSeg e ht₁0 (ht₁₂.trans ht₂l)
  have h2 : edgePt e t₂ ∈ e.voronoiSeg := edgePt_mem_voronoiSeg e (ht₁0.trans ht₁₂) ht₂l
  have h := hLip.dist_le_mul (edgePt e t₂) h2 (edgePt e t₁) h1
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_edgePt,
    abs_of_nonneg (sub_nonneg.mpr ht₁₂)] at h
  exact h

/-- Nonnegativity of `segS (uReal p x₀) e t₁ t₂`. -/
theorem segS_nonneg {ι : Type u} {p : ι → Plane}
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {x₀ : Plane} (hx₀ : twice p x₀)
    (e : VoronoiEdge (sites p)) {t₁ t₂ : ℝ}
    (ht₁0 : 0 ≤ t₁) (ht₂l : t₂ ≤ e.ell) :
    0 ≤ segS (uReal p x₀) e t₁ t₂ := by
  unfold segS
  split_ifs with hlt
  · have hdu := abs_deltaU_uReal_le hlf hcov hx₀ e ht₁0 hlt.le ht₂l
    have hdu_le : deltaU (uReal p x₀) e t₁ t₂ ≤ t₂ - t₁ := (abs_le.mp hdu).2
    have hlen : 0 ≤ t₂ - t₁ := sub_nonneg.mpr hlt.le
    exact mul_nonneg e.a_pos.le (by nlinarith [sq_nonneg (theta e)])
  · exact le_rfl

/-- Nonnegativity of `segD (uReal p x₀) e t₁ t₂`. -/
theorem segD_nonneg {ι : Type u} {p : ι → Plane}
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {x₀ : Plane} (hx₀ : twice p x₀)
    (e : VoronoiEdge (sites p)) {t₁ t₂ : ℝ}
    (ht₁0 : 0 ≤ t₁) (ht₂l : t₂ ≤ e.ell) :
    0 ≤ segD (uReal p x₀) e t₁ t₂ := by
  unfold segD
  split_ifs with hlt
  · have hdu := abs_deltaU_uReal_le hlf hcov hx₀ e ht₁0 hlt.le ht₂l
    have hdu_le : deltaU (uReal p x₀) e t₁ t₂ ≤ t₂ - t₁ := (abs_le.mp hdu).2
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
theorem segS_le_three_mul {ι : Type u} {p : ι → Plane}
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {x₀ : Plane} (hx₀ : twice p x₀)
    (e : VoronoiEdge (sites p)) {t₁ t₂ : ℝ}
    (ht₁0 : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂l : t₂ ≤ e.ell) :
    segS (uReal p x₀) e t₁ t₂ ≤ 3 * e.a * (t₂ - t₁) := by
  rw [segS_eq_mul _ e ht₁₂]
  have hdu := (abs_le.mp (abs_deltaU_uReal_le hlf hcov hx₀ e ht₁0 ht₁₂ ht₂l)).1
  have hth2 : theta e ^ 2 ≤ 1 := by nlinarith [theta_sq_le_theta e, theta_le_one e]
  have hlen : 0 ≤ t₂ - t₁ := sub_nonneg.mpr ht₁₂
  have hinner : (1 + theta e ^ 2) * (t₂ - t₁) - deltaU (uReal p x₀) e t₁ t₂ ≤ 3 * (t₂ - t₁) := by
    nlinarith
  calc e.a * ((1 + theta e ^ 2) * (t₂ - t₁) - deltaU (uReal p x₀) e t₁ t₂)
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
theorem segS_mono {ι : Type u} {p : ι → Plane}
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {x₀ : Plane} (hx₀ : twice p x₀)
    (e : VoronoiEdge (sites p)) {a b c d : ℝ}
    (hc0 : 0 ≤ c) (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d) (hdl : d ≤ e.ell) :
    segS (uReal p x₀) e a b ≤ segS (uReal p x₀) e c d := by
  have h1 := segS_add (uReal p x₀) e hca hab
  have h2 := segS_add (uReal p x₀) e (hca.trans hab) hbd
  have hn1 := segS_nonneg hlf hcov hx₀ e hc0 (hab.trans (hbd.trans hdl))
  have hn2 := segS_nonneg hlf hcov hx₀ e (hc0.trans (hca.trans hab)) hdl
  linarith

/-- Monotonicity of `segD` under subinterval inclusion. -/
theorem segD_mono {ι : Type u} {p : ι → Plane}
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {x₀ : Plane} (hx₀ : twice p x₀)
    (e : VoronoiEdge (sites p)) {a b c d : ℝ}
    (hc0 : 0 ≤ c) (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d) (hdl : d ≤ e.ell) :
    segD (uReal p x₀) e a b ≤ segD (uReal p x₀) e c d := by
  have h1 := segD_add (uReal p x₀) e hca hab
  have h2 := segD_add (uReal p x₀) e (hca.trans hab) hbd
  have hn1 := segD_nonneg hlf hcov hx₀ e hc0 (hab.trans (hbd.trans hdl))
  have hn2 := segD_nonneg hlf hcov hx₀ e (hc0.trans (hca.trans hab)) hdl
  linarith

/-- Sum of `segD` over any finite family of pairwise disjoint closed subintervals of `[0, L]`
is at most `segD ... 0 L`. -/
theorem sum_segD_disjoint_le {ι : Type u} {p : ι → Plane}
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {x₀ : Plane} (hx₀ : twice p x₀)
    (e : VoronoiEdge (sites p)) {α : Type*} [DecidableEq α]
    (lo hi : α → ℝ) (F : Finset α) {L : ℝ} (hL0 : 0 ≤ L) (hLl : L ≤ e.ell)
    (hsub : ∀ i ∈ F, 0 ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ L)
    (hdisj : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (Set.Icc (lo i) (hi i)) (Set.Icc (lo j) (hi j))) :
    ∑ i ∈ F, segD (uReal p x₀) e (lo i) (hi i) ≤ segD (uReal p x₀) e 0 L := by
  induction hn : F.card generalizing F L with
  | zero =>
    rw [Finset.card_eq_zero.mp hn, Finset.sum_empty]
    exact segD_nonneg hlf hcov hx₀ e le_rfl hLl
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
    have hsplit : ∑ i ∈ F, segD (uReal p x₀) e (lo i) (hi i) =
        segD (uReal p x₀) e (lo m) (hi m) +
          ∑ i ∈ F.erase m, segD (uReal p x₀) e (lo i) (hi i) :=
      (Finset.add_sum_erase F _ hmF).symm
    have hadd1 := segD_add (uReal p x₀) e hm_b.1 hm_b.2.1
    have hadd2 := segD_add (uReal p x₀) e (hm_b.1.trans hm_b.2.1) hm_b.2.2
    have htail := segD_nonneg hlf hcov hx₀ e (hm_b.1.trans hm_b.2.1) hLl
    linarith

/-- Sum of clipped `D`-energies over any finite family of pairwise disjoint closed convex sets
is bounded by the full-edge energy `segD (uReal p x₀) e 0 e.ell`. -/
theorem sum_clipD_disjoint_le {ι : Type u} {p : ι → Plane}
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {x₀ : Plane} (hx₀ : twice p x₀)
    (e : VoronoiEdge (sites p)) {α : Type*} [DecidableEq α]
    (F : Finset α) (K : α → Set Plane)
    (hclosed : ∀ i ∈ F, IsClosed (K i))
    (hconv : ∀ i ∈ F, Convex ℝ (K i))
    (hdisj : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (K i) (K j)) :
    ∑ i ∈ F, clipD (uReal p x₀) e (K i) ≤ segD (uReal p x₀) e 0 e.ell := by
  classical
  let G := F.filter (fun i => (clipParamSet e (K i)).Nonempty)
  have hsum_eq : ∑ i ∈ F, clipD (uReal p x₀) e (K i) =
      ∑ i ∈ G, segD (uReal p x₀) e (clipParamLo e (K i)) (clipParamHi e (K i)) := by
    rw [← Finset.sum_filter_add_sum_filter_not F (fun i => (clipParamSet e (K i)).Nonempty)]
    have hzero : ∑ i ∈ F.filter (fun i => ¬ (clipParamSet e (K i)).Nonempty),
        clipD (uReal p x₀) e (K i) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        simp [clipD, (Finset.mem_filter.mp hi).2]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [clipD, (Finset.mem_filter.mp hi).2]
  rw [hsum_eq]
  refine sum_segD_disjoint_le hlf hcov hx₀ e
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

/-! ### Section 3: Macro energies `D'_j`, `Λ'_j`, and macro energy bounds -/

/-- The finite set of real Voronoi edges touching `closedBall z R`. -/
noncomputable def ballEdges {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (z : Plane) (R : ℝ) (hR : 0 ≤ R) : Finset (VoronoiEdge (sites p)) :=
  edgesTouchingBall p hlf hcov z R hR

/-- Macro energy `D'_j = ∑_{e ∈ ballEdges z 30} segS u e 0 e.ell`. -/
noncomputable def macroD' {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (u : Plane → ℝ) (z : Plane) : ℝ :=
  ∑ e ∈ ballEdges p hlf hcov z 30 (by norm_num), segS u e 0 e.ell

/-- Macro energy `Λ'_j = ∑_{e ∈ ballEdges z 30} segD u e 0 e.ell`. -/
noncomputable def macroLambda' {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (u : Plane → ℝ) (z : Plane) : ℝ :=
  ∑ e ∈ ballEdges p hlf hcov z 30 (by norm_num), segD u e 0 e.ell

/-- Weighted edge mass bound on the radius-`30` window: `∑ e, a_e * ℓ_e ≤ 8448`. -/
lemma ballEdges30_mass_le {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (z : Plane) :
    ∑ e ∈ ballEdges p hlf hcov z 30 (by norm_num), e.a * e.ell ≤ 8448 := by
  have h := edgeMass_bound hcov (z := z) (L := 30) (by norm_num)
    (ballEdges p hlf hcov z 30 (by norm_num))
    (fun e₁ _ e₂ _ hne => voronoiOpenSeg_disjoint_of_ne p hlf hcov hne)
    (fun e he => (mem_edgesTouchingBall p hlf hcov z 30 (by norm_num)).mp he)
  linarith

/-- Nonnegativity of `macroD'`. -/
theorem macroD'_nonneg {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {x₀ : Plane} (hx₀ : twice p x₀) (z : Plane) :
    0 ≤ macroD' p hlf hcov (uReal p x₀) z :=
  Finset.sum_nonneg fun e _ => segS_nonneg hlf hcov hx₀ e le_rfl le_rfl

/-- Uniform upper bound `macroD' ≤ 25344`. -/
theorem macroD'_le_const {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {x₀ : Plane} (hx₀ : twice p x₀) (z : Plane) :
    macroD' p hlf hcov (uReal p x₀) z ≤ 25344 := by
  unfold macroD'
  calc ∑ e ∈ ballEdges p hlf hcov z 30 (by norm_num), segS (uReal p x₀) e 0 e.ell
      ≤ ∑ e ∈ ballEdges p hlf hcov z 30 (by norm_num), 3 * e.a * (e.ell - 0) :=
        Finset.sum_le_sum fun e _ =>
          segS_le_three_mul hlf hcov hx₀ e le_rfl e.ell_pos.le le_rfl
    _ = 3 * ∑ e ∈ ballEdges p hlf hcov z 30 (by norm_num), e.a * e.ell := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => by ring
    _ ≤ 3 * 8448 := by linarith [ballEdges30_mass_le p hlf hcov z]
    _ = 25344 := by norm_num

/-- Cauchy–Schwarz bound relating `macroLambda'` and `macroD'`:
`macroLambda' ≤ (√25344 + √8448) * √macroD'`. -/
theorem macroLambda'_le_sqrt_macroD' {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {x₀ : Plane} (hx₀ : twice p x₀) (z : Plane) :
    macroLambda' p hlf hcov (uReal p x₀) z ≤
      (Real.sqrt 25344 + Real.sqrt 8448) *
        Real.sqrt (macroD' p hlf hcov (uReal p x₀) z) := by
  set E := ballEdges p hlf hcov z 30 (by norm_num)
  set D := macroD' p hlf hcov (uReal p x₀) z
  have hD_nn : 0 ≤ D := macroD'_nonneg p hlf hcov hx₀ z
  have hD_le : D ≤ 25344 := macroD'_le_const p hlf hcov hx₀ z
  have hmass : ∑ e ∈ E, e.a * e.ell ≤ 8448 := ballEdges30_mass_le p hlf hcov z
  have hterm_diff_nn : ∀ e : VoronoiEdge (sites p),
      0 ≤ e.a * (e.ell - deltaU (uReal p x₀) e 0 e.ell) := fun e => by
    have hdu := (abs_le.mp (abs_deltaU_uReal_le hlf hcov hx₀ e le_rfl e.ell_pos.le le_rfl)).2
    exact mul_nonneg e.a_pos.le (by linarith)
  have hsplit_S : ∀ e : VoronoiEdge (sites p),
      segS (uReal p x₀) e 0 e.ell =
        e.a * (e.ell - deltaU (uReal p x₀) e 0 e.ell) + e.a * e.ell * theta e ^ 2 := fun e => by
    rw [segS_eq_mul _ e e.ell_pos.le]; ring
  have hsplit_D : ∀ e : VoronoiEdge (sites p),
      segD (uReal p x₀) e 0 e.ell =
        e.a * (e.ell - deltaU (uReal p x₀) e 0 e.ell) + e.a * e.ell * theta e := fun e => by
    rw [segD_eq_mul _ e e.ell_pos.le]; ring
  have hsum_theta2_le_D : ∑ e ∈ E, e.a * e.ell * theta e ^ 2 ≤ D := by
    calc ∑ e ∈ E, e.a * e.ell * theta e ^ 2
        ≤ ∑ e ∈ E, segS (uReal p x₀) e 0 e.ell :=
          Finset.sum_le_sum fun e _ => by linarith [hsplit_S e, hterm_diff_nn e]
      _ = D := rfl
  have hsum_diff_le_D :
      ∑ e ∈ E, e.a * (e.ell - deltaU (uReal p x₀) e 0 e.ell) ≤ D := by
    calc ∑ e ∈ E, e.a * (e.ell - deltaU (uReal p x₀) e 0 e.ell)
        ≤ ∑ e ∈ E, segS (uReal p x₀) e 0 e.ell :=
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
  calc macroLambda' p hlf hcov (uReal p x₀) z
      = (∑ e ∈ E, e.a * (e.ell - deltaU (uReal p x₀) e 0 e.ell)) +
          (∑ e ∈ E, e.a * e.ell * theta e) := by
          unfold macroLambda'
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun e _ => hsplit_D e
    _ ≤ D + Real.sqrt 8448 * Real.sqrt D := add_le_add hsum_diff_le_D hsum_theta_le
    _ ≤ Real.sqrt 25344 * Real.sqrt D + Real.sqrt 8448 * Real.sqrt D :=
        add_le_add_left hD_le_sqrt _
    _ = (Real.sqrt 25344 + Real.sqrt 8448) * Real.sqrt D := by ring

/-! ### Section 4: 81-class disjointness for the `2r ℤ²` grid -/

/-- Center of the `(m, n)`-th grid square of spacing `2r` in the frame `(o, e₁, e₂)`. -/
def gridCenter (o e₁ e₂ : Plane) (r : ℝ) (idx : ℤ × ℤ) : Plane :=
  framePt o e₁ e₂ (2 * r * idx.1) (2 * r * idx.2)

/-- The 81-class coloring `(m mod 9, n mod 9) ∈ Fin 9 × Fin 9`. -/
def gridClass (idx : ℤ × ℤ) : Fin 9 × Fin 9 :=
  (⟨(idx.1.emod 9).toNat, by
      have h0 : 0 ≤ idx.1.emod 9 := Int.emod_nonneg idx.1 (by norm_num)
      have h1 : idx.1.emod 9 < 9 := Int.emod_lt_of_pos idx.1 (by norm_num)
      omega⟩,
   ⟨(idx.2.emod 9).toNat, by
      have h0 : 0 ≤ idx.2.emod 9 := Int.emod_nonneg idx.2 (by norm_num)
      have h1 : idx.2.emod 9 < 9 := Int.emod_lt_of_pos idx.2 (by norm_num)
      omega⟩)

private lemma coord_eq_of_emod_nine_and_abs_le_eight {a b : ℤ}
    (hmod : a.emod 9 = b.emod 9) (habs : |a - b| ≤ 8) : a = b := by
  have hmod' : a % 9 = b % 9 := hmod
  rw [abs_le] at habs
  omega

/-- Every rotated square `rotSquare o e₁ e₂ a` is closed. -/
lemma isClosed_rotSquare {o e₁ e₂ : Plane}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : inner ℝ e₁ e₂ = 0) (a : ℝ) :
    IsClosed (rotSquare o e₁ e₂ a) := by
  have h1 : Continuous (fun w : Plane => inner ℝ e₁ (w - o)) :=
    continuous_const.inner (continuous_id.sub continuous_const)
  have h2 : Continuous (fun w : Plane => inner ℝ e₂ (w - o)) :=
    continuous_const.inner (continuous_id.sub continuous_const)
  have heq : rotSquare o e₁ e₂ a =
      { w : Plane | |inner ℝ e₁ (w - o)| ≤ a ∧ |inner ℝ e₂ (w - o)| ≤ a } := by
    ext w
    constructor
    · rintro ⟨s, t, hs, ht, rfl⟩
      have hi1 : inner ℝ e₁ (framePt o e₁ e₂ s t - o) = s := by
        have hsub : framePt o e₁ e₂ s t - o = s • e₁ + t • e₂ := by unfold framePt; abel
        rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right, horth,
          real_inner_self_eq_norm_sq, he₁]; ring
      have hi2 : inner ℝ e₂ (framePt o e₁ e₂ s t - o) = t :=
        inner_e₂_framePt_sub he₂ horth s t
      simp only [Set.mem_ofPred_eq, hi1, hi2]; exact ⟨hs, ht⟩
    · rintro ⟨hs, ht⟩
      refine ⟨inner ℝ e₁ (w - o), inner ℝ e₂ (w - o), hs, ht, ?_⟩
      unfold framePt
      have hsub_eq : w - o = inner ℝ e₁ (w - o) • e₁ + inner ℝ e₂ (w - o) • e₂ := by
        have hrot : e₂ = rot90 e₁ ∨ e₂ = -rot90 e₁ := by
          have hd := eq_smul_rot90_of_inner_eq_zero he₁ horth
          set c := inner ℝ (rot90 e₁) e₂
          have hnorm : |c| = 1 := by
            have := congrArg norm hd
            rw [he₂, norm_smul, Real.norm_eq_abs, norm_rot90, he₁, mul_one] at this
            exact this.symm
          rcases eq_or_eq_neg_of_abs_eq hnorm with hc1 | hc1
          · left; rw [hd, hc1, one_smul]
          · right; rw [hd, hc1, neg_one_smul]
        have hd := plane_orthonormal_decomp he₁ (w - o)
        rcases hrot with rfl | rfl
        · exact hd
        · simp only [inner_neg_left, neg_smul, smul_neg, neg_neg]
          exact hd
      symm; calc o + inner ℝ e₁ (w - o) • e₁ + inner ℝ e₂ (w - o) • e₂
          = o + (inner ℝ e₁ (w - o) • e₁ + inner ℝ e₂ (w - o) • e₂) := by abel
        _ = o + (w - o) := by rw [← hsub_eq]
        _ = w := by abel
  rw [heq]
  exact (isClosed_le h1.abs continuous_const).inter (isClosed_le h2.abs continuous_const)

/-- Within each of the 81 residue classes `(mod 9, mod 9)`, distinct `8I` squares are
pairwise disjoint. -/
theorem disjoint_rotSquare_of_same_gridClass {o e₁ e₂ : Plane} {r : ℝ}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : inner ℝ e₁ e₂ = 0)
    (hr : 0 < r) {idx₁ idx₂ : ℤ × ℤ}
    (hcls : gridClass idx₁ = gridClass idx₂) (hne : idx₁ ≠ idx₂) :
    Disjoint (rotSquare (gridCenter o e₁ e₂ r idx₁) e₁ e₂ (8 * r))
             (rotSquare (gridCenter o e₁ e₂ r idx₂) e₁ e₂ (8 * r)) := by
  rw [Set.disjoint_left]
  intro w hw₁ hw₂
  obtain ⟨s₁, t₁, hs₁, ht₁, hw1_eq⟩ := hw₁
  obtain ⟨s₂, t₂, hs₂, ht₂, hw2_eq⟩ := hw₂
  have hproj_eq : framePt o e₁ e₂ (2 * r * idx₁.1 + s₁) (2 * r * idx₁.2 + t₁) =
      framePt o e₁ e₂ (2 * r * idx₂.1 + s₂) (2 * r * idx₂.2 + t₂) := by
    have h1 : w = framePt o e₁ e₂ (2 * r * idx₁.1 + s₁) (2 * r * idx₁.2 + t₁) := by
      rw [hw1_eq]; unfold gridCenter; unfold framePt; simp only [add_smul]; abel
    have h2 : w = framePt o e₁ e₂ (2 * r * idx₂.1 + s₂) (2 * r * idx₂.2 + t₂) := by
      rw [hw2_eq]; unfold gridCenter; unfold framePt; simp only [add_smul]; abel
    rw [← h1, ← h2]
  have hdist0 : dist (framePt o e₁ e₂ (2 * r * idx₁.1 + s₁) (2 * r * idx₁.2 + t₁))
      (framePt o e₁ e₂ (2 * r * idx₂.1 + s₂) (2 * r * idx₂.2 + t₂)) ^ 2 = 0 := by
    rw [hproj_eq, dist_self]; norm_num
  rw [dist_framePt_sq he₁ he₂ horth] at hdist0
  have hcx : (2 * r * idx₁.1 + s₁) = (2 * r * idx₂.1 + s₂) := by
    nlinarith [sq_nonneg ((2 * r * idx₁.1 + s₁) - (2 * r * idx₂.1 + s₂)),
               sq_nonneg ((2 * r * idx₁.2 + t₁) - (2 * r * idx₂.2 + t₂))]
  have hcy : (2 * r * idx₁.2 + t₁) = (2 * r * idx₂.2 + t₂) := by
    nlinarith [sq_nonneg ((2 * r * idx₁.1 + s₁) - (2 * r * idx₂.1 + s₂)),
               sq_nonneg ((2 * r * idx₁.2 + t₁) - (2 * r * idx₂.2 + t₂))]
  have hdx : |idx₁.1 - idx₂.1| ≤ 8 := by
    have hreal : |(idx₁.1 - idx₂.1 : ℝ)| ≤ 8 := by
      have : (2 * r) * (idx₁.1 - idx₂.1 : ℝ) = s₂ - s₁ := by linarith
      have habs : 2 * r * |(idx₁.1 - idx₂.1 : ℝ)| = |s₂ - s₁| := by
        rw [← abs_of_pos (by positivity : 0 < 2 * r), ← abs_mul, this]
      have hs : |s₂ - s₁| ≤ 16 * r := le_trans (abs_sub s₂ s₁) (by linarith)
      nlinarith
    exact_mod_cast hreal
  have hdy : |idx₁.2 - idx₂.2| ≤ 8 := by
    have hreal : |(idx₁.2 - idx₂.2 : ℝ)| ≤ 8 := by
      have : (2 * r) * (idx₁.2 - idx₂.2 : ℝ) = t₂ - t₁ := by linarith
      have habs : 2 * r * |(idx₁.2 - idx₂.2 : ℝ)| = |t₂ - t₁| := by
        rw [← abs_of_pos (by positivity : 0 < 2 * r), ← abs_mul, this]
      have ht : |t₂ - t₁| ≤ 16 * r := le_trans (abs_sub t₂ t₁) (by linarith)
      nlinarith
    exact_mod_cast hreal
  have hmod1 : idx₁.1.emod 9 = idx₂.1.emod 9 := by
    have h := congrArg (fun c => (c.1.val : ℤ)) hcls
    dsimp [gridClass] at h
    have h1 : 0 ≤ idx₁.1.emod 9 := Int.emod_nonneg idx₁.1 (by norm_num : (9 : ℤ) ≠ 0)
    have h2 : 0 ≤ idx₂.1.emod 9 := Int.emod_nonneg idx₂.1 (by norm_num : (9 : ℤ) ≠ 0)
    rwa [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] at h
  have hmod2 : idx₁.2.emod 9 = idx₂.2.emod 9 := by
    have h := congrArg (fun c => (c.2.val : ℤ)) hcls
    dsimp [gridClass] at h
    have h1 : 0 ≤ idx₁.2.emod 9 := Int.emod_nonneg idx₁.2 (by norm_num : (9 : ℤ) ≠ 0)
    have h2 : 0 ≤ idx₂.2.emod 9 := Int.emod_nonneg idx₂.2 (by norm_num : (9 : ℤ) ≠ 0)
    rwa [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] at h
  have hx_eq : idx₁.1 = idx₂.1 := coord_eq_of_emod_nine_and_abs_le_eight hmod1 hdx
  have hy_eq : idx₁.2 = idx₂.2 := coord_eq_of_emod_nine_and_abs_le_eight hmod2 hdy
  exact hne (Prod.ext hx_eq hy_eq)

/-- 81-class overlap bound: summing the clipped `D`-energies over any
finite family of `8I` squares on the `2r ℤ²` grid is bounded by `81 * macroLambda'`. -/
theorem sum_clipD_grid_le_81_macroLambda' {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {x₀ : Plane} (hx₀ : twice p x₀)
    (o e₁ e₂ z : Plane) {r : ℝ}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : inner ℝ e₁ e₂ = 0) (hr : 0 < r)
    (S : Finset (ℤ × ℤ)) :
    ∑ cell ∈ S, ∑ e ∈ ballEdges p hlf hcov z 30 (by norm_num),
      clipD (uReal p x₀) e (rotSquare (gridCenter o e₁ e₂ r cell) e₁ e₂ (8 * r)) ≤
      81 * macroLambda' p hlf hcov (uReal p x₀) z := by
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
  calc ∑ cell ∈ S, ∑ e ∈ E, clipD (uReal p x₀) e (K cell)
      = ∑ e ∈ E, ∑ cell ∈ S, clipD (uReal p x₀) e (K cell) := Finset.sum_comm
    _ ≤ ∑ e ∈ E, 81 * segD (uReal p x₀) e 0 e.ell := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [← Finset.sum_fiberwise_of_maps_to
          (t := (Finset.univ : Finset (Fin 9 × Fin 9)))
          (g := gridClass) (fun _ _ => Finset.mem_univ _)]
        calc ∑ c : Fin 9 × Fin 9,
              ∑ cell ∈ S.filter (fun cell => gridClass cell = c),
                clipD (uReal p x₀) e (K cell)
            ≤ ∑ _c : Fin 9 × Fin 9, segD (uReal p x₀) e 0 e.ell := by
              refine Finset.sum_le_sum fun c _ => ?_
              exact sum_clipD_disjoint_le hlf hcov hx₀ e
                (S.filter (fun cell => gridClass cell = c)) K
                (fun cell _ => hK_closed cell)
                (fun cell _ => hK_conv cell)
                (fun cell₁ h₁ cell₂ h₂ hne =>
                  disjoint_rotSquare_of_same_gridClass he₁ he₂ horth hr
                    ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) hne)
          _ = 81 * segD (uReal p x₀) e 0 e.ell := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              norm_num
    _ = 81 * macroLambda' p hlf hcov (uReal p x₀) z := by
        unfold macroLambda'; rw [Finset.mul_sum]

end FejesToth
