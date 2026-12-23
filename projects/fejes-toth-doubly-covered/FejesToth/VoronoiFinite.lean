module

public import FejesToth.VoronoiDelaunay
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

namespace FejesToth

universe u

/-- For a locally finite family of unit closed balls, only finitely many sites lie
within distance `R + 2` of any center `z₀`. -/
lemma activeSitesSet_finite {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (z₀ : Plane) (R : ℝ) :
    { s ∈ sites p | dist s z₀ ≤ R + 2 }.Finite := by
  have hI : { i : ι |
      (Metric.closedBall (p i) 1 ∩ Metric.closedBall z₀ (max (R + 1) 0)).Nonempty }.Finite :=
    hlf.finite_nonempty_inter_compact (isCompact_closedBall z₀ (max (R + 1) 0))
  refine (hI.image p).subset ?_
  intro s ⟨hs, hd⟩
  obtain ⟨i, rfl⟩ := hs
  refine ⟨i, ?_, rfl⟩
  let r₀ : ℝ := max (R + 1) 0
  have hr₀_nonneg : 0 ≤ r₀ := le_max_right _ _
  have hr₀_le : R + 2 ≤ r₀ + 1 := by linarith [le_max_left (R + 1) 0]
  by_cases hle : dist (p i) z₀ ≤ r₀
  · exact ⟨p i, Metric.mem_closedBall_self (by norm_num), hle⟩
  · have hlt : r₀ < dist (p i) z₀ := lt_of_not_ge hle
    have hpos : 0 < dist (p i) z₀ := lt_of_le_of_lt hr₀_nonneg hlt
    let t : ℝ := r₀ / dist (p i) z₀
    have ht0 : 0 ≤ t := div_nonneg hr₀_nonneg (le_of_lt hpos)
    let w : Plane := z₀ + t • (p i - z₀)
    have hw_z0 : dist w z₀ = r₀ := by
      rw [dist_eq_norm]
      have hsub : w - z₀ = t • (p i - z₀) := by simp [w]
      rw [hsub, norm_smul, Real.norm_of_nonneg ht0, ← dist_eq_norm]
      exact div_mul_cancel₀ r₀ (ne_of_gt hpos)
    have hw_p : dist w (p i) ≤ 1 := by
      rw [dist_eq_norm]
      have hsub : w - p i = (t - 1) • (p i - z₀) := by
        simp [w, sub_smul]
        abel
      have ht1 : t - 1 ≤ 0 := by
        have : t ≤ 1 := (div_le_one hpos).mpr (le_of_lt hlt)
        linarith
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonpos ht1, ← dist_eq_norm]
      have hmul : -(t - 1) * dist (p i) z₀ = dist (p i) z₀ - r₀ := by
        dsimp [t]
        field_simp
        ring
      linarith
    exact ⟨w, hw_p, by rw [Metric.mem_closedBall, hw_z0]⟩

/-- The finite set of active sites within distance `R + 2` of `z₀`. -/
noncomputable def activeSitesInBall {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (_hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (z₀ : Plane) (R : ℝ) (_hR : 0 ≤ R) : Finset Plane :=
  (activeSitesSet_finite p hlf z₀ R).toFinset

/-- Membership characterization of `activeSitesInBall`. -/
@[simp]
lemma mem_activeSitesInBall {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (z₀ : Plane) (R : ℝ) (hR : 0 ≤ R) {s : Plane} :
    s ∈ activeSitesInBall p hlf hcov z₀ R hR ↔ s ∈ sites p ∧ dist s z₀ ≤ R + 2 := by
  simp [activeSitesInBall]

/-- Every `activeSitesInBall` is nonempty under a unit-disk covering. -/
lemma activeSitesInBall_nonempty {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (z₀ : Plane) (R : ℝ) (hR : 0 ≤ R) :
    (activeSitesInBall p hlf hcov z₀ R hR).Nonempty := by
  obtain ⟨i, hi⟩ := hcov z₀
  refine ⟨p i, (mem_activeSitesInBall p hlf hcov z₀ R hR).mpr ⟨⟨i, rfl⟩, ?_⟩⟩
  rw [Metric.mem_closedBall, dist_comm] at hi
  linarith

/-- Any site within distance `1` of a point `z ∈ closedBall z₀ R` lies in
`activeSitesInBall p hlf hcov z₀ R hR`. -/
lemma mem_activeSitesInBall_of_dist_le_one {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {z₀ z s : Plane} {R : ℝ} (hR : 0 ≤ R)
    (hz : z ∈ Metric.closedBall z₀ R) (hs : s ∈ sites p) (hd : dist z s ≤ 1) :
    s ∈ activeSitesInBall p hlf hcov z₀ R hR := by
  rw [mem_activeSitesInBall]
  refine ⟨hs, ?_⟩
  rw [Metric.mem_closedBall] at hz
  have htri : dist s z₀ ≤ dist s z + dist z z₀ := dist_triangle s z z₀
  rw [dist_comm s z] at htri
  linarith

/-- For every `z ∈ closedBall z₀ R`, a nearest site in `sites p` is attained inside
`activeSitesInBall p hlf hcov z₀ R hR` and has distance at most `1`. -/
theorem exists_nearest_site_in_activeSitesInBall {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {z₀ z : Plane} {R : ℝ} (hR : 0 ≤ R)
    (hz : z ∈ Metric.closedBall z₀ R) :
    ∃ s ∈ activeSitesInBall p hlf hcov z₀ R hR,
      dist z s ≤ 1 ∧ z ∈ voronoiCell (sites p) s := by
  let S := activeSitesInBall p hlf hcov z₀ R hR
  have hne : S.Nonempty := activeSitesInBall_nonempty p hlf hcov z₀ R hR
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image S (fun q => dist z q) hne
  obtain ⟨i, hi⟩ := hcov z
  rw [Metric.mem_closedBall] at hi
  have hpi_mem : p i ∈ S :=
    mem_activeSitesInBall_of_dist_le_one p hlf hcov hR hz ⟨i, rfl⟩ hi
  have hds_le_one : dist z s ≤ 1 := le_trans (hmin (p i) hpi_mem) hi
  refine ⟨s, hs, hds_le_one, ?_⟩
  intro q hq
  by_cases hqS : q ∈ S
  · exact hmin q hqS
  · have hq_gt : 1 < dist z q := by
      by_contra hnot
      exact hqS (mem_activeSitesInBall_of_dist_le_one p hlf hcov hR hz hq (le_of_not_gt hnot))
    linarith

/-- Nearest-site attainment on the entire plane: every point lies in some Voronoi cell
at distance at most `1` from its site. -/
theorem exists_nearest_site {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (z : Plane) :
    ∃ s ∈ sites p, dist z s ≤ 1 ∧ z ∈ voronoiCell (sites p) s := by
  obtain ⟨s, hs, hd, hv⟩ :=
    exists_nearest_site_in_activeSitesInBall p hlf hcov le_rfl (Metric.mem_closedBall_self le_rfl)
  exact ⟨s, ((mem_activeSitesInBall p hlf hcov z 0 le_rfl).mp hs).1, hd, hv⟩

/-- Voronoi cells cover the entire plane. -/
theorem iUnion_voronoiCell_eq_univ {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1) :
    ⋃ s ∈ sites p, voronoiCell (sites p) s = Set.univ := by
  ext z
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨s, hs, _, hv⟩ := exists_nearest_site p hlf hcov z
  exact ⟨s, hs, hv⟩

/-- On `closedBall z₀ R`, the convex potential `V (sites p)` equals the finite maximum
of the affine terms over `activeSitesInBall p hlf hcov z₀ R hR`. -/
theorem V_eq_finset_sup' {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (z₀ : Plane) (R : ℝ) (hR : 0 ≤ R) {z : Plane}
    (hz : z ∈ Metric.closedBall z₀ R) :
    V (sites p) z =
      (activeSitesInBall p hlf hcov z₀ R hR).sup'
        (activeSitesInBall_nonempty p hlf hcov z₀ R hR)
        (fun s => inner ℝ s z - ‖s‖ ^ 2 / 2) := by
  let S := activeSitesInBall p hlf hcov z₀ R hR
  have hne : S.Nonempty := activeSitesInBall_nonempty p hlf hcov z₀ R hR
  apply le_antisymm
  · have hS_nonempty : (sites p).Nonempty := by
      obtain ⟨i, _⟩ := hcov 0
      exact ⟨p i, ⟨i, rfl⟩⟩
    have : Nonempty (sites p) := hS_nonempty.to_subtype
    apply ciSup_le
    intro s
    by_cases hsS : (s : Plane) ∈ S
    · exact Finset.le_sup' (fun q => inner ℝ q z - ‖q‖ ^ 2 / 2) hsS
    · have hgt : 1 < dist z (s : Plane) := by
        by_contra hnot
        exact hsS (mem_activeSitesInBall_of_dist_le_one p hlf hcov hR hz s.property
          (le_of_not_gt hnot))
      have hsq_gt : 1 < ‖z - (s : Plane)‖ ^ 2 := by
        rw [← dist_eq_norm]
        nlinarith [dist_nonneg (x := z) (y := (s : Plane))]
      obtain ⟨i, hi⟩ := hcov z
      rw [Metric.mem_closedBall] at hi
      have hpiS : p i ∈ S :=
        mem_activeSitesInBall_of_dist_le_one p hlf hcov hR hz ⟨i, rfl⟩ hi
      have hsq_pi : ‖z - p i‖ ^ 2 ≤ 1 := by
        rw [← dist_eq_norm]
        nlinarith [dist_nonneg (x := z) (y := p i)]
      have hle_sup : inner ℝ (p i) z - ‖p i‖ ^ 2 / 2 ≤
          S.sup' hne (fun q => inner ℝ q z - ‖q‖ ^ 2 / 2) :=
        Finset.le_sup' (fun q => inner ℝ q z - ‖q‖ ^ 2 / 2) hpiS
      rw [inner_sub_half_norm_sq_eq (s : Plane) z]
      rw [inner_sub_half_norm_sq_eq (p i) z] at hle_sup
      linarith
  · apply Finset.sup'_le
    intro s hs
    exact le_ciSup (V_bddAbove (sites p) z)
      ⟨s, ((mem_activeSitesInBall p hlf hcov z₀ R hR).mp hs).1⟩

/-- On every Voronoi cell `voronoiCell (sites p) s`, the potential `V (sites p)`
equals the affine function `inner ℝ s z - ‖s‖ ^ 2 / 2`. -/
theorem V_eq_affine_on_voronoiCell {ι : Type u} (p : ι → Plane)
    (_hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (_hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {s z : Plane} (hs : s ∈ sites p) (hz : z ∈ voronoiCell (sites p) s) :
    V (sites p) z = inner ℝ s z - ‖s‖ ^ 2 / 2 := by
  have : Nonempty (sites p) := ⟨⟨s, hs⟩⟩
  apply le_antisymm
  · apply ciSup_le
    intro q
    have hsq : ‖z - s‖ ^ 2 ≤ ‖z - (q : Plane)‖ ^ 2 := by
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact pow_le_pow_left₀ dist_nonneg (hz q q.property) 2
    rw [inner_sub_half_norm_sq_eq (q : Plane) z, inner_sub_half_norm_sq_eq s z]
    linarith
  · exact le_ciSup (V_bddAbove (sites p) z) ⟨s, hs⟩

/-- `V (sites p)` is locally bounded on every closed ball. -/
theorem V_locallyBounded {ι : Type u} (p : ι → Plane)
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (z₀ : Plane) (R : ℝ) (_hR : 0 ≤ R) :
    ∃ M : ℝ, ∀ z ∈ Metric.closedBall z₀ R, |V (sites p) z| ≤ M := by
  refine ⟨(‖z₀‖ + R) ^ 2 / 2 + 1 / 2, ?_⟩
  intro z hz
  have hS_ne : (sites p).Nonempty := by
    obtain ⟨i, _⟩ := hcov 0
    exact ⟨p i, ⟨i, rfl⟩⟩
  have hup : V (sites p) z ≤ ‖z‖ ^ 2 / 2 := V_le_half_norm_sq hS_ne z
  have hlow : ‖z‖ ^ 2 / 2 - 1 / 2 ≤ V (sites p) z := by
    obtain ⟨i, hi⟩ := hcov z
    exact half_norm_sq_sub_half_le_V ⟨p i, ⟨i, rfl⟩, Metric.mem_closedBall.mp hi⟩
  have hnorm : ‖z‖ ≤ ‖z₀‖ + R := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have := norm_add_le (z - z₀) z₀
    have hadd : z - z₀ + z₀ = z := sub_add_cancel z z₀
    rw [hadd] at this
    linarith
  have hnorm_sq : ‖z‖ ^ 2 ≤ (‖z₀‖ + R) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg z) hnorm 2
  rw [abs_le]
  constructor <;> linarith [sq_nonneg ‖z‖, sq_nonneg (‖z₀‖ + R)]

/-- A finite `Finset.sup'` of continuous real-valued functions is continuous. -/
private lemma continuous_finset_sup' {α β : Type*} [TopologicalSpace α]
    (S : Finset β) (hS : S.Nonempty) (f : β → α → ℝ)
    (hf : ∀ b ∈ S, Continuous (f b)) :
    Continuous (fun x => S.sup' hS (fun b => f b x)) := by
  induction S using Finset.cons_induction with
  | empty => exact (Finset.not_nonempty_empty hS).elim
  | cons a s ha ih =>
    by_cases hs : s.Nonempty
    · have hfn : (fun x => (Finset.cons a s ha).sup' hS (fun b => f b x)) =
          fun x => max (f a x) (s.sup' hs (fun b => f b x)) := by
        ext x
        exact Finset.sup'_cons hs (fun b => f b x)
      rw [hfn]
      exact (hf a (Finset.mem_cons_self a s)).max
        (ih hs (fun b hb => hf b (Finset.mem_cons_of_mem hb)))
    · have hs_empty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst hs_empty
      have hfn : (fun x => (Finset.cons a ∅ ha).sup' hS (fun b => f b x)) = f a := by
        ext x
        simp
      rw [hfn]
      exact hf a (Finset.mem_cons_self a ∅)

/-- `V (sites p)` is continuous on the entire plane. -/
theorem V_continuous {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1) :
    Continuous (V (sites p)) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  let S := activeSitesInBall p hlf hcov z₀ 1 (by norm_num)
  have hne : S.Nonempty := activeSitesInBall_nonempty p hlf hcov z₀ 1 (by norm_num)
  let g : Plane → ℝ := fun z => S.sup' hne (fun s => inner ℝ s z - ‖s‖ ^ 2 / 2)
  have hg_cont : Continuous g :=
    continuous_finset_sup' S hne (fun s z => inner ℝ s z - ‖s‖ ^ 2 / 2)
      (fun s _ => (continuous_const.inner continuous_id).sub continuous_const)
  have heq : V (sites p) =ᶠ[nhds z₀] g := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ zero_lt_one) ?_
    intro z hz
    exact V_eq_finset_sup' p hlf hcov z₀ 1 (by norm_num) (Metric.ball_subset_closedBall hz)
  exact hg_cont.continuousAt.congr heq.symm

/-- `V (sites p)` is convex on the entire plane. -/
theorem V_convexOn {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1) :
    ConvexOn ℝ Set.univ (V (sites p)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  obtain ⟨s, hs, _, hv⟩ := exists_nearest_site p hlf hcov (a • x + b • y)
  rw [V_eq_affine_on_voronoiCell p hlf hcov hs hv]
  have hx : inner ℝ s x - ‖s‖ ^ 2 / 2 ≤ V (sites p) x :=
    le_ciSup (V_bddAbove (sites p) x) ⟨s, hs⟩
  have hy : inner ℝ s y - ‖s‖ ^ 2 / 2 ≤ V (sites p) y :=
    le_ciSup (V_bddAbove (sites p) y) ⟨s, hs⟩
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  simp only [smul_eq_mul]
  nlinarith

/-- Every Voronoi cell is a finite intersection of closed half-spaces determined by
`activeSitesInBall p hlf hcov s 1 (by norm_num)`. -/
theorem voronoiCell_eq_finset_iInter {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {s : Plane} (_hs : s ∈ sites p) :
    voronoiCell (sites p) s =
      ⋂ q ∈ activeSitesInBall p hlf hcov s 1 (by norm_num),
        { z : Plane | dist z s ≤ dist z q } := by
  let S := activeSitesInBall p hlf hcov s 1 (by norm_num)
  ext z
  simp only [voronoiCell, Set.mem_ofPred_eq, Set.mem_iInter]
  constructor
  · intro hz q hq
    exact hz q ((mem_activeSitesInBall p hlf hcov s 1 (by norm_num)).mp hq).1
  · intro hz
    have hdz_le_one : dist z s ≤ 1 := by
      by_contra hgt
      have hdz_gt : 1 < dist z s := lt_of_not_ge hgt
      let δ : ℝ := min (dist z s - 1) 1
      have hδ_pos : 0 < δ := lt_min (by linarith) zero_lt_one
      have hδ_le1 : δ ≤ dist z s - 1 := min_le_left _ _
      have hδ_le2 : δ ≤ 1 := min_le_right _ _
      let t : ℝ := (1 + δ) / dist z s
      have hds_pos : 0 < dist z s := by linarith
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hds_pos)
      let w : Plane := s + t • (z - s)
      have hw_s : dist w s = 1 + δ := by
        rw [dist_eq_norm]
        have hsub : w - s = t • (z - s) := by simp [w]
        rw [hsub, norm_smul, Real.norm_of_nonneg ht0, ← dist_eq_norm]
        exact div_mul_cancel₀ (1 + δ) (ne_of_gt hds_pos)
      have hw_z : dist z w = dist z s - (1 + δ) := by
        rw [dist_eq_norm]
        have hsub : z - w = (1 - t) • (z - s) := by
          simp [w, sub_smul]
          abel
        have h1t : 0 ≤ 1 - t := by
          dsimp [t]
          have : (1 + δ) / dist z s ≤ 1 := (div_le_one hds_pos).mpr (by linarith)
          linarith
        rw [hsub, norm_smul, Real.norm_of_nonneg h1t, ← dist_eq_norm]
        dsimp [t]
        field_simp
      obtain ⟨i, hi⟩ := hcov w
      rw [Metric.mem_closedBall] at hi
      have hpiS : p i ∈ S := by
        rw [mem_activeSitesInBall]
        refine ⟨⟨i, rfl⟩, ?_⟩
        have htri : dist (p i) s ≤ dist (p i) w + dist w s := dist_triangle (p i) w s
        rw [dist_comm (p i) w] at htri
        linarith
      have hzpi : dist z s ≤ dist z (p i) := hz (p i) hpiS
      have htri : dist z (p i) ≤ dist z w + dist w (p i) := dist_triangle z w (p i)
      linarith
    intro q hq
    by_cases hqS : q ∈ S
    · exact hz q hqS
    · have hq_gt : 3 < dist q s := by
        by_contra hnot
        have : dist q s ≤ (1 : ℝ) + 2 := by linarith
        exact hqS ((mem_activeSitesInBall p hlf hcov s 1 (by norm_num)).mpr ⟨hq, this⟩)
      have htri : dist q s ≤ dist q z + dist z s := dist_triangle q z s
      rw [dist_comm q z] at htri
      linarith

/-- The finite set of nearest sites to `c` (all sites achieving the minimum distance `R_c`).
Supports arbitrary vertex degree (no general-position assumption). -/
noncomputable def nearestSites {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (c : Plane) : Finset Plane := by
  classical
  exact (activeSitesInBall p hlf hcov c 0 le_rfl).filter
    (fun s => ∀ q ∈ sites p, dist c s ≤ dist c q)

/-- Membership characterization of `nearestSites`. -/
@[simp]
lemma mem_nearestSites {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (c : Plane) {s : Plane} :
    s ∈ nearestSites p hlf hcov c ↔ s ∈ sites p ∧ c ∈ voronoiCell (sites p) s := by
  classical
  constructor
  · intro hs
    have hmem := Finset.mem_filter.mp hs
    exact ⟨((mem_activeSitesInBall p hlf hcov c 0 le_rfl).mp hmem.1).1, hmem.2⟩
  · rintro ⟨hs, hv⟩
    have hle : dist c s ≤ 1 := by
      have := voronoiCell_subset_closedBall p s hcov hv
      rwa [Metric.mem_closedBall] at this
    refine Finset.mem_filter.mpr ⟨?_, hv⟩
    exact mem_activeSitesInBall_of_dist_le_one p hlf hcov le_rfl
      (Metric.mem_closedBall_self le_rfl) hs hle

/-- Every point `c : Plane` has a nonempty finite set of nearest sites. -/
lemma nearestSites_nonempty {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (c : Plane) :
    (nearestSites p hlf hcov c).Nonempty := by
  obtain ⟨s, hs, _, hv⟩ := exists_nearest_site p hlf hcov c
  exact ⟨s, (mem_nearestSites p hlf hcov c).mpr ⟨hs, hv⟩⟩

/-- All nearest sites of `c` are cocircular on a sphere `Metric.sphere c R_c`
with `0 ≤ R_c ≤ 1`. -/
theorem nearestSites_subset_sphere {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (c : Plane) :
    ∃ R_c : ℝ, 0 ≤ R_c ∧ R_c ≤ 1 ∧
      (nearestSites p hlf hcov c : Set Plane) ⊆ Metric.sphere c R_c := by
  obtain ⟨s₀, hs₀, hds₀, hv₀⟩ := exists_nearest_site p hlf hcov c
  refine ⟨dist c s₀, dist_nonneg, hds₀, ?_⟩
  intro s hs
  obtain ⟨hs_site, hvs⟩ := (mem_nearestSites p hlf hcov c).mp hs
  rw [Metric.mem_sphere, dist_comm]
  exact le_antisymm (hvs s₀ hs₀) (hv₀ s hs_site)

/-- The dual polygon (Delaunay cell) at `c`, defined as the convex hull of its
nearest sites. -/
noncomputable def dualPolygon {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (c : Plane) : Set Plane :=
  convexHull ℝ (nearestSites p hlf hcov c : Set Plane)

/-- The dual polygon at `c` is convex. -/
theorem dualPolygon_convex {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (c : Plane) :
    Convex ℝ (dualPolygon p hlf hcov c) :=
  convex_convexHull ℝ _

/-- The dual polygon at `c` is compact. -/
theorem dualPolygon_isCompact {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (c : Plane) :
    IsCompact (dualPolygon p hlf hcov c) :=
  Set.Finite.isCompact_convexHull (𝕜 := ℝ) (nearestSites p hlf hcov c).finite_toSet

/-- The dual polygon at `c` lies inside `closedBall c R_c ⊆ closedBall c 1`. -/
theorem dualPolygon_subset_closedBall {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (c : Plane) :
    ∃ R_c : ℝ, 0 ≤ R_c ∧ R_c ≤ 1 ∧
      dualPolygon p hlf hcov c ⊆ Metric.closedBall c R_c ∧
      Metric.closedBall c R_c ⊆ Metric.closedBall c 1 := by
  obtain ⟨R_c, hR0, hR1, hsphere⟩ := nearestSites_subset_sphere p hlf hcov c
  refine ⟨R_c, hR0, hR1, ?_, Metric.closedBall_subset_closedBall hR1⟩
  apply convexHull_min
  · exact hsphere.trans Metric.sphere_subset_closedBall
  · exact convex_closedBall c R_c

end FejesToth
