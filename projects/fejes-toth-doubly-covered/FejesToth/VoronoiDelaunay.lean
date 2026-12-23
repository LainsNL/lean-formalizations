module

public import FejesToth.Reference
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace FejesToth

universe u

/-- The deduplicated set of disk centers (sites). -/
def sites {ι : Type u} (p : ι → Plane) : Set Plane := Set.range p

/-- The closed Voronoi cell of a site `s` with respect to a site set `S`. -/
def voronoiCell (S : Set Plane) (s : Plane) : Set Plane :=
  { z : Plane | ∀ q ∈ S, dist z s ≤ dist z q }

/-- Completing the square for the affine Voronoi potential term. -/
lemma inner_sub_half_norm_sq_eq (s z : Plane) :
    inner ℝ s z - ‖s‖ ^ 2 / 2 = ‖z‖ ^ 2 / 2 - ‖z - s‖ ^ 2 / 2 := by
  have h1 : ‖z - s‖ ^ 2 = ‖z‖ ^ 2 - 2 * inner ℝ z s + ‖s‖ ^ 2 :=
    norm_sub_sq_real z s
  have h2 : inner ℝ s z = inner ℝ z s := real_inner_comm z s
  linarith

/-- Distance comparison is equivalent to a linear half-space inequality. -/
lemma dist_le_iff_inner_le (z s q : Plane) :
    dist z s ≤ dist z q ↔ inner ℝ (q - s) z ≤ (‖q‖ ^ 2 - ‖s‖ ^ 2) / 2 := by
  have hsq : dist z s ≤ dist z q ↔ dist z s ^ 2 ≤ dist z q ^ 2 :=
    ⟨fun h => pow_le_pow_left₀ dist_nonneg h 2,
     fun h => by nlinarith [dist_nonneg (x := z) (y := s), dist_nonneg (x := z) (y := q)]⟩
  rw [hsq, dist_eq_norm, dist_eq_norm,
    norm_sub_sq_real z s, norm_sub_sq_real z q, inner_sub_left,
    real_inner_comm z q, real_inner_comm z s]
  constructor <;> intro h <;> linarith

/-- Every Voronoi cell is convex. -/
theorem voronoiCell_convex (S : Set Plane) (s : Plane) :
    Convex ℝ (voronoiCell S s) := by
  intro x hx y hy a b ha hb hab q hq
  rw [dist_le_iff_inner_le]
  have hx' : inner ℝ (q - s) x ≤ (‖q‖ ^ 2 - ‖s‖ ^ 2) / 2 :=
    (dist_le_iff_inner_le x s q).mp (hx q hq)
  have hy' : inner ℝ (q - s) y ≤ (‖q‖ ^ 2 - ‖s‖ ^ 2) / 2 :=
    (dist_le_iff_inner_le y s q).mp (hy q hq)
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  nlinarith

/-- Under a unit-disk covering of the plane, every Voronoi cell lies in the
unit closed ball centered at its site. -/
theorem voronoiCell_subset_closedBall {ι : Type u} (p : ι → Plane) (s : Plane)
    (hcover : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1) :
    voronoiCell (sites p) s ⊆ Metric.closedBall s 1 := by
  intro z hz
  obtain ⟨i, hi⟩ := hcover z
  rw [Metric.mem_closedBall] at hi ⊢
  exact le_trans (hz (p i) ⟨i, rfl⟩) hi

/-- The intersection of Voronoi cells of two distinct sites lies in the
doubly covered region `twice p`. -/
theorem voronoiEdge_subset_twice {ι : Type u} (p : ι → Plane) {s₁ s₂ : Plane}
    (h₁ : s₁ ∈ sites p) (h₂ : s₂ ∈ sites p) (hne : s₁ ≠ s₂)
    (hcover : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1) :
    voronoiCell (sites p) s₁ ∩ voronoiCell (sites p) s₂ ⊆ {z | twice p z} := by
  intro z ⟨hz₁, hz₂⟩
  obtain ⟨i, rfl⟩ := h₁
  obtain ⟨j, rfl⟩ := h₂
  have hij : i ≠ j := fun h => hne (congrArg p h)
  exact ⟨i, j, hij,
    voronoiCell_subset_closedBall p (p i) hcover hz₁,
    voronoiCell_subset_closedBall p (p j) hcover hz₂⟩

/-- Piecewise-affine convex potential associated with a site set `S`. -/
noncomputable def V (S : Set Plane) (z : Plane) : ℝ :=
  ⨆ s : S, inner ℝ (s : Plane) z - ‖(s : Plane)‖ ^ 2 / 2

/-- Legendre dual of `V S`. -/
noncomputable def Q (S : Set Plane) (z : Plane) : ℝ :=
  ⨆ y : Plane, inner ℝ z y - V S y

/-- Remainder potential `E S z = Q S z - ‖z‖² / 2`. -/
noncomputable def E (S : Set Plane) (z : Plane) : ℝ :=
  Q S z - ‖z‖ ^ 2 / 2

/-- The family defining `V S z` is always bounded above by `‖z‖² / 2`. -/
lemma V_bddAbove (S : Set Plane) (z : Plane) :
    BddAbove (Set.range (fun s : S => inner ℝ (s : Plane) z - ‖(s : Plane)‖ ^ 2 / 2)) := by
  refine ⟨‖z‖ ^ 2 / 2, ?_⟩
  rintro _ ⟨s, rfl⟩
  dsimp only
  rw [inner_sub_half_norm_sq_eq]
  linarith [sq_nonneg ‖z - (s : Plane)‖]

/-- For a nonempty site set, `V S z ≤ ‖z‖² / 2`. -/
lemma V_le_half_norm_sq {S : Set Plane} (hS : S.Nonempty) (z : Plane) :
    V S z ≤ ‖z‖ ^ 2 / 2 := by
  haveI : Nonempty S := hS.to_subtype
  apply ciSup_le
  intro s
  rw [inner_sub_half_norm_sq_eq]
  linarith [sq_nonneg ‖z - (s : Plane)‖]

/-- If `y` lies within distance `1` of some site in `S`, then
`‖y‖² / 2 - 1 / 2 ≤ V S y`. -/
lemma half_norm_sq_sub_half_le_V {S : Set Plane} {y : Plane}
    (hcov : ∃ s ∈ S, dist y s ≤ 1) :
    ‖y‖ ^ 2 / 2 - 1 / 2 ≤ V S y := by
  obtain ⟨s, hs, hd⟩ := hcov
  have hsq : ‖y - s‖ ^ 2 ≤ 1 := by
    rw [← dist_eq_norm]
    nlinarith [dist_nonneg (x := y) (y := s)]
  have hle : inner ℝ s y - ‖s‖ ^ 2 / 2 ≤ V S y :=
    le_ciSup (V_bddAbove S y) ⟨s, hs⟩
  rw [inner_sub_half_norm_sq_eq] at hle
  linarith

/-- Under a unit-disk covering by `S`, the family defining `Q S z` is bounded above
by `‖z‖² / 2 + 1 / 2`. -/
lemma Q_bddAbove {S : Set Plane}
    (hcover : ∀ y : Plane, ∃ s ∈ S, dist y s ≤ 1) (z : Plane) :
    BddAbove (Set.range (fun y : Plane => inner ℝ z y - V S y)) := by
  refine ⟨‖z‖ ^ 2 / 2 + 1 / 2, ?_⟩
  rintro _ ⟨y, rfl⟩
  have hV : ‖y‖ ^ 2 / 2 - 1 / 2 ≤ V S y :=
    half_norm_sq_sub_half_le_V (hcover y)
  have hid : inner ℝ y z - ‖y‖ ^ 2 / 2 = ‖z‖ ^ 2 / 2 - ‖z - y‖ ^ 2 / 2 :=
    inner_sub_half_norm_sq_eq y z
  have hcomm : inner ℝ z y = inner ℝ y z := real_inner_comm y z
  linarith [sq_nonneg ‖z - y‖]

/-- Under a unit-disk covering by `S`, `Q S z ≤ ‖z‖² / 2 + 1 / 2`. -/
lemma Q_le_half_norm_sq_add_half {S : Set Plane}
    (hcover : ∀ y : Plane, ∃ s ∈ S, dist y s ≤ 1) (z : Plane) :
    Q S z ≤ ‖z‖ ^ 2 / 2 + 1 / 2 := by
  apply ciSup_le
  intro y
  have hV : ‖y‖ ^ 2 / 2 - 1 / 2 ≤ V S y :=
    half_norm_sq_sub_half_le_V (hcover y)
  have hid : inner ℝ y z - ‖y‖ ^ 2 / 2 = ‖z‖ ^ 2 / 2 - ‖z - y‖ ^ 2 / 2 :=
    inner_sub_half_norm_sq_eq y z
  have hcomm : inner ℝ z y = inner ℝ y z := real_inner_comm y z
  linarith [sq_nonneg ‖z - y‖]

/-- Under a unit-disk covering by `S`, `E S z ≥ 0`. -/
theorem E_nonneg {S : Set Plane}
    (hcover : ∀ y : Plane, ∃ s ∈ S, dist y s ≤ 1) (z : Plane) :
    0 ≤ E S z := by
  obtain ⟨s, hs, _⟩ := hcover 0
  have hS : S.Nonempty := ⟨s, hs⟩
  have hVz : V S z ≤ ‖z‖ ^ 2 / 2 := V_le_half_norm_sq hS z
  have hle : inner ℝ z z - V S z ≤ Q S z :=
    le_ciSup (Q_bddAbove hcover z) z
  have hself : inner ℝ z z = ‖z‖ ^ 2 := real_inner_self_eq_norm_sq z
  unfold E
  linarith

/-- Under a unit-disk covering by `S`, `E S z ≤ 1 / 2`. -/
theorem E_le_half {S : Set Plane}
    (hcover : ∀ y : Plane, ∃ s ∈ S, dist y s ≤ 1) (z : Plane) :
    E S z ≤ 1 / 2 := by
  unfold E
  linarith [Q_le_half_norm_sq_add_half hcover z]

end FejesToth
