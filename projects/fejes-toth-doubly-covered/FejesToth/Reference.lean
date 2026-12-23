module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.Path

@[expose] public section

namespace FejesToth
universe u

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def twice {ι : Type u} (p : ι → Plane) (x : Plane) : Prop :=
  ∃ i j : ι, i ≠ j ∧ x ∈ Metric.closedBall (p i) 1 ∧
    x ∈ Metric.closedBall (p j) 1

/-- The target proposition. Its definition alone provides no proof. -/
def MainStatement : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧
    ∀ (ι : Type u) (p : ι → Plane),
      LocallyFinite (fun i => Metric.closedBall (p i) 1) →
      (∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1) →
      ∀ A B : Plane, twice p A → twice p B →
        ∃ γ : Path A B, (∀ t : unitInterval, twice p (γ t)) ∧
          eVariationOn (fun t : unitInterval => γ t) Set.univ ≤
            ENNReal.ofReal (Real.sqrt 2 * dist A B + K)

theorem rectifiable_of_bound {A B : Plane} {γ : Path A B} {L : ℝ}
    (h : eVariationOn (fun t : unitInterval => γ t) Set.univ ≤ ENNReal.ofReal L) :
    BoundedVariationOn (fun t : unitInterval => γ t) Set.univ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top h

end FejesToth
