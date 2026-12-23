module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.Path

@[expose] public section

/-!
# Challenge Specification

Statement surface for Gábor Fejes Tóth's doubly covered region problem
(Oberwolfach Reports 8 (2011), Report 44/2011, Problem 11), the sharpness of the
asymptotic slope `√2` on the square lattice `√2 • ℤ²`, and an uncountable
non-locally-finite counterexample.

All advertised theorems carry `sorry` placeholders and are checked against
`Solution.lean` by `lake comparator`.
-/

namespace FejesToth

universe u

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def twice {ι : Type u} (p : ι → Plane) (x : Plane) : Prop :=
  ∃ i j : ι, i ≠ j ∧ x ∈ Metric.closedBall (p i) 1 ∧
    x ∈ Metric.closedBall (p j) 1

def MainStatement : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧
    ∀ (ι : Type u) (p : ι → Plane),
      LocallyFinite (fun i => Metric.closedBall (p i) 1) →
      (∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1) →
      ∀ A B : Plane, twice p A → twice p B →
        ∃ γ : Path A B, (∀ t : unitInterval, twice p (γ t)) ∧
          eVariationOn (fun t : unitInterval => γ t) Set.univ ≤
            ENNReal.ofReal (Real.sqrt 2 * dist A B + K)

/-- Theorem 1.1: Unconditional linear bound with optimal slope `√2` and absolute constant `K`. -/
theorem main : MainStatement.{u} := by
  sorry

namespace Remarks

def mkPlane (a b : ℝ) : Plane :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b]

abbrev NonLFIdx : Type := { c : Plane // c 0 < -1 ∨ 1 ≤ c 0 }

def nonLFCenters (i : NonLFIdx) : Plane := i.1

noncomputable def sqLattice (k : ℤ × ℤ) : Plane :=
  mkPlane (Real.sqrt 2 * (k.1 : ℝ)) (Real.sqrt 2 * (k.2 : ℝ))

noncomputable def sqNode (p : ℤ × ℤ) : Plane :=
  mkPlane (((p.1 : ℝ) + 1 / 2) * Real.sqrt 2) (((p.2 : ℝ) + 1 / 2) * Real.sqrt 2)

/-- Proposition 1.2 (covering): closed unit disks centered at `√2 • ℤ²` cover the plane. -/
theorem sqLattice_covers :
    ∀ x : Plane, ∃ k : ℤ × ℤ, x ∈ Metric.closedBall (sqLattice k) 1 := by
  sorry

/-- Proposition 1.2 (local finiteness): the `√2 • ℤ²` unit disk family is locally finite. -/
theorem sqLattice_locallyFinite :
    LocallyFinite (fun k : ℤ × ℤ => Metric.closedBall (sqLattice k) 1) := by
  sorry

/-- Proposition 1.2 (attainability): slope `√2` is attained for every `N : ℕ` on `√2 • ℤ²`. -/
theorem sqLattice_achieves_sqrt2 (N : ℕ) :
    dist (sqNode (0, 0)) (sqNode (N, N)) = 2 * (N : ℝ) ∧
    ∃ γ : Path (sqNode (0, 0)) (sqNode (N, N)),
      (∀ t : unitInterval, twice sqLattice (γ t)) ∧
      eVariationOn (fun t : unitInterval => γ t) Set.univ ≤
        ENNReal.ofReal (Real.sqrt 2 * dist (sqNode (0, 0)) (sqNode (N, N))) := by
  sorry

/-- Proposition 1.2 (lower bound): every path in `twice sqLattice` has length ≥ `√2 · dist`. -/
theorem sqLattice_path_lower_bound (N : ℕ)
    (γ : Path (sqNode (0, 0)) (sqNode (N, N)))
    (hγ : ∀ t : unitInterval, twice sqLattice (γ t)) :
    ENNReal.ofReal (Real.sqrt 2 * dist (sqNode (0, 0)) (sqNode (N, N))) ≤
      eVariationOn (fun t : unitInterval => γ t) Set.univ := by
  sorry

/-- Proposition 1.3 (disconnectedness): non-locally-finite cover with disconnected `twice`. -/
theorem non_locally_finite_counterexample :
    (∀ x : Plane, ∃ i : NonLFIdx, x ∈ Metric.closedBall (nonLFCenters i) 1) ∧
    (∀ x : Plane, twice nonLFCenters x ↔ x 0 ≠ 0) ∧
    (∀ A B : Plane, A 0 < 0 → 0 < B 0 →
      ¬ ∃ γ : Path A B, ∀ t : unitInterval, twice nonLFCenters (γ t)) := by
  sorry

/-- Proposition 1.3 (uncountability): the index set `NonLFIdx` is uncountable. -/
theorem nonLF_uncountable : Uncountable NonLFIdx := by
  sorry

/-- Proposition 1.3 (failure of local finiteness): `nonLFCenters` is not locally finite. -/
theorem nonLF_not_locallyFinite :
    ¬ LocallyFinite (fun i : NonLFIdx => Metric.closedBall (nonLFCenters i) 1) := by
  sorry

end Remarks

end FejesToth
