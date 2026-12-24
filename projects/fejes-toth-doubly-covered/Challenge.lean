module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.Path
public import Mathlib.Data.Finset.Basic

@[expose] public section

open scoped ENNReal

/-!
# Challenge Specification

Standalone statement surface for paths in the doubly covered region of an arbitrary
countable covering of `ℝ²` by closed unit disks (counted with multiplicity, with no
local finiteness hypothesis).

All three advertised theorems carry `sorry` placeholders and are checked against
`Solution.lean` by `lake comparator`.
-/

namespace FejesToth

universe u

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def twice {ι : Type u} (p : ι → Plane) (x : Plane) : Prop :=
  ∃ i j : ι, i ≠ j ∧ x ∈ Metric.closedBall (p i) 1 ∧
    x ∈ Metric.closedBall (p j) 1

def CountableMainStatement : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧
    ∀ p : ℕ → Plane,
      (∀ x : Plane, ∃ i : ℕ, x ∈ Metric.closedBall (p i) 1) →
      ∀ A B : Plane, twice p A → twice p B →
        ∃ γ : Path A B, (∀ t : unitInterval, twice p (γ t)) ∧
          eVariationOn (fun t : unitInterval => γ t) Set.univ ≤
            ENNReal.ofReal (Real.sqrt 2 * dist A B + K)

def singlyCovered (p : ℕ → Plane) (i : ℕ) (x : Plane) : Prop :=
  x ∈ Metric.closedBall (p i) 1 ∧ ∀ k : ℕ, k ≠ i → x ∉ Metric.closedBall (p k) 1

def singleRegion (p : ℕ → Plane) : Set Plane :=
  {x : Plane | ¬ twice p x}

def twiceRegion (p : ℕ → Plane) : Set Plane :=
  {x : Plane | twice p x}

def avoidFinset (p : ℕ → Plane) (F : Finset ℕ) : Set Plane :=
  {x : Plane | ∀ i ∈ F, ¬ singlyCovered p i x}

def avoidRange (p : ℕ → Plane) (n : ℕ) : Set Plane :=
  avoidFinset p (Finset.range n)

noncomputable def setIntrinsicDist (Z : Set Plane) (A B : Plane) : ℝ≥0∞ :=
  ⨅ (γ : Path A B) (_ : ∀ t : unitInterval, γ t ∈ Z),
    eVariationOn (fun t : unitInterval => γ t) Set.univ

def FiniteForbiddenBoundStatement : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ p : ℕ → Plane,
      (∀ x : Plane, ∃ i : ℕ, x ∈ Metric.closedBall (p i) 1) →
      ∀ F : Finset ℕ, ∀ P Q : Plane,
        P ∈ avoidFinset p F → Q ∈ avoidFinset p F →
        setIntrinsicDist (avoidFinset p F) P Q ≤
          ENNReal.ofReal (Real.sqrt 2 * dist P Q + C)

def IntrinsicDistLimitStatement : Prop :=
  ∀ p : ℕ → Plane,
    (∀ x : Plane, ∃ i : ℕ, x ∈ Metric.closedBall (p i) 1) →
    ∀ A B : Plane, twice p A → twice p B →
      setIntrinsicDist (twiceRegion p) A B =
        ⨆ n : ℕ, setIntrinsicDist (avoidRange p n) A B

/-- Theorem 1.1: Uniform linear path-length bound with optimal slope `√2` in the
doubly covered region `X` of any countable closed unit-disk covering of `ℝ²`. -/
theorem countable_main : CountableMainStatement := by
  sorry

/-- Theorem 1.3: Uniform sharp `√2`-bound on `Y_F` for every finite forbidden set `F`. -/
theorem finite_forbidden_bound : FiniteForbiddenBoundStatement := by
  sorry

/-- Theorem 1.4: Intrinsic distance limit `d_X(A, B) = sup_n d_{Y_n}(A, B)` in `[0, ∞]`. -/
theorem intrinsic_dist_limit : IntrinsicDistLimitStatement := by
  sorry

end FejesToth
