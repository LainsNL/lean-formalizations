module

public import FejesToth.Reference
public import Mathlib.Data.Finset.Basic

@[expose] public section

open scoped ENNReal

namespace FejesToth

/-- Exact target statement for arbitrary countable closed unit-disk coverings of `ℝ²`.
Note: `ℕ` starts at `0`, so `avoidRange p n` deletes `Finset.range n = {0, ..., n - 1}`
(corresponding to `{1, ..., n}` in 1-indexed mathematical text). -/
def CountableMainStatement : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧
    ∀ p : ℕ → Plane,
      (∀ x : Plane, ∃ i : ℕ, x ∈ Metric.closedBall (p i) 1) →
      ∀ A B : Plane, twice p A → twice p B →
        ∃ γ : Path A B, (∀ t : unitInterval, twice p (γ t)) ∧
          eVariationOn (fun t : unitInterval => γ t) Set.univ ≤
            ENNReal.ofReal (Real.sqrt 2 * dist A B + K)

/-- Point `x` is singly covered by disk `i` in the countable family `p`. -/
def singlyCovered (p : ℕ → Plane) (i : ℕ) (x : Plane) : Prop :=
  x ∈ Metric.closedBall (p i) 1 ∧ ∀ k : ℕ, k ≠ i → x ∉ Metric.closedBall (p k) 1

/-- The singly-covered region `S = ℝ² \ X`. -/
def singleRegion (p : ℕ → Plane) : Set Plane :=
  {x : Plane | ¬ twice p x}

/-- The doubly-covered region `X`. -/
def twiceRegion (p : ℕ → Plane) : Set Plane :=
  {x : Plane | twice p x}

/-- Domain `Y_F = ℝ² \ ⋃_{i ∈ F} S_i` obtained by deleting finitely many singly-covered pieces. -/
def avoidFinset (p : ℕ → Plane) (F : Finset ℕ) : Set Plane :=
  {x : Plane | ∀ i ∈ F, ¬ singlyCovered p i x}

/-- Domain `Y_n = Y_{Finset.range n}` (0-indexed: deletes `S_0, ..., S_{n-1}`). -/
def avoidRange (p : ℕ → Plane) (n : ℕ) : Set Plane :=
  avoidFinset p (Finset.range n)

/-- Intrinsic path distance inside an arbitrary subset `Z ⊆ ℝ²`, defined as the infimum
of total variation (`eVariationOn`) over all continuous paths `γ : Path A B` staying in `Z`. -/
noncomputable def setIntrinsicDist (Z : Set Plane) (A B : Plane) : ℝ≥0∞ :=
  ⨅ (γ : Path A B) (_ : ∀ t : unitInterval, γ t ∈ Z),
    eVariationOn (fun t : unitInterval => γ t) Set.univ

/-- Independent Theorem 1: Uniform sharp `√2`-bound on `Y_F` for all finite `F`,
with constant `C` quantified before `p` and `F`. -/
def FiniteForbiddenBoundStatement : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ p : ℕ → Plane,
      (∀ x : Plane, ∃ i : ℕ, x ∈ Metric.closedBall (p i) 1) →
      ∀ F : Finset ℕ, ∀ P Q : Plane,
        P ∈ avoidFinset p F → Q ∈ avoidFinset p F →
        setIntrinsicDist (avoidFinset p F) P Q ≤
          ENNReal.ofReal (Real.sqrt 2 * dist P Q + C)

/-- Independent Theorem 2: Intrinsic distance limit equality `d_X(A, B) = sup_n d_{Y_n}(A, B)`
in `ℝ≥0∞`, without assuming `d_X(A, B) < ∞` in advance. -/
def IntrinsicDistLimitStatement : Prop :=
  ∀ p : ℕ → Plane,
    (∀ x : Plane, ∃ i : ℕ, x ∈ Metric.closedBall (p i) 1) →
    ∀ A B : Plane, twice p A → twice p B →
      setIntrinsicDist (twiceRegion p) A B =
        ⨆ n : ℕ, setIntrinsicDist (avoidRange p n) A B

end FejesToth
