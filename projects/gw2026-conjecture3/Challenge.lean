module

@[expose] public section

/-!
# Advertised Statements: Even-Order Latin Squares with Pairwise-Intersecting Transversals and No Pinned Entry

Minimal, zero-Mathlib statement surface for the constructive proof strengthening
Ghafari–Wanless Conjecture 3 (`arXiv:2607.17547v1`) from `n ≥ 28` down to every
even integer `n ≥ 14`.

## Headline Results
1. `GW26.conjecture3`: Ghafari–Wanless Conjecture 3 (every even `n ≥ 28`).
2. `GW26.even_ge_16`: Two-family constructive theorem covering all even `n ≥ 16` with
   zero sporadic cases.
3. `GW26.even_ge_14`: Strongest gap-free theorem covering every even `n ≥ 14`.
4. `GW26.family_4k_ge16_exists`: Uniform `n = 4k` construction (`k ≥ 4`).
5. `GW26.family_4k2_ge18_exists`: Uniform `n = 4k + 2` construction (`k ≥ 4`).
6. `GW26.order_14_exists`: Explicit order-14 construction (`n = 14`).
-/

/-- Lean 4.36.0 `Init.Data.Function` provides `Injective` and `Surjective`
but not `Bijective`; define it with the standard definition and polymorphism. -/
def Function.Bijective {α : Sort _} {β : Sort _} (f : α → β) : Prop :=
  Function.Injective f ∧ Function.Surjective f

namespace GW26

def IsLatin (n : Nat) (L : Fin n → Fin n → Fin n) : Prop :=
  (∀ r : Fin n, Function.Bijective (fun c => L r c)) ∧
  (∀ c : Fin n, Function.Bijective (fun r => L r c))

def IsTransversal (n : Nat) (L : Fin n → Fin n → Fin n) (T : Fin n → Fin n) : Prop :=
  Function.Bijective T ∧ Function.Bijective (fun r => L r (T r))

def HasNoDisjointTransversals (n : Nat) (L : Fin n → Fin n → Fin n) : Prop :=
  ∀ T₁ T₂ : Fin n → Fin n, IsTransversal n L T₁ → IsTransversal n L T₂ →
    ∃ r : Fin n, T₁ r = T₂ r

def IsPinnedEntry (n : Nat) (L : Fin n → Fin n → Fin n) (r c : Fin n) : Prop :=
  (∃ T : Fin n → Fin n, IsTransversal n L T) ∧
  (∀ T : Fin n → Fin n, IsTransversal n L T → T r = c)

def HasNoPinnedEntry (n : Nat) (L : Fin n → Fin n → Fin n) : Prop :=
  ∀ r c : Fin n, ¬ IsPinnedEntry n L r c

def GoodLatinSquare (n : Nat) (L : Fin n → Fin n → Fin n) : Prop :=
  IsLatin n L ∧
  (∃ T : Fin n → Fin n, IsTransversal n L T) ∧
  HasNoDisjointTransversals n L ∧
  HasNoPinnedEntry n L

def Conjecture3 : Prop :=
  ∀ n : Nat, n ≥ 28 → n % 2 = 0 → ∃ L : Fin n → Fin n → Fin n, GoodLatinSquare n L

/-- Ghafari–Wanless Conjecture 3 (`arXiv:2607.17547v1`, Conjecture 3):
every even integer `n ≥ 28` admits a Latin square with at least one transversal,
no two disjoint transversals, and no pinned entry. -/
theorem conjecture3 : Conjecture3 := by sorry

/-- Unified two-family theorem (zero sporadic cases): every even integer `n ≥ 16`
admits a good Latin square. -/
theorem even_ge_16 :
    ∀ n : Nat, n ≥ 16 → n % 2 = 0 →
      ∃ L : Fin n → Fin n → Fin n, GoodLatinSquare n L := by sorry

/-- Strongest gap-free coverage theorem: every even integer `n ≥ 14` admits a
good Latin square. -/
theorem even_ge_14 :
    ∀ n : Nat, n ≥ 14 → n % 2 = 0 →
      ∃ L : Fin n → Fin n → Fin n, GoodLatinSquare n L := by sorry

/-- Uniform `n = 4k` (`k ≥ 4`) family with a 16-row parity-split affine cap. -/
theorem family_4k_ge16_exists :
    ∀ k : Nat, k ≥ 4 →
      ∃ L : Fin (4 * k) → Fin (4 * k) → Fin (4 * k), GoodLatinSquare (4 * k) L := by sorry

/-- Uniform `n = 4k + 2` (`k ≥ 4`) family with an 18-row shifted-interval affine cap. -/
theorem family_4k2_ge18_exists :
    ∀ k : Nat, k ≥ 4 →
      ∃ L : Fin (4 * k + 2) → Fin (4 * k + 2) → Fin (4 * k + 2), GoodLatinSquare (4 * k + 2) L := by sorry

/-- Explicit order-14 construction perturbing 5 rows (46 cells) of `Z_14`. -/
theorem order_14_exists :
    ∃ L : Fin 14 → Fin 14 → Fin 14, GoodLatinSquare 14 L := by sorry

end GW26
