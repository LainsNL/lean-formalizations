module

public import GW26.Spec
public import GW26.Family4k16
public import GW26.Family4k2_18
public import GW26.Order14

@[expose] public section

namespace GW26

/-- **Ghafari–Wanless Conjecture 3** (`arXiv:2607.17547v1`, Conjecture 3):
For every even integer `n ≥ 28`, there exists a Latin square `L` of order `n`
that has at least one transversal, no two disjoint transversals, and no pinned entry.

Assembled constructively (axioms `[propext, Quot.sound]`, zero `Classical.choice`,
zero sporadic cases) from two branchless infinite families:
- `family_4k_ge16_exists` (covering all `n = 4 * k` with `k ≥ 4`, i.e., `n ≥ 16`), and
- `family_4k2_ge18_exists` (covering all `n = 4 * k + 2` with `k ≥ 4`, i.e., `n ≥ 18`). -/
theorem conjecture3 : Conjecture3 := by
  intro n hge heven
  by_cases h4 : n % 4 = 0
  · have heq : n = 4 * (n / 4) := by omega
    rw [heq]
    exact family_4k_ge16_exists (n / 4) (by omega)
  · have heq : n = 4 * (n / 4) + 2 := by omega
    rw [heq]
    exact family_4k2_ge18_exists (n / 4) (by omega)

/-- **Unified two-family theorem (zero sporadic cases)**: every even integer `n ≥ 16`
admits a good Latin square, witnessed by `family_4k_ge16_exists` (`4k ≥ 16`) and
`family_4k2_ge18_exists` (`4k + 2 ≥ 18`). -/
theorem even_ge_16 :
    ∀ n : Nat, n ≥ 16 → n % 2 = 0 →
      ∃ L : Fin n → Fin n → Fin n, GoodLatinSquare n L := by
  intro n hge heven
  by_cases h4 : n % 4 = 0
  · have heq : n = 4 * (n / 4) := by omega
    rw [heq]
    exact family_4k_ge16_exists (n / 4) (by omega)
  · have heq : n = 4 * (n / 4) + 2 := by omega
    rw [heq]
    exact family_4k2_ge18_exists (n / 4) (by omega)

/-- **Strongest gap-free coverage theorem**: every even integer `n ≥ 14` admits a Latin square
with at least one transversal, no two disjoint transversals, and no pinned entry
(two branchless infinite families covering all even `n ≥ 16`, plus the minimal 5-row
sporadic square `Order14.L14` at `n = 14`; axioms `[propext, Quot.sound]` only). -/
theorem even_ge_14 :
    ∀ n : Nat, n ≥ 14 → n % 2 = 0 →
      ∃ L : Fin n → Fin n → Fin n, GoodLatinSquare n L := by
  intro n hge heven
  by_cases h14 : n = 14
  · subst h14; exact order_14_exists
  · exact even_ge_16 n (by omega) heven

/-- Individual order specialization `n = 16` (`k = 4` instance of `family_4k_ge16_exists`). -/
theorem order_16_exists :
    ∃ L : Fin 16 → Fin 16 → Fin 16, GoodLatinSquare 16 L :=
  family_4k_ge16_exists 4 (by omega)

/-- Individual order specialization `n = 18` (`k = 4` instance of `family_4k2_ge18_exists`). -/
theorem order_18_exists :
    ∃ L : Fin 18 → Fin 18 → Fin 18, GoodLatinSquare 18 L :=
  family_4k2_ge18_exists 4 (by omega)

/-- Individual order specialization `n = 20` (`k = 5` instance of `family_4k_ge16_exists`). -/
theorem order_20_exists :
    ∃ L : Fin 20 → Fin 20 → Fin 20, GoodLatinSquare 20 L :=
  family_4k_ge16_exists 5 (by omega)

/-- Order specialization: order `n = 22` (`k = 5` instance of `family_4k2_ge18_exists`). -/
theorem order_22_exists :
    ∃ L : Fin 22 → Fin 22 → Fin 22, GoodLatinSquare 22 L :=
  family_4k2_ge18_exists 5 (by omega)

/-- Order specialization: order `n = 24` (`k = 6` instance of `family_4k_ge16_exists`). -/
theorem order_24_exists :
    ∃ L : Fin 24 → Fin 24 → Fin 24, GoodLatinSquare 24 L :=
  family_4k_ge16_exists 6 (by omega)

/-- Order specialization: order `n = 26` (`k = 6` instance of `family_4k2_ge18_exists`). -/
theorem order_26_exists :
    ∃ L : Fin 26 → Fin 26 → Fin 26, GoodLatinSquare 26 L :=
  family_4k2_ge18_exists 6 (by omega)

/-- Convenience specialization: every even `n ≥ 22` except `n = 24`. -/
theorem even_ge_22_ne_24 :
    ∀ n : Nat, n ≥ 22 → n ≠ 24 → n % 2 = 0 →
      ∃ L : Fin n → Fin n → Fin n, GoodLatinSquare n L := by
  intro n hge _ heven
  exact even_ge_16 n (by omega) heven

/-- Convenience specialization: every even integer `n ≥ 22`. -/
theorem even_ge_22 :
    ∀ n : Nat, n ≥ 22 → n % 2 = 0 →
      ∃ L : Fin n → Fin n → Fin n, GoodLatinSquare n L := by
  intro n hge heven
  exact even_ge_16 n (by omega) heven

end GW26
