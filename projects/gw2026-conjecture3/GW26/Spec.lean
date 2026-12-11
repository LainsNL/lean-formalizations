module

@[expose] public section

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

theorem goodLatinSquare_iff_surrogate (n : Nat) (hn : n ≥ 1) (L : Fin n → Fin n → Fin n) :
    GoodLatinSquare n L ↔
      IsLatin n L ∧
      HasNoDisjointTransversals n L ∧
      ∀ r c s : Fin n, L r c = s → ∃ T : Fin n → Fin n, IsTransversal n L T ∧ T r ≠ c := by
  constructor
  · rintro ⟨hLatin, hEx, hNoDisj, hNoPin⟩
    refine ⟨hLatin, hNoDisj, fun r c _ _ => ?_⟩
    exact Classical.byContradiction fun h =>
      hNoPin r c ⟨hEx, fun T hT => Classical.byContradiction fun hne => h ⟨T, hT, hne⟩⟩
  · rintro ⟨hLatin, hNoDisj, hAvoid⟩
    let z : Fin n := ⟨0, hn⟩
    obtain ⟨T₀, hT₀, _⟩ := hAvoid z z (L z z) rfl
    refine ⟨hLatin, ⟨T₀, hT₀⟩, hNoDisj, fun r c ⟨_, hall⟩ => ?_⟩
    obtain ⟨T, hT, hne⟩ := hAvoid r c (L r c) rfl
    exact hne (hall T hT)

theorem entries_intersect_iff (n : Nat) (L : Fin n → Fin n → Fin n) (T₁ T₂ : Fin n → Fin n) :
    (∃ r : Fin n, T₁ r = T₂ r) ↔
      ∃ e : Fin n × Fin n × Fin n,
        (∃ r₁ : Fin n, e = (r₁, T₁ r₁, L r₁ (T₁ r₁))) ∧
        (∃ r₂ : Fin n, e = (r₂, T₂ r₂, L r₂ (T₂ r₂))) := by
  constructor
  · rintro ⟨r, h⟩
    refine ⟨(r, T₁ r, L r (T₁ r)), ⟨r, rfl⟩, ⟨r, ?_⟩⟩
    simp [h]
  · rintro ⟨_, ⟨r₁, rfl⟩, ⟨r₂, h⟩⟩
    have hr : r₁ = r₂ := congrArg Prod.fst h
    subst hr
    exact ⟨r₁, congrArg (fun p => p.2.1) h⟩

theorem conjecture3_of_partition_5
    (h28 : ∃ L, GoodLatinSquare 28 L)
    (h30 : ∃ L, GoodLatinSquare 30 L)
    (h32 : ∃ L, GoodLatinSquare 32 L)
    (h4k : ∀ k ≥ 9, ∃ L, GoodLatinSquare (4 * k) L)
    (h4k2 : ∀ k ≥ 8, ∃ L, GoodLatinSquare (4 * k + 2) L) :
    Conjecture3 := by
  intro n hge heven
  by_cases hn28 : n = 28
  · subst hn28; exact h28
  by_cases hn30 : n = 30
  · subst hn30; exact h30
  by_cases hn32 : n = 32
  · subst hn32; exact h32
  by_cases hmod4 : n % 4 = 0
  · have hEq : 4 * (n / 4) = n := by omega
    rw [← hEq]
    exact h4k (n / 4) (by omega)
  · have hEq : 4 * (n / 4) + 2 = n := by omega
    rw [← hEq]
    exact h4k2 (n / 4) (by omega)

theorem conjecture3_of_partition_4
    (h30 : ∃ L, GoodLatinSquare 30 L)
    (h4k : ∀ k ≥ 7, ∃ L, GoodLatinSquare (4 * k) L)
    (h4k2 : ∀ k ≥ 8, ∃ L, GoodLatinSquare (4 * k + 2) L) :
    Conjecture3 :=
  conjecture3_of_partition_5
    (h4k 7 (by omega))
    h30
    (h4k 8 (by omega))
    (fun k hk => h4k k (by omega))
    h4k2

theorem conjecture3_of_partition_2
    (h4k : ∀ k ≥ 7, ∃ L, GoodLatinSquare (4 * k) L)
    (h4k2 : ∀ k ≥ 5, ∃ L, GoodLatinSquare (4 * k + 2) L) :
    Conjecture3 :=
  conjecture3_of_partition_4
    (h4k2 7 (by omega))
    h4k
    (fun k hk => h4k2 k (by omega))

theorem conjecture3_hypotheses_nonvacuous : ∃ n : Nat, n ≥ 28 ∧ n % 2 = 0 :=
  ⟨28, by omega, by omega⟩

end GW26
