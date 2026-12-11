module

public import GW26.Spec

@[expose] public section

/-!
# Independent Set-of-Triples & List-of-Triples Equivalence Audit

Constructs an independent formalization of Ghafari–Wanless Conjecture 3 directly
from the orthogonal-array / set-of-triples definition in Ghafari and Wanless
(`arXiv:2607.17547v1`, Section 1), plus:
- `triple_conjecture3_iff_spec : TripleConjecture3 ↔ GW26.Conjecture3`
- Equivalence with an `n`-element duplicate-free `List` of triples encoding
  (`tripleTrans_of_listTrans`, `exists_listTrans_of_tripleTrans`).
- Equivalence of `HasNoDisjointTransversals` with the distinct-pair variant
  `T₁ ≠ T₂` for all `n ≥ 1` (`hasNoDisjoint_iff_distinct`).
- Equivalence of `GoodLatinSquare` with the non-vacuous `Theorem 5` surrogate
  reading over triple sets for `n ≥ 1` (`triple_surrogate_iff_spec`).
- Proof that `Fin n` is without loss of generality relative to arbitrary
  `n`-element row, column, and symbol sets (`arbitrary_sets_good_iff_fin`).
- Proof that integer `n ≥ 28` even matches `Nat` `n ≥ 28 ∧ n % 2 = 0`
  (`int_even_ge_28_iff`).
- Proof that 0-transversal squares vacuously satisfy `HasNoDisjointTransversals`
  and `HasNoPinnedEntry`, yet are rejected by `GoodLatinSquare`
  (`zero_transversals_rejected`).
-/

/-- An entry triple `(row, col, symbol)` over `Fin n`. -/
abbrev Entry (n : Nat) := Fin n × Fin n × Fin n

/-- Orthogonal-array / set-of-triples definition of a Latin square of order `n`:
for any two fixed coordinates, there is a unique matching third coordinate. -/
def TripleLatinSquare (n : Nat) (R : Entry n → Prop) : Prop :=
  (∀ r c : Fin n, (∃ s : Fin n, R (r, c, s)) ∧ ∀ s₁ s₂, R (r, c, s₁) → R (r, c, s₂) → s₁ = s₂) ∧
  (∀ r s : Fin n, (∃ c : Fin n, R (r, c, s)) ∧ ∀ c₁ c₂, R (r, c₁, s) → R (r, c₂, s) → c₁ = c₂) ∧
  (∀ c s : Fin n, (∃ r : Fin n, R (r, c, s)) ∧ ∀ r₁ r₂, R (r₁, c, s) → R (r₂, c, s) → r₁ = r₂)

/-- Two distinct entries of a Latin square agree in at most one coordinate
(Ghafari–Wanless, `arXiv:2607.17547v1`). -/
theorem tripleLatin_agree_at_most_one {n : Nat} {R : Entry n → Prop} (hR : TripleLatinSquare n R)
    {e₁ e₂ : Entry n} (h₁ : R e₁) (h₂ : R e₂)
    (hagree : (e₁.1 = e₂.1 ∧ e₁.2.1 = e₂.2.1) ∨
              (e₁.1 = e₂.1 ∧ e₁.2.2 = e₂.2.2) ∨
              (e₁.2.1 = e₂.2.1 ∧ e₁.2.2 = e₂.2.2)) : e₁ = e₂ := by
  rcases e₁ with ⟨r₁, c₁, s₁⟩
  rcases e₂ with ⟨r₂, c₂, s₂⟩
  rcases hagree with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact congrArg (fun s => (r₁, c₁, s)) ((hR.1 r₁ c₁).2 s₁ s₂ h₁ h₂)
  · exact congrArg (fun c => (r₁, c, s₁)) ((hR.2.1 r₁ s₁).2 c₁ c₂ h₁ h₂)
  · exact congrArg (fun r => (r, c₁, s₁)) ((hR.2.2 c₁ s₁).2 r₁ r₂ h₁ h₂)

/-- A transversal as a set of entry triples `S ⊆ R` containing exactly one
representative of each row, each column, and each symbol (Ghafari–Wanless,
`arXiv:2607.17547v1`). -/
def TripleTransversal (n : Nat) (R S : Entry n → Prop) : Prop :=
  (∀ e : Entry n, S e → R e) ∧
  (∀ r : Fin n, (∃ c s : Fin n, S (r, c, s)) ∧
    ∀ c₁ s₁ c₂ s₂, S (r, c₁, s₁) → S (r, c₂, s₂) → c₁ = c₂ ∧ s₁ = s₂) ∧
  (∀ c : Fin n, (∃ r s : Fin n, S (r, c, s)) ∧
    ∀ r₁ s₁ r₂ s₂, S (r₁, c, s₁) → S (r₂, c, s₂) → r₁ = r₂ ∧ s₁ = s₂) ∧
  (∀ s : Fin n, (∃ r c : Fin n, S (r, c, s)) ∧
    ∀ r₁ c₁ r₂ c₂, S (r₁, c₁, s) → S (r₂, c₂, s) → r₁ = r₂ ∧ c₁ = c₂)

/-- Two transversal sets are disjoint when they share no entry triple `(r, c, s)`
(Ghafari–Wanless, `arXiv:2607.17547v1`). -/
def TripleDisjoint {n : Nat} (S₁ S₂ : Entry n → Prop) : Prop :=
  ∀ e : Entry n, ¬ (S₁ e ∧ S₂ e)

/-- `R` has no two disjoint transversals (Ghafari–Wanless, `arXiv:2607.17547v1`). -/
def TripleHasNoDisjoint (n : Nat) (R : Entry n → Prop) : Prop :=
  ∀ S₁ S₂ : Entry n → Prop,
    TripleTransversal n R S₁ → TripleTransversal n R S₂ → ¬ TripleDisjoint S₁ S₂

/-- An entry triple `e` of `R` is pinned if at least one transversal exists and
`e` belongs to every transversal (Ghafari–Wanless, `arXiv:2607.17547v1`). -/
def TripleIsPinned (n : Nat) (R : Entry n → Prop) (e : Entry n) : Prop :=
  R e ∧ (∃ S : Entry n → Prop, TripleTransversal n R S) ∧
  (∀ S : Entry n → Prop, TripleTransversal n R S → S e)

/-- `R` has no pinned entry (Ghafari–Wanless, `arXiv:2607.17547v1`). -/
def TripleHasNoPinned (n : Nat) (R : Entry n → Prop) : Prop :=
  ∀ e : Entry n, ¬ TripleIsPinned n R e

/-- Non-vacuous target property in the set-of-triples encoding. -/
def TripleGoodLatinSquare (n : Nat) (R : Entry n → Prop) : Prop :=
  TripleLatinSquare n R ∧
  (∃ S : Entry n → Prop, TripleTransversal n R S) ∧
  TripleHasNoDisjoint n R ∧
  TripleHasNoPinned n R

/-- Independent textbook encoding of Ghafari–Wanless Conjecture 3 using sets of
triples and existential evenness `∃ k : Nat, n = 2 * k`. -/
def TripleConjecture3 : Prop :=
  ∀ n : Nat, n ≥ 28 → (∃ k : Nat, n = 2 * k) →
    ∃ R : Entry n → Prop, TripleGoodLatinSquare n R

namespace GW26Fidelity

/-- Graph relation of a functional table `L : Fin n → Fin n → Fin n`. -/
def graphOf {n : Nat} (L : Fin n → Fin n → Fin n) : Entry n → Prop :=
  fun e => L e.1 e.2.1 = e.2.2

/-- Functional table extracted from a triple-set Latin square via choice. -/
noncomputable def tableOf {n : Nat} (R : Entry n → Prop) (hR : TripleLatinSquare n R) :
    Fin n → Fin n → Fin n :=
  fun r c => Classical.choose (hR.1 r c).1

theorem graphOf_tableOf {n : Nat} {R : Entry n → Prop} (hR : TripleLatinSquare n R)
    (e : Entry n) : graphOf (tableOf R hR) e ↔ R e := by
  rcases e with ⟨r, c, s⟩
  have hspec : R (r, c, tableOf R hR r c) := Classical.choose_spec (hR.1 r c).1
  constructor
  · intro h
    dsimp only [graphOf] at h
    exact h ▸ hspec
  · intro h
    exact (hR.1 r c).2 (tableOf R hR r c) s hspec h

theorem tripleLatin_of_spec {n : Nat} {L : Fin n → Fin n → Fin n} (hL : GW26.IsLatin n L) :
    TripleLatinSquare n (graphOf L) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r c
    refine ⟨⟨L r c, rfl⟩, fun s₁ s₂ h₁ h₂ => h₁.symm.trans h₂⟩
  · intro r s
    obtain ⟨c, hc⟩ := (hL.1 r).2 s
    refine ⟨⟨c, hc⟩, fun c₁ c₂ h₁ h₂ => (hL.1 r).1 (h₁.trans h₂.symm)⟩
  · intro c s
    obtain ⟨r, hr⟩ := (hL.2 c).2 s
    refine ⟨⟨r, hr⟩, fun r₁ r₂ h₁ h₂ => (hL.2 c).1 (h₁.trans h₂.symm)⟩

theorem spec_of_tripleLatin {n : Nat} {R : Entry n → Prop} (hR : TripleLatinSquare n R) :
    GW26.IsLatin n (tableOf R hR) := by
  refine ⟨fun r => ⟨?_, ?_⟩, fun c => ⟨?_, ?_⟩⟩
  · intro c₁ c₂ h
    have h₁ : R (r, c₁, tableOf R hR r c₁) := (graphOf_tableOf hR _).mp rfl
    have h₂ : R (r, c₂, tableOf R hR r c₁) := (graphOf_tableOf hR _).mp h.symm
    exact (hR.2.1 r _).2 c₁ c₂ h₁ h₂
  · intro s
    obtain ⟨c, hc⟩ := (hR.2.1 r s).1
    exact ⟨c, (graphOf_tableOf hR (r, c, s)).mpr hc⟩
  · intro r₁ r₂ h
    have h₁ : R (r₁, c, tableOf R hR r₁ c) := (graphOf_tableOf hR _).mp rfl
    have h₂ : R (r₂, c, tableOf R hR r₁ c) := (graphOf_tableOf hR _).mp h.symm
    exact (hR.2.2 c _).2 r₁ r₂ h₁ h₂
  · intro s
    obtain ⟨r, hr⟩ := (hR.2.2 c s).1
    exact ⟨r, (graphOf_tableOf hR (r, c, s)).mpr hr⟩

/-- Entry triple set induced by a row-to-column transversal map `T`. -/
def transSetOf {n : Nat} (L : Fin n → Fin n → Fin n) (T : Fin n → Fin n) : Entry n → Prop
  | (r, c, s) => c = T r ∧ s = L r (T r)

/-- Row-to-column map extracted from a triple-set transversal `S`. -/
noncomputable def transFnOf {n : Nat} {R S : Entry n → Prop} (hS : TripleTransversal n R S) :
    Fin n → Fin n :=
  fun r => Classical.choose (hS.2.1 r).1

theorem transFnOf_mem {n : Nat} {L : Fin n → Fin n → Fin n} {S : Entry n → Prop}
    (hS : TripleTransversal n (graphOf L) S) (r : Fin n) :
    S (r, transFnOf hS r, L r (transFnOf hS r)) := by
  have hs := Classical.choose_spec (hS.2.1 r).1
  obtain ⟨s, hs'⟩ := hs
  have hL : L r (transFnOf hS r) = s := hS.1 _ hs'
  exact hL ▸ hs'

theorem transSetOf_transFnOf {n : Nat} {L : Fin n → Fin n → Fin n} {S : Entry n → Prop}
    (hS : TripleTransversal n (graphOf L) S) (e : Entry n) :
    transSetOf L (transFnOf hS) e ↔ S e := by
  rcases e with ⟨r, c, s⟩
  have hm := transFnOf_mem hS r
  constructor
  · rintro ⟨rfl, rfl⟩
    exact hm
  · intro he
    have hu := (hS.2.1 r).2 c s (transFnOf hS r) (L r (transFnOf hS r)) he hm
    exact hu

theorem tripleTrans_of_spec {n : Nat} {L : Fin n → Fin n → Fin n} {T : Fin n → Fin n}
    (hT : GW26.IsTransversal n L T) : TripleTransversal n (graphOf L) (transSetOf L T) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨r, c, s⟩ ⟨rfl, rfl⟩
    rfl
  · intro r
    refine ⟨⟨T r, L r (T r), rfl, rfl⟩, ?_⟩
    rintro c₁ s₁ c₂ s₂ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · intro c
    obtain ⟨r, rfl⟩ := hT.1.2 c
    refine ⟨⟨r, L r (T r), rfl, rfl⟩, ?_⟩
    rintro r₁ s₁ r₂ s₂ ⟨hc₁, rfl⟩ ⟨hc₂, rfl⟩
    have hr : r₁ = r₂ := hT.1.1 (hc₁.symm.trans hc₂)
    subst hr
    exact ⟨rfl, rfl⟩
  · intro s
    obtain ⟨r, rfl⟩ := hT.2.2 s
    refine ⟨⟨r, T r, rfl, rfl⟩, ?_⟩
    rintro r₁ c₁ r₂ c₂ ⟨rfl, hs₁⟩ ⟨rfl, hs₂⟩
    have hr : r₁ = r₂ := hT.2.1 (hs₁.symm.trans hs₂)
    subst hr
    exact ⟨rfl, rfl⟩

theorem specTrans_of_triple {n : Nat} {L : Fin n → Fin n → Fin n} {S : Entry n → Prop}
    (hS : TripleTransversal n (graphOf L) S) : GW26.IsTransversal n L (transFnOf hS) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro r₁ r₂ h
    have h₁ := transFnOf_mem hS r₁
    have h₂ : S (r₂, transFnOf hS r₁, L r₂ (transFnOf hS r₂)) := h ▸ transFnOf_mem hS r₂
    exact ((hS.2.2.1 (transFnOf hS r₁)).2 _ _ _ _ h₁ h₂).1
  · intro c
    obtain ⟨r, s, hrs⟩ := (hS.2.2.1 c).1
    have ⟨hc, _⟩ := (transSetOf_transFnOf hS (r, c, s)).mpr hrs
    exact ⟨r, hc.symm⟩
  · intro r₁ r₂ h
    dsimp only at h
    have h₁ := transFnOf_mem hS r₁
    have h₂ : S (r₂, transFnOf hS r₂, L r₁ (transFnOf hS r₁)) := h ▸ transFnOf_mem hS r₂
    exact ((hS.2.2.2 (L r₁ (transFnOf hS r₁))).2 _ _ _ _ h₁ h₂).1
  · intro s
    obtain ⟨r, c, hrc⟩ := (hS.2.2.2 s).1
    have ⟨_, hs⟩ := (transSetOf_transFnOf hS (r, c, s)).mpr hrc
    exact ⟨r, hs.symm⟩

theorem tripleGood_graph_iff_spec {n : Nat} (L : Fin n → Fin n → Fin n) :
    TripleGoodLatinSquare n (graphOf L) ↔ GW26.GoodLatinSquare n L := by
  constructor
  · rintro ⟨hR, ⟨S₀, hS₀⟩, hNoDisj, hNoPin⟩
    refine ⟨?_, ⟨transFnOf hS₀, specTrans_of_triple hS₀⟩, ?_, ?_⟩
    · refine ⟨fun r => ⟨?_, ?_⟩, fun c => ⟨?_, ?_⟩⟩
      · intro c₁ c₂ h; exact (hR.2.1 r (L r c₁)).2 c₁ c₂ rfl h.symm
      · intro s; exact (hR.2.1 r s).1
      · intro r₁ r₂ h; exact (hR.2.2 c (L r₁ c)).2 r₁ r₂ rfl h.symm
      · intro s; exact (hR.2.2 c s).1
    · intro T₁ T₂ hT₁ hT₂
      have hne := hNoDisj (transSetOf L T₁) (transSetOf L T₂)
        (tripleTrans_of_spec hT₁) (tripleTrans_of_spec hT₂)
      exact Classical.byContradiction fun h => hne fun ⟨r, c, s⟩ ⟨⟨hc₁, _⟩, ⟨hc₂, _⟩⟩ =>
        h ⟨r, hc₁.symm.trans hc₂⟩
    · rintro r c ⟨_, hall⟩
      refine hNoPin (r, c, L r c) ⟨rfl, ⟨S₀, hS₀⟩, fun S hS => ?_⟩
      have hrc : transFnOf hS r = c := hall (transFnOf hS) (specTrans_of_triple hS)
      exact hrc ▸ transFnOf_mem hS r
  · rintro ⟨hL, ⟨T₀, hT₀⟩, hNoDisj, hNoPin⟩
    refine ⟨tripleLatin_of_spec hL, ⟨transSetOf L T₀, tripleTrans_of_spec hT₀⟩, ?_, ?_⟩
    · intro S₁ S₂ hS₁ hS₂ hdisj
      obtain ⟨r, hr⟩ := hNoDisj (transFnOf hS₁) (transFnOf hS₂)
        (specTrans_of_triple hS₁) (specTrans_of_triple hS₂)
      exact hdisj (r, transFnOf hS₁ r, L r (transFnOf hS₁ r))
        ⟨transFnOf_mem hS₁ r, hr ▸ transFnOf_mem hS₂ r⟩
    · rintro ⟨r, c, s⟩ ⟨hrcs, _, hall⟩
      refine hNoPin r c ⟨⟨T₀, hT₀⟩, fun T hT => ?_⟩
      exact (hall (transSetOf L T) (tripleTrans_of_spec hT)).1.symm

theorem tripleGood_congr {n : Nat} {R₁ R₂ : Entry n → Prop} (heq : ∀ e, R₁ e ↔ R₂ e) :
    TripleGoodLatinSquare n R₁ ↔ TripleGoodLatinSquare n R₂ := by
  have h : R₁ = R₂ := funext fun e => propext (heq e)
  subst h
  exact Iff.rfl

private def swapAux {n : Nat} (a b x : Fin n) : Fin n :=
  if x = a then b else if x = b then a else x

private theorem swapAux_invol {n : Nat} (a b x : Fin n) :
    swapAux a b (swapAux a b x) = x := by
  simp only [swapAux]
  by_cases hxa : x = a
  · subst hxa; by_cases hab : x = b <;> simp [hab]
  · by_cases hxb : x = b
    · subst hxb; simp [hxa]
    · simp [hxa, hxb]

private theorem surj_of_inj_fin : ∀ {n : Nat} {f : Fin n → Fin n},
    Function.Injective f → Function.Surjective f
  | 0, _, _ => fun y => Fin.elim0 y
  | n + 1, f, hf => fun y => by
    let a := f (Fin.last n)
    let f' : Fin (n + 1) → Fin (n + 1) := fun x => swapAux a (Fin.last n) (f x)
    have hsinj : Function.Injective (swapAux a (Fin.last n)) := fun x₁ x₂ h => by
      have := congrArg (swapAux a (Fin.last n)) h
      simpa [swapAux_invol] using this
    have hf'_inj : Function.Injective f' := hsinj.comp hf
    have hf'_last : f' (Fin.last n) = Fin.last n := by simp [f', a, swapAux]
    have hlt : ∀ i : Fin n, (f' i.castSucc).val < n := fun i => by
      have hne : (f' i.castSucc).val ≠ n := fun hv =>
        Nat.ne_of_lt i.isLt (congrArg Fin.val (hf'_inj ((Fin.ext hv).trans hf'_last.symm)))
      omega
    let g : Fin n → Fin n := fun i => ⟨(f' i.castSucc).val, hlt i⟩
    have hg_inj : Function.Injective g := fun i₁ i₂ h => by
      have hv := congrArg Fin.val h
      have hc : i₁.castSucc = i₂.castSucc := hf'_inj (Fin.ext hv)
      have hcv := congrArg Fin.val hc
      exact Fin.ext hcv
    let y' := swapAux a (Fin.last n) y
    by_cases hy : y'.val < n
    · obtain ⟨x, hx⟩ := surj_of_inj_fin hg_inj ⟨y'.val, hy⟩
      refine ⟨x.castSucc, ?_⟩
      have hv := congrArg Fin.val hx
      have := congrArg (swapAux a (Fin.last n)) (Fin.ext hv : f' x.castSucc = y')
      simpa [f', y', swapAux_invol] using this
    · refine ⟨Fin.last n, ?_⟩
      have hyl : y' = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
      have h1 : y = swapAux a (Fin.last n) (Fin.last n) := by
        simpa [y', swapAux_invol] using congrArg (swapAux a (Fin.last n)) hyl
      have h2 : swapAux a (Fin.last n) (Fin.last n) = a := by
        simp only [swapAux]; split
        · assumption
        · simp
      exact (h1.trans h2).symm

end GW26Fidelity

/-- **Main Bidirectional Equivalence Theorem (`TripleConjecture3 ↔ GW26.Conjecture3`)**:
The independent orthogonal-array / set-of-triples encoding of Ghafari–Wanless
Conjecture 3 is logically equivalent to `GW26.Conjecture3`. -/
theorem triple_conjecture3_iff_spec : TripleConjecture3 ↔ GW26.Conjecture3 := by
  constructor
  · intro hTriple n hge heven
    obtain ⟨R, hR⟩ := hTriple n hge ⟨n / 2, by omega⟩
    refine ⟨GW26Fidelity.tableOf R hR.1, (GW26Fidelity.tripleGood_graph_iff_spec _).mp ?_⟩
    exact (GW26Fidelity.tripleGood_congr (GW26Fidelity.graphOf_tableOf hR.1)).mpr hR
  · intro hSpec n hge ⟨k, hk⟩
    obtain ⟨L, hL⟩ := hSpec n hge (by omega)
    exact ⟨GW26Fidelity.graphOf L, (GW26Fidelity.tripleGood_graph_iff_spec L).mpr hL⟩

/-! ## Additional Edge-Case Equivalence Checks -/

/-- A transversal as an explicit `n`-element list of entry triples in `R` with
pairwise distinct rows, columns, and symbols (Ghafari–Wanless, `arXiv:2607.17547v1`). -/
def ListTransversal (n : Nat) (R : Entry n → Prop) (xs : List (Entry n)) : Prop :=
  xs.length = n ∧
  (∀ e, e ∈ xs → R e) ∧
  xs.Pairwise (fun e₁ e₂ => e₁.1 ≠ e₂.1 ∧ e₁.2.1 ≠ e₂.2.1 ∧ e₁.2.2 ≠ e₂.2.2)

theorem tripleTrans_of_listTrans {n : Nat} {R : Entry n → Prop} {xs : List (Entry n)}
    (hxs : ListTransversal n R xs) : TripleTransversal n R (fun e => e ∈ xs) := by
  rcases hxs with ⟨hlen, hsub, hpw⟩
  let nth : Fin n → Entry n := fun i => xs[i.val]'(by omega)
  have hpw_idx := List.pairwise_iff_getElem.mp hpw
  have huniq : ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length),
      xs[i].1 = xs[j].1 ∨ xs[i].2.1 = xs[j].2.1 ∨ xs[i].2.2 = xs[j].2.2 → i = j := by
    intro i j hi hj hor
    by_cases hij : i = j
    · exact hij
    · rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
      · obtain ⟨h1, h2, h3⟩ := hpw_idx i j hi hj hlt
        rcases hor with h | h | h <;> exact absurd h ‹_›
      · obtain ⟨h1, h2, h3⟩ := hpw_idx j i hj hi hgt
        rcases hor with h | h | h <;> exact absurd h.symm ‹_›
  have hrow_surj : Function.Surjective (fun i : Fin n => (nth i).1) :=
    GW26Fidelity.surj_of_inj_fin fun i j h => Fin.ext (huniq i.val j.val (by omega) (by omega) (Or.inl h))
  have hcol_surj : Function.Surjective (fun i : Fin n => (nth i).2.1) :=
    GW26Fidelity.surj_of_inj_fin fun i j h => Fin.ext (huniq i.val j.val (by omega) (by omega) (Or.inr (Or.inl h)))
  have hsym_surj : Function.Surjective (fun i : Fin n => (nth i).2.2) :=
    GW26Fidelity.surj_of_inj_fin fun i j h => Fin.ext (huniq i.val j.val (by omega) (by omega) (Or.inr (Or.inr h)))
  refine ⟨hsub, ?_, ?_, ?_⟩
  · intro r
    obtain ⟨i, hi⟩ := hrow_surj r
    have hmem : nth i ∈ xs := List.getElem_mem _
    refine ⟨⟨(nth i).2.1, (nth i).2.2, by rwa [← hi]⟩, ?_⟩
    intro c₁ s₁ c₂ s₂ h₁ h₂
    obtain ⟨i₁, hi₁, he₁⟩ := List.getElem_of_mem h₁
    obtain ⟨i₂, hi₂, he₂⟩ := List.getElem_of_mem h₂
    have heq := huniq i₁ i₂ hi₁ hi₂ (Or.inl (by rw [he₁, he₂]))
    subst heq
    rw [he₁] at he₂
    exact ⟨congrArg (fun p => p.2.1) he₂, congrArg (fun p => p.2.2) he₂⟩
  · intro c
    obtain ⟨i, hi⟩ := hcol_surj c
    have hmem : nth i ∈ xs := List.getElem_mem _
    refine ⟨⟨(nth i).1, (nth i).2.2, by rwa [← hi]⟩, ?_⟩
    intro r₁ s₁ r₂ s₂ h₁ h₂
    obtain ⟨i₁, hi₁, he₁⟩ := List.getElem_of_mem h₁
    obtain ⟨i₂, hi₂, he₂⟩ := List.getElem_of_mem h₂
    have heq := huniq i₁ i₂ hi₁ hi₂ (Or.inr (Or.inl (by rw [he₁, he₂])))
    subst heq
    rw [he₁] at he₂
    exact ⟨congrArg Prod.fst he₂, congrArg (fun p => p.2.2) he₂⟩
  · intro s
    obtain ⟨i, hi⟩ := hsym_surj s
    have hmem : nth i ∈ xs := List.getElem_mem _
    refine ⟨⟨(nth i).1, (nth i).2.1, by rwa [← hi]⟩, ?_⟩
    intro r₁ c₁ r₂ c₂ h₁ h₂
    obtain ⟨i₁, hi₁, he₁⟩ := List.getElem_of_mem h₁
    obtain ⟨i₂, hi₂, he₂⟩ := List.getElem_of_mem h₂
    have heq := huniq i₁ i₂ hi₁ hi₂ (Or.inr (Or.inr (by rw [he₁, he₂])))
    subst heq
    rw [he₁] at he₂
    exact ⟨congrArg Prod.fst he₂, congrArg (fun p => p.2.1) he₂⟩

theorem exists_listTrans_of_tripleTrans {n : Nat} {R S : Entry n → Prop}
    (hS : TripleTransversal n R S) :
    ∃ xs : List (Entry n), ListTransversal n R xs ∧ ∀ e, e ∈ xs ↔ S e := by
  let colOf : Fin n → Fin n := fun r => Classical.choose (hS.2.1 r).1
  let symOf : Fin n → Fin n := fun r => Classical.choose (Classical.choose_spec (hS.2.1 r).1)
  have hmem : ∀ r, S (r, colOf r, symOf r) := fun r =>
    Classical.choose_spec (Classical.choose_spec (hS.2.1 r).1)
  let xs := (List.finRange n).map fun r => (r, colOf r, symOf r)
  refine ⟨xs, ⟨by simp [xs], ?_, ?_⟩, ?_⟩
  · intro e he
    simp only [xs, List.mem_map, List.mem_finRange, true_and] at he
    obtain ⟨r, rfl⟩ := he
    exact hS.1 _ (hmem r)
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hlt
    have hi' : i < n := by simpa [xs] using hi
    have hj' : j < n := by simpa [xs] using hj
    let ri : Fin n := ⟨i, hi'⟩
    let rj : Fin n := ⟨j, hj'⟩
    have hne : ri ≠ rj := fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
    have hget : xs[i] = (ri, colOf ri, symOf ri) ∧ xs[j] = (rj, colOf rj, symOf rj) := by
      simp [xs, ri, rj]
    rw [hget.1, hget.2]
    dsimp only
    refine ⟨hne, fun hc => hne ?_, fun hs => hne ?_⟩
    · exact ((hS.2.2.1 (colOf ri)).2 ri (symOf ri) rj (symOf rj) (hmem ri) (hc ▸ hmem rj)).1
    · exact ((hS.2.2.2 (symOf ri)).2 ri (colOf ri) rj (colOf rj) (hmem ri) (hs ▸ hmem rj)).1
  · intro ⟨r, c, s⟩
    simp only [xs, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨r', hr'⟩
      exact hr' ▸ hmem r'
    · intro hrcs
      have ⟨hc, hs⟩ := (hS.2.1 r).2 (colOf r) (symOf r) c s (hmem r) hrcs
      exact ⟨r, by simp [hc, hs]⟩

/-- For `n ≥ 1`, "no two (distinct) transversals are disjoint" is equivalent to
`GW26.HasNoDisjointTransversals n L` (since any transversal intersects itself). -/
theorem hasNoDisjoint_iff_distinct (n : Nat) (hn : n ≥ 1) (L : Fin n → Fin n → Fin n) :
    GW26.HasNoDisjointTransversals n L ↔
      ∀ T₁ T₂ : Fin n → Fin n, T₁ ≠ T₂ →
        GW26.IsTransversal n L T₁ → GW26.IsTransversal n L T₂ → ∃ r : Fin n, T₁ r = T₂ r := by
  constructor
  · intro h T₁ T₂ _ h₁ h₂; exact h T₁ T₂ h₁ h₂
  · intro h T₁ T₂ h₁ h₂
    by_cases heq : T₁ = T₂
    · exact ⟨⟨0, hn⟩, congrFun heq _⟩
    · exact h T₁ T₂ heq h₁ h₂

/-- For `n ≥ 1`, the Ghafari–Wanless Theorem 5 surrogate triple statement ("no single entry is
shared by all transversals", without a separate `∃ S` conjunct) matches
`GW26.GoodLatinSquare`. -/
theorem triple_surrogate_iff_spec (n : Nat) (hn : n ≥ 1) (L : Fin n → Fin n → Fin n) :
    (TripleLatinSquare n (GW26Fidelity.graphOf L) ∧
     TripleHasNoDisjoint n (GW26Fidelity.graphOf L) ∧
     ∀ e : Entry n, GW26Fidelity.graphOf L e →
       ∃ S : Entry n → Prop, TripleTransversal n (GW26Fidelity.graphOf L) S ∧ ¬ S e) ↔
    GW26.GoodLatinSquare n L := by
  rw [← GW26Fidelity.tripleGood_graph_iff_spec L]
  constructor
  · rintro ⟨hR, hND, hAvoid⟩
    let z : Fin n := ⟨0, hn⟩
    obtain ⟨S₀, hS₀, _⟩ := hAvoid (z, z, L z z) rfl
    refine ⟨hR, ⟨S₀, hS₀⟩, hND, fun e ⟨he, _, hall⟩ => ?_⟩
    obtain ⟨S, hS, hne⟩ := hAvoid e he
    exact hne (hall S hS)
  · rintro ⟨hR, hEx, hND, hNP⟩
    refine ⟨hR, hND, fun e he => Classical.byContradiction fun h => ?_⟩
    exact hNP e ⟨he, hEx, fun S hS => Classical.byContradiction fun hne => h ⟨S, hS, hne⟩⟩

private theorem bij_comp {α β γ : Sort _} {f : α → β} {g : β → γ}
    (hf : Function.Bijective f) (hg : Function.Bijective g) :
    Function.Bijective (fun x => g (f x)) :=
  ⟨fun _ _ h => hf.1 (hg.1 h), fun z => by
    obtain ⟨y, rfl⟩ := hg.2 z; obtain ⟨x, rfl⟩ := hf.2 y; exact ⟨x, rfl⟩⟩

/-- Transport invariance: fixing row, column, and symbol sets to `Fin n` is
equivalent to quantifying over arbitrary types equipped with bijections to `Fin n`. -/
theorem arbitrary_sets_good_iff_fin {Row Col Sym : Type _} (n : Nat)
    (rTo : Fin n → Row) (rFrom : Row → Fin n)
    (hr1 : ∀ i, rFrom (rTo i) = i) (hr2 : ∀ r, rTo (rFrom r) = r)
    (cTo : Fin n → Col) (cFrom : Col → Fin n)
    (hc1 : ∀ j, cFrom (cTo j) = j) (hc2 : ∀ c, cTo (cFrom c) = c)
    (sTo : Fin n → Sym) (sFrom : Sym → Fin n)
    (hs1 : ∀ k, sFrom (sTo k) = k) (hs2 : ∀ s, sTo (sFrom s) = s) :
    (∃ M : Row → Col → Sym,
      ((∀ r, Function.Bijective (fun c => M r c)) ∧ (∀ c, Function.Bijective (fun r => M r c))) ∧
      (∃ U : Row → Col, Function.Bijective U ∧ Function.Bijective (fun r => M r (U r))) ∧
      (∀ U₁ U₂ : Row → Col,
        (Function.Bijective U₁ ∧ Function.Bijective (fun r => M r (U₁ r))) →
        (Function.Bijective U₂ ∧ Function.Bijective (fun r => M r (U₂ r))) →
        ∃ r, U₁ r = U₂ r) ∧
      (∀ r c, ¬ ((∃ U : Row → Col, Function.Bijective U ∧ Function.Bijective (fun r => M r (U r))) ∧
        (∀ U : Row → Col, (Function.Bijective U ∧ Function.Bijective (fun r => M r (U r))) → U r = c)))) ↔
    (∃ L : Fin n → Fin n → Fin n, GW26.GoodLatinSquare n L) := by
  have hrb : Function.Bijective rTo := ⟨fun _ _ h => by simpa [hr1] using congrArg rFrom h, fun r => ⟨rFrom r, hr2 r⟩⟩
  have hrb' : Function.Bijective rFrom := ⟨fun _ _ h => by simpa [hr2] using congrArg rTo h, fun i => ⟨rTo i, hr1 i⟩⟩
  have hcb : Function.Bijective cTo := ⟨fun _ _ h => by simpa [hc1] using congrArg cFrom h, fun c => ⟨cFrom c, hc2 c⟩⟩
  have hcb' : Function.Bijective cFrom := ⟨fun _ _ h => by simpa [hc2] using congrArg cTo h, fun j => ⟨cTo j, hc1 j⟩⟩
  have hsb : Function.Bijective sTo := ⟨fun _ _ h => by simpa [hs1] using congrArg sFrom h, fun s => ⟨sFrom s, hs2 s⟩⟩
  have hsb' : Function.Bijective sFrom := ⟨fun _ _ h => by simpa [hs2] using congrArg sTo h, fun k => ⟨sTo k, hs1 k⟩⟩
  constructor
  · rintro ⟨M, ⟨hMr, hMc⟩, ⟨U₀, hU₀⟩, hND, hNP⟩
    let L : Fin n → Fin n → Fin n := fun i j => sFrom (M (rTo i) (cTo j))
    let liftT : (Fin n → Fin n) → (Row → Col) := fun T r => cTo (T (rFrom r))
    let dropU : (Row → Col) → (Fin n → Fin n) := fun U i => cFrom (U (rTo i))
    have hdrop : ∀ U, (Function.Bijective U ∧ Function.Bijective (fun r => M r (U r))) →
        GW26.IsTransversal n L (dropU U) := fun U ⟨hU1, hU2⟩ =>
      ⟨bij_comp (bij_comp hrb hU1) hcb', by
        have hfun : (fun i => L i (dropU U i)) = (fun i => sFrom ((fun r => M r (U r)) (rTo i))) := by
          funext i; simp [L, dropU, hc2]
        exact hfun ▸ bij_comp (g := sFrom) (bij_comp (f := rTo) (g := fun r => M r (U r)) hrb hU2) hsb'⟩
    have hlift : ∀ T, GW26.IsTransversal n L T →
        Function.Bijective (liftT T) ∧ Function.Bijective (fun r => M r (liftT T r)) := fun T ⟨hT1, hT2⟩ =>
      ⟨bij_comp (bij_comp hrb' hT1) hcb, by
        have hfun : (fun r => M r (liftT T r)) = (fun r => sTo ((fun i => L i (T i)) (rFrom r))) := by
          funext r; simp [L, liftT, hr2, hs2]
        exact hfun ▸ bij_comp (g := sTo) (bij_comp (f := rFrom) (g := fun i => L i (T i)) hrb' hT2) hsb⟩
    have hLr : ∀ i, Function.Bijective (fun j => L i j) := fun i =>
      bij_comp (g := sFrom) (bij_comp (f := cTo) (g := fun c => M (rTo i) c) hcb (hMr (rTo i))) hsb'
    have hLc : ∀ j, Function.Bijective (fun i => L i j) := fun j =>
      bij_comp (g := sFrom) (bij_comp (f := rTo) (g := fun r => M r (cTo j)) hrb (hMc (cTo j))) hsb'
    refine ⟨L, ⟨hLr, hLc⟩, ⟨dropU U₀, hdrop U₀ hU₀⟩, ?_, ?_⟩
    · intro T₁ T₂ h₁ h₂
      obtain ⟨r, hr⟩ := hND (liftT T₁) (liftT T₂) (hlift T₁ h₁) (hlift T₂ h₂)
      exact ⟨rFrom r, by simpa [liftT, hc1] using congrArg cFrom hr⟩
    · rintro i j ⟨_, hall⟩
      refine hNP (rTo i) (cTo j) ⟨⟨U₀, hU₀⟩, fun U hU => ?_⟩
      have := hall (dropU U) (hdrop U hU)
      simpa [dropU, hc2] using congrArg cTo this
  · rintro ⟨L, ⟨hLr, hLc⟩, ⟨T₀, hT₀⟩, hND, hNP⟩
    let M : Row → Col → Sym := fun r c => sTo (L (rFrom r) (cFrom c))
    let liftT : (Fin n → Fin n) → (Row → Col) := fun T r => cTo (T (rFrom r))
    let dropU : (Row → Col) → (Fin n → Fin n) := fun U i => cFrom (U (rTo i))
    have hlift : ∀ T, GW26.IsTransversal n L T →
        Function.Bijective (liftT T) ∧ Function.Bijective (fun r => M r (liftT T r)) := fun T ⟨hT1, hT2⟩ =>
      ⟨bij_comp (bij_comp hrb' hT1) hcb, by
        have hfun : (fun r => M r (liftT T r)) = (fun r => sTo (L (rFrom r) (T (rFrom r)))) := by
          funext r; simp [M, liftT, hc1]
        rw [hfun]; exact bij_comp (bij_comp hrb' hT2) hsb⟩
    have hdrop : ∀ U, (Function.Bijective U ∧ Function.Bijective (fun r => M r (U r))) →
        GW26.IsTransversal n L (dropU U) := fun U ⟨hU1, hU2⟩ =>
      ⟨bij_comp (bij_comp hrb hU1) hcb', by
        have hfun : (fun i => L i (dropU U i)) = (fun i => sFrom ((fun r => M r (U r)) (rTo i))) := by
          funext i; simp [M, dropU, hr1, hs1]
        exact hfun ▸ bij_comp (g := sFrom) (bij_comp (f := rTo) (g := fun r => M r (U r)) hrb hU2) hsb'⟩
    have hMr : ∀ r, Function.Bijective (fun c => M r c) := fun r =>
      bij_comp (g := sTo) (bij_comp (f := cFrom) (g := fun j => L (rFrom r) j) hcb' (hLr (rFrom r))) hsb
    have hMc : ∀ c, Function.Bijective (fun r => M r c) := fun c =>
      bij_comp (g := sTo) (bij_comp (f := rFrom) (g := fun i => L i (cFrom c)) hrb' (hLc (cFrom c))) hsb
    refine ⟨M, ⟨hMr, hMc⟩, ⟨liftT T₀, hlift T₀ hT₀⟩, ?_, ?_⟩
    · intro U₁ U₂ h₁ h₂
      obtain ⟨i, hi⟩ := hND (dropU U₁) (dropU U₂) (hdrop U₁ h₁) (hdrop U₂ h₂)
      exact ⟨rTo i, by simpa [dropU, hc2] using congrArg cTo hi⟩
    · rintro r c ⟨_, hall⟩
      refine hNP (rFrom r) (cFrom c) ⟨⟨T₀, hT₀⟩, fun T hT => ?_⟩
      have := hall (liftT T) (hlift T hT)
      simpa [liftT, hc1] using congrArg cFrom this

/-- Integer quantification `n : Int, n ≥ 28 ∧ ∃ k : Int, n = 2 * k` matches
`Nat` quantification `m : Nat, m ≥ 28 ∧ m % 2 = 0`. -/
theorem int_even_ge_28_iff (n : Int) :
    (n ≥ 28 ∧ ∃ k : Int, n = 2 * k) ↔ ∃ m : Nat, (m : Int) = n ∧ m ≥ 28 ∧ m % 2 = 0 := by
  constructor
  · rintro ⟨hge, ⟨k, rfl⟩⟩
    exact ⟨Int.toNat (2 * k), by omega, by omega, by omega⟩
  · rintro ⟨m, rfl, hge, heven⟩
    exact ⟨by omega, ⟨(m / 2 : Nat), by omega⟩⟩

/-- Squares with zero transversals vacuously satisfy both `HasNoDisjointTransversals`
and `HasNoPinnedEntry` (under Ghafari–Wanless, `arXiv:2607.17547v1`), confirming that the
explicit transversal-existence conjunct in `GW26.GoodLatinSquare` is essential. -/
theorem zero_transversals_rejected (n : Nat) (L : Fin n → Fin n → Fin n)
    (h0 : ¬ ∃ T : Fin n → Fin n, GW26.IsTransversal n L T) :
    GW26.HasNoDisjointTransversals n L ∧
    GW26.HasNoPinnedEntry n L ∧
    ¬ GW26.GoodLatinSquare n L :=
  ⟨fun T₁ _ hT₁ _ => absurd ⟨T₁, hT₁⟩ h0,
   fun _ _ ⟨hEx, _⟩ => h0 hEx,
   fun ⟨_, hEx, _, _⟩ => h0 hEx⟩
