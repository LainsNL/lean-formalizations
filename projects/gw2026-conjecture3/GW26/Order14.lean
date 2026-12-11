module

public import GW26.Spec
public import GW26.Core

@[expose] public section

/-!
# Sporadic Order `n = 14` (5 Modified Rows, 46 Modified Cells)

Explicit good Latin square `L14 : Fin 14 → Fin 14 → Fin 14` constructed by perturbing
only rows `0..4` of `L₀(r, c) = (r + c) mod 14` (minimum possible contiguous active strip
without column modular wrap; rows `5..13` stay untouched with `delta14 = 0`).
Rows `0..4` embed a period-6 block on columns `3..8` (`mod-3` on rows `0, 2`, `mod-2` on
rows `3, 4`) with local boundary trades.

Signed displacement `delta14 r c ∈ {-2, -1, 0, 1, 2, 3, 4}` satisfies:
- `lo14 = [0, -1, -2, -1, -2, 0, ..., 0]`, `∑ lo14 = -6 > -7`,
- `hi14 = [4, 1, 2, 1, 0, 0, ..., 0]`, `∑ hi14 = 8 < 21`,
- three unique drop-1 peaks `(0, 0)` (`Δ = 4`, sym `4`), `(1, 1)` (`Δ = 1`, sym `3`),
  `(2, 9)` (`Δ = 2`, sym `13`),
- three witness transversals `T0, T1, T2` with empty triple intersection and singleton
  pairwise intersections `T0 ∩ T1 = {(2, 9)}`, `T0 ∩ T2 = {(1, 1)}`, `T1 ∩ T2 = {(0, 0)}`.
-/

namespace GW26.Order14

def delta14Val (r c : Nat) : Int :=
  match r with
  | 0 => match c with | 0 => 4 | 1 => 1 | 2 => 3 | 3 => 0 | 4 => 3 | 5 => 3 | 6 => 0 | 7 => 3 | 8 => 3 | 9 => 0 | 10 => 2 | 11 => 3 | 12 => 3 | 13 => 0 | _ => 0
  | 1 => match c with | 0 => 0 | 1 => 1 | 2 => -1 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | 9 => 0 | 10 => 0 | 11 => 0 | 12 => 0 | 13 => 0 | _ => 0
  | 2 => match c with | 0 => -2 | 1 => -2 | 2 => -1 | 3 => 1 | 4 => -2 | 5 => -2 | 6 => 1 | 7 => -2 | 8 => -2 | 9 => 2 | 10 => -2 | 11 => -2 | 12 => -2 | 13 => 1 | _ => 0
  | 3 => match c with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => -1 | 4 => 1 | 5 => -1 | 6 => 1 | 7 => -1 | 8 => 1 | 9 => -1 | 10 => 1 | 11 => -1 | 12 => 1 | 13 => -1 | _ => 0
  | 4 => match c with | 0 => -2 | 1 => 0 | 2 => -2 | 3 => 0 | 4 => -2 | 5 => 0 | 6 => -2 | 7 => 0 | 8 => -2 | 9 => -1 | 10 => -1 | 11 => 0 | 12 => -2 | 13 => 0 | _ => 0
  | _ => 0

def delta14 (r c : Fin 14) : Int := delta14Val r.val c.val

def L14Val (r c : Nat) : Nat :=
  ((r + c : Int) + delta14Val r c).toNat % 14

def L14 (r c : Fin 14) : Fin 14 := ⟨L14Val r.val c.val, by unfold L14Val; omega⟩

private def rowInvVal (r s : Nat) : Nat :=
  match r with
  | 0 => match s with | 0 => 11 | 1 => 12 | 2 => 1 | 3 => 3 | 4 => 0 | 5 => 2 | 6 => 6 | 7 => 4 | 8 => 5 | 9 => 9 | 10 => 7 | 11 => 8 | 12 => 10 | 13 => 13 | _ => 0
  | 1 => match s with | 0 => 13 | 1 => 0 | 2 => 2 | 3 => 1 | 4 => 3 | 5 => 4 | 6 => 5 | 7 => 6 | 8 => 7 | 9 => 8 | 10 => 9 | 11 => 10 | 12 => 11 | 13 => 12 | _ => 0
  | 2 => match s with | 0 => 0 | 1 => 1 | 2 => 13 | 3 => 2 | 4 => 4 | 5 => 5 | 6 => 3 | 7 => 7 | 8 => 8 | 9 => 6 | 10 => 10 | 11 => 11 | 12 => 12 | 13 => 9 | _ => 0
  | 3 => match s with | 0 => 10 | 1 => 13 | 2 => 12 | 3 => 0 | 4 => 1 | 5 => 3 | 6 => 2 | 7 => 5 | 8 => 4 | 9 => 7 | 10 => 6 | 11 => 9 | 12 => 8 | 13 => 11 | _ => 0
  | 4 => match s with | 0 => 12 | 1 => 11 | 2 => 0 | 3 => 13 | 4 => 2 | 5 => 1 | 6 => 4 | 7 => 3 | 8 => 6 | 9 => 5 | 10 => 8 | 11 => 7 | 12 => 9 | 13 => 10 | _ => 0
  | r => (s + 14 - r) % 14

private def colInvVal (c s : Nat) : Nat :=
  let r0 := (s + 14 - c) % 14
  match c with
  | 0 => match r0 with | 0 => 2 | 1 => 1 | 2 => 4 | 3 => 3 | 4 => 0 | x => x
  | 1 => match r0 with | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 3 | 4 => 4 | x => x
  | 2 => match r0 with | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 0 | 4 => 3 | x => x
  | 3 => match r0 with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 4 | x => x
  | 4 => match r0 with | 0 => 2 | 1 => 1 | 2 => 4 | 3 => 0 | 4 => 3 | x => x
  | 5 => match r0 with | 0 => 2 | 1 => 1 | 2 => 3 | 3 => 0 | 4 => 4 | x => x
  | 6 => match r0 with | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 2 | 4 => 3 | x => x
  | 7 => match r0 with | 0 => 2 | 1 => 1 | 2 => 3 | 3 => 0 | 4 => 4 | x => x
  | 8 => match r0 with | 0 => 2 | 1 => 1 | 2 => 4 | 3 => 0 | 4 => 3 | x => x
  | 9 => match r0 with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 4 | 4 => 2 | x => x
  | 10 => match r0 with | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 4 | 4 => 3 | x => x
  | 11 => match r0 with | 0 => 2 | 1 => 1 | 2 => 3 | 3 => 0 | 4 => 4 | x => x
  | 12 => match r0 with | 0 => 2 | 1 => 1 | 2 => 4 | 3 => 0 | 4 => 3 | x => x
  | 13 => match r0 with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 4 | x => x
  | _ => r0

private def rowInv14 (r s : Fin 14) : Fin 14 := ⟨rowInvVal r.val s.val % 14, by omega⟩
private def colInv14 (c s : Fin 14) : Fin 14 := ⟨colInvVal c.val s.val % 14, by omega⟩

private theorem L14_row_left : ∀ r c : Fin 14, rowInv14 r (L14 r c) = c := by decide
private theorem L14_row_right : ∀ r s : Fin 14, L14 r (rowInv14 r s) = s := by decide
private theorem L14_col_left : ∀ c r : Fin 14, colInv14 c (L14 r c) = r := by decide
private theorem L14_col_right : ∀ c s : Fin 14, L14 (colInv14 c s) c = s := by decide

theorem L14_isLatin : IsLatin 14 L14 :=
  ⟨fun r => bijective_of_left_right_inv _ (rowInv14 r) (L14_row_left r) (L14_row_right r),
   fun c => bijective_of_left_right_inv _ (colInv14 c) (L14_col_left c) (L14_col_right c)⟩

private theorem L14_mod_delta : ∀ r c : Fin 14,
    ((L14 r c).val : Int) % 14 = ((r.val : Int) + (c.val : Int) + delta14 r c) % 14 := by
  decide

private def lo14 (r : Fin 14) : Int :=
  match r.val with
  | 1 | 3 => -1
  | 2 | 4 => -2
  | _ => 0

private def hi14 (r : Fin 14) : Int :=
  match r.val with
  | 0 => 4
  | 1 | 3 => 1
  | 2 => 2
  | _ => 0

private theorem L14_bounds : ∀ r c : Fin 14, lo14 r ≤ delta14 r c ∧ delta14 r c ≤ hi14 r := by
  decide

private theorem sum_lo14 : finSum lo14 = -6 := by decide
private theorem sum_hi14 : finSum hi14 = 8 := by decide

private theorem L14_peak0 : ∀ c : Fin 14, c ≠ ⟨0, by omega⟩ → delta14 ⟨0, by omega⟩ c ≤ hi14 ⟨0, by omega⟩ - 1 := by
  decide
private theorem L14_peak1 : ∀ c : Fin 14, c ≠ ⟨1, by omega⟩ → delta14 ⟨1, by omega⟩ c ≤ hi14 ⟨1, by omega⟩ - 1 := by
  decide
private theorem L14_peak2 : ∀ c : Fin 14, c ≠ ⟨9, by omega⟩ → delta14 ⟨2, by omega⟩ c ≤ hi14 ⟨2, by omega⟩ - 1 := by
  decide

theorem L14_no_disjoint : HasNoDisjointTransversals 14 L14 :=
  no_disjoint_of_three_peaks (m := 7) (by omega) L14 delta14 L14_mod_delta
    ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
    ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨9, by omega⟩
    (by decide) (by decide) (by decide)
    lo14 hi14 1 1 1
    L14_bounds L14_peak0 L14_peak1 L14_peak2
    (by rw [sum_lo14]; omega)
    (by rw [sum_hi14]; omega)
    (by rw [sum_hi14]; omega)
    (by rw [sum_hi14]; omega)
    (by rw [sum_hi14]; omega)

def T0 (i : Fin 14) : Fin 14 :=
  match i.val with
  | 0 => ⟨5, by omega⟩
  | 1 => ⟨1, by omega⟩
  | 2 => ⟨9, by omega⟩
  | 3 => ⟨6, by omega⟩
  | 4 => ⟨7, by omega⟩
  | 5 => ⟨4, by omega⟩
  | 6 => ⟨10, by omega⟩
  | 7 => ⟨13, by omega⟩
  | 8 => ⟨11, by omega⟩
  | 9 => ⟨12, by omega⟩
  | 10 => ⟨8, by omega⟩
  | 11 => ⟨3, by omega⟩
  | 12 => ⟨0, by omega⟩
  | 13 => ⟨2, by omega⟩
  | _ => ⟨0, by omega⟩

private def T0ColInv (i : Fin 14) : Fin 14 :=
  match i.val with
  | 0 => ⟨12, by omega⟩
  | 1 => ⟨1, by omega⟩
  | 2 => ⟨13, by omega⟩
  | 3 => ⟨11, by omega⟩
  | 4 => ⟨5, by omega⟩
  | 5 => ⟨0, by omega⟩
  | 6 => ⟨3, by omega⟩
  | 7 => ⟨4, by omega⟩
  | 8 => ⟨10, by omega⟩
  | 9 => ⟨2, by omega⟩
  | 10 => ⟨6, by omega⟩
  | 11 => ⟨8, by omega⟩
  | 12 => ⟨9, by omega⟩
  | 13 => ⟨7, by omega⟩
  | _ => ⟨0, by omega⟩

private def T0SymInv (i : Fin 14) : Fin 14 :=
  match i.val with
  | 0 => ⟨11, by omega⟩
  | 1 => ⟨13, by omega⟩
  | 2 => ⟨6, by omega⟩
  | 3 => ⟨1, by omega⟩
  | 4 => ⟨10, by omega⟩
  | 5 => ⟨8, by omega⟩
  | 6 => ⟨7, by omega⟩
  | 7 => ⟨9, by omega⟩
  | 8 => ⟨0, by omega⟩
  | 9 => ⟨5, by omega⟩
  | 10 => ⟨3, by omega⟩
  | 11 => ⟨4, by omega⟩
  | 12 => ⟨12, by omega⟩
  | 13 => ⟨2, by omega⟩
  | _ => ⟨0, by omega⟩

def T1 (i : Fin 14) : Fin 14 :=
  match i.val with
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨7, by omega⟩
  | 2 => ⟨9, by omega⟩
  | 3 => ⟨8, by omega⟩
  | 4 => ⟨13, by omega⟩
  | 5 => ⟨6, by omega⟩
  | 6 => ⟨4, by omega⟩
  | 7 => ⟨2, by omega⟩
  | 8 => ⟨12, by omega⟩
  | 9 => ⟨10, by omega⟩
  | 10 => ⟨11, by omega⟩
  | 11 => ⟨5, by omega⟩
  | 12 => ⟨3, by omega⟩
  | 13 => ⟨1, by omega⟩
  | _ => ⟨0, by omega⟩

private def T1ColInv (i : Fin 14) : Fin 14 :=
  match i.val with
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨13, by omega⟩
  | 2 => ⟨7, by omega⟩
  | 3 => ⟨12, by omega⟩
  | 4 => ⟨6, by omega⟩
  | 5 => ⟨11, by omega⟩
  | 6 => ⟨5, by omega⟩
  | 7 => ⟨1, by omega⟩
  | 8 => ⟨3, by omega⟩
  | 9 => ⟨2, by omega⟩
  | 10 => ⟨9, by omega⟩
  | 11 => ⟨10, by omega⟩
  | 12 => ⟨8, by omega⟩
  | 13 => ⟨4, by omega⟩
  | _ => ⟨0, by omega⟩

private def T1SymInv (i : Fin 14) : Fin 14 :=
  match i.val with
  | 0 => ⟨13, by omega⟩
  | 1 => ⟨12, by omega⟩
  | 2 => ⟨11, by omega⟩
  | 3 => ⟨4, by omega⟩
  | 4 => ⟨0, by omega⟩
  | 5 => ⟨9, by omega⟩
  | 6 => ⟨8, by omega⟩
  | 7 => ⟨10, by omega⟩
  | 8 => ⟨1, by omega⟩
  | 9 => ⟨7, by omega⟩
  | 10 => ⟨6, by omega⟩
  | 11 => ⟨5, by omega⟩
  | 12 => ⟨3, by omega⟩
  | 13 => ⟨2, by omega⟩
  | _ => ⟨0, by omega⟩

def T2 (i : Fin 14) : Fin 14 :=
  match i.val with
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨1, by omega⟩
  | 2 => ⟨6, by omega⟩
  | 3 => ⟨4, by omega⟩
  | 4 => ⟨11, by omega⟩
  | 5 => ⟨7, by omega⟩
  | 6 => ⟨8, by omega⟩
  | 7 => ⟨12, by omega⟩
  | 8 => ⟨5, by omega⟩
  | 9 => ⟨2, by omega⟩
  | 10 => ⟨10, by omega⟩
  | 11 => ⟨13, by omega⟩
  | 12 => ⟨9, by omega⟩
  | 13 => ⟨3, by omega⟩
  | _ => ⟨0, by omega⟩

private def T2ColInv (i : Fin 14) : Fin 14 :=
  match i.val with
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨1, by omega⟩
  | 2 => ⟨9, by omega⟩
  | 3 => ⟨13, by omega⟩
  | 4 => ⟨3, by omega⟩
  | 5 => ⟨8, by omega⟩
  | 6 => ⟨2, by omega⟩
  | 7 => ⟨5, by omega⟩
  | 8 => ⟨6, by omega⟩
  | 9 => ⟨12, by omega⟩
  | 10 => ⟨10, by omega⟩
  | 11 => ⟨4, by omega⟩
  | 12 => ⟨7, by omega⟩
  | 13 => ⟨11, by omega⟩
  | _ => ⟨0, by omega⟩

private def T2SymInv (i : Fin 14) : Fin 14 :=
  match i.val with
  | 0 => ⟨6, by omega⟩
  | 1 => ⟨4, by omega⟩
  | 2 => ⟨13, by omega⟩
  | 3 => ⟨1, by omega⟩
  | 4 => ⟨0, by omega⟩
  | 5 => ⟨7, by omega⟩
  | 6 => ⟨10, by omega⟩
  | 7 => ⟨12, by omega⟩
  | 8 => ⟨3, by omega⟩
  | 9 => ⟨2, by omega⟩
  | 10 => ⟨11, by omega⟩
  | 11 => ⟨9, by omega⟩
  | 12 => ⟨5, by omega⟩
  | 13 => ⟨8, by omega⟩
  | _ => ⟨0, by omega⟩

private theorem T0_trans : IsTransversal 14 L14 T0 :=
  ⟨bijective_of_left_right_inv T0 T0ColInv (by decide) (by decide),
   bijective_of_left_right_inv _ T0SymInv (by decide) (by decide)⟩

private theorem T1_trans : IsTransversal 14 L14 T1 :=
  ⟨bijective_of_left_right_inv T1 T1ColInv (by decide) (by decide),
   bijective_of_left_right_inv _ T1SymInv (by decide) (by decide)⟩

private theorem T2_trans : IsTransversal 14 L14 T2 :=
  ⟨bijective_of_left_right_inv T2 T2ColInv (by decide) (by decide),
   bijective_of_left_right_inv _ T2SymInv (by decide) (by decide)⟩

private theorem T_no_triple : ∀ r : Fin 14, ¬ (T0 r = T1 r ∧ T1 r = T2 r) := by decide

theorem T0_T1_inter : ∀ r : Fin 14, T0 r = T1 r ↔ r = ⟨2, by omega⟩ := by decide
theorem T0_T2_inter : ∀ r : Fin 14, T0 r = T2 r ↔ r = ⟨1, by omega⟩ := by decide
theorem T1_T2_inter : ∀ r : Fin 14, T1 r = T2 r ↔ r = ⟨0, by omega⟩ := by decide

theorem order_14_good : GoodLatinSquare 14 L14 :=
  have ⟨hex, hunp⟩ := unpinned_of_three_transversals T0 T1 T2 T0_trans T1_trans T2_trans T_no_triple
  ⟨L14_isLatin, hex, L14_no_disjoint, hunp⟩

end GW26.Order14

namespace GW26

/-- Sporadic order `n = 14` (5 modified rows, 46 modified cells). -/
theorem order_14_exists :
    ∃ L : Fin 14 → Fin 14 → Fin 14, GoodLatinSquare 14 L :=
  ⟨Order14.L14, Order14.order_14_good⟩

end GW26
