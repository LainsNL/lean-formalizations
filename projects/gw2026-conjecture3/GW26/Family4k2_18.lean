module

public import GW26.Spec
public import GW26.Core

@[expose] public section

namespace GW26

/-! # Unified Family `n = 4k + 2` (`k ≥ 4`, parameterized by `m = k - 4`, `n = 4m + 18`)

Constructive, zero-`Classical.choice`, small-kernel formalization of `H_4k2_18`.
- Background step-1 perturbation modifies only even columns (`c % 2 = 0`):
  the 3-cycle `(0 → 2 → 4 → 0)`, the transposition `(3 ↔ 5)`, and bulk tail
  transpositions `(18 + 4t ↔ 20 + 4t)` for `0 ≤ t < m`. Odd columns are untouched.
- Local literal `ℤ`-valid trade occupies the `5 × 6` box `{0..4} × {6..11}` (20 changed cells),
  yielding head row extrema `sum_lo = -7`, `sum_hi = +10`, and three unique drop-1 peaks
  at `(1, 7)` (`Δ = +2`), `(2, 6)` (`Δ = +3`), and `(4, 8)` (`Δ = +1`).
- All arithmetic uses shifted `Nat` offsets `deltaOff = Δ + 4 ∈ [0, 7]`.
- Three branchless `3 × 18` shifted-interval affine caps (`cap0`: low shift `2`,
  `cap1`: high shift `2m + 10`, `cap2`: low shift `0`) certify three transversals
  with empty triple intersection for every `m : Nat`.
-/

private def allBelow18 : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, p => p k && allBelow18 k p

private theorem allBelow18_spec : ∀ {k : Nat} {p : Nat → Bool},
    allBelow18 k p = true → ∀ i, i < k → p i = true
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, p, h, i, hi => by
    have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    if heq : i = k then subst heq; exact h1
    else exact allBelow18_spec h2 i (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) heq)

private def tbl18 : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => tbl18 xs k

private def tbl2D18 : List (List Nat) → Nat → Nat → Nat
  | [], _, _ => 0
  | row :: _, 0, j => tbl18 row j
  | _ :: rows, i + 1, j => tbl2D18 rows i j

private theorem and_true_elim18 {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true :=
  Bool.and_eq_true_iff.mp h

private theorem blt_true_iff18 {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h

private theorem nat_mod_drop18 {a b c d n : Nat} :
    (a + b % n + c + d) % n = (a + b + c + d) % n := by
  rw [Nat.add_mod (a + b % n + c), Nat.add_mod (a + b % n), Nat.add_mod a,
      Nat.mod_mod, ← Nat.add_mod a, ← Nat.add_mod (a + b), ← Nat.add_mod]

private theorem bijective_comp18 {α β γ : Sort _} {f : β → γ} {g : α → β}
    (hf : Function.Bijective f) (hg : Function.Bijective g) :
    Function.Bijective (fun x => f (g x)) :=
  ⟨fun _ _ h => hg.1 (hf.1 h), fun z =>
    let ⟨y, hy⟩ := hf.2 z
    let ⟨x, hx⟩ := hg.2 y
    ⟨x, by dsimp only; rw [hx, hy]⟩⟩

private theorem nat_mod_two18 {a n : Nat} (h : a < 2 * n) :
    a % n = if a < n then a else a - n := by
  if hlt : a < n then
    simp only [hlt, ↓reduceIte]; exact Nat.mod_eq_of_lt hlt
  else
    simp only [hlt, ↓reduceIte]
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem nat_mod_even_mod2_18 (a n : Nat) (hn : n % 2 = 0) : (a % n) % 2 = a % 2 :=
  Nat.mod_mod_of_dvd a ⟨n / 2, by omega⟩

private theorem nat_mod_add_left_cancel18 {a b n : Nat} : (a % n + b) % n = (a + b) % n := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem nat_mod_add_right_cancel18 {a b n : Nat} : (a + b % n) % n = (a + b) % n := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem nat_mod_ne_of_diff_lt18 {a b n : Nat} (hlt : a < b) (hdiff : b - a < n) :
    a % n ≠ b % n := by
  intro heq
  have h1 := Nat.div_add_mod a n
  have h2 := Nat.div_add_mod b n
  if hq : a / n = b / n then
    rw [hq, heq] at h1; omega
  else
    have hle : a / n ≤ b / n := Nat.div_le_div_right (Nat.le_of_lt hlt)
    have hm := Nat.mul_le_mul_left n (show a / n + 1 ≤ b / n by omega)
    rw [Nat.mul_add, Nat.mul_one] at hm
    omega

private theorem nat_mod_ne_of_mod2_ne18 {a b n : Nat} (hn : n % 2 = 0) (hp : a % 2 ≠ b % 2) :
    a % n ≠ b % n := by
  intro heq
  have ha := nat_mod_even_mod2_18 a n hn
  have hb := nat_mod_even_mod2_18 b n hn
  rw [heq] at ha
  omega

private def addConstMod18 (n : Nat) (hn : 0 < n) (s : Nat) (x : Fin n) : Fin n :=
  ⟨(s + x.val) % n, Nat.mod_lt _ hn⟩

private def subConstMod18 (n : Nat) (hn : 0 < n) (s : Nat) (y : Fin n) : Fin n :=
  ⟨(y.val + n - s) % n, Nat.mod_lt _ hn⟩

private theorem addConstMod18_bijective (n : Nat) (hn : 0 < n) (s : Nat) (hs : s < n) :
    Function.Bijective (addConstMod18 n hn s) :=
  bijective_of_left_right_inv _ (subConstMod18 n hn s)
    (fun ⟨x, hx⟩ => Fin.ext <| by
      dsimp only [subConstMod18, addConstMod18]
      rw [nat_mod_two18 (a := s + x) (by omega)]
      split
      · rw [show s + x + n - s = x + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
      · rw [show s + x - n + n - s = x by omega, Nat.mod_eq_of_lt hx])
    (fun ⟨y, hy⟩ => Fin.ext <| by
      dsimp only [subConstMod18, addConstMod18]
      rw [nat_mod_two18 (a := y + n - s) (by omega)]
      split
      · rw [show s + (y + n - s) = y + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
      · rw [show s + (y + n - s - n) = y by omega, Nat.mod_eq_of_lt hy])

private def parShift18 (n : Nat) (hn : 0 < n) (p d : Nat) (x : Fin n) : Fin n :=
  if x.val % 2 = p then ⟨(x.val + d) % n, Nat.mod_lt _ hn⟩ else x

private theorem parShift18_bijective (n : Nat) (hn : 0 < n) (heven : n % 2 = 0)
    (p d : Nat) (hd : d ≤ n) (hde : d % 2 = 0) :
    Function.Bijective (parShift18 n hn p d) := by
  have inv : ∀ (a b : Nat), a + b = n → a % 2 = 0 → ∀ x : Fin n,
      parShift18 n hn p b (parShift18 n hn p a x) = x := by
    intro a b hab hae ⟨x, hx⟩
    dsimp only [parShift18]
    if hp : x % 2 = p then
      simp only [hp, ↓reduceIte]
      have hp' : (x + a) % n % 2 = p := by rw [nat_mod_even_mod2_18 _ n heven]; omega
      simp only [hp', ↓reduceIte]
      apply Fin.ext
      dsimp only
      rw [nat_mod_add_left_cancel18, Nat.add_assoc, hab, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    else
      simp only [hp, ↓reduceIte]
  exact bijective_of_left_right_inv _ (parShift18 n hn p (n - d))
    (inv d (n - d) (by omega) hde) (inv (n - d) d (by omega) (by omega))

/-! ## 1. Shifted Perturbation `deltaOff18 = Δ + 4` and Square `square18 m` -/

private def step1Off18 (r c : Nat) : Nat :=
  if c % 2 = 0 then
    if r = 0 ∨ r = 2 ∨ r = 3 then 6
    else if r = 4 then 0
    else if r = 5 then 2
    else if 18 ≤ r then
      if (r - 18) % 4 = 0 then 6
      else if (r - 18) % 4 = 2 then 2
      else 4
    else 4
  else 4

private def tradeBoxOff18 : List (List Nat) :=
  [[6, 4, 5, 6, 4, 5], [4, 6, 3, 3, 5, 3], [7, 4, 4, 5, 6, 4], [5, 5, 5, 5, 6, 4], [0, 1, 5, 1, 1, 4]]

private def deltaOff18 (r c : Nat) : Nat :=
  if r ≤ 4 ∧ 6 ≤ c ∧ c ≤ 11 then
    tbl2D18 tradeBoxOff18 r (c - 6)
  else step1Off18 r c

private theorem deltaOff18_eq_step1 (r c : Nat) (h : 5 ≤ r ∨ c < 6 ∨ 12 ≤ c) :
    deltaOff18 r c = step1Off18 r c := by
  have hn : ¬ (r ≤ 4 ∧ 6 ≤ c ∧ c ≤ 11) := by omega
  simp only [deltaOff18, hn, ↓reduceIte]

private theorem step1Off18_mod2 (r c₁ c₂ : Nat) (h : c₁ % 2 = c₂ % 2) :
    step1Off18 r c₁ = step1Off18 r c₂ := by
  simp only [step1Off18, h]

private def step1Sq18 (m : Nat) (r c : Fin (2 * (2 * m + 9))) : Fin (2 * (2 * m + 9)) :=
  ⟨(r.val + c.val + step1Off18 r.val c.val + (4 * m + 14)) % (2 * (2 * m + 9)), Nat.mod_lt _ (by omega)⟩

private def square18 (m : Nat) (r c : Fin (2 * (2 * m + 9))) : Fin (2 * (2 * m + 9)) :=
  ⟨(r.val + c.val + deltaOff18 r.val c.val + (4 * m + 14)) % (2 * (2 * m + 9)), Nat.mod_lt _ (by omega)⟩

/-! ## 2. Latin Property via Explicit Step-1 and Local-Trade Inverses -/

private def colStep1_18 (c r : Nat) : Nat :=
  if c % 2 = 0 then
    if r = 0 then 2
    else if r = 2 then 4
    else if r = 4 then 0
    else if r = 3 then 5
    else if r = 5 then 3
    else if 18 ≤ r then
      if (r - 18) % 4 = 0 then r + 2
      else if (r - 18) % 4 = 2 then r - 2
      else r
    else r
  else r

private def colStep1Inv_18 (c r : Nat) : Nat :=
  if c % 2 = 0 then
    if r = 0 then 4
    else if r = 2 then 0
    else if r = 4 then 2
    else if r = 3 then 5
    else if r = 5 then 3
    else if 18 ≤ r then
      if (r - 18) % 4 = 0 then r + 2
      else if (r - 18) % 4 = 2 then r - 2
      else r
    else r
  else r

private theorem colStep1_18_props (m c r : Nat) (hr : r < 2 * (2 * m + 9)) :
    colStep1_18 c r < 2 * (2 * m + 9) ∧
    colStep1Inv_18 c r < 2 * (2 * m + 9) ∧
    colStep1Inv_18 c (colStep1_18 c r) = r ∧
    colStep1_18 c (colStep1Inv_18 c r) = r ∧
    r + step1Off18 r c = colStep1_18 c r + 4 := by
  if hpar : c % 2 = 0 then
    if hr6 : r < 6 then
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 :=
        if h : r = 0 then Or.inl h
        else if h : r = 1 then Or.inr (Or.inl h)
        else if h : r = 2 then Or.inr (Or.inr (Or.inl h))
        else if h : r = 3 then Or.inr (Or.inr (Or.inr (Or.inl h)))
        else if h : r = 4 then Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        else Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [colStep1_18, colStep1Inv_18, step1Off18, hpar, ↓reduceIte, or_true, true_or,
          or_false, show ¬ (1 = 0) by decide, show ¬ (1 = 2) by decide, show ¬ (1 = 3) by decide,
          show ¬ (1 = 4) by decide, show ¬ (1 = 5) by decide, show ¬ (18 ≤ 1) by decide,
          show ¬ (2 = 0) by decide, show ¬ (3 = 0) by decide, show ¬ (3 = 2) by decide,
          show ¬ (3 = 4) by decide, show ¬ (4 = 0) by decide, show ¬ (4 = 2) by decide,
          show ¬ (4 = 3) by decide, show ¬ (5 = 0) by decide, show ¬ (5 = 2) by decide,
          show ¬ (5 = 3) by decide, show ¬ (5 = 4) by decide] <;>
        exact ⟨by omega, by omega, trivial, trivial, trivial⟩
    else if h18 : 18 ≤ r then
      have hc_eq : ∀ x, 18 ≤ x → colStep1_18 c x =
          if (x - 18) % 4 = 0 then x + 2 else if (x - 18) % 4 = 2 then x - 2 else x := fun x hx => by
        simp only [colStep1_18, hpar, show x ≠ 0 by omega, show x ≠ 2 by omega,
          show x ≠ 4 by omega, show x ≠ 3 by omega, show x ≠ 5 by omega, hx, ↓reduceIte]
      have hi_eq : ∀ x, 18 ≤ x → colStep1Inv_18 c x =
          if (x - 18) % 4 = 0 then x + 2 else if (x - 18) % 4 = 2 then x - 2 else x := fun x hx => by
        simp only [colStep1Inv_18, hpar, show x ≠ 0 by omega, show x ≠ 2 by omega,
          show x ≠ 4 by omega, show x ≠ 3 by omega, show x ≠ 5 by omega, hx, ↓reduceIte]
      have ho_eq : step1Off18 r c =
          if (r - 18) % 4 = 0 then 6 else if (r - 18) % 4 = 2 then 2 else 4 := by
        simp only [step1Off18, hpar, show r ≠ 0 by omega, show r ≠ 2 by omega,
          show r ≠ 3 by omega, show r ≠ 4 by omega, show r ≠ 5 by omega, or_self, h18, ↓reduceIte]
      if hm0 : (r - 18) % 4 = 0 then
        have h1 : colStep1_18 c r = r + 2 := by rw [hc_eq r h18]; simp only [hm0, ↓reduceIte]
        have h2 : colStep1Inv_18 c r = r + 2 := by rw [hi_eq r h18]; simp only [hm0, ↓reduceIte]
        have h3 : colStep1Inv_18 c (r + 2) = r := by rw [hi_eq (r + 2) (by omega)]; simp only [show (r + 2 - 18) % 4 = 2 by omega, show (2 : Nat) ≠ 0 by decide, ↓reduceIte]; omega
        have h4 : colStep1_18 c (r + 2) = r := by rw [hc_eq (r + 2) (by omega)]; simp only [show (r + 2 - 18) % 4 = 2 by omega, show (2 : Nat) ≠ 0 by decide, ↓reduceIte]; omega
        have h5 : step1Off18 r c = 6 := by rw [ho_eq]; simp only [hm0, ↓reduceIte]
        rw [h1, h2, h3, h4, h5]; exact ⟨by omega, by omega, rfl, rfl, rfl⟩
      else if hm2 : (r - 18) % 4 = 2 then
        rw [hc_eq r h18, hi_eq r h18, ho_eq]
        simp only [hm2, show (2 : Nat) ≠ 0 by decide, ↓reduceIte,
          hc_eq (r - 2) (by omega), hi_eq (r - 2) (by omega),
          show (r - 2 - 18) % 4 = 0 by omega]
        exact ⟨by omega, by omega, by omega, by omega, by omega⟩
      else
        rw [hc_eq r h18, hi_eq r h18, ho_eq]
        simp only [hm0, hm2, ↓reduceIte, hc_eq r h18, hi_eq r h18]
        exact ⟨hr, hr, trivial, trivial, trivial⟩
    else
      simp only [colStep1_18, colStep1Inv_18, step1Off18, hpar, show r ≠ 0 by omega,
        show r ≠ 2 by omega, show r ≠ 3 by omega, show r ≠ 4 by omega, show r ≠ 5 by omega,
        or_self, h18, ↓reduceIte]
      exact ⟨hr, hr, trivial, trivial, trivial⟩
  else
    simp only [colStep1_18, colStep1Inv_18, step1Off18, hpar, ↓reduceIte]
    exact ⟨hr, hr, trivial, trivial, trivial⟩

private theorem row_step1_eq18 (m r c d : Nat)
    (hd : (step1Off18 r c + (4 * m + 14)) % (2 * (2 * m + 9)) = if c % 2 = 0 then d else 0) :
    (r + c + step1Off18 r c + (4 * m + 14)) % (2 * (2 * m + 9)) =
      (r + (if c % 2 = 0 then (c + d) % (2 * (2 * m + 9)) else c)) % (2 * (2 * m + 9)) := by
  let N := 2 * (2 * m + 9)
  have h1 : (r + c + step1Off18 r c + (4 * m + 14)) % N =
      (r + (c + (step1Off18 r c + (4 * m + 14)) % N)) % N := by
    calc (r + c + step1Off18 r c + (4 * m + 14)) % N
        = (r + (c + (step1Off18 r c + (4 * m + 14)))) % N := by
            rw [Nat.add_assoc r c, Nat.add_assoc r, Nat.add_assoc c]
      _ = (r + (c + (step1Off18 r c + (4 * m + 14))) % N) % N :=
            nat_mod_add_right_cancel18.symm
      _ = (r + (c + (step1Off18 r c + (4 * m + 14)) % N) % N) % N :=
            congrArg (fun t => (r + t) % N) nat_mod_add_right_cancel18.symm
      _ = (r + (c + (step1Off18 r c + (4 * m + 14)) % N)) % N :=
            nat_mod_add_right_cancel18
  rw [h1, hd]
  split
  · rw [nat_mod_add_right_cancel18]
  · rw [Nat.add_zero]

private theorem step1Sq18_isLatin (m : Nat) : IsLatin (2 * (2 * m + 9)) (step1Sq18 m) := by
  have hn : 0 < 2 * (2 * m + 9) := by omega
  have hev : (2 * (2 * m + 9)) % 2 = 0 := Nat.mul_mod_right 2 _
  constructor
  · intro r
    let mk (d : Nat) (hd : d ≤ 2 * (2 * m + 9)) (hde : d % 2 = 0)
        (h : ∀ c, (step1Off18 r.val c + (4 * m + 14)) % (2 * (2 * m + 9)) = if c % 2 = 0 then d else 0) :
        Function.Bijective (fun c => step1Sq18 m r c) := by
      have hfn : (fun c => step1Sq18 m r c) =
          fun c => addConstMod18 _ hn r.val (parShift18 _ hn 0 d c) :=
        funext fun c => Fin.ext (by
          dsimp only [step1Sq18, addConstMod18, parShift18]
          have eq := row_step1_eq18 m r.val c.val d (h c.val)
          if hp : c.val % 2 = 0 then simp only [hp, ↓reduceIte] at eq ⊢; exact eq
          else simp only [hp, ↓reduceIte] at eq ⊢; exact eq)
      rw [hfn]
      exact bijective_comp18 (addConstMod18_bijective _ hn r.val r.isLt)
        (parShift18_bijective _ hn hev 0 d hd hde)
    have m6 : (6 + (4 * m + 14)) % (2 * (2 * m + 9)) = 2 := by
      rw [show 6 + (4 * m + 14) = 2 + 2 * (2 * m + 9) by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    have m4 : (4 + (4 * m + 14)) % (2 * (2 * m + 9)) = 0 := by
      rw [show 4 + (4 * m + 14) = 2 * (2 * m + 9) by omega, Nat.mod_self]
    have m2 : (2 + (4 * m + 14)) % (2 * (2 * m + 9)) = 4 * m + 16 := by
      rw [show 2 + (4 * m + 14) = 4 * m + 16 by omega]; exact Nat.mod_eq_of_lt (by omega)
    have m0 : (0 + (4 * m + 14)) % (2 * (2 * m + 9)) = 4 * m + 14 := by
      rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    if h023 : r.val = 0 ∨ r.val = 2 ∨ r.val = 3 then
      exact mk 2 (by omega) rfl (fun c => by
        if hc : c % 2 = 0 then simp only [step1Off18, hc, h023, ↓reduceIte]; exact m6
        else simp only [step1Off18, hc, ↓reduceIte]; exact m4)
    else if h4 : r.val = 4 then
      exact mk (4 * m + 14) (by omega) (by omega) (fun c => by
        if hc : c % 2 = 0 then simp only [step1Off18, hc, h4, ↓reduceIte]; exact m0
        else simp only [step1Off18, hc, ↓reduceIte]; exact m4)
    else if h5 : r.val = 5 then
      exact mk (4 * m + 16) (by omega) (by omega) (fun c => by
        if hc : c % 2 = 0 then simp only [step1Off18, hc, h5, ↓reduceIte]; exact m2
        else simp only [step1Off18, hc, ↓reduceIte]; exact m4)
    else if ht0 : 18 ≤ r.val ∧ (r.val - 18) % 4 = 0 then
      exact mk 2 (by omega) rfl (fun c => by
        if hc : c % 2 = 0 then simp only [step1Off18, hc, h023, h4, h5, ht0.1, ht0.2, ↓reduceIte]; exact m6
        else simp only [step1Off18, hc, ↓reduceIte]; exact m4)
    else if ht2 : 18 ≤ r.val ∧ (r.val - 18) % 4 = 2 then
      exact mk (4 * m + 16) (by omega) (by omega) (fun c => by
        if hc : c % 2 = 0 then simp only [step1Off18, hc, h023, h4, h5, ht2.1, ht2.2, show (2 : Nat) ≠ 0 by decide, ↓reduceIte]; exact m2
        else simp only [step1Off18, hc, ↓reduceIte]; exact m4)
    else
      exact mk 0 (by omega) rfl (fun c => by
        have hv : step1Off18 r.val c = 4 := by
          if hc : c % 2 = 0 then
            simp only [step1Off18, hc, h023, h4, h5, ↓reduceIte]
            if hge : 18 ≤ r.val then
              have a : (r.val - 18) % 4 ≠ 0 := fun h => ht0 ⟨hge, h⟩
              have b : (r.val - 18) % 4 ≠ 2 := fun h => ht2 ⟨hge, h⟩
              simp only [hge, a, b, ↓reduceIte]
            else
              simp only [hge, ↓reduceIte]
          else
            simp only [step1Off18, hc, ↓reduceIte]
        rw [hv, m4]; simp only [ite_self])
  · intro c
    let φ : Fin (2 * (2 * m + 9)) → Fin (2 * (2 * m + 9)) :=
      fun r => ⟨colStep1_18 c.val r.val, (colStep1_18_props m c.val r.val r.isLt).1⟩
    let ψ : Fin (2 * (2 * m + 9)) → Fin (2 * (2 * m + 9)) :=
      fun r => ⟨colStep1Inv_18 c.val r.val, (colStep1_18_props m c.val r.val r.isLt).2.1⟩
    have hfn : (fun r => step1Sq18 m r c) = fun r => addConstMod18 _ hn c.val (φ r) :=
      funext fun r => Fin.ext (by
        dsimp only [step1Sq18, addConstMod18, φ]
        have hv := (colStep1_18_props m c.val r.val r.isLt).2.2.2.2
        rw [show r.val + c.val + step1Off18 r.val c.val + (4 * m + 14) =
            (c.val + colStep1_18 c.val r.val) + 2 * (2 * m + 9) by omega, Nat.add_mod_right])
    rw [hfn]
    exact bijective_comp18 (addConstMod18_bijective _ hn c.val c.isLt)
      (bijective_of_left_right_inv φ ψ
        (fun r => Fin.ext (colStep1_18_props m c.val r.val r.isLt).2.2.1)
        (fun r => Fin.ext (colStep1_18_props m c.val r.val r.isLt).2.2.2.1))

private def tradeRowTbl18 : List (List Nat) :=
  [[6, 7, 9, 11, 8, 10], [6, 9, 7, 8, 11, 10], [9, 7, 6, 8, 10, 11], [7, 6, 9, 8, 10, 11], [6, 8, 9, 10, 7, 11]]

private def tradeRowInvTbl18 : List (List Nat) :=
  [[6, 7, 10, 8, 11, 9], [6, 8, 9, 7, 11, 10], [8, 7, 9, 6, 10, 11], [7, 6, 9, 8, 10, 11], [6, 10, 7, 8, 9, 11]]

private def tradeColTbl18 : List (List Nat) :=
  [[0, 1, 3, 2, 4], [0, 3, 2, 4, 1], [1, 4, 0, 2, 3], [2, 0, 3, 4, 1], [4, 0, 2, 3, 1], [1, 0, 2, 3, 4]]

private def tradeColInvTbl18 : List (List Nat) :=
  [[0, 1, 3, 2, 4], [0, 4, 2, 1, 3], [2, 0, 3, 4, 1], [1, 4, 0, 2, 3], [1, 4, 2, 3, 0], [1, 0, 2, 3, 4]]

private def tradeRow18 (r c : Nat) : Nat :=
  if r ≤ 4 ∧ 6 ≤ c ∧ c ≤ 11 then tbl2D18 tradeRowTbl18 r (c - 6) else c

private def tradeRowInv18 (r c : Nat) : Nat :=
  if r ≤ 4 ∧ 6 ≤ c ∧ c ≤ 11 then tbl2D18 tradeRowInvTbl18 r (c - 6) else c

private def tradeCol18 (c r : Nat) : Nat :=
  if 6 ≤ c ∧ c ≤ 11 ∧ r ≤ 4 then tbl2D18 tradeColTbl18 (c - 6) r else r

private def tradeColInv18 (c r : Nat) : Nat :=
  if 6 ≤ c ∧ c ≤ 11 ∧ r ≤ 4 then tbl2D18 tradeColInvTbl18 (c - 6) r else r

private def checkTradeRow18 : Bool :=
  allBelow18 5 fun r =>
    allBelow18 6 fun i =>
      let c := i + 6
      let c' := tradeRow18 r c
      let ci := tradeRowInv18 r c
      Nat.ble c' 11 && Nat.ble ci 11 &&
      Nat.beq (tradeRowInv18 r c') c && Nat.beq (tradeRow18 r ci) c &&
      Nat.beq (c + deltaOff18 r c) (c' + step1Off18 r c')

private def checkTradeCol18 : Bool :=
  allBelow18 6 fun i =>
    let c := i + 6
    allBelow18 5 fun r =>
      let r' := tradeCol18 c r
      let ri := tradeColInv18 c r
      Nat.ble r' 4 && Nat.ble ri 4 &&
      Nat.beq (tradeColInv18 c r') r && Nat.beq (tradeCol18 c ri) r &&
      Nat.beq (r + deltaOff18 r c) (r' + step1Off18 r' c)

private theorem checkTradeRow18_ok : checkTradeRow18 = true := rfl
private theorem checkTradeCol18_ok : checkTradeCol18 = true := rfl

private theorem outside_col18 {c : Nat} (h : ¬ (6 ≤ c ∧ c ≤ 11)) : c < 6 ∨ 12 ≤ c :=
  if h1 : c < 6 then Or.inl h1
  else if h2 : 12 ≤ c then Or.inr h2
  else absurd ⟨Nat.le_of_not_lt h1, Nat.le_of_lt_succ (Nat.lt_of_not_ge h2)⟩ h

private theorem outside_win18 {r c : Nat} (h : ¬ (r ≤ 4 ∧ 6 ≤ c ∧ c ≤ 11)) :
    5 ≤ r ∨ c < 6 ∨ 12 ≤ c :=
  if hr : 5 ≤ r then Or.inl hr
  else Or.inr (outside_col18 (fun hc => h ⟨Nat.le_of_lt_succ (Nat.lt_of_not_ge hr), hc⟩))

private theorem tradeRow18_props (r c n : Nat) (hn : 18 ≤ n) (hc : c < n) :
    tradeRow18 r c < n ∧ tradeRowInv18 r c < n ∧
    tradeRowInv18 r (tradeRow18 r c) = c ∧ tradeRow18 r (tradeRowInv18 r c) = c ∧
    c + deltaOff18 r c = tradeRow18 r c + step1Off18 r (tradeRow18 r c) := by
  if hwin : r ≤ 4 ∧ 6 ≤ c ∧ c ≤ 11 then
    have h := allBelow18_spec (allBelow18_spec checkTradeRow18_ok r (by omega)) (c - 6) (by omega)
    rw [show c - 6 + 6 = c by omega] at h
    have ⟨a, h5⟩ := and_true_elim18 h
    have ⟨b, h4⟩ := and_true_elim18 a
    have ⟨d, h3⟩ := and_true_elim18 b
    have ⟨h1, h2⟩ := and_true_elim18 d
    exact ⟨Nat.lt_of_le_of_lt (Nat.le_of_ble_eq_true h1) (by omega),
           Nat.lt_of_le_of_lt (Nat.le_of_ble_eq_true h2) (by omega),
           Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5⟩
  else
    have h1 : tradeRow18 r c = c := by simp only [tradeRow18, hwin, ↓reduceIte]
    have h2 : tradeRowInv18 r c = c := by simp only [tradeRowInv18, hwin, ↓reduceIte]
    rw [h1, h2, h1, deltaOff18_eq_step1 r c (outside_win18 hwin)]
    exact ⟨hc, hc, rfl, rfl, rfl⟩

private theorem tradeCol18_props (c r n : Nat) (hn : 18 ≤ n) (hr : r < n) :
    tradeCol18 c r < n ∧ tradeColInv18 c r < n ∧
    tradeColInv18 c (tradeCol18 c r) = r ∧ tradeCol18 c (tradeColInv18 c r) = r ∧
    r + deltaOff18 r c = tradeCol18 c r + step1Off18 (tradeCol18 c r) c := by
  if hwin : 6 ≤ c ∧ c ≤ 11 ∧ r ≤ 4 then
    have h := allBelow18_spec (allBelow18_spec checkTradeCol18_ok (c - 6) (by omega)) r (by omega)
    rw [show c - 6 + 6 = c by omega] at h
    have ⟨a, h5⟩ := and_true_elim18 h
    have ⟨b, h4⟩ := and_true_elim18 a
    have ⟨d, h3⟩ := and_true_elim18 b
    have ⟨h1, h2⟩ := and_true_elim18 d
    exact ⟨Nat.lt_of_le_of_lt (Nat.le_of_ble_eq_true h1) (by omega),
           Nat.lt_of_le_of_lt (Nat.le_of_ble_eq_true h2) (by omega),
           Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5⟩
  else
    have h1 : tradeCol18 c r = r := by simp only [tradeCol18, hwin, ↓reduceIte]
    have h2 : tradeColInv18 c r = r := by simp only [tradeColInv18, hwin, ↓reduceIte]
    rw [h1, h2, h1, deltaOff18_eq_step1 r c (outside_win18 (fun ⟨a, b, d⟩ => hwin ⟨b, d, a⟩))]
    exact ⟨hr, hr, rfl, rfl, rfl⟩

private theorem square18_isLatin (m : Nat) : IsLatin (2 * (2 * m + 9)) (square18 m) := by
  have h1 := step1Sq18_isLatin m
  have hn : 18 ≤ 2 * (2 * m + 9) := by omega
  constructor
  · intro r
    let φ : Fin (2 * (2 * m + 9)) → Fin (2 * (2 * m + 9)) :=
      fun c => ⟨tradeRow18 r.val c.val, (tradeRow18_props r.val c.val _ hn c.isLt).1⟩
    let ψ : Fin (2 * (2 * m + 9)) → Fin (2 * (2 * m + 9)) :=
      fun c => ⟨tradeRowInv18 r.val c.val, (tradeRow18_props r.val c.val _ hn c.isLt).2.1⟩
    have hφ := bijective_of_left_right_inv φ ψ
      (fun c => Fin.ext (tradeRow18_props r.val c.val _ hn c.isLt).2.2.1)
      (fun c => Fin.ext (tradeRow18_props r.val c.val _ hn c.isLt).2.2.2.1)
    have heq : (fun c => square18 m r c) = fun c => step1Sq18 m r (φ c) :=
      funext fun c => Fin.ext (by
        dsimp only [square18, step1Sq18, φ]
        have hd := (tradeRow18_props r.val c.val _ hn c.isLt).2.2.2.2
        rw [Nat.add_assoc r.val c.val, hd, ← Nat.add_assoc r.val])
    rw [heq]
    exact bijective_comp18 (f := fun c => step1Sq18 m r c) (h1.1 r) hφ
  · intro c
    let φ : Fin (2 * (2 * m + 9)) → Fin (2 * (2 * m + 9)) :=
      fun r => ⟨tradeCol18 c.val r.val, (tradeCol18_props c.val r.val _ hn r.isLt).1⟩
    let ψ : Fin (2 * (2 * m + 9)) → Fin (2 * (2 * m + 9)) :=
      fun r => ⟨tradeColInv18 c.val r.val, (tradeCol18_props c.val r.val _ hn r.isLt).2.1⟩
    have hφ := bijective_of_left_right_inv φ ψ
      (fun r => Fin.ext (tradeCol18_props c.val r.val _ hn r.isLt).2.2.1)
      (fun r => Fin.ext (tradeCol18_props c.val r.val _ hn r.isLt).2.2.2.1)
    have heq : (fun r => square18 m r c) = fun r => step1Sq18 m (φ r) c :=
      funext fun r => Fin.ext (by
        dsimp only [square18, step1Sq18, φ]
        have hd := (tradeCol18_props c.val r.val _ hn r.isLt).2.2.2.2
        rw [Nat.add_right_comm r.val c.val, hd, ← Nat.add_right_comm _ c.val])
    rw [heq]
    exact bijective_comp18 (f := fun r => step1Sq18 m r c) (h1.2 c) hφ

/-! ## 3. No Disjoint Transversals via Three-Peak Parity Bound (`sum_lo = -7 - 2m`, `sum_hi = 10 + 2m`) -/

private def loOff18 (r : Nat) : Nat :=
  if r = 1 then 3
  else if r = 4 then 0
  else if r = 5 then 2
  else if 18 ≤ r ∧ (r - 18) % 4 = 2 then 2
  else 4

private def hiOff18 (r : Nat) : Nat :=
  if r = 0 ∨ r = 1 ∨ r = 3 then 6
  else if r = 2 then 7
  else if r = 4 then 5
  else if 18 ≤ r ∧ (r - 18) % 4 = 0 then 6
  else 4

private def checkRowBounds18 : Bool :=
  (allBelow18 6 fun r =>
    allBelow18 6 fun i =>
      let d := deltaOff18 r (i + 6)
      Nat.ble (loOff18 r) d && Nat.ble d (hiOff18 r)) &&
  (allBelow18 6 fun r =>
    allBelow18 2 fun p =>
      let d := step1Off18 r p
      Nat.ble (loOff18 r) d && Nat.ble d (hiOff18 r))

private def checkPeaks18 : Bool :=
  allBelow18 6 fun i =>
    let c := i + 6
    (Nat.beq c 7 || Nat.ble (deltaOff18 1 c) 5) &&
    (Nat.beq c 6 || Nat.ble (deltaOff18 2 c) 6) &&
    (Nat.beq c 8 || Nat.ble (deltaOff18 4 c) 4)

private theorem checkRowBounds18_ok : checkRowBounds18 = true := rfl
private theorem checkPeaks18_ok : checkPeaks18 = true := rfl

private theorem deltaOff18_bounds (r c : Nat) : loOff18 r ≤ deltaOff18 r c ∧ deltaOff18 r c ≤ hiOff18 r := by
  if hr : r < 6 then
    have ⟨hb1, hb2⟩ := and_true_elim18 checkRowBounds18_ok
    if hc : 6 ≤ c ∧ c ≤ 11 then
      have h := allBelow18_spec (allBelow18_spec hb1 r hr) (c - 6) (by omega)
      rw [show c - 6 + 6 = c by omega] at h
      have ⟨h1, h2⟩ := and_true_elim18 h
      exact ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2⟩
    else
      rw [deltaOff18_eq_step1 r c (Or.inr (outside_col18 hc)),
          step1Off18_mod2 r c (c % 2) (Nat.mod_mod c 2).symm]
      have ⟨h1, h2⟩ := and_true_elim18 (allBelow18_spec (allBelow18_spec hb2 r hr) (c % 2) (Nat.mod_lt c (by decide)))
      exact ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2⟩
  else
    rw [deltaOff18_eq_step1 r c (Or.inl (by omega))]
    unfold loOff18 hiOff18 step1Off18
    simp only [show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega,
      show r ≠ 3 by omega, show r ≠ 4 by omega, show r ≠ 5 by omega, or_self, ↓reduceIte]
    if h18 : 18 ≤ r then
      simp only [h18, true_and, ↓reduceIte]
      if hc : c % 2 = 0 then
        simp only [hc, ↓reduceIte]
        if hm0 : (r - 18) % 4 = 0 then
          simp only [hm0, show (0 : Nat) ≠ 2 by decide, ↓reduceIte]; exact ⟨by decide, by decide⟩
        else if hm2 : (r - 18) % 4 = 2 then
          simp only [hm2, show (2 : Nat) ≠ 0 by decide, ↓reduceIte]; exact ⟨by decide, by decide⟩
        else
          simp only [hm0, hm2, ↓reduceIte]; exact ⟨by decide, by decide⟩
      else
        simp only [hc, ↓reduceIte]; split <;> split <;> exact ⟨by decide, by decide⟩
    else
      simp only [h18, false_and, ↓reduceIte]; split <;> exact ⟨by decide, by decide⟩

private theorem peak_bounds18 (c : Nat) :
    (c ≠ 7 → deltaOff18 1 c ≤ 5) ∧ (c ≠ 6 → deltaOff18 2 c ≤ 6) ∧ (c ≠ 8 → deltaOff18 4 c ≤ 4) := by
  if hc : 6 ≤ c ∧ c ≤ 11 then
    have h := allBelow18_spec checkPeaks18_ok (c - 6) (by omega)
    rw [show c - 6 + 6 = c by omega] at h
    have ⟨h01, h2⟩ := and_true_elim18 h
    have ⟨h0, h1⟩ := and_true_elim18 h01
    refine ⟨fun hne => ?_, fun hne => ?_, fun hne => ?_⟩
    · rcases Bool.or_eq_true_iff.mp h0 with e | b
      · exact absurd (Nat.eq_of_beq_eq_true e) hne
      · exact Nat.le_of_ble_eq_true b
    · rcases Bool.or_eq_true_iff.mp h1 with e | b
      · exact absurd (Nat.eq_of_beq_eq_true e) hne
      · exact Nat.le_of_ble_eq_true b
    · rcases Bool.or_eq_true_iff.mp h2 with e | b
      · exact absurd (Nat.eq_of_beq_eq_true e) hne
      · exact Nat.le_of_ble_eq_true b
  else
    have hout : c < 6 ∨ 12 ≤ c := outside_col18 hc
    refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
    · rw [deltaOff18_eq_step1 1 c (Or.inr hout)]; unfold step1Off18; split <;> decide
    · rw [deltaOff18_eq_step1 2 c (Or.inr hout)]; unfold step1Off18; split <;> decide
    · rw [deltaOff18_eq_step1 4 c (Or.inr hout)]; unfold step1Off18; split <;> decide

private theorem loOff18_tail (r : Nat) (hr : 18 ≤ r) :
    loOff18 r = if (r - 18) % 4 = 2 then 2 else 4 := by
  simp only [loOff18, hr, true_and, show r ≠ 1 by omega, show r ≠ 4 by omega,
    show r ≠ 5 by omega, ↓reduceIte]

private theorem hiOff18_tail (r : Nat) (hr : 18 ≤ r) :
    hiOff18 r = if (r - 18) % 4 = 0 then 6 else 4 := by
  simp only [hiOff18, hr, true_and, show r ≠ 0 by omega, show r ≠ 1 by omega,
    show r ≠ 2 by omega, show r ≠ 3 by omega, show r ≠ 4 by omega, or_self, ↓reduceIte]

private theorem finSum_eq_cast18 {n₁ n₂ : Nat} (h : n₁ = n₂) (f : Nat → Int) :
    finSum (fun i : Fin n₁ => f i.val) = finSum (fun i : Fin n₂ => f i.val) := by
  subst h; rfl

private theorem finSum_blocks18 (f : Nat → Int) (blk : Int)
    (hblk : ∀ t : Nat, f (18 + 4 * t) + f (18 + (4 * t + 1)) +
      f (18 + (4 * t + 2)) + f (18 + (4 * t + 3)) = blk) :
    ∀ m : Nat, finSum (fun j : Fin (4 * m) => f (18 + j.val)) = (m : Int) * blk
  | 0 => by simp only [Nat.mul_zero, finSum_zero, Int.natCast_zero, Int.zero_mul]
  | m + 1 => by
    rw [finSum_eq_cast18 (f := fun x => f (18 + x)) (show 4 * (m + 1) = (4 * m + 3) + 1 by omega)]
    simp only [finSum_succ, Fin.val_castSucc, Fin.val_last]
    rw [finSum_blocks18 f blk hblk m, Int.add_assoc, Int.add_assoc, Int.add_assoc,
        ← Int.add_assoc (f (18 + 4 * m)), ← Int.add_assoc (f (18 + 4 * m) + _), hblk m,
        Int.natCast_add, Int.add_mul, show ((1 : Nat) : Int) = 1 from rfl, Int.one_mul]

private theorem sum_lo_cap18 : finSum (fun i : Fin 18 => (loOff18 i.val : Int) - 4) = -7 := rfl
private theorem sum_hi_cap18 : finSum (fun i : Fin 18 => (hiOff18 i.val : Int) - 4) = 10 := rfl

private theorem lo_block18 (t : Nat) :
    ((loOff18 (18 + 4 * t) : Int) - 4) + ((loOff18 (18 + (4 * t + 1)) : Int) - 4) +
    ((loOff18 (18 + (4 * t + 2)) : Int) - 4) + ((loOff18 (18 + (4 * t + 3)) : Int) - 4) = -2 := by
  rw [loOff18_tail _ (by omega), loOff18_tail _ (by omega),
      loOff18_tail _ (by omega), loOff18_tail _ (by omega)]
  simp only [Nat.add_sub_cancel_left, Nat.mul_mod_right,
    show (4 * t + 1) % 4 = 1 by omega, show (4 * t + 2) % 4 = 2 by omega,
    show (4 * t + 3) % 4 = 3 by omega, ↓reduceIte,
    show (0 : Nat) ≠ 2 by decide, show (1 : Nat) ≠ 2 by decide, show (3 : Nat) ≠ 2 by decide]
  rfl

private theorem hi_block18 (t : Nat) :
    ((hiOff18 (18 + 4 * t) : Int) - 4) + ((hiOff18 (18 + (4 * t + 1)) : Int) - 4) +
    ((hiOff18 (18 + (4 * t + 2)) : Int) - 4) + ((hiOff18 (18 + (4 * t + 3)) : Int) - 4) = 2 := by
  rw [hiOff18_tail _ (by omega), hiOff18_tail _ (by omega),
      hiOff18_tail _ (by omega), hiOff18_tail _ (by omega)]
  simp only [Nat.add_sub_cancel_left, Nat.mul_mod_right,
    show (4 * t + 1) % 4 = 1 by omega, show (4 * t + 2) % 4 = 2 by omega,
    show (4 * t + 3) % 4 = 3 by omega, ↓reduceIte,
    show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 0 by decide]
  rfl

private theorem square18_mod_delta (m r c d : Nat) :
    (((r + c + d + (4 * m + 14)) % (2 * (2 * m + 9)) : Nat) : Int) % (2 * ((2 * m + 9 : Nat) : Int)) =
      ((r : Int) + (c : Int) + ((d : Int) - 4)) % (2 * ((2 * m + 9 : Nat) : Int)) := by
  rw [Int.natCast_emod, Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl, Int.emod_emod]
  have h : ((r + c + d + (4 * m + 14) : Nat) : Int) =
      ((r : Int) + (c : Int) + ((d : Int) - 4)) + (2 * ((2 * m + 9 : Nat) : Int)) * 1 := by omega
  rw [h, Int.add_mul_emod_self_left]

private theorem square18_noDisjoint (m : Nat) :
    HasNoDisjointTransversals (2 * (2 * m + 9)) (square18 m) := by
  let lo : Fin (2 * (2 * m + 9)) → Int := fun r => (loOff18 r.val : Int) - 4
  let hi : Fin (2 * (2 * m + 9)) → Int := fun r => (hiOff18 r.val : Int) - 4
  have hsplit : 2 * (2 * m + 9) = 18 + 4 * m := by omega
  have hlo : finSum lo = -7 + (m : Int) * (-2) := by
    change finSum (fun i : Fin (2 * (2 * m + 9)) => (loOff18 i.val : Int) - 4) = _
    rw [finSum_eq_cast18 (f := fun x => (loOff18 x : Int) - 4) hsplit, finSum_split,
        sum_lo_cap18, finSum_blocks18 (fun x => (loOff18 x : Int) - 4) (-2) lo_block18 m]
  have hhi : finSum hi = 10 + (m : Int) * 2 := by
    change finSum (fun i : Fin (2 * (2 * m + 9)) => (hiOff18 i.val : Int) - 4) = _
    rw [finSum_eq_cast18 (f := fun x => (hiOff18 x : Int) - 4) hsplit, finSum_split,
        sum_hi_cap18, finSum_blocks18 (fun x => (hiOff18 x : Int) - 4) 2 hi_block18 m]
  exact no_disjoint_of_three_peaks (m := 2 * m + 9) (by omega)
    (square18 m) (fun r c => (deltaOff18 r.val c.val : Int) - 4)
    (fun r c => square18_mod_delta m r.val c.val (deltaOff18 r.val c.val))
    ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨4, by omega⟩
    ⟨7, by omega⟩ ⟨6, by omega⟩ ⟨8, by omega⟩
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
    lo hi 1 1 1
    (fun r c => let h := deltaOff18_bounds r.val c.val; ⟨Int.sub_le_sub_right (Int.ofNat_le.mpr h.1) 4, Int.sub_le_sub_right (Int.ofNat_le.mpr h.2) 4⟩)
    (fun c hne => by have := (peak_bounds18 c.val).1 (fun h => hne (Fin.ext h)); change (deltaOff18 1 c.val : Int) - 4 ≤ (hiOff18 1 : Int) - 4 - 1; rw [show hiOff18 1 = 6 from rfl]; omega)
    (fun c hne => by have := (peak_bounds18 c.val).2.1 (fun h => hne (Fin.ext h)); change (deltaOff18 2 c.val : Int) - 4 ≤ (hiOff18 2 : Int) - 4 - 1; rw [show hiOff18 2 = 7 from rfl]; omega)
    (fun c hne => by have := (peak_bounds18 c.val).2.2 (fun h => hne (Fin.ext h)); change (deltaOff18 4 c.val : Int) - 4 ≤ (hiOff18 4 : Int) - 4 - 1; rw [show hiOff18 4 = 5 from rfl]; omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)

/-! ## 4. Shifted-Interval Bijections and Three Witness Transversals -/

private structure CapSpec18 where
  isHigh : Bool
  eq : Nat
  p : List Nat
  pinv : List Nat
  s : List Nat
  sinv : List Nat
  dOff : List Nat

private def capShift18 (cfg : CapSpec18) (m : Nat) : Nat :=
  if cfg.isHigh then 2 * m + cfg.eq else cfg.eq

private def flipPair18 (j : Nat) : Nat :=
  if j % 2 = 0 then j + 1 else j - 1

private theorem flipPair18_invol (j : Nat) : flipPair18 (flipPair18 j) = j := by
  unfold flipPair18; split <;> split <;> omega

private theorem flipPair18_lt (m j : Nat) (hj : j < 2 * m) : flipPair18 j < 2 * m := by
  unfold flipPair18; split <;> omega

private def colBase18 (m : Nat) (p : List Nat) (hp : ∀ i < 18, tbl18 p i < 18)
    (r : Fin (2 * (2 * m + 9))) : Fin (2 * (2 * m + 9)) :=
  if hr : r.val < 18 then
    let x := tbl18 p r.val
    have : x < 18 := hp r.val hr
    ⟨if x < 9 then x else 2 * m + x, by split <;> omega⟩
  else
    let j := (r.val - 18) / 2
    ⟨if r.val % 2 = 0 then 2 * m + 8 - j else 4 * m + 17 - j, by split <;> omega⟩

private def colBaseInv18 (m : Nat) (pinv : List Nat) (hpinv : ∀ j < 18, tbl18 pinv j < 18)
    (u : Fin (2 * (2 * m + 9))) : Fin (2 * (2 * m + 9)) :=
  if h1 : u.val < 9 then
    ⟨tbl18 pinv u.val, Nat.lt_of_lt_of_le (hpinv u.val (by omega)) (by omega)⟩
  else if h2 : u.val < 2 * m + 9 then
    ⟨18 + 2 * (2 * m + 8 - u.val), by omega⟩
  else if h3 : u.val < 2 * m + 18 then
    ⟨tbl18 pinv (u.val - 2 * m), Nat.lt_of_lt_of_le (hpinv _ (by omega)) (by omega)⟩
  else
    ⟨19 + 2 * (4 * m + 17 - u.val), by omega⟩

private theorem colBase18_left_inv (m : Nat) (p pinv : List Nat)
    (hp : ∀ i < 18, tbl18 p i < 18) (hpinv : ∀ j < 18, tbl18 pinv j < 18)
    (hl : ∀ i < 18, tbl18 pinv (tbl18 p i) = i) :
    ∀ r : Fin (2 * (2 * m + 9)), colBaseInv18 m pinv hpinv (colBase18 m p hp r) = r
  | ⟨r, hrb⟩ => Fin.ext <| by
    unfold colBase18 colBaseInv18
    if hr : r < 18 then
      have hx := hp r hr; have hinv := hl r hr
      simp only [hr, ↓reduceDIte]
      if hlt : tbl18 p r < 9 then
        simp only [hlt, ↓reduceIte, ↓reduceDIte]; exact hinv
      else
        simp only [hlt, ↓reduceIte,
          show ¬ (2 * m + tbl18 p r < 9) by omega,
          show ¬ (2 * m + tbl18 p r < 2 * m + 9) by omega,
          show 2 * m + tbl18 p r < 2 * m + 18 by omega, ↓reduceDIte,
          Nat.add_sub_cancel_left]
        exact hinv
    else
      simp only [hr, ↓reduceDIte]
      if hpar : r % 2 = 0 then
        simp only [hpar, ↓reduceIte,
          show ¬ (2 * m + 8 - (r - 18) / 2 < 9) by omega,
          show 2 * m + 8 - (r - 18) / 2 < 2 * m + 9 by omega, ↓reduceDIte]
        omega
      else
        simp only [hpar, ↓reduceIte,
          show ¬ (4 * m + 17 - (r - 18) / 2 < 9) by omega,
          show ¬ (4 * m + 17 - (r - 18) / 2 < 2 * m + 9) by omega,
          show ¬ (4 * m + 17 - (r - 18) / 2 < 2 * m + 18) by omega, ↓reduceDIte]
        omega

private theorem colBase18_right_inv (m : Nat) (p pinv : List Nat)
    (hp : ∀ i < 18, tbl18 p i < 18) (hpinv : ∀ j < 18, tbl18 pinv j < 18)
    (hri : ∀ j < 18, tbl18 p (tbl18 pinv j) = j) :
    ∀ u : Fin (2 * (2 * m + 9)), colBase18 m p hp (colBaseInv18 m pinv hpinv u) = u
  | ⟨u, hub⟩ => Fin.ext <| by
    unfold colBaseInv18 colBase18
    if h1 : u < 9 then
      have hi := hpinv u (by omega); have hinv := hri u (by omega)
      simp only [h1, hi, ↓reduceDIte, hinv, ↓reduceIte]
    else if h2 : u < 2 * m + 9 then
      simp only [h1, h2, ↓reduceDIte,
        show ¬ (18 + 2 * (2 * m + 8 - u) < 18) by omega,
        show (18 + 2 * (2 * m + 8 - u)) % 2 = 0 by omega, ↓reduceIte]
      omega
    else if h3 : u < 2 * m + 18 then
      have hi := hpinv (u - 2 * m) (by omega); have hinv := hri (u - 2 * m) (by omega)
      simp only [h1, h2, h3, hi, ↓reduceDIte, hinv, show ¬ (u - 2 * m < 9) by omega, ↓reduceIte]
      omega
    else
      simp only [h1, h2, h3, ↓reduceDIte,
        show ¬ (19 + 2 * (4 * m + 17 - u) < 18) by omega,
        show ¬ ((19 + 2 * (4 * m + 17 - u)) % 2 = 0) by omega, ↓reduceIte]
      omega

private def symBase18 (m : Nat) (s : List Nat) (hs : ∀ i < 18, tbl18 s i < 18)
    (r : Fin (2 * (2 * m + 9))) : Fin (2 * (2 * m + 9)) :=
  if hr : r.val < 18 then
    let y := tbl18 s r.val
    have : y < 18 := hs r.val hr
    ⟨if y < 9 then y else 2 * m + y, by split <;> omega⟩
  else
    let j := (r.val - 18) / 2
    ⟨if r.val % 2 = 0 then 2 * m + 18 + flipPair18 j else 9 + j, by
      have := flipPair18_lt m j (by omega); split <;> omega⟩

private def symBaseInv18 (m : Nat) (sinv : List Nat) (hsinv : ∀ j < 18, tbl18 sinv j < 18)
    (v : Fin (2 * (2 * m + 9))) : Fin (2 * (2 * m + 9)) :=
  if h1 : v.val < 9 then
    ⟨tbl18 sinv v.val, Nat.lt_of_lt_of_le (hsinv v.val (by omega)) (by omega)⟩
  else if h2 : v.val < 2 * m + 9 then
    ⟨19 + 2 * (v.val - 9), by omega⟩
  else if h3 : v.val < 2 * m + 18 then
    ⟨tbl18 sinv (v.val - 2 * m), Nat.lt_of_lt_of_le (hsinv _ (by omega)) (by omega)⟩
  else
    ⟨18 + 2 * flipPair18 (v.val - (2 * m + 18)), by
      have := flipPair18_lt m (v.val - (2 * m + 18)) (by omega); omega⟩

private theorem symBase18_left_inv (m : Nat) (s sinv : List Nat)
    (hs : ∀ i < 18, tbl18 s i < 18) (hsinv : ∀ j < 18, tbl18 sinv j < 18)
    (hl : ∀ i < 18, tbl18 sinv (tbl18 s i) = i) :
    ∀ r : Fin (2 * (2 * m + 9)), symBaseInv18 m sinv hsinv (symBase18 m s hs r) = r
  | ⟨r, hrb⟩ => Fin.ext <| by
    unfold symBase18 symBaseInv18
    if hr : r < 18 then
      have hy := hs r hr; have hinv := hl r hr
      simp only [hr, ↓reduceDIte]
      if hlt : tbl18 s r < 9 then
        simp only [hlt, ↓reduceIte, ↓reduceDIte]; exact hinv
      else
        simp only [hlt, ↓reduceIte,
          show ¬ (2 * m + tbl18 s r < 9) by omega,
          show ¬ (2 * m + tbl18 s r < 2 * m + 9) by omega,
          show 2 * m + tbl18 s r < 2 * m + 18 by omega, ↓reduceDIte,
          Nat.add_sub_cancel_left]
        exact hinv
    else
      simp only [hr, ↓reduceDIte]
      if hpar : r % 2 = 0 then
        simp only [hpar, ↓reduceIte,
          show ¬ (2 * m + 18 + flipPair18 ((r - 18) / 2) < 9) by omega,
          show ¬ (2 * m + 18 + flipPair18 ((r - 18) / 2) < 2 * m + 9) by omega,
          show ¬ (2 * m + 18 + flipPair18 ((r - 18) / 2) < 2 * m + 18) by omega,
          ↓reduceDIte, Nat.add_sub_cancel_left, flipPair18_invol]
        omega
      else
        simp only [hpar, ↓reduceIte,
          show ¬ (9 + (r - 18) / 2 < 9) by omega,
          show 9 + (r - 18) / 2 < 2 * m + 9 by omega, ↓reduceDIte]
        omega

private theorem symBase18_right_inv (m : Nat) (s sinv : List Nat)
    (hs : ∀ i < 18, tbl18 s i < 18) (hsinv : ∀ j < 18, tbl18 sinv j < 18)
    (hri : ∀ j < 18, tbl18 s (tbl18 sinv j) = j) :
    ∀ v : Fin (2 * (2 * m + 9)), symBase18 m s hs (symBaseInv18 m sinv hsinv v) = v
  | ⟨v, hvb⟩ => Fin.ext <| by
    unfold symBaseInv18 symBase18
    if h1 : v < 9 then
      have hi := hsinv v (by omega); have hinv := hri v (by omega)
      simp only [h1, hi, ↓reduceDIte, hinv, ↓reduceIte]
    else if h2 : v < 2 * m + 9 then
      simp only [h1, h2, ↓reduceDIte,
        show ¬ (19 + 2 * (v - 9) < 18) by omega,
        show ¬ ((19 + 2 * (v - 9)) % 2 = 0) by omega, ↓reduceIte]
      omega
    else if h3 : v < 2 * m + 18 then
      have hi := hsinv (v - 2 * m) (by omega); have hinv := hri (v - 2 * m) (by omega)
      simp only [h1, h2, h3, hi, ↓reduceDIte, hinv, show ¬ (v - 2 * m < 9) by omega, ↓reduceIte]
      omega
    else
      simp only [h1, h2, h3, ↓reduceDIte,
        show ¬ (18 + 2 * flipPair18 (v - (2 * m + 18)) < 18) by omega,
        show (18 + 2 * flipPair18 (v - (2 * m + 18))) % 2 = 0 by omega,
        ↓reduceIte, Nat.add_sub_cancel_left, Nat.mul_div_right _ (by decide : 0 < 2),
        flipPair18_invol]
      omega

private def capLinCoeff18 (cfg : CapSpec18) (x : Nat) : Nat × Nat :=
  if cfg.isHigh then
    if x < 9 then (2, cfg.eq + x) else (0, cfg.eq + x - 18)
  else
    if x < 9 then (0, cfg.eq + x) else (2, cfg.eq + x)

private theorem capLinCoeff18_fst (cfg : CapSpec18) (x : Nat) :
    (capLinCoeff18 cfg x).1 = 0 ∨ (capLinCoeff18 cfg x).1 = 2 := by
  unfold capLinCoeff18
  cases cfg.isHigh
  · simp only [Bool.false_eq_true, ↓reduceIte]
    if hlt : x < 9 then simp only [hlt, ↓reduceIte]; exact Or.inl trivial
    else simp only [hlt, ↓reduceIte]; exact Or.inr trivial
  · simp only [↓reduceIte]
    if hlt : x < 9 then simp only [hlt, ↓reduceIte]; exact Or.inr trivial
    else simp only [hlt, ↓reduceIte]; exact Or.inl trivial

private theorem capLinCoeff18_snd (cfg : CapSpec18) (x : Nat) (hx : x < 18)
    (heq : cfg.isHigh = false → cfg.eq ≤ 2) (heqH : cfg.isHigh = true → cfg.eq = 10) :
    if (capLinCoeff18 cfg x).1 = 0 then (capLinCoeff18 cfg x).2 ≤ 10
    else 9 ≤ (capLinCoeff18 cfg x).2 ∧ (capLinCoeff18 cfg x).2 ≤ 19 := by
  unfold capLinCoeff18
  cases hh : cfg.isHigh
  · have := heq hh; simp only [Bool.false_eq_true, ↓reduceIte]
    if hlt : x < 9 then simp only [hlt, ↓reduceIte]; exact by omega
    else simp only [hlt, ↓reduceIte, show (2 : Nat) ≠ 0 by decide]; exact ⟨by omega, by omega⟩
  · have := heqH hh; simp only [↓reduceIte]
    if hlt : x < 9 then simp only [hlt, ↓reduceIte, show (2 : Nat) ≠ 0 by decide]; exact ⟨by omega, by omega⟩
    else simp only [hlt, ↓reduceIte]; exact by omega

private theorem cap_col_mod_lin18 (cfg : CapSpec18) (m x : Nat) (hx : x < 18)
    (heqH : cfg.isHigh = true → cfg.eq = 10) :
    let N := 2 * (2 * m + 9)
    let ab := capLinCoeff18 cfg x
    (capShift18 cfg m + if x < 9 then x else 2 * m + x) % N = (ab.1 * m + ab.2) % N := by
  cases hh : cfg.isHigh
  · simp only [capShift18, capLinCoeff18, hh, ↓reduceIte, Bool.false_eq_true]
    split
    · simp only [Nat.zero_mul, Nat.zero_add]
    · congr 1; omega
  · have h10 := heqH hh
    simp only [capShift18, capLinCoeff18, hh, h10, ↓reduceIte]
    split
    · congr 1; omega
    · rw [show 2 * m + 10 + (2 * m + x) = (0 * m + (10 + x - 18)) + 2 * (2 * m + 9) by omega,
          Nat.add_mod_right]

private def checkCap18 (cfg : CapSpec18) : Bool :=
  (if cfg.isHigh then Nat.beq cfg.eq 10 else Nat.ble cfg.eq 2 && Nat.beq (cfg.eq % 2) 0) &&
  allBelow18 18 fun i =>
    let pi := tbl18 cfg.p i
    let si := tbl18 cfg.s i
    let di := tbl18 cfg.dOff i
    let ab := capLinCoeff18 cfg pi
    Nat.blt pi 18 && Nat.blt (tbl18 cfg.pinv i) 18 &&
    Nat.blt si 18 && Nat.blt (tbl18 cfg.sinv i) 18 &&
    Nat.beq (tbl18 cfg.pinv pi) i && Nat.beq (tbl18 cfg.p (tbl18 cfg.pinv i)) i &&
    Nat.beq (tbl18 cfg.sinv si) i && Nat.beq (tbl18 cfg.s (tbl18 cfg.sinv i)) i &&
    (Nat.blt pi 9 == Nat.blt si 9) &&
    Nat.beq (i + pi + di) (13 + si) &&
    Nat.beq (deltaOff18 i (ab.2 % 18)) di &&
    Nat.beq (deltaOff18 i ((ab.1 + ab.2) % 22)) di &&
    (if ab.1 = 0 then Nat.beq (deltaOff18 i ab.2) di else Nat.beq (step1Off18 i ab.2) di)

private def transCol18 (m : Nat) (cfg : CapSpec18) (r : Fin (2 * (2 * m + 9))) :
    Fin (2 * (2 * m + 9)) :=
  let u :=
    if r.val < 18 then
      let x := tbl18 cfg.p r.val
      if x < 9 then x else 2 * m + x
    else
      let j := (r.val - 18) / 2
      if r.val % 2 = 0 then 2 * m + 8 - j else 4 * m + 17 - j
  ⟨(capShift18 cfg m + u) % (2 * (2 * m + 9)), Nat.mod_lt _ (by omega)⟩

private theorem deltaOff18_lin_eval (a b rv di : Nat)
    (ha : a = 0 ∨ a = 2)
    (hb : if a = 0 then b ≤ 10 else 9 ≤ b ∧ b ≤ 19)
    (hd0 : deltaOff18 rv (b % 18) = di)
    (hd1 : deltaOff18 rv ((a + b) % 22) = di)
    (hd2 : if a = 0 then deltaOff18 rv b = di else step1Off18 rv b = di) :
    ∀ m : Nat, deltaOff18 rv ((a * m + b) % (2 * (2 * m + 9))) = di
  | 0 => by simpa only [Nat.mul_zero, Nat.zero_add] using hd0
  | 1 => by simpa only [Nat.mul_one] using hd1
  | m + 2 => by
    rcases ha with rfl | rfl
    · simp only [↓reduceIte] at hb hd2
      simp only [Nat.zero_mul, Nat.zero_add,
        Nat.mod_eq_of_lt (show b < 2 * (2 * (m + 2) + 9) by omega)]
      exact hd2
    · simp only [show (2 : Nat) ≠ 0 by decide, ↓reduceIte] at hb hd2
      rw [Nat.mod_eq_of_lt (show 2 * (m + 2) + b < 2 * (2 * (m + 2) + 9) by omega),
          deltaOff18_eq_step1 rv _ (Or.inr (Or.inr (by omega))),
          step1Off18_mod2 rv _ b (by omega)]
      exact hd2

private theorem tail_sym_match18 (m sh r : Nat) (hsh : sh % 2 = 0)
    (hge : 18 ≤ r) (hlt : r < 2 * (2 * m + 9)) :
    let N := 2 * (2 * m + 9)
    let j := (r - 18) / 2
    let c := (sh + if r % 2 = 0 then 2 * m + 8 - j else 4 * m + 17 - j) % N
    let v := if r % 2 = 0 then 2 * m + 18 + flipPair18 j else 9 + j
    (r + c + deltaOff18 r c + (4 * m + 14)) % N = ((sh + 9) % N + v) % N := by
  intro N j c v
  rw [nat_mod_add_left_cancel18]
  have hdrop : ∀ u d : Nat, (r + (sh + u) % N + d + (4 * m + 14)) % N =
      (r + sh + u + d + (4 * m + 14)) % N := fun u d => by rw [nat_mod_drop18, Nat.add_assoc r sh u]
  have hevN : N % 2 = 0 := Nat.mul_mod_right 2 _
  rw [deltaOff18_eq_step1 r c (Or.inl (by omega))]
  unfold step1Off18
  if h0 : (r - 18) % 4 = 0 then
    have hr2 : r % 2 = 0 := by omega
    have hc0 : c % 2 = 0 := by dsimp only [c]; simp only [hr2, ↓reduceIte]; rw [nat_mod_even_mod2_18 _ N hevN]; omega
    have hfp : flipPair18 j = j + 1 := by simp only [flipPair18, show j % 2 = 0 by omega, ↓reduceIte]
    simp only [hc0, show r ≠ 0 by omega, show r ≠ 2 by omega, show r ≠ 3 by omega,
      show r ≠ 4 by omega, show r ≠ 5 by omega, or_self, hge, h0, ↓reduceIte]
    dsimp only [c, v]; simp only [hr2, hfp, ↓reduceIte]; rw [hdrop]
    rw [show r + sh + (2 * m + 8 - j) + 6 + (4 * m + 14) =
        (sh + 9 + (2 * m + 18 + (j + 1))) + N by omega, Nat.add_mod_right]
  else if h1 : (r - 18) % 4 = 1 then
    have hr2 : r % 2 ≠ 0 := by omega
    have hc0 : c % 2 ≠ 0 := by dsimp only [c]; simp only [hr2, ↓reduceIte]; rw [nat_mod_even_mod2_18 _ N hevN]; omega
    simp only [hc0, ↓reduceIte]
    dsimp only [c, v]; simp only [hr2, ↓reduceIte]; rw [hdrop]
    rw [show r + sh + (4 * m + 17 - j) + 4 + (4 * m + 14) =
        (sh + 9 + (9 + j)) + N * 2 by omega, Nat.add_mul_mod_self_left]
  else if h2 : (r - 18) % 4 = 2 then
    have hr2 : r % 2 = 0 := by omega
    have hc0 : c % 2 ≠ 0 := by dsimp only [c]; simp only [hr2, ↓reduceIte]; rw [nat_mod_even_mod2_18 _ N hevN]; omega
    have hfp : flipPair18 j = j - 1 := by simp only [flipPair18, show j % 2 ≠ 0 by omega, ↓reduceIte]
    simp only [hc0, ↓reduceIte]
    dsimp only [c, v]; simp only [hr2, hfp, ↓reduceIte]; rw [hdrop]
    rw [show r + sh + (2 * m + 8 - j) + 4 + (4 * m + 14) =
        (sh + 9 + (2 * m + 18 + (j - 1))) + N by omega, Nat.add_mod_right]
  else
    have hr2 : r % 2 ≠ 0 := by omega
    have hc0 : c % 2 = 0 := by dsimp only [c]; simp only [hr2, ↓reduceIte]; rw [nat_mod_even_mod2_18 _ N hevN]; omega
    simp only [hc0, show r ≠ 0 by omega, show r ≠ 2 by omega, show r ≠ 3 by omega,
      show r ≠ 4 by omega, show r ≠ 5 by omega, or_self, hge, h0, h2, ↓reduceIte]
    dsimp only [c, v]; simp only [hr2, ↓reduceIte]; rw [hdrop]
    rw [show r + sh + (4 * m + 17 - j) + 4 + (4 * m + 14) =
        (sh + 9 + (9 + j)) + N * 2 by omega, Nat.add_mul_mod_self_left]

private theorem cap_sym_match18 (m sh r pi si di : Nat)
    (hiff : Nat.blt pi 9 = Nat.blt si 9) (hlin : r + pi + di = 13 + si) :
    let N := 2 * (2 * m + 9)
    let u := if pi < 9 then pi else 2 * m + pi
    let v := if si < 9 then si else 2 * m + si
    (r + (sh + u) % N + di + (4 * m + 14)) % N = ((sh + 9) % N + v) % N := by
  intro N u v
  rw [nat_mod_drop18, nat_mod_add_left_cancel18]
  dsimp only [u, v]
  if h1 : pi < 9 then
    have hb1 : Nat.blt pi 9 = true := Nat.ble_eq.mpr h1
    have h2 : si < 9 := blt_true_iff18 (hiff ▸ hb1)
    simp only [h1, h2, ↓reduceIte]
    rw [show r + (sh + pi) + di + (4 * m + 14) = (sh + 9 + si) + N by omega, Nat.add_mod_right]
  else
    have h2 : ¬ (si < 9) := fun hs =>
      h1 (blt_true_iff18 (hiff.trans (Nat.ble_eq.mpr hs)))
    simp only [h1, h2, ↓reduceIte]
    rw [show r + (sh + (2 * m + pi)) + di + (4 * m + 14) =
        (sh + 9 + (2 * m + si)) + N by omega, Nat.add_mod_right]

private theorem transCol18_isTransversal (cfg : CapSpec18) (hchk : checkCap18 cfg = true) (m : Nat) :
    IsTransversal (2 * (2 * m + 9)) (square18 m) (transCol18 m cfg) := by
  have ⟨htop, hall⟩ := and_true_elim18 hchk
  have heq_lo : cfg.isHigh = false → cfg.eq ≤ 2 ∧ cfg.eq % 2 = 0 := by
    intro hf; simp only [hf, Bool.false_eq_true, ↓reduceIte] at htop
    have ⟨a, b⟩ := and_true_elim18 htop
    exact ⟨Nat.le_of_ble_eq_true a, Nat.eq_of_beq_eq_true b⟩
  have heq_hi : cfg.isHigh = true → cfg.eq = 10 := by
    intro ht; simp only [ht, ↓reduceIte] at htop
    exact Nat.eq_of_beq_eq_true htop
  have hsh_lt : capShift18 cfg m < 2 * (2 * m + 9) := by
    unfold capShift18; cases hh : cfg.isHigh
    · have := (heq_lo hh).1; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · have := heq_hi hh; simp only [↓reduceIte]; omega
  have hsh_ev : capShift18 cfg m % 2 = 0 := by
    unfold capShift18; cases hh : cfg.isHigh
    · have := (heq_lo hh).2; simp only [Bool.false_eq_true, ↓reduceIte]; exact this
    · have := heq_hi hh; simp only [↓reduceIte]; omega
  have row : ∀ i < 18,
      tbl18 cfg.p i < 18 ∧ tbl18 cfg.pinv i < 18 ∧ tbl18 cfg.s i < 18 ∧ tbl18 cfg.sinv i < 18 ∧
      tbl18 cfg.pinv (tbl18 cfg.p i) = i ∧ tbl18 cfg.p (tbl18 cfg.pinv i) = i ∧
      tbl18 cfg.sinv (tbl18 cfg.s i) = i ∧ tbl18 cfg.s (tbl18 cfg.sinv i) = i ∧
      Nat.blt (tbl18 cfg.p i) 9 = Nat.blt (tbl18 cfg.s i) 9 ∧
      i + tbl18 cfg.p i + tbl18 cfg.dOff i = 13 + tbl18 cfg.s i ∧
      deltaOff18 i ((capLinCoeff18 cfg (tbl18 cfg.p i)).2 % 18) = tbl18 cfg.dOff i ∧
      deltaOff18 i (((capLinCoeff18 cfg (tbl18 cfg.p i)).1 + (capLinCoeff18 cfg (tbl18 cfg.p i)).2) % 22) = tbl18 cfg.dOff i ∧
      (if (capLinCoeff18 cfg (tbl18 cfg.p i)).1 = 0
       then Nat.beq (deltaOff18 i (capLinCoeff18 cfg (tbl18 cfg.p i)).2) (tbl18 cfg.dOff i)
       else Nat.beq (step1Off18 i (capLinCoeff18 cfg (tbl18 cfg.p i)).2) (tbl18 cfg.dOff i)) = true := by
    intro i hi
    have ⟨h, h13⟩ := and_true_elim18 (allBelow18_spec hall i hi)
    have ⟨h, h12⟩ := and_true_elim18 h; have ⟨h, h11⟩ := and_true_elim18 h
    have ⟨h, h10⟩ := and_true_elim18 h; have ⟨h, h9⟩ := and_true_elim18 h
    have ⟨h, h8⟩ := and_true_elim18 h;  have ⟨h, h7⟩ := and_true_elim18 h
    have ⟨h, h6⟩ := and_true_elim18 h;  have ⟨h, h5⟩ := and_true_elim18 h
    have ⟨h, h4⟩ := and_true_elim18 h;  have ⟨h, h3⟩ := and_true_elim18 h
    have ⟨h1, h2⟩ := and_true_elim18 h
    exact ⟨blt_true_iff18 h1, blt_true_iff18 h2, blt_true_iff18 h3, blt_true_iff18 h4,
      Nat.eq_of_beq_eq_true h5, Nat.eq_of_beq_eq_true h6,
      Nat.eq_of_beq_eq_true h7, Nat.eq_of_beq_eq_true h8,
      beq_iff_eq.mp h9, Nat.eq_of_beq_eq_true h10,
      Nat.eq_of_beq_eq_true h11, Nat.eq_of_beq_eq_true h12, h13⟩
  have hp : ∀ i < 18, tbl18 cfg.p i < 18 := fun i hi => (row i hi).1
  have hpinv : ∀ j < 18, tbl18 cfg.pinv j < 18 := fun j hj => (row j hj).2.1
  have hs : ∀ i < 18, tbl18 cfg.s i < 18 := fun i hi => (row i hi).2.2.1
  have hsinv : ∀ j < 18, tbl18 cfg.sinv j < 18 := fun j hj => (row j hj).2.2.2.1
  have hn : 0 < 2 * (2 * m + 9) := by omega
  let sh := capShift18 cfg m
  have hcol_eq : transCol18 m cfg = fun r => addConstMod18 _ hn sh (colBase18 m cfg.p hp r) :=
    funext fun r => Fin.ext (by dsimp only [transCol18, addConstMod18, colBase18, sh]; split <;> rfl)
  have hsym_eq : (fun r => square18 m r (transCol18 m cfg r)) =
      fun r => addConstMod18 _ hn ((sh + 9) % (2 * (2 * m + 9))) (symBase18 m cfg.s hs r) :=
    funext fun r => Fin.ext <| by
      dsimp only [square18, transCol18, addConstMod18, symBase18, sh]
      if hr : r.val < 18 then
        have t := row r.val hr
        let x := tbl18 cfg.p r.val
        let ab := capLinCoeff18 cfg x
        have ha : ab.1 = 0 ∨ ab.1 = 2 := capLinCoeff18_fst cfg x
        have hb : if ab.1 = 0 then ab.2 ≤ 10 else 9 ≤ ab.2 ∧ ab.2 ≤ 19 :=
          capLinCoeff18_snd cfg x t.1 (fun h => (heq_lo h).1) heq_hi
        have hd2 : if ab.1 = 0 then deltaOff18 r.val ab.2 = tbl18 cfg.dOff r.val
            else step1Off18 r.val ab.2 = tbl18 cfg.dOff r.val := by
          have h13 := t.2.2.2.2.2.2.2.2.2.2.2.2
          if hz : ab.1 = 0 then
            simp only [ab, x, hz, ↓reduceIte] at h13 ⊢; exact Nat.eq_of_beq_eq_true h13
          else
            simp only [ab, x, hz, ↓reduceIte] at h13 ⊢; exact Nat.eq_of_beq_eq_true h13
        simp only [hr, ↓reduceIte, ↓reduceDIte]
        have hcm := cap_col_mod_lin18 cfg m x t.1 heq_hi
        have hdeval : deltaOff18 r.val ((capShift18 cfg m + if x < 9 then x else 2 * m + x) % (2 * (2 * m + 9))) = tbl18 cfg.dOff r.val := by
          rw [hcm]
          exact deltaOff18_lin_eval ab.1 ab.2 r.val (tbl18 cfg.dOff r.val) ha hb
            t.2.2.2.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.2.2.2.1 hd2 m
        rw [hdeval]
        exact cap_sym_match18 m (capShift18 cfg m) r.val x (tbl18 cfg.s r.val) (tbl18 cfg.dOff r.val)
          t.2.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.2.1
      else
        simp only [hr, ↓reduceIte, ↓reduceDIte]
        exact tail_sym_match18 m (capShift18 cfg m) r.val hsh_ev (Nat.le_of_not_lt hr) r.isLt
  exact ⟨by
    rw [hcol_eq]
    exact bijective_comp18 (addConstMod18_bijective _ hn sh hsh_lt)
      (bijective_of_left_right_inv _ (colBaseInv18 m cfg.pinv hpinv)
        (colBase18_left_inv m cfg.p cfg.pinv hp hpinv (fun i hi => (row i hi).2.2.2.2.1))
        (colBase18_right_inv m cfg.p cfg.pinv hp hpinv (fun j hj => (row j hj).2.2.2.2.2.1))),
   by
    rw [hsym_eq]
    exact bijective_comp18 (addConstMod18_bijective _ hn ((sh + 9) % (2 * (2 * m + 9))) (Nat.mod_lt _ hn))
      (bijective_of_left_right_inv _ (symBaseInv18 m cfg.sinv hsinv)
        (symBase18_left_inv m cfg.s cfg.sinv hs hsinv (fun i hi => (row i hi).2.2.2.2.2.2.1))
        (symBase18_right_inv m cfg.s cfg.sinv hs hsinv (fun j hj => (row j hj).2.2.2.2.2.2.2.1)))⟩

private def cap18_0 : CapSpec18 where
  isHigh := false
  eq     := 2
  p      := [16, 8, 4, 14, 6, 15, 7, 5, 17, 13, 11, 3, 12, 10, 1, 2, 0, 9]
  pinv   := [16, 14, 15, 11, 2, 7, 4, 6, 1, 17, 13, 10, 12, 9, 3, 5, 0, 8]
  s      := [9, 1, 0, 10, 2, 11, 4, 3, 16, 13, 12, 5, 15, 14, 6, 8, 7, 17]
  sinv   := [2, 1, 4, 7, 6, 11, 14, 16, 15, 0, 3, 5, 10, 9, 13, 12, 8, 17]
  dOff   := [6, 5, 7, 6, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]

private def cap18_1 : CapSpec18 where
  isHigh := true
  eq     := 10
  p      := [17, 15, 8, 6, 16, 5, 3, 7, 12, 4, 13, 14, 10, 11, 1, 2, 0, 9]
  pinv   := [16, 14, 15, 6, 9, 5, 3, 7, 2, 17, 12, 13, 8, 10, 11, 1, 4, 0]
  s      := [10, 9, 3, 2, 12, 1, 0, 5, 11, 4, 14, 16, 13, 15, 6, 8, 7, 17]
  sinv   := [6, 5, 3, 2, 9, 7, 14, 16, 15, 1, 0, 8, 4, 12, 10, 13, 11, 17]
  dOff   := [6, 6, 6, 6, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]

private def cap18_2 : CapSpec18 where
  isHigh := false
  eq     := 0
  p      := [16, 7, 6, 4, 15, 17, 8, 5, 13, 11, 3, 14, 12, 10, 1, 2, 0, 9]
  pinv   := [16, 14, 15, 10, 3, 7, 2, 1, 6, 17, 13, 9, 12, 8, 11, 4, 0, 5]
  s      := [9, 1, 2, 0, 10, 13, 5, 3, 12, 11, 4, 16, 15, 14, 6, 8, 7, 17]
  sinv   := [3, 1, 2, 7, 10, 6, 14, 16, 15, 0, 4, 9, 8, 5, 13, 12, 11, 17]
  dOff   := [6, 6, 7, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]

private theorem cap18_0_ok : checkCap18 cap18_0 = true := rfl
private theorem cap18_1_ok : checkCap18 cap18_1 = true := rfl
private theorem cap18_2_ok : checkCap18 cap18_2 = true := rfl

private def linNe18 (a1 b1 a2 b2 : Nat) : Bool :=
  if Nat.beq a1 a2 then
    (Nat.blt b1 b2 && Nat.blt (b2 - b1) 18) || (Nat.blt b2 b1 && Nat.blt (b1 - b2) 18)
  else if Nat.beq ((b1 + b2) % 2) 1 then
    true
  else if Nat.beq a1 0 && Nat.beq a2 2 then
    Nat.blt b1 b2 && Nat.blt (b2 - b1) 18
  else if Nat.beq a1 2 && Nat.beq a2 0 then
    Nat.blt b2 b1 && Nat.blt (b1 - b2) 18
  else false

private def pairDiff18 (c1 c2 : CapSpec18) (r : Nat) : Bool :=
  let ab1 := capLinCoeff18 c1 (tbl18 c1.p r)
  let ab2 := capLinCoeff18 c2 (tbl18 c2.p r)
  linNe18 ab1.1 ab1.2 ab2.1 ab2.2

private def checkNoTriple18 : Bool :=
  allBelow18 18 fun r =>
    pairDiff18 cap18_0 cap18_1 r || pairDiff18 cap18_0 cap18_2 r || pairDiff18 cap18_1 cap18_2 r

private theorem checkNoTriple18_ok : checkNoTriple18 = true := rfl

private theorem linNe18_spec (m a1 b1 a2 b2 : Nat)
    (ha1 : a1 = 0 ∨ a1 = 2) (ha2 : a2 = 0 ∨ a2 = 2)
    (h : linNe18 a1 b1 a2 b2 = true) :
    (a1 * m + b1) % (2 * (2 * m + 9)) ≠ (a2 * m + b2) % (2 * (2 * m + 9)) := by
  unfold linNe18 at h
  if haeq : Nat.beq a1 a2 = true then
    have he : a1 = a2 := Nat.eq_of_beq_eq_true haeq
    subst he
    simp only [haeq, ↓reduceIte] at h
    rcases Bool.or_eq_true_iff.mp h with p | p
    · have ⟨h1, h2⟩ := and_true_elim18 p
      have := blt_true_iff18 h1; have := blt_true_iff18 h2
      exact nat_mod_ne_of_diff_lt18 (by omega) (by omega)
    · have ⟨h1, h2⟩ := and_true_elim18 p
      have := blt_true_iff18 h1; have := blt_true_iff18 h2
      exact (nat_mod_ne_of_diff_lt18 (by omega) (by omega)).symm
  else if hodd : Nat.beq ((b1 + b2) % 2) 1 = true then
    have ho : (b1 + b2) % 2 = 1 := Nat.eq_of_beq_eq_true hodd
    rcases ha1 with rfl | rfl <;> rcases ha2 with rfl | rfl <;> exact nat_mod_ne_of_mod2_ne18 (Nat.mul_mod_right 2 _) (by omega)
  else if h02 : (Nat.beq a1 0 && Nat.beq a2 2) = true then
    have ⟨h1, h2⟩ := and_true_elim18 h02
    have e1 : a1 = 0 := Nat.eq_of_beq_eq_true h1
    have e2 : a2 = 2 := Nat.eq_of_beq_eq_true h2
    subst e1 e2
    simp only [haeq, hodd, h02, Bool.false_eq_true, ↓reduceIte] at h
    have ⟨hl, hd⟩ := and_true_elim18 h
    have := blt_true_iff18 hl; have := blt_true_iff18 hd
    exact nat_mod_ne_of_diff_lt18 (by omega) (by omega)
  else if h20 : (Nat.beq a1 2 && Nat.beq a2 0) = true then
    have ⟨h1, h2⟩ := and_true_elim18 h20
    have e1 : a1 = 2 := Nat.eq_of_beq_eq_true h1
    have e2 : a2 = 0 := Nat.eq_of_beq_eq_true h2
    subst e1 e2
    simp only [haeq, hodd, h20, Bool.false_eq_true, ↓reduceIte] at h
    have ⟨hl, hd⟩ := and_true_elim18 h
    have := blt_true_iff18 hl; have := blt_true_iff18 hd
    exact (nat_mod_ne_of_diff_lt18 (by omega) (by omega)).symm
  else
    simp only [haeq, hodd, h02, h20, Bool.false_eq_true, ↓reduceIte] at h

private theorem pairDiff18_ne (m : Nat) (c1 c2 : CapSpec18) (r : Fin (2 * (2 * m + 9))) (hr : r.val < 18)
    (hh1 : c1.isHigh = true → c1.eq = 10) (hh2 : c2.isHigh = true → c2.eq = 10)
    (hp1 : tbl18 c1.p r.val < 18) (hp2 : tbl18 c2.p r.val < 18)
    (hd : pairDiff18 c1 c2 r.val = true) :
    transCol18 m c1 r ≠ transCol18 m c2 r := by
  intro heq
  have hv := congrArg Fin.val heq
  simp only [transCol18, hr, ↓reduceIte] at hv
  rw [cap_col_mod_lin18 c1 m _ hp1 hh1, cap_col_mod_lin18 c2 m _ hp2 hh2] at hv
  exact linNe18_spec m _ _ _ _ (capLinCoeff18_fst c1 _) (capLinCoeff18_fst c2 _) hd hv

private def checkPBounds18 (c : CapSpec18) : Bool :=
  allBelow18 18 fun r => Nat.blt (tbl18 c.p r) 18

private theorem p0_lt18 : checkPBounds18 cap18_0 = true := rfl
private theorem p1_lt18 : checkPBounds18 cap18_1 = true := rfl
private theorem p2_lt18 : checkPBounds18 cap18_2 = true := rfl

private theorem square18_good (m : Nat) : GoodLatinSquare (2 * (2 * m + 9)) (square18 m) := by
  have hunp := unpinned_of_three_transversals
    (transCol18 m cap18_0) (transCol18 m cap18_1) (transCol18 m cap18_2)
    (transCol18_isTransversal cap18_0 cap18_0_ok m)
    (transCol18_isTransversal cap18_1 cap18_1_ok m)
    (transCol18_isTransversal cap18_2 cap18_2_ok m)
    (fun r ⟨h01, h12⟩ => by
      if hr : r.val < 18 then
        have h0 : tbl18 cap18_0.p r.val < 18 := blt_true_iff18 (allBelow18_spec p0_lt18 r.val hr)
        have h1 : tbl18 cap18_1.p r.val < 18 := blt_true_iff18 (allBelow18_spec p1_lt18 r.val hr)
        have h2 : tbl18 cap18_2.p r.val < 18 := blt_true_iff18 (allBelow18_spec p2_lt18 r.val hr)
        rcases Bool.or_eq_true_iff.mp (allBelow18_spec checkNoTriple18_ok r.val hr) with h12' | hc12
        · rcases Bool.or_eq_true_iff.mp h12' with hc01 | hc02
          · exact pairDiff18_ne m cap18_0 cap18_1 r hr (by decide) (by decide) h0 h1 hc01 h01
          · exact pairDiff18_ne m cap18_0 cap18_2 r hr (by decide) (by decide) h0 h2 hc02 (h01.trans h12)
        · exact pairDiff18_ne m cap18_1 cap18_2 r hr (by decide) (by decide) h1 h2 hc12 h12
      else
        have hv := congrArg Fin.val (h01.trans h12)
        simp only [transCol18, capShift18, cap18_0, cap18_2, Bool.false_eq_true, hr, ↓reduceIte, Nat.zero_add] at hv
        exact nat_mod_ne_of_diff_lt18 (by omega) (by omega) hv.symm)
  exact ⟨square18_isLatin m, hunp.1, square18_noDisjoint m, hunp.2⟩

theorem family_4k2_ge18_exists : ∀ k : Nat, k ≥ 4 →
    ∃ L : Fin (4 * k + 2) → Fin (4 * k + 2) → Fin (4 * k + 2),
      GoodLatinSquare (4 * k + 2) L := by
  intro k hk
  have heq : 4 * k + 2 = 2 * (2 * (k - 4) + 9) := by omega
  rw [heq]
  exact ⟨square18 (k - 4), square18_good (k - 4)⟩

theorem order18_exists :
    ∃ L : Fin 18 → Fin 18 → Fin 18, GoodLatinSquare 18 L :=
  family_4k2_ge18_exists 4 (by omega)


end GW26
