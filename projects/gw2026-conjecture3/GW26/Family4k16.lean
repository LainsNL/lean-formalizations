module

public import GW26.Spec
public import GW26.Core

@[expose] public section

namespace GW26

/-! # Family `n = 4k` (`k ≥ 4`, parameterized by `m = k - 4`, `n = 4m + 16`)

Constructive, zero-`Classical.choice`, branchless formalization of the `A + B_2 + m S_2`
family covering all `n = 4k ≥ 16`.

- Base square: `(r + c) mod n`, `n = 2 * (2 * m + 8) = 4 * m + 16`.
- Step 1: on even columns (`c % 2 = 0`), swap row pairs `(0, 2)`, `(1, 3)`, `(4, 6)`,
  and bulk pairs `(16 + 4*t, 18 + 4*t)` for `0 ≤ t < m`.
- Step 2: shifted rightward by `c₀ = 6`, apply literal `ℤ`-valid trade `T_A` (10 overrides
  on `{0, 1, 2} × {6, 7, 8, 9}`) and literal `ℤ`-valid `2 × 2` swap `T_B` (4 overrides
  on `{4, 5} × {10, 11}`).
- Shifted `Nat` arithmetic: `deltaOff = delta + 2 ∈ [0, 5]`.
- Unique drop-1 peaks: `p₀ = (0, 6)`, `p₁ = (2, 8)`, `p₂ = (5, 10)` with `sum_lo = -(2m + 7)`,
  `sum_hi = 2m + 9`, target `2m + 8`.
- Three witness transversals `T₀, T₁, T₂` from a single 16-row parity-split affine cap template
  with shifts `e = (2, 4, 0)` and exact pairwise singleton overlaps
  `T₀ ∩ T₁ = {p₂}`, `T₀ ∩ T₂ = {p₁}`, `T₁ ∩ T₂ = {p₀}` (hence `T₀ ∩ T₁ ∩ T₂ = ∅`).
-/

private def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, p => p k && allBelow k p

private theorem allBelow_spec : ∀ {k : Nat} {p : Nat → Bool},
    allBelow k p = true → ∀ i, i < k → p i = true
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, p, h, i, hi => by
    have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    if heq : i = k then subst heq; exact h1
    else exact allBelow_spec h2 i (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) heq)

private def tbl : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => tbl xs k

private theorem and_true_elim {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true :=
  Bool.and_eq_true_iff.mp h

private theorem blt_true_iff {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h

private theorem blt_true_of_lt {a b : Nat} (h : a < b) : Nat.blt a b = true :=
  Nat.ble_eq.mpr h

private theorem blt_false_of_not_lt {a b : Nat} (h : ¬ a < b) : Nat.blt a b = false := by
  cases hb : Nat.blt a b
  · rfl
  · exact absurd (blt_true_iff hb) h

private theorem nat_mod_drop {a b c d n : Nat} :
    (a + b % n + c + d) % n = (a + b + c + d) % n := by
  rw [Nat.add_mod (a + b % n + c), Nat.add_mod (a + b % n), Nat.add_mod a,
      Nat.mod_mod, ← Nat.add_mod a, ← Nat.add_mod (a + b), ← Nat.add_mod]

private theorem bijective_comp {α β γ : Sort _} {f : β → γ} {g : α → β}
    (hf : Function.Bijective f) (hg : Function.Bijective g) :
    Function.Bijective (fun x => f (g x)) :=
  ⟨fun _ _ h => hg.1 (hf.1 h), fun z =>
    let ⟨y, hy⟩ := hf.2 z
    let ⟨x, hx⟩ := hg.2 y
    ⟨x, by dsimp only; rw [hx, hy]⟩⟩

private theorem nat_mod_two {a n : Nat} (h : a < 2 * n) :
    a % n = if a < n then a else a - n := by
  if hlt : a < n then
    simp only [hlt, ↓reduceIte]; exact Nat.mod_eq_of_lt hlt
  else
    simp only [hlt, ↓reduceIte]
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem nat_mod_even_mod2 (a n : Nat) (hn : n % 2 = 0) : (a % n) % 2 = a % 2 :=
  Nat.mod_mod_of_dvd a ⟨n / 2, by omega⟩

private theorem nat_mod_add_left_cancel {a b n : Nat} : (a % n + b) % n = (a + b) % n := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem nat_mod_add_right_cancel {a b n : Nat} : (a + b % n) % n = (a + b) % n := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem nat_mod_ne_of_diff_lt {a b n : Nat} (hlt : a < b) (hdiff : b - a < n) :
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

private def addConstMod (n : Nat) (hn : 0 < n) (s : Nat) (x : Fin n) : Fin n :=
  ⟨(s + x.val) % n, Nat.mod_lt _ hn⟩

private def subConstMod (n : Nat) (hn : 0 < n) (s : Nat) (y : Fin n) : Fin n :=
  ⟨(y.val + n - s) % n, Nat.mod_lt _ hn⟩

private theorem addConstMod_bijective (n : Nat) (hn : 0 < n) (s : Nat) (hs : s < n) :
    Function.Bijective (addConstMod n hn s) :=
  bijective_of_left_right_inv _ (subConstMod n hn s)
    (fun ⟨x, hx⟩ => Fin.ext <| by
      dsimp only [subConstMod, addConstMod]
      rw [nat_mod_two (a := s + x) (by omega)]
      split
      · rw [show s + x + n - s = x + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
      · rw [show s + x - n + n - s = x by omega, Nat.mod_eq_of_lt hx])
    (fun ⟨y, hy⟩ => Fin.ext <| by
      dsimp only [subConstMod, addConstMod]
      rw [nat_mod_two (a := y + n - s) (by omega)]
      split
      · rw [show s + (y + n - s) = y + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
      · rw [show s + (y + n - s - n) = y by omega, Nat.mod_eq_of_lt hy])

private def parShift (n : Nat) (hn : 0 < n) (p d : Nat) (x : Fin n) : Fin n :=
  if x.val % 2 = p then ⟨(x.val + d) % n, Nat.mod_lt _ hn⟩ else x

private theorem parShift_bijective (n : Nat) (hn : 0 < n) (heven : n % 2 = 0)
    (p d : Nat) (hd : d ≤ n) (hde : d % 2 = 0) :
    Function.Bijective (parShift n hn p d) := by
  have inv : ∀ (a b : Nat), a + b = n → a % 2 = 0 → ∀ x : Fin n,
      parShift n hn p b (parShift n hn p a x) = x := by
    intro a b hab hae ⟨x, hx⟩
    dsimp only [parShift]
    if hp : x % 2 = p then
      simp only [hp, ↓reduceIte]
      have hp' : (x + a) % n % 2 = p := by rw [nat_mod_even_mod2 _ n heven]; omega
      simp only [hp', ↓reduceIte]
      apply Fin.ext
      dsimp only
      rw [nat_mod_add_left_cancel, Nat.add_assoc, hab, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    else
      simp only [hp, ↓reduceIte]
  exact bijective_of_left_right_inv _ (parShift n hn p (n - d))
    (inv d (n - d) (by omega) hde) (inv (n - d) d (by omega) (by omega))

/-! ## 1. Shifted Perturbation `deltaOff = delta + 2` and Square `square m` -/

private def step1Off (r c : Nat) : Nat :=
  if c % 2 = 0 then
    if r = 0 ∨ r = 1 ∨ r = 4 then 4
    else if r = 2 ∨ r = 3 ∨ r = 6 then 0
    else if 16 ≤ r then
      if (r - 16) % 4 = 0 then 4
      else if (r - 16) % 4 = 2 then 0
      else 2
    else 2
  else 2

private def deltaOff (r c : Nat) : Nat :=
  if r ≤ 5 ∧ 6 ≤ c ∧ c ≤ 11 then
    if r = 0 then
      if c = 6 then 5 else if c = 8 then 2 else if c = 9 then 3 else step1Off r c
    else if r = 1 then
      if c ≤ 9 then 3 else step1Off r c
    else if r = 2 then
      if c = 7 then 1 else if c = 8 then 3 else if c = 9 then 0 else step1Off r c
    else if r = 4 then
      if 10 ≤ c then 3 else step1Off r c
    else if r = 5 then
      if c = 10 then 3 else if c = 11 then 1 else step1Off r c
    else step1Off r c
  else step1Off r c

private theorem deltaOff_eq_step1 (r c : Nat) (h : 6 ≤ r ∨ c < 6 ∨ 12 ≤ c) :
    deltaOff r c = step1Off r c := by
  have hn : ¬ (r ≤ 5 ∧ 6 ≤ c ∧ c ≤ 11) := by omega
  simp only [deltaOff, hn, ↓reduceIte]

private theorem step1Off_mod2 (r c₁ c₂ : Nat) (h : c₁ % 2 = c₂ % 2) :
    step1Off r c₁ = step1Off r c₂ := by
  simp only [step1Off, h]

private def step1Sq (m : Nat) (r c : Fin (2 * (2 * m + 8))) : Fin (2 * (2 * m + 8)) :=
  ⟨(r.val + c.val + step1Off r.val c.val + (4 * m + 14)) % (2 * (2 * m + 8)), Nat.mod_lt _ (by omega)⟩

private def square (m : Nat) (r c : Fin (2 * (2 * m + 8))) : Fin (2 * (2 * m + 8)) :=
  ⟨(r.val + c.val + deltaOff r.val c.val + (4 * m + 14)) % (2 * (2 * m + 8)), Nat.mod_lt _ (by omega)⟩

/-! ## 2. Latin Property via Explicit Step-1 and Local-Trade Inverses -/

private def colStep1 (c r : Nat) : Nat :=
  if c % 2 = 0 then
    if r = 0 ∨ r = 1 ∨ r = 4 then r + 2
    else if r = 2 ∨ r = 3 ∨ r = 6 then r - 2
    else if 16 ≤ r then
      if (r - 16) % 4 = 0 then r + 2
      else if (r - 16) % 4 = 2 then r - 2
      else r
    else r
  else r

private theorem colStep1_props (m c r : Nat) (hr : r < 2 * (2 * m + 8)) :
    colStep1 c r < 2 * (2 * m + 8) ∧
    colStep1 c (colStep1 c r) = r ∧
    r + step1Off r c = colStep1 c r + 2 := by
  if hpar : c % 2 = 0 then
    have step : ∀ x, colStep1 c x =
        if x = 0 ∨ x = 1 ∨ x = 4 then x + 2
        else if x = 2 ∨ x = 3 ∨ x = 6 then x - 2
        else if 16 ≤ x then if (x - 16) % 4 = 0 then x + 2 else if (x - 16) % 4 = 2 then x - 2 else x
        else x := fun x => by simp only [colStep1, hpar, ↓reduceIte]
    have off : step1Off r c =
        if r = 0 ∨ r = 1 ∨ r = 4 then 4
        else if r = 2 ∨ r = 3 ∨ r = 6 then 0
        else if 16 ≤ r then if (r - 16) % 4 = 0 then 4 else if (r - 16) % 4 = 2 then 0 else 2
        else 2 := by simp only [step1Off, hpar, ↓reduceIte]
    if hup : r = 0 ∨ r = 1 ∨ r = 4 then
      have hs : colStep1 c r = r + 2 := by simp only [step, hup, ↓reduceIte]
      have hs2 : colStep1 c (r + 2) = r := by
        simp only [step, show ¬ (r + 2 = 0 ∨ r + 2 = 1 ∨ r + 2 = 4) by omega,
          show r + 2 = 2 ∨ r + 2 = 3 ∨ r + 2 = 6 by omega, ↓reduceIte]; rfl
      have ho : step1Off r c = 4 := by simp only [off, hup, ↓reduceIte]
      rw [hs, hs2, ho]; exact ⟨by omega, rfl, rfl⟩
    else if hdn : r = 2 ∨ r = 3 ∨ r = 6 then
      have hs : colStep1 c r = r - 2 := by simp only [step, hup, hdn, ↓reduceIte]
      have hs2 : colStep1 c (r - 2) = r := by
        simp only [step, show r - 2 = 0 ∨ r - 2 = 1 ∨ r - 2 = 4 by omega, ↓reduceIte]; omega
      have ho : step1Off r c = 0 := by simp only [off, hup, hdn, ↓reduceIte]
      rw [hs, hs2, ho]; exact ⟨by omega, rfl, by omega⟩
    else if h16 : 16 ≤ r then
      if hm0 : (r - 16) % 4 = 0 then
        have hs : colStep1 c r = r + 2 := by simp only [step, hup, hdn, h16, hm0, ↓reduceIte]
        have hs2 : colStep1 c (r + 2) = r := by
          simp only [step, show ¬ (r + 2 = 0 ∨ r + 2 = 1 ∨ r + 2 = 4) by omega,
            show ¬ (r + 2 = 2 ∨ r + 2 = 3 ∨ r + 2 = 6) by omega, show 16 ≤ r + 2 by omega,
            show (r + 2 - 16) % 4 = 2 by omega, show (2 : Nat) ≠ 0 by decide, ↓reduceIte]; rfl
        have ho : step1Off r c = 4 := by simp only [off, hup, hdn, h16, hm0, ↓reduceIte]
        rw [hs, hs2, ho]; exact ⟨by omega, rfl, rfl⟩
      else if hm2 : (r - 16) % 4 = 2 then
        have hs : colStep1 c r = r - 2 := by
          simp only [step, hup, hdn, h16, hm2, show (2 : Nat) ≠ 0 by decide, ↓reduceIte]
        have hs2 : colStep1 c (r - 2) = r := by
          simp only [step, show ¬ (r - 2 = 0 ∨ r - 2 = 1 ∨ r - 2 = 4) by omega,
            show ¬ (r - 2 = 2 ∨ r - 2 = 3 ∨ r - 2 = 6) by omega, show 16 ≤ r - 2 by omega,
            show (r - 2 - 16) % 4 = 0 by omega, ↓reduceIte]; omega
        have ho : step1Off r c = 0 := by
          simp only [off, hup, hdn, h16, hm2, show (2 : Nat) ≠ 0 by decide, ↓reduceIte]
        rw [hs, hs2, ho]; exact ⟨by omega, rfl, by omega⟩
      else
        have hs : colStep1 c r = r := by simp only [step, hup, hdn, h16, hm0, hm2, ↓reduceIte]
        have ho : step1Off r c = 2 := by simp only [off, hup, hdn, h16, hm0, hm2, ↓reduceIte]
        rw [hs, hs, ho]; exact ⟨hr, rfl, rfl⟩
    else
      have hs : colStep1 c r = r := by simp only [step, hup, hdn, h16, ↓reduceIte]
      have ho : step1Off r c = 2 := by simp only [off, hup, hdn, h16, ↓reduceIte]
      rw [hs, hs, ho]; exact ⟨hr, rfl, rfl⟩
  else
    have hs : colStep1 c r = r := by simp only [colStep1, hpar, ↓reduceIte]
    have ho : step1Off r c = 2 := by simp only [step1Off, hpar, ↓reduceIte]
    rw [hs, hs, ho]; exact ⟨hr, rfl, rfl⟩

private theorem step1Sq_isLatin (m : Nat) : IsLatin (2 * (2 * m + 8)) (step1Sq m) := by
  let N := 2 * (2 * m + 8)
  have hn : 0 < N := by omega
  have hev : N % 2 = 0 := by omega
  constructor
  · intro ⟨r, hr⟩
    let s := (r + (4 * m + 14) + 2) % N
    have hs : s < N := Nat.mod_lt _ hn
    have mkRow : ∀ d : Nat, d ≤ N → d % 2 = 0 →
        (∀ c : Fin N, (r + c.val + step1Off r c.val + (4 * m + 14)) % N =
          (s + (parShift N hn 0 d c).val) % N) →
        Function.Bijective (fun c : Fin N => step1Sq m ⟨r, hr⟩ c) := by
      intro d hd hde hEq
      have hf : (fun c : Fin N => step1Sq m ⟨r, hr⟩ c) =
          fun c => addConstMod N hn s (parShift N hn 0 d c) :=
        funext fun c => Fin.ext (hEq c)
      rw [hf]
      exact bijective_comp (addConstMod_bijective N hn s hs) (parShift_bijective N hn hev 0 d hd hde)
    if hup : r = 0 ∨ r = 1 ∨ r = 4 ∨ (16 ≤ r ∧ (r - 16) % 4 = 0) then
      refine mkRow 2 (by omega) (by decide) fun ⟨c, hc⟩ => ?_
      have hoff : step1Off r c = if c % 2 = 0 then 4 else 2 := by
        unfold step1Off
        if hc2 : c % 2 = 0 then
          simp only [hc2, ↓reduceIte]
          rcases hup with rfl | rfl | rfl | ⟨h1, h2⟩
          · rfl
          · rfl
          · rfl
          · simp only [show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 4 by omega,
              show r ≠ 2 by omega, show r ≠ 3 by omega, show r ≠ 6 by omega,
              or_self, h1, h2, ↓reduceIte]
        else
          simp only [hc2, ↓reduceIte]
      dsimp only [parShift, s]
      if hpc : c % 2 = 0 then
        simp only [hoff, hpc, ↓reduceIte]
        rw [nat_mod_add_left_cancel, nat_mod_add_right_cancel]
        congr 1; omega
      else
        simp only [hoff, hpc, ↓reduceIte]
        rw [nat_mod_add_left_cancel]
        congr 1; omega
    else if hdn : r = 2 ∨ r = 3 ∨ r = 6 ∨ (16 ≤ r ∧ (r - 16) % 4 = 2) then
      refine mkRow (N - 2) (by omega) (by omega) fun ⟨c, hc⟩ => ?_
      have hoff : step1Off r c = if c % 2 = 0 then 0 else 2 := by
        unfold step1Off
        if hc2 : c % 2 = 0 then
          simp only [hc2, ↓reduceIte]
          rcases hdn with rfl | rfl | rfl | ⟨h1, h2⟩
          · rfl
          · rfl
          · rfl
          · simp only [show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 4 by omega,
              show r ≠ 2 by omega, show r ≠ 3 by omega, show r ≠ 6 by omega,
              or_self, h1, h2, show (2 : Nat) ≠ 0 by decide, ↓reduceIte]
        else
          simp only [hc2, ↓reduceIte]
      dsimp only [parShift, s]
      if hpc : c % 2 = 0 then
        simp only [hoff, hpc, ↓reduceIte]
        rw [nat_mod_add_left_cancel, nat_mod_add_right_cancel]
        rw [show r + (4 * m + 14) + 2 + (c + (N - 2)) = (r + c + 0 + (4 * m + 14)) + N by omega,
            Nat.add_mod_right]
      else
        simp only [hoff, hpc, ↓reduceIte]
        rw [nat_mod_add_left_cancel]
        congr 1; omega
    else
      refine mkRow 0 (by omega) (by decide) fun ⟨c, hc⟩ => ?_
      have hoff : step1Off r c = 2 := by
        have hnu : ¬ (r = 0 ∨ r = 1 ∨ r = 4) := fun h =>
          hup (match h with | Or.inl e => Or.inl e | Or.inr (Or.inl e) => Or.inr (Or.inl e) | Or.inr (Or.inr e) => Or.inr (Or.inr (Or.inl e)))
        have hnd : ¬ (r = 2 ∨ r = 3 ∨ r = 6) := fun h =>
          hdn (match h with | Or.inl e => Or.inl e | Or.inr (Or.inl e) => Or.inr (Or.inl e) | Or.inr (Or.inr e) => Or.inr (Or.inr (Or.inl e)))
        unfold step1Off
        if hc2 : c % 2 = 0 then
          simp only [hc2, hnu, hnd, ↓reduceIte]
          if h16 : 16 ≤ r then
            have hm0 : (r - 16) % 4 ≠ 0 := fun e => hup (Or.inr (Or.inr (Or.inr ⟨h16, e⟩)))
            have hm2 : (r - 16) % 4 ≠ 2 := fun e => hdn (Or.inr (Or.inr (Or.inr ⟨h16, e⟩)))
            simp only [h16, hm0, hm2, ↓reduceIte]
          else
            simp only [h16, ↓reduceIte]
        else
          simp only [hc2, ↓reduceIte]
      dsimp only [parShift, s]
      simp only [hoff, Nat.add_zero, Nat.mod_eq_of_lt hc, ite_self]
      rw [nat_mod_add_left_cancel]
      congr 1; omega
  · intro ⟨c, hc⟩
    let s := (c + 2 + (4 * m + 14)) % N
    have hs : s < N := Nat.mod_lt _ hn
    let f : Fin N → Fin N := fun r => ⟨colStep1 c r.val, (colStep1_props m c r.val r.isLt).1⟩
    have hf_bij : Function.Bijective f :=
      bijective_of_left_right_inv f f
        (fun r => Fin.ext (colStep1_props m c r.val r.isLt).2.1)
        (fun r => Fin.ext (colStep1_props m c r.val r.isLt).2.1)
    have hEq : (fun r : Fin N => step1Sq m r ⟨c, hc⟩) = fun r => addConstMod N hn s (f r) := by
      funext ⟨r, hr⟩
      apply Fin.ext
      have hp := (colStep1_props m c r hr).2.2
      dsimp only [step1Sq, addConstMod, f, s]
      rw [nat_mod_add_left_cancel]
      congr 1; omega
    rw [hEq]
    exact bijective_comp (addConstMod_bijective N hn s hs) hf_bij

private def rowTrade (r c : Nat) : Nat :=
  if r ≤ 5 ∧ 6 ≤ c ∧ c ≤ 11 then
    if r = 0 then if c = 6 then 9 else if c = 8 then 6 else if c = 9 then 8 else c
    else if r = 1 then if c = 6 then 7 else if c = 7 then 6 else if c = 8 then 9 else if c = 9 then 8 else c
    else if r = 2 then if c = 7 then 8 else if c = 8 then 9 else if c = 9 then 7 else c
    else if r = 4 ∨ r = 5 then if c = 10 then 11 else if c = 11 then 10 else c
    else c
  else c

private def rowTradeInv (r c : Nat) : Nat :=
  if r ≤ 5 ∧ 6 ≤ c ∧ c ≤ 11 then
    if r = 0 then if c = 6 then 8 else if c = 8 then 9 else if c = 9 then 6 else c
    else if r = 2 then if c = 7 then 9 else if c = 8 then 7 else if c = 9 then 8 else c
    else rowTrade r c
  else c

private def colTrade (c r : Nat) : Nat :=
  if r ≤ 5 ∧ 6 ≤ c ∧ c ≤ 11 then
    if c = 6 then if r = 0 then 1 else if r = 1 then 0 else r
    else if c = 7 then if r = 1 then 2 else if r = 2 then 1 else r
    else if c = 8 then if r = 0 then 2 else if r = 1 then 0 else if r = 2 then 1 else r
    else if c = 9 then if r = 0 then 1 else if r = 1 then 2 else if r = 2 then 0 else r
    else if c = 10 ∨ c = 11 then if r = 4 then 5 else if r = 5 then 4 else r
    else r
  else r

private def colTradeInv (c r : Nat) : Nat :=
  if r ≤ 5 ∧ 6 ≤ c ∧ c ≤ 11 then
    if c = 8 then if r = 0 then 1 else if r = 1 then 2 else if r = 2 then 0 else r
    else if c = 9 then if r = 0 then 2 else if r = 1 then 0 else if r = 2 then 1 else r
    else colTrade c r
  else r

private def checkTrades : Bool :=
  allBelow 6 fun r =>
    allBelow 6 fun i =>
      let c := i + 6
      let c' := rowTrade r c
      let ci := rowTradeInv r c
      let r' := colTrade c r
      let ri := colTradeInv c r
      Nat.blt c' 12 && Nat.blt ci 12 &&
      Nat.beq (rowTradeInv r c') c && Nat.beq (rowTrade r ci) c &&
      Nat.beq (c + deltaOff r c) (c' + step1Off r c') &&
      Nat.blt r' 6 && Nat.blt ri 6 &&
      Nat.beq (colTradeInv c r') r && Nat.beq (colTrade c ri) r &&
      Nat.beq (r + deltaOff r c) (r' + step1Off r' c)

private theorem checkTrades_ok : checkTrades = true := rfl

private theorem outside_box_tr {r c : Nat} (h : ¬ (r < 6 ∧ 6 ≤ c ∧ c < 12)) : 6 ≤ r ∨ c < 6 ∨ 12 ≤ c :=
  if hr : r < 6 then
    if hc1 : c < 6 then Or.inr (Or.inl hc1)
    else if hc2 : c < 12 then absurd ⟨hr, Nat.le_of_not_lt hc1, hc2⟩ h
    else Or.inr (Or.inr (Nat.le_of_not_lt hc2))
  else Or.inl (Nat.le_of_not_lt hr)

private theorem rowTrade_outside (r c : Nat) (h : 6 ≤ r ∨ c < 6 ∨ 12 ≤ c) :
    rowTrade r c = c ∧ rowTradeInv r c = c := by
  have hn : ¬ (r ≤ 5 ∧ 6 ≤ c ∧ c ≤ 11) := by omega
  simp only [rowTradeInv, rowTrade, hn, ↓reduceIte, and_self]

private theorem colTrade_outside (c r : Nat) (h : 6 ≤ r ∨ c < 6 ∨ 12 ≤ c) :
    colTrade c r = r ∧ colTradeInv c r = r := by
  have hn : ¬ (r ≤ 5 ∧ 6 ≤ c ∧ c ≤ 11) := by omega
  simp only [colTradeInv, colTrade, hn, ↓reduceIte, and_self]

private theorem trade_cell (r c : Nat) (hr : r < 6) (hc : 6 ≤ c ∧ c < 12) :
    rowTrade r c < 12 ∧ rowTradeInv r c < 12 ∧
    rowTradeInv r (rowTrade r c) = c ∧ rowTrade r (rowTradeInv r c) = c ∧
    c + deltaOff r c = rowTrade r c + step1Off r (rowTrade r c) ∧
    colTrade c r < 6 ∧ colTradeInv c r < 6 ∧
    colTradeInv c (colTrade c r) = r ∧ colTrade c (colTradeInv c r) = r ∧
    r + deltaOff r c = colTrade c r + step1Off (colTrade c r) c := by
  have h := allBelow_spec (allBelow_spec checkTrades_ok r hr) (c - 6) (by omega)
  rw [show c - 6 + 6 = c by omega] at h
  have ⟨h, h10⟩ := and_true_elim h; have ⟨h, h9⟩ := and_true_elim h
  have ⟨h, h8⟩ := and_true_elim h;  have ⟨h, h7⟩ := and_true_elim h
  have ⟨h, h6⟩ := and_true_elim h;  have ⟨h, h5⟩ := and_true_elim h
  have ⟨h, h4⟩ := and_true_elim h;  have ⟨h, h3⟩ := and_true_elim h
  have ⟨h1, h2⟩ := and_true_elim h
  exact ⟨blt_true_iff h1, blt_true_iff h2, Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4,
    Nat.eq_of_beq_eq_true h5, blt_true_iff h6, blt_true_iff h7, Nat.eq_of_beq_eq_true h8,
    Nat.eq_of_beq_eq_true h9, Nat.eq_of_beq_eq_true h10⟩

private theorem square_isLatin (m : Nat) : IsLatin (2 * (2 * m + 8)) (square m) := by
  let N := 2 * (2 * m + 8)
  have hL := step1Sq_isLatin m
  constructor
  · intro r
    have hlt : ∀ c : Fin N, rowTrade r.val c.val < N := fun c => by
      if h : r.val < 6 ∧ 6 ≤ c.val ∧ c.val < 12 then exact Nat.lt_of_lt_of_le (trade_cell r.val c.val h.1 h.2).1 (by omega)
      else rw [(rowTrade_outside r.val c.val (outside_box_tr h)).1]; exact c.isLt
    have hlti : ∀ c : Fin N, rowTradeInv r.val c.val < N := fun c => by
      if h : r.val < 6 ∧ 6 ≤ c.val ∧ c.val < 12 then exact Nat.lt_of_lt_of_le (trade_cell r.val c.val h.1 h.2).2.1 (by omega)
      else rw [(rowTrade_outside r.val c.val (outside_box_tr h)).2]; exact c.isLt
    let φ : Fin N → Fin N := fun c => ⟨rowTrade r.val c.val, hlt c⟩
    let ψ : Fin N → Fin N := fun c => ⟨rowTradeInv r.val c.val, hlti c⟩
    have hφ : Function.Bijective φ := bijective_of_left_right_inv φ ψ
      (fun c => Fin.ext <| if h : r.val < 6 ∧ 6 ≤ c.val ∧ c.val < 12 then (trade_cell _ _ h.1 h.2).2.2.1
        else by have ho := rowTrade_outside r.val c.val (outside_box_tr h); dsimp only [φ, ψ]; rw [ho.1, ho.2])
      (fun c => Fin.ext <| if h : r.val < 6 ∧ 6 ≤ c.val ∧ c.val < 12 then (trade_cell _ _ h.1 h.2).2.2.2.1
        else by have ho := rowTrade_outside r.val c.val (outside_box_tr h); dsimp only [φ, ψ]; rw [ho.2, ho.1])
    have hEq : (fun c => square m r c) = fun c => step1Sq m r (φ c) := funext fun c => Fin.ext <| by
      dsimp only [square, step1Sq, φ]
      if h : r.val < 6 ∧ 6 ≤ c.val ∧ c.val < 12 then
        have ht := (trade_cell _ _ h.1 h.2).2.2.2.2.1; congr 1; omega
      else
        rw [deltaOff_eq_step1 r.val c.val (outside_box_tr h), (rowTrade_outside r.val c.val (outside_box_tr h)).1]
    rw [hEq]; exact bijective_comp (hL.1 r) hφ
  · intro c
    have hlt : ∀ r : Fin N, colTrade c.val r.val < N := fun r => by
      if h : r.val < 6 ∧ 6 ≤ c.val ∧ c.val < 12 then exact Nat.lt_of_lt_of_le (trade_cell r.val c.val h.1 h.2).2.2.2.2.2.1 (by omega)
      else rw [(colTrade_outside c.val r.val (outside_box_tr h)).1]; exact r.isLt
    have hlti : ∀ r : Fin N, colTradeInv c.val r.val < N := fun r => by
      if h : r.val < 6 ∧ 6 ≤ c.val ∧ c.val < 12 then exact Nat.lt_of_lt_of_le (trade_cell r.val c.val h.1 h.2).2.2.2.2.2.2.1 (by omega)
      else rw [(colTrade_outside c.val r.val (outside_box_tr h)).2]; exact r.isLt
    let φ : Fin N → Fin N := fun r => ⟨colTrade c.val r.val, hlt r⟩
    let ψ : Fin N → Fin N := fun r => ⟨colTradeInv c.val r.val, hlti r⟩
    have hφ : Function.Bijective φ := bijective_of_left_right_inv φ ψ
      (fun r => Fin.ext <| if h : r.val < 6 ∧ 6 ≤ c.val ∧ c.val < 12 then (trade_cell _ _ h.1 h.2).2.2.2.2.2.2.2.1
        else by have ho := colTrade_outside c.val r.val (outside_box_tr h); dsimp only [φ, ψ]; rw [ho.1, ho.2])
      (fun r => Fin.ext <| if h : r.val < 6 ∧ 6 ≤ c.val ∧ c.val < 12 then (trade_cell _ _ h.1 h.2).2.2.2.2.2.2.2.2.1
        else by have ho := colTrade_outside c.val r.val (outside_box_tr h); dsimp only [φ, ψ]; rw [ho.2, ho.1])
    have hEq : (fun r => square m r c) = fun r => step1Sq m (φ r) c := funext fun r => Fin.ext <| by
      dsimp only [square, step1Sq, φ]
      if h : r.val < 6 ∧ 6 ≤ c.val ∧ c.val < 12 then
        have ht := (trade_cell _ _ h.1 h.2).2.2.2.2.2.2.2.2.2; congr 1; omega
      else
        rw [deltaOff_eq_step1 r.val c.val (outside_box_tr h), (colTrade_outside c.val r.val (outside_box_tr h)).1]
    rw [hEq]; exact bijective_comp (hL.2 c) hφ

/-! ## 3. Row Extrema, Three Drop-1 Peaks, and `HasNoDisjointTransversals` -/

private def loOff (r : Nat) : Nat :=
  if r = 2 ∨ r = 3 ∨ r = 6 then 0
  else if r = 5 then 1
  else if 16 ≤ r ∧ (r - 16) % 4 = 2 then 0
  else 2

private def hiOff (r : Nat) : Nat :=
  if r = 0 then 5
  else if r = 1 ∨ r = 4 then 4
  else if r = 2 ∨ r = 5 then 3
  else if 16 ≤ r ∧ (r - 16) % 4 = 0 then 4
  else 2

private def checkRowBounds : Bool :=
  (allBelow 7 fun r => allBelow 6 fun i =>
    Nat.ble (loOff r) (deltaOff r (i + 6)) && Nat.ble (deltaOff r (i + 6)) (hiOff r)) &&
  (allBelow 7 fun r => allBelow 2 fun p =>
    Nat.ble (loOff r) (step1Off r p) && Nat.ble (step1Off r p) (hiOff r))

private def checkPeaks : Bool :=
  allBelow 6 fun i =>
    let c := i + 6
    (Nat.beq c 6  || Nat.ble (deltaOff 0 c) 4) &&
    (Nat.beq c 8  || Nat.ble (deltaOff 2 c) 2) &&
    (Nat.beq c 10 || Nat.ble (deltaOff 5 c) 2)

private theorem checkRowBounds_ok : checkRowBounds = true := rfl
private theorem checkPeaks_ok : checkPeaks = true := rfl

private theorem outside_col {c : Nat} (hc : ¬ (6 ≤ c ∧ c ≤ 11)) : c < 6 ∨ 12 ≤ c :=
  if h1 : c < 6 then Or.inl h1
  else if h2 : c ≤ 11 then absurd ⟨Nat.le_of_not_lt h1, h2⟩ hc
  else Or.inr (Nat.lt_of_not_ge h2)

private theorem deltaOff_bounds (r c : Nat) : loOff r ≤ deltaOff r c ∧ deltaOff r c ≤ hiOff r := by
  if hr : r < 7 then
    have ⟨hb1, hb2⟩ := and_true_elim checkRowBounds_ok
    if hc : 6 ≤ c ∧ c ≤ 11 then
      have h := allBelow_spec (allBelow_spec hb1 r hr) (c - 6) (by omega)
      rw [show c - 6 + 6 = c by omega] at h
      have ⟨h1, h2⟩ := and_true_elim h
      exact ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2⟩
    else
      rw [deltaOff_eq_step1 r c (Or.inr (outside_col hc)), step1Off_mod2 r c (c % 2) (Nat.mod_mod c 2).symm]
      have ⟨h1, h2⟩ := and_true_elim (allBelow_spec (allBelow_spec hb2 r hr) (c % 2) (Nat.mod_lt c (by decide)))
      exact ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2⟩
  else
    rw [deltaOff_eq_step1 r c (Or.inl (by omega))]
    unfold loOff hiOff step1Off
    simp only [show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega,
      show r ≠ 3 by omega, show r ≠ 4 by omega, show r ≠ 5 by omega,
      show r ≠ 6 by omega, or_self, ↓reduceIte]
    if h16 : 16 ≤ r then
      simp only [h16, true_and, ↓reduceIte]
      if hc : c % 2 = 0 then
        if hm0 : (r - 16) % 4 = 0 then
          simp only [hc, hm0, ↓reduceIte]; exact ⟨by decide, by decide⟩
        else if hm2 : (r - 16) % 4 = 2 then
          simp only [hc, hm2, show (2 : Nat) ≠ 0 by decide, ↓reduceIte]; exact ⟨by decide, by decide⟩
        else
          simp only [hc, hm0, hm2, ↓reduceIte]; exact ⟨by decide, by decide⟩
      else
        if hm0 : (r - 16) % 4 = 0 then
          simp only [hc, hm0, ↓reduceIte]; exact ⟨by decide, by decide⟩
        else if hm2 : (r - 16) % 4 = 2 then
          simp only [hc, hm2, show (2 : Nat) ≠ 0 by decide, ↓reduceIte]; exact ⟨by decide, by decide⟩
        else
          simp only [hc, hm0, hm2, ↓reduceIte]; exact ⟨by decide, by decide⟩
    else
      simp only [h16, false_and, ↓reduceIte]
      if hc : c % 2 = 0 then simp only [hc, ↓reduceIte]; exact ⟨by decide, by decide⟩
      else simp only [hc, ↓reduceIte]; exact ⟨by decide, by decide⟩

private theorem peak_bounds (c : Nat) :
    (c ≠ 6 → deltaOff 0 c ≤ 4) ∧ (c ≠ 8 → deltaOff 2 c ≤ 2) ∧ (c ≠ 10 → deltaOff 5 c ≤ 2) := by
  if hc : 6 ≤ c ∧ c ≤ 11 then
    have h := allBelow_spec checkPeaks_ok (c - 6) (by omega)
    rw [show c - 6 + 6 = c by omega] at h
    have ⟨h01, h2⟩ := and_true_elim h
    have ⟨h0, h1⟩ := and_true_elim h01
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
    have hout : c < 6 ∨ 12 ≤ c := outside_col hc
    refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
    · rw [deltaOff_eq_step1 0 c (Or.inr hout)]; unfold step1Off
      if hp : c % 2 = 0 then simp only [hp, ↓reduceIte]; decide else simp only [hp, ↓reduceIte]; decide
    · rw [deltaOff_eq_step1 2 c (Or.inr hout)]; unfold step1Off
      if hp : c % 2 = 0 then simp only [hp, ↓reduceIte]; decide else simp only [hp, ↓reduceIte]; decide
    · rw [deltaOff_eq_step1 5 c (Or.inr hout)]; unfold step1Off
      if hp : c % 2 = 0 then simp only [hp, ↓reduceIte]; decide else simp only [hp, ↓reduceIte]; decide

private theorem loOff_tail (r : Nat) (hr : 16 ≤ r) :
    loOff r = if (r - 16) % 4 = 2 then 0 else 2 := by
  simp only [loOff, hr, true_and, show r ≠ 2 by omega, show r ≠ 3 by omega,
    show r ≠ 5 by omega, show r ≠ 6 by omega, or_self, ↓reduceIte]

private theorem hiOff_tail (r : Nat) (hr : 16 ≤ r) :
    hiOff r = if (r - 16) % 4 = 0 then 4 else 2 := by
  simp only [hiOff, hr, true_and, show r ≠ 0 by omega, show r ≠ 1 by omega,
    show r ≠ 2 by omega, show r ≠ 4 by omega, show r ≠ 5 by omega, or_self, ↓reduceIte]

private theorem finSum_eq_cast {n₁ n₂ : Nat} (h : n₁ = n₂) (f : Nat → Int) :
    finSum (fun i : Fin n₁ => f i.val) = finSum (fun i : Fin n₂ => f i.val) := by
  subst h; rfl

private theorem finSum_blocks (f : Nat → Int) (blk : Int)
    (hblk : ∀ t : Nat, f (16 + 4 * t) + f (16 + (4 * t + 1)) +
      f (16 + (4 * t + 2)) + f (16 + (4 * t + 3)) = blk) :
    ∀ m : Nat, finSum (fun j : Fin (4 * m) => f (16 + j.val)) = (m : Int) * blk
  | 0 => by simp only [Nat.mul_zero, finSum_zero, Int.natCast_zero, Int.zero_mul]
  | m + 1 => by
    rw [finSum_eq_cast (f := fun x => f (16 + x)) (show 4 * (m + 1) = (4 * m + 3) + 1 by omega)]
    simp only [finSum_succ, Fin.val_castSucc, Fin.val_last]
    rw [finSum_blocks f blk hblk m, Int.add_assoc, Int.add_assoc, Int.add_assoc,
        ← Int.add_assoc (f (16 + 4 * m)), ← Int.add_assoc (f (16 + 4 * m) + _), hblk m,
        Int.natCast_add, Int.add_mul, show ((1 : Nat) : Int) = 1 from rfl, Int.one_mul]

private theorem sum_lo_cap : finSum (fun i : Fin 16 => (loOff i.val : Int) - 2) = -7 := rfl
private theorem sum_hi_cap : finSum (fun i : Fin 16 => (hiOff i.val : Int) - 2) = 9 := rfl

private theorem lo_block (t : Nat) :
    ((loOff (16 + 4 * t) : Int) - 2) + ((loOff (16 + (4 * t + 1)) : Int) - 2) +
    ((loOff (16 + (4 * t + 2)) : Int) - 2) + ((loOff (16 + (4 * t + 3)) : Int) - 2) = -2 := by
  rw [loOff_tail _ (by omega), loOff_tail _ (by omega),
      loOff_tail _ (by omega), loOff_tail _ (by omega)]
  simp only [Nat.add_sub_cancel_left, Nat.mul_mod_right,
    show (4 * t + 1) % 4 = 1 by omega, show (4 * t + 2) % 4 = 2 by omega,
    show (4 * t + 3) % 4 = 3 by omega, ↓reduceIte,
    show (0 : Nat) ≠ 2 by decide, show (1 : Nat) ≠ 2 by decide, show (3 : Nat) ≠ 2 by decide]
  rfl

private theorem hi_block (t : Nat) :
    ((hiOff (16 + 4 * t) : Int) - 2) + ((hiOff (16 + (4 * t + 1)) : Int) - 2) +
    ((hiOff (16 + (4 * t + 2)) : Int) - 2) + ((hiOff (16 + (4 * t + 3)) : Int) - 2) = 2 := by
  rw [hiOff_tail _ (by omega), hiOff_tail _ (by omega),
      hiOff_tail _ (by omega), hiOff_tail _ (by omega)]
  simp only [Nat.add_sub_cancel_left, Nat.mul_mod_right,
    show (4 * t + 1) % 4 = 1 by omega, show (4 * t + 2) % 4 = 2 by omega,
    show (4 * t + 3) % 4 = 3 by omega, ↓reduceIte,
    show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 0 by decide]
  rfl

private theorem square_mod_delta (m r c d : Nat) :
    (((r + c + d + (4 * m + 14)) % (2 * (2 * m + 8)) : Nat) : Int) % (2 * ((2 * m + 8 : Nat) : Int)) =
      ((r : Int) + (c : Int) + ((d : Int) - 2)) % (2 * ((2 * m + 8 : Nat) : Int)) := by
  rw [Int.natCast_emod, Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl, Int.emod_emod]
  have h : ((r + c + d + (4 * m + 14) : Nat) : Int) =
      ((r : Int) + (c : Int) + ((d : Int) - 2)) + (2 * ((2 * m + 8 : Nat) : Int)) * 1 := by omega
  rw [h, Int.add_mul_emod_self_left]

private theorem square_noDisjoint (m : Nat) :
    HasNoDisjointTransversals (2 * (2 * m + 8)) (square m) := by
  let lo : Fin (2 * (2 * m + 8)) → Int := fun r => (loOff r.val : Int) - 2
  let hi : Fin (2 * (2 * m + 8)) → Int := fun r => (hiOff r.val : Int) - 2
  have hsplit : 2 * (2 * m + 8) = 16 + 4 * m := by omega
  have hlo : finSum lo = -7 + (m : Int) * (-2) := by
    change finSum (fun i : Fin (2 * (2 * m + 8)) => (loOff i.val : Int) - 2) = _
    rw [finSum_eq_cast (f := fun x => (loOff x : Int) - 2) hsplit, finSum_split, sum_lo_cap,
        finSum_blocks (fun x => (loOff x : Int) - 2) (-2) lo_block m]
  have hhi : finSum hi = 9 + (m : Int) * 2 := by
    change finSum (fun i : Fin (2 * (2 * m + 8)) => (hiOff i.val : Int) - 2) = _
    rw [finSum_eq_cast (f := fun x => (hiOff x : Int) - 2) hsplit, finSum_split, sum_hi_cap,
        finSum_blocks (fun x => (hiOff x : Int) - 2) 2 hi_block m]
  exact no_disjoint_of_three_peaks (m := 2 * m + 8) (by omega)
    (square m) (fun r c => (deltaOff r.val c.val : Int) - 2)
    (fun r c => square_mod_delta m r.val c.val (deltaOff r.val c.val))
    ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨5, by omega⟩
    ⟨6, by omega⟩ ⟨8, by omega⟩ ⟨10, by omega⟩
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
    lo hi 1 1 1
    (fun r c => let h := deltaOff_bounds r.val c.val
      ⟨Int.sub_le_sub_right (Int.ofNat_le.mpr h.1) 2, Int.sub_le_sub_right (Int.ofNat_le.mpr h.2) 2⟩)
    (fun c hne => by
      have := (peak_bounds c.val).1 (fun h => hne (Fin.ext h))
      change (deltaOff 0 c.val : Int) - 2 ≤ (hiOff 0 : Int) - 2 - 1
      rw [show hiOff 0 = 5 from rfl]; omega)
    (fun c hne => by
      have := (peak_bounds c.val).2.1 (fun h => hne (Fin.ext h))
      change (deltaOff 2 c.val : Int) - 2 ≤ (hiOff 2 : Int) - 2 - 1
      rw [show hiOff 2 = 3 from rfl]; omega)
    (fun c hne => by
      have := (peak_bounds c.val).2.2 (fun h => hne (Fin.ext h))
      change (deltaOff 5 c.val : Int) - 2 ≤ (hiOff 5 : Int) - 2 - 1
      rw [show hiOff 5 = 3 from rfl]; omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)

/-! ## 4. Parity-Split Affine Cap Bijections and Three Witness Transversals -/

private structure CapSpec where
  eq : Nat
  p : List Nat
  pinv : List Nat
  s : List Nat
  sinv : List Nat
  dOff : Nat → Nat

private def isLowC (x : Nat) : Bool :=
  if x % 2 = 0 then Nat.blt x 12 else Nat.blt x 5

private def isLowS (y : Nat) : Bool :=
  if y % 2 = 0 then Nat.blt y 6 else Nat.blt y 11

private def colBase (m : Nat) (p : List Nat) (hp : ∀ i < 16, tbl p i < 16)
    (r : Fin (2 * (2 * m + 8))) : Fin (2 * (2 * m + 8)) :=
  if hr : r.val < 16 then
    let x := tbl p r.val
    have : x < 16 := hp r.val hr
    ⟨if isLowC x then x else 2 * m + x, by split <;> omega⟩
  else
    let t := (r.val - 16) / 4
    let rem := (r.val - 16) % 4
    ⟨if rem = 0 then 2 * m + 10 - 2 * t
     else if rem = 1 then 4 * m + 14 - 2 * t
     else if rem = 2 then 2 * m + 3 - 2 * t
     else 4 * m + 15 - 2 * t, by repeat (first | split | omega)⟩

private def colBaseInv (m : Nat) (pinv : List Nat) (hpinv : ∀ j < 16, tbl pinv j < 16)
    (u : Fin (2 * (2 * m + 8))) : Fin (2 * (2 * m + 8)) :=
  if u.val % 2 = 0 then
    if h1 : u.val < 12 then
      ⟨tbl pinv u.val, Nat.lt_of_lt_of_le (hpinv u.val (by omega)) (by omega)⟩
    else if h2 : u.val < 2 * m + 12 then
      ⟨16 + 4 * ((2 * m + 10 - u.val) / 2), by omega⟩
    else if h3 : u.val < 2 * m + 16 then
      ⟨tbl pinv (u.val - 2 * m), Nat.lt_of_lt_of_le (hpinv _ (by omega)) (by omega)⟩
    else
      ⟨17 + 4 * ((4 * m + 14 - u.val) / 2), by omega⟩
  else
    if h1 : u.val < 5 then
      ⟨tbl pinv u.val, Nat.lt_of_lt_of_le (hpinv u.val (by omega)) (by omega)⟩
    else if h2 : u.val < 2 * m + 5 then
      ⟨18 + 4 * ((2 * m + 3 - u.val) / 2), by omega⟩
    else if h3 : u.val < 2 * m + 16 then
      ⟨tbl pinv (u.val - 2 * m), Nat.lt_of_lt_of_le (hpinv _ (by omega)) (by omega)⟩
    else
      ⟨19 + 4 * ((4 * m + 15 - u.val) / 2), by omega⟩

private theorem colBase_left_inv (m : Nat) (p pinv : List Nat)
    (hp : ∀ i < 16, tbl p i < 16) (hpinv : ∀ j < 16, tbl pinv j < 16)
    (hl : ∀ i < 16, tbl pinv (tbl p i) = i) :
    ∀ r : Fin (2 * (2 * m + 8)), colBaseInv m pinv hpinv (colBase m p hp r) = r
  | ⟨r, hrb⟩ => Fin.ext <| by
    unfold colBase colBaseInv
    if hr : r < 16 then
      have hx := hp r hr
      have hinv := hl r hr
      simp only [hr, ↓reduceDIte, isLowC]
      if hpar : tbl p r % 2 = 0 then
        if hlt : tbl p r < 12 then
          simp only [hpar, blt_true_of_lt hlt, ↓reduceIte, hlt, ↓reduceDIte]; exact hinv
        else
          have hbf : Nat.blt (tbl p r) 12 = false := blt_false_of_not_lt hlt
          simp only [hpar, hbf, Bool.false_eq_true, ↓reduceIte,
            show (2 * m + tbl p r) % 2 = 0 by omega,
            show ¬ (2 * m + tbl p r < 12) by omega,
            show ¬ (2 * m + tbl p r < 2 * m + 12) by omega,
            show 2 * m + tbl p r < 2 * m + 16 by omega, ↓reduceDIte,
            Nat.add_sub_cancel_left]
          exact hinv
      else
        if hlt : tbl p r < 5 then
          simp only [hpar, blt_true_of_lt hlt, ↓reduceIte, hlt, ↓reduceDIte]; exact hinv
        else
          have hbf : Nat.blt (tbl p r) 5 = false := blt_false_of_not_lt hlt
          simp only [hpar, hbf, Bool.false_eq_true, ↓reduceIte,
            show (2 * m + tbl p r) % 2 ≠ 0 by omega,
            show ¬ (2 * m + tbl p r < 5) by omega,
            show ¬ (2 * m + tbl p r < 2 * m + 5) by omega,
            show 2 * m + tbl p r < 2 * m + 16 by omega, ↓reduceDIte,
            Nat.add_sub_cancel_left]
          exact hinv
    else
      simp only [hr, ↓reduceDIte]
      if h0 : (r - 16) % 4 = 0 then
        simp only [h0, ↓reduceIte,
          show (2 * m + 10 - 2 * ((r - 16) / 4)) % 2 = 0 by omega,
          show ¬ (2 * m + 10 - 2 * ((r - 16) / 4) < 12) by omega,
          show 2 * m + 10 - 2 * ((r - 16) / 4) < 2 * m + 12 by omega, ↓reduceDIte]; omega
      else if h1 : (r - 16) % 4 = 1 then
        simp only [h1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte,
          show (4 * m + 14 - 2 * ((r - 16) / 4)) % 2 = 0 by omega,
          show ¬ (4 * m + 14 - 2 * ((r - 16) / 4) < 12) by omega,
          show ¬ (4 * m + 14 - 2 * ((r - 16) / 4) < 2 * m + 12) by omega,
          show ¬ (4 * m + 14 - 2 * ((r - 16) / 4) < 2 * m + 16) by omega, ↓reduceDIte]; omega
      else if h2 : (r - 16) % 4 = 2 then
        simp only [h2, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte,
          show (2 * m + 3 - 2 * ((r - 16) / 4)) % 2 ≠ 0 by omega,
          show ¬ (2 * m + 3 - 2 * ((r - 16) / 4) < 5) by omega,
          show 2 * m + 3 - 2 * ((r - 16) / 4) < 2 * m + 5 by omega, ↓reduceDIte]; omega
      else
        simp only [h0, h1, h2, ↓reduceIte,
          show (4 * m + 15 - 2 * ((r - 16) / 4)) % 2 ≠ 0 by omega,
          show ¬ (4 * m + 15 - 2 * ((r - 16) / 4) < 5) by omega,
          show ¬ (4 * m + 15 - 2 * ((r - 16) / 4) < 2 * m + 5) by omega,
          show ¬ (4 * m + 15 - 2 * ((r - 16) / 4) < 2 * m + 16) by omega, ↓reduceDIte]; omega

private theorem colBase_right_inv (m : Nat) (p pinv : List Nat)
    (hp : ∀ i < 16, tbl p i < 16) (hpinv : ∀ j < 16, tbl pinv j < 16)
    (hri : ∀ j < 16, tbl p (tbl pinv j) = j) :
    ∀ u : Fin (2 * (2 * m + 8)), colBase m p hp (colBaseInv m pinv hpinv u) = u
  | ⟨u, hub⟩ => Fin.ext <| by
    unfold colBaseInv colBase
    if hpar : u % 2 = 0 then
      simp only [hpar, ↓reduceIte]
      if h1 : u < 12 then
        have hi := hpinv u (by omega); have hinv := hri u (by omega)
        simp only [h1, hi, ↓reduceDIte, hinv, isLowC, hpar, blt_true_of_lt h1, ↓reduceIte]
      else if h2 : u < 2 * m + 12 then
        simp only [h1, h2, ↓reduceDIte,
          show ¬ (16 + 4 * ((2 * m + 10 - u) / 2) < 16) by omega,
          show (16 + 4 * ((2 * m + 10 - u) / 2) - 16) % 4 = 0 by omega, ↓reduceIte]; omega
      else if h3 : u < 2 * m + 16 then
        have hi := hpinv (u - 2 * m) (by omega); have hinv := hri (u - 2 * m) (by omega)
        have hbf : Nat.blt (u - 2 * m) 12 = false := blt_false_of_not_lt (by omega)
        simp only [h1, h2, h3, hi, ↓reduceDIte, hinv, isLowC, show (u - 2 * m) % 2 = 0 by omega,
          hbf, Bool.false_eq_true, ↓reduceIte]; omega
      else
        simp only [h1, h2, h3, ↓reduceDIte,
          show ¬ (17 + 4 * ((4 * m + 14 - u) / 2) < 16) by omega,
          show (17 + 4 * ((4 * m + 14 - u) / 2) - 16) % 4 = 1 by omega,
          show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; omega
    else
      simp only [hpar, ↓reduceIte]
      if h1 : u < 5 then
        have hi := hpinv u (by omega); have hinv := hri u (by omega)
        simp only [h1, hi, ↓reduceDIte, hinv, isLowC, hpar, blt_true_of_lt h1, ↓reduceIte]
      else if h2 : u < 2 * m + 5 then
        simp only [h1, h2, ↓reduceDIte,
          show ¬ (18 + 4 * ((2 * m + 3 - u) / 2) < 16) by omega,
          show (18 + 4 * ((2 * m + 3 - u) / 2) - 16) % 4 = 2 by omega,
          show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]; omega
      else if h3 : u < 2 * m + 16 then
        have hi := hpinv (u - 2 * m) (by omega); have hinv := hri (u - 2 * m) (by omega)
        have hbf : Nat.blt (u - 2 * m) 5 = false := blt_false_of_not_lt (by omega)
        simp only [h1, h2, h3, hi, ↓reduceDIte, hinv, isLowC, show (u - 2 * m) % 2 ≠ 0 by omega,
          hbf, Bool.false_eq_true, ↓reduceIte]; omega
      else
        simp only [h1, h2, h3, ↓reduceDIte,
          show ¬ (19 + 4 * ((4 * m + 15 - u) / 2) < 16) by omega,
          show (19 + 4 * ((4 * m + 15 - u) / 2) - 16) % 4 = 3 by omega,
          show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, ↓reduceIte]; omega

private def symBase (m : Nat) (s : List Nat) (hs : ∀ i < 16, tbl s i < 16)
    (r : Fin (2 * (2 * m + 8))) : Fin (2 * (2 * m + 8)) :=
  if hr : r.val < 16 then
    let y := tbl s r.val
    have : y < 16 := hs r.val hr
    ⟨if isLowS y then y else 2 * m + y, by split <;> omega⟩
  else
    let t := (r.val - 16) / 4
    let rem := (r.val - 16) % 4
    ⟨if rem = 0 then 2 * m + 16 + 2 * t
     else if rem = 1 then 11 + 2 * t
     else if rem = 2 then 2 * m + 17 + 2 * t
     else 6 + 2 * t, by repeat (first | split | omega)⟩

private def symBaseInv (m : Nat) (sinv : List Nat) (hsinv : ∀ j < 16, tbl sinv j < 16)
    (v : Fin (2 * (2 * m + 8))) : Fin (2 * (2 * m + 8)) :=
  if v.val % 2 = 0 then
    if h1 : v.val < 6 then
      ⟨tbl sinv v.val, Nat.lt_of_lt_of_le (hsinv v.val (by omega)) (by omega)⟩
    else if h2 : v.val < 2 * m + 6 then
      ⟨19 + 4 * ((v.val - 6) / 2), by omega⟩
    else if h3 : v.val < 2 * m + 16 then
      ⟨tbl sinv (v.val - 2 * m), Nat.lt_of_lt_of_le (hsinv _ (by omega)) (by omega)⟩
    else
      ⟨16 + 4 * ((v.val - (2 * m + 16)) / 2), by omega⟩
  else
    if h1 : v.val < 11 then
      ⟨tbl sinv v.val, Nat.lt_of_lt_of_le (hsinv v.val (by omega)) (by omega)⟩
    else if h2 : v.val < 2 * m + 11 then
      ⟨17 + 4 * ((v.val - 11) / 2), by omega⟩
    else if h3 : v.val < 2 * m + 16 then
      ⟨tbl sinv (v.val - 2 * m), Nat.lt_of_lt_of_le (hsinv _ (by omega)) (by omega)⟩
    else
      ⟨18 + 4 * ((v.val - (2 * m + 17)) / 2), by omega⟩

private theorem symBase_left_inv (m : Nat) (s sinv : List Nat)
    (hs : ∀ i < 16, tbl s i < 16) (hsinv : ∀ j < 16, tbl sinv j < 16)
    (hl : ∀ i < 16, tbl sinv (tbl s i) = i) :
    ∀ r : Fin (2 * (2 * m + 8)), symBaseInv m sinv hsinv (symBase m s hs r) = r
  | ⟨r, hrb⟩ => Fin.ext <| by
    unfold symBase symBaseInv
    if hr : r < 16 then
      have hy := hs r hr
      have hinv := hl r hr
      simp only [hr, ↓reduceDIte, isLowS]
      if hpar : tbl s r % 2 = 0 then
        if hlt : tbl s r < 6 then
          simp only [hpar, blt_true_of_lt hlt, ↓reduceIte, hlt, ↓reduceDIte]; exact hinv
        else
          have hbf : Nat.blt (tbl s r) 6 = false := blt_false_of_not_lt hlt
          simp only [hpar, hbf, Bool.false_eq_true, ↓reduceIte,
            show (2 * m + tbl s r) % 2 = 0 by omega,
            show ¬ (2 * m + tbl s r < 6) by omega,
            show ¬ (2 * m + tbl s r < 2 * m + 6) by omega,
            show 2 * m + tbl s r < 2 * m + 16 by omega, ↓reduceDIte,
            Nat.add_sub_cancel_left]
          exact hinv
      else
        if hlt : tbl s r < 11 then
          simp only [hpar, blt_true_of_lt hlt, ↓reduceIte, hlt, ↓reduceDIte]; exact hinv
        else
          have hbf : Nat.blt (tbl s r) 11 = false := blt_false_of_not_lt hlt
          simp only [hpar, hbf, Bool.false_eq_true, ↓reduceIte,
            show (2 * m + tbl s r) % 2 ≠ 0 by omega,
            show ¬ (2 * m + tbl s r < 11) by omega,
            show ¬ (2 * m + tbl s r < 2 * m + 11) by omega,
            show 2 * m + tbl s r < 2 * m + 16 by omega, ↓reduceDIte,
            Nat.add_sub_cancel_left]
          exact hinv
    else
      simp only [hr, ↓reduceDIte]
      if h0 : (r - 16) % 4 = 0 then
        simp only [h0, ↓reduceIte,
          show (2 * m + 16 + 2 * ((r - 16) / 4)) % 2 = 0 by omega,
          show ¬ (2 * m + 16 + 2 * ((r - 16) / 4) < 6) by omega,
          show ¬ (2 * m + 16 + 2 * ((r - 16) / 4) < 2 * m + 6) by omega,
          show ¬ (2 * m + 16 + 2 * ((r - 16) / 4) < 2 * m + 16) by omega, ↓reduceDIte]; omega
      else if h1 : (r - 16) % 4 = 1 then
        simp only [h1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte,
          show (11 + 2 * ((r - 16) / 4)) % 2 ≠ 0 by omega,
          show ¬ (11 + 2 * ((r - 16) / 4) < 11) by omega,
          show 11 + 2 * ((r - 16) / 4) < 2 * m + 11 by omega, ↓reduceDIte]; omega
      else if h2 : (r - 16) % 4 = 2 then
        simp only [h2, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte,
          show (2 * m + 17 + 2 * ((r - 16) / 4)) % 2 ≠ 0 by omega,
          show ¬ (2 * m + 17 + 2 * ((r - 16) / 4) < 11) by omega,
          show ¬ (2 * m + 17 + 2 * ((r - 16) / 4) < 2 * m + 11) by omega,
          show ¬ (2 * m + 17 + 2 * ((r - 16) / 4) < 2 * m + 16) by omega, ↓reduceDIte]; omega
      else
        simp only [h0, h1, h2, ↓reduceIte,
          show (6 + 2 * ((r - 16) / 4)) % 2 = 0 by omega,
          show ¬ (6 + 2 * ((r - 16) / 4) < 6) by omega,
          show 6 + 2 * ((r - 16) / 4) < 2 * m + 6 by omega, ↓reduceDIte]; omega

private theorem symBase_right_inv (m : Nat) (s sinv : List Nat)
    (hs : ∀ i < 16, tbl s i < 16) (hsinv : ∀ j < 16, tbl sinv j < 16)
    (hri : ∀ j < 16, tbl s (tbl sinv j) = j) :
    ∀ v : Fin (2 * (2 * m + 8)), symBase m s hs (symBaseInv m sinv hsinv v) = v
  | ⟨v, hvb⟩ => Fin.ext <| by
    unfold symBaseInv symBase
    if hpar : v % 2 = 0 then
      simp only [hpar, ↓reduceIte]
      if h1 : v < 6 then
        have hi := hsinv v (by omega); have hinv := hri v (by omega)
        simp only [h1, hi, ↓reduceDIte, hinv, isLowS, hpar, blt_true_of_lt h1, ↓reduceIte]
      else if h2 : v < 2 * m + 6 then
        simp only [h1, h2, ↓reduceDIte,
          show ¬ (19 + 4 * ((v - 6) / 2) < 16) by omega,
          show (19 + 4 * ((v - 6) / 2) - 16) % 4 = 3 by omega,
          show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, ↓reduceIte]; omega
      else if h3 : v < 2 * m + 16 then
        have hi := hsinv (v - 2 * m) (by omega); have hinv := hri (v - 2 * m) (by omega)
        have hbf : Nat.blt (v - 2 * m) 6 = false := blt_false_of_not_lt (by omega)
        simp only [h1, h2, h3, hi, ↓reduceDIte, hinv, isLowS, show (v - 2 * m) % 2 = 0 by omega,
          hbf, Bool.false_eq_true, ↓reduceIte]; omega
      else
        simp only [h1, h2, h3, ↓reduceDIte,
          show ¬ (16 + 4 * ((v - (2 * m + 16)) / 2) < 16) by omega,
          show (16 + 4 * ((v - (2 * m + 16)) / 2) - 16) % 4 = 0 by omega, ↓reduceIte]; omega
    else
      simp only [hpar, ↓reduceIte]
      if h1 : v < 11 then
        have hi := hsinv v (by omega); have hinv := hri v (by omega)
        simp only [h1, hi, ↓reduceDIte, hinv, isLowS, hpar, blt_true_of_lt h1, ↓reduceIte]
      else if h2 : v < 2 * m + 11 then
        simp only [h1, h2, ↓reduceDIte,
          show ¬ (17 + 4 * ((v - 11) / 2) < 16) by omega,
          show (17 + 4 * ((v - 11) / 2) - 16) % 4 = 1 by omega,
          show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; omega
      else if h3 : v < 2 * m + 16 then
        have hi := hsinv (v - 2 * m) (by omega); have hinv := hri (v - 2 * m) (by omega)
        have hbf : Nat.blt (v - 2 * m) 11 = false := blt_false_of_not_lt (by omega)
        simp only [h1, h2, h3, hi, ↓reduceDIte, hinv, isLowS, show (v - 2 * m) % 2 ≠ 0 by omega,
          hbf, Bool.false_eq_true, ↓reduceIte]; omega
      else
        simp only [h1, h2, h3, ↓reduceDIte,
          show ¬ (18 + 4 * ((v - (2 * m + 17)) / 2) < 16) by omega,
          show (18 + 4 * ((v - (2 * m + 17)) / 2) - 16) % 4 = 2 by omega,
          show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]; omega

private def checkCap (cfg : CapSpec) : Bool :=
  Nat.ble cfg.eq 4 && Nat.beq (cfg.eq % 2) 0 &&
  allBelow 16 fun i =>
    let pi := tbl cfg.p i
    let si := tbl cfg.s i
    let di := cfg.dOff i
    let u0 := pi
    let u1 := if isLowC pi then pi else 2 + pi
    let u2 := if isLowC pi then pi else 4 + pi
    let u3 := if isLowC pi then pi else 6 + pi
    Nat.blt pi 16 && Nat.blt (tbl cfg.pinv i) 16 &&
    Nat.blt si 16 && Nat.blt (tbl cfg.sinv i) 16 &&
    Nat.beq (tbl cfg.pinv pi) i && Nat.beq (tbl cfg.p (tbl cfg.pinv i)) i &&
    Nat.beq (tbl cfg.sinv si) i && Nat.beq (tbl cfg.s (tbl cfg.sinv i)) i &&
    (isLowC pi == isLowS si) &&
    Nat.beq (i + pi + di) (si + if si % 2 = 0 then 14 else 6) &&
    Nat.beq (deltaOff i ((cfg.eq + u0) % 16)) di &&
    Nat.beq (deltaOff i ((cfg.eq + u1) % 20)) di &&
    Nat.beq (deltaOff i ((cfg.eq + u2) % 24)) di &&
    Nat.beq (deltaOff i ((cfg.eq + u3) % 28)) di &&
    (if isLowC pi then Nat.beq (deltaOff i (cfg.eq + pi)) di else Nat.beq (step1Off i (cfg.eq + pi)) di)

private def transCol (m : Nat) (cfg : CapSpec) (r : Fin (2 * (2 * m + 8))) :
    Fin (2 * (2 * m + 8)) :=
  let u :=
    if r.val < 16 then
      let x := tbl cfg.p r.val
      if isLowC x then x else 2 * m + x
    else
      let t := (r.val - 16) / 4
      let rem := (r.val - 16) % 4
      if rem = 0 then 2 * m + 10 - 2 * t
      else if rem = 1 then 4 * m + 14 - 2 * t
      else if rem = 2 then 2 * m + 3 - 2 * t
      else 4 * m + 15 - 2 * t
  ⟨(cfg.eq + u) % (2 * (2 * m + 8)), Nat.mod_lt _ (by omega)⟩

private theorem isLowC_bound (x : Nat) :
    (isLowC x = true → x ≤ 10) ∧ (isLowC x = false → 5 ≤ x) := by
  unfold isLowC
  constructor <;> intro h
  · split at h
    · have := blt_true_iff h; omega
    · have := blt_true_iff h; omega
  · split at h
    · have : ¬ x < 12 := fun hlt => by rw [blt_true_of_lt hlt] at h; cases h
      omega
    · have : ¬ x < 5 := fun hlt => by rw [blt_true_of_lt hlt] at h; cases h
      omega

private theorem deltaOff_cap_eval (eq pi rv di : Nat)
    (heq : eq ≤ 4) (hpi : pi < 16)
    (hd0 : deltaOff rv ((eq + pi) % 16) = di)
    (hd1 : deltaOff rv ((eq + if isLowC pi then pi else 2 + pi) % 20) = di)
    (hd2 : deltaOff rv ((eq + if isLowC pi then pi else 4 + pi) % 24) = di)
    (hd3 : deltaOff rv ((eq + if isLowC pi then pi else 6 + pi) % 28) = di)
    (hd4 : if isLowC pi then deltaOff rv (eq + pi) = di else step1Off rv (eq + pi) = di) :
    ∀ m : Nat, deltaOff rv ((eq + if isLowC pi then pi else 2 * m + pi) % (2 * (2 * m + 8))) = di
  | 0 => by cases hlc : isLowC pi <;> simpa [hlc] using hd0
  | 1 => by cases hlc : isLowC pi <;> simpa [hlc] using hd1
  | 2 => by cases hlc : isLowC pi <;> simpa [hlc] using hd2
  | 3 => by cases hlc : isLowC pi <;> simpa [hlc] using hd3
  | m + 4 => by
    cases hlc : isLowC pi
    · have hge := (isLowC_bound pi).2 hlc
      simp only [Bool.false_eq_true, ↓reduceIte,
        Nat.mod_eq_of_lt (show eq + (2 * (m + 4) + pi) < 2 * (2 * (m + 4) + 8) by omega)]
      rw [deltaOff_eq_step1 rv _ (Or.inr (Or.inr (by omega))),
          step1Off_mod2 rv _ (eq + pi) (by omega)]
      simpa only [hlc, Bool.false_eq_true, ↓reduceIte] using hd4
    · have hle := (isLowC_bound pi).1 hlc
      simp only [↓reduceIte,
        Nat.mod_eq_of_lt (show eq + pi < 2 * (2 * (m + 4) + 8) by omega)]
      simpa only [hlc, ↓reduceIte] using hd4

private theorem tail_sym_match (m eq r : Nat) (heq : eq % 2 = 0)
    (hge : 16 ≤ r) (hlt : r < 2 * (2 * m + 8)) :
    let N := 2 * (2 * m + 8)
    let hn : 0 < N := by omega
    let t := (r - 16) / 4
    let rem := (r - 16) % 4
    let u := if rem = 0 then 2 * m + 10 - 2 * t
      else if rem = 1 then 4 * m + 14 - 2 * t
      else if rem = 2 then 2 * m + 3 - 2 * t
      else 4 * m + 15 - 2 * t
    let v : Fin N := ⟨if rem = 0 then 2 * m + 16 + 2 * t
      else if rem = 1 then 11 + 2 * t
      else if rem = 2 then 2 * m + 17 + 2 * t
      else 6 + 2 * t, by repeat (first | split | omega)⟩
    (r + (eq + u) % N + deltaOff r ((eq + u) % N) + (4 * m + 14)) % N =
      (eq + 4 + (parShift N hn 0 8 v).val) % N := by
  intro N hn t rem u v
  have hevN : N % 2 = 0 := by omega
  have hdrop : ∀ a d : Nat, (r + (eq + a) % N + d + (4 * m + 14)) % N =
      (r + eq + a + d + (4 * m + 14)) % N := fun a d => by rw [nat_mod_drop, Nat.add_assoc r eq a]
  rw [deltaOff_eq_step1 r _ (Or.inl (by omega))]
  unfold step1Off parShift
  simp only [show ¬ (r = 0 ∨ r = 1 ∨ r = 4) by omega,
    show ¬ (r = 2 ∨ r = 3 ∨ r = 6) by omega, hge, ↓reduceIte]
  if h0 : rem = 0 then
    have hc0 : (eq + (2 * m + 10 - 2 * t)) % N % 2 = 0 := by rw [nat_mod_even_mod2 _ N hevN]; omega
    have hv0 : (2 * m + 16 + 2 * t) % 2 = 0 := by omega
    dsimp only [u, v, rem] at h0 ⊢
    simp only [h0, hc0, hv0, ↓reduceIte]; rw [hdrop, nat_mod_add_right_cancel]
    rw [show r + eq + (2 * m + 10 - 2 * t) + 4 + (4 * m + 14) =
        (eq + 4 + (2 * m + 16 + 2 * t + 8)) + N by omega, Nat.add_mod_right]
  else if h1 : rem = 1 then
    have hc0 : (eq + (4 * m + 14 - 2 * t)) % N % 2 = 0 := by rw [nat_mod_even_mod2 _ N hevN]; omega
    have hv0 : (11 + 2 * t) % 2 ≠ 0 := by omega
    dsimp only [u, v, rem] at h0 h1 ⊢
    simp only [h1, show (1 : Nat) ≠ 0 by decide, show (1 : Nat) ≠ 2 by decide, hc0, hv0, ↓reduceIte]; rw [hdrop]
    rw [show r + eq + (4 * m + 14 - 2 * t) + 2 + (4 * m + 14) =
        (eq + 4 + (11 + 2 * t)) + N * 2 by omega, Nat.add_mul_mod_self_left]
  else if h2 : rem = 2 then
    have hc0 : (eq + (2 * m + 3 - 2 * t)) % N % 2 ≠ 0 := by rw [nat_mod_even_mod2 _ N hevN]; omega
    have hv0 : (2 * m + 17 + 2 * t) % 2 ≠ 0 := by omega
    dsimp only [u, v, rem] at h0 h1 h2 ⊢
    simp only [h2, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, hc0, hv0, ↓reduceIte]; rw [hdrop]
    rw [show r + eq + (2 * m + 3 - 2 * t) + 2 + (4 * m + 14) =
        (eq + 4 + (2 * m + 17 + 2 * t)) + N by omega, Nat.add_mod_right]
  else
    have hc0 : (eq + (4 * m + 15 - 2 * t)) % N % 2 ≠ 0 := by rw [nat_mod_even_mod2 _ N hevN]; omega
    have hv0 : (6 + 2 * t) % 2 = 0 := by omega
    dsimp only [u, v, rem] at h0 h1 h2 ⊢
    simp only [h0, h1, h2, hc0, hv0, ↓reduceIte]; rw [hdrop, nat_mod_add_right_cancel]
    rw [show r + eq + (4 * m + 15 - 2 * t) + 2 + (4 * m + 14) =
        (eq + 4 + (6 + 2 * t + 8)) + N * 2 by omega, Nat.add_mul_mod_self_left]

private theorem cap_sym_match (m eq r pi si di : Nat) (hsi : si < 16)
    (hiff : isLowC pi = isLowS si) (hlin : r + pi + di = si + if si % 2 = 0 then 14 else 6) :
    let N := 2 * (2 * m + 8)
    let hn : 0 < N := by omega
    let u := if isLowC pi then pi else 2 * m + pi
    let v : Fin N := ⟨if isLowS si then si else 2 * m + si, by split <;> omega⟩
    (r + (eq + u) % N + di + (4 * m + 14)) % N = (eq + 4 + (parShift N hn 0 8 v).val) % N := by
  intro N hn u v
  rw [nat_mod_drop]
  dsimp only [u, v, parShift]
  rw [hiff]
  cases hls : isLowS si
  · if hsp : si % 2 = 0 then
      simp only [hsp, Bool.false_eq_true, ↓reduceIte, show (2 * m + si) % 2 = 0 by omega] at hlin ⊢
      rw [nat_mod_add_right_cancel,
          show r + (eq + (2 * m + pi)) + di + (4 * m + 14) = (eq + 4 + (2 * m + si + 8)) + N by omega,
          Nat.add_mod_right]
    else
      simp only [hsp, Bool.false_eq_true, ↓reduceIte, show (2 * m + si) % 2 ≠ 0 by omega] at hlin ⊢
      rw [show r + (eq + (2 * m + pi)) + di + (4 * m + 14) = (eq + 4 + (2 * m + si)) + N by omega,
          Nat.add_mod_right]
  · if hsp : si % 2 = 0 then
      simp only [hsp, ↓reduceIte] at hlin ⊢
      rw [nat_mod_add_right_cancel,
          show r + (eq + pi) + di + (4 * m + 14) = (eq + 4 + (si + 8)) + N by omega,
          Nat.add_mod_right]
    else
      simp only [hsp, ↓reduceIte] at hlin ⊢
      rw [show r + (eq + pi) + di + (4 * m + 14) = (eq + 4 + si) + N by omega,
          Nat.add_mod_right]

private theorem transCol_isTransversal (cfg : CapSpec) (hchk : checkCap cfg = true) (m : Nat) :
    IsTransversal (2 * (2 * m + 8)) (square m) (transCol m cfg) := by
  have ⟨htop, hall⟩ := and_true_elim hchk
  have ⟨heq_le_b, heq_ev_b⟩ := and_true_elim htop
  have heq_le : cfg.eq ≤ 4 := Nat.le_of_ble_eq_true heq_le_b
  have heq_ev : cfg.eq % 2 = 0 := Nat.eq_of_beq_eq_true heq_ev_b
  have row : ∀ i < 16,
      tbl cfg.p i < 16 ∧ tbl cfg.pinv i < 16 ∧ tbl cfg.s i < 16 ∧ tbl cfg.sinv i < 16 ∧
      tbl cfg.pinv (tbl cfg.p i) = i ∧ tbl cfg.p (tbl cfg.pinv i) = i ∧
      tbl cfg.sinv (tbl cfg.s i) = i ∧ tbl cfg.s (tbl cfg.sinv i) = i ∧
      isLowC (tbl cfg.p i) = isLowS (tbl cfg.s i) ∧
      i + tbl cfg.p i + cfg.dOff i = tbl cfg.s i + (if tbl cfg.s i % 2 = 0 then 14 else 6) ∧
      deltaOff i ((cfg.eq + tbl cfg.p i) % 16) = cfg.dOff i ∧
      deltaOff i ((cfg.eq + if isLowC (tbl cfg.p i) then tbl cfg.p i else 2 + tbl cfg.p i) % 20) = cfg.dOff i ∧
      deltaOff i ((cfg.eq + if isLowC (tbl cfg.p i) then tbl cfg.p i else 4 + tbl cfg.p i) % 24) = cfg.dOff i ∧
      deltaOff i ((cfg.eq + if isLowC (tbl cfg.p i) then tbl cfg.p i else 6 + tbl cfg.p i) % 28) = cfg.dOff i ∧
      (if isLowC (tbl cfg.p i) then deltaOff i (cfg.eq + tbl cfg.p i) = cfg.dOff i
       else step1Off i (cfg.eq + tbl cfg.p i) = cfg.dOff i) := by
    intro i hi
    have ⟨h, h15⟩ := and_true_elim (allBelow_spec hall i hi)
    have ⟨h, h14⟩ := and_true_elim h; have ⟨h, h13⟩ := and_true_elim h
    have ⟨h, h12⟩ := and_true_elim h; have ⟨h, h11⟩ := and_true_elim h
    have ⟨h, h10⟩ := and_true_elim h; have ⟨h, h9⟩ := and_true_elim h
    have ⟨h, h8⟩ := and_true_elim h;  have ⟨h, h7⟩ := and_true_elim h
    have ⟨h, h6⟩ := and_true_elim h;  have ⟨h, h5⟩ := and_true_elim h
    have ⟨h, h4⟩ := and_true_elim h;  have ⟨h, h3⟩ := and_true_elim h
    have ⟨h1, h2⟩ := and_true_elim h
    exact ⟨blt_true_iff h1, blt_true_iff h2, blt_true_iff h3, blt_true_iff h4,
      Nat.eq_of_beq_eq_true h5, Nat.eq_of_beq_eq_true h6,
      Nat.eq_of_beq_eq_true h7, Nat.eq_of_beq_eq_true h8,
      beq_iff_eq.mp h9, Nat.eq_of_beq_eq_true h10,
      Nat.eq_of_beq_eq_true h11, Nat.eq_of_beq_eq_true h12,
      Nat.eq_of_beq_eq_true h13, Nat.eq_of_beq_eq_true h14,
      by cases hlc : isLowC (tbl cfg.p i) <;> simpa [hlc] using h15⟩
  have hp : ∀ i < 16, tbl cfg.p i < 16 := fun i hi => (row i hi).1
  have hpinv : ∀ j < 16, tbl cfg.pinv j < 16 := fun j hj => (row j hj).2.1
  have hs : ∀ i < 16, tbl cfg.s i < 16 := fun i hi => (row i hi).2.2.1
  have hsinv : ∀ j < 16, tbl cfg.sinv j < 16 := fun j hj => (row j hj).2.2.2.1
  have hn : 0 < 2 * (2 * m + 8) := by omega
  have hev : 2 * (2 * m + 8) % 2 = 0 := by omega
  have hcol_eq : transCol m cfg = fun r => addConstMod _ hn cfg.eq (colBase m cfg.p hp r) :=
    funext fun r => Fin.ext (by dsimp only [transCol, addConstMod, colBase]; split <;> rfl)
  have hsym_eq : (fun r => square m r (transCol m cfg r)) =
      fun r => addConstMod _ hn (cfg.eq + 4) (parShift _ hn 0 8 (symBase m cfg.s hs r)) :=
    funext fun r => Fin.ext <| by
      dsimp only [square, transCol, addConstMod, symBase]
      if hr : r.val < 16 then
        have t := row r.val hr
        simp only [hr, ↓reduceIte, ↓reduceDIte]
        rw [deltaOff_cap_eval cfg.eq (tbl cfg.p r.val) r.val (cfg.dOff r.val) heq_le t.1
              t.2.2.2.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.2.2.2.1
              t.2.2.2.2.2.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              t.2.2.2.2.2.2.2.2.2.2.2.2.2.2 m]
        exact cap_sym_match m cfg.eq r.val (tbl cfg.p r.val) (tbl cfg.s r.val) (cfg.dOff r.val)
          t.2.2.1 t.2.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.2.1
      else
        simp only [hr, ↓reduceIte, ↓reduceDIte]
        exact tail_sym_match m cfg.eq r.val heq_ev (Nat.le_of_not_lt hr) r.isLt
  exact ⟨by
    rw [hcol_eq]
    exact bijective_comp (addConstMod_bijective _ hn cfg.eq (by omega))
      (bijective_of_left_right_inv _ (colBaseInv m cfg.pinv hpinv)
        (colBase_left_inv m cfg.p cfg.pinv hp hpinv (fun i hi => (row i hi).2.2.2.2.1))
        (colBase_right_inv m cfg.p cfg.pinv hp hpinv (fun j hj => (row j hj).2.2.2.2.2.1))),
   by
    rw [hsym_eq]
    exact bijective_comp (addConstMod_bijective _ hn (cfg.eq + 4) (by omega))
      (bijective_comp (parShift_bijective _ hn hev 0 8 (by omega) (by decide))
        (bijective_of_left_right_inv _ (symBaseInv m cfg.sinv hsinv)
          (symBase_left_inv m cfg.s cfg.sinv hs hsinv (fun i hi => (row i hi).2.2.2.2.2.2.1))
          (symBase_right_inv m cfg.s cfg.sinv hs hsinv (fun j hj => (row j hj).2.2.2.2.2.2.2.1))))⟩

private def cap0 : CapSpec where
  eq     := 2
  p      := [10, 2, 6, 15, 14, 8, 11, 0, 3, 4, 5, 13, 7, 9, 12, 1]
  pinv   := [7, 15, 1, 8, 9, 10, 2, 12, 5, 13, 0, 6, 14, 11, 4, 3]
  s      := [0, 1, 5, 6, 8, 2, 13, 3, 7, 9, 11, 12, 15, 10, 14, 4]
  sinv   := [0, 1, 5, 7, 15, 2, 3, 8, 4, 9, 13, 10, 11, 6, 14, 12]
  dOff r := if r = 0 ∨ r = 1 ∨ r = 4 then 4 else if r = 2 ∨ r = 5 then 3 else 2

private def cap1 : CapSpec where
  eq     := 4
  p      := [2, 10, 13, 15, 8, 6, 1, 4, 14, 0, 7, 9, 12, 3, 5, 11]
  pinv   := [9, 6, 0, 13, 7, 14, 5, 10, 4, 11, 1, 15, 12, 2, 8, 3]
  s      := [1, 9, 11, 6, 2, 0, 3, 7, 10, 5, 13, 8, 12, 4, 15, 14]
  sinv   := [5, 0, 4, 6, 13, 9, 3, 7, 11, 1, 8, 2, 12, 10, 15, 14]
  dOff r := if r = 0 then 5 else if r = 1 ∨ r = 4 then 4 else if r = 5 then 3 else 2

private def cap2 : CapSpec where
  eq     := 0
  p      := [6, 10, 8, 15, 14, 0, 1, 12, 7, 3, 4, 11, 5, 13, 2, 9]
  pinv   := [5, 6, 14, 9, 10, 12, 0, 8, 2, 15, 1, 11, 7, 13, 4, 3]
  s      := [5, 9, 7, 6, 8, 1, 3, 15, 11, 0, 2, 10, 13, 14, 4, 12]
  sinv   := [9, 5, 10, 6, 14, 0, 3, 2, 4, 1, 11, 8, 15, 12, 13, 7]
  dOff r := if r = 0 then 5 else if r = 1 ∨ r = 4 then 4 else if r = 2 then 3 else 2

private theorem cap0_ok : checkCap cap0 = true := rfl
private theorem cap1_ok : checkCap cap1 = true := rfl
private theorem cap2_ok : checkCap cap2 = true := rfl

private def pairDiff (a b : CapSpec) (r : Nat) : Bool :=
  let x1 := tbl a.p r
  let x2 := tbl b.p r
  let c1 := a.eq + x1
  let c2 := b.eq + x2
  if isLowC x1 == isLowC x2 then
    (Nat.blt c1 c2 && Nat.blt (c2 - c1) 16) || (Nat.blt c2 c1 && Nat.blt (c1 - c2) 16)
  else if isLowC x1 then
    Nat.blt c1 c2 && Nat.blt (c2 - c1) 16
  else
    Nat.blt c2 c1 && Nat.blt (c1 - c2) 16

private def checkNoTriple : Bool :=
  allBelow 16 fun r => pairDiff cap0 cap1 r || pairDiff cap0 cap2 r

private theorem checkNoTriple_ok : checkNoTriple = true := rfl

private theorem pairDiff_ne_aux (m e1 e2 x1 x2 : Nat)
    (h : (if isLowC x1 == isLowC x2 then
            (Nat.blt (e1 + x1) (e2 + x2) && Nat.blt ((e2 + x2) - (e1 + x1)) 16) ||
            (Nat.blt (e2 + x2) (e1 + x1) && Nat.blt ((e1 + x1) - (e2 + x2)) 16)
          else if isLowC x1 then
            Nat.blt (e1 + x1) (e2 + x2) && Nat.blt ((e2 + x2) - (e1 + x1)) 16
          else
            Nat.blt (e2 + x2) (e1 + x1) && Nat.blt ((e1 + x1) - (e2 + x2)) 16) = true) :
    (e1 + if isLowC x1 then x1 else 2 * m + x1) % (2 * (2 * m + 8)) ≠
      (e2 + if isLowC x2 then x2 else 2 * m + x2) % (2 * (2 * m + 8)) := by
  cases h1 : isLowC x1 <;> cases h2 : isLowC x2 <;>
    simp only [h1, h2, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      show (true == false) = false from rfl, show (false == true) = false from rfl] at h ⊢
  · rcases Bool.or_eq_true_iff.mp h with p | p
    · have ⟨hl, hd⟩ := and_true_elim p; have := blt_true_iff hl; have := blt_true_iff hd
      exact nat_mod_ne_of_diff_lt (by omega) (by omega)
    · have ⟨hl, hd⟩ := and_true_elim p; have := blt_true_iff hl; have := blt_true_iff hd
      exact (nat_mod_ne_of_diff_lt (by omega) (by omega)).symm
  · have ⟨hl, hd⟩ := and_true_elim h; have := blt_true_iff hl; have := blt_true_iff hd
    exact (nat_mod_ne_of_diff_lt (by omega) (by omega)).symm
  · have ⟨hl, hd⟩ := and_true_elim h; have := blt_true_iff hl; have := blt_true_iff hd
    exact nat_mod_ne_of_diff_lt (by omega) (by omega)
  · rcases Bool.or_eq_true_iff.mp h with p | p
    · have ⟨hl, hd⟩ := and_true_elim p; have := blt_true_iff hl; have := blt_true_iff hd
      exact nat_mod_ne_of_diff_lt (by omega) (by omega)
    · have ⟨hl, hd⟩ := and_true_elim p; have := blt_true_iff hl; have := blt_true_iff hd
      exact (nat_mod_ne_of_diff_lt (by omega) (by omega)).symm

private theorem square_good (m : Nat) : GoodLatinSquare (2 * (2 * m + 8)) (square m) := by
  have hunp := unpinned_of_three_transversals
    (transCol m cap0) (transCol m cap1) (transCol m cap2)
    (transCol_isTransversal cap0 cap0_ok m)
    (transCol_isTransversal cap1 cap1_ok m)
    (transCol_isTransversal cap2 cap2_ok m)
    (fun r ⟨h01, h12⟩ => by
      if hr : r.val < 16 then
        rcases Bool.or_eq_true_iff.mp (allBelow_spec checkNoTriple_ok r.val hr) with h1 | h2
        · have hv := congrArg Fin.val h01
          simp only [transCol, hr, ↓reduceIte] at hv
          exact pairDiff_ne_aux m cap0.eq cap1.eq (tbl cap0.p r.val) (tbl cap1.p r.val) h1 hv
        · have hv := congrArg Fin.val (h01.trans h12)
          simp only [transCol, hr, ↓reduceIte] at hv
          exact pairDiff_ne_aux m cap0.eq cap2.eq (tbl cap0.p r.val) (tbl cap2.p r.val) h2 hv
      else
        have hv := congrArg Fin.val h01
        simp only [transCol, cap0, cap1, hr, ↓reduceIte] at hv
        exact nat_mod_ne_of_diff_lt (by omega) (by omega) hv)
  exact ⟨square_isLatin m, hunp.1, square_noDisjoint m, hunp.2⟩

theorem family_4k_ge16_exists : ∀ k : Nat, k ≥ 4 →
    ∃ L : Fin (4 * k) → Fin (4 * k) → Fin (4 * k),
      GoodLatinSquare (4 * k) L := by
  intro k hk
  have heq : 4 * k = 2 * (2 * (k - 4) + 8) := by omega
  rw [heq]
  exact ⟨square (k - 4), square_good (k - 4)⟩

end GW26
