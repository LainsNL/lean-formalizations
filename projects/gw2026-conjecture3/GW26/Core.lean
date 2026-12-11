module

public import GW26.Spec

@[expose] public section

namespace GW26

/-! ## 1. Bijections and `Fin` Transpositions / Updates -/

theorem bijective_of_left_right_inv {α β : Sort _} (f : α → β) (g : β → α)
    (hfg : ∀ x, g (f x) = x) (hgf : ∀ y, f (g y) = y) : Function.Bijective f :=
  ⟨fun x₁ x₂ h => by
    have h' := congrArg g h
    rwa [hfg x₁, hfg x₂] at h',
   fun y => ⟨g y, hgf y⟩⟩

def swapFin {n : Nat} (a b x : Fin n) : Fin n :=
  if x = a then b else if x = b then a else x

theorem swapFin_left {n : Nat} (a b : Fin n) : swapFin a b a = b := by
  simp [swapFin]

theorem swapFin_right {n : Nat} (a b : Fin n) : swapFin a b b = a := by
  simp only [swapFin]
  split
  · next h => exact h
  · rfl

theorem swapFin_self {n : Nat} (a x : Fin n) : swapFin a a x = x := by
  simp only [swapFin]
  split
  · next h => exact h.symm
  · rfl

theorem swapFin_involutive {n : Nat} (a b x : Fin n) :
    swapFin a b (swapFin a b x) = x := by
  simp only [swapFin]
  by_cases hxa : x = a
  · subst hxa
    by_cases hab : x = b <;> simp [hab]
  · by_cases hxb : x = b
    · subst hxb; simp [hxa]
    · simp [hxa, hxb]

theorem swapFin_bijective {n : Nat} (a b : Fin n) : Function.Bijective (swapFin a b) :=
  bijective_of_left_right_inv (swapFin a b) (swapFin a b)
    (swapFin_involutive a b) (swapFin_involutive a b)

def updateFin {α : Type _} {n : Nat} (f : Fin n → α) (k : Fin n) (v : α) (i : Fin n) : α :=
  if i = k then v else f i

theorem bijective_of_injective_fin : ∀ {n : Nat} {f : Fin n → Fin n},
    Function.Injective f → Function.Bijective f
  | 0, _, hf => ⟨hf, fun y => Fin.elim0 y⟩
  | n + 1, f, hf => by
    refine ⟨hf, fun y => ?_⟩
    let a := f (Fin.last n)
    let f' : Fin (n + 1) → Fin (n + 1) := fun x => swapFin a (Fin.last n) (f x)
    have hf'_inj : Function.Injective f' := (swapFin_bijective a (Fin.last n)).1.comp hf
    have hf'_last : f' (Fin.last n) = Fin.last n := swapFin_left a (Fin.last n)
    have hlt : ∀ i : Fin n, (f' i.castSucc).val < n := by
      intro i
      have hne : f' i.castSucc ≠ Fin.last n := by
        intro h
        have hi := hf'_inj (h.trans hf'_last.symm)
        exact Nat.ne_of_lt i.isLt (congrArg Fin.val hi)
      have hval_ne : (f' i.castSucc).val ≠ n := fun hv => hne (Fin.ext hv)
      omega
    let g : Fin n → Fin n := fun i => ⟨(f' i.castSucc).val, hlt i⟩
    have hg_inj : Function.Injective g := by
      intro i₁ i₂ h
      have hval := congrArg Fin.val h
      have hcast : i₁.castSucc = i₂.castSucc := hf'_inj (Fin.ext hval)
      have hcval := congrArg Fin.val hcast
      exact Fin.ext hcval
    have hg_surj := (bijective_of_injective_fin hg_inj).2
    let y' := swapFin a (Fin.last n) y
    by_cases hy' : y'.val < n
    · obtain ⟨x, hx⟩ := hg_surj ⟨y'.val, hy'⟩
      refine ⟨x.castSucc, ?_⟩
      have hval := congrArg Fin.val hx
      have hfx : f' x.castSucc = y' := Fin.ext hval
      have hres := congrArg (swapFin a (Fin.last n)) hfx
      simpa [f', y', swapFin_involutive] using hres
    · refine ⟨Fin.last n, ?_⟩
      have hy'_last : y' = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
      have hres := congrArg (swapFin a (Fin.last n)) hy'_last
      simpa [y', a, swapFin_involutive, swapFin_right] using hres.symm

/-! ## 2. Finite Integer Sums (`finSum`) -/

def finSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => finSum (fun i => f i.castSucc) + f (Fin.last _)

@[simp]
theorem finSum_zero (f : Fin 0 → Int) : finSum f = 0 := rfl

theorem finSum_succ {n : Nat} (f : Fin (n + 1) → Int) :
    finSum f = finSum (fun i : Fin n => f i.castSucc) + f (Fin.last n) := rfl

theorem finSum_congr : ∀ {n : Nat} {f g : Fin n → Int},
    (∀ i, f i = g i) → finSum f = finSum g
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h => by
    simp only [finSum_succ, h (Fin.last _)]
    rw [finSum_congr (fun i => h i.castSucc)]

theorem finSum_add : ∀ {n : Nat} (f g : Fin n → Int),
    finSum (fun i => f i + g i) = finSum f + finSum g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    simp only [finSum_succ]
    rw [finSum_add (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem finSum_sub : ∀ {n : Nat} (f g : Fin n → Int),
    finSum (fun i => f i - g i) = finSum f - finSum g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    simp only [finSum_succ]
    rw [finSum_sub (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem finSum_const : ∀ (n : Nat) (c : Int),
    finSum (fun _ : Fin n => c) = (n : Int) * c
  | 0, c => by simp
  | n + 1, c => by
    simp only [finSum_succ, finSum_const n c, Int.natCast_add]
    rw [Int.add_mul, show ((1 : Nat) : Int) = 1 from rfl, Int.one_mul]

theorem finSum_le_finSum : ∀ {n : Nat} {f g : Fin n → Int},
    (∀ i, f i ≤ g i) → finSum f ≤ finSum g
  | 0, _, _, _ => Int.le_refl 0
  | _ + 1, _, _, h =>
    Int.add_le_add (finSum_le_finSum (fun i => h i.castSucc)) (h (Fin.last _))

theorem finSum_update : ∀ {n : Nat} (f : Fin n → Int) (k : Fin n) (v : Int),
    finSum (updateFin f k v) = finSum f - f k + v
  | 0, _, k, _ => Fin.elim0 k
  | n + 1, f, k, v => by
    simp only [finSum_succ]
    by_cases hk : k = Fin.last n
    · subst hk
      have hcast : ∀ i : Fin n, updateFin f (Fin.last n) v i.castSucc = f i.castSucc := by
        intro i
        have hne : i.castSucc ≠ Fin.last n := fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h)
        simp [updateFin, hne]
      rw [finSum_congr hcast]
      simp only [updateFin, ↓reduceIte]
      omega
    · have hklt : k.val < n := by
        have hne : k.val ≠ n := fun hv => hk (Fin.ext hv)
        omega
      let k' : Fin n := ⟨k.val, hklt⟩
      have hcast : ∀ i : Fin n, updateFin f k v i.castSucc = updateFin (fun j => f j.castSucc) k' v i := by
        intro i
        simp only [updateFin]
        by_cases hik : i = k'
        · subst hik
          have heq : k'.castSucc = k := Fin.ext rfl
          simp [heq]
        · have hne : i.castSucc ≠ k := by
            intro h
            have hv := congrArg Fin.val h
            exact hik (Fin.ext hv)
          simp [hne, hik]
      have hlast_ne : Fin.last n ≠ k := Ne.symm hk
      rw [finSum_congr hcast, finSum_update (fun j => f j.castSucc) k' v]
      have hfk : f k'.castSucc = f k := congrArg f (Fin.ext rfl)
      simp only [updateFin, hlast_ne, ↓reduceIte, hfk]
      omega

theorem finSum_swap {n : Nat} (f : Fin n → Int) (a b : Fin n) :
    finSum (fun i => f (swapFin a b i)) = finSum f := by
  by_cases hab : a = b
  · subst hab
    exact finSum_congr (fun i => by rw [swapFin_self])
  · have hEq : ∀ i : Fin n, f (swapFin a b i) = updateFin (updateFin f a (f b)) b (f a) i := by
      intro i
      simp only [swapFin, updateFin]
      by_cases hia : i = a
      · subst hia; simp [hab]
      · by_cases hib : i = b
        · subst hib; simp [hia]
        · simp [hia, hib]
    rw [finSum_congr hEq, finSum_update, finSum_update]
    have hba : b ≠ a := Ne.symm hab
    simp only [updateFin, hba, ↓reduceIte]
    omega

theorem finSum_perm : ∀ {n : Nat} (f : Fin n → Int) {σ : Fin n → Fin n},
    Function.Bijective σ → finSum (fun i => f (σ i)) = finSum f
  | 0, _, _, _ => rfl
  | n + 1, f, σ, hσ => by
    let a := σ (Fin.last n)
    let f₁ : Fin (n + 1) → Int := fun i => f (swapFin a (Fin.last n) i)
    let σ' : Fin (n + 1) → Fin (n + 1) := fun i => swapFin a (Fin.last n) (σ i)
    have hstep : ∀ i, f (σ i) = f₁ (σ' i) := fun i => by simp [f₁, σ', swapFin_involutive]
    have hσ'_inj : Function.Injective σ' := (swapFin_bijective a (Fin.last n)).1.comp hσ.1
    have hσ'_last : σ' (Fin.last n) = Fin.last n := swapFin_left a (Fin.last n)
    have hlt : ∀ i : Fin n, (σ' i.castSucc).val < n := by
      intro i
      have hne : σ' i.castSucc ≠ Fin.last n := by
        intro h
        exact Nat.ne_of_lt i.isLt (congrArg Fin.val (hσ'_inj (h.trans hσ'_last.symm)))
      have hval_ne : (σ' i.castSucc).val ≠ n := fun hv => hne (Fin.ext hv)
      omega
    let τ : Fin n → Fin n := fun i => ⟨(σ' i.castSucc).val, hlt i⟩
    have hτ_bij : Function.Bijective τ := by
      apply bijective_of_injective_fin
      intro i₁ i₂ h
      have hv := congrArg Fin.val h
      have hcast : i₁.castSucc = i₂.castSucc := hσ'_inj (Fin.ext hv)
      have hcv := congrArg Fin.val hcast
      exact Fin.ext hcv
    rw [finSum_congr hstep, finSum_succ, hσ'_last]
    have hcast : ∀ i : Fin n, f₁ (σ' i.castSucc) = f₁ (τ i).castSucc :=
      fun i => congrArg f₁ (Fin.ext rfl)
    rw [finSum_congr hcast, finSum_perm (fun j : Fin n => f₁ j.castSucc) hτ_bij, ← finSum_succ]
    exact finSum_swap f a (Fin.last n)

theorem two_mul_finSum_id : ∀ n : Nat,
    2 * finSum (fun i : Fin n => (i.val : Int)) = (n : Int) * ((n : Int) - 1)
  | 0 => rfl
  | n + 1 => by
    rw [finSum_succ, Int.mul_add]
    have ih := two_mul_finSum_id n
    have hcast : finSum (fun i : Fin n => (i.castSucc.val : Int)) =
        finSum (fun i : Fin n => (i.val : Int)) := rfl
    rw [hcast, ih]
    simp only [Fin.val_last, Int.natCast_add]
    have h1 : (n : Int) * ((n : Int) - 1) = (n : Int) * (n : Int) - (n : Int) := by
      rw [Int.mul_sub, Int.mul_one]
    have h2 : ((n : Int) + (1 : Nat)) * ((n : Int) + (1 : Nat) - 1) = (n : Int) * (n : Int) + (n : Int) := by
      rw [show (1 : Nat) = (1 : Int) from rfl, Int.add_sub_cancel, Int.add_mul, Int.one_mul]
    omega

theorem finSum_id_even (m : Nat) :
    finSum (fun i : Fin (2 * m) => (i.val : Int)) = (m : Int) * (2 * (m : Int) - 1) := by
  have h := two_mul_finSum_id (2 * m)
  rw [Int.natCast_mul] at h
  change 2 * finSum (fun i : Fin (2 * m) => (i.val : Int)) = (2 * (m : Int)) * (2 * (m : Int) - 1) at h
  rw [Int.mul_assoc] at h
  omega

theorem finSum_mod_congr : ∀ {n : Nat} (f g : Fin n → Int) (m : Int),
    (∀ i, f i % m = g i % m) → finSum f % m = finSum g % m
  | 0, _, _, _, _ => rfl
  | n + 1, f, g, m, h => by
    simp only [finSum_succ]
    rw [Int.add_emod, Int.add_emod (finSum (fun i : Fin n => g i.castSucc))]
    rw [finSum_mod_congr (fun i => f i.castSucc) (fun i => g i.castSucc) m (fun i => h i.castSucc)]
    rw [h (Fin.last n)]

theorem finSum_le_sub_two {n : Nat} {f g : Fin n → Int} {i₁ i₂ : Fin n} {d₁ d₂ : Int}
    (hne : i₁ ≠ i₂) (hle : ∀ i, f i ≤ g i)
    (h1 : f i₁ ≤ g i₁ - d₁) (h2 : f i₂ ≤ g i₂ - d₂) :
    finSum f ≤ finSum g - d₁ - d₂ := by
  let g' := updateFin (updateFin g i₁ (g i₁ - d₁)) i₂ (g i₂ - d₂)
  have hsum : finSum f ≤ finSum g' := finSum_le_finSum fun i => by
    simp only [g', updateFin]
    by_cases hi2 : i = i₂
    · subst hi2; simpa using h2
    · by_cases hi1 : i = i₁
      · subst hi1; simpa [hi2] using h1
      · simpa [hi1, hi2] using hle i
  have hu : finSum g' = finSum g - d₁ - d₂ := by
    simp only [g', finSum_update]
    have h21 : i₂ ≠ i₁ := Ne.symm hne
    simp only [updateFin, h21, ↓reduceIte]
    omega
  omega

theorem finSum_split : ∀ {n₁ n₂ : Nat} (f : Fin (n₁ + n₂) → Int),
    finSum f =
      finSum (fun i : Fin n₁ => f ⟨i.val, by omega⟩) +
      finSum (fun j : Fin n₂ => f ⟨n₁ + j.val, by omega⟩)
  | _, 0, _ => (Int.add_zero _).symm
  | n₁, n₂ + 1, f => by
    have ih := finSum_split (n₁ := n₁) (n₂ := n₂) (fun i : Fin (n₁ + n₂) => f ⟨i.val, by omega⟩)
    change finSum (fun i : Fin (n₁ + n₂) => f ⟨i.val, by omega⟩) + f ⟨n₁ + n₂, by omega⟩ =
      finSum (fun i : Fin n₁ => f ⟨i.val, by omega⟩) +
      (finSum (fun j : Fin n₂ => f ⟨n₁ + j.val, by omega⟩) + f ⟨n₁ + n₂, by omega⟩)
    rw [ih, Int.add_assoc]

/-! ## 3. Modular Addition, Row Swaps, and Residue Helpers -/

def addMod (n : Nat) (r c : Fin n) : Fin n :=
  ⟨(r.val + c.val) % n, Nat.mod_lt _ r.pos⟩

private theorem nat_add_mod_cancel_left {n a b c : Nat}
    (ha : a < n) (hb : b < n) (hc : c < n) (h : (a + b) % n = (a + c) % n) : b = c := by
  have hred : ∀ x < n, (a + x) % n = if a + x < n then a + x else a + x - n := by
    intro x hx
    split
    · next hlt => exact Nat.mod_eq_of_lt hlt
    · next hge => rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hred b hb, hred c hc] at h
  split at h <;> split at h <;> omega

theorem isLatin_addMod (n : Nat) : IsLatin n (addMod n) := by
  constructor
  · intro r
    apply bijective_of_injective_fin
    intro c₁ c₂ h
    simp only [addMod, Fin.mk.injEq] at h
    exact Fin.ext (nat_add_mod_cancel_left r.isLt c₁.isLt c₂.isLt h)
  · intro c
    apply bijective_of_injective_fin
    intro r₁ r₂ h
    simp only [addMod, Fin.mk.injEq] at h
    rw [Nat.add_comm r₁.val c.val, Nat.add_comm r₂.val c.val] at h
    exact Fin.ext (nat_add_mod_cancel_left c.isLt r₁.isLt r₂.isLt h)

def swapRows {n : Nat} (L : Fin n → Fin n → Fin n) (r₁ r₂ : Fin n)
    (P : Fin n → Bool) (r c : Fin n) : Fin n :=
  if P c then
    if r = r₁ then L r₂ c
    else if r = r₂ then L r₁ c
    else L r c
  else L r c

theorem isLatin_swapRows {n : Nat} {L : Fin n → Fin n → Fin n}
    (hL : IsLatin n L) {r₁ r₂ : Fin n} (hne : r₁ ≠ r₂)
    (P : Fin n → Bool) (φ : Fin n → Fin n)
    (hφ_bij : Function.Bijective φ)
    (hφ_P : ∀ c, P (φ c) = P c)
    (hφ_eq : ∀ c, P c = true → L r₁ (φ c) = L r₂ c) :
    IsLatin n (swapRows L r₁ r₂ P) := by
  let ψ : Fin n → Fin n := fun c => if P c then φ c else c
  have hψ_P : ∀ c, P (ψ c) = P c := by
    intro c
    simp only [ψ]
    cases hPc : P c <;> simp [hφ_P, hPc]
  have hψ_inj : Function.Injective ψ := by
    intro c₁ c₂ h
    have hp : P c₁ = P c₂ := by rw [← hψ_P c₁, ← hψ_P c₂, h]
    simp only [ψ] at h
    cases hPc : P c₁
    · simp [hPc, ← hp] at h; exact h
    · simp [hPc, ← hp] at h; exact hφ_bij.1 h
  have hψ_surj : Function.Surjective ψ := (bijective_of_injective_fin hψ_inj).2
  constructor
  · intro r
    apply bijective_of_injective_fin
    by_cases hr₁ : r = r₁
    · subst hr₁
      have hrow : ∀ c, swapRows L r r₂ P r c = L r (ψ c) := by
        intro c
        simp only [swapRows, ψ]
        cases hPc : P c
        · simp
        · simp [hφ_eq c hPc]
      intro c₁ c₂ h
      dsimp only at h
      rw [hrow c₁, hrow c₂] at h
      exact hψ_inj ((hL.1 r).1 h)
    · by_cases hr₂ : r = r₂
      · subst hr₂
        have hrow : ∀ c, swapRows L r₁ r P r (ψ c) = L r c := by
          intro c
          simp only [swapRows, ψ]
          cases hPc : P c
          · simp [hPc]
          · simp [hPc, hφ_P c, Ne.symm hne, hφ_eq c hPc]
        intro x₁ x₂ h
        dsimp only at h
        obtain ⟨c₁, rfl⟩ := hψ_surj x₁
        obtain ⟨c₂, rfl⟩ := hψ_surj x₂
        rw [hrow c₁, hrow c₂] at h
        rw [(hL.1 r).1 h]
      · intro c₁ c₂ h
        have h' : L r c₁ = L r c₂ := by simpa [swapRows, hr₁, hr₂] using h
        exact (hL.1 r).1 h'
  · intro c
    apply bijective_of_injective_fin
    cases hPc : P c
    · intro x₁ x₂ h
      have h' : L x₁ c = L x₂ c := by simpa [swapRows, hPc] using h
      exact (hL.2 c).1 h'
    · intro x₁ x₂ h
      dsimp only at h
      have hcol : ∀ r, swapRows L r₁ r₂ P r c = L (swapFin r₁ r₂ r) c := by
        intro r
        by_cases h1 : r = r₁
        · subst h1; simp [swapRows, swapFin, hPc]
        · by_cases h2 : r = r₂
          · subst h2; simp [swapRows, swapFin, hPc, h1]
          · simp [swapRows, swapFin, hPc, h1, h2]
      rw [hcol x₁, hcol x₂] at h
      exact (swapFin_bijective r₁ r₂).1 ((hL.2 c).1 h)

private theorem int_sub_mod_eq {n a b r : Int}
    (h : (r + a) % n = (r + b) % n) : a % n = b % n := by
  have ha : ((r + a) % n - r) % n = a % n := by
    rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]; congr 1; omega
  have hb : ((r + b) % n - r) % n = b % n := by
    rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]; congr 1; omega
  rw [← ha, ← hb, h]

theorem isLatin_of_delta {n : Nat} {L : Fin n → Fin n → Fin n} (Δ : Fin n → Fin n → Int)
    (hΔ : ∀ r c, ((L r c).val : Int) % (n : Int) = ((r.val : Int) + (c.val : Int) + Δ r c) % (n : Int))
    (hrow : ∀ r c₁ c₂,
      ((c₁.val : Int) + Δ r c₁) % (n : Int) = ((c₂.val : Int) + Δ r c₂) % (n : Int) → c₁ = c₂)
    (hcol : ∀ c r₁ r₂,
      ((r₁.val : Int) + Δ r₁ c) % (n : Int) = ((r₂.val : Int) + Δ r₂ c) % (n : Int) → r₁ = r₂) :
    IsLatin n L := by
  constructor
  · intro r
    apply bijective_of_injective_fin
    intro c₁ c₂ h
    dsimp only at h
    apply hrow r
    have hm : ((r.val : Int) + ((c₁.val : Int) + Δ r c₁)) % (n : Int) =
        ((r.val : Int) + ((c₂.val : Int) + Δ r c₂)) % (n : Int) := by
      rw [← Int.add_assoc, ← Int.add_assoc, ← hΔ r c₁, ← hΔ r c₂, h]
    exact int_sub_mod_eq hm
  · intro c
    apply bijective_of_injective_fin
    intro r₁ r₂ h
    dsimp only at h
    apply hcol c
    have hm : ((c.val : Int) + ((r₁.val : Int) + Δ r₁ c)) % (n : Int) =
        ((c.val : Int) + ((r₂.val : Int) + Δ r₂ c)) % (n : Int) := by
      have h' : ((r₁.val : Int) + (c.val : Int) + Δ r₁ c) % (n : Int) =
          ((r₂.val : Int) + (c.val : Int) + Δ r₂ c) % (n : Int) := by
        rw [← hΔ r₁ c, ← hΔ r₂ c, h]
      rwa [show (c.val : Int) + ((r₁.val : Int) + Δ r₁ c) = (r₁.val : Int) + (c.val : Int) + Δ r₁ c by omega,
           show (c.val : Int) + ((r₂.val : Int) + Δ r₂ c) = (r₂.val : Int) + (c.val : Int) + Δ r₂ c by omega]
    exact int_sub_mod_eq hm

theorem residue_eq_cases {n x y : Int} (hn : n > 0)
    (h1 : x - y < 2 * n) (h2 : y - x < 2 * n) (hmod : x % n = y % n) :
    x = y ∨ x = y + n ∨ y = x + n := by
  have hd : (x - y) % n = 0 := by
    rw [Int.sub_emod, hmod, Int.sub_self, Int.zero_emod]
  have hq : x - y = n * ((x - y) / n) := by
    have := Int.mul_ediv_add_emod (x - y) n
    omega
  let q := (x - y) / n
  change x - y = n * q at hq
  have hlt : q < 2 := by
    by_cases hq2 : q < 2
    · exact hq2
    · have hmul : n * 2 ≤ n * q := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
  have hgt : q > -2 := by
    by_cases hq2 : q > -2
    · exact hq2
    · have hmul : n * q ≤ n * (-2) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
  have : q = -1 ∨ q = 0 ∨ q = 1 := by omega
  rcases this with h | h | h <;> rw [h] at hq <;> omega

/-! ## 4. Parity Delta-Lemma and 3-Peak Pigeonhole -/

theorem delta_sum_mod_even {m : Nat} (hm : m ≥ 1)
    (L : Fin (2 * m) → Fin (2 * m) → Fin (2 * m))
    (Δ : Fin (2 * m) → Fin (2 * m) → Int)
    (hΔ : ∀ r c, ((L r c).val : Int) % (2 * (m : Int)) =
      ((r.val : Int) + (c.val : Int) + Δ r c) % (2 * (m : Int)))
    (T : Fin (2 * m) → Fin (2 * m)) (hT : IsTransversal (2 * m) L T) :
    finSum (fun r => Δ r (T r)) % (2 * (m : Int)) = (m : Int) := by
  let M : Int := 2 * (m : Int)
  let S : Int := finSum (fun i : Fin (2 * m) => (i.val : Int))
  have hS : S = (m : Int) * (M - 1) := finSum_id_even m
  have h1 : finSum (fun r => ((L r (T r)).val : Int)) % M =
      finSum (fun r => (r.val : Int) + ((T r).val : Int) + Δ r (T r)) % M :=
    finSum_mod_congr _ _ M (fun r => hΔ r (T r))
  have hLsum : finSum (fun r => ((L r (T r)).val : Int)) = S :=
    finSum_perm (fun i : Fin (2 * m) => (i.val : Int)) hT.2
  have hTsum : finSum (fun r => ((T r).val : Int)) = S :=
    finSum_perm (fun i : Fin (2 * m) => (i.val : Int)) hT.1
  rw [hLsum, finSum_add, finSum_add, hTsum] at h1
  have hD : finSum (fun r => Δ r (T r)) % M = (-S) % M := by
    have h1' : ((S + S) + finSum (fun r => Δ r (T r))) % M = ((S + S) + (-S)) % M := by
      have hs1 : S + S + -S = S := by omega
      rw [hs1]
      exact h1.symm
    exact int_sub_mod_eq h1' 
  rw [hD, hS]
  have hid : -((m : Int) * (M - 1)) = (m : Int) + M * (-(m : Int)) := by
    rw [Int.mul_sub, Int.mul_one, Int.mul_neg]
    have : (m : Int) * M = M * (m : Int) := Int.mul_comm _ _
    omega
  rw [hid, Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem no_disjoint_of_three_peaks {m : Nat} (hm : m ≥ 1)
    (L : Fin (2 * m) → Fin (2 * m) → Fin (2 * m))
    (Δ : Fin (2 * m) → Fin (2 * m) → Int)
    (hΔ : ∀ r c, ((L r c).val : Int) % (2 * (m : Int)) =
      ((r.val : Int) + (c.val : Int) + Δ r c) % (2 * (m : Int)))
    (r₀ r₁ r₂ c₀ c₁ c₂ : Fin (2 * m))
    (hr01 : r₀ ≠ r₁) (hr02 : r₀ ≠ r₂) (hr12 : r₁ ≠ r₂)
    (lo hi : Fin (2 * m) → Int) (d₀ d₁ d₂ : Int)
    (hbounds : ∀ r c, lo r ≤ Δ r c ∧ Δ r c ≤ hi r)
    (hp0 : ∀ c, c ≠ c₀ → Δ r₀ c ≤ hi r₀ - d₀)
    (hp1 : ∀ c, c ≠ c₁ → Δ r₁ c ≤ hi r₁ - d₁)
    (hp2 : ∀ c, c ≠ c₂ → Δ r₂ c ≤ hi r₂ - d₂)
    (hlo : finSum lo > -(m : Int))
    (hhi : finSum hi < 3 * (m : Int))
    (h01 : finSum hi - d₀ - d₁ < (m : Int))
    (h02 : finSum hi - d₀ - d₂ < (m : Int))
    (h12 : finSum hi - d₁ - d₂ < (m : Int)) :
    HasNoDisjointTransversals (2 * m) L := by
  have hits_two : ∀ T, IsTransversal (2 * m) L T →
      (T r₀ = c₀ ∧ T r₁ = c₁) ∨ (T r₀ = c₀ ∧ T r₂ = c₂) ∨ (T r₁ = c₁ ∧ T r₂ = c₂) := by
    intro T hT
    let sumD := finSum (fun r => Δ r (T r))
    have hmod : sumD % (2 * (m : Int)) = (m : Int) := delta_sum_mod_even hm L Δ hΔ T hT
    have hlow : finSum lo ≤ sumD := finSum_le_finSum (fun r => (hbounds r (T r)).1)
    have hup : sumD ≤ finSum hi := finSum_le_finSum (fun r => (hbounds r (T r)).2)
    have heq : sumD = (m : Int) := by
      have hcas := residue_eq_cases (n := 2 * (m : Int)) (x := sumD) (y := (m : Int))
        (by omega) (by omega) (by omega)
        (by rw [hmod, Int.emod_eq_of_lt (by omega) (by omega)])
      omega
    by_cases e0 : T r₀ = c₀
    · by_cases e1 : T r₁ = c₁
      · exact Or.inl ⟨e0, e1⟩
      · by_cases e2 : T r₂ = c₂
        · exact Or.inr (Or.inl ⟨e0, e2⟩)
        · have hle := finSum_le_sub_two hr12 (fun r => (hbounds r (T r)).2) (hp1 _ e1) (hp2 _ e2)
          omega
    · by_cases e1 : T r₁ = c₁
      · by_cases e2 : T r₂ = c₂
        · exact Or.inr (Or.inr ⟨e1, e2⟩)
        · have hle := finSum_le_sub_two hr02 (fun r => (hbounds r (T r)).2) (hp0 _ e0) (hp2 _ e2)
          omega
      · have hle := finSum_le_sub_two hr01 (fun r => (hbounds r (T r)).2) (hp0 _ e0) (hp1 _ e1)
        omega
  intro T₁ T₂ hT₁ hT₂
  rcases hits_two T₁ hT₁ with ⟨a0, a1⟩ | ⟨a0, a2⟩ | ⟨a1, a2⟩ <;>
  rcases hits_two T₂ hT₂ with ⟨b0, b1⟩ | ⟨b0, b2⟩ | ⟨b1, b2⟩
  · exact ⟨r₀, a0.trans b0.symm⟩
  · exact ⟨r₀, a0.trans b0.symm⟩
  · exact ⟨r₁, a1.trans b1.symm⟩
  · exact ⟨r₀, a0.trans b0.symm⟩
  · exact ⟨r₀, a0.trans b0.symm⟩
  · exact ⟨r₂, a2.trans b2.symm⟩
  · exact ⟨r₁, a1.trans b1.symm⟩
  · exact ⟨r₂, a2.trans b2.symm⟩
  · exact ⟨r₁, a1.trans b1.symm⟩

/-! ## 5. Unpinned Entry Certificates -/

theorem unpinned_of_three_transversals {n : Nat} {L : Fin n → Fin n → Fin n}
    (T₀ T₁ T₂ : Fin n → Fin n)
    (h₀ : IsTransversal n L T₀) (h₁ : IsTransversal n L T₁) (h₂ : IsTransversal n L T₂)
    (hdisj : ∀ r : Fin n, ¬ (T₀ r = T₁ r ∧ T₁ r = T₂ r)) :
    (∃ T : Fin n → Fin n, IsTransversal n L T) ∧ HasNoPinnedEntry n L := by
  refine ⟨⟨T₀, h₀⟩, fun r c ⟨_, hall⟩ => ?_⟩
  have e0 := hall T₀ h₀
  have e1 := hall T₁ h₁
  have e2 := hall T₂ h₂
  exact hdisj r ⟨e0.trans e1.symm, e1.trans e2.symm⟩

theorem unpinned_of_four_transversals {n : Nat} {L : Fin n → Fin n → Fin n}
    (T₀ T₁ T₂ T₃ : Fin n → Fin n)
    (h₀ : IsTransversal n L T₀) (h₁ : IsTransversal n L T₁)
    (h₂ : IsTransversal n L T₂) (h₃ : IsTransversal n L T₃)
    (hdisj : ∀ r : Fin n, ¬ (T₀ r = T₁ r ∧ T₁ r = T₂ r ∧ T₂ r = T₃ r)) :
    (∃ T : Fin n → Fin n, IsTransversal n L T) ∧ HasNoPinnedEntry n L := by
  refine ⟨⟨T₀, h₀⟩, fun r c ⟨_, hall⟩ => ?_⟩
  exact hdisj r ⟨(hall T₀ h₀).trans (hall T₁ h₁).symm,
                 (hall T₁ h₁).trans (hall T₂ h₂).symm,
                 (hall T₂ h₂).trans (hall T₃ h₃).symm⟩

end GW26
