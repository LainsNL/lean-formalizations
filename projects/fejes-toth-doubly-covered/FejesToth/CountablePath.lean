module

public import FejesToth.CountableReference
public import FejesToth.Coarse

@[expose] public section

namespace FejesToth

open scoped ENNReal

/-! ### 1. `setIntrinsicDist` API -/

theorem setIntrinsicDist_twice_eq_intrinsicDist (p : ℕ → Plane) (A B : Plane) :
    setIntrinsicDist (twiceRegion p) A B = intrinsicDist p A B :=
  rfl

theorem setIntrinsicDist_self {Z : Set Plane} {A : Plane} (hA : A ∈ Z) :
    setIntrinsicDist Z A A = 0 := by
  refine le_antisymm ?_ bot_le
  refine iInf_le_of_le (Path.refl A) (iInf_le_of_le (fun _ => hA) ?_)
  rw [show (fun t : unitInterval => Path.refl A t) = fun _ => A from rfl]
  simp [eVariationOn]

private theorem path_symm_eVariationOn_le {A B : Plane} (γ : Path A B) :
    eVariationOn (fun t : unitInterval => γ.symm t) Set.univ ≤
      eVariationOn (fun t : unitInterval => γ t) Set.univ := by
  refine iSup_le fun ⟨n, u, hu, _⟩ => ?_
  let v : ℕ → unitInterval := fun k => unitInterval.symm (u (n - k))
  have hv_mono : Monotone v := by
    intro a b hab
    have hsub : n - b ≤ n - a := Nat.sub_le_sub_left hab n
    have hule : (u (n - b) : ℝ) ≤ (u (n - a) : ℝ) := hu hsub
    show 1 - (u (n - a) : ℝ) ≤ 1 - (u (n - b) : ℝ)
    linarith
  calc ∑ i ∈ Finset.range n, edist (γ.symm (u (i + 1))) (γ.symm (u i))
      = ∑ i ∈ Finset.range n, edist (γ (unitInterval.symm (u i))) (γ (unitInterval.symm (u (i + 1)))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Path.symm_apply, Path.symm_apply, edist_comm]
          rfl
    _ = ∑ j ∈ Finset.range n,
          edist (γ (unitInterval.symm (u (n - 1 - j))))
            (γ (unitInterval.symm (u (n - 1 - j + 1)))) := by
          rw [← Finset.sum_range_reflect]
    _ = ∑ j ∈ Finset.range n, edist (γ (v (j + 1))) (γ (v j)) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjn : j < n := Finset.mem_range.mp hj
          have h1 : n - 1 - j = n - (j + 1) := by omega
          have h2 : n - (j + 1) + 1 = n - j := by omega
          simp only [v, h1, h2]
    _ ≤ eVariationOn (fun t : unitInterval => γ t) Set.univ :=
          le_iSup_of_le ⟨n, ⟨v, hv_mono, fun _ => Set.mem_univ _⟩⟩ le_rfl

private theorem setIntrinsicDist_symm_le (Z : Set Plane) (A B : Plane) :
    setIntrinsicDist Z B A ≤ setIntrinsicDist Z A B := by
  refine le_iInf fun γ => le_iInf fun hγ => ?_
  have hsymm : ∀ t : unitInterval, γ.symm t ∈ Z := fun t => by
    rw [Path.symm_apply]; exact hγ _
  exact (iInf_le_of_le γ.symm (iInf_le_of_le hsymm le_rfl)).trans (path_symm_eVariationOn_le γ)

theorem setIntrinsicDist_symm (Z : Set Plane) (A B : Plane) :
    setIntrinsicDist Z A B = setIntrinsicDist Z B A :=
  le_antisymm (setIntrinsicDist_symm_le Z B A) (setIntrinsicDist_symm_le Z A B)

private theorem path_trans_in_set {Z : Set Plane} {A B C : Plane}
    {γ₁ : Path A B} {γ₂ : Path B C}
    (hγ₁ : ∀ t : unitInterval, γ₁ t ∈ Z)
    (hγ₂ : ∀ t : unitInterval, γ₂ t ∈ Z) :
    ∀ t : unitInterval, (γ₁.trans γ₂) t ∈ Z := by
  intro t
  rw [Path.trans_apply]
  split_ifs
  · exact hγ₁ _
  · exact hγ₂ _

theorem setIntrinsicDist_triangle (Z : Set Plane) (A B C : Plane) :
    setIntrinsicDist Z A C ≤ setIntrinsicDist Z A B + setIntrinsicDist Z B C := by
  have hstep : ∀ (γ₁ : Path A B), (∀ t : unitInterval, γ₁ t ∈ Z) →
      setIntrinsicDist Z A C ≤
        eVariationOn (fun t : unitInterval => γ₁ t) Set.univ + setIntrinsicDist Z B C := by
    intro γ₁ hγ₁
    by_cases hne : ∃ γ₂ : Path B C, ∀ t : unitInterval, γ₂ t ∈ Z
    · have : Nonempty (Path B C) := ⟨hne.choose⟩
      unfold setIntrinsicDist
      rw [ENNReal.add_iInf]
      refine le_iInf fun γ₂ => ?_
      by_cases hγ₂ : ∀ t : unitInterval, γ₂ t ∈ Z
      · have : Nonempty (∀ t : unitInterval, γ₂ t ∈ Z) := ⟨hγ₂⟩
        rw [ENNReal.add_iInf]
        refine le_iInf fun _ => ?_
        refine (iInf_le_of_le (γ₁.trans γ₂)
          (iInf_le_of_le (path_trans_in_set hγ₁ hγ₂) le_rfl)).trans ?_
        exact path_trans_eVariationOn_le γ₁ γ₂
      · rw [iInf_eq_top.mpr fun h => False.elim (hγ₂ h), add_top]; exact le_top
    · have htop : setIntrinsicDist Z B C = ⊤ := by
        simp only [setIntrinsicDist]
        exact iInf_eq_top.mpr fun γ₂ => iInf_eq_top.mpr fun hγ₂ => False.elim (hne ⟨γ₂, hγ₂⟩)
      rw [htop, add_top]
      exact le_top
  by_cases hne₁ : ∃ γ₁ : Path A B, ∀ t : unitInterval, γ₁ t ∈ Z
  · have : Nonempty (Path A B) := ⟨hne₁.choose⟩
    nth_rw 2 [setIntrinsicDist]
    rw [ENNReal.iInf_add]
    refine le_iInf fun γ₁ => ?_
    by_cases hγ₁ : ∀ t : unitInterval, γ₁ t ∈ Z
    · have : Nonempty (∀ t : unitInterval, γ₁ t ∈ Z) := ⟨hγ₁⟩
      rw [ENNReal.iInf_add]
      exact le_iInf fun _ => hstep γ₁ hγ₁
    · rw [iInf_eq_top.mpr fun h => False.elim (hγ₁ h), top_add]; exact le_top
  · have htop₁ : setIntrinsicDist Z A B = ⊤ := by
      simp only [setIntrinsicDist]
      exact iInf_eq_top.mpr fun γ₁ => iInf_eq_top.mpr fun hγ₁ => False.elim (hne₁ ⟨γ₁, hγ₁⟩)
    rw [htop₁, top_add]
    exact le_top

theorem setIntrinsicDist_mono {Z₁ Z₂ : Set Plane} (h : Z₁ ⊆ Z₂) (A B : Plane) :
    setIntrinsicDist Z₂ A B ≤ setIntrinsicDist Z₁ A B :=
  le_iInf fun γ => le_iInf fun hγ =>
    iInf_le_of_le γ (iInf_le_of_le (fun t => h (hγ t)) le_rfl)

theorem setIntrinsicDist_le_dist_of_convex {Z S : Set Plane}
    (hconv : Convex ℝ S) (hS : S ⊆ Z)
    {A B : Plane} (hA : A ∈ S) (hB : B ∈ S) :
    setIntrinsicDist Z A B ≤ ENNReal.ofReal (dist A B) := by
  have hmem : ∀ t : unitInterval, segmentPath A B t ∈ Z := fun t =>
    hS (hconv hA hB (sub_nonneg.mpr t.2.2) t.2.1 (by ring))
  exact (iInf_le_of_le (segmentPath A B) (iInf_le_of_le hmem le_rfl)).trans
    (segment_path_eVariationOn A B).le

theorem setIntrinsicDist_diff_le_dist_of_convex {Z S : Set Plane}
    (hconv : Convex ℝ S) (hS : S ⊆ Z)
    {A x y : Plane} (hx : x ∈ S) (hy : y ∈ S) :
    setIntrinsicDist Z A x ≤ setIntrinsicDist Z A y + ENNReal.ofReal (dist y x) :=
  (setIntrinsicDist_triangle Z A y x).trans
    (add_le_add le_rfl (setIntrinsicDist_le_dist_of_convex hconv hS hy hx))

theorem exists_path_of_setIntrinsicDist_le {Z : Set Plane}
    {A B : Plane} {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε)
    (h : setIntrinsicDist Z A B ≤ ENNReal.ofReal L) :
    ∃ γ : Path A B, (∀ t : unitInterval, γ t ∈ Z) ∧
      eVariationOn (fun t : unitInterval => γ t) Set.univ ≤ ENNReal.ofReal (L + ε) := by
  have hlt : setIntrinsicDist Z A B < ENNReal.ofReal (L + ε) :=
    h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  rw [setIntrinsicDist, iInf_lt_iff] at hlt
  rcases hlt with ⟨γ, hlt⟩
  rw [iInf_lt_iff] at hlt
  rcases hlt with ⟨hγ, hvar⟩
  exact ⟨γ, hγ, hvar.le⟩

theorem exists_path_of_setIntrinsicDist_le_add_one {Z : Set Plane}
    {A B : Plane} {L : ℝ} (hL : 0 ≤ L)
    (h : setIntrinsicDist Z A B ≤ ENNReal.ofReal L) :
    ∃ γ : Path A B, (∀ t : unitInterval, γ t ∈ Z) ∧
      eVariationOn (fun t : unitInterval => γ t) Set.univ ≤ ENNReal.ofReal (L + 1) :=
  exists_path_of_setIntrinsicDist_le hL one_pos h

theorem twiceRegion_subset_avoidFinset (p : ℕ → Plane) (F : Finset ℕ) :
    twiceRegion p ⊆ avoidFinset p F := by
  intro x hx i _ hsing
  rcases hx with ⟨a, b, hab, ha, hb⟩
  by_cases hai : a = i
  · exact hsing.2 b (by intro hbi; exact hab (hai.trans hbi.symm)) hb
  · exact hsing.2 a hai ha

theorem avoidFinset_anti (p : ℕ → Plane) {F₁ F₂ : Finset ℕ} (h : F₁ ⊆ F₂) :
    avoidFinset p F₂ ⊆ avoidFinset p F₁ :=
  fun _ hx i hi => hx i (h hi)

theorem avoidRange_anti (p : ℕ → Plane) {m n : ℕ} (h : m ≤ n) :
    avoidRange p n ⊆ avoidRange p m :=
  avoidFinset_anti p (Finset.range_mono h)

theorem twiceRegion_subset_avoidRange (p : ℕ → Plane) (n : ℕ) :
    twiceRegion p ⊆ avoidRange p n :=
  twiceRegion_subset_avoidFinset p (Finset.range n)

theorem iSup_avoidRange_le_twiceRegion (p : ℕ → Plane) (A B : Plane) :
    (⨆ n : ℕ, setIntrinsicDist (avoidRange p n) A B) ≤
      setIntrinsicDist (twiceRegion p) A B :=
  iSup_le fun n => setIntrinsicDist_mono (twiceRegion_subset_avoidRange p n) A B

/-! ### 2. Truncated real-valued intrinsic distance -/

noncomputable def truncDist (Z : Set Plane) (T : ℝ) (A z : Plane) : ℝ :=
  (min (ENNReal.ofReal T) (setIntrinsicDist Z A z)).toReal

theorem truncDist_nonneg (Z : Set Plane) (T : ℝ) (A z : Plane) :
    0 ≤ truncDist Z T A z :=
  ENNReal.toReal_nonneg

theorem truncDist_le (Z : Set Plane) {T : ℝ} (hT : 0 ≤ T) (A z : Plane) :
    truncDist Z T A z ≤ T := by
  calc (min (ENNReal.ofReal T) (setIntrinsicDist Z A z)).toReal
      ≤ (ENNReal.ofReal T).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_left _ _)
    _ = T := ENNReal.toReal_ofReal hT

theorem truncDist_self {Z : Set Plane} {T : ℝ} {A : Plane} (hA : A ∈ Z) :
    truncDist Z T A A = 0 := by
  simp [truncDist, setIntrinsicDist_self hA]

private theorem truncDist_sub_le_of_dist_le {Z : Set Plane} {T r : ℝ} (hr : 0 ≤ r)
    (A x y : Plane) (hxy : setIntrinsicDist Z y x ≤ ENNReal.ofReal r) :
    truncDist Z T A x ≤ truncDist Z T A y + r := by
  have hle : min (ENNReal.ofReal T) (setIntrinsicDist Z A x) ≤
      min (ENNReal.ofReal T) (setIntrinsicDist Z A y) + ENNReal.ofReal r := by
    by_cases h : ENNReal.ofReal T ≤ setIntrinsicDist Z A y
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans le_self_add
    · push Not at h
      rw [min_eq_right h.le]
      calc min (ENNReal.ofReal T) (setIntrinsicDist Z A x)
          ≤ setIntrinsicDist Z A x := min_le_right _ _
        _ ≤ setIntrinsicDist Z A y + setIntrinsicDist Z y x :=
            setIntrinsicDist_triangle Z A y x
        _ ≤ setIntrinsicDist Z A y + ENNReal.ofReal r :=
            add_le_add le_rfl hxy
  have hne : min (ENNReal.ofReal T) (setIntrinsicDist Z A y) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _)
  have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne, ENNReal.ofReal_ne_top⟩) hle
  rwa [ENNReal.toReal_add hne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr] at htoReal

theorem abs_truncDist_sub_le_of_dist_le {Z : Set Plane} {T r : ℝ} (hr : 0 ≤ r)
    (A x y : Plane) (hxy : setIntrinsicDist Z x y ≤ ENNReal.ofReal r) :
    |truncDist Z T A x - truncDist Z T A y| ≤ r := by
  rw [abs_le]
  constructor
  · have h1 := truncDist_sub_le_of_dist_le (T := T) hr A y x hxy
    linarith
  · have hyx : setIntrinsicDist Z y x ≤ ENNReal.ofReal r := by
      rwa [setIntrinsicDist_symm]
    have h2 := truncDist_sub_le_of_dist_le (T := T) hr A x y hyx
    linarith

theorem abs_truncDist_sub_le_dist_of_convex {Z S : Set Plane} {T : ℝ}
    (hconv : Convex ℝ S) (hS : S ⊆ Z)
    (A : Plane) {x y : Plane} (hx : x ∈ S) (hy : y ∈ S) :
    |truncDist Z T A x - truncDist Z T A y| ≤ dist x y :=
  abs_truncDist_sub_le_of_dist_le dist_nonneg A x y
    (setIntrinsicDist_le_dist_of_convex hconv hS hx hy)

/-! ### 3. Bidirectional bridge: 1-Lipschitz curves on `[0, L]` ↔ `Path A B` -/

theorem path_of_lipschitzOn_Icc {Z : Set Plane} {A B : Plane} {L : ℝ} (hL : 0 ≤ L)
    {f : ℝ → Plane} (hf : LipschitzOnWith 1 f (Set.Icc 0 L))
    (h0 : f 0 = A) (hL_eq : f L = B) (hZ : ∀ r ∈ Set.Icc 0 L, f r ∈ Z) :
    ∃ γ : Path A B, (∀ t : unitInterval, γ t ∈ Z) ∧
      eVariationOn (fun t : unitInterval => γ t) Set.univ ≤ ENNReal.ofReal L := by
  have hmaps : ∀ t : unitInterval, L * (t : ℝ) ∈ Set.Icc 0 L := fun t =>
    ⟨mul_nonneg hL t.2.1, mul_le_of_le_one_right hL t.2.2⟩
  let γ : Path A B := {
    toFun := fun t => f (L * (t : ℝ))
    continuous_toFun :=
      hf.continuousOn.comp_continuous (continuous_const.mul continuous_subtype_val) hmaps
    source' := by change f (L * 0) = A; simpa using h0
    target' := by change f (L * 1) = B; simpa using hL_eq
  }
  refine ⟨γ, fun t => hZ (L * (t : ℝ)) (hmaps t), ?_⟩
  refine iSup_le fun ⟨n, u, hu, _⟩ => ?_
  calc ∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i))
      ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (L * ((u (i + 1) : ℝ) - (u i : ℝ))) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hle : (u i : ℝ) ≤ (u (i + 1) : ℝ) := hu (Nat.le_succ i)
        have hd := hf.dist_le_mul (L * (u (i + 1) : ℝ)) (hmaps (u (i + 1)))
          (L * (u i : ℝ)) (hmaps (u i))
        rw [edist_dist]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub,
          abs_of_nonneg (mul_nonneg hL (sub_nonneg.mpr hle))] at hd
        exact hd
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, L * ((u (i + 1) : ℝ) - (u i : ℝ))) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro i _
        exact mul_nonneg hL (sub_nonneg.mpr (hu (Nat.le_succ i)))
    _ = ENNReal.ofReal (L * ∑ i ∈ Finset.range n, ((u (i + 1) : ℝ) - (u i : ℝ))) := by
        rw [Finset.mul_sum]
    _ = ENNReal.ofReal (L * ((u n : ℝ) - (u 0 : ℝ))) := by
        rw [Finset.sum_range_sub (fun i => (u i : ℝ)) n]
    _ ≤ ENNReal.ofReal (L * 1) := by
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_left _ hL
        linarith [(u 0).2.1, (u n).2.2]
    _ = ENNReal.ofReal L := by rw [mul_one]

/-- Right-continuity of `t ↦ (eVariationOn g (Set.Iic t)).toReal` for continuous bounded-variation
curves on `unitInterval`. -/
private theorem tendsto_eVariationOn_Iic_nhdsGE {g : unitInterval → Plane}
    (hg : Continuous g) (hbv : eVariationOn g Set.univ ≠ ⊤) (t₀ : unitInterval) :
    Filter.Tendsto (fun t : unitInterval => (eVariationOn g (Set.Iic t)).toReal)
      (nhdsWithin t₀ (Set.Ici t₀)) (nhds (eVariationOn g (Set.Iic t₀)).toReal) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hIic_eq : ∀ t : unitInterval, Set.Iic t = Set.Icc (0 : unitInterval) t := by
    intro t; ext x; exact ⟨fun h => ⟨Subtype.mk_le_mk.mpr x.2.1, h⟩, fun h => h.2⟩
  have hIci_eq : ∀ t : unitInterval, Set.Ici t = Set.Icc t (1 : unitInterval) := by
    intro t; ext x; exact ⟨fun h => ⟨h, Subtype.mk_le_mk.mpr x.2.2⟩, fun h => h.1⟩
  have hle_univ : ∀ s : Set unitInterval, eVariationOn g s ≠ ⊤ := fun s =>
    ne_top_of_le_ne_top hbv (eVariationOn.mono g (Set.subset_univ s))
  let v : ℝ≥0∞ := eVariationOn g (Set.Ici t₀)
  have hv_ne : v ≠ ⊤ := hle_univ _
  have hv_eq : ∀ t : unitInterval, t₀ ≤ t →
      eVariationOn g (Set.Icc t₀ t) + eVariationOn g (Set.Ici t) = v := by
    intro t ht
    have ht1 : t ≤ (1 : unitInterval) := Subtype.mk_le_mk.mpr t.2.2
    simpa [v, hIci_eq, Set.univ_inter] using
      eVariationOn.Icc_add_Icc g (s := Set.univ) ht ht1 (Set.mem_univ t)
  have hsub_add : ∀ t : unitInterval, t₀ ≤ t →
      eVariationOn g (Set.Iic t₀) + eVariationOn g (Set.Icc t₀ t) = eVariationOn g (Set.Iic t) := by
    intro t ht
    have h0 : (0 : unitInterval) ≤ t₀ := Subtype.mk_le_mk.mpr t₀.2.1
    simpa [hIic_eq, Set.univ_inter] using
      eVariationOn.Icc_add_Icc g (s := Set.univ) h0 ht (Set.mem_univ t₀)
  -- Reduce to showing ∃ δ > 0, ∀ t ≥ t₀, dist t t₀ < δ → (eVariationOn g (Set.Icc t₀ t)).toReal < ε.
  suffices hsmall : ∃ δ > 0, ∀ t : unitInterval, t₀ ≤ t → dist t t₀ < δ →
      (eVariationOn g (Set.Icc t₀ t)).toReal < ε by
    obtain ⟨δ, hδ, hδ_prop⟩ := hsmall
    refine ⟨δ, hδ, fun t ht hdist => ?_⟩
    have hadd_real : (eVariationOn g (Set.Iic t₀)).toReal + (eVariationOn g (Set.Icc t₀ t)).toReal =
        (eVariationOn g (Set.Iic t)).toReal := by
      have := congrArg ENNReal.toReal (hsub_add t ht)
      rwa [ENNReal.toReal_add (hle_univ _) (hle_univ _)] at this
    rw [Real.dist_eq, show (eVariationOn g (Set.Iic t)).toReal - (eVariationOn g (Set.Iic t₀)).toReal =
        (eVariationOn g (Set.Icc t₀ t)).toReal by linarith,
      abs_of_nonneg ENNReal.toReal_nonneg]
    exact hδ_prop t ht hdist
  have hε4_pos : 0 < ENNReal.ofReal (ε / 4) := ENNReal.ofReal_pos.mpr (by linarith)
  have hlt_v : v - ENNReal.ofReal (ε / 4) < v ∨ v = 0 := by
    by_cases hv0 : v = 0
    · exact Or.inr hv0
    · exact Or.inl (ENNReal.sub_lt_self hv_ne hv0 hε4_pos.ne')
  rcases hlt_v with hlt | hv0
  · rw [show v = eVariationOn g (Set.Ici t₀) from rfl, eVariationOn, lt_iSup_iff] at hlt
    obtain ⟨⟨n, u, hu, hu_mem⟩, hsum_gt⟩ := hlt
    -- Prepend t₀ to u so u' 0 = t₀.
    let u' : ℕ → unitInterval := fun k => match k with | 0 => t₀ | k + 1 => u k
    have hu'_mono : Monotone u' := by
      intro a b hab
      cases a with
      | zero =>
        cases b with
        | zero => exact le_rfl
        | succ b' => exact hu_mem b'
      | succ a' =>
        cases b with
        | zero => omega
        | succ b' => exact hu (Nat.le_of_succ_le_succ hab)
    have hu'_mem : ∀ k : ℕ, t₀ ≤ u' k := by
      intro k; cases k with | zero => exact le_rfl | succ k' => exact hu_mem k'
    have hsum_le : ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)) ≤
        ∑ i ∈ Finset.range (n + 1), edist (g (u' (i + 1))) (g (u' i)) := by
      rw [Finset.sum_range_succ']
      exact le_add_of_nonneg_right bot_le
    have hsum'_gt : v - ENNReal.ofReal (ε / 4) <
        ∑ i ∈ Finset.range (n + 1), edist (g (u' (i + 1))) (g (u' i)) :=
      lt_of_lt_of_le hsum_gt hsum_le
    by_cases hall : ∀ k : ℕ, k ≤ n + 1 → u' k = t₀
    · have hzero : ∑ i ∈ Finset.range (n + 1), edist (g (u' (i + 1))) (g (u' i)) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hin : i < n + 1 := Finset.mem_range.mp hi
        rw [hall (i + 1) (by omega), hall i (by omega), edist_self]
      rw [hzero] at hsum'_gt
      exact absurd hsum'_gt (not_lt_of_ge bot_le)
    · push Not at hall
      let k : ℕ := Nat.find hall
      have hk_spec : k ≤ n + 1 ∧ u' k ≠ t₀ := Nat.find_spec hall
      have hk_lt : t₀ < u' k := lt_of_le_of_ne (hu'_mem k) hk_spec.2.symm
      have hk_pos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        exact hk_spec.2 (by simp [hk0, u'])
      have hprev : ∀ j : ℕ, j < k → u' j = t₀ := by
        intro j hj
        by_contra hne
        exact Nat.find_min hall hj ⟨by omega, hne⟩
      obtain ⟨δ₁, hδ₁, hg_cont⟩ :=
        Metric.continuousAt_iff.mp (hg.continuousAt (x := t₀)) (ε / 4) (by linarith)
      let δ : ℝ := min δ₁ (dist (u' k) t₀)
      have hδ_pos : 0 < δ := lt_min hδ₁ (dist_pos.mpr hk_lt.ne')
      refine ⟨δ, hδ_pos, fun t ht hdist => ?_⟩
      have ht_lt_uk : t < u' k := by
        have h1 : dist t t₀ < dist (u' k) t₀ := lt_of_lt_of_le hdist (min_le_right _ _)
        have hle1 : (t₀ : ℝ) ≤ (t : ℝ) := ht
        have hle2 : (t₀ : ℝ) ≤ (u' k : ℝ) := hk_lt.le
        rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr hle1), abs_of_nonneg (sub_nonneg.mpr hle2)] at h1
        exact Subtype.mk_lt_mk.mpr (by linarith)
      have ht_dist_g : edist (g t) (g t₀) ≤ ENNReal.ofReal (ε / 4) := by
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal (hg_cont (lt_of_lt_of_le hdist (min_le_left _ _))).le
      let tail : ℝ≥0∞ := ∑ i ∈ Finset.Ico k (n + 1), edist (g (u' (i + 1))) (g (u' i))
      have hsum_eq : ∑ i ∈ Finset.range (n + 1), edist (g (u' (i + 1))) (g (u' i)) =
          edist (g (u' k)) (g t₀) + tail := by
        have hsplit : Finset.range (n + 1) = Finset.range k ∪ Finset.Ico k (n + 1) := by
          ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.range k) (Finset.Ico k (n + 1)) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
        rw [hsplit, Finset.sum_union hdisj]
        have hfront : ∑ i ∈ Finset.range k, edist (g (u' (i + 1))) (g (u' i)) =
            edist (g (u' k)) (g t₀) := by
          have hk_eq : k = (k - 1) + 1 := by omega
          rw [hk_eq, Finset.sum_range_succ]
          have hz : ∑ i ∈ Finset.range (k - 1), edist (g (u' (i + 1))) (g (u' i)) = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have hi' : i < k - 1 := Finset.mem_range.mp hi
            rw [hprev (i + 1) (by omega), hprev i (by omega), edist_self]
          rw [hz, zero_add, show k - 1 + 1 = k by omega, hprev (k - 1) (by omega)]
        rw [hfront]
      let w : ℕ → unitInterval := fun j => if j = 0 then t else u' (k - 1 + j)
      have hw_mono : Monotone w := by
        intro a b hab
        by_cases ha : a = 0
        · by_cases hb : b = 0
          · simp [w, ha, hb]
          · simp only [w, ha, hb, ↓reduceIte]
            exact ht_lt_uk.le.trans (hu'_mono (by omega))
        · have hb : b ≠ 0 := by omega
          simp only [w, ha, hb, ↓reduceIte]
          exact hu'_mono (by omega)
      have hw_mem : ∀ j : ℕ, w j ∈ Set.Ici t := by
        intro j
        by_cases hj : j = 0
        · simp [w, hj]
        · simp only [w, hj, ↓reduceIte]
          exact ht_lt_uk.le.trans (hu'_mono (by omega))
      have htail_le : edist (g (u' k)) (g t) + tail ≤ eVariationOn g (Set.Ici t) := by
        let m : ℕ := n + 1 - k
        have hsum_w : ∑ j ∈ Finset.range (m + 1), edist (g (w (j + 1))) (g (w j)) =
            edist (g (u' k)) (g t) + tail := by
          rw [Finset.sum_range_succ']
          have h0 : edist (g (w 1)) (g (w 0)) = edist (g (u' k)) (g t) := by
            simp only [w, Nat.one_ne_zero, ↓reduceIte, show k - 1 + 1 = k by omega]
          have hrest : ∑ j ∈ Finset.range m, edist (g (w (j + 2))) (g (w (j + 1))) = tail := by
            refine Finset.sum_bij (fun j _ => k + j) ?_ ?_ ?_ ?_
            · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Ico]; omega
            · intro j₁ _ j₂ _ heq; omega
            · intro i hi; simp only [Finset.mem_Ico] at hi
              exact ⟨i - k, Finset.mem_range.mpr (by omega), by omega⟩
            · intro j _
              simp only [w, Nat.succ_ne_zero, ↓reduceIte]
              have hidx1 : k - 1 + (j + 2) = k + j + 1 := by omega
              have hidx2 : k - 1 + (j + 1) = k + j := by omega
              rw [hidx1, hidx2]
          rw [h0, hrest, add_comm]
        rw [← hsum_w]
        exact le_iSup_of_le ⟨m + 1, ⟨w, hw_mono, hw_mem⟩⟩ le_rfl
      have hfin_tail : edist (g (u' k)) (g t) + tail ≠ ⊤ :=
        ne_top_of_le_ne_top (hle_univ _) htail_le
      have hv_lt : v < edist (g (u' k)) (g t₀) + tail + ENNReal.ofReal (ε / 4) := by
        have hsub_lt : v - ENNReal.ofReal (ε / 4) < edist (g (u' k)) (g t₀) + tail := by
          rwa [← hsum_eq]
        exact ENNReal.lt_add_of_sub_lt_right (Or.inr ENNReal.ofReal_ne_top) hsub_lt
      have hineq : (edist (g (u' k)) (g t) + tail) + eVariationOn g (Set.Icc t₀ t) ≤
          (edist (g (u' k)) (g t) + tail) + ENNReal.ofReal (ε / 2) := by
        calc (edist (g (u' k)) (g t) + tail) + eVariationOn g (Set.Icc t₀ t)
            = eVariationOn g (Set.Icc t₀ t) + (edist (g (u' k)) (g t) + tail) := add_comm _ _
          _ ≤ eVariationOn g (Set.Icc t₀ t) + eVariationOn g (Set.Ici t) :=
              add_le_add le_rfl htail_le
          _ = v := hv_eq t ht
          _ ≤ edist (g (u' k)) (g t₀) + tail + ENNReal.ofReal (ε / 4) := hv_lt.le
          _ ≤ (edist (g (u' k)) (g t) + edist (g t) (g t₀)) + tail + ENNReal.ofReal (ε / 4) :=
              add_le_add (add_le_add (edist_triangle _ _ _) le_rfl) le_rfl
          _ ≤ (edist (g (u' k)) (g t) + ENNReal.ofReal (ε / 4)) + tail + ENNReal.ofReal (ε / 4) :=
              add_le_add (add_le_add (add_le_add le_rfl ht_dist_g) le_rfl) le_rfl
          _ = (edist (g (u' k)) (g t) + tail) + (ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4)) := by
              ring
          _ = (edist (g (u' k)) (g t) + tail) + ENNReal.ofReal (ε / 2) := by
              rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 2; ring
      have hvar_le : eVariationOn g (Set.Icc t₀ t) ≤ ENNReal.ofReal (ε / 2) :=
        (ENNReal.add_le_add_iff_left hfin_tail).mp hineq
      have hv_le_real := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvar_le
      rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ ε / 2)] at hv_le_real
      linarith
  · refine ⟨1, one_pos, fun t ht _ => ?_⟩
    have h0 : eVariationOn g (Set.Icc t₀ t) = 0 := by
      have := hv_eq t ht; rw [hv0] at this; exact (add_eq_zero.mp this).1
    simp [h0, hε]

/-- Arclength reparameterization: every path staying in `Z` with total variation at most `L`
admits a 1-Lipschitz parameterization on `[0, L]` with the same endpoints and image inside `Z`. -/
theorem exists_lipschitzOn_Icc_of_path {Z : Set Plane} {A B : Plane} {L : ℝ} (hL : 0 ≤ L)
    (γ : Path A B) (hZ : ∀ t : unitInterval, γ t ∈ Z)
    (hvar : eVariationOn (fun t : unitInterval => γ t) Set.univ ≤ ENNReal.ofReal L) :
    ∃ f : ℝ → Plane, LipschitzOnWith 1 f (Set.Icc 0 L) ∧
      f 0 = A ∧ f L = B ∧ ∀ r ∈ Set.Icc 0 L, f r ∈ Z := by
  let g : unitInterval → Plane := fun t => γ t
  have hbv_ne : eVariationOn g Set.univ ≠ ⊤ := rectifiable_of_bound hvar
  let sE : unitInterval → ℝ≥0∞ := fun t => eVariationOn g (Set.Iic t)
  have hsE_le : ∀ t : unitInterval, sE t ≤ ENNReal.ofReal L := fun t =>
    (eVariationOn.mono g (Set.subset_univ _)).trans hvar
  have hsE_ne_top : ∀ t : unitInterval, sE t ≠ ⊤ := fun t =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hsE_le t)
  let s : unitInterval → ℝ := fun t => (sE t).toReal
  have hs_nonneg : ∀ t : unitInterval, 0 ≤ s t := fun _ => ENNReal.toReal_nonneg
  have hs_mono : Monotone s := fun a b hab =>
    ENNReal.toReal_mono (hsE_ne_top b) (eVariationOn.mono g (Set.Iic_subset_Iic.mpr hab))
  have hs_zero : s 0 = 0 := by
    have hsub : (Set.Iic (0 : unitInterval)).Subsingleton := fun x hx y hy =>
      le_antisymm (hx.trans (Subtype.mk_le_mk.mpr y.2.1)) (hy.trans (Subtype.mk_le_mk.mpr x.2.1))
    simp [s, sE, eVariationOn.subsingleton g hsub]
  have hs_one_le : s 1 ≤ L := by
    calc (sE 1).toReal
        ≤ (ENNReal.ofReal L).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hsE_le 1)
      _ = L := ENNReal.toReal_ofReal hL
  have hsE_add : ∀ {t₁ t₂ : unitInterval}, t₁ ≤ t₂ →
      sE t₁ + eVariationOn g (Set.Icc t₁ t₂) = sE t₂ := by
    intro t₁ t₂ h
    have h1 : Set.Iic t₁ = Set.Icc (0 : unitInterval) t₁ := by
      ext x; exact ⟨fun hx => ⟨Subtype.mk_le_mk.mpr x.2.1, hx⟩, fun hx => hx.2⟩
    have h2 : Set.Iic t₂ = Set.Icc (0 : unitInterval) t₂ := by
      ext x; exact ⟨fun hx => ⟨Subtype.mk_le_mk.mpr x.2.1, hx⟩, fun hx => hx.2⟩
    have h0 : (0 : unitInterval) ≤ t₁ := Subtype.mk_le_mk.mpr t₁.2.1
    simpa [sE, h1, h2, Set.univ_inter] using
      eVariationOn.Icc_add_Icc g (s := Set.univ) h0 h (Set.mem_univ t₁)
  have hdist_le : ∀ {t₁ t₂ : unitInterval}, t₁ ≤ t₂ → dist (g t₁) (g t₂) ≤ s t₂ - s t₁ := by
    intro t₁ t₂ h
    have h1 : edist (g t₁) (g t₂) ≤ eVariationOn g (Set.Icc t₁ t₂) :=
      eVariationOn.edist_le g (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h)
    have hne : eVariationOn g (Set.Icc t₁ t₂) ≠ ⊤ :=
      ne_top_of_le_ne_top (hsE_ne_top t₂) (by rw [← hsE_add h]; exact le_add_self)
    have hto := ENNReal.toReal_mono hne h1
    rw [← dist_edist] at hto
    have hadd : s t₁ + (eVariationOn g (Set.Icc t₁ t₂)).toReal = s t₂ := by
      have := congrArg ENNReal.toReal (hsE_add h)
      rwa [ENNReal.toReal_add (hsE_ne_top t₁) hne] at this
    linarith
  have hs_cont : Continuous s := by
    refine continuous_iff_continuousAt.mpr fun t₀ => ?_
    have hR : Filter.Tendsto s (nhdsWithin t₀ (Set.Ici t₀)) (nhds (s t₀)) :=
      tendsto_eVariationOn_Iic_nhdsGE γ.continuous hbv_ne t₀
    -- Left continuity by applying right-continuity to g ∘ unitInterval.symm.
    let g' : unitInterval → Plane := fun t => g (unitInterval.symm t)
    have hg'_cont : Continuous g' := γ.continuous.comp unitInterval.continuous_symm
    have hg'_bv : eVariationOn g' Set.univ ≠ ⊤ :=
      ne_top_of_le_ne_top hbv_ne (path_symm_eVariationOn_le γ)
    have hR' := tendsto_eVariationOn_Iic_nhdsGE hg'_cont hg'_bv (unitInterval.symm t₀)
    have hL : Filter.Tendsto s (nhdsWithin t₀ (Set.Iic t₀)) (nhds (s t₀)) := by
      have hsymm_tend : Filter.Tendsto unitInterval.symm (nhdsWithin t₀ (Set.Iic t₀))
          (nhdsWithin (unitInterval.symm t₀) (Set.Ici (unitInterval.symm t₀))) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (unitInterval.continuous_symm.tendsto t₀ |>.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact show 1 - (t₀ : ℝ) ≤ 1 - (t : ℝ) by linarith [show (t : ℝ) ≤ (t₀ : ℝ) from ht]
      have hrel : ∀ t : unitInterval, s t = (eVariationOn g' Set.univ).toReal -
          (eVariationOn g' (Set.Iic (unitInterval.symm t))).toReal := by
        intro t
        have htot_eq : eVariationOn g' Set.univ = eVariationOn g Set.univ := by
          refine le_antisymm (path_symm_eVariationOn_le γ) ?_
          simpa [g', Path.symm_symm] using path_symm_eVariationOn_le γ.symm
        have hIic_Ici : eVariationOn g' (Set.Iic (unitInterval.symm t)) = eVariationOn g (Set.Ici t) := by
          refine le_antisymm ?_ ?_
          · refine iSup_le fun ⟨n, u, hu, hu_mem⟩ => ?_
            let v : ℕ → unitInterval := fun k => unitInterval.symm (u (n - k))
            have hv_mono : Monotone v := fun a b hab =>
              show 1 - (u (n - a) : ℝ) ≤ 1 - (u (n - b) : ℝ) by
                linarith [show (u (n - b) : ℝ) ≤ (u (n - a) : ℝ) from hu (Nat.sub_le_sub_left hab n)]
            have hv_mem : ∀ k : ℕ, v k ∈ Set.Ici t := fun k =>
              show (t : ℝ) ≤ 1 - (u (n - k) : ℝ) by
                linarith [show (u (n - k) : ℝ) ≤ 1 - (t : ℝ) from hu_mem (n - k)]
            calc ∑ i ∈ Finset.range n, edist (g' (u (i + 1))) (g' (u i))
                = ∑ i ∈ Finset.range n, edist (g (unitInterval.symm (u i))) (g (unitInterval.symm (u (i + 1)))) := by
                    refine Finset.sum_congr rfl fun i _ => edist_comm _ _
              _ = ∑ j ∈ Finset.range n, edist (g (unitInterval.symm (u (n - 1 - j))))
                    (g (unitInterval.symm (u (n - 1 - j + 1)))) := by
                    rw [← Finset.sum_range_reflect]
              _ = ∑ j ∈ Finset.range n, edist (g (v (j + 1))) (g (v j)) := by
                    refine Finset.sum_congr rfl fun j hj => ?_
                    have hjn : j < n := Finset.mem_range.mp hj
                    simp only [v, show n - 1 - j = n - (j + 1) by omega,
                      show n - (j + 1) + 1 = n - j by omega]
              _ ≤ eVariationOn g (Set.Ici t) :=
                    le_iSup_of_le ⟨n, ⟨v, hv_mono, hv_mem⟩⟩ le_rfl
          · refine iSup_le fun ⟨n, u, hu, hu_mem⟩ => ?_
            let v : ℕ → unitInterval := fun k => unitInterval.symm (u (n - k))
            have hv_mono : Monotone v := fun a b hab =>
              show 1 - (u (n - a) : ℝ) ≤ 1 - (u (n - b) : ℝ) by
                linarith [show (u (n - b) : ℝ) ≤ (u (n - a) : ℝ) from hu (Nat.sub_le_sub_left hab n)]
            have hv_mem : ∀ k : ℕ, v k ∈ Set.Iic (unitInterval.symm t) := fun k =>
              show 1 - (u (n - k) : ℝ) ≤ 1 - (t : ℝ) by
                linarith [show (t : ℝ) ≤ (u (n - k) : ℝ) from hu_mem (n - k)]
            calc ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i))
                = ∑ i ∈ Finset.range n, edist (g' (unitInterval.symm (u i))) (g' (unitInterval.symm (u (i + 1)))) := by
                    refine Finset.sum_congr rfl fun i _ => ?_
                    simp only [g', unitInterval.symm_symm, edist_comm]
              _ = ∑ j ∈ Finset.range n, edist (g' (unitInterval.symm (u (n - 1 - j))))
                    (g' (unitInterval.symm (u (n - 1 - j + 1)))) := by
                    rw [← Finset.sum_range_reflect]
              _ = ∑ j ∈ Finset.range n, edist (g' (v (j + 1))) (g' (v j)) := by
                    refine Finset.sum_congr rfl fun j hj => ?_
                    have hjn : j < n := Finset.mem_range.mp hj
                    simp only [v, show n - 1 - j = n - (j + 1) by omega,
                      show n - (j + 1) + 1 = n - j by omega]
              _ ≤ eVariationOn g' (Set.Iic (unitInterval.symm t)) :=
                    le_iSup_of_le ⟨n, ⟨v, hv_mono, hv_mem⟩⟩ le_rfl
        have hIic_Ici_add : eVariationOn g (Set.Iic t) + eVariationOn g (Set.Ici t) = eVariationOn g Set.univ := by
          have h1 : Set.Iic t = Set.Icc (0 : unitInterval) t := by
            ext x; exact ⟨fun hx => ⟨Subtype.mk_le_mk.mpr x.2.1, hx⟩, fun hx => hx.2⟩
          have h2 : Set.Ici t = Set.Icc t (1 : unitInterval) := by
            ext x; exact ⟨fun hx => ⟨hx, Subtype.mk_le_mk.mpr x.2.2⟩, fun hx => hx.1⟩
          have h3 : (Set.univ : Set unitInterval) = Set.Icc (0 : unitInterval) 1 := by
            ext x; exact ⟨fun _ => ⟨Subtype.mk_le_mk.mpr x.2.1, Subtype.mk_le_mk.mpr x.2.2⟩, fun _ => Set.mem_univ _⟩
          rw [h1, h2, h3]
          have h0t : (0 : unitInterval) ≤ t := Subtype.mk_le_mk.mpr t.2.1
          have ht1 : t ≤ (1 : unitInterval) := Subtype.mk_le_mk.mpr t.2.2
          simpa [Set.univ_inter] using
            eVariationOn.Icc_add_Icc g (s := Set.univ) h0t ht1 (Set.mem_univ t)
        have hne_Ici : eVariationOn g (Set.Ici t) ≠ ⊤ :=
          ne_top_of_le_ne_top hbv_ne (eVariationOn.mono g (Set.subset_univ _))
        have hreal := congrArg ENNReal.toReal hIic_Ici_add
        rw [ENNReal.toReal_add (hsE_ne_top t) hne_Ici] at hreal
        rw [htot_eq, hIic_Ici]
        linarith
      rw [show s = fun t => (eVariationOn g' Set.univ).toReal -
          (eVariationOn g' (Set.Iic (unitInterval.symm t))).toReal from funext hrel]
      exact tendsto_const_nhds.sub (hR'.comp hsymm_tend)
    have hsup : nhds t₀ = nhdsWithin t₀ (Set.Iic t₀) ⊔ nhdsWithin t₀ (Set.Ici t₀) := by
      rw [← nhdsWithin_union, Set.Iic_union_Ici, nhdsWithin_univ]
    rw [ContinuousAt, hsup, Filter.tendsto_sup]
    exact ⟨hL, hR⟩
  have hsurj : ∀ r ∈ Set.Icc (0 : ℝ) (s 1), ∃ t : unitInterval, s t = r := by
    intro r hr
    have hmem := intermediate_value_Icc (zero_le_one : (0 : unitInterval) ≤ 1)
      hs_cont.continuousOn
    rw [hs_zero] at hmem
    obtain ⟨t, _, ht⟩ := hmem hr
    exact ⟨t, ht⟩
  let f : ℝ → Plane := fun r =>
    if h : r ∈ Set.Icc (0 : ℝ) (s 1) then g (hsurj r h).choose else B
  have hf_eq : ∀ r (hr : r ∈ Set.Icc (0 : ℝ) (s 1)), f r = g (hsurj r hr).choose :=
    fun r hr => dite_eq_left hr
  have hf_not_eq : ∀ r (hr : r ∉ Set.Icc (0 : ℝ) (s 1)), f r = B :=
    fun r hr => dite_eq_right hr
  have hf_dist_le : ∀ {r₁ r₂ : ℝ}, r₁ ≤ r₂ → r₁ ∈ Set.Icc 0 L → r₂ ∈ Set.Icc 0 L →
      dist (f r₁) (f r₂) ≤ r₂ - r₁ := by
    intro r₁ r₂ hle hr₁ hr₂
    by_cases h1 : r₁ ∈ Set.Icc (0 : ℝ) (s 1)
    · by_cases h2 : r₂ ∈ Set.Icc (0 : ℝ) (s 1)
      · rw [hf_eq r₁ h1, hf_eq r₂ h2]
        set t₁ := (hsurj r₁ h1).choose
        set t₂ := (hsurj r₂ h2).choose
        have ht₁ : s t₁ = r₁ := (hsurj r₁ h1).choose_spec
        have ht₂ : s t₂ = r₂ := (hsurj r₂ h2).choose_spec
        by_cases ht : t₁ ≤ t₂
        · linarith [hdist_le ht]
        · have ht' : t₂ ≤ t₁ := le_of_not_ge ht
          have heq : r₁ = r₂ := le_antisymm hle (by rw [← ht₁, ← ht₂]; exact hs_mono ht')
          rw [dist_comm]
          linarith [hdist_le ht']
      · have hr₂_gt : s 1 < r₂ := by
          by_contra hc; exact h2 ⟨hr₂.1, le_of_not_gt hc⟩
        rw [hf_eq r₁ h1, hf_not_eq r₂ h2]
        set t₁ := (hsurj r₁ h1).choose
        have ht₁ : s t₁ = r₁ := (hsurj r₁ h1).choose_spec
        have hB : B = g 1 := γ.target.symm
        rw [hB]
        have ht₁1 : t₁ ≤ (1 : unitInterval) := Subtype.mk_le_mk.mpr t₁.2.2
        linarith [hdist_le ht₁1]
    · have h2 : r₂ ∉ Set.Icc (0 : ℝ) (s 1) := fun hc =>
        h1 ⟨hr₁.1, hle.trans hc.2⟩
      rw [hf_not_eq r₁ h1, hf_not_eq r₂ h2, dist_self]
      linarith
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · refine LipschitzOnWith.of_dist_le_mul fun r₁ hr₁ r₂ hr₂ => ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    by_cases h : r₁ ≤ r₂
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
      exact hf_dist_le h hr₁ hr₂
    · push Not at h
      rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr h.le)]
      exact hf_dist_le h.le hr₂ hr₁
  · have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (s 1) := ⟨le_rfl, hs_nonneg 1⟩
    rw [hf_eq 0 h0_mem]
    set t₀ := (hsurj 0 h0_mem).choose
    have ht₀ : s t₀ = 0 := (hsurj 0 h0_mem).choose_spec
    have hd : dist (g 0) (g t₀) ≤ 0 := by
      have h0t₀ : (0 : unitInterval) ≤ t₀ := Subtype.mk_le_mk.mpr t₀.2.1
      have := hdist_le h0t₀; linarith [hs_zero, ht₀]
    have heq : g t₀ = g 0 := (dist_eq_zero.mp (le_antisymm hd dist_nonneg)).symm
    exact heq.trans γ.source
  · by_cases hL_mem : L ∈ Set.Icc (0 : ℝ) (s 1)
    · rw [hf_eq L hL_mem]
      set t₁ := (hsurj L hL_mem).choose
      have ht₁ : s t₁ = L := (hsurj L hL_mem).choose_spec
      have hd : dist (g t₁) (g 1) ≤ 0 := by
        have ht₁1 : t₁ ≤ (1 : unitInterval) := Subtype.mk_le_mk.mpr t₁.2.2
        have := hdist_le ht₁1; linarith [hs_one_le, ht₁]
      have heq : g t₁ = g 1 := dist_eq_zero.mp (le_antisymm hd dist_nonneg)
      exact heq.trans γ.target
    · exact hf_not_eq L hL_mem
  · intro r _
    by_cases hmem : r ∈ Set.Icc (0 : ℝ) (s 1)
    · rw [hf_eq r hmem]; exact hZ _
    · rw [hf_not_eq r hmem]; exact γ.target ▸ hZ 1

end FejesToth
