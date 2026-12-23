module

public import FejesToth.Basic

@[expose] public section

namespace FejesToth
universe u

open scoped ENNReal

/-- Intrinsic distance inside the doubly covered region `twice p`, defined as the infimum of
total variation over all continuous paths staying in `twice p`. -/
noncomputable def intrinsicDist {ι : Type u} (p : ι → Plane) (A z : Plane) : ℝ≥0∞ :=
  ⨅ (γ : Path A z) (_ : ∀ t : unitInterval, twice p (γ t)),
    eVariationOn (fun t : unitInterval => γ t) Set.univ

/-- The intrinsic distance from a doubly covered point to itself is zero. -/
theorem intrinsicDist_self {ι : Type u} {p : ι → Plane} {A : Plane} (hA : twice p A) :
    intrinsicDist p A A = 0 := by
  refine le_antisymm ?_ bot_le
  have h := path_refl_in_twice hA
  refine iInf_le_of_le (Path.refl A) (iInf_le_of_le h.1 ?_)
  exact h.2.le

/-- Triangle inequality for the intrinsic distance. -/
theorem intrinsicDist_triangle {ι : Type u} {p : ι → Plane} (A B C : Plane) :
    intrinsicDist p A C ≤ intrinsicDist p A B + intrinsicDist p B C := by
  have hstep : ∀ (γ₁ : Path A B), (∀ t : unitInterval, twice p (γ₁ t)) →
      intrinsicDist p A C ≤
        eVariationOn (fun t : unitInterval => γ₁ t) Set.univ + intrinsicDist p B C := by
    intro γ₁ hγ₁
    by_cases hne : ∃ γ₂ : Path B C, ∀ t : unitInterval, twice p (γ₂ t)
    · haveI : Nonempty (Path B C) := ⟨hne.choose⟩
      unfold intrinsicDist
      rw [ENNReal.add_iInf]
      refine le_iInf fun γ₂ => ?_
      by_cases hγ₂ : ∀ t : unitInterval, twice p (γ₂ t)
      · haveI : Nonempty (∀ t : unitInterval, twice p (γ₂ t)) := ⟨hγ₂⟩
        rw [ENNReal.add_iInf]
        refine le_iInf fun _ => ?_
        refine (iInf_le_of_le (γ₁.trans γ₂)
          (iInf_le_of_le (path_trans_in_twice hγ₁ hγ₂) le_rfl)).trans ?_
        exact path_trans_eVariationOn_le γ₁ γ₂
      · rw [iInf_eq_top.mpr fun h => False.elim (hγ₂ h), add_top]; exact le_top
    · have htop : intrinsicDist p B C = ⊤ := by
        simp only [intrinsicDist]
        exact iInf_eq_top.mpr fun γ₂ => iInf_eq_top.mpr fun hγ₂ => False.elim (hne ⟨γ₂, hγ₂⟩)
      rw [htop, add_top]
      exact le_top
  by_cases hne₁ : ∃ γ₁ : Path A B, ∀ t : unitInterval, twice p (γ₁ t)
  · haveI : Nonempty (Path A B) := ⟨hne₁.choose⟩
    nth_rw 2 [intrinsicDist]
    rw [ENNReal.iInf_add]
    refine le_iInf fun γ₁ => ?_
    by_cases hγ₁ : ∀ t : unitInterval, twice p (γ₁ t)
    · haveI : Nonempty (∀ t : unitInterval, twice p (γ₁ t)) := ⟨hγ₁⟩
      rw [ENNReal.iInf_add]
      exact le_iInf fun _ => hstep γ₁ hγ₁
    · rw [iInf_eq_top.mpr fun h => False.elim (hγ₁ h), top_add]; exact le_top
  · have htop₁ : intrinsicDist p A B = ⊤ := by
      simp only [intrinsicDist]
      exact iInf_eq_top.mpr fun γ₁ => iInf_eq_top.mpr fun hγ₁ => False.elim (hne₁ ⟨γ₁, hγ₁⟩)
    rw [htop₁, top_add]
    exact le_top

/-- On any convex set contained in `twice p`, the intrinsic distance is bounded above by the
Euclidean distance. -/
theorem intrinsicDist_le_dist_of_convex {ι : Type u} {p : ι → Plane} {S : Set Plane}
    (hconv : Convex ℝ S) (hS : ∀ x ∈ S, twice p x)
    {A B : Plane} (hA : A ∈ S) (hB : B ∈ S) :
    intrinsicDist p A B ≤ ENNReal.ofReal (dist A B) := by
  have hmem : ∀ t : unitInterval, twice p (segmentPath A B t) := fun t =>
    hS _ (hconv hA hB (sub_nonneg.mpr t.2.2) t.2.1 (by ring))
  refine iInf_le_of_le (segmentPath A B) (iInf_le_of_le hmem ?_)
  exact (segment_path_eVariationOn A B).le

/-- On any convex set contained in `twice p`, the intrinsic distance from any base point `A`
satisfies the 1-Lipschitz difference bound. -/
theorem intrinsicDist_diff_le_dist_of_convex {ι : Type u} {p : ι → Plane} {S : Set Plane}
    (hconv : Convex ℝ S) (hS : ∀ x ∈ S, twice p x)
    {A x y : Plane} (hx : x ∈ S) (hy : y ∈ S) :
    intrinsicDist p A x ≤ intrinsicDist p A y + ENNReal.ofReal (dist y x) :=
  (intrinsicDist_triangle A y x).trans
    (add_le_add le_rfl (intrinsicDist_le_dist_of_convex hconv hS hy hx))

/-- Infimum-to-path reduction: if `intrinsicDist p A B ≤ ENNReal.ofReal L` with `0 ≤ L`, then for
every `ε > 0` there exists a continuous path from `A` to `B` staying in `twice p` with total
variation at most `ENNReal.ofReal (L + ε)`. -/
theorem exists_path_of_intrinsicDist_le {ι : Type u} {p : ι → Plane}
    {A B : Plane} {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε)
    (h : intrinsicDist p A B ≤ ENNReal.ofReal L) :
    ∃ γ : Path A B, (∀ t : unitInterval, twice p (γ t)) ∧
      eVariationOn (fun t : unitInterval => γ t) Set.univ ≤ ENNReal.ofReal (L + ε) := by
  have hlt : intrinsicDist p A B < ENNReal.ofReal (L + ε) :=
    h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  rw [intrinsicDist, iInf_lt_iff] at hlt
  rcases hlt with ⟨γ, hlt⟩
  rw [iInf_lt_iff] at hlt
  rcases hlt with ⟨hγ, hvar⟩
  exact ⟨γ, hγ, hvar.le⟩

/-- Specialization of `exists_path_of_intrinsicDist_le` with `ε = 1`. -/
theorem exists_path_of_intrinsicDist_le_add_one {ι : Type u} {p : ι → Plane}
    {A B : Plane} {L : ℝ} (hL : 0 ≤ L)
    (h : intrinsicDist p A B ≤ ENNReal.ofReal L) :
    ∃ γ : Path A B, (∀ t : unitInterval, twice p (γ t)) ∧
      eVariationOn (fun t : unitInterval => γ t) Set.univ ≤ ENNReal.ofReal (L + 1) :=
  exists_path_of_intrinsicDist_le hL one_pos h

end FejesToth
