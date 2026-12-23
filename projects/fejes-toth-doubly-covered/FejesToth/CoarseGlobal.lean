module

public import FejesToth.Coarse

@[expose] public section

namespace FejesToth
universe u

open scoped ENNReal

/-- Two closed unit disks with centers at distance at most `2` intersect. -/
private lemma closedBall_inter_nonempty_of_dist_le {x y : Plane} (h : dist x y ≤ 2) :
    (Metric.closedBall x 1 ∩ Metric.closedBall y 1).Nonempty := by
  let m : Plane := (1 / 2 : ℝ) • (x + y)
  refine ⟨m, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm]
    have hdiff : m - x = (1 / 2 : ℝ) • (y - x) := by
      simp only [m, smul_add, smul_sub]; module
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      ← dist_eq_norm, dist_comm]
    linarith
  · rw [Metric.mem_closedBall, dist_eq_norm]
    have hdiff : m - y = (1 / 2 : ℝ) • (x - y) := by
      simp only [m, smul_add, smul_sub]; module
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      ← dist_eq_norm]
    linarith

/-- If a list `L` is a valid disk-intersection chain in `S` from `i₀` to `i₁` of length `n`. -/
private def IsDiskChain {ι : Type u} (p : ι → Plane) (S : Finset ι) (i₀ i₁ : ι) (L : List ι) : Prop :=
  ∃ hne : L ≠ [],
    L.head hne = i₀ ∧
    L.getLast hne = i₁ ∧
    (∀ i ∈ L, i ∈ S) ∧
    (∀ (k : ℕ) (hk : k + 1 < L.length),
      (Metric.closedBall (p L[k]) 1 ∩ Metric.closedBall (p L[k + 1]) 1).Nonempty)

/-- Existence of a finite disk-intersection chain between any two indices in `S` covering
the endpoints of the segment `segmentPath A B '' Set.univ`. -/
private lemma exists_diskChain {ι : Type u} {p : ι → Plane}
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {A B : Plane} {S : Finset ι}
    (hS : ∀ i : ι, (Metric.closedBall (p i) 1 ∩ (segmentPath A B '' Set.univ)).Nonempty → i ∈ S)
    {i₀ i₁ : ι} (hi₀ : i₀ ∈ S) (hi₁ : i₁ ∈ S)
    (hA : A ∈ Metric.closedBall (p i₀) 1) (hB : B ∈ Metric.closedBall (p i₁) 1) :
    ∃ L : List ι, IsDiskChain p S i₀ i₁ L := by
  classical
  -- Reachability from i₀ in the intersection graph restricted to S.
  let Reach : ι → Prop := fun j => ∃ L : List ι, IsDiskChain p S i₀ j L
  have hReach_self : Reach i₀ :=
    ⟨[i₀], List.cons_ne_nil _ _, rfl, rfl, fun i hi => by
      simp only [List.mem_singleton] at hi; exact hi ▸ hi₀,
      fun k hk => by simp at hk⟩
  have hReach_step : ∀ {j k : ι}, Reach j → k ∈ S →
      (Metric.closedBall (p j) 1 ∩ Metric.closedBall (p k) 1).Nonempty → Reach k := by
    intro j k ⟨L, hne, hhead, hlast, hmem, hadj⟩ hkS hjk
    refine ⟨L ++ [k], List.append_ne_nil_of_left_ne_nil hne _, ?_, ?_, ?_, ?_⟩
    · rw [List.head_append_of_ne_nil hne, hhead]
    · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
    · intro i hi
      rcases List.mem_append.mp hi with hi | hi
      · exact hmem i hi
      · simp only [List.mem_singleton] at hi; exact hi ▸ hkS
    · intro m hm
      rw [List.length_append, List.length_singleton] at hm
      by_cases hlt : m + 1 < L.length
      · have h1 : (L ++ [k])[m]'(by omega) = L[m]'(by omega) :=
          List.getElem_append_left (by omega)
        have h2 : (L ++ [k])[m + 1]'(by omega) = L[m + 1]'hlt :=
          List.getElem_append_left hlt
        rw [h1, h2]
        exact hadj m hlt
      · have heq : m + 1 = L.length := by omega
        have h1 : (L ++ [k])[m]'(by omega) = L[L.length - 1]'(by
          have := List.length_pos_of_ne_nil hne; omega) := by
          rw [List.getElem_append_left (by omega)]
          congr 1; omega
        have h2 : (L ++ [k])[m + 1]'(by omega) = k := by
          rw [List.getElem_append_right (by omega)]
          simp [heq]
        rw [h1, h2]
        rw [List.getLast_eq_getElem] at hlast
        simpa [hlast] using hjk
  -- Partition S into reachable and unreachable indices.
  let U : Set Plane := ⋃ j ∈ S.filter (fun j => Reach j), Metric.closedBall (p j) 1
  let V : Set Plane := ⋃ j ∈ S.filter (fun j => ¬ Reach j), Metric.closedBall (p j) 1
  have hU_closed : IsClosed U :=
    (S.filter _).finite_toSet.isClosed_biUnion fun _ _ => Metric.isClosed_closedBall
  have hV_closed : IsClosed V :=
    (S.filter _).finite_toSet.isClosed_biUnion fun _ _ => Metric.isClosed_closedBall
  have hseg_sub : segmentPath A B '' Set.univ ⊆ U ∪ V := by
    intro x hx
    obtain ⟨j, hj⟩ := hcov x
    have hjS : j ∈ S := hS j ⟨x, hj, hx⟩
    by_cases hR : Reach j
    · left; exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hjS, hR⟩) hj
    · right; exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hjS, hR⟩) hj
  have hUV_disj : U ∩ V = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hxU hxV
    rcases Set.mem_iUnion₂.mp hxU with ⟨j, hj, hxj⟩
    rcases Set.mem_iUnion₂.mp hxV with ⟨k, hk, hxk⟩
    have hjR : Reach j := (Finset.mem_filter.mp hj).2
    have hkS : k ∈ S := (Finset.mem_filter.mp hk).1
    have hknR : ¬ Reach k := (Finset.mem_filter.mp hk).2
    exact hknR (hReach_step hjR hkS ⟨x, hxj, hxk⟩)
  have hseg_pre : IsPreconnected (segmentPath A B '' Set.univ) :=
    isPreconnected_univ.image _ (segmentPath A B).continuous.continuousOn
  have hA_in_U : A ∈ (segmentPath A B '' Set.univ) ∩ U := by
    refine ⟨⟨0, Set.mem_univ _, by simp [segmentPath]⟩, ?_⟩
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hi₀, hReach_self⟩) hA
  have hB_in_seg : B ∈ segmentPath A B '' Set.univ :=
    ⟨1, Set.mem_univ _, by simp [segmentPath]⟩
  have hsub_U : segmentPath A B '' Set.univ ⊆ U := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hseg_pre U V hU_closed hV_closed hseg_sub
        (by rw [hUV_disj, Set.inter_empty]) with hU | hV
    · exact hU
    · have hAV : A ∈ V := hV hA_in_U.1
      have : A ∈ U ∩ V := ⟨hA_in_U.2, hAV⟩
      rw [hUV_disj] at this
      exact False.elim this
  have hB_in_U : B ∈ U := hsub_U hB_in_seg
  rcases Set.mem_iUnion₂.mp hB_in_U with ⟨j, hj, hBj⟩
  have hjR : Reach j := (Finset.mem_filter.mp hj).2
  exact hReach_step hjR hi₁ ⟨B, hBj, hB⟩

/-- Shortcut lemma: if non-adjacent disks `a` and `b` (`a + 2 ≤ b`) intersect in a chain,
there is a strictly shorter valid chain between the same endpoints. -/
private lemma exists_shorter_chain_of_nonadj_inter {ι : Type u} {p : ι → Plane}
    {S : Finset ι} {i₀ i₁ : ι} {L : List ι}
    (hL : IsDiskChain p S i₀ i₁ L)
    {a b : ℕ} (hab : a + 2 ≤ b) (hb : b < L.length)
    (hinter : (Metric.closedBall (p L[a]) 1 ∩ Metric.closedBall (p L[b]) 1).Nonempty) :
    ∃ L' : List ι, IsDiskChain p S i₀ i₁ L' ∧ L'.length < L.length := by
  rcases hL with ⟨hne, hhead, hlast, hmem, hadj⟩
  let L₁ := L.take (a + 1)
  let L₂ := L.drop b
  have hL₁_len : L₁.length = a + 1 := by
    simp only [L₁, List.length_take]; omega
  have hL₂_len : L₂.length = L.length - b := by
    simp only [L₂, List.length_drop]
  have hL₁_ne : L₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hL₂_ne : L₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
  refine ⟨L₁ ++ L₂, ⟨List.append_ne_nil_of_left_ne_nil hL₁_ne _, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [List.head_append_of_ne_nil hL₁_ne, List.head_eq_getElem]
    rw [List.head_eq_getElem] at hhead
    simp only [L₁, List.getElem_take, hhead]
  · rw [List.getLast_append_of_ne_nil _ hL₂_ne, List.getLast_eq_getElem]
    rw [List.getLast_eq_getElem] at hlast
    simp only [L₂, List.getElem_drop]
    convert hlast using 2
    rw [hL₂_len]; omega
  · intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact hmem i (List.mem_of_mem_take hi)
    · exact hmem i (List.mem_of_mem_drop hi)
  · intro k hk
    rw [List.length_append] at hk
    by_cases h1 : k + 1 < L₁.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
      simp only [L₁, List.getElem_take]
      exact hadj k (by omega)
    · by_cases h2 : k = a
      · have hleft : (L₁ ++ L₂)[k]'(by omega) = L[a]'(by omega) := by
          rw [List.getElem_append_left (by omega)]
          simp only [L₁, List.getElem_take, h2]
        have hright : (L₁ ++ L₂)[k + 1]'(by omega) = L[b]'hb := by
          rw [List.getElem_append_right (by omega)]
          simp only [L₂, List.getElem_drop, hL₁_len, h2]
          congr 1; omega
        rw [hleft, hright]
        exact hinter
      · have hge : L₁.length ≤ k := by omega
        rw [List.getElem_append_right hge, List.getElem_append_right (by omega)]
        simp only [L₂, List.getElem_drop]
        have hk_lt : b + (k - L₁.length) + 1 < L.length := by
          rw [hL₂_len] at hk; omega
        have hidx : b + (k + 1 - L₁.length) = b + (k - L₁.length) + 1 := by omega
        simpa [hidx] using hadj (b + (k - L₁.length)) hk_lt
  · rw [List.length_append]; omega

/-- A bucket function dividing `[0, 4]` into `4` subintervals of length `1`. -/
private noncomputable def bucket4 (u : ℝ) : Fin 4 :=
  if u ≤ 1 then 0
  else if u ≤ 2 then 1
  else if u ≤ 3 then 2
  else 3

private lemma abs_sub_le_one_of_bucket4_eq {u v : ℝ} (hu0 : 0 ≤ u) (hu4 : u ≤ 4)
    (hv0 : 0 ≤ v) (hv4 : v ≤ 4) (h : bucket4 u = bucket4 v) :
    |u - v| ≤ 1 := by
  unfold bucket4 at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 <;>
    first
    | exact absurd h (by decide)
    | (rw [abs_le]; constructor <;> linarith)

/-- Existence of a simple, chordless finite disk-intersection chain from `A` to `B` of length
at most `32 * (Nat.ceil (dist A B) + 1)`. -/
theorem exists_short_diskChain {ι : Type u} {p : ι → Plane}
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (A B : Plane) {i₀ i₁ : ι}
    (hA : A ∈ Metric.closedBall (p i₀) 1) (hB : B ∈ Metric.closedBall (p i₁) 1) :
    ∃ (L : List ι) (hne : L ≠ []),
      L.head hne = i₀ ∧
      L.getLast hne = i₁ ∧
      L.Nodup ∧
      (∀ (k : ℕ) (hk : k + 1 < L.length),
        (Metric.closedBall (p L[k]) 1 ∩ Metric.closedBall (p L[k + 1]) 1).Nonempty) ∧
      L.length ≤ 32 * (Nat.ceil (dist A B) + 1) := by
  classical
  have hcomp : IsCompact (segmentPath A B '' Set.univ) :=
    isCompact_univ.image (segmentPath A B).continuous
  let S : Finset ι := (hlf.finite_nonempty_inter_compact hcomp).toFinset
  have hS : ∀ i : ι, (Metric.closedBall (p i) 1 ∩ (segmentPath A B '' Set.univ)).Nonempty → i ∈ S :=
    fun i hi => (hlf.finite_nonempty_inter_compact hcomp).mem_toFinset.mpr hi
  have hi₀ : i₀ ∈ S := hS i₀ ⟨A, hA, 0, Set.mem_univ _, by simp [segmentPath]⟩
  have hi₁ : i₁ ∈ S := hS i₁ ⟨B, hB, 1, Set.mem_univ _, by simp [segmentPath]⟩
  -- Pick a chain of minimum length.
  have hex : ∃ n : ℕ, ∃ L : List ι, IsDiskChain p S i₀ i₁ L ∧ L.length = n := by
    obtain ⟨L, hL⟩ := exists_diskChain hcov hS hi₀ hi₁ hA hB
    exact ⟨L.length, L, hL, rfl⟩
  let n₀ := Nat.find hex
  obtain ⟨L, hL, hL_len⟩ := Nat.find_spec hex
  have hmin : ∀ L' : List ι, IsDiskChain p S i₀ i₁ L' → L.length ≤ L'.length := by
    intro L' hL'
    rw [hL_len]
    exact Nat.find_min' hex ⟨L', hL', rfl⟩
  -- Non-adjacent disks are disjoint.
  have hdisj : ∀ (a b : ℕ) (hab : a + 2 ≤ b) (hb : b < L.length),
      Disjoint (Metric.closedBall (p L[a]) 1) (Metric.closedBall (p L[b]) 1) := by
    intro a b hab hb
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne_inter
    obtain ⟨L', hL', hlt⟩ :=
      exists_shorter_chain_of_nonadj_inter hL hab hb (Set.nonempty_iff_ne_empty.mpr hne_inter)
    exact (hmin L' hL').not_gt hlt
  -- L is Nodup (if L[a] = L[b] with a < b, shortcutting gives a shorter chain).
  have hnodup : L.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ heq
    simp only [Fin.mk.injEq]
    by_contra hne_ab
    wlog hlt : a < b generalizing a b
    · exact this b hb a ha heq.symm (Ne.symm hne_ab) (by omega)
    rcases hL with ⟨hne, hhead, hlast, hmem, hadj⟩
    have hL'_chain : IsDiskChain p S i₀ i₁ (L.take a ++ L.drop b) := by
      have heq' : L[a] = L[b] := heq
      have hdrop_ne : L.drop b ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
      refine ⟨List.append_ne_nil_of_right_ne_nil _ hdrop_ne, ?_, ?_, ?_, ?_⟩
      · by_cases ha0 : a = 0
        · subst ha0
          simp only [List.take_zero, List.nil_append, List.head_eq_getElem, List.getElem_drop,
            Nat.add_zero]
          rw [← heq']
          simpa [List.head_eq_getElem] using hhead
        · have htake_ne : L.take a ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
          rw [List.head_append_of_ne_nil htake_ne, List.head_eq_getElem]
          rw [List.head_eq_getElem] at hhead
          simpa using hhead
      · rw [List.getLast_append_of_ne_nil _ hdrop_ne, List.getLast_eq_getElem]
        rw [List.getLast_eq_getElem] at hlast
        simp only [List.getElem_drop, List.length_drop]
        convert hlast using 2
        omega
      · intro i hi
        rcases List.mem_append.mp hi with hi | hi
        · exact hmem i (List.mem_of_mem_take hi)
        · exact hmem i (List.mem_of_mem_drop hi)
      · intro k hk
        rw [List.length_append, List.length_take, List.length_drop,
          min_eq_left (by omega : a ≤ L.length)] at hk
        by_cases h1 : k + 1 < a
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
          simp only [List.getElem_take]
          exact hadj k (by omega)
        · by_cases h2 : k + 1 = a
          · have hleft : (L.take a ++ L.drop b)[k]'(by
                rw [List.length_append, List.length_take, List.length_drop]; omega) =
                L[k]'(by omega) := by
              rw [List.getElem_append_left (by simp; omega)]; simp [List.getElem_take]
            have hright : (L.take a ++ L.drop b)[k + 1]'(by
                rw [List.length_append, List.length_take, List.length_drop]; omega) =
                L[b]'hb := by
              rw [List.getElem_append_right (by simp; omega)]
              simp [List.getElem_drop, h2, min_eq_left (by omega : a ≤ L.length)]
            rw [hleft, hright, ← heq']
            simpa [h2] using hadj k (by omega)
          · have htake_len : (L.take a).length = a := by
              rw [List.length_take, min_eq_left (by omega : a ≤ L.length)]
            have hge : (L.take a).length ≤ k := by omega
            have hk_lt : b + (k - a) + 1 < L.length := by omega
            rw [List.getElem_append_right hge, List.getElem_append_right (by omega)]
            simp only [List.getElem_drop, htake_len]
            have hidx : b + (k + 1 - a) = b + (k - a) + 1 := by omega
            simpa [hidx] using hadj (b + (k - a)) hk_lt
    have hshort : (L.take a ++ L.drop b).length < L.length := by
      rw [List.length_append, List.length_take, List.length_drop]; omega
    exact (hmin _ hL'_chain).not_gt hshort
  -- Now prove the density-independent bound L.length ≤ 32 * (Nat.ceil (dist A B) + 1).
  rcases hL with ⟨hne, hhead, hlast, hmem, hadj⟩
  let M : ℕ := Nat.ceil (dist A B) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hM_pos_real : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hdist_le_M : dist A B ≤ (M : ℝ) := by
    have h1 : dist A B ≤ (Nat.ceil (dist A B) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (dist A B) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_succ _
    linarith
  -- Midpoint of subsegment m ∈ Fin M.
  let Q : Fin M → Plane := fun m =>
    (1 - (((m : ℕ) : ℝ) + 1 / 2) / (M : ℝ)) • A +
      ((((m : ℕ) : ℝ) + 1 / 2) / (M : ℝ)) • B
  -- Every index in S intersects the segment at some t ∈ [0, 1], hence lies in the 4×4 grid
  -- around Q t.1 for some t : Fin M × Fin 4 × Fin 4.
  have hassign : ∀ i ∈ S, ∃ t : Fin M × Fin 4 × Fin 4,
      0 ≤ (p i) 0 - (Q t.1) 0 + 2 ∧ (p i) 0 - (Q t.1) 0 + 2 ≤ 4 ∧
      0 ≤ (p i) 1 - (Q t.1) 1 + 2 ∧ (p i) 1 - (Q t.1) 1 + 2 ≤ 4 ∧
      bucket4 ((p i) 0 - (Q t.1) 0 + 2) = t.2.1 ∧
      bucket4 ((p i) 1 - (Q t.1) 1 + 2) = t.2.2 := by
    intro i hi
    have hinter := (hlf.finite_nonempty_inter_compact hcomp).mem_toFinset.mp hi
    rcases hinter with ⟨x, hx_ball, t, _, rfl⟩
    let mnat : ℕ := min (M - 1) (Nat.floor ((t : ℝ) * (M : ℝ)))
    let m : Fin M := ⟨mnat, by omega⟩
    have hm_val : (m : ℕ) = min (M - 1) (Nat.floor ((t : ℝ) * (M : ℝ))) := rfl
    have ht_close : |(t : ℝ) - (((m : ℕ) : ℝ) + 1 / 2) / (M : ℝ)| ≤ 1 / (2 * (M : ℝ)) := by
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have hfl_ge : (Nat.floor ((t : ℝ) * (M : ℝ)) : ℝ) ≤ (t : ℝ) * (M : ℝ) :=
        Nat.floor_le (mul_nonneg ht0 hM_pos_real.le)
      have hfl_lt : (t : ℝ) * (M : ℝ) < (Nat.floor ((t : ℝ) * (M : ℝ)) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hm_le : ((m : ℕ) : ℝ) ≤ (t : ℝ) * (M : ℝ) := by
        rw [hm_val]
        by_cases hle : Nat.floor ((t : ℝ) * (M : ℝ)) ≤ M - 1
        · rw [min_eq_right hle]; exact hfl_ge
        · rw [min_eq_left (by omega : M - 1 ≤ Nat.floor ((t : ℝ) * (M : ℝ)))]
          have hMsub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          have hfl_ge_M : (M : ℝ) ≤ (Nat.floor ((t : ℝ) * (M : ℝ)) : ℝ) := by
            exact_mod_cast (by omega : M ≤ Nat.floor ((t : ℝ) * (M : ℝ)))
          linarith
      have htm_le : (t : ℝ) * (M : ℝ) ≤ ((m : ℕ) : ℝ) + 1 := by
        rw [hm_val]
        by_cases hle : Nat.floor ((t : ℝ) * (M : ℝ)) ≤ M - 1
        · rw [min_eq_right hle]; exact hfl_lt.le
        · rw [min_eq_left (by omega : M - 1 ≤ Nat.floor ((t : ℝ) * (M : ℝ)))]
          have hMsub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          nlinarith
      have h1 : |(t : ℝ) * (M : ℝ) - (((m : ℕ) : ℝ) + 1 / 2)| ≤ 1 / 2 := by
        rw [abs_le]; constructor <;> linarith
      have heq : (t : ℝ) - (((m : ℕ) : ℝ) + 1 / 2) / (M : ℝ) =
          ((t : ℝ) * (M : ℝ) - (((m : ℕ) : ℝ) + 1 / 2)) / (M : ℝ) := by
        field_simp
      rw [heq, abs_div, abs_of_pos hM_pos_real]
      calc |(t : ℝ) * (M : ℝ) - (((m : ℕ) : ℝ) + 1 / 2)| / (M : ℝ)
          ≤ (1 / 2) / (M : ℝ) := div_le_div_of_nonneg_right h1 hM_pos_real.le
        _ = 1 / (2 * (M : ℝ)) := by ring
    have hseg_dist : dist (segmentPath A B t) (Q m) ≤ 1 := by
      have hdiff : segmentPath A B t - Q m =
          ((t : ℝ) - (((m : ℕ) : ℝ) + 1 / 2) / (M : ℝ)) • (B - A) := by
        simp only [segmentPath, Path.coe_mk_mk, Q, sub_smul, smul_sub, one_smul]
        abel
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm B A]
      calc |(t : ℝ) - (((m : ℕ) : ℝ) + 1 / 2) / (M : ℝ)| * dist A B
          ≤ (1 / (2 * (M : ℝ))) * (M : ℝ) :=
            mul_le_mul ht_close hdist_le_M dist_nonneg (by positivity)
        _ = 1 / 2 := by field_simp
        _ ≤ 1 := by norm_num
    have hpQ : dist (p i) (Q m) ≤ 2 := by
      have h1 : dist (p i) (segmentPath A B t) ≤ 1 := by
        rw [dist_comm]; exact Metric.mem_closedBall.mp hx_ball
      linarith [dist_triangle (p i) (segmentPath A B t) (Q m)]
    have hcoord : ∀ j : Fin 2, |(p i) j - (Q m) j| ≤ 2 := by
      intro j
      calc |(p i) j - (Q m) j|
          = ‖(p i - Q m) j‖ := by simp [Real.norm_eq_abs]
        _ ≤ ‖p i - Q m‖ := PiLp.norm_apply_le (p i - Q m) j
        _ = dist (p i) (Q m) := (dist_eq_norm _ _).symm
        _ ≤ 2 := hpQ
    have h0 := abs_le.mp (hcoord 0)
    have h1 := abs_le.mp (hcoord 1)
    exact ⟨(m, bucket4 ((p i) 0 - (Q m) 0 + 2), bucket4 ((p i) 1 - (Q m) 1 + 2)),
      by linarith, by linarith, by linarith, by linarith, rfl, rfl⟩
  -- Define bucket assignment for each position k : Fin L.length using a single choice.
  let tag : Fin L.length → Fin M × Fin 4 × Fin 4 :=
    fun k => (hassign L[k] (hmem _ (List.getElem_mem k.isLt))).choose
  have htag_spec : ∀ k : Fin L.length,
      0 ≤ (p L[k]) 0 - (Q (tag k).1) 0 + 2 ∧ (p L[k]) 0 - (Q (tag k).1) 0 + 2 ≤ 4 ∧
      0 ≤ (p L[k]) 1 - (Q (tag k).1) 1 + 2 ∧ (p L[k]) 1 - (Q (tag k).1) 1 + 2 ≤ 4 ∧
      bucket4 ((p L[k]) 0 - (Q (tag k).1) 0 + 2) = (tag k).2.1 ∧
      bucket4 ((p L[k]) 1 - (Q (tag k).1) 1 + 2) = (tag k).2.2 :=
    fun k => (hassign L[k] (hmem _ (List.getElem_mem k.isLt))).choose_spec
  -- Two positions with the same tag have centers at distance ≤ √2 ≤ 2, hence intersecting disks.
  have htag_inter : ∀ a b : Fin L.length, tag a = tag b →
      (Metric.closedBall (p L[a]) 1 ∩ Metric.closedBall (p L[b]) 1).Nonempty := by
    intro a b hab
    obtain ⟨ha0_lo, ha0_hi, ha1_lo, ha1_hi, hba0, hba1⟩ := htag_spec a
    obtain ⟨hb0_lo, hb0_hi, hb1_lo, hb1_hi, hbb0, hbb1⟩ := htag_spec b
    rw [← hab] at hb0_lo hb0_hi hb1_lo hb1_hi hbb0 hbb1
    have hd0 : |(p L[a]) 0 - (p L[b]) 0| ≤ 1 := by
      have := abs_sub_le_one_of_bucket4_eq ha0_lo ha0_hi hb0_lo hb0_hi (hba0.trans hbb0.symm)
      convert this using 2; ring
    have hd1 : |(p L[a]) 1 - (p L[b]) 1| ≤ 1 := by
      have := abs_sub_le_one_of_bucket4_eq ha1_lo ha1_hi hb1_lo hb1_hi (hba1.trans hbb1.symm)
      convert this using 2; ring
    have hdist_le : dist (p L[a]) (p L[b]) ≤ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      have hsum : ∑ i : Fin 2, ‖(p L[a] - p L[b]) i‖ ^ 2 ≤ 4 := by
        rw [Fin.sum_univ_two]
        have h0 : ‖(p L[a] - p L[b]) 0‖ ≤ 1 := by simpa [Real.norm_eq_abs] using hd0
        have h1 : ‖(p L[a] - p L[b]) 1‖ ≤ 1 := by simpa [Real.norm_eq_abs] using hd1
        nlinarith [norm_nonneg ((p L[a] - p L[b]) 0), norm_nonneg ((p L[a] - p L[b]) 1)]
      calc Real.sqrt (∑ i : Fin 2, ‖(p L[a] - p L[b]) i‖ ^ 2)
          ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hsum
        _ = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact closedBall_inter_nonempty_of_dist_le hdist_le
  -- Each bucket contains at most 2 indices from the chain.
  have hfiber_le : ∀ t : Fin M × Fin 4 × Fin 4,
      (Finset.univ.filter (fun k : Fin L.length => tag k = t)).card ≤ 2 := by
    intro t
    by_contra hgt
    push Not at hgt
    let F := Finset.univ.filter (fun k : Fin L.length => tag k = t)
    have hF_ne : F.Nonempty := Finset.card_pos.mp (Nat.lt_trans (by decide) hgt)
    let a := F.min' hF_ne
    let c := F.max' hF_ne
    have hcard_ge3 : 3 ≤ F.card := hgt
    have hac : (a : ℕ) + 2 ≤ (c : ℕ) := by
      have hle_ac : (a : ℕ) ≤ (c : ℕ) :=
        Finset.min'_le F c (Finset.max'_mem F hF_ne)
      have hsub : F ⊆ Finset.Icc a c := fun x hx =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le F x hx, Finset.le_max' F x hx⟩
      have hIcc_card : (Finset.Icc a c).card = (c : ℕ) - (a : ℕ) + 1 := by
        rw [Fin.card_Icc]; omega
      have := Finset.card_le_card hsub
      omega
    have ha_t : tag a = t := (Finset.mem_filter.mp (Finset.min'_mem F hF_ne)).2
    have hc_t : tag c = t := (Finset.mem_filter.mp (Finset.max'_mem F hF_ne)).2
    have hinter := htag_inter a c (ha_t.trans hc_t.symm)
    have hdj := hdisj a.val c.val hac c.isLt
    exact Set.not_disjoint_iff_nonempty_inter.mpr hinter hdj
  -- Sum over all 16 * M buckets.
  have hcard_bound : L.length ≤ 32 * M := by
    have h1 : Fintype.card (Fin L.length) =
        ∑ t : Fin M × Fin 4 × Fin 4, (Finset.univ.filter (fun k : Fin L.length => tag k = t)).card :=
      Finset.card_eq_sum_card_fiberwise (fun k _ => Finset.mem_univ (tag k))
    have h2 : ∑ t : Fin M × Fin 4 × Fin 4,
        (Finset.univ.filter (fun k : Fin L.length => tag k = t)).card ≤
        ∑ _t : Fin M × Fin 4 × Fin 4, 2 :=
      Finset.sum_le_sum fun t _ => hfiber_le t
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
    simp only [Fintype.card_fin, Fintype.card_prod] at h1 h2
    omega
  exact ⟨L, hne, hhead, hlast, hnodup, hadj, hcard_bound⟩

/-- Global coarse intrinsic-distance upper bound given a uniform single-disk step bound `16`. -/
theorem coarse_intrinsicDist_le_of_disk_step {ι : Type u} {p : ι → Plane}
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (hdisk : ∀ i P Q, P ∈ Metric.closedBall (p i) 1 → Q ∈ Metric.closedBall (p i) 1 →
      twice p P → twice p Q → intrinsicDist p P Q ≤ ENNReal.ofReal 16)
    {A B : Plane} (hA : twice p A) (hB : twice p B) :
    intrinsicDist p A B ≤ ENNReal.ofReal (512 * (dist A B + 2)) := by
  have ⟨i₀, _, _, hAi₀, _⟩ := hA
  have ⟨i₁, _, _, hBi₁, _⟩ := hB
  obtain ⟨L, hne, hhead, hlast, hnodup, hadj, hlen⟩ :=
    exists_short_diskChain hlf hcov A B hAi₀ hBi₁
  -- By induction along the chain, intrinsicDist p A B ≤ ENNReal.ofReal (16 * L.length).
  have hchain_bound : ∀ (M : List ι) (hMne : M ≠ []) (P Q : Plane),
      twice p P → twice p Q →
      P ∈ Metric.closedBall (p (M.head hMne)) 1 →
      Q ∈ Metric.closedBall (p (M.getLast hMne)) 1 →
      M.Nodup →
      (∀ (k : ℕ) (hk : k + 1 < M.length),
        (Metric.closedBall (p M[k]) 1 ∩ Metric.closedBall (p M[k + 1]) 1).Nonempty) →
      intrinsicDist p P Q ≤ ENNReal.ofReal (16 * (M.length : ℝ)) := by
    intro M
    induction M with
    | nil => intro hMne; exact absurd rfl hMne
    | cons i rest ih =>
      intro _ P Q hP hQ hPi hQlast hnd hadjM
      cases rest with
      | nil =>
        have hQi : Q ∈ Metric.closedBall (p i) 1 := by simpa using hQlast
        simpa using hdisk i P Q hPi hQi hP hQ
      | cons j rest' =>
        have hne' : (j :: rest') ≠ [] := List.cons_ne_nil _ _
        have hij_ne : i ≠ j := by
          have := (List.nodup_cons.mp hnd).1
          exact fun heq => this (heq ▸ List.mem_cons_self)
        obtain ⟨x, hxi, hxj⟩ := hadjM 0 (by simp)
        have hx_twice : twice p x := ⟨i, j, hij_ne, hxi, hxj⟩
        have hstep1 : intrinsicDist p P x ≤ ENNReal.ofReal 16 :=
          hdisk i P x hPi hxi hP hx_twice
        have hstep2 : intrinsicDist p x Q ≤ ENNReal.ofReal (16 * ((j :: rest').length : ℝ)) :=
          ih hne' x Q hx_twice hQ (by simpa using hxj) (by simpa using hQlast)
            (List.nodup_cons.mp hnd).2
            (fun k hk => hadjM (k + 1) (by simp only [List.length_cons] at hk ⊢; omega))
        calc intrinsicDist p P Q
            ≤ intrinsicDist p P x + intrinsicDist p x Q := intrinsicDist_triangle P x Q
          _ ≤ ENNReal.ofReal 16 + ENNReal.ofReal (16 * ((j :: rest').length : ℝ)) :=
              add_le_add hstep1 hstep2
          _ = ENNReal.ofReal (16 + 16 * ((j :: rest').length : ℝ)) :=
              (ENNReal.ofReal_add (by norm_num) (by positivity)).symm
          _ = ENNReal.ofReal (16 * ((i :: j :: rest').length : ℝ)) := by
              simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring_nf
  have h1 : intrinsicDist p A B ≤ ENNReal.ofReal (16 * (L.length : ℝ)) :=
    hchain_bound L hne A B hA hB (hhead.symm ▸ hAi₀) (hlast.symm ▸ hBi₁) hnodup hadj
  have h2 : (L.length : ℝ) ≤ 32 * (dist A B + 2) := by
    have hL_real : (L.length : ℝ) ≤ 32 * ((Nat.ceil (dist A B) : ℝ) + 1) := by
      exact_mod_cast hlen
    have hceil : (Nat.ceil (dist A B) : ℝ) < dist A B + 1 := Nat.ceil_lt_add_one dist_nonneg
    linarith
  exact h1.trans (ENNReal.ofReal_le_ofReal (by linarith))

/-- Finiteness of the intrinsic distance between any two doubly covered points. -/
theorem intrinsicDist_ne_top_of_disk_step {ι : Type u} {p : ι → Plane}
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (hdisk : ∀ i P Q, P ∈ Metric.closedBall (p i) 1 → Q ∈ Metric.closedBall (p i) 1 →
      twice p P → twice p Q → intrinsicDist p P Q ≤ ENNReal.ofReal 16)
    {A B : Plane} (hA : twice p A) (hB : twice p B) :
    intrinsicDist p A B ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (coarse_intrinsicDist_le_of_disk_step hlf hcov hdisk hA hB)

/-- Existence of a rectifiable path staying in `twice p` with variation at most
`512 * (dist A B + 2) + ε`. -/
theorem exists_short_path_of_disk_step {ι : Type u} {p : ι → Plane}
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (hdisk : ∀ i P Q, P ∈ Metric.closedBall (p i) 1 → Q ∈ Metric.closedBall (p i) 1 →
      twice p P → twice p Q → intrinsicDist p P Q ≤ ENNReal.ofReal 16)
    {A B : Plane} (hA : twice p A) (hB : twice p B) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : Path A B, (∀ t : unitInterval, twice p (γ t)) ∧
      eVariationOn (fun t : unitInterval => γ t) Set.univ ≤
        ENNReal.ofReal (512 * (dist A B + 2) + ε) :=
  exists_path_of_intrinsicDist_le (by positivity) hε
    (coarse_intrinsicDist_le_of_disk_step hlf hcov hdisk hA hB)

/-- Real-valued intrinsic distance from a base point `A`. -/
noncomputable def uReal {ι : Type u} (p : ι → Plane) (A z : Plane) : ℝ :=
  (intrinsicDist p A z).toReal

/-- Nonnegativity of `uReal`. -/
theorem uReal_nonneg {ι : Type u} (p : ι → Plane) (A z : Plane) :
    0 ≤ uReal p A z :=
  ENNReal.toReal_nonneg

/-- `uReal p A A = 0` for any doubly covered point `A`. -/
theorem uReal_self {ι : Type u} {p : ι → Plane} {A : Plane} (hA : twice p A) :
    uReal p A A = 0 := by
  simp [uReal, intrinsicDist_self hA]

/-- Linear upper bound on `uReal`. -/
theorem uReal_le_of_disk_step {ι : Type u} {p : ι → Plane}
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (hdisk : ∀ i P Q, P ∈ Metric.closedBall (p i) 1 → Q ∈ Metric.closedBall (p i) 1 →
      twice p P → twice p Q → intrinsicDist p P Q ≤ ENNReal.ofReal 16)
    {A B : Plane} (hA : twice p A) (hB : twice p B) :
    uReal p A B ≤ 512 * (dist A B + 2) := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (coarse_intrinsicDist_le_of_disk_step hlf hcov hdisk hA hB)
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  exact h

/-- Triangle inequality for `uReal`. -/
theorem uReal_triangle_of_disk_step {ι : Type u} {p : ι → Plane}
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (hdisk : ∀ i P Q, P ∈ Metric.closedBall (p i) 1 → Q ∈ Metric.closedBall (p i) 1 →
      twice p P → twice p Q → intrinsicDist p P Q ≤ ENNReal.ofReal 16)
    {A B C : Plane} (hA : twice p A) (hB : twice p B) (hC : twice p C) :
    uReal p A C ≤ uReal p A B + uReal p B C := by
  have hAB := intrinsicDist_ne_top_of_disk_step hlf hcov hdisk hA hB
  have hBC := intrinsicDist_ne_top_of_disk_step hlf hcov hdisk hB hC
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hAB, hBC⟩) (intrinsicDist_triangle A B C)
  simpa [uReal, ENNReal.toReal_add hAB hBC] using h

/-- `1`-Lipschitz property of `uReal p A` on any convex subset `S ⊆ twice p`. -/
theorem uReal_lipschitzOnWith_of_convex {ι : Type u} {p : ι → Plane}
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (hdisk : ∀ i P Q, P ∈ Metric.closedBall (p i) 1 → Q ∈ Metric.closedBall (p i) 1 →
      twice p P → twice p Q → intrinsicDist p P Q ≤ ENNReal.ofReal 16)
    {A : Plane} (hA : twice p A) {S : Set Plane}
    (hconv : Convex ℝ S) (hS : ∀ x ∈ S, twice p x) :
    LipschitzOnWith 1 (uReal p A) S := by
  have hstep : ∀ x ∈ S, ∀ y ∈ S, uReal p A x - uReal p A y ≤ dist x y := by
    intro x hx y hy
    have hy_fin := intrinsicDist_ne_top_of_disk_step hlf hcov hdisk hA (hS y hy)
    have hfin : intrinsicDist p A y + ENNReal.ofReal (dist y x) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hy_fin, ENNReal.ofReal_ne_top⟩
    have h := ENNReal.toReal_mono hfin (intrinsicDist_diff_le_dist_of_convex hconv hS hx hy)
    rw [ENNReal.toReal_add hy_fin ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal dist_nonneg, dist_comm y x] at h
    exact sub_le_iff_le_add'.mpr h
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
  exact ⟨by linarith [hstep y hy x hx, dist_comm x y], hstep x hx y hy⟩

end FejesToth
