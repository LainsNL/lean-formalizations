module

public import FejesToth.CountableReference
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Order.Zorn
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Countable Separation, Minimal Blockers, and Single-Piece Non-Blocking

Proves planar separation and single-piece non-blocking without formalizing
the Jordan Curve Theorem or filled hulls:

1. `BlocksPaths A B C`: every continuous path from `A` to `B` hits `C`.
2. `exists_minimal_compact_connected_blocker`: Zorn's lemma + unit-square homotopy
   with `ZMod 2` grid coloring yields a nonempty compact connected blocker `C ⊆ K`.
3. `connectedComponent_hits_frontier` and `connectedComponent_hits_sphere`:
   boundary-bumping lemma via `connectedComponent_eq_iInter_isClopen`.
4. `compact_connected_subset_singlyCovered_single`: recursive boundary bumping
   localizes any nonempty compact connected subset of `singleRegion p` to a single `S_i`.
5. `singlyCovered_not_blocksPaths`: radial + spherical path construction shows no
   subset of a single `S_i` can block paths between points of `twiceRegion p`.
-/

open scoped BigOperators
open Metric Set Topology

namespace FejesToth

/-- A set `C ⊆ ℝ²` blocks paths between `A` and `B` if every continuous path from `A`
to `B` intersects `C`. -/
def BlocksPaths (A B : Plane) (C : Set Plane) : Prop :=
  ∀ γ : Path A B, ∃ t : unitInterval, γ t ∈ C

/-! ### Section 1: Boundary-Bumping Lemma -/

/-- General boundary-bumping lemma in `Plane`: if `C` is compact and connected, `f` is
continuous, `z ∈ C` has `f z < a`, and some `q ∈ C` has `a ≤ f q`, then the connected
component `K` of `z` in `E := C ∩ {x | f x ≤ a}` is nonempty, compact, connected,
contained in `E`, and intersects `{x | f x = a}`. -/
lemma connectedComponent_hits_frontier
    {C : Set Plane} (hC : IsCompact C) (hCconn : IsConnected C)
    {f : Plane → ℝ} (hf : Continuous f)
    {z : Plane} (hz : z ∈ C) {a : ℝ} (hfz : f z < a)
    (hq : ∃ q ∈ C, a ≤ f q) :
    let E : Set Plane := C ∩ {x | f x ≤ a}
    let K : Set Plane := connectedComponentIn E z
    K.Nonempty ∧ IsCompact K ∧ IsConnected K ∧ K ⊆ E ∧ ∃ w ∈ K, f w = a := by
  intro E K
  have hzE : z ∈ E := ⟨hz, le_of_lt hfz⟩
  have hE_closed : IsClosed E := hC.isClosed.inter (isClosed_le hf continuous_const)
  have hE_compact : IsCompact E := hC.of_isClosed_subset hE_closed inter_subset_left
  have hK_nonempty : K.Nonempty := ⟨z, mem_connectedComponentIn hzE⟩
  have hK_sub_E : K ⊆ E := connectedComponentIn_subset E z
  have hK_closed : IsClosed K := by
    have h1 : IsClosed (connectedComponent (⟨z, hzE⟩ : E)) := isClosed_connectedComponent
    have h2 : K = Subtype.val '' connectedComponent (⟨z, hzE⟩ : E) := by
      ext x
      simp [K, connectedComponentIn, hzE]
    rw [h2]
    exact hE_closed.isClosedEmbedding_subtypeVal.isClosedMap _ h1
  have hK_compact : IsCompact K := hE_compact.of_isClosed_subset hK_closed hK_sub_E
  have hK_conn : IsConnected K := ⟨hK_nonempty, isPreconnected_connectedComponentIn⟩
  refine ⟨hK_nonempty, hK_compact, hK_conn, hK_sub_E, ?_⟩
  by_contra hno
  push Not at hno
  have hK_lt : ∀ w ∈ K, f w < a := fun w hw =>
    lt_of_le_of_ne (hK_sub_E hw).2 (hno w hw)
  -- Work inside the compact Hausdorff subtype `E`
  have : CompactSpace E := isCompact_iff_compactSpace.mp hE_compact
  let z' : E := ⟨z, hzE⟩
  let F : Set E := {x : E | f x.1 = a}
  have hF_closed : IsClosed F := isClosed_eq (hf.comp continuous_subtype_val) continuous_const
  have hF_compact : IsCompact F := hF_closed.isCompact
  have hcc_eq : connectedComponent z' = ⋂₀ {U : Set E | IsClopen U ∧ z' ∈ U} := by
    rw [connectedComponent_eq_iInter_isClopen z']
    ext x
    simp
  have hdisj : F ∩ ⋂₀ {U : Set E | IsClopen U ∧ z' ∈ U} = ∅ := by
    rw [← hcc_eq]
    ext x
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hxF hxcc
    have hxK : x.1 ∈ K := by
      have : K = Subtype.val '' connectedComponent z' := by
        ext y; simp [K, connectedComponentIn, hzE, z']
      rw [this]
      exact ⟨x, hxcc, rfl⟩
    exact absurd hxF (ne_of_lt (hK_lt x.1 hxK))
  -- Open cover of compact `F` by complements of clopen neighborhoods of `z'`
  have hcover : F ⊆ ⋃ U : {U : Set E // IsClopen U ∧ z' ∈ U}, U.1ᶜ := by
    intro x hxF
    by_contra hnot
    simp only [mem_iUnion, mem_compl_iff, not_exists, not_not] at hnot
    have hx_inter : x ∈ F ∩ ⋂₀ {U : Set E | IsClopen U ∧ z' ∈ U} := by
      refine ⟨hxF, ?_⟩
      intro U hU
      exact hnot ⟨U, hU⟩
    rw [hdisj] at hx_inter
    exact hx_inter
  have hopen_cov : ∀ U : {U : Set E // IsClopen U ∧ z' ∈ U}, IsOpen (U.1ᶜ) :=
    fun U => U.2.1.isClosed.isOpen_compl
  obtain ⟨t, ht⟩ := hF_compact.elim_finite_subcover
    (fun U : {U : Set E // IsClopen U ∧ z' ∈ U} => U.1ᶜ) hopen_cov hcover
  let V : Set E := ⋂ U ∈ t, U.1
  have hV_clopen : IsClopen V := isClopen_biInter_finset fun U _ => U.2.1
  have hzV : z' ∈ V := mem_biInter fun U _ => U.2.2
  have hV_disj_F : ∀ x ∈ V, f x.1 < a := by
    intro x hxV
    have hx_le : f x.1 ≤ a := x.2.2
    refine lt_of_le_of_ne hx_le ?_
    intro hxe
    have hxF : x ∈ F := hxe
    have hx_cov := ht hxF
    simp only [mem_iUnion, mem_compl_iff] at hx_cov
    obtain ⟨U, hUt, hxnotU⟩ := hx_cov
    exact hxnotU (Set.mem_iInter₂.mp hxV U hUt)
  -- Push `V` to `W ⊆ C` and show `W` is clopen in `C`, nonempty, and proper
  let W : Set Plane := Subtype.val '' V
  have hW_closed : IsClosed W :=
    hE_closed.isClosedEmbedding_subtypeVal.isClosedMap V hV_clopen.isClosed
  have hW_open_in_C : ∃ O : Set Plane, IsOpen O ∧ C ∩ O = W := by
    obtain ⟨O', hO'_open, hO'_eq⟩ := isOpen_induced_iff.mp hV_clopen.isOpen
    refine ⟨O' ∩ {x : Plane | f x < a}, hO'_open.inter (isOpen_lt hf continuous_const), ?_⟩
    ext x
    constructor
    · rintro ⟨hxC, hxO', hxlt⟩
      have hxE : x ∈ E := ⟨hxC, le_of_lt (show f x < a from hxlt)⟩
      have hxV : (⟨x, hxE⟩ : E) ∈ V := by
        rw [← hO'_eq]
        exact hxO'
      exact ⟨⟨x, hxE⟩, hxV, rfl⟩
    · rintro ⟨y, hyV, rfl⟩
      refine ⟨y.2.1, ?_, hV_disj_F y hyV⟩
      have : y ∈ Subtype.val ⁻¹' O' := by rw [hO'_eq]; exact hyV
      exact this
  obtain ⟨O, hO_open, hCO_eq⟩ := hW_open_in_C
  obtain ⟨q, hqC, hqa⟩ := hq
  have hpre : C ⊆ O ∪ Wᶜ := by
    intro x hxC
    by_cases hxW : x ∈ W
    · left; rw [← hCO_eq] at hxW; exact hxW.2
    · right; exact hxW
  have hmeet1 : (C ∩ O).Nonempty := ⟨z, by rw [hCO_eq]; exact ⟨z', hzV, rfl⟩⟩
  have hmeet2 : (C ∩ Wᶜ).Nonempty := by
    refine ⟨q, hqC, ?_⟩
    rintro ⟨y, hyV, hyq⟩
    have := hV_disj_F y hyV
    rw [hyq] at this
    linarith
  obtain ⟨x, hxC, hxO, hxWc⟩ :=
    hCconn.isPreconnected O (Wᶜ) hO_open hW_closed.isOpen_compl hpre hmeet1 hmeet2
  apply hxWc
  rw [← hCO_eq]
  exact ⟨hxC, hxO⟩

/-- Sphere-hitting lemma: if `C` is compact and connected, `z ∈ C`, `ρ > 0`, and
some `q ∈ C` satisfies `ρ < dist q z`, then the connected component `K_z` of `z` in
`C ∩ Metric.closedBall z ρ` is compact, connected, contained in `C ∩ closedBall z ρ`,
and meets the sphere `dist w z = ρ`. -/
theorem connectedComponent_hits_sphere
    {C : Set Plane} (hC : IsCompact C) (hCconn : IsConnected C)
    {z : Plane} (hz : z ∈ C) {ρ : ℝ} (hρ : 0 < ρ)
    (hq : ∃ q ∈ C, ρ < dist q z) :
    let K : Set Plane := connectedComponentIn (C ∩ Metric.closedBall z ρ) z
    K.Nonempty ∧ IsCompact K ∧ IsConnected K ∧
      K ⊆ C ∩ Metric.closedBall z ρ ∧ ∃ w ∈ K, dist w z = ρ := by
  have heq : C ∩ Metric.closedBall z ρ = C ∩ {x : Plane | dist x z ≤ ρ} := by
    ext x; simp [Metric.mem_closedBall]
  obtain ⟨q, hqC, hqρ⟩ := hq
  have h := connectedComponent_hits_frontier hC hCconn
    (f := fun x : Plane => dist x z) (continuous_id.dist continuous_const)
    hz (by simpa [dist_self] using hρ) ⟨q, hqC, le_of_lt hqρ⟩
  simpa only [heq] using h

/-! ### Section 2: Minimal Compact Connected Blocker -/

/-- Helper: if `α, ω : Path A B` avoid `C₀` and `C₁` respectively, where `C = C₀ ∪ C₁`
is a partition into nonempty disjoint compact sets, then `C` cannot block paths from `A` to `B`.
Proof uses the linear homotopy `H(s, t) = (1-t)α(s) + tω(s)` and a `ZMod 2` grid coloring. -/
private lemma not_blocksPaths_of_disjoint_compact_split
    {A B : Plane} {C C₀ C₁ : Set Plane}
    (hC_union : C = C₀ ∪ C₁)
    (hC₀_compact : IsCompact C₀) (hC₁_compact : IsCompact C₁)
    (hdisj : Disjoint C₀ C₁)
    (hC₀_ne : C₀.Nonempty) (hC₁_ne : C₁.Nonempty)
    (hblock : BlocksPaths A B C)
    (α : Path A B) (hα : ∀ s : unitInterval, α s ∉ C₀)
    (ω : Path A B) (hω : ∀ s : unitInterval, ω s ∉ C₁) : False := by
  have hAC : A ∉ C := by
    intro hA
    exact (hC_union ▸ hA).elim (fun h => hα 0 (by simpa using h)) (fun h => hω 0 (by simpa using h))
  have hnot_joined : ¬ JoinedIn (Cᶜ) A B := by
    rintro ⟨γ, hγ⟩
    obtain ⟨t, ht⟩ := hblock γ
    exact hγ t ht
  -- Positive distance between disjoint nonempty compact sets C₀ and C₁
  have hpos_dist : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ C₀, ∀ y ∈ C₁, δ ≤ dist x y := by
    have hcont : ContinuousOn (fun x : Plane => Metric.infDist x C₁) C₀ :=
      (Metric.continuous_infDist_pt C₁).continuousOn
    obtain ⟨x0, hx0, hmin⟩ := hC₀_compact.exists_isMinOn hC₀_ne hcont
    have hnot : x0 ∉ closure C₁ := by
      rw [hC₁_compact.isClosed.closure_eq]
      exact Set.disjoint_left.mp hdisj hx0
    have hd_pos : 0 < Metric.infDist x0 C₁ :=
      (Metric.infDist_pos_iff_notMem_closure hC₁_ne).mp hnot
    exact ⟨Metric.infDist x0 C₁, hd_pos, fun x hx y hy =>
      le_trans (hmin hx) (Metric.infDist_le_dist_of_mem hy)⟩
  obtain ⟨δ, hδ_pos, hδ_sep⟩ := hpos_dist
  -- Linear homotopy H : I × I → Plane
  let H : unitInterval × unitInterval → Plane :=
    fun st => (1 - (st.2 : ℝ)) • α st.1 + (st.2 : ℝ) • ω st.1
  have hH_cont : Continuous H :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
      (α.continuous.comp continuous_fst)).add
    ((continuous_subtype_val.comp continuous_snd).smul
      (ω.continuous.comp continuous_fst))
  have hH_uc : UniformContinuous H :=
    CompactSpace.uniformContinuous_of_continuous hH_cont
  rw [Metric.uniformContinuous_iff] at hH_uc
  obtain ⟨η, hη_pos, hη⟩ := hH_uc δ hδ_pos
  -- Choose grid resolution N ≥ 1 with 1/N < η
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / η)
  let N : ℕ := M + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  have hinv_lt : (1 : ℝ) / N < η := by
    have h1 : 1 / η < (N : ℝ) := lt_of_lt_of_le hM (by push_cast [N]; linarith)
    exact (div_lt_iff₀ hN_pos).mpr (by
      have := (div_lt_iff₀ hη_pos).mp h1
      linarith)
  -- Grid coordinate in unitInterval
  let gp (i : ℕ) : unitInterval :=
    ⟨min ((i : ℝ) / N) 1, ⟨by positivity, min_le_right _ _⟩⟩
  have gp_eq_of_le {i : ℕ} (hi : i ≤ N) : (gp i : ℝ) = (i : ℝ) / N := by
    simp [gp, min_eq_left ((div_le_one hN_pos).mpr (Nat.cast_le.mpr hi))]
  have gp_zero : gp 0 = 0 := by ext; simp [gp]
  have gp_N : gp N = 1 := by
    ext; simp [gp]
  -- Convex combination in unitInterval
  let lerpI (a b t : unitInterval) : unitInterval :=
    ⟨(1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ),
      ⟨by nlinarith [t.2.1, t.2.2, a.2.1, b.2.1],
       by nlinarith [t.2.1, t.2.2, a.2.2, b.2.2]⟩⟩
  have hlerp_cont (a b : unitInterval) : Continuous (lerpI a b) :=
    Continuous.subtype_mk
      (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)) _
  -- Grid coloring by reachability from A in Cᶜ
  let colBool (i j : ℕ) : Bool :=
    @decide (JoinedIn (Cᶜ) A (H (gp i, gp j))) (Classical.propDecidable _)
  let colZ (i j : ℕ) : ZMod 2 := if colBool i j then 1 else 0
  have hcol_left (j : ℕ) : colBool 0 j = true := by
    have hH0 : H (gp 0, gp j) = A := by simp [H, gp_zero]; module
    have hA_refl : JoinedIn (Cᶜ) A A := ⟨Path.refl A, fun _ => hAC⟩
    simp [colBool, hH0, hA_refl]
  have hcol_right (j : ℕ) : colBool N j = false := by
    have hHN : H (gp N, gp j) = B := by simp [H, gp_N]; module
    simp [colBool, hHN, hnot_joined]
  -- If an edge connects differently colored vertices, its image under H meets C
  have edge_hits_C : ∀ {u v : unitInterval × unitInterval},
      (@decide (JoinedIn (Cᶜ) A (H u)) (Classical.propDecidable _)) ≠
      (@decide (JoinedIn (Cᶜ) A (H v)) (Classical.propDecidable _)) →
      ∃ t : unitInterval, H (lerpI u.1 v.1 t, lerpI u.2 v.2 t) ∈ C := by
    intro u v hne
    by_contra hno
    push Not at hno
    let γ : Path (H u) (H v) :=
      { toFun := fun t => H (lerpI u.1 v.1 t, lerpI u.2 v.2 t)
        continuous_toFun := hH_cont.comp ((hlerp_cont u.1 v.1).prodMk (hlerp_cont u.2 v.2))
        source' := by
          have : (lerpI u.1 v.1 0, lerpI u.2 v.2 0) = u := by
            ext <;> simp [lerpI]
          rw [this]
        target' := by
          have : (lerpI u.1 v.1 1, lerpI u.2 v.2 1) = v := by
            ext <;> simp [lerpI]
          rw [this] }
    have hjuv : JoinedIn (Cᶜ) (H u) (H v) := ⟨γ, fun t => hno t⟩
    apply hne
    simp only [decide_eq_decide]
    exact ⟨fun hu => hu.trans hjuv, fun hv => hv.trans hjuv.symm⟩
  -- Cell intersection predicate
  let cellHits (i j : ℕ) (S : Set Plane) : Prop :=
    ∃ s t : unitInterval,
      (gp i : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ (gp (i + 1) : ℝ) ∧
      (gp j : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ (gp (j + 1) : ℝ) ∧
      H (s, t) ∈ S
  have cell_no_both {i j : ℕ} (hi : i < N) (hj : j < N)
      (h0 : cellHits i j C₀) (h1 : cellHits i j C₁) : False := by
    obtain ⟨s0, t0, hs0l, hs0r, ht0l, ht0r, hmem0⟩ := h0
    obtain ⟨s1, t1, hs1l, hs1r, ht1l, ht1r, hmem1⟩ := h1
    have hds : dist s0 s1 < η := by
      change |(s0 : ℝ) - (s1 : ℝ)| < η
      have hlo : (gp i : ℝ) = (i : ℝ) / N := gp_eq_of_le (le_of_lt hi)
      have hhi : (gp (i + 1) : ℝ) = ((i + 1 : ℕ) : ℝ) / N := gp_eq_of_le hi
      have hsub : |(s0 : ℝ) - (s1 : ℝ)| ≤ 1 / N := by
        rw [abs_le]
        have hdiff : ((i : ℝ) + 1) / N - (i : ℝ) / N = 1 / N := by ring
        push_cast at hhi
        constructor <;> linarith
      exact lt_of_le_of_lt hsub hinv_lt
    have hdt : dist t0 t1 < η := by
      change |(t0 : ℝ) - (t1 : ℝ)| < η
      have hlo : (gp j : ℝ) = (j : ℝ) / N := gp_eq_of_le (le_of_lt hj)
      have hhi : (gp (j + 1) : ℝ) = ((j + 1 : ℕ) : ℝ) / N := gp_eq_of_le hj
      have hsub : |(t0 : ℝ) - (t1 : ℝ)| ≤ 1 / N := by
        rw [abs_le]
        have hdiff : ((j : ℝ) + 1) / N - (j : ℝ) / N = 1 / N := by ring
        push_cast at hhi
        constructor <;> linarith
      exact lt_of_le_of_lt hsub hinv_lt
    have hd_prod : dist (s0, t0) (s1, t1) < η := max_lt hds hdt
    have hd_H : dist (H (s0, t0)) (H (s1, t1)) < δ := hη hd_prod
    linarith [hδ_sep _ hmem0 _ hmem1]
  -- Horizontal & vertical edge hit predicates for C₀
  let hEdgeHits0 (i j : ℕ) : Prop :=
    ∃ t : unitInterval, H (lerpI (gp i) (gp (i + 1)) t, gp j) ∈ C₀
  let vEdgeHits0 (i j : ℕ) : Prop :=
    ∃ t : unitInterval, H (gp i, lerpI (gp j) (gp (j + 1)) t) ∈ C₀
  let hE (i j : ℕ) : ZMod 2 :=
    @ite _ (colBool i j ≠ colBool (i + 1) j ∧ hEdgeHits0 i j) (Classical.propDecidable _) 1 0
  let vE (i j : ℕ) : ZMod 2 :=
    @ite _ (colBool i j ≠ colBool i (j + 1) ∧ vEdgeHits0 i j) (Classical.propDecidable _) 1 0
  have zmod2_diff (b1 b2 : Bool) :
      (if b1 ≠ b2 then (1 : ZMod 2) else 0) = (if b1 then 1 else 0) + (if b2 then 1 else 0) := by
    cases b1 <;> cases b2 <;> decide
  have hlerp_self (a t : unitInterval) : lerpI a a t = a := by
    ext; simp only [lerpI]; ring
  -- Cell parity: hE i j + hE i (j+1) + vE i j + vE (i+1) j = 0 in ZMod 2
  have cell_parity {i j : ℕ} (hi : i < N) (hj : j < N) :
      hE i j + hE i (j + 1) + vE i j + vE (i + 1) j = 0 := by
    have hgle_i : (gp i : ℝ) ≤ (gp (i + 1) : ℝ) := by
      rw [gp_eq_of_le (le_of_lt hi), gp_eq_of_le hi]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hN_pos.le
    have hgle_j : (gp j : ℝ) ≤ (gp (j + 1) : ℝ) := by
      rw [gp_eq_of_le (le_of_lt hj), gp_eq_of_le hj]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hN_pos.le
    have h_to_cell_h : ∀ {j' : ℕ}, (j' = j ∨ j' = j + 1) → ∀ {S : Set Plane},
        (∃ t : unitInterval, H (lerpI (gp i) (gp (i + 1)) t, gp j') ∈ S) →
        cellHits i j S := by
      intro j' hj' S ⟨t, ht⟩
      refine ⟨lerpI (gp i) (gp (i + 1)) t, gp j',
        by simp only [lerpI]; nlinarith [t.2.1, t.2.2],
        by simp only [lerpI]; nlinarith [t.2.1, t.2.2], ?_, ?_, ht⟩
      · rcases hj' with rfl | rfl <;> linarith
      · rcases hj' with rfl | rfl <;> linarith
    have h_to_cell_v : ∀ {i' : ℕ}, (i' = i ∨ i' = i + 1) → ∀ {S : Set Plane},
        (∃ t : unitInterval, H (gp i', lerpI (gp j) (gp (j + 1)) t) ∈ S) →
        cellHits i j S := by
      intro i' hi' S ⟨t, ht⟩
      refine ⟨gp i', lerpI (gp j) (gp (j + 1)) t, ?_, ?_,
        by simp only [lerpI]; nlinarith [t.2.1, t.2.2],
        by simp only [lerpI]; nlinarith [t.2.1, t.2.2], ht⟩
      · rcases hi' with rfl | rfl <;> linarith
      · rcases hi' with rfl | rfl <;> linarith
    by_cases hc0 : cellHits i j C₀
    · have hnc1 : ¬ cellHits i j C₁ := fun hc1 => cell_no_both hi hj hc0 hc1
      have hh0_iff : ∀ j', (j' = j ∨ j' = j + 1) →
          colBool i j' ≠ colBool (i + 1) j' → hEdgeHits0 i j' := by
        intro j' hj' hne
        obtain ⟨t, ht⟩ := edge_hits_C hne
        rw [hlerp_self] at ht
        rcases (hC_union ▸ ht) with h0 | h1
        · exact ⟨t, h0⟩
        · exact (hnc1 (h_to_cell_h hj' ⟨t, h1⟩)).elim
      have hv0_iff : ∀ i', (i' = i ∨ i' = i + 1) →
          colBool i' j ≠ colBool i' (j + 1) → vEdgeHits0 i' j := by
        intro i' hi' hne
        obtain ⟨t, ht⟩ := edge_hits_C hne
        rw [hlerp_self] at ht
        rcases (hC_union ▸ ht) with h0 | h1
        · exact ⟨t, h0⟩
        · exact (hnc1 (h_to_cell_v hi' ⟨t, h1⟩)).elim
      have eq1 : hE i j = colZ i j + colZ (i + 1) j := by
        have h : (colBool i j ≠ colBool (i + 1) j ∧ hEdgeHits0 i j) ↔ colBool i j ≠ colBool (i + 1) j :=
          ⟨fun x => x.1, fun x => ⟨x, hh0_iff j (Or.inl rfl) x⟩⟩
        simp only [hE, h, colZ, ← zmod2_diff]
      have eq2 : hE i (j + 1) = colZ i (j + 1) + colZ (i + 1) (j + 1) := by
        have h : (colBool i (j + 1) ≠ colBool (i + 1) (j + 1) ∧ hEdgeHits0 i (j + 1)) ↔
            colBool i (j + 1) ≠ colBool (i + 1) (j + 1) :=
          ⟨fun x => x.1, fun x => ⟨x, hh0_iff (j + 1) (Or.inr rfl) x⟩⟩
        simp only [hE, h, colZ, ← zmod2_diff]
      have eq3 : vE i j = colZ i j + colZ i (j + 1) := by
        have h : (colBool i j ≠ colBool i (j + 1) ∧ vEdgeHits0 i j) ↔ colBool i j ≠ colBool i (j + 1) :=
          ⟨fun x => x.1, fun x => ⟨x, hv0_iff i (Or.inl rfl) x⟩⟩
        simp only [vE, h, colZ, ← zmod2_diff]
      have eq4 : vE (i + 1) j = colZ (i + 1) j + colZ (i + 1) (j + 1) := by
        have h : (colBool (i + 1) j ≠ colBool (i + 1) (j + 1) ∧ vEdgeHits0 (i + 1) j) ↔
            colBool (i + 1) j ≠ colBool (i + 1) (j + 1) :=
          ⟨fun x => x.1, fun x => ⟨x, hv0_iff (i + 1) (Or.inr rfl) x⟩⟩
        simp only [vE, h, colZ, ← zmod2_diff]
      rw [eq1, eq2, eq3, eq4]
      have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
      calc (colZ i j + colZ (i + 1) j) + (colZ i (j + 1) + colZ (i + 1) (j + 1)) +
           (colZ i j + colZ i (j + 1)) + (colZ (i + 1) j + colZ (i + 1) (j + 1))
          = (colZ i j + colZ i j) + (colZ (i + 1) j + colZ (i + 1) j) +
            (colZ i (j + 1) + colZ i (j + 1)) + (colZ (i + 1) (j + 1) + colZ (i + 1) (j + 1)) := by ring
        _ = 0 := by simp [h2]
    · have e1 : hE i j = 0 := by
        simp only [hE, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
        exact fun _ h => hc0 (h_to_cell_h (Or.inl rfl) h)
      have e2 : hE i (j + 1) = 0 := by
        simp only [hE, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
        exact fun _ h => hc0 (h_to_cell_h (Or.inr rfl) h)
      have e3 : vE i j = 0 := by
        simp only [vE, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
        exact fun _ h => hc0 (h_to_cell_v (Or.inl rfl) h)
      have e4 : vE (i + 1) j = 0 := by
        simp only [vE, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
        exact fun _ h => hc0 (h_to_cell_v (Or.inr rfl) h)
      simp [e1, e2, e3, e4]
  -- Telescoping sum lemma in ZMod 2
  have telescope_zmod2 : ∀ (f : ℕ → ZMod 2) (n : ℕ),
      ∑ k ∈ Finset.range n, (f k + f (k + 1)) = f 0 + f n := by
    intro f n
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
      exact (h2 (f 0)).symm
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
      calc (f 0 + f n) + (f n + f (n + 1)) = f 0 + (f n + f n) + f (n + 1) := by ring
        _ = f 0 + f (n + 1) := by simp [h2]
  -- Sum cell_parity over all i, j ∈ range N
  have htotal_zero : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      (hE i j + hE i (j + 1) + vE i j + vE (i + 1) j) = 0 := by
    apply Finset.sum_eq_zero; intro i hi
    apply Finset.sum_eq_zero; intro j hj
    exact cell_parity (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  have hsplit : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      (hE i j + hE i (j + 1) + vE i j + vE (i + 1) j) =
      (∑ i ∈ Finset.range N, (hE i 0 + hE i N)) +
      (∑ j ∈ Finset.range N, (vE 0 j + vE N j)) := by
    have hassoc : ∀ i j,
        hE i j + hE i (j + 1) + vE i j + vE (i + 1) j =
        (hE i j + hE i (j + 1)) + (vE i j + vE (i + 1) j) := fun i j => by ring
    simp_rw [hassoc, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_add_distrib]; exact telescope_zmod2 (hE i) N
    · rw [Finset.sum_comm (f := fun i j => vE i j),
          Finset.sum_comm (f := fun i j => vE (i + 1) j),
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      rw [← Finset.sum_add_distrib]; exact telescope_zmod2 (fun i => vE i j) N
  have hv_left : ∀ j, vE 0 j = 0 := fun j => by simp [vE, hcol_left]
  have hv_right : ∀ j, vE N j = 0 := fun j => by simp [vE, hcol_right]
  have hh_bot : ∀ i, hE i 0 = 0 := by
    intro i
    simp only [hE, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
    intro _ ⟨t, ht⟩
    have : H (lerpI (gp i) (gp (i + 1)) t, gp 0) = α (lerpI (gp i) (gp (i + 1)) t) := by
      simp [H, gp_zero]
    rw [this] at ht
    exact hα _ ht
  have hh_top : ∀ i, hE i N = colZ i N + colZ (i + 1) N := by
    intro i
    have hiff : (colBool i N ≠ colBool (i + 1) N ∧ hEdgeHits0 i N) ↔ colBool i N ≠ colBool (i + 1) N := by
      refine ⟨fun x => x.1, fun hne => ⟨hne, ?_⟩⟩
      obtain ⟨t, ht⟩ := edge_hits_C hne
      rw [hlerp_self] at ht
      rcases (hC_union ▸ ht) with h0 | h1
      · exact ⟨t, h0⟩
      · exfalso
        have : H (lerpI (gp i) (gp (i + 1)) t, gp N) = ω (lerpI (gp i) (gp (i + 1)) t) := by
          simp [H, gp_N]
        rw [this] at h1
        exact hω _ h1
    simp only [hE, hiff, colZ, ← zmod2_diff]
  have htotal_one : ∑ i ∈ Finset.range N, (hE i 0 + hE i N) +
      ∑ j ∈ Finset.range N, (vE 0 j + vE N j) = 1 := by
    simp_rw [hv_left, hv_right, add_zero, Finset.sum_const_zero, add_zero,
      hh_bot, zero_add, hh_top]
    rw [telescope_zmod2 (fun i => colZ i N) N]
    simp [colZ, hcol_left, hcol_right]
  rw [hsplit, htotal_one] at htotal_zero
  exact one_ne_zero htotal_zero

/-- Minimal Compact Connected Blocker Theorem: given a compact set `K` blocking all
continuous paths from `A` to `B`, there exists a nonempty compact connected subset
`C ⊆ K` that also blocks all paths from `A` to `B`. -/
theorem exists_minimal_compact_connected_blocker
    {A B : Plane} {K : Set Plane}
    (hK : IsCompact K) (hblock : BlocksPaths A B K) :
    ∃ C : Set Plane, C ⊆ K ∧ C.Nonempty ∧ IsCompact C ∧ IsConnected C ∧ BlocksPaths A B C := by
  let 𝒮 : Set (Set Plane) := {D : Set Plane | D ⊆ K ∧ IsCompact D ∧ BlocksPaths A B D}
  have hK_mem : K ∈ 𝒮 := ⟨Subset.rfl, hK, hblock⟩
  have hchain : ∀ c ⊆ 𝒮, IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb ∈ 𝒮, ∀ D ∈ c, lb ⊆ D := by
    intro c hcS hc_chain hc_ne
    let D₀ : Set Plane := ⋂₀ c
    have hD₀_sub : ∀ D ∈ c, D₀ ⊆ D := fun D hD => sInter_subset_of_mem hD
    obtain ⟨D₁, hD₁c⟩ := hc_ne
    have hD₀_sub_K : D₀ ⊆ K := (hD₀_sub D₁ hD₁c).trans (hcS hD₁c).1
    have hD₀_closed : IsClosed D₀ := isClosed_sInter fun D hD => (hcS hD).2.1.isClosed
    have hD₀_compact : IsCompact D₀ := hK.of_isClosed_subset hD₀_closed hD₀_sub_K
    have hD₀_block : BlocksPaths A B D₀ := by
      intro γ
      let R : Set Plane := Set.range γ
      have hR_compact : IsCompact R := isCompact_range γ.continuous
      let fam : c → Set Plane := fun D => D.1 ∩ R
      have : Nonempty c := ⟨⟨D₁, hD₁c⟩⟩
      have hfam_closed : ∀ D : c, IsClosed (fam D) :=
        fun D => (hcS D.2).2.1.isClosed.inter hR_compact.isClosed
      have hfam_compact : ∀ D : c, IsCompact (fam D) :=
        fun D => hR_compact.of_isClosed_subset (hfam_closed D) inter_subset_right
      have hfam_ne : ∀ D : c, (fam D).Nonempty := by
        intro D
        obtain ⟨t, ht⟩ := (hcS D.2).2.2 γ
        exact ⟨γ t, ht, ⟨t, rfl⟩⟩
      have hfam_dir : Directed (· ⊇ ·) fam := by
        intro D E
        rcases hc_chain.total D.2 E.2 with hDE | hED
        · exact ⟨D, Subset.rfl, inter_subset_inter_left R hDE⟩
        · exact ⟨E, inter_subset_inter_left R hED, Subset.rfl⟩
      obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        fam hfam_dir hfam_ne hfam_compact hfam_closed
      simp only [mem_iInter, fam, mem_inter_iff] at hx
      obtain ⟨t, rfl⟩ := (hx ⟨D₁, hD₁c⟩).2
      exact ⟨t, fun D hD => (hx ⟨D, hD⟩).1⟩
    exact ⟨D₀, ⟨hD₀_sub_K, hD₀_compact, hD₀_block⟩, hD₀_sub⟩
  obtain ⟨C, hC_sub, hCmin⟩ := zorn_superset_nonempty 𝒮 hchain K hK_mem
  have hCS : C ∈ 𝒮 := hCmin.prop
  have hC_compact : IsCompact C := hCS.2.1
  have hC_block : BlocksPaths A B C := hCS.2.2
  have hC_ne : C.Nonempty := by
    let seg : Path A B :=
      { toFun := fun t => (1 - (t : ℝ)) • A + (t : ℝ) • B
        continuous_toFun := ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
          (continuous_subtype_val.smul continuous_const)
        source' := by simp
        target' := by simp }
    obtain ⟨t, ht⟩ := hC_block seg
    exact ⟨seg t, ht⟩
  have hC_conn : IsConnected C := by
    refine ⟨hC_ne, ?_⟩
    by_contra hnot
    unfold IsPreconnected at hnot
    push Not at hnot
    obtain ⟨U, V, hU_open, hV_open, hsub_UV, hCU_ne, hCV_ne, hno_inter⟩ := hnot
    have hnot_both : ∀ x, x ∈ C → x ∈ U → x ∈ V → False := fun x hxC hxU hxV => by
      have : x ∈ C ∩ (U ∩ V) := ⟨hxC, hxU, hxV⟩
      rw [hno_inter] at this
      exact this
    let C₀ : Set Plane := C \ V
    let C₁ : Set Plane := C \ U
    have hC_union : C = C₀ ∪ C₁ := by
      ext x; constructor
      · intro hx
        rcases hsub_UV hx with hU | hV
        · left; exact ⟨hx, fun hV => hnot_both x hx hU hV⟩
        · right; exact ⟨hx, fun hU => hnot_both x hx hU hV⟩
      · rintro (h | h) <;> exact h.1
    have hC₀_compact : IsCompact C₀ := hC_compact.of_isClosed_subset
      (hC_compact.isClosed.sdiff hV_open) sdiff_subset
    have hC₁_compact : IsCompact C₁ := hC_compact.of_isClosed_subset
      (hC_compact.isClosed.sdiff hU_open) sdiff_subset
    have hC₀_ne : C₀.Nonempty := by
      obtain ⟨x, hxC, hxU⟩ := hCU_ne
      exact ⟨x, hxC, fun hxV => hnot_both x hxC hxU hxV⟩
    have hC₁_ne : C₁.Nonempty := by
      obtain ⟨x, hxC, hxV⟩ := hCV_ne
      exact ⟨x, hxC, fun hxU => hnot_both x hxC hxU hxV⟩
    have hdisj : Disjoint C₀ C₁ := by
      rw [Set.disjoint_left]
      intro x hx0 hx1
      rcases hsub_UV hx0.1 with hU | hV
      · exact hx1.2 hU
      · exact hx0.2 hV
    have hC₀_not_block : ¬ BlocksPaths A B C₀ := by
      intro hb
      have hmem : C₀ ∈ 𝒮 := ⟨sdiff_subset.trans hC_sub, hC₀_compact, hb⟩
      have heq : C₀ = C := hCmin.eq_of_subset hmem sdiff_subset
      obtain ⟨x, hx⟩ := hC₁_ne
      exact Set.disjoint_left.mp hdisj (heq ▸ hx.1) hx
    have hC₁_not_block : ¬ BlocksPaths A B C₁ := by
      intro hb
      have hmem : C₁ ∈ 𝒮 := ⟨sdiff_subset.trans hC_sub, hC₁_compact, hb⟩
      have heq : C₁ = C := hCmin.eq_of_subset hmem sdiff_subset
      obtain ⟨x, hx⟩ := hC₀_ne
      exact Set.disjoint_left.mp hdisj hx (heq ▸ hx.1)
    unfold BlocksPaths at hC₀_not_block hC₁_not_block
    push Not at hC₀_not_block hC₁_not_block
    obtain ⟨α, hα⟩ := hC₀_not_block
    obtain ⟨ω, hω⟩ := hC₁_not_block
    exact not_blocksPaths_of_disjoint_compact_split
      hC_union hC₀_compact hC₁_compact hdisj hC₀_ne hC₁_ne hC_block α hα ω hω
  exact ⟨C, hC_sub, hC_ne, hC_compact, hC_conn, hC_block⟩

/-! ### Section 3: Single-Piece Localization and Non-Blocking -/

/-- Elementary trig-free proof that any two points on a circle of radius `R > 0` in `Plane`
are joined by a continuous path lying on the circle (via projected chord, plus a 90°-rotated
midpoint in the antipodal case). -/
private lemma joinedIn_sphere_plane {c : Plane} {R : ℝ} (hR : 0 < R)
    {a b : Plane} (ha : a ∈ Metric.sphere c R) (hb : b ∈ Metric.sphere c R) :
    JoinedIn (Metric.sphere c R) a b := by
  have ha_norm : ‖a - c‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using ha
  have hb_norm : ‖b - c‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hb
  -- Non-antipodal case: project straight segment onto sphere
  have non_antipodal : ∀ x y : Plane,
      ‖x - c‖ = R → ‖y - c‖ = R → (x - c) + (y - c) ≠ 0 →
      JoinedIn (Metric.sphere c R) x y := by
    intro x y hx hy hsum
    let w : unitInterval → Plane := fun t => (1 - (t : ℝ)) • (x - c) + (t : ℝ) • (y - c)
    have hw_cont : Continuous w :=
      ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)
    have hw_ne : ∀ t : unitInterval, w t ≠ 0 := by
      intro t h0
      have heq : (1 - (t : ℝ)) • (x - c) = -((t : ℝ) • (y - c)) :=
        eq_neg_of_add_eq_zero_left h0
      have hnorms : (1 - (t : ℝ)) * R = (t : ℝ) * R := by
        have := congrArg norm heq
        rw [norm_neg, norm_smul, norm_smul,
          Real.norm_of_nonneg (sub_nonneg.mpr t.2.2),
          Real.norm_of_nonneg t.2.1, hx, hy] at this
        exact this
      have ht_half : (t : ℝ) = 1 / 2 := by nlinarith
      dsimp only [w] at h0
      rw [ht_half] at h0
      have : (1 / 2 : ℝ) • ((x - c) + (y - c)) = 0 := by
        rw [smul_add]; convert h0 using 2; norm_num
      exact hsum ((smul_eq_zero.mp this).resolve_left (by norm_num))
    let f : unitInterval → Plane := fun t => c + (R / ‖w t‖) • w t
    have hf_cont : Continuous f :=
      continuous_const.add
        ((continuous_const.div hw_cont.norm fun t => norm_ne_zero_iff.mpr (hw_ne t)).smul hw_cont)
    let γ : Path x y :=
      { toFun := f
        continuous_toFun := hf_cont
        source' := by
          simp only [f, w, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero, hx,
            div_self hR.ne']
          module
        target' := by
          simp only [f, w, Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add, hy,
            div_self hR.ne']
          module }
    refine ⟨γ, fun t => ?_⟩
    change dist (c + (R / ‖w t‖) • w t) c = R
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (div_nonneg hR.le (norm_nonneg _)),
      div_mul_cancel₀ R (norm_ne_zero_iff.mpr (hw_ne t))]
  by_cases hsum : (a - c) + (b - c) ≠ 0
  · exact non_antipodal a b ha_norm hb_norm hsum
  · push Not at hsum
    -- Antipodal: pick 90°-rotated midpoint m
    let u : Plane := a - c
    let v : Plane := WithLp.toLp 2 ![-(u 1), u 0]
    let m : Plane := c + v
    have hnorm_sq : ∀ z : Plane, ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
      intro z
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    have hv_norm : ‖m - c‖ = R := by
      have hm : m - c = v := add_sub_cancel_left c v
      rw [hm]
      have hsq : ‖v‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [hnorm_sq v, hnorm_sq u]
        simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      have : ‖v‖ = ‖u‖ := by nlinarith [norm_nonneg v, norm_nonneg u]
      rw [this, ha_norm]
    have hsum1 : (a - c) + (m - c) ≠ 0 := by
      intro h0
      have : u + v = 0 := by simpa [u, m] using h0
      have h00 : u 0 - u 1 = 0 := by
        have := congrArg (fun z : Plane => z 0) this
        simpa [v, sub_eq_add_neg] using this
      have h01 : u 1 + u 0 = 0 := by
        have := congrArg (fun z : Plane => z 1) this
        simpa [v] using this
      have hu0 : u 0 = 0 := by linarith
      have hu1 : u 1 = 0 := by linarith
      have : ‖u‖ ^ 2 = 0 := by rw [hnorm_sq]; simp [hu0, hu1]
      rw [ha_norm] at this
      nlinarith
    have hsum2 : (m - c) + (b - c) ≠ 0 := by
      intro h0
      have hbc : b - c = -u := eq_neg_of_add_eq_zero_right hsum
      have : v - u = 0 := by simpa [m, hbc, sub_eq_add_neg] using h0
      have h00 : -u 1 - u 0 = 0 := by
        have := congrArg (fun z : Plane => z 0) this
        simpa [v] using this
      have h01 : u 0 - u 1 = 0 := by
        have := congrArg (fun z : Plane => z 1) this
        simpa [v] using this
      have hu0 : u 0 = 0 := by linarith
      have hu1 : u 1 = 0 := by linarith
      have : ‖u‖ ^ 2 = 0 := by rw [hnorm_sq]; simp [hu0, hu1]
      rw [ha_norm] at this
      nlinarith
    exact (non_antipodal a m ha_norm hv_norm hsum1).trans
      (non_antipodal m b hv_norm hb_norm hsum2)

/-- Single-Piece Localization: for any countable covering `(p, hcov)` of `ℝ²` by
closed unit disks, any nonempty compact connected set `C ⊆ singleRegion p` is contained
in `{x | singlyCovered p i x}` for some single index `i : ℕ`. -/
theorem compact_connected_subset_singlyCovered_single
    (p : ℕ → Plane)
    (hcov : ∀ x : Plane, ∃ i : ℕ, x ∈ Metric.closedBall (p i) 1)
    {C : Set Plane} (hC_compact : IsCompact C) (hC_conn : IsConnected C)
    (hC_sub : C ⊆ singleRegion p) :
    ∃ i : ℕ, C ⊆ {x : Plane | singlyCovered p i x} := by
  let F : ℕ → Set Plane := fun n => C ∩ Metric.closedBall (p n) 1
  have hF_cover : C ⊆ ⋃ n : ℕ, F n := by
    intro x hx
    obtain ⟨i, hi⟩ := hcov x
    exact mem_iUnion.mpr ⟨i, hx, hi⟩
  have hF_disj : ∀ m n : ℕ, m ≠ n → Disjoint (F m) (F n) := by
    intro m n hmn
    rw [Set.disjoint_left]
    intro x hxm hxn
    have htw : twice p x := ⟨m, n, hmn, hxm.2, hxn.2⟩
    exact hC_sub hxm.1 htw
  have hstep : ∀ (n : ℕ) (P : Set Plane),
      P ⊆ C → IsCompact P → IsConnected P →
      (∃ j k : ℕ, j ≠ k ∧ (P ∩ F j).Nonempty ∧ (P ∩ F k).Nonempty) →
      ∃ P' : Set Plane, P' ⊆ P ∧ IsCompact P' ∧ IsConnected P' ∧
        Disjoint P' (F n) ∧
        (∃ j k : ℕ, j ≠ k ∧ (P' ∩ F j).Nonempty ∧ (P' ∩ F k).Nonempty) := by
    intro n P hPC hP_compact hP_conn ⟨j₀, k₀, hjk₀, hj₀_ne, hk₀_ne⟩
    by_cases hPn : (P ∩ F n).Nonempty
    · have ⟨j, hjn, hj_ne⟩ : ∃ j : ℕ, j ≠ n ∧ (P ∩ F j).Nonempty := by
        by_cases hj0n : j₀ = n
        · exact ⟨k₀, fun h => hjk₀ (hj0n.trans h.symm), hk₀_ne⟩
        · exact ⟨j₀, hj0n, hj₀_ne⟩
      have hPn_compact : IsCompact (P ∩ F n) :=
        hP_compact.inter_right (hC_compact.isClosed.inter Metric.isClosed_closedBall)
      have hPj_compact : IsCompact (P ∩ F j) :=
        hP_compact.inter_right (hC_compact.isClosed.inter Metric.isClosed_closedBall)
      have hdisj_jn : Disjoint (P ∩ F j) (P ∩ F n) :=
        (hF_disj j n hjn).mono inter_subset_right inter_subset_right
      let g : Plane → ℝ := fun y => Metric.infDist y (P ∩ F n)
      have hg_cont : Continuous g := Metric.continuous_infDist_pt (P ∩ F n)
      have hg_pos : ∀ y ∈ P ∩ F j, 0 < g y := by
        intro y hy
        have hnot : y ∉ closure (P ∩ F n) := by
          rw [hPn_compact.isClosed.closure_eq]
          exact Set.disjoint_left.mp hdisj_jn hy
        exact (Metric.infDist_pos_iff_notMem_closure hPn).mp hnot
      obtain ⟨y0, hy0, hmin⟩ := hPj_compact.exists_isMinOn hj_ne hg_cont.continuousOn
      let m : ℝ := g y0
      have hm_pos : 0 < m := hg_pos y0 hy0
      let a : ℝ := m / 2
      have ha_pos : 0 < a := half_pos hm_pos
      have hfy0 : (fun x => -g x) y0 < -a := by
        show -g y0 < -(g y0 / 2); linarith
      obtain ⟨q, hq⟩ := hPn
      have hfq : -a ≤ (fun x => -g x) q := by
        change -a ≤ -g q
        have : g q = 0 := Metric.infDist_zero_of_mem hq
        linarith
      obtain ⟨_, hK_compact, hK_conn, hK_sub, w, hwK, hgw⟩ :=
        connectedComponent_hits_frontier hP_compact hP_conn (f := fun x => -g x)
          hg_cont.neg hy0.1 hfy0 ⟨q, hq.1, hfq⟩
      have hw_g : g w = a := by
        change -g w = -a at hgw; linarith
      let K : Set Plane := connectedComponentIn (P ∩ {x | -g x ≤ -a}) y0
      have hK_sub_P : K ⊆ P := hK_sub.trans inter_subset_left
      have hK_disj_Fn : Disjoint K (F n) := by
        rw [Set.disjoint_left]
        intro x hxK hxFn
        have hgx_ge : a ≤ g x := by
          have : -g x ≤ -a := (hK_sub hxK).2
          linarith
        have hgx_zero : g x = 0 := Metric.infDist_zero_of_mem ⟨hK_sub_P hxK, hxFn⟩
        linarith
      have hw_mem_P : w ∈ P := hK_sub_P hwK
      obtain ⟨k, hwk⟩ := mem_iUnion.mp (hF_cover (hPC hw_mem_P))
      have hkj : k ≠ j := by
        intro h; subst h
        have : m ≤ g w := hmin ⟨hw_mem_P, hwk⟩
        linarith
      exact ⟨K, hK_sub_P, hK_compact, hK_conn, hK_disj_Fn,
        ⟨j, k, hkj.symm, ⟨y0, mem_connectedComponentIn ⟨hy0.1, le_of_lt hfy0⟩, hy0.2⟩,
          ⟨w, hwK, hwk⟩⟩⟩
    · have hdisj : Disjoint P (F n) :=
        Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hPn)
      exact ⟨P, Subset.rfl, hP_compact, hP_conn, hdisj, ⟨j₀, k₀, hjk₀, hj₀_ne, hk₀_ne⟩⟩
  by_contra hno
  have htwo : ∃ j k : ℕ, j ≠ k ∧ (C ∩ F j).Nonempty ∧ (C ∩ F k).Nonempty := by
    obtain ⟨x0, hx0⟩ := hC_conn.nonempty
    obtain ⟨j, hxj⟩ := mem_iUnion.mp (hF_cover hx0)
    have hnot_sub : ¬ C ⊆ {x : Plane | singlyCovered p j x} := fun h => hno ⟨j, h⟩
    obtain ⟨x1, hx1C, hx1_not⟩ := Set.not_subset.mp hnot_sub
    obtain ⟨k, hxk⟩ := mem_iUnion.mp (hF_cover hx1C)
    have hkj : k ≠ j := by
      intro h; subst h
      apply hx1_not
      refine ⟨hxk.2, fun m hmj hxm => hC_sub hx1C ⟨m, k, hmj, hxm, hxk.2⟩⟩
    exact ⟨j, k, hkj.symm, ⟨x0, hx0, hxj⟩, ⟨x1, hx1C, hxk⟩⟩
  let Good (P : Set Plane) : Prop :=
    P ⊆ C ∧ IsCompact P ∧ IsConnected P ∧
      ∃ j k : ℕ, j ≠ k ∧ (P ∩ F j).Nonempty ∧ (P ∩ F k).Nonempty
  let seq : ℕ → {P : Set Plane // Good P} :=
    Nat.rec ⟨C, Subset.rfl, hC_compact, hC_conn, htwo⟩ fun n cur =>
      let ex := hstep n cur.1 cur.2.1 cur.2.2.1 cur.2.2.2.1 cur.2.2.2.2
      ⟨Classical.choose ex,
        let h := Classical.choose_spec ex
        ⟨h.1.trans cur.2.1, h.2.1, h.2.2.1, h.2.2.2.2⟩⟩
  have hanti : ∀ n : ℕ, (seq (n + 1)).1 ⊆ (seq n).1 := fun n =>
    (Classical.choose_spec (hstep n (seq n).1 (seq n).2.1 (seq n).2.2.1 (seq n).2.2.2.1 (seq n).2.2.2.2)).1
  have havoid : ∀ n : ℕ, Disjoint (seq (n + 1)).1 (F n) := fun n =>
    (Classical.choose_spec (hstep n (seq n).1 (seq n).2.1 (seq n).2.2.1 (seq n).2.2.2.1 (seq n).2.2.2.2)).2.2.2.1
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => (seq n).1) hanti (fun n => (seq n).2.2.2.1.nonempty)
    (seq 0).2.2.1 (fun n => (seq n).2.2.1.isClosed)
  have hyC : y ∈ C := mem_iInter.mp hy 0
  obtain ⟨n, hyn⟩ := mem_iUnion.mp (hF_cover hyC)
  exact Set.disjoint_left.mp (havoid n) (mem_iInter.mp hy (n + 1)) hyn

/-- Non-Blocking Theorem: for any countable covering `p`, index `i : ℕ`, set
`C ⊆ {x | singlyCovered p i x}`, and `A, B ∈ twiceRegion p`, `C` does NOT block paths
from `A` to `B`. -/
theorem singlyCovered_not_blocksPaths
    (p : ℕ → Plane) (i : ℕ)
    {C : Set Plane} (hC : C ⊆ {x : Plane | singlyCovered p i x})
    {A B : Plane} (hA : A ∈ twiceRegion p) (hB : B ∈ twiceRegion p) :
    ¬ BlocksPaths A B C := by
  intro hblock
  by_cases hCne : C.Nonempty
  · obtain ⟨c₀, hc₀⟩ := hCne
    have hc₀_s : singlyCovered p i c₀ := hC hc₀
    have hD_disj_C : ∀ j : ℕ, j ≠ i → Disjoint (Metric.closedBall (p j) 1) C := by
      intro j hji
      rw [Set.disjoint_left]
      intro x hxD hxC
      exact (hC hxC).2 j hji hxD
    have witness : ∀ x ∈ twiceRegion p, ∃ j : ℕ, j ≠ i ∧ x ∈ Metric.closedBall (p j) 1 := by
      intro x ⟨k, l, hkl, hxk, hxl⟩
      by_cases hki : k = i
      · exact ⟨l, fun h => hkl (hki.trans h.symm), hxl⟩
      · exact ⟨k, hki, hxk⟩
    obtain ⟨jA, hjA_ne, hA_mem⟩ := witness A hA
    obtain ⟨jB, hjB_ne, hB_mem⟩ := witness B hB
    have hne_center : ∀ j : ℕ, j ≠ i → p j ≠ p i := by
      intro j hji heq
      have : c₀ ∈ Metric.closedBall (p j) 1 := heq ▸ hc₀_s.1
      exact hc₀_s.2 j hji this
    -- Straight segment inside a closed ball stays in that ball
    have seg_in_ball : ∀ (c x y : Plane),
        x ∈ Metric.closedBall c 1 → y ∈ Metric.closedBall c 1 →
        JoinedIn (Metric.closedBall c 1) x y := by
      intro c x y hx hy
      let σ : Path x y :=
        { toFun := fun t => (1 - (t : ℝ)) • x + (t : ℝ) • y
          continuous_toFun :=
            ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
              (continuous_subtype_val.smul continuous_const)
          source' := by simp
          target' := by simp }
      refine ⟨σ, fun t => ?_⟩
      change dist ((1 - (t : ℝ)) • x + (t : ℝ) • y) c ≤ 1
      have hsub : (1 - (t : ℝ)) • x + (t : ℝ) • y - c =
          (1 - (t : ℝ)) • (x - c) + (t : ℝ) • (y - c) := by module
      rw [dist_eq_norm, hsub]
      have hx' : ‖x - c‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      have hy' : ‖y - c‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
      calc ‖(1 - (t : ℝ)) • (x - c) + (t : ℝ) • (y - c)‖
          ≤ ‖(1 - (t : ℝ)) • (x - c)‖ + ‖(t : ℝ) • (y - c)‖ := norm_add_le _ _
        _ = (1 - (t : ℝ)) * ‖x - c‖ + (t : ℝ) * ‖y - c‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2),
            Real.norm_of_nonneg t.2.1]
        _ ≤ (1 - (t : ℝ)) * 1 + (t : ℝ) * 1 := by
          nlinarith [t.2.1, t.2.2]
        _ = 1 := by ring
    -- Exit point q_j ∈ D_j strictly outside D_i
    have exit_point : ∀ j : ℕ, j ≠ i →
        ∃ q : Plane, q ∈ Metric.closedBall (p j) 1 ∧ 1 < dist q (p i) := by
      intro j hji
      have hpos : 0 < ‖p j - p i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne_center j hji))
      let u : Plane := (‖p j - p i‖)⁻¹ • (p j - p i)
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
      let q : Plane := p j + u
      refine ⟨q, ?_, ?_⟩
      · simp [Metric.mem_closedBall, dist_eq_norm, q, hu_norm]
      · have hq_sub : q - p i = (1 + (‖p j - p i‖)⁻¹) • (p j - p i) := by
          simp only [q, u]; module
        rw [dist_eq_norm, hq_sub, norm_smul,
          Real.norm_of_nonneg (by positivity : 0 ≤ 1 + (‖p j - p i‖)⁻¹)]
        have : (1 + (‖p j - p i‖)⁻¹) * ‖p j - p i‖ = ‖p j - p i‖ + 1 := by
          field_simp [hpos.ne']
        linarith
    obtain ⟨qA, hqA_mem, hqA_out⟩ := exit_point jA hjA_ne
    obtain ⟨qB, hqB_mem, hqB_out⟩ := exit_point jB hjB_ne
    have hJ1 : JoinedIn (Cᶜ) A qA :=
      (seg_in_ball (p jA) A qA hA_mem hqA_mem).mono
        fun x hx => Set.disjoint_left.mp (hD_disj_C jA hjA_ne) hx
    have hJ5 : JoinedIn (Cᶜ) qB B :=
      (seg_in_ball (p jB) qB B hqB_mem hB_mem).mono
        fun x hx => Set.disjoint_left.mp (hD_disj_C jB hjB_ne) hx
    let R : ℝ := max (dist qA (p i)) (dist qB (p i))
    have hR_gt : 1 < R := lt_of_lt_of_le hqA_out (le_max_left _ _)
    have hR_pos : 0 < R := by linarith
    have radial_join : ∀ q : Plane, 1 < dist q (p i) → dist q (p i) ≤ R →
        ∃ r : Plane, r ∈ Metric.sphere (p i) R ∧ JoinedIn (Cᶜ) q r := by
      intro q hq_gt hq_le
      have hqd_pos : 0 < dist q (p i) := by linarith
      let r : Plane := p i + (R / dist q (p i)) • (q - p i)
      have hr_dist : dist r (p i) = R := by
        rw [dist_eq_norm]
        have : r - p i = (R / dist q (p i)) • (q - p i) := by simp [r]
        rw [this, norm_smul, Real.norm_of_nonneg (div_nonneg hR_pos.le hqd_pos.le),
          ← dist_eq_norm, div_mul_cancel₀ R hqd_pos.ne']
      refine ⟨r, hr_dist, ?_⟩
      let σ : Path q r :=
        { toFun := fun t => (1 - (t : ℝ)) • q + (t : ℝ) • r
          continuous_toFun :=
            ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
              (continuous_subtype_val.smul continuous_const)
          source' := by simp
          target' := by simp }
      refine ⟨σ, fun t htC => ?_⟩
      have hσ_sub : σ t - p i = (1 + (t : ℝ) * (R / dist q (p i) - 1)) • (q - p i) := by
        change (1 - (t : ℝ)) • q + (t : ℝ) • (p i + (R / dist q (p i)) • (q - p i)) - p i =
          (1 + (t : ℝ) * (R / dist q (p i) - 1)) • (q - p i)
        module
      have hcoeff_ge : 1 ≤ 1 + (t : ℝ) * (R / dist q (p i) - 1) := by
        have hrat : 1 ≤ R / dist q (p i) := (one_le_div hqd_pos).mpr hq_le
        nlinarith [t.2.1]
      have hdist_gt : 1 < dist (σ t) (p i) := by
        rw [dist_eq_norm, hσ_sub, norm_smul,
          Real.norm_of_nonneg (by linarith : 0 ≤ 1 + (t : ℝ) * (R / dist q (p i) - 1)),
          ← dist_eq_norm]
        nlinarith
      have hle : dist (σ t) (p i) ≤ 1 := (hC htC).1
      linarith
    obtain ⟨rA, hrA_mem, hJ2⟩ := radial_join qA hqA_out (le_max_left _ _)
    obtain ⟨rB, hrB_mem, hJ4_rev⟩ := radial_join qB hqB_out (le_max_right _ _)
    have hJ3 : JoinedIn (Cᶜ) rA rB :=
      (joinedIn_sphere_plane hR_pos hrA_mem hrB_mem).mono fun x hx hxC => by
        have h1 : dist x (p i) = R := hx
        have h2 : dist x (p i) ≤ 1 := (hC hxC).1
        linarith
    have hJ : JoinedIn (Cᶜ) A B := (((hJ1.trans hJ2).trans hJ3).trans hJ4_rev.symm).trans hJ5
    obtain ⟨γ, hγ⟩ := hJ
    obtain ⟨t, ht⟩ := hblock γ
    exact hγ t ht
  · rw [Set.not_nonempty_iff_eq_empty] at hCne
    let seg : Path A B :=
      { toFun := fun t => (1 - (t : ℝ)) • A + (t : ℝ) • B
        continuous_toFun :=
          ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
            (continuous_subtype_val.smul continuous_const)
        source' := by simp
        target' := by simp }
    obtain ⟨t, ht⟩ := hblock seg
    rw [hCne] at ht
    exact ht

end FejesToth
