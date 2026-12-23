module

public import FejesToth.VoronoiEdges
public import FejesToth.EdgeMassBound
public import FejesToth.VertexConservation
public import FejesToth.LinewiseIBP
public import FejesToth.WeightedAreaBound
public import FejesToth.DualCellArea
public import FejesToth.RealSignedFlow
public import FejesToth.SmoothProfile

@[expose] public section

/-!
# FejesToth.MainChain

End-to-end unconditional integration of the real-edge modules:
1. Unconditional two-axis edge-mass bound:
   `∑ e ∈ edgesTouchingBall p hlf hcov z L hL, e.a * e.ell ≤ 8 * (L + 2) * (L + 3)`.
2. Unconditional arbitrary-degree vertex conservation on real incident edges
   `incidentEdges p hlf hcov c` (scalar potential form and vector form `∑ a_e τ_out = 0`).
3. Unconditional instantiation of `RealSignedFlow.VertexConservedAt` for every
   real Voronoi vertex `c ∈ closedBall z L` in the real edge table `edgesTouchingBall`.
4. Unconditional finite-window signed-flow conservation on real Voronoi edges
   (`real_edgesTouchingBall_conservation`).
5. Exact single remaining interface (`LargeDistFlowEstimate`) reducing
   `FejesToth.MainStatement.{u}` to the large-distance (`d > 100`) flow/absorption bound.
-/

namespace FejesToth.MainChain

open FejesToth
open FejesToth.RealSignedFlow
open FejesToth.SmoothProfile

universe u

/-! ## 1. Unconditional Edge-Mass Bound -/

/-- Unconditional edge-mass bound from raw covering and local finiteness:
the sum of `a_e * ℓ_e` over all real Voronoi/Delaunay edges whose primal segment `e*`
or dual segment `e` meets `closedBall z L` is at most `8 * (L + 2) * (L + 3)`. -/
theorem real_edgeMass_bound {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (z : Plane) (L : ℝ) (hL : 0 ≤ L) :
    ∑ e ∈ edgesTouchingBall p hlf hcov z L hL, e.a * e.ell ≤ 8 * (L + 2) * (L + 3) := by
  apply edgeMass_bound hcov hL (edgesTouchingBall p hlf hcov z L hL)
  · intro e₁ _ e₂ _ hne
    exact voronoiOpenSeg_disjoint_of_ne p hlf hcov hne
  · intro e he
    exact (mem_edgesTouchingBall p hlf hcov z L hL).mp he

/-! ## 2. Unconditional Real Incident Edges and Vertex Conservation -/

/-- All real Voronoi edges incident to a point `c`, extracted from `edgesTouchingBall c 0`. -/
noncomputable def incidentEdges {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (c : Plane) : Finset (VoronoiEdge (sites p)) :=
  by
    classical
    exact (edgesTouchingBall p hlf hcov c 0 le_rfl).filter (fun e => e.cMinus = c ∨ e.cPlus = c)

lemma mem_incidentEdges_iff {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (c : Plane) {e : VoronoiEdge (sites p)} :
    e ∈ incidentEdges p hlf hcov c ↔ (e.cMinus = c ∨ e.cPlus = c) := by
  classical
  simp only [incidentEdges, Finset.mem_filter, mem_edgesTouchingBall]
  constructor
  · exact fun h => h.2
  · intro hc
    refine ⟨Or.inl ⟨c, ?_, Metric.mem_closedBall_self le_rfl⟩, hc⟩
    rcases hc with h | h
    · rw [← h]; exact left_mem_segment ℝ _ _
    · rw [← h]; exact right_mem_segment ℝ _ _

/-- Completeness of `incidentEdges`: if two distinct nearest sites of `c` share another
point `y ≠ c` in `V_s ∩ V_q`, then their canonical Voronoi edge belongs to `incidentEdges c`. -/
lemma incidentEdges_complete {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {c : Plane} (hcard : 3 ≤ (nearestSites p hlf hcov c).card) :
    ∀ s ∈ nearestSites p hlf hcov c, ∀ q ∈ nearestSites p hlf hcov c, s ≠ q →
      (∃ y ≠ c, y ∈ voronoiCell (sites p) s ∩ voronoiCell (sites p) q) →
      ∃ e ∈ incidentEdges p hlf hcov c,
        (e.pSite = s ∧ e.qSite = q) ∨ (e.pSite = q ∧ e.qSite = s) := by
  intro s hs q hq hne ⟨y, hyc, hy⟩
  have hsS : s ∈ sites p := (mem_nearestSites p hlf hcov c).mp hs |>.1
  have hqS : q ∈ sites p := (mem_nearestSites p hlf hcov c).mp hq |>.1
  have hc_mem : c ∈ voronoiCell (sites p) s ∩ voronoiCell (sites p) q :=
    ⟨(mem_nearestSites p hlf hcov c).mp hs |>.2,
     (mem_nearestSites p hlf hcov c).mp hq |>.2⟩
  rcases voronoiCell_inter_trichotomy p hcov hsS hqS hne with hempty | ⟨x₀, hx₀⟩ | ⟨c₁, c₂, hc₁₂, hseg⟩
  · exfalso; rw [hempty] at hc_mem; exact hc_mem
  · exfalso
    have h1 : c = x₀ := by rw [hx₀] at hc_mem; exact hc_mem
    have h2 : y = x₀ := by rw [hx₀] at hy; exact hy
    exact hyc (h2.trans h1.symm)
  · obtain ⟨e, he_sites, he_seg⟩ := mkCanonicalVoronoiEdge hsS hqS hne hc₁₂ hseg
    have he_pair : (e.pSite = s ∧ e.qSite = q) ∨ (e.pSite = q ∧ e.qSite = s) := by
      have hp : e.pSite ∈ ({s, q} : Set Plane) := by rw [← he_sites]; exact Or.inl rfl
      have hq' : e.qSite ∈ ({s, q} : Set Plane) := by rw [← he_sites]; exact Or.inr rfl
      rcases hp with rfl | rfl
      · rcases hq' with h | rfl
        · exact absurd h.symm e.hpq
        · exact Or.inl ⟨rfl, rfl⟩
      · rcases hq' with rfl | h
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd h.symm e.hpq
    have hc_seg : c ∈ e.voronoiSeg := by
      rw [he_seg, ← hseg]
      exact hc_mem
    have hc_end : e.cMinus = c ∨ e.cPlus = c := by
      by_contra hnot
      push Not at hnot
      have hc_open : c ∈ e.voronoiOpenSeg := by
        rw [VoronoiEdge.voronoiOpenSeg]
        rw [VoronoiEdge.voronoiSeg, segment_eq_image'] at hc_seg
        rcases hc_seg with ⟨t, ⟨ht0, ht1⟩, htc⟩
        have ht0' : 0 < t := by
          rcases lt_or_eq_of_le ht0 with hlt | rfl
          · exact hlt
          · exfalso; apply hnot.1; simpa using htc
        have ht1' : t < 1 := by
          rcases lt_or_eq_of_le ht1 with hlt | rfl
          · exact hlt
          · exfalso; apply hnot.2; simpa using htc
        rw [openSegment_eq_image']
        exact ⟨t, ⟨ht0', ht1'⟩, htc⟩
      have hpair := nearestSites_eq_pair_of_mem_openSeg p hlf hcov e hc_open
      have hcard_le : (nearestSites p hlf hcov c).card ≤ 2 := by
        rw [hpair]
        exact Finset.card_le_two
      omega
    exact ⟨e, (mem_incidentEdges_iff p hlf hcov c).mpr hc_end, he_pair⟩

/-- Unconditional scalar conservation at any real Voronoi vertex `c` (degree ≥ 3). -/
theorem real_incidentEdges_conservation_scalar {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {c : Plane} (hcard : 3 ≤ (nearestSites p hlf hcov c).card)
    (F : Plane → ℝ) :
    ∑ e ∈ incidentEdges p hlf hcov c, outSign c e * (F e.qSite - F e.pSite) = 0 := by
  apply vertex_conservation_scalar p hlf hcov hcard (incidentEdges p hlf hcov c)
  · intro e he; exact (mem_incidentEdges_iff p hlf hcov c).mp he
  · exact incidentEdges_complete p hlf hcov hcard

/-- Unconditional vector conservation `∑ a_e τ_out = 0` at any real Voronoi vertex `c`. -/
theorem real_incidentEdges_conservation_vector {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {c : Plane} (hcard : 3 ≤ (nearestSites p hlf hcov c).card) :
    ∑ e ∈ incidentEdges p hlf hcov c, (outSign c e * e.a) • e.tau = 0 := by
  apply vertex_conservation_vector p hlf hcov hcard (incidentEdges p hlf hcov c)
  · intro e he; exact (mem_incidentEdges_iff p hlf hcov c).mp he
  · exact incidentEdges_complete p hlf hcov hcard

/-! ## 3. Unconditional Flow Conservation in Real Window `edgesTouchingBall` -/

/-- Every real Voronoi vertex `c ∈ closedBall z L` satisfies `RealSignedFlow.VertexConservedAt`
inside `edgesTouchingBall p hlf hcov z L hL` for EVERY potential `F : Plane → ℝ`. -/
theorem real_vertexConservedAt_of_ball {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (z : Plane) (L : ℝ) (hL : 0 ≤ L)
    {c : Plane} (hc_ball : c ∈ Metric.closedBall z L)
    (hcard : 3 ≤ (nearestSites p hlf hcov c).card)
    (F : Plane → ℝ) :
    VertexConservedAt (edgesTouchingBall p hlf hcov z L hL) F c := by
  classical
  set E := edgesTouchingBall p hlf hcov z L hL
  have hsub : incidentEdges p hlf hcov c ⊆ E := by
    intro e he
    have hc : e.cMinus = c ∨ e.cPlus = c := (mem_incidentEdges_iff p hlf hcov c).mp he
    apply (mem_edgesTouchingBall p hlf hcov z L hL).mpr
    refine Or.inl ⟨c, ?_, hc_ball⟩
    rcases hc with h | h
    · rw [← h]; exact left_mem_segment ℝ _ _
    · rw [← h]; exact right_mem_segment ℝ _ _
  have hfilter_eq : E.filter (fun e => e.cMinus = c ∨ e.cPlus = c) = incidentEdges p hlf hcov c := by
    ext e
    simp only [Finset.mem_filter, mem_incidentEdges_iff]
    exact ⟨fun h => h.2, fun h => ⟨hsub ((mem_incidentEdges_iff p hlf hcov c).mpr h), h⟩⟩
  have hcons := real_incidentEdges_conservation_scalar p hlf hcov hcard F
  -- Rewrite `VertexConservedAt` via `toOrientedEdge_injective`
  unfold VertexConservedAt
  have hsrc :
      ∑ oe ∈ (toFlowEdges E).filter (fun oe => oe.src = c), SignedFlowGraph.flux F oe =
        ∑ e ∈ E.filter (fun e => e.cMinus = c), (F e.qSite - F e.pSite) := by
    unfold toFlowEdges
    rw [Finset.filter_image]
    rw [Finset.sum_image (fun a _ b _ h => toOrientedEdge_injective h)]
    rfl
  have hdst :
      ∑ oe ∈ (toFlowEdges E).filter (fun oe => oe.dst = c), SignedFlowGraph.flux F oe =
        ∑ e ∈ E.filter (fun e => e.cPlus = c), (F e.qSite - F e.pSite) := by
    unfold toFlowEdges
    rw [Finset.filter_image]
    rw [Finset.sum_image (fun a _ b _ h => toOrientedEdge_injective h)]
    rfl
  rw [hsrc, hdst]
  -- Split `incidentEdges` into `cMinus = c` and `cPlus = c` (disjoint since `cMinus ≠ cPlus`)
  have hdisj : Disjoint (E.filter (fun e => e.cMinus = c)) (E.filter (fun e => e.cPlus = c)) := by
    rw [Finset.disjoint_filter]
    intro e _ h1 h2
    exact e.hc_ne (h1.trans h2.symm)
  have hunion :
      E.filter (fun e => e.cMinus = c) ∪ E.filter (fun e => e.cPlus = c) =
        incidentEdges p hlf hcov c := by
    rw [← hfilter_eq]
    ext e; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  rw [← hunion, Finset.sum_union hdisj] at hcons
  have h1 :
      ∑ e ∈ E.filter (fun e => e.cMinus = c), outSign c e * (F e.qSite - F e.pSite) =
        ∑ e ∈ E.filter (fun e => e.cMinus = c), (F e.qSite - F e.pSite) := by
    apply Finset.sum_congr rfl
    intro e he
    have hm : e.cMinus = c := (Finset.mem_filter.mp he).2
    simp [outSign, hm]
  have h2 :
      ∑ e ∈ E.filter (fun e => e.cPlus = c), outSign c e * (F e.qSite - F e.pSite) =
        -(∑ e ∈ E.filter (fun e => e.cPlus = c), (F e.qSite - F e.pSite)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro e he
    have hp : e.cPlus = c := (Finset.mem_filter.mp he).2
    have hne : e.cMinus ≠ c := fun h => e.hc_ne (h.trans hp.symm)
    simp [outSign, hne]
  rw [h1, h2] at hcons
  linarith

/-- Unconditional finite-window signed-flow conservation on the real Voronoi edge table
`edgesTouchingBall p hlf hcov z L hL` for any potential `F` and vertex potential `u`. -/
theorem real_edgesTouchingBall_conservation {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (z : Plane) (L : ℝ) (hL : 0 ≤ L)
    (F u : Plane → ℝ)
    (IntV boundaryV : Finset Plane)
    (hInt_ball : ∀ v ∈ IntV, v ∈ Metric.closedBall z L)
    (hInt_real : ∀ v ∈ IntV, 3 ≤ (nearestSites p hlf hcov v).card)
    (hcover_V : ∀ e ∈ edgesTouchingBall p hlf hcov z L hL,
      e.cMinus ∈ IntV ∪ boundaryV ∧ e.cPlus ∈ IntV ∪ boundaryV)
    (hdisj : Disjoint IntV boundaryV) :
    ∑ e ∈ edgesTouchingBall p hlf hcov z L hL, edgeFlux F e * (u e.cPlus - u e.cMinus) =
      ∑ v ∈ boundaryV,
        u v * SignedFlowGraph.netInflow (toFlowEdges (edgesTouchingBall p hlf hcov z L hL)) F v := by
  apply real_finite_flow_conservation (edgesTouchingBall p hlf hcov z L hL) F u IntV boundaryV
    hcover_V hdisj
  intro v hv
  exact real_vertexConservedAt_of_ball p hlf hcov z L hL (hInt_ball v hv) (hInt_real v hv) F

/-! ## 4. Remaining Bridge to `FejesToth.MainStatement` -/

/-- The single remaining large-distance (`d > 100`) analytic/geometric bridge whose proof
immediately closes `FejesToth.MainStatement.{u}` via `mainStatement_of_large_dist_bound`. -/
def LargeDistFlowEstimate : Prop :=
  ∃ K_large : ℝ, 0 ≤ K_large ∧
    ∀ (ι : Type u) (p : ι → Plane),
      LocallyFinite (fun i => Metric.closedBall (p i) 1) →
      (∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1) →
      ∀ d : ℝ, (100 : ℝ) < d → twice p 0 → twice p (!₂[d, 0]) →
        ∃ (flowSum C_weak C_wprime C_abs C_end : ℝ),
          C_weak + C_wprime + C_abs + C_end ≤ K_large ∧
          |flowSum - uReal p 0 (!₂[d, 0])| ≤ C_end ∧
          flowSum ≤ Real.sqrt 2 * d + C_weak + C_wprime + C_abs

/-- Exact unconditional reduction of `FejesToth.MainStatement.{u}` to `LargeDistFlowEstimate.{u}`. -/
theorem mainStatement_of_largeDistFlowEstimate (h : LargeDistFlowEstimate.{u}) :
    MainStatement.{u} := by
  rcases h with ⟨K_large, hK, hflow⟩
  exact mainStatement_of_large_dist_bound (D₀ := 100) (K_large := K_large)
    (by norm_num) hK hflow

end FejesToth.MainChain
