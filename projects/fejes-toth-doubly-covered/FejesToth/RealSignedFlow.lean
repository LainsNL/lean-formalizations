module

public import FejesToth.EdgeTypes
public import FejesToth.SignedFlowGraph

@[expose] public section

/-!
# FejesToth.RealSignedFlow

Connecting `FejesToth.SignedFlowGraph` to real Voronoi edge tables
(`VoronoiEdge S`) and establishing finite-table flow conservation and remainder bounds:

1. **Cross-section avoidance** (`badXCoords`, `vertical_edge_x_mem_badXCoords`, `exists_avoiding_x`):
   Every non-degenerate open interval `(x₁, x₂)` contains an `x` whose vertical line `X = x`
   avoids all endpoints `cMinus`, `cPlus` and all vertical edges (`e.tau 0 = 0`) of any
   finite edge set `E : Finset (VoronoiEdge S)`.
2. **Real signed-flow graph** (`toOrientedEdge`, `edgeFlux`, `toFlowEdges`,
   `StripPotential`, `section_telescoping_sum`, `section_total_flux_eq_one`,
   `real_finite_flow_conservation`, `real_cross_section_bound_eq17`):
   Preserves the exact signed flux `edgeFlux F e = F e.qSite - F e.pSite` (never replacing it
   with an absolute value) and retains all `edgeFlux F e = 0` edges in the graph and balance sum.
3. **Finite-table remainder accounting** (`zeroFluxEdges`,
   `nonzeroFluxEdges`, `zero_flux_retains_remainder`, `eq16_finite_edge_identity`,
   `eq16_boundary_identity`, `eq19_finite_edge_bound`, `eq19_finite_edge_lower_bound`,
   `edgeFlux_abs_le_grad_mul_a`).
-/

namespace FejesToth.RealSignedFlow

open FejesToth
open FejesToth.SignedFlowGraph

/-! ### 1. Cross-section avoiding vertices and vertical edges -/

/-- The finite set of `x`-coordinates of all edge endpoints in `E`.
Since every point of a vertical edge (`e.tau 0 = 0`) shares `e.cMinus 0`,
avoiding `badXCoords E` automatically avoids all vertical edges as well. -/
noncomputable def badXCoords {S : Set Plane} (E : Finset (VoronoiEdge S)) : Finset ℝ := by
  classical
  exact (E.image (fun e => e.cMinus 0)) ∪ (E.image (fun e => e.cPlus 0))

lemma cMinus_x_mem_badXCoords {S : Set Plane} {E : Finset (VoronoiEdge S)}
    {e : VoronoiEdge S} (he : e ∈ E) : e.cMinus 0 ∈ badXCoords E := by
  classical
  unfold badXCoords
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)

lemma cPlus_x_mem_badXCoords {S : Set Plane} {E : Finset (VoronoiEdge S)}
    {e : VoronoiEdge S} (he : e ∈ E) : e.cPlus 0 ∈ badXCoords E := by
  classical
  unfold badXCoords
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)

/-- On any vertical edge (`e.tau 0 = 0`), every point on `e.voronoiSeg` has the same
`x`-coordinate as `e.cMinus`. -/
lemma vertical_edge_x_eq {S : Set Plane} {e : VoronoiEdge S}
    (hvert : e.tau 0 = 0) {y : Plane} (hy : y ∈ e.voronoiSeg) :
    y 0 = e.cMinus 0 := by
  have hc : e.cPlus 0 = e.cMinus 0 := by
    have hsub := congrArg (fun v : Plane => v 0) e.cPlus_sub_cMinus
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hvert, mul_zero] at hsub
    linarith
  rcases hy with ⟨a, b, ha, hb, hab, rfl⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hc]
  calc a * e.cMinus 0 + b * e.cMinus 0 = (a + b) * e.cMinus 0 := by ring
    _ = e.cMinus 0 := by rw [hab, one_mul]

lemma vertical_edge_x_mem_badXCoords {S : Set Plane} {E : Finset (VoronoiEdge S)}
    {e : VoronoiEdge S} (he : e ∈ E) (hvert : e.tau 0 = 0)
    {y : Plane} (hy : y ∈ e.voronoiSeg) :
    y 0 ∈ badXCoords E := by
  rw [vertical_edge_x_eq hvert hy]
  exact cMinus_x_mem_badXCoords he

/-- Every non-degenerate open interval `(x₁, x₂)` contains an `x` such that the vertical line
`X = x` avoids all endpoints `cMinus`, `cPlus` and all vertical edges (`e.tau 0 = 0`) in `E`. -/
theorem exists_avoiding_x {S : Set Plane} (E : Finset (VoronoiEdge S))
    {x₁ x₂ : ℝ} (hx : x₁ < x₂) :
    ∃ x ∈ Set.Ioo x₁ x₂,
      (∀ e ∈ E, x ≠ e.cMinus 0 ∧ x ≠ e.cPlus 0) ∧
      (∀ e ∈ E, e.tau 0 = 0 → ∀ y ∈ e.voronoiSeg, y 0 ≠ x) := by
  have hinf : (Set.Ioo x₁ x₂).Infinite := Set.Ioo_infinite hx
  have hfin : ((badXCoords E : Set ℝ)).Finite := Finset.finite_toSet _
  obtain ⟨x, hxIoo, hxnot⟩ := (hinf.sdiff hfin).nonempty
  refine ⟨x, hxIoo, ?_, ?_⟩
  · intro e he
    constructor
    · intro hEq
      exact hxnot (by simpa [hEq] using cMinus_x_mem_badXCoords he)
    · intro hEq
      exact hxnot (by simpa [hEq] using cPlus_x_mem_badXCoords he)
  · intro e he hvert y hy hEq
    exact hxnot (by simpa [hEq] using vertical_edge_x_mem_badXCoords he hvert hy)

/-! ### 2. Real signed-flow graph construction -/

/-- Map a canonical `VoronoiEdge S` to a `SignedFlowGraph.OrientedEdge Plane Plane`,
preserving the exact orientation convention (`cMinus → cPlus`, `pSite` right, `qSite` left). -/
def toOrientedEdge {S : Set Plane} (e : VoronoiEdge S) :
    OrientedEdge Plane Plane where
  src := e.cMinus
  dst := e.cPlus
  rightCell := e.pSite
  leftCell := e.qSite

/-- `toOrientedEdge` is injective because all extra fields of `VoronoiEdge S` are `Prop`s. -/
lemma toOrientedEdge_injective {S : Set Plane} :
    Function.Injective (toOrientedEdge (S := S)) := by
  intro e₁ e₂ h
  cases e₁; cases e₂
  simp only [toOrientedEdge, OrientedEdge.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩
  rfl

/-- Signed edge flux `b_e = F(q_e) - F(p_e)` induced by a site potential `F : Plane → ℝ`.
This keeps the exact sign and retains `b_e = 0` edges. -/
def edgeFlux {S : Set Plane} (F : Plane → ℝ) (e : VoronoiEdge S) : ℝ :=
  F e.qSite - F e.pSite

lemma edgeFlux_eq_flux {S : Set Plane} (F : Plane → ℝ) (e : VoronoiEdge S) :
    edgeFlux F e = flux F (toOrientedEdge e) := rfl

/-- Exact edge-reversal invariance in terms of `toOrientedEdge` and `edgeFlux`. -/
theorem edgeFlux_mul_diff_reverse {S : Set Plane} (F u : Plane → ℝ) (e : VoronoiEdge S) :
    flux F (reverseEdge (toOrientedEdge e)) *
      (u (reverseEdge (toOrientedEdge e)).dst - u (reverseEdge (toOrientedEdge e)).src) =
    edgeFlux F e * (u e.cPlus - u e.cMinus) := by
  simpa [edgeFlux_eq_flux, toOrientedEdge] using flux_mul_diff_reverse F u (toOrientedEdge e)

/-- The finite image of a real edge set `E` inside `SignedFlowGraph.OrientedEdge Plane Plane`.
No edge (including those with `edgeFlux F e = 0`) is dropped. -/
noncomputable def toFlowEdges {S : Set Plane} (E : Finset (VoronoiEdge S)) :
    Finset (OrientedEdge Plane Plane) := by
  classical
  exact E.image toOrientedEdge

/-- Summing any function of `OrientedEdge` over `toFlowEdges E` equals summing over `E`. -/
lemma sum_toFlowEdges {S : Set Plane} (E : Finset (VoronoiEdge S))
    (g : OrientedEdge Plane Plane → ℝ) :
    ∑ oe ∈ toFlowEdges E, g oe = ∑ e ∈ E, g (toOrientedEdge e) := by
  classical
  unfold toFlowEdges
  exact Finset.sum_image (fun _ _ _ _ h => toOrientedEdge_injective h)

/-- Summing `flux * (u dst - u src)` over `toFlowEdges E` equals the real edge sum over `E`. -/
lemma sum_flow_eq_sum_edgeFlux {S : Set Plane} (E : Finset (VoronoiEdge S))
    (F u : Plane → ℝ) :
    ∑ oe ∈ toFlowEdges E, flux F oe * (u oe.dst - u oe.src) =
      ∑ e ∈ E, edgeFlux F e * (u e.cPlus - u e.cMinus) := by
  rw [sum_toFlowEdges]
  rfl

/-- Clean abstract interface for a smooth site potential `F : Plane → ℝ` on a horizontal
strip `[yBot, yTop]`. -/
structure StripPotential (yBot yTop : ℝ) where
  F : Plane → ℝ
  eq_zero_below : ∀ p : Plane, p 1 ≤ yBot → F p = 0
  eq_one_above : ∀ p : Plane, yTop ≤ p 1 → F p = 1
  gradBound : ℝ
  gradBound_nonneg : 0 ≤ gradBound
  lipschitz : ∀ p q : Plane, |F p - F q| ≤ gradBound * dist p q

/-- On any real edge `e`, `|edgeFlux pot.F e| ≤ pot.gradBound * e.a`. -/
theorem edgeFlux_abs_le_grad_mul_a {S : Set Plane} {yBot yTop : ℝ}
    (pot : StripPotential yBot yTop) (e : VoronoiEdge S) :
    |edgeFlux pot.F e| ≤ pot.gradBound * e.a := by
  unfold edgeFlux VoronoiEdge.a
  rw [dist_comm e.pSite e.qSite]
  exact pot.lipschitz e.qSite e.pSite

/-- If both adjacent sites lie at or below `yBot`, the signed flux vanishes identically. -/
lemma edgeFlux_zero_of_both_below {S : Set Plane} {yBot yTop : ℝ}
    (pot : StripPotential yBot yTop) (e : VoronoiEdge S)
    (hp : e.pSite 1 ≤ yBot) (hq : e.qSite 1 ≤ yBot) :
    edgeFlux pot.F e = 0 := by
  simp [edgeFlux, pot.eq_zero_below _ hq, pot.eq_zero_below _ hp]

/-- If both adjacent sites lie at or above `yTop`, the signed flux vanishes identically. -/
lemma edgeFlux_zero_of_both_above {S : Set Plane} {yBot yTop : ℝ}
    (pot : StripPotential yBot yTop) (e : VoronoiEdge S)
    (hp : yTop ≤ e.pSite 1) (hq : yTop ≤ e.qSite 1) :
    edgeFlux pot.F e = 0 := by
  simp [edgeFlux, pot.eq_one_above _ hq, pot.eq_one_above _ hp]

/-- Telescoping sum of signed jumps across a finite chain of consecutive cells
`c 0, c 1, ..., c n` crossed bottom-to-top by a vertical section `X = x`. -/
theorem section_telescoping_sum (F : Plane → ℝ) :
    ∀ {n : ℕ} (c : Fin (n + 1) → Plane),
      ∑ i : Fin n, (F (c i.succ) - F (c i.castSucc)) = F (c (Fin.last n)) - F (c 0)
  | 0, _ => by simp
  | n + 1, c => by
      rw [Fin.sum_univ_castSucc]
      have ih := section_telescoping_sum F (fun i : Fin (n + 1) => c i.castSucc)
      change (∑ i : Fin n, (F (c i.castSucc.succ) - F (c i.castSucc.castSucc))) +
          (F (c (Fin.last n).succ) - F (c (Fin.last n).castSucc)) =
        F (c (Fin.last (n + 1))) - F (c 0)
      have hsucc : ∀ i : Fin n, c i.castSucc.succ = c i.succ.castSucc := by
        intro i; congr 1
      have hsum :
          ∑ i : Fin n, (F (c i.castSucc.succ) - F (c i.castSucc.castSucc)) =
            ∑ i : Fin n, (F (c i.succ.castSucc) - F (c i.castSucc.castSucc)) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [hsucc i]
      rw [hsum, ih]
      have hlast : (Fin.last n).succ = Fin.last (n + 1) := Fin.succ_last n
      have h0 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := rfl
      rw [hlast, h0]
      ring

/-- If a vertical cross-section enters below `yBot` (`F = 0`) and exits above `yTop` (`F = 1`),
the exact signed sum of edge jumps crossed bottom-to-top equals `1`. -/
theorem section_total_flux_eq_one {yBot yTop : ℝ} (pot : StripPotential yBot yTop)
    {n : ℕ} (c : Fin (n + 1) → Plane)
    (hbot : (c 0) 1 ≤ yBot) (htop : yTop ≤ (c (Fin.last n)) 1) :
    ∑ i : Fin n, (pot.F (c i.succ) - pot.F (c i.castSucc)) = 1 := by
  rw [section_telescoping_sum pot.F c,
    pot.eq_one_above _ htop, pot.eq_zero_below _ hbot]
  ring

/-- Local vertex conservation predicate on a real finite edge set `E`, matching the
interface from `VertexConservation`. -/
def VertexConservedAt {S : Set Plane} (E : Finset (VoronoiEdge S)) (F : Plane → ℝ)
    (v : Plane) : Prop :=
  by
    classical
    exact
      ∑ oe ∈ (toFlowEdges E).filter (fun oe => oe.src = v), flux F oe =
        ∑ oe ∈ (toFlowEdges E).filter (fun oe => oe.dst = v), flux F oe

/-- Real finite-edge-table telescoping conservation identity. -/
theorem real_finite_flow_conservation {S : Set Plane}
    (E : Finset (VoronoiEdge S)) (F u : Plane → ℝ)
    (IntV boundaryV : Finset Plane)
    (hcover : ∀ e ∈ E, e.cMinus ∈ IntV ∪ boundaryV ∧ e.cPlus ∈ IntV ∪ boundaryV)
    (hdisj : Disjoint IntV boundaryV)
    (hcons : ∀ v ∈ IntV, VertexConservedAt E F v) :
    ∑ e ∈ E, edgeFlux F e * (u e.cPlus - u e.cMinus) =
      ∑ v ∈ boundaryV, u v * netInflow (toFlowEdges E) F v := by
  classical
  have hcover' :
      ∀ oe ∈ toFlowEdges E, oe.src ∈ IntV ∪ boundaryV ∧ oe.dst ∈ IntV ∪ boundaryV := by
    intro oe hoe
    rcases Finset.mem_image.mp hoe with ⟨e, he, rfl⟩
    exact hcover e he
  have hcons' :
      ∀ v ∈ IntV,
        ∑ oe ∈ (toFlowEdges E).filter (fun oe => oe.src = v), flux F oe =
          ∑ oe ∈ (toFlowEdges E).filter (fun oe => oe.dst = v), flux F oe := by
    intro v hv
    exact hcons v hv
  have hmain := finite_flow_conservation (toFlowEdges E) F u IntV boundaryV hcover' hdisj hcons'
  rw [sum_toFlowEdges] at hmain
  simpa only [edgeFlux_eq_flux, toOrientedEdge] using hmain

/-- Real cross-section flow bound:
instantiates `SignedFlowGraph.cross_section_bound` on `toFlowEdges E` with exact signed flux
`edgeFlux F e = F e.qSite - F e.pSite`. -/
theorem real_cross_section_bound_eq17 {S : Set Plane}
    (E : Finset (VoronoiEdge S)) (F u : Plane → ℝ)
    (IntV leftV rightV : Finset Plane) (uB M : ℝ)
    (hcover : ∀ e ∈ E, e.cMinus ∈ IntV ∪ (leftV ∪ rightV) ∧ e.cPlus ∈ IntV ∪ (leftV ∪ rightV))
    (hdisj_int : Disjoint IntV (leftV ∪ rightV))
    (hdisj_lr : Disjoint leftV rightV)
    (hcons : ∀ v ∈ IntV, VertexConservedAt E F v)
    (hright_nonneg : ∀ v ∈ rightV, 0 ≤ netInflow (toFlowEdges E) F v)
    (hright_sum : ∑ v ∈ rightV, netInflow (toFlowEdges E) F v = 1)
    (hright_u : ∀ v ∈ rightV, |u v - uB| ≤ M)
    (hleft_nonneg : ∀ v ∈ leftV, 0 ≤ -netInflow (toFlowEdges E) F v)
    (hleft_sum : ∑ v ∈ leftV, (-netInflow (toFlowEdges E) F v) = 1)
    (hleft_u : ∀ v ∈ leftV, |u v| ≤ M) :
    |∑ e ∈ E, edgeFlux F e * (u e.cPlus - u e.cMinus) - uB| ≤ 2 * M := by
  classical
  have hcover' :
      ∀ oe ∈ toFlowEdges E,
        oe.src ∈ IntV ∪ (leftV ∪ rightV) ∧ oe.dst ∈ IntV ∪ (leftV ∪ rightV) := by
    intro oe hoe
    rcases Finset.mem_image.mp hoe with ⟨e, he, rfl⟩
    exact hcover e he
  have hcons' :
      ∀ v ∈ IntV,
        ∑ oe ∈ (toFlowEdges E).filter (fun oe => oe.src = v), flux F oe =
          ∑ oe ∈ (toFlowEdges E).filter (fun oe => oe.dst = v), flux F oe := by
    intro v hv
    exact hcons v hv
  have hmain := cross_section_bound (toFlowEdges E) F u IntV leftV rightV uB M
    hcover' hdisj_int hdisj_lr hcons'
    hright_nonneg hright_sum hright_u
    hleft_nonneg hleft_sum hleft_u
  rw [sum_toFlowEdges] at hmain
  simpa only [edgeFlux_eq_flux, toOrientedEdge] using hmain

/-! ### 3. Finite-table remainder accounting (retaining `b_e = 0` edges) -/

/-- Edges whose signed flux `edgeFlux F e` vanishes identically. These are **retained**
in the remainder sum (never discarded). -/
noncomputable def zeroFluxEdges {S : Set Plane} (E : Finset (VoronoiEdge S)) (F : Plane → ℝ) :
    Finset (VoronoiEdge S) := by
  classical
  exact E.filter (fun e => edgeFlux F e = 0)

/-- Edges with nonzero signed flux `edgeFlux F e ≠ 0`. -/
noncomputable def nonzeroFluxEdges {S : Set Plane} (E : Finset (VoronoiEdge S)) (F : Plane → ℝ) :
    Finset (VoronoiEdge S) := by
  classical
  exact E.filter (fun e => edgeFlux F e ≠ 0)

/-- On any zero-flux edge (`b_e = 0`), the transport term vanishes and the entire
path-length contribution `lenTerm e` stays in the remainder sum. -/
lemma zero_flux_retains_remainder {S : Set Plane} (F u : Plane → ℝ)
    (lenTerm : VoronoiEdge S → ℝ) (e : VoronoiEdge S) (hz : edgeFlux F e = 0) :
    lenTerm e - edgeFlux F e * (u e.cPlus - u e.cMinus) = lenTerm e := by
  simp [hz]

/-- Exact finite-edge partition into zero-flux and nonzero-flux edges (no edge dropped). -/
lemma sum_split_zero_nonzero {S : Set Plane} (E : Finset (VoronoiEdge S))
    (F : Plane → ℝ) (g : VoronoiEdge S → ℝ) :
    ∑ e ∈ E, g e =
      (∑ e ∈ zeroFluxEdges E F, g e) + (∑ e ∈ nonzeroFluxEdges E F, g e) := by
  classical
  unfold zeroFluxEdges nonzeroFluxEdges
  exact (Finset.sum_filter_add_sum_filter_not E (fun e => edgeFlux F e = 0) g).symm

/-- Exact finite-table flow decomposition:
total path-length contribution = signed-flow transport sum + full remainder sum
(explicitly retaining all `b_e = 0` edges in the remainder). -/
theorem eq16_finite_edge_identity {S : Set Plane}
    (E : Finset (VoronoiEdge S)) (F u : Plane → ℝ) (lenTerm : VoronoiEdge S → ℝ) :
    ∑ e ∈ E, lenTerm e =
      (∑ e ∈ E, edgeFlux F e * (u e.cPlus - u e.cMinus)) +
      (∑ e ∈ zeroFluxEdges E F, lenTerm e) +
      (∑ e ∈ nonzeroFluxEdges E F, (lenTerm e - edgeFlux F e * (u e.cPlus - u e.cMinus))) := by
  have hbase :
      ∑ e ∈ E, lenTerm e =
        (∑ e ∈ E, edgeFlux F e * (u e.cPlus - u e.cMinus)) +
        ∑ e ∈ E, (lenTerm e - edgeFlux F e * (u e.cPlus - u e.cMinus)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro e _
    ring
  rw [hbase, sum_split_zero_nonzero E F (fun e => lenTerm e - edgeFlux F e * (u e.cPlus - u e.cMinus))]
  have hzero :
      ∑ e ∈ zeroFluxEdges E F, (lenTerm e - edgeFlux F e * (u e.cPlus - u e.cMinus)) =
        ∑ e ∈ zeroFluxEdges E F, lenTerm e := by
    classical
    refine Finset.sum_congr rfl ?_
    intro e he
    have hz : edgeFlux F e = 0 := (Finset.mem_filter.mp he).2
    exact zero_flux_retains_remainder F u lenTerm e hz
  rw [hzero]
  ring

/-- Finite-table decomposition combined with telescoping conservation:
expresses total path-length contribution directly via boundary net inflows plus the
full remainder sum (including `b_e = 0` edges). -/
theorem eq16_boundary_identity {S : Set Plane}
    (E : Finset (VoronoiEdge S)) (F u : Plane → ℝ) (lenTerm : VoronoiEdge S → ℝ)
    (IntV boundaryV : Finset Plane)
    (hcover : ∀ e ∈ E, e.cMinus ∈ IntV ∪ boundaryV ∧ e.cPlus ∈ IntV ∪ boundaryV)
    (hdisj : Disjoint IntV boundaryV)
    (hcons : ∀ v ∈ IntV, VertexConservedAt E F v) :
    ∑ e ∈ E, lenTerm e =
      (∑ v ∈ boundaryV, u v * netInflow (toFlowEdges E) F v) +
      (∑ e ∈ zeroFluxEdges E F, lenTerm e) +
      (∑ e ∈ nonzeroFluxEdges E F, (lenTerm e - edgeFlux F e * (u e.cPlus - u e.cMinus))) := by
  rw [eq16_finite_edge_identity E F u lenTerm,
    real_finite_flow_conservation E F u IntV boundaryV hcover hdisj hcons]

/-- Finite-table two-sided bound:
combining the edge decomposition (with `b_e = 0` edges retained) and the telescoping
cross-section bound yields `|∑ e ∈ E, lenTerm e - uB| ≤ 2 * M + ∑ e ∈ E, errTerm e`. -/
theorem eq19_finite_edge_bound {S : Set Plane}
    (E : Finset (VoronoiEdge S)) (F u : Plane → ℝ)
    (lenTerm errTerm : VoronoiEdge S → ℝ)
    (IntV leftV rightV : Finset Plane) (uB M : ℝ)
    (hcover : ∀ e ∈ E, e.cMinus ∈ IntV ∪ (leftV ∪ rightV) ∧ e.cPlus ∈ IntV ∪ (leftV ∪ rightV))
    (hdisj_int : Disjoint IntV (leftV ∪ rightV))
    (hdisj_lr : Disjoint leftV rightV)
    (hcons : ∀ v ∈ IntV, VertexConservedAt E F v)
    (hright_nonneg : ∀ v ∈ rightV, 0 ≤ netInflow (toFlowEdges E) F v)
    (hright_sum : ∑ v ∈ rightV, netInflow (toFlowEdges E) F v = 1)
    (hright_u : ∀ v ∈ rightV, |u v - uB| ≤ M)
    (hleft_nonneg : ∀ v ∈ leftV, 0 ≤ -netInflow (toFlowEdges E) F v)
    (hleft_sum : ∑ v ∈ leftV, (-netInflow (toFlowEdges E) F v) = 1)
    (hleft_u : ∀ v ∈ leftV, |u v| ≤ M)
    (herr : ∀ e ∈ E, |lenTerm e - edgeFlux F e * (u e.cPlus - u e.cMinus)| ≤ errTerm e) :
    |∑ e ∈ E, lenTerm e - uB| ≤ 2 * M + ∑ e ∈ E, errTerm e := by
  have h17 := real_cross_section_bound_eq17 E F u IntV leftV rightV uB M
    hcover hdisj_int hdisj_lr hcons
    hright_nonneg hright_sum hright_u
    hleft_nonneg hleft_sum hleft_u
  have hbase :
      ∑ e ∈ E, lenTerm e - uB =
        (∑ e ∈ E, edgeFlux F e * (u e.cPlus - u e.cMinus) - uB) +
        ∑ e ∈ E, (lenTerm e - edgeFlux F e * (u e.cPlus - u e.cMinus)) := by
    have hsum :
        ∑ e ∈ E, lenTerm e =
          (∑ e ∈ E, edgeFlux F e * (u e.cPlus - u e.cMinus)) +
          ∑ e ∈ E, (lenTerm e - edgeFlux F e * (u e.cPlus - u e.cMinus)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro e _
      ring
    linarith
  rw [hbase]
  have hrem :
      |∑ e ∈ E, (lenTerm e - edgeFlux F e * (u e.cPlus - u e.cMinus))| ≤
        ∑ e ∈ E, errTerm e := by
    calc
      |∑ e ∈ E, (lenTerm e - edgeFlux F e * (u e.cPlus - u e.cMinus))|
          ≤ ∑ e ∈ E, |lenTerm e - edgeFlux F e * (u e.cPlus - u e.cMinus)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e ∈ E, errTerm e := Finset.sum_le_sum herr
  calc
    |(∑ e ∈ E, edgeFlux F e * (u e.cPlus - u e.cMinus) - uB) +
        ∑ e ∈ E, (lenTerm e - edgeFlux F e * (u e.cPlus - u e.cMinus))|
        ≤ |∑ e ∈ E, edgeFlux F e * (u e.cPlus - u e.cMinus) - uB| +
          |∑ e ∈ E, (lenTerm e - edgeFlux F e * (u e.cPlus - u e.cMinus))| :=
          abs_add_le _ _
    _ ≤ 2 * M + ∑ e ∈ E, errTerm e := add_le_add h17 hrem

/-- Lower-bound corollary for the finite edge table. -/
theorem eq19_finite_edge_lower_bound {S : Set Plane}
    (E : Finset (VoronoiEdge S)) (F u : Plane → ℝ)
    (lenTerm errTerm : VoronoiEdge S → ℝ)
    (IntV leftV rightV : Finset Plane) (uB M : ℝ)
    (hcover : ∀ e ∈ E, e.cMinus ∈ IntV ∪ (leftV ∪ rightV) ∧ e.cPlus ∈ IntV ∪ (leftV ∪ rightV))
    (hdisj_int : Disjoint IntV (leftV ∪ rightV))
    (hdisj_lr : Disjoint leftV rightV)
    (hcons : ∀ v ∈ IntV, VertexConservedAt E F v)
    (hright_nonneg : ∀ v ∈ rightV, 0 ≤ netInflow (toFlowEdges E) F v)
    (hright_sum : ∑ v ∈ rightV, netInflow (toFlowEdges E) F v = 1)
    (hright_u : ∀ v ∈ rightV, |u v - uB| ≤ M)
    (hleft_nonneg : ∀ v ∈ leftV, 0 ≤ -netInflow (toFlowEdges E) F v)
    (hleft_sum : ∑ v ∈ leftV, (-netInflow (toFlowEdges E) F v) = 1)
    (hleft_u : ∀ v ∈ leftV, |u v| ≤ M)
    (herr : ∀ e ∈ E, |lenTerm e - edgeFlux F e * (u e.cPlus - u e.cMinus)| ≤ errTerm e) :
    uB - 2 * M - ∑ e ∈ E, errTerm e ≤ ∑ e ∈ E, lenTerm e := by
  have hb := eq19_finite_edge_bound E F u lenTerm errTerm IntV leftV rightV uB M
    hcover hdisj_int hdisj_lr hcons
    hright_nonneg hright_sum hright_u
    hleft_nonneg hleft_sum hleft_u herr
  have hneg := (abs_le.mp hb).1
  linarith

end FejesToth.RealSignedFlow
