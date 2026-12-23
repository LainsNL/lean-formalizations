module

public import FejesToth.VoronoiFinite

@[expose] public section

/-!
# FejesToth.EdgeTypes

Canonical shared geometry interface for real Voronoi/Delaunay edges across all
modules (`VoronoiEdges`, `EdgeMassBound`, `VertexConservation`, `LinewiseIBP`,
`DualCellArea`, `RealSignedFlow`).

## Orientation Convention
Every positive-length Voronoi edge `e* = [cMinus, cPlus] = V_p ∩ V_q` between
two distinct sites `p, q ∈ S` is canonically oriented so that:
- `τ = (cPlus - cMinus) / ℓ` satisfies `τ 0 > 0 ∨ (τ 0 = 0 ∧ τ 1 > 0)` (so `τ 0 ≥ 0`,
  and vertical edges point upward `τ = (0, 1)`).
- `n = rot90 τ = (-τ 1, τ 0) = (q - p) / a`, so `q` is the **left** site and
  `p` is the **right** site as one traverses `e*` from `cMinus` to `cPlus`.
-/

namespace FejesToth

/-- Counterclockwise 90-degree rotation on `Plane = EuclideanSpace ℝ (Fin 2)`:
`(x, y) ↦ (-y, x)`. -/
noncomputable def rot90 (v : Plane) : Plane :=
  WithLp.toLp 2 ![-(v 1), v 0]

@[simp] lemma rot90_apply_zero (v : Plane) : rot90 v 0 = -(v 1) := rfl
@[simp] lemma rot90_apply_one (v : Plane) : rot90 v 1 = v 0 := rfl

lemma rot90_add (u v : Plane) : rot90 (u + v) = rot90 u + rot90 v := by
  ext i; fin_cases i <;> simp [rot90]; ring

lemma rot90_sub (u v : Plane) : rot90 (u - v) = rot90 u - rot90 v := by
  ext i; fin_cases i <;> simp [rot90]; ring

lemma rot90_smul (c : ℝ) (v : Plane) : rot90 (c • v) = c • rot90 v := by
  ext i; fin_cases i <;> simp [rot90]

lemma rot90_neg (v : Plane) : rot90 (-v) = -rot90 v := by
  ext i; fin_cases i <;> simp [rot90]

lemma rot90_rot90 (v : Plane) : rot90 (rot90 v) = -v := by
  ext i; fin_cases i <;> simp [rot90]

lemma norm_rot90 (v : Plane) : ‖rot90 v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp [Fin.sum_univ_two, rot90]
  ring

lemma inner_rot90_self (v : Plane) : inner ℝ v (rot90 v) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [Fin.sum_univ_two, dotProduct, rot90]
  ring

lemma inner_self_rot90 (v : Plane) : inner ℝ (rot90 v) v = 0 := by
  rw [real_inner_comm]
  exact inner_rot90_self v

lemma inner_rot90_rot90 (u v : Plane) : inner ℝ (rot90 u) (rot90 v) = inner ℝ u v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp [Fin.sum_univ_two, dotProduct, rot90]
  ring

/-- 2D determinant / cross product `u_x v_y - u_y v_x = inner ℝ (rot90 u) v`. -/
noncomputable def cross2 (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

lemma cross2_eq_inner_rot90 (u v : Plane) : cross2 u v = inner ℝ (rot90 u) v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [Fin.sum_univ_two, dotProduct, rot90, cross2]
  ring

lemma cross2_antisymm (u v : Plane) : cross2 u v = -cross2 v u := by
  simp [cross2]; ring

/-- Canonical tangent orientation: `τ_x > 0`, or vertical pointing upward (`τ_x = 0 ∧ τ_y > 0`). -/
def CanonTauOriented (τ : Plane) : Prop :=
  0 < τ 0 ∨ (τ 0 = 0 ∧ 0 < τ 1)

lemma CanonTauOriented.x_nonneg {τ : Plane} (h : CanonTauOriented τ) : 0 ≤ τ 0 := by
  rcases h with hx | ⟨hx, _⟩ <;> linarith

lemma CanonTauOriented.not_neg {τ : Plane} (h : CanonTauOriented τ) :
    ¬ CanonTauOriented (-τ) := by
  intro hneg
  rcases h with hx | ⟨hx, hy⟩
  · rcases hneg with hnx | ⟨hnx, _⟩
    · simp at hnx; linarith
    · simp at hnx; linarith
  · rcases hneg with hnx | ⟨hnx, hny⟩
    · simp at hnx; linarith
    · simp at hny; linarith

lemma canonTauOriented_or_neg {τ : Plane} (hτ : τ ≠ 0) :
    CanonTauOriented τ ∨ CanonTauOriented (-τ) := by
  by_cases hx : 0 < τ 0
  · exact Or.inl (Or.inl hx)
  · by_cases hx' : τ 0 < 0
    · exact Or.inr (Or.inl (by simp; linarith))
    · have hx0 : τ 0 = 0 := le_antisymm (not_lt.mp hx) (not_lt.mp hx')
      by_cases hy : 0 < τ 1
      · exact Or.inl (Or.inr ⟨hx0, hy⟩)
      · have hy' : τ 1 < 0 := by
          rcases lt_or_eq_of_le (not_lt.mp hy) with hlt | heq
          · exact hlt
          · exfalso; apply hτ; ext i; fin_cases i <;> assumption
        exact Or.inr (Or.inr ⟨by simp [hx0], by simp; linarith⟩)

/-- Canonical positive-length Voronoi/Delaunay edge record for a site set `S : Set Plane`.
Two edges with the same underlying unordered site pair `{pSite, qSite}` and segment
are uniquely determined by `CanonTauOriented` and `qSite - pSite = a • rot90 τ`. -/
structure VoronoiEdge (S : Set Plane) where
  /-- Right site (as one moves along `e*` from `cMinus` to `cPlus`). -/
  pSite : Plane
  /-- Left site (as one moves along `e*` from `cMinus` to `cPlus`). -/
  qSite : Plane
  /-- Starting Voronoi vertex `c_-`. -/
  cMinus : Plane
  /-- Ending Voronoi vertex `c_+`. -/
  cPlus : Plane
  hpS : pSite ∈ S
  hqS : qSite ∈ S
  hpq : pSite ≠ qSite
  hc_ne : cMinus ≠ cPlus
  /-- The closed segment `[cMinus, cPlus]` is the exact intersection `V_p ∩ V_q`. -/
  cell_inter_eq : voronoiCell S pSite ∩ voronoiCell S qSite = segment ℝ cMinus cPlus
  /-- Canonical tangent orientation (`τ_x > 0` or `τ_x = 0 ∧ τ_y > 0`). -/
  tau_oriented : CanonTauOriented ((dist cMinus cPlus)⁻¹ • (cPlus - cMinus))
  /-- Orthogonal frame orientation: `(q - p)/a = rot90 τ` (so `q` is left, `p` is right). -/
  normal_eq :
    (dist pSite qSite)⁻¹ • (qSite - pSite) =
      rot90 ((dist cMinus cPlus)⁻¹ • (cPlus - cMinus))

namespace VoronoiEdge

variable {S : Set Plane} (e : VoronoiEdge S)

/-- Dual Delaunay edge length `a_e = |q - p|`. -/
noncomputable def a : ℝ := dist e.pSite e.qSite

/-- Voronoi edge length `ℓ_e = |c_+ - c_-|`. -/
noncomputable def ell : ℝ := dist e.cMinus e.cPlus

/-- Unit tangent vector `τ_e = (c_+ - c_-) / ℓ_e`. -/
noncomputable def tau : Plane := (e.ell)⁻¹ • (e.cPlus - e.cMinus)

/-- Unit normal vector `n_e = rot90 τ_e = (q - p) / a_e`. -/
noncomputable def normal : Plane := rot90 e.tau

/-- Midpoint `m_e = (c_- + c_+) / 2` of the Voronoi edge `e*`. -/
noncomputable def mid : Plane := ((1 : ℝ) / 2) • (e.cMinus + e.cPlus)

/-- The closed Voronoi edge segment `e* = [c_-, c_+]`. -/
def voronoiSeg : Set Plane := segment ℝ e.cMinus e.cPlus

/-- The open Voronoi edge segment `(c_-, c_+)`. -/
def voronoiOpenSeg : Set Plane := openSegment ℝ e.cMinus e.cPlus

/-- The closed dual Delaunay segment `e = [p, q]`. -/
def dualSeg : Set Plane := segment ℝ e.pSite e.qSite

lemma a_pos : 0 < e.a := dist_pos.mpr e.hpq

lemma ell_pos : 0 < e.ell := dist_pos.mpr e.hc_ne

lemma norm_tau : ‖e.tau‖ = 1 := by
  unfold tau ell
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (dist_pos.mpr e.hc_ne),
    dist_comm, dist_eq_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr e.hc_ne.symm))

lemma norm_normal : ‖e.normal‖ = 1 := by
  unfold normal
  rw [norm_rot90, e.norm_tau]

lemma normal_eq_site_dir : e.normal = (e.a)⁻¹ • (e.qSite - e.pSite) := by
  unfold normal tau a ell
  exact e.normal_eq.symm

lemma q_sub_p : e.qSite - e.pSite = e.a • e.normal := by
  rw [e.normal_eq_site_dir, smul_smul, mul_inv_cancel₀ (ne_of_gt e.a_pos), one_smul]

lemma cPlus_sub_cMinus : e.cPlus - e.cMinus = e.ell • e.tau := by
  unfold tau
  rw [smul_smul, mul_inv_cancel₀ (ne_of_gt e.ell_pos), one_smul]

lemma inner_tau_normal : inner ℝ e.tau e.normal = 0 :=
  inner_rot90_self e.tau

lemma tau_x_nonneg : 0 ≤ e.tau 0 := e.tau_oriented.x_nonneg

lemma cMinus_mem_voronoiCell_p : e.cMinus ∈ voronoiCell S e.pSite := by
  have h : e.cMinus ∈ segment ℝ e.cMinus e.cPlus := left_mem_segment ℝ _ _
  rw [← e.cell_inter_eq] at h
  exact h.1

lemma cMinus_mem_voronoiCell_q : e.cMinus ∈ voronoiCell S e.qSite := by
  have h : e.cMinus ∈ segment ℝ e.cMinus e.cPlus := left_mem_segment ℝ _ _
  rw [← e.cell_inter_eq] at h
  exact h.2

lemma cPlus_mem_voronoiCell_p : e.cPlus ∈ voronoiCell S e.pSite := by
  have h : e.cPlus ∈ segment ℝ e.cMinus e.cPlus := right_mem_segment ℝ _ _
  rw [← e.cell_inter_eq] at h
  exact h.1

lemma cPlus_mem_voronoiCell_q : e.cPlus ∈ voronoiCell S e.qSite := by
  have h : e.cPlus ∈ segment ℝ e.cMinus e.cPlus := right_mem_segment ℝ _ _
  rw [← e.cell_inter_eq] at h
  exact h.2

lemma mem_voronoiCells_of_mem_seg {y : Plane} (hy : y ∈ e.voronoiSeg) :
    y ∈ voronoiCell S e.pSite ∧ y ∈ voronoiCell S e.qSite := by
  rwa [voronoiSeg, ← e.cell_inter_eq] at hy

/-- Every point `y ∈ e*` is equidistant from `pSite` and `qSite`. -/
lemma dist_p_eq_dist_q_of_mem_seg {y : Plane} (hy : y ∈ e.voronoiSeg) :
    dist y e.pSite = dist y e.qSite := by
  obtain ⟨hp, hq⟩ := e.mem_voronoiCells_of_mem_seg hy
  exact le_antisymm (hp e.qSite e.hqS) (hq e.pSite e.hpS)

/-- Every point of `e*` lies in the doubly-covered region `twice p`. -/
lemma voronoiSeg_subset_twice {ι : Type*} (p : ι → Plane)
    (hcover : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (hS : S = sites p) (e : VoronoiEdge S) :
    e.voronoiSeg ⊆ {z | twice p z} := by
  intro y hy
  rw [voronoiSeg, ← e.cell_inter_eq] at hy
  subst hS
  exact voronoiEdge_subset_twice p e.hpS e.hqS e.hpq hcover hy

/-- Geometric bounds: for any unit-disk covering, `a_e ≤ 2`, `ℓ_e ≤ 2`, and
every `z ∈ e`, `y ∈ e*` satisfy `dist z y ≤ 1`. -/
lemma dist_le_one_of_mem_voronoiSeg {ι : Type*} (p : ι → Plane)
    (hcover : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (hS : S = sites p) (e : VoronoiEdge S) {y : Plane} (hy : y ∈ e.voronoiSeg) :
    dist y e.pSite ≤ 1 ∧ dist y e.qSite ≤ 1 := by
  obtain ⟨hp, hq⟩ := e.mem_voronoiCells_of_mem_seg hy
  subst hS
  exact ⟨voronoiCell_subset_closedBall p e.pSite hcover hp,
         voronoiCell_subset_closedBall p e.qSite hcover hq⟩

lemma a_le_two {ι : Type*} (p : ι → Plane)
    (hcover : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (hS : S = sites p) (e : VoronoiEdge S) : e.a ≤ 2 := by
  have hc := e.dist_le_one_of_mem_voronoiSeg p hcover hS (left_mem_segment ℝ _ _)
  unfold a
  calc dist e.pSite e.qSite
      ≤ dist e.pSite e.cMinus + dist e.cMinus e.qSite := dist_triangle _ _ _
    _ = dist e.cMinus e.pSite + dist e.cMinus e.qSite := by rw [dist_comm e.pSite e.cMinus]
    _ ≤ 1 + 1 := add_le_add hc.1 hc.2
    _ = 2 := by norm_num

lemma ell_le_two {ι : Type*} (p : ι → Plane)
    (hcover : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (hS : S = sites p) (e : VoronoiEdge S) : e.ell ≤ 2 := by
  have h1 := (e.dist_le_one_of_mem_voronoiSeg p hcover hS (left_mem_segment ℝ _ _)).1
  have h2 := (e.dist_le_one_of_mem_voronoiSeg p hcover hS (right_mem_segment ℝ _ _)).1
  unfold ell
  calc dist e.cMinus e.cPlus
      ≤ dist e.cMinus e.pSite + dist e.pSite e.cPlus := dist_triangle _ _ _
    _ = dist e.cMinus e.pSite + dist e.cPlus e.pSite := by rw [dist_comm e.pSite e.cPlus]
    _ ≤ 1 + 1 := add_le_add h1 h2
    _ = 2 := by norm_num

/-- Every `z ∈ e = [p, q]` and `y ∈ e* = [c_-, c_+]` satisfy `dist z y ≤ 1`. -/
lemma dist_dual_voronoi_le_one {ι : Type*} (p : ι → Plane)
    (hcover : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    (hS : S = sites p) (e : VoronoiEdge S) {z y : Plane}
    (hz : z ∈ e.dualSeg) (hy : y ∈ e.voronoiSeg) :
    dist z y ≤ 1 := by
  obtain ⟨hp, hq⟩ := e.dist_le_one_of_mem_voronoiSeg p hcover hS hy
  have hball : e.dualSeg ⊆ Metric.closedBall y 1 := by
    have hconv : Convex ℝ (Metric.closedBall y 1) := convex_closedBall y 1
    exact hconv.segment_subset (by simpa [Metric.mem_closedBall, dist_comm] using hp)
      (by simpa [Metric.mem_closedBall, dist_comm] using hq)
  simpa [Metric.mem_closedBall] using hball hz

end VoronoiEdge

end FejesToth
