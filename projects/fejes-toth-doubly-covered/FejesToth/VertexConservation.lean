module

public import FejesToth.EdgeTypes

@[expose] public section

/-!
# FejesToth.VertexConservation

Exact conservation laws at arbitrary-degree (including degenerate `≥ 4` cocircular)
Voronoi vertices `c` via the slope method, avoiding polar-angle sorting:

1. **Strict local gap** (`nearestSites_radius_pos`, `nearestSites_local_gap`):
   When `N = nearestSites p hlf hcov c` has `N.card ≥ 3`, its common radius `R_c` is
   strictly positive and there exists `δ > 0` such that every `y ∈ closedBall c δ`
   strictly prefers every site in `N` over every site in `sites p \ N`.

2. **Slope-method local star** (`vertex_slope_decomp`, `vertex_slope_A_pos`,
   `vertex_slope_injective`, `vertex_ray_iff_slope`, `vertex_site_unique_neighbors`,
   `vertex_site_exists_ray_min`, `vertex_site_exists_ray_max`):
   For each `s ∈ N`, decomposing `s - q = A_q • u + B_q • rot90 u` (with `u = s - c`)
   gives `A_q = ‖s - q‖² / (2 R_c²) > 0` and pairwise distinct slopes `m_q = B_q / A_q`
   on `N \ {s}`. Small steps `c + ε • d` keep `s` nearest iff `X + m_q Y ≥ 0` for all
   `q ∈ N \ {s}`, with equality forced uniquely to `q_min` (when `Y > 0`) or `q_max`
   (when `Y < 0`).

3. **Exact scalar and vector conservation** (`vertex_conservation_scalar`,
   `vertex_conservation_vector`):
   For any finite set `incEdges` containing all real Voronoi edges incident to `c`,
   - `∑ e ∈ incEdges, outSign c e * (F e.qSite - F e.pSite) = 0` for every `F : Plane → ℝ`,
   - `∑ e ∈ incEdges, (outSign c e * e.a) • e.tau = 0`.
-/

namespace FejesToth

universe u

section VertexHelpers

/-- Canonical outgoing sign at vertex `c`: `+1` if `e` leaves `c`, `-1` if `e` enters `c`. -/
noncomputable def outSign {S : Set Plane} (c : Plane) (e : VoronoiEdge S) : ℝ :=
  if e.cMinus = c then 1 else -1

/-- Outgoing unit tangent vector of an edge `e` at vertex `c`. -/
noncomputable def outDir {S : Set Plane} (c : Plane) (e : VoronoiEdge S) : Plane :=
  outSign c e • e.tau

/-- Right site when traversing edge `e` outward from vertex `c`. -/
noncomputable def outRight {S : Set Plane} (c : Plane) (e : VoronoiEdge S) : Plane :=
  if e.cMinus = c then e.pSite else e.qSite

/-- Left site when traversing edge `e` outward from vertex `c`. -/
noncomputable def outLeft {S : Set Plane} (c : Plane) (e : VoronoiEdge S) : Plane :=
  if e.cMinus = c then e.qSite else e.pSite

lemma outSign_mul_diff {S : Set Plane} (c : Plane) (e : VoronoiEdge S) (F : Plane → ℝ) :
    outSign c e * (F e.qSite - F e.pSite) = F (outLeft c e) - F (outRight c e) := by
  unfold outSign outLeft outRight
  split_ifs <;> ring

lemma outLeft_sub_outRight {S : Set Plane} (c : Plane) (e : VoronoiEdge S) :
    outLeft c e - outRight c e = e.a • rot90 (outDir c e) := by
  have hqp : e.qSite - e.pSite = e.a • rot90 e.tau := e.q_sub_p
  unfold outLeft outRight outDir outSign
  split_ifs
  · simpa [one_smul] using hqp
  · simp only [neg_one_smul, rot90_neg, smul_neg]
    have : e.pSite - e.qSite = -(e.qSite - e.pSite) := by abel
    rw [this, hqp]

lemma outDir_ne_zero {S : Set Plane} (c : Plane) (e : VoronoiEdge S) :
    outDir c e ≠ 0 := by
  unfold outDir outSign
  intro h
  have hnorm : ‖(if e.cMinus = c then (1 : ℝ) else -1) • e.tau‖ = 0 := by
    rw [h, norm_zero]
  rw [norm_smul, e.norm_tau, mul_one, Real.norm_eq_abs] at hnorm
  split_ifs at hnorm <;> norm_num at hnorm

lemma outRight_ne_outLeft {S : Set Plane} (c : Plane) (e : VoronoiEdge S) :
    outRight c e ≠ outLeft c e := by
  unfold outRight outLeft
  split_ifs
  · exact e.hpq
  · exact e.hpq.symm

lemma norm_outDir {S : Set Plane} (c : Plane) (e : VoronoiEdge S) :
    ‖outDir c e‖ = 1 := by
  unfold outDir outSign
  rw [norm_smul, e.norm_tau, mul_one, Real.norm_eq_abs]
  split_ifs <;> norm_num

/-- A small positive step from `c` along `outDir c e` remains in the closed segment `e*`. -/
lemma step_mem_voronoiSeg_of_incident {S : Set Plane} {c : Plane} {e : VoronoiEdge S}
    (hinc : e.cMinus = c ∨ e.cPlus = c) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ e.ell) :
    c + ε • outDir c e ∈ e.voronoiSeg := by
  have ht0 : 0 ≤ ε / e.ell := div_nonneg hε0 e.ell_pos.le
  have ht1 : ε / e.ell ≤ 1 := (div_le_one e.ell_pos).mpr hε
  unfold VoronoiEdge.voronoiSeg segment
  rcases hinc with hm | hp
  · refine ⟨1 - ε / e.ell, ε / e.ell, by linarith, ht0, by ring, ?_⟩
    unfold outDir outSign
    rw [ite_eq_left hm, one_smul, ← hm]
    have hsub := e.cPlus_sub_cMinus
    have : (1 - ε / e.ell) • e.cMinus + (ε / e.ell) • e.cPlus =
        e.cMinus + (ε / e.ell) • (e.cPlus - e.cMinus) := by
      simp [sub_smul, smul_sub]; abel
    rw [this, hsub, smul_smul, div_mul_cancel₀ _ e.ell_pos.ne']
  · by_cases hm : e.cMinus = c
    · refine ⟨1 - ε / e.ell, ε / e.ell, by linarith, ht0, by ring, ?_⟩
      unfold outDir outSign
      rw [ite_eq_left hm, one_smul, ← hm]
      have hsub := e.cPlus_sub_cMinus
      have : (1 - ε / e.ell) • e.cMinus + (ε / e.ell) • e.cPlus =
          e.cMinus + (ε / e.ell) • (e.cPlus - e.cMinus) := by
        simp [sub_smul, smul_sub]; abel
      rw [this, hsub, smul_smul, div_mul_cancel₀ _ e.ell_pos.ne']
    · refine ⟨ε / e.ell, 1 - ε / e.ell, ht0, by linarith, by ring, ?_⟩
      unfold outDir outSign
      rw [ite_eq_right hm, neg_one_smul, smul_neg, ← hp]
      have hsub := e.cPlus_sub_cMinus
      have : (ε / e.ell) • e.cMinus + (1 - ε / e.ell) • e.cPlus =
          e.cPlus - (ε / e.ell) • (e.cPlus - e.cMinus) := by
        simp [sub_smul, smul_sub]; abel
      rw [this, hsub, smul_smul, div_mul_cancel₀ _ e.ell_pos.ne', sub_eq_add_neg]

private lemma dist_le_of_mem_segment {a b x y : Plane}
    (ha : a ∈ segment ℝ x y) (hb : b ∈ segment ℝ x y) :
    dist a b ≤ dist x y := by
  obtain ⟨u₁, v₁, hu₁, hv₁, hsum₁, rfl⟩ := ha
  obtain ⟨u₂, v₂, hu₂, hv₂, hsum₂, rfl⟩ := hb
  have hsub : (u₁ • x + v₁ • y) - (u₂ • x + v₂ • y) = (u₁ - u₂) • (x - y) := by
    have hv : v₁ - v₂ = -(u₁ - u₂) := by linarith
    calc (u₁ • x + v₁ • y) - (u₂ • x + v₂ • y)
        = (u₁ - u₂) • x + (v₁ - v₂) • y := by simp [sub_smul]; abel
      _ = (u₁ - u₂) • x + (-(u₁ - u₂)) • y := by rw [hv]
      _ = (u₁ - u₂) • (x - y) := by rw [neg_smul, smul_sub]; abel
  rw [dist_eq_norm, dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs]
  have habs : |u₁ - u₂| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  nlinarith [norm_nonneg (x - y)]

private lemma segment_eq_endpoints {a b x y : Plane}
    (h : segment ℝ a b = segment ℝ x y) (hab : a ≠ b) :
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  have ha : a ∈ segment ℝ x y := by rw [← h]; exact left_mem_segment ℝ a b
  have hb : b ∈ segment ℝ x y := by rw [← h]; exact right_mem_segment ℝ a b
  have hx : x ∈ segment ℝ a b := by rw [h]; exact left_mem_segment ℝ x y
  have hy : y ∈ segment ℝ a b := by rw [h]; exact right_mem_segment ℝ x y
  have hdeq : dist a b = dist x y :=
    le_antisymm (dist_le_of_mem_segment ha hb) (dist_le_of_mem_segment hx hy)
  obtain ⟨u₁, v₁, hu₁, hv₁, hsum₁, ha_eq⟩ := ha
  obtain ⟨u₂, v₂, hu₂, hv₂, hsum₂, hb_eq⟩ := hb
  have hsub : a - b = (u₁ - u₂) • (x - y) := by
    rw [← ha_eq, ← hb_eq]
    have hv : v₁ - v₂ = -(u₁ - u₂) := by linarith
    calc (u₁ • x + v₁ • y) - (u₂ • x + v₂ • y)
        = (u₁ - u₂) • x + (v₁ - v₂) • y := by simp [sub_smul]; abel
      _ = (u₁ - u₂) • x + (-(u₁ - u₂)) • y := by rw [hv]
      _ = (u₁ - u₂) • (x - y) := by rw [neg_smul, smul_sub]; abel
  have hdpos : 0 < dist x y := hdeq ▸ dist_pos.mpr hab
  have habs_eq : |u₁ - u₂| = 1 := by
    have hnorm : dist a b = |u₁ - u₂| * dist x y := by
      rw [dist_eq_norm, dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs]
    rw [hdeq] at hnorm
    nlinarith
  rcases eq_or_eq_neg_of_abs_eq habs_eq with h1 | h1
  · left
    have hu1 : u₁ = 1 := by linarith
    have hv1 : v₁ = 0 := by linarith
    have hu2 : u₂ = 0 := by linarith
    have hv2 : v₂ = 1 := by linarith
    exact ⟨by rw [← ha_eq, hu1, hv1]; simp, by rw [← hb_eq, hu2, hv2]; simp⟩
  · right
    have hu1 : u₁ = 0 := by linarith
    have hv1 : v₁ = 1 := by linarith
    have hu2 : u₂ = 1 := by linarith
    have hv2 : v₂ = 0 := by linarith
    exact ⟨by rw [← ha_eq, hu1, hv1]; simp, by rw [← hb_eq, hu2, hv2]; simp⟩

/-- Two `VoronoiEdge` records with the same underlying unordered site pair are equal. -/
lemma VoronoiEdge.eq_of_unordered_sites_eq {S : Set Plane} {e₁ e₂ : VoronoiEdge S}
    (hsites : (e₁.pSite = e₂.pSite ∧ e₁.qSite = e₂.qSite) ∨
              (e₁.pSite = e₂.qSite ∧ e₁.qSite = e₂.pSite)) :
    e₁ = e₂ := by
  have hseg : segment ℝ e₁.cMinus e₁.cPlus = segment ℝ e₂.cMinus e₂.cPlus := by
    rw [← e₁.cell_inter_eq, ← e₂.cell_inter_eq]
    rcases hsites with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · rw [hp, hq]
    · rw [hp, hq, Set.inter_comm]
  have hends : e₁.cMinus = e₂.cMinus ∧ e₁.cPlus = e₂.cPlus := by
    rcases segment_eq_endpoints hseg e₁.hc_ne with h | ⟨hm, hp⟩
    · exact h
    · exfalso
      have hneg : (dist e₂.cMinus e₂.cPlus)⁻¹ • (e₂.cPlus - e₂.cMinus) =
          -((dist e₁.cMinus e₁.cPlus)⁻¹ • (e₁.cPlus - e₁.cMinus)) := by
        rw [hm, hp, dist_comm e₂.cPlus e₂.cMinus, ← smul_neg, neg_sub]
      have := e₂.tau_oriented
      rw [hneg] at this
      exact e₁.tau_oriented.not_neg this
  have hs : e₁.pSite = e₂.pSite ∧ e₁.qSite = e₂.qSite := by
    rcases hsites with h | ⟨hp, hq⟩
    · exact h
    · exfalso
      have hneg : e₂.normal = -e₁.normal := by
        rw [e₂.normal_eq_site_dir, e₁.normal_eq_site_dir]
        unfold VoronoiEdge.a
        rw [hp, hq, dist_comm e₂.qSite e₂.pSite, ← smul_neg, neg_sub]
      have hsame : e₂.normal = e₁.normal := by
        unfold VoronoiEdge.normal VoronoiEdge.tau VoronoiEdge.ell
        rw [hends.1, hends.2]
      have heq0 : e₁.normal = 0 := by
        ext i
        have := congrArg (fun v : Plane => v i) (hsame.symm.trans hneg)
        simp only [PiLp.neg_apply, PiLp.zero_apply] at this ⊢
        linarith
      have h1 := e₁.norm_normal
      rw [heq0, norm_zero] at h1
      norm_num at h1
  cases e₁; cases e₂
  simp_all

end VertexHelpers

section LocalGap

/-- If a Voronoi vertex `c` has at least `3` nearest sites, its circumradius `R_c` is strictly positive. -/
theorem nearestSites_radius_pos {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {c : Plane} (hcard : 3 ≤ (nearestSites p hlf hcov c).card) :
    ∃ R_c : ℝ, 0 < R_c ∧ R_c ≤ 1 ∧
      ∀ s ∈ nearestSites p hlf hcov c, dist s c = R_c := by
  obtain ⟨R_c, hR0, hR1, hsphere⟩ := nearestSites_subset_sphere p hlf hcov c
  have hmem : ∀ s ∈ nearestSites p hlf hcov c, dist s c = R_c := fun s hs =>
    Metric.mem_sphere.mp (hsphere hs)
  have hR_pos : 0 < R_c := by
    rcases lt_or_eq_of_le hR0 with hlt | heq
    · exact hlt
    · exfalso
      have hsub : nearestSites p hlf hcov c ⊆ {c} := fun s hs => by
        rw [Finset.mem_singleton]
        exact dist_eq_zero.mp ((hmem s hs).trans heq.symm)
      have := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at this
      omega
  exact ⟨R_c, hR_pos, hR1, hmem⟩

/-- Strict local gap around a Voronoi vertex `c`: there exists `δ > 0` such that
every `y ∈ closedBall c δ` is strictly closer to every site in `nearestSites c`
than to every site in `sites p \ nearestSites c`. -/
theorem nearestSites_local_gap {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {c : Plane} (hcard : 3 ≤ (nearestSites p hlf hcov c).card) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ y ∈ Metric.closedBall c δ,
        (∀ s ∈ nearestSites p hlf hcov c, ∀ q ∈ sites p,
          q ∉ nearestSites p hlf hcov c → dist y s < dist y q) := by
  obtain ⟨R_c, hR_pos, hR1, hsphere⟩ := nearestSites_radius_pos p hlf hcov hcard
  let N := nearestSites p hlf hcov c
  let S := activeSitesInBall p hlf hcov c 1 (by norm_num)
  let F := S.filter (fun q => q ∉ N)
  have hdist_gt : ∀ q ∈ sites p, q ∉ N → R_c < dist c q := by
    intro q hq hqN
    obtain ⟨s₀, hs₀⟩ := nearestSites_nonempty p hlf hcov c
    obtain ⟨_, hvs₀⟩ := (mem_nearestSites p hlf hcov c).mp hs₀
    have hle : R_c ≤ dist c q := by
      have := hvs₀ q hq
      rwa [dist_comm c s₀, hsphere s₀ hs₀] at this
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      apply hqN
      rw [mem_nearestSites]
      refine ⟨hq, fun r hr => ?_⟩
      rw [← heq]
      have := hvs₀ r hr
      rwa [dist_comm c s₀, hsphere s₀ hs₀] at this
  by_cases hF : F.Nonempty
  · let m : ℝ := F.inf' hF (fun q => dist c q)
    have hR_lt_m : R_c < m := by
      refine (Finset.lt_inf'_iff hF).mpr fun q hq => ?_
      have ⟨hqS, hqN⟩ := Finset.mem_filter.mp hq
      exact hdist_gt q ((mem_activeSitesInBall p hlf hcov c 1 (by norm_num)).mp hqS).1 hqN
    let δ : ℝ := min ((m - R_c) / 3) (1 / 4)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ_le1 : δ ≤ (m - R_c) / 3 := min_le_left _ _
    have hδ_le2 : δ ≤ 1 / 4 := min_le_right _ _
    refine ⟨δ, hδ_pos, by linarith, fun y hy s hs q hq hqN => ?_⟩
    have hyc : dist y c ≤ δ := Metric.mem_closedBall.mp hy
    have hys : dist y s ≤ δ + R_c := by
      calc dist y s ≤ dist y c + dist c s := dist_triangle y c s
        _ = dist y c + dist s c := by rw [dist_comm c s]
        _ ≤ δ + R_c := add_le_add hyc (hsphere s hs).le
    by_cases hqS : q ∈ S
    · have hm_le : m ≤ dist c q := Finset.inf'_le _ (Finset.mem_filter.mpr ⟨hqS, hqN⟩)
      have htri : dist c q ≤ dist c y + dist y q := dist_triangle c y q
      rw [dist_comm c y] at htri
      linarith
    · have hq_gt : 3 < dist q c := by
        by_contra hnot
        have : dist q c ≤ (1 : ℝ) + 2 := by linarith
        exact hqS ((mem_activeSitesInBall p hlf hcov c 1 (by norm_num)).mpr ⟨hq, this⟩)
      have htri : dist q c ≤ dist q y + dist y c := dist_triangle q y c
      rw [dist_comm q y] at htri
      linarith
  · refine ⟨1 / 4, by norm_num, by norm_num, fun y hy s hs q hq hqN => ?_⟩
    have hyc : dist y c ≤ 1 / 4 := Metric.mem_closedBall.mp hy
    have hys : dist y s ≤ 1 / 4 + R_c := by
      calc dist y s ≤ dist y c + dist c s := dist_triangle y c s
        _ = dist y c + dist s c := by rw [dist_comm c s]
        _ ≤ 1 / 4 + R_c := add_le_add hyc (hsphere s hs).le
    have hqS : q ∉ S := fun hmem => hF ⟨q, Finset.mem_filter.mpr ⟨hmem, hqN⟩⟩
    have hq_gt : 3 < dist q c := by
      by_contra hnot
      have : dist q c ≤ (1 : ℝ) + 2 := by linarith
      exact hqS ((mem_activeSitesInBall p hlf hcov c 1 (by norm_num)).mpr ⟨hq, this⟩)
    have htri : dist q c ≤ dist q y + dist y c := dist_triangle q y c
    rw [dist_comm q y] at htri
    linarith

/-- On `closedBall c δ` (from `nearestSites_local_gap`), any site whose Voronoi cell
contains `y` must belong to `nearestSites c`. -/
lemma mem_nearestSites_of_mem_voronoiCell_near {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {c y s : Plane} {δ : ℝ}
    (hgap : ∀ z ∈ Metric.closedBall c δ,
      ∀ s' ∈ nearestSites p hlf hcov c, ∀ q ∈ sites p,
        q ∉ nearestSites p hlf hcov c → dist z s' < dist z q)
    (hcard : 3 ≤ (nearestSites p hlf hcov c).card)
    (hy : y ∈ Metric.closedBall c δ) (hs : s ∈ sites p)
    (hv : y ∈ voronoiCell (sites p) s) :
    s ∈ nearestSites p hlf hcov c := by
  by_contra hsN
  obtain ⟨s₀, hs₀⟩ := nearestSites_nonempty p hlf hcov c
  have hlt := hgap y hy s₀ hs₀ s hs hsN
  have hs₀_site : s₀ ∈ sites p := ((mem_nearestSites p hlf hcov c).mp hs₀).1
  have hle : dist y s ≤ dist y s₀ := hv s₀ hs₀_site
  linarith

end LocalGap

section SlopeMethod

/-- Orthogonal basis decomposition in the frame `(u, rot90 u)` with `‖u‖ = R_c > 0`. -/
lemma vertex_ortho_decomp {u : Plane} {R_c : ℝ} (hR : 0 < R_c) (hu : ‖u‖ = R_c) (v : Plane) :
    v = (inner ℝ v u / R_c ^ 2) • u + (inner ℝ v (rot90 u) / R_c ^ 2) • rot90 u := by
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = R_c ^ 2 := by
    have : ‖u‖ ^ 2 = R_c ^ 2 := by rw [hu]
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at this
    simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using this
  have hR2 : R_c ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
  ext i
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  fin_cases i <;>
  · simp [Fin.sum_univ_two, dotProduct, rot90]
    field_simp [hR2]
    rw [← hu_sq]
    ring

/-- Inner product identity in the orthogonal frame `(u, rot90 u)`. -/
lemma vertex_inner_decomp {u : Plane} {R_c : ℝ} (hR : 0 < R_c) (hu : ‖u‖ = R_c) (v d : Plane) :
    inner ℝ v d =
      (inner ℝ v u / R_c ^ 2) * inner ℝ u d +
      (inner ℝ v (rot90 u) / R_c ^ 2) * inner ℝ (rot90 u) d := by
  conv_lhs => rw [vertex_ortho_decomp hR hu v]
  rw [inner_add_left, inner_smul_left, inner_smul_left]
  simp

/-- Slope coordinate `m_q = B_q / A_q = ⟨s - q, rot90 (s - c)⟩ / ⟨s - q, s - c⟩`. -/
noncomputable def vertexSlope (s c q : Plane) : ℝ :=
  inner ℝ (s - q) (rot90 (s - c)) / inner ℝ (s - q) (s - c)

/-- Cocircularity implies `⟨s - q, s - c⟩ = ‖s - q‖² / 2 > 0` for `q ≠ s`. -/
lemma vertex_inner_u_pos {s c q : Plane} {R_c : ℝ}
    (hs : dist s c = R_c) (hq : dist q c = R_c) (hne : q ≠ s) :
    inner ℝ (s - q) (s - c) = ‖s - q‖ ^ 2 / 2 ∧ 0 < inner ℝ (s - q) (s - c) := by
  have husq : ‖s - c‖ ^ 2 = R_c ^ 2 := by rw [← dist_eq_norm, hs]
  have hqsq : ‖q - c‖ ^ 2 = R_c ^ 2 := by rw [← dist_eq_norm, hq]
  have hsq : ‖s - q‖ ^ 2 = 2 * inner ℝ (s - q) (s - c) := by
    have hsub : s - q = (s - c) - (q - c) := by abel
    have h1 : ‖(s - c) - (q - c)‖ ^ 2 =
        ‖s - c‖ ^ 2 - 2 * inner ℝ (s - c) (q - c) + ‖q - c‖ ^ 2 := norm_sub_sq_real _ _
    rw [← hsub] at h1
    have h2 : inner ℝ (s - q) (s - c) =
        ‖s - c‖ ^ 2 - inner ℝ (s - c) (q - c) := by
      rw [hsub, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm (q - c) (s - c)]
    linarith
  have hpos : 0 < ‖s - q‖ ^ 2 := by
    have : 0 < ‖s - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
    positivity
  exact ⟨by linarith, by linarith⟩

/-- For cocircular sites `s, q₁, q₂` on `sphere c R_c` with `q₁, q₂ ≠ s`,
the slope `vertexSlope s c` is injective. -/
lemma vertex_slope_injective {s c q₁ q₂ : Plane} {R_c : ℝ}
    (hR : 0 < R_c) (hs : dist s c = R_c) (hq₁ : dist q₁ c = R_c) (hq₂ : dist q₂ c = R_c)
    (hne₁ : q₁ ≠ s) (hne₂ : q₂ ≠ s)
    (hm : vertexSlope s c q₁ = vertexSlope s c q₂) :
    q₁ = q₂ := by
  let u := s - c
  have hu : ‖u‖ = R_c := by rw [← dist_eq_norm, hs]
  have ⟨h1eq, h1pos⟩ := vertex_inner_u_pos hs hq₁ hne₁
  have ⟨h2eq, h2pos⟩ := vertex_inner_u_pos hs hq₂ hne₂
  let t : ℝ := inner ℝ (s - q₂) u / inner ℝ (s - q₁) u
  have ht_pos : 0 < t := div_pos h2pos h1pos
  have hcol : s - q₂ = t • (s - q₁) := by
    have hB : inner ℝ (s - q₂) (rot90 u) = t * inner ℝ (s - q₁) (rot90 u) := by
      unfold vertexSlope at hm
      have hcross := (div_eq_div_iff h1pos.ne' h2pos.ne').mp hm
      dsimp only [t, u] at hcross ⊢
      field_simp [h1pos.ne']
      linarith [hcross]
    have hA : inner ℝ (s - q₂) u = t * inner ℝ (s - q₁) u := by
      dsimp only [t]; exact (div_mul_cancel₀ _ h1pos.ne').symm
    conv_lhs => rw [vertex_ortho_decomp hR hu (s - q₂)]
    conv_rhs => rw [vertex_ortho_decomp hR hu (s - q₁)]
    rw [hA, hB, smul_add, smul_smul, smul_smul]
    congr 2 <;> ring
  have hq2sq : ‖q₂ - c‖ ^ 2 = R_c ^ 2 := by rw [← dist_eq_norm, hq₂]
  have husq : ‖u‖ ^ 2 = R_c ^ 2 := by rw [hu]
  have hq2_eq : q₂ - c = u - t • (s - q₁) := by
    have : q₂ - c = (s - c) - (s - q₂) := by abel
    rw [this, hcol]
  have hquad : ‖q₂ - c‖ ^ 2 =
      ‖u‖ ^ 2 - 2 * t * inner ℝ (s - q₁) u + t ^ 2 * ‖s - q₁‖ ^ 2 := by
    rw [hq2_eq, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le,
        mul_pow, inner_smul_right, real_inner_comm u (s - q₁)]
    ring
  have ht_one : t = 1 := by
    have h1eq' : inner ℝ (s - q₁) u = ‖s - q₁‖ ^ 2 / 2 := h1eq
    have h0 : t * (t - 1) * ‖s - q₁‖ ^ 2 = 0 := by nlinarith [h1eq', hq2sq, husq, hquad]
    have hsq_pos : 0 < ‖s - q₁‖ ^ 2 := by linarith
    have hfac : 0 < t * ‖s - q₁‖ ^ 2 := mul_pos ht_pos hsq_pos
    have : t - 1 = 0 := by nlinarith
    linarith
  have hsub_eq : s - q₂ = s - q₁ := by rw [hcol, ht_one, one_smul]
  have : q₁ = q₂ := by
    have := sub_right_inj.mp hsub_eq
    exact this.symm
  exact this

/-- Equivalence between Voronoi comparison at `c + ε • d` (`ε > 0`) and the slope inequality. -/
lemma vertex_ray_iff_slope {s c q d : Plane} {R_c ε : ℝ}
    (hs : dist s c = R_c) (hq : dist q c = R_c) (hne : q ≠ s) (hε : 0 < ε) :
    (dist (c + ε • d) s ≤ dist (c + ε • d) q ↔
      inner ℝ (s - c) d + vertexSlope s c q * inner ℝ (rot90 (s - c)) d ≥ 0) ∧
    (dist (c + ε • d) s = dist (c + ε • d) q ↔
      inner ℝ (s - c) d + vertexSlope s c q * inner ℝ (rot90 (s - c)) d = 0) := by
  have hR : 0 < R_c := by
    by_contra hnot
    have hR0 : R_c = 0 := le_antisymm (not_lt.mp hnot) (hs ▸ dist_nonneg)
    have hs0 : s = c := dist_eq_zero.mp (hs.trans hR0)
    have hq0 : q = c := dist_eq_zero.mp (hq.trans hR0)
    exact hne (hq0.trans hs0.symm)
  let u := s - c
  have hu : ‖u‖ = R_c := by rw [← dist_eq_norm, hs]
  have hA_pos : 0 < inner ℝ (s - q) u := (vertex_inner_u_pos hs hq hne).2
  have hdiff_sq : dist (c + ε • d) q ^ 2 - dist (c + ε • d) s ^ 2 =
      2 * ε * inner ℝ (s - q) d := by
    have h1 : c + ε • d - q = ε • d - (q - c) := by abel
    have h2 : c + ε • d - s = ε • d - (s - c) := by abel
    have hqs : ‖q - c‖ ^ 2 = R_c ^ 2 := by rw [← dist_eq_norm, hq]
    have hss : ‖s - c‖ ^ 2 = R_c ^ 2 := by rw [← dist_eq_norm, hs]
    rw [dist_eq_norm, dist_eq_norm, h1, h2,
        norm_sub_sq_real (ε • d) (q - c), norm_sub_sq_real (ε • d) (s - c), hqs, hss]
    have : inner ℝ (s - q) d = inner ℝ (s - c) d - inner ℝ (q - c) d := by
      have : s - q = (s - c) - (q - c) := by abel
      rw [this, inner_sub_left]
    rw [inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    rw [real_inner_comm (q - c) d, real_inner_comm (s - c) d, this]
    ring
  have hdecomp : inner ℝ (s - q) d =
      (inner ℝ (s - q) u / R_c ^ 2) *
        (inner ℝ u d + vertexSlope s c q * inner ℝ (rot90 u) d) := by
    rw [vertex_inner_decomp hR hu (s - q) d]
    unfold vertexSlope
    dsimp only [u]
    have hAu : inner ℝ (s - q) (s - c) ≠ 0 := hA_pos.ne'
    field_simp [hAu, hR.ne']
  have hfac_pos : 0 < 2 * ε * (inner ℝ (s - q) u / R_c ^ 2) := by
    have : 0 < inner ℝ (s - q) u / R_c ^ 2 := div_pos hA_pos (sq_pos_of_pos hR)
    positivity
  have hmul : dist (c + ε • d) q ^ 2 - dist (c + ε • d) s ^ 2 =
      (2 * ε * (inner ℝ (s - q) u / R_c ^ 2)) *
        (inner ℝ u d + vertexSlope s c q * inner ℝ (rot90 u) d) := by
    rw [hdiff_sq, hdecomp]; ring
  have hd0_q : 0 ≤ dist (c + ε • d) q := dist_nonneg
  have hd0_s : 0 ≤ dist (c + ε • d) s := dist_nonneg
  constructor
  · constructor
    · intro hle
      have hsq : 0 ≤ dist (c + ε • d) q ^ 2 - dist (c + ε • d) s ^ 2 := by nlinarith
      rw [hmul] at hsq
      nlinarith
    · intro hge
      have hsq : 0 ≤ dist (c + ε • d) q ^ 2 - dist (c + ε • d) s ^ 2 := by
        rw [hmul]; exact mul_nonneg hfac_pos.le hge
      nlinarith
  · constructor
    · intro heq
      have hsq : dist (c + ε • d) q ^ 2 - dist (c + ε • d) s ^ 2 = 0 := by rw [heq]; ring
      rw [hmul] at hsq
      exact (mul_eq_zero.mp hsq).resolve_left hfac_pos.ne'
    · intro heq
      have hsq : dist (c + ε • d) q ^ 2 - dist (c + ε • d) s ^ 2 = 0 := by
        rw [hmul, heq, mul_zero]
      nlinarith

/-- Sign of `Y = ⟨rot90 (s - c), outDir c e⟩` for an outgoing edge with `outRight c e = s`:
it is strictly positive! -/
lemma outRight_Y_pos {S : Set Plane} {c : Plane} {e : VoronoiEdge S} {R_c : ℝ}
    (hs : dist (outRight c e) c = R_c) (hq : dist (outLeft c e) c = R_c) :
    0 < inner ℝ (rot90 (outRight c e - c)) (outDir c e) := by
  have hsub := outLeft_sub_outRight c e
  have h1 : inner ℝ (rot90 (outRight c e - c)) (outDir c e) =
      inner ℝ (outRight c e - c) (-(rot90 (outDir c e))) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp [Fin.sum_univ_two, dotProduct, rot90]
    ring
  have h2 : inner ℝ (outRight c e - outLeft c e) (outRight c e - c) =
      e.a * inner ℝ (outRight c e - c) (-(rot90 (outDir c e))) := by
    have : outRight c e - outLeft c e = e.a • (-(rot90 (outDir c e))) := by
      rw [smul_neg, ← hsub]; abel
    rw [this, inner_smul_left, real_inner_comm]
    simp
  have hpos := (vertex_inner_u_pos hs hq (outRight_ne_outLeft c e).symm).2
  rw [h1]
  nlinarith [e.a_pos]

/-- Sign of `Y = ⟨rot90 (s - c), outDir c e⟩` for an outgoing edge with `outLeft c e = s`:
it is strictly negative! -/
lemma outLeft_Y_neg {S : Set Plane} {c : Plane} {e : VoronoiEdge S} {R_c : ℝ}
    (hs : dist (outLeft c e) c = R_c) (hq : dist (outRight c e) c = R_c) :
    inner ℝ (rot90 (outLeft c e - c)) (outDir c e) < 0 := by
  have hsub := outLeft_sub_outRight c e
  have h1 : inner ℝ (rot90 (outLeft c e - c)) (outDir c e) =
      -(inner ℝ (outLeft c e - c) (rot90 (outDir c e))) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp [Fin.sum_univ_two, dotProduct, rot90]
    ring
  have h2 : inner ℝ (outLeft c e - outRight c e) (outLeft c e - c) =
      e.a * inner ℝ (outLeft c e - c) (rot90 (outDir c e)) := by
    rw [hsub, inner_smul_left, real_inner_comm]
    simp
  have hpos := (vertex_inner_u_pos hs hq (outRight_ne_outLeft c e)).2
  rw [h1]
  nlinarith [e.a_pos]

/-- For an edge `e` incident to `c` with `s = outRight c e ∈ N`, its other site `outLeft c e`
must uniquely minimize `vertexSlope s c` over `N.erase s`. -/
lemma outRight_is_min_slope {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {c : Plane} (hcard : 3 ≤ (nearestSites p hlf hcov c).card)
    {R_c : ℝ} (hsphere : ∀ r ∈ nearestSites p hlf hcov c, dist r c = R_c)
    {e : VoronoiEdge (sites p)} (hinc : e.cMinus = c ∨ e.cPlus = c)
    (hs : outRight c e ∈ nearestSites p hlf hcov c) :
    outLeft c e ∈ (nearestSites p hlf hcov c).erase (outRight c e) ∧
    ∀ r ∈ (nearestSites p hlf hcov c).erase (outRight c e),
      vertexSlope (outRight c e) c (outLeft c e) ≤ vertexSlope (outRight c e) c r := by
  let N := nearestSites p hlf hcov c
  let s := outRight c e
  let q := outLeft c e
  have hqN : q ∈ N := by
    rw [mem_nearestSites]
    unfold q outLeft
    split_ifs with hm
    · exact ⟨e.hqS, by rw [← hm]; exact e.cMinus_mem_voronoiCell_q⟩
    · have hp : e.cPlus = c := hinc.resolve_left hm
      exact ⟨e.hpS, by rw [← hp]; exact e.cPlus_mem_voronoiCell_p⟩
  have hq_erase : q ∈ N.erase s := Finset.mem_erase.mpr ⟨(outRight_ne_outLeft c e).symm, hqN⟩
  refine ⟨hq_erase, fun r hr => ?_⟩
  obtain ⟨hrs, hrN⟩ := Finset.mem_erase.mp hr
  have hε_pos : 0 < e.ell := e.ell_pos
  have hy_seg : c + e.ell • outDir c e ∈ e.voronoiSeg :=
    step_mem_voronoiSeg_of_incident hinc hε_pos.le le_rfl
  obtain ⟨hvp, hvq⟩ := e.mem_voronoiCells_of_mem_seg hy_seg
  have hvs : c + e.ell • outDir c e ∈ voronoiCell (sites p) s := by
    unfold s outRight; split_ifs <;> assumption
  have hvl : c + e.ell • outDir c e ∈ voronoiCell (sites p) q := by
    unfold q outLeft; split_ifs <;> assumption
  have hs_site : s ∈ sites p := ((mem_nearestSites p hlf hcov c).mp hs).1
  have hq_site : q ∈ sites p := ((mem_nearestSites p hlf hcov c).mp hqN).1
  have hr_site : r ∈ sites p := ((mem_nearestSites p hlf hcov c).mp hrN).1
  have hdist_eq : dist (c + e.ell • outDir c e) s = dist (c + e.ell • outDir c e) q :=
    le_antisymm (hvs q hq_site) (hvl s hs_site)
  have hdist_le : dist (c + e.ell • outDir c e) s ≤ dist (c + e.ell • outDir c e) r :=
    hvs r hr_site
  have heq_slope := (vertex_ray_iff_slope (hsphere s hs) (hsphere q hqN)
    (outRight_ne_outLeft c e).symm hε_pos).2.mp hdist_eq
  have hle_slope := (vertex_ray_iff_slope (hsphere s hs) (hsphere r hrN)
    hrs hε_pos).1.mp hdist_le
  have hY : 0 < inner ℝ (rot90 (s - c)) (outDir c e) :=
    outRight_Y_pos (hsphere s hs) (hsphere q hqN)
  nlinarith

/-- For an edge `e` incident to `c` with `s = outLeft c e ∈ N`, its other site `outRight c e`
must uniquely maximize `vertexSlope s c` over `N.erase s`. -/
lemma outLeft_is_max_slope {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {c : Plane} (hcard : 3 ≤ (nearestSites p hlf hcov c).card)
    {R_c : ℝ} (hsphere : ∀ r ∈ nearestSites p hlf hcov c, dist r c = R_c)
    {e : VoronoiEdge (sites p)} (hinc : e.cMinus = c ∨ e.cPlus = c)
    (hs : outLeft c e ∈ nearestSites p hlf hcov c) :
    outRight c e ∈ (nearestSites p hlf hcov c).erase (outLeft c e) ∧
    ∀ r ∈ (nearestSites p hlf hcov c).erase (outLeft c e),
      vertexSlope (outLeft c e) c r ≤ vertexSlope (outLeft c e) c (outRight c e) := by
  let N := nearestSites p hlf hcov c
  let s := outLeft c e
  let q := outRight c e
  have hqN : q ∈ N := by
    rw [mem_nearestSites]
    unfold q outRight
    split_ifs with hm
    · exact ⟨e.hpS, by rw [← hm]; exact e.cMinus_mem_voronoiCell_p⟩
    · have hp : e.cPlus = c := hinc.resolve_left hm
      exact ⟨e.hqS, by rw [← hp]; exact e.cPlus_mem_voronoiCell_q⟩
  have hq_erase : q ∈ N.erase s := Finset.mem_erase.mpr ⟨outRight_ne_outLeft c e, hqN⟩
  refine ⟨hq_erase, fun r hr => ?_⟩
  obtain ⟨hrs, hrN⟩ := Finset.mem_erase.mp hr
  have hε_pos : 0 < e.ell := e.ell_pos
  have hy_seg : c + e.ell • outDir c e ∈ e.voronoiSeg :=
    step_mem_voronoiSeg_of_incident hinc hε_pos.le le_rfl
  obtain ⟨hvp, hvq⟩ := e.mem_voronoiCells_of_mem_seg hy_seg
  have hvs : c + e.ell • outDir c e ∈ voronoiCell (sites p) s := by
    unfold s outLeft; split_ifs <;> assumption
  have hvr : c + e.ell • outDir c e ∈ voronoiCell (sites p) q := by
    unfold q outRight; split_ifs <;> assumption
  have hs_site : s ∈ sites p := ((mem_nearestSites p hlf hcov c).mp hs).1
  have hq_site : q ∈ sites p := ((mem_nearestSites p hlf hcov c).mp hqN).1
  have hr_site : r ∈ sites p := ((mem_nearestSites p hlf hcov c).mp hrN).1
  have hdist_eq : dist (c + e.ell • outDir c e) s = dist (c + e.ell • outDir c e) q :=
    le_antisymm (hvs q hq_site) (hvr s hs_site)
  have hdist_le : dist (c + e.ell • outDir c e) s ≤ dist (c + e.ell • outDir c e) r :=
    hvs r hr_site
  have heq_slope := (vertex_ray_iff_slope (hsphere s hs) (hsphere q hqN)
    (outRight_ne_outLeft c e) hε_pos).2.mp hdist_eq
  have hle_slope := (vertex_ray_iff_slope (hsphere s hs) (hsphere r hrN)
    hrs hε_pos).1.mp hdist_le
  have hY : inner ℝ (rot90 (s - c)) (outDir c e) < 0 :=
    outLeft_Y_neg (hsphere s hs) (hsphere q hqN)
  nlinarith

/-- Reverse ray construction (minimum slope): for `s ∈ N` and `q_min ∈ N.erase s` minimizing
`vertexSlope s c`, there exists `y ≠ c` in `voronoiCell (sites p) s ∩ voronoiCell (sites p) q_min`
whose direction has `q_min` on the left and `s` on the right. -/
lemma vertex_site_exists_ray_min {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {c s q_min : Plane} {R_c : ℝ}
    (hcard : 3 ≤ (nearestSites p hlf hcov c).card)
    (hR : 0 < R_c) (hsphere : ∀ r ∈ nearestSites p hlf hcov c, dist r c = R_c)
    (hs : s ∈ nearestSites p hlf hcov c)
    (hq : q_min ∈ (nearestSites p hlf hcov c).erase s)
    (hmin : ∀ r ∈ (nearestSites p hlf hcov c).erase s,
      vertexSlope s c q_min ≤ vertexSlope s c r) :
    ∃ y : Plane, y ≠ c ∧ y ∈ voronoiCell (sites p) s ∩ voronoiCell (sites p) q_min := by
  obtain ⟨δ, hδ_pos, _, hgap⟩ := nearestSites_local_gap p hlf hcov hcard
  obtain ⟨hqs, hqN⟩ := Finset.mem_erase.mp hq
  let u := s - c
  let d := rot90 (s - q_min)
  have hd_ne : d ≠ 0 := by
    intro h
    have hnorm : ‖d‖ = 0 := by rw [h, norm_zero]
    rw [norm_rot90] at hnorm
    exact hqs (sub_eq_zero.mp (norm_eq_zero.mp hnorm)).symm
  have hdn_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  let ε : ℝ := δ / (2 * ‖d‖)
  have hε_pos : 0 < ε := div_pos hδ_pos (by positivity)
  let y := c + ε • d
  have hy_ne : y ≠ c := by
    intro heq
    have : ε • d = 0 := by
      have := sub_eq_zero.mpr heq
      simpa [y] using this
    rcases smul_eq_zero.mp this with h | h
    · exact hε_pos.ne' h
    · exact hd_ne h
  have hy_ball : y ∈ Metric.closedBall c δ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : y - c = ε • d := by simp [y]
    rw [hsub, norm_smul, Real.norm_of_nonneg hε_pos.le]
    have : ε * ‖d‖ = δ / 2 := by dsimp only [ε]; field_simp [hdn_pos.ne']
    linarith
  have hY : 0 < inner ℝ (rot90 u) d := by
    rw [inner_rot90_rot90, real_inner_comm]
    exact (vertex_inner_u_pos (hsphere s hs) (hsphere q_min hqN) hqs).2
  have heq_q : inner ℝ u d + vertexSlope s c q_min * inner ℝ (rot90 u) d = 0 := by
    have hA_pos : 0 < inner ℝ (s - q_min) u :=
      (vertex_inner_u_pos (hsphere s hs) (hsphere q_min hqN) hqs).2
    have h1 : inner ℝ u d = -(inner ℝ (rot90 u) (s - q_min)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp [Fin.sum_univ_two, dotProduct, rot90, d]; ring
    have h2 : inner ℝ (rot90 u) d = inner ℝ (s - q_min) u := by
      rw [inner_rot90_rot90, real_inner_comm]
    rw [h1, h2]
    unfold vertexSlope
    rw [real_inner_comm (s - q_min) (rot90 u), div_mul_cancel₀ _ hA_pos.ne']
    ring
  have hdist_sq : dist y s = dist y q_min :=
    (vertex_ray_iff_slope (hsphere s hs) (hsphere q_min hqN) hqs hε_pos).2.mpr heq_q
  have hvs : y ∈ voronoiCell (sites p) s := by
    intro r hr
    by_cases hrN : r ∈ nearestSites p hlf hcov c
    · by_cases hrs : r = s
      · rw [hrs]
      · have hr_ge : inner ℝ u d + vertexSlope s c r * inner ℝ (rot90 u) d ≥ 0 := by
          have := hmin r (Finset.mem_erase.mpr ⟨hrs, hrN⟩)
          nlinarith
        exact (vertex_ray_iff_slope (hsphere s hs) (hsphere r hrN) hrs hε_pos).1.mpr hr_ge
    · exact (hgap y hy_ball s hs r hr hrN).le
  have hvq : y ∈ voronoiCell (sites p) q_min := fun r hr => by
    rw [← hdist_sq]; exact hvs r hr
  exact ⟨y, hy_ne, hvs, hvq⟩

/-- Reverse ray construction (maximum slope): for `s ∈ N` and `q_max ∈ N.erase s` maximizing
`vertexSlope s c`, there exists `y ≠ c` in `voronoiCell (sites p) s ∩ voronoiCell (sites p) q_max`. -/
lemma vertex_site_exists_ray_max {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {c s q_max : Plane} {R_c : ℝ}
    (hcard : 3 ≤ (nearestSites p hlf hcov c).card)
    (hR : 0 < R_c) (hsphere : ∀ r ∈ nearestSites p hlf hcov c, dist r c = R_c)
    (hs : s ∈ nearestSites p hlf hcov c)
    (hq : q_max ∈ (nearestSites p hlf hcov c).erase s)
    (hmax : ∀ r ∈ (nearestSites p hlf hcov c).erase s,
      vertexSlope s c r ≤ vertexSlope s c q_max) :
    ∃ y : Plane, y ≠ c ∧ y ∈ voronoiCell (sites p) s ∩ voronoiCell (sites p) q_max := by
  obtain ⟨δ, hδ_pos, _, hgap⟩ := nearestSites_local_gap p hlf hcov hcard
  obtain ⟨hqs, hqN⟩ := Finset.mem_erase.mp hq
  let u := s - c
  let d := rot90 (q_max - s)
  have hd_ne : d ≠ 0 := by
    intro h
    have hnorm : ‖d‖ = 0 := by rw [h, norm_zero]
    rw [norm_rot90] at hnorm
    exact hqs (sub_eq_zero.mp (norm_eq_zero.mp hnorm))
  have hdn_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  let ε : ℝ := δ / (2 * ‖d‖)
  have hε_pos : 0 < ε := div_pos hδ_pos (by positivity)
  let y := c + ε • d
  have hy_ne : y ≠ c := by
    intro heq
    have : ε • d = 0 := by
      have := sub_eq_zero.mpr heq
      simpa [y] using this
    rcases smul_eq_zero.mp this with h | h
    · exact hε_pos.ne' h
    · exact hd_ne h
  have hy_ball : y ∈ Metric.closedBall c δ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : y - c = ε • d := by simp [y]
    rw [hsub, norm_smul, Real.norm_of_nonneg hε_pos.le]
    have : ε * ‖d‖ = δ / 2 := by dsimp only [ε]; field_simp [hdn_pos.ne']
    linarith
  have hY : inner ℝ (rot90 u) d < 0 := by
    have : inner ℝ (rot90 u) d = -(inner ℝ (s - q_max) u) := by
      rw [inner_rot90_rot90]
      have : q_max - s = -(s - q_max) := by abel
      rw [this, inner_neg_right, real_inner_comm]
    rw [this]
    linarith [(vertex_inner_u_pos (hsphere s hs) (hsphere q_max hqN) hqs).2]
  have heq_q : inner ℝ u d + vertexSlope s c q_max * inner ℝ (rot90 u) d = 0 := by
    have hA_pos : 0 < inner ℝ (s - q_max) u :=
      (vertex_inner_u_pos (hsphere s hs) (hsphere q_max hqN) hqs).2
    have h1 : inner ℝ u d = inner ℝ (rot90 u) (s - q_max) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp [Fin.sum_univ_two, dotProduct, rot90, d]; ring
    have h2 : inner ℝ (rot90 u) d = -(inner ℝ (s - q_max) u) := by
      rw [inner_rot90_rot90]
      have : q_max - s = -(s - q_max) := by abel
      rw [this, inner_neg_right, real_inner_comm]
    rw [h1, h2]
    unfold vertexSlope
    rw [real_inner_comm (s - q_max) (rot90 u), mul_neg, div_mul_cancel₀ _ hA_pos.ne']
    ring
  have hdist_sq : dist y s = dist y q_max :=
    (vertex_ray_iff_slope (hsphere s hs) (hsphere q_max hqN) hqs hε_pos).2.mpr heq_q
  have hvs : y ∈ voronoiCell (sites p) s := by
    intro r hr
    by_cases hrN : r ∈ nearestSites p hlf hcov c
    · by_cases hrs : r = s
      · rw [hrs]
      · have hr_ge : inner ℝ u d + vertexSlope s c r * inner ℝ (rot90 u) d ≥ 0 := by
          have := hmax r (Finset.mem_erase.mpr ⟨hrs, hrN⟩)
          nlinarith
        exact (vertex_ray_iff_slope (hsphere s hs) (hsphere r hrN) hrs hε_pos).1.mpr hr_ge
    · exact (hgap y hy_ball s hs r hr hrN).le
  have hvq : y ∈ voronoiCell (sites p) q_max := fun r hr => by
    rw [← hdist_sq]; exact hvs r hr
  exact ⟨y, hy_ne, hvs, hvq⟩

end SlopeMethod

section Conservation

/-- Exact scalar conservation law at any arbitrary-degree Voronoi vertex `c`:
for any site potential `F : Plane → ℝ`,
`∑ e ∈ incEdges, outSign c e * (F e.qSite - F e.pSite) = 0`. -/
theorem vertex_conservation_scalar {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {c : Plane} (hcard : 3 ≤ (nearestSites p hlf hcov c).card)
    (incEdges : Finset (VoronoiEdge (sites p)))
    (hinc : ∀ e ∈ incEdges, e.cMinus = c ∨ e.cPlus = c)
    (hcomplete : ∀ s ∈ nearestSites p hlf hcov c, ∀ q ∈ nearestSites p hlf hcov c, s ≠ q →
      (∃ y ≠ c, y ∈ voronoiCell (sites p) s ∩ voronoiCell (sites p) q) →
      ∃ e ∈ incEdges, (e.pSite = s ∧ e.qSite = q) ∨ (e.pSite = q ∧ e.qSite = s))
    (F : Plane → ℝ) :
    ∑ e ∈ incEdges, outSign c e * (F e.qSite - F e.pSite) = 0 := by
  classical
  obtain ⟨R_c, hR_pos, _, hsphere⟩ := nearestSites_radius_pos p hlf hcov hcard
  let N := nearestSites p hlf hcov c
  -- Every incident edge has both endpoints in N
  have hright_mem : ∀ e ∈ incEdges, outRight c e ∈ N := by
    intro e he
    rw [mem_nearestSites]
    unfold outRight
    split_ifs with hm
    · exact ⟨e.hpS, by rw [← hm]; exact e.cMinus_mem_voronoiCell_p⟩
    · have hp : e.cPlus = c := (hinc e he).resolve_left hm
      exact ⟨e.hqS, by rw [← hp]; exact e.cPlus_mem_voronoiCell_q⟩
  have hleft_mem : ∀ e ∈ incEdges, outLeft c e ∈ N := by
    intro e he
    rw [mem_nearestSites]
    unfold outLeft
    split_ifs with hm
    · exact ⟨e.hqS, by rw [← hm]; exact e.cMinus_mem_voronoiCell_q⟩
    · have hp : e.cPlus = c := (hinc e he).resolve_left hm
      exact ⟨e.hpS, by rw [← hp]; exact e.cPlus_mem_voronoiCell_p⟩
  -- Injectivity of outRight on incEdges
  have hright_inj : Set.InjOn (outRight c) (incEdges : Set (VoronoiEdge (sites p))) := by
    intro e₁ he₁ e₂ he₂ heq
    have hsN : outRight c e₁ ∈ N := hright_mem e₁ he₁
    have hm1 := outRight_is_min_slope p hlf hcov hcard hsphere (hinc e₁ he₁) hsN
    have hm2 := outRight_is_min_slope p hlf hcov hcard hsphere (hinc e₂ he₂) (heq ▸ hsN)
    rw [← heq] at hm2
    have hslope_eq : vertexSlope (outRight c e₁) c (outLeft c e₁) =
        vertexSlope (outRight c e₁) c (outLeft c e₂) :=
      le_antisymm (hm1.2 _ hm2.1) (hm2.2 _ hm1.1)
    have hleft_eq : outLeft c e₁ = outLeft c e₂ :=
      vertex_slope_injective hR_pos (hsphere _ hsN)
        (hsphere _ (hleft_mem e₁ he₁))
        (hsphere _ (hleft_mem e₂ he₂))
        (Finset.mem_erase.mp hm1.1).1
        (Finset.mem_erase.mp hm2.1).1
        hslope_eq
    apply VoronoiEdge.eq_of_unordered_sites_eq
    simp only [outRight, outLeft] at heq hleft_eq
    by_cases h1 : e₁.cMinus = c <;> by_cases h2 : e₂.cMinus = c <;> simp_all
  -- Injectivity of outLeft on incEdges
  have hleft_inj : Set.InjOn (outLeft c) (incEdges : Set (VoronoiEdge (sites p))) := by
    intro e₁ he₁ e₂ he₂ heq
    have hsN : outLeft c e₁ ∈ N := hleft_mem e₁ he₁
    have hm1 := outLeft_is_max_slope p hlf hcov hcard hsphere (hinc e₁ he₁) hsN
    have hm2 := outLeft_is_max_slope p hlf hcov hcard hsphere (hinc e₂ he₂) (heq ▸ hsN)
    rw [← heq] at hm2
    have hslope_eq : vertexSlope (outLeft c e₁) c (outRight c e₁) =
        vertexSlope (outLeft c e₁) c (outRight c e₂) :=
      le_antisymm (hm2.2 _ hm1.1) (hm1.2 _ hm2.1)
    have hright_eq : outRight c e₁ = outRight c e₂ :=
      vertex_slope_injective hR_pos (hsphere _ hsN)
        (hsphere _ (hright_mem e₁ he₁))
        (hsphere _ (hright_mem e₂ he₂))
        (Finset.mem_erase.mp hm1.1).1
        (Finset.mem_erase.mp hm2.1).1
        hslope_eq
    apply VoronoiEdge.eq_of_unordered_sites_eq
    simp only [outRight, outLeft] at heq hright_eq
    by_cases h1 : e₁.cMinus = c <;> by_cases h2 : e₂.cMinus = c <;> simp_all
  have hNcard : 3 ≤ N.card := hcard
  -- Surjectivity of outRight onto N
  have hright_surj : incEdges.image (outRight c) = N := by
    apply Finset.Subset.antisymm
    · intro s hs
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
      exact hright_mem e he
    · intro s hs
      have her_ne : (N.erase s).Nonempty := by
        have : 2 ≤ (N.erase s).card := by
          rw [Finset.card_erase_of_mem hs]; omega
        exact Finset.card_pos.mp (by omega)
      obtain ⟨q_min, hq_min, hmin⟩ :=
        Finset.exists_min_image (N.erase s) (vertexSlope s c) her_ne
      obtain ⟨hqs, hqN⟩ := Finset.mem_erase.mp hq_min
      obtain ⟨y, hy_ne, hys, hyq⟩ :=
        vertex_site_exists_ray_min p hlf hcov hcard hR_pos hsphere hs hq_min hmin
      obtain ⟨e, he, hsites⟩ := hcomplete s hs q_min hqN hqs.symm ⟨y, hy_ne, hys, hyq⟩
      refine Finset.mem_image.mpr ⟨e, he, ?_⟩
      by_cases hR : outRight c e = s
      · exact hR
      · exfalso
        have hpair : outLeft c e = s ∧ outRight c e = q_min := by
          simp only [outRight, outLeft] at hR ⊢
          rcases hsites with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> by_cases hm : e.cMinus = c <;> simp_all
        have hmax_e := (outLeft_is_max_slope p hlf hcov hcard hsphere (hinc e he)
          (hpair.1.symm ▸ hs)).2
        rw [hpair.1, hpair.2] at hmax_e
        have her2 : ((N.erase s).erase q_min).Nonempty := by
          have h1 : 2 ≤ (N.erase s).card := by
            rw [Finset.card_erase_of_mem hs]; omega
          have h2 : 1 ≤ ((N.erase s).erase q_min).card := by
            rw [Finset.card_erase_of_mem hq_min]; omega
          exact Finset.card_pos.mp (by omega)
        obtain ⟨r, hr⟩ := her2
        obtain ⟨hrq, hr_er⟩ := Finset.mem_erase.mp hr
        have hle1 : vertexSlope s c q_min ≤ vertexSlope s c r := hmin r hr_er
        have hle2 : vertexSlope s c r ≤ vertexSlope s c q_min := hmax_e r hr_er
        have heq_sl : vertexSlope s c r = vertexSlope s c q_min := le_antisymm hle2 hle1
        have := vertex_slope_injective hR_pos (hsphere s hs)
          (hsphere r (Finset.mem_erase.mp hr_er).2) (hsphere q_min hqN)
          (Finset.mem_erase.mp hr_er).1 hqs heq_sl
        exact hrq this
  -- Surjectivity of outLeft onto N
  have hleft_surj : incEdges.image (outLeft c) = N := by
    apply Finset.Subset.antisymm
    · intro s hs
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
      exact hleft_mem e he
    · intro s hs
      have her_ne : (N.erase s).Nonempty := by
        have : 2 ≤ (N.erase s).card := by
          rw [Finset.card_erase_of_mem hs]; omega
        exact Finset.card_pos.mp (by omega)
      obtain ⟨q_max, hq_max, hmax⟩ :=
        Finset.exists_max_image (N.erase s) (vertexSlope s c) her_ne
      obtain ⟨hqs, hqN⟩ := Finset.mem_erase.mp hq_max
      obtain ⟨y, hy_ne, hys, hyq⟩ :=
        vertex_site_exists_ray_max p hlf hcov hcard hR_pos hsphere hs hq_max hmax
      obtain ⟨e, he, hsites⟩ := hcomplete s hs q_max hqN hqs.symm ⟨y, hy_ne, hys, hyq⟩
      refine Finset.mem_image.mpr ⟨e, he, ?_⟩
      by_cases hL : outLeft c e = s
      · exact hL
      · exfalso
        have hpair : outRight c e = s ∧ outLeft c e = q_max := by
          unfold outRight outLeft at hL ⊢
          rcases hsites with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> by_cases hm : e.cMinus = c <;> simp_all
        have hmin_e := (outRight_is_min_slope p hlf hcov hcard hsphere (hinc e he)
          (hpair.1.symm ▸ hs)).2
        rw [hpair.1, hpair.2] at hmin_e
        have her2 : ((N.erase s).erase q_max).Nonempty := by
          have h1 : 2 ≤ (N.erase s).card := by
            rw [Finset.card_erase_of_mem hs]; omega
          have h2 : 1 ≤ ((N.erase s).erase q_max).card := by
            rw [Finset.card_erase_of_mem hq_max]; omega
          exact Finset.card_pos.mp (by omega)
        obtain ⟨r, hr⟩ := her2
        obtain ⟨hrq, hr_er⟩ := Finset.mem_erase.mp hr
        have hle1 : vertexSlope s c r ≤ vertexSlope s c q_max := hmax r hr_er
        have hle2 : vertexSlope s c q_max ≤ vertexSlope s c r := hmin_e r hr_er
        have heq_sl : vertexSlope s c r = vertexSlope s c q_max := le_antisymm hle1 hle2
        have := vertex_slope_injective hR_pos (hsphere s hs)
          (hsphere r (Finset.mem_erase.mp hr_er).2) (hsphere q_max hqN)
          (Finset.mem_erase.mp hr_er).1 hqs heq_sl
        exact hrq this
  -- Telescoping sum via both bijections onto N
  have hsum_L : ∑ e ∈ incEdges, F (outLeft c e) = ∑ s ∈ N, F s := by
    rw [← hleft_surj, Finset.sum_image hleft_inj]
  have hsum_R : ∑ e ∈ incEdges, F (outRight c e) = ∑ s ∈ N, F s := by
    rw [← hright_surj, Finset.sum_image hright_inj]
  calc ∑ e ∈ incEdges, outSign c e * (F e.qSite - F e.pSite)
      = ∑ e ∈ incEdges, (F (outLeft c e) - F (outRight c e)) :=
        Finset.sum_congr rfl fun e _ => outSign_mul_diff c e F
    _ = (∑ e ∈ incEdges, F (outLeft c e)) - (∑ e ∈ incEdges, F (outRight c e)) :=
        Finset.sum_sub_distrib _ _
    _ = (∑ s ∈ N, F s) - (∑ s ∈ N, F s) := by rw [hsum_L, hsum_R]
    _ = 0 := sub_self _

/-- Exact vector conservation law at any arbitrary-degree Voronoi vertex `c`:
`∑ e ∈ incEdges, (outSign c e * e.a) • e.tau = 0`. -/
theorem vertex_conservation_vector {ι : Type u} (p : ι → Plane)
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ x : Plane, ∃ i : ι, x ∈ Metric.closedBall (p i) 1)
    {c : Plane} (hcard : 3 ≤ (nearestSites p hlf hcov c).card)
    (incEdges : Finset (VoronoiEdge (sites p)))
    (hinc : ∀ e ∈ incEdges, e.cMinus = c ∨ e.cPlus = c)
    (hcomplete : ∀ s ∈ nearestSites p hlf hcov c, ∀ q ∈ nearestSites p hlf hcov c, s ≠ q →
      (∃ y ≠ c, y ∈ voronoiCell (sites p) s ∩ voronoiCell (sites p) q) →
      ∃ e ∈ incEdges, (e.pSite = s ∧ e.qSite = q) ∨ (e.pSite = q ∧ e.qSite = s)) :
    ∑ e ∈ incEdges, (outSign c e * e.a) • e.tau = 0 := by
  have hcoord : ∀ idx : Fin 2,
      ∑ e ∈ incEdges, outSign c e * (e.qSite idx - e.pSite idx) = 0 := fun idx =>
    vertex_conservation_scalar p hlf hcov hcard incEdges hinc hcomplete (fun s => s idx)
  have h0 : ∑ e ∈ incEdges, (outSign c e * e.a) * (e.tau 0) = 0 := by
    have := hcoord 1
    have heq : ∀ e ∈ incEdges,
        outSign c e * (e.qSite 1 - e.pSite 1) = (outSign c e * e.a) * (e.tau 0) := by
      intro e _
      have hqp := congrArg (fun v : Plane => v 1) e.q_sub_p
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
                 VoronoiEdge.normal, rot90_apply_one] at hqp
      rw [hqp]; ring
    rw [← this]
    exact Finset.sum_congr rfl fun e he => (heq e he).symm
  have h1 : ∑ e ∈ incEdges, (outSign c e * e.a) * (e.tau 1) = 0 := by
    have := hcoord 0
    have heq : ∀ e ∈ incEdges,
        outSign c e * (e.qSite 0 - e.pSite 0) = -((outSign c e * e.a) * (e.tau 1)) := by
      intro e _
      have hqp := congrArg (fun v : Plane => v 0) e.q_sub_p
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
                 VoronoiEdge.normal, rot90_apply_zero] at hqp
      rw [hqp]; ring
    have hneg : -(∑ e ∈ incEdges, (outSign c e * e.a) * (e.tau 1)) = 0 := by
      rw [← Finset.sum_neg_distrib, ← this]
      exact Finset.sum_congr rfl fun e he => (heq e he).symm
    linarith
  ext idx
  fin_cases idx
  · simpa [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] using h0
  · simpa [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] using h1

end Conservation

end FejesToth
