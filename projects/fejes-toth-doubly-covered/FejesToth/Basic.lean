module

public import FejesToth.Reference

@[expose] public section

namespace FejesToth
universe u

open scoped ENNReal

/-- Symmetry of the doubly covered predicate. -/
theorem twice_symm {ι : Type u} {p : ι → Plane} {x : Plane} (hx : twice p x) :
    ∃ i j : ι, j ≠ i ∧ x ∈ Metric.closedBall (p j) 1 ∧
      x ∈ Metric.closedBall (p i) 1 := by
  rcases hx with ⟨i, j, hij, hi, hj⟩
  exact ⟨i, j, hij.symm, hj, hi⟩

/-- If two distinct indices share the same center, the entire closed unit disk is doubly covered. -/
theorem twice_of_coincident {ι : Type u} {p : ι → Plane} {i j : ι}
    (hij : i ≠ j) (hp : p i = p j) {x : Plane} (hx : x ∈ Metric.closedBall (p i) 1) :
    twice p x :=
  ⟨i, j, hij, hx, hp ▸ hx⟩

/-- For a locally finite covering of the plane by closed unit disks, every point on the boundary
circle of any disk is doubly covered. -/
theorem sphere_subset_twice {ι : Type u} {p : ι → Plane}
    (hlf : LocallyFinite (fun i => Metric.closedBall (p i) 1))
    (hcov : ∀ y : Plane, ∃ j : ι, y ∈ Metric.closedBall (p j) 1)
    {i : ι} {x : Plane} (hx : x ∈ Metric.sphere (p i) 1) :
    twice p x := by
  have hx_norm : ‖x - p i‖ = 1 := by
    simpa [Metric.mem_sphere, dist_eq_norm] using hx
  have hx_ball : x ∈ Metric.closedBall (p i) 1 :=
    Metric.sphere_subset_closedBall hx
  let y : ℕ → Plane := fun n => p i + (1 + 1 / ((n : ℝ) + 1)) • (x - p i)
  have hy_dist : ∀ n : ℕ, dist (y n) (p i) = 1 + 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 + 1 / ((n : ℝ) + 1) := by positivity
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hpos, hx_norm, mul_one]
  have hy_tendsto : Filter.Tendsto y Filter.atTop (nhds x) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1))
        Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h1
    have h2 : Filter.Tendsto y Filter.atTop (nhds (p i + (1 : ℝ) • (x - p i))) :=
      tendsto_const_nhds.add (h1.smul_const (x - p i))
    simpa [one_smul, add_sub_cancel] using h2
  choose j hj using fun n : ℕ => hcov (y n)
  have hj_ne : ∀ n : ℕ, j n ≠ i := by
    intro n hji
    have hmem : dist (y n) (p i) ≤ 1 := Metric.mem_closedBall.mp (hji ▸ hj n)
    rw [hy_dist n] at hmem
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  obtain ⟨U, hU_nhds, hU_fin⟩ := hlf x
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hy_tendsto.eventually hU_nhds)
  let F : Set ι := {k : ι | (Metric.closedBall (p k) 1 ∩ U).Nonempty}
  haveI : Finite F := hU_fin.to_subtype
  have hk_mem : ∀ m : ℕ, j (N + m) ∈ F := fun m =>
    ⟨y (N + m), hj (N + m), hN (N + m) (Nat.le_add_right N m)⟩
  obtain ⟨⟨j₀, _⟩, hinf⟩ :=
    Finite.exists_infinite_fiber (fun m : ℕ => (⟨j (N + m), hk_mem m⟩ : F))
  have hj₀_ne : j₀ ≠ i := by
    obtain ⟨m, hm⟩ := hinf.nonempty
    have hjm : j (N + m) = j₀ := congrArg Subtype.val hm
    exact hjm ▸ hj_ne (N + m)
  have hx_j₀ : x ∈ Metric.closedBall (p j₀) 1 := by
    rw [Metric.mem_closedBall]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨M, hM⟩ :=
      Filter.eventually_atTop.mp (hy_tendsto.eventually (Metric.ball_mem_nhds x hε))
    obtain ⟨m, hm, hgt⟩ := (Set.infinite_coe_iff.mp hinf).exists_gt M
    have hjm : j (N + m) = j₀ := congrArg Subtype.val hm
    have hdist_x : dist x (y (N + m)) < ε := by
      rw [dist_comm]
      exact Metric.mem_ball.mp (hM (N + m) (by omega))
    have hdist_j : dist (y (N + m)) (p j₀) ≤ 1 :=
      Metric.mem_closedBall.mp (hjm ▸ hj (N + m))
    linarith [dist_triangle x (y (N + m)) (p j₀)]
  exact ⟨i, j₀, hj₀_ne.symm, hx_ball, hx_j₀⟩

/-- The constant path at a doubly covered point stays in `twice` and has zero variation. -/
theorem path_refl_in_twice {ι : Type u} {p : ι → Plane} {A : Plane} (hA : twice p A) :
    (∀ t : unitInterval, twice p (Path.refl A t)) ∧
      eVariationOn (fun t : unitInterval => Path.refl A t) Set.univ = 0 := by
  refine ⟨fun _ => hA, ?_⟩
  rw [show (fun t : unitInterval => Path.refl A t) = fun _ => A from rfl]
  simp [eVariationOn]

/-- The straight-line segment path from `A` to `B`. -/
def segmentPath (A B : Plane) : Path A B where
  toFun t := (1 - (t : ℝ)) • A + (t : ℝ) • B
  continuous_toFun :=
    ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  source' := by simp
  target' := by simp

/-- The total variation of the straight-line segment path equals `ENNReal.ofReal (dist A B)`. -/
theorem segment_path_eVariationOn (A B : Plane) :
    eVariationOn (fun t : unitInterval => segmentPath A B t) Set.univ =
      ENNReal.ofReal (dist A B) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun ⟨n, u, hu, _⟩ => ?_
    have hterm : ∀ i : ℕ,
        edist (segmentPath A B (u (i + 1))) (segmentPath A B (u i)) =
          ENNReal.ofReal (((u (i + 1) : ℝ) - (u i : ℝ)) * dist A B) := by
      intro i
      have hle : (u i : ℝ) ≤ (u (i + 1) : ℝ) := hu (Nat.le_succ i)
      have hdiff : segmentPath A B (u (i + 1)) - segmentPath A B (u i) =
          ((u (i + 1) : ℝ) - (u i : ℝ)) • (B - A) := by
        simp only [segmentPath, Path.coe_mk_mk, sub_smul, smul_sub, one_smul]
        abel
      rw [edist_dist, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hle), ← dist_eq_norm, dist_comm B A]
    calc ∑ i ∈ Finset.range n, edist (segmentPath A B (u (i + 1))) (segmentPath A B (u i))
        = ∑ i ∈ Finset.range n,
            ENNReal.ofReal (((u (i + 1) : ℝ) - (u i : ℝ)) * dist A B) := by
            refine Finset.sum_congr rfl fun i _ => hterm i
      _ = ENNReal.ofReal
            (∑ i ∈ Finset.range n, ((u (i + 1) : ℝ) - (u i : ℝ)) * dist A B) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro i _
            exact mul_nonneg (sub_nonneg.mpr (hu (Nat.le_succ i))) dist_nonneg
      _ = ENNReal.ofReal
            ((∑ i ∈ Finset.range n, ((u (i + 1) : ℝ) - (u i : ℝ))) * dist A B) := by
            rw [Finset.sum_mul]
      _ = ENNReal.ofReal (((u n : ℝ) - (u 0 : ℝ)) * dist A B) := by
            rw [Finset.sum_range_sub (fun i => (u i : ℝ)) n]
      _ ≤ ENNReal.ofReal (1 * dist A B) := by
            apply ENNReal.ofReal_le_ofReal
            apply mul_le_mul_of_nonneg_right _ dist_nonneg
            linarith [(u 0).2.1, (u n).2.2]
      _ = ENNReal.ofReal (dist A B) := by rw [one_mul]
  · calc ENNReal.ofReal (dist A B)
        = ENNReal.ofReal (dist (segmentPath A B 1) (segmentPath A B 0)) := by
            simp [dist_comm]
      _ = edist (segmentPath A B 1) (segmentPath A B 0) := (edist_dist _ _).symm
      _ ≤ eVariationOn (fun t : unitInterval => segmentPath A B t) Set.univ :=
            eVariationOn.edist_le _ (Set.mem_univ _) (Set.mem_univ _)

/-- If the straight-line segment from `A` to `B` lies in `twice p`, then `segmentPath A B` stays
in `twice p`. -/
theorem segment_path_in_twice {ι : Type u} {p : ι → Plane} {A B : Plane}
    (hseg : ∀ t : unitInterval, twice p ((1 - (t : ℝ)) • A + (t : ℝ) • B)) :
    ∀ t : unitInterval, twice p (segmentPath A B t) :=
  hseg

/-- Concatenation of two paths staying in `twice p` stays in `twice p`. -/
theorem path_trans_in_twice {ι : Type u} {p : ι → Plane} {A B C : Plane}
    {γ₁ : Path A B} {γ₂ : Path B C}
    (hγ₁ : ∀ t : unitInterval, twice p (γ₁ t))
    (hγ₂ : ∀ t : unitInterval, twice p (γ₂ t)) :
    ∀ t : unitInterval, twice p ((γ₁.trans γ₂) t) := by
  intro t
  rw [Path.trans_apply]
  split_ifs
  · exact hγ₁ _
  · exact hγ₂ _

/-- The total variation of a concatenated path is at most the sum of the two variations. -/
theorem path_trans_eVariationOn_le {A B C : Plane} (γ₁ : Path A B) (γ₂ : Path B C) :
    eVariationOn (fun t : unitInterval => (γ₁.trans γ₂) t) Set.univ ≤
      eVariationOn (fun t : unitInterval => γ₁ t) Set.univ +
        eVariationOn (fun t : unitInterval => γ₂ t) Set.univ := by
  let φ₁ : unitInterval → unitInterval := fun t =>
    ⟨min 1 (max 0 (2 * (t : ℝ))), le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
  let φ₂ : unitInterval → unitInterval := fun t =>
    ⟨min 1 (max 0 (2 * (t : ℝ) - 1)), le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
  have hφ₁_mono : Monotone φ₁ := fun a b hab =>
    Subtype.mk_le_mk.mpr (min_le_min_left 1 (max_le_max_left 0 (mul_le_mul_of_nonneg_left (Subtype.mk_le_mk.mp hab) (by norm_num))))
  have hφ₂_mono : Monotone φ₂ := fun a b hab =>
    Subtype.mk_le_mk.mpr (min_le_min_left 1
      (max_le_max_left 0 (sub_le_sub_right (mul_le_mul_of_nonneg_left (Subtype.mk_le_mk.mp hab) (by norm_num)) 1)))
  have hφ₁_eq : ∀ t : unitInterval, (t : ℝ) ≤ 1 / 2 → (γ₁.trans γ₂) t = γ₁ (φ₁ t) := by
    intro t ht
    rw [Path.trans_apply, dif_pos ht]
    congr 1
    ext
    simp only [φ₁]
    have h0 : 0 ≤ 2 * (t : ℝ) := by linarith [t.2.1]
    have h1 : 2 * (t : ℝ) ≤ 1 := by linarith
    rw [max_eq_right h0, min_eq_right h1]
  have hφ₁_ge : ∀ t : unitInterval, 1 / 2 ≤ (t : ℝ) → φ₁ t = 1 := by
    intro t ht
    ext
    simp only [φ₁]
    have h1 : 1 ≤ 2 * (t : ℝ) := by linarith
    have h0 : 0 ≤ 2 * (t : ℝ) := by linarith
    rw [max_eq_right h0, min_eq_left h1]; rfl
  have hφ₂_le : ∀ t : unitInterval, (t : ℝ) ≤ 1 / 2 → φ₂ t = 0 := by
    intro t ht
    ext
    simp only [φ₂]
    have h0 : 2 * (t : ℝ) - 1 ≤ 0 := by linarith
    rw [max_eq_left h0, min_eq_right (by norm_num)]; rfl
  have hφ₂_eq : ∀ t : unitInterval, 1 / 2 ≤ (t : ℝ) → (γ₁.trans γ₂) t = γ₂ (φ₂ t) := by
    intro t ht
    by_cases h : (t : ℝ) ≤ 1 / 2
    · have hhalf : (t : ℝ) = 1 / 2 := le_antisymm h ht
      rw [Path.trans_apply, dif_pos h, hφ₂_le t h]
      have harg : (⟨2 * (t : ℝ), by constructor <;> linarith⟩ : unitInterval) = 1 := by
        ext; change 2 * (t : ℝ) = 1; linarith
      rw [harg, γ₁.target, γ₂.source]
    · rw [Path.trans_apply, dif_neg h]
      congr 1
      ext
      simp only [φ₂]
      have h0 : 0 ≤ 2 * (t : ℝ) - 1 := by linarith
      have h1 : 2 * (t : ℝ) - 1 ≤ 1 := by linarith [t.2.2]
      rw [max_eq_right h0, min_eq_right h1]
  have hstep : ∀ s t : unitInterval, s ≤ t →
      edist ((γ₁.trans γ₂) t) ((γ₁.trans γ₂) s) ≤
        edist (γ₁ (φ₁ t)) (γ₁ (φ₁ s)) + edist (γ₂ (φ₂ t)) (γ₂ (φ₂ s)) := by
    intro s t _
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · have hs : (s : ℝ) ≤ 1 / 2 := le_trans (by exact_mod_cast ‹s ≤ t›) ht
      rw [hφ₁_eq t ht, hφ₁_eq s hs]
      exact le_self_add
    · push_neg at ht
      by_cases hs : (s : ℝ) ≤ 1 / 2
      · calc edist ((γ₁.trans γ₂) t) ((γ₁.trans γ₂) s)
            ≤ edist ((γ₁.trans γ₂) t) B + edist B ((γ₁.trans γ₂) s) :=
              edist_triangle _ B _
          _ = edist (γ₂ (φ₂ t)) (γ₂ (φ₂ s)) + edist (γ₁ (φ₁ t)) (γ₁ (φ₁ s)) := by
              rw [hφ₂_eq t ht.le, hφ₂_le s hs, γ₂.source, hφ₁_eq s hs, hφ₁_ge t ht.le, γ₁.target]
          _ = edist (γ₁ (φ₁ t)) (γ₁ (φ₁ s)) + edist (γ₂ (φ₂ t)) (γ₂ (φ₂ s)) :=
              add_comm _ _
      · push_neg at hs
        rw [hφ₂_eq t ht.le, hφ₂_eq s hs.le]
        exact le_add_self
  refine iSup_le fun ⟨n, u, hu, _⟩ => ?_
  calc ∑ i ∈ Finset.range n, edist ((γ₁.trans γ₂) (u (i + 1))) ((γ₁.trans γ₂) (u i))
      ≤ ∑ i ∈ Finset.range n,
          (edist (γ₁ (φ₁ (u (i + 1)))) (γ₁ (φ₁ (u i))) +
            edist (γ₂ (φ₂ (u (i + 1)))) (γ₂ (φ₂ (u i)))) :=
        Finset.sum_le_sum fun i _ => hstep (u i) (u (i + 1)) (hu (Nat.le_succ i))
    _ = (∑ i ∈ Finset.range n, edist (γ₁ (φ₁ (u (i + 1)))) (γ₁ (φ₁ (u i)))) +
          (∑ i ∈ Finset.range n, edist (γ₂ (φ₂ (u (i + 1)))) (γ₂ (φ₂ (u i)))) :=
        Finset.sum_add_distrib
    _ ≤ eVariationOn (fun t : unitInterval => γ₁ t) Set.univ +
          eVariationOn (fun t : unitInterval => γ₂ t) Set.univ :=
        add_le_add
          (le_iSup_of_le ⟨n, ⟨fun i => φ₁ (u i), hφ₁_mono.comp hu, fun _ => Set.mem_univ _⟩⟩ le_rfl)
          (le_iSup_of_le ⟨n, ⟨fun i => φ₂ (u i), hφ₂_mono.comp hu, fun _ => Set.mem_univ _⟩⟩ le_rfl)

end FejesToth
