module

public import FejesToth.CountableFiniteBound
public import FejesToth.CountableIntrinsicLimit

@[expose] public section

/-!
# Countable Main Theorem (`FejesToth.countable_main`)

Combines:
1. `FejesToth.finite_forbidden_bound : FejesToth.FiniteForbiddenBoundStatement`
   (uniform sharp `√2`-bound on `avoidFinset p F` for every finite `F`), and
2. `FejesToth.intrinsic_dist_limit : FejesToth.IntrinsicDistLimitStatement`
   (`setIntrinsicDist (twiceRegion p) A B = ⨆ n, setIntrinsicDist (avoidRange p n) A B`),
3. `FejesToth.exists_path_of_setIntrinsicDist_le_add_one` (from `CountablePath.lean`)

to prove the real-path main theorem for arbitrary countable closed unit-disk coverings of `ℝ²`:
`theorem FejesToth.countable_main : FejesToth.CountableMainStatement`.
-/

open scoped ENNReal

namespace FejesToth

theorem countable_main : CountableMainStatement := by
  obtain ⟨C, hC_nn, hC⟩ := finite_forbidden_bound
  refine ⟨C + 1, by linarith, fun p hcov A B hA hB => ?_⟩
  have hsup : ⨆ n : ℕ, setIntrinsicDist (avoidRange p n) A B ≤
      ENNReal.ofReal (Real.sqrt 2 * dist A B + C) := by
    refine iSup_le fun n => ?_
    exact hC p hcov (Finset.range n) A B
      (twiceRegion_subset_avoidFinset p (Finset.range n) hA)
      (twiceRegion_subset_avoidFinset p (Finset.range n) hB)
  have hdist : setIntrinsicDist (twiceRegion p) A B ≤
      ENNReal.ofReal (Real.sqrt 2 * dist A B + C) := by
    rw [intrinsic_dist_limit p hcov A B hA hB]
    exact hsup
  have hL_nn : 0 ≤ Real.sqrt 2 * dist A B + C := by
    have : 0 ≤ Real.sqrt 2 * dist A B := mul_nonneg (Real.sqrt_nonneg _) dist_nonneg
    linarith
  obtain ⟨γ, hγ_mem, hγ_var⟩ := exists_path_of_setIntrinsicDist_le_add_one hL_nn hdist
  refine ⟨γ, hγ_mem, ?_⟩
  have heq : Real.sqrt 2 * dist A B + C + 1 = Real.sqrt 2 * dist A B + (C + 1) := by ring
  rwa [heq] at hγ_var

end FejesToth
