module

public import FejesToth.AlgebraicCore

@[expose] public section

/-!
# Fejes-Toth Doubly Covered Plane: Signed-Flow Graph Conservation & Uniform Shifted Sums

This module formalizes:
1. **Finite active-subgraph telescoping conservation**:
   - `OrientedEdge V C`, `flux`, `reverseEdge`, `netInflow`
   - `flux_mul_diff_reverse`: orientation-reversal invariance of `flux F e * (u e.dst - u e.src)`
   - `finite_flow_conservation`: finite-subgraph summation by parts / telescoping identity
   - `cross_section_bound`: normalized left/right cross-section bound `|∑ flux * Δu - uB| ≤ 2 * M`
2. **Uniform two-end shifted p-series bound (independent of `d`)**:
   - `rDist d k := 1 + (min (max k 0) (max ((d : ℤ) - k) 0) : ℝ)`
   - `one_le_rDist`, `rDist_pos`
   - `shifted_two_end_sum_le`: for any `p > 1` and `pad : ℕ`, a constant `C > 0` independent of `d`
   - `uniform_sum_6_5` (`p = 6/5, pad = 2`) and `uniform_sum_16_15` (`p = 16/15, pad = 7`)
-/

namespace FejesToth.SignedFlowGraph

/-! ### 1. Signed-flow finite graph telescoping conservation -/

/-- A directed edge carrying its endpoints (`src`, `dst`) and adjacent cells
(`rightCell`, `leftCell`). -/
structure OrientedEdge (V C : Type*) where
  src : V
  dst : V
  rightCell : C
  leftCell : C
  deriving DecidableEq

/-- Signed flux induced by a cell potential `F : C → ℝ`. -/
def flux {V C : Type*} (F : C → ℝ) (e : OrientedEdge V C) : ℝ :=
  F e.leftCell - F e.rightCell

/-- Reverse the orientation of an edge, swapping endpoints and adjacent cells. -/
def reverseEdge {V C : Type*} (e : OrientedEdge V C) : OrientedEdge V C where
  src := e.dst
  dst := e.src
  rightCell := e.leftCell
  leftCell := e.rightCell

/-- Reversing an edge negates both `flux` and `u dst - u src`, leaving their product invariant. -/
theorem flux_mul_diff_reverse {V C : Type*} (F : C → ℝ) (u : V → ℝ)
    (e : OrientedEdge V C) :
    flux F (reverseEdge e) * (u (reverseEdge e).dst - u (reverseEdge e).src) =
      flux F e * (u e.dst - u e.src) := by
  simp only [flux, reverseEdge]
  ring

/-- Net inflow into vertex `v` across a finite edge set `E`. -/
def netInflow {V C : Type*} [DecidableEq V]
    (E : Finset (OrientedEdge V C)) (F : C → ℝ) (v : V) : ℝ :=
  (∑ e ∈ E.filter (fun e => e.dst = v), flux F e) -
    (∑ e ∈ E.filter (fun e => e.src = v), flux F e)

private lemma sum_flux_mul_comp {V C : Type*} [DecidableEq V]
    (E : Finset (OrientedEdge V C)) (F : C → ℝ) (u : V → ℝ)
    (S : Finset V) (f : OrientedEdge V C → V) (hf : ∀ e ∈ E, f e ∈ S) :
    ∑ e ∈ E, flux F e * u (f e) =
      ∑ v ∈ S, u v * (∑ e ∈ E.filter (fun e => f e = v), flux F e) := by
  calc
    ∑ e ∈ E, flux F e * u (f e)
        = ∑ e ∈ E, ∑ v ∈ S, if f e = v then u v * flux F e else 0 := by
          refine Finset.sum_congr rfl ?_
          intro e he
          rw [Finset.sum_ite_eq S (f e) (fun v => u v * flux F e)]
          simp [hf e he, mul_comm]
    _ = ∑ v ∈ S, ∑ e ∈ E, if f e = v then u v * flux F e else 0 :=
          Finset.sum_comm
    _ = ∑ v ∈ S, u v * (∑ e ∈ E.filter (fun e => f e = v), flux F e) := by
          refine Finset.sum_congr rfl ?_
          intro v _
          rw [Finset.mul_sum, Finset.sum_filter]

/-- Finite-subgraph summation by parts (telescoping conservation):
if every vertex in `IntV` satisfies local flow conservation, only `boundaryV` contributes. -/
theorem finite_flow_conservation {V C : Type*} [DecidableEq V]
    (E : Finset (OrientedEdge V C)) (F : C → ℝ) (u : V → ℝ)
    (IntV boundaryV : Finset V)
    (hcover : ∀ e ∈ E, e.src ∈ IntV ∪ boundaryV ∧ e.dst ∈ IntV ∪ boundaryV)
    (hdisj : Disjoint IntV boundaryV)
    (hcons : ∀ v ∈ IntV,
      ∑ e ∈ E.filter (fun e => e.src = v), flux F e =
        ∑ e ∈ E.filter (fun e => e.dst = v), flux F e) :
    ∑ e ∈ E, flux F e * (u e.dst - u e.src) =
      ∑ v ∈ boundaryV, u v * netInflow E F v := by
  have htel :
      ∑ e ∈ E, flux F e * (u e.dst - u e.src) =
        ∑ v ∈ IntV ∪ boundaryV, u v * netInflow E F v := by
    have hsub :
        ∑ e ∈ E, flux F e * (u e.dst - u e.src) =
          (∑ e ∈ E, flux F e * u e.dst) - (∑ e ∈ E, flux F e * u e.src) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro e _
      ring
    rw [hsub,
      sum_flux_mul_comp E F u (IntV ∪ boundaryV) OrientedEdge.dst (fun e he => (hcover e he).2),
      sum_flux_mul_comp E F u (IntV ∪ boundaryV) OrientedEdge.src (fun e he => (hcover e he).1),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro v _
    simp only [netInflow]
    ring
  rw [htel, Finset.sum_union hdisj]
  have hint : ∑ v ∈ IntV, u v * netInflow E F v = 0 := by
    refine Finset.sum_eq_zero ?_
    intro v hv
    simp only [netInflow, hcons v hv, sub_self, mul_zero]
  rw [hint, zero_add]

/-- Normalized left/right cross-section bound:
if the right boundary has nonnegative net inflow summing to `1` with `|u v - uB| ≤ M`,
and the left boundary has nonnegative net outflow summing to `1` with `|u v| ≤ M`,
then `|∑ e ∈ E, flux F e * (u e.dst - u e.src) - uB| ≤ 2 * M`. -/
theorem cross_section_bound {V C : Type*} [DecidableEq V]
    (E : Finset (OrientedEdge V C)) (F : C → ℝ) (u : V → ℝ)
    (IntV leftV rightV : Finset V) (uB M : ℝ)
    (hcover : ∀ e ∈ E, e.src ∈ IntV ∪ (leftV ∪ rightV) ∧ e.dst ∈ IntV ∪ (leftV ∪ rightV))
    (hdisj_int : Disjoint IntV (leftV ∪ rightV))
    (hdisj_lr : Disjoint leftV rightV)
    (hcons : ∀ v ∈ IntV,
      ∑ e ∈ E.filter (fun e => e.src = v), flux F e =
        ∑ e ∈ E.filter (fun e => e.dst = v), flux F e)
    (hright_nonneg : ∀ v ∈ rightV, 0 ≤ netInflow E F v)
    (hright_sum : ∑ v ∈ rightV, netInflow E F v = 1)
    (hright_u : ∀ v ∈ rightV, |u v - uB| ≤ M)
    (hleft_nonneg : ∀ v ∈ leftV, 0 ≤ -netInflow E F v)
    (hleft_sum : ∑ v ∈ leftV, (-netInflow E F v) = 1)
    (hleft_u : ∀ v ∈ leftV, |u v| ≤ M) :
    |∑ e ∈ E, flux F e * (u e.dst - u e.src) - uB| ≤ 2 * M := by
  rw [finite_flow_conservation E F u IntV (leftV ∪ rightV) hcover hdisj_int hcons,
    Finset.sum_union hdisj_lr]
  have huB : uB = ∑ v ∈ rightV, uB * netInflow E F v := by
    rw [← Finset.mul_sum, hright_sum, mul_one]
  have hrewrite :
      (∑ v ∈ leftV, u v * netInflow E F v) + (∑ v ∈ rightV, u v * netInflow E F v) - uB =
        (∑ v ∈ rightV, (u v - uB) * netInflow E F v) -
          (∑ v ∈ leftV, u v * (-netInflow E F v)) := by
    conv_lhs => rw [huB]
    have hr :
        (∑ v ∈ rightV, u v * netInflow E F v) - (∑ v ∈ rightV, uB * netInflow E F v) =
          ∑ v ∈ rightV, (u v - uB) * netInflow E F v := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro v _
      ring
    have hl :
        ∑ v ∈ leftV, u v * netInflow E F v = -(∑ v ∈ leftV, u v * (-netInflow E F v)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro v _
      ring
    linarith
  rw [hrewrite]
  have hR : |∑ v ∈ rightV, (u v - uB) * netInflow E F v| ≤ M := by
    calc
      |∑ v ∈ rightV, (u v - uB) * netInflow E F v|
          ≤ ∑ v ∈ rightV, |(u v - uB) * netInflow E F v| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ v ∈ rightV, |u v - uB| * netInflow E F v := by
            refine Finset.sum_congr rfl ?_
            intro v hv
            rw [abs_mul, abs_of_nonneg (hright_nonneg v hv)]
      _ ≤ ∑ v ∈ rightV, M * netInflow E F v :=
            Finset.sum_le_sum (fun v hv =>
              mul_le_mul_of_nonneg_right (hright_u v hv) (hright_nonneg v hv))
      _ = M * ∑ v ∈ rightV, netInflow E F v := (Finset.mul_sum _ _ _).symm
      _ = M := by rw [hright_sum, mul_one]
  have hL : |∑ v ∈ leftV, u v * (-netInflow E F v)| ≤ M := by
    calc
      |∑ v ∈ leftV, u v * (-netInflow E F v)|
          ≤ ∑ v ∈ leftV, |u v * (-netInflow E F v)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ v ∈ leftV, |u v| * (-netInflow E F v) := by
            refine Finset.sum_congr rfl ?_
            intro v hv
            rw [abs_mul, abs_of_nonneg (hleft_nonneg v hv)]
      _ ≤ ∑ v ∈ leftV, M * (-netInflow E F v) :=
            Finset.sum_le_sum (fun v hv =>
              mul_le_mul_of_nonneg_right (hleft_u v hv) (hleft_nonneg v hv))
      _ = M * ∑ v ∈ leftV, (-netInflow E F v) := (Finset.mul_sum _ _ _).symm
      _ = M := by rw [hleft_sum, mul_one]
  calc
    |(∑ v ∈ rightV, (u v - uB) * netInflow E F v) -
        (∑ v ∈ leftV, u v * (-netInflow E F v))|
        ≤ |∑ v ∈ rightV, (u v - uB) * netInflow E F v| +
            |∑ v ∈ leftV, u v * (-netInflow E F v)| := abs_sub _ _
    _ ≤ M + M := add_le_add hR hL
    _ = 2 * M := by ring

/-! ### 2. Uniform two-end shifted p-series bound -/

/-- Distance from integer `k` to the exterior of `[0, d]`, shifted by `1`. -/
def rDist (d : ℕ) (k : ℤ) : ℝ :=
  1 + (min (max k 0) (max ((d : ℤ) - k) 0) : ℝ)

theorem one_le_rDist (d : ℕ) (k : ℤ) : 1 ≤ rDist d k := by
  unfold rDist
  have h0 : (0 : ℤ) ≤ min (max k 0) (max ((d : ℤ) - k) 0) :=
    le_min (le_max_right _ _) (le_max_right _ _)
  have h0r : (0 : ℝ) ≤ (min (max k 0) (max ((d : ℤ) - k) 0) : ℝ) := by
    exact_mod_cast h0
  linarith

theorem rDist_pos (d : ℕ) (k : ℤ) : 0 < rDist d k :=
  lt_of_lt_of_le (by norm_num) (one_le_rDist d k)

private lemma summable_shifted_nat_rpow {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-p)) := by
  have h : Summable (fun n : ℕ => ((n : ℝ) ^ (-p))) :=
    Real.summable_nat_rpow.mpr (by linarith)
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h

/-- For every `p > 1` and padding width `pad : ℕ`, there is a constant `C > 0`
**independent of `d`** bounding the two-end shifted sum on `Icc (-pad) (d + pad)`. -/
theorem shifted_two_end_sum_le {p : ℝ} (hp : 1 < p) (pad : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ,
      ∑ k ∈ Finset.Icc (-(pad : ℤ)) ((d : ℤ) + pad), (rDist d k) ^ (-p) ≤ C := by
  have hsum : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-p)) :=
    summable_shifted_nat_rpow hp
  set S : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-p)
  have hS_pos : 0 < S := by
    have hle := hsum.le_tsum 0 (fun n _ => Real.rpow_nonneg (by positivity) (-p))
    have h0 : ((0 : ℕ) + 1 : ℝ) ^ (-p) = 1 := by norm_num
    linarith
  refine ⟨2 * (pad : ℝ) + 2 * S, by positivity, ?_⟩
  intro d
  have hpart :
      Finset.Icc (-(pad : ℤ)) ((d : ℤ) + pad) =
        Finset.Ico (-(pad : ℤ)) 0 ∪
          (Finset.Icc (0 : ℤ) (d : ℤ) ∪ Finset.Ioc (d : ℤ) ((d : ℤ) + pad)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc]
    omega
  have hd1 :
      Disjoint (Finset.Ico (-(pad : ℤ)) 0)
        (Finset.Icc (0 : ℤ) (d : ℤ) ∪ Finset.Ioc (d : ℤ) ((d : ℤ) + pad)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc] at hk1 hk2
    omega
  have hd2 : Disjoint (Finset.Icc (0 : ℤ) (d : ℤ)) (Finset.Ioc (d : ℤ) ((d : ℤ) + pad)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk1 hk2
    omega
  rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2]
  have hL : ∑ k ∈ Finset.Ico (-(pad : ℤ)) 0, (rDist d k) ^ (-p) = (pad : ℝ) := by
    have heq : ∀ k ∈ Finset.Ico (-(pad : ℤ)) 0, (rDist d k) ^ (-p) = 1 := by
      intro k hk
      simp only [Finset.mem_Ico] at hk
      have hr : rDist d k = 1 := by
        unfold rDist
        have hmin : min (max k 0) (max ((d : ℤ) - k) 0) = 0 := by omega
        have hminr : min (max (k : ℝ) 0) (max ((d : ℝ) - (k : ℝ)) 0) = 0 := by exact_mod_cast hmin
        simpa [Int.cast_natCast] using congrArg (fun x : ℝ => 1 + x) hminr
      simp [hr]
    rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.Ico (-(pad : ℤ)) 0).card = pad := by
      rw [Int.card_Ico]
      omega
    exact_mod_cast hcard
  have hR : ∑ k ∈ Finset.Ioc (d : ℤ) ((d : ℤ) + pad), (rDist d k) ^ (-p) = (pad : ℝ) := by
    have heq : ∀ k ∈ Finset.Ioc (d : ℤ) ((d : ℤ) + pad), (rDist d k) ^ (-p) = 1 := by
      intro k hk
      simp only [Finset.mem_Ioc] at hk
      have hr : rDist d k = 1 := by
        unfold rDist
        have hmin : min (max k 0) (max ((d : ℤ) - k) 0) = 0 := by omega
        have hminr : min (max (k : ℝ) 0) (max ((d : ℝ) - (k : ℝ)) 0) = 0 := by exact_mod_cast hmin
        simpa [Int.cast_natCast] using congrArg (fun x : ℝ => 1 + x) hminr
      simp [hr]
    rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.Ioc (d : ℤ) ((d : ℤ) + pad)).card = pad := by
      rw [Int.card_Ioc]
      omega
    exact_mod_cast hcard
  have hI_le :
      ∑ k ∈ Finset.Icc (0 : ℤ) (d : ℤ), (rDist d k) ^ (-p) ≤
        (∑ k ∈ Finset.Icc (0 : ℤ) (d : ℤ), ((k : ℝ) + 1) ^ (-p)) +
          (∑ k ∈ Finset.Icc (0 : ℤ) (d : ℤ), (((d : ℝ) - (k : ℝ)) + 1) ^ (-p)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum ?_
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    have hdk0 : (0 : ℝ) ≤ (d : ℝ) - (k : ℝ) := by
      have : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hk.2
      linarith
    have hnonneg1 : 0 ≤ ((k : ℝ) + 1) ^ (-p) := Real.rpow_nonneg (by linarith) _
    have hnonneg2 : 0 ≤ (((d : ℝ) - (k : ℝ)) + 1) ^ (-p) := Real.rpow_nonneg (by linarith) _
    by_cases hle : k ≤ (d : ℤ) - k
    · have hr : rDist d k = (k : ℝ) + 1 := by
        unfold rDist
        have hmin : min (max k 0) (max ((d : ℤ) - k) 0) = k := by omega
        have hminr : min (max (k : ℝ) 0) (max ((d : ℝ) - (k : ℝ)) 0) = (k : ℝ) := by
          exact_mod_cast hmin
        rw [Int.cast_natCast, hminr]
        ring
      rw [hr]
      linarith
    · have hr : rDist d k = ((d : ℝ) - (k : ℝ)) + 1 := by
        unfold rDist
        have hmin : min (max k 0) (max ((d : ℤ) - k) 0) = (d : ℤ) - k := by omega
        have hminr : min (max (k : ℝ) 0) (max ((d : ℝ) - (k : ℝ)) 0) = (d : ℝ) - (k : ℝ) := by
          exact_mod_cast hmin
        rw [Int.cast_natCast, hminr]
        ring
      rw [hr]
      linarith
  have hsum_range : ∑ n ∈ Finset.range (d + 1), ((n : ℝ) + 1) ^ (-p) ≤ S :=
    hsum.sum_le_tsum (Finset.range (d + 1)) (fun n _ => Real.rpow_nonneg (by positivity) _)
  have hI1 : ∑ k ∈ Finset.Icc (0 : ℤ) (d : ℤ), ((k : ℝ) + 1) ^ (-p) =
      ∑ n ∈ Finset.range (d + 1), ((n : ℝ) + 1) ^ (-p) := by
    refine Finset.sum_bij (fun k _ => k.toNat) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      simp only [Finset.mem_range]
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro n hn
      simp only [Finset.mem_range] at hn
      exact ⟨(n : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      have hcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
        have : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk.1
        exact_mod_cast this
      rw [hcast]
  have hI2 : ∑ k ∈ Finset.Icc (0 : ℤ) (d : ℤ), (((d : ℝ) - (k : ℝ)) + 1) ^ (-p) =
      ∑ n ∈ Finset.range (d + 1), ((n : ℝ) + 1) ^ (-p) := by
    refine Finset.sum_bij (fun k _ => ((d : ℤ) - k).toNat) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      simp only [Finset.mem_range]
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro n hn
      simp only [Finset.mem_range] at hn
      exact ⟨(d : ℤ) - (n : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      have hcast : ((((d : ℤ) - k).toNat : ℕ) : ℝ) = (d : ℝ) - (k : ℝ) := by
        have : (((d : ℤ) - k).toNat : ℤ) = (d : ℤ) - k := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      rw [hcast]
  rw [hL, hR]
  linarith [hI_le, hI1, hI2, hsum_range]

/-- Negative-error uniform sum bound (`p = 6/5, pad = 2`). -/
theorem uniform_sum_6_5 :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ,
      ∑ k ∈ Finset.Icc (-(2 : ℤ)) ((d : ℤ) + 2), (rDist d k) ^ (-(6 : ℝ) / 5) ≤ C := by
  simpa [neg_div] using shifted_two_end_sum_le (p := (6 : ℝ) / 5) (by norm_num) 2

/-- Weak-error absorption uniform sum bound (`p = 16/15, pad = 7`). -/
theorem uniform_sum_16_15 :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ,
      ∑ k ∈ Finset.Icc (-(7 : ℤ)) ((d : ℤ) + 7), (rDist d k) ^ (-(16 : ℝ) / 15) ≤ C := by
  simpa [neg_div] using shifted_two_end_sum_le (p := (16 : ℝ) / 15) (by norm_num) 7

end FejesToth.SignedFlowGraph
