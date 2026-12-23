module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.PSeries
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic

@[expose] public section

/-!
# Fejes-Toth Doubly Covered Plane: Core Algebraic and Analytic Inequalities

This module formalizes the core algebraic and analytic inequalities used in the proof:
- Rotated-frame direction estimates (`eq5_cross_term`, `eq5_diag_term`)
- Zigzag contradiction bound (`eq9_zigzag_contradiction`)
- Cubic vector field divergence identity (`eq12_div_identity`)
- Edge-jump even part and exact integral identities
  (`eq13_cubic_even_part`, `eq13_edge_integral_algebra`, `eq13_axis_zero_mean`)
- Explicit surplus inequalities with `c₀ = 1/32, C = 32`
  (`eq18_base_bound`, `eq18_deriv_bound`, `eq18_full_surplus`)
- Closed-ball integer lattice overlap bound `61^2 = 3721`
  (`eq19_int_interval_card`, `eq19_closed_ball_card`)
- Young `(4, 4/3)` absorption inequality and convergent p-series
  (`eq22_young_4_4_3`, `eq22_summable_16_15`, `eq22_summable_6_5`)
-/

namespace FejesToth.AlgebraicCore

/-! ### Auxiliary `√2` bounds -/

private lemma sqrt2_sq : Real.sqrt 2 ^ 2 = 2 :=
  Real.sq_sqrt (by norm_num)

private lemma sqrt2_pos : 0 < Real.sqrt 2 :=
  Real.sqrt_pos.mpr (by norm_num)

private lemma sqrt2_nonneg : 0 ≤ Real.sqrt 2 :=
  Real.sqrt_nonneg 2

private lemma sqrt2_gt_one : (1 : ℝ) < Real.sqrt 2 := by
  nlinarith [sqrt2_sq, sqrt2_nonneg]

private lemma sqrt2_lt_three_halves : Real.sqrt 2 < 3 / 2 := by
  nlinarith [sqrt2_sq, sqrt2_nonneg]

private lemma sqrt2_lt_two : Real.sqrt 2 < 2 := by
  nlinarith [sqrt2_sq, sqrt2_nonneg]

private lemma sqrt2_lt_eight_fifths : Real.sqrt 2 < 8 / 5 := by
  nlinarith [sqrt2_sq, sqrt2_nonneg]

/-! ### 1. Rotated-frame direction estimates -/

theorem eq5_cross_term {tx ty : ℝ} (hunit : tx ^ 2 + ty ^ 2 = 1) (htx : 0 ≤ tx) :
    let ts := (tx + ty) / Real.sqrt 2
    let tt := (tx - ty) / Real.sqrt 2
    let θ := |tx - 1 / Real.sqrt 2|
    |ts * tt| ≤ (1 + 1 / Real.sqrt 2) * θ := by
  intro ts tt θ
  have hsq : Real.sqrt 2 ^ 2 = 2 := sqrt2_sq
  have hspos : 0 < Real.sqrt 2 := sqrt2_pos
  have htx_le : tx ≤ 1 := by nlinarith
  have hprod : ts * tt = (tx - 1 / Real.sqrt 2) * (tx + 1 / Real.sqrt 2) := by
    simp only [ts, tt]
    field_simp
    nlinarith [hsq, hunit]
  rw [hprod, abs_mul, abs_of_nonneg (by positivity : 0 ≤ tx + 1 / Real.sqrt 2)]
  have hθ_nonneg : 0 ≤ θ := abs_nonneg _
  dsimp only [θ]
  nlinarith

private lemma eq5_diag_ts {tx ty z : ℝ} (hunit : tx ^ 2 + ty ^ 2 = 1) (htx : 0 ≤ tx)
    (hz1 : z ≤ 1) :
    let ts := (tx + ty) / Real.sqrt 2
    let θ := |tx - 1 / Real.sqrt 2|
    |ts ^ 2 - ts * z| ≤ 3 * (θ + (1 - z)) := by
  intro ts θ
  have hsq : Real.sqrt 2 ^ 2 = 2 := sqrt2_sq
  have hspos : 0 < Real.sqrt 2 := sqrt2_pos
  have hsgt1 : (1 : ℝ) < Real.sqrt 2 := sqrt2_gt_one
  set tt := (tx - ty) / Real.sqrt 2 with htt_def
  have htt_unit : ts ^ 2 + tt ^ 2 = 1 := by
    simp only [ts, tt]
    field_simp
    nlinarith [hsq, hunit]
  have hts_abs_le : |ts| ≤ 1 := by
    have : ts ^ 2 ≤ 1 := by nlinarith
    exact abs_le_of_sq_le_sq (by linarith) (by norm_num)
  have hstep : |ts * (ts - 1)| ≤ 3 * θ := by
    by_cases hts0 : 0 ≤ ts
    · have hcross := eq5_cross_term hunit htx
      dsimp only at hcross
      have h1pt : 0 < 1 + ts := by linarith
      have hfactor : ts * (ts - 1) = -(ts * tt) * (tt / (1 + ts)) := by
        field_simp
        nlinarith [htt_unit]
      rw [hfactor, abs_mul, abs_neg, abs_div, abs_of_pos h1pt]
      have htt_abs_le : |tt| ≤ 1 := by
        have : tt ^ 2 ≤ 1 := by nlinarith
        exact abs_le_of_sq_le_sq (by linarith) (by norm_num)
      have hfrac_le : |tt| / (1 + ts) ≤ 1 := (div_le_one h1pt).mpr (by linarith)
      have hinv_le : 1 / Real.sqrt 2 ≤ 1 := by
        rw [div_le_one hspos]
        exact le_of_lt hsgt1
      have hcross' : |ts * tt| ≤ (1 + 1 / Real.sqrt 2) * θ := hcross
      have hθ_nonneg : 0 ≤ θ := abs_nonneg _
      have hmul : |ts * tt| * (|tt| / (1 + ts)) ≤ |ts * tt| * 1 :=
        mul_le_mul_of_nonneg_left hfrac_le (abs_nonneg _)
      nlinarith
    · push_neg at hts0
      have hsum_neg : tx + ty < 0 := by
        have : ts * Real.sqrt 2 = tx + ty := by simp only [ts]; field_simp
        nlinarith
      have hty_lt : ty < -tx := by linarith
      have htx_lt : tx < 1 / Real.sqrt 2 := by
        have h1 : 2 * tx ^ 2 < 1 := by nlinarith
        have h2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by field_simp; linarith [hsq]
        nlinarith [div_pos (by norm_num : (0 : ℝ) < 1) hspos]
      have hθ_eq : θ = 1 / Real.sqrt 2 - tx := by
        simp only [θ, abs_of_neg (sub_neg.mpr htx_lt)]
        ring
      have hsq_diff : (Real.sqrt 2 - tx) ^ 2 - (-ty) ^ 2 = (1 - Real.sqrt 2 * tx) ^ 2 := by
        nlinarith [hsq, hunit]
      have hty_bound : -ty ≤ Real.sqrt 2 - tx := by
        have hrhs_nn : 0 ≤ Real.sqrt 2 - tx := by
          have : 1 / Real.sqrt 2 < Real.sqrt 2 := by
            rw [div_lt_iff₀ hspos]; nlinarith [hsq]
          linarith
        nlinarith [sq_nonneg (1 - Real.sqrt 2 * tx), hsq_diff]
      have hneg_ts_le : -ts ≤ Real.sqrt 2 * θ := by
        have h1 : -ty - tx ≤ 2 * θ := by
          rw [hθ_eq]
          have h2 : 2 * (1 / Real.sqrt 2) = Real.sqrt 2 := by field_simp; linarith [hsq]
          linarith
        have h2 : -ts = (-ty - tx) / Real.sqrt 2 := by simp only [ts]; ring
        rw [h2, div_le_iff₀ hspos]
        nlinarith [hsq]
      have h1_sub_ts_le : 1 - ts ≤ 2 := by linarith [abs_le.mp hts_abs_le]
      have hts_prod : |ts * (ts - 1)| = (-ts) * (1 - ts) := by
        have hneg : ts * (ts - 1) ≥ 0 := by nlinarith
        rw [abs_of_nonneg hneg]
        ring
      rw [hts_prod]
      have hθ_nn : 0 ≤ θ := abs_nonneg _
      have hsqrt_le : 2 * Real.sqrt 2 ≤ 3 := by nlinarith [hsq, sqrt2_nonneg]
      have h1_sub_ts_nn : 0 ≤ 1 - ts := by linarith only [abs_le.mp hts_abs_le]
      have hstep1 : (-ts) * (1 - ts) ≤ (Real.sqrt 2 * θ) * 2 :=
        mul_le_mul hneg_ts_le h1_sub_ts_le h1_sub_ts_nn (mul_nonneg (le_of_lt hspos) hθ_nn)
      have hstep2 : (Real.sqrt 2 * θ) * 2 ≤ 3 * θ := by nlinarith only [hsqrt_le, hθ_nn]
      linarith only [hstep1, hstep2]
  have htri : |ts ^ 2 - ts * z| ≤ |ts * (ts - 1)| + |ts * (1 - z)| := by
    have : ts ^ 2 - ts * z = ts * (ts - 1) + ts * (1 - z) := by ring
    rw [this]
    exact abs_add_le _ _
  have hzterm : |ts * (1 - z)| ≤ 1 - z := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hz1)]
    nlinarith [sub_nonneg.mpr hz1]
  linarith

theorem eq5_diag_term {tx ty z : ℝ} (hunit : tx ^ 2 + ty ^ 2 = 1) (htx : 0 ≤ tx)
    (_hz_lo : -1 ≤ z) (hz_hi : z ≤ 1) :
    let ts := (tx + ty) / Real.sqrt 2
    let tt := (tx - ty) / Real.sqrt 2
    let θ := |tx - 1 / Real.sqrt 2|
    |ts ^ 2 - ts * z| ≤ 3 * (θ + (1 - z)) ∧
    |tt ^ 2 - tt * z| ≤ 3 * (θ + (1 - z)) := by
  intro ts tt θ
  refine ⟨eq5_diag_ts hunit htx hz_hi, ?_⟩
  have hunit' : tx ^ 2 + (-ty) ^ 2 = 1 := by nlinarith
  have h := eq5_diag_ts hunit' htx hz_hi
  dsimp only at h
  have htt_eq : (tx + -ty) / Real.sqrt 2 = tt := by simp only [tt]; ring
  simpa only [htt_eq] using h

/-! ### 2. Zigzag contradiction numerical bound -/

theorem eq9_zigzag_contradiction {r : ℝ} (hr : 0 < r) :
    8 * r / 5 > Real.sqrt 2 * r := by
  have hlt : Real.sqrt 2 < 8 / 5 := sqrt2_lt_eight_fifths
  nlinarith

/-! ### 3. Cubic vector field divergence identity -/

theorem eq12_div_identity (s t cs ct Rc : ℝ) :
    let E := (Rc ^ 2 - (s - cs) ^ 2 - (t - ct) ^ 2) / 2
    let α := cs - s
    let β := ct - t
    (α ^ 2 - E) + (β ^ 2 - E) + β ^ 2 + α ^ 2 = -6 * (E - Rc ^ 2 / 3) := by
  intro E α β
  dsimp only [E, α, β]
  ring

/-! ### 4. Edge-jump even part and exact integral identities -/

theorem eq13_cubic_even_part {u1 u2 h l : ℝ} (hunit : u1 ^ 2 + u2 ^ 2 = 1) :
    let b0 := u1 * u2
    let f : ℝ → ℝ := fun x =>
      ((h * u1 - x * u2) * (h * u2 + x * u1) ^ 2) * u1 +
      ((h * u2 + x * u1) * (h * u1 - x * u2) ^ 2) * u2
    (f l + f (-l)) / 2 = 2 * b0 ^ 2 * h ^ 3 + (1 - 6 * b0 ^ 2) * l ^ 2 * h := by
  intro b0 f
  dsimp only [b0, f]
  linear_combination ((u1 ^ 2 + u2 ^ 2 + 1) * l ^ 2 * h) * hunit

theorem eq13_edge_integral_algebra (a hp hm b0 : ℝ) :
    let F : ℝ → ℝ := fun l =>
      2 * b0 ^ 2 * (hp - hm) * (l ^ 3 - (hp ^ 2 + hp * hm + hm ^ 2) * l)
    F (a / 2) - F (-a / 2) =
      2 * a * (hp - hm) * b0 ^ 2 * (a ^ 2 / 4 - hp ^ 2 - hp * hm - hm ^ 2) := by
  intro F
  dsimp only [F]
  ring

theorem eq13_axis_zero_mean (a hp hm : ℝ) :
    let F : ℝ → ℝ := fun l =>
      2 * (0 : ℝ) ^ 2 * (hp - hm) * (l ^ 3 - (hp ^ 2 + hp * hm + hm ^ 2) * l)
    F (a / 2) - F (-a / 2) = 0 := by
  intro F
  dsimp only [F]
  ring

/-! ### 5. Explicit surplus inequalities (`c₀ = 1/32, C = 32`) -/

theorem eq18_base_bound {tx z0 : ℝ} (htx_lo : 0 ≤ tx) (_htx_hi : tx ≤ 1)
    (hz_lo : -1 ≤ z0) (hz_hi : z0 ≤ 1) :
    let θ := |tx - 1 / Real.sqrt 2|
    let D := θ ^ 2 + (1 - z0)
    θ ^ 2 / Real.sqrt 2 + tx * (1 - z0) ≥ D / 16 := by
  intro θ D
  have hsq : Real.sqrt 2 ^ 2 = 2 := sqrt2_sq
  have hspos : 0 < Real.sqrt 2 := sqrt2_pos
  have hslt : Real.sqrt 2 < 3 / 2 := sqrt2_lt_three_halves
  have h1mz_nn : 0 ≤ 1 - z0 := by linarith
  have h1mz_le : 1 - z0 ≤ 2 := by linarith
  have hθsq_nn : 0 ≤ θ ^ 2 := sq_nonneg θ
  have hinv_gt : (2 : ℝ) / 3 < 1 / Real.sqrt 2 := by
    rw [div_lt_div_iff₀ (by norm_num) hspos]
    linarith
  have hinv_ge_16 : (1 : ℝ) / 16 ≤ 1 / Real.sqrt 2 := by linarith
  by_cases htx : (1 : ℝ) / 16 ≤ tx
  · have h1 : θ ^ 2 / 16 ≤ θ ^ 2 / Real.sqrt 2 := by
      have hmul : θ ^ 2 * (1 / 16) ≤ θ ^ 2 * (1 / Real.sqrt 2) :=
        mul_le_mul_of_nonneg_left hinv_ge_16 hθsq_nn
      have hL : θ ^ 2 / 16 = θ ^ 2 * (1 / 16) := by ring
      have hR : θ ^ 2 / Real.sqrt 2 = θ ^ 2 * (1 / Real.sqrt 2) := by ring
      linarith
    have h2 : (1 - z0) / 16 ≤ tx * (1 - z0) := by nlinarith
    dsimp only [D]
    linarith
  · push_neg at htx
    have hθ_gt : (3 : ℝ) / 5 < θ := by
      have htx_lt : tx < 1 / Real.sqrt 2 := by linarith
      dsimp only [θ]
      rw [abs_of_neg (sub_neg.mpr htx_lt)]
      linarith
    have hθsq_gt : (9 : ℝ) / 25 < θ ^ 2 := by nlinarith
    have h1 : (θ ^ 2 / Real.sqrt 2) - θ ^ 2 / 16 ≥ (1 - z0) / 16 := by
      have hmul : θ ^ 2 * (1 / Real.sqrt 2 - 1 / 16) ≥ (9 / 25) * (2 / 3 - 1 / 16) := by nlinarith
      have hEq : (θ ^ 2 / Real.sqrt 2) - θ ^ 2 / 16 = θ ^ 2 * (1 / Real.sqrt 2 - 1 / 16) := by ring
      linarith
    have h2 : 0 ≤ tx * (1 - z0) := mul_nonneg htx_lo h1mz_nn
    dsimp only [D]
    linarith

theorem eq18_deriv_bound {tx z0 : ℝ} (hz_lo : -1 ≤ z0) (hz_hi : z0 ≤ 1) :
    let θ := |tx - 1 / Real.sqrt 2|
    let D := θ ^ 2 + (1 - z0)
    |Real.sqrt 2 * tx - z0| ≤ 2 * Real.sqrt D := by
  intro θ D
  have hsq : Real.sqrt 2 ^ 2 = 2 := sqrt2_sq
  have hspos : 0 < Real.sqrt 2 := sqrt2_pos
  have h1mz_nn : 0 ≤ 1 - z0 := by linarith
  have h1mz_le : 1 - z0 ≤ 2 := by linarith
  have hD_nn : 0 ≤ D := add_nonneg (sq_nonneg θ) h1mz_nn
  have hrew : Real.sqrt 2 * tx - z0 = Real.sqrt 2 * (tx - 1 / Real.sqrt 2) + (1 - z0) := by
    field_simp
    ring
  have htri : |Real.sqrt 2 * tx - z0| ≤ Real.sqrt 2 * θ + (1 - z0) := by
    rw [hrew]
    calc
      |Real.sqrt 2 * (tx - 1 / Real.sqrt 2) + (1 - z0)|
          ≤ |Real.sqrt 2 * (tx - 1 / Real.sqrt 2)| + |1 - z0| := abs_add_le _ _
      _ = Real.sqrt 2 * θ + (1 - z0) := by
            rw [abs_mul, abs_of_pos hspos, abs_of_nonneg h1mz_nn]
  have hsq_bound : (Real.sqrt 2 * θ + (1 - z0)) ^ 2 ≤ (2 * Real.sqrt D) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hD_nn]
    have hamgm : 2 * Real.sqrt 2 * θ * (1 - z0) ≤ 2 * θ ^ 2 + (1 - z0) ^ 2 := by
      have : (Real.sqrt 2 * θ - (1 - z0)) ^ 2 ≥ 0 := sq_nonneg _
      nlinarith [hsq]
    have hquad : (1 - z0) ^ 2 ≤ 2 * (1 - z0) := by nlinarith
    dsimp only [D]
    nlinarith [hsq]
  have hle : Real.sqrt 2 * θ + (1 - z0) ≤ 2 * Real.sqrt D := by
    nlinarith [abs_nonneg (Real.sqrt 2 * θ + (1 - z0)), Real.sqrt_nonneg D]
  linarith

theorem eq18_full_surplus {tx z0 b w' : ℝ} (htx_lo : 0 ≤ tx) (htx_hi : tx ≤ 1)
    (hz_lo : -1 ≤ z0) (hz_hi : z0 ≤ 1) (hb : |b - tx| ≤ |w'|) :
    let θ := |tx - 1 / Real.sqrt 2|
    let D := θ ^ 2 + (1 - z0)
    (b ^ 2 + 1 / 2) / Real.sqrt 2 - b * z0 ≥ D / 32 - 32 * w' ^ 2 := by
  intro θ D
  have hsq : Real.sqrt 2 ^ 2 = 2 := sqrt2_sq
  have hspos : 0 < Real.sqrt 2 := sqrt2_pos
  have hD_nn : 0 ≤ D := add_nonneg (sq_nonneg θ) (by linarith)
  set δ := b - tx with hδ_def
  have hδ_sq_le : δ ^ 2 ≤ w' ^ 2 := by
    have : |δ| ^ 2 ≤ |w'| ^ 2 := by nlinarith [abs_nonneg δ, abs_nonneg w']
    simpa only [sq_abs] using this
  have htaylor : (b ^ 2 + 1 / 2) / Real.sqrt 2 - b * z0 =
      (θ ^ 2 / Real.sqrt 2 + tx * (1 - z0)) + (Real.sqrt 2 * tx - z0) * δ +
      δ ^ 2 / Real.sqrt 2 := by
    have hb_eq : b = tx + δ := by linarith
    have hθsq : θ ^ 2 = (tx - 1 / Real.sqrt 2) ^ 2 := sq_abs _
    have hne : Real.sqrt 2 ≠ 0 := ne_of_gt hspos
    have hinv : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
      rw [div_eq_div_iff (ne_of_gt hspos) (by norm_num)]
      linarith [hsq]
    have hθexp : θ ^ 2 = tx ^ 2 - Real.sqrt 2 * tx + 1 / 2 := by
      rw [hθsq, hinv]
      linear_combination (1 / 4 : ℝ) * hsq
    rw [hb_eq, hθexp]
    apply mul_right_cancel₀ hne
    simp only [sub_mul, add_mul, div_mul_cancel₀ _ hne]
    linear_combination -(tx * δ) * hsq
  have hbase : θ ^ 2 / Real.sqrt 2 + tx * (1 - z0) ≥ D / 16 :=
    eq18_base_bound htx_lo htx_hi hz_lo hz_hi
  have hderiv : |Real.sqrt 2 * tx - z0| ≤ 2 * Real.sqrt D :=
    eq18_deriv_bound hz_lo hz_hi
  have hlin : (Real.sqrt 2 * tx - z0) * δ ≥ -(D / 32 + 32 * δ ^ 2) := by
    have h1 : |(Real.sqrt 2 * tx - z0) * δ| ≤ 2 * Real.sqrt D * |δ| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hderiv (abs_nonneg δ)
    have h2 : 2 * Real.sqrt D * |δ| ≤ D / 32 + 32 * δ ^ 2 := by
      have hsq_nn : 0 ≤ (Real.sqrt D - 32 * |δ|) ^ 2 := sq_nonneg _
      have hsqrt_sq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_nn
      have hδabs_sq : |δ| ^ 2 = δ ^ 2 := sq_abs δ
      nlinarith
    have h3 : -|(Real.sqrt 2 * tx - z0) * δ| ≤ (Real.sqrt 2 * tx - z0) * δ :=
      neg_abs_le _
    linarith
  have hquad_nn : 0 ≤ δ ^ 2 / Real.sqrt 2 := div_nonneg (sq_nonneg δ) (le_of_lt hspos)
  linarith

/-! ### 6. Closed-ball integer lattice overlap bound `61^2` -/

theorem eq19_int_interval_card (x : ℝ) (S : Finset ℤ)
    (hS : ∀ k ∈ S, |x - (k : ℝ)| ≤ 30) : S.card ≤ 61 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · set m := S.min' hne
    set M := S.max' hne
    have hm_mem : m ∈ S := Finset.min'_mem S hne
    have hM_mem : M ∈ S := Finset.max'_mem S hne
    have hm_le := abs_le.mp (hS m hm_mem)
    have hM_le := abs_le.mp (hS M hM_mem)
    have hdiff_real : (M : ℝ) - (m : ℝ) ≤ 60 := by linarith
    have hdiff_int : M - m ≤ 60 := by exact_mod_cast hdiff_real
    have hsub : S ⊆ Finset.Icc m (m + 60) := by
      intro k hk
      refine Finset.mem_Icc.mpr ⟨Finset.min'_le S k hk, ?_⟩
      have hk_le_M : k ≤ M := Finset.le_max' S k hk
      omega
    calc
      S.card ≤ (Finset.Icc m (m + 60)).card := Finset.card_le_card hsub
      _ = 61 := by rw [Int.card_Icc]; omega

theorem eq19_closed_ball_card (x y : ℝ) (S : Finset (ℤ × ℤ))
    (hS : ∀ j ∈ S, (x - (j.1 : ℝ)) ^ 2 + (y - (j.2 : ℝ)) ^ 2 ≤ 30 ^ 2) :
    S.card ≤ 61 ^ 2 := by
  set Sx := S.image Prod.fst
  set Sy := S.image Prod.snd
  have hSx : Sx.card ≤ 61 := by
    apply eq19_int_interval_card x Sx
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
    have hsq : (x - (j.1 : ℝ)) ^ 2 ≤ 30 ^ 2 := by nlinarith [hS j hj, sq_nonneg (y - (j.2 : ℝ))]
    exact abs_le_of_sq_le_sq hsq (by norm_num)
  have hSy : Sy.card ≤ 61 := by
    apply eq19_int_interval_card y Sy
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
    have hsq : (y - (j.2 : ℝ)) ^ 2 ≤ 30 ^ 2 := by nlinarith [hS j hj, sq_nonneg (x - (j.1 : ℝ))]
    exact abs_le_of_sq_le_sq hsq (by norm_num)
  have hsub : S ⊆ Sx ×ˢ Sy := by
    intro j hj
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hj, Finset.mem_image_of_mem _ hj⟩
  calc
    S.card ≤ (Sx ×ˢ Sy).card := Finset.card_le_card hsub
    _ = Sx.card * Sy.card := Finset.card_product Sx Sy
    _ ≤ 61 * 61 := Nat.mul_le_mul hSx hSy
    _ = 61 ^ 2 := by norm_num

/-! ### 7. Young `(4, 4/3)` absorption inequality and convergent series -/

theorem eq22_young_4_4_3 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b ≤ a ^ 4 / 4 + 3 * b ^ ((4 : ℝ) / 3) / 4 := by
  have hy := Real.geom_mean_le_arith_mean2_weighted
    (w₁ := (1 : ℝ) / 4) (w₂ := (3 : ℝ) / 4)
    (p₁ := a ^ (4 : ℝ)) (p₂ := b ^ ((4 : ℝ) / 3))
    (by norm_num) (by norm_num)
    (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)
    (by norm_num)
  have hpa : (a ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) = a := by
    rw [← Real.rpow_mul ha]
    norm_num
  have hpb : (b ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) = b := by
    rw [← Real.rpow_mul hb]
    norm_num
  have ha4 : a ^ (4 : ℝ) = a ^ 4 := by norm_cast
  rw [hpa, hpb, ha4] at hy
  linarith

theorem eq22_summable_16_15 :
    Summable (fun k : ℕ => ((k + 1 : ℝ) ^ (-(16 : ℝ) / 15))) := by
  have h : Summable (fun k : ℕ => ((k : ℝ) ^ (-(16 : ℝ) / 15))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h

theorem eq22_summable_6_5 :
    Summable (fun k : ℕ => ((k + 1 : ℝ) ^ (-(6 : ℝ) / 5))) := by
  have h : Summable (fun k : ℕ => ((k : ℝ) ^ (-(6 : ℝ) / 5))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h

end FejesToth.AlgebraicCore
