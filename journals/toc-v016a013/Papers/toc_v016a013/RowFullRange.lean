module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankit Garg, Mika Göös, Pritish Kamath,
   Dmitry Sokolov, "Monotone Circuit Lower Bounds from Resolution", toc-v016a013, DOI:
   https://doi.org/10.4086/toc.2020.v016a013. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v016a013.Defs
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Probability.MinEntropy
public import CslibFrontier.Probability.SmallBias
import CslibFrontier.Foundations.BooleanAnalysis.LevelK
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.SmallBias.Pointwise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Row Full-Range Lemma for Structured Rectangles (`toc-v016a013`, Sections 4.1, 7, and 9)

Proves Fact 7.1 (conditioning bound for min-entropy), Claim 9.1 (strengthened Fourier bias bound
for `ρ`-structured rectangles, including a direct proof of the cited `[22, Lem. 8, Eq. 4]`
calculation via the Level-`k` Fourier inequality), Claim 9.2 (full support from decaying parity
biases), Lemma 4.4 (existence of a single `ρ`-like row in a `ρ`-structured rectangle), and
Lemma 4.3 (every `ρ`-structured rectangle is `ρ`-like).

## Main results

- `fact_7_1_minEntropy_cond`: `H_∞(X | E) ≥ H_∞(X) - log₂(1 / Pr[E])` (Fact 7.1).
- `claim_9_1`: `𝔼_{x ∈ X} |𝔼_{y ∈ Y} χ_I(G(x, y))| ≤ n^{-5|I|}` for `ρ`-structured `X × Y`
  (Claim 9.1).
- `claim_9_2`: full support over `{0,1}^J` when every nonempty `I ⊆ J` has parity bias at most
  `n^{-3|I|}` (Claim 9.2).
- `lemma_4_4`: every `ρ`-structured rectangle `X × Y` with `n ≥ 2` and `m ≥ n^60` has a row
  `x ∈ X` such that `{x} × Y` is `ρ`-like (Lemma 4.4).
- `lemma_4_3`: every `ρ`-structured rectangle with `n ≥ 2` and `m ≥ n^60` is `ρ`-like (Lemma 4.3).
-/

public section

namespace Papers.toc_v016a013

open Finset
open scoped BigOperators
open Cslib
open Cslib.BitString
open Cslib.Communication.Lifting
open Cslib.Probability

/-! ### Fact 7.1: Conditioning Min-Entropy -/

/-- **Fact 7.1**: conditioning a distribution `p` on an event `E` of positive probability reduces
its min-entropy by at most `log₂ (1 / Pr[E])`. -/
theorem fact_7_1_minEntropy_cond {α : Type*} (p : PMF α) (E : Set α)
    (hE : ∃ a ∈ E, a ∈ p.support) :
    PMF.minEntropy p - Real.logb 2 (1 / (p.toOuterMeasure E).toReal) ≤
      PMF.minEntropy (p.filter E hE) := by
  classical
  have hE_pos : 0 < (p.toOuterMeasure E).toReal := (PMF.toOuterMeasure_toReal_pos_iff p E).2 hE
  rw [PMF.le_minEntropy_iff]
  intro a
  rw [PMF.filter_apply_toReal]
  split_ifs with ha
  · have hmass := PMF.toReal_apply_le_rpow_neg_minEntropy p a
    have hpow :
        (2 : ℝ) ^ (-(PMF.minEntropy p - Real.logb 2 (1 / (p.toOuterMeasure E).toReal))) =
          (2 : ℝ) ^ (-PMF.minEntropy p) / (p.toOuterMeasure E).toReal := by
      rw [neg_sub, sub_eq_add_neg, add_comm, Real.rpow_add two_pos,
        Real.rpow_logb two_pos (by norm_num) (one_div_pos.2 hE_pos), one_div, div_eq_mul_inv]
    rw [hpow]
    exact div_le_div_of_nonneg_right hmass hE_pos.le
  · positivity

/-! ### Level-`k` Fourier Calculation (`[22, Lem. 8, Eq. 4]`) -/

/-- For a subset `A ⊆ {0,1}^{mn}` of density at least `2^{-n³}` (`n ≥ 2`), the degree-`k`
Fourier weight of its indicator normalized by its density `α = 𝔼[1_A]` is bounded by
`(4 n³)^k`. -/
private theorem level_k_indicator_bound {n m k : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    (A : Set (Fin n × Fin m → Bool))
    (hA : (2 : ℝ) ^ (-(n : ℝ) ^ 3) ≤ 𝔼 w, A.indicator (1 : (Fin n × Fin m → Bool) → ℝ) w) :
    ∑ S : Finset (Fin n × Fin m) with #S ≤ k,
        fourierCoeff (A.indicator 1) S ^ 2 ≤
      (4 * (n : ℝ) ^ 3) ^ k *
        (𝔼 w, A.indicator (1 : (Fin n × Fin m → Bool) → ℝ) w) ^ 2 := by
  set α := 𝔼 w, A.indicator (1 : (Fin n × Fin m → Bool) → ℝ) w
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hA
  have hα_inv_le : α⁻¹ ≤ (2 : ℝ) ^ ((n : ℝ) ^ 3) := by
    rw [inv_le_comm₀ hα_pos (by positivity), ← Real.rpow_neg two_pos.le]
    exact hA
  have hlog_inv : Real.log α⁻¹ ≤ (n : ℝ) ^ 3 * Real.log 2 := by
    calc Real.log α⁻¹ ≤ Real.log ((2 : ℝ) ^ ((n : ℝ) ^ 3)) :=
          Real.log_le_log (inv_pos.2 hα_pos) hα_inv_le
      _ = (n : ℝ) ^ 3 * Real.log 2 := Real.log_rpow two_pos _
  by_cases hcase : (k : ℝ) ≤ 2 * Real.log α⁻¹
  · have hlk := sum_filter_card_le_fourierCoeff_indicator_sq_le_log_pow hk A hcase
    refine hlk.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg α))
    have hlog_nn : 0 ≤ Real.log α⁻¹ := by linarith [show (0 : ℝ) < k by exact_mod_cast hk]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hexp_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hprod : 2 * Real.exp 1 * Real.log 2 ≤ 4 := by
      nlinarith [Real.exp_pos 1, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    calc 2 * Real.exp 1 / k * Real.log α⁻¹
        ≤ 2 * Real.exp 1 / 1 * ((n : ℝ) ^ 3 * Real.log 2) := by
          refine mul_le_mul ?_ hlog_inv hlog_nn (by positivity)
          exact div_le_div_of_nonneg_left (by positivity) zero_lt_one hk1
      _ = (2 * Real.exp 1 * Real.log 2) * (n : ℝ) ^ 3 := by ring
      _ ≤ 4 * (n : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hprod (by positivity)
  · push Not at hcase
    have hparseval :
        ∑ S : Finset (Fin n × Fin m) with #S ≤ k, fourierCoeff (A.indicator 1) S ^ 2 ≤ α := by
      calc ∑ S : Finset (Fin n × Fin m) with #S ≤ k, fourierCoeff (A.indicator 1) S ^ 2
          ≤ ∑ S : Finset (Fin n × Fin m), fourierCoeff (A.indicator 1) S ^ 2 :=
            sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
        _ = 𝔼 w, A.indicator (1 : (Fin n × Fin m → Bool) → ℝ) w ^ 2 :=
            (expect_sq_eq_sum_fourierCoeff_sq _).symm
        _ = α := by
            refine expect_congr rfl fun w _ ↦ ?_
            by_cases hw : w ∈ A <;> simp [Set.indicator, hw]
    have hinv_exp : α⁻¹ ≤ (4 * (n : ℝ) ^ 3) ^ k := by
      have hexp1 : α⁻¹ = Real.exp (Real.log α⁻¹) := (Real.exp_log (inv_pos.2 hα_pos)).symm
      have hhalf : Real.exp (1 / 2 : ℝ) ≤ 4 * (n : ℝ) ^ 3 := by
        have hexp_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
        have hle1 : Real.exp (1 / 2 : ℝ) ≤ Real.exp 1 := Real.exp_le_exp.2 (by norm_num)
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [sq_nonneg ((n : ℝ) - 2)]
      calc α⁻¹ = Real.exp (Real.log α⁻¹) := hexp1
        _ ≤ Real.exp ((k : ℝ) * (1 / 2 : ℝ)) := Real.exp_le_exp.2 (by linarith)
        _ = Real.exp (1 / 2 : ℝ) ^ k := by rw [Real.exp_nat_mul]
        _ ≤ (4 * (n : ℝ) ^ 3) ^ k := pow_le_pow_left₀ (Real.exp_pos _).le hhalf k
    calc ∑ S : Finset (Fin n × Fin m) with #S ≤ k, fourierCoeff (A.indicator 1) S ^ 2
        ≤ α := hparseval
      _ = α⁻¹ * α ^ 2 := by field_simp
      _ ≤ (4 * (n : ℝ) ^ 3) ^ k * α ^ 2 :=
          mul_le_mul_of_nonneg_right hinv_exp (sq_nonneg α)

/-- **Calculation from `[22, Lem. 8, Eq. 4]`** proved directly from the Level-`k` Fourier
inequality: if `X' ⊆ [m]^n` has marginal min-entropy at least `0.8 |I| log₂ m` on a nonempty set
`I ⊆ [n]` and `|Y| ≥ 2^{mn - n³}` (`n ≥ 2`, `m ≥ n^60`), then
`|𝔼_{x ∈ X'} 𝔼_{y ∈ Y} χ_I(G(x, y))| ≤ (1 / 2) n^{-5|I|}`. -/
private theorem abs_expect_chi_le_of_dense_and_large_Y {n m : ℕ} (hn : 2 ≤ n) (hm : n ^ 60 ≤ m)
    {I : Finset (Fin n)} (hI : I.Nonempty)
    {X' : Finset (Fin n → Fin m)} (hX'ne : X'.Nonempty)
    (hX'_dense : ∀ a : I → Fin m,
      (#(X'.filter fun x ↦ ∀ i : I, x i = a i) : ℝ) ≤
        (X'.card : ℝ) * (m : ℝ) ^ (-(4 / 5 : ℝ) * I.card))
    {Y : Finset (Fin n → Fin m → Bool)}
    (hY : (2 : ℝ) ^ ((m * n : ℝ) - (n : ℝ) ^ 3) ≤ (Y.card : ℝ)) :
    |((X'.card : ℝ)⁻¹ * ∑ x ∈ X', ((Y.card : ℝ)⁻¹ * ∑ y ∈ Y, chi ℝ I (ind x y)))| ≤
      (1 / 2 : ℝ) * ((n : ℝ) ^ (5 * I.card))⁻¹ := by
  classical
  have hm_pos : (0 : ℝ) < m := by
    have : 0 < n ^ 60 := pow_pos (by omega) 60
    exact_mod_cast lt_of_lt_of_le this hm
  have hX'_pos : (0 : ℝ) < X'.card := by exact_mod_cast hX'ne.card_pos
  have hY_pos : (0 : ℝ) < Y.card := lt_of_lt_of_le (by positivity) hY
  let e : (Fin n → Fin m → Bool) ≃ (Fin n × Fin m → Bool) := (Equiv.curry (Fin n) (Fin m) Bool).symm
  let A : Set (Fin n × Fin m → Bool) := {w | e.symm w ∈ Y}
  have hcard_cube : (Fintype.card (Fin n × Fin m → Bool) : ℝ) = (2 : ℝ) ^ (m * n) := by
    simp [Fintype.card_pi, mul_comm]
  let α : ℝ := 𝔼 w, A.indicator (1 : (Fin n × Fin m → Bool) → ℝ) w
  have hα_eq : α = (Y.card : ℝ) / (2 : ℝ) ^ (m * n) := by
    have hsum :
        (∑ w : Fin n × Fin m → Bool, A.indicator (1 : (Fin n × Fin m → Bool) → ℝ) w) =
          (Y.card : ℝ) := by
      rw [← Equiv.sum_comp e]
      have hfilt :
          (∑ y : Fin n → Fin m → Bool,
            A.indicator (1 : (Fin n × Fin m → Bool) → ℝ) (e y)) =
            ∑ y : Fin n → Fin m → Bool, if y ∈ Y then (1 : ℝ) else 0 := by
        refine sum_congr rfl fun y _ ↦ ?_
        by_cases hy : y ∈ Y <;> simp [A, Set.indicator, hy]
      rw [hfilt, sum_boole, filter_mem_eq_inter, univ_inter]
    rw [show α = (∑ w, A.indicator (1 : (Fin n × Fin m → Bool) → ℝ) w) /
        (Fintype.card (Fin n × Fin m → Bool) : ℝ) by
      simp [α, Fintype.expect_eq_sum_div_card]]
    rw [hsum, hcard_cube]
  have hα_pos : 0 < α := by rw [hα_eq]; positivity
  have hα_lb : (2 : ℝ) ^ (-(n : ℝ) ^ 3) ≤ α := by
    rw [hα_eq, le_div_iff₀ (by positivity)]
    have hpow : (2 : ℝ) ^ (-(n : ℝ) ^ 3) * (2 : ℝ) ^ (m * n) =
        (2 : ℝ) ^ ((m * n : ℝ) - (n : ℝ) ^ 3) := by
      rw [← Real.rpow_natCast (2 : ℝ) (m * n), ← Real.rpow_add two_pos, Nat.cast_mul]
      congr 1; ring
    rw [hpow]
    exact hY
  let S : (I → Fin m) → Finset (Fin n × Fin m) := fun a ↦ univ.image fun i : I ↦ (i.1, a i)
  have hS_card : ∀ a, #(S a) = #I := fun a ↦ by
    have hinj : Function.Injective (fun i : I ↦ (i.1, a i)) := fun i j h ↦
      Subtype.ext (Prod.mk.inj h).1
    simpa [S] using card_image_of_injective (univ : Finset I) hinj
  have hS_inj : Function.Injective S := fun a₁ a₂ h ↦ by
    funext i
    have hmem : (i.1, a₁ i) ∈ S a₂ := h ▸ mem_image.2 ⟨i, mem_univ _, rfl⟩
    obtain ⟨j, -, hj⟩ := mem_image.1 hmem
    have hij : j = i := Subtype.ext (Prod.mk.inj hj).1
    subst hij
    exact (Prod.mk.inj hj).2.symm
  have hchi_eq : ∀ (x : Fin n → Fin m) (y : Fin n → Fin m → Bool),
      chi ℝ I (ind x y) = chi ℝ (S (fun i : I ↦ x i)) (e y) := by
    intro x y
    unfold chi
    have hprod1 : (∏ i ∈ I, (-1 : ℝ) ^ (ind x y i).toNat) =
        ∏ i : I, (-1 : ℝ) ^ (y i.1 (x i.1)).toNat := by
      rw [← Finset.prod_coe_sort I (fun i ↦ (-1 : ℝ) ^ (ind x y i).toNat)]
      rfl
    have hinj : Function.Injective (fun i : I ↦ (i.1, x i.1)) := fun i j h ↦
      Subtype.ext (Prod.mk.inj h).1
    rw [hprod1, show S (fun i : I ↦ x i) = univ.image (fun i : I ↦ (i.1, x i.1)) from rfl,
      prod_image (fun i _ j _ h ↦ hinj h)]
    rfl
  have hfourier_eq : ∀ a : I → Fin m,
      (Y.card : ℝ)⁻¹ * ∑ y ∈ Y, chi ℝ (S a) (e y) = α⁻¹ * fourierCoeff (A.indicator 1) (S a) := by
    intro a
    have hfc : fourierCoeff (A.indicator 1) (S a) =
        (∑ y ∈ Y, chi ℝ (S a) (e y)) / (2 : ℝ) ^ (m * n) := by
      rw [fourierCoeff, Fintype.expect_eq_sum_div_card, hcard_cube]
      congr 1
      rw [← Equiv.sum_comp e]
      have hite :
          (∑ y : Fin n → Fin m → Bool,
            A.indicator (1 : (Fin n × Fin m → Bool) → ℝ) (e y) * chi ℝ (S a) (e y)) =
            ∑ y : Fin n → Fin m → Bool, if y ∈ Y then chi ℝ (S a) (e y) else 0 := by
        refine sum_congr rfl fun y _ ↦ ?_
        by_cases hy : y ∈ Y <;> simp [A, Set.indicator, hy]
      rw [hite, ← sum_filter, filter_mem_eq_inter, univ_inter]
    rw [hfc, hα_eq]
    field_simp
  let p : (I → Fin m) → ℝ := fun a ↦
    (#(X'.filter fun x ↦ ∀ i : I, x i = a i) : ℝ) / (X'.card : ℝ)
  have hp_nonneg : ∀ a, 0 ≤ p a := fun _ ↦ by positivity
  have hp_sum : ∑ a : I → Fin m, p a = 1 := by
    have hfib : ∑ a : I → Fin m, #(X'.filter fun x ↦ ∀ i : I, x i = a i) = #X' := by
      have hcard := Finset.card_eq_sum_card_fiberwise (f := fun x (i : I) ↦ x i)
        (s := X') (t := (univ : Finset (I → Fin m))) (fun _ _ ↦ mem_univ _)
      rw [hcard]
      refine sum_congr rfl fun a _ ↦ congrArg Finset.card (by ext x; simp [funext_iff])
    rw [← sum_div, ← Nat.cast_sum, hfib, div_self hX'_pos.ne']
  have hp_le : ∀ a, p a ≤ (m : ℝ) ^ (-(4 / 5 : ℝ) * I.card) := fun a ↦ by
    rw [div_le_iff₀ hX'_pos, mul_comm]
    exact hX'_dense a
  have hsum_group :
      (X'.card : ℝ)⁻¹ * ∑ x ∈ X', ((Y.card : ℝ)⁻¹ * ∑ y ∈ Y, chi ℝ I (ind x y)) =
        α⁻¹ * ∑ a : I → Fin m, p a * fourierCoeff (A.indicator 1) (S a) := by
    have hsplit : ∑ x ∈ X', ((Y.card : ℝ)⁻¹ * ∑ y ∈ Y, chi ℝ I (ind x y)) =
        ∑ a : I → Fin m, ∑ x ∈ X'.filter (fun x ↦ ∀ i : I, x i = a i),
          ((Y.card : ℝ)⁻¹ * ∑ y ∈ Y, chi ℝ (S a) (e y)) := by
      have h := (Finset.sum_fiberwise_of_maps_to (g := fun x (i : I) ↦ x i)
        (s := X') (t := (univ : Finset (I → Fin m))) (fun _ _ ↦ mem_univ _)
        (fun x ↦ (Y.card : ℝ)⁻¹ * ∑ y ∈ Y, chi ℝ I (ind x y))).symm
      rw [h]
      refine sum_congr rfl fun a _ ↦ ?_
      have hfeq : (X'.filter fun x ↦ (fun i : I ↦ x i) = a) =
          X'.filter fun x ↦ ∀ i : I, x i = a i := by
        ext x; simp [funext_iff]
      rw [hfeq]
      refine sum_congr rfl fun x hx ↦ ?_
      have hxa : (fun i : I ↦ x i) = a := funext (mem_filter.1 hx).2
      congr 1
      refine sum_congr rfl fun y _ ↦ ?_
      rw [hchi_eq x y, hxa]
    rw [hsplit, mul_sum, mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [sum_const, nsmul_eq_mul, hfourier_eq a]
    simp only [p]
    ring
  rw [hsum_group, abs_mul, abs_of_pos (inv_pos.2 hα_pos)]
  have hcs : (∑ a : I → Fin m, p a * fourierCoeff (A.indicator 1) (S a)) ^ 2 ≤
      (∑ a : I → Fin m, p a ^ 2) * ∑ a : I → Fin m, fourierCoeff (A.indicator 1) (S a) ^ 2 :=
    sum_mul_sq_le_sq_mul_sq univ p (fun a ↦ fourierCoeff (A.indicator 1) (S a))
  have hp2 : ∑ a : I → Fin m, p a ^ 2 ≤ (m : ℝ) ^ (-(4 / 5 : ℝ) * I.card) := by
    calc ∑ a : I → Fin m, p a ^ 2
        = ∑ a : I → Fin m, p a * p a := sum_congr rfl fun _ _ ↦ sq _
      _ ≤ ∑ a : I → Fin m, (m : ℝ) ^ (-(4 / 5 : ℝ) * I.card) * p a :=
          sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (hp_le a) (hp_nonneg a)
      _ = (m : ℝ) ^ (-(4 / 5 : ℝ) * I.card) * ∑ a : I → Fin m, p a := (mul_sum _ _ _).symm
      _ = (m : ℝ) ^ (-(4 / 5 : ℝ) * I.card) := by rw [hp_sum, mul_one]
  have hF2 : ∑ a : I → Fin m, fourierCoeff (A.indicator 1) (S a) ^ 2 ≤
      (4 * (n : ℝ) ^ 3) ^ I.card * α ^ 2 := by
    have himg : ∑ a : I → Fin m, fourierCoeff (A.indicator 1) (S a) ^ 2 ≤
        ∑ T : Finset (Fin n × Fin m) with #T ≤ #I, fourierCoeff (A.indicator 1) T ^ 2 := by
      rw [← sum_image (f := fun T ↦ fourierCoeff (A.indicator 1) T ^ 2)
        (fun a _ b _ h ↦ hS_inj h)]
      refine sum_le_sum_of_subset_of_nonneg (fun T hT ↦ ?_) (fun _ _ _ ↦ sq_nonneg _)
      obtain ⟨a, -, rfl⟩ := mem_image.1 hT
      exact mem_filter.2 ⟨mem_univ _, (hS_card a).le⟩
    exact himg.trans (level_k_indicator_bound hn hI.card_pos A hα_lb)
  have hsq : (α⁻¹ * |∑ a : I → Fin m, p a * fourierCoeff (A.indicator 1) (S a)|) ^ 2 ≤
      ((1 / 2 : ℝ) * ((n : ℝ) ^ (5 * I.card))⁻¹) ^ 2 := by
    have h1 : (α⁻¹ * |∑ a : I → Fin m, p a * fourierCoeff (A.indicator 1) (S a)|) ^ 2 ≤
        (m : ℝ) ^ (-(4 / 5 : ℝ) * I.card) * (4 * (n : ℝ) ^ 3) ^ I.card := by
      rw [mul_pow, sq_abs]
      calc α⁻¹ ^ 2 * (∑ a : I → Fin m, p a * fourierCoeff (A.indicator 1) (S a)) ^ 2
          ≤ α⁻¹ ^ 2 *
              ((m : ℝ) ^ (-(4 / 5 : ℝ) * I.card) * ((4 * (n : ℝ) ^ 3) ^ I.card * α ^ 2)) :=
            mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul hp2 hF2
              (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))) (sq_nonneg _)
        _ = (m : ℝ) ^ (-(4 / 5 : ℝ) * I.card) * (4 * (n : ℝ) ^ 3) ^ I.card := by
            field_simp
    refine h1.trans ?_
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hm_rpow : (n : ℝ) ^ (48 * I.card) ≤ (m : ℝ) ^ ((4 / 5 : ℝ) * I.card) := by
      have hm' : ((n : ℝ) ^ (60 : ℕ)) ≤ m := by exact_mod_cast hm
      calc (n : ℝ) ^ (48 * I.card)
          = ((n : ℝ) ^ (60 : ℕ)) ^ ((4 / 5 : ℝ) * I.card) := by
            rw [← Real.rpow_natCast (n : ℝ) 60, ← Real.rpow_mul hn_pos.le,
              ← Real.rpow_natCast (n : ℝ) (48 * I.card)]
            congr 1; push_cast; ring
        _ ≤ (m : ℝ) ^ ((4 / 5 : ℝ) * I.card) :=
            Real.rpow_le_rpow (by positivity) hm' (by positivity)
    have hbase : (m : ℝ) ^ (-(4 / 5 : ℝ) * I.card) ≤ ((n : ℝ) ^ (48 * I.card))⁻¹ := by
      rw [show -(4 / 5 : ℝ) * I.card = -((4 / 5 : ℝ) * I.card) by ring, Real.rpow_neg hm_pos.le]
      exact inv_anti₀ (by positivity) hm_rpow
    have hmul : (m : ℝ) ^ (-(4 / 5 : ℝ) * I.card) * (4 * (n : ℝ) ^ 3) ^ I.card ≤
        (4 * (n : ℝ) ^ 3) ^ I.card / (n : ℝ) ^ (48 * I.card) := by
      calc (m : ℝ) ^ (-(4 / 5 : ℝ) * I.card) * (4 * (n : ℝ) ^ 3) ^ I.card
          ≤ ((n : ℝ) ^ (48 * I.card))⁻¹ * (4 * (n : ℝ) ^ 3) ^ I.card :=
            mul_le_mul_of_nonneg_right hbase (by positivity)
        _ = (4 * (n : ℝ) ^ 3) ^ I.card / (n : ℝ) ^ (48 * I.card) := by ring
    refine hmul.trans ?_
    have h4 : (4 : ℝ) * (4 * (n : ℝ) ^ 3) ^ I.card * (n : ℝ) ^ (10 * I.card) ≤
        (n : ℝ) ^ (48 * I.card) := by
      have h4le : (4 : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by nlinarith
      have h4I : (4 : ℝ) ^ I.card ≤ (n : ℝ) ^ (2 * I.card) := by
        rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h4le _
      have h1I : 1 ≤ I.card := hI.card_pos
      calc (4 : ℝ) * (4 * (n : ℝ) ^ 3) ^ I.card * (n : ℝ) ^ (10 * I.card)
          = 4 * (4 : ℝ) ^ I.card * (n : ℝ) ^ (3 * I.card) * (n : ℝ) ^ (10 * I.card) := by
            rw [mul_pow, ← pow_mul]; ring
        _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ (2 * I.card) * (n : ℝ) ^ (3 * I.card) *
              (n : ℝ) ^ (10 * I.card) := by gcongr
        _ = (n : ℝ) ^ (2 + 2 * I.card + 3 * I.card + 10 * I.card) := by
            simp only [← pow_add]
        _ ≤ (n : ℝ) ^ (48 * I.card) :=
            pow_le_pow_right₀ (by linarith) (by omega)
    rw [show ((1 / 2 : ℝ) * ((n : ℝ) ^ (5 * I.card))⁻¹) ^ 2 =
          1 / (4 * (n : ℝ) ^ (10 * I.card)) by
        rw [mul_pow, inv_pow, ← pow_mul, show 5 * I.card * 2 = 10 * I.card by ring]; ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hsq_le : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → u ^ 2 ≤ v ^ 2 → u ≤ v :=
    fun {u v} _ _ huv => by nlinarith [sq_nonneg (u - v)]
  exact hsq_le (mul_nonneg (inv_nonneg.2 hα_pos.le) (abs_nonneg _)) (by positivity) hsq

/-! ### Claim 9.1, Claim 9.2, Lemma 4.4, and Lemma 4.3 -/

/-- **Claim 9.1** (strengthening `[22, Lemma 8]`): for any `ρ`-structured rectangle `X × Y`
with `n ≥ 2` and `m ≥ n^60`, and every nonempty `I ⊆ free ρ`,
`𝔼_{x ∈ X} |𝔼_{y ∈ Y} χ_I(G(x, y))| ≤ n^{-5|I|}`. -/
theorem claim_9_1 {n m : ℕ} (hn : 2 ≤ n) (hm : n ^ 60 ≤ m)
    {ρ : PartialAssign n} {X : Finset (Fin n → Fin m)}
    {Y : Finset (Fin n → Fin m → Bool)} (hS : IsRhoStructured ρ X Y)
    {I : Finset (Fin n)} (hIF : I ⊆ ρ.free) (hI : I.Nonempty) :
    (X.card : ℝ)⁻¹ * ∑ x ∈ X, |(Y.card : ℝ)⁻¹ * ∑ y ∈ Y, chi ℝ I (ind x y)| ≤
      ((n : ℝ) ^ (5 * I.card))⁻¹ := by
  classical
  have hm_pos : (0 : ℝ) < m := by
    have : 0 < n ^ 60 := pow_pos (by omega) 60
    exact_mod_cast lt_of_lt_of_le this hm
  have hX_pos : (0 : ℝ) < X.card := by exact_mod_cast hS.row_nonempty.card_pos
  have hY_pos : (0 : ℝ) < Y.card := by exact_mod_cast hS.col_nonempty.card_pos
  have hY_rpow : (2 : ℝ) ^ ((m * n : ℝ) - (n : ℝ) ^ 3) ≤ (Y.card : ℝ) := by
    rw [Real.rpow_sub two_pos, div_le_iff₀ (by positivity)]
    have h1 : (2 : ℝ) ^ ((m * n : ℝ)) = (2 : ℝ) ^ (m * n) := by
      exact_mod_cast Real.rpow_natCast (2 : ℝ) (m * n)
    have h2 : (2 : ℝ) ^ ((n : ℝ) ^ 3) = (2 : ℝ) ^ (n ^ 3) := by
      have : (n : ℝ) ^ 3 = ((n ^ 3 : ℕ) : ℝ) := by push_cast; rfl
      rw [this, Real.rpow_natCast]
    rw [h1, h2, mul_comm (Y.card : ℝ)]
    exact hS.col_large
  let f : (Fin n → Fin m) → ℝ := fun x ↦ (Y.card : ℝ)⁻¹ * ∑ y ∈ Y, chi ℝ I (ind x y)
  have hf_le_one : ∀ x, |f x| ≤ 1 := fun x ↦ by
    rw [abs_mul, abs_of_pos (inv_pos.2 hY_pos), inv_mul_le_iff₀ hY_pos, mul_one]
    calc |∑ y ∈ Y, chi ℝ I (ind x y)|
        ≤ ∑ y ∈ Y, |chi ℝ I (ind x y)| := abs_sum_le_sum_abs _ _
      _ = Y.card := by simp
  let Xpos : Finset (Fin n → Fin m) := X.filter fun x ↦ 0 < f x
  let Xneg : Finset (Fin n → Fin m) := X.filter fun x ↦ f x < 0
  have hhalf : ∀ (X' : Finset (Fin n → Fin m)), X' ⊆ X →
      |((X.card : ℝ)⁻¹ * ∑ x ∈ X', f x)| ≤ (1 / 2 : ℝ) * ((n : ℝ) ^ (5 * I.card))⁻¹ := by
    intro X' hX'
    by_cases hsmall : (X'.card : ℝ) ≤ (1 / 2 : ℝ) * ((n : ℝ) ^ (5 * I.card))⁻¹ * (X.card : ℝ)
    · rw [abs_mul, abs_of_pos (inv_pos.2 hX_pos)]
      have hsum_le : |∑ x ∈ X', f x| ≤ (X'.card : ℝ) := by
        calc |∑ x ∈ X', f x| ≤ ∑ x ∈ X', |f x| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _x ∈ X', (1 : ℝ) := sum_le_sum fun x _ ↦ hf_le_one x
          _ = (X'.card : ℝ) := by simp
      calc (X.card : ℝ)⁻¹ * |∑ x ∈ X', f x|
          ≤ (X.card : ℝ)⁻¹ * (X'.card : ℝ) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ ≤ (X.card : ℝ)⁻¹ * ((1 / 2 : ℝ) * ((n : ℝ) ^ (5 * I.card))⁻¹ * (X.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hsmall (by positivity)
        _ = (1 / 2 : ℝ) * ((n : ℝ) ^ (5 * I.card))⁻¹ := by field_simp
    · push Not at hsmall
      have hX'ne : X'.Nonempty := by
        refine card_pos.1 ((Nat.cast_pos (α := ℝ)).1 ?_)
        have : (0 : ℝ) < (1 / 2 : ℝ) * ((n : ℝ) ^ (5 * I.card))⁻¹ * (X.card : ℝ) := by positivity
        linarith
      have hX'_pos : (0 : ℝ) < X'.card := by exact_mod_cast hX'ne.card_pos
      have hX'_dense : ∀ a : I → Fin m,
          (#(X'.filter fun x ↦ ∀ i : I, x i = a i) : ℝ) ≤
            (X'.card : ℝ) * (m : ℝ) ^ (-(4 / 5 : ℝ) * I.card) := by
        intro a
        let α : Fin n → Fin m := fun i ↦ if hi : i ∈ I then a ⟨i, hi⟩ else hX'ne.choose i
        have hsub : (X'.filter fun x ↦ ∀ i : I, x i = a i) ⊆
            X.filter fun x ↦ ∀ i ∈ I, x i = α i := by
          intro x hx
          obtain ⟨hx', hxa⟩ := mem_filter.1 hx
          exact mem_filter.2 ⟨hX' hx', fun i hi ↦ by simp [α, hi, hxa ⟨i, hi⟩]⟩
        have hcard_le : (#(X'.filter fun x ↦ ∀ i : I, x i = a i) : ℝ) ≤
            #(X.filter fun x ↦ ∀ i ∈ I, x i = α i) := by
          exact_mod_cast card_le_card hsub
        have hdense_X := hS.dense I hIF hI α
        have hpow_pos : (0 : ℝ) < ((m : ℝ) ^ (9 / 10 : ℝ)) ^ I.card := by positivity
        have h1 : (#(X'.filter fun x ↦ ∀ i : I, x i = a i) : ℝ) ≤
            (X.card : ℝ) / ((m : ℝ) ^ (9 / 10 : ℝ)) ^ I.card := by
          rw [le_div_iff₀ hpow_pos]
          exact (mul_le_mul_of_nonneg_right hcard_le hpow_pos.le).trans hdense_X
        have h2 : (X.card : ℝ) ≤ 2 * (n : ℝ) ^ (5 * I.card) * (X'.card : ℝ) := by
          have hpos : (0 : ℝ) < 2 * (n : ℝ) ^ (5 * I.card) := by positivity
          have hm1 := mul_le_mul_of_nonneg_left hsmall.le hpos.le
          have hcancel : 2 * (n : ℝ) ^ (5 * I.card) *
              ((1 / 2 : ℝ) * ((n : ℝ) ^ (5 * I.card))⁻¹ * (X.card : ℝ)) = (X.card : ℝ) := by
            field_simp
          linarith
        have hratio : 2 * (n : ℝ) ^ (5 * I.card) / ((m : ℝ) ^ (9 / 10 : ℝ)) ^ I.card ≤
            (m : ℝ) ^ (-(4 / 5 : ℝ) * I.card) := by
          have hrpow1 :
              ((m : ℝ) ^ (9 / 10 : ℝ)) ^ I.card = (m : ℝ) ^ ((9 / 10 : ℝ) * I.card) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
          rw [hrpow1, div_le_iff₀ (by positivity), ← Real.rpow_add hm_pos,
            show -(4 / 5 : ℝ) * I.card + (9 / 10 : ℝ) * I.card = (1 / 10 : ℝ) * I.card by ring]
          have h2le : (2 : ℝ) ≤ (n : ℝ) ^ I.card := by
            have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
            calc (2 : ℝ) ≤ n := hn2
              _ ≤ (n : ℝ) ^ I.card := le_self_pow₀ (by linarith) hI.card_pos.ne'
          have hm' : ((n : ℝ) ^ (60 : ℕ)) ≤ m := by exact_mod_cast hm
          calc 2 * (n : ℝ) ^ (5 * I.card)
              ≤ (n : ℝ) ^ I.card * (n : ℝ) ^ (5 * I.card) := by gcongr
            _ = (n : ℝ) ^ (6 * I.card) := by rw [← pow_add]; congr 1; omega
            _ = ((n : ℝ) ^ (60 : ℕ)) ^ ((1 / 10 : ℝ) * I.card) := by
                rw [← Real.rpow_natCast (n : ℝ) 60, ← Real.rpow_mul (by positivity),
                  ← Real.rpow_natCast (n : ℝ) (6 * I.card)]
                congr 1; push_cast; ring
            _ ≤ (m : ℝ) ^ ((1 / 10 : ℝ) * I.card) :=
                Real.rpow_le_rpow (by positivity) hm' (by positivity)
        calc (#(X'.filter fun x ↦ ∀ i : I, x i = a i) : ℝ)
            ≤ (X.card : ℝ) / ((m : ℝ) ^ (9 / 10 : ℝ)) ^ I.card := h1
          _ ≤ (2 * (n : ℝ) ^ (5 * I.card) * (X'.card : ℝ)) /
                ((m : ℝ) ^ (9 / 10 : ℝ)) ^ I.card :=
              div_le_div_of_nonneg_right h2 hpow_pos.le
          _ = (X'.card : ℝ) *
                (2 * (n : ℝ) ^ (5 * I.card) / ((m : ℝ) ^ (9 / 10 : ℝ)) ^ I.card) := by
              ring
          _ ≤ (X'.card : ℝ) * (m : ℝ) ^ (-(4 / 5 : ℝ) * I.card) :=
              mul_le_mul_of_nonneg_left hratio hX'_pos.le
      have hcalc := abs_expect_chi_le_of_dense_and_large_Y hn hm hI hX'ne hX'_dense hY_rpow
      have hratio_le : (X'.card : ℝ) / (X.card : ℝ) ≤ 1 := by
        rw [div_le_one hX_pos]
        exact_mod_cast card_le_card hX'
      have hrew : (X.card : ℝ)⁻¹ * ∑ x ∈ X', f x =
          ((X'.card : ℝ) / (X.card : ℝ)) * ((X'.card : ℝ)⁻¹ * ∑ x ∈ X', f x) := by
        field_simp
      rw [hrew, abs_mul, abs_of_pos (div_pos hX'_pos hX_pos)]
      calc ((X'.card : ℝ) / (X.card : ℝ)) * |(X'.card : ℝ)⁻¹ * ∑ x ∈ X', f x|
          ≤ 1 * |(X'.card : ℝ)⁻¹ * ∑ x ∈ X', f x| :=
            mul_le_mul_of_nonneg_right hratio_le (abs_nonneg _)
        _ = |(X'.card : ℝ)⁻¹ * ∑ x ∈ X', f x| := one_mul _
        _ ≤ (1 / 2 : ℝ) * ((n : ℝ) ^ (5 * I.card))⁻¹ := hcalc
  have hsplit : ∑ x ∈ X, |f x| = (∑ x ∈ Xpos, f x) + (-(∑ x ∈ Xneg, f x)) := by
    have hdisj : Disjoint Xpos Xneg := by
      rw [Finset.disjoint_filter]
      intro x _ h1 h2; linarith
    have hsub : Xpos ∪ Xneg ⊆ X := union_subset (filter_subset _ _) (filter_subset _ _)
    have hzero : ∀ x ∈ X \ (Xpos ∪ Xneg), |f x| = 0 := by
      intro x hx
      obtain ⟨hxX, hnot⟩ := mem_sdiff.1 hx
      simp only [mem_union, Xpos, Xneg, mem_filter, hxX, true_and, not_or, not_lt] at hnot
      have hfx : f x = 0 := le_antisymm hnot.1 hnot.2
      simp [hfx]
    have h1 : ∑ x ∈ X, |f x| = ∑ x ∈ Xpos ∪ Xneg, |f x| := by
      rw [← sum_sdiff hsub]
      simp [sum_eq_zero hzero]
    rw [h1, sum_union hdisj]
    have hp : ∑ x ∈ Xpos, |f x| = ∑ x ∈ Xpos, f x :=
      sum_congr rfl fun x hx ↦ abs_of_pos (mem_filter.1 hx).2
    have hn' : ∑ x ∈ Xneg, |f x| = -(∑ x ∈ Xneg, f x) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun x hx ↦ abs_of_neg (mem_filter.1 hx).2
    rw [hp, hn']
  change (X.card : ℝ)⁻¹ * ∑ x ∈ X, |f x| ≤ _
  rw [hsplit, mul_add]
  have h1 := (le_abs_self _).trans (hhalf Xpos (filter_subset _ _))
  have h2 : (X.card : ℝ)⁻¹ * -(∑ x ∈ Xneg, f x) ≤ (1 / 2 : ℝ) * ((n : ℝ) ^ (5 * I.card))⁻¹ := by
    have := (neg_le_abs _).trans (hhalf Xneg (filter_subset _ _))
    linarith
  linarith

/-- **Claim 9.2** (`[22, Lemma 9]`): if a distribution `p` on `{0,1}^J` (with `#J ≤ n`, `n ≥ 2`)
satisfies `|𝔼[χ_I(z)]| ≤ n^{-3|I|}` for every nonempty `I ⊆ J`, then `p` has full support on
`{0,1}^J`. -/
theorem claim_9_2 {n : ℕ} (hn : 2 ≤ n) {J : Finset (Fin n)} (p : PMF (J → Bool))
    (hbias : ∀ S : Finset J, S.Nonempty → |bias p S| ≤ ((n : ℝ) ^ (3 * S.card))⁻¹) :
    ∀ z : J → Bool, z ∈ p.support := by
  classical
  refine mem_support_of_sum_abs_bias_lt_one p ?_
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hJ : Fintype.card J ≤ n := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using card_le_univ J
  have hsum_le : ∑ S : Finset J with S.Nonempty, |bias p S| ≤
      ∑ S : Finset J with S.Nonempty, ((n : ℝ) ^ (3 * S.card))⁻¹ :=
    sum_le_sum fun S hS ↦ hbias S (mem_filter.1 hS).2
  refine hsum_le.trans_lt ?_
  have hfib : (∑ S : Finset J with S.Nonempty, ((n : ℝ) ^ (3 * S.card))⁻¹) =
      ∑ d ∈ Icc 1 (Fintype.card J),
        (Nat.choose (Fintype.card J) d : ℝ) * ((n : ℝ) ^ (3 * d))⁻¹ := by
    rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := Icc 1 (Fintype.card J))
      (fun S hS ↦ mem_Icc.2 ⟨(mem_filter.1 hS).2.card_pos, card_le_univ S⟩)]
    refine sum_congr rfl fun d hd ↦ ?_
    have hd1 : 1 ≤ d := (mem_Icc.1 hd).1
    have hfilt :
        ((univ : Finset (Finset J)).filter Finset.Nonempty).filter (fun S ↦ #S = d) =
          powersetCard d (univ : Finset J) := by
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨card_pos.1 (by omega), h⟩⟩
    rw [hfilt, sum_congr rfl (fun S hS ↦ by rw [(mem_powersetCard.1 hS).2]), sum_const,
      card_powersetCard, card_univ, nsmul_eq_mul]
  rw [hfib]
  have hterm : ∀ d ∈ Icc 1 (Fintype.card J),
      (Nat.choose (Fintype.card J) d : ℝ) * ((n : ℝ) ^ (3 * d))⁻¹ ≤ ((n : ℝ) ^ (2 * d))⁻¹ := by
    intro d _
    have hch : (Nat.choose (Fintype.card J) d : ℝ) ≤ (n : ℝ) ^ d := by
      calc (Nat.choose (Fintype.card J) d : ℝ)
          ≤ (Fintype.card J : ℝ) ^ d / (d.factorial : ℝ) :=
            Nat.choose_le_pow_div d (Fintype.card J)
        _ ≤ (Fintype.card J : ℝ) ^ d :=
            div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos d)
        _ ≤ (n : ℝ) ^ d := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hJ) d
    calc (Nat.choose (Fintype.card J) d : ℝ) * ((n : ℝ) ^ (3 * d))⁻¹
        ≤ (n : ℝ) ^ d * ((n : ℝ) ^ (3 * d))⁻¹ :=
          mul_le_mul_of_nonneg_right hch (by positivity)
      _ = ((n : ℝ) ^ (2 * d))⁻¹ := by
          have : (n : ℝ) ^ (3 * d) = (n : ℝ) ^ d * (n : ℝ) ^ (2 * d) := by
            rw [← pow_add]; congr 1; omega
          rw [this]
          field_simp
  calc ∑ d ∈ Icc 1 (Fintype.card J),
          (Nat.choose (Fintype.card J) d : ℝ) * ((n : ℝ) ^ (3 * d))⁻¹
      ≤ ∑ d ∈ Icc 1 (Fintype.card J), ((n : ℝ) ^ (2 * d))⁻¹ := sum_le_sum hterm
    _ ≤ ∑ d ∈ Icc 1 (Fintype.card J), ((1 / 4 : ℝ) ^ d) := by
        refine sum_le_sum fun d _ ↦ ?_
        rw [show (1 / 4 : ℝ) ^ d = ((4 : ℝ) ^ d)⁻¹ by simp [one_div, inv_pow],
          show (n : ℝ) ^ (2 * d) = ((n : ℝ) ^ 2) ^ d by rw [pow_mul]]
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) (by nlinarith) d)
    _ < 1 := by
        have hexact : ∀ m : ℕ, 3 * ∑ d ∈ Icc 1 m, (1 / 4 : ℝ) ^ d = 1 - (1 / 4 : ℝ) ^ m := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            have hm1 : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
              ext x; simp only [mem_Icc, mem_insert]; omega
            rw [hm1, sum_insert (by simp), mul_add, ihm, pow_succ]
            ring
        have hpos : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (Fintype.card J) := by positivity
        linarith [hexact (Fintype.card J)]

/-- **Lemma 4.4**: let `X × Y` be a `ρ`-structured rectangle with `n ≥ 2` and `m ≥ n^60`. Then
there exists a single row `x ∈ X` such that `{x} × Y` is `ρ`-like (i.e., `G({x} × Y) = C_ρ⁻¹(1)`).
-/
theorem lemma_4_4 {n m : ℕ} (hn : 2 ≤ n) (hm : n ^ 60 ≤ m)
    {ρ : PartialAssign n} {X : Finset (Fin n → Fin m)}
    {Y : Finset (Fin n → Fin m → Bool)} (hS : IsRhoStructured ρ X Y) :
    ∃ x ∈ X, IsRhoLike ρ ({x} ×ˢ (Y : Set (Fin n → Fin m → Bool))) := by
  classical
  have hX_pos : (0 : ℝ) < X.card := by exact_mod_cast hS.row_nonempty.card_pos
  let badFor (I : Finset (Fin n)) : Finset (Fin n → Fin m) :=
    X.filter fun x ↦ ((n : ℝ) ^ (3 * I.card))⁻¹ < |(Y.card : ℝ)⁻¹ * ∑ y ∈ Y, chi ℝ I (ind x y)|
  have hmarkov : ∀ I ⊆ ρ.free, I.Nonempty →
      ((badFor I).card : ℝ) / (X.card : ℝ) ≤ ((n : ℝ) ^ (2 * I.card))⁻¹ := by
    intro I hIF hI
    have hc := claim_9_1 hn hm hS hIF hI
    have hlt : ((n : ℝ) ^ (3 * I.card))⁻¹ * ((badFor I).card : ℝ) ≤
        ∑ x ∈ X, |(Y.card : ℝ)⁻¹ * ∑ y ∈ Y, chi ℝ I (ind x y)| := by
      calc ((n : ℝ) ^ (3 * I.card))⁻¹ * ((badFor I).card : ℝ)
          = ∑ _x ∈ badFor I, ((n : ℝ) ^ (3 * I.card))⁻¹ := by
            rw [sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ badFor I, |(Y.card : ℝ)⁻¹ * ∑ y ∈ Y, chi ℝ I (ind x y)| :=
            sum_le_sum fun x hx ↦ (mem_filter.1 hx).2.le
        _ ≤ ∑ x ∈ X, |(Y.card : ℝ)⁻¹ * ∑ y ∈ Y, chi ℝ I (ind x y)| :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
    have hmul : ((n : ℝ) ^ (3 * I.card))⁻¹ * (((badFor I).card : ℝ) / (X.card : ℝ)) ≤
        ((n : ℝ) ^ (5 * I.card))⁻¹ := by
      have : ((n : ℝ) ^ (3 * I.card))⁻¹ * (((badFor I).card : ℝ) / (X.card : ℝ)) =
          (X.card : ℝ)⁻¹ * (((n : ℝ) ^ (3 * I.card))⁻¹ * ((badFor I).card : ℝ)) := by ring
      rw [this]
      exact (mul_le_mul_of_nonneg_left hlt (by positivity)).trans hc
    have hpow : ((n : ℝ) ^ (5 * I.card))⁻¹ =
        ((n : ℝ) ^ (3 * I.card))⁻¹ * ((n : ℝ) ^ (2 * I.card))⁻¹ := by
      rw [← mul_inv, ← pow_add]; congr 2; omega
    rw [hpow] at hmul
    exact le_of_mul_le_mul_left hmul (by positivity)
  let nonemptySubsets : Finset (Finset (Fin n)) := ρ.free.powerset.filter Finset.Nonempty
  let Xbad : Finset (Fin n → Fin m) := nonemptySubsets.biUnion badFor
  have hbad_lt : (Xbad.card : ℝ) < (X.card : ℝ) := by
    have h1 : (Xbad.card : ℝ) / (X.card : ℝ) ≤
        ∑ I ∈ nonemptySubsets, ((n : ℝ) ^ (2 * I.card))⁻¹ := by
      calc (Xbad.card : ℝ) / (X.card : ℝ)
          ≤ (∑ I ∈ nonemptySubsets, ((badFor I).card : ℝ)) / (X.card : ℝ) := by
            gcongr; exact_mod_cast card_biUnion_le
        _ = ∑ I ∈ nonemptySubsets, ((badFor I).card : ℝ) / (X.card : ℝ) := sum_div _ _ _
        _ ≤ ∑ I ∈ nonemptySubsets, ((n : ℝ) ^ (2 * I.card))⁻¹ :=
            sum_le_sum fun I hI ↦
              hmarkov I (mem_powerset.1 (mem_filter.1 hI).1) (mem_filter.1 hI).2
    have h2 : ∑ I ∈ nonemptySubsets, ((n : ℝ) ^ (2 * I.card))⁻¹ < 1 := by
      have hfib : ∑ I ∈ nonemptySubsets, ((n : ℝ) ^ (2 * I.card))⁻¹ =
          ∑ d ∈ Icc 1 ρ.free.card,
            (Nat.choose ρ.free.card d : ℝ) * ((n : ℝ) ^ (2 * d))⁻¹ := by
        rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := Icc 1 ρ.free.card)
          (fun I hI ↦ mem_Icc.2 ⟨(mem_filter.1 hI).2.card_pos,
            card_le_card (mem_powerset.1 (mem_filter.1 hI).1)⟩)]
        refine sum_congr rfl fun d hd ↦ ?_
        have hd1 : 1 ≤ d := (mem_Icc.1 hd).1
        have hfilt : nonemptySubsets.filter (fun I ↦ #I = d) = powersetCard d ρ.free := by
          ext I
          simp only [nonemptySubsets, mem_filter, mem_powerset, mem_powersetCard]
          exact ⟨fun ⟨⟨hsub, _⟩, hcard⟩ ↦ ⟨hsub, hcard⟩,
            fun ⟨hsub, hcard⟩ ↦ ⟨⟨hsub, card_pos.1 (by omega)⟩, hcard⟩⟩
        rw [hfilt, sum_congr rfl (fun I hI ↦ by rw [(mem_powersetCard.1 hI).2]), sum_const,
          card_powersetCard, nsmul_eq_mul]
      rw [hfib]
      have hJle : ρ.free.card ≤ n := by simpa using card_le_univ ρ.free
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hterm : ∀ d ∈ Icc 1 ρ.free.card,
          (Nat.choose ρ.free.card d : ℝ) * ((n : ℝ) ^ (2 * d))⁻¹ ≤ ((n : ℝ) ^ d)⁻¹ := by
        intro d _
        have hch : (Nat.choose ρ.free.card d : ℝ) ≤ (n : ℝ) ^ d := by
          calc (Nat.choose ρ.free.card d : ℝ)
              ≤ (ρ.free.card : ℝ) ^ d / (d.factorial : ℝ) :=
                Nat.choose_le_pow_div d ρ.free.card
            _ ≤ (ρ.free.card : ℝ) ^ d :=
                div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos d)
            _ ≤ (n : ℝ) ^ d := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hJle) d
        calc (Nat.choose ρ.free.card d : ℝ) * ((n : ℝ) ^ (2 * d))⁻¹
            ≤ (n : ℝ) ^ d * ((n : ℝ) ^ (2 * d))⁻¹ :=
              mul_le_mul_of_nonneg_right hch (by positivity)
          _ = ((n : ℝ) ^ d)⁻¹ := by
              rw [show (n : ℝ) ^ (2 * d) = (n : ℝ) ^ d * (n : ℝ) ^ d by
                rw [← pow_add]; congr 1; omega]
              field_simp
      calc ∑ d ∈ Icc 1 ρ.free.card, (Nat.choose ρ.free.card d : ℝ) * ((n : ℝ) ^ (2 * d))⁻¹
          ≤ ∑ d ∈ Icc 1 ρ.free.card, ((n : ℝ) ^ d)⁻¹ := sum_le_sum hterm
        _ ≤ ∑ d ∈ Icc 1 ρ.free.card, (1 / 2 : ℝ) ^ d := by
            refine sum_le_sum fun d _ ↦ ?_
            rw [show (1 / 2 : ℝ) ^ d = ((2 : ℝ) ^ d)⁻¹ by simp [one_div, inv_pow]]
            exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hn2 d)
        _ < 1 := by
            have hexact : ∀ k : ℕ, ∑ d ∈ Icc 1 k, (1 / 2 : ℝ) ^ d = 1 - (1 / 2 : ℝ) ^ k := by
              intro k
              induction k with
              | zero => simp
              | succ k ih =>
                have hk1 : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
                  ext x; simp only [mem_Icc, mem_insert]; omega
                rw [hk1, sum_insert (by simp), ih, pow_succ]
                ring
            rw [hexact]
            have : (0 : ℝ) < (1 / 2 : ℝ) ^ ρ.free.card := by positivity
            linarith
    have hlt1 : (Xbad.card : ℝ) / (X.card : ℝ) < 1 := h1.trans_lt h2
    rwa [div_lt_one hX_pos] at hlt1
  have hgood_ne : (X \ Xbad).Nonempty := by
    have hsub : Xbad ⊆ X := biUnion_subset.2 fun _ _ ↦ filter_subset _ _
    have hcard : Xbad.card < X.card := by exact_mod_cast hbad_lt
    exact Finset.nonempty_of_ne_empty (fun h ↦ by
      have := card_sdiff_of_subset hsub
      rw [h, card_empty] at this
      omega)
  obtain ⟨x, hx⟩ := hgood_ne
  obtain ⟨hxX, hxNotBad⟩ := mem_sdiff.1 hx
  refine ⟨x, hxX, Set.Subset.antisymm ?_ ?_⟩
  · rintro z ⟨⟨x', y⟩, ⟨hx', hy⟩, rfl⟩
    dsimp only at hx'
    rw [Set.mem_singleton_iff] at hx'
    rw [hx']
    exact hS.consistent x hxX y hy
  · intro z hz
    let p : PMF (ρ.free → Bool) :=
      (PMF.uniformOfFinset Y hS.col_nonempty).map fun y (i : ρ.free) ↦ ind x y i.1
    have hp_bias : ∀ S : Finset ρ.free, S.Nonempty →
        |bias p S| ≤ ((n : ℝ) ^ (3 * S.card))⁻¹ := by
      intro S hSne
      let I : Finset (Fin n) := S.map (Function.Embedding.subtype (· ∈ ρ.free))
      have hIcard : I.card = S.card := card_map _
      have hIF : I ⊆ ρ.free := fun i hi ↦ by
        obtain ⟨j, _, rfl⟩ := mem_map.1 hi
        exact j.2
      have hIne : I.Nonempty := hSne.map (f := Function.Embedding.subtype (· ∈ ρ.free))
      have hI_mem : I ∈ nonemptySubsets := mem_filter.2 ⟨mem_powerset.2 hIF, hIne⟩
      have hnot : x ∉ badFor I := fun h ↦ hxNotBad (mem_biUnion.2 ⟨I, hI_mem, h⟩)
      simp only [badFor, mem_filter, hxX, true_and, not_lt] at hnot
      have hbias_eq : bias p S = (Y.card : ℝ)⁻¹ * ∑ y ∈ Y, chi ℝ I (ind x y) := by
        simp only [p, bias_map]
        have hsum : ∑ y : Fin n → Fin m → Bool,
            ((PMF.uniformOfFinset Y hS.col_nonempty) y).toReal *
              chi ℝ S (fun i : ρ.free ↦ ind x y i.1) =
            ∑ y ∈ Y, (Y.card : ℝ)⁻¹ * chi ℝ I (ind x y) := by
          rw [← sum_subset (subset_univ Y)]
          · refine sum_congr rfl fun y hy ↦ ?_
            rw [PMF.uniformOfFinset_apply, ite_eq_left hy, ENNReal.toReal_inv,
              ENNReal.toReal_natCast]
            congr 1
            simp only [I, chi, prod_map, Function.Embedding.coe_subtype]
          · intro y _ hy
            rw [PMF.uniformOfFinset_apply, ite_eq_right hy, ENNReal.toReal_zero, zero_mul]
        rw [hsum, ← mul_sum]
      rwa [hbias_eq, ← hIcard]
    have hsupp := claim_9_2 hn p hp_bias (fun i : ρ.free ↦ z i.1)
    rw [PMF.mem_support_map_iff] at hsupp
    obtain ⟨y, hy_supp, hy_eq⟩ := hsupp
    have hyY : y ∈ Y := (PMF.mem_support_uniformOfFinset_iff hS.col_nonempty y).1 hy_supp
    refine ⟨(x, y), ⟨Set.mem_singleton x, hyY⟩, ?_⟩
    funext i
    by_cases hi : i ∈ ρ.free
    · exact congrFun hy_eq ⟨i, hi⟩
    · have hfix : i ∈ ρ.fix := by
        rw [← PartialAssign.compl_fix, mem_compl, not_not] at hi
        exact hi
      cases hρi : ρ i with
      | none => simp [hρi] at hfix
      | some b =>
        have h1 := hS.consistent x hxX y hyY i b hρi
        have h2 := hz i b hρi
        exact h1.trans h2.symm

/-- **Lemma 4.3** (`[17, 22]`): for `n ≥ 2` and `m ≥ n^60`, every `ρ`-structured rectangle `X × Y`
is `ρ`-like (`G(X × Y) = C_ρ⁻¹(1)`). -/
theorem lemma_4_3 {n m : ℕ} (hn : 2 ≤ n) (hm : n ^ 60 ≤ m)
    {ρ : PartialAssign n} {X : Finset (Fin n → Fin m)}
    {Y : Finset (Fin n → Fin m → Bool)} (hS : IsRhoStructured ρ X Y) :
    IsRhoLike ρ ((X : Set (Fin n → Fin m)) ×ˢ (Y : Set (Fin n → Fin m → Bool))) := by
  obtain ⟨x, hxX, hrow⟩ := lemma_4_4 hn hm hS
  refine Set.Subset.antisymm ?_ ?_
  · rintro z ⟨⟨x', y⟩, ⟨hx', hy⟩, rfl⟩
    exact hS.consistent x' hx' y hy
  · intro z hz
    rw [← hrow] at hz
    obtain ⟨⟨x', y⟩, ⟨hx', hy⟩, rfl⟩ := hz
    dsimp only at hx'
    rw [Set.mem_singleton_iff] at hx'
    rw [hx']
    exact ⟨(x, y), ⟨hxX, hy⟩, rfl⟩

end Papers.toc_v016a013
