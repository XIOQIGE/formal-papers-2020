module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Griffiths, Christoph Koch, Matheus
   Secco, "Deviation probabilities for arithmetic progressions and irregular discrete
   structures", arXiv:2012.09280, https://arxiv.org/abs/2012.09280, DOI:
   https://doi.org/10.1214/23-ejp1012. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.SetBernoulli.WeightedJanson
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2012_09280.ExposureDefs

import PaperLib.Probability.Combinatorics.SchwartzJanson
import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Probability.UniformSampling

/-!
# Large Deviations for Hypergraph Induced Counts and Link Shadows

Section 3 of Griffiths–Koch–Secco (`arXiv:2012.09280`):

1. **Moment bound in the Bernoulli model (`lem:moment`)**: `moment_bound_setBernoulli`, proving
   upper bounds on $\mathbb{E}[N^{\mathcal{H}}(B_p)^\ell]$ for $1 \le \ell \le c t^{k/r} N$ via
   induction on conditional subset-weight estimates (`eq:begin`).
2. **Large deviations in the uniform subset model (`prop:known`)**:
   `large_deviation_uniformSubset`, combining binomial conditioning, the weighted
   Janson–Riordan–Warnke lower-tail inequality (`eq:mustl`), and Markov's inequality on
   `lem:moment` (`eq:mustu`).
3. **Link-shadow large deviations (`cor:link`)**: `link_shadow_large_deviation`, bounding the
   union event over $1 \le i \le m$, $1 \le j \le k - 1$, and $x \in V \setminus B_{i-1}$ for
   $((H(x))_j)$.

## Main declarations

- `Papers.«arxiv-2012.09280».moment_bound_setBernoulli`
- `Papers.«arxiv-2012.09280».large_deviation_uniformSubset`
- `Papers.«arxiv-2012.09280».link_shadow_large_deviation`

## Source correspondence

`irreg.tex`, Section 3 (`\label{sec:known}`):
- `\label{lem:moment}`: `moment_bound_setBernoulli`.
- `\label{prop:known}`: `large_deviation_uniformSubset`.
- `\label{cor:link}`: `link_shadow_large_deviation`.
-/

public section

namespace Papers.arxiv_2012_09280

open MeasureTheory ProbabilityTheory TauCeti
open scoped ENNReal Finset NNReal

/-! ### 1. Auxiliary Scaling, Measurability, Binomial, and Falling-Factorial Lemmas -/

namespace WeightedUniformHypergraph

section ScaleAPI

variable {k : ℕ} {V : Type*} [Finite V] (H : WeightedUniformHypergraph k V)

@[simp, grind =] theorem scale_edgeWeightSum (c : ℝ) (hc : 0 ≤ c) :
    (H.scale c hc).edgeWeightSum = c * H.edgeWeightSum := by
  let _ := Fintype.ofFinite V
  rw [edgeWeightSum_def, edgeWeightSum_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ ↦ scale_weight H c hc e

@[simp, grind =] theorem scale_inducedCount (c : ℝ) (hc : 0 ≤ c) (S : Set V) :
    (H.scale c hc).inducedCount S = c * H.inducedCount S := by
  let _ := Fintype.ofFinite V
  rw [inducedCount_def, inducedCount_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ ↦ by by_cases he : (e : Set V) ⊆ S <;> simp [he]

@[simp, grind =] theorem scale_uniformMean (c : ℝ) (hc : 0 ≤ c) (m : ℕ) :
    (H.scale c hc).uniformMean m = c * H.uniformMean m := by
  rw [uniformMean_def, uniformMean_def]
  simp_rw [scale_inducedCount H c hc]; exact integral_const_mul c H.inducedCount

@[simp, grind =] theorem scale_uniformDev (c : ℝ) (hc : 0 ≤ c) (m : ℕ) (S : Set V) :
    (H.scale c hc).uniformDev m S = c * H.uniformDev m S := by
  rw [uniformDev_def, uniformDev_def, scale_inducedCount, scale_uniformMean]; ring

end ScaleAPI

end WeightedUniformHypergraph

private lemma measurableSingletonClass_set {V : Type*} [Finite V] :
    MeasurableSingletonClass (Set V) := by
  classical
  let _ := Fintype.ofFinite V; refine ⟨fun S ↦ ?_⟩
  let T : Finset V := Finset.univ.filter (· ∈ S)
  have hTS : (T : Set V) = S := by ext v; simp [T]
  have heq : ({S} : Set (Set V)) = {A : Set V | (T : Set V) ⊆ A} ∩
      {A : Set V | Disjoint ((Tᶜ : Finset V) : Set V) A} := by
    rw [← hTS]; ext A
    simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.subset_def,
      Set.disjoint_left, Finset.mem_coe, Finset.mem_compl]
    exact ⟨fun h ↦ h ▸ ⟨fun _ hx ↦ hx, fun _ hx hT ↦ hx hT⟩,
      fun ⟨h1, h2⟩ ↦ Set.ext fun v ↦ ⟨fun hv ↦ by_contra fun hvT ↦ h2 hvT hv, fun hv ↦ h1 v hv⟩⟩
  exact heq ▸ (measurableSet_subset_finset T).inter (measurableSet_disjoint_finset Tᶜ)

private lemma measurableSet_of_finite_set {V : Type*} [Finite V] (E : Set (Set V)) :
    MeasurableSet E :=
  let _ : MeasurableSingletonClass (Set V) := measurableSingletonClass_set
  E.toFinite.measurableSet

private lemma measurable_inducedCount {k : ℕ} {V : Type*} [Finite V]
    (H : WeightedUniformHypergraph k V) : Measurable H.inducedCount := by
  let _ := Fintype.ofFinite V
  rw [show H.inducedCount = fun S ↦ ∑ e : Finset V,
      ({T : Set V | (e : Set V) ⊆ T}).indicator (fun _ ↦ H.weight e) S from
    funext H.inducedCount_def]
  exact Finset.measurable_sum Finset.univ fun e _ ↦
    measurable_const.indicator (measurableSet_subset_finset e)

private lemma inducedCount_nonneg {k : ℕ} {V : Type*} [Finite V]
    (H : WeightedUniformHypergraph k V) (S : Set V) : 0 ≤ H.inducedCount S := by
  let _ := Fintype.ofFinite V; rw [H.inducedCount_def]
  exact Finset.sum_nonneg fun e _ ↦ by
    by_cases he : (e : Set V) ⊆ S <;> simp [he, H.weight_nonneg e]

private lemma inducedCount_le_edgeWeightSum {k : ℕ} {V : Type*} [Finite V]
    (H : WeightedUniformHypergraph k V) (S : Set V) : H.inducedCount S ≤ H.edgeWeightSum := by
  let _ := Fintype.ofFinite V; rw [H.inducedCount_def, H.edgeWeightSum_def]
  exact Finset.sum_le_sum fun e _ ↦ by
    by_cases he : (e : Set V) ⊆ S <;> simp [he, H.weight_nonneg e]

private lemma bernoulli_prod_one_sub {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha0 := hf0 a (Finset.mem_insert_self a s)
    have ha1 := sub_nonneg.mpr (hf1 a (Finset.mem_insert_self a s))
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hf1 i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    nlinarith [mul_le_mul_of_nonneg_left hih ha1, mul_nonneg ha0 hs0]

private lemma one_div_add_one_le_binomial_real_singleton {N i : ℕ} (hN : 1 ≤ N) (hi : i ≤ N) :
    (1 : ℝ) / ((N : ℝ) + 1) ≤ (binomial N ⟨(i : ℝ) / N,
      div_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg N),
      div_le_one_of_le₀ (Nat.cast_le.mpr hi) (Nat.cast_nonneg N)⟩).real {i} := by
  set p : unitInterval := ⟨(i : ℝ) / N, div_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg N),
    div_le_one_of_le₀ (Nat.cast_le.mpr hi) (Nat.cast_nonneg N)⟩
  let b : ℕ → ℝ := fun j ↦ (binomial N p).real {j}
  have hb_nn : ∀ j, 0 ≤ b j := fun _ ↦ measureReal_nonneg
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hb_f : ∀ j, b j = (N.choose j : ℝ) * (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (N - j) :=
    fun j ↦ binomial_real_singleton N j p
  change (1 : ℝ) / ((N : ℝ) + 1) ≤ b i
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [hb_f]; simp only [p, Nat.cast_zero, zero_div, one_div, Nat.choose_zero_right, Nat.cast_one,
      pow_zero, mul_one, sub_zero, tsub_zero, one_pow]
    exact inv_le_one_of_one_le₀ (by linarith)
  · rcases eq_or_lt_of_le hi with hEq | hiN
    · subst hEq; rw [hb_f, Nat.choose_self, Nat.sub_self]
      rw [show (p : ℝ) = 1 from div_self hN_pos.ne']
      simp only [one_div, Nat.cast_one, one_pow, sub_self, pow_zero, mul_one]
      exact inv_le_one_of_one_le₀ (by linarith)
    · have hq_pos : 0 < 1 - (p : ℝ) := by
        have hlt : (p : ℝ) < 1 := (div_lt_one hN_pos).mpr (Nat.cast_lt.mpr hiN)
        linarith
      have hq_eq : 1 - (p : ℝ) = ((N : ℝ) - i) / N := by
        rw [show (p : ℝ) = (i : ℝ) / N from rfl]; field_simp [hN_pos.ne']
      have hstep : ∀ j < N,
          ((j + 1 : ℝ) * (1 - (p : ℝ))) * b (j + 1) = ((N - j : ℝ) * (p : ℝ)) * b j := by
        intro j hjN; rw [hb_f (j + 1), hb_f j]
        have hch : (N.choose (j + 1) : ℝ) * (j + 1) = (N.choose j : ℝ) * (N - j) := by
          have h : ((N.choose (j + 1) * (j + 1) : ℕ) : ℝ) =
              ((N.choose j * (N - j) : ℕ) : ℝ) := by
            exact_mod_cast Nat.choose_succ_right_eq N j
          simpa [Nat.cast_sub hjN.le] using h
        rw [show N - j = (N - (j + 1)) + 1 by omega, pow_succ (1 - (p : ℝ)), pow_succ (p : ℝ)]
        linear_combination (p : ℝ) ^ j * (p : ℝ) *
          ((1 - (p : ℝ)) ^ (N - (j + 1)) * (1 - (p : ℝ))) * hch
      have hadj_inc : ∀ j < i, b j ≤ b (j + 1) := fun j hj ↦ by
        have h1 : ((j : ℝ) + 1) * ((N : ℝ) - i) ≤ ((N : ℝ) - j) * i := by
          have hjR : (j : ℝ) + 1 ≤ i := by exact_mod_cast hj
          have hiR : (i : ℝ) ≤ N := Nat.cast_le.mpr hi
          nlinarith
        have hcoef : ((j : ℝ) + 1) * (1 - (p : ℝ)) ≤ (N - (j : ℝ)) * (p : ℝ) := by
          rw [hq_eq, show (p : ℝ) = (i : ℝ) / N from rfl, ← mul_div_assoc, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right h1 hN_pos.le
        have hprod := mul_le_mul_of_nonneg_right hcoef (hb_nn j)
        rw [← hstep j (hj.trans hiN)] at hprod
        exact le_of_mul_le_mul_left hprod (by positivity)
      have hadj_dec : ∀ j, i ≤ j → j < N → b (j + 1) ≤ b j := fun j hij hjN ↦ by
        have h1 : ((N : ℝ) - j) * i ≤ ((j : ℝ) + 1) * ((N : ℝ) - i) := by
          have hijR : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
          have hiR : (i : ℝ) ≤ N := Nat.cast_le.mpr hi
          nlinarith
        have hcoef : (N - (j : ℝ)) * (p : ℝ) ≤ ((j : ℝ) + 1) * (1 - (p : ℝ)) := by
          rw [hq_eq, show (p : ℝ) = (i : ℝ) / N from rfl, ← mul_div_assoc, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right h1 hN_pos.le
        have hprod := mul_le_mul_of_nonneg_right hcoef (hb_nn j)
        rw [← hstep j hjN] at hprod
        exact le_of_mul_le_mul_left hprod (by positivity)
      have hinc_d : ∀ d j, j + d ≤ i → b j ≤ b (j + d) := fun d ↦ by
        induction d with
        | zero => intro j _; simp
        | succ d ih =>
          intro j hjd; refine (ih j (by omega)).trans ?_
          rw [← add_assoc]; exact hadj_inc (j + d) (by omega)
      have hdec_d : ∀ d j, i ≤ j → j + d ≤ N → b (j + d) ≤ b j := fun d ↦ by
        induction d with
        | zero => intro j _ _; simp
        | succ d ih =>
          intro j hij hjd; refine le_trans ?_ (ih j hij (by omega))
          rw [← add_assoc]; exact hadj_dec (j + d) (by omega) (by omega)
      have hle_bi : ∀ j ∈ Finset.range (N + 1), b j ≤ b i := fun j hj ↦ by
        rcases le_total j i with h | h
        · simpa [Nat.add_sub_cancel' h] using hinc_d (i - j) j (by omega)
        · simpa [Nat.add_sub_cancel' h] using
            hdec_d (j - i) i le_rfl (by have := Finset.mem_range.mp hj; omega)
      have hsum_one : ∑ j ∈ Finset.range (N + 1), b j = 1 := by
        have hadd := add_pow (p : ℝ) (1 - (p : ℝ)) N
        rw [add_sub_cancel, one_pow] at hadd
        rw [hadd]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hb_f]; ring
      have hle_sum : (1 : ℝ) ≤ ((N : ℝ) + 1) * b i := by
        calc (1 : ℝ) = ∑ j ∈ Finset.range (N + 1), b j := hsum_one.symm
          _ ≤ ∑ _j ∈ Finset.range (N + 1), b i := Finset.sum_le_sum hle_bi
          _ = ((N : ℝ) + 1) * b i := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      exact (div_le_iff₀' (by linarith)).mpr hle_sum

/-! ### 2. Moment Bound in the Bernoulli Model (`lem:moment`) -/

section MomentBound

private lemma subset_weight_sum_le {k r : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k) {C : ℝ}
    {V : Type*} [Fintype V] [DecidableEq V] (H : WeightedUniformHypergraph k V)
    (hmax : H.maxSetDegree r ≤ C) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (p : unitInterval)
    (hp : (p : ℝ) ≤ t) {ℓ : ℕ} {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hℓ2 : (ℓ : ℝ) ≤ c * t ^ ((k : ℝ) / r) * Fintype.card V) {U : Finset V} (hU : #U ≤ k * ℓ) :
    ∑ e : Finset V, H.weight e * (p : ℝ) ^ #(e \ U) ≤
      (p : ℝ) ^ k * H.edgeWeightSum +
        C * (k : ℝ) ^ (k + 1) * c * t ^ k * (Fintype.card V : ℝ) ^ r := by
  set N : ℝ := (Fintype.card V : ℝ)
  have hC : 0 ≤ C := (H.maxSetDegree_nonneg r).trans hmax
  have hp0 : 0 ≤ (p : ℝ) := p.2.1; have hk1 : 1 ≤ k := hr.trans hrk
  have hℓN : (ℓ : ℝ) ≤ c * t * N := by
    have hexp : (1 : ℝ) ≤ (k : ℝ) / r :=
      (le_div_iff₀ (Nat.cast_pos.mpr hr)).mpr (by simpa using (Nat.cast_le.mpr hrk : (r : ℝ) ≤ k))
    have htr : t ^ ((k : ℝ) / r) ≤ t := by
      simpa using Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hexp
    exact hℓ2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left htr hc0.le) (Nat.cast_nonneg _))
  have hsplit : ∀ e : Finset V, H.weight e * (p : ℝ) ^ #(e \ U) =
      (if #(e ∩ U) = 0 then H.weight e * (p : ℝ) ^ #(e \ U) else 0) +
      (∑ j ∈ Finset.Icc 1 (r - 1),
        if #(e ∩ U) = j then H.weight e * (p : ℝ) ^ #(e \ U) else 0) +
      (if r ≤ #(e ∩ U) then H.weight e * (p : ℝ) ^ #(e \ U) else 0) := fun e ↦ by
    by_cases h0 : #(e ∩ U) = 0
    · rw [ite_eq_left h0, ite_eq_right fun h ↦ absurd h (by omega), Finset.sum_eq_zero fun j hj ↦
        ite_eq_right fun h ↦ by have := (Finset.mem_Icc.mp hj).1; omega, add_zero, add_zero]
    · by_cases hr_le : r ≤ #(e ∩ U)
      · rw [ite_eq_right fun h ↦ h0 h, ite_eq_left hr_le, Finset.sum_eq_zero fun j hj ↦
          ite_eq_right fun h ↦ by have := (Finset.mem_Icc.mp hj).2; omega, zero_add, zero_add]
      · rw [ite_eq_right fun h ↦ h0 h, ite_eq_right fun h ↦ hr_le h, zero_add, add_zero,
          Finset.sum_eq_single #(e ∩ U)]
        · simp
        · exact fun j _ hj ↦ ite_eq_right fun h ↦ hj h.symm
        · exact fun hm ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hm
  have hsum_split : ∑ e : Finset V, H.weight e * (p : ℝ) ^ #(e \ U) =
      (∑ e : Finset V, if #(e ∩ U) = 0 then H.weight e * (p : ℝ) ^ #(e \ U) else 0) +
      (∑ e : Finset V, ∑ j ∈ Finset.Icc 1 (r - 1),
        if #(e ∩ U) = j then H.weight e * (p : ℝ) ^ #(e \ U) else 0) +
      (∑ e : Finset V, if r ≤ #(e ∩ U) then H.weight e * (p : ℝ) ^ #(e \ U) else 0) := by
    rw [Finset.sum_congr rfl fun e _ ↦ hsplit e]; simp only [Finset.sum_add_distrib]
  have hpart0 : ∑ e : Finset V, (if #(e ∩ U) = 0 then H.weight e * (p : ℝ) ^ #(e \ U) else 0) ≤
      (p : ℝ) ^ k * H.edgeWeightSum := by
    rw [H.edgeWeightSum_def, Finset.mul_sum]; refine Finset.sum_le_sum fun e _ ↦ ?_
    split_ifs with h0
    · rcases eq_or_lt_of_le (H.weight_nonneg e) with hw | hw
      · simp [← hw]
      · have hek := H.card_eq_of_weight_pos hw
        rw [show #(e \ U) = k by have := Finset.card_sdiff_add_card_inter e U; omega, mul_comm]
    · exact mul_nonneg (pow_nonneg hp0 k) (H.weight_nonneg e)
  have hpart_mid_j : ∀ j ∈ Finset.Icc 1 (r - 1),
      ∑ e : Finset V, (if #(e ∩ U) = j then H.weight e * (p : ℝ) ^ #(e \ U) else 0) ≤
        C * (k : ℝ) ^ r * c * t ^ k * N ^ r := fun j hj ↦ by
    obtain ⟨_, hjr'⟩ := Finset.mem_Icc.mp hj; have hjr : j ≤ r := by omega
    have hsum_step : ∑ e : Finset V,
        (if #(e ∩ U) = j then H.weight e * (p : ℝ) ^ #(e \ U) else 0) ≤
        t ^ (k - j) * ∑ J ∈ U.powersetCard j, H.setDegree J := by
      calc ∑ e : Finset V, (if #(e ∩ U) = j then H.weight e * (p : ℝ) ^ #(e \ U) else 0)
          ≤ ∑ e : Finset V, t ^ (k - j) *
              ∑ J ∈ U.powersetCard j, (if J ⊆ e then H.weight e else 0) := by
            refine Finset.sum_le_sum fun e _ ↦ ?_
            split_ifs with hej
            · rcases eq_or_lt_of_le (H.weight_nonneg e) with hw | hw
              · simp [← hw]
              · have hek := H.card_eq_of_weight_pos hw
                have hsdiff : #(e \ U) = k - j := by
                  have := Finset.card_sdiff_add_card_inter e U; omega
                have hJ_le : H.weight e ≤
                    ∑ J ∈ U.powersetCard j, (if J ⊆ e then H.weight e else 0) := by
                  simpa [Finset.inter_subset_left] using
                    Finset.single_le_sum (f := fun J : Finset V ↦ if J ⊆ e then H.weight e else 0)
                      (fun J _ ↦ by split_ifs <;> [exact H.weight_nonneg e; exact le_rfl])
                      (Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hej⟩)
                exact (mul_le_mul_of_nonneg_left (hsdiff ▸ pow_le_pow_left₀ hp0 hp (k - j))
                  hw.le).trans_eq (mul_comm _ _) |>.trans
                  (mul_le_mul_of_nonneg_left hJ_le (pow_nonneg ht0.le _))
            · exact mul_nonneg (pow_nonneg ht0.le _) (Finset.sum_nonneg fun J _ ↦ by
                split_ifs <;> [exact H.weight_nonneg e; exact le_rfl])
        _ = t ^ (k - j) * ∑ J ∈ U.powersetCard j, H.setDegree J := by
            rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
            exact Finset.sum_congr rfl fun J _ ↦ (H.setDegree_eq_sum_ite J).symm
    have hdeg_le : ∀ J ∈ U.powersetCard j, H.setDegree J ≤ C * N ^ (r - j) := fun J hJ ↦ by
      have h1 := (H.setDegree_le_pow_mul_maxSetDegree hjr hrk
        (Finset.mem_powersetCard.mp hJ).2).trans
        (mul_le_mul_of_nonneg_left hmax (pow_nonneg (Nat.cast_nonneg _) _))
      linarith [mul_comm (N ^ (r - j)) C]
    have hcard_U : (#(U.powersetCard j) : ℝ) ≤ (k : ℝ) ^ j * (ℓ : ℝ) ^ j := by
      rw [Finset.card_powersetCard, ← mul_pow, ← Nat.cast_mul]
      exact_mod_cast (Nat.choose_le_pow (#U) j).trans (Nat.pow_le_pow_left hU j)
    have hpow_ell : (ℓ : ℝ) ^ j * N ^ (r - j) * t ^ (k - j) ≤ c * t ^ k * N ^ r := by
      have h1 : (ℓ : ℝ) ^ j ≤ (c * t * N) ^ j := pow_le_pow_left₀ (Nat.cast_nonneg _) hℓN j
      have hc_j : c ^ j ≤ c := by simpa using pow_le_pow_of_le_one hc0.le hc1 (by omega : 1 ≤ j)
      calc (ℓ : ℝ) ^ j * N ^ (r - j) * t ^ (k - j)
          ≤ (c * t * N) ^ j * N ^ (r - j) * t ^ (k - j) := by gcongr
        _ = c ^ j * (t ^ j * t ^ (k - j)) * (N ^ j * N ^ (r - j)) := by ring
        _ = c ^ j * t ^ k * N ^ r := by rw [← pow_add t, ← pow_add N,
            Nat.add_sub_of_le (j.le_trans hjr hrk), Nat.add_sub_of_le hjr]
        _ ≤ c * t ^ k * N ^ r := by gcongr
    have hkj : (k : ℝ) ^ j ≤ (k : ℝ) ^ r := pow_le_pow_right₀ (by exact_mod_cast hk1) hjr
    calc ∑ e : Finset V, (if #(e ∩ U) = j then H.weight e * (p : ℝ) ^ #(e \ U) else 0)
        ≤ t ^ (k - j) * ∑ J ∈ U.powersetCard j, H.setDegree J := hsum_step
      _ ≤ t ^ (k - j) * (#(U.powersetCard j) : ℝ) * (C * N ^ (r - j)) := by
          have h1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hdeg_le)
            (pow_nonneg ht0.le (k - j))
          rw [Finset.sum_const, nsmul_eq_mul] at h1; linarith [h1]
      _ ≤ t ^ (k - j) * ((k : ℝ) ^ j * (ℓ : ℝ) ^ j) * (C * N ^ (r - j)) := by gcongr
      _ = C * (k : ℝ) ^ j * ((ℓ : ℝ) ^ j * N ^ (r - j) * t ^ (k - j)) := by ring
      _ ≤ C * (k : ℝ) ^ r * (c * t ^ k * N ^ r) := by gcongr
      _ = C * (k : ℝ) ^ r * c * t ^ k * N ^ r := by ring
  have hpart_mid : ∑ e : Finset V, ∑ j ∈ Finset.Icc 1 (r - 1),
        (if #(e ∩ U) = j then H.weight e * (p : ℝ) ^ #(e \ U) else 0) ≤
      ((r - 1 : ℕ) : ℝ) * (C * (k : ℝ) ^ r * c * t ^ k * N ^ r) := by
    rw [Finset.sum_comm]; refine (Finset.sum_le_sum hpart_mid_j).trans_eq ?_
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show r - 1 + 1 - 1 = r - 1 by omega]
  have hpart_hi : ∑ e : Finset V, (if r ≤ #(e ∩ U) then H.weight e * (p : ℝ) ^ #(e \ U) else 0) ≤
      C * (k : ℝ) ^ r * c * t ^ k * N ^ r := by
    have hsum_step : ∑ e : Finset V,
        (if r ≤ #(e ∩ U) then H.weight e * (p : ℝ) ^ #(e \ U) else 0) ≤
        ∑ R ∈ U.powersetCard r, H.setDegree R := by
      calc ∑ e : Finset V, (if r ≤ #(e ∩ U) then H.weight e * (p : ℝ) ^ #(e \ U) else 0)
          ≤ ∑ e : Finset V, ∑ R ∈ U.powersetCard r, (if R ⊆ e then H.weight e else 0) := by
            refine Finset.sum_le_sum fun e _ ↦ ?_
            split_ifs with hre
            · rcases eq_or_lt_of_le (H.weight_nonneg e) with hw | hw
              · simp [← hw]
              · obtain ⟨R, hR_sub, hR_card⟩ := Finset.exists_subset_card_eq hre
                have hR_le : H.weight e ≤
                    ∑ R ∈ U.powersetCard r, (if R ⊆ e then H.weight e else 0) := by
                  simpa [hR_sub.trans Finset.inter_subset_left] using
                    Finset.single_le_sum (f := fun R : Finset V ↦ if R ⊆ e then H.weight e else 0)
                      (fun R _ ↦ by split_ifs <;> [exact H.weight_nonneg e; exact le_rfl])
                      (Finset.mem_powersetCard.mpr
                        ⟨hR_sub.trans Finset.inter_subset_right, hR_card⟩)
                exact (mul_le_of_le_one_right hw.le (pow_le_one₀ hp0 p.2.2)).trans hR_le
            · exact Finset.sum_nonneg fun R _ ↦ by
                split_ifs <;> [exact H.weight_nonneg e; exact le_rfl]
        _ = ∑ R ∈ U.powersetCard r, H.setDegree R := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun R _ ↦ (H.setDegree_eq_sum_ite R).symm
    have hcard_U : (#(U.powersetCard r) : ℝ) ≤ (k : ℝ) ^ r * (ℓ : ℝ) ^ r := by
      rw [Finset.card_powersetCard, ← mul_pow, ← Nat.cast_mul]
      exact_mod_cast (Nat.choose_le_pow (#U) r).trans (Nat.pow_le_pow_left hU r)
    have hpow_ell : (ℓ : ℝ) ^ r ≤ c * t ^ k * N ^ r := by
      have htr : (t ^ ((k : ℝ) / r)) ^ r = t ^ k := by
        rw [← Real.rpow_natCast (t ^ ((k : ℝ) / r)) r, ← Real.rpow_mul ht0.le,
          div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_natCast]
      have hcr : c ^ r ≤ c := by simpa using pow_le_pow_of_le_one hc0.le hc1 hr
      calc (ℓ : ℝ) ^ r ≤ (c * t ^ ((k : ℝ) / r) * N) ^ r :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hℓ2 r
        _ = c ^ r * (t ^ ((k : ℝ) / r)) ^ r * N ^ r := by ring
        _ = c ^ r * t ^ k * N ^ r := by rw [htr]
        _ ≤ c * t ^ k * N ^ r := by gcongr
    have hU_bd : (#(U.powersetCard r) : ℝ) ≤ (k : ℝ) ^ r * (c * t ^ k * N ^ r) :=
      hcard_U.trans (by gcongr)
    calc ∑ e : Finset V, (if r ≤ #(e ∩ U) then H.weight e * (p : ℝ) ^ #(e \ U) else 0)
        ≤ ∑ R ∈ U.powersetCard r, H.setDegree R := hsum_step
      _ ≤ ∑ _R ∈ U.powersetCard r, C := Finset.sum_le_sum fun R hR ↦
          (H.setDegree_le_maxSetDegree (Finset.mem_powersetCard.mp hR).2).trans hmax
      _ = (#(U.powersetCard r) : ℝ) * C := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((k : ℝ) ^ r * (c * t ^ k * N ^ r)) * C := by gcongr
      _ = C * (k : ℝ) ^ r * c * t ^ k * N ^ r := by ring
  have hcomb : ((r - 1 : ℕ) : ℝ) * (C * (k : ℝ) ^ r * c * t ^ k * N ^ r) +
      C * (k : ℝ) ^ r * c * t ^ k * N ^ r ≤ C * (k : ℝ) ^ (k + 1) * c * t ^ k * N ^ r := by
    have hadd_r : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by exact_mod_cast Nat.sub_add_cancel hr
    have hrk_pow : (r : ℝ) * (k : ℝ) ^ r ≤ (k : ℝ) ^ (k + 1) := by
      rw [pow_succ']
      exact mul_le_mul (Nat.cast_le.mpr hrk)
        (pow_le_pow_right₀ (by exact_mod_cast hk1) hrk) (by positivity) (by positivity)
    calc _ = C * ((r : ℝ) * (k : ℝ) ^ r) * c * t ^ k * N ^ r := by rw [← hadd_r]; ring
      _ ≤ C * (k : ℝ) ^ (k + 1) * c * t ^ k * N ^ r := by gcongr
  rw [hsum_split]; linarith

private lemma integral_indicator_inducedCount_pow_le {k : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] (H : WeightedUniformHypergraph k V) (p : unitInterval) {ℓ : ℕ} {M : ℝ}
    (hM : 0 ≤ M) (hstep : ∀ U : Finset V, #U ≤ k * ℓ →
      ∑ e : Finset V, H.weight e * (p : ℝ) ^ #(e \ U) ≤ M) :
    ∀ m : ℕ, ∀ U : Finset V, #U + k * m ≤ k * ℓ →
      ∫ S, ({T : Set V | (U : Set V) ⊆ T}).indicator (fun _ ↦ H.inducedCount S ^ m) S
          ∂setBer((Set.univ : Set V), p) ≤
        (p : ℝ) ^ #U * M ^ m := by
  intro m; induction m with
  | zero =>
    intro U _; simp only [pow_zero, mul_one]
    rw [show (fun _ : Set V ↦ (1 : ℝ)) = 1 from rfl,
      integral_indicator_one (measurableSet_subset_finset U),
      setBernoulli_real_subset_finset p (Set.subset_univ _)]
  | @succ m ih =>
    intro U hUm; have hU : #U ≤ k * ℓ := by omega
    have h_ind_eq : (fun S : Set V ↦
        ({T : Set V | (U : Set V) ⊆ T}).indicator (fun _ ↦ H.inducedCount S ^ (m + 1)) S) =
        fun S ↦ ∑ e : Finset V, H.weight e * Set.indicator
          {T : Set V | ((U ∪ e : Finset V) : Set V) ⊆ T} (fun _ ↦ H.inducedCount S ^ m) S := by
      ext S; by_cases hUS : (U : Set V) ⊆ S
      · rw [Set.indicator_of_mem (show S ∈ {T : Set V | (U : Set V) ⊆ T} from hUS),
          pow_succ', H.inducedCount_def, Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        by_cases heS : (e : Set V) ⊆ S <;> simp [Finset.coe_union, Set.union_subset_iff, hUS, heS]
      · rw [Set.indicator_of_notMem (show S ∉ {T : Set V | (U : Set V) ⊆ T} from hUS)]
        exact (Finset.sum_eq_zero fun e _ ↦ by
          simp [Finset.coe_union, Set.union_subset_iff, hUS]).symm
    have hint : ∀ e ∈ (Finset.univ : Finset (Finset V)), Integrable (fun S : Set V ↦ H.weight e *
        ({T : Set V | ((U ∪ e : Finset V) : Set V) ⊆ T}).indicator
          (fun _ ↦ H.inducedCount S ^ m) S) setBer((Set.univ : Set V), p) := fun _ _ ↦
      let _ : MeasurableSingletonClass (Set V) := measurableSingletonClass_set
      Integrable.of_finite
    rw [h_ind_eq, integral_finsetSum Finset.univ hint]
    have hterm : ∀ e ∈ (Finset.univ : Finset (Finset V)),
        ∫ S, H.weight e * ({T : Set V | ((U ∪ e : Finset V) : Set V) ⊆ T}).indicator
          (fun _ ↦ H.inducedCount S ^ m) S ∂setBer((Set.univ : Set V), p) ≤
          (p : ℝ) ^ #U * M ^ m * (H.weight e * (p : ℝ) ^ #(e \ U)) := fun e _ ↦ by
      rw [integral_const_mul]; rcases eq_or_lt_of_le (H.weight_nonneg e) with hw | hw
      · simp [← hw]
      · have hek := H.card_eq_of_weight_pos hw
        have hUe_card : #(U ∪ e) + k * m ≤ k * ℓ := by
          have := Finset.card_union_le U e; have := Nat.mul_add_one k m; omega
        have h_ih := ih (U ∪ e) hUe_card
        have hcard_eq : #(U ∪ e) = #U + #(e \ U) := by
          rw [← Finset.union_sdiff_self_eq_union,
            Finset.card_union_of_disjoint disjoint_sdiff_self_right]
        rw [hcard_eq, pow_add] at h_ih
        exact (mul_le_mul_of_nonneg_left h_ih hw.le).trans_eq (by ring)
    calc ∑ e : Finset V, ∫ S, H.weight e *
          ({T : Set V | ((U ∪ e : Finset V) : Set V) ⊆ T}).indicator
            (fun _ ↦ H.inducedCount S ^ m) S ∂setBer((Set.univ : Set V), p)
        ≤ ∑ e : Finset V, (p : ℝ) ^ #U * M ^ m * (H.weight e * (p : ℝ) ^ #(e \ U)) :=
          Finset.sum_le_sum hterm
      _ = (p : ℝ) ^ #U * M ^ m * ∑ e : Finset V, H.weight e * (p : ℝ) ^ #(e \ U) := by
          rw [← Finset.mul_sum]
      _ ≤ (p : ℝ) ^ #U * M ^ m * M := mul_le_mul_of_nonneg_left (hstep U hU)
          (mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg hM m))
      _ = (p : ℝ) ^ #U * M ^ (m + 1) := by rw [pow_succ]; ring

/-- **Moment bound in the Bernoulli model** (`lem:moment`, Section 3). -/
theorem moment_bound_setBernoulli {k r : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k) {C ε : ℝ}
    (hC : 0 < C) (hε : 0 < ε) :
    ∃ c > 0, ∀ {V : Type*} [Fintype V] (H : WeightedUniformHypergraph k V)
      (_hmax : H.maxSetDegree r ≤ C) {t : ℝ} (_ht0 : 0 < t) (_ht1 : t ≤ 1)
      (p : unitInterval) (_hp : (p : ℝ) ≤ t) {ℓ : ℕ} (_hℓ1 : 1 ≤ ℓ)
      (_hℓ2 : (ℓ : ℝ) ≤ c * t ^ ((k : ℝ) / r) * Fintype.card V),
      ∫ S, H.inducedCount S ^ ℓ ∂setBer((Set.univ : Set V), p) ≤
        max (((p : ℝ) ^ k * H.edgeWeightSum * (1 + ε / 2)) ^ ℓ)
          ((ε * t ^ k * (Fintype.card V : ℝ) ^ r / 2) ^ ℓ) := by
  have hk1 : 1 ≤ k := hr.trans hrk; set B : ℝ := C * (k : ℝ) ^ (k + 1)
  have hB : 0 < B := mul_pos hC (pow_pos (Nat.cast_pos.mpr hk1) _)
  set c : ℝ := min 1 (min (ε ^ 2 / (8 * B)) (ε / (4 * B)))
  have hc0 : 0 < c := lt_min one_pos (lt_min (div_pos (sq_pos_of_pos hε) (by positivity))
    (div_pos hε (by positivity)))
  refine ⟨c, hc0, fun {V} _ H hmax {t} ht0 ht1 p hp {ℓ} hℓ1 hℓ2 ↦ ?_⟩
  let _ := Classical.decEq V; set N : ℝ := (Fintype.card V : ℝ)
  set μ : ℝ := (p : ℝ) ^ k * H.edgeWeightSum
  set M : ℝ := max (μ * (1 + ε / 2)) (ε * t ^ k * N ^ r / 2)
  have hμ0 : 0 ≤ μ := mul_nonneg (pow_nonneg p.2.1 k) H.edgeWeightSum_nonneg
  have hM0 : 0 ≤ M := le_max_of_le_left (mul_nonneg hμ0 (by positivity))
  have hc1 : c ≤ 1 := min_le_left _ _
  have hc_q1 : c ≤ ε ^ 2 / (8 * B) := (min_le_right _ _).trans (min_le_left _ _)
  have hc_q2 : c ≤ ε / (4 * B) := (min_le_right _ _).trans (min_le_right _ _)
  have hstep : ∀ U : Finset V, #U ≤ k * ℓ →
      ∑ e : Finset V, H.weight e * (p : ℝ) ^ #(e \ U) ≤ M := fun U hU ↦ by
    have hbase := subset_weight_sum_le hr hrk H hmax ht0 ht1 p hp hc0 hc1 hℓ2 hU
    change ∑ e : Finset V, H.weight e * (p : ℝ) ^ #(e \ U) ≤ μ + B * c * t ^ k * N ^ r at hbase
    rcases le_total (ε * t ^ k * N ^ r / 4) μ with hbig | hsmall
    · have herr : B * c * t ^ k * N ^ r ≤ (ε / 2) * μ := by
        have h1 : B * c ≤ ε ^ 2 / 8 :=
          (mul_le_mul_of_nonneg_left hc_q1 hB.le).trans_eq (by field_simp [hB.ne'])
        have h2 : t ^ k * N ^ r ≤ 4 * μ / ε := (le_div_iff₀ hε).mpr (by linarith)
        exact ((mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq' (by ring)).trans_eq
          (by field_simp [hε.ne']; ring)
      exact (hbase.trans (by linarith)).trans (le_max_left _ _)
    · have herr : B * c * t ^ k * N ^ r ≤ ε * t ^ k * N ^ r / 4 := by
        have h1 : B * c ≤ ε / 4 :=
          (mul_le_mul_of_nonneg_left hc_q2 hB.le).trans_eq (by field_simp [hB.ne'])
        exact ((mul_le_mul_of_nonneg_right h1
          (by positivity : 0 ≤ t ^ k * N ^ r)).trans_eq' (by ring)).trans_eq (by ring)
      exact (hbase.trans (by linarith)).trans (le_max_right _ _)
  have hind := integral_indicator_inducedCount_pow_le H p hM0 hstep ℓ ∅ (by simp)
  have heq : (fun S : Set V ↦ ({T : Set V | ((∅ : Finset V) : Set V) ⊆ T}).indicator
      (fun _ ↦ H.inducedCount S ^ ℓ) S) = fun S ↦ H.inducedCount S ^ ℓ := by ext S; simp
  have hmax_pow : M ^ ℓ = max ((μ * (1 + ε / 2)) ^ ℓ) ((ε * t ^ k * N ^ r / 2) ^ ℓ) := by
    dsimp only [M]; rcases le_total (μ * (1 + ε / 2)) (ε * t ^ k * N ^ r / 2) with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (mul_nonneg hμ0 (by positivity)) h ℓ)]
    · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ (by positivity) h ℓ)]
  rw [heq, Finset.card_empty, pow_zero, one_mul, hmax_pow] at hind; exact hind

end MomentBound

/-! ### 3. Large Deviations in the Uniform Subset Model (`prop:known`) -/

section UniformSubsetLDP

private lemma inducedCount_empty_eq_zero {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Finite V]
    (H : WeightedUniformHypergraph k V) : H.inducedCount ∅ = 0 := by
  let _ := Fintype.ofFinite V; rw [H.inducedCount_def]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  rcases eq_or_lt_of_le (H.weight_nonneg e) with hw | hw
  · simp [← hw]
  · have hne : e.Nonempty := Finset.card_pos.mp (by rw [H.card_eq_of_weight_pos hw]; omega)
    have hnsub : ¬ ((e : Set V) ⊆ ∅) := by
      rw [Set.subset_empty_iff, Finset.coe_eq_empty]; exact hne.ne_empty
    simp [hnsub]

private lemma uniformDev_zero_eq_zero {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Finite V]
    (H : WeightedUniformHypergraph k V) : H.uniformDev 0 ∅ = 0 := by
  let _ := Fintype.ofFinite V
  rw [H.uniformDev_def, inducedCount_empty_eq_zero hk H, H.uniformMean_eq (Nat.zero_le _)]
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); simp

private lemma uniformMean_sub_pow_edgeWeightSum_abs_le {k r : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k)
    {C ε : ℝ} (hε : 0 < ε) {V : Type*} [Fintype V] (hV : 1 ≤ Fintype.card V)
    (H : WeightedUniformHypergraph k V) (hmax : H.maxSetDegree r ≤ C)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) {i : ℕ} (hi1 : 1 ≤ i) (hiN : (i : ℝ) ≤ t * Fintype.card V)
    (htN : 4 * C * (k : ℝ) ^ (k + 2) / ε ≤ t * Fintype.card V) :
    |H.uniformMean i - ((i : ℝ) / Fintype.card V) ^ k * H.edgeWeightSum| ≤
      (ε / 2) * t ^ k * (Fintype.card V : ℝ) ^ r := by
  set N : ℝ := (Fintype.card V : ℝ); have hN_pos : 0 < N := Nat.cast_pos.mpr hV
  have hk1 : 1 ≤ k := hr.trans hrk
  have hi_le_N : i ≤ Fintype.card V := by
    have h1 : (i : ℝ) ≤ N := hiN.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) ht1)
    dsimp only [N] at h1; exact_mod_cast h1
  have hC : 0 ≤ C := (H.maxSetDegree_nonneg r).trans hmax
  have hedge : H.edgeWeightSum ≤ C * N ^ r := (H.edgeWeightSum_le_pow_mul_maxSetDegree hrk).trans
    (mul_le_mul_of_nonneg_left hmax (pow_nonneg (Nat.cast_nonneg _) r)) |>.trans_eq (mul_comm _ _)
  rw [H.uniformMean_eq hi_le_N]
  set s : ℝ := (i : ℝ) / N; have hs0 : 0 ≤ s := div_nonneg (Nat.cast_nonneg _) hN_pos.le
  have hst : s ≤ t := (div_le_iff₀ hN_pos).mpr hiN
  by_cases hik : i < k
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hik, Nat.cast_zero, zero_div, zero_mul, zero_sub,
      abs_neg, abs_of_nonneg (mul_nonneg (pow_nonneg hs0 k) H.edgeWeightSum_nonneg)]
    have hs_le_kN : s ≤ (k : ℝ) / N :=
      div_le_div_of_nonneg_right (by exact_mod_cast hik.le) hN_pos.le
    have hK_pow : 2 * C * (k : ℝ) ^ k / ε ≤ (t * N) ^ k := by
      have htn1 : (1 : ℝ) ≤ t * N := (by exact_mod_cast hi1 : (1 : ℝ) ≤ i).trans hiN
      have hpow_k : (k : ℝ) ^ k ≤ (k : ℝ) ^ (k + 2) :=
        pow_le_pow_right₀ (by exact_mod_cast hk1) (by omega)
      calc 2 * C * (k : ℝ) ^ k / ε ≤ 4 * C * (k : ℝ) ^ (k + 2) / ε := by gcongr; norm_num
        _ ≤ t * N := htN
        _ ≤ (t * N) ^ k := le_self_pow₀ htn1 (by omega)
    have hCk : C * (k : ℝ) ^ k ≤ (ε / 2) * (t * N) ^ k := by
      rw [div_le_iff₀ hε] at hK_pow; linarith
    calc s ^ k * H.edgeWeightSum ≤ ((k : ℝ) / N) ^ k * (C * N ^ r) := mul_le_mul
          (pow_le_pow_left₀ hs0 hs_le_kN k) hedge H.edgeWeightSum_nonneg (by positivity)
      _ = (C * (k : ℝ) ^ k) * (N ^ r / N ^ k) := by rw [div_pow]; ring
      _ ≤ ((ε / 2) * (t * N) ^ k) * (N ^ r / N ^ k) := mul_le_mul_of_nonneg_right hCk
          (div_nonneg (pow_nonneg hN_pos.le r) (pow_nonneg hN_pos.le k))
      _ = (ε / 2) * t ^ k * N ^ r := by rw [mul_pow]; field_simp [hN_pos.ne']
  · have hki : k ≤ i := not_lt.mp hik; have hkN : k ≤ Fintype.card V := hki.trans hi_le_N
    have hjN : ∀ j ∈ Finset.range k, (j : ℝ) < N := fun j hj ↦ by
      dsimp only [N]; exact_mod_cast (Finset.mem_range.mp hj).trans_le hkN
    have hji : ∀ j ∈ Finset.range k, (j : ℝ) ≤ i := fun j hj ↦ by
      exact_mod_cast (Finset.mem_range.mp hj).le.trans hki
    have h_desc_i : (i.descFactorial k : ℝ) = ∏ j ∈ Finset.range k, ((i : ℝ) - j) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      exact Finset.prod_congr rfl fun j hj ↦ Nat.cast_sub ((Finset.mem_range.mp hj).le.trans hki)
    have h_desc_N : ((Fintype.card V).descFactorial k : ℝ) = ∏ j ∈ Finset.range k, (N - j) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      exact Finset.prod_congr rfl fun j hj ↦ Nat.cast_sub ((Finset.mem_range.mp hj).le.trans hkN)
    set a : ℝ := (i.descFactorial k : ℝ) / ((Fintype.card V).descFactorial k : ℝ)
    have ha_prod : a = ∏ j ∈ Finset.range k, (((i : ℝ) - j) / (N - j)) := by
      rw [show a = (i.descFactorial k : ℝ) / ((Fintype.card V).descFactorial k : ℝ) from rfl,
        h_desc_i, h_desc_N, Finset.prod_div_distrib]
    have ha_le : a ≤ s ^ k := by
      rw [ha_prod, show s ^ k = ∏ _j ∈ Finset.range k, s by
        rw [Finset.prod_const, Finset.card_range]]
      refine Finset.prod_le_prod₀
        (fun j hj ↦ div_nonneg (sub_nonneg.mpr (hji j hj)) (sub_pos.mpr (hjN j hj)).le)
        (fun j hj ↦ ?_)
      rw [div_le_div_iff₀ (sub_pos.mpr (hjN j hj)) hN_pos]
      have hij : (i : ℝ) ≤ N := Nat.cast_le.mpr hi_le_N
      nlinarith [show (0 : ℝ) ≤ j by exact_mod_cast Nat.zero_le j]
    have hlow : s ^ k - (k : ℝ) ^ 2 / (t * N) * t ^ k ≤ a := by
      have ha_ge : ∏ j ∈ Finset.range k, (((i : ℝ) - j) / N) ≤ a := by
        rw [ha_prod]
        refine Finset.prod_le_prod₀
          (fun j hj ↦ div_nonneg (sub_nonneg.mpr (hji j hj)) hN_pos.le)
          (fun j hj ↦ div_le_div_of_nonneg_left (sub_nonneg.mpr (hji j hj))
            (sub_pos.mpr (hjN j hj)) (sub_le_self N (Nat.cast_nonneg j)))
      have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi1
      have hterm : ∀ j : ℕ, ((i : ℝ) - j) / N = s * (1 - (j : ℝ) / i) := fun j ↦ by
        simp only [s]; field_simp [hN_pos.ne', hi_pos.ne']
      have hprod_eq : ∏ j ∈ Finset.range k, (((i : ℝ) - j) / N) =
          s ^ k * ∏ j ∈ Finset.range k, (1 - (j : ℝ) / i) := by
        simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      have hbern : 1 - (k : ℝ) ^ 2 / i ≤ ∏ j ∈ Finset.range k, (1 - (j : ℝ) / i) := by
        have hb := bernoulli_prod_one_sub (Finset.range k) (f := fun j ↦ (j : ℝ) / i)
          (fun j _ ↦ div_nonneg (Nat.cast_nonneg j) hi_pos.le)
          (fun j hj ↦ div_le_one_of_le₀ (hji j hj) hi_pos.le)
        have hsum_le : ∑ j ∈ Finset.range k, (j : ℝ) / i ≤ (k : ℝ) ^ 2 / i := by
          calc ∑ j ∈ Finset.range k, (j : ℝ) / i
              ≤ ∑ _j ∈ Finset.range k, (k : ℝ) / i := Finset.sum_le_sum fun j hj ↦
                div_le_div_of_nonneg_right
                  (by exact_mod_cast (Finset.mem_range.mp hj).le) hi_pos.le
            _ = (k : ℝ) ^ 2 / i := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        linarith
      have hmul_s := mul_le_mul_of_nonneg_left hbern (pow_nonneg hs0 k)
      rw [← hprod_eq] at hmul_s
      have hdiff_le : s ^ k * ((k : ℝ) ^ 2 / i) ≤ (k : ℝ) ^ 2 / (t * N) * t ^ k := by
        have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
        have hsk : s ^ k / i = s ^ (k - 1) / N := by
          conv_lhs => rw [hk_eq, pow_succ]; simp only [s]; field_simp [hN_pos.ne', hi_pos.ne']
        have htk : t ^ k / (t * N) = t ^ (k - 1) / N := by
          conv_lhs => rw [hk_eq, pow_succ]; field_simp [ht0.ne', hN_pos.ne']
        calc s ^ k * ((k : ℝ) ^ 2 / i) = (k : ℝ) ^ 2 * (s ^ k / i) := by ring
          _ ≤ (k : ℝ) ^ 2 * (t ^ (k - 1) / N) := by rw [hsk]; gcongr
          _ = (k : ℝ) ^ 2 / (t * N) * t ^ k := by rw [← htk]; ring
      linarith [hmul_s.trans ha_ge]
    have hdiff_abs : |a - s ^ k| ≤ (k : ℝ) ^ 2 / (t * N) * t ^ k := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ha_le)]; linarith
    have hk_pow : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ (k + 2) := by
      have := le_mul_of_one_le_right (sq_nonneg (k : ℝ))
        (one_le_pow₀ (by exact_mod_cast hk1 : (1 : ℝ) ≤ k) (n := k))
      simpa [← pow_add, add_comm] using this
    have hC_step : C * ((k : ℝ) ^ 2 / (t * N)) ≤ ε / 2 := by
      rw [show C * ((k : ℝ) ^ 2 / (t * N)) = C * (k : ℝ) ^ 2 / (t * N) by ring,
        div_le_iff₀ (mul_pos ht0 hN_pos)]
      have h1 : 2 * C * (k : ℝ) ^ 2 ≤ 4 * C * (k : ℝ) ^ (k + 2) := by gcongr; norm_num
      have h2 := (div_le_iff₀ hε).mp htN; nlinarith
    calc |a * H.edgeWeightSum - s ^ k * H.edgeWeightSum|
        = |a - s ^ k| * H.edgeWeightSum := by
          rw [← sub_mul, abs_mul, abs_of_nonneg H.edgeWeightSum_nonneg]
      _ ≤ ((k : ℝ) ^ 2 / (t * N) * t ^ k) * (C * N ^ r) :=
          mul_le_mul hdiff_abs hedge H.edgeWeightSum_nonneg (by positivity)
      _ = (C * ((k : ℝ) ^ 2 / (t * N))) * (t ^ k * N ^ r) := by ring
      _ ≤ (ε / 2) * t ^ k * N ^ r := by
          rw [mul_assoc (ε / 2)]; exact mul_le_mul_of_nonneg_right hC_step (by positivity)

private lemma weightedJansonDeltaBar_hypergraph_le {k r : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k)
    {C : ℝ} {V : Type*} [Fintype V] (H : WeightedUniformHypergraph k V)
    (hmax : H.maxSetDegree r ≤ C) {t : ℝ} (ht0 : 0 < t) (s : unitInterval)
    (hs : (s : ℝ) ≤ t) (htN : 1 ≤ t * Fintype.card V) :
    weightedJansonDeltaBar (Set.univ : Set V) s Finset.univ H.weight id ≤
      ((r : ℝ) + (2 : ℝ) ^ k) * C ^ 2 *
        max (t ^ (2 * k - 1) * (Fintype.card V : ℝ) ^ (2 * r - 1))
          (t ^ k * (Fintype.card V : ℝ) ^ r) := by
  classical
  set N : ℝ := (Fintype.card V : ℝ); have hC : 0 ≤ C := (H.maxSetDegree_nonneg r).trans hmax
  have hs0 : 0 ≤ (s : ℝ) := s.2.1; have hs1 : (s : ℝ) ≤ 1 := s.2.2
  rw [weightedJansonDeltaBar_eq_sum_pow s H.weight (fun _ _ ↦ Set.subset_univ _)]
  let f : Finset V → Finset V → ℝ := fun e g ↦
    if ¬ Disjoint e g then H.weight e * H.weight g * (s : ℝ) ^ #(e ∪ g) else 0
  have hsplit : ∀ e g : Finset V, f e g =
      (∑ j ∈ Finset.Icc 1 r, if #(e ∩ g) = j then f e g else 0) +
      (if r < #(e ∩ g) then f e g else 0) := fun e g ↦ by
    by_cases hdj : Disjoint e g
    · simp [f, hdj]
    · have hpos : 1 ≤ #(e ∩ g) :=
        Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hdj)
      by_cases hgt : r < #(e ∩ g)
      · rw [ite_eq_left hgt, Finset.sum_eq_zero fun j hj ↦
          ite_eq_right fun h ↦ by have := (Finset.mem_Icc.mp hj).2; omega, zero_add]
      · rw [ite_eq_right hgt, add_zero, Finset.sum_eq_single #(e ∩ g)]
        · simp
        · exact fun j _ hj ↦ ite_eq_right fun h ↦ hj h.symm
        · exact fun hm ↦ absurd (Finset.mem_Icc.mpr ⟨hpos, by omega⟩) hm
  have hsum_eq : ∑ e : Finset V, ∑ g : Finset V, f e g =
      (∑ e : Finset V, ∑ g : Finset V, ∑ j ∈ Finset.Icc 1 r,
        if #(e ∩ g) = j then f e g else 0) +
      (∑ e : Finset V, ∑ g : Finset V, if r < #(e ∩ g) then f e g else 0) := by
    rw [Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun g _ ↦ hsplit e g]
    simp only [Finset.sum_add_distrib]
  have hlow_j : ∀ j ∈ Finset.Icc 1 r,
      ∑ e : Finset V, ∑ g : Finset V, (if #(e ∩ g) = j then f e g else 0) ≤
        C ^ 2 * (t ^ (2 * k - 1) * N ^ (2 * r - 1)) := fun j hj ↦ by
    obtain ⟨hj1, hjr⟩ := Finset.mem_Icc.mp hj
    have hsum_step : ∑ e : Finset V, ∑ g : Finset V, (if #(e ∩ g) = j then f e g else 0) ≤
        t ^ (2 * k - j) * ∑ J ∈ (Finset.univ : Finset V).powersetCard j, H.setDegree J ^ 2 := by
      calc ∑ e : Finset V, ∑ g : Finset V, (if #(e ∩ g) = j then f e g else 0)
          ≤ ∑ e : Finset V, ∑ g : Finset V, t ^ (2 * k - j) *
              ∑ J ∈ (Finset.univ : Finset V).powersetCard j,
                (if J ⊆ e ∧ J ⊆ g then H.weight e * H.weight g else 0) := by
            refine Finset.sum_le_sum fun e _ ↦ Finset.sum_le_sum fun g _ ↦ ?_
            split_ifs with hegj
            · rcases eq_or_lt_of_le (H.weight_nonneg e) with hwe | hwe
              · simp [f, ← hwe]
              · rcases eq_or_lt_of_le (H.weight_nonneg g) with hwg | hwg
                · simp [f, ← hwg]
                · have hek := H.card_eq_of_weight_pos hwe
                  have hgk := H.card_eq_of_weight_pos hwg
                  have hunion : #(e ∪ g) = 2 * k - j := by
                    have := Finset.card_union_add_card_inter e g; omega
                  have hnd : ¬ Disjoint e g := Finset.not_disjoint_iff_nonempty_inter.mpr
                    (Finset.card_pos.mp (by omega))
                  have hJ_le : H.weight e * H.weight g ≤
                      ∑ J ∈ (Finset.univ : Finset V).powersetCard j,
                        (if J ⊆ e ∧ J ⊆ g then H.weight e * H.weight g else 0) := by
                    simpa [Finset.inter_subset_left, Finset.inter_subset_right] using
                      Finset.single_le_sum (f := fun J : Finset V ↦
                          if J ⊆ e ∧ J ⊆ g then H.weight e * H.weight g else 0)
                        (fun J _ ↦ by
                          split_ifs <;> [exact mul_nonneg hwe.le hwg.le; exact le_rfl])
                        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hegj⟩)
                  simp only [f, ite_eq_left hnd]
                  exact (mul_le_mul_of_nonneg_left (hunion ▸ pow_le_pow_left₀ hs0 hs (2 * k - j))
                    (mul_nonneg hwe.le hwg.le)).trans_eq (mul_comm _ _) |>.trans
                    (mul_le_mul_of_nonneg_left hJ_le (pow_nonneg ht0.le _))
            · refine mul_nonneg (pow_nonneg ht0.le _) (Finset.sum_nonneg fun J _ ↦ ?_)
              split_ifs
              · exact mul_nonneg (H.weight_nonneg e) (H.weight_nonneg g)
              · exact le_rfl
        _ = t ^ (2 * k - j) *
              ∑ J ∈ (Finset.univ : Finset V).powersetCard j, H.setDegree J ^ 2 := by
            simp_rw [← Finset.mul_sum]; congr 1
            rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
            refine Finset.sum_congr rfl fun J _ ↦ ?_
            rw [sq, H.setDegree_eq_sum_ite, Finset.sum_mul]
            refine Finset.sum_congr rfl fun e _ ↦ ?_; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun g _ ↦ by
              by_cases hJe : J ⊆ e <;> by_cases hJg : J ⊆ g <;> simp [hJe, hJg]
    have hdeg_sq : ∀ J ∈ (Finset.univ : Finset V).powersetCard j,
        H.setDegree J ^ 2 ≤ (C * N ^ (r - j)) ^ 2 := fun J hJ ↦ by
      have hd := (H.setDegree_le_pow_mul_maxSetDegree hjr hrk
        (Finset.mem_powersetCard.mp hJ).2).trans
        (mul_le_mul_of_nonneg_left hmax (pow_nonneg (Nat.cast_nonneg _) _))
      exact pow_le_pow_left₀ (H.setDegree_nonneg J) (by linarith [mul_comm (N ^ (r - j)) C]) 2
    have hcard_univ : (#((Finset.univ : Finset V).powersetCard j) : ℝ) ≤ N ^ j := by
      rw [Finset.card_powersetCard, Finset.card_univ]; dsimp only [N]
      exact_mod_cast Nat.choose_le_pow (Fintype.card V) j
    have hpow_le : t ^ (2 * k - j) * N ^ j * N ^ (r - j) * N ^ (r - j) ≤
        t ^ (2 * k - 1) * N ^ (2 * r - 1) := by
      have h1 := le_mul_of_one_le_right
        (by positivity : 0 ≤ t ^ (2 * k - j) * N ^ j * N ^ (r - j) * N ^ (r - j))
        (one_le_pow₀ htN (n := j - 1))
      refine h1.trans_eq ?_
      rw [mul_pow, show t ^ (2 * k - j) * N ^ j * N ^ (r - j) * N ^ (r - j) *
        (t ^ (j - 1) * N ^ (j - 1)) = (t ^ (2 * k - j) * t ^ (j - 1)) *
          (N ^ j * N ^ (r - j) * N ^ (r - j) * N ^ (j - 1)) by ring,
        ← pow_add t, ← pow_add N, ← pow_add N, ← pow_add N,
        show (2 * k - j) + (j - 1) = 2 * k - 1 by omega,
        show j + (r - j) + (r - j) + (j - 1) = 2 * r - 1 by omega]
    calc ∑ e : Finset V, ∑ g : Finset V, (if #(e ∩ g) = j then f e g else 0)
        ≤ t ^ (2 * k - j) * ∑ J ∈ (Finset.univ : Finset V).powersetCard j, H.setDegree J ^ 2 :=
          hsum_step
      _ ≤ t ^ (2 * k - j) * (#((Finset.univ : Finset V).powersetCard j) : ℝ) *
            (C * N ^ (r - j)) ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hdeg_sq)
            (pow_nonneg ht0.le (2 * k - j))
          rw [Finset.sum_const, nsmul_eq_mul] at h1; linarith [h1]
      _ ≤ t ^ (2 * k - j) * N ^ j * (C * N ^ (r - j)) ^ 2 := by gcongr
      _ = C ^ 2 * (t ^ (2 * k - j) * N ^ j * N ^ (r - j) * N ^ (r - j)) := by ring
      _ ≤ C ^ 2 * (t ^ (2 * k - 1) * N ^ (2 * r - 1)) := by gcongr
  have hlow : ∑ e : Finset V, ∑ g : Finset V,
        ∑ j ∈ Finset.Icc 1 r, (if #(e ∩ g) = j then f e g else 0) ≤
      (r : ℝ) * C ^ 2 * (t ^ (2 * k - 1) * N ^ (2 * r - 1)) := by
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine (Finset.sum_le_sum hlow_j).trans_eq ?_
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show r + 1 - 1 = r by omega]; ring
  have hhi : ∑ e : Finset V, ∑ g : Finset V, (if r < #(e ∩ g) then f e g else 0) ≤
      (2 : ℝ) ^ k * C ^ 2 * (t ^ k * N ^ r) := by
    have hsum_e : ∀ e : Finset V, ∑ g : Finset V, (if r < #(e ∩ g) then f e g else 0) ≤
        t ^ k * H.weight e * ((2 : ℝ) ^ k * C) := fun e ↦ by
      rcases eq_or_lt_of_le (H.weight_nonneg e) with hwe | hwe
      · simp [f, ← hwe]
      · have hek := H.card_eq_of_weight_pos hwe
        calc ∑ g : Finset V, (if r < #(e ∩ g) then f e g else 0)
            ≤ ∑ g : Finset V, t ^ k * H.weight e *
                ∑ R ∈ e.powersetCard r, (if R ⊆ g then H.weight g else 0) := by
              refine Finset.sum_le_sum fun g _ ↦ ?_
              split_ifs with hgt
              · rcases eq_or_lt_of_le (H.weight_nonneg g) with hwg | hwg
                · simp [f, ← hwg]
                · have hgk := H.card_eq_of_weight_pos hwg
                  have hinter_le : #(e ∩ g) ≤ k :=
                    (Finset.card_le_card Finset.inter_subset_left).trans hek.le
                  have hunion_ge : k ≤ #(e ∪ g) := by
                    have := Finset.card_union_add_card_inter e g; omega
                  have hnd : ¬ Disjoint e g := Finset.not_disjoint_iff_nonempty_inter.mpr
                    (Finset.card_pos.mp (by omega))
                  obtain ⟨R, hR_sub, hR_card⟩ := Finset.exists_subset_card_eq hgt.le
                  have hR_le : H.weight g ≤
                      ∑ R ∈ e.powersetCard r, (if R ⊆ g then H.weight g else 0) := by
                    simpa [hR_sub.trans Finset.inter_subset_right] using
                      Finset.single_le_sum
                        (f := fun R : Finset V ↦ if R ⊆ g then H.weight g else 0)
                        (fun R _ ↦ by split_ifs <;> [exact H.weight_nonneg g; exact le_rfl])
                        (Finset.mem_powersetCard.mpr
                          ⟨hR_sub.trans Finset.inter_subset_left, hR_card⟩)
                  have hs_pow : (s : ℝ) ^ #(e ∪ g) ≤ t ^ k :=
                    (pow_le_pow_of_le_one hs0 hs1 hunion_ge).trans (pow_le_pow_left₀ hs0 hs k)
                  simp only [f, ite_eq_left hnd]
                  exact (mul_le_mul_of_nonneg_left hs_pow (mul_nonneg hwe.le hwg.le)).trans_eq
                    (by ring) |>.trans (mul_le_mul_of_nonneg_left hR_le (by positivity))
              · exact mul_nonneg (mul_nonneg (pow_nonneg ht0.le k) hwe.le) (Finset.sum_nonneg
                  fun R _ ↦ by split_ifs <;> [exact H.weight_nonneg g; exact le_rfl])
          _ = t ^ k * H.weight e * ∑ R ∈ e.powersetCard r, H.setDegree R := by
              rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
              exact Finset.sum_congr rfl fun R _ ↦ (H.setDegree_eq_sum_ite R).symm
          _ ≤ t ^ k * H.weight e * (#(e.powersetCard r) : ℝ) * C := by
              have h1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := e.powersetCard r)
                fun R hR ↦ (H.setDegree_le_maxSetDegree (Finset.mem_powersetCard.mp hR).2).trans
                  hmax) (mul_nonneg (pow_nonneg ht0.le k) hwe.le)
              rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at h1; exact h1
          _ ≤ t ^ k * H.weight e * (2 : ℝ) ^ k * C := by
              have hcard : (#(e.powersetCard r) : ℝ) ≤ (2 : ℝ) ^ k := by
                rw [Finset.card_powersetCard, ← hek]
                exact_mod_cast Nat.choose_le_two_pow #e r
              gcongr
          _ = t ^ k * H.weight e * ((2 : ℝ) ^ k * C) := by ring
    have hedge : H.edgeWeightSum ≤ C * N ^ r :=
      (H.edgeWeightSum_le_pow_mul_maxSetDegree hrk).trans
        (mul_le_mul_of_nonneg_left hmax (pow_nonneg (Nat.cast_nonneg _) r)) |>.trans_eq
        (mul_comm _ _)
    calc ∑ e : Finset V, ∑ g : Finset V, (if r < #(e ∩ g) then f e g else 0)
        ≤ ∑ e : Finset V, t ^ k * H.weight e * ((2 : ℝ) ^ k * C) := Finset.sum_le_sum fun e _ ↦
          hsum_e e
      _ = t ^ k * ((2 : ℝ) ^ k * C) * H.edgeWeightSum := by
          rw [H.edgeWeightSum_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ t ^ k * ((2 : ℝ) ^ k * C) * (C * N ^ r) := by gcongr
      _ = (2 : ℝ) ^ k * C ^ 2 * (t ^ k * N ^ r) := by ring
  set M := max (t ^ (2 * k - 1) * N ^ (2 * r - 1)) (t ^ k * N ^ r)
  have h1 : t ^ (2 * k - 1) * N ^ (2 * r - 1) ≤ M := le_max_left _ _
  have h2 : t ^ k * N ^ r ≤ M := le_max_right _ _
  dsimp only [id_eq]; change ∑ e : Finset V, ∑ g : Finset V, f e g ≤ _; rw [hsum_eq]
  calc _ ≤ (r : ℝ) * C ^ 2 * (t ^ (2 * k - 1) * N ^ (2 * r - 1)) +
          (2 : ℝ) ^ k * C ^ 2 * (t ^ k * N ^ r) := add_le_add hlow hhi
    _ ≤ (r : ℝ) * C ^ 2 * M + (2 : ℝ) ^ k * C ^ 2 * M := by gcongr
    _ = ((r : ℝ) + (2 : ℝ) ^ k) * C ^ 2 * M := by ring

/-- **Large deviations in the uniform subset model** (`prop:known`, Section 3). -/
theorem large_deviation_uniformSubset {k r : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k) {C ε : ℝ}
    (hC : 0 < C) (hε : 0 < ε) :
    ∃ c > 0, ∀ {V : Type*} [Fintype V] (_hV : 1 ≤ Fintype.card V)
      (H : WeightedUniformHypergraph k V) (_hmax : H.maxSetDegree r ≤ C) {t : ℝ}
      (_ht0 : (1 / 2 : ℝ) * (Fintype.card V : ℝ) ^ (-(r : ℝ) / k) ≤ t) (_ht1 : t ≤ 1)
      {i : ℕ} (_hi : (i : ℝ) ≤ t * Fintype.card V),
      (uniformSubsetMeasure V i).real
          {S : Set V | ε * t ^ k * (Fintype.card V : ℝ) ^ r ≤ |H.uniformDev i S|} ≤
        2 * (Fintype.card V : ℝ) * Real.exp (-c * t ^ ((k : ℝ) / r) * Fintype.card V) := by
  have hk1 : 1 ≤ k := hr.trans hrk; set ε₁ : ℝ := min ε 1
  have hε₁_pos : 0 < ε₁ := lt_min hε one_pos; have hε₁_le1 : ε₁ ≤ 1 := min_le_right ε 1
  set C' : ℝ := ((r : ℝ) + (2 : ℝ) ^ k) * C ^ 2; have hC' : 0 < C' := by positivity
  set c_low : ℝ := ε₁ ^ 2 / (8 * C'); have hc_low : 0 < c_low := by positivity
  set ε' : ℝ := min (ε₁ / 2) (ε₁ / (2 * C)); have hε'_pos : 0 < ε' := by positivity
  obtain ⟨c_mom, hc_mom, hmom⟩ := moment_bound_setBernoulli hr hrk hC hε'_pos
  set c_up : ℝ := min ((ε' / 8) * c_mom) ((Real.log 2 / 2) * c_mom)
  have hc_up : 0 < c_up := lt_min (by positivity)
    (mul_pos (div_pos (Real.log_pos (by norm_num)) (by norm_num)) hc_mom)
  set c₁ : ℝ := min c_low c_up; have hc₁ : 0 < c₁ := lt_min hc_low hc_up
  set K : ℝ := max 4 (max (4 * C * (k : ℝ) ^ (k + 2) / ε₁)
    (max (2 / c_mom) (2 * Real.log 2 / c₁)))
  have hK4 : 4 ≤ K := le_max_left _ _
  have hK_mean : 4 * C * (k : ℝ) ^ (k + 2) / ε₁ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK_mom : 2 / c_mom ≤ K :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hK_exp : 2 * Real.log 2 / c₁ ≤ K :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  set c : ℝ := min (Real.log 2 / K) (c₁ / 2)
  have hc_pos : 0 < c :=
    lt_min (div_pos (Real.log_pos (by norm_num)) (by linarith)) (by positivity)
  refine ⟨c, hc_pos, fun {V} _ hV H hmax {t} ht0 ht1 {i} hi ↦ ?_⟩
  set N : ℝ := (Fintype.card V : ℝ)
  have hN1 : (1 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hV
  have hN_pos : 0 < N := by linarith
  have ht_pos : 0 < t :=
    lt_of_lt_of_le (mul_pos (by norm_num) (Real.rpow_pos_of_pos hN_pos _)) ht0
  have hi_le_N : i ≤ Fintype.card V := by
    have h1 : (i : ℝ) ≤ N := hi.trans (mul_le_of_le_one_left hN_pos.le ht1)
    dsimp only [N] at h1; exact_mod_cast h1
  have _ : IsProbabilityMeasure (uniformSubsetMeasure V i) :=
    isProbabilityMeasure_uniformSubsetMeasure hi_le_N
  set E₀ : Set (Set V) := {S : Set V | ε * t ^ k * N ^ r ≤ |H.uniformDev i S|}
  set E : Set (Set V) := {S : Set V | ε₁ * t ^ k * N ^ r ≤ |H.uniformDev i S|}
  have hE₀_sub : E₀ ⊆ E := fun S hS ↦ by
    simp only [E₀, E, Set.mem_ofPred_eq] at hS ⊢
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left ε 1)
      (pow_nonneg ht_pos.le k)) (pow_nonneg hN_pos.le r)).trans hS
  refine (measureReal_mono hE₀_sub (measure_ne_top _ _)).trans ?_
  set X : ℝ := t ^ ((k : ℝ) / r) * N
  have hX_pos : 0 < X := mul_pos (Real.rpow_pos_of_pos ht_pos _) hN_pos
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · have hE_zero : (uniformSubsetMeasure V 0).real E = 0 := by
      let _ : MeasurableSingletonClass (Set V) := measurableSingletonClass_set
      rw [uniformSubsetMeasure_def, measureReal_def, TauCeti.Probability.uniformOn_toReal]
      have hinter_empty : {S : Set V | S.ncard = 0} ∩ E = ∅ := by
        ext S; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_and, E]
        intro hSc; rw [(Set.ncard_eq_zero (Set.toFinite S)).mp hSc,
          uniformDev_zero_eq_zero hk1 H, abs_zero, not_le]
        exact mul_pos (mul_pos hε₁_pos (pow_pos ht_pos k)) (pow_pos hN_pos r)
      rw [hinter_empty]; simp
    rw [hE_zero]; positivity
  · rcases le_or_gt X K with hX_le | hK_lt
    · have hcX : c * X ≤ Real.log 2 := by
        calc c * X ≤ (Real.log 2 / K) * K := mul_le_mul (min_le_left _ _) hX_le hX_pos.le
              (div_nonneg (Real.log_pos (by norm_num)).le (by linarith))
          _ = Real.log 2 := by field_simp [(by linarith : K ≠ 0)]
      have hexp : 1 / 2 ≤ Real.exp (-c * X) := by
        rw [show -c * X = -(c * X) by ring, Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (Real.exp_pos _)
          ((Real.exp_le_exp.mpr hcX).trans_eq (Real.exp_log (by norm_num)))
      have hle1 : (uniformSubsetMeasure V i).real E ≤ 1 :=
        (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
      have hmul : 1 ≤ 2 * N * Real.exp (-c * X) := by nlinarith only [hN1, hexp]
      exact hle1.trans (by simpa [X, mul_assoc] using hmul)
    · have htr_le : t ^ ((k : ℝ) / r) ≤ t := by
        have hexp_le : (1 : ℝ) ≤ (k : ℝ) / r := (le_div_iff₀ (Nat.cast_pos.mpr hr)).mpr
          (by simpa using (Nat.cast_le.mpr hrk : (r : ℝ) ≤ k))
        simpa using Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 hexp_le
      have hX_le_tN : X ≤ t * N := mul_le_mul_of_nonneg_right htr_le hN_pos.le
      have htN_gt : K < t * N := hK_lt.trans_le hX_le_tN
      have htkNr_ge_X : X ≤ t ^ k * N ^ r := by
        have htr : (t ^ ((k : ℝ) / r)) ^ r = t ^ k := by
          rw [← Real.rpow_natCast (t ^ ((k : ℝ) / r)) r, ← Real.rpow_mul ht_pos.le,
            div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_natCast]
        rw [show t ^ k * N ^ r = X ^ r by dsimp only [X]; rw [mul_pow, htr]]
        exact le_self_pow₀ (by linarith) (by omega)
      set s : unitInterval := ⟨(i : ℝ) / N, div_nonneg (Nat.cast_nonneg i) hN_pos.le,
        div_le_one_of_le₀ (Nat.cast_le.mpr hi_le_N) hN_pos.le⟩
      have hs_t : (s : ℝ) ≤ t := (div_le_iff₀ hN_pos).mpr hi
      have hmean := uniformMean_sub_pow_edgeWeightSum_abs_le hr hrk hε₁_pos hV H hmax ht_pos ht1
        hi1 hi (hK_mean.trans htN_gt.le)
      set μ : ℝ := (s : ℝ) ^ k * H.edgeWeightSum
      have hμ0 : 0 ≤ μ := mul_nonneg (pow_nonneg s.2.1 k) H.edgeWeightSum_nonneg
      set E_low : Set (Set V) := {S : Set V | H.inducedCount S ≤ μ - (ε₁ / 2) * t ^ k * N ^ r}
      set E_up : Set (Set V) := {S : Set V | μ + (ε₁ / 2) * t ^ k * N ^ r ≤ H.inducedCount S}
      have hE_sub : E ⊆ E_low ∪ E_up := fun S hS ↦ by
        simp only [E, Set.mem_ofPred_eq, H.uniformDev_def] at hS
        have htri : (ε₁ / 2) * t ^ k * N ^ r ≤ |H.inducedCount S - μ| := by
          have := abs_sub (H.inducedCount S - μ) (H.uniformMean i - μ)
          rw [show H.inducedCount S - μ - (H.uniformMean i - μ) =
            H.inducedCount S - H.uniformMean i by ring] at this
          linarith
        rcases le_abs.mp htri with hpos | hneg
        · exact Or.inr (by simp only [E_up, Set.mem_ofPred_eq]; linarith)
        · exact Or.inl (by simp only [E_low, Set.mem_ofPred_eq]; linarith)
      have hbin_inv : (uniformSubsetMeasure V i).real E ≤
          2 * N * (setBer((Set.univ : Set V), s)).real E := by
        have hsingle : (binomial (Fintype.card V) s).real {i} *
              (uniformSubsetMeasure V i).real E ≤ (setBer((Set.univ : Set V), s)).real E := by
          rw [setBernoulli_univ_real_eq_sum_binomial_mul_uniformSubsetMeasure s E]
          exact Finset.single_le_sum (fun _ _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg)
            (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi_le_N))
        have hcoef : (1 : ℝ) ≤ (2 * N) * (binomial (Fintype.card V) s).real {i} :=
          ((div_le_iff₀' (by linarith)).mp (one_div_add_one_le_binomial_real_singleton hV
            hi_le_N)).trans (mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg)
        have hmul_N := mul_le_mul_of_nonneg_left hsingle (by positivity : (0 : ℝ) ≤ 2 * N)
        exact (le_mul_of_one_le_left measureReal_nonneg hcoef).trans (by linarith)
      have hber_low : (setBer((Set.univ : Set V), s)).real E_low ≤ Real.exp (-c_low * X) := by
        have hj_count : ∀ S : Set V,
            weightedJansonCount Finset.univ H.weight id S = H.inducedCount S := fun S ↦ by
          rw [weightedJansonCount_def, H.inducedCount_def]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [subsetIndicator_eq_indicator]; by_cases he : (e : Set V) ⊆ S <;> simp [he]
        have hj_mean : weightedJansonMean (Set.univ : Set V) s Finset.univ H.weight id = μ := by
          rw [weightedJansonMean_eq_sum_pow s H.weight (fun _ _ ↦ Set.subset_univ _),
            show μ = (s : ℝ) ^ k * H.edgeWeightSum from rfl, H.edgeWeightSum_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rcases eq_or_lt_of_le (H.weight_nonneg e) with hw | hw
          · simp [← hw]
          · dsimp only [id_eq]; rw [H.card_eq_of_weight_pos hw, mul_comm]
        let D : ℝ := C' * max (t ^ (2 * k - 1) * N ^ (2 * r - 1)) (t ^ k * N ^ r)
        have hD_pos : 0 < D := mul_pos hC' (lt_max_of_lt_right (by positivity))
        have htail := weightedJanson_lower_tail_le_of_le (fun e _ ↦ H.weight_nonneg e)
          (a := (ε₁ / 2) * t ^ k * N ^ r) (by positivity) hD_pos
          (weightedJansonDeltaBar_hypergraph_le hr hrk H hmax ht_pos s hs_t (by linarith))
        have heq_low : {S : Set V |
            weightedJansonCount Finset.univ H.weight id S ≤
              weightedJansonMean (Set.univ : Set V) s Finset.univ H.weight id -
                (ε₁ / 2) * t ^ k * N ^ r} = E_low := by ext S; simp [E_low, hj_count, hj_mean]
        rw [heq_low] at htail
        have hexp_bound : -((ε₁ / 2) * t ^ k * N ^ r) ^ 2 / (2 * D) ≤ -c_low * X := by
          have hmax_le : max (t ^ (2 * k - 1) * N ^ (2 * r - 1)) (t ^ k * N ^ r) * X ≤
              t ^ (2 * k) * N ^ (2 * r) := by
            rw [max_mul_of_nonneg _ _ hX_pos.le]; refine max_le ?_ ?_
            · calc t ^ (2 * k - 1) * N ^ (2 * r - 1) * X
                  ≤ t ^ (2 * k - 1) * N ^ (2 * r - 1) * (t * N) :=
                    mul_le_mul_of_nonneg_left hX_le_tN (by positivity)
                _ = (t ^ (2 * k - 1) * t) * (N ^ (2 * r - 1) * N) := by ring
                _ = t ^ (2 * k) * N ^ (2 * r) := by
                    rw [← pow_succ, ← pow_succ, Nat.sub_add_cancel (by omega),
                      Nat.sub_add_cancel (by omega)]
            · calc t ^ k * N ^ r * X ≤ (t ^ k * N ^ r) * (t ^ k * N ^ r) :=
                    mul_le_mul_of_nonneg_left htkNr_ge_X (by positivity)
                _ = t ^ (2 * k) * N ^ (2 * r) := by
                    rw [show 2 * k = k + k by omega, show 2 * r = r + r by omega,
                      pow_add, pow_add]; ring
          have hquot : c_low * X ≤ ((ε₁ / 2) * t ^ k * N ^ r) ^ 2 / (2 * D) := by
            rw [le_div_iff₀ (by positivity)]
            calc c_low * X * (2 * D) = (ε₁ ^ 2 / 4) *
                  (max (t ^ (2 * k - 1) * N ^ (2 * r - 1)) (t ^ k * N ^ r) * X) := by
                    dsimp only [c_low, D]; field_simp [hC'.ne']; ring
              _ ≤ (ε₁ ^ 2 / 4) * (t ^ (2 * k) * N ^ (2 * r)) :=
                  mul_le_mul_of_nonneg_left hmax_le (by positivity)
              _ = ((ε₁ / 2) * t ^ k * N ^ r) ^ 2 := by
                  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
          rw [neg_div]; linarith
        exact htail.trans (Real.exp_le_exp.mpr hexp_bound)
      have hber_up : (setBer((Set.univ : Set V), s)).real E_up ≤ Real.exp (-c_up * X) := by
        set ℓ : ℕ := Nat.floor (c_mom * X)
        have hcmX_ge2 : 2 ≤ c_mom * X :=
          ((div_le_iff₀' hc_mom).mp hK_mom).trans (mul_le_mul_of_nonneg_left hK_lt.le hc_mom.le)
        have hℓ_ge : (c_mom / 2) * X ≤ (ℓ : ℝ) := by
          have := Nat.sub_one_lt_floor (c_mom * X); linarith
        have hℓ1 : 1 ≤ ℓ := by exact_mod_cast (show (1 : ℝ) ≤ (ℓ : ℝ) by linarith)
        have hℓ2 : (ℓ : ℝ) ≤ c_mom * t ^ ((k : ℝ) / r) * N := by
          simpa [X, mul_assoc] using Nat.floor_le (by positivity : 0 ≤ c_mom * X)
        have hmom_bd := hmom H hmax ht_pos ht1 s hs_t hℓ1 hℓ2
        set θ : ℝ := μ + (ε₁ / 2) * t ^ k * N ^ r
        have hθ_eq : θ = μ + (ε₁ / 2) * t ^ k * N ^ r := rfl
        have hθ_pos : 0 < θ := by
          linarith [hθ_eq, hμ0,
            mul_pos (mul_pos (half_pos hε₁_pos) (pow_pos ht_pos k)) (pow_pos hN_pos r)]
        have hprob_le : (setBer((Set.univ : Set V), s)).real E_up ≤
            (∫ S, H.inducedCount S ^ ℓ ∂setBer((Set.univ : Set V), s)) / θ ^ ℓ := by
          let _ : MeasurableSingletonClass (Set V) := measurableSingletonClass_set
          have hsub_pow : E_up ⊆ {S : Set V | θ ^ ℓ ≤ H.inducedCount S ^ ℓ} := fun S hS ↦
            pow_le_pow_left₀ hθ_pos.le (by simpa [E_up, θ] using hS) ℓ
          have hm := mul_meas_ge_le_integral_of_nonneg
            (Filter.Eventually.of_forall fun S ↦ pow_nonneg (inducedCount_nonneg H S) ℓ)
            (Integrable.of_finite (μ := setBer((Set.univ : Set V), s))) (θ ^ ℓ)
          exact (le_div_iff₀' (pow_pos hθ_pos ℓ)).mpr
            ((mul_le_mul_of_nonneg_left (measureReal_mono hsub_pow (measure_ne_top _ _))
              (pow_nonneg hθ_pos.le ℓ)).trans hm)
        have hμ_le : μ ≤ C * t ^ k * N ^ r := by
          have hedge : H.edgeWeightSum ≤ C * N ^ r :=
            (H.edgeWeightSum_le_pow_mul_maxSetDegree hrk).trans
              (mul_le_mul_of_nonneg_left hmax (pow_nonneg hN_pos.le r)) |>.trans_eq
              (mul_comm _ _)
          calc μ = (s : ℝ) ^ k * H.edgeWeightSum := rfl
            _ ≤ t ^ k * (C * N ^ r) := mul_le_mul (pow_le_pow_left₀ s.2.1 hs_t k)
                hedge H.edgeWeightSum_nonneg (by positivity)
            _ = C * t ^ k * N ^ r := by ring
        rcases le_total (μ * (1 + ε' / 2)) (ε' * t ^ k * N ^ r / 2) with hmax_b | hmax_a
        · have hpow_max := pow_le_pow_left₀ (mul_nonneg hμ0 (by positivity)) hmax_b ℓ
          rw [max_eq_right hpow_max] at hmom_bd
          have hdiv_le : (ε' * t ^ k * N ^ r / 2) / θ ≤ 1 / 2 := by
            rw [div_le_iff₀ hθ_pos]
            have h1 : ε' * t ^ k * N ^ r / 2 ≤ (1 / 2) * ((ε₁ / 2) * t ^ k * N ^ r) := by
              have hε'_le : ε' ≤ ε₁ / 2 := min_le_left _ _
              calc ε' * t ^ k * N ^ r / 2 = (1 / 2) * (ε' * t ^ k * N ^ r) := by ring
                _ ≤ (1 / 2) * ((ε₁ / 2) * t ^ k * N ^ r) := by gcongr
            linarith [hθ_eq, hμ0, h1]
          have hhalf_exp : (1 / 2 : ℝ) ^ ℓ ≤ Real.exp (-c_up * X) := by
            have hhalf_eq : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
              rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
            rw [hhalf_eq, ← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
            have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
            have h1 : c_up * X ≤ Real.log 2 * ((c_mom / 2) * X) :=
              (mul_le_mul_of_nonneg_right (min_le_right _ _) hX_pos.le).trans_eq (by ring)
            have h2 : Real.log 2 * ((c_mom / 2) * X) ≤ Real.log 2 * ℓ :=
              mul_le_mul_of_nonneg_left hℓ_ge hlog2
            linarith
          have hdiv_pow : (ε' * t ^ k * N ^ r / 2) ^ ℓ / θ ^ ℓ ≤ (1 / 2) ^ ℓ := by
            rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) hdiv_le ℓ
          exact (hprob_le.trans (div_le_div_of_nonneg_right hmom_bd
            (pow_nonneg hθ_pos.le ℓ))).trans (hdiv_pow.trans hhalf_exp)
        · rw [max_eq_left (pow_le_pow_left₀ (by positivity) hmax_a ℓ)] at hmom_bd
          have hθ_ge : μ * (1 + ε') ≤ θ := by
            have hCε' : C * ε' ≤ ε₁ / 2 :=
              (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans_eq
                (by field_simp [hC.ne'])
            have h1 : μ * ε' ≤ (ε₁ / 2) * t ^ k * N ^ r := by
              calc μ * ε' ≤ (C * t ^ k * N ^ r) * ε' :=
                    mul_le_mul_of_nonneg_right hμ_le hε'_pos.le
                _ = (C * ε') * t ^ k * N ^ r := by ring
                _ ≤ (ε₁ / 2) * t ^ k * N ^ r := by gcongr
            linarith [hθ_eq, h1]
          have hε'1 : ε' ≤ 1 := (min_le_left _ _).trans (by linarith)
          have hratio : (μ * (1 + ε' / 2)) / θ ≤ 1 - ε' / 4 := by
            rw [div_le_iff₀ hθ_pos]
            have h1 : 1 + ε' / 2 ≤ (1 - ε' / 4) * (1 + ε') := by
              have hsq : 0 ≤ ε' * (1 - ε') := mul_nonneg hε'_pos.le (by linarith); linarith
            calc μ * (1 + ε' / 2) ≤ μ * ((1 - ε' / 4) * (1 + ε')) :=
                  mul_le_mul_of_nonneg_left h1 hμ0
              _ = (1 - ε' / 4) * (μ * (1 + ε')) := by ring
              _ ≤ (1 - ε' / 4) * θ := mul_le_mul_of_nonneg_left hθ_ge (by linarith)
          have hratio_exp : (μ * (1 + ε' / 2)) ^ ℓ / θ ^ ℓ ≤ Real.exp (-c_up * X) := by
            have h1 : 1 - ε' / 4 ≤ Real.exp (-ε' / 4) := by
              linarith [Real.add_one_le_exp (-ε' / 4)]
            rw [← div_pow]; refine (pow_le_pow_left₀ (by positivity) (hratio.trans h1) ℓ).trans ?_
            rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
            have ha : c_up * X ≤ (ε' / 4) * ((c_mom / 2) * X) :=
              (mul_le_mul_of_nonneg_right (min_le_left _ _) hX_pos.le).trans_eq (by ring)
            have hb : (ε' / 4) * ((c_mom / 2) * X) ≤ (ε' / 4) * ℓ :=
              mul_le_mul_of_nonneg_left hℓ_ge (by positivity)
            linarith
          exact (hprob_le.trans (div_le_div_of_nonneg_right hmom_bd
            (pow_nonneg hθ_pos.le ℓ))).trans hratio_exp
      have hber_E : (setBer((Set.univ : Set V), s)).real E ≤ Real.exp (-c * X) := by
        have h_union := (measureReal_mono hE_sub (measure_ne_top _ _)).trans
          (measureReal_union_le E_low E_up (μ := setBer((Set.univ : Set V), s)))
        have hc₁_low : Real.exp (-c_low * X) ≤ Real.exp (-c₁ * X) :=
          Real.exp_le_exp.mpr (by nlinarith [min_le_left c_low c_up, hX_pos])
        have hc₁_up : Real.exp (-c_up * X) ≤ Real.exp (-c₁ * X) :=
          Real.exp_le_exp.mpr (by nlinarith [min_le_right c_low c_up, hX_pos])
        have htwo_exp : 2 * Real.exp (-c₁ * X) ≤ Real.exp (-c * X) := by
          have hlog : Real.log 2 ≤ (c₁ / 2) * X :=
            (by have := (div_le_iff₀' hc₁).mp hK_exp; linarith : Real.log 2 ≤ (c₁ / 2) * K).trans
              (mul_le_mul_of_nonneg_left hK_lt.le (by positivity))
          have hle_c : c * X ≤ (c₁ / 2) * X :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hX_pos.le
          have h2 : Real.exp (Real.log 2 + -c₁ * X) ≤ Real.exp (-c * X) :=
            Real.exp_le_exp.mpr (by linarith)
          simpa [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)] using h2
        linarith
      exact hbin_inv.trans (mul_le_mul_of_nonneg_left (by simpa [X, mul_assoc] using hber_E)
        (by positivity))

end UniformSubsetLDP

/-! ### 4. Link-Shadow Large Deviations (`cor:link`) -/

section LinkShadowLDP

private lemma uniformOrderingMeasure_link_shadow_le {k r : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) {t : ℝ} (ht1 : t ≤ 1)
    {m i j : ℕ} (him : i ≤ m) (hm : (m : ℝ) ≤ t * Fintype.card V) (ε : ℝ) (x : V) :
    (uniformOrderingMeasure V).real {ω : VertexOrdering V |
        x ∉ orderingPrefix ω (i - 1) ∧
          ε * t ^ j * (Fintype.card V : ℝ) ^ (r - 1) <
            |((H.link x).shadow j).uniformDev (i - 1)
              {y : {y : V // y ≠ x} | y.1 ∈ orderingPrefix ω (i - 1)}|} ≤
      (uniformSubsetMeasure {y : V // y ≠ x} (i - 1)).real {S' : Set {y : V // y ≠ x} |
        ε * t ^ j * (Fintype.card V : ℝ) ^ (r - 1) <
          |((H.link x).shadow j).uniformDev (i - 1) S'|} := by
  classical
  let V' := {y : V // y ≠ x}
  have hV' : Fintype.card V' = Fintype.card V - 1 := by simp [V', Fintype.card_subtype_compl]
  have hi_le_pred : i - 1 ≤ Fintype.card V - 1 := by
    have h1 : (i : ℝ) ≤ Fintype.card V :=
      ((Nat.cast_le.mpr him).trans hm).trans (mul_le_of_le_one_left (Nat.cast_nonneg _) ht1)
    have h2 : i ≤ Fintype.card V := by exact_mod_cast h1
    omega
  let E : Set (Set V) := {S : Set V | x ∉ S ∧
    ε * t ^ j * (Fintype.card V : ℝ) ^ (r - 1) <
      |((H.link x).shadow j).uniformDev (i - 1) ((Subtype.val : V' → V) ⁻¹' S)|}
  let E' : Set (Set V') := {S' : Set V' |
    ε * t ^ j * (Fintype.card V : ℝ) ^ (r - 1) < |((H.link x).shadow j).uniformDev (i - 1) S'|}
  have hmap_eq : (uniformOrderingMeasure V).real
      ((fun ω : VertexOrdering V ↦ (orderingPrefix ω (i - 1) : Set V)) ⁻¹' E) =
      (uniformSubsetMeasure V (i - 1)).real E := by
    simp only [measureReal_def]
    rw [← map_orderingPrefix_uniformOrderingMeasure (hi_le_pred.trans (Nat.sub_le _ _)),
      Measure.map_apply Measurable.of_discrete (measurableSet_of_finite_set E)]
  change (uniformOrderingMeasure V).real
      ((fun ω : VertexOrdering V ↦ (orderingPrefix ω (i - 1) : Set V)) ⁻¹' E) ≤ _
  rw [hmap_eq]
  let _ : MeasurableSingletonClass (Set V) := measurableSingletonClass_set
  let _ : MeasurableSingletonClass (Set V') := measurableSingletonClass_set
  rw [uniformSubsetMeasure_def, uniformSubsetMeasure_def, measureReal_def, measureReal_def,
    TauCeti.Probability.uniformOn_toReal, TauCeti.Probability.uniformOn_toReal]
  have himg : ∀ S : Set V, x ∉ S →
      (Subtype.val : V' → V) '' ((Subtype.val : V' → V) ⁻¹' S) = S := fun S hxS ↦ by
    ext z; simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨fun hzx ↦ hxS (hzx ▸ hz), hz⟩⟩
  have hnum_eq : Nat.card {S : Set V // S ∈ {S : Set V | S.ncard = i - 1} ∩ E} =
      Nat.card {S' : Set V' // S' ∈ {S' : Set V' | S'.ncard = i - 1} ∩ E'} := by
    refine Nat.card_congr ⟨fun S ↦ ⟨(Subtype.val : V' → V) ⁻¹' S.1, ?_⟩,
      fun S' ↦ ⟨(Subtype.val : V' → V) '' S'.1, ?_⟩,
      fun S ↦ Subtype.ext (himg S.1 S.2.2.1),
      fun S' ↦ Subtype.ext (Set.preimage_image_eq S'.1 Subtype.val_injective)⟩
    · obtain ⟨hSc, hxS, hdev⟩ := S.2
      refine ⟨?_, hdev⟩
      dsimp only [Set.mem_ofPred_eq]
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg S.1 hxS]; exact hSc
    · obtain ⟨hS'c, hdev⟩ := S'.2
      have hpre := Set.preimage_image_eq S'.1 Subtype.val_injective
      refine ⟨(Set.ncard_image_of_injective S'.1 Subtype.val_injective).trans hS'c,
        by rintro ⟨y, _, hy⟩; exact y.2 hy, ?_⟩
      dsimp only [E', Set.mem_ofPred_eq] at hdev ⊢; rwa [hpre]
  have hden_V : Nat.card {S : Set V // S ∈ {S : Set V | S.ncard = i - 1}} =
      (Fintype.card V).choose (i - 1) := by
    rw [Nat.card_eq_fintype_card, Set.fintypeCard_eq_ncard]
    simpa using Set.ncard_powerset_ncard (Set.finite_univ (α := V)) (i - 1)
  have hden_V' : Nat.card {S' : Set V' // S' ∈ {S' : Set V' | S'.ncard = i - 1}} =
      (Fintype.card V').choose (i - 1) := by
    rw [Nat.card_eq_fintype_card, Set.fintypeCard_eq_ncard]
    simpa using Set.ncard_powerset_ncard (Set.finite_univ (α := V')) (i - 1)
  rw [hnum_eq, hden_V, hden_V', hV']
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (Nat.cast_pos.mpr (Nat.choose_pos hi_le_pred))
    (Nat.cast_le.mpr (Nat.choose_le_choose (i - 1) (Nat.sub_le _ _)))

/-- **Link-shadow large deviations** (`cor:link`, Section 3). -/
theorem link_shadow_large_deviation {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) {C ε : ℝ}
    (hC : 0 < C) (hε : 0 < ε) :
    ∃ c > 0, ∀ {V : Type*} [Fintype V] (H : WeightedUniformHypergraph k V)
      (_hmax : H.maxSetDegree r ≤ C) {t : ℝ}
      (_ht0 : (Fintype.card V : ℝ) ^ (-((r : ℝ) - 1) / ((k : ℝ) - 1)) ≤ t) (_ht1 : t ≤ 1)
      {m : ℕ} (_hm : (m : ℝ) ≤ t * Fintype.card V),
      (uniformOrderingMeasure V).real
          {ω : VertexOrdering V | ∃ i ∈ Finset.Icc 1 m, ∃ j ∈ Finset.Icc 1 (k - 1), ∃ x : V,
            x ∉ orderingPrefix ω (i - 1) ∧
              ε * t ^ j * (Fintype.card V : ℝ) ^ (r - 1) <
                |((H.link x).shadow j).uniformDev (i - 1)
                  {y : {y : V // y ≠ x} | y.1 ∈ orderingPrefix ω (i - 1)}|} ≤
        2 * k * (Fintype.card V : ℝ) ^ 3 *
          Real.exp (-c * t ^ (((k : ℝ) - 1) / ((r : ℝ) - 1)) * Fintype.card V) := by
  classical
  have hC2 : 0 < C * 2 ^ k := by positivity
  let c_raw : ℕ → ℝ := fun j ↦
    if hj : j ∈ Finset.Icc 1 (k - 1) then
      if hrj : r - 1 ≤ j then
        (large_deviation_uniformSubset (k := j) (r := r - 1) (by omega) hrj hC2 hε).choose / 2
      else
        (large_deviation_uniformSubset (k := j) (r := j)
          (Finset.mem_Icc.mp hj).1 le_rfl hC2 hε).choose / 2
    else 1
  have hc_raw_pos : ∀ j ∈ Finset.Icc 1 (k - 1), 0 < c_raw j := fun j hj ↦ by
    dsimp only [c_raw]; rw [dite_eq_left hj]
    split_ifs with hrj
    · exact half_pos (large_deviation_uniformSubset (k := j) (r := r - 1)
        (by omega) hrj hC2 hε).choose_spec.1
    · exact half_pos (large_deviation_uniformSubset (k := j) (r := j)
        (Finset.mem_Icc.mp hj).1 le_rfl hC2 hε).choose_spec.1
  have hne : (Finset.Icc 1 (k - 1)).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  set c : ℝ := min (Real.log 2) ((Finset.Icc 1 (k - 1)).inf' hne c_raw)
  have hc_pos : 0 < c :=
    lt_min (Real.log_pos (by norm_num)) ((Finset.lt_inf'_iff hne).mpr hc_raw_pos)
  refine ⟨c, hc_pos, fun {V} _ H hmax {t} ht0 ht1 {m} hm ↦ ?_⟩
  set N : ℝ := (Fintype.card V : ℝ)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hr.trans hrk
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hrkR : (r : ℝ) ≤ k := Nat.cast_le.mpr hrk
  rcases Nat.lt_or_ge (Fintype.card V) 2 with hV_lt2 | hV2
  · rcases Nat.eq_zero_or_pos (Fintype.card V) with hV0 | hV1
    · have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp hV0
      have hset0 : {ω : VertexOrdering V | ∃ i ∈ Finset.Icc 1 m, ∃ j ∈ Finset.Icc 1 (k - 1),
          ∃ x : V, x ∉ orderingPrefix ω (i - 1) ∧
            ε * t ^ j * N ^ (r - 1) <
              |((H.link x).shadow j).uniformDev (i - 1)
                {y : {y : V // y ≠ x} | y.1 ∈ orderingPrefix ω (i - 1)}|} = ∅ := by
        ext ω; simp
      rw [hset0, measureReal_empty]; positivity
    · have hV_eq1 : Fintype.card V = 1 := by omega
      have hN1 : N = 1 := by simp [N, hV_eq1]
      have ht_eq1 : t = 1 := le_antisymm ht1 (by
        have h1 : N ^ (-((r : ℝ) - 1) / ((k : ℝ) - 1)) = 1 := by rw [hN1, Real.one_rpow]
        linarith)
      have hexp : 1 / 2 ≤ Real.exp (-c) := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (Real.exp_pos _)
          ((Real.exp_le_exp.mpr (min_le_left _ _)).trans_eq (Real.exp_log (by norm_num)))
      calc (uniformOrderingMeasure V).real _
          ≤ (uniformOrderingMeasure V).real Set.univ :=
            measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)
        _ = 1 := probReal_univ
        _ ≤ 2 * k * N ^ 3 * Real.exp (-c * t ^ (((k : ℝ) - 1) / ((r : ℝ) - 1)) * N) := by
            simp only [ht_eq1, hN1, Real.one_rpow, one_pow, mul_one]
            nlinarith only [hk2, hexp]
  · have hN_pos : 0 < N := Nat.cast_pos.mpr (by omega)
    have hN1 : 1 ≤ N := by dsimp only [N]; exact_mod_cast (by omega : 1 ≤ Fintype.card V)
    have ht_pos : 0 < t := lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos _) ht0
    let S_idx : Finset (ℕ × ℕ × V) :=
      Finset.Icc 1 m ×ˢ Finset.Icc 1 (k - 1) ×ˢ (Finset.univ : Finset V)
    let ev : ℕ × ℕ × V → Set (VertexOrdering V) := fun p ↦
      {ω : VertexOrdering V | p.2.2 ∉ orderingPrefix ω (p.1 - 1) ∧
        ε * t ^ p.2.1 * N ^ (r - 1) <
          |((H.link p.2.2).shadow p.2.1).uniformDev (p.1 - 1)
            {y : {y : V // y ≠ p.2.2} | y.1 ∈ orderingPrefix ω (p.1 - 1)}|}
    have hsub : {ω : VertexOrdering V | ∃ i ∈ Finset.Icc 1 m, ∃ j ∈ Finset.Icc 1 (k - 1),
        ∃ x : V, x ∉ orderingPrefix ω (i - 1) ∧
          ε * t ^ j * N ^ (r - 1) <
            |((H.link x).shadow j).uniformDev (i - 1)
              {y : {y : V // y ≠ x} | y.1 ∈ orderingPrefix ω (i - 1)}|} ⊆
        ⋃ p ∈ S_idx, ev p := by
      rintro ω ⟨i, hi, j, hj, x, hx1, hx2⟩
      exact Set.mem_iUnion₂.mpr ⟨(i, j, x),
        Finset.mem_product.mpr ⟨hi, Finset.mem_product.mpr ⟨hj, Finset.mem_univ x⟩⟩, ⟨hx1, hx2⟩⟩
    have hterm : ∀ p ∈ S_idx, (uniformOrderingMeasure V).real (ev p) ≤
        2 * N * Real.exp (-c * t ^ (((k : ℝ) - 1) / ((r : ℝ) - 1)) * N) := by
      rintro ⟨i, j, x⟩ hp
      simp only [S_idx, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true] at hp
      rcases hp with ⟨⟨hi1, him⟩, ⟨hj1, hjk⟩⟩
      have hj_mem : j ∈ Finset.Icc 1 (k - 1) := Finset.mem_Icc.mpr ⟨hj1, hjk⟩
      have hev_le := uniformOrderingMeasure_link_shadow_le (r := r) (j := j) H ht1 him hm ε x
      let V' := {y : V // y ≠ x}
      have hV' : Fintype.card V' = Fintype.card V - 1 := by simp [V', Fintype.card_subtype_compl]
      have hV'_pos : 1 ≤ Fintype.card V' := by omega
      set N' : ℝ := (Fintype.card V' : ℝ)
      have hN'_eq : N' = N - 1 := by
        dsimp only [N', N]; rw [hV', Nat.cast_sub (by omega : 1 ≤ Fintype.card V)]; simp
      have hN'_half : N / 2 ≤ N' := by
        have : (2 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hV2
        linarith [hN'_eq]
      have hN'_le : N' ≤ N := by linarith [hN'_eq]
      have hN'_pos : 0 < N' := by linarith
      have hi_pred : ((i - 1 : ℕ) : ℝ) ≤ t * N' := by
        have hi_le_tN : (i : ℝ) ≤ t * N := (Nat.cast_le.mpr him).trans hm
        rw [Nat.cast_sub hi1, Nat.cast_one, hN'_eq]; nlinarith
      have hi_le_V' : i - 1 ≤ Fintype.card V' := by
        have h1 : ((i - 1 : ℕ) : ℝ) ≤ N' := hi_pred.trans (mul_le_of_le_one_left hN'_pos.le ht1)
        dsimp only [N'] at h1; exact_mod_cast h1
      have _ : IsProbabilityMeasure (uniformSubsetMeasure V' (i - 1)) :=
        isProbabilityMeasure_uniformSubsetMeasure hi_le_V'
      have hc_le_raw : c ≤ c_raw j := (min_le_right _ _).trans (Finset.inf'_le c_raw hj_mem)
      have hcond_t : ∀ r' k' : ℕ, 1 ≤ r' → r' ≤ k' →
          ((r : ℝ) - 1) / ((k : ℝ) - 1) ≤ (r' : ℝ) / k' →
          (1 / 2 : ℝ) * N' ^ (-(r' : ℝ) / k') ≤ t := fun r' k' hr' hrk' hcomp ↦ by
        set α : ℝ := (r' : ℝ) / k'; set β : ℝ := ((r : ℝ) - 1) / ((k : ℝ) - 1)
        have hα0 : 0 ≤ α := by positivity
        have hα1 : α ≤ 1 :=
          (div_le_one (Nat.cast_pos.mpr (hr'.trans hrk'))).mpr (Nat.cast_le.mpr hrk')
        have hN'_pow : N' ^ (-α) ≤ (N / 2) ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos (half_pos hN_pos) hN'_half (by linarith)
        have hdiv_pow : (N / 2) ^ (-α) = (2 : ℝ) ^ α * N ^ (-α) := by
          rw [Real.div_rpow hN_pos.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
            div_inv_eq_mul, mul_comm]
        have h2_pow : (2 : ℝ) ^ α ≤ 2 := by
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα1
        have hN_pow : N ^ (-α) ≤ N ^ (-β) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        have h_beta : N ^ (-β) ≤ t := by
          rw [show -β = -((r : ℝ) - 1) / ((k : ℝ) - 1) by dsimp only [β]; ring]; exact ht0
        calc (1 / 2 : ℝ) * N' ^ (-(r' : ℝ) / k') = (1 / 2 : ℝ) * N' ^ (-α) := by simp [α, neg_div]
          _ ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ α * N ^ (-α)) := by gcongr; exact hN'_pow.trans_eq hdiv_pow
          _ = ((1 / 2 : ℝ) * (2 : ℝ) ^ α) * N ^ (-α) := by ring
          _ ≤ ((1 / 2 : ℝ) * 2) * N ^ (-β) := mul_le_mul
              (mul_le_mul_of_nonneg_left h2_pow (by norm_num)) hN_pow
              (Real.rpow_nonneg hN_pos.le _) (by norm_num)
          _ ≤ t := by simpa using h_beta
      have hexp_wrap : ∀ c_sub exp_sub : ℝ, 0 ≤ c_sub → c ≤ c_sub / 2 →
          t ^ (((k : ℝ) - 1) / ((r : ℝ) - 1)) ≤ t ^ exp_sub →
          -c_sub * t ^ exp_sub * N' ≤ -c * t ^ (((k : ℝ) - 1) / ((r : ℝ) - 1)) * N := by
        intro c_sub exp_sub hc_nn hch htexp
        have h1 : c * t ^ (((k : ℝ) - 1) / ((r : ℝ) - 1)) * N ≤ (c_sub / 2) * t ^ exp_sub * N :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hch htexp (Real.rpow_pos_of_pos ht_pos _).le (by linarith)) hN_pos.le
        have h2 : (c_sub / 2) * t ^ exp_sub * N ≤ c_sub * t ^ exp_sub * N' := by
          nlinarith [mul_nonneg hc_nn (Real.rpow_pos_of_pos ht_pos exp_sub).le]
        linarith
      have hj_le_km1 : (j : ℝ) ≤ (k : ℝ) - 1 := by
        have h : (j : ℝ) ≤ (k - 1 : ℕ) := Nat.cast_le.mpr hjk
        rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at h
      by_cases hrj : r - 1 ≤ j
      · have hcomp : ((r : ℝ) - 1) / ((k : ℝ) - 1) ≤ ((r - 1 : ℕ) : ℝ) / j := by
          rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
          exact div_le_div_of_nonneg_left (by linarith) (Nat.cast_pos.mpr hj1) hj_le_km1
        have hc_spec := (large_deviation_uniformSubset (k := j) (r := r - 1)
          (by omega) hrj hC2 hε).choose_spec
        set c_I : ℝ := (large_deviation_uniformSubset (k := j) (r := r - 1)
          (by omega) hrj hC2 hε).choose
        have hc_I_eq : c_raw j = c_I / 2 := by
          dsimp only [c_raw]; rw [dite_eq_left hj_mem, dite_eq_left hrj]
        have hbd := hc_spec.2 hV'_pos ((H.link x).shadow j)
          (H.link_shadow_maxSetDegree_pred_le (by omega) hrj hmax x)
          (hcond_t (r - 1) j (by omega) hrj hcomp) ht1 hi_pred
        have hev_sub : {S' : Set V' | ε * t ^ j * N ^ (r - 1) <
              |((H.link x).shadow j).uniformDev (i - 1) S'|} ⊆
            {S' : Set V' | ε * t ^ j * N' ^ (r - 1) ≤
              |((H.link x).shadow j).uniformDev (i - 1) S'|} := fun S' hS' ↦ by
          simp only [Set.mem_ofPred_eq] at hS' ⊢
          exact (by gcongr : ε * t ^ j * N' ^ (r - 1) ≤ ε * t ^ j * N ^ (r - 1)).trans hS'.le
        have htj_ge : t ^ (((k : ℝ) - 1) / ((r : ℝ) - 1)) ≤ t ^ ((j : ℝ) / (r - 1 : ℕ)) := by
          refine Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 ?_
          rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
          exact div_le_div_of_nonneg_right hj_le_km1 (by linarith)
        have hexp_le := hexp_wrap c_I ((j : ℝ) / (r - 1 : ℕ)) hc_spec.1.le
          (hc_le_raw.trans_eq hc_I_eq) htj_ge
        exact hev_le.trans ((measureReal_mono hev_sub (measure_ne_top _ _)).trans
          (hbd.trans (mul_le_mul (by linarith) (Real.exp_le_exp.mpr hexp_le)
            (Real.exp_pos _).le (by positivity))))
      · have hjr : j + 1 ≤ r := by omega
        have hcomp : ((r : ℝ) - 1) / ((k : ℝ) - 1) ≤ (j : ℝ) / j := by
          rw [div_self (Nat.cast_ne_zero.mpr (by omega)), div_le_one (by linarith)]; linarith
        have hc_spec :=
          (large_deviation_uniformSubset (k := j) (r := j) hj1 le_rfl hC2 hε).choose_spec
        set c_II : ℝ :=
          (large_deviation_uniformSubset (k := j) (r := j) hj1 le_rfl hC2 hε).choose
        have hc_II_eq : c_raw j = c_II / 2 := by
          dsimp only [c_raw]; rw [dite_eq_left hj_mem, dite_eq_right hrj]
        set scale_fac : ℝ := (N ^ (r - j - 1))⁻¹
        have hscale_pos : 0 < scale_fac := inv_pos.mpr (pow_pos hN_pos _)
        set H' : WeightedUniformHypergraph j V' :=
          ((H.link x).shadow j).scale scale_fac hscale_pos.le
        have hmax_sub : H'.maxSetDegree j ≤ C * 2 ^ k := by
          rw [WeightedUniformHypergraph.scale_maxSetDegree]
          have hdeg := H.link_shadow_maxSetDegree_self_le hjr hrk hmax x
          rw [show (Fintype.card V : ℝ) = N from rfl] at hdeg
          calc scale_fac * ((H.link x).shadow j).maxSetDegree j
              ≤ scale_fac * (C * 2 ^ k * N ^ (r - j - 1)) :=
                mul_le_mul_of_nonneg_left hdeg hscale_pos.le
            _ = C * 2 ^ k := by
                dsimp only [scale_fac]; field_simp [(pow_pos hN_pos (r - j - 1)).ne']
        have hbd := hc_spec.2 hV'_pos H' hmax_sub (hcond_t j j hj1 le_rfl hcomp) ht1 hi_pred
        have hev_sub : {S' : Set V' | ε * t ^ j * N ^ (r - 1) <
              |((H.link x).shadow j).uniformDev (i - 1) S'|} ⊆
            {S' : Set V' | ε * t ^ j * N' ^ j ≤ |H'.uniformDev (i - 1) S'|} := fun S' hS' ↦ by
          simp only [Set.mem_ofPred_eq, H', WeightedUniformHypergraph.scale_uniformDev,
            abs_mul, abs_of_pos hscale_pos] at hS' ⊢
          have hpow_le : ε * t ^ j * N' ^ j ≤ ε * t ^ j * N ^ j := by gcongr
          have hmul := mul_lt_mul_of_pos_left hS' hscale_pos
          have hsimpl : scale_fac * (ε * t ^ j * N ^ (r - 1)) = ε * t ^ j * N ^ j := by
            rw [show r - 1 = (r - j - 1) + j by omega, pow_add]; dsimp only [scale_fac]
            field_simp [(pow_pos hN_pos (r - j - 1)).ne']
          linarith
        have htj_ge : t ^ (((k : ℝ) - 1) / ((r : ℝ) - 1)) ≤ t ^ ((j : ℝ) / j) := by
          rw [div_self (Nat.cast_ne_zero.mpr (by omega))]
          exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 ((le_div_iff₀ (by linarith)).mpr
            (by linarith))
        have hexp_le := hexp_wrap c_II ((j : ℝ) / j) hc_spec.1.le
          (hc_le_raw.trans_eq hc_II_eq) htj_ge
        exact hev_le.trans ((measureReal_mono hev_sub (measure_ne_top _ _)).trans
          (hbd.trans (mul_le_mul (by linarith) (Real.exp_le_exp.mpr hexp_le)
            (Real.exp_pos _).le (by positivity))))
    have hcard_S : (#S_idx : ℝ) ≤ k * N ^ 2 := by
      have hm_le_N : m ≤ Fintype.card V := by
        have h1 : (m : ℝ) ≤ N := hm.trans (mul_le_of_le_one_left hN_pos.le ht1)
        dsimp only [N] at h1; exact_mod_cast h1
      have hc_nat : #S_idx ≤ k * Fintype.card V ^ 2 := by
        simp only [S_idx, Finset.card_product, Finset.card_univ, Nat.card_Icc]
        calc (m + 1 - 1) * ((k - 1 + 1 - 1) * Fintype.card V)
            ≤ Fintype.card V * (k * Fintype.card V) :=
              Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
          _ = k * Fintype.card V ^ 2 := by ring
      dsimp only [N]; exact_mod_cast hc_nat
    calc (uniformOrderingMeasure V).real {ω : VertexOrdering V | ∃ i ∈ Finset.Icc 1 m,
            ∃ j ∈ Finset.Icc 1 (k - 1), ∃ x : V, x ∉ orderingPrefix ω (i - 1) ∧
              ε * t ^ j * N ^ (r - 1) < |((H.link x).shadow j).uniformDev (i - 1)
                {y : {y : V // y ≠ x} | y.1 ∈ orderingPrefix ω (i - 1)}|}
        ≤ (uniformOrderingMeasure V).real (⋃ p ∈ S_idx, ev p) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ p ∈ S_idx, (uniformOrderingMeasure V).real (ev p) :=
          MeasureTheory.measureReal_biUnion_finset_le S_idx ev
      _ ≤ ∑ _p ∈ S_idx, (2 * N * Real.exp (-c * t ^ (((k : ℝ) - 1) / ((r : ℝ) - 1)) * N)) :=
          Finset.sum_le_sum hterm
      _ = (#S_idx : ℝ) * (2 * N * Real.exp (-c * t ^ (((k : ℝ) - 1) / ((r : ℝ) - 1)) * N)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k * N ^ 2) * (2 * N * Real.exp (-c * t ^ (((k : ℝ) - 1) / ((r : ℝ) - 1)) * N)) :=
          mul_le_mul_of_nonneg_right hcard_S (by positivity)
      _ = 2 * k * N ^ 3 * Real.exp (-c * t ^ (((k : ℝ) - 1) / ((r : ℝ) - 1)) * N) := by ring

end LinkShadowLDP

end Papers.arxiv_2012_09280
