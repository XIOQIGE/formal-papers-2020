module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marshall Ball, Elette Boyle, Akshay Degwekar,
   Apoorvaa Deshpande, Alon Rosen, Vinod Vaikuntanathan, and Prashant Nalini Vasudevan,
   "Cryptography from information loss", lipics-itcs-2020-81, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2020.81. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Pseudoentropy.Masking
public import CslibFrontier.Languages.Probabilistic.UniformNat
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.Minimax
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Uniform Hardcore Masking and Clipped Predictors

This module proves the finite non-uniform hardcore masking and clipped-predictor theorem used in
`OWFToHardness.lean` to derive two-sided average-case hardness from any non-uniform one-way
function (Lemma 4 `⇐`).

## Main definitions

* `testBias`: signed integer bias `1_{T(o, true)} - 1_{T(o, false)} ∈ {-1, 0, 1}` of a deterministic
  single-sample distinguisher `T : O → Bool → Bool`.
* `pairBias`: signed agreement bias `(±1) * testBias T (obs x) ∈ {-1, 0, 1}` on a latent sample.
* `clippedCoinNum`: dyadic coin numerator for the clipped average predictor `(K + clip_K s) / (2K)`.

## Main results

* `exists_clipped_predictor_of_no_hardcore_mask`: via von Neumann minimax and Hoeffding subsampling,
  if no density-`k/|X|` soft mask reduces every test's weighted bias below `γ`, then `t` tests
  with a single integer clipping threshold `K ∈ [1, t]` achieve signed correlation at least
  `1 - k / |X| - 2 / dyadicSize B`.
* `exists_hybrid_test_bias_ge`: finite `q`-step hybrid averaging lemma reducing any distinguishing
  gap between `q` real samples and `q` masked samples to a single deterministic coordinate test.
-/

open scoped BigOperators ENNReal NNReal
open Cslib Cslib.Probability Cslib.ProbComp Cslib.Crypto.Pseudoentropy

public section

namespace Papers.lipics_itcs_2020_81

/-! ### Signed test bias and clipped dyadic predictors -/

/-- Signed integer bias `1_{T(o, true)} - 1_{T(o, false)} ∈ {-1, 0, 1}` of a deterministic test. -/
@[expose] def testBias {O : Type*} (T : O → Bool → Bool) (o : O) : ℤ :=
  (if T o true then 1 else 0) - (if T o false then 1 else 0)

/-- Signed agreement bias of a deterministic test `T` on latent point `x` with observation `obs x`
and hidden bit `bit x`. -/
@[expose] def pairBias {X O : Type*} (T : O → Bool → Bool) (obs : X → O) (bit : X → Bool)
    (x : X) : ℤ :=
  (if bit x then 1 else -1) * testBias T (obs x)

/-- `testBias` takes values in `{-1, 0, 1}`. -/
theorem abs_testBias_le_one {O : Type*} (T : O → Bool → Bool) (o : O) :
    |(testBias T o : ℝ)| ≤ 1 := by
  dsimp only [testBias]
  cases T o true <;> cases T o false <;> norm_num

/-- `pairBias` takes values in `{-1, 0, 1}`. -/
theorem abs_pairBias_le_one {X O : Type*} (T : O → Bool → Bool) (obs : X → O) (bit : X → Bool)
    (x : X) : |(pairBias T obs bit x : ℝ)| ≤ 1 := by
  dsimp only [pairBias]
  cases bit x
  · simp [abs_testBias_le_one]
  · simp [abs_testBias_le_one]

/-- Dyadic coin numerator approximating `(K + clip_{[-K, K]}(s)) / (2 * K)` on grid
`dyadicSize B`. -/
@[expose] def clippedCoinNum (K B : ℕ) (s : ℤ) : ℕ :=
  ((max (-(K : ℤ)) (min (K : ℤ) s) + (K : ℤ)).toNat * dyadicSize B) / (2 * K)

/-- `clippedCoinNum K B s` is always at most `dyadicSize B`. -/
theorem clippedCoinNum_le_dyadicSize {K B : ℕ} (hK : 0 < K) (s : ℤ) :
    clippedCoinNum K B s ≤ dyadicSize B := by
  dsimp only [clippedCoinNum]
  have hle : max (-(K : ℤ)) (min (K : ℤ) s) + (K : ℤ) ≤ 2 * (K : ℤ) := by
    have h1 : min (K : ℤ) s ≤ (K : ℤ) := min_le_left _ _
    have h2 : max (-(K : ℤ)) (min (K : ℤ) s) ≤ (K : ℤ) := max_le (by omega) h1
    omega
  have hnat : (max (-(K : ℤ)) (min (K : ℤ) s) + (K : ℤ)).toNat ≤ 2 * K := by omega
  have hmul : (max (-(K : ℤ)) (min (K : ℤ) s) + (K : ℤ)).toNat * dyadicSize B ≤
      (2 * K) * dyadicSize B := Nat.mul_le_mul_right _ hnat
  exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega)

/-- The exact dyadic coin with numerator `clippedCoinNum K B s` has signed bias within
`2 / dyadicSize B` of `clip_{[-K, K]}(s) / K`. -/
theorem abs_dyadicCoin_bias_sub_clip_le {K B : ℕ} (hK : 0 < K) (s : ℤ) :
    |(2 * (ProbComp.eval (sampleDyadicCoin B (clippedCoinNum K B s)) true).toReal - 1) -
      ((max (-(K : ℤ)) (min (K : ℤ) s) : ℤ) : ℝ) / (K : ℝ)| ≤
      2 / (dyadicSize B : ℝ) := by
  rw [eval_sampleDyadicCoin_true_toReal, min_eq_right (clippedCoinNum_le_dyadicSize hK s)]
  set c : ℤ := max (-(K : ℤ)) (min (K : ℤ) s)
  have hc_ge : -(K : ℤ) ≤ c := le_max_left _ _
  have hc_le : c ≤ (K : ℤ) := max_le (by omega) (min_le_left _ _)
  set numNat : ℕ := (c + (K : ℤ)).toNat
  have hnum_cast : (numNat : ℝ) = (c : ℝ) + (K : ℝ) := by
    have : (numNat : ℤ) = c + (K : ℤ) := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  set D : ℕ := dyadicSize B
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast dyadicSize_pos B
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hdiv_le : ((numNat * D / (2 * K) : ℕ) : ℝ) ≤ (numNat : ℝ) * (D : ℝ) / (2 * (K : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hnat := Nat.div_mul_le_self (numNat * D) (2 * K)
    exact_mod_cast hnat
  have hdiv_gt : (numNat : ℝ) * (D : ℝ) / (2 * (K : ℝ)) - 1 < ((numNat * D / (2 * K) : ℕ) : ℝ) := by
    have hmod : numNat * D < (numNat * D / (2 * K) + 1) * (2 * K) := by
      have h1 := Nat.div_add_mod (numNat * D) (2 * K)
      have h2 := Nat.mod_lt (numNat * D) (show 0 < 2 * K by omega)
      nlinarith
    have hmodR : (numNat : ℝ) * (D : ℝ) <
        (((numNat * D / (2 * K) : ℕ) : ℝ) + 1) * (2 * (K : ℝ)) := by
      exact_mod_cast hmod
    have hlt := (div_lt_iff₀ (show (0 : ℝ) < 2 * (K : ℝ) by positivity)).mpr hmodR
    linarith
  have hdiff : |(↑(clippedCoinNum K B s) : ℝ) / (D : ℝ) - (numNat : ℝ) / (2 * (K : ℝ))| ≤
      1 / (D : ℝ) := by
    dsimp only [clippedCoinNum]
    have heq1 : (numNat : ℝ) * (D : ℝ) / (2 * (K : ℝ)) / (D : ℝ) =
      (numNat : ℝ) / (2 * (K : ℝ)) := by
      field_simp [hD_pos.ne', hK_pos.ne']
    rw [abs_le]
    constructor
    · have h1 := div_le_div_of_nonneg_right hdiv_gt.le hD_pos.le
      rw [sub_div, heq1] at h1
      linarith
    · have h2 := div_le_div_of_nonneg_right hdiv_le hD_pos.le
      rw [heq1] at h2
      have : (0 : ℝ) ≤ 1 / (D : ℝ) := by positivity
      linarith
  have halg : (2 * ((numNat : ℝ) / (2 * (K : ℝ))) - 1) = (c : ℝ) / (K : ℝ) := by
    rw [hnum_cast]; field_simp [hK_pos.ne']; ring
  have hrew : (2 * ((clippedCoinNum K B s : ℝ) / (D : ℝ)) - 1) - (c : ℝ) / (K : ℝ) =
      2 * ((clippedCoinNum K B s : ℝ) / (D : ℝ) - (numNat : ℝ) / (2 * (K : ℝ))) := by
    rw [← halg]; ring
  rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc 2 * |(clippedCoinNum K B s : ℝ) / (D : ℝ) - (numNat : ℝ) / (2 * (K : ℝ))|
      ≤ 2 * (1 / (D : ℝ)) := by gcongr
    _ = 2 / (D : ℝ) := by ring

/-! ### Selecting the `k` smallest elements of a finite type -/

private theorem exists_card_subset_le_compl {X : Type*} [Fintype X] (f : X → ℤ)
    {k : ℕ} (hk : k ≤ Fintype.card X) :
    ∃ S : Finset X, S.card = k ∧ ∀ x ∈ S, ∀ y ∉ S, f x ≤ f y := by
  classical
  induction k with
  | zero => exact ⟨∅, rfl, fun _ hx => False.elim (Finset.notMem_empty _ hx)⟩
  | succ k ih =>
    obtain ⟨S, hScard, hSle⟩ := ih (Nat.le_of_succ_le hk)
    have hcomp_ne : (Finset.univ \ S).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : Finset.univ ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ, hScard] at hle
      omega
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := (Finset.univ \ S).exists_min_image f hcomp_ne
    have hx₀_notS : x₀ ∉ S := (Finset.mem_sdiff.mp hx₀_mem).2
    refine ⟨insert x₀ S, by rw [Finset.card_insert_of_notMem hx₀_notS, hScard], ?_⟩
    intro x hx y hy
    have hy_notS : y ∉ S := fun h => hy (Finset.mem_insert_of_mem h)
    have hy_comp : y ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy_notS⟩
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact hx₀_min y hy_comp
    · exact hSle x hxS y hy_notS

/-! ### Main finite non-uniform hardcore masking and clipped predictor theorem -/

/-- **Finite Non-Uniform Hardcore Masking and Clipped Predictor Theorem**:
if no soft mask `m : X → [0, 1]` of density `k / |X|` forces every deterministic test `T w`
(`w : W`) to have weighted signed bias `< γ`, then for any sample count `t > 0` satisfying
`2 * |X| * exp (-t * (γ / 4)² / 2) < 1`, there exist `t` test indices `ws : Fin t → W` and an
integer clipping threshold `K ∈ [1, t]` such that the clipped dyadic predictor (with grid
`dyadicSize B`) achieves signed correlation at least `1 - k / |X| - 2 / dyadicSize B`. -/
theorem exists_clipped_predictor_of_no_hardcore_mask {X O W : Type*}
    [Fintype X] [Nonempty X] [Finite W] [Nonempty W]
    (obs : X → O) (bit : X → Bool) (T : W → O → Bool → Bool)
    {k t B : ℕ} {γ : ℝ} (hγ : 0 < γ) (hk1 : 1 ≤ k) (hkN : k ≤ Fintype.card X) (ht : 0 < t)
    (ht_hoeff : 2 * (Fintype.card X : ℝ) * Real.exp (-((t : ℝ) * (γ / 4) ^ 2) / 2) < 1)
    (hno : ∀ m : X → ℝ, (∀ x, 0 ≤ m x ∧ m x ≤ 1) →
      (Fintype.card X : ℝ)⁻¹ * ∑ x, m x = (k : ℝ) / (Fintype.card X : ℝ) →
      ∃ w : W, γ ≤ (Fintype.card X : ℝ)⁻¹ * ∑ x, m x * (pairBias (T w) obs bit x : ℝ)) :
    ∃ (ws : Fin t → W) (K : ℕ), 1 ≤ K ∧ K ≤ t ∧
      1 - (k : ℝ) / (Fintype.card X : ℝ) - 2 / (dyadicSize B : ℝ) ≤
        (Fintype.card X : ℝ)⁻¹ * ∑ x : X,
          let s : ℤ := ∑ j : Fin t, testBias (T (ws j)) (obs x)
          let pTrue : ℝ := (ProbComp.eval (sampleDyadicCoin B (clippedCoinNum K B s)) true).toReal
          if bit x then 2 * pTrue - 1 else 1 - 2 * pTrue := by
  classical
  let := Fintype.ofFinite W
  set N : ℕ := Fintype.card X
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Fintype.card_pos (α := X)
  -- Step 1: Von Neumann minimax over `W` (rows) and `k`-element subsets `J` (columns).
  let J := { S : Finset X // S.card = k }
  have hJ_ne : Nonempty J := by
    obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset X))
      (by simpa [N] using hkN)
    exact ⟨⟨S, hScard⟩⟩
  let M (w : W) (S : J) : ℝ :=
    -(N : ℝ)⁻¹ * ∑ x ∈ S.val, (pairBias (T w) obs bit x : ℝ)
  have hminimax_hyp : ∀ q : Convexity.StdSimplex ℝ J, ∃ w : W, ∑ S : J, q.weights S * M w S ≤
    -γ := by
    intro q
    let m (x : X) : ℝ := ∑ S : J, q.weights S * (if x ∈ S.val then (1 : ℝ) else 0)
    have hm_bounds : ∀ x, 0 ≤ m x ∧ m x ≤ 1 := by
      intro x
      constructor
      · exact Finset.sum_nonneg fun S _ =>
          mul_nonneg (q.weights_nonneg S) (by split_ifs <;> norm_num)
      · calc m x ≤ ∑ S : J, q.weights S * 1 :=
              Finset.sum_le_sum fun S _ =>
                mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (q.weights_nonneg S)
          _ = 1 := by
              simp only [mul_one]
              simp
    have hm_avg : (N : ℝ)⁻¹ * ∑ x, m x = (k : ℝ) / (N : ℝ) := by
      have hsum : ∑ x : X, m x = (k : ℝ) := by
        dsimp only [m]
        rw [Finset.sum_comm]
        have hinner : ∀ S : J, ∑ x : X, q.weights S * (if x ∈ S.val then (1 : ℝ) else 0) =
            q.weights S * (k : ℝ) := by
          intro S
          rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
            S.property, nsmul_eq_mul, mul_one]
        simp_rw [hinner, ← Finset.sum_mul]
        have htot : ∑ S : J, q.weights S = 1 := by simp
        rw [htot, one_mul]
      rw [hsum, div_eq_mul_inv, mul_comm]
    obtain ⟨w, hw⟩ := hno m hm_bounds hm_avg
    refine ⟨w, ?_⟩
    have hswap : ∑ S : J, q.weights S * M w S =
        -((N : ℝ)⁻¹ * ∑ x : X, m x * (pairBias (T w) obs bit x : ℝ)) := by
      dsimp only [M, m]
      have hlhs : ∑ S : J, q.weights S * (-(N : ℝ)⁻¹ * ∑ x ∈ S.val,
        (pairBias (T w) obs bit x : ℝ)) =
          -(N : ℝ)⁻¹ * ∑ S : J, ∑ x : X,
            q.weights S * (if x ∈ S.val then (1 : ℝ) else 0) * (pairBias (T w) obs bit x : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        have hS : ∑ x : X,
            q.weights S * (if x ∈ S.val then (1 : ℝ) else 0) * (pairBias (T w) obs bit x : ℝ) =
            q.weights S * ∑ x ∈ S.val, (pairBias (T w) obs bit x : ℝ) := by
          rw [Finset.mul_sum]
          have h1 : ∀ x : X,
              q.weights S * (if x ∈ S.val then (1 : ℝ) else 0) * (pairBias (T w) obs bit x : ℝ) =
              if x ∈ S.val then q.weights S * (pairBias (T w) obs bit x : ℝ) else 0 := by
            intro x; split_ifs <;> ring
          simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
        rw [hS]; ring
      rw [hlhs, Finset.sum_comm]
      simp_rw [← Finset.sum_mul]
      ring
    rw [hswap]; linarith
  obtain ⟨p, hp⟩ := Convexity.StdSimplex.exists_forall_sum_le_of_forall_exists_sum_le M hminimax_hyp
  -- Step 2: Hoeffding subsampling of `t` i.i.d. draws from `Q = PMF.ofStdSimplex p`.
  let Q : PMF W := PMF.ofStdSimplex p
  have hQ_apply : ∀ w : W, (Q w).toReal = p.weights w := fun w => by
    simp [Q, PMF.ofStdSimplex, ENNReal.toReal_ofReal (p.weights_nonneg w)]
  let μT : PMF (Fin t → W) := PMF.pi fun _ : Fin t => Q
  let Bad (x : X) : Set (Fin t → W) :=
    { ws | γ / 4 ≤ |(∑ j : Fin t, (pairBias (T (ws j)) obs bit x : ℝ)) / (t : ℝ) -
      ∑ w : W, (Q w).toReal * (pairBias (T w) obs bit x : ℝ)| }
  have hBad_le : ∀ x : X, (μT.toOuterMeasure (Bad x)).toReal ≤
      2 * Real.exp (-((t : ℝ) * (γ / 4) ^ 2) / 2) := by
    intro x
    have hh := PMF.pi_abs_sum_div_sub_sum_mul_ge_le (m := t) Q
      (fun w => (pairBias (T w) obs bit x : ℝ))
      (fun w => abs_pairBias_le_one (T w) obs bit x) (by positivity : (0 : ℝ) ≤ γ / 4)
    exact (ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _) (by positivity)).mp hh
  have hunion_lt : (μT.toOuterMeasure (⋃ x : X, Bad x)).toReal < 1 := by
    have hsub : μT.toOuterMeasure (⋃ x : X, Bad x) ≤ ∑ x : X, μT.toOuterMeasure (Bad x) := by
      have : (⋃ x : X, Bad x) = ⋃ x ∈ (Finset.univ : Finset X), Bad x := by simp
      rw [this]
      exact MeasureTheory.measure_biUnion_finset_le _ _
    have htr : (μT.toOuterMeasure (⋃ x : X, Bad x)).toReal ≤
        ∑ x : X, (μT.toOuterMeasure (Bad x)).toReal := by
      rw [← ENNReal.toReal_sum (fun x _ => PMF.toOuterMeasure_ne_top _ _)]
      exact ENNReal.toReal_mono
        (ENNReal.sum_ne_top.mpr fun x _ => PMF.toOuterMeasure_ne_top _ _) hsub
    calc (μT.toOuterMeasure (⋃ x : X, Bad x)).toReal
        ≤ ∑ x : X, (μT.toOuterMeasure (Bad x)).toReal := htr
      _ ≤ ∑ _x : X, (2 * Real.exp (-((t : ℝ) * (γ / 4) ^ 2) / 2)) :=
          Finset.sum_le_sum fun x _ => hBad_le x
      _ = 2 * (N : ℝ) * Real.exp (-((t : ℝ) * (γ / 4) ^ 2) / 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ < 1 := ht_hoeff
  have hexists_ws : ∃ ws : Fin t → W, ∀ x : X, ws ∉ Bad x := by
    by_contra hall
    push Not at hall
    have huniv : (⋃ x : X, Bad x) = Set.univ := by
      ext ws; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; exact hall ws
    have hμuniv : μT.toOuterMeasure Set.univ = 1 := by
      rw [PMF.toOuterMeasure_apply]
      simpa only [Set.indicator_univ] using μT.tsum_coe
    rw [huniv, hμuniv, ENNReal.toReal_one] at hunion_lt
    exact lt_irrefl _ hunion_lt
  obtain ⟨ws, hws_good⟩ := hexists_ws
  -- Step 3: Empirical scores `score x = ∑ j, pairBias (T (ws j)) obs bit x` beat `3γ/4 * t` on
  -- every `k`-element subset.
  let score (x : X) : ℤ := ∑ j : Fin t, pairBias (T (ws j)) obs bit x
  have hscore_sub : ∀ S : Finset X, S.card = k →
      (3 * γ / 4) * (t : ℝ) ≤ (N : ℝ)⁻¹ * ∑ x ∈ S, (score x : ℝ) := by
    intro S hScard
    have hmin := hp ⟨S, hScard⟩
    have hQ_ge : γ ≤ (N : ℝ)⁻¹ * ∑ x ∈ S,
        ∑ w : W, (Q w).toReal * (pairBias (T w) obs bit x : ℝ) := by
      have hrew : ∑ w : W, p.weights w * M w ⟨S, hScard⟩ =
          -((N : ℝ)⁻¹ * ∑ x ∈ S, ∑ w : W, (Q w).toReal * (pairBias (T w) obs bit x : ℝ)) := by
        dsimp only [M]
        simp_rw [hQ_apply]
        have hlhs : ∑ w : W, p.weights w * (-(N : ℝ)⁻¹ * ∑ x ∈ S, (pairBias (T w) obs bit x : ℝ)) =
            -(N : ℝ)⁻¹ * ∑ w : W, ∑ x ∈ S, p.weights w * (pairBias (T w) obs bit x : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
        rw [hlhs, Finset.sum_comm]; ring
      rw [hrew] at hmin; linarith
    have hdev : ∀ x : X,
        (∑ w : W, (Q w).toReal * (pairBias (T w) obs bit x : ℝ)) - γ / 4 ≤
        (score x : ℝ) / (t : ℝ) := by
      intro x
      have hg : ¬(γ / 4 ≤ |(∑ j : Fin t, (pairBias (T (ws j)) obs bit x : ℝ)) / (t : ℝ) -
          ∑ w : W, (Q w).toReal * (pairBias (T w) obs bit x : ℝ)|) := hws_good x
      push Not at hg
      have hsc : (score x : ℝ) = ∑ j : Fin t, (pairBias (T (ws j)) obs bit x : ℝ) := by
        dsimp only [score]; push_cast; rfl
      rw [hsc]
      linarith [(abs_lt.mp hg).1]
    have hsum_dev :
        (N : ℝ)⁻¹ * ∑ x ∈ S, (∑ w : W, (Q w).toReal * (pairBias (T w) obs bit x : ℝ)) -
          (k : ℝ) / (N : ℝ) * (γ / 4) ≤
        (N : ℝ)⁻¹ * ∑ x ∈ S, ((score x : ℝ) / (t : ℝ)) := by
      have h1 := Finset.sum_le_sum fun x (_ : x ∈ S) => hdev x
      rw [Finset.sum_sub_distrib, Finset.sum_const, hScard, nsmul_eq_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hN_pos.le)
      rw [mul_sub] at h2
      have hrew : (N : ℝ)⁻¹ * ((k : ℝ) * (γ / 4)) = (k : ℝ) / (N : ℝ) * (γ / 4) := by ring
      rwa [hrew] at h2
    have hkN_le1 : (k : ℝ) / (N : ℝ) ≤ 1 :=
      (div_le_one hN_pos).mpr (by exact_mod_cast hkN)
    have havg_ge : 3 * γ / 4 ≤ ((N : ℝ)⁻¹ * ∑ x ∈ S, (score x : ℝ)) / (t : ℝ) := by
      have hdiv_sum : (N : ℝ)⁻¹ * ∑ x ∈ S, ((score x : ℝ) / (t : ℝ)) =
          ((N : ℝ)⁻¹ * ∑ x ∈ S, (score x : ℝ)) / (t : ℝ) := by
        rw [← Finset.sum_div]; ring
      rw [hdiv_sum] at hsum_dev
      nlinarith
    exact (le_div_iff₀ (by exact_mod_cast ht : (0 : ℝ) < (t : ℝ))).mp havg_ge
  -- Step 4: Take the `k` smallest elements `S_bot` of `X` under `score`, and set `K = max_{S_bot}
  -- score`.
  obtain ⟨S_bot, hS_card, hS_le⟩ := exists_card_subset_le_compl score hkN
  have hS_ne : S_bot.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x_max, hx_max_mem, hx_max_ge⟩ := S_bot.exists_max_image score hS_ne
  let K_int : ℤ := score x_max
  have hK_pos_r : (0 : ℝ) < (K_int : ℝ) := by
    have hsum_ge := hscore_sub S_bot hS_card
    have hsum_le : ∑ x ∈ S_bot, (score x : ℝ) ≤ (k : ℝ) * (K_int : ℝ) := by
      calc ∑ x ∈ S_bot, (score x : ℝ)
          ≤ ∑ _x ∈ S_bot, (K_int : ℝ) :=
            Finset.sum_le_sum fun x hx => by exact_mod_cast hx_max_ge x hx
        _ = (k : ℝ) * (K_int : ℝ) := by rw [Finset.sum_const, hS_card, nsmul_eq_mul]
    have h1 : (0 : ℝ) < (3 * γ / 4) * (t : ℝ) := by positivity
    have h2 : (3 * γ / 4) * (t : ℝ) ≤ (N : ℝ)⁻¹ * ((k : ℝ) * (K_int : ℝ)) :=
      hsum_ge.trans (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN_pos.le))
    have h3 : (0 : ℝ) < (N : ℝ)⁻¹ * (k : ℝ) := by positivity
    nlinarith
  have hK_int_pos : 0 < K_int := by exact_mod_cast hK_pos_r
  have hK_int_le_t : K_int ≤ (t : ℤ) := by
    have hle : score x_max ≤ ∑ _j : Fin t, (1 : ℤ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have h1 := (abs_le.mp (abs_pairBias_le_one (T (ws j)) obs bit x_max)).2
      exact_mod_cast h1
    simpa [K_int] using hle
  let K : ℕ := K_int.toNat
  have hK_eq : (K : ℤ) = K_int := Int.toNat_of_nonneg hK_int_pos.le
  have hK_ge1 : 1 ≤ K := by omega
  have hK_le_t : K ≤ t := by omega
  -- Step 5: Exact clipped correlation bound `≥ 1 - k / N`!
  have hclip_corr :
      1 - (k : ℝ) / (N : ℝ) ≤
        (N : ℝ)⁻¹ * ∑ x : X,
          ((max (-(K : ℤ)) (min (K : ℤ) (score x)) : ℤ) : ℝ) / (K : ℝ) := by
    have hsum_one : (N : ℝ)⁻¹ * ∑ _x : X, (1 : ℝ) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hN_pos.ne']
    have hcompl_zero : ∀ x : X, x ∉ S_bot →
        1 - ((max (-(K : ℤ)) (min (K : ℤ) (score x)) : ℤ) : ℝ) / (K : ℝ) = 0 := by
      intro x hx
      have hge : (K : ℤ) ≤ score x := by rw [hK_eq]; exact hS_le x_max hx_max_mem x hx
      have hmin : min (K : ℤ) (score x) = (K : ℤ) := min_eq_left hge
      have hmax : max (-(K : ℤ)) (min (K : ℤ) (score x)) = (K : ℤ) := by
        rw [hmin]; exact max_eq_right (by omega)
      rw [hmax, Int.cast_natCast, div_self (by positivity : (K : ℝ) ≠ 0), sub_self]
    have hbot_le : ∀ x ∈ S_bot,
        1 - ((max (-(K : ℤ)) (min (K : ℤ) (score x)) : ℤ) : ℝ) / (K : ℝ) ≤
          1 - (score x : ℝ) / (K : ℝ) := by
      intro x hx
      have hle : score x ≤ (K : ℤ) := by rw [hK_eq]; exact hx_max_ge x hx
      have hmin : min (K : ℤ) (score x) = score x := min_eq_right hle
      have hmax : (score x : ℤ) ≤ max (-(K : ℤ)) (min (K : ℤ) (score x)) := by
        rw [hmin]; exact le_max_right _ _
      have hmaxR : (score x : ℝ) ≤ ((max (-(K : ℤ)) (min (K : ℤ) (score x)) : ℤ) : ℝ) := by
        exact_mod_cast hmax
      have hdiv : (score x : ℝ) / (K : ℝ) ≤
          ((max (-(K : ℤ)) (min (K : ℤ) (score x)) : ℤ) : ℝ) / (K : ℝ) :=
        div_le_div_of_nonneg_right hmaxR (by positivity)
      linarith
    have hdeficit :
        (N : ℝ)⁻¹ * ∑ x : X,
          (1 - ((max (-(K : ℤ)) (min (K : ℤ) (score x)) : ℤ) : ℝ) / (K : ℝ)) ≤
        (k : ℝ) / (N : ℝ) := by
      have hsplit : ∑ x : X,
            (1 - ((max (-(K : ℤ)) (min (K : ℤ) (score x)) : ℤ) : ℝ) / (K : ℝ)) =
          ∑ x ∈ S_bot,
            (1 - ((max (-(K : ℤ)) (min (K : ℤ) (score x)) : ℤ) : ℝ) / (K : ℝ)) := by
        symm
        exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx => hcompl_zero x hx
      rw [hsplit]
      calc (N : ℝ)⁻¹ * ∑ x ∈ S_bot,
              (1 - ((max (-(K : ℤ)) (min (K : ℤ) (score x)) : ℤ) : ℝ) / (K : ℝ))
          ≤ (N : ℝ)⁻¹ * ∑ x ∈ S_bot, (1 - (score x : ℝ) / (K : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hbot_le) (inv_nonneg.mpr hN_pos.le)
        _ = (k : ℝ) / (N : ℝ) - ((N : ℝ)⁻¹ * ∑ x ∈ S_bot, (score x : ℝ)) / (K : ℝ) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, hS_card, nsmul_eq_mul, mul_one,
              ← Finset.sum_div, mul_sub]
            ring
        _ ≤ (k : ℝ) / (N : ℝ) := by
            have hge := hscore_sub S_bot hS_card
            have hnn : 0 ≤ ((N : ℝ)⁻¹ * ∑ x ∈ S_bot, (score x : ℝ)) / (K : ℝ) :=
              div_nonneg (le_trans (by positivity) hge) (by positivity)
            linarith
    rw [Finset.sum_sub_distrib, mul_sub, hsum_one] at hdeficit
    linarith
  -- Step 6: Transfer from exact clip to dyadic coin `sampleDyadicCoin B (clippedCoinNum K B s)`.
  refine ⟨ws, K, hK_ge1, hK_le_t, ?_⟩
  have hodd : ∀ u : ℤ, max (-(K : ℤ)) (min (K : ℤ) (-u)) = -max (-(K : ℤ)) (min (K : ℤ) u) := by
    intro u; omega
  have hpt : ∀ x : X,
      let s : ℤ := ∑ j : Fin t, testBias (T (ws j)) (obs x)
      let pTrue : ℝ := (ProbComp.eval (sampleDyadicCoin B (clippedCoinNum K B s)) true).toReal
      ((max (-(K : ℤ)) (min (K : ℤ) (score x)) : ℤ) : ℝ) / (K : ℝ) - 2 / (dyadicSize B : ℝ) ≤
        if bit x then 2 * pTrue - 1 else 1 - 2 * pTrue := by
    intro x s pTrue
    have herr := abs_dyadicCoin_bias_sub_clip_le (K := K) (B := B) (by omega) s
    have hscore_eq : score x = (if bit x then 1 else -1) * s := by
      dsimp only [score, s, pairBias]
      rw [Finset.mul_sum]
    cases hb : bit x
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at hscore_eq ⊢
      rw [hscore_eq, hodd s, Int.cast_neg, neg_div]
      linarith [(abs_le.mp herr).2]
    · simp only [hb, ↓reduceIte, one_mul] at hscore_eq ⊢
      rw [hscore_eq]
      linarith [(abs_le.mp herr).1]
  have hsum_pt := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
  have hmul := mul_le_mul_of_nonneg_left hsum_pt (inv_nonneg.mpr hN_pos.le)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub] at hmul
  have hconst : (N : ℝ)⁻¹ * ((N : ℝ) * (2 / (dyadicSize B : ℝ))) = 2 / (dyadicSize B : ℝ) := by
    field_simp [hN_pos.ne']
  rw [hconst] at hmul
  linarith

/-! ### Finite `q`-step hybrid averaging lemma for masked label extraction -/

/-- Single-coordinate gap between a true bit and a fresh masked bit under any deterministic test
`T : Bool → Bool`. -/
theorem eval_maskBit_gap_eq (T : Bool → Bool) (mask : ProbComp Bool) (truth : Bool) :
    (if T truth then (1 : ℝ) else 0) -
      ((ProbComp.eval (maskBit mask truth)).map T true).toReal =
      (1 / 2 : ℝ) * (ProbComp.eval mask true).toReal *
        ((if truth then (1 : ℝ) else -1) *
          ((if T true then (1 : ℝ) else 0) - (if T false then (1 : ℝ) else 0))) := by
  have hmap : ((ProbComp.eval (maskBit mask truth)).map T true).toReal =
      (ProbComp.eval (maskBit mask truth) true).toReal * (if T true then 1 else 0) +
      (ProbComp.eval (maskBit mask truth) false).toReal * (if T false then 1 else 0) := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool,
      ENNReal.toReal_add (by split_ifs <;> simp [(ProbComp.eval _).apply_ne_top])
        (by split_ifs <;> simp [(ProbComp.eval _).apply_ne_top])]
    cases T true <;> cases T false <;> simp
  rw [hmap, eval_maskBit_apply, eval_maskBit_apply]
  cases truth <;> cases T true <;> cases T false <;> simp <;> ring

/-- **Finite `q`-step hybrid averaging lemma**: if a deterministic test `D` distinguishes `q`
independent draws of `(obs x, bit x)` (hashed with a random `seed`) from `q` independent masked
draws by at least `ε`, then there exist a coordinate `i : Fin q`, fixed surrounding observations
and bits `(restObs, restBits)`, and a fixed `seed` whose induced single-coordinate test has
mask-weighted signed bias at least `2 * ε / q`. -/
theorem exists_hybrid_test_bias_ge {X O Seed Output : Type*}
    [Fintype X] [Nonempty X] [Finite O] [Finite Seed]
    (obs : X → O) (bit : X → Bool) (mask : X → ProbComp Bool)
    {q : ℕ} (hq : 0 < q)
    (seedDist : PMF Seed) (hash : Seed → (Fin q → Bool) → Output)
    (D : (Fin q → O) × Seed × Output → Bool) {ε : ℝ}
    (hgap : ε ≤
      (((PMF.pi fun _ : Fin q =>
          (PMF.uniformOfFintype X).map fun x => (obs x, bit x)).bind fun ps =>
        seedDist.map fun s => D (fun j => (ps j).1, s, hash s (fun j => (ps j).2))) true).toReal -
      (((PMF.pi fun _ : Fin q =>
          (PMF.uniformOfFintype X).bind fun x =>
            (ProbComp.eval (maskBit (mask x) (bit x))).map (obs x, ·)).bind fun ps =>
        seedDist.map fun s => D (fun j => (ps j).1, s, hash s (fun j => (ps j).2))) true).toReal) :
    ∃ (i : Fin q) (restObs : Fin q → O) (restBits : Fin q → Bool) (s : Seed),
      2 * ε / (q : ℝ) ≤
        (Fintype.card X : ℝ)⁻¹ * ∑ x : X,
          (ProbComp.eval (mask x) true).toReal *
            (pairBias (fun o b =>
              D (Function.update restObs i o, s, hash s (Function.update restBits i b)))
              obs bit x : ℝ) := by
  classical
  let := Fintype.ofFinite O
  let := Fintype.ofFinite Seed
  let μReal : PMF (O × Bool) := (PMF.uniformOfFintype X).map fun x => (obs x, bit x)
  let μMask : PMF (O × Bool) := (PMF.uniformOfFintype X).bind fun x =>
    (ProbComp.eval (maskBit (mask x) (bit x))).map (obs x, ·)
  let testSeq (ps : Fin q → O × Bool) : PMF Bool :=
    seedDist.map fun s => D (fun j => (ps j).1, s, hash s (fun j => (ps j).2))
  let hybCoord (k : ℕ) (j : Fin q) : PMF (O × Bool) :=
    if j.val < k then μMask else μReal
  let H (k : ℕ) : ℝ := (((PMF.pi (hybCoord k)).bind testSeq) true).toReal
  have hH0 : H 0 = (((PMF.pi fun _ : Fin q => μReal).bind testSeq) true).toReal := by
    have h0 : hybCoord 0 = fun _ => μReal := by funext j; simp [hybCoord]
    dsimp only [H]; rw [h0]
  have hHq : H q = (((PMF.pi fun _ : Fin q => μMask).bind testSeq) true).toReal := by
    have hq_eq : hybCoord q = fun _ => μMask := by funext j; simp [hybCoord, j.isLt]
    dsimp only [H]; rw [hq_eq]
  have htele : ∑ i : Fin q, (H i.val - H (i.val + 1)) = H 0 - H q := by
    rw [Fin.sum_univ_eq_sum_range (f := fun k => H k - H (k + 1))]
    exact Finset.sum_range_sub' H q
  have hsum_ge : ε ≤ ∑ i : Fin q, (H i.val - H (i.val + 1)) := by
    rw [htele, hH0, hHq]; exact hgap
  -- By averaging over `i : Fin q`, pick `i` with `ε / q ≤ H i - H (i + 1)`.
  have hexists_i : ∃ i : Fin q, ε / (q : ℝ) ≤ H i.val - H (i.val + 1) := by
    by_contra hlt; push Not at hlt
    have hsum_lt : ∑ i : Fin q, (H i.val - H (i.val + 1)) < ∑ _i : Fin q, (ε / (q : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hq⟩⟩) fun i _ => hlt i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ (by positivity : (q : ℝ) ≠ 0)] at hsum_lt
    linarith
  obtain ⟨i, hi_gap⟩ := hexists_i
  -- Rewrite `H i.val` and `H (i.val + 1)` by isolating coordinate `i` via `PMF.pi` decomposition.
  let Other := { j : Fin q // j ≠ i }
  let μOther : PMF (Other → O × Bool) := PMF.pi fun j : Other => hybCoord i.val j.val
  let combine (rest : Other → O × Bool) (p : O × Bool) : Fin q → O × Bool :=
    fun j => if hj : j = i then p else rest ⟨j, hj⟩
  have hpi_split : ∀ (pCoord : PMF (O × Bool)) (f : Fin q → PMF (O × Bool)),
      f i = pCoord → (∀ j : Other, f j.val = hybCoord i.val j.val) →
      PMF.pi f = μOther.bind fun rest => pCoord.map (combine rest) := by
    intro pCoord f hfi hfo
    have hcomb_right : ∀ v : Fin q → O × Bool, combine (fun j : Other => v j.val) (v i) = v := by
      intro v; funext j; dsimp only [combine]
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    ext v
    rw [PMF.bind_apply]
    simp only [PMF.map_apply]
    rw [tsum_eq_single (fun j : Other => v j.val)]
    · rw [tsum_eq_single (v i)]
      · have hev : combine (fun j : Other => v j.val) (v i) = v := hcomb_right v
        rw [ite_eq_left hev.symm, PMF.pi_apply, PMF.pi_apply, ← hfi]
        have hprod : (∏ j : Fin q, f j (v j)) =
            f i (v i) * ∏ j ∈ Finset.univ.erase i, f j (v j) :=
          (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
        rw [hprod, mul_comm]
        congr 1
        symm
        refine Finset.prod_bij (fun (j : Other) _ => j.val)
          (fun j _ => Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun j hj => ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
          fun j _ => congrArg (fun p : PMF (O × Bool) => p (v j.val)) (hfo j).symm
      · intro p hp
        have hne : v ≠ combine (fun j : Other => v j.val) p := fun heq =>
          hp (by have := congrFun heq i; simp [combine] at this; exact this.symm)
        simp [hne]
    · intro rest hrest
      rw [mul_eq_zero]
      right
      rw [tsum_eq_zero_iff]
      intro p
      split_ifs with heq
      · exfalso
        apply hrest
        funext j
        have := congrFun heq j.val
        simpa [combine, j.property] using this.symm
      · rfl
  have hHi_pi : PMF.pi (hybCoord i.val) = μOther.bind fun rest => μReal.map (combine rest) := by
    apply hpi_split
    · simp [hybCoord]
    · intro j; rfl
  have hHi1_pi : PMF.pi (hybCoord (i.val + 1)) =
      μOther.bind fun rest => μMask.map (combine rest) := by
    apply hpi_split
    · simp [hybCoord]
    · intro j
      dsimp only [hybCoord]
      have hne : j.val.val ≠ i.val := fun h => j.property (Fin.ext h)
      have hiff : j.val.val < i.val + 1 ↔ j.val.val < i.val := by omega
      simp only [hiff]
  -- Define per-`(rest, s)` single-coordinate gap `G rest s`.
  let mkObs (rest : Other → O × Bool) : Fin q → O :=
    fun j => if hj : j = i then obs (Classical.arbitrary X) else (rest ⟨j, hj⟩).1
  let mkBits (rest : Other → O × Bool) : Fin q → Bool :=
    fun j => if hj : j = i then false else (rest ⟨j, hj⟩).2
  have hcomb_upd : ∀ (rest : Other → O × Bool) (o : O) (b : Bool),
      (fun j => (combine rest (o, b) j).1) = Function.update (mkObs rest) i o ∧
      (fun j => (combine rest (o, b) j).2) = Function.update (mkBits rest) i b := by
    intro rest o b
    constructor
    · funext j; by_cases hj : j = i <;> simp [combine, mkObs, hj]
    · funext j; by_cases hj : j = i <;> simp [combine, mkBits, hj]
  let G (rest : Other → O × Bool) (s : Seed) : ℝ :=
    (1 / 2 : ℝ) * (Fintype.card X : ℝ)⁻¹ * ∑ x : X,
      (ProbComp.eval (mask x) true).toReal *
        (pairBias (fun o b =>
          D (Function.update (mkObs rest) i o, s, hash s (Function.update (mkBits rest) i b)))
          obs bit x : ℝ)
  have hdiff_eq : H i.val - H (i.val + 1) =
      ∑ rest : Other → O × Bool, (μOther rest).toReal *
        ∑ s : Seed, (seedDist s).toReal * G rest s := by
    have hH_eval : ∀ (pCoord : PMF (O × Bool)),
        (((μOther.bind fun rest => pCoord.map (combine rest)).bind testSeq) true).toReal =
        ∑ rest : Other → O × Bool, (μOther rest).toReal *
          ∑ s : Seed, (seedDist s).toReal *
            ((pCoord.map fun pb =>
              D (Function.update (mkObs rest) i pb.1, s,
                hash s (Function.update (mkBits rest) i pb.2))) true).toReal := by
      intro pCoord
      rw [PMF.bind_bind, PMF.bind_apply, tsum_fintype]
      rw [ENNReal.toReal_sum fun rest _ => ENNReal.mul_ne_top (μOther.apply_ne_top _)
        ((PMF.bind _ _).apply_ne_top _)]
      refine Finset.sum_congr rfl fun rest _ => ?_
      rw [ENNReal.toReal_mul]
      congr 1
      rw [PMF.bind_map, show ((pCoord.bind (testSeq ∘ combine rest)) true) =
          (seedDist.bind fun s => pCoord.map fun pb =>
            D (Function.update (mkObs rest) i pb.1, s,
              hash s (Function.update (mkBits rest) i pb.2))) true by
        have hswap : (pCoord.bind (testSeq ∘ combine rest)) =
            seedDist.bind fun s => pCoord.map fun pb =>
              D (Function.update (mkObs rest) i pb.1, s,
                hash s (Function.update (mkBits rest) i pb.2)) := by
          dsimp only [Function.comp_def, testSeq]
          simp only [PMF.map]
          rw [PMF.bind_comm]
          congr 1; funext s; congr 1; funext ⟨o, b⟩
          dsimp only [Function.comp_def]
          rw [(hcomb_upd rest o b).1, (hcomb_upd rest o b).2]
        rw [hswap]]
      rw [PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum fun s _ => ENNReal.mul_ne_top (seedDist.apply_ne_top _)
          ((PMF.map _ _).apply_ne_top _)]
      refine Finset.sum_congr rfl fun s _ => ENNReal.toReal_mul
    have hH0' := (show H i.val = (((μOther.bind fun rest => μReal.map (combine rest)).bind testSeq)
      true).toReal by dsimp only [H]; rw [hHi_pi]).trans (hH_eval μReal)
    have hH1' := (show H (i.val + 1) = (((μOther.bind fun rest => μMask.map (combine rest)).bind
      testSeq) true).toReal by dsimp only [H]; rw [hHi1_pi]).trans (hH_eval μMask)
    rw [hH0', hH1', ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun rest _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← mul_sub]
    congr 1
    -- Pointwise difference for fixed `(rest, s)`!
    let T (o : O) (b : Bool) : Bool :=
      D (Function.update (mkObs rest) i o, s, hash s (Function.update (mkBits rest) i b))
    have hReal : ((μReal.map fun pb => T pb.1 pb.2) true).toReal =
        (Fintype.card X : ℝ)⁻¹ * ∑ x : X, (if T (obs x) (bit x) then (1 : ℝ) else 0) := by
      dsimp only [μReal]
      rw [PMF.map_comp, PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum fun x _ => by split_ifs <;> simp,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      cases hTx : T (obs x) (bit x)
      · simp [hTx]
      · simp [hTx, PMF.uniformOfFintype_apply]
    have hMask : ((μMask.map fun pb => T pb.1 pb.2) true).toReal =
        (Fintype.card X : ℝ)⁻¹ * ∑ x : X,
          ((ProbComp.eval (maskBit (mask x) (bit x))).map (T (obs x)) true).toReal := by
      dsimp only [μMask]
      rw [PMF.map_bind, PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum fun x _ => ENNReal.mul_ne_top ((PMF.uniformOfFintype X).apply_ne_top _)
          ((PMF.map _ _).apply_ne_top _),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [ENNReal.toReal_mul, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, PMF.map_comp]
      rfl
    change ((μReal.map fun pb => T pb.1 pb.2) true).toReal -
      ((μMask.map fun pb => T pb.1 pb.2) true).toReal = G rest s
    rw [hReal, hMask, ← mul_sub, ← Finset.sum_sub_distrib]
    dsimp only [G]
    rw [mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hgap_x := eval_maskBit_gap_eq (T (obs x)) (mask x) (bit x)
    rw [hgap_x]
    have hpb : ((pairBias T obs bit x : ℤ) : ℝ) =
        (if bit x = true then (1 : ℝ) else -1) *
          ((if T (obs x) true = true then (1 : ℝ) else 0) -
            (if T (obs x) false = true then (1 : ℝ) else 0)) := by
      dsimp only [pairBias, testBias]
      cases bit x <;> cases T (obs x) true <;> cases T (obs x) false <;> norm_num
    change (Fintype.card X : ℝ)⁻¹ * _ = (1 / 2 : ℝ) * ((Fintype.card X : ℝ)⁻¹ *
      ((ProbComp.eval (mask x) true).toReal * (pairBias T obs bit x : ℝ)))
    rw [hpb]; ring
  -- Average over `rest : Other → O × Bool` and `s : Seed` to obtain a witness `(rest, s)`!
  have hsum_other : ∑ rest : Other → O × Bool, (μOther rest).toReal = 1 := by
    have h1 := congrArg ENNReal.toReal μOther.tsum_coe
    rwa [tsum_fintype, ENNReal.toReal_sum fun rest _ => μOther.apply_ne_top rest,
      ENNReal.toReal_one] at h1
  have hsum_seed : ∑ s : Seed, (seedDist s).toReal = 1 := by
    have h1 := congrArg ENNReal.toReal seedDist.tsum_coe
    rwa [tsum_fintype, ENNReal.toReal_sum fun s _ => seedDist.apply_ne_top s,
      ENNReal.toReal_one] at h1
  have hexists_pair : ∃ (rest : Other → O × Bool) (s : Seed), ε / (q : ℝ) ≤ G rest s := by
    by_contra hlt; push Not at hlt
    have hlt_rest : ∀ rest : Other → O × Bool, ∑ s : Seed,
      (seedDist s).toReal * G rest s < ε / (q : ℝ) := by
      intro rest
      obtain ⟨s₀, hs₀⟩ := seedDist.support_nonempty
      have hs₀_pos : 0 < (seedDist s₀).toReal :=
        ENNReal.toReal_pos hs₀ (seedDist.apply_ne_top s₀)
      have hlt_s : ∑ s : Seed, (seedDist s).toReal * G rest s <
          ∑ s : Seed, (seedDist s).toReal * (ε / (q : ℝ)) :=
        Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (hlt rest s).le
            ENNReal.toReal_nonneg)
          ⟨s₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hlt rest s₀) hs₀_pos⟩
      rwa [← Finset.sum_mul, hsum_seed, one_mul] at hlt_s
    obtain ⟨r₀, hr₀⟩ := μOther.support_nonempty
    have hr₀_pos : 0 < (μOther r₀).toReal := ENNReal.toReal_pos hr₀ (μOther.apply_ne_top r₀)
    have hlt_tot : ∑ rest : Other → O × Bool, (μOther rest).toReal *
          ∑ s : Seed, (seedDist s).toReal * G rest s <
        ∑ rest : Other → O × Bool, (μOther rest).toReal * (ε / (q : ℝ)) :=
      Finset.sum_lt_sum (fun rest _ => mul_le_mul_of_nonneg_left (hlt_rest rest).le
          ENNReal.toReal_nonneg)
        ⟨r₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hlt_rest r₀) hr₀_pos⟩
    rw [← Finset.sum_mul, hsum_other, one_mul, ← hdiff_eq] at hlt_tot
    linarith
  obtain ⟨rest, s, hG⟩ := hexists_pair
  refine ⟨i, mkObs rest, mkBits rest, s, ?_⟩
  dsimp only [G] at hG
  rw [mul_assoc] at hG
  have h2 : 2 * (ε / (q : ℝ)) = 2 * ε / (q : ℝ) := by ring
  linarith

/-! ### Unary clipped numerator and list-update helpers -/

/-- Natural-number clipped dyadic numerator matching `clippedCoinNum K B (pos - neg)`. -/
@[expose] def clippedCoinNumNat (K B pos neg : ℕ) : ℕ :=
  if pos + K ≤ neg then 0
  else if neg + K ≤ pos then dyadicSize B
  else ((K + pos - neg) * dyadicSize B) / (2 * K)

/-- Branch expansion of `clippedCoinNumNat`. -/
theorem clippedCoinNumNat_eq_ite (K B pos neg : ℕ) :
    clippedCoinNumNat K B pos neg =
      if pos + K ≤ neg then 0
      else if neg + K ≤ pos then dyadicSize B
      else ((K + pos - neg) * dyadicSize B) / (2 * K) := rfl

/-- `clippedCoinNumNat` agrees with `clippedCoinNum` on signed score differences `pos - neg`. -/
theorem clippedCoinNumNat_eq {K B pos neg : ℕ} (hK : 1 ≤ K) :
    clippedCoinNumNat K B pos neg = clippedCoinNum K B ((pos : ℤ) - (neg : ℤ)) := by
  unfold clippedCoinNumNat clippedCoinNum
  split_ifs with h1 h2
  · have htoNat : (max (-(K : ℤ)) (min (K : ℤ) ((pos : ℤ) - (neg : ℤ))) + (K : ℤ)).toNat = 0 := by
      omega
    rw [htoNat, zero_mul, Nat.zero_div]
  · have htoNat : (max (-(K : ℤ)) (min (K : ℤ) ((pos : ℤ) - (neg : ℤ))) + (K : ℤ)).toNat =
        2 * K := by omega
    rw [htoNat, Nat.mul_div_cancel_left _ (by omega : 0 < 2 * K)]
  · have htoNat : (max (-(K : ℤ)) (min (K : ℤ) ((pos : ℤ) - (neg : ℤ))) + (K : ℤ)).toNat =
        K + pos - neg := by omega
    rw [htoNat]

/-- Replacing index `i` of `List.ofFn f` via `take`/`drop` equals
`List.ofFn (Function.update f i a)`. -/
theorem list_update_eq_take_drop {α : Type*} {q : ℕ} (f : Fin q → α) (i : Fin q) (a : α) :
    (List.ofFn f).take i.val ++ a :: (List.ofFn f).drop (i.val + 1) =
      List.ofFn (Function.update f i a) := by
  refine List.ext_getElem (by simp; omega) fun j hj1 hj2 => ?_
  have hjq : j < q := by simpa using hj2
  rw [List.getElem_ofFn]
  by_cases hlt : j < i.val
  · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_ofFn]
    have hne : (⟨j, hjq⟩ : Fin q) ≠ i := fun h => by
      have hv : j = i.val := congrArg Fin.val h
      omega
    simp [Function.update, hne]
  · rw [List.getElem_append_right (by simp; omega)]
    have hlen_take : ((List.ofFn f).take i.val).length = i.val := by simp
    simp only [hlen_take]
    by_cases heq : j = i.val
    · subst heq
      have hfin : (⟨i.val, hjq⟩ : Fin q) = i := Fin.ext rfl
      simp [hfin]
    · rcases Nat.exists_eq_succ_of_ne_zero (by omega : j - i.val ≠ 0) with ⟨k, hk⟩
      have hne : (⟨j, hjq⟩ : Fin q) ≠ i := fun h => heq (congrArg Fin.val h)
      simp only [hk, List.getElem_cons_succ, List.getElem_drop, List.getElem_ofFn,
        Function.update, hne, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp; omega)

/-- Expresses the signed sum of `testBias` scores as positive count minus negative count. -/
theorem sum_testBias_eq_countP_sub {t : ℕ} (fT fF : Fin t → Bool) :
    ∑ j : Fin t, ((if fT j then (1 : ℤ) else 0) - (if fF j then 1 else 0)) =
      (((List.ofFn fun j => (fT j, fF j)).countP fun p => p.1 && !p.2 : ℕ) : ℤ) -
      (((List.ofFn fun j => (fT j, fF j)).countP fun p => !p.1 && p.2 : ℕ) : ℤ) := by
  have hcp : ∀ P : Bool × Bool → Bool,
      ((List.ofFn fun j => (fT j, fF j)).countP P : ℤ) =
        ∑ j : Fin t, if P (fT j, fF j) then (1 : ℤ) else 0 := by
    intro P
    rw [List.countP_eq_length_filter]
    have hsum_nat :
        ((List.ofFn fun j => (fT j, fF j)).filter P).length =
          ∑ j : Fin t, if P (fT j, fF j) then 1 else 0 := by
      have h1 : ∀ l : List (Bool × Bool), (l.filter P).length =
        (l.map fun x => if P x then 1 else 0).sum := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ih =>
          cases hPx : P x <;> simp [hPx, ih, add_comm]
      rw [h1, List.map_ofFn, List.sum_ofFn]
      rfl
    rw [hsum_nat]; push_cast; rfl
  rw [hcp, hcp, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases fT j <;> cases fF j <;> decide

end Papers.lipics_itcs_2020_81
