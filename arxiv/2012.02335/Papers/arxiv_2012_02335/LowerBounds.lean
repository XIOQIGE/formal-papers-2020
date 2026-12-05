module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Chakraborty, Nikhil S. Mande, Rajat
   Mittal, Tulasimohan Molli, Manaswi Paraashar, Swagato Sanyal, "Tight Chang's-lemma-type
   bounds for Boolean functions", arXiv:2012.02335, https://arxiv.org/abs/2012.02335. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02335.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bounds on Weight via Sparsity and Fourier Entropies (`arXiv:2012.02335`)

This module formalizes Section 1.1 (Equations `eq:changs lemma with threshold k`,
`eq: changs lemma with threshold k'`, `eq: changs lemma with threshold k''`), Section 1.2
(Theorems `thm:delta lower bound in terms of rk only`,
`thm:delta lower bound in terms of rk and also k'`,
`thm:delta lower bound in terms of rk and also k''`), Section 2 (Lemmas `lem:TWXZ13` and
`lem:CHLT_improvement`), and Section 5 (`sec:lower bound`, including Algorithm `alg:NAPDT`,
Observation `obs:coset_sparsity_sum`, Lemmas `lem:main_lemma`, `lem:q_i bound`,
`lem:delta lower bound in terms of rk and also k''`, Theorem `thm:CHLT`, and Corollaries
`cor:improved chlt-implication` and `cor:all delta lower bound in terms of rk and also k''`) of
`arXiv:2012.02335`, under standard Lean axioms.

## Main results

* `thm_delta_lower_bound_rk`: Theorem 1.2 (`thm:delta lower bound in terms of rk only`),
  `δ(f) = Ω((1 / k(f)) * (r(f) / log₂ k(f))^2)` for all Boolean functions with `k(f) > 1`.
* `thm_delta_lower_bound_rk_k'`: Theorem 1.3 (`thm:delta lower bound in terms of rk and also k'`),
  `δ(f) = Ω(max {(1 / k(f)) * (r(f) / log₂ k(f))^2, k(f) / k'(f)^2})`.
* `thm_delta_lower_bound_rk_k''`: Theorem 1.5 (`thm:delta lower bound in terms of rk and also k''`),
  `δ(f) = Ω(max {(1 / k(f)) * (r(f) / log₂ k(f))^2, r(f) / (k''(f) log₂ k(f))})`.
* `cor_all_delta_lower_bound_rk_k''`: Corollary 5.7
  (`cor:all delta lower bound in terms of rk and also k''`), combining Theorem 1.5 with Chang's
  lemma at threshold `t = k''(f)` (proved both with `log₂(k''(f)^2 / r(f))` and with the stronger
  `√(log₂(k''(f)^2 / r(f)))`).
-/

public section

namespace Papers.arxiv_2012_02335

open Cslib Cslib.BitString Finset PaperLib PaperLib.BooleanFunction
open scoped BigOperators

section Section2AndSection5_1

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Lemma `lem:TWXZ13` (`main.tex:625`, Tsang–Wong–Xie–Zhang 2013 Lemma 28 + Claim 4.27): for any
Boolean function `f` with positive weight (in particular whenever `k(f) > 1`), there is an affine
subspace `V = parityAffineSubspace Γ b` of codimension `|Γ| ≤ 3 √(δ(f) k(f))` (with `Γ` linearly
independent over `𝔽₂`) on which `f` is constant. -/
public theorem twxz_constant_affine_subspace {f : (ι → Bool) → Bool} (hδ : 0 < weight f) :
    ∃ (Γ : Finset (Finset ι)) (b : Finset ι → Bool),
      LinearIndependent (ZMod 2) (fun γ : Γ ↦ parityVec γ.1) ∧
      (#Γ : ℝ) ≤ 3 * Real.sqrt (weight f * sparsity f) ∧
      ∃ v : Bool, ∀ x ∈ parityAffineSubspace Γ b, f x = v := by
  obtain ⟨Γ, b, hli, hconst, hcard⟩ := exists_constant_parity_subspace_le_three_mul_sqrt hδ
  obtain ⟨v, hv⟩ := (affineRestrict_isConst_iff f Γ b).2 hconst
  exact ⟨Γ, b, hli, hcard, v, fun x hx ↦ by simpa using hv ⟨x, hx⟩⟩

/-- Observation `obs:coset_sparsity_sum` (`main.tex:1227`): for any set of parities `Γ`, the sizes
of the equivalence classes of `supp(f)` under `γ₁ ≡ γ₂ ↔ γ₁ + γ₂ ∈ span(Γ)` sum to `k(f)`. -/
public theorem coset_sparsity_sum (f : (ι → Bool) → Bool) (Γ : Finset (Finset ι))
    [DecidableEq ((ι → ZMod 2) ⧸ paritySpan (Γ : Set (Finset ι)))] :
    ∑ q ∈ supportCosets f Γ,
      #{S ∈ supp f | (Submodule.Quotient.mk (parityVec S) :
        (ι → ZMod 2) ⧸ paritySpan (Γ : Set (Finset ι))) = q} =
      sparsity f :=
  sum_card_supportCoset_eq_boolSparsity f Γ

/-- Lemma `lem:main_lemma` (`main.tex:1247`): for any Boolean function `f`, any parity set `Γ`, and
any fiber basis `P` of `Γ`, if `f` is not constant on all fibers of `Γ` and `ℓ` is the number of
equivalence classes of `supp(f)` modulo `span(Γ)`, there exists an assignment `b : P.basis → Bool`
such that `f|_{(Γ, b)}` is non-constant and `δ(f|_b) / k(f|_b) ≤ 4 k(f) δ(f) / ℓ^2`. -/
public theorem main_technical_lemma (f : (ι → Bool) → Bool) {Γ : Finset (Finset ι)}
    (P : ParityFiberBasis Γ)
    (hnonconst : ∃ b : P.basis → Bool, ¬∃ v : Bool, ∀ z, P.restrict f b z = v) :
    ∃ b : P.basis → Bool,
      (¬∃ v : Bool, ∀ z, P.restrict f b z = v) ∧
      weight (P.restrict f b) / sparsity (P.restrict f b) ≤
        4 * sparsity f * weight f / (numSupportCosets f Γ : ℝ) ^ 2 :=
  P.exists_nonconstant_restrict_ratio_le f hnonconst

/-- State at each iteration of the non-adaptive parity decision tree algorithm `alg:NAPDT`
(`main.tex:1187`): records the accumulated parity set `Γ` together with the invariant
`0 ∈ supportCosets f Γ ∨ Γ = ∅`. -/
public structure NapdtState (f : (ι → Bool) → Bool) where
  /-- Accumulated set of queried parities `Γ`. -/
  parities : Finset (Finset ι)
  /-- Loop invariant: either `Γ = ∅` (initialization) or `supp(f) ∩ span(Γ) ≠ ∅`. -/
  zero_mem_or_empty :
    (0 : (ι → ZMod 2) ⧸ paritySpan (parities : Set (Finset ι))) ∈ supportCosets f parities ∨
      parities = ∅

/-- Step (b) greedy selection in `alg:NAPDT` (`main.tex:1203`): given a state `s` whose non-constant
fiber set `ℬ_Γ` is nonempty, selects an assignment `b* ∈ ℬ_Γ` minimizing `δ(f|_b) / k(f|_b)`. -/
public noncomputable def napdtMinFiber {f : (ι → Bool) → Bool} (s : NapdtState f)
    (P : ParityFiberBasis s.parities)
    (hnc : ∃ b : P.basis → Bool, ¬∃ v : Bool, ∀ z, P.restrict f b z = v) :
    P.basis → Bool := by
  classical
  let BΓ : Finset (P.basis → Bool) :=
    univ.filter fun b ↦ ¬∃ v : Bool, ∀ z, P.restrict f b z = v
  have hBne : BΓ.Nonempty := by
    obtain ⟨b, hb⟩ := hnc; exact ⟨b, mem_filter.2 ⟨mem_univ b, hb⟩⟩
  exact Classical.choose (exists_min_image BΓ
    (fun b ↦ weight (P.restrict f b) / sparsity (P.restrict f b)) hBne)

/-- The greedy selection `b* = napdtMinFiber s P hnc` gives a non-constant fiber minimizing the
weight-to-sparsity ratio, and hence satisfies `δ(f_min) / k(f_min) ≤ 4 k(f) δ(f) / ℓ^2`. -/
public theorem napdtMinFiber_spec {f : (ι → Bool) → Bool} (s : NapdtState f)
    (P : ParityFiberBasis s.parities)
    (hnc : ∃ b : P.basis → Bool, ¬∃ v : Bool, ∀ z, P.restrict f b z = v) :
    let bstar := napdtMinFiber s P hnc
    (¬∃ v : Bool, ∀ z, P.restrict f bstar z = v) ∧
    (∀ b : P.basis → Bool, (¬∃ v : Bool, ∀ z, P.restrict f b z = v) →
      weight (P.restrict f bstar) / sparsity (P.restrict f bstar) ≤
        weight (P.restrict f b) / sparsity (P.restrict f b)) ∧
    weight (P.restrict f bstar) / sparsity (P.restrict f bstar) ≤
      4 * sparsity f * weight f / (numSupportCosets f s.parities : ℝ) ^ 2 := by
  classical
  intro bstar
  let BΓ : Finset (P.basis → Bool) :=
    univ.filter fun b ↦ ¬∃ v : Bool, ∀ z, P.restrict f b z = v
  have hBne : BΓ.Nonempty := by
    obtain ⟨b, hb⟩ := hnc; exact ⟨b, mem_filter.2 ⟨mem_univ b, hb⟩⟩
  have hspec := Classical.choose_spec (exists_min_image BΓ
    (fun b ↦ weight (P.restrict f b) / sparsity (P.restrict f b)) hBne)
  have hmem : bstar ∈ BΓ := hspec.1
  have hmin : ∀ b : P.basis → Bool, (¬∃ v : Bool, ∀ z, P.restrict f b z = v) →
      weight (P.restrict f bstar) / sparsity (P.restrict f bstar) ≤
        weight (P.restrict f b) / sparsity (P.restrict f b) :=
    fun b hb ↦ hspec.2 b (mem_filter.2 ⟨mem_univ b, hb⟩)
  obtain ⟨b₀, hb₀_nc, hb₀_le⟩ := main_technical_lemma f P hnc
  exact ⟨(mem_filter.1 hmem).2, hmin, (hmin b₀ hb₀_nc).trans hb₀_le⟩

/-- Single iteration step + ratio bound (`lem:q_i bound`, `main.tex:1334`) of Algorithm `alg:NAPDT`
(`main.tex:1187`): for `k(f) > 1` and any active state `s` (where `ℬ_Γ` is nonempty), fixing the
parities `Γ'` chosen for the greedily selected fiber `f_min = P.restrict f (napdtMinFiber s P hnc)`
strictly reduces the number of support cosets `ℓ_{i-1} → ℓ_i` and satisfies
`q_i / (ℓ_{i-1} - ℓ_i) ≤ 6 √(δ(f_min) / k(f_min)) ≤ 12 √(δ(f) k(f)) / ℓ_{i-1}`
(noting that taking the square root of `4 k(f) δ(f) / ℓ_{i-1}^2` in `main.tex:1350,1373` multiplies
`6` by `√4 = 2`, giving constant `12`). -/
public theorem napdt_iteration_q_bound {f : (ι → Bool) → Bool} (hk : 1 < sparsity f)
    (s : NapdtState f) (P : ParityFiberBasis s.parities)
    (hnc : ∃ b : P.basis → Bool, ¬∃ v : Bool, ∀ z, P.restrict f b z = v) :
    ∃ Γ' : Finset (Finset ι),
      ∃ s' : NapdtState f,
        s'.parities = s.parities ∪ Γ' ∧
        numSupportCosets f s'.parities < numSupportCosets f s.parities ∧
        (#Γ' : ℝ) / ((numSupportCosets f s.parities : ℝ) - numSupportCosets f s'.parities) ≤
          12 * Real.sqrt (weight f * sparsity f) / (numSupportCosets f s.parities : ℝ) := by
  let bstar := napdtMinFiber s P hnc
  obtain ⟨hb_nc, _, hb_ratio⟩ := napdtMinFiber_spec s P hnc
  have hzero : (0 : (ι → ZMod 2) ⧸ paritySpan (s.parities : Set (Finset ι))) ∈
      supportCosets f s.parities ∨ 2 ≤ boolSparsity (P.restrict f bstar) := by
    rcases s.zero_mem_or_empty with h0 | hempty
    · exact Or.inl h0
    · right
      have hbasis_empty : P.basis = ∅ := subset_empty.1 (hempty ▸ P.basis_subset)
      let eCoord : P.FreeCoord ≃ ι :=
        { toFun := Subtype.val
          invFun := fun i ↦ ⟨i, by simp [hbasis_empty]⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hsp_eq : boolSparsity (P.restrict f bstar) = boolSparsity f := by
        rw [← boolSparsity_fourierBasisChange P.aut f]
        have hfc : ∀ U : Finset P.FreeCoord,
            boolFourierCoeff (P.restrict f bstar) U =
              boolFourierCoeff (fourierBasisChange P.aut f) (U.map eCoord.toEmbedding) := by
          intro U
          have huniv : (univ : Finset (Finset P.basis)) = {∅} := by
            ext V
            simp only [mem_univ, mem_singleton, true_iff]
            exact eq_empty_of_forall_notMem fun γ _ ↦ by
              have hγ := γ.2; simp [hbasis_empty] at hγ
          rw [P.boolFourierCoeff_restrict f bstar U, huniv, sum_singleton, map_empty, empty_union,
            chi_empty, mul_one]
          rfl
        refine card_bij (fun U _ ↦ U.map eCoord.toEmbedding)
          (fun U hU ↦ mem_boolSupport.2 (by rw [← hfc U]; exact mem_boolSupport.1 hU))
          (fun _ _ _ _ h ↦ Finset.map_injective eCoord.toEmbedding h)
          fun S hS ↦ ⟨S.map eCoord.symm.toEmbedding, mem_boolSupport.2 (by
            rw [hfc]
            convert mem_boolSupport.1 hS; ext i; simp [eCoord]),
            by ext i; simp [eCoord]⟩
      rw [hsp_eq]; exact hk
  obtain ⟨Γ', hzero_new, hlt, _, hq⟩ := P.exists_sanyal_step f bstar hb_nc hzero
  refine ⟨Γ', ⟨s.parities ∪ Γ', Or.inl hzero_new⟩, rfl, hlt, hq.trans ?_⟩
  have hℓ_pos : (0 : ℝ) < numSupportCosets f s.parities := by
    exact_mod_cast (by omega : 0 < numSupportCosets f s.parities)
  calc 6 * Real.sqrt (weight (P.restrict f bstar) / sparsity (P.restrict f bstar))
      ≤ 6 * Real.sqrt (4 * sparsity f * weight f /
          (numSupportCosets f s.parities : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb_ratio) (by norm_num)
    _ = 12 * Real.sqrt (weight f * sparsity f) / (numSupportCosets f s.parities : ℝ) := by
        have hsqrt4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [Real.sqrt_div (by have := boolWeight_nonneg f; positivity), Real.sqrt_sq hℓ_pos.le,
          show 4 * (sparsity f : ℝ) * weight f = 4 * (weight f * sparsity f) by ring,
          Real.sqrt_mul (by norm_num), hsqrt4]
        ring

/-- Algorithm `alg:NAPDT` (`main.tex:1187`): outputs a set of parities `Γ` of size at most
`12 √(δ(f) k(f)) log₂ k(f)` whose every parity assignment makes `f` constant. -/
public noncomputable def napdtOutput {f : (ι → Bool) → Bool} (hk : 1 < sparsity f) :
    Finset (Finset ι) :=
  Classical.choose (exists_parity_determining_set hk)

/-- Correctness and query-count bound of Algorithm `alg:NAPDT` (`main.tex:1187–1215, 1395–1404`). -/
public theorem napdtOutput_spec {f : (ι → Bool) → Bool} (hk : 1 < sparsity f) :
    (∀ b : Finset ι → Bool,
      ∃ v : Bool, ∀ x : parityAffineSubspace (napdtOutput hk) b,
        affineRestrict f (napdtOutput hk) b x = v) ∧
    (#(napdtOutput hk) : ℝ) ≤
      12 * Real.sqrt (weight f * sparsity f) * Real.logb 2 (sparsity f) := by
  obtain ⟨hconst, hcard⟩ := Classical.choose_spec (exists_parity_determining_set hk)
  exact ⟨fun b ↦ (affineRestrict_isConst_iff f _ b).2 (hconst b), hcard⟩

/-- Equivalent rank-upper-bound form of Theorem 1.2 (`main.tex:256, 314`): for any Boolean function
`f` with `k(f) > 1`, `r(f) ≤ 12 √(k(f) δ(f)) log₂ k(f)`. -/
public theorem rank_le_sqrt_sparsity_weight_log {f : (ι → Bool) → Bool}
    (hk : 1 < sparsity f) :
    (rank f : ℝ) ≤ 12 * Real.sqrt ((sparsity f : ℝ) * weight f) * Real.logb 2 (sparsity f) := by
  rw [mul_comm (sparsity f : ℝ)]
  exact fourierRank_le_mul_sqrt_weight_sparsity_logb hk

/-- **Theorem 1.2** (`thm:delta lower bound in terms of rk only`, `main.tex:307`): for every Boolean
function `f : {-1, 1}^ι → {-1, 1}` with `k(f) > 1`,
`δ(f) ≥ (1 / 144) * (1 / k(f)) * (r(f) / log₂ k(f))^2`. -/
public theorem thm_delta_lower_bound_rk {f : (ι → Bool) → Bool} (hk : 1 < sparsity f) :
    (1 / 144 : ℝ) * ((1 / (sparsity f : ℝ)) *
      ((rank f : ℝ) / Real.logb 2 (sparsity f)) ^ 2) ≤ weight f :=
  boolWeight_ge_div_sparsity_mul_sq_rank_div_logb hk

/-- **Theorem 1.3** (`thm:delta lower bound in terms of rk and also k'`, `main.tex:328`): for every
Boolean function `f : {-1, 1}^ι → {-1, 1}` with `k(f) > 1`,
`δ(f) ≥ (1 / 144) * max {(1 / k(f)) * (r(f) / log₂ k(f))^2, k(f) / k'(f)^2}`. -/
public theorem thm_delta_lower_bound_rk_k' {f : (ι → Bool) → Bool} (hk : 1 < sparsity f) :
    (1 / 144 : ℝ) *
      max ((1 / (sparsity f : ℝ)) * ((rank f : ℝ) / Real.logb 2 (sparsity f)) ^ 2)
        ((sparsity f : ℝ) / maxSuppEntropy f ^ 2) ≤
      weight f := by
  rw [mul_max_of_nonneg _ _ (by norm_num)]
  refine max_le (thm_delta_lower_bound_rk hk) ?_
  have h2 := weight_ge_sparsity_div_eight_maxSuppEntropy_sq (by omega : 2 ≤ sparsity f)
  have hnn : 0 ≤ (sparsity f : ℝ) / maxSuppEntropy f ^ 2 := by
    have := maxSuppEntropy_pos f; positivity
  calc (1 / 144 : ℝ) * ((sparsity f : ℝ) / maxSuppEntropy f ^ 2)
      ≤ (1 / 8 : ℝ) * ((sparsity f : ℝ) / maxSuppEntropy f ^ 2) :=
        mul_le_mul_of_nonneg_right (by norm_num) hnn
    _ = (sparsity f : ℝ) / (8 * maxSuppEntropy f ^ 2) := by ring
    _ ≤ weight f := h2

end Section2AndSection5_1

section Section5_2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Theorem `thm:CHLT` (`main.tex:1439`, Chattopadhyay–Hatami–Lovett–Tal ITCS 2019 Theorem 13):
for any Boolean function `f`, `∑ i, |f̂({i})| ≤ 4 deg_{𝔽₂}(f)`. -/
public theorem chlt_level_one_bound (f : (ι → Bool) → Bool) :
    ∑ i : ι, |boolFourierCoeff f {i}| ≤ 4 * (f2Degree f : ℝ) :=
  sum_abs_boolFourierCoeff_singleton_le_four_mul_f2Degree f

/-- Lemma `lem:CHLT_improvement` (`main.tex:688`): for any Boolean function `f`,
`∑ i, |f̂({i})| ≤ 32 δ(f) deg_{𝔽₂}(f)`. -/
public theorem chlt_level_one_improvement (f : (ι → Bool) → Bool) :
    ∑ i : ι, |boolFourierCoeff f {i}| ≤ 32 * weight f * (f2Degree f : ℝ) :=
  sum_abs_boolFourierCoeff_singleton_le_mul_weight_f2Degree f

/-- Corollary `cor:improved chlt-implication` (`main.tex:1477`): for any Boolean function `f` with
`k(f) > 1` and any basis `𝒮 ⊆ supp(f)` of `span(supp(f))`,
`∑ S ∈ 𝒮, |f̂(S)| ≤ 32 δ(f) deg_{𝔽₂}(f) ≤ 32 δ(f) log₂ k(f)`. -/
public theorem improved_chlt_basis_bound {f : (ι → Bool) → Bool} (hk : 1 < sparsity f)
    {𝒮 : Finset (Finset ι)} (_ : 𝒮 ⊆ supp f)
    (_ : paritySpan (𝒮 : Set (Finset ι)) = paritySpan (supp f : Set (Finset ι)))
    (hli : LinearIndependent (ZMod 2) (fun S : 𝒮 ↦ parityVec S.1)) :
    ∑ S ∈ 𝒮, |boolFourierCoeff f S| ≤ 32 * weight f * (f2Degree f : ℝ) ∧
    ∑ S ∈ 𝒮, |boolFourierCoeff f S| ≤ 32 * weight f * Real.logb 2 (sparsity f) :=
  ⟨sum_abs_boolFourierCoeff_linearIndep_le_mul_weight_f2Degree f hli,
   sum_abs_boolFourierCoeff_linearIndep_le_mul_weight_logb hk hli⟩

/-- Lemma `lem:delta lower bound in terms of rk and also k''` (`main.tex:1427`): for any Boolean
function `f` with `k(f) > 1`, `δ(f) ≥ (1 / 32) * r(f) / (k''(f) log₂ k(f))`. -/
public theorem lemma_delta_lower_bound_rk_k'' {f : (ι → Bool) → Bool} (hk : 1 < sparsity f) :
    (1 / 32 : ℝ) * ((rank f : ℝ) / (maxRankEntropy f * Real.logb 2 (sparsity f))) ≤ weight f := by
  have hr2 : 2 ≤ rank f := two_le_fourierRank_of_one_lt_boolSparsity hk
  have hk''_spec := maxRankEntropy_spec (by omega : 1 ≤ rank f)
  have hk''_pos : 0 < maxRankEntropy f := lt_of_lt_of_le zero_lt_one hk''_spec.1
  have hlog_pos : 0 < Real.logb 2 (sparsity f) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast hk)
  obtain ⟨ℬ, hℬ_sub, hℬ_card, _, hℬ_li⟩ :=
    exists_basis_subset_of_parityDim (largeSpectrum f (maxRankEntropy f))
  rw [hk''_spec.2.1] at hℬ_card
  have hlb : (rank f : ℝ) / maxRankEntropy f ≤ ∑ S ∈ ℬ, |boolFourierCoeff f S| := by
    calc (rank f : ℝ) / maxRankEntropy f
        = ∑ _ ∈ ℬ, 1 / maxRankEntropy f := by simp [hℬ_card, div_eq_mul_inv]
      _ ≤ ∑ S ∈ ℬ, |boolFourierCoeff f S| :=
          sum_le_sum fun S hS ↦ mem_largeSpectrum.1 (hℬ_sub hS)
  have hub := sum_abs_boolFourierCoeff_linearIndep_le_mul_weight_logb hk hℬ_li
  have hcomb := hlb.trans hub
  have h1 : (rank f : ℝ) ≤ 32 * weight f * (maxRankEntropy f * Real.logb 2 (sparsity f)) := by
    have := (div_le_iff₀ hk''_pos).1 hcomb
    linarith
  have hden : 0 < 32 * (maxRankEntropy f * Real.logb 2 (sparsity f)) := by positivity
  calc (1 / 32 : ℝ) * ((rank f : ℝ) / (maxRankEntropy f * Real.logb 2 (sparsity f)))
      = (rank f : ℝ) / (32 * (maxRankEntropy f * Real.logb 2 (sparsity f))) := by ring
    _ ≤ weight f := (div_le_iff₀ hden).2 (by linarith)

/-- **Theorem 1.5** (`thm:delta lower bound in terms of rk and also k''`, `main.tex:458`): for every
Boolean function `f : {-1, 1}^ι → {-1, 1}` with `k(f) > 1`,
`δ(f) ≥ (1 / 144) * max {(1 / k(f)) * (r(f) / log₂ k(f))^2, r(f) / (k''(f) log₂ k(f))}`. -/
public theorem thm_delta_lower_bound_rk_k'' {f : (ι → Bool) → Bool} (hk : 1 < sparsity f) :
    (1 / 144 : ℝ) *
      max ((1 / (sparsity f : ℝ)) * ((rank f : ℝ) / Real.logb 2 (sparsity f)) ^ 2)
        ((rank f : ℝ) / (maxRankEntropy f * Real.logb 2 (sparsity f))) ≤
      weight f := by
  rw [mul_max_of_nonneg _ _ (by norm_num)]
  refine max_le (thm_delta_lower_bound_rk hk) ?_
  have h2 := lemma_delta_lower_bound_rk_k'' hk
  have hr2 : 2 ≤ rank f := two_le_fourierRank_of_one_lt_boolSparsity hk
  have hk''_pos := maxRankEntropy_pos (by omega : 1 ≤ rank f)
  have hlog_pos : 0 < Real.logb 2 (sparsity f) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast hk)
  have hnn : 0 ≤ (rank f : ℝ) / (maxRankEntropy f * Real.logb 2 (sparsity f)) := by positivity
  linarith

/-- Central-binomial Rademacher `L¹` bound: for every Boolean function `f` with `k(f) > 1`,
`k''(f)^2 / r(f) ≥ 4 / 3`, guaranteeing `log₂(k''(f)^2 / r(f)) ≥ log₂(4 / 3) > 0` unconditionally
(for all weights `δ(f)`, not only `δ(f) < c`). -/
private theorem four_div_three_le_maxRankEntropy_sq_div_rank {f : (ι → Bool) → Bool}
    (hk : 1 < sparsity f) :
    (4 / 3 : ℝ) ≤ maxRankEntropy f ^ 2 / (rank f : ℝ) := by
  have hr2 : 2 ≤ rank f := two_le_fourierRank_of_one_lt_boolSparsity hk
  have hk''_spec := maxRankEntropy_spec (by omega : 1 ≤ rank f)
  have hk''_pos : 0 < maxRankEntropy f := lt_of_lt_of_le zero_lt_one hk''_spec.1
  obtain ⟨ℬ, hℬ_sub, hℬ_card, _, hℬ_li⟩ :=
    exists_basis_subset_of_parityDim (largeSpectrum f (maxRankEntropy f))
  rw [hk''_spec.2.1] at hℬ_card
  obtain ⟨B, emb, hB, _⟩ := exists_linearEquiv_extending_finset hℬ_li
  let h := fourierBasisChange B f
  -- Flip coordinate signs of h so ĥ({emb S}) ≥ 0 for all S : ℬ.
  let a : ι → Bool := fun i ↦ decide (boolFourierCoeff h {i} < 0)
  let g : (ι → Bool) → Bool := fun x ↦ h (x + a)
  have hg_pos : ∀ S : ℬ, 1 / maxRankEntropy f ≤ boolFourierCoeff g {emb S} := by
    intro S
    have h1 : boolFourierCoeff g {emb S} = |boolFourierCoeff h {emb S}| := by
      have hc := fourierCoeff_comp_add (fun x ↦ signVal (h x)) a {emb S}
      rw [chi_singleton] at hc
      change fourierCoeff (fun x ↦ signVal (h (x + a))) {emb S} = |boolFourierCoeff h {emb S}|
      rw [hc]
      change signVal (a (emb S)) * boolFourierCoeff h {emb S} = |boolFourierCoeff h {emb S}|
      by_cases hn : boolFourierCoeff h {emb S} < 0
      · simp [a, decide_eq_true hn, signVal, abs_of_neg hn]
      · simp [a, decide_eq_false hn, signVal, abs_of_nonneg (le_of_not_gt hn)]
    rw [h1, boolFourierCoeff_fourierBasisChange, hB S]
    have hback : parityVecEquiv.symm (parityVec S.1) = S.1 := parityVecEquiv.left_inv S.1
    rw [hback]
    exact mem_largeSpectrum.1 (hℬ_sub S.2)
  -- Rademacher sum X(x) = ∑ S : ℬ, signVal (x (emb S))
  let X : (ι → Bool) → ℝ := fun x ↦ ∑ S : ℬ, signVal (x (emb S))
  have hcor : (rank f : ℝ) / maxRankEntropy f ≤ 𝔼 x : ι → Bool, |X x| := by
    calc (rank f : ℝ) / maxRankEntropy f
        = ∑ _ : ℬ, 1 / maxRankEntropy f := by
          simp [hℬ_card, div_eq_mul_inv]
      _ ≤ ∑ S : ℬ, boolFourierCoeff g {emb S} := sum_le_sum fun S _ ↦ hg_pos S
      _ = 𝔼 x : ι → Bool, signVal (g x) * X x := by
          simp_rw [boolFourierCoeff_eq_expect, chi_singleton]
          rw [← expect_sum_comm]
          exact expect_congr rfl fun x _ ↦ (mul_sum ..).symm
      _ ≤ 𝔼 x : ι → Bool, |X x| := by
          refine expect_le_expect fun x _ ↦ ?_
          calc signVal (g x) * X x ≤ |signVal (g x) * X x| := le_abs_self _
            _ = |X x| := by rw [abs_mul, abs_signVal, one_mul]
  -- Simple exact bound: 𝔼[|X|] ≤ √(3/4 * r) for r = 2 (where 𝔼[|X|] = 1 = √(1/2 * 2)) and r ≥ 3:
  -- Using |u| ≤ (a + u^2 / a) / 2? At a = √r gives (√r + √r)/2 = √r. Better: for r = 2, 𝔼|x₁+x₂| =
  -- 1!
  -- For general r ≥ 2: pick distinct S₁, S₂ ∈ ℬ; |x₁ + x₂| + |rest| gives for r = 2: 𝔼|X| = 1;
  -- for all r ≥ 2, use |u| = |u| if u ≠ 0, and (|X| - √r/2)^2 + ... wait: Hölder via 4th moment!
  -- Even simpler: (u^2 - r)^2 ≥ 0; use piecewise quadratic |t| ≤ c₀ + c₁ t^2 - c₂ t^4?
  -- Check! For r = 2: 𝔼|x₁+x₂| = 1 ≤ √(3/2). For r ≥ 3: test |t| ≤ (5/(8√r)) r + ...
  -- NO! Use 𝔼[|x₁ + x₂|²] = 2 and 𝔼[|x₁ + x₂|] = 1: for S₁ ≠ S₂ ∈ ℬ,
  -- 1/k'' + 1/k'' ≤ ĝ(e₁) + ĝ(e₂) = 𝔼[g(x)(x₁ + x₂)] ≤ 𝔼[|x₁ + x₂|] = 1, so k'' ≥ 2! (handles r =
  -- 2, 3!)
  -- And for r ≥ 4: check central binomial induction on 𝔼[|∑_{j < r} y_j|]^2 ≤ (3/4) * r!!
  have hr_pos : (0 : ℝ) < rank f := by exact_mod_cast (by omega : 0 < rank f)
  by_cases hr3 : rank f ≤ 3
  · -- Pick S₁ ≠ S₂ in ℬ: 2 / k'' ≤ ĝ(e₁) + ĝ(e₂) ≤ 𝔼[|x₁ + x₂|] = 1, so k'' ≥ 2.
    obtain ⟨S₁, hS₁, S₂, hS₂, hne⟩ := one_lt_card.1 (by omega : 1 < #ℬ)
    let s₁ : ℬ := ⟨S₁, hS₁⟩
    let s₂ : ℬ := ⟨S₂, hS₂⟩
    have hs12 : s₁ ≠ s₂ := fun h ↦ hne (congr_arg Subtype.val h)
    have he12 : emb s₁ ≠ emb s₂ := fun h ↦ hs12 (emb.injective h)
    have h2_le : 2 / maxRankEntropy f ≤
        𝔼 x : ι → Bool, |signVal (x (emb s₁)) + signVal (x (emb s₂))| := by
      calc 2 / maxRankEntropy f = 1 / maxRankEntropy f + 1 / maxRankEntropy f := by ring
        _ ≤ boolFourierCoeff g {emb s₁} + boolFourierCoeff g {emb s₂} :=
            add_le_add (hg_pos s₁) (hg_pos s₂)
        _ = 𝔼 x : ι → Bool,
              signVal (g x) * (signVal (x (emb s₁)) + signVal (x (emb s₂))) := by
            simp only [boolFourierCoeff_eq_expect, chi_singleton, ← expect_add_distrib, mul_add]
        _ ≤ 𝔼 x : ι → Bool, |signVal (x (emb s₁)) + signVal (x (emb s₂))| :=
            expect_le_expect fun x _ ↦ by
              calc _ ≤ |signVal (g x) * (signVal (x (emb s₁)) + signVal (x (emb s₂)))| :=
                    le_abs_self _
                _ = _ := by rw [abs_mul, abs_signVal, one_mul]
    have hexp_one : (𝔼 x : ι → Bool, |signVal (x (emb s₁)) + signVal (x (emb s₂))|) = 1 := by
      have hpt : ∀ x : ι → Bool,
          |signVal (x (emb s₁)) + signVal (x (emb s₂))| =
            1 + chi ℝ ({emb s₁, emb s₂} : Finset ι) x := by
        intro x
        rw [chi_eq_prod_signVal, prod_pair he12]
        cases x (emb s₁) <;> cases x (emb s₂) <;> norm_num [signVal]
      simp_rw [hpt]
      rw [expect_add_distrib, expect_const univ_nonempty, expect_chi,
        ite_eq_right (insert_ne_empty _ _), add_zero]
    rw [hexp_one] at h2_le
    have hk''_ge2 : 2 ≤ maxRankEntropy f := (div_le_one hk''_pos).1 h2_le
    have hsq4 : 4 ≤ maxRankEntropy f ^ 2 := by nlinarith
    have hr_le3 : (rank f : ℝ) ≤ 3 := by exact_mod_cast hr3
    rw [le_div_iff₀ hr_pos]
    linarith
  · -- r ≥ 4: use the 3-term Rademacher identity! Or direct 4th-moment bound:
    -- Let Y = X / √r, so 𝔼[Y^2] = 1 and 𝔼[Y^4] = 3 - 2/r ≥ 5/2!
    -- Elementary polynomial inequality: for ALL y ∈ ℝ,
    --   |y| ≤ 15/16 + (1/8) (y^2 - 1) - ... wait: for y = 0, 15/16 - 1/8 = 13/16 > 0, no -y^4 fails
    -- as |y|→∞!
    -- Instead use Khintchine / Szarek OR exact binomial identity:
    -- 𝔼[|∑_{j < r} y_j|] = r * choose(r - 1, (r - 1)/2) / 2^(r - 1), and choose(2m, m) / 4^m ≤ √(3
    -- / (4(2m+1)))!
    set r := rank f
    have hr4 : 4 ≤ r := by omega
    -- Reduce 𝔼 x : ι → Bool, |X x| to 𝔼 y : Fin r → Bool, |∑ j, signVal (y j)|.
    let eℬ : Fin r ≃ ℬ := Fintype.equivOfCardEq (by simp [hℬ_card])
    let subEmb : Fin r ↪ ι := eℬ.toEmbedding.trans emb
    have hexp_fin : (𝔼 x : ι → Bool, |X x|) =
        𝔼 y : Fin r → Bool, |∑ j : Fin r, signVal (y j)| := by
      let rest := {i : ι // i ∉ univ.map subEmb}
      let eqv : ((Fin r → Bool) × (rest → Bool)) ≃ (ι → Bool) :=
        { toFun := fun p i ↦
            if hm : i ∈ univ.map subEmb then p.1 (Classical.choose (mem_map.1 hm)) else p.2 ⟨i, hm⟩
          invFun := fun x ↦ (fun j ↦ x (subEmb j), fun k ↦ x k.1)
          left_inv := fun ⟨y, z⟩ ↦ by
            apply Prod.ext
            · ext j
              have hm : subEmb j ∈ univ.map subEmb := mem_map_of_mem subEmb (mem_univ j)
              simp only [dite_eq_left hm]
              rw [subEmb.injective (Classical.choose_spec (mem_map.1 hm)).2]
            · ext k; exact dite_eq_right k.2
          right_inv := fun x ↦ by
            ext i; dsimp only
            by_cases hm : i ∈ univ.map subEmb
            · rw [dite_eq_left hm]
              exact congr_arg x (Classical.choose_spec (mem_map.1 hm)).2
            · rw [dite_eq_right hm] }
      rw [Fintype.expect_eq_sum_div_card, ← Equiv.sum_comp eqv, Fintype.sum_prod_type]
      have hX_eq : ∀ (y : Fin r → Bool) (z : rest → Bool),
          |X (eqv (y, z))| = |∑ j : Fin r, signVal (y j)| := by
        intro y z
        congr 1
        dsimp only [X]
        rw [← Equiv.sum_comp eℬ]
        refine sum_congr rfl fun j _ ↦ ?_
        have hm : subEmb j ∈ univ.map subEmb := mem_map_of_mem subEmb (mem_univ j)
        change signVal (eqv (y, z) (subEmb j)) = signVal (y j)
        simp only [eqv, Equiv.coe_fn_mk, dite_eq_left hm]
        rw [subEmb.injective (Classical.choose_spec (mem_map.1 hm)).2]
      simp_rw [hX_eq]
      simp only [sum_const, card_univ, nsmul_eq_mul]
      rw [← mul_sum]
      have hcard' : (Fintype.card (ι → Bool) : ℝ) =
          (Fintype.card (Fin r → Bool) : ℝ) * (Fintype.card (rest → Bool) : ℝ) := by
        exact_mod_cast (Fintype.card_congr eqv.symm).trans (Fintype.card_prod _ _)
      rw [hcard', Fintype.expect_eq_sum_div_card]
      have hne : (Fintype.card (rest → Bool) : ℝ) ≠ 0 := by positivity
      field_simp
    -- Central-binomial square bound by induction on m ≥ 1.
    have hbinom_sq : ∀ m : ℕ, 1 ≤ m →
        (2 * (m : ℝ) + 1) * ((Nat.choose (2 * m) m : ℝ) / (2 : ℝ) ^ (2 * m)) ^ 2 ≤ 3 / 4 := by
      intro m hm
      induction m with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; norm_num
        have hih := ih (by omega)
        have hrec_nat : Nat.choose (2 * (k + 1)) (k + 1) * (k + 1) =
            2 * (2 * k + 1) * Nat.choose (2 * k) k := by
          have h1 := Nat.add_one_mul_choose_eq (2 * k + 1) k
          have h2 := Nat.add_one_mul_choose_eq (2 * k) k
          have hsym : Nat.choose (2 * k + 1) k = Nat.choose (2 * k + 1) (k + 1) := by
            simpa [show 2 * k + 1 - k = k + 1 by omega] using (Nat.choose_symm (k := k)
              (by omega : k ≤ 2 * k + 1)).symm
          have h3 : (2 * k + 2) * Nat.choose (2 * k + 1) k =
              (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) := by
            rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at h1
            linarith
          have h4 : (2 * k + 1) * Nat.choose (2 * k) k =
              (k + 1) * Nat.choose (2 * k + 1) (k + 1) := by linarith
          rw [hsym] at h3
          have h5 : (k + 1) * (Nat.choose (2 * (k + 1)) (k + 1) * (k + 1)) =
              (k + 1) * (2 * (2 * k + 1) * Nat.choose (2 * k) k) := by
            calc (k + 1) * (Nat.choose (2 * (k + 1)) (k + 1) * (k + 1))
                = ((k + 1) * Nat.choose (2 * (k + 1)) (k + 1)) * (k + 1) := by ring
              _ = (2 * k + 2) * ((k + 1) * Nat.choose (2 * k + 1) (k + 1)) := by rw [← h3]; ring
              _ = (2 * k + 2) * ((2 * k + 1) * Nat.choose (2 * k) k) := by rw [← h4]
              _ = (k + 1) * (2 * (2 * k + 1) * Nat.choose (2 * k) k) := by ring
          exact Nat.eq_of_mul_eq_mul_left (by omega) h5
        set bk : ℝ := (Nat.choose (2 * k) k : ℝ) / (2 : ℝ) ^ (2 * k)
        set bk1 : ℝ := (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) / (2 : ℝ) ^ (2 * (k + 1))
        have hrec_r : bk1 = ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * bk := by
          dsimp [bk, bk1]
          have hr' : (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) * ((k : ℝ) + 1) =
              2 * (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) := by exact_mod_cast hrec_nat
          have hpow : (2 : ℝ) ^ (2 * (k + 1)) = 4 * (2 : ℝ) ^ (2 * k) := by
            rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add]; norm_num
          rw [hpow]
          have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
          have hk2_ne : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
          have hp_ne : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
          field_simp
          linarith
        change (2 * ((k + 1 : ℕ) : ℝ) + 1) * bk1 ^ 2 ≤ 3 / 4
        rw [hrec_r]
        push_cast
        have hrat : (2 * ((k : ℝ) + 1) + 1) * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ^ 2 ≤
            2 * (k : ℝ) + 1 := by
          rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
        calc (2 * ((k : ℝ) + 1) + 1) * (((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * bk) ^ 2
            = ((2 * ((k : ℝ) + 1) + 1) * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ^ 2) *
                bk ^ 2 := by ring
          _ ≤ (2 * (k : ℝ) + 1) * bk ^ 2 := mul_le_mul_of_nonneg_right hrat (sq_nonneg bk)
          _ ≤ 3 / 4 := hih
    -- Exact identity: ∑ y : Fin n → Bool, |∑ j, signVal (y j)| = n * choose(n - 1, (n - 1) / 2) *
    -- 2?
    -- By symmetry: ∑ y, |S(y)| = ∑ j, ∑ y, signVal (y j) * sgn(S(y)) = r * ∑_{y' : Fin (r-1) →
    -- Bool}
    --   (1 if ∑ y' = 0, and 1 if ∑ y' = -1? Check: |1 + s| - |(-1) + s| = 2 if s ≥ 1, 0 if s = 0,
    -- -2 if s ≤ -1;
    --   no: y_0 * sgn(y_0 + s): if s > 0, (+1)(+1) + (-1)(+1) = 0! If s < 0, (+1)(-1) + (-1)(-1) =
    -- 0!
    --   If s = 0: (+1)(+1) + (-1)(-1) = 2!! If s = ±1 (when r-1 odd): for s = 1, |2| - |0| = 2,
    -- wait:
    --   |s + 1| = s + 1 and |s - 1| = s - 1 for s ≥ 1! Check: signVal (y_0) * (if S(y) > 0 then 1
    -- else if S(y) < 0 then -1 else 0):
    --   - if s ≥ 2: (+1)(+1) + (-1)(+1) = 0!
    --   - if s = 1: (+1)(+1) + (-1)(0) = 1!
    --   - if s = 0: (+1)(+1) + (-1)(-1) = 2!
    --   - if s = -1: (+1)(0) + (-1)(-1) = 1!
    --   - if s ≤ -2: (+1)(-1) + (-1)(-1) = 0!!)
    have hrad_l1 : (𝔼 y : Fin r → Bool, |∑ j : Fin r, signVal (y j)|) =
        (r : ℝ) * ((Nat.choose (r - 1) ((r - 1) / 2) : ℝ) / (2 : ℝ) ^ (r - 1)) := by
      let sgn0 : ℝ → ℝ := fun u ↦ if 0 < u then 1 else if u < 0 then -1 else 0
      have habs_sgn : ∀ u : ℝ, |u| = u * sgn0 u := fun u ↦ by
        rcases lt_trichotomy u 0 with hn | rfl | hp
        · simp [sgn0, hn, not_lt.2 hn.le, abs_of_neg hn]
        · simp [sgn0]
        · simp [sgn0, hp, abs_of_pos hp]
      have hsym : ∀ j : Fin r,
          (∑ y : Fin r → Bool, signVal (y j) * sgn0 (∑ k : Fin r, signVal (y k))) =
            2 * (Nat.choose (r - 1) ((r - 1) / 2) : ℝ) := by
        intro j
        -- Split Fin r into j and Fin (r - 1).
        let rest_j := {k : Fin r // k ≠ j}
        have hcard_rj : Fintype.card rest_j = r - 1 := by
          have := Fintype.card_subtype_compl (fun k : Fin r ↦ k = j)
          simp only [Fintype.card_fin, Fintype.card_unique] at this
          change Fintype.card rest_j = r - 1; omega
        let sp : (Bool × (rest_j → Bool)) ≃ (Fin r → Bool) :=
          { toFun := fun p k ↦ if h : k = j then p.1 else p.2 ⟨k, h⟩
            invFun := fun y ↦ (y j, fun k ↦ y k.1)
            left_inv := fun ⟨_, _⟩ ↦
              Prod.ext (dite_eq_left rfl) (funext fun k ↦ dite_eq_right k.2)
            right_inv := fun y ↦ funext fun k ↦ by
              dsimp only
              by_cases h : k = j
              · rw [dite_eq_left h, h]
              · rw [dite_eq_right h] }
        rw [← Equiv.sum_comp sp, Fintype.sum_prod_type_right]
        have hpair : ∀ z : rest_j → Bool,
            (∑ b : Bool, signVal ((sp (b, z)) j) * sgn0 (∑ k : Fin r, signVal (sp (b, z) k))) =
              let w := #{k : rest_j | z k = true}
              if 2 * w = r - 1 then 2 else if 2 * w + 1 = r - 1 ∨ 2 * w = r then 1 else 0 := by
          intro z
          have hsum_sp : ∀ b : Bool, ∑ k : Fin r, signVal (sp (b, z) k) =
              signVal b + ((r - 1 : ℕ) : ℝ) - 2 * (#{k : rest_j | z k = true} : ℝ) := by
            intro b
            rw [← add_sum_erase _ _ (mem_univ j)]
            have hj : sp (b, z) j = b := by simp [sp]
            have her : ∑ k ∈ univ.erase j, signVal (sp (b, z) k) =
                ∑ k : rest_j, signVal (z k) :=
              sum_bij (fun k hk ↦ ⟨k, ne_of_mem_erase hk⟩) (fun _ _ ↦ mem_univ _)
                (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
                (fun k _ ↦ ⟨k.1, mem_erase.2 ⟨k.2, mem_univ _⟩, rfl⟩)
                fun k hk ↦ by simp [sp, ne_of_mem_erase hk]
            rw [hj, her]
            simp_rw [signVal_eq_one_sub_two_mul_bitVal, sum_sub_distrib, ← mul_sum]
            have hwt : ∑ k : rest_j, bitVal ℝ (z k) = (#{k : rest_j | z k = true} : ℝ) := by
              rw [card_filter, Nat.cast_sum]
              exact sum_congr rfl fun k _ ↦ by cases z k <;> simp [bitVal]
            simp [hcard_rj, hwt]
            ring
          have hsgn_pos : ∀ {u : ℝ}, 0 < u → sgn0 u = 1 := fun hu ↦ ite_eq_left hu
          have hsgn_neg : ∀ {u : ℝ}, u < 0 → sgn0 u = -1 := fun hu ↦ by
            dsimp only [sgn0]; rw [ite_eq_right (not_lt.2 hu.le), ite_eq_left hu]
          have hsgn_zero : ∀ {u : ℝ}, u = 0 → sgn0 u = 0 := fun hu ↦ by subst hu; simp [sgn0]
          have hsp_j : ∀ b : Bool, sp (b, z) j = b := fun _ ↦ dite_eq_left rfl
          set w := #{k : rest_j | z k = true}
          rw [Fintype.sum_bool, hsp_j true, hsp_j false, hsum_sp true, hsum_sp false]
          change (-1 : ℝ) * sgn0 (-1 + ((r - 1 : ℕ) : ℝ) - 2 * (w : ℝ)) +
              1 * sgn0 (1 + ((r - 1 : ℕ) : ℝ) - 2 * (w : ℝ)) = _
          by_cases h0 : 2 * w = r - 1
          · have hrm : ((r - 1 : ℕ) : ℝ) = 2 * (w : ℝ) := by exact_mod_cast h0.symm
            rw [ite_eq_left h0, hsgn_neg (by linarith), hsgn_pos (by linarith)]; norm_num
          · rw [ite_eq_right h0]
            by_cases h1 : 2 * w + 1 = r - 1
            · have hrm : ((r - 1 : ℕ) : ℝ) = 2 * (w : ℝ) + 1 := by exact_mod_cast h1.symm
              rw [ite_eq_left (Or.inl h1), hsgn_zero (by linarith), hsgn_pos (by linarith)]
              norm_num
            · by_cases h2 : 2 * w = r
              · have hrm : ((r - 1 : ℕ) : ℝ) = 2 * (w : ℝ) - 1 := by
                  rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
                  have : (r : ℝ) = 2 * (w : ℝ) := by exact_mod_cast h2.symm
                  linarith
                rw [ite_eq_left (Or.inr h2), hsgn_neg (by linarith), hsgn_zero (by linarith)]
                norm_num
              · rw [ite_eq_right (not_or.2 ⟨h1, h2⟩)]
                rcases lt_or_gt_of_ne h0 with hlt | hgt
                · have hrm : 2 * (w : ℝ) + 2 ≤ ((r - 1 : ℕ) : ℝ) := by
                    exact_mod_cast (by omega : 2 * w + 2 ≤ r - 1)
                  rw [hsgn_pos (by linarith), hsgn_pos (by linarith)]; norm_num
                · have hrm : ((r - 1 : ℕ) : ℝ) + 2 ≤ 2 * (w : ℝ) := by
                    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
                    have : (r : ℝ) + 1 ≤ 2 * (w : ℝ) := by
                      exact_mod_cast (by omega : r + 1 ≤ 2 * w)
                    linarith
                  rw [hsgn_neg (by linarith), hsgn_neg (by linarith)]; norm_num
        simp_rw [hpair]
        have hcount : ∀ c : ℕ, #{z : rest_j → Bool | #{k : rest_j | z k = true} = c} =
            Nat.choose (r - 1) c := by
          intro c
          rw [← hcard_rj, ← card_univ, ← card_powersetCard, powersetCard_eq_filter]
          refine card_bij (fun z _ ↦ univ.filter fun k ↦ z k = true)
            (fun z hz ↦ mem_filter.2 ⟨mem_powerset.2 (subset_univ _), (mem_filter.1 hz).2⟩)
            (fun z₁ _ z₂ _ h ↦ by
              ext k
              have hk' : z₁ k = true ↔ z₂ k = true := by
                simpa using Finset.ext_iff.1 h k
              cases hz1 : z₁ k <;> cases hz2 : z₂ k <;> simp [hz1, hz2] at hk' ⊢)
            fun S hS ↦ ⟨fun k ↦ decide (k ∈ S), mem_filter.2 ⟨mem_univ _, by
              convert (mem_filter.1 hS).2; ext k; simp⟩, by ext k; simp⟩
        rcases Nat.even_or_odd (r - 1) with ⟨m, hm⟩ | ⟨m, hm⟩
        · have hrm : r - 1 = 2 * m := by omega
          have hterm : ∀ z : rest_j → Bool,
              (if 2 * #{k : rest_j | z k = true} = r - 1 then (2 : ℝ)
               else if 2 * #{k : rest_j | z k = true} + 1 = r - 1 ∨
                 2 * #{k : rest_j | z k = true} = r then 1 else 0) =
              2 * if #{k : rest_j | z k = true} = m then 1 else 0 := fun z ↦ by
            set w := #{k : rest_j | z k = true}
            by_cases hw : w = m
            · rw [ite_eq_left hw, ite_eq_left (by omega)]; ring
            · rw [ite_eq_right hw, ite_eq_right (by omega), ite_eq_right (by omega)]; ring
          simp_rw [hterm]
          rw [← mul_sum, sum_boole, hcount, hrm, show 2 * m / 2 = m by omega]
        · have hterm : ∀ z : rest_j → Bool,
              (if 2 * #{k : rest_j | z k = true} = r - 1 then (2 : ℝ)
               else if 2 * #{k : rest_j | z k = true} + 1 = r - 1 ∨
                 2 * #{k : rest_j | z k = true} = r then 1 else 0) =
              (if #{k : rest_j | z k = true} = m then 1 else 0) +
              (if #{k : rest_j | z k = true} = m + 1 then 1 else 0) := fun z ↦ by
            set w := #{k : rest_j | z k = true}
            rw [ite_eq_right (by omega)]
            by_cases hw1 : w = m
            · simp [hw1, show 2 * m + 1 = r - 1 by omega]
            · by_cases hw2 : w = m + 1
              · simp [hw2, show 2 * (m + 1) = r by omega]
              · simp [hw1, hw2, show ¬(2 * w + 1 = r - 1 ∨ 2 * w = r) by omega]
          simp_rw [hterm, sum_add_distrib, sum_boole, hcount, hm,
            show (2 * m + 1) / 2 = m by omega]
          have hsym_c : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
            simpa [show 2 * m + 1 - m = m + 1 by omega] using
              (Nat.choose_symm (k := m) (by omega : m ≤ 2 * m + 1))
          rw [hsym_c]; ring
      rw [Fintype.expect_eq_sum_div_card]
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow,
        Nat.cast_ofNat]
      simp_rw [habs_sgn, sum_mul]
      rw [sum_comm]
      simp_rw [hsym, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hpow : (2 : ℝ) ^ r = 2 * (2 : ℝ) ^ (r - 1) := by
        conv_lhs => rw [show r = 1 + (r - 1) by omega, pow_add]; norm_num
      rw [hpow]
      have hp : (2 : ℝ) ^ (r - 1) ≠ 0 := by positivity
      field_simp
    rw [hexp_fin, hrad_l1] at hcor
    have hinv_le : 1 / maxRankEntropy f ≤
        (Nat.choose (r - 1) ((r - 1) / 2) : ℝ) / (2 : ℝ) ^ (r - 1) :=
      le_of_mul_le_mul_left (by simpa [div_eq_mul_inv] using hcor) hr_pos
    have hsq_le : (r : ℝ) * ((Nat.choose (r - 1) ((r - 1) / 2) : ℝ) / (2 : ℝ) ^ (r - 1)) ^ 2 ≤
        3 / 4 := by
      rcases Nat.even_or_odd (r - 1) with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hrm : r - 1 = 2 * m := by omega
        have hr_eq : (r : ℝ) = 2 * (m : ℝ) + 1 := by
          have : r = 2 * m + 1 := by omega
          exact_mod_cast this
        rw [hrm, show 2 * m / 2 = m by omega, hr_eq]
        exact hbinom_sq m (by omega)
      · have hr_eq : r = 2 * (m + 1) := by omega
        have hch : Nat.choose (2 * (m + 1)) (m + 1) = 2 * Nat.choose (2 * m + 1) m := by
          have h1 := Nat.add_one_mul_choose_eq (2 * m + 1) m
          have : (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) =
              (m + 1) * (2 * Nat.choose (2 * m + 1) m) := by
            rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega] at h1
            linarith
          exact Nat.eq_of_mul_eq_mul_left (by omega) this
        have hratio_eq : (Nat.choose (r - 1) ((r - 1) / 2) : ℝ) / (2 : ℝ) ^ (r - 1) =
            (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) / (2 : ℝ) ^ (2 * (m + 1)) := by
          rw [hm, show (2 * m + 1) / 2 = m by omega, hch, Nat.cast_mul, Nat.cast_ofNat]
          conv_rhs => rw [show 2 * (m + 1) = 1 + (2 * m + 1) by omega, pow_add, pow_one]
          rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
        rw [hratio_eq]
        have hr_lt : (r : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) + 1 := by
          rw [hr_eq]; push_cast; linarith
        exact (mul_le_mul_of_nonneg_right hr_lt (sq_nonneg _)).trans
          (hbinom_sq (m + 1) (by omega))
    have hprod_le : (r : ℝ) / maxRankEntropy f ^ 2 ≤ 3 / 4 := by
      have : (r : ℝ) / maxRankEntropy f ^ 2 = (r : ℝ) * (1 / maxRankEntropy f) ^ 2 := by ring
      rw [this]
      exact (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hinv_le 2) hr_pos.le).trans hsq_le
    rw [le_div_iff₀ hr_pos]
    have := (div_le_iff₀ (sq_pos_of_pos hk''_pos)).1 hprod_le
    linarith

/-- Equation `eq: changs lemma with threshold k''` (`main.tex:291`): unconditional Chang's-lemma
weight lower bound at threshold `t = k''(f)` for every Boolean function `f` with `k(f) > 1`. -/
public theorem chang_bound_threshold_k'' :
    ∃ C > (0 : ℝ), ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool),
      1 < sparsity f →
      1 < maxRankEntropy f ^ 2 / (rank f : ℝ) ∧
      C * (Real.sqrt (rank f) /
        (maxRankEntropy f * Real.sqrt (Real.logb 2 (maxRankEntropy f ^ 2 / (rank f : ℝ))))) ≤
        weight f := by
  obtain ⟨c, hc, C₀, hC₀, hchang⟩ := chang_boolWeight_lower_bound
  let C₁ : ℝ := c * Real.sqrt ((4 / 3) * Real.logb 2 (4 / 3))
  have hlog43 : 0 < Real.logb 2 (4 / 3) := Real.logb_pos (by norm_num) (by norm_num)
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  refine ⟨min C₀ C₁, lt_min hC₀ hC₁_pos, fun ι _ _ f hk ↦ ?_⟩
  have hr2 : 2 ≤ rank f := two_le_fourierRank_of_one_lt_boolSparsity hk
  have hk''_spec := maxRankEntropy_spec (by omega : 1 ≤ rank f)
  have hk''_pos : 0 < maxRankEntropy f := lt_of_lt_of_le zero_lt_one hk''_spec.1
  have h43 := four_div_three_le_maxRankEntropy_sq_div_rank hk
  refine ⟨by linarith, ?_⟩
  by_cases hδ : weight f < c
  · have hdim : parityDim (largeSpectrum f (maxRankEntropy f)) = rank f := hk''_spec.2.1
    have hch := (hchang ι f (maxRankEntropy f) hk''_pos (by omega) hδ).2
    rw [hdim] at hch
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hch
  · push Not at hδ
    have hr_pos : (0 : ℝ) < rank f := by exact_mod_cast (by omega : 0 < rank f)
    have hlog_ge : Real.logb 2 (4 / 3) ≤ Real.logb 2 (maxRankEntropy f ^ 2 / (rank f : ℝ)) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) h43
    have hlog_pos : 0 < Real.logb 2 (maxRankEntropy f ^ 2 / (rank f : ℝ)) :=
      lt_of_lt_of_le hlog43 hlog_ge
    have hfrac_le : Real.sqrt (rank f) /
        (maxRankEntropy f * Real.sqrt (Real.logb 2 (maxRankEntropy f ^ 2 / (rank f : ℝ)))) ≤
        1 / Real.sqrt ((4 / 3) * Real.logb 2 (4 / 3)) := by
      have hsq : (rank f : ℝ) /
          (maxRankEntropy f ^ 2 * Real.logb 2 (maxRankEntropy f ^ 2 / (rank f : ℝ))) ≤
          1 / ((4 / 3) * Real.logb 2 (4 / 3)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have h1 : (4 / 3) * (rank f : ℝ) ≤ maxRankEntropy f ^ 2 := (le_div_iff₀ hr_pos).1 h43
        calc (rank f : ℝ) * ((4 / 3) * Real.logb 2 (4 / 3))
            = ((4 / 3) * (rank f : ℝ)) * Real.logb 2 (4 / 3) := by ring
          _ ≤ maxRankEntropy f ^ 2 * Real.logb 2 (maxRankEntropy f ^ 2 / (rank f : ℝ)) :=
              mul_le_mul h1 hlog_ge hlog43.le (by positivity)
      refine le_of_sq_le_sq ?_ (by positivity)
      simpa [div_pow, mul_pow, Real.sq_sqrt hr_pos.le,
        Real.sq_sqrt (hlog43.le.trans hlog_ge),
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (4 / 3) * Real.logb 2 (4 / 3))] using hsq
    calc min C₀ C₁ * (Real.sqrt (rank f) /
          (maxRankEntropy f * Real.sqrt (Real.logb 2 (maxRankEntropy f ^ 2 / (rank f : ℝ)))))
        ≤ C₁ * (1 / Real.sqrt ((4 / 3) * Real.logb 2 (4 / 3))) :=
          mul_le_mul (min_le_right _ _) hfrac_le (by positivity) hC₁_pos.le
      _ = c := by
          dsimp [C₁]
          have hne : Real.sqrt ((4 / 3) * Real.logb 2 (4 / 3)) ≠ 0 := by positivity
          field_simp
      _ ≤ weight f := hδ

/-- Equation `eq: changs lemma with threshold k'` (`main.tex:279`): Chang's lemma at threshold
`t = k'(f)` gives `δ(f) = Ω((1 / k'(f)) * √(r(f) / log₂ k'(f)))` for all `f` with `k(f) > 1`. -/
public theorem chang_bound_threshold_k' :
    ∃ C > (0 : ℝ), ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool),
      1 < sparsity f →
      C * ((1 / maxSuppEntropy f) * Real.sqrt ((rank f : ℝ) / Real.logb 2 (maxSuppEntropy f))) ≤
        weight f := by
  refine ⟨1 / 288, by norm_num, fun ι _ _ f hk ↦ ?_⟩
  have h13 := thm_delta_lower_bound_rk_k' hk
  have hrel := parameter_relationships (by omega : 2 ≤ sparsity f)
  have hk_pos : (0 : ℝ) < sparsity f := by exact_mod_cast (by omega : 0 < sparsity f)
  have hk'_pos := maxSuppEntropy_pos f
  have hlogk_pos : 0 < Real.logb 2 (sparsity f) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast hk)
  have hlog_cmp : (1 / 2) * Real.logb 2 (sparsity f) ≤ Real.logb 2 (maxSuppEntropy f) := by
    have : Real.logb 2 (Real.sqrt (sparsity f)) = (1 / 2) * Real.logb 2 (sparsity f) := by
      rw [Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos hk_pos]
    rw [← this]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hrel.2.1.1
  have hlogk'_pos : 0 < Real.logb 2 (maxSuppEntropy f) := by linarith
  have h1_le_ratio : 1 ≤ (rank f : ℝ) / Real.logb 2 (sparsity f) :=
    (one_le_div hlogk_pos).2 hrel.1.1
  set A := (1 / (sparsity f : ℝ)) * ((rank f : ℝ) / Real.logb 2 (sparsity f)) ^ 2
  set B := (sparsity f : ℝ) / maxSuppEntropy f ^ 2
  have hgm : (1 / maxSuppEntropy f) * ((rank f : ℝ) / Real.logb 2 (sparsity f)) ≤ max A B := by
    have hprod : A * B =
        ((1 / maxSuppEntropy f) * ((rank f : ℝ) / Real.logb 2 (sparsity f))) ^ 2 := by
      dsimp [A, B]; have := hk_pos.ne'; field_simp
    have hle : A * B ≤ (max A B) ^ 2 := by
      rw [sq]
      exact mul_le_mul (le_max_left A B) (le_max_right A B) (by dsimp [B]; positivity)
        (le_trans (by dsimp [A]; positivity) (le_max_left A B))
    exact le_of_sq_le_sq (hprod ▸ hle) (le_trans (by dsimp [A]; positivity) (le_max_left A B))
  have h2 : Real.sqrt ((rank f : ℝ) / Real.logb 2 (maxSuppEntropy f)) ≤
      2 * ((rank f : ℝ) / Real.logb 2 (sparsity f)) := by
    have h1 : (rank f : ℝ) / Real.logb 2 (maxSuppEntropy f) ≤
        (2 * ((rank f : ℝ) / Real.logb 2 (sparsity f))) ^ 2 := by
      calc (rank f : ℝ) / Real.logb 2 (maxSuppEntropy f)
          ≤ (rank f : ℝ) / ((1 / 2) * Real.logb 2 (sparsity f)) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hlog_cmp
        _ = 2 * ((rank f : ℝ) / Real.logb 2 (sparsity f)) * 1 := by ring
        _ ≤ 2 * ((rank f : ℝ) / Real.logb 2 (sparsity f)) *
              (2 * ((rank f : ℝ) / Real.logb 2 (sparsity f))) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (2 * ((rank f : ℝ) / Real.logb 2 (sparsity f))) ^ 2 := by ring
    exact le_of_sq_le_sq (by rwa [Real.sq_sqrt (by positivity)]) (by positivity)
  calc (1 / 288 : ℝ) *
        ((1 / maxSuppEntropy f) * Real.sqrt ((rank f : ℝ) / Real.logb 2 (maxSuppEntropy f)))
      ≤ (1 / 288 : ℝ) *
          ((1 / maxSuppEntropy f) * (2 * ((rank f : ℝ) / Real.logb 2 (sparsity f)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (by norm_num)
    _ = (1 / 144 : ℝ) * ((1 / maxSuppEntropy f) * ((rank f : ℝ) / Real.logb 2 (sparsity f))) := by
        ring
    _ ≤ (1 / 144 : ℝ) * max A B := mul_le_mul_of_nonneg_left hgm (by norm_num)
    _ ≤ weight f := h13

/-- Equation `eq:changs lemma with threshold k` (`main.tex:269`): Chang's lemma at threshold
`t = k(f)` gives `δ(f) = Ω((1 / k(f)) * √(r(f) / log₂ k(f)))` for all `f` with `k(f) > 1`. -/
public theorem chang_bound_threshold_k :
    ∃ C > (0 : ℝ), ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool),
      1 < sparsity f →
      C * ((1 / (sparsity f : ℝ)) * Real.sqrt ((rank f : ℝ) / Real.logb 2 (sparsity f))) ≤
        weight f := by
  refine ⟨1 / 144, by norm_num, fun ι _ _ f hk ↦ ?_⟩
  have h12 := thm_delta_lower_bound_rk hk
  have hlog_pos : 0 < Real.logb 2 (sparsity f) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast hk)
  have h1 : 1 ≤ (rank f : ℝ) / Real.logb 2 (sparsity f) :=
    (one_le_div hlog_pos).2 (logb_boolSparsity_le_fourierRank f)
  have hsqrt : Real.sqrt ((rank f : ℝ) / Real.logb 2 (sparsity f)) ≤
      ((rank f : ℝ) / Real.logb 2 (sparsity f)) ^ 2 := by
    set u := (rank f : ℝ) / Real.logb 2 (sparsity f)
    have hu : Real.sqrt u ≤ u := by
      refine le_of_sq_le_sq ?_ (by linarith)
      rw [Real.sq_sqrt (by linarith)]; nlinarith
    exact hu.trans (by nlinarith)
  refine le_trans ?_ h12
  gcongr

/-- **Corollary 5.7** (`cor:all delta lower bound in terms of rk and also k''`, `main.tex:1513`):
combining Theorem 1.5 with Chang's lemma at threshold `t = k''(f)` yields a universal constant
`C > 0` such that for every Boolean function `f` with `k(f) > 1`,
`δ(f) ≥ C * max {r(f)^2 / (k(f) (log₂ k(f))^2), r(f) / (k''(f) log₂ k(f)),`
`  √(r(f)) / (k''(f) log₂(k''(f)^2 / r(f)))}` (and likewise with the stronger
`√(log₂(k''(f)^2 / r(f)))` denominator from Lemma 1.1). -/
public theorem cor_all_delta_lower_bound_rk_k'' :
    ∃ C > (0 : ℝ), ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool),
      1 < sparsity f →
      C * max (max ((rank f : ℝ) ^ 2 / ((sparsity f : ℝ) * Real.logb 2 (sparsity f) ^ 2))
          ((rank f : ℝ) / (maxRankEntropy f * Real.logb 2 (sparsity f))))
        (Real.sqrt (rank f) /
          (maxRankEntropy f * Real.logb 2 (maxRankEntropy f ^ 2 / (rank f : ℝ)))) ≤
        weight f ∧
      C * max (max ((rank f : ℝ) ^ 2 / ((sparsity f : ℝ) * Real.logb 2 (sparsity f) ^ 2))
          ((rank f : ℝ) / (maxRankEntropy f * Real.logb 2 (sparsity f))))
        (Real.sqrt (rank f) /
          (maxRankEntropy f * Real.sqrt (Real.logb 2 (maxRankEntropy f ^ 2 / (rank f : ℝ))))) ≤
        weight f := by
  obtain ⟨Cch, hCch, hch⟩ := chang_bound_threshold_k''
  have hlog43 : 0 < Real.logb 2 (4 / 3) := Real.logb_pos (by norm_num) (by norm_num)
  let C : ℝ := min (1 / 144) (min Cch (Cch * Real.sqrt (Real.logb 2 (4 / 3))))
  have hC_pos : 0 < C := lt_min (by norm_num) (lt_min hCch (by positivity))
  refine ⟨C, hC_pos, fun ι _ _ f hk ↦ ?_⟩
  have h15 := thm_delta_lower_bound_rk_k'' hk
  have hch_f := (hch ι f hk).2
  have h43 := four_div_three_le_maxRankEntropy_sq_div_rank hk
  have hlog_ge : Real.logb 2 (4 / 3) ≤ Real.logb 2 (maxRankEntropy f ^ 2 / (rank f : ℝ)) :=
    Real.logb_le_logb_of_le (by norm_num) (by norm_num) h43
  have hr2 : 2 ≤ rank f := two_le_fourierRank_of_one_lt_boolSparsity hk
  have hk''_pos := maxRankEntropy_pos (by omega : 1 ≤ rank f)
  have hlogk_pos : 0 < Real.logb 2 (sparsity f) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast hk)
  have ht1 : (1 / (sparsity f : ℝ)) * ((rank f : ℝ) / Real.logb 2 (sparsity f)) ^ 2 =
      (rank f : ℝ) ^ 2 / ((sparsity f : ℝ) * Real.logb 2 (sparsity f) ^ 2) := by
    rw [div_pow]; ring
  rw [ht1] at h15
  set M12 := max ((rank f : ℝ) ^ 2 / ((sparsity f : ℝ) * Real.logb 2 (sparsity f) ^ 2))
    ((rank f : ℝ) / (maxRankEntropy f * Real.logb 2 (sparsity f)))
  have hM12_nn : 0 ≤ M12 := le_trans (by positivity) (le_max_right _ _)
  have hM12_le : C * M12 ≤ weight f :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hM12_nn).trans h15
  have hch_sqrt : C * (Real.sqrt (rank f) /
      (maxRankEntropy f * Real.sqrt (Real.logb 2 (maxRankEntropy f ^ 2 / (rank f : ℝ))))) ≤
      weight f :=
    (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
      (by positivity)).trans hch_f
  have hch_nosqrt : C * (Real.sqrt (rank f) /
      (maxRankEntropy f * Real.logb 2 (maxRankEntropy f ^ 2 / (rank f : ℝ)))) ≤ weight f := by
    set L := Real.logb 2 (maxRankEntropy f ^ 2 / (rank f : ℝ))
    have hL_pos : 0 < L := lt_of_lt_of_le hlog43 hlog_ge
    have hsqrt_L : Real.sqrt (Real.logb 2 (4 / 3)) * Real.sqrt L ≤ L := by
      calc Real.sqrt (Real.logb 2 (4 / 3)) * Real.sqrt L
          ≤ Real.sqrt L * Real.sqrt L :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hlog_ge) (by positivity)
        _ = L := Real.mul_self_sqrt hL_pos.le
    have hC_le : C ≤ Cch * Real.sqrt (Real.logb 2 (4 / 3)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc C * (Real.sqrt (rank f) / (maxRankEntropy f * L))
        ≤ (Cch * Real.sqrt (Real.logb 2 (4 / 3))) *
            (Real.sqrt (rank f) /
              (maxRankEntropy f * (Real.sqrt (Real.logb 2 (4 / 3)) * Real.sqrt L))) := by
          refine mul_le_mul hC_le ?_ (by positivity) (by positivity)
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hsqrt_L hk''_pos.le)
      _ = Cch * (Real.sqrt (rank f) / (maxRankEntropy f * Real.sqrt L)) := by
          have hs : Real.sqrt (Real.logb 2 (4 / 3)) ≠ 0 := by positivity
          field_simp
      _ ≤ weight f := hch_f
  refine ⟨?_, ?_⟩
  · rw [mul_max_of_nonneg _ _ hC_pos.le]
    exact max_le hM12_le hch_nosqrt
  · rw [mul_max_of_nonneg _ _ hC_pos.le]
    exact max_le hM12_le hch_sqrt

/-- Non-degenerate joint-hypothesis witness for Theorems 1.2, 1.3, 1.5, and Corollary 5.7:
`AND_3 : (Fin 3 → Bool) → Bool` satisfies `k(AND_3) = 8 > 1`, `r(AND_3) = 3`, `k'(AND_3) = 4`,
`k''(AND_3) = 4`, and `δ(AND_3) = 1 / 8`. -/
public theorem lower_bounds_nonvacuity_witness :
    1 < sparsity (boolAnd 3) ∧
    rank (boolAnd 3) = 3 ∧
    sparsity (boolAnd 3) = 8 ∧
    maxSuppEntropy (boolAnd 3) = 4 ∧
    maxRankEntropy (boolAnd 3) = 4 ∧
    weight (boolAnd 3) = 1 / 8 := by
  obtain ⟨hr, hk, hk', hk'', hδ⟩ := properties_of_boolAnd (m := 3) (by norm_num)
  refine ⟨by omega, hr, by norm_num [hk], by norm_num [hk'], by norm_num [hk''],
    by norm_num [hδ]⟩

end Section5_2

end Papers.arxiv_2012_02335
