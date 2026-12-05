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

public import PaperLib.Combinatorics.BooleanFunction.ChangLemma
public import PaperLib.Combinatorics.BooleanFunction.ConstantSubspace
public import PaperLib.Combinatorics.BooleanFunction.FirstLevelDegree
public import PaperLib.Combinatorics.BooleanFunction.FourierMeasures
public import PaperLib.Combinatorics.BooleanFunction.ParitySpace
public import PaperLib.Combinatorics.BooleanFunction.RankSparsity

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries, Standard Boolean Functions, and Equivalence of Chang's Lemma (`arXiv:2012.02335`)

This module formalizes Section 1 (Lemma `lem:chang` and threshold equations
`eq:changs lemma with threshold k`, `eq: changs lemma with threshold k'`,
`eq: changs lemma with threshold k''`), Section 4 (`sec:prelims`), and Appendix A
(`sec: appendix`) of Sourav Chakraborty, Nikhil S. Mande, Rajat Mittal, Tulasimohan Molli,
Manaswi Paraashar, and Swagato Sanyal, *"Tight Chang's-lemma-type bounds for Boolean functions"*
(`arXiv:2012.02335`), under standard Lean axioms.

Boolean inputs `{-1, 1}^ι` are modeled via the canonical cube `ι → Bool` (with `false ↔ +1` and
`true ↔ -1` under `Cslib.BitString.signVal`), using `Cslib.BitString.chi` for parity characters and
`Cslib.BitString.fourierCoeff` for Walsh–Fourier coefficients.

## Source correspondence (`main.tex`, `arXiv:2012.02335`)

* `lem:chang` (`main.tex:234`), `lem:chang original` (`main.tex:2811`),
  `lem:chang restate` (`main.tex:2819`), `clm:monotone` (`main.tex:2827`), and their equivalence
  (`main.tex:2839`).
* `defi:weight` (`main.tex:794`), `obs:weight, empty Fourier` (`main.tex:802`),
  `defi: Fouriersupport` (`main.tex:809`), `defi:sparsity` (`main.tex:821`),
  `thm:Parseval` (`main.tex:831`), `lem:uncertainity principle` (`main.tex:840`),
  `lem:granularity` (`main.tex:847`), `lem:ftwodeg and Fourier sparsity` (`main.tex:852`),
  `thm:ftwo_deg_does_not_change` (`main.tex:860`), `cor:chlt-implication` (`main.tex:885`),
  restriction and affine restriction (`main.tex:893–902`).
* `boolAnd`, `fact:Fourier AND` (`main.tex:911`), `defi:bent` (`main.tex:922`),
  `obs: bentfcoeffs` (`main.tex:927`), `defi:ind` (`main.tex:932`),
  `obs:indexpansion` (`main.tex:945`), `defi:Addressing` (`main.tex:952`),
  `obs:sum_b char = 0 ` (`main.tex:961`), `obs:addexpansion` (`main.tex:967`),
  `defi:composedaddressing` (`main.tex:976`).
* `defi:rank` (`main.tex:988`), `thm:Sanyal-original` (`main.tex:998`),
  `obs: napdt_implies_rank_ub` (`main.tex:1007`),
  `defi:max entropy, max rank entropy` (`main.tex:1014`),
  `lem:relationships between rk and k'` (`main.tex:1030`),
  `claim:delta at least k/k'^2` (`main.tex:1086`),
  `claim:lone_le_sqrt_kdelta` (`main.tex:1106`),
  `obs:properties of AND, Bent and Addressing` (`main.tex:1133`).
-/

public section

namespace Papers.arxiv_2012_02335

open Cslib Cslib.BitString Finset PaperLib PaperLib.BooleanFunction
open scoped BigOperators

section FourierPreliminaries

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Weight `δ(f) = Pr_x[f(x) = -1]` of a Boolean function (`defi:weight`, `main.tex:794`). -/
public noncomputable abbrev weight (f : (ι → Bool) → Bool) : ℝ :=
  boolWeight f

/-- Fourier support `supp(f) = {S ⊆ ι : f̂(S) ≠ 0}` of a real-valued function on the Boolean cube
(`defi: Fouriersupport`, `main.tex:809`). -/
public noncomputable abbrev realFourierSupport (f : (ι → Bool) → ℝ) : Finset (Finset ι) :=
  fourierSupport f

/-- Fourier sparsity `k(f) = |supp(f)|` of a real-valued function on the Boolean cube
(`defi:sparsity`, `main.tex:821`). -/
public noncomputable abbrev realFourierSparsity (f : (ι → Bool) → ℝ) : ℕ :=
  fourierSparsity f

/-- Fourier support `supp(f)` of a `±1` Boolean function (`defi: Fouriersupport`,
`main.tex:809`). -/
public noncomputable abbrev supp (f : (ι → Bool) → Bool) : Finset (Finset ι) :=
  boolSupport f

/-- Fourier sparsity `k(f) = |supp(f)|` of a `±1` Boolean function (`defi:sparsity`,
`main.tex:821`). -/
public noncomputable abbrev sparsity (f : (ι → Bool) → Bool) : ℕ :=
  boolSparsity f

/-- Fourier rank `r(f) = dim_{𝔽₂}(span(supp(f)))` of a Boolean function (`defi:rank`,
`main.tex:988`). -/
public noncomputable abbrev rank (f : (ι → Bool) → Bool) : ℕ :=
  fourierRank f

/-- Observation `obs:weight, empty Fourier` (`main.tex:802`): `f̂(∅) = 1 - 2 δ(f)`. -/
public theorem fourierCoeff_empty_eq_one_sub_two_weight (f : (ι → Bool) → Bool) :
    boolFourierCoeff f ∅ = 1 - 2 * weight f :=
  boolFourierCoeff_empty f

/-- Parseval's identity (`thm:Parseval`, `main.tex:831`): `∑ S, f̂(S)^2 = 1`. -/
public theorem parseval (f : (ι → Bool) → Bool) :
    ∑ S : Finset ι, boolFourierCoeff f S ^ 2 = 1 :=
  sum_boolFourierCoeff_sq f

/-- Uncertainty principle (`lem:uncertainity principle`, `main.tex:840`): any nonzero function
`f : (ι → Bool) → ℝ` satisfies `Pr_x[f(x) ≠ 0] ≥ 1 / k(f)`. -/
public theorem uncertainty_principle_lemma {f : (ι → Bool) → ℝ} (hf : f ≠ 0) :
    (1 : ℝ) / realFourierSparsity f ≤ (dens {x : ι → Bool | f x ≠ 0} : ℝ) :=
  uncertainty_principle hf

/-- Granularity lemma (`lem:granularity`, `main.tex:847`, Gopalan et al. 2011 Theorem 8.1): for any
Boolean function `f` with `k(f) ≥ 2` and any `S`, `|f̂(S)|` is an integral multiple of
`2 ^ (1 - ⌊log₂ k(f)⌋)`. -/
public theorem granularity_lemma {f : (ι → Bool) → Bool} (hk : 2 ≤ sparsity f) (S : Finset ι) :
    ∃ z : ℤ,
      |boolFourierCoeff f S| = (z : ℝ) * (2 : ℝ) ^ (1 - (Nat.log 2 (sparsity f) : ℤ)) := by
  obtain ⟨m, hm⟩ := exists_nat_mul_abs_boolFourierCoeff hk S
  exact ⟨(m : ℤ), by simpa using hm⟩

/-- `𝔽₂`-degree vs. Fourier sparsity (`lem:ftwodeg and Fourier sparsity`, `main.tex:852`): for any
Boolean function `f` with `k(f) > 1`, `deg_{𝔽₂}(f) ≤ log₂ k(f)`. -/
public theorem f2Degree_le_log_sparsity {f : (ι → Bool) → Bool} (hk : 1 < sparsity f) :
    (f2Degree f : ℝ) ≤ Real.logb 2 (sparsity f) :=
  f2Degree_le_logb_boolSparsity hk

/-- Claim `thm:ftwo_deg_does_not_change` (`main.tex:860`): given an invertible `𝔽₂`-linear operator
`B`, the unique function `f_B` with Fourier coefficients `f̂_B(α) = f̂(B α)` is `±1` Boolean-valued
(realized by `fourierBasisChange B f`) and satisfies `deg_{𝔽₂}(f_B) = deg_{𝔽₂}(f)`. -/
public theorem f2Degree_invariant_of_fourier_basis_change
    (f : (ι → Bool) → Bool) (B : (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2)) :
    ∃ fB : (ι → Bool) → Bool,
      (∀ S : Finset ι,
        boolFourierCoeff fB S = boolFourierCoeff f (parityVecEquiv.symm (B (parityVec S)))) ∧
      f2Degree fB = f2Degree f :=
  ⟨fourierBasisChange B f, boolFourierCoeff_fourierBasisChange B f,
    f2Degree_fourierBasisChange B f⟩

/-- Corollary `cor:chlt-implication` (`main.tex:885`): for any Boolean function `f` with `k(f) > 1`
and any basis `𝒮 ⊆ supp(f)` of `span(supp(f))`, `∑ S ∈ 𝒮, |f̂(S)| ≤ 4 log₂ k(f)`. -/
public theorem sum_abs_fourierCoeff_basis_le_four_log_sparsity
    {f : (ι → Bool) → Bool} (hk : 1 < sparsity f) {𝒮 : Finset (Finset ι)}
    (_ : 𝒮 ⊆ supp f) (_ : paritySpan (𝒮 : Set (Finset ι)) = paritySpan (supp f : Set (Finset ι)))
    (hli : LinearIndependent (ZMod 2) (fun S : 𝒮 ↦ parityVec S.1)) :
    ∑ S ∈ 𝒮, |boolFourierCoeff f S| ≤ 4 * Real.logb 2 (sparsity f) :=
  sum_abs_boolFourierCoeff_linearIndep_le_four_mul_logb hk hli

/-- Restriction `f|_A : A → Bool` of a Boolean function `f` to a subset `A` (`main.tex:893`). -/
public def restrictToSet (f : (ι → Bool) → Bool) (A : Set (ι → Bool)) : A → Bool :=
  fun x ↦ f x.1

/-- Affine subspace `{x : ∀ γ ∈ Γ, parityOn γ x = b γ}` obtained by fixing a set of parities `Γ`
according to an assignment `b` (`main.tex:897`). -/
public def parityAffineSubspace (Γ : Finset (Finset ι)) (b : Finset ι → Bool) :
    Set (ι → Bool) :=
  {x | ∀ γ ∈ Γ, parityOn γ x = b γ}

/-- Affine restriction `f|_{(Γ, b)}` of a Boolean function `f` to the affine subspace determined by
`(Γ, b)` (`main.tex:897`). -/
public def affineRestrict (f : (ι → Bool) → Bool) (Γ : Finset (Finset ι))
    (b : Finset ι → Bool) : parityAffineSubspace Γ b → Bool :=
  restrictToSet f (parityAffineSubspace Γ b)

omit [Fintype ι] [DecidableEq ι] in
@[simp]
public theorem affineRestrict_apply (f : (ι → Bool) → Bool) (Γ : Finset (Finset ι))
    (b : Finset ι → Bool) (x : parityAffineSubspace Γ b) :
    affineRestrict f Γ b x = f x.1 := by
  unfold affineRestrict restrictToSet; rfl

omit [Fintype ι] [DecidableEq ι] in
/-- `affineRestrict f Γ b` is constant iff `IsConstantOnParityFiber f Γ b`. -/
public theorem affineRestrict_isConst_iff (f : (ι → Bool) → Bool) (Γ : Finset (Finset ι))
    (b : Finset ι → Bool) :
    (∃ v : Bool, ∀ x : parityAffineSubspace Γ b, affineRestrict f Γ b x = v) ↔
      IsConstantOnParityFiber f Γ b := by
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v, fun x hx ↦ hv ⟨x, hx⟩⟩
  · rintro ⟨v, hv⟩
    exact ⟨v, fun x ↦ hv x.1 x.2⟩

/-- Sanyal's original theorem (`thm:Sanyal-original`, `main.tex:998`): for any Boolean function `f`
with `k(f) > 1`, `r(f) ≤ 12 * √(k(f)) * log₂ k(f)`. -/
public theorem sanyal_rank_upper_bound {f : (ι → Bool) → Bool} (hk : 1 < sparsity f) :
    (rank f : ℝ) ≤ 12 * Real.sqrt (sparsity f) * Real.logb 2 (sparsity f) :=
  fourierRank_le_mul_sqrt_sparsity_logb hk

/-- Observation `obs: napdt_implies_rank_ub` (`main.tex:1007`): if `f|_{(Γ, b)}` is constant for all
assignments `b`, then `r(f) ≤ |Γ|`. -/
public theorem rank_le_card_of_affineRestrict_const {f : (ι → Bool) → Bool}
    {Γ : Finset (Finset ι)}
    (hconst : ∀ b : Finset ι → Bool,
      ∃ v : Bool, ∀ x : parityAffineSubspace Γ b, affineRestrict f Γ b x = v) :
    rank f ≤ #Γ :=
  fourierRank_le_card_of_constant_on_all_fibers fun b ↦
    (affineRestrict_isConst_iff f Γ b).1 (hconst b)

/-- Claim `claim:lone_le_sqrt_kdelta` (`main.tex:1106`): for any Boolean function `f` with positive
weight (in particular whenever `k(f) ≥ 2`), `‖f̂‖₁ ≤ 3 √(k(f) δ(f))`. -/
public theorem spectralNorm_le_three_sqrt_sparsity_mul_weight {f : (ι → Bool) → Bool}
    (hδ : 0 < weight f) :
    boolSpectralNorm f ≤ 3 * Real.sqrt ((sparsity f : ℝ) * weight f) :=
  boolSpectralNorm_le_three_mul_sqrt hδ

end FourierPreliminaries

section EntropyMeasures

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Fourier max-supp-entropy `k'(f) = max_{S ∈ supp(f)} (1 / |f̂(S)|)`
(`defi:max entropy, max rank entropy`, `main.tex:1014`). -/
public noncomputable def maxSuppEntropy (f : (ι → Bool) → Bool) : ℝ :=
  (supp f).sup' (card_pos.1 (boolSparsity_pos f)) fun S ↦ 1 / |boolFourierCoeff f S|

/-- Fourier max-rank-entropy `k''(f) = min {t > 0 : dim(𝒮_t(f)) = r(f)}`
(`defi:max entropy, max rank entropy`, `main.tex:1024`). -/
public noncomputable def maxRankEntropy (f : (ι → Bool) → Bool) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ parityDim (largeSpectrum f t) = rank f}

/-- `maxRankEntropy` agrees for any two Boolean functions whose full-rank spectrum threshold sets
coincide. -/
public theorem maxRankEntropy_congr {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    {f : (ι → Bool) → Bool} {g : (ι' → Bool) → Bool}
    (h : ∀ t : ℝ, 0 < t →
      (parityDim (largeSpectrum f t) = rank f ↔ parityDim (largeSpectrum g t) = rank g)) :
    maxRankEntropy f = maxRankEntropy g := by
  unfold maxRankEntropy
  congr 1
  ext t
  exact and_congr_right (h t)

/-- Every `S ∈ supp(f)` satisfies `1 / |f̂(S)| ≤ k'(f)`, i.e. `1 / k'(f) ≤ |f̂(S)|`. -/
public theorem inv_abs_le_maxSuppEntropy {f : (ι → Bool) → Bool} {S : Finset ι}
    (hS : S ∈ supp f) :
    1 / |boolFourierCoeff f S| ≤ maxSuppEntropy f :=
  le_sup' (fun T ↦ 1 / |boolFourierCoeff f T|) hS

/-- `maxSuppEntropy f` is achieved by some `S ∈ supp(f)`. -/
public theorem exists_mem_supp_maxSuppEntropy (f : (ι → Bool) → Bool) :
    ∃ S ∈ supp f, 1 / |boolFourierCoeff f S| = maxSuppEntropy f := by
  obtain ⟨S, hS, heq⟩ :=
    exists_mem_eq_sup' (card_pos.1 (boolSparsity_pos f)) fun T ↦ 1 / |boolFourierCoeff f T|
  exact ⟨S, hS, heq.symm⟩

/-- `1 ≤ k'(f)` (and hence `0 < k'(f)`) for every Boolean function `f`. -/
public theorem one_le_maxSuppEntropy (f : (ι → Bool) → Bool) : 1 ≤ maxSuppEntropy f := by
  obtain ⟨S, hS, hSe⟩ := exists_mem_supp_maxSuppEntropy f
  rw [← hSe]
  exact one_le_one_div (abs_pos.2 (mem_boolSupport.1 hS)) (abs_boolFourierCoeff_le_one f S)

public theorem maxSuppEntropy_pos (f : (ι → Bool) → Bool) : 0 < maxSuppEntropy f :=
  lt_of_lt_of_le zero_lt_one (one_le_maxSuppEntropy f)

/-- For every `S ∈ supp(f)`, `1 / k'(f) ≤ |f̂(S)|`. -/
public theorem one_div_maxSuppEntropy_le_abs {f : (ι → Bool) → Bool} {S : Finset ι}
    (hS : S ∈ supp f) :
    1 / maxSuppEntropy f ≤ |boolFourierCoeff f S| := by
  have habs_pos : 0 < |boolFourierCoeff f S| := abs_pos.2 (mem_boolSupport.1 hS)
  have h := inv_abs_le_maxSuppEntropy hS
  rw [one_div_le (maxSuppEntropy_pos f) habs_pos]
  simpa [one_div] using h

/-- Equivalence of the two definitions of `k'(f)` in `defi:max entropy, max rank entropy`
(`main.tex:1018–1023`): for `t > 0`, `𝒮_t(f) = supp(f)` if and only if `k'(f) ≤ t`, so `k'(f)` is
the least positive threshold `t` with `𝒮_t(f) = supp(f)`. -/
public theorem largeSpectrum_eq_supp_iff {f : (ι → Bool) → Bool} {t : ℝ} (ht : 0 < t) :
    largeSpectrum f t = supp f ↔ maxSuppEntropy f ≤ t := by
  constructor
  · intro heq
    refine sup'_le _ _ fun S hS ↦ ?_
    have hmem : S ∈ largeSpectrum f t := heq ▸ hS
    rw [mem_largeSpectrum] at hmem
    have habs_pos : 0 < |boolFourierCoeff f S| := abs_pos.2 (mem_boolSupport.1 hS)
    exact (one_div_le habs_pos ht).2 hmem
  · intro hle
    apply Subset.antisymm (largeSpectrum_subset_boolSupport ht)
    intro S hS
    rw [mem_largeSpectrum]
    exact (one_div_le_one_div_of_le (maxSuppEntropy_pos f) hle).trans
      (one_div_maxSuppEntropy_le_abs hS)

public theorem largeSpectrum_maxSuppEntropy (f : (ι → Bool) → Bool) :
    largeSpectrum f (maxSuppEntropy f) = supp f :=
  (largeSpectrum_eq_supp_iff (maxSuppEntropy_pos f)).2 le_rfl

/-- Exact characterization helper for `k'(f)`. -/
public theorem maxSuppEntropy_eq_iff {f : (ι → Bool) → Bool} {v : ℝ} (hv : 0 < v) :
    maxSuppEntropy f = v ↔
      (∀ S ∈ supp f, 1 / v ≤ |boolFourierCoeff f S|) ∧
      (∃ S ∈ supp f, |boolFourierCoeff f S| = 1 / v) := by
  constructor
  · rintro rfl
    refine ⟨fun _ hS ↦ one_div_maxSuppEntropy_le_abs hS, ?_⟩
    obtain ⟨S, hS, heq⟩ := exists_mem_supp_maxSuppEntropy f
    refine ⟨S, hS, ?_⟩
    rw [← heq, one_div_one_div]
  · rintro ⟨hall, S, hS, hSe⟩
    apply le_antisymm
    · refine sup'_le _ _ fun T hT ↦ ?_
      have hp : 0 < |boolFourierCoeff f T| := abs_pos.2 (mem_boolSupport.1 hT)
      exact (one_div_le hp hv).2 (hall T hT)
    · have := inv_abs_le_maxSuppEntropy hS
      rwa [hSe, one_div_one_div] at this

/-- Attainment of the minimum in `maxRankEntropy`: for every non-constant Boolean function `f`
(i.e. `1 ≤ r(f)`), `k''(f)` belongs to `{1 / |f̂(S)| : S ∈ supp(f)}`, satisfies `k''(f) ≥ 1`,
achieves `dim(𝒮_{k''(f)}(f)) =
  r(f)`, and satisfies `dim(𝒮_t(f)) < r(f)` for every `0 < t < k''(f)`. -/
public theorem maxRankEntropy_spec {f : (ι → Bool) → Bool} (hr : 1 ≤ rank f) :
    1 ≤ maxRankEntropy f ∧
    parityDim (largeSpectrum f (maxRankEntropy f)) = rank f ∧
    (∀ t : ℝ, 0 < t → t < maxRankEntropy f → parityDim (largeSpectrum f t) < rank f) ∧
    (∀ t : ℝ, 0 < t → parityDim (largeSpectrum f t) = rank f → maxRankEntropy f ≤ t) := by
  let cands : Finset ℝ :=
    ((supp f).image fun S ↦ 1 / |boolFourierCoeff f S|).filter
      fun θ ↦ parityDim (largeSpectrum f θ) = rank f
  have hk'_mem : maxSuppEntropy f ∈ cands := by
    obtain ⟨S, hS, hSe⟩ := exists_mem_supp_maxSuppEntropy f
    refine mem_filter.2 ⟨mem_image.2 ⟨S, hS, hSe⟩, ?_⟩
    rw [largeSpectrum_maxSuppEntropy]; rfl
  let θ₀ : ℝ := cands.min' ⟨maxSuppEntropy f, hk'_mem⟩
  have hθ₀_mem : θ₀ ∈ cands := min'_mem cands _
  obtain ⟨hθ₀_img, hθ₀_dim⟩ := mem_filter.1 hθ₀_mem
  obtain ⟨S₀, hS₀, hS₀_eq⟩ := mem_image.1 hθ₀_img
  have hθ₀_ge1 : 1 ≤ θ₀ := by
    rw [← hS₀_eq]
    exact one_le_one_div (abs_pos.2 (mem_boolSupport.1 hS₀)) (abs_boolFourierCoeff_le_one f S₀)
  have hθ₀_pos : 0 < θ₀ := lt_of_lt_of_le zero_lt_one hθ₀_ge1
  have hθ₀_lb : ∀ t : ℝ, 0 < t → parityDim (largeSpectrum f t) = rank f → θ₀ ≤ t := by
    intro t ht hdim
    have hne : (largeSpectrum f t).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      rw [hempty, parityDim_empty] at hdim
      omega
    let vals := (largeSpectrum f t).image fun S ↦ 1 / |boolFourierCoeff f S|
    set θ : ℝ := vals.max' (hne.image _)
    obtain ⟨S₁, hS₁, hS₁_eq⟩ := mem_image.1 (max'_mem vals (hne.image _))
    have hS₁_supp : S₁ ∈ supp f := largeSpectrum_subset_boolSupport ht hS₁
    have hθ_le_t : θ ≤ t := by
      dsimp only [θ]; rw [← hS₁_eq]
      exact (one_div_le (abs_pos.2 (mem_boolSupport.1 hS₁_supp)) ht).2 (mem_largeSpectrum.1 hS₁)
    have hθ_pos : 0 < θ := by
      dsimp only [θ]; rw [← hS₁_eq]; exact one_div_pos.2 (abs_pos.2 (mem_boolSupport.1 hS₁_supp))
    have hsub : largeSpectrum f t ⊆ largeSpectrum f θ := by
      intro S hS
      have hSs : S ∈ supp f := largeSpectrum_subset_boolSupport ht hS
      have hle : 1 / |boolFourierCoeff f S| ≤ θ :=
        le_max' vals _ (mem_image_of_mem _ hS)
      rw [mem_largeSpectrum]
      exact (one_div_le hθ_pos (abs_pos.2 (mem_boolSupport.1 hSs))).2 hle
    have hθ_dim : parityDim (largeSpectrum f θ) = rank f :=
      le_antisymm (parityDim_mono (largeSpectrum_subset_boolSupport hθ_pos))
        (hdim ▸ parityDim_mono hsub)
    have hθ_cand : θ ∈ cands := mem_filter.2 ⟨mem_image.2 ⟨S₁, hS₁_supp, hS₁_eq⟩, hθ_dim⟩
    exact (min'_le cands θ hθ_cand).trans hθ_le_t
  have heq : maxRankEntropy f = θ₀ := by
    unfold maxRankEntropy
    apply le_antisymm
    · exact csInf_le ⟨0, fun _ ht ↦ ht.1.le⟩ ⟨hθ₀_pos, hθ₀_dim⟩
    · exact le_csInf ⟨θ₀, hθ₀_pos, hθ₀_dim⟩ fun t ht ↦ hθ₀_lb t ht.1 ht.2
  rw [heq]
  refine ⟨hθ₀_ge1, hθ₀_dim, fun t ht hlt ↦ ?_, hθ₀_lb⟩
  have hle : parityDim (largeSpectrum f t) ≤ rank f :=
    parityDim_mono (largeSpectrum_subset_boolSupport ht)
  exact lt_of_le_of_ne hle fun he ↦ not_le_of_gt hlt (hθ₀_lb t ht he)

public theorem maxRankEntropy_pos {f : (ι → Bool) → Bool} (hr : 1 ≤ rank f) :
    0 < maxRankEntropy f :=
  lt_of_lt_of_le zero_lt_one (maxRankEntropy_spec hr).1

public theorem maxRankEntropy_le_maxSuppEntropy (f : (ι → Bool) → Bool) :
    maxRankEntropy f ≤ maxSuppEntropy f := by
  refine csInf_le ⟨0, fun _ ht ↦ ht.1.le⟩ ⟨maxSuppEntropy_pos f, ?_⟩
  rw [largeSpectrum_maxSuppEntropy]; rfl

/-- Exact characterization helper for computing `k''(f)`: if `v > 0`, `dim(𝒮_v(f)) = r(f)`, and
`dim(𝒮_θ(f)) < r(f)` for every `0 < θ < v`, then `k''(f) = v`. -/
public theorem maxRankEntropy_eq_of_bounds {f : (ι → Bool) → Bool} {v : ℝ} (hv : 0 < v)
    (hach : parityDim (largeSpectrum f v) = rank f)
    (hlb : ∀ θ : ℝ, 0 < θ → θ < v → parityDim (largeSpectrum f θ) < rank f) :
    maxRankEntropy f = v := by
  unfold maxRankEntropy
  apply le_antisymm
  · exact csInf_le ⟨0, fun _ ht ↦ ht.1.le⟩ ⟨hv, hach⟩
  · refine le_csInf ⟨v, hv, hach⟩ fun θ hθ ↦ ?_
    by_contra hlt
    push Not at hlt
    exact (hlb θ hθ.1 hlt).ne hθ.2

/-- Lemma `lem:relationships between rk and k'` (`main.tex:1030`): fundamental inequalities among
`r(f)`, `k(f)`, `k'(f)`, and `k''(f)` for any Boolean function `f` with `k(f) ≥ 2`:
1. `log₂ k(f) ≤ r(f) ≤ 12 √(k(f)) log₂ k(f)`,
2. `√(k(f)) ≤ k'(f) ≤ k(f) / 2`,
3. `max {√(r(f)), r(f) / (4 log₂ k(f))} ≤ k''(f) ≤ k'(f)`. -/
public theorem parameter_relationships {f : (ι → Bool) → Bool} (hk : 2 ≤ sparsity f) :
    (Real.logb 2 (sparsity f) ≤ rank f ∧
      (rank f : ℝ) ≤ 12 * Real.sqrt (sparsity f) * Real.logb 2 (sparsity f)) ∧
    (Real.sqrt (sparsity f) ≤ maxSuppEntropy f ∧
      maxSuppEntropy f ≤ (sparsity f : ℝ) / 2) ∧
    (max (Real.sqrt (rank f)) ((rank f : ℝ) / (4 * Real.logb 2 (sparsity f))) ≤
        maxRankEntropy f ∧
      maxRankEntropy f ≤ maxSuppEntropy f) := by
  have hk1 : 1 < sparsity f := by omega
  have hr2 : 2 ≤ rank f := two_le_fourierRank_of_one_lt_boolSparsity hk1
  have hr1 : 1 ≤ rank f := by omega
  have hk'_pos := maxSuppEntropy_pos f
  have hk''_spec := maxRankEntropy_spec hr1
  have hk''_pos : 0 < maxRankEntropy f := lt_of_lt_of_le zero_lt_one hk''_spec.1
  refine ⟨⟨logb_boolSparsity_le_fourierRank f, sanyal_rank_upper_bound hk1⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- √k(f) ≤ k'(f) from Parseval
    have hparseval : (sparsity f : ℝ) * (1 / maxSuppEntropy f) ^ 2 ≤ 1 := by
      calc (sparsity f : ℝ) * (1 / maxSuppEntropy f) ^ 2
          = ∑ _ ∈ supp f, (1 / maxSuppEntropy f) ^ 2 := by simp [card_boolSupport]
        _ ≤ ∑ S ∈ supp f, boolFourierCoeff f S ^ 2 :=
            sum_le_sum fun S hS ↦ by
              rw [← sq_abs (boolFourierCoeff f S)]
              exact sq_le_sq' (by linarith [one_div_maxSuppEntropy_le_abs hS,
                show 0 < 1 / maxSuppEntropy f by positivity]) (one_div_maxSuppEntropy_le_abs hS)
        _ ≤ ∑ S : Finset ι, boolFourierCoeff f S ^ 2 :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _
        _ = 1 := parseval f
    have hsq : (sparsity f : ℝ) ≤ maxSuppEntropy f ^ 2 :=
      (div_le_one (sq_pos_of_pos hk'_pos)).1
        (by simpa [one_div, inv_pow, div_eq_mul_inv] using hparseval)
    exact le_of_sq_le_sq (by rwa [Real.sq_sqrt (Nat.cast_nonneg _)]) hk'_pos.le
  · -- k'(f) ≤ k(f) / 2 from Granularity (Lemma 4.6)
    refine sup'_le _ _ fun S hS ↦ ?_
    have hlb := two_div_boolSparsity_le_abs_boolFourierCoeff hk hS
    have hk_pos : (0 : ℝ) < sparsity f := by exact_mod_cast (by omega : 0 < sparsity f)
    have hpos : (0 : ℝ) < 2 / sparsity f := by positivity
    calc 1 / |boolFourierCoeff f S| ≤ 1 / (2 / (sparsity f : ℝ)) :=
          one_div_le_one_div_of_le hpos hlb
      _ = (sparsity f : ℝ) / 2 := one_div_div _ _
  · -- max {√r(f), r(f) / (4 log₂ k(f))} ≤ k''(f)
    obtain ⟨ℬ, hℬ_sub, hℬ_card, _, hℬ_li⟩ :=
      exists_basis_subset_of_parityDim (largeSpectrum f (maxRankEntropy f))
    rw [hk''_spec.2.1] at hℬ_card
    apply max_le
    · have hparseval : (rank f : ℝ) * (1 / maxRankEntropy f) ^ 2 ≤ 1 := by
        calc (rank f : ℝ) * (1 / maxRankEntropy f) ^ 2
            = ∑ _ ∈ ℬ, (1 / maxRankEntropy f) ^ 2 := by simp [hℬ_card]
          _ ≤ ∑ S ∈ ℬ, boolFourierCoeff f S ^ 2 :=
              sum_le_sum fun S hS ↦ by
                rw [← sq_abs (boolFourierCoeff f S)]
                have hm := mem_largeSpectrum.1 (hℬ_sub hS)
                exact pow_le_pow_left₀ (by positivity) hm 2
          _ ≤ ∑ S : Finset ι, boolFourierCoeff f S ^ 2 :=
              sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _
          _ = 1 := parseval f
      have hsq : (rank f : ℝ) ≤ maxRankEntropy f ^ 2 :=
        (div_le_one (sq_pos_of_pos hk''_pos)).1
          (by simpa [one_div, inv_pow, div_eq_mul_inv] using hparseval)
      exact le_of_sq_le_sq (by rwa [Real.sq_sqrt (Nat.cast_nonneg _)]) hk''_pos.le
    · have hchlt := sum_abs_boolFourierCoeff_linearIndep_le_four_mul_logb hk1 hℬ_li
      have hlb : (rank f : ℝ) / maxRankEntropy f ≤ ∑ S ∈ ℬ, |boolFourierCoeff f S| := by
        calc (rank f : ℝ) / maxRankEntropy f
            = ∑ _ ∈ ℬ, 1 / maxRankEntropy f := by simp [hℬ_card, div_eq_mul_inv]
          _ ≤ ∑ S ∈ ℬ, |boolFourierCoeff f S| :=
              sum_le_sum fun S hS ↦ mem_largeSpectrum.1 (hℬ_sub hS)
      have hlog_pos : 0 < Real.logb 2 (sparsity f) :=
        Real.logb_pos (by norm_num) (by exact_mod_cast hk1)
      have hcomb := (div_le_iff₀ hk''_pos).1 (hlb.trans hchlt)
      rw [div_le_iff₀ (by positivity)]
      linarith
  · exact maxRankEntropy_le_maxSuppEntropy f

/-- Claim `claim:delta at least k/k'^2` (`main.tex:1086`): for any Boolean function `f` with
`k(f) ≥ 2`, `δ(f) ≥ k(f) / (8 k'(f)^2)`. -/
public theorem weight_ge_sparsity_div_eight_maxSuppEntropy_sq {f : (ι → Bool) → Bool}
    (hk : 2 ≤ sparsity f) :
    (sparsity f : ℝ) / (8 * maxSuppEntropy f ^ 2) ≤ weight f := by
  have hk'_pos := maxSuppEntropy_pos f
  set N := (supp f).erase ∅
  have hN_card : (sparsity f : ℝ) - 1 ≤ #N := by
    by_cases h0 : (∅ : Finset ι) ∈ supp f
    · have hc : #N = sparsity f - 1 := card_erase_of_mem h0
      rw [hc, Nat.cast_sub (by omega), Nat.cast_one]
    · have hc : #N = sparsity f := by dsimp only [N]; rw [erase_eq_of_notMem h0]; rfl
      rw [hc]; linarith
  have hsum : ((sparsity f : ℝ) - 1) / maxSuppEntropy f ^ 2 ≤ 4 * weight f := by
    calc ((sparsity f : ℝ) - 1) / maxSuppEntropy f ^ 2
        ≤ (#N : ℝ) * (1 / maxSuppEntropy f) ^ 2 := by
          have : ((sparsity f : ℝ) - 1) / maxSuppEntropy f ^ 2 =
              ((sparsity f : ℝ) - 1) * (1 / maxSuppEntropy f) ^ 2 := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right hN_card (sq_nonneg _)
      _ = ∑ _ ∈ N, (1 / maxSuppEntropy f) ^ 2 := by simp
      _ ≤ ∑ S ∈ N, boolFourierCoeff f S ^ 2 :=
          sum_le_sum fun S hS ↦ by
            rw [← sq_abs (boolFourierCoeff f S)]
            have hm := one_div_maxSuppEntropy_le_abs (mem_of_mem_erase hS)
            exact pow_le_pow_left₀ (by positivity) hm 2
      _ ≤ ∑ S : Finset ι with S ≠ ∅, boolFourierCoeff f S ^ 2 :=
          sum_le_sum_of_subset_of_nonneg
            (fun S hS ↦ mem_filter.2 ⟨mem_univ S, ne_of_mem_erase hS⟩)
            fun _ _ _ ↦ sq_nonneg _
      _ = 4 * weight f * (1 - weight f) := sum_nonempty_boolFourierCoeff_sq f
      _ ≤ 4 * weight f := by nlinarith [boolWeight_nonneg f]
  have hk_r : (2 : ℝ) ≤ sparsity f := by exact_mod_cast hk
  have hhalf : (sparsity f : ℝ) / 2 ≤ (sparsity f : ℝ) - 1 := by linarith
  calc (sparsity f : ℝ) / (8 * maxSuppEntropy f ^ 2)
      = ((sparsity f : ℝ) / 2) / (4 * maxSuppEntropy f ^ 2) := by ring
    _ ≤ ((sparsity f : ℝ) - 1) / (4 * maxSuppEntropy f ^ 2) :=
        div_le_div_of_nonneg_right hhalf (by positivity)
    _ = (((sparsity f : ℝ) - 1) / maxSuppEntropy f ^ 2) / 4 := by ring
    _ ≤ (4 * weight f) / 4 := by linarith
    _ = weight f := by ring

end EntropyMeasures

section StandardFunctions

/-- Boolean `AND` function `AND_n : {-1, 1}^n → {-1, 1}`, returning `true` (`-1`) iff all `n` input
bits equal `true` (`-1`) (`main.tex:909`). -/
@[expose]
public def boolAnd (n : ℕ) (x : Fin n → Bool) : Bool :=
  decide (∀ i : Fin n, x i = true)

/-- Fact `fact:Fourier AND` (`main.tex:911`): Fourier expansion of `AND_n` for `n ≥ 1`. -/
public theorem fourierCoeff_boolAnd {n : ℕ} (_ : 1 ≤ n) (S : Finset (Fin n)) :
    boolFourierCoeff (boolAnd n) S =
      if S = ∅ then 1 - 2 / (2 : ℝ) ^ n else 2 * (-1 : ℝ) ^ (#S + 1) / (2 : ℝ) ^ n := by
  have heq : boolAnd n = fun x : Fin n → Bool ↦ decide (x = fun _ ↦ true) := by
    ext x; simp [boolAnd, funext_iff]
  rw [heq, boolFourierCoeff_decide_eq, chi_const_true, Fintype.card_fin]
  split_ifs with hS
  · subst hS; simp [div_eq_mul_inv]
  · rw [pow_succ]; ring

/-- Bent Boolean functions (`defi:bent`, `main.tex:922`): `|f̂(S)| = |f̂(T)|` for all `S, T`. -/
public abbrev IsBentFunction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) : Prop :=
  IsBent f

/-- Observation `obs: bentfcoeffs` (`main.tex:927`): every Fourier coefficient of a bent function
on `n` bits has magnitude `1 / √(2^n)`. -/
public theorem abs_fourierCoeff_bent {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsBentFunction f) (S : Finset (Fin n)) :
    |boolFourierCoeff f S| = 1 / Real.sqrt ((2 : ℝ) ^ n) := by
  simpa using hf.abs_boolFourierCoeff S

/-- Point indicator function `𝕀_b : {-1, 1}^ι → {0, 1}` (`defi:ind`, `main.tex:932`). -/
@[expose]
public def pointIndicator {ι : Type*} [Fintype ι] (b : ι → Bool) (x : ι → Bool) : ℝ :=
  if x = b then 1 else 0

/-- Observation `obs:indexpansion` (`main.tex:945`): `𝕀̂_b(S) = (∏_{i ∈ S} b_i) / 2^n`. -/
public theorem fourierCoeff_pointIndicator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → Bool) (S : Finset ι) :
    fourierCoeff (pointIndicator b) S = (∏ i ∈ S, signVal (b i)) / (2 : ℝ) ^ Fintype.card ι := by
  unfold pointIndicator
  rw [fourierCoeff_ite_eq, chi_eq_prod_signVal]

/-- Observation `obs:sum_b char = 0 ` (`main.tex:961`): for any nonempty `S ⊆ ι`,
`∑ b, ∏_{i ∈ S} b_i = 0`. -/
public theorem sum_prod_signVal_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Finset ι} (hS : S.Nonempty) :
    ∑ b : ι → Bool, ∏ i ∈ S, signVal (b i) = 0 := by
  simp_rw [← chi_eq_prod_signVal]
  rw [sum_chi, ite_eq_right (nonempty_iff_ne_empty.1 hS)]

/-- Addressing function `AD_{2^m} : {-1, 1}^m × {-1, 1}^{2^m} → {-1, 1}` (`defi:Addressing`,
`main.tex:952`), parameterized cleanly with addressing input `x : Fin m → Bool` and target inputs
`y : (Fin m → Bool) → Bool`, encoded on the disjoint-union index type `Fin m ⊕ (Fin m → Bool)`. -/
@[expose]
public def addressing (m : ℕ) (z : (Fin m ⊕ (Fin m → Bool)) → Bool) : Bool :=
  z (Sum.inr (fun i ↦ z (Sum.inl i)))

/-- Observation `obs:addexpansion` (`main.tex:967`): multilinear indicator expansion
`AD_{2^m}(x, y) = ∑_{b ∈ {-1, 1}^m} y_b * 𝕀_b(x)`. -/
public theorem addressing_eq_sum_indicator (m : ℕ)
    (z : (Fin m ⊕ (Fin m → Bool)) → Bool) :
    signVal (addressing m z) =
      ∑ b : Fin m → Bool, signVal (z (Sum.inr b)) * pointIndicator b (fun i ↦ z (Sum.inl i)) := by
  unfold addressing pointIndicator
  symm
  refine (sum_eq_single (fun i ↦ z (Sum.inl i))
    (fun b _ hne ↦ by rw [ite_eq_right hne.symm, mul_zero]) (by simp)).trans ?_
  simp

/-- Composed addressing function `AD_{2^m} ∘_target (g_b)_{b ∈ {-1, 1}^m}`
(`defi:composedaddressing`, `main.tex:976`), replacing each target variable `y_b` with a Boolean
function `g b : (κ b → Bool) → Bool` acting on its own disjoint block of variables. -/
@[expose]
public def composedAddressing (m : ℕ) {κ : (Fin m → Bool) → Type*}
    (g : ∀ b : Fin m → Bool, (κ b → Bool) → Bool)
    (w : (Fin m ⊕ Σ b : Fin m → Bool, κ b) → Bool) : Bool :=
  let x : Fin m → Bool := fun i ↦ w (Sum.inl i)
  g x (fun j ↦ w (Sum.inr ⟨x, j⟩))

/-- Uniform composed addressing function `AD_{2^m} ∘_target g` (`main.tex:984`), replacing every
target variable with the same Boolean function `g : (κ → Bool) → Bool` on disjoint copies of `κ`. -/
@[expose]
public def uniformComposedAddressing (m : ℕ) {κ : Type*} (g : (κ → Bool) → Bool)
    (w : (Fin m ⊕ ((Fin m → Bool) × κ)) → Bool) : Bool :=
  let x : Fin m → Bool := fun i ↦ w (Sum.inl i)
  g (fun j ↦ w (Sum.inr (x, j)))

/-- `composedAddressing` agrees with evaluating `addressing` on the target outputs `(g b y_b)_b`
(`defi:composedaddressing`, `main.tex:980`). -/
public theorem composedAddressing_eq_addressing (m : ℕ) {κ : (Fin m → Bool) → Type*}
    (g : ∀ b : Fin m → Bool, (κ b → Bool) → Bool)
    (w : (Fin m ⊕ Σ b : Fin m → Bool, κ b) → Bool) :
    composedAddressing m g w =
      addressing m (Sum.elim (fun i ↦ w (Sum.inl i)) fun b ↦ g b fun j ↦ w (Sum.inr ⟨b, j⟩)) := by
  unfold composedAddressing addressing; rfl

/-- `uniformComposedAddressing m g` is `composedAddressing m (fun _ ↦ g)` up to `Sigma`-`Prod`
currying. -/
public theorem signVal_uniformComposedAddressing (m : ℕ) {κ : Type*} (g : (κ → Bool) → Bool)
    (w : (Fin m ⊕ ((Fin m → Bool) × κ)) → Bool) :
    signVal (uniformComposedAddressing m g w) =
      ∑ b : Fin m → Bool,
        signVal (g fun j ↦ w (Sum.inr (b, j))) * pointIndicator b (fun i ↦ w (Sum.inl i)) := by
  unfold uniformComposedAddressing pointIndicator
  symm
  refine (sum_eq_single (fun i ↦ w (Sum.inl i))
    (fun b _ hne ↦ by rw [ite_eq_right hne.symm, mul_zero]) (by simp)).trans ?_
  simp

/-- Exact Fourier coefficients of the Addressing function `AD_{2^m}` (`m ≥ 1`): nonzero iff the
target slice `S_y` is a singleton `{b}`, in which case `|f̂(S_x, {b})| = 1 / 2^m`. -/
public theorem fourierCoeff_addressing {m : ℕ} (_ : 1 ≤ m)
    (S : Finset (Fin m ⊕ (Fin m → Bool))) :
    let Sx : Finset (Fin m) := univ.filter fun i ↦ Sum.inl i ∈ S
    let Sy : Finset (Fin m → Bool) := univ.filter fun b ↦ Sum.inr b ∈ S
    boolFourierCoeff (addressing m) S =
      ∑ b : Fin m → Bool, if Sy = {b} then chi ℝ Sx b / (2 : ℝ) ^ m else 0 := by
  intro Sx Sy
  let splitEquiv : ((Fin m → Bool) × ((Fin m → Bool) → Bool)) ≃
      ((Fin m ⊕ (Fin m → Bool)) → Bool) :=
    { toFun := fun p ↦ Sum.elim p.1 p.2
      invFun := fun z ↦ (fun i ↦ z (Sum.inl i), fun b ↦ z (Sum.inr b))
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun z ↦ by ext (i | b) <;> rfl }
  rw [boolFourierCoeff_eq_sum, ← Equiv.sum_comp splitEquiv, Fintype.sum_prod_type]
  have hchi : ∀ (x : Fin m → Bool) (y : (Fin m → Bool) → Bool),
      chi ℝ S (splitEquiv (x, y)) = chi ℝ Sx x * chi ℝ Sy y := by
    intro x y
    rw [chi_eq_prod_signVal, chi_eq_prod_signVal, chi_eq_prod_signVal]
    have hS : S = Sx.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ Sy.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext (i | b) <;> simp [Sx, Sy]
    conv_lhs => rw [hS]
    rw [prod_union (by simp [disjoint_left]), prod_map, prod_map]
    rfl
  have hcard : (2 : ℝ) ^ Fintype.card (Fin m ⊕ (Fin m → Bool)) =
      (2 : ℝ) ^ m * (2 : ℝ) ^ (2 ^ m) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      pow_add]
  rw [hcard]
  have hinner : ∀ x : Fin m → Bool,
      ∑ y : (Fin m → Bool) → Bool,
        signVal (addressing m (splitEquiv (x, y))) * chi ℝ S (splitEquiv (x, y)) =
        chi ℝ Sx x * if Sy = {x} then (2 : ℝ) ^ (2 ^ m) else 0 := by
    intro x
    simp_rw [hchi]
    have hadd : ∀ y : (Fin m → Bool) → Bool,
        signVal (addressing m (splitEquiv (x, y))) * (chi ℝ Sx x * chi ℝ Sy y) =
          chi ℝ Sx x * (chi ℝ {x} y * chi ℝ Sy y) := fun y ↦ by
      rw [chi_singleton]
      change signVal (y x) * (chi ℝ Sx x * chi ℝ Sy y) = _
      ring
    simp_rw [hadd, ← mul_sum, chi_mul_chi, sum_chi]
    have hsd : symmDiff ({x} : Finset (Fin m → Bool)) Sy = ∅ ↔ Sy = {x} :=
      symmDiff_eq_bot.trans eq_comm
    simp [hsd, Fintype.card_fin, Fintype.card_bool]
  simp_rw [hinner]
  have hsum : (∑ x : Fin m → Bool, chi ℝ Sx x * if Sy = {x} then (2 : ℝ) ^ (2 ^ m) else 0) =
      (2 : ℝ) ^ (2 ^ m) * ∑ b : Fin m → Bool, if Sy = {b} then chi ℝ Sx b else 0 := by
    rw [mul_sum]
    refine sum_congr rfl fun b _ ↦ by split_ifs <;> ring
  rw [hsum]
  have hne : (2 : ℝ) ^ (2 ^ m) ≠ 0 := by positivity
  have hne' : (2 : ℝ) ^ m ≠ 0 := by positivity
  have hcancel : ((2 : ℝ) ^ (2 ^ m) * ∑ b : Fin m → Bool, if Sy = {b} then chi ℝ Sx b else 0) /
      ((2 : ℝ) ^ m * (2 : ℝ) ^ (2 ^ m)) =
      (∑ b : Fin m → Bool, if Sy = {b} then chi ℝ Sx b else 0) * ((2 : ℝ) ^ m)⁻¹ := by
    field_simp
  rw [hcancel, sum_mul]
  refine sum_congr rfl fun b _ ↦ by split_ifs <;> simp [div_eq_mul_inv]

/-- Observation `obs:properties of AND, Bent and Addressing` (`main.tex:1133`), Row 1 (`AND`):
for `m ≥ 2` (`t' = 2^m ≥ 4`), `r(AND_m) = m`, `k(AND_m) = 2^m`, `k'(AND_m) = k''(AND_m) = 2^m / 2`,
and `δ(AND_m) = 1 / 2^m`. -/
public theorem properties_of_boolAnd {m : ℕ} (hm : 2 ≤ m) :
    rank (boolAnd m) = m ∧
    sparsity (boolAnd m) = 2 ^ m ∧
    maxSuppEntropy (boolAnd m) = (2 : ℝ) ^ m / 2 ∧
    maxRankEntropy (boolAnd m) = (2 : ℝ) ^ m / 2 ∧
    weight (boolAnd m) = 1 / (2 : ℝ) ^ m := by
  have hm1 : 1 ≤ m := by omega
  have h2m_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ m := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
  have habs_ne : ∀ S : Finset (Fin m), S ≠ ∅ →
      |boolFourierCoeff (boolAnd m) S| = 2 / (2 : ℝ) ^ m := by
    intro S hS
    rw [fourierCoeff_boolAnd hm1 S, ite_eq_right hS, abs_div, abs_mul, abs_neg_one_pow]
    simp [abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
  have habs_empty : |boolFourierCoeff (boolAnd m) ∅| = 1 - 2 / (2 : ℝ) ^ m := by
    rw [fourierCoeff_boolAnd hm1 ∅, ite_eq_left rfl, abs_of_pos]
    have : 2 / (2 : ℝ) ^ m ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hsupp : supp (boolAnd m) = univ := by
    ext S
    simp only [mem_boolSupport, mem_univ, iff_true]
    by_cases hS : S = ∅
    · subst hS
      intro h0
      have := habs_empty
      rw [h0, abs_zero] at this
      have : 2 / (2 : ℝ) ^ m ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    · intro h0
      have := habs_ne S hS
      rw [h0, abs_zero] at this
      have : (0 : ℝ) < 2 / (2 : ℝ) ^ m := by positivity
      linarith
  have hrank : rank (boolAnd m) = m := by
    change parityDim (supp (boolAnd m)) = m
    rw [hsupp, parityDim_univ, Fintype.card_fin]
  have hsp : sparsity (boolAnd m) = 2 ^ m := by
    change #(supp (boolAnd m)) = 2 ^ m; rw [hsupp]; simp
  have hk' : maxSuppEntropy (boolAnd m) = (2 : ℝ) ^ m / 2 := by
    rw [maxSuppEntropy_eq_iff (by positivity), one_div_div]
    refine ⟨fun S _ ↦ ?_, {⟨0, by omega⟩}, by simp [hsupp],
      habs_ne _ (singleton_ne_empty _)⟩
    by_cases hS : S = ∅
    · subst hS; rw [habs_empty]
      have h4 : 4 / (2 : ℝ) ^ m ≤ 1 := (div_le_one (by positivity)).2 h2m_ge4
      have hsplit : 4 / (2 : ℝ) ^ m = 2 / (2 : ℝ) ^ m + 2 / (2 : ℝ) ^ m := by ring
      linarith
    · rw [habs_ne S hS]
  have hk'' : maxRankEntropy (boolAnd m) = (2 : ℝ) ^ m / 2 := by
    refine maxRankEntropy_eq_of_bounds (by positivity) ?_ fun θ hθ hlt ↦ ?_
    · rw [← hk', largeSpectrum_maxSuppEntropy]; rfl
    · have hsub : largeSpectrum (boolAnd m) θ ⊆ {∅} := by
        intro S hS
        rw [mem_singleton]
        by_contra hne
        have hm' := mem_largeSpectrum.1 hS
        rw [habs_ne S hne] at hm'
        have : 2 / (2 : ℝ) ^ m < 1 / θ := by
          rw [← one_div_div ((2 : ℝ) ^ m) 2]
          exact one_div_lt_one_div_of_lt hθ hlt
        linarith
      have hd0 : parityDim (largeSpectrum (boolAnd m) θ) = 0 := parityDim_eq_zero_iff.2 hsub
      rw [hd0, hrank]; omega
  have hwt : weight (boolAnd m) = 1 / (2 : ℝ) ^ m := by
    have h0 := fourierCoeff_empty_eq_one_sub_two_weight (boolAnd m)
    rw [fourierCoeff_boolAnd hm1 ∅, ite_eq_left rfl] at h0
    have h2 : 2 * weight (boolAnd m) = 2 * (1 / (2 : ℝ) ^ m) := by ring_nf at h0 ⊢; linarith
    linarith
  exact ⟨hrank, hsp, hk', hk'', hwt⟩

/-- Observation `obs:properties of AND, Bent and Addressing` (`main.tex:1133`), Row 2 (Bent):
for any bent function `B : {-1, 1}^m → {-1, 1}` with `m ≥ 2` (`ℓ = 2^m ≥ 4`), `r(B) = m`,
`k(B) = 2^m`, `k'(B) = k''(B) = √(2^m)`, and `δ(B) = 1/2 ± 1 / (2 √(2^m))`. -/
public theorem properties_of_bent {m : ℕ} (hm : 2 ≤ m) {B : (Fin m → Bool) → Bool}
    (hB : IsBentFunction B) :
    rank B = m ∧
    sparsity B = 2 ^ m ∧
    maxSuppEntropy B = Real.sqrt ((2 : ℝ) ^ m) ∧
    maxRankEntropy B = Real.sqrt ((2 : ℝ) ^ m) ∧
    (weight B = 1 / 2 - 1 / (2 * Real.sqrt ((2 : ℝ) ^ m)) ∨
      weight B = 1 / 2 + 1 / (2 * Real.sqrt ((2 : ℝ) ^ m))) := by
  have hrank : rank B = m := by simpa using hB.fourierRank_eq
  have hsp : sparsity B = 2 ^ m := by simpa using hB.boolSparsity_eq
  have hk' : maxSuppEntropy B = Real.sqrt ((2 : ℝ) ^ m) := by
    rw [maxSuppEntropy_eq_iff (by positivity)]
    refine ⟨fun S _ ↦ (abs_fourierCoeff_bent hB S).ge, ∅,
      by simp [hB.boolSupport_eq_univ], abs_fourierCoeff_bent hB ∅⟩
  have hk'' : maxRankEntropy B = Real.sqrt ((2 : ℝ) ^ m) := by
    refine maxRankEntropy_eq_of_bounds (by positivity)
      (by rw [← hk', largeSpectrum_maxSuppEntropy]; rfl) fun θ hθ hlt ↦ ?_
    have hempty : largeSpectrum B θ = ∅ := by
      ext S
      simp only [mem_largeSpectrum, notMem_empty, iff_false, not_le, abs_fourierCoeff_bent hB S]
      exact one_div_lt_one_div_of_lt hθ hlt
    rw [hempty, parityDim_empty, hrank]; omega
  exact ⟨hrank, hsp, hk', hk'', by simpa using hB.boolWeight_eq⟩

/-- Observation `obs:properties of AND, Bent and Addressing` (`main.tex:1133`), Row 3 (`AD_t`):
for `m ≥ 1` (`t = 2^m ≥ 2`), `r(AD_t) = t + m`, `k(AD_t) = t^2`, `k'(AD_t) = k''(AD_t) = t`, and
`δ(AD_t) = 1 / 2`. -/
public theorem properties_of_addressing {m : ℕ} (hm : 1 ≤ m) :
    let t := 2 ^ m
    rank (addressing m) = t + m ∧
    sparsity (addressing m) = t ^ 2 ∧
    maxSuppEntropy (addressing m) = (t : ℝ) ∧
    maxRankEntropy (addressing m) = (t : ℝ) ∧
    weight (addressing m) = 1 / 2 := by
  intro t
  let mkSet : Finset (Fin m) × (Fin m → Bool) ↪ Finset (Fin m ⊕ (Fin m → Bool)) :=
    ⟨fun p ↦ p.1.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {Sum.inr p.2}, fun p₁ p₂ h ↦ by
      apply Prod.ext
      · ext i
        have := Finset.ext_iff.1 h (Sum.inl i); simpa using this
      · have := Finset.ext_iff.1 h (Sum.inr p₁.2); simpa [eq_comm] using this⟩
  have habs_supp : ∀ S : Finset (Fin m ⊕ (Fin m → Bool)),
      (S ∈ supp (addressing m) ↔ S ∈ univ.map mkSet) ∧
      (S ∈ univ.map mkSet → |boolFourierCoeff (addressing m) S| = 1 / (t : ℝ)) := by
    intro S
    have hfc := fourierCoeff_addressing hm S
    dsimp only at hfc
    set Sx : Finset (Fin m) := univ.filter fun i ↦ Sum.inl i ∈ S
    set Sy : Finset (Fin m → Bool) := univ.filter fun b ↦ Sum.inr b ∈ S
    have hmem_map : S ∈ univ.map mkSet ↔ ∃ b : Fin m → Bool, Sy = {b} := by
      simp only [mem_map, mem_univ, true_and, Prod.exists, mkSet]
      constructor
      · rintro ⟨T, b, rfl⟩
        exact ⟨b, by ext b'; simp [Sy]⟩
      · rintro ⟨b, hb⟩
        refine ⟨Sx, b, ?_⟩
        ext (i | b')
        · simp [Sx]
        · have := Finset.ext_iff.1 hb b'; simpa [Sy] using this.symm
    by_cases hex : ∃ b : Fin m → Bool, Sy = {b}
    · obtain ⟨b₀, hb₀⟩ := hex
      have hval : boolFourierCoeff (addressing m) S = chi ℝ Sx b₀ / (t : ℝ) := by
        rw [hfc, hb₀]
        refine (sum_eq_single b₀
          (fun b _ hne ↦ ite_eq_right fun h ↦ hne (singleton_injective h).symm)
          (by simp)).trans (by rw [ite_eq_left rfl]; simp [t])
      have habs : |boolFourierCoeff (addressing m) S| = 1 / (t : ℝ) := by
        rw [hval, abs_div, abs_chi, abs_of_pos (by dsimp [t]; positivity)]
      refine ⟨?_, fun _ ↦ habs⟩
      rw [hmem_map, mem_boolSupport]
      exact ⟨fun _ ↦ ⟨b₀, hb₀⟩, fun _ h0 ↦ by
        rw [h0, abs_zero] at habs
        have : (0 : ℝ) < 1 / (t : ℝ) := by dsimp [t]; positivity
        linarith⟩
    · have hval : boolFourierCoeff (addressing m) S = 0 := by
        rw [hfc]
        exact sum_eq_zero fun b _ ↦ ite_eq_right fun hb ↦ hex ⟨b, hb⟩
      refine ⟨?_, fun hm' ↦ False.elim (hex (hmem_map.1 hm'))⟩
      rw [hmem_map, mem_boolSupport]
      simp [hval, hex]
  have hsupp : supp (addressing m) = univ.map mkSet := by
    ext S; exact (habs_supp S).1
  have hrank : rank (addressing m) = t + m := by
    rw [rank, ← parityDim_boolSupport]
    have htop : paritySpan ((supp (addressing m) : Finset (Finset (Fin m ⊕ (Fin m → Bool)))) :
        Set (Finset (Fin m ⊕ (Fin m → Bool)))) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hv_sum : v = (∑ i : Fin m, v (Sum.inl i) • parityVec ({Sum.inl i} : Finset _)) +
          ∑ b : Fin m → Bool, v (Sum.inr b) • parityVec ({Sum.inr b} : Finset _) := by
        exact (sum_smul_parityVec_singleton v).symm.trans
          (Fintype.sum_sum_type fun z ↦ v z • parityVec {z})
      rw [hv_sum]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_)
        (Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _ ?_)
      · -- {Sum.inl i} = mkSet ({i}, 0) ∆ mkSet (∅, 0) ∈ span(supp)!
        have hsd : ({Sum.inl i} : Finset (Fin m ⊕ (Fin m → Bool))) =
            symmDiff (mkSet ({i}, 0)) (mkSet (∅, 0)) := by
          ext (j | b) <;> simp [mkSet, mem_symmDiff]
        rw [hsd, parityVec_symmDiff]
        exact Submodule.add_mem _
          (mem_paritySpan_of_mem (hsupp ▸ mem_map_of_mem mkSet (mem_univ _)))
          (mem_paritySpan_of_mem (hsupp ▸ mem_map_of_mem mkSet (mem_univ _)))
      · have hmk : ({Sum.inr b} : Finset (Fin m ⊕ (Fin m → Bool))) = mkSet (∅, b) := by
          ext (j | b') <;> simp [mkSet]
        rw [hmk]
        exact mem_paritySpan_of_mem (hsupp ▸ mem_map_of_mem mkSet (mem_univ _))
    rw [← finrank_paritySpan, htop, finrank_top, Module.finrank_pi, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, add_comm]
  have hsp : sparsity (addressing m) = t ^ 2 := by
    change #(supp (addressing m)) = t ^ 2
    rw [hsupp, card_map, card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, sq]
  have hk' : maxSuppEntropy (addressing m) = (t : ℝ) := by
    rw [maxSuppEntropy_eq_iff (by dsimp [t]; positivity)]
    refine ⟨fun S hS ↦ ((habs_supp S).2 (hsupp ▸ hS)).ge,
      mkSet (∅, 0), hsupp ▸ mem_map_of_mem mkSet (mem_univ _),
      (habs_supp _).2 (mem_map_of_mem mkSet (mem_univ _))⟩
  have hk'' : maxRankEntropy (addressing m) = (t : ℝ) := by
    refine maxRankEntropy_eq_of_bounds (by dsimp [t]; positivity)
      (by rw [← hk', largeSpectrum_maxSuppEntropy]; rfl) fun θ hθ hlt ↦ ?_
    have hempty : largeSpectrum (addressing m) θ = ∅ := by
      ext S
      simp only [mem_largeSpectrum, notMem_empty, iff_false, not_le]
      by_cases hS : S ∈ supp (addressing m)
      · rw [(habs_supp S).2 (hsupp ▸ hS)]
        exact one_div_lt_one_div_of_lt hθ hlt
      · rw [mem_boolSupport, not_not] at hS
        rw [hS, abs_zero]; positivity
    rw [hempty, parityDim_empty, hrank]
    exact Nat.add_pos_left (Nat.two_pow_pos m) m
  have hwt : weight (addressing m) = 1 / 2 := by
    have h0_not : (∅ : Finset (Fin m ⊕ (Fin m → Bool))) ∉ supp (addressing m) := by
      rw [hsupp]
      simp only [mem_map, mem_univ, true_and, Prod.exists, mkSet,
        not_exists]
      intro T b h
      have := Finset.ext_iff.1 h (Sum.inr b)
      simp at this
    rw [mem_boolSupport, not_not, fourierCoeff_empty_eq_one_sub_two_weight] at h0_not
    linarith
  exact ⟨hrank, hsp, hk', hk'', hwt⟩

end StandardFunctions

section ChangLemmaAndEquivalence

/-- Statement predicate for the common dimension-upper-bound form of Chang's lemma
(`lem:chang original`, `main.tex:2811`). -/
public def ChangLemmaCommonForm : Prop :=
  ∃ C > (0 : ℝ), ∀ (n : ℕ), 0 < n → ∀ (f : (Fin n → Bool) → Bool) (t : ℝ),
    0 < t → 1 < parityDim (largeSpectrum f t) →
    (parityDim (largeSpectrum f t) : ℝ) ≤
      C * t ^ 2 * weight f ^ 2 * Real.logb 2 (1 / weight f)

/-- Statement predicate for the weight-lower-bound form of Chang's lemma (`lem:chang`,
`main.tex:234`; `lem:chang restate`, `main.tex:2819`). -/
public def ChangLemmaWeightForm : Prop :=
  ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (n : ℕ), 0 < n → ∀ (f : (Fin n → Bool) → Bool) (t : ℝ),
    0 < t → 1 < parityDim (largeSpectrum f t) → weight f < c →
    1 < t ^ 2 / (parityDim (largeSpectrum f t) : ℝ) ∧
      C * (Real.sqrt (parityDim (largeSpectrum f t)) /
        (t * Real.sqrt (Real.logb 2 (t ^ 2 / parityDim (largeSpectrum f t))))) ≤
        weight f

/-- Lemma `lem:chang original` (`main.tex:2811`): common dimension-upper-bound form of Chang's
lemma on arbitrary finite Boolean cubes, `d ≤ (8 ln 2) t^2 δ(f)^2 log₂(1 / δ(f))`. -/
public theorem chang_lemma_common {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) {t : ℝ} (ht : 0 < t) (_ : 1 < parityDim (largeSpectrum f t)) :
    (parityDim (largeSpectrum f t) : ℝ) ≤
      (8 * Real.log 2) * t ^ 2 * weight f ^ 2 * Real.logb 2 (1 / weight f) :=
  parityDim_largeSpectrum_le_logb f ht

/-- `ChangLemmaCommonForm` holds unconditionally (`lem:chang original`, `main.tex:2811`). -/
public theorem changLemmaCommonForm_holds : ChangLemmaCommonForm :=
  ⟨8 * Real.log 2, by positivity, fun _ _ f _ ht hd ↦ chang_lemma_common f ht hd⟩

/-- Lemma `lem:chang` (`main.tex:234`) and `lem:chang restate` (`main.tex:2819`): weight-lower-bound
form of Chang's lemma. -/
public theorem chang_lemma : ChangLemmaWeightForm := by
  obtain ⟨c, hc, C, hC, h⟩ := chang_boolWeight_lower_bound
  exact ⟨c, hc, C, hC, fun n _ f t ht hd hδ ↦ h (Fin n) f t ht hd hδ⟩

/-- Claim `clm:monotone` (`main.tex:2827`): `h(η) = η log₂(1 / η)` is monotonically non-decreasing
on `(0, 1 / e]`. -/
public theorem monotoneOn_eta_mul_logb_inv :
    MonotoneOn (fun η : ℝ ↦ η * Real.logb 2 (1 / η)) (Set.Ioc 0 (1 / Real.exp 1)) :=
  monotoneOn_mul_logb_inv

/-- Equivalence of Lemma `lem:chang original` and Lemma `lem:chang restate` (`main.tex:2839–2887`),
proved in both directions directly from the statement predicates without shortcutting through either
theorem independently. -/
public theorem chang_lemma_common_iff_weight :
    ChangLemmaCommonForm ↔ ChangLemmaWeightForm := by
  have hgen_common : ChangLemmaCommonForm →
      ∃ C > (0 : ℝ), ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
        (f : (ι → Bool) → Bool) (t : ℝ), 0 < t → 1 < parityDim (largeSpectrum f t) →
        (parityDim (largeSpectrum f t) : ℝ) ≤
          C * t ^ 2 * boolWeight f ^ 2 * Real.logb 2 (1 / boolWeight f) := by
    rintro ⟨C, hC, h⟩
    refine ⟨C, hC, fun ι _ _ f t ht hd ↦ ?_⟩
    set n := Fintype.card ι
    have hn : 0 < n := by
      have := parityDim_le_card_type (largeSpectrum f t); omega
    let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
    let f' : (Fin n → Bool) → Bool := fun x ↦ f (fun i ↦ x (e.symm i))
    have hfc : ∀ S : Finset (Fin n),
        boolFourierCoeff f' S = boolFourierCoeff f (S.map e.toEmbedding) :=
      fourierCoeff_comp_arrowCongr e (fun y ↦ signVal (f y))
    have hwt : weight f' = boolWeight f := by
      have h0 := hfc ∅
      simp only [map_empty, boolFourierCoeff_empty] at h0
      unfold weight; linarith
    have hdim : parityDim (largeSpectrum f' t) = parityDim (largeSpectrum f t) :=
      parityDim_congr_equiv e fun S ↦ by simp [mem_largeSpectrum, hfc S]
    have := h n hn f' t ht (hdim ▸ hd)
    rwa [hdim, hwt] at this
  have hgen_weight : ChangLemmaWeightForm →
      ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
        (f : (ι → Bool) → Bool) (t : ℝ), 0 < t → 1 < parityDim (largeSpectrum f t) →
        boolWeight f < c →
        C * (Real.sqrt (parityDim (largeSpectrum f t)) /
          (t * Real.sqrt (Real.logb 2 (t ^ 2 / parityDim (largeSpectrum f t))))) ≤
          boolWeight f := by
    rintro ⟨c, hc, C, hC, h⟩
    refine ⟨c, hc, C, hC, fun ι _ _ f t ht hd hδ ↦ ?_⟩
    set n := Fintype.card ι
    have hn : 0 < n := by
      have := parityDim_le_card_type (largeSpectrum f t); omega
    let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
    let f' : (Fin n → Bool) → Bool := fun x ↦ f (fun i ↦ x (e.symm i))
    have hfc : ∀ S : Finset (Fin n),
        boolFourierCoeff f' S = boolFourierCoeff f (S.map e.toEmbedding) :=
      fourierCoeff_comp_arrowCongr e (fun y ↦ signVal (f y))
    have hwt : weight f' = boolWeight f := by
      have h0 := hfc ∅
      simp only [map_empty, boolFourierCoeff_empty] at h0
      unfold weight; linarith
    have hdim : parityDim (largeSpectrum f' t) = parityDim (largeSpectrum f t) :=
      parityDim_congr_equiv e fun S ↦ by simp [mem_largeSpectrum, hfc S]
    have := (h n hn f' t ht (hdim ▸ hd) (hwt.symm ▸ hδ)).2
    rwa [hdim, hwt] at this
  constructor
  · intro hc
    obtain ⟨c, hc0, C, hC0, h⟩ := weight_bound_of_dim_bound (hgen_common hc)
    exact ⟨c, hc0, C, hC0, fun n _ f t ht hd hδ ↦ h (Fin n) f t ht hd hδ⟩
  · intro hw
    obtain ⟨C, hC0, h⟩ := dim_bound_of_weight_bound (hgen_weight hw)
    exact ⟨C, hC0, fun n _ f t ht hd ↦ h (Fin n) f t ht hd⟩

end ChangLemmaAndEquivalence

end Papers.arxiv_2012_02335
