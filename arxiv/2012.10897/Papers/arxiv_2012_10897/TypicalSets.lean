module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Achieving positive
   rates with predetermined dictionaries", arXiv:2012.10897 (v1),
   https://arxiv.org/abs/2012.10897v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.SourceCoding

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Base-$N$ Conditional Entropies, Typical Sets, and Concentration

Base-$N$ ($N = |\mathcal{X}|$) conditional entropies, two-sided marginal and joint typical sets
$A_{n,1}(\delta), A_{n,2}(\delta), A_{n,3}(\delta), A_n(\delta)$, conditional typical slices
$D_n(x, \delta)$, Chebyshev weak-law concentration showing $\mathbb{P}(A_n(\delta)) \ge 1 -
\delta^2$ for all large $n$, and the slice-sum decomposition identity from Sections 3 and 4.2 of
Ganesan (2020), *Achieving positive rates with predetermined dictionaries* (`arXiv:2012.10897v1`).
All proofs use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2012_10897.condEntropyYGivenXBase`,
  `Papers.arxiv_2012_10897.condEntropyXGivenYBase`,
  `Papers.arxiv_2012_10897.condEntropyYGivenXBase_eq_sum`,
  `Papers.arxiv_2012_10897.condEntropyYGivenXBase_nonneg`,
  `Papers.arxiv_2012_10897.condEntropyXGivenYBase_nonneg`,
  `Papers.arxiv_2012_10897.pmfEntropyBase_le_one`,
  `Papers.arxiv_2012_10897.card_ge_two_of_zero_lt_pmfEntropyBase`.
- `Papers.arxiv_2012_10897.margTypicalFinset`,
  `Papers.arxiv_2012_10897.typicalPairFinset`,
  `Papers.arxiv_2012_10897.typicalSlice`.
- `Papers.arxiv_2012_10897.sum_notMem_margTypicalFinset_le`,
  `Papers.arxiv_2012_10897.tendsto_prob_notMem_typicalPairFinset`,
  `Papers.arxiv_2012_10897.prob_typicalPairFinset_ge`,
  `Papers.arxiv_2012_10897.sum_typicalSlice_eq_sum_typicalPairFinset`.
-/

public section

namespace Papers.arxiv_2012_10897

noncomputable section

open scoped BigOperators ENNReal
open InformationTheory Filter

/-! ### Base-$N$ conditional entropies ($N = |\mathcal{X}|$) -/

section ConditionalEntropies

private lemma pmfEntropyBase_eq_shannonReal_div_log {α : Type*} [Fintype α]
    (N : ℕ) (p : PMF α) :
    pmfEntropyBase N p = pmfShannonEntropyReal p / Real.log N := by
  rw [pmfEntropyBase_def, pmfShannonEntropyReal_def]

/-- Base-$|\mathcal{X}|$ conditional entropy $H(Y \mid X) = H(X, Y) - H(X)$ induced by
input distribution `pX : PMF X` and discrete channel `W : DiscreteChannel X Y`. -/
def condEntropyYGivenXBase {X Y : Type*} [Fintype X] [Fintype Y]
    (pX : PMF X) (W : DiscreteChannel X Y) : ℝ :=
  pmfEntropyBase (Fintype.card X) (channelJointPMF pX W) -
    pmfEntropyBase (Fintype.card X) pX

/-- Definitional unfolding of `condEntropyYGivenXBase`. -/
lemma condEntropyYGivenXBase_def {X Y : Type*} [Fintype X] [Fintype Y]
    (pX : PMF X) (W : DiscreteChannel X Y) :
    condEntropyYGivenXBase pX W =
      pmfEntropyBase (Fintype.card X) (channelJointPMF pX W) -
        pmfEntropyBase (Fintype.card X) pX := by rfl

/-- Base-$|\mathcal{X}|$ conditional entropy $H(X \mid Y) = H(X, Y) - H(Y)$ induced by
input distribution `pX : PMF X` and discrete channel `W : DiscreteChannel X Y`. -/
def condEntropyXGivenYBase {X Y : Type*} [Fintype X] [Fintype Y]
    (pX : PMF X) (W : DiscreteChannel X Y) : ℝ :=
  pmfEntropyBase (Fintype.card X) (channelJointPMF pX W) -
    pmfEntropyBase (Fintype.card X) (channelOutputPMF pX W)

/-- Definitional unfolding of `condEntropyXGivenYBase`. -/
lemma condEntropyXGivenYBase_def {X Y : Type*} [Fintype X] [Fintype Y]
    (pX : PMF X) (W : DiscreteChannel X Y) :
    condEntropyXGivenYBase pX W =
      pmfEntropyBase (Fintype.card X) (channelJointPMF pX W) -
        pmfEntropyBase (Fintype.card X) (channelOutputPMF pX W) := by rfl

/-- Conditional entropy $H(Y \mid X)$ equals the input-averaged row entropy
$(\sum_{x \in X} p_X(x) H_{\mathbb{R}}(W(\cdot \mid x))) / \log |X|$. -/
theorem condEntropyYGivenXBase_eq_sum {X Y : Type*} [Fintype X] [Fintype Y]
    (pX : PMF X) (W : DiscreteChannel X Y) :
    condEntropyYGivenXBase pX W =
      (∑ x : X, (pX x).toReal * pmfShannonEntropyReal (W x)) /
        Real.log (Fintype.card X) := by
  rw [condEntropyYGivenXBase_def, pmfEntropyBase_eq_shannonReal_div_log,
    pmfEntropyBase_eq_shannonReal_div_log, ← sub_div, pmfShannonEntropyReal_channelJointPMF,
    add_sub_cancel_left]

/-- Under a Dirac input `PMF.pure x₀`, `condEntropyYGivenXBase (PMF.pure x₀) W` equals
the base-$|\mathcal{X}|$ entropy of `W x₀`. -/
@[simp] theorem condEntropyYGivenXBase_pure {X Y : Type*} [Fintype X] [Fintype Y]
    (x₀ : X) (W : DiscreteChannel X Y) :
    condEntropyYGivenXBase (PMF.pure x₀) W = pmfEntropyBase (Fintype.card X) (W x₀) := by
  classical
  rw [condEntropyYGivenXBase_eq_sum, Finset.sum_eq_single x₀]
  · simp [PMF.pure_apply, pmfEntropyBase_eq_shannonReal_div_log]
  · intro x _ hx; simp [PMF.pure_apply, hx]
  · intro hx₀; exact False.elim (hx₀ (Finset.mem_univ x₀))

/-- Conditional entropy $H(Y \mid X)$ is always nonnegative. -/
theorem condEntropyYGivenXBase_nonneg {X Y : Type*} [Fintype X] [Fintype Y]
    (pX : PMF X) (W : DiscreteChannel X Y) :
    0 ≤ condEntropyYGivenXBase pX W := by
  rw [condEntropyYGivenXBase_eq_sum]
  exact div_nonneg (Finset.sum_nonneg fun x _ ↦
    mul_nonneg ENNReal.toReal_nonneg (pmfShannonEntropyReal_nonneg _))
    (Real.log_natCast_nonneg _)

/-- Conditional entropy $H(X \mid Y)$ is always nonnegative. -/
theorem condEntropyXGivenYBase_nonneg {X Y : Type*} [Fintype X] [Fintype Y]
    (pX : PMF X) (W : DiscreteChannel X Y) :
    0 ≤ condEntropyXGivenYBase pX W := by
  rw [condEntropyXGivenYBase_def, pmfEntropyBase_eq_shannonReal_div_log,
    pmfEntropyBase_eq_shannonReal_div_log, ← sub_div]
  refine div_nonneg (sub_nonneg.mpr ?_) (Real.log_natCast_nonneg _)
  rw [← map_snd_channelJointPMF pX W]
  exact pmfShannonEntropyReal_map_le (channelJointPMF pX W) Prod.snd

/-- Under a Dirac input `PMF.pure x₀`, `condEntropyXGivenYBase (PMF.pure x₀) W = 0`. -/
@[simp] theorem condEntropyXGivenYBase_pure {X Y : Type*} [Fintype X] [Fintype Y]
    (x₀ : X) (W : DiscreteChannel X Y) :
    condEntropyXGivenYBase (PMF.pure x₀) W = 0 := by
  rw [condEntropyXGivenYBase_def, pmfEntropyBase_eq_shannonReal_div_log,
    pmfEntropyBase_eq_shannonReal_div_log, channelOutputPMF_pure, channelJointPMF_def,
    PMF.pure_bind, pmfShannonEntropyReal_map_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
    sub_self]

/-- On an alphabet `X` with `2 ≤ Fintype.card X`, the base-$|X|$ entropy satisfies
$H_{|X|}(p) \le 1$. -/
theorem pmfEntropyBase_le_one {X : Type*} [Fintype X] (hX : 2 ≤ Fintype.card X) (p : PMF X) :
    pmfEntropyBase (Fintype.card X) p ≤ 1 := by
  have hlog_pos : 0 < Real.log (Fintype.card X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card X))
  rw [pmfEntropyBase_eq_shannonReal_div_log, div_le_one hlog_pos]
  exact pmfShannonEntropyReal_le_log_card p

/-- Positive base-$|X|$ entropy implies `2 ≤ Fintype.card X`. -/
theorem card_ge_two_of_zero_lt_pmfEntropyBase {X : Type*} [Fintype X] {p : PMF X}
    (hp : 0 < pmfEntropyBase (Fintype.card X) p) :
    2 ≤ Fintype.card X := by
  by_contra hlt
  have hle : Fintype.card X ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · simp [pmfEntropyBase_def, h0] at hp
  · simp [pmfEntropyBase_def, h1] at hp

end ConditionalEntropies

/-! ### Two-sided typical sets and conditional slices -/

section TypicalSetsDefs

/-- Base-$N$ two-sided $\delta$-typical finset for `n` i.i.d. draws from `p : PMF α`:
words `x : Fin n → α` satisfying
$N^{-n(H_N(p) + \delta)} \le p^n(x) \le N^{-n(H_N(p) - \delta)}$. -/
def margTypicalFinset {α : Type*} [Fintype α] (N n : ℕ) (p : PMF α) (δ : ℝ) :
    Finset (Fin n → α) :=
  Finset.univ.filter fun x ↦
    (N : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase N p + δ)) ≤
        (PMF.pi (fun _ : Fin n ↦ p) x).toReal ∧
      (PMF.pi (fun _ : Fin n ↦ p) x).toReal ≤
        (N : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase N p - δ))

/-- Definitional unfolding of `margTypicalFinset`. -/
lemma margTypicalFinset_def {α : Type*} [Fintype α] (N n : ℕ) (p : PMF α) (δ : ℝ) :
    margTypicalFinset N n p δ = Finset.univ.filter fun x ↦
      (N : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase N p + δ)) ≤
          (PMF.pi (fun _ : Fin n ↦ p) x).toReal ∧
        (PMF.pi (fun _ : Fin n ↦ p) x).toReal ≤
          (N : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase N p - δ)) := by rfl

/-- Membership characterization for `margTypicalFinset`. -/
@[simp] theorem mem_margTypicalFinset_iff {α : Type*} [Fintype α] {N n : ℕ} {p : PMF α}
    {δ : ℝ} {x : Fin n → α} :
    x ∈ margTypicalFinset N n p δ ↔
      (N : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase N p + δ)) ≤
          (PMF.pi (fun _ : Fin n ↦ p) x).toReal ∧
        (PMF.pi (fun _ : Fin n ↦ p) x).toReal ≤
          (N : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase N p - δ)) := by
  rw [margTypicalFinset_def, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

/-- Jointly $\delta$-typical pair finset $A_n(\delta) = (A_{n,1}(\delta) \times A_{n,2}(\delta))
\cap A_{n,3}(\delta)$ in base $|\mathcal{X}|$. -/
def typicalPairFinset {X Y : Type*} [Fintype X] [Fintype Y] (pX : PMF X)
    (W : DiscreteChannel X Y) (n : ℕ) (δ : ℝ) : Finset (Fin n → X × Y) := by
  classical
  exact Finset.univ.filter fun z ↦
    (fun i ↦ (z i).1) ∈ margTypicalFinset (Fintype.card X) n pX δ ∧
      (fun i ↦ (z i).2) ∈ margTypicalFinset (Fintype.card X) n (channelOutputPMF pX W) δ ∧
      z ∈ margTypicalFinset (Fintype.card X) n (channelJointPMF pX W) δ

/-- Definitional unfolding of `typicalPairFinset`. -/
lemma typicalPairFinset_def {X Y : Type*} [Fintype X] [Fintype Y] (pX : PMF X)
    (W : DiscreteChannel X Y) (n : ℕ) (δ : ℝ) :
    typicalPairFinset pX W n δ = by
      classical
      exact Finset.univ.filter fun z ↦
        (fun i ↦ (z i).1) ∈ margTypicalFinset (Fintype.card X) n pX δ ∧
          (fun i ↦ (z i).2) ∈ margTypicalFinset (Fintype.card X) n (channelOutputPMF pX W) δ ∧
          z ∈ margTypicalFinset (Fintype.card X) n (channelJointPMF pX W) δ := by rfl

/-- Membership characterization for `typicalPairFinset`. -/
@[simp] theorem mem_typicalPairFinset_iff {X Y : Type*} [Fintype X] [Fintype Y] {pX : PMF X}
    {W : DiscreteChannel X Y} {n : ℕ} {δ : ℝ} {z : Fin n → X × Y} :
    z ∈ typicalPairFinset pX W n δ ↔
      (fun i ↦ (z i).1) ∈ margTypicalFinset (Fintype.card X) n pX δ ∧
        (fun i ↦ (z i).2) ∈ margTypicalFinset (Fintype.card X) n (channelOutputPMF pX W) δ ∧
        z ∈ margTypicalFinset (Fintype.card X) n (channelJointPMF pX W) δ := by
  classical
  rw [typicalPairFinset_def, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

/-- Conditional typical slice $D_n(x, \delta) = \{y \in A_{n,2}(\delta) : (x, y) \in
A_n(\delta)\}$ for `x : Fin n → X`. -/
def typicalSlice {X Y : Type*} [Fintype X] [Fintype Y] (pX : PMF X)
    (W : DiscreteChannel X Y) (n : ℕ) (δ : ℝ) (x : Fin n → X) : Finset (Fin n → Y) := by
  classical
  exact (margTypicalFinset (Fintype.card X) n (channelOutputPMF pX W) δ).filter fun y ↦
    (fun i ↦ (x i, y i)) ∈ typicalPairFinset pX W n δ

/-- Definitional unfolding of `typicalSlice`. -/
lemma typicalSlice_def {X Y : Type*} [Fintype X] [Fintype Y] (pX : PMF X)
    (W : DiscreteChannel X Y) (n : ℕ) (δ : ℝ) (x : Fin n → X) :
    typicalSlice pX W n δ x = by
      classical
      exact (margTypicalFinset (Fintype.card X) n (channelOutputPMF pX W) δ).filter fun y ↦
        (fun i ↦ (x i, y i)) ∈ typicalPairFinset pX W n δ := by rfl

/-- Membership characterization for `typicalSlice`. -/
@[simp] theorem mem_typicalSlice_iff {X Y : Type*} [Fintype X] [Fintype Y] {pX : PMF X}
    {W : DiscreteChannel X Y} {n : ℕ} {δ : ℝ} {x : Fin n → X} {y : Fin n → Y} :
    y ∈ typicalSlice pX W n δ x ↔
      y ∈ margTypicalFinset (Fintype.card X) n (channelOutputPMF pX W) δ ∧
        (fun i ↦ (x i, y i)) ∈ typicalPairFinset pX W n δ := by
  classical
  rw [typicalSlice_def, Finset.mem_filter]

/-- Membership in `typicalSlice pX W n δ x` is equivalent to `(x, y) ∈ typicalPairFinset`. -/
theorem mem_typicalSlice_iff_mem_typicalPairFinset {X Y : Type*} [Fintype X] [Fintype Y]
    {pX : PMF X} {W : DiscreteChannel X Y} {n : ℕ} {δ : ℝ} {x : Fin n → X} {y : Fin n → Y} :
    y ∈ typicalSlice pX W n δ x ↔ (fun i ↦ (x i, y i)) ∈ typicalPairFinset pX W n δ := by
  rw [mem_typicalSlice_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  exact (mem_typicalPairFinset_iff.mp h).2.1

/-- Every `typicalSlice pX W n δ x` is a subset of the output typical set
`margTypicalFinset (Fintype.card X) n (channelOutputPMF pX W) δ`. -/
theorem typicalSlice_subset_margTypicalFinset {X Y : Type*} [Fintype X] [Fintype Y]
    (pX : PMF X) (W : DiscreteChannel X Y) (n : ℕ) (δ : ℝ) (x : Fin n → X) :
    typicalSlice pX W n δ x ⊆
      margTypicalFinset (Fintype.card X) n (channelOutputPMF pX W) δ := by
  intro y hy
  exact (mem_typicalSlice_iff.mp hy).1

end TypicalSetsDefs

/-! ### Chebyshev weak-law concentration and slice-sum identity -/

section ConcentrationAndSliceSum

private lemma piSplit_toReal {ι α : Type*} [Fintype ι] [DecidableEq ι] (μ : PMF α) (i : ι)
    (a : α) (rest : {k // k ≠ i} → α) :
    (PMF.pi (fun _ : ι ↦ μ) ((Equiv.piSplitAt i (fun _ ↦ α)).symm (a, rest))).toReal =
      (μ a).toReal * (PMF.pi (fun _ : {k // k ≠ i} ↦ μ) rest).toReal := by
  let eqv := (Equiv.piSplitAt i (fun _ ↦ α)).symm
  rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : eqv (a, rest) i = a := by simp [eqv]
  rw [hi]
  congr 1
  rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
  let esub : ↥(Finset.univ.erase i) ≃ {k : ι // k ≠ i} :=
    { toFun := fun k ↦ ⟨k.1, (Finset.mem_erase.mp k.2).1⟩
      invFun := fun k ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← esub.symm.prod_comp]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk : eqv (a, rest) k.1 = rest k := by simp [eqv, k.2]
  change (μ (eqv (a, rest) k.1)).toReal = (μ (rest k)).toReal
  rw [hk]

private lemma sum_pi_eval_mul {α : Type*} [Fintype α] (n : ℕ) (μ : PMF α) (g : α → ℝ)
    (i : Fin n) :
    (∑ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * g (w i)) =
      ∑ a : α, (μ a).toReal * g a := by
  let eqv := (Equiv.piSplitAt i (fun _ : Fin n ↦ α)).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (a : α) (rest : {k : Fin n // k ≠ i} → α),
      (PMF.pi (fun _ : Fin n ↦ μ) (eqv (a, rest))).toReal * g (eqv (a, rest) i) =
        ((μ a).toReal * g a) * (PMF.pi (fun _ : {k // k ≠ i} ↦ μ) rest).toReal :=
    fun a rest ↦ by
      have hi : eqv (a, rest) i = a := by simp [eqv]
      rw [hi, piSplit_toReal μ i a rest]
      ring
  simp_rw [hterm, ← Finset.mul_sum, (PMF.pi (fun _ : {k : Fin n // k ≠ i} ↦ μ)).sum_toReal_eq_one,
    mul_one]

private lemma sum_pi_pair_mul {α : Type*} [Fintype α] {n : ℕ} (μ : PMF α) {m m' : Fin n}
    (hne : m' ≠ m) (G : α → α → ℝ) :
    (∑ c : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) c).toReal * G (c m) (c m')) =
      ∑ a : α, ∑ b : α, (μ a).toReal * (μ b).toReal * G a b := by
  let eqv1 := (Equiv.piSplitAt m (fun _ : Fin n ↦ α)).symm
  let j₀ : {j : Fin n // j ≠ m} := ⟨m', hne⟩
  rw [← eqv1.sum_comp, Fintype.sum_prod_type]
  have hs1 : ∀ (a : α) (rest : {j : Fin n // j ≠ m} → α),
      (PMF.pi (fun _ : Fin n ↦ μ) (eqv1 (a, rest))).toReal * G (eqv1 (a, rest) m)
          (eqv1 (a, rest) m') =
        (μ a).toReal * ((PMF.pi (fun _ : {j // j ≠ m} ↦ μ) rest).toReal * G a (rest j₀)) :=
    fun a rest ↦ by
      have h1 : eqv1 (a, rest) m = a := by simp [eqv1]
      have h2 : eqv1 (a, rest) m' = rest j₀ := by simp [eqv1, j₀, hne]
      rw [h1, h2, piSplit_toReal μ m a rest]
      ring
  simp_rw [hs1, ← Finset.mul_sum]
  let eqv2 := (Equiv.piSplitAt j₀ (fun _ : {j : Fin n // j ≠ m} ↦ α)).symm
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h2 : (∑ rest : {j : Fin n // j ≠ m} → α,
      (PMF.pi (fun _ : {j // j ≠ m} ↦ μ) rest).toReal * G a (rest j₀)) =
      ∑ b : α, (μ b).toReal * G a b := by
    rw [← eqv2.sum_comp, Fintype.sum_prod_type]
    have hs2 : ∀ (b : α) (rest2 : {k // k ≠ j₀} → α),
        (PMF.pi (fun _ : {j // j ≠ m} ↦ μ) (eqv2 (b, rest2))).toReal *
            G a (eqv2 (b, rest2) j₀) =
          ((μ b).toReal * G a b) * (PMF.pi (fun _ : {k // k ≠ j₀} ↦ μ) rest2).toReal :=
      fun b rest2 ↦ by
        have hj0 : eqv2 (b, rest2) j₀ = b := by simp [eqv2]
        rw [hj0, piSplit_toReal μ j₀ b rest2]
        ring
    simp_rw [hs2, ← Finset.mul_sum,
      (PMF.pi (fun _ : {k // k ≠ j₀} ↦ μ)).sum_toReal_eq_one, mul_one]
  rw [h2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

private lemma sum_pi_centered_sq {α : Type*} [Fintype α] (n : ℕ) (μ : PMF α) {g : α → ℝ}
    (hmean : ∑ a : α, (μ a).toReal * g a = 0) :
    (∑ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (∑ i : Fin n, g (w i)) ^ 2) =
      (n : ℝ) * ∑ a : α, (μ a).toReal * (g a) ^ 2 := by
  have hexp : ∀ w : Fin n → α,
      (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (∑ i : Fin n, g (w i)) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n,
          (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (g (w i) * g (w j)) := fun w ↦ by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have houter : ∀ i : Fin n,
      (∑ w : Fin n → α, ∑ j : Fin n,
          (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (g (w i) * g (w j))) =
        ∑ a : α, (μ a).toReal * (g a) ^ 2 := fun i ↦ by
    rw [Finset.sum_comm]
    have hpair : ∀ j : Fin n,
        (∑ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (g (w i) * g (w j))) =
          if j = i then ∑ a : α, (μ a).toReal * (g a) ^ 2 else 0 := fun j ↦ by
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, ← sq]
        exact sum_pi_eval_mul n μ (fun a ↦ (g a) ^ 2) j
      · simp only [hji, ↓reduceIte]
        rw [sum_pi_pair_mul μ hji (fun a b ↦ g a * g b)]
        have hfac : ∀ a : α, (∑ b : α, (μ a).toReal * (μ b).toReal * (g a * g b)) =
            ((μ a).toReal * g a) * ∑ b : α, (μ b).toReal * g b := fun a ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ ↦ by ring
        simp_rw [hfac, ← Finset.sum_mul, hmean, zero_mul]
    simp_rw [hpair]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [houter]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Chebyshev weak-law concentration bound for the two-sided typical set `margTypicalFinset`:
for `2 ≤ N`, `1 ≤ n`, and `0 < δ`, the probability mass outside `margTypicalFinset N n p δ` is
at most `Var_p(log_N p(X) + H_N(p)) / (n * δ^2)`. -/
theorem sum_notMem_margTypicalFinset_le {α : Type*} [Fintype α] [DecidableEq α]
    {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) (p : PMF α) {δ : ℝ} (hδ : 0 < δ) :
    (∑ x : Fin n → α,
      if x ∉ margTypicalFinset N n p δ then (PMF.pi (fun _ : Fin n ↦ p) x).toReal else 0) ≤
      (∑ a : α,
        (p a).toReal * (Real.log (p a).toReal / Real.log N + pmfEntropyBase N p) ^ 2) /
        ((n : ℝ) * δ ^ 2) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hndlog_pos : 0 < (n : ℝ) * (δ * Real.log (N : ℝ)) :=
    mul_pos hn_pos (mul_pos hδ hlogN_pos)
  let g : α → ℝ := fun a ↦ -Real.log (p a).toReal - pmfShannonEntropyReal p
  have hg_mean : ∑ a : α, (p a).toReal * g a = 0 := by
    have hterm : ∀ a : α, (p a).toReal * g a =
        Real.negMulLog (p a).toReal - (p a).toReal * pmfShannonEntropyReal p := fun a ↦ by
      dsimp only [g]
      rw [Real.negMulLog_def]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul,
      ← pmfShannonEntropyReal_def, sub_self]
  let S_bad : Finset (Fin n → α) := Finset.univ.filter (· ∉ margTypicalFinset N n p δ)
  have hterm : ∀ x ∈ S_bad,
      ((n : ℝ) * (δ * Real.log (N : ℝ))) ^ 2 * (PMF.pi (fun _ : Fin n ↦ p) x).toReal ≤
        (PMF.pi (fun _ : Fin n ↦ p) x).toReal * (∑ i : Fin n, g (x i)) ^ 2 := fun x hx ↦ by
    by_cases hx0 : (PMF.pi (fun _ : Fin n ↦ p) x).toReal = 0
    · rw [hx0, mul_zero, zero_mul]
    · have hx_pos : 0 < (PMF.pi (fun _ : Fin n ↦ p) x).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hx0)
      have hfac_ne : ∀ i : Fin n, (p (x i)).toReal ≠ 0 := fun i hi ↦ by
        have hpi0 : (PMF.pi (fun _ : Fin n ↦ p) x).toReal = 0 := by
          rw [PMF.pi_apply, ENNReal.toReal_prod, Finset.prod_eq_zero (Finset.mem_univ i) hi]
        exact hx0 hpi0
      have hlog_pi : Real.log (PMF.pi (fun _ : Fin n ↦ p) x).toReal =
          ∑ i : Fin n, Real.log (p (x i)).toReal := by
        rw [PMF.pi_apply, ENNReal.toReal_prod, Real.log_prod fun i _ ↦ hfac_ne i]
      have hsum_g : (∑ i : Fin n, g (x i)) =
          -Real.log (PMF.pi (fun _ : Fin n ↦ p) x).toReal -
            (n : ℝ) * pmfShannonEntropyReal p := by
        dsimp only [g]
        rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul, ← hlog_pi]
      have hnot : ¬ ((N : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase N p + δ)) ≤
            (PMF.pi (fun _ : Fin n ↦ p) x).toReal ∧
          (PMF.pi (fun _ : Fin n ↦ p) x).toReal ≤
            (N : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase N p - δ))) := fun hmem ↦
        (Finset.mem_filter.mp hx).2 (mem_margTypicalFinset_iff.mpr hmem)
      have hent_mul : pmfEntropyBase N p * Real.log (N : ℝ) = pmfShannonEntropyReal p := by
        rw [pmfEntropyBase_eq_shannonReal_div_log, div_mul_cancel₀ _ hlogN_pos.ne']
      have hsq : ((n : ℝ) * (δ * Real.log (N : ℝ))) ^ 2 ≤ (∑ i : Fin n, g (x i)) ^ 2 := by
        rcases not_and_or.mp hnot with hlo | hhi
        · have hlt := lt_of_not_ge hlo
          have hlog_lt := Real.log_lt_log hx_pos hlt
          rw [Real.log_rpow hN_pos] at hlog_lt
          have hbound : (n : ℝ) * (δ * Real.log (N : ℝ)) < ∑ i : Fin n, g (x i) := by
            have hlin : (-(n : ℝ) * (pmfEntropyBase N p + δ)) * Real.log (N : ℝ) =
                -(n : ℝ) * pmfShannonEntropyReal p - (n : ℝ) * (δ * Real.log (N : ℝ)) := by
              calc (-(n : ℝ) * (pmfEntropyBase N p + δ)) * Real.log (N : ℝ)
                  = -(n : ℝ) * (pmfEntropyBase N p * Real.log (N : ℝ)) -
                      (n : ℝ) * (δ * Real.log (N : ℝ)) := by ring
                _ = -(n : ℝ) * pmfShannonEntropyReal p - (n : ℝ) * (δ * Real.log (N : ℝ)) := by
                      rw [hent_mul]
            rw [hlin] at hlog_lt
            linarith
          exact pow_le_pow_left₀ hndlog_pos.le hbound.le 2
        · have hlt := lt_of_not_ge hhi
          have hlog_lt := Real.log_lt_log (Real.rpow_pos_of_pos hN_pos _) hlt
          rw [Real.log_rpow hN_pos] at hlog_lt
          have hbound : (n : ℝ) * (δ * Real.log (N : ℝ)) < -(∑ i : Fin n, g (x i)) := by
            have hlin : (-(n : ℝ) * (pmfEntropyBase N p - δ)) * Real.log (N : ℝ) =
                -(n : ℝ) * pmfShannonEntropyReal p + (n : ℝ) * (δ * Real.log (N : ℝ)) := by
              calc (-(n : ℝ) * (pmfEntropyBase N p - δ)) * Real.log (N : ℝ)
                  = -(n : ℝ) * (pmfEntropyBase N p * Real.log (N : ℝ)) +
                      (n : ℝ) * (δ * Real.log (N : ℝ)) := by ring
                _ = -(n : ℝ) * pmfShannonEntropyReal p + (n : ℝ) * (δ * Real.log (N : ℝ)) := by
                      rw [hent_mul]
            rw [hlin] at hlog_lt
            linarith
          rw [← neg_sq (∑ i : Fin n, g (x i))]
          exact pow_le_pow_left₀ hndlog_pos.le hbound.le 2
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hsq hx_pos.le
  have hsum_eq :
      (∑ x : Fin n → α,
        if x ∉ margTypicalFinset N n p δ then (PMF.pi (fun _ : Fin n ↦ p) x).toReal else 0) =
        ∑ x ∈ S_bad, (PMF.pi (fun _ : Fin n ↦ p) x).toReal := by
    dsimp only [S_bad]
    rw [Finset.sum_filter]
  rw [hsum_eq]
  have hsum_le :
      ((n : ℝ) * (δ * Real.log (N : ℝ))) ^ 2 *
          (∑ x ∈ S_bad, (PMF.pi (fun _ : Fin n ↦ p) x).toReal) ≤
        (n : ℝ) * ∑ a : α, (p a).toReal * (g a) ^ 2 := by
    rw [Finset.mul_sum, ← sum_pi_centered_sq n p hg_mean]
    exact (Finset.sum_le_sum hterm).trans
      (Finset.sum_le_univ_sum_of_nonneg fun w ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
  have hrhs_eq :
      (∑ a : α, (p a).toReal * (g a) ^ 2) / (Real.log (N : ℝ)) ^ 2 =
        ∑ a : α, (p a).toReal *
          (Real.log (p a).toReal / Real.log (N : ℝ) + pmfEntropyBase N p) ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [g]
    rw [pmfEntropyBase_eq_shannonReal_div_log]
    have hne : Real.log (N : ℝ) ≠ 0 := hlogN_pos.ne'
    field_simp [hne]
    ring
  rw [le_div_iff₀ (mul_pos hn_pos (sq_pos_of_pos hδ)), ← hrhs_eq]
  have hden_pos : 0 < (n : ℝ) * (Real.log (N : ℝ)) ^ 2 :=
    mul_pos hn_pos (sq_pos_of_pos hlogN_pos)
  rw [← mul_le_mul_iff_of_pos_left hden_pos]
  have hrew_lhs :
      ((n : ℝ) * (Real.log (N : ℝ)) ^ 2) *
          ((∑ x ∈ S_bad, (PMF.pi (fun _ : Fin n ↦ p) x).toReal) * ((n : ℝ) * δ ^ 2)) =
        ((n : ℝ) * (δ * Real.log (N : ℝ))) ^ 2 *
          ∑ x ∈ S_bad, (PMF.pi (fun _ : Fin n ↦ p) x).toReal := by ring
  have hrew_rhs :
      ((n : ℝ) * (Real.log (N : ℝ)) ^ 2) *
          ((∑ a : α, (p a).toReal * (g a) ^ 2) / (Real.log (N : ℝ)) ^ 2) =
        (n : ℝ) * ∑ a : α, (p a).toReal * (g a) ^ 2 := by
    have hne : Real.log (N : ℝ) ≠ 0 := hlogN_pos.ne'
    field_simp [hne]
  rw [hrew_lhs, hrew_rhs]
  exact hsum_le

private lemma one_sub_sum_finset_pmf {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : Finset Ω) (μ : PMF Ω) :
    1 - ∑ x ∈ S, (μ x).toReal = ∑ x : Ω, if x ∉ S then (μ x).toReal else 0 := by
  have hcompl : Finset.univ.filter (· ∉ S) = Sᶜ := by ext x; simp
  have htot : (∑ x ∈ S, (μ x).toReal) + ∑ x ∈ Sᶜ, (μ x).toReal = 1 := by
    rw [Finset.sum_add_sum_compl, μ.sum_toReal_eq_one]
  rw [← Finset.sum_filter (s := Finset.univ) (p := (· ∉ S)), hcompl]
  linarith

private lemma sum_finset_eq_sum_ite {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : Finset Ω) (f : Ω → ℝ) :
    (∑ x ∈ S, f x) = ∑ x : Ω, if x ∈ S then f x else 0 := by
  symm
  rw [← Finset.sum_filter]
  congr 1
  ext x
  simp

/-- Complement form of `sum_notMem_margTypicalFinset_le` avoiding `[DecidableEq α]`. -/
theorem one_sub_sum_margTypicalFinset_le {α : Type*} [Fintype α] {N n : ℕ}
    (hN : 2 ≤ N) (hn : 1 ≤ n) (p : PMF α) {δ : ℝ} (hδ : 0 < δ) :
    1 - ∑ x ∈ margTypicalFinset N n p δ, (PMF.pi (fun _ : Fin n ↦ p) x).toReal ≤
      (∑ a : α,
        (p a).toReal * (Real.log (p a).toReal / Real.log N + pmfEntropyBase N p) ^ 2) /
        ((n : ℝ) * δ ^ 2) := by
  classical
  rw [one_sub_sum_finset_pmf]
  exact sum_notMem_margTypicalFinset_le hN hn p hδ

private def pairFunEquiv (X Y : Type*) (n : ℕ) :
    (Fin n → X × Y) ≃ (Fin n → X) × (Fin n → Y) where
  toFun z := (fun i ↦ (z i).1, fun i ↦ (z i).2)
  invFun xy := fun i ↦ (xy.1 i, xy.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma sum_pairFun_eq {X Y : Type*} [Fintype X] [Fintype Y] (n : ℕ)
    (F : (Fin n → X × Y) → ℝ) :
    (∑ z : Fin n → X × Y, F z) =
      ∑ x : Fin n → X, ∑ y : Fin n → Y, F (fun i ↦ (x i, y i)) := by
  rw [Fintype.sum_equiv (pairFunEquiv X Y n) F
      (fun xy ↦ F (fun i ↦ (xy.1 i, xy.2 i))) (fun _ ↦ rfl),
    Fintype.sum_prod_type]

private lemma sum_pi_channelJointPMF_snd {X Y : Type*} [Fintype Y]
    (pX : PMF X) (W : DiscreteChannel X Y) (n : ℕ) (x : Fin n → X) :
    (∑ y : Fin n → Y,
      (PMF.pi (fun _ : Fin n ↦ channelJointPMF pX W) (fun i ↦ (x i, y i))).toReal) =
      (PMF.pi (fun _ : Fin n ↦ pX) x).toReal := by
  simp_rw [PMF.pi_apply, ENNReal.toReal_prod, channelJointPMF_apply, ENNReal.toReal_mul]
  rw [← Fintype.prod_sum fun (i : Fin n) (y_i : Y) ↦ (pX (x i)).toReal * (W (x i) y_i).toReal]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum, (W (x i)).sum_toReal_eq_one, mul_one]

private lemma sum_pi_channelJointPMF_fst {X Y : Type*} [Fintype X]
    (pX : PMF X) (W : DiscreteChannel X Y) (n : ℕ) (y : Fin n → Y) :
    (∑ x : Fin n → X,
      (PMF.pi (fun _ : Fin n ↦ channelJointPMF pX W) (fun i ↦ (x i, y i))).toReal) =
      (PMF.pi (fun _ : Fin n ↦ channelOutputPMF pX W) y).toReal := by
  simp_rw [PMF.pi_apply, ENNReal.toReal_prod]
  rw [← Fintype.prod_sum fun (i : Fin n) (x_i : X) ↦
    (channelJointPMF pX W (x_i, y i)).toReal]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [toReal_channelOutputPMF_apply]
  refine Finset.sum_congr rfl fun x_i _ ↦ ?_
  rw [channelJointPMF_apply, ENNReal.toReal_mul]

private lemma one_sub_sum_typicalPairFinset_le {X Y : Type*} [Fintype X] [Fintype Y]
    (hX : 2 ≤ Fintype.card X) {n : ℕ} (hn : 1 ≤ n) (pX : PMF X) (W : DiscreteChannel X Y)
    {δ : ℝ} (hδ : 0 < δ) :
    1 - ∑ z ∈ typicalPairFinset pX W n δ,
        (PMF.pi (fun _ : Fin n ↦ channelJointPMF pX W) z).toReal ≤
      ((∑ x : X, (pX x).toReal *
          (Real.log (pX x).toReal / Real.log (Fintype.card X) +
            pmfEntropyBase (Fintype.card X) pX) ^ 2) +
        (∑ y : Y, (channelOutputPMF pX W y).toReal *
          (Real.log (channelOutputPMF pX W y).toReal / Real.log (Fintype.card X) +
            pmfEntropyBase (Fintype.card X) (channelOutputPMF pX W)) ^ 2) +
        (∑ z : X × Y, (channelJointPMF pX W z).toReal *
          (Real.log (channelJointPMF pX W z).toReal / Real.log (Fintype.card X) +
            pmfEntropyBase (Fintype.card X) (channelJointPMF pX W)) ^ 2)) /
        ((n : ℝ) * δ ^ 2) := by
  classical
  let N := Fintype.card X
  let q := channelJointPMF pX W
  let pY := channelOutputPMF pX W
  let A1 := margTypicalFinset N n pX δ
  let A2 := margTypicalFinset N n pY δ
  let A3 := margTypicalFinset N n q δ
  have hunion :
      (∑ z : Fin n → X × Y,
        if z ∉ typicalPairFinset pX W n δ then (PMF.pi (fun _ : Fin n ↦ q) z).toReal else 0) ≤
        (∑ z : Fin n → X × Y,
          if (fun i ↦ (z i).1) ∉ A1 then (PMF.pi (fun _ : Fin n ↦ q) z).toReal else 0) +
        (∑ z : Fin n → X × Y,
          if (fun i ↦ (z i).2) ∉ A2 then (PMF.pi (fun _ : Fin n ↦ q) z).toReal else 0) +
        (∑ z : Fin n → X × Y,
          if z ∉ A3 then (PMF.pi (fun _ : Fin n ↦ q) z).toReal else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    have hnn : 0 ≤ (PMF.pi (fun _ : Fin n ↦ q) z).toReal := ENNReal.toReal_nonneg
    by_cases h1 : (fun i ↦ (z i).1) ∈ A1 <;>
      by_cases h2 : (fun i ↦ (z i).2) ∈ A2 <;>
      by_cases h3 : z ∈ A3 <;>
      simp only [A1, A2, A3, N, q, pY, mem_typicalPairFinset_iff, h1, h2, h3, ↓reduceIte,
        not_true_eq_false, not_false_eq_true, and_self, and_true, and_false] <;>
      linarith
  have hm1 :
      (∑ z : Fin n → X × Y,
        if (fun i ↦ (z i).1) ∉ A1 then (PMF.pi (fun _ : Fin n ↦ q) z).toReal else 0) =
        ∑ x : Fin n → X, if x ∉ A1 then (PMF.pi (fun _ : Fin n ↦ pX) x).toReal else 0 := by
    rw [sum_pairFun_eq n
      (fun z ↦ if (fun i ↦ (z i).1) ∉ A1 then (PMF.pi (fun _ : Fin n ↦ q) z).toReal else 0)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ A1
    · simp [hx]
    · simp only [hx, not_false_eq_true, ↓reduceIte]
      exact sum_pi_channelJointPMF_snd pX W n x
  have hm2 :
      (∑ z : Fin n → X × Y,
        if (fun i ↦ (z i).2) ∉ A2 then (PMF.pi (fun _ : Fin n ↦ q) z).toReal else 0) =
        ∑ y : Fin n → Y, if y ∉ A2 then (PMF.pi (fun _ : Fin n ↦ pY) y).toReal else 0 := by
    rw [sum_pairFun_eq n
      (fun z ↦ if (fun i ↦ (z i).2) ∉ A2 then (PMF.pi (fun _ : Fin n ↦ q) z).toReal else 0),
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y ∈ A2
    · simp [hy]
    · simp only [hy, not_false_eq_true, ↓reduceIte]
      exact sum_pi_channelJointPMF_fst pX W n y
  have hb1 := sum_notMem_margTypicalFinset_le hX hn pX hδ
  have hb2 := sum_notMem_margTypicalFinset_le hX hn pY hδ
  have hb3 := sum_notMem_margTypicalFinset_le hX hn q hδ
  rw [one_sub_sum_finset_pmf]
  refine hunion.trans ?_
  rw [hm1, hm2]
  have hsum_add : _ ≤ _ + _ + _ := add_le_add (add_le_add hb1 hb2) hb3
  simpa only [add_div] using hsum_add

/-- As $n \to \infty$, the probability mass outside `typicalPairFinset pX W n δ` tends to `0`. -/
theorem tendsto_prob_notMem_typicalPairFinset {X Y : Type*} [Fintype X] [Fintype Y]
    (hX : 2 ≤ Fintype.card X) (pX : PMF X) (W : DiscreteChannel X Y) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto
      (fun n ↦ 1 - ∑ z ∈ typicalPairFinset pX W n δ,
        (PMF.pi (fun _ : Fin n ↦ channelJointPMF pX W) z).toReal)
      atTop (nhds 0) := by
  let C : ℝ :=
    (∑ x : X, (pX x).toReal *
        (Real.log (pX x).toReal / Real.log (Fintype.card X) +
          pmfEntropyBase (Fintype.card X) pX) ^ 2) +
      (∑ y : Y, (channelOutputPMF pX W y).toReal *
        (Real.log (channelOutputPMF pX W y).toReal / Real.log (Fintype.card X) +
          pmfEntropyBase (Fintype.card X) (channelOutputPMF pX W)) ^ 2) +
      (∑ z : X × Y, (channelJointPMF pX W z).toReal *
        (Real.log (channelJointPMF pX W z).toReal / Real.log (Fintype.card X) +
          pmfEntropyBase (Fintype.card X) (channelJointPMF pX W)) ^ 2)
  have hlim : Tendsto (fun n : ℕ ↦ (C / δ ^ 2) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' ?_ ?_ hlim
  · refine Eventually.of_forall fun n ↦ sub_nonneg.mpr ?_
    exact (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg).trans_eq
      (PMF.pi fun _ : Fin n ↦ channelJointPMF pX W).sum_toReal_eq_one
  · filter_upwards [eventually_ge_atTop 1] with n hn
    refine (one_sub_sum_typicalPairFinset_le hX hn pX W hδ).trans_eq ?_
    dsimp only [C]
    rw [div_div, mul_comm (δ ^ 2) (n : ℝ)]

/-- For `2 ≤ Fintype.card X` and `0 < δ`, the joint typical set `typicalPairFinset pX W n δ`
carries probability mass at least `1 - δ^2` for all sufficiently large `n`. -/
theorem prob_typicalPairFinset_ge {X Y : Type*} [Fintype X] [Fintype Y]
    (hX : 2 ≤ Fintype.card X) (pX : PMF X) (W : DiscreteChannel X Y) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop,
      1 - δ ^ 2 ≤
        ∑ z ∈ typicalPairFinset pX W n δ,
          (PMF.pi (fun _ : Fin n ↦ channelJointPMF pX W) z).toReal := by
  have ht := (tendsto_order.mp (tendsto_prob_notMem_typicalPairFinset hX pX W hδ)).2 (δ ^ 2)
    (sq_pos_of_pos hδ)
  filter_upwards [ht] with n hn
  linarith

/-- Slice decomposition of the joint typical-set probability mass:
summing `(x, y) ↦ p(x, y)` over `x ∈ A_{n,1}(δ)` and `y ∈ D_n(x, δ)` equals summing over
`z ∈ A_n(δ)`. -/
theorem sum_typicalSlice_eq_sum_typicalPairFinset {X Y : Type*} [Fintype X] [Fintype Y]
    (pX : PMF X) (W : DiscreteChannel X Y) (n : ℕ) (δ : ℝ) :
    (∑ x ∈ margTypicalFinset (Fintype.card X) n pX δ,
      ∑ y ∈ typicalSlice pX W n δ x,
        (PMF.pi (fun _ : Fin n ↦ channelJointPMF pX W) (fun i ↦ (x i, y i))).toReal) =
      ∑ z ∈ typicalPairFinset pX W n δ,
        (PMF.pi (fun _ : Fin n ↦ channelJointPMF pX W) z).toReal := by
  classical
  let q := channelJointPMF pX W
  let A1 := margTypicalFinset (Fintype.card X) n pX δ
  change (∑ x ∈ A1, ∑ y ∈ typicalSlice pX W n δ x,
      (PMF.pi (fun _ : Fin n ↦ q) (fun i ↦ (x i, y i))).toReal) =
    ∑ z ∈ typicalPairFinset pX W n δ, (PMF.pi (fun _ : Fin n ↦ q) z).toReal
  rw [sum_finset_eq_sum_ite A1, sum_finset_eq_sum_ite (typicalPairFinset pX W n δ),
    sum_pairFun_eq n (fun z ↦ if z ∈ typicalPairFinset pX W n δ then
      (PMF.pi (fun _ : Fin n ↦ q) z).toReal else 0)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ A1
  · simp only [hx, ↓reduceIte]
    rw [sum_finset_eq_sum_ite (typicalSlice pX W n δ x)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [mem_typicalSlice_iff_mem_typicalPairFinset]
  · simp only [hx, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have hnot : (fun i ↦ (x i, y i)) ∉ typicalPairFinset pX W n δ := fun hmem ↦
      hx (mem_typicalPairFinset_iff.mp hmem).1
    simp only [hnot, ↓reduceIte]

end ConcentrationAndSliceSum

end

end Papers.arxiv_2012_10897
