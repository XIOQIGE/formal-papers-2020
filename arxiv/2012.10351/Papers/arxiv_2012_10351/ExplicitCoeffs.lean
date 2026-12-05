module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oxana A. Manita, Mark A. Peletier, Jacobus
   W. Portegies, Jaron Sanders, Albert Senen-Cerda, "Universal Approximation in Dropout Neural
   Networks", arXiv:2012.10351 (v1), https://arxiv.org/abs/2012.10351. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_10351.ProbHelpers

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Explicit Coefficients Under Block Independence

Formalization of Section 3.3 and Appendix A.3 of *Universal Approximation in Dropout Neural
Networks* (`arXiv:2012.10351v1`), computing the exact linear combination coefficients $a_U$ when
the filter variables are partitioned into mutually independent Bernoulli blocks (covering both
general block-dropout and dropconnect).

## Main declarations

* `muCoeff`, `example_mu_identity_of_ne_zero`, `example_mu_identity`: polynomial-inversion
  coefficient $\mu_K$ and proof via `MvPolynomial (Fin r) ℝ` that $\mu_K = \mathbf{1}_{K =
  \overline{1, r}}$ (`lemma:example_mu_identity`).
* `blockSet`, `embedPartition`, `blockOfPartition`: block partitions of `Fin n` indexed by
  `Fin r`, the embedding $\iota : 2^r \to 2^n$, and the bridge from pairwise-disjoint coverings.
* `example_expectation_subset`, `example_expectation_subset_filter`,
  `example_expectation_subset_partition`: subset expansion of
  $\mathbb{E}[\Psi(x, (w \odot \mathbf{1}_{\iota(S)}) \odot f)]$ over $K \subseteq S$.
* `coefficients_aU_under_independence_conditions`, `coefficients_aU_partition`,
  `coefficients_aU_dropconnect`, `coefficients_aU_dropoutNet`: explicit coefficients $a_V$ in
  $\Psi(x, w) = \sum_V a_V \mathbb{E}[\Psi(x, (w \odot \mathbf{1}_V) \odot f)]$.

## Source correspondence

* `UADNNs.tex` (`arXiv:2012.10351v1`):
  - Sec. 3.3 (`\label{sec:explicit-computation}`):
    `prop:Coefficients_aU_under_independence_conditions`
    (`coefficients_aU_under_independence_conditions`, `coefficients_aU_partition`,
    `coefficients_aU_dropconnect`).
  - App. A.3 (`\label{sec:proof_explicit_computation}`): `lemma:example_mu_identity`,
    `lemma:example_expectation_subset`.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Function

namespace Papers.arxiv_2012_10351

/-! ### Polynomial Inversion Coefficient Identity -/

/-- Coefficient $\mu_K$ in `lemma:example_mu_identity`:
$$\mu_K := \sum_{S : K \subseteq S} \prod_{i \in S} q_i \prod_{i \in S^c} (1 - q_i)
\prod_{i \in K} q_i^{-1} \prod_{i \in S \setminus K} (1 - q_i^{-1}).$$ -/
noncomputable def muCoeff (r : ℕ) (q : Fin r → ℝ) (K : Finset (Fin r)) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin r) ↦ K ⊆ S),
    (∏ i ∈ S, q i) * (∏ i ∈ Sᶜ, (1 - q i)) *
      (∏ i ∈ K, (q i)⁻¹) * (∏ i ∈ S \ K, (1 - (q i)⁻¹))

/-- Definitional equation for `muCoeff`. -/
theorem muCoeff_def (r : ℕ) (q : Fin r → ℝ) (K : Finset (Fin r)) :
    muCoeff r q K =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin r) ↦ K ⊆ S),
        (∏ i ∈ S, q i) * (∏ i ∈ Sᶜ, (1 - q i)) *
          (∏ i ∈ K, (q i)⁻¹) * (∏ i ∈ S \ K, (1 - (q i)⁻¹)) := rfl

private theorem filter_subset_eq_powerset {r : ℕ} (S : Finset (Fin r)) :
    Finset.univ.filter (fun K : Finset (Fin r) ↦ K ⊆ S) = S.powerset := by
  ext K; simp [Finset.mem_powerset]

private noncomputable def squarefreeMonom {r : ℕ} (K : Finset (Fin r)) : Fin r →₀ ℕ :=
  Finsupp.indicator K (fun _ _ ↦ 1)

private theorem squarefreeMonom_injective {r : ℕ} :
    Function.Injective (squarefreeMonom (r := r)) := by
  classical
  intro K₁ K₂ h; ext j
  have hj := congrFun (congrArg DFunLike.coe h) j
  by_cases h₁ : j ∈ K₁ <;> by_cases h₂ : j ∈ K₂ <;> simp [squarefreeMonom, h₁, h₂] at hj ⊢

private theorem prod_X_eq_monomial {r : ℕ} (K : Finset (Fin r)) :
    (∏ i ∈ K, (MvPolynomial.X i : MvPolynomial (Fin r) ℝ)) =
      MvPolynomial.monomial (squarefreeMonom K) 1 := by
  change _ = MvPolynomial.monomial (Finsupp.indicator K (fun _ _ ↦ 1)) 1
  simpa only [pow_one] using MvPolynomial.prod_X_pow (fun _ ↦ (1 : ℕ)) K

/-- Algebraic form of `lemma:example_mu_identity` requiring only `q i ≠ 0` for all `i`. Proved
by expanding $\prod_i (q_i x_i + (1 - q_i))$ in `MvPolynomial (Fin r) ℝ`, substituting
$x_i = q_i^{-1} y_i + (1 - q_i^{-1})$, and comparing coefficients of the squarefree monomial
$y^K$. -/
theorem example_mu_identity_of_ne_zero {r : ℕ} {q : Fin r → ℝ} (hq : ∀ i, q i ≠ 0)
    (K : Finset (Fin r)) :
    muCoeff r q K = if K = Finset.univ then 1 else 0 := by
  classical
  let qPoly : MvPolynomial (Fin r) ℝ :=
    ∏ i : Fin r, (MvPolynomial.C (q i) * MvPolynomial.X i + MvPolynomial.C (1 - q i))
  have h_expand : qPoly = ∑ S : Finset (Fin r),
      MvPolynomial.C ((∏ i ∈ S, q i) * (∏ i ∈ Sᶜ, (1 - q i))) *
        ∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin r) ℝ) := by
    dsimp [qPoly]; rw [Finset.prod_add, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.prod_mul_distrib, ← Finset.compl_eq_univ_sdiff, ← map_prod MvPolynomial.C,
      ← map_prod MvPolynomial.C, map_mul, mul_assoc,
      mul_comm (∏ i ∈ S, MvPolynomial.X i), ← mul_assoc]
  let φ : MvPolynomial (Fin r) ℝ →+* MvPolynomial (Fin r) ℝ :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i ↦ MvPolynomial.C (q i)⁻¹ * MvPolynomial.X i + MvPolynomial.C (1 - (q i)⁻¹))
  have h_lhs : φ qPoly = ∏ i : Fin r, (MvPolynomial.X i : MvPolynomial (Fin r) ℝ) := by
    dsimp [qPoly]; rw [map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [φ, map_add, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
    have hq_cancel : q i * (1 - (q i)⁻¹) + (1 - q i) = 0 := by
      rw [mul_sub, mul_one, mul_inv_cancel₀ (hq i)]; ring
    rw [mul_add, ← mul_assoc, ← map_mul MvPolynomial.C, mul_inv_cancel₀ (hq i), map_one,
      one_mul, add_assoc, ← map_mul MvPolynomial.C, ← map_add MvPolynomial.C, hq_cancel,
      map_zero, add_zero]
  have h_rhs : φ qPoly = ∑ K' : Finset (Fin r),
      MvPolynomial.C (muCoeff r q K') *
        ∏ i ∈ K', (MvPolynomial.X i : MvPolynomial (Fin r) ℝ) := by
    rw [h_expand, map_sum]
    have h_term : ∀ S : Finset (Fin r),
        φ (MvPolynomial.C ((∏ i ∈ S, q i) * (∏ i ∈ Sᶜ, (1 - q i))) *
            ∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin r) ℝ)) =
          ∑ K' : Finset (Fin r), if K' ⊆ S then
            MvPolynomial.C ((∏ i ∈ S, q i) * (∏ i ∈ Sᶜ, (1 - q i)) *
              (∏ i ∈ K', (q i)⁻¹) * (∏ i ∈ S \ K', (1 - (q i)⁻¹))) *
              ∏ i ∈ K', (MvPolynomial.X i : MvPolynomial (Fin r) ℝ) else 0 := by
      intro S
      rw [map_mul, MvPolynomial.eval₂Hom_C, map_prod]
      simp only [φ, MvPolynomial.eval₂Hom_X']
      rw [Finset.prod_add, Finset.mul_sum, ← Finset.sum_filter (p := fun K' ↦ K' ⊆ S),
        filter_subset_eq_powerset]
      refine Finset.sum_congr rfl fun K' _ ↦ ?_
      rw [Finset.prod_mul_distrib, ← map_prod MvPolynomial.C, ← map_prod MvPolynomial.C,
        mul_assoc (MvPolynomial.C (∏ i ∈ K', (q i)⁻¹)),
        mul_comm (∏ i ∈ K', MvPolynomial.X i),
        ← mul_assoc (MvPolynomial.C (∏ i ∈ K', (q i)⁻¹)),
        ← mul_assoc, ← map_mul MvPolynomial.C, ← map_mul MvPolynomial.C]
      simp only [mul_assoc]
    simp_rw [h_term]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun K' _ ↦ ?_
    rw [← Finset.sum_filter, muCoeff_def, map_sum, Finset.sum_mul]
  have h_coeff :=
    congrArg (fun p ↦ AddMonoidAlgebra.coeff p (squarefreeMonom K)) (h_lhs.symm.trans h_rhs)
  have h_lhs_coeff :
      (∏ i : Fin r, (MvPolynomial.X i : MvPolynomial (Fin r) ℝ)).coeff (squarefreeMonom K) =
        if K = Finset.univ then 1 else 0 := by
    rw [prod_X_eq_monomial Finset.univ, MvPolynomial.coeff_monomial]
    simp only [squarefreeMonom_injective.eq_iff, eq_comm]
  have h_rhs_coeff :
      (∑ K' : Finset (Fin r), MvPolynomial.C (muCoeff r q K') *
          ∏ i ∈ K', (MvPolynomial.X i : MvPolynomial (Fin r) ℝ)).coeff (squarefreeMonom K) =
        muCoeff r q K := by
    rw [MvPolynomial.coeff_sum]
    have h_summand : ∀ K' : Finset (Fin r),
        (MvPolynomial.C (muCoeff r q K') *
          ∏ i ∈ K', (MvPolynomial.X i : MvPolynomial (Fin r) ℝ)).coeff (squarefreeMonom K) =
          if K' = K then muCoeff r q K' else 0 := fun K' ↦ by
      rw [prod_X_eq_monomial K', MvPolynomial.C_mul_monomial, mul_one,
        MvPolynomial.coeff_monomial]
      simp only [squarefreeMonom_injective.eq_iff]
    simp [h_summand]
  rw [h_lhs_coeff, h_rhs_coeff] at h_coeff; exact h_coeff.symm

/-- Lemma 18 (`lemma:example_mu_identity`): for $1 \ge q_1, \dots, q_r > 0$ and $K \in 2^r$,
`muCoeff r q K = if K = Finset.univ then 1 else 0`. -/
theorem example_mu_identity {r : ℕ} {q : Fin r → ℝ} (hq : ∀ i, 0 < q i ∧ q i ≤ 1)
    (K : Finset (Fin r)) :
    muCoeff r q K = if K = Finset.univ then 1 else 0 :=
  example_mu_identity_of_ne_zero (fun i ↦ (hq i).1.ne') K

/-! ### Block Partitions and Subset Expectations -/

/-- The block $I_s := \{j \in \text{Fin } n \mid \text{block } j = s\}$ associated with a block
assignment `block : Fin n → Fin r`. -/
def blockSet {n r : ℕ} (block : Fin n → Fin r) (s : Fin r) : Finset (Fin n) :=
  Finset.univ.filter (fun j ↦ block j = s)

/-- Definitional equation for `blockSet`. -/
theorem blockSet_def {n r : ℕ} (block : Fin n → Fin r) (s : Fin r) :
    blockSet block s = Finset.univ.filter (fun j ↦ block j = s) := rfl

@[simp]
theorem mem_blockSet_iff {n r : ℕ} (block : Fin n → Fin r) (s : Fin r) (j : Fin n) :
    j ∈ blockSet block s ↔ block j = s := by simp [blockSet_def]

/-- Distinct blocks `blockSet block s` and `blockSet block t` (`s ≠ t`) are disjoint. -/
theorem blockSet_pairwiseDisjoint {n r : ℕ} (block : Fin n → Fin r) :
    Pairwise (Disjoint on blockSet block) := by
  intro s t hst; refine Finset.disjoint_left.mpr fun j hs ht ↦ ?_
  rw [mem_blockSet_iff] at hs ht; exact hst (hs.symm.trans ht)

/-- The blocks `blockSet block s` cover `Finset.univ : Finset (Fin n)`. -/
theorem biUnion_blockSet {n r : ℕ} (block : Fin n → Fin r) :
    Finset.univ.biUnion (blockSet block) = Finset.univ := by ext j; simp

/-- The block-index embedding $\iota : 2^r \to 2^n$ characterized by $j \in \iota(S) \iff
\text{block } j \in S$. -/
def embedPartition {n r : ℕ} (block : Fin n → Fin r) (S : Finset (Fin r)) : Finset (Fin n) :=
  Finset.univ.filter (fun j ↦ block j ∈ S)

/-- Definitional equation for `embedPartition`. -/
theorem embedPartition_def {n r : ℕ} (block : Fin n → Fin r) (S : Finset (Fin r)) :
    embedPartition block S = Finset.univ.filter (fun j ↦ block j ∈ S) := rfl

@[simp]
theorem mem_embedPartition_iff {n r : ℕ} (block : Fin n → Fin r) (S : Finset (Fin r))
    (j : Fin n) : j ∈ embedPartition block S ↔ block j ∈ S := by simp [embedPartition_def]

@[simp]
theorem embedPartition_univ {n r : ℕ} (block : Fin n → Fin r) :
    embedPartition block Finset.univ = Finset.univ := by ext j; simp

@[simp]
theorem embedPartition_empty {n r : ℕ} (block : Fin n → Fin r) :
    embedPartition block ∅ = ∅ := by ext j; simp

@[simp]
theorem embedPartition_inter {n r : ℕ} (block : Fin n → Fin r) (S T : Finset (Fin r)) :
    embedPartition block (S ∩ T) = embedPartition block S ∩ embedPartition block T := by
  ext j; simp

@[simp]
theorem embedPartition_singleton {n r : ℕ} (block : Fin n → Fin r) (s : Fin r) :
    embedPartition block {s} = blockSet block s := by ext j; simp

/-- `embedPartition block S` equals the union of the blocks `blockSet block s` for `s ∈ S`. -/
theorem embedPartition_biUnion_blockSet {n r : ℕ} (block : Fin n → Fin r) (S : Finset (Fin r)) :
    embedPartition block S = S.biUnion (blockSet block) := by ext j; simp

@[simp]
theorem embedPartition_id {n : ℕ} (S : Finset (Fin n)) : embedPartition id S = S := by ext j; simp

/-- Recover the unique block index `s : Fin r` containing `j : Fin n` from a covering
`Finset.univ.biUnion I = Finset.univ`. -/
noncomputable def blockOfPartition {n r : ℕ} (I : Fin r → Finset (Fin n))
    (hI_cover : Finset.univ.biUnion I = Finset.univ) (j : Fin n) : Fin r :=
  (Finset.mem_biUnion.mp (hI_cover ▸ Finset.mem_univ j)).choose

/-- Each index `j : Fin n` belongs to the block `I (blockOfPartition I hI_cover j)`. -/
theorem mem_partition_blockOfPartition {n r : ℕ} (I : Fin r → Finset (Fin n))
    (hI_cover : Finset.univ.biUnion I = Finset.univ) (j : Fin n) :
    j ∈ I (blockOfPartition I hI_cover j) :=
  (Finset.mem_biUnion.mp (hI_cover ▸ Finset.mem_univ j)).choose_spec.2

/-- Membership in `I s` is equivalent to `blockOfPartition I hI_cover j = s`. -/
theorem mem_partition_iff_blockOfPartition {n r : ℕ} {I : Fin r → Finset (Fin n)}
    (hI_disj : Pairwise (Disjoint on I)) (hI_cover : Finset.univ.biUnion I = Finset.univ)
    (s : Fin r) (j : Fin n) :
    j ∈ I s ↔ blockOfPartition I hI_cover j = s := by
  constructor
  · intro hjs; by_contra hne
    exact (Finset.disjoint_left.mp (hI_disj hne))
      (mem_partition_blockOfPartition I hI_cover j) hjs
  · intro heq; rw [← heq]; exact mem_partition_blockOfPartition I hI_cover j

/-- `blockSet` of `blockOfPartition` recovers the original partition block `I s`. -/
theorem blockSet_blockOfPartition {n r : ℕ} {I : Fin r → Finset (Fin n)}
    (hI_disj : Pairwise (Disjoint on I)) (hI_cover : Finset.univ.biUnion I = Finset.univ)
    (s : Fin r) : blockSet (blockOfPartition I hI_cover) s = I s := by
  ext j; rw [mem_blockSet_iff, ← mem_partition_iff_blockOfPartition hI_disj hI_cover]

/-- `embedPartition` of `blockOfPartition` coincides with the block union `S.biUnion I`. -/
theorem embedPartition_blockOfPartition {n r : ℕ} {I : Fin r → Finset (Fin n)}
    (hI_disj : Pairwise (Disjoint on I)) (hI_cover : Finset.univ.biUnion I = Finset.univ)
    (S : Finset (Fin r)) : embedPartition (blockOfPartition I hI_cover) S = S.biUnion I := by
  ext j; simp only [mem_embedPartition_iff, Finset.mem_biUnion]; constructor
  · intro h; exact ⟨blockOfPartition I hI_cover j, h, mem_partition_blockOfPartition I hI_cover j⟩
  · rintro ⟨s, hs, hjs⟩
    rwa [← (mem_partition_iff_blockOfPartition hI_disj hI_cover s j).mp hjs] at hs

private theorem hadamard_filter_eq_on_blockEvent {n r : ℕ} {Ω : Type*} (block : Fin n → Fin r)
    (B : Fin r → Ω → ℝ) {f : Ω → Fin n → ℝ} (hf_block : ∀ ω j, f ω j = B (block j) ω)
    (w : Fin n → ℝ) (S K : Finset (Fin r)) (hKS : K ⊆ S) {ω : Ω}
    (hω : ∀ s ∈ S, B s ω = if s ∈ K then 1 else 0) :
    vecHadamard (vecHadamard w (indicatorVec (embedPartition block S))) (f ω) =
      vecHadamard w (indicatorVec (embedPartition block K)) := by
  ext j; simp only [vecHadamard_apply, indicatorVec_apply, mem_embedPartition_iff, hf_block]
  by_cases hjS : block j ∈ S
  · have hB := hω (block j) hjS; by_cases hjK : block j ∈ K <;> simp [hjS, hjK, hB]
  · have hjK : block j ∉ K := fun h ↦ hjS (hKS h); simp [hjS, hjK]

/-- Lemma 19 (`lemma:example_expectation_subset`): for mutually independent $\{0, 1\}$-valued
block variables `B : Fin r → Ω → ℝ` with success probabilities `q s = P {B s = 1}` and filter
`f ω j = B (block j) ω`, the expectation of $\Psi(x, (w \odot \mathbf{1}_{\iota(S)}) \odot f)$
expands over all subsets `K ∈ S.powerset`. -/
theorem example_expectation_subset
    {d n r : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {block : Fin n → Fin r} {B : Fin r → Ω → ℝ} {q : Fin r → ℝ}
    (hB_indep : iIndepFun B P) (hB_meas : ∀ s, Measurable (B s))
    (hB_val : ∀ s ω, B s ω = 0 ∨ B s ω = 1)
    (hB_prob : ∀ s, P.real {ω | B s ω = 1} = q s)
    {f : Ω → (Fin n → ℝ)} (hf_block : ∀ ω j, f ω j = B (block j) ω)
    (Ψ : EuclideanSpace ℝ (Fin d) → (Fin n → ℝ) → ℝ)
    (w : Fin n → ℝ) (S : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, Ψ x (vecHadamard (vecHadamard w (indicatorVec (embedPartition block S))) (f ω)) ∂P =
      ∑ K ∈ S.powerset, (∏ i ∈ K, q i) * (∏ i ∈ S \ K, (1 - q i)) *
        Ψ x (vecHadamard w (indicatorVec (embedPartition block K))) := by
  classical
  let valK : Finset (Fin r) → ℝ := fun K ↦
    Ψ x (vecHadamard w (indicatorVec (embedPartition block K)))
  let E : Finset (Fin r) → Set Ω := fun K ↦
    ⋂ s ∈ S, B s ⁻¹' (if s ∈ K then ({1} : Set ℝ) else {0})
  have hE_meas : ∀ K, MeasurableSet (E K) := fun K ↦ Finset.measurableSet_biInter S fun s _ ↦
    (hB_meas s) (by split_ifs <;> exact measurableSet_singleton _)
  have h_pointwise : ∀ ω,
      Ψ x (vecHadamard (vecHadamard w (indicatorVec (embedPartition block S))) (f ω)) =
        ∑ K ∈ S.powerset, (E K).indicator (fun _ ↦ valK K) ω := by
    intro ω
    let K₀ : Finset (Fin r) := S.filter (fun s ↦ B s ω = 1)
    have hK₀_mem : K₀ ∈ S.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ S)
    have hω_K₀ : ω ∈ E K₀ := by
      simp only [E, Set.mem_iInter, Set.mem_preimage]; intro s hs
      by_cases hs1 : B s ω = 1
      · simp [K₀, hs, hs1]
      · simp [K₀, (hB_val s ω).resolve_right hs1]
    have h_eq_val :
        Ψ x (vecHadamard (vecHadamard w (indicatorVec (embedPartition block S))) (f ω)) =
          valK K₀ := congrArg (Ψ x) <|
      hadamard_filter_eq_on_blockEvent block B hf_block w S K₀ (Finset.mem_powerset.mp hK₀_mem)
        fun s hs ↦ by
          have hsE := (Set.mem_iInter₂.mp hω_K₀) s hs; split_ifs at hsE ⊢ <;> simpa using hsE
    have h_ind_eq : ∀ K ∈ S.powerset,
        (E K).indicator (fun _ ↦ valK K) ω = if K = K₀ then valK K else 0 := by
      intro K hKS
      by_cases hK_eq : K = K₀
      · subst hK_eq; simp [hω_K₀]
      · have hω_not : ω ∉ E K := fun hωK ↦ hK_eq <| Finset.ext fun s ↦ by
          by_cases hsS : s ∈ S
          · have hsE := (Set.mem_iInter₂.mp hωK) s hsS
            by_cases hsK : s ∈ K
            · simp [hsK, K₀, hsS, (by simpa [hsK] using hsE : B s ω = 1)]
            · simp [hsK, K₀, show B s ω ≠ 1 by simp [show B s ω = 0 by simpa [hsK] using hsE]]
          · simp [show s ∉ K from fun h ↦ hsS (Finset.mem_powerset.mp hKS h),
              show s ∉ K₀ from fun h ↦ hsS (Finset.filter_subset _ S h)]
        simp [hK_eq, hω_not]
    rw [h_eq_val, Finset.sum_congr rfl h_ind_eq, Finset.sum_ite_eq']; simp [hK₀_mem]
  have h_int_eq :
      ∫ ω, Ψ x (vecHadamard (vecHadamard w (indicatorVec (embedPartition block S))) (f ω)) ∂P =
        ∑ K ∈ S.powerset, P.real (E K) * valK K := by
    simp_rw [h_pointwise]; rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun K _ ↦ by
        rw [integral_indicator_const (valK K) (hE_meas K), smul_eq_mul]
    · exact fun K _ ↦ (integrableOn_const (hs := measure_ne_top P (E K))).integrable_indicator
        (hE_meas K)
  have h_prob_E : ∀ K ∈ S.powerset,
      P.real (E K) = (∏ i ∈ K, q i) * (∏ i ∈ S \ K, (1 - q i)) := by
    intro K hKS
    have hP_E : P (E K) = ∏ s ∈ S, P (B s ⁻¹' (if s ∈ K then ({1} : Set ℝ) else {0})) :=
      hB_indep.measure_inter_preimage_eq_mul S
        (sets := fun s ↦ if s ∈ K then ({1} : Set ℝ) else {0})
        fun s _ ↦ by split_ifs <;> exact measurableSet_singleton _
    have h_factor : ∀ s ∈ S,
        P.real (B s ⁻¹' (if s ∈ K then ({1} : Set ℝ) else {0})) =
          if s ∈ K then q s else 1 - q s := fun s _ ↦ by
      by_cases hsK : s ∈ K
      · simp [hsK, ← hB_prob s, Set.preimage]
      · simp only [hsK, ↓reduceIte]
        have h_pre : B s ⁻¹' ({0} : Set ℝ) = ({ω | B s ω = 1})ᶜ := by
          ext ω; rcases hB_val s ω with h | h <;> simp [h]
        have hm1 : MeasurableSet {ω | B s ω = 1} := (hB_meas s) (measurableSet_singleton 1)
        rw [h_pre, probReal_compl_eq_one_sub hm1, hB_prob s]
    have hSK : S.filter (· ∈ K) = K := by
      ext s; simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun h ↦ Finset.mem_powerset.mp hKS h
    have hSnK : S.filter (· ∉ K) = S \ K := by ext s; simp [Finset.mem_sdiff]
    rw [measureReal_def, hP_E, ENNReal.toReal_prod]
    simp only [← measureReal_def]; rw [Finset.prod_congr rfl h_factor, Finset.prod_ite, hSK, hSnK]
  rw [h_int_eq]; exact Finset.sum_congr rfl fun K hKS ↦ by rw [h_prob_E K hKS]

/-- `Finset.univ.filter (· ⊆ S)` variant of `example_expectation_subset`. -/
theorem example_expectation_subset_filter
    {d n r : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {block : Fin n → Fin r} {B : Fin r → Ω → ℝ} {q : Fin r → ℝ}
    (hB_indep : iIndepFun B P) (hB_meas : ∀ s, Measurable (B s))
    (hB_val : ∀ s ω, B s ω = 0 ∨ B s ω = 1)
    (hB_prob : ∀ s, P.real {ω | B s ω = 1} = q s)
    {f : Ω → (Fin n → ℝ)} (hf_block : ∀ ω j, f ω j = B (block j) ω)
    (Ψ : EuclideanSpace ℝ (Fin d) → (Fin n → ℝ) → ℝ)
    (w : Fin n → ℝ) (S : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, Ψ x (vecHadamard (vecHadamard w (indicatorVec (embedPartition block S))) (f ω)) ∂P =
      ∑ K ∈ Finset.univ.filter (fun K : Finset (Fin r) ↦ K ⊆ S),
        (∏ i ∈ K, q i) * (∏ i ∈ S \ K, (1 - q i)) *
          Ψ x (vecHadamard w (indicatorVec (embedPartition block K))) := by
  rw [filter_subset_eq_powerset]
  exact example_expectation_subset hB_indep hB_meas hB_val hB_prob hf_block Ψ w S x

/-- Arbitrary pairwise-disjoint covering `I : Fin r → Finset (Fin n)` variant of
`example_expectation_subset`. -/
theorem example_expectation_subset_partition
    {d n r : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {I : Fin r → Finset (Fin n)} (hI_disj : Pairwise (Disjoint on I))
    (hI_cover : Finset.univ.biUnion I = Finset.univ)
    {B : Fin r → Ω → ℝ} {q : Fin r → ℝ}
    (hB_indep : iIndepFun B P) (hB_meas : ∀ s, Measurable (B s))
    (hB_val : ∀ s ω, B s ω = 0 ∨ B s ω = 1)
    (hB_prob : ∀ s, P.real {ω | B s ω = 1} = q s)
    {f : Ω → (Fin n → ℝ)} (hf_block : ∀ ω s j, j ∈ I s → f ω j = B s ω)
    (Ψ : EuclideanSpace ℝ (Fin d) → (Fin n → ℝ) → ℝ)
    (w : Fin n → ℝ) (S : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, Ψ x (vecHadamard (vecHadamard w (indicatorVec (S.biUnion I))) (f ω)) ∂P =
      ∑ K ∈ S.powerset, (∏ i ∈ K, q i) * (∏ i ∈ S \ K, (1 - q i)) *
        Ψ x (vecHadamard w (indicatorVec (K.biUnion I))) := by
  let block := blockOfPartition I hI_cover
  have hf_block' : ∀ ω j, f ω j = B (block j) ω := fun ω j ↦
    hf_block ω (block j) j (mem_partition_blockOfPartition I hI_cover j)
  simp_rw [← embedPartition_blockOfPartition hI_disj hI_cover]
  exact example_expectation_subset hB_indep hB_meas hB_val hB_prob hf_block' Ψ w S x

/-! ### Explicit Coefficients Under Independence Conditions -/

/-- Proposition 8 (`prop:Coefficients_aU_under_independence_conditions`): when filter variables
are partitioned into mutually independent $\{0, 1\}$-valued blocks `B s` with on-probability
`1 - p s > 0` (`p s < 1`), the deterministic network `Ψ x w` equals the explicit linear
combination of filtered expectations over all block subsets `V : Finset (Fin r)`. -/
theorem coefficients_aU_under_independence_conditions
    {d n r : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {block : Fin n → Fin r} {B : Fin r → Ω → ℝ} {p : Fin r → ℝ}
    (hB_indep : iIndepFun B P) (hB_meas : ∀ s, Measurable (B s))
    (hB_val : ∀ s ω, B s ω = 0 ∨ B s ω = 1)
    {f : Ω → (Fin n → ℝ)} (hf_block : ∀ ω j, f ω j = B (block j) ω)
    (hp_prob : ∀ s, P.real {ω | B s ω = 1} = 1 - p s)
    (hp_lt : ∀ s, p s < 1)
    (Ψ : EuclideanSpace ℝ (Fin d) → (Fin n → ℝ) → ℝ)
    (w : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ V : Finset (Fin r),
      (∏ i ∈ V, (1 - p i)⁻¹) * (∏ i ∈ Vᶜ, (-(p i / (1 - p i)))) *
        ∫ ω, Ψ x (vecHadamard (vecHadamard w (indicatorVec (embedPartition block V)))
          (f ω)) ∂P =
      Ψ x w := by
  classical
  let q : Fin r → ℝ := fun s ↦ 1 - p s
  have hq_ne : ∀ s, q s ≠ 0 := fun s ↦ (sub_pos.mpr (hp_lt s)).ne'
  have hq_inv_sub : ∀ s, 1 - (q s)⁻¹ = -(p s / (1 - p s)) := fun s ↦ by
    have hs : 1 - p s ≠ 0 := hq_ne s; dsimp [q]; field_simp; ring
  have h_exp : ∀ V : Finset (Fin r),
      ∫ ω, Ψ x (vecHadamard (vecHadamard w (indicatorVec (embedPartition block V))) (f ω)) ∂P =
        ∑ K ∈ V.powerset, (∏ i ∈ K, q i) * (∏ i ∈ V \ K, (1 - q i)) *
          Ψ x (vecHadamard w (indicatorVec (embedPartition block K))) :=
    fun V ↦ example_expectation_subset hB_indep hB_meas hB_val hp_prob hf_block Ψ w V x
  simp_rw [h_exp]
  have h_inner : ∀ V : Finset (Fin r),
      (∏ i ∈ V, (1 - p i)⁻¹) * (∏ i ∈ Vᶜ, (-(p i / (1 - p i)))) *
        ∑ K ∈ V.powerset, (∏ i ∈ K, q i) * (∏ i ∈ V \ K, (1 - q i)) *
          Ψ x (vecHadamard w (indicatorVec (embedPartition block K))) =
      ∑ K : Finset (Fin r), if K ⊆ V then
        Ψ x (vecHadamard w (indicatorVec (embedPartition block K))) *
          ((∏ i ∈ V, (q i)⁻¹) * (∏ i ∈ Vᶜ, (1 - (q i)⁻¹)) *
            (∏ i ∈ K, ((q i)⁻¹)⁻¹) * (∏ i ∈ V \ K, (1 - ((q i)⁻¹)⁻¹))) else 0 := by
    intro V
    rw [Finset.mul_sum, ← Finset.sum_filter (p := fun K ↦ K ⊆ V), filter_subset_eq_powerset]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    simp_rw [← hq_inv_sub, inv_inv]; dsimp [q]; ring
  simp_rw [h_inner]; rw [Finset.sum_comm]
  have h_swap : ∀ K : Finset (Fin r),
      (∑ V : Finset (Fin r), if K ⊆ V then
        Ψ x (vecHadamard w (indicatorVec (embedPartition block K))) *
          ((∏ i ∈ V, (q i)⁻¹) * (∏ i ∈ Vᶜ, (1 - (q i)⁻¹)) *
            (∏ i ∈ K, ((q i)⁻¹)⁻¹) * (∏ i ∈ V \ K, (1 - ((q i)⁻¹)⁻¹))) else 0) =
      Ψ x (vecHadamard w (indicatorVec (embedPartition block K))) *
        muCoeff r (fun i ↦ (q i)⁻¹) K := fun K ↦ by
    rw [← Finset.sum_filter, muCoeff_def, Finset.mul_sum]
  simp_rw [h_swap]
  have h_mu : ∀ K : Finset (Fin r),
      muCoeff r (fun i ↦ (q i)⁻¹) K = if K = Finset.univ then 1 else 0 :=
    fun K ↦ example_mu_identity_of_ne_zero (fun i ↦ inv_ne_zero (hq_ne i)) K
  simp_rw [h_mu, mul_ite, mul_one, mul_zero]; rw [Finset.sum_ite_eq']; simp

/-- General pairwise-disjoint covering `I : Fin r → Finset (Fin n)` version of
`coefficients_aU_under_independence_conditions`. -/
theorem coefficients_aU_partition
    {d n r : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {I : Fin r → Finset (Fin n)} (hI_disj : Pairwise (Disjoint on I))
    (hI_cover : Finset.univ.biUnion I = Finset.univ)
    {B : Fin r → Ω → ℝ} {p : Fin r → ℝ}
    (hB_indep : iIndepFun B P) (hB_meas : ∀ s, Measurable (B s))
    (hB_val : ∀ s ω, B s ω = 0 ∨ B s ω = 1)
    {f : Ω → (Fin n → ℝ)} (hf_block : ∀ ω s j, j ∈ I s → f ω j = B s ω)
    (hp_prob : ∀ s, P.real {ω | B s ω = 1} = 1 - p s) (hp_lt : ∀ s, p s < 1)
    (Ψ : EuclideanSpace ℝ (Fin d) → (Fin n → ℝ) → ℝ)
    (w : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ V : Finset (Fin r),
      (∏ i ∈ V, (1 - p i)⁻¹) * (∏ i ∈ Vᶜ, (-(p i / (1 - p i)))) *
        ∫ ω, Ψ x (vecHadamard (vecHadamard w (indicatorVec (V.biUnion I))) (f ω)) ∂P =
      Ψ x w := by
  let block := blockOfPartition I hI_cover
  have hf_block' : ∀ ω j, f ω j = B (block j) ω := fun ω j ↦
    hf_block ω (block j) j (mem_partition_blockOfPartition I hI_cover j)
  simp_rw [← embedPartition_blockOfPartition hI_disj hI_cover]
  exact coefficients_aU_under_independence_conditions hB_indep hB_meas hB_val hf_block' hp_prob
    hp_lt Ψ w x

/-- Dropconnect specialization (`r = n`, `block = id`) of
`coefficients_aU_under_independence_conditions`: when each coordinate filter variable `f · i`
is mutually independent with on-probability `1 - p i > 0`, the explicit formula holds over all
`V : Finset (Fin n)`. -/
theorem coefficients_aU_dropconnect
    {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → (Fin n → ℝ)} {p : Fin n → ℝ}
    (hf_indep : iIndepFun (fun i ω ↦ f ω i) P)
    (hf_meas : ∀ i, Measurable (fun ω ↦ f ω i))
    (hf_val : ∀ ω i, f ω i = 0 ∨ f ω i = 1)
    (hp_prob : ∀ i, P.real {ω | f ω i = 1} = 1 - p i) (hp_lt : ∀ i, p i < 1)
    (Ψ : EuclideanSpace ℝ (Fin d) → (Fin n → ℝ) → ℝ)
    (w : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ V : Finset (Fin n),
      (∏ i ∈ V, (1 - p i)⁻¹) * (∏ i ∈ Vᶜ, (-(p i / (1 - p i)))) *
        ∫ ω, Ψ x (vecHadamard (vecHadamard w (indicatorVec V)) (f ω)) ∂P =
      Ψ x w := by
  simpa only [embedPartition_id, id_eq] using
    coefficients_aU_under_independence_conditions (block := id) (B := fun i ω ↦ f ω i)
      hf_indep hf_meas (fun i ω ↦ hf_val ω i) (fun _ _ ↦ rfl) hp_prob hp_lt Ψ w x

/-- `DropoutNet` pointwise specialization of `coefficients_aU_under_independence_conditions`. -/
theorem coefficients_aU_dropoutNet
    {d r : ℕ} {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)} (net : DropoutNet d F)
    {block : Fin net.n → Fin r} {B : Fin r → net.Ω → ℝ} {p : Fin r → ℝ}
    (hB_indep : iIndepFun B net.P) (hB_meas : ∀ s, Measurable (B s))
    (hB_val : ∀ s ω, B s ω = 0 ∨ B s ω = 1)
    (hf_block : ∀ ω j, net.f ω j = B (block j) ω)
    (hp_prob : ∀ s, net.P.real {ω | B s ω = 1} = 1 - p s) (hp_lt : ∀ s, p s < 1)
    (w : Fin net.n → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ V : Finset (Fin r),
      (∏ i ∈ V, (1 - p i)⁻¹) * (∏ i ∈ Vᶜ, (-(p i / (1 - p i)))) *
        ∫ ω, (net.evalRandom (vecHadamard w (indicatorVec (embedPartition block V))) ω).1 x
          ∂net.P =
      (net.toFunF w).1 x := by
  simpa only [DropoutNet.evalRandom_apply, DropoutNet.toFunF_apply] using
    coefficients_aU_under_independence_conditions hB_indep hB_meas hB_val hf_block hp_prob
      hp_lt net.Ψ w x

end Papers.arxiv_2012_10351
