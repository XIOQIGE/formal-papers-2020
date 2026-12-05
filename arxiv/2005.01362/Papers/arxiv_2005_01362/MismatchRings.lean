module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. van Waaij, B. J. K. Kleijn, "Uncertainty
   quantification in the stochastic block model with an unknown number of classes",
   arXiv:2005.01362 (arXiv:2005.01362v1), https://arxiv.org/abs/2005.01362. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2005_01362.CredibleTesting
public import Papers.arxiv_2005_01362.PartitionDistances

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.MeasureTheory.Measure.Real

/-!
# Mismatch Rings, Hamming Balls and Rings, and Enlarged Credible Sets

This module formalizes the partition mismatch rings, exterior sets, mismatch and Hamming balls,
Hamming rings, combinatorial and exponential ring-cardinality bounds, and frequentist coverage of
$k$-enlarged credible sets from Sections 4, 5.1, and Appendix B.2 of van Waaij and Kleijn
(`arXiv:2005.01362v1`) under standard Lean axioms:

1. **Mismatch rings and cardinality bounds**: `mismatchBallRing` ($V_{n,\ell,k}(P_0)$), pairwise
   disjointness `disjoint_mismatchBallRing`, binomial upper bound
   `card_mismatchBallRing_le_choose` (and level-uniform corollary
   `card_mismatchBallRing_le_choose_of_le_minClassSize`), and exponential upper bound
   `card_mismatchBallRing_le_pow` (and `card_mismatchBallRing_le_pow_of_le_minClassSize`).
2. **Mismatch exterior sets and partition balls**: `mismatchExterior` ($W_{n,\ell,k_0}(P_0)$),
   ring decomposition `mismatchExterior_eq_biUnion`, `mismatchExterior_one_eq_erase`,
   `mismatchBall` ($\bar{B}_{n,k}$) and `hammingBall` ($B_{n,k}$), ball inclusions
   `mismatchBall_subset_hammingBall` and `mismatchBall_subset_hammingBall_thetaTotal`, and
   complement identity `mismatchExterior_eq_sdiff_mismatchBall`.
3. **Hamming rings and cardinality bounds**: `hammingRing`, `disjoint_hammingRing`, complement
   decomposition `thetaAtLevel_sdiff_hammingBall_eq_biUnion`, and ring-size bounds
   `card_hammingRing_le_choose_mul_pow` and `card_hammingRing_le_pow`.
4. **Enlarged credible sets and frequentist coverage**: `enlargeSet` ($C_n$), frequentist coverage
   lower bound `prob_mem_enlargeSet_ge_of_ball_contraction` on `posteriorMass`, and its bridge
   `isConfidenceRegion_enlargeSet_of_ball_contraction` to `ProbabilityTheory.IsConfidenceRegion`.

## Main declarations

- `Papers.arxiv_2005_01362.mismatchBallRing`,
  `Papers.arxiv_2005_01362.disjoint_mismatchBallRing`,
  `Papers.arxiv_2005_01362.card_mismatchBallRing_le_choose`,
  `Papers.arxiv_2005_01362.card_mismatchBallRing_le_choose_of_le_minClassSize`,
  `Papers.arxiv_2005_01362.card_mismatchBallRing_le_pow`,
  `Papers.arxiv_2005_01362.card_mismatchBallRing_le_pow_of_le_minClassSize`.
- `Papers.arxiv_2005_01362.mismatchExterior`,
  `Papers.arxiv_2005_01362.mismatchExterior_eq_biUnion`,
  `Papers.arxiv_2005_01362.mismatchExterior_one_eq_erase`,
  `Papers.arxiv_2005_01362.mismatchBall`,
  `Papers.arxiv_2005_01362.hammingBall`,
  `Papers.arxiv_2005_01362.mismatchBall_subset_hammingBall`,
  `Papers.arxiv_2005_01362.mismatchBall_subset_hammingBall_thetaTotal`,
  `Papers.arxiv_2005_01362.mismatchExterior_eq_sdiff_mismatchBall`.
- `Papers.arxiv_2005_01362.hammingRing`,
  `Papers.arxiv_2005_01362.thetaAtLevel_sdiff_hammingBall_eq_biUnion`,
  `Papers.arxiv_2005_01362.card_hammingRing_le_choose_mul_pow`,
  `Papers.arxiv_2005_01362.card_hammingRing_le_pow`.
- `Papers.arxiv_2005_01362.enlargeSet`,
  `Papers.arxiv_2005_01362.prob_mem_enlargeSet_ge_of_ball_contraction`,
  `Papers.arxiv_2005_01362.isConfidenceRegion_enlargeSet_of_ball_contraction`.

## Source correspondence

- `hierarchicalprior.tex`: Section 4 (lines 884–913), Equations (19)–(20), Section 5.1
  (Lemma 5.5), and Appendix B.2 (Lemma B.6, Equation (27)).
-/

public section

namespace Papers.arxiv_2005_01362

open Finset MeasureTheory ProbabilityTheory Set

/-! ### 1. Combinatorial binomial helpers and aligned optimal labelings -/

private lemma choose_mul_choose_le_add_choose {a b c d : ℕ} :
    a.choose b * c.choose d ≤ (a + c).choose (b + d) := by
  rw [Nat.add_choose_eq]
  exact Finset.single_le_sum (f := fun ij : ℕ × ℕ ↦ a.choose ij.1 * c.choose ij.2)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_antidiagonal.mpr (by rfl : (b, d).1 + (b, d).2 = b + d))

private lemma prod_choose_le_sum_choose {ι : Type*} (s : Finset ι) (a : ι → ℕ) (k : ℕ) :
    ∏ i ∈ s, (a i).choose k ≤ (∑ i ∈ s, a i).choose (s.card * k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, Finset.card_insert_of_notMem hx,
      Nat.add_mul, one_mul, add_comm (s.card * k) k]
    exact (Nat.mul_le_mul_left ((a x).choose k) ih).trans
      (by simpa only [add_comm (s.card * k) k] using choose_mul_choose_le_add_choose)

private lemma choose_le_exp_mul_div_pow (N : ℕ) {K : ℕ} (hK : 1 ≤ K) :
    (N.choose K : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (K : ℝ)) ^ K := by
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  have hfac_pos : (0 : ℝ) < K.factorial := by exact_mod_cast Nat.factorial_pos K
  have hK_pow_fac : (K : ℝ) ^ K / (K.factorial : ℝ) ≤ Real.exp K :=
    Real.pow_div_factorial_le_exp (K : ℝ) (by positivity) K
  have hchoose_desc : (N.choose K : ℝ) * (K.factorial : ℝ) ≤ (N : ℝ) ^ K := by
    have hnat : N.choose K * K.factorial ≤ N ^ K := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow N K
    exact_mod_cast hnat
  have hdiv : (N.choose K : ℝ) ≤ Real.exp K * (N : ℝ) ^ K / (K : ℝ) ^ K := by
    rw [le_div_iff₀ (pow_pos hK_pos K)]
    calc (N.choose K : ℝ) * (K : ℝ) ^ K
        = ((N.choose K : ℝ) * (K.factorial : ℝ)) *
            ((K : ℝ) ^ K / (K.factorial : ℝ)) := by field_simp [hfac_pos.ne']
      _ ≤ (N : ℝ) ^ K * Real.exp K := by gcongr
      _ = Real.exp K * (N : ℝ) ^ K := mul_comm _ _
  refine hdiv.trans_eq ?_
  rw [div_pow, mul_pow, ← Real.exp_nat_mul, mul_one, mul_div_assoc]

private lemma finpartitionOfLabelVec_cast_eq {n k ℓ : ℕ} (hk : k = ℓ) (v : Fin n → Fin k) :
    finpartitionOfLabelVec (fun i ↦ Fin.cast hk (v i)) = finpartitionOfLabelVec v := by
  subst hk; rfl

private lemma labelMaxMismatch_cast_eq {n k₁ k₂ ℓ₁ ℓ₂ : ℕ} (h₁ : k₁ = ℓ₁) (h₂ : k₂ = ℓ₂)
    (u : Fin n → Fin k₁) (v : Fin n → Fin k₂) :
    labelMaxMismatch (fun i ↦ Fin.cast h₁ (u i)) (fun i ↦ Fin.cast h₂ (v i)) =
      labelMaxMismatch u v := by
  subst h₁ h₂; rfl

private lemma exists_perm_aligned_pair {n ℓ : ℕ}
    {P₀ P : Finpartition (Finset.univ : Finset (Fin n))} {θ₀' : Fin n → Fin ℓ}
    (hθ₀_surj : Function.Surjective θ₀') (hθ₀_part : finpartitionOfLabelVec θ₀' = P₀)
    (hP_card : P.parts.card = ℓ)
    {θ₁' : Fin n → Fin P₀.parts.card} {η₀' : Fin n → Fin P.parts.card}
    (hθ₁ : Function.Surjective θ₁') (hP₀1 : finpartitionOfLabelVec θ₁' = P₀)
    (hη₀ : Function.Surjective η₀') (hP1 : finpartitionOfLabelVec η₀' = P) :
    ∃ (π : Equiv.Perm (Fin ℓ)) (hP₀_card : P₀.parts.card = ℓ),
      (∀ i, θ₀' i = π (Fin.cast hP₀_card (θ₁' i))) ∧
      Function.Surjective (fun i ↦ π (Fin.cast hP_card (η₀' i))) ∧
      finpartitionOfLabelVec (fun i ↦ π (Fin.cast hP_card (η₀' i))) = P := by
  have hP₀_card : P₀.parts.card = ℓ :=
    hθ₀_part ▸ card_parts_finpartitionOfLabelVec_of_surjective hθ₀_surj
  let θ₁'' : Fin n → Fin ℓ := fun i ↦ Fin.cast hP₀_card (θ₁' i)
  have h1'' : Function.Surjective θ₁'' := (Fin.castOrderIso hP₀_card).surjective.comp hθ₁
  have hp1'' : finpartitionOfLabelVec θ₁'' = P₀ :=
    (finpartitionOfLabelVec_cast_eq hP₀_card θ₁').trans hP₀1
  obtain ⟨π, hπ⟩ := labelSetoid_iff.mp
    ((finpartitionOfLabelVec_eq_iff_labelSetoid hθ₀_surj h1'').mp (hθ₀_part.trans hp1''.symm))
  exact ⟨π, hP₀_card, hπ, π.surjective.comp ((Fin.castOrderIso hP_card).surjective.comp hη₀),
    (finpartitionOfLabelVec_eq_of_labelSetoid (labelSetoid_iff.mpr ⟨π, fun _ ↦ rfl⟩)).trans
      ((finpartitionOfLabelVec_cast_eq hP_card η₀').trans hP1)⟩

private lemma exists_aligned_labeling_partMaxMismatch {n ℓ : ℕ}
    {P₀ P : Finpartition (Finset.univ : Finset (Fin n))} {θ₀' : Fin n → Fin ℓ}
    (hθ₀_surj : Function.Surjective θ₀') (hθ₀_part : finpartitionOfLabelVec θ₀' = P₀)
    (hP_card : P.parts.card = ℓ) :
    ∃ η' : Fin n → Fin ℓ, Function.Surjective η' ∧ finpartitionOfLabelVec η' = P ∧
      labelMaxMismatch θ₀' η' = partMaxMismatch P₀ P := by
  obtain ⟨θ₁', η₀', hθ₁, hP₀1, hη₀, hP1, heq⟩ := exists_labelings_partMaxMismatch_eq P₀ P
  obtain ⟨π, hP₀_card, hπ, hη_surj, hη_part⟩ :=
    exists_perm_aligned_pair hθ₀_surj hθ₀_part hP_card hθ₁ hP₀1 hη₀ hP1
  let η' : Fin n → Fin ℓ := fun i ↦ π (Fin.cast hP_card (η₀' i))
  refine ⟨η', hη_surj, hη_part, ?_⟩
  rw [← heq, ← labelMaxMismatch_cast_eq hP₀_card hP_card θ₁' η₀', labelMaxMismatch_def,
    labelMaxMismatch_def]
  refine le_antisymm (Finset.sup_le fun ⟨a, b⟩ hab ↦ ?_) (Finset.sup_le fun ⟨a', b'⟩ hab ↦ ?_)
  · have hab' : (π.symm a : ℕ) ≠ (π.symm b : ℕ) := fun h ↦
      (Finset.mem_filter.mp hab).2 (congrArg Fin.val (π.symm.injective (Fin.ext h)))
    refine (le_of_eq ?_).trans
      (Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ (π.symm a, π.symm b), hab'⟩))
    congr 1; ext i; simp [hπ i, η', π.eq_symm_apply]
  · have hab' : (π a' : ℕ) ≠ (π b' : ℕ) := fun h ↦
      (Finset.mem_filter.mp hab).2 (congrArg Fin.val (π.injective (Fin.ext h)))
    refine (le_of_eq ?_).trans
      (Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ (π a', π b'), hab'⟩))
    congr 1; ext i; simp [hπ i, η', π.apply_eq_iff_eq]

private lemma exists_aligned_labeling_partHammingDist {n ℓ : ℕ}
    {P₀ P : Finpartition (Finset.univ : Finset (Fin n))} {θ₀' : Fin n → Fin ℓ}
    (hθ₀_surj : Function.Surjective θ₀') (hθ₀_part : finpartitionOfLabelVec θ₀' = P₀)
    (hP_card : P.parts.card = ℓ) :
    ∃ η' : Fin n → Fin ℓ, Function.Surjective η' ∧ finpartitionOfLabelVec η' = P ∧
      labelHammingDist θ₀' η' = partHammingDist P₀ P := by
  obtain ⟨θ₁', η₀', hθ₁, hP₀1, hη₀, hP1, heq⟩ := exists_labelings_partHammingDist_eq P₀ P
  obtain ⟨π, hP₀_card, hπ, hη_surj, hη_part⟩ :=
    exists_perm_aligned_pair hθ₀_surj hθ₀_part hP_card hθ₁ hP₀1 hη₀ hP1
  refine ⟨fun i ↦ π (Fin.cast hP_card (η₀' i)), hη_surj, hη_part, ?_⟩
  rw [← heq, labelHammingDist_def, labelHammingDist_def]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hπ i, ne_eq, Fin.val_inj,
    π.apply_eq_iff_eq]
  simp only [Fin.ext_iff, Fin.val_cast]

/-! ### 2. Mismatch rings $V_{n,\ell,k}(P_0)$ and cardinality bounds -/

/-- Ring $V_{n,\ell,k}(P_0) = \{P \in \Theta_{n,\ell} : r_n(P_0, P) = k\}$ of partitions at level
`ℓ` at maximum off-diagonal mismatch distance `k` from `P₀`. -/
noncomputable def mismatchBallRing (n : ℕ) (M : ∀ ℓ, Finset (Fin ℓ → ℕ)) (ℓ : ℕ)
    (P₀ : Finpartition (Finset.univ : Finset (Fin n))) (k : ℕ) :
    Finset (Finpartition (Finset.univ : Finset (Fin n))) := by
  classical
  exact (thetaAtLevel n M ℓ).filter fun P ↦ partMaxMismatch P₀ P = k

/-- Membership characterization for `mismatchBallRing`. -/
@[simp]
theorem mem_mismatchBallRing_iff {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)} {ℓ : ℕ}
    {P₀ P : Finpartition (Finset.univ : Finset (Fin n))} {k : ℕ} :
    P ∈ mismatchBallRing n M ℓ P₀ k ↔ P ∈ thetaAtLevel n M ℓ ∧ partMaxMismatch P₀ P = k := by
  classical simp [mismatchBallRing]

/-- Mismatch rings of distinct radii `k₁ ≠ k₂` around `P₀` are disjoint. -/
theorem disjoint_mismatchBallRing {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)} {ℓ : ℕ}
    {P₀ : Finpartition (Finset.univ : Finset (Fin n))} {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    Disjoint (mismatchBallRing n M ℓ P₀ k₁) (mismatchBallRing n M ℓ P₀ k₂) := by
  rw [Finset.disjoint_left]
  intro P h₁ h₂
  exact hne ((mem_mismatchBallRing_iff.mp h₁).2.symm.trans (mem_mismatchBallRing_iff.mp h₂).2)

/-- Binomial upper bound on $|V_{n,\ell,k}(P_0)|$ (Lemma B.6): for `ℓ ∈ activeLevels n M`,
`P₀ ∈ thetaAtLevel n M ℓ`, and `∀ C ∈ P₀.parts, k ≤ C.card` (equivalently $k \le m_{n,\ell,1}$
for $P_0$'s own class-size vector),
$|V_{n,\ell,k}(P_0)| \le 2^{k\ell(\ell - 1)} \binom{n(\ell - 1)}{\ell(\ell - 1)k}$. -/
theorem card_mismatchBallRing_le_choose {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}
    (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m) {ℓ : ℕ} (hℓ : ℓ ∈ activeLevels n M)
    {P₀ : Finpartition (Finset.univ : Finset (Fin n))} (hP₀ : P₀ ∈ thetaAtLevel n M ℓ)
    {k : ℕ} (hk : ∀ C ∈ P₀.parts, k ≤ C.card) :
    (mismatchBallRing n M ℓ P₀ k).card ≤
      2 ^ (k * ℓ * (ℓ - 1)) * (n * (ℓ - 1)).choose (ℓ * (ℓ - 1) * k) := by
  classical
  have hℓ_pos : 0 < ℓ := (Finset.mem_Icc.mp (mem_activeLevels_iff.mp hℓ).1).1
  by_cases hℓ1 : ℓ ≤ 1
  · have hℓeq : ℓ = 1 := by omega
    subst hℓeq
    have hsub : mismatchBallRing n M 1 P₀ k ⊆ {P₀} := fun P hP ↦
      thetaAtLevel_one_eq_singleton hM hℓ hP₀ ▸ (mem_mismatchBallRing_iff.mp hP).1
    calc (mismatchBallRing n M 1 P₀ k).card ≤ ({P₀} : Finset _).card := Finset.card_le_card hsub
      _ = 2 ^ (k * 1 * (1 - 1)) * (n * (1 - 1)).choose (1 * (1 - 1) * k) := by simp
  · by_cases hk0 : k = 0
    · subst hk0
      have hsub : mismatchBallRing n M ℓ P₀ 0 ⊆ {P₀} := fun P hP ↦
        Finset.mem_singleton.mpr
          (partMaxMismatch_eq_zero_iff.mp (mem_mismatchBallRing_iff.mp hP).2).symm
      calc (mismatchBallRing n M ℓ P₀ 0).card ≤ ({P₀} : Finset _).card := Finset.card_le_card hsub
        _ = 2 ^ (0 * ℓ * (ℓ - 1)) * (n * (ℓ - 1)).choose (ℓ * (ℓ - 1) * 0) := by simp
    · obtain ⟨θ₀', hθ₀_surj, hθ₀_part⟩ :=
        exists_surjective_labelVec_of_finpartition P₀ (card_parts_of_mem_thetaAtLevel hM hP₀)
      let A : Fin ℓ → Finset (Fin n) := fun a ↦ Finset.univ.filter fun i : Fin n ↦ θ₀' i = a
      have hA_card : ∀ a : Fin ℓ, k ≤ (A a).card := fun a ↦
        hk (A a) (by
          rw [← hθ₀_part, parts_finpartitionOfLabelVec]
          exact Finset.mem_image.mpr
            ⟨a, Finset.image_univ_of_surjective hθ₀_surj ▸ Finset.mem_univ a, rfl⟩)
      let Pairs : Finset (Fin ℓ × Fin ℓ) := (Finset.univ : Finset (Fin ℓ)).offDiag
      have hPairs_card : Pairs.card = ℓ * (ℓ - 1) := by
        rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_left_distrib,
          mul_one]
      let FinChoice (a : Fin ℓ) := Σ (T : (A a).powersetCard k), T.1.powerset
      have hChoice_card (a : Fin ℓ) : Fintype.card (FinChoice a) = (A a).card.choose k * 2 ^ k := by
        rw [Fintype.card_sigma]
        calc ∑ T : (A a).powersetCard k, Fintype.card T.1.powerset
            = ∑ _T : (A a).powersetCard k, 2 ^ k := Finset.sum_congr rfl fun T _ ↦ by
              rw [Fintype.card_coe, Finset.card_powerset, (Finset.mem_powersetCard.mp T.2).2]
          _ = (A a).card.choose k * 2 ^ k := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard,
                nsmul_eq_mul, Nat.cast_id]
      have hex_rep : ∀ P ∈ mismatchBallRing n M ℓ P₀ k,
          ∃ η' : Fin n → Fin ℓ, Function.Surjective η' ∧ finpartitionOfLabelVec η' = P ∧
            labelMaxMismatch θ₀' η' = k := fun P hP ↦ by
        obtain ⟨η', hη_s, hη_p, heq⟩ := exists_aligned_labeling_partMaxMismatch hθ₀_surj hθ₀_part
          (card_parts_of_mem_thetaAtLevel hM (mem_mismatchBallRing_iff.mp hP).1)
        exact ⟨η', hη_s, hη_p, heq.trans (mem_mismatchBallRing_iff.mp hP).2⟩
      let pickChoice : ∀ P ∈ mismatchBallRing n M ℓ P₀ k, (ab : Pairs) → FinChoice ab.1.1 :=
        fun P hP ab ↦
          let η := (hex_rep P hP).choose
          let S := (A ab.1.1).filter fun i ↦ η i = ab.1.2
          have hS_sub : S ⊆ A ab.1.1 := Finset.filter_subset _ _
          have hS_card : S.card ≤ k := by
            have hη_max : labelMaxMismatch θ₀' η = k := (hex_rep P hP).choose_spec.2.2
            rw [← hη_max, labelMaxMismatch_def]
            have hmem : ab.1 ∈ (Finset.univ : Finset (Fin ℓ × Fin ℓ)).filter
                fun p ↦ (p.1 : ℕ) ≠ (p.2 : ℕ) := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Fin.val_injective.ne (Finset.mem_offDiag.mp ab.2).2.2⟩
            refine (le_of_eq ?_).trans
              (Finset.le_sup (f := fun p : Fin ℓ × Fin ℓ ↦ #{i : Fin n | θ₀' i = p.1 ∧ η i = p.2})
                hmem)
            congr 1; ext i; simp [S, A]
          have hrem : k - S.card ≤ (A ab.1.1 \ S).card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS_sub]
            exact Nat.sub_le_sub_right (hA_card ab.1.1) S.card
          let R := (Finset.exists_subset_card_eq hrem).choose
          have hR := (Finset.exists_subset_card_eq hrem).choose_spec
          let T := S ∪ R
          have hT_mem : T ∈ (A ab.1.1).powersetCard k := by
            rw [Finset.mem_powersetCard]
            refine ⟨Finset.union_subset hS_sub (hR.1.trans Finset.sdiff_subset), ?_⟩
            rw [Finset.card_union_of_disjoint (disjoint_sdiff_self_right.mono_right hR.1), hR.2]
            omega
          ⟨⟨T, hT_mem⟩, ⟨S, Finset.mem_powerset.mpr Finset.subset_union_left⟩⟩
      have hinj : ∀ P₁ h₁ P₂ h₂, pickChoice P₁ h₁ = pickChoice P₂ h₂ → P₁ = P₂ := by
        intro P₁ h₁ P₂ h₂ heq
        let η₁ := (hex_rep P₁ h₁).choose
        let η₂ := (hex_rep P₂ h₂).choose
        have hη₁ : finpartitionOfLabelVec η₁ = P₁ := (hex_rep P₁ h₁).choose_spec.2.1
        have hη₂ : finpartitionOfLabelVec η₂ = P₂ := (hex_rep P₂ h₂).choose_spec.2.1
        have hS_eq (a b : Fin ℓ) (hab : a ≠ b) :
            (A a).filter (fun i ↦ η₁ i = b) = (A a).filter (fun i ↦ η₂ i = b) :=
          congrArg (fun f : (ab : Pairs) → FinChoice ab.1.1 ↦
            (f ⟨(a, b), Finset.mem_offDiag.mpr ⟨Finset.mem_univ a, Finset.mem_univ b, hab⟩⟩).2.1)
            heq
        have hpt (i : Fin n) : η₁ i = η₂ i := by
          have hiA : i ∈ A (θ₀' i) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
          by_cases h1a : η₁ i = θ₀' i
          · by_contra hne
            have h2ne : η₂ i ≠ θ₀' i := fun h ↦ hne (h1a.trans h.symm)
            have hi2 : i ∈ (A (θ₀' i)).filter (fun j ↦ η₂ j = η₂ i) :=
              Finset.mem_filter.mpr ⟨hiA, rfl⟩
            rw [← hS_eq (θ₀' i) (η₂ i) h2ne.symm, Finset.mem_filter] at hi2
            exact hne hi2.2
          · have hi1 : i ∈ (A (θ₀' i)).filter (fun j ↦ η₁ j = η₁ i) :=
              Finset.mem_filter.mpr ⟨hiA, rfl⟩
            rw [hS_eq (θ₀' i) (η₁ i) (Ne.symm h1a), Finset.mem_filter] at hi1
            exact hi1.2.symm
        rw [← hη₁, ← hη₂, funext hpt]
      have hcard_le : (mismatchBallRing n M ℓ P₀ k).card ≤
          Fintype.card ((ab : Pairs) → FinChoice ab.1.1) := by
        rw [← Fintype.card_coe]
        exact Fintype.card_le_of_injective (fun P ↦ pickChoice P.1 P.2)
          fun ⟨P₁, h₁⟩ ⟨P₂, h₂⟩ h ↦ Subtype.ext (hinj P₁ h₁ P₂ h₂ h)
      rw [Fintype.card_pi] at hcard_le
      have hprod_eq : ∏ ab : Pairs, Fintype.card (FinChoice ab.1.1) =
          2 ^ (k * ℓ * (ℓ - 1)) * ∏ ab ∈ Pairs, (A ab.1).card.choose k := by
        calc ∏ ab : Pairs, Fintype.card (FinChoice ab.1.1)
            = ∏ ab ∈ Pairs, ((A ab.1).card.choose k * 2 ^ k) := by
              rw [← Finset.prod_coe_sort Pairs fun ab ↦ (A ab.1).card.choose k * 2 ^ k]
              exact Finset.prod_congr rfl fun ab _ ↦ hChoice_card ab.1.1
          _ = (∏ ab ∈ Pairs, (A ab.1).card.choose k) * ∏ _ab ∈ Pairs, 2 ^ k :=
              Finset.prod_mul_distrib
          _ = 2 ^ (k * ℓ * (ℓ - 1)) * ∏ ab ∈ Pairs, (A ab.1).card.choose k := by
              rw [Finset.prod_const, hPairs_card, ← pow_mul, mul_comm, mul_assoc]
      have hsumA : ∑ ab ∈ Pairs, (A ab.1).card = n * (ℓ - 1) := by
        have hoff : Pairs = (Finset.univ : Finset (Fin ℓ × Fin ℓ)).filter fun ab ↦ ab.1 ≠ ab.2 := by
          ext ⟨a, b⟩; simp [Pairs]
        rw [hoff, Finset.sum_filter, Fintype.sum_prod_type]
        calc ∑ a : Fin ℓ, ∑ b : Fin ℓ, (if a ≠ b then (A a).card else 0)
            = ∑ a : Fin ℓ, (ℓ - 1) * (A a).card := Finset.sum_congr rfl fun a _ ↦ by
              rw [← Finset.sum_filter,
                show (Finset.univ.filter fun b : Fin ℓ ↦ a ≠ b) = Finset.univ.erase a by
                  ext b; simp [ne_comm],
                Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
          _ = (ℓ - 1) * ∑ a : Fin ℓ, (A a).card := (Finset.mul_sum _ _ _).symm
          _ = n * (ℓ - 1) := by
              dsimp only [A]; simp_rw [← classCount_def θ₀']; rw [sum_classCount, mul_comm]
      have hchoose_prod : ∏ ab ∈ Pairs, (A ab.1).card.choose k ≤
          (n * (ℓ - 1)).choose (ℓ * (ℓ - 1) * k) := by
        simpa only [hsumA, hPairs_card] using
          prod_choose_le_sum_choose Pairs (fun ab ↦ (A ab.1).card) k
      exact hcard_le.trans (hprod_eq.trans_le (Nat.mul_le_mul_left _ hchoose_prod))

/-- Level-uniform specialization of `card_mismatchBallRing_le_choose` for
`k ≤ minClassSize M ℓ hℓ`. -/
theorem card_mismatchBallRing_le_choose_of_le_minClassSize {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}
    (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m) {ℓ : ℕ} (hℓ : ℓ ∈ activeLevels n M)
    {P₀ : Finpartition (Finset.univ : Finset (Fin n))} (hP₀ : P₀ ∈ thetaAtLevel n M ℓ)
    {k : ℕ} (hk : k ≤ minClassSize M ℓ hℓ) :
    (mismatchBallRing n M ℓ P₀ k).card ≤
      2 ^ (k * ℓ * (ℓ - 1)) * (n * (ℓ - 1)).choose (ℓ * (ℓ - 1) * k) :=
  card_mismatchBallRing_le_choose hM hℓ hP₀ fun _ hC ↦
    hk.trans (card_part_mem_Icc_of_mem_thetaAtLevel hM hℓ hP₀ hC).1

/-- Exponential upper bound on $|V_{n,\ell,k}(P_0)|$ (Lemma B.6): for `ℓ ∈ activeLevels n M`,
`P₀ ∈ thetaAtLevel n M ℓ`, and `∀ C ∈ P₀.parts, k ≤ C.card` (equivalently $k \le m_{n,\ell,1}$
for $P_0$'s own class-size vector),
$|V_{n,\ell,k}(P_0)| \le \bigl(\frac{2 e n}{\ell k}\bigr)^{\ell(\ell - 1)k}$. -/
theorem card_mismatchBallRing_le_pow {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}
    (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m) {ℓ : ℕ} (hℓ : ℓ ∈ activeLevels n M)
    {P₀ : Finpartition (Finset.univ : Finset (Fin n))} (hP₀ : P₀ ∈ thetaAtLevel n M ℓ)
    {k : ℕ} (hk : ∀ C ∈ P₀.parts, k ≤ C.card) :
    ((mismatchBallRing n M ℓ P₀ k).card : ℝ) ≤
      (2 * Real.exp 1 * (n : ℝ) / ((ℓ : ℝ) * (k : ℝ))) ^ (ℓ * (ℓ - 1) * k) := by
  have h1 : ((mismatchBallRing n M ℓ P₀ k).card : ℝ) ≤
      (2 : ℝ) ^ (k * ℓ * (ℓ - 1)) * ((n * (ℓ - 1)).choose (ℓ * (ℓ - 1) * k) : ℝ) := by
    exact_mod_cast card_mismatchBallRing_le_choose hM hℓ hP₀ hk
  refine h1.trans ?_
  set K := ℓ * (ℓ - 1) * k
  have hkK : k * ℓ * (ℓ - 1) = K := by ring
  rw [hkK]
  rcases Nat.eq_zero_or_pos K with hK0 | hKpos
  · rw [hK0]; simp
  · have hℓ1_ne : ((ℓ - 1 : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast fun h : ℓ - 1 = 0 ↦ hKpos.ne' (by simp [K, h])
    have hℓ_ne : (ℓ : ℝ) ≠ 0 := by
      exact_mod_cast fun h : ℓ = 0 ↦ hKpos.ne' (by simp [K, h])
    have hk_ne : (k : ℝ) ≠ 0 := by
      exact_mod_cast fun h : k = 0 ↦ hKpos.ne' (by simp [K, h])
    have hfrac : ((n * (ℓ - 1) : ℕ) : ℝ) / (K : ℝ) = (n : ℝ) / ((ℓ : ℝ) * (k : ℝ)) := by
      simp only [K, Nat.cast_mul]
      field_simp [hℓ1_ne, hℓ_ne, hk_ne]
    calc (2 : ℝ) ^ K * ((n * (ℓ - 1)).choose K : ℝ)
        ≤ (2 : ℝ) ^ K * (Real.exp 1 * ((n * (ℓ - 1) : ℕ) : ℝ) / (K : ℝ)) ^ K := by
          gcongr
          exact choose_le_exp_mul_div_pow (n * (ℓ - 1)) hKpos
      _ = (2 * (Real.exp 1 * ((n * (ℓ - 1) : ℕ) : ℝ) / (K : ℝ))) ^ K := by rw [← mul_pow]
      _ = (2 * Real.exp 1 * (n : ℝ) / ((ℓ : ℝ) * (k : ℝ))) ^ K := by
          congr 1; rw [mul_div_assoc, hfrac]; ring

/-- Level-uniform specialization of `card_mismatchBallRing_le_pow` for
`k ≤ minClassSize M ℓ hℓ`. -/
theorem card_mismatchBallRing_le_pow_of_le_minClassSize {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}
    (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m) {ℓ : ℕ} (hℓ : ℓ ∈ activeLevels n M)
    {P₀ : Finpartition (Finset.univ : Finset (Fin n))} (hP₀ : P₀ ∈ thetaAtLevel n M ℓ)
    {k : ℕ} (hk : k ≤ minClassSize M ℓ hℓ) :
    ((mismatchBallRing n M ℓ P₀ k).card : ℝ) ≤
      (2 * Real.exp 1 * (n : ℝ) / ((ℓ : ℝ) * (k : ℝ))) ^ (ℓ * (ℓ - 1) * k) :=
  card_mismatchBallRing_le_pow hM hℓ hP₀ fun _ hC ↦
    hk.trans (card_part_mem_Icc_of_mem_thetaAtLevel hM hℓ hP₀ hC).1

/-! ### 3. Mismatch exterior $W_{n,\ell,k_0}(P_0)$ and balls $\bar{B}_{n,k}$, $B_{n,k}$ -/

/-- Exterior set $W_{n,\ell,k_0}(P_0) = \{P \in \Theta_{n,\ell} : k_0 \le r_n(P_0, P)\}$ of
partitions at level `ℓ` with mismatch distance at least `k₀` from `P₀`. -/
noncomputable def mismatchExterior (n : ℕ) (M : ∀ ℓ, Finset (Fin ℓ → ℕ)) (ℓ : ℕ)
    (P₀ : Finpartition (Finset.univ : Finset (Fin n))) (k₀ : ℕ) :
    Finset (Finpartition (Finset.univ : Finset (Fin n))) := by
  classical
  exact (thetaAtLevel n M ℓ).filter fun P ↦ k₀ ≤ partMaxMismatch P₀ P

/-- Membership characterization for `mismatchExterior`. -/
@[simp]
theorem mem_mismatchExterior_iff {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)} {ℓ : ℕ}
    {P₀ P : Finpartition (Finset.univ : Finset (Fin n))} {k₀ : ℕ} :
    P ∈ mismatchExterior n M ℓ P₀ k₀ ↔ P ∈ thetaAtLevel n M ℓ ∧ k₀ ≤ partMaxMismatch P₀ P := by
  classical simp [mismatchExterior]

/-- Decomposition of `mismatchExterior n M ℓ P₀ k₀` as the union of mismatch rings
$V_{n,\ell,k}(P_0)$ over $k \in \{k_0, \dots, \lfloor m_{n,\ell,\max} / 2 \rfloor\}$. -/
theorem mismatchExterior_eq_biUnion {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}
    (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m) {ℓ : ℕ} (hℓ : ℓ ∈ activeLevels n M)
    {P₀ : Finpartition (Finset.univ : Finset (Fin n))} (hP₀ : P₀ ∈ thetaAtLevel n M ℓ)
    {k₀ : ℕ} :
    mismatchExterior n M ℓ P₀ k₀ =
      (Finset.Icc k₀ (maxClassSize M ℓ hℓ / 2)).biUnion fun k ↦ mismatchBallRing n M ℓ P₀ k := by
  ext P
  simp only [mem_mismatchExterior_iff, Finset.mem_biUnion, Finset.mem_Icc, mem_mismatchBallRing_iff]
  refine ⟨fun ⟨hP, hk₀⟩ ↦ ⟨partMaxMismatch P₀ P,
    ⟨hk₀, partMaxMismatch_le_half_maxClassSize hM hℓ hP₀ hP⟩, hP, rfl⟩, ?_⟩
  rintro ⟨_, ⟨hk₀, _⟩, hP, rfl⟩
  exact ⟨hP, hk₀⟩

/-- At radius threshold `k₀ = 1`, `mismatchExterior n M ℓ P₀ 1` equals
`(thetaAtLevel n M ℓ).erase P₀`. -/
theorem mismatchExterior_one_eq_erase {n : ℕ} (M : ∀ ℓ, Finset (Fin ℓ → ℕ)) (ℓ : ℕ)
    (P₀ : Finpartition (Finset.univ : Finset (Fin n))) :
    mismatchExterior n M ℓ P₀ 1 = (thetaAtLevel n M ℓ).erase P₀ := by
  ext P
  simp only [mem_mismatchExterior_iff, Finset.mem_erase, Nat.one_le_iff_ne_zero, ne_eq,
    partMaxMismatch_eq_zero_iff]
  exact ⟨fun ⟨hP, hne⟩ ↦ ⟨Ne.symm hne, hP⟩, fun ⟨hne, hP⟩ ↦ ⟨hP, Ne.symm hne⟩⟩

/-- Mismatch ball $\bar{B}_{n,k}(P_0) = \{P \in S : r_n(P_0, P) \le k\}$ inside a finite partition
collection `S`. -/
noncomputable def mismatchBall {n : ℕ}
    (S : Finset (Finpartition (Finset.univ : Finset (Fin n)))) (k : ℕ)
    (P₀ : Finpartition (Finset.univ : Finset (Fin n))) :
    Finset (Finpartition (Finset.univ : Finset (Fin n))) := by
  classical exact S.filter fun P ↦ partMaxMismatch P₀ P ≤ k

/-- Membership characterization for `mismatchBall`. -/
@[simp]
theorem mem_mismatchBall_iff {n : ℕ}
    {S : Finset (Finpartition (Finset.univ : Finset (Fin n)))} {k : ℕ}
    {P₀ P : Finpartition (Finset.univ : Finset (Fin n))} :
    P ∈ mismatchBall S k P₀ ↔ P ∈ S ∧ partMaxMismatch P₀ P ≤ k := by
  classical simp [mismatchBall]

/-- Hamming ball $B_{n,k}(P_0) = \{P \in S : m_n(P_0, P) \le k\}$ inside a finite partition
collection `S`. -/
noncomputable def hammingBall {n : ℕ}
    (S : Finset (Finpartition (Finset.univ : Finset (Fin n)))) (k : ℕ)
    (P₀ : Finpartition (Finset.univ : Finset (Fin n))) :
    Finset (Finpartition (Finset.univ : Finset (Fin n))) := by
  classical exact S.filter fun P ↦ partHammingDist P₀ P ≤ k

/-- Membership characterization for `hammingBall`. -/
@[simp]
theorem mem_hammingBall_iff {n : ℕ}
    {S : Finset (Finpartition (Finset.univ : Finset (Fin n)))} {k : ℕ}
    {P₀ P : Finpartition (Finset.univ : Finset (Fin n))} :
    P ∈ hammingBall S k P₀ ↔ P ∈ S ∧ partHammingDist P₀ P ≤ k := by
  classical simp [hammingBall]

/-- Ball inclusion inside a common `ℓ`-part collection `S`: when `P₀` and every `P ∈ S` have `ℓ`
parts, $\bar{B}_{n, \lfloor k / (\ell(\ell - 1)) \rfloor}(P_0) \subseteq B_{n,k}(P_0)$. -/
theorem mismatchBall_subset_hammingBall {n ℓ k : ℕ}
    {S : Finset (Finpartition (Finset.univ : Finset (Fin n)))}
    {P₀ : Finpartition (Finset.univ : Finset (Fin n))} (hP₀ : P₀.parts.card = ℓ)
    (hS : ∀ P ∈ S, P.parts.card = ℓ) :
    mismatchBall S (k / (ℓ * (ℓ - 1))) P₀ ⊆ hammingBall S k P₀ := by
  intro P hP
  obtain ⟨hPS, hrle⟩ := mem_mismatchBall_iff.mp hP
  refine mem_hammingBall_iff.mpr ⟨hPS, ?_⟩
  have hm := (partMaxMismatch_le_partHammingDist_le hP₀ (hS P hPS)).2
  exact hm.trans ((Nat.mul_le_mul_left _ hrle).trans (Nat.mul_div_le k (ℓ * (ℓ - 1))))

/-- Inclusion of the level-`ℓ₀` mismatch ball of radius `k / (ℓ₀ * (ℓ₀ - 1))` around
`P₀ ∈ thetaAtLevel n M ℓ₀` into the total-space Hamming ball `hammingBall (thetaTotal n M) k P₀`. -/
theorem mismatchBall_subset_hammingBall_thetaTotal {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}
    (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m) {ℓ₀ : ℕ} (hℓ₀ : ℓ₀ ∈ activeLevels n M)
    {P₀ : Finpartition (Finset.univ : Finset (Fin n))} (hP₀ : P₀ ∈ thetaAtLevel n M ℓ₀) {k : ℕ} :
    mismatchBall (thetaAtLevel n M ℓ₀) (k / (ℓ₀ * (ℓ₀ - 1))) P₀ ⊆
      hammingBall (thetaTotal n M) k P₀ := by
  refine (mismatchBall_subset_hammingBall (card_parts_of_mem_thetaAtLevel hM hP₀)
    fun _ hP ↦ card_parts_of_mem_thetaAtLevel hM hP).trans fun P hP ↦ ?_
  rw [mem_hammingBall_iff] at hP ⊢
  exact ⟨thetaAtLevel_subset_thetaTotal hℓ₀ hP.1, hP.2⟩

/-- Complement identity $W_{n,\ell,k_0}(P_0) = \Theta_{n,\ell} \setminus \bar{B}_{n,k_0 - 1}(P_0)$
for `1 ≤ k₀`. -/
theorem mismatchExterior_eq_sdiff_mismatchBall {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)} {ℓ : ℕ}
    {P₀ : Finpartition (Finset.univ : Finset (Fin n))} {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    mismatchExterior n M ℓ P₀ k₀ =
      thetaAtLevel n M ℓ \ mismatchBall (thetaAtLevel n M ℓ) (k₀ - 1) P₀ := by
  ext P
  simp only [mem_mismatchExterior_iff, Finset.mem_sdiff, mem_mismatchBall_iff, not_and]
  exact ⟨fun ⟨hP, hk⟩ ↦ ⟨hP, fun _ ↦ by omega⟩, fun ⟨hP, hnot⟩ ↦ ⟨hP, by have := hnot hP; omega⟩⟩

/-! ### 4. Hamming rings and cardinality bounds -/

/-- Hamming ring $\{P \in \Theta_{n,\ell} : m_n(P_0, P) = m\}$ of partitions at level `ℓ` at
Hamming distance `m` from `P₀`. -/
noncomputable def hammingRing (n : ℕ) (M : ∀ ℓ, Finset (Fin ℓ → ℕ)) (ℓ : ℕ)
    (P₀ : Finpartition (Finset.univ : Finset (Fin n))) (m : ℕ) :
    Finset (Finpartition (Finset.univ : Finset (Fin n))) := by
  classical exact (thetaAtLevel n M ℓ).filter fun P ↦ partHammingDist P₀ P = m

/-- Membership characterization for `hammingRing`. -/
@[simp]
theorem mem_hammingRing_iff {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)} {ℓ : ℕ}
    {P₀ P : Finpartition (Finset.univ : Finset (Fin n))} {m : ℕ} :
    P ∈ hammingRing n M ℓ P₀ m ↔ P ∈ thetaAtLevel n M ℓ ∧ partHammingDist P₀ P = m := by
  classical simp [hammingRing]

/-- Hamming rings of distinct radii `m₁ ≠ m₂` around `P₀` are disjoint. -/
theorem disjoint_hammingRing {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)} {ℓ : ℕ}
    {P₀ : Finpartition (Finset.univ : Finset (Fin n))} {m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) :
    Disjoint (hammingRing n M ℓ P₀ m₁) (hammingRing n M ℓ P₀ m₂) := by
  rw [Finset.disjoint_left]
  intro P h₁ h₂
  exact hne ((mem_hammingRing_iff.mp h₁).2.symm.trans (mem_hammingRing_iff.mp h₂).2)

/-- Decomposition of $\Theta_{n,\ell} \setminus B_{n,k}(P_0)$ for active level `ℓ` as the union of
Hamming rings `hammingRing n M ℓ P₀ m` over `m ∈ Finset.Icc (k + 1) n`. -/
theorem thetaAtLevel_sdiff_hammingBall_eq_biUnion {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}
    {ℓ : ℕ} (hℓ : ℓ ∈ activeLevels n M)
    {P₀ : Finpartition (Finset.univ : Finset (Fin n))} {k : ℕ} :
    thetaAtLevel n M ℓ \ hammingBall (thetaTotal n M) k P₀ =
      (Finset.Icc (k + 1) n).biUnion fun m ↦ hammingRing n M ℓ P₀ m := by
  ext P
  simp only [Finset.mem_sdiff, mem_hammingBall_iff, not_and, not_le, Finset.mem_biUnion,
    Finset.mem_Icc, mem_hammingRing_iff]
  refine ⟨fun ⟨hP, hnot⟩ ↦ ⟨partHammingDist P₀ P,
    ⟨hnot (thetaAtLevel_subset_thetaTotal hℓ hP), partHammingDist_le_n P₀ P⟩, hP, rfl⟩, ?_⟩
  rintro ⟨_, ⟨hkm, _⟩, hP, rfl⟩
  exact ⟨hP, fun _ ↦ hkm⟩

/-- Combinatorial upper bound on Hamming ring cardinality: for `ℓ ∈ activeLevels n M` and
`P₀ ∈ thetaAtLevel n M ℓ`, `(hammingRing n M ℓ P₀ m).card ≤ n.choose m * (ℓ - 1) ^ m`. -/
theorem card_hammingRing_le_choose_mul_pow {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}
    (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m) {ℓ : ℕ} (hℓ : ℓ ∈ activeLevels n M)
    {P₀ : Finpartition (Finset.univ : Finset (Fin n))} (hP₀ : P₀ ∈ thetaAtLevel n M ℓ) {m : ℕ} :
    (hammingRing n M ℓ P₀ m).card ≤ n.choose m * (ℓ - 1) ^ m := by
  classical
  by_cases hmn : n < m
  · have hemp : hammingRing n M ℓ P₀ m = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun P hP ↦ by
      have := (mem_hammingRing_iff.mp hP).2 ▸ partHammingDist_le_n P₀ P; omega
    simp [hemp]
  · push Not at hmn
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hsub : hammingRing n M ℓ P₀ 0 ⊆ {P₀} := fun P hP ↦
        Finset.mem_singleton.mpr
          (partHammingDist_eq_zero_iff.mp (mem_hammingRing_iff.mp hP).2).symm
      exact (Finset.card_le_card hsub).trans_eq (by simp)
    · have hℓ_pos : 0 < ℓ := (Finset.mem_Icc.mp (mem_activeLevels_iff.mp hℓ).1).1
      by_cases hℓ1 : ℓ ≤ 1
      · have hℓeq : ℓ = 1 := by omega
        subst hℓeq
        have hemp : hammingRing n M 1 P₀ m = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun P hP ↦ by
            obtain ⟨hPl, hdist⟩ := mem_hammingRing_iff.mp hP
            have hPP₀ : P = P₀ :=
              Finset.mem_singleton.mp (thetaAtLevel_one_eq_singleton hM hℓ hP₀ ▸ hPl)
            rw [hPP₀, partHammingDist_self] at hdist
            omega
        simp [hemp]
      · obtain ⟨θ₀', hθ₀_surj, hθ₀_part⟩ :=
          exists_surjective_labelVec_of_finpartition P₀ (card_parts_of_mem_thetaAtLevel hM hP₀)
        have hex_rep : ∀ P ∈ hammingRing n M ℓ P₀ m,
            ∃ η' : Fin n → Fin ℓ, Function.Surjective η' ∧ finpartitionOfLabelVec η' = P ∧
              labelHammingDist θ₀' η' = m := fun P hP ↦ by
          obtain ⟨η', hη_s, hη_p, heq⟩ := exists_aligned_labeling_partHammingDist hθ₀_surj hθ₀_part
            (card_parts_of_mem_thetaAtLevel hM (mem_hammingRing_iff.mp hP).1)
          exact ⟨η', hη_s, hη_p, heq.trans (mem_hammingRing_iff.mp hP).2⟩
        let eOther (a : Fin ℓ) : ↥((Finset.univ : Finset (Fin ℓ)).erase a) ≃ Fin (ℓ - 1) :=
          Fintype.equivFinOfCardEq <| by
            rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
              Fintype.card_fin]
        let HamChoice := Σ T : (Finset.univ : Finset (Fin n)).powersetCard m, (T.1 → Fin (ℓ - 1))
        let encode : ∀ P ∈ hammingRing n M ℓ P₀ m, HamChoice := fun P hP ↦
          let η := (hex_rep P hP).choose
          let S := (Finset.univ : Finset (Fin n)).filter fun i ↦ η i ≠ θ₀' i
          have hS_mem : S ∈ (Finset.univ : Finset (Fin n)).powersetCard m := by
            have hη_ham : labelHammingDist θ₀' η = m := (hex_rep P hP).choose_spec.2.2
            rw [Finset.mem_powersetCard]
            refine ⟨Finset.subset_univ _, ?_⟩
            rw [← hη_ham, labelHammingDist_def]
            congr 1; ext i; simp [S, Fin.ext_iff, ne_comm]
          ⟨⟨S, hS_mem⟩, fun i ↦ eOther (θ₀' i.1)
            ⟨η i.1, Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp i.2).2, Finset.mem_univ _⟩⟩⟩
        let evalAt (c : HamChoice) (i : Fin n) : Option (Fin (ℓ - 1)) :=
          if hi : i ∈ c.1.1 then some (c.2 ⟨i, hi⟩) else none
        have hinj : ∀ P₁ h₁ P₂ h₂, encode P₁ h₁ = encode P₂ h₂ → P₁ = P₂ := by
          intro P₁ h₁ P₂ h₂ heq
          let η₁ := (hex_rep P₁ h₁).choose
          let η₂ := (hex_rep P₂ h₂).choose
          have hη₁ : finpartitionOfLabelVec η₁ = P₁ := (hex_rep P₁ h₁).choose_spec.2.1
          have hη₂ : finpartitionOfLabelVec η₂ = P₂ := (hex_rep P₂ h₂).choose_spec.2.1
          have hpt (i : Fin n) : η₁ i = η₂ i := by
            have hev := congrArg (fun c ↦ evalAt c i) heq
            by_cases h1 : η₁ i = θ₀' i
            · have hi1 : i ∉ (encode P₁ h₁).1.1 := by simp [encode, η₁, h1]
              by_cases h2 : η₂ i = θ₀' i
              · exact h1.trans h2.symm
              · have hi2 : i ∈ (encode P₂ h₂).1.1 := by simp [encode, η₂, h2]
                simp [evalAt, hi1, hi2] at hev
            · have hi1 : i ∈ (encode P₁ h₁).1.1 := by simp [encode, η₁, h1]
              by_cases h2 : η₂ i = θ₀' i
              · have hi2 : i ∉ (encode P₂ h₂).1.1 := by simp [encode, η₂, h2]
                simp [evalAt, hi1, hi2] at hev
              · have hi2 : i ∈ (encode P₂ h₂).1.1 := by simp [encode, η₂, h2]
                simp only [evalAt, hi1, hi2, ↓reduceDIte, Option.some.injEq] at hev
                exact congrArg Subtype.val ((eOther (θ₀' i)).injective hev)
          rw [← hη₁, ← hη₂, funext hpt]
        have hcard_le : (hammingRing n M ℓ P₀ m).card ≤ Fintype.card HamChoice := by
          rw [← Fintype.card_coe]
          exact Fintype.card_le_of_injective (fun P ↦ encode P.1 P.2)
            fun ⟨P₁, h₁⟩ ⟨P₂, h₂⟩ h ↦ Subtype.ext (hinj P₁ h₁ P₂ h₂ h)
        refine hcard_le.trans_eq ?_
        rw [Fintype.card_sigma]
        calc ∑ T : (Finset.univ : Finset (Fin n)).powersetCard m, Fintype.card (T.1 → Fin (ℓ - 1))
            = ∑ _T : (Finset.univ : Finset (Fin n)).powersetCard m, (ℓ - 1) ^ m :=
              Finset.sum_congr rfl fun T _ ↦ by
                rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
                  (Finset.mem_powersetCard.mp T.2).2]
          _ = n.choose m * (ℓ - 1) ^ m := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]

/-- Exponential upper bound on Hamming ring cardinality: for `ℓ ∈ activeLevels n M`,
`P₀ ∈ thetaAtLevel n M ℓ`, and `1 ≤ m`,
`((hammingRing n M ℓ P₀ m).card : ℝ) ≤ (Real.exp 1 * n * (ℓ - 1) / m) ^ m`. -/
theorem card_hammingRing_le_pow {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}
    (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m) {ℓ : ℕ} (hℓ : ℓ ∈ activeLevels n M)
    {P₀ : Finpartition (Finset.univ : Finset (Fin n))} (hP₀ : P₀ ∈ thetaAtLevel n M ℓ)
    {m : ℕ} (hm : 1 ≤ m) :
    ((hammingRing n M ℓ P₀ m).card : ℝ) ≤
      (Real.exp 1 * (n : ℝ) * ((ℓ - 1 : ℕ) : ℝ) / (m : ℝ)) ^ m := by
  have h1 : ((hammingRing n M ℓ P₀ m).card : ℝ) ≤
      (n.choose m : ℝ) * ((ℓ - 1 : ℕ) : ℝ) ^ m := by
    exact_mod_cast card_hammingRing_le_choose_mul_pow hM hℓ hP₀
  refine h1.trans ?_
  calc (n.choose m : ℝ) * ((ℓ - 1 : ℕ) : ℝ) ^ m
      ≤ (Real.exp 1 * (n : ℝ) / (m : ℝ)) ^ m * ((ℓ - 1 : ℕ) : ℝ) ^ m := by
        gcongr
        exact choose_le_exp_mul_div_pow n hm
    _ = (Real.exp 1 * (n : ℝ) * ((ℓ - 1 : ℕ) : ℝ) / (m : ℝ)) ^ m := by
        rw [← mul_pow]; congr 1; ring

/-! ### 5. Enlarged credible sets and frequentist coverage -/

/-- $k$-enlargement $C_n = \{P \in S : \exists Q \in D,\, m_n(P, Q) \le k\}$ of a parameter set `D`
inside a finite partition collection `S`. -/
noncomputable def enlargeSet {n : ℕ}
    (S : Finset (Finpartition (Finset.univ : Finset (Fin n)))) (k : ℕ)
    (D : Set (Finpartition (Finset.univ : Finset (Fin n)))) :
    Set (Finpartition (Finset.univ : Finset (Fin n))) :=
  {P | P ∈ S ∧ ∃ Q ∈ D, partHammingDist P Q ≤ k}

/-- Membership characterization for `enlargeSet`. -/
@[simp]
theorem mem_enlargeSet_iff {n : ℕ}
    {S : Finset (Finpartition (Finset.univ : Finset (Fin n)))} {k : ℕ}
    {D : Set (Finpartition (Finset.univ : Finset (Fin n)))}
    {P : Finpartition (Finset.univ : Finset (Fin n))} :
    P ∈ enlargeSet S k D ↔ P ∈ S ∧ ∃ Q ∈ D, partHammingDist P Q ≤ k := by rfl

/-- Frequentist coverage of enlarged credible sets under Hamming-ball posterior contraction: if
`π, p ≥ 0`, `P₀ ∈ ΘS`, `D` is a `(1 - α)`-credible set (`α < 1`) with respect to
`posteriorMass π p`, and `1 - x_n ≤ ∫ x, posteriorMass π p (hammingBall ΘS k P₀ : Set _) x ∂P`,
then `1 - x_n / (1 - α) ≤ P.real {x | P₀ ∈ enlargeSet ΘS k (D x)}`. -/
theorem prob_mem_enlargeSet_ge_of_ball_contraction {n : ℕ} {𝒳 : Type*} [Finite 𝒳]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳] (P : Measure 𝒳) [IsProbabilityMeasure P]
    {π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ}
    {p : Finpartition (Finset.univ : Finset (Fin n)) → 𝒳 → ℝ}
    (hπ : ∀ θ, 0 ≤ π θ) (hp : ∀ θ x, 0 ≤ p θ x)
    (ΘS : Finset (Finpartition (Finset.univ : Finset (Fin n))))
    {P₀ : Finpartition (Finset.univ : Finset (Fin n))} (hP₀ : P₀ ∈ ΘS)
    (k : ℕ) (D : 𝒳 → Set (Finpartition (Finset.univ : Finset (Fin n))))
    {α x_n : ℝ} (hα1 : α < 1)
    (hcred : ∀ x, 1 - α ≤ posteriorMass π p (D x) x)
    (hpost : 1 - x_n ≤ ∫ x, posteriorMass π p (hammingBall ΘS k P₀ : Set _) x ∂P) :
    1 - x_n / (1 - α) ≤ P.real {x | P₀ ∈ enlargeSet ΘS k (D x)} := by
  let y := P.real {x | P₀ ∈ enlargeSet ΘS k (D x)}
  have hstep : ∀ s ∈ Ioo (0 : ℝ) (1 - α), s * (1 - y) ≤ x_n := by
    rintro s ⟨hs0, hsα⟩
    have hmr := prob_posterior_ge_one_sub_of_expectation_ge P
      (posteriorMass π p (hammingBall ΘS k P₀ : Set _))
      (fun x ↦ (posteriorMass_mem_Icc hπ hp _ x).2) (a := x_n) (r := s) hs0 hpost
    have hsub : {x | 1 - s ≤ posteriorMass π p (hammingBall ΘS k P₀ : Set _) x} ⊆
        {x | P₀ ∈ enlargeSet ΘS k (D x)} := fun x hx ↦ by
      have hnot_disj : ¬ Disjoint (hammingBall ΘS k P₀ : Set _) (D x) := fun hdisj ↦ by
        have hsum := posteriorMass_add_le_one_of_disjoint hπ hp hdisj x
        have hx' : 1 - s ≤ posteriorMass π p (hammingBall ΘS k P₀ : Set _) x := hx
        linarith [hcred x]
      obtain ⟨Q, hQB, hQD⟩ := Set.not_disjoint_iff.mp hnot_disj
      rw [Finset.mem_coe, mem_hammingBall_iff] at hQB
      exact mem_enlargeSet_iff.mpr ⟨hP₀, Q, hQD, hQB.2⟩
    have hle : 1 - x_n / s ≤ y := hmr.trans (measureReal_mono (μ := P) hsub)
    have hmul : s * (1 - x_n / s) ≤ s * y := mul_le_mul_of_nonneg_left hle hs0.le
    have hsimp : s * (1 - x_n / s) = s - x_n := by field_simp [hs0.ne']
    linarith
  have hr_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hy1 : 0 ≤ 1 - y :=
    sub_nonneg.mpr ((measureReal_mono (μ := P) (Set.subset_univ _)).trans_eq probReal_univ)
  have hlin : (1 - α) * (1 - y) ≤ x_n := by
    by_contra hgt
    push Not at hgt
    have hy_pos : 0 < 1 - y := hy1.lt_of_ne' fun h0 ↦ by
      have := hstep ((1 - α) / 2) ⟨by linarith, by linarith⟩
      rw [h0] at hgt this; linarith
    let ε := (1 - α) * (1 - y) - x_n
    have hε : 0 < ε := sub_pos.mpr hgt
    let δ := min ((1 - α) / 2) (ε / (2 * (1 - y)))
    have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
    have hδ_le1 : δ ≤ (1 - α) / 2 := min_le_left _ _
    have hδ_le2 : δ * (1 - y) ≤ ε / 2 := by
      have h := mul_le_mul_of_nonneg_right (min_le_right ((1 - α) / 2) (ε / (2 * (1 - y)))) hy1
      have heq : ε / (2 * (1 - y)) * (1 - y) = ε / 2 := by field_simp [hy_pos.ne']
      linarith
    have hs := hstep (1 - α - δ) ⟨by linarith, by linarith⟩
    linarith [show ε = (1 - α) * (1 - y) - x_n from rfl]
  rw [← mul_le_mul_iff_right₀ hr_pos]
  calc (1 - α) * (1 - x_n / (1 - α)) = 1 - α - x_n := by field_simp [hr_pos.ne']
    _ ≤ (1 - α) * y := by linarith

/-- Bridge to `ProbabilityTheory.IsConfidenceRegion` for enlarged credible sets: if `π, p ≥ 0`, `D`
is a `(1 - α)`-credible set (`α < 1`), and every `P₀ ∈ ΘS` has expected posterior mass at least
`1 - x_n` on `hammingBall ΘS k P₀`, then `fun x ↦ enlargeSet ΘS k (D x)` is a
`(1 - x_n / (1 - α))`-confidence region on `(ΘS : Set _)`. -/
theorem isConfidenceRegion_enlargeSet_of_ball_contraction {n : ℕ} {𝒳 : Type*} [Finite 𝒳]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    (P : Finpartition (Finset.univ : Finset (Fin n)) → Measure 𝒳)
    [∀ θ, IsProbabilityMeasure (P θ)]
    {π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ}
    {p : Finpartition (Finset.univ : Finset (Fin n)) → 𝒳 → ℝ}
    (hπ : ∀ θ, 0 ≤ π θ) (hp : ∀ θ x, 0 ≤ p θ x)
    (ΘS : Finset (Finpartition (Finset.univ : Finset (Fin n))))
    (k : ℕ) (D : 𝒳 → Set (Finpartition (Finset.univ : Finset (Fin n))))
    {α x_n : ℝ} (hα1 : α < 1)
    (hcred : ∀ x, 1 - α ≤ posteriorMass π p (D x) x)
    (hpost : ∀ P₀ ∈ ΘS,
      1 - x_n ≤ ∫ x, posteriorMass π p (hammingBall ΘS k P₀ : Set _) x ∂(P P₀)) :
    IsConfidenceRegion P (ΘS : Set _) (fun x ↦ enlargeSet ΘS k (D x)) (x_n / (1 - α)) := by
  rw [isConfidenceRegion_iff]
  exact ⟨fun _ _ hP ↦ hP.1, fun P₀ hP₀ ↦
    prob_mem_enlargeSet_ge_of_ball_contraction (P P₀) hπ hp ΘS hP₀ k D hα1 hcred (hpost P₀ hP₀)⟩

end Papers.arxiv_2005_01362
