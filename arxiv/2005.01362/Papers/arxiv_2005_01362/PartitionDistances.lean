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

public import Papers.arxiv_2005_01362.PairDiscrepancy

/-!
# Partition Mismatch and Hamming Distances, Pair-Discrepancy Bounds, and Block-Size Bounds

Formalizes partition distances $r_n$ and $m_n$, their equivalence, pair-discrepancy lower bounds,
and sharp block-size upper bounds on $r_n$ from `arXiv:2005.01362v1`.

## Main declarations

- `Papers.arxiv_2005_01362.labelMaxMismatch`, `Papers.arxiv_2005_01362.labelHammingDist`,
  `Papers.arxiv_2005_01362.labelVecOfEquiv`, `Papers.arxiv_2005_01362.partMaxMismatch`,
  `Papers.arxiv_2005_01362.partHammingDist`,
  `Papers.arxiv_2005_01362.partMaxMismatch_le_partHammingDist_le`,
  `Papers.arxiv_2005_01362.exists_matching_labelings_iff_partHammingDist_le`.
- `Papers.arxiv_2005_01362.card_sameToDiff_union_diffToSame_ge_of_minPartCard`,
  `Papers.arxiv_2005_01362.card_sameToDiff_union_diffToSame_ge_of_partMaxMismatch`,
  `Papers.arxiv_2005_01362.two_mul_minPartCard_mul_partHammingDist_le_three_mul_discrepancy`,
  `Papers.arxiv_2005_01362.two_mul_minClassSize_mul_partHammingDist_le_three_mul_discrepancy`.
- `Papers.arxiv_2005_01362.partMaxMismatch_le_half_of_card_le`,
  `Papers.arxiv_2005_01362.partMaxMismatch_le_half_n`,
  `Papers.arxiv_2005_01362.partMaxMismatch_le_half_maxClassSize`,
  `Papers.arxiv_2005_01362.partMaxMismatch_le_half_maxClassSize_of_isOrdered`,
  `Papers.arxiv_2005_01362.exists_partMaxMismatch_gt_half_maxClassSize`.

## Source correspondence

- `hierarchicalprior.tex`: Section 2 (Definition 2.3), Section 4 (Equation (14)), Section 4.1
  (Equation (18), line 1059), and Appendix B (Lemmas B.4, B.5, and B.7).
-/

public section

namespace Papers.arxiv_2005_01362

open Finset

/-- Representation-dependent maximum off-diagonal mismatch $r'_n(\theta', \eta')$. -/
def labelMaxMismatch {n ℓ₁ ℓ₂ : ℕ} (θ' : Fin n → Fin ℓ₁) (η' : Fin n → Fin ℓ₂) : ℕ :=
  (((Finset.univ : Finset (Fin ℓ₁ × Fin ℓ₂)).filter fun ab ↦ (ab.1 : ℕ) ≠ (ab.2 : ℕ)).sup
    fun ab ↦ #{i : Fin n | θ' i = ab.1 ∧ η' i = ab.2})

theorem labelMaxMismatch_def {n ℓ₁ ℓ₂ : ℕ} (θ' : Fin n → Fin ℓ₁) (η' : Fin n → Fin ℓ₂) :
    labelMaxMismatch θ' η' =
      (((Finset.univ : Finset (Fin ℓ₁ × Fin ℓ₂)).filter fun ab ↦ (ab.1 : ℕ) ≠ (ab.2 : ℕ)).sup
        fun ab ↦ #{i : Fin n | θ' i = ab.1 ∧ η' i = ab.2}) := by rfl

/-- Representation-dependent Hamming mismatch count $m'_n(\theta', \eta')$. -/
def labelHammingDist {n ℓ₁ ℓ₂ : ℕ} (θ' : Fin n → Fin ℓ₁) (η' : Fin n → Fin ℓ₂) : ℕ :=
  #{i : Fin n | (θ' i : ℕ) ≠ (η' i : ℕ)}

theorem labelHammingDist_def {n ℓ₁ ℓ₂ : ℕ} (θ' : Fin n → Fin ℓ₁) (η' : Fin n → Fin ℓ₂) :
    labelHammingDist θ' η' = #{i : Fin n | (θ' i : ℕ) ≠ (η' i : ℕ)} := by rfl

private lemma labelMaxMismatch_le_symm {n ℓ₁ ℓ₂ : ℕ} (θ' : Fin n → Fin ℓ₁) (η' : Fin n → Fin ℓ₂) :
    labelMaxMismatch θ' η' ≤ labelMaxMismatch η' θ' := by
  refine Finset.sup_le fun ⟨a, b⟩ hab ↦ (le_of_eq ?_).trans (Finset.le_sup
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (b, a), (Finset.mem_filter.mp hab).2.symm⟩))
  congr 1; ext i; simp [and_comm]

theorem labelMaxMismatch_comm {n ℓ₁ ℓ₂ : ℕ} (θ' : Fin n → Fin ℓ₁) (η' : Fin n → Fin ℓ₂) :
    labelMaxMismatch θ' η' = labelMaxMismatch η' θ' :=
  le_antisymm (labelMaxMismatch_le_symm θ' η') (labelMaxMismatch_le_symm η' θ')

theorem labelHammingDist_comm {n ℓ₁ ℓ₂ : ℕ} (θ' : Fin n → Fin ℓ₁) (η' : Fin n → Fin ℓ₂) :
    labelHammingDist θ' η' = labelHammingDist η' θ' := by
  simp only [labelHammingDist_def]; congr 1; ext i; simp [ne_comm]

theorem labelMaxMismatch_le_labelHammingDist {n ℓ₁ ℓ₂ : ℕ}
    (θ' : Fin n → Fin ℓ₁) (η' : Fin n → Fin ℓ₂) :
    labelMaxMismatch θ' η' ≤ labelHammingDist θ' η' :=
  Finset.sup_le fun ⟨_, _⟩ hab ↦ Finset.card_le_card fun i hi ↦ by
    rw [Finset.mem_filter] at hi hab ⊢; exact ⟨Finset.mem_univ i, hi.2.1 ▸ hi.2.2 ▸ hab.2⟩

theorem labelHammingDist_le_mul_labelMaxMismatch {n ℓ₁ ℓ₂ : ℕ}
    (θ' : Fin n → Fin ℓ₁) (η' : Fin n → Fin ℓ₂) :
    labelHammingDist θ' η' ≤
      ((Finset.univ : Finset (Fin ℓ₁ × Fin ℓ₂)).filter fun ab ↦ (ab.1 : ℕ) ≠ (ab.2 : ℕ)).card *
        labelMaxMismatch θ' η' := by
  let S := (Finset.univ : Finset (Fin ℓ₁ × Fin ℓ₂)).filter fun ab ↦ (ab.1 : ℕ) ≠ (ab.2 : ℕ)
  refine (Finset.card_le_card (t := S.biUnion fun ab ↦ univ.filter fun i ↦
      θ' i = ab.1 ∧ η' i = ab.2) fun i hi ↦ mem_biUnion.mpr ⟨(θ' i, η' i),
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩, mem_filter.mpr ⟨mem_univ _, rfl, rfl⟩⟩
    ).trans (Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun ab hab ↦
      Finset.le_sup (f := fun ab ↦ #{i : Fin n | θ' i = ab.1 ∧ η' i = ab.2}) hab).trans_eq ?_))
  rw [Finset.sum_const, smul_eq_mul]; rfl

private lemma finpartition_eq_of_part_eq_iff {n : ℕ} {P Q : Finpartition (univ : Finset (Fin n))}
    (h : ∀ i j : Fin n, P.part i = P.part j ↔ Q.part i = Q.part j) : P = Q := by
  have hp : ∀ i : Fin n, P.part i = Q.part i := fun i ↦ Finset.ext fun j ↦
    ⟨fun hj ↦ (h i j).mp (P.part_eq_of_mem (P.part_mem.2 (mem_univ i)) hj).symm ▸
        Q.mem_part (mem_univ j),
     fun hj ↦ (h i j).mpr (Q.part_eq_of_mem (Q.part_mem.2 (mem_univ i)) hj).symm ▸
        P.mem_part (mem_univ j)⟩
  have hsub : ∀ {R T : Finpartition (univ : Finset (Fin n))},
      (∀ i, R.part i = T.part i) → R.parts ⊆ T.parts := fun {R T} hr S hS ↦
    let ⟨i, hi⟩ := R.nonempty_of_mem_parts hS
    (R.part_eq_of_mem hS hi).symm.trans (hr i) ▸ T.part_mem.2 (mem_univ i)
  exact Finpartition.ext (Subset.antisymm (hsub hp) (hsub fun i ↦ (hp i).symm))

/-- Surjective class assignment `Fin n → Fin #P.parts` induced by `σ : P.parts ≃ Fin #P.parts`. -/
def labelVecOfEquiv {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (σ : P.parts ≃ Fin P.parts.card) (i : Fin n) : Fin P.parts.card :=
  σ ⟨P.part i, P.part_mem.2 (Finset.mem_univ i)⟩

theorem surjective_labelVecOfEquiv {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (σ : P.parts ≃ Fin P.parts.card) : Function.Surjective (labelVecOfEquiv P σ) := fun a ↦
  let ⟨i, hi⟩ := P.nonempty_of_mem_parts (σ.symm a).2
  ⟨i, (congrArg σ (Subtype.ext (P.part_eq_of_mem (σ.symm a).2 hi))).trans (σ.apply_symm_apply a)⟩

theorem finpartitionOfLabelVec_labelVecOfEquiv {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (σ : P.parts ≃ Fin P.parts.card) :
    finpartitionOfLabelVec (labelVecOfEquiv P σ) = P :=
  finpartition_eq_of_part_eq_iff fun i j ↦ by
    rw [part_finpartitionOfLabelVec_eq_iff]; simp [labelVecOfEquiv, σ.apply_eq_iff_eq]

theorem exists_equiv_of_surjective_labelVec {n ℓ : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) {θ' : Fin n → Fin ℓ}
    (hsurj : Function.Surjective θ') (hP : finpartitionOfLabelVec θ' = P) :
    P.parts.card = ℓ ∧ ∃ σ : P.parts ≃ Fin P.parts.card,
      ∀ i : Fin n, (labelVecOfEquiv P σ i : ℕ) = (θ' i : ℕ) := by
  have hcard : P.parts.card = ℓ := hP ▸ card_parts_finpartitionOfLabelVec_of_surjective hsurj
  subst hcard
  let σ₀ : P.parts ≃ Fin P.parts.card := Fintype.equivFinOfCardEq (Fintype.card_coe P.parts)
  obtain ⟨π, hπ⟩ := labelSetoid_iff.mp ((finpartitionOfLabelVec_eq_iff_labelSetoid hsurj
    (surjective_labelVecOfEquiv P σ₀)).mp
    (hP.trans (finpartitionOfLabelVec_labelVecOfEquiv P σ₀).symm))
  exact ⟨rfl, σ₀.trans π, fun i ↦ congrArg Fin.val (hπ i).symm⟩

private lemma numberingPairs_nonempty {n : ℕ} (P Q : Finpartition (univ : Finset (Fin n))) :
    (Finset.univ : Finset ((P.parts ≃ Fin P.parts.card) × (Q.parts ≃ Fin Q.parts.card))).Nonempty :=
  ⟨(Fintype.equivFinOfCardEq (Fintype.card_coe P.parts),
    Fintype.equivFinOfCardEq (Fintype.card_coe Q.parts)), Finset.mem_univ _⟩

/-- Representation-independent maximum off-diagonal mismatch distance $r_n(P, Q)$. -/
noncomputable def partMaxMismatch {n : ℕ} (P Q : Finpartition (Finset.univ : Finset (Fin n))) : ℕ :=
  Finset.univ.inf' (numberingPairs_nonempty P Q) fun e ↦
    labelMaxMismatch (labelVecOfEquiv P e.1) (labelVecOfEquiv Q e.2)

/-- Representation-independent partition Hamming distance $m_n(P, Q)$. -/
noncomputable def partHammingDist {n : ℕ} (P Q : Finpartition (Finset.univ : Finset (Fin n))) : ℕ :=
  Finset.univ.inf' (numberingPairs_nonempty P Q) fun e ↦
    labelHammingDist (labelVecOfEquiv P e.1) (labelVecOfEquiv Q e.2)

private lemma inf_numberingPairs_le_of_labelings {n ℓ₁ ℓ₂ : ℕ}
    (F : ∀ {a b}, (Fin n → Fin a) → (Fin n → Fin b) → ℕ)
    {P Q : Finpartition (univ : Finset (Fin n))} {θ' : Fin n → Fin ℓ₁} {η' : Fin n → Fin ℓ₂}
    (hθ : Function.Surjective θ') (hP : finpartitionOfLabelVec θ' = P)
    (hη : Function.Surjective η') (hQ : finpartitionOfLabelVec η' = Q) :
    (Finset.univ.inf' (numberingPairs_nonempty P Q)
      fun e ↦ F (labelVecOfEquiv P e.1) (labelVecOfEquiv Q e.2)) ≤ F θ' η' := by
  obtain ⟨hc₁, σ₁, h1⟩ := exists_equiv_of_surjective_labelVec P hθ hP
  obtain ⟨hc₂, σ₂, h2⟩ := exists_equiv_of_surjective_labelVec Q hη hQ
  subst hc₁ hc₂
  rw [← show labelVecOfEquiv P σ₁ = θ' from funext fun i ↦ Fin.ext (h1 i),
    ← show labelVecOfEquiv Q σ₂ = η' from funext fun i ↦ Fin.ext (h2 i)]
  exact Finset.inf'_le (f := fun e : (P.parts ≃ Fin P.parts.card) × (Q.parts ≃ Fin Q.parts.card) ↦
    F (labelVecOfEquiv P e.1) (labelVecOfEquiv Q e.2)) (Finset.mem_univ (σ₁, σ₂))

theorem partMaxMismatch_le_of_labelings {n ℓ₁ ℓ₂ : ℕ}
    {P Q : Finpartition (Finset.univ : Finset (Fin n))} {θ' : Fin n → Fin ℓ₁} {η' : Fin n → Fin ℓ₂}
    (hθ : Function.Surjective θ') (hP : finpartitionOfLabelVec θ' = P)
    (hη : Function.Surjective η') (hQ : finpartitionOfLabelVec η' = Q) :
    partMaxMismatch P Q ≤ labelMaxMismatch θ' η' :=
  inf_numberingPairs_le_of_labelings labelMaxMismatch hθ hP hη hQ

theorem partHammingDist_le_of_labelings {n ℓ₁ ℓ₂ : ℕ}
    {P Q : Finpartition (Finset.univ : Finset (Fin n))} {θ' : Fin n → Fin ℓ₁} {η' : Fin n → Fin ℓ₂}
    (hθ : Function.Surjective θ') (hP : finpartitionOfLabelVec θ' = P)
    (hη : Function.Surjective η') (hQ : finpartitionOfLabelVec η' = Q) :
    partHammingDist P Q ≤ labelHammingDist θ' η' :=
  inf_numberingPairs_le_of_labelings labelHammingDist hθ hP hη hQ

private lemma exists_labelings_inf_numberingPairs_eq {n : ℕ}
    (F : ∀ {a b}, (Fin n → Fin a) → (Fin n → Fin b) → ℕ)
    (P Q : Finpartition (univ : Finset (Fin n))) :
    ∃ (θ' : Fin n → Fin P.parts.card) (η' : Fin n → Fin Q.parts.card),
      Function.Surjective θ' ∧ finpartitionOfLabelVec θ' = P ∧
      Function.Surjective η' ∧ finpartitionOfLabelVec η' = Q ∧
      F θ' η' = Finset.univ.inf' (numberingPairs_nonempty P Q)
        fun e ↦ F (labelVecOfEquiv P e.1) (labelVecOfEquiv Q e.2) := by
  obtain ⟨⟨σ₁, σ₂⟩, _, hmin⟩ := Finset.exists_mem_eq_inf' (numberingPairs_nonempty P Q) fun e ↦
    F (labelVecOfEquiv P e.1) (labelVecOfEquiv Q e.2)
  exact ⟨labelVecOfEquiv P σ₁, labelVecOfEquiv Q σ₂, surjective_labelVecOfEquiv P σ₁,
    finpartitionOfLabelVec_labelVecOfEquiv P σ₁, surjective_labelVecOfEquiv Q σ₂,
    finpartitionOfLabelVec_labelVecOfEquiv Q σ₂, hmin.symm⟩

theorem exists_labelings_partMaxMismatch_eq {n : ℕ}
    (P Q : Finpartition (Finset.univ : Finset (Fin n))) :
    ∃ (θ' : Fin n → Fin P.parts.card) (η' : Fin n → Fin Q.parts.card),
      Function.Surjective θ' ∧ finpartitionOfLabelVec θ' = P ∧
      Function.Surjective η' ∧ finpartitionOfLabelVec η' = Q ∧
      labelMaxMismatch θ' η' = partMaxMismatch P Q :=
  exists_labelings_inf_numberingPairs_eq labelMaxMismatch P Q

theorem exists_labelings_partHammingDist_eq {n : ℕ}
    (P Q : Finpartition (Finset.univ : Finset (Fin n))) :
    ∃ (θ' : Fin n → Fin P.parts.card) (η' : Fin n → Fin Q.parts.card),
      Function.Surjective θ' ∧ finpartitionOfLabelVec θ' = P ∧
      Function.Surjective η' ∧ finpartitionOfLabelVec η' = Q ∧
      labelHammingDist θ' η' = partHammingDist P Q :=
  exists_labelings_inf_numberingPairs_eq labelHammingDist P Q

private lemma finpartitionOfLabelVec_cast {n k ℓ : ℕ} (hk : k = ℓ) (v : Fin n → Fin k) :
    finpartitionOfLabelVec (fun i ↦ Fin.cast hk (v i)) = finpartitionOfLabelVec v := by
  subst hk; rfl

private lemma labelMaxMismatch_cast {n k₁ k₂ ℓ₁ ℓ₂ : ℕ} (h₁ : k₁ = ℓ₁) (h₂ : k₂ = ℓ₂)
    (u : Fin n → Fin k₁) (v : Fin n → Fin k₂) :
    labelMaxMismatch (fun i ↦ Fin.cast h₁ (u i)) (fun i ↦ Fin.cast h₂ (v i)) =
      labelMaxMismatch u v := by subst h₁ h₂; rfl

private lemma exists_fin_labelings_partHammingDist_eq {n ℓ : ℕ}
    {P Q : Finpartition (univ : Finset (Fin n))} (hP : P.parts.card = ℓ) (hQ : Q.parts.card = ℓ) :
    ∃ (θ' η' : Fin n → Fin ℓ), Function.Surjective θ' ∧ finpartitionOfLabelVec θ' = P ∧
      Function.Surjective η' ∧ finpartitionOfLabelVec η' = Q ∧
      labelHammingDist θ' η' = partHammingDist P Q := by
  obtain ⟨θ₁, η₁, hθ₁, hP₁, hη₁, hQ₁, heq⟩ := exists_labelings_partHammingDist_eq P Q
  exact ⟨fun i ↦ Fin.cast hP (θ₁ i), fun i ↦ Fin.cast hQ (η₁ i),
    (Fin.castOrderIso hP).toEquiv.surjective.comp hθ₁, (finpartitionOfLabelVec_cast hP θ₁).trans
    hP₁, (Fin.castOrderIso hQ).toEquiv.surjective.comp hη₁,
    (finpartitionOfLabelVec_cast hQ η₁).trans hQ₁, heq⟩

private lemma partMaxMismatch_le_partHammingDist {n : ℕ}
    (P Q : Finpartition (univ : Finset (Fin n))) : partMaxMismatch P Q ≤ partHammingDist P Q :=
  let ⟨θ', η', hθ, hP, hη, hQ, heq⟩ := exists_labelings_partHammingDist_eq P Q
  (partMaxMismatch_le_of_labelings hθ hP hη hQ).trans
    ((labelMaxMismatch_le_labelHammingDist θ' η').trans_eq heq)

theorem partMaxMismatch_comm {n : ℕ} (P Q : Finpartition (Finset.univ : Finset (Fin n))) :
    partMaxMismatch P Q = partMaxMismatch Q P :=
  have h (R T : Finpartition (univ : Finset (Fin n))) : partMaxMismatch R T ≤ partMaxMismatch T R :=
    let ⟨η', θ', hη, hT, hθ, hR, heq⟩ := exists_labelings_partMaxMismatch_eq T R
    heq ▸ labelMaxMismatch_comm η' θ' ▸ partMaxMismatch_le_of_labelings hθ hR hη hT
  le_antisymm (h P Q) (h Q P)

theorem partHammingDist_comm {n : ℕ} (P Q : Finpartition (Finset.univ : Finset (Fin n))) :
    partHammingDist P Q = partHammingDist Q P :=
  have h (R T : Finpartition (univ : Finset (Fin n))) : partHammingDist R T ≤ partHammingDist T R :=
    let ⟨η', θ', hη, hT, hθ, hR, heq⟩ := exists_labelings_partHammingDist_eq T R
    heq ▸ labelHammingDist_comm η' θ' ▸ partHammingDist_le_of_labelings hθ hR hη hT
  le_antisymm (h P Q) (h Q P)

@[simp] theorem partHammingDist_self {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    partHammingDist P P = 0 := by
  let σ : P.parts ≃ Fin P.parts.card := Fintype.equivFinOfCardEq (Fintype.card_coe P.parts)
  have hle := partHammingDist_le_of_labelings (surjective_labelVecOfEquiv P σ)
    (finpartitionOfLabelVec_labelVecOfEquiv P σ) (surjective_labelVecOfEquiv P σ)
    (finpartitionOfLabelVec_labelVecOfEquiv P σ)
  exact Nat.eq_zero_of_le_zero ((by simp [labelHammingDist_def] :
    labelHammingDist (labelVecOfEquiv P σ) (labelVecOfEquiv P σ) = 0) ▸ hle)

@[simp] theorem partMaxMismatch_self {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    partMaxMismatch P P = 0 :=
  Nat.eq_zero_of_le_zero <|
    (partMaxMismatch_le_partHammingDist P P).trans_eq (partHammingDist_self P)

@[simp] theorem partMaxMismatch_eq_zero_iff {n : ℕ}
    {P Q : Finpartition (Finset.univ : Finset (Fin n))} : partMaxMismatch P Q = 0 ↔ P = Q := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ partMaxMismatch_self P⟩
  obtain ⟨θ', η', _, hP, _, hQ, heq⟩ := exists_labelings_partMaxMismatch_eq P Q
  rw [h0, labelMaxMismatch_def, show (0 : ℕ) = ⊥ from rfl, Finset.sup_eq_bot_iff] at heq
  have hpt (i : Fin n) : (θ' i : ℕ) = (η' i : ℕ) := by
    by_contra hne; have hz := heq (θ' i, η' i) (mem_filter.mpr ⟨mem_univ _, hne⟩)
    rw [show (⊥ : ℕ) = 0 from rfl, card_eq_zero, filter_eq_empty_iff] at hz
    exact hz (mem_univ i) ⟨rfl, rfl⟩
  exact hP ▸ hQ ▸ finpartition_eq_of_part_eq_iff fun i j ↦ by
    simp [part_finpartitionOfLabelVec_eq_iff, Fin.ext_iff, hpt i, hpt j]

@[simp] theorem partHammingDist_eq_zero_iff {n : ℕ}
    {P Q : Finpartition (Finset.univ : Finset (Fin n))} : partHammingDist P Q = 0 ↔ P = Q :=
  ⟨fun h0 ↦ partMaxMismatch_eq_zero_iff.mp (Nat.eq_zero_of_le_zero
    ((partMaxMismatch_le_partHammingDist P Q).trans_eq h0)), fun h ↦ h ▸ partHammingDist_self P⟩

/-- `partHammingDist P Q` never exceeds `n`. -/
theorem partHammingDist_le_n {n : ℕ} (P Q : Finpartition (Finset.univ : Finset (Fin n))) :
    partHammingDist P Q ≤ n :=
  let ⟨_, _, _, _, _, _, heq⟩ := exists_labelings_partHammingDist_eq P Q
  heq ▸ (Finset.card_filter_le _ _).trans_eq (by simp)

/-- Equivalence bounds $r_n(P, Q) \le m_n(P, Q) \le \ell(\ell - 1) r_n(P, Q)$ for $\ell$-block
partitions $P$ and $Q$. -/
theorem partMaxMismatch_le_partHammingDist_le {n ℓ : ℕ}
    {P Q : Finpartition (Finset.univ : Finset (Fin n))}
    (hP : P.parts.card = ℓ) (hQ : Q.parts.card = ℓ) :
    partMaxMismatch P Q ≤ partHammingDist P Q ∧
      partHammingDist P Q ≤ ℓ * (ℓ - 1) * partMaxMismatch P Q := by
  refine ⟨partMaxMismatch_le_partHammingDist P Q, ?_⟩
  obtain ⟨θ₁, η₁, hθ₁, hP₁, hη₁, hQ₁, heq⟩ := exists_labelings_partMaxMismatch_eq P Q
  let θ' : Fin n → Fin ℓ := fun i ↦ Fin.cast hP (θ₁ i)
  let η' : Fin n → Fin ℓ := fun i ↦ Fin.cast hQ (η₁ i)
  have hoff : ((Finset.univ : Finset (Fin ℓ × Fin ℓ)).filter fun ab ↦ (ab.1 : ℕ) ≠ (ab.2 : ℕ)) =
      (Finset.univ : Finset (Fin ℓ)).offDiag := by ext ⟨a, b⟩; simp [Fin.ext_iff]
  refine (partHammingDist_le_of_labelings ((Fin.castOrderIso hP).toEquiv.surjective.comp hθ₁)
    ((finpartitionOfLabelVec_cast hP θ₁).trans hP₁)
    ((Fin.castOrderIso hQ).toEquiv.surjective.comp hη₁)
    ((finpartitionOfLabelVec_cast hQ η₁).trans hQ₁)).trans
    ((labelHammingDist_le_mul_labelMaxMismatch θ' η').trans_eq ?_)
  rw [(labelMaxMismatch_cast hP hQ θ₁ η₁).trans heq, hoff, Finset.offDiag_card, Finset.card_univ,
    Fintype.card_fin, Nat.mul_sub_left_distrib, mul_one]

private lemma card_matching_add_labelHammingDist {n ℓ : ℕ} (η' θ₀' : Fin n → Fin ℓ) :
    #{i : Fin n | η' i = θ₀' i} + labelHammingDist η' θ₀' = n := by
  rw [labelHammingDist_def, show (univ.filter fun i : Fin n ↦ (η' i : ℕ) ≠ (θ₀' i : ℕ)) =
    univ \ univ.filter (fun i : Fin n ↦ η' i = θ₀' i) by ext i; simp [Fin.ext_iff],
    card_sdiff, inter_eq_left.mpr (filter_subset _ _), card_univ, Fintype.card_fin]
  have hle : #{i : Fin n | η' i = θ₀' i} ≤ n := (card_filter_le _ _).trans_eq (by simp)
  omega

/-- Existence of surjective `ℓ`-labelings of `P₀` and `P` agreeing on at least `s ≤ n` vertices is
equivalent to `partHammingDist P P₀ ≤ n - s`. -/
theorem exists_matching_labelings_iff_partHammingDist_le {n ℓ s : ℕ}
    {P₀ P : Finpartition (Finset.univ : Finset (Fin n))}
    (hP₀ : P₀.parts.card = ℓ) (hP : P.parts.card = ℓ) (hs : s ≤ n) :
    (∃ (θ₀' η' : Fin n → Fin ℓ), Function.Surjective θ₀' ∧ finpartitionOfLabelVec θ₀' = P₀ ∧
      Function.Surjective η' ∧ finpartitionOfLabelVec η' = P ∧
      s ≤ #{i : Fin n | η' i = θ₀' i}) ↔ partHammingDist P P₀ ≤ n - s := by
  refine ⟨fun ⟨θ₀', η', hθ₀, hP₀', hη, hP', _⟩ ↦ ?_, fun hd ↦ ?_⟩
  · have := partHammingDist_le_of_labelings hη hP' hθ₀ hP₀'
    have := card_matching_add_labelHammingDist η' θ₀'; omega
  · obtain ⟨η', θ₀', hη, hP', hθ₀, hP₀', _⟩ := exists_fin_labelings_partHammingDist_eq hP hP₀
    have := card_matching_add_labelHammingDist η' θ₀'; exact ⟨θ₀', η', hθ₀, hP₀', hη, hP', by omega⟩

private lemma card_fiber_ge_of_minPartCard {n ℓ mMin : ℕ}
    {P : Finpartition (univ : Finset (Fin n))} {θ' : Fin n → Fin ℓ}
    (hθ : Function.Surjective θ') (hP : finpartitionOfLabelVec θ' = P)
    (hm : ∀ C ∈ P.parts, mMin ≤ C.card) (a : Fin ℓ) : mMin ≤ #{i : Fin n | θ' i = a} :=
  hm _ (hP ▸ parts_finpartitionOfLabelVec θ' ▸
    Finset.mem_image.mpr ⟨a, Finset.image_univ_of_surjective hθ ▸ Finset.mem_univ a, rfl⟩)

private lemma sum_joint_label_fibers {n ℓ₁ ℓ₂ : ℕ} (θ₀' : Fin n → Fin ℓ₁) (η' : Fin n → Fin ℓ₂)
    (g : Fin ℓ₁ → Fin ℓ₂ → ℕ) : ∑ i : Fin n, g (θ₀' i) (η' i) =
      ∑ a : Fin ℓ₁, ∑ b : Fin ℓ₂, #{i : Fin n | θ₀' i = a ∧ η' i = b} * g a b := by
  simp_rw [show ∀ i : Fin n, g (θ₀' i) (η' i) =
    ∑ a, ∑ b, if θ₀' i = a ∧ η' i = b then g a b else 0 from fun _ ↦ by simp [ite_and]]
  rw [sum_comm]; refine sum_congr rfl fun _ _ ↦ (sum_comm.trans <| sum_congr rfl fun _ _ ↦ ?_)
  rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]

private lemma sum_joint_card_eq_fiber_card {n ℓ₁ ℓ₂ : ℕ}
    (θ₀' : Fin n → Fin ℓ₁) (η' : Fin n → Fin ℓ₂) (a : Fin ℓ₁) :
    ∑ b : Fin ℓ₂, #{i : Fin n | θ₀' i = a ∧ η' i = b} = #{i : Fin n | θ₀' i = a} := by
  rw [Finset.card_filter, sum_joint_label_fibers θ₀' η' (fun a' _ ↦ if a' = a then 1 else 0),
    Fintype.sum_eq_single a (fun a' ha' ↦ by simp [ha'])]; simp

private lemma two_mul_card_sameToDiffPairs_eq_fiber_sum {n ℓ₁ ℓ₂ : ℕ}
    {P₀ P : Finpartition (univ : Finset (Fin n))} {θ₀' : Fin n → Fin ℓ₁} {η' : Fin n → Fin ℓ₂}
    (hP₀ : finpartitionOfLabelVec θ₀' = P₀) (hP : finpartitionOfLabelVec η' = P) :
    2 * (sameToDiffPairs P₀ P).card = ∑ a : Fin ℓ₁, ∑ b : Fin ℓ₂,
      #{i : Fin n | θ₀' i = a ∧ η' i = b} *
        (#{i : Fin n | θ₀' i = a} - #{i : Fin n | θ₀' i = a ∧ η' i = b}) := by
  let OP := (univ : Finset (Fin n × Fin n)).filter fun ij ↦ θ₀' ij.1 = θ₀' ij.2 ∧ η' ij.1 ≠ η' ij.2
  have hmaps : ∀ ij ∈ OP, s(ij.1, ij.2) ∈ sameToDiffPairs P₀ P := fun ⟨i, j⟩ hij ↦ by
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hij).2
    exact mem_sameToDiffPairs_iff.mpr ⟨fun h ↦ h2 (congrArg η' h),
      hP₀ ▸ (part_finpartitionOfLabelVec_eq_iff θ₀' i j).mpr h1,
      hP ▸ (part_finpartitionOfLabelVec_eq_iff η' i j).not.mpr h2⟩
  have hOP : OP.card = 2 * (sameToDiffPairs P₀ P).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl (g := fun _ ↦ 2) fun e he ↦ by
      induction e using Sym2.ind with | _ u v =>
      obtain ⟨huv, h0, h1⟩ := mem_sameToDiffPairs_iff.mp he
      have h0' : θ₀' u = θ₀' v := (part_finpartitionOfLabelVec_eq_iff θ₀' u v).mp (hP₀.symm ▸ h0)
      have h1' : η' u ≠ η' v := (part_finpartitionOfLabelVec_eq_iff η' u v).not.mp (hP.symm ▸ h1)
      rw [show (OP.filter fun ij ↦ s(ij.1, ij.2) = s(u, v)) = {(u, v), (v, u)} by
        ext ⟨i, j⟩; simp only [OP, mem_filter, mem_univ, true_and, Sym2.eq_iff, mem_insert,
          mem_singleton, Prod.mk.injEq]
        exact ⟨fun h ↦ h.2, fun h ↦ h.elim (fun ⟨rfl, rfl⟩ ↦ ⟨⟨h0', h1'⟩, Or.inl ⟨rfl, rfl⟩⟩)
          (fun ⟨rfl, rfl⟩ ↦ ⟨⟨h0'.symm, h1'.symm⟩, Or.inr ⟨rfl, rfl⟩⟩)⟩]
      exact Finset.card_pair fun h ↦ huv (Prod.mk.inj h).1, sum_const, smul_eq_mul, mul_comm]
  rw [← hOP, Finset.card_filter]
  change (∑ ij : Fin n × Fin n, if θ₀' ij.1 = θ₀' ij.2 ∧ η' ij.1 ≠ η' ij.2 then 1 else 0) = _
  rw [Fintype.sum_prod_type]
  simp_rw [show ∀ i : Fin n, (∑ j : Fin n, if θ₀' i = θ₀' j ∧ η' i ≠ η' j then 1 else 0) =
      #{j : Fin n | θ₀' j = θ₀' i} - #{j : Fin n | θ₀' j = θ₀' i ∧ η' j = η' i} from fun i ↦ by
    rw [← card_filter, show (univ.filter fun j : Fin n ↦ θ₀' i = θ₀' j ∧ η' i ≠ η' j) =
      (univ.filter fun j ↦ θ₀' j = θ₀' i) \ (univ.filter fun j ↦ θ₀' j = θ₀' i ∧ η' j = η' i) by
      ext j; simp only [mem_sdiff, mem_filter, mem_univ, true_and, ne_eq, not_and]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, fun _ ↦ mt Eq.symm h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1.symm, mt Eq.symm (h2 h1)⟩⟩,
      card_sdiff, inter_eq_left.mpr fun j hj ↦ mem_filter.mpr ⟨mem_univ j, (mem_filter.mp hj).2.1⟩]]
  exact sum_joint_label_fibers θ₀' η'
    (fun a b ↦ #{j : Fin n | θ₀' j = a} - #{j : Fin n | θ₀' j = a ∧ η' j = b})

private lemma mul_sub_partMaxMismatch_le_card_sameToDiffPairs {n mMin : ℕ}
    {P₀ P : Finpartition (univ : Finset (Fin n))} (hP₀ : ∀ C ∈ P₀.parts, mMin ≤ C.card) :
    partMaxMismatch P₀ P * (mMin - partMaxMismatch P₀ P) ≤ (sameToDiffPairs P₀ P).card := by
  rcases Nat.eq_zero_or_pos (partMaxMismatch P₀ P) with hr0 | hrpos
  · simp [hr0]
  · obtain ⟨θ₀', η', hθ₀, hP₀', _, hP', heq⟩ := exists_labelings_partMaxMismatch_eq P₀ P
    let r := partMaxMismatch P₀ P
    let S := (univ : Finset (Fin P₀.parts.card × Fin P.parts.card)).filter
      fun ab ↦ (ab.1 : ℕ) ≠ (ab.2 : ℕ)
    have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hEmp ↦ by
      have : partMaxMismatch P₀ P = 0 := by rw [← heq, labelMaxMismatch_def]; simp [S, hEmp]
      omega
    obtain ⟨⟨s, t⟩, _, hstMax⟩ := Finset.exists_mem_eq_sup' (α := ℕ) hSne
      fun ab ↦ #{i : Fin n | θ₀' i = ab.1 ∧ η' i = ab.2}
    let x : Fin P₀.parts.card → Fin P.parts.card → ℕ :=
      fun a b ↦ #{i : Fin n | θ₀' i = a ∧ η' i = b}
    let α : Fin P₀.parts.card → ℕ := fun a ↦ #{i : Fin n | θ₀' i = a}
    have hxst : x s t = r := hstMax.symm.trans
      ((Finset.sup'_eq_sup hSne fun ab ↦ #{i : Fin n | θ₀' i = ab.1 ∧ η' i = ab.2}).trans heq)
    have hαs : mMin ≤ α s := card_fiber_ge_of_minPartCard hθ₀ hP₀' hP₀ s
    have hsum_s : x s t + ∑ b ∈ univ.erase t, x s b = α s := by
      have h := sum_joint_card_eq_fiber_card θ₀' η' s; rwa [← add_sum_erase _ _ (mem_univ t)] at h
    have hrest : (α s - r) * r ≤ ∑ b ∈ univ.erase t, x s b * (α s - x s b) := by
      rw [show α s - r = ∑ b ∈ univ.erase t, x s b by omega, Finset.sum_mul]
      refine Finset.sum_le_sum fun b hb ↦ Nat.mul_le_mul_left (x s b) ?_
      have := Finset.single_le_sum (f := fun c ↦ x s c) (fun _ _ ↦ Nat.zero_le _) hb; omega
    refine Nat.le_of_mul_le_mul_left (c := 2) ?_ zero_lt_two
    rw [two_mul_card_sameToDiffPairs_eq_fiber_sum hP₀' hP']
    refine (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left r (Nat.sub_le_sub_right hαs r))).trans <|
      (show 2 * (r * (α s - r)) = x s t * (α s - x s t) + (α s - r) * r by rw [hxst]; ring).trans_le
      ((Nat.add_le_add_left hrest _).trans ((add_sum_erase univ (fun b ↦ x s b * (α s - x s b))
        (mem_univ t)).trans_le (single_le_sum (f := fun a ↦ ∑ b, x a b * (α a - x a b))
          (fun _ _ ↦ Nat.zero_le _) (mem_univ s))))

/-- Pair-discrepancy lower bound via $r_n(P_0, P)$: if every block of $P_0$ and $P$ has size at
least $m_{\min}$, then $2 r_n(P_0, P) (m_{\min} - r_n(P_0, P)) \le |D_{1,n} \cup D_{2,n}|$. -/
theorem card_sameToDiff_union_diffToSame_ge_of_minPartCard {n : ℕ}
    {P₀ P : Finpartition (Finset.univ : Finset (Fin n))} {mMin : ℕ}
    (hP₀ : ∀ C ∈ P₀.parts, mMin ≤ C.card) (hP : ∀ C ∈ P.parts, mMin ≤ C.card) :
    2 * partMaxMismatch P₀ P * (mMin - partMaxMismatch P₀ P) ≤
      (sameToDiffPairs P₀ P ∪ diffToSamePairs P₀ P).card := by
  have h2 := mul_sub_partMaxMismatch_le_card_sameToDiffPairs (P := P₀) hP
  rw [partMaxMismatch_comm P P₀, sameToDiffPairs_swap P₀ P] at h2
  rw [Finset.card_union_of_disjoint (disjoint_sameToDiffPairs_diffToSamePairs P₀ P),
    two_mul, add_mul]
  exact add_le_add (mul_sub_partMaxMismatch_le_card_sameToDiffPairs hP₀) h2

/-- Specialization of `card_sameToDiff_union_diffToSame_ge_of_minPartCard` to $P_0, P \in
\Theta_{n,\ell_0}$. -/
theorem card_sameToDiff_union_diffToSame_ge_of_partMaxMismatch {n : ℕ}
    {M : ∀ ℓ, Finset (Fin ℓ → ℕ)} (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m)
    {ℓ₀ : ℕ} (h₀ : ℓ₀ ∈ activeLevels n M) {P₀ P : Finpartition (Finset.univ : Finset (Fin n))}
    (hP₀ : P₀ ∈ thetaAtLevel n M ℓ₀) (hP : P ∈ thetaAtLevel n M ℓ₀) :
    2 * partMaxMismatch P₀ P * (minClassSize M ℓ₀ h₀ - partMaxMismatch P₀ P) ≤
      (sameToDiffPairs P₀ P ∪ diffToSamePairs P₀ P).card :=
  card_sameToDiff_union_diffToSame_ge_of_minPartCard
    (fun _ hC ↦ (card_part_mem_Icc_of_mem_thetaAtLevel hM h₀ hP₀ hC).1)
    (fun _ hC ↦ (card_part_mem_Icc_of_mem_thetaAtLevel hM h₀ hP hC).1)

private lemma sum_offDiag_univ {ℓ : ℕ} (f : Fin ℓ × Fin ℓ → ℕ) :
    ∑ ab ∈ (univ : Finset (Fin ℓ)).offDiag, f ab = ∑ a : Fin ℓ, ∑ b ∈ univ.erase a, f (a, b) := by
  rw [show (univ : Finset (Fin ℓ)).offDiag =
    (univ : Finset (Fin ℓ × Fin ℓ)).filter fun ab ↦ ab.1 ≠ ab.2 by ext ⟨a, b⟩; simp,
    sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← add_sum_erase _ _ (mem_univ a)]; simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
  exact Finset.sum_congr rfl fun b hb ↦ by simp [(mem_erase.mp hb).1.symm]

private lemma two_mul_card_sameToDiffPairs_eq_offDiag_sum {n ℓ : ℕ}
    {P₀ P : Finpartition (univ : Finset (Fin n))} {θ₀' η' : Fin n → Fin ℓ}
    (hP₀ : finpartitionOfLabelVec θ₀' = P₀) (hP : finpartitionOfLabelVec η' = P) :
    2 * (sameToDiffPairs P₀ P).card = ∑ ab ∈ (univ : Finset (Fin ℓ)).offDiag,
      #{i : Fin n | θ₀' i = ab.1 ∧ η' i = ab.2} *
        (#{i : Fin n | θ₀' i = ab.1} + #{i : Fin n | θ₀' i = ab.1 ∧ η' i = ab.1} -
          #{i : Fin n | θ₀' i = ab.1 ∧ η' i = ab.2}) := by
  rw [two_mul_card_sameToDiffPairs_eq_fiber_sum hP₀ hP, sum_offDiag_univ]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hsum := sum_joint_card_eq_fiber_card θ₀' η' a
  rw [← add_sum_erase _ _ (mem_univ a)] at hsum ⊢
  rw [show #{i : Fin n | θ₀' i = a} - #{i : Fin n | θ₀' i = a ∧ η' i = a} =
      ∑ b ∈ univ.erase a, #{i : Fin n | θ₀' i = a ∧ η' i = b} by omega, mul_sum, ← sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have : #{i : Fin n | θ₀' i = a ∧ η' i = b} ≤ #{i : Fin n | θ₀' i = a} :=
    card_le_card fun i hi ↦ mem_filter.mpr ⟨mem_univ i, (mem_filter.mp hi).2.1⟩
  dsimp only; rw [mul_comm #{i : Fin n | θ₀' i = a ∧ η' i = a}, ← Nat.mul_add]; congr 1; omega

/-- Linear lower bound on pair discrepancy via `partHammingDist`: if $P_0$ and $P$ both have $\ell$
parts of cardinality at least $m_{\min}$, then
$2 m_{\min} m_n(P_0, P) \le 3 |D_{1,n} \cup D_{2,n}|$. -/
theorem two_mul_minPartCard_mul_partHammingDist_le_three_mul_discrepancy {n ℓ mMin : ℕ}
    {P₀ P : Finpartition (Finset.univ : Finset (Fin n))}
    (hP₀_card : P₀.parts.card = ℓ) (hP_card : P.parts.card = ℓ)
    (hP₀ : ∀ C ∈ P₀.parts, mMin ≤ C.card) (hP : ∀ C ∈ P.parts, mMin ≤ C.card) :
    2 * mMin * partHammingDist P₀ P ≤
      3 * (sameToDiffPairs P₀ P ∪ diffToSamePairs P₀ P).card := by
  obtain ⟨θ₀', η', hθ₀, hP₀', hη, hP', hham⟩ :=
    exists_fin_labelings_partHammingDist_eq hP₀_card hP_card
  let x : Fin ℓ → Fin ℓ → ℕ := fun a b ↦ #{i : Fin n | θ₀' i = a ∧ η' i = b}
  let α : Fin ℓ → ℕ := fun a ↦ #{i : Fin n | θ₀' i = a}
  let β : Fin ℓ → ℕ := fun b ↦ #{i : Fin n | η' i = b}; let OD := (univ : Finset (Fin ℓ)).offDiag
  have hsum_α (a : Fin ℓ) : ∑ b : Fin ℓ, x a b = α a := sum_joint_card_eq_fiber_card θ₀' η' a
  have hcomm (b a : Fin ℓ) : #{i : Fin n | η' i = b ∧ θ₀' i = a} = x a b := by
    simp only [x, and_comm]
  have hsum_β (b : Fin ℓ) : ∑ a : Fin ℓ, x a b = β b :=
    (sum_congr rfl fun a _ ↦ (hcomm b a).symm).trans (sum_joint_card_eq_fiber_card η' θ₀' b)
  have hswap_le (a b : Fin ℓ) (hab : a ≠ b) : x a b ≤ x a a + x b b := by
    let η'' : Fin n → Fin ℓ := fun i ↦ Equiv.swap a b (η' i)
    have hP'' : finpartitionOfLabelVec η'' = P := (finpartitionOfLabelVec_eq_of_labelSetoid
      (labelSetoid_iff.mpr ⟨Equiv.swap a b, fun _ ↦ rfl⟩)).trans hP'
    have hmin_le : labelHammingDist θ₀' η' ≤ labelHammingDist θ₀' η'' :=
      hham ▸ partHammingDist_le_of_labelings hθ₀ hP₀' ((Equiv.swap a b).surjective.comp hη) hP''
    have := card_matching_add_labelHammingDist θ₀' η'
    have := card_matching_add_labelHammingDist θ₀' η''
    have hmatch_le : #{i : Fin n | θ₀' i = η'' i} ≤ #{i : Fin n | θ₀' i = η' i} := by omega
    have hdiag (ξ : Fin n → Fin ℓ) :
        #{i : Fin n | θ₀' i = ξ i} = ∑ c : Fin ℓ, #{i : Fin n | θ₀' i = c ∧ ξ i = c} := by
      rw [card_filter, sum_joint_label_fibers θ₀' ξ (fun c d ↦ if c = d then 1 else 0)]
      exact sum_congr rfl fun c _ ↦ by
        rw [Fintype.sum_eq_single c (fun d hdc ↦ by simp [Ne.symm hdc])]; simp
    have hcell (c : Fin ℓ) : #{i : Fin n | θ₀' i = c ∧ η'' i = c} = x c (Equiv.swap a b c) := by
      congr 1; ext i; simp [η'', Equiv.swap_apply_eq_iff]
    rw [hdiag η'', hdiag η'] at hmatch_le; simp_rw [hcell] at hmatch_le
    have hb_mem : b ∈ univ.erase a := mem_erase.mpr ⟨hab.symm, mem_univ b⟩
    rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ _ hb_mem,
      show ∑ c : Fin ℓ, x c c = x a a + (x b b + ∑ c ∈ (univ.erase a).erase b, x c c) by
        rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ _ hb_mem],
      Equiv.swap_apply_left, Equiv.swap_apply_right, sum_congr rfl (g := fun c ↦ x c c) fun c hc ↦
        by rw [Equiv.swap_apply_of_ne_of_ne (mem_erase.mp (mem_erase.mp hc).2).1
          (mem_erase.mp hc).1]] at hmatch_le; omega
  have hD2 : 2 * (diffToSamePairs P₀ P).card =
      ∑ ab ∈ OD, x ab.1 ab.2 * (β ab.2 + x ab.2 ab.2 - x ab.1 ab.2) := by
    rw [← sameToDiffPairs_swap P₀ P, two_mul_card_sameToDiffPairs_eq_offDiag_sum hP' hP₀']
    exact sum_bij (fun ba _ ↦ ba.swap)
      (fun ⟨b, a⟩ h ↦ mem_offDiag.mpr ⟨mem_univ a, mem_univ b, (mem_offDiag.mp h).2.2.symm⟩)
      (fun _ _ _ _ h ↦ Prod.swap_injective h) (fun ⟨a, b⟩ h ↦ ⟨(b, a),
        mem_offDiag.mpr ⟨mem_univ b, mem_univ a, (mem_offDiag.mp h).2.2.symm⟩, rfl⟩)
      fun ⟨b, a⟩ _ ↦ by dsimp only [Prod.swap, β]; rw [hcomm b a, hcomm b b]
  have hham_sum : partHammingDist P₀ P = ∑ ab ∈ OD, x ab.1 ab.2 := by
    rw [← hham, labelHammingDist_def, show (univ.filter fun i : Fin n ↦ (θ₀' i : ℕ) ≠ (η' i : ℕ)) =
      univ.filter fun i : Fin n ↦ θ₀' i ≠ η' i by ext i; simp [Fin.ext_iff], card_filter,
      sum_joint_label_fibers θ₀' η' (fun a b ↦ if a ≠ b then 1 else 0), sum_offDiag_univ]
    refine sum_congr rfl fun a _ ↦ ?_; rw [← add_sum_erase _ _ (mem_univ a)]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, mul_zero, zero_add]
    exact sum_congr rfl fun b hb ↦ by simp [(mem_erase.mp hb).1.symm, x]
  have harith : ∀ u v w p q : ℕ, mMin ≤ p → mMin ≤ q → u + w ≤ p → v + w ≤ q → w ≤ u + v →
      4 * mMin ≤ 3 * (p + u - w) + 3 * (q + v - w) := by intros; omega
  have hpt_ineq : ∀ ab ∈ OD, x ab.1 ab.2 * (4 * mMin) ≤
      3 * (x ab.1 ab.2 * (α ab.1 + x ab.1 ab.1 - x ab.1 ab.2)) +
        3 * (x ab.1 ab.2 * (β ab.2 + x ab.2 ab.2 - x ab.1 ab.2)) := fun ⟨a, b⟩ hab_mem ↦ by
    have hab : a ≠ b := (mem_offDiag.mp hab_mem).2.2
    have hα_ab : x a a + x a b ≤ α a := by
      rw [← hsum_α a, ← add_sum_erase _ _ (mem_univ a)]
      exact Nat.add_le_add_left (single_le_sum (f := fun c ↦ x a c) (fun _ _ ↦ Nat.zero_le _)
        (mem_erase.mpr ⟨hab.symm, mem_univ b⟩)) _
    have hβ_ab : x b b + x a b ≤ β b := by
      rw [← hsum_β b, ← add_sum_erase _ _ (mem_univ b)]
      exact Nat.add_le_add_left (single_le_sum (f := fun c ↦ x c b) (fun _ _ ↦ Nat.zero_le _)
        (mem_erase.mpr ⟨hab, mem_univ a⟩)) _
    exact (Nat.mul_le_mul_left (x a b) (harith _ _ _ _ _
      (card_fiber_ge_of_minPartCard hθ₀ hP₀' hP₀ a)
      (card_fiber_ge_of_minPartCard hη hP' hP b) hα_ab hβ_ab (hswap_le a b hab))).trans_eq (by ring)
  refine Nat.le_of_mul_le_mul_left (c := 2) ?_ zero_lt_two
  refine (show 2 * (2 * mMin * partHammingDist P₀ P) = ∑ ab ∈ OD, x ab.1 ab.2 * (4 * mMin) by
      rw [hham_sum, ← Finset.sum_mul]; ring).trans_le ((Finset.sum_le_sum hpt_ineq).trans_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← two_mul_card_sameToDiffPairs_eq_offDiag_sum hP₀' hP', ← hD2,
    Finset.card_union_of_disjoint (disjoint_sameToDiffPairs_diffToSamePairs P₀ P)]; ring

/-- Specialization of `two_mul_minPartCard_mul_partHammingDist_le_three_mul_discrepancy` to
partitions $P_0, P \in \Theta_{n,\ell_0}$. -/
theorem two_mul_minClassSize_mul_partHammingDist_le_three_mul_discrepancy {n : ℕ}
    {M : ∀ ℓ, Finset (Fin ℓ → ℕ)} (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m)
    {ℓ₀ : ℕ} (h₀ : ℓ₀ ∈ activeLevels n M) {P₀ P : Finpartition (Finset.univ : Finset (Fin n))}
    (hP₀ : P₀ ∈ thetaAtLevel n M ℓ₀) (hP : P ∈ thetaAtLevel n M ℓ₀) :
    2 * minClassSize M ℓ₀ h₀ * partHammingDist P₀ P ≤
      3 * (sameToDiffPairs P₀ P ∪ diffToSamePairs P₀ P).card :=
  two_mul_minPartCard_mul_partHammingDist_le_three_mul_discrepancy
    (card_parts_of_mem_thetaAtLevel hM hP₀) (card_parts_of_mem_thetaAtLevel hM hP)
    (fun _ hC ↦ (card_part_mem_Icc_of_mem_thetaAtLevel hM h₀ hP₀ hC).1)
    (fun _ hC ↦ (card_part_mem_Icc_of_mem_thetaAtLevel hM h₀ hP hC).1)

private def subtypeSubsetSumEquiv {α : Type*} [DecidableEq α] {S H : Finset α} (hHS : H ⊆ S) :
    S ≃ H ⊕ ↥(S \ H) where
  toFun x := if hx : x.1 ∈ H then Sum.inl ⟨x.1, hx⟩ else Sum.inr ⟨x.1, mem_sdiff.mpr ⟨x.2, hx⟩⟩
  invFun | Sum.inl x => ⟨x.1, hHS x.2⟩ | Sum.inr y => ⟨y.1, (mem_sdiff.mp y.2).1⟩
  left_inv x := by by_cases hx : x.1 ∈ H <;> simp [hx]
  right_inv | Sum.inl x => by simp [x.2] | Sum.inr y => by simp [(mem_sdiff.mp y.2).2]

private noncomputable def extendSubfinsetEquiv {α : Type*} [DecidableEq α] {S H : Finset α}
    (hHS : H ⊆ S) {k : ℕ} (eH : H ≃ Fin k) : S ≃ Fin S.card :=
  let hcardH : H.card = k := by rw [← Fintype.card_coe H, Fintype.card_congr eH, Fintype.card_fin]
  let hadd : k + (S \ H).card = S.card := by
    rw [← hcardH, card_sdiff, inter_eq_left.mpr hHS]; exact Nat.add_sub_of_le (card_le_card hHS)
  (subtypeSubsetSumEquiv hHS).trans ((Equiv.sumCongr eH (Fintype.equivFinOfCardEq
    (Fintype.card_coe (S \ H)))).trans (finSumFinEquiv.trans (Fin.castOrderIso hadd).toEquiv))

private lemma extendSubfinsetEquiv_val_of_mem {α : Type*} [DecidableEq α] {S H : Finset α}
    (hHS : H ⊆ S) {k : ℕ} (eH : H ≃ Fin k) (A : S) (hA : A.1 ∈ H) :
    (extendSubfinsetEquiv hHS eH A : ℕ) = (eH ⟨A.1, hA⟩ : ℕ) := by
  simp [extendSubfinsetEquiv, subtypeSubsetSumEquiv, hA]

private lemma unique_heavy_inter {n M₀ : ℕ} {Q : Finpartition (univ : Finset (Fin n))}
    {A B₁ B₂ : Finset (Fin n)} (hAM : A.card ≤ M₀) (hB1 : B₁ ∈ Q.parts) (hB2 : B₂ ∈ Q.parts)
    (h1 : M₀ < 2 * (A ∩ B₁).card) (h2 : M₀ < 2 * (A ∩ B₂).card) : B₁ = B₂ := by
  by_contra hne
  have hdisj : Disjoint (A ∩ B₁) (A ∩ B₂) := disjoint_left.mpr fun _ hx1 hx2 ↦
    disjoint_left.mp (Q.disjoint hB1 hB2 hne) (mem_inter.mp hx1).2 (mem_inter.mp hx2).2
  have := (card_union_of_disjoint hdisj).symm.trans_le
    (card_le_card (union_subset inter_subset_left inter_subset_left)); omega

/-- Uniform block-size upper bound on $r_n(P, Q)$: if every block of both $P$ and $Q$ has size at
most $M_0$, then $r_n(P, Q) \le M_0 / 2$. -/
theorem partMaxMismatch_le_half_of_card_le {n : ℕ}
    {P Q : Finpartition (Finset.univ : Finset (Fin n))} {M₀ : ℕ}
    (hP : ∀ C ∈ P.parts, C.card ≤ M₀) (hQ : ∀ D ∈ Q.parts, D.card ≤ M₀) :
    partMaxMismatch P Q ≤ M₀ / 2 := by
  classical
  let heavyP := P.parts.filter fun A ↦ ∃ B ∈ Q.parts, M₀ < 2 * (A ∩ B).card
  let heavyQ := Q.parts.filter fun B ↦ ∃ A ∈ P.parts, M₀ < 2 * (A ∩ B).card
  let toQ : heavyP → heavyQ := fun A ↦ let hex := (mem_filter.mp A.2).2
    ⟨hex.choose, mem_filter.mpr ⟨hex.choose_spec.1, A.1, (mem_filter.mp A.2).1, hex.choose_spec.2⟩⟩
  let toP : heavyQ → heavyP := fun B ↦ let hex := (mem_filter.mp B.2).2
    ⟨hex.choose, mem_filter.mpr ⟨hex.choose_spec.1, B.1, (mem_filter.mp B.2).1, hex.choose_spec.2⟩⟩
  let f : heavyP ≃ heavyQ :=
    { toFun := toQ, invFun := toP
      left_inv := fun A ↦ Subtype.ext <| by
        have hA := mem_filter.mp A.2; have hB := mem_filter.mp (toQ A).2
        exact unique_heavy_inter (hQ _ hB.1) hB.2.choose_spec.1 hA.1
          (inter_comm hB.2.choose (toQ A).1 ▸ hB.2.choose_spec.2)
          (inter_comm A.1 (toQ A).1 ▸ hA.2.choose_spec.2)
      right_inv := fun B ↦ Subtype.ext <| by
        have hB := mem_filter.mp B.2; have hA := mem_filter.mp (toP B).2
        exact unique_heavy_inter (hP _ hA.1) hA.2.choose_spec.1 hB.1
          hA.2.choose_spec.2 hB.2.choose_spec.2 }
  let eHP : heavyP ≃ Fin heavyP.card := Fintype.equivFinOfCardEq (Fintype.card_coe heavyP)
  let σ₁ : P.parts ≃ Fin P.parts.card := extendSubfinsetEquiv (filter_subset _ _) eHP
  let σ₂ : Q.parts ≃ Fin Q.parts.card := extendSubfinsetEquiv (filter_subset _ _) (f.symm.trans eHP)
  refine (partMaxMismatch_le_of_labelings (surjective_labelVecOfEquiv P σ₁)
    (finpartitionOfLabelVec_labelVecOfEquiv P σ₁) (surjective_labelVecOfEquiv Q σ₂)
    (finpartitionOfLabelVec_labelVecOfEquiv Q σ₂)).trans (Finset.sup_le fun ⟨a, b⟩ hab ↦ ?_)
  let A := σ₁.symm a; let B := σ₂.symm b
  refine (Finset.card_le_card (t := A.1 ∩ B.1) fun i hi ↦ ?_).trans ?_
  · obtain ⟨ha, hb⟩ := (mem_filter.mp hi).2
    exact mem_inter.mpr
      ⟨congrArg Subtype.val ((Equiv.eq_symm_apply σ₁).mpr ha) ▸ P.mem_part (mem_univ i),
       congrArg Subtype.val ((Equiv.eq_symm_apply σ₂).mpr hb) ▸ Q.mem_part (mem_univ i)⟩
  · have hnot : ¬ (M₀ < 2 * (A.1 ∩ B.1).card) := fun hheavy ↦ by
      have hA_hp : A.1 ∈ heavyP := mem_filter.mpr ⟨A.2, B.1, B.2, hheavy⟩
      have hB_hq : B.1 ∈ heavyQ := mem_filter.mpr ⟨B.2, A.1, A.2, hheavy⟩
      have hfAB : f ⟨A.1, hA_hp⟩ = ⟨B.1, hB_hq⟩ := Subtype.ext <|
        unique_heavy_inter (hP A.1 A.2) (mem_filter.mp (toQ ⟨A.1, hA_hp⟩).2).1 B.2
          (mem_filter.mp hA_hp).2.choose_spec.2 hheavy
      have ha_val : (a : ℕ) = (eHP ⟨A.1, hA_hp⟩ : ℕ) := (congrArg Fin.val (σ₁.apply_symm_apply a
        ).symm).trans (extendSubfinsetEquiv_val_of_mem (filter_subset _ _) eHP A hA_hp)
      have hb_val : (b : ℕ) = (eHP (f.symm ⟨B.1, hB_hq⟩) : ℕ) := (congrArg Fin.val
        (σ₂.apply_symm_apply b).symm).trans
          (extendSubfinsetEquiv_val_of_mem (filter_subset _ _) (f.symm.trans eHP) B hB_hq)
      exact (mem_filter.mp hab).2 (by rw [ha_val, hb_val, ← hfAB, f.symm_apply_apply])
    omega

/-- Global upper bound `partMaxMismatch P Q ≤ n / 2` for any two partitions of `Fin n`. -/
theorem partMaxMismatch_le_half_n {n : ℕ} (P Q : Finpartition (Finset.univ : Finset (Fin n))) :
    partMaxMismatch P Q ≤ n / 2 :=
  partMaxMismatch_le_half_of_card_le
    (fun C _ ↦ (Finset.card_le_card (Finset.subset_univ C)).trans_eq (by simp))
    (fun D _ ↦ (Finset.card_le_card (Finset.subset_univ D)).trans_eq (by simp))

/-- Same-level upper bound $r_n(P, Q) \le m_{n,\ell,\max} / 2$ for $P, Q \in \Theta_{n,\ell}$. -/
theorem partMaxMismatch_le_half_maxClassSize {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}
    (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m) {ℓ : ℕ} (hℓ : ℓ ∈ activeLevels n M)
    {P Q : Finpartition (Finset.univ : Finset (Fin n))}
    (hP : P ∈ thetaAtLevel n M ℓ) (hQ : Q ∈ thetaAtLevel n M ℓ) :
    partMaxMismatch P Q ≤ maxClassSize M ℓ hℓ / 2 :=
  partMaxMismatch_le_half_of_card_le
    (fun _ hC ↦ (card_part_mem_Icc_of_mem_thetaAtLevel hM hℓ hP hC).2)
    (fun _ hD ↦ (card_part_mem_Icc_of_mem_thetaAtLevel hM hℓ hQ hD).2)

/-- Cross-level upper bound $r_n(P, Q) \le m_{n,\ell,\max} / 2$ for $\ell \le \ell'$,
$P \in \Theta_{n,\ell}$, and $Q \in \Theta_{n,\ell'}$ under `IsOrderedBlockSizes`. -/
theorem partMaxMismatch_le_half_maxClassSize_of_isOrdered {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}
    (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m) (hord : IsOrderedBlockSizes n M)
    {ℓ ℓ' : ℕ} (hℓ : ℓ ∈ activeLevels n M) (hℓ' : ℓ' ∈ activeLevels n M) (hlel : ℓ ≤ ℓ')
    {P Q : Finpartition (Finset.univ : Finset (Fin n))}
    (hP : P ∈ thetaAtLevel n M ℓ) (hQ : Q ∈ thetaAtLevel n M ℓ') :
    partMaxMismatch P Q ≤ maxClassSize M ℓ hℓ / 2 := by
  rw [isOrderedBlockSizes_def] at hord
  refine partMaxMismatch_le_half_of_card_le
    (fun _ hC ↦ (card_part_mem_Icc_of_mem_thetaAtLevel hM hℓ hP hC).2)
    (fun D hD ↦ (card_part_mem_Icc_of_mem_thetaAtLevel hM hℓ' hQ hD).2.trans ?_)
  rcases eq_or_lt_of_le hlel with rfl | hlt
  · exact le_rfl
  · exact (hord ℓ hℓ ℓ' hℓ' hlt).trans (minClassSize_le_maxClassSize hM hℓ)

/-- Explicit counterexample at `n = 8` (`ℓ = 2 ≤ 3 = ℓ'`, `m = (4, 4)`, `m' = (1, 1, 6)`) showing
that without `IsOrderedBlockSizes`, `partMaxMismatch P Q` can strictly exceed
`maxClassSize M 2 h₂ / 2`. -/
theorem exists_partMaxMismatch_gt_half_maxClassSize :
    ∃ (M : ∀ ℓ, Finset (Fin ℓ → ℕ)) (h₂ : 2 ∈ activeLevels 8 M)
      (m : Fin 2 → ℕ) (m' : Fin 3 → ℕ) (P Q : Finpartition (Finset.univ : Finset (Fin 8))),
      3 ∈ activeLevels 8 M ∧ (∀ ℓ, ∀ v ∈ M ℓ, IsClassSizeVector 8 ℓ v) ∧
      P ∈ partTheta m ∧ Q ∈ partTheta m' ∧ P ∈ thetaAtLevel 8 M 2 ∧ Q ∈ thetaAtLevel 8 M 3 ∧
      maxClassSize M 2 h₂ = m ⟨1, by decide⟩ ∧ m ⟨1, by decide⟩ / 2 = 2 ∧
      partMaxMismatch P Q = 3 ∧ maxClassSize M 2 h₂ / 2 < partMaxMismatch P Q := by
  let m : Fin 2 → ℕ := fun _ ↦ 4; let m' : Fin 3 → ℕ := fun b ↦ if b.1 < 2 then 1 else 6
  have hm : IsClassSizeVector 8 2 m :=
    isClassSizeVector_iff.mpr ⟨fun _ ↦ by decide, fun _ _ _ ↦ le_rfl, by decide⟩
  have hm' : IsClassSizeVector 8 3 m' := isClassSizeVector_iff.mpr ⟨by decide, fun a b hab ↦ by
    change (if a.1 < 2 then 1 else 6) ≤ (if b.1 < 2 then 1 else 6)
    have : a.1 ≤ b.1 := hab; split_ifs <;> omega, by decide⟩
  let M : ∀ ℓ, Finset (Fin ℓ → ℕ) := fun ℓ ↦
    if h2 : ℓ = 2 then {h2 ▸ m} else if h3 : ℓ = 3 then {h3 ▸ m'} else ∅
  have hM (ℓ : ℕ) (v : Fin ℓ → ℕ) (hv : v ∈ M ℓ) : IsClassSizeVector 8 ℓ v := by
    dsimp only [M] at hv; split_ifs at hv with h2 h3
    · subst h2; exact (mem_singleton.mp hv) ▸ hm
    · subst h3; exact (mem_singleton.mp hv) ▸ hm'
    · exact absurd hv (notMem_empty v)
  have h₂ : 2 ∈ activeLevels 8 M := mem_activeLevels_of_nonempty (by decide) hM ⟨m, by simp [M]⟩
  have h₃ : 3 ∈ activeLevels 8 M := mem_activeLevels_of_nonempty (by decide) hM ⟨m', by simp [M]⟩
  let θ' : Fin 8 → Fin 2 := fun i ↦ if i.1 < 4 then 0 else 1
  let η' : Fin 8 → Fin 3 := fun i ↦ if i.1 = 3 then 0 else if i.1 = 7 then 1 else 2
  have hθ'_s : HasClassSizes m θ' :=
    hasClassSizes_iff.mpr ⟨1, by simp_rw [Equiv.Perm.coe_one, id_eq, classCount_def]; decide⟩
  have hη'_s : HasClassSizes m' η' :=
    hasClassSizes_iff.mpr ⟨1, by simp_rw [Equiv.Perm.coe_one, id_eq, classCount_def]; decide⟩
  let P := finpartitionOfLabelVec θ'; let Q := finpartitionOfLabelVec η'
  have hmax : maxClassSize M 2 h₂ = 4 := by
    obtain ⟨v, hv, hv_eq⟩ := exists_mem_eq_maxClassSize M h₂
    have hvm : v = m := mem_singleton.mp (by simpa [M] using hv); rw [← hv_eq, hvm]
  have hle3 : partMaxMismatch P Q ≤ 3 := (partMaxMismatch_le_of_labelings
    (surjective_of_hasClassSizes (isClassSizeVector_iff.mp hm).1 hθ'_s) rfl
    (surjective_of_hasClassSizes (isClassSizeVector_iff.mp hm').1 hη'_s) rfl).trans_eq (by decide)
  have hge3 : 3 ≤ partMaxMismatch P Q := by
    obtain ⟨θ₁, η₁, _, hP₁, _, hQ₁, heq⟩ := exists_labelings_partMaxMismatch_eq P Q; rw [← heq]
    have hθ_iff (i j : Fin 8) : θ₁ i = θ₁ j ↔ θ' i = θ' j := by
      rw [← part_finpartitionOfLabelVec_eq_iff θ₁, hP₁, part_finpartitionOfLabelVec_eq_iff θ']
    have hη_iff (i j : Fin 8) : η₁ i = η₁ j ↔ η' i = η' j := by
      rw [← part_finpartitionOfLabelVec_eq_iff η₁, hQ₁, part_finpartitionOfLabelVec_eq_iff η']
    have hblk (T : Finset (Fin 8)) (k : Fin 8) (hTc : 3 ≤ T.card) (hk : (θ₁ k : ℕ) ≠ (η₁ k : ℕ))
        (hT : ∀ i ∈ T, θ' i = θ' k ∧ η' i = η' k) : 3 ≤ labelMaxMismatch θ₁ η₁ :=
      (hTc.trans (card_le_card fun i hi ↦ mem_filter.mpr
        ⟨mem_univ i, (hθ_iff i k).mpr (hT i hi).1, (hη_iff i k).mpr (hT i hi).2⟩)).trans
        (le_sup (f := fun ab : Fin P.parts.card × Fin Q.parts.card ↦
          #{i : Fin 8 | θ₁ i = ab.1 ∧ η₁ i = ab.2}) (mem_filter.mpr ⟨mem_univ (θ₁ k, η₁ k), hk⟩))
    by_cases h0 : (θ₁ 0 : ℕ) ≠ (η₁ 0 : ℕ)
    · exact hblk {0, 1, 2} 0 (by decide) h0 (by decide)
    · push Not at h0
      have hθ04 := Fin.val_injective.ne ((hθ_iff 0 4).not.mpr (by decide))
      exact hblk {4, 5, 6} 4 (by decide)
        (by rw [← (hη_iff 0 4).mpr (by decide), ← h0]; exact hθ04.symm) (by decide)
  have hPQ : partMaxMismatch P Q = 3 := le_antisymm hle3 hge3
  have hP_p : P ∈ partTheta m := mem_partTheta_iff.mpr ⟨θ', hθ'_s, rfl⟩
  have hQ_p : Q ∈ partTheta m' := mem_partTheta_iff.mpr ⟨η', hη'_s, rfl⟩
  refine ⟨M, h₂, m, m', P, Q, h₃, hM, hP_p, hQ_p, mem_thetaAtLevel_iff.mpr ⟨m, by simp [M], hP_p⟩,
    mem_thetaAtLevel_iff.mpr ⟨m', by simp [M], hQ_p⟩, hmax, by decide, hPQ, ?_⟩
  rw [hmax, hPQ]; decide

end Papers.arxiv_2005_01362
