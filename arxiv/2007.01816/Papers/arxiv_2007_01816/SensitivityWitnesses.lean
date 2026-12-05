module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih Yu Chang, "Sherman-Morrison-Woodbury
   Identity for Tensors", arXiv:2007.01816 (v1), https://arxiv.org/abs/2007.01816. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2007_01816.Sensitivity

/-!
# Sensitivity Counterexample for Core Inverse Bound and Non-Vacuity Witness

This module proves the remaining hypothesis-sharpness counterexample (necessity of the bound
`‖B†‖ ≤ ε_A ‖A‖`) and constructs a joint non-degenerate intended-domain witness inhabiting all
hypotheses and the conclusion of `sensitivity_bound_complex`, on genuine order-4 complex tensors
(`EinsteinTensor ![2, 2] ![2, 2] ℂ`), for Section 5.1 of Shih Yu Chang,
*Sherman-Morrison-Woodbury Identity for Tensors* (`arXiv:2007.01816v1`), under standard Lean
axioms.

## Main declarations

- `exists_sensitivity_counterexample_without_mpInvB_bound`: shows omitting `‖B†‖ ≤ ε_A ‖A‖` allows
  arbitrarily large `‖Y - X‖ / ‖X‖` even when all six Moore–Penrose Woodbury conditions and
  invertible-Gram assumptions hold.
- `exists_nondegenerate_sensitivity_witness_complex`: joint intended-domain non-vacuity witness on
  singular non-zero order-4 complex tensors with non-real complex components and `X ≠ Y`.

## Source correspondence

Corresponds to the hypothesis-sharpness and joint non-vacuity verification for Section 5.1,
Theorem 5.4 (`\label{Theorem: sensitivity of AX equal D}`) in
`TensorSheMorWoodbury_v1.tex`.
-/

public section

namespace Papers.arxiv_2007_01816

section SensitivityWitnesses

private lemma fin11_eq (a b : (k : Fin 2) → Fin (![1, 1] k)) : a = b := by
  funext k; apply Fin.ext
  fin_cases k
  · have ha : (a 0).1 = 0 := Nat.lt_one_iff.mp (a 0).isLt
    have hb : (b 0).1 = 0 := Nat.lt_one_iff.mp (b 0).isLt
    exact ha.trans hb.symm
  · have ha : (a 1).1 = 0 := Nat.lt_one_iff.mp (a 1).isLt
    have hb : (b 1).1 = 0 := Nat.lt_one_iff.mp (b 1).isLt
    exact ha.trans hb.symm

private lemma fin12_ext {a b : (k : Fin 2) → Fin (![1, 2] k)}
    (h1 : (a 1 : ℕ) = (b 1 : ℕ)) : a = b := by
  funext k; apply Fin.ext; fin_cases k
  · have ha : (a 0).1 = 0 := Nat.lt_one_iff.mp (a 0).isLt
    have hb : (b 0).1 = 0 := Nat.lt_one_iff.mp (b 0).isLt
    exact ha.trans hb.symm
  · exact h1

private def idx22 (a b : ℕ) (ha : a < 2) (hb : b < 2) : (m : Fin 2) → Fin (![2, 2] m)
  | ⟨0, _⟩ => ⟨a, ha⟩
  | ⟨1, _⟩ => ⟨b, hb⟩

private lemma idx22_0 (a b : ℕ) (ha : a < 2) (hb : b < 2) :
    (idx22 a b ha hb 0 : ℕ) = a := rfl

private lemma idx22_1 (a b : ℕ) (ha : a < 2) (hb : b < 2) :
    (idx22 a b ha hb 1 : ℕ) = b := rfl

private def idx11 : (k : Fin 2) → Fin (![1, 1] k)
  | ⟨0, _⟩ => ⟨0, Nat.zero_lt_one⟩
  | ⟨1, _⟩ => ⟨0, Nat.zero_lt_one⟩

private def idx12 (b : ℕ) (hb : b < 2) : (k : Fin 2) → Fin (![1, 2] k)
  | ⟨0, _⟩ => ⟨0, Nat.zero_lt_one⟩
  | ⟨1, _⟩ => ⟨b, hb⟩

private lemma idx12_1_eq (b : ℕ) (hb : b < 2) : (idx12 b hb 1 : ℕ) = b := rfl

private def basisTensor22 (a b c d : ℕ) (ha : a < 2) (hb : b < 2) (hc : c < 2) (hd : d < 2) :
    EinsteinTensor ![2, 2] ![2, 2] ℂ :=
  ⟨fun i j ↦ if i = idx22 a b ha hb ∧ j = idx22 c d hc hd then 1 else 0⟩

private lemma basisTensor22_entry (a b c d : ℕ) (ha : a < 2) (hb : b < 2) (hc : c < 2) (hd : d < 2)
    (i j : (m : Fin 2) → Fin (![2, 2] m)) :
    (basisTensor22 a b c d ha hb hc hd).entry i j =
      if i = idx22 a b ha hb ∧ j = idx22 c d hc hd then 1 else 0 := rfl

private lemma basisTensor22_ne_zero (a b c d : ℕ)
    (ha : a < 2) (hb : b < 2) (hc : c < 2) (hd : d < 2) :
    basisTensor22 a b c d ha hb hc hd ≠ 0 := by
  intro h
  have hent := congrArg (fun T ↦ T.entry (idx22 a b ha hb) (idx22 c d hc hd)) h
  simp [basisTensor22_entry] at hent

private lemma basisTensor22_conjTranspose (a b : ℕ) (ha : a < 2) (hb : b < 2) :
    conjTranspose (basisTensor22 a b a b ha hb ha hb) = basisTensor22 a b a b ha hb ha hb := by
  ext i j
  rw [conjTranspose_entry, basisTensor22_entry, basisTensor22_entry]
  by_cases hi : i = idx22 a b ha hb <;> by_cases hj : j = idx22 a b ha hb <;> simp [hi, hj]

private lemma basisTensor22_mul (a b c d e f : ℕ) (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hd : d < 2) (he : e < 2) (hf : f < 2) :
    einsteinProd (basisTensor22 a b c d ha hb hc hd)
      (basisTensor22 c d e f hc hd he hf) =
      basisTensor22 a b e f ha hb he hf := by
  ext i k
  rw [einsteinProd_entry, Finset.sum_eq_single (idx22 c d hc hd)]
  · by_cases hi : i = idx22 a b ha hb <;> by_cases hk : k = idx22 e f he hf <;>
      simp [basisTensor22_entry, hi, hk]
  · intro j _ hj; simp [basisTensor22_entry, hj]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma basisTensor22_mul_zero (a b c d e f g h : ℕ) (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hd : d < 2) (he : e < 2) (hf : f < 2) (hg : g < 2) (hh : h < 2)
    (hne : idx22 c d hc hd ≠ idx22 e f he hf) :
    einsteinProd (basisTensor22 a b c d ha hb hc hd)
      (basisTensor22 e f g h he hf hg hh) = 0 := by
  ext i k
  rw [einsteinProd_entry, zero_entry]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [basisTensor22_entry, basisTensor22_entry]
  by_cases hj : j = idx22 c d hc hd
  · simp [hj, hne]
  · simp [hj]

private lemma basisTensor22_sq (a b : ℕ) (ha : a < 2) (hb : b < 2) :
    einsteinProd (basisTensor22 a b a b ha hb ha hb) (basisTensor22 a b a b ha hb ha hb) =
      basisTensor22 a b a b ha hb ha hb :=
  basisTensor22_mul a b a b a b ha hb ha hb ha hb

private lemma basisTensor22_mpInv (a b : ℕ) (ha : a < 2) (hb : b < 2) :
    mpInv (basisTensor22 a b a b ha hb ha hb) = basisTensor22 a b a b ha hb ha hb := by
  refine mpInv_eq_iff_isMoorePenroseTensor.mpr ?_
  rw [isMoorePenroseTensor_iff, basisTensor22_sq, basisTensor22_sq, basisTensor22_conjTranspose]
  exact ⟨rfl, rfl, rfl, rfl⟩

private lemma basisTensor22_00_minNorm (Z : EinsteinTensor ![2, 2] ![2, 2] ℂ)
    (hZ : einsteinProd (basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide)) Z =
      basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide)) :
    frobeniusNorm (basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide)) ≤
      frobeniusNorm Z := by
  have hmp := frobeniusNorm_mpInv_einsteinProd_le hZ
  rwa [basisTensor22_mpInv, basisTensor22_sq] at hmp

private lemma frobeniusNorm_basisTensor22 (a b c d : ℕ) (ha : a < 2) (hb : b < 2)
    (hc : c < 2) (hd : d < 2) :
    frobeniusNorm (basisTensor22 a b c d ha hb hc hd) = 1 := by
  rw [frobeniusNorm_eq_sqrt_sum_norm_sq, Finset.sum_eq_single (idx22 a b ha hb)]
  · rw [Finset.sum_eq_single (idx22 c d hc hd)]
    · simp [basisTensor22_entry]
    · intro j _ hj; simp [basisTensor22_entry, hj]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [basisTensor22_entry, hi]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem


private lemma frobeniusNorm_identityTensor_11 :
    frobeniusNorm (identityTensor ![1, 1] ℂ) = 1 := by
  rw [frobeniusNorm_identityTensor]
  simp [Fin.prod_univ_two]

private lemma basisTensor22_00_setup :
    let A := basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide)
    einsteinProd A A = A ∧
      (∀ Z, einsteinProd A Z = A → frobeniusNorm A ≤ frobeniusNorm Z) ∧
      A ≠ 0 :=
  ⟨basisTensor22_sq 0 0 (by decide) (by decide), basisTensor22_00_minNorm,
    basisTensor22_ne_zero 0 0 0 0 (by decide) (by decide) (by decide) (by decide)⟩

private lemma ce4_pert_eq
    (h00_10 : idx22 0 0 (by decide) (by decide) ≠ idx22 1 0 (by decide) (by decide))
    (h00_11 : idx22 0 0 (by decide) (by decide) ≠ idx22 1 1 (by decide) (by decide))
    (h10_11 : idx22 1 0 (by decide) (by decide) ≠ idx22 1 1 (by decide) (by decide)) :
    einsteinProd
      (basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide) +
        (8 : ℂ) • basisTensor22 1 0 1 0 (by decide) (by decide) (by decide) (by decide) +
        ((1 / 250 : ℝ) : ℂ) •
          basisTensor22 1 1 1 1 (by decide) (by decide) (by decide) (by decide))
      (basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide) +
        (250 : ℂ) • basisTensor22 1 1 0 0 (by decide) (by decide) (by decide) (by decide)) =
      basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide) +
        basisTensor22 1 1 0 0 (by decide) (by decide) (by decide) (by decide) := by
  have h00_00 := basisTensor22_sq 0 0 (by decide) (by decide)
  have h11_00 := basisTensor22_mul 1 1 1 1 0 0 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have hz1 := basisTensor22_mul_zero 0 0 0 0 1 1 0 0 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) h00_11
  have hz2 := basisTensor22_mul_zero 1 0 1 0 0 0 0 0 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) h00_10.symm
  have hz3 := basisTensor22_mul_zero 1 0 1 0 1 1 0 0 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) h10_11
  have hz4 := basisTensor22_mul_zero 1 1 1 1 0 0 0 0 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) h00_11.symm
  simp only [add_einsteinProd, einsteinProd_add, smul_einsteinProd, einsteinProd_smul,
    h00_00, h11_00, hz1, hz2, hz3, hz4]
  ext i k
  simp only [add_entry, smul_entry, smul_zero, add_zero, zero_add]
  have hc : (250 : ℂ) * ((1 / 250 : ℝ) : ℂ) = 1 := by norm_num
  rw [smul_smul, hc, one_smul]

private noncomputable def ce4A : EinsteinTensor ![2, 2] ![2, 2] ℂ :=
  basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide)

private noncomputable def ce4δD : EinsteinTensor ![2, 2] ![2, 2] ℂ :=
  basisTensor22 1 1 0 0 (by decide) (by decide) (by decide) (by decide)

private noncomputable def ce4B : EinsteinTensor ![1, 2] ![1, 2] ℂ :=
  ⟨fun k₁ k₂ ↦
    if k₁ = idx12 0 (by decide) ∧ k₂ = idx12 0 (by decide) then 2
    else if k₁ = idx12 1 (by decide) ∧ k₂ = idx12 1 (by decide) then ((1 / 1000 : ℝ) : ℂ)
    else 0⟩

private noncomputable def ce4Binv : EinsteinTensor ![1, 2] ![1, 2] ℂ :=
  ⟨fun k₁ k₂ ↦
    if k₁ = idx12 0 (by decide) ∧ k₂ = idx12 0 (by decide) then ((1 / 2 : ℝ) : ℂ)
    else if k₁ = idx12 1 (by decide) ∧ k₂ = idx12 1 (by decide) then 1000
    else 0⟩

private noncomputable def ce4Y₁ : EinsteinTensor ![2, 2] ![1, 2] ℂ :=
  ⟨fun i k ↦
    if (i = idx22 1 0 (by decide) (by decide) ∧ k = idx12 0 (by decide)) ∨
        (i = idx22 1 1 (by decide) (by decide) ∧ k = idx12 1 (by decide)) then 2 else 0⟩

private noncomputable def ce4Sinv : EinsteinTensor ![2, 2] ![2, 2] ℂ :=
  (1 : ℂ) • basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide) +
    ((1 / 8 : ℝ) : ℂ) • basisTensor22 1 0 1 0 (by decide) (by decide) (by decide) (by decide) +
    (250 : ℂ) • basisTensor22 1 1 1 1 (by decide) (by decide) (by decide) (by decide)

private lemma ce4_normB_ge : 2 ≤ frobeniusNorm ce4B := by
  have hsq : (4 : ℝ) ≤ frobeniusNorm ce4B ^ 2 := by
    rw [frobeniusNorm_sq]
    have hnonneg : ∀ a ∈ (Finset.univ : Finset ((m : Fin 2) → Fin (![1, 2] m))),
        0 ≤ ∑ b : (m : Fin 2) → Fin (![1, 2] m), ‖ce4B.entry a b‖ ^ 2 :=
      fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hterm := Finset.single_le_sum hnonneg (Finset.mem_univ (idx12 0 (by decide)))
    have hterm2 := Finset.single_le_sum
      (fun b _ ↦ sq_nonneg ‖ce4B.entry (idx12 0 (by decide)) b‖)
      (Finset.mem_univ (idx12 0 (by decide)))
    have hb00_entry : ce4B.entry (idx12 0 (by decide)) (idx12 0 (by decide)) = 2 := by
      dsimp only [ce4B]
      exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h
    have hb00 : ‖ce4B.entry (idx12 0 (by decide)) (idx12 0 (by decide))‖ ^ 2 = 4 := by
      rw [hb00_entry]; norm_num
    exact hb00.symm.le.trans (hterm2.trans hterm)
  rw [← Real.sqrt_sq (frobeniusNorm_nonneg ce4B)]
  have h2 : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h2]
  exact Real.sqrt_le_sqrt hsq

private lemma ce4_hk_ne : idx12 0 (by decide) ≠ idx12 1 (by decide) := by
  intro h; have h1 := congrArg (fun v ↦ (v 1 : ℕ)) h; simp [idx12_1_eq] at h1

private lemma ce4_h00_10 :
    idx22 0 0 (by decide) (by decide) ≠ idx22 1 0 (by decide) (by decide) := by
  intro h; have h0 := congrArg (fun v ↦ (v 0 : ℕ)) h; simp [idx22_0] at h0

private lemma ce4_h00_11 :
    idx22 0 0 (by decide) (by decide) ≠ idx22 1 1 (by decide) (by decide) := by
  intro h; have h0 := congrArg (fun v ↦ (v 0 : ℕ)) h; simp [idx22_0] at h0

private lemma ce4_h10_11 :
    idx22 1 0 (by decide) (by decide) ≠ idx22 1 1 (by decide) (by decide) := by
  intro h; have h1 := congrArg (fun v ↦ (v 1 : ℕ)) h; simp [idx22_1] at h1

private lemma ce4_hk_univ (k : (m : Fin 2) → Fin (![1, 2] m)) :
    k = idx12 0 (by decide) ∨ k = idx12 1 (by decide) := by
  have hlt : (k 1 : ℕ) < 2 := by simpa using (k 1).isLt
  have hk1 : (k 1 : ℕ) = 0 ∨ (k 1 : ℕ) = 1 := by omega
  rcases hk1 with h | h
  · left; exact fin12_ext (by simpa [idx12_1_eq] using h)
  · right; exact fin12_ext (by simpa [idx12_1_eq] using h)

private lemma ce4_S_mpInv :
    mpInv
      (basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide) +
        (8 : ℂ) • basisTensor22 1 0 1 0 (by decide) (by decide) (by decide) (by decide) +
        ((1 / 250 : ℝ) : ℂ) •
          basisTensor22 1 1 1 1 (by decide) (by decide) (by decide) (by decide)) = ce4Sinv := by
  have hdiag : ∀ (a b c d e f : ℂ), a * d = 1 → b * e = 1 → c * f = 1 →
      einsteinProd
        (a • basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide) +
          b • basisTensor22 1 0 1 0 (by decide) (by decide) (by decide) (by decide) +
          c • basisTensor22 1 1 1 1 (by decide) (by decide) (by decide) (by decide))
        (d • basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide) +
          e • basisTensor22 1 0 1 0 (by decide) (by decide) (by decide) (by decide) +
          f • basisTensor22 1 1 1 1 (by decide) (by decide) (by decide) (by decide)) =
        basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide) +
          basisTensor22 1 0 1 0 (by decide) (by decide) (by decide) (by decide) +
          basisTensor22 1 1 1 1 (by decide) (by decide) (by decide) (by decide) := by
    intro a b c d e f had hbe hcf
    ext i k
    rw [einsteinProd_entry]
    have hin : ∀ j ∈ (Finset.univ : Finset ((m : Fin 2) → Fin (![2, 2] m))),
        j ∉ ({idx22 0 0 (by decide) (by decide), idx22 1 0 (by decide) (by decide),
          idx22 1 1 (by decide) (by decide)} : Finset _) →
        (a • basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide) +
          b • basisTensor22 1 0 1 0 (by decide) (by decide) (by decide) (by decide) +
          c • basisTensor22 1 1 1 1 (by decide) (by decide) (by decide) (by decide)).entry i j *
          (d • basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide) +
            e • basisTensor22 1 0 1 0 (by decide) (by decide) (by decide) (by decide) +
            f • basisTensor22 1 1 1 1 (by decide) (by decide) (by decide) (by decide)).entry
              j k = 0 := by
      intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [basisTensor22_entry, hj.1, hj.2.1, hj.2.2]
    rw [← Finset.sum_subset (Finset.subset_univ
      {idx22 0 0 (by decide) (by decide), idx22 1 0 (by decide) (by decide),
        idx22 1 1 (by decide) (by decide)}) hin,
      Finset.sum_insert (by simp [ce4_h00_10, ce4_h00_11]), Finset.sum_pair ce4_h10_11]
    simp only [add_entry, smul_entry, basisTensor22_entry]
    by_cases hi00 : i = idx22 0 0 (by decide) (by decide) <;>
      by_cases hi10 : i = idx22 1 0 (by decide) (by decide) <;>
      by_cases hi11 : i = idx22 1 1 (by decide) (by decide) <;>
      by_cases hk00 : k = idx22 0 0 (by decide) (by decide) <;>
      by_cases hk10 : k = idx22 1 0 (by decide) (by decide) <;>
      by_cases hk11 : k = idx22 1 1 (by decide) (by decide) <;>
      simp [hi00, hi10, hi11, hk00, hk10, hk11, ce4_h00_10, ce4_h00_10.symm, ce4_h00_11,
        ce4_h00_11.symm, ce4_h10_11, ce4_h10_11.symm, had, hbe, hcf]
  let P : EinsteinTensor ![2, 2] ![2, 2] ℂ :=
    basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide) +
      basisTensor22 1 0 1 0 (by decide) (by decide) (by decide) (by decide) +
      basisTensor22 1 1 1 1 (by decide) (by decide) (by decide) (by decide)
  have hST : einsteinProd
      (basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide) +
        (8 : ℂ) • basisTensor22 1 0 1 0 (by decide) (by decide) (by decide) (by decide) +
        ((1 / 250 : ℝ) : ℂ) •
          basisTensor22 1 1 1 1 (by decide) (by decide) (by decide) (by decide)) ce4Sinv = P := by
    rw [show basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide) =
      (1 : ℂ) • basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide) from
        (one_smul _ _).symm]
    exact hdiag 1 8 ((1 / 250 : ℝ) : ℂ) 1 ((1 / 8 : ℝ) : ℂ) 250 (by norm_num) (by norm_num)
      (by norm_num)
  have hTS : einsteinProd ce4Sinv
      (basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide) +
        (8 : ℂ) • basisTensor22 1 0 1 0 (by decide) (by decide) (by decide) (by decide) +
        ((1 / 250 : ℝ) : ℂ) •
          basisTensor22 1 1 1 1 (by decide) (by decide) (by decide) (by decide)) = P := by
    rw [show basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide) =
      (1 : ℂ) • basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide) from
        (one_smul _ _).symm]
    exact hdiag 1 ((1 / 8 : ℝ) : ℂ) 250 1 8 ((1 / 250 : ℝ) : ℂ) (by norm_num) (by norm_num)
      (by norm_num)
  have hPH : conjTranspose P = P := by
    simp only [P, conjTranspose_add, basisTensor22_conjTranspose]
  have hPmul : ∀ M : EinsteinTensor ![2, 2] ![2, 2] ℂ,
      (∀ j k, j ≠ idx22 0 0 (by decide) (by decide) →
        j ≠ idx22 1 0 (by decide) (by decide) →
        j ≠ idx22 1 1 (by decide) (by decide) → M.entry j k = 0) →
      einsteinProd P M = M := by
    intro M hM
    ext i k
    rw [einsteinProd_entry]
    have hin : ∀ j ∈ (Finset.univ : Finset ((m : Fin 2) → Fin (![2, 2] m))),
        j ∉ ({idx22 0 0 (by decide) (by decide), idx22 1 0 (by decide) (by decide),
          idx22 1 1 (by decide) (by decide)} : Finset _) → P.entry i j * M.entry j k = 0 := by
      intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rw [hM j k hj.1 hj.2.1 hj.2.2, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ
      {idx22 0 0 (by decide) (by decide), idx22 1 0 (by decide) (by decide),
        idx22 1 1 (by decide) (by decide)}) hin,
      Finset.sum_insert (by simp [ce4_h00_10, ce4_h00_11]), Finset.sum_pair ce4_h10_11]
    simp only [P, add_entry, basisTensor22_entry]
    by_cases hi00 : i = idx22 0 0 (by decide) (by decide)
    · subst hi00; simp [ce4_h00_10, ce4_h00_11, ce4_h00_10.symm, ce4_h00_11.symm]
    · by_cases hi10 : i = idx22 1 0 (by decide) (by decide)
      · subst hi10; simp [ce4_h00_10, ce4_h00_10.symm, ce4_h10_11, ce4_h10_11.symm]
      · by_cases hi11 : i = idx22 1 1 (by decide) (by decide)
        · subst hi11; simp [ce4_h00_11, ce4_h00_11.symm, ce4_h10_11, ce4_h10_11.symm]
        · simp only [hi00, hi10, hi11, ↓reduceIte, false_and, add_zero, zero_mul]
          exact (hM i k hi00 hi10 hi11).symm
  have hIsMP : IsMoorePenroseTensor
      (basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide) +
        (8 : ℂ) • basisTensor22 1 0 1 0 (by decide) (by decide) (by decide) (by decide) +
        ((1 / 250 : ℝ) : ℂ) •
          basisTensor22 1 1 1 1 (by decide) (by decide) (by decide) (by decide)) ce4Sinv := by
    rw [isMoorePenroseTensor_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hST]; apply hPmul; intro j k hj00 hj10 hj11
      simp [basisTensor22_entry, hj00, hj10, hj11]
    · rw [hTS]; apply hPmul; intro j k hj00 hj10 hj11
      simp [ce4Sinv, basisTensor22_entry, hj00, hj10, hj11]
    · rw [hST, hPH]
    · rw [hTS, hPH]
  exact mpInv_eq_iff_isMoorePenroseTensor.mpr hIsMP

/-- Hypothesis-sharpness counterexample showing the necessity of `‖B†‖ ≤ ε_A ‖A‖`: with
`A = P_{00,00}`, `D = P_{00,00} ≠ 0`, `J = ![1, 2]`, `X₁ = X₂ = 0`, `Y₁ = Y₂` sending
`(0, 0) ↦ 2 e_{10}` and `(0, 1) ↦ 2 e_{11}`, `B = diag(2, 1/1000)`, `δD = P_{11,00}`, `ε_A = 1`,
and `ε_D = 1`, minimum-norm optimality of `X` and `Y`, invertibility of `B` and `Y_iᴴ ⋆ Y_i`, all
six mixed Moore–Penrose Woodbury cancellation equations, and both `‖δD‖ ≤ ε_D ‖D‖` and
`‖δD‖ ≤ ε_D ‖B‖` hold, yet `‖Y - X‖ / ‖X‖ = 250 > 9`. -/
theorem exists_sensitivity_counterexample_without_mpInvB_bound :
    ∃ (A δA : EinsteinTensor ![2, 2] ![2, 2] ℂ)
      (B : EinsteinTensor ![1, 2] ![1, 2] ℂ)
      (U X₁ Y₁ : EinsteinTensor ![2, 2] ![1, 2] ℂ)
      (V : EinsteinTensor ![1, 2] ![2, 2] ℂ)
      (X₂ Y₂ : EinsteinTensor ![2, 2] ![1, 2] ℂ)
      (D δD X Y : EinsteinTensor ![2, 2] ![2, 2] ℂ)
      (ε_A ε_D : ℝ),
      einsteinProd A X = D ∧
      (∀ Z, einsteinProd A Z = D → frobeniusNorm X ≤ frobeniusNorm Z) ∧
      D ≠ 0 ∧
      einsteinProd (A + δA) Y = D + δD ∧
      (∀ Z, einsteinProd (A + δA) Z = D + δD → frobeniusNorm Y ≤ frobeniusNorm Z) ∧
      IsInvertibleTensor B ∧
      δA = einsteinProd U (einsteinProd B V) ∧
      U = X₁ + Y₁ ∧ ColsInColSpace A X₁ ∧ ColsOrthogonalToColSpace A Y₁ ∧
      conjTranspose V = X₂ + Y₂ ∧
      ColsInColSpace (conjTranspose A) X₂ ∧ ColsOrthogonalToColSpace (conjTranspose A) Y₂ ∧
      IsInvertibleTensor (einsteinProd (conjTranspose Y₁) Y₁) ∧
      IsInvertibleTensor (einsteinProd (conjTranspose Y₂) Y₂) ∧
      einsteinProd (einsteinProd (einsteinProd (einsteinProd (auxTensorE Y₂) (mpInv B))
        (conjTranspose (auxTensorE Y₁))) Y₁) B = auxTensorE Y₂ ∧
      einsteinProd (einsteinProd (einsteinProd X₁ (conjTranspose (auxTensorE Y₁))) Y₁) B =
        einsteinProd X₁ B ∧
      einsteinProd (einsteinProd Y₁ (conjTranspose (auxTensorE Y₁))) Y₁ = Y₁ ∧
      einsteinProd (einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂))
        (auxTensorE Y₂)) (mpInv B)) (conjTranspose (auxTensorE Y₁)) =
        conjTranspose (auxTensorE Y₁) ∧
      einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂)) (auxTensorE Y₂))
        (conjTranspose X₂) = einsteinProd B (conjTranspose X₂) ∧
      einsteinProd (einsteinProd (auxTensorE Y₂) (conjTranspose Y₂)) (auxTensorE Y₂) =
        auxTensorE Y₂ ∧
      frobeniusNorm X₁ ≤ ε_A * frobeniusNorm A ∧
      frobeniusNorm X₂ ≤ ε_A * frobeniusNorm A ∧
      frobeniusNorm (auxTensorE Y₁) ≤ ε_A * frobeniusNorm A ∧
      frobeniusNorm (auxTensorE Y₂) ≤ ε_A * frobeniusNorm A ∧
      frobeniusNorm δD ≤ ε_D * frobeniusNorm D ∧
      frobeniusNorm δD ≤ ε_D * frobeniusNorm B ∧
      (1 + ε_D) * frobeniusNorm A ^ 3 *
          (2 * ε_A ^ 2 * frobeniusNorm (mpInv A) +
            ε_A ^ 3 * frobeniusNorm A +
            ε_A ^ 4 * frobeniusNorm A ^ 2 * frobeniusNorm (mpInv A)) +
        ε_D * frobeniusNorm A * frobeniusNorm (mpInv A) <
        frobeniusNorm (Y - X) / frobeniusNorm X := by
  let U := (0 : EinsteinTensor ![2, 2] ![1, 2] ℂ) + ce4Y₁
  let V := conjTranspose ((0 : EinsteinTensor ![2, 2] ![1, 2] ℂ) + ce4Y₁)
  let δA := einsteinProd U (einsteinProd ce4B V)
  let Y := ce4A + (250 : ℂ) • ce4δD
  refine ⟨ce4A, δA, ce4B, U, 0, ce4Y₁, V, 0, ce4Y₁, ce4A, ce4δD, ce4A, Y, 1, 1, ?_⟩
  have hB_inv : IsTensorInverse ce4B ce4Binv := by
    rw [isTensorInverse_iff]
    constructor <;>
    · ext k₁ k₃
      rw [einsteinProd_entry, identityTensor_entry_eq_ite]
      have hin : ∀ k₂ ∈ (Finset.univ : Finset ((m : Fin 2) → Fin (![1, 2] m))),
          k₂ ∉ ({idx12 0 (by decide), idx12 1 (by decide)} : Finset _) → False := by
        intro k₂ _ hk₂; rcases ce4_hk_univ k₂ with rfl | rfl <;> simp at hk₂
      rw [← Finset.sum_subset (Finset.subset_univ
        {idx12 0 (by decide), idx12 1 (by decide)}) (fun k₂ hk₂ hn ↦ absurd hn (hin k₂ hk₂)),
        Finset.sum_pair ce4_hk_ne]
      rcases ce4_hk_univ k₁ with rfl | rfl <;> rcases ce4_hk_univ k₃ with rfl | rfl <;>
        simp [ce4B, ce4Binv, ce4_hk_ne, ce4_hk_ne.symm]
  have hB : IsInvertibleTensor ce4B := by
    rw [isInvertibleTensor_iff]
    exact ⟨ce4Binv, isTensorInverse_iff.mp hB_inv⟩
  have hY₁_gram : einsteinProd (conjTranspose ce4Y₁) ce4Y₁ =
      (4 : ℂ) • identityTensor ![1, 2] ℂ := by
    ext k₁ k₂
    rw [einsteinProd_entry, smul_entry, identityTensor_entry_eq_ite]
    have hin : ∀ i ∈ (Finset.univ : Finset ((m : Fin 2) → Fin (![2, 2] m))),
        i ∉ ({idx22 1 0 (by decide) (by decide), idx22 1 1 (by decide) (by decide)} : Finset _) →
        (conjTranspose ce4Y₁).entry k₁ i * ce4Y₁.entry i k₂ = 0 := by
      intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [ce4Y₁, conjTranspose_entry, hi.1, hi.2]
    rw [← Finset.sum_subset (Finset.subset_univ
      {idx22 1 0 (by decide) (by decide), idx22 1 1 (by decide) (by decide)}) hin,
      Finset.sum_pair ce4_h10_11]
    rcases ce4_hk_univ k₁ with rfl | rfl <;> rcases ce4_hk_univ k₂ with rfl | rfl <;>
      simp [ce4Y₁, conjTranspose_entry, ce4_hk_ne, ce4_hk_ne.symm, ce4_h10_11,
        ce4_h10_11.symm] <;> norm_num
  have hY₁Y₁ : IsInvertibleTensor (einsteinProd (conjTranspose ce4Y₁) ce4Y₁) := by
    rw [hY₁_gram, isInvertibleTensor_iff]
    refine ⟨((1 / 4 : ℝ) : ℂ) • identityTensor ![1, 2] ℂ, ?_, ?_⟩ <;>
    · rw [smul_einsteinProd, einsteinProd_smul, einsteinProd_identityTensor, smul_smul]
      have hc : (4 : ℂ) * ((1 / 4 : ℝ) : ℂ) = 1 := by norm_num
      have hc' : ((1 / 4 : ℝ) : ℂ) * (4 : ℂ) = 1 := by norm_num
      simp only [hc, hc', one_smul]
  have hE₁_eq : auxTensorE ce4Y₁ = ((1 / 4 : ℝ) : ℂ) • ce4Y₁ := by
    have hinv : tensorInv (einsteinProd (conjTranspose ce4Y₁) ce4Y₁) =
        ((1 / 4 : ℝ) : ℂ) • identityTensor ![1, 2] ℂ := by
      rw [hY₁_gram]
      refine (IsTensorInverse.eq_tensorInv (isTensorInverse_iff.mpr ⟨?_, ?_⟩)).symm <;>
      · rw [smul_einsteinProd, einsteinProd_smul, einsteinProd_identityTensor, smul_smul]
        have hc : (4 : ℂ) * ((1 / 4 : ℝ) : ℂ) = 1 := by norm_num
        have hc' : ((1 / 4 : ℝ) : ℂ) * (4 : ℂ) = 1 := by norm_num
        simp only [hc, hc', one_smul]
    rw [auxTensorE_eq_einsteinProd_tensorInv hY₁Y₁, hinv, einsteinProd_smul,
      einsteinProd_identityTensor]
  have hNormE₁ : frobeniusNorm (auxTensorE ce4Y₁) ≤ 1 * frobeniusNorm ce4A := by
    have hY₁_norm : frobeniusNorm ce4Y₁ = Real.sqrt 8 := by
      rw [frobeniusNorm_eq_sqrt_sum_norm_sq]
      have hin : ∀ i ∈ (Finset.univ : Finset ((m : Fin 2) → Fin (![2, 2] m))),
          i ∉ ({idx22 1 0 (by decide) (by decide), idx22 1 1 (by decide) (by decide)} : Finset _) →
          (∑ k : (m : Fin 2) → Fin (![1, 2] m), ‖ce4Y₁.entry i k‖ ^ 2) = 0 := by
        intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp [ce4Y₁, hi.1, hi.2]
      rw [← Finset.sum_subset (Finset.subset_univ
        {idx22 1 0 (by decide) (by decide), idx22 1 1 (by decide) (by decide)}) hin,
        Finset.sum_pair ce4_h10_11]
      have hs0 : (∑ k : (m : Fin 2) → Fin (![1, 2] m),
          ‖ce4Y₁.entry (idx22 1 0 (by decide) (by decide)) k‖ ^ 2) = 4 := by
        rw [Finset.sum_eq_single (idx12 0 (by decide))]
        · simp [ce4Y₁]; norm_num
        · intro k _ hk; rcases ce4_hk_univ k with rfl | rfl
          · exact absurd rfl hk
          · simp [ce4Y₁, ce4_hk_ne.symm, ce4_h10_11]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hs1 : (∑ k : (m : Fin 2) → Fin (![1, 2] m),
          ‖ce4Y₁.entry (idx22 1 1 (by decide) (by decide)) k‖ ^ 2) = 4 := by
        rw [Finset.sum_eq_single (idx12 1 (by decide))]
        · simp [ce4Y₁]; norm_num
        · intro k _ hk; rcases ce4_hk_univ k with rfl | rfl
          · simp [ce4Y₁, ce4_hk_ne, ce4_h10_11.symm]
          · exact absurd rfl hk
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hs0, hs1]; norm_num
    have hNormA : frobeniusNorm ce4A = 1 := frobeniusNorm_basisTensor22 0 0 0 0 _ _ _ _
    rw [hE₁_eq, frobeniusNorm_smul, hY₁_norm, hNormA]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
      one_mul]
    rw [show (1 / 4 : ℝ) * Real.sqrt 8 = Real.sqrt (1 / 2) by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4), ← Real.sqrt_mul (by norm_num)]
      congr 1; norm_num]
    exact Real.sqrt_le_one.mpr (by norm_num)
  have hY₁_orth : ColsOrthogonalToColSpace ce4A ce4Y₁ := by
    rw [colsOrthogonalToColSpace_iff_einsteinProd_conjTranspose_eq_zero]
    ext i k
    rw [einsteinProd_entry, zero_entry, Finset.sum_eq_single (idx22 0 0 (by decide) (by decide))]
    · simp [ce4A, basisTensor22_entry, ce4Y₁, ce4_h00_10, ce4_h00_11]
    · intro j _ hj; simp [ce4A, basisTensor22_entry, hj]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hY₁_orth_conj : ColsOrthogonalToColSpace (conjTranspose ce4A) ce4Y₁ := by
    dsimp only [ce4A]; rw [basisTensor22_conjTranspose]; exact hY₁_orth
  have hδA_eq : δA =
      (8 : ℂ) • basisTensor22 1 0 1 0 (by decide) (by decide) (by decide) (by decide) +
        ((1 / 250 : ℝ) : ℂ) •
          basisTensor22 1 1 1 1 (by decide) (by decide) (by decide) (by decide) := by
    have hU' : U = ce4Y₁ := zero_add ce4Y₁
    have hV' : V = conjTranspose ce4Y₁ := by simp [V]
    dsimp only [δA]
    rw [hU', hV']
    ext i j
    rw [einsteinProd_entry]
    have hin1 : ∀ k₁ ∈ (Finset.univ : Finset ((m : Fin 2) → Fin (![1, 2] m))),
        k₁ ∉ ({idx12 0 (by decide), idx12 1 (by decide)} : Finset _) → False := by
      intro k₁ _ hk; rcases ce4_hk_univ k₁ with rfl | rfl <;> simp at hk
    rw [← Finset.sum_subset (Finset.subset_univ
      {idx12 0 (by decide), idx12 1 (by decide)}) (fun k₁ hk₁ hn ↦ absurd hn (hin1 k₁ hk₁)),
      Finset.sum_pair ce4_hk_ne]
    simp only [einsteinProd_entry]
    rw [← Finset.sum_subset (Finset.subset_univ
      {idx12 0 (by decide), idx12 1 (by decide)}) (fun k₂ hk₂ hn ↦ absurd hn (hin1 k₂ hk₂)),
      Finset.sum_pair ce4_hk_ne,
      ← Finset.sum_subset (Finset.subset_univ
        {idx12 0 (by decide), idx12 1 (by decide)}) (fun k₂ hk₂ hn ↦ absurd hn (hin1 k₂ hk₂)),
      Finset.sum_pair ce4_hk_ne]
    simp only [add_entry, smul_entry, basisTensor22_entry, conjTranspose_entry]
    by_cases hi10 : i = idx22 1 0 (by decide) (by decide) <;>
      by_cases hi11 : i = idx22 1 1 (by decide) (by decide) <;>
      by_cases hj10 : j = idx22 1 0 (by decide) (by decide) <;>
      by_cases hj11 : j = idx22 1 1 (by decide) (by decide) <;>
      simp_all [ce4Y₁, ce4B, ce4_hk_ne, ce4_hk_ne.symm, ce4_h10_11.symm] <;> norm_num
  have hS_eq : ce4A + δA =
      basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide) +
        (8 : ℂ) • basisTensor22 1 0 1 0 (by decide) (by decide) (by decide) (by decide) +
        ((1 / 250 : ℝ) : ℂ) •
          basisTensor22 1 1 1 1 (by decide) (by decide) (by decide) (by decide) := by
    rw [hδA_eq]; dsimp only [ce4A]; abel
  have hS_mpInv : mpInv (ce4A + δA) = ce4Sinv := by rw [hS_eq]; exact ce4_S_mpInv
  have hY_eq_mp : Y = einsteinProd (mpInv (ce4A + δA)) (ce4A + ce4δD) := by
    rw [hS_mpInv]
    ext i k
    rw [einsteinProd_entry]
    have hin : ∀ j ∈ (Finset.univ : Finset ((m : Fin 2) → Fin (![2, 2] m))),
        j ∉ ({idx22 0 0 (by decide) (by decide), idx22 1 1 (by decide) (by decide)} : Finset _) →
        ce4Sinv.entry i j * (ce4A + ce4δD).entry j k = 0 := by
      intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [ce4δD, ce4A, add_entry, basisTensor22_entry, hj.1, hj.2]
    rw [← Finset.sum_subset (Finset.subset_univ
      {idx22 0 0 (by decide) (by decide), idx22 1 1 (by decide) (by decide)}) hin,
      Finset.sum_pair ce4_h00_11]
    simp only [Y, ce4δD, ce4A, ce4Sinv, add_entry, smul_entry, basisTensor22_entry]
    by_cases hi00 : i = idx22 0 0 (by decide) (by decide) <;>
      by_cases hi10 : i = idx22 1 0 (by decide) (by decide) <;>
      by_cases hi11 : i = idx22 1 1 (by decide) (by decide) <;>
      by_cases hk00 : k = idx22 0 0 (by decide) (by decide) <;>
      simp [hi00, hi10, hi11, hk00, ce4_h00_10, ce4_h00_10.symm, ce4_h00_11, ce4_h00_11.symm,
        ce4_h10_11, ce4_h10_11.symm]
  obtain ⟨hAX, hX_min, hD_ne⟩ := basisTensor22_00_setup
  have hPert : einsteinProd (ce4A + δA) Y = ce4A + ce4δD := by
    rw [hS_eq]
    exact ce4_pert_eq ce4_h00_10 ce4_h00_11 ce4_h10_11
  have hY_min : ∀ Z, einsteinProd (ce4A + δA) Z = ce4A + ce4δD →
      frobeniusNorm Y ≤ frobeniusNorm Z := by
    intro Z hZ
    rw [hY_eq_mp]
    exact frobeniusNorm_mpInv_einsteinProd_le hZ
  have hE₁Y₁ : einsteinProd (conjTranspose (auxTensorE ce4Y₁)) ce4Y₁ =
      identityTensor ![1, 2] ℂ :=
    einsteinProd_conjTranspose_auxTensorE_eq_identity hY₁Y₁
  have hY₁E₁ : einsteinProd (conjTranspose ce4Y₁) (auxTensorE ce4Y₁) =
      identityTensor ![1, 2] ℂ :=
    einsteinProd_conjTranspose_self_auxTensorE_eq_identity hY₁Y₁
  have h31 : einsteinProd (einsteinProd (einsteinProd (einsteinProd (auxTensorE ce4Y₁)
      (mpInv ce4B)) (conjTranspose (auxTensorE ce4Y₁))) ce4Y₁) ce4B = auxTensorE ce4Y₁ := by
    rw [einsteinProd_assoc (einsteinProd (auxTensorE ce4Y₁) (mpInv ce4B)) _ ce4Y₁, hE₁Y₁,
      einsteinProd_identityTensor, einsteinProd_assoc, hB.mpInv_eq_tensorInv,
      hB.tensorInv_einsteinProd, einsteinProd_identityTensor]
  have h32 : einsteinProd (einsteinProd (einsteinProd (0 : EinsteinTensor ![2, 2] ![1, 2] ℂ)
      (conjTranspose (auxTensorE ce4Y₁))) ce4Y₁) ce4B = einsteinProd 0 ce4B := by simp
  have h33 : einsteinProd (einsteinProd ce4Y₁ (conjTranspose (auxTensorE ce4Y₁))) ce4Y₁ =
      ce4Y₁ := by
    rw [einsteinProd_assoc, hE₁Y₁, einsteinProd_identityTensor]
  have h41 : einsteinProd (einsteinProd (einsteinProd (einsteinProd ce4B (conjTranspose ce4Y₁))
      (auxTensorE ce4Y₁)) (mpInv ce4B)) (conjTranspose (auxTensorE ce4Y₁)) =
      conjTranspose (auxTensorE ce4Y₁) := by
    rw [einsteinProd_assoc ce4B (conjTranspose ce4Y₁) (auxTensorE ce4Y₁), hY₁E₁,
      einsteinProd_identityTensor, hB.mpInv_eq_tensorInv, hB.einsteinProd_tensorInv,
      identityTensor_einsteinProd]
  have h42 : einsteinProd (einsteinProd (einsteinProd ce4B (conjTranspose ce4Y₁))
      (auxTensorE ce4Y₁)) (conjTranspose (0 : EinsteinTensor ![2, 2] ![1, 2] ℂ)) =
      einsteinProd ce4B (conjTranspose 0) := by simp
  have h43 : einsteinProd (einsteinProd (auxTensorE ce4Y₁) (conjTranspose ce4Y₁))
      (auxTensorE ce4Y₁) = auxTensorE ce4Y₁ := by
    rw [einsteinProd_assoc, hY₁E₁, einsteinProd_identityTensor]
  have hNormA : frobeniusNorm ce4A = 1 := frobeniusNorm_basisTensor22 0 0 0 0 _ _ _ _
  have hNormAp : frobeniusNorm (mpInv ce4A) = 1 := by
    change frobeniusNorm
      (mpInv (basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide))) = 1
    rw [basisTensor22_mpInv]; exact frobeniusNorm_basisTensor22 0 0 0 0 _ _ _ _
  have hNormδD : frobeniusNorm ce4δD = 1 := frobeniusNorm_basisTensor22 1 1 0 0 _ _ _ _
  have hYX_norm : frobeniusNorm (Y - ce4A) = 250 := by
    dsimp only [Y]
    rw [add_sub_cancel_left, frobeniusNorm_smul, hNormδD]
    norm_num
  have hV_eq : conjTranspose V = (0 : EinsteinTensor ![2, 2] ![1, 2] ℂ) + ce4Y₁ := by
    dsimp only [V]; rw [conjTranspose_conjTranspose]
  have hX₁_le : frobeniusNorm (0 : EinsteinTensor ![2, 2] ![1, 2] ℂ) ≤ 1 * frobeniusNorm ce4A := by
    rw [frobeniusNorm_zero, hNormA]; norm_num
  have hδD_D : frobeniusNorm ce4δD ≤ 1 * frobeniusNorm ce4A := by
    rw [hNormδD, hNormA]; norm_num
  have hδD_B : frobeniusNorm ce4δD ≤ 1 * frobeniusNorm ce4B := by
    rw [hNormδD, one_mul]; exact (by norm_num : (1 : ℝ) ≤ 2).trans ce4_normB_ge
  have hIneq :
      (1 + 1 : ℝ) * frobeniusNorm ce4A ^ 3 *
          (2 * 1 ^ 2 * frobeniusNorm (mpInv ce4A) +
            1 ^ 3 * frobeniusNorm ce4A +
            1 ^ 4 * frobeniusNorm ce4A ^ 2 * frobeniusNorm (mpInv ce4A)) +
        1 * frobeniusNorm ce4A * frobeniusNorm (mpInv ce4A) <
        frobeniusNorm (Y - ce4A) / frobeniusNorm ce4A := by
    rw [hNormA, hNormAp, hYX_norm]
    norm_num
  have hU_eq : U = (0 : EinsteinTensor ![2, 2] ![1, 2] ℂ) + ce4Y₁ := rfl
  have hδA_eq' : δA = einsteinProd U (einsteinProd ce4B V) := rfl
  refine ⟨hAX, hX_min, hD_ne, hPert, hY_min, hB, hδA_eq', hU_eq, colsInColSpace_zero ce4A,
    hY₁_orth, hV_eq, colsInColSpace_zero (conjTranspose ce4A), hY₁_orth_conj, hY₁Y₁, hY₁Y₁, ?_⟩
  exact ⟨h31, h32, h33, h41, h42, h43, hX₁_le, hX₁_le, hNormE₁, hNormE₁, hδD_D, hδD_B, hIneq⟩

/-- Joint intended-domain non-vacuity witness for `sensitivity_bound_complex`: there exist a
singular non-zero order-4 complex tensor `A : EinsteinTensor ![2, 2] ![2, 2] ℂ`, non-zero
`D` and `δD`, invertible `B : EinsteinTensor ![1, 1] ![1, 1] ℂ`, non-zero components
`X₁`, `Y₁`, `X₂`, `Y₂` with non-real complex entries, and distinct minimum-norm solutions `X ≠ Y`
simultaneously satisfying every hypothesis (and the conclusion) of `sensitivity_bound_complex`. -/
theorem exists_nondegenerate_sensitivity_witness_complex :
    ∃ (A δA : EinsteinTensor ![2, 2] ![2, 2] ℂ)
      (B : EinsteinTensor ![1, 1] ![1, 1] ℂ)
      (U X₁ Y₁ : EinsteinTensor ![2, 2] ![1, 1] ℂ)
      (V : EinsteinTensor ![1, 1] ![2, 2] ℂ)
      (X₂ Y₂ : EinsteinTensor ![2, 2] ![1, 1] ℂ)
      (D δD X Y : EinsteinTensor ![2, 2] ![2, 2] ℂ)
      (ε_A ε_D : ℝ),
      A ≠ 0 ∧ ¬ IsInvertibleTensor A ∧ D ≠ 0 ∧ δD ≠ 0 ∧ IsInvertibleTensor B ∧
      X₁ ≠ 0 ∧ Y₁ ≠ 0 ∧ X₂ ≠ 0 ∧ Y₂ ≠ 0 ∧ X ≠ Y ∧
      einsteinProd A X = D ∧
      (∀ Z, einsteinProd A Z = D → frobeniusNorm X ≤ frobeniusNorm Z) ∧
      einsteinProd (A + δA) Y = D + δD ∧
      (∀ Z, einsteinProd (A + δA) Z = D + δD → frobeniusNorm Y ≤ frobeniusNorm Z) ∧
      δA = einsteinProd U (einsteinProd B V) ∧
      U = X₁ + Y₁ ∧ ColsInColSpace A X₁ ∧ ColsOrthogonalToColSpace A Y₁ ∧
      conjTranspose V = X₂ + Y₂ ∧
      ColsInColSpace (conjTranspose A) X₂ ∧ ColsOrthogonalToColSpace (conjTranspose A) Y₂ ∧
      einsteinProd (einsteinProd (einsteinProd (einsteinProd (auxTensorE Y₂) (mpInv B))
        (conjTranspose (auxTensorE Y₁))) Y₁) B = auxTensorE Y₂ ∧
      einsteinProd (einsteinProd (einsteinProd X₁ (conjTranspose (auxTensorE Y₁))) Y₁) B =
        einsteinProd X₁ B ∧
      einsteinProd (einsteinProd Y₁ (conjTranspose (auxTensorE Y₁))) Y₁ = Y₁ ∧
      einsteinProd (einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂))
        (auxTensorE Y₂)) (mpInv B)) (conjTranspose (auxTensorE Y₁)) =
        conjTranspose (auxTensorE Y₁) ∧
      einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂)) (auxTensorE Y₂))
        (conjTranspose X₂) = einsteinProd B (conjTranspose X₂) ∧
      einsteinProd (einsteinProd (auxTensorE Y₂) (conjTranspose Y₂)) (auxTensorE Y₂) =
        auxTensorE Y₂ ∧
      frobeniusNorm X₁ ≤ ε_A * frobeniusNorm A ∧
      frobeniusNorm X₂ ≤ ε_A * frobeniusNorm A ∧
      frobeniusNorm (auxTensorE Y₁) ≤ ε_A * frobeniusNorm A ∧
      frobeniusNorm (auxTensorE Y₂) ≤ ε_A * frobeniusNorm A ∧
      frobeniusNorm (mpInv B) ≤ ε_A * frobeniusNorm A ∧
      frobeniusNorm δD ≤ ε_D * frobeniusNorm D ∧
      frobeniusNorm (Y - X) / frobeniusNorm X ≤
        (1 + ε_D) * frobeniusNorm A ^ 3 *
            (2 * ε_A ^ 2 * frobeniusNorm (mpInv A) +
              ε_A ^ 3 * frobeniusNorm A +
              ε_A ^ 4 * frobeniusNorm A ^ 2 * frobeniusNorm (mpInv A)) +
          ε_D * frobeniusNorm A * frobeniusNorm (mpInv A) := by
  let A := basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide)
  let B := identityTensor ![1, 1] ℂ
  let e00 : EinsteinTensor ![2, 2] ![1, 1] ℂ :=
    ⟨fun i _ ↦ if i = idx22 0 0 (by decide) (by decide) then 1 else 0⟩
  let e10 : EinsteinTensor ![2, 2] ![1, 1] ℂ :=
    ⟨fun i _ ↦ if i = idx22 1 0 (by decide) (by decide) then 1 else 0⟩
  let X₁ : EinsteinTensor ![2, 2] ![1, 1] ℂ := Complex.I • e00
  let Y₁ : EinsteinTensor ![2, 2] ![1, 1] ℂ := Complex.I • e10
  let X₂ : EinsteinTensor ![2, 2] ![1, 1] ℂ := Complex.I • e00
  let Y₂ : EinsteinTensor ![2, 2] ![1, 1] ℂ := Complex.I • e10
  let U := X₁ + Y₁
  let V := conjTranspose (X₂ + Y₂)
  let δA := einsteinProd U (einsteinProd B V)
  let D : EinsteinTensor ![2, 2] ![2, 2] ℂ :=
    Complex.I • basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide)
  let δD : EinsteinTensor ![2, 2] ![2, 2] ℂ :=
    Complex.I • basisTensor22 1 0 0 0 (by decide) (by decide) (by decide) (by decide)
  let X := D
  let Y := δD
  let ε_A : ℝ := 1
  let ε_D : ℝ := 1
  refine ⟨A, δA, B, U, X₁, Y₁, V, X₂, Y₂, D, δD, X, Y, ε_A, ε_D, ?_⟩
  have h00_10 : idx22 0 0 (by decide) (by decide) ≠ idx22 1 0 (by decide) (by decide) := by
    intro h; have h0 := congrArg (fun v ↦ (v 0 : ℕ)) h; simp [idx22_0] at h0
  have hA_ne : A ≠ 0 :=
    basisTensor22_ne_zero 0 0 0 0 (by decide) (by decide) (by decide) (by decide)
  have hA_sing : ¬ IsInvertibleTensor A := by
    rw [isInvertibleTensor_iff]
    rintro ⟨W, hAW, _⟩
    have h1 := congrArg (fun T ↦ T.entry (idx22 1 0 (by decide) (by decide))
      (idx22 1 0 (by decide) (by decide))) hAW
    rw [einsteinProd_entry, identityTensor_entry_self] at h1
    have hz : (∑ j, A.entry (idx22 1 0 (by decide) (by decide)) j *
        W.entry j (idx22 1 0 (by decide) (by decide))) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [A, basisTensor22_entry, h00_10.symm]
    rw [hz] at h1
    exact zero_ne_one h1
  have hD_ne : D ≠ 0 := by
    intro h
    have hent := congrArg (fun T ↦ T.entry (idx22 0 0 (by decide) (by decide))
      (idx22 0 0 (by decide) (by decide))) h
    simp [D, basisTensor22_entry] at hent
  have hδD_ne : δD ≠ 0 := by
    intro h
    have hent := congrArg (fun T ↦ T.entry (idx22 1 0 (by decide) (by decide))
      (idx22 0 0 (by decide) (by decide))) h
    simp [δD, basisTensor22_entry] at hent
  have hB : IsInvertibleTensor B := isInvertibleTensor_identityTensor ![1, 1] ℂ
  have hX₁_ne : X₁ ≠ 0 := by
    intro h
    have hent := congrArg (fun T ↦ T.entry (idx22 0 0 (by decide) (by decide)) idx11) h
    simp [X₁, e00] at hent
  have hY₁_ne : Y₁ ≠ 0 := by
    intro h
    have hent := congrArg (fun T ↦ T.entry (idx22 1 0 (by decide) (by decide)) idx11) h
    simp [Y₁, e10] at hent
  have hXY_ne : X ≠ Y := by
    intro h
    have hent := congrArg (fun T ↦ T.entry (idx22 0 0 (by decide) (by decide))
      (idx22 0 0 (by decide) (by decide))) h
    simp [X, Y, D, δD, basisTensor22_entry, h00_10] at hent
  have he00_norm : frobeniusNorm e00 = 1 := by
    rw [frobeniusNorm_eq_sqrt_sum_norm_sq, Finset.sum_eq_single (idx22 0 0 (by decide) (by decide))]
    · rw [Finset.sum_eq_single idx11]
      · simp [e00]
      · intro j _ hj; exact absurd (fin11_eq j idx11) hj
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [e00, hi]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have he10_norm : frobeniusNorm e10 = 1 := by
    rw [frobeniusNorm_eq_sqrt_sum_norm_sq, Finset.sum_eq_single (idx22 1 0 (by decide) (by decide))]
    · rw [Finset.sum_eq_single idx11]
      · simp [e10]
      · intro j _ hj; exact absurd (fin11_eq j idx11) hj
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [e10, hi]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have he10_sq : einsteinProd (conjTranspose e10) e10 = identityTensor ![1, 1] ℂ := by
    ext l₁ l₂
    rw [fin11_eq l₁ idx11, fin11_eq l₂ idx11, einsteinProd_entry, identityTensor_entry_self,
      Finset.sum_eq_single (idx22 1 0 (by decide) (by decide))]
    · simp [e10]
    · intro i _ hi; simp [e10, hi]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hY₁_gram : einsteinProd (conjTranspose Y₁) Y₁ = identityTensor ![1, 1] ℂ := by
    dsimp only [Y₁]
    rw [conjTranspose_smul, smul_einsteinProd, einsteinProd_smul, smul_smul, he10_sq]
    simp
  have hY₁Y₁ : IsInvertibleTensor (einsteinProd (conjTranspose Y₁) Y₁) := by
    rw [hY₁_gram]; exact isInvertibleTensor_identityTensor ![1, 1] ℂ
  have hE₁_eq : auxTensorE Y₁ = Y₁ := by
    rw [auxTensorE_eq_einsteinProd_tensorInv hY₁Y₁, hY₁_gram, tensorInv_identityTensor,
      einsteinProd_identityTensor]
  have hX₁_col : ColsInColSpace A X₁ := by
    refine colsInColSpace_iff_exists_einsteinProd.mpr ⟨X₁, ?_⟩
    ext i l
    rw [einsteinProd_entry, Finset.sum_eq_single (idx22 0 0 (by decide) (by decide))]
    · simp only [A, X₁, smul_entry, basisTensor22_entry, e00]
      by_cases hi : i = idx22 0 0 (by decide) (by decide) <;> simp [hi]
    · intro j _ hj; simp [A, basisTensor22_entry, hj]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hY₁_orth : ColsOrthogonalToColSpace A Y₁ := by
    rw [colsOrthogonalToColSpace_iff_einsteinProd_conjTranspose_eq_zero]
    ext i l
    rw [einsteinProd_entry, zero_entry, Finset.sum_eq_single (idx22 0 0 (by decide) (by decide))]
    · simp [A, Y₁, basisTensor22_entry, e10, h00_10]
    · intro j _ hj; simp [A, basisTensor22_entry, hj]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hX₂_col : ColsInColSpace (conjTranspose A) X₂ := by
    dsimp only [A]; rw [basisTensor22_conjTranspose]; exact hX₁_col
  have hY₂_orth : ColsOrthogonalToColSpace (conjTranspose A) Y₂ := by
    dsimp only [A]; rw [basisTensor22_conjTranspose]; exact hY₁_orth
  have hδA_eq :
      δA = basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide) +
        basisTensor22 0 0 1 0 (by decide) (by decide) (by decide) (by decide) +
        basisTensor22 1 0 0 0 (by decide) (by decide) (by decide) (by decide) +
        basisTensor22 1 0 1 0 (by decide) (by decide) (by decide) (by decide) := by
    dsimp only [δA, B, U, V, X₁, Y₁, X₂, Y₂]
    rw [identityTensor_einsteinProd]
    ext i j
    rw [einsteinProd_entry, Finset.sum_eq_single idx11]
    · simp only [add_entry, conjTranspose_entry, smul_entry, e00, e10, basisTensor22_entry,
        smul_eq_mul, star_add, star_mul, Complex.star_def, Complex.conj_I]
      by_cases hi0 : i = idx22 0 0 (by decide) (by decide) <;>
        by_cases hi1 : i = idx22 1 0 (by decide) (by decide) <;>
        by_cases hj0 : j = idx22 0 0 (by decide) (by decide) <;>
        by_cases hj1 : j = idx22 1 0 (by decide) (by decide) <;>
        simp [hi0, hi1, hj0, hj1, h00_10, h00_10.symm]
    · intro l _ hl; exact absurd (fin11_eq l idx11) hl
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hS_eq : A + δA =
      (2 : ℂ) • basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide) +
        basisTensor22 0 0 1 0 (by decide) (by decide) (by decide) (by decide) +
        basisTensor22 1 0 0 0 (by decide) (by decide) (by decide) (by decide) +
        basisTensor22 1 0 1 0 (by decide) (by decide) (by decide) (by decide) := by
    rw [hδA_eq]; dsimp only [A]; ext i j; simp; ring
  let Sinv : EinsteinTensor ![2, 2] ![2, 2] ℂ :=
    basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide) +
      (-1 : ℂ) • basisTensor22 0 0 1 0 (by decide) (by decide) (by decide) (by decide) +
      (-1 : ℂ) • basisTensor22 1 0 0 0 (by decide) (by decide) (by decide) (by decide) +
      (2 : ℂ) • basisTensor22 1 0 1 0 (by decide) (by decide) (by decide) (by decide)
  have hS_mpInv : mpInv (A + δA) = Sinv := by
    set P := basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide) +
      basisTensor22 1 0 1 0 (by decide) (by decide) (by decide) (by decide)
    have hST : einsteinProd (A + δA) Sinv = P := by
      rw [hS_eq]
      ext i k
      simp only [einsteinProd_entry, Sinv, P, add_entry, smul_entry, basisTensor22_entry]
      have hin : ∀ j ∈ (Finset.univ : Finset ((m : Fin 2) → Fin (![2, 2] m))),
          j ∉ ({idx22 0 0 (by decide) (by decide), idx22 1 0 (by decide) (by decide)} : Finset _) →
          (((2 : ℂ) •
              (if i = idx22 0 0 (by decide) (by decide) ∧ j = idx22 0 0 (by decide) (by decide)
                then (1 : ℂ) else 0)) +
            (if i = idx22 0 0 (by decide) (by decide) ∧ j = idx22 1 0 (by decide) (by decide)
              then (1 : ℂ) else 0) +
            (if i = idx22 1 0 (by decide) (by decide) ∧ j = idx22 0 0 (by decide) (by decide)
              then (1 : ℂ) else 0) +
            (if i = idx22 1 0 (by decide) (by decide) ∧ j = idx22 1 0 (by decide) (by decide)
              then (1 : ℂ) else 0)) *
            ((if j = idx22 0 0 (by decide) (by decide) ∧ k = idx22 0 0 (by decide) (by decide)
                then (1 : ℂ) else 0) +
              (-1 : ℂ) •
                (if j = idx22 0 0 (by decide) (by decide) ∧ k = idx22 1 0 (by decide) (by decide)
                  then (1 : ℂ) else 0) +
              (-1 : ℂ) •
                (if j = idx22 1 0 (by decide) (by decide) ∧ k = idx22 0 0 (by decide) (by decide)
                  then (1 : ℂ) else 0) +
              (2 : ℂ) •
                (if j = idx22 1 0 (by decide) (by decide) ∧ k = idx22 1 0 (by decide) (by decide)
                  then (1 : ℂ) else 0)) = 0 := by
        intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [hj.1, hj.2]
      rw [← Finset.sum_subset (Finset.subset_univ
        {idx22 0 0 (by decide) (by decide), idx22 1 0 (by decide) (by decide)}) hin,
        Finset.sum_pair h00_10]
      by_cases hi0 : i = idx22 0 0 (by decide) (by decide) <;>
        by_cases hi1 : i = idx22 1 0 (by decide) (by decide) <;>
        by_cases hk0 : k = idx22 0 0 (by decide) (by decide) <;>
        by_cases hk1 : k = idx22 1 0 (by decide) (by decide) <;>
        simp [hi0, hi1, hk0, hk1, h00_10, h00_10.symm] <;> ring
    have hTS : einsteinProd Sinv (A + δA) = P := by
      rw [hS_eq]
      ext i k
      simp only [einsteinProd_entry, Sinv, P, add_entry, smul_entry, basisTensor22_entry]
      have hin : ∀ j ∈ (Finset.univ : Finset ((m : Fin 2) → Fin (![2, 2] m))),
          j ∉ ({idx22 0 0 (by decide) (by decide), idx22 1 0 (by decide) (by decide)} : Finset _) →
          ((if i = idx22 0 0 (by decide) (by decide) ∧ j = idx22 0 0 (by decide) (by decide)
              then (1 : ℂ) else 0) +
            (-1 : ℂ) •
              (if i = idx22 0 0 (by decide) (by decide) ∧ j = idx22 1 0 (by decide) (by decide)
                then (1 : ℂ) else 0) +
            (-1 : ℂ) •
              (if i = idx22 1 0 (by decide) (by decide) ∧ j = idx22 0 0 (by decide) (by decide)
                then (1 : ℂ) else 0) +
            (2 : ℂ) •
              (if i = idx22 1 0 (by decide) (by decide) ∧ j = idx22 1 0 (by decide) (by decide)
                then (1 : ℂ) else 0)) *
            (((2 : ℂ) •
                (if j = idx22 0 0 (by decide) (by decide) ∧ k = idx22 0 0 (by decide) (by decide)
                  then (1 : ℂ) else 0)) +
              (if j = idx22 0 0 (by decide) (by decide) ∧ k = idx22 1 0 (by decide) (by decide)
                then (1 : ℂ) else 0) +
              (if j = idx22 1 0 (by decide) (by decide) ∧ k = idx22 0 0 (by decide) (by decide)
                then (1 : ℂ) else 0) +
              (if j = idx22 1 0 (by decide) (by decide) ∧ k = idx22 1 0 (by decide) (by decide)
                then (1 : ℂ) else 0)) = 0 := by
        intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [hj.1, hj.2]
      rw [← Finset.sum_subset (Finset.subset_univ
        {idx22 0 0 (by decide) (by decide), idx22 1 0 (by decide) (by decide)}) hin,
        Finset.sum_pair h00_10]
      by_cases hi0 : i = idx22 0 0 (by decide) (by decide) <;>
        by_cases hi1 : i = idx22 1 0 (by decide) (by decide) <;>
        by_cases hk0 : k = idx22 0 0 (by decide) (by decide) <;>
        by_cases hk1 : k = idx22 1 0 (by decide) (by decide) <;>
        simp [hi0, hi1, hk0, hk1, h00_10, h00_10.symm] <;> ring
    have hPH : conjTranspose P = P := by
      simp only [P, conjTranspose_add, basisTensor22_conjTranspose]
    have hPmul : ∀ M : EinsteinTensor ![2, 2] ![2, 2] ℂ,
        (∀ j k, j ≠ idx22 0 0 (by decide) (by decide) →
          j ≠ idx22 1 0 (by decide) (by decide) → M.entry j k = 0) →
        einsteinProd P M = M := by
      intro M hM
      ext i k
      rw [einsteinProd_entry]
      have hin : ∀ j ∈ (Finset.univ : Finset ((m : Fin 2) → Fin (![2, 2] m))),
          j ∉ ({idx22 0 0 (by decide) (by decide), idx22 1 0 (by decide) (by decide)} : Finset _) →
          P.entry i j * M.entry j k = 0 := by
        intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        rw [hM j k hj.1 hj.2, mul_zero]
      rw [← Finset.sum_subset (Finset.subset_univ
        {idx22 0 0 (by decide) (by decide), idx22 1 0 (by decide) (by decide)}) hin,
        Finset.sum_pair h00_10]
      simp only [P, add_entry, basisTensor22_entry]
      by_cases hi0 : i = idx22 0 0 (by decide) (by decide)
      · subst hi0; simp [h00_10, h00_10.symm]
      · by_cases hi1 : i = idx22 1 0 (by decide) (by decide)
        · subst hi1; simp [h00_10, h00_10.symm]
        · simp only [hi0, hi1, ↓reduceIte, false_and, add_zero, zero_mul]
          exact (hM i k hi0 hi1).symm
    have hIsMP : IsMoorePenroseTensor (A + δA) Sinv := by
      rw [isMoorePenroseTensor_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hST]; apply hPmul; intro j k hj0 hj1
        rw [hS_eq]; simp [basisTensor22_entry, hj0, hj1]
      · rw [hTS]; apply hPmul; intro j k hj0 hj1
        simp [Sinv, basisTensor22_entry, hj0, hj1]
      · rw [hST, hPH]
      · rw [hTS, hPH]
    exact mpInv_eq_iff_isMoorePenroseTensor.mpr hIsMP
  have hY_eq_mp : Y = einsteinProd (mpInv (A + δA)) (D + δD) := by
    rw [hS_mpInv]
    ext i k
    simp only [Y, D, δD, Sinv, einsteinProd_entry, add_entry, smul_entry, basisTensor22_entry]
    have hin : ∀ j ∈ (Finset.univ : Finset ((m : Fin 2) → Fin (![2, 2] m))),
        j ∉ ({idx22 0 0 (by decide) (by decide), idx22 1 0 (by decide) (by decide)} : Finset _) →
        ((if i = idx22 0 0 (by decide) (by decide) ∧ j = idx22 0 0 (by decide) (by decide)
            then (1 : ℂ) else 0) +
          (-1 : ℂ) •
            (if i = idx22 0 0 (by decide) (by decide) ∧ j = idx22 1 0 (by decide) (by decide)
              then (1 : ℂ) else 0) +
          (-1 : ℂ) •
            (if i = idx22 1 0 (by decide) (by decide) ∧ j = idx22 0 0 (by decide) (by decide)
              then (1 : ℂ) else 0) +
          (2 : ℂ) •
            (if i = idx22 1 0 (by decide) (by decide) ∧ j = idx22 1 0 (by decide) (by decide)
              then (1 : ℂ) else 0)) *
          (Complex.I •
              (if j = idx22 0 0 (by decide) (by decide) ∧ k = idx22 0 0 (by decide) (by decide)
                then (1 : ℂ) else 0) +
            Complex.I •
              (if j = idx22 1 0 (by decide) (by decide) ∧ k = idx22 0 0 (by decide) (by decide)
                then (1 : ℂ) else 0)) = 0 := by
      intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [hj.1, hj.2]
    rw [← Finset.sum_subset (Finset.subset_univ
      {idx22 0 0 (by decide) (by decide), idx22 1 0 (by decide) (by decide)}) hin,
      Finset.sum_pair h00_10]
    by_cases hi0 : i = idx22 0 0 (by decide) (by decide) <;>
      by_cases hi1 : i = idx22 1 0 (by decide) (by decide) <;>
      by_cases hk0 : k = idx22 0 0 (by decide) (by decide) <;>
      simp [hi0, hi1, hk0, h00_10, h00_10.symm]; ring
  have hAX : einsteinProd A X = D := by
    dsimp only [A, X, D]; rw [einsteinProd_smul, basisTensor22_sq]
  have hX_min : ∀ Z, einsteinProd A Z = D → frobeniusNorm X ≤ frobeniusNorm Z := by
    intro Z hZ
    have hmp := frobeniusNorm_mpInv_einsteinProd_le hZ
    have hmpA : einsteinProd (mpInv A) D = X := by
      dsimp only [A, D, X]; rw [basisTensor22_mpInv, einsteinProd_smul, basisTensor22_sq]
    rwa [hmpA] at hmp
  have hPert : einsteinProd (A + δA) Y = D + δD := by
    rw [hS_eq]
    ext i k
    simp only [Y, D, δD, einsteinProd_entry, add_entry, smul_entry, basisTensor22_entry]
    have hin : ∀ j ∈ (Finset.univ : Finset ((m : Fin 2) → Fin (![2, 2] m))),
        j ∉ ({idx22 1 0 (by decide) (by decide)} : Finset _) →
        (((2 : ℂ) •
            (if i = idx22 0 0 (by decide) (by decide) ∧ j = idx22 0 0 (by decide) (by decide)
              then (1 : ℂ) else 0)) +
          (if i = idx22 0 0 (by decide) (by decide) ∧ j = idx22 1 0 (by decide) (by decide)
            then (1 : ℂ) else 0) +
          (if i = idx22 1 0 (by decide) (by decide) ∧ j = idx22 0 0 (by decide) (by decide)
            then (1 : ℂ) else 0) +
          (if i = idx22 1 0 (by decide) (by decide) ∧ j = idx22 1 0 (by decide) (by decide)
            then (1 : ℂ) else 0)) *
          (Complex.I •
            (if j = idx22 1 0 (by decide) (by decide) ∧ k = idx22 0 0 (by decide) (by decide)
              then (1 : ℂ) else 0)) = 0 := by
      intro j _ hj; simp only [Finset.mem_singleton] at hj; simp [hj]
    rw [← Finset.sum_subset (Finset.subset_univ {idx22 1 0 (by decide) (by decide)}) hin,
      Finset.sum_singleton]
    by_cases hi0 : i = idx22 0 0 (by decide) (by decide) <;>
      by_cases hi1 : i = idx22 1 0 (by decide) (by decide) <;>
      by_cases hk0 : k = idx22 0 0 (by decide) (by decide) <;>
      simp [hi0, hi1, hk0, h00_10, h00_10.symm]
  have hY_min : ∀ Z, einsteinProd (A + δA) Z = D + δD → frobeniusNorm Y ≤ frobeniusNorm Z := by
    intro Z hZ; rw [hY_eq_mp]; exact frobeniusNorm_mpInv_einsteinProd_le hZ
  have hE₁Y₁ : einsteinProd (conjTranspose (auxTensorE Y₁)) Y₁ = identityTensor ![1, 1] ℂ :=
    einsteinProd_conjTranspose_auxTensorE_eq_identity hY₁Y₁
  have hY₁E₁ : einsteinProd (conjTranspose Y₁) (auxTensorE Y₁) = identityTensor ![1, 1] ℂ :=
    einsteinProd_conjTranspose_self_auxTensorE_eq_identity hY₁Y₁
  have h31 : einsteinProd (einsteinProd (einsteinProd (einsteinProd (auxTensorE Y₂) (mpInv B))
      (conjTranspose (auxTensorE Y₁))) Y₁) B = auxTensorE Y₂ := by
    dsimp only [Y₂, B]
    rw [einsteinProd_assoc (einsteinProd (auxTensorE Y₁) (mpInv (identityTensor ![1, 1] ℂ))) _ Y₁,
      hE₁Y₁, einsteinProd_identityTensor, mpInv_identityTensor, einsteinProd_identityTensor,
      einsteinProd_identityTensor]
  have h32 : einsteinProd (einsteinProd (einsteinProd X₁ (conjTranspose (auxTensorE Y₁))) Y₁) B =
      einsteinProd X₁ B := by
    rw [einsteinProd_assoc X₁ _ Y₁, hE₁Y₁, einsteinProd_identityTensor]
  have h33 : einsteinProd (einsteinProd Y₁ (conjTranspose (auxTensorE Y₁))) Y₁ = Y₁ := by
    rw [einsteinProd_assoc, hE₁Y₁, einsteinProd_identityTensor]
  have h41 : einsteinProd (einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂))
      (auxTensorE Y₂)) (mpInv B)) (conjTranspose (auxTensorE Y₁)) =
      conjTranspose (auxTensorE Y₁) := by
    dsimp only [Y₂, B]
    rw [identityTensor_einsteinProd, hY₁E₁, mpInv_identityTensor, einsteinProd_identityTensor,
      identityTensor_einsteinProd]
  have h42 : einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂)) (auxTensorE Y₂))
      (conjTranspose X₂) = einsteinProd B (conjTranspose X₂) := by
    dsimp only [Y₂]
    rw [einsteinProd_assoc B (conjTranspose Y₁) (auxTensorE Y₁), hY₁E₁,
      einsteinProd_identityTensor]
  have h43 : einsteinProd (einsteinProd (auxTensorE Y₂) (conjTranspose Y₂)) (auxTensorE Y₂) =
      auxTensorE Y₂ := by
    dsimp only [Y₂]; rw [einsteinProd_assoc, hY₁E₁, einsteinProd_identityTensor]
  have hNormA : frobeniusNorm A = 1 := frobeniusNorm_basisTensor22 0 0 0 0 _ _ _ _
  have hNormAp : frobeniusNorm (mpInv A) = 1 := by
    dsimp only [A]; rw [basisTensor22_mpInv]; exact hNormA
  have hNormD : frobeniusNorm D = 1 := by
    dsimp only [D]; rw [frobeniusNorm_smul, hNormA]; simp
  have hNormδD : frobeniusNorm δD = 1 := by
    dsimp only [δD]; rw [frobeniusNorm_smul, frobeniusNorm_basisTensor22]; simp
  have hNormX₁ : frobeniusNorm X₁ = 1 := by
    dsimp only [X₁]; rw [frobeniusNorm_smul, he00_norm]; simp
  have hNormY₁ : frobeniusNorm Y₁ = 1 := by
    dsimp only [Y₁]; rw [frobeniusNorm_smul, he10_norm]; simp
  have hNormE₁ : frobeniusNorm (auxTensorE Y₁) = 1 := by rw [hE₁_eq, hNormY₁]
  have hNormBp : frobeniusNorm (mpInv B) = 1 := by
    dsimp only [B]; rw [mpInv_identityTensor, frobeniusNorm_identityTensor_11]
  have hNormX₂ : frobeniusNorm X₂ ≤ ε_A * frobeniusNorm A := by
    dsimp only [X₂]; rw [frobeniusNorm_smul, he00_norm, hNormA]; norm_num [ε_A]
  have hNormE₂ : frobeniusNorm (auxTensorE Y₂) ≤ ε_A * frobeniusNorm A := by
    dsimp only [Y₂]; rw [hE₁_eq, hNormY₁, hNormA]; norm_num [ε_A]
  have hNormX₁_le : frobeniusNorm X₁ ≤ ε_A * frobeniusNorm A := by
    rw [hNormX₁, hNormA]; norm_num [ε_A]
  have hNormE₁_le : frobeniusNorm (auxTensorE Y₁) ≤ ε_A * frobeniusNorm A := by
    rw [hNormE₁, hNormA]; norm_num [ε_A]
  have hNormBp_le : frobeniusNorm (mpInv B) ≤ ε_A * frobeniusNorm A := by
    rw [hNormBp, hNormA]; norm_num [ε_A]
  have hNormδD_le : frobeniusNorm δD ≤ ε_D * frobeniusNorm D := by
    rw [hNormδD, hNormD]; norm_num [ε_D]
  have hBound := sensitivity_bound_complex (ε_A := ε_A) (ε_D := ε_D)
    hAX hX_min hD_ne hPert hY_min rfl rfl hX₁_col hY₁_orth (by simp [V]) hX₂_col hY₂_orth
    h31 h32 h33 h41 h42 h43 hNormX₁_le hNormX₂ hNormE₁_le hNormE₂ hNormBp_le hNormδD_le
  exact ⟨hA_ne, hA_sing, hD_ne, hδD_ne, hB, hX₁_ne, hY₁_ne, hX₁_ne, hY₁_ne, hXY_ne,
    hAX, hX_min, hPert, hY_min, rfl, rfl, hX₁_col, hY₁_orth, by simp [V], hX₂_col, hY₂_orth,
    h31, h32, h33, h41, h42, h43,
    hNormX₁_le, hNormX₂, hNormE₁_le, hNormE₂, hNormBp_le, hNormδD_le, hBound⟩

end SensitivityWitnesses

end Papers.arxiv_2007_01816
