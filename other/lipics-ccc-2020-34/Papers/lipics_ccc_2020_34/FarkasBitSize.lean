module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Dadush, Samarth Tiwari, "On the
   Complexity of Branching Proofs", lipics-ccc-2020-34, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2020.34. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2020_34.Defs

import Papers.lipics_ccc_2020_34.LPBitSize
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Sparse Rational Farkas Certificates (Lemma 28 Part 2 and Remark 29)

Formalization of Lemma 28 part 2 and Remark 29 from Daniel Dadush and Samarth Tiwari,
"On the Complexity of Branching Proofs" (LIPIcs CCC 2020).

## Main results

- `farkas_cert_support_bitSize_le`, `farkas_cert_bitSize_le`: Lemma 28 part 2 and Remark 29
  (sparse rational Farkas certificates of support at most `n + 1` and polynomial bit-size).
-/

namespace Papers.lipics_ccc_2020_34

open Optimization Matrix

public section

private lemma bitSizeVec_eq {n : ℕ} (c : Fin n → ℚ) :
    bitSizeVec c = n + ∑ i : Fin n, bitSizeRat (c i) := rfl

private lemma bitSizeMat_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
    bitSizeMat A = m * n + ∑ i : Fin m, ∑ j : Fin n, bitSizeRat (A i j) := rfl

private def IsValidFarkas {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b lam : Fin m → ℝ) : Prop :=
  (∀ i, 0 ≤ lam i) ∧ Aᵀ *ᵥ lam = 0 ∧ lam ⬝ᵥ b < 0

private lemma rational_cofactor_cert {r n : ℕ}
    (AS : Matrix (Fin (r + 1)) (Fin n) ℚ) (g : Fin r ↪ Fin n)
    (hcol_li : LinearIndependent ℝ (fun j : Fin r ↦ fun i : Fin (r + 1) ↦ (AS i (g j) : ℝ)))
    (hcol_span : ∀ j : Fin n, (fun i : Fin (r + 1) ↦ (AS i j : ℝ)) ∈
      Submodule.span ℝ (Set.range fun j' : Fin r ↦ fun i : Fin (r + 1) ↦ (AS i (g j') : ℝ))) :
    ∃ vQ : Fin (r + 1) → ℚ, vQ ≠ 0 ∧ ASᵀ *ᵥ vQ = 0 ∧
      ∀ i : Fin (r + 1), bitSizeRat (vQ i) ≤ 2 * bitSizeMat AS + 3 := by
  classical
  let MQ : Matrix (Fin (r + 1)) (Fin r) ℚ := AS.submatrix id g
  let vQ : Fin (r + 1) → ℚ := fun i ↦ (-1 : ℚ) ^ (i : ℕ) * (MQ.submatrix i.succAbove id).det
  have hvQ_bit (i : Fin (r + 1)) : bitSizeRat (vQ i) ≤ 2 * bitSizeMat AS + 3 := by
    have hdet_bit := bitSizeRat_det_le (MQ.submatrix i.succAbove id)
    let emb : Fin r ↪ Fin (r + 1) := ⟨i.succAbove, i.succAbove_right_injective⟩
    have hmat_le : bitSizeMat (MQ.submatrix i.succAbove id) ≤ bitSizeMat AS :=
      bitSizeMat_submatrix_le AS emb g
    have hsign : bitSizeRat (vQ i) = bitSizeRat ((MQ.submatrix i.succAbove id).det) := by
      dsimp [vQ]
      rcases Nat.even_or_odd (i : ℕ) with ⟨t, ht⟩ | ⟨t, ht⟩
      · have hpow : (-1 : ℚ) ^ (i : ℕ) = 1 := by rw [ht, ← two_mul, pow_mul]; norm_num
        rw [hpow, one_mul]
      · have hpow : (-1 : ℚ) ^ (i : ℕ) = -1 := by rw [ht, pow_add, pow_mul]; norm_num
        rw [hpow, neg_one_mul, bitSizeRat_neg]
    rw [hsign]; omega
  have hMQ_ker : MQᵀ *ᵥ vQ = 0 := by
    ext j; rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    let N : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ :=
      Matrix.of fun i j₀ ↦ Fin.cases (MQ i j) (fun j' ↦ MQ i j') j₀
    have hN_det0 : N.det = 0 := Matrix.det_zero_of_column_eq (i := 0) (j := Fin.succ j)
      (Fin.succ_ne_zero j).symm fun i ↦ by simp [N]
    have hN_exp := Matrix.det_succ_column_zero N
    rw [hN_det0] at hN_exp
    have hsum_eq : ∑ i : Fin (r + 1), (MQᵀ) j i * vQ i =
        ∑ i : Fin (r + 1), (-1 : ℚ) ^ (i : ℕ) * N i 0 *
          (N.submatrix i.succAbove Fin.succ).det := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsub : N.submatrix i.succAbove Fin.succ = MQ.submatrix i.succAbove id := by
        ext a b; simp [N]
      rw [hsub]; simp only [Matrix.transpose_apply, vQ, N, Matrix.of_apply, Fin.cases_zero]; ring
    rw [hsum_eq, ← hN_exp]
  have hAS_ker : ASᵀ *ᵥ vQ = 0 := by
    ext j; rw [Pi.zero_apply]
    have hj := hcol_span j
    rw [Submodule.mem_span_range_iff_exists_fun] at hj
    obtain ⟨c, hc⟩ := hj
    have hR : ((ASᵀ *ᵥ vQ) j : ℝ) = 0 := by
      have hvec (i : Fin (r + 1)) : (AS i j : ℝ) = ∑ j' : Fin r, c j' * (AS i (g j') : ℝ) := by
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using (congrFun hc i).symm
      calc ((ASᵀ *ᵥ vQ) j : ℝ) = ∑ i : Fin (r + 1), (AS i j : ℝ) * (vQ i : ℝ) := by
            simp [Matrix.mulVec, dotProduct]
        _ = ∑ i : Fin (r + 1), (∑ j' : Fin r, c j' * (AS i (g j') : ℝ)) * (vQ i : ℝ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hvec i]
        _ = ∑ j' : Fin r, c j' * ∑ i : Fin (r + 1), (AS i (g j') : ℝ) * (vQ i : ℝ) := by
            simp only [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j' _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_; ring
        _ = ∑ j' : Fin r, c j' * (((MQᵀ *ᵥ vQ) j' : ℚ) : ℝ) := by
            refine Finset.sum_congr rfl fun j' _ ↦ ?_; simp [MQ, Matrix.mulVec, dotProduct]
        _ = 0 := by simp [hMQ_ker]
    exact Rat.cast_eq_zero.mp hR
  let MR : Matrix (Fin (r + 1)) (Fin r) ℝ := ratMat MQ
  have hMR_span : Submodule.span ℝ (Set.range (fun i : Fin (r + 1) ↦ MR i)) = ⊤ := by
    refine span_eq_top_of_forall_dotProduct_eq_zero _ fun w hw ↦ ?_
    have hsum : ∑ j : Fin r, w j • (fun i : Fin (r + 1) ↦ (AS i (g j) : ℝ)) = 0 := by
      ext i; have hwi := hw i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at *
      simpa [MR, MQ, dotProduct, mul_comm] using hwi
    rw [Fintype.linearIndependent_iff] at hcol_li; ext j; exact hcol_li w hsum j
  have himg : Set.range (fun i : Fin (r + 1) ↦ MR i) = MR '' (Set.univ ∪ ∅) := by
    rw [Set.union_empty]
    exact (Set.image_univ (f := fun i : Fin (r + 1) ↦ MR i)).symm
  rw [himg] at hMR_span
  obtain ⟨B, _, _, hBli, hBspan⟩ :=
    exists_linearIndepOn_complement_basis MR (linearIndepOn_empty ℝ MR) hMR_span
  rw [Set.union_empty] at hBli hBspan
  let Bf : Finset (Fin (r + 1)) := B.toFinset
  have hBli' : LinearIndependent ℝ (fun i : B ↦ MR i.1) := hBli.linearIndependent
  have hBspan' : Submodule.span ℝ (Set.range (fun i : B ↦ MR i.1)) = ⊤ := by
    have himgB : Set.range (fun i : B ↦ MR i.1) = MR '' B := by
      ext y; simp only [Set.mem_range, Subtype.exists, exists_prop]; rfl
    rwa [himgB]
  let basB : Module.Basis B ℝ (Fin r → ℝ) := Module.Basis.mk hBli' hBspan'.ge
  have hcard : Bf.card = r := by
    rw [Set.toFinset_card B, ← Module.finrank_eq_card_basis basB, Module.finrank_fin_fun]
  have hcomp_card : (Finset.univ \ Bf).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Bf), Finset.card_univ,
      Fintype.card_fin, hcard]
    omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcomp_card
  have hBf_eq : Bf = Finset.univ.erase i₀ := by
    ext i; have hmem : i ∈ Finset.univ \ Bf ↔ i = i₀ := by rw [hi₀, Finset.mem_singleton]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq] at hmem ⊢
    tauto
  have hsucc_mem (k : Fin r) : i₀.succAbove k ∈ B := by
    have hk : i₀.succAbove k ∈ Finset.univ.erase i₀ :=
      Finset.mem_erase.mpr ⟨Fin.succAbove_ne i₀ k, Finset.mem_univ _⟩
    rw [← hBf_eq] at hk; exact (Set.mem_toFinset).mp hk
  have hfli : LinearIndependent ℝ (fun k : Fin r ↦ (MR.submatrix i₀.succAbove id) k) := by
    have heq : (fun k : Fin r ↦ (MR.submatrix i₀.succAbove id) k) =
        (fun i : B ↦ MR i.1) ∘ (fun k : Fin r ↦ ⟨i₀.succAbove k, hsucc_mem k⟩) := by
      ext k j; simp [Matrix.submatrix_apply]
    rw [heq]; exact hBli'.comp _ fun _ _ hk ↦ i₀.succAbove_right_injective (Subtype.mk.inj hk)
  have hdetQ : (MQ.submatrix i₀.succAbove id).det ≠ 0 := fun h0 ↦
    det_ne_zero_of_linearIndependent_rows _ hfli (by rw [show MR.submatrix i₀.succAbove id =
      ratMat (MQ.submatrix i₀.succAbove id) from rfl, det_ratMat, h0, Rat.cast_zero])
  have hvQ_ne : vQ ≠ 0 := fun h0 ↦ by
    have hi0 := congrFun h0 i₀
    simp only [vQ, Pi.zero_apply, mul_eq_zero, pow_eq_zero_iff', neg_eq_zero, one_ne_zero,
      ne_eq, false_and, false_or] at hi0
    exact hdetQ hi0
  exact ⟨vQ, hvQ_ne, hAS_ker, hvQ_bit⟩

private lemma min_support_ker_one_dim {m n k : ℕ} (hk_pos : 0 < k)
    (A : Matrix (Fin m) (Fin n) ℝ) (b lam₀ : Fin m → ℝ) (hlam₀ : IsValidFarkas A b lam₀)
    (hmin : ∀ lam' : Fin m → ℝ, IsValidFarkas A b lam' →
      (Finset.univ.filter fun i ↦ lam₀ i ≠ 0).card ≤ (Finset.univ.filter fun i ↦ lam' i ≠ 0).card)
    (eS : Fin k ≃o (Finset.univ.filter fun i ↦ lam₀ i ≠ 0)) :
    ∀ v : Fin k → ℝ, ((A.submatrix (fun i ↦ (eS i).1) id)ᵀ *ᵥ v = 0) →
      ∃ t : ℝ, v = t • (fun i ↦ lam₀ (eS i).1) := by
  classical
  let S := Finset.univ.filter fun i ↦ lam₀ i ≠ 0
  let fS : Fin k ↪ Fin m := ⟨fun i ↦ (eS i).1, fun _ _ h ↦ eS.injective (Subtype.ext h)⟩
  let AS : Matrix (Fin k) (Fin n) ℝ := A.submatrix fS id
  let bS : Fin k → ℝ := b ∘ fS
  let lamS : Fin k → ℝ := fun i ↦ lam₀ (fS i)
  have hlamS_pos (i : Fin k) : 0 < lamS i := by
    have hne : lam₀ (fS i) ≠ 0 := (Finset.mem_filter.mp (eS i).2).2
    exact lt_of_le_of_ne (hlam₀.1 (fS i)) hne.symm
  have hAS_ker : ASᵀ *ᵥ lamS = 0 := by
    ext j; rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have heq := sum_sub_eq_sum S eS (fun x : Fin m ↦ A x j * lam₀ x) fun x hx ↦ by
      have h0 : lam₀ x = 0 := by
        by_contra hne; exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      rw [h0, mul_zero]
    have h0 := congrFun hlam₀.2.1 j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at h0 ⊢
    exact heq.trans h0
  have hlamS_b : lamS ⬝ᵥ bS < 0 := by
    have heq := sum_sub_eq_sum S eS (fun x : Fin m ↦ lam₀ x * b x) fun x hx ↦ by
      have h0 : lam₀ x = 0 := by
        by_contra hne; exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      rw [h0, zero_mul]
    calc lamS ⬝ᵥ bS = ∑ x : Fin m, lam₀ x * b x := heq
      _ < 0 := hlam₀.2.2
  have contra_of_u (i₀ : Fin k) (u : Fin k → ℝ) (hu_ker : ASᵀ *ᵥ u = 0)
      (hu_zero : u i₀ = 0) (hu_ne : u ≠ 0) (hu_b : u ⬝ᵥ bS ≤ 0) : False := by
    have extract_smaller : ∃ (lam' : Fin k → ℝ) (j₁ : Fin k),
        (∀ i, 0 ≤ lam' i) ∧ ASᵀ *ᵥ lam' = 0 ∧ lam' ⬝ᵥ bS < 0 ∧ lam' j₁ = 0 := by
      have case_neg (u' : Fin k → ℝ) (hu'_ker : ASᵀ *ᵥ u' = 0)
          (hu'_b : u' ⬝ᵥ bS ≤ 0) (hu'_neg : ∃ j, u' j < 0) :
          ∃ (lam' : Fin k → ℝ) (j₁ : Fin k),
            (∀ i, 0 ≤ lam' i) ∧ ASᵀ *ᵥ lam' = 0 ∧ lam' ⬝ᵥ bS < 0 ∧ lam' j₁ = 0 := by
        let Neg := Finset.univ.filter fun j : Fin k ↦ u' j < 0
        obtain ⟨j₀, hj₀⟩ := hu'_neg
        have hNeg_ne : Neg.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
        let ratios := Neg.image fun j ↦ lamS j / (-u' j)
        have hrat_ne : ratios.Nonempty := hNeg_ne.image _
        let t₀ := ratios.min' hrat_ne
        obtain ⟨j₁, hj₁_mem, hj₁_eq⟩ := Finset.mem_image.mp (Finset.min'_mem ratios hrat_ne)
        have hj₁_neg : u' j₁ < 0 := (Finset.mem_filter.mp hj₁_mem).2
        have ht₀_eq : t₀ = lamS j₁ / (-u' j₁) := hj₁_eq.symm
        have ht₀_pos : 0 < t₀ := by rw [ht₀_eq]; exact div_pos (hlamS_pos j₁) (neg_pos.mpr hj₁_neg)
        refine ⟨lamS + t₀ • u', j₁, fun i ↦ ?_, ?_, ?_, ?_⟩
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hi : u' i < 0
          · have hle : t₀ ≤ lamS i / (-u' i) := Finset.min'_le ratios _
              (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
            have hmul : t₀ * (-u' i) ≤ lamS i := (le_div_iff₀ (neg_pos.mpr hi)).mp hle
            linarith
          · push Not at hi; have := mul_nonneg ht₀_pos.le hi; linarith [hlamS_pos i]
        · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAS_ker, hu'_ker, smul_zero, add_zero]
        · rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
          have := mul_nonneg ht₀_pos.le (neg_nonneg.mpr hu'_b); linarith
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hne0 : u' j₁ ≠ 0 := hj₁_neg.ne
          rw [ht₀_eq]; field_simp [hne0]; ring
      by_cases hneg : ∃ j, u j < 0
      · exact case_neg u hu_ker hu_b hneg
      · push Not at hneg
        rcases lt_or_eq_of_le hu_b with hu_lt | hu_eq
        · exact ⟨u, i₀, hneg, hu_ker, hu_lt, hu_zero⟩
        · have hex_pos : ∃ j, 0 < u j := by
            by_contra hall; push Not at hall
            exact hu_ne (funext fun j ↦ le_antisymm (hall j) (hneg j))
          obtain ⟨j, hj⟩ := hex_pos
          exact case_neg (-u) (by rw [Matrix.mulVec_neg, hu_ker, neg_zero])
            (by rw [neg_dotProduct, hu_eq, neg_zero]) ⟨j, neg_lt_zero.mpr hj⟩
    obtain ⟨lam', j₁, hlam'_nn, hlam'_ker, hlam'_b, hlam'_zero⟩ := extract_smaller
    let lamExt : Fin m → ℝ := fun x ↦ if hx : x ∈ S then lam' (eS.symm ⟨x, hx⟩) else 0
    have hlamExt_eval (i : Fin k) : lamExt (eS i).1 = lam' i := by
      dsimp [lamExt]
      split_ifs with h
      · exact congrArg lam' (eS.symm_apply_apply i)
      · exact absurd (eS i).2 h
    have hlamExt_valid : IsValidFarkas A b lamExt := by
      refine ⟨fun x ↦ ?_, ?_, ?_⟩
      · dsimp [lamExt]; split_ifs; exacts [hlam'_nn _, le_rfl]
      · ext j; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
        have hsum_eq := sum_sub_eq_sum S eS (fun x : Fin m ↦ A x j * lamExt x) fun x hx ↦ by
          simp [lamExt, hx]
        rw [← hsum_eq]
        have h0 := congrFun hlam'_ker j
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at h0
        calc ∑ i : Fin k, A (eS i).1 j * lamExt (eS i).1
            = ∑ i : Fin k, AS i j * lam' i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hlamExt_eval i]; rfl
          _ = 0 := h0
      · have hsum_eq := sum_sub_eq_sum S eS (fun x : Fin m ↦ lamExt x * b x) fun x hx ↦ by
          simp [lamExt, hx]
        calc lamExt ⬝ᵥ b = ∑ i : Fin k, lamExt (eS i).1 * b (eS i).1 := hsum_eq.symm
          _ = lam' ⬝ᵥ bS := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hlamExt_eval i]; rfl
          _ < 0 := hlam'_b
    have hsupp_sub : (Finset.univ.filter fun x ↦ lamExt x ≠ 0) ⊆ S.erase (fS j₁) := by
      intro x hx; have hne := (Finset.mem_filter.mp hx).2
      have hxS : x ∈ S := by by_contra hnot; simp [lamExt, hnot] at hne
      refine Finset.mem_erase.mpr ⟨?_, hxS⟩
      intro heq; subst heq
      have h0 : lamExt (fS j₁) = 0 := (hlamExt_eval j₁).trans hlam'_zero
      exact hne h0
    have hcard_lt : (Finset.univ.filter fun x ↦ lamExt x ≠ 0).card < S.card := by
      calc (Finset.univ.filter fun x ↦ lamExt x ≠ 0).card
          ≤ (S.erase (fS j₁)).card := Finset.card_le_card hsupp_sub
        _ = S.card - 1 := Finset.card_erase_of_mem (eS j₁).2
        _ < S.card :=
          Nat.sub_lt (Finset.card_pos.mpr ⟨fS ⟨0, hk_pos⟩, (eS ⟨0, hk_pos⟩).2⟩) Nat.one_pos
    have hmin' := hmin lamExt hlamExt_valid
    change S.card ≤ (Finset.univ.filter fun x ↦ lamExt x ≠ 0).card at hmin'; omega
  intro v hv
  let i₀ : Fin k := ⟨0, hk_pos⟩; let t : ℝ := v i₀ / lamS i₀; let w : Fin k → ℝ := v - t • lamS
  have hw_ker : ASᵀ *ᵥ w = 0 := by
    have hv' : ASᵀ *ᵥ v = 0 := hv
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hv', hAS_ker, smul_zero, sub_zero]
  have hw_zero : w i₀ = 0 := by simp [w, t, div_mul_cancel₀ _ (hlamS_pos i₀).ne']
  have hw0 : w = 0 := by
    by_contra hw_ne
    by_cases hb : w ⬝ᵥ bS ≤ 0
    · exact contra_of_u i₀ w hw_ker hw_zero hw_ne hb
    · push Not at hb
      exact contra_of_u i₀ (-w) (by rw [Matrix.mulVec_neg, hw_ker, neg_zero])
        (by simp [hw_zero]) (neg_ne_zero.mpr hw_ne) (by rw [neg_dotProduct]; linarith)
  refine ⟨t, ?_⟩; ext i
  have hwi := congrFun hw0 i
  simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hwi
  change v i = t * lamS i; linarith

private lemma farkas_col_card_le {n r : ℕ}
    (AS : Matrix (Fin (r + 1)) (Fin n) ℚ) (lamS : Fin (r + 1) → ℝ)
    (hlamS_pos : ∀ i, 0 < lamS i) (hASR_ker : (ratMat AS)ᵀ *ᵥ lamS = 0)
    (J : Set (Fin n)) [Fintype J] (hJli : LinearIndepOn ℝ (fun j i ↦ (AS i j : ℝ)) J) :
    J.toFinset.card ≤ r := by
  classical
  let col : Fin n → (Fin (r + 1) → ℝ) := fun j i ↦ (AS i j : ℝ)
  let W := Submodule.span ℝ (Set.range col)
  have hlamS_notMem : lamS ∉ W := by
    intro hmem
    have hker_dot : ∀ y ∈ W, y ⬝ᵥ lamS = 0 := by
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨j, rfl⟩
        simpa [col, Matrix.mulVec, dotProduct] using congrFun hASR_ker j
      · simp
      · intro x y _ _ hx hy; rw [add_dotProduct, hx, hy, add_zero]
      · intro a x _ hx; rw [smul_dotProduct, smul_eq_mul, hx, mul_zero]
    have h0 := hker_dot lamS hmem
    have hpos : 0 < lamS ⬝ᵥ lamS := by
      calc 0 < lamS 0 * lamS 0 := mul_pos (hlamS_pos 0) (hlamS_pos 0)
        _ ≤ ∑ i : Fin (r + 1), lamS i * lamS i :=
          Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (lamS i)) (Finset.mem_univ 0)
    linarith
  have hW_ne : W ≠ ⊤ := fun htop ↦ hlamS_notMem (htop ▸ Submodule.mem_top)
  have hW_fin : Module.finrank ℝ W < r + 1 := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_lt hW_ne
  have hspan_J : Submodule.span ℝ (Set.range (fun j : J ↦ col j.1)) ≤ W :=
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨j.1, rfl⟩)
  have hfin_J : Fintype.card J ≤ Module.finrank ℝ W := by
    rw [← finrank_span_eq_card hJli.linearIndependent]
    exact Submodule.finrank_mono hspan_J
  have hJ_card : Fintype.card J = J.toFinset.card := (Set.toFinset_card J).symm
  omega

private lemma farkas_col_card_ge {n r : ℕ}
    (AS : Matrix (Fin (r + 1)) (Fin n) ℚ) (lamS : Fin (r + 1) → ℝ)
    (hlamS_pos : ∀ i, 0 < lamS i)
    (hker_one : ∀ v : Fin (r + 1) → ℝ, (ratMat AS)ᵀ *ᵥ v = 0 → ∃ t : ℝ, v = t • lamS)
    (J : Set (Fin n)) [Fintype J]
    (hW_eq : Submodule.span ℝ ((fun j i ↦ (AS i j : ℝ)) '' J) =
      Submodule.span ℝ (Set.range fun j i ↦ (AS i j : ℝ))) :
    r ≤ J.toFinset.card := by
  classical
  let col : Fin n → (Fin (r + 1) → ℝ) := fun j i ↦ (AS i j : ℝ)
  let W := Submodule.span ℝ (Set.range col)
  by_contra hlt; push Not at hlt
  let V := W ⊔ Submodule.span ℝ {lamS}
  have hfin_W : Module.finrank ℝ W ≤ J.toFinset.card := by
    have himg : (col '' J).toFinset = J.toFinset.image col := by ext y; simp
    exact ((Submodule.finrank_mono hW_eq.ge).trans (finrank_span_le_card (col '' J))).trans
      (by rw [himg]; exact Finset.card_image_le)
  have hfin_lam : Module.finrank ℝ (Submodule.span ℝ {lamS}) ≤ 1 := by
    simpa using finrank_span_le_card ({lamS} : Set (Fin (r + 1) → ℝ))
  have hfin_V : Module.finrank ℝ V < r + 1 := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span ℝ {lamS})
    dsimp only [V]
    omega
  have hV_lt : V < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    rw [htop, finrank_top, Module.finrank_fin_fun] at hfin_V; exact lt_irrefl _ hfin_V
  obtain ⟨φ, hφ_ne, hφ_bot⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hV_lt inferInstance
  let z : Fin (r + 1) → ℝ := fun i ↦ φ (Pi.single i 1)
  have hz_dot (u : Fin (r + 1) → ℝ) : u ⬝ᵥ z = φ u := by
    conv_rhs => rw [pi_eq_sum_univ' u]
    simp only [dotProduct, z, map_sum, map_smul, smul_eq_mul]
  have hz_ker : (ratMat AS)ᵀ *ᵥ z = 0 := by
    ext j; rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hφ0 : φ (col j) = 0 := (Submodule.mem_bot ℝ).mp
      (hφ_bot ▸ Submodule.mem_map_of_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨j, rfl⟩)))
    change (col j) ⬝ᵥ z = 0
    exact (hz_dot (col j)).trans hφ0
  obtain ⟨t, ht⟩ := hker_one z hz_ker
  have hz_lam : lamS ⬝ᵥ z = 0 := (hz_dot lamS).trans ((Submodule.mem_bot ℝ).mp
    (hφ_bot ▸ Submodule.mem_map_of_mem
      (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))))
  have hlam_pos : 0 < lamS ⬝ᵥ lamS := by
    calc 0 < lamS 0 * lamS 0 := mul_pos (hlamS_pos 0) (hlamS_pos 0)
      _ ≤ lamS ⬝ᵥ lamS :=
        Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (lamS i)) (Finset.mem_univ 0)
  have ht0 : t = 0 := by
    rw [ht, dotProduct_smul, smul_eq_mul] at hz_lam
    exact (mul_eq_zero.mp hz_lam).resolve_right hlam_pos.ne'
  have hz0 : z = 0 := by rw [ht, ht0, zero_smul]
  refine hφ_ne (LinearMap.ext fun u ↦ ?_)
  rw [LinearMap.zero_apply, ← hz_dot u, hz0, dotProduct_zero]

private lemma farkas_support_ge_two {n r : ℕ}
    (AS : Matrix (Fin (r + 1)) (Fin n) ℚ) (bS : Fin (r + 1) → ℚ) (lamS : Fin (r + 1) → ℝ)
    (hlamS_pos : ∀ i : Fin (r + 1), 0 < lamS i)
    (hASR_ker : (ratMat AS)ᵀ *ᵥ lamS = 0)
    (hlamS_b : lamS ⬝ᵥ ratVec bS < 0)
    (hker_one : ∀ v : Fin (r + 1) → ℝ, (ratMat AS)ᵀ *ᵥ v = 0 → ∃ t : ℝ, v = t • lamS) :
    r + 1 ≤ n + 1 ∧ ∃ lamSQ : Fin (r + 1) → ℚ,
      (∀ i, 0 < lamSQ i) ∧ ASᵀ *ᵥ lamSQ = 0 ∧ lamSQ ⬝ᵥ bS < 0 ∧
      ∀ i, bitSizeRat (lamSQ i) ≤ 2 * bitSizeMat AS + 3 := by
  classical
  let col : Fin n → (Fin (r + 1) → ℝ) := fun j i ↦ (AS i j : ℝ)
  let W := Submodule.span ℝ (Set.range col)
  obtain ⟨J, _, _, hJspan, hJli⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty ℝ col) (Set.empty_subset Set.univ)
  have hW_eq : Submodule.span ℝ (col '' J) = W := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]; rintro _ ⟨j, _, rfl⟩; exact Submodule.subset_span ⟨j, rfl⟩
    · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact hJspan ⟨j, Set.mem_univ _, rfl⟩
  let Jf : Finset (Fin n) := J.toFinset
  have hcardJ : Jf.card = r := le_antisymm
    (farkas_col_card_le AS lamS hlamS_pos hASR_ker J hJli)
    (farkas_col_card_ge AS lamS hlamS_pos hker_one J hW_eq)
  have hSr_le : r + 1 ≤ n + 1 := by
    have hJ_le_n : Jf.card ≤ n := by simpa using Finset.card_le_univ Jf
    omega
  let gIso : Fin r ≃o Jf := Jf.orderIsoOfFin hcardJ
  let g : Fin r ↪ Fin n := ⟨fun j ↦ (gIso j).1, fun _ _ h ↦ gIso.injective (Subtype.ext h)⟩
  have hgrange (j : Fin r) : g j ∈ J := (Set.mem_toFinset).mp (gIso j).2
  have hcol_li : LinearIndependent ℝ (fun j : Fin r ↦ fun i : Fin (r + 1) ↦ (AS i (g j) : ℝ)) :=
    hJli.linearIndependent.comp (fun j : Fin r ↦ ⟨g j, hgrange j⟩)
      (fun _ _ h ↦ gIso.injective (Subtype.ext (Subtype.mk.inj h)))
  have hcol_span (j : Fin n) : (fun i : Fin (r + 1) ↦ (AS i j : ℝ)) ∈
      Submodule.span ℝ (Set.range fun j' : Fin r ↦ fun i : Fin (r + 1) ↦ (AS i (g j') : ℝ)) := by
    have hmem : col j ∈ Submodule.span ℝ (col '' J) := by
      rw [hW_eq]; exact Submodule.subset_span ⟨j, rfl⟩
    have himg_eq : Set.range (fun j' : Fin r ↦ fun i : Fin (r + 1) ↦ (AS i (g j') : ℝ)) =
        col '' J := by
      ext y; simp only [Set.mem_range, Set.mem_image]
      constructor
      · rintro ⟨j', rfl⟩; exact ⟨g j', hgrange j', rfl⟩
      · rintro ⟨x, hx, rfl⟩
        refine ⟨gIso.symm ⟨x, (Set.mem_toFinset).mpr hx⟩, ?_⟩
        have hgx : g (gIso.symm ⟨x, (Set.mem_toFinset).mpr hx⟩) = x := by
          dsimp [g]; exact congrArg Subtype.val (gIso.apply_symm_apply _)
        rw [hgx]
    rwa [himg_eq]
  obtain ⟨vQ, hvQ_ne, hAS_ker, hvQ_bit⟩ := rational_cofactor_cert AS g hcol_li hcol_span
  have hker_vQ : (ratMat AS)ᵀ *ᵥ ratVec vQ = 0 := by
    ext j; have h0 := congrFun hAS_ker j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at h0 ⊢
    simpa [← Rat.cast_mul, ← Rat.cast_sum] using congrArg (Rat.cast : ℚ → ℝ) h0
  obtain ⟨t, ht⟩ := hker_one (ratVec vQ) hker_vQ
  have ht_ne : t ≠ 0 := fun h0 ↦ hvQ_ne (by
    ext i; have hi := congrFun ht i
    simp only [h0, zero_smul, Pi.zero_apply, ratVec_apply] at hi; exact Rat.cast_eq_zero.mp hi)
  refine ⟨hSr_le, ?_⟩
  rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
  · refine ⟨-vQ, fun i ↦ ?_, ?_, ?_, fun i ↦ ?_⟩
    · have hi := congrFun ht i; simp only [Pi.smul_apply, smul_eq_mul, ratVec_apply] at hi
      have hpos : (0 : ℝ) < ((-vQ i : ℚ) : ℝ) := by
        rw [Rat.cast_neg, hi, ← neg_mul]; exact mul_pos (neg_pos.mpr ht_neg) (hlamS_pos i)
      exact_mod_cast hpos
    · rw [Matrix.mulVec_neg, hAS_ker, neg_zero]
    · have hdotR : ((-vQ ⬝ᵥ bS : ℚ) : ℝ) < 0 := by
        have heq : ((-vQ ⬝ᵥ bS : ℚ) : ℝ) = (-t) * (lamS ⬝ᵥ ratVec bS) := by
          simp only [dotProduct, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, Rat.cast_neg,
            Rat.cast_sum, Rat.cast_mul, ratVec_apply]
          have hsum : ∑ i : Fin (r + 1), (vQ i : ℝ) * (bS i : ℝ) =
              ∑ i : Fin (r + 1), t * (lamS i * (bS i : ℝ)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hi := congrFun ht i; simp only [Pi.smul_apply, smul_eq_mul, ratVec_apply] at hi
            rw [hi]; ring
          rw [hsum, ← Finset.mul_sum, ← neg_mul]
        rw [heq]; exact mul_neg_of_pos_of_neg (neg_pos.mpr ht_neg) hlamS_b
      exact_mod_cast hdotR
    · simpa [bitSizeRat_neg] using hvQ_bit i
  · refine ⟨vQ, fun i ↦ ?_, hAS_ker, ?_, hvQ_bit⟩
    · have hi := congrFun ht i; simp only [Pi.smul_apply, smul_eq_mul, ratVec_apply] at hi
      have hpos : (0 : ℝ) < ((vQ i : ℚ) : ℝ) := by rw [hi]; exact mul_pos ht_pos (hlamS_pos i)
      exact_mod_cast hpos
    · have hdotR : ((vQ ⬝ᵥ bS : ℚ) : ℝ) < 0 := by
        have heq : ((vQ ⬝ᵥ bS : ℚ) : ℝ) = t * (lamS ⬝ᵥ ratVec bS) := by
          simp only [dotProduct, Rat.cast_sum, Rat.cast_mul, ratVec_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi := congrFun ht i; simp only [Pi.smul_apply, smul_eq_mul, ratVec_apply] at hi
          rw [hi]; ring
        rw [heq]; exact mul_neg_of_pos_of_neg ht_pos hlamS_b
      exact_mod_cast hdotR

private lemma three_mul_le_bitSizeMat_of_pos {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℚ) :
    3 * m ≤ bitSizeMat A ∧ 3 * n ≤ bitSizeMat A := by
  have hsum : ∑ i : Fin m, ∑ j : Fin n, bitSizeRat (A i j) ≥ 2 * (m * n) := by
    calc ∑ i : Fin m, ∑ j : Fin n, bitSizeRat (A i j)
        ≥ ∑ _i : Fin m, ∑ _j : Fin n, 2 := Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ bitSizeRat_ge_two (A i j)
      _ = 2 * (m * n) := by simp; ring
  have hmn1 : m ≤ m * n := Nat.le_mul_of_pos_right m hn
  have hmn2 : n ≤ m * n := Nat.le_mul_of_pos_left n hm
  rw [bitSizeMat_eq]; constructor <;> omega

/-- Lemma 28, part 2 and Remark 29 (unrestricted dimension version):
If `Aᵀ λ = 0, λ ≥ 0, λ · b < 0` is feasible over `ℝ`, there exists a rational Farkas certificate
`λ_Q ∈ ℚᵐ` with support `S` of size at most `n + 1`, each entry satisfying
`⟨(λ_Q)_i⟩ ≤ 2 ⟨A⟩ + 3`, and support bit-size bounded by `(2n + 8)(⟨A⟩ + 1)`. -/
theorem farkas_cert_support_bitSize_le {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (hfeas : ∃ lam : Fin m → ℝ,
      (∀ i, 0 ≤ lam i) ∧ (ratMat A)ᵀ *ᵥ lam = 0 ∧ lam ⬝ᵥ ratVec b < 0) :
    ∃ lamQ : Fin m → ℚ,
      (∀ i, 0 ≤ lamQ i) ∧
      Aᵀ *ᵥ lamQ = 0 ∧
      lamQ ⬝ᵥ b < 0 ∧
      (Finset.univ.filter fun i ↦ lamQ i ≠ 0).card ≤ n + 1 ∧
      (∀ i, bitSizeRat (lamQ i) ≤ 2 * bitSizeMat A + 3) ∧
      (Finset.univ.filter fun i ↦ lamQ i ≠ 0).card +
        ∑ i ∈ Finset.univ.filter fun i ↦ lamQ i ≠ 0, bitSizeRat (lamQ i) ≤
          (2 * n + 8) * (bitSizeMat A + 1) := by
  classical
  let P : ℕ → Prop := fun s ↦ ∃ lam : Fin m → ℝ,
    IsValidFarkas (ratMat A) (ratVec b) lam ∧ (Finset.univ.filter fun i ↦ lam i ≠ 0).card = s
  have hP_ex : ∃ s, P s := by obtain ⟨lam, h1, h2, h3⟩ := hfeas; exact ⟨_, lam, ⟨h1, h2, h3⟩, rfl⟩
  obtain ⟨lam₀, hlam₀, hcard₀⟩ := Nat.find_spec hP_ex
  have hmin : ∀ lam' : Fin m → ℝ, IsValidFarkas (ratMat A) (ratVec b) lam' →
      (Finset.univ.filter fun i ↦ lam₀ i ≠ 0).card ≤
        (Finset.univ.filter fun i ↦ lam' i ≠ 0).card := fun lam' hlam' ↦ by
    rw [hcard₀]; exact Nat.find_min' hP_ex ⟨lam', hlam', rfl⟩
  let S := Finset.univ.filter fun i ↦ lam₀ i ≠ 0
  have hk_pos : 0 < S.card := by
    by_contra h0
    have hS_empty : S = ∅ := Finset.card_eq_zero.mp (by omega)
    have hlam0_zero : lam₀ = 0 := by
      ext i; by_contra hne
      have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      rw [hS_empty] at hi; exact Finset.notMem_empty i hi
    have hbad := hlam₀.2.2; rw [hlam0_zero, zero_dotProduct] at hbad; exact lt_irrefl 0 hbad
  let eS : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let fS : Fin S.card ↪ Fin m := ⟨fun i ↦ (eS i).1, fun _ _ h ↦ eS.injective (Subtype.ext h)⟩
  let AS : Matrix (Fin S.card) (Fin n) ℚ := A.submatrix fS id
  let lamS : Fin S.card → ℝ := fun i ↦ lam₀ (fS i)
  have hlamS_pos (i : Fin S.card) : 0 < lamS i := by
    have hne : lam₀ (fS i) ≠ 0 := (Finset.mem_filter.mp (eS i).2).2
    exact lt_of_le_of_ne (hlam₀.1 (fS i)) hne.symm
  have hker_one := min_support_ker_one_dim hk_pos (ratMat A) (ratVec b) lam₀ hlam₀ hmin eS
  have hASR_ker : (ratMat AS)ᵀ *ᵥ lamS = 0 := by
    ext j; rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have heq := sum_sub_eq_sum S eS (fun x : Fin m ↦ (ratMat A) x j * lam₀ x) fun x hx ↦ by
      have h0 : lam₀ x = 0 := by
        by_contra hne; exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      rw [h0, mul_zero]
    have h0 := congrFun hlam₀.2.1 j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at h0 ⊢
    exact heq.trans h0
  have hlamS_b : lamS ⬝ᵥ ratVec (b ∘ fS) < 0 := by
    have heq := sum_sub_eq_sum S eS (fun x : Fin m ↦ lam₀ x * (ratVec b) x) fun x hx ↦ by
      have h0 : lam₀ x = 0 := by
        by_contra hne; exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      rw [h0, zero_mul]
    have heq' : lamS ⬝ᵥ ratVec (b ∘ fS) = ∑ x : Fin m, lam₀ x * (ratVec b) x := by
      dsimp only [dotProduct, lamS, fS, Function.comp_apply]
      simp only [ratVec_apply]
      exact heq
    rw [heq']; exact hlam₀.2.2
  have hex_S : ∃ lamSQ : Fin S.card → ℚ, S.card ≤ n + 1 ∧ (∀ i, 0 < lamSQ i) ∧
      ASᵀ *ᵥ lamSQ = 0 ∧ lamSQ ⬝ᵥ (b ∘ fS) < 0 ∧
      ∀ i, bitSizeRat (lamSQ i) ≤ 2 * bitSizeMat A + 3 := by
    by_cases hk1 : S.card = 1
    · let i₀ : Fin S.card := ⟨0, hk_pos⟩
      have huniv : (Finset.univ : Finset (Fin S.card)) = {i₀} := by
        ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext; have := i.2; omega
      have hAS_zero (j : Fin n) : AS i₀ j = 0 := by
        have hj := congrFun hASR_ker j
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hj
        rw [huniv, Finset.sum_singleton] at hj
        have hASR0 : ratMat AS i₀ j = 0 := (mul_eq_zero.mp hj).resolve_right (hlamS_pos i₀).ne'
        exact Rat.cast_eq_zero.mp hASR0
      have hb_neg : b (fS i₀) < 0 := by
        have hdot := hlamS_b
        have hsingle : lamS ⬝ᵥ ratVec (b ∘ fS) = lamS i₀ * (b (fS i₀) : ℝ) := by
          simp [dotProduct, huniv]
        rw [hsingle] at hdot
        exact_mod_cast (by nlinarith [hlamS_pos i₀] : (b (fS i₀) : ℝ) < 0)
      refine ⟨fun _ ↦ 1, by omega, fun _ ↦ zero_lt_one, ?_, ?_, fun _ ↦ by simp⟩
      · ext j; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one, Pi.zero_apply]
        rw [huniv, Finset.sum_singleton, hAS_zero j]
      · simp [dotProduct, huniv, hb_neg]
    · have hk2 : 2 ≤ S.card := by omega
      let r := S.card - 1
      have hSr : S.card = r + 1 := by omega
      let eCast := Fin.castOrderIso hSr
      let fS' : Fin (r + 1) ↪ Fin m := eCast.symm.toEquiv.toEmbedding.trans fS
      let AS' : Matrix (Fin (r + 1)) (Fin n) ℚ := A.submatrix fS' id
      let lamS' : Fin (r + 1) → ℝ := lamS ∘ eCast.symm
      have hlamS'_pos (i : Fin (r + 1)) : 0 < lamS' i := hlamS_pos (eCast.symm i)
      have hASR'_ker : (ratMat AS')ᵀ *ᵥ lamS' = 0 := by
        ext j; have h0 := congrFun hASR_ker j
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at h0 ⊢
        have heq := Fintype.sum_equiv eCast.symm.toEquiv (fun i ↦ ratMat AS' i j * lamS' i)
          (fun i ↦ ratMat AS i j * lamS i) fun _ ↦ rfl
        exact heq.trans h0
      have hlamS'_b : lamS' ⬝ᵥ ratVec (b ∘ fS') < 0 := by
        have heq := Fintype.sum_equiv eCast.symm.toEquiv
          (fun i ↦ lamS' i * ratVec (b ∘ fS') i) (fun i ↦ lamS i * ratVec (b ∘ fS) i) fun _ ↦ rfl
        change ∑ i, lamS' i * ratVec (b ∘ fS') i < 0; rw [heq]; exact hlamS_b
      have hker_one' (v : Fin (r + 1) → ℝ) (hv : (ratMat AS')ᵀ *ᵥ v = 0) :
          ∃ t : ℝ, v = t • lamS' := by
        let v' : Fin S.card → ℝ := v ∘ eCast
        have hv' : ((ratMat A).submatrix (fun i ↦ (eS i).1) id)ᵀ *ᵥ v' = 0 := by
          ext j; have h0 := congrFun hv j
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at h0 ⊢
          have heq := Fintype.sum_equiv eCast.toEquiv
            (fun i ↦ (ratMat A) (eS i).1 j * v' i) (fun i ↦ ratMat AS' i j * v i) fun i ↦ by
            simp only [AS', fS', eCast, fS, v', Function.comp_apply, Matrix.submatrix_apply,
              ratMat_apply]
            rfl
          exact heq.trans h0
        obtain ⟨t, ht⟩ := hker_one v' hv'
        refine ⟨t, ?_⟩; ext i
        have hi := congrFun ht (eCast.symm i)
        change v i = t * lamS' i
        dsimp only [v', lamS', lamS] at hi ⊢
        exact hi
      obtain ⟨hSr_le, lamSQ', hpos', hker', hb', hbit'⟩ :=
        farkas_support_ge_two AS' (b ∘ fS') lamS' hlamS'_pos hASR'_ker hlamS'_b hker_one'
      have hmat_le : bitSizeMat AS' ≤ bitSizeMat A :=
        bitSizeMat_submatrix_le A fS' (Function.Embedding.refl _)
      refine ⟨lamSQ' ∘ eCast, by omega, fun i ↦ hpos' _, ?_, ?_, fun i ↦ (hbit' _).trans (by omega)⟩
      · ext j; have h0 := congrFun hker' j
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at h0 ⊢
        have heq := Fintype.sum_equiv eCast.toEquiv
          (fun i ↦ AS i j * lamSQ' (eCast i)) (fun i ↦ AS' i j * lamSQ' i) fun _ ↦ rfl
        exact heq.trans h0
      · have heq := Fintype.sum_equiv eCast.toEquiv
          (fun i ↦ lamSQ' (eCast i) * (b ∘ fS) i) (fun i ↦ lamSQ' i * (b ∘ fS') i) fun _ ↦ rfl
        change ∑ i, lamSQ' (eCast i) * (b ∘ fS) i < 0; rw [heq]; exact hb'
  obtain ⟨lamSQ, hS_le_n1, hlamSQ_pos, hlamSQ_ker, hlamSQ_b, hlamSQ_bit⟩ := hex_S
  let lamQ : Fin m → ℚ := fun x ↦ if hx : x ∈ S then lamSQ (eS.symm ⟨x, hx⟩) else 0
  have hlamQ_eval (i : Fin S.card) : lamQ (eS i).1 = lamSQ i := by
    dsimp [lamQ]; split_ifs with h
    · exact congrArg lamSQ (eS.symm_apply_apply i)
    · exact absurd (eS i).2 h
  have hsupp_eq : (Finset.univ.filter fun x ↦ lamQ x ≠ 0) = S := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, lamQ]
    constructor
    · intro hne; by_contra hx; simp [hx] at hne
    · intro hx; simp [hx, (hlamSQ_pos _).ne']
  have hlamQ_nn (x : Fin m) : 0 ≤ lamQ x := by
    dsimp [lamQ]; split_ifs; exacts [(hlamSQ_pos _).le, le_rfl]
  have hlamQ_ker : Aᵀ *ᵥ lamQ = 0 := by
    ext j; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
    have heq := sum_sub_eq_sum S eS (fun x : Fin m ↦ A x j * lamQ x) fun x hx ↦ by simp [lamQ, hx]
    rw [← heq]
    have h0 := congrFun hlamSQ_ker j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at h0
    calc ∑ i : Fin S.card, A (eS i).1 j * lamQ (eS i).1
        = ∑ i : Fin S.card, AS i j * lamSQ i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hlamQ_eval i]; rfl
      _ = 0 := h0
  have hlamQ_b : lamQ ⬝ᵥ b < 0 := by
    have heq := sum_sub_eq_sum S eS (fun x : Fin m ↦ lamQ x * b x) fun x hx ↦ by simp [lamQ, hx]
    rw [dotProduct, ← heq]
    calc ∑ i : Fin S.card, lamQ (eS i).1 * b (eS i).1
        = lamSQ ⬝ᵥ (b ∘ fS) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hlamQ_eval i]; rfl
      _ < 0 := hlamSQ_b
  have hlamQ_bit (x : Fin m) : bitSizeRat (lamQ x) ≤ 2 * bitSizeMat A + 3 := by
    dsimp [lamQ]; split_ifs; exacts [hlamSQ_bit _, by rw [bitSizeRat_zero]; omega]
  have hsupp_sum_bit :
      (Finset.univ.filter fun i ↦ lamQ i ≠ 0).card +
        ∑ i ∈ Finset.univ.filter fun i ↦ lamQ i ≠ 0, bitSizeRat (lamQ i) ≤
          (2 * n + 8) * (bitSizeMat A + 1) := by
    rw [hsupp_eq]
    have hsum_le : ∑ i ∈ S, bitSizeRat (lamQ i) ≤ S.card * (2 * bitSizeMat A + 3) := by
      calc ∑ i ∈ S, bitSizeRat (lamQ i)
          ≤ ∑ _i ∈ S, (2 * bitSizeMat A + 3) := Finset.sum_le_sum fun i _ ↦ hlamQ_bit i
        _ = S.card * (2 * bitSizeMat A + 3) := by simp
    rcases eq_or_ne n 0 with rfl | hn_ne
    · have hS1 : S.card = 1 := by omega
      calc S.card + ∑ i ∈ S, bitSizeRat (lamQ i)
          ≤ S.card + S.card * (2 * bitSizeMat A + 3) := Nat.add_le_add_left hsum_le _
        _ = 2 * bitSizeMat A + 4 := by rw [hS1]; ring
        _ ≤ (2 * 0 + 8) * (bitSizeMat A + 1) := by omega
    · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn_ne
      have hm_pos : 1 ≤ m := Fin.pos (eS ⟨0, hk_pos⟩).1
      have hmat_ge_3n : 3 * n ≤ bitSizeMat A := (three_mul_le_bitSizeMat_of_pos hm_pos hn A).2
      calc S.card + ∑ i ∈ S, bitSizeRat (lamQ i)
          ≤ S.card + S.card * (2 * bitSizeMat A + 3) := Nat.add_le_add_left hsum_le _
        _ = S.card * (2 * bitSizeMat A + 4) := by ring
        _ ≤ (n + 1) * (2 * bitSizeMat A + 4) := Nat.mul_le_mul_right _ hS_le_n1
        _ ≤ (2 * n + 8) * (bitSizeMat A + 1) := by nlinarith
  exact ⟨lamQ, hlamQ_nn, hlamQ_ker, hlamQ_b, by rw [hsupp_eq]; exact hS_le_n1,
    hlamQ_bit, hsupp_sum_bit⟩

/-- Lemma 28, part 2 and Remark 29: If `Aᵀ λ = 0, λ ≥ 0, λ · b < 0` is feasible over `ℝ`
with `1 ≤ n`, there exists a rational Farkas certificate `λ_Q ∈ ℚᵐ` with support at most `n + 1`,
entries satisfying `⟨(λ_Q)_i⟩ ≤ 2(n + 1)⟨A⟩ + 4`, and `⟨λ_Q⟩ ≤ (2n + 8)(⟨A⟩ + 1)`. -/
theorem farkas_cert_bitSize_le {m n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (hfeas : ∃ lam : Fin m → ℝ,
      (∀ i, 0 ≤ lam i) ∧ (ratMat A)ᵀ *ᵥ lam = 0 ∧ lam ⬝ᵥ ratVec b < 0) :
    ∃ lamQ : Fin m → ℚ,
      (∀ i, 0 ≤ lamQ i) ∧
      Aᵀ *ᵥ lamQ = 0 ∧
      lamQ ⬝ᵥ b < 0 ∧
      (Finset.univ.filter fun i ↦ lamQ i ≠ 0).card ≤ n + 1 ∧
      (∀ i, bitSizeRat (lamQ i) ≤ 2 * (n + 1) * bitSizeMat A + 4) ∧
      bitSizeVec lamQ ≤ (2 * n + 8) * (bitSizeMat A + 1) := by
  obtain ⟨lamQ, hnn, hker, hb, hsupp_card, hbit_entry, _⟩ :=
    farkas_cert_support_bitSize_le A b hfeas
  let S := Finset.univ.filter fun i ↦ lamQ i ≠ 0
  have hS_ne : S.Nonempty := by
    by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0
    have hlam0 : lamQ = 0 := by
      ext i; by_contra hne
      have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      rw [h0] at hi; exact Finset.notMem_empty i hi
    rw [hlam0, zero_dotProduct] at hb; exact lt_irrefl 0 hb
  have hm_pos : 1 ≤ m := by obtain ⟨i₀, _⟩ := hS_ne; exact Fin.pos i₀
  obtain ⟨hmat_ge, hmat_ge_n⟩ := three_mul_le_bitSizeMat_of_pos hm_pos hn A
  have hsplit : ∑ i : Fin m, bitSizeRat (lamQ i) =
      (∑ i ∈ S, bitSizeRat (lamQ i)) + ∑ i ∈ Finset.univ \ S, bitSizeRat (lamQ i) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff]
    simp [Finset.union_sdiff_of_subset (Finset.subset_univ S)]
  have hzero_sum : ∑ i ∈ Finset.univ \ S, bitSizeRat (lamQ i) = (Finset.univ \ S).card * 2 := by
    have hterm : ∀ i ∈ Finset.univ \ S, bitSizeRat (lamQ i) = 2 := fun i hi ↦ by
      have hnot : i ∉ S := (Finset.mem_sdiff.mp hi).2
      have h0 : lamQ i = 0 := by
        by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      rw [h0, bitSizeRat_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hS_sum : ∑ i ∈ S, bitSizeRat (lamQ i) ≤ S.card * (2 * bitSizeMat A + 3) := by
    calc ∑ i ∈ S, bitSizeRat (lamQ i)
        ≤ ∑ _i ∈ S, (2 * bitSizeMat A + 3) := Finset.sum_le_sum fun i _ ↦ hbit_entry i
      _ = S.card * (2 * bitSizeMat A + 3) := by simp
  have hcard_sdiff : (Finset.univ \ S).card ≤ m := by
    simpa using Finset.card_le_univ (Finset.univ \ S)
  have _hS_le : S.card ≤ n + 1 := hsupp_card
  have hbitVec : bitSizeVec lamQ ≤ (2 * n + 8) * (bitSizeMat A + 1) := by
    rw [bitSizeVec_eq, hsplit, hzero_sum]
    calc m + ((∑ i ∈ S, bitSizeRat (lamQ i)) + (Finset.univ \ S).card * 2)
        ≤ m + (S.card * (2 * bitSizeMat A + 3) + m * 2) := by gcongr
      _ = 3 * m + S.card * (2 * bitSizeMat A + 3) := by ring
      _ ≤ bitSizeMat A + (n + 1) * (2 * bitSizeMat A + 3) := by gcongr
      _ = (2 * n + 3) * bitSizeMat A + 3 * n + 3 := by ring
      _ ≤ (2 * n + 8) * (bitSizeMat A + 1) := by nlinarith
  have hbit_entry' (i : Fin m) : bitSizeRat (lamQ i) ≤ 2 * (n + 1) * bitSizeMat A + 4 := by
    have h1 := hbit_entry i
    have _hn1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
    have hmul : 2 * bitSizeMat A ≤ 2 * (n + 1) * bitSizeMat A := by nlinarith
    omega
  exact ⟨lamQ, hnn, hker, hb, hsupp_card, hbit_entry', hbitVec⟩

end

end Papers.lipics_ccc_2020_34
