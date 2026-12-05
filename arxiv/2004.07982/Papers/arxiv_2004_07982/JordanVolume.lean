module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingwang Zhao, "Analytical Factors for
   Describing the Control Ability of Linear Discrete-time Systems", arXiv:2004.07982 (v1),
   https://arxiv.org/abs/2004.07982v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_07982.JordanPerturbation

import all Papers.arxiv_2004_07982.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Multi-Block Jordan Infinite-Time Volume (Theorem 5) and Section 4 Decoding

Formalizes Theorem 5 (`c3bt02`, Eqs. `eq:e3d0192` and `eq:e3d01921`, `paper04.tex:594-623`) and
the Section 4 factor decomposition and extremal-width analysis (`paper04.tex:627-687`) of
`arXiv:2004.07982v1` using standard Lean axioms:

* **Theorem 5 (`c3bt02`)**: unified perturbation proof for both distinct and repeated block
  eigenvalues via `toReal_volume_zonotopeInf_distinct` applied to `perturbedJordanMatrix` with
  blockwise offsets `a.1`, cancelling `(r i)!` and `Δ ^ (r i * (r i - 1) / 2)` per block before
  passing to `Δ → 0⁺` (`volume_zonotopeInf_jordanNormalMatrix`, `_eq_factors`,
  `volume_symmZonotopeInf_jordanNormalMatrix`, `volume_zonotopeInf_jordan_general`,
  `volume_symmZonotopeInf_jordan_general`, `volume_zonotopeInf_jordan_leftEig`,
  `volume_symmZonotopeInf_jordan_leftEig`).
* **Section 4 factors & extremal width (`eq:63`–`eq:64`)**: `shapeFactorJordan` bounds and
  repeated-block vanishing, `abs_coord_le_circumscribedSideJordan`,
  `circumscribedSideJordan_mem_symmZonotopeInf_of_sameSign`,
  `volume_symmZonotopeInf_upperJordanBlock_le_box`, and `jordanVolume_witness`.
-/

public section

open scoped ENNReal BigOperators Matrix Topology
open MeasureTheory Set Finset

namespace Papers.arxiv_2004_07982

/-! ### 1. Multi-Block Perturbation Helpers and Theorem 5 (`c3bt02`) -/

section Theorem5

private lemma prod_Ioi_nat_sub_eq_factorial {m : ℕ} (i : Fin m) :
    (∏ j ∈ Finset.Ioi i, ((j.1 - i.1 : ℕ) : ℝ)) = (Nat.factorial (m - 1 - i.1) : ℝ) := by
  have hbij :
      (∏ j ∈ Finset.Ioi i, (j.1 - i.1)) = ∏ s ∈ Finset.range (m - 1 - i.1), (s + 1) :=
    Finset.prod_nbij' (fun j ↦ j.1 - i.1 - 1)
      (fun s ↦ if hs : i.1 + 1 + s < m then ⟨i.1 + 1 + s, hs⟩ else i)
      (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Ioi.mp hj; have := j.isLt; omega))
      (fun s hs ↦ by
        have hlt : i.1 + 1 + s < m := by have := Finset.mem_range.mp hs; omega
        simp [hlt, Finset.mem_Ioi, Fin.lt_def]; omega)
      (fun j hj ↦ by
        have := Finset.mem_Ioi.mp hj
        have hlt : i.1 + 1 + (j.1 - i.1 - 1) < m := by have := j.isLt; omega
        simp [hlt, Fin.ext_iff]; omega)
      (fun s hs ↦ by
        have hlt : i.1 + 1 + s < m := by have := Finset.mem_range.mp hs; omega
        simp [hlt]; omega)
      (fun j hj ↦ by have := Finset.mem_Ioi.mp hj; omega)
  rw [← Nat.cast_prod, hbij, Finset.prod_range_add_one_eq_factorial]

private lemma prod_rev_factorial (m : ℕ) :
    (∏ i : Fin m, (Nat.factorial (m - 1 - i.1) : ℝ)) = ∏ i : Fin m, (Nat.factorial i.1 : ℝ) := by
  have h1 : ∀ i : Fin m, m - 1 - i.1 = (Fin.revPerm i : ℕ) := fun i ↦ by
    rw [Fin.revPerm_apply, Fin.val_rev, Nat.sub_sub, add_comm 1 i.1]
  simp_rw [h1]
  exact Equiv.prod_comp Fin.revPerm (fun i : Fin m ↦ (Nat.factorial i.1 : ℝ))

private lemma sum_Ioi_card_fin (m : ℕ) :
    (∑ i : Fin m, (Finset.Ioi i).card) = m * (m - 1) / 2 := by
  simp_rw [Fin.card_Ioi]
  have h1 : ∀ i : Fin m, m - 1 - i.1 = (Fin.revPerm i : ℕ) := fun i ↦ by
    rw [Fin.revPerm_apply, Fin.val_rev, Nat.sub_sub, add_comm 1 i.1]
  simp_rw [h1]
  rw [Equiv.sum_comp Fin.revPerm (fun i : Fin m ↦ i.1),
    Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) m, Finset.sum_range_id]

private lemma tendsto_finset_prod {ι α : Type*} {L : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (g : ι → ℝ) (hf : ∀ i ∈ s, Filter.Tendsto (f i) L (nhds (g i))) :
    Filter.Tendsto (fun a ↦ ∏ i ∈ s, f i a) L (nhds (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_delta_lt_one_add {q n : ℕ} (r : Fin q → ℕ) (hsum : ∑ i, r i = n)
    {lam : Fin q → ℝ} (h1 : ∀ i, lam i < 1) :
    ∃ Δ₁ : ℝ, 0 < Δ₁ ∧ ∀ Δ ∈ Set.Ioo (0 : ℝ) Δ₁,
      ∀ (i : Fin q) (a : Fin (r i)), lam i + (a.1 : ℝ) * Δ < 1 := by
  obtain ⟨M, hM1, hle⟩ : ∃ M : ℝ, M < 1 ∧ ∀ i, lam i ≤ M := by
    by_cases hq : 0 < q
    · exact ⟨Finset.univ.sup' ⟨⟨0, hq⟩, Finset.mem_univ _⟩ lam,
        (Finset.sup'_lt_iff _).mpr fun i _ ↦ h1 i, fun i ↦ Finset.le_sup' lam (Finset.mem_univ i)⟩
    · exact ⟨0, zero_lt_one, fun i ↦ absurd i.isLt (by omega)⟩
  let Δ₁ : ℝ := (1 - M) / ((n : ℝ) + 1)
  have hΔ₁ : 0 < Δ₁ := div_pos (sub_pos.mpr hM1) (by positivity)
  refine ⟨Δ₁, hΔ₁, fun Δ hΔ i a ↦ ?_⟩
  have hri : r i ≤ n := hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have ha_lt : (a.1 : ℝ) < (n : ℝ) + 1 := by
    exact_mod_cast (a.isLt.trans_le hri).trans (Nat.lt_succ_self n)
  have haΔ : (a.1 : ℝ) * Δ < 1 - M := by
    calc (a.1 : ℝ) * Δ < ((n : ℝ) + 1) * Δ₁ :=
          mul_lt_mul_of_nonneg_of_pos ha_lt hΔ.2.le (Nat.cast_nonneg _) hΔ₁
      _ = 1 - M := by dsimp only [Δ₁]; field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]
  linarith [hle i]

private lemma sigmaBlockDiag_mulVec {q n : ℕ} (r : Fin q → ℕ) (hsum : ∑ i, r i = n)
    (B : ∀ k, Matrix (Fin (r k)) (Fin (r k)) ℝ) (b : Fin n → ℝ) (k : Fin q) (i : Fin (r k)) :
    (Matrix.sigmaBlockDiag r hsum B *ᵥ b) (Fin.cast hsum (finSigmaFinEquiv ⟨k, i⟩)) =
      (B k *ᵥ splitBlockVec r hsum b k) i := by
  let e := finSigmaFinEquiv.trans (finCongr hsum)
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp e, Fintype.sum_sigma, Finset.sum_eq_single k]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    change Matrix.sigmaBlockDiag r hsum B (Fin.cast hsum (finSigmaFinEquiv ⟨k, i⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨k, j⟩)) *
          b (Fin.cast hsum (finSigmaFinEquiv ⟨k, j⟩)) = _
    rw [Matrix.sigmaBlockDiag_apply_same, splitBlockVec_apply]
  · intro l _ hl
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    change Matrix.sigmaBlockDiag r hsum B (Fin.cast hsum (finSigmaFinEquiv ⟨k, i⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨l, j⟩)) * _ = 0
    rw [Matrix.sigmaBlockDiag_apply_ne r hsum B hl.symm, zero_mul]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

private lemma sq_prod_Ioi_eq_prod_ne {n : ℕ} (g : Fin n → Fin n → ℝ)
    (hg : ∀ i j, g i j = g j i) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, g i j) ^ 2 =
      ∏ p : Fin n × Fin n, if p.1 = p.2 then 1 else g p.1 p.2 := by
  have h1 : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, g i j) =
      ∏ p : Fin n × Fin n, if p.1 < p.2 then g p.1 p.2 else 1 := by
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_filter, show Finset.univ.filter (fun j ↦ i < j) = Finset.Ioi i by
      ext j; simp]
  have h2 : (∏ p : Fin n × Fin n, if p.1 < p.2 then g p.1 p.2 else 1) =
      ∏ p : Fin n × Fin n, if p.2 < p.1 then g p.1 p.2 else 1 := by
    rw [← Equiv.prod_comp (Equiv.prodComm (Fin n) (Fin n))]
    exact Finset.prod_congr rfl fun ⟨a, b⟩ _ ↦ by simp [hg b a]
  rw [sq, h1]; nth_rw 2 [h2]; rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ⟨a, b⟩ _ ↦ ?_
  rcases lt_trichotomy a b with h | rfl | h <;>
    [simp [h, h.ne, h.not_gt]; simp; simp [h, h.ne', h.not_gt]]

private lemma prod_Ioi_sigma_split {q n : ℕ} (r : Fin q → ℕ) (hsum : ∑ i, r i = n)
    (K : Fin n → Fin n → ℝ) (hK0 : ∀ x y, 0 ≤ K x y) (hKsymm : ∀ x y, K x y = K y x) :
    (∏ idx₁ : Fin n, ∏ idx₂ ∈ Finset.Ioi idx₁, K idx₁ idx₂) =
      (∏ i : Fin q, ∏ a₁ : Fin (r i), ∏ a₂ ∈ Finset.Ioi a₁,
        K (Fin.cast hsum (finSigmaFinEquiv ⟨i, a₁⟩))
          (Fin.cast hsum (finSigmaFinEquiv ⟨i, a₂⟩))) *
      (∏ i : Fin q, ∏ j ∈ Finset.Ioi i, ∏ a : Fin (r i), ∏ c : Fin (r j),
        K (Fin.cast hsum (finSigmaFinEquiv ⟨i, a⟩))
          (Fin.cast hsum (finSigmaFinEquiv ⟨j, c⟩))) := by
  let e : (Σ i : Fin q, Fin (r i)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
  let g : Fin q → Fin q → ℝ := fun i j ↦ ∏ a : Fin (r i), ∏ c : Fin (r j), K (e ⟨i, a⟩) (e ⟨j, c⟩)
  let S : Fin q → ℝ := fun i ↦
    (∏ a₁ : Fin (r i), ∏ a₂ ∈ Finset.Ioi a₁, K (e ⟨i, a₁⟩) (e ⟨i, a₂⟩)) ^ 2
  have hg_symm : ∀ i j, g i j = g j i := fun i j ↦ by
    dsimp only [g]; rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun c _ ↦ Finset.prod_congr rfl fun a _ ↦ hKsymm _ _
  refine (sq_eq_sq₀ (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hK0 _ _)
    (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
      Finset.prod_nonneg fun _ _ ↦ hK0 _ _)
      (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
        Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hK0 _ _))).mp ?_
  rw [sq_prod_Ioi_eq_prod_ne K hKsymm, ← Equiv.prod_comp (Equiv.prodCongr e e)]
  have h1 : (∏ p : (Σ i, Fin (r i)) × (Σ j, Fin (r j)),
        if (Equiv.prodCongr e e p).1 = (Equiv.prodCongr e e p).2 then 1
        else K (Equiv.prodCongr e e p).1 (Equiv.prodCongr e e p).2) =
      ∏ i : Fin q, ∏ j : Fin q, if i = j then S i else g i j := by
    rw [Fintype.prod_prod_type, Fintype.prod_sigma]; simp_rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [Equiv.prodCongr_apply, Prod.map_apply]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      have hsq : (∏ a : Fin (r i), ∏ c : Fin (r i),
          if e ⟨i, a⟩ = e ⟨i, c⟩ then (1 : ℝ) else K (e ⟨i, a⟩) (e ⟨i, c⟩)) =
          ∏ p : Fin (r i) × Fin (r i),
            if p.1 = p.2 then 1 else K (e ⟨i, p.1⟩) (e ⟨i, p.2⟩) := by
        rw [Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun a _ ↦ Finset.prod_congr rfl fun c _ ↦ ?_
        have heq : e ⟨i, a⟩ = e ⟨i, c⟩ ↔ a = c := by
          rw [e.injective.eq_iff]
          exact ⟨fun h ↦ eq_of_heq (Sigma.ext_iff.mp h).2, fun h ↦ by subst h; rfl⟩
        simp [heq]
      rw [hsq, ← sq_prod_Ioi_eq_prod_ne (fun a c ↦ K (e ⟨i, a⟩) (e ⟨i, c⟩)) (fun _ _ ↦ hKsymm _ _)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
      refine Finset.prod_congr rfl fun a _ ↦ Finset.prod_congr rfl fun c _ ↦ ?_
      have hne : e ⟨i, a⟩ ≠ e ⟨j, c⟩ := fun h ↦ hij (congrArg Sigma.fst (e.injective h))
      simp [hne]
  have h2 : (∏ i : Fin q, ∏ j : Fin q, if i = j then S i else g i j) =
      (∏ i : Fin q, ∏ j : Fin q, if i = j then S i else 1) *
        (∏ i : Fin q, ∏ j : Fin q, if i = j then 1 else g i j) := by
    simp_rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by split_ifs <;> simp
  rw [h1, h2, mul_pow, ← Finset.prod_pow]
  congr 1
  · exact Finset.prod_congr rfl fun i _ ↦ by simp [S, e]
  · have hprod : (∏ i : Fin q, ∏ j : Fin q, if i = j then (1 : ℝ) else g i j) =
        ∏ p : Fin q × Fin q, if p.1 = p.2 then 1 else g p.1 p.2 :=
      (Fintype.prod_prod_type (f := fun p : Fin q × Fin q ↦
        if p.1 = p.2 then (1 : ℝ) else g p.1 p.2)).symm
    rw [hprod, ← sq_prod_Ioi_eq_prod_ne g hg_symm]
    rfl

private lemma perturbedDiagP_isUpperTriangular (m : ℕ) (Δ : ℝ) :
    (perturbedDiagP m Δ).IsUpperTriangular := fun i j hij ↦ by
  have hnot : ¬ i.1 ≤ j.1 := by have h : (j : ℕ) < (i : ℕ) := hij; omega
  simp [perturbedDiagP_apply, hnot]

private lemma sigmaBlockDiag_diagonal {q n : ℕ} (r : Fin q → ℕ) (hsum : ∑ i, r i = n)
    (d : ∀ i, Fin (r i) → ℝ) :
    Matrix.sigmaBlockDiag r hsum (fun i ↦ Matrix.diagonal (d i)) =
      Matrix.diagonal fun idx ↦
        let p := (finSigmaFinEquiv.trans (finCongr hsum)).symm idx; d p.1 p.2 := by
  let e := finSigmaFinEquiv.trans (finCongr hsum)
  ext idx₁ idx₂
  obtain ⟨⟨k₁, a₁⟩, rfl⟩ := e.surjective idx₁
  obtain ⟨⟨k₂, a₂⟩, rfl⟩ := e.surjective idx₂
  by_cases hk : k₁ = k₂
  · subst hk
    change Matrix.sigmaBlockDiag r hsum (fun i ↦ Matrix.diagonal (d i))
        (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, a₁⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, a₂⟩)) =
      Matrix.diagonal _ (e ⟨k₁, a₁⟩) (e ⟨k₁, a₂⟩)
    rw [Matrix.sigmaBlockDiag_apply_same, Matrix.diagonal_apply, Matrix.diagonal_apply]
    have heq : e ⟨k₁, a₁⟩ = e ⟨k₁, a₂⟩ ↔ a₁ = a₂ := by
      rw [e.injective.eq_iff]
      exact ⟨fun h ↦ eq_of_heq (Sigma.ext_iff.mp h).2, fun h ↦ by subst h; rfl⟩
    by_cases ha : a₁ = a₂
    · subst ha
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      dsimp only; rw [Equiv.symm_apply_apply]
    · have hne : e ⟨k₁, a₁⟩ ≠ e ⟨k₁, a₂⟩ := fun h ↦ ha (heq.mp h)
      simp [ha, hne]
  · change Matrix.sigmaBlockDiag r hsum (fun i ↦ Matrix.diagonal (d i))
        (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, a₁⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨k₂, a₂⟩)) =
      Matrix.diagonal _ (e ⟨k₁, a₁⟩) (e ⟨k₂, a₂⟩)
    rw [Matrix.sigmaBlockDiag_apply_ne r hsum _ hk]
    have hne : e ⟨k₁, a₁⟩ ≠ e ⟨k₂, a₂⟩ := fun h ↦ hk (congrArg Sigma.fst (e.injective h))
    simp [hne]

private lemma block_delta_cancel {m : ℕ} {Δ : ℝ} (hΔ0 : Δ ≠ 0) (A B C : ℝ) :
    ((∏ a : Fin m, (Nat.factorial a.1 : ℝ)) * Δ ^ (m * (m - 1) / 2)) *
      ((∏ a : Fin m, (Nat.factorial a.1 : ℝ)) * Δ ^ (m * (m - 1) / 2) * B) *
      (A * (∏ a : Fin m, (Nat.factorial a.1 : ℝ))⁻¹ *
        (∏ a : Fin m, (Nat.factorial a.1 : ℝ))⁻¹ * (Δ ^ (m * (m - 1)))⁻¹ * C) =
      A * B * C := by
  have hfac : (∏ a : Fin m, (Nat.factorial a.1 : ℝ)) *
      (∏ a : Fin m, (Nat.factorial a.1 : ℝ))⁻¹ = 1 :=
    mul_inv_cancel₀ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  obtain ⟨_, ht⟩ := even_iff_two_dvd.mp (Nat.even_mul_pred_self m)
  have hhalf : m * (m - 1) / 2 + m * (m - 1) / 2 = m * (m - 1) := by
    rw [ht, Nat.mul_div_right _ (by decide), two_mul]
  have hΔc : Δ ^ (m * (m - 1) / 2) * Δ ^ (m * (m - 1) / 2) * (Δ ^ (m * (m - 1)))⁻¹ = 1 := by
    rw [← pow_add, hhalf, mul_inv_cancel₀ (pow_ne_zero _ hΔ0)]
  calc _ = ((∏ a : Fin m, (Nat.factorial a.1 : ℝ)) *
            (∏ a : Fin m, (Nat.factorial a.1 : ℝ))⁻¹) *
          ((∏ a : Fin m, (Nat.factorial a.1 : ℝ)) *
            (∏ a : Fin m, (Nat.factorial a.1 : ℝ))⁻¹) *
          (Δ ^ (m * (m - 1) / 2) * Δ ^ (m * (m - 1) / 2) * (Δ ^ (m * (m - 1)))⁻¹) *
          (A * B * C) := by ring
    _ = A * B * C := by rw [hfac, hΔc, one_mul, one_mul, one_mul]

private lemma toReal_volume_zonotopeInf_perturbedJordanMatrix_eval {q n : ℕ} (r : Fin q → ℕ)
    (hsum : ∑ i, r i = n) {lam : Fin q → ℝ} (h0 : ∀ i, 0 ≤ lam i) {Δ : ℝ} (hΔ0 : 0 < Δ)
    (hΔ1 : ∀ (i : Fin q) (a : Fin (r i)), lam i + (a.1 : ℝ) * Δ < 1) (b : Fin n → ℝ) :
    (volume (zonotopeInf (perturbedJordanMatrix r hsum lam (fun _ a ↦ (a.1 : ℝ)) Δ)
        (blockLastOnly r hsum b))).toReal =
      (∏ i : Fin q, ∏ j ∈ Finset.Ioi i, ∏ a : Fin (r i), ∏ c : Fin (r j),
        |((lam j + (c.1 : ℝ) * Δ) - (lam i + (a.1 : ℝ) * Δ)) /
          (1 - (lam i + (a.1 : ℝ) * Δ) * (lam j + (c.1 : ℝ) * Δ))|) *
      ∏ i : Fin q,
        (if h : 0 < r i then |b (blockLastIdx r hsum i h)| ^ (r i) else 1) *
          (∏ a₁ : Fin (r i), ∏ a₂ ∈ Finset.Ioi a₁,
            (1 - (lam i + (a₁.1 : ℝ) * Δ) * (lam i + (a₂.1 : ℝ) * Δ))⁻¹) *
          (∏ a : Fin (r i), (1 - (lam i + (a.1 : ℝ) * Δ))⁻¹) := by
  let e : (Σ i : Fin q, Fin (r i)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
  let P_Δ := Matrix.sigmaBlockDiag r hsum fun i ↦ perturbedDiagP (r i) Δ
  let P_Δ_inv := Matrix.sigmaBlockDiag r hsum fun i ↦ (perturbedDiagP (r i) Δ)⁻¹
  let lam_Δ : Fin n → ℝ := fun idx ↦ let p := e.symm idx; lam p.1 + (p.2.1 : ℝ) * Δ
  let beta_Δ : Fin n → ℝ := fun idx ↦
    let p := e.symm idx
    perturbedBeta (r p.1) Δ
      (b (blockLastIdx r hsum p.1 (Nat.lt_of_le_of_lt (Nat.zero_le p.2.1) p.2.isLt))) p.2
  have hlam_Δ : ∀ i a, lam_Δ (e ⟨i, a⟩) = lam i + (a.1 : ℝ) * Δ := fun i a ↦ by
    dsimp only [lam_Δ]; rw [Equiv.symm_apply_apply]
  have hvi : P_Δ * P_Δ_inv = 1 := by
    dsimp only [P_Δ, P_Δ_inv]
    rw [← Matrix.sigmaBlockDiag_mul, show (fun i ↦
        perturbedDiagP (r i) Δ * (perturbedDiagP (r i) Δ)⁻¹) = 1 from funext fun i ↦
      Matrix.mul_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp (perturbedDiagP_isUnit _ hΔ0.ne')),
      Matrix.sigmaBlockDiag_one]
  have hiv : P_Δ_inv * P_Δ = 1 := by
    dsimp only [P_Δ, P_Δ_inv]
    rw [← Matrix.sigmaBlockDiag_mul, show (fun i ↦
        (perturbedDiagP (r i) Δ)⁻¹ * perturbedDiagP (r i) Δ) = 1 from funext fun i ↦
      Matrix.nonsing_inv_mul _
        ((Matrix.isUnit_iff_isUnit_det _).mp (perturbedDiagP_isUnit _ hΔ0.ne')),
      Matrix.sigmaBlockDiag_one]
  have hP_unit : IsUnit P_Δ := ⟨⟨P_Δ, P_Δ_inv, hvi, hiv⟩, rfl⟩
  have hdiag :
      P_Δ⁻¹ * perturbedJordanMatrix r hsum lam (fun _ a ↦ (a.1 : ℝ)) Δ * P_Δ =
        Matrix.diagonal lam_Δ := by
    rw [Matrix.inv_eq_right_inv hvi, perturbedJordanMatrix_def]
    dsimp only [P_Δ, P_Δ_inv]
    rw [← Matrix.sigmaBlockDiag_mul, ← Matrix.sigmaBlockDiag_mul]
    have hblk :
        (fun i ↦ (perturbedDiagP (r i) Δ)⁻¹ *
            (Matrix.diagonal (fun a ↦ lam i + (a.1 : ℝ) * Δ) +
              TauCeti.superdiagonalShift (r i)) *
            perturbedDiagP (r i) Δ) =
          fun i ↦ Matrix.diagonal (fun a ↦ lam i + (a.1 : ℝ) * Δ) := by
      funext i
      have hmul := perturbedBlock_mul_perturbedDiagP (r i) (lam i) Δ
      rw [perturbedBlock_def] at hmul
      rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _
          ((Matrix.isUnit_iff_isUnit_det _).mp (perturbedDiagP_isUnit _ hΔ0.ne')), Matrix.one_mul]
    rw [hblk, sigmaBlockDiag_diagonal]
  have hbeta : P_Δ⁻¹ *ᵥ blockLastOnly r hsum b = beta_Δ := by
    have hmul : P_Δ *ᵥ beta_Δ = blockLastOnly r hsum b := by
      ext idx; obtain ⟨⟨k, a⟩, rfl⟩ := e.surjective idx
      change (Matrix.sigmaBlockDiag r hsum (fun i ↦ perturbedDiagP (r i) Δ) *ᵥ beta_Δ)
          (Fin.cast hsum (finSigmaFinEquiv ⟨k, a⟩)) =
        blockLastOnly r hsum b (Fin.cast hsum (finSigmaFinEquiv ⟨k, a⟩))
      rw [sigmaBlockDiag_mulVec]
      have hk : 0 < r k := Nat.lt_of_le_of_lt (Nat.zero_le a.1) a.isLt
      have hsplit : splitBlockVec r hsum beta_Δ k =
          perturbedBeta (r k) Δ (b (blockLastIdx r hsum k hk)) := by
        ext c; rw [splitBlockVec_apply]; change beta_Δ (e ⟨k, c⟩) = _
        dsimp only [beta_Δ]; rw [Equiv.symm_apply_apply]
      rw [hsplit, perturbedDiagP_mulVec_perturbedBeta hk hΔ0.ne', singleLastVec_apply]
      by_cases ha : a.1 + 1 = r k
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha h), blockLastOnly_apply_last r hsum b k ha]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha), blockLastOnly_apply_ne_last r hsum b k ha]
    rw [← hmul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hP_unit), Matrix.one_mulVec]
  rw [toReal_volume_zonotopeInf_distinct hP_unit hdiag
    (fun idx ↦ add_nonneg (h0 _) (mul_nonneg (Nat.cast_nonneg _) hΔ0.le))
    (fun idx ↦ hΔ1 _ _) (blockLastOnly r hsum b), hbeta]
  have hdet : |P_Δ.det| = ∏ i : Fin q,
      (∏ a : Fin (r i), (Nat.factorial a.1 : ℝ)) * Δ ^ (r i * (r i - 1) / 2) := by
    rw [Matrix.det_of_isUpperTriangular (Matrix.isUpperTriangular_sigmaBlockDiag r hsum
      fun i ↦ perturbedDiagP_isUpperTriangular _ Δ), ← Equiv.prod_comp e, Fintype.prod_sigma]
    have hdet_eq : (∏ i : Fin q, ∏ a : Fin (r i), P_Δ (e ⟨i, a⟩) (e ⟨i, a⟩)) =
        ∏ i : Fin q, (∏ a : Fin (r i), (Nat.factorial a.1 : ℝ)) * Δ ^ (r i * (r i - 1) / 2) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hdiag_i : (∏ a : Fin (r i), P_Δ (e ⟨i, a⟩) (e ⟨i, a⟩)) =
          ∏ a : Fin (r i), (Nat.factorial a.1 : ℝ) * Δ ^ a.1 :=
        Finset.prod_congr rfl fun a _ ↦ by
          change Matrix.sigmaBlockDiag r hsum (fun k ↦ perturbedDiagP (r k) Δ)
              (Fin.cast hsum (finSigmaFinEquiv ⟨i, a⟩))
              (Fin.cast hsum (finSigmaFinEquiv ⟨i, a⟩)) = _
          rw [Matrix.sigmaBlockDiag_apply_same, perturbedDiagP_apply]; simp
      rw [hdiag_i, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) (r i), Finset.sum_range_id]
    rw [hdet_eq]
    exact abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦
      mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) (pow_nonneg hΔ0.le _))
  let K : Fin n → Fin n → ℝ := fun idx₁ idx₂ ↦
    |(lam_Δ idx₂ - lam_Δ idx₁) / (1 - lam_Δ idx₁ * lam_Δ idx₂)|
  let cross : ℝ := ∏ i : Fin q, ∏ j ∈ Finset.Ioi i, ∏ a : Fin (r i), ∏ c : Fin (r j),
    |((lam j + (c.1 : ℝ) * Δ) - (lam i + (a.1 : ℝ) * Δ)) /
      (1 - (lam i + (a.1 : ℝ) * Δ) * (lam j + (c.1 : ℝ) * Δ))|
  have hshape : shapeFactorDistinct lam_Δ =
      cross * ∏ i : Fin q,
        (∏ a : Fin (r i), (Nat.factorial a.1 : ℝ)) * Δ ^ (r i * (r i - 1) / 2) *
          (∏ a₁ : Fin (r i), ∏ a₂ ∈ Finset.Ioi a₁,
            (1 - (lam i + (a₁.1 : ℝ) * Δ) * (lam i + (a₂.1 : ℝ) * Δ))⁻¹) := by
    rw [shapeFactorDistinct_def, Finset.abs_prod]; simp_rw [Finset.abs_prod]
    change (∏ idx₁ : Fin n, ∏ idx₂ ∈ Finset.Ioi idx₁, K idx₁ idx₂) = _
    rw [prod_Ioi_sigma_split r hsum K (fun _ _ ↦ abs_nonneg _) (fun x y ↦ by
      dsimp only [K]; rw [abs_div, abs_div, abs_sub_comm (lam_Δ y), mul_comm (lam_Δ x)]), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦
        Finset.prod_congr rfl fun a _ ↦ Finset.prod_congr rfl fun c _ ↦ ?_
      change K (e ⟨i, a⟩) (e ⟨j, c⟩) = _; dsimp only [K]; rw [hlam_Δ, hlam_Δ]
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hsame :
          (∏ a₁ : Fin (r i), ∏ a₂ ∈ Finset.Ioi a₁,
            K (Fin.cast hsum (finSigmaFinEquiv ⟨i, a₁⟩))
              (Fin.cast hsum (finSigmaFinEquiv ⟨i, a₂⟩))) =
          ∏ a₁ : Fin (r i), ∏ a₂ ∈ Finset.Ioi a₁,
            ((a₂.1 - a₁.1 : ℕ) : ℝ) * Δ *
              (1 - (lam i + (a₁.1 : ℝ) * Δ) * (lam i + (a₂.1 : ℝ) * Δ))⁻¹ := by
        refine Finset.prod_congr rfl fun a₁ _ ↦ Finset.prod_congr rfl fun a₂ ha₂ ↦ ?_
        have ha₁₂ : a₁.1 < a₂.1 := Fin.lt_def.mp (Finset.mem_Ioi.mp ha₂)
        change K (e ⟨i, a₁⟩) (e ⟨i, a₂⟩) = _; dsimp only [K]; rw [hlam_Δ, hlam_Δ]
        have hnum : 0 ≤ (lam i + (a₂.1 : ℝ) * Δ) - (lam i + (a₁.1 : ℝ) * Δ) := by
          have : (a₁.1 : ℝ) ≤ a₂.1 := Nat.cast_le.mpr ha₁₂.le; nlinarith
        have hden : 0 < 1 - (lam i + (a₁.1 : ℝ) * Δ) * (lam i + (a₂.1 : ℝ) * Δ) := by
          have h0b := add_nonneg (h0 i) (mul_nonneg (Nat.cast_nonneg a₁.1) hΔ0.le)
          have h0c := add_nonneg (h0 i) (mul_nonneg (Nat.cast_nonneg a₂.1) hΔ0.le)
          nlinarith [hΔ1 i a₁, hΔ1 i a₂]
        rw [abs_of_nonneg (div_nonneg hnum hden.le), div_eq_mul_inv, Nat.cast_sub ha₁₂.le]; ring
      rw [hsame]
      simp_rw [Finset.prod_mul_distrib, prod_Ioi_nat_sub_eq_factorial, prod_rev_factorial (r i),
        Finset.prod_const, Finset.prod_pow_eq_pow_sum, sum_Ioi_card_fin]
  have hside :
      (∏ idx : Fin n, circumscribedSideDistinct beta_Δ lam_Δ idx) =
        ∏ i : Fin q,
          (if h : 0 < r i then |b (blockLastIdx r hsum i h)| ^ (r i) else 1) *
            (∏ a : Fin (r i), (Nat.factorial a.1 : ℝ))⁻¹ *
            (∏ a : Fin (r i), (Nat.factorial a.1 : ℝ))⁻¹ *
            (Δ ^ (r i * (r i - 1)))⁻¹ *
            (∏ a : Fin (r i), (1 - (lam i + (a.1 : ℝ) * Δ))⁻¹) := by
    rw [← Equiv.prod_comp e, Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hi : 0 < r i
    · simp only [hi, ↓reduceDIte]
      have hterm : ∀ a : Fin (r i),
          circumscribedSideDistinct beta_Δ lam_Δ (e ⟨i, a⟩) =
            |b (blockLastIdx r hsum i hi)| * (Nat.factorial a.1 : ℝ)⁻¹ *
              (Nat.factorial (r i - 1 - a.1) : ℝ)⁻¹ * (Δ ^ (r i - 1))⁻¹ *
              (1 - (lam i + (a.1 : ℝ) * Δ))⁻¹ := fun a ↦ by
        rw [circumscribedSideDistinct_def, hlam_Δ]; dsimp only [beta_Δ]; rw [Equiv.symm_apply_apply]
        rw [perturbedBeta_apply, div_eq_mul_inv, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
          one_pow, one_mul, abs_of_pos (mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
            (Nat.cast_pos.mpr (Nat.factorial_pos _))) (pow_pos hΔ0 _))]
        ring
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Finset.prod_inv_distrib, prod_rev_factorial (r i), ← inv_pow, ← pow_mul,
        mul_comm (r i - 1) (r i)]
    · have hi0 : r i = 0 := by omega
      simp [hi0]
  rw [hdet, hshape, hside]
  have hre : ∀ x y z w : ℝ, x * (y * z * w) = y * (x * z * w) := fun x y z w ↦ by ring
  rw [hre]
  congr 1
  simp_rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ block_delta_cancel hΔ0.ne' _ _ _

/-- **Theorem 5 (`c3bt02`, Eq. `eq:e3d0192`, `paper04.tex:606-612`)**: real-valued infinite-time
`[0, 1]`-zonotope Lebesgue volume for `Matrix.jordanNormalMatrix r lam hsum` with `0 ≤ lam i < 1`,
handling both distinct and repeated block eigenvalues uniformly. -/
theorem toReal_volume_zonotopeInf_jordanNormalMatrix {q n : ℕ} (r : Fin q → ℕ)
    (hsum : ∑ i, r i = n) {lam : Fin q → ℝ} (h0 : ∀ i, 0 ≤ lam i) (h1 : ∀ i, lam i < 1)
    (b : Fin n → ℝ) :
    (volume (zonotopeInf (Matrix.jordanNormalMatrix r lam hsum) b)).toReal =
      shapeFactorJordan r lam *
        ∏ i : Fin q,
          if h : 0 < r i then |b (blockLastIdx r hsum i h)| ^ (r i) / (1 - lam i) ^ (r i)
          else 1 := by
  rw [volume_zonotopeInf_jordan_eq_blockLastOnly r lam hsum b]
  have htend_vol := tendsto_toReal_volume_zonotopeInf_perturbedJordanMatrix r hsum h0 h1
    (fun _ (a : Fin _) ↦ Nat.cast_nonneg a.1) (blockLastOnly r hsum b)
  let rhs : ℝ → ℝ := fun Δ ↦
    (∏ i : Fin q, ∏ j ∈ Finset.Ioi i, ∏ a : Fin (r i), ∏ c : Fin (r j),
      |((lam j + (c.1 : ℝ) * Δ) - (lam i + (a.1 : ℝ) * Δ)) /
        (1 - (lam i + (a.1 : ℝ) * Δ) * (lam j + (c.1 : ℝ) * Δ))|) *
    ∏ i : Fin q,
      (if h : 0 < r i then |b (blockLastIdx r hsum i h)| ^ (r i) else 1) *
        (∏ a₁ : Fin (r i), ∏ a₂ ∈ Finset.Ioi a₁,
          (1 - (lam i + (a₁.1 : ℝ) * Δ) * (lam i + (a₂.1 : ℝ) * Δ))⁻¹) *
        (∏ a : Fin (r i), (1 - (lam i + (a.1 : ℝ) * Δ))⁻¹)
  have htend_rhs : Filter.Tendsto rhs (nhdsWithin 0 (Set.Ioi 0))
      (nhds (shapeFactorJordan r lam * ∏ i : Fin q,
        if h : 0 < r i then |b (blockLastIdx r hsum i h)| ^ (r i) / (1 - lam i) ^ (r i)
        else 1)) := by
    have hlim_cross (i j : Fin q) (a : Fin (r i)) (c : Fin (r j)) :
        Filter.Tendsto (fun Δ : ℝ ↦
          |((lam j + (c.1 : ℝ) * Δ) - (lam i + (a.1 : ℝ) * Δ)) /
            (1 - (lam i + (a.1 : ℝ) * Δ) * (lam j + (c.1 : ℝ) * Δ))|)
          (nhds 0) (nhds |(lam i - lam j) / (1 - lam i * lam j)|) := by
      have hnum : Filter.Tendsto (fun Δ : ℝ ↦ (lam j + (c.1 : ℝ) * Δ) - (lam i + (a.1 : ℝ) * Δ))
          (nhds 0) (nhds (lam j - lam i)) := by
        simpa using ((by fun_prop : Continuous fun Δ : ℝ ↦
          (lam j + (c.1 : ℝ) * Δ) - (lam i + (a.1 : ℝ) * Δ)).continuousAt (x := (0 : ℝ))).tendsto
      have hden : Filter.Tendsto
          (fun Δ : ℝ ↦ 1 - (lam i + (a.1 : ℝ) * Δ) * (lam j + (c.1 : ℝ) * Δ))
          (nhds 0) (nhds (1 - lam i * lam j)) := by
        simpa using ((by fun_prop : Continuous fun Δ : ℝ ↦
          1 - (lam i + (a.1 : ℝ) * Δ) * (lam j + (c.1 : ℝ) * Δ)).continuousAt
            (x := (0 : ℝ))).tendsto
      simpa [abs_div, abs_sub_comm (lam j) (lam i)] using
        (hnum.div hden (by nlinarith [h0 i, h0 j, h1 i, h1 j])).abs
    have hlim_same (i : Fin q) (a₁ a₂ : Fin (r i)) :
        Filter.Tendsto (fun Δ : ℝ ↦ (1 - (lam i + (a₁.1 : ℝ) * Δ) * (lam i + (a₂.1 : ℝ) * Δ))⁻¹)
          (nhds 0) (nhds (1 - lam i ^ 2)⁻¹) :=
      Filter.Tendsto.inv₀ (by
        simpa [sq] using ((by fun_prop : Continuous fun Δ : ℝ ↦
          1 - (lam i + (a₁.1 : ℝ) * Δ) * (lam i + (a₂.1 : ℝ) * Δ)).continuousAt
            (x := (0 : ℝ))).tendsto) (by nlinarith [h0 i, h1 i])
    have hlim_sub (i : Fin q) (a : Fin (r i)) :
        Filter.Tendsto (fun Δ : ℝ ↦ (1 - (lam i + (a.1 : ℝ) * Δ))⁻¹)
          (nhds 0) (nhds (1 - lam i)⁻¹) :=
      Filter.Tendsto.inv₀ (by
        simpa using ((by fun_prop : Continuous fun Δ : ℝ ↦
          1 - (lam i + (a.1 : ℝ) * Δ)).continuousAt (x := (0 : ℝ))).tendsto)
        (sub_ne_zero.mpr (h1 i).ne')
    have hfull : Filter.Tendsto rhs (nhds 0)
        (nhds ((∏ i : Fin q, ∏ j ∈ Finset.Ioi i, ∏ _ : Fin (r i), ∏ _ : Fin (r j),
            |(lam i - lam j) / (1 - lam i * lam j)|) *
          ∏ i : Fin q,
            (if h : 0 < r i then |b (blockLastIdx r hsum i h)| ^ (r i) else 1) *
              (∏ a₁ : Fin (r i), ∏ _ ∈ Finset.Ioi a₁, (1 - lam i ^ 2)⁻¹) *
              (∏ _ : Fin (r i), (1 - lam i)⁻¹))) :=
      (tendsto_finset_prod Finset.univ _ _ fun i _ ↦
        tendsto_finset_prod (Finset.Ioi i) _ _ fun j _ ↦
          tendsto_finset_prod Finset.univ _ _ fun a _ ↦
            tendsto_finset_prod Finset.univ _ _ fun c _ ↦ hlim_cross i j a c).mul
      (tendsto_finset_prod Finset.univ _ _ fun i _ ↦
        ((tendsto_const_nhds.mul
          (tendsto_finset_prod Finset.univ _ _ fun a₁ _ ↦
            tendsto_finset_prod (Finset.Ioi a₁) _ _ fun _ _ ↦ hlim_same i a₁ _)).mul
          (tendsto_finset_prod Finset.univ _ _ fun a _ ↦ hlim_sub i a)))
    have hgoal_eq :
        (∏ i : Fin q, ∏ j ∈ Finset.Ioi i, ∏ _ : Fin (r i), ∏ _ : Fin (r j),
            |(lam i - lam j) / (1 - lam i * lam j)|) *
          (∏ i : Fin q,
            (if h : 0 < r i then |b (blockLastIdx r hsum i h)| ^ (r i) else 1) *
              (∏ a₁ : Fin (r i), ∏ _ ∈ Finset.Ioi a₁, (1 - lam i ^ 2)⁻¹) *
              (∏ _ : Fin (r i), (1 - lam i)⁻¹)) =
        shapeFactorJordan r lam *
          ∏ i : Fin q,
            if h : 0 < r i then |b (blockLastIdx r hsum i h)| ^ (r i) / (1 - lam i) ^ (r i)
            else 1 := by
      have hcross :
          (∏ i : Fin q, ∏ j ∈ Finset.Ioi i, ∏ _ : Fin (r i), ∏ _ : Fin (r j),
            |(lam i - lam j) / (1 - lam i * lam j)|) =
          |∏ i : Fin q, ∏ j ∈ Finset.Ioi i,
            ((lam i - lam j) / (1 - lam i * lam j)) ^ (r i * r j)| := by
        simp_rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
        rw [Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by
          rw [mul_comm (r j) (r i)]]
        simp_rw [Finset.abs_prod, abs_pow]
      have hsplit_i :
          (∏ i : Fin q,
            (if h : 0 < r i then |b (blockLastIdx r hsum i h)| ^ (r i) else 1) *
              (∏ a₁ : Fin (r i), ∏ _ ∈ Finset.Ioi a₁, (1 - lam i ^ 2)⁻¹) *
              (∏ _ : Fin (r i), (1 - lam i)⁻¹)) =
          |∏ i : Fin q, (1 - lam i ^ 2)⁻¹ ^ (r i * (r i - 1) / 2)| *
            ∏ i : Fin q,
              if h : 0 < r i then |b (blockLastIdx r hsum i h)| ^ (r i) / (1 - lam i) ^ (r i)
              else 1 := by
        rw [abs_of_nonneg (Finset.prod_nonneg fun i _ ↦
            pow_nonneg (inv_nonneg.mpr (by nlinarith [h0 i, h1 i])) _), ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp_rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum,
          sum_Ioi_card_fin]
        by_cases hi : 0 < r i
        · simp only [hi, ↓reduceDIte, inv_pow, div_eq_mul_inv]; ring
        · have hi0 : r i = 0 := by omega
          simp [hi0]
      rw [hcross, hsplit_i, ← mul_assoc, shapeFactorJordan_def]
    rw [hgoal_eq] at hfull
    exact hfull.mono_left nhdsWithin_le_nhds
  obtain ⟨Δ₁, hΔ₁_pos, hΔ₁_bound⟩ := exists_delta_lt_one_add r hsum h1
  refine tendsto_nhds_unique htend_vol (htend_rhs.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT hΔ₁_pos] with Δ hΔ
  exact (toReal_volume_zonotopeInf_perturbedJordanMatrix_eval r hsum h0 hΔ.1
    (hΔ₁_bound Δ hΔ) b).symm

/-- **Theorem 5 (`c3bt02`, Eq. `eq:e3d0192`, `paper04.tex:606-612`)**: infinite-time
`[0, 1]`-zonotope Lebesgue volume for `Matrix.jordanNormalMatrix r lam hsum` (`0 ≤ lam i < 1`). -/
theorem volume_zonotopeInf_jordanNormalMatrix {q n : ℕ} (r : Fin q → ℕ)
    (hsum : ∑ i, r i = n) {lam : Fin q → ℝ} (h0 : ∀ i, 0 ≤ lam i) (h1 : ∀ i, lam i < 1)
    (b : Fin n → ℝ) :
    volume (zonotopeInf (Matrix.jordanNormalMatrix r lam hsum) b) =
      ENNReal.ofReal (shapeFactorJordan r lam *
        ∏ i : Fin q,
          if h : 0 < r i then |b (blockLastIdx r hsum i h)| ^ (r i) / (1 - lam i) ^ (r i)
          else 1) := by
  have hne : volume (zonotopeInf (Matrix.jordanNormalMatrix r lam hsum) b) ≠ ⊤ := by
    rw [volume_zonotopeInf_eq_tsum (summable_abs_genMinorMatrix_jordanNormalMatrix r hsum h0 h1 b)]
    exact ENNReal.ofReal_ne_top
  rw [← ENNReal.ofReal_toReal hne, toReal_volume_zonotopeInf_jordanNormalMatrix r hsum h0 h1 b]

private lemma modalControllabilityJordan_eq {q : ℕ} (r : Fin q → ℕ)
    (beta : ∀ i : Fin q, Fin (r i) → ℝ) (i : Fin q) :
    modalControllabilityJordan r beta i =
      if h : 0 < r i then |beta i ⟨r i - 1, by omega⟩| ^ r i else 1 := rfl

/-- Factor decomposition form of Theorem 5 in terms of `shapeFactorJordan` and
`modalControllabilityJordan`. -/
theorem volume_zonotopeInf_jordanNormalMatrix_eq_factors {q n : ℕ} (r : Fin q → ℕ)
    (hsum : ∑ i, r i = n) {lam : Fin q → ℝ} (h0 : ∀ i, 0 ≤ lam i) (h1 : ∀ i, lam i < 1)
    (b : Fin n → ℝ) :
    volume (zonotopeInf (Matrix.jordanNormalMatrix r lam hsum) b) =
      ENNReal.ofReal (shapeFactorJordan r lam *
        ∏ i : Fin q, modalControllabilityJordan r (splitBlockVec r hsum b) i /
          (1 - lam i) ^ (r i)) := by
  rw [volume_zonotopeInf_jordanNormalMatrix r hsum h0 h1 b]
  congr 2; refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [modalControllabilityJordan_eq]
  by_cases hi : 0 < r i
  · simp only [hi, ↓reduceDIte]; rw [splitBlockVec_last r hsum b i hi]
  · have hi0 : r i = 0 := by omega
    simp [hi0]

/-- **Theorem 5 (`c3bt02`)** for `symmZonotopeInf`, exhibiting the `2 ^ n` scaling. -/
theorem volume_symmZonotopeInf_jordanNormalMatrix {q n : ℕ} (r : Fin q → ℕ)
    (hsum : ∑ i, r i = n) {lam : Fin q → ℝ} (h0 : ∀ i, 0 ≤ lam i) (h1 : ∀ i, lam i < 1)
    (b : Fin n → ℝ) :
    volume (symmZonotopeInf (Matrix.jordanNormalMatrix r lam hsum) b) =
      ENNReal.ofReal ((2 : ℝ) ^ n * (shapeFactorJordan r lam *
        ∏ i : Fin q,
          if h : 0 < r i then |b (blockLastIdx r hsum i h)| ^ (r i) / (1 - lam i) ^ (r i)
          else 1)) := by
  rw [volume_symmZonotopeInf_eq (summable_norm_pow_mulVec_jordanNormalMatrix r hsum h0 h1 b),
    volume_zonotopeInf_jordanNormalMatrix r hsum h0 h1 b, ← ENNReal.ofReal_mul (by positivity)]

private lemma intertwine_of_inv_mul {n : ℕ} {P A B : Matrix (Fin n) (Fin n) ℝ} (hP : IsUnit P)
    (hsim : P⁻¹ * A * P = B) : P * B = A * P := by
  rw [← hsim, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP), Matrix.one_mul]

private lemma isUnit_inv_of_isUnit {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsUnit Q) :
    IsUnit Q⁻¹ :=
  have h := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  ⟨⟨Q⁻¹, Q, Matrix.nonsing_inv_mul Q h, Matrix.mul_nonsing_inv Q h⟩, rfl⟩

private lemma leftEig_inv_jordan {q n : ℕ} (r : Fin q → ℕ) (hsum : ∑ i, r i = n)
    {A Q : Matrix (Fin n) (Fin n) ℝ} {lam : Fin q → ℝ} (hQ : IsUnit Q)
    (hQA : Q * A = Matrix.jordanNormalMatrix r lam hsum * Q) :
    (Q⁻¹)⁻¹ * A * Q⁻¹ = Matrix.jordanNormalMatrix r lam hsum := by
  have h := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  rw [Matrix.nonsing_inv_nonsing_inv Q h, hQA, Matrix.mul_assoc, Matrix.mul_nonsing_inv Q h,
    Matrix.mul_one]

/-- **Theorem 5 (`c3bt02`, Eq. `eq:e3d01921`, `paper04.tex:614-620`)** in Jordan-similarity form for
`P_J⁻¹ * A * P_J = Matrix.jordanNormalMatrix r lam hsum` (`IsUnit P_J`, `0 ≤ lam i < 1`). -/
theorem volume_zonotopeInf_jordan_general {q n : ℕ} (r : Fin q → ℕ) (hsum : ∑ i, r i = n)
    {A P_J : Matrix (Fin n) (Fin n) ℝ} {lam : Fin q → ℝ} (hP : IsUnit P_J)
    (hsim : P_J⁻¹ * A * P_J = Matrix.jordanNormalMatrix r lam hsum)
    (h0 : ∀ i, 0 ≤ lam i) (h1 : ∀ i, lam i < 1) (b : Fin n → ℝ) :
    volume (zonotopeInf A b) = ENNReal.ofReal (|P_J.det| * shapeFactorJordan r lam *
      ∏ i : Fin q,
        if h : 0 < r i then |(P_J⁻¹ *ᵥ b) (blockLastIdx r hsum i h)| ^ (r i) / (1 - lam i) ^ (r i)
        else 1) := by
  have him := image_mulVecLin_zonotopeInf hP (intertwine_of_inv_mul hP hsim) (P_J⁻¹ *ᵥ b)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P_J ((Matrix.isUnit_iff_isUnit_det P_J).mp hP),
    Matrix.one_mulVec] at him
  rw [← him, volume_image_mulVecLin,
    volume_zonotopeInf_jordanNormalMatrix r hsum h0 h1 (P_J⁻¹ *ᵥ b),
    ← ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]

/-- **Theorem 5 (`c3bt02`)** for `symmZonotopeInf` in Jordan-similarity form. -/
theorem volume_symmZonotopeInf_jordan_general {q n : ℕ} (r : Fin q → ℕ) (hsum : ∑ i, r i = n)
    {A P_J : Matrix (Fin n) (Fin n) ℝ} {lam : Fin q → ℝ} (hP : IsUnit P_J)
    (hsim : P_J⁻¹ * A * P_J = Matrix.jordanNormalMatrix r lam hsum)
    (h0 : ∀ i, 0 ≤ lam i) (h1 : ∀ i, lam i < 1) (b : Fin n → ℝ) :
    volume (symmZonotopeInf A b) = ENNReal.ofReal ((2 : ℝ) ^ n *
      (|P_J.det| * shapeFactorJordan r lam *
        ∏ i : Fin q,
          if h : 0 < r i then
            |(P_J⁻¹ *ᵥ b) (blockLastIdx r hsum i h)| ^ (r i) / (1 - lam i) ^ (r i)
          else 1)) := by
  have him := image_mulVecLin_symmZonotopeInf hP (intertwine_of_inv_mul hP hsim) (P_J⁻¹ *ᵥ b)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P_J ((Matrix.isUnit_iff_isUnit_det P_J).mp hP),
    Matrix.one_mulVec] at him
  rw [← him, volume_image_mulVecLin,
    volume_symmZonotopeInf_jordanNormalMatrix r hsum h0 h1 (P_J⁻¹ *ᵥ b),
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1; ring

/-- **Theorem 5 (`c3bt02`, Eq. `eq:e3d01921`, `paper04.tex:614-620`)** in left-eigenvector form for
`Q * A = Matrix.jordanNormalMatrix r lam hsum * Q` (`IsUnit Q`, `P_J := Q⁻¹`). -/
theorem volume_zonotopeInf_jordan_leftEig {q n : ℕ} (r : Fin q → ℕ) (hsum : ∑ i, r i = n)
    {A Q : Matrix (Fin n) (Fin n) ℝ} {lam : Fin q → ℝ} (hQ : IsUnit Q)
    (hQA : Q * A = Matrix.jordanNormalMatrix r lam hsum * Q)
    (h0 : ∀ i, 0 ≤ lam i) (h1 : ∀ i, lam i < 1) (b : Fin n → ℝ) :
    volume (zonotopeInf A b) = ENNReal.ofReal (|(Q⁻¹).det| * shapeFactorJordan r lam *
      ∏ i : Fin q,
        if h : 0 < r i then |Q (blockLastIdx r hsum i h) ⬝ᵥ b| ^ (r i) / (1 - lam i) ^ (r i)
        else 1) := by
  rw [volume_zonotopeInf_jordan_general r hsum (isUnit_inv_of_isUnit hQ)
      (leftEig_inv_jordan r hsum hQ hQA) h0 h1 b,
    Matrix.nonsing_inv_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ)]
  rfl

/-- Left-eigenvector `[-1, 1]`-zonotope volume for
`Q * A = Matrix.jordanNormalMatrix r lam hsum * Q`. -/
theorem volume_symmZonotopeInf_jordan_leftEig {q n : ℕ} (r : Fin q → ℕ) (hsum : ∑ i, r i = n)
    {A Q : Matrix (Fin n) (Fin n) ℝ} {lam : Fin q → ℝ} (hQ : IsUnit Q)
    (hQA : Q * A = Matrix.jordanNormalMatrix r lam hsum * Q)
    (h0 : ∀ i, 0 ≤ lam i) (h1 : ∀ i, lam i < 1) (b : Fin n → ℝ) :
    volume (symmZonotopeInf A b) = ENNReal.ofReal ((2 : ℝ) ^ n *
      (|(Q⁻¹).det| * shapeFactorJordan r lam *
        ∏ i : Fin q,
          if h : 0 < r i then |Q (blockLastIdx r hsum i h) ⬝ᵥ b| ^ (r i) / (1 - lam i) ^ (r i)
          else 1)) := by
  rw [volume_symmZonotopeInf_jordan_general r hsum (isUnit_inv_of_isUnit hQ)
      (leftEig_inv_jordan r hsum hQ hQA) h0 h1 b,
    Matrix.nonsing_inv_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ)]
  rfl

end Theorem5

/-! ### 2. Section 4 Analytical Factors and Extremal Hypercube Width -/

section Section4Factors

/-- Nonnegativity of `shapeFactorJordan` (Eq. (41)). -/
theorem shapeFactorJordan_nonneg {q : ℕ} (r : Fin q → ℕ) (lam : Fin q → ℝ) :
    0 ≤ shapeFactorJordan r lam := by
  rw [shapeFactorJordan_def]; exact mul_nonneg (abs_nonneg _) (abs_nonneg _)

/-- Positivity of `shapeFactorJordan` when `0 ≤ lam i < 1` and active block eigenvalues are
pairwise distinct (`Set.InjOn lam {i | 0 < r i}`). -/
theorem shapeFactorJordan_pos_of_injOn {q : ℕ} {r : Fin q → ℕ} {lam : Fin q → ℝ}
    (h0 : ∀ i, 0 ≤ lam i) (h1 : ∀ i, lam i < 1) (hinj : Set.InjOn lam {i | 0 < r i}) :
    0 < shapeFactorJordan r lam := by
  rw [shapeFactorJordan_def]
  refine mul_pos (abs_pos.mpr ?_) (abs_pos.mpr ?_)
  · refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    by_cases hij : r i * r j = 0
    · simp [hij]
    · exact pow_ne_zero _ (div_ne_zero (sub_ne_zero.mpr (hinj.ne
        (Nat.pos_of_ne_zero (left_ne_zero_of_mul hij))
        (Nat.pos_of_ne_zero (right_ne_zero_of_mul hij)) (Finset.mem_Ioi.mp hj).ne))
        (ne_of_gt (by nlinarith [h0 i, h0 j, h1 i, h1 j])))
  · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
      pow_ne_zero _ (inv_ne_zero (ne_of_gt (by nlinarith [h0 i, h1 i])))

/-- Vanishing of `shapeFactorJordan` whenever two distinct active blocks share an eigenvalue. -/
theorem shapeFactorJordan_eq_zero_of_not_injOn {q : ℕ} (r : Fin q → ℕ) (lam : Fin q → ℝ)
    (hrep : ¬ Set.InjOn lam {i | 0 < r i}) : shapeFactorJordan r lam = 0 := by
  rw [shapeFactorJordan_def]
  simp only [Set.InjOn, Set.mem_ofPred_eq, not_forall] at hrep
  obtain ⟨i, hi, j, hj, heq, hne⟩ := hrep
  suffices hcross : (∏ a : Fin q, ∏ c ∈ Finset.Ioi a,
      ((lam a - lam c) / (1 - lam a * lam c)) ^ (r a * r c)) = 0 by simp [hcross]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact Finset.prod_eq_zero (Finset.mem_univ i)
      (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) (by
        rw [heq, sub_self, zero_div, zero_pow (Nat.mul_pos hi hj).ne']))
  · exact Finset.prod_eq_zero (Finset.mem_univ j)
      (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) (by
        rw [heq, sub_self, zero_div, zero_pow (Nat.mul_pos hj hi).ne']))

/-- Degeneration of `volume (zonotopeInf (Matrix.jordanNormalMatrix r lam hsum) b)` to `0` on
repeated active block eigenvalues. -/
theorem volume_zonotopeInf_jordanNormalMatrix_eq_zero_of_not_injOn {q n : ℕ} (r : Fin q → ℕ)
    (hsum : ∑ i, r i = n) {lam : Fin q → ℝ} (h0 : ∀ i, 0 ≤ lam i) (h1 : ∀ i, lam i < 1)
    (hrep : ¬ Set.InjOn lam {i | 0 < r i}) (b : Fin n → ℝ) :
    volume (zonotopeInf (Matrix.jordanNormalMatrix r lam hsum) b) = 0 := by
  rw [volume_zonotopeInf_jordanNormalMatrix r hsum h0 h1 b,
    shapeFactorJordan_eq_zero_of_not_injOn r lam hrep, zero_mul, ENNReal.ofReal_zero]

/-- Upper bound `≤ 1` on the cross-block eigenvalue factor in `shapeFactorJordan` (`0 ≤ lam < 1`).
-/
theorem shapeFactorJordan_cross_le_one {q : ℕ} (r : Fin q → ℕ) {lam : Fin q → ℝ}
    (h0 : ∀ i, 0 ≤ lam i) (h1 : ∀ i, lam i < 1) :
    |∏ i : Fin q, ∏ j ∈ Finset.Ioi i,
        ((lam i - lam j) / (1 - lam i * lam j)) ^ (r i * r j)| ≤ 1 := by
  rw [Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
  rw [Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_
  rw [abs_pow]
  have hden : 0 < 1 - lam i * lam j := by nlinarith [h0 i, h0 j, h1 i, h1 j]
  refine pow_le_one₀ (abs_nonneg _) ?_
  rw [abs_div, abs_of_pos hden, div_le_one hden]
  exact abs_le.mpr ⟨by nlinarith [h0 i, h0 j, h1 i, h1 j], by nlinarith [h0 i, h0 j, h1 i, h1 j]⟩

/-- Lower bound `1 ≤ |∏ i, (1 - lam i ^ 2)⁻¹ ^ (r i * (r i - 1) / 2)|` (`0 ≤ lam < 1`). -/
theorem one_le_shapeFactorJordan_diag {q : ℕ} (r : Fin q → ℕ) {lam : Fin q → ℝ}
    (h0 : ∀ i, 0 ≤ lam i) (h1 : ∀ i, lam i < 1) :
    1 ≤ |∏ i : Fin q, (1 - lam i ^ 2)⁻¹ ^ (r i * (r i - 1) / 2)| := by
  rw [abs_of_nonneg (Finset.prod_nonneg fun i _ ↦
    pow_nonneg (inv_nonneg.mpr (by nlinarith [h0 i, h1 i])) _)]
  exact Finset.one_le_prod₀ fun i _ ↦
    one_le_pow₀ ((one_le_inv₀ (by nlinarith [h0 i, h1 i])).mpr (by nlinarith [h0 i]))

/-- When every Jordan block has size `r i ≤ 1`, `shapeFactorJordan r lam ≤ 1` (`0 ≤ lam < 1`). -/
theorem shapeFactorJordan_le_one_of_le_one {q : ℕ} {r : Fin q → ℕ} (hr : ∀ i, r i ≤ 1)
    {lam : Fin q → ℝ} (h0 : ∀ i, 0 ≤ lam i) (h1 : ∀ i, lam i < 1) :
    shapeFactorJordan r lam ≤ 1 := by
  rw [shapeFactorJordan_def]
  have hdiag : (∏ i : Fin q, (1 - lam i ^ 2)⁻¹ ^ (r i * (r i - 1) / 2)) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by
      have hi : r i * (r i - 1) = 0 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hr i) with h | h <;> simp [h]
      simp [hi]
  rw [hdiag, abs_one, mul_one]
  exact shapeFactorJordan_cross_le_one r h0 h1

private lemma circumscribedSideJordan_eq_sum {q : ℕ} (r : Fin q → ℕ) (lam : Fin q → ℝ)
    (beta : ∀ k : Fin q, Fin (r k) → ℝ) (i : Fin q) (j : Fin (r i)) :
    circumscribedSideJordan r lam beta i j =
      ∑ s ∈ Finset.range (r i - j.1),
        (if h : j.1 + s < r i then |beta i ⟨j.1 + s, h⟩| else 0) / (1 - lam i) ^ (s + 1) := by
  suffices h : ∀ (d jn : ℕ) (hj : jn < r i), r i - 1 - jn = d →
      circumscribedSideJordan r lam beta i ⟨jn, hj⟩ =
        ∑ s ∈ Finset.range (r i - jn),
          (if h : jn + s < r i then |beta i ⟨jn + s, h⟩| else 0) / (1 - lam i) ^ (s + 1) from
    h (r i - 1 - j.1) j.1 j.isLt rfl
  intro d; induction d with
  | zero =>
    intro jn hj hd; have hj_eq : jn = r i - 1 := by omega
    subst hj_eq
    rw [circumscribedSideJordan_last r lam beta i (by omega),
      show r i - (r i - 1) = 1 by omega, Finset.sum_range_one]
    simp [hj]
  | succ d ih =>
    intro jn hj hd; have hj1 : jn + 1 < r i := by omega
    rw [circumscribedSideJordan_step lam beta i hj1, ih (jn + 1) hj1 (by omega),
      show r i - jn = (r i - (jn + 1)) + 1 by omega, Finset.sum_range_succ', add_comm, add_div,
      Finset.sum_div]
    simp only [add_zero, zero_add, pow_one, hj, ↓reduceDIte]
    congr 1; refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs' := Finset.mem_range.mp hs
    have h1 : jn + (s + 1) < r i := by omega
    have h2 : jn + 1 + s < r i := by omega
    simp only [h1, h2, ↓reduceDIte]; rw [div_div, pow_succ]; congr 3; ext; simp; omega

private lemma upperJordanBlock_pow_mulVec_apply {m : ℕ} (μ : ℝ) (v : Fin m → ℝ) (k : ℕ)
    (j : Fin m) :
    ((Matrix.upperJordanBlock m μ ^ k) *ᵥ v) j =
      ∑ s ∈ Finset.range (m - j.1),
        (k.choose s : ℝ) * μ ^ (k - s) * (if h : j.1 + s < m then v ⟨j.1 + s, h⟩ else 0) := by
  rw [Matrix.mulVec, dotProduct]
  have hsub : (∑ l : Fin m, (Matrix.upperJordanBlock m μ ^ k) j l * v l) =
      ∑ l ∈ Finset.Ici j, (Matrix.upperJordanBlock m μ ^ k) j l * v l := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.Ici j))]
    intro l _ hl
    have hnot : ¬ j.1 ≤ l.1 := fun hle ↦ hl (Finset.mem_Ici.mpr (Fin.le_def.mpr hle))
    rw [Matrix.upperJordanBlock_pow_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), zero_mul]
  rw [hsub]
  refine Finset.sum_nbij' (fun l ↦ l.1 - j.1)
    (fun s ↦ if h : j.1 + s < m then ⟨j.1 + s, h⟩ else j)
    (fun l hl ↦ Finset.mem_range.mpr (by
      have hjl : j.1 ≤ l.1 := Fin.le_def.mp (Finset.mem_Ici.mp hl); have := l.isLt; omega))
    (fun s hs ↦ by
      have hlt : j.1 + s < m := by have := Finset.mem_range.mp hs; omega
      simp [hlt, Finset.mem_Ici, Fin.le_def])
    (fun l hl ↦ by
      have hjl : j.1 ≤ l.1 := Fin.le_def.mp (Finset.mem_Ici.mp hl)
      have hlt : j.1 + (l.1 - j.1) < m := by have := l.isLt; omega
      simp [hlt, Fin.ext_iff]; omega)
    (fun s hs ↦ by
      have hlt : j.1 + s < m := by have := Finset.mem_range.mp hs; omega
      simp [hlt])
    (fun l hl ↦ by
      have hjl : j.1 ≤ l.1 := Fin.le_def.mp (Finset.mem_Ici.mp hl)
      have hlt : j.1 + (l.1 - j.1) < m := by have := l.isLt; omega
      rw [Matrix.upperJordanBlock_pow_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hjl h)]
      simp only [hlt, ↓reduceDIte]; congr 2; ext; simp; omega)

private lemma hasSum_choose_mul_pow_sub (s : ℕ) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) :
    HasSum (fun k : ℕ ↦ (k.choose s : ℝ) * lam ^ (k - s)) ((1 - lam)⁻¹ ^ (s + 1)) := by
  rw [← hasSum_nat_add_iff' s]
  have hzero : (∑ k ∈ Finset.range s, (k.choose s : ℝ) * lam ^ (k - s)) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk), Nat.cast_zero, zero_mul]
  rw [hzero, sub_zero]
  simpa [Nat.add_sub_cancel] using hasSum_choose_add_mul_pow s h0 h1

/-- Nonnegativity of `circumscribedSideJordan` for `lam i < 1`. -/
theorem circumscribedSideJordan_nonneg {q : ℕ} (r : Fin q → ℕ) {lam : Fin q → ℝ}
    (beta : ∀ k : Fin q, Fin (r k) → ℝ) {i : Fin q} (h1 : lam i < 1) (j : Fin (r i)) :
    0 ≤ circumscribedSideJordan r lam beta i j := by
  rw [circumscribedSideJordan_eq_sum]
  refine Finset.sum_nonneg fun s _ ↦ div_nonneg ?_ (pow_nonneg (sub_nonneg.mpr h1.le) _)
  split_ifs <;> [exact abs_nonneg _; exact le_rfl]

/-- Coordinatewise extremal-width bound (`paper04.tex:683`): for `0 ≤ lam i < 1`, every point `x`
in `symmZonotopeInf (Matrix.upperJordanBlock (r i) (lam i)) (beta i)` satisfies
`|x j| ≤ circumscribedSideJordan r lam beta i j`. -/
theorem abs_coord_le_circumscribedSideJordan {q : ℕ} (r : Fin q → ℕ) {lam : Fin q → ℝ}
    (beta : ∀ k : Fin q, Fin (r k) → ℝ) (i : Fin q) (h0 : 0 ≤ lam i) (h1 : lam i < 1)
    {x : Fin (r i) → ℝ}
    (hx : x ∈ symmZonotopeInf (Matrix.upperJordanBlock (r i) (lam i)) (beta i))
    (j : Fin (r i)) :
    |x j| ≤ circumscribedSideJordan r lam beta i j := by
  obtain ⟨c, hc, hsum⟩ := (mem_symmZonotopeInf_iff _ _).mp hx
  have htend :
      Filter.Tendsto
        (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
          c k * ((Matrix.upperJordanBlock (r i) (lam i) ^ k) *ᵥ beta i) j)
        Filter.atTop (nhds (x j)) := by
    simpa [Function.comp_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      (continuous_apply j).continuousAt.tendsto.comp hsum.tendsto_sum_nat
  refine le_of_tendsto (continuous_abs.continuousAt.tendsto.comp htend)
    (Filter.Eventually.of_forall fun N ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_)
  let w : ℕ → ℝ := fun s ↦ if h : j.1 + s < r i then beta i ⟨j.1 + s, h⟩ else 0
  calc (∑ k ∈ Finset.range N, |c k * ((Matrix.upperJordanBlock (r i) (lam i) ^ k) *ᵥ beta i) j|)
      ≤ ∑ k ∈ Finset.range N,
          ∑ s ∈ Finset.range (r i - j.1), (k.choose s : ℝ) * lam i ^ (k - s) * |w s| := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [abs_mul, upperJordanBlock_pow_mulVec_apply]
        refine (mul_le_of_le_one_left (abs_nonneg _) (hc k)).trans ?_
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h0 _))]
    _ = ∑ s ∈ Finset.range (r i - j.1),
          (∑ k ∈ Finset.range N, (k.choose s : ℝ) * lam i ^ (k - s)) * |w s| := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun s _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ s ∈ Finset.range (r i - j.1), (1 - lam i)⁻¹ ^ (s + 1) * |w s| := by
        refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hs := hasSum_choose_mul_pow_sub s h0 h1
        rw [← hs.tsum_eq]
        exact hs.summable.sum_le_tsum (Finset.range N) fun k _ ↦
          mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h0 _)
    _ = circumscribedSideJordan r lam beta i j := by
        rw [circumscribedSideJordan_eq_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [inv_pow, mul_comm, ← div_eq_mul_inv]; dsimp only [w]; split_ifs <;> simp

/-- Attainability of `circumscribedSideJordan` (`paper04.tex:647`, `eq:64`) under the same-sign
assumption `(∀ k, 0 ≤ beta i k) ∨ (∀ k, beta i k ≤ 0)`: `x = ∑' k, (A ^ k) *ᵥ beta i` achieves
`|x j| = circumscribedSideJordan r lam beta i j` for all `j : Fin (r i)`. -/
theorem circumscribedSideJordan_mem_symmZonotopeInf_of_sameSign {q : ℕ} (r : Fin q → ℕ)
    {lam : Fin q → ℝ} (beta : ∀ k : Fin q, Fin (r k) → ℝ) (i : Fin q)
    (h0 : 0 ≤ lam i) (h1 : lam i < 1)
    (hsame : (∀ k, 0 ≤ beta i k) ∨ (∀ k, beta i k ≤ 0)) :
    ∃ x ∈ symmZonotopeInf (Matrix.upperJordanBlock (r i) (lam i)) (beta i),
      ∀ j : Fin (r i), |x j| = circumscribedSideJordan r lam beta i j := by
  have hs := summable_norm_pow_mulVec_upperJordanBlock h0 h1 (beta i)
  have hsum : HasSum (fun k : ℕ ↦ (1 : ℝ) • ((Matrix.upperJordanBlock (r i) (lam i) ^ k) *ᵥ
      beta i)) (∑' k : ℕ, (Matrix.upperJordanBlock (r i) (lam i) ^ k) *ᵥ beta i) := by
    simpa only [one_smul] using hs.of_norm.hasSum
  refine ⟨∑' k : ℕ, (Matrix.upperJordanBlock (r i) (lam i) ^ k) *ᵥ beta i,
    (mem_symmZonotopeInf_iff _ _).mpr ⟨fun _ ↦ 1, fun _ ↦ by norm_num, hsum⟩, fun j ↦ ?_⟩
  have hcoord :
      HasSum (fun k : ℕ ↦ ((Matrix.upperJordanBlock (r i) (lam i) ^ k) *ᵥ beta i) j)
        ((∑' k : ℕ, (Matrix.upperJordanBlock (r i) (lam i) ^ k) *ᵥ beta i) j) := by
    simpa only [one_smul] using Pi.hasSum.mp hsum j
  have htsum_val :
      HasSum (fun k : ℕ ↦ ((Matrix.upperJordanBlock (r i) (lam i) ^ k) *ᵥ beta i) j)
        (∑ s ∈ Finset.range (r i - j.1),
          (if h : j.1 + s < r i then beta i ⟨j.1 + s, h⟩ else 0) / (1 - lam i) ^ (s + 1)) := by
    rw [show (fun k : ℕ ↦ ((Matrix.upperJordanBlock (r i) (lam i) ^ k) *ᵥ beta i) j) =
        fun k ↦ ∑ s ∈ Finset.range (r i - j.1), (k.choose s : ℝ) * lam i ^ (k - s) *
          (if h : j.1 + s < r i then beta i ⟨j.1 + s, h⟩ else 0) from
      funext fun k ↦ upperJordanBlock_pow_mulVec_apply (lam i) (beta i) k j]
    refine hasSum_sum fun s _ ↦ ?_
    have hs_sub := (hasSum_choose_mul_pow_sub s h0 h1).mul_right
      (if h : j.1 + s < r i then beta i ⟨j.1 + s, h⟩ else 0)
    rwa [inv_pow, mul_comm, ← div_eq_mul_inv] at hs_sub
  rw [hcoord.unique htsum_val]
  rcases hsame with hpos | hneg
  · have hsum_eq :
        (∑ s ∈ Finset.range (r i - j.1),
          (if h : j.1 + s < r i then beta i ⟨j.1 + s, h⟩ else 0) / (1 - lam i) ^ (s + 1)) =
        circumscribedSideJordan r lam beta i j := by
      rw [circumscribedSideJordan_eq_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs with h <;> [rw [abs_of_nonneg (hpos _)]; rfl]
    rw [hsum_eq, abs_of_nonneg (circumscribedSideJordan_nonneg r beta h1 j)]
  · have hsum_eq :
        (∑ s ∈ Finset.range (r i - j.1),
          (if h : j.1 + s < r i then beta i ⟨j.1 + s, h⟩ else 0) / (1 - lam i) ^ (s + 1)) =
        -circumscribedSideJordan r lam beta i j := by
      rw [circumscribedSideJordan_eq_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs with h
      · rw [abs_of_nonpos (hneg _)]; ring
      · simp
    rw [hsum_eq, abs_neg, abs_of_nonneg (circumscribedSideJordan_nonneg r beta h1 j)]

/-- Circumscribed hypercube volume bound (`paper04.tex:683`) for a single Jordan block. -/
theorem volume_symmZonotopeInf_upperJordanBlock_le_box {q : ℕ} (r : Fin q → ℕ)
    {lam : Fin q → ℝ} (beta : ∀ k : Fin q, Fin (r k) → ℝ) (i : Fin q)
    (h0 : 0 ≤ lam i) (h1 : lam i < 1) :
    (volume (symmZonotopeInf (Matrix.upperJordanBlock (r i) (lam i)) (beta i))).toReal ≤
      ∏ j : Fin (r i), (2 * circumscribedSideJordan r lam beta i j) := by
  let box : Set (Fin (r i) → ℝ) := Set.pi Set.univ fun j ↦
    Set.Icc (-circumscribedSideJordan r lam beta i j) (circumscribedSideJordan r lam beta i j)
  have hvol_box : volume box =
      ∏ j : Fin (r i), ENNReal.ofReal (2 * circumscribedSideJordan r lam beta i j) := by
    change (Measure.pi fun _ ↦ volume) box = _; rw [Measure.pi_pi]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [Real.volume_Icc, sub_neg_eq_add, ← two_mul]
  have hsub : symmZonotopeInf (Matrix.upperJordanBlock (r i) (lam i)) (beta i) ⊆ box :=
    fun x hx j _ ↦ abs_le.mp (abs_coord_le_circumscribedSideJordan r beta i h0 h1 hx j)
  refine (ENNReal.toReal_mono (hvol_box ▸ ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top)
    (measure_mono hsub)).trans_eq ?_
  rw [hvol_box, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun j _ ↦
    ENNReal.toReal_ofReal (mul_nonneg zero_le_two (circumscribedSideJordan_nonneg r beta h1 j))

/-- Non-vacuity witnesses for Theorem 5 and Section 4: `fig:as03` (`upperJordanBlock 2 (9 / 10)`
with `![7 / 10, 1]` and `![0, 1]`), a 2-block `Fin 3` distinct-eigenvalue example, and a 2-block
`Fin 3` repeated-eigenvalue zero-volume example. -/
theorem jordanVolume_witness :
    let J₂ := Matrix.upperJordanBlock 2 (9 / 10 : ℝ)
    let r₁ : Fin 1 → ℕ := fun _ ↦ 2
    let lam₁ : Fin 1 → ℝ := fun _ ↦ 9 / 10
    let b₁ : Fin 2 → ℝ := ![7 / 10, 1]
    let b₂ : Fin 2 → ℝ := ![0, 1]
    let r₃ : Fin 2 → ℕ := ![2, 1]
    let hsum₃ : ∑ i : Fin 2, r₃ i = 3 := by decide
    let lam₃ : Fin 2 → ℝ := ![1 / 2, 1 / 3]
    let lam_rep : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let b₃ : Fin 3 → ℝ := ![0, 2, 3]
    (b₁ ≠ b₂ ∧
      volume (zonotopeInf J₂ b₁) = volume (zonotopeInf J₂ b₂) ∧
      volume (zonotopeInf J₂ b₁) = ENNReal.ofReal (10000 / 19) ∧
      volume (symmZonotopeInf J₂ b₁) = ENNReal.ofReal (40000 / 19) ∧
      circumscribedSideJordan r₁ lam₁ (fun _ ↦ b₁) 0 0 = 107 ∧
      circumscribedSideJordan r₁ lam₁ (fun _ ↦ b₂) 0 0 = 100 ∧
      circumscribedSideJordan r₁ lam₁ (fun _ ↦ b₁) 0 1 = 10 ∧
      ∃ x ∈ symmZonotopeInf J₂ b₁, ∀ j : Fin 2,
        |x j| = circumscribedSideJordan r₁ lam₁ (fun _ ↦ b₁) 0 j) ∧
    (shapeFactorJordan r₃ lam₃ = 4 / 75 ∧
      0 < shapeFactorJordan r₃ lam₃ ∧
      volume (zonotopeInf (Matrix.jordanNormalMatrix r₃ lam₃ hsum₃) b₃) =
        ENNReal.ofReal (96 / 25) ∧
      volume (symmZonotopeInf (Matrix.jordanNormalMatrix r₃ lam₃ hsum₃) b₃) =
        ENNReal.ofReal (768 / 25) ∧
      0 < volume (symmZonotopeInf (Matrix.jordanNormalMatrix r₃ lam₃ hsum₃) b₃)) ∧
    (b₃ 1 ≠ 0 ∧ b₃ 2 ≠ 0 ∧
      shapeFactorJordan r₃ lam_rep = 0 ∧
      volume (zonotopeInf (Matrix.jordanNormalMatrix r₃ lam_rep hsum₃) b₃) = 0 ∧
      volume (symmZonotopeInf (Matrix.jordanNormalMatrix r₃ lam_rep hsum₃) b₃) = 0) := by
  intro J₂ r₁ lam₁ b₁ b₂ r₃ hsum₃ lam₃ lam_rep b₃
  have hne : b₁ ≠ b₂ := fun h ↦ by have h0 := congrFun h 0; norm_num [b₁, b₂] at h0
  have hv₁ : volume (zonotopeInf J₂ b₁) = ENNReal.ofReal (10000 / 19) := by
    rw [volume_zonotopeInf_upperJordanBlock (by decide : 0 < 2) (by norm_num) (by norm_num) b₁]
    norm_num [b₁]
  have hv₂ : volume (zonotopeInf J₂ b₂) = ENNReal.ofReal (10000 / 19) := by
    rw [volume_zonotopeInf_upperJordanBlock (by decide : 0 < 2) (by norm_num) (by norm_num) b₂]
    norm_num [b₂]
  have hsv₁ : volume (symmZonotopeInf J₂ b₁) = ENNReal.ofReal (40000 / 19) := by
    rw [volume_symmZonotopeInf_upperJordanBlock (by decide : 0 < 2) (by norm_num) (by norm_num) b₁]
    norm_num [b₁]
  have hcs10 : circumscribedSideJordan r₁ lam₁ (fun _ ↦ b₁) 0 0 = 107 := by
    rw [show (0 : Fin (r₁ 0)) = ⟨0, by decide⟩ from rfl,
      circumscribedSideJordan_step lam₁ (fun _ ↦ b₁) 0 (by decide : 0 + 1 < r₁ 0),
      show (⟨0 + 1, by decide⟩ : Fin (r₁ 0)) = ⟨r₁ 0 - 1, by decide⟩ from rfl,
      circumscribedSideJordan_last r₁ lam₁ (fun _ ↦ b₁) 0 (by decide : 0 < r₁ 0)]
    norm_num [lam₁, b₁]
  have hcs20 : circumscribedSideJordan r₁ lam₁ (fun _ ↦ b₂) 0 0 = 100 := by
    rw [show (0 : Fin (r₁ 0)) = ⟨0, by decide⟩ from rfl,
      circumscribedSideJordan_step lam₁ (fun _ ↦ b₂) 0 (by decide : 0 + 1 < r₁ 0),
      show (⟨0 + 1, by decide⟩ : Fin (r₁ 0)) = ⟨r₁ 0 - 1, by decide⟩ from rfl,
      circumscribedSideJordan_last r₁ lam₁ (fun _ ↦ b₂) 0 (by decide : 0 < r₁ 0)]
    norm_num [lam₁, b₂]
  have hcs11 : circumscribedSideJordan r₁ lam₁ (fun _ ↦ b₁) 0 1 = 10 := by
    rw [show (1 : Fin (r₁ 0)) = ⟨r₁ 0 - 1, by decide⟩ from rfl,
      circumscribedSideJordan_last r₁ lam₁ (fun _ ↦ b₁) 0 (by decide : 0 < r₁ 0)]
    norm_num [lam₁, b₁]
  have hex_x := circumscribedSideJordan_mem_symmZonotopeInf_of_sameSign r₁ (lam := lam₁)
    (fun _ ↦ b₁) 0 (by norm_num [lam₁]) (by norm_num [lam₁])
    (Or.inl fun k ↦ by fin_cases k <;> norm_num [b₁])
  have h0_3 : ∀ i, 0 ≤ lam₃ i := fun i ↦ by fin_cases i <;> norm_num [lam₃]
  have h1_3 : ∀ i, lam₃ i < 1 := fun i ↦ by fin_cases i <;> norm_num [lam₃]
  have hsf₃ : shapeFactorJordan r₃ lam₃ = 4 / 75 := by
    rw [shapeFactorJordan_def, Fin.prod_univ_two, Fin.prod_univ_two,
      show Finset.Ioi (0 : Fin 2) = {1} by decide, show Finset.Ioi (1 : Fin 2) = ∅ by decide]
    norm_num [r₃, lam₃]
  have hidx0 : blockLastIdx r₃ hsum₃ 0 (by decide) = 1 :=
    Fin.ext (by rw [blockLastIdx_def]; simp [r₃])
  have hidx1 : blockLastIdx r₃ hsum₃ 1 (by decide) = 2 :=
    Fin.ext (by rw [blockLastIdx_def]; simp [r₃])
  have hv₃ : volume (zonotopeInf (Matrix.jordanNormalMatrix r₃ lam₃ hsum₃) b₃) =
      ENNReal.ofReal (96 / 25) := by
    rw [volume_zonotopeInf_jordanNormalMatrix r₃ hsum₃ h0_3 h1_3 b₃, hsf₃, Fin.prod_univ_two]
    simp only [show (0 : ℕ) < r₃ 0 by decide, show (0 : ℕ) < r₃ 1 by decide, ↓reduceDIte,
      hidx0, hidx1]
    norm_num [r₃, lam₃, b₃]
  have hsv₃ : volume (symmZonotopeInf (Matrix.jordanNormalMatrix r₃ lam₃ hsum₃) b₃) =
      ENNReal.ofReal (768 / 25) := by
    rw [volume_symmZonotopeInf_jordanNormalMatrix r₃ hsum₃ h0_3 h1_3 b₃, hsf₃, Fin.prod_univ_two]
    simp only [show (0 : ℕ) < r₃ 0 by decide, show (0 : ℕ) < r₃ 1 by decide, ↓reduceDIte,
      hidx0, hidx1]
    norm_num [r₃, lam₃, b₃]
  have h0_rep : ∀ i, 0 ≤ lam_rep i := fun i ↦ by fin_cases i <;> norm_num [lam_rep]
  have h1_rep : ∀ i, lam_rep i < 1 := fun i ↦ by fin_cases i <;> norm_num [lam_rep]
  have hrep : ¬ Set.InjOn lam_rep {i | 0 < r₃ i} := fun h ↦
    absurd (@h 0 (by simp [r₃]) 1 (by simp [r₃]) (by norm_num [lam_rep])) (by decide)
  have hsf_rep := shapeFactorJordan_eq_zero_of_not_injOn r₃ lam_rep hrep
  have hv_rep := volume_zonotopeInf_jordanNormalMatrix_eq_zero_of_not_injOn r₃ hsum₃ h0_rep h1_rep
    hrep b₃
  have hsv_rep : volume (symmZonotopeInf (Matrix.jordanNormalMatrix r₃ lam_rep hsum₃) b₃) = 0 := by
    rw [volume_symmZonotopeInf_jordanNormalMatrix r₃ hsum₃ h0_rep h1_rep b₃, hsf_rep, zero_mul,
      mul_zero, ENNReal.ofReal_zero]
  exact ⟨⟨hne, hv₁.trans hv₂.symm, hv₁, hsv₁, hcs10, hcs20, hcs11, hex_x⟩,
    ⟨hsf₃, hsf₃ ▸ by norm_num, hv₃, hsv₃, hsv₃ ▸ ENNReal.ofReal_pos.mpr (by norm_num)⟩,
    ⟨by norm_num [b₃], by norm_num [b₃], hsf_rep, hv_rep, hsv_rep⟩⟩

end Section4Factors

end Papers.arxiv_2004_07982
