module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Alman, Virginia Vassilevska Williams,
   "A Refined Laser Method and Faster Matrix Multiplication", arXiv:2010.05846,
   https://arxiv.org/abs/2010.05846, DOI: https://doi.org/10.46298/theoretics.24.21. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2010_05846.LaserAppendix
public import Papers.arxiv_2010_05846.TensorValue
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic

import Papers.arxiv_2010_05846.Diagonalization
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block Partitioning, Multinomial Degree Regularity, and `ZMod M` Hashing Helpers

This module formalizes the tensor-level corollary of Theorem 3.2 (`thm:opt1`), nonzero subtensor
`τ`-value bounds, unrestricted-density block diagonalization, Kronecker-power block partitioning
and multinomial degree regularity (Steps 1–2 of Theorem 4.1), linear independence and fiber counts
over `ZMod M` for Salem–Spencer hashing (Step 3), and pair pruning (Step 4) from Alman and
Vassilevska Williams (arXiv:2010.05846), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2010_05846

open Filter Topology PaperLib PaperLib.PiTensorProduct
open scoped BigOperators

/-! ## Section 1: Tensor-Level General Diagonalization Optimality (`thm:opt1`) -/

/-- Tensor-level form of `general_diagonalization_optimality` (`thm:opt1`, Section 3.2):
for sufficiently large `n` and every `1 ≤ m ≤ n`, there exists a 3-tensor `T` over `Fin n`
containing the full diagonal plus `m * n` pairwise-distinct off-diagonal entries such that any
subset `I ⊆ Fin n` whose zeroing-out leaves only the diagonal must satisfy
`|I| < n log n / √m`. -/
theorem general_tensor_diagonalization_optimality (R : Type*) [Semiring R] [Nontrivial R] :
    ∃ n₀ : ℕ, ∀ n m : ℕ, n₀ ≤ n → 1 ≤ m → m ≤ n →
      ∃ (T : Fin n × Fin n × Fin n → R) (S_off : Finset (Fin n × Fin n × Fin n)),
        S_off.card = m * n ∧
        (∀ p ∈ S_off, p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.2.2 ≠ p.1) ∧
        (∀ i : Fin n, T (i, i, i) = 1) ∧
        (∀ p : Fin n × Fin n × Fin n, T p ≠ 0 ↔ (p.1 = p.2.1 ∧ p.2.1 = p.2.2) ∨ p ∈ S_off) ∧
        ∀ I : Finset (Fin n),
          (∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, T (i, j, k) ≠ 0 → i = j ∧ j = k) →
          (I.card : ℝ) < (n : ℝ) * Real.log (n : ℝ) / Real.sqrt (m : ℝ) := by
  classical
  rcases general_diagonalization_optimality with ⟨n₀, hopt⟩
  refine ⟨n₀, fun n m hn hm hmn ↦ ?_⟩
  rcases hopt n m hn hm hmn with ⟨S_off, hdist, hcard, hcov⟩
  let T : Fin n × Fin n × Fin n → R := fun p ↦
    if (p.1 = p.2.1 ∧ p.2.1 = p.2.2) ∨ p ∈ S_off then 1 else 0
  have hT_ne : ∀ p, T p ≠ 0 ↔ (p.1 = p.2.1 ∧ p.2.1 = p.2.2) ∨ p ∈ S_off := by
    intro p; simp only [T]; split_ifs with h
    · exact ⟨fun _ ↦ h, fun _ ↦ one_ne_zero⟩
    · exact ⟨fun h0 ↦ absurd rfl h0, fun h' ↦ absurd h' h⟩
  refine ⟨T, S_off, hcard, hdist, fun i ↦ by simp [T], hT_ne, fun I hI ↦ ?_⟩
  by_contra hge; push Not at hge
  rcases hcov I hge with ⟨t, htS, ht1, ht2, ht3⟩
  exact (hdist t htS).1 (hI t.1 ht1 t.2.1 ht2 t.2.2 ht3 ((hT_ne t).mpr (Or.inr htS))).1

/-! ## Section 2: Nonzero Tensor Value Lower Bound and Zero Tensor Value -/

/-- The scalar tensor `⟨1, 1, 1⟩` has `τ`-value at least `1` for every `τ : ℝ`. -/
theorem one_le_tauValue_matMulTensor_one (F : Type*) [Field F] (τ : ℝ) :
    1 ≤ tauValue F (matMulTensor F 1 1 1) τ := by
  have hiso1 : TriIso
      (triSigmaDirectSum fun _ : Fin 1 ↦ matMulTensor F 1 1 1)
      (matMulTensor F 1 1 1) := by
    rw [triIso_iff]
    refine ⟨⟨fun p ↦ p.2, fun x ↦ ⟨0, x⟩,
        fun ⟨i, _⟩ ↦ Sigma.ext (Subsingleton.elim 0 i) HEq.rfl, fun _ ↦ rfl⟩,
      ⟨fun p ↦ p.2, fun y ↦ ⟨0, y⟩,
        fun ⟨i, _⟩ ↦ Sigma.ext (Subsingleton.elim 0 i) HEq.rfl, fun _ ↦ rfl⟩,
      ⟨fun p ↦ p.2, fun z ↦ ⟨0, z⟩,
        fun ⟨i, _⟩ ↦ Sigma.ext (Subsingleton.elim 0 i) HEq.rfl, fun _ ↦ rfl⟩,
      fun ⟨i, _⟩ ⟨j, _⟩ ⟨k, _⟩ ↦ by
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Subsingleton.elim k 0]; simp⟩
  have hiso_sym : TriIso (matMulTensor F 1 1 1) (symTensor (matMulTensor F 1 1 1)) := by
    rw [triIso_iff]
    refine ⟨⟨fun _ ↦ ((0, 0), (0, 0), (0, 0)), fun _ ↦ (0, 0),
        fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩,
      ⟨fun _ ↦ ((0, 0), (0, 0), (0, 0)), fun _ ↦ (0, 0),
        fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩,
      ⟨fun _ ↦ ((0, 0), (0, 0), (0, 0)), fun _ ↦ (0, 0),
        fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩,
      fun ⟨i, j⟩ ⟨j', k⟩ ⟨k', i'⟩ ↦ by
        fin_cases i; fin_cases j; fin_cases j'; fin_cases k; fin_cases k'; fin_cases i'
        simp [symTensor_apply]⟩
  have hge := tauValue_ge_of_witness F (matMulTensor F 1 1 1) τ (n := 1) (m := 1) le_rfl
    (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ ↦ Nat.one_pos) (fun _ ↦ Nat.one_pos) (fun _ ↦ Nat.one_pos)
    (((hiso1.trans hiso_sym).trans (triIso_triTensorPow_one _).symm).triRestrictsTo)
  simpa using hge

/-- Every nonzero finite coordinate 3-tensor over a field `F` satisfies `1 ≤ tauValue F T τ`. -/
theorem one_le_tauValue_of_ne_zero (F : Type*) [Field F] {X Y Z : Type*}
    [Finite X] [Finite Y] [Finite Z] {T : X × Y × Z → F} (hT : T ≠ 0) (τ : ℝ) :
    1 ≤ tauValue F T τ := by
  classical
  let _ := Fintype.ofFinite X; let _ := Fintype.ofFinite Y; let _ := Fintype.ofFinite Z
  have hex : ∃ x₀ y₀ z₀, T (x₀, y₀, z₀) ≠ 0 := by
    by_contra hnone; push Not at hnone
    exact hT (funext fun ⟨x, y, z⟩ ↦ hnone x y z)
  rcases hex with ⟨x₀, y₀, z₀, hc⟩
  have hres : TriRestrictsTo F (matMulTensor F 1 1 1) T := by
    rw [triRestrictsTo_iff]
    refine ⟨fun x _ ↦ if x = x₀ then (T (x₀, y₀, z₀))⁻¹ else 0,
      fun y _ ↦ if y = y₀ then 1 else 0,
      fun z _ ↦ if z = z₀ then 1 else 0, fun u v w ↦ ?_⟩
    rw [Finset.sum_eq_single x₀]
    · rw [Finset.sum_eq_single y₀]
      · rw [Finset.sum_eq_single z₀]
        · have hu : u = (0, 0) := Subsingleton.elim _ _
          have hv : v = (0, 0) := Subsingleton.elim _ _
          have hw : w = (0, 0) := Subsingleton.elim _ _
          subst hu hv hw
          simp [matMulTensor_apply, mul_inv_cancel₀ hc]
        · intro z _ hz; simp [hz]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y _ hy; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hx; exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact (one_le_tauValue_matMulTensor_one F τ).trans (tauValue_le_of_triRestrictsTo F hres τ)

/-- The zero coordinate 3-tensor has `τ`-value `0` for every `τ : ℝ`. -/
theorem tauValue_zero (F : Type*) [Field F] {X Y Z : Type*}
    [Finite X] [Finite Y] [Finite Z] (τ : ℝ) :
    tauValue F (0 : X × Y × Z → F) τ = 0 := by
  let _ := Fintype.ofFinite X; let _ := Fintype.ofFinite Y; let _ := Fintype.ofFinite Z
  rw [tauValue_eq_sSup]
  refine le_antisymm (csSup_le (nonempty_tauValueSet F _ τ) fun v hv ↦ ?_)
    (by rw [← tauValue_eq_sSup]; exact tauValue_nonneg F _ τ)
  rw [mem_tauValueSet_iff] at hv
  rcases hv with ⟨n, m, hn, a, b, c, ha, hb, hc, hres, rfl⟩
  by_cases hm : m = 0
  · subst hm
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [Finset.univ_eq_empty, Finset.sum_empty, Real.zero_rpow (by positivity)]
  · exfalso
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    let i0 : Fin m := ⟨0, hm_pos⟩
    rw [triRestrictsTo_iff] at hres
    rcases hres with ⟨A, B, C, heq⟩
    have hev := heq ⟨i0, (⟨0, ha i0⟩, ⟨0, hb i0⟩)⟩ ⟨i0, (⟨0, hb i0⟩, ⟨0, hc i0⟩)⟩
      ⟨i0, (⟨0, hc i0⟩, ⟨0, ha i0⟩)⟩
    have hlhs : (triSigmaDirectSum fun i ↦ matMulTensor F (a i) (b i) (c i))
        (⟨i0, (⟨0, ha i0⟩, ⟨0, hb i0⟩)⟩, ⟨i0, (⟨0, hb i0⟩, ⟨0, hc i0⟩)⟩,
         ⟨i0, (⟨0, hc i0⟩, ⟨0, ha i0⟩)⟩) = 1 := by
      simp [triSigmaDirectSum_same, matMulTensor_apply]
    have hrhs : ∀ x y z, triTensorPow (symTensor (0 : X × Y × Z → F)) n (x, y, z) = 0 := by
      intro x y z; rw [triTensorPow_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩) ?_
      rw [symTensor_apply]; simp
    simp only [hlhs, hrhs, zero_mul, Finset.sum_const_zero] at hev
    exact one_ne_zero hev

/-! ## Section 3: Unrestricted-Density Diagonalization via 3-Copy Lifting -/

/-- Combinatorial diagonalization bound valid for arbitrary upper bounds `B ≥ max |S| n` (without
requiring `(|S| - n) / n ≥ 1`), obtained from `exists_diagonal_subset` via 3-copy lifting. -/
theorem exists_diagonal_subset_unrestricted {n : ℕ} (hn : 0 < n)
    (S : Finset (Fin n × Fin n × Fin n))
    (hdiag : ∀ i : Fin n, (i, i, i) ∈ S)
    (hoff : ∀ i j k : Fin n, (i, j, k) ∈ S →
      (i = j ∧ j = k) ∨ (i ≠ j ∧ j ≠ k ∧ k ≠ i))
    {B : ℝ} (hSB : (S.card : ℝ) ≤ B) (hnB : (n : ℝ) ≤ B) :
    ∃ I : Finset (Fin n),
      (2 / (3 * Real.sqrt 3)) * (n : ℝ) ^ ((3 : ℝ) / 2) / B ^ ((1 : ℝ) / 2) ≤ (I.card : ℝ) ∧
      ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, (i, j, k) ∈ S → i = j ∧ j = k := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hB_pos : 0 < B := lt_of_lt_of_le hn_pos hnB
  have hpow_id : (2 * (n : ℝ)) / (3 * Real.sqrt (3 * (B / (n : ℝ)))) =
      (2 / (3 * Real.sqrt 3)) * (n : ℝ) ^ ((3 : ℝ) / 2) / B ^ ((1 : ℝ) / 2) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_div hB_pos.le,
      Real.sqrt_eq_rpow B, Real.sqrt_eq_rpow (n : ℝ)]
    have hn_rpow : (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) ^ ((3 : ℝ) / 2) := by
      calc (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2)
          = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ ((3 : ℝ) / 2) := by rw [← Real.rpow_add hn_pos]; norm_num
    have hB_ne : B ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hB_pos _).ne'
    have hn_ne : (n : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have h3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hB_ne, hn_ne, h3_ne]
    linarith [hn_rpow]
  by_cases hm : 1 ≤ ((S.card : ℝ) - (n : ℝ)) / (n : ℝ)
  · rcases exists_diagonal_subset hn S hdiag hoff hm with ⟨I, hIcard, hIclean⟩
    refine ⟨I, ?_, hIclean⟩
    rw [← hpow_id]
    refine le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_) hIcard
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_
      (by norm_num))) (by norm_num)
    exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
  · push Not at hm
    let N := 3 * n
    have hN : 3 ≤ N := by dsimp [N]; omega
    let emb (c : Fin 3) (i : Fin n) : Fin N :=
      ⟨c.1 * n + i.1, by have := c.2; have := i.2; dsimp [N]; nlinarith⟩
    have hemb_inj : ∀ c₁ c₂ i₁ i₂, emb c₁ i₁ = emb c₂ i₂ → c₁ = c₂ ∧ i₁ = i₂ := by
      intro c₁ c₂ i₁ i₂ h
      have hv : c₁.1 * n + i₁.1 = c₂.1 * n + i₂.1 := Fin.ext_iff.mp h
      have hi1 := i₁.2; have hi2 := i₂.2
      have hc : c₁.1 = c₂.1 := by nlinarith
      exact ⟨Fin.ext hc, Fin.ext (by nlinarith)⟩
    let S_off : Finset (Fin n × Fin n × Fin n) :=
      S.filter fun t ↦ t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1
    have hSoff_lt : S_off.card < n := by
      let Diag0 : Finset (Fin n × Fin n × Fin n) :=
        (Finset.univ : Finset (Fin n)).image fun i ↦ (i, i, i)
      have hdiag_sub : Diag0 ⊆ S \ S_off := by
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨i, _, rfl⟩
        exact Finset.mem_sdiff.mpr ⟨hdiag i, by simp [S_off]⟩
      have hdiag_card : Diag0.card = n := by
        dsimp [Diag0]
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_fin]
      have hle : n + S_off.card ≤ S.card := by
        have h1 : Diag0.card ≤ (S \ S_off).card := Finset.card_le_card hdiag_sub
        have h2 : (S \ S_off).card + S_off.card = S.card :=
          Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ S)
        omega
      have hlt_real : (S.card : ℝ) < 2 * (n : ℝ) := by
        have := (div_lt_one hn_pos).mp hm; linarith
      have hlt_nat : S.card < 2 * n := by exact_mod_cast hlt_real
      omega
    let D_all : Finset (Fin N × Fin N × Fin N) :=
      Finset.univ.filter fun t ↦ t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1
    have hD_card : N ≤ D_all.card := by
      have hsub : (Finset.univ : Finset (Fin N)).image
          (fun a : Fin N ↦
            (a, ⟨(a.1 + 1) % N, Nat.mod_lt _ (by omega)⟩,
             ⟨(a.1 + 2) % N, Nat.mod_lt _ (by omega)⟩)) ⊆ D_all := by
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨a, _, rfl⟩
        simp only [D_all, Finset.mem_filter, Finset.mem_univ, true_and]
        have ha := a.2; dsimp [N] at ha ⊢
        have hmod1 : (a.1 + 1) % (3 * n) =
            if a.1 + 1 < 3 * n then a.1 + 1 else a.1 + 1 - 3 * n := by
          split_ifs with h1
          · exact Nat.mod_eq_of_lt h1
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hmod2 : (a.1 + 2) % (3 * n) =
            if a.1 + 2 < 3 * n then a.1 + 2 else a.1 + 2 - 3 * n := by
          split_ifs with h2
          · exact Nat.mod_eq_of_lt h2
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> simp only [Fin.ext_iff, hmod1, hmod2] at heq <;>
          split_ifs at heq <;> omega
      have hinj : Function.Injective (fun a : Fin N ↦
          (a, (⟨(a.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N),
           (⟨(a.1 + 2) % N, Nat.mod_lt _ (by omega)⟩ : Fin N))) :=
        fun _ _ h ↦ (Prod.mk.inj h).1
      simpa [Finset.card_image_of_injective _ hinj] using Finset.card_le_card hsub
    let liftOff : Finset (Fin N × Fin N × Fin N) :=
      (Finset.univ : Finset (Fin 3)).biUnion fun c ↦
        S_off.image fun t ↦ (emb c t.1, emb c t.2.1, emb c t.2.2)
    have hlift_sub : liftOff ⊆ D_all := by
      intro t ht
      rcases Finset.mem_biUnion.mp ht with ⟨c, _, ht'⟩
      rcases Finset.mem_image.mp ht' with ⟨s, hs, rfl⟩
      rcases (Finset.mem_filter.mp hs).2 with ⟨h12, h23, h31⟩
      simp only [D_all, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h12 (hemb_inj c c _ _ h).2, fun h ↦ h23 (hemb_inj c c _ _ h).2,
        fun h ↦ h31 (hemb_inj c c _ _ h).2⟩
    have hlift_card : liftOff.card ≤ 3 * S_off.card :=
      (Finset.card_biUnion_le).trans
        ((Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le).trans_eq (by simp))
    have hpad_le : N - liftOff.card ≤ (D_all \ liftOff).card := by
      rw [Finset.card_sdiff_of_subset hlift_sub]; dsimp [N] at hD_card ⊢; omega
    obtain ⟨Pad, hPad_sub, hPad_card⟩ := Finset.exists_subset_card_eq hpad_le
    let DiagN : Finset (Fin N × Fin N × Fin N) := Finset.univ.image fun a : Fin N ↦ (a, a, a)
    let S' : Finset (Fin N × Fin N × Fin N) := DiagN ∪ (liftOff ∪ Pad)
    have hOff'_sub : liftOff ∪ Pad ⊆ D_all :=
      Finset.union_subset hlift_sub (hPad_sub.trans Finset.sdiff_subset)
    have hDisj_diag : Disjoint DiagN (liftOff ∪ Pad) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      rcases Finset.mem_image.mp ht1 with ⟨a, _, rfl⟩
      exact (Finset.mem_filter.mp (hOff'_sub ht2)).2.1 rfl
    have hS'_card : S'.card = 2 * N := by
      have h1 : DiagN.card = N := by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_fin]
      have h2 : (liftOff ∪ Pad).card = N := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hPad_sub), hPad_card]
        have : liftOff.card ≤ N := by dsimp [N]; omega
        omega
      rw [Finset.card_union_of_disjoint hDisj_diag, h1, h2]; ring
    have hS'_diag : ∀ a : Fin N, (a, a, a) ∈ S' := fun a ↦
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)
    have hS'_off : ∀ a b c : Fin N, (a, b, c) ∈ S' →
        (a = b ∧ b = c) ∨ (a ≠ b ∧ b ≠ c ∧ c ≠ a) := by
      intro a b c hmem
      rcases Finset.mem_union.mp hmem with hd | ho
      · rcases Finset.mem_image.mp hd with ⟨x, _, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, heq'⟩
        rcases Prod.mk.inj heq' with ⟨rfl, rfl⟩
        exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Finset.mem_filter.mp (hOff'_sub ho)).2
    have hm' : 1 ≤ ((S'.card : ℝ) - (N : ℝ)) / (N : ℝ) := by
      rw [hS'_card]; push_cast
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      rw [show 2 * (N : ℝ) - (N : ℝ) = (N : ℝ) by ring, div_self hN_pos.ne']
    obtain ⟨I', hI'_card, hI'_clean⟩ := exists_diagonal_subset (by omega) S' hS'_diag hS'_off hm'
    have hI'_val : (2 * (n : ℝ)) / Real.sqrt 3 ≤ (I'.card : ℝ) := by
      rw [hS'_card] at hI'_card
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      have h1 : (((2 * N : ℕ) : ℝ) - (N : ℝ)) / (N : ℝ) = 1 := by
        push_cast; rw [show 2 * (N : ℝ) - (N : ℝ) = (N : ℝ) by ring, div_self hN_pos.ne']
      rw [h1, mul_one] at hI'_card
      have h2 : (2 * (N : ℝ)) / (3 * Real.sqrt 3) = (2 * (n : ℝ)) / Real.sqrt 3 := by
        dsimp [N]; push_cast; ring
      rwa [h2] at hI'_card
    let fib (c : Fin 3) : Finset (Fin n) := Finset.univ.filter fun i ↦ emb c i ∈ I'
    have hsum_eq : ∑ c : Fin 3, (fib c).card = I'.card := by
      have hbi : ((Finset.univ : Finset (Fin 3)).biUnion fun c ↦ (fib c).image (emb c)) = I' := by
        ext x; constructor
        · intro hx
          rcases Finset.mem_biUnion.mp hx with ⟨c, _, hx'⟩
          rcases Finset.mem_image.mp hx' with ⟨i, hi, rfl⟩
          exact (Finset.mem_filter.mp hi).2
        · intro hx
          let c : Fin 3 :=
            ⟨x.1 / n, Nat.div_lt_of_lt_mul (by have := x.2; dsimp [N] at this; omega)⟩
          let i : Fin n := ⟨x.1 % n, Nat.mod_lt _ hn⟩
          have hxi : emb c i = x := Fin.ext (by dsimp [emb, c, i]; rw [mul_comm, Nat.div_add_mod])
          refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, Finset.mem_image.mpr ⟨i, ?_, hxi⟩⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi.symm ▸ hx⟩
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3))
          (fun c ↦ (fib c).image (emb c)) := by
        intro c₁ _ c₂ _ hne
        refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
        rcases Finset.mem_image.mp hx₁ with ⟨i₁, _, rfl⟩
        rcases Finset.mem_image.mp hx₂ with ⟨i₂, _, heq⟩
        exact hne (hemb_inj c₁ c₂ i₁ i₂ heq.symm).1
      rw [← hbi, Finset.card_biUnion hdisj]
      exact Finset.sum_congr rfl fun c _ ↦
        (Finset.card_image_of_injective _ fun _ _ h ↦ (hemb_inj c c _ _ h).2).symm
    have hex_c : ∃ c : Fin 3, (2 * (n : ℝ)) / (3 * Real.sqrt 3) ≤ ((fib c).card : ℝ) := by
      by_contra hnone; push Not at hnone
      have hlt : ∑ c : Fin 3, ((fib c).card : ℝ) <
          ∑ _c : Fin 3, (2 * (n : ℝ)) / (3 * Real.sqrt 3) :=
        Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_univ 0⟩ fun c _ ↦ hnone c
      have hsumR : ∑ c : Fin 3, ((fib c).card : ℝ) = (I'.card : ℝ) := by exact_mod_cast hsum_eq
      simp only [hsumR, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
      have h3 : ((3 : ℕ) : ℝ) * ((2 * (n : ℝ)) / (3 * Real.sqrt 3)) =
          (2 * (n : ℝ)) / Real.sqrt 3 := by push_cast; ring
      rw [h3] at hlt
      linarith
    rcases hex_c with ⟨c₀, hc₀_card⟩
    refine ⟨fib c₀, ?_, fun i hi j hj k hk hijk ↦ ?_⟩
    · rw [← hpow_id]
      refine le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_) hc₀_card
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 3)
      exact Real.sqrt_le_sqrt (by
        have h1 : 1 ≤ B / (n : ℝ) := (one_le_div hn_pos).mpr hnB
        linarith)
    · rcases hoff i j k hijk with hEq | hdist
      · exact hEq
      · exfalso
        have hmem_off : (i, j, k) ∈ S_off := Finset.mem_filter.mpr ⟨hijk, hdist⟩
        have hmem_S' : (emb c₀ i, emb c₀ j, emb c₀ k) ∈ S' :=
          Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨c₀, Finset.mem_univ c₀,
              Finset.mem_image.mpr ⟨(i, j, k), hmem_off, rfl⟩⟩))
        have hEq' := hI'_clean _ (Finset.mem_filter.mp hi).2 _ (Finset.mem_filter.mp hj).2
          _ (Finset.mem_filter.mp hk).2 hmem_S'
        exact hdist.1 (hemb_inj c₀ c₀ i j hEq'.1).2

/-! ## Section 4: Sequence-Indexed Subtensor Kronecker Products and Block Partitioning -/

/-- `k`-fold heterogeneous Kronecker product of subtensors `T_{s(l)}` along `s : Fin k → Triple`. -/
@[expose]
def seqSubtensorKron {F : Type*} [Field F] (P : PPartitionedTensor F) :
    ∀ {k : ℕ} (s : Fin k → Fin P.kX × Fin P.kY × Fin P.kZ),
      (∀ l : Fin k, {x : P.X // P.partX x = (s l).1}) ×
      (∀ l : Fin k, {y : P.Y // P.partY y = (s l).2.1}) ×
      (∀ l : Fin k, {z : P.Z // P.partZ z = (s l).2.2}) → F
  | k, s, (u, v, w) => ∏ l : Fin k, P.subtensor (s l).1 (s l).2.1 (s l).2.2 (u l, v l, w l)

private def finConsEquiv {k : ℕ} (W : Fin (k + 1) → Type*) :
    W 0 × (∀ l : Fin k, W l.succ) ≃ ∀ l : Fin (k + 1), W l where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun l ↦ f l.succ)
  left_inv := fun ⟨_, _⟩ ↦ by simp
  right_inv f := funext (Fin.cases (by simp) (fun _ ↦ by simp))

/-- Supermultiplicativity of `tauValue` along `seqSubtensorKron`. -/
theorem prod_tauValue_le_seqSubtensorKron {F : Type*} [Field F] (P : PPartitionedTensor F)
    [Finite P.X] [Finite P.Y] [Finite P.Z] (τ : ℝ) :
    ∀ {k : ℕ} (s : Fin k → Fin P.kX × Fin P.kY × Fin P.kZ),
      ∏ l : Fin k, tauValue F (P.subtensor (s l).1 (s l).2.1 (s l).2.2) τ ≤
        tauValue F (seqSubtensorKron P s) τ
  | 0, s => by
    have hiso : TriIso (matMulTensor F 1 1 1) (seqSubtensorKron P s) := by
      rw [triIso_iff]
      refine ⟨⟨fun _ l ↦ l.elim0, fun _ ↦ (0, 0),
          fun _ ↦ Subsingleton.elim _ _, fun f ↦ funext fun l ↦ l.elim0⟩,
        ⟨fun _ l ↦ l.elim0, fun _ ↦ (0, 0),
          fun _ ↦ Subsingleton.elim _ _, fun f ↦ funext fun l ↦ l.elim0⟩,
        ⟨fun _ l ↦ l.elim0, fun _ ↦ (0, 0),
          fun _ ↦ Subsingleton.elim _ _, fun f ↦ funext fun l ↦ l.elim0⟩,
        fun ⟨i, j⟩ ⟨j', k⟩ ⟨k', i'⟩ ↦ by
          fin_cases i; fin_cases j; fin_cases j'; fin_cases k; fin_cases k'; fin_cases i'
          simp [seqSubtensorKron]⟩
    simpa [← TriIso.tauValue_eq hiso τ] using one_le_tauValue_matMulTensor_one F τ
  | k + 1, s => by
    have hiso : TriIso
        (triKron (P.subtensor (s 0).1 (s 0).2.1 (s 0).2.2)
          (seqSubtensorKron P (fun l : Fin k ↦ s l.succ)))
        (seqSubtensorKron P s) := by
      rw [triIso_iff]
      refine ⟨finConsEquiv (fun l ↦ {x : P.X // P.partX x = (s l).1}),
        finConsEquiv (fun l ↦ {y : P.Y // P.partY y = (s l).2.1}),
        finConsEquiv (fun l ↦ {z : P.Z // P.partZ z = (s l).2.2}),
        fun ⟨u0, u'⟩ ⟨v0, v'⟩ ⟨w0, w'⟩ ↦ ?_⟩
      simp [finConsEquiv, seqSubtensorKron, triKron_apply, Fin.prod_univ_succ]
    rw [Fin.prod_univ_succ, ← TriIso.tauValue_eq hiso τ]
    exact (mul_le_mul_of_nonneg_left (prod_tauValue_le_seqSubtensorKron P τ (fun l ↦ s l.succ))
      (tauValue_nonneg F _ τ)).trans (tauValue_triKron_ge F _ _ τ)

/-- Rewriting a product along `s : Fin n → ι` in terms of its histogram `m : ι → ℕ`. -/
theorem prod_seq_eq_prod_pow_of_hist {ι : Type*} [DecidableEq ι] (S : Finset ι)
    {n : ℕ} (m : ι → ℕ) (V : ι → ℝ) (s : Fin n → ι)
    (hs_mem : ∀ l : Fin n, s l ∈ S)
    (hs_hist : ∀ t ∈ S, (Finset.univ.filter fun l : Fin n ↦ s l = t).card = m t) :
    ∏ l : Fin n, V (s l) = ∏ t ∈ S, V t ^ m t := by
  have huniv : (Finset.univ : Finset (Fin n)) =
      S.biUnion fun t ↦ Finset.univ.filter fun l : Fin n ↦ s l = t := by
    ext l; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
    exact ⟨s l, hs_mem l, rfl⟩
  have hdisj : Set.PairwiseDisjoint (S : Set ι)
      (fun t ↦ Finset.univ.filter fun l : Fin n ↦ s l = t) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  conv_lhs => rw [huniv]
  rw [Finset.prod_biUnion hdisj]
  refine Finset.prod_congr rfl fun t ht ↦ ?_
  have hconst : ∏ l ∈ Finset.univ.filter (fun l : Fin n ↦ s l = t), V (s l) =
      ∏ _l ∈ Finset.univ.filter (fun l : Fin n ↦ s l = t), V t :=
    Finset.prod_congr rfl fun l hl ↦ by rw [(Finset.mem_filter.mp hl).2]
  rw [hconst, Finset.prod_const, hs_hist t ht]

/-- First-mode block index type for `(symTensor P.T)^⊗n`. -/
abbrev BlockX {F : Type*} [Field F] (P : PPartitionedTensor F) (n : ℕ) :=
  Fin n → Fin P.kX × Fin P.kY × Fin P.kZ

/-- Second-mode block index type for `(symTensor P.T)^⊗n`. -/
abbrev BlockY {F : Type*} [Field F] (P : PPartitionedTensor F) (n : ℕ) :=
  Fin n → Fin P.kY × Fin P.kZ × Fin P.kX

/-- Third-mode block index type for `(symTensor P.T)^⊗n`. -/
abbrev BlockZ {F : Type*} [Field F] (P : PPartitionedTensor F) (n : ℕ) :=
  Fin n → Fin P.kZ × Fin P.kX × Fin P.kY

/-- First-mode variable-to-block map on `(symTensor P.T)^⊗n`. -/
abbrev bMapX {F : Type*} [Field F] (P : PPartitionedTensor F) {n : ℕ}
    (x : Fin n → P.X × P.Y × P.Z) : BlockX P n :=
  fun l ↦ (P.partX (x l).1, P.partY (x l).2.1, P.partZ (x l).2.2)

/-- Second-mode variable-to-block map on `(symTensor P.T)^⊗n`. -/
abbrev bMapY {F : Type*} [Field F] (P : PPartitionedTensor F) {n : ℕ}
    (y : Fin n → P.Y × P.Z × P.X) : BlockY P n :=
  fun l ↦ (P.partY (y l).1, P.partZ (y l).2.1, P.partX (y l).2.2)

/-- Third-mode variable-to-block map on `(symTensor P.T)^⊗n`. -/
abbrev bMapZ {F : Type*} [Field F] (P : PPartitionedTensor F) {n : ℕ}
    (z : Fin n → P.Z × P.X × P.Y) : BlockZ P n :=
  fun l ↦ (P.partZ (z l).1, P.partX (z l).2.1, P.partY (z l).2.2)

/-- Definitional bijection between block triples `(BX, BY, BZ)` and joint subtensor sequences
`(s₁, s₂, s₃)`. -/
abbrev blockToSeqs {kX kY kZ n : ℕ} :
    (Fin n → Fin kX × Fin kY × Fin kZ) ×
    (Fin n → Fin kY × Fin kZ × Fin kX) ×
    (Fin n → Fin kZ × Fin kX × Fin kY) ≃
    (Fin n → Fin kX × Fin kY × Fin kZ) ×
    (Fin n → Fin kX × Fin kY × Fin kZ) ×
    (Fin n → Fin kX × Fin kY × Fin kZ) where
  toFun B :=
    (fun l ↦ ((B.1 l).1, (B.2.1 l).1, (B.2.2 l).1),
     fun l ↦ ((B.2.2 l).2.1, (B.1 l).2.1, (B.2.1 l).2.1),
     fun l ↦ ((B.2.1 l).2.2, (B.2.2 l).2.2, (B.1 l).2.2))
  invFun S :=
    (fun l ↦ ((S.1 l).1, (S.2.1 l).2.1, (S.2.2 l).2.2),
     fun l ↦ ((S.1 l).2.1, (S.2.1 l).2.2, (S.2.2 l).1),
     fun l ↦ ((S.1 l).2.2, (S.2.1 l).1, (S.2.2 l).2.1))
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem blockToSeqs_fst_apply {kX kY kZ n : ℕ}
    (B : (Fin n → Fin kX × Fin kY × Fin kZ) ×
      (Fin n → Fin kY × Fin kZ × Fin kX) ×
      (Fin n → Fin kZ × Fin kX × Fin kY)) (l : Fin n) :
    (blockToSeqs B).1 l = ((B.1 l).1, (B.2.1 l).1, (B.2.2 l).1) := rfl

@[simp]
theorem blockToSeqs_snd_fst_apply {kX kY kZ n : ℕ}
    (B : (Fin n → Fin kX × Fin kY × Fin kZ) ×
      (Fin n → Fin kY × Fin kZ × Fin kX) ×
      (Fin n → Fin kZ × Fin kX × Fin kY)) (l : Fin n) :
    (blockToSeqs B).2.1 l = ((B.2.2 l).2.1, (B.1 l).2.1, (B.2.1 l).2.1) := rfl

@[simp]
theorem blockToSeqs_snd_snd_apply {kX kY kZ n : ℕ}
    (B : (Fin n → Fin kX × Fin kY × Fin kZ) ×
      (Fin n → Fin kY × Fin kZ × Fin kX) ×
      (Fin n → Fin kZ × Fin kX × Fin kY)) (l : Fin n) :
    (blockToSeqs B).2.2 l = ((B.2.1 l).2.2, (B.2.2 l).2.2, (B.1 l).2.2) := rfl

/-- Decomposition of a block subtensor of `(symTensor P.T)^⊗n` into `seqSubtensorKron` factors. -/
theorem triIso_block_subtensor {F : Type*} [Field F] (P : PPartitionedTensor F) {n : ℕ}
    (BX : BlockX P n) (BY : BlockY P n) (BZ : BlockZ P n) :
    let S := blockToSeqs (BX, BY, BZ)
    TriIso
      (triRestrictSub (triTensorPow (symTensor P.T) n)
        {x | bMapX P x = BX} {y | bMapY P y = BY} {z | bMapZ P z = BZ})
      (triKron (seqSubtensorKron P S.1)
        (triKron (triRotate (seqSubtensorKron P S.2.1))
          (triRotate (triRotate (seqSubtensorKron P S.2.2))))) := by
  intro S
  let eX : {x : Fin n → P.X × P.Y × P.Z // bMapX P x = BX} ≃
      (∀ l, {x : P.X // P.partX x = (S.1 l).1}) ×
      ((∀ l, {y : P.Y // P.partY y = (S.2.1 l).2.1}) ×
       (∀ l, {z : P.Z // P.partZ z = (S.2.2 l).2.2})) :=
    { toFun := fun ⟨x, hx⟩ ↦
        (fun l ↦ ⟨(x l).1, congrArg Prod.fst (congrFun hx l)⟩,
         fun l ↦ ⟨(x l).2.1, congrArg (fun p ↦ p.2.1) (congrFun hx l)⟩,
         fun l ↦ ⟨(x l).2.2, congrArg (fun p ↦ p.2.2) (congrFun hx l)⟩)
      invFun := fun ⟨u, v, w⟩ ↦
        ⟨fun l ↦ ((u l).1, (v l).1, (w l).1),
         funext fun l ↦ Prod.ext (u l).2 (Prod.ext (v l).2 (w l).2)⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  let eY : {y : Fin n → P.Y × P.Z × P.X // bMapY P y = BY} ≃
      (∀ l, {y : P.Y // P.partY y = (S.1 l).2.1}) ×
      ((∀ l, {z : P.Z // P.partZ z = (S.2.1 l).2.2}) ×
       (∀ l, {x : P.X // P.partX x = (S.2.2 l).1})) :=
    { toFun := fun ⟨y, hy⟩ ↦
        (fun l ↦ ⟨(y l).1, congrArg Prod.fst (congrFun hy l)⟩,
         fun l ↦ ⟨(y l).2.1, congrArg (fun p ↦ p.2.1) (congrFun hy l)⟩,
         fun l ↦ ⟨(y l).2.2, congrArg (fun p ↦ p.2.2) (congrFun hy l)⟩)
      invFun := fun ⟨u, v, w⟩ ↦
        ⟨fun l ↦ ((u l).1, (v l).1, (w l).1),
         funext fun l ↦ Prod.ext (u l).2 (Prod.ext (v l).2 (w l).2)⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  let eZ : {z : Fin n → P.Z × P.X × P.Y // bMapZ P z = BZ} ≃
      (∀ l, {z : P.Z // P.partZ z = (S.1 l).2.2}) ×
      ((∀ l, {x : P.X // P.partX x = (S.2.1 l).1}) ×
       (∀ l, {y : P.Y // P.partY y = (S.2.2 l).2.1})) :=
    { toFun := fun ⟨z, hz⟩ ↦
        (fun l ↦ ⟨(z l).1, congrArg Prod.fst (congrFun hz l)⟩,
         fun l ↦ ⟨(z l).2.1, congrArg (fun p ↦ p.2.1) (congrFun hz l)⟩,
         fun l ↦ ⟨(z l).2.2, congrArg (fun p ↦ p.2.2) (congrFun hz l)⟩)
      invFun := fun ⟨u, v, w⟩ ↦
        ⟨fun l ↦ ((u l).1, (v l).1, (w l).1),
         funext fun l ↦ Prod.ext (u l).2 (Prod.ext (v l).2 (w l).2)⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [triIso_iff]
  refine ⟨eX, eY, eZ, fun ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ ↦ ?_⟩
  rw [triRestrictSub_apply, triTensorPow_apply]
  dsimp only [eX, eY, eZ]
  rw [triKron_apply, triKron_apply, triRotate_apply, triRotate_apply, triRotate_apply]
  dsimp only [seqSubtensorKron]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [symTensor_apply, P.subtensor_apply, P.subtensor_apply, P.subtensor_apply]
  simp only [Equiv.coe_fn_mk]

/-- Nonvanishing of a block zeroing-out forces all three component sequences into `P.support`. -/
theorem seqs_mem_support_of_block_ne_zero {F : Type*} [Field F] (P : PPartitionedTensor F)
    {n : ℕ} {BX : BlockX P n} {BY : BlockY P n} {BZ : BlockZ P n}
    (hne : triZeroOut (triTensorPow (symTensor P.T) n)
      {x | bMapX P x = BX} {y | bMapY P y = BY} {z | bMapZ P z = BZ} ≠ 0) :
    ∀ l : Fin n,
      (blockToSeqs (BX, BY, BZ)).1 l ∈ P.support ∧
      (blockToSeqs (BX, BY, BZ)).2.1 l ∈ P.support ∧
      (blockToSeqs (BX, BY, BZ)).2.2 l ∈ P.support := by
  have hex : ∃ x y z, bMapX P x = BX ∧ bMapY P y = BY ∧ bMapZ P z = BZ ∧
      triTensorPow (symTensor P.T) n (x, y, z) ≠ 0 := by
    by_contra hnone; push Not at hnone
    apply hne; funext ⟨x, y, z⟩
    by_cases hm : x ∈ {x | bMapX P x = BX} ∧ y ∈ {y | bMapY P y = BY} ∧ z ∈ {z | bMapZ P z = BZ}
    · rw [triZeroOut_apply_of_mem _ hm.1 hm.2.1 hm.2.2]
      exact hnone x y z hm.1 hm.2.1 hm.2.2
    · exact triZeroOut_apply_of_not_mem _ hm
  rcases hex with ⟨x, y, z, hx, hy, hz, hprod⟩
  intro l
  have hl : symTensor P.T (x l, y l, z l) ≠ 0 := fun h0 ↦
    hprod (by rw [triTensorPow_apply]; exact Finset.prod_eq_zero (Finset.mem_univ l) h0)
  rw [symTensor_apply] at hl
  have h1 : P.T ((x l).1, (y l).1, (z l).1) ≠ 0 := fun h0 ↦ hl (by simp [h0])
  have h2 : P.T ((z l).2.1, (x l).2.1, (y l).2.1) ≠ 0 := fun h0 ↦ hl (by simp [h0])
  have h3 : P.T ((y l).2.2, (z l).2.2, (x l).2.2) ≠ 0 := fun h0 ↦ hl (by simp [h0])
  have hx_l := congrFun hx l; have hy_l := congrFun hy l; have hz_l := congrFun hz l
  dsimp [bMapX, bMapY, bMapZ] at hx_l hy_l hz_l
  refine ⟨(P.mem_support_iff _).mpr ((P.subtensor_ne_zero_iff _ _ _).mpr
      ⟨(x l).1, (y l).1, (z l).1, (Prod.mk.inj hx_l).1, (Prod.mk.inj hy_l).1,
       (Prod.mk.inj hz_l).1, h1⟩),
    (P.mem_support_iff _).mpr ((P.subtensor_ne_zero_iff _ _ _).mpr
      ⟨(z l).2.1, (x l).2.1, (y l).2.1, (Prod.mk.inj (Prod.mk.inj hz_l).2).1,
       (Prod.mk.inj (Prod.mk.inj hx_l).2).1, (Prod.mk.inj (Prod.mk.inj hy_l).2).1, h2⟩),
    (P.mem_support_iff _).mpr ((P.subtensor_ne_zero_iff _ _ _).mpr
      ⟨(y l).2.2, (z l).2.2, (x l).2.2, (Prod.mk.inj (Prod.mk.inj hy_l).2).2,
       (Prod.mk.inj (Prod.mk.inj hz_l).2).2, (Prod.mk.inj (Prod.mk.inj hx_l).2).2, h3⟩)⟩

/-- Free property of `P`-partitioned block triples: any two support-valid block triples agreeing
on two of the three modes are equal. -/
theorem free_property_of_seqs_mem_support {F : Type*} [Field F] (P : PPartitionedTensor F)
    {n : ℕ} {B B' : BlockX P n × BlockY P n × BlockZ P n}
    (hB : ∀ l : Fin n,
      (blockToSeqs B).1 l ∈ P.support ∧
      (blockToSeqs B).2.1 l ∈ P.support ∧
      (blockToSeqs B).2.2 l ∈ P.support)
    (hB' : ∀ l : Fin n,
      (blockToSeqs B').1 l ∈ P.support ∧
      (blockToSeqs B').2.1 l ∈ P.support ∧
      (blockToSeqs B').2.2 l ∈ P.support)
    (hagree : (B.1 = B'.1 ∧ B.2.1 = B'.2.1) ∨
              (B.2.1 = B'.2.1 ∧ B.2.2 = B'.2.2) ∨
              (B.1 = B'.1 ∧ B.2.2 = B'.2.2)) : B = B' := by
  rcases B with ⟨BX, BY, BZ⟩; rcases B' with ⟨BX', BY', BZ'⟩
  dsimp only at hagree
  rcases hagree with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine Prod.ext rfl (Prod.ext rfl (funext fun l ↦ ?_))
    dsimp only
    have h1 := P.sum_indices_eq_P (hB l).1; have h1' := P.sum_indices_eq_P (hB' l).1
    have h2 := P.sum_indices_eq_P (hB l).2.1; have h2' := P.sum_indices_eq_P (hB' l).2.1
    have h3 := P.sum_indices_eq_P (hB l).2.2; have h3' := P.sum_indices_eq_P (hB' l).2.2
    simp only [blockToSeqs_fst_apply, blockToSeqs_snd_fst_apply,
      blockToSeqs_snd_snd_apply] at h1 h1' h2 h2' h3 h3'
    exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · refine Prod.ext (funext fun l ↦ ?_) (Prod.ext rfl rfl)
    dsimp only
    have h1 := P.sum_indices_eq_P (hB l).1; have h1' := P.sum_indices_eq_P (hB' l).1
    have h2 := P.sum_indices_eq_P (hB l).2.1; have h2' := P.sum_indices_eq_P (hB' l).2.1
    have h3 := P.sum_indices_eq_P (hB l).2.2; have h3' := P.sum_indices_eq_P (hB' l).2.2
    simp only [blockToSeqs_fst_apply, blockToSeqs_snd_fst_apply,
      blockToSeqs_snd_snd_apply] at h1 h1' h2 h2' h3 h3'
    exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · refine Prod.ext rfl (Prod.ext (funext fun l ↦ ?_) rfl)
    dsimp only
    have h1 := P.sum_indices_eq_P (hB l).1; have h1' := P.sum_indices_eq_P (hB' l).1
    have h2 := P.sum_indices_eq_P (hB l).2.1; have h2' := P.sum_indices_eq_P (hB' l).2.1
    have h3 := P.sum_indices_eq_P (hB l).2.2; have h3' := P.sum_indices_eq_P (hB' l).2.2
    simp only [blockToSeqs_fst_apply, blockToSeqs_snd_fst_apply,
      blockToSeqs_snd_snd_apply] at h1 h1' h2 h2' h3 h3'
    exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

/-- Two sequences with identical histograms differ by a coordinate permutation. -/
theorem perm_of_same_hist {ι : Type*} [Finite ι] [DecidableEq ι] {n : ℕ}
    {f g : Fin n → ι}
    (h : ∀ i : ι, (Finset.univ.filter fun l : Fin n ↦ f l = i).card =
                  (Finset.univ.filter fun l : Fin n ↦ g l = i).card) :
    ∃ σ : Equiv.Perm (Fin n), ∀ l : Fin n, g (σ l) = f l := by
  let _ := Fintype.ofFinite ι
  have hfib : ∀ i : ι, {l : Fin n // f l = i} ≃ {l : Fin n // g l = i} := fun i ↦
    Fintype.equivOfCardEq (by simp only [Fintype.card_subtype, h i])
  exact ⟨Equiv.ofFiberEquiv hfib, Equiv.ofFiberEquiv_map hfib⟩

/-- Equal-histogram sequences in `Fin n → Fin k` have identical 1-indexed coordinate sums. -/
theorem sum_eq_of_same_hist_fin {k n : ℕ} {f g : Fin n → Fin k}
    (h : ∀ i : Fin k, (Finset.univ.filter fun l : Fin n ↦ f l = i).card =
                      (Finset.univ.filter fun l : Fin n ↦ g l = i).card) :
    ∑ l : Fin n, ((f l).1 + 1) = ∑ l : Fin n, ((g l).1 + 1) := by
  obtain ⟨σ, hσ⟩ := perm_of_same_hist h
  rw [← Equiv.sum_comp σ (fun l : Fin n ↦ (g l).1 + 1)]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [hσ l]

/-- Uniform fiber cardinality of joint-histogram sequences over marginal-histogram sequences. -/
theorem fiber_card_const_of_proj {T B : Type*} [Fintype T] [DecidableEq T]
    [Fintype B] [DecidableEq B] {n : ℕ} (S : Finset T) (m : T → ℕ)
    (π : T → B) (c : B → ℕ)
    (hc : ∀ b : B, c b = ∑ t ∈ S.filter (fun t ↦ π t = b), m t) :
    let SeqM : Finset (Fin n → T) :=
      Finset.univ.filter fun s ↦ (∀ l, s l ∈ S) ∧
        ∀ t ∈ S, (Finset.univ.filter fun l ↦ s l = t).card = m t
    let HistB : Finset (Fin n → B) :=
      Finset.univ.filter fun u ↦ ∀ b : B, (Finset.univ.filter fun l ↦ u l = b).card = c b
    (∀ s ∈ SeqM, (fun l ↦ π (s l)) ∈ HistB) ∧
    ∃ deg : ℕ, SeqM.card = HistB.card * deg ∧
      ∀ u ∈ HistB, (SeqM.filter fun s ↦ (fun l ↦ π (s l)) = u).card = deg := by
  intro SeqM HistB
  have hmaps : ∀ s ∈ SeqM, (fun l ↦ π (s l)) ∈ HistB := by
    intro s hs
    rcases (Finset.mem_filter.mp hs).2 with ⟨hmem, hhist⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun b ↦ ?_⟩
    have hsplit : (Finset.univ.filter fun l : Fin n ↦ π (s l) = b) =
        (S.filter fun t ↦ π t = b).biUnion fun t ↦ Finset.univ.filter fun l : Fin n ↦ s l = t := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun h ↦ ⟨s l, ⟨hmem l, h⟩, rfl⟩, fun ⟨t, ht, hst⟩ ↦ hst ▸ ht.2⟩
    have hdisj : Set.PairwiseDisjoint (↑(S.filter fun t ↦ π t = b) : Set T)
        (fun t ↦ Finset.univ.filter fun l : Fin n ↦ s l = t) :=
      fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hsplit, Finset.card_biUnion hdisj, hc b]
    exact Finset.sum_congr rfl fun t ht ↦ hhist t (Finset.mem_filter.mp ht).1
  refine ⟨hmaps, ?_⟩
  by_cases hne : HistB.Nonempty
  · rcases hne with ⟨u₀, hu₀⟩
    let deg := (SeqM.filter fun s ↦ (fun l ↦ π (s l)) = u₀).card
    have hconst : ∀ u ∈ HistB, (SeqM.filter fun s ↦ (fun l ↦ π (s l)) = u).card = deg := by
      intro u hu
      have hsame : ∀ b : B, (Finset.univ.filter fun l ↦ u₀ l = b).card =
          (Finset.univ.filter fun l ↦ u l = b).card := fun b ↦
        ((Finset.mem_filter.mp hu₀).2 b).trans ((Finset.mem_filter.mp hu).2 b).symm
      obtain ⟨σ, hσ⟩ := perm_of_same_hist hsame
      refine Finset.card_bij (fun s _ ↦ fun l ↦ s (σ l)) ?_ ?_ ?_
      · intro s hs
        rcases Finset.mem_filter.mp hs with ⟨hsM, hsu⟩
        rcases (Finset.mem_filter.mp hsM).2 with ⟨hmem, hhist⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨fun l ↦ hmem _, fun t ht ↦ ?_⟩⟩, funext fun l ↦ ?_⟩
        · rw [← hhist t ht]
          exact Finset.card_bij (fun l _ ↦ σ l)
            (fun l hl ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2⟩)
            (fun _ _ _ _ h ↦ σ.injective h)
            (fun l hl ↦ ⟨σ.symm l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa using (Finset.mem_filter.mp hl).2⟩, by simp⟩)
        · have hl := congrFun hsu (σ l)
          dsimp at hl ⊢; rw [hl, hσ l]
      · intro s₁ _ s₂ _ heq
        ext l; have := congrFun heq (σ.symm l); simpa using this
      · intro s₀ hs₀
        rcases Finset.mem_filter.mp hs₀ with ⟨hs₀M, hs₀u⟩
        rcases (Finset.mem_filter.mp hs₀M).2 with ⟨hmem, hhist⟩
        refine ⟨fun l ↦ s₀ (σ.symm l), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ⟨fun l ↦ hmem _, fun t ht ↦ ?_⟩⟩, funext fun l ↦ ?_⟩,
          funext fun l ↦ by simp⟩
        · rw [← hhist t ht]
          exact Finset.card_bij (fun l _ ↦ σ.symm l)
            (fun l hl ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2⟩)
            (fun _ _ _ _ h ↦ σ.symm.injective h)
            (fun l hl ↦ ⟨σ l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa using (Finset.mem_filter.mp hl).2⟩, by simp⟩)
        · have hl := congrFun hs₀u (σ.symm l)
          dsimp at hl ⊢; rw [hl, ← hσ (σ.symm l), σ.apply_symm_apply]
    refine ⟨deg, ?_, hconst⟩
    have hpart : SeqM = HistB.biUnion fun u ↦ SeqM.filter fun s ↦ (fun l ↦ π (s l)) = u := by
      ext s; simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hs ↦ ⟨_, hmaps s hs, hs, rfl⟩, fun ⟨_, _, hs, _⟩ ↦ hs⟩
    have hdisj : Set.PairwiseDisjoint (HistB : Set (Fin n → B))
        (fun u ↦ SeqM.filter fun s ↦ (fun l ↦ π (s l)) = u) :=
      fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    conv_lhs => rw [hpart]
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hSeqEmpty : SeqM = ∅ := by
      ext s; simp only [Finset.notMem_empty, iff_false]
      intro hs; have := hmaps s hs; rw [hne] at this; exact Finset.notMem_empty _ this
    exact ⟨0, by simp [hne, hSeqEmpty], fun _ hu ↦ by rw [hne] at hu; exact absurd hu (by simp)⟩

/-! ## Section 5: `ZMod M` Linear Independence, Fiber Counts, and Pair Pruning -/

/-- Coordinate dot product over `ZMod M`. -/
def dotZMod {M : ℕ} {V : Type*} [Fintype V] (w u : V → ZMod M) : ZMod M :=
  ∑ p : V, w p * u p

@[simp]
theorem dotZMod_apply {M : ℕ} {V : Type*} [Fintype V] (w u : V → ZMod M) :
    dotZMod w u = ∑ p : V, w p * u p := by rfl

/-- Linearity of `dotZMod` in the second argument under subtraction. -/
theorem dotZMod_sub {M : ℕ} {V : Type*} [Fintype V] (w u₁ u₂ : V → ZMod M) :
    dotZMod w (fun p ↦ u₁ p - u₂ p) = dotZMod w u₁ - dotZMod w u₂ := by
  simp [dotZMod, mul_sub, Finset.sum_sub_distrib]

/-- Exact solution count `M ^ (|V| - 1)` for a single linear equation plus offset `w₀` over
`ZMod M`. -/
theorem card_one_eq_zmod {M : ℕ} [Fact M.Prime] {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V → ZMod M} {p₀ : V} (hp₀ : u p₀ ≠ 0) (a : ZMod M) :
    (Finset.univ.filter fun ω : (V → ZMod M) × ZMod M ↦
      dotZMod ω.1 u = a ∧ ω.2 + dotZMod ω.1 v = a).card =
    M ^ (Fintype.card V - 1) := by
  let Rest := {p : V // p ≠ p₀}
  have hRest : Fintype.card Rest = Fintype.card V - 1 := by
    rw [Fintype.card_of_subtype (Finset.univ.erase p₀) (fun x ↦ by simp),
      Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ]
  have hbij : (Finset.univ : Finset (Rest → ZMod M)).card =
      (Finset.univ.filter fun ω : (V → ZMod M) × ZMod M ↦
        dotZMod ω.1 u = a ∧ ω.2 + dotZMod ω.1 v = a).card := by
    refine Finset.card_bij
      (fun (w' : Rest → ZMod M) _ ↦
        let rem : ZMod M := ∑ p : Rest, w' p * u p.1
        let val0 : ZMod M := (u p₀)⁻¹ * (a - rem)
        let w : V → ZMod M := fun p ↦ if hp : p = p₀ then val0 else w' ⟨p, hp⟩
        (w, a - dotZMod w v))
      ?_ ?_ ?_
    · intro w' _
      dsimp only
      let rem : ZMod M := ∑ p : Rest, w' p * u p.1
      let val0 : ZMod M := (u p₀)⁻¹ * (a - rem)
      let w : V → ZMod M := fun p ↦ if hp : p = p₀ then val0 else w' ⟨p, hp⟩
      have hdot : dotZMod w u = a := by
        dsimp [dotZMod]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)]
        have hw0 : w p₀ * u p₀ = a - rem := by
          simp only [w, ↓reduceDIte, val0]
          rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hp₀, one_mul]
        have hrest_eq : ∑ x ∈ Finset.univ.erase p₀, w x * u x = rem := by
          dsimp [rem]
          refine Finset.sum_bij (fun x hx ↦ ⟨x, (Finset.mem_erase.mp hx).1⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun y _ ↦ ⟨y.1, Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ _⟩, rfl⟩)
            (fun x hx ↦ by simp [w, (Finset.mem_erase.mp hx).1])
        rw [hw0, hrest_eq]; ring
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdot, by ring⟩
    · intro w₁ _ w₂ _ heq
      have hw : (fun p : V ↦ if hp : p = p₀ then _ else w₁ ⟨p, hp⟩) =
          (fun p : V ↦ if hp : p = p₀ then _ else w₂ ⟨p, hp⟩) := (Prod.mk.inj heq).1
      ext ⟨p, hp⟩
      have h := congrFun hw p
      simpa [hp] using h
    · intro ⟨w, w₀⟩ hω
      rcases (Finset.mem_filter.mp hω).2 with ⟨hdot, hw₀⟩
      let w' : Rest → ZMod M := fun p ↦ w p.1
      refine ⟨w', Finset.mem_univ _, ?_⟩
      dsimp only
      have hrem : (∑ p : Rest, w' p * u p.1) = ∑ x ∈ Finset.univ.erase p₀, w x * u x := by
        symm
        exact Finset.sum_bij (fun x hx ↦ ⟨x, (Finset.mem_erase.mp hx).1⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun y _ ↦ ⟨y.1, Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ _⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      have hsplit : w p₀ * u p₀ + ∑ x ∈ Finset.univ.erase p₀, w x * u x = a := by
        dsimp [dotZMod] at hdot
        rw [Finset.add_sum_erase Finset.univ (fun x ↦ w x * u x) (Finset.mem_univ p₀)]
        exact hdot
      have hval0 : (u p₀)⁻¹ * (a - ∑ p : Rest, w' p * u p.1) = w p₀ := by
        rw [hrem, show a - ∑ x ∈ Finset.univ.erase p₀, w x * u x = w p₀ * u p₀ by
          rw [← hsplit]; ring]
        rw [mul_comm (w p₀), ← mul_assoc, inv_mul_cancel₀ hp₀, one_mul]
      have hweq : (fun p : V ↦ if hp : p = p₀ then (u p₀)⁻¹ * (a - ∑ q : Rest, w' q * u q.1)
          else w' ⟨p, hp⟩) = w := by
        ext p; by_cases hp : p = p₀
        · subst hp; simp [hval0]
        · simp [hp, w']
      refine Prod.ext hweq ?_
      rw [hweq]; linear_combination -hw₀
  rw [← hbij, Finset.card_univ, Fintype.card_fun, ZMod.card M, hRest]

/-- Existence of a nonvanishing `2 × 2` minor modulo prime `M > 2 K^2` for a positive vector `u`
and equal-sum distinct vectors `v₁ ≠ v₂` bounded by `K`. -/
theorem exists_det_ne_zero_zmod {M K : ℕ} [Fact M.Prime] (hMK : 2 * K ^ 2 < M)
    {V : Type*} [Fintype V] [Nonempty V]
    {u v₁ v₂ : V → ℕ}
    (hu_lo : ∀ p, 1 ≤ u p) (hu_hi : ∀ p, u p ≤ K)
    (hv₁_lo : ∀ p, 1 ≤ v₁ p) (hv₁_hi : ∀ p, v₁ p ≤ K)
    (hv₂_lo : ∀ p, 1 ≤ v₂ p) (hv₂_hi : ∀ p, v₂ p ≤ K)
    (hne : v₁ ≠ v₂) (hsum : ∑ p : V, v₁ p = ∑ p : V, v₂ p) :
    ∃ p₁ p₂ : V, p₁ ≠ p₂ ∧
      ((u p₁ : ZMod M) * ((v₂ p₂ : ZMod M) - (v₁ p₂ : ZMod M)) -
       ((v₂ p₁ : ZMod M) - (v₁ p₁ : ZMod M)) * (u p₂ : ZMod M)) ≠ 0 := by
  have hex_p₁ : ∃ p₁ : V, v₁ p₁ ≠ v₂ p₁ := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  rcases hex_p₁ with ⟨p₁, hp₁⟩
  by_contra hno; push Not at hno
  have hint_eq : ∀ p₂ : V,
      (u p₁ : ℤ) * ((v₂ p₂ : ℤ) - (v₁ p₂ : ℤ)) =
      ((v₂ p₁ : ℤ) - (v₁ p₁ : ℤ)) * (u p₂ : ℤ) := by
    intro p₂
    by_cases hp : p₁ = p₂
    · subst hp; ring
    · have hz := hno p₁ p₂ hp
      let Δ : ℤ := (u p₁ : ℤ) * ((v₂ p₂ : ℤ) - (v₁ p₂ : ℤ)) -
        ((v₂ p₁ : ℤ) - (v₁ p₁ : ℤ)) * (u p₂ : ℤ)
      have hdvd : (M : ℤ) ∣ Δ := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa [Δ] using hz
      have habs : |Δ| < (M : ℤ) := by
        have h1 : |(v₂ p₂ : ℤ) - (v₁ p₂ : ℤ)| ≤ (K : ℤ) - 1 := by
          rw [abs_le]; constructor <;>
            have := hv₁_lo p₂ <;> have := hv₁_hi p₂ <;>
            have := hv₂_lo p₂ <;> have := hv₂_hi p₂ <;> omega
        have h2 : |(v₂ p₁ : ℤ) - (v₁ p₁ : ℤ)| ≤ (K : ℤ) - 1 := by
          rw [abs_le]; constructor <;>
            have := hv₁_lo p₁ <;> have := hv₁_hi p₁ <;>
            have := hv₂_lo p₁ <;> have := hv₂_hi p₁ <;> omega
        have hu1 : |(u p₁ : ℤ)| ≤ (K : ℤ) := by
          rw [abs_of_nonneg (by positivity)]; exact_mod_cast hu_hi p₁
        have hu2 : |(u p₂ : ℤ)| ≤ (K : ℤ) := by
          rw [abs_of_nonneg (by positivity)]; exact_mod_cast hu_hi p₂
        have hK1 : 1 ≤ K := le_trans (hu_lo p₁) (hu_hi p₁)
        have hprod1 : |(u p₁ : ℤ) * ((v₂ p₂ : ℤ) - (v₁ p₂ : ℤ))| ≤ (K : ℤ) * ((K : ℤ) - 1) := by
          rw [abs_mul]; exact mul_le_mul hu1 h1 (abs_nonneg _) (by positivity)
        have hprod2 : |((v₂ p₁ : ℤ) - (v₁ p₁ : ℤ)) * (u p₂ : ℤ)| ≤ ((K : ℤ) - 1) * (K : ℤ) := by
          rw [abs_mul]; exact mul_le_mul h2 hu2 (abs_nonneg _)
            (by exact_mod_cast (by omega : 0 ≤ K - 1))
        have htri := abs_sub ((u p₁ : ℤ) * ((v₂ p₂ : ℤ) - (v₁ p₂ : ℤ)))
          (((v₂ p₁ : ℤ) - (v₁ p₁ : ℤ)) * (u p₂ : ℤ))
        have hMK_int : 2 * (K : ℤ) ^ 2 < (M : ℤ) := by exact_mod_cast hMK
        have hKpos : (1 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK1
        dsimp [Δ]; nlinarith
      have hΔ0 : Δ = 0 := Int.eq_zero_of_abs_lt_dvd hdvd habs
      dsimp [Δ] at hΔ0; linarith
  have hsum_eq : ∑ p₂ : V, (u p₁ : ℤ) * ((v₂ p₂ : ℤ) - (v₁ p₂ : ℤ)) =
      ∑ p₂ : V, ((v₂ p₁ : ℤ) - (v₁ p₁ : ℤ)) * (u p₂ : ℤ) :=
    Finset.sum_congr rfl fun p₂ _ ↦ hint_eq p₂
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib] at hsum_eq
  have hsumZ : (∑ x : V, (v₂ x : ℤ)) - ∑ x : V, (v₁ x : ℤ) = 0 := by
    have : ∑ x : V, (v₁ x : ℤ) = ∑ x : V, (v₂ x : ℤ) := by exact_mod_cast hsum
    linarith
  rw [hsumZ, mul_zero] at hsum_eq
  have hd_ne : (v₂ p₁ : ℤ) - (v₁ p₁ : ℤ) ≠ 0 := fun h ↦ hp₁ (by omega)
  have hu_sum_pos : (0 : ℤ) < ∑ x : V, (u x : ℤ) := by
    obtain ⟨p₀⟩ := ‹Nonempty V›
    exact lt_of_lt_of_le (by have := hu_lo p₀; omega : (0 : ℤ) < (u p₀ : ℤ))
      (Finset.single_le_sum (f := fun x : V ↦ (u x : ℤ))
        (fun x _ ↦ Nat.cast_nonneg (u x)) (Finset.mem_univ p₀))
  exact mul_ne_zero hd_ne hu_sum_pos.ne' hsum_eq.symm

/-- Upper bound `M ^ (|V| - 2)` on solutions to two linearly independent equations plus `w₀` over
`ZMod M`. -/
theorem card_two_eq_zmod_le {M : ℕ} [Fact M.Prime] {V : Type*} [Fintype V] [DecidableEq V]
    {u d v : V → ZMod M} {p₁ p₂ : V} (hp : p₁ ≠ p₂)
    (hdet : u p₁ * d p₂ - d p₁ * u p₂ ≠ 0) (a : ZMod M) :
    (Finset.univ.filter fun ω : (V → ZMod M) × ZMod M ↦
      dotZMod ω.1 u = a ∧ dotZMod ω.1 d = 0 ∧ ω.2 + dotZMod ω.1 v = a).card ≤
    M ^ (Fintype.card V - 2) := by
  let Rest := {p : V // p ≠ p₁ ∧ p ≠ p₂}
  have hRest : Fintype.card Rest = Fintype.card V - 2 := by
    have hsub : Fintype.card Rest = ((Finset.univ.erase p₁).erase p₂).card := by
      rw [Fintype.card_of_subtype ((Finset.univ.erase p₁).erase p₂)]
      intro x; simp [and_comm]
    rw [hsub, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hp.symm, Finset.mem_univ p₂⟩),
      Finset.card_erase_of_mem (Finset.mem_univ p₁), Finset.card_univ, Nat.sub_sub]
  let proj : (V → ZMod M) × ZMod M → (Rest → ZMod M) := fun ω p ↦ ω.1 p.1
  have hinj : Set.InjOn proj
      (Finset.univ.filter fun ω : (V → ZMod M) × ZMod M ↦
        dotZMod ω.1 u = a ∧ dotZMod ω.1 d = 0 ∧ ω.2 + dotZMod ω.1 v = a) := by
    intro ⟨w₁, z₁⟩ h₁ ⟨w₂, z₂⟩ h₂ hproj
    rcases (Finset.mem_filter.mp h₁).2 with ⟨hu₁, hd₁, hz₁⟩
    rcases (Finset.mem_filter.mp h₂).2 with ⟨hu₂, hd₂, hz₂⟩
    have hrest_eq : ∀ p : V, p ≠ p₁ → p ≠ p₂ → w₁ p = w₂ p := fun p h1 h2 ↦
      congrFun hproj ⟨p, h1, h2⟩
    have hsplit : ∀ f : V → ZMod M,
        dotZMod w₁ f - dotZMod w₂ f = (w₁ p₁ - w₂ p₁) * f p₁ + (w₁ p₂ - w₂ p₂) * f p₂ := by
      intro f; dsimp [dotZMod]
      rw [← Finset.sum_sub_distrib]
      have her1 := Finset.add_sum_erase (Finset.univ : Finset V)
        (fun p ↦ w₁ p * f p - w₂ p * f p) (Finset.mem_univ p₁)
      have her2 := Finset.add_sum_erase ((Finset.univ : Finset V).erase p₁)
        (fun p ↦ w₁ p * f p - w₂ p * f p)
        (Finset.mem_erase.mpr ⟨hp.symm, Finset.mem_univ p₂⟩)
      have hzero : ∑ p ∈ (Finset.univ.erase p₁).erase p₂, (w₁ p * f p - w₂ p * f p) = 0 :=
        Finset.sum_eq_zero fun p hp_mem ↦ by
          have hp2 := (Finset.mem_erase.mp hp_mem).1
          have hp1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp_mem).2).1
          rw [hrest_eq p hp1 hp2, sub_self]
      rw [← her1, ← her2, hzero, add_zero]; ring
    have eq1 : (w₁ p₁ - w₂ p₁) * u p₁ + (w₁ p₂ - w₂ p₂) * u p₂ = 0 := by
      have := hsplit u; rw [hu₁, hu₂, sub_self] at this; exact this.symm
    have eq2 : (w₁ p₁ - w₂ p₁) * d p₁ + (w₁ p₂ - w₂ p₂) * d p₂ = 0 := by
      have := hsplit d; rw [hd₁, hd₂, sub_self] at this; exact this.symm
    have hw1_eq : w₁ p₁ - w₂ p₁ = 0 := by
      have hlin : (w₁ p₁ - w₂ p₁) * (u p₁ * d p₂ - d p₁ * u p₂) =
          ((w₁ p₁ - w₂ p₁) * u p₁ + (w₁ p₂ - w₂ p₂) * u p₂) * d p₂ -
          ((w₁ p₁ - w₂ p₁) * d p₁ + (w₁ p₂ - w₂ p₂) * d p₂) * u p₂ := by ring
      rw [eq1, eq2, zero_mul, zero_mul, sub_self] at hlin
      exact (mul_eq_zero.mp hlin).resolve_right hdet
    have hw2_eq : w₁ p₂ - w₂ p₂ = 0 := by
      have hlin : (w₁ p₂ - w₂ p₂) * (u p₁ * d p₂ - d p₁ * u p₂) =
          u p₁ * ((w₁ p₁ - w₂ p₁) * d p₁ + (w₁ p₂ - w₂ p₂) * d p₂) -
          d p₁ * ((w₁ p₁ - w₂ p₁) * u p₁ + (w₁ p₂ - w₂ p₂) * u p₂) := by ring
      rw [eq1, eq2, mul_zero, mul_zero, sub_self] at hlin
      exact (mul_eq_zero.mp hlin).resolve_right hdet
    have hw_all : w₁ = w₂ := by
      ext p
      by_cases h1 : p = p₁
      · subst h1; exact sub_eq_zero.mp hw1_eq
      · by_cases h2 : p = p₂
        · subst h2; exact sub_eq_zero.mp hw2_eq
        · exact hrest_eq p h1 h2
    refine Prod.ext hw_all ?_
    rw [hw_all] at hz₁
    linear_combination hz₁ - hz₂
  calc _ = ((Finset.univ.filter fun ω : (V → ZMod M) × ZMod M ↦
          dotZMod ω.1 u = a ∧ dotZMod ω.1 d = 0 ∧ ω.2 + dotZMod ω.1 v = a).image proj).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Rest → ZMod M) := Finset.card_le_univ _
    _ = M ^ (Fintype.card V - 2) := by rw [Fintype.card_fun, ZMod.card M, hRest]

/-- Iterative pruning of overlapping triples to a pairwise block-disjoint subcollection. -/
theorem prune_block_overlapping {X Y Z : Type*} [DecidableEq X] [DecidableEq Y]
    [DecidableEq Z] :
    ∀ k : ℕ, ∀ S : Finset (X × Y × Z), S.card ≤ k →
      ∃ S' ⊆ S,
        S.card ≤ S'.card +
          ((S ×ˢ S).filter fun q ↦ q.1 ≠ q.2 ∧
            (q.1.1 = q.2.1 ∨ q.1.2.1 = q.2.2.1 ∨ q.1.2.2 = q.2.2.2)).card ∧
        ∀ t₁ ∈ S', ∀ t₂ ∈ S', t₁ ≠ t₂ →
          t₁.1 ≠ t₂.1 ∧ t₁.2.1 ≠ t₂.2.1 ∧ t₁.2.2 ≠ t₂.2.2 := by
  intro k
  induction k with
  | zero =>
    intro S hk
    have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    subst hS; exact ⟨∅, Finset.Subset.rfl, by simp, fun _ h ↦ absurd h (by simp)⟩
  | succ k ih =>
    intro S hk
    let Pairs (U : Finset (X × Y × Z)) :=
      (U ×ˢ U).filter fun q ↦ q.1 ≠ q.2 ∧
        (q.1.1 = q.2.1 ∨ q.1.2.1 = q.2.2.1 ∨ q.1.2.2 = q.2.2.2)
    by_cases hclean : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ →
        t₁.1 ≠ t₂.1 ∧ t₁.2.1 ≠ t₂.2.1 ∧ t₁.2.2 ≠ t₂.2.2
    · exact ⟨S, Finset.Subset.rfl, Nat.le_add_right _ _, hclean⟩
    · push Not at hclean
      rcases hclean with ⟨t₁, ht₁, t₂, ht₂, hne, hover⟩
      have hover' : t₁.1 = t₂.1 ∨ t₁.2.1 = t₂.2.1 ∨ t₁.2.2 = t₂.2.2 := by tauto
      let S₁ := S.erase t₁
      have hS₁_card : S₁.card ≤ k := by
        rw [Finset.card_erase_of_mem ht₁]; omega
      have hsub_P : Pairs S₁ ⊆ (Pairs S).erase (t₁, t₂) := by
        intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hqprod, hqcond⟩
        rcases Finset.mem_product.mp hqprod with ⟨hq1, hq2⟩
        refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.erase_subset _ _ hq1, Finset.erase_subset _ _ hq2⟩,
           hqcond⟩⟩
        subst heq; exact (Finset.mem_erase.mp hq1).1 rfl
      have hmem12 : (t₁, t₂) ∈ Pairs S :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht₁, ht₂⟩, hne, hover'⟩
      have hP_drop : (Pairs S₁).card + 1 ≤ (Pairs S).card := by
        have hle := Finset.card_le_card hsub_P
        rw [Finset.card_erase_of_mem hmem12] at hle
        have hpos : 1 ≤ (Pairs S).card := Finset.card_pos.mpr ⟨(t₁, t₂), hmem12⟩
        omega
      rcases ih S₁ hS₁_card with ⟨S', hS'sub, hS'bound, hS'clean⟩
      refine ⟨S', hS'sub.trans (Finset.erase_subset t₁ S), ?_, hS'clean⟩
      have hS_eq : S.card = S₁.card + 1 :=
        (Nat.sub_eq_iff_eq_add (Finset.card_pos.mpr ⟨t₁, ht₁⟩)).mp
          (Finset.card_erase_of_mem ht₁).symm
      change S.card ≤ S'.card + (Pairs S).card
      change S₁.card ≤ S'.card + (Pairs S₁).card at hS'bound
      omega

end Papers.arxiv_2010_05846
