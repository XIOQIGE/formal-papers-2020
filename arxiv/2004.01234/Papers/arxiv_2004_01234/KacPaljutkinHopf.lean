module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. P. McCarthy, "The Ergodic Theorem for
   Random Walks on Finite Quantum Groups", arXiv:2004.01234 (v2),
   https://arxiv.org/abs/2004.01234, DOI: https://doi.org/10.1080/00927872.2021.1908551.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.LocallyCompactQuantumGroups.FiniteQuantumGroup.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2004_01234.KacPaljutkinAlg

/-!
# Hopf and $C^*$-Hopf Algebra Structure on the Kac--Paljutkin Algebra $F(\mathfrak{G}_0)$

This module equips `Papers.arxiv_2004_01234.KacPaljutkinAlg`
($F(\mathfrak{G}_0) = \mathbb{C}^4 \oplus M_2(\mathbb{C})$) with its comultiplication `kpComul`,
counit `kpCounit`, antipode `kpAntipode`, faithful $*$-representation
`kacPaljutkinToProdStarAlgHom`, and full `Coalgebra`, `Bialgebra`, `HopfAlgebra`,
`TauCeti.StarCoalgebra`, `CStarAlgebra`, `PartialOrder`, `StarOrderedRing`, and
`CStarHopfAlgebra` instances, appearing in Section 3.1.2 (*Pal's Idempotents*, `main.tex:383-392`)
and Section 5.1 (*Pure States on Kac--Paljutkin and Sekine Quantum Groups*, `main.tex:741-747`)
of J. P. McCarthy, *"The Ergodic Theorem for Random Walks on Finite Quantum Groups"*,
`arXiv:2004.01234v2` (Comm. Algebra 49:9, 2021, 3850--3871), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2004_01234.kpComul`, `Papers.arxiv_2004_01234.kpCounit`,
  `Papers.arxiv_2004_01234.kpAntipode`: coproduct, counit, and antipode of $F(\mathfrak{G}_0)$.
- `Papers.arxiv_2004_01234.instCoalgebraKacPaljutkinAlg`,
  `Papers.arxiv_2004_01234.instBialgebraKacPaljutkinAlg`,
  `Papers.arxiv_2004_01234.instHopfAlgebraKacPaljutkinAlg`,
  `Papers.arxiv_2004_01234.instStarCoalgebraKacPaljutkinAlg`: Hopf $*$-algebra structure on
  $F(\mathfrak{G}_0)$.
- `Papers.arxiv_2004_01234.kacPaljutkinToProdStarAlgHom`,
  `Papers.arxiv_2004_01234.kacPaljutkinToProdStarAlgHom_injective`,
  `Papers.arxiv_2004_01234.instCStarAlgebraKacPaljutkinAlg`,
  `Papers.arxiv_2004_01234.instCStarHopfAlgebraKacPaljutkinAlg`: faithful $*$-representation into
  $\mathbb{C}^4 \times \mathcal{B}(\mathbb{C}^2)$, $C^*$-algebra structure, spectral order, and
  unital $C^*$-Hopf algebra structure on `KacPaljutkinAlg`.

## Source correspondence

- `main.tex` (`arXiv:2004.01234v2`):
  - §3.1.2 (`main.tex:383-392`): $C^*$-Hopf algebra structure of $F(\mathfrak{G}_0)$.
  - §5.1 (`main.tex:741-747`, Eq. (13)): Kac--Paljutkin coproduct $\Delta$ and Hopf $*$-algebra
    structure.
-/

public section
noncomputable section

namespace Papers.arxiv_2004_01234

open Coalgebra HopfAlgebra
open scoped CStarAlgebra ComplexOrder TensorProduct

/-! ### Comultiplication, Counit, Antipode, and $C^*$-Hopf Algebra Instance -/

section KacPaljutkinHopfAlgebra

/-- Comultiplication $\Delta : F(\mathfrak{G}_0) \to F(\mathfrak{G}_0) \otimes F(\mathfrak{G}_0)$
on the Kac--Paljutkin quantum group. -/
def kpComul : KacPaljutkinAlg →ₗ[ℂ] KacPaljutkinAlg ⊗[ℂ] KacPaljutkinAlg where
  toFun x :=
    (∑ k : Fin 4, x.diag k •
      ((∑ a : Fin 4, kacPaljutkinDiag a ⊗ₜ[ℂ] kacPaljutkinDiag (kpV4Mul a k)) + kpBell k)) +
    ∑ a : Fin 4,
      (kacPaljutkinDiag a ⊗ₜ[ℂ] kpMatMap (kpAut (kpSwap12 a) x.mat) +
        kpMatMap (kpAut a x.mat) ⊗ₜ[ℂ] kacPaljutkinDiag a)
  map_add' x y := by
    simp only [KacPaljutkinAlg.add_diag, Pi.add_apply, KacPaljutkinAlg.add_mat, map_add,
      add_smul, Finset.sum_add_distrib, TensorProduct.tmul_add, TensorProduct.add_tmul]
    abel
  map_smul' c x := by
    simp only [KacPaljutkinAlg.smul_diag, Pi.smul_apply, smul_eq_mul, KacPaljutkinAlg.smul_mat,
      map_smul, RingHom.id_apply, smul_add, Finset.smul_sum, smul_smul,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul]

theorem kpComul_apply (x : KacPaljutkinAlg) :
    kpComul x =
      (∑ k : Fin 4, x.diag k •
        ((∑ a : Fin 4, kacPaljutkinDiag a ⊗ₜ[ℂ] kacPaljutkinDiag (kpV4Mul a k)) + kpBell k)) +
      ∑ a : Fin 4,
        (kacPaljutkinDiag a ⊗ₜ[ℂ] kpMatMap (kpAut (kpSwap12 a) x.mat) +
          kpMatMap (kpAut a x.mat) ⊗ₜ[ℂ] kacPaljutkinDiag a) := by rfl

theorem kpComul_diag (k : Fin 4) :
    kpComul (kacPaljutkinDiag k) =
      (∑ a : Fin 4, kacPaljutkinDiag a ⊗ₜ[ℂ] kacPaljutkinDiag (kpV4Mul a k)) + kpBell k := by
  simp only [kpComul, LinearMap.coe_mk, AddHom.coe_mk, kacPaljutkinDiag_mat, map_zero,
    TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero, Finset.sum_const_zero]
  rw [Finset.sum_eq_single k]
  · simp [kacPaljutkinDiag_diag]
  · intro b _ hb; simp [kacPaljutkinDiag_diag, Pi.single_eq_of_ne hb]
  · intro hk; exact False.elim (hk (Finset.mem_univ _))

theorem kpComul_mat (M : Matrix (Fin 2) (Fin 2) ℂ) :
    kpComul (kpMatMap M) =
      ∑ a : Fin 4,
        (kacPaljutkinDiag a ⊗ₜ[ℂ] kpMatMap (kpAut (kpSwap12 a) M) +
          kpMatMap (kpAut a M) ⊗ₜ[ℂ] kacPaljutkinDiag a) := by
  simp [kpComul]

theorem kpComul_matUnit (i j : Fin 2) :
    kpComul (kacPaljutkinMatUnit i j) =
      ∑ a : Fin 4,
        (kacPaljutkinDiag a ⊗ₜ[ℂ] kpMatMap (kpAut (kpSwap12 a) (Matrix.single i j 1)) +
          kpMatMap (kpAut a (Matrix.single i j 1)) ⊗ₜ[ℂ] kacPaljutkinDiag a) := by
  rw [← kpMatMap_single]
  exact kpComul_mat (Matrix.single i j 1)

/-- Counit $\varepsilon : F(\mathfrak{G}_0) \to \mathbb{C}$ selecting the $\eta$-coordinate. -/
def kpCounit : KacPaljutkinAlg →ₗ[ℂ] ℂ where
  toFun x := x.diag 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem kpCounit_apply (x : KacPaljutkinAlg) : kpCounit x = x.diag 0 := by rfl

/-- Antipode $S : F(\mathfrak{G}_0) \to F(\mathfrak{G}_0)$ acting identically on $\mathbb{C}^4$ and
by transpose on $M_2(\mathbb{C})$. -/
def kpAntipode : KacPaljutkinAlg →ₗ[ℂ] KacPaljutkinAlg where
  toFun x := ⟨x.diag, x.mat.transpose⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp] theorem kpAntipode_diag (x : KacPaljutkinAlg) : (kpAntipode x).diag = x.diag := by rfl

@[simp] theorem kpAntipode_mat (x : KacPaljutkinAlg) :
    (kpAntipode x).mat = x.mat.transpose := by rfl

private def kpInsertMid (b : Fin 4) :
    KacPaljutkinAlg ⊗[ℂ] KacPaljutkinAlg →ₗ[ℂ]
      KacPaljutkinAlg ⊗[ℂ] (KacPaljutkinAlg ⊗[ℂ] KacPaljutkinAlg) :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun x ↦
        { toFun := fun y ↦ x ⊗ₜ[ℂ] (kacPaljutkinDiag b ⊗ₜ[ℂ] y)
          map_add' := fun _ _ ↦ by simp only [TensorProduct.tmul_add]
          map_smul' := fun _ _ ↦ by simp only [TensorProduct.tmul_smul, RingHom.id_apply] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, TensorProduct.add_tmul]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, RingHom.id_apply,
          LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply] }

private lemma kpInsertMid_tmul (b : Fin 4) (x y : KacPaljutkinAlg) :
    kpInsertMid b (x ⊗ₜ[ℂ] y) = x ⊗ₜ[ℂ] (kacPaljutkinDiag b ⊗ₜ[ℂ] y) := by rfl

private lemma kpBell_assoc_pauli (m : Fin 4) :
    (TensorProduct.assoc ℂ KacPaljutkinAlg KacPaljutkinAlg KacPaljutkinAlg)
      (∑ a : Fin 4, kpBell a ⊗ₜ[ℂ] kpMatMap (kpAut (kpSwap12 a) (kpPauli m))) =
      ∑ a : Fin 4, kpMatMap (kpAut a (kpPauli m)) ⊗ₜ[ℂ] kpBell a := by
  have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp
  rcases hm with rfl | rfl | rfl | rfl
  all_goals
    simp only [Fin.sum_univ_four, kpSwap12_zero, kpSwap12_one, kpSwap12_two, kpSwap12_three,
      kpAut_kpPauli, kpBell_pauli_val, map_neg, TensorProduct.tmul_neg, TensorProduct.neg_tmul,
      TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul, map_add, map_sub,
      TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.sub_tmul,
      TensorProduct.tmul_sub, TensorProduct.assoc_tmul, smul_add, smul_sub, smul_neg,
      sub_neg_eq_add]
    abel

private lemma kpBell_assoc_kpAut_single (i j : Fin 2) :
    (TensorProduct.assoc ℂ KacPaljutkinAlg KacPaljutkinAlg KacPaljutkinAlg)
      (∑ a : Fin 4, kpBell a ⊗ₜ[ℂ] kpMatMap (kpAut (kpSwap12 a) (Matrix.single i j 1))) =
      ∑ a : Fin 4, kpMatMap (kpAut a (Matrix.single i j 1)) ⊗ₜ[ℂ] kpBell a := by
  rw [kpSingle_eq_pauli]
  fin_cases i <;> fin_cases j <;> dsimp only <;>
    simp only [map_smul, map_add, map_sub, TensorProduct.tmul_smul, TensorProduct.smul_tmul,
      TensorProduct.tmul_add, TensorProduct.add_tmul, TensorProduct.tmul_sub,
      TensorProduct.sub_tmul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.smul_sum, map_add, map_sub, map_smul] <;>
    simp_rw [kpBell_assoc_pauli]

private lemma kpComul_coassoc_diag (k : Fin 4) :
    (TensorProduct.assoc ℂ KacPaljutkinAlg KacPaljutkinAlg KacPaljutkinAlg)
        (LinearMap.rTensor KacPaljutkinAlg kpComul (kpComul (kacPaljutkinDiag k))) =
      LinearMap.lTensor KacPaljutkinAlg kpComul (kpComul (kacPaljutkinDiag k)) := by
  rw [kpComul_diag k, map_add, map_add, map_add]
  simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, kpComul_diag]
  have h1 :
      (∑ a : Fin 4, (TensorProduct.assoc ℂ KacPaljutkinAlg KacPaljutkinAlg KacPaljutkinAlg)
        (((∑ b : Fin 4, kacPaljutkinDiag b ⊗ₜ[ℂ] kacPaljutkinDiag (kpV4Mul b a)) + kpBell a) ⊗ₜ[ℂ]
          kacPaljutkinDiag (kpV4Mul a k))) =
      (∑ b : Fin 4, kacPaljutkinDiag b ⊗ₜ[ℂ]
        (∑ c : Fin 4, kacPaljutkinDiag c ⊗ₜ[ℂ] kacPaljutkinDiag (kpV4Mul c (kpV4Mul b k)))) +
      (1 / 2 : ℂ) • ∑ i : Fin 2, ∑ j : Fin 2,
        kacPaljutkinMatUnit i j ⊗ₜ[ℂ]
          (∑ b : Fin 4,
            kpMatMap (kpAut b (kpAut k (Matrix.single i j 1))) ⊗ₜ[ℂ] kacPaljutkinDiag b) := by
    simp only [TensorProduct.add_tmul, map_add, Finset.sum_add_distrib, TensorProduct.sum_tmul,
      map_sum, TensorProduct.assoc_tmul]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [TensorProduct.tmul_sum]
      refine Fintype.sum_equiv (Equiv.ofBijective (kpV4Mul b) (kpV4Mul_equiv_left b)) _ _
        fun a ↦ ?_
      dsimp
      rw [kpV4Mul_diag_cancel]
    · rw [Fintype.sum_equiv (Equiv.ofBijective (fun x ↦ kpV4Mul x k) (kpV4Mul_equiv_right k))
        (fun a ↦ (TensorProduct.assoc ℂ _ _ _) (kpBell a ⊗ₜ[ℂ] kacPaljutkinDiag (kpV4Mul a k)))
        (fun b ↦ (TensorProduct.assoc ℂ _ _ _)
          (kpBell (kpV4Mul b k) ⊗ₜ[ℂ] kacPaljutkinDiag b))
        fun a ↦ by dsimp; rw [kpV4Mul_assoc, kpV4Mul_self, kpV4Mul_zero_right]]
      simp_rw [kpBell_def, TensorProduct.smul_tmul, Finset.smul_sum, TensorProduct.sum_tmul,
        map_sum, TensorProduct.assoc_tmul, kpAut_comp, TensorProduct.tmul_smul, ← Finset.smul_sum]
      refine congrArg ((1 / 2 : ℂ) • ·) ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← TensorProduct.tmul_sum]
  have h2 :
      (TensorProduct.assoc ℂ KacPaljutkinAlg KacPaljutkinAlg KacPaljutkinAlg)
        (LinearMap.rTensor KacPaljutkinAlg kpComul (kpBell k)) =
      (∑ b : Fin 4, kacPaljutkinDiag b ⊗ₜ[ℂ] kpBell (kpV4Mul b k)) +
      (1 / 2 : ℂ) • ∑ i : Fin 2, ∑ j : Fin 2,
        kacPaljutkinMatUnit i j ⊗ₜ[ℂ]
          (∑ b : Fin 4,
            kacPaljutkinDiag b ⊗ₜ[ℂ]
              kpMatMap (kpAut (kpSwap12 b) (kpAut k (Matrix.single i j 1)))) := by
    have hbell_rhs :
        (TensorProduct.assoc ℂ KacPaljutkinAlg KacPaljutkinAlg KacPaljutkinAlg)
          (LinearMap.rTensor KacPaljutkinAlg kpComul (kpBell k)) =
        (∑ b : Fin 4, kacPaljutkinDiag b ⊗ₜ[ℂ]
          LinearMap.rTensor KacPaljutkinAlg (kpAutLiftLin (kpSwap12 b)) (kpBell k)) +
        ∑ b : Fin 4,
          (1 / 2 : ℂ) • ∑ i : Fin 2, ∑ j : Fin 2,
            kpAutLiftLin b (kacPaljutkinMatUnit i j) ⊗ₜ[ℂ]
              (kacPaljutkinDiag b ⊗ₜ[ℂ] kpMatMap (kpAut k (Matrix.single i j 1))) := by
      conv_lhs => rw [kpBell_def]
      rw [map_smul, map_sum, map_smul]
      simp only [map_sum, map_add, LinearMap.rTensor_tmul, kpComul_matUnit, TensorProduct.sum_tmul,
        TensorProduct.add_tmul, TensorProduct.assoc_tmul]
      have hpart1 :
          (1 / 2 : ℂ) • ∑ i : Fin 2, ∑ j : Fin 2, ∑ b : Fin 4,
            kacPaljutkinDiag b ⊗ₜ[ℂ]
              (kpMatMap (kpAut (kpSwap12 b) (Matrix.single i j 1)) ⊗ₜ[ℂ]
                kpMatMap (kpAut k (Matrix.single i j 1))) =
          ∑ b : Fin 4, kacPaljutkinDiag b ⊗ₜ[ℂ]
            LinearMap.rTensor KacPaljutkinAlg (kpAutLiftLin (kpSwap12 b)) (kpBell k) := by
        symm
        simp only [kpBell_def, map_smul, map_sum, LinearMap.rTensor_tmul, ← kpMatMap_single,
          kpAutLiftLin_apply_mat, TensorProduct.tmul_smul, TensorProduct.tmul_sum,
          ← Finset.smul_sum]
        refine congrArg ((1 / 2 : ℂ) • ·) ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
      have hpart2 :
          (1 / 2 : ℂ) • ∑ i : Fin 2, ∑ j : Fin 2, ∑ b : Fin 4,
            kpMatMap (kpAut b (Matrix.single i j 1)) ⊗ₜ[ℂ]
              (kacPaljutkinDiag b ⊗ₜ[ℂ] kpMatMap (kpAut k (Matrix.single i j 1))) =
          ∑ b : Fin 4,
            (1 / 2 : ℂ) • ∑ i : Fin 2, ∑ j : Fin 2,
              kpAutLiftLin b (kacPaljutkinMatUnit i j) ⊗ₜ[ℂ]
                (kacPaljutkinDiag b ⊗ₜ[ℂ] kpMatMap (kpAut k (Matrix.single i j 1))) := by
        symm
        simp only [← kpMatMap_single, kpAutLiftLin_apply_mat, ← Finset.smul_sum]
        refine congrArg ((1 / 2 : ℂ) • ·) ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
      have hswap :
          (∑ x : Fin 2, ∑ x_1 : Fin 2, ∑ a : Fin 4,
            (kacPaljutkinDiag a ⊗ₜ[ℂ]
              (kpMatMap (kpAut (kpSwap12 a) (Matrix.single x x_1 1)) ⊗ₜ[ℂ]
                kpMatMap (kpAut k (Matrix.single x x_1 1))) +
             kpMatMap (kpAut a (Matrix.single x x_1 1)) ⊗ₜ[ℂ]
              (kacPaljutkinDiag a ⊗ₜ[ℂ] kpMatMap (kpAut k (Matrix.single x x_1 1))))) =
          (∑ x : Fin 2, ∑ x_1 : Fin 2, ∑ a : Fin 4,
            kacPaljutkinDiag a ⊗ₜ[ℂ]
              (kpMatMap (kpAut (kpSwap12 a) (Matrix.single x x_1 1)) ⊗ₜ[ℂ]
                kpMatMap (kpAut k (Matrix.single x x_1 1)))) +
          (∑ x : Fin 2, ∑ x_1 : Fin 2, ∑ a : Fin 4,
            kpMatMap (kpAut a (Matrix.single x x_1 1)) ⊗ₜ[ℂ]
              (kacPaljutkinDiag a ⊗ₜ[ℂ] kpMatMap (kpAut k (Matrix.single x x_1 1)))) := by
        simp_rw [Finset.sum_add_distrib]
      rw [hswap, smul_add, hpart1, hpart2]
    rw [hbell_rhs]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [kpAutLiftLin_rTensor_kpBell, kpSwap12_involutive]
    · have hlHS :
          (∑ b : Fin 4, (1 / 2 : ℂ) • ∑ i : Fin 2, ∑ j : Fin 2,
            kpAutLiftLin b (kacPaljutkinMatUnit i j) ⊗ₜ[ℂ]
              (kacPaljutkinDiag b ⊗ₜ[ℂ] kpMatMap (kpAut k (Matrix.single i j 1)))) =
          ∑ b : Fin 4, (1 / 2 : ℂ) • ∑ i : Fin 2, ∑ j : Fin 2,
            kacPaljutkinMatUnit i j ⊗ₜ[ℂ]
              (kacPaljutkinDiag b ⊗ₜ[ℂ]
                kpMatMap (kpAut (kpV4Mul (kpSwap12 b) k) (Matrix.single i j 1))) := by
        refine Finset.sum_congr rfl fun b _ ↦ congrArg ((1 / 2 : ℂ) • ·) ?_
        have heq := congrArg (kpInsertMid b) (kpAutLiftLin_rTensor_kpBell b k)
        simp only [kpBell_def, map_smul, map_sum, LinearMap.rTensor_tmul, kpInsertMid_tmul,
          ← kpMatMap_single] at heq
        simp only [← kpMatMap_single]
        exact (smul_right_injective _ (by norm_num : (1 / 2 : ℂ) ≠ 0)) heq
      rw [hlHS, ← Finset.smul_sum, Finset.sum_comm]
      refine congrArg ((1 / 2 : ℂ) • ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [kpAut_comp]
  have hrhs_bell :
      LinearMap.lTensor KacPaljutkinAlg kpComul (kpBell k) =
        (1 / 2 : ℂ) • ∑ i : Fin 2, ∑ j : Fin 2,
          kacPaljutkinMatUnit i j ⊗ₜ[ℂ]
            ((∑ b : Fin 4,
              kacPaljutkinDiag b ⊗ₜ[ℂ]
                kpMatMap (kpAut (kpSwap12 b) (kpAut k (Matrix.single i j 1)))) +
             ∑ b : Fin 4,
              kpMatMap (kpAut b (kpAut k (Matrix.single i j 1))) ⊗ₜ[ℂ] kacPaljutkinDiag b) := by
    rw [kpBell_def, map_smul, map_sum]
    refine congrArg ((1 / 2 : ℂ) • ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.lTensor_tmul, kpComul_mat, Finset.sum_add_distrib]
  rw [h1, h2, hrhs_bell]
  simp only [TensorProduct.tmul_add, Finset.sum_add_distrib, smul_add]
  abel

private lemma kpComul_coassoc_matUnit (i j : Fin 2) :
    (TensorProduct.assoc ℂ KacPaljutkinAlg KacPaljutkinAlg KacPaljutkinAlg)
        (LinearMap.rTensor KacPaljutkinAlg kpComul (kpComul (kacPaljutkinMatUnit i j))) =
      LinearMap.lTensor KacPaljutkinAlg kpComul (kpComul (kacPaljutkinMatUnit i j)) := by
  rw [kpComul_matUnit, map_sum, map_sum, map_sum]
  simp only [map_add, Finset.sum_add_distrib, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    kpComul_diag, kpComul_mat]
  simp only [TensorProduct.add_tmul, map_add, Finset.sum_add_distrib, TensorProduct.sum_tmul,
    map_sum, TensorProduct.assoc_tmul, TensorProduct.tmul_add, TensorProduct.tmul_sum, kpAut_comp]
  have hD1 :
      (∑ x : Fin 4, ∑ x_1 : Fin 4, kacPaljutkinDiag x_1 ⊗ₜ[ℂ]
        (kacPaljutkinDiag (kpV4Mul x_1 x) ⊗ₜ[ℂ]
          kpMatMap (kpAut (kpSwap12 x) (Matrix.single i j 1)))) =
      ∑ x : Fin 4, ∑ x_1 : Fin 4, kacPaljutkinDiag x ⊗ₜ[ℂ]
        (kacPaljutkinDiag x_1 ⊗ₜ[ℂ]
          kpMatMap (kpAut (kpV4Mul (kpSwap12 x_1) (kpSwap12 x)) (Matrix.single i j 1))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    refine Fintype.sum_equiv (Equiv.ofBijective (kpV4Mul b) (kpV4Mul_equiv_left b)) _ _ fun a ↦ ?_
    dsimp
    have hba : kpV4Mul (kpV4Mul b a) b = a := by
      rw [kpV4Mul_comm b a, kpV4Mul_assoc, kpV4Mul_self, kpV4Mul_zero_right]
    rw [← kpSwap12_kpV4Mul, hba, kpV4Mul_comm b a]
  have hD2 :
      (∑ x : Fin 4, ∑ x_1 : Fin 4, kacPaljutkinDiag x_1 ⊗ₜ[ℂ]
        (kpMatMap (kpAut (kpV4Mul (kpSwap12 x_1) x) (Matrix.single i j 1)) ⊗ₜ[ℂ]
          kacPaljutkinDiag x)) =
      ∑ x : Fin 4, ∑ x_1 : Fin 4, kacPaljutkinDiag x ⊗ₜ[ℂ]
        (kpMatMap (kpAut (kpV4Mul x_1 (kpSwap12 x)) (Matrix.single i j 1)) ⊗ₜ[ℂ]
          kacPaljutkinDiag x_1) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [kpV4Mul_comm]
  have hD3 :
      (∑ x : Fin 4, ∑ x_1 : Fin 4,
        kpMatMap (kpAut (kpV4Mul x_1 x) (Matrix.single i j 1)) ⊗ₜ[ℂ]
          (kacPaljutkinDiag x_1 ⊗ₜ[ℂ] kacPaljutkinDiag x)) =
      ∑ x : Fin 4, ∑ x_1 : Fin 4,
        kpMatMap (kpAut x (Matrix.single i j 1)) ⊗ₜ[ℂ]
          (kacPaljutkinDiag x_1 ⊗ₜ[ℂ] kacPaljutkinDiag (kpV4Mul x_1 x)) := by
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    refine Fintype.sum_equiv (Equiv.ofBijective (kpV4Mul b) (kpV4Mul_equiv_left b)) _ _ fun a ↦ ?_
    dsimp; rw [← kpV4Mul_assoc, kpV4Mul_self, kpV4Mul_zero_left]
  rw [hD1, hD2, hD3, ← map_sum (TensorProduct.assoc ℂ _ _ _), kpBell_assoc_kpAut_single i j]
  abel

instance instCoalgebraKacPaljutkinAlg : Coalgebra ℂ KacPaljutkinAlg where
  comul := kpComul
  counit := kpCounit
  coassoc := LinearMap.ext fun x ↦ by
    conv_lhs => rw [kacPaljutkinAlg_eq_sum x]
    conv_rhs => rw [kacPaljutkinAlg_eq_sum x]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_add, map_sum, map_smul,
      kpComul_coassoc_diag, kpComul_coassoc_matUnit]
  rTensor_counit_comp_comul := LinearMap.ext fun x ↦ by
    conv_lhs => rw [kacPaljutkinAlg_eq_sum x]
    conv_rhs => rw [kacPaljutkinAlg_eq_sum x]
    simp only [LinearMap.comp_apply, map_add, map_sum, map_smul]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun k _ ↦ congrArg (x.diag k • ·) ?_
      rw [kpComul_diag, map_add, map_sum]
      have hdiag : (∑ a : Fin 4,
          (LinearMap.rTensor KacPaljutkinAlg kpCounit)
            (kacPaljutkinDiag a ⊗ₜ[ℂ] kacPaljutkinDiag (kpV4Mul a k))) =
          (1 : ℂ) ⊗ₜ[ℂ] kacPaljutkinDiag k := by
        rw [Finset.sum_eq_single 0]
        · simp [LinearMap.rTensor_tmul, kpCounit_apply, kacPaljutkinDiag_diag, kpV4Mul_zero_left]
        · intro a _ ha
          simp [LinearMap.rTensor_tmul, kpCounit_apply, kacPaljutkinDiag_diag,
            Pi.single_eq_of_ne ha.symm]
        · intro h0; exact False.elim (h0 (Finset.mem_univ _))
      have hbell : LinearMap.rTensor KacPaljutkinAlg kpCounit (kpBell k) = 0 := by
        rw [kpBell_def, map_smul, map_sum]
        simp [LinearMap.rTensor_tmul, kpCounit_apply, kacPaljutkinMatUnit_diag]
      rw [hdiag, hbell, add_zero]; rfl
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        congrArg (x.mat i j • ·) ?_
      rw [kpComul_matUnit, map_sum]
      have hsum : (∑ a : Fin 4,
          (LinearMap.rTensor KacPaljutkinAlg kpCounit)
            (kacPaljutkinDiag a ⊗ₜ[ℂ] kpMatMap (kpAut (kpSwap12 a) (Matrix.single i j 1)) +
              kpMatMap (kpAut a (Matrix.single i j 1)) ⊗ₜ[ℂ] kacPaljutkinDiag a)) =
          (1 : ℂ) ⊗ₜ[ℂ] kacPaljutkinMatUnit i j := by
        rw [Finset.sum_eq_single 0]
        · simp [LinearMap.rTensor_tmul, kpCounit_apply, kacPaljutkinDiag_diag, kpSwap12_zero,
            kpAut_zero, kpMatMap_single]
        · intro a _ ha
          simp [LinearMap.rTensor_tmul, kpCounit_apply, kacPaljutkinDiag_diag, kpMatMap_diag,
            Pi.single_eq_of_ne ha.symm]
        · intro h0; exact False.elim (h0 (Finset.mem_univ _))
      rw [hsum]; rfl
  lTensor_counit_comp_comul := LinearMap.ext fun x ↦ by
    conv_lhs => rw [kacPaljutkinAlg_eq_sum x]
    conv_rhs => rw [kacPaljutkinAlg_eq_sum x]
    simp only [LinearMap.comp_apply, map_add, map_sum, map_smul]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun k _ ↦ congrArg (x.diag k • ·) ?_
      rw [kpComul_diag, map_add, map_sum]
      have hdiag : (∑ a : Fin 4,
          (LinearMap.lTensor KacPaljutkinAlg kpCounit)
            (kacPaljutkinDiag a ⊗ₜ[ℂ] kacPaljutkinDiag (kpV4Mul a k))) =
          kacPaljutkinDiag k ⊗ₜ[ℂ] (1 : ℂ) := by
        rw [Finset.sum_eq_single k]
        · simp [LinearMap.lTensor_tmul, kpCounit_apply, kacPaljutkinDiag_diag, kpV4Mul_self]
        · intro a _ ha
          have hne : (0 : Fin 4) ≠ kpV4Mul a k := fun h0 ↦ ha <| by
            calc a = kpV4Mul (kpV4Mul a k) k := by
                  rw [kpV4Mul_assoc, kpV4Mul_self, kpV4Mul_zero_right]
              _ = k := by rw [← h0, kpV4Mul_zero_left]
          simp [LinearMap.lTensor_tmul, kpCounit_apply, kacPaljutkinDiag_diag,
            Pi.single_eq_of_ne hne]
        · intro hk; exact False.elim (hk (Finset.mem_univ _))
      have hbell : LinearMap.lTensor KacPaljutkinAlg kpCounit (kpBell k) = 0 := by
        rw [kpBell_def, map_smul, map_sum]
        simp [LinearMap.lTensor_tmul, kpCounit_apply, kpMatMap_diag]
      rw [hdiag, hbell, add_zero]; rfl
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        congrArg (x.mat i j • ·) ?_
      rw [kpComul_matUnit, map_sum]
      have hsum : (∑ a : Fin 4,
          (LinearMap.lTensor KacPaljutkinAlg kpCounit)
            (kacPaljutkinDiag a ⊗ₜ[ℂ] kpMatMap (kpAut (kpSwap12 a) (Matrix.single i j 1)) +
              kpMatMap (kpAut a (Matrix.single i j 1)) ⊗ₜ[ℂ] kacPaljutkinDiag a)) =
          kacPaljutkinMatUnit i j ⊗ₜ[ℂ] (1 : ℂ) := by
        rw [Finset.sum_eq_single 0]
        · simp [LinearMap.lTensor_tmul, kpCounit_apply, kacPaljutkinDiag_diag, kpAut_zero,
            kpMatMap_single]
        · intro a _ ha
          simp [LinearMap.lTensor_tmul, kpCounit_apply, kacPaljutkinDiag_diag, kpMatMap_diag,
            Pi.single_eq_of_ne ha.symm]
        · intro h0; exact False.elim (h0 (Finset.mem_univ _))
      rw [hsum]; rfl

theorem comul_kacPaljutkinAlg_apply (x : KacPaljutkinAlg) :
    Coalgebra.comul (R := ℂ) x = kpComul x := by rfl

theorem counit_kacPaljutkinAlg_apply (x : KacPaljutkinAlg) :
    Coalgebra.counit (R := ℂ) x = kpCounit x := by rfl

private lemma kacPaljutkinDiag_mul_kpMatMap (a : Fin 4) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    kacPaljutkinDiag a * kpMatMap M = 0 := by
  ext <;> simp

private lemma kpMatMap_mul_kacPaljutkinDiag (M : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 4) :
    kpMatMap M * kacPaljutkinDiag a = 0 := by
  ext <;> simp

private lemma kpBell_mul_diag_tmul (k a b : Fin 4) :
    kpBell k * (kacPaljutkinDiag a ⊗ₜ[ℂ] kacPaljutkinDiag b) = 0 := by
  simp only [kpBell_def, smul_mul_assoc, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul,
    kacPaljutkinMatUnit_mul_diag, TensorProduct.zero_tmul, Finset.sum_const_zero, smul_zero]

private lemma diag_tmul_mul_kpBell (a b k : Fin 4) :
    (kacPaljutkinDiag a ⊗ₜ[ℂ] kacPaljutkinDiag b) * kpBell k = 0 := by
  simp only [kpBell_def, mul_smul_comm, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul,
    kacPaljutkinDiag_mul_matUnit, TensorProduct.zero_tmul, Finset.sum_const_zero, smul_zero]

private lemma kpBell_mul_diag_kpMatMap (k b : Fin 4) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    kpBell k * (kacPaljutkinDiag b ⊗ₜ[ℂ] kpMatMap M) = 0 := by
  rw [kpBell_def, smul_mul_assoc, Finset.sum_mul]
  refine (smul_eq_zero_iff_right (by norm_num : (1 / 2 : ℂ) ≠ 0)).mpr
    (Finset.sum_eq_zero fun i _ ↦ ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Algebra.TensorProduct.tmul_mul_tmul, kacPaljutkinMatUnit_mul_diag, TensorProduct.zero_tmul]

private lemma kpBell_mul_kpMatMap_diag (k b : Fin 4) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    kpBell k * (kpMatMap M ⊗ₜ[ℂ] kacPaljutkinDiag b) = 0 := by
  rw [kpBell_def, smul_mul_assoc, Finset.sum_mul]
  refine (smul_eq_zero_iff_right (by norm_num : (1 / 2 : ℂ) ≠ 0)).mpr
    (Finset.sum_eq_zero fun i _ ↦ ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Algebra.TensorProduct.tmul_mul_tmul, ← kpMatMap_single,
    kpMatMap_mul_kacPaljutkinDiag, TensorProduct.tmul_zero]

private lemma diag_kpMatMap_mul_kpBell (b k : Fin 4) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (kacPaljutkinDiag b ⊗ₜ[ℂ] kpMatMap M) * kpBell k = 0 := by
  rw [kpBell_def, mul_smul_comm, Finset.mul_sum]
  refine (smul_eq_zero_iff_right (by norm_num : (1 / 2 : ℂ) ≠ 0)).mpr
    (Finset.sum_eq_zero fun i _ ↦ ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Algebra.TensorProduct.tmul_mul_tmul, kacPaljutkinDiag_mul_matUnit, TensorProduct.zero_tmul]

private lemma kpMatMap_diag_mul_kpBell (b k : Fin 4) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (kpMatMap M ⊗ₜ[ℂ] kacPaljutkinDiag b) * kpBell k = 0 := by
  rw [kpBell_def, mul_smul_comm, Finset.mul_sum]
  refine (smul_eq_zero_iff_right (by norm_num : (1 / 2 : ℂ) ≠ 0)).mpr
    (Finset.sum_eq_zero fun i _ ↦ ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Algebra.TensorProduct.tmul_mul_tmul, ← kpMatMap_single,
    kacPaljutkinDiag_mul_kpMatMap, TensorProduct.tmul_zero]

private lemma kpComul_diag_mul_diag (j k : Fin 4) :
    kpComul (kacPaljutkinDiag j * kacPaljutkinDiag k) =
      kpComul (kacPaljutkinDiag j) * kpComul (kacPaljutkinDiag k) := by
  rw [kpComul_diag j, kpComul_diag k, add_mul, mul_add, mul_add]
  have hcross1 : (∑ a : Fin 4, kacPaljutkinDiag a ⊗ₜ[ℂ] kacPaljutkinDiag (kpV4Mul a j)) *
      kpBell k = 0 := by
    rw [Finset.sum_mul]; simp_rw [diag_tmul_mul_kpBell]; simp
  have hcross2 : kpBell j * (∑ a : Fin 4, kacPaljutkinDiag a ⊗ₜ[ℂ] kacPaljutkinDiag (kpV4Mul a k)) =
      0 := by
    rw [Finset.mul_sum]; simp_rw [kpBell_mul_diag_tmul]; simp
  rw [hcross1, hcross2, add_zero, zero_add, kpBell_mul_kpBell]
  have hdiag : (∑ a : Fin 4, kacPaljutkinDiag a ⊗ₜ[ℂ] kacPaljutkinDiag (kpV4Mul a j)) *
      (∑ b : Fin 4, kacPaljutkinDiag b ⊗ₜ[ℂ] kacPaljutkinDiag (kpV4Mul b k)) =
      if j = k then ∑ a : Fin 4, kacPaljutkinDiag a ⊗ₜ[ℂ] kacPaljutkinDiag (kpV4Mul a j)
      else 0 := by
    simp only [Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul,
      kacPaljutkinDiag_mul]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [hb]
      · intro ha; exact False.elim (ha (Finset.mem_univ _))
    · simp only [hjk, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      split_ifs with h1 h2
      · rw [h1] at h2; exact False.elim (hjk ((kpV4Mul_cancel_left a j k).mp h2))
      · simp
      · simp
      · simp
  rw [hdiag, kacPaljutkinDiag_mul]
  by_cases hjk : j = k
  · subst hjk; simp [kpComul_diag]
  · simp [hjk]

private lemma kpComul_diag_mul_matUnit (k : Fin 4) (i j : Fin 2) :
    kpComul (kacPaljutkinDiag k * kacPaljutkinMatUnit i j) =
      kpComul (kacPaljutkinDiag k) * kpComul (kacPaljutkinMatUnit i j) := by
  rw [kacPaljutkinDiag_mul_matUnit, map_zero, kpComul_diag, kpComul_matUnit, add_mul]
  have h1 : (∑ a : Fin 4, kacPaljutkinDiag a ⊗ₜ[ℂ] kacPaljutkinDiag (kpV4Mul a k)) *
      (∑ b : Fin 4,
        (kacPaljutkinDiag b ⊗ₜ[ℂ] kpMatMap (kpAut (kpSwap12 b) (Matrix.single i j 1)) +
          kpMatMap (kpAut b (Matrix.single i j 1)) ⊗ₜ[ℂ] kacPaljutkinDiag b)) = 0 := by
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [mul_add, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      kacPaljutkinDiag_mul_kpMatMap, kacPaljutkinDiag_mul_kpMatMap,
      TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero]
  have h2 : kpBell k * (∑ b : Fin 4,
      (kacPaljutkinDiag b ⊗ₜ[ℂ] kpMatMap (kpAut (kpSwap12 b) (Matrix.single i j 1)) +
        kpMatMap (kpAut b (Matrix.single i j 1)) ⊗ₜ[ℂ] kacPaljutkinDiag b)) = 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [mul_add, kpBell_mul_diag_kpMatMap, kpBell_mul_kpMatMap_diag, add_zero]
  rw [h1, h2, add_zero]

private lemma kpComul_matUnit_mul_diag (i j : Fin 2) (k : Fin 4) :
    kpComul (kacPaljutkinMatUnit i j * kacPaljutkinDiag k) =
      kpComul (kacPaljutkinMatUnit i j) * kpComul (kacPaljutkinDiag k) := by
  rw [kacPaljutkinMatUnit_mul_diag, map_zero, kpComul_matUnit, kpComul_diag, mul_add]
  have h1 : (∑ b : Fin 4,
        (kacPaljutkinDiag b ⊗ₜ[ℂ] kpMatMap (kpAut (kpSwap12 b) (Matrix.single i j 1)) +
          kpMatMap (kpAut b (Matrix.single i j 1)) ⊗ₜ[ℂ] kacPaljutkinDiag b)) *
      (∑ a : Fin 4, kacPaljutkinDiag a ⊗ₜ[ℂ] kacPaljutkinDiag (kpV4Mul a k)) = 0 := by
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [add_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      kpMatMap_mul_kacPaljutkinDiag, kpMatMap_mul_kacPaljutkinDiag,
      TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero]
  have h2 : (∑ b : Fin 4,
        (kacPaljutkinDiag b ⊗ₜ[ℂ] kpMatMap (kpAut (kpSwap12 b) (Matrix.single i j 1)) +
          kpMatMap (kpAut b (Matrix.single i j 1)) ⊗ₜ[ℂ] kacPaljutkinDiag b)) * kpBell k = 0 := by
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [add_mul, diag_kpMatMap_mul_kpBell, kpMatMap_diag_mul_kpBell, add_zero]
  rw [h1, h2, add_zero]

private lemma kpComul_mat_mul (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    kpComul (kpMatMap M * kpMatMap N) = kpComul (kpMatMap M) * kpComul (kpMatMap N) := by
  rw [← map_mul, kpComul_mat, kpComul_mat, kpComul_mat, Finset.sum_mul]
  refine Eq.symm ?_
  calc (∑ a : Fin 4, (kacPaljutkinDiag a ⊗ₜ[ℂ] kpMatMap (kpAut (kpSwap12 a) M) +
        kpMatMap (kpAut a M) ⊗ₜ[ℂ] kacPaljutkinDiag a) *
      ∑ b : Fin 4, (kacPaljutkinDiag b ⊗ₜ[ℂ] kpMatMap (kpAut (kpSwap12 b) N) +
        kpMatMap (kpAut b N) ⊗ₜ[ℂ] kacPaljutkinDiag b))
      = ∑ a : Fin 4, ∑ b : Fin 4,
          ((kacPaljutkinDiag a * kacPaljutkinDiag b) ⊗ₜ[ℂ]
            (kpMatMap (kpAut (kpSwap12 a) M) * kpMatMap (kpAut (kpSwap12 b) N)) +
           (kpMatMap (kpAut a M) * kpMatMap (kpAut b N)) ⊗ₜ[ℂ]
            (kacPaljutkinDiag a * kacPaljutkinDiag b)) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          have h0l : kacPaljutkinDiag a * kpMatMap (kpAut b N) = 0 :=
            kacPaljutkinDiag_mul_kpMatMap a _
          have h0r : kpMatMap (kpAut a M) * kacPaljutkinDiag b = 0 :=
            kpMatMap_mul_kacPaljutkinDiag _ b
          have h0r' : kpMatMap (kpAut (kpSwap12 a) M) * kacPaljutkinDiag b = 0 :=
            kpMatMap_mul_kacPaljutkinDiag _ b
          simp [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, h0l, h0r, h0r']
    _ = ∑ a : Fin 4,
          (kacPaljutkinDiag a ⊗ₜ[ℂ] kpMatMap (kpAut (kpSwap12 a) (M * N)) +
            kpMatMap (kpAut a (M * N)) ⊗ₜ[ℂ] kacPaljutkinDiag a) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_eq_single a]
          · simp [kacPaljutkinDiag_mul, ← map_mul]
          · intro b _ hb; simp [kacPaljutkinDiag_mul, hb.symm]
          · intro ha; exact False.elim (ha (Finset.mem_univ _))

private lemma kpComul_matUnit_mul_matUnit (i j k l : Fin 2) :
    kpComul (kacPaljutkinMatUnit i j * kacPaljutkinMatUnit k l) =
      kpComul (kacPaljutkinMatUnit i j) * kpComul (kacPaljutkinMatUnit k l) := by
  simpa only [kpMatMap_single] using kpComul_mat_mul (Matrix.single i j 1) (Matrix.single k l 1)

instance instBialgebraKacPaljutkinAlg : Bialgebra ℂ KacPaljutkinAlg :=
  Bialgebra.mk' ℂ KacPaljutkinAlg (by rfl) (fun {_ _} ↦ by rfl)
    (by
      change kpComul 1 = 1 ⊗ₜ[ℂ] 1
      rw [← sum_kacPaljutkinDiag_add_matUnit, map_add, map_add, map_sum]
      simp_rw [kpComul_diag, kpComul_matUnit]
      have hdiag :
          (∑ x : Fin 4, ∑ a : Fin 4,
            kacPaljutkinDiag a ⊗ₜ[ℂ] kacPaljutkinDiag (kpV4Mul a x)) =
          (∑ a : Fin 4, kacPaljutkinDiag a) ⊗ₜ[ℂ] (∑ b : Fin 4, kacPaljutkinDiag b) := by
        rw [Finset.sum_comm, TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [TensorProduct.tmul_sum]
        exact Fintype.sum_equiv
          (Equiv.ofBijective (kpV4Mul a) (kpV4Mul_equiv_left a)) _ _ fun _ ↦ rfl
      have hcross1 :
          (∑ a : Fin 4,
            (kacPaljutkinDiag a ⊗ₜ[ℂ] kpMatMap (kpAut (kpSwap12 a) (Matrix.single 0 0 1)) +
              kpMatMap (kpAut a (Matrix.single 0 0 1)) ⊗ₜ[ℂ] kacPaljutkinDiag a)) +
          ∑ a : Fin 4,
            (kacPaljutkinDiag a ⊗ₜ[ℂ] kpMatMap (kpAut (kpSwap12 a) (Matrix.single 1 1 1)) +
              kpMatMap (kpAut a (Matrix.single 1 1 1)) ⊗ₜ[ℂ] kacPaljutkinDiag a) =
          (∑ a : Fin 4, kacPaljutkinDiag a) ⊗ₜ[ℂ]
            (kacPaljutkinMatUnit 0 0 + kacPaljutkinMatUnit 1 1) +
          (kacPaljutkinMatUnit 0 0 + kacPaljutkinMatUnit 1 1) ⊗ₜ[ℂ]
            (∑ a : Fin 4, kacPaljutkinDiag a) := by
        rw [← Finset.sum_add_distrib, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have h1 : ∀ b : Fin 4,
            kpMatMap (kpAut b (Matrix.single 0 0 1)) + kpMatMap (kpAut b (Matrix.single 1 1 1)) =
            kacPaljutkinMatUnit 0 0 + kacPaljutkinMatUnit 1 1 := fun b ↦ by
          have hI :
              Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) +
                Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ) =
              (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
            ext p q; fin_cases p <;> fin_cases q <;> simp [Matrix.single]
          rw [← map_add kpMatMap, ← map_add (kpAut b), hI, map_one]
          apply KacPaljutkinAlg.ext
          · ext; simp
          · ext p q; fin_cases p <;> fin_cases q <;> simp [Matrix.single]
        calc (kacPaljutkinDiag a ⊗ₜ[ℂ] kpMatMap (kpAut (kpSwap12 a) (Matrix.single 0 0 1)) +
              kpMatMap (kpAut a (Matrix.single 0 0 1)) ⊗ₜ[ℂ] kacPaljutkinDiag a) +
            (kacPaljutkinDiag a ⊗ₜ[ℂ] kpMatMap (kpAut (kpSwap12 a) (Matrix.single 1 1 1)) +
              kpMatMap (kpAut a (Matrix.single 1 1 1)) ⊗ₜ[ℂ] kacPaljutkinDiag a)
            = kacPaljutkinDiag a ⊗ₜ[ℂ] (kpMatMap (kpAut (kpSwap12 a) (Matrix.single 0 0 1)) +
                kpMatMap (kpAut (kpSwap12 a) (Matrix.single 1 1 1))) +
              (kpMatMap (kpAut a (Matrix.single 0 0 1)) +
                kpMatMap (kpAut a (Matrix.single 1 1 1))) ⊗ₜ[ℂ] kacPaljutkinDiag a := by
              simp only [TensorProduct.tmul_add, TensorProduct.add_tmul]
              abel
          _ = kacPaljutkinDiag a ⊗ₜ[ℂ] (kacPaljutkinMatUnit 0 0 + kacPaljutkinMatUnit 1 1) +
              (kacPaljutkinMatUnit 0 0 + kacPaljutkinMatUnit 1 1) ⊗ₜ[ℂ] kacPaljutkinDiag a := by
              rw [h1 (kpSwap12 a), h1 a]
      rw [Finset.sum_add_distrib, hdiag, sum_kpBell_eq_matOne, add_assoc, hcross1]
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, add_assoc]
      abel)
    (fun {x y} ↦ by
      change kpComul (x * y) = kpComul x * kpComul y
      let dx := ∑ k : Fin 4, x.diag k • kacPaljutkinDiag k
      let mx := ∑ i : Fin 2, ∑ j : Fin 2, x.mat i j • kacPaljutkinMatUnit i j
      let dy := ∑ k : Fin 4, y.diag k • kacPaljutkinDiag k
      let my := ∑ i : Fin 2, ∑ j : Fin 2, y.mat i j • kacPaljutkinMatUnit i j
      have hx : x = dx + mx := kacPaljutkinAlg_eq_sum x
      have hy : y = dy + my := kacPaljutkinAlg_eq_sum y
      have hdd : kpComul (dx * dy) = kpComul dx * kpComul dy := by
        simp only [dx, dy, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
          map_sum, map_smul, kpComul_diag_mul_diag]
      have hdm : kpComul (dx * my) = kpComul dx * kpComul my := by
        simp only [dx, my, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
          map_sum, map_smul, kpComul_diag_mul_matUnit]
      have hmd : kpComul (mx * dy) = kpComul mx * kpComul dy := by
        simp only [mx, dy, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
          map_sum, map_smul, kpComul_matUnit_mul_diag]
      have hmm : kpComul (mx * my) = kpComul mx * kpComul my := by
        simp only [mx, my, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
          map_sum, map_smul, kpComul_matUnit_mul_matUnit]
      rw [hx, hy, add_mul, mul_add, mul_add, map_add, map_add, map_add,
        hdd, hdm, hmd, hmm, map_add, map_add, add_mul, mul_add, mul_add, add_assoc])

private lemma kpAntipode_matUnit (i j : Fin 2) :
    kpAntipode (kacPaljutkinMatUnit i j) = kacPaljutkinMatUnit j i := by
  apply KacPaljutkinAlg.ext
  · simp [kpAntipode_diag, kacPaljutkinMatUnit_diag]
  · simp [kpAntipode_mat, kacPaljutkinMatUnit_mat, Matrix.transpose_single]

private lemma kpAntipode_diag_eq (a : Fin 4) :
    kpAntipode (kacPaljutkinDiag a) = kacPaljutkinDiag a :=
  KacPaljutkinAlg.ext (kpAntipode_diag _) (by simp [kpAntipode_mat])

private lemma kpAntipode_kpMatMap (M : Matrix (Fin 2) (Fin 2) ℂ) :
    kpAntipode (kpMatMap M) = kpMatMap M.transpose :=
  KacPaljutkinAlg.ext (by simp [kpAntipode_diag]) (by simp [kpAntipode_mat])

private lemma kpAntipode_kpPauli (a : Fin 4) :
    kpAntipode (kpMatMap (kpPauli a)) =
      if a = 2 then -kpMatMap (kpPauli 2) else kpMatMap (kpPauli a) := by
  split_ifs with ha
  · subst ha; apply KacPaljutkinAlg.ext <;> simp [kpPauli_transpose]
  · apply KacPaljutkinAlg.ext <;> simp [kpPauli_transpose, ha]

private lemma kpAntipode_kpBell_rTensor (k : Fin 4) :
    (LinearMap.mul' ℂ KacPaljutkinAlg)
      ((LinearMap.rTensor KacPaljutkinAlg kpAntipode) (kpBell k)) =
      if k = 0 then kacPaljutkinMatUnit 0 0 + kacPaljutkinMatUnit 1 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceIte, kpBell_eq_zero, map_smul, map_add, LinearMap.rTensor_tmul,
      kpAntipode_matUnit, LinearMap.mul'_apply, kacPaljutkinMatUnit_mul]
    have h2sum :
        kacPaljutkinMatUnit 0 0 + kacPaljutkinMatUnit 1 1 +
          kacPaljutkinMatUnit 0 0 + kacPaljutkinMatUnit 1 1 =
        (2 : ℂ) • (kacPaljutkinMatUnit 0 0 + kacPaljutkinMatUnit 1 1) := by
      rw [two_smul]; abel
    rw [h2sum, smul_smul]; norm_num
  · simp only [hk, ↓reduceIte]
    have hp_mul (a b : Fin 4) :
        kpMatMap (kpPauli a) * kpMatMap (kpPauli b) = kpMatMap (kpPauli a * kpPauli b) :=
      (map_mul kpMatMap _ _).symm
    have hp12 : kpMatMap (kpPauli 1 * kpPauli 2 + kpPauli 2 * kpPauli 1) = 0 := by
      rw [kpPauli_anti_comm_one_two, map_zero]
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
    rcases hk' with rfl | rfl | rfl | rfl
    · exact False.elim (hk rfl)
    · simp only [kpBell_pauli_val, map_smul, map_add, map_sub, LinearMap.rTensor_tmul,
        kpAntipode_kpPauli, Fin.reduceEq, ↓reduceIte, map_neg, TensorProduct.neg_tmul,
        LinearMap.mul'_apply, hp_mul, kpPauli_mul_self]
      rw [smul_eq_zero_iff_right (by norm_num : (1 / 4 : ℂ) ≠ 0)]
      calc kpMatMap 1 - kpMatMap (kpPauli 1 * kpPauli 2) +
            -kpMatMap (kpPauli 2 * kpPauli 1) - kpMatMap 1
          = -kpMatMap (kpPauli 1 * kpPauli 2 + kpPauli 2 * kpPauli 1) := by
              rw [map_add]; abel
        _ = 0 := by rw [hp12, neg_zero]
    · simp only [kpBell_pauli_val, map_smul, map_add, map_sub, LinearMap.rTensor_tmul,
        kpAntipode_kpPauli, Fin.reduceEq, ↓reduceIte, map_neg, TensorProduct.neg_tmul,
        LinearMap.mul'_apply, hp_mul, kpPauli_mul_self]
      rw [smul_eq_zero_iff_right (by norm_num : (1 / 4 : ℂ) ≠ 0)]
      calc kpMatMap 1 + kpMatMap (kpPauli 1 * kpPauli 2) -
            -kpMatMap (kpPauli 2 * kpPauli 1) - kpMatMap 1
          = kpMatMap (kpPauli 1 * kpPauli 2 + kpPauli 2 * kpPauli 1) := by
              rw [map_add]; abel
        _ = 0 := hp12
    · simp only [kpBell_pauli_val, map_smul, map_add, map_sub, LinearMap.rTensor_tmul,
        kpAntipode_kpPauli, Fin.reduceEq, ↓reduceIte, map_neg, TensorProduct.neg_tmul,
        LinearMap.mul'_apply, hp_mul, kpPauli_mul_self]
      rw [smul_eq_zero_iff_right (by norm_num : (1 / 4 : ℂ) ≠ 0)]
      abel

private lemma kpAntipode_kpBell_lTensor (k : Fin 4) :
    (LinearMap.mul' ℂ KacPaljutkinAlg)
      ((LinearMap.lTensor KacPaljutkinAlg kpAntipode) (kpBell k)) =
      if k = 0 then kacPaljutkinMatUnit 0 0 + kacPaljutkinMatUnit 1 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceIte, kpBell_eq_zero, map_smul, map_add, LinearMap.lTensor_tmul,
      kpAntipode_matUnit, LinearMap.mul'_apply, kacPaljutkinMatUnit_mul]
    have h2sum :
        kacPaljutkinMatUnit 0 0 + kacPaljutkinMatUnit 0 0 +
          kacPaljutkinMatUnit 1 1 + kacPaljutkinMatUnit 1 1 =
        (2 : ℂ) • (kacPaljutkinMatUnit 0 0 + kacPaljutkinMatUnit 1 1) := by
      rw [two_smul]; abel
    rw [h2sum, smul_smul]; norm_num
  · simp only [hk, ↓reduceIte]
    have hp_mul (a b : Fin 4) :
        kpMatMap (kpPauli a) * kpMatMap (kpPauli b) = kpMatMap (kpPauli a * kpPauli b) :=
      (map_mul kpMatMap _ _).symm
    have hp12 : kpMatMap (kpPauli 1 * kpPauli 2 + kpPauli 2 * kpPauli 1) = 0 := by
      rw [kpPauli_anti_comm_one_two, map_zero]
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
    rcases hk' with rfl | rfl | rfl | rfl
    · exact False.elim (hk rfl)
    · simp only [kpBell_pauli_val, map_smul, map_add, map_sub, LinearMap.lTensor_tmul,
        kpAntipode_kpPauli, Fin.reduceEq, ↓reduceIte, map_neg, TensorProduct.tmul_neg,
        LinearMap.mul'_apply, hp_mul, kpPauli_mul_self]
      rw [smul_eq_zero_iff_right (by norm_num : (1 / 4 : ℂ) ≠ 0)]
      calc kpMatMap 1 - -kpMatMap (kpPauli 1 * kpPauli 2) +
            kpMatMap (kpPauli 2 * kpPauli 1) - kpMatMap 1
          = kpMatMap (kpPauli 1 * kpPauli 2 + kpPauli 2 * kpPauli 1) := by
              rw [map_add]; abel
        _ = 0 := hp12
    · simp only [kpBell_pauli_val, map_smul, map_add, map_sub, LinearMap.lTensor_tmul,
        kpAntipode_kpPauli, Fin.reduceEq, ↓reduceIte, map_neg, TensorProduct.tmul_neg,
        LinearMap.mul'_apply, hp_mul, kpPauli_mul_self]
      rw [smul_eq_zero_iff_right (by norm_num : (1 / 4 : ℂ) ≠ 0)]
      calc kpMatMap 1 + -kpMatMap (kpPauli 1 * kpPauli 2) -
            kpMatMap (kpPauli 2 * kpPauli 1) - kpMatMap 1
          = -kpMatMap (kpPauli 1 * kpPauli 2 + kpPauli 2 * kpPauli 1) := by
              rw [map_add]; abel
        _ = 0 := by rw [hp12, neg_zero]
    · simp only [kpBell_pauli_val, map_smul, map_add, map_sub, LinearMap.lTensor_tmul,
        kpAntipode_kpPauli, Fin.reduceEq, ↓reduceIte, map_neg, TensorProduct.tmul_neg,
        LinearMap.mul'_apply, hp_mul, kpPauli_mul_self]
      rw [smul_eq_zero_iff_right (by norm_num : (1 / 4 : ℂ) ≠ 0)]
      abel

private lemma kpAntipode_rTensor_comul :
    LinearMap.mul' ℂ KacPaljutkinAlg ∘ₗ
      LinearMap.rTensor KacPaljutkinAlg kpAntipode ∘ₗ Coalgebra.comul =
      Algebra.linearMap ℂ KacPaljutkinAlg ∘ₗ Coalgebra.counit := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one,
    counit_kacPaljutkinAlg_apply, comul_kacPaljutkinAlg_apply]
  conv_lhs => rw [kacPaljutkinAlg_eq_sum x]
  simp only [map_add, map_sum, map_smul]
  have hdiag (k : Fin 4) :
      LinearMap.mul' ℂ KacPaljutkinAlg
        (LinearMap.rTensor KacPaljutkinAlg kpAntipode (kpComul (kacPaljutkinDiag k))) =
        kpCounit (kacPaljutkinDiag k) • 1 := by
    rw [kpComul_diag, map_add, map_add, map_sum, map_sum]
    have h1 : (∑ a : Fin 4,
        (LinearMap.mul' ℂ KacPaljutkinAlg)
          ((LinearMap.rTensor KacPaljutkinAlg kpAntipode)
            (kacPaljutkinDiag a ⊗ₜ[ℂ] kacPaljutkinDiag (kpV4Mul a k)))) =
        if k = 0 then ∑ a : Fin 4, kacPaljutkinDiag a else 0 := by
      simp only [LinearMap.rTensor_tmul, LinearMap.mul'_apply]
      simp_rw [kpAntipode_diag_eq, kacPaljutkinDiag_mul]
      by_cases hk : k = 0
      · subst hk; simp [kpV4Mul_zero_right]
      · simp only [hk, ↓reduceIte]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        have hne : a ≠ kpV4Mul a k := fun heq ↦ hk <| by
          have := congrArg (kpV4Mul a) heq
          simpa [← kpV4Mul_assoc, kpV4Mul_self, kpV4Mul_zero_left] using this.symm
        simp [hne]
    rw [h1, kpAntipode_kpBell_rTensor]
    by_cases hk : k = 0
    · subst hk
      simp [kpCounit_apply, kacPaljutkinDiag_diag, ← sum_kacPaljutkinDiag_add_matUnit, add_assoc]
    · simp [kpCounit_apply, kacPaljutkinDiag_diag, hk]
  have hmat (i j : Fin 2) :
      LinearMap.mul' ℂ KacPaljutkinAlg
        (LinearMap.rTensor KacPaljutkinAlg kpAntipode (kpComul (kacPaljutkinMatUnit i j))) =
        kpCounit (kacPaljutkinMatUnit i j) • 1 := by
    rw [kpComul_matUnit, map_sum, map_sum]
    have hz : (∑ a : Fin 4, (LinearMap.mul' ℂ KacPaljutkinAlg)
        ((LinearMap.rTensor KacPaljutkinAlg kpAntipode)
          (kacPaljutkinDiag a ⊗ₜ[ℂ] kpMatMap (kpAut (kpSwap12 a) (Matrix.single i j 1)) +
            kpMatMap (kpAut a (Matrix.single i j 1)) ⊗ₜ[ℂ] kacPaljutkinDiag a))) = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      simp only [map_add, LinearMap.rTensor_tmul, LinearMap.mul'_apply]
      have ha : kpAntipode (kacPaljutkinDiag a) *
          kpMatMap (kpAut (kpSwap12 a) (Matrix.single i j 1)) = 0 := by
        rw [kpAntipode_diag_eq]
        exact kacPaljutkinDiag_mul_kpMatMap a _
      have hb : kpAntipode (kpMatMap (kpAut a (Matrix.single i j 1))) * kacPaljutkinDiag a = 0 := by
        rw [kpAntipode_kpMatMap]
        exact kpMatMap_mul_kacPaljutkinDiag _ a
      rw [ha, hb, add_zero]
    rw [hz]; simp [kpCounit_apply, kacPaljutkinMatUnit_diag]
  simp_rw [hdiag, hmat]
  simp only [← smul_assoc, smul_eq_mul, ← Finset.sum_smul, ← add_smul]
  simp [kpCounit_apply, kacPaljutkinDiag_diag, kacPaljutkinMatUnit_diag, Fin.sum_univ_four]

private lemma kpAntipode_lTensor_comul :
    LinearMap.mul' ℂ KacPaljutkinAlg ∘ₗ
      LinearMap.lTensor KacPaljutkinAlg kpAntipode ∘ₗ Coalgebra.comul =
      Algebra.linearMap ℂ KacPaljutkinAlg ∘ₗ Coalgebra.counit := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one,
    counit_kacPaljutkinAlg_apply, comul_kacPaljutkinAlg_apply]
  conv_lhs => rw [kacPaljutkinAlg_eq_sum x]
  simp only [map_add, map_sum, map_smul]
  have hdiag (k : Fin 4) :
      LinearMap.mul' ℂ KacPaljutkinAlg
        (LinearMap.lTensor KacPaljutkinAlg kpAntipode (kpComul (kacPaljutkinDiag k))) =
        kpCounit (kacPaljutkinDiag k) • 1 := by
    rw [kpComul_diag, map_add, map_add, map_sum, map_sum]
    have h1 : (∑ a : Fin 4,
        (LinearMap.mul' ℂ KacPaljutkinAlg)
          ((LinearMap.lTensor KacPaljutkinAlg kpAntipode)
            (kacPaljutkinDiag a ⊗ₜ[ℂ] kacPaljutkinDiag (kpV4Mul a k)))) =
        if k = 0 then ∑ a : Fin 4, kacPaljutkinDiag a else 0 := by
      simp only [LinearMap.lTensor_tmul, LinearMap.mul'_apply]
      simp_rw [kpAntipode_diag_eq, kacPaljutkinDiag_mul]
      by_cases hk : k = 0
      · subst hk; simp [kpV4Mul_zero_right]
      · simp only [hk, ↓reduceIte]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        have hne : a ≠ kpV4Mul a k := fun heq ↦ hk <| by
          have := congrArg (kpV4Mul a) heq
          simpa [← kpV4Mul_assoc, kpV4Mul_self, kpV4Mul_zero_left] using this.symm
        simp [hne]
    rw [h1, kpAntipode_kpBell_lTensor]
    by_cases hk : k = 0
    · subst hk
      simp [kpCounit_apply, kacPaljutkinDiag_diag, ← sum_kacPaljutkinDiag_add_matUnit, add_assoc]
    · simp [kpCounit_apply, kacPaljutkinDiag_diag, hk]
  have hmat (i j : Fin 2) :
      LinearMap.mul' ℂ KacPaljutkinAlg
        (LinearMap.lTensor KacPaljutkinAlg kpAntipode (kpComul (kacPaljutkinMatUnit i j))) =
        kpCounit (kacPaljutkinMatUnit i j) • 1 := by
    rw [kpComul_matUnit, map_sum, map_sum]
    have hz : (∑ a : Fin 4, (LinearMap.mul' ℂ KacPaljutkinAlg)
        ((LinearMap.lTensor KacPaljutkinAlg kpAntipode)
          (kacPaljutkinDiag a ⊗ₜ[ℂ] kpMatMap (kpAut (kpSwap12 a) (Matrix.single i j 1)) +
            kpMatMap (kpAut a (Matrix.single i j 1)) ⊗ₜ[ℂ] kacPaljutkinDiag a))) = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      simp only [map_add, LinearMap.lTensor_tmul, LinearMap.mul'_apply]
      have ha : kacPaljutkinDiag a *
          kpAntipode (kpMatMap (kpAut (kpSwap12 a) (Matrix.single i j 1))) = 0 := by
        rw [kpAntipode_kpMatMap]
        exact kacPaljutkinDiag_mul_kpMatMap a _
      have hb : kpMatMap (kpAut a (Matrix.single i j 1)) * kpAntipode (kacPaljutkinDiag a) = 0 := by
        rw [kpAntipode_diag_eq]
        exact kpMatMap_mul_kacPaljutkinDiag _ a
      rw [ha, hb, add_zero]
    rw [hz]; simp [kpCounit_apply, kacPaljutkinMatUnit_diag]
  simp_rw [hdiag, hmat]
  simp only [← smul_assoc, smul_eq_mul, ← Finset.sum_smul, ← add_smul]
  simp [kpCounit_apply, kacPaljutkinDiag_diag, kacPaljutkinMatUnit_diag, Fin.sum_univ_four]

instance instHopfAlgebraKacPaljutkinAlg : HopfAlgebra ℂ KacPaljutkinAlg where
  __ := instBialgebraKacPaljutkinAlg
  antipode := kpAntipode
  mul_antipode_rTensor_comul := by exact kpAntipode_rTensor_comul
  mul_antipode_lTensor_comul := by exact kpAntipode_lTensor_comul

instance instStarCoalgebraKacPaljutkinAlg : TauCeti.StarCoalgebra ℂ KacPaljutkinAlg where
  comul_star x := by
    change kpComul (star x) = star (kpComul x)
    conv_lhs => rw [kacPaljutkinAlg_eq_sum x]
    conv_rhs => rw [kacPaljutkinAlg_eq_sum x]
    simp only [star_add, star_sum, star_smul, kacPaljutkinDiag_star, map_add, map_sum, map_smul]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun k _ ↦ congrArg (star (x.diag k) • ·) ?_
      rw [kpComul_diag, star_add, star_sum, kpBell_star]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ ↦ ?_) rfl
      rw [TensorProduct.star_tmul, kacPaljutkinDiag_star, kacPaljutkinDiag_star]
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        congrArg (star (x.mat i j) • ·) ?_
      rw [kacPaljutkinMatUnit_star, kpComul_matUnit, kpComul_matUnit, star_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hs : star (Matrix.single i j (1 : ℂ)) = Matrix.single j i (1 : ℂ) := by
        ext p q; fin_cases i <;> fin_cases j <;> fin_cases p <;> fin_cases q <;>
          simp [Matrix.single]
      rw [star_add, TensorProduct.star_tmul, TensorProduct.star_tmul, kacPaljutkinDiag_star]
      simp_rw [← map_star kpMatMap, ← map_star (kpAut _), hs]

/-- Canonical faithful unital $*$-representation of `KacPaljutkinAlg` into
$(\mathbb{C}^4) \times \mathcal{B}(\mathbb{C}^2)$. -/
def kacPaljutkinToProdStarAlgHom :
    KacPaljutkinAlg →⋆ₐ[ℂ]
      ((Fin 4 → ℂ) × (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) where
  toFun x := (x.diag, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) x.mat)
  map_one' := Prod.ext rfl (map_one (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)))
  map_mul' _ _ := Prod.ext rfl (map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)) _ _)
  map_zero' := Prod.ext rfl (map_zero (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)))
  map_add' _ _ := Prod.ext rfl (map_add (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)) _ _)
  commutes' c :=
    Prod.ext rfl (by simp [Algebra.algebraMap_eq_smul_one, map_smul, map_one])
  map_star' x := Prod.ext rfl (map_star (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)) x.mat)

theorem kacPaljutkinToProdStarAlgHom_injective :
    Function.Injective kacPaljutkinToProdStarAlgHom := fun _ _ h ↦
  KacPaljutkinAlg.ext (congrArg Prod.fst h)
    ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)).injective (congrArg Prod.snd h))

instance instNormedRingKacPaljutkinAlg : NormedRing KacPaljutkinAlg where
  dist x y := dist (kacPaljutkinToProdStarAlgHom x) (kacPaljutkinToProdStarAlgHom y)
  dist_self x := dist_self (kacPaljutkinToProdStarAlgHom x)
  dist_comm x y := dist_comm (kacPaljutkinToProdStarAlgHom x) (kacPaljutkinToProdStarAlgHom y)
  dist_triangle x y z :=
    dist_triangle (kacPaljutkinToProdStarAlgHom x) (kacPaljutkinToProdStarAlgHom y)
      (kacPaljutkinToProdStarAlgHom z)
  edist_dist x y :=
    edist_dist (kacPaljutkinToProdStarAlgHom x) (kacPaljutkinToProdStarAlgHom y)
  eq_of_dist_eq_zero h := kacPaljutkinToProdStarAlgHom_injective (eq_of_dist_eq_zero h)
  norm x := ‖kacPaljutkinToProdStarAlgHom x‖
  dist_eq x y := by
    rw [dist_eq_norm_neg_add, ← map_neg, ← map_add]
  norm_mul_le x y := by
    change ‖kacPaljutkinToProdStarAlgHom (x * y)‖ ≤
      ‖kacPaljutkinToProdStarAlgHom x‖ * ‖kacPaljutkinToProdStarAlgHom y‖
    rw [map_mul]
    exact norm_mul_le _ _

instance instNormedAlgebraKacPaljutkinAlg : NormedAlgebra ℂ KacPaljutkinAlg where
  norm_smul_le c x := by
    change ‖kacPaljutkinToProdStarAlgHom (c • x)‖ ≤ ‖c‖ * ‖kacPaljutkinToProdStarAlgHom x‖
    rw [map_smul]
    exact norm_smul_le c _

instance instCStarRingKacPaljutkinAlg : CStarRing KacPaljutkinAlg where
  norm_mul_self_le a := by
    change ‖kacPaljutkinToProdStarAlgHom a‖ * ‖kacPaljutkinToProdStarAlgHom a‖ ≤
      ‖kacPaljutkinToProdStarAlgHom (star a * a)‖
    rw [map_mul, map_star]
    exact CStarRing.norm_mul_self_le (x := kacPaljutkinToProdStarAlgHom a)

instance instFiniteDimensionalKacPaljutkinAlg : FiniteDimensional ℂ KacPaljutkinAlg :=
  Module.Finite.of_injective kacPaljutkinToProdStarAlgHom.toLinearMap
    kacPaljutkinToProdStarAlgHom_injective

instance instCompleteSpaceKacPaljutkinAlg : CompleteSpace KacPaljutkinAlg :=
  FiniteDimensional.completeSpace ℂ KacPaljutkinAlg

instance instCStarAlgebraKacPaljutkinAlg : CStarAlgebra KacPaljutkinAlg where

instance instPartialOrderKacPaljutkinAlg : PartialOrder KacPaljutkinAlg :=
  CStarAlgebra.spectralOrder KacPaljutkinAlg

instance instStarOrderedRingKacPaljutkinAlg : StarOrderedRing KacPaljutkinAlg :=
  CStarAlgebra.spectralOrderedRing KacPaljutkinAlg

instance instCStarHopfAlgebraKacPaljutkinAlg : CStarHopfAlgebra KacPaljutkinAlg where

end KacPaljutkinHopfAlgebra

end Papers.arxiv_2004_01234
