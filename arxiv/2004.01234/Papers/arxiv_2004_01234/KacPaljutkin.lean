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

public import Papers.arxiv_2004_01234.Defs
public import Papers.arxiv_2004_01234.Irreducibility
public import Papers.arxiv_2004_01234.KacPaljutkinAlg
public import Papers.arxiv_2004_01234.KacPaljutkinHopf
public import Papers.arxiv_2004_01234.Z2GradedPureStates

/-!
# Pal's Idempotents and Pure-State Walks on the Kac--Paljutkin Quantum Group $\mathfrak{G}_0$

This module formalizes the Haar state, Pal's non-subgroup idempotent states $\phi_6, \phi_7$
(Section 3.1.2, `main.tex:383-392`), subgroup maximality above $\phi_6$ (supporting structural
extension), genuine non-cocommutativity and distinction from $\mathbb{C}[D_4]$ via group-like
projections, and $\mathbb{Z}_2$-graded pure-state non-ergodicity (Section 5.1,
`main.tex:741-747`) on the 8-dimensional Kac--Paljutkin quantum group $\mathfrak{G}_0$ of
J. P. McCarthy, *"The Ergodic Theorem for Random Walks on Finite Quantum Groups"*,
`arXiv:2004.01234v2` (Comm. Algebra 49:9, 2021, 3850--3871), under standard Lean axioms.

In `KacPaljutkinAlg`, the matrix block $M_2(\mathbb{C})$ is realized in the Klein-4 Pauli
eigenbasis where Pal's rank-one projections take the form
$\frac{1}{2}(E_{11} \pm E_{12} \pm E_{21} + E_{22})$; conjugation by the $2 \times 2$ Hadamard
unitary carries `kacPaljutkinP6` and `kacPaljutkinP7` directly to the diagonal-block expressions
$p_{\phi_6} = \eta + e_4 + E_{11}$ and $p_{\phi_7} = \eta + e_4 + E_{22}$ displayed in
`main.tex:388-389`.

## Main declarations

- `Papers.arxiv_2004_01234.haarState_kacPaljutkinAlg`,
  `Papers.arxiv_2004_01234.haarProjection_kacPaljutkinAlg`: explicit Haar state and Haar
  projection $\eta$ of $\mathfrak{G}_0$.
- `Papers.arxiv_2004_01234.kacPaljutkinP6`, `Papers.arxiv_2004_01234.kacPaljutkinP7`,
  `Papers.arxiv_2004_01234.isGroupLikeProj_kacPaljutkinP6`,
  `Papers.arxiv_2004_01234.isGroupLikeProj_kacPaljutkinP7`,
  `Papers.arxiv_2004_01234.kacPaljutkinP6_props`,
  `Papers.arxiv_2004_01234.kacPaljutkinP7_props`: Pal's two non-subgroup group-like projections
  and idempotent states $\phi_6, \phi_7$.
- `Papers.arxiv_2004_01234.kacPaljutkin_only_whole_subgroup_above_p6`,
  `Papers.arxiv_2004_01234.kacPaljutkin_only_whole_quantumSubgroup_above_p6`: proof that the only
  quantum subgroup larger than the quasi-subgroup $\phi_6$ is the whole quantum group
  $\mathfrak{G}_0$.
- `Papers.arxiv_2004_01234.kacPaljutkinAlg_noncocommutative`,
  `Papers.arxiv_2004_01234.not_isGroupLikeProj_cocomm_witness`: genuine non-cocommutativity of
  $\mathfrak{G}_0$ and failure of the mixed $\mathbb{C}[D_4]$-style projection
  $e_0 + e_1 + E_{00}$ to be group-like.
- `Papers.arxiv_2004_01234.kacPaljutkinProjA`, `Papers.arxiv_2004_01234.kacPaljutkinProjB`,
  `Papers.arxiv_2004_01234.isZ2GradedCStarHopfSplit_kacPaljutkin`,
  `Papers.arxiv_2004_01234.kacPaljutkin_noncommutative_and_corners`,
  `Papers.arxiv_2004_01234.not_isErgodicWalk_of_mem_extremePoints_kacPaljutkin`:
  $\mathbb{Z}_2$-graded split and pure-state non-ergodicity on $\mathfrak{G}_0$
  (`main.tex:741-747`).

## Source correspondence

- `main.tex` (`arXiv:2004.01234v2`):
  - §3.1.2 (`main.tex:383-392`): `haarState_kacPaljutkinAlg`, `haarProjection_kacPaljutkinAlg`,
    `isGroupLikeProj_kacPaljutkinP6`, `isGroupLikeProj_kacPaljutkinP7`, `kacPaljutkinP6_props`,
    `kacPaljutkinP7_props`, plus structural extensions
    `kacPaljutkin_only_whole_subgroup_above_p6`,
    `kacPaljutkin_only_whole_quantumSubgroup_above_p6`, `kacPaljutkinAlg_noncocommutative`,
    `not_isGroupLikeProj_cocomm_witness`.
  - §5.1 (`main.tex:741-747`, Eq. (13)): `kacPaljutkinProjA`, `kacPaljutkinProjB`,
    `isZ2GradedCStarHopfSplit_kacPaljutkin`, `kacPaljutkin_noncommutative_and_corners`,
    `not_isErgodicWalk_of_mem_extremePoints_kacPaljutkin`.
-/

public section
noncomputable section

namespace Papers.arxiv_2004_01234

open Coalgebra Filter HopfAlgebra Topology
open scoped CStarAlgebra ComplexOrder TensorProduct

/-! ### Section 3.1.2: Haar State and Pal's Idempotents on $\mathfrak{G}_0$ -/

section HaarAndPalsIdempotents

private def kpHaarLinear : KacPaljutkinAlg →ₗ[ℂ] ℂ where
  toFun x := (1 / 8 : ℂ) * ((∑ k : Fin 4, x.diag k) + 2 * (x.mat 0 0 + x.mat 1 1))
  map_add' x y := by
    simp only [KacPaljutkinAlg.add_diag, Pi.add_apply, Finset.sum_add_distrib,
      KacPaljutkinAlg.add_mat, Matrix.add_apply]
    ring
  map_smul' c x := by
    simp only [KacPaljutkinAlg.smul_diag, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      KacPaljutkinAlg.smul_mat, Matrix.smul_apply, RingHom.id_apply]
    ring

/-- Explicit formula for the unique Haar state $\pi$ on `KacPaljutkinAlg`:
$\pi(x) = \frac{1}{8}(\sum_{k=0}^3 x_{\mathrm{diag}}(k) + 2(x_{00} + x_{11}))$. -/
theorem haarState_kacPaljutkinAlg (x : KacPaljutkinAlg) :
    CStarHopfAlgebra.haarState KacPaljutkinAlg x =
      (1 / 8 : ℂ) * ((∑ k : Fin 4, x.diag k) + 2 * (x.mat 0 0 + x.mat 1 1)) := by
  let φ : WeakDual ℂ KacPaljutkinAlg := StrongDual.toWeakDual kpHaarLinear.toContinuousLinearMap
  have h1 : φ 1 = 1 := by
    change kpHaarLinear 1 = 1
    simp [kpHaarLinear, Fin.sum_univ_four]; norm_num
  have hL : (WeakDual.toStrongDual φ : KacPaljutkinAlg →ₗ[ℂ] ℂ).IsLeftInvariantIntegral := by
    rw [LinearMap.isLeftInvariantIntegral_iff]
    intro a
    change (TensorProduct.rid ℂ KacPaljutkinAlg)
      (kpHaarLinear.lTensor KacPaljutkinAlg (Coalgebra.comul (R := ℂ) a)) =
      kpHaarLinear a • (1 : KacPaljutkinAlg)
    rw [comul_kacPaljutkinAlg_apply]
    conv_lhs => rw [kacPaljutkinAlg_eq_sum a]
    conv_rhs => rw [kacPaljutkinAlg_eq_sum a]
    simp only [map_add, map_sum, map_smul, add_smul, Finset.sum_smul, smul_assoc]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ congrArg (a.diag k • ·) ?_
      rw [kpComul_diag, map_add, map_add, map_sum, map_sum]
      have h1_diag :
          (∑ x : Fin 4, (TensorProduct.rid ℂ KacPaljutkinAlg)
            ((kpHaarLinear.lTensor KacPaljutkinAlg)
              (kacPaljutkinDiag x ⊗ₜ[ℂ] kacPaljutkinDiag (kpV4Mul x k)))) =
          (1 / 8 : ℂ) • ∑ x : Fin 4, kacPaljutkinDiag x := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
        have hv : kpHaarLinear (kacPaljutkinDiag (kpV4Mul x k)) = (1 / 8 : ℂ) := by
          simp [kpHaarLinear]
        rw [hv]
      have h2_bell :
          (TensorProduct.rid ℂ KacPaljutkinAlg)
            ((kpHaarLinear.lTensor KacPaljutkinAlg) (kpBell k)) =
          (1 / 8 : ℂ) • (kacPaljutkinMatUnit 0 0 + kacPaljutkinMatUnit 1 1) := by
        have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
        rcases hk with rfl | rfl | rfl | rfl
        · simp [kpBell_eq_zero, kpHaarLinear, Matrix.single, smul_smul]; norm_num
        · apply KacPaljutkinAlg.ext
          · ext; simp [kpBell_eq_one, kpHaarLinear]
          · ext p q
            fin_cases p <;> fin_cases q <;>
              simp [kpBell_eq_one, kpHaarLinear, Matrix.single] <;> norm_num
        · apply KacPaljutkinAlg.ext
          · ext; simp [kpBell_eq_two, kpHaarLinear]
          · ext p q
            fin_cases p <;> fin_cases q <;>
              simp [kpBell_eq_two, kpHaarLinear, Matrix.single] <;> norm_num
        · simp [kpBell_eq_three, kpHaarLinear, Matrix.single, smul_smul]; norm_num
      have hk_val : kpHaarLinear (kacPaljutkinDiag k) = (1 / 8 : ℂ) := by
        simp [kpHaarLinear]
      rw [h1_diag, h2_bell, ← smul_add, hk_val, ← sum_kacPaljutkinDiag_add_matUnit, add_assoc]
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        congrArg (a.mat i j • ·) ?_
      rw [kpComul_matUnit, map_sum, map_sum, Fin.sum_univ_four]
      simp only [map_add, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, kpSwap12_zero,
        kpSwap12_one, kpSwap12_two, kpSwap12_three, kpMatMap_kpAut_single]
      fin_cases i <;> fin_cases j <;> dsimp only
      all_goals
        change _ = kpHaarLinear _ • (1 : KacPaljutkinAlg)
        apply KacPaljutkinAlg.ext
        · ext k
          fin_cases k <;> simp [kpHaarLinear, Fin.sum_univ_four] <;> norm_num
        · ext p q
          fin_cases p <;> fin_cases q <;>
            simp [kpHaarLinear, Fin.sum_univ_four, Matrix.single] <;> norm_num
  have hpi := CStarHopfAlgebra.eq_haarState_of_isLeftInvariantIntegral h1 hL
  have hval := congrArg (fun f : WeakDual ℂ KacPaljutkinAlg ↦ f x) hpi.symm
  change CStarHopfAlgebra.haarState KacPaljutkinAlg x = kpHaarLinear x at hval
  exact hval

/-- Explicit identification of the Haar projection $\eta = e_1 \in F(\mathfrak{G}_0)$. -/
theorem haarProjection_kacPaljutkinAlg :
    CStarHopfAlgebra.haarProjection KacPaljutkinAlg = kacPaljutkinEta := by
  have hmem : kacPaljutkinEta ∈ TauCeti.leftIntegral ℂ KacPaljutkinAlg := by
    rw [TauCeti.mem_leftIntegral_iff]
    intro a
    apply KacPaljutkinAlg.ext
    · ext k
      rw [KacPaljutkinAlg.mul_diag, Pi.mul_apply, KacPaljutkinAlg.smul_diag, Pi.smul_apply,
        smul_eq_mul, counit_kacPaljutkinAlg_apply, kpCounit_apply, kacPaljutkinEta_def,
        kacPaljutkinDiag_diag]
      by_cases hk : k = 0
      · subst hk; rfl
      · simp [Pi.single_eq_of_ne hk]
    · ext i j
      rw [KacPaljutkinAlg.mul_mat, KacPaljutkinAlg.smul_mat, kacPaljutkinEta_def,
        kacPaljutkinDiag_mat, mul_zero, smul_zero, Matrix.zero_apply]
  have hc : Coalgebra.counit (R := ℂ) kacPaljutkinEta = 1 := by
    rw [counit_kacPaljutkinAlg_apply, kpCounit_apply, kacPaljutkinEta_def, kacPaljutkinDiag_diag]
    simp
  have heq := CStarHopfAlgebra.eq_counit_smul_haarProjection_of_mem_leftIntegral hmem
  rw [hc, one_smul] at heq
  exact heq.symm

/-- Pal's non-subgroup group-like projection
$p_{\phi_6} = \eta + e_4 + \frac{1}{2}(E_{11} + E_{12} + E_{21} + E_{22})$ in
`KacPaljutkinAlg` (unitarily equivalent via the $2 \times 2$ Hadamard basis change to
$\eta + e_4 + E_{11}$ in `main.tex:388`). -/
def kacPaljutkinP6 : KacPaljutkinAlg :=
  kacPaljutkinDiag 0 + kacPaljutkinDiag 3 +
    (1 / 2 : ℂ) • (kacPaljutkinMatUnit 0 0 + kacPaljutkinMatUnit 0 1 +
      kacPaljutkinMatUnit 1 0 + kacPaljutkinMatUnit 1 1)

/-- Pal's non-subgroup group-like projection
$p_{\phi_7} = \eta + e_4 + \frac{1}{2}(E_{11} - E_{12} - E_{21} + E_{22})$ in
`KacPaljutkinAlg` (unitarily equivalent via the $2 \times 2$ Hadamard basis change to
$\eta + e_4 + E_{22}$ in `main.tex:389`). -/
def kacPaljutkinP7 : KacPaljutkinAlg :=
  kacPaljutkinDiag 0 + kacPaljutkinDiag 3 +
    (1 / 2 : ℂ) • (kacPaljutkinMatUnit 0 0 - kacPaljutkinMatUnit 0 1 -
      kacPaljutkinMatUnit 1 0 + kacPaljutkinMatUnit 1 1)

private lemma isStarProjection_kacPaljutkinP6 : IsStarProjection kacPaljutkinP6 := by
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem]
    apply KacPaljutkinAlg.ext
    · ext k
      fin_cases k <;> simp [kacPaljutkinP6]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [kacPaljutkinP6, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single] <;>
        norm_num
  · rw [IsSelfAdjoint]
    apply KacPaljutkinAlg.ext
    · ext k
      fin_cases k <;> simp [kacPaljutkinP6]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [kacPaljutkinP6, Matrix.star_eq_conjTranspose, Matrix.single]

private lemma isStarProjection_kacPaljutkinP7 : IsStarProjection kacPaljutkinP7 := by
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem]
    apply KacPaljutkinAlg.ext
    · ext k
      fin_cases k <;> simp [kacPaljutkinP7]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [kacPaljutkinP7, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single] <;>
        norm_num
  · rw [IsSelfAdjoint]
    apply KacPaljutkinAlg.ext
    · ext k
      fin_cases k <;> simp [kacPaljutkinP7]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [kacPaljutkinP7, Matrix.star_eq_conjTranspose, Matrix.single]

private lemma kpMat_pPlus_aut (a : Fin 4) :
    kpMatMap (kpAut a ((1 / 2 : ℂ) • (Matrix.single 0 0 1 + Matrix.single 0 1 1 +
      Matrix.single 1 0 1 + Matrix.single 1 1 1))) =
      if a = 0 ∨ a = 3 then
        (1 / 2 : ℂ) • (kacPaljutkinMatUnit 0 0 + kacPaljutkinMatUnit 0 1 +
          kacPaljutkinMatUnit 1 0 + kacPaljutkinMatUnit 1 1)
      else
        (1 / 2 : ℂ) • (kacPaljutkinMatUnit 0 0 - kacPaljutkinMatUnit 0 1 -
          kacPaljutkinMatUnit 1 0 + kacPaljutkinMatUnit 1 1) := by
  have h03 : ∀ b : Fin 4,
      (if b = 0 ∨ b = 3 then
        (1 / 2 : ℂ) • (kacPaljutkinMatUnit 0 0 + kacPaljutkinMatUnit 0 1 +
          kacPaljutkinMatUnit 1 0 + kacPaljutkinMatUnit 1 1)
      else
        (1 / 2 : ℂ) • (kacPaljutkinMatUnit 0 0 - kacPaljutkinMatUnit 0 1 -
          kacPaljutkinMatUnit 1 0 + kacPaljutkinMatUnit 1 1)) =
      match b with
      | 0 => (1 / 2 : ℂ) • (kacPaljutkinMatUnit 0 0 + kacPaljutkinMatUnit 0 1 +
          kacPaljutkinMatUnit 1 0 + kacPaljutkinMatUnit 1 1)
      | 3 => (1 / 2 : ℂ) • (kacPaljutkinMatUnit 0 0 + kacPaljutkinMatUnit 0 1 +
          kacPaljutkinMatUnit 1 0 + kacPaljutkinMatUnit 1 1)
      | _ => (1 / 2 : ℂ) • (kacPaljutkinMatUnit 0 0 - kacPaljutkinMatUnit 0 1 -
          kacPaljutkinMatUnit 1 0 + kacPaljutkinMatUnit 1 1) := by
    intro b; fin_cases b <;> simp
  rw [h03]
  fin_cases a <;> dsimp only <;>
    simp only [map_smul, map_add, kpMatMap_kpAut_single] <;>
    apply KacPaljutkinAlg.ext
  all_goals
    first
    | (ext; simp; done)
    | (ext p q; fin_cases p <;> fin_cases q <;> simp [Matrix.single] <;> ring)

private lemma kpMat_pMinus_aut (a : Fin 4) :
    kpMatMap (kpAut a ((1 / 2 : ℂ) • (Matrix.single 0 0 1 - Matrix.single 0 1 1 -
      Matrix.single 1 0 1 + Matrix.single 1 1 1))) =
      if a = 0 ∨ a = 3 then
        (1 / 2 : ℂ) • (kacPaljutkinMatUnit 0 0 - kacPaljutkinMatUnit 0 1 -
          kacPaljutkinMatUnit 1 0 + kacPaljutkinMatUnit 1 1)
      else
        (1 / 2 : ℂ) • (kacPaljutkinMatUnit 0 0 + kacPaljutkinMatUnit 0 1 +
          kacPaljutkinMatUnit 1 0 + kacPaljutkinMatUnit 1 1) := by
  have h03 : ∀ b : Fin 4,
      (if b = 0 ∨ b = 3 then
        (1 / 2 : ℂ) • (kacPaljutkinMatUnit 0 0 - kacPaljutkinMatUnit 0 1 -
          kacPaljutkinMatUnit 1 0 + kacPaljutkinMatUnit 1 1)
      else
        (1 / 2 : ℂ) • (kacPaljutkinMatUnit 0 0 + kacPaljutkinMatUnit 0 1 +
          kacPaljutkinMatUnit 1 0 + kacPaljutkinMatUnit 1 1)) =
      match b with
      | 0 => (1 / 2 : ℂ) • (kacPaljutkinMatUnit 0 0 - kacPaljutkinMatUnit 0 1 -
          kacPaljutkinMatUnit 1 0 + kacPaljutkinMatUnit 1 1)
      | 3 => (1 / 2 : ℂ) • (kacPaljutkinMatUnit 0 0 - kacPaljutkinMatUnit 0 1 -
          kacPaljutkinMatUnit 1 0 + kacPaljutkinMatUnit 1 1)
      | _ => (1 / 2 : ℂ) • (kacPaljutkinMatUnit 0 0 + kacPaljutkinMatUnit 0 1 +
          kacPaljutkinMatUnit 1 0 + kacPaljutkinMatUnit 1 1) := by
    intro b; fin_cases b <;> simp
  rw [h03]
  fin_cases a <;> dsimp only <;>
    simp only [map_smul, map_add, map_sub, kpMatMap_kpAut_single] <;>
    apply KacPaljutkinAlg.ext
  all_goals
    first
    | (ext; simp; done)
    | (ext p q; fin_cases p <;> fin_cases q <;> simp [Matrix.single] <;> ring)

private lemma kpBell_zero_add_three :
    kpBell 0 + kpBell 3 =
      ((1 / 2 : ℂ) • (kacPaljutkinMatUnit 0 0 + kacPaljutkinMatUnit 0 1 +
        kacPaljutkinMatUnit 1 0 + kacPaljutkinMatUnit 1 1)) ⊗ₜ[ℂ]
      ((1 / 2 : ℂ) • (kacPaljutkinMatUnit 0 0 + kacPaljutkinMatUnit 0 1 +
        kacPaljutkinMatUnit 1 0 + kacPaljutkinMatUnit 1 1)) +
      ((1 / 2 : ℂ) • (kacPaljutkinMatUnit 0 0 - kacPaljutkinMatUnit 0 1 -
        kacPaljutkinMatUnit 1 0 + kacPaljutkinMatUnit 1 1)) ⊗ₜ[ℂ]
      ((1 / 2 : ℂ) • (kacPaljutkinMatUnit 0 0 - kacPaljutkinMatUnit 0 1 -
        kacPaljutkinMatUnit 1 0 + kacPaljutkinMatUnit 1 1)) := by
  rw [kpBell_eq_zero, kpBell_eq_three, ← smul_add]
  have hsum :
      (kacPaljutkinMatUnit 0 0 ⊗ₜ[ℂ] kacPaljutkinMatUnit 0 0 +
       kacPaljutkinMatUnit 0 1 ⊗ₜ[ℂ] kacPaljutkinMatUnit 0 1 +
       kacPaljutkinMatUnit 1 0 ⊗ₜ[ℂ] kacPaljutkinMatUnit 1 0 +
       kacPaljutkinMatUnit 1 1 ⊗ₜ[ℂ] kacPaljutkinMatUnit 1 1) +
      (kacPaljutkinMatUnit 0 0 ⊗ₜ[ℂ] kacPaljutkinMatUnit 1 1 +
       kacPaljutkinMatUnit 0 1 ⊗ₜ[ℂ] kacPaljutkinMatUnit 1 0 +
       kacPaljutkinMatUnit 1 0 ⊗ₜ[ℂ] kacPaljutkinMatUnit 0 1 +
       kacPaljutkinMatUnit 1 1 ⊗ₜ[ℂ] kacPaljutkinMatUnit 0 0) =
      (1 / 2 : ℂ) •
        ((kacPaljutkinMatUnit 0 0 + kacPaljutkinMatUnit 0 1 +
          kacPaljutkinMatUnit 1 0 + kacPaljutkinMatUnit 1 1) ⊗ₜ[ℂ]
         (kacPaljutkinMatUnit 0 0 + kacPaljutkinMatUnit 0 1 +
          kacPaljutkinMatUnit 1 0 + kacPaljutkinMatUnit 1 1) +
         (kacPaljutkinMatUnit 0 0 - kacPaljutkinMatUnit 0 1 -
          kacPaljutkinMatUnit 1 0 + kacPaljutkinMatUnit 1 1) ⊗ₜ[ℂ]
         (kacPaljutkinMatUnit 0 0 - kacPaljutkinMatUnit 0 1 -
          kacPaljutkinMatUnit 1 0 + kacPaljutkinMatUnit 1 1)) := by
    have hx :
        ((kacPaljutkinMatUnit 0 0 ⊗ₜ[ℂ] kacPaljutkinMatUnit 0 0 +
          kacPaljutkinMatUnit 0 1 ⊗ₜ[ℂ] kacPaljutkinMatUnit 0 1 +
          kacPaljutkinMatUnit 1 0 ⊗ₜ[ℂ] kacPaljutkinMatUnit 1 0 +
          kacPaljutkinMatUnit 1 1 ⊗ₜ[ℂ] kacPaljutkinMatUnit 1 1) +
         (kacPaljutkinMatUnit 0 0 ⊗ₜ[ℂ] kacPaljutkinMatUnit 1 1 +
          kacPaljutkinMatUnit 0 1 ⊗ₜ[ℂ] kacPaljutkinMatUnit 1 0 +
          kacPaljutkinMatUnit 1 0 ⊗ₜ[ℂ] kacPaljutkinMatUnit 0 1 +
          kacPaljutkinMatUnit 1 1 ⊗ₜ[ℂ] kacPaljutkinMatUnit 0 0)) +
        ((kacPaljutkinMatUnit 0 0 ⊗ₜ[ℂ] kacPaljutkinMatUnit 0 0 +
          kacPaljutkinMatUnit 0 1 ⊗ₜ[ℂ] kacPaljutkinMatUnit 0 1 +
          kacPaljutkinMatUnit 1 0 ⊗ₜ[ℂ] kacPaljutkinMatUnit 1 0 +
          kacPaljutkinMatUnit 1 1 ⊗ₜ[ℂ] kacPaljutkinMatUnit 1 1) +
         (kacPaljutkinMatUnit 0 0 ⊗ₜ[ℂ] kacPaljutkinMatUnit 1 1 +
          kacPaljutkinMatUnit 0 1 ⊗ₜ[ℂ] kacPaljutkinMatUnit 1 0 +
          kacPaljutkinMatUnit 1 0 ⊗ₜ[ℂ] kacPaljutkinMatUnit 0 1 +
          kacPaljutkinMatUnit 1 1 ⊗ₜ[ℂ] kacPaljutkinMatUnit 0 0)) =
        ((kacPaljutkinMatUnit 0 0 + kacPaljutkinMatUnit 0 1 +
          kacPaljutkinMatUnit 1 0 + kacPaljutkinMatUnit 1 1) ⊗ₜ[ℂ]
         (kacPaljutkinMatUnit 0 0 + kacPaljutkinMatUnit 0 1 +
          kacPaljutkinMatUnit 1 0 + kacPaljutkinMatUnit 1 1) +
         (kacPaljutkinMatUnit 0 0 - kacPaljutkinMatUnit 0 1 -
          kacPaljutkinMatUnit 1 0 + kacPaljutkinMatUnit 1 1) ⊗ₜ[ℂ]
         (kacPaljutkinMatUnit 0 0 - kacPaljutkinMatUnit 0 1 -
          kacPaljutkinMatUnit 1 0 + kacPaljutkinMatUnit 1 1)) := by
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.sub_tmul,
        TensorProduct.tmul_sub]
      abel
    have htwo := congrArg ((1 / 2 : ℂ) • ·) hx
    rw [← two_smul ℂ, smul_smul] at htwo
    have h1 : (1 / 2 : ℂ) * 2 = 1 := by norm_num
    rw [h1, one_smul] at htwo
    exact htwo
  rw [hsum, smul_smul]
  have h14 : (1 / 2 : ℂ) * (1 / 2 : ℂ) = 1 / 4 := by norm_num
  simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, ← smul_add, smul_smul, h14]

private lemma kpSwap12_mem_zero_three (a : Fin 4) :
    (kpSwap12 a = 0 ∨ kpSwap12 a = 3) ↔ (a = 0 ∨ a = 3) := by
  have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> simp
  rcases ha with rfl | rfl | rfl | rfl <;> simp

/-- Pal's projection $p_{\phi_6}$ is a group-like projection in `KacPaljutkinAlg`. -/
theorem isGroupLikeProj_kacPaljutkinP6 :
    CStarHopfAlgebra.IsGroupLikeProj kacPaljutkinP6 := by
  refine ⟨isStarProjection_kacPaljutkinP6, fun h0 ↦ ?_, ?_⟩
  · have h := congrArg (fun x : KacPaljutkinAlg ↦ x.diag 0) h0
    simp [kacPaljutkinP6] at h
  · let pPlus : KacPaljutkinAlg :=
      (1 / 2 : ℂ) • (kacPaljutkinMatUnit 0 0 + kacPaljutkinMatUnit 0 1 +
        kacPaljutkinMatUnit 1 0 + kacPaljutkinMatUnit 1 1)
    let pMinus : KacPaljutkinAlg :=
      (1 / 2 : ℂ) • (kacPaljutkinMatUnit 0 0 - kacPaljutkinMatUnit 0 1 -
        kacPaljutkinMatUnit 1 0 + kacPaljutkinMatUnit 1 1)
    have hP_mul : pPlus * pPlus = pPlus ∧ pMinus * pPlus = 0 := by
      refine ⟨?_, ?_⟩
      · apply KacPaljutkinAlg.ext
        · ext; simp [pPlus]
        · ext i j; fin_cases i <;> fin_cases j <;>
            simp [pPlus, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single] <;>
            norm_num
      · apply KacPaljutkinAlg.ext
        · ext; simp [pPlus, pMinus]
        · ext i j; fin_cases i <;> fin_cases j <;>
            simp [pPlus, pMinus, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single]
    have hcom : Coalgebra.comul (R := ℂ) kacPaljutkinP6 =
        (kacPaljutkinDiag 0 + kacPaljutkinDiag 3) ⊗ₜ[ℂ] (kacPaljutkinDiag 0 + kacPaljutkinDiag 3) +
        (kacPaljutkinDiag 1 + kacPaljutkinDiag 2) ⊗ₜ[ℂ] (kacPaljutkinDiag 1 + kacPaljutkinDiag 2) +
        (pPlus ⊗ₜ[ℂ] pPlus + pMinus ⊗ₜ[ℂ] pMinus) +
        ((kacPaljutkinDiag 0 + kacPaljutkinDiag 3) ⊗ₜ[ℂ] pPlus +
          (kacPaljutkinDiag 1 + kacPaljutkinDiag 2) ⊗ₜ[ℂ] pMinus +
          (pPlus ⊗ₜ[ℂ] (kacPaljutkinDiag 0 + kacPaljutkinDiag 3) +
            pMinus ⊗ₜ[ℂ] (kacPaljutkinDiag 1 + kacPaljutkinDiag 2))) := by
      rw [comul_kacPaljutkinAlg_apply]
      have hp_eq : kacPaljutkinP6 = kacPaljutkinDiag 0 + kacPaljutkinDiag 3 +
          kpMatMap ((1 / 2 : ℂ) • (Matrix.single 0 0 1 + Matrix.single 0 1 1 +
            Matrix.single 1 0 1 + Matrix.single 1 1 1)) := by
        apply KacPaljutkinAlg.ext
        · ext; simp [kacPaljutkinP6]
        · ext i j; simp [kacPaljutkinP6, Matrix.single]
      rw [hp_eq, map_add, map_add, kpComul_diag 0, kpComul_diag 3, kpComul_mat]
      simp_rw [kpMat_pPlus_aut, kpSwap12_mem_zero_three]
      rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [kpV4Mul_zero_right, kpV4Mul_three, ite_true, ite_false, Fin.reduceEq,
        or_self, true_or, or_true]
      have hkp : kpBell 0 + kpBell 3 = pPlus ⊗ₜ[ℂ] pPlus + pMinus ⊗ₜ[ℂ] pMinus :=
        kpBell_zero_add_three
      have hsub : kpBell 0 + kpBell 3 - (pPlus ⊗ₜ[ℂ] pPlus + pMinus ⊗ₜ[ℂ] pMinus) = 0 :=
        sub_eq_zero.mpr hkp
      apply sub_eq_zero.mp
      calc _ = (kpBell 0 + kpBell 3 - (pPlus ⊗ₜ[ℂ] pPlus + pMinus ⊗ₜ[ℂ] pMinus)) +
          ((kacPaljutkinDiag 0 ⊗ₜ[ℂ] kacPaljutkinDiag 0 +
            kacPaljutkinDiag 1 ⊗ₜ[ℂ] kacPaljutkinDiag 1 +
            kacPaljutkinDiag 2 ⊗ₜ[ℂ] kacPaljutkinDiag 2 +
            kacPaljutkinDiag 3 ⊗ₜ[ℂ] kacPaljutkinDiag 3 +
            kacPaljutkinDiag 0 ⊗ₜ[ℂ] kacPaljutkinDiag 3 +
            kacPaljutkinDiag 1 ⊗ₜ[ℂ] kacPaljutkinDiag 2 +
            kacPaljutkinDiag 2 ⊗ₜ[ℂ] kacPaljutkinDiag 1 +
            kacPaljutkinDiag 3 ⊗ₜ[ℂ] kacPaljutkinDiag 0 +
            (kacPaljutkinDiag 0 ⊗ₜ[ℂ] pPlus + pPlus ⊗ₜ[ℂ] kacPaljutkinDiag 0 +
              (kacPaljutkinDiag 1 ⊗ₜ[ℂ] pMinus + pMinus ⊗ₜ[ℂ] kacPaljutkinDiag 1) +
              (kacPaljutkinDiag 2 ⊗ₜ[ℂ] pMinus + pMinus ⊗ₜ[ℂ] kacPaljutkinDiag 2) +
              (kacPaljutkinDiag 3 ⊗ₜ[ℂ] pPlus + pPlus ⊗ₜ[ℂ] kacPaljutkinDiag 3))) -
            ((kacPaljutkinDiag 0 + kacPaljutkinDiag 3) ⊗ₜ[ℂ]
                (kacPaljutkinDiag 0 + kacPaljutkinDiag 3) +
              (kacPaljutkinDiag 1 + kacPaljutkinDiag 2) ⊗ₜ[ℂ]
                (kacPaljutkinDiag 1 + kacPaljutkinDiag 2) +
              ((kacPaljutkinDiag 0 + kacPaljutkinDiag 3) ⊗ₜ[ℂ] pPlus +
                (kacPaljutkinDiag 1 + kacPaljutkinDiag 2) ⊗ₜ[ℂ] pMinus +
                (pPlus ⊗ₜ[ℂ] (kacPaljutkinDiag 0 + kacPaljutkinDiag 3) +
                  pMinus ⊗ₜ[ℂ] (kacPaljutkinDiag 1 + kacPaljutkinDiag 2))))) := by
            simp only [pPlus, pMinus, TensorProduct.add_tmul, TensorProduct.tmul_add]
            abel
        _ = 0 := by
            rw [hsub, zero_add]
            simp only [TensorProduct.add_tmul, TensorProduct.tmul_add]
            abel
    rw [hcom, add_mul, add_mul, add_mul]
    have hdiag_p : ∀ a : Fin 4, kacPaljutkinDiag a * kacPaljutkinP6 =
        if a = 0 ∨ a = 3 then kacPaljutkinDiag a else 0 := fun a ↦ by
      have hp6 : kacPaljutkinP6 = kacPaljutkinDiag 0 + kacPaljutkinDiag 3 +
          (1 / 2 : ℂ) • (kacPaljutkinMatUnit 0 0 + kacPaljutkinMatUnit 0 1 +
            kacPaljutkinMatUnit 1 0 + kacPaljutkinMatUnit 1 1) := rfl
      rw [hp6, mul_add, mul_add, mul_smul_comm, mul_add, mul_add, mul_add,
        kacPaljutkinDiag_mul_matUnit, kacPaljutkinDiag_mul_matUnit,
        kacPaljutkinDiag_mul_matUnit, kacPaljutkinDiag_mul_matUnit,
        add_zero, add_zero, add_zero, smul_zero, add_zero,
        kacPaljutkinDiag_mul, kacPaljutkinDiag_mul]
      fin_cases a <;> simp
    have hplus_p : pPlus * kacPaljutkinP6 = pPlus := by
      have hp6 : kacPaljutkinP6 = kacPaljutkinDiag 0 + kacPaljutkinDiag 3 + pPlus := rfl
      have h0 : pPlus * kacPaljutkinDiag 0 = 0 := by
        simp only [pPlus, smul_mul_assoc, add_mul,
          kacPaljutkinMatUnit_mul_diag, add_zero, smul_zero]
      have h3 : pPlus * kacPaljutkinDiag 3 = 0 := by
        simp only [pPlus, smul_mul_assoc, add_mul,
          kacPaljutkinMatUnit_mul_diag, add_zero, smul_zero]
      rw [hp6, mul_add, mul_add, h0, h3, zero_add, zero_add, hP_mul.1]
    have hminus_p : pMinus * kacPaljutkinP6 = 0 := by
      have hp6 : kacPaljutkinP6 = kacPaljutkinDiag 0 + kacPaljutkinDiag 3 + pPlus := rfl
      have h0 : pMinus * kacPaljutkinDiag 0 = 0 := by
        simp only [pMinus, smul_mul_assoc, add_mul, sub_mul, kacPaljutkinMatUnit_mul_diag,
          sub_zero, add_zero, smul_zero]
      have h3 : pMinus * kacPaljutkinDiag 3 = 0 := by
        simp only [pMinus, smul_mul_assoc, add_mul, sub_mul, kacPaljutkinMatUnit_mul_diag,
          sub_zero, add_zero, smul_zero]
      rw [hp6, mul_add, mul_add, h0, h3, zero_add, zero_add, hP_mul.2]
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, add_mul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, hdiag_p, hplus_p, hminus_p]
    change _ = (kacPaljutkinDiag 0 + kacPaljutkinDiag 3 + pPlus) ⊗ₜ[ℂ]
        (kacPaljutkinDiag 0 + kacPaljutkinDiag 3 + pPlus)
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add]
    norm_num; abel

/-- Pal's projection $p_{\phi_7}$ is a group-like projection in `KacPaljutkinAlg`. -/
theorem isGroupLikeProj_kacPaljutkinP7 :
    CStarHopfAlgebra.IsGroupLikeProj kacPaljutkinP7 := by
  refine ⟨isStarProjection_kacPaljutkinP7, fun h0 ↦ ?_, ?_⟩
  · have h := congrArg (fun x : KacPaljutkinAlg ↦ x.diag 0) h0
    simp [kacPaljutkinP7] at h
  · let pPlus : KacPaljutkinAlg :=
      (1 / 2 : ℂ) • (kacPaljutkinMatUnit 0 0 + kacPaljutkinMatUnit 0 1 +
        kacPaljutkinMatUnit 1 0 + kacPaljutkinMatUnit 1 1)
    let pMinus : KacPaljutkinAlg :=
      (1 / 2 : ℂ) • (kacPaljutkinMatUnit 0 0 - kacPaljutkinMatUnit 0 1 -
        kacPaljutkinMatUnit 1 0 + kacPaljutkinMatUnit 1 1)
    have hP_mul : pMinus * pMinus = pMinus ∧ pPlus * pMinus = 0 := by
      refine ⟨?_, ?_⟩
      · apply KacPaljutkinAlg.ext
        · ext; simp [pMinus]
        · ext i j; fin_cases i <;> fin_cases j <;>
            simp [pMinus, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single] <;>
            norm_num
      · apply KacPaljutkinAlg.ext
        · ext; simp [pPlus, pMinus]
        · ext i j; fin_cases i <;> fin_cases j <;>
            simp [pPlus, pMinus, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single]
    have hcom : Coalgebra.comul (R := ℂ) kacPaljutkinP7 =
        (kacPaljutkinDiag 0 + kacPaljutkinDiag 3) ⊗ₜ[ℂ] (kacPaljutkinDiag 0 + kacPaljutkinDiag 3) +
        (kacPaljutkinDiag 1 + kacPaljutkinDiag 2) ⊗ₜ[ℂ] (kacPaljutkinDiag 1 + kacPaljutkinDiag 2) +
        (pPlus ⊗ₜ[ℂ] pPlus + pMinus ⊗ₜ[ℂ] pMinus) +
        ((kacPaljutkinDiag 0 + kacPaljutkinDiag 3) ⊗ₜ[ℂ] pMinus +
          (kacPaljutkinDiag 1 + kacPaljutkinDiag 2) ⊗ₜ[ℂ] pPlus +
          (pMinus ⊗ₜ[ℂ] (kacPaljutkinDiag 0 + kacPaljutkinDiag 3) +
            pPlus ⊗ₜ[ℂ] (kacPaljutkinDiag 1 + kacPaljutkinDiag 2))) := by
      rw [comul_kacPaljutkinAlg_apply]
      have hp_eq : kacPaljutkinP7 = kacPaljutkinDiag 0 + kacPaljutkinDiag 3 +
          kpMatMap ((1 / 2 : ℂ) • (Matrix.single 0 0 1 - Matrix.single 0 1 1 -
            Matrix.single 1 0 1 + Matrix.single 1 1 1)) := by
        apply KacPaljutkinAlg.ext
        · ext; simp [kacPaljutkinP7]
        · ext i j; simp [kacPaljutkinP7, Matrix.single]
      rw [hp_eq, map_add, map_add, kpComul_diag 0, kpComul_diag 3, kpComul_mat]
      simp_rw [kpMat_pMinus_aut, kpSwap12_mem_zero_three]
      rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [kpV4Mul_zero_right, kpV4Mul_three, ite_true, ite_false, Fin.reduceEq,
        or_self, true_or, or_true]
      have hkp : kpBell 0 + kpBell 3 = pPlus ⊗ₜ[ℂ] pPlus + pMinus ⊗ₜ[ℂ] pMinus :=
        kpBell_zero_add_three
      have hsub : kpBell 0 + kpBell 3 - (pPlus ⊗ₜ[ℂ] pPlus + pMinus ⊗ₜ[ℂ] pMinus) = 0 :=
        sub_eq_zero.mpr hkp
      apply sub_eq_zero.mp
      calc _ = (kpBell 0 + kpBell 3 - (pPlus ⊗ₜ[ℂ] pPlus + pMinus ⊗ₜ[ℂ] pMinus)) +
          ((kacPaljutkinDiag 0 ⊗ₜ[ℂ] kacPaljutkinDiag 0 +
            kacPaljutkinDiag 1 ⊗ₜ[ℂ] kacPaljutkinDiag 1 +
            kacPaljutkinDiag 2 ⊗ₜ[ℂ] kacPaljutkinDiag 2 +
            kacPaljutkinDiag 3 ⊗ₜ[ℂ] kacPaljutkinDiag 3 +
            kacPaljutkinDiag 0 ⊗ₜ[ℂ] kacPaljutkinDiag 3 +
            kacPaljutkinDiag 1 ⊗ₜ[ℂ] kacPaljutkinDiag 2 +
            kacPaljutkinDiag 2 ⊗ₜ[ℂ] kacPaljutkinDiag 1 +
            kacPaljutkinDiag 3 ⊗ₜ[ℂ] kacPaljutkinDiag 0 +
            (kacPaljutkinDiag 0 ⊗ₜ[ℂ] pMinus + pMinus ⊗ₜ[ℂ] kacPaljutkinDiag 0 +
              (kacPaljutkinDiag 1 ⊗ₜ[ℂ] pPlus + pPlus ⊗ₜ[ℂ] kacPaljutkinDiag 1) +
              (kacPaljutkinDiag 2 ⊗ₜ[ℂ] pPlus + pPlus ⊗ₜ[ℂ] kacPaljutkinDiag 2) +
              (kacPaljutkinDiag 3 ⊗ₜ[ℂ] pMinus + pMinus ⊗ₜ[ℂ] kacPaljutkinDiag 3))) -
            ((kacPaljutkinDiag 0 + kacPaljutkinDiag 3) ⊗ₜ[ℂ]
                (kacPaljutkinDiag 0 + kacPaljutkinDiag 3) +
              (kacPaljutkinDiag 1 + kacPaljutkinDiag 2) ⊗ₜ[ℂ]
                (kacPaljutkinDiag 1 + kacPaljutkinDiag 2) +
              ((kacPaljutkinDiag 0 + kacPaljutkinDiag 3) ⊗ₜ[ℂ] pMinus +
                (kacPaljutkinDiag 1 + kacPaljutkinDiag 2) ⊗ₜ[ℂ] pPlus +
                (pMinus ⊗ₜ[ℂ] (kacPaljutkinDiag 0 + kacPaljutkinDiag 3) +
                  pPlus ⊗ₜ[ℂ] (kacPaljutkinDiag 1 + kacPaljutkinDiag 2))))) := by
            simp only [pPlus, pMinus, TensorProduct.add_tmul, TensorProduct.tmul_add]
            abel
        _ = 0 := by
            rw [hsub, zero_add]
            simp only [TensorProduct.add_tmul, TensorProduct.tmul_add]
            abel
    rw [hcom, add_mul, add_mul, add_mul]
    have hdiag_p : ∀ a : Fin 4, kacPaljutkinDiag a * kacPaljutkinP7 =
        if a = 0 ∨ a = 3 then kacPaljutkinDiag a else 0 := fun a ↦ by
      have hp7 : kacPaljutkinP7 = kacPaljutkinDiag 0 + kacPaljutkinDiag 3 +
          (1 / 2 : ℂ) • (kacPaljutkinMatUnit 0 0 - kacPaljutkinMatUnit 0 1 -
            kacPaljutkinMatUnit 1 0 + kacPaljutkinMatUnit 1 1) := rfl
      rw [hp7, mul_add, mul_add, mul_smul_comm, mul_add, mul_sub, mul_sub,
        kacPaljutkinDiag_mul_matUnit, kacPaljutkinDiag_mul_matUnit,
        kacPaljutkinDiag_mul_matUnit, kacPaljutkinDiag_mul_matUnit,
        sub_zero, sub_zero, add_zero, smul_zero, add_zero,
        kacPaljutkinDiag_mul, kacPaljutkinDiag_mul]
      fin_cases a <;> simp
    have hminus_p : pMinus * kacPaljutkinP7 = pMinus := by
      have hp7 : kacPaljutkinP7 = kacPaljutkinDiag 0 + kacPaljutkinDiag 3 + pMinus := rfl
      have h0 : pMinus * kacPaljutkinDiag 0 = 0 := by
        simp only [pMinus, smul_mul_assoc, add_mul, sub_mul, kacPaljutkinMatUnit_mul_diag,
          sub_zero, add_zero, smul_zero]
      have h3 : pMinus * kacPaljutkinDiag 3 = 0 := by
        simp only [pMinus, smul_mul_assoc, add_mul, sub_mul, kacPaljutkinMatUnit_mul_diag,
          sub_zero, add_zero, smul_zero]
      rw [hp7, mul_add, mul_add, h0, h3, zero_add, zero_add, hP_mul.1]
    have hplus_p : pPlus * kacPaljutkinP7 = 0 := by
      have hp7 : kacPaljutkinP7 = kacPaljutkinDiag 0 + kacPaljutkinDiag 3 + pMinus := rfl
      have h0 : pPlus * kacPaljutkinDiag 0 = 0 := by
        simp only [pPlus, smul_mul_assoc, add_mul,
          kacPaljutkinMatUnit_mul_diag, add_zero, smul_zero]
      have h3 : pPlus * kacPaljutkinDiag 3 = 0 := by
        simp only [pPlus, smul_mul_assoc, add_mul,
          kacPaljutkinMatUnit_mul_diag, add_zero, smul_zero]
      rw [hp7, mul_add, mul_add, h0, h3, zero_add, zero_add, hP_mul.2]
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, add_mul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, hdiag_p, hminus_p, hplus_p]
    change _ = (kacPaljutkinDiag 0 + kacPaljutkinDiag 3 + pMinus) ⊗ₜ[ℂ]
        (kacPaljutkinDiag 0 + kacPaljutkinDiag 3 + pMinus)
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add]
    norm_num; abel

/-- Properties of Pal's non-subgroup idempotent state $\phi_6$ on $\mathfrak{G}_0$
(`main.tex:386-391`). -/
theorem kacPaljutkinP6_props :
    CStarHopfAlgebra.IsGroupLikeProj kacPaljutkinP6 ∧
      kacPaljutkinP6 ∉ Subalgebra.center ℂ KacPaljutkinAlg ∧
      kacPaljutkinP6 ≠ kacPaljutkinP7 ∧
      stateSupportProj isGroupLikeProj_kacPaljutkinP6.idempotentState_mem_stateSpace =
        kacPaljutkinP6 := by
  refine ⟨isGroupLikeProj_kacPaljutkinP6, fun hcen ↦ ?_, fun heq ↦ ?_, ?_⟩
  · have h := congrArg (fun x : KacPaljutkinAlg ↦ x.mat 0 0)
      (Subalgebra.mem_center_iff.mp hcen (kacPaljutkinMatUnit 0 1))
    simp [kacPaljutkinP6, Matrix.mul_apply, Matrix.single] at h
  · have h := congrArg (fun x : KacPaljutkinAlg ↦ x.mat 0 1) heq
    simp [kacPaljutkinP6, kacPaljutkinP7] at h
    norm_num at h
  · exact stateSupportProj_idempotentState isGroupLikeProj_kacPaljutkinP6

/-- Properties of Pal's second non-subgroup idempotent state $\phi_7$ on $\mathfrak{G}_0$
(`main.tex:386-391`). -/
theorem kacPaljutkinP7_props :
    CStarHopfAlgebra.IsGroupLikeProj kacPaljutkinP7 ∧
      kacPaljutkinP7 ∉ Subalgebra.center ℂ KacPaljutkinAlg ∧
      stateSupportProj isGroupLikeProj_kacPaljutkinP7.idempotentState_mem_stateSpace =
        kacPaljutkinP7 := by
  refine ⟨isGroupLikeProj_kacPaljutkinP7, fun hcen ↦ ?_, ?_⟩
  · have h := congrArg (fun x : KacPaljutkinAlg ↦ x.mat 0 0)
      (Subalgebra.mem_center_iff.mp hcen (kacPaljutkinMatUnit 0 1))
    simp [kacPaljutkinP7, Matrix.mul_apply, Matrix.single] at h
  · exact stateSupportProj_idempotentState isGroupLikeProj_kacPaljutkinP7

private lemma starProjection_le_iff_mul_eq {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {p q : A} (hp : IsStarProjection p) (hq : IsStarProjection q) :
    p ≤ q ↔ p * q = p := by
  refine ⟨fun hpq ↦ ?_, fun hmul ↦ ?_⟩
  · have h1 : 0 ≤ p * (q - p) * p :=
      hp.isSelfAdjoint.conjugate_nonneg (sub_nonneg.mpr hpq)
    have h2 : 0 ≤ p * (1 - q) * p :=
      hp.isSelfAdjoint.conjugate_nonneg (sub_nonneg.mpr hq.le_one)
    have hsub1 : p * (q - p) * p = p * q * p - p := by
      rw [mul_sub, sub_mul, hp.isIdempotentElem.eq, hp.isIdempotentElem.eq]
    have hsub2 : p * (1 - q) * p = p - p * q * p := by
      rw [mul_sub, mul_one, sub_mul, hp.isIdempotentElem.eq]
    rw [hsub1, sub_nonneg] at h1
    rw [hsub2, sub_nonneg] at h2
    have hpqp : p * q * p = p := le_antisymm h2 h1
    have hnorm : ‖(1 - q) * p‖ * ‖(1 - q) * p‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, star_mul, hq.one_sub.isSelfAdjoint.star_eq,
        hp.isSelfAdjoint.star_eq, ← mul_assoc (p * (1 - q)), mul_assoc p (1 - q) (1 - q),
        hq.one_sub.isIdempotentElem.eq, hsub2, hpqp, sub_self, norm_zero]
    have hqp : (1 - q) * p = 0 := norm_eq_zero.mp (by
      rcases mul_eq_zero.mp hnorm with h | h <;> exact h)
    have hqp' : q * p = p := by
      rw [sub_mul, one_mul, sub_eq_zero] at hqp
      exact hqp.symm
    calc p * q = star (q * p) := by
          rw [star_mul, hq.isSelfAdjoint.star_eq, hp.isSelfAdjoint.star_eq]
      _ = p := by rw [hqp', hp.isSelfAdjoint.star_eq]
  · have hqp : q * p = p := by
      calc q * p = star (p * q) := by
            rw [star_mul, hq.isSelfAdjoint.star_eq, hp.isSelfAdjoint.star_eq]
        _ = p := by rw [hmul, hp.isSelfAdjoint.star_eq]
    have hqsub : q - p = star (q - p) * (q - p) := by
      rw [star_sub, hq.isSelfAdjoint.star_eq, hp.isSelfAdjoint.star_eq, sub_mul, mul_sub, mul_sub,
        hq.isIdempotentElem.eq, hp.isIdempotentElem.eq, hmul, hqp, sub_self, sub_zero]
    rw [← sub_nonneg, hqsub]
    exact star_mul_self_nonneg (q - p)

/-- Structural maximality above Pal's non-subgroup quasi-subgroup $\phi_6$ (Section 3.1.2,
`main.tex:383-392`): the only quantum subgroup of $\mathfrak{G}_0$ larger than $\phi_6$ is the
whole quantum group $\mathfrak{G}_0$. -/
theorem kacPaljutkin_only_whole_subgroup_above_p6 {q : KacPaljutkinAlg}
    (hq : CStarHopfAlgebra.IsGroupLikeProj q) (hq_center : q ∈ Subalgebra.center ℂ KacPaljutkinAlg)
    (hle : kacPaljutkinP6 ≤ q) : q = 1 := by
  have hmul : kacPaljutkinP6 * q = kacPaljutkinP6 :=
    (starProjection_le_iff_mul_eq isStarProjection_kacPaljutkinP6 hq.isStarProjection).mp hle
  have hq_mat_cen : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, q.mat * M = M * q.mat := fun M ↦
    congrArg (fun x : KacPaljutkinAlg ↦ x.mat) (Subalgebra.mem_center_iff.mp hq_center ⟨0, M⟩).symm
  have hq01 : q.mat 0 1 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1)
      (hq_mat_cen (Matrix.single 0 0 1))
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h
    simpa [Matrix.single] using h.symm
  have hq10 : q.mat 1 0 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0)
      (hq_mat_cen (Matrix.single 0 0 1))
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h
    simpa [Matrix.single] using h
  have hq_diag_mat : q.mat 0 0 = q.mat 1 1 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1)
      (hq_mat_cen (Matrix.single 0 1 1))
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h
    simpa [Matrix.single] using h
  have hq00 : q.mat 0 0 = 1 := by
    have h := congrArg (fun x : KacPaljutkinAlg ↦ x.mat 0 0) hmul
    change (kacPaljutkinP6.mat * q.mat) 0 0 = kacPaljutkinP6.mat 0 0 at h
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h
    have hp00 : kacPaljutkinP6.mat 0 0 = (1 / 2 : ℂ) := by simp [kacPaljutkinP6]
    have hp01 : kacPaljutkinP6.mat 0 1 = (1 / 2 : ℂ) := by simp [kacPaljutkinP6]
    rw [hp00, hp01, hq10, mul_zero, add_zero] at h
    linear_combination 2 * h
  have hq_mat_eq : q.mat = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hq00, ← hq_diag_mat, hq01, hq10]
  have hgl : Coalgebra.comul (R := ℂ) q * (1 ⊗ₜ[ℂ] q) = q ⊗ₜ[ℂ] q := hq.comul_mul_one_tmul
  have haut1 : ∀ a : Fin 4, kpAut a 1 = 1 := fun a ↦ map_one (kpAut a)
  have hcom_q : Coalgebra.comul (R := ℂ) q =
      (∑ k : Fin 4, q.diag k •
        ((∑ a : Fin 4, kacPaljutkinDiag a ⊗ₜ[ℂ] kacPaljutkinDiag (kpV4Mul a k)) + kpBell k)) +
      ∑ a : Fin 4, (kacPaljutkinDiag a ⊗ₜ[ℂ] kpMatMap 1 + kpMatMap 1 ⊗ₜ[ℂ] kacPaljutkinDiag a) := by
    rw [comul_kacPaljutkinAlg_apply, kpComul_apply, hq_mat_eq]
    simp_rw [haut1]
  let evalCoord (k : Fin 4) : KacPaljutkinAlg ⊗[ℂ] KacPaljutkinAlg →ₗ[ℂ] ℂ :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun x ↦ { toFun := fun y ↦ x.diag k * y.mat 0 0
                           map_add' := fun _ _ ↦ by simp [mul_add]
                           map_smul' := fun _ _ ↦ by simp; ring }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [add_mul]
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp; ring }
  have hq_diag (k : Fin 4) : q.diag k = 1 := by
    have hev := congrArg (evalCoord k) hgl
    rw [hcom_q] at hev
    simp only [add_mul, Finset.sum_mul, map_add, map_sum] at hev
    have hrhs : evalCoord k (q ⊗ₜ[ℂ] q) = q.diag k := by
      simp [evalCoord, hq_mat_eq]
    have h1 : (∑ x : Fin 4, evalCoord k
        ((q.diag x • ((∑ a : Fin 4, kacPaljutkinDiag a ⊗ₜ[ℂ] kacPaljutkinDiag (kpV4Mul a x)) +
          kpBell x)) * (1 ⊗ₜ[ℂ] q))) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [smul_mul_assoc, add_mul, Finset.sum_mul, map_smul, map_add, map_sum]
      have ha : (∑ a : Fin 4, evalCoord k
          ((kacPaljutkinDiag a ⊗ₜ[ℂ] kacPaljutkinDiag (kpV4Mul a x)) * (1 ⊗ₜ[ℂ] q))) = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        simp [evalCoord, Algebra.TensorProduct.tmul_mul_tmul]
      have hb : evalCoord k (kpBell x * (1 ⊗ₜ[ℂ] q)) = 0 := by
        rcases x with ⟨x, hx⟩
        have hx' : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
        rcases hx' with rfl | rfl | rfl | rfl
        · change evalCoord k (kpBell 0 * (1 ⊗ₜ[ℂ] q)) = 0
          rw [kpBell_eq_zero, smul_mul_assoc, map_smul]
          simp [evalCoord, add_mul, Algebra.TensorProduct.tmul_mul_tmul]
        · change evalCoord k (kpBell 1 * (1 ⊗ₜ[ℂ] q)) = 0
          rw [kpBell_eq_one, smul_mul_assoc, map_smul]
          simp [evalCoord, add_mul, sub_mul, Algebra.TensorProduct.tmul_mul_tmul]
        · change evalCoord k (kpBell 2 * (1 ⊗ₜ[ℂ] q)) = 0
          rw [kpBell_eq_two, smul_mul_assoc, map_smul]
          simp [evalCoord, add_mul, sub_mul, Algebra.TensorProduct.tmul_mul_tmul]
        · change evalCoord k (kpBell 3 * (1 ⊗ₜ[ℂ] q)) = 0
          rw [kpBell_eq_three, smul_mul_assoc, map_smul]
          simp [evalCoord, add_mul, Algebra.TensorProduct.tmul_mul_tmul]
      rw [ha, hb, add_zero, smul_zero]
    have h2 : (∑ a : Fin 4,
        (evalCoord k (kacPaljutkinDiag a ⊗ₜ[ℂ] kpMatMap 1 * (1 ⊗ₜ[ℂ] q)) +
          evalCoord k (kpMatMap 1 ⊗ₜ[ℂ] kacPaljutkinDiag a * (1 ⊗ₜ[ℂ] q)))) = 1 := by
      rw [Finset.sum_eq_single k]
      · simp [evalCoord, Algebra.TensorProduct.tmul_mul_tmul, hq_mat_eq]
      · intro a _ ha
        simp [evalCoord, Algebra.TensorProduct.tmul_mul_tmul, Pi.single_eq_of_ne ha.symm]
      · intro hk; exact False.elim (hk (Finset.mem_univ _))
    rw [hrhs, h1, h2, zero_add] at hev
    exact hev.symm
  apply KacPaljutkinAlg.ext
  · ext k; exact hq_diag k
  · rw [hq_mat_eq]; rfl

/-- Quantum-subgroup homomorphism formulation of subgroup maximality above $\phi_6$: any quantum
subgroup $\pi_{\mathrm{hom}} : F(\mathfrak{G}_0) \to B$ whose indicator projection satisfies
$p_{\phi_6} \le \mathds{1}_H$ equals the whole quantum group ($\mathds{1}_H = 1$). -/
theorem kacPaljutkin_only_whole_quantumSubgroup_above_p6 {B : Type*} [CStarHopfAlgebra B]
    {π_hom : KacPaljutkinAlg →⋆ₐ[ℂ] B} (hπ : IsQuantumSubgroupHom π_hom)
    (hle : kacPaljutkinP6 ≤ subgroupIndicatorProj hπ) : subgroupIndicatorProj hπ = 1 :=
  kacPaljutkin_only_whole_subgroup_above_p6 (isGroupLikeProj_subgroupIndicatorProj hπ)
    (subgroupIndicatorProj_mem_center hπ) hle

/-- Genuine non-cocommutativity of the Kac--Paljutkin quantum group $\mathfrak{G}_0$:
$\tau(\Delta(e_1)) \neq \Delta(e_1)$, witnessing the antisymmetric $i(E_{00} \otimes E_{01} -
E_{01} \otimes E_{00} + \dots)$ Bell component absent from $\mathbb{C}[D_4]$. -/
theorem kacPaljutkinAlg_noncocommutative :
    TensorProduct.comm ℂ KacPaljutkinAlg KacPaljutkinAlg
        (Coalgebra.comul (R := ℂ) (kacPaljutkinDiag 1)) ≠
      Coalgebra.comul (R := ℂ) (kacPaljutkinDiag 1) := by
  let eval : KacPaljutkinAlg ⊗[ℂ] KacPaljutkinAlg →ₗ[ℂ] ℂ :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun x ↦
          { toFun := fun y ↦ x.mat 0 0 * y.mat 0 1
            map_add' := fun _ _ ↦ by simp [mul_add]
            map_smul' := fun _ _ ↦ by simp; ring }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [add_mul]
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp; ring }
  have hcomm :
      eval (TensorProduct.comm ℂ KacPaljutkinAlg KacPaljutkinAlg
          (Coalgebra.comul (R := ℂ) (kacPaljutkinDiag 1))) =
        -(1 / 4 : ℂ) * Complex.I := by
    rw [comul_kacPaljutkinAlg_apply, kpComul_diag, map_add, map_add, map_sum, map_sum]
    have hdiag : (∑ a : Fin 4, eval (TensorProduct.comm ℂ KacPaljutkinAlg KacPaljutkinAlg
        (kacPaljutkinDiag a ⊗ₜ[ℂ] kacPaljutkinDiag (kpV4Mul a 1)))) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by simp [eval]
    rw [hdiag, zero_add, kpBell_eq_one]
    simp [eval, Matrix.single]
  have hdir : eval (Coalgebra.comul (R := ℂ) (kacPaljutkinDiag 1)) = (1 / 4 : ℂ) * Complex.I := by
    rw [comul_kacPaljutkinAlg_apply, kpComul_diag, map_add, map_sum]
    have hdiag : (∑ a : Fin 4,
        eval (kacPaljutkinDiag a ⊗ₜ[ℂ] kacPaljutkinDiag (kpV4Mul a 1))) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by simp [eval]
    rw [hdiag, zero_add, kpBell_eq_one]
    simp [eval, Matrix.single]
  intro heq
  have hv := congrArg eval heq
  rw [hcomm, hdir] at hv
  have hne : -(1 / 4 : ℂ) * Complex.I ≠ (1 / 4 : ℂ) * Complex.I := fun h ↦ by
    have hI0 : ((1 / 2 : ℂ) * Complex.I) = 0 := by
      have h2 : (1 / 4 : ℂ) * Complex.I + (1 / 4 : ℂ) * Complex.I = (1 / 2 : ℂ) * Complex.I := by
        ring
      rw [← h2]
      calc (1 / 4 : ℂ) * Complex.I + (1 / 4 : ℂ) * Complex.I
          = (1 / 4 : ℂ) * Complex.I - (-(1 / 4 : ℂ) * Complex.I) := by ring
        _ = (1 / 4 : ℂ) * Complex.I - (1 / 4 : ℂ) * Complex.I := by rw [h]
        _ = 0 := sub_self _
    have hc : (1 / 2 : ℂ) ≠ 0 := by norm_num
    rcases mul_eq_zero.mp hI0 with h0 | h0
    · exact hc h0
    · exact Complex.I_ne_zero h0
  exact hne hv

/-- Separation of $\mathfrak{G}_0$ from $\mathbb{C}[D_4]$ via group-like projections:
in $\mathfrak{G}_0$, the projection $e_0 + e_1 + E_{00}$ (which would correspond to a subgroup
projection in the 10-projection cocommutative $\mathbb{C}[D_4]$ model) fails to be group-like,
leaving $\mathfrak{G}_0$ with only its 8 genuine group-like projections. -/
theorem not_isGroupLikeProj_cocomm_witness :
    ¬ CStarHopfAlgebra.IsGroupLikeProj
        (kacPaljutkinDiag 0 + kacPaljutkinDiag 1 + kacPaljutkinMatUnit 0 0) := by
  intro hgl
  let p := kacPaljutkinDiag 0 + kacPaljutkinDiag 1 + kacPaljutkinMatUnit 0 0
  have hmul : Coalgebra.comul (R := ℂ) p * (1 ⊗ₜ[ℂ] p) = p ⊗ₜ[ℂ] p :=
    hgl.comul_mul_one_tmul
  let eval : KacPaljutkinAlg ⊗[ℂ] KacPaljutkinAlg →ₗ[ℂ] ℂ :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun x ↦
          { toFun := fun y ↦ x.diag 2 * y.mat 0 0
            map_add' := fun _ _ ↦ by simp [mul_add]
            map_smul' := fun _ _ ↦ by simp; ring }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [add_mul]
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp; ring }
  have hrhs : eval (p ⊗ₜ[ℂ] p) = 0 := by
    simp [p, eval]
  have hlhs : eval (Coalgebra.comul (R := ℂ) p * (1 ⊗ₜ[ℂ] p)) = (1 / 2 : ℂ) := by
    have hp_eq : p = kacPaljutkinDiag 0 + kacPaljutkinDiag 1 + kpMatMap (Matrix.single 0 0 1) := by
      rw [kpMatMap_single]
    have hcom_p : kpComul p =
        kpComul (kacPaljutkinDiag 0) + kpComul (kacPaljutkinDiag 1) +
          kpComul (kpMatMap (Matrix.single 0 0 1)) := by
      conv_lhs => rw [hp_eq]
      simp only [map_add]
    rw [comul_kacPaljutkinAlg_apply, hcom_p, kpComul_diag 0, kpComul_diag 1, kpComul_mat]
    simp only [add_mul, Finset.sum_mul, map_add, map_sum]
    have hdiag0 : (∑ a : Fin 4, eval
        ((kacPaljutkinDiag a ⊗ₜ[ℂ] kacPaljutkinDiag (kpV4Mul a 0)) * (1 ⊗ₜ[ℂ] p))) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by simp [eval, Algebra.TensorProduct.tmul_mul_tmul, p]
    have hdiag1 : (∑ a : Fin 4, eval
        ((kacPaljutkinDiag a ⊗ₜ[ℂ] kacPaljutkinDiag (kpV4Mul a 1)) * (1 ⊗ₜ[ℂ] p))) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by simp [eval, Algebra.TensorProduct.tmul_mul_tmul, p]
    have hb0 : eval (kpBell 0 * (1 ⊗ₜ[ℂ] p)) = 0 := by
      rw [kpBell_eq_zero, smul_mul_assoc, map_smul]
      simp [eval, add_mul, Algebra.TensorProduct.tmul_mul_tmul]
    have hb1 : eval (kpBell 1 * (1 ⊗ₜ[ℂ] p)) = 0 := by
      rw [kpBell_eq_one, smul_mul_assoc, map_smul]
      simp [eval, add_mul, sub_mul, Algebra.TensorProduct.tmul_mul_tmul]
    have hcross : (∑ a : Fin 4,
        (eval ((kacPaljutkinDiag a ⊗ₜ[ℂ] kpMatMap (kpAut (kpSwap12 a) (Matrix.single 0 0 1))) *
            (1 ⊗ₜ[ℂ] p)) +
          eval ((kpMatMap (kpAut a (Matrix.single 0 0 1)) ⊗ₜ[ℂ] kacPaljutkinDiag a) *
            (1 ⊗ₜ[ℂ] p)))) = 1 / 2 := by
      have heval_l : ∀ a : Fin 4, ∀ x : KacPaljutkinAlg,
          eval ((kacPaljutkinDiag a ⊗ₜ[ℂ] x) * (1 ⊗ₜ[ℂ] p)) =
            if a = 2 then (x * p).mat 0 0 else 0 := fun a x ↦ by
        simp [eval, Algebra.TensorProduct.tmul_mul_tmul, Pi.single_apply, eq_comm]
      have heval_r : ∀ a : Fin 4, ∀ x : KacPaljutkinAlg,
          eval ((x ⊗ₜ[ℂ] kacPaljutkinDiag a) * (1 ⊗ₜ[ℂ] p)) = 0 := fun a x ↦ by
        simp [eval, Algebra.TensorProduct.tmul_mul_tmul, p]
      simp_rw [heval_l, heval_r, add_zero]
      rw [Finset.sum_ite_eq' Finset.univ (2 : Fin 4)
        (fun a ↦ (kpMatMap (kpAut (kpSwap12 a) (Matrix.single 0 0 1)) * p).mat 0 0)]
      simp only [Finset.mem_univ, ↓reduceIte, kpSwap12_two, kpMatMap_kpAut_single]
      simp [p, Matrix.mul_apply, Matrix.single]
    rw [hdiag0, hdiag1, hb0, hb1, hcross]
    ring
  have hhv := congrArg eval hmul
  rw [hlhs, hrhs] at hhv
  norm_num at hhv

end HaarAndPalsIdempotents

/-! ### Section 5.1: $\mathbb{Z}_2$-Graded Split and Pure-State Non-Ergodicity -/

section KacPaljutkinZ2Split

/-- The commutative diagonal projection $p_A = \eta + e_2 + e_3 + e_4 = (1, 0)$ in
$F(\mathfrak{G}_0) = \mathbb{C}^4 \oplus M_2(\mathbb{C})$. -/
def kacPaljutkinProjA : KacPaljutkinAlg := ⟨1, 0⟩

@[simp] theorem kacPaljutkinProjA_diag : kacPaljutkinProjA.diag = 1 := by rfl
@[simp] theorem kacPaljutkinProjA_mat : kacPaljutkinProjA.mat = 0 := by rfl

/-- The non-commutative matrix block projection $p_B = (0, I_2)$ in
$F(\mathfrak{G}_0) = \mathbb{C}^4 \oplus M_2(\mathbb{C})$. -/
def kacPaljutkinProjB : KacPaljutkinAlg := ⟨0, 1⟩

@[simp] theorem kacPaljutkinProjB_diag : kacPaljutkinProjB.diag = 0 := by rfl
@[simp] theorem kacPaljutkinProjB_mat : kacPaljutkinProjB.mat = 1 := by rfl

/-- **Section 5.1 Split (`main.tex:741-742`, Eq. (13))**: $\mathfrak{G}_0$ admits
the canonical $\mathbb{Z}_2$-graded $C^*$-Hopf algebra split `IsZ2GradedCStarHopfSplit` for
$p_A = (1, 0)$ and $p_B = (0, I_2)$. -/
theorem isZ2GradedCStarHopfSplit_kacPaljutkin :
    IsZ2GradedCStarHopfSplit kacPaljutkinProjA kacPaljutkinProjB := by
  have hpA_cen : kacPaljutkinProjA ∈ Subalgebra.center ℂ KacPaljutkinAlg :=
    Subalgebra.mem_center_iff.mpr fun a ↦ by ext <;> simp
  have hpB_cen : kacPaljutkinProjB ∈ Subalgebra.center ℂ KacPaljutkinAlg :=
    Subalgebra.mem_center_iff.mpr fun a ↦ by ext <;> simp
  have hpA_proj : IsStarProjection kacPaljutkinProjA :=
    ⟨by ext <;> simp, by ext <;> simp⟩
  have hpB_proj : IsStarProjection kacPaljutkinProjB :=
    ⟨by ext <;> simp, by apply KacPaljutkinAlg.ext <;> simp⟩
  have hpA_ne : kacPaljutkinProjA ≠ 0 := fun h ↦
    one_ne_zero (α := ℂ) (congrArg (fun x : KacPaljutkinAlg ↦ x.diag 0) h)
  have hpB_ne : kacPaljutkinProjB ≠ 0 := fun h ↦
    one_ne_zero (α := ℂ) (congrArg (fun x : KacPaljutkinAlg ↦ x.mat 0 0) h)
  have hpAB : kacPaljutkinProjA * kacPaljutkinProjB = 0 := by
    ext <;> simp
  have hp_sum : kacPaljutkinProjA + kacPaljutkinProjB = 1 := by
    ext <;> simp
  have hpB_eq : kacPaljutkinProjB = kacPaljutkinMatUnit 0 0 + kacPaljutkinMatUnit 1 1 := by
    apply KacPaljutkinAlg.ext
    · ext k; simp
    · ext j k; fin_cases j <;> fin_cases k <;> simp [Matrix.single]
  have hpA_eq : kacPaljutkinProjA = ∑ k : Fin 4, kacPaljutkinDiag k := by
    apply KacPaljutkinAlg.ext
    · ext k; fin_cases k <;> simp [Fin.sum_univ_four]
    · ext i j; simp
  have hΔA : Coalgebra.comul (R := ℂ) kacPaljutkinProjA =
      kacPaljutkinProjA ⊗ₜ[ℂ] kacPaljutkinProjA +
        kacPaljutkinProjB ⊗ₜ[ℂ] kacPaljutkinProjB := by
    rw [comul_kacPaljutkinAlg_apply, hpA_eq, map_sum]
    simp_rw [kpComul_diag]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    have hdiag : (∑ a : Fin 4, ∑ k : Fin 4,
        kacPaljutkinDiag a ⊗ₜ[ℂ] kacPaljutkinDiag (kpV4Mul a k)) =
        (∑ a : Fin 4, kacPaljutkinDiag a) ⊗ₜ[ℂ] (∑ b : Fin 4, kacPaljutkinDiag b) := by
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [TensorProduct.tmul_sum]
      exact Fintype.sum_equiv (Equiv.ofBijective (kpV4Mul a) (kpV4Mul_equiv_left a)) _ _ fun _ ↦ rfl
    rw [hdiag, sum_kpBell_eq_matOne, ← hpA_eq, ← hpB_eq]
  have hΔB : Coalgebra.comul (R := ℂ) kacPaljutkinProjB =
      kacPaljutkinProjA ⊗ₜ[ℂ] kacPaljutkinProjB +
        kacPaljutkinProjB ⊗ₜ[ℂ] kacPaljutkinProjA := by
    have h1 := congrArg (Coalgebra.comul (R := ℂ)) hp_sum
    rw [map_add, Bialgebra.comul_one, Algebra.TensorProduct.one_def, ← hp_sum,
      TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_add, hΔA] at h1
    rw [eq_sub_of_add_eq' h1]
    abel
  exact isZ2GradedCStarHopfSplit_iff.mpr
    ⟨hpA_cen, hpB_cen, hpA_proj, hpB_proj, hpA_ne, hpB_ne, hpAB, hp_sum, hΔA, hΔB⟩

/-- Non-commutativity of `KacPaljutkinAlg` and its matrix block `kacPaljutkinProjB`, contrasted
with commutativity of the 4-dimensional abelian corner `kacPaljutkinProjA`. -/
theorem kacPaljutkin_noncommutative_and_corners :
    (∃ a b : KacPaljutkinAlg, a * b ≠ b * a) ∧
      (∀ a b : KacPaljutkinAlg,
        (kacPaljutkinProjA * a) * (kacPaljutkinProjA * b) =
          (kacPaljutkinProjA * b) * (kacPaljutkinProjA * a)) ∧
      (∃ a b : KacPaljutkinAlg,
        (kacPaljutkinProjB * a) * (kacPaljutkinProjB * b) ≠
          (kacPaljutkinProjB * b) * (kacPaljutkinProjB * a)) := by
  have hA : ∀ a b : KacPaljutkinAlg,
      (kacPaljutkinProjA * a) * (kacPaljutkinProjA * b) =
        (kacPaljutkinProjA * b) * (kacPaljutkinProjA * a) := fun a b ↦ by
    ext k
    · simp [mul_comm]
    · simp
  have hB : (kacPaljutkinProjB * kacPaljutkinMatUnit 0 1) *
      (kacPaljutkinProjB * kacPaljutkinMatUnit 1 0) ≠
      (kacPaljutkinProjB * kacPaljutkinMatUnit 1 0) *
      (kacPaljutkinProjB * kacPaljutkinMatUnit 0 1) := fun h ↦ by
    have h00 := congrArg (fun x : KacPaljutkinAlg ↦ x.mat 0 0) h
    simp [Matrix.mul_apply, Matrix.single] at h00
  exact ⟨⟨kacPaljutkinMatUnit 0 1, kacPaljutkinMatUnit 1 0, fun h ↦ hB (by
    have h00 := congrArg (fun x : KacPaljutkinAlg ↦ x.mat 0 0) h
    simp [Matrix.mul_apply, Matrix.single] at h00)⟩,
    hA, ⟨kacPaljutkinMatUnit 0 1, kacPaljutkinMatUnit 1 0, hB⟩⟩

/-- **Section 5.1 Theorem (`main.tex:741-747`)**: on the Kac--Paljutkin quantum group
$\mathfrak{G}_0$, no pure state $\omega \in \partial_e M_p(\mathfrak{G}_0)$ generates an ergodic
random walk. -/
theorem not_isErgodicWalk_of_mem_extremePoints_kacPaljutkin
    {ω : WeakDual ℂ KacPaljutkinAlg}
    (hω_pure : ω ∈ Set.extremePoints ℝ (TauCeti.stateSpace KacPaljutkinAlg)) :
    ¬ IsErgodicWalk ω :=
  (IsZ2GradedCStarHopfSplit.not_isErgodicWalk_of_mem_extremePoints
    isZ2GradedCStarHopfSplit_kacPaljutkin hω_pure).2

end KacPaljutkinZ2Split

end Papers.arxiv_2004_01234
