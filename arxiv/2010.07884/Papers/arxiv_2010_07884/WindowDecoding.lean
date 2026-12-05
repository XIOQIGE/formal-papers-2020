module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigorii Trofimiuk, Peter Trifonov, "Window
   Processing of Binary Polarization Kernels", arXiv:2010.07884 (v2),
   https://arxiv.org/abs/2010.07884. Original paper copyright (c) 2020-2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.PolarKernel.Arikan
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transition Matrix and Minimum-Span Form (Section III-A)

Formalization of Section III-A of Grigorii Trofimiuk and Peter Trifonov, *"Window Processing of
Binary Polarization Kernels"* (`arXiv:2010.07884v2`).

## Main declarations

- **Transition matrix & column tails**: `transitionMatrix`, `transitionMatrix_mul_self`,
  `isUnit_transitionMatrix`, `vecMul_transitionMatrix_eq_iff`, `lastNonzeroRow`,
  `lastNonzeroRow_spec`, `isUnit_of_injective_lastNonzeroRow`,
  `inputSymbol_eq_sum_le_lastNonzeroRow`, `transitionVar_eq_sum_lt_lastNonzeroRow`.
- **Minimum-span form**: `minSpanInitMatrix`, `IsMinSpanForm`, `minSpanMatrix`,
  `isMinSpanForm_minSpanMatrix`, `minSpanSpanIndex`, `minSpanWindowVarIndex`,
  `injective_minSpanWindowVarIndex`, `inputSymbol_eq_minSpanSum`, `transitionVar_eq_minSpanSum`,
  `vecMul_iff_forall_inputSymbol_eq_minSpanSum`,
  `vecMul_iff_forall_transitionVar_eq_minSpanSum`, `isMinSpanForm_of_injective_lastNonzeroRow`.

## Source correspondence

In Section III-A of `arXiv:2010.07884v2`:
- Eqs. (10)--(11): `transitionMatrix`, `lastNonzeroRow`,
  `inputSymbol_eq_sum_le_lastNonzeroRow`, `transitionVar_eq_sum_lt_lastNonzeroRow`.
- Eqs. (12)--(13): `minSpanInitMatrix`, `IsMinSpanForm`,
  `minSpanMatrix`, `isMinSpanForm_minSpanMatrix`, `minSpanWindowVarIndex`,
  `inputSymbol_eq_minSpanSum`, `transitionVar_eq_minSpanSum`,
  `isMinSpanForm_of_injective_lastNonzeroRow`.

## Formalization notes

None for Section III-A (`minSpanMatrix` handles kernels with repeated column tails $\tau_\phi$
as well as distinct column tails via `isMinSpanForm_of_injective_lastNonzeroRow`).
-/

public section

open scoped BigOperators Matrix
open Finset Matrix InformationTheory

namespace Papers.arxiv_2010_07884

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_ne_zero_iff (x : ZMod 2) : x ≠ 0 ↔ x = 1 := by
  rcases zmod2_cases x with rfl | rfl <;> decide

private lemma zmod2_ne_one_iff (x : ZMod 2) : x ≠ 1 ↔ x = 0 := by
  rcases zmod2_cases x with rfl | rfl <;> decide

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma rightEntry_congr {l : ℕ} (M : Matrix (Fin l) (Fin (2 * l)) (ZMod 2))
    (r : Fin l) {j₁ j₂ : Fin l} (hj : j₁ = j₂) :
    M r ⟨l + j₁.1, by omega⟩ = M r ⟨l + j₂.1, by omega⟩ := by
  subst hj; rfl

private lemma finset_max'_eq_of_eq {α : Type*} [LinearOrder α] {s₁ s₂ : Finset α}
    (h : s₁ = s₂) (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty) : s₁.max' h₁ = s₂.max' h₂ := by
  subst h; rfl

/-! ### 1. Transition Matrix and Column Tails -/

section TransitionMatrix

/-- Transition matrix $T = F_t K^{-1}$ relating the $2^t \times 2^t$ kernel $K$ to Arıkan's
$2^t \times 2^t$ matrix $F_t$. -/
noncomputable def transitionMatrix {t : ℕ}
    (K : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)) :
    Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2) :=
  polarTransformMatrix t * K⁻¹

/-- Definitional unfolding of `transitionMatrix`. -/
lemma transitionMatrix_def {t : ℕ} (K : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)) :
    transitionMatrix K = polarTransformMatrix t * K⁻¹ := (rfl)

/-- Pointwise evaluation of `transitionMatrix`. -/
@[simp, grind =]
theorem transitionMatrix_apply {t : ℕ} (K : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2))
    (i j : Fin (2 ^ t)) : transitionMatrix K i j = (polarTransformMatrix t * K⁻¹) i j := (rfl)

/-- Fundamental transition identity $T K = F_t$ for any invertible kernel $K$. -/
theorem transitionMatrix_mul_self {t : ℕ} {K : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)}
    (hK : IsUnit K) : transitionMatrix K * K = polarTransformMatrix t := by
  rw [transitionMatrix_def, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul K ((Matrix.isUnit_iff_isUnit_det K).mp hK), Matrix.mul_one]

/-- The transition matrix $T = F_t K^{-1}$ is invertible whenever $K$ is invertible. -/
theorem isUnit_transitionMatrix {t : ℕ} {K : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)}
    (hK : IsUnit K) : IsUnit (transitionMatrix K) := by
  have hKdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK
  have hFdet : IsUnit (polarTransformMatrix t).det :=
    (Matrix.isUnit_iff_isUnit_det (polarTransformMatrix t)).mp (isUnit_polarTransformMatrix t)
  refine ⟨⟨transitionMatrix K, K * (polarTransformMatrix t)⁻¹, ?_, ?_⟩, rfl⟩
  · rw [transitionMatrix_def, Matrix.mul_assoc, ← Matrix.mul_assoc K⁻¹,
      Matrix.nonsing_inv_mul K hKdet, Matrix.one_mul, Matrix.mul_nonsing_inv _ hFdet]
  · rw [transitionMatrix_def, Matrix.mul_assoc, ← Matrix.mul_assoc (polarTransformMatrix t)⁻¹,
      Matrix.nonsing_inv_mul _ hFdet, Matrix.one_mul, Matrix.mul_nonsing_inv K hKdet]

/-- Input-vector equivalence $u = v T \iff u K = v F_t$ for any invertible kernel $K$. -/
theorem vecMul_transitionMatrix_eq_iff {t : ℕ}
    {K : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)} (hK : IsUnit K)
    (u v : Fin (2 ^ t) → ZMod 2) :
    u = v ᵥ* transitionMatrix K ↔ u ᵥ* K = v ᵥ* polarTransformMatrix t := by
  constructor
  · rintro rfl
    rw [Matrix.vecMul_vecMul, transitionMatrix_mul_self hK]
  · intro h
    rw [← Matrix.vecMul_one u,
      ← Matrix.mul_nonsing_inv K ((Matrix.isUnit_iff_isUnit_det K).mp hK),
      ← Matrix.vecMul_vecMul, h, Matrix.vecMul_vecMul, ← transitionMatrix_def]

/-- Position $\tau_\phi$ of the last non-zero entry in column $\phi$ of `T` (or `0` if column $\phi$
is identically zero). -/
def lastNonzeroRow {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2)) (φ : Fin l) : Fin l :=
  let S := (Finset.univ : Finset (Fin l)).filter fun s ↦ T s φ = 1
  if hS : S.Nonempty then S.max' hS else ⟨0, φ.pos⟩

/-- Definitional unfolding of `lastNonzeroRow`. -/
lemma lastNonzeroRow_def {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2)) (φ : Fin l) :
    lastNonzeroRow T φ =
      let S := (Finset.univ : Finset (Fin l)).filter fun s ↦ T s φ = 1
      if hS : S.Nonempty then S.max' hS else ⟨0, φ.pos⟩ := (rfl)

/-- Specification of `lastNonzeroRow`: for an invertible matrix `T`, entry
`T (lastNonzeroRow T φ) φ` equals `1` and all entries strictly below `lastNonzeroRow T φ` in
column `φ` vanish. -/
theorem lastNonzeroRow_spec {l : ℕ} {T : Matrix (Fin l) (Fin l) (ZMod 2)} (hT : IsUnit T)
    (φ : Fin l) :
    T (lastNonzeroRow T φ) φ = 1 ∧ ∀ s : Fin l, lastNonzeroRow T φ < s → T s φ = 0 := by
  let S := (Finset.univ : Finset (Fin l)).filter fun s ↦ T s φ = 1
  have hS : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hcol : ∀ s : Fin l, T s φ = 0 := by
      intro s
      rw [← zmod2_ne_one_iff]
      intro hs1
      have hmem : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs1⟩
      rw [hne] at hmem
      exact Finset.notMem_empty s hmem
    have hdet0 : T.det = 0 := Matrix.det_eq_zero_of_column_eq_zero φ hcol
    have hunit := (Matrix.isUnit_iff_isUnit_det T).mp hT
    rw [hdet0] at hunit
    exact not_isUnit_zero hunit
  have hmax : lastNonzeroRow T φ = S.max' hS := by
    rw [lastNonzeroRow_def]
    dsimp only
    split_ifs with h
    · rfl
    · exact False.elim (h hS)
  rw [hmax]
  refine ⟨(Finset.mem_filter.mp (S.max'_mem hS)).2, fun s hs ↦ ?_⟩
  rw [← zmod2_ne_one_iff]
  intro hs1
  have hle : s ≤ S.max' hS := Finset.le_max' S s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs1⟩)
  exact (not_le_of_gt hs) hle

/-- Invertibility criterion: if each column `φ` of `T` has last `1` at `τ φ` and `τ` is injective,
then `T` is invertible. -/
theorem isUnit_of_injective_lastNonzeroRow {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2))
    (τ : Fin l → Fin l) (hτ : ∀ φ : Fin l, T (τ φ) φ = 1 ∧ ∀ s : Fin l, τ φ < s → T s φ = 0)
    (hinj : Function.Injective τ) : IsUnit T := by
  let τEquiv : Fin l ≃ Fin l := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hinj)
  let M : Matrix (Fin l) (Fin l) (ZMod 2) := T.submatrix id τEquiv.symm
  have htri : Matrix.BlockTriangular M id := by
    intro i j hij
    change T i (τEquiv.symm j) = 0
    have hij' : τ (τEquiv.symm j) < i := by
      have happeq : τ (τEquiv.symm j) = j := τEquiv.apply_symm_apply j
      rw [happeq]
      exact hij
    exact (hτ (τEquiv.symm j)).2 i hij'
  have hdetM : M.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    change T i (τEquiv.symm i) = 1
    nth_rw 1 [← τEquiv.apply_symm_apply i]
    exact (hτ (τEquiv.symm i)).1
  have hdet_rel : M.det = (Equiv.Perm.sign τEquiv.symm : ZMod 2) * T.det := by
    simpa [M] using Matrix.det_permute' τEquiv.symm T
  rw [hdetM] at hdet_rel
  rw [Matrix.isUnit_iff_isUnit_det]
  exact isUnit_iff_exists_inv.mpr
    ⟨(Equiv.Perm.sign τEquiv.symm : ZMod 2), by rw [mul_comm]; exact hdet_rel.symm⟩

/-- Input-symbol expansion $u_\phi = \sum_{s \le \tau_\phi,\, T_{s,\phi}=1} v_s$ for `u = v ᵥ* T`.
-/
theorem inputSymbol_eq_sum_le_lastNonzeroRow {l : ℕ}
    {T : Matrix (Fin l) (Fin l) (ZMod 2)} (hT : IsUnit T)
    {u v : Fin l → ZMod 2} (huv : u = v ᵥ* T) (φ : Fin l) :
    u φ =
      ∑ s ∈ Finset.univ.filter (fun s : Fin l ↦ s ≤ lastNonzeroRow T φ ∧ T s φ = 1), v s := by
  subst huv
  rw [Matrix.vecMul_eq_sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_subset
    (Finset.filter_subset (fun s : Fin l ↦ s ≤ lastNonzeroRow T φ ∧ T s φ = 1) Finset.univ)]
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [(Finset.mem_filter.mp hs).2.2, mul_one]
  · intro s _ hs
    rw [Finset.mem_filter, not_and, not_and] at hs
    by_cases hle : s ≤ lastNonzeroRow T φ
    · have hne1 : T s φ ≠ 1 := hs (Finset.mem_univ s) hle
      rw [(zmod2_ne_one_iff (T s φ)).mp hne1, mul_zero]
    · have hgt : lastNonzeroRow T φ < s := lt_of_not_ge hle
      rw [(lastNonzeroRow_spec hT φ).2 s hgt, mul_zero]

/-- Transition-variable expansion
$v_{\tau_\phi} = u_\phi + \sum_{s < \tau_\phi,\, T_{s,\phi}=1} v_s$ for `u = v ᵥ* T`. -/
theorem transitionVar_eq_sum_lt_lastNonzeroRow {l : ℕ}
    {T : Matrix (Fin l) (Fin l) (ZMod 2)} (hT : IsUnit T)
    {u v : Fin l → ZMod 2} (huv : u = v ᵥ* T) (φ : Fin l) :
    v (lastNonzeroRow T φ) =
      u φ + ∑ s ∈ Finset.univ.filter
        (fun s : Fin l ↦ s < lastNonzeroRow T φ ∧ T s φ = 1), v s := by
  set τ := lastNonzeroRow T φ
  have hspec := lastNonzeroRow_spec hT φ
  have hsplit : Finset.univ.filter (fun s : Fin l ↦ s ≤ τ ∧ T s φ = 1) =
      insert τ (Finset.univ.filter (fun s : Fin l ↦ s < τ ∧ T s φ = 1)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨hle, h1⟩
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hlt, h1⟩
    · rintro (rfl | ⟨hlt, h1⟩)
      · exact ⟨le_rfl, hspec.1⟩
      · exact ⟨le_of_lt hlt, h1⟩
  have hnotmem : τ ∉ Finset.univ.filter (fun s : Fin l ↦ s < τ ∧ T s φ = 1) := by
    simp [Finset.mem_filter]
  have hu := inputSymbol_eq_sum_le_lastNonzeroRow hT huv φ
  rw [hsplit, Finset.sum_insert hnotmem] at hu
  rw [hu, add_assoc, zmod2_add_self, add_zero]

end TransitionMatrix

/-! ### 2. Minimum-Span Form of the Parity-Check Matrix -/

section MinimumSpanForm

/-- Initial augmented parity-check matrix $\Theta' = (\mathbb{T} \mid I_l)$ of size
$l \times 2l$, where $\mathbb{T}_{i, r} = (T^{-1})_{l - 1 - r, i}$. -/
noncomputable def minSpanInitMatrix {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2)) :
    Matrix (Fin l) (Fin (2 * l)) (ZMod 2) :=
  Matrix.of fun i c ↦
    if hc : c.1 < l then T⁻¹ ⟨l - 1 - c.1, by omega⟩ i
    else if i.1 = c.1 - l then 1 else 0

/-- Definitional unfolding of `minSpanInitMatrix`. -/
lemma minSpanInitMatrix_def {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2)) :
    minSpanInitMatrix T = Matrix.of fun i c ↦
      if hc : c.1 < l then T⁻¹ ⟨l - 1 - c.1, by omega⟩ i
      else if i.1 = c.1 - l then 1 else 0 := (rfl)

/-- Left-block evaluation of `minSpanInitMatrix`. -/
@[simp, grind =]
theorem minSpanInitMatrix_apply_left {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2))
    (i r : Fin l) :
    minSpanInitMatrix T i ⟨r.1, by omega⟩ = T⁻¹ ⟨l - 1 - r.1, by omega⟩ i := by
  have hlt : (⟨r.1, by omega⟩ : Fin (2 * l)).1 < l := r.isLt
  rw [minSpanInitMatrix_def, Matrix.of_apply]
  simp only [hlt, ↓reduceDIte]

/-- Right-block evaluation of `minSpanInitMatrix`. -/
@[simp, grind =]
theorem minSpanInitMatrix_apply_right {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2))
    (i j : Fin l) :
    minSpanInitMatrix T i ⟨l + j.1, by omega⟩ = if i = j then 1 else 0 := by
  have hnot : ¬ ((⟨l + j.1, by omega⟩ : Fin (2 * l)).1 < l) := by dsimp only; omega
  rw [minSpanInitMatrix_def, Matrix.of_apply]
  simp only [hnot, ↓reduceDIte]
  have heq : (i.1 = (⟨l + j.1, by omega⟩ : Fin (2 * l)).1 - l) ↔ (i = j) := by
    rw [Fin.ext_iff]
    dsimp only
    omega
  simp_rw [heq]

/-- Minimum-span form predicate on an $l \times 2l$ binary matrix $\Theta$ associated with `T`:
row-equivalence to $\Theta' = (\mathbb{T} \mid I_l)$, upper-unitriangular left $l \times l$ block,
and strictly distinct right-block trailing `1` positions `z r ≥ l`. -/
def IsMinSpanForm {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2))
    (Θ : Matrix (Fin l) (Fin (2 * l)) (ZMod 2)) : Prop :=
  (∃ P : Matrix (Fin l) (Fin l) (ZMod 2), IsUnit P ∧ Θ = P * minSpanInitMatrix T) ∧
  (∀ r : Fin l, Θ r ⟨r.1, by omega⟩ = 1 ∧
    ∀ c : Fin l, c < r → Θ r ⟨c.1, by omega⟩ = 0) ∧
  (∃ z : Fin l → Fin (2 * l), Function.Injective z ∧
    ∀ r : Fin l, l ≤ (z r).1 ∧ Θ r (z r) = 1 ∧ ∀ c : Fin (2 * l), z r < c → Θ r c = 0)

/-- Definitional unfolding of `IsMinSpanForm`. -/
lemma isMinSpanForm_def {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2))
    (Θ : Matrix (Fin l) (Fin (2 * l)) (ZMod 2)) :
    IsMinSpanForm T Θ ↔
      (∃ P : Matrix (Fin l) (Fin l) (ZMod 2), IsUnit P ∧ Θ = P * minSpanInitMatrix T) ∧
      (∀ r : Fin l, Θ r ⟨r.1, by omega⟩ = 1 ∧
        ∀ c : Fin l, c < r → Θ r ⟨c.1, by omega⟩ = 0) ∧
      (∃ z : Fin l → Fin (2 * l), Function.Injective z ∧
        ∀ r : Fin l, l ≤ (z r).1 ∧ Θ r (z r) = 1 ∧
          ∀ c : Fin (2 * l), z r < c → Θ r c = 0) := Iff.rfl

private def revPerm (l : ℕ) : Equiv.Perm (Fin l) where
  toFun r := ⟨l - 1 - r.1, by omega⟩
  invFun r := ⟨l - 1 - r.1, by omega⟩
  left_inv r := Fin.ext (by dsimp only; omega)
  right_inv r := Fin.ext (by dsimp only; omega)

private def minSpanStartMatrix {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2)) :
    Matrix (Fin l) (Fin (2 * l)) (ZMod 2) :=
  Matrix.of fun r c ↦
    if hc : c.1 < l then if r.1 = c.1 then 1 else 0
    else T ⟨c.1 - l, by omega⟩ ⟨l - 1 - r.1, by omega⟩

private def rightTailCol {l : ℕ} (M : Matrix (Fin l) (Fin (2 * l)) (ZMod 2)) (r : Fin l) :
    Fin l :=
  let S := (Finset.univ : Finset (Fin l)).filter fun j ↦ M r ⟨l + j.1, by omega⟩ = 1
  if hS : S.Nonempty then S.max' hS else ⟨0, r.pos⟩

private def addRow {l : ℕ} (M : Matrix (Fin l) (Fin (2 * l)) (ZMod 2)) (r₁ r₂ : Fin l) :
    Matrix (Fin l) (Fin (2 * l)) (ZMod 2) :=
  Matrix.of fun r c ↦ if r = r₁ then M r₁ c + M r₂ c else M r c

private def tailMeasure {l : ℕ} (M : Matrix (Fin l) (Fin (2 * l)) (ZMod 2)) : ℕ :=
  ∑ r : Fin l, (rightTailCol M r).1

private def minSpanStep {l : ℕ}
    (M : Matrix (Fin l) (Fin (2 * l)) (ZMod 2)) : Matrix (Fin l) (Fin (2 * l)) (ZMod 2) :=
  let K := (Finset.univ : Finset (Fin (l * l))).filter fun k ↦
    let p := finProdFinEquiv.symm k
    p.1 < p.2 ∧ rightTailCol M p.1 = rightTailCol M p.2
  if hK : K.Nonempty then
    let p := finProdFinEquiv.symm (K.min' hK)
    addRow M p.1 p.2
  else M

/-- Constructive greedy Gaussian elimination producing a minimum-span form matrix $\Theta$ from
`(I_l ∣ \mathbb{T}^{-1})`. -/
def minSpanMatrix {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2)) :
    Matrix (Fin l) (Fin (2 * l)) (ZMod 2) :=
  let start : Matrix (Fin l) (Fin (2 * l)) (ZMod 2) :=
    Matrix.of fun r c ↦
      if hc : c.1 < l then if r.1 = c.1 then 1 else 0
      else T ⟨c.1 - l, by omega⟩ ⟨l - 1 - r.1, by omega⟩
  let tail : Matrix (Fin l) (Fin (2 * l)) (ZMod 2) → Fin l → Fin l := fun M r ↦
    let S := (Finset.univ : Finset (Fin l)).filter fun j ↦ M r ⟨l + j.1, by omega⟩ = 1
    if hS : S.Nonempty then S.max' hS else ⟨0, r.pos⟩
  let step : Matrix (Fin l) (Fin (2 * l)) (ZMod 2) → Matrix (Fin l) (Fin (2 * l)) (ZMod 2) :=
    fun M ↦
      let K := (Finset.univ : Finset (Fin (l * l))).filter fun k ↦
        let p := finProdFinEquiv.symm k
        p.1 < p.2 ∧ tail M p.1 = tail M p.2
      if hK : K.Nonempty then
        let p := finProdFinEquiv.symm (K.min' hK)
        Matrix.of fun r c ↦ if r = p.1 then M p.1 c + M p.2 c else M r c
      else M
  step^[l * l] start

private def MinSpanLoopInv {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2))
    (M : Matrix (Fin l) (Fin (2 * l)) (ZMod 2)) : Prop :=
  (∃ P : Matrix (Fin l) (Fin l) (ZMod 2), IsUnit P ∧ M = P * minSpanInitMatrix T) ∧
  (∀ r : Fin l, M r ⟨r.1, by omega⟩ = 1 ∧ ∀ c : Fin l, c < r → M r ⟨c.1, by omega⟩ = 0)

private lemma minSpanLoopInv_start {l : ℕ} {T : Matrix (Fin l) (Fin l) (ZMod 2)} (hT : IsUnit T) :
    MinSpanLoopInv T (minSpanStartMatrix T) := by
  let P₀ : Matrix (Fin l) (Fin l) (ZMod 2) := Tᵀ.submatrix (revPerm l) id
  have hP₀ : IsUnit P₀ := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : P₀.det = (Equiv.Perm.sign (revPerm l) : ZMod 2) * T.det := by
      rw [← Matrix.det_transpose T]
      simpa [P₀] using Matrix.det_permute (revPerm l) Tᵀ
    rw [hdet]
    exact ((Equiv.Perm.sign (revPerm l)).isUnit.map (Int.castRingHom (ZMod 2))).mul
      ((Matrix.isUnit_iff_isUnit_det T).mp hT)
  refine ⟨⟨P₀, hP₀, ?_⟩, fun r ↦ ⟨?_, fun c hc ↦ ?_⟩⟩
  · ext r c
    rw [minSpanStartMatrix, Matrix.of_apply, Matrix.mul_apply]
    by_cases hc : c.1 < l
    · simp only [hc, ↓reduceDIte]
      have hsum : (∑ i : Fin l, P₀ r i * minSpanInitMatrix T i c) =
          (T⁻¹ * T) ⟨l - 1 - c.1, by omega⟩ ⟨l - 1 - r.1, by omega⟩ := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have him : minSpanInitMatrix T i c = T⁻¹ ⟨l - 1 - c.1, by omega⟩ i := by
          rw [minSpanInitMatrix_def, Matrix.of_apply]
          simp only [hc, ↓reduceDIte]
        rw [him, mul_comm]
        rfl
      rw [hsum, Matrix.nonsing_inv_mul T ((Matrix.isUnit_iff_isUnit_det T).mp hT)]
      by_cases hrc : r.1 = c.1
      · have hidx : (⟨l - 1 - c.1, by omega⟩ : Fin l) = ⟨l - 1 - r.1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx, Matrix.one_apply_eq]
        simp only [hrc, ↓reduceIte]
      · have hidx : (⟨l - 1 - c.1, by omega⟩ : Fin l) ≠ ⟨l - 1 - r.1, by omega⟩ := by
          intro heq
          exact hrc (by have := congrArg Fin.val heq; dsimp only at this; omega)
        rw [Matrix.one_apply_ne hidx]
        simp only [hrc, ↓reduceIte]
    · simp only [hc, ↓reduceDIte]
      let j : Fin l := ⟨c.1 - l, by omega⟩
      have him : ∀ i : Fin l, minSpanInitMatrix T i c = if i = j then 1 else 0 := by
        intro i
        rw [minSpanInitMatrix_def, Matrix.of_apply]
        simp only [hc, ↓reduceDIte, Fin.ext_iff]
        rfl
      simp_rw [him]
      rw [Finset.sum_eq_single j]
      · simp [P₀, revPerm, j]
      · intro i _ hij
        simp only [hij, ↓reduceIte, mul_zero]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
  · have hlt : (⟨r.1, by omega⟩ : Fin (2 * l)).1 < l := r.isLt
    rw [minSpanStartMatrix, Matrix.of_apply]
    simp only [hlt, ↓reduceDIte, ↓reduceIte]
  · have hlt : (⟨c.1, by omega⟩ : Fin (2 * l)).1 < l := c.isLt
    have hne : r.1 ≠ (⟨c.1, by omega⟩ : Fin (2 * l)).1 := ne_of_gt hc
    rw [minSpanStartMatrix, Matrix.of_apply]
    simp only [hlt, ↓reduceDIte, hne, ↓reduceIte]

private lemma right_block_eq_of_mul {l : ℕ} (P : Matrix (Fin l) (Fin l) (ZMod 2))
    (T : Matrix (Fin l) (Fin l) (ZMod 2)) (r j : Fin l) :
    (P * minSpanInitMatrix T) r ⟨l + j.1, by omega⟩ = P r j := by
  rw [Matrix.mul_apply]
  simp_rw [minSpanInitMatrix_apply_right]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp only [hij, ↓reduceIte, mul_zero]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

private lemma rightTailCol_spec_of_inv {l : ℕ} {T : Matrix (Fin l) (Fin l) (ZMod 2)}
    {M : Matrix (Fin l) (Fin (2 * l)) (ZMod 2)} (hM : MinSpanLoopInv T M) (r : Fin l) :
    M r ⟨l + (rightTailCol M r).1, by omega⟩ = 1 ∧
      ∀ j : Fin l, rightTailCol M r < j → M r ⟨l + j.1, by omega⟩ = 0 := by
  obtain ⟨P, hP, rfl⟩ := hM.1
  let S := (Finset.univ : Finset (Fin l)).filter
    fun j ↦ (P * minSpanInitMatrix T) r ⟨l + j.1, by omega⟩ = 1
  have hS : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hrow : ∀ j : Fin l, P r j = 0 := by
      intro j
      rw [← right_block_eq_of_mul P T r j, ← zmod2_ne_one_iff]
      intro hj1
      have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj1⟩
      rw [hne] at hmem
      exact Finset.notMem_empty j hmem
    have hdet0 : P.det = 0 := Matrix.det_eq_zero_of_row_eq_zero r hrow
    have hunit := (Matrix.isUnit_iff_isUnit_det P).mp hP
    rw [hdet0] at hunit
    exact not_isUnit_zero hunit
  have hmax : rightTailCol (P * minSpanInitMatrix T) r = S.max' hS := by
    change (if h : S.Nonempty then S.max' h else ⟨0, r.pos⟩) = S.max' hS
    simp only [hS, ↓reduceDIte]
  have hmem : rightTailCol (P * minSpanInitMatrix T) r ∈ S := by
    rw [hmax]
    exact S.max'_mem hS
  refine ⟨(Finset.mem_filter.mp hmem).2, fun j hj ↦ ?_⟩
  rw [← zmod2_ne_one_iff]
  intro hj1
  have hle : j ≤ S.max' hS := Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj1⟩)
  rw [← hmax] at hle
  exact (not_le_of_gt hj) hle

private def transvectionMat (l : ℕ) (r₁ r₂ : Fin l) : Matrix (Fin l) (Fin l) (ZMod 2) :=
  Matrix.of fun a b ↦ (1 : Matrix (Fin l) (Fin l) (ZMod 2)) a b +
    if a = r₁ then if b = r₂ then 1 else 0 else 0

private lemma isUnit_transvectionMat {l : ℕ} {r₁ r₂ : Fin l} (h12 : r₁ < r₂) :
    IsUnit (transvectionMat l r₁ r₂) := by
  have htri : Matrix.BlockTriangular (transvectionMat l r₁ r₂) id := by
    intro a b hab
    rw [transvectionMat, Matrix.of_apply]
    have hne : a ≠ b := ne_of_gt hab
    have hnot : (if a = r₁ then if b = r₂ then (1 : ZMod 2) else 0 else 0) = 0 := by
      split_ifs with h1 h2
      · exfalso; exact (not_lt_of_gt hab) (h1 ▸ h2 ▸ h12)
      · rfl
      · rfl
    simp only [Matrix.one_apply, hne, ↓reduceIte, hnot, add_zero]
  have hdet : (transvectionMat l r₁ r₂).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    refine Finset.prod_eq_one fun a _ ↦ ?_
    rw [transvectionMat, Matrix.of_apply]
    have hnot : (if a = r₁ then if a = r₂ then (1 : ZMod 2) else 0 else 0) = 0 := by
      split_ifs with h1 h2
      · exfalso; exact (ne_of_lt h12) (h1.symm.trans h2)
      · rfl
      · rfl
    simp only [Matrix.one_apply_eq, hnot, add_zero]
  rw [Matrix.isUnit_iff_isUnit_det, hdet]
  exact isUnit_one

private lemma addRow_eq_mul {l : ℕ} (M : Matrix (Fin l) (Fin (2 * l)) (ZMod 2))
    {r₁ r₂ : Fin l} (_h12 : r₁ < r₂) :
    addRow M r₁ r₂ = transvectionMat l r₁ r₂ * M := by
  ext r c
  rw [addRow, Matrix.of_apply, Matrix.mul_apply]
  have hterm : ∀ b : Fin l, transvectionMat l r₁ r₂ r b * M b c =
      (1 : Matrix (Fin l) (Fin l) (ZMod 2)) r b * M b c +
        (if r = r₁ then if b = r₂ then 1 else 0 else 0) * M b c :=
    fun b ↦ by rw [transvectionMat, Matrix.of_apply, add_mul]
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 : (∑ b : Fin l, (1 : Matrix (Fin l) (Fin l) (ZMod 2)) r b * M b c) = M r c := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro b _ hbr
      rw [Matrix.one_apply_ne hbr.symm, zero_mul]
    · intro hr
      exact False.elim (hr (Finset.mem_univ r))
  rw [h1]
  by_cases hr : r = r₁
  · rw [hr]
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single r₂]
    · simp
    · intro b _ hb
      have hz : (if b = r₂ then (1 : ZMod 2) else 0) = 0 := by simp only [hb, ↓reduceIte]
      rw [hz, zero_mul]
    · intro hr₂
      exact False.elim (hr₂ (Finset.mem_univ r₂))
  · simp only [hr, ↓reduceIte]
    rw [Finset.sum_eq_zero]
    · rw [add_zero]
    · intro b _
      rw [zero_mul]

private lemma minSpanLoopInv_addRow {l : ℕ} {T : Matrix (Fin l) (Fin l) (ZMod 2)}
    {M : Matrix (Fin l) (Fin (2 * l)) (ZMod 2)} (hM : MinSpanLoopInv T M)
    (r₁ r₂ : Fin l) (h12 : r₁ < r₂) : MinSpanLoopInv T (addRow M r₁ r₂) := by
  obtain ⟨P, hP, rfl⟩ := hM.1
  refine ⟨⟨transvectionMat l r₁ r₂ * P, (isUnit_transvectionMat h12).mul hP, ?_⟩,
    fun r ↦ ⟨?_, fun c hc ↦ ?_⟩⟩
  · rw [addRow_eq_mul _ h12, Matrix.mul_assoc]
  · rw [addRow, Matrix.of_apply]
    by_cases hr : r = r₁
    · subst hr
      simp only [↓reduceIte]
      rw [(hM.2 r).1, (hM.2 r₂).2 r h12, add_zero]
    · simp only [hr, ↓reduceIte]
      exact (hM.2 r).1
  · rw [addRow, Matrix.of_apply]
    by_cases hr : r = r₁
    · subst hr
      simp only [↓reduceIte]
      rw [(hM.2 r).2 c hc, (hM.2 r₂).2 c (lt_trans hc h12), add_zero]
    · simp only [hr, ↓reduceIte]
      exact (hM.2 r).2 c hc

private lemma rightTailCol_addRow_of_ne {l : ℕ} (M : Matrix (Fin l) (Fin (2 * l)) (ZMod 2))
    (r₁ r₂ r : Fin l) (hr : r ≠ r₁) : rightTailCol (addRow M r₁ r₂) r = rightTailCol M r := by
  let S₁ := (Finset.univ : Finset (Fin l)).filter
    fun j ↦ addRow M r₁ r₂ r ⟨l + j.1, by omega⟩ = 1
  let S₂ := (Finset.univ : Finset (Fin l)).filter
    fun j ↦ M r ⟨l + j.1, by omega⟩ = 1
  have hset : S₁ = S₂ := by
    ext j
    simp [S₁, S₂, addRow, hr]
  change (if h1 : S₁.Nonempty then S₁.max' h1 else ⟨0, r.pos⟩) =
    if h2 : S₂.Nonempty then S₂.max' h2 else ⟨0, r.pos⟩
  by_cases h1 : S₁.Nonempty
  · have h2 : S₂.Nonempty := hset ▸ h1
    simp only [h1, h2, ↓reduceDIte]
    exact finset_max'_eq_of_eq hset h1 h2
  · have h2 : ¬ S₂.Nonempty := by rw [← hset]; exact h1
    simp only [h1, h2, ↓reduceDIte]

private lemma tailMeasure_addRow_lt {l : ℕ} {T : Matrix (Fin l) (Fin l) (ZMod 2)}
    {M : Matrix (Fin l) (Fin (2 * l)) (ZMod 2)} (hM : MinSpanLoopInv T M)
    (r₁ r₂ : Fin l) (h12 : r₁ < r₂) (htail : rightTailCol M r₁ = rightTailCol M r₂) :
    tailMeasure (addRow M r₁ r₂) + 1 ≤ tailMeasure M := by
  have hM' : MinSpanLoopInv T (addRow M r₁ r₂) := minSpanLoopInv_addRow hM r₁ r₂ h12
  have hspec1 := rightTailCol_spec_of_inv hM r₁
  have hspec2 := rightTailCol_spec_of_inv hM r₂
  have hspec' := rightTailCol_spec_of_inv hM' r₁
  set k := rightTailCol M r₁
  set k' := rightTailCol (addRow M r₁ r₂) r₁
  have hk2 : rightTailCol M r₂ = k := htail.symm
  have hlt : k' < k := by
    by_contra hge
    rw [not_lt] at hge
    have hone : M r₁ ⟨l + k'.1, by omega⟩ + M r₂ ⟨l + k'.1, by omega⟩ = 1 := by
      have h := hspec'.1
      change (if r₁ = r₁ then M r₁ ⟨l + k'.1, by omega⟩ + M r₂ ⟨l + k'.1, by omega⟩
        else M r₁ ⟨l + k'.1, by omega⟩) = 1 at h
      simp only [↓reduceIte] at h
      exact h
    rcases eq_or_lt_of_le hge with heq | hgt
    · have h1 : M r₁ ⟨l + k'.1, by omega⟩ = 1 :=
        (rightEntry_congr M r₁ heq).symm.trans hspec1.1
      have h2 : M r₂ ⟨l + k'.1, by omega⟩ = 1 :=
        (rightEntry_congr M r₂ (hk2.trans heq)).symm.trans hspec2.1
      rw [h1, h2] at hone
      exact absurd hone (by decide)
    · have h01 : M r₁ ⟨l + k'.1, by omega⟩ = 0 := hspec1.2 k' hgt
      have h02 : M r₂ ⟨l + k'.1, by omega⟩ = 0 := hspec2.2 k' (hk2 ▸ hgt)
      rw [h01, h02, add_zero] at hone
      exact absurd hone (by decide)
  have hsum1 : tailMeasure (addRow M r₁ r₂) =
      k'.1 + ∑ r ∈ Finset.univ.erase r₁, (rightTailCol (addRow M r₁ r₂) r).1 :=
    (Finset.add_sum_erase Finset.univ (fun r ↦ (rightTailCol (addRow M r₁ r₂) r).1)
      (Finset.mem_univ r₁)).symm
  have hsum2 : tailMeasure M =
      k.1 + ∑ r ∈ Finset.univ.erase r₁, (rightTailCol M r).1 :=
    (Finset.add_sum_erase Finset.univ (fun r ↦ (rightTailCol M r).1)
      (Finset.mem_univ r₁)).symm
  have herase : (∑ r ∈ Finset.univ.erase r₁, (rightTailCol (addRow M r₁ r₂) r).1) =
      ∑ r ∈ Finset.univ.erase r₁, (rightTailCol M r).1 := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [rightTailCol_addRow_of_ne M r₁ r₂ r (Finset.ne_of_mem_erase hr)]
  rw [hsum1, hsum2, herase]
  have hk_val : k'.1 + 1 ≤ k.1 := hlt
  omega

private lemma no_collision_of_tailMeasure_zero {l : ℕ} {T : Matrix (Fin l) (Fin l) (ZMod 2)}
    {M : Matrix (Fin l) (Fin (2 * l)) (ZMod 2)} (hM : MinSpanLoopInv T M)
    (h0 : tailMeasure M = 0) (r₁ r₂ : Fin l) (h12 : r₁ < r₂) :
    rightTailCol M r₁ ≠ rightTailCol M r₂ := by
  exfalso
  obtain ⟨P, hP, rfl⟩ := hM.1
  have hl : 1 < l := by omega
  let j₁ : Fin l := ⟨1, hl⟩
  have hcol : ∀ r : Fin l, P r j₁ = 0 := by
    intro r
    rw [← right_block_eq_of_mul P T r j₁]
    have hle0 : (rightTailCol (P * minSpanInitMatrix T) r).1 ≤
        tailMeasure (P * minSpanInitMatrix T) :=
      Finset.single_le_sum (f := fun x : Fin l ↦ (rightTailCol (P * minSpanInitMatrix T) x).1)
        (fun x _ ↦ Nat.zero_le _) (Finset.mem_univ r)
    have hr0 : (rightTailCol (P * minSpanInitMatrix T) r).1 = 0 := by omega
    have hltj : rightTailCol (P * minSpanInitMatrix T) r < j₁ := by
      change (rightTailCol (P * minSpanInitMatrix T) r).1 < 1
      omega
    exact (rightTailCol_spec_of_inv hM r).2 j₁ hltj
  have hdet0 : P.det = 0 := Matrix.det_eq_zero_of_column_eq_zero j₁ hcol
  have hunit := (Matrix.isUnit_iff_isUnit_det P).mp hP
  rw [hdet0] at hunit
  exact not_isUnit_zero hunit

private lemma isMinSpanForm_of_no_collision {l : ℕ} {T : Matrix (Fin l) (Fin l) (ZMod 2)}
    {M : Matrix (Fin l) (Fin (2 * l)) (ZMod 2)} (hM : MinSpanLoopInv T M)
    (hnocol : ∀ r₁ r₂ : Fin l, r₁ < r₂ → rightTailCol M r₁ ≠ rightTailCol M r₂) :
    IsMinSpanForm T M := by
  refine ⟨hM.1, hM.2, fun r ↦ ⟨l + (rightTailCol M r).1, by omega⟩, ?_, fun r ↦ ?_⟩
  · intro r₁ r₂ heq
    have htail : rightTailCol M r₁ = rightTailCol M r₂ :=
      Fin.ext (by have := congrArg Fin.val heq; dsimp only at this; omega)
    rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · exact False.elim (hnocol r₁ r₂ hlt htail)
    · rfl
    · exact False.elim (hnocol r₂ r₁ hgt htail.symm)
  · have hspec := rightTailCol_spec_of_inv hM r
    refine ⟨by dsimp only; omega, hspec.1, fun c hc ↦ ?_⟩
    have hc_ge : l ≤ c.1 := by
      change l + (rightTailCol M r).1 < c.1 at hc
      omega
    obtain ⟨j, hj⟩ : ∃ j : Fin l, ⟨l + j.1, by omega⟩ = c :=
      ⟨⟨c.1 - l, by omega⟩, Fin.ext (by dsimp only; omega)⟩
    have hltj : rightTailCol M r < j := by
      change (rightTailCol M r).1 < j.1
      have : l + (rightTailCol M r).1 < (⟨l + j.1, by omega⟩ : Fin (2 * l)).1 := hj ▸ hc
      dsimp only at this
      omega
    rw [← hj]
    exact hspec.2 j hltj

private lemma iterate_fixed {α : Type*} (f : α → α) (a : α) (ha : f a = a) :
    ∀ n : ℕ, f^[n] a = a
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ_apply, ha, iterate_fixed f a ha n]

private lemma isMinSpanForm_minSpanStep_iterate {l : ℕ} {T : Matrix (Fin l) (Fin l) (ZMod 2)} :
    ∀ (fuel : ℕ) (M : Matrix (Fin l) (Fin (2 * l)) (ZMod 2)),
      MinSpanLoopInv T M → tailMeasure M ≤ fuel → IsMinSpanForm T (minSpanStep^[fuel] M)
  | 0, M, hM, hle => by
    rw [Function.iterate_zero_apply]
    have h0 : tailMeasure M = 0 := by omega
    exact isMinSpanForm_of_no_collision hM (no_collision_of_tailMeasure_zero hM h0)
  | n + 1, M, hM, hle => by
    rw [Function.iterate_succ_apply]
    let K := (Finset.univ : Finset (Fin (l * l))).filter fun k ↦
      let p := finProdFinEquiv.symm k
      p.1 < p.2 ∧ rightTailCol M p.1 = rightTailCol M p.2
    by_cases hK : K.Nonempty
    · have hstep : minSpanStep M =
          addRow M (finProdFinEquiv.symm (K.min' hK)).1 (finProdFinEquiv.symm (K.min' hK)).2 := by
        change (if h : K.Nonempty then
          addRow M (finProdFinEquiv.symm (K.min' h)).1 (finProdFinEquiv.symm (K.min' h)).2
          else M) = _
        simp only [hK, ↓reduceDIte]
      have hp : (finProdFinEquiv.symm (K.min' hK)).1 < (finProdFinEquiv.symm (K.min' hK)).2 ∧
          rightTailCol M (finProdFinEquiv.symm (K.min' hK)).1 =
            rightTailCol M (finProdFinEquiv.symm (K.min' hK)).2 :=
        (Finset.mem_filter.mp (K.min'_mem hK)).2
      have hM' := minSpanLoopInv_addRow hM _ _ hp.1
      have hmeas := tailMeasure_addRow_lt hM _ _ hp.1 hp.2
      rw [hstep]
      exact isMinSpanForm_minSpanStep_iterate n _ hM' (by omega)
    · have hstep : minSpanStep M = M := by
        change (if h : K.Nonempty then
          addRow M (finProdFinEquiv.symm (K.min' h)).1 (finProdFinEquiv.symm (K.min' h)).2
          else M) = M
        simp only [hK, ↓reduceDIte]
      rw [hstep, iterate_fixed minSpanStep M hstep n]
      refine isMinSpanForm_of_no_collision hM fun r₁ r₂ h12 htail ↦ hK ?_
      refine ⟨finProdFinEquiv (r₁, r₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simpa using ⟨h12, htail⟩

/-- Correctness of constructive greedy elimination: for any invertible transition matrix `T`,
`minSpanMatrix T` is in minimum-span form. -/
theorem isMinSpanForm_minSpanMatrix {l : ℕ} {T : Matrix (Fin l) (Fin l) (ZMod 2)}
    (hT : IsUnit T) : IsMinSpanForm T (minSpanMatrix T) := by
  change IsMinSpanForm T (minSpanStep^[l * l] (minSpanStartMatrix T))
  refine isMinSpanForm_minSpanStep_iterate (l * l) (minSpanStartMatrix T)
    (minSpanLoopInv_start hT) ?_
  calc tailMeasure (minSpanStartMatrix T)
      = ∑ _r : Fin l, (rightTailCol (minSpanStartMatrix T) _r).1 := rfl
    _ ≤ ∑ _r : Fin l, l := Finset.sum_le_sum fun r _ ↦ le_of_lt (rightTailCol _ r).isLt
    _ = l * l := by simp

/-- Trailing `1` column index $z_r \in [2l]$ of row `r` of `Θ` (or `0` if row `r` is zero). -/
def minSpanSpanIndex {l : ℕ} (Θ : Matrix (Fin l) (Fin (2 * l)) (ZMod 2)) (r : Fin l) :
    Fin (2 * l) :=
  let S := (Finset.univ : Finset (Fin (2 * l))).filter fun c ↦ Θ r c = 1
  if hS : S.Nonempty then S.max' hS else ⟨0, Nat.mul_pos (by decide) r.pos⟩

/-- Definitional unfolding of `minSpanSpanIndex`. -/
lemma minSpanSpanIndex_def {l : ℕ} (Θ : Matrix (Fin l) (Fin (2 * l)) (ZMod 2)) (r : Fin l) :
    minSpanSpanIndex Θ r =
      let S := (Finset.univ : Finset (Fin (2 * l))).filter fun c ↦ Θ r c = 1
      if hS : S.Nonempty then S.max' hS else ⟨0, Nat.mul_pos (by decide) r.pos⟩ := (rfl)

/-- Specification of `minSpanSpanIndex` for any matrix `Θ` in minimum-span form. -/
theorem minSpanSpanIndex_spec {l : ℕ} {T : Matrix (Fin l) (Fin l) (ZMod 2)}
    {Θ : Matrix (Fin l) (Fin (2 * l)) (ZMod 2)} (hΘ : IsMinSpanForm T Θ) (r : Fin l) :
    l ≤ (minSpanSpanIndex Θ r).1 ∧ Θ r (minSpanSpanIndex Θ r) = 1 ∧
      ∀ c : Fin (2 * l), minSpanSpanIndex Θ r < c → Θ r c = 0 := by
  obtain ⟨z, _, hz⟩ := hΘ.2.2
  let S := (Finset.univ : Finset (Fin (2 * l))).filter fun c ↦ Θ r c = 1
  have hz_mem : z r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ (z r), (hz r).2.1⟩
  have hS : S.Nonempty := ⟨z r, hz_mem⟩
  have hmax : minSpanSpanIndex Θ r = S.max' hS := by
    change (if h : S.Nonempty then S.max' h else ⟨0, Nat.mul_pos (by decide) r.pos⟩) =
      S.max' hS
    simp only [hS, ↓reduceDIte]
  have heq : minSpanSpanIndex Θ r = z r := by
    rw [hmax]
    refine le_antisymm (not_lt.mp fun hgt ↦ ?_) (Finset.le_max' S (z r) hz_mem)
    have h0 : Θ r (S.max' hS) = 0 := (hz r).2.2 (S.max' hS) hgt
    have h1 : Θ r (S.max' hS) = 1 := (Finset.mem_filter.mp (S.max'_mem hS)).2
    rw [h0] at h1
    exact absurd h1 (by decide)
  rw [heq]
  exact hz r

/-- Injectivity of `minSpanSpanIndex Θ` when `Θ` is in minimum-span form. -/
theorem injective_minSpanSpanIndex {l : ℕ} {T : Matrix (Fin l) (Fin l) (ZMod 2)}
    {Θ : Matrix (Fin l) (Fin (2 * l)) (ZMod 2)} (hΘ : IsMinSpanForm T Θ) :
    Function.Injective (minSpanSpanIndex Θ) := by
  obtain ⟨z, hinj, hz⟩ := hΘ.2.2
  intro r₁ r₂ h
  have hspec1 := minSpanSpanIndex_spec hΘ r₁
  have hspec2 := minSpanSpanIndex_spec hΘ r₂
  have hz1 : minSpanSpanIndex Θ r₁ = z r₁ := by
    refine le_antisymm (not_lt.mp fun hgt ↦ ?_) (not_lt.mp fun hlt ↦ ?_)
    · have h0 := (hz r₁).2.2 _ hgt
      rw [hspec1.2.1] at h0
      exact absurd h0 (by decide)
    · have h0 := hspec1.2.2 _ hlt
      rw [(hz r₁).2.1] at h0
      exact absurd h0 (by decide)
  have hz2 : minSpanSpanIndex Θ r₂ = z r₂ := by
    refine le_antisymm (not_lt.mp fun hgt ↦ ?_) (not_lt.mp fun hlt ↦ ?_)
    · have h0 := (hz r₂).2.2 _ hgt
      rw [hspec2.2.1] at h0
      exact absurd h0 (by decide)
    · have h0 := hspec2.2.2 _ hlt
      rw [(hz r₂).2.1] at h0
      exact absurd h0 (by decide)
  exact hinj (hz1.symm.trans (h.trans hz2))

/-- Window variable index $\omega_\phi = z_{l - 1 - \phi} - l \in [l]$ associated with external
phase $\phi$ for a minimum-span matrix $\Theta$. -/
def minSpanWindowVarIndex {l : ℕ} (Θ : Matrix (Fin l) (Fin (2 * l)) (ZMod 2)) (φ : Fin l) :
    Fin l :=
  let idx := (minSpanSpanIndex Θ ⟨l - 1 - φ.1, by omega⟩).1 - l
  if h : idx < l then ⟨idx, h⟩ else ⟨0, φ.pos⟩

/-- Definitional unfolding of `minSpanWindowVarIndex`. -/
lemma minSpanWindowVarIndex_def {l : ℕ} (Θ : Matrix (Fin l) (Fin (2 * l)) (ZMod 2)) (φ : Fin l) :
    minSpanWindowVarIndex Θ φ =
      let idx := (minSpanSpanIndex Θ ⟨l - 1 - φ.1, by omega⟩).1 - l
      if h : idx < l then ⟨idx, h⟩ else ⟨0, φ.pos⟩ := (rfl)

/-- Value identity `(minSpanWindowVarIndex Θ φ).1 + l = (minSpanSpanIndex Θ ⟨l - 1 - φ.1, _⟩).1`
for any matrix `Θ` in minimum-span form. -/
theorem minSpanWindowVarIndex_val {l : ℕ} {T : Matrix (Fin l) (Fin l) (ZMod 2)}
    {Θ : Matrix (Fin l) (Fin (2 * l)) (ZMod 2)} (hΘ : IsMinSpanForm T Θ) (φ : Fin l) :
    (minSpanWindowVarIndex Θ φ).1 =
      (minSpanSpanIndex Θ ⟨l - 1 - φ.1, by omega⟩).1 - l := by
  have hspec := minSpanSpanIndex_spec hΘ ⟨l - 1 - φ.1, by omega⟩
  have hlt : (minSpanSpanIndex Θ ⟨l - 1 - φ.1, by omega⟩).1 - l < l := by
    have h2 : (minSpanSpanIndex Θ ⟨l - 1 - φ.1, by omega⟩).1 < 2 * l :=
      (minSpanSpanIndex Θ _).isLt
    omega
  change (if h : (minSpanSpanIndex Θ ⟨l - 1 - φ.1, by omega⟩).1 - l < l then
    (⟨(minSpanSpanIndex Θ ⟨l - 1 - φ.1, by omega⟩).1 - l, h⟩ : Fin l) else ⟨0, φ.pos⟩).1 = _
  simp only [hlt, ↓reduceDIte]

/-- Injectivity of $\phi \mapsto \omega_\phi$ for any matrix `Θ` in minimum-span form. -/
theorem injective_minSpanWindowVarIndex {l : ℕ} {T : Matrix (Fin l) (Fin l) (ZMod 2)}
    {Θ : Matrix (Fin l) (Fin (2 * l)) (ZMod 2)} (hΘ : IsMinSpanForm T Θ) :
    Function.Injective (minSpanWindowVarIndex Θ) := by
  intro φ₁ φ₂ h
  have h1 := minSpanWindowVarIndex_val hΘ φ₁
  have h2 := minSpanWindowVarIndex_val hΘ φ₂
  have hge1 := (minSpanSpanIndex_spec hΘ ⟨l - 1 - φ₁.1, by omega⟩).1
  have hge2 := (minSpanSpanIndex_spec hΘ ⟨l - 1 - φ₂.1, by omega⟩).1
  have hval : (minSpanSpanIndex Θ ⟨l - 1 - φ₁.1, by omega⟩).1 =
      (minSpanSpanIndex Θ ⟨l - 1 - φ₂.1, by omega⟩).1 := by
    have hvw : (minSpanWindowVarIndex Θ φ₁).1 = (minSpanWindowVarIndex Θ φ₂).1 :=
      congrArg Fin.val h
    omega
  have hr : (⟨l - 1 - φ₁.1, by omega⟩ : Fin l) = ⟨l - 1 - φ₂.1, by omega⟩ :=
    injective_minSpanSpanIndex hΘ (Fin.ext hval)
  exact Fin.ext (by have := congrArg Fin.val hr; dsimp only at this; omega)

private def uvInterleave {l : ℕ} (u v : Fin l → ZMod 2) : Fin (2 * l) → ZMod 2 :=
  fun c ↦ if hc : c.1 < l then u ⟨l - 1 - c.1, by omega⟩ else v ⟨c.1 - l, by omega⟩

private def twoMulEquiv (l : ℕ) : Fin l ⊕ Fin l ≃ Fin (2 * l) where
  toFun
    | Sum.inl c => ⟨c.1, by omega⟩
    | Sum.inr j => ⟨l + j.1, by omega⟩
  invFun k := if hk : k.1 < l then Sum.inl ⟨k.1, hk⟩ else Sum.inr ⟨k.1 - l, by omega⟩
  left_inv x := by
    rcases x with c | j
    · simp [c.2]
    · have hnot : ¬ (l + j.1 < l) := by omega
      simp [hnot]
  right_inv k := by
    by_cases hk : k.1 < l
    · ext; simp [hk]
    · ext; simp [hk]; omega

private lemma minSpanInitMatrix_mulVec_uvInterleave {l : ℕ}
    (T : Matrix (Fin l) (Fin l) (ZMod 2)) (u v : Fin l → ZMod 2) (i : Fin l) :
    (minSpanInitMatrix T *ᵥ uvInterleave u v) i = (u ᵥ* T⁻¹) i + v i := by
  rw [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp (twoMulEquiv l)
    (fun k ↦ minSpanInitMatrix T i k * uvInterleave u v k)]
  rw [Fintype.sum_sum_type]
  have hleft : (∑ c : Fin l, minSpanInitMatrix T i (twoMulEquiv l (Sum.inl c)) *
      uvInterleave u v (twoMulEquiv l (Sum.inl c))) = (u ᵥ* T⁻¹) i := by
    have hterm : ∀ c : Fin l, minSpanInitMatrix T i (twoMulEquiv l (Sum.inl c)) *
        uvInterleave u v (twoMulEquiv l (Sum.inl c)) =
        T⁻¹ ⟨l - 1 - c.1, by omega⟩ i * u ⟨l - 1 - c.1, by omega⟩ := by
      intro c
      have hlt : (twoMulEquiv l (Sum.inl c)).1 < l := by simp [twoMulEquiv]
      have heq1 : minSpanInitMatrix T i (twoMulEquiv l (Sum.inl c)) =
          T⁻¹ ⟨l - 1 - c.1, by omega⟩ i := by
        simp [twoMulEquiv]
      have heq2 : uvInterleave u v (twoMulEquiv l (Sum.inl c)) =
          u ⟨l - 1 - c.1, by omega⟩ := by
        rw [uvInterleave]
        simp only [hlt, ↓reduceDIte]
        rfl
      rw [heq1, heq2]
    simp_rw [hterm]
    rw [Fintype.sum_equiv (revPerm l)
      (fun c : Fin l ↦ T⁻¹ ⟨l - 1 - c.1, by omega⟩ i * u ⟨l - 1 - c.1, by omega⟩)
      (fun s : Fin l ↦ T⁻¹ s i * u s) (fun _ ↦ rfl), Matrix.vecMul_eq_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  have hright : (∑ j : Fin l, minSpanInitMatrix T i (twoMulEquiv l (Sum.inr j)) *
      uvInterleave u v (twoMulEquiv l (Sum.inr j))) = v i := by
    have hterm : ∀ j : Fin l, minSpanInitMatrix T i (twoMulEquiv l (Sum.inr j)) *
        uvInterleave u v (twoMulEquiv l (Sum.inr j)) = (if i = j then 1 else 0) * v j := by
      intro j
      have hnot : ¬ ((twoMulEquiv l (Sum.inr j)).1 < l) := by simp [twoMulEquiv]
      have heq1 : minSpanInitMatrix T i (twoMulEquiv l (Sum.inr j)) =
          if i = j then 1 else 0 := by
        simp [twoMulEquiv]
      have heq2 : uvInterleave u v (twoMulEquiv l (Sum.inr j)) = v j := by
        rw [uvInterleave]
        simp only [hnot, ↓reduceDIte]
        refine congrArg v (Fin.ext ?_)
        simp [twoMulEquiv]
      rw [heq1, heq2]
    simp_rw [hterm]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hij
      simp only [hij.symm, ↓reduceIte, zero_mul]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  rw [hleft, hright]

private lemma minSpan_mulVec_uvInterleave_eq_zero_iff {l : ℕ}
    {T : Matrix (Fin l) (Fin l) (ZMod 2)} (hT : IsUnit T)
    {Θ : Matrix (Fin l) (Fin (2 * l)) (ZMod 2)} (hΘ : IsMinSpanForm T Θ)
    (u v : Fin l → ZMod 2) :
    Θ *ᵥ uvInterleave u v = 0 ↔ u = v ᵥ* T := by
  obtain ⟨P, hP, rfl⟩ := hΘ.1
  have hP_inj : P *ᵥ (minSpanInitMatrix T *ᵥ uvInterleave u v) = 0 ↔
      minSpanInitMatrix T *ᵥ uvInterleave u v = 0 := by
    constructor
    · intro h
      calc minSpanInitMatrix T *ᵥ uvInterleave u v
          = (1 : Matrix (Fin l) (Fin l) (ZMod 2)) *ᵥ
              (minSpanInitMatrix T *ᵥ uvInterleave u v) := by rw [Matrix.one_mulVec]
        _ = (P⁻¹ * P) *ᵥ (minSpanInitMatrix T *ᵥ uvInterleave u v) := by
            rw [Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP)]
        _ = P⁻¹ *ᵥ (P *ᵥ (minSpanInitMatrix T *ᵥ uvInterleave u v)) := by
            rw [← Matrix.mulVec_mulVec]
        _ = 0 := by rw [h, Matrix.mulVec_zero]
    · intro h
      rw [h, Matrix.mulVec_zero]
  rw [← Matrix.mulVec_mulVec, hP_inj]
  have hinit : minSpanInitMatrix T *ᵥ uvInterleave u v = 0 ↔ v = u ᵥ* T⁻¹ := by
    rw [funext_iff, funext_iff]
    refine forall_congr' fun i ↦ ?_
    rw [Pi.zero_apply, minSpanInitMatrix_mulVec_uvInterleave]
    rcases zmod2_cases ((u ᵥ* T⁻¹) i) with ha | ha <;>
      rcases zmod2_cases (v i) with hb | hb <;>
      rw [ha, hb] <;> decide
  rw [hinit]
  have hTdet := (Matrix.isUnit_iff_isUnit_det T).mp hT
  constructor
  · rintro rfl
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul T hTdet, Matrix.vecMul_one]
  · rintro rfl
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv T hTdet, Matrix.vecMul_one]

private lemma minSpan_mulVec_uvInterleave_row_eq {l : ℕ}
    {T : Matrix (Fin l) (Fin l) (ZMod 2)} {Θ : Matrix (Fin l) (Fin (2 * l)) (ZMod 2)}
    (hΘ : IsMinSpanForm T Θ) (u v : Fin l → ZMod 2) (φ : Fin l) :
    (Θ *ᵥ uvInterleave u v) ⟨l - 1 - φ.1, by omega⟩ =
      u φ +
        ((∑ s ∈ Finset.univ.filter (fun s : Fin l ↦ s < φ),
          u s * Θ ⟨l - 1 - φ.1, by omega⟩ ⟨l - 1 - s.1, by omega⟩) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ j ≤ minSpanWindowVarIndex Θ φ),
          v j * Θ ⟨l - 1 - φ.1, by omega⟩ ⟨l + j.1, by omega⟩)) := by
  set r : Fin l := ⟨l - 1 - φ.1, by omega⟩
  rw [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp (twoMulEquiv l) (fun k ↦ Θ r k * uvInterleave u v k),
    Fintype.sum_sum_type]
  have hleft_all : (∑ c : Fin l, Θ r (twoMulEquiv l (Sum.inl c)) *
      uvInterleave u v (twoMulEquiv l (Sum.inl c))) =
      ∑ s : Fin l, u s * Θ r ⟨l - 1 - s.1, by omega⟩ := by
    have hterm : ∀ c : Fin l, Θ r (twoMulEquiv l (Sum.inl c)) *
        uvInterleave u v (twoMulEquiv l (Sum.inl c)) =
        Θ r ⟨l - 1 - (⟨l - 1 - c.1, by omega⟩ : Fin l).1, by omega⟩ *
          u ⟨l - 1 - c.1, by omega⟩ := by
      intro c
      have hlt : (twoMulEquiv l (Sum.inl c)).1 < l := by simp [twoMulEquiv]
      have hc1 : twoMulEquiv l (Sum.inl c) =
          ⟨l - 1 - (⟨l - 1 - c.1, by omega⟩ : Fin l).1, by omega⟩ :=
        Fin.ext (by simp only [twoMulEquiv, Equiv.coe_fn_mk]; have := c.2; omega)
      have hc2 : uvInterleave u v (twoMulEquiv l (Sum.inl c)) =
          u ⟨l - 1 - c.1, by omega⟩ := by
        rw [uvInterleave]
        simp only [hlt, ↓reduceDIte]
        rfl
      rw [hc2, hc1]
    simp_rw [hterm]
    rw [Fintype.sum_equiv (revPerm l)
      (fun c : Fin l ↦ Θ r ⟨l - 1 - (⟨l - 1 - c.1, by omega⟩ : Fin l).1, by omega⟩ *
        u ⟨l - 1 - c.1, by omega⟩)
      (fun s : Fin l ↦ Θ r ⟨l - 1 - s.1, by omega⟩ * u s) (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  have hleft_le : (∑ s : Fin l, u s * Θ r ⟨l - 1 - s.1, by omega⟩) =
      ∑ s ∈ Finset.univ.filter (fun s : Fin l ↦ s ≤ φ),
        u s * Θ r ⟨l - 1 - s.1, by omega⟩ := by
    rw [← Finset.sum_subset
      (Finset.filter_subset (fun s : Fin l ↦ s ≤ φ) Finset.univ)]
    intro s _ hs
    rw [Finset.mem_filter, not_and] at hs
    have hgt : φ < s := lt_of_not_ge (hs (Finset.mem_univ s))
    have hlt_r : (⟨l - 1 - s.1, by omega⟩ : Fin l) < r := by
      change l - 1 - s.1 < l - 1 - φ.1
      have : φ.1 < s.1 := hgt
      have : s.1 < l := s.isLt
      omega
    rw [(hΘ.2.1 r).2 ⟨l - 1 - s.1, by omega⟩ hlt_r, mul_zero]
  have hleft_split : (∑ s ∈ Finset.univ.filter (fun s : Fin l ↦ s ≤ φ),
      u s * Θ r ⟨l - 1 - s.1, by omega⟩) =
      u φ + ∑ s ∈ Finset.univ.filter (fun s : Fin l ↦ s < φ),
        u s * Θ r ⟨l - 1 - s.1, by omega⟩ := by
    have hset : Finset.univ.filter (fun s : Fin l ↦ s ≤ φ) =
        insert φ (Finset.univ.filter (fun s : Fin l ↦ s < φ)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact le_iff_eq_or_lt
    have hnot : φ ∉ Finset.univ.filter (fun s : Fin l ↦ s < φ) := by simp
    rw [hset, Finset.sum_insert hnot]
    have hdiag : Θ r ⟨l - 1 - φ.1, by omega⟩ = 1 := (hΘ.2.1 r).1
    rw [hdiag, mul_one]
  have hright_all : (∑ j : Fin l, Θ r (twoMulEquiv l (Sum.inr j)) *
      uvInterleave u v (twoMulEquiv l (Sum.inr j))) =
      ∑ j : Fin l, v j * Θ r ⟨l + j.1, by omega⟩ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnot : ¬ ((twoMulEquiv l (Sum.inr j)).1 < l) := by simp [twoMulEquiv]
    have hj1 : twoMulEquiv l (Sum.inr j) = ⟨l + j.1, by omega⟩ := rfl
    have hj2 : uvInterleave u v (twoMulEquiv l (Sum.inr j)) = v j := by
      rw [uvInterleave]
      simp only [hnot, ↓reduceDIte]
      refine congrArg v (Fin.ext ?_)
      simp [twoMulEquiv]
    rw [hj2, hj1, mul_comm]
  have hright_le : (∑ j : Fin l, v j * Θ r ⟨l + j.1, by omega⟩) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ j ≤ minSpanWindowVarIndex Θ φ),
        v j * Θ r ⟨l + j.1, by omega⟩ := by
    rw [← Finset.sum_subset
      (Finset.filter_subset (fun j : Fin l ↦ j ≤ minSpanWindowVarIndex Θ φ) Finset.univ)]
    intro j _ hj
    rw [Finset.mem_filter, not_and] at hj
    have hgt : minSpanWindowVarIndex Θ φ < j := lt_of_not_ge (hj (Finset.mem_univ j))
    have hspec := minSpanSpanIndex_spec hΘ r
    have hval := minSpanWindowVarIndex_val hΘ φ
    have hlt_z : minSpanSpanIndex Θ r < ⟨l + j.1, by omega⟩ := by
      change (minSpanSpanIndex Θ r).1 < l + j.1
      have h1 : (minSpanWindowVarIndex Θ φ).1 < j.1 := hgt
      have h2 : l ≤ (minSpanSpanIndex Θ r).1 := hspec.1
      have h3 : (minSpanWindowVarIndex Θ φ).1 = (minSpanSpanIndex Θ r).1 - l := hval
      omega
    rw [hspec.2.2 ⟨l + j.1, by omega⟩ hlt_z, mul_zero]
  rw [hleft_all, hleft_le, hleft_split, hright_all, hright_le, add_assoc]

/-- Row-wise minimum-span input expansion
$u_\phi = \sum_{s < \phi} u_s \Theta_{l-1-\phi, l-1-s} +
\sum_{j \le \omega_\phi} v_j \Theta_{l-1-\phi, l+j}$. -/
theorem inputSymbol_eq_minSpanSum {l : ℕ} {T : Matrix (Fin l) (Fin l) (ZMod 2)} (hT : IsUnit T)
    {Θ : Matrix (Fin l) (Fin (2 * l)) (ZMod 2)} (hΘ : IsMinSpanForm T Θ)
    {u v : Fin l → ZMod 2} (huv : u = v ᵥ* T) (φ : Fin l) :
    u φ =
      (∑ s ∈ Finset.univ.filter (fun s : Fin l ↦ s < φ),
        u s * Θ ⟨l - 1 - φ.1, by omega⟩ ⟨l - 1 - s.1, by omega⟩) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ j ≤ minSpanWindowVarIndex Θ φ),
        v j * Θ ⟨l - 1 - φ.1, by omega⟩ ⟨l + j.1, by omega⟩) := by
  have hzero : (Θ *ᵥ uvInterleave u v) ⟨l - 1 - φ.1, by omega⟩ = 0 :=
    congrFun ((minSpan_mulVec_uvInterleave_eq_zero_iff hT hΘ u v).mpr huv) _
  rw [minSpan_mulVec_uvInterleave_row_eq hΘ u v φ] at hzero
  set R := (∑ s ∈ Finset.univ.filter (fun s : Fin l ↦ s < φ),
      u s * Θ ⟨l - 1 - φ.1, by omega⟩ ⟨l - 1 - s.1, by omega⟩) +
    (∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ j ≤ minSpanWindowVarIndex Θ φ),
      v j * Θ ⟨l - 1 - φ.1, by omega⟩ ⟨l + j.1, by omega⟩)
  rcases zmod2_cases (u φ) with ha | ha <;> rcases zmod2_cases R with hb | hb <;>
    rw [ha, hb] at hzero ⊢ <;> simp_all

/-- Row-wise minimum-span transition-variable expansion
$v_{\omega_\phi} = \sum_{s \le \phi} u_s \Theta_{l-1-\phi, l-1-s} +
\sum_{j < \omega_\phi} v_j \Theta_{l-1-\phi, l+j}$. -/
theorem transitionVar_eq_minSpanSum {l : ℕ} {T : Matrix (Fin l) (Fin l) (ZMod 2)} (hT : IsUnit T)
    {Θ : Matrix (Fin l) (Fin (2 * l)) (ZMod 2)} (hΘ : IsMinSpanForm T Θ)
    {u v : Fin l → ZMod 2} (huv : u = v ᵥ* T) (φ : Fin l) :
    v (minSpanWindowVarIndex Θ φ) =
      (∑ s ∈ Finset.univ.filter (fun s : Fin l ↦ s ≤ φ),
        u s * Θ ⟨l - 1 - φ.1, by omega⟩ ⟨l - 1 - s.1, by omega⟩) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ j < minSpanWindowVarIndex Θ φ),
        v j * Θ ⟨l - 1 - φ.1, by omega⟩ ⟨l + j.1, by omega⟩) := by
  have hu := inputSymbol_eq_minSpanSum hT hΘ huv φ
  set r : Fin l := ⟨l - 1 - φ.1, by omega⟩
  set ωφ := minSpanWindowVarIndex Θ φ
  have hsplit_u : Finset.univ.filter (fun s : Fin l ↦ s ≤ φ) =
      insert φ (Finset.univ.filter (fun s : Fin l ↦ s < φ)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact le_iff_eq_or_lt
  have hnot_u : φ ∉ Finset.univ.filter (fun s : Fin l ↦ s < φ) := by simp
  have hdiag_u : Θ r ⟨l - 1 - φ.1, by omega⟩ = 1 := (hΘ.2.1 r).1
  have hsplit_v : Finset.univ.filter (fun j : Fin l ↦ j ≤ ωφ) =
      insert ωφ (Finset.univ.filter (fun j : Fin l ↦ j < ωφ)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact le_iff_eq_or_lt
  have hnot_v : ωφ ∉ Finset.univ.filter (fun j : Fin l ↦ j < ωφ) := by simp
  have hspec := minSpanSpanIndex_spec hΘ r
  have hval := minSpanWindowVarIndex_val hΘ φ
  have hz_eq : (⟨l + ωφ.1, by omega⟩ : Fin (2 * l)) = minSpanSpanIndex Θ r := by
    refine Fin.ext ?_
    dsimp only
    have h1 := hspec.1
    have h2 : ωφ.1 = (minSpanSpanIndex Θ r).1 - l := hval
    omega
  have hdiag_v : Θ r ⟨l + ωφ.1, by omega⟩ = 1 := hz_eq ▸ hspec.2.1
  rw [hsplit_u, Finset.sum_insert hnot_u, hdiag_u, mul_one]
  rw [hsplit_v, Finset.sum_insert hnot_v, hdiag_v, mul_one] at hu
  set S_u := ∑ s ∈ Finset.univ.filter (fun s : Fin l ↦ s < φ),
    u s * Θ r ⟨l - 1 - s.1, by omega⟩
  set S_v := ∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ j < ωφ),
    v j * Θ r ⟨l + j.1, by omega⟩
  change u φ = S_u + (v ωφ + S_v) at hu
  change v ωφ = (u φ + S_u) + S_v
  rcases zmod2_cases (u φ) with ha | ha <;> rcases zmod2_cases (v ωφ) with hb | hb <;>
    rcases zmod2_cases S_u with hc | hc <;> rcases zmod2_cases S_v with hd | hd <;>
    rw [ha, hb, hc, hd] at hu ⊢ <;> revert hu <;> decide

/-- Complete characterization of `u = v ᵥ* T` via the minimum-span input equations. -/
theorem vecMul_iff_forall_inputSymbol_eq_minSpanSum {l : ℕ}
    {T : Matrix (Fin l) (Fin l) (ZMod 2)} (hT : IsUnit T)
    {Θ : Matrix (Fin l) (Fin (2 * l)) (ZMod 2)} (hΘ : IsMinSpanForm T Θ)
    (u v : Fin l → ZMod 2) :
    u = v ᵥ* T ↔ ∀ φ : Fin l,
      u φ =
        (∑ s ∈ Finset.univ.filter (fun s : Fin l ↦ s < φ),
          u s * Θ ⟨l - 1 - φ.1, by omega⟩ ⟨l - 1 - s.1, by omega⟩) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ j ≤ minSpanWindowVarIndex Θ φ),
          v j * Θ ⟨l - 1 - φ.1, by omega⟩ ⟨l + j.1, by omega⟩) := by
  constructor
  · exact inputSymbol_eq_minSpanSum hT hΘ
  · intro h
    rw [← minSpan_mulVec_uvInterleave_eq_zero_iff hT hΘ u v, funext_iff]
    intro r
    let φ : Fin l := ⟨l - 1 - r.1, by omega⟩
    have hr : (⟨l - 1 - φ.1, by omega⟩ : Fin l) = r := Fin.ext (by dsimp [φ]; omega)
    rw [← hr, minSpan_mulVec_uvInterleave_row_eq hΘ u v φ, ← h φ, zmod2_add_self, Pi.zero_apply]

/-- Complete characterization of `u = v ᵥ* T` via the minimum-span transition-variable
equations. -/
theorem vecMul_iff_forall_transitionVar_eq_minSpanSum {l : ℕ}
    {T : Matrix (Fin l) (Fin l) (ZMod 2)} (hT : IsUnit T)
    {Θ : Matrix (Fin l) (Fin (2 * l)) (ZMod 2)} (hΘ : IsMinSpanForm T Θ)
    (u v : Fin l → ZMod 2) :
    u = v ᵥ* T ↔ ∀ φ : Fin l,
      v (minSpanWindowVarIndex Θ φ) =
        (∑ s ∈ Finset.univ.filter (fun s : Fin l ↦ s ≤ φ),
          u s * Θ ⟨l - 1 - φ.1, by omega⟩ ⟨l - 1 - s.1, by omega⟩) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ j < minSpanWindowVarIndex Θ φ),
          v j * Θ ⟨l - 1 - φ.1, by omega⟩ ⟨l + j.1, by omega⟩) := by
  rw [vecMul_iff_forall_inputSymbol_eq_minSpanSum hT hΘ u v]
  refine forall_congr' fun φ ↦ ?_
  set r : Fin l := ⟨l - 1 - φ.1, by omega⟩
  set ωφ := minSpanWindowVarIndex Θ φ
  have hsplit_u : Finset.univ.filter (fun s : Fin l ↦ s ≤ φ) =
      insert φ (Finset.univ.filter (fun s : Fin l ↦ s < φ)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact le_iff_eq_or_lt
  have hnot_u : φ ∉ Finset.univ.filter (fun s : Fin l ↦ s < φ) := by simp
  have hdiag_u : Θ r ⟨l - 1 - φ.1, by omega⟩ = 1 := (hΘ.2.1 r).1
  have hsplit_v : Finset.univ.filter (fun j : Fin l ↦ j ≤ ωφ) =
      insert ωφ (Finset.univ.filter (fun j : Fin l ↦ j < ωφ)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact le_iff_eq_or_lt
  have hnot_v : ωφ ∉ Finset.univ.filter (fun j : Fin l ↦ j < ωφ) := by simp
  have hspec := minSpanSpanIndex_spec hΘ r
  have hval := minSpanWindowVarIndex_val hΘ φ
  have hz_eq : (⟨l + ωφ.1, by omega⟩ : Fin (2 * l)) = minSpanSpanIndex Θ r := by
    refine Fin.ext ?_
    dsimp only
    have h1 := hspec.1
    have h2 : ωφ.1 = (minSpanSpanIndex Θ r).1 - l := hval
    omega
  have hdiag_v : Θ r ⟨l + ωφ.1, by omega⟩ = 1 := hz_eq ▸ hspec.2.1
  rw [hsplit_u, Finset.sum_insert hnot_u, hdiag_u, mul_one]
  rw [hsplit_v, Finset.sum_insert hnot_v, hdiag_v, mul_one]
  set S_u := ∑ s ∈ Finset.univ.filter (fun s : Fin l ↦ s < φ),
    u s * Θ r ⟨l - 1 - s.1, by omega⟩
  set S_v := ∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ j < ωφ),
    v j * Θ r ⟨l + j.1, by omega⟩
  rcases zmod2_cases (u φ) with ha | ha <;> rcases zmod2_cases (v ωφ) with hb | hb <;>
    rcases zmod2_cases S_u with hc | hc <;> rcases zmod2_cases S_v with hd | hd <;>
    rw [ha, hb, hc, hd] <;> decide

private lemma minSpanMatrix_eq_start_of_injective_lastNonzeroRow {l : ℕ}
    {T : Matrix (Fin l) (Fin l) (ZMod 2)} (hT : IsUnit T)
    (hinj : Function.Injective (lastNonzeroRow T)) :
    minSpanMatrix T = minSpanStartMatrix T := by
  change minSpanStep^[l * l] (minSpanStartMatrix T) = minSpanStartMatrix T
  refine iterate_fixed minSpanStep (minSpanStartMatrix T) ?_ (l * l)
  let M₀ := minSpanStartMatrix T
  have htail_eq : ∀ r : Fin l, rightTailCol M₀ r = lastNonzeroRow T ⟨l - 1 - r.1, by omega⟩ := by
    intro r
    set φ : Fin l := ⟨l - 1 - r.1, by omega⟩
    have hspecM := rightTailCol_spec_of_inv (minSpanLoopInv_start hT) r
    have hspecM1 : M₀ r ⟨l + (rightTailCol M₀ r).1, by omega⟩ = 1 := hspecM.1
    have hspecM2 : ∀ j : Fin l, rightTailCol M₀ r < j → M₀ r ⟨l + j.1, by omega⟩ = 0 := hspecM.2
    have hspecT := lastNonzeroRow_spec hT φ
    have hM_val : ∀ j : Fin l, M₀ r ⟨l + j.1, by omega⟩ = T j φ := by
      intro j
      have hnot : ¬ ((⟨l + j.1, by omega⟩ : Fin (2 * l)).1 < l) := by dsimp only; omega
      dsimp only [M₀]
      rw [minSpanStartMatrix, Matrix.of_apply]
      simp only [hnot, ↓reduceDIte]
      exact congrArg (fun a ↦ T a φ) (Fin.ext (by dsimp only; omega))
    refine le_antisymm (not_lt.mp fun hgt ↦ ?_) (not_lt.mp fun hlt ↦ ?_)
    · have h0 := hspecT.2 _ hgt
      rw [← hM_val, hspecM1] at h0
      exact absurd h0 (by decide)
    · have h0 := hspecM2 _ hlt
      rw [hM_val, hspecT.1] at h0
      exact absurd h0 (by decide)
  let K := (Finset.univ : Finset (Fin (l * l))).filter fun k ↦
    let p := finProdFinEquiv.symm k
    p.1 < p.2 ∧ rightTailCol M₀ p.1 = rightTailCol M₀ p.2
  have hK : ¬ K.Nonempty := by
    rintro ⟨k, hk⟩
    have hp := (Finset.mem_filter.mp hk).2
    have h12 : (finProdFinEquiv.symm k).1 < (finProdFinEquiv.symm k).2 := hp.1
    have heq := hp.2
    rw [htail_eq, htail_eq] at heq
    have hφ := hinj heq
    have hr : (finProdFinEquiv.symm k).1 = (finProdFinEquiv.symm k).2 :=
      Fin.ext (by have := congrArg Fin.val hφ; dsimp only at this; omega)
    exact (ne_of_lt h12) hr
  change (if h : K.Nonempty then
    addRow M₀ (finProdFinEquiv.symm (K.min' h)).1 (finProdFinEquiv.symm (K.min' h)).2
    else M₀) = M₀
  simp only [hK, ↓reduceDIte]

private lemma sum_filter_mul_zmod2 {α : Type*} (S : Finset α) (P : α → Prop) [DecidablePred P]
    (v f : α → ZMod 2) :
    (∑ x ∈ S.filter P, v x * f x) = ∑ x ∈ S.filter (fun x ↦ P x ∧ f x = 1), v x := by
  have hsub : S.filter (fun x ↦ P x ∧ f x = 1) ⊆ S.filter P := by
    intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.1⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [(Finset.mem_filter.mp hx).2.2, mul_one]
  · intro x hx hnot
    rw [Finset.mem_filter] at hx hnot
    have hne1 : f x ≠ 1 := fun h1 ↦ hnot ⟨hx.1, hx.2, h1⟩
    rw [(zmod2_ne_one_iff (f x)).mp hne1, mul_zero]

/-- Specialization to kernels whose transition matrix `T` has distinct column tails $\tau_\phi$:
`minSpanMatrix T` is in minimum-span form, $\omega_\phi = \tau_\phi$, and the minimum-span
equations reduce identically to the column-tail expansions. -/
theorem isMinSpanForm_of_injective_lastNonzeroRow {l : ℕ}
    {T : Matrix (Fin l) (Fin l) (ZMod 2)} (hT : IsUnit T)
    (hinj : Function.Injective (lastNonzeroRow T)) :
    IsMinSpanForm T (minSpanMatrix T) ∧
      (∀ φ : Fin l, minSpanWindowVarIndex (minSpanMatrix T) φ = lastNonzeroRow T φ) ∧
      (∀ (u v : Fin l → ZMod 2) (φ : Fin l),
        (∑ s ∈ Finset.univ.filter (fun s : Fin l ↦ s < φ),
          u s * minSpanMatrix T ⟨l - 1 - φ.1, by omega⟩ ⟨l - 1 - s.1, by omega⟩) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ j ≤ minSpanWindowVarIndex (minSpanMatrix T) φ),
          v j * minSpanMatrix T ⟨l - 1 - φ.1, by omega⟩ ⟨l + j.1, by omega⟩) =
          ∑ s ∈ Finset.univ.filter (fun s : Fin l ↦ s ≤ lastNonzeroRow T φ ∧ T s φ = 1),
            v s) ∧
      (∀ (u v : Fin l → ZMod 2) (φ : Fin l),
        (∑ s ∈ Finset.univ.filter (fun s : Fin l ↦ s ≤ φ),
          u s * minSpanMatrix T ⟨l - 1 - φ.1, by omega⟩ ⟨l - 1 - s.1, by omega⟩) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ j < minSpanWindowVarIndex (minSpanMatrix T) φ),
          v j * minSpanMatrix T ⟨l - 1 - φ.1, by omega⟩ ⟨l + j.1, by omega⟩) =
          u φ + ∑ s ∈ Finset.univ.filter
            (fun s : Fin l ↦ s < lastNonzeroRow T φ ∧ T s φ = 1), v s) := by
  have hΘ := isMinSpanForm_minSpanMatrix hT
  have hstart : minSpanMatrix T = minSpanStartMatrix T :=
    minSpanMatrix_eq_start_of_injective_lastNonzeroRow hT hinj
  have hleft_entry : ∀ (φ s : Fin l),
      minSpanMatrix T ⟨l - 1 - φ.1, by omega⟩ ⟨l - 1 - s.1, by omega⟩ =
        if φ = s then 1 else 0 := by
    intro φ s
    rw [hstart]
    have hlt : (⟨l - 1 - s.1, by omega⟩ : Fin (2 * l)).1 < l := by dsimp only; omega
    rw [minSpanStartMatrix, Matrix.of_apply]
    simp only [hlt, ↓reduceDIte]
    have heq : ((⟨l - 1 - φ.1, by omega⟩ : Fin l).1 =
        (⟨l - 1 - s.1, by omega⟩ : Fin (2 * l)).1) ↔ (φ = s) := by
      rw [Fin.ext_iff]
      dsimp only
      omega
    simp_rw [heq]
  have hright_entry : ∀ (φ j : Fin l),
      minSpanMatrix T ⟨l - 1 - φ.1, by omega⟩ ⟨l + j.1, by omega⟩ = T j φ := by
    intro φ j
    rw [hstart]
    have hnot : ¬ ((⟨l + j.1, by omega⟩ : Fin (2 * l)).1 < l) := by dsimp only; omega
    rw [minSpanStartMatrix, Matrix.of_apply]
    simp only [hnot, ↓reduceDIte]
    exact congrArg₂ (fun a b ↦ T a b)
      (Fin.ext (by dsimp only; omega))
      (Fin.ext (by dsimp only; have := φ.2; omega))
  have hω : ∀ φ : Fin l, minSpanWindowVarIndex (minSpanMatrix T) φ = lastNonzeroRow T φ := by
    intro φ
    set r : Fin l := ⟨l - 1 - φ.1, by omega⟩
    have hspecΘ := minSpanSpanIndex_spec hΘ r
    have hspecT := lastNonzeroRow_spec hT φ
    have hval : (minSpanWindowVarIndex (minSpanMatrix T) φ).1 =
        (minSpanSpanIndex (minSpanMatrix T) r).1 - l :=
      minSpanWindowVarIndex_val hΘ φ
    have h1 : minSpanMatrix T r ⟨l + (minSpanWindowVarIndex (minSpanMatrix T) φ).1, by omega⟩ =
        1 := by
      have hz : (⟨l + (minSpanWindowVarIndex (minSpanMatrix T) φ).1, by omega⟩ : Fin (2 * l)) =
          minSpanSpanIndex (minSpanMatrix T) r :=
        Fin.ext (by dsimp only; have := hspecΘ.1; omega)
      rw [hz]
      exact hspecΘ.2.1
    rw [hright_entry] at h1
    refine le_antisymm (not_lt.mp fun hgt ↦ ?_) (not_lt.mp fun hlt ↦ ?_)
    · have h0 := hspecT.2 _ hgt
      rw [h1] at h0
      exact absurd h0 (by decide)
    · have hlt_z : minSpanSpanIndex (minSpanMatrix T) r <
          ⟨l + (lastNonzeroRow T φ).1, by omega⟩ := by
        change (minSpanSpanIndex (minSpanMatrix T) r).1 < l + (lastNonzeroRow T φ).1
        have : (minSpanWindowVarIndex (minSpanMatrix T) φ).1 < (lastNonzeroRow T φ).1 := hlt
        have := hspecΘ.1
        omega
      have h0 := hspecΘ.2.2 _ hlt_z
      rw [hright_entry, hspecT.1] at h0
      exact absurd h0 (by decide)
  refine ⟨hΘ, hω, fun u v φ ↦ ?_, fun u v φ ↦ ?_⟩
  · have hsum1 : (∑ s ∈ Finset.univ.filter (fun s : Fin l ↦ s < φ),
        u s * minSpanMatrix T ⟨l - 1 - φ.1, by omega⟩ ⟨l - 1 - s.1, by omega⟩) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rw [hleft_entry]
      have hne : φ ≠ s := ne_of_gt (Finset.mem_filter.mp hs).2
      simp only [hne, ↓reduceIte, mul_zero]
    rw [hsum1, zero_add, hω φ]
    simp_rw [hright_entry]
    rw [sum_filter_mul_zmod2]
  · have hsplit_u : Finset.univ.filter (fun s : Fin l ↦ s ≤ φ) =
        insert φ (Finset.univ.filter (fun s : Fin l ↦ s < φ)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact le_iff_eq_or_lt
    have hnot_u : φ ∉ Finset.univ.filter (fun s : Fin l ↦ s < φ) := by simp
    have hsum1 : (∑ s ∈ Finset.univ.filter (fun s : Fin l ↦ s ≤ φ),
        u s * minSpanMatrix T ⟨l - 1 - φ.1, by omega⟩ ⟨l - 1 - s.1, by omega⟩) = u φ := by
      rw [hsplit_u, Finset.sum_insert hnot_u, hleft_entry]
      simp only [↓reduceIte, mul_one]
      have hrest : (∑ s ∈ Finset.univ.filter (fun s : Fin l ↦ s < φ),
          u s * minSpanMatrix T ⟨l - 1 - φ.1, by omega⟩ ⟨l - 1 - s.1, by omega⟩) = 0 := by
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        rw [hleft_entry]
        have hne : φ ≠ s := ne_of_gt (Finset.mem_filter.mp hs).2
        simp only [hne, ↓reduceIte, mul_zero]
      rw [hrest, add_zero]
    rw [hsum1, hω φ]
    congr 1
    simp_rw [hright_entry]
    rw [sum_filter_mul_zmod2]

end MinimumSpanForm

end Papers.arxiv_2010_07884

end
