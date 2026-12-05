module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dene Lepine, "Explicit formulas for Eigenvalues of Capelli operators for the Lie superalgebra
\frak{osp}(1|2n)", arXiv:2011.08357v1, https://arxiv.org/abs/2011.08357.
Original paper copyright (c) 2020 Dene Lepine, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (CC BY 4.0 Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2011_08357.Harmonics

import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Ring

/-!
# Bargmann–Fock Pairings, Super-Hermitian Adjoints, and Cartan Weight Projectors

Formalizes the positive-definite Bargmann–Fock inner product `fockInner`, the `osp(1|2n)`-adapted
super-Hermitian pairing `superFockInner`, the super-conjugate-transpose `ospSuperConjTranspose`,
commutation of the super Laplace operator `∇^2` with `osp(1|2n)`, Cartan weight projectors,
`osp(1|2n)`-submodules and orthogonal complements, and the existence of highest-weight vectors in
nonzero `osp(1|2n)`-submodules of `SuperPoly n` for Dene Lepine, *Explicit formulas for Eigenvalues
of Capelli operators for the Lie superalgebra `\frak{osp}(1|2n)`*
(`CdCalculation.tex`, `arXiv:2011.08357v1`).

## Main declarations

- `fockInner`, `superSign`, `superSignOp`, `parityOp`, `superFockInner`, `superConjTranspose`,
  `ospSuperConjTranspose`, `laplaceOp_comm_osp`.
- `monomWeight`, `oddCoord₁_inj`, `oddCoord₂_inj`, `zero_ne_oddIdx₁`, `zero_ne_oddIdx₂`,
  `IsWeightVec`, `IsAnnihilatedByPosRoots`, `IsHighestWeightVec`,
  `IsOspSubmodule`, `IsIrreducibleOspModule`, `IsHighestWeightOspModule`, `fundamentalWeight`.
- `harmonicHomog_isOspSubmodule`, `cartanProj`, `weightProj`, `weightSet`, `ospOrthogonal`,
  `eq_of_ospOrthogonal_eq_bot`, `exists_nonzero_hwVec_of_isOspSubmodule`.

## Source correspondence

- §2 (`lines 217–224`): `laplaceOp_comm_osp`, `harmonicHomog_isOspSubmodule`,
  `IsIrreducibleOspModule`, `IsHighestWeightOspModule`, `fundamentalWeight`,
  `exists_nonzero_hwVec_of_isOspSubmodule`.
-/

public section

open scoped DirectSum TensorProduct Matrix ComplexConjugate

namespace Papers.arxiv_2011_08357

/-! ### Bargmann–Fock inner product, super-Hermitian pairing, and `∇^2` commutation -/

/-- Every element of `ZMod 2` is either `0` or `1`. -/
theorem zmod2_eq_zero_or_one (d : ZMod 2) : d = 0 ∨ d = 1 := by revert d; decide

/-- Linear induction principle on `SuperPoly n` via its monomial basis `monom n a S`. -/
theorem superPoly_induction {n : ℕ} {P : SuperPoly n → Prop}
    (h0 : P 0) (hmon : ∀ a S, P (monom n a S))
    (hsmul : ∀ (c : ℂ) p, P p → P (c • p)) (hadd : ∀ p q, P p → P q → P (p + q))
    (p : SuperPoly n) : P p := by
  rw [← (superPolyBasis n).repr.symm_apply_apply p]
  induction (superPolyBasis n).repr p using Finsupp.induction_linear with
  | zero => simpa using h0
  | add f g hf hg => simpa [map_add] using hadd _ _ hf hg
  | single q c =>
    rw [show Finsupp.single q c = c • Finsupp.single q (1 : ℂ) by simp, map_smul,
      (superPolyBasis n).repr_symm_single_one, ← monom_def]
    exact hsmul c _ (hmon q.1 q.2)

/-- Expansion of a superpolynomial `p` as a finite linear combination of monomials. -/
theorem superPoly_eq_sum_repr {n : ℕ} (p : SuperPoly n) :
    p = ∑ q ∈ ((superPolyBasis n).repr p).support,
      ((superPolyBasis n).repr p q) • monom n q.1 q.2 := by
  conv_lhs => rw [← (superPolyBasis n).repr.symm_apply_apply p,
    ← Finsupp.sum_single ((superPolyBasis n).repr p)]
  rw [Finsupp.sum, map_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [show Finsupp.single q ((superPolyBasis n).repr p q) =
    ((superPolyBasis n).repr p q) • Finsupp.single q (1 : ℂ) by simp, map_smul,
    (superPolyBasis n).repr_symm_single_one, ← monom_def]

/-- Basis coordinate of a scalar multiple of a monomial. -/
theorem repr_smul_monom {n : ℕ} (r : ℂ) (a b : ℕ) (S₁ S₂ : Finset (Fin (2 * n))) :
    (superPolyBasis n).repr (r • monom n a S₁) (b, S₂) =
      if (a, S₁) = (b, S₂) then r else 0 := by
  rw [map_smul, Finsupp.smul_apply, monom_def, (superPolyBasis n).repr_self, Finsupp.single_apply]
  split_ifs <;> simp

private lemma repr_diag_op {n : ℕ} (L : Module.End ℂ (SuperPoly n))
    (ev : ℕ × Finset (Fin (2 * n)) → ℂ)
    (hL : ∀ a S, L (monom n a S) = ev (a, S) • monom n a S)
    (p : SuperPoly n) (q : ℕ × Finset (Fin (2 * n))) :
    (superPolyBasis n).repr (L p) q = ev q * (superPolyBasis n).repr p q := by
  conv_lhs => rw [superPoly_eq_sum_repr p]
  rw [map_sum, map_sum, Finset.sum_apply']
  by_cases hq : q ∈ ((superPolyBasis n).repr p).support
  · rw [Finset.sum_eq_single q]
    · rw [map_smul, hL, smul_smul, repr_smul_monom]; simp [mul_comm]
    · intro r _ hrq; rw [map_smul, hL, smul_smul, repr_smul_monom]; simp [hrq]
    · exact fun hna ↦ absurd hq hna
  · rw [Finsupp.notMem_support_iff.mp hq, mul_zero]; refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [map_smul, hL, smul_smul, repr_smul_monom]; simp [show r ≠ q from fun h ↦ hq (h ▸ hr)]

private lemma sesqui_ext_monom {n : ℕ}
    (f g : SuperPoly n →ₗ[ℂ] SuperPoly n →ₛₗ[starRingEnd ℂ] ℂ)
    (h : ∀ a b S T, f (monom n a S) (monom n b T) = g (monom n a S) (monom n b T))
    (p q : SuperPoly n) : f p q = g p q := by
  induction p using superPoly_induction with
  | h0 => simp
  | hsmul c u hu => rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hu]
  | hadd u v hu hv => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hu, hv]
  | hmon a S =>
    induction q using superPoly_induction with
    | h0 => simp
    | hsmul c u hu => rw [map_smulₛₗ, map_smulₛₗ, hu]
    | hadd u v hu hv => rw [map_add, map_add, hu, hv]
    | hmon b T => exact h a b S T

/-- Positive-definite Bargmann–Fock Hermitian inner product on `SuperPoly n`, orthogonal on
`monom n a S` with `⟪y^a x_S, y^a x_S⟫ = a!`. -/
noncomputable def fockInner (n : ℕ) :
    SuperPoly n →ₗ[ℂ] SuperPoly n →ₛₗ[starRingEnd ℂ] ℂ where
  toFun p :=
    { toFun := fun q ↦ ((superPolyBasis n).repr p).sum fun a c ↦
        c * star ((superPolyBasis n).repr q a) * (a.1.factorial : ℂ)
      map_add' := fun _ _ ↦ by
        simp only [Finsupp.sum, map_add, Finsupp.add_apply, star_add, mul_add, add_mul,
          Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Finsupp.sum, map_smul, Finsupp.smul_apply, smul_eq_mul, star_mul,
          Complex.star_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  map_add' _ _ := by
    ext q; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
    exact Finsupp.sum_add_index' (fun _ ↦ by ring) (fun _ _ _ ↦ by ring)
  map_smul' _ _ := by
    ext q; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
      RingHom.id_apply, smul_eq_mul]
    rw [Finsupp.sum_smul_index' (fun _ ↦ by ring), Finsupp.mul_sum]
    exact Finsupp.sum_congr fun _ _ ↦ by ring

theorem fockInner_eq_sum_repr (n : ℕ) (p q : SuperPoly n) :
    fockInner n p q = ∑ a ∈ ((superPolyBasis n).repr p).support,
      (superPolyBasis n).repr p a * star ((superPolyBasis n).repr q a) * (a.1.factorial : ℂ) := by
  rfl

@[simp] theorem fockInner_monom_monom (n a b : ℕ) (S T : Finset (Fin (2 * n))) :
    fockInner n (monom n a S) (monom n b T) = if a = b ∧ S = T then (a.factorial : ℂ) else 0 := by
  rw [fockInner_eq_sum_repr, monom_def, monom_def, (superPolyBasis n).repr_self,
    (superPolyBasis n).repr_self, show (Finsupp.single (a, S) (1 : ℂ)).support = {(a, S)} by simp,
    Finset.sum_singleton, Finsupp.single_eq_same, one_mul, Finsupp.single_apply]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd (Prod.mk.inj h1.symm) h2
  · exact absurd (Prod.ext h2.1.symm h2.2.symm) h1
  · simp

theorem fockInner_conj_symm (n : ℕ) (p q : SuperPoly n) :
    star (fockInner n p q) = fockInner n q p := by
  induction p using superPoly_induction with
  | h0 => simp
  | hsmul c u hu =>
    simp only [map_smul, LinearMap.smul_apply, map_smulₛₗ, smul_eq_mul, star_mul, hu,
      Complex.star_def, mul_comm]
  | hadd u v hu hv => simp [map_add, hu, hv]
  | hmon a S =>
    induction q using superPoly_induction with
    | h0 => simp
    | hsmul c u hu =>
      rw [map_smulₛₗ, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, star_mul,
        Complex.star_def, starRingEnd_self_apply, ← Complex.star_def, hu, mul_comm]
    | hadd u v hu hv => simp [map_add, hu, hv]
    | hmon b T =>
      simp only [fockInner_monom_monom]; by_cases h : a = b ∧ S = T
      · rcases h with ⟨rfl, rfl⟩; simp
      · simp [h, show ¬(b = a ∧ T = S) from fun ⟨h1, h2⟩ ↦ h ⟨h1.symm, h2.symm⟩]

/-- Positive definiteness of `fockInner n`: `0 < (fockInner n p p).re` for all `p ≠ 0`. -/
theorem fockInner_self_re_pos (n : ℕ) {p : SuperPoly n} (hp : p ≠ 0) :
    0 < (fockInner n p p).re := by
  rw [fockInner_eq_sum_repr]
  change 0 < Complex.reAddGroupHom (∑ a ∈ ((superPolyBasis n).repr p).support, _)
  rw [map_sum]; refine Finset.sum_pos (fun a ha ↦ ?_) (Finsupp.support_nonempty_iff.mpr fun h ↦
    hp ((superPolyBasis n).repr.injective (by rw [h, map_zero])))
  change 0 < ((superPolyBasis n).repr p a * star ((superPolyBasis n).repr p a) *
    (a.1.factorial : ℂ)).re
  rw [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  exact mul_pos (Complex.normSq_pos.mpr (Finsupp.mem_support_iff.mp ha))
    (Nat.cast_pos.mpr (Nat.factorial_pos _))

theorem fockInner_self_ne_zero (n : ℕ) {p : SuperPoly n} (hp : p ≠ 0) :
    fockInner n p p ≠ 0 := fun h0 ↦ lt_irrefl 0 (by simpa [h0] using fockInner_self_re_pos n hp)

/-- Adjoint relation `⟪y p, q⟫ = ⟪p, ∂_y q⟫`. -/
theorem fockInner_mulY_left (n : ℕ) (p q : SuperPoly n) :
    fockInner n (mulY n p) q = fockInner n p (derivY n q) := by
  refine sesqui_ext_monom ((fockInner n).comp (mulY n))
    (LinearMap.compl₂ (fockInner n) (derivY n)) (fun a b S T ↦ ?_) p q
  change fockInner n (mulY n (monom n a S)) (monom n b T) =
    fockInner n (monom n a S) (derivY n (monom n b T))
  rw [mulY_monom, derivY_monom]; split_ifs with hb
  · subst hb; rw [map_zero, fockInner_monom_monom, ite_eq_right_iff.mpr fun h ↦ by omega]
  · rw [map_smulₛₗ, Complex.conj_natCast, fockInner_monom_monom, fockInner_monom_monom]
    by_cases h : a + 1 = b ∧ S = T
    · rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h',
        ite_eq_left_iff.mpr fun h' ↦ absurd ⟨by omega, h.2⟩ h', smul_eq_mul, ← h.1,
        Nat.factorial_succ, Nat.cast_mul, mul_comm]
    · simp [h, show ¬(a = b - 1 ∧ S = T) from fun ⟨h1, h2⟩ ↦ h ⟨by omega, h2⟩]

/-- Adjoint relation `⟪x_i p, q⟫ = ⟪p, ∂_i q⟫`. -/
theorem fockInner_mulX_left (n : ℕ) (i : Fin (2 * n)) (p q : SuperPoly n) :
    fockInner n (mulX n i p) q = fockInner n p (derivX n i q) := by
  refine sesqui_ext_monom ((fockInner n).comp (mulX n i))
    (LinearMap.compl₂ (fockInner n) (derivX n i)) (fun a b S T ↦ ?_) p q
  change fockInner n (mulX n i (monom n a S)) (monom n b T) =
    fockInner n (monom n a S) (derivX n i (monom n b T))
  rw [mulX_monom, derivX_monom]; by_cases hi1 : i ∈ S <;> by_cases hi2 : i ∈ T
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi1 h, ite_eq_right_iff.mpr fun h ↦ absurd hi2 h,
      map_zero, LinearMap.zero_apply, ← Int.cast_smul_eq_zsmul ℂ, map_smulₛₗ,
      fockInner_monom_monom,
      ite_eq_right_iff.mpr fun ⟨_, hS⟩ ↦ False.elim (Finset.notMem_erase i T (hS ▸ hi1)),
      smul_zero]
  · simp [hi1, hi2]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi1, ite_eq_right_iff.mpr fun h ↦ absurd hi2 h,
      ← Int.cast_smul_eq_zsmul ℂ, ← Int.cast_smul_eq_zsmul ℂ, map_smul, LinearMap.smul_apply,
      map_smulₛₗ, map_intCast, fockInner_monom_monom, fockInner_monom_monom]
    by_cases heq : a = b ∧ insert i S = T
    · rcases heq with ⟨rfl, rfl⟩
      have hfilt : ((insert i S).filter (· < i)).card = (S.filter (· < i)).card := by
        congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨hj, hlt⟩ ↦ ⟨hj.resolve_left (ne_of_lt hlt), hlt⟩, fun h ↦ ⟨Or.inr h.1, h.2⟩⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, (Finset.erase_insert hi1).symm⟩ h, hfilt]
    · simp [heq, show ¬(a = b ∧ S = T.erase i) from
        fun ⟨ha, hS⟩ ↦ heq ⟨ha, by rw [hS, Finset.insert_erase hi2]⟩]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi1, ite_eq_left_iff.mpr fun h ↦ absurd hi2 h,
      map_zero, ← Int.cast_smul_eq_zsmul ℂ, map_smul, LinearMap.smul_apply, fockInner_monom_monom,
      ite_eq_right_iff.mpr fun ⟨_, hS⟩ ↦ False.elim (hi2 (hS ▸ Finset.mem_insert_self i S)),
      smul_zero]

theorem fockInner_coordMul_left (n : ℕ) (a : Fin (2 * n + 1)) (p q : SuperPoly n) :
    fockInner n (coordMul n a p) q = fockInner n p (coordDeriv n a q) := by
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩
  · exact fockInner_mulY_left n p q
  · exact fockInner_mulX_left n i p q

theorem fockInner_coordDeriv_left (n : ℕ) (a : Fin (2 * n + 1)) (p q : SuperPoly n) :
    fockInner n (coordDeriv n a p) q = fockInner n p (coordMul n a q) := by
  rw [← fockInner_conj_symm, ← fockInner_coordMul_left, fockInner_conj_symm]

/-- Adjoint of `glAction n M` under `fockInner n` is `glAction n Mᴴ`. -/
theorem fockInner_glAction_left (n : ℕ)
    (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) (p q : SuperPoly n) :
    fockInner n (glAction n M p) q = fockInner n p (glAction n Mᴴ q) := by
  simp only [glAction_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    map_sum, map_smul, map_smulₛₗ, smul_eq_mul, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [fockInner_coordMul_left, fockInner_coordDeriv_left, Complex.star_def, starRingEnd_self_apply]

/-! ### Super-Hermitian Fock pairing, `ospSuperConjTranspose`, and `laplaceOp_comm_osp` -/

/-- Super-Hermitian diagonal sign `(-1)^{d(d-1)/2}` on exterior degree `d`. -/
def superSign (d : ℕ) : ℤ := (-1 : ℤ) ^ (d * (d - 1) / 2)

/-- Definitional expansion of `superSign`. -/
theorem superSign_def (d : ℕ) : superSign d = (-1 : ℤ) ^ (d * (d - 1) / 2) := by rfl

/-- Step recurrence `superSign (d + 1) = (-1)^d * superSign d`. -/
theorem superSign_succ (d : ℕ) : superSign (d + 1) = (-1 : ℤ) ^ d * superSign d := by
  rw [superSign_def, superSign_def, Nat.add_sub_cancel, ← pow_add]; congr 1
  cases d with
  | zero => rfl
  | succ m =>
    rw [show (m + 2) * (m + 1) = 2 * (m + 1) + (m + 1) * m by ring, Nat.add_sub_cancel,
      Nat.mul_add_div (by norm_num : 0 < 2)]

/-- Diagonal operator on `SuperPoly n` scaling `monom n a S` by `w S.card`. -/
noncomputable def oddDiagOp (n : ℕ) (w : ℕ → ℤ) : Module.End ℂ (SuperPoly n) :=
  (superPolyBasis n).constr ℂ fun q ↦ (w q.2.card : ℂ) • superPolyBasis n q

private lemma oddDiagOp_monom (n : ℕ) (w : ℕ → ℤ) (a : ℕ) (S : Finset (Fin (2 * n))) :
    oddDiagOp n w (monom n a S) = (w S.card : ℂ) • monom n a S := by
  rw [monom_def, oddDiagOp, Module.Basis.constr_basis]

private lemma oddDiagOp_comp (n : ℕ) (w₁ w₂ : ℕ → ℤ) :
    oddDiagOp n w₁ ∘ₗ oddDiagOp n w₂ = oddDiagOp n (fun d ↦ w₁ d * w₂ d) := by
  apply (superPolyBasis n).ext; intro ⟨a, S⟩
  change oddDiagOp n w₁ (oddDiagOp n w₂ (monom n a S)) = oddDiagOp n _ (monom n a S)
  rw [oddDiagOp_monom, map_smul, oddDiagOp_monom, oddDiagOp_monom, smul_smul, Int.cast_mul]; ring_nf

private lemma fockInner_oddDiagOp_left (n : ℕ) (w : ℕ → ℤ) (p q : SuperPoly n) :
    fockInner n (oddDiagOp n w p) q = fockInner n p (oddDiagOp n w q) := by
  refine sesqui_ext_monom ((fockInner n).comp (oddDiagOp n w))
    (LinearMap.compl₂ (fockInner n) (oddDiagOp n w)) (fun a b S T ↦ ?_) p q
  change fockInner n (oddDiagOp n w (monom n a S)) (monom n b T) =
    fockInner n (monom n a S) (oddDiagOp n w (monom n b T))
  rw [oddDiagOp_monom, oddDiagOp_monom, map_smul, LinearMap.smul_apply, map_smulₛₗ,
    fockInner_monom_monom, map_intCast]; split_ifs with h
  · rw [h.2]
  · simp

private lemma oddDiagOp_sq_one (n : ℕ) {w : ℕ → ℤ} (hw : ∀ d, w d * w d = 1) :
    oddDiagOp n w ∘ₗ oddDiagOp n w = 1 := by
  apply (superPolyBasis n).ext; intro ⟨a, S⟩
  change (oddDiagOp n w ∘ₗ oddDiagOp n w) (monom n a S) = monom n a S
  rw [oddDiagOp_comp, oddDiagOp_monom, hw, Int.cast_one, one_smul]

/-- Diagonal sign involution `Θ(y^a x_S) = (-1)^{|S|(|S|-1)/2} y^a x_S`. -/
noncomputable def superSignOp (n : ℕ) : Module.End ℂ (SuperPoly n) := oddDiagOp n superSign

@[simp] theorem superSignOp_monom (n a : ℕ) (S : Finset (Fin (2 * n))) :
    superSignOp n (monom n a S) = (superSign S.card : ℂ) • monom n a S :=
  oddDiagOp_monom n superSign a S

/-- Parity grading involution `Γ(y^a x_S) = (-1)^{|S|} y^a x_S`. -/
noncomputable def parityOp (n : ℕ) : Module.End ℂ (SuperPoly n) :=
  oddDiagOp n (fun d ↦ (-1 : ℤ) ^ d)

@[simp] theorem parityOp_monom (n a : ℕ) (S : Finset (Fin (2 * n))) :
    parityOp n (monom n a S) = (((-1 : ℤ) ^ S.card : ℤ) : ℂ) • monom n a S :=
  oddDiagOp_monom n (fun d ↦ (-1 : ℤ) ^ d) a S

theorem parityOp_comp_parityOp (n : ℕ) : parityOp n ∘ₗ parityOp n = 1 :=
  oddDiagOp_sq_one n fun d ↦ by rw [← pow_add, ← two_mul, pow_mul]; norm_num

theorem superSignOp_comp_superSignOp (n : ℕ) : superSignOp n ∘ₗ superSignOp n = 1 :=
  oddDiagOp_sq_one n fun d ↦ by rw [superSign_def, ← pow_add, ← two_mul, pow_mul]; norm_num

/-- Action of `parityOp n` on a parity-homogeneous polynomial `u ∈ superPolyParityGrading n e`. -/
theorem parityOp_apply_of_mem_parity {n : ℕ} {e : ZMod 2} {u : SuperPoly n}
    (hu : u ∈ superPolyParityGrading n e) :
    parityOp n u = (if e = 0 then (1 : ℂ) else -1) • u := by
  conv_lhs => rw [superPoly_eq_sum_repr u]
  conv_rhs => rw [superPoly_eq_sum_repr u]
  rw [map_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [map_smul, parityOp_monom, smul_comm]; congr 1
  have hev : Even q.2.card ↔ e = 0 := by
    rw [← mem_superPolyParityGrading_iff.mp hu q (Finsupp.mem_support_iff.mp hq),
      ZMod.natCast_eq_zero_iff_even]
  by_cases he : e = 0
  · simp [he, (hev.mpr he).neg_one_pow]
  · simp [he, (Nat.not_even_iff_odd.mp fun h ↦ he (hev.mp h)).neg_one_pow]

/-- Graded commutation of `parityOp n` with a parity-homogeneous endomorphism `L`. -/
theorem parityOp_apply_homog {n : ℕ} {d : ZMod 2} {L : Module.End ℂ (SuperPoly n)}
    (hL : TauCeti.LinearMap.IsHomogeneous L (superPolyParityGrading n)
      (superPolyParityGrading n) d) (p : SuperPoly n) :
    parityOp n (L p) = (if d = 0 then (1 : ℂ) else -1) • L (parityOp n p) := by
  suffices h : parityOp n ∘ₗ L = (if d = 0 then (1 : ℂ) else -1) • (L ∘ₗ parityOp n) from
    LinearMap.congr_fun h p
  apply (superPolyBasis n).ext; intro ⟨a, S⟩
  change parityOp n (L (monom n a S)) =
    (if d = 0 then (1 : ℂ) else -1) • L (parityOp n (monom n a S))
  have hLm : L (monom n a S) ∈ superPolyParityGrading n ((S.card : ZMod 2) + d) :=
    TauCeti.LinearMap.isHomogeneous_def.mp hL (S.card : ZMod 2) (monom n a S)
      (monom_mem_superPolyParityGrading n a S)
  rw [parityOp_apply_of_mem_parity hLm,
    parityOp_apply_of_mem_parity (monom_mem_superPolyParityGrading n a S), map_smul, smul_smul]
  congr 1
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_eq_zero_or_one d with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one (S.card : ZMod 2) with h | h <;> rw [h] <;> simp [h10, h11]

/-- Even endomorphisms commute with `parityOp n`. -/
theorem parityOp_apply_even {n : ℕ} {L : Module.End ℂ (SuperPoly n)}
    (hL : TauCeti.LinearMap.IsHomogeneous L (superPolyParityGrading n)
      (superPolyParityGrading n) 0) (p : SuperPoly n) : parityOp n (L p) = L (parityOp n p) := by
  simpa using parityOp_apply_homog hL p

/-- Odd endomorphisms anticommute with `parityOp n`. -/
theorem parityOp_apply_odd {n : ℕ} {L : Module.End ℂ (SuperPoly n)}
    (hL : TauCeti.LinearMap.IsHomogeneous L (superPolyParityGrading n)
      (superPolyParityGrading n) 1) (p : SuperPoly n) : parityOp n (L p) = -L (parityOp n p) := by
  have h := parityOp_apply_homog hL p
  rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by decide),
    show (-1 : ℂ) • L (parityOp n p) = -L (parityOp n p) from neg_one_smul ℂ _] at h
  exact h

/-- Super-Hermitian Bargmann–Fock pairing on `SuperPoly n`, nondegenerate and super-invariant
under `osp(1|2n)` with `⟪R^2 p, q⟫_super = ⟪p, ∇^2 q⟫_super`. -/
noncomputable def superFockInner (n : ℕ) :
    SuperPoly n →ₗ[ℂ] SuperPoly n →ₛₗ[starRingEnd ℂ] ℂ where
  toFun p := (fockInner n p).comp (superSignOp n)
  map_add' _ _ := by ext q; simp
  map_smul' _ _ := by ext q; simp

theorem superFockInner_apply (n : ℕ) (p q : SuperPoly n) :
    superFockInner n p q = fockInner n p (superSignOp n q) := by rfl

@[simp] theorem superFockInner_monom_monom (n a b : ℕ) (S T : Finset (Fin (2 * n))) :
    superFockInner n (monom n a S) (monom n b T) =
      if a = b ∧ S = T then (superSign S.card : ℂ) * (a.factorial : ℂ) else 0 := by
  rw [superFockInner_apply, superSignOp_monom, map_smulₛₗ, map_intCast, fockInner_monom_monom]
  split_ifs with h
  · rw [h.2, smul_eq_mul]
  · simp

theorem superFockInner_conj_symm (n : ℕ) (p q : SuperPoly n) :
    star (superFockInner n p q) = superFockInner n q p := by
  rw [superFockInner_apply, superFockInner_apply, fockInner_conj_symm, superSignOp,
    fockInner_oddDiagOp_left]

theorem superFockInner_nondegenerate (n : ℕ) {p : SuperPoly n}
    (h : ∀ q, superFockInner n p q = 0) : p = 0 := by
  by_contra hp; have h0 := h (superSignOp n p)
  rw [superFockInner_apply, show superSignOp n (superSignOp n p) = p from
    LinearMap.congr_fun (superSignOp_comp_superSignOp n) p] at h0
  exact fockInner_self_ne_zero n hp h0

theorem superFockInner_parityOp_left (n : ℕ) (p q : SuperPoly n) :
    superFockInner n (parityOp n p) q = superFockInner n p (parityOp n q) := by
  have hcomm : superSignOp n ∘ₗ parityOp n = parityOp n ∘ₗ superSignOp n := by
    rw [superSignOp, parityOp, oddDiagOp_comp, oddDiagOp_comp]; congr 1; funext d; ring
  rw [superFockInner_apply, superFockInner_apply,
    show fockInner n (parityOp n p) (superSignOp n q) =
      fockInner n p (parityOp n (superSignOp n q)) from fockInner_oddDiagOp_left n _ p _]
  exact congrArg (fockInner n p) (LinearMap.congr_fun hcomm q).symm

theorem superFockInner_mulY_left (n : ℕ) (p q : SuperPoly n) :
    superFockInner n (mulY n p) q = superFockInner n p (derivY n q) := by
  have hcomm : superSignOp n ∘ₗ derivY n = derivY n ∘ₗ superSignOp n := by
    apply (superPolyBasis n).ext; intro ⟨a, S⟩
    change superSignOp n (derivY n (monom n a S)) = derivY n (superSignOp n (monom n a S))
    rw [derivY_monom, superSignOp_monom, map_smul, derivY_monom]; split_ifs
    · simp
    · rw [map_smul, superSignOp_monom, smul_comm]
  rw [superFockInner_apply, superFockInner_apply, fockInner_mulY_left]
  exact congrArg (fockInner n p) (LinearMap.congr_fun hcomm q).symm

theorem superFockInner_derivY_left (n : ℕ) (p q : SuperPoly n) :
    superFockInner n (derivY n p) q = superFockInner n p (mulY n q) := by
  rw [← superFockInner_conj_symm, ← superFockInner_mulY_left, superFockInner_conj_symm]

theorem superFockInner_mulX_left (n : ℕ) (i : Fin (2 * n)) (p q : SuperPoly n) :
    superFockInner n (mulX n i p) q = superFockInner n (parityOp n p) (derivX n i q) := by
  have hd : derivX n i ∘ₗ superSignOp n = parityOp n ∘ₗ superSignOp n ∘ₗ derivX n i := by
    apply (superPolyBasis n).ext; intro ⟨a, S⟩
    change derivX n i (superSignOp n (monom n a S)) =
      parityOp n (superSignOp n (derivX n i (monom n a S)))
    rw [superSignOp_monom, map_smul, derivX_monom]; by_cases hi : i ∈ S
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd hi h, ← Int.cast_smul_eq_zsmul ℂ, map_smul, map_smul,
        superSignOp_monom, map_smul, parityOp_monom, (Finset.card_erase_add_one hi).symm,
        superSign_succ, Int.cast_mul, smul_smul, smul_smul, smul_smul]; congr 1; ring
    · simp [hi]
  rw [superFockInner_apply, superFockInner_apply, fockInner_mulX_left]
  have h := LinearMap.congr_fun hd q
  simp only [LinearMap.comp_apply] at h; rw [h]; exact (fockInner_oddDiagOp_left n _ p _).symm

theorem superFockInner_derivX_left (n : ℕ) (i : Fin (2 * n)) (p q : SuperPoly n) :
    superFockInner n (derivX n i p) q = -superFockInner n (parityOp n p) (mulX n i q) := by
  have h := congrArg star (superFockInner_mulX_left n i (parityOp n q) p)
  rw [superFockInner_conj_symm, superFockInner_conj_symm,
    show parityOp n (parityOp n q) = q from LinearMap.congr_fun (parityOp_comp_parityOp n) q] at h
  rw [← h, show mulX n i (parityOp n q) = -parityOp n (mulX n i q) by
    rw [parityOp_apply_odd (isHomogeneous_mulX n i), neg_neg], map_neg,
    ← superFockInner_parityOp_left]

/-- Adjoint of `rSqOp n` under `superFockInner n` is `laplaceOp n`. -/
theorem superFockInner_rSqOp_left (n : ℕ) (p q : SuperPoly n) :
    superFockInner n (rSqOp n p) q = superFockInner n p (laplaceOp n q) := by
  rw [rSqOp_def, laplaceOp_def]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    map_sub, map_sum, map_smul, map_smulₛₗ, smul_eq_mul, Complex.conj_ofNat]
  congr 1
  · rw [superFockInner_mulY_left, superFockInner_mulY_left]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
    rw [superFockInner_mulX_left, parityOp_apply_odd (isHomogeneous_mulX n (oddCoord₁ i)), map_neg,
      LinearMap.neg_apply, superFockInner_mulX_left,
      show parityOp n (parityOp n p) = p from LinearMap.congr_fun (parityOp_comp_parityOp n) p]
    have ha := LinearMap.congr_fun (derivX_comp_derivX_add n (oddCoord₁ i) (oddCoord₂ i)) q
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at ha
    rw [eq_neg_of_add_eq_zero_left ha, map_neg, neg_neg]

/-- Super-conjugate-transpose `M^{st,*} = (supertranspose M).map conj`, which preserves
`ospSubmodule n` and realizes the super-adjoint of `glAction n` under `superFockInner n`. -/
def superConjTranspose {n : ℕ} (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) :
    Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ := (supertranspose M).map (starRingEnd ℂ)

theorem superConjTranspose_apply {n : ℕ}
    (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) (i j : Fin (2 * n + 1)) :
    superConjTranspose M i j =
      if idxParity i = 0 ∧ idxParity j = 1 then -star (M j i) else star (M j i) := by
  simp only [superConjTranspose, Matrix.map_apply, supertranspose_apply]
  split_ifs <;> simp [Complex.star_def]

/-- `ospSubmodule n` is closed under `superConjTranspose`. -/
theorem superConjTranspose_mem_ospSubmodule {n : ℕ}
    {M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ} (hM : M ∈ ospSubmodule n) :
    superConjTranspose M ∈ ospSubmodule n := by
  obtain ⟨h00, h01, h02, h12, h21, h22⟩ := mem_ospSubmodule_iff_entries.mp hM
  rw [mem_ospSubmodule_iff_entries]
  refine ⟨by simp [superConjTranspose_apply, idxParity_zero, h00],
    fun i ↦ by simp [superConjTranspose_apply, idxParity_zero, idxParity_oddIdx₁,
      idxParity_oddIdx₂, h02 i],
    fun i ↦ by simp [superConjTranspose_apply, idxParity_zero, idxParity_oddIdx₁,
      idxParity_oddIdx₂, h01 i],
    fun i j ↦ by simp [superConjTranspose_apply, idxParity_oddIdx₁, idxParity_oddIdx₂, h21 j i],
    fun i j ↦ by simp [superConjTranspose_apply, idxParity_oddIdx₁, idxParity_oddIdx₂, h12 j i],
    fun i j ↦ by simp [superConjTranspose_apply, idxParity_oddIdx₁, idxParity_oddIdx₂, h22 j i]⟩

/-- Super-conjugate-transpose on `Osp n`. -/
def ospSuperConjTranspose {n : ℕ} (X : Osp n) : Osp n :=
  ⟨superConjTranspose X.1, superConjTranspose_mem_ospSubmodule X.2⟩

/-- Even `gl(1|2n)` super-adjoint identity under `superFockInner n`. -/
theorem superFockInner_glAction_left_zero {n : ℕ}
    {M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ} (hM : M ∈ glGrading n 0)
    (p q : SuperPoly n) :
    superFockInner n (glAction n M p) q =
      superFockInner n p (glAction n (superConjTranspose M) q) := by
  simp only [glAction_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    map_sum, map_smul, map_smulₛₗ, smul_eq_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h0 : M a b = 0
  · rw [superConjTranspose_apply, h0]; simp
  · have hd : idxParity a + idxParity b = 0 :=
      by_contra fun hne ↦ h0 ((mem_glGrading_iff.mp hM) a b hne)
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
    · simp only [superConjTranspose_apply, idxParity_zero, zero_ne_one, and_false, ↓reduceIte,
        Complex.star_def, starRingEnd_self_apply, coordMul_zero, coordDeriv_zero]
      rw [superFockInner_mulY_left, superFockInner_derivY_left]
    · simp [idxParity_zero, idxParity_succ] at hd
    · simp [idxParity_zero, idxParity_succ] at hd
    · simp only [superConjTranspose_apply, idxParity_succ, one_ne_zero, false_and, ↓reduceIte,
        Complex.star_def, starRingEnd_self_apply, coordMul_succ, coordDeriv_succ]
      rw [superFockInner_mulX_left, parityOp_apply_odd (isSuperderivation_derivX n j).1, map_neg,
        LinearMap.neg_apply, superFockInner_derivX_left, neg_neg,
        show parityOp n (parityOp n p) = p from LinearMap.congr_fun (parityOp_comp_parityOp n) p]

/-- Odd `gl(1|2n)` super-adjoint identity under `superFockInner n`. -/
theorem superFockInner_glAction_left_one {n : ℕ}
    {M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ} (hM : M ∈ glGrading n 1)
    (p q : SuperPoly n) :
    superFockInner n (glAction n M p) q =
      superFockInner n p (glAction n (superConjTranspose M) (parityOp n q)) := by
  have hMst : superConjTranspose M ∈ glGrading n 1 := by
    rw [mem_glGrading_iff] at hM ⊢
    intro i j hij; rw [superConjTranspose_apply, hM j i (by rwa [add_comm])]; simp
  rw [show glAction n (superConjTranspose M) (parityOp n q) =
      -parityOp n (glAction n (superConjTranspose M) q) by
      rw [parityOp_apply_odd (glAction_mem_grading n hMst), neg_neg], map_neg,
    ← superFockInner_parityOp_left]
  simp only [glAction_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    map_sum, map_smul, map_smulₛₗ, smul_eq_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h0 : M a b = 0
  · rw [superConjTranspose_apply, h0]; simp
  · have hd : idxParity a + idxParity b = 1 :=
      by_contra fun hne' ↦ h0 ((mem_glGrading_iff.mp hM) a b hne')
    have hne : (1 : ZMod 2) ≠ 0 := by decide
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
    · rw [idxParity_zero, add_zero] at hd; exact absurd hd.symm hne
    · simp only [superConjTranspose_apply, idxParity_zero, idxParity_succ, one_ne_zero, false_and,
        ↓reduceIte, Complex.star_def, starRingEnd_self_apply, coordMul_zero, coordDeriv_succ,
        coordMul_succ, coordDeriv_zero]
      rw [superFockInner_mulY_left, superFockInner_derivX_left, mul_neg]
    · simp only [superConjTranspose_apply, idxParity_zero, idxParity_succ, and_self, ↓reduceIte,
        map_neg, Complex.star_def, starRingEnd_self_apply, neg_mul, neg_neg, coordMul_succ,
        coordDeriv_zero, coordMul_zero, coordDeriv_succ]
      rw [superFockInner_mulX_left, parityOp_apply_even (isSuperderivation_derivY n).1,
        superFockInner_derivY_left]
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [idxParity_succ, idxParity_succ, h11] at hd; exact absurd hd.symm hne

/-- Decomposition of `X : Osp n` into its even and odd homogeneous parts. -/
theorem osp_eq_decomp_zero_add_one {n : ℕ} (X : Osp n) :
    X = ((DirectSum.decompose (ospGrading n) X 0 : ospGrading n 0) : Osp n) +
      ((DirectSum.decompose (ospGrading n) X 1 : ospGrading n 1) : Osp n) := by
  conv_lhs => rw [← DirectSum.sum_support_decompose (ospGrading n) X]
  have hsub : (DirectSum.decompose (ospGrading n) X).support ⊆ ({0, 1} : Finset (ZMod 2)) :=
    fun i _ ↦ by rcases zmod2_eq_zero_or_one i with rfl | rfl <;> simp
  rw [Finset.sum_subset hsub (fun i _ hi ↦ by simp [DFinsupp.notMem_support_iff.mp hi]),
    Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]

/-- Super Laplace operator `∇^2` commutes with the action of `osp(1|2n)`. -/
theorem laplaceOp_comm_osp (n : ℕ) (X : Osp n) :
    laplaceOp n * glAction n X.1 = glAction n X.1 * laplaceOp n := by
  have hmem : ∀ {d : ZMod 2} {Y : Osp n}, Y ∈ ospGrading n d →
      laplaceOp n * glAction n Y.1 = glAction n Y.1 * laplaceOp n := fun {d Y} hY ↦ by
    refine LinearMap.ext fun p ↦ sub_eq_zero.mp (superFockInner_nondegenerate n fun q ↦ ?_)
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]; simp only [mul_apply_eq_comp]
    have hgl : Y.1 ∈ glGrading n d := hY; set Z := ospSuperConjTranspose Y
    have hlap : ∀ u v, superFockInner n (laplaceOp n u) v = superFockInner n u (rSqOp n v) :=
      fun u v ↦ by rw [← superFockInner_conj_symm, ← superFockInner_rSqOp_left,
        superFockInner_conj_symm]
    rcases zmod2_eq_zero_or_one d with rfl | rfl
    · have hc := LinearMap.congr_fun (rSqOp_comm_osp n Z) q
      simp only [mul_apply_eq_comp] at hc
      rw [hlap, superFockInner_glAction_left_zero hgl, superFockInner_glAction_left_zero hgl, hlap]
      exact congrArg (superFockInner n p) hc.symm
    · have hc := LinearMap.congr_fun (rSqOp_comm_osp n Z) (parityOp n q)
      simp only [mul_apply_eq_comp] at hc
      rw [hlap, superFockInner_glAction_left_one hgl, superFockInner_glAction_left_one hgl, hlap,
        parityOp_apply_even (rSqOp_isHomogeneous_zero n)]
      exact congrArg (superFockInner n p) hc.symm
  conv_lhs => rw [osp_eq_decomp_zero_add_one X]
  conv_rhs => rw [osp_eq_decomp_zero_add_one X]
  simp only [Submodule.coe_add, map_add, mul_add, add_mul,
    hmem (DirectSum.decompose (ospGrading n) X 0).2,
    hmem (DirectSum.decompose (ospGrading n) X 1).2]

/-! ### Cartan weights, weight projectors, `osp(1|2n)`-submodules, and orthogonality -/

/-- The two odd coordinate blocks `oddCoord₁` and `oddCoord₂` are disjoint. -/
theorem oddCoord₁_ne_oddCoord₂ {n : ℕ} (i j : Fin n) : oddCoord₁ i ≠ oddCoord₂ j :=
  fun h ↦ by have := congrArg Fin.val h; simp at this; omega

/-- Injectivity of `oddCoord₁`. -/
theorem oddCoord₁_inj {n : ℕ} {i j : Fin n} (h : oddCoord₁ i = oddCoord₁ j) : i = j :=
  Fin.ext (by have := congrArg Fin.val h; simpa using this)

/-- Injectivity of `oddCoord₂`. -/
theorem oddCoord₂_inj {n : ℕ} {i j : Fin n} (h : oddCoord₂ i = oddCoord₂ j) : i = j :=
  Fin.ext (by have := congrArg Fin.val h; simpa using this)

/-- The matrix index blocks `oddIdx₁` and `oddIdx₂` are disjoint. -/
theorem oddIdx₁_ne_oddIdx₂ {n : ℕ} (i j : Fin n) : oddIdx₁ i ≠ oddIdx₂ j := by
  rw [← oddCoord₁_succ, ← oddCoord₂_succ]
  exact (Fin.succ_injective _).ne (oddCoord₁_ne_oddCoord₂ i j)

/-- The even index `0` is distinct from every `oddIdx₁ i`. -/
theorem zero_ne_oddIdx₁ {n : ℕ} (i : Fin n) : (0 : Fin (2 * n + 1)) ≠ oddIdx₁ i := by
  rw [← oddCoord₁_succ]; exact (Fin.succ_ne_zero _).symm

/-- The even index `0` is distinct from every `oddIdx₂ i`. -/
theorem zero_ne_oddIdx₂ {n : ℕ} (i : Fin n) : (0 : Fin (2 * n + 1)) ≠ oddIdx₂ i := by
  rw [← oddCoord₂_succ]; exact (Fin.succ_ne_zero _).symm

private lemma oddIdx₁_eq_iff {n : ℕ} (i j : Fin n) : oddIdx₁ i = oddIdx₁ j ↔ j = i :=
  ⟨fun h ↦ (oddCoord₁_inj (Fin.succ_inj.mp (by simpa [oddCoord₁_succ] using h))).symm,
    fun h ↦ h ▸ rfl⟩

private lemma oddIdx₂_eq_iff {n : ℕ} (i j : Fin n) : oddIdx₂ i = oddIdx₂ j ↔ j = i :=
  ⟨fun h ↦ (oddCoord₂_inj (Fin.succ_inj.mp (by simpa [oddCoord₂_succ] using h))).symm,
    fun h ↦ h ▸ rfl⟩

/-- Cartan weight of the exterior index set `S` at coordinate `i : Fin n`. -/
def monomWeight (n : ℕ) (S : Finset (Fin (2 * n))) (i : Fin n) : ℤ :=
  (if oddCoord₁ i ∈ S then 1 else 0) - (if oddCoord₂ i ∈ S then 1 else 0)

/-- Definitional expansion of `monomWeight`. -/
theorem monomWeight_def (n : ℕ) (S : Finset (Fin (2 * n))) (i : Fin n) :
    monomWeight n S i =
      (if oddCoord₁ i ∈ S then 1 else 0) - (if oddCoord₂ i ∈ S then 1 else 0) := by rfl

private lemma mulX_derivX_same_monom (n a : ℕ) (S : Finset (Fin (2 * n))) (i : Fin (2 * n)) :
    mulX n i (derivX n i (monom n a S)) = if i ∈ S then monom n a S else 0 := by
  rw [derivX_monom]
  by_cases hi : i ∈ S
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd hi h, ite_eq_left_iff.mpr fun h ↦ absurd hi h,
      map_zsmul, mulX_monom, ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.notMem_erase i S),
      Finset.insert_erase hi]
    have hfilt : ((S.erase i).filter (· < i)).card = (S.filter (· < i)).card := by
      congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hj⟩, hlt⟩ ↦ ⟨hj, hlt⟩, fun ⟨hj, hlt⟩ ↦ ⟨⟨ne_of_lt hlt, hj⟩, hlt⟩⟩
    rw [hfilt, smul_smul, ← mul_pow]; simp
  · simp [hi]

theorem cartanH_monom (n a : ℕ) (S : Finset (Fin (2 * n))) (i : Fin n) :
    glAction n (cartanH n i).1 (monom n a S) = (monomWeight n S i : ℂ) • monom n a S := by
  rw [cartanH_val, map_sub, glAction_single, glAction_single, one_smul, one_smul,
    ← oddCoord₁_succ, ← oddCoord₂_succ, coordMul_succ, coordDeriv_succ, coordMul_succ,
    coordDeriv_succ, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    mulX_derivX_same_monom, mulX_derivX_same_monom, monomWeight_def]
  by_cases h1 : oddCoord₁ i ∈ S <;> by_cases h2 : oddCoord₂ i ∈ S
  · simp [h1, h2]
  · simp [h1, h2]
  · simp only [h1, h2, ↓reduceIte, zero_sub, Int.cast_neg, Int.cast_one]
    exact (neg_one_smul ℂ (monom n a S)).symm
  · simp [h1, h2]

/-- `v` is a weight vector of Cartan weight `w : Fin n → ℂ`. -/
@[expose] def IsWeightVec (n : ℕ) (w : Fin n → ℂ) (v : SuperPoly n) : Prop :=
  ∀ i : Fin n, glAction n (cartanH n i).1 v = w i • v

/-- `v` is annihilated by the positive root nilradical `𝔫^+` of `osp(1|2n)`. -/
@[expose] def IsAnnihilatedByPosRoots (n : ℕ) (v : SuperPoly n) : Prop :=
  (∀ i j : Fin n, i < j → glAction n (ospA n i j).1 v = 0) ∧
    (∀ i : Fin n, glAction n (ospBDiag n i).1 v = 0) ∧
    (∀ i j : Fin n, i < j → glAction n (ospB n i j).1 v = 0) ∧
    (∀ i : Fin n, glAction n (ospP n i).1 v = 0)

theorem IsAnnihilatedByPosRoots.ospB_apply {n : ℕ} {v : SuperPoly n}
    (hv : IsAnnihilatedByPosRoots n v) (i j : Fin n) :
    glAction n (ospB n i j).1 v = 0 := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hv.2.2.1 i j hij
  · rw [show (ospB n i i).1 = (2 : ℂ) • (ospBDiag n i).1 by
        rw [ospB_val, ospBDiag_val, ← two_smul ℂ],
      map_smul, LinearMap.smul_apply, hv.2.1 i, smul_zero]
  · rw [show (ospB n i j).1 = (ospB n j i).1 by rw [ospB_val, ospB_val]; exact add_comm _ _]
    exact hv.2.2.1 j i hji

/-- `v` is a highest-weight vector of weight `w` for `osp(1|2n)`. -/
@[expose] def IsHighestWeightVec (n : ℕ) (w : Fin n → ℂ) (v : SuperPoly n) : Prop :=
  v ≠ 0 ∧ IsWeightVec n w v ∧ IsAnnihilatedByPosRoots n v

/-- `W` is an `osp(1|2n)`-invariant subspace of `SuperPoly n`. -/
@[expose] def IsOspSubmodule (n : ℕ) (W : Submodule ℂ (SuperPoly n)) : Prop :=
  ∀ (X : Osp n) {v : SuperPoly n}, v ∈ W → glAction n X.1 v ∈ W

/-- `V` is an irreducible `osp(1|2n)`-submodule of `SuperPoly n`. -/
@[expose] def IsIrreducibleOspModule (n : ℕ) (V : Submodule ℂ (SuperPoly n)) : Prop :=
  IsOspSubmodule n V ∧ V ≠ ⊥ ∧
    ∀ W : Submodule ℂ (SuperPoly n), W ≤ V → IsOspSubmodule n W → W = ⊥ ∨ W = V

/-- `V` is an irreducible `osp(1|2n)`-module of highest weight `w`. -/
@[expose] def IsHighestWeightOspModule (n : ℕ) (w : Fin n → ℂ) (V : Submodule ℂ (SuperPoly n)) :
    Prop :=
  IsIrreducibleOspModule n V ∧ ∃ v ∈ V, IsHighestWeightVec n w v

/-- Fundamental weight `∑_{j < ℓ} δ_j` on `Fin n`. -/
def fundamentalWeight (n ℓ : ℕ) (i : Fin n) : ℂ := if i.val < ℓ then 1 else 0

/-- Definitional expansion of `fundamentalWeight`. -/
theorem fundamentalWeight_def (n ℓ : ℕ) (i : Fin n) :
    fundamentalWeight n ℓ i = if i.val < ℓ then 1 else 0 := by rfl

/-- Commutator identity for `glAction n` when the left matrix `X` is even. -/
theorem glAction_comm_of_even {n : ℕ} {d : ZMod 2}
    {X Y : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ}
    (hX : X ∈ glGrading n 0) (hY : Y ∈ glGrading n d) :
    glAction n (X * Y - Y * X) = glAction n X * glAction n Y - glAction n Y * glAction n X := by
  have hb := glAction_bracket n hX hY
  rw [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem (glGrading n) hX hY,
    Superalgebra.supercommutator_zero_left, Superalgebra.supercommutator_zero_left] at hb
  exact hb

/-- Characterization of degree-`k` homogeneous superpolynomials as `k`-eigenvectors of `eulerOp`. -/
theorem mem_superPolyHomog_iff_eulerOp {n k : ℕ} {p : SuperPoly n} :
    p ∈ superPolyHomog n k ↔ eulerOp n p = (k : ℂ) • p := by
  refine ⟨fun hp ↦ eulerOp_apply_of_mem_homog hp, fun hp ↦ ?_⟩
  rw [mem_superPolyHomog_iff]; intro q hq
  have h1 := congrArg (fun u ↦ (superPolyBasis n).repr u q) hp
  rw [repr_diag_op (eulerOp n) (fun r ↦ ((r.1 + r.2.card : ℕ) : ℂ)) (eulerOp_monom n),
    map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
  exact Nat.cast_injective (mul_right_cancel₀ hq h1)

/-- The `gl(1|2n)` action preserves every homogeneous degree subspace `superPolyHomog n k`. -/
theorem glAction_mem_superPolyHomog {n k : ℕ}
    (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) {p : SuperPoly n}
    (hp : p ∈ superPolyHomog n k) : glAction n M p ∈ superPolyHomog n k := by
  have h1 : (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) ∈ glGrading n 0 :=
    SetLike.GradedOne.one_mem
  have hcomm : eulerOp n * glAction n M = glAction n M * eulerOp n := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single M]
    conv_rhs => rw [Matrix.matrix_eq_sum_single M]
    simp only [map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hc := glAction_comm_of_even h1 (single_mem_glGrading a b (M a b))
    rw [one_mul, mul_one, sub_self, map_zero, ← eulerOp_eq_glAction_one] at hc
    exact sub_eq_zero.mp hc.symm
  rw [mem_superPolyHomog_iff_eulerOp] at hp ⊢
  have h := LinearMap.congr_fun hcomm p; simp only [mul_apply_eq_comp] at h; rw [h, hp, map_smul]

theorem harmonicHomog_isOspSubmodule (n k : ℕ) : IsOspSubmodule n (harmonicHomog n k) := by
  intro X v hv; rw [mem_harmonicHomog_iff] at hv ⊢
  refine ⟨glAction_mem_superPolyHomog X.1 hv.1, ?_⟩
  have h := LinearMap.congr_fun (laplaceOp_comm_osp n X) v
  simp only [mul_apply_eq_comp] at h; rw [h, hv.2, map_zero]

/-- Explicit 3-eigenvalue polynomial projector onto the `ε`-eigenspace of `cartanH n i`. -/
noncomputable def cartanProj (n : ℕ) (i : Fin n) (ε : ℤ) : Module.End ℂ (SuperPoly n) :=
  let H := glAction n (cartanH n i).1
  if ε = 1 then (1 / 2 : ℂ) • (H * (H + 1))
  else if ε = -1 then (1 / 2 : ℂ) • (H * (H - 1))
  else if ε = 0 then 1 - H * H
  else 0

theorem cartanProj_monom (n : ℕ) (i : Fin n) (ε : ℤ) (a : ℕ) (S : Finset (Fin (2 * n))) :
    cartanProj n i ε (monom n a S) = if monomWeight n S i = ε then monom n a S else 0 := by
  have hH := cartanH_monom n a S i
  have hw : monomWeight n S i = -1 ∨ monomWeight n S i = 0 ∨ monomWeight n S i = 1 := by
    rw [monomWeight_def]
    by_cases h1 : oddCoord₁ i ∈ S <;> by_cases h2 : oddCoord₂ i ∈ S <;> simp [h1, h2]
  have h1op : ∀ x : SuperPoly n, (1 : Module.End ℂ (SuperPoly n)) x = x := fun _ ↦ rfl
  unfold cartanProj
  by_cases h1 : ε = 1
  · subst h1
    simp only [↓reduceIte, LinearMap.smul_apply, mul_apply_eq_comp, LinearMap.add_apply, h1op,
      hH, map_add, map_smul, smul_smul, ← add_smul]
    rcases hw with h | h | h <;> rw [h]
    · rw [ite_eq_right_iff.mpr fun hc ↦ by omega]; norm_num
    · rw [ite_eq_right_iff.mpr fun hc ↦ by omega]; norm_num
    · simp only [↓reduceIte, Int.cast_one]; norm_num
  · by_cases h2' : ε = -1
    · subst h2'
      simp only [show (-1 : ℤ) ≠ 1 by omega, ↓reduceIte, LinearMap.smul_apply, mul_apply_eq_comp,
        LinearMap.sub_apply, h1op, hH, map_sub, map_smul, smul_smul, ← sub_smul]
      rcases hw with h | h | h <;> rw [h]
      · simp only [↓reduceIte, Int.cast_neg, Int.cast_one]; norm_num
      · rw [ite_eq_right_iff.mpr fun hc ↦ by omega]; norm_num
      · rw [ite_eq_right_iff.mpr fun hc ↦ by omega]; norm_num
    · by_cases h3 : ε = 0
      · subst h3
        simp only [show (0 : ℤ) ≠ 1 by omega, show (0 : ℤ) ≠ -1 by omega, ↓reduceIte,
          LinearMap.sub_apply, h1op, mul_apply_eq_comp, hH, map_smul, smul_smul]
        rcases hw with h | h | h <;> rw [h] <;> simp
      · simp only [h1, h2', h3, ↓reduceIte, LinearMap.zero_apply]
        symm; exact ite_eq_right_iff.mpr fun heq ↦ by rcases hw with h | h | h <;> omega

/-- Full Cartan weight projector onto weight `μ : Fin n → ℤ`. -/
noncomputable def weightProj (n : ℕ) (μ : Fin n → ℤ) : Module.End ℂ (SuperPoly n) :=
  (List.finRange n).foldr (fun i acc ↦ cartanProj n i (μ i) ∘ₗ acc) 1

private lemma weightProj_list_monom (n : ℕ) (μ : Fin n → ℤ) (L : List (Fin n)) (a : ℕ)
    (S : Finset (Fin (2 * n))) :
    (L.foldr (fun i acc ↦ cartanProj n i (μ i) ∘ₗ acc) (1 : Module.End ℂ (SuperPoly n)))
      (monom n a S) = if ∀ i ∈ L, monomWeight n S i = μ i then monom n a S else 0 := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.foldr_cons, LinearMap.comp_apply, ih]
    by_cases hL : ∀ j ∈ L, monomWeight n S j = μ j
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hL h, cartanProj_monom]
      by_cases hi : monomWeight n S i = μ i
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h,
          ite_eq_left_iff.mpr fun h ↦ absurd
            (fun j hj ↦ (List.mem_cons.mp hj).elim (· ▸ hi) (hL j)) h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi,
          ite_eq_right_iff.mpr fun h ↦ absurd (h i List.mem_cons_self) hi]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hL, map_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd (fun j hj ↦ h j (List.mem_cons_of_mem i hj)) hL]

theorem weightProj_monom (n : ℕ) (μ : Fin n → ℤ) (a : ℕ) (S : Finset (Fin (2 * n))) :
    weightProj n μ (monom n a S) = if monomWeight n S = μ then monom n a S else 0 := by
  rw [weightProj, weightProj_list_monom]
  congr 1; exact propext ⟨fun h ↦ funext fun i ↦ h i (List.mem_finRange i),
    fun h i _ ↦ congrFun h i⟩

/-- Finite set `{-1, 0, 1}^n` of all possible monomial Cartan weights on `SuperPoly n`. -/
def weightSet (n : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ : Fin n ↦ ({-1, 0, 1} : Finset ℤ)

/-- Definitional expansion of `weightSet`. -/
theorem weightSet_def (n : ℕ) :
    weightSet n = Fintype.piFinset fun _ : Fin n ↦ ({-1, 0, 1} : Finset ℤ) := by rfl

/-- Every monomial Cartan weight belongs to `weightSet n`. -/
theorem monomWeight_mem_weightSet (n : ℕ) (S : Finset (Fin (2 * n))) :
    monomWeight n S ∈ weightSet n := by
  rw [weightSet_def, Fintype.mem_piFinset]; intro i; rw [monomWeight_def]
  by_cases h1 : oddCoord₁ i ∈ S <;> by_cases h2 : oddCoord₂ i ∈ S <;> simp [h1, h2]

theorem sum_weightProj (n : ℕ) (v : SuperPoly n) :
    ∑ μ ∈ weightSet n, weightProj n μ v = v := by
  induction v using superPoly_induction with
  | h0 => simp
  | hsmul c u hu => simp only [map_smul, ← Finset.smul_sum, hu]
  | hadd u w hu hw => simp only [map_add, Finset.sum_add_distrib, hu, hw]
  | hmon a S =>
    rw [Finset.sum_eq_single (monomWeight n S)]
    · simp [weightProj_monom]
    · intro μ _ hne; rw [weightProj_monom, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne]
    · exact fun hna ↦ absurd (monomWeight_mem_weightSet n S) hna

theorem weightProj_isWeightVec (n : ℕ) (μ : Fin n → ℤ) (v : SuperPoly n) :
    IsWeightVec n (fun i ↦ (μ i : ℂ)) (weightProj n μ v) := by
  intro i
  induction v using superPoly_induction with
  | h0 => simp
  | hsmul c u hu => rw [map_smul, map_smul, hu, smul_comm]
  | hadd u w hu hw => rw [map_add, map_add, hu, hw, smul_add]
  | hmon a S => rw [weightProj_monom]; split_ifs with h <;> simp [cartanH_monom, h]

theorem isWeightVec_iff_repr {n : ℕ} {μ : Fin n → ℤ} {v : SuperPoly n} :
    IsWeightVec n (fun i ↦ (μ i : ℂ)) v ↔
      ∀ q, (superPolyBasis n).repr v q ≠ 0 → monomWeight n q.2 = μ := by
  constructor
  · intro hv q hq; ext i
    have hi := congrArg (fun p ↦ (superPolyBasis n).repr p q) (hv i)
    rw [repr_diag_op (glAction n (cartanH n i).1) (fun r ↦ (monomWeight n r.2 i : ℂ))
      (fun a S ↦ cartanH_monom n a S i), map_smul, Finsupp.smul_apply, smul_eq_mul] at hi
    exact Int.cast_injective (mul_right_cancel₀ hq hi)
  · intro h i; conv_lhs => rw [superPoly_eq_sum_repr v]
    conv_rhs => rw [superPoly_eq_sum_repr v]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [map_smul, cartanH_monom, h q (Finsupp.mem_support_iff.mp hq), smul_comm]

theorem IsOspSubmodule.cartanProj_mem {n : ℕ} {W : Submodule ℂ (SuperPoly n)}
    (hW : IsOspSubmodule n W) (i : Fin n) (ε : ℤ) {v : SuperPoly n} (hv : v ∈ W) :
    cartanProj n i ε v ∈ W := by
  unfold cartanProj; split_ifs
  · exact W.smul_mem _ (hW (cartanH n i) (W.add_mem (hW (cartanH n i) hv) hv))
  · exact W.smul_mem _ (hW (cartanH n i) (W.sub_mem (hW (cartanH n i) hv) hv))
  · exact W.sub_mem hv (hW (cartanH n i) (hW (cartanH n i) hv))
  · exact W.zero_mem

theorem IsOspSubmodule.weightProj_mem {n : ℕ} {W : Submodule ℂ (SuperPoly n)}
    (hW : IsOspSubmodule n W) (μ : Fin n → ℤ) {v : SuperPoly n} (hv : v ∈ W) :
    weightProj n μ v ∈ W := by
  rw [weightProj]; generalize List.finRange n = L
  induction L generalizing v with
  | nil => exact hv
  | cons i L ih =>
    simp only [List.foldr_cons, LinearMap.comp_apply]; exact hW.cartanProj_mem i (μ i) (ih hv)

private lemma neg_one_pow_card_eq_prod_weight (n : ℕ) (S : Finset (Fin (2 * n))) :
    (-1 : ℤ) ^ S.card = ∏ i : Fin n, (-1 : ℤ) ^ (monomWeight n S i).natAbs := by
  have hdisj : Disjoint (Finset.univ.image (oddCoord₁ (n := n)))
      (Finset.univ.image (oddCoord₂ (n := n))) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j, _, h⟩; exact oddCoord₁_ne_oddCoord₂ i j h.symm
  have hunion : Finset.univ.image (oddCoord₁ (n := n)) ∪
      Finset.univ.image (oddCoord₂ (n := n)) = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    by_cases hx : x.val < n
    · exact Or.inl ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
    · exact Or.inr ⟨⟨x.val - n, by omega⟩, Fin.ext (by simp; omega)⟩
  have hcard : S.card = ∑ i : Fin n,
      ((if oddCoord₁ i ∈ S then 1 else 0) + (if oddCoord₂ i ∈ S then 1 else 0)) := by
    rw [show S.card = ∑ x : Fin (2 * n), if x ∈ S then 1 else 0 by simp, ← hunion,
      Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ oddCoord₁_inj h),
      Finset.sum_image (fun _ _ _ _ h ↦ oddCoord₂_inj h), Finset.sum_add_distrib]
  rw [hcard, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [monomWeight_def]
  by_cases h1 : oddCoord₁ i ∈ S <;> by_cases h2 : oddCoord₂ i ∈ S <;> simp [h1, h2]

theorem IsOspSubmodule.parityOp_mem {n : ℕ} {W : Submodule ℂ (SuperPoly n)}
    (hW : IsOspSubmodule n W) {v : SuperPoly n} (hv : v ∈ W) : parityOp n v ∈ W := by
  have heq : ∀ u : SuperPoly n, parityOp n u = ∑ μ ∈ weightSet n,
      ((∏ i : Fin n, (-1 : ℤ) ^ (μ i).natAbs : ℤ) : ℂ) • weightProj n μ u := fun u ↦ by
    induction u using superPoly_induction with
    | h0 => simp
    | hsmul c x hx =>
      rw [map_smul, hx, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_comm]
    | hadd x y hx hy =>
      rw [map_add, hx, hy, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_add, smul_add]
    | hmon a S =>
      rw [Finset.sum_eq_single (monomWeight n S)]
      · simp [weightProj_monom, parityOp_monom, neg_one_pow_card_eq_prod_weight]
      · intro μ _ hne
        rw [weightProj_monom, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne, smul_zero]
      · exact fun hna ↦ absurd (monomWeight_mem_weightSet n S) hna
  rw [heq v]; exact Submodule.sum_mem _ fun μ _ ↦ W.smul_mem _ (hW.weightProj_mem μ hv)

/-- Super-Fock orthogonal complement of `W` inside `V`. -/
def ospOrthogonal (n : ℕ) (V W : Submodule ℂ (SuperPoly n)) : Submodule ℂ (SuperPoly n) where
  carrier := {u ∈ V | ∀ w ∈ W, superFockInner n u w = 0}
  add_mem' {u₁ u₂} h₁ h₂ := ⟨V.add_mem h₁.1 h₂.1, fun w hw ↦ by
    rw [map_add, LinearMap.add_apply, h₁.2 w hw, h₂.2 w hw, add_zero]⟩
  zero_mem' := ⟨V.zero_mem, fun _ _ ↦ by simp⟩
  smul_mem' c {u} hu := ⟨V.smul_mem c hu.1, fun w hw ↦ by
    rw [map_smul, LinearMap.smul_apply, hu.2 w hw, smul_zero]⟩

@[simp] theorem mem_ospOrthogonal_iff {n : ℕ} {V W : Submodule ℂ (SuperPoly n)} {u : SuperPoly n} :
    u ∈ ospOrthogonal n V W ↔ u ∈ V ∧ ∀ w ∈ W, superFockInner n u w = 0 := Iff.rfl

theorem ospOrthogonal_le (n : ℕ) (V W : Submodule ℂ (SuperPoly n)) :
    ospOrthogonal n V W ≤ V := fun _ hu ↦ hu.1

theorem ospOrthogonal_isOspSubmodule {n : ℕ} {V W : Submodule ℂ (SuperPoly n)}
    (hV : IsOspSubmodule n V) (hW : IsOspSubmodule n W) :
    IsOspSubmodule n (ospOrthogonal n V W) := by
  intro X u hu; refine ⟨hV X hu.1, fun w hw ↦ ?_⟩
  rw [osp_eq_decomp_zero_add_one X, Submodule.coe_add, map_add, LinearMap.add_apply, map_add,
    LinearMap.add_apply]
  set X₀ : Osp n := (DirectSum.decompose (ospGrading n) X 0).1
  set X₁ : Osp n := (DirectSum.decompose (ospGrading n) X 1).1
  have hX₀ : X₀.1 ∈ glGrading n 0 := (DirectSum.decompose (ospGrading n) X 0).2
  have hX₁ : X₁.1 ∈ glGrading n 1 := (DirectSum.decompose (ospGrading n) X 1).2
  have h0 : superFockInner n u (glAction n (superConjTranspose X₀.1) w) = 0 :=
    hu.2 _ (hW (ospSuperConjTranspose X₀) hw)
  have h1 : superFockInner n u (glAction n (superConjTranspose X₁.1) (parityOp n w)) = 0 :=
    hu.2 _ (hW (ospSuperConjTranspose X₁) (hW.parityOp_mem hw))
  rw [superFockInner_glAction_left_zero hX₀, superFockInner_glAction_left_one hX₁, h0, h1, add_zero]

theorem eq_of_ospOrthogonal_eq_bot {n : ℕ} {V W : Submodule ℂ (SuperPoly n)}
    [FiniteDimensional ℂ V] (hWV : W ≤ V) (hbot : ospOrthogonal n V W = ⊥) : W = V := by
  have : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le hWV
  have : Module.Free ℂ W := Module.Free.of_divisionRing ℂ W
  let b := Module.finBasis ℂ W
  let Φ : V →ₗ[ℂ] (Fin (Module.finrank ℂ W) → ℂ) :=
    { toFun := fun u i ↦ superFockInner n u.1 (b i).1
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp }
  have hinj : Function.Injective Φ := fun u₁ u₂ h ↦ sub_eq_zero.mp (by
    have hu_orth : (u₁ - u₂).1 ∈ ospOrthogonal n V W := by
      refine ⟨(u₁ - u₂).2, fun w hw ↦ ?_⟩
      have hw_eq : w = ∑ i, b.repr ⟨w, hw⟩ i • (b i).1 := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
          congrArg Subtype.val (b.sum_repr ⟨w, hw⟩).symm
      rw [hw_eq, map_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi0 : superFockInner n (u₁ - u₂).1 (b i).1 = 0 := by
        rw [Submodule.coe_sub, map_sub, LinearMap.sub_apply, sub_eq_zero]; exact congrFun h i
      rw [map_smulₛₗ, hi0, smul_zero]
    rw [hbot, Submodule.mem_bot] at hu_orth; exact Subtype.ext hu_orth)
  have hle : Module.finrank ℂ V ≤ Module.finrank ℂ W := by
    simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hinj
  exact Submodule.eq_of_le_of_finrank_eq hWV (le_antisymm (Submodule.finrank_mono hWV) hle)

/-- Multiplication formula for standard matrix units `E_{ab} E_{cd}`. -/
theorem single_mul_single_ite {n : ℕ} (a b c d : Fin (2 * n + 1)) :
    Matrix.single a b (1 : ℂ) * Matrix.single c d (1 : ℂ) =
      if b = c then Matrix.single a d 1 else 0 := by
  by_cases h : b = c
  · subst h; simp [Matrix.single_mul_single_same]
  · rw [Matrix.single_mul_single_of_ne (h := h), ite_eq_right_iff.mpr fun h' ↦ absurd h' h]

private lemma ite_single_left_eq_smul {n : ℕ} (x a b : Fin (2 * n + 1)) :
    (if x = a then Matrix.single x b (1 : ℂ) else 0) =
      (if a = x then (1 : ℂ) else 0) • Matrix.single a b (1 : ℂ) := by
  by_cases h : a = x
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma ite_single_right_eq_smul {n : ℕ} (a b x : Fin (2 * n + 1)) :
    (if b = x then Matrix.single a x (1 : ℂ) else 0) =
      (if b = x then (1 : ℂ) else 0) • Matrix.single a b (1 : ℂ) := by
  by_cases h : b = x
  · subst h; simp
  · simp [h]

private lemma cartanH_comm_single {n : ℕ} (r : Fin n) (a b : Fin (2 * n + 1)) :
    (cartanH n r).1 * Matrix.single a b (1 : ℂ) - Matrix.single a b (1 : ℂ) * (cartanH n r).1 =
      ((if a = oddIdx₁ r then (1 : ℂ) else 0) - (if a = oddIdx₂ r then 1 else 0) -
        (if b = oddIdx₁ r then 1 else 0) + (if b = oddIdx₂ r then 1 else 0)) •
        Matrix.single a b (1 : ℂ) := by
  rw [cartanH_val, sub_mul, mul_sub, single_mul_single_ite, single_mul_single_ite,
    single_mul_single_ite, single_mul_single_ite, ite_single_left_eq_smul,
    ite_single_left_eq_smul, ite_single_right_eq_smul, ite_single_right_eq_smul,
    ← sub_smul, ← sub_smul, ← sub_smul]
  congr 1; ring

private lemma isWeightVec_of_cartan_comm {n : ℕ} {d : ZMod 2} {X : Osp n} (hX : X ∈ ospGrading n d)
    {μ α : Fin n → ℤ} {v : SuperPoly n} (hv : IsWeightVec n (fun r ↦ (μ r : ℂ)) v)
    (hcomm : ∀ r : Fin n, (cartanH n r).1 * X.1 - X.1 * (cartanH n r).1 = (α r : ℂ) • X.1) :
    IsWeightVec n (fun r ↦ ((μ r + α r : ℤ) : ℂ)) (glAction n X.1 v) := by
  intro r
  have hHr : (cartanH n r).1 ∈ glGrading n 0 := cartanH_mem_ospGrading n r
  have hX' : X.1 ∈ glGrading n d := hX
  have hc := LinearMap.congr_fun (glAction_comm_of_even hHr hX') v
  rw [hcomm r, map_smul, LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp,
    mul_apply_eq_comp, hv r, map_smul] at hc
  rw [eq_add_of_sub_eq hc.symm]; dsimp only; rw [Int.cast_add, add_smul, add_comm]

/-- Weight-shift rule for `ospA n i j`. -/
theorem isWeightVec_glAction_ospA {n : ℕ} {μ : Fin n → ℤ} {v : SuperPoly n} (i j : Fin n)
    (hv : IsWeightVec n (fun r ↦ (μ r : ℂ)) v) :
    IsWeightVec n (fun r ↦ ((μ r + ((if r = i then 1 else 0) - (if r = j then 1 else 0)) : ℤ) : ℂ))
      (glAction n (ospA n i j).1 v) := by
  refine isWeightVec_of_cartan_comm (ospA_mem_ospGrading n i j) hv fun r ↦ ?_
  rw [ospA_val, mul_sub, sub_mul, sub_sub_sub_comm, cartanH_comm_single, cartanH_comm_single,
    smul_sub]
  simp only [oddIdx₁_eq_iff, oddIdx₂_eq_iff, oddIdx₁_ne_oddIdx₂, (oddIdx₁_ne_oddIdx₂ _ _).symm,
    ↓reduceIte]
  congr 1 <;> congr 1 <;> split_ifs <;> simp

/-- Weight-shift rule for `ospBDiag n i`. -/
theorem isWeightVec_glAction_ospBDiag {n : ℕ} {μ : Fin n → ℤ} {v : SuperPoly n} (i : Fin n)
    (hv : IsWeightVec n (fun r ↦ (μ r : ℂ)) v) :
    IsWeightVec n (fun r ↦ ((μ r + (if r = i then 2 else 0) : ℤ) : ℂ))
      (glAction n (ospBDiag n i).1 v) := by
  refine isWeightVec_of_cartan_comm (ospBDiag_mem_ospGrading n i) hv fun r ↦ ?_
  rw [ospBDiag_val, cartanH_comm_single]
  simp only [oddIdx₁_eq_iff, oddIdx₂_eq_iff, oddIdx₁_ne_oddIdx₂, (oddIdx₁_ne_oddIdx₂ _ _).symm,
    ↓reduceIte]
  congr 1; split_ifs <;> simp; ring

/-- Weight-shift rule for `ospCDiag n i`. -/
theorem isWeightVec_glAction_ospCDiag {n : ℕ} {μ : Fin n → ℤ} {v : SuperPoly n} (i : Fin n)
    (hv : IsWeightVec n (fun r ↦ (μ r : ℂ)) v) :
    IsWeightVec n (fun r ↦ ((μ r + (if r = i then -2 else 0) : ℤ) : ℂ))
      (glAction n (ospCDiag n i).1 v) := by
  refine isWeightVec_of_cartan_comm (ospCDiag_mem_ospGrading n i) hv fun r ↦ ?_
  rw [ospCDiag_val, cartanH_comm_single]
  simp only [oddIdx₁_eq_iff, oddIdx₂_eq_iff, oddIdx₁_ne_oddIdx₂, (oddIdx₁_ne_oddIdx₂ _ _).symm,
    ↓reduceIte]
  congr 1; split_ifs <;> simp; ring

/-- Weight-shift rule for `ospB n i j`. -/
theorem isWeightVec_glAction_ospB {n : ℕ} {μ : Fin n → ℤ} {v : SuperPoly n} (i j : Fin n)
    (hv : IsWeightVec n (fun r ↦ (μ r : ℂ)) v) :
    IsWeightVec n (fun r ↦ ((μ r + ((if r = i then 1 else 0) + (if r = j then 1 else 0)) : ℤ) : ℂ))
      (glAction n (ospB n i j).1 v) := by
  refine isWeightVec_of_cartan_comm (ospB_mem_ospGrading n i j) hv fun r ↦ ?_
  rw [ospB_val, mul_add, add_mul, add_sub_add_comm, cartanH_comm_single, cartanH_comm_single,
    smul_add]
  simp only [oddIdx₁_eq_iff, oddIdx₂_eq_iff, oddIdx₁_ne_oddIdx₂, (oddIdx₁_ne_oddIdx₂ _ _).symm,
    ↓reduceIte]
  congr 1 <;> congr 1 <;> split_ifs <;> simp <;> ring

/-- Weight-shift rule for `ospP n i`. -/
theorem isWeightVec_glAction_ospP {n : ℕ} {μ : Fin n → ℤ} {v : SuperPoly n} (i : Fin n)
    (hv : IsWeightVec n (fun r ↦ (μ r : ℂ)) v) :
    IsWeightVec n (fun r ↦ ((μ r + (if r = i then 1 else 0) : ℤ) : ℂ))
      (glAction n (ospP n i).1 v) := by
  refine isWeightVec_of_cartan_comm (ospP_mem_ospGrading n i) hv fun r ↦ ?_
  rw [ospP_val, mul_add, add_mul, add_sub_add_comm, cartanH_comm_single, cartanH_comm_single,
    smul_add]
  simp only [oddIdx₁_eq_iff, oddIdx₂_eq_iff, oddIdx₁_ne_oddIdx₂, (oddIdx₁_ne_oddIdx₂ _ _).symm,
    zero_ne_oddIdx₁, zero_ne_oddIdx₂, ↓reduceIte]
  congr 1 <;> congr 1 <;> split_ifs <;> simp

/-- Every nonzero `osp(1|2n)`-submodule of `SuperPoly n` contains a nonzero highest-weight
vector. -/
theorem exists_nonzero_hwVec_of_isOspSubmodule {n : ℕ} {W : Submodule ℂ (SuperPoly n)}
    (hW : IsOspSubmodule n W) (hne : W ≠ ⊥) :
    ∃ (μ : Fin n → ℤ) (v : SuperPoly n),
      v ∈ W ∧ v ≠ 0 ∧ IsWeightVec n (fun i ↦ (μ i : ℂ)) v ∧ IsAnnihilatedByPosRoots n v := by
  classical
  let active := (weightSet n).filter fun μ ↦
    ∃ v ∈ W, v ≠ 0 ∧ IsWeightVec n (fun i ↦ (μ i : ℂ)) v
  have hact : active.Nonempty := by
    obtain ⟨u, huW, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hu0; rw [← sum_weightProj n u]
    refine Finset.sum_eq_zero fun μ hμ ↦ by_contra fun hw0 ↦
      Finset.notMem_empty μ (hemp ▸ Finset.mem_filter.mpr
        ⟨hμ, weightProj n μ u, hW.weightProj_mem μ huW, hw0, weightProj_isWeightVec n μ u⟩)
  let ht : (Fin n → ℤ) → ℤ := fun μ ↦ ∑ i : Fin n, ((n - i.val : ℕ) : ℤ) * μ i
  obtain ⟨μ, hμ_mem, hμ_max⟩ := Finset.exists_max_image active ht hact
  obtain ⟨_, v, hvW, hv0, hvw⟩ := Finset.mem_filter.mp hμ_mem
  have hkill : ∀ (X : Osp n) (α : Fin n → ℤ),
      IsWeightVec n (fun r ↦ ((μ r + α r : ℤ) : ℂ)) (glAction n X.1 v) →
      (0 : ℤ) < ht α → glAction n X.1 v = 0 := fun X α hshift hpos ↦ by
    by_contra hw0
    obtain ⟨q, hq⟩ := Finsupp.support_nonempty_iff.mpr
      (show (superPolyBasis n).repr (glAction n X.1 v) ≠ 0 from
        fun h ↦ hw0 ((superPolyBasis n).repr.injective (by rw [h, map_zero])))
    have hle := hμ_max _ (Finset.mem_filter.mpr
      ⟨(isWeightVec_iff_repr.mp hshift q (Finsupp.mem_support_iff.mp hq)) ▸
        monomWeight_mem_weightSet n q.2, glAction n X.1 v, hW X hvW, hw0, hshift⟩)
    have hadd : ht (fun r ↦ μ r + α r) = ht μ + ht α := by
      simp only [ht, mul_add, Finset.sum_add_distrib]
    omega
  refine ⟨μ, v, hvW, hv0, hvw,
    fun i j hij ↦ hkill (ospA n i j) _ (isWeightVec_glAction_ospA i j hvw)
      (by simp only [ht, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have : i.val < j.val := hij; omega),
    fun i ↦ hkill (ospBDiag n i) _ (isWeightVec_glAction_ospBDiag i hvw)
      (by simp only [ht, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have := i.isLt; omega),
    fun i j _ ↦ hkill (ospB n i j) _ (isWeightVec_glAction_ospB i j hvw)
      (by simp only [ht, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have := i.isLt; have := j.isLt; omega),
    fun i ↦ hkill (ospP n i) _ (isWeightVec_glAction_ospP i hvw)
      (by simp only [ht, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte]
          have := i.isLt; omega)⟩

end Papers.arxiv_2011_08357
