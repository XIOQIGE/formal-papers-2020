module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongtao Li, "Extensions of some matrix
   inequalities related to trace and partial traces", arXiv:2003.04520,
   https://arxiv.org/abs/2003.04520v2, DOI: https://doi.org/10.1016/j.laa.2022.01.006. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.MvPolynomial.CompleteSymmetric
public import Papers.arxiv_2003_04520.BlockTraceInequalities
public import TauCeti.Data.Sym.Basic

import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Complete Symmetric Eigenvalue Functions and Symmetric Power Block Trace Inequalities

Formalization under standard Lean axioms of the Section 5 extension to complete symmetric
polynomials $s_t(X)$ and symmetric tensor powers $\vee^t X$ (including ) of
Yongtao Li, *Extensions of some matrix inequalities related to trace and partial traces*
(`arXiv:2003.04520`, `main.tex`, lines 1218–1246).

## Main declarations

- `eigenCompleteSymm`, `eigenCompleteSymm_def`, `eigenCompleteSymm_zero`,
  `eigenCompleteSymm_one_eq_trace`, `eigenCompleteSymm_conjTranspose`,
  `eigenCompleteSymm_mul_comm`, `eigenCompleteSymm_reindex`, `eigenCompleteSymm_eq_sum_sym`,
  `eigenCompleteSymm_eq_sum_monotone`, `eigenCompleteSymm_nonneg_of_posSemidef_mul`.
- `symmBasisMatrix`, `symmBasisMatrix_def`, `symmBasisMatrix_apply`,
  `symmBasisMatrix_mul_conjTranspose_eq_one`, `symmProj`, `symmProj_def`, `symmProj_apply`,
  `symmProj_conjTranspose`, `symmProj_mul_self`, `commute_symmProj_kroneckerPower`.
- `symmPowerMatrix`, `symmPowerMatrix_def`, `symmPowerMatrix_one`,
  `symmPowerMatrix_conjTranspose`, `symmPowerMatrix_mul`,
  `trace_symmPowerMatrix_eq_eigenCompleteSymm`, `fromBlocks_symmPowerMatrix_eq_conj`,
  `posSemidef_fromBlocks_symmPowerMatrix`.
- `posSemidef_fromBlocks_norm_eigenCompleteSymm_mul_sub_le` (`_re`),
  `posSemidef_fromBlocks_eigenCompleteSymm_mul_add_le` (`_re`).
- `eigenCompleteSymm_two_fin_two`, `exists_blockTrace_eigenCompleteSymm_witness_fin_two`.

## Source correspondence

`main.tex` (`arXiv:2003.04520`, lines 1218–1246):
- $s_t(X)$ (lines 1218–1223): `eigenCompleteSymm`, `eigenCompleteSymm_one_eq_trace`,
  `eigenCompleteSymm_eq_sum_sym`, `eigenCompleteSymm_eq_sum_monotone`.
-  (lines 1225–1245; stated for $t \in \{1, \ldots, k\}$ and proved here for all
  $1 \le t$): `symmPowerMatrix`, `trace_symmPowerMatrix_eq_eigenCompleteSymm`,
  `posSemidef_fromBlocks_symmPowerMatrix`,
  `posSemidef_fromBlocks_norm_eigenCompleteSymm_mul_sub_le` (`_re`),
  `posSemidef_fromBlocks_eigenCompleteSymm_mul_add_le` (`_re`).

## Formalization Notes
None.
-/

public section
noncomputable section

namespace Papers.arxiv_2003_04520

open Finset Matrix
open scoped BigOperators ComplexOrder MatrixOrder

/-! ### Complete Symmetric Functions of Eigenvalues -/

private lemma im_eq_zero_of_nonneg {z : ℂ} (hz : 0 ≤ z) : z.im = 0 := by
  rw [← RCLike.im_eq_complex_im]; exact (RCLike.nonneg_iff.mp hz).2
private lemma mul_re_of_im_zero {a b : ℂ} (ha : a.im = 0) (hb : b.im = 0) :
    (a * b).re = a.re * b.re := by simp [Complex.mul_re, ha, hb]

private lemma multiset_prod_nonneg {m : Multiset ℂ} (hm : ∀ z ∈ m, 0 ≤ z) : 0 ≤ m.prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact mul_nonneg (hm a (Multiset.mem_cons_self a s))
      (ih fun z hz ↦ hm z (Multiset.mem_cons_of_mem hz))

/-- The `t`-th complete homogeneous symmetric polynomial of the eigenvalues (roots of `X.charpoly`
counted with algebraic multiplicity) of a complex square matrix `X`. -/
def eigenCompleteSymm {k : Type*} [Fintype k] [DecidableEq k] (X : Matrix k k ℂ) (t : ℕ) : ℂ :=
  PaperLib.Multiset.hsymm X.charpoly.roots t

/-- Definitional expansion of `eigenCompleteSymm`. -/
theorem eigenCompleteSymm_def {k : Type*} [Fintype k] [DecidableEq k] (X : Matrix k k ℂ) (t : ℕ) :
    eigenCompleteSymm X t = PaperLib.Multiset.hsymm X.charpoly.roots t := by rfl

/-- The `0`-th complete homogeneous symmetric eigenvalue polynomial is `1`. -/
@[simp] theorem eigenCompleteSymm_zero {k : Type*} [Fintype k] [DecidableEq k] (X : Matrix k k ℂ) :
    eigenCompleteSymm X 0 = 1 := by exact PaperLib.Multiset.hsymm_zero_degree _

/-- The `1`-st complete homogeneous symmetric eigenvalue polynomial equals the trace. -/
@[simp] theorem eigenCompleteSymm_one_eq_trace {k : Type*} [Fintype k] [DecidableEq k]
    (X : Matrix k k ℂ) : eigenCompleteSymm X 1 = X.trace := by
  rw [eigenCompleteSymm_def, PaperLib.Multiset.hsymm_one_degree, trace_eq_sum_roots_charpoly]

/-- Taking the conjugate transpose conjugates every complete symmetric eigenvalue polynomial. -/
@[simp] theorem eigenCompleteSymm_conjTranspose {k : Type*} [Fintype k] [DecidableEq k]
    (X : Matrix k k ℂ) (t : ℕ) : eigenCompleteSymm Xᴴ t = star (eigenCompleteSymm X t) := by
  have hX : Xᴴ = Xᵀ.map (starRingEnd ℂ) := by ext i j; rfl
  have hroots : Xᴴ.charpoly.roots = X.charpoly.roots.map (starRingEnd ℂ) := by
    rw [hX, charpoly_map, charpoly_transpose,
      (IsAlgClosed.splits X.charpoly).roots_map (starRingEnd ℂ)]
  rw [eigenCompleteSymm_def, eigenCompleteSymm_def, hroots, PaperLib.Multiset.map_hsymm,
    RCLike.star_def]

/-- Commutativity of `eigenCompleteSymm` on a matrix product: `s_t(X * Y) = s_t(Y * X)`. -/
theorem eigenCompleteSymm_mul_comm {k : Type*} [Fintype k] [DecidableEq k]
    (X Y : Matrix k k ℂ) (t : ℕ) :
    eigenCompleteSymm (X * Y) t = eigenCompleteSymm (Y * X) t := by
  rw [eigenCompleteSymm_def, eigenCompleteSymm_def, charpoly_mul_comm]

/-- Reindexing row and column indices by an equivalence preserves `eigenCompleteSymm`. -/
theorem eigenCompleteSymm_reindex {m k : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] (e : m ≃ k) (X : Matrix k k ℂ) (t : ℕ) :
    eigenCompleteSymm (X.submatrix e e) t = eigenCompleteSymm X t := by
  rw [eigenCompleteSymm_def, eigenCompleteSymm_def]
  have hchar : (X.submatrix e e).charpoly = X.charpoly := by
    simpa [reindex_apply] using charpoly_reindex e.symm X
  rw [hchar]

/-- For any enumeration `lam : k → ℂ` of `X.charpoly.roots`, `eigenCompleteSymm X t` equals
`∑ u : Sym k t, (u.1.map lam).prod`. -/
theorem eigenCompleteSymm_eq_sum_sym {k : Type*} [Fintype k] [DecidableEq k]
    (X : Matrix k k ℂ) (t : ℕ) {lam : k → ℂ} (hlam : Finset.univ.val.map lam = X.charpoly.roots) :
    eigenCompleteSymm X t = ∑ u : Sym k t, (u.1.map lam).prod := by
  rw [eigenCompleteSymm_def, ← hlam, PaperLib.Multiset.hsymm_map_univ_eq_sum_sym]

/-- For any enumeration `lam : Fin m → ℂ` of `X.charpoly.roots`, `eigenCompleteSymm X t` equals
the sum over monotone `t`-tuples `j : Fin t → Fin m` of `∏ r, lam (j r)`. -/
theorem eigenCompleteSymm_eq_sum_monotone {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) (t : ℕ)
    {lam : Fin m → ℂ} (hlam : Finset.univ.val.map lam = X.charpoly.roots) :
    eigenCompleteSymm X t =
      ∑ j : {j : Fin t → Fin m // Monotone j}, ∏ r : Fin t, lam (j.1 r) := by
  rw [eigenCompleteSymm_def, ← hlam, PaperLib.Multiset.hsymm_map_fin_eq_sum_monotone]

/-- For positive semidefinite matrices `A` and `C`, `eigenCompleteSymm (A * C) t` is real and
nonnegative. -/
theorem eigenCompleteSymm_nonneg_of_posSemidef_mul {k : Type*} [Fintype k] [DecidableEq k]
    {A C : Matrix k k ℂ} (hA : A.PosSemidef) (hC : C.PosSemidef) (t : ℕ) :
    0 ≤ eigenCompleteSymm (A * C) t := by
  let R : Matrix k k ℂ := CFC.sqrt A
  have hR_herm : Rᴴ = R := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  let M : Matrix k k ℂ := R * C * Rᴴ
  have hM : M.PosSemidef := hC.mul_mul_conjTranspose_same R
  have hchar : (A * C).charpoly = M.charpoly := by
    rw [← CFC.sqrt_mul_sqrt_self A hA.nonneg, Matrix.mul_assoc R, charpoly_mul_comm]
    dsimp [M]; rw [hR_herm]
  rw [eigenCompleteSymm_def, hchar, hM.isHermitian.roots_charpoly_eq_eigenvalues,
    PaperLib.Multiset.hsymm_map_univ_eq_sum_sym]
  refine Finset.sum_nonneg fun u _ ↦ multiset_prod_nonneg fun z hz ↦ ?_
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hz
  exact RCLike.ofReal_nonneg.mpr (hM.eigenvalues_nonneg i)

private lemma im_eigenCompleteSymm_eq_zero_of_posSemidef {k : Type*} [Fintype k] [DecidableEq k]
    {A : Matrix k k ℂ} (hA : A.PosSemidef) (t : ℕ) : (eigenCompleteSymm A t).im = 0 := by
  have hnn := eigenCompleteSymm_nonneg_of_posSemidef_mul hA (PosSemidef.one (n := k)) t
  rw [Matrix.mul_one] at hnn; exact im_eq_zero_of_nonneg hnn

/-! ### Orthonormal Symmetric-Orbit Basis and Symmetric Tensor Power Matrix -/

private lemma fiber_card_pos {k : Type*} [Fintype k] [DecidableEq k] {t : ℕ} (s : Sym k t) :
    0 < Fintype.card {g : Fin t → k // Sym.ofFn g = s} := by
  obtain ⟨g, hg⟩ := Sym.ofFn_surjective s; exact Fintype.card_pos_iff.mpr ⟨⟨g, hg⟩⟩

/-- Orthonormal basis matrix from `(Fin t → k)` onto the symmetric subspace indexed by `Sym k t`,
sending each `Sym.ofFn`-fiber of `f` to its normalized indicator vector. -/
def symmBasisMatrix (k : Type*) [Fintype k] [DecidableEq k] (t : ℕ) :
    Matrix (Sym k t) (Fin t → k) ℂ :=
  Matrix.of fun s f ↦ if Sym.ofFn f = s then
    ((Real.sqrt (Fintype.card {g : Fin t → k // Sym.ofFn g = s}) : ℝ) : ℂ)⁻¹ else 0

/-- Definitional expansion of `symmBasisMatrix`. -/
theorem symmBasisMatrix_def (k : Type*) [Fintype k] [DecidableEq k] (t : ℕ) :
    symmBasisMatrix k t = Matrix.of fun s f ↦ if Sym.ofFn f = s then
      ((Real.sqrt (Fintype.card {g : Fin t → k // Sym.ofFn g = s}) : ℝ) : ℂ)⁻¹ else 0 := by rfl

/-- Entrywise evaluation of `symmBasisMatrix`. -/
@[simp, grind =]
theorem symmBasisMatrix_apply (k : Type*) [Fintype k] [DecidableEq k] (t : ℕ)
    (s : Sym k t) (f : Fin t → k) :
    symmBasisMatrix k t s f = if Sym.ofFn f = s then
      ((Real.sqrt (Fintype.card {g : Fin t → k // Sym.ofFn g = s}) : ℝ) : ℂ)⁻¹ else 0 := by rfl

/-- The rows of `symmBasisMatrix k t` are orthonormal: `B * Bᴴ = 1`. -/
theorem symmBasisMatrix_mul_conjTranspose_eq_one (k : Type*) [Fintype k] [DecidableEq k]
    (t : ℕ) : symmBasisMatrix k t * (symmBasisMatrix k t)ᴴ = 1 := by
  ext s₁ s₂; rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hs : s₁ = s₂
  · subst hs
    have hcard_pos : (0 : ℝ) < Fintype.card {g : Fin t → k // Sym.ofFn g = s₁} := by
      exact_mod_cast fiber_card_pos s₁
    have hterm : ∀ f : Fin t → k, symmBasisMatrix k t s₁ f * (symmBasisMatrix k t)ᴴ f s₁ =
        if Sym.ofFn f = s₁ then
          ((Fintype.card {g : Fin t → k // Sym.ofFn g = s₁} : ℝ) : ℂ)⁻¹ else 0 := fun f ↦ by
      rw [conjTranspose_apply, symmBasisMatrix_apply]
      by_cases hf : Sym.ofFn f = s₁
      · rw [ite_eq_left hf, ite_eq_left hf, star_inv₀, RCLike.star_def, Complex.conj_ofReal,
          ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hcard_pos.le]
      · rw [ite_eq_right hf, zero_mul, ite_eq_right hf]
    rw [ite_eq_left rfl]
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, ← Fintype.card_subtype, ← Complex.ofReal_natCast]
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hcard_pos.ne')
  · rw [ite_eq_right hs]
    refine Finset.sum_eq_zero fun f _ ↦ ?_
    rw [conjTranspose_apply, symmBasisMatrix_apply, symmBasisMatrix_apply]
    by_cases hf1 : Sym.ofFn f = s₁
    · rw [ite_eq_left hf1, ite_eq_right (hf1 ▸ hs), star_zero, mul_zero]
    · rw [ite_eq_right hf1, zero_mul]

/-- The orthogonal projection matrix `(symmBasisMatrix k t)ᴴ * symmBasisMatrix k t` onto the
symmetric tensor subspace inside `(Fin t → k)`. -/
def symmProj (k : Type*) [Fintype k] [DecidableEq k] (t : ℕ) : Matrix (Fin t → k) (Fin t → k) ℂ :=
  (symmBasisMatrix k t)ᴴ * symmBasisMatrix k t

/-- Definitional expansion of `symmProj`. -/
theorem symmProj_def (k : Type*) [Fintype k] [DecidableEq k] (t : ℕ) :
    symmProj k t = (symmBasisMatrix k t)ᴴ * symmBasisMatrix k t := by rfl

/-- Entrywise formula for `symmProj`. -/
theorem symmProj_apply (k : Type*) [Fintype k] [DecidableEq k] (t : ℕ) (f g : Fin t → k) :
    symmProj k t f g =
      if Sym.ofFn f = Sym.ofFn g then
        (Fintype.card {h : Fin t → k // Sym.ofFn h = Sym.ofFn f} : ℂ)⁻¹ else 0 := by
  rw [symmProj_def, Matrix.mul_apply]
  by_cases hfg : Sym.ofFn f = Sym.ofFn g
  · rw [ite_eq_left hfg, Finset.sum_eq_single (Sym.ofFn f)]
    · have hcard_pos : (0 : ℝ) < Fintype.card {h : Fin t → k // Sym.ofFn h = Sym.ofFn f} := by
        exact_mod_cast fiber_card_pos (Sym.ofFn f)
      rw [conjTranspose_apply, symmBasisMatrix_apply, symmBasisMatrix_apply, ite_eq_left rfl,
        ite_eq_left hfg.symm, star_inv₀, RCLike.star_def, Complex.conj_ofReal, ← mul_inv,
        ← Complex.ofReal_mul, Real.mul_self_sqrt hcard_pos.le, Complex.ofReal_natCast]
    · exact fun s _ hs ↦ by
        rw [conjTranspose_apply, symmBasisMatrix_apply, ite_eq_right hs.symm, star_zero, zero_mul]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right hfg]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [conjTranspose_apply, symmBasisMatrix_apply, symmBasisMatrix_apply]
    by_cases hf : Sym.ofFn f = s
    · rw [ite_eq_left hf, ite_eq_right (fun hg ↦ hfg (hf.trans hg.symm)), mul_zero]
    · rw [ite_eq_right hf, star_zero, zero_mul]

/-- `symmProj k t` is Hermitian. -/
@[simp] theorem symmProj_conjTranspose (k : Type*) [Fintype k] [DecidableEq k] (t : ℕ) :
    (symmProj k t)ᴴ = symmProj k t := by
  rw [symmProj_def, conjTranspose_mul, conjTranspose_conjTranspose]

/-- `symmProj k t` is idempotent. -/
@[simp] theorem symmProj_mul_self (k : Type*) [Fintype k] [DecidableEq k] (t : ℕ) :
    symmProj k t * symmProj k t = symmProj k t := by
  rw [symmProj_def, Matrix.mul_assoc, ← Matrix.mul_assoc (symmBasisMatrix k t),
    symmBasisMatrix_mul_conjTranspose_eq_one, Matrix.one_mul]

private lemma card_perm_comp_eq {k : Type*} [Fintype k] [DecidableEq k] {t : ℕ}
    (f g : Fin t → k) (hfg : Sym.ofFn f = Sym.ofFn g) :
    Fintype.card (Equiv.Perm (Fin t)) =
      Fintype.card {h : Fin t → k // Sym.ofFn h = Sym.ofFn f} *
        Fintype.card {σ : Equiv.Perm (Fin t) // f ∘ σ = g} := by
  let q : Equiv.Perm (Fin t) → {h : Fin t → k // Sym.ofFn h = Sym.ofFn f} :=
    fun σ ↦ ⟨f ∘ σ, Sym.ofFn_comp_perm σ f⟩
  have hfib : ∀ h : {h : Fin t → k // Sym.ofFn h = Sym.ofFn f},
      Fintype.card {σ : Equiv.Perm (Fin t) // q σ = h} =
        Fintype.card {σ : Equiv.Perm (Fin t) // f ∘ σ = g} := fun ⟨h, hh⟩ ↦ by
    obtain ⟨τ, hτ⟩ := Sym.ofFn_eq_ofFn_iff.mp (hfg.symm.trans hh.symm)
    exact Fintype.card_congr
      { toFun := fun ⟨σ, hσ⟩ ↦ ⟨σ * τ⁻¹, by
          have hσ' : f ∘ σ = h := congrArg Subtype.val hσ
          ext r; change (f ∘ σ) (τ⁻¹ r) = g r
          rw [hσ', ← hτ]; change g (τ (τ⁻¹ r)) = g r; simp⟩
        invFun := fun ⟨σ, hσ⟩ ↦ ⟨σ * τ, Subtype.ext <| funext fun r ↦ by
          change (f ∘ σ) (τ r) = h r; rw [hσ]; exact congrFun hτ r⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp)
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp) }
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv q), Fintype.card_sigma]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]

private lemma symmProj_eq_perm_avg {k : Type*} [Fintype k] [DecidableEq k] (t : ℕ)
    (f g : Fin t → k) :
    symmProj k t f g =
      (Fintype.card (Equiv.Perm (Fin t)) : ℂ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin t), if f ∘ σ = g then 1 else 0 := by
  rw [symmProj_apply]
  have hperm_ne : (Fintype.card (Equiv.Perm (Fin t)) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  by_cases hfg : Sym.ofFn f = Sym.ofFn g
  · have hsum : (∑ σ : Equiv.Perm (Fin t), if f ∘ σ = g then (1 : ℂ) else 0) =
        Fintype.card {σ : Equiv.Perm (Fin t) // f ∘ σ = g} := by
      rw [Finset.sum_boole, Fintype.card_subtype]
    have hmul := congrArg (Nat.cast (R := ℂ)) (card_perm_comp_eq f g hfg)
    rw [Nat.cast_mul] at hmul
    have hfib_ne : (Fintype.card {h : Fin t → k // Sym.ofFn h = Sym.ofFn f} : ℂ) ≠ 0 := by
      exact_mod_cast (fiber_card_pos (Sym.ofFn f)).ne'
    rw [ite_eq_left hfg, hsum]
    calc (Fintype.card {h : Fin t → k // Sym.ofFn h = Sym.ofFn f} : ℂ)⁻¹
        = (Fintype.card (Equiv.Perm (Fin t)) : ℂ)⁻¹ * ((Fintype.card (Equiv.Perm (Fin t)) : ℂ) *
            (Fintype.card {h : Fin t → k // Sym.ofFn h = Sym.ofFn f} : ℂ)⁻¹) := by
            rw [← mul_assoc, inv_mul_cancel₀ hperm_ne, one_mul]
      _ = (Fintype.card (Equiv.Perm (Fin t)) : ℂ)⁻¹ *
            (Fintype.card {σ : Equiv.Perm (Fin t) // f ∘ σ = g} : ℂ) := by
            rw [hmul, mul_comm (Fintype.card {h // _} : ℂ), mul_assoc,
              mul_inv_cancel₀ hfib_ne, mul_one]
  · rw [ite_eq_right hfg]
    have hzero : ∀ σ : Equiv.Perm (Fin t), f ∘ σ ≠ g := fun σ hσ ↦
      hfg ((Sym.ofFn_comp_perm σ f).symm.trans (congrArg Sym.ofFn hσ))
    simp [hzero]

/-- The symmetric subspace projector `symmProj k t` commutes with `X.kroneckerPower (Fin t)`. -/
theorem commute_symmProj_kroneckerPower {k : Type*} [Fintype k] [DecidableEq k]
    (t : ℕ) (X : Matrix k k ℂ) : Commute (symmProj k t) (X.kroneckerPower (Fin t)) := by
  rw [commute_iff_eq]; ext f g; rw [Matrix.mul_apply, Matrix.mul_apply]
  simp_rw [symmProj_eq_perm_avg, mul_assoc, ← Finset.mul_sum,
    mul_left_comm (X.kroneckerPower (Fin t) f _), ← Finset.mul_sum]
  congr 1
  calc ∑ h : Fin t → k,
          (∑ σ : Equiv.Perm (Fin t), if f ∘ σ = h then (1 : ℂ) else 0) *
            X.kroneckerPower (Fin t) h g
      = ∑ σ : Equiv.Perm (Fin t), ∑ h : Fin t → k,
          (if f ∘ σ = h then (1 : ℂ) else 0) * X.kroneckerPower (Fin t) h g := by
        simp_rw [Finset.sum_mul]; exact Finset.sum_comm
    _ = ∑ σ : Equiv.Perm (Fin t), X.kroneckerPower (Fin t) (f ∘ σ) g :=
        Finset.sum_congr rfl fun σ _ ↦ by simp
    _ = ∑ σ : Equiv.Perm (Fin t), X.kroneckerPower (Fin t) f (g ∘ ⇑σ⁻¹) :=
        Finset.sum_congr rfl fun σ _ ↦ by
          simp only [kroneckerPower_apply]
          calc ∏ r : Fin t, X (f (σ r)) (g r)
              = ∏ r : Fin t, X (f (σ r)) (g (σ⁻¹ (σ r))) :=
                  Finset.prod_congr rfl fun r _ ↦ by simp
            _ = ∏ r : Fin t, X (f r) (g (σ⁻¹ r)) :=
                  Equiv.prod_comp σ fun r ↦ X (f r) (g (σ⁻¹ r))
    _ = ∑ σ : Equiv.Perm (Fin t), ∑ h : Fin t → k,
          X.kroneckerPower (Fin t) f h * (if h ∘ σ = g then (1 : ℂ) else 0) :=
        Finset.sum_congr rfl fun σ _ ↦ (Finset.sum_eq_single (g ∘ ⇑σ⁻¹)
          (fun h _ hh ↦ by
            rw [ite_eq_right (fun hσ ↦ absurd
              (by ext r; have := congrFun hσ (σ⁻¹ r); simpa using this) hh), mul_zero])
          (fun hmem ↦ absurd (Finset.mem_univ _) hmem)).trans
          (by rw [ite_eq_left (by ext r; simp), mul_one]) |>.symm
    _ = ∑ h : Fin t → k,
          X.kroneckerPower (Fin t) f h *
            ∑ σ : Equiv.Perm (Fin t), if h ∘ σ = g then (1 : ℂ) else 0 := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

/-- The `t`-th symmetric tensor power matrix $\vee^t X$, defined by compressing
`X.kroneckerPower (Fin t)` onto the symmetric subspace via `symmBasisMatrix k t`. -/
def symmPowerMatrix {k : Type*} [Fintype k] [DecidableEq k] (t : ℕ) (X : Matrix k k ℂ) :
    Matrix (Sym k t) (Sym k t) ℂ :=
  symmBasisMatrix k t * X.kroneckerPower (Fin t) * (symmBasisMatrix k t)ᴴ

/-- Definitional expansion of `symmPowerMatrix`. -/
theorem symmPowerMatrix_def {k : Type*} [Fintype k] [DecidableEq k] (t : ℕ) (X : Matrix k k ℂ) :
    symmPowerMatrix t X =
      symmBasisMatrix k t * X.kroneckerPower (Fin t) * (symmBasisMatrix k t)ᴴ := by rfl

/-- The symmetric tensor power of the identity matrix is the identity matrix. -/
@[simp] theorem symmPowerMatrix_one {k : Type*} [Fintype k] [DecidableEq k] (t : ℕ) :
    symmPowerMatrix t (1 : Matrix k k ℂ) = 1 := by
  rw [symmPowerMatrix_def, kroneckerPower_one, Matrix.mul_one,
    symmBasisMatrix_mul_conjTranspose_eq_one]

/-- Symmetric tensor power commutes with conjugate transpose. -/
@[simp] theorem symmPowerMatrix_conjTranspose {k : Type*} [Fintype k] [DecidableEq k]
    (t : ℕ) (X : Matrix k k ℂ) : (symmPowerMatrix t X)ᴴ = symmPowerMatrix t Xᴴ := by
  rw [symmPowerMatrix_def, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_kroneckerPower, ← Matrix.mul_assoc, symmPowerMatrix_def]

/-- Symmetric tensor power is multiplicative: $\vee^t (X Y) = (\vee^t X) (\vee^t Y)$. -/
theorem symmPowerMatrix_mul {k : Type*} [Fintype k] [DecidableEq k] (t : ℕ)
    (X Y : Matrix k k ℂ) :
    symmPowerMatrix t (X * Y) = symmPowerMatrix t X * symmPowerMatrix t Y := by
  calc symmPowerMatrix t (X * Y)
      = (symmBasisMatrix k t * (symmBasisMatrix k t)ᴴ) *
          (symmBasisMatrix k t * X.kroneckerPower (Fin t) * Y.kroneckerPower (Fin t) *
            (symmBasisMatrix k t)ᴴ) := by
          rw [symmBasisMatrix_mul_conjTranspose_eq_one, Matrix.one_mul, symmPowerMatrix_def,
            kroneckerPower_mul]; simp only [Matrix.mul_assoc]
    _ = symmBasisMatrix k t *
          (X.kroneckerPower (Fin t) * symmProj k t * Y.kroneckerPower (Fin t)) *
          (symmBasisMatrix k t)ᴴ := by
          rw [← (commute_symmProj_kroneckerPower t X).eq]
          simp only [symmProj_def, Matrix.mul_assoc]
    _ = symmPowerMatrix t X * symmPowerMatrix t Y := by
          simp only [symmPowerMatrix_def, symmProj_def, Matrix.mul_assoc]

private lemma trace_symmPowerMatrix_eq_trace_symmProj_mul_kroneckerPower {k : Type*}
    [Fintype k] [DecidableEq k] (t : ℕ) (X : Matrix k k ℂ) :
    (symmPowerMatrix t X).trace = (symmProj k t * X.kroneckerPower (Fin t)).trace := by
  rw [symmPowerMatrix_def, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, ← symmProj_def,
    trace_mul_comm]

private lemma trace_symmPowerMatrix_submatrix {m k : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] (e : m ≃ k) (X : Matrix k k ℂ) (t : ℕ) :
    (symmPowerMatrix t (X.submatrix e e)).trace = (symmPowerMatrix t X).trace := by
  rw [trace_symmPowerMatrix_eq_trace_symmProj_mul_kroneckerPower,
    trace_symmPowerMatrix_eq_trace_symmProj_mul_kroneckerPower]
  simp only [trace, diag_apply, Matrix.mul_apply]
  let ePi : (Fin t → m) ≃ (Fin t → k) := Equiv.piCongrRight fun _ ↦ e
  have hof (a b : Fin t → m) :
      Sym.ofFn a = Sym.ofFn b ↔ Sym.ofFn (ePi a) = Sym.ofFn (ePi b) := by
    rw [← (Sym.map_injective e.injective t).eq_iff, Sym.map_ofFn, Sym.map_ofFn]; rfl
  refine Fintype.sum_equiv ePi _ _ fun f ↦ Fintype.sum_equiv ePi _ _ fun g ↦ ?_
  rw [symmProj_apply, symmProj_apply,
    Fintype.card_congr (ePi.subtypeEquiv (q := fun h' ↦ Sym.ofFn h' = Sym.ofFn (ePi f))
      fun h ↦ hof h f),
    show (X.submatrix e e).kroneckerPower (Fin t) g f =
      X.kroneckerPower (Fin t) (ePi g) (ePi f) from by simp [kroneckerPower_apply, ePi]]
  by_cases hfg : Sym.ofFn f = Sym.ofFn g
  · rw [ite_eq_left hfg, ite_eq_left (hof f g |>.mp hfg)]
  · rw [ite_eq_right hfg, ite_eq_right (mt (hof f g).mpr hfg)]

private lemma trace_symmPowerMatrix_of_isUpperTriangular {m t : ℕ}
    {R : Matrix (Fin m) (Fin m) ℂ} (hR : R.IsUpperTriangular) :
    (symmPowerMatrix t R).trace = ∑ s : Sym (Fin m) t, (s.1.map fun i ↦ R i i).prod := by
  rw [trace_symmPowerMatrix_eq_trace_symmProj_mul_kroneckerPower, trace]
  simp only [diag_apply, Matrix.mul_apply]
  have hcollapse : ∀ f : Fin t → Fin m,
      (∑ g : Fin t → Fin m, symmProj (Fin m) t f g * R.kroneckerPower (Fin t) g f) =
        (Fintype.card {h : Fin t → Fin m // Sym.ofFn h = Sym.ofFn f} : ℂ)⁻¹ *
          ((Sym.ofFn f).1.map fun i ↦ R i i).prod := by
    intro f; rw [Finset.sum_eq_single f]
    · have hprod : R.kroneckerPower (Fin t) f f =
          ((Sym.ofFn f).1.map fun i ↦ R i i).prod := by
        rw [kroneckerPower_apply, Sym.val_eq_coe, Sym.coe_ofFn, Multiset.map_coe,
          Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]; rfl
      rw [symmProj_apply, ite_eq_left rfl, hprod]
    · intro g _ hgf; rw [symmProj_apply]
      by_cases hfg : Sym.ofFn f = Sym.ofFn g
      · rw [ite_eq_left hfg]
        by_cases hnz : R.kroneckerPower (Fin t) g f = 0
        · rw [hnz, mul_zero]
        · exfalso; rw [kroneckerPower_apply] at hnz
          have hle : ∀ r : Fin t, (g r : ℕ) ≤ (f r : ℕ) := fun r ↦ by
            by_contra hlt; push Not at hlt
            exact hnz (Finset.prod_eq_zero (Finset.mem_univ r) (hR hlt))
          obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.mp hfg
          have hsum_eq : ∑ r : Fin t, (g r : ℕ) = ∑ r : Fin t, (f r : ℕ) :=
            (Finset.sum_congr rfl fun r _ ↦ by rw [← hσ]; rfl).trans
              (Equiv.sum_comp σ fun r ↦ (f r : ℕ))
          exact hgf (funext fun r ↦ Fin.ext <| by
            by_contra hne
            exact (Finset.sum_lt_sum (fun i _ ↦ hle i)
              ⟨r, Finset.mem_univ r, lt_of_le_of_ne (hle r) hne⟩).ne hsum_eq)
      · rw [ite_eq_right hfg, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ f) hmem
  simp_rw [hcollapse]
  have hfib_sum :
      (∑ f : Fin t → Fin m,
          (Fintype.card {h : Fin t → Fin m // Sym.ofFn h = Sym.ofFn f} : ℂ)⁻¹ *
            ((Sym.ofFn f).1.map fun i ↦ R i i).prod) =
        ∑ p : Σ s : Sym (Fin m) t, {f : Fin t → Fin m // Sym.ofFn f = s},
          (Fintype.card {h : Fin t → Fin m // Sym.ofFn h = p.1} : ℂ)⁻¹ *
            (p.1.1.map fun i ↦ R i i).prod :=
    (Fintype.sum_equiv (Equiv.sigmaFiberEquiv Sym.ofFn) _ _ fun ⟨s, ⟨f, hf⟩⟩ ↦ by
      rw [show (Equiv.sigmaFiberEquiv Sym.ofFn ⟨s, ⟨f, hf⟩⟩) = f from rfl, hf]).symm
  rw [hfib_sum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hcard_ne : (Fintype.card {h : Fin t → Fin m // Sym.ofFn h = s} : ℂ) ≠ 0 := by
    exact_mod_cast (fiber_card_pos s).ne'
  dsimp only
  have hconst := Finset.sum_const
    (s := (Finset.univ : Finset {f : Fin t → Fin m // Sym.ofFn f = s}))
    ((Fintype.card {h : Fin t → Fin m // Sym.ofFn h = s} : ℂ)⁻¹ * (s.1.map fun i ↦ R i i).prod)
  rw [hconst, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hcard_ne, one_mul]

/-- The trace of the `t`-th symmetric tensor power matrix $\vee^t X$ equals
`eigenCompleteSymm X t`. -/
theorem trace_symmPowerMatrix_eq_eigenCompleteSymm {k : Type*} [Fintype k] [DecidableEq k]
    (t : ℕ) (X : Matrix k k ℂ) : (symmPowerMatrix t X).trace = eigenCompleteSymm X t := by
  let e : Fin (Fintype.card k) ≃ k := (Fintype.equivFin k).symm
  let X' : Matrix (Fin (Fintype.card k)) (Fin (Fintype.card k)) ℂ := X.submatrix e e
  rw [← trace_symmPowerMatrix_submatrix e X t, ← eigenCompleteSymm_reindex e X t]
  obtain ⟨U, hU, htri⟩ := exists_mem_unitaryGroup_isUpperTriangular X'
  have hsymm_U : symmPowerMatrix t U * (symmPowerMatrix t U)ᴴ = 1 := by
    rw [symmPowerMatrix_conjTranspose, ← symmPowerMatrix_mul,
      show U * Uᴴ = 1 from by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU,
      symmPowerMatrix_one]
  have hR_trace : (symmPowerMatrix t (star U * X' * U)).trace = (symmPowerMatrix t X').trace := by
    rw [star_eq_conjTranspose, symmPowerMatrix_mul, symmPowerMatrix_mul,
      ← symmPowerMatrix_conjTranspose, Matrix.mul_assoc, trace_mul_comm,
      Matrix.mul_assoc (symmPowerMatrix t X'), hsymm_U, Matrix.mul_one]
  rw [← hR_trace, trace_symmPowerMatrix_of_isUpperTriangular htri]
  have hroots := roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU htri
  rw [eigenCompleteSymm_def, hroots, PaperLib.Multiset.hsymm_map_univ_eq_sum_sym]

private def sidePred (b : Bool) {α : Type*} (x : α ⊕ α) : Bool := cond b x.isLeft x.isRight
private def sideEmb (b : Bool) {α : Type*} (a : α) : α ⊕ α := cond b (Sum.inl a) (Sum.inr a)

private lemma sum_side_eq {k : Type*} [Fintype k] (t : ℕ) (b : Bool)
    (F : (Fin t → k) → (Fin t → k ⊕ k) → ℂ) :
    ∑ w : Fin t → k ⊕ k,
        (if ∀ r, sidePred b (w r) = true then F (fun r ↦ Sum.elim id id (w r)) w else 0) =
      ∑ f : Fin t → k, F f (fun r ↦ sideEmb b (f r)) := by
  have h_emb : ∀ a : k, sidePred b (sideEmb b a) = true := fun a ↦ by cases b <;> rfl
  have h_rec : ∀ x : k ⊕ k, sidePred b x = true → sideEmb b (Sum.elim id id x) = x := by
    intro x hx; cases b <;> cases x <;> simp_all [sidePred, sideEmb]
  have h_untag : ∀ a : k, Sum.elim id id (sideEmb b a) = a := fun a ↦ by cases b <;> rfl
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_bij' (fun w _ r ↦ Sum.elim id id (w r)) (fun f _ r ↦ sideEmb b (f r))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ h_emb _⟩)
    (fun w hw ↦ funext fun r ↦ h_rec (w r) ((Finset.mem_filter.mp hw).2 r))
    (fun _ _ ↦ funext fun r ↦ h_untag _)
    (fun w hw ↦ by
      have hw_eq : (fun r ↦ sideEmb b (Sum.elim id id (w r))) = w :=
        funext fun r ↦ h_rec (w r) ((Finset.mem_filter.mp hw).2 r)
      nth_rw 2 [← hw_eq])

private def symmBlockProj (k : Type*) [Fintype k] [DecidableEq k] (t : ℕ) :
    Matrix (Sym k t ⊕ Sym k t) (Fin t → k ⊕ k) ℂ :=
  Matrix.of fun u w ↦ match u with
    | Sum.inl s => if ∀ r, (w r).isLeft then symmBasisMatrix k t s (fun r ↦ Sum.elim id id (w r))
        else 0
    | Sum.inr s => if ∀ r, (w r).isRight then symmBasisMatrix k t s (fun r ↦ Sum.elim id id (w r))
        else 0

private lemma symmBlockProj_side_apply {k : Type*} [Fintype k] [DecidableEq k] (t : ℕ)
    (b : Bool) (s : Sym k t) (w : Fin t → k ⊕ k) :
    symmBlockProj k t (sideEmb b s) w =
      if ∀ r, sidePred b (w r) = true then symmBasisMatrix k t s (fun r ↦ Sum.elim id id (w r))
      else 0 := by cases b <;> rfl

private lemma symmBlockProj_mul_side {k : Type*} [Fintype k] [DecidableEq k] (t : ℕ)
    (M : Matrix (Fin t → k ⊕ k) (Fin t → k ⊕ k) ℂ) (b : Bool) (s : Sym k t)
    (w₂ : Fin t → k ⊕ k) :
    (symmBlockProj k t * M) (sideEmb b s) w₂ =
      ∑ f : Fin t → k, symmBasisMatrix k t s f * M (fun r ↦ sideEmb b (f r)) w₂ := by
  rw [Matrix.mul_apply]
  have hterm : ∀ w₁, symmBlockProj k t (sideEmb b s) w₁ * M w₁ w₂ =
      if ∀ r, sidePred b (w₁ r) = true then
        symmBasisMatrix k t s (fun r ↦ Sum.elim id id (w₁ r)) * M w₁ w₂ else 0 := fun w₁ ↦ by
    rw [symmBlockProj_side_apply]; split_ifs <;> simp
  simp_rw [hterm]
  exact sum_side_eq (k := k) t b (fun f w₁ ↦ symmBasisMatrix k t s f * M w₁ w₂)

private lemma mul_symmBlockProj_conjTranspose_side {k : Type*} [Fintype k] [DecidableEq k]
    (t : ℕ) (N : Matrix (Sym k t ⊕ Sym k t) (Fin t → k ⊕ k) ℂ) (u : Sym k t ⊕ Sym k t)
    (b : Bool) (s : Sym k t) :
    (N * (symmBlockProj k t)ᴴ) u (sideEmb b s) =
      ∑ g : Fin t → k, N u (fun r ↦ sideEmb b (g r)) * (symmBasisMatrix k t)ᴴ g s := by
  rw [Matrix.mul_apply]
  have hterm : ∀ w, N u w * (symmBlockProj k t)ᴴ w (sideEmb b s) =
      if ∀ r, sidePred b (w r) = true then
        N u w * star (symmBasisMatrix k t s (fun r ↦ Sum.elim id id (w r))) else 0 := fun w ↦ by
    rw [conjTranspose_apply, symmBlockProj_side_apply]; split_ifs <;> simp
  simp_rw [hterm]
  exact sum_side_eq (k := k) t b (fun g w ↦ N u w * (symmBasisMatrix k t)ᴴ g s)

private lemma symmBlockProj_mul_conj_side {k : Type*} [Fintype k] [DecidableEq k] (t : ℕ)
    (M : Matrix (Fin t → k ⊕ k) (Fin t → k ⊕ k) ℂ) (b₁ b₂ : Bool) (s₁ s₂ : Sym k t) :
    (symmBlockProj k t * M * (symmBlockProj k t)ᴴ) (sideEmb b₁ s₁) (sideEmb b₂ s₂) =
      (symmBasisMatrix k t *
        (Matrix.of fun (f g : Fin t → k) ↦
          M (fun r ↦ sideEmb b₁ (f r)) (fun r ↦ sideEmb b₂ (g r))) *
        (symmBasisMatrix k t)ᴴ) s₁ s₂ := by
  rw [mul_symmBlockProj_conjTranspose_side t _ _ b₂ s₂, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [symmBlockProj_mul_side t M b₁ s₁, Matrix.mul_apply]; simp [Matrix.of_apply]

/-- For `1 ≤ t`, an explicit isometric block projection `P : Matrix (Sym k t ⊕ Sym k t)
(Fin t → k ⊕ k) ℂ` compresses `(fromBlocks A B Bᴴ C).kroneckerPower (Fin t)` to
`fromBlocks (symmPowerMatrix t A) (symmPowerMatrix t B) (symmPowerMatrix t B)ᴴ
(symmPowerMatrix t C)`. -/
theorem fromBlocks_symmPowerMatrix_eq_conj {k : Type*} [Fintype k] [DecidableEq k]
    (A B C : Matrix k k ℂ) {t : ℕ} (ht : 1 ≤ t) :
    ∃ P : Matrix (Sym k t ⊕ Sym k t) (Fin t → k ⊕ k) ℂ, P * Pᴴ = 1 ∧
      P * (fromBlocks A B Bᴴ C).kroneckerPower (Fin t) * Pᴴ =
        fromBlocks (symmPowerMatrix t A) (symmPowerMatrix t B)
          (symmPowerMatrix t B)ᴴ (symmPowerMatrix t C) := by
  have hone_diag : ∀ b : Bool, (Matrix.of fun f g : Fin t → k ↦
      (1 : Matrix (Fin t → k ⊕ k) (Fin t → k ⊕ k) ℂ)
        (fun r ↦ sideEmb b (f r)) (fun r ↦ sideEmb b (g r))) = 1 := fun b ↦ by
    ext f g
    have hinj : Function.Injective (fun (f : Fin t → k) r ↦ sideEmb b (f r)) := fun f₁ f₂ h ↦
      funext fun r ↦ by cases b <;> simpa [sideEmb] using congrFun h r
    simp [Matrix.one_apply, hinj.eq_iff]
  have hone_off : ∀ {b₁ b₂ : Bool}, b₁ ≠ b₂ → (Matrix.of fun f g : Fin t → k ↦
      (1 : Matrix (Fin t → k ⊕ k) (Fin t → k ⊕ k) ℂ)
        (fun r ↦ sideEmb b₁ (f r)) (fun r ↦ sideEmb b₂ (g r))) = 0 := fun {b₁ b₂} hne ↦ by
    ext f g
    have hneq : (fun r ↦ sideEmb b₁ (f r)) ≠ (fun r ↦ sideEmb b₂ (g r)) := fun h ↦ by
      have h0 := congrFun h ⟨0, ht⟩; cases b₁ <;> cases b₂ <;> simp [sideEmb] at hne h0
    simp [Matrix.one_apply, hneq]
  have h1 := symmBlockProj_mul_conj_side (k := k) t 1
  have hM := symmBlockProj_mul_conj_side (k := k) t ((fromBlocks A B Bᴴ C).kroneckerPower (Fin t))
  have hblk (b₁ b₂ : Bool) (s₁ s₂ : Sym k t) {K : Matrix (Fin t → k) (Fin t → k) ℂ}
      (hK : (Matrix.of fun (f g : Fin t → k) ↦
        (fromBlocks A B Bᴴ C).kroneckerPower (Fin t)
          (fun r ↦ sideEmb b₁ (f r)) (fun r ↦ sideEmb b₂ (g r))) = K) :
      (symmBlockProj k t * (fromBlocks A B Bᴴ C).kroneckerPower (Fin t) * (symmBlockProj k t)ᴴ)
          (sideEmb b₁ s₁) (sideEmb b₂ s₂) =
        (symmBasisMatrix k t * K * (symmBasisMatrix k t)ᴴ) s₁ s₂ := by
    rw [hM b₁ b₂ s₁ s₂, hK]
  refine ⟨symmBlockProj k t, ?_, ?_⟩
  · nth_rw 1 [← Matrix.mul_one (symmBlockProj k t)]
    ext (s₁ | s₁) (s₂ | s₂)
    · exact (h1 true true s₁ s₂).trans (by
        rw [hone_diag, Matrix.mul_one, symmBasisMatrix_mul_conjTranspose_eq_one]
        simp [Matrix.one_apply])
    · exact (h1 true false s₁ s₂).trans (by
        rw [hone_off (by decide), Matrix.mul_zero, Matrix.zero_mul]; simp)
    · exact (h1 false true s₁ s₂).trans (by
        rw [hone_off (by decide), Matrix.mul_zero, Matrix.zero_mul]; simp)
    · exact (h1 false false s₁ s₂).trans (by
        rw [hone_diag, Matrix.mul_one, symmBasisMatrix_mul_conjTranspose_eq_one]
        simp [Matrix.one_apply])
  · ext (s₁ | s₁) (s₂ | s₂)
    · rw [fromBlocks_apply₁₁, symmPowerMatrix_def]
      exact hblk true true s₁ s₂ (by ext f g; simp [kroneckerPower_apply, sideEmb])
    · rw [fromBlocks_apply₁₂, symmPowerMatrix_def]
      exact hblk true false s₁ s₂ (by ext f g; simp [kroneckerPower_apply, sideEmb])
    · rw [fromBlocks_apply₂₁, symmPowerMatrix_conjTranspose, symmPowerMatrix_def]
      exact hblk false true s₁ s₂ (by ext f g; simp [kroneckerPower_apply, sideEmb])
    · rw [fromBlocks_apply₂₂, symmPowerMatrix_def]
      exact hblk false false s₁ s₂ (by ext f g; simp [kroneckerPower_apply, sideEmb])

/-- For `1 ≤ t`, the $2 \times 2$ block matrix of `t`-th symmetric tensor powers of blocks of a
positive semidefinite block matrix is positive semidefinite. -/
theorem posSemidef_fromBlocks_symmPowerMatrix {k : Type*} [Fintype k] [DecidableEq k]
    {A B C : Matrix k k ℂ} (h : (fromBlocks A B Bᴴ C).PosSemidef) {t : ℕ} (ht : 1 ≤ t) :
    (fromBlocks (symmPowerMatrix t A) (symmPowerMatrix t B)
      (symmPowerMatrix t B)ᴴ (symmPowerMatrix t C)).PosSemidef := by
  obtain ⟨P, _, hP⟩ := fromBlocks_symmPowerMatrix_eq_conj A B C ht
  exact hP ▸ (posSemidef_kroneckerPower h (Fin t)).mul_mul_conjTranspose_same P

/-! ### Complete Symmetric Eigenvalue Block Trace Inequalities -/

private lemma fromBlocks_posSemidef_blocks {k : Type*} {A B C : Matrix k k ℂ}
    (h : (fromBlocks A B Bᴴ C).PosSemidef) : A.PosSemidef ∧ C.PosSemidef :=
  ⟨(by ext i j; rfl : (fromBlocks A B Bᴴ C).submatrix Sum.inl Sum.inl = A) ▸ h.submatrix Sum.inl,
   (by ext i j; rfl : (fromBlocks A B Bᴴ C).submatrix Sum.inr Sum.inr = C) ▸ h.submatrix Sum.inr⟩

/-- **Complete symmetric block trace norm-difference inequality** (`ComplexOrder` form),
valid for all `1 ≤ t` (and hence in particular for `1 ≤ t ∧ t ≤ Fintype.card k`). -/
theorem posSemidef_fromBlocks_norm_eigenCompleteSymm_mul_sub_le {k : Type*} [Fintype k]
    [DecidableEq k] {A B C : Matrix k k ℂ} (h : (fromBlocks A B Bᴴ C).PosSemidef)
    {t : ℕ} (ht : 1 ≤ t) :
    ((‖eigenCompleteSymm (A * C) t - eigenCompleteSymm (Bᴴ * B) t‖ : ℝ) : ℂ) ≤
      eigenCompleteSymm A t * eigenCompleteSymm C t -
        eigenCompleteSymm Bᴴ t * eigenCompleteSymm B t := by
  have hblk := posSemidef_fromBlocks_norm_trace_mul_sub_le
    (posSemidef_fromBlocks_symmPowerMatrix h ht)
  simpa [symmPowerMatrix_conjTranspose, ← symmPowerMatrix_mul,
    trace_symmPowerMatrix_eq_eigenCompleteSymm] using hblk

/-- **Complete symmetric block trace norm-difference inequality** (real part form),
valid for all `1 ≤ t` (and hence in particular for `1 ≤ t ∧ t ≤ Fintype.card k`). -/
theorem posSemidef_fromBlocks_norm_eigenCompleteSymm_mul_sub_le_re {k : Type*} [Fintype k]
    [DecidableEq k] {A B C : Matrix k k ℂ} (h : (fromBlocks A B Bᴴ C).PosSemidef)
    {t : ℕ} (ht : 1 ≤ t) :
    ‖eigenCompleteSymm (A * C) t - eigenCompleteSymm (Bᴴ * B) t‖ ≤
      (eigenCompleteSymm A t).re * (eigenCompleteSymm C t).re -
        (eigenCompleteSymm Bᴴ t * eigenCompleteSymm B t).re := by
  obtain ⟨hA, hC⟩ := fromBlocks_posSemidef_blocks h
  have hre := Complex.re_le_re (posSemidef_fromBlocks_norm_eigenCompleteSymm_mul_sub_le h ht)
  rwa [Complex.ofReal_re, Complex.sub_re,
    mul_re_of_im_zero (im_eigenCompleteSymm_eq_zero_of_posSemidef hA t)
      (im_eigenCompleteSymm_eq_zero_of_posSemidef hC t)] at hre

/-- **Complete symmetric block trace sum inequality** (`ComplexOrder` form),
valid for all `1 ≤ t` (and hence in particular for `1 ≤ t ∧ t ≤ Fintype.card k`). -/
theorem posSemidef_fromBlocks_eigenCompleteSymm_mul_add_le {k : Type*} [Fintype k]
    [DecidableEq k] {A B C : Matrix k k ℂ} (h : (fromBlocks A B Bᴴ C).PosSemidef)
    {t : ℕ} (ht : 1 ≤ t) :
    eigenCompleteSymm (A * C) t + eigenCompleteSymm (Bᴴ * B) t ≤
      eigenCompleteSymm A t * eigenCompleteSymm C t +
        eigenCompleteSymm Bᴴ t * eigenCompleteSymm B t := by
  have hblk := posSemidef_fromBlocks_trace_mul_add_le (posSemidef_fromBlocks_symmPowerMatrix h ht)
  simpa [symmPowerMatrix_conjTranspose, ← symmPowerMatrix_mul,
    trace_symmPowerMatrix_eq_eigenCompleteSymm] using hblk

/-- **Complete symmetric block trace sum inequality** (real part form),
valid for all `1 ≤ t` (and hence in particular for `1 ≤ t ∧ t ≤ Fintype.card k`). -/
theorem posSemidef_fromBlocks_eigenCompleteSymm_mul_add_le_re {k : Type*} [Fintype k]
    [DecidableEq k] {A B C : Matrix k k ℂ} (h : (fromBlocks A B Bᴴ C).PosSemidef)
    {t : ℕ} (ht : 1 ≤ t) :
    (eigenCompleteSymm (A * C) t).re + (eigenCompleteSymm (Bᴴ * B) t).re ≤
      (eigenCompleteSymm A t).re * (eigenCompleteSymm C t).re +
        (eigenCompleteSymm Bᴴ t * eigenCompleteSymm B t).re := by
  obtain ⟨hA, hC⟩ := fromBlocks_posSemidef_blocks h
  have hre := Complex.re_le_re (posSemidef_fromBlocks_eigenCompleteSymm_mul_add_le h ht)
  rwa [Complex.add_re, Complex.add_re,
    mul_re_of_im_zero (im_eigenCompleteSymm_eq_zero_of_posSemidef hA t)
      (im_eigenCompleteSymm_eq_zero_of_posSemidef hC t)] at hre

/-! ### Concrete `Fin 2` Non-Hermitian Witness -/

private def witnessBFinTwo : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then Complex.I else 1) else (if j = 0 then 0 else 1)

private lemma witness_posSemidef_fin_two :
    (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) witnessBFinTwo witnessBFinTwoᴴ
        (witnessBFinTwoᴴ * witnessBFinTwo + 1)).PosSemidef ∧
      witnessBFinTwo ≠ witnessBFinTwoᴴ := by
  refine ⟨?_, fun h ↦ ?_⟩
  · have hfac : fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) witnessBFinTwo
        witnessBFinTwoᴴ (witnessBFinTwoᴴ * witnessBFinTwo + 1) =
        (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) witnessBFinTwo 0 1)ᴴ *
          fromBlocks 1 witnessBFinTwo 0 1 := by
      rw [fromBlocks_conjTranspose, conjTranspose_one, conjTranspose_zero, fromBlocks_multiply]
      simp
    exact hfac ▸ posSemidef_conjTranspose_mul_self _
  · have h00 := congrFun (congrFun h 0) 0
    simp [witnessBFinTwo, Complex.ext_iff] at h00; norm_num at h00

/-- For any $2 \times 2$ complex matrix `X`, `eigenCompleteSymm X 2 = X.trace ^ 2 - X.det`. -/
theorem eigenCompleteSymm_two_fin_two (X : Matrix (Fin 2) (Fin 2) ℂ) :
    eigenCompleteSymm X 2 = X.trace ^ 2 - X.det := by
  have hconv := PaperLib.Multiset.sum_range_neg_one_pow_mul_esymm_mul_hsymm X.charpoly.roots
    (k := 2) (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hconv
  have he1 : X.charpoly.roots.esymm 1 = X.trace := by
    simpa [eigenEsymm_def] using eigenEsymm_one_eq_trace X
  have he2 : X.charpoly.roots.esymm 2 = X.det := by
    simpa [eigenEsymm_def] using eigenEsymm_card_eq_det X
  have hh1 : PaperLib.Multiset.hsymm X.charpoly.roots 1 = X.trace := by
    simpa [eigenCompleteSymm_def] using eigenCompleteSymm_one_eq_trace X
  rw [Multiset.esymm_zero, he1, he2, PaperLib.Multiset.hsymm_zero_degree, hh1,
    ← eigenCompleteSymm_def] at hconv
  linear_combination hconv

/-- Concrete `Fin 2` witness with `B ≠ Bᴴ` and non-real `eigenCompleteSymm B 2` strictly
verifying both complete-symmetric block trace inequalities at `t = 2` (and at `t = 1, 3`). -/
theorem exists_blockTrace_eigenCompleteSymm_witness_fin_two :
    ∃ A B C : Matrix (Fin 2) (Fin 2) ℂ,
      (fromBlocks A B Bᴴ C).PosSemidef ∧ B ≠ Bᴴ ∧ (eigenCompleteSymm B 2).im ≠ 0 ∧
        (∀ t ∈ ({1, 2, 3} : Finset ℕ),
          ((‖eigenCompleteSymm (A * C) t - eigenCompleteSymm (Bᴴ * B) t‖ : ℝ) : ℂ) ≤
            eigenCompleteSymm A t * eigenCompleteSymm C t -
              eigenCompleteSymm Bᴴ t * eigenCompleteSymm B t ∧
          eigenCompleteSymm (A * C) t + eigenCompleteSymm (Bᴴ * B) t ≤
            eigenCompleteSymm A t * eigenCompleteSymm C t +
              eigenCompleteSymm Bᴴ t * eigenCompleteSymm B t) ∧
        ‖eigenCompleteSymm (A * C) 2 - eigenCompleteSymm (Bᴴ * B) 2‖ <
          (eigenCompleteSymm A 2).re * (eigenCompleteSymm C 2).re -
            (eigenCompleteSymm Bᴴ 2 * eigenCompleteSymm B 2).re ∧
        (eigenCompleteSymm (A * C) 2).re + (eigenCompleteSymm (Bᴴ * B) 2).re <
          (eigenCompleteSymm A 2).re * (eigenCompleteSymm C 2).re +
            (eigenCompleteSymm Bᴴ 2 * eigenCompleteSymm B 2).re := by
  obtain ⟨hM, hBne⟩ := witness_posSemidef_fin_two
  let A : Matrix (Fin 2) (Fin 2) ℂ := 1
  let B : Matrix (Fin 2) (Fin 2) ℂ := witnessBFinTwo
  let C : Matrix (Fin 2) (Fin 2) ℂ := Bᴴ * B + 1
  have hsA : eigenCompleteSymm A 2 = 3 := by
    rw [eigenCompleteSymm_two_fin_two]; simp [A, trace]; norm_num
  have hsB : eigenCompleteSymm B 2 = Complex.I := by
    rw [eigenCompleteSymm_two_fin_two]
    simp [B, witnessBFinTwo, trace, det_fin_two, Fin.sum_univ_two]; ring_nf; norm_num
  have hsBs : eigenCompleteSymm Bᴴ 2 = -Complex.I := by
    rw [eigenCompleteSymm_conjTranspose, hsB, RCLike.star_def, Complex.conj_I]
  have hsBB : eigenCompleteSymm (Bᴴ * B) 2 = 8 := by
    rw [eigenCompleteSymm_two_fin_two]
    simp [B, witnessBFinTwo, trace, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hsC : eigenCompleteSymm C 2 = 20 := by
    rw [eigenCompleteSymm_two_fin_two]
    simp [C, B, witnessBFinTwo, trace, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  refine ⟨A, B, C, hM, hBne, by rw [hsB]; simp, fun t ht ↦ ?_,
    by rw [Matrix.one_mul, hsC, hsBB, hsA, hsBs, hsB]; norm_num [Complex.I_sq],
    by rw [Matrix.one_mul, hsC, hsBB, hsA, hsBs, hsB]; norm_num [Complex.I_sq]⟩
  rcases (by simpa using ht : t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl <;>
    exact ⟨posSemidef_fromBlocks_norm_eigenCompleteSymm_mul_sub_le hM (by decide),
      posSemidef_fromBlocks_eigenCompleteSymm_mul_add_le hM (by decide)⟩

end Papers.arxiv_2003_04520
