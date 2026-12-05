module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Scarabel, Odo Diekmann, Rossana
   Vermiglio, "Numerical bifurcation analysis of renewal equations via pseudospectral
   approximation", arXiv:2012.05364, https://arxiv.org/abs/2012.05364. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevKinds
public import PaperLib.NumericalAnalysis.Approximation.BarycentricLagrange
public import PaperLib.NumericalAnalysis.Approximation.ChebyshevL2
public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
public import Papers.arxiv_2012_05364.Defs

import PaperLib.NumericalAnalysis.Approximation.ChebyshevRates.ZeroLebesgue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Appendix B: Chebyshev Zeros, Augmented Nodes, Fejér Weights, and Discrepancy Witnesses

Formalizes Appendix B of `arXiv:2012.05364` (lines 1497–1585) and the
interpolation remainder bound in eq. (4.25) (line 1082): Chebyshev zero nodes and sine
symmetry, nodal polynomial `monicChebyshevT ℝ M`, `K = 2^(M - 1)`, true 0-based barycentric weights
`w_j`, differentiation matrix `d_{kj}`, augmented mesh `{1} ∪ Θ_M` (`ℓ^+_j`, `w^+_j`, `d^+_{kj}`),
`(-τ, 0]` scaling (`w^τ`, `d^τ`, `q^τ`), corrected Fejér first-rule quadrature with polynomial
exactness for degrees `< M`, and genuine-carrier counterexamples for all three compiled
discrepancies.
-/

public section

noncomputable section

open MeasureTheory Set Filter Polynomial.Chebyshev
open scoped Polynomial

namespace Papers.arxiv_2012_05364

/-! ### Chebyshev zero nodes, nodal polynomial, and barycentric weights -/

/-- The `M` first-kind Chebyshev zero nodes on `(-1, 1)`, indexed 0-based by `Fin M`. -/
def chebZeroNode (M : ℕ) (j : Fin M) : ℝ := chebyshevZeroNode (M - 1) ⟨j.1, by omega⟩

theorem chebZeroNode_def (M : ℕ) (j : Fin M) :
    chebZeroNode M j = chebyshevZeroNode (M - 1) ⟨j.1, by omega⟩ := by rfl

/-- Cosine representation `x_j = cos((2j + 1)π / (2M))` for `chebZeroNode`. -/
theorem chebZeroNode_eq_cos (M : ℕ) (j : Fin M) :
    chebZeroNode M j = Real.cos (((2 * (j.1 : ℝ) + 1) * Real.pi) / (2 * (M : ℝ))) := by
  rw [chebZeroNode_def, chebyshevZeroNode_def,
    show ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) by exact_mod_cast Nat.sub_add_cancel (Fin.pos j)]

/-- Sine symmetry `x_j = sin((M - (2j + 1))π / (2M))` on `chebyshevZeroNode`. -/
theorem chebNode_eq_sin (n : ℕ) (j : Fin (n + 1)) :
    chebyshevZeroNode n j =
      Real.sin (((n + 1 : ℝ) - (2 * (j.1 : ℝ) + 1)) * Real.pi / (2 * (n + 1 : ℝ))) := by
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  rw [chebyshevZeroNode_def, ← Real.sin_pi_div_two_sub]; congr 1; field_simp [hn]

/-- Sine symmetry `x_j = sin((M - (2j + 1))π / (2M))` on `chebZeroNode`. -/
theorem chebZeroNode_eq_sin (M : ℕ) (j : Fin M) :
    chebZeroNode M j =
      Real.sin (((M : ℝ) - (2 * (j.1 : ℝ) + 1)) * Real.pi / (2 * (M : ℝ))) := by
  rw [chebZeroNode_def, chebNode_eq_sin,
    show ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) by exact_mod_cast Nat.sub_add_cancel (Fin.pos j)]

/-- Every `chebZeroNode M j` lies strictly inside `(-1, 1)`. -/
theorem chebZeroNode_mem_Ioo (M : ℕ) (j : Fin M) : chebZeroNode M j ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hM : 0 < M := Fin.pos j
  let θ : ℝ := ((2 * (j.1 : ℝ) + 1) * Real.pi) / (2 * (M : ℝ))
  have hθ0 : 0 < θ := by dsimp [θ]; positivity
  have hθ1 : θ < Real.pi := by
    dsimp [θ]; rw [div_lt_iff₀ (by positivity)]
    have : (j.1 : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    nlinarith [Real.pi_pos]
  rw [chebZeroNode_eq_cos]
  exact ⟨by simpa [Real.cos_pi] using
      Real.strictAntiOn_cos ⟨hθ0.le, hθ1.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθ1,
    by simpa [Real.cos_zero] using
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ0.le, hθ1.le⟩ hθ0⟩

theorem strictAnti_chebZeroNode (M : ℕ) : StrictAnti (chebZeroNode M) := fun _ _ h ↦
  strictAnti_chebyshevZeroNode (M - 1) h

theorem injective_chebZeroNode (M : ℕ) : Function.Injective (chebZeroNode M) :=
  (strictAnti_chebZeroNode M).injective

/-- The nodal polynomial of `chebyshevZeroNode n` equals `monicChebyshevT ℝ (n + 1)`. -/
theorem nodalPoly_chebyshevZeroNode (n : ℕ) :
    Lagrange.nodalPoly Finset.univ (chebyshevZeroNode n) = monicChebyshevT ℝ (n + 1) := by
  have hdl : (Lagrange.nodalPoly Finset.univ (chebyshevZeroNode n)).degree =
      ((n + 1 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree (Lagrange.monic_nodalPoly Finset.univ _).ne_zero,
      Lagrange.natDegree_nodalPoly, Finset.card_univ, Fintype.card_fin]
  have hdr : (monicChebyshevT ℝ (n + 1)).degree = ((n + 1 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree (monic_monicChebyshevT ℝ (n + 1)).ne_zero,
      natDegree_monicChebyshevT]
  refine Polynomial.eq_of_degree_le_of_eval_index_eq Finset.univ
    (injective_chebyshevZeroNode n).injOn (by rw [hdl, Finset.card_univ, Fintype.card_fin])
    (hdl.trans hdr.symm) ((Lagrange.monic_nodalPoly Finset.univ _).leadingCoeff.trans
      (monic_monicChebyshevT ℝ (n + 1)).leadingCoeff.symm) fun j _ ↦ ?_
  rw [Lagrange.eval_nodalPoly, Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _),
    monicChebyshevT_def, Polynomial.eval_mul, Polynomial.eval_C,
    show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring, eval_T_chebyshevZeroNode, mul_zero]

theorem nodalPoly_chebZeroNode (M : ℕ) :
    Lagrange.nodalPoly Finset.univ (chebZeroNode M) = monicChebyshevT ℝ M := by
  cases M with
  | zero => simp [Lagrange.nodalPoly_def, monicChebyshevT_zero]
  | succ n => exact nodalPoly_chebyshevZeroNode n

/-- `ℓ(1) = 2⁻ⁿ` for the `(n + 1)`-node Chebyshev zero nodal polynomial. -/
theorem eval_nodalPoly_cheb_one (n : ℕ) :
    (Lagrange.nodalPoly Finset.univ (chebyshevZeroNode n)).eval 1 = ((2 : ℝ) ^ n)⁻¹ := by
  rw [nodalPoly_chebyshevZeroNode, monicChebyshevT_def, Polynomial.eval_mul, Polynomial.eval_C,
    T_eval_one, mul_one]; simp

/-- `K = ℓ(1)⁻¹ = 2^(M - 1)` for all `M : ℕ`. -/
theorem inv_eval_nodalPoly_cheb_one (M : ℕ) :
    ((Lagrange.nodalPoly Finset.univ (chebZeroNode M)).eval 1)⁻¹ = (2 : ℝ) ^ (M - 1) := by
  rcases M with _ | n
  · simp [Lagrange.nodalPoly_def]
  · rw [show chebZeroNode (n + 1) = chebyshevZeroNode n from rfl, eval_nodalPoly_cheb_one]; simp

/-- Corrected 0-based barycentric weights `w_j = (2^(M - 1) / M) * (-1)^j * sin((2j + 1)π/(2M))`
(corresponding to 1-based `(-1)^(j - 1)`). -/
def chebBaryWeight (M : ℕ) (j : Fin M) : ℝ :=
  ((2 : ℝ) ^ (M - 1) / (M : ℝ)) * (-1 : ℝ) ^ j.1 *
    Real.sin ((2 * (j.1 : ℝ) + 1) * Real.pi / (2 * (M : ℝ)))

theorem chebBaryWeight_def (M : ℕ) :
    chebBaryWeight M = fun j : Fin M ↦ ((2 : ℝ) ^ (M - 1) / (M : ℝ)) * (-1 : ℝ) ^ j.1 *
      Real.sin ((2 * (j.1 : ℝ) + 1) * Real.pi / (2 * (M : ℝ))) := by rfl

@[simp] theorem chebBaryWeight_apply (M : ℕ) (j : Fin M) :
    chebBaryWeight M j = ((2 : ℝ) ^ (M - 1) / (M : ℝ)) * (-1 : ℝ) ^ j.1 *
      Real.sin ((2 * (j.1 : ℝ) + 1) * Real.pi / (2 * (M : ℝ))) := by rfl

/-- Exact closed-form barycentric weights on `chebyshevZeroNode n`. -/
theorem barycentricWeight_chebyshevZeroNode (n : ℕ) (j : Fin (n + 1)) :
    Lagrange.barycentricWeight Finset.univ (chebyshevZeroNode n) j =
      ((2 : ℝ) ^ n / (n + 1 : ℝ)) * (-1 : ℝ) ^ j.1 *
        Real.sin ((2 * (j.1 : ℝ) + 1) * Real.pi / (2 * (n + 1 : ℝ))) := by
  have h1 := Lagrange.mul_eval_basis_eq_barycentricWeight_mul_nodalPoly
    (v := chebyshevZeroNode n) (Finset.mem_univ j) (1 : ℝ)
  have h2 := mul_eval_basis_chebyshevZeroNode_cos n j 0
  simp only [Real.cos_zero, mul_zero, mul_one] at h2; rw [h2, eval_nodalPoly_cheb_one] at h1
  have hmul := congrArg (· * (2 : ℝ) ^ n) h1.symm
  rw [mul_assoc, inv_mul_cancel₀ (by positivity), mul_one] at hmul; rw [hmul]; ring

theorem barycentricWeight_chebZeroNode (M : ℕ) (j : Fin M) :
    Lagrange.barycentricWeight Finset.univ (chebZeroNode M) j = chebBaryWeight M j := by
  rcases M with _ | n
  · exact Fin.elim0 j
  · rw [show chebZeroNode (n + 1) = chebyshevZeroNode n from rfl,
      barycentricWeight_chebyshevZeroNode, chebBaryWeight_apply]; norm_num

/-- Second-form barycentric interpolation reproduces the Lagrange interpolant at the Chebyshev
zeros, invariant under dropping `2^(M - 1) / M`. -/
theorem barycentricInterpolate_chebBaryWeight {M : ℕ} (hM : 0 < M) (f : Fin M → ℝ) (t : ℝ) :
    Lagrange.barycentricInterpolate Finset.univ (chebZeroNode M)
        (fun j ↦ (-1 : ℝ) ^ j.1 * Real.sin ((2 * (j.1 : ℝ) + 1) * Real.pi / (2 * (M : ℝ))))
        f t = (Lagrange.interpolate Finset.univ (chebZeroNode M) f).eval t := by
  let c : ℝ := (2 : ℝ) ^ (M - 1) / (M : ℝ)
  have hc : c ≠ 0 := by have : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM; positivity
  rw [← Lagrange.barycentricInterpolate_const_mul Finset.univ (chebZeroNode M) _ f hc t,
    show (fun j : Fin M ↦ c * ((-1 : ℝ) ^ j.1 * Real.sin ((2 * (j.1 : ℝ) + 1) * Real.pi /
        (2 * (M : ℝ))))) = Lagrange.barycentricWeight Finset.univ (chebZeroNode M) from
      funext fun j ↦ by
        rw [barycentricWeight_chebZeroNode M j, chebBaryWeight_apply]; dsimp [c]; ring]
  exact Lagrange.barycentricInterpolate_eq_eval_interpolate ⟨⟨0, hM⟩, Finset.mem_univ _⟩
    (injective_chebZeroNode M).injOn f t

/-! ### Differentiation matrix `d_{kj}` and trigonometric difference identity -/

/-- Derivative of the nodal polynomial at a node `v j`: `ℓ'(v j) = w_j⁻¹`. -/
theorem derivative_eval_nodalPoly {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (v : ι → ℝ) {j : ι} (hj : j ∈ s) :
    (Lagrange.nodalPoly s v).derivative.eval (v j) = (Lagrange.barycentricWeight s v j)⁻¹ := by
  rw [show Lagrange.nodalPoly s v =
      (Polynomial.X - Polynomial.C (v j)) * Lagrange.nodalPoly (s.erase j) v from by
      rw [Lagrange.nodalPoly_def, Lagrange.nodalPoly_def, ← Finset.mul_prod_erase s _ hj],
    Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero,
    Lagrange.eval_nodalPoly, Lagrange.barycentricWeight_def, inv_inv]

/-- Polynomial differentiation matrix entries `d_{kj} = ℓ_j'(v_k)`. -/
def lagrangeDiffMatrix {m : ℕ} (v : Fin m → ℝ) (k j : Fin m) : ℝ :=
  (Lagrange.basis Finset.univ v j).derivative.eval (v k)

theorem lagrangeDiffMatrix_def {m : ℕ} (v : Fin m → ℝ) : lagrangeDiffMatrix v =
    fun k j ↦ (Lagrange.basis Finset.univ v j).derivative.eval (v k) := by rfl

@[simp] theorem lagrangeDiffMatrix_apply {m : ℕ} (v : Fin m → ℝ) (k j : Fin m) :
    lagrangeDiffMatrix v k j = (Lagrange.basis Finset.univ v j).derivative.eval (v k) := by rfl

/-- Off-diagonal differentiation matrix formula (`k ≠ j`):
`d_{kj} = (v_k - v_j)⁻¹ * (w_k⁻¹ / w_j⁻¹)`. -/
theorem lagrangeDiffMatrix_off_diag {m : ℕ} {v : Fin m → ℝ} (hv : Function.Injective v)
    {k j : Fin m} (hkj : k ≠ j) :
    lagrangeDiffMatrix v k j = (1 / (v k - v j)) *
      ((Lagrange.barycentricWeight Finset.univ v k)⁻¹ /
        (Lagrange.barycentricWeight Finset.univ v j)⁻¹) := by
  have hf := ((hasDerivAt_id' (v k)).sub_const (v j)).mul
    ((Lagrange.basis Finset.univ v j).hasDerivAt (v k))
  have hg := ((Lagrange.nodalPoly Finset.univ v).hasDerivAt (v k)).const_mul
    (Lagrange.barycentricWeight Finset.univ v j)
  rw [← (funext fun t ↦ Lagrange.mul_eval_basis_eq_barycentricWeight_mul_nodalPoly
    (Finset.mem_univ j) t :
      (fun t ↦ (t - v j) * (Lagrange.basis Finset.univ v j).eval t) =
      fun t ↦ Lagrange.barycentricWeight Finset.univ v j *
        (Lagrange.nodalPoly Finset.univ v).eval t)] at hg
  have hderiv := hf.unique hg
  rw [Lagrange.eval_basis_of_ne hkj.symm (Finset.mem_univ k), one_mul, zero_add,
    derivative_eval_nodalPoly Finset.univ v (Finset.mem_univ k)] at hderiv
  have hwj := Lagrange.barycentricWeight_ne_zero_of_injOn hv.injOn (Finset.mem_univ j)
  rw [lagrangeDiffMatrix_apply]; field_simp [sub_ne_zero.mpr (hv.ne hkj), hwj]
  linear_combination hderiv

/-- Row-sum zero identity: `∑ j, d_{kj} = 0` for `0 < m`. -/
theorem lagrangeDiffMatrix_row_sum {m : ℕ} (hm : 0 < m) {v : Fin m → ℝ}
    (hv : Function.Injective v) (k : Fin m) : ∑ j : Fin m, lagrangeDiffMatrix v k j = 0 := by
  have hd := congrArg (fun p : ℝ[X] ↦ p.derivative.eval (v k))
    (Lagrange.sum_basis hv.injOn ⟨⟨0, hm⟩, Finset.mem_univ _⟩)
  rwa [Polynomial.derivative_sum, Polynomial.derivative_one, Polynomial.eval_zero,
    Polynomial.eval_finsetSum] at hd

/-- Diagonal entry via negative off-diagonal row sum: `d_{kk} = - ∑_{j ≠ k} d_{kj}`. -/
theorem lagrangeDiffMatrix_diag {m : ℕ} (hm : 0 < m) {v : Fin m → ℝ}
    (hv : Function.Injective v) (k : Fin m) :
    lagrangeDiffMatrix v k k = -∑ j ∈ Finset.univ.erase k, lagrangeDiffMatrix v k j := by
  linarith [lagrangeDiffMatrix_row_sum hm hv k,
    Finset.add_sum_erase Finset.univ (lagrangeDiffMatrix v k) (Finset.mem_univ k)]

/-- Cancellation-avoiding trigonometric difference identity for Chebyshev zero nodes. -/
theorem chebZeroNode_sub_chebZeroNode (M : ℕ) (k j : Fin M) :
    let ξk := (2 * (k.1 : ℝ) + 1) * Real.pi / (2 * (M : ℝ))
    let ξj := (2 * (j.1 : ℝ) + 1) * Real.pi / (2 * (M : ℝ))
    chebZeroNode M k - chebZeroNode M j =
      2 * Real.sin ((ξk + ξj) / 2) * Real.sin ((ξj - ξk) / 2) := by
  intro ξk ξj
  rw [chebZeroNode_eq_cos, chebZeroNode_eq_cos, Real.cos_sub_cos,
    show (ξk - ξj) / 2 = -((ξj - ξk) / 2) by ring, Real.sin_neg]; ring

/-! ### Augmented Chebyshev mesh `augChebNodes`, `ℓ^+`, `w^+`, and `d^+` -/

/-- Augmented Chebyshev zero nodes `{1} ∪ {x_0, …, x_{M - 1}}` of length `M + 1`. -/
def augChebNodes (M : ℕ) : Fin (M + 1) → ℝ := Fin.cons 1 (chebZeroNode M)

theorem augChebNodes_def (M : ℕ) : augChebNodes M = Fin.cons 1 (chebZeroNode M) := by rfl
@[simp] theorem augChebNodes_zero (M : ℕ) : augChebNodes M 0 = 1 := by rfl
@[simp] theorem augChebNodes_succ (M : ℕ) (j : Fin M) :
    augChebNodes M j.succ = chebZeroNode M j := by rfl

theorem strictAnti_augChebNodes (M : ℕ) : StrictAnti (augChebNodes M) := fun i j hij ↦ by
  refine Fin.cases (fun j hij ↦ Fin.cases (fun h ↦ (lt_irrefl _ h).elim)
    (fun j _ ↦ (chebZeroNode_mem_Ioo M j).2) j hij) (fun i j hij ↦ Fin.cases
      (fun h ↦ (Fin.not_lt_zero _ h).elim)
      (fun j h ↦ strictAnti_chebZeroNode M (Fin.succ_lt_succ_iff.mp h)) j hij) i j hij

theorem injective_augChebNodes (M : ℕ) : Function.Injective (augChebNodes M) :=
  (strictAnti_augChebNodes M).injective

private lemma erase_zero_univ (M : ℕ) :
    (Finset.univ : Finset (Fin (M + 1))).erase 0 = Finset.univ.map (Fin.succEmb M) := by
  ext k; simp only [Finset.mem_erase, Finset.mem_univ, true_and, and_true, Finset.mem_map,
    Fin.coe_succEmb]
  exact ⟨Fin.exists_succ_eq.mpr, by rintro ⟨j, rfl⟩; exact Fin.succ_ne_zero j⟩

private lemma erase_succ_erase_zero (M : ℕ) (j : Fin M) :
    ((Finset.univ : Finset (Fin (M + 1))).erase j.succ).erase 0 =
      (Finset.univ.erase j).map (Fin.succEmb M) := by
  ext k; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, Fin.coe_succEmb]
  exact ⟨fun ⟨hk0, hkj⟩ ↦ let ⟨b, hb⟩ := Fin.exists_succ_eq.mpr hk0
      ⟨b, fun h ↦ hkj (hb ▸ congrArg Fin.succ h), hb⟩,
    by rintro ⟨b, hbj, rfl⟩; exact ⟨Fin.succ_ne_zero b, Fin.succ_inj.ne.mpr hbj⟩⟩

/-- Augmented Lagrange basis at `0`: `ℓ^+_0(x) = K * ℓ(x) = 2^(M - 1) * ℓ(x)`. -/
theorem basis_augChebNodes_zero (M : ℕ) (x : ℝ) :
    (Lagrange.basis Finset.univ (augChebNodes M) 0).eval x =
      (2 : ℝ) ^ (M - 1) * (Lagrange.nodalPoly Finset.univ (chebZeroNode M)).eval x := by
  rw [Lagrange.basis, Polynomial.eval_prod, erase_zero_univ, Finset.prod_map]
  simp only [Fin.coe_succEmb, augChebNodes_zero, augChebNodes_succ, Lagrange.basisDivisor,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
    Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  rw [← Lagrange.eval_nodalPoly Finset.univ (chebZeroNode M) 1,
    ← Lagrange.eval_nodalPoly Finset.univ (chebZeroNode M) x, inv_eval_nodalPoly_cheb_one M]

/-- Augmented Lagrange basis at `j.succ`: `ℓ^+_{j+1}(x) = ((x - 1) / (x_j - 1)) * ℓ_j(x)`. -/
theorem basis_augChebNodes_succ (M : ℕ) (j : Fin M) (x : ℝ) :
    (Lagrange.basis Finset.univ (augChebNodes M) j.succ).eval x =
      ((x - 1) / (chebZeroNode M j - 1)) *
        (Lagrange.basis Finset.univ (chebZeroNode M) j).eval x := by
  have h0 : (0 : Fin (M + 1)) ∈ (Finset.univ : Finset (Fin (M + 1))).erase j.succ :=
    Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero j).symm, Finset.mem_univ _⟩
  rw [Lagrange.basis, Polynomial.eval_prod, ← Finset.mul_prod_erase _ _ h0,
    erase_succ_erase_zero, Finset.prod_map]
  simp only [Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, Fin.coe_succEmb,
    augChebNodes_zero, augChebNodes_succ, div_eq_inv_mul]

/-- Corrected barycentric weights `w^+` for `augChebNodes M`. -/
def augChebBaryWeight (M : ℕ) : Fin (M + 1) → ℝ :=
  Fin.cons ((2 : ℝ) ^ (M - 1)) (fun j ↦ chebBaryWeight M j / (chebZeroNode M j - 1))

theorem augChebBaryWeight_def (M : ℕ) : augChebBaryWeight M =
    Fin.cons ((2 : ℝ) ^ (M - 1)) (fun j ↦ chebBaryWeight M j / (chebZeroNode M j - 1)) := by rfl

@[simp] theorem augChebBaryWeight_zero (M : ℕ) : augChebBaryWeight M 0 = (2 : ℝ) ^ (M - 1) := by rfl
@[simp] theorem augChebBaryWeight_succ (M : ℕ) (j : Fin M) :
    augChebBaryWeight M j.succ = chebBaryWeight M j / (chebZeroNode M j - 1) := by rfl

/-- True barycentric weights on `augChebNodes M` equal `augChebBaryWeight M`. -/
theorem barycentricWeight_augChebNodes (M : ℕ) (j : Fin (M + 1)) :
    Lagrange.barycentricWeight Finset.univ (augChebNodes M) j = augChebBaryWeight M j := by
  induction j using Fin.cases with
  | zero =>
    rw [Lagrange.barycentricWeight_def, erase_zero_univ, Finset.prod_map, augChebBaryWeight_zero]
    simp only [Fin.coe_succEmb, augChebNodes_zero, augChebNodes_succ]
    rw [← Lagrange.eval_nodalPoly Finset.univ (chebZeroNode M) 1, inv_eval_nodalPoly_cheb_one M]
  | succ j =>
    have h0 : (0 : Fin (M + 1)) ∈ (Finset.univ : Finset (Fin (M + 1))).erase j.succ :=
      Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero j).symm, Finset.mem_univ _⟩
    rw [Lagrange.barycentricWeight_def, ← Finset.mul_prod_erase _ _ h0, erase_succ_erase_zero,
      Finset.prod_map, augChebBaryWeight_succ, ← barycentricWeight_chebZeroNode M j,
      Lagrange.barycentricWeight_def]
    simp only [Fin.coe_succEmb, augChebNodes_zero, augChebNodes_succ, mul_inv, div_eq_inv_mul]

/-- Off-diagonal augmented differentiation matrix formula (`k ≠ j`). -/
theorem augChebDiffMatrix_off_diag (M : ℕ) {k j : Fin (M + 1)} (hkj : k ≠ j) :
    lagrangeDiffMatrix (augChebNodes M) k j = (1 / (augChebNodes M k - augChebNodes M j)) *
      ((augChebBaryWeight M k)⁻¹ / (augChebBaryWeight M j)⁻¹) := by
  rw [← barycentricWeight_augChebNodes M k, ← barycentricWeight_augChebNodes M j]
  exact lagrangeDiffMatrix_off_diag (injective_augChebNodes M) hkj

/-- Row-sum zero identity for the augmented differentiation matrix: `∑ j, d^+_{kj} = 0`. -/
theorem augChebDiffMatrix_row_sum (M : ℕ) (k : Fin (M + 1)) :
    ∑ j : Fin (M + 1), lagrangeDiffMatrix (augChebNodes M) k j = 0 :=
  lagrangeDiffMatrix_row_sum (Nat.succ_pos M) (injective_augChebNodes M) k

/-! ### Affine scaling to `(-τ, 0]` (`w^τ`, `d^τ`) -/

/-- Shifted augmented Chebyshev mesh on `(-τ, 0]`: `θ_k = (τ / 2) * (augChebNodes M k - 1)`. -/
def shiftedAugChebNodes (τ : ℝ) (M : ℕ) : Fin (M + 1) → ℝ :=
  fun k ↦ (τ / 2) * (augChebNodes M k - 1)

theorem shiftedAugChebNodes_def (τ : ℝ) (M : ℕ) :
    shiftedAugChebNodes τ M = fun k ↦ (τ / 2) * (augChebNodes M k - 1) := by rfl

@[simp] theorem shiftedAugChebNodes_apply (τ : ℝ) (M : ℕ) (k : Fin (M + 1)) :
    shiftedAugChebNodes τ M k = (τ / 2) * (augChebNodes M k - 1) := by rfl

theorem shiftedAugChebNodes_zero (τ : ℝ) (M : ℕ) :
    shiftedAugChebNodes τ M 0 = 0 := by simp [shiftedAugChebNodes_apply]

theorem shiftedAugChebNodes_succ_eq_affineChebyshevZeroNode (τ : ℝ) (n : ℕ) (j : Fin (n + 1)) :
    shiftedAugChebNodes τ (n + 1) j.succ = affineChebyshevZeroNode (-τ) 0 n j := by
  rw [shiftedAugChebNodes_apply, augChebNodes_succ,
    show chebZeroNode (n + 1) j = chebyshevZeroNode n j from rfl, affineChebyshevZeroNode_def]
  ring

theorem strictAnti_shiftedAugChebNodes {τ : ℝ} (hτ : 0 < τ) (M : ℕ) :
    StrictAnti (shiftedAugChebNodes τ M) := fun _ _ hij ↦ by
  have hlt := strictAnti_augChebNodes M hij
  rw [shiftedAugChebNodes_apply, shiftedAugChebNodes_apply]; nlinarith [half_pos hτ]

theorem injective_shiftedAugChebNodes {τ : ℝ} (hτ : τ ≠ 0) (M : ℕ) :
    Function.Injective (shiftedAugChebNodes τ M) := fun _ _ hij ↦ by
  rw [shiftedAugChebNodes_apply, shiftedAugChebNodes_apply] at hij
  exact injective_augChebNodes M
    (sub_left_inj.mp (mul_left_cancel₀ (div_ne_zero hτ two_ne_zero) hij))

/-- Affine scaling of barycentric weights: under `v ↦ c * v + b`, `w_j` scales by `c⁻¹ ^ M`. -/
theorem barycentricWeight_affine_scaling {M : ℕ} (v : Fin (M + 1) → ℝ) (c b : ℝ) (j : Fin (M + 1)) :
    Lagrange.barycentricWeight Finset.univ (fun k ↦ c * v k + b) j =
      c⁻¹ ^ M * Lagrange.barycentricWeight Finset.univ v j := by
  rw [Lagrange.barycentricWeight_def, Lagrange.barycentricWeight_def]
  simp_rw [show ∀ k : Fin (M + 1), (c * v j + b) - (c * v k + b) = c * (v j - v k) from
    fun _ ↦ by ring]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, mul_inv, ← inv_pow]

/-- Shifted barycentric weights on `(-τ, 0]`: `w^τ_j = (2 / τ)^M * w^+_j`. -/
theorem barycentricWeight_shiftedAugChebNodes (τ : ℝ) (M : ℕ) (j : Fin (M + 1)) :
    Lagrange.barycentricWeight Finset.univ (shiftedAugChebNodes τ M) j =
      (2 / τ) ^ M * augChebBaryWeight M j := by
  rw [show shiftedAugChebNodes τ M = fun k ↦ (τ / 2) * augChebNodes M k + (-τ / 2) from
      funext fun k ↦ by rw [shiftedAugChebNodes_apply]; ring,
    barycentricWeight_affine_scaling, barycentricWeight_augChebNodes M j, inv_div]

/-- Shifted differentiation matrix on `(-τ, 0]`: `d^τ_{kj} = (2 / τ) * d^+_{kj}`. -/
theorem lagrangeDiffMatrix_shiftedAugChebNodes {τ : ℝ} (hτ : τ ≠ 0) (M : ℕ) (k j : Fin (M + 1)) :
    lagrangeDiffMatrix (shiftedAugChebNodes τ M) k j =
      (2 / τ) * lagrangeDiffMatrix (augChebNodes M) k j := by
  rw [lagrangeDiffMatrix_apply, lagrangeDiffMatrix_apply, shiftedAugChebNodes_apply,
    show shiftedAugChebNodes τ M = fun m ↦ (-τ / 2) + (τ / 2) * augChebNodes M m from
      funext fun m ↦ by rw [shiftedAugChebNodes_apply]; ring,
    show (τ / 2) * (augChebNodes M k - 1) = (-τ / 2) + (τ / 2) * augChebNodes M k by ring,
    Lagrange.eval_derivative_basis_affine (div_ne_zero hτ two_ne_zero) j (augChebNodes M k),
    inv_div]

/-! ### Corrected Fejér first-rule quadrature weights and polynomial exactness -/

/-- Corrected Fejér first-rule weights using `ξ_k = (2k + 1)π / (2M)`. -/
def fejerWeight (M : ℕ) (k : Fin M) : ℝ :=
  (2 / (M : ℝ)) * (1 - 2 * ∑ j ∈ Finset.Icc 1 (M / 2),
    Real.cos (2 * (j : ℝ) * ((2 * (k.1 : ℝ) + 1) * Real.pi / (2 * (M : ℝ)))) /
      (4 * (j : ℝ) ^ 2 - 1))

theorem fejerWeight_def (M : ℕ) :
    fejerWeight M = fun k : Fin M ↦ (2 / (M : ℝ)) * (1 - 2 * ∑ j ∈ Finset.Icc 1 (M / 2),
      Real.cos (2 * (j : ℝ) * ((2 * (k.1 : ℝ) + 1) * Real.pi / (2 * (M : ℝ)))) /
        (4 * (j : ℝ) ^ 2 - 1)) := by rfl

@[simp] theorem fejerWeight_apply (M : ℕ) (k : Fin M) :
    fejerWeight M k = (2 / (M : ℝ)) * (1 - 2 * ∑ j ∈ Finset.Icc 1 (M / 2),
      Real.cos (2 * (j : ℝ) * ((2 * (k.1 : ℝ) + 1) * Real.pi / (2 * (M : ℝ)))) /
        (4 * (j : ℝ) ^ 2 - 1)) := by rfl

/-- Shifted Fejér weights on `(-τ, 0]`: `q^τ_k = (τ / 2) * q_k`. -/
def shiftedFejerWeight (τ : ℝ) (M : ℕ) (k : Fin M) : ℝ := (τ / 2) * fejerWeight M k

theorem shiftedFejerWeight_def (τ : ℝ) (M : ℕ) :
    shiftedFejerWeight τ M = fun k : Fin M ↦ (τ / 2) * fejerWeight M k := by rfl

@[simp] theorem shiftedFejerWeight_apply (τ : ℝ) (M : ℕ) (k : Fin M) :
    shiftedFejerWeight τ M k = (τ / 2) * fejerWeight M k := by rfl

/-- Exactness of corrected Fejér quadrature on Chebyshev polynomials `T_m` (`m ≤ n`). -/
theorem fejerWeight_eval_T_exact (n : ℕ) {m : ℕ} (hm : m ≤ n) :
    ∑ k : Fin (n + 1), fejerWeight (n + 1) k * (T ℝ m).eval (chebyshevZeroNode n k) =
      ∫ x in (-1 : ℝ)..1, (T ℝ m).eval x := by
  have hcos_T : ∀ (j : ℕ) (k : Fin (n + 1)),
      Real.cos (2 * (j : ℝ) * ((2 * (k.1 : ℝ) + 1) * Real.pi / (2 * ((n + 1 : ℕ) : ℝ)))) =
        (T ℝ ((2 * j : ℕ) : ℤ)).eval (chebyshevZeroNode n k) := fun j k ↦ by
    rw [chebyshevZeroNode_def, T_real_cos]; congr 1; push_cast; ring
  have hexp : ∑ k : Fin (n + 1), fejerWeight (n + 1) k * (T ℝ m).eval (chebyshevZeroNode n k) =
      (2 / (n + 1 : ℝ)) * ((∑ k : Fin (n + 1),
          (T ℝ 0).eval (chebyshevZeroNode n k) * (T ℝ m).eval (chebyshevZeroNode n k)) -
        2 * ∑ j ∈ Finset.Icc 1 ((n + 1) / 2), (1 / (4 * (j : ℝ) ^ 2 - 1)) *
          ∑ k : Fin (n + 1), (T ℝ ((2 * j : ℕ) : ℤ)).eval (chebyshevZeroNode n k) *
            (T ℝ m).eval (chebyshevZeroNode n k)) := by
    have ht : ∀ k : Fin (n + 1), fejerWeight (n + 1) k * (T ℝ m).eval (chebyshevZeroNode n k) =
        (2 / (n + 1 : ℝ)) * ((T ℝ 0).eval (chebyshevZeroNode n k) *
            (T ℝ m).eval (chebyshevZeroNode n k) -
          ∑ j ∈ Finset.Icc 1 ((n + 1) / 2), (2 / (4 * (j : ℝ) ^ 2 - 1)) *
            ((T ℝ ((2 * j : ℕ) : ℤ)).eval (chebyshevZeroNode n k) *
              (T ℝ m).eval (chebyshevZeroNode n k))) := fun k ↦ by
      rw [fejerWeight_apply]; simp_rw [hcos_T]
      rw [T_zero, Polynomial.eval_one, one_mul, Nat.cast_add, Nat.cast_one,
        mul_assoc (2 / ((n : ℝ) + 1)), sub_mul, one_mul, Finset.mul_sum, Finset.sum_mul]
      congr 2; exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [ht, ← Finset.mul_sum, Finset.sum_sub_distrib]
    congr 2; rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum]; ring
  have h0 : ∑ k : Fin (n + 1), (T ℝ 0).eval (chebyshevZeroNode n k) *
      (T ℝ m).eval (chebyshevZeroNode n k) = if m = 0 then (n + 1 : ℝ) else 0 := by
    simpa [eq_comm] using sum_eval_T_mul_eval_T_chebyshevZeroNode n (Nat.zero_le n) hm
  have hj_sum : ∀ j ∈ Finset.Icc 1 ((n + 1) / 2), (1 / (4 * (j : ℝ) ^ 2 - 1)) *
      ∑ k : Fin (n + 1), (T ℝ ((2 * j : ℕ) : ℤ)).eval (chebyshevZeroNode n k) *
        (T ℝ m).eval (chebyshevZeroNode n k) =
      (1 / (4 * (j : ℝ) ^ 2 - 1)) * (if 2 * j = m then (n + 1 : ℝ) / 2 else 0) := fun j hj ↦ by
    have hj1 := (Finset.mem_Icc.mp hj).1; have hj2 := (Finset.mem_Icc.mp hj).2
    congr 1; rcases le_or_gt (2 * j) n with hle | hgt
    · simpa [show 2 * j ≠ 0 by omega] using sum_eval_T_mul_eval_T_chebyshevZeroNode n hle hm
    · rw [ite_eq_right_iff.mpr (fun _ ↦ by omega), show 2 * j = n + 1 by omega]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega, eval_T_chebyshevZeroNode, zero_mul]
  have hn_ne : (n + 1 : ℝ) ≠ 0 := by positivity
  rw [hexp, h0, Finset.sum_congr rfl hj_sum]
  rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
  · rcases eq_or_ne r 0 with rfl | hr0
    · have hz : ∑ j ∈ Finset.Icc 1 ((n + 1) / 2), (1 / (4 * (j : ℝ) ^ 2 - 1)) *
          (if 2 * j = 2 * 0 then (n + 1 : ℝ) / 2 else 0) = 0 := Finset.sum_eq_zero fun j hj ↦ by
        have := (Finset.mem_Icc.mp hj).1; rw [ite_eq_right_iff.mpr (fun _ ↦ by omega), mul_zero]
      rw [hz, show (if (2 * 0 : ℕ) = 0 then (n + 1 : ℝ) else 0) = n + 1 by simp,
        show ((2 * 0 : ℕ) : ℤ) = 0 by rfl, integral_eval_T_zero]; field_simp [hn_ne]; ring
    · have hs : ∑ j ∈ Finset.Icc 1 ((n + 1) / 2), (1 / (4 * (j : ℝ) ^ 2 - 1)) *
          (if 2 * j = 2 * r then (n + 1 : ℝ) / 2 else 0) =
          (1 / (4 * (r : ℝ) ^ 2 - 1)) * ((n + 1 : ℝ) / 2) := by
        rw [Finset.sum_eq_single r (fun j _ hjr ↦ by simp [show 2 * j ≠ 2 * r by omega])
          (fun h ↦ (h (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).elim),
          show (if (2 * r : ℕ) = 2 * r then (n + 1 : ℝ) / 2 else 0) = (n + 1 : ℝ) / 2 by simp]
      have h4r : 4 * (r : ℝ) ^ 2 - 1 ≠ 0 := by
        have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
        nlinarith
      rw [ite_eq_right_iff.mpr (fun _ ↦ by omega), hs,
        show ((2 * r : ℕ) : ℤ) = 2 * (r : ℤ) by push_cast; ring,
        integral_eval_T_even (m := r) (by omega)]; field_simp [hn_ne, h4r]; ring
  · have hz : ∑ j ∈ Finset.Icc 1 ((n + 1) / 2), (1 / (4 * (j : ℝ) ^ 2 - 1)) *
        (if 2 * j = 2 * r + 1 then (n + 1 : ℝ) / 2 else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [show 2 * j ≠ 2 * r + 1 by omega]
    rw [ite_eq_right_iff.mpr (fun _ ↦ by omega), hz,
      show ((2 * r + 1 : ℕ) : ℤ) = 2 * (r : ℤ) + 1 by push_cast; ring, integral_eval_T_odd]; ring

/-- Polynomial exactness of corrected Fejér quadrature on `(-1, 1)` for `p.natDegree < M`. -/
theorem fejerWeight_exact (M : ℕ) (hM : 0 < M) {p : ℝ[X]} (hp : p.natDegree < M) :
    ∑ k : Fin M, fejerWeight M k * p.eval (chebZeroNode M k) = ∫ x in (-1 : ℝ)..1, p.eval x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  rw [show chebZeroNode (n + 1) = chebyshevZeroNode n from rfl]
  suffices h : ∀ d ≤ n, ∀ q : ℝ[X], q.natDegree ≤ d →
      ∑ k : Fin (n + 1), fejerWeight (n + 1) k * q.eval (chebyshevZeroNode n k) =
        ∫ x in (-1 : ℝ)..1, q.eval x from h n le_rfl p (Nat.lt_succ_iff.mp hp)
  intro d hd; induction d with
  | zero =>
    intro q hq; rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hq)]
    have h0 := fejerWeight_eval_T_exact n hd
    simp only [Nat.cast_zero, T_zero, Polynomial.eval_one, mul_one] at h0
    simp only [Polynomial.eval_C, ← Finset.sum_mul, h0, intervalIntegral.integral_const,
      smul_eq_mul]; ring
  | succ d ih =>
    intro q hq; rcases lt_or_eq_of_le hq with hlt | heq
    · exact ih (Nat.le_of_succ_le hd) q (Nat.lt_succ_iff.mp hlt)
    · let T' := T ℝ ((d + 1 : ℕ) : ℤ); let c : ℝ := q.leadingCoeff / T'.leadingCoeff
      let r : ℝ[X] := q - Polynomial.C c * T'
      have hT_deg : T'.natDegree = d + 1 := by rw [natDegree_T, Int.natAbs_natCast]
      have hT_lc : T'.leadingCoeff ≠ 0 := by rw [leadingCoeff_T, Int.natAbs_natCast]; positivity
      have hr_deg : r.natDegree ≤ d := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by
        simp only [r, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi) with rfl | hgt
        · rw [show q.coeff (d + 1) = q.leadingCoeff from heq ▸ Polynomial.coeff_natDegree,
            show T'.coeff (d + 1) = T'.leadingCoeff from hT_deg ▸ Polynomial.coeff_natDegree,
            div_mul_cancel₀ _ hT_lc, sub_self]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (heq ▸ hgt),
            Polynomial.coeff_eq_zero_of_natDegree_lt (hT_deg ▸ hgt), mul_zero, sub_zero]
      rw [show q = r + Polynomial.C c * T' by dsimp [r]; ring]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, mul_add,
        Finset.sum_add_distrib, show ∀ k : Fin (n + 1),
          fejerWeight (n + 1) k * (c * T'.eval (chebyshevZeroNode n k)) =
            c * (fejerWeight (n + 1) k * T'.eval (chebyshevZeroNode n k)) from fun _ ↦ by ring,
        ← Finset.mul_sum]
      rw [intervalIntegral.integral_add (r.continuous.intervalIntegrable _ _)
        ((T'.continuous.const_mul c).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
        ih (Nat.le_of_succ_le hd) r hr_deg, fejerWeight_eval_T_exact n hd]

/-- Shifted Fejér quadrature exactness on `(-τ, 0]` for `p.natDegree < M`. -/
theorem shiftedFejerWeight_exact {τ : ℝ} (hτ : 0 < τ) (M : ℕ) (hM : 0 < M)
    {p : ℝ[X]} (hp : p.natDegree < M) :
    ∑ k : Fin M, shiftedFejerWeight τ M k * p.eval (shiftedAugChebNodes τ M k.succ) =
      ∫ θ in (-τ)..0, p.eval θ := by
  let q : ℝ[X] := p.comp (Polynomial.C (-τ / 2) + Polynomial.C (τ / 2) * Polynomial.X)
  have haff : (Polynomial.C (-τ / 2) + Polynomial.C (τ / 2) * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (by
      simpa using (Polynomial.natDegree_C_mul_le (τ / 2) Polynomial.X).trans
        Polynomial.natDegree_X_le)
  have hq_deg : q.natDegree < M :=
    (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left _ haff)).trans_lt (by simpa using hp)
  have hq_eval : ∀ x : ℝ, q.eval x = p.eval ((τ / 2) * x + (-τ / 2)) := fun x ↦ by
    simp only [q, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]; rw [add_comm]
  have hsum : ∑ k : Fin M, shiftedFejerWeight τ M k * p.eval (shiftedAugChebNodes τ M k.succ) =
      (τ / 2) * ∑ k : Fin M, fejerWeight M k * q.eval (chebZeroNode M k) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [shiftedFejerWeight_apply, hq_eval, shiftedAugChebNodes_apply, augChebNodes_succ,
      show (τ / 2) * (chebZeroNode M k - 1) = (τ / 2) * chebZeroNode M k + (-τ / 2) by ring]
    ring
  have hhalf : τ / 2 ≠ 0 := div_ne_zero hτ.ne' two_ne_zero
  have hcov := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := 1)
    (f := fun θ : ℝ ↦ p.eval θ) hhalf (-τ / 2)
  rw [show (τ / 2) * (-1 : ℝ) + (-τ / 2) = -τ by ring,
    show (τ / 2) * 1 + (-τ / 2) = 0 by ring, smul_eq_mul] at hcov
  rw [hsum, fejerWeight_exact M hM hq_deg, intervalIntegral.integral_congr fun x _ ↦ hq_eval x,
    hcov, ← mul_assoc, mul_inv_cancel₀ hhalf, one_mul]

/-! ### Source discrepancy counterexamples on genuine carriers -/

/-- 0-based translation of the 1-indexed barycentric weight with sign `(-1)^(j.1 + 1)`. -/
def paperBaryWeight (M : ℕ) (j : Fin M) : ℝ :=
  (2 : ℝ) ^ (M - 1) / (M : ℝ) * (-1 : ℝ) ^ (j.1 + 1) *
    Real.sin ((2 * (j.1 : ℝ) + 1) * Real.pi / (2 * (M : ℝ)))

@[simp] theorem paperBaryWeight_apply (M : ℕ) (j : Fin M) :
    paperBaryWeight M j = (2 : ℝ) ^ (M - 1) / (M : ℝ) * (-1 : ℝ) ^ (j.1 + 1) *
      Real.sin ((2 * (j.1 : ℝ) + 1) * Real.pi / (2 * (M : ℝ))) := by rfl

/-- 0-based translation of the augmented barycentric weight with sign `(-1)^(j.1 + 1)`. -/
def paperAugBaryWeight (M : ℕ) (j : Fin M) : ℝ :=
  (2 : ℝ) ^ (M - 1) / (M : ℝ) * ((-1 : ℝ) ^ (j.1 + 1) / (chebZeroNode M j - 1)) *
    Real.sin ((2 * (j.1 : ℝ) + 1) * Real.pi / (2 * (M : ℝ)))

@[simp] theorem paperAugBaryWeight_apply (M : ℕ) (j : Fin M) :
    paperAugBaryWeight M j = (2 : ℝ) ^ (M - 1) / (M : ℝ) *
      ((-1 : ℝ) ^ (j.1 + 1) / (chebZeroNode M j - 1)) *
      Real.sin ((2 * (j.1 : ℝ) + 1) * Real.pi / (2 * (M : ℝ))) := by rfl

/-- Counterexample at `M = 1`, `j = 0`: `paperBaryWeight 1 0 = -1 ≠ 1`. -/
theorem erratum_wj_mismatch :
    paperBaryWeight 1 0 = -1 ∧
      Lagrange.barycentricWeight Finset.univ (chebyshevZeroNode 0) 0 = 1 ∧
      paperBaryWeight 1 0 ≠ Lagrange.barycentricWeight Finset.univ (chebyshevZeroNode 0) 0 := by
  rw [barycentricWeight_chebyshevZeroNode]
  norm_num [paperBaryWeight_apply, Real.sin_pi_div_two]

/-- At `M = 1`, `augChebNodes 1 = ![1, 0]`. -/
theorem augChebNodes_one : augChebNodes 1 = ![1, 0] := by
  ext i; fin_cases i
  · rfl
  · dsimp; rw [show (1 : Fin 2) = Fin.succ 0 by rfl, augChebNodes_succ, chebZeroNode_eq_cos]; simp

/-- Counterexample on `![1, 0]` with values `![1, 0]`: `Fin.cons 1 (paperAugBaryWeight 1)` yields
`2 / 3` at `x = 2`, whereas the interpolant evaluates to `2`. -/
theorem erratum_wj_plus_interpolant :
    Lagrange.barycentricInterpolate Finset.univ (![1, 0] : Fin 2 → ℝ)
        (Fin.cons 1 (paperAugBaryWeight 1)) (![1, 0] : Fin 2 → ℝ) 2 = 2 / 3 ∧
      (Lagrange.interpolate Finset.univ (![1, 0] : Fin 2 → ℝ) (![1, 0] : Fin 2 → ℝ)).eval 2 =
        2 ∧
      Lagrange.barycentricInterpolate Finset.univ (![1, 0] : Fin 2 → ℝ)
          (Fin.cons 1 (paperAugBaryWeight 1)) (![1, 0] : Fin 2 → ℝ) 2 ≠
        (Lagrange.interpolate Finset.univ (![1, 0] : Fin 2 → ℝ)
          (![1, 0] : Fin 2 → ℝ)).eval 2 := by
  have hw1 : paperAugBaryWeight 1 0 = 1 := by simp [paperAugBaryWeight_apply, chebZeroNode_eq_cos]
  have hne : ∀ j ∈ (Finset.univ : Finset (Fin 2)), (2 : ℝ) ≠ (![1, 0] : Fin 2 → ℝ) j :=
    fun j _ ↦ by fin_cases j <;> norm_num
  have hbary : Lagrange.barycentricInterpolate Finset.univ (![1, 0] : Fin 2 → ℝ)
      (Fin.cons 1 (paperAugBaryWeight 1)) (![1, 0] : Fin 2 → ℝ) 2 = 2 / 3 := by
    rw [Lagrange.barycentricInterpolate_apply, Fin.sum_univ_two,
      Lagrange.barycentricBasis_of_forall_ne _ 0 hne,
      Lagrange.barycentricBasis_of_forall_ne _ 1 hne, Fin.sum_univ_two,
      show (1 : Fin 2) = Fin.succ 0 by rfl, Fin.cons_zero, Fin.cons_succ, hw1]
    simp only [Fin.isValue, Matrix.cons_val_zero]; norm_num
  have hinterp : (Lagrange.interpolate Finset.univ (![1, 0] : Fin 2 → ℝ)
      (![1, 0] : Fin 2 → ℝ)).eval 2 = 2 := by
    have hinj : Function.Injective (![1, 0] : Fin 2 → ℝ) := fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> simp_all
    rw [← Lagrange.eq_interpolate_of_eval_eq (![1, 0] : Fin 2 → ℝ) hinj.injOn (f := Polynomial.X)
      (by simp) fun i _ ↦ by fin_cases i <;> simp, Polynomial.eval_X]
  exact ⟨hbary, hinterp, by rw [hbary, hinterp]; norm_num⟩

/-- Fejér weight formula evaluated with angle `(2k + 1)π / M` (missing the factor `2`). -/
def paperFejerWeight (M : ℕ) (k : Fin M) : ℝ :=
  (2 / (M : ℝ)) * (1 - 2 * ∑ j ∈ Finset.Icc 1 (M / 2),
    Real.cos (2 * (j : ℝ) * ((2 * (k.1 : ℝ) + 1) * Real.pi / (M : ℝ))) /
      (4 * (j : ℝ) ^ 2 - 1))

@[simp] theorem paperFejerWeight_apply (M : ℕ) (k : Fin M) :
    paperFejerWeight M k = (2 / (M : ℝ)) * (1 - 2 * ∑ j ∈ Finset.Icc 1 (M / 2),
      Real.cos (2 * (j : ℝ) * ((2 * (k.1 : ℝ) + 1) * Real.pi / (M : ℝ))) /
        (4 * (j : ℝ) ^ 2 - 1)) := by rfl

/-- Counterexample at `M = 3`: `paperFejerWeight 3` integrates `x ^ 2` to `4 / 3 ≠ 2 / 3`. -/
theorem erratum_fejer_quadrature :
    (∑ k : Fin 3, paperFejerWeight 3 k * (chebyshevZeroNode 2 k) ^ 2 = 4 / 3) ∧
      (∫ x in (-1 : ℝ)..1, (x : ℝ) ^ 2 = 2 / 3) ∧
      (∑ k : Fin 3, paperFejerWeight 3 k * (chebyshevZeroNode 2 k) ^ 2 ≠
        ∫ x in (-1 : ℝ)..1, (x : ℝ) ^ 2) := by
  have hIcc : Finset.Icc 1 (3 / 2) = {1} := by decide
  have hw0 : paperFejerWeight 3 0 = 8 / 9 := by
    rw [paperFejerWeight_apply, hIcc, Finset.sum_singleton]; simp only [Fin.val_zero, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, show 2 * (1 : ℝ) * ((2 * 0 + 1) * Real.pi / 3) =
        Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  have hw1 : paperFejerWeight 3 1 = 2 / 9 := by
    rw [paperFejerWeight_apply, hIcc, Finset.sum_singleton]; simp only [Fin.val_one, Nat.cast_one,
      Nat.cast_ofNat, show 2 * (1 : ℝ) * ((2 * 1 + 1) * Real.pi / 3) = 2 * Real.pi by ring,
      Real.cos_two_pi]; norm_num
  have hw2 : paperFejerWeight 3 2 = 8 / 9 := by
    rw [paperFejerWeight_apply, hIcc, Finset.sum_singleton]; simp only [Fin.val_two, Nat.cast_one,
      Nat.cast_ofNat, show 2 * (1 : ℝ) * ((2 * 2 + 1) * Real.pi / 3) =
        Real.pi / 3 + Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_add_pi,
      Real.cos_pi_div_three]; norm_num
  have hx0 : (chebyshevZeroNode 2 0) ^ 2 = 3 / 4 := by
    rw [chebyshevZeroNode_def]; simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_ofNat,
      show (2 * (0 : ℝ) + 1) * Real.pi / (2 * (2 + 1 : ℝ)) = Real.pi / 6 by ring,
      Real.cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hx1 : (chebyshevZeroNode 2 1) ^ 2 = 0 := by
    rw [chebyshevZeroNode_def]; simp only [Fin.val_one, Nat.cast_one, Nat.cast_ofNat,
      show (2 * 1 + 1) * Real.pi / (2 * (2 + 1 : ℝ)) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    norm_num
  have hx2 : (chebyshevZeroNode 2 2) ^ 2 = 3 / 4 := by
    rw [chebyshevZeroNode_def]; simp only [Fin.val_two, Nat.cast_ofNat,
      show (2 * 2 + 1) * Real.pi / (2 * (2 + 1 : ℝ)) = Real.pi - Real.pi / 6 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_six, neg_sq, div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hsum : ∑ k : Fin 3, paperFejerWeight 3 k * (chebyshevZeroNode 2 k) ^ 2 = 4 / 3 := by
    rw [Fin.sum_univ_three, hw0, hw1, hw2, hx0, hx1, hx2]; norm_num
  have hint : ∫ x in (-1 : ℝ)..1, (x : ℝ) ^ 2 = 2 / 3 := by rw [integral_pow]; norm_num
  exact ⟨hsum, hint, by rw [hsum, hint]; norm_num⟩

private lemma one_add_sq_div_two_le_cosh_half {x : ℝ} (hx : 0 ≤ x) :
    1 + x ^ 2 / 2 ≤ (Real.exp x + Real.exp (-x)) / 2 := by
  let g : ℝ → ℝ := fun t ↦ (Real.exp t - Real.exp (-t)) / 2 - t
  let f : ℝ → ℝ := fun t ↦ (Real.exp t + Real.exp (-t)) / 2 - (1 + t ^ 2 / 2)
  have hg_d : ∀ t : ℝ, HasDerivAt g ((Real.exp t + Real.exp (-t)) / 2 - 1) t := fun t ↦
    ((((Real.hasDerivAt_exp t).sub (by simpa using (hasDerivAt_neg t).exp)).div_const 2).sub
      (hasDerivAt_id t)).congr_deriv (by ring)
  have hf_d : ∀ t : ℝ, HasDerivAt f (g t) t := fun t ↦
    ((((Real.hasDerivAt_exp t).add (by simpa using (hasDerivAt_neg t).exp)).div_const 2).sub
      (((hasDerivAt_pow 2 t).div_const 2).const_add 1)).congr_deriv (by dsimp [g]; ring)
  have hg_m : Monotone g := monotone_of_deriv_nonneg (fun t ↦ (hg_d t).differentiableAt)
    fun t ↦ by rw [(hg_d t).deriv]; linarith [Real.add_one_le_exp t, Real.add_one_le_exp (-t)]
  have hf_m : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ ↦ (hf_d t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hf_d t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
      rw [(hf_d t).deriv, ← show g 0 = 0 by simp [g]]; exact hg_m (interior_subset ht)
  have hle := hf_m (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
  rw [show f 0 = 0 by simp [f]] at hle; dsimp [f] at hle; linarith

/-- Verification that both remainder-bound expressions equal `τ ^ 2 * 10 / 2` for `M = 2`,
`τ = 1 / 1000`, `lam = 10`, and `η(s) = exp (lam * s)`. -/
theorem erratum_bound_modulus_claimed_bounds :
    let τ : ℝ := 1 / 1000
    let lam : ℂ := 10
    let η : ℝ → ℂ := fun s ↦ Complex.exp (lam * (s : ℂ))
    (∀ s ∈ Set.Icc (-τ) 0, ‖deriv η s‖ ≤ (10 : ℝ)) ∧ ‖deriv η 0‖ = 10 ∧
      τ ^ 2 * ‖lam‖ ^ (2 - 1) * max (Real.exp (-τ * lam.re)) 1 / (Nat.factorial 2 : ℝ) =
        τ ^ 2 * (10 : ℝ) / 2 := by
  intro τ lam η
  have hlam : ‖lam‖ = 10 := by
    rw [show lam = ((10 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hnorm : ∀ s : ℝ, ‖deriv η s‖ = 10 * Real.exp (10 * s) := fun s ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ lam * (t : ℂ)) lam s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul lam
    rw [show deriv η s = Complex.exp (lam * (s : ℂ)) * lam from h1.cexp.deriv, norm_mul, hlam,
      show lam * (s : ℂ) = ((10 * s : ℝ) : ℂ) by dsimp [lam]; push_cast; ring,
      Complex.norm_exp_ofReal]; ring
  refine ⟨fun s hs ↦ ?_, by simp [hnorm 0], ?_⟩
  · rw [hnorm s]; linarith [Real.exp_le_one_iff.mpr (by linarith [hs.2] : 10 * s ≤ 0)]
  · rw [hlam, max_eq_right (Real.exp_le_one_iff.mpr (by dsimp [τ, lam]; norm_num))]; norm_num

/-- Counterexample for `M = 2`, `τ = 1 / 1000`, `λ = 10`, `θ = -τ / 2`, `η(s) = exp (λ s)`:
the interpolation error at `θ` strictly exceeds `τ ^ 2 * 10 / 2`. -/
theorem erratum_bound_modulus_counterexample :
    let τ : ℝ := 1 / 1000
    let lam : ℂ := 10
    let θ : ℝ := -τ / 2
    let ξ : Fin 2 → ℝ := affineChebyshevZeroNode (-τ) 0 1
    let η : ℝ → ℂ := fun s ↦ Complex.exp (lam * (s : ℂ))
    τ ^ 2 * (10 : ℝ) / 2 < ‖η θ - Lagrange.nodalReconstruct ξ (fun j ↦ η (ξ j)) θ‖ := by
  intro τ lam θ ξ η
  have hξ0 : ξ 0 = -τ / 2 + τ * Real.sqrt 2 / 4 := by
    rw [show ξ 0 = affineChebyshevZeroNode (-τ) 0 1 0 from rfl, affineChebyshevZeroNode_def,
      chebyshevZeroNode_def]; simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_one,
      show (2 * (0 : ℝ) + 1) * Real.pi / (2 * (1 + 1 : ℝ)) = Real.pi / 4 by ring,
      Real.cos_pi_div_four]; ring
  have hξ1 : ξ 1 = -τ / 2 - τ * Real.sqrt 2 / 4 := by
    rw [show ξ 1 = affineChebyshevZeroNode (-τ) 0 1 1 from rfl, affineChebyshevZeroNode_def,
      chebyshevZeroNode_def]; simp only [Fin.val_one, Nat.cast_one,
      show (2 * 1 + 1) * Real.pi / (2 * (1 + 1 : ℝ)) = Real.pi - Real.pi / 4 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_four]; ring
  have hτ_ne : τ ≠ 0 := by dsimp [τ]; norm_num
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hbas0 : (Lagrange.basis Finset.univ ξ 0).eval θ = 1 / 2 := by
    simp only [Lagrange.basis, Lagrange.basisDivisor,
      show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide, Finset.prod_singleton,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
      show θ - ξ 1 = τ * Real.sqrt 2 / 4 by rw [hξ1]; dsimp [θ]; ring,
      show ξ 0 - ξ 1 = τ * Real.sqrt 2 / 2 by rw [hξ0, hξ1]; ring]
    field_simp [hτ_ne, hsqrt_ne]; ring
  have hbas1 : (Lagrange.basis Finset.univ ξ 1).eval θ = 1 / 2 := by
    simp only [Lagrange.basis, Lagrange.basisDivisor,
      show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide, Finset.prod_singleton,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
      show θ - ξ 0 = -(τ * Real.sqrt 2 / 4) by rw [hξ0]; dsimp [θ]; ring,
      show ξ 1 - ξ 0 = -(τ * Real.sqrt 2 / 2) by rw [hξ0, hξ1]; ring]
    field_simp [hτ_ne, hsqrt_ne]; ring
  let δ : ℝ := Real.sqrt 2 / 400
  have hη_real : ∀ s : ℝ, η s = ((Real.exp (10 * s) : ℝ) : ℂ) := fun s ↦ by
    dsimp [η, lam]
    rw [show (10 : ℂ) * (s : ℂ) = ((10 * s : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_exp]
  have hrecon : Lagrange.nodalReconstruct ξ (fun j ↦ η (ξ j)) θ =
      (((Real.exp (-1 / 200) * ((Real.exp δ + Real.exp (-δ)) / 2) : ℝ)) : ℂ) := by
    rw [Lagrange.nodalReconstruct_apply, Fin.sum_univ_two, hbas0, hbas1, hη_real, hη_real,
      show 10 * ξ 0 = -1 / 200 + δ by rw [hξ0]; dsimp [τ, δ]; ring,
      show 10 * ξ 1 = -1 / 200 - δ by rw [hξ1]; dsimp [τ, δ]; ring,
      Real.exp_add, sub_eq_add_neg, Real.exp_add]; simp only [Complex.real_smul]; push_cast; ring
  have hdiff_norm : ‖η θ - Lagrange.nodalReconstruct ξ (fun j ↦ η (ξ j)) θ‖ =
      Real.exp (-1 / 200) * ((Real.exp δ + Real.exp (-δ)) / 2 - 1) := by
    rw [hη_real θ, hrecon, show 10 * θ = -1 / 200 by dsimp [θ, τ]; ring, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs,
      show Real.exp (-1 / 200) - Real.exp (-1 / 200) * ((Real.exp δ + Real.exp (-δ)) / 2) =
        -(Real.exp (-1 / 200) * ((Real.exp δ + Real.exp (-δ)) / 2 - 1)) by ring,
      abs_neg, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (by
        linarith [one_add_sq_div_two_le_cosh_half (by dsimp [δ]; positivity : 0 ≤ δ),
          sq_nonneg δ]))]
  have hcosh_lb : (1 : ℝ) / 160000 ≤ (Real.exp δ + Real.exp (-δ)) / 2 - 1 := by
    have hδsq : δ ^ 2 / 2 = 1 / 160000 := by
      dsimp [δ]; rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
    linarith [one_add_sq_div_two_le_cosh_half (by dsimp [δ]; positivity : 0 ≤ δ)]
  rw [hdiff_norm]
  exact (show τ ^ 2 * (10 : ℝ) / 2 < (199 : ℝ) / 200 * (1 / 160000) by dsimp [τ]; norm_num).trans_le
    (mul_le_mul (by linarith [Real.add_one_le_exp (-1 / 200)]) hcosh_lb (by norm_num)
      (Real.exp_pos _).le)

end Papers.arxiv_2012_05364
