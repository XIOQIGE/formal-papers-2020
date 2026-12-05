module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Snowball, Sheehan Olver, "Sparse
   spectral methods for partial differential equations on spherical caps", arXiv:2012.11493,
   https://arxiv.org/abs/2012.11493. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.SphereLaplacian
public import Papers.arxiv_2012_11493.SphericalCapOP

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.ComputeDegree
import TauCeti.Analysis.MvPolynomial.Laplacian

/-!
# Spherical-Cap Laplace–Beltrami Formulas, Coordinate Derivatives, and Lemma 3

Analytic differential identities for Section 3 of Snowball & Olver (`arXiv:2012.11493`):
1. Intrinsic Riemannian Laplace–Beltrami formulas (`\label{eqn:oplaplacian}`,
   `\label{eqn:woplaplacian}`) on `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` via
   `TauCeti.Manifold.laplaceBeltrami (𝓡 2)` and `TauCeti.laplaceBeltrami_comp_coe_sphere`.
2. Spherical-coordinate partial derivatives ($\partial_\theta$ and $\rho\partial_\varphi$).
3. Sturm–Liouville integration by parts, Lemma 3 (`\label{lemma:Rsecondderivative}`), and radial
   inner-product bandwidth criteria for sparse differential/conversion operators.

## Source correspondence

`spherical-caps.tex` (`arXiv:2012.11493`):
Lemma `\label{lemma:Rsecondderivative}` (lines 602–633), proof formulas (lines 638–682),
and equations `\label{eqn:oplaplacian}` & `\label{eqn:woplaplacian}` (lines 690–702).

## Formalization notes

In the weighted spherical Laplacian identity (`spherical-caps.tex:699`), the $a(a - 1)$ term writes
$w_R^{(a - 2, k + 1)}(z)$ instead of $w_R^{(a - 2, k + 2)}(z) = (z - \alpha)^{a - 2}\rho(z)^{k + 2}$
(matching line 735); `laplaceBeltrami_weight_ge_two_mul_capFunQ` proves the repaired identity under
standard Lean axioms, and `Errata.lean` provides a counterexample to the literal exponent.
-/

@[expose] public section

open Finset MeasureTheory Polynomial Set
open scoped ContDiff Laplacian Manifold Polynomial Real

namespace Papers.arxiv_2012_11493

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "ΔS" => TauCeti.Manifold.laplaceBeltrami (𝓡 2)
local notation "Rp(" α ", " a ", " k ")" => polyR α a ((2 * k : ℕ) : ℝ)

/-! ### 1D polynomial differential operators and algebraic identities -/

/-- 1D Sturm–Liouville operator $L_k g(z) = (1 - z^2) g'' - 2(k+1) z g' - k(k+1) g$. -/
noncomputable def sturmLiouvillePoly (k : ℕ) (g : ℝ[X]) : ℝ[X] :=
  (1 - X ^ 2) * g.derivative.derivative -
    C (2 * ((k + 1 : ℕ) : ℝ)) * X * g.derivative - C (((k * (k + 1) : ℕ) : ℝ)) * g

theorem sturmLiouvillePoly_def (k : ℕ) (g : ℝ[X]) :
    sturmLiouvillePoly k g =
      (1 - X ^ 2) * g.derivative.derivative -
        C (2 * ((k + 1 : ℕ) : ℝ)) * X * g.derivative - C (((k * (k + 1) : ℕ) : ℝ)) * g := rfl

/-- 1D polynomial operator $D_{\varphi, k} p(z) = k z p(z) - (1 - z^2) p'(z)$. -/
noncomputable def dPhiPoly (k : ℕ) (p : ℝ[X]) : ℝ[X] :=
  C (k : ℝ) * X * p - (1 - X ^ 2) * p.derivative

theorem dPhiPoly_def (k : ℕ) (p : ℝ[X]) :
    dPhiPoly k p = C (k : ℝ) * X * p - (1 - X ^ 2) * p.derivative := rfl

/-- 1D operator for $\rho \partial_\varphi((z - \alpha)^a \cdot)$ divided by $(z-\alpha)^{a-1}$. -/
noncomputable def wPhiPoly (α : ℝ) (a k : ℕ) (p : ℝ[X]) : ℝ[X] :=
  C (k : ℝ) * X * (X - C α) * p - (1 - X ^ 2) * (C (a : ℝ) * p + (X - C α) * p.derivative)

theorem wPhiPoly_def (α : ℝ) (a k : ℕ) (p : ℝ[X]) :
    wPhiPoly α a k p =
      C (k : ℝ) * X * (X - C α) * p -
        (1 - X ^ 2) * (C (a : ℝ) * p + (X - C α) * p.derivative) := rfl

/-- Core polynomial factor of $L_k((z - \alpha)^a p)$ after dividing by $(z - \alpha)^{a - 2}$. -/
noncomputable def weightedLaplaceCorePoly (α : ℝ) (a k : ℕ) (p : ℝ[X]) : ℝ[X] :=
  p * (-C (((k * (k + 1) : ℕ) : ℝ)) * (X - C α) ^ 2 -
        C (2 * (a : ℝ) * ((k + 1 : ℕ) : ℝ)) * X * (X - C α) +
        C ((a : ℝ) * ((a : ℝ) - 1)) * (1 - X ^ 2)) +
    p.derivative * (-C (2 * ((k + 1 : ℕ) : ℝ)) * X * (X - C α) ^ 2 +
        C (2 * (a : ℝ)) * (X - C α) * (1 - X ^ 2)) +
    p.derivative.derivative * ((X - C α) ^ 2 * (1 - X ^ 2))

/-- Polynomial factor of $L_k((z - \alpha)^a p)$ after dividing by $(z - \alpha)^{a-\tilde a}$. -/
noncomputable def weightedLaplacePoly (α : ℝ) (a aTilde k : ℕ) (p : ℝ[X]) : ℝ[X] :=
  (X - C α) ^ (aTilde - 2) * weightedLaplaceCorePoly α a k p

/-- Polynomial factor appearing in Lemma 3 (`\label{lemma:Rsecondderivative}`). -/
noncomputable def lemma3Poly (α a : ℝ) (k : ℕ) (p : ℝ[X]) : ℝ[X] :=
  (X - C α) * (1 - X ^ 2) * p.derivative.derivative +
    (C (a + 1) * (1 - X ^ 2) - C (2 * ((k + 1 : ℕ) : ℝ)) * X * (X - C α)) * p.derivative

/-- Adjoint polynomial operator of weighted integration by parts against
$(z - \alpha)^{s+1}(1 - z^2)^{k+1}$. -/
noncomputable def ibpAdjPoly (α s : ℝ) (k : ℕ) (q : ℝ[X]) : ℝ[X] :=
  (X - C α) * (1 - X ^ 2) * q.derivative + C (s + 1) * (1 - X ^ 2) * q -
    C (2 * ((k + 1 : ℕ) : ℝ)) * X * (X - C α) * q

theorem ibpAdjPoly_def (α s : ℝ) (k : ℕ) (q : ℝ[X]) :
    ibpAdjPoly α s k q =
      (X - C α) * (1 - X ^ 2) * q.derivative + C (s + 1) * (1 - X ^ 2) * q -
        C (2 * ((k + 1 : ℕ) : ℝ)) * X * (X - C α) * q := rfl

theorem eval_sturmLiouvillePoly (k : ℕ) (g : ℝ[X]) (z : ℝ) :
    (sturmLiouvillePoly k g).eval z = (1 - z ^ 2) * g.derivative.derivative.eval z -
      2 * ((k : ℝ) + 1) * z * g.derivative.eval z - (k : ℝ) * ((k : ℝ) + 1) * g.eval z := by
  simp only [sturmLiouvillePoly, eval_sub, eval_mul, eval_one, eval_pow, eval_X, eval_C]
  push_cast; ring

theorem eval_dPhiPoly (k : ℕ) (p : ℝ[X]) (z : ℝ) :
    (dPhiPoly k p).eval z = (k : ℝ) * z * p.eval z - (1 - z ^ 2) * p.derivative.eval z := by
  simp [dPhiPoly]

theorem eval_wPhiPoly (α : ℝ) (a k : ℕ) (p : ℝ[X]) (z : ℝ) :
    (wPhiPoly α a k p).eval z = (k : ℝ) * z * (z - α) * p.eval z -
      (1 - z ^ 2) * ((a : ℝ) * p.eval z + (z - α) * p.derivative.eval z) := by
  simp [wPhiPoly]

private lemma derivative_sub_C_pow (α : ℝ) (m : ℕ) :
    derivative ((X - C α : ℝ[X]) ^ (m + 1)) = C ((m + 1 : ℕ) : ℝ) * (X - C α) ^ m := by
  rw [derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one,
    Nat.add_sub_cancel, C_eq_natCast]

theorem dPhiPoly_mul_sub_pow (α : ℝ) {a : ℕ} (ha : 1 ≤ a) (k : ℕ) (p : ℝ[X]) :
    dPhiPoly k ((X - C α) ^ a * p) = (X - C α) ^ (a - 1) * wPhiPoly α a k p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ha
  rw [dPhiPoly, derivative_mul, derivative_sub_C_pow, wPhiPoly, Nat.add_sub_cancel, pow_succ]; ring

theorem sturmLiouvillePoly_mul_sub_one (α : ℝ) (k : ℕ) (p : ℝ[X]) :
    sturmLiouvillePoly k ((X - C α) * p) =
      p * (-C (((k * (k + 1) : ℕ) : ℝ)) * (X - C α) - C (2 * ((k + 1 : ℕ) : ℝ)) * X) +
        lemma3Poly α 1 k p := by
  have hd1 : derivative ((X - C α) * p) = p + (X - C α) * p.derivative := by
    rw [derivative_mul]; simp
  have hd2 : derivative (derivative ((X - C α) * p)) =
      C (2 : ℝ) * p.derivative + (X - C α) * p.derivative.derivative := by
    rw [hd1, derivative_add, derivative_mul]; simp [map_ofNat]; ring
  rw [sturmLiouvillePoly, hd2, hd1, lemma3Poly, show C ((1 : ℝ) + 1) = C (2 : ℝ) by norm_num]; ring

theorem sturmLiouvillePoly_mul_sub_pow_ge_two (α : ℝ) {a : ℕ} (ha : 2 ≤ a) (k : ℕ) (p : ℝ[X]) :
    sturmLiouvillePoly k ((X - C α) ^ a * p) =
      (X - C α) ^ (a - 2) * weightedLaplaceCorePoly α a k p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ha
  have hd1 : derivative ((X - C α) ^ (m + 2) * p) =
      C ((m + 2 : ℕ) : ℝ) * (X - C α) ^ (m + 1) * p + (X - C α) ^ (m + 2) * p.derivative := by
    rw [derivative_mul, derivative_sub_C_pow]
  have hd2 : derivative (derivative ((X - C α) ^ (m + 2) * p)) =
      C (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1)) * (X - C α) ^ m * p +
        C (2 * ((m + 2 : ℕ) : ℝ)) * (X - C α) ^ (m + 1) * p.derivative +
        (X - C α) ^ (m + 2) * p.derivative.derivative := by
    rw [hd1, derivative_add, derivative_mul, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_sub_C_pow, derivative_mul, derivative_sub_C_pow]
    simp only [map_mul, map_sub, map_one, map_ofNat, C_eq_natCast]; push_cast; ring
  rw [sturmLiouvillePoly, hd2, hd1, weightedLaplaceCorePoly, Nat.add_sub_cancel,
    pow_add (X - C α) m 2, pow_succ (X - C α) m]; simp only [map_mul, map_ofNat]; ring

theorem sturmLiouvillePoly_mul_sub_pow_eq_weightedLaplacePoly (α : ℝ) {a aTilde : ℕ}
    (haTilde : 2 ≤ aTilde) (hle : aTilde ≤ a) (k : ℕ) (p : ℝ[X]) :
    sturmLiouvillePoly k ((X - C α) ^ a * p) =
      (X - C α) ^ (a - aTilde) * weightedLaplacePoly α a aTilde k p := by
  rw [sturmLiouvillePoly_mul_sub_pow_ge_two α (haTilde.trans hle) k p, weightedLaplacePoly,
    ← mul_assoc, ← pow_add, show a - aTilde + (aTilde - 2) = a - 2 by omega]

/-- Algebraic identity connecting `dPhiPoly` twice and `sturmLiouvillePoly` (§3.1). -/
theorem dPhiPoly_dPhiPoly_sub_sq (k : ℕ) (g : ℝ[X]) :
    dPhiPoly k (dPhiPoly k g) - C ((k : ℝ) ^ 2) * g = (1 - X ^ 2) * sturmLiouvillePoly k g := by
  have hd : derivative (dPhiPoly k g) =
      C (k : ℝ) * g + C ((k : ℝ) + 2) * X * g.derivative -
        (1 - X ^ 2) * g.derivative.derivative := by
    rw [dPhiPoly, derivative_sub, derivative_mul, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_X, mul_one, derivative_mul, derivative_sub, derivative_one, derivative_pow,
      derivative_X, mul_one, zero_sub]; simp only [map_add, map_ofNat, Nat.cast_ofNat]; ring
  rw [dPhiPoly, hd, dPhiPoly, sturmLiouvillePoly]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, map_mul, map_add, map_one, map_ofNat,
    map_pow]; ring

/-! ### Degree bounds for 1D polynomial differential operators -/

private lemma natDegree_mul_deriv_le (q p : ℝ[X]) {d : ℕ} (hq : q.natDegree ≤ d) :
    (q * p.derivative).natDegree ≤ d + p.natDegree - 1 := by
  by_cases hlt : p.natDegree < 1
  · obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp (by omega : p.natDegree = 0); simp
  · exact (natDegree_mul_le.trans (add_le_add hq (natDegree_derivative_le p))).trans (by omega)

private lemma natDegree_mul_deriv2_le (q p : ℝ[X]) {d : ℕ} (hq : q.natDegree ≤ d) :
    (q * p.derivative.derivative).natDegree ≤ d + p.natDegree - 2 := by
  by_cases hlt : p.natDegree < 2
  · obtain ⟨c, hc⟩ := natDegree_eq_zero.mp (show p.derivative.natDegree = 0 by
      have := natDegree_derivative_le p; omega)
    rw [← hc, derivative_C, mul_zero]; simp
  · have h2 : p.derivative.derivative.natDegree ≤ p.natDegree - 2 := by
      have := natDegree_derivative_le p; have := natDegree_derivative_le p.derivative; omega
    exact (natDegree_mul_le.trans (add_le_add hq h2)).trans (by omega)

private lemma natDegree_mul_X_sub_C_pow_cancel (α : ℝ) (r : ℕ) (q : ℝ[X]) {B : ℕ}
    (h : ((X - C α) ^ r * q).natDegree ≤ r + B) : q.natDegree ≤ B := by
  by_cases h0 : q = 0
  · simp [h0]
  · rw [((monic_X_sub_C α).pow r).natDegree_mul' h0, natDegree_pow, natDegree_X_sub_C, mul_one] at h
    omega

theorem natDegree_sturmLiouvillePoly_le (k : ℕ) (g : ℝ[X]) :
    (sturmLiouvillePoly k g).natDegree ≤ g.natDegree := by
  unfold sturmLiouvillePoly
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le
    ((natDegree_mul_deriv2_le _ g (d := 2) (by compute_degree!)).trans (by omega))
    ((natDegree_mul_deriv_le _ g (d := 1) (by compute_degree!)).trans (by omega))))
    (natDegree_C_mul_le _ _))

theorem natDegree_dPhiPoly_le (k : ℕ) (p : ℝ[X]) :
    (dPhiPoly k p).natDegree ≤ p.natDegree + 1 := by
  unfold dPhiPoly
  exact (natDegree_sub_le _ _).trans (max_le
    ((natDegree_mul_le.trans (add_le_add (d := p.natDegree)
      (by compute_degree! : (C (k : ℝ) * X : ℝ[X]).natDegree ≤ 1) le_rfl)).trans (by omega))
    ((natDegree_mul_deriv_le _ p (d := 2) (by compute_degree!)).trans (by omega)))

theorem natDegree_wPhiPoly_le (α : ℝ) {a : ℕ} (ha : 1 ≤ a) (k : ℕ) (p : ℝ[X]) :
    (wPhiPoly α a k p).natDegree ≤ p.natDegree + 2 := by
  refine natDegree_mul_X_sub_C_pow_cancel α (a - 1) _ ?_
  rw [← dPhiPoly_mul_sub_pow α ha k p]
  have hle : ((X - C α) ^ a * p).natDegree ≤ a + p.natDegree :=
    natDegree_mul_le.trans (add_le_add (by rw [natDegree_pow, natDegree_X_sub_C, mul_one]) le_rfl)
  exact (natDegree_dPhiPoly_le k _).trans (by omega)

theorem natDegree_weightedLaplacePoly_le (α : ℝ) {a aTilde : ℕ}
    (haTilde : 2 ≤ aTilde) (hle : aTilde ≤ a) (k : ℕ) (p : ℝ[X]) :
    (weightedLaplacePoly α a aTilde k p).natDegree ≤ p.natDegree + aTilde := by
  refine natDegree_mul_X_sub_C_pow_cancel α (a - aTilde) _ ?_
  rw [← sturmLiouvillePoly_mul_sub_pow_eq_weightedLaplacePoly α haTilde hle k p]
  have hle' : ((X - C α) ^ a * p).natDegree ≤ a + p.natDegree :=
    natDegree_mul_le.trans (add_le_add (by rw [natDegree_pow, natDegree_X_sub_C, mul_one]) le_rfl)
  exact (natDegree_sturmLiouvillePoly_le k _).trans (by omega)

theorem natDegree_lemma3Poly_le (α a : ℝ) (k : ℕ) (p : ℝ[X]) :
    (lemma3Poly α a k p).natDegree ≤ p.natDegree + 1 := by
  unfold lemma3Poly
  exact (natDegree_add_le _ _).trans (max_le
    ((natDegree_mul_deriv2_le _ p (d := 3) (by compute_degree!)).trans (by omega))
    ((natDegree_mul_deriv_le _ p (d := 2) (by compute_degree!)).trans (by omega)))

theorem natDegree_ibpAdjPoly_le (α s : ℝ) (k : ℕ) (p : ℝ[X]) :
    (ibpAdjPoly α s k p).natDegree ≤ p.natDegree + 2 := by
  unfold ibpAdjPoly
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
    ((natDegree_mul_deriv_le _ p (d := 3) (by compute_degree!)).trans (by omega))
    ((natDegree_mul_le.trans (add_le_add (d := p.natDegree)
      (by compute_degree! : (C (s + 1) * (1 - X ^ 2) : ℝ[X]).natDegree ≤ 2) le_rfl)).trans
        (by omega))))
    ((natDegree_mul_le.trans (add_le_add (d := p.natDegree)
      (by compute_degree! : (C (2 * ((k + 1 : ℕ) : ℝ)) * X * (X - C α) : ℝ[X]).natDegree ≤ 2)
      le_rfl)).trans (by omega)))

/-! ### Intrinsic Riemannian Laplace–Beltrami formulas on `S²` -/

private lemma pderiv_rename_castLE_of_lt (h : MvPolynomial (Fin 2) ℝ) (j : Fin 2) :
    MvPolynomial.pderiv (Fin.castLE (by decide : 2 ≤ 3) j)
        (MvPolynomial.rename (Fin.castLE (by decide : 2 ≤ 3)) h) =
      MvPolynomial.rename (Fin.castLE (by decide : 2 ≤ 3)) (MvPolynomial.pderiv j h) := by
  induction h using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ hp hq => simp [map_add, hp, hq]
  | mul_X _ l hp =>
    rw [map_mul, MvPolynomial.rename_X, Derivation.leibniz, Derivation.leibniz, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hp,
      MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
    fin_cases j <;> fin_cases l <;> simp [MvPolynomial.rename_X]

private lemma pderiv_rename_castLE_two (h : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.pderiv 2 (MvPolynomial.rename (Fin.castLE (by decide : 2 ≤ 3)) h) = 0 := by
  induction h using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ hp hq => simp [map_add, hp, hq]
  | mul_X _ l hp =>
    fin_cases l <;>
      simp [map_mul, MvPolynomial.rename_X, Derivation.leibniz, MvPolynomial.pderiv_X, hp]

/-- **Master spherical Laplace–Beltrami formula** for $F(x, y, z) = g(z) H_{k, i}(x, y)$ on all of
$\mathbb{S}^2$ (underpinnings of `\label{eqn:oplaplacian}` and `\label{eqn:woplaplacian}`):
$\Delta_{\mathbb{S}^2}(g(z) H_{k, i}(x, y)) = (L_k g)(z)\, H_{k, i}(x, y)$. -/
theorem laplaceBeltrami_polyZ_mul_circHarmHomog (g : ℝ[X]) (k : ℕ) (i : Fin 2) (p : S2) :
    ΔS ((fun x : E3 ↦ g.eval (x 2) * MvPolynomial.eval ![x 0, x 1] (circHarmHomog k i)) ∘
        Subtype.val) p =
      (sturmLiouvillePoly k g).eval ((p : E3) 2) *
        MvPolynomial.eval ![(p : E3) 0, (p : E3) 1] (circHarmHomog k i) := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  let ι2 : Fin 2 → Fin 3 := Fin.castLE (by decide : 2 ≤ 3)
  let G : MvPolynomial (Fin 3) ℝ := Polynomial.aeval (MvPolynomial.X (2 : Fin 3)) g
  let G' : MvPolynomial (Fin 3) ℝ := Polynomial.aeval (MvPolynomial.X (2 : Fin 3)) g.derivative
  let G'' : MvPolynomial (Fin 3) ℝ :=
    Polynomial.aeval (MvPolynomial.X (2 : Fin 3)) g.derivative.derivative
  let h : MvPolynomial (Fin 2) ℝ := circHarmHomog k i
  let H : MvPolynomial (Fin 3) ℝ := MvPolynomial.rename ι2 h
  let P : MvPolynomial (Fin 3) ℝ := G * H
  let F : E3 → ℝ := fun y ↦ MvPolynomial.eval y P
  have hFeq : (fun y : E3 ↦ g.eval (y 2) * MvPolynomial.eval ![y 0, y 1] h) = F := funext fun y ↦ by
    simp only [F, P, G, H, map_mul, eval_poly_aeval, MvPolynomial.eval_X, MvPolynomial.eval_rename]
    congr 1; rw [show ((y : Fin 3 → ℝ) ∘ ι2) = ![y 0, y 1] by ext j; fin_cases j <;> rfl]
  rw [hFeq]
  have hF : ContDiff ℝ 2 F :=
    (AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap P).contDiff
  rw [TauCeti.laplaceBeltrami_comp_coe_sphere (n := 2) hF.contDiffAt]
  set x : E3 := (p : E3); set c : ℝ := MvPolynomial.eval ![x 0, x 1] h
  have hΔ : Δ F x = g.derivative.derivative.eval (x 2) * c := by
    rw [MvPolynomial.laplacian_eval_euclidean P, MvPolynomial.laplacian_apply, Fin.sum_univ_three]
    have hxy : ∀ j : Fin 2, MvPolynomial.pderiv (ι2 j) (MvPolynomial.pderiv (ι2 j) P) =
        G * MvPolynomial.rename ι2 (MvPolynomial.pderiv j (MvPolynomial.pderiv j h)) := fun j ↦ by
      have hGj : MvPolynomial.pderiv (ι2 j) G = 0 := by fin_cases j <;> simp [G, ι2]
      have h1 : MvPolynomial.pderiv (ι2 j) P =
          G * MvPolynomial.rename ι2 (MvPolynomial.pderiv j h) := by
        rw [show P = G * H from rfl, Derivation.leibniz, hGj, smul_zero, add_zero, smul_eq_mul]
        exact congrArg (G * ·) (pderiv_rename_castLE_of_lt h j)
      rw [h1, Derivation.leibniz, hGj, smul_zero, add_zero, smul_eq_mul]
      exact congrArg (G * ·) (pderiv_rename_castLE_of_lt _ j)
    have h22 : MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 P) = G'' * H := by
      have h2 : MvPolynomial.pderiv 2 P = G' * H := by
        rw [show P = G * H from rfl, Derivation.leibniz, pderiv_rename_castLE_two h, smul_zero,
          zero_add, show MvPolynomial.pderiv 2 G = G' by simp [G, G'], smul_eq_mul, mul_comm]
      rw [h2, Derivation.leibniz, pderiv_rename_castLE_two h, smul_zero, zero_add,
        show MvPolynomial.pderiv 2 G' = G'' by simp [G', G''], smul_eq_mul, mul_comm]
    rw [show MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 P) +
        MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 P) = 0 by
      rw [show (0 : Fin 3) = ι2 0 from rfl, show (1 : Fin 3) = ι2 1 from rfl, hxy 0, hxy 1,
        ← mul_add, ← map_add, laplacian_circHarmHomog_eq_zero k i, map_zero, mul_zero],
      zero_add, h22]
    simp only [G'', H, map_mul, eval_poly_aeval, MvPolynomial.eval_X, MvPolynomial.eval_rename, c]
    congr 1; rw [show ((x : Fin 3 → ℝ) ∘ ι2) = ![x 0, x 1] by ext j; fin_cases j <;> rfl]
  have hslice : ∀ t : ℝ, F (t • x) = g.eval (t * x 2) * t ^ k * c := fun t ↦ by
    rw [← hFeq]
    have hsm : ![t * x 0, t * x 1] = t • ![x 0, x 1] := by ext j; fin_cases j <;> simp
    simp only [PiLp.smul_apply, smul_eq_mul, hsm,
      (isHomogeneous_circHarmHomog k i).eval_smul t ![x 0, x 1], c, h]; ring
  let ψ : ℝ → ℝ := fun t ↦
    (g.derivative.eval (t * x 2) * x 2 * t ^ k + g.eval (t * x 2) * ((k : ℝ) * t ^ (k - 1))) * c
  have hgeval : ∀ (q : ℝ[X]) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ q.eval (s * x 2)) (q.derivative.eval (t * x 2) * x 2) t :=
    fun q t ↦ by
      simpa [Function.comp_def] using
        (q.hasDerivAt (t * x 2)).comp t (by simpa using (hasDerivAt_id t).mul_const (x 2))
  have hDF_eq : (fun t : ℝ ↦ fderiv ℝ F (t • x) x) = ψ := funext fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ F (s • x)) (fderiv ℝ F (t • x) x) t := by
      simpa [Function.comp_def] using
        (hF.differentiable (by norm_num) (t • x)).hasFDerivAt.comp_hasDerivAt t
          (by simpa using (hasDerivAt_id t).smul_const x)
    rw [show (fun s : ℝ ↦ F (s • x)) = fun s ↦ g.eval (s * x 2) * s ^ k * c from funext hslice]
      at h1
    exact h1.unique (((hgeval g t).fun_mul (hasDerivAt_pow k t)).mul_const c)
  have hDF1 : fderiv ℝ F x x = (g.derivative.eval (x 2) * x 2 + (k : ℝ) * g.eval (x 2)) * c := by
    have h1 := congrFun hDF_eq 1
    simp only [one_smul, ψ, one_mul, one_pow, mul_one] at h1; rw [h1]; ring
  have hDDF1 : fderiv ℝ (fderiv ℝ F) x x x =
      (g.derivative.derivative.eval (x 2) * x 2 ^ 2 + 2 * (k : ℝ) * x 2 * g.derivative.eval (x 2) +
        (k : ℝ) * ((k : ℝ) - 1) * g.eval (x 2)) * c := by
    have h1 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ F (t • x) x) (fderiv ℝ (fderiv ℝ F) x x x) 1 := by
      have hd : DifferentiableAt ℝ (fderiv ℝ F) x :=
        (hF.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      have ha : HasDerivAt (fun t : ℝ ↦ fderiv ℝ F (t • x)) (fderiv ℝ (fderiv ℝ F) x x) 1 := by
        simpa [Function.comp_def] using
          (by simpa [one_smul] using hd.hasFDerivAt :
            HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) x) ((1 : ℝ) • x)).comp_hasDerivAt 1
            (by simpa using (hasDerivAt_id (1 : ℝ)).smul_const x)
      simpa [Function.comp_def] using
        (ContinuousLinearMap.apply ℝ ℝ x).hasFDerivAt.comp_hasDerivAt 1 ha
    have hterm2 : HasDerivAt (fun s : ℝ ↦ g.eval (s * x 2) * ((k : ℝ) * s ^ (k - 1)))
        (g.derivative.eval (x 2) * x 2 * (k : ℝ) + g.eval (x 2) * ((k : ℝ) * ((k : ℝ) - 1))) 1 := by
      cases k with
      | zero => simpa using hasDerivAt_const (1 : ℝ) (0 : ℝ)
      | succ m =>
        rw [show (fun s : ℝ ↦ g.eval (s * x 2) * (((m + 1 : ℕ) : ℝ) * s ^ (m + 1 - 1))) =
            fun s ↦ g.eval (s * x 2) * (((m + 1 : ℕ) : ℝ) * s ^ m) from rfl]
        convert (hgeval g 1).fun_mul
          ((hasDerivAt_pow m (1 : ℝ)).const_mul ((m + 1 : ℕ) : ℝ)) using 1
        simp only [one_mul, one_pow, mul_one, Nat.cast_add, Nat.cast_one]; ring
    have h2 : HasDerivAt ψ
        ((g.derivative.derivative.eval (x 2) * x 2 ^ 2 +
          2 * (k : ℝ) * x 2 * g.derivative.eval (x 2) +
          (k : ℝ) * ((k : ℝ) - 1) * g.eval (x 2)) * c) 1 := by
      convert (((hgeval g.derivative 1).mul_const (x 2)).fun_mul
        (hasDerivAt_pow k (1 : ℝ)) |>.fun_add hterm2).mul_const c using 1
      simp only [one_mul, one_pow, mul_one]; ring
    rw [hDF_eq] at h1; exact h1.unique h2
  rw [hΔ, hDF1, hDDF1, eval_sturmLiouvillePoly]; ring

/-- **Spherical Laplace–Beltrami on `capFunQ` (`\label{eqn:oplaplacian}`)** on $\mathbb{S}^2$. -/
theorem laplaceBeltrami_capFunQ (α a : ℝ) (n k : ℕ) (i : Fin 2) (p : S2) :
    ΔS (capFunQ α a n k i ∘ Subtype.val) p =
      (sturmLiouvillePoly k (Rp(α, a, k) (n - k))).eval ((p : E3) 2) *
        MvPolynomial.eval ![(p : E3) 0, (p : E3) 1] (circHarmHomog k i) := by
  rw [show capFunQ α a n k i = fun x : E3 ↦
      (Rp(α, a, k) (n - k)).eval (x 2) * MvPolynomial.eval ![x 0, x 1] (circHarmHomog k i) from
      funext fun x ↦ eval_capPolyOfR _ n k i x]
  exact laplaceBeltrami_polyZ_mul_circHarmHomog _ k i p

/-- **Spherical Laplace–Beltrami on weighted `capFunQ` (`\label{eqn:woplaplacian}`)** for
$a \in \mathbb{N}$ on $\mathbb{S}^2$. -/
theorem laplaceBeltrami_weight_mul_capFunQ (α : ℝ) (a n k : ℕ) (i : Fin 2) (p : S2) :
    ΔS ((fun x : E3 ↦ (x 2 - α) ^ a * capFunQ α (a : ℝ) n k i x) ∘ Subtype.val) p =
      (sturmLiouvillePoly k ((X - C α) ^ a * Rp(α, (a : ℝ), k) (n - k))).eval ((p : E3) 2) *
        MvPolynomial.eval ![(p : E3) 0, (p : E3) 1] (circHarmHomog k i) := by
  rw [show (fun x : E3 ↦ (x 2 - α) ^ a * capFunQ α (a : ℝ) n k i x) =
      fun x : E3 ↦ ((X - C α) ^ a * Rp(α, (a : ℝ), k) (n - k)).eval (x 2) *
        MvPolynomial.eval ![x 0, x 1] (circHarmHomog k i) from funext fun x ↦ by
          rw [capFunQ_def, capPolyQ_def, eval_capPolyOfR]; simp [mul_assoc]]
  exact laplaceBeltrami_polyZ_mul_circHarmHomog _ k i p

/-- Explicit form of `\label{eqn:woplaplacian}` for $a = 1$. -/
theorem laplaceBeltrami_weight_one_mul_capFunQ (α : ℝ) (n k : ℕ) (i : Fin 2) (p : S2) :
    ΔS ((fun x : E3 ↦ (x 2 - α) * capFunQ α 1 n k i x) ∘ Subtype.val) p =
      ((Rp(α, 1, k) (n - k) *
            (-C (((k * (k + 1) : ℕ) : ℝ)) * (X - C α) - C (2 * ((k + 1 : ℕ) : ℝ)) * X) +
          lemma3Poly α 1 k (Rp(α, 1, k) (n - k))).eval ((p : E3) 2)) *
        MvPolynomial.eval ![(p : E3) 0, (p : E3) 1] (circHarmHomog k i) := by
  simpa only [pow_one, Nat.cast_one, sturmLiouvillePoly_mul_sub_one] using
    laplaceBeltrami_weight_mul_capFunQ α 1 n k i p

/-- Explicit factored form of `\label{eqn:woplaplacian}` for $a \ge 2$. -/
theorem laplaceBeltrami_weight_ge_two_mul_capFunQ (α : ℝ) {a : ℕ} (ha : 2 ≤ a)
    (n k : ℕ) (i : Fin 2) (p : S2) :
    ΔS ((fun x : E3 ↦ (x 2 - α) ^ a * capFunQ α (a : ℝ) n k i x) ∘ Subtype.val) p =
      (((p : E3) 2 - α) ^ (a - 2) *
        (weightedLaplaceCorePoly α a k (Rp(α, (a : ℝ), k) (n - k))).eval ((p : E3) 2)) *
        MvPolynomial.eval ![(p : E3) 0, (p : E3) 1] (circHarmHomog k i) := by
  rw [laplaceBeltrami_weight_mul_capFunQ, sturmLiouvillePoly_mul_sub_pow_ge_two α ha]; simp

/-! ### Spherical-coordinate partial derivative formulas (`∂_θ` and `ρ ∂_φ`) -/

/-- Evaluation of `capFunQ` along `capParam φ θ`. -/
theorem capFunQ_capParam (α a : ℝ) (n k : ℕ) (i : Fin 2) (φ θ : ℝ) :
    capFunQ α a n k i (capParam φ θ) =
      (Rp(α, a, k) (n - k)).eval (Real.cos φ) * Real.sin φ ^ k * circHarmAngle k i θ := by
  rw [capFunQ_def, capPolyQ_def, eval_capPolyOfR, capParam_zero, capParam_one, capParam_two,
    eval_circHarmHomog_polar, mul_assoc]

/-- Azimuthal derivative $\partial_\theta Q_{n, k, i}^{(a)}$ (lines 641–648). -/
theorem hasDerivAt_theta_capFunQ (α a : ℝ) (n k : ℕ) (i : Fin 2) (φ θ : ℝ) :
    HasDerivAt (fun t ↦ capFunQ α a n k i (capParam φ t))
      (if k = 0 then 0
       else (-1 : ℝ) ^ (i.1 + 1) * (k : ℝ) * capFunQ α a n k (1 - i) (capParam φ θ)) θ := by
  rw [show (fun t ↦ capFunQ α a n k i (capParam φ t)) =
      fun t ↦ ((Rp(α, a, k) (n - k)).eval (Real.cos φ) * Real.sin φ ^ k) * circHarmAngle k i t from
      funext fun t ↦ capFunQ_capParam α a n k i φ t]
  cases k with
  | zero =>
    fin_cases i <;>
      [simpa [circHarmAngle_zero_zero] using hasDerivAt_const θ _;
       simpa [circHarmAngle_zero_one] using hasDerivAt_const θ _]
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have htrig : HasDerivAt (circHarmAngle (m + 1) i)
        ((-1 : ℝ) ^ (i.1 + 1) * ((m + 1 : ℕ) : ℝ) * circHarmAngle (m + 1) (1 - i) θ) θ := by
      fin_cases i
      · simp only [Fin.zero_eta, zero_add, pow_one, sub_zero, circHarmAngle_succ_one]
        rw [show circHarmAngle (m + 1) 0 =
            (Real.cos ∘ fun t ↦ ((m + 1 : ℕ) : ℝ) * t) from rfl]
        convert (Real.hasDerivAt_cos (((m + 1 : ℕ) : ℝ) * θ)).comp θ
          ((hasDerivAt_id θ).const_mul ((m + 1 : ℕ) : ℝ)) using 1; ring
      · simp only [Fin.mk_one, sub_self, circHarmAngle_succ_zero]
        rw [show circHarmAngle (m + 1) 1 =
            (Real.sin ∘ fun t ↦ ((m + 1 : ℕ) : ℝ) * t) from rfl]
        convert (Real.hasDerivAt_sin (((m + 1 : ℕ) : ℝ) * θ)).comp θ
          ((hasDerivAt_id θ).const_mul ((m + 1 : ℕ) : ℝ)) using 1; norm_num; ring
    convert ((hasDerivAt_const θ ((Rp(α, a, m + 1) (n - (m + 1))).eval (Real.cos φ) *
      Real.sin φ ^ (m + 1))).fun_mul htrig) using 1
    rw [zero_mul, zero_add, capFunQ_capParam]; ring

private lemma hasDerivAt_phi_poly_sin_pow (g : ℝ[X]) (k : ℕ) (i : Fin 2) (φ θ : ℝ) :
    HasDerivAt (fun t ↦ g.eval (Real.cos t) * Real.sin t ^ k * circHarmAngle k i θ)
      ((-Real.sin φ * g.derivative.eval (Real.cos φ) * Real.sin φ ^ k +
          g.eval (Real.cos φ) * ((k : ℝ) * Real.sin φ ^ (k - 1) * Real.cos φ)) *
        circHarmAngle k i θ) φ := by
  have hg : HasDerivAt (fun t ↦ g.eval (Real.cos t))
      (-Real.sin φ * g.derivative.eval (Real.cos φ)) φ := by
    simpa [Function.comp_def, mul_comm] using
      (g.hasDerivAt (Real.cos φ)).comp φ (Real.hasDerivAt_cos φ)
  exact (hg.fun_mul ((Real.hasDerivAt_sin φ).fun_pow k)).mul_const (circHarmAngle k i θ)

private lemma rho_mul_deriv_phi_poly_sin_pow (g : ℝ[X]) (k : ℕ) (i : Fin 2)
    {φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < π) (θ : ℝ) :
    rho (Real.cos φ) *
        deriv (fun t ↦ g.eval (Real.cos t) * Real.sin t ^ k * circHarmAngle k i θ) φ =
      (dPhiPoly k g).eval (Real.cos φ) * rho (Real.cos φ) ^ k * circHarmAngle k i θ := by
  rw [(hasDerivAt_phi_poly_sin_pow g k i φ θ).deriv, rho_cos hφ0.le hφπ.le, eval_dPhiPoly]
  have hsc : 1 - Real.cos φ ^ 2 = Real.sin φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
  rw [hsc]; cases k with
  | zero => simp; ring
  | succ m => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]; ring

/-- Colatitudinal derivative $\partial_\varphi Q_{n, k, i}^{(a)}$ along `capParam`. -/
theorem hasDerivAt_phi_capFunQ (α a : ℝ) (n k : ℕ) (i : Fin 2) (φ θ : ℝ) :
    HasDerivAt (fun t ↦ capFunQ α a n k i (capParam t θ))
      ((-Real.sin φ * (Rp(α, a, k) (n - k)).derivative.eval (Real.cos φ) * Real.sin φ ^ k +
          (Rp(α, a, k) (n - k)).eval (Real.cos φ) *
            ((k : ℝ) * Real.sin φ ^ (k - 1) * Real.cos φ)) * circHarmAngle k i θ) φ := by
  rw [show (fun t ↦ capFunQ α a n k i (capParam t θ)) =
      fun t ↦ (Rp(α, a, k) (n - k)).eval (Real.cos t) * Real.sin t ^ k * circHarmAngle k i θ from
      funext fun t ↦ capFunQ_capParam α a n k i t θ]
  exact hasDerivAt_phi_poly_sin_pow _ k i φ θ

/-- Scaled colatitudinal derivative $\rho \partial_\varphi Q_{n, k, i}^{(a)}$
(`spherical-caps.tex` line 656). -/
theorem rho_mul_deriv_phi_capFunQ (α a : ℝ) (n k : ℕ) (i : Fin 2)
    {φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < π) (θ : ℝ) :
    rho (Real.cos φ) * deriv (fun t ↦ capFunQ α a n k i (capParam t θ)) φ =
      ((k : ℝ) * Real.cos φ * (Rp(α, a, k) (n - k)).eval (Real.cos φ) -
          (1 - Real.cos φ ^ 2) * (Rp(α, a, k) (n - k)).derivative.eval (Real.cos φ)) *
        rho (Real.cos φ) ^ k * circHarmAngle k i θ := by
  rw [show (fun t ↦ capFunQ α a n k i (capParam t θ)) =
      fun t ↦ (Rp(α, a, k) (n - k)).eval (Real.cos t) * Real.sin t ^ k * circHarmAngle k i θ from
      funext fun t ↦ capFunQ_capParam α a n k i t θ,
    rho_mul_deriv_phi_poly_sin_pow _ k i hφ0 hφπ θ, eval_dPhiPoly]

/-- Weighted scaled colatitudinal derivative $\rho \partial_\varphi((z - \alpha)^a Q_{n,k,i}^{(a)})$
(`spherical-caps.tex` line 682). -/
theorem rho_mul_deriv_phi_weight_capFunQ (α : ℝ) {a : ℕ} (ha : 1 ≤ a) (n k : ℕ) (i : Fin 2)
    {φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < π) (θ : ℝ) :
    rho (Real.cos φ) *
        deriv (fun t ↦ (Real.cos t - α) ^ a * capFunQ α (a : ℝ) n k i (capParam t θ)) φ =
      (Real.cos φ - α) ^ (a - 1) *
        (wPhiPoly α a k (Rp(α, (a : ℝ), k) (n - k))).eval (Real.cos φ) *
        rho (Real.cos φ) ^ k * circHarmAngle k i θ := by
  have hfun : (fun t ↦ (Real.cos t - α) ^ a * capFunQ α (a : ℝ) n k i (capParam t θ)) =
      fun t ↦ ((X - C α) ^ a * Rp(α, (a : ℝ), k) (n - k)).eval (Real.cos t) *
        Real.sin t ^ k * circHarmAngle k i θ := funext fun t ↦ by
    rw [capFunQ_capParam]; simp [mul_assoc]
  rw [hfun, rho_mul_deriv_phi_poly_sin_pow _ k i hφ0 hφπ θ, dPhiPoly_mul_sub_pow α ha]
  simp [mul_assoc]

/-! ### Integration-by-parts helpers, Lemma 3, and radial bandwidth criterion -/

private lemma hasDerivAt_one_sub_sq_pow (k : ℕ) (z : ℝ) :
    HasDerivAt (fun t ↦ (1 - t ^ 2) ^ (k + 1))
      (-2 * ((k + 1 : ℕ) : ℝ) * z * (1 - z ^ 2) ^ k) z := by
  have h1 : HasDerivAt (fun t ↦ 1 - t ^ 2) (0 - ((2 : ℕ) * z ^ (2 - 1))) z :=
    (hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_pow 2 z)
  convert h1.pow (k + 1) using 1
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring

/-- Single integration by parts for `sturmLiouvillePoly k` on $[\alpha, 1]$ whenever
$h(\alpha) = 0$ or $g'(\alpha) = 0$. -/
theorem sturmLiouville_ibp_once {α : ℝ} (k : ℕ) {g h : ℝ[X]}
    (hb : h.eval α = 0 ∨ g.derivative.eval α = 0) :
    ∫ z in α..1, h.eval z * (sturmLiouvillePoly k g).eval z * (1 - z ^ 2) ^ k =
      -(∫ z in α..1, g.derivative.eval z * h.derivative.eval z * (1 - z ^ 2) ^ (k + 1)) -
        (k : ℝ) * ((k : ℝ) + 1) * ∫ z in α..1, g.eval z * h.eval z * (1 - z ^ 2) ^ k := by
  let v : ℝ → ℝ := fun z ↦ g.derivative.eval z * (1 - z ^ 2) ^ (k + 1)
  let v' : ℝ → ℝ := fun z ↦
    g.derivative.derivative.eval z * (1 - z ^ 2) ^ (k + 1) -
      2 * ((k : ℝ) + 1) * z * g.derivative.eval z * (1 - z ^ 2) ^ k
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun z ↦ h.eval z) (u' := fun z ↦ h.derivative.eval z)
    (v := v) (v' := v') (a := α) (b := 1) (fun z _ ↦ h.hasDerivAt z)
    (fun z _ ↦ by
      convert (g.derivative.hasDerivAt z).fun_mul (hasDerivAt_one_sub_sq_pow k z) using 1
      simp only [v']; push_cast; ring)
    (h.derivative.continuous.intervalIntegrable α 1)
    ((by unfold v'; fun_prop : Continuous v').intervalIntegrable α 1)
  have huvα : h.eval α * v α = 0 := hb.elim (fun hh ↦ by simp [hh]) (fun hg ↦ by simp [v, hg])
  rw [show v 1 = 0 by simp [v], mul_zero, huvα, sub_zero, zero_sub] at hibp
  have hsplit : (fun z ↦ h.eval z * (sturmLiouvillePoly k g).eval z * (1 - z ^ 2) ^ k) =
      fun z ↦ h.eval z * v' z - (k : ℝ) * ((k : ℝ) + 1) * (g.eval z * h.eval z * (1 - z ^ 2) ^ k) :=
    funext fun z ↦ by simp only [v', eval_sturmLiouvillePoly]; rw [pow_succ (1 - z ^ 2) k]; ring
  rw [hsplit, intervalIntegral.integral_sub
      ((by unfold v'; fun_prop : Continuous _).intervalIntegrable α 1)
      ((by fun_prop : Continuous _).intervalIntegrable α 1),
    hibp, intervalIntegral.integral_const_mul]
  rw [show (fun z ↦ h.derivative.eval z * v z) =
      fun z ↦ g.derivative.eval z * h.derivative.eval z * (1 - z ^ 2) ^ (k + 1) from
      funext fun z ↦ by simp only [v]; ring]

/-- Double integration by parts (formal self-adjointness) for `sturmLiouvillePoly k` on
$[\alpha, 1]$ when either $g$ or $h$ vanishes to second order at $\alpha$. -/
theorem sturmLiouville_ibp_twice {α : ℝ} (k : ℕ) {g h : ℝ[X]}
    (hb : (g.eval α = 0 ∧ g.derivative.eval α = 0) ∨
      (h.eval α = 0 ∧ h.derivative.eval α = 0)) :
    ∫ z in α..1, h.eval z * (sturmLiouvillePoly k g).eval z * (1 - z ^ 2) ^ k =
      ∫ z in α..1, g.eval z * (sturmLiouvillePoly k h).eval z * (1 - z ^ 2) ^ k := by
  rw [sturmLiouville_ibp_once k (hb.elim (fun h ↦ Or.inr h.2) (fun h ↦ Or.inl h.1)),
    sturmLiouville_ibp_once k (hb.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.2))]
  congr 1 <;> (congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by ring)

/-- General weighted integration by parts on $[\alpha, 1]$ against
$(z - \alpha)^{s + 1} (1 - z^2)^{m + 1}$ for real $s \ge 0$ and $m \in \mathbb{N}$. -/
theorem ibp_rpow_poly {α s : ℝ} (hα1 : α ≤ 1) (hs : 0 ≤ s) (m : ℕ) (p q : ℝ[X]) :
    ∫ z in α..1, p.eval z * q.derivative.eval z * (z - α) ^ (s + 1) * (1 - z ^ 2) ^ (m + 1) =
      -(∫ z in α..1, q.eval z * (ibpAdjPoly α s m p).eval z * (z - α) ^ s * (1 - z ^ 2) ^ m) := by
  let F : ℝ → ℝ := fun z ↦ p.eval z * q.eval z * (z - α) ^ (s + 1) * (1 - z ^ 2) ^ (m + 1)
  let A : ℝ → ℝ := fun z ↦
    p.eval z * q.derivative.eval z * (z - α) ^ (s + 1) * (1 - z ^ 2) ^ (m + 1)
  let B : ℝ → ℝ := fun z ↦ q.eval z * (ibpAdjPoly α s m p).eval z * (z - α) ^ s * (1 - z ^ 2) ^ m
  have hcont : ∀ (u v : ℝ[X]) (r : ℝ), 0 ≤ r → ∀ (d : ℕ),
      ContinuousOn (fun z ↦ u.eval z * v.eval z * (z - α) ^ r * (1 - z ^ 2) ^ d) (Icc α 1) :=
    fun u v r hr d ↦ (((u.continuous.mul v.continuous).continuousOn).mul
      (((continuous_id.sub continuous_const).continuousOn).rpow_const fun _ _ ↦ Or.inr hr)).mul
      (by fun_prop : Continuous fun z : ℝ ↦ (1 - z ^ 2) ^ d).continuousOn
  have hAint : IntervalIntegrable A volume α 1 :=
    (hcont p q.derivative (s + 1) (by linarith) (m + 1)).intervalIntegrable_of_Icc hα1
  have hBint : IntervalIntegrable B volume α 1 :=
    (hcont q (ibpAdjPoly α s m p) s hs m).intervalIntegrable_of_Icc hα1
  have hderiv : ∀ z ∈ Ioo α 1, HasDerivAt F (A z + B z) z := fun z hz ↦ by
    have hzpos : 0 < z - α := sub_pos.mpr hz.1
    have h2 : HasDerivAt (fun t ↦ (t - α) ^ (s + 1)) (1 * (s + 1) * (z - α) ^ (s + 1 - 1)) z :=
      ((hasDerivAt_id z).sub_const α).rpow_const (p := s + 1) (Or.inl hzpos.ne')
    convert (((p.hasDerivAt z).fun_mul (q.hasDerivAt z)).fun_mul h2).fun_mul
      (hasDerivAt_one_sub_sq_pow m z) using 1
    simp only [A, B, ibpAdjPoly, add_sub_cancel_right, eval_sub, eval_add, eval_mul, eval_X, eval_C,
      eval_one, eval_pow, Nat.cast_add, Nat.cast_one]
    rw [Real.rpow_add_one hzpos.ne' s, pow_succ (1 - z ^ 2) m]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := F) hα1
    (hcont p q (s + 1) (by linarith) (m + 1)) hderiv (hAint.add hBint)
  rw [show F 1 = 0 by simp [F], show F α = 0 by simp [F, Real.zero_rpow (by linarith : s + 1 ≠ 0)],
    sub_zero, intervalIntegral.integral_add hAint hBint] at hftc
  linarith

private lemma rpow_add_nat_of_nonneg {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (m : ℕ) :
    t ^ (a + (m : ℝ)) = t ^ a * t ^ m := by
  by_cases ht0 : t = 0
  · subst ht0; rcases m with _ | m
    · simp
    · rw [Nat.cast_add, Nat.cast_one, Real.zero_rpow (by positivity), zero_pow (Nat.succ_ne_zero m),
        mul_zero]
  · rw [Real.rpow_add (lt_of_le_of_ne ht (Ne.symm ht0)), Real.rpow_natCast]

/-- General radial inner-product bandwidth criterion via orthogonal polynomial degree bounds. -/
theorem radialInner_bandwidth {α : ℝ} (a b : ℝ) (hα0 : -1 ≤ α) (hα1 : α < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) {k j : ℕ} (L U l : ℕ) {P : ℝ[X]} (hdegP : P.natDegree ≤ l + L)
    (hadj : ∃ S : ℝ[X], S.natDegree ≤ j + U ∧
      ∫ z in α..1, P.eval z * (Rp(α, b, k) j).eval z * weightR α b ((2 * k : ℕ) : ℝ) z =
      ∫ z in α..1, S.eval z * (Rp(α, a, k) l).eval z * weightR α a ((2 * k : ℕ) : ℝ) z)
    (hne : innerR α b ((2 * k : ℕ) : ℝ) P (Rp(α, b, k) j) ≠ 0) :
    -(L : ℤ) ≤ (l : ℤ) - (j : ℤ) ∧ (l : ℤ) - (j : ℤ) ≤ (U : ℤ) := by
  constructor
  · by_contra hlt
    exact hne (innerR_eq_zero_of_natDegree_lt hα0 hα1 hb (Nat.cast_nonneg _) (Or.inr (by omega)))
  · by_contra hgt; obtain ⟨S, hS, hint⟩ := hadj; apply hne
    rw [innerR_def, hint, integral_eval_mul_polyR_eq_zero_of_natDegree_lt hα0 hα1 ha
      (Nat.cast_nonneg _) (Or.inr (by omega)), mul_zero]

/-- Algebraic-IBP radial inner-product bandwidth criterion via `ibpAdjPoly`. -/
theorem radialInner_bandwidth_ibp {α : ℝ} (a s b : ℝ) (hα0 : -1 ≤ α) (hα1 : α < 1)
    (ha : 0 ≤ a) (hs : 0 ≤ s) (hb : 0 ≤ b) {k j : ℕ} (L U l da db dc : ℕ)
    (hsa : a + (da : ℝ) = s + (dc : ℝ)) (hbs : s + (db : ℝ) = b) {P S0 G : ℝ[X]}
    (hdegP : P.natDegree ≤ l + L) (hdegS : S0.natDegree + da ≤ j + U)
    (hibp : (X - C α) ^ db * P * Rp(α, b, k) j - (X - C α) ^ dc * S0 * Rp(α, a, k) l =
      ibpAdjPoly α s k G)
    (hne : innerR α b ((2 * k : ℕ) : ℝ) P (Rp(α, b, k) j) ≠ 0) :
    -(L : ℤ) ≤ (l : ℤ) - (j : ℤ) ∧ (l : ℤ) - (j : ℤ) ≤ (U : ℤ) := by
  refine radialInner_bandwidth a b hα0 hα1 ha hb L U l hdegP ⟨(X - C α) ^ da * S0, ?_, ?_⟩ hne
  · have hm := natDegree_mul_le (p := (X - C α) ^ da) (q := S0)
    rw [natDegree_pow, natDegree_X_sub_C, mul_one] at hm; omega
  · have hint : ∀ p : ℝ[X], IntervalIntegrable
        (fun z ↦ p.eval z * (z - α) ^ s * (1 - z ^ 2) ^ k) volume α 1 := fun p ↦
      (((p.continuous.continuousOn.mul
          (((continuous_id.sub continuous_const).continuousOn).rpow_const fun _ _ ↦ Or.inr hs)).mul
        (by fun_prop : Continuous fun z : ℝ ↦ (1 - z ^ 2) ^ k).continuousOn
          ).intervalIntegrable_of_Icc hα1.le)
    have h0 := ibp_rpow_poly hα1.le hs k G 1
    simp only [derivative_one, eval_zero, mul_zero, zero_mul, intervalIntegral.integral_zero,
      eval_one, one_mul, zero_eq_neg] at h0
    have hsub : ∫ z in α..1, (((X - C α) ^ db * P * Rp(α, b, k) j).eval z * (z - α) ^ s *
        (1 - z ^ 2) ^ k - ((X - C α) ^ dc * S0 * Rp(α, a, k) l).eval z * (z - α) ^ s *
        (1 - z ^ 2) ^ k) = 0 := by
      rw [← h0]; refine intervalIntegral.integral_congr fun z _ ↦ ?_
      have hz := congrArg (eval z) hibp; simp only [eval_sub, ibpAdjPoly] at hz ⊢
      linear_combination hz * ((z - α) ^ s * (1 - z ^ 2) ^ k)
    have heq : ∫ z in α..1, ((X - C α) ^ db * P * Rp(α, b, k) j).eval z * (z - α) ^ s *
          (1 - z ^ 2) ^ k =
        ∫ z in α..1, ((X - C α) ^ dc * S0 * Rp(α, a, k) l).eval z * (z - α) ^ s *
          (1 - z ^ 2) ^ k :=
      sub_eq_zero.mp (by rwa [intervalIntegral.integral_sub (hint _) (hint _)] at hsub)
    refine (intervalIntegral.integral_congr fun z hz ↦ ?_).trans
      (heq.trans (intervalIntegral.integral_congr fun z hz ↦ ?_))
    · rw [uIcc_of_le hα1.le] at hz
      rw [weightR_eq_pow_nat_even k (by linarith [hz.1]) hz.2, ← hbs,
        rpow_add_nat_of_nonneg hs (sub_nonneg.mpr hz.1) db]
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]; ring
    · rw [uIcc_of_le hα1.le] at hz
      have hrp : (z - α) ^ s * (z - α) ^ dc = (z - α) ^ a * (z - α) ^ da := by
        rw [← rpow_add_nat_of_nonneg hs (sub_nonneg.mpr hz.1) dc, ← hsa,
          rpow_add_nat_of_nonneg ha (sub_nonneg.mpr hz.1) da]
      rw [weightR_eq_pow_nat_even k (by linarith [hz.1]) hz.2]
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      linear_combination S0.eval z * (Rp(α, a, k) l).eval z * (1 - z ^ 2) ^ k * hrp

/-- Product-rule derivative identity of Lemma 3 (`\label{lemma:Rsecondderivative}`, line 606). -/
theorem hasDerivAt_weight_mul_deriv_polyR {α a : ℝ} (hα0 : -1 ≤ α) (n k : ℕ)
    {z : ℝ} (hz1 : α < z) (hz2 : z < 1) :
    HasDerivAt
      (fun t ↦ weightR α (a + 1) ((2 * (k + 1) : ℕ) : ℝ) t *
        (Rp(α, a, k) (n - k)).derivative.eval t)
      (weightR α (a + 1) ((2 * (k + 1) : ℕ) : ℝ) z *
          (Rp(α, a, k) (n - k)).derivative.derivative.eval z -
        2 * ((k + 1 : ℕ) : ℝ) * z * weightR α (a + 1) ((2 * k : ℕ) : ℝ) z *
          (Rp(α, a, k) (n - k)).derivative.eval z +
        (a + 1) * weightR α a ((2 * (k + 1) : ℕ) : ℝ) z *
          (Rp(α, a, k) (n - k)).derivative.eval z) z := by
  convert (hasDerivAt_weightR_even (α := α) (a := a + 1) (k + 1) hα0 hz1 hz2).fun_mul
    ((Rp(α, a, k) (n - k)).derivative.hasDerivAt z) using 1
  have hzlo : -1 ≤ z := by linarith
  rw [weightR_eq_pow_nat_even (k + 1) hzlo hz2.le, weightR_eq_pow_nat_even k hzlo hz2.le,
    weightR_eq_pow_nat_even (k + 1) hzlo hz2.le]
  simp only [add_sub_cancel_right, Nat.add_sub_cancel]; ring

/-- Expansion coefficient $c_{m, k}$ of Lemma 3 (`\label{lemma:Rsecondderivative}`, line 611). -/
noncomputable def lemma3Coeff (α a : ℝ) (n m k : ℕ) : ℝ :=
  -(omegaR α a ((2 * k : ℕ) : ℝ))⁻¹ *
    ∫ z in α..1, (Rp(α, a, k) (n - k)).derivative.eval z *
      (Rp(α, a, k) (m - k)).derivative.eval z * weightR α (a + 1) ((2 * (k + 1) : ℕ) : ℝ) z

theorem lemma3Coeff_symm (α a : ℝ) (n m k : ℕ) :
    lemma3Coeff α a n m k = lemma3Coeff α a m n k := by
  simp only [lemma3Coeff, mul_comm ((Rp(α, a, k) (n - k)).derivative.eval _)]

theorem innerR_lemma3Poly_eq_lemma3Coeff {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    (n m k : ℕ) :
    innerR α a ((2 * k : ℕ) : ℝ) (lemma3Poly α a k (Rp(α, a, k) (n - k))) (Rp(α, a, k) (m - k)) =
      lemma3Coeff α a n m k := by
  rw [innerR_def, lemma3Coeff]
  have h1 : EqOn (fun z ↦ (lemma3Poly α a k (Rp(α, a, k) (n - k))).eval z *
        (Rp(α, a, k) (m - k)).eval z * weightR α a ((2 * k : ℕ) : ℝ) z)
      (fun z ↦ (Rp(α, a, k) (m - k)).eval z *
        (ibpAdjPoly α a k (Rp(α, a, k) (n - k)).derivative).eval z *
        (z - α) ^ a * (1 - z ^ 2) ^ k) (uIcc α 1) := fun z hz ↦ by
    rw [uIcc_of_le hα1.le] at hz; dsimp only
    rw [weightR_eq_pow_nat_even k (by linarith [hz.1]) hz.2]
    simp only [lemma3Poly, ibpAdjPoly, eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_one,
      eval_pow]; ring
  have h2 : EqOn (fun z ↦ (Rp(α, a, k) (n - k)).derivative.eval z *
        (Rp(α, a, k) (m - k)).derivative.eval z * weightR α (a + 1) ((2 * (k + 1) : ℕ) : ℝ) z)
      (fun z ↦ (Rp(α, a, k) (n - k)).derivative.eval z * (Rp(α, a, k) (m - k)).derivative.eval z *
        (z - α) ^ (a + 1) * (1 - z ^ 2) ^ (k + 1)) (uIcc α 1) := fun z hz ↦ by
    rw [uIcc_of_le hα1.le] at hz; dsimp only
    rw [weightR_eq_pow_nat_even (k + 1) (by linarith [hz.1]) hz.2]; ring
  rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_congr h2]
  linarith [congrArg (fun t ↦ -(omegaR α a ((2 * k : ℕ) : ℝ))⁻¹ * t)
    (ibp_rpow_poly (α := α) hα1.le ha k (Rp(α, a, k) (n - k)).derivative (Rp(α, a, k) (m - k)))]

theorem lemma3Coeff_eq_zero_of_lt {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    {n m k : ℕ} (hk : k ≤ n) (hmk : k ≤ m) (hmlt : m + 1 < n) :
    lemma3Coeff α a n m k = 0 := by
  rw [lemma3Coeff_symm, ← innerR_lemma3Poly_eq_lemma3Coeff hα0 hα1 ha]
  refine innerR_eq_zero_of_natDegree_lt hα0 hα1 ha (Nat.cast_nonneg _) (Or.inr ?_)
  have hdeg := natDegree_lemma3Poly_le α a k (Rp(α, a, k) (m - k))
  rw [natDegree_polyR hα0 hα1 ha (Nat.cast_nonneg _)] at hdeg; omega

/-- Polynomial form of **Lemma 3 (`\label{lemma:Rsecondderivative}`)**: `lemma3Poly α a k R_{n-k}`
expands in at most the three basis polynomials $m \in \{n - 1, n, n + 1\}$ with $m \ge k$. -/
theorem lemma_Rsecondderivative_poly {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    {n k : ℕ} (hk : k ≤ n) :
    lemma3Poly α a k (Rp(α, a, k) (n - k)) =
      ∑ m ∈ (Finset.Icc (n - 1) (n + 1)).filter (k ≤ ·),
        C (lemma3Coeff α a n m k) * Rp(α, a, k) (m - k) := by
  set L : ℝ[X] := lemma3Poly α a k (Rp(α, a, k) (n - k))
  have hdeg : L.natDegree ≤ n - k + 1 := by
    have h := natDegree_lemma3Poly_le α a k (Rp(α, a, k) (n - k))
    rwa [natDegree_polyR hα0 hα1 ha (Nat.cast_nonneg _)] at h
  rw [poly_eq_sum_polyR hα0 hα1 ha (Nat.cast_nonneg (2 * k)) L (n - k + 1) hdeg,
    ← Finset.sum_filter_of_ne (p := fun j ↦ n - 1 ≤ k + j) fun j _ hne ↦ by
      by_contra hlt; apply hne
      have heq := innerR_lemma3Poly_eq_lemma3Coeff hα0 hα1 ha n (k + j) k
      rw [Nat.add_sub_cancel_left] at heq
      rw [show L = lemma3Poly α a k (Rp(α, a, k) (n - k)) from rfl, heq,
        lemma3Coeff_eq_zero_of_lt hα0 hα1 ha hk (Nat.le_add_right k j) (by omega),
        map_zero, zero_mul]]
  refine Finset.sum_nbij' (fun j ↦ k + j) (fun m ↦ m - k)
    (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hj
                   simp only [Finset.mem_filter, Finset.mem_Icc]
                   exact ⟨⟨hj.2, by omega⟩, Nat.le_add_right k j⟩)
    (fun m hm ↦ by simp only [Finset.mem_filter, Finset.mem_Icc] at hm
                   simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, by omega⟩)
    (fun _ _ ↦ Nat.add_sub_cancel_left _ _)
    (fun m hm ↦ Nat.add_sub_cancel' (Finset.mem_filter.mp hm).2) fun j _ ↦ ?_
  have heq := innerR_lemma3Poly_eq_lemma3Coeff hα0 hα1 ha n (k + j) k
  rw [Nat.add_sub_cancel_left] at heq
  rw [show L = lemma3Poly α a k (Rp(α, a, k) (n - k)) from rfl, heq, Nat.add_sub_cancel_left]

/-- **Lemma 3 (`\label{lemma:Rsecondderivative}`, lines 602–633)**: exact three-term expansion of
$\frac{\mathrm{d}}{\mathrm{d}z}[w_R^{(a+1, 2(k+1))}(z)\, R_{n-k}^{(a, 2k)\prime}(z)]$ on
$(\alpha, 1)$. -/
theorem lemma_Rsecondderivative {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    {n k : ℕ} (hk : k ≤ n) {z : ℝ} (hz1 : α < z) (hz2 : z < 1) :
    deriv (fun t ↦ weightR α (a + 1) ((2 * (k + 1) : ℕ) : ℝ) t *
        (Rp(α, a, k) (n - k)).derivative.eval t) z =
      ∑ m ∈ (Finset.Icc (n - 1) (n + 1)).filter (k ≤ ·),
        lemma3Coeff α a n m k * weightR α a ((2 * k : ℕ) : ℝ) z *
          (Rp(α, a, k) (m - k)).eval z := by
  rw [(hasDerivAt_weight_mul_deriv_polyR hα0 n k hz1 hz2).deriv]
  have hzlo : -1 ≤ z := by linarith
  have hfac : weightR α (a + 1) ((2 * (k + 1) : ℕ) : ℝ) z *
          (Rp(α, a, k) (n - k)).derivative.derivative.eval z -
        2 * ((k + 1 : ℕ) : ℝ) * z * weightR α (a + 1) ((2 * k : ℕ) : ℝ) z *
          (Rp(α, a, k) (n - k)).derivative.eval z +
        (a + 1) * weightR α a ((2 * (k + 1) : ℕ) : ℝ) z * (Rp(α, a, k) (n - k)).derivative.eval z =
      (lemma3Poly α a k (Rp(α, a, k) (n - k))).eval z * weightR α a ((2 * k : ℕ) : ℝ) z := by
    rw [weightR_eq_pow_nat_even (k + 1) hzlo hz2.le, weightR_eq_pow_nat_even k hzlo hz2.le,
      weightR_eq_pow_nat_even (k + 1) hzlo hz2.le, weightR_eq_pow_nat_even k hzlo hz2.le,
      Real.rpow_add_one (sub_pos.mpr hz1).ne' a, pow_succ (1 - z ^ 2) k]
    simp only [lemma3Poly, eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_one, eval_pow]; ring
  rw [hfac, lemma_Rsecondderivative_poly hα0 hα1 ha hk, ← Polynomial.coe_evalRingHom, map_sum,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [Polynomial.coe_evalRingHom, eval_mul, eval_C]; ring

end Papers.arxiv_2012_11493
