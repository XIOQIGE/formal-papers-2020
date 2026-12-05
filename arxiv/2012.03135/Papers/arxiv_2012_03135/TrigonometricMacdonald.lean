module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masatoshi Noumi, Ayako Sano, "An infinite
   family of higher-order difference operators that commute with Ruijsenaars operators of type
   A", arXiv:2012.03135, https://arxiv.org/abs/2012.03135, DOI:
   https://doi.org/10.1007/s11005-021-01435-9. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03135.TrigonometricOperators
public import PaperLib.Analysis.RuijsenaarsMacdonald.MacdonaldEigenbasis

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.RingTheory.PowerSeries.Rescale

/-!
# Symmetric-Polynomial Restriction and Simultaneous Macdonald Diagonalization

Formalizes the restriction of $\mathcal{D}_r^z$ and $\mathcal{H}_l^z$ to symmetric polynomials
$\mathbb{C}[z_1, \ldots, z_n]^{\mathfrak{S}_n}$, simultaneous diagonalization by monic Macdonald
polynomials $P_\lambda(z \mid q, t)$, the Wronski recurrence and infinite $q$-Pochhammer generating
function $G(\xi; u)$ of $g_l(\xi)$, the single-row identity
$g_l(\xi) = \frac{(t; q)_l}{(q; q)_l} P_{(l)}(\xi)$, and the analytic eigenfunction identity for
$\mathcal{H}^z(u) P_\lambda(z)$, all proved under standard Lean axioms.

## Source correspondence
Corresponds to `main.tex` (`arXiv:2012.03135`, Section 5,
lines 1026--1118): equations (5.6), (5.8), (5.9), (5.10)--(5.15), and (5.17).

## Formalization Notes
Minor typographical slips in `arXiv:2012.03135` lines 1026--1118:
* Line 1053 (eq. (5.8)): prints $\mathcal{D}^z(z) P_\lambda(z)$ for $\mathcal{D}^z(u) P_\lambda(z)$.
* Line 1066 (eq. (5.10)): prints $r + s = 0$ under the sum instead of $r + s = l$.
* Line 1085 (eq. (5.14)): prints $(tu\xi; q)_\infty$ instead of $(tu\xi_i; q)_\infty$.
* Lines 1109, 1114 (eqs. (5.16)--(5.17)): print $T_{q,x}^\mu, P_\lambda(x)$ for $z$-variables.
-/

public section

namespace Papers.arxiv_2012_03135

open Finset RuijsenaarsMacdonald TauCeti
open scoped BigOperators TauCeti.DominanceOrder

section
open MvPolynomial

/-! ### 1. Symmetric-polynomial restriction on the multiplicative regular locus -/

/-- Restriction of polynomial evaluation $z \mapsto P(z)$ to `MultRegularShiftLocus n q`. -/
noncomputable def evalOnMultLocus {n : ℕ} (q : ℂ) (P : MvPolynomial (Fin n) ℂ) :
    MultRegularShiftLocus n q → ℂ := fun z ↦ eval z.1 P
/-- Unapplied definitional formula for `evalOnMultLocus`. -/
theorem evalOnMultLocus_def {n : ℕ} (q : ℂ) (P : MvPolynomial (Fin n) ℂ) :
    evalOnMultLocus q P = fun z ↦ eval z.1 P := by rfl
/-- Pointwise evaluation of `evalOnMultLocus`. -/
@[simp, grind =] theorem evalOnMultLocus_apply {n : ℕ} (q : ℂ) (P : MvPolynomial (Fin n) ℂ)
    (z : MultRegularShiftLocus n q) : evalOnMultLocus q P z = eval z.1 P := by rfl
/-- `evalOnMultLocus` maps `0` to `0`. -/
@[simp, grind =] theorem evalOnMultLocus_zero {n : ℕ} (q : ℂ) :
    evalOnMultLocus (n := n) q 0 = 0 := by ext; simp
/-- `evalOnMultLocus` maps `1` to `1`. -/
@[simp, grind =] theorem evalOnMultLocus_one {n : ℕ} (q : ℂ) :
    evalOnMultLocus (n := n) q 1 = 1 := by ext; simp
/-- `evalOnMultLocus` preserves addition. -/
theorem evalOnMultLocus_add {n : ℕ} (q : ℂ) (P Q : MvPolynomial (Fin n) ℂ) :
    evalOnMultLocus q (P + Q) = evalOnMultLocus q P + evalOnMultLocus q Q := by ext; simp
/-- `evalOnMultLocus` preserves multiplication. -/
theorem evalOnMultLocus_mul {n : ℕ} (q : ℂ) (P Q : MvPolynomial (Fin n) ℂ) :
    evalOnMultLocus q (P * Q) = evalOnMultLocus q P * evalOnMultLocus q Q := by ext; simp
/-- `evalOnMultLocus` preserves $\mathbb{C}$-scalar multiplication. -/
theorem evalOnMultLocus_smul {n : ℕ} (q c : ℂ) (P : MvPolynomial (Fin n) ℂ) :
    evalOnMultLocus q (c • P) = c • evalOnMultLocus q P := by ext; simp
/-- When $q \ne 0$, polynomial evaluation restricted to `MultRegularShiftLocus n q` is injective. -/
theorem evalOnMultLocus_injective {n : ℕ} {q : ℂ} (hq : q ≠ 0) :
    Function.Injective (evalOnMultLocus (n := n) q) := fun P Q h ↦ funext fun z ↦
  ((dense_multRegularShiftLocus hq).closure_eq ▸ closure_minimal (fun w hw ↦ congrFun h ⟨w, hw⟩)
    (isClosed_eq (continuous_eval P) (continuous_eval Q))) (Set.mem_univ z)

private lemma sum_powerset_eq_sum_range {n : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Finset (Fin n) → M) : ∑ I ∈ (univ : Finset (Fin n)).powerset, f I =
      ∑ r ∈ range (n + 1), ∑ I ∈ (univ : Finset (Fin n)).powersetCard r, f I := by
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := range (n + 1)) fun I _ ↦
    mem_range.mpr (Nat.lt_succ_of_le (I.card_le_univ.trans_eq (card_fin n)))]
  exact sum_congr rfl fun _ _ ↦ sum_congr (by ext; simp [mem_powersetCard]) fun _ _ ↦ rfl

private lemma eval_clearedWeightR_eq_mul_vandermondeProd {n : ℕ} {q : ℂ} (t : ℂ)
    (I : Finset (Fin n)) (z : MultRegularShiftLocus n q) :
    eval z.1 (clearedWeightR n t I) =
      (∏ i ∈ I, ∏ j ∈ univ \ I, (t * z.1 i - z.1 j) / (z.1 i - z.1 j)) *
        eval z.1 (vandermondeProd n ℂ) := by
  classical
  let f (i j : Fin n) := (t * z.1 i - z.1 j) / (z.1 i - z.1 j)
  have hfac (k l : Fin n) (hkl : k < l) : eval z.1 (if k ∈ I ∧ l ∉ I then C t * X k - X l
      else if l ∈ I ∧ k ∉ I then X k - C t * X l else X k - X l) = ((if k ∈ I ∧ l ∉ I then f k l
      else 1) * (if l ∈ I ∧ k ∉ I then f l k else 1)) * (z.1 k - z.1 l) := by
    split_ifs <;> simp only [f, map_sub, map_mul, eval_C, eval_X]
    · simp_all
    · rw [mul_one]; exact (div_mul_cancel₀ _ (MultRegularShiftLocus.sub_ne_zero z hkl.ne)).symm
    · rw [one_mul]; field_simp [MultRegularShiftLocus.sub_ne_zero z hkl.ne']; ring
    · simp
  have hIoi (k : Fin n) (g : Fin n → ℂ) : ∏ l ∈ Ioi k, g l = ∏ l, if k < l then g l else 1 := by
    rw [← prod_filter]; exact prod_congr (by ext; simp) fun _ _ ↦ rfl
  rw [clearedWeightR_def, vandermondeProd_def, map_prod, map_prod]
  simp_rw [map_prod, prod_congr rfl fun k _ ↦ prod_congr rfl fun l hl ↦
    hfac k l (mem_Ioi.mp hl), prod_mul_distrib]
  refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun _ _ ↦ prod_congr rfl fun _ _ ↦ by simp)
  simp only [hIoi]
  rw [show (∏ k, ∏ l, if k < l then if l ∈ I ∧ k ∉ I then f l k else 1 else 1) =
      ∏ i, ∏ j, if j < i then if i ∈ I ∧ j ∉ I then f i j else 1 else 1 from prod_comm]
  simp_rw [← prod_mul_distrib, show ∀ i j, (if i < j then if i ∈ I ∧ j ∉ I then f i j else 1
      else 1) * (if j < i then if i ∈ I ∧ j ∉ I then f i j else 1 else 1) =
      if i ∈ I ∧ j ∉ I then f i j else 1 from fun i j ↦ by
    by_cases h : i ∈ I ∧ j ∉ I
    · rcases lt_trichotomy i j with o | rfl | o <;>
        [simp [h, o, o.not_gt]; exact absurd h.1 h.2; simp [h, o, o.not_gt]]
    · simp [h], ← prod_filter]
  rw [← prod_filter_mul_prod_filter_not univ (· ∈ I), show ∏ i ∈ univ with i ∉ I,
      ∏ j ∈ univ with i ∈ I ∧ j ∉ I, f i j = 1 from prod_eq_one fun i hi ↦ prod_eq_one fun j hj ↦
      False.elim ((mem_filter.mp hi).2 (mem_filter.mp hj).2.1), mul_one]
  exact prod_congr (by ext; simp) fun i hi ↦ prod_congr (by ext; simp [hi]) fun _ _ ↦ rfl

/-- **Symmetric-polynomial intertwining for $\mathcal{D}_r^z$**: on any symmetric homogeneous
polynomial $P$ of degree $d$, `trigRuijsenaarsOp n q t r` acts via `macdonaldHigherSymmOp`. -/
theorem evalHom_trigRuijsenaarsOp_evalOnMultLocus (n r d : ℕ) (q t : ℂ)
    (P : symmetricHomogeneousSubmodule (Fin n) ℂ d) :
    ShiftDiffOp.evalHom (trigRuijsenaarsOp n q t r) (evalOnMultLocus q P.1) =
      evalOnMultLocus q (macdonaldHigherSymmOp n r d q t P).1 := by
  ext z; refine mul_right_cancel₀ (eval_vandermondeProd_ne_zero fun i j hij ↦ by
    by_contra hne; exact MultRegularShiftLocus.sub_ne_zero z hne (sub_eq_zero.mpr hij)) ?_
  rw [evalOnMultLocus_apply, ← map_mul, macdonaldHigherSymmOp_mul_vandermondeProd,
    macdonaldClearedHigherOp_apply, map_mul, eval_C, map_sum,
    evalHom_trigRuijsenaarsOp_apply, sum_mul, mul_sum]
  refine sum_congr rfl fun I hI ↦ ?_
  rw [trigRuijsenaarsCoeff_apply, (mem_powersetCard.mp hI).2, evalOnMultLocus_apply, map_mul,
    eval_qShiftSubset, show (multQShiftPoint z (indicatorVec I)).1 = fun i ↦ if i ∈ I then
      q * z.1 i else z.1 i from funext fun i ↦ by by_cases hi : i ∈ I <;> simp [hi],
    eval_clearedWeightR_eq_mul_vandermondeProd]; ring

/-- **Pairwise commutativity of higher Macdonald operators** on symmetric homogeneous polynomials
over $\mathbb{C}$ when $q \ne 0$. -/
theorem macdonaldHigherSymmOp_comm (n r s d : ℕ) {q : ℂ} (hq : q ≠ 0) (t : ℂ) :
    macdonaldHigherSymmOp n r d q t ∘ₗ macdonaldHigherSymmOp n s d q t =
      macdonaldHigherSymmOp n s d q t ∘ₗ macdonaldHigherSymmOp n r d q t := by
  ext P : 1; apply Subtype.ext; apply evalOnMultLocus_injective hq
  simp only [LinearMap.comp_apply, ← evalHom_trigRuijsenaarsOp_evalOnMultLocus]
  exact congrArg (· (evalOnMultLocus q P.1)) ((map_mul ShiftDiffOp.evalHom _ _).symm.trans
    ((congrArg ShiftDiffOp.evalHom (trigRuijsenaarsOp_mul_comm hq t r s)).trans
      (map_mul ShiftDiffOp.evalHom _ _)))

private noncomputable def trigHigherSymmOpAux (n d : ℕ) (q t : ℂ) :
    ℕ → (symmetricHomogeneousSubmodule (Fin n) ℂ d →ₗ[ℂ]
      symmetricHomogeneousSubmodule (Fin n) ℂ d)
  | 0 => LinearMap.id
  | m + 1 => -(1 - q ^ (m + 1))⁻¹ • ∑ r ∈ range (m + 1),
      ((-1 : ℂ) ^ (r + 1) * (1 - t ^ (r + 1) * q ^ (m - r))) •
        (macdonaldHigherSymmOp n (r + 1) d q t ∘ₗ trigHigherSymmOpAux n d q t (m - r))
  termination_by l => l

/-- Restriction of $\mathcal{H}_l^z$ to homogeneous symmetric polynomials of degree $d$. -/
noncomputable def trigHigherSymmOp (n l d : ℕ) {q : ℂ} (t : ℂ) (_hq0 : q ≠ 0)
    (_hq : ∀ m : ℕ, 1 ≤ m → m ≤ l → 1 - q ^ m ≠ 0) :
    symmetricHomogeneousSubmodule (Fin n) ℂ d →ₗ[ℂ]
      symmetricHomogeneousSubmodule (Fin n) ℂ d := trigHigherSymmOpAux n d q t l
/-- At order $l = 0$, `trigHigherSymmOp` is the identity linear map. -/
@[simp, grind =] theorem trigHigherSymmOp_zero (n d : ℕ) {q : ℂ} (t : ℂ) (hq0 : q ≠ 0)
    (hq : ∀ m : ℕ, 1 ≤ m → m ≤ 0 → 1 - q ^ m ≠ 0) :
    trigHigherSymmOp n 0 d t hq0 hq = LinearMap.id := by rw [trigHigherSymmOp, trigHigherSymmOpAux]
/-- Recursive Wronski step for `trigHigherSymmOp` at order $m + 1$. -/
theorem trigHigherSymmOp_succ (n m d : ℕ) {q : ℂ} (t : ℂ) (hq0 : q ≠ 0)
    (hq : ∀ k : ℕ, 1 ≤ k → k ≤ m + 1 → 1 - q ^ k ≠ 0) :
    trigHigherSymmOp n (m + 1) d t hq0 hq = -(1 - q ^ (m + 1))⁻¹ • ∑ r ∈ range (m + 1),
      ((-1 : ℂ) ^ (r + 1) * (1 - t ^ (r + 1) * q ^ (m - r))) •
        (macdonaldHigherSymmOp n (r + 1) d q t ∘ₗ trigHigherSymmOp n (m - r) d t hq0
          (fun k hk1 hk2 ↦ hq k hk1 (hk2.trans (by omega)))) := by
  simp only [trigHigherSymmOp]; rw [trigHigherSymmOpAux]

/-- **Symmetric-polynomial intertwining for $\mathcal{H}_l^z$**: on any symmetric homogeneous
polynomial $P$ of degree $d$, `trigHigherOp n q t l` acts via `trigHigherSymmOp n l d t hq0 hq`. -/
theorem evalHom_trigHigherOp_evalOnMultLocus (n l d : ℕ) {q : ℂ} (t : ℂ) (hq0 : q ≠ 0)
    (hq : ∀ m : ℕ, 1 ≤ m → m ≤ l → 1 - q ^ m ≠ 0)
    (P : symmetricHomogeneousSubmodule (Fin n) ℂ d) :
    ShiftDiffOp.evalHom (trigHigherOp n q t l) (evalOnMultLocus q P.1) =
      evalOnMultLocus q (trigHigherSymmOp n l d t hq0 hq P).1 := by
  change _ = evalOnMultLocus q (trigHigherSymmOpAux n d q t l P).1
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    rcases l with _ | m; · rw [trigHigherOp_zero, map_one, trigHigherSymmOpAux]; rfl
    have hrec := trig_wronski_recurrence hq0 (n := n) t (Nat.succ_pos m) hq
    rw [sum_range_succ'] at hrec; simp only [Nat.sub_zero, pow_zero, one_smul, one_mul,
      trigRuijsenaarsOp_zero, Nat.succ_sub_succ_eq_sub] at hrec
    rw [show trigHigherOp n q t (m + 1) = (-(1 - q ^ (m + 1))⁻¹) • ∑ r ∈ range (m + 1),
        ((-1 : ℂ) ^ (r + 1) * (1 - t ^ (r + 1) * q ^ (m - r))) •
          (trigRuijsenaarsOp n q t (r + 1) * trigHigherOp n q t (m - r)) from by
        simp_rw [← smul_smul]; rw [neg_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_right hrec,
          smul_smul, inv_mul_cancel₀ (hq (m + 1) (Nat.succ_pos m) le_rfl), one_smul],
      trigHigherSymmOpAux]; ext z
    simp only [map_smul, map_sum, map_mul, LinearMap.smul_apply, LinearMap.sum_apply,
      mul_apply_eq_comp, LinearMap.comp_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Submodule.coe_smul, Submodule.coe_sum, evalOnMultLocus_apply, smul_eq_C_mul, eval_C]
    refine congrArg (_ * ·) (sum_congr rfl fun r _ ↦ ?_)
    rw [ih (m - r) (by omega) (fun k hk1 hk2 ↦ hq k hk1 (by omega)),
      evalHom_trigRuijsenaarsOp_evalOnMultLocus, evalOnMultLocus_apply]

/-! ### 2. Simultaneous diagonalization by monic Macdonald polynomials -/

/-- The spectral vector $t^\delta q^\mu = (t^{n-1} q^{\mu_0}, \ldots, q^{\mu_{n-1}})$. -/
noncomputable def macdonaldSpectralVec (n : ℕ) (q t : ℂ) (μ : YoungDiagram) : Fin n → ℂ :=
  fun i ↦ t ^ (n - 1 - (i : ℕ)) * q ^ μ.rowLen i
/-- Unapplied definitional formula for `macdonaldSpectralVec`. -/
theorem macdonaldSpectralVec_def (n : ℕ) (q t : ℂ) (μ : YoungDiagram) :
    macdonaldSpectralVec n q t μ = fun i : Fin n ↦ t ^ (n - 1 - (i : ℕ)) * q ^ μ.rowLen i := by
  rfl
/-- Coordinatewise evaluation of `macdonaldSpectralVec`. -/
@[simp, grind =] theorem macdonaldSpectralVec_apply (n : ℕ) (q t : ℂ) (μ : YoungDiagram)
    (i : Fin n) : macdonaldSpectralVec n q t μ i = t ^ (n - 1 - (i : ℕ)) * q ^ μ.rowLen i := by
  rfl
/-- Evaluating $e_r$ at `macdonaldSpectralVec n q t μ` recovers `macdonaldHigherEigenvalue`. -/
theorem eval_macdonaldSpectralVec_esymm (n r : ℕ) (q t : ℂ) (μ : YoungDiagram) :
    eval (macdonaldSpectralVec n q t μ) (esymm (Fin n) ℂ r) =
      macdonaldHigherEigenvalue n r q t μ := by rw [macdonaldHigherEigenvalue_def]; rfl

private theorem existsUnique_macdonaldSymmPoly_aux (n d : ℕ) {q t : ℂ}
    (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (ht0 : 0 < ‖t‖) (ht1 : ‖t‖ < 1) :
    ∃! P : {μ : d.Partition // μ.parts.card ≤ Fintype.card (Fin n)} →
        symmetricHomogeneousSubmodule (Fin n) ℂ d,
      ∀ μ, (P μ - msymmBasis (Fin n) ℂ d μ ∈
          Submodule.span ℂ (msymmBasis (Fin n) ℂ d '' {ν | ν < μ})) ∧
        ∀ r : ℕ, macdonaldHigherSymmOp n r d q t (P μ) =
          macdonaldHigherEigenvalue n r q t (YoungDiagram.ofPartition μ.1) • P μ :=
  LinearMap.existsUnique_triangular_eigenvector (msymmBasis (Fin n) ℂ d)
    (fun r ↦ macdonaldHigherSymmOp n r d q t)
    (fun r μ ↦ macdonaldHigherEigenvalue n r q t (YoungDiagram.ofPartition μ.1))
    (fun r s ↦ macdonaldHigherSymmOp_comm n r s d (norm_pos_iff.mp hq0) t)
    (fun r μ ↦ macdonaldHigherSymmOp_msymmBasis_sub_mem_span n r d q t μ)
    (fun μ ν heq ↦ Subtype.ext (macdonaldHigherEigenvalue_injOn_complex hq0 hq1 ht0 ht1
      (by simpa [Fintype.card_fin] using μ.2) (by simpa [Fintype.card_fin] using ν.2)
      fun r _ _ ↦ heq r))

/-- The unique monic dominance-unitriangular Macdonald polynomial eigenbasis $P_\mu(z \mid q, t)$
for $0 < \|q\| < 1$ and $0 < \|t\| < 1$. -/
noncomputable def macdonaldSymmPoly (n d : ℕ) {q t : ℂ}
    (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (ht0 : 0 < ‖t‖) (ht1 : ‖t‖ < 1) :
    {μ : d.Partition // μ.parts.card ≤ Fintype.card (Fin n)} →
      symmetricHomogeneousSubmodule (Fin n) ℂ d :=
  Classical.choose (existsUnique_macdonaldSymmPoly_aux n d hq0 hq1 ht0 ht1)

/-- Dominance-unitriangular expansion of `macdonaldSymmPoly` in the monomial symmetric basis. -/
theorem macdonaldSymmPoly_unitriangular (n d : ℕ) {q t : ℂ}
    (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (ht0 : 0 < ‖t‖) (ht1 : ‖t‖ < 1)
    (μ : {μ : d.Partition // μ.parts.card ≤ Fintype.card (Fin n)}) :
    macdonaldSymmPoly n d hq0 hq1 ht0 ht1 μ - msymmBasis (Fin n) ℂ d μ ∈
      Submodule.span ℂ (msymmBasis (Fin n) ℂ d '' {ν | ν < μ}) :=
  (Classical.choose_spec (existsUnique_macdonaldSymmPoly_aux n d hq0 hq1 ht0 ht1)).1 μ |>.1

/-- **Simultaneous eigenfunction equation for `macdonaldHigherSymmOp`**: every higher Macdonald
operator scales `macdonaldSymmPoly` by $e_r(t^\delta q^\mu)$. -/
theorem macdonaldHigherSymmOp_macdonaldSymmPoly (n d : ℕ) {q t : ℂ}
    (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (ht0 : 0 < ‖t‖) (ht1 : ‖t‖ < 1)
    (μ : {μ : d.Partition // μ.parts.card ≤ Fintype.card (Fin n)}) (r : ℕ) :
    macdonaldHigherSymmOp n r d q t (macdonaldSymmPoly n d hq0 hq1 ht0 ht1 μ) =
      eval (macdonaldSpectralVec n q t (YoungDiagram.ofPartition μ.1)) (esymm (Fin n) ℂ r) •
        macdonaldSymmPoly n d hq0 hq1 ht0 ht1 μ := by
  rw [eval_macdonaldSpectralVec_esymm]
  exact (Classical.choose_spec (existsUnique_macdonaldSymmPoly_aux n d hq0 hq1 ht0 ht1)).1 μ |>.2 r

/-- Uniqueness of the monic dominance-unitriangular Macdonald eigenbasis over $\mathbb{C}$. -/
theorem macdonaldSymmPoly_unique (n d : ℕ) {q t : ℂ}
    (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (ht0 : 0 < ‖t‖) (ht1 : ‖t‖ < 1)
    (P : {μ : d.Partition // μ.parts.card ≤ Fintype.card (Fin n)} →
      symmetricHomogeneousSubmodule (Fin n) ℂ d)
    (htri : ∀ μ, P μ - msymmBasis (Fin n) ℂ d μ ∈
      Submodule.span ℂ (msymmBasis (Fin n) ℂ d '' {ν | ν < μ}))
    (heig : ∀ μ, ∀ r : ℕ, 1 ≤ r → r ≤ n → macdonaldHigherSymmOp n r d q t (P μ) =
      eval (macdonaldSpectralVec n q t (YoungDiagram.ofPartition μ.1)) (esymm (Fin n) ℂ r) •
        P μ) : P = macdonaldSymmPoly n d hq0 hq1 ht0 ht1 := by
  refine (Classical.choose_spec (existsUnique_macdonaldSymmPoly_aux n d hq0 hq1 ht0 ht1)).2 P
    fun μ ↦ ⟨htri μ, fun r ↦ ?_⟩
  rcases eq_or_ne r 0 with rfl | hr0; · simp
  by_cases hrn : r ≤ n
  · rw [← eval_macdonaldSpectralVec_esymm]; exact heig μ r (Nat.pos_of_ne_zero hr0) hrn
  · push Not at hrn; simp [macdonaldHigherSymmOp_gt hrn, macdonaldHigherEigenvalue_gt hrn]

private lemma sub_msymmBasis_mem_span_iff_isDominanceUnitriangular {n d : ℕ}
    (μ : {μ : d.Partition // μ.parts.card ≤ Fintype.card (Fin n)})
    (P : symmetricHomogeneousSubmodule (Fin n) ℂ d) :
    P - msymmBasis (Fin n) ℂ d μ ∈ Submodule.span ℂ (msymmBasis (Fin n) ℂ d '' {ν | ν < μ}) ↔
      IsDominanceUnitriangular μ.1 P.1 := by
  classical
  let b := msymmBasis (Fin n) ℂ d
  let F := univ.filter fun ν : d.Partition ↦ ν.parts.card ≤ Fintype.card (Fin n) ∧
    μ.1.StrictlyDominates ν
  refine ⟨fun hspan ↦ ?_, fun hdom ↦ ?_⟩
  · obtain ⟨t, ht_sub, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun _).mp hspan
    have h' := congrArg Subtype.val hc
    simp only [Submodule.coe_sum, Submodule.coe_smul, coe_msymmBasis, Submodule.coe_sub] at h'
    refine (isDominanceUnitriangular_iff_exists_sum_strictlyDominates μ.2).mpr
      ⟨fun ν ↦ ∑ i ∈ t.attach.filter (fun i ↦ i.1.1 = ν), c i, ?_⟩
    rw [eq_add_of_sub_eq' h'.symm, ← sum_fiberwise_of_maps_to (t := F) fun i _ ↦ by
      obtain ⟨hdom, hne⟩ := DominanceOrder.partition_lt_iff.mp (ht_sub i.2)
      exact mem_filter.mpr ⟨mem_univ _, i.1.2,
        Nat.Partition.strictlyDominates_iff.mpr ⟨hdom, fun h ↦ hne h.symm⟩⟩]
    exact congrArg (_ + ·) (sum_congr rfl fun ν _ ↦ by
      rw [sum_smul]; exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2])
  · obtain ⟨c, hP⟩ := (isDominanceUnitriangular_iff_exists_sum_strictlyDominates μ.2).mp hdom
    rw [show P - b μ = ∑ ν ∈ F.attach, c ν.1 • b ⟨ν.1, (mem_filter.mp ν.2).2.1⟩ by
      ext1; simp only [Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul]
      rw [coe_msymmBasis, hP, add_sub_cancel_left, ← sum_attach F]
      exact sum_congr rfl fun ν _ ↦ by rw [coe_msymmBasis]]
    exact Submodule.sum_mem _ fun ν _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨ν.1, (mem_filter.mp ν.2).2.1⟩, DominanceOrder.partition_lt_iff.mpr (by
        have := Nat.Partition.strictlyDominates_iff.mp (mem_filter.mp ν.2).2.2
        exact ⟨this.1, fun h ↦ this.2 h.symm⟩), rfl⟩)

/-- Every polynomial in `macdonaldSymmPoly` satisfies `TauCeti.IsDominanceUnitriangular`. -/
theorem isDominanceUnitriangular_macdonaldSymmPoly (n d : ℕ) {q t : ℂ}
    (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (ht0 : 0 < ‖t‖) (ht1 : ‖t‖ < 1)
    (μ : {μ : d.Partition // μ.parts.card ≤ Fintype.card (Fin n)}) :
    IsDominanceUnitriangular μ.1 (macdonaldSymmPoly n d hq0 hq1 ht0 ht1 μ).1 :=
  (sub_msymmBasis_mem_span_iff_isDominanceUnitriangular μ _).mp
    (macdonaldSymmPoly_unitriangular n d hq0 hq1 ht0 ht1 μ)

/-- Individual characterization of `macdonaldSymmPoly ... μ` by dominance unitriangularity and
the joint `macdonaldHigherSymmOp` eigenvalues ($1 \le r \le n$). -/
theorem eq_macdonaldSymmPoly_of_isDominanceUnitriangular {n d : ℕ} {q t : ℂ}
    (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (ht0 : 0 < ‖t‖) (ht1 : ‖t‖ < 1)
    (μ : {μ : d.Partition // μ.parts.card ≤ Fintype.card (Fin n)})
    {Q : MvPolynomial (Fin n) ℂ} (hdom : IsDominanceUnitriangular μ.1 Q)
    (heig : ∀ r : ℕ, 1 ≤ r → r ≤ n → macdonaldHigherSymmOp n r d q t ⟨Q, hdom.1⟩ =
      eval (macdonaldSpectralVec n q t (YoungDiagram.ofPartition μ.1)) (esymm (Fin n) ℂ r) •
        ⟨Q, hdom.1⟩) : Q = (macdonaldSymmPoly n d hq0 hq1 ht0 ht1 μ).1 := by
  classical
  let Qs : symmetricHomogeneousSubmodule (Fin n) ℂ d := ⟨Q, hdom.1⟩
  let P' := Function.update (macdonaldSymmPoly n d hq0 hq1 ht0 ht1) μ Qs
  have hval : P' μ = Qs := by simp [P']
  rw [macdonaldSymmPoly_unique n d hq0 hq1 ht0 ht1 P'
    (fun ν ↦ by
      rcases eq_or_ne ν μ with rfl | hν
      · simpa [P'] using (sub_msymmBasis_mem_span_iff_isDominanceUnitriangular ν Qs).mpr hdom
      · simpa [P', hν] using macdonaldSymmPoly_unitriangular n d hq0 hq1 ht0 ht1 ν)
    (fun ν r hr1 hrn ↦ by
      rcases eq_or_ne ν μ with rfl | hν
      · simp only [P', Function.update_self]; exact heig r hr1 hrn
      · simp [P', hν, macdonaldHigherSymmOp_macdonaldSymmPoly n d hq0 hq1 ht0 ht1 ν r])] at hval
  exact congrArg Subtype.val hval.symm

/-- **Simultaneous diagonalization of $\mathcal{D}_r^z$ by monic Macdonald polynomials**:
$\mathcal{D}_r^z P_\mu(z) = e_r(t^\delta q^\mu) P_\mu(z)$ on `MultRegularShiftLocus n q`. -/
theorem evalHom_trigRuijsenaarsOp_macdonaldSymmPoly (n d : ℕ) {q t : ℂ}
    (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (ht0 : 0 < ‖t‖) (ht1 : ‖t‖ < 1)
    (μ : {μ : d.Partition // μ.parts.card ≤ Fintype.card (Fin n)}) (r : ℕ) :
    ShiftDiffOp.evalHom (trigRuijsenaarsOp n q t r)
        (evalOnMultLocus q (macdonaldSymmPoly n d hq0 hq1 ht0 ht1 μ).1) =
      eval (macdonaldSpectralVec n q t (YoungDiagram.ofPartition μ.1)) (esymm (Fin n) ℂ r) •
        evalOnMultLocus q (macdonaldSymmPoly n d hq0 hq1 ht0 ht1 μ).1 := by
  rw [evalHom_trigRuijsenaarsOp_evalOnMultLocus, macdonaldHigherSymmOp_macdonaldSymmPoly,
    Submodule.coe_smul, evalOnMultLocus_smul]

/-- **Vieta generating identity for elementary symmetric polynomials**:
$\sum_{r=0}^n (-u)^r e_r(\xi) = \prod_{i=1}^n (1 - u \xi_i)$. -/
theorem sum_neg_pow_mul_eval_esymm_eq_prod {n : ℕ} {R : Type*} [CommRing R]
    (ξ : Fin n → R) (u : R) :
    (∑ r ∈ range (n + 1), (-u) ^ r * eval ξ (esymm (Fin n) R r)) = ∏ i : Fin n, (1 - u * ξ i) := by
  rw [show (∏ i : Fin n, (1 - u * ξ i)) = ∏ i : Fin n, (-u * ξ i + 1) from
      prod_congr rfl fun _ _ ↦ by ring, prod_add, sum_powerset_eq_sum_range]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [esymm, map_sum, mul_sum]; exact sum_congr rfl fun I hI ↦ by
    rw [prod_const_one, mul_one, prod_mul_distrib, prod_const, (mem_powersetCard.mp hI).2,
      map_prod]; simp

/-- **Generating-operator eigenvalue equation for $\mathcal{D}^z(u)$**:
$\sum_{r=0}^n (-u)^r (\mathcal{D}_r^z P_\mu)(z) = P_\mu(z) \prod_{i=1}^n
(1 - u t^{n - i} q^{\mu_i})$. -/
theorem trigRuijsenaarsGen_macdonaldSymmPoly (n d : ℕ) {q t : ℂ}
    (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (ht0 : 0 < ‖t‖) (ht1 : ‖t‖ < 1)
    (μ : {μ : d.Partition // μ.parts.card ≤ Fintype.card (Fin n)}) (u : ℂ)
    (z : MultRegularShiftLocus n q) :
    (∑ r ∈ range (n + 1), (-u) ^ r * ShiftDiffOp.evalHom (trigRuijsenaarsOp n q t r)
        (evalOnMultLocus q (macdonaldSymmPoly n d hq0 hq1 ht0 ht1 μ).1) z) =
      evalOnMultLocus q (macdonaldSymmPoly n d hq0 hq1 ht0 ht1 μ).1 z *
        ∏ i : Fin n, (1 - u * t ^ (n - 1 - (i : ℕ)) *
          q ^ (YoungDiagram.ofPartition μ.1).rowLen i) := by
  simp_rw [evalHom_trigRuijsenaarsOp_macdonaldSymmPoly, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
    ← sum_mul, sum_neg_pow_mul_eval_esymm_eq_prod, mul_comm _ (evalOnMultLocus q _ z)]
  exact congrArg (_ * ·) (prod_congr rfl fun i _ ↦ by simp [mul_assoc])

/-- Nonvanishing $1 - q^m \ne 0$ for $m \ge 1$ when $\|q\| < 1$. -/
theorem one_sub_pow_ne_zero_of_norm_lt_one {q : ℂ} (hq1 : ‖q‖ < 1) {m : ℕ} (hm : 1 ≤ m) :
    1 - q ^ m ≠ 0 := fun h0 ↦ lt_irrefl (1 : ℝ) (by
  have hp := pow_lt_one₀ (norm_nonneg q) hq1 (Nat.ne_of_gt hm)
  rwa [← norm_pow, ← sub_eq_zero.mp h0, norm_one] at hp)

/-- **Eigenfunction equation for `trigHigherSymmOp` on monic Macdonald polynomials**:
`trigHigherSymmOp` scales $P_\mu$ by $g_l(t^\delta q^\mu)$. -/
theorem trigHigherSymmOp_macdonaldSymmPoly (n l d : ℕ) {q t : ℂ}
    (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (ht0 : 0 < ‖t‖) (ht1 : ‖t‖ < 1)
    (μ : {μ : d.Partition // μ.parts.card ≤ Fintype.card (Fin n)}) :
    trigHigherSymmOp n l d t (norm_pos_iff.mp hq0)
        (fun _ hm _ ↦ one_sub_pow_ne_zero_of_norm_lt_one hq1 hm)
        (macdonaldSymmPoly n d hq0 hq1 ht0 ht1 μ) =
      eval (macdonaldSpectralVec n q t (YoungDiagram.ofPartition μ.1)) (macdonaldHWeight q t l n) •
        macdonaldSymmPoly n d hq0 hq1 ht0 ht1 μ := by
  change trigHigherSymmOpAux n d q t l (macdonaldSymmPoly n d hq0 hq1 ht0 ht1 μ) = _
  set ξ := macdonaldSpectralVec n q t (YoungDiagram.ofPartition μ.1)
  set Pμ := macdonaldSymmPoly n d hq0 hq1 ht0 ht1 μ
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    rcases l with _ | m
    · rw [trigHigherSymmOpAux, LinearMap.id_apply, macdonaldHWeight_zero, map_one, one_smul]
    · simp only [trigHigherSymmOpAux, LinearMap.smul_apply, LinearMap.sum_apply,
        LinearMap.comp_apply]
      rw [show (∑ r ∈ range (m + 1), ((-1 : ℂ) ^ (r + 1) * (1 - t ^ (r + 1) * q ^ (m - r))) •
          macdonaldHigherSymmOp n (r + 1) d q t (trigHigherSymmOpAux n d q t (m - r) Pμ)) =
          (∑ r ∈ range (m + 1), (-1 : ℂ) ^ (r + 1) * (1 - t ^ (r + 1) * q ^ (m - r)) *
            eval ξ (esymm (Fin n) ℂ (r + 1)) * eval ξ (macdonaldHWeight q t (m - r) n)) • Pμ by
        rw [sum_smul]; refine sum_congr rfl fun r _ ↦ ?_
        rw [ih (m - r) (by omega), map_smul, macdonaldHigherSymmOp_macdonaldSymmPoly, smul_smul,
          smul_smul]; congr 1; ring, smul_smul]; congr 1
      have hw := congrArg (eval ξ) (sum_esymm_mul_macdonaldHWeight_wronski t (l := m + 1)
        (fun _ hk _ ↦ one_sub_pow_ne_zero_of_norm_lt_one hq1 hk) n)
      rw [map_sum, map_zero, sum_range_succ'] at hw
      simp only [smul_eq_C_mul, map_mul, eval_C, Nat.sub_zero, pow_zero, one_mul, mul_one,
        esymm_zero, map_one, Nat.succ_sub_succ_eq_sub, ← mul_assoc] at hw
      field_simp [one_sub_pow_ne_zero_of_norm_lt_one hq1 (Nat.succ_pos m)]; linear_combination -hw

/-- **Simultaneous diagonalization of $\mathcal{H}_l^z$ by monic Macdonald polynomials**:
$\mathcal{H}_l^z P_\mu(z) = g_l(t^\delta q^\mu) P_\mu(z)$ on `MultRegularShiftLocus n q`. -/
theorem evalHom_trigHigherOp_macdonaldSymmPoly (n l d : ℕ) {q t : ℂ}
    (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (ht0 : 0 < ‖t‖) (ht1 : ‖t‖ < 1)
    (μ : {μ : d.Partition // μ.parts.card ≤ Fintype.card (Fin n)}) :
    ShiftDiffOp.evalHom (trigHigherOp n q t l)
        (evalOnMultLocus q (macdonaldSymmPoly n d hq0 hq1 ht0 ht1 μ).1) =
      eval (macdonaldSpectralVec n q t (YoungDiagram.ofPartition μ.1)) (macdonaldHWeight q t l n) •
        evalOnMultLocus q (macdonaldSymmPoly n d hq0 hq1 ht0 ht1 μ).1 := by
  rw [evalHom_trigHigherOp_evalOnMultLocus n l d t (norm_pos_iff.mp hq0)
      (fun _ hm _ ↦ one_sub_pow_ne_zero_of_norm_lt_one hq1 hm),
    trigHigherSymmOp_macdonaldSymmPoly, Submodule.coe_smul, evalOnMultLocus_smul]

/-! ### 3. Eigenvalue polynomials $g_l(\xi)$, generating function $G(\xi; u)$, and single-row
Macdonald identity -/

/-- Antidiagonal Wronski recurrence $\sum_{r + s = l} (-1)^r (1 - t^r q^s) e_r(\xi) g_s(\xi) = 0$
for `RuijsenaarsMacdonald.macdonaldHWeight`. -/
theorem macdonaldHWeight_wronski_antidiagonal {K : Type*} [Field K] {q : K} (t : K)
    {l : ℕ} (hq : ∀ k : ℕ, 1 ≤ k → k ≤ l → 1 - q ^ k ≠ 0) (n : ℕ) :
    ∑ rs ∈ antidiagonal l, (-1 : K) ^ rs.1 • (C (1 - t ^ rs.1 * q ^ rs.2) *
      esymm (Fin n) K rs.1 * macdonaldHWeight q t rs.2 n) = 0 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun r s ↦ (-1 : K) ^ r •
    (C (1 - t ^ r * q ^ s) * esymm (Fin n) K r * macdonaldHWeight q t s n))]
  exact sum_esymm_mul_macdonaldHWeight_wronski t hq n

/-- Uniqueness of the eigenvalue polynomials $g_s(\xi)$ from $g_0 = 1$ and the Wronski recurrence
when $1 - q^k \ne 0$ for $1 \le k \le l$. -/
theorem eq_macdonaldHWeight_of_wronski {K : Type*} [Field K] {q : K} (t : K) {l n : ℕ}
    (hq : ∀ k : ℕ, 1 ≤ k → k ≤ l → 1 - q ^ k ≠ 0) (g : ℕ → MvPolynomial (Fin n) K) (hg0 : g 0 = 1)
    (hrec : ∀ m : ℕ, 1 ≤ m → m ≤ l → ∑ rs ∈ antidiagonal m, (-1 : K) ^ rs.1 •
      (C (1 - t ^ rs.1 * q ^ rs.2) * esymm (Fin n) K rs.1 * g rs.2) = 0) :
    ∀ m ≤ l, g m = macdonaldHWeight q t m n := by
  let term (h : ℕ → MvPolynomial (Fin n) K) (r s : ℕ) :=
    (-1 : K) ^ r • (C (1 - t ^ r * q ^ s) * esymm (Fin n) K r * h s)
  intro m hml; induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | k; · rw [hg0, macdonaldHWeight_zero]
    have hw1 := hrec (k + 1) (Nat.succ_pos k) hml
    have hw2 := macdonaldHWeight_wronski_antidiagonal (n := n) t (l := k + 1)
      (fun j hj1 hj2 ↦ hq j hj1 (hj2.trans hml))
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (term g), sum_range_succ',
      sum_congr rfl fun r _ ↦ show term g (r + 1) (k + 1 - (r + 1)) =
        term (fun s ↦ macdonaldHWeight q t s n) (r + 1) (k + 1 - (r + 1)) by
          dsimp only [term]; rw [ih _ (by omega) (by omega)]] at hw1
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (term fun s ↦ macdonaldHWeight q t s n),
      sum_range_succ'] at hw2
    simp only [term, Nat.sub_zero, pow_zero, one_smul, one_mul, esymm_zero] at hw1 hw2
    exact sub_eq_zero.mp (((IsUnit.mk0 _ (hq (k + 1) (Nat.succ_pos k) hml)).map
      C).mul_right_eq_zero.mp (by linear_combination hw1 - hw2))

/-- Analytic complex generating function $G(\xi; u) = \sum_{l=0}^\infty u^l g_l(\xi)$ of
`RuijsenaarsMacdonald.macdonaldHWeight`. -/
noncomputable def macdonaldEigenGenFun (n : ℕ) (q t : ℂ) (ξ : Fin n → ℂ) (u : ℂ) : ℂ :=
  ∑' l : ℕ, u ^ l * eval ξ (macdonaldHWeight q t l n)
/-- Unapplied definitional formula for `macdonaldEigenGenFun`. -/
theorem macdonaldEigenGenFun_def (n : ℕ) (q t : ℂ) (ξ : Fin n → ℂ) (u : ℂ) :
    macdonaldEigenGenFun n q t ξ u = ∑' l : ℕ, u ^ l * eval ξ (macdonaldHWeight q t l n) := by rfl

/-- **Infinite $q$-Pochhammer product formula**
$G(\xi; u) = \prod_{i=1}^n \frac{(t u \xi_i; q)_\infty}{(u \xi_i; q)_\infty}$. -/
theorem macdonaldEigenGenFun_eq_prod_qPochhammerInf {n : ℕ} {q t u : ℂ} (hq : ‖q‖ < 1)
    {ξ : Fin n → ℂ} (hξ : ∀ i : Fin n, ‖u * ξ i‖ < 1) :
    macdonaldEigenGenFun n q t ξ u =
      ∏ i : Fin n, qPochhammerInf (t * u * ξ i) q / qPochhammerInf (u * ξ i) q := by
  rw [macdonaldEigenGenFun_def]
  simp_rw [mul_comm (u ^ _), tsum_eval_macdonaldHWeight_mul_pow hq hξ, mul_assoc]

/-- **Analytic $q$-difference functional equation**
$E(\xi; u) G(\xi; u) = E(\xi; t u) G(\xi; q u)$ on $\|u \xi_i\| < 1$. -/
theorem macdonaldEigenGenFun_qdiff_mul {n : ℕ} {q t u : ℂ} (hq : ‖q‖ < 1)
    {ξ : Fin n → ℂ} (hξ : ∀ i : Fin n, ‖u * ξ i‖ < 1) :
    (∏ i : Fin n, (1 - u * ξ i)) * macdonaldEigenGenFun n q t ξ u =
      (∏ i : Fin n, (1 - t * u * ξ i)) * macdonaldEigenGenFun n q t ξ (q * u) := by
  have hqξ (i : Fin n) : ‖(q * u) * ξ i‖ < 1 := by
    rw [mul_assoc, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hq.le).trans_lt (hξ i)
  rw [macdonaldEigenGenFun_eq_prod_qPochhammerInf hq hξ,
    macdonaldEigenGenFun_eq_prod_qPochhammerInf hq hqξ, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  have h1 : 1 - u * ξ i ≠ 0 := sub_ne_zero.mpr fun h ↦
    lt_irrefl (1 : ℝ) (by simpa [← h] using hξ i)
  rw [mul_div_assoc', qPochhammerInf_eq_mul_shift hq (u * ξ i),
    show u * ξ i * q = q * u * ξ i by ring, mul_div_mul_left _ _ h1,
    qPochhammerInf_eq_mul_shift hq (t * u * ξ i),
    show t * u * ξ i * q = t * (q * u) * ξ i by ring, mul_div_assoc', mul_assoc]

/-- **Quotient form of the analytic $q$-difference functional equation**:
$G(\xi; u) = \left(\prod_{i=1}^n \frac{1 - t u \xi_i}{1 - u \xi_i}\right) G(\xi; q u)$. -/
theorem macdonaldEigenGenFun_qdiff_div {n : ℕ} {q t u : ℂ} (hq : ‖q‖ < 1)
    {ξ : Fin n → ℂ} (hξ : ∀ i : Fin n, ‖u * ξ i‖ < 1) :
    macdonaldEigenGenFun n q t ξ u =
      (∏ i : Fin n, (1 - t * u * ξ i) / (1 - u * ξ i)) * macdonaldEigenGenFun n q t ξ (q * u) := by
  have hne : (∏ i : Fin n, (1 - u * ξ i)) ≠ 0 := prod_ne_zero_iff.mpr fun i _ ↦
    sub_ne_zero.mpr fun h ↦ lt_irrefl (1 : ℝ) (by simpa [← h] using hξ i)
  rw [prod_div_distrib, div_mul_eq_mul_div, eq_div_iff hne, mul_comm,
    macdonaldEigenGenFun_qdiff_mul hq hξ]

private lemma prod_one_sub_staircase_eq_qPochhammer (n : ℕ) (u t : ℂ) :
    (∏ i : Fin n, (1 - u * t ^ (n - 1 - (i : ℕ)))) = qPochhammer u t n := by
  rw [show (∏ i : Fin n, (1 - u * t ^ (n - 1 - (i : ℕ)))) =
      ∏ i : Fin n, (1 - u * t ^ (Fin.revPerm i : ℕ)) from prod_congr rfl fun i _ ↦ by
      have hi := i.isLt; simp [Fin.val_rev, show n - 1 - (i : ℕ) = n - (i + 1) by omega],
    Equiv.prod_comp Fin.revPerm (fun i : Fin n ↦ 1 - u * t ^ (i : ℕ)),
    Fin.prod_univ_eq_prod_range (fun k ↦ 1 - u * t ^ k) n, ← qPochhammer_def]

private lemma sum_powerset_trigRuijsenaarsCoeff (n : ℕ) {q : ℂ} (t u : ℂ)
    (z : MultRegularShiftLocus n q) :
    (∑ I ∈ (univ : Finset (Fin n)).powerset, (-u) ^ I.card * trigRuijsenaarsCoeff t q I z) =
      qPochhammer u t n := by
  let μ₀ : {μ : (0 : ℕ).Partition // μ.parts.card ≤ Fintype.card (Fin n)} :=
    ⟨Nat.Partition.indiscrete 0, by simp⟩
  have heig_r (r : ℕ) : ShiftDiffOp.evalHom (trigRuijsenaarsOp n q t r) 1 z =
      macdonaldHigherEigenvalue n r q t (YoungDiagram.ofPartition μ₀.1) := by
    have hspan := macdonaldHigherSymmOp_msymmBasis_sub_mem_span n r 0 q t μ₀
    rw [show {ν : {μ : (0 : ℕ).Partition // μ.parts.card ≤ Fintype.card (Fin n)} | ν < μ₀} = ∅
        by ext ν; simp [Subsingleton.elim ν μ₀], Set.image_empty, Submodule.span_empty,
      Submodule.mem_bot, sub_eq_zero] at hspan
    have hop : macdonaldHigherSymmOp n r 0 q t =
        macdonaldHigherEigenvalue n r q t (YoungDiagram.ofPartition μ₀.1) • LinearMap.id :=
      (msymmBasis (Fin n) ℂ 0).ext fun ν ↦ by
        rw [Subsingleton.elim ν μ₀, hspan, LinearMap.smul_apply, LinearMap.id_apply]
    simpa [hop] using congrFun (evalHom_trigRuijsenaarsOp_evalOnMultLocus n r 0 q t
      ⟨1, msymm_zero (Fin n) ℂ ▸ msymm_mem_symmetricHomogeneousSubmodule μ₀.1⟩) z
  rw [sum_powerset_eq_sum_range, sum_congr rfl fun r _ ↦
    show (∑ I ∈ (univ : Finset (Fin n)).powersetCard r,
        (-u) ^ I.card * trigRuijsenaarsCoeff t q I z) =
      (-u) ^ r * macdonaldHigherEigenvalue n r q t (YoungDiagram.ofPartition μ₀.1) by
      rw [← heig_r r, evalHom_trigRuijsenaarsOp_apply, mul_sum]
      exact sum_congr rfl fun I hI ↦ by rw [(mem_powersetCard.mp hI).2, Pi.one_apply, mul_one]]
  have hv := sum_neg_pow_mul_eval_esymm_eq_prod
    (macdonaldSpectralVec n q t (YoungDiagram.ofPartition μ₀.1)) u
  simp_rw [eval_macdonaldSpectralVec_esymm, macdonaldSpectralVec_apply,
    show ∀ i : Fin n, (YoungDiagram.ofPartition μ₀.1).rowLen i = 0 from fun i ↦ by
      simp [μ₀, YoungDiagram.rowLen_ofPartition], pow_zero, mul_one] at hv
  rw [hv, prod_one_sub_staircase_eq_qPochhammer]

end

section
open Polynomial (C X evalRingHom eval_C eval_X eq_of_degree_sub_lt_of_eval_finset_eq
  natDegree_sub_le natDegree_sum_le natDegree_C_mul_le natDegree_mul_le natDegree_prod_le
  natDegree_X_le degree_le_natDegree coe_evalRingHom)

private lemma ruijsenaars_linear_poly_identity (m : ℕ) {q t : ℂ} (ht : t ≠ 0) (u : ℂ)
    (z : MultRegularShiftLocus (m + 1) q) :
    (∑ I ∈ (univ : Finset (Fin (m + 1))).powerset,
        C ((-u) ^ I.card * trigRuijsenaarsCoeff t q I z) *
          (∏ i ∈ I, (1 - C (z.1 i) * X)) * (∏ j ∈ univ \ I, (1 - C (t * z.1 j) * X))) =
      C (qPochhammer u t m) * ((∏ i : Fin (m + 1), (1 - C (t * z.1 i) * X)) -
        C (t ^ m * u) * ∏ i : Fin (m + 1), (1 - C (z.1 i) * X)) := by
  classical
  let pts : Finset ℂ := insert 0 (univ.image fun k : Fin (m + 1) ↦ (t * z.1 k)⁻¹)
  let pLin (f : Fin (m + 1) → ℂ) (i : Fin (m + 1)) : Polynomial ℂ := 1 - C (f i) * X
  have hdeg (s : Finset (Fin (m + 1))) (f : Fin (m + 1) → ℂ) :
      (∏ i ∈ s, pLin f i).natDegree ≤ s.card :=
    (natDegree_prod_le s _).trans ((sum_le_sum fun _ _ ↦ (natDegree_sub_le _ _).trans
      (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))).trans_eq (by simp))
  refine eq_of_degree_sub_lt_of_eval_finset_eq pts ?_ fun y hy ↦ ?_
  · rw [card_insert_of_notMem (by simp [ht, MultRegularShiftLocus.coord_ne_zero z]),
      card_image_of_injective _ (fun k₁ k₂ hk ↦ by_contra fun hne ↦
        MultRegularShiftLocus.sub_ne_zero z hne
          (sub_eq_zero.mpr (mul_left_cancel₀ ht (inv_injective hk)))), card_fin]
    refine degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
      (((natDegree_sub_le _ _).trans (max_le ((natDegree_sum_le _ _).trans
        (Finset.sup_le fun I _ ↦ by
          rw [Function.comp_apply, mul_assoc]
          exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans
            ((Nat.add_le_add (hdeg I _) (hdeg _ _)).trans_eq ((card_add_card_compl I).trans
              (card_fin _))))))
        ((natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le
          ((hdeg _ _).trans_eq (card_fin _)) ((natDegree_C_mul_le _ _).trans
            ((hdeg _ _).trans_eq (card_fin _)))))))).trans_lt (Nat.lt_succ_self _)))
  · change evalRingHom y _ = evalRingHom y _
    rcases mem_insert.mp hy with rfl | hy'
    · simp only [map_sum, map_mul, map_sub, map_prod, map_one, coe_evalRingHom, eval_C, eval_X,
        mul_zero, sub_zero, prod_const_one, mul_one]
      rw [sum_powerset_trigRuijsenaarsCoeff, qPochhammer_succ, mul_comm (t ^ m) u]
    · obtain ⟨k, _, rfl⟩ := mem_image.mp hy'
      set yk : ℂ := (t * z.1 k)⁻¹; have hzk := MultRegularShiftLocus.coord_ne_zero z k
      have h1k : 1 - t * z.1 k * yk = 0 := by
        dsimp [yk]; rw [mul_inv_cancel₀ (mul_ne_zero ht hzk), sub_self]
      have hzk_eq : 1 - z.1 k * yk = 1 - t⁻¹ := by dsimp [yk]; field_simp [ht, hzk]
      have hlin (x) : 1 - z.1 x * yk = t⁻¹ * ((t * z.1 k - z.1 x) / z.1 k) ∧
          1 - t * z.1 x * yk = (z.1 k - z.1 x) / z.1 k :=
        ⟨by dsimp [yk]; field_simp [ht, hzk], by dsimp [yk]; field_simp [ht, hzk]⟩
      simp only [map_sum, map_mul, map_sub, map_prod, map_one, coe_evalRingHom, eval_C, eval_X]
      rw [prod_eq_zero (mem_univ k) h1k, zero_sub, Fin.prod_univ_succAbove _ k, hzk_eq,
        prod_congr rfl fun a _ ↦ (hlin _).1, prod_mul_distrib, prod_const, card_fin,
        show qPochhammer u t m * -(t ^ m * u * ((1 - t⁻¹) * ((t⁻¹) ^ m *
            ∏ a : Fin m, (t * z.1 k - z.1 (k.succAbove a)) / z.1 k))) =
          (-u) * (1 - t⁻¹) * (∏ a : Fin m, (t * z.1 k - z.1 (k.succAbove a)) / z.1 k) *
            qPochhammer u t m by
          have htm : t ^ m * (t⁻¹) ^ m = 1 := by rw [← mul_pow, mul_inv_cancel₀ ht, one_pow]
          linear_combination -(qPochhammer u t m * u * (1 - t⁻¹) *
            (∏ a : Fin m, (t * z.1 k - z.1 (k.succAbove a)) / z.1 k)) * htm]
      let e : Fin m ↪ Fin (m + 1) := ⟨k.succAbove, Fin.succAbove_right_injective⟩
      have hz_mem := mem_multRegularShiftLocus_iff.mp z.2
      let z' : MultRegularShiftLocus m q := ⟨z.1 ∘ k.succAbove, mem_multRegularShiftLocus_iff.mpr
        ⟨fun a p ↦ hz_mem.1 (k.succAbove a) p, fun a b hab p ↦
          hz_mem.2 (k.succAbove a) (k.succAbove b) (Fin.succAbove_right_injective.ne hab) p⟩⟩
      rw [← sum_filter_add_sum_filter_not _ (fun I ↦ k ∈ I), add_comm,
        sum_eq_zero (fun I hI ↦ by rw [prod_eq_zero (mem_sdiff.mpr
          ⟨mem_univ k, (mem_filter.mp hI).2⟩) h1k, mul_zero]), zero_add,
        ← sum_powerset_trigRuijsenaarsCoeff m t u z', mul_sum]
      refine (sum_nbij (fun J : Finset (Fin m) ↦ insert k (J.map e)) (fun _ _ ↦ by simp)
        (fun _ _ _ _ h ↦ by ext a; simpa [e, Fin.succAbove_ne] using Finset.ext_iff.mp h (e a))
        (fun I hI ↦ ⟨univ.filter (fun a ↦ e a ∈ I), mem_powerset.mpr (subset_univ _), ext fun x ↦ by
          rcases eq_or_ne x k with rfl | hxk
          · simp [(mem_filter.mp hI).2, e, Fin.succAbove_ne]
          · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hxk; simp [e, Fin.succAbove_ne]⟩)
        fun J _ ↦ ?_).symm
      have hk_not : k ∉ J.map e := by simp [e, Fin.succAbove_ne]
      have hIc : univ \ insert k (J.map e) = (univ \ J).map e := ext fun x ↦ by
        rcases eq_or_ne x k with rfl | hxk; · simp [e, Fin.succAbove_ne]
        obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hxk; simp [e, Fin.succAbove_ne]
      rw [trigRuijsenaarsCoeff_apply, trigRuijsenaarsCoeff_apply, hIc,
        card_insert_of_notMem hk_not, card_map, pow_succ',
        show (J.card + 1).choose 2 = J.card + J.card.choose 2 by
          rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm],
        pow_add, prod_insert hk_not, prod_insert hk_not, hzk_eq]
      simp_rw [prod_map, prod_congr rfl fun a _ ↦ (hlin (e a)).1, prod_mul_distrib, prod_const]
      have hall : t ^ J.card * (t⁻¹) ^ J.card * (((∏ b ∈ univ \ J, (t * z.1 k - z.1 (e b)) /
            (z.1 k - z.1 (e b))) * ∏ b ∈ univ \ J, (1 - t * z.1 (e b) * yk)) *
            ∏ a ∈ J, (t * z.1 k - z.1 (e a)) / z.1 k) =
          ∏ a : Fin m, (t * z.1 k - z.1 (k.succAbove a)) / z.1 k := by
        rw [← mul_pow, mul_inv_cancel₀ ht, one_pow, one_mul, ← prod_mul_distrib,
          prod_congr rfl fun b _ ↦ show ((t * z.1 k - z.1 (e b)) / (z.1 k - z.1 (e b))) *
            (1 - t * z.1 (e b) * yk) = (t * z.1 k - z.1 (e b)) / z.1 k by
            rw [(hlin (e b)).2]; exact div_mul_div_cancel₀ (MultRegularShiftLocus.sub_ne_zero z
              (Fin.succAbove_ne k b).symm)]
        exact prod_sdiff (subset_univ J)
      dsimp only [z', e, Function.comp_apply, Function.Embedding.coeFn_mk] at hall ⊢
      linear_combination -((-u) * (1 - t⁻¹) * ((-u) ^ J.card * (t ^ J.card.choose 2 *
        ∏ a ∈ J, ∏ b ∈ univ \ J, (t * z.1 (k.succAbove a) - z.1 (k.succAbove b)) /
          (z.1 (k.succAbove a) - z.1 (k.succAbove b))))) * hall
end

/-- The single-row partition $(l)$ inside `{μ : l.Partition // μ.parts.card ≤ Fintype.card (Fin n)}`
for $n \ge 1$ and any $l \in \mathbb{N}$. -/
def singleRowPartition {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    {μ : l.Partition // μ.parts.card ≤ Fintype.card (Fin n)} :=
  ⟨Nat.Partition.indiscrete l, by
    rw [Fintype.card_fin]; rcases eq_or_ne l 0 with rfl | hl
    · simp
    · rw [Nat.Partition.indiscrete_parts hl, Multiset.card_singleton]; exact hn⟩
/-- Underlying partition of `singleRowPartition hn l`. -/
@[simp, grind =] theorem coe_singleRowPartition {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    (singleRowPartition hn l).1 = Nat.Partition.indiscrete l := by rfl

private lemma rowLen_ofPartition_indiscrete (l i : ℕ) :
    (YoungDiagram.ofPartition (Nat.Partition.indiscrete l)).rowLen i = if i = 0 then l else 0 := by
  rw [YoungDiagram.rowLen_ofPartition]
  rcases eq_or_ne l 0 with rfl | hl
  · rw [show (Nat.Partition.indiscrete 0).parts = 0 from by ext x; simp [Nat.Partition.indiscrete],
      Multiset.sort_zero]; rcases i with _ | _ <;> simp
  · rw [Nat.Partition.indiscrete_parts hl, Multiset.sort_singleton]; rcases i with _ | _ <;> simp

section
open PowerSeries (C X mk rescale rescale_C rescale_X rescale_rescale coeff coeff_C_mul coeff_rescale
  coeff_mk isUnit_iff_constantCoeff)

private lemma sum_gen_macdonaldHWeight_apply {m : ℕ} {q t : ℂ} (hq1 : ‖q‖ < 1) (ht0 : 0 < ‖t‖)
    (l : ℕ) (u : ℂ) (z : MultRegularShiftLocus (m + 1) q) :
    (∑ r ∈ range (m + 2), (-u) ^ r * ShiftDiffOp.evalHom (trigRuijsenaarsOp (m + 1) q t r)
        (evalOnMultLocus q (macdonaldHWeight q t l (m + 1))) z) =
      qPochhammer u t m * (1 - t ^ m * q ^ l * u) *
        MvPolynomial.eval z.1 (macdonaldHWeight q t l (m + 1)) := by
  let F := qBinomialSeries q t
  let G (w : Fin (m + 1) → ℂ) : PowerSeries ℂ :=
    mk fun k ↦ MvPolynomial.eval w (macdonaldHWeight q t k (m + 1))
  let Pt : PowerSeries ℂ := ∏ i : Fin (m + 1), (1 - C (t * z.1 i) * X)
  have hPt_shift (I : Finset (Fin (m + 1))) : Pt * G (multQShiftPoint z (indicatorVec I)).1 =
      (∏ i ∈ I, (1 - C (z.1 i) * X)) * (∏ j ∈ univ \ I, (1 - C (t * z.1 j) * X)) * G z.1 := by
    simp only [Pt, G, macdonaldHWeight_eval_powerSeries_eq_prod]
    rw [← prod_mul_distrib, prod_congr rfl fun i _ ↦ show (1 - C (t * z.1 i) * X) *
        rescale ((multQShiftPoint z (indicatorVec I)).1 i) F =
        (if i ∈ I then 1 - C (z.1 i) * X else 1 - C (t * z.1 i) * X) * rescale (z.1 i) F by
        by_cases hi : i ∈ I
        · simp only [coe_multQShiftPoint_apply, indicatorVec_apply, hi, ↓reduceIte, pow_one]
          simpa [map_mul, map_sub, map_one, rescale_C, rescale_X, rescale_rescale, ← mul_assoc]
            using congrArg (rescale (z.1 i)) (((qBinomialSeries_iff_qdiff t
              (fun _ hk ↦ one_sub_pow_ne_zero_of_norm_lt_one hq1 hk) F).mpr rfl).2.symm)
        · simp [hi], prod_mul_distrib, ← prod_filter_mul_prod_filter_not univ (· ∈ I),
      show univ.filter (· ∈ I) = I by ext; simp,
      show univ.filter (fun i ↦ i ∉ I) = univ \ I by ext; simp]
    exact congrArg (· * _) (congrArg₂ (· * ·) (prod_congr rfl fun i hi ↦ by simp [hi])
      (prod_congr rfl fun i hi ↦ by simp [(mem_sdiff.mp hi).2]))
  have hps_eq : (∑ I ∈ (univ : Finset (Fin (m + 1))).powerset,
        C ((-u) ^ I.card * trigRuijsenaarsCoeff t q I z) *
          G (multQShiftPoint z (indicatorVec I)).1) =
      C (qPochhammer u t m) * (G z.1 - C (t ^ m * u) * rescale q (G z.1)) := by
    refine ((isUnit_iff_constantCoeff.mpr (by simp [Pt, map_prod])) : IsUnit Pt).mul_left_cancel ?_
    have hG_res : rescale q (G z.1) = G (multQShiftPoint z (indicatorVec univ)).1 := by
      simp only [G, macdonaldHWeight_eval_powerSeries_eq_prod, map_prod]
      exact prod_congr rfl fun i _ ↦ by rw [rescale_rescale]; simp [mul_comm]
    have hU := hPt_shift univ
    simp only [sdiff_self, bot_eq_empty, prod_empty, mul_one] at hU
    rw [mul_sum, sum_congr rfl fun I _ ↦ by rw [mul_left_comm Pt, hPt_shift I]]
    simp_rw [← mul_assoc]
    rw [← sum_mul, show Pt * C (qPochhammer u t m) * (G z.1 - C (t ^ m * u) * rescale q (G z.1)) =
        C (qPochhammer u t m) * (Pt - C (t ^ m * u) * ∏ i : Fin (m + 1), (1 - C (z.1 i) * X)) *
          G z.1 by rw [hG_res]; linear_combination -C (qPochhammer u t m) * C (t ^ m * u) * hU]
    congr 1; simpa only [Pt, map_sum, map_mul, map_sub, map_prod, map_one,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X] using
      congrArg (Polynomial.eval₂RingHom C X) (ruijsenaars_linear_poly_identity m
        (norm_pos_iff.mp ht0) u z)
  have hcoeff := congrArg (coeff l) hps_eq
  simp only [map_sum, coeff_C_mul, coeff_rescale, map_sub, G, coeff_mk] at hcoeff
  rw [sum_powerset_eq_sum_range, sum_congr rfl fun r _ ↦ show
      (∑ I ∈ (univ : Finset (Fin (m + 1))).powersetCard r, (-u) ^ I.card *
        trigRuijsenaarsCoeff t q I z * MvPolynomial.eval (multQShiftPoint z (indicatorVec I)).1
          (macdonaldHWeight q t l (m + 1))) = (-u) ^ r *
      ShiftDiffOp.evalHom (trigRuijsenaarsOp (m + 1) q t r)
        (evalOnMultLocus q (macdonaldHWeight q t l (m + 1))) z by
      rw [evalHom_trigRuijsenaarsOp_apply, mul_sum]
      exact sum_congr rfl fun I hI ↦ by
        rw [(mem_powersetCard.mp hI).2, evalOnMultLocus_apply]; ring] at hcoeff
  linear_combination hcoeff
end

section
open MvPolynomial

/-- **Single-row Macdonald identity**: for $n \ge 1$, $0 < \|q\| < 1$, $0 < \|t\| < 1$, and any
$l \in \mathbb{N}$, $g_l(\xi) = \frac{(t; q)_l}{(q; q)_l}\, P_{(l)}(\xi \mid q, t)$. -/
theorem macdonaldHWeight_eq_qPochhammer_div_smul_macdonaldSymmPoly {n : ℕ} (hn : 1 ≤ n) (l : ℕ)
    {q t : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (ht0 : 0 < ‖t‖) (ht1 : ‖t‖ < 1) :
    (macdonaldHWeight q t l n : MvPolynomial (Fin n) ℂ) =
      (qPochhammer t q l / qPochhammer q q l) •
        (macdonaldSymmPoly n l hq0 hq1 ht0 ht1 (singleRowPartition hn l)).1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  set rowL := singleRowPartition hn l; set c := qPochhammer t q l / qPochhammer q q l
  have hqP_ne {a : ℂ} (ha : ‖a‖ < 1) : qPochhammer a q l ≠ 0 :=
    qPochhammer_ne_zero_iff.mpr fun k _ hk ↦ lt_irrefl (1 : ℝ) (by
      have hlt : ‖a * q ^ k‖ < 1 := by
        rw [norm_mul, norm_pow]; exact (mul_le_of_le_one_right (norm_nonneg a)
          (pow_le_one₀ (norm_nonneg q) hq1.le)).trans_lt ha
      rwa [hk, norm_one] at hlt)
  have hc_ne : c ≠ 0 := div_ne_zero (hqP_ne ht1) (hqP_ne hq1)
  let Q : MvPolynomial (Fin (m + 1)) ℂ := c⁻¹ • macdonaldHWeight q t l (m + 1)
  have hQ_mem : Q ∈ symmetricHomogeneousSubmodule (Fin (m + 1)) ℂ l :=
    Submodule.smul_mem _ c⁻¹ (macdonaldHWeight_mem_symmetricHomogeneousSubmodule q t l (m + 1))
  have hcoeff_g :
      (macdonaldHWeight q t l (m + 1)).coeff (partWeight (Fin (m + 1)) rowL.1) = c := by
    let w := partWeight (Fin (m + 1)) rowL.1
    let i0 : Fin (m + 1) :=
      (Fintype.equivFin (Fin (m + 1))).symm ⟨0, (Fintype.card_fin (m + 1)).symm ▸ Nat.succ_pos m⟩
    have hw_apply (j : Fin (m + 1)) : w j = if j = i0 then l else 0 := by
      rw [partWeight_apply, coe_singleRowPartition, rowLen_ofPartition_indiscrete]
      exact if_congr ⟨fun h0 ↦ (Fintype.equivFin (Fin (m + 1))).injective
        (by rw [Equiv.apply_symm_apply]; exact Fin.ext h0), fun hj ↦ by subst hj; simp [i0]⟩ rfl rfl
    rw [macdonaldHWeight_def, coeff_sum, sum_eq_single (fun j ↦ w j)]
    · rw [coeff_C_mul, coeff_prod_X_pow, ite_eq_left_iff.mpr (fun h ↦
          absurd (Finsupp.ext fun j ↦ by simp [w]) h), mul_one, ← mul_prod_erase _ _ (mem_univ i0),
        show qPochhammer t q (w i0) / qPochhammer q q (w i0) = c by simp [hw_apply, c],
        prod_eq_one fun j hj ↦ by simp [hw_apply, ne_of_mem_erase hj], mul_one]
    · exact fun ν _ hν_ne ↦ by
        rw [coeff_C_mul, coeff_prod_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd (_root_.funext fun j
          ↦ by simpa [w] using (congrFun (congrArg DFunLike.coe h) j).symm) hν_ne, mul_zero]
    · exact fun hnot ↦ absurd (by simp [mem_piAntidiag, hw_apply]) hnot
  have hQ_dom : IsDominanceUnitriangular rowL.1 Q := by
    rw [isDominanceUnitriangular_iff]
    refine ⟨hQ_mem, by simp [Q, hcoeff_g, inv_mul_cancel₀ hc_ne],
      fun ν _ hndom ↦ False.elim (hndom ?_)⟩
    rw [Nat.Partition.dominates_iff]; rintro (_ | k); · simp
    rcases eq_or_ne l 0 with rfl | hl; · simp [Subsingleton.elim ν rowL.1]
    rw [coe_singleRowPartition, Nat.Partition.indiscrete_parts hl, Multiset.sort_singleton,
      List.take_succ_cons, List.take_nil, List.sum_singleton]
    exact ((List.take_sublist _ _).sum_le_sum fun _ _ ↦ Nat.zero_le _).trans_eq
      (Nat.Partition.sum_sort_parts ν)
  have hQ_eig : ∀ r : ℕ, 1 ≤ r → r ≤ m + 1 → macdonaldHigherSymmOp (m + 1) r l q t ⟨Q, hQ_mem⟩ =
      eval (macdonaldSpectralVec (m + 1) q t (YoungDiagram.ofPartition rowL.1))
        (esymm (Fin (m + 1)) ℂ r) • ⟨Q, hQ_mem⟩ := by
    intro r _ hr_le; apply Subtype.ext; apply evalOnMultLocus_injective (norm_pos_iff.mp hq0)
    rw [← evalHom_trigRuijsenaarsOp_evalOnMultLocus]; ext z
    simp only [Submodule.coe_smul, evalOnMultLocus_apply, smul_eq_C_mul, map_mul, eval_C]
    let ξ := macdonaldSpectralVec (m + 1) q t (YoungDiagram.ofPartition rowL.1)
    have hprod_ξ (u : ℂ) : (∏ i : Fin (m + 1), (1 - u * ξ i)) =
        qPochhammer u t m * (1 - t ^ m * q ^ l * u) := by
      rw [Fin.prod_univ_succ, show 1 - u * ξ 0 = 1 - t ^ m * q ^ l * u by
        simp only [ξ, rowL, macdonaldSpectralVec_apply, coe_singleRowPartition, Fin.val_zero,
          Nat.sub_zero, Nat.add_sub_cancel]; rw [rowLen_ofPartition_indiscrete]; simp; ring,
        show (∏ j : Fin m, (1 - u * ξ j.succ)) = qPochhammer u t m by
          rw [← prod_one_sub_staircase_eq_qPochhammer m u t]
          exact prod_congr rfl fun j _ ↦ by
            simp only [ξ, rowL, macdonaldSpectralVec_apply, coe_singleRowPartition, Fin.val_succ,
              Nat.add_sub_cancel, Nat.sub_sub]; rw [rowLen_ofPartition_indiscrete]; simp [add_comm],
        mul_comm]
    have hpoly_eq : (∑ k ∈ range (m + 2), Polynomial.C (ShiftDiffOp.evalHom
        (trigRuijsenaarsOp (m + 1) q t k) (evalOnMultLocus q Q) z) * Polynomial.X ^ k) =
        ∑ k ∈ range (m + 2), Polynomial.C (eval ξ (esymm (Fin (m + 1)) ℂ k) * eval z.1 Q) *
          Polynomial.X ^ k := Polynomial.funext fun v ↦ by
      change Polynomial.evalRingHom v _ = Polynomial.evalRingHom v _
      simp only [map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        Polynomial.eval_X]
      rw [show (∑ k ∈ range (m + 2), ShiftDiffOp.evalHom (trigRuijsenaarsOp (m + 1) q t k)
            (evalOnMultLocus q Q) z * v ^ k) = c⁻¹ * ∑ k ∈ range (m + 2), (-(-v)) ^ k *
            ShiftDiffOp.evalHom (trigRuijsenaarsOp (m + 1) q t k)
              (evalOnMultLocus q (macdonaldHWeight q t l (m + 1))) z by
        rw [mul_sum]; refine sum_congr rfl fun k _ ↦ ?_
        simp only [Q, evalOnMultLocus_smul, map_smul, Pi.smul_apply, smul_eq_mul, neg_neg]; ring,
        sum_gen_macdonaldHWeight_apply hq1 ht0 l (-v) z, ← hprod_ξ (-v),
        ← sum_neg_pow_mul_eval_esymm_eq_prod ξ (-v)]
      simp only [Q, smul_eq_C_mul, map_mul, eval_C, neg_neg, mul_sum, sum_mul]
      exact sum_congr rfl fun k _ ↦ by ring
    simpa only [map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, sum_ite_eq,
      mem_range, Nat.lt_succ_of_le hr_le, ↓reduceIte] using
      congrArg (Polynomial.lcoeff ℂ r) hpoly_eq
  rw [← eq_macdonaldSymmPoly_of_isDominanceUnitriangular hq0 hq1 ht0 ht1 rowL hQ_dom hQ_eig,
    smul_smul, mul_inv_cancel₀ hc_ne, one_smul]

/-! ### 4. Analytic generating operator $\mathcal{H}^z(u)$ on monic Macdonald polynomials -/

/-- **Analytic generating-operator eigenfunction identity (`HasSum` form)**: for $0 < \|q\| < 1$,
$0 < \|t\| < 1$, and $\|u (t^\delta q^\mu)_i\| < 1$, $\sum_{l=0}^\infty u^l (\mathcal{H}_l^z
P_\mu)(z)$ equals $P_\mu(z) \prod_{i=0}^{n-1}
\frac{(u t^{n - i} q^{\mu_i}; q)_\infty}{(u t^{n - 1 - i} q^{\mu_i}; q)_\infty}$. -/
theorem hasSum_trigHigherOp_macdonaldSymmPoly (n d : ℕ) {q t u : ℂ}
    (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (ht0 : 0 < ‖t‖) (ht1 : ‖t‖ < 1)
    (μ : {μ : d.Partition // μ.parts.card ≤ Fintype.card (Fin n)})
    (hu : ∀ i : Fin n, ‖u * macdonaldSpectralVec n q t (YoungDiagram.ofPartition μ.1) i‖ < 1)
    (z : MultRegularShiftLocus n q) :
    HasSum (fun l : ℕ ↦ u ^ l * ShiftDiffOp.evalHom (trigHigherOp n q t l)
        (evalOnMultLocus q (macdonaldSymmPoly n d hq0 hq1 ht0 ht1 μ).1) z)
      (evalOnMultLocus q (macdonaldSymmPoly n d hq0 hq1 ht0 ht1 μ).1 z * ∏ i : Fin n,
        qPochhammerInf (u * t ^ (n - (i : ℕ)) * q ^ (YoungDiagram.ofPartition μ.1).rowLen i) q /
        qPochhammerInf (u * t ^ (n - 1 - (i : ℕ)) * q ^ (YoungDiagram.ofPartition μ.1).rowLen i)
          q) := by
  have hsum := ((hasSum_eval_macdonaldHWeight_mul_pow (t := t) hq1 hu).mul_left
    (evalOnMultLocus q (macdonaldSymmPoly n d hq0 hq1 ht0 ht1 μ).1 z)).congr_fun
    (g := fun l : ℕ ↦ u ^ l * ShiftDiffOp.evalHom (trigHigherOp n q t l)
      (evalOnMultLocus q (macdonaldSymmPoly n d hq0 hq1 ht0 ht1 μ).1) z) fun l ↦ by
    rw [evalHom_trigHigherOp_macdonaldSymmPoly, Pi.smul_apply, smul_eq_mul]; ring
  convert hsum using 2; refine prod_congr rfl fun i _ ↦ ?_
  have hexp : (n - 1 - (i : ℕ)) + 1 = n - (i : ℕ) := by have := i.isLt; omega
  simp only [macdonaldSpectralVec_apply]; congr 1
  · congr 1; rw [← hexp, pow_succ']; ring
  · congr 1; ring

/-- **Analytic generating-operator eigenfunction identity (`tsum` form)** for
$\mathcal{H}^z(u) P_\mu(z)$. -/
theorem tsum_trigHigherOp_macdonaldSymmPoly (n d : ℕ) {q t u : ℂ}
    (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (ht0 : 0 < ‖t‖) (ht1 : ‖t‖ < 1)
    (μ : {μ : d.Partition // μ.parts.card ≤ Fintype.card (Fin n)})
    (hu : ∀ i : Fin n, ‖u * macdonaldSpectralVec n q t (YoungDiagram.ofPartition μ.1) i‖ < 1)
    (z : MultRegularShiftLocus n q) :
    (∑' l : ℕ, u ^ l * ShiftDiffOp.evalHom (trigHigherOp n q t l)
        (evalOnMultLocus q (macdonaldSymmPoly n d hq0 hq1 ht0 ht1 μ).1) z) =
      evalOnMultLocus q (macdonaldSymmPoly n d hq0 hq1 ht0 ht1 μ).1 z * ∏ i : Fin n,
        qPochhammerInf (u * t ^ (n - (i : ℕ)) * q ^ (YoungDiagram.ofPartition μ.1).rowLen i) q /
        qPochhammerInf (u * t ^ (n - 1 - (i : ℕ)) * q ^ (YoungDiagram.ofPartition μ.1).rowLen i)
          q :=
  (hasSum_trigHigherOp_macdonaldSymmPoly n d hq0 hq1 ht0 ht1 μ hu z).tsum_eq

/-! ### 5. Concrete non-vacuity witness at $n = 2$, $d = 2$, $q = 1/2$, $t = 1/3$ -/

/-- Membership of $(1, 3) \in \mathbb{C}^2$ in `MultRegularShiftLocus 2 (1 / 2)`. -/
theorem mem_multRegularShiftLocus_fin2_witness :
    (![1, 3] : Fin 2 → ℂ) ∈ MultRegularShiftLocus 2 (1 / 2) := by
  rw [mem_multRegularShiftLocus_iff_of_ne_zero (by norm_num)]
  have h01 (k : ℤ) : (1 : ℂ) ≠ (1 / 2 : ℂ) ^ k * 3 := fun h ↦ by
    have hn := congrArg norm h
    simp only [norm_one, norm_mul, norm_zpow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num,
      show ‖(3 : ℂ)‖ = (3 : ℝ) by norm_num] at hn
    rcases le_or_gt 0 k with hk | hk
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk; rw [zpow_natCast] at hn
      rcases m with _ | _ | m' <;> [norm_num at hn; norm_num at hn;
        linarith [pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
          (show 2 ≤ m' + 2 by omega)]]
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -((m + 1 : ℕ) : ℤ) := ⟨(-k - 1).toNat, by push_cast; omega⟩
      rw [zpow_neg, zpow_natCast, one_div, inv_pow, inv_inv] at hn
      linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ m + 1 by omega)]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i j hij k h ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  · exact h01 k h
  · refine h01 (-k) ?_
    simp only [Fin.mk_one, Fin.zero_eta, Matrix.cons_val_one, Matrix.cons_val_zero, mul_one] at h
    rw [h, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero]

/-- Concrete intended-domain witness at $n = 2$, $d = 2$, $q = 1/2$, $t = 1/3$, $u = 1/5$, and
$z = (1, 3) \in \mathrm{MultRegularShiftLocus}\,2\,(1/2)$. -/
theorem trigMacdonald_fin2_witness :
    let hq0 : (0 : ℝ) < ‖(1 / 2 : ℂ)‖ := by norm_num
    let hq1 : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
    let ht0 : (0 : ℝ) < ‖(1 / 3 : ℂ)‖ := by norm_num
    let ht1 : ‖(1 / 3 : ℂ)‖ < 1 := by norm_num
    let row2 := singleRowPartition (by decide : 1 ≤ 2) 2
    let z0 : MultRegularShiftLocus 2 (1 / 2) := ⟨![1, 3], mem_multRegularShiftLocus_fin2_witness⟩
    let P2 := macdonaldSymmPoly 2 2 hq0 hq1 ht0 ht1 row2
    evalOnMultLocus (1 / 2) P2.1 z0 ≠ 0 ∧
      ShiftDiffOp.evalHom (trigRuijsenaarsOp 2 (1 / 2) (1 / 3) 1)
          (evalOnMultLocus (1 / 2) P2.1) z0 = (13 / 12 : ℂ) * evalOnMultLocus (1 / 2) P2.1 z0 ∧
      (∑' l : ℕ, (1 / 5 : ℂ) ^ l * ShiftDiffOp.evalHom (trigHigherOp 2 (1 / 2) (1 / 3) l)
          (evalOnMultLocus (1 / 2) P2.1) z0) = evalOnMultLocus (1 / 2) P2.1 z0 *
          ((qPochhammerInf (1 / 180) (1 / 2) / qPochhammerInf (1 / 60) (1 / 2)) *
            (qPochhammerInf (1 / 15) (1 / 2) / qPochhammerInf (1 / 5) (1 / 2))) := by
  intro hq0 hq1 ht0 ht1 row2 z0 P2
  have hev_g2 : eval z0.1 (macdonaldHWeight (1 / 2 : ℂ) (1 / 3) 2 2) ≠ 0 := by
    rw [eval_macdonaldHWeight, show (univ : Finset (Fin 2)).piAntidiag 2 =
        {![2, 0], ![1, 1], ![0, 2]} by decide,
      sum_insert (by decide), sum_insert (by decide), sum_singleton]
    simp [Fin.prod_univ_two, z0, qPochhammer_def, prod_range_succ]; norm_num
  have hP2_ne : evalOnMultLocus (1 / 2) P2.1 z0 ≠ 0 := fun h0 ↦ hev_g2 <| by
    have hev := congrArg (eval z0.1)
      (macdonaldHWeight_eq_qPochhammer_div_smul_macdonaldSymmPoly (by decide : 1 ≤ 2) 2
        hq0 hq1 ht0 ht1)
    rw [smul_eq_C_mul, map_mul, eval_C] at hev
    exact hev.trans (by dsimp [P2, row2] at h0; rw [evalOnMultLocus_apply] at h0; rw [h0, mul_zero])
  have heig1 : eval (macdonaldSpectralVec 2 (1 / 2) (1 / 3) (YoungDiagram.ofPartition row2.1))
      (esymm (Fin 2) ℂ 1) = 13 / 12 := by
    rw [esymm_one, map_sum, Fin.sum_univ_two]
    simp only [macdonaldSpectralVec_apply, eval_X, Fin.val_zero, Fin.val_one, row2,
      coe_singleRowPartition]
    rw [rowLen_ofPartition_indiscrete, rowLen_ofPartition_indiscrete]; simp; norm_num
  have hu_lt (i : Fin 2) : ‖(1 / 5 : ℂ) * macdonaldSpectralVec 2 (1 / 2) (1 / 3)
      (YoungDiagram.ofPartition row2.1) i‖ < 1 := by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, macdonaldSpectralVec_apply, Fin.val_zero,
      Fin.val_one, row2, coe_singleRowPartition] <;>
      rw [rowLen_ofPartition_indiscrete] <;> simp <;> norm_num
  refine ⟨hP2_ne, ?_, ?_⟩
  · simpa only [Pi.smul_apply, smul_eq_mul, heig1] using
      congrFun (evalHom_trigRuijsenaarsOp_macdonaldSymmPoly 2 2 hq0 hq1 ht0 ht1 row2 1) z0
  · have ht := tsum_trigHigherOp_macdonaldSymmPoly 2 2 (u := 1 / 5) hq0 hq1 ht0 ht1 row2 hu_lt z0
    rw [Fin.prod_univ_two] at ht
    simp only [Fin.val_zero, Fin.val_one, row2, coe_singleRowPartition,
      rowLen_ofPartition_indiscrete, ↓reduceIte, Nat.one_ne_zero] at ht
    exact ht.trans (by congr 1; congr 1 <;> congr 1 <;> congr 1 <;> norm_num)

end

end Papers.arxiv_2012_03135
