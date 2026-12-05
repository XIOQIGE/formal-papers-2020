module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Carbone, Lamberto Rondoni,
   "Necessary and sufficient conditions for time reversal symmetry in presence of magnetic
   fields", arXiv:2008.05193 (v1), https://arxiv.org/abs/2008.05193, DOI:
   https://doi.org/10.3390/sym12081336. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2008_05193.TimeReversalOps

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimal Coupling to a Vector Potential and Gauge-Equivalence Conditions

This module formalizes the minimal-coupling Hamiltonian conditions and gauge-equivalence
characterization of time-reversal invariance from Sections 2.2 and 2.3 of Carbone and Rondoni
(`arXiv:2008.05193v1`).

## Main declarations

* `Papers.arxiv_2008_05193.minimalCouplingKinetic`,
  `Papers.arxiv_2008_05193.hamiltonian`:
  single-particle minimal-coupling kinetic energy
  $\lVert \boldsymbol{p} - q\boldsymbol{A}(\boldsymbol{x})\rVert^2 / (2m)$
  and $N$-particle Hamiltonian (Eqs. (2.9), (2.21)).
* `Papers.arxiv_2008_05193.TimeReversalOp.vecFieldAct`:
  vector-field transformation $(\mathcal{M}' \boldsymbol{A})(\boldsymbol{x}) =
  \mathcal{M}_M \boldsymbol{A}(\mathcal{M}_M \boldsymbol{x})$ (Eq. (2.39)).
* `Papers.arxiv_2008_05193.diag_minimalCoupling_sq_iff`,
  `Papers.arxiv_2008_05193.swapXY_minimalCoupling_sq_iff`:
  necessary and sufficient component conditions $A_k^T = -s_k A_k$ (Proposition 2.2, Eq. (2.24))
  and swap analogues (Eq. (2.33)) without gauge transformation.
* `Papers.arxiv_2008_05193.diag_minimalCoupling_gauge_sq_iff`,
  `Papers.arxiv_2008_05193.swapXY_minimalCoupling_gauge_sq_iff`:
  necessary and sufficient component conditions $A_k^T = -s_k(A_k + \partial_k G)$
  (Proposition 2.3, Eqs. (2.27), (2.35)) admitting a scalar gauge function $G$.
* `Papers.arxiv_2008_05193.IsCoulombGauge`, `Papers.arxiv_2008_05193.GaugeEquivalent`,
  `Papers.arxiv_2008_05193.curlReal_eq_of_gaugeEquivalent`:
  Coulomb gauge $\nabla \cdot \boldsymbol{A} = 0$ (Eq. (2.36)), $C^2$ gauge equivalence classes
  $[\boldsymbol{A}]$, and curl invariance under gauge transformations.
* `Papers.arxiv_2008_05193.prop_2_1_gauge_tri_iff`:
  characterization of gauge-invariant time-reversal symmetry via
  $\mathcal{M}' \boldsymbol{A} \in [-\boldsymbol{A}]$ (Proposition 2.4, Eq. (2.39)).
* `Papers.arxiv_2008_05193.landauGaugeY`, `Papers.arxiv_2008_05193.landauGaugeX`,
  `Papers.arxiv_2008_05193.symmetricGaugeZ`:
  constant-field gauge examples (Eqs. (2.31)–(2.34) and Section 2.3).

## Source correspondence

Corresponds to `template.tex` (`arXiv:2008.05193v1`):
* Eqs. (2.9), (2.21)–(2.23): `minimalCouplingKinetic`, `hamiltonian`,
  `minimalCoupling_sq_phaseMap_eq`.
* Proposition 2.2, Eqs. (2.24), (2.33): `minimalCoupling_sq_iff`, `diag_minimalCoupling_sq_iff`,
  `swapXY_minimalCoupling_sq_iff`.
* Proposition 2.3, Eqs. (2.26)–(2.28), (2.35):
  `diag_minimalCoupling_gauge_sq_iff`, `swapXY_minimalCoupling_gauge_sq_iff`.
* Eqs. (2.31)–(2.34): `landauGaugeY_diag_strict_iff`, `landauGaugeY_swapXY_strict_false`,
  `symmetricGaugeZ_swapXY_strict`.
* Proposition 2.4, Eqs. (2.36)–(2.39): `IsCoulombGauge`, `GaugeEquivalent`,
  `prop_2_1_gauge_tri_iff`, `gaugeEquivalent_landauGaugeY_landauGaugeX`.
-/

public section

namespace Papers.arxiv_2008_05193

open MeasureTheory

/-- Single-particle minimal-coupling kinetic energy
$\lVert \boldsymbol{p} - q\boldsymbol{A}(\boldsymbol{x})\rVert^2 / (2m)$ (Eqs. (2.9), (2.21)). -/
noncomputable def minimalCouplingKinetic (q m : ℝ) (A : Euclid3 → Euclid3)
    (γ : SinglePhasePoint) : ℝ :=
  ‖γ.2 - q • A γ.1‖ ^ 2 / (2 * m)

@[simp] lemma minimalCouplingKinetic_apply (q m : ℝ) (A : Euclid3 → Euclid3)
    (x p : Euclid3) :
    minimalCouplingKinetic q m A (x, p) = ‖p - q • A x‖ ^ 2 / (2 * m) := by
  simp [minimalCouplingKinetic]

/-- Total $N$-particle Hamiltonian with static vector potential $\boldsymbol{A}$ and general
potential $U(\boldsymbol{X}, \boldsymbol{P}, \boldsymbol{C})$ (Eq. (2.9)). -/
noncomputable def hamiltonian {N : ℕ} (q m : Fin N → ℝ) (A : Euclid3 → Euclid3)
    (U : PhaseSpace N → ℝ) (Γ : PhaseSpace N) : ℝ :=
  (∑ i : Fin N, minimalCouplingKinetic (q i) (m i) A (Γ i)) + U Γ

@[simp] lemma hamiltonian_apply {N : ℕ} (q m : Fin N → ℝ) (A : Euclid3 → Euclid3)
    (U : PhaseSpace N → ℝ) (Γ : PhaseSpace N) :
    hamiltonian q m A U Γ =
      (∑ i : Fin N, minimalCouplingKinetic (q i) (m i) A (Γ i)) + U Γ := by
  simp [hamiltonian]

/-- Action of a generalized time-reversal operation $\mathcal{M}_M$ on a 3D vector field
$\boldsymbol{A} : \mathbb{R}^3 \to \mathbb{R}^3$:
$(\mathcal{M}' \boldsymbol{A})(\boldsymbol{x}) =
\mathcal{M}_M \boldsymbol{A}(\mathcal{M}_M \boldsymbol{x})$ (Eq. (2.39), `template.tex:396`). -/
def TimeReversalOp.vecFieldAct (op : TimeReversalOp) (A : Euclid3 → Euclid3)
    (x : Euclid3) : Euclid3 :=
  matMulEuclid3 op.matrix (A (matMulEuclid3 op.matrix x))

@[simp] lemma TimeReversalOp.vecFieldAct_apply (op : TimeReversalOp) (A : Euclid3 → Euclid3)
    (x : Euclid3) :
    op.vecFieldAct A x = matMulEuclid3 op.matrix (A (matMulEuclid3 op.matrix x)) := by
  simp [TimeReversalOp.vecFieldAct]

theorem TimeReversalOp.vecFieldAct_involutive (op : TimeReversalOp)
    (A : Euclid3 → Euclid3) (x : Euclid3) :
    op.vecFieldAct (op.vecFieldAct A) x = A x := by
  simp [TimeReversalOp.vecFieldAct, matMulEuclid3_involutive op.matrix_sq_eq_one]

lemma TimeReversalOp.vecFieldAct_neg (op : TimeReversalOp)
    (A : Euclid3 → Euclid3) (x : Euclid3) :
    op.vecFieldAct (fun y ↦ -A y) x = -op.vecFieldAct A x := by
  simp [TimeReversalOp.vecFieldAct]

lemma TimeReversalOp.vecFieldAct_add (op : TimeReversalOp)
    (A₁ A₂ : Euclid3 → Euclid3) (x : Euclid3) :
    op.vecFieldAct (fun y ↦ A₁ y + A₂ y) x = op.vecFieldAct A₁ x + op.vecFieldAct A₂ x := by
  simp [TimeReversalOp.vecFieldAct]

lemma TimeReversalOp.vecFieldAct_sub (op : TimeReversalOp)
    (A₁ A₂ : Euclid3 → Euclid3) (x : Euclid3) :
    op.vecFieldAct (fun y ↦ A₁ y - A₂ y) x = op.vecFieldAct A₁ x - op.vecFieldAct A₂ x := by
  simp [TimeReversalOp.vecFieldAct]

/-- Identity (Eqs. (2.22)–(2.23)): under $\mathcal{T}(\boldsymbol{x}, \boldsymbol{p}) =
(\mathcal{M}_M \boldsymbol{x}, -\mathcal{M}_M \boldsymbol{p})$, the squared canonical momentum
$\lVert \boldsymbol{p}' - q\boldsymbol{A}(\boldsymbol{x}')\rVert^2$ equals
$\lVert \boldsymbol{p} + q(\mathcal{M}'\boldsymbol{A})(\boldsymbol{x})\rVert^2$. -/
theorem minimalCoupling_sq_phaseMap_eq (op : TimeReversalOp) (q : ℝ)
    (A : Euclid3 → Euclid3) (x p : Euclid3) :
    ‖(op.phaseMap (x, p)).2 - q • A (op.phaseMap (x, p)).1‖ ^ 2 =
      ‖p + q • op.vecFieldAct A x‖ ^ 2 := by
  have hvec : (op.phaseMap (x, p)).2 - q • A (op.phaseMap (x, p)).1 =
      -matMulEuclid3 op.matrix (p + q • op.vecFieldAct A x) := by
    simp [TimeReversalOp.phaseMap_fst, TimeReversalOp.phaseMap_snd, TimeReversalOp.vecFieldAct,
      matMulEuclid3_involutive op.matrix_sq_eq_one, sub_eq_add_neg, add_comm]
  rw [hvec, norm_neg, op.norm_matMul]

/-- Algebraic equivalence (Proposition 2.2, Eqs. (2.23)–(2.24)): for $q \neq 0$ and fixed
$\boldsymbol{x}$, $\lVert \boldsymbol{p} + q\boldsymbol{u}\rVert^2 =
\lVert \boldsymbol{p} - q\boldsymbol{v}\rVert^2$ holds for all $\boldsymbol{p} \in \mathbb{R}^3$
if and only if $\boldsymbol{u} = -\boldsymbol{v}$. -/
theorem norm_add_smul_sq_eq_norm_sub_smul_sq_iff {q : ℝ} (hq : q ≠ 0) (u v : Euclid3) :
    (∀ p : Euclid3, ‖p + q • u‖ ^ 2 = ‖p - q • v‖ ^ 2) ↔ u = -v := by
  constructor
  · intro hall
    have h0 := hall 0
    simp only [zero_add, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h0
    have hnorm_sq : ‖u‖ ^ 2 = ‖v‖ ^ 2 := mul_left_cancel₀ (pow_ne_zero 2 hq) h0
    have hlin : ∀ p : Euclid3, @inner ℝ Euclid3 _ p (u + v) = 0 := by
      intro p
      have hp := hall p
      rw [norm_add_sq_real, norm_sub_sq_real,
        norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, hnorm_sq,
        inner_smul_right, inner_smul_right] at hp
      rw [inner_add_right]
      have hmul : 2 * q * (@inner ℝ Euclid3 _ p u + @inner ℝ Euclid3 _ p v) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero hq)
    have hsum_zero : u + v = 0 := by
      have hself := hlin (u + v)
      rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hself
      exact hself
    exact eq_neg_of_add_eq_zero_left hsum_zero
  · rintro rfl p
    simp [sub_eq_add_neg]

/-- Matrix-level necessary and sufficient condition for strict minimal-coupling invariance
without gauge transformation (Proposition 2.2): for $q \neq 0$,
$\lVert \boldsymbol{p}' - q\boldsymbol{A}(\boldsymbol{x}')\rVert^2 =
\lVert \boldsymbol{p} - q\boldsymbol{A}(\boldsymbol{x})\rVert^2$ for all $\boldsymbol{p}$
iff $(\mathcal{M}' \boldsymbol{A})(\boldsymbol{x}) = -\boldsymbol{A}(\boldsymbol{x})$. -/
theorem minimalCoupling_sq_iff (op : TimeReversalOp) {q : ℝ} (hq : q ≠ 0)
    (A : Euclid3 → Euclid3) (x : Euclid3) :
    (∀ p : Euclid3, ‖(op.phaseMap (x, p)).2 - q • A (op.phaseMap (x, p)).1‖ ^ 2 =
      ‖p - q • A x‖ ^ 2) ↔ op.vecFieldAct A x = -A x := by
  simp_rw [minimalCoupling_sq_phaseMap_eq]
  exact norm_add_smul_sq_eq_norm_sub_smul_sq_iff hq (op.vecFieldAct A x) (A x)

/-- Proposition 2.2 (Eq. (2.24)): for a diagonal time-reversal operation
$\mathcal{M}_d = \mathrm{diag}(s_1, s_2, s_3)$ and $q \neq 0$, strict invariance of the
minimal-coupling kinetic term for all $\boldsymbol{p} \in \mathbb{R}^3$ is equivalent to
$A_1^T = -s_1 A_1$, $A_2^T = -s_2 A_2$, $A_3^T = -s_3 A_3$. -/
theorem diag_minimalCoupling_sq_iff (s₁ s₂ s₃ : Bool) {q : ℝ} (hq : q ≠ 0)
    (A : Euclid3 → Euclid3) (x : Euclid3) :
    (∀ p : Euclid3,
      ‖((TimeReversalOp.diag s₁ s₂ s₃).phaseMap (x, p)).2 -
        q • A ((TimeReversalOp.diag s₁ s₂ s₃).phaseMap (x, p)).1‖ ^ 2 =
      ‖p - q • A x‖ ^ 2) ↔
    let xT := matMulEuclid3 (TimeReversalOp.diag s₁ s₂ s₃).matrix x
    A xT 0 = -signVal s₁ * A x 0 ∧
      A xT 1 = -signVal s₂ * A x 1 ∧
      A xT 2 = -signVal s₃ * A x 2 := by
  rw [minimalCoupling_sq_iff _ hq]
  rw [WithLp.ext_iff, funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  simp only [TimeReversalOp.vecFieldAct_apply, TimeReversalOp.matMul_diag,
    PiLp.neg_apply, Matrix.cons_val_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · have := congrArg (signVal s₁ * ·) h0
      simpa [← mul_assoc, neg_mul] using this
    · have := congrArg (signVal s₂ * ·) h1
      simpa [← mul_assoc, neg_mul] using this
    · have := congrArg (signVal s₃ * ·) h2
      simpa [← mul_assoc, neg_mul] using this
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp [h0, h1, h2, ← mul_assoc]

/-- Swap necessary and sufficient condition (Eq. (2.33)): for $\mathcal{M}_{xy}$ and $q \neq 0$,
strict invariance of the minimal-coupling kinetic term for all $\boldsymbol{p} \in \mathbb{R}^3$
is equivalent to $A_1^T = -s_P A_2$, $A_2^T = -s_P A_1$, $A_3^T = -s_3 A_3$. -/
theorem swapXY_minimalCoupling_sq_iff (sP s₃ : Bool) {q : ℝ} (hq : q ≠ 0)
    (A : Euclid3 → Euclid3) (x : Euclid3) :
    (∀ p : Euclid3,
      ‖((TimeReversalOp.swapXY sP s₃).phaseMap (x, p)).2 -
        q • A ((TimeReversalOp.swapXY sP s₃).phaseMap (x, p)).1‖ ^ 2 =
      ‖p - q • A x‖ ^ 2) ↔
    let xT := matMulEuclid3 (TimeReversalOp.swapXY sP s₃).matrix x
    A xT 0 = -signVal sP * A x 1 ∧
      A xT 1 = -signVal sP * A x 0 ∧
      A xT 2 = -signVal s₃ * A x 2 := by
  rw [minimalCoupling_sq_iff _ hq]
  rw [WithLp.ext_iff, funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  simp only [TimeReversalOp.vecFieldAct_apply, TimeReversalOp.matMul_swapXY,
    PiLp.neg_apply, Matrix.cons_val_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · have := congrArg (signVal sP * ·) h1
      simpa [← mul_assoc, neg_mul] using this
    · have := congrArg (signVal sP * ·) h0
      simpa [← mul_assoc, neg_mul] using this
    · have := congrArg (signVal s₃ * ·) h2
      simpa [← mul_assoc, neg_mul] using this
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp [h0, h1, h2, ← mul_assoc]

/-- Proposition 2.3 (Eqs. (2.27)–(2.28)): admitting a scalar gauge function $G$,
for diagonal $\mathcal{M}_d = \mathrm{diag}(s_1, s_2, s_3)$ and $q \neq 0$,
$\lVert \boldsymbol{p}' - q\boldsymbol{A}(\boldsymbol{x}')\rVert^2 =
\lVert \boldsymbol{p} - q(\boldsymbol{A}(\boldsymbol{x}) + \nabla G(\boldsymbol{x}))\rVert^2$
for all $\boldsymbol{p}$ iff $A_k^T = -s_k(A_k + \partial_k G)$ for $k = 0, 1, 2$. -/
theorem diag_minimalCoupling_gauge_sq_iff (s₁ s₂ s₃ : Bool) {q : ℝ} (hq : q ≠ 0)
    (A : Euclid3 → Euclid3) (G : Euclid3 → ℝ) (x : Euclid3) :
    (∀ p : Euclid3,
      ‖((TimeReversalOp.diag s₁ s₂ s₃).phaseMap (x, p)).2 -
        q • A ((TimeReversalOp.diag s₁ s₂ s₃).phaseMap (x, p)).1‖ ^ 2 =
      ‖p - q • (A x + gradReal G x)‖ ^ 2) ↔
    let xT := matMulEuclid3 (TimeReversalOp.diag s₁ s₂ s₃).matrix x
    A xT 0 = -signVal s₁ * (A x 0 + partialDerivReal 0 G x) ∧
      A xT 1 = -signVal s₂ * (A x 1 + partialDerivReal 1 G x) ∧
      A xT 2 = -signVal s₃ * (A x 2 + partialDerivReal 2 G x) := by
  simp_rw [minimalCoupling_sq_phaseMap_eq]
  rw [norm_add_smul_sq_eq_norm_sub_smul_sq_iff hq]
  rw [WithLp.ext_iff, funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  simp only [TimeReversalOp.vecFieldAct_apply, TimeReversalOp.matMul_diag,
    PiLp.neg_apply, PiLp.add_apply, gradReal_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · have := congrArg (signVal s₁ * ·) h0
      simp only [← mul_assoc, signVal_mul_self, one_mul] at this
      exact this.trans (by ring)
    · have := congrArg (signVal s₂ * ·) h1
      simp only [← mul_assoc, signVal_mul_self, one_mul] at this
      exact this.trans (by ring)
    · have := congrArg (signVal s₃ * ·) h2
      simp [← mul_assoc, signVal_mul_self] at this
      simp only [partialDerivReal_apply]
      exact this.trans (by ring)
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp [h0, h1, h2, ← mul_assoc]

/-- Swap gauge-matching condition (Eq. (2.35)): for $\mathcal{M}_{xy}$ and $q \neq 0$,
$\lVert \boldsymbol{p}' - q\boldsymbol{A}(\boldsymbol{x}')\rVert^2 =
\lVert \boldsymbol{p} - q(\boldsymbol{A}(\boldsymbol{x}) + \nabla G(\boldsymbol{x}))\rVert^2$
for all $\boldsymbol{p}$ iff $A_1^T = -s_P(A_2 + \partial_y G)$,
$A_2^T = -s_P(A_1 + \partial_x G)$, $A_3^T = -s_3(A_3 + \partial_z G)$. -/
theorem swapXY_minimalCoupling_gauge_sq_iff (sP s₃ : Bool) {q : ℝ} (hq : q ≠ 0)
    (A : Euclid3 → Euclid3) (G : Euclid3 → ℝ) (x : Euclid3) :
    (∀ p : Euclid3,
      ‖((TimeReversalOp.swapXY sP s₃).phaseMap (x, p)).2 -
        q • A ((TimeReversalOp.swapXY sP s₃).phaseMap (x, p)).1‖ ^ 2 =
      ‖p - q • (A x + gradReal G x)‖ ^ 2) ↔
    let xT := matMulEuclid3 (TimeReversalOp.swapXY sP s₃).matrix x
    A xT 0 = -signVal sP * (A x 1 + partialDerivReal 1 G x) ∧
      A xT 1 = -signVal sP * (A x 0 + partialDerivReal 0 G x) ∧
      A xT 2 = -signVal s₃ * (A x 2 + partialDerivReal 2 G x) := by
  simp_rw [minimalCoupling_sq_phaseMap_eq]
  rw [norm_add_smul_sq_eq_norm_sub_smul_sq_iff hq]
  rw [WithLp.ext_iff, funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  simp only [TimeReversalOp.vecFieldAct_apply, TimeReversalOp.matMul_swapXY,
    PiLp.neg_apply, PiLp.add_apply, gradReal_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · have := congrArg (signVal sP * ·) h1
      simp only [← mul_assoc, signVal_mul_self, one_mul] at this
      exact this.trans (by ring)
    · have := congrArg (signVal sP * ·) h0
      simp only [← mul_assoc, signVal_mul_self, one_mul] at this
      exact this.trans (by ring)
    · have := congrArg (signVal s₃ * ·) h2
      simp [← mul_assoc, signVal_mul_self] at this
      simp only [partialDerivReal_apply]
      exact this.trans (by ring)
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp [h0, h1, h2, ← mul_assoc]

/-- Coulomb gauge condition $\nabla \cdot \boldsymbol{A} = 0$ (Eq. (2.36)). -/
def IsCoulombGauge (A : Euclid3 → Euclid3) : Prop :=
  ∀ x : Euclid3, divReal A x = 0

/-- Gauge equivalence class $[\boldsymbol{A}]$ (`template.tex:411`): two vector potentials
$\boldsymbol{A}_1, \boldsymbol{A}_2 : \mathbb{R}^3 \to \mathbb{R}^3$ are gauge-equivalent if
$\boldsymbol{A}_1 - \boldsymbol{A}_2 = \nabla G$ for a $C^2$ scalar function
$G : \mathbb{R}^3 \to \mathbb{R}$. -/
def GaugeEquivalent (A₁ A₂ : Euclid3 → Euclid3) : Prop :=
  ∃ G : Euclid3 → ℝ, ContDiff ℝ 2 G ∧ ∀ x : Euclid3, A₁ x - A₂ x = gradReal G x

lemma gaugeEquivalent_iff (A₁ A₂ : Euclid3 → Euclid3) :
    GaugeEquivalent A₁ A₂ ↔
      ∃ G : Euclid3 → ℝ, ContDiff ℝ 2 G ∧ ∀ x : Euclid3, A₁ x - A₂ x = gradReal G x :=
  Iff.rfl

private lemma fderiv_zero_fn_apply (x v : Euclid3) :
    (fderiv ℝ (fun _ : Euclid3 ↦ (0 : ℝ)) x) v = 0 := by
  simp

theorem gaugeEquivalent_refl (A : Euclid3 → Euclid3) : GaugeEquivalent A A := by
  refine ⟨fun _ ↦ 0, contDiff_const, fun x ↦ ?_⟩
  ext j
  simp [gradReal_apply, partialDerivReal_apply]

theorem gaugeEquivalent_symm {A₁ A₂ : Euclid3 → Euclid3} (h : GaugeEquivalent A₁ A₂) :
    GaugeEquivalent A₂ A₁ := by
  rcases h with ⟨G, hG, hgrad⟩
  refine ⟨fun y ↦ -G y, hG.neg, fun x ↦ ?_⟩
  have h1 := hgrad x
  ext j
  have hcj := congr_fun (congrArg WithLp.ofLp h1) j
  simp only [PiLp.sub_apply, gradReal_apply, partialDerivReal_apply] at hcj ⊢
  rw [fderiv_fun_neg, neg_apply]
  linarith

theorem gaugeEquivalent_trans {A₁ A₂ A₃ : Euclid3 → Euclid3}
    (h₁₂ : GaugeEquivalent A₁ A₂) (h₂₃ : GaugeEquivalent A₂ A₃) :
    GaugeEquivalent A₁ A₃ := by
  rcases h₁₂ with ⟨G₁, hG₁, hgrad₁⟩
  rcases h₂₃ with ⟨G₂, hG₂, hgrad₂⟩
  refine ⟨fun y ↦ G₁ y + G₂ y, hG₁.add hG₂, fun x ↦ ?_⟩
  have ha := hgrad₁ x
  have hb := hgrad₂ x
  ext j
  have hca := congr_fun (congrArg WithLp.ofLp ha) j
  have hcb := congr_fun (congrArg WithLp.ofLp hb) j
  simp only [PiLp.sub_apply, gradReal_apply, partialDerivReal_apply] at hca hcb ⊢
  rw [fderiv_fun_add (hG₁.differentiable (by norm_num) x) (hG₂.differentiable (by norm_num) x),
    add_apply]
  linarith

private lemma partialDerivReal_comm_of_contDiff2 {G : Euclid3 → ℝ} (hG : ContDiff ℝ 2 G)
    (i j : Fin 3) (x : Euclid3) :
    partialDerivReal i (partialDerivReal j G) x = partialDerivReal j (partialDerivReal i G) x := by
  have hx : ContDiffAt ℝ 2 G x := hG.contDiffAt
  have hd : DifferentiableAt ℝ (fderiv ℝ G) x :=
    (hx.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hfj : partialDerivReal j G = fun y ↦ fderiv ℝ G y (EuclideanSpace.single j 1) :=
    funext fun y ↦ partialDerivReal_apply j G y
  have hfi : partialDerivReal i G = fun y ↦ fderiv ℝ G y (EuclideanSpace.single i 1) :=
    funext fun y ↦ partialDerivReal_apply i G y
  simp only [partialDerivReal_apply]
  rw [hfj, hfi]
  have h1 : fderiv ℝ (fun y ↦ fderiv ℝ G y (EuclideanSpace.single j 1)) x
      (EuclideanSpace.single i 1) =
      fderiv ℝ (fderiv ℝ G) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  have h2 : fderiv ℝ (fun y ↦ fderiv ℝ G y (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single j 1) =
      fderiv ℝ (fderiv ℝ G) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h1, h2]
  exact (hx.isSymmSndFDerivAt (by norm_num)).eq _ _

/-- The curl of any $C^2$ scalar gradient vanishes identically:
$\nabla \times (\nabla G) = 0$. -/
theorem curlReal_gradReal_eq_zero {G : Euclid3 → ℝ} (hG : ContDiff ℝ 2 G) (x : Euclid3) :
    curlReal (gradReal G) x = 0 := by
  ext j
  fin_cases j
  · simp only [Fin.zero_eta, curlReal_apply_zero, gradReal_apply, PiLp.zero_apply]
    rw [partialDerivReal_comm_of_contDiff2 hG 1 2 x, sub_self]
  · simp only [Fin.mk_one, curlReal_apply_one, gradReal_apply, PiLp.zero_apply]
    rw [partialDerivReal_comm_of_contDiff2 hG 2 0 x, sub_self]
  · simp only [Fin.reduceFinMk, curlReal_apply_two, gradReal_apply, PiLp.zero_apply]
    rw [partialDerivReal_comm_of_contDiff2 hG 0 1 x, sub_self]

/-- Gauge-equivalent vector potentials produce the same magnetic field
$\boldsymbol{B} = \nabla \times \boldsymbol{A}$ (`template.tex:411`). -/
theorem curlReal_eq_of_gaugeEquivalent {A₁ A₂ : Euclid3 → Euclid3}
    (hA₂ : ContDiff ℝ 1 A₂) (h : GaugeEquivalent A₁ A₂) (x : Euclid3) :
    curlReal A₁ x = curlReal A₂ x := by
  rcases h with ⟨G, hG, hgrad⟩
  have hA₁eq : A₁ = fun y ↦ A₂ y + gradReal G y := by
    funext y
    exact sub_eq_iff_eq_add'.mp (hgrad y)
  have hdA₂ : ∀ j : Fin 3, DifferentiableAt ℝ (fun y ↦ A₂ y j) x :=
    fun j ↦ (contDiff_coord hA₂ j).differentiable one_ne_zero x
  have hdG : ∀ j : Fin 3, DifferentiableAt ℝ (fun y ↦ gradReal G y j) x :=
    fun j ↦ (contDiff_coord (contDiff_gradReal_of_le hG (by norm_num)) j).differentiable
      one_ne_zero x
  have hp : ∀ k j : Fin 3,
      partialDerivReal k (fun y ↦ A₁ y j) x =
        partialDerivReal k (fun y ↦ A₂ y j) x + partialDerivReal k (fun y ↦ gradReal G y j) x := by
    intro k j
    have hfun : (fun y ↦ A₁ y j) = fun y ↦ A₂ y j + gradReal G y j := by
      funext y
      simp [hA₁eq]
    rw [partialDerivReal_apply, hfun, fderiv_fun_add (hdA₂ j) (hdG j),
      add_apply, partialDerivReal_apply, partialDerivReal_apply]
  have hcurlG := curlReal_gradReal_eq_zero hG x
  have hsub : curlReal A₁ x - curlReal A₂ x = curlReal (gradReal G) x := by
    ext j
    fin_cases j
    · simp only [Fin.zero_eta, PiLp.sub_apply, curlReal_apply_zero, hp]
      ring
    · simp only [Fin.mk_one, PiLp.sub_apply, curlReal_apply_one, hp]
      ring
    · simp only [Fin.reduceFinMk, PiLp.sub_apply, curlReal_apply_two, hp]
      ring
  exact sub_eq_zero.mp (hsub.trans hcurlG)

/-- Proposition 2.4 (Eq. (2.39)): for $q \neq 0$, a generalized time-reversal operation
$\mathcal{M}$ preserves the minimal-coupling kinetic energy up to a $C^2$ gauge transformation
$G$ if and only if $(\mathcal{M}' \boldsymbol{A}) \in [-\boldsymbol{A}]$. -/
theorem prop_2_1_gauge_tri_iff (op : TimeReversalOp) {q : ℝ} (hq : q ≠ 0)
    (A : Euclid3 → Euclid3) :
    (∃ G : Euclid3 → ℝ, ContDiff ℝ 2 G ∧
      ∀ x p : Euclid3, ‖(op.phaseMap (x, p)).2 - q • A (op.phaseMap (x, p)).1‖ ^ 2 =
        ‖p - q • (A x + gradReal G x)‖ ^ 2) ↔
    GaugeEquivalent (op.vecFieldAct A) (fun x ↦ -A x) := by
  constructor
  · rintro ⟨G, hG, hinv⟩
    refine ⟨fun y ↦ -G y, hG.neg, fun x ↦ ?_⟩
    have hact : op.vecFieldAct A x = -(A x + gradReal G x) := by
      rw [← norm_add_smul_sq_eq_norm_sub_smul_sq_iff hq]
      intro p
      rw [← minimalCoupling_sq_phaseMap_eq]
      exact hinv x p
    ext j
    have hcj := congr_fun (congrArg WithLp.ofLp hact) j
    simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.add_apply, gradReal_apply,
      partialDerivReal_apply] at hcj ⊢
    rw [fderiv_fun_neg, neg_apply]
    linarith
  · rintro ⟨G, hG, hgrad⟩
    refine ⟨fun y ↦ -G y, hG.neg, fun x p ↦ ?_⟩
    rw [minimalCoupling_sq_phaseMap_eq]
    have hact : ∀ p' : Euclid3,
        ‖p' + q • op.vecFieldAct A x‖ ^ 2 =
          ‖p' - q • (A x + gradReal (fun y ↦ -G y) x)‖ ^ 2 := by
      rw [norm_add_smul_sq_eq_norm_sub_smul_sq_iff hq]
      have hgx := hgrad x
      ext j
      have hcj := congr_fun (congrArg WithLp.ofLp hgx) j
      simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.add_apply, gradReal_apply,
        partialDerivReal_apply] at hcj ⊢
      rw [fderiv_fun_neg, neg_apply]
      linarith
    exact hact p

/-- Multi-particle kinetic gauge invariance (Proposition 2.4, Eq. (2.39)): if
$\mathcal{M}' \boldsymbol{A} \in [-\boldsymbol{A}]$, there exists
$G \in C^2(\mathbb{R}^3, \mathbb{R})$ such that the $N$-particle minimal-coupling kinetic sum
at $\mathcal{M}(\boldsymbol{X}, \boldsymbol{P})$ equals the kinetic sum with gauge-shifted
vector potential $\boldsymbol{A} + \nabla G$. -/
theorem multi_kinetic_gauge_tri {N : ℕ} (op : TimeReversalOp) (q m : Fin N → ℝ)
    (A : Euclid3 → Euclid3)
    (hgauge : GaugeEquivalent (op.vecFieldAct A) (fun x ↦ -A x)) :
    ∃ G : Euclid3 → ℝ, ContDiff ℝ 2 G ∧
      ∀ Γ : PhaseSpace N,
        (∑ i : Fin N, minimalCouplingKinetic (q i) (m i) A (multiPhaseMap (fun _ ↦ op) Γ i)) =
          ∑ i : Fin N,
            minimalCouplingKinetic (q i) (m i) (fun x ↦ A x + gradReal G x) (Γ i) := by
  rcases hgauge with ⟨G, hG, hgrad⟩
  refine ⟨fun y ↦ -G y, hG.neg, fun Γ ↦ ?_⟩
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hgrad_i : op.vecFieldAct A (Γ i).1 = -(A (Γ i).1 + gradReal (fun y ↦ -G y) (Γ i).1) := by
    have hgx := hgrad (Γ i).1
    ext j
    have hcj := congr_fun (congrArg WithLp.ofLp hgx) j
    simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.add_apply, gradReal_apply,
      partialDerivReal_apply] at hcj ⊢
    rw [fderiv_fun_neg, neg_apply]
    linarith
  rw [multiPhaseMap_apply, minimalCouplingKinetic_apply, minimalCouplingKinetic_apply,
    minimalCoupling_sq_phaseMap_eq, hgrad_i, smul_neg, ← sub_eq_add_neg]

/-- Landau gauge $\boldsymbol{A}_1(x, y, z) = (0, A_0 x, 0)$ for a uniform magnetic field along
the $z$-axis (`template.tex:335, 441`). -/
def landauGaugeY (A₀ : ℝ) (x : Euclid3) : Euclid3 :=
  WithLp.toLp 2 ![0, A₀ * x 0, 0]

/-- Alternative Landau gauge $\boldsymbol{A}_2(x, y, z) = (-A_0 y, 0, 0)$ for the same uniform
magnetic field along the $z$-axis (`template.tex:441`). -/
def landauGaugeX (A₀ : ℝ) (x : Euclid3) : Euclid3 :=
  WithLp.toLp 2 ![-A₀ * x 1, 0, 0]

/-- Symmetric gauge $\boldsymbol{A}_{\mathrm{sym}}(x, y, z) = \frac{A_0}{2}(-y, x, 0)$ for a
uniform magnetic field along the $z$-axis (`template.tex:359`). -/
noncomputable def symmetricGaugeZ (A₀ : ℝ) (x : Euclid3) : Euclid3 :=
  WithLp.toLp 2 ![-(A₀ / 2) * x 1, (A₀ / 2) * x 0, 0]

@[simp] private lemma fderiv_const_mul_coord_single (c : ℝ) (i j : Fin 3) (x : Euclid3) :
    (fderiv ℝ (fun y : Euclid3 ↦ c * y j) x) (EuclideanSpace.single i 1) =
      if i = j then c else 0 := by
  have hp : HasFDerivAt (fun y : Euclid3 ↦ y j) (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ).hasFDerivAt
  have hf : HasFDerivAt (fun y : Euclid3 ↦ c * y j)
      (c • (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ)) x :=
    hp.const_mul c
  rw [hf.fderiv]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, eq_comm]

theorem isCoulombGauge_landauGaugeY (A₀ : ℝ) : IsCoulombGauge (landauGaugeY A₀) := by
  intro x
  simp [divReal_apply, Fin.sum_univ_three, landauGaugeY, partialDerivReal_apply]

theorem isCoulombGauge_symmetricGaugeZ (A₀ : ℝ) : IsCoulombGauge (symmetricGaugeZ A₀) := by
  intro x
  simp [divReal_apply, Fin.sum_univ_three, symmetricGaugeZ, partialDerivReal_apply]

theorem curlReal_landauGaugeY (A₀ : ℝ) (x : Euclid3) :
    curlReal (landauGaugeY A₀) x = WithLp.toLp 2 ![0, 0, A₀] := by
  ext j
  fin_cases j
  · simp [curlReal_apply_zero, landauGaugeY, partialDerivReal_apply]
  · simp [curlReal_apply_one, landauGaugeY, partialDerivReal_apply]
  · simp [curlReal_apply_two, landauGaugeY, partialDerivReal_apply]

theorem curlReal_landauGaugeX (A₀ : ℝ) (x : Euclid3) :
    curlReal (landauGaugeX A₀) x = WithLp.toLp 2 ![0, 0, A₀] := by
  ext j
  fin_cases j
  · simp [curlReal_apply_zero, landauGaugeX, partialDerivReal_apply]
  · simp [curlReal_apply_one, landauGaugeX, partialDerivReal_apply]
  · simp [curlReal_apply_two, landauGaugeX, partialDerivReal_apply]

theorem curlReal_symmetricGaugeZ (A₀ : ℝ) (x : Euclid3) :
    curlReal (symmetricGaugeZ A₀) x = WithLp.toLp 2 ![0, 0, A₀] := by
  ext j
  fin_cases j
  · simp [curlReal_apply_zero, symmetricGaugeZ, partialDerivReal_apply]
  · simp [curlReal_apply_one, symmetricGaugeZ, partialDerivReal_apply]
  · simp [curlReal_apply_two, symmetricGaugeZ, partialDerivReal_apply]

/-- Eq. (2.31) (`template.tex:338`): in the Landau gauge
$\boldsymbol{A} = (0, A_0 x, 0)$ with $A_0 \neq 0$, a diagonal operation
$\mathrm{diag}(s_1, s_2, s_3)$ satisfies the strict invariance condition without gauge
transformation if and only if $s_1 = -s_2$ (`s₁ ≠ s₂`), leaving $4$ diagonal operations. -/
theorem landauGaugeY_diag_strict_iff {A₀ : ℝ} (hA₀ : A₀ ≠ 0) (s₁ s₂ s₃ : Bool) :
    (∀ x : Euclid3, (TimeReversalOp.diag s₁ s₂ s₃).vecFieldAct (landauGaugeY A₀) x =
      -landauGaugeY A₀ x) ↔ s₁ ≠ s₂ := by
  constructor
  · intro hall
    have h1 := hall (WithLp.toLp 2 ![1, 0, 0])
    have hc1 := congr_fun (congrArg WithLp.ofLp h1) 1
    simp only [TimeReversalOp.vecFieldAct_apply, TimeReversalOp.matMul_diag, landauGaugeY,
      PiLp.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at hc1
    rcases s₁ with _ | _ <;> rcases s₂ with _ | _
    · exfalso
      simp only [signVal_false, neg_mul, one_mul] at hc1
      exact hA₀ (by linarith)
    · simp
    · simp
    · exfalso
      simp only [signVal_true, one_mul] at hc1
      exact hA₀ (by linarith)
  · intro hne x
    ext j
    fin_cases j <;>
    · simp only [TimeReversalOp.vecFieldAct_apply, TimeReversalOp.matMul_diag, landauGaugeY,
        PiLp.neg_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      cases s₁ <;> cases s₂ <;> simp at hne ⊢

/-- Strict $(x, y)$-swap check (`template.tex:358`): in the Landau gauge
$\boldsymbol{A} = (0, A_0 x, 0)$ with $A_0 \neq 0$, no swap operation $\mathcal{M}_{xy}$ satisfies
the strict condition without gauge transformation. -/
theorem landauGaugeY_swapXY_strict_false {A₀ : ℝ} (hA₀ : A₀ ≠ 0) (sP s₃ : Bool) :
    ¬ (∀ x : Euclid3, (TimeReversalOp.swapXY sP s₃).vecFieldAct (landauGaugeY A₀) x =
      -landauGaugeY A₀ x) := by
  intro hall
  have h1 := hall (WithLp.toLp 2 ![1, 0, 0])
  have hc1 := congr_fun (congrArg WithLp.ofLp h1) 1
  simp only [TimeReversalOp.vecFieldAct_apply, TimeReversalOp.matMul_swapXY, landauGaugeY,
    PiLp.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one] at hc1
  apply hA₀
  linarith

/-- Eq. (2.34) (`template.tex:359`): in the symmetric gauge
$\boldsymbol{A}_{\mathrm{sym}} = \frac{A_0}{2}(-y, x, 0)$, all $4$ swap operations
$\mathcal{M}_{xy}(s_P, s_3)$ satisfy the strict condition without gauge transformation. -/
theorem symmetricGaugeZ_swapXY_strict (A₀ : ℝ) (sP s₃ : Bool) (x : Euclid3) :
    (TimeReversalOp.swapXY sP s₃).vecFieldAct (symmetricGaugeZ A₀) x =
      -symmetricGaugeZ A₀ x := by
  ext j
  fin_cases j
  · simp only [TimeReversalOp.vecFieldAct_apply, TimeReversalOp.matMul_swapXY, symmetricGaugeZ,
      PiLp.neg_apply, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one]
    cases sP <;> simp
  · simp only [TimeReversalOp.vecFieldAct_apply, TimeReversalOp.matMul_swapXY, symmetricGaugeZ,
      PiLp.neg_apply, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    cases sP <;> simp
  · simp [TimeReversalOp.vecFieldAct_apply, TimeReversalOp.matMul_swapXY, symmetricGaugeZ]

/-- Landau gauge equivalence (`template.tex:441-442`): $\boldsymbol{A}_1(x,y,z) = (0, A_0 x, 0)$
and $\boldsymbol{A}_2(x,y,z) = (-A_0 y, 0, 0)$ belong to the same gauge class via
$G(x,y,z) = A_0 x y$, and applying $\mathcal{M}_{xy}(1, 1)$ to $\boldsymbol{A}_2$ yields
$-\boldsymbol{A}_1 \in [-\boldsymbol{A}_2]$. -/
theorem gaugeEquivalent_landauGaugeY_landauGaugeX (A₀ : ℝ) :
    GaugeEquivalent (landauGaugeY A₀) (landauGaugeX A₀) := by
  have hp0 : ∀ x : Euclid3,
      HasFDerivAt (fun y : Euclid3 ↦ y 0) (EuclideanSpace.proj (0 : Fin 3) : Euclid3 →L[ℝ] ℝ) x :=
    fun x ↦ (EuclideanSpace.proj (0 : Fin 3) : Euclid3 →L[ℝ] ℝ).hasFDerivAt
  have hp1 : ∀ x : Euclid3,
      HasFDerivAt (fun y : Euclid3 ↦ y 1) (EuclideanSpace.proj (1 : Fin 3) : Euclid3 →L[ℝ] ℝ) x :=
    fun x ↦ (EuclideanSpace.proj (1 : Fin 3) : Euclid3 →L[ℝ] ℝ).hasFDerivAt
  have hf : ∀ x : Euclid3,
      HasFDerivAt (fun y : Euclid3 ↦ A₀ * (y 0 * y 1))
        (A₀ • (x 0 • (EuclideanSpace.proj (1 : Fin 3) : Euclid3 →L[ℝ] ℝ) +
          x 1 • (EuclideanSpace.proj (0 : Fin 3) : Euclid3 →L[ℝ] ℝ))) x :=
    fun x ↦ ((hp0 x).mul (hp1 x)).const_mul A₀
  refine ⟨fun y ↦ A₀ * (y 0 * y 1), ?_, fun x ↦ ?_⟩
  · exact contDiff_const.mul
      ((EuclideanSpace.proj (0 : Fin 3) : Euclid3 →L[ℝ] ℝ).contDiff.mul
        (EuclideanSpace.proj (1 : Fin 3) : Euclid3 →L[ℝ] ℝ).contDiff)
  · ext j
    fin_cases j
    · simp only [Fin.zero_eta, PiLp.sub_apply, landauGaugeY, landauGaugeX, gradReal_apply,
        partialDerivReal_apply, (hf x).fderiv, Matrix.cons_val_zero, smul_apply, add_apply,
        PiLp.proj_apply, PiLp.single_apply, smul_eq_mul]
      norm_num
    · simp only [Fin.mk_one, PiLp.sub_apply, landauGaugeY, landauGaugeX, gradReal_apply,
        partialDerivReal_apply, (hf x).fderiv, Matrix.cons_val_one, smul_apply, add_apply,
        PiLp.proj_apply, PiLp.single_apply, smul_eq_mul]
      norm_num
    · simp only [Fin.reduceFinMk, PiLp.sub_apply, landauGaugeY, landauGaugeX, gradReal_apply,
        partialDerivReal_apply, (hf x).fderiv, Matrix.cons_val_two, smul_apply, add_apply,
        PiLp.proj_apply, PiLp.single_apply, smul_eq_mul]
      norm_num

theorem swapXY_true_true_landauGaugeX_eq_neg_landauGaugeY (A₀ : ℝ) (x : Euclid3) :
    (TimeReversalOp.swapXY true true).vecFieldAct (landauGaugeX A₀) x =
      -landauGaugeY A₀ x := by
  ext j
  fin_cases j <;>
    simp [TimeReversalOp.vecFieldAct_apply, TimeReversalOp.matMul_swapXY,
      landauGaugeX, landauGaugeY]

end Papers.arxiv_2008_05193
