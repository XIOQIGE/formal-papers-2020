module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey P. Shary, "A variability measure for
   estimates of parameters in interval data fitting", arXiv:2003.05126v1,
   https://arxiv.org/abs/2003.05126. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.LinearAlgebra.Matrix.Defs

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Core Definitions for Interval Data Fitting and Variability Measure IVE

Foundational definitions and basic API for interval linear algebraic systems
$\mathbf{A}x = \mathbf{b}$, united and tolerable solution sets, the recognizing functional
$\mathrm{Tol}$, spectral singular values and rectangular condition numbers $\mathrm{cond}_2(A)$,
transpose invariance of $\sigma_{\min}$ and $\min_{A \in \mathbf{A}} \mathrm{cond}_2(A)$,
the representative right-hand side vector $\hat{\mathbf{b}}$, and the interval variability measures
$\mathrm{IVE}$ and $\mathrm{RVE}$ (both finite real-valued and extended-real-valued with $+\infty$
for all-singular interval matrices).

## Main declarations

- `Papers.arxiv_2003_05126.intervalMid`, `Papers.arxiv_2003_05126.intervalRad`,
  `Papers.arxiv_2003_05126.ofMidRad`, `Papers.arxiv_2003_05126.intervalSmul`,
  `Papers.arxiv_2003_05126.MatrixMem`, `Papers.arxiv_2003_05126.VecMem`,
  `Papers.arxiv_2003_05126.singletonMatrix`, `Papers.arxiv_2003_05126.singletonVec`,
  `Papers.arxiv_2003_05126.midMatrix`, `Papers.arxiv_2003_05126.radMatrix`,
  `Papers.arxiv_2003_05126.midVec`, `Papers.arxiv_2003_05126.radVec`.
- `Papers.arxiv_2003_05126.unitedSolutionSet`,
  `Papers.arxiv_2003_05126.tolerableSolutionSet`,
  `Papers.arxiv_2003_05126.tolerableSolutionSet_subset_unitedSolutionSet`.
- `Papers.arxiv_2003_05126.intervalModulus`,
  `Papers.arxiv_2003_05126.intervalRowDot`,
  `Papers.arxiv_2003_05126.tol`, `Papers.arxiv_2003_05126.tol_apply_eq`,
  `Papers.arxiv_2003_05126.IsMaxTolPoint`, `Papers.arxiv_2003_05126.maxTol`.
- `Papers.arxiv_2003_05126.sigmaMax`, `Papers.arxiv_2003_05126.sigmaMin`,
  `Papers.arxiv_2003_05126.spectralCond2`,
  `Papers.arxiv_2003_05126.HasFullRankMember`,
  `Papers.arxiv_2003_05126.minSpectralCond2`, `Papers.arxiv_2003_05126.minSpectralCond2Ext`,
  `Papers.arxiv_2003_05126.sigmaMin_transpose`,
  `Papers.arxiv_2003_05126.minSpectralCond2_transpose`,
  `Papers.arxiv_2003_05126.minSpectralCond2Ext_transpose`,
  `Papers.arxiv_2003_05126.representativeRhs`,
  `Papers.arxiv_2003_05126.euclideanNorm`,
  `Papers.arxiv_2003_05126.ive`, `Papers.arxiv_2003_05126.rve`,
  `Papers.arxiv_2003_05126.iveExt`, `Papers.arxiv_2003_05126.rveExt`.

## Source correspondence

From `SShary-VariabilityMeasure.tex` (`arXiv:2003.05126v1`):
- Section 2.1, Eqs. (3)–(4): `MatrixMem`, `VecMem`,
  `unitedSolutionSet` ($\varXi_{\mathrm{uni}}(\mathbf{A}, \mathbf{b})$),
  `tolerableSolutionSet` ($\varXi_{\mathrm{tol}}(\mathbf{A}, \mathbf{b})$).
- Section 2.1, Eq. (5): `intervalModulus`, `intervalRowDot`, `tol` ($\mathrm{Tol}$),
  `IsMaxTolPoint`, `maxTol`.
- Section 2.2, Eqs. (6)–(8): `sigmaMax`, `sigmaMin`,
  `spectralCond2` ($\mathrm{cond}_2$), `HasFullRankMember`, `minSpectralCond2`,
  `minSpectralCond2Ext`, `representativeRhs` ($\hat{\mathbf{b}}$),
  `ive` ($\mathrm{IVE}$), `rve` ($\mathrm{RVE}$), `iveExt`, `rveExt`.
-/

public section

namespace Papers.arxiv_2003_05126

noncomputable section

/-! ### Interval center–radius and arithmetic helpers on `NonemptyInterval ℝ` -/

section IntervalHelpers

/-- Midpoint $\mathrm{mid}\,\mathbf{a} = (\underline{\mathbf{a}} + \overline{\mathbf{a}})/2$ of a
nonempty closed real interval. -/
@[expose] def intervalMid (I : NonemptyInterval ℝ) : ℝ :=
  (I.fst + I.snd) / 2

/-- Radius $\mathrm{rad}\,\mathbf{a} = (\overline{\mathbf{a}} - \underline{\mathbf{a}})/2$ of a
nonempty closed real interval. -/
@[expose] def intervalRad (I : NonemptyInterval ℝ) : ℝ :=
  (I.snd - I.fst) / 2

/-- Definitional expansion of `intervalMid`. -/
theorem intervalMid_def (I : NonemptyInterval ℝ) :
    intervalMid I = (I.fst + I.snd) / 2 := rfl

/-- Definitional expansion of `intervalRad`. -/
theorem intervalRad_def (I : NonemptyInterval ℝ) :
    intervalRad I = (I.snd - I.fst) / 2 := rfl

/-- The radius of any `NonemptyInterval ℝ` is nonnegative. -/
theorem intervalRad_nonneg (I : NonemptyInterval ℝ) : 0 ≤ intervalRad I := by
  rw [intervalRad_def]
  linarith [I.fst_le_snd]

/-- Lower endpoint expressed in midpoint–radius form. -/
theorem intervalMid_sub_intervalRad (I : NonemptyInterval ℝ) :
    intervalMid I - intervalRad I = I.fst := by
  rw [intervalMid_def, intervalRad_def]
  ring

/-- Upper endpoint expressed in midpoint–radius form. -/
theorem intervalMid_add_intervalRad (I : NonemptyInterval ℝ) :
    intervalMid I + intervalRad I = I.snd := by
  rw [intervalMid_def, intervalRad_def]
  ring

/-- Center–radius characterization of interval membership in `NonemptyInterval ℝ`. -/
theorem mem_iff_abs_sub_intervalMid_le_intervalRad (I : NonemptyInterval ℝ) (x : ℝ) :
    x ∈ I ↔ |x - intervalMid I| ≤ intervalRad I := by
  rw [NonemptyInterval.mem_def, abs_le, intervalMid_def, intervalRad_def]
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · intro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- Construct a `NonemptyInterval ℝ` from midpoint `m` and nonnegative radius `r`. -/
@[expose] def ofMidRad (m r : ℝ) (hr : 0 ≤ r) : NonemptyInterval ℝ :=
  ⟨(m - r, m + r), by linarith⟩

/-- Lower endpoint of `ofMidRad m r hr`. -/
@[simp, grind =]
theorem ofMidRad_fst (m r : ℝ) (hr : 0 ≤ r) : (ofMidRad m r hr).fst = m - r := rfl

/-- Upper endpoint of `ofMidRad m r hr`. -/
@[simp, grind =]
theorem ofMidRad_snd (m r : ℝ) (hr : 0 ≤ r) : (ofMidRad m r hr).snd = m + r := rfl

/-- Midpoint of `ofMidRad m r hr` equals `m`. -/
@[simp]
theorem intervalMid_ofMidRad (m r : ℝ) (hr : 0 ≤ r) : intervalMid (ofMidRad m r hr) = m := by
  rw [intervalMid_def, ofMidRad_fst, ofMidRad_snd]
  ring

/-- Radius of `ofMidRad m r hr` equals `r`. -/
@[simp]
theorem intervalRad_ofMidRad (m r : ℝ) (hr : 0 ≤ r) : intervalRad (ofMidRad m r hr) = r := by
  rw [intervalRad_def, ofMidRad_fst, ofMidRad_snd]
  ring

/-- Midpoint of a degenerate point interval `NonemptyInterval.pure a`. -/
@[simp]
theorem intervalMid_pure (a : ℝ) : intervalMid (NonemptyInterval.pure a) = a := by
  rw [intervalMid_def]
  change (a + a) / 2 = a
  ring

/-- Radius of a degenerate point interval `NonemptyInterval.pure a`. -/
@[simp]
theorem intervalRad_pure (a : ℝ) : intervalRad (NonemptyInterval.pure a) = 0 := by
  rw [intervalRad_def]
  change (a - a) / 2 = 0
  ring

/-- Midpoint of interval difference `I - J` equals `intervalMid I - intervalMid J`. -/
@[simp]
theorem intervalMid_sub (I J : NonemptyInterval ℝ) :
    intervalMid (I - J) = intervalMid I - intervalMid J := by
  rw [intervalMid_def, intervalMid_def, intervalMid_def]
  change ((I.fst - J.snd) + (I.snd - J.fst)) / 2 = (I.fst + I.snd) / 2 - (J.fst + J.snd) / 2
  ring

/-- Radius of interval difference `I - J` equals `intervalRad I + intervalRad J`. -/
@[simp]
theorem intervalRad_sub (I J : NonemptyInterval ℝ) :
    intervalRad (I - J) = intervalRad I + intervalRad J := by
  rw [intervalRad_def, intervalRad_def, intervalRad_def]
  change ((I.snd - J.fst) - (I.fst - J.snd)) / 2 = (I.snd - I.fst) / 2 + (J.snd - J.fst) / 2
  ring

/-- Real scalar multiplication of a closed real interval: `c • I = [min (c * I.fst) (c * I.snd),
max (c * I.fst) (c * I.snd)]`. -/
@[expose] def intervalSmul (c : ℝ) (I : NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  ⟨(min (c * I.fst) (c * I.snd), max (c * I.fst) (c * I.snd)), min_le_max⟩

/-- Lower endpoint of `intervalSmul c I` for `0 ≤ c`. -/
theorem intervalSmul_fst_of_nonneg {c : ℝ} (hc : 0 ≤ c) (I : NonemptyInterval ℝ) :
    (intervalSmul c I).fst = c * I.fst :=
  min_eq_left (mul_le_mul_of_nonneg_left I.fst_le_snd hc)

/-- Upper endpoint of `intervalSmul c I` for `0 ≤ c`. -/
theorem intervalSmul_snd_of_nonneg {c : ℝ} (hc : 0 ≤ c) (I : NonemptyInterval ℝ) :
    (intervalSmul c I).snd = c * I.snd :=
  max_eq_right (mul_le_mul_of_nonneg_left I.fst_le_snd hc)

/-- Lower endpoint of `intervalSmul c I` for `c ≤ 0`. -/
theorem intervalSmul_fst_of_nonpos {c : ℝ} (hc : c ≤ 0) (I : NonemptyInterval ℝ) :
    (intervalSmul c I).fst = c * I.snd :=
  min_eq_right (mul_le_mul_of_nonpos_left I.fst_le_snd hc)

/-- Upper endpoint of `intervalSmul c I` for `c ≤ 0`. -/
theorem intervalSmul_snd_of_nonpos {c : ℝ} (hc : c ≤ 0) (I : NonemptyInterval ℝ) :
    (intervalSmul c I).snd = c * I.fst :=
  max_eq_left (mul_le_mul_of_nonpos_left I.fst_le_snd hc)

/-- Soundness of `intervalSmul`: if `a ∈ I` then `c * a ∈ intervalSmul c I`. -/
theorem mul_mem_intervalSmul {c a : ℝ} {I : NonemptyInterval ℝ} (ha : a ∈ I) :
    c * a ∈ intervalSmul c I := by
  rw [NonemptyInterval.mem_def] at ha ⊢
  rcases le_total 0 c with hc | hc
  · rw [intervalSmul_fst_of_nonneg hc, intervalSmul_snd_of_nonneg hc]
    exact ⟨mul_le_mul_of_nonneg_left ha.1 hc, mul_le_mul_of_nonneg_left ha.2 hc⟩
  · rw [intervalSmul_fst_of_nonpos hc, intervalSmul_snd_of_nonpos hc]
    exact ⟨mul_le_mul_of_nonpos_left ha.2 hc, mul_le_mul_of_nonpos_left ha.1 hc⟩

/-- Midpoint of `intervalSmul c I` equals `c * intervalMid I`. -/
@[simp]
theorem intervalMid_intervalSmul (c : ℝ) (I : NonemptyInterval ℝ) :
    intervalMid (intervalSmul c I) = c * intervalMid I := by
  rw [intervalMid_def, intervalMid_def]
  rcases le_total 0 c with hc | hc
  · rw [intervalSmul_fst_of_nonneg hc, intervalSmul_snd_of_nonneg hc]
    ring
  · rw [intervalSmul_fst_of_nonpos hc, intervalSmul_snd_of_nonpos hc]
    ring

/-- Radius of `intervalSmul c I` equals `|c| * intervalRad I`. -/
@[simp]
theorem intervalRad_intervalSmul (c : ℝ) (I : NonemptyInterval ℝ) :
    intervalRad (intervalSmul c I) = |c| * intervalRad I := by
  rw [intervalRad_def, intervalRad_def]
  rcases le_total 0 c with hc | hc
  · rw [intervalSmul_fst_of_nonneg hc, intervalSmul_snd_of_nonneg hc, abs_of_nonneg hc]
    ring
  · rw [intervalSmul_fst_of_nonpos hc, intervalSmul_snd_of_nonpos hc, abs_of_nonpos hc]
    ring

end IntervalHelpers

/-! ### Interval matrices and interval vectors -/

section IntervalData

variable {m n : Type*}

/-- Entrywise membership of a real matrix `A` in an interval matrix `A_I`. -/
@[expose] def MatrixMem (A_I : Matrix m n (NonemptyInterval ℝ)) (A : Matrix m n ℝ) : Prop :=
  ∀ i j, A i j ∈ A_I i j

/-- Definitional expansion of `MatrixMem`. -/
theorem matrixMem_def (A_I : Matrix m n (NonemptyInterval ℝ)) (A : Matrix m n ℝ) :
    MatrixMem A_I A ↔ ∀ i j, A i j ∈ A_I i j := Iff.rfl

/-- Componentwise membership of a real vector `b` in an interval vector `b_I`. -/
@[expose] def VecMem (b_I : m → NonemptyInterval ℝ) (b : m → ℝ) : Prop :=
  ∀ i, b i ∈ b_I i

/-- Definitional expansion of `VecMem`. -/
theorem vecMem_def (b_I : m → NonemptyInterval ℝ) (b : m → ℝ) :
    VecMem b_I b ↔ ∀ i, b i ∈ b_I i := Iff.rfl

/-- Degenerate point interval matrix `[A i j, A i j]` constructed from a real matrix `A`. -/
@[expose] def singletonMatrix (A : Matrix m n ℝ) : Matrix m n (NonemptyInterval ℝ) :=
  Matrix.of fun i j ↦ NonemptyInterval.pure (A i j)

/-- Entrywise evaluation of `singletonMatrix`. -/
@[simp, grind =]
lemma singletonMatrix_apply (A : Matrix m n ℝ) (i : m) (j : n) :
    singletonMatrix A i j = NonemptyInterval.pure (A i j) := rfl

/-- Membership in `singletonMatrix A` is equality `B = A`. -/
@[simp]
theorem matrixMem_singletonMatrix (A B : Matrix m n ℝ) :
    MatrixMem (singletonMatrix A) B ↔ B = A := by
  simp only [matrixMem_def, singletonMatrix_apply, NonemptyInterval.mem_pure]
  exact ⟨fun h ↦ Matrix.ext fun i j ↦ h i j, fun h i j ↦ congrFun (congrFun h i) j⟩

/-- Degenerate point interval vector `[b i, b i]` constructed from a real vector `b`. -/
@[expose] def singletonVec (b : m → ℝ) : m → NonemptyInterval ℝ :=
  fun i ↦ NonemptyInterval.pure (b i)

/-- Entrywise evaluation of `singletonVec`. -/
@[simp, grind =]
lemma singletonVec_apply (b : m → ℝ) (i : m) :
    singletonVec b i = NonemptyInterval.pure (b i) := rfl

/-- Membership in `singletonVec b` is equality `y = b`. -/
@[simp]
theorem vecMem_singletonVec (b y : m → ℝ) :
    VecMem (singletonVec b) y ↔ y = b := by
  simp only [vecMem_def, singletonVec_apply, NonemptyInterval.mem_pure]
  exact ⟨fun h ↦ funext h, fun h i ↦ congrFun h i⟩

/-- Entrywise midpoint matrix of an interval matrix `A_I`. -/
@[expose] def midMatrix (A_I : Matrix m n (NonemptyInterval ℝ)) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ intervalMid (A_I i j)

/-- Entrywise evaluation of `midMatrix`. -/
@[simp, grind =]
lemma midMatrix_apply (A_I : Matrix m n (NonemptyInterval ℝ)) (i : m) (j : n) :
    midMatrix A_I i j = intervalMid (A_I i j) := rfl

/-- Entrywise radius matrix of an interval matrix `A_I`. -/
@[expose] def radMatrix (A_I : Matrix m n (NonemptyInterval ℝ)) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ intervalRad (A_I i j)

/-- Entrywise evaluation of `radMatrix`. -/
@[simp, grind =]
lemma radMatrix_apply (A_I : Matrix m n (NonemptyInterval ℝ)) (i : m) (j : n) :
    radMatrix A_I i j = intervalRad (A_I i j) := rfl

/-- Componentwise midpoint vector of an interval vector `b_I`. -/
@[expose] def midVec (b_I : m → NonemptyInterval ℝ) : m → ℝ :=
  fun i ↦ intervalMid (b_I i)

/-- Entrywise evaluation of `midVec`. -/
@[simp, grind =]
lemma midVec_apply (b_I : m → NonemptyInterval ℝ) (i : m) :
    midVec b_I i = intervalMid (b_I i) := rfl

/-- Componentwise radius vector of an interval vector `b_I`. -/
@[expose] def radVec (b_I : m → NonemptyInterval ℝ) : m → ℝ :=
  fun i ↦ intervalRad (b_I i)

/-- Entrywise evaluation of `radVec`. -/
@[simp, grind =]
lemma radVec_apply (b_I : m → NonemptyInterval ℝ) (i : m) :
    radVec b_I i = intervalRad (b_I i) := rfl

/-- Interval matrix constructed entrywise from midpoint and nonnegative radius matrices. -/
@[expose] def ofMidRadMatrix (M R : Matrix m n ℝ) (hR : ∀ i j, 0 ≤ R i j) :
    Matrix m n (NonemptyInterval ℝ) :=
  Matrix.of fun i j ↦ ofMidRad (M i j) (R i j) (hR i j)

/-- Entrywise evaluation of `ofMidRadMatrix`. -/
@[simp, grind =]
lemma ofMidRadMatrix_apply (M R : Matrix m n ℝ) (hR : ∀ i j, 0 ≤ R i j) (i : m) (j : n) :
    ofMidRadMatrix M R hR i j = ofMidRad (M i j) (R i j) (hR i j) := rfl

/-- Interval vector constructed componentwise from midpoint and nonnegative radius vectors. -/
@[expose] def ofMidRadVec (M R : m → ℝ) (hR : ∀ i, 0 ≤ R i) : m → NonemptyInterval ℝ :=
  fun i ↦ ofMidRad (M i) (R i) (hR i)

/-- Entrywise evaluation of `ofMidRadVec`. -/
@[simp, grind =]
lemma ofMidRadVec_apply (M R : m → ℝ) (hR : ∀ i, 0 ≤ R i) (i : m) :
    ofMidRadVec M R hR i = ofMidRad (M i) (R i) (hR i) := rfl

/-- The midpoint matrix `midMatrix A_I` always belongs to `A_I`. -/
theorem midMatrix_mem (A_I : Matrix m n (NonemptyInterval ℝ)) : MatrixMem A_I (midMatrix A_I) := by
  intro i j
  rw [midMatrix_apply, mem_iff_abs_sub_intervalMid_le_intervalRad, sub_self, abs_zero]
  exact intervalRad_nonneg (A_I i j)

/-- The midpoint vector `midVec b_I` always belongs to `b_I`. -/
theorem midVec_mem (b_I : m → NonemptyInterval ℝ) : VecMem b_I (midVec b_I) := by
  intro i
  rw [midVec_apply, mem_iff_abs_sub_intervalMid_le_intervalRad, sub_self, abs_zero]
  exact intervalRad_nonneg (b_I i)

/-- Center–radius characterization of interval matrix membership. -/
theorem matrixMem_iff_abs_sub_mid_le_rad (A_I : Matrix m n (NonemptyInterval ℝ))
    (A : Matrix m n ℝ) :
    MatrixMem A_I A ↔ ∀ i j, |A i j - intervalMid (A_I i j)| ≤ intervalRad (A_I i j) := by
  simp only [matrixMem_def, mem_iff_abs_sub_intervalMid_le_intervalRad]

/-- Center–radius characterization of interval vector membership. -/
theorem vecMem_iff_abs_sub_mid_le_rad (b_I : m → NonemptyInterval ℝ) (b : m → ℝ) :
    VecMem b_I b ↔ ∀ i, |b i - intervalMid (b_I i)| ≤ intervalRad (b_I i) := by
  simp only [vecMem_def, mem_iff_abs_sub_intervalMid_le_intervalRad]

end IntervalData

/-! ### United and tolerable solution sets -/

section SolutionSets

variable {m n : Type*} [Fintype n]

/-- United solution set $\varXi_{\mathrm{uni}}(\mathbf{A}, \mathbf{b}) = \{x \in \mathbb{R}^n \mid
\exists A \in \mathbf{A}, b \in \mathbf{b},\, A x = b\}$, representing weak compatibility
(Section 2.1, Eq. (3)). -/
@[expose] def unitedSolutionSet (A_I : Matrix m n (NonemptyInterval ℝ))
    (b_I : m → NonemptyInterval ℝ) : Set (n → ℝ) :=
  {x : n → ℝ |
    ∃ A : Matrix m n ℝ, MatrixMem A_I A ∧ ∃ b : m → ℝ, VecMem b_I b ∧ A.mulVec x = b}

/-- Membership characterization for `unitedSolutionSet`. -/
theorem mem_unitedSolutionSet_iff (A_I : Matrix m n (NonemptyInterval ℝ))
    (b_I : m → NonemptyInterval ℝ) (x : n → ℝ) :
    x ∈ unitedSolutionSet A_I b_I ↔
      ∃ A : Matrix m n ℝ, MatrixMem A_I A ∧
        ∃ b : m → ℝ, VecMem b_I b ∧ A.mulVec x = b :=
  Iff.rfl

/-- Tolerable solution set $\varXi_{\mathrm{tol}}(\mathbf{A}, \mathbf{b}) =
\{x \in \mathbb{R}^n \mid \forall A \in \mathbf{A},\, A x \in \mathbf{b}\}$, representing strong
compatibility (Section 2.1, Eq. (4)). -/
@[expose] def tolerableSolutionSet (A_I : Matrix m n (NonemptyInterval ℝ))
    (b_I : m → NonemptyInterval ℝ) : Set (n → ℝ) :=
  {x : n → ℝ | ∀ A : Matrix m n ℝ, MatrixMem A_I A → VecMem b_I (A.mulVec x)}

/-- Membership characterization for `tolerableSolutionSet`. -/
theorem mem_tolerableSolutionSet_iff (A_I : Matrix m n (NonemptyInterval ℝ))
    (b_I : m → NonemptyInterval ℝ) (x : n → ℝ) :
    x ∈ tolerableSolutionSet A_I b_I ↔
      ∀ A : Matrix m n ℝ, MatrixMem A_I A → VecMem b_I (A.mulVec x) :=
  Iff.rfl

/-- Every strongly compatible parameter vector is weakly compatible:
$\varXi_{\mathrm{tol}}(\mathbf{A}, \mathbf{b}) \subseteq
\varXi_{\mathrm{uni}}(\mathbf{A}, \mathbf{b})$. -/
theorem tolerableSolutionSet_subset_unitedSolutionSet
    (A_I : Matrix m n (NonemptyInterval ℝ)) (b_I : m → NonemptyInterval ℝ) :
    tolerableSolutionSet A_I b_I ⊆ unitedSolutionSet A_I b_I := by
  intro x hx
  exact ⟨midMatrix A_I, midMatrix_mem A_I, (midMatrix A_I).mulVec x,
    hx (midMatrix A_I) (midMatrix_mem A_I), rfl⟩

/-- Non-vacuity witness: `0` belongs to the tolerable solution set whenever `0 ∈ b_I`. -/
theorem zero_mem_tolerableSolutionSet (A_I : Matrix m n (NonemptyInterval ℝ))
    (b_I : m → NonemptyInterval ℝ) (hb : VecMem b_I 0) :
    (0 : n → ℝ) ∈ tolerableSolutionSet A_I b_I := by
  intro A _
  simpa only [Matrix.mulVec_zero] using hb

end SolutionSets

/-! ### Interval modulus and recognizing functional `Tol` -/

section RecognizingFunctional

/-- Interval modulus $|\mathbf{a}| = \max \{|a| \mid a \in \mathbf{a}\} =
\max \{|\underline{\mathbf{a}}|, |\overline{\mathbf{a}}|\}$. -/
@[expose] def intervalModulus (I : NonemptyInterval ℝ) : ℝ :=
  max |I.fst| |I.snd|

/-- Definitional endpoint formula
$|\mathbf{a}| = \max \{|\underline{\mathbf{a}}|, |\overline{\mathbf{a}}|\}$. -/
theorem intervalModulus_eq_max_abs (I : NonemptyInterval ℝ) :
    intervalModulus I = max |I.fst| |I.snd| := rfl

/-- Center–radius formula $|\mathbf{a}| = |\mathrm{mid}\,\mathbf{a}| + \mathrm{rad}\,\mathbf{a}$. -/
theorem intervalModulus_eq_abs_mid_add_rad (I : NonemptyInterval ℝ) :
    intervalModulus I = |intervalMid I| + intervalRad I := by
  rw [intervalModulus_eq_max_abs, intervalMid_def, intervalRad_def]
  have hle := I.fst_le_snd
  have hdiv : |(I.fst + I.snd) / 2| = |I.fst + I.snd| / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hdiv]
  rcases le_total 0 (I.fst + I.snd) with hsum | hsum
  · rw [abs_of_nonneg hsum]
    have h1 : |I.fst| ≤ I.snd := by
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have h2 : |I.snd| = I.snd := abs_of_nonneg (by linarith)
    rw [h2, max_eq_right (by linarith)]
    ring
  · rw [abs_of_nonpos hsum]
    have h1 : |I.fst| = -I.fst := abs_of_nonpos (by linarith)
    have h2 : |I.snd| ≤ -I.fst := by
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    rw [h1, max_eq_left h2]
    ring

/-- The interval modulus is always nonnegative. -/
theorem intervalModulus_nonneg (I : NonemptyInterval ℝ) : 0 ≤ intervalModulus I :=
  le_trans (abs_nonneg I.fst) (le_max_left _ _)

/-- Classical interval inner product $\sum_{j} \mathbf{a}_{ij} x_j$ for row `i` of `A_I` and
real vector `x`. -/
@[expose] def intervalRowDot {m n : Type*} [Fintype n] (A_I : Matrix m n (NonemptyInterval ℝ))
    (i : m) (x : n → ℝ) : NonemptyInterval ℝ :=
  ⟨(∑ j : n, (intervalSmul (x j) (A_I i j)).fst,
    ∑ j : n, (intervalSmul (x j) (A_I i j)).snd),
    Finset.sum_le_sum fun j _ ↦ (intervalSmul (x j) (A_I i j)).fst_le_snd⟩

/-- Lower endpoint of `intervalRowDot`. -/
@[simp]
lemma intervalRowDot_fst {m n : Type*} [Fintype n] (A_I : Matrix m n (NonemptyInterval ℝ))
    (i : m) (x : n → ℝ) :
    (intervalRowDot A_I i x).fst = ∑ j : n, (intervalSmul (x j) (A_I i j)).fst := rfl

/-- Upper endpoint of `intervalRowDot`. -/
@[simp]
lemma intervalRowDot_snd {m n : Type*} [Fintype n] (A_I : Matrix m n (NonemptyInterval ℝ))
    (i : m) (x : n → ℝ) :
    (intervalRowDot A_I i x).snd = ∑ j : n, (intervalSmul (x j) (A_I i j)).snd := rfl

/-- Midpoint of `intervalRowDot A_I i x` equals $\sum_j (\mathrm{mid}\,\mathbf{a}_{ij}) x_j$. -/
theorem intervalRowDot_mid {m n : Type*} [Fintype n] (A_I : Matrix m n (NonemptyInterval ℝ))
    (i : m) (x : n → ℝ) :
    intervalMid (intervalRowDot A_I i x) = ∑ j : n, intervalMid (A_I i j) * x j := by
  rw [intervalMid_def, intervalRowDot_fst, intervalRowDot_snd, ← Finset.sum_add_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsmul := intervalMid_intervalSmul (x j) (A_I i j)
  rw [intervalMid_def] at hsmul
  linarith [mul_comm (x j) (intervalMid (A_I i j))]

/-- Radius of `intervalRowDot A_I i x` equals $\sum_j (\mathrm{rad}\,\mathbf{a}_{ij}) |x_j|$. -/
theorem intervalRowDot_rad {m n : Type*} [Fintype n] (A_I : Matrix m n (NonemptyInterval ℝ))
    (i : m) (x : n → ℝ) :
    intervalRad (intervalRowDot A_I i x) = ∑ j : n, intervalRad (A_I i j) * |x j| := by
  rw [intervalRad_def, intervalRowDot_fst, intervalRowDot_snd, ← Finset.sum_sub_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsmul := intervalRad_intervalSmul (x j) (A_I i j)
  rw [intervalRad_def] at hsmul
  linarith [mul_comm |x j| (intervalRad (A_I i j))]

/-- Soundness of `intervalRowDot`: for every `A ∈ A_I`, `(A.mulVec x) i` belongs to
`intervalRowDot A_I i x`. -/
theorem mem_intervalRowDot_of_matrixMem {m n : Type*} [Fintype n]
    {A_I : Matrix m n (NonemptyInterval ℝ)} {A : Matrix m n ℝ} (hA : MatrixMem A_I A)
    (i : m) (x : n → ℝ) :
    A.mulVec x i ∈ intervalRowDot A_I i x := by
  rw [NonemptyInterval.mem_def, intervalRowDot_fst, intervalRowDot_snd, Matrix.mulVec, dotProduct]
  refine ⟨Finset.sum_le_sum fun j _ ↦ ?_, Finset.sum_le_sum fun j _ ↦ ?_⟩
  · have hm := mul_mem_intervalSmul (c := x j) (hA i j)
    rw [NonemptyInterval.mem_def, mul_comm] at hm
    exact hm.1
  · have hm := mul_mem_intervalSmul (c := x j) (hA i j)
    rw [NonemptyInterval.mem_def, mul_comm] at hm
    exact hm.2

/-- Upper endpoint attainability for `intervalRowDot`: there exists `A ∈ A_I` realizing
`(A.mulVec x) i = (intervalRowDot A_I i x).snd`. -/
theorem exists_matrixMem_mulVec_eq_snd {m n : Type*} [Fintype n]
    (A_I : Matrix m n (NonemptyInterval ℝ)) (i : m) (x : n → ℝ) :
    ∃ A : Matrix m n ℝ, MatrixMem A_I A ∧ A.mulVec x i = (intervalRowDot A_I i x).snd := by
  let A : Matrix m n ℝ := Matrix.of fun r j ↦ if 0 ≤ x j then (A_I r j).snd else (A_I r j).fst
  refine ⟨A, fun r j ↦ ?_, ?_⟩
  · dsimp [A]
    split_ifs
    · exact ⟨(A_I r j).fst_le_snd, le_rfl⟩
    · exact ⟨le_rfl, (A_I r j).fst_le_snd⟩
  · rw [Matrix.mulVec, dotProduct, intervalRowDot_snd]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hxj : 0 ≤ x j
    · rw [intervalSmul_snd_of_nonneg hxj]
      simp [A, hxj, mul_comm]
    · have hxj' : x j ≤ 0 := le_of_not_ge hxj
      rw [intervalSmul_snd_of_nonpos hxj']
      simp [A, hxj, mul_comm]

/-- Lower endpoint attainability for `intervalRowDot`: there exists `A ∈ A_I` realizing
`(A.mulVec x) i = (intervalRowDot A_I i x).fst`. -/
theorem exists_matrixMem_mulVec_eq_fst {m n : Type*} [Fintype n]
    (A_I : Matrix m n (NonemptyInterval ℝ)) (i : m) (x : n → ℝ) :
    ∃ A : Matrix m n ℝ, MatrixMem A_I A ∧ A.mulVec x i = (intervalRowDot A_I i x).fst := by
  let A : Matrix m n ℝ := Matrix.of fun r j ↦ if 0 ≤ x j then (A_I r j).fst else (A_I r j).snd
  refine ⟨A, fun r j ↦ ?_, ?_⟩
  · dsimp [A]
    split_ifs
    · exact ⟨le_rfl, (A_I r j).fst_le_snd⟩
    · exact ⟨(A_I r j).fst_le_snd, le_rfl⟩
  · rw [Matrix.mulVec, dotProduct, intervalRowDot_fst]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hxj : 0 ≤ x j
    · rw [intervalSmul_fst_of_nonneg hxj]
      simp [A, hxj, mul_comm]
    · have hxj' : x j ≤ 0 := le_of_not_ge hxj
      rw [intervalSmul_fst_of_nonpos hxj']
      simp [A, hxj, mul_comm]

/-- Recognizing functional for strong compatibility (Section 2.1, Eq. (5)):
$\mathrm{Tol}(x, \mathbf{A}, \mathbf{b}) = \min_i \left\{ \mathrm{rad}\,\mathbf{b}_i -
\left|\mathrm{mid}\,\mathbf{b}_i - \sum_j \mathbf{a}_{ij} x_j\right| \right\}$. -/
@[expose] def tol {m n : Type*} [Fintype n]
    (A_I : Matrix m n (NonemptyInterval ℝ)) (b_I : m → NonemptyInterval ℝ) (x : n → ℝ) : ℝ :=
  ⨅ i : m, (intervalRad (b_I i) -
    intervalModulus (NonemptyInterval.pure (intervalMid (b_I i)) - intervalRowDot A_I i x))

/-- Definitional expansion of `tol`. -/
theorem tol_def {m n : Type*} [Fintype n]
    (A_I : Matrix m n (NonemptyInterval ℝ)) (b_I : m → NonemptyInterval ℝ) (x : n → ℝ) :
    tol A_I b_I x = ⨅ i : m, (intervalRad (b_I i) -
      intervalModulus (NonemptyInterval.pure (intervalMid (b_I i)) - intervalRowDot A_I i x)) :=
  rfl

/-- Explicit center–radius formula for `tol` (Section 2.1, Eq. (5)):
$\mathrm{Tol}(x, \mathbf{A}, \mathbf{b}) = \min_i \left( \mathrm{rad}\,\mathbf{b}_i -
\left|\mathrm{mid}\,\mathbf{b}_i - \sum_j (\mathrm{mid}\,\mathbf{a}_{ij}) x_j\right| -
\sum_j (\mathrm{rad}\,\mathbf{a}_{ij}) |x_j| \right)$. -/
theorem tol_apply_eq {m n : Type*} [Fintype n]
    (A_I : Matrix m n (NonemptyInterval ℝ)) (b_I : m → NonemptyInterval ℝ) (x : n → ℝ) :
    tol A_I b_I x = ⨅ i : m, (intervalRad (b_I i) -
      (|intervalMid (b_I i) - ∑ j : n, intervalMid (A_I i j) * x j| +
        ∑ j : n, intervalRad (A_I i j) * |x j|)) := by
  rw [tol_def]
  refine iInf_congr fun i ↦ ?_
  rw [intervalModulus_eq_abs_mid_add_rad, intervalMid_sub, intervalRad_sub,
    intervalMid_pure, intervalRad_pure, zero_add, intervalRowDot_mid, intervalRowDot_rad]

/-- Predicate expressing that `x_hat` attains the unconstrained global maximum of
`tol A_I b_I` over $\mathbb{R}^n$. -/
@[expose] def IsMaxTolPoint {m n : Type*} [Fintype n]
    (A_I : Matrix m n (NonemptyInterval ℝ)) (b_I : m → NonemptyInterval ℝ)
    (x_hat : n → ℝ) : Prop :=
  ∀ x : n → ℝ, tol A_I b_I x ≤ tol A_I b_I x_hat

/-- Definitional expansion of `IsMaxTolPoint`. -/
theorem isMaxTolPoint_def {m n : Type*} [Fintype n]
    (A_I : Matrix m n (NonemptyInterval ℝ)) (b_I : m → NonemptyInterval ℝ)
    (x_hat : n → ℝ) :
    IsMaxTolPoint A_I b_I x_hat ↔ ∀ x : n → ℝ, tol A_I b_I x ≤ tol A_I b_I x_hat :=
  Iff.rfl

/-- Supremum of the recognizing functional
$\sup_{x \in \mathbb{R}^n} \mathrm{Tol}(x, \mathbf{A}, \mathbf{b})$. -/
@[expose] def maxTol {m n : Type*} [Fintype n]
    (A_I : Matrix m n (NonemptyInterval ℝ)) (b_I : m → NonemptyInterval ℝ) : ℝ :=
  sSup (Set.range (tol A_I b_I))

/-- Definitional expansion of `maxTol`. -/
theorem maxTol_def {m n : Type*} [Fintype n]
    (A_I : Matrix m n (NonemptyInterval ℝ)) (b_I : m → NonemptyInterval ℝ) :
    maxTol A_I b_I = sSup (Set.range (tol A_I b_I)) :=
  rfl

/-- When `x_hat` is a global maximizer of `tol A_I b_I`, `maxTol A_I b_I` equals
`tol A_I b_I x_hat`. -/
theorem maxTol_eq_of_isMaxTolPoint {m n : Type*} [Fintype n]
    {A_I : Matrix m n (NonemptyInterval ℝ)} {b_I : m → NonemptyInterval ℝ} {x_hat : n → ℝ}
    (hx : IsMaxTolPoint A_I b_I x_hat) :
    maxTol A_I b_I = tol A_I b_I x_hat := by
  refine le_antisymm (csSup_le ⟨tol A_I b_I x_hat, ⟨x_hat, rfl⟩⟩ ?_) (le_csSup ?_ ⟨x_hat, rfl⟩)
  · rintro _ ⟨x, rfl⟩
    exact hx x
  · exact ⟨tol A_I b_I x_hat, by rintro _ ⟨x, rfl⟩; exact hx x⟩

end RecognizingFunctional

/-! ### Spectral condition number, transpose invariance, and variability measures -/

section VariabilityMeasures

/-- Largest singular value $\sigma_{\max}(A)$ of a real $m \times n$ matrix `A`. -/
@[expose] def sigmaMax {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : ℝ :=
  (Matrix.toEuclideanLin A).singularValues 0

/-- Definitional expansion of `sigmaMax`. -/
theorem sigmaMax_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    sigmaMax A = (Matrix.toEuclideanLin A).singularValues 0 := rfl

/-- Smallest rectangular singular value $\sigma_{\min}(A)$ of a real $m \times n$ matrix `A`,
indexed at $\min(m, n) - 1$ for $\min(m, n) \ge 1$ and $0$ when $m = 0$ or $n = 0$.
This convention agrees with $\sigma_{\min}(A^\top)$ for both tall ($m \ge n$) and wide ($m < n$)
matrices. -/
@[expose] def sigmaMin {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : ℝ :=
  if 0 < min (Fintype.card m) (Fintype.card n) then
    (Matrix.toEuclideanLin A).singularValues (min (Fintype.card m) (Fintype.card n) - 1)
  else 0

/-- Definitional expansion of `sigmaMin`. -/
theorem sigmaMin_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    sigmaMin A = if 0 < min (Fintype.card m) (Fintype.card n) then
      (Matrix.toEuclideanLin A).singularValues (min (Fintype.card m) (Fintype.card n) - 1)
    else 0 := rfl

/-- When `Fintype.card n ≤ Fintype.card m`, `sigmaMin A` indexes at `Fintype.card n - 1`. -/
theorem sigmaMin_eq_of_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (hcard : Fintype.card n ≤ Fintype.card m) :
    sigmaMin A = if 0 < Fintype.card n then
      (Matrix.toEuclideanLin A).singularValues (Fintype.card n - 1)
    else 0 := by
  rw [sigmaMin_def, min_eq_right hcard]

/-- Both `sigmaMax` and `sigmaMin` are always nonnegative. -/
theorem sigmaMax_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : 0 ≤ sigmaMax A :=
  LinearMap.singularValues_nonneg _ 0

/-- `sigmaMin` is always nonnegative. -/
theorem sigmaMin_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : 0 ≤ sigmaMin A := by
  rw [sigmaMin_def]
  split_ifs
  · exact LinearMap.singularValues_nonneg _ _
  · exact le_rfl

/-- Positivity of `sigmaMin A` implies both dimensions `m` and `n` are nonempty. -/
theorem card_pos_of_sigmaMin_pos {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (hmin : 0 < sigmaMin A) :
    0 < Fintype.card m ∧ 0 < Fintype.card n := by
  by_contra hnot
  have hle0 : min (Fintype.card m) (Fintype.card n) = 0 := by omega
  have hz : sigmaMin A = 0 := by simp [sigmaMin_def, hle0]
  linarith

/-- Transpose preserves all singular values of `Matrix.toEuclideanLin A` over `ℝ`. -/
theorem singularValues_toEuclideanLin_transpose {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    (Matrix.toEuclideanLin A.transpose).singularValues =
      (Matrix.toEuclideanLin A).singularValues := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]

/-- Transpose invariance of $\sigma_{\max}$: $\sigma_{\max}(A^\top) = \sigma_{\max}(A)$. -/
theorem sigmaMax_transpose {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    sigmaMax A.transpose = sigmaMax A := by
  simp only [sigmaMax_def, singularValues_toEuclideanLin_transpose]

/-- Transpose invariance of $\sigma_{\min}$: $\sigma_{\min}(A^\top) = \sigma_{\min}(A)$. -/
theorem sigmaMin_transpose {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    sigmaMin A.transpose = sigmaMin A := by
  simp only [sigmaMin_def, singularValues_toEuclideanLin_transpose, min_comm]

/-- Spectral condition number $\mathrm{cond}_2(A) = \sigma_{\max}(A) / \sigma_{\min}(A)$. -/
@[expose] def spectralCond2 {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : ℝ :=
  sigmaMax A / sigmaMin A

/-- Definitional expansion of `spectralCond2`. -/
theorem spectralCond2_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    spectralCond2 A = sigmaMax A / sigmaMin A := rfl

/-- Spectral condition number is always nonnegative. -/
theorem spectralCond2_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : 0 ≤ spectralCond2 A :=
  div_nonneg (sigmaMax_nonneg A) (sigmaMin_nonneg A)

/-- For any matrix with $\sigma_{\min}(A) > 0$, $\mathrm{cond}_2(A) \ge 1$. -/
theorem one_le_spectralCond2 {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (hmin : 0 < sigmaMin A) :
    1 ≤ spectralCond2 A := by
  have hm_pos : 0 < min (Fintype.card m) (Fintype.card n) := by
    have ⟨hm, hn⟩ := card_pos_of_sigmaMin_pos hmin
    exact lt_min hm hn
  rw [spectralCond2_def, one_le_div hmin, sigmaMin_def,
    ite_eq_left_iff.mpr fun h ↦ absurd hm_pos h, sigmaMax_def]
  exact (Matrix.toEuclideanLin A).singularValues_antitone (Nat.zero_le _)

/-- Transpose invariance of the spectral condition number:
$\mathrm{cond}_2(A^\top) = \mathrm{cond}_2(A)$. -/
theorem spectralCond2_transpose {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    spectralCond2 A.transpose = spectralCond2 A := by
  rw [spectralCond2_def, spectralCond2_def, sigmaMax_transpose, sigmaMin_transpose]

/-- Predicate asserting that the interval matrix $\mathbf{A}$ contains at least one point matrix
$A \in \mathbf{A}$ of full rank $\min(m, n)$, i.e., $\sigma_{\min}(A) > 0$. -/
@[expose] def HasFullRankMember {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A_I : Matrix m n (NonemptyInterval ℝ)) : Prop :=
  ∃ A : Matrix m n ℝ, MatrixMem A_I A ∧ 0 < sigmaMin A

/-- Transpose invariance of `HasFullRankMember`. -/
theorem hasFullRankMember_transpose_iff {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A_I : Matrix m n (NonemptyInterval ℝ)) :
    HasFullRankMember A_I.transpose ↔ HasFullRankMember A_I := by
  constructor
  · rintro ⟨A, hA, hmin⟩
    refine ⟨A.transpose, fun i j ↦ hA j i, ?_⟩
    simpa only [sigmaMin_transpose] using hmin
  · rintro ⟨A, hA, hmin⟩
    refine ⟨A.transpose, fun i j ↦ hA j i, ?_⟩
    simpa only [sigmaMin_transpose] using hmin

/-- Minimum spectral condition number $\min_{A \in \mathbf{A}} \mathrm{cond}_2(A)$ over
full-rank point matrices $A \in \mathbf{A}$ ($\sigma_{\min}(A) > 0$). Note that when all point
matrices in $\mathbf{A}$ have incomplete rank ($\neg\,\mathrm{HasFullRankMember}\,\mathbf{A}$), the
extended-real carrier `minSpectralCond2Ext` equals $\top = +\infty$. -/
@[expose] def minSpectralCond2 {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A_I : Matrix m n (NonemptyInterval ℝ)) : ℝ :=
  sInf {c : ℝ | ∃ A : Matrix m n ℝ, MatrixMem A_I A ∧ 0 < sigmaMin A ∧ c = spectralCond2 A}

/-- Definitional expansion of `minSpectralCond2`. -/
theorem minSpectralCond2_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A_I : Matrix m n (NonemptyInterval ℝ)) :
    minSpectralCond2 A_I =
      sInf {c : ℝ | ∃ A : Matrix m n ℝ, MatrixMem A_I A ∧ 0 < sigmaMin A ∧ c = spectralCond2 A} :=
  rfl

/-- `minSpectralCond2` is always nonnegative. -/
theorem minSpectralCond2_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A_I : Matrix m n (NonemptyInterval ℝ)) : 0 ≤ minSpectralCond2 A_I := by
  rw [minSpectralCond2_def]
  refine Real.sInf_nonneg ?_
  rintro c ⟨A, _, _, rfl⟩
  exact spectralCond2_nonneg A

/-- Whenever `A_I` contains a full-rank point matrix, `1 ≤ minSpectralCond2 A_I`. -/
theorem one_le_minSpectralCond2 {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A_I : Matrix m n (NonemptyInterval ℝ)} (hfr : HasFullRankMember A_I) :
    1 ≤ minSpectralCond2 A_I := by
  obtain ⟨A₀, hA₀, hmin₀⟩ := hfr
  rw [minSpectralCond2_def]
  refine le_csInf ⟨spectralCond2 A₀, A₀, hA₀, hmin₀, rfl⟩ ?_
  rintro c ⟨A, _, hmin, rfl⟩
  exact one_le_spectralCond2 hmin

/-- Transpose invariance of $\min_{A \in \mathbf{A}} \mathrm{cond}_2(A)$:
`minSpectralCond2 A_I.transpose = minSpectralCond2 A_I`. -/
theorem minSpectralCond2_transpose {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A_I : Matrix m n (NonemptyInterval ℝ)) :
    minSpectralCond2 A_I.transpose = minSpectralCond2 A_I := by
  rw [minSpectralCond2_def, minSpectralCond2_def]
  congr 1
  ext c
  constructor
  · rintro ⟨A, hA, hmin, rfl⟩
    refine ⟨A.transpose, fun i j ↦ hA j i, ?_, ?_⟩
    · simpa only [sigmaMin_transpose] using hmin
    · exact (spectralCond2_transpose A).symm
  · rintro ⟨A, hA, hmin, rfl⟩
    refine ⟨A.transpose, fun i j ↦ hA j i, ?_, ?_⟩
    · simpa only [sigmaMin_transpose] using hmin
    · exact (spectralCond2_transpose A).symm

/-- Extended-real minimum spectral condition number $\min_{A \in \mathbf{A}} \mathrm{cond}_2(A)$
in `WithTop ℝ`, taking value $\top = +\infty$ when every point matrix $A \in \mathbf{A}$ has
incomplete rank ($\sigma_{\min}(A) = 0$) and $\uparrow (\mathrm{minSpectralCond2}\,\mathbf{A})$
otherwise (Section 2.2). -/
@[expose] def minSpectralCond2Ext {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A_I : Matrix m n (NonemptyInterval ℝ)) : WithTop ℝ :=
  @ite (WithTop ℝ) (HasFullRankMember A_I) (Classical.propDecidable _)
    (minSpectralCond2 A_I : WithTop ℝ) ⊤

/-- Characterization of infinite condition number: `minSpectralCond2Ext A_I = ⊤` if and only if
$\sigma_{\min}(A) = 0$ for every point matrix $A \in \mathbf{A}$ (Section 2.2). -/
theorem minSpectralCond2Ext_eq_top_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A_I : Matrix m n (NonemptyInterval ℝ)) :
    minSpectralCond2Ext A_I = ⊤ ↔ ∀ A : Matrix m n ℝ, MatrixMem A_I A → sigmaMin A = 0 := by
  classical
  rw [minSpectralCond2Ext]
  split_ifs with hfr
  · simp only [WithTop.coe_ne_top, false_iff, not_forall]
    obtain ⟨A, hA, hmin⟩ := hfr
    exact ⟨A, hA, hmin.ne'⟩
  · simp only [true_iff]
    intro A hA
    by_contra hne
    exact hfr ⟨A, hA, lt_of_le_of_ne (sigmaMin_nonneg A) (Ne.symm hne)⟩

/-- In the finite full-rank regime, `minSpectralCond2Ext A_I` coerces from
`minSpectralCond2 A_I`. -/
theorem minSpectralCond2Ext_eq_coe {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A_I : Matrix m n (NonemptyInterval ℝ)} (hfr : HasFullRankMember A_I) :
    minSpectralCond2Ext A_I = (minSpectralCond2 A_I : WithTop ℝ) := by
  classical
  simp only [minSpectralCond2Ext]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hfr h

/-- Transpose invariance of `minSpectralCond2Ext`. -/
theorem minSpectralCond2Ext_transpose {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A_I : Matrix m n (NonemptyInterval ℝ)) :
    minSpectralCond2Ext A_I.transpose = minSpectralCond2Ext A_I := by
  classical
  by_cases hfr : HasFullRankMember A_I
  · have hfr' : HasFullRankMember A_I.transpose := (hasFullRankMember_transpose_iff A_I).mpr hfr
    rw [minSpectralCond2Ext_eq_coe hfr', minSpectralCond2Ext_eq_coe hfr,
      minSpectralCond2_transpose]
  · have hfr' : ¬ HasFullRankMember A_I.transpose := by
      rwa [hasFullRankMember_transpose_iff A_I]
    simp only [minSpectralCond2Ext]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hfr',
      ite_eq_right_iff.mpr fun h ↦ absurd h hfr]

/-- Most representative point $\hat{\mathbf{b}} = \frac{1}{2}(|\mathrm{mid}\,\mathbf{b} +
\mathrm{rad}\,\mathbf{b}| + |\mathrm{mid}\,\mathbf{b} - \mathrm{rad}\,\mathbf{b}|)$
of the right-hand side interval vector $\mathbf{b}$ (Section 2.2, Eq. (7)). -/
@[expose] def representativeRhs {m : Type*} (b_I : m → NonemptyInterval ℝ) (i : m) : ℝ :=
  (|intervalMid (b_I i) + intervalRad (b_I i)| +
    |intervalMid (b_I i) - intervalRad (b_I i)|) / 2

/-- Definitional expansion of `representativeRhs`. -/
theorem representativeRhs_def {m : Type*} (b_I : m → NonemptyInterval ℝ) (i : m) :
    representativeRhs b_I i =
      (|intervalMid (b_I i) + intervalRad (b_I i)| +
        |intervalMid (b_I i) - intervalRad (b_I i)|) / 2 := rfl

/-- Endpoint formula $\hat{\mathbf{b}}_i = \frac{1}{2}(|\overline{\mathbf{b}}_i| +
|\underline{\mathbf{b}}_i|)$. -/
theorem representativeRhs_eq_half_abs_snd_add_abs_fst {m : Type*}
    (b_I : m → NonemptyInterval ℝ) (i : m) :
    representativeRhs b_I i = (|(b_I i).snd| + |(b_I i).fst|) / 2 := by
  rw [representativeRhs_def, intervalMid_add_intervalRad, intervalMid_sub_intervalRad]

/-- Every component of $\hat{\mathbf{b}}$ is nonnegative. -/
theorem representativeRhs_nonneg {m : Type*} (b_I : m → NonemptyInterval ℝ) (i : m) :
    0 ≤ representativeRhs b_I i := by
  rw [representativeRhs_def]
  positivity

/-- When $0 \notin \mathbf{b}_i$, $\hat{\mathbf{b}}_i = |\mathrm{mid}\,\mathbf{b}_i|$. -/
theorem representativeRhs_eq_abs_mid_of_not_mem_zero {m : Type*}
    {b_I : m → NonemptyInterval ℝ} {i : m} (hz : (0 : ℝ) ∉ b_I i) :
    representativeRhs b_I i = |intervalMid (b_I i)| := by
  rw [representativeRhs_eq_half_abs_snd_add_abs_fst, intervalMid_def]
  rw [NonemptyInterval.mem_def, not_and_or, not_le, not_le] at hz
  rcases hz with hfst | hsnd
  · have hsnd0 : 0 < (b_I i).snd := lt_of_lt_of_le hfst (b_I i).fst_le_snd
    rw [abs_of_pos hsnd0, abs_of_pos hfst, abs_of_pos (by linarith)]
    ring
  · have hfst0 : (b_I i).fst < 0 := lt_of_le_of_lt (b_I i).fst_le_snd hsnd
    rw [abs_of_neg hsnd, abs_of_neg hfst0, abs_of_neg (by linarith)]
    ring

/-- When $0 \in \mathbf{b}_i$, $\hat{\mathbf{b}}_i = \mathrm{rad}\,\mathbf{b}_i$. -/
theorem representativeRhs_eq_rad_of_mem_zero {m : Type*}
    {b_I : m → NonemptyInterval ℝ} {i : m} (hz : (0 : ℝ) ∈ b_I i) :
    representativeRhs b_I i = intervalRad (b_I i) := by
  rw [NonemptyInterval.mem_def] at hz
  rw [representativeRhs_eq_half_abs_snd_add_abs_fst, intervalRad_def,
    abs_of_nonneg hz.2, abs_of_nonpos hz.1]
  ring

/-- Euclidean 2-norm $\|x\|_2 = \left(\sum_i |x_i|^2\right)^{1/2}$ of a coordinate vector `x`. -/
@[expose] def euclideanNorm {n : Type*} [Fintype n] (x : n → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 x : EuclideanSpace ℝ n)‖

/-- Definitional expansion of `euclideanNorm`. -/
theorem euclideanNorm_def {n : Type*} [Fintype n] (x : n → ℝ) :
    euclideanNorm x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ n)‖ := rfl

/-- `euclideanNorm` is nonnegative. -/
theorem euclideanNorm_nonneg {n : Type*} [Fintype n] (x : n → ℝ) : 0 ≤ euclideanNorm x :=
  norm_nonneg _

/-- Squared Euclidean 2-norm equals $\sum_i x_i^2$. -/
theorem euclideanNorm_sq {n : Type*} [Fintype n] (x : n → ℝ) :
    euclideanNorm x ^ 2 = ∑ i : n, x i ^ 2 := by
  rw [euclideanNorm_def, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

/-- Real-valued interval variability of the estimate (Section 2.2, Eq. (6)):
$\mathrm{IVE}(\mathbf{A}, \mathbf{b}) = \sqrt{n} \cdot \mathrm{Tol}(\hat{x}, \mathbf{A},
\mathbf{b}) \cdot \left(\min_{A \in \mathbf{A}} \mathrm{cond}_2\,A\right) \cdot
\frac{\|\hat{x}\|_2}{\|\hat{\mathbf{b}}\|_2}$ in the finite full-rank regime.
See `iveExt` for the extended-real formulation capturing $+\infty$ when all $A \in \mathbf{A}$
have $\sigma_{\min}(A) = 0$. -/
@[expose] def ive {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A_I : Matrix m n (NonemptyInterval ℝ)) (b_I : m → NonemptyInterval ℝ)
    (x_hat : n → ℝ) : ℝ :=
  Real.sqrt (Fintype.card n) * tol A_I b_I x_hat * minSpectralCond2 A_I *
    (euclideanNorm x_hat / euclideanNorm (representativeRhs b_I))

/-- Definitional expansion of `ive`. -/
theorem ive_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A_I : Matrix m n (NonemptyInterval ℝ)) (b_I : m → NonemptyInterval ℝ) (x_hat : n → ℝ) :
    ive A_I b_I x_hat =
      Real.sqrt (Fintype.card n) * tol A_I b_I x_hat * minSpectralCond2 A_I *
        (euclideanNorm x_hat / euclideanNorm (representativeRhs b_I)) :=
  rfl

/-- Real-valued relative variability measure (Section 2.2, Eq. (8)):
$\mathrm{RVE}(\mathbf{A}, \mathbf{b}) = n \cdot \left(\min_{A \in \mathbf{A}} \mathrm{cond}_2\,A
\right) \cdot \frac{\mathrm{Tol}(\hat{x}, \mathbf{A}, \mathbf{b})}{\|\hat{\mathbf{b}}\|_2}$
in the finite full-rank regime. See `rveExt` for the extended-real formulation. -/
@[expose] def rve {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A_I : Matrix m n (NonemptyInterval ℝ)) (b_I : m → NonemptyInterval ℝ)
    (x_hat : n → ℝ) : ℝ :=
  (Fintype.card n : ℝ) * minSpectralCond2 A_I *
    (tol A_I b_I x_hat / euclideanNorm (representativeRhs b_I))

/-- Definitional expansion of `rve`. -/
theorem rve_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A_I : Matrix m n (NonemptyInterval ℝ)) (b_I : m → NonemptyInterval ℝ) (x_hat : n → ℝ) :
    rve A_I b_I x_hat =
      (Fintype.card n : ℝ) * minSpectralCond2 A_I *
        (tol A_I b_I x_hat / euclideanNorm (representativeRhs b_I)) :=
  rfl

/-- Extended-real interval variability measure `iveExt` in `WithTop ℝ`, returning
$\top = +\infty$ when every matrix $A \in \mathbf{A}$ has $\sigma_{\min}(A) = 0$ and
$\uparrow (\mathrm{ive}\,\mathbf{A}\,\mathbf{b}\,\hat{x})$ otherwise (Section 2.2). -/
@[expose] def iveExt {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A_I : Matrix m n (NonemptyInterval ℝ)) (b_I : m → NonemptyInterval ℝ)
    (x_hat : n → ℝ) : WithTop ℝ :=
  @ite (WithTop ℝ) (HasFullRankMember A_I) (Classical.propDecidable _)
    (ive A_I b_I x_hat : WithTop ℝ) ⊤

/-- Extended-real relative variability measure `rveExt` in `WithTop ℝ`, returning
$\top = +\infty$ when every matrix $A \in \mathbf{A}$ has $\sigma_{\min}(A) = 0$ and
$\uparrow (\mathrm{rve}\,\mathbf{A}\,\mathbf{b}\,\hat{x})$ otherwise (Section 2.2). -/
@[expose] def rveExt {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A_I : Matrix m n (NonemptyInterval ℝ)) (b_I : m → NonemptyInterval ℝ)
    (x_hat : n → ℝ) : WithTop ℝ :=
  @ite (WithTop ℝ) (HasFullRankMember A_I) (Classical.propDecidable _)
    (rve A_I b_I x_hat : WithTop ℝ) ⊤

/-- `iveExt` equals $\top$ if and only if every point matrix in `A_I` has $\sigma_{\min}(A) = 0$
(Section 2.2). -/
theorem iveExt_eq_top_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A_I : Matrix m n (NonemptyInterval ℝ)) (b_I : m → NonemptyInterval ℝ) (x_hat : n → ℝ) :
    iveExt A_I b_I x_hat = ⊤ ↔ ∀ A : Matrix m n ℝ, MatrixMem A_I A → sigmaMin A = 0 := by
  classical
  rw [iveExt, ← minSpectralCond2Ext_eq_top_iff A_I, minSpectralCond2Ext]
  by_cases hfr : HasFullRankMember A_I
  · simp [hfr]
  · simp [hfr]

/-- `rveExt` equals $\top$ if and only if every point matrix in `A_I` has $\sigma_{\min}(A) = 0$
(Section 2.2). -/
theorem rveExt_eq_top_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A_I : Matrix m n (NonemptyInterval ℝ)) (b_I : m → NonemptyInterval ℝ) (x_hat : n → ℝ) :
    rveExt A_I b_I x_hat = ⊤ ↔ ∀ A : Matrix m n ℝ, MatrixMem A_I A → sigmaMin A = 0 := by
  classical
  rw [rveExt, ← minSpectralCond2Ext_eq_top_iff A_I, minSpectralCond2Ext]
  by_cases hfr : HasFullRankMember A_I
  · simp [hfr]
  · simp [hfr]

/-- In the finite full-rank regime, `iveExt` coerces from `ive`. -/
theorem iveExt_eq_coe {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A_I : Matrix m n (NonemptyInterval ℝ)} (b_I : m → NonemptyInterval ℝ) (x_hat : n → ℝ)
    (hfr : HasFullRankMember A_I) :
    iveExt A_I b_I x_hat = (ive A_I b_I x_hat : WithTop ℝ) := by
  classical
  simp only [iveExt]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hfr h

/-- In the finite full-rank regime, `rveExt` coerces from `rve`. -/
theorem rveExt_eq_coe {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A_I : Matrix m n (NonemptyInterval ℝ)} (b_I : m → NonemptyInterval ℝ) (x_hat : n → ℝ)
    (hfr : HasFullRankMember A_I) :
    rveExt A_I b_I x_hat = (rve A_I b_I x_hat : WithTop ℝ) := by
  classical
  simp only [rveExt]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hfr h

end VariabilityMeasures

end

end Papers.arxiv_2003_05126
