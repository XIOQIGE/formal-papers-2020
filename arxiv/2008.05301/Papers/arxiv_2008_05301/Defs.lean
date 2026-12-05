module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaid Laadjal, Nacer Adjeroud, "Sharp
   estimates for the unique solution of the Hadamard-type two-point fractional boundary value
   problems", arXiv:2008.05301 (v1), https://arxiv.org/abs/2008.05301. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.HadamardDerivative

/-!
# Definitions for Hadamard Two-Point Fractional Boundary Value Problems

Defines the Lipschitz assumption $(H_1)$, the classical, Riemann--Liouville, Caputo, and
Hadamard two-point boundary value problems from Laadjal and Adjeroud (`arXiv:2008.05301v1`),
the Hadamard eigenvalue problem, the Green's function $G(x, \tau)$, the sharp and printed
exponential existence bounds, and the Ferreira Caputo kernel norm $M(\sigma, a, b)$.

## Main declarations

- `Papers.arxiv_2008_05301.SatisfiesH1`: Lipschitz condition $(H_1)$ on
  $[a, b] \times \mathbb{R}$.
- `Papers.arxiv_2008_05301.IsClassicalBVP`, `Papers.arxiv_2008_05301.IsRLBVP`,
  `Papers.arxiv_2008_05301.IsCaputoBVP`: introductory two-point BVPs Eqs. (1)--(3).
- `Papers.arxiv_2008_05301.IsHadamardBVP`, `Papers.arxiv_2008_05301.IsLinearHadamardBVP`,
  `Papers.arxiv_2008_05301.IsHadamardEigenvalueProb`: nonlinear Hadamard BVP Eq. (4), linear
  Hadamard BVP Eq. (10), and Hadamard eigenvalue problem Eq. (5).
- `Papers.arxiv_2008_05301.hadamardGreen`: Green's function $G(x, \tau)$ in Eq. (11).
- `Papers.arxiv_2008_05301.sharpHadamardBound`, `Papers.arxiv_2008_05301.printedHadamardBound`,
  `Papers.arxiv_2008_05301.eigenvalueLowerBound`: sharp existence bound (repaired), printed
  bound from Eq. (17) (used in the formal counterexample), and eigenvalue lower bound Eq. (18).
- `Papers.arxiv_2008_05301.caputoZeroPoint`, `Papers.arxiv_2008_05301.caputoZeroPointPrinted`,
  `Papers.arxiv_2008_05301.ferreiraCaputoBound`: repaired and printed Caputo quantities from
  Theorem 3.
-/

public section

open MeasureTheory PaperLib.MeasureTheory Set
open scoped ContDiff Real

namespace Papers.arxiv_2008_05301

/-! ### Lipschitz Assumption $(H_1)$ -/

/-- Assumption $(H_1)$ (`main.tex:111-113`): there exists $K > 0$ such that
$|\mathcal{F}(x, y_1) - \mathcal{F}(x, y_2)| \le K |y_1 - y_2|$ for all
$(x, y_1), (x, y_2) \in [a, b] \times \mathbb{R}$. -/
def SatisfiesH1 (a b K : ℝ) (F : ℝ → ℝ → ℝ) : Prop :=
  0 < K ∧ ∀ x ∈ Icc a b, ∀ y₁ y₂ : ℝ, |F x y₁ - F x y₂| ≤ K * |y₁ - y₂|

/-- Unfolding equivalence for `SatisfiesH1`. -/
@[simp, grind =] theorem satisfiesH1_iff (a b K : ℝ) (F : ℝ → ℝ → ℝ) :
    SatisfiesH1 a b K F ↔
      0 < K ∧ ∀ x ∈ Icc a b, ∀ y₁ y₂ : ℝ, |F x y₁ - F x y₂| ≤ K * |y₁ - y₂| := by rfl

/-! ### Introductory Two-Point BVPs (1)--(3) -/

/-- Classical two-point boundary value problem (1) (`main.tex:97-104`):
$u''(x) = \mathcal{F}(x, u(x))$ on $(a, b)$, $u(a) = A$, $u(b) = B$. -/
def IsClassicalBVP (a b A B : ℝ) (F : ℝ → ℝ → ℝ) (u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Icc a b) ∧ ContDiffOn ℝ 2 u (Ioo a b) ∧
    u a = A ∧ u b = B ∧ ∀ x ∈ Ioo a b, iteratedDeriv 2 u x = F x (u x)

/-- Unfolding equivalence for `IsClassicalBVP`. -/
@[simp, grind =] theorem isClassicalBVP_iff (a b A B : ℝ) (F : ℝ → ℝ → ℝ) (u : ℝ → ℝ) :
    IsClassicalBVP a b A B F u ↔
      ContinuousOn u (Icc a b) ∧ ContDiffOn ℝ 2 u (Ioo a b) ∧
        u a = A ∧ u b = B ∧ ∀ x ∈ Ioo a b, iteratedDeriv 2 u x = F x (u x) := by rfl

/-- Zero-solution non-vacuity witness for `IsClassicalBVP`. -/
theorem isClassicalBVP_zero_witness :
    IsClassicalBVP 0 1 0 0 (fun _ _ ↦ 0) (fun _ ↦ 0) :=
  ⟨continuousOn_const, contDiffOn_const, rfl, rfl, fun _ _ ↦ by simp⟩

/-- Riemann--Liouville fractional two-point BVP (2) (`main.tex:123-131`) for $1 < \sigma \le 2$:
${}^{\mathcal{R}}\mathfrak{D}_{a^+}^\sigma u(x) = -\mathcal{F}(x, u(x))$ on $(a, b)$,
$u(a) = 0$, $u(b) = B$. -/
def IsRLBVP (σ a b B : ℝ) (F : ℝ → ℝ → ℝ) (u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Icc a b) ∧
    ContDiffOn ℝ 2 (if σ = 2 then u else riemannLiouvilleIntegral (2 - σ) a u) (Ioo a b) ∧
    u a = 0 ∧ u b = B ∧
    ∀ x ∈ Ioo a b,
      (if σ = 2 then iteratedDeriv 2 u x else riemannLiouvilleDerivOrder 2 σ a u x) =
        -F x (u x)

/-- Unfolding equivalence for `IsRLBVP`. -/
@[simp, grind =] theorem isRLBVP_iff (σ a b B : ℝ) (F : ℝ → ℝ → ℝ) (u : ℝ → ℝ) :
    IsRLBVP σ a b B F u ↔
      ContinuousOn u (Icc a b) ∧
        ContDiffOn ℝ 2 (if σ = 2 then u else riemannLiouvilleIntegral (2 - σ) a u) (Ioo a b) ∧
        u a = 0 ∧ u b = B ∧
        ∀ x ∈ Ioo a b,
          (if σ = 2 then iteratedDeriv 2 u x else riemannLiouvilleDerivOrder 2 σ a u x) =
            -F x (u x) := by rfl

/-- Zero-solution non-vacuity witness for `IsRLBVP` at $\sigma = 2$. -/
theorem isRLBVP_zero_witness :
    IsRLBVP 2 0 1 0 (fun _ _ ↦ 0) (fun _ ↦ 0) :=
  ⟨continuousOn_const, by simp [contDiffOn_const], rfl, rfl, fun _ _ ↦ by simp⟩

/-- Regularized left-sided Caputo fractional derivative of order $1 < \sigma \le 2$ anchored at
$a$: equals $u''(x)$ when $\sigma = 2$, and
$D_{a^+}^{2, \sigma}(t \mapsto u(t) - u(a) - c(t - a))(x)$ when $1 < \sigma < 2$ with
$c = \mathrm{derivWithin}\; u\; [a, b]\; a$. Agrees with `caputoDerivExact σ a u x` for all
$u \in C^2([a, b])$. -/
noncomputable def caputoDerivReg (σ a b : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  if σ = 2 then iteratedDeriv 2 u x
  else riemannLiouvilleDerivOrder 2 σ a
    (fun t ↦ u t - u a - derivWithin u (Icc a b) a * (t - a)) x

/-- Definitional unfolding of `caputoDerivReg`. -/
lemma caputoDerivReg_def (σ a b : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    caputoDerivReg σ a b u x =
      if σ = 2 then iteratedDeriv 2 u x
      else riemannLiouvilleDerivOrder 2 σ a
        (fun t ↦ u t - u a - derivWithin u (Icc a b) a * (t - a)) x := by rfl

/-- Caputo fractional two-point BVP (3) (`main.tex:144-152`) for $1 < \sigma \le 2$:
${}^{\mathcal{C}}\mathfrak{D}_{a^+}^\sigma u(x) = -\mathcal{F}(x, u(x))$ on $(a, b)$,
$u(a) = A$, $u(b) = B$, with $u \in C^1([a, b])$ and interior $C^2$ regularity of
$I_{a^+}^{2 - \sigma}(u - u(a) - u'_{[a,b]}(a)(\cdot - a))$ (or $u \in C^2(a, b)$ at
$\sigma = 2$). -/
def IsCaputoBVP (σ a b A B : ℝ) (F : ℝ → ℝ → ℝ) (u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Icc a b) ∧
    (if σ = 2 then ContDiffOn ℝ 2 u (Ioo a b)
     else DifferentiableWithinAt ℝ u (Icc a b) a ∧
       ContDiffOn ℝ 2
         (riemannLiouvilleIntegral (2 - σ) a
           (fun t ↦ u t - u a - derivWithin u (Icc a b) a * (t - a)))
         (Ioo a b)) ∧
    u a = A ∧ u b = B ∧
    ∀ x ∈ Ioo a b, caputoDerivReg σ a b u x = -F x (u x)

/-- Unfolding equivalence for `IsCaputoBVP`. -/
@[simp, grind =] theorem isCaputoBVP_iff (σ a b A B : ℝ) (F : ℝ → ℝ → ℝ) (u : ℝ → ℝ) :
    IsCaputoBVP σ a b A B F u ↔
      ContinuousOn u (Icc a b) ∧
        (if σ = 2 then ContDiffOn ℝ 2 u (Ioo a b)
         else DifferentiableWithinAt ℝ u (Icc a b) a ∧
           ContDiffOn ℝ 2
             (riemannLiouvilleIntegral (2 - σ) a
               (fun t ↦ u t - u a - derivWithin u (Icc a b) a * (t - a)))
             (Ioo a b)) ∧
        u a = A ∧ u b = B ∧
        ∀ x ∈ Ioo a b, caputoDerivReg σ a b u x = -F x (u x) := by rfl

/-! ### Hadamard Two-Point BVPs Eqs. (4), (10), and Eigenvalue Problem Eq. (5) -/

/-- Paper-level specification of Definition 4 (Eq. (6), `main.tex:218-227`):
the unital left-sided Hadamard fractional integral satisfies
${}^{\mathcal{H}}\mathcal{I}_{a}^0 g(x) = g(x)$ and agrees with `hadamardIntegral` for
$\sigma > 0$. -/
theorem definition_4_hadamardIntegralUnital (a : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    hadamardIntegralUnital 0 a g x = g x ∧
      ∀ σ : ℝ, 0 < σ → hadamardIntegralUnital σ a g x = hadamardIntegral σ a g x :=
  ⟨hadamardIntegralUnital_zero a g x,
    fun _ hσ ↦ hadamardIntegralUnital_of_ne_zero hσ.ne' a g x⟩

/-- Paper-level specification of Definition 5 (Eq. (7), `main.tex:229-243`):
the left-sided Hadamard fractional derivative satisfies
${}^{\mathcal{H}}\mathfrak{D}_{a}^0 g(x) = g(x)$ and, for $\sigma > 0$ with
$n = \lceil \sigma \rceil$, equals $\delta^n (J_{a^+}^{n - \sigma} g)(x)$. -/
theorem definition_5_hadamardDeriv (a : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    hadamardDeriv 0 a g x = g x ∧
      ∀ σ : ℝ, 0 < σ →
        hadamardDeriv σ a g x =
          iteratedDeltaDeriv (Nat.ceil σ)
            (hadamardIntegralUnital ((Nat.ceil σ : ℝ) - σ) a g) x :=
  ⟨hadamardDeriv_zero a g x, fun σ hσ ↦ by
    rw [hadamardDeriv_def, ite_eq_right_iff.mpr fun h ↦ absurd h hσ.ne']⟩

/-- Nonlinear Hadamard fractional two-point BVP Eq. (4) (`main.tex:192-200`) for $1 < \sigma \le 2$
and $0 < a < b$: ${}^{\mathcal{H}}\mathfrak{D}_{a^+}^\sigma u(x) = -\mathcal{F}(x, u(x))$ on
$(a, b)$, $u(a) = 0$, $u(b) = B$. -/
def IsHadamardBVP (σ a b B : ℝ) (F : ℝ → ℝ → ℝ) (u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Icc a b) ∧
    ContDiffOn ℝ 2 (hadamardIntegralUnital (2 - σ) a u) (Ioo a b) ∧
    u a = 0 ∧ u b = B ∧
    ∀ x ∈ Ioo a b, hadamardDeriv σ a u x = -F x (u x)

/-- Unfolding equivalence for `IsHadamardBVP`. -/
@[simp, grind =] theorem isHadamardBVP_iff (σ a b B : ℝ) (F : ℝ → ℝ → ℝ) (u : ℝ → ℝ) :
    IsHadamardBVP σ a b B F u ↔
      ContinuousOn u (Icc a b) ∧
        ContDiffOn ℝ 2 (hadamardIntegralUnital (2 - σ) a u) (Ioo a b) ∧
        u a = 0 ∧ u b = B ∧
        ∀ x ∈ Ioo a b, hadamardDeriv σ a u x = -F x (u x) := by rfl

/-- Linear Hadamard fractional two-point BVP Eq. (10) (`main.tex:264-272`):
${}^{\mathcal{H}}\mathfrak{D}_{a^+}^\sigma u(x) = -y(x)$ on $(a, b)$, $u(a) = 0$, $u(b) = B$. -/
def IsLinearHadamardBVP (σ a b B : ℝ) (y u : ℝ → ℝ) : Prop :=
  IsHadamardBVP σ a b B (fun x _ ↦ y x) u

/-- Unfolding equivalence for `IsLinearHadamardBVP`. -/
@[simp, grind =] theorem isLinearHadamardBVP_iff (σ a b B : ℝ) (y u : ℝ → ℝ) :
    IsLinearHadamardBVP σ a b B y u ↔
      ContinuousOn u (Icc a b) ∧
        ContDiffOn ℝ 2 (hadamardIntegralUnital (2 - σ) a u) (Ioo a b) ∧
        u a = 0 ∧ u b = B ∧
        ∀ x ∈ Ioo a b, hadamardDeriv σ a u x = -y x := by rfl

/-- Zero-solution non-vacuity witness for `IsLinearHadamardBVP` at $\sigma = 2$. -/
theorem isLinearHadamardBVP_zero_witness :
    IsLinearHadamardBVP 2 1 (Real.exp 1) 0 (fun _ ↦ 0) (fun _ ↦ 0) :=
  ⟨continuousOn_const, by
    rw [sub_self, show hadamardIntegralUnital 0 1 (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 from
      funext fun t ↦ hadamardIntegralUnital_zero 1 _ t]
    exact contDiffOn_const,
   rfl, rfl, fun x _ ↦ by
    rw [show (fun _ : ℝ ↦ (0 : ℝ)) = (0 : ℝ → ℝ) from rfl, hadamardDeriv_zero_fun]
    simp⟩

/-- Hadamard fractional eigenvalue problem Eq. (5) (`main.tex:205-213`):
${}^{\mathcal{H}}\mathfrak{D}_{a^+}^\sigma u(x) = \lambda u(x)$ on $(a, b)$,
$u(a) = 0 = u(b)$. -/
def IsHadamardEigenvalueProb (σ a b lam : ℝ) (u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Icc a b) ∧
    ContDiffOn ℝ 2 (hadamardIntegralUnital (2 - σ) a u) (Ioo a b) ∧
    u a = 0 ∧ u b = 0 ∧
    ∀ x ∈ Ioo a b, hadamardDeriv σ a u x = lam * u x

/-- Unfolding equivalence for `IsHadamardEigenvalueProb`. -/
@[simp, grind =] theorem isHadamardEigenvalueProb_iff (σ a b lam : ℝ) (u : ℝ → ℝ) :
    IsHadamardEigenvalueProb σ a b lam u ↔
      ContinuousOn u (Icc a b) ∧
        ContDiffOn ℝ 2 (hadamardIntegralUnital (2 - σ) a u) (Ioo a b) ∧
        u a = 0 ∧ u b = 0 ∧
        ∀ x ∈ Ioo a b, hadamardDeriv σ a u x = lam * u x := by rfl

/-! ### Green's Function and Sharp/Printed Quantitative Bounds -/

/-- Green's function $G(x, \tau)$ for the Hadamard two-point BVP Eq. (11) (`main.tex:279-291`):
for $\tau \le x$,
$\frac{1}{\Gamma(\sigma)}\bigl((\frac{\log(x/a)}{\log(b/a)})^{\sigma - 1}
(\log(b/\tau))^{\sigma - 1} - (\log(x/\tau))^{\sigma - 1}\bigr) \frac{1}{\tau}$;
for $x < \tau$,
$\frac{1}{\Gamma(\sigma)} (\frac{\log(x/a)}{\log(b/a)})^{\sigma - 1}
(\log(b/\tau))^{\sigma - 1} \frac{1}{\tau}$. -/
noncomputable def hadamardGreen (σ a b x τ : ℝ) : ℝ :=
  if τ ≤ x then
    (1 / Real.Gamma σ) *
      (((Real.log (x / a) / Real.log (b / a)) ^ (σ - 1) * (Real.log (b / τ)) ^ (σ - 1) -
        (Real.log (x / τ)) ^ (σ - 1)) * (1 / τ))
  else
    (1 / Real.Gamma σ) *
      ((Real.log (x / a) / Real.log (b / a)) ^ (σ - 1) * (Real.log (b / τ)) ^ (σ - 1) * (1 / τ))

/-- Definitional unfolding of `hadamardGreen`. -/
lemma hadamardGreen_def (σ a b x τ : ℝ) :
    hadamardGreen σ a b x τ =
      if τ ≤ x then
        (1 / Real.Gamma σ) *
          (((Real.log (x / a) / Real.log (b / a)) ^ (σ - 1) * (Real.log (b / τ)) ^ (σ - 1) -
            (Real.log (x / τ)) ^ (σ - 1)) * (1 / τ))
      else
        (1 / Real.Gamma σ) *
          ((Real.log (x / a) / Real.log (b / a)) ^ (σ - 1) *
            (Real.log (b / τ)) ^ (σ - 1) * (1 / τ)) := by rfl

/-- Value of `hadamardGreen` in the lower triangle $\tau \le x$. -/
theorem hadamardGreen_of_le {σ a b x τ : ℝ} (h : τ ≤ x) :
    hadamardGreen σ a b x τ =
      (1 / Real.Gamma σ) *
        (((Real.log (x / a) / Real.log (b / a)) ^ (σ - 1) * (Real.log (b / τ)) ^ (σ - 1) -
          (Real.log (x / τ)) ^ (σ - 1)) * (1 / τ)) := by
  rw [hadamardGreen_def, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]

/-- Value of `hadamardGreen` in the upper triangle $x < \tau$. -/
theorem hadamardGreen_of_lt {σ a b x τ : ℝ} (h : x < τ) :
    hadamardGreen σ a b x τ =
      (1 / Real.Gamma σ) *
        ((Real.log (x / a) / Real.log (b / a)) ^ (σ - 1) *
          (Real.log (b / τ)) ^ (σ - 1) * (1 / τ)) := by
  rw [hadamardGreen_def, ite_eq_right_iff.mpr (fun hle ↦ absurd hle h.not_ge)]

/-- Sharp maximum integral constant from Lemma 8 (Eq. (13), `main.tex:338-339`):
$\frac{(\sigma - 1)^{\sigma - 1} (\log(b / a))^\sigma}{\sigma^{\sigma + 1} \Gamma(\sigma)}$. -/
noncomputable def greenMaxIntegral (σ a b : ℝ) : ℝ :=
  (σ - 1) ^ (σ - 1) * (Real.log (b / a)) ^ σ / (σ ^ (σ + 1) * Real.Gamma σ)

/-- Definitional unfolding of `greenMaxIntegral`. -/
lemma greenMaxIntegral_def (σ a b : ℝ) :
    greenMaxIntegral σ a b =
      (σ - 1) ^ (σ - 1) * (Real.log (b / a)) ^ σ / (σ ^ (σ + 1) * Real.Gamma σ) := by rfl

/-- Sharp (repaired) exponential existence bound for Theorem 9 (Eq. (17), `main.tex:406-408` with
the repaired denominator exponent $(\sigma - 1) / \sigma$ matching the contraction proof on
`main.tex:435-437` and the numerical evaluation on `main.tex:527`):
$\exp\bigl(\frac{\sigma^{(\sigma + 1)/\sigma} \Gamma(\sigma)^{1/\sigma}}{
(\sigma - 1)^{(\sigma - 1)/\sigma} K^{1/\sigma}}\bigr)$. -/
noncomputable def sharpHadamardBound (σ K : ℝ) : ℝ :=
  Real.exp (σ ^ ((σ + 1) / σ) * (Real.Gamma σ) ^ (1 / σ) /
    ((σ - 1) ^ ((σ - 1) / σ) * K ^ (1 / σ)))

/-- Definitional unfolding of `sharpHadamardBound`. -/
lemma sharpHadamardBound_def (σ K : ℝ) :
    sharpHadamardBound σ K =
      Real.exp (σ ^ ((σ + 1) / σ) * (Real.Gamma σ) ^ (1 / σ) /
        ((σ - 1) ^ ((σ - 1) / σ) * K ^ (1 / σ))) := by rfl

/-- Literal printed exponential bound from Eq. (17) (`main.tex:406-408`) with the printed exponent
$(\sigma + 1) / \sigma$ on $(\sigma - 1)$ in the denominator (refuted in `Counterexamples.lean`). -/
noncomputable def printedHadamardBound (σ K : ℝ) : ℝ :=
  Real.exp (σ ^ ((σ + 1) / σ) * (Real.Gamma σ) ^ (1 / σ) /
    ((σ - 1) ^ ((σ + 1) / σ) * K ^ (1 / σ)))

/-- Definitional unfolding of `printedHadamardBound`. -/
lemma printedHadamardBound_def (σ K : ℝ) :
    printedHadamardBound σ K =
      Real.exp (σ ^ ((σ + 1) / σ) * (Real.Gamma σ) ^ (1 / σ) /
        ((σ - 1) ^ ((σ + 1) / σ) * K ^ (1 / σ))) := by rfl

/-- Sharp eigenvalue lower bound from Theorem 10 and Corollary 11 (Eqs. (18)--(19),
`main.tex:452-453`):
$\frac{\sigma^{\sigma + 1} \Gamma(\sigma)}{(\sigma - 1)^{\sigma - 1} (\log(b / a))^\sigma}$. -/
noncomputable def eigenvalueLowerBound (σ a b : ℝ) : ℝ :=
  σ ^ (σ + 1) * Real.Gamma σ / ((σ - 1) ^ (σ - 1) * (Real.log (b / a)) ^ σ)

/-- Definitional unfolding of `eigenvalueLowerBound`. -/
lemma eigenvalueLowerBound_def (σ a b : ℝ) :
    eigenvalueLowerBound σ a b =
      σ ^ (σ + 1) * Real.Gamma σ / ((σ - 1) ^ (σ - 1) * (Real.log (b / a)) ^ σ) := by rfl

/-- Repaired sign-change root $\varphi(x)$ of the Caputo Green's function (Ferreira 2019,
Theorem 3, repairing `- 1` to `- x` in `main.tex:164`), extended continuously to $x = b$ by
$\varphi(b) = b$. -/
noncomputable def caputoZeroPoint (σ a b x : ℝ) : ℝ :=
  if x = b then b
  else (((x - a) / (b - a)) ^ (1 / (σ - 1)) * b - x) /
    (((x - a) / (b - a)) ^ (1 / (σ - 1)) - 1)

/-- Definitional unfolding of `caputoZeroPoint`. -/
lemma caputoZeroPoint_def (σ a b x : ℝ) :
    caputoZeroPoint σ a b x =
      if x = b then b
      else (((x - a) / (b - a)) ^ (1 / (σ - 1)) * b - x) /
        (((x - a) / (b - a)) ^ (1 / (σ - 1)) - 1) := by rfl

/-- Literal printed expression for $\varphi(x)$ in Theorem 3 (`main.tex:164`) with `- 1` instead of
`- x` (refuted in `Counterexamples.lean`). -/
noncomputable def caputoZeroPointPrinted (σ a b x : ℝ) : ℝ :=
  (((x - a) / (b - a)) ^ (1 / (σ - 1)) * b - 1) /
    (((x - a) / (b - a)) ^ (1 / (σ - 1)) - 1)

/-- Definitional unfolding of `caputoZeroPointPrinted`. -/
lemma caputoZeroPointPrinted_def (σ a b x : ℝ) :
    caputoZeroPointPrinted σ a b x =
      (((x - a) / (b - a)) ^ (1 / (σ - 1)) * b - 1) /
        (((x - a) / (b - a)) ^ (1 / (σ - 1)) - 1) := by rfl

/-- Pointwise integral formula inside $M(\sigma, a, b)$ in Theorem 3 (`main.tex:160-163`),
evaluated with a given zero-point function $\varphi$. -/
noncomputable def ferreiraCaputoProfile (φ : ℝ → ℝ) (σ a b x : ℝ) : ℝ :=
  (1 / Real.Gamma (σ + 1)) *
    (-2 * (x - φ x) ^ σ + 2 * ((x - a) * (b - φ x) ^ σ / (b - a)) +
      (x - a) ^ σ - (x - a) * (b - a) ^ (σ - 1))

/-- Definitional unfolding of `ferreiraCaputoProfile`. -/
lemma ferreiraCaputoProfile_def (φ : ℝ → ℝ) (σ a b x : ℝ) :
    ferreiraCaputoProfile φ σ a b x =
      (1 / Real.Gamma (σ + 1)) *
        (-2 * (x - φ x) ^ σ + 2 * ((x - a) * (b - φ x) ^ σ / (b - a)) +
          (x - a) ^ σ - (x - a) * (b - a) ^ (σ - 1)) := by rfl

/-- Repaired Ferreira Caputo bound $M(\sigma, a, b) = \sup_{x \in [a, b]}
\mathrm{ferreiraCaputoProfile}(\mathrm{caputoZeroPoint}\;\sigma\;a\;b)\;\sigma\;a\;b\;x$
from Theorem 3 (`main.tex:160-165`). -/
noncomputable def ferreiraCaputoBound (σ a b : ℝ) : ℝ :=
  sSup (ferreiraCaputoProfile (caputoZeroPoint σ a b) σ a b '' Icc a b)

/-- Definitional unfolding of `ferreiraCaputoBound`. -/
lemma ferreiraCaputoBound_def (σ a b : ℝ) :
    ferreiraCaputoBound σ a b =
      sSup (ferreiraCaputoProfile (caputoZeroPoint σ a b) σ a b '' Icc a b) := by rfl

end Papers.arxiv_2008_05301
