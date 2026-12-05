module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Motamed, "Hierarchical Low-Rank
   Approximation of Regularized Wasserstein Distance", arXiv:2004.12511 (v1),
   https://arxiv.org/abs/2004.12511. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Hadamard

/-!
# Shared Definitions for Hierarchical Low-Rank Regularized Wasserstein Distance

This module collects the core shared definitions used across the formalization of
Mohammad Motamed, *Hierarchical Low-Rank Approximation of Regularized Wasserstein Distance*
(`arXiv:2004.12511v1`):

## Main declarations

* `Papers.arxiv_2004_12511.probSimplex`: the probability simplex
  $\Sigma_n = \{ \mathbf{f} \in \mathbb{R}_+^n : \mathbf{f}^\top \mathbf{1}_n = 1 \}$.
* `Papers.arxiv_2004_12511.metricMatrixCone`: the cone $\mathcal{M}^{n \times n}$ of
  nonnegative distance matrices vanishing precisely on the diagonal and satisfying the triangle
  inequality.
* `Papers.arxiv_2004_12511.entryExp`: the entrywise exponential $\exp[A] = [\exp(A_{ij})]$
  of a real matrix.
* `Papers.arxiv_2004_12511.gibbsKernel`: the Gibbs kernel matrix $Q = \exp[-\lambda C]$.
* `Papers.arxiv_2004_12511.weightedGibbsKernel`: the cost-weighted Gibbs kernel
  $\hat{Q} = Q \odot C$.
* `Papers.arxiv_2004_12511.IsAsymptoticallySmoothWith` and
  `Papers.arxiv_2004_12511.IsAsymptoticallySmooth`: asymptotically smooth one-dimensional
  kernel functions.

## Source correspondence

* Section 2.1 (`Fast_Sink.tex`): `probSimplex`, `metricMatrixCone`.
* Section 2.2 (Eqs. (8), (14)) and Appendix Lemma 1:
  `entryExp`, `gibbsKernel`, `weightedGibbsKernel`.
* Section 3.1 Definition 2 (Eq. (15)):
  `IsAsymptoticallySmoothWith`, `IsAsymptoticallySmooth`.

## Formalization notes

None specific to this module; see `README.md` (`## Formalization Notes`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2004_12511

section ProbabilitySimplex

/-- The probability simplex $\Sigma_\iota = \{ f \in \mathbb{R}_+^\iota : \sum_i f_i = 1 \}$
of nonnegative vectors with unit total mass. -/
def probSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {f | (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1}

/-- Definitional unfolding of `probSimplex`. -/
theorem probSimplex_def (ι : Type*) [Fintype ι] :
    probSimplex ι = {f | (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1} := by
  rfl

variable {ι : Type*} [Fintype ι]

/-- Membership characterization for `probSimplex`. -/
@[simp]
theorem mem_probSimplex {f : ι → ℝ} :
    f ∈ probSimplex ι ↔ (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1 := by
  exact Iff.rfl

/-- Equivalent characterization of `probSimplex` using the dot product with the all-ones vector
$\mathbf{1}$. -/
theorem mem_probSimplex_iff_dotProduct {f : ι → ℝ} :
    f ∈ probSimplex ι ↔ (∀ i, 0 ≤ f i) ∧ dotProduct f (fun _ ↦ (1 : ℝ)) = 1 := by
  simp [probSimplex_def, dotProduct]

/-- Every entry of a vector in `probSimplex ι` lies in `[0, 1]`. -/
theorem mem_Icc_of_mem_probSimplex {f : ι → ℝ} (hf : f ∈ probSimplex ι) (i : ι) :
    f i ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨hf.1 i, hf.2 ▸ Finset.single_le_sum (fun j _ ↦ hf.1 j) (Finset.mem_univ i)⟩

end ProbabilitySimplex

section MetricMatrixCone

/-- The cone $\mathcal{M}^{\iota \times \iota}$ of nonnegative metric (distance) matrices:
entrywise nonnegative, vanishing if and only if $i = j$, and satisfying the triangle inequality
$C_{ij} \le C_{ik} + C_{kj}$. -/
def metricMatrixCone (ι : Type*) : Set (Matrix ι ι ℝ) :=
  {C | (∀ i j, 0 ≤ C i j) ∧ (∀ i j, C i j = 0 ↔ i = j) ∧
    (∀ i j k, C i j ≤ C i k + C k j)}

/-- Definitional unfolding of `metricMatrixCone`. -/
theorem metricMatrixCone_def (ι : Type*) :
    metricMatrixCone ι =
      {C | (∀ i j, 0 ≤ C i j) ∧ (∀ i j, C i j = 0 ↔ i = j) ∧
        (∀ i j k, C i j ≤ C i k + C k j)} := by
  rfl

variable {ι : Type*}

/-- Membership characterization for `metricMatrixCone`. -/
@[simp]
theorem mem_metricMatrixCone {C : Matrix ι ι ℝ} :
    C ∈ metricMatrixCone ι ↔
      (∀ i j, 0 ≤ C i j) ∧ (∀ i j, C i j = 0 ↔ i = j) ∧
        (∀ i j k, C i j ≤ C i k + C k j) := by
  exact Iff.rfl

/-- Every matrix in `metricMatrixCone` vanishes on its diagonal. -/
theorem metricMatrixCone_diag_eq_zero {C : Matrix ι ι ℝ} (hC : C ∈ metricMatrixCone ι) (i : ι) :
    C i i = 0 := by
  exact (hC.2.1 i i).2 rfl

end MetricMatrixCone

section EntryExpAndGibbs

variable {ι κ : Type*}

/-- The entrywise exponential $\exp[A] = [\exp(A_{ij})]$ of a real matrix. -/
noncomputable def entryExp (A : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  A.map Real.exp

/-- Definitional unfolding of `entryExp`. -/
theorem entryExp_def (A : Matrix ι κ ℝ) : entryExp A = A.map Real.exp := by
  rfl

/-- Entrywise evaluation of `entryExp`. -/
@[simp]
theorem entryExp_apply (A : Matrix ι κ ℝ) (i : ι) (j : κ) :
    entryExp A i j = Real.exp (A i j) := by
  rfl

/-- Every entry of `entryExp A` is strictly positive. -/
theorem entryExp_pos (A : Matrix ι κ ℝ) (i : ι) (j : κ) : 0 < entryExp A i j := by
  exact Real.exp_pos (A i j)

/-- Transpose commutes with entrywise exponential. -/
@[simp]
theorem transpose_entryExp (A : Matrix ι κ ℝ) : (entryExp A)ᵀ = entryExp Aᵀ := by
  ext i j
  rfl

/-- Entrywise exponential converts matrix addition into the Hadamard product. -/
theorem entryExp_add (A B : Matrix ι κ ℝ) :
    entryExp (A + B) = entryExp A ⊙ entryExp B := by
  ext i j
  simp [entryExp_apply, Real.exp_add]

/-- The Gibbs kernel matrix $Q = \exp[-\lambda C]$ associated with cost matrix $C$ and
regularization parameter $\lambda$. -/
noncomputable def gibbsKernel (C : Matrix ι κ ℝ) (lam : ℝ) : Matrix ι κ ℝ :=
  entryExp (-lam • C)

/-- Definitional unfolding of `gibbsKernel`. -/
theorem gibbsKernel_def (C : Matrix ι κ ℝ) (lam : ℝ) :
    gibbsKernel C lam = entryExp (-lam • C) := by
  rfl

/-- Entrywise evaluation of `gibbsKernel`. -/
@[simp]
theorem gibbsKernel_apply (C : Matrix ι κ ℝ) (lam : ℝ) (i : ι) (j : κ) :
    gibbsKernel C lam i j = Real.exp (-(lam * C i j)) := by
  simp [gibbsKernel_def, entryExp_apply]

/-- Every entry of `gibbsKernel C lam` is strictly positive. -/
theorem gibbsKernel_pos (C : Matrix ι κ ℝ) (lam : ℝ) (i : ι) (j : κ) :
    0 < gibbsKernel C lam i j := by
  rw [gibbsKernel_apply]
  exact Real.exp_pos _

/-- Transpose of `gibbsKernel`. -/
@[simp]
theorem transpose_gibbsKernel (C : Matrix ι κ ℝ) (lam : ℝ) :
    (gibbsKernel C lam)ᵀ = gibbsKernel Cᵀ lam := by
  ext i j
  simp [gibbsKernel_apply]

/-- The cost-weighted Gibbs kernel $\hat{Q} = Q \odot C = \exp[-\lambda C] \odot C$. -/
noncomputable def weightedGibbsKernel (C : Matrix ι κ ℝ) (lam : ℝ) : Matrix ι κ ℝ :=
  gibbsKernel C lam ⊙ C

/-- Definitional unfolding of `weightedGibbsKernel`. -/
theorem weightedGibbsKernel_def (C : Matrix ι κ ℝ) (lam : ℝ) :
    weightedGibbsKernel C lam = gibbsKernel C lam ⊙ C := by
  rfl

/-- Entrywise evaluation of `weightedGibbsKernel`. -/
@[simp]
theorem weightedGibbsKernel_apply (C : Matrix ι κ ℝ) (lam : ℝ) (i : ι) (j : κ) :
    weightedGibbsKernel C lam i j = Real.exp (-(lam * C i j)) * C i j := by
  simp [weightedGibbsKernel_def, gibbsKernel_apply]

end EntryExpAndGibbs

section AsymptoticSmoothness

/-- A one-dimensional kernel $\kappa : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ is
asymptotically smooth with constants $(c_0, \alpha, \beta, s)$ if for every $y \in \mathbb{R}$,
$t \mapsto \kappa(t, y)$ is $C^\infty$ off the diagonal $\{y\}^c$, and for all $x \neq y$ and every
positive integer $m \ge 1$,
$$|\partial_x^m \kappa(x, y)| \le c_0 \, m! \, \alpha^m \, m^\beta \, |x - y|^{-m - s}.$$ -/
def IsAsymptoticallySmoothWith (κ : ℝ → ℝ → ℝ) (c₀ α β s : ℝ) : Prop :=
  (∀ y : ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ κ t y) {y}ᶜ) ∧
  ∀ (x y : ℝ), x ≠ y → ∀ m : ℕ, 1 ≤ m →
    |iteratedDeriv m (fun t ↦ κ t y) x| ≤
      c₀ * (m.factorial : ℝ) * α ^ m * (m : ℝ) ^ β * |x - y| ^ (-(m : ℝ) - s)

/-- Definitional unfolding of `IsAsymptoticallySmoothWith`. -/
theorem isAsymptoticallySmoothWith_def (κ : ℝ → ℝ → ℝ) (c₀ α β s : ℝ) :
    IsAsymptoticallySmoothWith κ c₀ α β s ↔
      (∀ y : ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ κ t y) {y}ᶜ) ∧
      ∀ (x y : ℝ), x ≠ y → ∀ m : ℕ, 1 ≤ m →
        |iteratedDeriv m (fun t ↦ κ t y) x| ≤
          c₀ * (m.factorial : ℝ) * α ^ m * (m : ℝ) ^ β * |x - y| ^ (-(m : ℝ) - s) := by
  exact Iff.rfl

/-- Extract off-diagonal $C^\infty$ smoothness from `IsAsymptoticallySmoothWith`. -/
theorem IsAsymptoticallySmoothWith.contDiffOn {κ : ℝ → ℝ → ℝ} {c₀ α β s : ℝ}
    (hκ : IsAsymptoticallySmoothWith κ c₀ α β s) (y : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ κ t y) {y}ᶜ :=
  hκ.1 y

/-- Extract the derivative growth estimate from `IsAsymptoticallySmoothWith`. -/
theorem IsAsymptoticallySmoothWith.iteratedDeriv_le {κ : ℝ → ℝ → ℝ} {c₀ α β s : ℝ}
    (hκ : IsAsymptoticallySmoothWith κ c₀ α β s) {x y : ℝ} (hxy : x ≠ y) {m : ℕ} (hm : 1 ≤ m) :
    |iteratedDeriv m (fun t ↦ κ t y) x| ≤
      c₀ * (m.factorial : ℝ) * α ^ m * (m : ℝ) ^ β * |x - y| ^ (-(m : ℝ) - s) :=
  hκ.2 x y hxy m hm

/-- A kernel $\kappa : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ is asymptotically smooth if
there exist real constants $c_0, \alpha, \beta, s$ satisfying `IsAsymptoticallySmoothWith`. -/
def IsAsymptoticallySmooth (κ : ℝ → ℝ → ℝ) : Prop :=
  ∃ c₀ α β s : ℝ, IsAsymptoticallySmoothWith κ c₀ α β s

/-- Definitional unfolding of `IsAsymptoticallySmooth`. -/
theorem isAsymptoticallySmooth_def (κ : ℝ → ℝ → ℝ) :
    IsAsymptoticallySmooth κ ↔ ∃ c₀ α β s : ℝ, IsAsymptoticallySmoothWith κ c₀ α β s := by
  exact Iff.rfl

/-- Monotonicity of `IsAsymptoticallySmoothWith` in the leading constant $c_0$. -/
theorem IsAsymptoticallySmoothWith.mono_const {κ : ℝ → ℝ → ℝ} {c₀ c₁ α β s : ℝ}
    (hκ : IsAsymptoticallySmoothWith κ c₀ α β s) (hα : 0 ≤ α) (hc : c₀ ≤ c₁) :
    IsAsymptoticallySmoothWith κ c₁ α β s := by
  refine ⟨hκ.1, fun x y hxy m hm ↦ ?_⟩
  have h1 : 0 ≤ (m.factorial : ℝ) * α ^ m * (m : ℝ) ^ β * |x - y| ^ (-(m : ℝ) - s) := by
    positivity
  calc |iteratedDeriv m (fun t ↦ κ t y) x|
      ≤ c₀ * (m.factorial : ℝ) * α ^ m * (m : ℝ) ^ β * |x - y| ^ (-(m : ℝ) - s) :=
        hκ.2 x y hxy m hm
    _ = c₀ * ((m.factorial : ℝ) * α ^ m * (m : ℝ) ^ β * |x - y| ^ (-(m : ℝ) - s)) := by ring
    _ ≤ c₁ * ((m.factorial : ℝ) * α ^ m * (m : ℝ) ^ β * |x - y| ^ (-(m : ℝ) - s)) :=
        mul_le_mul_of_nonneg_right hc h1
    _ = c₁ * (m.factorial : ℝ) * α ^ m * (m : ℝ) ^ β * |x - y| ^ (-(m : ℝ) - s) := by ring

end AsymptoticSmoothness

end Papers.arxiv_2004_12511
