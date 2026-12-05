module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pintu Bhunia, Kais Feki, Kallol Paul,
   "Numerical radius inequalities for products and sums of semi-Hilbertian space operators",
   arXiv:2012.12034v1, https://arxiv.org/abs/2012.12034. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2012_12034.Preliminaries
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# $2 \times 2$ Operator Matrices on $\mathcal{H} \oplus \mathcal{H}$: Lemmas 2.4, 2.5, and 3.3

This module formalizes the $2 \times 2$ block operator framework on $\mathcal{H} \oplus \mathcal{H}$
(`WithLp 2 (H × H)`) induced by $\mathbb{A} = \mathrm{diag}(A, A)$ from Sections 2 and 3 of
`arXiv:2012.12034` (*Numerical radius inequalities for products and sums of semi-Hilbertian space
operators*, by Pintu Bhunia, Kais Feki, and Kallol Paul):

- Block operator matrices `blockOp T S X Y`, diagonal blocks `diagBlockOp T S`, off-diagonal
  blocks `offDiagBlockOp T S`, and $\mathbb{A} = \mathrm{diag}(A, A)$ (`diagA A`).
- $\mathbb{A}$-adjointability of $2 \times 2$ block operators `\eqref{diez2}`
  (`hasSemiAdjoint_blockOp`).
- **Lemma 2.4** (`\label{lem01}`):
  $\omega_{\mathbb{A}}\begin{pmatrix} 0 & T \\ S & 0 \end{pmatrix} = \frac{1}{2} \|T + S\|_A$
  for $A$-positive $T, S$.
- **Lemma 2.5** (`\label{lem02}`):
  $\omega_{\mathbb{A}}\begin{pmatrix} T & 0 \\ 0 & S \end{pmatrix} =
    \max\{\omega_A(T), \omega_A(S)\}$
  (and `\eqref{zm1}`) and
  $\left\|\begin{pmatrix} 0 & T \\ S & 0 \end{pmatrix}\right\|_{\mathbb{A}} =
   \left\|\begin{pmatrix} T & 0 \\ 0 & S \end{pmatrix}\right\|_{\mathbb{A}} =
   \max\{\|T\|_A, \|S\|_A\}$.
- **Lemma 3.3** (`\label{main2jd}`): spectral radius bound for $T_1 S_1 + T_2 S_2$.

## Main declarations

- `Papers.«arxiv-2012.12034».DirectSumHilbert`, `Papers.«arxiv-2012.12034».blockOp`,
  `Papers.«arxiv-2012.12034».diagBlockOp`, `Papers.«arxiv-2012.12034».offDiagBlockOp`,
  `Papers.«arxiv-2012.12034».diagA`: $2 \times 2$ block operator constructors.
- `Papers.«arxiv-2012.12034».hasSemiAdjoint_blockOp`: `\eqref{diez2}`.
- `Papers.«arxiv-2012.12034».lemma_2_4`: Lemma 2.4 (`\label{lem01}`).
- `Papers.«arxiv-2012.12034».lemma_2_5_a`, `Papers.«arxiv-2012.12034».lemma_2_5_a_semiAdjoint`,
  `Papers.«arxiv-2012.12034».lemma_2_5_b_offDiag`, `Papers.«arxiv-2012.12034».lemma_2_5_b_diag`:
  Lemma 2.5 (`\label{lem02}`).
- `Papers.«arxiv-2012.12034».lemma_3_3`: Lemma 3.3 (`\label{main2jd}`).
-/

@[expose] public section

namespace Papers.arxiv_2012_12034

open scoped ComplexConjugate InnerProduct InnerProductSpace
open Complex ContinuousLinearMap

section BlockDefinitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The Hilbert direct sum $\mathcal{H} \oplus \mathcal{H}$, realized via `WithLp 2 (H × H)`. -/
abbrev DirectSumHilbert (H : Type*) := WithLp 2 (H × H)

/-- The $2 \times 2$ block operator $\begin{pmatrix} T & S \\ X & Y \end{pmatrix}$ acting on
$\mathcal{H} \oplus \mathcal{H}$. -/
noncomputable def blockOp (T S X Y : H →L[ℂ] H) :
    DirectSumHilbert H →L[ℂ] DirectSumHilbert H :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.toContinuousLinearMap ∘L
    ((T ∘L fst ℂ H H + S ∘L snd ℂ H H).prod (X ∘L fst ℂ H H + Y ∘L snd ℂ H H)) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℂ H H).toContinuousLinearMap

/-- Diagonal $2 \times 2$ block operator $\begin{pmatrix} T & 0 \\ 0 & S \end{pmatrix}$. -/
noncomputable def diagBlockOp (T S : H →L[ℂ] H) :
    DirectSumHilbert H →L[ℂ] DirectSumHilbert H :=
  blockOp T 0 0 S

@[simp]
theorem diagBlockOp_def (T S : H →L[ℂ] H) :
    diagBlockOp T S = blockOp T 0 0 S := rfl

/-- Off-diagonal $2 \times 2$ block operator $\begin{pmatrix} 0 & T \\ S & 0 \end{pmatrix}$. -/
noncomputable def offDiagBlockOp (T S : H →L[ℂ] H) :
    DirectSumHilbert H →L[ℂ] DirectSumHilbert H :=
  blockOp 0 T S 0

@[simp]
theorem offDiagBlockOp_def (T S : H →L[ℂ] H) :
    offDiagBlockOp T S = blockOp 0 T S 0 := rfl

/-- The diagonal operator matrix $\mathbb{A} = \begin{pmatrix} A & 0 \\ 0 & A \end{pmatrix}$ on
$\mathcal{H} \oplus \mathcal{H}$. -/
noncomputable def diagA (A : H →L[ℂ] H) :
    DirectSumHilbert H →L[ℂ] DirectSumHilbert H :=
  diagBlockOp A A

@[simp]
theorem fst_blockOp (T S X Y : H →L[ℂ] H) (w : DirectSumHilbert H) :
    (blockOp T S X Y w).fst = T w.fst + S w.snd := rfl

@[simp]
theorem snd_blockOp (T S X Y : H →L[ℂ] H) (w : DirectSumHilbert H) :
    (blockOp T S X Y w).snd = X w.fst + Y w.snd := rfl

@[simp]
private theorem ofLp_fst_blockOp (T S X Y : H →L[ℂ] H) (w : DirectSumHilbert H) :
    (blockOp T S X Y w).ofLp.1 = T w.ofLp.1 + S w.ofLp.2 := rfl

@[simp]
private theorem ofLp_snd_blockOp (T S X Y : H →L[ℂ] H) (w : DirectSumHilbert H) :
    (blockOp T S X Y w).ofLp.2 = X w.ofLp.1 + Y w.ofLp.2 := rfl

@[simp]
theorem blockOp_toLp (T S X Y : H →L[ℂ] H) (x₁ x₂ : H) :
    blockOp T S X Y (WithLp.toLp 2 (x₁, x₂)) =
      WithLp.toLp 2 (T x₁ + S x₂, X x₁ + Y x₂) := rfl

@[simp]
theorem blockOp_zero : blockOp (0 : H →L[ℂ] H) 0 0 0 = 0 := by
  ext w : 1
  exact WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)

@[simp]
theorem blockOp_one : blockOp (1 : H →L[ℂ] H) 0 0 1 = 1 := by
  ext w : 1
  exact WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)

theorem blockOp_add (T₁ S₁ X₁ Y₁ T₂ S₂ X₂ Y₂ : H →L[ℂ] H) :
    blockOp T₁ S₁ X₁ Y₁ + blockOp T₂ S₂ X₂ Y₂ =
      blockOp (T₁ + T₂) (S₁ + S₂) (X₁ + X₂) (Y₁ + Y₂) := by
  ext w : 1
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · simp only [WithLp.ofLp_add, Prod.fst_add, ofLp_fst_blockOp, add_apply]
    abel
  · simp only [WithLp.ofLp_add, Prod.snd_add, ofLp_snd_blockOp, add_apply]
    abel

theorem blockOp_sub (T₁ S₁ X₁ Y₁ T₂ S₂ X₂ Y₂ : H →L[ℂ] H) :
    blockOp T₁ S₁ X₁ Y₁ - blockOp T₂ S₂ X₂ Y₂ =
      blockOp (T₁ - T₂) (S₁ - S₂) (X₁ - X₂) (Y₁ - Y₂) := by
  ext w : 1
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · simp only [WithLp.ofLp_sub, Prod.fst_sub, ofLp_fst_blockOp, sub_apply]
    abel
  · simp only [WithLp.ofLp_sub, Prod.snd_sub, ofLp_snd_blockOp, sub_apply]
    abel

theorem blockOp_smul (c : ℂ) (T S X Y : H →L[ℂ] H) :
    c • blockOp T S X Y = blockOp (c • T) (c • S) (c • X) (c • Y) := by
  ext w : 1
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · simp [smul_add]
  · simp [smul_add]

theorem blockOp_comp (T₁ S₁ X₁ Y₁ T₂ S₂ X₂ Y₂ : H →L[ℂ] H) :
    blockOp T₁ S₁ X₁ Y₁ ∘L blockOp T₂ S₂ X₂ Y₂ =
      blockOp (T₁ ∘L T₂ + S₁ ∘L X₂) (T₁ ∘L S₂ + S₁ ∘L Y₂)
        (X₁ ∘L T₂ + Y₁ ∘L X₂) (X₁ ∘L S₂ + Y₁ ∘L Y₂) := by
  ext w : 1
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · simp only [comp_apply, ofLp_fst_blockOp, ofLp_snd_blockOp, add_apply, map_add]
    abel
  · simp only [comp_apply, ofLp_fst_blockOp, ofLp_snd_blockOp, add_apply, map_add]
    abel

theorem blockOp_pow_diag (T S : H →L[ℂ] H) (n : ℕ) :
    diagBlockOp T S ^ n = diagBlockOp (T ^ n) (S ^ n) := by
  induction n with
  | zero => simp [diagBlockOp]
  | succ n ih =>
    rw [pow_succ, mul_def, ih, diagBlockOp, diagBlockOp, blockOp_comp]
    simp only [← mul_def, zero_mul, mul_zero, add_zero, zero_add, ← pow_succ]
    rfl

theorem inner_directSum (u v : DirectSumHilbert H) :
    ⟪u, v⟫_ℂ = ⟪u.fst, v.fst⟫_ℂ + ⟪u.snd, v.snd⟫_ℂ := by
  rw [WithLp.prod_inner_apply]
  rfl

end BlockDefinitions

section CompleteBlockProperties

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem isSemiBounded_zero (A : H →L[ℂ] H) : A.IsSemiBounded 0 :=
  ⟨0, le_rfl, fun x ↦ by simp⟩

omit [CompleteSpace H] in
private theorem isSemiBounded_one (A : H →L[ℂ] H) : A.IsSemiBounded 1 :=
  ⟨1, zero_le_one, fun x ↦ by simp⟩

theorem blockOp_adjoint (T S X Y : H →L[ℂ] H) :
    (blockOp T S X Y)† = blockOp (T†) (X†) (S†) (Y†) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun u v ↦ ?_).symm
  simp only [inner_directSum, fst_blockOp, snd_blockOp, inner_add_left, inner_add_right,
    adjoint_inner_left]
  ring

omit [CompleteSpace H] in
theorem nonneg_diagA {A : H →L[ℂ] H} (hA : 0 ≤ A) : 0 ≤ diagA A := by
  rw [nonneg_iff_isPositive, isPositive_iff]
  have hpos := nonneg_iff_isPositive.mp hA
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
  · simp only [coe_coe, inner_directSum, diagA, diagBlockOp, fst_blockOp, snd_blockOp, zero_apply,
      add_zero, zero_add]
    rw [hpos.1.apply_clm u.fst v.fst, hpos.1.apply_clm u.snd v.snd]
  · rw [RCLike.nonneg_iff (K := ℂ)]
    simp only [inner_directSum, diagA, diagBlockOp, fst_blockOp, snd_blockOp, zero_apply,
      add_zero, zero_add, map_add]
    have hre1 : 0 ≤ RCLike.re ⟪A u.fst, u.fst⟫_ℂ := by
      simpa using hA.re_inner_nonneg_left u.fst
    have hre2 : 0 ≤ RCLike.re ⟪A u.snd, u.snd⟫_ℂ := by
      simpa using hA.re_inner_nonneg_left u.snd
    have him1 : RCLike.im ⟪A u.fst, u.fst⟫_ℂ = 0 :=
      Complex.conj_eq_iff_im.mp (by rw [inner_conj_symm]; exact (hpos.1 u.fst u.fst).symm)
    have him2 : RCLike.im ⟪A u.snd, u.snd⟫_ℂ = 0 :=
      Complex.conj_eq_iff_im.mp (by rw [inner_conj_symm]; exact (hpos.1 u.snd u.snd).symm)
    exact ⟨add_nonneg hre1 hre2, by rw [him1, him2, add_zero]⟩

omit [CompleteSpace H] in
theorem inner_diagA (A : H →L[ℂ] H) (u v : DirectSumHilbert H) :
    ⟪u, diagA A v⟫_ℂ = ⟪u.fst, A v.fst⟫_ℂ + ⟪u.snd, A v.snd⟫_ℂ := by
  simp [diagA, diagBlockOp]

omit [CompleteSpace H] in
theorem sq_deformedNorm_diagA {A : H →L[ℂ] H} (hA : 0 ≤ A) (w : DirectSumHilbert H) :
    (diagA A).deformedNorm w ^ 2 = A.deformedNorm w.fst ^ 2 + A.deformedNorm w.snd ^ 2 := by
  rw [sq_deformedNorm (nonneg_diagA hA), sq_deformedNorm hA, sq_deformedNorm hA, inner_diagA]
  simp

omit [CompleteSpace H] in
theorem isSemiBounded_blockOp {A : H →L[ℂ] H} (hA : 0 ≤ A) {T S X Y : H →L[ℂ] H}
    (hT : A.IsSemiBounded T) (hS : A.IsSemiBounded S)
    (hX : A.IsSemiBounded X) (hY : A.IsSemiBounded Y) :
    (diagA A).IsSemiBounded (blockOp T S X Y) := by
  set c := max (max (A.deformedOpSeminorm T) (A.deformedOpSeminorm S))
    (max (A.deformedOpSeminorm X) (A.deformedOpSeminorm Y))
  have hc : 0 ≤ c := le_trans (deformedOpSeminorm_nonneg A T)
    ((le_max_left _ _).trans (le_max_left _ _))
  have hcT : A.deformedOpSeminorm T ≤ c := (le_max_left _ _).trans (le_max_left _ _)
  have hcS : A.deformedOpSeminorm S ≤ c := (le_max_right _ _).trans (le_max_left _ _)
  have hcX : A.deformedOpSeminorm X ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have hcY : A.deformedOpSeminorm Y ≤ c := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨2 * c, by positivity, fun w ↦ ?_⟩
  rw [← sq_le_sq₀ (deformedNorm_nonneg _ _) (mul_nonneg (by positivity) (deformedNorm_nonneg _ _)),
    sq_deformedNorm_diagA hA]
  have hw1 : 0 ≤ A.deformedNorm w.fst := deformedNorm_nonneg A w.fst
  have hw2 : 0 ≤ A.deformedNorm w.snd := deformedNorm_nonneg A w.snd
  have h1 : A.deformedNorm (T w.fst + S w.snd) ≤
      c * (A.deformedNorm w.fst + A.deformedNorm w.snd) := by
    calc A.deformedNorm (T w.fst + S w.snd)
        ≤ A.deformedNorm (T w.fst) + A.deformedNorm (S w.snd) := deformedNorm_add_le hA _ _
      _ ≤ A.deformedOpSeminorm T * A.deformedNorm w.fst +
            A.deformedOpSeminorm S * A.deformedNorm w.snd :=
          add_le_add (deformedNorm_apply_le hT _) (deformedNorm_apply_le hS _)
      _ ≤ c * A.deformedNorm w.fst + c * A.deformedNorm w.snd :=
          add_le_add (mul_le_mul_of_nonneg_right hcT hw1) (mul_le_mul_of_nonneg_right hcS hw2)
      _ = c * (A.deformedNorm w.fst + A.deformedNorm w.snd) := by ring
  have h2 : A.deformedNorm (X w.fst + Y w.snd) ≤
      c * (A.deformedNorm w.fst + A.deformedNorm w.snd) := by
    calc A.deformedNorm (X w.fst + Y w.snd)
        ≤ A.deformedNorm (X w.fst) + A.deformedNorm (Y w.snd) := deformedNorm_add_le hA _ _
      _ ≤ A.deformedOpSeminorm X * A.deformedNorm w.fst +
            A.deformedOpSeminorm Y * A.deformedNorm w.snd :=
          add_le_add (deformedNorm_apply_le hX _) (deformedNorm_apply_le hY _)
      _ ≤ c * A.deformedNorm w.fst + c * A.deformedNorm w.snd :=
          add_le_add (mul_le_mul_of_nonneg_right hcX hw1) (mul_le_mul_of_nonneg_right hcY hw2)
      _ = c * (A.deformedNorm w.fst + A.deformedNorm w.snd) := by ring
  have hsq1 : A.deformedNorm (T w.fst + S w.snd) ^ 2 ≤
      2 * c ^ 2 * (A.deformedNorm w.fst ^ 2 + A.deformedNorm w.snd ^ 2) := by
    calc A.deformedNorm (T w.fst + S w.snd) ^ 2
        ≤ (c * (A.deformedNorm w.fst + A.deformedNorm w.snd)) ^ 2 :=
          pow_le_pow_left₀ (deformedNorm_nonneg _ _) h1 2
      _ = c ^ 2 * (A.deformedNorm w.fst + A.deformedNorm w.snd) ^ 2 := mul_pow _ _ _
      _ ≤ c ^ 2 * (2 * (A.deformedNorm w.fst ^ 2 + A.deformedNorm w.snd ^ 2)) := by
          gcongr; nlinarith [sq_nonneg (A.deformedNorm w.fst - A.deformedNorm w.snd)]
      _ = 2 * c ^ 2 * (A.deformedNorm w.fst ^ 2 + A.deformedNorm w.snd ^ 2) := by ring
  have hsq2 : A.deformedNorm (X w.fst + Y w.snd) ^ 2 ≤
      2 * c ^ 2 * (A.deformedNorm w.fst ^ 2 + A.deformedNorm w.snd ^ 2) := by
    calc A.deformedNorm (X w.fst + Y w.snd) ^ 2
        ≤ (c * (A.deformedNorm w.fst + A.deformedNorm w.snd)) ^ 2 :=
          pow_le_pow_left₀ (deformedNorm_nonneg _ _) h2 2
      _ = c ^ 2 * (A.deformedNorm w.fst + A.deformedNorm w.snd) ^ 2 := mul_pow _ _ _
      _ ≤ c ^ 2 * (2 * (A.deformedNorm w.fst ^ 2 + A.deformedNorm w.snd ^ 2)) := by
          gcongr; nlinarith [sq_nonneg (A.deformedNorm w.fst - A.deformedNorm w.snd)]
      _ = 2 * c ^ 2 * (A.deformedNorm w.fst ^ 2 + A.deformedNorm w.snd ^ 2) := by ring
  simp only [fst_blockOp, snd_blockOp]
  rw [mul_pow, sq_deformedNorm_diagA hA]
  linarith

theorem hasSemiAdjoint_blockOp {A : H →L[ℂ] H} (hA : 0 ≤ A) {T S X Y : H →L[ℂ] H}
    (hT : A.HasSemiAdjoint T) (hS : A.HasSemiAdjoint S)
    (hX : A.HasSemiAdjoint X) (hY : A.HasSemiAdjoint Y) :
    (diagA A).HasSemiAdjoint (blockOp T S X Y) := by
  rw [hasSemiAdjoint_iff_exists_isDeformedAdjoint (nonneg_diagA hA)]
  refine ⟨blockOp (A.semiAdjoint T) (A.semiAdjoint X) (A.semiAdjoint S) (A.semiAdjoint Y), ?_⟩
  rw [isDeformedAdjoint_iff (nonneg_diagA hA), diagA, diagBlockOp, blockOp_comp, blockOp_adjoint,
    blockOp_comp]
  simp [comp_semiAdjoint hT, comp_semiAdjoint hS, comp_semiAdjoint hX, comp_semiAdjoint hY]

theorem isSemiSelfAdjoint_blockOp {A : H →L[ℂ] H} (hA : 0 ≤ A) {T S X Y : H →L[ℂ] H}
    (hT : A.IsSemiSelfAdjoint T) (hY : A.IsSemiSelfAdjoint Y)
    (hSX : A ∘L S = X† ∘L A) (hXS : A ∘L X = S† ∘L A) :
    (diagA A).IsSemiSelfAdjoint (blockOp T S X Y) := by
  rw [isSemiSelfAdjoint_def, isSelfAdjoint_iff']
  have hAsa := (nonneg_iff_isPositive.mp hA).isSelfAdjoint.adjoint_eq
  have hT' : T† ∘L A = A ∘L T := by
    have h := hT.adjoint_eq; rw [adjoint_comp, hAsa] at h; exact h
  have hY' : Y† ∘L A = A ∘L Y := by
    have h := hY.adjoint_eq; rw [adjoint_comp, hAsa] at h; exact h
  rw [diagA, diagBlockOp, adjoint_comp, blockOp_adjoint, blockOp_adjoint,
    blockOp_comp, blockOp_comp]
  simp [hAsa, hT', hY', hSX, hXS]

/-- **Lemma 2.4** (`\label{lem01}`): If $T, S \in \mathcal{B}(H)$ are $A$-positive operators,
then $\omega_{\mathbb{A}}\begin{pmatrix} 0 & T \\ S & 0 \end{pmatrix} = \frac{1}{2} \|T + S\|_A$. -/
theorem lemma_2_4 {A T S : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.IsSemiPositive T) (hS : A.IsSemiPositive S) :
    (diagA A).semiNumericalRadius (offDiagBlockOp T S) =
      (1 / 2 : ℝ) * A.deformedOpSeminorm (T + S) := by
  have hTS_pos : A.IsSemiPositive (T + S) := by
    rw [isSemiPositive_def, comp_add]
    exact add_nonneg hT hS
  have hTS_bdd : A.IsSemiBounded (T + S) :=
    (isSemiPositive_hasSemiAdjoint hA hTS_pos).isSemiBounded hA
  have h_off_bdd : (diagA A).IsSemiBounded (offDiagBlockOp T S) :=
    isSemiBounded_blockOp hA (isSemiBounded_zero A)
      ((isSemiPositive_hasSemiAdjoint hA hT).isSemiBounded hA)
      ((isSemiPositive_hasSemiAdjoint hA hS).isSemiBounded hA) (isSemiBounded_zero A)
  rw [← hTS_pos.isSemiSelfAdjoint.semiNumericalRadius_eq_deformedOpSeminorm hA hTS_bdd]
  apply le_antisymm
  · rw [semiNumericalRadius_le_iff (nonneg_diagA hA) h_off_bdd
      (mul_nonneg (by norm_num) (semiNumericalRadius_nonneg A _))]
    intro w hw
    have hw_sq : A.deformedNorm w.fst ^ 2 + A.deformedNorm w.snd ^ 2 = 1 := by
      rw [← sq_deformedNorm_diagA hA w, hw, one_pow]
    have hinner : ⟪w, diagA A (offDiagBlockOp T S w)⟫_ℂ =
        ⟪w.fst, (A ∘L T) w.snd⟫_ℂ + ⟪w.snd, (A ∘L S) w.fst⟫_ℂ := by
      rw [inner_diagA]
      simp [offDiagBlockOp]
    have hT_cs : ‖⟪w.fst, (A ∘L T) w.snd⟫_ℂ‖ ≤
        (1 / 2 : ℝ) * ((⟪w.fst, A (T w.fst)⟫_ℂ).re + (⟪w.snd, A (T w.snd)⟫_ℂ).re) := by
      have hcs := norm_deformedInner_le hT w.fst w.snd
      have hamgm : (A ∘L T).deformedNorm w.fst * (A ∘L T).deformedNorm w.snd ≤
          (1 / 2 : ℝ) * ((A ∘L T).deformedNorm w.fst ^ 2 + (A ∘L T).deformedNorm w.snd ^ 2) := by
        nlinarith [sq_nonneg ((A ∘L T).deformedNorm w.fst - (A ∘L T).deformedNorm w.snd)]
      have hsq1 : (A ∘L T).deformedNorm w.fst ^ 2 = (⟪w.fst, A (T w.fst)⟫_ℂ).re := by
        simpa [comp_apply] using sq_deformedNorm hT w.fst
      have hsq2 : (A ∘L T).deformedNorm w.snd ^ 2 = (⟪w.snd, A (T w.snd)⟫_ℂ).re := by
        simpa [comp_apply] using sq_deformedNorm hT w.snd
      rw [hsq1, hsq2] at hamgm
      exact hcs.trans hamgm
    have hS_cs : ‖⟪w.snd, (A ∘L S) w.fst⟫_ℂ‖ ≤
        (1 / 2 : ℝ) * ((⟪w.fst, A (S w.fst)⟫_ℂ).re + (⟪w.snd, A (S w.snd)⟫_ℂ).re) := by
      have hcs := norm_deformedInner_le hS w.snd w.fst
      have hamgm : (A ∘L S).deformedNorm w.snd * (A ∘L S).deformedNorm w.fst ≤
          (1 / 2 : ℝ) * ((A ∘L S).deformedNorm w.fst ^ 2 + (A ∘L S).deformedNorm w.snd ^ 2) := by
        nlinarith [sq_nonneg ((A ∘L S).deformedNorm w.fst - (A ∘L S).deformedNorm w.snd)]
      have hsq1 : (A ∘L S).deformedNorm w.fst ^ 2 = (⟪w.fst, A (S w.fst)⟫_ℂ).re := by
        simpa [comp_apply] using sq_deformedNorm hS w.fst
      have hsq2 : (A ∘L S).deformedNorm w.snd ^ 2 = (⟪w.snd, A (S w.snd)⟫_ℂ).re := by
        simpa [comp_apply] using sq_deformedNorm hS w.snd
      rw [hsq1, hsq2] at hamgm
      exact hcs.trans hamgm
    have hre1 : (⟪w.fst, A ((T + S) w.fst)⟫_ℂ).re ≤
        A.semiNumericalRadius (T + S) * A.deformedNorm w.fst ^ 2 := by
      calc (⟪w.fst, A ((T + S) w.fst)⟫_ℂ).re
          ≤ ‖⟪w.fst, A ((T + S) w.fst)⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ A.semiNumericalRadius (T + S) * A.deformedNorm w.fst ^ 2 :=
            norm_deformedInner_self_le_semiNumericalRadius_mul_sq hA hTS_bdd w.fst
    have hre2 : (⟪w.snd, A ((T + S) w.snd)⟫_ℂ).re ≤
        A.semiNumericalRadius (T + S) * A.deformedNorm w.snd ^ 2 := by
      calc (⟪w.snd, A ((T + S) w.snd)⟫_ℂ).re
          ≤ ‖⟪w.snd, A ((T + S) w.snd)⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ A.semiNumericalRadius (T + S) * A.deformedNorm w.snd ^ 2 :=
            norm_deformedInner_self_le_semiNumericalRadius_mul_sq hA hTS_bdd w.snd
    rw [hinner]
    calc ‖⟪w.fst, (A ∘L T) w.snd⟫_ℂ + ⟪w.snd, (A ∘L S) w.fst⟫_ℂ‖
        ≤ ‖⟪w.fst, (A ∘L T) w.snd⟫_ℂ‖ + ‖⟪w.snd, (A ∘L S) w.fst⟫_ℂ‖ := norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * ((⟪w.fst, A (T w.fst)⟫_ℂ).re + (⟪w.snd, A (T w.snd)⟫_ℂ).re) +
            (1 / 2 : ℝ) * ((⟪w.fst, A (S w.fst)⟫_ℂ).re + (⟪w.snd, A (S w.snd)⟫_ℂ).re) :=
          add_le_add hT_cs hS_cs
      _ = (1 / 2 : ℝ) * ((⟪w.fst, A ((T + S) w.fst)⟫_ℂ).re +
            (⟪w.snd, A ((T + S) w.snd)⟫_ℂ).re) := by
          simp [add_apply, map_add, inner_add_right]
          ring
      _ ≤ (1 / 2 : ℝ) * (A.semiNumericalRadius (T + S) * A.deformedNorm w.fst ^ 2 +
            A.semiNumericalRadius (T + S) * A.deformedNorm w.snd ^ 2) := by
          gcongr
      _ = (1 / 2 : ℝ) * A.semiNumericalRadius (T + S) := by
          rw [← mul_add, hw_sq, mul_one]
  · rw [← le_div_iff₀' (by norm_num : (0 : ℝ) < 1 / 2),
      semiNumericalRadius_le_iff hA hTS_bdd
        (div_nonneg (semiNumericalRadius_nonneg (diagA A) _) (by norm_num))]
    intro x hx
    rw [le_div_iff₀' (by norm_num : (0 : ℝ) < 1 / 2)]
    let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
    let w : DirectSumHilbert H := WithLp.toLp 2 (c • x, c • x)
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have hc_sq : ‖c‖ ^ 2 = 1 / 2 := by
      simp only [c, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hsq2.le), inv_pow,
        Real.sq_sqrt zero_le_two, one_div]
    have hw : (diagA A).deformedNorm w = 1 := by
      rw [← sq_eq_sq₀ (deformedNorm_nonneg _ _) zero_le_one, sq_deformedNorm_diagA hA]
      have hf : w.fst = c • x := rfl
      have hs' : w.snd = c • x := rfl
      rw [hf, hs', deformedNorm_smul, hx, mul_one, hc_sq]
      norm_num
    have hinner : ⟪w, diagA A (offDiagBlockOp T S w)⟫_ℂ =
        ((1 / 2 : ℝ) : ℂ) * ⟪x, A ((T + S) x)⟫_ℂ := by
      rw [inner_diagA]
      have hf1 : w.fst = c • x := rfl
      have hs1 : w.snd = c • x := rfl
      have hf2 : (offDiagBlockOp T S w).fst = T (c • x) := by simp [offDiagBlockOp, w]
      have hs2 : (offDiagBlockOp T S w).snd = S (c • x) := by simp [offDiagBlockOp, w]
      rw [hf1, hs1, hf2, hs2]
      simp only [map_smul, inner_smul_left, inner_smul_right, add_apply, map_add, inner_add_right]
      have hcc : starRingEnd ℂ c * c = ((1 / 2 : ℝ) : ℂ) := by
        dsimp [c]
        rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt zero_le_two,
          one_div]
      calc c * (starRingEnd ℂ c * ⟪x, A (T x)⟫_ℂ) + c * (starRingEnd ℂ c * ⟪x, A (S x)⟫_ℂ)
          = (starRingEnd ℂ c * c) * (⟪x, A (T x)⟫_ℂ + ⟪x, A (S x)⟫_ℂ) := by ring
        _ = ((1 / 2 : ℝ) : ℂ) * (⟪x, A (T x)⟫_ℂ + ⟪x, A (S x)⟫_ℂ) := by rw [hcc]
    have hle := norm_deformedInner_self_le_semiNumericalRadius (nonneg_diagA hA) h_off_bdd hw
    rw [hinner, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)] at hle
    exact hle

omit [CompleteSpace H] in
/-- **Lemma 2.5 (a)** (`\label{lem02}`):
$\omega_{\mathbb{A}}\begin{pmatrix} T & 0 \\ 0 & S \end{pmatrix} = \max\{\omega_A(T), \omega_A(S)\}$
for $T, S \in \mathcal{B}_{A^{1/2}}(H)$. -/
theorem lemma_2_5_a {A T S : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.IsSemiBounded T) (hS : A.IsSemiBounded S) :
    (diagA A).semiNumericalRadius (diagBlockOp T S) =
      max (A.semiNumericalRadius T) (A.semiNumericalRadius S) := by
  have hdiag_bdd : (diagA A).IsSemiBounded (diagBlockOp T S) :=
    isSemiBounded_blockOp hA hT (isSemiBounded_zero A) (isSemiBounded_zero A) hS
  apply le_antisymm
  · rw [semiNumericalRadius_le_iff (nonneg_diagA hA) hdiag_bdd
      (le_max_of_le_left (semiNumericalRadius_nonneg A T))]
    intro w hw
    have hw_sq : A.deformedNorm w.fst ^ 2 + A.deformedNorm w.snd ^ 2 = 1 := by
      rw [← sq_deformedNorm_diagA hA w, hw, one_pow]
    have hinner : ⟪w, diagA A (diagBlockOp T S w)⟫_ℂ =
        ⟪w.fst, A (T w.fst)⟫_ℂ + ⟪w.snd, A (S w.snd)⟫_ℂ := by
      rw [inner_diagA]
      simp [diagBlockOp]
    rw [hinner]
    calc ‖⟪w.fst, A (T w.fst)⟫_ℂ + ⟪w.snd, A (S w.snd)⟫_ℂ‖
        ≤ ‖⟪w.fst, A (T w.fst)⟫_ℂ‖ + ‖⟪w.snd, A (S w.snd)⟫_ℂ‖ := norm_add_le _ _
      _ ≤ A.semiNumericalRadius T * A.deformedNorm w.fst ^ 2 +
            A.semiNumericalRadius S * A.deformedNorm w.snd ^ 2 :=
          add_le_add (norm_deformedInner_self_le_semiNumericalRadius_mul_sq hA hT w.fst)
            (norm_deformedInner_self_le_semiNumericalRadius_mul_sq hA hS w.snd)
      _ ≤ max (A.semiNumericalRadius T) (A.semiNumericalRadius S) * A.deformedNorm w.fst ^ 2 +
            max (A.semiNumericalRadius T) (A.semiNumericalRadius S) * A.deformedNorm w.snd ^ 2 := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = max (A.semiNumericalRadius T) (A.semiNumericalRadius S) := by
          rw [← mul_add, hw_sq, mul_one]
  · refine max_le ?_ ?_
    · rw [semiNumericalRadius_le_iff hA hT (semiNumericalRadius_nonneg _ _)]
      intro x hx
      let w : DirectSumHilbert H := WithLp.toLp 2 (x, 0)
      have hw : (diagA A).deformedNorm w = 1 := by
        rw [← sq_eq_sq₀ (deformedNorm_nonneg _ _) zero_le_one, sq_deformedNorm_diagA hA]
        simp [w, hx]
      have hle := norm_deformedInner_self_le_semiNumericalRadius (nonneg_diagA hA) hdiag_bdd hw
      simpa [w, inner_diagA, diagA, diagBlockOp] using hle
    · rw [semiNumericalRadius_le_iff hA hS (semiNumericalRadius_nonneg _ _)]
      intro y hy
      let w : DirectSumHilbert H := WithLp.toLp 2 (0, y)
      have hw : (diagA A).deformedNorm w = 1 := by
        rw [← sq_eq_sq₀ (deformedNorm_nonneg _ _) zero_le_one, sq_deformedNorm_diagA hA]
        simp [w, hy]
      have hle := norm_deformedInner_self_le_semiNumericalRadius (nonneg_diagA hA) hdiag_bdd hw
      simpa [w, inner_diagA, diagA, diagBlockOp] using hle

/-- Specialization `\eqref{zm1}` of Lemma 2.5 (a) to $\mathrm{diag}(T, T)$ and
$\mathrm{diag}(T, T^{\sharp_A})$. -/
theorem lemma_2_5_a_semiAdjoint {A T : H →L[ℂ] H} (hA : 0 ≤ A) (hT : A.HasSemiAdjoint T) :
    (diagA A).semiNumericalRadius (diagBlockOp T T) = A.semiNumericalRadius T ∧
      (diagA A).semiNumericalRadius (diagBlockOp T (A.semiAdjoint T)) =
        A.semiNumericalRadius T := by
  have hTb := hT.isSemiBounded hA
  have hTadjb := (hasSemiAdjoint_semiAdjoint hA hT).isSemiBounded hA
  refine ⟨?_, ?_⟩
  · rw [lemma_2_5_a hA hTb hTb, max_self]
  · rw [lemma_2_5_a hA hTb hTadjb, semiNumericalRadius_semiAdjoint hA hT, max_self]

omit [CompleteSpace H] in
/-- **Lemma 2.5 (b)** (off-diagonal part, `\label{lem02}`):
$\left\|\begin{pmatrix} 0 & T \\ S & 0 \end{pmatrix}\right\|_{\mathbb{A}} =
  \max\{\|T\|_A, \|S\|_A\}$. -/
theorem lemma_2_5_b_offDiag {A T S : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.IsSemiBounded T) (hS : A.IsSemiBounded S) :
    (diagA A).deformedOpSeminorm (offDiagBlockOp T S) =
      max (A.deformedOpSeminorm T) (A.deformedOpSeminorm S) := by
  have h_off_bdd : (diagA A).IsSemiBounded (offDiagBlockOp T S) :=
    isSemiBounded_blockOp hA (isSemiBounded_zero A) hT hS (isSemiBounded_zero A)
  set m := max (A.deformedOpSeminorm T) (A.deformedOpSeminorm S)
  have hm : 0 ≤ m := le_max_of_le_left (deformedOpSeminorm_nonneg A T)
  apply le_antisymm
  · refine deformedOpSeminorm_le hm fun w ↦ ?_
    rw [← sq_le_sq₀ (deformedNorm_nonneg _ _) (mul_nonneg hm (deformedNorm_nonneg _ _)),
      sq_deformedNorm_diagA hA, mul_pow, sq_deformedNorm_diagA hA]
    simp only [offDiagBlockOp, fst_blockOp, snd_blockOp, zero_apply, zero_add, add_zero]
    have h1 : A.deformedNorm (T w.snd) ^ 2 ≤ m ^ 2 * A.deformedNorm w.snd ^ 2 := by
      calc A.deformedNorm (T w.snd) ^ 2
          ≤ (A.deformedOpSeminorm T * A.deformedNorm w.snd) ^ 2 :=
            pow_le_pow_left₀ (deformedNorm_nonneg _ _) (deformedNorm_apply_le hT _) 2
        _ ≤ (m * A.deformedNorm w.snd) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (deformedOpSeminorm_nonneg _ _) (deformedNorm_nonneg _ _))
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (deformedNorm_nonneg _ _)) 2
        _ = m ^ 2 * A.deformedNorm w.snd ^ 2 := mul_pow _ _ _
    have h2 : A.deformedNorm (S w.fst) ^ 2 ≤ m ^ 2 * A.deformedNorm w.fst ^ 2 := by
      calc A.deformedNorm (S w.fst) ^ 2
          ≤ (A.deformedOpSeminorm S * A.deformedNorm w.fst) ^ 2 :=
            pow_le_pow_left₀ (deformedNorm_nonneg _ _) (deformedNorm_apply_le hS _) 2
        _ ≤ (m * A.deformedNorm w.fst) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (deformedOpSeminorm_nonneg _ _) (deformedNorm_nonneg _ _))
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (deformedNorm_nonneg _ _)) 2
        _ = m ^ 2 * A.deformedNorm w.fst ^ 2 := mul_pow _ _ _
    linarith
  · refine max_le ?_ ?_
    · refine deformedOpSeminorm_le (deformedOpSeminorm_nonneg _ _) fun x ↦ ?_
      let w : DirectSumHilbert H := WithLp.toLp 2 (0, x)
      have hw : (diagA A).deformedNorm w = A.deformedNorm x := by
        rw [← sq_eq_sq₀ (deformedNorm_nonneg _ _) (deformedNorm_nonneg _ _),
          sq_deformedNorm_diagA hA]
        simp [w]
      have hTw : (diagA A).deformedNorm (offDiagBlockOp T S w) = A.deformedNorm (T x) := by
        rw [← sq_eq_sq₀ (deformedNorm_nonneg _ _) (deformedNorm_nonneg _ _),
          sq_deformedNorm_diagA hA]
        simp [w, offDiagBlockOp]
      rw [← hw, ← hTw]
      exact deformedNorm_apply_le h_off_bdd w
    · refine deformedOpSeminorm_le (deformedOpSeminorm_nonneg _ _) fun x ↦ ?_
      let w : DirectSumHilbert H := WithLp.toLp 2 (x, 0)
      have hw : (diagA A).deformedNorm w = A.deformedNorm x := by
        rw [← sq_eq_sq₀ (deformedNorm_nonneg _ _) (deformedNorm_nonneg _ _),
          sq_deformedNorm_diagA hA]
        simp [w]
      have hSw : (diagA A).deformedNorm (offDiagBlockOp T S w) = A.deformedNorm (S x) := by
        rw [← sq_eq_sq₀ (deformedNorm_nonneg _ _) (deformedNorm_nonneg _ _),
          sq_deformedNorm_diagA hA]
        simp [w, offDiagBlockOp]
      rw [← hw, ← hSw]
      exact deformedNorm_apply_le h_off_bdd w

omit [CompleteSpace H] in
/-- **Lemma 2.5 (b)** (diagonal part, `\label{lem02}`):
$\left\|\begin{pmatrix} T & 0 \\ 0 & S \end{pmatrix}\right\|_{\mathbb{A}} =
  \max\{\|T\|_A, \|S\|_A\}$. -/
theorem lemma_2_5_b_diag {A T S : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.IsSemiBounded T) (hS : A.IsSemiBounded S) :
    (diagA A).deformedOpSeminorm (diagBlockOp T S) =
      max (A.deformedOpSeminorm T) (A.deformedOpSeminorm S) := by
  have h_diag_bdd : (diagA A).IsSemiBounded (diagBlockOp T S) :=
    isSemiBounded_blockOp hA hT (isSemiBounded_zero A) (isSemiBounded_zero A) hS
  set m := max (A.deformedOpSeminorm T) (A.deformedOpSeminorm S)
  have hm : 0 ≤ m := le_max_of_le_left (deformedOpSeminorm_nonneg A T)
  apply le_antisymm
  · refine deformedOpSeminorm_le hm fun w ↦ ?_
    rw [← sq_le_sq₀ (deformedNorm_nonneg _ _) (mul_nonneg hm (deformedNorm_nonneg _ _)),
      sq_deformedNorm_diagA hA, mul_pow, sq_deformedNorm_diagA hA]
    simp only [diagBlockOp, fst_blockOp, snd_blockOp, zero_apply, zero_add, add_zero]
    have h1 : A.deformedNorm (T w.fst) ^ 2 ≤ m ^ 2 * A.deformedNorm w.fst ^ 2 := by
      calc A.deformedNorm (T w.fst) ^ 2
          ≤ (A.deformedOpSeminorm T * A.deformedNorm w.fst) ^ 2 :=
            pow_le_pow_left₀ (deformedNorm_nonneg _ _) (deformedNorm_apply_le hT _) 2
        _ ≤ (m * A.deformedNorm w.fst) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (deformedOpSeminorm_nonneg _ _) (deformedNorm_nonneg _ _))
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (deformedNorm_nonneg _ _)) 2
        _ = m ^ 2 * A.deformedNorm w.fst ^ 2 := mul_pow _ _ _
    have h2 : A.deformedNorm (S w.snd) ^ 2 ≤ m ^ 2 * A.deformedNorm w.snd ^ 2 := by
      calc A.deformedNorm (S w.snd) ^ 2
          ≤ (A.deformedOpSeminorm S * A.deformedNorm w.snd) ^ 2 :=
            pow_le_pow_left₀ (deformedNorm_nonneg _ _) (deformedNorm_apply_le hS _) 2
        _ ≤ (m * A.deformedNorm w.snd) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (deformedOpSeminorm_nonneg _ _) (deformedNorm_nonneg _ _))
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (deformedNorm_nonneg _ _)) 2
        _ = m ^ 2 * A.deformedNorm w.snd ^ 2 := mul_pow _ _ _
    linarith
  · refine max_le ?_ ?_
    · refine deformedOpSeminorm_le (deformedOpSeminorm_nonneg _ _) fun x ↦ ?_
      let w : DirectSumHilbert H := WithLp.toLp 2 (x, 0)
      have hw : (diagA A).deformedNorm w = A.deformedNorm x := by
        rw [← sq_eq_sq₀ (deformedNorm_nonneg _ _) (deformedNorm_nonneg _ _),
          sq_deformedNorm_diagA hA]
        simp [w]
      have hTw : (diagA A).deformedNorm (diagBlockOp T S w) = A.deformedNorm (T x) := by
        rw [← sq_eq_sq₀ (deformedNorm_nonneg _ _) (deformedNorm_nonneg _ _),
          sq_deformedNorm_diagA hA]
        simp [w, diagBlockOp]
      rw [← hw, ← hTw]
      exact deformedNorm_apply_le h_diag_bdd w
    · refine deformedOpSeminorm_le (deformedOpSeminorm_nonneg _ _) fun x ↦ ?_
      let w : DirectSumHilbert H := WithLp.toLp 2 (0, x)
      have hw : (diagA A).deformedNorm w = A.deformedNorm x := by
        rw [← sq_eq_sq₀ (deformedNorm_nonneg _ _) (deformedNorm_nonneg _ _),
          sq_deformedNorm_diagA hA]
        simp [w]
      have hSw : (diagA A).deformedNorm (diagBlockOp T S w) = A.deformedNorm (S x) := by
        rw [← sq_eq_sq₀ (deformedNorm_nonneg _ _) (deformedNorm_nonneg _ _),
          sq_deformedNorm_diagA hA]
        simp [w, diagBlockOp]
      rw [← hw, ← hSw]
      exact deformedNorm_apply_le h_diag_bdd w

theorem aSpectralRadius_diagBlockOp_zero {A T : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.IsSemiBounded T) :
    aSpectralRadius (diagA A) (diagBlockOp T 0) = aSpectralRadius A T := by
  have hdiag_bdd : (diagA A).IsSemiBounded (diagBlockOp T 0) :=
    isSemiBounded_blockOp hA hT (isSemiBounded_zero A) (isSemiBounded_zero A) (isSemiBounded_zero A)
  rw [aSpectralRadius_eq_iInf (nonneg_diagA hA) hdiag_bdd, aSpectralRadius_eq_iInf hA hT]
  refine iInf_congr fun n ↦ ?_
  rw [blockOp_pow_diag, zero_pow n.ne_zero,
    lemma_2_5_b_diag hA (hT.pow (n : ℕ)) (isSemiBounded_zero A),
    deformedOpSeminorm_zero, max_eq_left (deformedOpSeminorm_nonneg A _)]

omit [CompleteSpace H] in
private theorem deformedOpSeminorm_blockOp_le_symm {A : H →L[ℂ] H} (hA : 0 ≤ A)
    {M₁₁ M₁₂ M₂₁ M₂₂ : H →L[ℂ] H}
    (h₁₁ : A.IsSemiBounded M₁₁) (h₁₂ : A.IsSemiBounded M₁₂)
    (h₂₁ : A.IsSemiBounded M₂₁) (h₂₂ : A.IsSemiBounded M₂₂)
    {b : ℝ} (hb : 0 ≤ b)
    (hb₁₂ : A.deformedOpSeminorm M₁₂ ≤ b) (hb₂₁ : A.deformedOpSeminorm M₂₁ ≤ b) :
    (diagA A).deformedOpSeminorm (blockOp M₁₁ M₁₂ M₂₁ M₂₂) ≤
      (1 / 2 : ℝ) * (A.deformedOpSeminorm M₁₁ + A.deformedOpSeminorm M₂₂ +
        Real.sqrt ((A.deformedOpSeminorm M₁₁ - A.deformedOpSeminorm M₂₂) ^ 2 + 4 * b ^ 2)) := by
  set a := A.deformedOpSeminorm M₁₁
  set c := A.deformedOpSeminorm M₂₂
  have ha : 0 ≤ a := deformedOpSeminorm_nonneg A M₁₁
  have hc : 0 ≤ c := deformedOpSeminorm_nonneg A M₂₂
  set disc := (a - c) ^ 2 + 4 * b ^ 2
  have hdisc : 0 ≤ disc := by positivity
  set s := Real.sqrt disc
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = disc := Real.sq_sqrt hdisc
  set r := (1 / 2 : ℝ) * (a + c + s)
  have hr : 0 ≤ r := by positivity
  have hra : 0 ≤ r - a := by
    have hdiff : |a - c| ≤ s := by
      rw [← sq_le_sq₀ (abs_nonneg _) hs, sq_abs, hs_sq]
      dsimp [disc]; nlinarith [sq_nonneg b]
    have := le_abs_self (a - c)
    dsimp [r]; linarith
  have hrc : 0 ≤ r - c := by
    have hdiff : |c - a| ≤ s := by
      rw [← sq_le_sq₀ (abs_nonneg _) hs, sq_abs, hs_sq]
      dsimp [disc]; nlinarith [sq_nonneg b]
    have := le_abs_self (c - a)
    dsimp [r]; linarith
  have hquad_id : (r - a) * (r - c) = b ^ 2 := by
    dsimp [r]
    calc ((1 / 2 : ℝ) * (a + c + s) - a) * ((1 / 2 : ℝ) * (a + c + s) - c)
        = (1 / 4 : ℝ) * (s ^ 2 - (a - c) ^ 2) := by ring
      _ = (1 / 4 : ℝ) * (disc - (a - c) ^ 2) := by rw [hs_sq]
      _ = b ^ 2 := by dsimp [disc]; ring
  refine deformedOpSeminorm_le hr fun w ↦ ?_
  rw [← sq_le_sq₀ (deformedNorm_nonneg _ _) (mul_nonneg hr (deformedNorm_nonneg _ _)),
    sq_deformedNorm_diagA hA, mul_pow, sq_deformedNorm_diagA hA]
  set u := A.deformedNorm w.fst
  set v := A.deformedNorm w.snd
  have hu : 0 ≤ u := deformedNorm_nonneg A w.fst
  have hv : 0 ≤ v := deformedNorm_nonneg A w.snd
  have hrow1 : A.deformedNorm (M₁₁ w.fst + M₁₂ w.snd) ≤ a * u + b * v := by
    calc A.deformedNorm (M₁₁ w.fst + M₁₂ w.snd)
        ≤ A.deformedNorm (M₁₁ w.fst) + A.deformedNorm (M₁₂ w.snd) := deformedNorm_add_le hA _ _
      _ ≤ a * u + b * v := add_le_add (deformedNorm_apply_le h₁₁ _)
            ((deformedNorm_apply_le h₁₂ _).trans (mul_le_mul_of_nonneg_right hb₁₂ hv))
  have hrow2 : A.deformedNorm (M₂₁ w.fst + M₂₂ w.snd) ≤ b * u + c * v := by
    calc A.deformedNorm (M₂₁ w.fst + M₂₂ w.snd)
        ≤ A.deformedNorm (M₂₁ w.fst) + A.deformedNorm (M₂₂ w.snd) := deformedNorm_add_le hA _ _
      _ ≤ b * u + c * v := add_le_add
            ((deformedNorm_apply_le h₂₁ _).trans (mul_le_mul_of_nonneg_right hb₂₁ hu))
            (deformedNorm_apply_le h₂₂ _)
  have hsq_sum : A.deformedNorm (M₁₁ w.fst + M₁₂ w.snd) ^ 2 +
      A.deformedNorm (M₂₁ w.fst + M₂₂ w.snd) ^ 2 ≤
      (a * u + b * v) ^ 2 + (b * u + c * v) ^ 2 :=
    add_le_add (pow_le_pow_left₀ (deformedNorm_nonneg _ _) hrow1 2)
      (pow_le_pow_left₀ (deformedNorm_nonneg _ _) hrow2 2)
  set α := Real.sqrt (r - a)
  set β := Real.sqrt (r - c)
  have hαβ : α * β = b := by
    rw [← Real.sqrt_mul hra, hquad_id, Real.sqrt_sq hb]
  have halg : (a * u + b * v) ^ 2 + (b * u + c * v) ^ 2 ≤ r ^ 2 * (u ^ 2 + v ^ 2) := by
    have hnonneg : 0 ≤ (a + c) * (α * u - β * v) ^ 2 := by positivity
    have hid : r ^ 2 * (u ^ 2 + v ^ 2) - ((a * u + b * v) ^ 2 + (b * u + c * v) ^ 2) =
        (a + c) * (α * u - β * v) ^ 2 := by
      have hα2 : α ^ 2 = r - a := Real.sq_sqrt hra
      have hβ2 : β ^ 2 = r - c := Real.sq_sqrt hrc
      calc r ^ 2 * (u ^ 2 + v ^ 2) - ((a * u + b * v) ^ 2 + (b * u + c * v) ^ 2)
          = (r ^ 2 - a ^ 2 - b ^ 2) * u ^ 2 - 2 * (a + c) * b * u * v +
              (r ^ 2 - c ^ 2 - b ^ 2) * v ^ 2 := by ring
        _ = (r ^ 2 - a ^ 2 - (r - a) * (r - c)) * u ^ 2 - 2 * (a + c) * (α * β) * u * v +
              (r ^ 2 - c ^ 2 - (r - a) * (r - c)) * v ^ 2 := by rw [hquad_id, hαβ]
        _ = (a + c) * ((r - a) * u ^ 2 - 2 * (α * β) * u * v + (r - c) * v ^ 2) := by ring
        _ = (a + c) * (α ^ 2 * u ^ 2 - 2 * (α * β) * u * v + β ^ 2 * v ^ 2) := by rw [hα2, hβ2]
        _ = (a + c) * (α * u - β * v) ^ 2 := by ring
    linarith
  simp only [fst_blockOp, snd_blockOp]
  exact hsq_sum.trans halg

/-- **Lemma 3.3** (`\label{main2jd}`): For $T_1, T_2, S_1, S_2 \in \mathcal{B}_{A^{1/2}}(H)$,
$$r_A(T_1 S_1 + T_2 S_2) \le \frac{1}{2}\Big(\|S_1 T_1\|_A + \|S_2 T_2\|_A +
  \sqrt{(\|S_1 T_1\|_A - \|S_2 T_2\|_A)^2 + 4 \|S_1 T_2\|_A \|S_2 T_1\|_A}\Big).$$ -/
theorem lemma_3_3 {A T₁ T₂ S₁ S₂ : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT₁ : A.IsSemiBounded T₁) (hT₂ : A.IsSemiBounded T₂)
    (hS₁ : A.IsSemiBounded S₁) (hS₂ : A.IsSemiBounded S₂) :
    aSpectralRadius A (T₁ ∘L S₁ + T₂ ∘L S₂) ≤
      (1 / 2 : ℝ) * (A.deformedOpSeminorm (S₁ ∘L T₁) + A.deformedOpSeminorm (S₂ ∘L T₂) +
        Real.sqrt ((A.deformedOpSeminorm (S₁ ∘L T₁) - A.deformedOpSeminorm (S₂ ∘L T₂)) ^ 2 +
          4 * A.deformedOpSeminorm (S₁ ∘L T₂) * A.deformedOpSeminorm (S₂ ∘L T₁))) := by
  have hsum_bdd : A.IsSemiBounded (T₁ ∘L S₁ + T₂ ∘L S₂) :=
    (hT₁.comp hS₁).add hA (hT₂.comp hS₂)
  let X : DirectSumHilbert H →L[ℂ] DirectSumHilbert H := blockOp T₁ T₂ 0 0
  let Y : DirectSumHilbert H →L[ℂ] DirectSumHilbert H := blockOp S₁ 0 S₂ 0
  let M : DirectSumHilbert H →L[ℂ] DirectSumHilbert H :=
    blockOp (S₁ ∘L T₁) (S₁ ∘L T₂) (S₂ ∘L T₁) (S₂ ∘L T₂)
  have hX_bdd : (diagA A).IsSemiBounded X :=
    isSemiBounded_blockOp hA hT₁ hT₂ (isSemiBounded_zero A) (isSemiBounded_zero A)
  have hY_bdd : (diagA A).IsSemiBounded Y :=
    isSemiBounded_blockOp hA hS₁ (isSemiBounded_zero A) hS₂ (isSemiBounded_zero A)
  have hXY : X ∘L Y = diagBlockOp (T₁ ∘L S₁ + T₂ ∘L S₂) 0 := by
    simp [X, Y, diagBlockOp, blockOp_comp]
  have hYX : Y ∘L X = M := by
    simp [X, Y, M, blockOp_comp]
  have hr_eq : aSpectralRadius A (T₁ ∘L S₁ + T₂ ∘L S₂) = aSpectralRadius (diagA A) M := by
    rw [← aSpectralRadius_diagBlockOp_zero hA hsum_bdd, ← hXY,
      aSpectralRadius_comp_comm (nonneg_diagA hA) hX_bdd hY_bdd, hYX]
  set a := A.deformedOpSeminorm (S₁ ∘L T₁)
  set c := A.deformedOpSeminorm (S₂ ∘L T₂)
  set p := A.deformedOpSeminorm (S₁ ∘L T₂)
  set q := A.deformedOpSeminorm (S₂ ∘L T₁)
  have hp : 0 ≤ p := deformedOpSeminorm_nonneg A _
  have hq : 0 ≤ q := deformedOpSeminorm_nonneg A _
  have h_eps (ε : ℝ) (hε : 0 < ε) :
      aSpectralRadius (diagA A) M ≤
        (1 / 2 : ℝ) * (a + c + Real.sqrt ((a - c) ^ 2 + 4 * ((p + ε) * (q + ε)))) := by
    have hp' : 0 < p + ε := by linarith
    have hq' : 0 < q + ε := by linarith
    set t := Real.sqrt (q + ε)
    set s := Real.sqrt (p + ε)
    have ht : 0 < t := Real.sqrt_pos.mpr hq'
    have hs : 0 < s := Real.sqrt_pos.mpr hp'
    let D : DirectSumHilbert H →L[ℂ] DirectSumHilbert H :=
      diagBlockOp ((t : ℂ) • 1) ((s : ℂ) • 1)
    let Dinv : DirectSumHilbert H →L[ℂ] DirectSumHilbert H :=
      diagBlockOp (((t⁻¹ : ℝ) : ℂ) • 1) (((s⁻¹ : ℝ) : ℂ) • 1)
    have hD_bdd : (diagA A).IsSemiBounded D :=
      isSemiBounded_blockOp hA ((isSemiBounded_one A).smul _) (isSemiBounded_zero A)
        (isSemiBounded_zero A) ((isSemiBounded_one A).smul _)
    have hDinv_bdd : (diagA A).IsSemiBounded Dinv :=
      isSemiBounded_blockOp hA ((isSemiBounded_one A).smul _) (isSemiBounded_zero A)
        (isSemiBounded_zero A) ((isSemiBounded_one A).smul _)
    have hM_bdd : (diagA A).IsSemiBounded M :=
      isSemiBounded_blockOp hA (hS₁.comp hT₁) (hS₁.comp hT₂) (hS₂.comp hT₁) (hS₂.comp hT₂)
    have hDinvD : Dinv ∘L D = 1 := by
      ext w : 1
      refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
      · simp only [comp_apply, D, Dinv, diagBlockOp, ofLp_fst_blockOp, zero_apply, add_zero,
          smul_apply, one_apply_eq_self]
        rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ ht.ne', Complex.ofReal_one, one_smul]
      · simp only [comp_apply, D, Dinv, diagBlockOp, ofLp_snd_blockOp, zero_apply, zero_add,
          smul_apply, one_apply_eq_self]
        rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hs.ne', Complex.ofReal_one, one_smul]
    have hconj : D ∘L M ∘L Dinv =
        blockOp (S₁ ∘L T₁) (((t / s : ℝ) : ℂ) • (S₁ ∘L T₂))
          (((s / t : ℝ) : ℂ) • (S₂ ∘L T₁)) (S₂ ∘L T₂) := by
      ext w : 1
      refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
      · simp only [comp_apply, D, M, Dinv, diagBlockOp, ofLp_fst_blockOp, ofLp_snd_blockOp,
          zero_apply, add_zero, zero_add, smul_apply, one_apply_eq_self, smul_zero, map_add,
          map_smul, smul_smul]
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ ht.ne',
          Complex.ofReal_one, one_smul, ← div_eq_inv_mul]
      · simp only [comp_apply, D, M, Dinv, diagBlockOp, ofLp_fst_blockOp, ofLp_snd_blockOp,
          zero_apply, add_zero, zero_add, smul_apply, one_apply_eq_self, smul_zero, map_add,
          map_smul, smul_smul]
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hs.ne',
          Complex.ofReal_one, one_smul, ← div_eq_inv_mul]
    have hsim : aSpectralRadius (diagA A) M = aSpectralRadius (diagA A) (D ∘L M ∘L Dinv) := by
      calc aSpectralRadius (diagA A) M
          = aSpectralRadius (diagA A) ((M ∘L Dinv) ∘L D) := by
              rw [comp_assoc, hDinvD, ← mul_def, mul_one]
        _ = aSpectralRadius (diagA A) (D ∘L (M ∘L Dinv)) :=
            aSpectralRadius_comp_comm (nonneg_diagA hA) (hM_bdd.comp hDinv_bdd) hD_bdd
        _ = aSpectralRadius (diagA A) (D ∘L M ∘L Dinv) := rfl
    set b := Real.sqrt ((p + ε) * (q + ε))
    have hb₁₂ : A.deformedOpSeminorm (((t / s : ℝ) : ℂ) • (S₁ ∘L T₂)) ≤ b := by
      rw [deformedOpSeminorm_smul (hT := hS₁.comp hT₂), Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg ht.le hs.le)]
      calc (t / s) * p ≤ (t / s) * (p + ε) := by gcongr; linarith
        _ = b := by
            dsimp [t, s, b]
            rw [div_mul_eq_mul_div, div_eq_iff hs.ne', Real.sqrt_mul hp'.le]
            have hsq_s : Real.sqrt (p + ε) * Real.sqrt (p + ε) = p + ε :=
              Real.mul_self_sqrt hp'.le
            calc Real.sqrt (q + ε) * (p + ε)
                = Real.sqrt (q + ε) * (Real.sqrt (p + ε) * Real.sqrt (p + ε)) := by rw [hsq_s]
              _ = Real.sqrt (p + ε) * Real.sqrt (q + ε) * Real.sqrt (p + ε) := by ring
    have hb₂₁ : A.deformedOpSeminorm (((s / t : ℝ) : ℂ) • (S₂ ∘L T₁)) ≤ b := by
      rw [deformedOpSeminorm_smul (hT := hS₂.comp hT₁), Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hs.le ht.le)]
      calc (s / t) * q ≤ (s / t) * (q + ε) := by gcongr; linarith
        _ = b := by
            dsimp [t, s, b]
            rw [div_mul_eq_mul_div, div_eq_iff ht.ne', Real.sqrt_mul hp'.le]
            have hsq_t : Real.sqrt (q + ε) * Real.sqrt (q + ε) = q + ε :=
              Real.mul_self_sqrt hq'.le
            calc Real.sqrt (p + ε) * (q + ε)
                = Real.sqrt (p + ε) * (Real.sqrt (q + ε) * Real.sqrt (q + ε)) := by rw [hsq_t]
              _ = Real.sqrt (p + ε) * Real.sqrt (q + ε) * Real.sqrt (q + ε) := by ring
    have hle_op := aSpectralRadius_le_deformedOpSeminorm (nonneg_diagA hA)
      (hD_bdd.comp (hM_bdd.comp hDinv_bdd))
    rw [hsim]
    refine hle_op.trans ?_
    rw [hconj]
    have hb_sq : b ^ 2 = (p + ε) * (q + ε) := Real.sq_sqrt (by positivity)
    have hbound := deformedOpSeminorm_blockOp_le_symm hA (hS₁.comp hT₁)
      ((hS₁.comp hT₂).smul _) ((hS₂.comp hT₁).smul _) (hS₂.comp hT₂)
      (Real.sqrt_nonneg _) hb₁₂ hb₂₁
    rwa [hb_sq] at hbound
  rw [hr_eq]
  have hcont : Continuous fun ε : ℝ ↦
      (1 / 2 : ℝ) * (a + c + Real.sqrt ((a - c) ^ 2 + 4 * ((p + ε) * (q + ε)))) := by
    fun_prop
  have htend : Filter.Tendsto
      (fun ε : ℝ ↦ (1 / 2 : ℝ) * (a + c + Real.sqrt ((a - c) ^ 2 + 4 * ((p + ε) * (q + ε)))))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 / 2 : ℝ) * (a + c + Real.sqrt ((a - c) ^ 2 + 4 * (p * q))))) := by
    have h0 := hcont.tendsto 0
    simp only [add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hresult := ge_of_tendsto htend
    (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ h_eps ε hε)
  simpa only [mul_assoc] using hresult

end CompleteBlockProperties

end Papers.arxiv_2012_12034
