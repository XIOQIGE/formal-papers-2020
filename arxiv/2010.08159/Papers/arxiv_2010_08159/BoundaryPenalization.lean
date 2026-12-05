module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quanling Deng, Victor M. Calo, "A boundary
   penalization technique to remove outliers from isogeometric analysis on tensor-product
   meshes", arXiv:2010.08159 (v1), https://arxiv.org/abs/2010.08159v1, DOI:
   https://doi.org/10.1016/j.cma.2021.113907. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2010_08159.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous Eigenmodes, B-Spline Galerkin Equivalence, and Boundary Penalization

Continuous 1D/2D Dirichlet and Neumann spectral identities, B-spline partition of unity and
Dirichlet boundary vanishing, Galerkin variational-to-matrix equivalences, boundary penalization
consistency and positive-definiteness, 2D/3D Kronecker assembly, and condition-number identities.

## Main declarations

* `neg_iteratedDerivWithin_two_dirichletSineFun`, `dirichletSineFun_orthogonality`,
  `energyBilin1D_dirichletSineFun_right`, `neumannCosineFun_orthogonality`,
  `energyBilin1D_neumannCosineFun_right`, `dirichletEigenfun2D_orthogonality`.
* `sum_igaBasis1D_eq_one`, `sum_igaBasis2D_eq_one`, `sum_igaBasis3D_eq_one`,
  `igaDirichletBasis1D_endpoints`, `forall_approxSubspace_eq_iff_mulVec`.
* `dirichletPenalty_scaling_exponents`, `dirichletPenalized_eq_of_le_two`,
  `neumannPenalized_eq_of_le_one`, `dirichletPenalizedA_dirichletSineFun_right`,
  `boundaryLaplacianForm2D_dirichletEigenfun2D_right`, `neumannPenalizedA_neumannCosineFun_right`,
  `posDef_galerkinMatrix_penalizedB`, `isGeneralizedEigenpair_kronecker2D`,
  `isGeneralizedEigenpair_kronecker3D`, `conditionReductionRatio_spectralConditionRatio`.

## Source correspondence

* `or4IGArev.tex` (`arXiv:2010.08159v1`): Sections 2, 3, 4, 6.

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv_2010_08159/README.md` for notes on $\tilde b$ and
$\hat b$.
-/
public section
namespace Papers.arxiv_2010_08159
open Matrix
open scoped Kronecker

/-! ### 1. Continuous 1D and 2D Eigenvalue Problems -/

private lemma iint_Icc {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    IntervalIntegrable f MeasureTheory.volume 0 1 := hf.intervalIntegrable_of_Icc zero_le_one
private noncomputable def trigLin (ω a b x : ℝ) : ℝ := a * Real.sin (ω * x) + b * Real.cos (ω * x)
@[simp] private lemma trigLin_apply (ω a b x : ℝ) :
    trigLin ω a b x = a * Real.sin (ω * x) + b * Real.cos (ω * x) := rfl
private lemma continuous_trigLin (ω a b : ℝ) : Continuous (trigLin ω a b) := by
  change Continuous fun x ↦ a * Real.sin (ω * x) + b * Real.cos (ω * x); fun_prop
private lemma hasDerivAt_trigLin (ω a b x : ℝ) :
    HasDerivAt (trigLin ω a b) (trigLin ω (-ω * b) (ω * a) x) x := by
  convert (((hasDerivAt_id' x).const_mul ω).sin.const_mul a).fun_add
    (((hasDerivAt_id' x).const_mul ω).cos.const_mul b) using 1 <;> [rfl; (simp; ring)]
private lemma derivWithin_trigLin (ω a b : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    derivWithin (trigLin ω a b) (Set.Icc 0 1) x = trigLin ω (-ω * b) (ω * a) x :=
  (hasDerivAt_trigLin ω a b x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one x hx)
private lemma iteratedDerivWithin_trigLin_even_odd (l : ℕ) (ω a b : ℝ) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, iteratedDerivWithin (2 * l) (trigLin ω a b) (Set.Icc 0 1) x =
      (-ω ^ 2) ^ l * trigLin ω a b x) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, iteratedDerivWithin (2 * l + 1) (trigLin ω a b) (Set.Icc 0 1) x =
      (-ω ^ 2) ^ l * trigLin ω (-ω * b) (ω * a) x) := by
  induction l with
  | zero => exact ⟨fun _ _ ↦ by simp, fun x hx ↦ by rw [Nat.mul_zero, Nat.zero_add,
      iteratedDerivWithin_one, pow_zero, one_mul, derivWithin_trigLin ω a b hx]⟩
  | succ l ih =>
    have he (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : iteratedDerivWithin (2 * (l + 1))
        (trigLin ω a b) (Set.Icc 0 1) x = (-ω ^ 2) ^ (l + 1) * trigLin ω a b x := by
      rw [show 2 * (l + 1) = (2 * l + 1) + 1 by omega, iteratedDerivWithin_succ,
        derivWithin_congr (fun y hy ↦ ih.2 y hy) (ih.2 x hx), derivWithin_const_mul_field,
        derivWithin_trigLin ω (-ω * b) (ω * a) hx, pow_succ]; simp only [trigLin_apply]; ring
    exact ⟨he, fun x hx ↦ by rw [iteratedDerivWithin_succ, derivWithin_congr (fun y hy ↦ he y hy)
      (he x hx), derivWithin_const_mul_field, derivWithin_trigLin ω a b hx]⟩
private lemma dirichletSineFun_eq_trigLin (j : ℕ) :
    MeasureTheory.dirichletSineFun j = trigLin (((j : ℝ) + 1) * Real.pi) (Real.sqrt 2) 0 :=
  funext fun x ↦ by simp [MeasureTheory.dirichletSineFun_def, mul_assoc]
private lemma neumannCosineFun_eq_trigLin (j : ℕ) :
    neumannCosineFun j = trigLin ((j : ℝ) * Real.pi) 0 (if j = 0 then 1 else Real.sqrt 2) :=
  funext fun x ↦ by by_cases hj : j = 0 <;> simp [neumannCosineFun_apply, hj, mul_assoc]
private lemma intervalIntegral_cos_int_mul_pi (m : ℤ) :
    ∫ x in (0 : ℝ)..1, Real.cos ((m : ℝ) * Real.pi * x) = if m = 0 then 1 else 0 := by
  rcases eq_or_ne m 0 with rfl | hm; · simp
  have hω : (m : ℝ) * Real.pi ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Real.pi_ne_zero
  simp only [hm, ↓reduceIte]; rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t ↦ Real.sin ((m : ℝ) * Real.pi * t) / ((m : ℝ) * Real.pi))
    (fun x _ ↦ by convert (((hasDerivAt_id' x).const_mul ((m : ℝ) * Real.pi)).sin).div_const
                    ((m : ℝ) * Real.pi) using 1; field_simp [hω])
    ((by fun_prop : Continuous fun x : ℝ ↦ Real.cos ((m : ℝ) * Real.pi * x)).intervalIntegrable
      0 1)]; simp [Real.sin_int_mul_pi]
private lemma intervalIntegral_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume 0 1) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) MeasureTheory.volume 0 1 ∧
      (∫ x in (0 : ℝ)..1, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in (0 : ℝ)..1, f i x :=
  Finset.cons_induction (by simp) (fun a t _ ih hf ↦ by
    obtain ⟨hi, hs⟩ := ih fun i m ↦ hf i (Finset.mem_cons_of_mem m)
    have ha := hf a (Finset.mem_cons_self a t); simp only [Finset.sum_cons]
    exact ⟨ha.add hi, by rw [intervalIntegral.integral_add ha hi, hs]⟩) s hf
private lemma energyBilin1D_trigLin {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Set.Icc 0 1)) (ω a b : ℝ) :
    energyBilin1D w (trigLin ω a b) = w 1 * trigLin ω (-ω * b) (ω * a) 1 -
      w 0 * trigLin ω (-ω * b) (ω * a) 0 + ω ^ 2 * l2Bilin1D w (trigLin ω a b) := by
  let g₁ := trigLin ω (-ω * b) (ω * a); let g₂ := trigLin ω (-ω * (ω * a)) (ω * (-ω * b))
  have c₁ : ContinuousOn g₁ (Set.Icc 0 1) := (continuous_trigLin ω (-ω * b) (ω * a)).continuousOn
  have hg₁ : IntervalIntegrable (fun x ↦ derivWithin w (Set.Icc 0 1) x * g₁ x)
      MeasureTheory.volume 0 1 :=
    iint_Icc ((hw.continuousOn_derivWithin uniqueDiffOn_Icc_zero_one le_rfl).mul c₁)
  have hg₂ : IntervalIntegrable (fun x ↦ w x * g₂ x) MeasureTheory.volume 0 1 := iint_Icc
    (hw.continuousOn.mul (continuous_trigLin ω (-ω * (ω * a)) (ω * (-ω * b))).continuousOn)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (f := fun x ↦ w x * g₁ x) (hw.continuousOn.mul c₁) (fun x hx ↦
      (((hw x (Set.Ioo_subset_Icc_self hx)).differentiableWithinAt
        one_ne_zero).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hx.1 hx.2)).mul
        (hasDerivAt_trigLin ω (-ω * b) (ω * a) x)) (hg₁.add hg₂)
  have hdd : (∫ x in (0 : ℝ)..1, w x * g₂ x) = -(ω ^ 2 * l2Bilin1D w (trigLin ω a b)) := by
    rw [l2Bilin1D_def, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun _ _ ↦ by simp only [g₂, trigLin_apply]; ring
  have hc : (∫ x in (0 : ℝ)..1, derivWithin w (Set.Icc 0 1) x *
      derivWithin (trigLin ω a b) (Set.Icc 0 1) x) =
      ∫ x in (0 : ℝ)..1, derivWithin w (Set.Icc 0 1) x * g₁ x := intervalIntegral.integral_congr
    fun _ hx ↦ congrArg _ (derivWithin_trigLin _ _ _ (Set.uIcc_of_le (zero_le_one (α := ℝ)) ▸ hx))
  rw [intervalIntegral.integral_add hg₁ hg₂, hdd] at hftc; rw [energyBilin1D_def, hc]; linarith
/-- Homogeneous Dirichlet boundary conditions $u_j(0) = 0$ and $u_j(1) = 0$ on $[0, 1]$. -/
theorem dirichletSineFun_boundary (j : ℕ) :
    MeasureTheory.dirichletSineFun j 0 = 0 ∧ MeasureTheory.dirichletSineFun j 1 = 0 :=
  ⟨MeasureTheory.dirichletSineFun_zero j, MeasureTheory.dirichletSineFun_one j⟩
/-- Classical 1D Dirichlet eigenvalue ODE $-u_j''(x) = \lambda_j u_j(x)$ on $[0, 1]$. -/
theorem neg_iteratedDerivWithin_two_dirichletSineFun (j : ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    -iteratedDerivWithin 2 (MeasureTheory.dirichletSineFun j) (Set.Icc 0 1) x =
      MeasureTheory.dirichletEigenvalue j * MeasureTheory.dirichletSineFun j x := by
  rw [dirichletSineFun_eq_trigLin, MeasureTheory.dirichletEigenvalue_def,
    show (2 : ℕ) = 2 * 1 from rfl, (iteratedDerivWithin_trigLin_even_odd 1 _ _ _).1 x hx]; ring
/-- Weak variational formulation $a(w, u_j) = \lambda_j b(w, u_j)$ when $w(0) = w(1) = 0$. -/
theorem energyBilin1D_dirichletSineFun_right {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Set.Icc 0 1))
    (hw0 : w 0 = 0) (hw1 : w 1 = 0) (j : ℕ) :
    energyBilin1D w (MeasureTheory.dirichletSineFun j) =
      MeasureTheory.dirichletEigenvalue j * l2Bilin1D w (MeasureTheory.dirichletSineFun j) := by
  rw [dirichletSineFun_eq_trigLin, energyBilin1D_trigLin hw, hw0, hw1,
    MeasureTheory.dirichletEigenvalue_def]; ring
/-- Exact $L^2$ and $H^1$ energy orthogonality of the 1D Dirichlet sine eigenfunctions. -/
theorem dirichletSineFun_orthogonality (j k : ℕ) :
    l2Bilin1D (MeasureTheory.dirichletSineFun j) (MeasureTheory.dirichletSineFun k) =
        (if j = k then 1 else 0) ∧
      energyBilin1D (MeasureTheory.dirichletSineFun j) (MeasureTheory.dirichletSineFun k) =
        if j = k then MeasureTheory.dirichletEigenvalue j else 0 := by
  have hl2 : l2Bilin1D (MeasureTheory.dirichletSineFun j) (MeasureTheory.dirichletSineFun k) =
      if j = k then 1 else 0 := by
    rw [l2Bilin1D_def, ← MeasureTheory.inner_toLp_unitInterval
      (MeasureTheory.memLp_dirichletSineFun j) (MeasureTheory.memLp_dirichletSineFun k),
      ← MeasureTheory.dirichletSineL2_def, ← MeasureTheory.dirichletSineL2_def,
      MeasureTheory.inner_dirichletSineL2]
  have hj : ContDiffOn ℝ 1 (MeasureTheory.dirichletSineFun j) (Set.Icc 0 1) := by
    rw [funext (MeasureTheory.dirichletSineFun_def j)]; fun_prop
  refine ⟨hl2, ?_⟩; rw [energyBilin1D_dirichletSineFun_right hj
    (MeasureTheory.dirichletSineFun_zero j) (MeasureTheory.dirichletSineFun_one j) k, hl2]
  by_cases hjk : j = k <;> simp [hjk]
/-- Homogeneous Neumann boundary conditions $u_j'(0) = 0$ and $u_j'(1) = 0$ on $[0, 1]$. -/
theorem derivWithin_neumannCosineFun_endpoints (j : ℕ) :
    derivWithin (neumannCosineFun j) (Set.Icc 0 1) 0 = 0 ∧
      derivWithin (neumannCosineFun j) (Set.Icc 0 1) 1 = 0 := by
  rw [neumannCosineFun_eq_trigLin]
  exact ⟨by rw [derivWithin_trigLin _ _ _ ⟨le_rfl, zero_le_one⟩]; simp,
    by rw [derivWithin_trigLin _ _ _ ⟨zero_le_one, le_rfl⟩]; simp [Real.sin_nat_mul_pi]⟩
/-- Classical 1D Neumann eigenvalue ODE $-u_j''(x) = \lambda_j u_j(x)$ on $[0, 1]$. -/
theorem neg_iteratedDerivWithin_two_neumannCosineFun (j : ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    -iteratedDerivWithin 2 (neumannCosineFun j) (Set.Icc 0 1) x =
      neumannEigenvalue j * neumannCosineFun j x := by
  rw [neumannCosineFun_eq_trigLin, neumannEigenvalue_def, show (2 : ℕ) = 2 * 1 from rfl,
    (iteratedDerivWithin_trigLin_even_odd 1 _ _ _).1 x hx]; ring
/-- Weak variational formulation $a(w, u_j) = \lambda_j b(w, u_j)$ for 1D Neumann cosine modes. -/
theorem energyBilin1D_neumannCosineFun_right {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Set.Icc 0 1))
    (j : ℕ) : energyBilin1D w (neumannCosineFun j) =
      neumannEigenvalue j * l2Bilin1D w (neumannCosineFun j) := by
  rw [neumannCosineFun_eq_trigLin, energyBilin1D_trigLin hw, neumannEigenvalue_def]
  simp [Real.sin_nat_mul_pi]
/-- Exact $L^2$ and $H^1$ energy orthogonality of the 1D Neumann cosine eigenfunctions. -/
theorem neumannCosineFun_orthogonality (j k : ℕ) :
    l2Bilin1D (neumannCosineFun j) (neumannCosineFun k) = (if j = k then 1 else 0) ∧
      energyBilin1D (neumannCosineFun j) (neumannCosineFun k) =
        if j = k then neumannEigenvalue j else 0 := by
  have hl2 : l2Bilin1D (neumannCosineFun j) (neumannCosineFun k) = if j = k then 1 else 0 := by
    let c (n : ℕ) : ℝ := if n = 0 then 1 else Real.sqrt 2
    have hc (n : ℕ) (x : ℝ) : neumannCosineFun n x = c n * Real.cos ((n : ℝ) * Real.pi * x) := by
      by_cases hn : n = 0 <;> simp [neumannCosineFun_apply, c, hn]
    have hint (m : ℤ) := iint_Icc (by fun_prop :
      ContinuousOn (fun x : ℝ ↦ Real.cos ((m : ℝ) * Real.pi * x)) (Set.Icc 0 1))
    rw [l2Bilin1D_def]; simp_rw [show ∀ x, neumannCosineFun j x * neumannCosineFun k x =
        (c j * c k / 2) * (Real.cos ((((j : ℤ) - k : ℤ) : ℝ) * Real.pi * x) +
          Real.cos ((((j : ℤ) + k : ℤ) : ℝ) * Real.pi * x)) from fun x ↦ by
      rw [hc, hc]; push_cast; rw [sub_mul, sub_mul, add_mul, add_mul, Real.cos_sub, Real.cos_add]
      ring, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hint _) (hint _), intervalIntegral_cos_int_mul_pi]
    rcases eq_or_ne j k with rfl | hjk
    · by_cases hj : j = 0 <;> [norm_num [c, hj]; simp [c, hj, show (j : ℤ) + j ≠ 0 by omega]]
    · simp [hjk, show (j : ℤ) - k ≠ 0 by omega, show (j : ℤ) + k ≠ 0 by omega]
  have hj : ContDiffOn ℝ 1 (neumannCosineFun j) (Set.Icc 0 1) := by
    rw [neumannCosineFun_def]; split_ifs <;> fun_prop
  refine ⟨hl2, ?_⟩
  rw [energyBilin1D_neumannCosineFun_right hj k, hl2]; by_cases h : j = k <;> simp [h]
/-- Tensor factorization and additive eigenvalue split of 2D Dirichlet eigenpairs. -/
theorem dirichletEigenfun2D_factorization (j k : ℕ) (xy : ℝ × ℝ) :
    dirichletEigenfun2D j k xy =
        MeasureTheory.dirichletSineFun j xy.1 * MeasureTheory.dirichletSineFun k xy.2 ∧
      dirichletEigenvalue2D j k =
        MeasureTheory.dirichletEigenvalue j + MeasureTheory.dirichletEigenvalue k :=
  ⟨by rw [dirichletEigenfun2D_apply, MeasureTheory.dirichletSineFun_def,
        MeasureTheory.dirichletSineFun_def]; push_cast
      linear_combination (Real.sin (((j : ℝ) + 1) * Real.pi * xy.1) *
        Real.sin (((k : ℝ) + 1) * Real.pi * xy.2)) * (Real.mul_self_sqrt zero_le_two).symm,
   by rw [dirichletEigenvalue2D_def, MeasureTheory.dirichletEigenvalue_def,
        MeasureTheory.dirichletEigenvalue_def]; push_cast; ring⟩
/-- Homogeneous Dirichlet vanishing of `dirichletEigenfun2D` on all four edges of $[0, 1]^2$. -/
theorem dirichletEigenfun2D_edges (j k : ℕ) (x y : ℝ) :
    dirichletEigenfun2D j k (x, 0) = 0 ∧ dirichletEigenfun2D j k (x, 1) = 0 ∧
      dirichletEigenfun2D j k (0, y) = 0 ∧ dirichletEigenfun2D j k (1, y) = 0 := by
  have hf := fun pq ↦ (dirichletEigenfun2D_factorization j k pq).1
  simp only [hf, MeasureTheory.dirichletSineFun_zero, MeasureTheory.dirichletSineFun_one,
    mul_zero, zero_mul, and_self]
/-- Classical 2D Dirichlet PDE $-\Delta u_{j+1, k+1} = \lambda_{j+1, k+1} u_{j+1, k+1}$. -/
theorem neg_iteratedLaplacian2D_one_dirichletEigenfun2D (j k : ℕ) {xy : ℝ × ℝ}
    (hxy : xy ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1) :
    -iteratedLaplacian2D 1 (dirichletEigenfun2D j k) xy =
      dirichletEigenvalue2D j k * dirichletEigenfun2D j k xy := by
  have hf := fun pq ↦ (dirichletEigenfun2D_factorization j k pq).1
  rw [iteratedLaplacian2D_succ, iteratedLaplacian2D_zero]; simp_rw [hf]
  rw [iteratedDerivWithin_mul_const_field, iteratedDerivWithin_const_mul_field,
    (dirichletEigenfun2D_factorization j k xy).2]
  linear_combination MeasureTheory.dirichletSineFun k xy.2 *
      neg_iteratedDerivWithin_two_dirichletSineFun j hxy.1 +
    MeasureTheory.dirichletSineFun j xy.1 * neg_iteratedDerivWithin_two_dirichletSineFun k hxy.2
private lemma l2Bilin2D_mul (f₁ f₂ g₁ g₂ : ℝ → ℝ) :
    l2Bilin2D (fun xy ↦ f₁ xy.1 * f₂ xy.2) (fun xy ↦ g₁ xy.1 * g₂ xy.2) =
      l2Bilin1D f₁ g₁ * l2Bilin1D f₂ g₂ := by
  rw [l2Bilin2D_def, l2Bilin1D_def, l2Bilin1D_def]
  simp_rw [show ∀ x y : ℝ, (f₁ x * f₂ y) * (g₁ x * g₂ y) = (f₁ x * g₁ x) * (f₂ y * g₂ y)
    from fun _ _ ↦ by ring,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
private lemma energyBilin2D_mul {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf₁ : IntervalIntegrable (fun x ↦ f₁ x * g₁ x) MeasureTheory.volume 0 1)
    (hdf₁ : IntervalIntegrable (fun x ↦ derivWithin f₁ (Set.Icc 0 1) x *
      derivWithin g₁ (Set.Icc 0 1) x) MeasureTheory.volume 0 1)
    (hf₂ : IntervalIntegrable (fun y ↦ f₂ y * g₂ y) MeasureTheory.volume 0 1)
    (hdf₂ : IntervalIntegrable (fun y ↦ derivWithin f₂ (Set.Icc 0 1) y *
      derivWithin g₂ (Set.Icc 0 1) y) MeasureTheory.volume 0 1) :
    energyBilin2D (fun xy ↦ f₁ xy.1 * f₂ xy.2) (fun xy ↦ g₁ xy.1 * g₂ xy.2) =
      energyBilin1D f₁ g₁ * l2Bilin1D f₂ g₂ + l2Bilin1D f₁ g₁ * energyBilin1D f₂ g₂ := by
  let s := Set.Icc (0 : ℝ) 1
  have hin (x : ℝ) : (∫ y in (0 : ℝ)..1, (derivWithin (fun t ↦ f₁ t * f₂ y) s x *
      derivWithin (fun t ↦ g₁ t * g₂ y) s x + derivWithin (fun t ↦ f₁ x * f₂ t) s y *
      derivWithin (fun t ↦ g₁ x * g₂ t) s y)) =
      (derivWithin f₁ s x * derivWithin g₁ s x) * l2Bilin1D f₂ g₂ +
        (f₁ x * g₁ x) * energyBilin1D f₂ g₂ := by
    have hpt (y : ℝ) : derivWithin (fun t ↦ f₁ t * f₂ y) s x *
          derivWithin (fun t ↦ g₁ t * g₂ y) s x + derivWithin (fun t ↦ f₁ x * f₂ t) s y *
          derivWithin (fun t ↦ g₁ x * g₂ t) s y =
        (derivWithin f₁ s x * derivWithin g₁ s x) * (f₂ y * g₂ y) +
          (f₁ x * g₁ x) * (derivWithin f₂ s y * derivWithin g₂ s y) := by
      rw [derivWithin_mul_const_field, derivWithin_mul_const_field,
        derivWithin_const_mul_field, derivWithin_const_mul_field]; ring
    simp_rw [hpt]; rw [intervalIntegral.integral_add (hf₂.const_mul _) (hdf₂.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      l2Bilin1D_def, energyBilin1D_def]
  dsimp only [s] at hin; rw [energyBilin2D_def]; simp_rw [hin]
  rw [intervalIntegral.integral_add (hdf₁.mul_const _) (hf₁.mul_const _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    energyBilin1D_def f₁ g₁, l2Bilin1D_def f₁ g₁]
/-- Exact $L^2([0, 1]^2)$ and $H^1([0, 1]^2)$ orthogonality of 2D Dirichlet eigenfunctions. -/
theorem dirichletEigenfun2D_orthogonality (j₁ k₁ j₂ k₂ : ℕ) :
    l2Bilin2D (dirichletEigenfun2D j₁ k₁) (dirichletEigenfun2D j₂ k₂) =
        (if j₁ = j₂ ∧ k₁ = k₂ then 1 else 0) ∧
      energyBilin2D (dirichletEigenfun2D j₁ k₁) (dirichletEigenfun2D j₂ k₂) =
        if j₁ = j₂ ∧ k₁ = k₂ then dirichletEigenvalue2D j₁ k₁ else 0 := by
  have hfac (m n : ℕ) := funext fun xy ↦ (dirichletEigenfun2D_factorization m n xy).1
  have hcd (m : ℕ) := (show ContDiffOn ℝ 1 (MeasureTheory.dirichletSineFun m) (Set.Icc 0 1) by
    rw [funext (MeasureTheory.dirichletSineFun_def m)]; fun_prop).continuousOn_derivWithin
      uniqueDiffOn_Icc_zero_one le_rfl
  have hi (m n : ℕ) := iint_Icc ((MeasureTheory.continuous_dirichletSineFun m).continuousOn.mul
    (MeasureTheory.continuous_dirichletSineFun n).continuousOn)
  rw [hfac j₁ k₁, hfac j₂ k₂, l2Bilin2D_mul, energyBilin2D_mul (hi j₁ j₂)
    (iint_Icc ((hcd j₁).mul (hcd j₂))) (hi k₁ k₂) (iint_Icc ((hcd k₁).mul (hcd k₂))),
    (dirichletSineFun_orthogonality j₁ j₂).1, (dirichletSineFun_orthogonality j₁ j₂).2,
    (dirichletSineFun_orthogonality k₁ k₂).1, (dirichletSineFun_orthogonality k₁ k₂).2,
    (dirichletEigenfun2D_factorization j₁ k₁ (0, 0)).2]
  by_cases hj : j₁ = j₂ <;> by_cases hk : k₁ = k₂ <;> simp [hj, hk]

/-! ### 2. B-Spline Spaces and Galerkin Matrix Equivalence -/

/-- Nonnegativity $0 \le \theta_p^j(x)$ of the 1D uniform open B-spline basis functions. -/
theorem igaBasis1D_nonneg (N p : ℕ) (j : Fin (N + p)) (x : ℝ) : 0 ≤ igaBasis1D N p j x := by
  rw [igaBasis1D_apply, uniformOpenKnot_def]; exact BSpline.clampedBasis_nonneg
    (BSpline.monotone_clampedUniformKnot (N + p - 1) p zero_le_one) p (N + p - 1) j.1 x
/-- Partition of unity $\sum_{j=0}^{N+p-1} \theta_p^j(x) = 1$ on $[0, 1]$ for $N \ge 1$. -/
theorem sum_igaBasis1D_eq_one {N : ℕ} (hN : 1 ≤ N) (p : ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    ∑ j : Fin (N + p), igaBasis1D N p j x = 1 :=
  (Fintype.sum_equiv (finCongr (by omega : N + p = (N + p - 1) + 1)) (fun j ↦ igaBasis1D N p j x)
    (fun i ↦ BSpline.clampedBasis (BSpline.clampedUniformKnot (N + p - 1) p 0 1) p (N + p - 1)
      i.1 x) (fun j ↦ by simp [igaBasis1D_apply, uniformOpenKnot_def])).trans
    (BSpline.sum_clampedBasis_clampedUniformKnot_eq_one (by omega) zero_lt_one hx)
/-- Partition of unity on $[0, 1]^2$ for 2D tensor-product uniform open B-spline bases. -/
theorem sum_igaBasis2D_eq_one {Nx Ny : ℕ} (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) (px py : ℕ)
    {xy : ℝ × ℝ} (hxy : xy ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1) : ∑ j : Fin (Nx + px) × Fin (Ny + py),
      igaBasis2D (igaBasis1D Nx px) (igaBasis1D Ny py) j xy = 1 := by
  rw [igaBasis2D_def]; exact BSpline.sum_tensorBasis_eq_one
    (sum_igaBasis1D_eq_one hNx px hxy.1) (sum_igaBasis1D_eq_one hNy py hxy.2)
/-- Partition of unity on $[0, 1]^3$ for 3D tensor-product uniform open B-spline bases. -/
theorem sum_igaBasis3D_eq_one {Nx Ny Nz : ℕ} (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) (hNz : 1 ≤ Nz)
    (px py pz : ℕ) {xyz : (ℝ × ℝ) × ℝ}
    (hxyz : xyz ∈ (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ×ˢ Set.Icc 0 1) :
    ∑ j : (Fin (Nx + px) × Fin (Ny + py)) × Fin (Nz + pz),
      igaBasis3D (igaBasis1D Nx px) (igaBasis1D Ny py) (igaBasis1D Nz pz) j xyz = 1 := by
  rw [igaBasis3D_def]; exact BSpline.sum_tensorBasis_eq_one (BSpline.sum_tensorBasis_eq_one
    (sum_igaBasis1D_eq_one hNx px hxyz.1.1) (sum_igaBasis1D_eq_one hNy py hxyz.1.2))
    (sum_igaBasis1D_eq_one hNz pz hxyz.2)
private lemma bspline_basis_left_first_eq_one {k : ℕ → ℝ} {p : ℕ} {a : ℝ}
    (hclamp : ∀ j ≤ p, k j = a) (hlt : a < k (p + 1)) {q : ℕ} (hq : q ≤ p) :
    BSpline.basis k q (p - q) a = 1 := by
  induction q with
  | zero => simp [BSpline.basis_zero_apply, hclamp p le_rfl, hlt]
  | succ q ih =>
    rw [BSpline.basis_succ_apply, show p - (q + 1) + 1 = p - q by omega,
      show p - (q + 1) + q + 2 = p + 1 by omega, ih (Nat.le_of_succ_le hq),
      hclamp (p - (q + 1)) (by omega), hclamp (p - q) (by omega)]
    simp [ne_of_gt hlt, sub_ne_zero.mpr (ne_of_gt hlt)]
/-- Homogeneous Dirichlet vanishing $\theta_p^{j+1}(0) = 0$ and $\theta_p^{j+1}(1) = 0$. -/
theorem igaDirichletBasis1D_endpoints {N p : ℕ} (hN : 1 ≤ N) (hp : 1 ≤ p) (j : Fin (N + p - 2)) :
    igaDirichletBasis1D N p j 0 = 0 ∧ igaDirichletBasis1D N p j 1 = 0 := by
  let n := N + p - 1; have hk_mono := BSpline.monotone_clampedUniformKnot n p zero_le_one
  have hkp := BSpline.clampedUniformKnot_of_le n p 0 1 (le_rfl : p ≤ p)
  have hkn : BSpline.clampedUniformKnot n p 0 1 (n + 1) = 1 :=
    BSpline.clampedUniformKnot_of_ge (by omega) 0 1 le_rfl
  refine ⟨?_, ?_⟩
  · have hk_p1 : 0 < BSpline.clampedUniformKnot n p 0 1 (p + 1) := by
      rw [BSpline.clampedUniformKnot_def]; split_ifs
      · omega
      · exact zero_lt_one
      · rw [show p + 1 - p = 1 by omega]; have : 0 < n - p + 1 := by omega
        positivity
    have h0 : BSpline.basis (BSpline.clampedUniformKnot n p 0 1) p 0 0 = 1 := by
      simpa using bspline_basis_left_first_eq_one
        (fun m hm ↦ BSpline.clampedUniformKnot_of_le n p 0 1 hm) hk_p1 (le_rfl : p ≤ p)
    have hsum := BSpline.sum_basis_eq_one hk_mono (by omega : p ≤ n)
      ⟨hkp.le, by rw [hkn]; exact zero_lt_one⟩
    rw [Finset.sum_range_succ', h0] at hsum; rw [igaDirichletBasis1D_apply, uniformOpenKnot_def,
      BSpline.clampedBasis_eq_basis_of_lt _ p n (j.1 + 1) (by rw [hkn]; exact zero_lt_one)]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ BSpline.basis_nonneg hk_mono p (m + 1) 0).mp
      (by linarith) j.1 (Finset.mem_range.mpr (by omega))
  · have hr := BSpline.clampedBasis_right (by rw [hkp, hkn]; exact zero_lt_one :
      BSpline.clampedUniformKnot n p 0 1 p < BSpline.clampedUniformKnot n p 0 1 (n + 1)) (j.1 + 1)
    rw [hkn] at hr; rw [igaDirichletBasis1D_apply, uniformOpenKnot_def, hr]
    simp [show j.1 + 1 ≠ n by omega]
/-- Abstract Galerkin variational-to-matrix equivalence on $V^h_p$ and bijection with
`FiniteElement.IsGeneralizedEigenpair` for linearly independent bases. -/
theorem forall_approxSubspace_eq_iff_mulVec {ι Ω : Type*} [Fintype ι] {Φ : ι → Ω → ℝ}
    {aF bF : (Ω → ℝ) → (Ω → ℝ) → ℝ} {lam : ℝ} {U : ι → ℝ}
    (ha_exp : ∀ k, aF (Φ k) (basisExpansion Φ U) = ∑ l, U l * aF (Φ k) (Φ l))
    (hb_exp : ∀ k, bF (Φ k) (basisExpansion Φ U) = ∑ l, U l * bF (Φ k) (Φ l))
    (ha_lin : ∀ c : ℝ, ∀ w₁ ∈ approxSubspace Φ, ∀ w₂ ∈ approxSubspace Φ,
      aF (c • w₁ + w₂) (basisExpansion Φ U) = c * aF w₁ (basisExpansion Φ U) +
        aF w₂ (basisExpansion Φ U))
    (hb_lin : ∀ c : ℝ, ∀ w₁ ∈ approxSubspace Φ, ∀ w₂ ∈ approxSubspace Φ,
      bF (c • w₁ + w₂) (basisExpansion Φ U) = c * bF w₁ (basisExpansion Φ U) +
        bF w₂ (basisExpansion Φ U)) :
    ((∀ w ∈ approxSubspace Φ, aF w (basisExpansion Φ U) = lam * bF w (basisExpansion Φ U)) ↔
        galerkinMatrix aF Φ *ᵥ U = lam • (galerkinMatrix bF Φ *ᵥ U)) ∧
      (LinearIndependent ℝ Φ → ((basisExpansion Φ U ≠ 0 ∧
        ∀ w ∈ approxSubspace Φ, aF w (basisExpansion Φ U) = lam * bF w (basisExpansion Φ U)) ↔
        FiniteElement.IsGeneralizedEigenpair
          (galerkinMatrix bF Φ) (galerkinMatrix aF Φ) lam U)) := by
  have hrow (k : ι) : (aF (Φ k) (basisExpansion Φ U) = lam * bF (Φ k) (basisExpansion Φ U)) ↔
      (galerkinMatrix aF Φ *ᵥ U) k = (lam • (galerkinMatrix bF Φ *ᵥ U)) k := by
    simp [ha_exp k, hb_exp k, Matrix.mulVec, dotProduct, galerkinMatrix_apply, mul_comm]
  have heq : (∀ w ∈ approxSubspace Φ, aF w (basisExpansion Φ U) = lam * bF w (basisExpansion Φ U))
      ↔ galerkinMatrix aF Φ *ᵥ U = lam • (galerkinMatrix bF Φ *ᵥ U) := by
    refine ⟨fun h ↦ funext fun k ↦ (hrow k).mp (h (Φ k)
      (approxSubspace_def Φ ▸ Submodule.subset_span ⟨k, rfl⟩)), fun h w hw ↦ ?_⟩
    rw [approxSubspace_def] at hw ha_lin hb_lin
    have ha0 : aF 0 (basisExpansion Φ U) = 0 := by
      simpa using ha_lin (-1) 0 (Submodule.zero_mem _) 0 (Submodule.zero_mem _)
    have hb0 : bF 0 (basisExpansion Φ U) = 0 := by
      simpa using hb_lin (-1) 0 (Submodule.zero_mem _) 0 (Submodule.zero_mem _)
    refine Submodule.span_induction (fun _ ⟨k, hk⟩ ↦ hk ▸ (hrow k).mpr (congrFun h k))
      (by rw [ha0, hb0, mul_zero]) (fun x y hx hy ihx ihy ↦ ?_) (fun c x hx ihx ↦ ?_) hw
    · rw [← one_smul ℝ x, ha_lin 1 x hx y hy, hb_lin 1 x hx y hy, ihx, ihy]; ring
    · rw [← add_zero (c • x), ha_lin c x hx 0 (Submodule.zero_mem _),
        hb_lin c x hx 0 (Submodule.zero_mem _), ha0, hb0, ihx]; ring
  refine ⟨heq, fun hlin ↦ ?_⟩
  rw [FiniteElement.isGeneralizedEigenpair_iff, ← heq, show basisExpansion Φ U = ∑ j, U j • Φ j
    from funext fun _ ↦ by simp [basisExpansion_apply]]
  exact and_congr_left' (not_congr
    ⟨fun h ↦ funext (Fintype.linearIndependent_iff.mp hlin U h), fun h ↦ by simp [h]⟩)
/-- Basis-expansion right linearity of `l2Bilin1D`. -/
theorem l2Bilin1D_basisExpansion_right {ι : Type*} [Fintype ι] {Φ : ι → ℝ → ℝ}
    (hΦ : ∀ l, ContinuousOn (Φ l) (Set.Icc 0 1)) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 0 1)) (U : ι → ℝ) :
    l2Bilin1D w (basisExpansion Φ U) = ∑ l : ι, U l * l2Bilin1D w (Φ l) := by
  simp only [l2Bilin1D_def, basisExpansion_apply, Finset.mul_sum]
  rw [(intervalIntegral_sum Finset.univ (f := fun l x ↦ w x * (U l * Φ l x)) fun l _ ↦
    iint_Icc (hw.mul (continuousOn_const.mul (hΦ l)))).2]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp_rw [show ∀ x : ℝ, w x * (U l * Φ l x) = U l * (w x * Φ l x) from fun _ ↦ by ring,
    intervalIntegral.integral_const_mul]
/-- Basis-expansion right linearity of `energyBilin1D`. -/
theorem energyBilin1D_basisExpansion_right {ι : Type*} [Fintype ι] {Φ : ι → ℝ → ℝ}
    (hΦ : ∀ l, ContDiffOn ℝ 1 (Φ l) (Set.Icc 0 1)) {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 1 w (Set.Icc 0 1)) (U : ι → ℝ) :
    energyBilin1D w (basisExpansion Φ U) = ∑ l : ι, U l * energyBilin1D w (Φ l) := by
  have hw' := hw.continuousOn_derivWithin uniqueDiffOn_Icc_zero_one le_rfl
  have hΦ' := fun l ↦ (hΦ l).continuousOn_derivWithin uniqueDiffOn_Icc_zero_one le_rfl
  have hc : Set.EqOn
      (fun x ↦ derivWithin w (Set.Icc 0 1) x * derivWithin (basisExpansion Φ U) (Set.Icc 0 1) x)
      (fun x ↦ ∑ l : ι, derivWithin w (Set.Icc 0 1) x *
        (U l * derivWithin (Φ l) (Set.Icc 0 1) x)) (Set.uIcc 0 1) := fun x hx ↦ by
    dsimp only; rw [Set.uIcc_of_le zero_le_one] at hx
    rw [basisExpansion_def, derivWithin_fun_sum fun l _ ↦
      ((hΦ l x hx).differentiableWithinAt one_ne_zero).const_mul (U l)]
    simp_rw [derivWithin_const_mul_field, Finset.mul_sum]
  rw [energyBilin1D_def, intervalIntegral.integral_congr hc, (intervalIntegral_sum Finset.univ
    (f := fun l x ↦ derivWithin w (Set.Icc 0 1) x * (U l * derivWithin (Φ l) (Set.Icc 0 1) x))
    fun l _ ↦ iint_Icc (hw'.mul (continuousOn_const.mul (hΦ' l)))).2]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [energyBilin1D_def]
  simp_rw [show ∀ x : ℝ, derivWithin w (Set.Icc 0 1) x * (U l * derivWithin (Φ l) (Set.Icc 0 1) x)
      = U l * (derivWithin w (Set.Icc 0 1) x * derivWithin (Φ l) (Set.Icc 0 1) x)
    from fun _ ↦ by ring, intervalIntegral.integral_const_mul]
/-- Basis-expansion right linearity of `boundaryDerivForm`. -/
theorem boundaryDerivForm_basisExpansion_right {ι : Type*} [Fintype ι] {k : ℕ} {Φ : ι → ℝ → ℝ}
    (hΦ : ∀ l, ContDiffOn ℝ k (Φ l) (Set.Icc 0 1)) (w : ℝ → ℝ) (U : ι → ℝ) :
    boundaryDerivForm k w (basisExpansion Φ U) = ∑ l : ι, U l * boundaryDerivForm k w (Φ l) := by
  have hit (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      iteratedDerivWithin k (basisExpansion Φ U) (Set.Icc 0 1) x =
        ∑ l : ι, U l * iteratedDerivWithin k (Φ l) (Set.Icc 0 1) x := by
    rw [basisExpansion_def, iteratedDerivWithin_fun_sum hx uniqueDiffOn_Icc_zero_one
      (fun l _ ↦ contDiffWithinAt_const.mul (hΦ l x hx))]
    exact Finset.sum_congr rfl fun l _ ↦ iteratedDerivWithin_const_mul_field (U l) (Φ l)
  simp only [boundaryDerivForm_def, hit 0 ⟨le_rfl, zero_le_one⟩, hit 1 ⟨zero_le_one, le_rfl⟩,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma penalized_pair_basisExpansion {ι : Type*} [Fintype ι] {M : ℕ} {Φ : ι → ℝ → ℝ}
    (hΦ : ∀ l, ContDiffOn ℝ ((max 1 M : ℕ)) (Φ l) (Set.Icc 0 1)) {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 1 w (Set.Icc 0 1)) (U : ι → ℝ) (s : Finset ℕ) (wa wb : ℕ → ℝ)
    (o : ℕ → ℕ) (ho : ∀ m ∈ s, o m ≤ M) :
    (energyBilin1D w (basisExpansion Φ U) +
        ∑ m ∈ s, wa m * boundaryDerivForm (o m) w (basisExpansion Φ U) =
      ∑ j, U j * (energyBilin1D w (Φ j) + ∑ m ∈ s, wa m * boundaryDerivForm (o m) w (Φ j))) ∧
    (l2Bilin1D w (basisExpansion Φ U) +
        ∑ m ∈ s, wb m * boundaryDerivForm (o m) w (basisExpansion Φ U) =
      ∑ j, U j * (l2Bilin1D w (Φ j) + ∑ m ∈ s, wb m * boundaryDerivForm (o m) w (Φ j))) := by
  have hs (wt : ℕ → ℝ) (B : (ℝ → ℝ) → (ℝ → ℝ) → ℝ)
      (hB : B w (basisExpansion Φ U) = ∑ j, U j * B w (Φ j)) :
      B w (basisExpansion Φ U) + ∑ m ∈ s, wt m * boundaryDerivForm (o m) w (basisExpansion Φ U) =
        ∑ j, U j * (B w (Φ j) + ∑ m ∈ s, wt m * boundaryDerivForm (o m) w (Φ j)) := by
    have hp : ∀ m ∈ s, wt m * boundaryDerivForm (o m) w (basisExpansion Φ U) =
        ∑ j, U j * (wt m * boundaryDerivForm (o m) w (Φ j)) := fun m hm ↦ by
      rw [boundaryDerivForm_basisExpansion_right (fun j ↦ (hΦ j).of_le
        (by exact_mod_cast le_trans (ho m hm) (le_max_right 1 M))) w U, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hB, Finset.sum_congr rfl hp, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ← Finset.sum_add_distrib, mul_add]
  exact ⟨hs wa _ (energyBilin1D_basisExpansion_right
      (fun j ↦ (hΦ j).of_le (by exact_mod_cast le_max_left 1 M)) hw U),
    hs wb _ (l2Bilin1D_basisExpansion_right (fun j ↦ (hΦ j).continuousOn) hw.continuousOn U)⟩
/-- Basis-expansion right linearity of `dirichletPenalizedA` and `dirichletPenalizedB`. -/
theorem dirichletPenalized_basisExpansion_right {ι : Type*} [Fintype ι] {p : ℕ} {Φ : ι → ℝ → ℝ}
    (hΦ : ∀ l, ContDiffOn ℝ ((max 1 (2 * dirichletPenaltyOrder p) : ℕ)) (Φ l) (Set.Icc 0 1))
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Set.Icc 0 1)) (h : ℝ) (ηa ηb : ℕ → ℝ) (U : ι → ℝ) :
    dirichletPenalizedA p h ηa w (basisExpansion Φ U) =
        ∑ j : ι, U j * dirichletPenalizedA p h ηa w (Φ j) ∧
      dirichletPenalizedB p h ηb w (basisExpansion Φ U) =
        ∑ j : ι, U j * dirichletPenalizedB p h ηb w (Φ j) := by
  simp_rw [dirichletPenalizedA_def, dirichletPenalizedB_def]
  exact penalized_pair_basisExpansion hΦ hw U _ _ _ _ fun m hm ↦
    Nat.mul_le_mul_left 2 (Finset.mem_Icc.mp hm).2
/-- Basis-expansion right linearity of `neumannPenalizedA` and `neumannPenalizedB`. -/
theorem neumannPenalized_basisExpansion_right {ι : Type*} [Fintype ι] {p : ℕ} {Φ : ι → ℝ → ℝ}
    (hΦ : ∀ l, ContDiffOn ℝ ((max 1 (2 * neumannPenaltyOrder p - 1) : ℕ)) (Φ l) (Set.Icc 0 1))
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Set.Icc 0 1)) (h : ℝ) (ηa ηb : ℕ → ℝ) (U : ι → ℝ) :
    neumannPenalizedA p h ηa w (basisExpansion Φ U) =
        ∑ j : ι, U j * neumannPenalizedA p h ηa w (Φ j) ∧
      neumannPenalizedB p h ηb w (basisExpansion Φ U) =
        ∑ j : ι, U j * neumannPenalizedB p h ηb w (Φ j) := by
  simp_rw [neumannPenalizedA_def, neumannPenalizedB_def]
  exact penalized_pair_basisExpansion hΦ hw U _ _ _ _ fun m hm ↦
    Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 (Finset.mem_Icc.mp hm).2) 1

/-! ### 3. Boundary Penalization, Consistency, Symmetry, and Kronecker Assembly -/

/-- Parity characterizations of `dirichletPenaltyOrder` and `neumannPenaltyOrder`. -/
theorem penaltyOrder_parity (p : ℕ) :
    (Odd p → dirichletPenaltyOrder p = (p - 1) / 2 ∧ 2 * dirichletPenaltyOrder p = p - 1) ∧
      (Even p → dirichletPenaltyOrder p = (p - 2) / 2) ∧
      (Even p → neumannPenaltyOrder p = p / 2 ∧ 2 * neumannPenaltyOrder p = p) ∧
      (Odd p → neumannPenaltyOrder p = (p - 1) / 2) :=
  ⟨fun ⟨_, hk⟩ ↦ by subst hk; rw [dirichletPenaltyOrder_def]; omega,
   fun ⟨_, hk⟩ ↦ by subst hk; rw [dirichletPenaltyOrder_def]; omega,
   fun ⟨_, hk⟩ ↦ by subst hk; rw [neumannPenaltyOrder_def]; omega,
   fun ⟨_, hk⟩ ↦ by subst hk; rw [neumannPenaltyOrder_def]; omega⟩
/-- Mesh-size scaling decomposition $6\ell - 3 = (4\ell - 1) + 2(\ell - 1)$, two-order $h^2$ gap
$(6\ell - 1) - (6\ell - 3) = 2$, and resulting factorizations of `dirichletPenalizedA` and
`dirichletPenalizedB`. -/
theorem dirichletPenalty_scaling_exponents {l : ℕ} (hl : 1 ≤ l) (p : ℕ) (h : ℝ)
    (ηa ηb : ℕ → ℝ) (w v : ℝ → ℝ) :
    6 * l - 3 = (4 * l - 1) + 2 * (l - 1) ∧ (6 * l - 1) - (6 * l - 3) = 2 ∧
      dirichletPenalizedA p h ηa w v = energyBilin1D w v +
        ∑ m ∈ Finset.Icc 1 (dirichletPenaltyOrder p),
          ηa m * Real.pi ^ 2 * (h ^ (4 * m - 1) * h ^ (2 * (m - 1))) *
            boundaryDerivForm (2 * m) w v ∧
      dirichletPenalizedB p h ηb w v = l2Bilin1D w v +
        h ^ 2 * ∑ m ∈ Finset.Icc 1 (dirichletPenaltyOrder p),
          ηb m * h ^ (6 * m - 3) * boundaryDerivForm (2 * m) w v := by
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [dirichletPenalizedA_def]; congr 1; refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 := (Finset.mem_Icc.mp hm).1
    rw [← pow_add, show (4 * m - 1) + 2 * (m - 1) = 6 * m - 3 by omega]
  · rw [dirichletPenalizedB_def, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 := (Finset.mem_Icc.mp hm).1
    rw [show 6 * m - 1 = (6 * m - 3) + 2 by omega, pow_add]; ring
/-- Low-order Dirichlet vanishing ($p \le 2$): penalized forms and matrices equal standard IGA. -/
theorem dirichletPenalized_eq_of_le_two (N : ℕ) {p : ℕ} (hp : p ≤ 2) (h : ℝ) (ηa ηb : ℕ → ℝ) :
    dirichletPenaltyOrder p = 0 ∧ dirichletPenalizedA p h ηa = energyBilin1D ∧
      dirichletPenalizedB p h ηb = l2Bilin1D ∧
      dcIgaDirichletK1D N p ηa = igaDirichletStiffness1D N p ∧
      dcIgaDirichletM1D N p ηb = igaDirichletMass1D N p := by
  have hz : dirichletPenaltyOrder p = 0 := by rw [dirichletPenaltyOrder_def]; omega
  have ha (r : ℝ) : dirichletPenalizedA p r ηa = energyBilin1D := by
    ext; simp [dirichletPenalizedA_def, hz]
  have hb (r : ℝ) : dirichletPenalizedB p r ηb = l2Bilin1D := by
    ext; simp [dirichletPenalizedB_def, hz]
  simp [hz, ha, hb, dcIgaDirichletK1D_def, igaDirichletStiffness1D_def,
    dcIgaDirichletM1D_def, igaDirichletMass1D_def]
/-- Low-order Neumann vanishing ($p \le 1$): penalized forms and matrices equal standard IGA. -/
theorem neumannPenalized_eq_of_le_one (N : ℕ) {p : ℕ} (hp : p ≤ 1) (h : ℝ) (ηa ηb : ℕ → ℝ) :
    neumannPenaltyOrder p = 0 ∧ neumannPenalizedA p h ηa = energyBilin1D ∧
      neumannPenalizedB p h ηb = l2Bilin1D ∧
      dcIgaNeumannK1D N p ηa = igaNeumannStiffness1D N p ∧
      dcIgaNeumannM1D N p ηb = igaNeumannMass1D N p := by
  have hz : neumannPenaltyOrder p = 0 := by rw [neumannPenaltyOrder_def]; omega
  have ha (r : ℝ) : neumannPenalizedA p r ηa = energyBilin1D := by
    ext; simp [neumannPenalizedA_def, hz]
  have hb (r : ℝ) : neumannPenalizedB p r ηb = l2Bilin1D := by
    ext; simp [neumannPenalizedB_def, hz]
  simp [hz, ha, hb, dcIgaNeumannK1D_def, igaNeumannStiffness1D_def,
    dcIgaNeumannM1D_def, igaNeumannMass1D_def]
/-- Even-order endpoint derivatives and `boundaryDerivForm` vanish on 1D Dirichlet sine modes. -/
theorem boundaryDerivForm_even_dirichletSineFun_right (l : ℕ) (w : ℝ → ℝ) (j : ℕ) :
    iteratedDerivWithin (2 * l) (MeasureTheory.dirichletSineFun j) (Set.Icc 0 1) 0 = 0 ∧
      iteratedDerivWithin (2 * l) (MeasureTheory.dirichletSineFun j) (Set.Icc 0 1) 1 = 0 ∧
      boundaryDerivForm (2 * l) w (MeasureTheory.dirichletSineFun j) = 0 := by
  have h01 : iteratedDerivWithin (2 * l) (MeasureTheory.dirichletSineFun j) (Set.Icc 0 1) 0 = 0 ∧
      iteratedDerivWithin (2 * l) (MeasureTheory.dirichletSineFun j) (Set.Icc 0 1) 1 = 0 :=
    ⟨by rw [dirichletSineFun_eq_trigLin,
          (iteratedDerivWithin_trigLin_even_odd l _ _ _).1 0 ⟨le_rfl, zero_le_one⟩]; simp,
     by rw [dirichletSineFun_eq_trigLin,
          (iteratedDerivWithin_trigLin_even_odd l _ _ _).1 1 ⟨zero_le_one, le_rfl⟩]
        simp [show ((j : ℝ) + 1) * Real.pi = ((j + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring,
          Real.sin_nat_mul_pi]⟩
  exact ⟨h01.1, h01.2, by simp [boundaryDerivForm_def, h01.1, h01.2]⟩
/-- Exact consistency $\tilde a(w, u_j) = \lambda_j \tilde b(w, u_j)$ on 1D Dirichlet eigenmodes. -/
theorem dirichletPenalizedA_dirichletSineFun_right {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 1 w (Set.Icc 0 1)) (hw0 : w 0 = 0) (hw1 : w 1 = 0)
    (p : ℕ) (h : ℝ) (ηa ηb : ℕ → ℝ) (j : ℕ) :
    dirichletPenalizedA p h ηa w (MeasureTheory.dirichletSineFun j) =
      MeasureTheory.dirichletEigenvalue j *
        dirichletPenalizedB p h ηb w (MeasureTheory.dirichletSineFun j) := by
  simp only [dirichletPenalizedA_def, dirichletPenalizedB_def,
    (boundaryDerivForm_even_dirichletSineFun_right _ w j).2.2, mul_zero, Finset.sum_const_zero,
    add_zero]; exact energyBilin1D_dirichletSineFun_right hw hw0 hw1 j
/-- Iterated 2D Laplacian $\Delta^\ell u_{j+1, k+1} = (-\lambda_{j+1, k+1})^\ell u_{j+1, k+1}$. -/
theorem iteratedLaplacian2D_dirichletEigenfun2D (l j k : ℕ) {xy : ℝ × ℝ}
    (hxy : xy ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1) :
    iteratedLaplacian2D l (dirichletEigenfun2D j k) xy =
      (-dirichletEigenvalue2D j k) ^ l * dirichletEigenfun2D j k xy := by
  induction l generalizing xy with
  | zero => simp
  | succ l ih =>
    rw [iteratedLaplacian2D_succ,
      iteratedDerivWithin_congr (fun t ht ↦ ih (xy := (t, xy.2)) ⟨ht, hxy.2⟩) hxy.1,
      iteratedDerivWithin_congr (fun t ht ↦ ih (xy := (xy.1, t)) ⟨hxy.1, ht⟩) hxy.2,
      iteratedDerivWithin_const_mul_field, iteratedDerivWithin_const_mul_field, ← mul_add,
      ← iteratedLaplacian2D_zero (dirichletEigenfun2D j k),
      ← iteratedLaplacian2D_succ 0 (dirichletEigenfun2D j k) xy, iteratedLaplacian2D_zero, pow_succ]
    linear_combination
      -((-dirichletEigenvalue2D j k) ^ l) * neg_iteratedLaplacian2D_one_dirichletEigenfun2D j k hxy
/-- Exact consistency $s^{(2\ell)}_{\partial\Omega}(w, u_{j+1, k+1}) = 0$ on 2D eigenmodes. -/
theorem boundaryLaplacianForm2D_dirichletEigenfun2D_right (l : ℕ) (w : ℝ × ℝ → ℝ) (j k : ℕ) :
    boundaryLaplacianForm2D l w (dirichletEigenfun2D j k) = 0 := by
  have hz {f : ℝ → ℝ} (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = 0) : ∫ t in (0 : ℝ)..1, f t = 0 :=
    (intervalIntegral.integral_congr (g := fun _ ↦ 0) fun t ht ↦
      hf t (Set.uIcc_of_le (zero_le_one (α := ℝ)) ▸ ht)).trans intervalIntegral.integral_zero
  have hit {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
      (h0 : dirichletEigenfun2D j k (x, y) = 0) :
      iteratedLaplacian2D l (dirichletEigenfun2D j k) (x, y) = 0 := by
    rw [iteratedLaplacian2D_dirichletEigenfun2D l j k ⟨hx, hy⟩, h0, mul_zero]
  rw [boundaryLaplacianForm2D_def, boundaryL2Form2D_def, hz fun x hx ↦ by
      rw [hit hx ⟨le_rfl, zero_le_one⟩ (dirichletEigenfun2D_edges j k x 0).1,
        hit hx ⟨zero_le_one, le_rfl⟩ (dirichletEigenfun2D_edges j k x 0).2.1]; ring,
    hz fun y hy ↦ by
      rw [hit ⟨le_rfl, zero_le_one⟩ hy (dirichletEigenfun2D_edges j k 0 y).2.2.1,
        hit ⟨zero_le_one, le_rfl⟩ hy (dirichletEigenfun2D_edges j k 0 y).2.2.2]; ring, add_zero]
/-- Odd-order endpoint derivatives and `boundaryDerivForm` vanish on 1D Neumann cosine modes. -/
theorem boundaryDerivForm_odd_neumannCosineFun_right {l : ℕ} (hl : 1 ≤ l) (w : ℝ → ℝ) (j : ℕ) :
    iteratedDerivWithin (2 * l - 1) (neumannCosineFun j) (Set.Icc 0 1) 0 = 0 ∧
      iteratedDerivWithin (2 * l - 1) (neumannCosineFun j) (Set.Icc 0 1) 1 = 0 ∧
      boundaryDerivForm (2 * l - 1) w (neumannCosineFun j) = 0 := by
  have h01 : iteratedDerivWithin (2 * l - 1) (neumannCosineFun j) (Set.Icc 0 1) 0 = 0 ∧
      iteratedDerivWithin (2 * l - 1) (neumannCosineFun j) (Set.Icc 0 1) 1 = 0 :=
    ⟨by rw [show 2 * l - 1 = 2 * (l - 1) + 1 by omega, neumannCosineFun_eq_trigLin,
          (iteratedDerivWithin_trigLin_even_odd (l - 1) _ _ _).2 0 ⟨le_rfl, zero_le_one⟩]; simp,
     by rw [show 2 * l - 1 = 2 * (l - 1) + 1 by omega, neumannCosineFun_eq_trigLin,
          (iteratedDerivWithin_trigLin_even_odd (l - 1) _ _ _).2 1 ⟨zero_le_one, le_rfl⟩]
        simp [Real.sin_nat_mul_pi]⟩
  exact ⟨h01.1, h01.2, by simp [boundaryDerivForm_def, h01.1, h01.2]⟩
/-- Exact consistency $\hat a(w, u_j) = \lambda_j \hat b(w, u_j)$ on 1D Neumann eigenmodes. -/
theorem neumannPenalizedA_neumannCosineFun_right {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 1 w (Set.Icc 0 1)) (p : ℕ) (h : ℝ) (ηa ηb : ℕ → ℝ) (j : ℕ) :
    neumannPenalizedA p h ηa w (neumannCosineFun j) =
      neumannEigenvalue j * neumannPenalizedB p h ηb w (neumannCosineFun j) := by
  have hz (c : ℕ → ℝ) : ∑ l ∈ Finset.Icc 1 (neumannPenaltyOrder p),
      c l * boundaryDerivForm (2 * l - 1) w (neumannCosineFun j) = 0 :=
    Finset.sum_eq_zero fun l hl ↦ by
      rw [(boundaryDerivForm_odd_neumannCosineFun_right (Finset.mem_Icc.mp hl).1 w j).2.2, mul_zero]
  rw [neumannPenalizedA_def, neumannPenalizedB_def, hz, hz, add_zero, add_zero]
  exact energyBilin1D_neumannCosineFun_right hw j
/-- Symmetry and nonnegativity of the $k$-th boundary derivative form $s^{(k)}$. -/
theorem boundaryDerivForm_symm_and_nonneg (k : ℕ) (w v : ℝ → ℝ) :
    boundaryDerivForm k w v = boundaryDerivForm k v w ∧ 0 ≤ boundaryDerivForm k w w :=
  ⟨by rw [boundaryDerivForm_def, boundaryDerivForm_def]; ring,
   by rw [boundaryDerivForm_def, ← sq, ← sq]; positivity⟩
private lemma energyBilin1D_symm (w v : ℝ → ℝ) : energyBilin1D w v = energyBilin1D v w := by
  rw [energyBilin1D_def, energyBilin1D_def]
  exact intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
private lemma l2Bilin1D_symm (w v : ℝ → ℝ) : l2Bilin1D w v = l2Bilin1D v w := by
  rw [l2Bilin1D_def, l2Bilin1D_def]; exact intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
private lemma isSymm_galerkinMatrix {ι Ω : Type*} {bilin : (Ω → ℝ) → (Ω → ℝ) → ℝ}
    (h : ∀ w v, bilin w v = bilin v w) (Φ : ι → Ω → ℝ) : (galerkinMatrix bilin Φ).IsSymm := by
  ext i j; simp [galerkinMatrix_apply, h (Φ j) (Φ i)]
/-- Symmetry of all four 1D boundary-penalized Dirichlet and Neumann stiffness and mass matrices. -/
theorem isSymm_dcIgaMatrices1D (N p : ℕ) (ηa ηb : ℕ → ℝ) :
    (dcIgaDirichletK1D N p ηa).IsSymm ∧ (dcIgaDirichletM1D N p ηb).IsSymm ∧
      (dcIgaNeumannK1D N p ηa).IsSymm ∧ (dcIgaNeumannM1D N p ηb).IsSymm := by
  have hs {B F : (ℝ → ℝ) → (ℝ → ℝ) → ℝ} (hB : ∀ w v, B w v = B v w) (s : Finset ℕ) (wt : ℕ → ℝ)
      (o : ℕ → ℕ) (hF : ∀ w v, F w v = B w v + ∑ l ∈ s, wt l * boundaryDerivForm (o l) w v)
      {ι : Type} (Φ : ι → ℝ → ℝ) : (galerkinMatrix F Φ).IsSymm :=
    isSymm_galerkinMatrix (fun w v ↦ by
      simp only [hF, hB w v, (boundaryDerivForm_symm_and_nonneg _ w v).1]) Φ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dcIgaDirichletK1D_def]; exact hs energyBilin1D_symm _ _ _ (dirichletPenalizedA_def _ _ _) _
  · rw [dcIgaDirichletM1D_def]; exact hs l2Bilin1D_symm _ _ _ (dirichletPenalizedB_def _ _ _) _
  · rw [dcIgaNeumannK1D_def]; exact hs energyBilin1D_symm _ _ _ (neumannPenalizedA_def _ _ _) _
  · rw [dcIgaNeumannM1D_def]; exact hs l2Bilin1D_symm _ _ _ (neumannPenalizedB_def _ _ _) _
private lemma posDef_galerkinMatrix_penalized {ι : Type*} [Finite ι] {Φ : ι → ℝ → ℝ}
    (hM : (galerkinMatrix l2Bilin1D Φ).PosDef) {F : (ℝ → ℝ) → (ℝ → ℝ) → ℝ} (s : Finset ℕ)
    {wt : ℕ → ℝ} (hwt : ∀ l ∈ s, 0 ≤ wt l) (ord : ℕ → ℕ)
    (hF : ∀ w v, F w v = l2Bilin1D w v + ∑ l ∈ s, wt l * boundaryDerivForm (ord l) w v) :
    (galerkinMatrix F Φ).PosDef := by
  let _ := Fintype.ofFinite ι; let B (k : ℕ) := galerkinMatrix (boundaryDerivForm k) Φ
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_galerkinMatrix (fun w v ↦ by
      simp only [hF, l2Bilin1D_symm w v, (boundaryDerivForm_symm_and_nonneg _ w v).1]) Φ))
    fun x hx ↦ ?_
  have hnn (k : ℕ) : 0 ≤ x ⬝ᵥ (B k *ᵥ x) := by
    have heq : x ⬝ᵥ (B k *ᵥ x) = (∑ i : ι, x i * iteratedDerivWithin k (Φ i) (Set.Icc 0 1) 0) ^ 2 +
        (∑ i : ι, x i * iteratedDerivWithin k (Φ i) (Set.Icc 0 1) 1) ^ 2 := by
      simp only [B, dotProduct, Matrix.mulVec, galerkinMatrix_apply, boundaryDerivForm_def, sq,
        Finset.mul_sum, Finset.sum_mul, mul_add, add_mul, Finset.sum_add_distrib]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq]; positivity
  have hmat : galerkinMatrix F Φ = galerkinMatrix l2Bilin1D Φ + ∑ l ∈ s, wt l • B (ord l) := by
    ext i j; simp [B, galerkinMatrix_apply, hF, Matrix.sum_apply]
  rw [star_trivial, hmat, Matrix.add_mulVec, dotProduct_add, Matrix.sum_mulVec, dotProduct_sum]
  simp_rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact add_pos_of_pos_of_nonneg (by simpa using hM.dotProduct_mulVec_pos hx)
    (Finset.sum_nonneg fun l hl ↦ mul_nonneg (hwt l hl) (hnn (ord l)))
/-- Nonnegative boundary penalization preserves `PosDef` of Dirichlet and Neumann mass matrices. -/
theorem posDef_galerkinMatrix_penalizedB {ι : Type*} [Finite ι] {Φ : ι → ℝ → ℝ}
    (hM : (galerkinMatrix l2Bilin1D Φ).PosDef) (p : ℕ) {h : ℝ} (hh : 0 ≤ h)
    {ηb : ℕ → ℝ} (hη : ∀ l, 0 ≤ ηb l) :
    (galerkinMatrix (dirichletPenalizedB p h ηb) Φ).PosDef ∧
      (galerkinMatrix (neumannPenalizedB p h ηb) Φ).PosDef :=
  ⟨posDef_galerkinMatrix_penalized hM _ (fun l _ ↦ mul_nonneg (hη l) (pow_nonneg hh _))
      (fun l ↦ 2 * l) (dirichletPenalizedB_def p h ηb),
   posDef_galerkinMatrix_penalized hM _ (fun l _ ↦ mul_nonneg (hη l) (pow_nonneg hh _))
      (fun l ↦ 2 * l - 1) (neumannPenalizedB_def p h ηb)⟩
/-- Exact Kronecker factorization $M^{2D} = M^{1D}_x \otimes M^{1D}_y$ of the 2D mass matrix. -/
theorem galerkinMatrix_l2Bilin2D_igaBasis2D {ιx ιy : Type*} (bx : ιx → ℝ → ℝ) (by_ : ιy → ℝ → ℝ) :
    galerkinMatrix l2Bilin2D (igaBasis2D bx by_) =
      kroneckerMass2D (galerkinMatrix l2Bilin1D bx) (galerkinMatrix l2Bilin1D by_) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; rw [galerkinMatrix_apply, kroneckerMass2D_def, Matrix.kroneckerMap_apply,
    galerkinMatrix_apply, galerkinMatrix_apply, igaBasis2D_def, BSpline.tensorBasis_def]
  exact l2Bilin2D_mul (bx i₁) (by_ j₁) (bx i₂) (by_ j₂)
/-- Exact Kronecker factorization $K^{2D} = K_x \otimes M_y + M_x \otimes K_y$ in 2D. -/
theorem galerkinMatrix_energyBilin2D_igaBasis2D {ιx ιy : Type*}
    {bx : ιx → ℝ → ℝ} {by_ : ιy → ℝ → ℝ}
    (hbx : ∀ i k, IntervalIntegrable (fun x ↦ bx i x * bx k x) MeasureTheory.volume 0 1)
    (hdx : ∀ i k, IntervalIntegrable (fun x ↦ derivWithin (bx i) (Set.Icc 0 1) x *
      derivWithin (bx k) (Set.Icc 0 1) x) MeasureTheory.volume 0 1)
    (hby : ∀ j l, IntervalIntegrable (fun y ↦ by_ j y * by_ l y) MeasureTheory.volume 0 1)
    (hdy : ∀ j l, IntervalIntegrable (fun y ↦ derivWithin (by_ j) (Set.Icc 0 1) y *
      derivWithin (by_ l) (Set.Icc 0 1) y) MeasureTheory.volume 0 1) :
    galerkinMatrix energyBilin2D (igaBasis2D bx by_) =
      kroneckerStiffness2D (galerkinMatrix energyBilin1D bx) (galerkinMatrix l2Bilin1D bx)
        (galerkinMatrix energyBilin1D by_) (galerkinMatrix l2Bilin1D by_) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [galerkinMatrix_apply, kroneckerStiffness2D_def, Matrix.add_apply,
    Matrix.kroneckerMap_apply, igaBasis2D_def, BSpline.tensorBasis_def]
  exact energyBilin2D_mul (hbx i₁ i₂) (hdx i₁ i₂) (hby j₁ j₂) (hdy j₁ j₂)
/-- Exact 2D tensor-product generalized eigenpair $(\mu_x + \mu_y, u_x \otimes u_y)$. -/
theorem isGeneralizedEigenpair_kronecker2D {ιx ιy : Type*} [Fintype ιx] [Fintype ιy]
    {Mx Kx : Matrix ιx ιx ℝ} {My Ky : Matrix ιy ιy ℝ} {μx μy : ℝ} {ux : ιx → ℝ} {uy : ιy → ℝ}
    (hx : FiniteElement.IsGeneralizedEigenpair Mx Kx μx ux)
    (hy : FiniteElement.IsGeneralizedEigenpair My Ky μy uy) :
    FiniteElement.IsGeneralizedEigenpair (kroneckerMass2D Mx My)
      (kroneckerStiffness2D Kx Mx Ky My) (μx + μy) (outerVec2D ux uy) := by
  rw [FiniteElement.isGeneralizedEigenpair_iff] at hx hy ⊢; refine ⟨?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx.1; obtain ⟨j, hj⟩ := Function.ne_iff.mp hy.1
    exact Function.ne_iff.mpr ⟨(i, j), by simp [outerVec2D_apply, mul_ne_zero hi hj]⟩
  · rw [kroneckerStiffness2D_def, kroneckerMass2D_def, outerVec2D_def, Matrix.add_mulVec,
      Matrix.kronecker_mulVec_mul, Matrix.kronecker_mulVec_mul, Matrix.kronecker_mulVec_mul,
      hx.2, hy.2]; ext ij; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
/-- Exact 3D tensor-product generalized eigenpair
$(\mu_x + \mu_y + \mu_z, u_x \otimes u_y \otimes u_z)$. -/
theorem isGeneralizedEigenpair_kronecker3D {ιx ιy ιz : Type*}
    [Fintype ιx] [Fintype ιy] [Fintype ιz]
    {Mx Kx : Matrix ιx ιx ℝ} {My Ky : Matrix ιy ιy ℝ} {Mz Kz : Matrix ιz ιz ℝ}
    {μx μy μz : ℝ} {ux : ιx → ℝ} {uy : ιy → ℝ} {uz : ιz → ℝ}
    (hx : FiniteElement.IsGeneralizedEigenpair Mx Kx μx ux)
    (hy : FiniteElement.IsGeneralizedEigenpair My Ky μy uy)
    (hz : FiniteElement.IsGeneralizedEigenpair Mz Kz μz uz) :
    FiniteElement.IsGeneralizedEigenpair (kroneckerMass3D Mx My Mz)
      (kroneckerStiffness3D Kx Mx Ky My Kz Mz) (μx + μy + μz) (outerVec3D ux uy uz) := by
  have h3 := isGeneralizedEigenpair_kronecker2D (isGeneralizedEigenpair_kronecker2D hx hy) hz
  rwa [show kroneckerStiffness2D (kroneckerStiffness2D Kx Mx Ky My) (kroneckerMass2D Mx My) Kz Mz =
      kroneckerStiffness3D Kx Mx Ky My Kz Mz by
        rw [kroneckerStiffness2D_def, kroneckerStiffness2D_def, kroneckerMass2D_def,
          kroneckerStiffness3D_def, Matrix.add_kronecker],
    show kroneckerMass2D (kroneckerMass2D Mx My) Mz = kroneckerMass3D Mx My Mz by
      rw [kroneckerMass2D_def, kroneckerMass2D_def, kroneckerMass3D_def],
    show outerVec2D (outerVec2D ux uy) uz = outerVec3D ux uy uz by
      ext ijk; simp [outerVec2D_apply, outerVec3D_apply]] at h3

/-! ### 4. Spectral Error and Condition-Number Reduction Identities -/

/-- Positivity characterization $0 < e_\lambda \iff \lambda < \lambda^h$ for $\lambda > 0$. -/
theorem relativeEigenvalueError_pos_iff {lamH lamExact : ℝ} (hlam : 0 < lamExact) :
    0 < relativeEigenvalueError lamH lamExact ↔ lamExact < lamH := by
  rw [relativeEigenvalueError_def, div_pos_iff_of_pos_right hlam, sub_pos]
/-- Factorization $\rho = (\lambda_{\max} / \tilde\lambda_{\max}) \cdot
(\tilde\lambda_{\min} / \lambda_{\min})$ of the condition-number reduction ratio. -/
theorem conditionReductionRatio_spectralConditionRatio {lMin lMax ltMin ltMax : ℝ}
    (hlMin : lMin ≠ 0) (hltMin : ltMin ≠ 0) (hltMax : ltMax ≠ 0) :
    conditionReductionRatio (spectralConditionRatio lMin lMax)
      (spectralConditionRatio ltMin ltMax) = (lMax / ltMax) * (ltMin / lMin) := by
  rw [conditionReductionRatio_def, spectralConditionRatio_def, spectralConditionRatio_def,
    div_eq_iff (div_ne_zero hltMax hltMin)]; field_simp [hlMin, hltMin, hltMax]
/-- Reciprocal-ratio identity $\varrho = 100 (1 - \rho^{-1})$ when $\gamma, \tilde\gamma \ne 0$. -/
theorem conditionReductionPercent_eq_inv_ratio {gam gamTilde : ℝ}
    (hgam : gam ≠ 0) (hgamTilde : gamTilde ≠ 0) :
    conditionReductionPercent gam gamTilde =
      100 * (1 - (conditionReductionRatio gam gamTilde)⁻¹) := by
  rw [conditionReductionPercent_def, conditionReductionRatio_def,
    show (gam / gamTilde)⁻¹ = gamTilde / gam by
      rw [inv_eq_iff_eq_inv]; field_simp [hgam, hgamTilde, div_ne_zero hgam hgamTilde],
    sub_div, div_self hgam]

end Papers.arxiv_2010_08159
