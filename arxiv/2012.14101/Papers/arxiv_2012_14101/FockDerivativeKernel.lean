module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Chakraborty, "Understanding Partial
   PT symmetry as Weighted Composition Conjugation in Reproducing Kernel Hilbert Space :An
   application to non-hermitian Bose-Hubbard type Hamiltonian in Fock space", arXiv:2012.14101,
   https://arxiv.org/abs/2012.14101, DOI: https://doi.org/10.1007/s10773-021-04946-2. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FockSpace.MultiPartialDeriv
public import PaperLib.Analysis.FockSpace.ProductFock

/-!
# Derivative Reproducing Kernels and Separable RKHS Structure on Fock Space

This module formalizes the reproducing kernel Hilbert space structure and derivative reproducing
kernels on the one-variable and multivariate Segal–Bargmann / Fock spaces
$\mathcal{F}^2(\mathbb{C})$ and $\mathcal{F}^2(\mathbb{C}^n)$:

1. **Multivariate Segal–Bargmann / Fock space as a separable RKHS**: equips
   `Complex.BargmannFockSpace` and `Complex.MultiBargmannFockSpace` with `SeparableSpace` and
   `RKHS` instances, and establishes the unit-parameter planar Gaussian density formula and
   product-measure inner product identity.
2. **Derivative reproducing kernels**: defines `fockDerivKernel n m ζ` representing
   $K_\zeta^{[m]}(u) = \prod_{j=1}^n u_j^{m_j} e^{u_j \overline{\zeta_j}}$ in
   `Complex.MultiBargmannFockSpace 1 n`, proves the exact mixed-partial reproducing identity
   `⟪fockDerivKernel n m ζ, ψ⟫_ℂ = Complex.multiPartialDeriv m ψ ζ`, identifies the zero-order
   kernel with `RKHS.kerFun`, and proves density of the span of point-evaluation kernels.

## Main declarations

- `Papers.arxiv_2012_14101.toReal_gaussianPlanarDensity_one`,
  `Papers.arxiv_2012_14101.instSeparableSpaceBargmannFock`,
  `Papers.arxiv_2012_14101.instSeparableSpaceMultiBargmannFock`,
  `Papers.arxiv_2012_14101.exists_norm_choose_le_multiBargmannFock`,
  `Papers.arxiv_2012_14101.instRKHSMultiBargmannFock`,
  `Papers.arxiv_2012_14101.inner_multiBargmannFock_eq_integral_mul_conj_one`
- `Papers.arxiv_2012_14101.fockDerivKernel`,
  `Papers.arxiv_2012_14101.fockDerivKernel_def`,
  `Papers.arxiv_2012_14101.fockDerivKernel_apply`,
  `Papers.arxiv_2012_14101.inner_fockDerivKernel_left`,
  `Papers.arxiv_2012_14101.inner_fockDerivKernel_right`,
  `Papers.arxiv_2012_14101.integral_mul_conj_fockDerivKernel`,
  `Papers.arxiv_2012_14101.fockDerivKernel_zero_eq_kerFun`,
  `Papers.arxiv_2012_14101.topologicalClosure_span_fockDerivKernel_zero`

## Source correspondence

From Arindam Chakraborty, *Understanding Partial $\mathcal{PT}$ symmetry as Weighted Composition
Conjugation in Reproducing Kernel Hilbert Space: An application to Non-hermitian Bose-Hubbard Type
Hamiltonian in Fock space*, `arXiv:2012.14101v1`
(`hilbert_romp.tex`):

- Section 1, Definition 1 and eq. (1) (lines 23–30):
  `Papers.arxiv_2012_14101.toReal_gaussianPlanarDensity_one`,
  `Papers.arxiv_2012_14101.instSeparableSpaceBargmannFock`,
  `Papers.arxiv_2012_14101.instSeparableSpaceMultiBargmannFock`,
  `Papers.arxiv_2012_14101.instRKHSMultiBargmannFock`,
  `Papers.arxiv_2012_14101.inner_multiBargmannFock_eq_integral_mul_conj_one`.
- Section 2, Definition 3 and eqs. (11)–(12) (lines 81–87):
  `Papers.arxiv_2012_14101.fockDerivKernel`,
  `Papers.arxiv_2012_14101.fockDerivKernel_def`,
  `Papers.arxiv_2012_14101.fockDerivKernel_apply`,
  `Papers.arxiv_2012_14101.inner_fockDerivKernel_left`,
  `Papers.arxiv_2012_14101.inner_fockDerivKernel_right`,
  `Papers.arxiv_2012_14101.integral_mul_conj_fockDerivKernel`,
  `Papers.arxiv_2012_14101.fockDerivKernel_zero_eq_kerFun`,
  `Papers.arxiv_2012_14101.topologicalClosure_span_fockDerivKernel_zero`.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2012_14101

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace Complex
open scoped Real ENNReal ComplexConjugate

private local instance instFactZeroLtOne : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-! ### 1. Separable RKHS Structure and Gaussian Integral Identities -/

private lemma separableSpace_of_hilbertBasis {ι H : Type*} [Countable ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) : SeparableSpace H := by
  rw [← TopologicalSpace.isSeparable_univ_iff]
  have hcl : closure (Submodule.span ℂ (Set.range b) : Set H) = Set.univ := by
    rw [← Submodule.topologicalClosure_coe, b.dense_span]; rfl
  rw [← hcl]
  exact ((Set.countable_range b).isSeparable.span (R := ℂ)).closure

/-- Real value `(1 / π) * exp (-‖u‖ ^ 2)` of the unit planar Gaussian density on `ℂ`. -/
theorem toReal_gaussianPlanarDensity_one (u : ℂ) :
    (gaussianPlanarDensity 1 u).toReal = (1 / Real.pi) * Real.exp (-‖u‖ ^ 2) := by
  simpa using toReal_gaussianPlanarDensity zero_le_one u

/-- Separability of `BargmannFockSpace α` (`α > 0`) via its countable monomial Hilbert basis. -/
scoped instance instSeparableSpaceBargmannFock (α : ℝ) [Fact (0 < α)] :
    SeparableSpace (BargmannFockSpace α) :=
  separableSpace_of_hilbertBasis (fockMonomialBasis α)

private lemma iteratedDeriv_exp_mul_const (c : ℂ) (k : ℕ) (w : ℂ) :
    iteratedDeriv k (fun u : ℂ ↦ Complex.exp (u * c)) w = c ^ k * Complex.exp (w * c) := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, funext ih]
    have hd : HasDerivAt (fun u : ℂ ↦ c ^ k * Complex.exp (u * c))
        (c ^ k * (Complex.exp (w * c) * c)) w := by
      simpa only [id_eq, one_mul] using
        (((hasDerivAt_id w).mul_const c).cexp).const_mul (c ^ k)
    rw [hd.deriv]; ring

private lemma iteratedDeriv_exp_mul_const_zero (c : ℂ) (k : ℕ) :
    iteratedDeriv k (fun w : ℂ ↦ Complex.exp (w * c)) 0 = c ^ k := by
  simp [iteratedDeriv_exp_mul_const]

private lemma memLp_prod_exp_gaussianPiMeasure {α : ℝ} (hα : 0 < α) {n : ℕ} (z : Fin n → ℂ) :
    MemLp (fun u : Fin n → ℂ ↦ ∏ j : Fin n, Complex.exp ((α : ℂ) * conj (z j) * u j))
      2 (gaussianPiMeasure α n) := by
  let U : (Fin n → ℂ) → ℂ :=
    fun u ↦ ∏ j : Fin n, Complex.exp (u j * ((α : ℂ) * conj (z j)))
  have hU_eq :
      (fun u : Fin n → ℂ ↦ ∏ j : Fin n, Complex.exp ((α : ℂ) * conj (z j) * u j)) = U := by
    ext u; exact Finset.prod_congr rfl fun j _ ↦ by ring_nf
  rw [hU_eq]
  have hU_diff : Differentiable ℂ U := by
    dsimp [U]; fun_prop
  refine memLp_gaussianPiMeasure_of_holomorphicTaylorCoeff_bound hα hU_diff (M := 1)
    (r := α * ∑ j : Fin n, ‖z j‖) fun β ↦ ?_
  have hpd := congr_fun (multiPartialDeriv_prod β
    (g := fun j (w : ℂ) ↦ Complex.exp (w * ((α : ℂ) * conj (z j)))) (fun _ ↦ by fun_prop)) 0
  have hcoeff := multiPartialDeriv_zero_eq_factorial_mul_holomorphicTaylorCoeff hU_diff β
  have hnorm_eq : (∏ j, (β j).factorial : ℝ) * ‖holomorphicTaylorCoeff U 0 β‖ =
      ‖multiPartialDeriv β U 0‖ := by
    rw [hcoeff, norm_mul, norm_prod]
    congr 1; exact (Finset.prod_congr rfl fun j _ ↦ Complex.norm_natCast _).symm
  rw [hnorm_eq, show U = _ from rfl, hpd]
  simp only [Pi.zero_apply, iteratedDeriv_exp_mul_const_zero, norm_prod, norm_pow, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hα.le, RCLike.norm_conj, one_mul]
  calc (∏ x : Fin n, (α * ‖z x‖) ^ β x)
      ≤ ∏ x : Fin n, (α * ∑ j : Fin n, ‖z j‖) ^ β x := by
        gcongr with x _
        exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ x)
    _ = (α * ∑ j : Fin n, ‖z j‖) ^ ∑ j : Fin n, β j := Finset.prod_pow_eq_pow_sum _ _ _

/-- Locally uniform `L²`-to-pointwise evaluation bound on `MultiBargmannFockSpace α n`
(`α > 0`). -/
theorem exists_norm_choose_le_multiBargmannFock {α : ℝ} [hα : Fact (0 < α)] {n : ℕ}
    (z : Fin n → ℂ) :
    ∃ C : ℝ, ∀ f : MultiBargmannFockSpace α n,
      ‖(f : ↥(multiBargmannFockSubmodule α n)).2.choose z‖ ≤ C * ‖f‖ := by
  have hpos : 0 < α := hα.out
  let K : MultiBargmannFockSpace α n := MultiBargmannFockSpace.ofEntire
    (f := fun u : Fin n → ℂ ↦ ∏ j : Fin n, Complex.exp ((α : ℂ) * conj (z j) * u j))
    (by fun_prop) (memLp_prod_exp_gaussianPiMeasure hpos z)
  refine ⟨‖K‖, fun f ↦ ?_⟩
  have hrep : ⟪K, f⟫_ℂ = f z := by
    have hparseval := (multiFockMonomialBasis α n).hasSum_inner_mul_inner K f
    have htaylor := hasSum_multiPartialDeriv_zero f.differentiable z
    refine hparseval.unique (htaylor.congr_fun fun β ↦ ?_)
    rw [congrFun coe_multiFockMonomialBasis β, ← inner_conj_symm K,
      K.inner_multiFockMonomial_left β, f.inner_multiFockMonomial_left β]
    have hK_coe : (K : (Fin n → ℂ) → ℂ) =
        fun u : Fin n → ℂ ↦ ∏ j : Fin n, Complex.exp (u j * ((α : ℂ) * conj (z j))) := by
      rw [MultiBargmannFockSpace.coe_ofEntire]
      ext u; exact Finset.prod_congr rfl fun j _ ↦ by ring_nf
    have hK_pd :
        (∏ j, (β j).factorial : ℂ) * holomorphicTaylorCoeff (K : (Fin n → ℂ) → ℂ) 0 β =
          ∏ j, ((α : ℂ) * conj (z j)) ^ β j := by
      rw [← multiPartialDeriv_zero_eq_factorial_mul_holomorphicTaylorCoeff K.differentiable β,
        hK_coe]
      have hp := congr_fun (multiPartialDeriv_prod β
        (g := fun j (w : ℂ) ↦ Complex.exp (w * ((α : ℂ) * conj (z j)))) (fun _ ↦ by fun_prop)) 0
      simpa [iteratedDeriv_exp_mul_const_zero] using hp
    have hf_pd := multiPartialDeriv_zero_eq_factorial_mul_holomorphicTaylorCoeff f.differentiable β
    rw [hK_pd, ← hf_pd]
    have hsqrt_sq : (((Real.sqrt (α ^ (∑ j, β j) * (∏ j, (β j).factorial : ℝ)) : ℝ) : ℂ) *
        ((Real.sqrt (α ^ (∑ j, β j) * (∏ j, (β j).factorial : ℝ)) : ℝ) : ℂ)) =
        (α : ℂ) ^ (∑ j, β j) * (∏ j, (β j).factorial : ℂ) := by
      have hsq : Real.sqrt (α ^ (∑ j, β j) * (∏ j, (β j).factorial : ℝ)) *
          Real.sqrt (α ^ (∑ j, β j) * (∏ j, (β j).factorial : ℝ)) =
          α ^ (∑ j, β j) * (∏ j, (β j).factorial : ℝ) := Real.mul_self_sqrt (by positivity)
      have hc := congrArg Complex.ofReal hsq
      push_cast at hc
      simpa using hc
    have hα_ne : (α : ℂ) ^ (∑ j, β j) ≠ 0 :=
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hpos.ne')
    have hfac_ne : (∏ j, ((β j).factorial : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp only [map_div₀, map_prod, map_pow, map_mul, Complex.conj_ofReal, RCLike.conj_conj,
      mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [div_mul_div_comm, hsqrt_sq]
    field_simp [hα_ne, hfac_ne]
  change ‖f z‖ ≤ ‖K‖ * ‖f‖
  calc ‖f z‖ = ‖⟪K, f⟫_ℂ‖ := by rw [hrep]
    _ ≤ ‖K‖ * ‖f‖ := norm_inner_le_norm K f

/-- Separability of `MultiBargmannFockSpace α n` (`α > 0`) via its countable monomial basis. -/
scoped instance instSeparableSpaceMultiBargmannFock (α : ℝ) [Fact (0 < α)] (n : ℕ) :
    SeparableSpace (MultiBargmannFockSpace α n) :=
  separableSpace_of_hilbertBasis (multiFockMonomialBasis α n)

/-- Reproducing kernel Hilbert space structure on `MultiBargmannFockSpace α n` (`α > 0`), whose
continuous evaluation coercion agrees definitionally with `MultiBargmannFockSpace.instFunLike`. -/
scoped instance instRKHSMultiBargmannFock (α : ℝ) [Fact (0 < α)] (n : ℕ) :
    RKHS ℂ (MultiBargmannFockSpace α n) (Fin n → ℂ) ℂ where
  coeCLM := ContinuousLinearMap.pi fun z ↦ LinearMap.mkContinuousOfExistsBound
    { toFun := fun f ↦ (f : ↥(multiBargmannFockSubmodule α n)).2.choose z
      map_add' := fun f g ↦ MultiBargmannFockSpace.add_apply f g z
      map_smul' := fun c f ↦ MultiBargmannFockSpace.smul_apply c f z }
    (exists_norm_choose_le_multiBargmannFock z)
  coeCLM_injective := DFunLike.coe_injective

/-- Inner product on `MultiBargmannFockSpace 1 n` expressed as the product Gaussian integral
`∫ ζ, ψ ζ * conj (φ ζ) ∂gaussianPiMeasure 1 n`. -/
theorem inner_multiBargmannFock_eq_integral_mul_conj_one {n : ℕ}
    (φ ψ : MultiBargmannFockSpace 1 n) :
    ⟪φ, ψ⟫_ℂ = ∫ ζ : Fin n → ℂ, ψ ζ * conj (φ ζ) ∂gaussianPiMeasure 1 n := by
  rw [MultiBargmannFockSpace.inner_eq_integral]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)

/-! ### 2. Derivative Reproducing Kernels $K_{\{\zeta_j\}}^{[m_j]}$ -/

private lemma iteratedDeriv_pow_mul_exp_zero (m b : ℕ) (c : ℂ) :
    iteratedDeriv b (fun w : ℂ ↦ w ^ m * Complex.exp (w * c)) 0 =
      if m ≤ b then (b.choose m : ℂ) * (m.factorial : ℂ) * c ^ (b - m) else 0 := by
  have hmul := iteratedDeriv_mul (x := (0 : ℂ)) (n := b)
    (f := fun w : ℂ ↦ w ^ m) (g := fun w : ℂ ↦ Complex.exp (w * c))
    ((Differentiable.contDiff (by fun_prop)).contDiffAt)
    ((Differentiable.contDiff (by fun_prop)).contDiffAt)
  change iteratedDeriv b ((fun w : ℂ ↦ w ^ m) * (fun w : ℂ ↦ Complex.exp (w * c))) 0 = _
  rw [hmul]
  simp_rw [iteratedDeriv_fun_pow_zero, iteratedDeriv_exp_mul_const_zero]
  by_cases hmb : m ≤ b
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmb h), Finset.sum_eq_single m]
    · simp
    · intro i _ him
      simp [him]
    · intro hm_not
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmb)) hm_not
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmb)]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have him : i ≠ m := by
      have hilt : i < b + 1 := Finset.mem_range.mp hi
      omega
    simp [him]

private lemma memLp_fockDerivKernelFun (n : ℕ) (m : Fin n → ℕ) (ζ : Fin n → ℂ) :
    MemLp (fun u : Fin n → ℂ ↦ ∏ j : Fin n, u j ^ m j * Complex.exp (u j * conj (ζ j)))
      2 (gaussianPiMeasure 1 n) := by
  let U : (Fin n → ℂ) → ℂ :=
    fun u ↦ ∏ j : Fin n, u j ^ m j * Complex.exp (u j * conj (ζ j))
  have hU_diff : Differentiable ℂ U := by dsimp [U]; fun_prop
  let R : ℝ := 1 + ∑ j : Fin n, ‖ζ j‖
  have hR_ge : 1 ≤ R := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  refine memLp_gaussianPiMeasure_of_holomorphicTaylorCoeff_bound zero_lt_one hU_diff
    (M := ∏ j : Fin n, ((m j).factorial : ℝ)) (r := 2 * R) fun β ↦ ?_
  have hpd := congr_fun (multiPartialDeriv_prod β
    (g := fun j (w : ℂ) ↦ w ^ m j * Complex.exp (w * conj (ζ j))) (fun _ ↦ by fun_prop)) 0
  have hcoeff := multiPartialDeriv_zero_eq_factorial_mul_holomorphicTaylorCoeff hU_diff β
  have hnorm_eq : (∏ j, (β j).factorial : ℝ) * ‖holomorphicTaylorCoeff U 0 β‖ =
      ‖multiPartialDeriv β U 0‖ := by
    rw [hcoeff, norm_mul, norm_prod]
    congr 1; exact (Finset.prod_congr rfl fun j _ ↦ Complex.norm_natCast _).symm
  rw [hnorm_eq, show U = _ from rfl, hpd, norm_prod]
  have hfactor : ∀ j : Fin n,
      ‖iteratedDeriv (β j) (fun w : ℂ ↦ w ^ m j * Complex.exp (w * conj (ζ j))) 0‖ ≤
        ((m j).factorial : ℝ) * (2 * R) ^ β j := fun j ↦ by
    rw [iteratedDeriv_pow_mul_exp_zero]
    split_ifs with hmb
    · rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, norm_pow,
        RCLike.norm_conj]
      have hch : ((β j).choose (m j) : ℝ) ≤ 2 ^ β j := by
        exact_mod_cast Nat.choose_le_two_pow (β j) (m j)
      have hζR : ‖ζ j‖ ≤ R := by
        dsimp [R]
        linarith [Finset.single_le_sum (f := fun k : Fin n ↦ ‖ζ k‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)]
      have hpow : ‖ζ j‖ ^ (β j - m j) ≤ R ^ β j :=
        (pow_le_pow_left₀ (norm_nonneg _) hζR _).trans
          (pow_le_pow_right₀ hR_ge (Nat.sub_le _ _))
      calc ((β j).choose (m j) : ℝ) * ((m j).factorial : ℝ) * ‖ζ j‖ ^ (β j - m j)
          = ((m j).factorial : ℝ) * (((β j).choose (m j) : ℝ) * ‖ζ j‖ ^ (β j - m j)) := by ring
        _ ≤ ((m j).factorial : ℝ) * (2 ^ β j * R ^ β j) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hch hpow (by positivity) (by positivity)) (by positivity)
        _ = ((m j).factorial : ℝ) * (2 * R) ^ β j := by rw [mul_pow]
    · rw [norm_zero]; positivity
  calc (∏ j : Fin n,
          ‖iteratedDeriv (β j) (fun w : ℂ ↦ w ^ m j * Complex.exp (w * conj (ζ j))) 0‖)
      ≤ ∏ j : Fin n, ((m j).factorial : ℝ) * (2 * R) ^ β j := by
        gcongr with j _
        exact hfactor j
    _ = (∏ j : Fin n, ((m j).factorial : ℝ)) * (2 * R) ^ ∑ j : Fin n, β j := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- The multivariate derivative reproducing kernel
$K_\zeta^{[m]}(u) = \prod_{j=1}^n u_j^{m_j} \exp(u_j \overline{\zeta_j})$ in
`MultiBargmannFockSpace 1 n`. -/
def fockDerivKernel (n : ℕ) (m : Fin n → ℕ) (ζ : Fin n → ℂ) : MultiBargmannFockSpace 1 n :=
  MultiBargmannFockSpace.ofEntire
    (f := fun u : Fin n → ℂ ↦ ∏ j : Fin n, u j ^ m j * Complex.exp (u j * conj (ζ j)))
    (by fun_prop) (memLp_fockDerivKernelFun n m ζ)

/-- Definitional characterization of `fockDerivKernel` via pointwise evaluation. -/
theorem fockDerivKernel_def (n : ℕ) (m : Fin n → ℕ) (ζ : Fin n → ℂ) :
    (fockDerivKernel n m ζ : (Fin n → ℂ) → ℂ) =
      fun u ↦ ∏ j : Fin n, u j ^ m j * Complex.exp (u j * conj (ζ j)) := by
  rw [fockDerivKernel, MultiBargmannFockSpace.coe_ofEntire]

/-- Pointwise evaluation of `fockDerivKernel`:
`fockDerivKernel n m ζ u = ∏ j, u j ^ m j * exp (u j * conj (ζ j))`. -/
@[simp, grind =] theorem fockDerivKernel_apply (n : ℕ) (m : Fin n → ℕ) (ζ u : Fin n → ℂ) :
    fockDerivKernel n m ζ u =
      ∏ j : Fin n, u j ^ m j * Complex.exp (u j * conj (ζ j)) := by
  rw [fockDerivKernel, MultiBargmannFockSpace.ofEntire_apply]

private lemma multiPartialDeriv_fockDerivKernel_zero (n : ℕ) (m β : Fin n → ℕ) (ζ : Fin n → ℂ) :
    multiPartialDeriv β (fockDerivKernel n m ζ : (Fin n → ℂ) → ℂ) 0 =
      if m ≤ β then
        ∏ j : Fin n,
          ((β j).choose (m j) : ℂ) * ((m j).factorial : ℂ) * conj (ζ j) ^ (β j - m j)
      else 0 := by
  rw [fockDerivKernel_def]
  have hpd := congr_fun (multiPartialDeriv_prod β
    (g := fun j (w : ℂ) ↦ w ^ m j * Complex.exp (w * conj (ζ j))) (fun _ ↦ by fun_prop)) 0
  rw [hpd]
  simp_rw [Pi.zero_apply, iteratedDeriv_pow_mul_exp_zero]
  by_cases hmb : m ≤ β
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmb h)]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hmb j) h)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmb)]
    have hex : ∃ j : Fin n, ¬ m j ≤ β j := by
      by_contra hall; push Not at hall; exact hmb hall
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j)
      (by rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)])

/-- Derivative reproducing formula (Mathlib sesquilinear convention, conjugate-linear on the left):
`⟪fockDerivKernel n m ζ, ψ⟫_ℂ = multiPartialDeriv m ψ ζ`. -/
@[simp, grind =] theorem inner_fockDerivKernel_left (n : ℕ) (m : Fin n → ℕ) (ζ : Fin n → ℂ)
    (ψ : MultiBargmannFockSpace 1 n) :
    ⟪fockDerivKernel n m ζ, ψ⟫_ℂ = multiPartialDeriv m ψ ζ := by
  have hparseval :=
    (multiFockMonomialBasis 1 n).hasSum_inner_mul_inner (fockDerivKernel n m ζ) ψ
  have hinj : Function.Injective (fun k : Fin n → ℕ ↦ m + k) := fun k₁ k₂ h ↦ by
    ext j; exact Nat.add_left_cancel (congr_fun h j)
  have hzero : ∀ β : Fin n → ℕ, β ∉ Set.range (fun k : Fin n → ℕ ↦ m + k) →
      ⟪fockDerivKernel n m ζ, multiFockMonomialBasis 1 n β⟫_ℂ *
        ⟪multiFockMonomialBasis 1 n β, ψ⟫_ℂ = 0 := by
    intro β hβ
    have hnotle : ¬ m ≤ β := fun hle ↦
      hβ ⟨β - m, funext fun j ↦ Nat.add_sub_of_le (hle j)⟩
    rw [congrFun coe_multiFockMonomialBasis β, ← inner_conj_symm (fockDerivKernel n m ζ),
      (fockDerivKernel n m ζ).inner_multiFockMonomial_left β,
      ← multiPartialDeriv_zero_eq_factorial_mul_holomorphicTaylorCoeff
        (fockDerivKernel n m ζ).differentiable β,
      multiPartialDeriv_fockDerivKernel_zero n m β ζ,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnotle), zero_div, map_zero, zero_mul]
  rw [← hinj.hasSum_iff hzero] at hparseval
  have htaylor :=
    hasSum_multiPartialDeriv_zero (differentiable_multiPartialDeriv m ψ.differentiable) ζ
  refine hparseval.unique (htaylor.congr_fun fun k ↦ ?_)
  dsimp only [Function.comp_def]
  have hmle : m ≤ m + k := fun j ↦ Nat.le_add_right (m j) (k j)
  rw [congrFun coe_multiFockMonomialBasis (m + k), ← inner_conj_symm (fockDerivKernel n m ζ),
    (fockDerivKernel n m ζ).inner_multiFockMonomial_left (m + k),
    ψ.inner_multiFockMonomial_left (m + k),
    ← multiPartialDeriv_zero_eq_factorial_mul_holomorphicTaylorCoeff
      (fockDerivKernel n m ζ).differentiable (m + k),
    ← multiPartialDeriv_zero_eq_factorial_mul_holomorphicTaylorCoeff ψ.differentiable (m + k),
    multiPartialDeriv_fockDerivKernel_zero n m (m + k) ζ,
    ite_eq_left_iff.mpr (fun h ↦ absurd hmle h), show m + k = k + m from add_comm m k,
    multiPartialDeriv_add_index k m ψ.differentiable]
  have hchoose_fac : ∀ j : Fin n,
      (((k + m) j).choose (m j) : ℂ) * ((m j).factorial : ℂ) * ((k j).factorial : ℂ) =
        (((k + m) j).factorial : ℂ) := fun j ↦ by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (m j) (k j))
    simpa [Pi.add_apply, Nat.add_sub_cancel_right, mul_assoc] using
      congrArg (Nat.cast : ℕ → ℂ) hnat
  have hsub : ∀ j : Fin n, (k + m) j - m j = k j := fun j ↦ Nat.add_sub_cancel_right (k j) (m j)
  have hfac_pos : (0 : ℝ) < (∏ j, ((k + m) j).factorial : ℝ) :=
    Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hsqrt_sq :
      (((Real.sqrt (1 ^ (∑ j, (k + m) j) * (∏ j, ((k + m) j).factorial : ℝ)) : ℝ) : ℂ) *
        ((Real.sqrt (1 ^ (∑ j, (k + m) j) * (∏ j, ((k + m) j).factorial : ℝ)) : ℝ) : ℂ)) =
        (∏ j, ((k + m) j).factorial : ℂ) := by
    have hsq : Real.sqrt (1 ^ (∑ j, (k + m) j) * (∏ j, ((k + m) j).factorial : ℝ)) *
        Real.sqrt (1 ^ (∑ j, (k + m) j) * (∏ j, ((k + m) j).factorial : ℝ)) =
        (∏ j, ((k + m) j).factorial : ℝ) := by
      rw [one_pow, one_mul, Real.mul_self_sqrt hfac_pos.le]
    have hc := congrArg Complex.ofReal hsq
    push_cast at hc
    exact hc
  have hkm_ne : (∏ j : Fin n, (((k + m) j).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk_ne : (∏ j : Fin n, ((k j).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [hsub, map_div₀, map_prod, map_mul, map_pow, Complex.conj_natCast, Complex.conj_ofReal,
    RCLike.conj_conj, Finset.prod_mul_distrib]
  rw [div_mul_div_comm, hsqrt_sq]
  have hprod_id : (∏ x : Fin n, (((k + m) x).choose (m x) : ℂ)) *
      (∏ x : Fin n, ((m x).factorial : ℂ)) * (∏ x : Fin n, ((k x).factorial : ℂ)) =
      ∏ x : Fin n, (((k + m) x).factorial : ℂ) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ hchoose_fac j
  field_simp [hkm_ne, hk_ne]
  linear_combination
    (multiPartialDeriv k (multiPartialDeriv m ψ) 0 * ∏ x : Fin n, ζ x ^ k x) * hprod_id

/-- Derivative reproducing formula with the kernel in the right inner-product slot:
`⟪ψ, fockDerivKernel n m ζ⟫_ℂ = conj (multiPartialDeriv m ψ ζ)`. -/
theorem inner_fockDerivKernel_right (n : ℕ) (m : Fin n → ℕ) (ζ : Fin n → ℂ)
    (ψ : MultiBargmannFockSpace 1 n) :
    ⟪ψ, fockDerivKernel n m ζ⟫_ℂ = conj (multiPartialDeriv m ψ ζ) := by
  rw [← inner_conj_symm, inner_fockDerivKernel_left]

/-- Integral form of the derivative reproducing property on `MultiBargmannFockSpace 1 n`:
`∫ u, ψ u * conj (fockDerivKernel n m ζ u) ∂gaussianPiMeasure 1 n = multiPartialDeriv m ψ ζ`. -/
theorem integral_mul_conj_fockDerivKernel (n : ℕ) (m : Fin n → ℕ) (ζ : Fin n → ℂ)
    (ψ : MultiBargmannFockSpace 1 n) :
    (∫ u : Fin n → ℂ, ψ u * conj (fockDerivKernel n m ζ u) ∂gaussianPiMeasure 1 n) =
      multiPartialDeriv m ψ ζ := by
  rw [← inner_multiBargmannFock_eq_integral_mul_conj_one, inner_fockDerivKernel_left]

/-- The zero-order derivative reproducing kernel `fockDerivKernel n 0 ζ` coincides with the
canonical RKHS evaluation kernel `RKHS.kerFun (MultiBargmannFockSpace 1 n) ζ 1`. -/
theorem fockDerivKernel_zero_eq_kerFun (n : ℕ) (ζ : Fin n → ℂ) :
    fockDerivKernel n 0 ζ = RKHS.kerFun (MultiBargmannFockSpace 1 n) ζ 1 :=
  ext_inner_right ℂ fun ψ ↦ by
    rw [inner_fockDerivKernel_left, multiPartialDeriv_zero, RKHS.kerFun_inner]
    simp only [RCLike.inner_apply, map_one, mul_one]
    rfl

/-- Linear combinations of point-evaluation reproducing kernels `fockDerivKernel n 0 ζ` are dense
in `MultiBargmannFockSpace 1 n`. -/
theorem topologicalClosure_span_fockDerivKernel_zero (n : ℕ) :
    (Submodule.span ℂ (Set.range (fockDerivKernel n 0))).topologicalClosure = ⊤ := by
  have hsub : {RKHS.kerFun (MultiBargmannFockSpace 1 n) x v | (x) (v)} ⊆
      (Submodule.span ℂ (Set.range (fockDerivKernel n 0)) :
        Set (MultiBargmannFockSpace 1 n)) := by
    rintro _ ⟨ζ, v, rfl⟩
    have hv : RKHS.kerFun (MultiBargmannFockSpace 1 n) ζ v = v • fockDerivKernel n 0 ζ := by
      rw [fockDerivKernel_zero_eq_kerFun, ← ContinuousLinearMap.map_smul, smul_eq_mul, mul_one]
    rw [hv]
    exact Submodule.smul_mem _ v (Submodule.subset_span ⟨ζ, rfl⟩)
  refine top_unique ?_
  rw [← RKHS.kerFun_dense (H := MultiBargmannFockSpace 1 n)]
  exact Submodule.topologicalClosure_mono (Submodule.span_le.mpr hsub)

end Papers.arxiv_2012_14101
