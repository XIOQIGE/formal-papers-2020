module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Caudrelier, Matteo Stoppato, Benoît
   Vicedo, "On the Zakharov–Mikhailov action: $$4\hbox {d}$$ Chern–Simons origin and covariant
   Poisson algebra of the Lax connection", arXiv:2012.04431, https://arxiv.org/abs/2012.04431,
   DOI: https://doi.org/10.1007/s11005-021-01425-x. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_04431.MultisymplecticForm
public import Papers.arxiv_2012_04431.RMatrixAlgebra
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tensorial Covariant $r$-Matrix Algebra, Covariant Hamiltonian, and Hamilton Flatness

This module completes Section 3 (Sections 3.3–3.5) of Caudrelier, Stoppato, and Vicedo under
standard Lean axioms:

1. **Tensorial covariant $r$-matrix Poisson algebra** (`\eqref{Lax cov PB}`):
   $$\{\!|\mathcal{L}_1(z), \mathcal{L}_2(w)|\!\}
     = [r_{12}(z - w), \mathcal{L}_1(z) + \mathcal{L}_2(w)].$$
2. **Covariant Hamiltonian $H_{\mathrm{ZM}}$ and iterated residue formula** (`\eqref{Ham ZM}`):
   Legendre identity
   $$H_{\mathrm{ZM}} = -L_{\mathrm{ZM}}
     + \sum_{m=1}^{N_1} \mathrm{Tr}(\phi_m^{-1} \partial_\eta \phi_m U_m^{(0)})\,d\eta \wedge d\xi
     - \sum_{n=1}^{N_2} \mathrm{Tr}(\psi_n^{-1} \partial_\xi \psi_n V_n^{(0)})\,d\eta \wedge d\xi
     = \sum_{m=1}^{N_1} \sum_{n=1}^{N_2} \mathrm{Tr}\Big(\frac{U_m V_n}{a_m - b_n}\Big)\,
       d\eta \wedge d\xi$$
   and iterated complex residue representation in terms of $\mathcal{L}(z) \wedge \mathcal{L}(w)$.
3. **Flatness of $\mathcal{L}(z)$ as a covariant Hamilton equation**
   (`\eqref{covariant_Hamilton}`–`\eqref{cpb_comp}`):
   $$d\mathcal{L}(z) = \{\!|h_{\mathrm{ZM}}, \mathcal{L}(z)|\!\}\,d\eta \wedge d\xi
     \iff d\mathcal{L}(z) + \mathcal{L}(z) \wedge \mathcal{L}(z) = 0,$$
   and equivalence with the Zakharov–Mikhailov defect equations.
4. **Non-degenerate $GL_2(\mathbb{C})$ solution witness** (`exists_nontrivial_gl2_lax_solution`):
   an explicit smooth $GL_2(\mathbb{C})$ configuration with non-commuting dressed residues
   $[U_1, V_1] \neq 0$ satisfying the defect equations, zero-curvature equation, and covariant
   Hamilton equation.

## Main declarations

- `Papers.«arxiv-2012.04431».laxFormEval`,
  `Papers.«arxiv-2012.04431».laxCovariantPoissonBracket`,
  `Papers.«arxiv-2012.04431».laxCovariantPoissonBracket_eq_rMatrix`.
- `Papers.«arxiv-2012.04431».covariantHamiltonianDensityForm`,
  `Papers.«arxiv-2012.04431».covariantHamiltonianZM`,
  `Papers.«arxiv-2012.04431».covariantHamiltonianZM_eq_legendre`,
  `Papers.«arxiv-2012.04431».covariantHamiltonianZM_eq_iteratedResidue`.
- `Papers.«arxiv-2012.04431».covariantPoissonBracketHamForm`,
  `Papers.«arxiv-2012.04431».vertInteriorProd_laxHamVectorField_hamDensity`,
  `Papers.«arxiv-2012.04431».covariantPoissonBracket_ham_lax_eq_neg_wedge`,
  `Papers.«arxiv-2012.04431».covariantHamilton_eq_iff_zeroCurvature`,
  `Papers.«arxiv-2012.04431».covariantHamilton_eq_iff_defectEquations`,
  `Papers.«arxiv-2012.04431».exists_nontrivial_gl2_lax_solution`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Elementwise TensorProduct

namespace Papers.arxiv_2012_04431

attribute [local instance]
  instNormedAddCommGroupBicomplexFiber
  instSeminormedAddCommGroupBicomplexFiber
  instNormedSpaceBicomplexFiber

/-! ### 1. Tensorial Covariant $r$-Matrix Poisson Algebra -/

section TensorialCovariantPB

/-- Evaluation $\mathcal{L}(z)(v) = \mathcal{L}_\eta(z)\,d\eta(v) + \mathcal{L}_\xi(z)\,d\xi(v)$
of the gauge-fixed ($U_0 = V_0 = 0$) Zakharov–Shabat Lax 1-form on a worldsheet tangent vector
$v \in T_x\Sigma$. -/
def laxFormEval {N N₁ N₂ : ℕ} (a : Fin N₁ → ℂ) (b : Fin N₂ → ℂ)
    (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (z : ℂ) (cfg : FieldConfig N N₁ N₂) (v : Worldsheet) :
    Matrix (Fin N) (Fin N) ℂ :=
  horizDEta ![v] • laxEta 0 b (dressedV V₀_orb cfg.2) z +
    horizDXi ![v] • laxXi 0 a (dressedU U₀_orb cfg.1) z

/-- Definitional unfolding of `laxFormEval`. -/
theorem laxFormEval_def {N N₁ N₂ : ℕ} (a : Fin N₁ → ℂ) (b : Fin N₂ → ℂ)
    (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (z : ℂ) (cfg : FieldConfig N N₁ N₂) (v : Worldsheet) :
    laxFormEval a b U₀_orb V₀_orb z cfg v =
      horizDEta ![v] • laxEta 0 b (dressedV V₀_orb cfg.2) z +
        horizDXi ![v] • laxXi 0 a (dressedU U₀_orb cfg.1) z :=
  rfl

/-- Tensorial covariant Poisson bracket (`\eqref{Lax cov PB}`):
$$\{\!|\mathcal{L}_1(z), \mathcal{L}_2(w)|\!\}
  = \sum_{i,j,k,l=1}^N \{\!|\mathcal{L}_{ij}(z), \mathcal{L}_{kl}(w)|\!\} \, E_{ij} \otimes E_{kl}$$
evaluated on a worldsheet tangent vector $v \in T_x\Sigma$. -/
def laxCovariantPoissonBracket {N N₁ N₂ : ℕ} (a : Fin N₁ → ℂ) (b : Fin N₂ → ℂ)
    (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (z w : ℂ) (x : Worldsheet) (cfg : FieldConfig N N₁ N₂) (v : Worldsheet) :
    Matrix (Fin N) (Fin N) ℂ ⊗[ℂ] Matrix (Fin N) (Fin N) ℂ :=
  ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
    (covariantPoissonBracket (laxHamVectorField a b i j z)
      (laxEntryForm a b U₀_orb V₀_orb k l w) x (fieldConfigToMatrix cfg) ![] ![v]) •
      (Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] Matrix.single k l (1 : ℂ))

/-- **Covariant $r$-matrix algebra of the Zakharov–Shabat Lax connection** (Section 3.3):
$$\{\!|\mathcal{L}_1(z), \mathcal{L}_2(w)|\!\}
  = [r_{12}(z - w), \mathcal{L}_1(z) + \mathcal{L}_2(w)],$$
where $r_{12}(z) = -P_{12}/z$ (`rationalRMatrix N z`). -/
theorem laxCovariantPoissonBracket_eq_rMatrix {N N₁ N₂ : ℕ} (a : Fin N₁ → ℂ) (b : Fin N₂ → ℂ)
    (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    {z w : ℂ} (hzw : z ≠ w)
    (hza : ∀ m : Fin N₁, z ≠ a m) (hwa : ∀ m : Fin N₁, w ≠ a m)
    (hzb : ∀ n : Fin N₂, z ≠ b n) (hwb : ∀ n : Fin N₂, w ≠ b n)
    (x : Worldsheet) (cfg : FieldConfig N N₁ N₂) (v : Worldsheet) :
    laxCovariantPoissonBracket a b U₀_orb V₀_orb z w x cfg v =
      rationalRMatrix N (z - w) *
          (matLeg1 (laxFormEval a b U₀_orb V₀_orb z cfg v) +
           matLeg2 (laxFormEval a b U₀_orb V₀_orb w cfg v)) -
        (matLeg1 (laxFormEval a b U₀_orb V₀_orb z cfg v) +
         matLeg2 (laxFormEval a b U₀_orb V₀_orb w cfg v)) *
          rationalRMatrix N (z - w) := by
  have hcoord (i j k l : Fin N) :
      covariantPoissonBracket (laxHamVectorField a b i j z)
          (laxEntryForm a b U₀_orb V₀_orb k l w) x (fieldConfigToMatrix cfg) ![] ![v] =
        (∑ m : Fin N₁, (((z - a m) * (w - a m))⁻¹ * horizDXi ![v]) *
          ((if j = k then dressedU U₀_orb cfg.1 m i l else 0) -
           (if i = l then dressedU U₀_orb cfg.1 m k j else 0))) +
        (∑ n : Fin N₂, (((z - b n) * (w - b n))⁻¹ * horizDEta ![v]) *
          ((if j = k then dressedV V₀_orb cfg.2 n i l else 0) -
           (if i = l then dressedV V₀_orb cfg.2 n k j else 0))) := by
    rw [covariantPoissonBracket_laxEntry a b U₀_orb V₀_orb i j k l hza hwa hzb hwb]
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun m _ ↦ by ring
    · refine Finset.sum_congr rfl fun n _ ↦ by ring
  have hsum_U :
      (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        (∑ m : Fin N₁, (((z - a m) * (w - a m))⁻¹ * horizDXi ![v]) *
          ((if j = k then dressedU U₀_orb cfg.1 m i l else 0) -
           (if i = l then dressedU U₀_orb cfg.1 m k j else 0))) •
          (Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] Matrix.single k l (1 : ℂ))) =
      horizDXi ![v] •
        (rationalRMatrix N (z - w) *
            (matLeg1 (laxXi 0 a (dressedU U₀_orb cfg.1) z) +
             matLeg2 (laxXi 0 a (dressedU U₀_orb cfg.1) w)) -
          (matLeg1 (laxXi 0 a (dressedU U₀_orb cfg.1) z) +
           matLeg2 (laxXi 0 a (dressedU U₀_orb cfg.1) w)) *
            rationalRMatrix N (z - w)) := by
    have hswap :
        (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
          (∑ m : Fin N₁, (((z - a m) * (w - a m))⁻¹ * horizDXi ![v]) *
            ((if j = k then dressedU U₀_orb cfg.1 m i l else 0) -
             (if i = l then dressedU U₀_orb cfg.1 m k j else 0))) •
            (Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] Matrix.single k l (1 : ℂ))) =
        horizDXi ![v] •
          ∑ m : Fin N₁, ((z - a m) * (w - a m))⁻¹ •
            (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
              ((if j = k then dressedU U₀_orb cfg.1 m i l else 0) -
               (if i = l then dressedU U₀_orb cfg.1 m k j else 0)) •
                (Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] Matrix.single k l (1 : ℂ))) := by
      simp_rw [Finset.sum_smul, mul_smul, smul_comm _ (horizDXi ![v]), ← Finset.smul_sum]
      congr 1
      have hcomm1 :
          (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, ∑ m : Fin N₁,
            ((z - a m) * (w - a m))⁻¹ •
              ((if j = k then dressedU U₀_orb cfg.1 m i l else 0) -
               (if i = l then dressedU U₀_orb cfg.1 m k j else 0)) •
                (Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] Matrix.single k l (1 : ℂ))) =
          ∑ m : Fin N₁, ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
            ((z - a m) * (w - a m))⁻¹ •
              ((if j = k then dressedU U₀_orb cfg.1 m i l else 0) -
               (if i = l then dressedU U₀_orb cfg.1 m k j else 0)) •
                (Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] Matrix.single k l (1 : ℂ)) := by
        simp_rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Fin N₁)))]
      rw [hcomm1]
      exact Finset.sum_congr rfl fun m _ ↦ by simp_rw [← Finset.smul_sum]
    rw [hswap]
    congr 1
    simp_rw [sum_kronecker_eq_commutator_matLeg1_permTensor]
    exact laxXi_rMatrix_bracket a (dressedU U₀_orb cfg.1) hzw hza hwa
  have hsum_V :
      (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        (∑ n : Fin N₂, (((z - b n) * (w - b n))⁻¹ * horizDEta ![v]) *
          ((if j = k then dressedV V₀_orb cfg.2 n i l else 0) -
           (if i = l then dressedV V₀_orb cfg.2 n k j else 0))) •
          (Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] Matrix.single k l (1 : ℂ))) =
      horizDEta ![v] •
        (rationalRMatrix N (z - w) *
            (matLeg1 (laxEta 0 b (dressedV V₀_orb cfg.2) z) +
             matLeg2 (laxEta 0 b (dressedV V₀_orb cfg.2) w)) -
          (matLeg1 (laxEta 0 b (dressedV V₀_orb cfg.2) z) +
           matLeg2 (laxEta 0 b (dressedV V₀_orb cfg.2) w)) *
            rationalRMatrix N (z - w)) := by
    have hswap :
        (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
          (∑ n : Fin N₂, (((z - b n) * (w - b n))⁻¹ * horizDEta ![v]) *
            ((if j = k then dressedV V₀_orb cfg.2 n i l else 0) -
             (if i = l then dressedV V₀_orb cfg.2 n k j else 0))) •
            (Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] Matrix.single k l (1 : ℂ))) =
        horizDEta ![v] •
          ∑ n : Fin N₂, ((z - b n) * (w - b n))⁻¹ •
            (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
              ((if j = k then dressedV V₀_orb cfg.2 n i l else 0) -
               (if i = l then dressedV V₀_orb cfg.2 n k j else 0)) •
                (Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] Matrix.single k l (1 : ℂ))) := by
      simp_rw [Finset.sum_smul, mul_smul, smul_comm _ (horizDEta ![v]), ← Finset.smul_sum]
      congr 1
      have hcomm1 :
          (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, ∑ n : Fin N₂,
            ((z - b n) * (w - b n))⁻¹ •
              ((if j = k then dressedV V₀_orb cfg.2 n i l else 0) -
               (if i = l then dressedV V₀_orb cfg.2 n k j else 0)) •
                (Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] Matrix.single k l (1 : ℂ))) =
          ∑ n : Fin N₂, ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
            ((z - b n) * (w - b n))⁻¹ •
              ((if j = k then dressedV V₀_orb cfg.2 n i l else 0) -
               (if i = l then dressedV V₀_orb cfg.2 n k j else 0)) •
                (Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] Matrix.single k l (1 : ℂ)) := by
        simp_rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Fin N₂)))]
      rw [hcomm1]
      exact Finset.sum_congr rfl fun n _ ↦ by simp_rw [← Finset.smul_sum]
    rw [hswap]
    congr 1
    simp_rw [sum_kronecker_eq_commutator_matLeg1_permTensor]
    exact laxEta_rMatrix_bracket b (dressedV V₀_orb cfg.2) hzw hzb hwb
  simp only [laxCovariantPoissonBracket, hcoord, add_smul, Finset.sum_add_distrib,
    hsum_U, hsum_V, laxFormEval, matLeg1_add, matLeg2_add, matLeg1_smul, matLeg2_smul]
  simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub, smul_add, mul_add, add_mul]
  abel

end TensorialCovariantPB

/-! ### 2. Covariant Hamiltonian, Legendre Identity, and Iterated Residue -/

section CovariantHamiltonian

/-- Covariant Hamiltonian density $h_{\mathrm{ZM}}$ viewed as a horizontal 0-form (`(0, 0)`-form
in the variational bicomplex). -/
def covariantHamiltonianDensityForm {N N₁ N₂ : ℕ} (a : Fin N₁ → ℂ) (b : Fin N₂ → ℂ)
    (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ) :
    BicomplexForm N N₁ N₂ 0 0 :=
  fun _ u ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (VertTangent N N₁ N₂) (Fin 0)
    (ContinuousAlternatingMap.constOfIsEmpty ℝ Worldsheet (Fin 0)
      (hamiltonianDensityZM a b
        (fun m ↦ vertDressedU U₀_orb u m) (fun n ↦ vertDressedV V₀_orb u n)))

@[simp, grind =]
theorem covariantHamiltonianDensityForm_fieldConfig_apply {N N₁ N₂ : ℕ}
    (a : Fin N₁ → ℂ) (b : Fin N₂ → ℂ)
    (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (x : Worldsheet) (cfg : FieldConfig N N₁ N₂) :
    covariantHamiltonianDensityForm a b U₀_orb V₀_orb x (fieldConfigToMatrix cfg) ![] ![] =
      hamiltonianDensityZM a b (dressedU U₀_orb cfg.1) (dressedV V₀_orb cfg.2) := by
  simp only [covariantHamiltonianDensityForm, ContinuousAlternatingMap.constOfIsEmpty_apply,
    vertDressedU_fieldConfig, vertDressedV_fieldConfig]

/-- Covariant Hamiltonian 2-form $H_{\mathrm{ZM}} = h_{\mathrm{ZM}}\,d\eta \wedge d\xi$
(`(0, 2)`-form in the variational bicomplex, `\eqref{Ham ZM}`). -/
def covariantHamiltonianZM {N N₁ N₂ : ℕ} (a : Fin N₁ → ℂ) (b : Fin N₂ → ℂ)
    (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ) :
    BicomplexForm N N₁ N₂ 0 2 :=
  fun _ u ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (VertTangent N N₁ N₂) (Fin 0)
    (hamiltonianDensityZM a b (fun m ↦ vertDressedU U₀_orb u m) (fun n ↦ vertDressedV V₀_orb u n) •
      horizDEtaWedgeDXi)

/-- **Covariant Legendre transformation identity** (`\eqref{Ham ZM}`, first equality):
$$H_{\mathrm{ZM}} = -L_{\mathrm{ZM}}
  + \sum_{m=1}^{N_1} \mathrm{Tr}(\phi_m^{-1} \partial_\eta \phi_m U_m^{(0)})\,d\eta \wedge d\xi
  - \sum_{n=1}^{N_2} \mathrm{Tr}(\psi_n^{-1} \partial_\xi \psi_n V_n^{(0)})\,d\eta \wedge d\xi.$$ -/
theorem covariantHamiltonianZM_eq_legendre {N N₁ N₂ : ℕ} (a : Fin N₁ → ℂ) (b : Fin N₂ → ℂ)
    (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (Φ : Worldsheet → Fin N₁ → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (Ψ : Worldsheet → Fin N₂ → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (x : Worldsheet) :
    covariantHamiltonianZM a b U₀_orb V₀_orb x (fieldConfigToMatrix (Φ x, Ψ x)) ![] =
      -lagrangianZM a b U₀_orb V₀_orb Φ Ψ x +
        (∑ m : Fin N₁,
          Matrix.trace ((Φ x m)⁻¹.1 * partialEta (fun y ↦ (Φ y m).1) x * U₀_orb m)) •
          horizDEtaWedgeDXi -
        (∑ n : Fin N₂,
          Matrix.trace ((Ψ x n)⁻¹.1 * partialXi (fun y ↦ (Ψ y n).1) x * V₀_orb n)) •
          horizDEtaWedgeDXi := by
  ext v
  simp only [covariantHamiltonianZM, ContinuousAlternatingMap.constOfIsEmpty_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply,
    lagrangianZM_def, lagrangianDensityZM_def, hamiltonianDensityZM_def,
    vertDressedU_fieldConfig, vertDressedV_fieldConfig, smul_eq_mul,
    Matrix.trace_sub, Matrix.trace_sum, Matrix.trace_smul]
  ring

/-- **Iterated complex residue representation of $H_{\mathrm{ZM}}$** (`\eqref{Ham ZM}`, second
equality):
$$H_{\mathrm{ZM}} = \sum_{m=1}^{N_1} \sum_{n=1}^{N_2}
  \mathrm{res}_{z=a_m} \mathrm{res}_{w=b_n}
  \frac{\mathrm{Tr}(\mathcal{L}(z) \wedge \mathcal{L}(w))}{w - z}.$$ -/
theorem covariantHamiltonianZM_eq_iteratedResidue {N N₁ N₂ : ℕ}
    {a : Fin N₁ → ℂ} {b : Fin N₂ → ℂ}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ (m : Fin N₁) (n : Fin N₂), a m ≠ b n)
    (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (x : Worldsheet) (cfg : FieldConfig N N₁ N₂) :
    covariantHamiltonianZM a b U₀_orb V₀_orb x (fieldConfigToMatrix cfg) ![] =
      (∑ m : Fin N₁, ∑ n : Fin N₂,
        TauCeti.Contour.residue
          (fun z ↦ TauCeti.Contour.residue
            (fun w ↦ (w - z)⁻¹ *
              Matrix.trace (laxEta 0 b (dressedV V₀_orb cfg.2) z *
                laxXi 0 a (dressedU U₀_orb cfg.1) w -
              laxXi 0 a (dressedU U₀_orb cfg.1) z *
                laxEta 0 b (dressedV V₀_orb cfg.2) w))
            (b n))
          (a m)) • horizDEtaWedgeDXi := by
  rw [iteratedResidue_hamiltonianKernel_eq ha hb hab]
  simp only [covariantHamiltonianZM, ContinuousAlternatingMap.constOfIsEmpty_apply,
    vertDressedU_fieldConfig, vertDressedV_fieldConfig]

end CovariantHamiltonian

/-! ### 3. Flatness of the Lax Connection as a Covariant Hamilton Equation -/

section CovariantHamiltonEquation

private lemma fderiv_sum_apply' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {f : ι → E → ℂ} {x : E}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (v : E) :
    fderiv ℝ (fun y ↦ ∑ i ∈ s, f i y) x v = ∑ i ∈ s, fderiv ℝ (f i) x v := by
  rw [fderiv_fun_sum hf, sum_apply]

/-- Covariant Poisson bracket $\{ \! | H, G | \! \} = X_G \lrcorner \delta H$ between a
Hamiltonian horizontal 0-form $H$ (`(0, 0)`-form, such as $h_{\mathrm{ZM}}$) and a Hamiltonian
horizontal 1-form $G$ (`(0, 1)`-form with Hamiltonian vector field $X_G$), matching
`\eqref{cpb_comp}`. -/
def covariantPoissonBracketHamForm {N N₁ N₂ : ℕ}
    (H : BicomplexForm N N₁ N₂ 0 0)
    (X_G : VertTangent N N₁ N₂ → VertTangent N N₁ N₂) :
    BicomplexForm N N₁ N₂ 0 0 :=
  vertInteriorProd X_G (vertDeriv H)

/-- Matrix-valued covariant Poisson bracket $\{ \! | h_{\mathrm{ZM}}, \mathcal{L}(z) | \! \}
= \sum_{i,j=1}^N \{ \! | h_{\mathrm{ZM}}, \mathcal{L}_{ij}(z) | \! \} \, E_{ij}$
(`\eqref{cpb_comp}`). -/
def covariantPoissonBracketHamLax {N N₁ N₂ : ℕ} (a : Fin N₁ → ℂ) (b : Fin N₂ → ℂ)
    (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (z : ℂ) (x : Worldsheet) (cfg : FieldConfig N N₁ N₂) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦
    covariantPoissonBracketHamForm (covariantHamiltonianDensityForm a b U₀_orb V₀_orb)
      (laxHamVectorField a b i j z) x (fieldConfigToMatrix cfg) ![] ![]

/-- **Contraction of $X_{ij}(z)$ with $\delta h_{\mathrm{ZM}}$** (Section 3.5, eq. after
`\eqref{cpb_comp}`):
$$X_{ij}(z) \lrcorner \delta h_{\mathrm{ZM}}
  = \sum_{m=1}^{N_1} \sum_{n=1}^{N_2} \frac{[U_m, V_n]_{ij}}{(z - a_m)(z - b_n)}.$$ -/
theorem vertInteriorProd_laxHamVectorField_hamDensity {N N₁ N₂ : ℕ}
    {a : Fin N₁ → ℂ} {b : Fin N₂ → ℂ}
    (hab : ∀ (m : Fin N₁) (n : Fin N₂), a m ≠ b n)
    (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (i j : Fin N) {z : ℂ}
    (hza : ∀ m : Fin N₁, z ≠ a m) (hzb : ∀ n : Fin N₂, z ≠ b n)
    (x : Worldsheet) (cfg : FieldConfig N N₁ N₂) :
    covariantPoissonBracketHamForm (covariantHamiltonianDensityForm a b U₀_orb V₀_orb)
        (laxHamVectorField a b i j z) x (fieldConfigToMatrix cfg) ![] ![] =
      ∑ m : Fin N₁, ∑ n : Fin N₂, ((z - a m) * (z - b n))⁻¹ *
        (dressedU U₀_orb cfg.1 m * dressedV V₀_orb cfg.2 n -
         dressedV V₀_orb cfg.2 n * dressedU U₀_orb cfg.1 m) i j := by
  let u₀ := fieldConfigToMatrix cfg
  let projM (m : Fin N₁) : VertTangent N N₁ N₂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N₁ ↦ Matrix (Fin N) (Fin N) ℂ) m).comp
      (ContinuousLinearMap.fst ℝ (Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
        (Fin N₂ → Matrix (Fin N) (Fin N) ℂ))
  let projN (n : Fin N₂) : VertTangent N N₁ N₂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N₂ ↦ Matrix (Fin N) (Fin N) ℂ) n).comp
      (ContinuousLinearMap.snd ℝ (Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
        (Fin N₂ → Matrix (Fin N) (Fin N) ℂ))
  have hU_diff (m : Fin N₁) : DifferentiableAt ℝ (fun u ↦ vertDressedU U₀_orb u m) u₀ := by
    change DifferentiableAt ℝ ((fun M' ↦ matrixAdjointOrbit M' (U₀_orb m)) ∘ projM m) u₀
    exact (differentiableAt_matrixAdjointOrbit (cfg.1 m) (U₀_orb m)).comp u₀
      (projM m).differentiableAt
  have hV_diff (n : Fin N₂) : DifferentiableAt ℝ (fun u ↦ vertDressedV V₀_orb u n) u₀ := by
    change DifferentiableAt ℝ ((fun M' ↦ matrixAdjointOrbit M' (V₀_orb n)) ∘ projN n) u₀
    exact (differentiableAt_matrixAdjointOrbit (cfg.2 n) (V₀_orb n)).comp u₀
      (projN n).differentiableAt
  have hterm_diff (m : Fin N₁) (n : Fin N₂) :
      DifferentiableAt ℝ (fun u ↦
        (a m - b n)⁻¹ * Matrix.trace (vertDressedU U₀_orb u m * vertDressedV V₀_orb u n)) u₀ :=
    ((matrixTraceRCLM.differentiableAt.comp u₀
      (differentiableAt_matrix_mul (hU_diff m) (hV_diff n)))).const_mul _
  have hterm_m_diff (m : Fin N₁) :
      DifferentiableAt ℝ (fun u ↦ ∑ n : Fin N₂,
        (a m - b n)⁻¹ * Matrix.trace (vertDressedU U₀_orb u m * vertDressedV V₀_orb u n)) u₀ :=
    DifferentiableAt.fun_sum fun n _ ↦ hterm_diff m n
  have hfn :
      (fun u ↦ covariantHamiltonianDensityForm a b U₀_orb V₀_orb x u ![] ![]) =
      fun u ↦ ∑ m : Fin N₁, ∑ n : Fin N₂,
        (a m - b n)⁻¹ * Matrix.trace (vertDressedU U₀_orb u m * vertDressedV V₀_orb u n) := by
    ext u
    simp [covariantHamiltonianDensityForm, hamiltonianDensityZM_def]
  have hev :
      covariantPoissonBracketHamForm (covariantHamiltonianDensityForm a b U₀_orb V₀_orb)
          (laxHamVectorField a b i j z) x u₀ ![] ![] =
      fderiv ℝ (fun u ↦ covariantHamiltonianDensityForm a b U₀_orb V₀_orb x u ![] ![]) u₀
        (laxHamVectorField a b i j z u₀) := by
    have hd : DifferentiableAt ℝ
        (fun u ↦ covariantHamiltonianDensityForm a b U₀_orb V₀_orb x u ![] ![]) u₀ := by
      rw [hfn]
      exact DifferentiableAt.fun_sum fun m _ ↦ hterm_m_diff m
    have hc :
        (fun u ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ Worldsheet (Fin 0)
          (hamiltonianDensityZM a b
            (fun m ↦ vertDressedU U₀_orb u m) (fun n ↦ vertDressedV V₀_orb u n))) =
        (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ Worldsheet ℂ
          (Fin 0)).toContinuousLinearMap ∘
          fun u ↦ covariantHamiltonianDensityForm a b U₀_orb V₀_orb x u ![] ![] := rfl
    have hdiff_form : DifferentiableAt ℝ
        (fun u ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ Worldsheet (Fin 0)
          (hamiltonianDensityZM a b
            (fun m ↦ vertDressedU U₀_orb u m) (fun n ↦ vertDressedV V₀_orb u n))) u₀ := by
      rw [hc]
      exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ Worldsheet ℂ
        (Fin 0)).toContinuousLinearMap.differentiableAt.comp u₀ hd
    have hev_f := ((ContinuousAlternatingMap.apply ℝ Worldsheet ℂ ![]).hasFDerivAt.comp u₀
      hdiff_form.hasFDerivAt).fderiv
    rw [covariantPoissonBracketHamForm, vertInteriorProd_apply, vertDeriv_apply]
    erw [extDeriv_constOfIsEmpty]
    exact (DFunLike.congr_fun hev_f (laxHamVectorField a b i j z u₀)).symm
  rw [hev, hfn]
  erw [fderiv_sum_apply' Finset.univ (fun m _ ↦ hterm_m_diff m)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  erw [fderiv_sum_apply' Finset.univ (fun n _ ↦ hterm_diff m n)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hd_mn :
      fderiv ℝ (fun u ↦ (a m - b n)⁻¹ *
          Matrix.trace (vertDressedU U₀_orb u m * vertDressedV V₀_orb u n)) u₀
        (laxHamVectorField a b i j z u₀) =
      (a m - b n)⁻¹ *
        Matrix.trace (
          fderiv ℝ (fun u ↦ vertDressedU U₀_orb u m) u₀ (laxHamVectorField a b i j z u₀) *
            dressedV V₀_orb cfg.2 n +
          dressedU U₀_orb cfg.1 m *
            fderiv ℝ (fun u ↦ vertDressedV V₀_orb u n) u₀ (laxHamVectorField a b i j z u₀)) := by
    have hmul_d :
        fderiv ℝ (fun u ↦ vertDressedU U₀_orb u m * vertDressedV V₀_orb u n) u₀
          (laxHamVectorField a b i j z u₀) =
        vertDressedU U₀_orb u₀ m *
          fderiv ℝ (fun u ↦ vertDressedV V₀_orb u n) u₀ (laxHamVectorField a b i j z u₀) +
        fderiv ℝ (fun u ↦ vertDressedU U₀_orb u m) u₀ (laxHamVectorField a b i j z u₀) *
          vertDressedV V₀_orb u₀ n :=
      fderiv_matrix_mul_apply (hU_diff m) (hV_diff n) (laxHamVectorField a b i j z u₀)
    have htr_d := fderiv_matrix_trace_apply
      (differentiableAt_matrix_mul (hU_diff m) (hV_diff n)) (laxHamVectorField a b i j z u₀)
    have htr_diff : DifferentiableAt ℝ
        (fun u ↦ Matrix.trace (vertDressedU U₀_orb u m * vertDressedV V₀_orb u n)) u₀ :=
      matrixTraceRCLM.differentiableAt.comp u₀
        (differentiableAt_matrix_mul (hU_diff m) (hV_diff n))
    have hcm := (htr_diff.hasFDerivAt.const_mul (a m - b n)⁻¹).fderiv
    have hcm_app := DFunLike.congr_fun hcm (laxHamVectorField a b i j z u₀)
    change fderiv ℝ (fun u ↦ (a m - b n)⁻¹ *
        Matrix.trace (vertDressedU U₀_orb u m * vertDressedV V₀_orb u n)) u₀
        (laxHamVectorField a b i j z u₀) = _
    erw [hcm_app, smul_apply, smul_eq_mul, htr_d, hmul_d]
    simp only [u₀, vertDressedU_fieldConfig, vertDressedV_fieldConfig, add_comm]
  have hdU_entry (k l : Fin N) :
      fderiv ℝ (fun u ↦ vertDressedU U₀_orb u m) u₀ (laxHamVectorField a b i j z u₀) k l =
        (z - a m)⁻¹ *
          ((if j = k then dressedU U₀_orb cfg.1 m i l else 0) -
           (if i = l then dressedU U₀_orb cfg.1 m k j else 0)) := by
    have hcomp := (((differentiableAt_matrixAdjointOrbit (cfg.1 m) (U₀_orb m)).hasFDerivAt.comp u₀
      (projM m).hasFDerivAt)).fderiv
    have hcomp_app := DFunLike.congr_fun hcomp (laxHamVectorField a b i j z u₀)
    change fderiv ℝ (fun u ↦ vertDressedU U₀_orb u m) u₀ (laxHamVectorField a b i j z u₀) =
      fderiv ℝ (fun M' ↦ matrixAdjointOrbit M' (U₀_orb m)) (cfg.1 m).1
        ((z - a m)⁻¹ • matrixRowSwapVF i j (cfg.1 m).1) at hcomp_app
    have hlin :
        fderiv ℝ (fun M' ↦ matrixAdjointOrbit M' (U₀_orb m)) (cfg.1 m).1
          ((z - a m)⁻¹ • matrixRowSwapVF i j (cfg.1 m).1) =
        (z - a m)⁻¹ •
          fderiv ℝ (fun M' ↦ matrixAdjointOrbit M' (U₀_orb m)) (cfg.1 m).1
            (matrixRowSwapVF i j (cfg.1 m).1) := by
      rw [fderiv_matrixAdjointOrbit_apply, fderiv_matrixAdjointOrbit_apply,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    have hid2 := vertInteriorProd_adjointOrbit (cfg.1 m) (U₀_orb m) i j k l
    erw [ContinuousAlternatingMap.curryLeft_apply_apply, extDeriv_constOfIsEmpty] at hid2
    have hfd_ent :
        fderiv ℝ (fun M' ↦ matrixAdjointOrbit M' (U₀_orb m) k l) (cfg.1 m).1
          (matrixRowSwapVF i j (cfg.1 m).1) =
        fderiv ℝ (fun M' ↦ matrixAdjointOrbit M' (U₀_orb m)) (cfg.1 m).1
          (matrixRowSwapVF i j (cfg.1 m).1) k l :=
      fderiv_matrix_entry_apply
        (differentiableAt_matrixAdjointOrbit (cfg.1 m) (U₀_orb m)) k l
        (matrixRowSwapVF i j (cfg.1 m).1)
    rw [hcomp_app, hlin, Matrix.smul_apply, smul_eq_mul, ← hfd_ent]
    change fderiv ℝ (fun M' ↦ matrixAdjointOrbit M' (U₀_orb m) k l) (cfg.1 m).1
        (matrixRowSwapVF i j (cfg.1 m).1) =
      (if j = k then adjointOrbit (cfg.1 m) (U₀_orb m) i l else 0) -
        (if i = l then adjointOrbit (cfg.1 m) (U₀_orb m) k j else 0) at hid2
    rw [hid2, ← dressedU_apply (U₀_orb := U₀_orb) (φ := cfg.1) (m := m)]
  have hdV_entry (k l : Fin N) :
      fderiv ℝ (fun u ↦ vertDressedV V₀_orb u n) u₀ (laxHamVectorField a b i j z u₀) k l =
        (z - b n)⁻¹ *
          ((if j = k then dressedV V₀_orb cfg.2 n i l else 0) -
           (if i = l then dressedV V₀_orb cfg.2 n k j else 0)) := by
    have hcomp := (((differentiableAt_matrixAdjointOrbit (cfg.2 n) (V₀_orb n)).hasFDerivAt.comp u₀
      (projN n).hasFDerivAt)).fderiv
    have hcomp_app := DFunLike.congr_fun hcomp (laxHamVectorField a b i j z u₀)
    change fderiv ℝ (fun u ↦ vertDressedV V₀_orb u n) u₀ (laxHamVectorField a b i j z u₀) =
      fderiv ℝ (fun M' ↦ matrixAdjointOrbit M' (V₀_orb n)) (cfg.2 n).1
        ((z - b n)⁻¹ • matrixRowSwapVF i j (cfg.2 n).1) at hcomp_app
    have hlin :
        fderiv ℝ (fun M' ↦ matrixAdjointOrbit M' (V₀_orb n)) (cfg.2 n).1
          ((z - b n)⁻¹ • matrixRowSwapVF i j (cfg.2 n).1) =
        (z - b n)⁻¹ •
          fderiv ℝ (fun M' ↦ matrixAdjointOrbit M' (V₀_orb n)) (cfg.2 n).1
            (matrixRowSwapVF i j (cfg.2 n).1) := by
      rw [fderiv_matrixAdjointOrbit_apply, fderiv_matrixAdjointOrbit_apply,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    have hid2 := vertInteriorProd_adjointOrbit (cfg.2 n) (V₀_orb n) i j k l
    erw [ContinuousAlternatingMap.curryLeft_apply_apply, extDeriv_constOfIsEmpty] at hid2
    have hfd_ent :
        fderiv ℝ (fun M' ↦ matrixAdjointOrbit M' (V₀_orb n) k l) (cfg.2 n).1
          (matrixRowSwapVF i j (cfg.2 n).1) =
        fderiv ℝ (fun M' ↦ matrixAdjointOrbit M' (V₀_orb n)) (cfg.2 n).1
          (matrixRowSwapVF i j (cfg.2 n).1) k l :=
      fderiv_matrix_entry_apply
        (differentiableAt_matrixAdjointOrbit (cfg.2 n) (V₀_orb n)) k l
        (matrixRowSwapVF i j (cfg.2 n).1)
    rw [hcomp_app, hlin, Matrix.smul_apply, smul_eq_mul, ← hfd_ent]
    change fderiv ℝ (fun M' ↦ matrixAdjointOrbit M' (V₀_orb n) k l) (cfg.2 n).1
        (matrixRowSwapVF i j (cfg.2 n).1) =
      (if j = k then adjointOrbit (cfg.2 n) (V₀_orb n) i l else 0) -
        (if i = l then adjointOrbit (cfg.2 n) (V₀_orb n) k j else 0) at hid2
    rw [hid2, ← dressedV_apply (V₀_orb := V₀_orb) (ψ := cfg.2) (n := n)]
  have htrU :
      Matrix.trace (fderiv ℝ (fun u ↦ vertDressedU U₀_orb u m) u₀ (laxHamVectorField a b i j z u₀) *
        dressedV V₀_orb cfg.2 n) =
      (z - a m)⁻¹ *
        ((dressedU U₀_orb cfg.1 m * dressedV V₀_orb cfg.2 n) i j -
         (dressedV V₀_orb cfg.2 n * dressedU U₀_orb cfg.1 m) i j) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hdU_entry]
    simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm]
      have h1 :
          (∑ x_1 : Fin N, ∑ x_2 : Fin N,
            (z - a m)⁻¹ * (if j = x_2 then dressedU U₀_orb cfg.1 m i x_1 else 0) *
              dressedV V₀_orb cfg.2 n x_1 x_2) =
          ∑ x_1 : Fin N, (z - a m)⁻¹ * (dressedU U₀_orb cfg.1 m i x_1 *
            dressedV V₀_orb cfg.2 n x_1 j) := by
        refine Finset.sum_congr rfl fun x_1 _ ↦ ?_
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte, mul_assoc]
        · intro k _ hkj
          simp only [Ne.symm hkj, ↓reduceIte, mul_zero, zero_mul]
        · simp
      rw [h1, ← Finset.mul_sum]
    · rw [Finset.sum_comm]
      have h2 :
          (∑ x_1 : Fin N, ∑ x_2 : Fin N,
            (z - a m)⁻¹ * (if i = x_1 then dressedU U₀_orb cfg.1 m x_2 j else 0) *
              dressedV V₀_orb cfg.2 n x_1 x_2) =
          ∑ x_2 : Fin N, (z - a m)⁻¹ * (dressedV V₀_orb cfg.2 n i x_2 *
            dressedU U₀_orb cfg.1 m x_2 j) := by
        rw [Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun x_2 _ ↦ ?_
          simp only [↓reduceIte]
          ring
        · intro k _ hki
          exact Finset.sum_eq_zero fun x_2 _ ↦ by
            simp only [Ne.symm hki, ↓reduceIte, mul_zero, zero_mul]
        · simp
      rw [h2, ← Finset.mul_sum]
  have htrV :
      Matrix.trace (dressedU U₀_orb cfg.1 m *
        fderiv ℝ (fun u ↦ vertDressedV V₀_orb u n) u₀ (laxHamVectorField a b i j z u₀)) =
      (z - b n)⁻¹ *
        ((dressedV V₀_orb cfg.2 n * dressedU U₀_orb cfg.1 m) i j -
         (dressedU U₀_orb cfg.1 m * dressedV V₀_orb cfg.2 n) i j) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hdV_entry]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · have h1 :
          (∑ x_1 : Fin N, ∑ x_2 : Fin N,
            dressedU U₀_orb cfg.1 m x_1 x_2 *
              ((z - b n)⁻¹ * if j = x_2 then dressedV V₀_orb cfg.2 n i x_1 else 0)) =
          ∑ x_1 : Fin N, (z - b n)⁻¹ * (dressedV V₀_orb cfg.2 n i x_1 *
            dressedU U₀_orb cfg.1 m x_1 j) := by
        refine Finset.sum_congr rfl fun x_1 _ ↦ ?_
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte]
          ring
        · intro k _ hkj
          simp only [Ne.symm hkj, ↓reduceIte, mul_zero]
        · simp
      rw [h1, ← Finset.mul_sum]
    · have h2 :
          (∑ x_1 : Fin N, ∑ x_2 : Fin N,
            dressedU U₀_orb cfg.1 m x_1 x_2 *
              ((z - b n)⁻¹ * if i = x_1 then dressedV V₀_orb cfg.2 n x_2 j else 0)) =
          ∑ x_2 : Fin N, (z - b n)⁻¹ * (dressedU U₀_orb cfg.1 m i x_2 *
            dressedV V₀_orb cfg.2 n x_2 j) := by
        rw [Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun x_2 _ ↦ ?_
          simp only [↓reduceIte]
          ring
        · intro k _ hki
          exact Finset.sum_eq_zero fun x_2 _ ↦ by
            simp only [Ne.symm hki, ↓reduceIte, mul_zero]
        · simp
      rw [h2, ← Finset.mul_sum]
  erw [hd_mn]
  rw [Matrix.trace_add, htrU, htrV]
  have hpf := inv_sub_mul_sub_poles_eq (hab m n) (hza m) (hzb n)
  calc
    (a m - b n)⁻¹ *
        ((z - a m)⁻¹ *
            ((dressedU U₀_orb cfg.1 m * dressedV V₀_orb cfg.2 n) i j -
             (dressedV V₀_orb cfg.2 n * dressedU U₀_orb cfg.1 m) i j) +
         (z - b n)⁻¹ *
            ((dressedV V₀_orb cfg.2 n * dressedU U₀_orb cfg.1 m) i j -
             (dressedU U₀_orb cfg.1 m * dressedV V₀_orb cfg.2 n) i j))
        = (a m - b n)⁻¹ * ((z - a m)⁻¹ - (z - b n)⁻¹) *
            ((dressedU U₀_orb cfg.1 m * dressedV V₀_orb cfg.2 n) i j -
             (dressedV V₀_orb cfg.2 n * dressedU U₀_orb cfg.1 m) i j) := by ring
    _ = ((z - a m) * (z - b n))⁻¹ *
          (dressedU U₀_orb cfg.1 m * dressedV V₀_orb cfg.2 n -
           dressedV V₀_orb cfg.2 n * dressedU U₀_orb cfg.1 m) i j := by
          rw [hpf]
          simp [Matrix.sub_apply]

/-- **Covariant Hamilton bracket identity** (`\eqref{covariant_Hamilton}`):
$$\{\!|h_{\mathrm{ZM}}, \mathcal{L}(z)|\!\} \, d\eta \wedge d\xi
  = -\mathcal{L}(z) \wedge \mathcal{L}(z),$$
evaluated on $(\partial_\eta, \partial_\xi)$, where
$(\mathcal{L}(z) \wedge \mathcal{L}(z))(\partial_\eta, \partial_\xi)
= [\mathcal{L}_\eta(z), \mathcal{L}_\xi(z)]$. -/
theorem covariantPoissonBracket_ham_lax_eq_neg_wedge {N N₁ N₂ : ℕ}
    {a : Fin N₁ → ℂ} {b : Fin N₂ → ℂ}
    (hab : ∀ (m : Fin N₁) (n : Fin N₂), a m ≠ b n)
    (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    {z : ℂ} (hza : ∀ m : Fin N₁, z ≠ a m) (hzb : ∀ n : Fin N₂, z ≠ b n)
    (x : Worldsheet) (cfg : FieldConfig N N₁ N₂) :
    covariantPoissonBracketHamLax a b U₀_orb V₀_orb z x cfg =
      -(laxEta 0 b (dressedV V₀_orb cfg.2) z * laxXi 0 a (dressedU U₀_orb cfg.1) z -
        laxXi 0 a (dressedU U₀_orb cfg.1) z * laxEta 0 b (dressedV V₀_orb cfg.2) z) := by
  ext i j
  simp only [covariantPoissonBracketHamLax, Matrix.of_apply,
    vertInteriorProd_laxHamVectorField_hamDensity hab U₀_orb V₀_orb i j hza hzb,
    Matrix.neg_apply, Matrix.sub_apply]
  have hcomm :
      laxEta 0 b (dressedV V₀_orb cfg.2) z * laxXi 0 a (dressedU U₀_orb cfg.1) z -
        laxXi 0 a (dressedU U₀_orb cfg.1) z * laxEta 0 b (dressedV V₀_orb cfg.2) z =
      -∑ m : Fin N₁, ∑ n : Fin N₂, ((z - a m) * (z - b n))⁻¹ •
        (dressedU U₀_orb cfg.1 m * dressedV V₀_orb cfg.2 n -
         dressedV V₀_orb cfg.2 n * dressedU U₀_orb cfg.1 m) := by
    simp only [laxEta_zero_left, laxXi_zero_left, neg_mul_neg, Finset.sum_mul, Finset.mul_sum,
      Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    simp_rw [smul_smul]
    have h1 :
        (∑ m : Fin N₁, ∑ n : Fin N₂, ((z - a m)⁻¹ * (z - b n)⁻¹) •
          (dressedV V₀_orb cfg.2 n * dressedU U₀_orb cfg.1 m)) =
        ∑ m : Fin N₁, ∑ n : Fin N₂, ((z - a m) * (z - b n))⁻¹ •
          (dressedV V₀_orb cfg.2 n * dressedU U₀_orb cfg.1 m) := by
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← mul_inv]
    have h2 :
        (∑ n : Fin N₂, ∑ m : Fin N₁, ((z - b n)⁻¹ * (z - a m)⁻¹) •
          (dressedU U₀_orb cfg.1 m * dressedV V₀_orb cfg.2 n)) =
        ∑ m : Fin N₁, ∑ n : Fin N₂, ((z - a m) * (z - b n))⁻¹ •
          (dressedU U₀_orb cfg.1 m * dressedV V₀_orb cfg.2 n) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
      rw [mul_comm (z - b n)⁻¹ (z - a m)⁻¹, ← mul_inv]
    rw [h1, h2]
    calc
      (∑ m : Fin N₁, ∑ n : Fin N₂, ((z - a m) * (z - b n))⁻¹ •
            (dressedV V₀_orb cfg.2 n * dressedU U₀_orb cfg.1 m)) -
          ∑ m : Fin N₁, ∑ n : Fin N₂, ((z - a m) * (z - b n))⁻¹ •
            (dressedU U₀_orb cfg.1 m * dressedV V₀_orb cfg.2 n)
          = -((∑ m : Fin N₁, ∑ n : Fin N₂, ((z - a m) * (z - b n))⁻¹ •
              (dressedU U₀_orb cfg.1 m * dressedV V₀_orb cfg.2 n)) -
            ∑ m : Fin N₁, ∑ n : Fin N₂, ((z - a m) * (z - b n))⁻¹ •
              (dressedV V₀_orb cfg.2 n * dressedU U₀_orb cfg.1 m)) := by
            abel
      _ = -∑ m : Fin N₁, ∑ n : Fin N₂,
            (((z - a m) * (z - b n))⁻¹ • (dressedU U₀_orb cfg.1 m * dressedV V₀_orb cfg.2 n) -
             ((z - a m) * (z - b n))⁻¹ • (dressedV V₀_orb cfg.2 n * dressedU U₀_orb cfg.1 m)) := by
            congr 1
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [← Finset.sum_sub_distrib]
  rw [show -((laxEta 0 b (dressedV V₀_orb cfg.2) z * laxXi 0 a (dressedU U₀_orb cfg.1) z) i j -
      (laxXi 0 a (dressedU U₀_orb cfg.1) z * laxEta 0 b (dressedV V₀_orb cfg.2) z) i j) =
    (-(laxEta 0 b (dressedV V₀_orb cfg.2) z * laxXi 0 a (dressedU U₀_orb cfg.1) z -
      laxXi 0 a (dressedU U₀_orb cfg.1) z * laxEta 0 b (dressedV V₀_orb cfg.2) z)) i j by rfl]
  rw [hcomm]
  simp [Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- **Flatness of $\mathcal{L}(z)$ as a covariant Hamilton equation** (Section 3.5):
$$d\mathcal{L}(z) = \{\!|h_{\mathrm{ZM}}, \mathcal{L}(z)|\!\}\,d\eta \wedge d\xi
  \iff d\mathcal{L}(z) + \mathcal{L}(z) \wedge \mathcal{L}(z) = 0.$$ -/
theorem covariantHamilton_eq_iff_zeroCurvature {N N₁ N₂ : ℕ}
    {a : Fin N₁ → ℂ} {b : Fin N₂ → ℂ}
    (hab : ∀ (m : Fin N₁) (n : Fin N₂), a m ≠ b n)
    (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    {Φ : Worldsheet → Fin N₁ → Matrix.GeneralLinearGroup (Fin N) ℂ}
    {Ψ : Worldsheet → Fin N₂ → Matrix.GeneralLinearGroup (Fin N) ℂ}
    (hΦ : ∀ m : Fin N₁, Differentiable ℝ (fun y : Worldsheet ↦ (Φ y m).1))
    (hΦ_inv : ∀ m : Fin N₁, Differentiable ℝ (fun y : Worldsheet ↦ (Φ y m)⁻¹.1))
    (hΨ : ∀ n : Fin N₂, Differentiable ℝ (fun y : Worldsheet ↦ (Ψ y n).1))
    (hΨ_inv : ∀ n : Fin N₂, Differentiable ℝ (fun y : Worldsheet ↦ (Ψ y n)⁻¹.1))
    (x : Worldsheet) {z : ℂ}
    (hza : ∀ m : Fin N₁, z ≠ a m) (hzb : ∀ n : Fin N₂, z ≠ b n) :
    (partialEta (fun y ↦ laxXi 0 a (fun m ↦ dressedU U₀_orb (Φ y) m) z) x -
      partialXi (fun y ↦ laxEta 0 b (fun n ↦ dressedV V₀_orb (Ψ y) n) z) x =
        covariantPoissonBracketHamLax a b U₀_orb V₀_orb z x (Φ x, Ψ x)) ↔
    spectralZeroCurvature 0 0 0 0 a b
      (fun m ↦ dressedU U₀_orb (Φ x) m)
      (fun n ↦ dressedV V₀_orb (Ψ x) n)
      (fun m ↦ partialEta (fun y ↦ dressedU U₀_orb (Φ y) m) x)
      (fun n ↦ partialXi (fun y ↦ dressedV V₀_orb (Ψ y) n) x) z = 0 := by
  have hdU (m : Fin N₁) (y : Worldsheet) :
      DifferentiableAt ℝ (fun w ↦ dressedU U₀_orb (Φ w) m) y :=
    differentiableAt_matrix_mul
      (differentiableAt_matrix_mul (hΦ m y) (differentiableAt_const (U₀_orb m))) (hΦ_inv m y)
  have hdV (n : Fin N₂) (y : Worldsheet) :
      DifferentiableAt ℝ (fun w ↦ dressedV V₀_orb (Ψ w) n) y :=
    differentiableAt_matrix_mul
      (differentiableAt_matrix_mul (hΨ n y) (differentiableAt_const (V₀_orb n))) (hΨ_inv n y)
  have hd_lax :
      partialEta (fun y ↦ laxXi 0 a (fun m ↦ dressedU U₀_orb (Φ y) m) z) x -
        partialXi (fun y ↦ laxEta 0 b (fun n ↦ dressedV V₀_orb (Ψ y) n) z) x =
      (-0 - ∑ m : Fin N₁, (z - a m)⁻¹ • partialEta (fun y ↦ dressedU U₀_orb (Φ y) m) x) -
        (-0 - ∑ n : Fin N₂, (z - b n)⁻¹ • partialXi (fun y ↦ dressedV V₀_orb (Ψ y) n) x) := by
    have h1 :
        partialEta (fun y ↦ laxXi 0 a (fun m ↦ dressedU U₀_orb (Φ y) m) z) x =
          -∑ m : Fin N₁, (z - a m)⁻¹ • partialEta (fun y ↦ dressedU U₀_orb (Φ y) m) x := by
      have hd_laxXi : DifferentiableAt ℝ
          (fun y ↦ laxXi 0 a (fun m ↦ dressedU U₀_orb (Φ y) m) z) x := by
        have heq : (fun y ↦ laxXi 0 a (fun m ↦ dressedU U₀_orb (Φ y) m) z) =
            fun y ↦ -∑ m : Fin N₁, (z - a m)⁻¹ • dressedU U₀_orb (Φ y) m :=
          funext fun y ↦ laxXi_zero_left a (fun m ↦ dressedU U₀_orb (Φ y) m) z
        rw [heq]
        exact (DifferentiableAt.fun_sum fun m _ ↦
          DifferentiableAt.const_smul (hdU m x) (z - a m)⁻¹).neg
      ext i j
      have hfn :
          (fun y ↦ laxXi 0 a (fun m ↦ dressedU U₀_orb (Φ y) m) z i j) =
          fun y ↦ -∑ m : Fin N₁, (z - a m)⁻¹ * dressedU U₀_orb (Φ y) m i j := by
        ext y; simp [laxXi_apply]
      have hd_entry (m : Fin N₁) :
          DifferentiableAt ℝ (fun y ↦ dressedU U₀_orb (Φ y) m i j) x :=
        ((matrixEntryRCLM i j).differentiableAt).comp x (hdU m x)
      have hneg_d := ((HasFDerivAt.fun_sum fun m (_ : m ∈ Finset.univ) ↦
        ((hd_entry m).hasFDerivAt.const_mul (z - a m)⁻¹)).neg).fderiv
      have hlhs :
          partialEta (fun y ↦ laxXi 0 a (fun m ↦ dressedU U₀_orb (Φ y) m) z) x i j =
          fderiv ℝ (fun y ↦ laxXi 0 a (fun m ↦ dressedU U₀_orb (Φ y) m) z i j) x
            worldsheetEta :=
        (congrFun (congrFun (partialEta_def (F := Matrix (Fin N) (Fin N) ℂ)
          (fun y ↦ laxXi 0 a (fun m ↦ dressedU U₀_orb (Φ y) m) z) x) i) j).trans
          (fderiv_matrix_entry_apply hd_laxXi i j worldsheetEta).symm
      have hneg_app := DFunLike.congr_fun hneg_d worldsheetEta
      have hneg_fn :
          (-fun y ↦ ∑ m : Fin N₁, (z - a m)⁻¹ * dressedU U₀_orb (Φ y) m i j) =
          fun y ↦ -∑ m : Fin N₁, (z - a m)⁻¹ * dressedU U₀_orb (Φ y) m i j := rfl
      rw [hlhs, hfn, ← hneg_fn, hneg_app]
      simp only [neg_apply, sum_apply, smul_apply, smul_eq_mul,
        Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun m _ ↦ ?_)
      rw [fderiv_matrix_entry_apply (hdU m x) i j worldsheetEta]
      rfl
    have h2 :
        partialXi (fun y ↦ laxEta 0 b (fun n ↦ dressedV V₀_orb (Ψ y) n) z) x =
          -∑ n : Fin N₂, (z - b n)⁻¹ • partialXi (fun y ↦ dressedV V₀_orb (Ψ y) n) x := by
      have hd_laxEta : DifferentiableAt ℝ
          (fun y ↦ laxEta 0 b (fun n ↦ dressedV V₀_orb (Ψ y) n) z) x := by
        have heq : (fun y ↦ laxEta 0 b (fun n ↦ dressedV V₀_orb (Ψ y) n) z) =
            fun y ↦ -∑ n : Fin N₂, (z - b n)⁻¹ • dressedV V₀_orb (Ψ y) n :=
          funext fun y ↦ laxEta_zero_left b (fun n ↦ dressedV V₀_orb (Ψ y) n) z
        rw [heq]
        exact (DifferentiableAt.fun_sum fun n _ ↦
          DifferentiableAt.const_smul (hdV n x) (z - b n)⁻¹).neg
      ext i j
      have hfn :
          (fun y ↦ laxEta 0 b (fun n ↦ dressedV V₀_orb (Ψ y) n) z i j) =
          fun y ↦ -∑ n : Fin N₂, (z - b n)⁻¹ * dressedV V₀_orb (Ψ y) n i j := by
        ext y; simp [laxEta_apply]
      have hd_entry (n : Fin N₂) :
          DifferentiableAt ℝ (fun y ↦ dressedV V₀_orb (Ψ y) n i j) x :=
        ((matrixEntryRCLM i j).differentiableAt).comp x (hdV n x)
      have hneg_d := ((HasFDerivAt.fun_sum fun n (_ : n ∈ Finset.univ) ↦
        ((hd_entry n).hasFDerivAt.const_mul (z - b n)⁻¹)).neg).fderiv
      have hlhs :
          partialXi (fun y ↦ laxEta 0 b (fun n ↦ dressedV V₀_orb (Ψ y) n) z) x i j =
          fderiv ℝ (fun y ↦ laxEta 0 b (fun n ↦ dressedV V₀_orb (Ψ y) n) z i j) x
            worldsheetXi :=
        (congrFun (congrFun (partialXi_def (F := Matrix (Fin N) (Fin N) ℂ)
          (fun y ↦ laxEta 0 b (fun n ↦ dressedV V₀_orb (Ψ y) n) z) x) i) j).trans
          (fderiv_matrix_entry_apply hd_laxEta i j worldsheetXi).symm
      have hneg_app := DFunLike.congr_fun hneg_d worldsheetXi
      have hneg_fn :
          (-fun y ↦ ∑ n : Fin N₂, (z - b n)⁻¹ * dressedV V₀_orb (Ψ y) n i j) =
          fun y ↦ -∑ n : Fin N₂, (z - b n)⁻¹ * dressedV V₀_orb (Ψ y) n i j := rfl
      rw [hlhs, hfn, ← hneg_fn, hneg_app]
      simp only [neg_apply, sum_apply, smul_apply, smul_eq_mul,
        Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun n _ ↦ ?_)
      rw [fderiv_matrix_entry_apply (hdV n x) i j worldsheetXi]
      rfl
    rw [h1, h2]
    simp
  rw [hd_lax, covariantPoissonBracket_ham_lax_eq_neg_wedge hab U₀_orb V₀_orb hza hzb,
    spectralZeroCurvature_def, sub_eq_neg_add, eq_neg_iff_add_eq_zero, add_comm]

/-- **Equivalence of the covariant Hamilton equation and the Zakharov–Mikhailov defect equations**:
for pairwise distinct poles $\{a_m\}_{m=1}^{N_1} \sqcup \{b_n\}_{n=1}^{N_2}$, the covariant Hamilton
equation $d\mathcal{L}(z) = \{\!|h_{\mathrm{ZM}}, \mathcal{L}(z)|\!\}\,d\eta \wedge d\xi$ holds
for all $z \notin \{a_m\} \cup \{b_n\}$ if and only if $U_m = \phi_m U_m^{(0)} \phi_m^{-1}$ and
$V_n = \psi_n V_n^{(0)} \psi_n^{-1}$ satisfy the Zakharov–Mikhailov defect equations. -/
theorem covariantHamilton_eq_iff_defectEquations {N N₁ N₂ : ℕ}
    {a : Fin N₁ → ℂ} {b : Fin N₂ → ℂ}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ (m : Fin N₁) (n : Fin N₂), a m ≠ b n)
    (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    {Φ : Worldsheet → Fin N₁ → Matrix.GeneralLinearGroup (Fin N) ℂ}
    {Ψ : Worldsheet → Fin N₂ → Matrix.GeneralLinearGroup (Fin N) ℂ}
    (hΦ : ∀ m : Fin N₁, Differentiable ℝ (fun y : Worldsheet ↦ (Φ y m).1))
    (hΦ_inv : ∀ m : Fin N₁, Differentiable ℝ (fun y : Worldsheet ↦ (Φ y m)⁻¹.1))
    (hΨ : ∀ n : Fin N₂, Differentiable ℝ (fun y : Worldsheet ↦ (Ψ y n).1))
    (hΨ_inv : ∀ n : Fin N₂, Differentiable ℝ (fun y : Worldsheet ↦ (Ψ y n)⁻¹.1))
    (x : Worldsheet) :
    (∀ z : ℂ, (∀ m : Fin N₁, z ≠ a m) → (∀ n : Fin N₂, z ≠ b n) →
      partialEta (fun y ↦ laxXi 0 a (fun m ↦ dressedU U₀_orb (Φ y) m) z) x -
        partialXi (fun y ↦ laxEta 0 b (fun n ↦ dressedV V₀_orb (Ψ y) n) z) x =
          covariantPoissonBracketHamLax a b U₀_orb V₀_orb z x (Φ x, Ψ x)) ↔
    ((∀ m : Fin N₁,
        zmResU 0 a b
          (fun m' ↦ dressedU U₀_orb (Φ x) m')
          (fun n' ↦ dressedV V₀_orb (Ψ x) n')
          (fun m' ↦ partialEta (fun y ↦ dressedU U₀_orb (Φ y) m') x) m = 0) ∧
      (∀ n : Fin N₂,
        zmResV 0 a b
          (fun m' ↦ dressedU U₀_orb (Φ x) m')
          (fun n' ↦ dressedV V₀_orb (Ψ x) n')
          (fun n' ↦ partialXi (fun y ↦ dressedV V₀_orb (Ψ y) n') x) n = 0)) := by
  have heq :
      (∀ z : ℂ, (∀ m : Fin N₁, z ≠ a m) → (∀ n : Fin N₂, z ≠ b n) →
        partialEta (fun y ↦ laxXi 0 a (fun m ↦ dressedU U₀_orb (Φ y) m) z) x -
          partialXi (fun y ↦ laxEta 0 b (fun n ↦ dressedV V₀_orb (Ψ y) n) z) x =
            covariantPoissonBracketHamLax a b U₀_orb V₀_orb z x (Φ x, Ψ x)) ↔
      (∀ z : ℂ, (∀ m : Fin N₁, z ≠ a m) → (∀ n : Fin N₂, z ≠ b n) →
        spectralZeroCurvature 0 0 0 0 a b
          (fun m ↦ dressedU U₀_orb (Φ x) m)
          (fun n ↦ dressedV V₀_orb (Ψ x) n)
          (fun m ↦ partialEta (fun y ↦ dressedU U₀_orb (Φ y) m) x)
          (fun n ↦ partialXi (fun y ↦ dressedV V₀_orb (Ψ y) n) x) z = 0) :=
    forall₃_congr fun _ hza hzb ↦
      covariantHamilton_eq_iff_zeroCurvature hab U₀_orb V₀_orb hΦ hΦ_inv hΨ hΨ_inv x hza hzb
  rw [heq, spectralZeroCurvature_eq_zero_iff 0 0 0 0 ha hb hab]
  simp

private def gl2BasisCLM (i j : Fin 2) : ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ Matrix.single i j c
      map_add' := fun a b ↦ by
        ext p q
        simp only [Matrix.single, Matrix.add_apply, Matrix.of_apply]
        split_ifs <;> simp
      map_smul' := fun r c ↦ by
        ext p q
        simp only [Matrix.single, Matrix.smul_apply, Matrix.of_apply, Complex.real_smul,
          RingHom.id_apply]
        split_ifs <;> simp }
    1
    (fun c ↦ by
      rw [one_mul, Matrix.norm_le_iff (norm_nonneg c)]
      intro p q
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.single, Matrix.of_apply]
      split_ifs
      · exact le_rfl
      · simp)

private lemma gl2BasisCLM_entry (i j p q : Fin 2) (c : ℂ) :
    gl2BasisCLM i j c p q = if p = i ∧ q = j then c else 0 := by
  change Matrix.single i j c p q = _
  simp only [Matrix.single, Matrix.of_apply, eq_comm]

private def gl2WitnessU0 : Matrix (Fin 2) (Fin 2) ℂ :=
  1 - (2 : ℂ) • Matrix.single 1 1 (1 : ℂ)

private def gl2WitnessV0 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.single 0 1 (1 : ℂ)

private def gl2WitnessPhi (y : Worldsheet) : Matrix.GeneralLinearGroup (Fin 2) ℂ where
  val := 1 + gl2BasisCLM 0 1 ((1 / 2 : ℂ) * (y 0 : ℂ) * Complex.exp (-(y 1 : ℂ)))
  inv := 1 - gl2BasisCLM 0 1 ((1 / 2 : ℂ) * (y 0 : ℂ) * Complex.exp (-(y 1 : ℂ)))
  val_inv := by
    have hsq :
        gl2BasisCLM 0 1 ((1 / 2 : ℂ) * (y 0 : ℂ) * Complex.exp (-(y 1 : ℂ))) *
        gl2BasisCLM 0 1 ((1 / 2 : ℂ) * (y 0 : ℂ) * Complex.exp (-(y 1 : ℂ))) = 0 := by
      ext i j
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, gl2BasisCLM_entry,
        Matrix.zero_apply]
      fin_cases i <;> fin_cases j <;> simp
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.add_apply, Matrix.sub_apply,
      Matrix.one_apply, gl2BasisCLM_entry]
    fin_cases i <;> fin_cases j <;> simp
  inv_val := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.add_apply, Matrix.sub_apply,
      Matrix.one_apply, gl2BasisCLM_entry]
    fin_cases i <;> fin_cases j <;> simp

private def gl2WitnessPsi (y : Worldsheet) : Matrix.GeneralLinearGroup (Fin 2) ℂ where
  val := gl2BasisCLM 0 0 (Complex.exp (-(y 1 : ℂ) / 2)) +
    gl2BasisCLM 1 1 (Complex.exp ((y 1 : ℂ) / 2))
  inv := gl2BasisCLM 0 0 (Complex.exp ((y 1 : ℂ) / 2)) +
    gl2BasisCLM 1 1 (Complex.exp (-(y 1 : ℂ) / 2))
  val_inv := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.add_apply,
      gl2BasisCLM_entry, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;>
      simp [← Complex.exp_add] <;> ring_nf <;> simp
  inv_val := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.add_apply,
      gl2BasisCLM_entry, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;>
      simp [← Complex.exp_add] <;> ring_nf <;> simp

private lemma gl2Witness_dressedU (y : Worldsheet) :
    adjointOrbit (gl2WitnessPhi y) gl2WitnessU0 =
      gl2WitnessU0 + gl2BasisCLM 0 1 (-(y 0 : ℂ) * Complex.exp (-(y 1 : ℂ))) := by
  ext i j
  simp only [adjointOrbit_def, gl2WitnessPhi, gl2WitnessU0, gl2BasisCLM_entry,
    Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.add_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [gl2BasisCLM_entry]
  ring

private lemma gl2Witness_dressedV (y : Worldsheet) :
    adjointOrbit (gl2WitnessPsi y) gl2WitnessV0 =
      gl2BasisCLM 0 1 (Complex.exp (-(y 1 : ℂ))) := by
  ext i j
  simp only [adjointOrbit_def, gl2WitnessPsi, gl2WitnessV0, gl2BasisCLM_entry,
    Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.add_apply,
    Matrix.single_apply]
  fin_cases i <;> fin_cases j <;> simp [gl2BasisCLM_entry, ← Complex.exp_add]

/-- **Non-degenerate $GL_2(\mathbb{C})$ solution witness**:
for $N = 2$, $N_1 = N_2 = 1$, distinct poles $a_0 = 1 \neq -1 = b_0$, and orbit representatives
$U_0^{(0)} = \mathrm{diag}(1, -1)$ and $V_0^{(0)} = E_{01}$, the smooth $GL_2(\mathbb{C})$ fields
$$\phi(\eta, \xi) = \begin{pmatrix} 1 & \frac{1}{2}\eta e^{-\xi} \\ 0 & 1 \end{pmatrix}, \qquad
  \psi(\eta, \xi) = \begin{pmatrix} e^{-\xi/2} & 0 \\ 0 & e^{\xi/2} \end{pmatrix}$$
yield non-commuting dressed residues $[U_0(x), V_0(x)] = 2 e^{-\xi} E_{01} \neq 0$ that satisfy
the Zakharov–Mikhailov defect equations, the spectral zero-curvature equation, and the covariant
Hamilton equation everywhere on $\Sigma = \mathbb{R}^2$. -/
theorem exists_nontrivial_gl2_lax_solution :
    ∃ (a : Fin 1 → ℂ) (b : Fin 1 → ℂ)
      (U₀_orb : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ)
      (V₀_orb : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ)
      (Φ : Worldsheet → Fin 1 → Matrix.GeneralLinearGroup (Fin 2) ℂ)
      (Ψ : Worldsheet → Fin 1 → Matrix.GeneralLinearGroup (Fin 2) ℂ),
      Function.Injective a ∧ Function.Injective b ∧ (∀ m n, a m ≠ b n) ∧
      (∀ m, ContDiff ℝ 2 (fun y : Worldsheet ↦ (Φ y m).1)) ∧
      (∀ m, Differentiable ℝ (fun y : Worldsheet ↦ (Φ y m)⁻¹.1)) ∧
      (∀ n, ContDiff ℝ 2 (fun y : Worldsheet ↦ (Ψ y n).1)) ∧
      (∀ n, Differentiable ℝ (fun y : Worldsheet ↦ (Ψ y n)⁻¹.1)) ∧
      (∀ x : Worldsheet,
        dressedU U₀_orb (Φ x) 0 * dressedV V₀_orb (Ψ x) 0 ≠
          dressedV V₀_orb (Ψ x) 0 * dressedU U₀_orb (Φ x) 0) ∧
      (∀ x : Worldsheet,
        zmResU 0 a b
          (fun m ↦ dressedU U₀_orb (Φ x) m)
          (fun n ↦ dressedV V₀_orb (Ψ x) n)
          (fun m ↦ partialEta (fun y ↦ dressedU U₀_orb (Φ y) m) x) 0 = 0 ∧
        zmResV 0 a b
          (fun m ↦ dressedU U₀_orb (Φ x) m)
          (fun n ↦ dressedV V₀_orb (Ψ x) n)
          (fun n ↦ partialXi (fun y ↦ dressedV V₀_orb (Ψ y) n) x) 0 = 0) ∧
      (∀ (x : Worldsheet) (z : ℂ), z ≠ a 0 → z ≠ b 0 →
        partialEta (fun y ↦ laxXi 0 a (fun m ↦ dressedU U₀_orb (Φ y) m) z) x -
          partialXi (fun y ↦ laxEta 0 b (fun n ↦ dressedV V₀_orb (Ψ y) n) z) x =
            covariantPoissonBracketHamLax a b U₀_orb V₀_orb z x (Φ x, Ψ x)) := by
  let a : Fin 1 → ℂ := fun _ ↦ 1
  let b : Fin 1 → ℂ := fun _ ↦ -1
  let U₀_orb : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ gl2WitnessU0
  let V₀_orb : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ gl2WitnessV0
  let Φ : Worldsheet → Fin 1 → Matrix.GeneralLinearGroup (Fin 2) ℂ := fun y _ ↦ gl2WitnessPhi y
  let Ψ : Worldsheet → Fin 1 → Matrix.GeneralLinearGroup (Fin 2) ℂ := fun y _ ↦ gl2WitnessPsi y
  let c (y : Worldsheet) : ℂ := (1 / 2 : ℂ) * (y 0 : ℂ) * Complex.exp (-(y 1 : ℂ))
  have hc_cd : ContDiff ℝ 2 c := by
    have h0 : ContDiff ℝ 2 (fun y : Worldsheet ↦ (y 0 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff
    have h1 : ContDiff ℝ 2 (fun y : Worldsheet ↦ -(y 1 : ℂ)) :=
      (Complex.ofRealCLM.contDiff.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff).neg
    exact (contDiff_const.mul h0).mul (Complex.contDiff_exp.comp h1)
  have he1_cd : ContDiff ℝ 2 (fun y : Worldsheet ↦ Complex.exp (-(y 1 : ℂ) / 2)) := by
    have h1 : ContDiff ℝ 2 (fun y : Worldsheet ↦ -(y 1 : ℂ) / 2) :=
      ((Complex.ofRealCLM.contDiff.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff).neg).div_const 2
    exact Complex.contDiff_exp.comp h1
  have he2_cd : ContDiff ℝ 2 (fun y : Worldsheet ↦ Complex.exp ((y 1 : ℂ) / 2)) := by
    have h1 : ContDiff ℝ 2 (fun y : Worldsheet ↦ (y 1 : ℂ) / 2) :=
      (Complex.ofRealCLM.contDiff.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff).div_const 2
    exact Complex.contDiff_exp.comp h1
  have hΦ_cd : ∀ m : Fin 1, ContDiff ℝ 2 (fun y : Worldsheet ↦ (Φ y m).1) := by
    intro m; fin_cases m
    exact contDiff_const.add ((gl2BasisCLM 0 1).contDiff.comp hc_cd)
  have hΦ_inv : ∀ m : Fin 1, Differentiable ℝ (fun y : Worldsheet ↦ (Φ y m)⁻¹.1) := by
    intro m; fin_cases m
    exact (differentiable_const (1 : Matrix (Fin 2) (Fin 2) ℂ)).sub
      ((gl2BasisCLM 0 1).differentiable.comp (hc_cd.differentiable two_ne_zero))
  have hΨ_cd : ∀ n : Fin 1, ContDiff ℝ 2 (fun y : Worldsheet ↦ (Ψ y n).1) := by
    intro n; fin_cases n
    exact ((gl2BasisCLM 0 0).contDiff.comp he1_cd).add ((gl2BasisCLM 1 1).contDiff.comp he2_cd)
  have hΨ_inv : ∀ n : Fin 1, Differentiable ℝ (fun y : Worldsheet ↦ (Ψ y n)⁻¹.1) := by
    intro n; fin_cases n
    exact ((gl2BasisCLM 0 0).differentiable.comp (he2_cd.differentiable two_ne_zero)).add
      ((gl2BasisCLM 1 1).differentiable.comp (he1_cd.differentiable two_ne_zero))
  have hdressedU (y : Worldsheet) :
      dressedU U₀_orb (Φ y) 0 =
        gl2WitnessU0 + gl2BasisCLM 0 1 (-(y 0 : ℂ) * Complex.exp (-(y 1 : ℂ))) :=
    gl2Witness_dressedU y
  have hdressedV (y : Worldsheet) :
      dressedV V₀_orb (Ψ y) 0 = gl2BasisCLM 0 1 (Complex.exp (-(y 1 : ℂ))) :=
    gl2Witness_dressedV y
  have hpartU (x : Worldsheet) :
      partialEta (fun y ↦ dressedU U₀_orb (Φ y) 0) x =
        gl2BasisCLM 0 1 (-Complex.exp (-(x 1 : ℂ))) := by
    have heq : (fun y ↦ dressedU U₀_orb (Φ y) 0) =
        fun y ↦ gl2WitnessU0 + gl2BasisCLM 0 1 (-(y 0 : ℂ) * Complex.exp (-(y 1 : ℂ))) :=
      funext hdressedU
    have hd_scalar : DifferentiableAt ℝ
        (fun y : Worldsheet ↦ -(y 0 : ℂ) * Complex.exp (-(y 1 : ℂ))) x :=
      ((Complex.ofRealCLM.differentiableAt.comp x
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
            0).differentiableAt).neg).mul
        (Complex.differentiableAt_exp.comp x ((Complex.ofRealCLM.differentiableAt.comp x
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).differentiableAt).neg))
    have hd_mat : DifferentiableAt ℝ
        (fun y : Worldsheet ↦
          gl2WitnessU0 + gl2BasisCLM 0 1 (-(y 0 : ℂ) * Complex.exp (-(y 1 : ℂ)))) x :=
      (differentiableAt_const gl2WitnessU0).add
        ((gl2BasisCLM 0 1).differentiableAt.comp x hd_scalar)
    rw [heq]
    have hpe_all (i j : Fin 2) :
        partialEta
          (fun y ↦ gl2WitnessU0 + gl2BasisCLM 0 1 (-(y 0 : ℂ) * Complex.exp (-(y 1 : ℂ)))) x i j =
        fderiv ℝ
          (fun y ↦
            (gl2WitnessU0 + gl2BasisCLM 0 1 (-(y 0 : ℂ) * Complex.exp (-(y 1 : ℂ)))) i j) x
          worldsheetEta :=
      (congrFun (congrFun (partialEta_def (F := Matrix (Fin 2) (Fin 2) ℂ)
        (fun y ↦ gl2WitnessU0 + gl2BasisCLM 0 1 (-(y 0 : ℂ) * Complex.exp (-(y 1 : ℂ))))
        x) i) j).trans (fderiv_matrix_entry_apply hd_mat i j worldsheetEta).symm
    ext i j
    rw [hpe_all i j]
    fin_cases i <;> fin_cases j
    · simp [gl2WitnessU0, gl2BasisCLM_entry]
    · have hfn_01 :
          (fun y : Worldsheet ↦
            (gl2WitnessU0 + gl2BasisCLM 0 1 (-(y 0 : ℂ) * Complex.exp (-(y 1 : ℂ)))) 0 1) =
          fun y : Worldsheet ↦ -(y 0 : ℂ) * Complex.exp (-(y 1 : ℂ)) := by
        ext y; simp [gl2WitnessU0, gl2BasisCLM_entry]
      have hf0 : HasFDerivAt (fun y : Worldsheet ↦ -(y 0 : ℂ))
          (-Complex.ofRealCLM.comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)) x :=
        (Complex.ofRealCLM.hasFDerivAt.comp x
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt).neg
      have hf1 : HasFDerivAt (fun y : Worldsheet ↦ Complex.exp (-(y 1 : ℂ)))
          (Complex.exp (-(x 1 : ℂ)) • (-Complex.ofRealCLM.comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1))) x := by
        have harg : HasFDerivAt (fun y : Worldsheet ↦ -(y 1 : ℂ))
            (-Complex.ofRealCLM.comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)) x :=
          (Complex.ofRealCLM.hasFDerivAt.comp x
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt).neg
        exact (Complex.hasDerivAt_exp (-(x 1 : ℂ))).comp_hasFDerivAt x harg
      have hmul := (hf0.mul hf1).fderiv
      have hev01 :
          fderiv ℝ (fun y : Worldsheet ↦ -(y 0 : ℂ) * Complex.exp (-(y 1 : ℂ))) x
            worldsheetEta = -Complex.exp (-(x 1 : ℂ)) := by
        rw [show (fun y : Worldsheet ↦ -(y 0 : ℂ) * Complex.exp (-(y 1 : ℂ))) =
          (fun y : Worldsheet ↦ -(y 0 : ℂ)) * (fun y : Worldsheet ↦ Complex.exp (-(y 1 : ℂ))) from
            rfl, hmul]
        simp [worldsheetEta_apply]
      change fderiv ℝ (fun y : Worldsheet ↦
          (gl2WitnessU0 + gl2BasisCLM 0 1 (-(y 0 : ℂ) * Complex.exp (-(y 1 : ℂ)))) 0 1) x
          worldsheetEta = gl2BasisCLM 0 1 (-Complex.exp (-(x 1 : ℂ))) 0 1
      rw [hfn_01, hev01]
      simp [gl2BasisCLM_entry]
    · simp [gl2WitnessU0, gl2BasisCLM_entry]
    · simp [gl2WitnessU0, gl2BasisCLM_entry]
  have hpartV (x : Worldsheet) :
      partialXi (fun y ↦ dressedV V₀_orb (Ψ y) 0) x =
        gl2BasisCLM 0 1 (-Complex.exp (-(x 1 : ℂ))) := by
    have heq : (fun y ↦ dressedV V₀_orb (Ψ y) 0) =
        fun y ↦ gl2BasisCLM 0 1 (Complex.exp (-(y 1 : ℂ))) :=
      funext hdressedV
    have hd_scalar : DifferentiableAt ℝ (fun y : Worldsheet ↦ Complex.exp (-(y 1 : ℂ))) x :=
      Complex.differentiableAt_exp.comp x ((Complex.ofRealCLM.differentiableAt.comp x
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).differentiableAt).neg)
    have hd_mat : DifferentiableAt ℝ
        (fun y : Worldsheet ↦ gl2BasisCLM 0 1 (Complex.exp (-(y 1 : ℂ)))) x :=
      (gl2BasisCLM 0 1).differentiableAt.comp x hd_scalar
    rw [heq]
    have hpx_all (i j : Fin 2) :
        partialXi (fun y ↦ gl2BasisCLM 0 1 (Complex.exp (-(y 1 : ℂ)))) x i j =
        fderiv ℝ (fun y ↦ gl2BasisCLM 0 1 (Complex.exp (-(y 1 : ℂ))) i j) x worldsheetXi :=
      (congrFun (congrFun (partialXi_def (F := Matrix (Fin 2) (Fin 2) ℂ)
        (fun y ↦ gl2BasisCLM 0 1 (Complex.exp (-(y 1 : ℂ)))) x) i) j).trans
        (fderiv_matrix_entry_apply hd_mat i j worldsheetXi).symm
    ext i j
    rw [hpx_all i j]
    fin_cases i <;> fin_cases j
    · simp [gl2BasisCLM_entry]
    · have hfn_01 :
          (fun y : Worldsheet ↦ gl2BasisCLM 0 1 (Complex.exp (-(y 1 : ℂ))) 0 1) =
          fun y : Worldsheet ↦ Complex.exp (-(y 1 : ℂ)) := by
        ext y; simp [gl2BasisCLM_entry]
      have harg : HasFDerivAt (fun y : Worldsheet ↦ -(y 1 : ℂ))
          (-Complex.ofRealCLM.comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)) x :=
        (Complex.ofRealCLM.hasFDerivAt.comp x
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt).neg
      have hf1 := ((Complex.hasDerivAt_exp (-(x 1 : ℂ))).comp_hasFDerivAt x harg).fderiv
      change fderiv ℝ (fun y : Worldsheet ↦ gl2BasisCLM 0 1 (Complex.exp (-(y 1 : ℂ))) 0 1) x
          worldsheetXi = gl2BasisCLM 0 1 (-Complex.exp (-(x 1 : ℂ))) 0 1
      rw [hfn_01]
      erw [hf1]
      simp [worldsheetXi_apply, gl2BasisCLM_entry]
    · simp [gl2BasisCLM_entry]
    · simp [gl2BasisCLM_entry]
  have hzm (x : Worldsheet) :
      zmResU 0 a b
        (fun m ↦ dressedU U₀_orb (Φ x) m)
        (fun n ↦ dressedV V₀_orb (Ψ x) n)
        (fun m ↦ partialEta (fun y ↦ dressedU U₀_orb (Φ y) m) x) 0 = 0 ∧
      zmResV 0 a b
        (fun m ↦ dressedU U₀_orb (Φ x) m)
        (fun n ↦ dressedV V₀_orb (Ψ x) n)
        (fun n ↦ partialXi (fun y ↦ dressedV V₀_orb (Ψ y) n) x) 0 = 0 := by
    constructor
    · ext i j
      simp only [zmResU_def, Fin.sum_univ_one, hpartU x, hdressedU x, hdressedV x,
        Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        Matrix.single, Matrix.of_apply, gl2WitnessU0, gl2BasisCLM_entry, smul_eq_mul]
      fin_cases i <;> fin_cases j <;> simp [a, b]
      ring
    · ext i j
      simp only [zmResV_def, Fin.sum_univ_one, hpartV x, hdressedU x, hdressedV x,
        Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        Matrix.single, Matrix.of_apply, gl2WitnessU0, gl2BasisCLM_entry, smul_eq_mul]
      fin_cases i <;> fin_cases j <;> simp [a, b]
      ring
  have hab_fn : ∀ (m n : Fin 1), a m ≠ b n := fun m n ↦ by
    fin_cases m; fin_cases n; simp [a, b]; norm_num
  refine ⟨a, b, U₀_orb, V₀_orb, Φ, Ψ,
    fun i j _ ↦ Subsingleton.elim i j,
    fun i j _ ↦ Subsingleton.elim i j,
    hab_fn,
    hΦ_cd, hΦ_inv, hΨ_cd, hΨ_inv, ?_, hzm, ?_⟩
  · intro x hcomm
    have h01 := congrFun (congrFun hcomm 0) 1
    rw [hdressedU x, hdressedV x] at h01
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.add_apply,
      Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.single, Matrix.of_apply,
      gl2WitnessU0, gl2BasisCLM_entry, smul_eq_mul] at h01
    norm_num at h01
    have htwo : (2 : ℂ) ≠ 0 := by norm_num
    have hexp : Complex.exp (-(x 1 : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    apply mul_ne_zero htwo hexp
    calc (2 : ℂ) * Complex.exp (-(x 1 : ℂ))
        = Complex.exp (-(x 1 : ℂ)) - -Complex.exp (-(x 1 : ℂ)) := by ring
      _ = 0 := sub_eq_zero.mpr h01
  · intro x z hza hzb
    have hza_fn : ∀ m : Fin 1, z ≠ a m := fun m ↦ by fin_cases m; exact hza
    have hzb_fn : ∀ n : Fin 1, z ≠ b n := fun n ↦ by fin_cases n; exact hzb
    rw [covariantHamilton_eq_iff_zeroCurvature hab_fn U₀_orb V₀_orb
      (fun m ↦ (hΦ_cd m).differentiable two_ne_zero) hΦ_inv
      (fun n ↦ (hΨ_cd n).differentiable two_ne_zero) hΨ_inv x hza_fn hzb_fn]
    rw [spectralZeroCurvature_partial_fraction 0 0 0 0 a b
      (fun m ↦ dressedU U₀_orb (Φ x) m)
      (fun n ↦ dressedV V₀_orb (Ψ x) n)
      (fun m ↦ partialEta (fun y ↦ dressedU U₀_orb (Φ y) m) x)
      (fun n ↦ partialXi (fun y ↦ dressedV V₀_orb (Ψ y) n) x)
      hab_fn hza_fn hzb_fn]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
    have hzu :
        zmResU 0 a b (fun m ↦ dressedU U₀_orb (Φ x) m)
            (fun n ↦ dressedV V₀_orb (Ψ x) n)
            (fun m ↦ partialEta (fun y ↦ dressedU U₀_orb (Φ y) m) x) 0 = 0 :=
      (hzm x).1
    have hzv :
        zmResV 0 a b (fun m ↦ dressedU U₀_orb (Φ x) m)
            (fun n ↦ dressedV V₀_orb (Ψ x) n)
            (fun n ↦ partialXi (fun y ↦ dressedV V₀_orb (Ψ y) n) x) 0 = 0 :=
      (hzm x).2
    rw [hzu, hzv]
    simp

end CovariantHamiltonEquation

end Papers.arxiv_2012_04431

end
