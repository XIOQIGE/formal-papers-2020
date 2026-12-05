module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Caudrelier, Matteo Stoppato, Benoît
   Vicedo, "On the Zakharov–Mikhailov action: 4d Chern–Simons origin and covariant
   Poisson algebra of the Lax connection", arXiv:2012.04431, https://arxiv.org/abs/2012.04431,
   DOI: https://doi.org/10.1007/s11005-021-01425-x. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_04431.WorldsheetCalculus
public import Papers.arxiv_2012_04431.ZeroCurvatureHamiltonian
public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import TauCeti.Analysis.Calculus.DifferentialForm.Wedge
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Normed.Module.Alternating.Curry

/-!
# Variational Bicomplex and Multisymplectic Form for Zakharov–Mikhailov Systems

This module formalizes the variational bicomplex calculus ($\delta d = -d\delta$), the first-order
variation of the Zakharov–Mikhailov Lagrangian $\delta L_{\mathrm{ZM}}$, the multisymplectic
potential $\Omega^{(1)}$, and the multisymplectic form $\Omega = \delta\Omega^{(1)}$
(Section 3 preamble and Section 3.1 of Caudrelier, Stoppato, and Vicedo) under standard Lean
axioms.

## Main declarations

- **Variational bicomplex on field configurations**:
  `Papers.«arxiv-2012.04431».FieldConfig`, `Papers.«arxiv-2012.04431».VertTangent`,
  `Papers.«arxiv-2012.04431».BicomplexForm`,
  `Papers.«arxiv-2012.04431».maurerCartanPhi`, `Papers.«arxiv-2012.04431».maurerCartanPsi`,
  `Papers.«arxiv-2012.04431».rightCurrentPhi`, `Papers.«arxiv-2012.04431».rightCurrentPsi`,
  `Papers.«arxiv-2012.04431».vertDeriv`, `Papers.«arxiv-2012.04431».horizDeriv`,
  `Papers.«arxiv-2012.04431».vertInteriorProd`,
  `Papers.«arxiv-2012.04431».vertDeriv_horizDeriv_anticomm`,
  `Papers.«arxiv-2012.04431».vertInteriorProd_anticomm`.
- **Multisymplectic form $\Omega = \delta\Omega^{(1)}$**:
  `Papers.«arxiv-2012.04431».vertDeriv_dressedU`, `Papers.«arxiv-2012.04431».vertDeriv_dressedV`,
  `Papers.«arxiv-2012.04431».multisymplecticPot`,
  `Papers.«arxiv-2012.04431».multisymplecticForm`,
  `Papers.«arxiv-2012.04431».vertDeriv_multisymplecticPot`.

## Source correspondence

- Section 3 preamble & Section 3.1 (eqs. (3.1)–(3.3)): variational
  bicomplex anticommutation $\delta d = -d\delta$, variation of $L_{\mathrm{ZM}}$, multisymplectic
  potential $\Omega^{(1)}$, and multisymplectic form $\Omega = \delta\Omega^{(1)}$.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Elementwise

namespace Papers.arxiv_2012_04431

/-! ### 1. Field Configurations and Variational Bicomplex -/

/-- Pointwise group-valued field configuration space
$GL_N(\mathbb{C})^{N_1} \times GL_N(\mathbb{C})^{N_2}$. -/
abbrev FieldConfig (N N₁ N₂ : ℕ) :=
  (Fin N₁ → Matrix.GeneralLinearGroup (Fin N) ℂ) ×
    (Fin N₂ → Matrix.GeneralLinearGroup (Fin N) ℂ)

/-- Vertical tangent space $M_N(\mathbb{C})^{N_1} \times M_N(\mathbb{C})^{N_2}$ of variations
$(\delta\phi, \delta\psi)$ at a field configuration. -/
abbrev VertTangent (N N₁ N₂ : ℕ) :=
  (Fin N₁ → Matrix (Fin N) (Fin N) ℂ) × (Fin N₂ → Matrix (Fin N) (Fin N) ℂ)

/-- Operator normed group structure on `(p, q)`-form fibers. -/
@[instance_reducible]
def instNormedAddCommGroupBicomplexFiber {N N₁ N₂ p q : ℕ} :
    NormedAddCommGroup (VertTangent N N₁ N₂ [⋀^Fin p]→L[ℝ] (Worldsheet [⋀^Fin q]→L[ℝ] ℂ)) :=
  let N0 : NormedAddCommGroup
      (VertTangent N N₁ N₂ [⋀^Fin p]→L[ℝ] (Worldsheet [⋀^Fin q]→L[ℝ] ℂ)) :=
    @ContinuousAlternatingMap.instNormedAddCommGroup ℝ (VertTangent N N₁ N₂)
      (Worldsheet [⋀^Fin q]→L[ℝ] ℂ) (Fin p) _ _ Prod.seminormedAddCommGroup Prod.normedSpace _ _
  { N0 with
    toAddCommGroup := inferInstance
    toUniformSpace := inferInstance
    uniformity_dist := N0.uniformity_dist
    dist_eq := N0.dist_eq }

attribute [local instance] instNormedAddCommGroupBicomplexFiber

/-- Operator seminormed group shortcut on `(p, q)`-form fibers. -/
abbrev instSeminormedAddCommGroupBicomplexFiber {N N₁ N₂ p q : ℕ} :
    SeminormedAddCommGroup (VertTangent N N₁ N₂ [⋀^Fin p]→L[ℝ] (Worldsheet [⋀^Fin q]→L[ℝ] ℂ)) :=
  instNormedAddCommGroupBicomplexFiber.toSeminormedAddCommGroup

attribute [local instance] instSeminormedAddCommGroupBicomplexFiber

/-- Real normed space structure on `(p, q)`-form fibers. -/
@[instance_reducible]
def instNormedSpaceBicomplexFiber {N N₁ N₂ p q : ℕ} :
    NormedSpace ℝ (VertTangent N N₁ N₂ [⋀^Fin p]→L[ℝ] (Worldsheet [⋀^Fin q]→L[ℝ] ℂ)) :=
  { (inferInstance :
      Module ℝ (VertTangent N N₁ N₂ [⋀^Fin p]→L[ℝ] (Worldsheet [⋀^Fin q]→L[ℝ] ℂ))) with
    norm_smul_le := fun c f ↦ f.1.opNorm_smul_le c }

attribute [local instance] instNormedSpaceBicomplexFiber

section VariationalBicomplex

/-- Canonical embedding of $GL_N(\mathbb{C})^{N_1} \times GL_N(\mathbb{C})^{N_2}$ into the
ambient matrix space `VertTangent N N₁ N₂`. -/
def fieldConfigToMatrix {N N₁ N₂ : ℕ} (cfg : FieldConfig N N₁ N₂) :
    VertTangent N N₁ N₂ :=
  (fun m ↦ (cfg.1 m).1, fun n ↦ (cfg.2 n).1)

@[simp, grind =]
theorem fieldConfigToMatrix_fst {N N₁ N₂ : ℕ} (cfg : FieldConfig N N₁ N₂) (m : Fin N₁) :
    (fieldConfigToMatrix cfg).1 m = (cfg.1 m).1 :=
  rfl

@[simp, grind =]
theorem fieldConfigToMatrix_snd {N N₁ N₂ : ℕ} (cfg : FieldConfig N N₁ N₂) (n : Fin N₂) :
    (fieldConfigToMatrix cfg).2 n = (cfg.2 n).1 :=
  rfl

/-- Left-invariant Maurer–Cartan 1-form $\theta_g(\delta g) = g^{-1}\delta g$ at
$g \in GL_N(\mathbb{C})$. -/
def groupMaurerCartan {N : ℕ} (g : Matrix.GeneralLinearGroup (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (Matrix (Fin N) (Fin N) ℂ)
    (Matrix (Fin N) (Fin N) ℂ) (0 : Fin 1) (matrixMulBL (g⁻¹).1)

@[simp, grind =]
theorem groupMaurerCartan_apply {N : ℕ} (g : Matrix.GeneralLinearGroup (Fin N) ℂ)
    (v : Fin 1 → Matrix (Fin N) (Fin N) ℂ) :
    groupMaurerCartan g v = (g⁻¹).1 * v 0 :=
  rfl

/-- Left-invariant Maurer–Cartan 1-form $\theta^{(\phi)}_m(\delta\phi) = \phi_m^{-1} \delta\phi_m$
for the $m$-th $\phi$-field. -/
def maurerCartanPhi {N N₁ N₂ : ℕ} (φ : Fin N₁ → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (m : Fin N₁) :
    VertTangent N N₁ N₂ [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  (groupMaurerCartan (φ m)).compContinuousLinearMap
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N₁ ↦ Matrix (Fin N) (Fin N) ℂ) m).comp
      (ContinuousLinearMap.fst ℝ (Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
        (Fin N₂ → Matrix (Fin N) (Fin N) ℂ)))

@[simp, grind =]
theorem maurerCartanPhi_apply {N N₁ N₂ : ℕ} (φ : Fin N₁ → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (m : Fin N₁) (v : Fin 1 → VertTangent N N₁ N₂) :
    maurerCartanPhi (N₂ := N₂) φ m v = (φ m)⁻¹.1 * (v 0).1 m :=
  rfl

/-- Left-invariant Maurer–Cartan 1-form $\theta^{(\psi)}_n(\delta\psi) = \psi_n^{-1} \delta\psi_n$
for the $n$-th $\psi$-field. -/
def maurerCartanPsi {N N₁ N₂ : ℕ} (ψ : Fin N₂ → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (n : Fin N₂) :
    VertTangent N N₁ N₂ [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  (groupMaurerCartan (ψ n)).compContinuousLinearMap
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N₂ ↦ Matrix (Fin N) (Fin N) ℂ) n).comp
      (ContinuousLinearMap.snd ℝ (Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
        (Fin N₂ → Matrix (Fin N) (Fin N) ℂ)))

@[simp, grind =]
theorem maurerCartanPsi_apply {N N₁ N₂ : ℕ} (ψ : Fin N₂ → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (n : Fin N₂) (v : Fin 1 → VertTangent N N₁ N₂) :
    maurerCartanPsi (N₁ := N₁) ψ n v = (ψ n)⁻¹.1 * (v 0).2 n :=
  rfl

/-- Right-invariant current 1-form $\xi_m(\delta\phi) = \delta\phi_m \phi_m^{-1}$ for the $m$-th
$\phi$-field. -/
def rightCurrentPhi {N N₁ N₂ : ℕ} (φ : Fin N₁ → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (m : Fin N₁) :
    VertTangent N N₁ N₂ [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (VertTangent N N₁ N₂)
    (Matrix (Fin N) (Fin N) ℂ) (0 : Fin 1)
    ((matrixMulRightCLM (φ m)⁻¹.1).comp
      ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin N₁ ↦ Matrix (Fin N) (Fin N) ℂ) m).comp
        (ContinuousLinearMap.fst ℝ (Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
          (Fin N₂ → Matrix (Fin N) (Fin N) ℂ))))

@[simp, grind =]
theorem rightCurrentPhi_apply {N N₁ N₂ : ℕ} (φ : Fin N₁ → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (m : Fin N₁) (v : Fin 1 → VertTangent N N₁ N₂) :
    rightCurrentPhi (N₂ := N₂) φ m v = (v 0).1 m * (φ m)⁻¹.1 :=
  rfl

/-- Right-invariant current 1-form $\eta_n(\delta\psi) = \delta\psi_n \psi_n^{-1}$ for the $n$-th
$\psi$-field. -/
def rightCurrentPsi {N N₁ N₂ : ℕ} (ψ : Fin N₂ → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (n : Fin N₂) :
    VertTangent N N₁ N₂ [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (VertTangent N N₁ N₂)
    (Matrix (Fin N) (Fin N) ℂ) (0 : Fin 1)
    ((matrixMulRightCLM (ψ n)⁻¹.1).comp
      ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin N₂ ↦ Matrix (Fin N) (Fin N) ℂ) n).comp
        (ContinuousLinearMap.snd ℝ (Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
          (Fin N₂ → Matrix (Fin N) (Fin N) ℂ))))

@[simp, grind =]
theorem rightCurrentPsi_apply {N N₁ N₂ : ℕ} (ψ : Fin N₂ → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (n : Fin N₂) (v : Fin 1 → VertTangent N N₁ N₂) :
    rightCurrentPsi (N₁ := N₁) ψ n v = (v 0).2 n * (ψ n)⁻¹.1 :=
  rfl

/-- A $(p, q)$-form in the variational bicomplex over $\Sigma = \mathbb{R}^2_{(\eta, \xi)}$,
having vertical degree $p$ on `VertTangent N N₁ N₂` and horizontal degree $q$ on `Worldsheet`. -/
abbrev BicomplexForm (N N₁ N₂ p q : ℕ) :=
  Worldsheet → VertTangent N N₁ N₂ →
    (VertTangent N N₁ N₂ [⋀^Fin p]→L[ℝ] (Worldsheet [⋀^Fin q]→L[ℝ] ℂ))

/-- Outer wedge product of a vertical $p$-form and a horizontal $q$-form into a $(p, q)$-form. -/
def bicomplexOuterWedge {N N₁ N₂ p q : ℕ}
    (β : VertTangent N N₁ N₂ → VertTangent N N₁ N₂ [⋀^Fin p]→L[ℝ] ℂ)
    (ω : Worldsheet → Worldsheet [⋀^Fin q]→L[ℝ] ℂ) :
    BicomplexForm N N₁ N₂ p q :=
  fun x u ↦ ((ContinuousLinearMap.id ℝ ℂ).smulRight (ω x)).compContinuousAlternatingMap (β u)

@[simp, grind =]
theorem bicomplexOuterWedge_apply {N N₁ N₂ p q : ℕ}
    (β : VertTangent N N₁ N₂ → VertTangent N N₁ N₂ [⋀^Fin p]→L[ℝ] ℂ)
    (ω : Worldsheet → Worldsheet [⋀^Fin q]→L[ℝ] ℂ)
    (x : Worldsheet) (u : VertTangent N N₁ N₂)
    (v : Fin p → VertTangent N N₁ N₂) (w : Fin q → Worldsheet) :
    bicomplexOuterWedge β ω x u v w = β u v * ω x w := by
  simp [bicomplexOuterWedge, smul_eq_mul]

/-- Vertical differential $\delta : \Omega^{p, q} \to \Omega^{p + 1, q}$ acting with respect to the
fields at fixed worldsheet point. -/
def vertDeriv {N N₁ N₂ p q : ℕ} (α : BicomplexForm N N₁ N₂ p q) :
    BicomplexForm N N₁ N₂ (p + 1) q :=
  fun x u ↦ extDeriv (α x) u

@[simp, grind =]
theorem vertDeriv_apply {N N₁ N₂ p q : ℕ} (α : BicomplexForm N N₁ N₂ p q)
    (x : Worldsheet) (u : VertTangent N N₁ N₂) :
    vertDeriv α x u = extDeriv (α x) u :=
  rfl

/-- Unsigned horizontal alternatization of a worldsheet Fréchet derivative on `(p, q)`-form
fibers. -/
def horizDerivAux {N N₁ N₂ p q : ℕ}
    (D : Worldsheet →L[ℝ] (VertTangent N N₁ N₂ [⋀^Fin p]→L[ℝ] (Worldsheet [⋀^Fin q]→L[ℝ] ℂ))) :
    VertTangent N N₁ N₂ [⋀^Fin p]→L[ℝ] (Worldsheet [⋀^Fin (q + 1)]→L[ℝ] ℂ) :=
  AlternatingMap.mkContinuous
    { toFun := fun v ↦ ContinuousAlternatingMap.alternatizeUncurryFin
        ((ContinuousAlternatingMap.apply ℝ (VertTangent N N₁ N₂)
          (Worldsheet [⋀^Fin q]→L[ℝ] ℂ) v).comp D)
      map_update_add' := fun v i x₁ x₂ ↦ by
        ext w
        simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Finset.sum_add_distrib]
      map_update_smul' := fun v i c x₁ ↦ by
        ext w
        simp only [ContinuousAlternatingMap.alternatizeUncurryFin_apply,
          ContinuousLinearMap.comp_apply, ContinuousAlternatingMap.apply_apply,
          (D _).map_update_smul, ContinuousAlternatingMap.smul_apply, Complex.real_smul,
          Finset.mul_sum, zsmul_eq_mul, RingHom.id_apply]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      map_eq_zero_of_eq' := fun v i j h hij ↦ by
        ext w
        simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply,
          (D _).map_eq_zero_of_eq v h hij] }
    ((q + 1 : ℝ) * ‖D‖)
    (fun v ↦ by
      refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
      dsimp only [AlternatingMap.coe_mk, MultilinearMap.coe_mk]
      rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
      have hterm (j : Fin (q + 1)) :
          ‖(-1 : ℤ) ^ j.val • D (w j) v (j.removeNth w)‖ ≤
            ‖D‖ * (∏ i, ‖v i‖) * ∏ k, ‖w k‖ := by
        rw [norm_zsmul ℝ]
        push_cast
        rw [Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        have h1 : ‖D (w j) v (j.removeNth w)‖ ≤ ‖D (w j) v‖ * ∏ k, ‖j.removeNth w k‖ :=
          (D (w j) v).le_opNorm _
        have h2 : ‖D (w j) v‖ ≤ ‖D (w j)‖ * ∏ i, ‖v i‖ := (D (w j)).le_opNorm _
        have h3 : ‖D (w j)‖ ≤ ‖D‖ * ‖w j‖ := D.le_opNorm _
        have hprod : ‖w j‖ * ∏ k, ‖j.removeNth w k‖ = ∏ k, ‖w k‖ := by
          simpa [Fin.removeNth] using (Fin.prod_univ_succAbove (fun k ↦ ‖w k‖) j).symm
        calc
          ‖D (w j) v (j.removeNth w)‖
              ≤ (‖D‖ * ‖w j‖ * ∏ i, ‖v i‖) * ∏ k, ‖j.removeNth w k‖ := by
                have h23 : ‖D (w j) v‖ ≤ ‖D‖ * ‖w j‖ * ∏ i, ‖v i‖ :=
                  h2.trans (mul_le_mul_of_nonneg_right h3
                    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
                exact h1.trans (mul_le_mul_of_nonneg_right h23
                  (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
          _ = ‖D‖ * (∏ i, ‖v i‖) * (‖w j‖ * ∏ k, ‖j.removeNth w k‖) := by ring
          _ = ‖D‖ * (∏ i, ‖v i‖) * ∏ k, ‖w k‖ := by rw [hprod]
      calc
        ‖∑ j : Fin (q + 1), (-1 : ℤ) ^ j.val • D (w j) v (j.removeNth w)‖
            ≤ ∑ j : Fin (q + 1), ‖(-1 : ℤ) ^ j.val • D (w j) v (j.removeNth w)‖ :=
              norm_sum_le _ _
        _ ≤ ∑ _j : Fin (q + 1), ‖D‖ * (∏ i, ‖v i‖) * ∏ k, ‖w k‖ :=
              Finset.sum_le_sum fun j _ ↦ hterm j
        _ = ((q + 1 : ℝ) * ‖D‖) * (∏ i, ‖v i‖) * ∏ k, ‖w k‖ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast
              ring)

@[simp]
theorem horizDerivAux_apply {N N₁ N₂ p q : ℕ}
    (D : Worldsheet →L[ℝ] (VertTangent N N₁ N₂ [⋀^Fin p]→L[ℝ] (Worldsheet [⋀^Fin q]→L[ℝ] ℂ)))
    (v : Fin p → VertTangent N N₁ N₂) (w : Fin (q + 1) → Worldsheet) :
    horizDerivAux D v w =
      ∑ j : Fin (q + 1), (-1 : ℝ) ^ j.val * (D (w j) v) (j.removeNth w) := by
  change (ContinuousAlternatingMap.alternatizeUncurryFin
    ((ContinuousAlternatingMap.apply ℝ (VertTangent N N₁ N₂)
      (Worldsheet [⋀^Fin q]→L[ℝ] ℂ) v).comp D)) w = _
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp [zsmul_eq_mul]

/-- Continuous linear horizontal alternatization operator carrying Dickey's Koszul sign $(-1)^p$. -/
def horizDerivCLM {N N₁ N₂ p q : ℕ} :
    (Worldsheet →L[ℝ] (VertTangent N N₁ N₂ [⋀^Fin p]→L[ℝ] (Worldsheet [⋀^Fin q]→L[ℝ] ℂ))) →L[ℝ]
      (VertTangent N N₁ N₂ [⋀^Fin p]→L[ℝ] (Worldsheet [⋀^Fin (q + 1)]→L[ℝ] ℂ)) :=
  LinearMap.mkContinuous
    { toFun := fun D ↦ ((-1 : ℝ) ^ p) • horizDerivAux D
      map_add' := fun D₁ D₂ ↦ by
        ext v w
        simp [Finset.sum_add_distrib, mul_add]
      map_smul' := fun c D ↦ by
        ext v w
        simp only [RingHom.id_apply, ContinuousAlternatingMap.smul_apply, horizDerivAux_apply,
          smul_apply, Complex.real_smul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring }
    (q + 1 : ℝ)
    (fun D ↦ by
      have hn : ‖((-1 : ℝ) ^ p) • horizDerivAux D‖ = ‖horizDerivAux D‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      rw [LinearMap.coe_mk, AddHom.coe_mk, hn]
      exact AlternatingMap.mkContinuous_norm_le _ (by positivity) _)

@[simp]
theorem horizDerivCLM_apply {N N₁ N₂ p q : ℕ}
    (D : Worldsheet →L[ℝ] (VertTangent N N₁ N₂ [⋀^Fin p]→L[ℝ] (Worldsheet [⋀^Fin q]→L[ℝ] ℂ))) :
    horizDerivCLM D = ((-1 : ℝ) ^ p) • horizDerivAux D :=
  rfl

/-- Horizontal differential $d : \Omega^{p, q} \to \Omega^{p, q + 1}$ with Dickey's Koszul sign
$(-1)^p$ ensuring $\delta d = -d\delta$. -/
def horizDeriv {N N₁ N₂ p q : ℕ} (α : BicomplexForm N N₁ N₂ p q) :
    BicomplexForm N N₁ N₂ p (q + 1) :=
  fun x u ↦ horizDerivCLM (fderiv ℝ (fun y ↦ α y u) x)

theorem horizDeriv_apply {N N₁ N₂ p q : ℕ} (α : BicomplexForm N N₁ N₂ p q)
    (x : Worldsheet) (u : VertTangent N N₁ N₂)
    (v : Fin p → VertTangent N N₁ N₂) (w : Fin (q + 1) → Worldsheet) :
    horizDeriv α x u v w =
      (-1 : ℝ) ^ p * ∑ j : Fin (q + 1),
        (-1 : ℝ) ^ j.val * (fderiv ℝ (fun y ↦ α y u) x (w j) v) (j.removeNth w) := by
  simp [horizDeriv]

/-- When $y \mapsto \alpha(y, u)$ is differentiable at $x$, `horizDeriv α x u v` agrees with
`(-1)^p • extDeriv (fun y ↦ α y u v) x`. -/
theorem horizDeriv_eq_smul_extDeriv {N N₁ N₂ p q : ℕ} {α : BicomplexForm N N₁ N₂ p q}
    {x : Worldsheet} {u : VertTangent N N₁ N₂}
    (hα : DifferentiableAt ℝ (fun y ↦ α y u) x)
    (v : Fin p → VertTangent N N₁ N₂) :
    horizDeriv α x u v = ((-1 : ℝ) ^ p) • extDeriv (fun y ↦ α y u v) x := by
  ext w
  rw [horizDeriv_apply, ContinuousAlternatingMap.smul_apply]
  have h1 :=
    (ContinuousAlternatingMap.apply ℝ (VertTangent N N₁ N₂)
      (Worldsheet [⋀^Fin q]→L[ℝ] ℂ) v).hasFDerivAt.comp x hα.hasFDerivAt
  have h1_diff : DifferentiableAt ℝ (fun y ↦ α y u v) x := h1.differentiableAt
  have hcomp (j : Fin (q + 1)) :
      fderiv ℝ (fun y ↦ α y u v (j.removeNth w)) x (w j) =
        (fderiv ℝ (fun y ↦ α y u) x (w j) v) (j.removeNth w) := by
    have h2 :=
      (ContinuousAlternatingMap.apply ℝ Worldsheet ℂ (j.removeNth w)).hasFDerivAt.comp x h1
    exact DFunLike.congr_fun h2.fderiv (w j)
  rw [extDeriv_apply h1_diff w]
  simp_rw [hcomp]
  simp only [Complex.real_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast
  ring

/-- Vertical interior product $X \lrcorner \alpha : \Omega^{p, q}$ of a vertical vector field
$X$ with a $(p + 1, q)$-form $\alpha$. -/
def vertInteriorProd {N N₁ N₂ p q : ℕ}
    (X : VertTangent N N₁ N₂ → VertTangent N N₁ N₂)
    (α : BicomplexForm N N₁ N₂ (p + 1) q) :
    BicomplexForm N N₁ N₂ p q :=
  fun x u ↦ (α x u).curryLeft (X u)

@[simp, grind =]
theorem vertInteriorProd_apply {N N₁ N₂ p q : ℕ}
    (X : VertTangent N N₁ N₂ → VertTangent N N₁ N₂)
    (α : BicomplexForm N N₁ N₂ (p + 1) q)
    (x : Worldsheet) (u : VertTangent N N₁ N₂)
    (v : Fin p → VertTangent N N₁ N₂) :
    vertInteriorProd X α x u v = α x u (Matrix.vecCons (X u) v) :=
  rfl

private lemma fderiv_add_apply' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    fderiv ℝ (fun y ↦ f y + g y) x v = fderiv ℝ f x v + fderiv ℝ g x v := by
  rw [fderiv_fun_add hf hg, add_apply]

private lemma fderiv_mul_const_apply' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x) (c : ℂ) (v : E) :
    fderiv ℝ (fun y ↦ f y * c) x v = fderiv ℝ f x v * c := by
  rw [fderiv_mul_const hf, smul_apply, smul_eq_mul, mul_comm]

private lemma fderiv_const_mul_apply' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} {x : E} (c : ℂ) (hf : DifferentiableAt ℝ f x) (v : E) :
    fderiv ℝ (fun y ↦ c * f y) x v = c * fderiv ℝ f x v := by
  rw [fderiv_const_mul hf, smul_apply, smul_eq_mul]

private lemma fderiv_sum_apply' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {f : ι → E → ℂ} {x : E}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (v : E) :
    fderiv ℝ (fun y ↦ ∑ i ∈ s, f i y) x v = ∑ i ∈ s, fderiv ℝ (f i) x v := by
  rw [fderiv_fun_sum hf, sum_apply]

private lemma fderiv_line_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℂ} {z₀ : E} (hh : DifferentiableAt ℝ h z₀) (dz : E) :
    fderiv ℝ (fun t : ℝ ↦ h (z₀ + t • dz)) 0 1 = fderiv ℝ h z₀ dz := by
  have hh0 : DifferentiableAt ℝ h (z₀ + (0 : ℝ) • dz) := by simpa using hh
  have hlin : HasFDerivAt (fun t : ℝ ↦ z₀ + t • dz)
      (0 + (ContinuousLinearMap.id ℝ ℝ).smulRight dz) 0 :=
    (hasFDerivAt_const z₀ (0 : ℝ)).add ((hasFDerivAt_id (0 : ℝ)).smul_const dz)
  have hc := DFunLike.congr_fun (hh0.hasFDerivAt.comp (0 : ℝ) hlin).fderiv 1
  refine hc.trans ?_
  erw [ContinuousLinearMap.comp_apply]
  simp

/-- Anticommutation $\delta(d\alpha) = -d(\delta\alpha)$ of the vertical and horizontal
differentials in the variational bicomplex for any $C^2$ $(p, q)$-form $\alpha$. -/
theorem vertDeriv_horizDeriv_anticomm {N N₁ N₂ p q : ℕ}
    {α : BicomplexForm N N₁ N₂ p q}
    (hα : ContDiff ℝ 2 (Function.uncurry α)) :
    vertDeriv (horizDeriv α) = -horizDeriv (vertDeriv α) := by
  ext x u v w
  have hα_pt (v' : Fin p → VertTangent N N₁ N₂) (w' : Fin q → Worldsheet) :
      ContDiff ℝ 2 (fun z : Worldsheet × VertTangent N N₁ N₂ ↦ α z.1 z.2 v' w') :=
    (ContinuousAlternatingMap.apply ℝ Worldsheet ℂ w').contDiff.comp
      ((ContinuousAlternatingMap.apply ℝ (VertTangent N N₁ N₂)
        (Worldsheet [⋀^Fin q]→L[ℝ] ℂ) v').contDiff.comp hα)
  have hα_x (u' : VertTangent N N₁ N₂) : ContDiff ℝ 2 (fun y : Worldsheet ↦ α y u') :=
    hα.comp (contDiff_id.prodMk contDiff_const)
  have hα_u (y : Worldsheet) : ContDiff ℝ 2 (fun u' : VertTangent N N₁ N₂ ↦ α y u') :=
    hα.comp (contDiff_const.prodMk contDiff_id)
  have hh_diff : DifferentiableAt ℝ (horizDeriv α x) u := by
    have hα_swap : ContDiff ℝ 2 (Function.uncurry fun u' y ↦ α y u') :=
      hα.comp (contDiff_snd.prodMk contDiff_fst)
    have hfd := hα_swap.fderiv (contDiff_const (c := x)) (n := 1) le_rfl
    exact horizDerivCLM.differentiableAt.comp u ((hfd.differentiable one_ne_zero).differentiableAt)
  have hv_diff (y : Worldsheet) : DifferentiableAt ℝ (α y) u :=
    ((hα_u y).differentiable two_ne_zero).differentiableAt
  have hv_y_diff : DifferentiableAt ℝ (fun y ↦ vertDeriv α y u) x := by
    have hfd := hα.fderiv (contDiff_const (c := u)) (n := 1) le_rfl
    exact ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (VertTangent N N₁ N₂)
      (Worldsheet [⋀^Fin q]→L[ℝ] ℂ)).differentiableAt.comp x
      ((hfd.differentiable one_ne_zero).differentiableAt))
  have hextd_eval {k : ℕ} (s : Fin (p + 1) → Worldsheet [⋀^Fin k]→L[ℝ] ℂ)
      (w' : Fin k → Worldsheet) :
      (∑ i : Fin (p + 1), (-1 : ℤ) ^ i.val • s i) w' =
        ∑ i : Fin (p + 1), (-1 : ℝ) ^ i.val * (s i w') := by
    let ev := ContinuousAlternatingMap.apply ℝ Worldsheet ℂ w'
    change ev (∑ i : Fin (p + 1), (-1 : ℤ) ^ i.val • s i) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_zsmul, zsmul_eq_mul]
    push_cast
    rfl
  have hextd_h : extDeriv (horizDeriv α x) u v =
      ∑ i : Fin (p + 1), (-1 : ℤ) ^ i.val •
        fderiv ℝ (fun u' ↦ horizDeriv α x u' (i.removeNth v)) u (v i) :=
    extDeriv_apply hh_diff v
  rw [vertDeriv_apply, Pi.neg_apply, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.neg_apply, horizDeriv_apply]
  erw [hextd_h]
  rw [hextd_eval]
  have hdiff_j (i : Fin (p + 1)) (j : Fin (q + 1)) :
      DifferentiableAt ℝ
        (fun u' ↦ fderiv ℝ (fun y ↦ α y u' (i.removeNth v) (j.removeNth w)) x (w j)) u := by
    have hpt_swap : ContDiff ℝ 2
        (Function.uncurry fun u' y ↦ α y u' (i.removeNth v) (j.removeNth w)) :=
      (hα_pt (i.removeNth v) (j.removeNth w)).comp (contDiff_snd.prodMk contDiff_fst)
    exact ((hpt_swap.fderiv_apply contDiff_const contDiff_const (n := 1) le_rfl).differentiable
      one_ne_zero).differentiableAt
  have hdiff_i (i : Fin (p + 1)) (j : Fin (q + 1)) :
      DifferentiableAt ℝ
        (fun y ↦ fderiv ℝ (fun u' ↦ α y u' (i.removeNth v) (j.removeNth w)) u (v i)) x :=
    (((hα_pt (i.removeNth v) (j.removeNth w)).fderiv_apply contDiff_const contDiff_const
      (n := 1) le_rfl).differentiable one_ne_zero).differentiableAt
  have hlhs_term (i : Fin (p + 1)) :
      (-1 : ℝ) ^ i.val * fderiv ℝ (fun u' ↦ horizDeriv α x u' (i.removeNth v)) u (v i) w =
        (-1 : ℝ) ^ p * ∑ j : Fin (q + 1),
          (-1 : ℝ) ^ i.val * (-1 : ℝ) ^ j.val *
            fderiv ℝ (fun u' ↦ fderiv ℝ (fun y ↦ α y u' (i.removeNth v) (j.removeNth w))
              x (w j)) u (v i) := by
    have hfn : (fun u' ↦ horizDeriv α x u' (i.removeNth v) w) =
        fun u' ↦ ((-1 : ℝ) ^ p : ℂ) * ∑ j : Fin (q + 1),
          ((-1 : ℝ) ^ j.val : ℂ) *
            fderiv ℝ (fun y ↦ α y u' (i.removeNth v) (j.removeNth w)) x (w j) := by
      ext u'
      rw [horizDeriv_apply]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      have h1 := (ContinuousAlternatingMap.apply ℝ (VertTangent N N₁ N₂)
        (Worldsheet [⋀^Fin q]→L[ℝ] ℂ) (i.removeNth v)).hasFDerivAt.comp x
        ((hα_x u').differentiable two_ne_zero).differentiableAt.hasFDerivAt
      have h2 := (ContinuousAlternatingMap.apply ℝ Worldsheet ℂ
        (j.removeNth w)).hasFDerivAt.comp x h1
      exact (DFunLike.congr_fun h2.fderiv (w j)).symm
    have hev : fderiv ℝ (fun u' ↦ horizDeriv α x u' (i.removeNth v)) u (v i) w =
        fderiv ℝ (fun u' ↦ horizDeriv α x u' (i.removeNth v) w) u (v i) := by
      have h1 := (ContinuousAlternatingMap.apply ℝ (VertTangent N N₁ N₂)
        (Worldsheet [⋀^Fin (q + 1)]→L[ℝ] ℂ) (i.removeNth v)).hasFDerivAt.comp u hh_diff.hasFDerivAt
      have h2 := (ContinuousAlternatingMap.apply ℝ Worldsheet ℂ w).hasFDerivAt.comp u
        h1.differentiableAt.hasFDerivAt
      exact (DFunLike.congr_fun h2.fderiv (v i)).symm
    rw [hev, hfn]
    have hsum_diff : DifferentiableAt ℝ (fun u' ↦ ∑ j : Fin (q + 1),
        ((-1 : ℝ) ^ j.val : ℂ) *
          fderiv ℝ (fun y ↦ α y u' (i.removeNth v) (j.removeNth w)) x (w j)) u :=
      DifferentiableAt.fun_sum fun j _ ↦ (hdiff_j i j).const_mul _
    erw [fderiv_const_mul_apply' _ hsum_diff (v i),
      fderiv_sum_apply' Finset.univ (fun j _ ↦ (hdiff_j i j).const_mul _) (v i)]
    have hsum_eq :
        (∑ j : Fin (q + 1),
          fderiv ℝ (fun u' ↦ ((-1 : ℝ) ^ j.val : ℂ) *
            fderiv ℝ (fun y ↦ α y u' (i.removeNth v) (j.removeNth w)) x (w j)) u (v i)) =
        ∑ j : Fin (q + 1),
          ((-1 : ℝ) ^ j.val : ℂ) *
            fderiv ℝ (fun u' ↦ fderiv ℝ (fun y ↦ α y u' (i.removeNth v) (j.removeNth w)) x (w j))
              u (v i) :=
      Finset.sum_congr rfl fun j _ ↦ fderiv_const_mul_apply' _ (hdiff_j i j) (v i)
    erw [hsum_eq]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hrhs_term (j : Fin (q + 1)) :
      (-1 : ℝ) ^ j.val * (fderiv ℝ (fun y ↦ vertDeriv α y u) x (w j) v) (j.removeNth w) =
        ∑ i : Fin (p + 1),
          (-1 : ℝ) ^ i.val * (-1 : ℝ) ^ j.val *
            fderiv ℝ (fun y ↦ fderiv ℝ (fun u' ↦ α y u' (i.removeNth v) (j.removeNth w))
              u (v i)) x (w j) := by
    have hfn : (fun y ↦ vertDeriv α y u v (j.removeNth w)) =
        fun y ↦ ∑ i : Fin (p + 1),
          (-1 : ℝ) ^ i.val *
            fderiv ℝ (fun u' ↦ α y u' (i.removeNth v) (j.removeNth w)) u (v i) := by
      ext y
      have hextd : extDeriv (α y) u v =
          ∑ i : Fin (p + 1), (-1 : ℤ) ^ i.val •
            fderiv ℝ (fun u' ↦ α y u' (i.removeNth v)) u (v i) :=
        extDeriv_apply (hv_diff y) v
      rw [vertDeriv_apply]
      erw [hextd]
      rw [hextd_eval]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      have h1 := (ContinuousAlternatingMap.apply ℝ (VertTangent N N₁ N₂)
        (Worldsheet [⋀^Fin q]→L[ℝ] ℂ) (i.removeNth v)).hasFDerivAt.comp u
        (hv_diff y).hasFDerivAt
      have h2 := (ContinuousAlternatingMap.apply ℝ Worldsheet ℂ
        (j.removeNth w)).hasFDerivAt.comp u h1.differentiableAt.hasFDerivAt
      exact (DFunLike.congr_fun h2.fderiv (v i)).symm
    have hev : (fderiv ℝ (fun y ↦ vertDeriv α y u) x (w j) v) (j.removeNth w) =
        fderiv ℝ (fun y ↦ vertDeriv α y u v (j.removeNth w)) x (w j) := by
      have h1 := (ContinuousAlternatingMap.apply ℝ (VertTangent N N₁ N₂)
        (Worldsheet [⋀^Fin q]→L[ℝ] ℂ) v).hasFDerivAt.comp x hv_y_diff.hasFDerivAt
      have h2 := (ContinuousAlternatingMap.apply ℝ Worldsheet ℂ (j.removeNth w)).hasFDerivAt.comp x
        h1
      exact (DFunLike.congr_fun h2.fderiv (w j)).symm
    rw [hev, hfn, fderiv_fun_sum fun i _ ↦ (hdiff_i i j).const_mul _]
    simp only [sum_apply, fderiv_const_mul (hdiff_i _ j),
      smul_apply, Finset.mul_sum, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hsymm (i : Fin (p + 1)) (j : Fin (q + 1)) :
      fderiv ℝ (fun u' ↦ fderiv ℝ (fun y ↦ α y u' (i.removeNth v) (j.removeNth w)) x (w j))
        u (v i) =
      fderiv ℝ (fun y ↦ fderiv ℝ (fun u' ↦ α y u' (i.removeNth v) (j.removeNth w)) u (v i))
        x (w j) := by
    let f : Worldsheet × VertTangent N N₁ N₂ → ℂ :=
      fun z ↦ α z.1 z.2 (i.removeNth v) (j.removeNth w)
    have hf : ContDiff ℝ 2 f := hα_pt (i.removeNth v) (j.removeNth w)
    let g : ℝ × ℝ → ℂ := fun r ↦ f (x + r.1 • w j, u + r.2 • v i)
    have hg : ContDiff ℝ 2 g :=
      hf.comp ((contDiff_const.add (contDiff_fst.smul contDiff_const)).prodMk
        (contDiff_const.add (contDiff_snd.smul contDiff_const)))
    have hg1 : Differentiable ℝ (fderiv ℝ g) :=
      (hg.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
    have hsliceL :
        fderiv ℝ (fun u' ↦ fderiv ℝ (fun y ↦ f (y, u')) x (w j)) u (v i) =
          fderiv ℝ (fun t : ℝ ↦ fderiv ℝ (fun s : ℝ ↦ g (s, t)) 0 1) 0 1 := by
      have hfun : (fun t : ℝ ↦ fderiv ℝ (fun y ↦ f (y, u + t • v i)) x (w j)) =
          fun t : ℝ ↦ fderiv ℝ (fun s : ℝ ↦ g (s, t)) 0 1 := by
        ext t
        have hx_diff : DifferentiableAt ℝ (fun y ↦ f (y, u + t • v i)) x :=
          ((hf.comp (contDiff_id.prodMk contDiff_const)).differentiable
            two_ne_zero).differentiableAt
        exact (fderiv_line_slice hx_diff (w j)).symm
      dsimp only [f]
      erw [← fderiv_line_slice (hdiff_j i j) (v i)]
      exact congrArg (fun h ↦ fderiv ℝ h 0 1) hfun
    have hsliceR :
        fderiv ℝ (fun y ↦ fderiv ℝ (fun u' ↦ f (y, u')) u (v i)) x (w j) =
          fderiv ℝ (fun s : ℝ ↦ fderiv ℝ (fun t : ℝ ↦ g (s, t)) 0 1) 0 1 := by
      have hfun : (fun s : ℝ ↦ fderiv ℝ (fun u' ↦ f (x + s • w j, u')) u (v i)) =
          fun s : ℝ ↦ fderiv ℝ (fun t : ℝ ↦ g (s, t)) 0 1 := by
        ext s
        have hu_diff : DifferentiableAt ℝ (fun u' ↦ f (x + s • w j, u')) u :=
          ((hf.comp (contDiff_const.prodMk contDiff_id)).differentiable
            two_ne_zero).differentiableAt
        exact (fderiv_line_slice hu_diff (v i)).symm
      dsimp only [f]
      erw [← fderiv_line_slice (hdiff_i i j) (w j)]
      exact congrArg (fun h ↦ fderiv ℝ h 0 1) hfun
    rw [hsliceL, hsliceR]
    have hgL : (fun t : ℝ ↦ fderiv ℝ (fun s : ℝ ↦ g (s, t)) 0 1) =
        fun t : ℝ ↦ fderiv ℝ g (0, t) (1, 0) := by
      ext t
      have hd := ((hg.differentiable two_ne_zero).differentiableAt.hasFDerivAt.comp (0 : ℝ)
        ((hasFDerivAt_id (0 : ℝ)).prodMk (hasFDerivAt_const t (0 : ℝ)))).fderiv
      erw [hd]
      simp
    have hgR : (fun s : ℝ ↦ fderiv ℝ (fun t : ℝ ↦ g (s, t)) 0 1) =
        fun s : ℝ ↦ fderiv ℝ g (s, 0) (0, 1) := by
      ext s
      have hd := ((hg.differentiable two_ne_zero).differentiableAt.hasFDerivAt.comp (0 : ℝ)
        ((hasFDerivAt_const s (0 : ℝ)).prodMk (hasFDerivAt_id (0 : ℝ)))).fderiv
      erw [hd]
      simp
    rw [hgL, hgR]
    have hdL :
        fderiv ℝ (fun t : ℝ ↦ fderiv ℝ g (0, t) (1, 0)) 0 1 =
          fderiv ℝ (fderiv ℝ g) (0, 0) (0, 1) (1, 0) := by
      have hcomp := (hg1.differentiableAt.hasFDerivAt.comp (0 : ℝ)
        ((hasFDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasFDerivAt_id (0 : ℝ)))).fderiv
      have happ := fderiv_clm_apply
        (hg1.differentiableAt.comp (0 : ℝ) ((differentiableAt_const (0 : ℝ)).prodMk
          differentiableAt_id))
        (differentiableAt_const ((1 : ℝ), (0 : ℝ)))
      erw [happ, hcomp]
      simp
    have hdR :
        fderiv ℝ (fun s : ℝ ↦ fderiv ℝ g (s, 0) (0, 1)) 0 1 =
          fderiv ℝ (fderiv ℝ g) (0, 0) (1, 0) (0, 1) := by
      have hcomp := (hg1.differentiableAt.hasFDerivAt.comp (0 : ℝ)
        ((hasFDerivAt_id (0 : ℝ)).prodMk (hasFDerivAt_const (0 : ℝ) (0 : ℝ)))).fderiv
      have happ := fderiv_clm_apply
        (hg1.differentiableAt.comp (0 : ℝ) (differentiableAt_id.prodMk
          (differentiableAt_const (0 : ℝ))))
        (differentiableAt_const ((0 : ℝ), (1 : ℝ)))
      erw [happ, hcomp]
      simp
    rw [hdR, hdL]
    exact (hg.contDiffAt.isSymmSndFDerivAt (by simp)) (0, 1) (1, 0)
  simp_rw [hlhs_term, hrhs_term, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsum_symm :
      (∑ j : Fin (q + 1), ∑ i : Fin (p + 1),
          ((-1 : ℝ) : ℂ) ^ i.val * ((-1 : ℝ) : ℂ) ^ j.val *
            fderiv ℝ (fun u' ↦ fderiv ℝ (fun y ↦ α y u' (i.removeNth v) (j.removeNth w))
              x (w j)) u (v i)) =
      ∑ j : Fin (q + 1), ∑ i : Fin (p + 1),
          ((-1 : ℝ) : ℂ) ^ i.val * ((-1 : ℝ) : ℂ) ^ j.val *
            fderiv ℝ (fun y ↦ fderiv ℝ (fun u' ↦ α y u' (i.removeNth v) (j.removeNth w))
              u (v i)) x (w j) :=
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hsymm i j]
  rw [hsum_symm, pow_succ]
  simp only [Complex.ofReal_neg, Complex.ofReal_one]
  ring

/-- Anticommutation $X \lrcorner (Y \lrcorner \alpha) = -Y \lrcorner (X \lrcorner \alpha)$ of
vertical interior products. -/
theorem vertInteriorProd_anticomm {N N₁ N₂ p q : ℕ}
    (X Y : VertTangent N N₁ N₂ → VertTangent N N₁ N₂)
    (α : BicomplexForm N N₁ N₂ (p + 2) q) :
    vertInteriorProd X (vertInteriorProd Y α) =
      -vertInteriorProd Y (vertInteriorProd X α) := by
  ext x u v
  simp only [vertInteriorProd_apply, Pi.neg_apply, ContinuousAlternatingMap.neg_apply]
  have hswap : Matrix.vecCons (Y u) (Matrix.vecCons (X u) v) =
      (Matrix.vecCons (X u) (Matrix.vecCons (Y u) v)) ∘ Equiv.swap 0 1 := by
    funext k
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · rcases eq_or_ne k 1 with rfl | hk1
      · simp
      · have hsw : Equiv.swap (0 : Fin (p + 2)) 1 k = k :=
          Equiv.swap_apply_of_ne_of_ne hk0 hk1
        rw [Function.comp_apply, hsw]
        obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hk0
        have hj0 : j ≠ 0 := fun h ↦ hk1 (by simp [h])
        obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero hj0
        simp
  rw [hswap]
  exact DFunLike.congr_fun ((α x u).toAlternatingMap.map_swap _ Fin.zero_ne_one) _

end VariationalBicomplex

/-! ### 2. Multisymplectic Form and Kirillov–Kostant–Souriau Orbit Pullback -/

section Multisymplectic

/-- Matrix adjoint action $M C M^{-1}$ extended to the ambient matrix space via `Ring.inverse`. -/
def matrixAdjointOrbit {N : ℕ} (M C : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  M * C * Ring.inverse M

@[simp]
theorem matrixAdjointOrbit_unit {N : ℕ} (g : Matrix.GeneralLinearGroup (Fin N) ℂ)
    (C : Matrix (Fin N) (Fin N) ℂ) :
    matrixAdjointOrbit g.1 C = adjointOrbit g C := by
  simp [matrixAdjointOrbit, adjointOrbit_def]

/-- Dressed defect matrix $U_m = \phi_m U_m^{(0)} \phi_m^{-1}$ extended to `VertTangent`. -/
def vertDressedU {N N₁ N₂ : ℕ} (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (u : VertTangent N N₁ N₂) (m : Fin N₁) : Matrix (Fin N) (Fin N) ℂ :=
  matrixAdjointOrbit (u.1 m) (U₀_orb m)

/-- Dressed defect matrix $V_n = \psi_n V_n^{(0)} \psi_n^{-1}$ extended to `VertTangent`. -/
def vertDressedV {N N₁ N₂ : ℕ} (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (u : VertTangent N N₁ N₂) (n : Fin N₂) : Matrix (Fin N) (Fin N) ℂ :=
  matrixAdjointOrbit (u.2 n) (V₀_orb n)

@[simp]
theorem vertDressedU_fieldConfig {N N₁ N₂ : ℕ} (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (cfg : FieldConfig N N₁ N₂) (m : Fin N₁) :
    vertDressedU U₀_orb (fieldConfigToMatrix cfg) m = dressedU U₀_orb cfg.1 m := by
  simp [vertDressedU]

@[simp]
theorem vertDressedV_fieldConfig {N N₁ N₂ : ℕ} (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (cfg : FieldConfig N N₁ N₂) (n : Fin N₂) :
    vertDressedV V₀_orb (fieldConfigToMatrix cfg) n = dressedV V₀_orb cfg.2 n := by
  simp [vertDressedV]

theorem differentiableAt_matrixAdjointOrbit {N : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin N) ℂ) (C : Matrix (Fin N) (Fin N) ℂ) :
    DifferentiableAt ℝ (fun M ↦ matrixAdjointOrbit M C) g.1 :=
  differentiableAt_matrix_mul
    (differentiableAt_matrix_mul differentiableAt_id (differentiableAt_const C))
    (differentiableAt_matrix_ringInverse g)

theorem fderiv_matrixAdjointOrbit_apply {N : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin N) ℂ) (C V : Matrix (Fin N) (Fin N) ℂ) :
    fderiv ℝ (fun M ↦ matrixAdjointOrbit M C) g.1 V =
      (V * (g⁻¹).1) * adjointOrbit g C - adjointOrbit g C * (V * (g⁻¹).1) := by
  have hd1 : DifferentiableAt ℝ (fun M ↦ M * C) g.1 := (matrixMulRightCLM C).differentiableAt
  have hd2 := differentiableAt_matrix_ringInverse g
  have hm := fderiv_matrix_mul_apply hd1 hd2 V
  have hr : fderiv ℝ (fun M ↦ M * C) g.1 V = V * C :=
    DFunLike.congr_fun (matrixMulRightCLM C).fderiv V
  erw [show (fun M ↦ matrixAdjointOrbit M C) = fun M ↦ (M * C) * Ring.inverse M from rfl,
    hm, hr, fderiv_matrix_ringInverse_apply g V]
  have hinv : Ring.inverse g.1 = (g⁻¹).1 := Ring.inverse_unit g
  have hunit : (g⁻¹).1 * g.1 = 1 := Units.inv_mul g
  rw [hinv, adjointOrbit_def, Matrix.mul_neg]
  calc
    -(g.1 * C * ((g⁻¹).1 * V * (g⁻¹).1)) + V * C * (g⁻¹).1
        = V * ((g⁻¹).1 * g.1) * C * (g⁻¹).1 - g.1 * C * (g⁻¹).1 * (V * (g⁻¹).1) := by
          rw [hunit, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
          abel
    _ = (V * (g⁻¹).1) * (g.1 * C * (g⁻¹).1) - g.1 * C * (g⁻¹).1 * (V * (g⁻¹).1) := by
          simp only [Matrix.mul_assoc]

/-- Vertical variation $\delta U_m = [\delta\phi_m \phi_m^{-1}, U_m]$ of the dressed defect
matrices $U_m = \phi_m U_m^{(0)} \phi_m^{-1}$. -/
theorem vertDeriv_dressedU {N N₁ N₂ : ℕ} (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (cfg : FieldConfig N N₁ N₂) (m : Fin N₁) (δv : VertTangent N N₁ N₂) :
    fderiv ℝ (fun u ↦ vertDressedU U₀_orb u m) (fieldConfigToMatrix cfg) δv =
      rightCurrentPhi cfg.1 m ![δv] * dressedU U₀_orb cfg.1 m -
        dressedU U₀_orb cfg.1 m * rightCurrentPhi cfg.1 m ![δv] := by
  let projM : VertTangent N N₁ N₂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N₁ ↦ Matrix (Fin N) (Fin N) ℂ) m).comp
      (ContinuousLinearMap.fst ℝ (Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
        (Fin N₂ → Matrix (Fin N) (Fin N) ℂ))
  have h := DFunLike.congr_fun
    (((differentiableAt_matrixAdjointOrbit (cfg.1 m) (U₀_orb m)).hasFDerivAt.comp
      (fieldConfigToMatrix cfg) projM.hasFDerivAt).fderiv) δv
  change fderiv ℝ ((fun M ↦ matrixAdjointOrbit M (U₀_orb m)) ∘ projM)
    (fieldConfigToMatrix cfg) δv = _
  erw [h]
  change fderiv ℝ (fun M ↦ matrixAdjointOrbit M (U₀_orb m)) (cfg.1 m).1 (δv.1 m) = _
  rw [fderiv_matrixAdjointOrbit_apply]
  simp

/-- Vertical variation $\delta V_n = [\delta\psi_n \psi_n^{-1}, V_n]$ of the dressed defect
matrices $V_n = \psi_n V_n^{(0)} \psi_n^{-1}$. -/
theorem vertDeriv_dressedV {N N₁ N₂ : ℕ} (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (cfg : FieldConfig N N₁ N₂) (n : Fin N₂) (δv : VertTangent N N₁ N₂) :
    fderiv ℝ (fun u ↦ vertDressedV V₀_orb u n) (fieldConfigToMatrix cfg) δv =
      rightCurrentPsi cfg.2 n ![δv] * dressedV V₀_orb cfg.2 n -
        dressedV V₀_orb cfg.2 n * rightCurrentPsi cfg.2 n ![δv] := by
  let projN : VertTangent N N₁ N₂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N₂ ↦ Matrix (Fin N) (Fin N) ℂ) n).comp
      (ContinuousLinearMap.snd ℝ (Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
        (Fin N₂ → Matrix (Fin N) (Fin N) ℂ))
  have h := DFunLike.congr_fun
    (((differentiableAt_matrixAdjointOrbit (cfg.2 n) (V₀_orb n)).hasFDerivAt.comp
      (fieldConfigToMatrix cfg) projN.hasFDerivAt).fderiv) δv
  change fderiv ℝ ((fun M ↦ matrixAdjointOrbit M (V₀_orb n)) ∘ projN)
    (fieldConfigToMatrix cfg) δv = _
  erw [h]
  change fderiv ℝ (fun M ↦ matrixAdjointOrbit M (V₀_orb n)) (cfg.2 n).1 (δv.2 n) = _
  rw [fderiv_matrixAdjointOrbit_apply]
  simp

/-- Jet-space extension of `lagrangianDensityZM` to `(u₀, uEta, uXi)` in `VertTangent`. -/
def vertJetLagrangianDensityZM {N N₁ N₂ : ℕ} (a : Fin N₁ → ℂ) (b : Fin N₂ → ℂ)
    (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (u₀ uEta uXi : VertTangent N N₁ N₂) : ℂ :=
  Matrix.trace (
    (∑ m : Fin N₁, Ring.inverse (u₀.1 m) * uEta.1 m * U₀_orb m) -
    (∑ n : Fin N₂, Ring.inverse (u₀.2 n) * uXi.2 n * V₀_orb n) -
    (∑ m : Fin N₁, ∑ n : Fin N₂,
      (a m - b n)⁻¹ • (vertDressedU U₀_orb u₀ m * vertDressedV V₀_orb u₀ n)))

/-- Definitional unfolding of `vertJetLagrangianDensityZM`. -/
theorem vertJetLagrangianDensityZM_def {N N₁ N₂ : ℕ} (a : Fin N₁ → ℂ) (b : Fin N₂ → ℂ)
    (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (u₀ uEta uXi : VertTangent N N₁ N₂) :
    vertJetLagrangianDensityZM a b U₀_orb V₀_orb u₀ uEta uXi =
      Matrix.trace ((∑ m : Fin N₁, Ring.inverse (u₀.1 m) * uEta.1 m * U₀_orb m) -
        (∑ n : Fin N₂, Ring.inverse (u₀.2 n) * uXi.2 n * V₀_orb n) -
        ∑ m : Fin N₁, ∑ n : Fin N₂,
          (a m - b n)⁻¹ • (vertDressedU U₀_orb u₀ m * vertDressedV V₀_orb u₀ n)) := rfl

/-- Ambient extension of the Maurer–Cartan 1-form $\phi_m^{-1} \delta\phi_m$ to `VertTangent` via
`Ring.inverse`. -/
def vertMCPhi {N N₁ N₂ : ℕ} (u : VertTangent N N₁ N₂) (m : Fin N₁) :
    VertTangent N N₁ N₂ [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (VertTangent N N₁ N₂)
    (Matrix (Fin N) (Fin N) ℂ) (0 : Fin 1)
    ((matrixMulBL (Ring.inverse (u.1 m))).comp
      ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin N₁ ↦ Matrix (Fin N) (Fin N) ℂ) m).comp
        (ContinuousLinearMap.fst ℝ (Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
          (Fin N₂ → Matrix (Fin N) (Fin N) ℂ))))

@[simp]
theorem vertMCPhi_apply {N N₁ N₂ : ℕ} (u : VertTangent N N₁ N₂) (m : Fin N₁)
    (v : Fin 1 → VertTangent N N₁ N₂) :
    vertMCPhi u m v = Ring.inverse (u.1 m) * (v 0).1 m :=
  rfl

/-- Ambient extension of the Maurer–Cartan 1-form $\psi_n^{-1} \delta\psi_n$ to `VertTangent` via
`Ring.inverse`. -/
def vertMCPsi {N N₁ N₂ : ℕ} (u : VertTangent N N₁ N₂) (n : Fin N₂) :
    VertTangent N N₁ N₂ [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (VertTangent N N₁ N₂)
    (Matrix (Fin N) (Fin N) ℂ) (0 : Fin 1)
    ((matrixMulBL (Ring.inverse (u.2 n))).comp
      ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin N₂ ↦ Matrix (Fin N) (Fin N) ℂ) n).comp
        (ContinuousLinearMap.snd ℝ (Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
          (Fin N₂ → Matrix (Fin N) (Fin N) ℂ))))

@[simp]
theorem vertMCPsi_apply {N N₁ N₂ : ℕ} (u : VertTangent N N₁ N₂) (n : Fin N₂)
    (v : Fin 1 → VertTangent N N₁ N₂) :
    vertMCPsi u n v = Ring.inverse (u.2 n) * (v 0).2 n :=
  rfl

/-- Vertical $d\xi$-coefficient 1-form $\sum_m \mathrm{Tr}(\phi_m^{-1} \delta\phi_m U_m^{(0)})$ of
the multisymplectic potential. -/
def vertPotXi {N N₁ N₂ : ℕ} (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (u : VertTangent N N₁ N₂) : VertTangent N N₁ N₂ [⋀^Fin 1]→L[ℝ] ℂ :=
  ∑ m : Fin N₁, matrixTraceRCLM.compContinuousAlternatingMap
    ((matrixMulRightCLM (U₀_orb m)).compContinuousAlternatingMap (vertMCPhi u m))

@[simp]
theorem vertPotXi_apply {N N₁ N₂ : ℕ} (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (u : VertTangent N N₁ N₂) (v : Fin 1 → VertTangent N N₁ N₂) :
    vertPotXi U₀_orb u v =
      ∑ m : Fin N₁, Matrix.trace (Ring.inverse (u.1 m) * (v 0).1 m * U₀_orb m) := by
  simp [vertPotXi]

/-- Vertical $d\eta$-coefficient 1-form $\sum_n \mathrm{Tr}(\psi_n^{-1} \delta\psi_n V_n^{(0)})$ of
the multisymplectic potential. -/
def vertPotEta {N N₁ N₂ : ℕ} (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (u : VertTangent N N₁ N₂) : VertTangent N N₁ N₂ [⋀^Fin 1]→L[ℝ] ℂ :=
  ∑ n : Fin N₂, matrixTraceRCLM.compContinuousAlternatingMap
    ((matrixMulRightCLM (V₀_orb n)).compContinuousAlternatingMap (vertMCPsi u n))

@[simp]
theorem vertPotEta_apply {N N₁ N₂ : ℕ} (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (u : VertTangent N N₁ N₂) (v : Fin 1 → VertTangent N N₁ N₂) :
    vertPotEta V₀_orb u v =
      ∑ n : Fin N₂, Matrix.trace (Ring.inverse (u.2 n) * (v 0).2 n * V₀_orb n) := by
  simp [vertPotEta]

/-- Multisymplectic potential $(1, 1)$-form
$$\Omega^{(1)} = \sum_{m=1}^{N_1} \mathrm{Tr}(\phi_m^{-1} \delta\phi_m U_m^{(0)}) \wedge d\xi
  + \sum_{n=1}^{N_2} \mathrm{Tr}(\psi_n^{-1} \delta\psi_n V_n^{(0)}) \wedge d\eta.$$ -/
def multisymplecticPot {N N₁ N₂ : ℕ}
    (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ) :
    BicomplexForm N N₁ N₂ 1 1 :=
  bicomplexOuterWedge (vertPotXi U₀_orb) (fun _ ↦ horizDXi) +
    bicomplexOuterWedge (vertPotEta V₀_orb) (fun _ ↦ horizDEta)

@[simp, grind =]
theorem multisymplecticPot_fieldConfig_apply {N N₁ N₂ : ℕ}
    (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (x : Worldsheet) (cfg : FieldConfig N N₁ N₂)
    (δv : VertTangent N N₁ N₂) :
    multisymplecticPot U₀_orb V₀_orb x (fieldConfigToMatrix cfg) ![δv] =
      (∑ m : Fin N₁, Matrix.trace ((cfg.1 m)⁻¹.1 * δv.1 m * U₀_orb m)) • horizDXi +
      (∑ n : Fin N₂, Matrix.trace ((cfg.2 n)⁻¹.1 * δv.2 n * V₀_orb n)) • horizDEta := by
  ext w
  simp [multisymplecticPot]

/-- Vertical $d\xi$-coefficient 2-form $\omega_{(\xi)}$ of the multisymplectic form $\Omega$. -/
def vertSympXi {N N₁ N₂ : ℕ} (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (u : VertTangent N N₁ N₂) : VertTangent N N₁ N₂ [⋀^Fin 2]→L[ℝ] ℂ :=
  -∑ m : Fin N₁, matrixTraceRCLM.compContinuousAlternatingMap
    ((matrixMulRightCLM (U₀_orb m)).compContinuousAlternatingMap
      (ContinuousAlternatingMap.pairedWedge matrixMulBL matrixMulBL.continuous₂
        (vertMCPhi u m) (vertMCPhi u m)))

/-- Vertical $d\eta$-coefficient 2-form $\omega_{(\eta)}$ of the multisymplectic form $\Omega$. -/
def vertSympEta {N N₁ N₂ : ℕ} (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (u : VertTangent N N₁ N₂) : VertTangent N N₁ N₂ [⋀^Fin 2]→L[ℝ] ℂ :=
  -∑ n : Fin N₂, matrixTraceRCLM.compContinuousAlternatingMap
    ((matrixMulRightCLM (V₀_orb n)).compContinuousAlternatingMap
      (ContinuousAlternatingMap.pairedWedge matrixMulBL matrixMulBL.continuous₂
        (vertMCPsi u n) (vertMCPsi u n)))

/-- Multisymplectic $(2, 1)$-form
$$\Omega = -\sum_{m=1}^{N_1}
  \mathrm{Tr}(\phi_m^{-1} \delta\phi_m \wedge \phi_m^{-1} \delta\phi_m U_m^{(0)}) \wedge d\xi
  - \sum_{n=1}^{N_2}
  \mathrm{Tr}(\psi_n^{-1} \delta\psi_n \wedge \psi_n^{-1} \delta\psi_n V_n^{(0)}) \wedge d\eta.$$ -/
def multisymplecticForm {N N₁ N₂ : ℕ}
    (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ) :
    BicomplexForm N N₁ N₂ 2 1 :=
  bicomplexOuterWedge (vertSympXi U₀_orb) (fun _ ↦ horizDXi) +
    bicomplexOuterWedge (vertSympEta V₀_orb) (fun _ ↦ horizDEta)

@[simp, grind =]
theorem multisymplecticForm_fieldConfig_apply {N N₁ N₂ : ℕ}
    (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (x : Worldsheet) (cfg : FieldConfig N N₁ N₂)
    (δv₁ δv₂ : VertTangent N N₁ N₂) :
    multisymplecticForm U₀_orb V₀_orb x (fieldConfigToMatrix cfg) ![δv₁, δv₂] =
      (-∑ m : Fin N₁, Matrix.trace
        (ContinuousAlternatingMap.pairedWedge matrixMulBL matrixMulBL.continuous₂
          (maurerCartanPhi cfg.1 m) (maurerCartanPhi cfg.1 m) ![δv₁, δv₂] * U₀_orb m)) • horizDXi +
      (-∑ n : Fin N₂, Matrix.trace
        (ContinuousAlternatingMap.pairedWedge matrixMulBL matrixMulBL.continuous₂
          (maurerCartanPsi cfg.2 n) (maurerCartanPsi cfg.2 n) ![δv₁, δv₂] * V₀_orb n)) •
        horizDEta := by
  ext w
  have hphi (m : Fin N₁) : vertMCPhi (fieldConfigToMatrix cfg) m = maurerCartanPhi cfg.1 m := by
    ext v; simp [maurerCartanPhi]
  have hpsi (n : Fin N₂) : vertMCPsi (fieldConfigToMatrix cfg) n = maurerCartanPsi cfg.2 n := by
    ext v; simp [maurerCartanPsi]
  simp [multisymplecticForm, vertSympXi, vertSympEta, hphi, hpsi]

private def singleTermBicomplexCLM {N N₁ N₂ : ℕ}
    (proj : VertTangent N N₁ N₂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (hproj : ∀ u : VertTangent N N₁ N₂, ‖proj u‖ ≤ ‖u‖)
    (C : Matrix (Fin N) (Fin N) ℂ) (ω : Worldsheet [⋀^Fin 1]→L[ℝ] ℂ) :
    Matrix (Fin N) (Fin N) ℂ →L[ℝ]
      (VertTangent N N₁ N₂ [⋀^Fin 1]→L[ℝ] (Worldsheet [⋀^Fin 1]→L[ℝ] ℂ)) :=
  LinearMap.mkContinuous
    { toFun := fun M ↦
        ContinuousAlternatingMap.ofSubsingleton ℝ (VertTangent N N₁ N₂)
          (Worldsheet [⋀^Fin 1]→L[ℝ] ℂ) (0 : Fin 1)
          (((ContinuousLinearMap.id ℝ ℂ).smulRight ω).comp
            ((matrixTraceRCLM.comp (matrixMulRightCLM C)).comp ((matrixMulBL M).comp proj)))
      map_add' := fun M₁ M₂ ↦ by
        ext v w
        change Matrix.trace ((M₁ + M₂) * proj (v 0) * C) • ω w =
          Matrix.trace (M₁ * proj (v 0) * C) • ω w + Matrix.trace (M₂ * proj (v 0) * C) • ω w
        rw [Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, add_smul]
      map_smul' := fun c M ↦ by
        ext v w
        change Matrix.trace ((c • M) * proj (v 0) * C) • ω w =
          c • (Matrix.trace (M * proj (v 0) * C) • ω w)
        rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_assoc] }
    ((Fintype.card (Fin N) : ℝ) ^ 3 * ‖C‖ * ‖ω‖)
    (fun M ↦ by
      refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
      change ‖Matrix.trace (M * proj (v 0) * C) • ω w‖ ≤ _
      rw [norm_smul]
      have htr : ‖Matrix.trace (M * proj (v 0) * C)‖ ≤
          (Fintype.card (Fin N) : ℝ) * ‖M * proj (v 0) * C‖ := by
        calc
          ‖Matrix.trace (M * proj (v 0) * C)‖
              = ‖∑ i : Fin N, (M * proj (v 0) * C) i i‖ := rfl
          _ ≤ ∑ i : Fin N, ‖(M * proj (v 0) * C) i i‖ := norm_sum_le _ _
          _ ≤ ∑ _i : Fin N, ‖M * proj (v 0) * C‖ :=
                Finset.sum_le_sum fun i _ ↦ Matrix.norm_apply_le_norm _
          _ = (Fintype.card (Fin N) : ℝ) * ‖M * proj (v 0) * C‖ := by
                simp [nsmul_eq_mul]
      have hm1 : ‖M * proj (v 0) * C‖ ≤
          (Fintype.card (Fin N) : ℝ) * ‖M * proj (v 0)‖ * ‖C‖ := by
        rw [Matrix.norm_le_iff (by positivity)]
        intro i j
        simp only [Matrix.mul_apply]
        calc
          ‖∑ k : Fin N, (M * proj (v 0)) i k * C k j‖
              ≤ ∑ k : Fin N, ‖(M * proj (v 0)) i k * C k j‖ := norm_sum_le _ _
          _ ≤ ∑ _k : Fin N, ‖M * proj (v 0)‖ * ‖C‖ := by
                refine Finset.sum_le_sum fun k _ ↦ ?_
                rw [norm_mul]
                exact mul_le_mul (Matrix.norm_apply_le_norm _) (Matrix.norm_apply_le_norm _)
                  (norm_nonneg _) (norm_nonneg _)
          _ = (Fintype.card (Fin N) : ℝ) * ‖M * proj (v 0)‖ * ‖C‖ := by
                simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      have hm2 : ‖M * proj (v 0)‖ ≤ (Fintype.card (Fin N) : ℝ) * ‖M‖ * ‖proj (v 0)‖ := by
        rw [Matrix.norm_le_iff (by positivity)]
        intro i j
        simp only [Matrix.mul_apply]
        calc
          ‖∑ k : Fin N, M i k * proj (v 0) k j‖
              ≤ ∑ k : Fin N, ‖M i k * proj (v 0) k j‖ := norm_sum_le _ _
          _ ≤ ∑ _k : Fin N, ‖M‖ * ‖proj (v 0)‖ := by
                refine Finset.sum_le_sum fun k _ ↦ ?_
                rw [norm_mul]
                exact mul_le_mul (Matrix.norm_apply_le_norm M) (Matrix.norm_apply_le_norm _)
                  (norm_nonneg _) (norm_nonneg _)
          _ = (Fintype.card (Fin N) : ℝ) * ‖M‖ * ‖proj (v 0)‖ := by
                simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      have hp : ‖proj (v 0)‖ ≤ ‖v 0‖ := hproj (v 0)
      have hw : ‖ω w‖ ≤ ‖ω‖ * ∏ i, ‖w i‖ := ω.le_opNorm _
      have htot : ‖Matrix.trace (M * proj (v 0) * C)‖ ≤
          (Fintype.card (Fin N) : ℝ) ^ 3 * ‖C‖ * ‖M‖ * ‖v 0‖ := by
        calc
          ‖Matrix.trace (M * proj (v 0) * C)‖
              ≤ (Fintype.card (Fin N) : ℝ) * ‖M * proj (v 0) * C‖ := htr
          _ ≤ (Fintype.card (Fin N) : ℝ) *
                ((Fintype.card (Fin N) : ℝ) * ‖M * proj (v 0)‖ * ‖C‖) :=
                mul_le_mul_of_nonneg_left hm1 (by positivity)
          _ ≤ (Fintype.card (Fin N) : ℝ) *
                ((Fintype.card (Fin N) : ℝ) *
                  ((Fintype.card (Fin N) : ℝ) * ‖M‖ * ‖proj (v 0)‖) * ‖C‖) := by gcongr
          _ ≤ (Fintype.card (Fin N) : ℝ) *
                ((Fintype.card (Fin N) : ℝ) *
                  ((Fintype.card (Fin N) : ℝ) * ‖M‖ * ‖v 0‖) * ‖C‖) := by gcongr
          _ = (Fintype.card (Fin N) : ℝ) ^ 3 * ‖C‖ * ‖M‖ * ‖v 0‖ := by ring
      calc
        ‖Matrix.trace (M * proj (v 0) * C)‖ * ‖ω w‖
            ≤ ((Fintype.card (Fin N) : ℝ) ^ 3 * ‖C‖ * ‖M‖ * ‖v 0‖) *
                (‖ω‖ * ∏ i, ‖w i‖) :=
              mul_le_mul htot hw (norm_nonneg _) (by positivity)
        _ = ((Fintype.card (Fin N) : ℝ) ^ 3 * ‖C‖ * ‖ω‖ * ‖M‖ *
              ∏ i : Fin 1, ‖v i‖) * ∏ i, ‖w i‖ := by
              simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
              ring)

@[simp]
private lemma singleTermBicomplexCLM_apply {N N₁ N₂ : ℕ}
    (proj : VertTangent N N₁ N₂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (hproj : ∀ u : VertTangent N N₁ N₂, ‖proj u‖ ≤ ‖u‖)
    (C : Matrix (Fin N) (Fin N) ℂ) (ω : Worldsheet [⋀^Fin 1]→L[ℝ] ℂ)
    (M : Matrix (Fin N) (Fin N) ℂ) (v : Fin 1 → VertTangent N N₁ N₂)
    (w : Fin 1 → Worldsheet) :
    singleTermBicomplexCLM proj hproj C ω M v w = Matrix.trace (M * proj (v 0) * C) * ω w := by
  change Matrix.trace (M * proj (v 0) * C) • ω w = Matrix.trace (M * proj (v 0) * C) * ω w
  exact smul_eq_mul _ _

/-- The vertical exterior derivative of the multisymplectic potential equals the multisymplectic
form: $\delta \Omega^{(1)} = \Omega$. -/
theorem vertDeriv_multisymplecticPot {N N₁ N₂ : ℕ}
    (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (x : Worldsheet) (cfg : FieldConfig N N₁ N₂) :
    vertDeriv (multisymplecticPot U₀_orb V₀_orb) x (fieldConfigToMatrix cfg) =
      multisymplecticForm U₀_orb V₀_orb x (fieldConfigToMatrix cfg) := by
  ext v w
  have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  rw [hv]
  let projM (m : Fin N₁) : VertTangent N N₁ N₂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N₁ ↦ Matrix (Fin N) (Fin N) ℂ) m).comp
      (ContinuousLinearMap.fst ℝ (Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
        (Fin N₂ → Matrix (Fin N) (Fin N) ℂ))
  let projN (n : Fin N₂) : VertTangent N N₁ N₂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N₂ ↦ Matrix (Fin N) (Fin N) ℂ) n).comp
      (ContinuousLinearMap.snd ℝ (Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
        (Fin N₂ → Matrix (Fin N) (Fin N) ℂ))
  have hprojM_le (m : Fin N₁) (u : VertTangent N N₁ N₂) : ‖projM m u‖ ≤ ‖u‖ :=
    (norm_le_pi_norm u.1 m).trans (Prod.norm_def u ▸ le_max_left ‖u.1‖ ‖u.2‖)
  have hprojN_le (n : Fin N₂) (u : VertTangent N N₁ N₂) : ‖projN n u‖ ≤ ‖u‖ :=
    (norm_le_pi_norm u.2 n).trans (Prod.norm_def u ▸ le_max_right ‖u.1‖ ‖u.2‖)
  have hpot_diff : DifferentiableAt ℝ (multisymplecticPot U₀_orb V₀_orb x)
      (fieldConfigToMatrix cfg) := by
    have hpot_eq : multisymplecticPot U₀_orb V₀_orb x =
        fun u : VertTangent N N₁ N₂ ↦
          (∑ m : Fin N₁,
            singleTermBicomplexCLM (projM m) (hprojM_le m) (U₀_orb m) horizDXi
              (Ring.inverse (u.1 m))) +
          (∑ n : Fin N₂,
            singleTermBicomplexCLM (projN n) (hprojN_le n) (V₀_orb n) horizDEta
              (Ring.inverse (u.2 n))) := by
      ext u δv z
      simp [multisymplecticPot, projM, projN, Finset.sum_mul]
    rw [hpot_eq]
    refine DifferentiableAt.add
      (DifferentiableAt.fun_sum fun m _ ↦ ?_)
      (DifferentiableAt.fun_sum fun n _ ↦ ?_)
    · have hinv := (differentiableAt_matrix_ringInverse (cfg.1 m)).hasFDerivAt.comp
        (fieldConfigToMatrix cfg) (projM m).hasFDerivAt
      exact ((singleTermBicomplexCLM (projM m) (hprojM_le m) (U₀_orb m) horizDXi).hasFDerivAt.comp
        (fieldConfigToMatrix cfg) hinv).differentiableAt
    · have hinv := (differentiableAt_matrix_ringInverse (cfg.2 n)).hasFDerivAt.comp
        (fieldConfigToMatrix cfg) (projN n).hasFDerivAt
      exact ((singleTermBicomplexCLM (projN n) (hprojN_le n) (V₀_orb n) horizDEta).hasFDerivAt.comp
        (fieldConfigToMatrix cfg) hinv).differentiableAt
  have hpot_apply :
      extDeriv (multisymplecticPot U₀_orb V₀_orb x) (fieldConfigToMatrix cfg) ![v 0, v 1] =
        fderiv ℝ (fun u ↦ multisymplecticPot U₀_orb V₀_orb x u (fun _ ↦ v 1))
          (fieldConfigToMatrix cfg) (v 0) -
        fderiv ℝ (fun u ↦ multisymplecticPot U₀_orb V₀_orb x u (fun _ ↦ v 0))
          (fieldConfigToMatrix cfg) (v 1) :=
    TauCeti.extDeriv_apply_pair_of_differentiableAt hpot_diff (v 0) (v 1)
  dsimp only [vertDeriv_apply]
  erw [hpot_apply, ContinuousAlternatingMap.sub_apply]
  have hterm_deriv (δv₁ δv₂ : VertTangent N N₁ N₂) :
      fderiv ℝ (fun u ↦ multisymplecticPot U₀_orb V₀_orb x u (fun _ ↦ δv₂) w)
        (fieldConfigToMatrix cfg) δv₁ =
      (-∑ m : Fin N₁, Matrix.trace
          ((cfg.1 m)⁻¹.1 * δv₁.1 m * (cfg.1 m)⁻¹.1 * δv₂.1 m * U₀_orb m)) * horizDXi w +
      (-∑ n : Fin N₂, Matrix.trace
          ((cfg.2 n)⁻¹.1 * δv₁.2 n * (cfg.2 n)⁻¹.1 * δv₂.2 n * V₀_orb n)) * horizDEta w := by
    have hphi_fd (m : Fin N₁) :
        HasFDerivAt (fun u : VertTangent N N₁ N₂ ↦
          Matrix.trace (Ring.inverse (u.1 m) * δv₂.1 m * U₀_orb m))
          (matrixTraceRCLM.comp ((matrixMulRightCLM (U₀_orb m)).comp
            ((matrixMulRightCLM (δv₂.1 m)).comp
              ((fderiv ℝ Ring.inverse (cfg.1 m).1).comp (projM m)))))
          (fieldConfigToMatrix cfg) := by
      have hinv := (differentiableAt_matrix_ringInverse (cfg.1 m)).hasFDerivAt.comp
        (fieldConfigToMatrix cfg) (projM m).hasFDerivAt
      have hcomp := matrixTraceRCLM.hasFDerivAt.comp (fieldConfigToMatrix cfg)
        ((matrixMulRightCLM (U₀_orb m)).hasFDerivAt.comp (fieldConfigToMatrix cfg)
          ((matrixMulRightCLM (δv₂.1 m)).hasFDerivAt.comp (fieldConfigToMatrix cfg) hinv))
      exact hcomp
    have hpsi_fd (n : Fin N₂) :
        HasFDerivAt (fun u : VertTangent N N₁ N₂ ↦
          Matrix.trace (Ring.inverse (u.2 n) * δv₂.2 n * V₀_orb n))
          (matrixTraceRCLM.comp ((matrixMulRightCLM (V₀_orb n)).comp
            ((matrixMulRightCLM (δv₂.2 n)).comp
              ((fderiv ℝ Ring.inverse (cfg.2 n).1).comp (projN n)))))
          (fieldConfigToMatrix cfg) := by
      have hinv := (differentiableAt_matrix_ringInverse (cfg.2 n)).hasFDerivAt.comp
        (fieldConfigToMatrix cfg) (projN n).hasFDerivAt
      have hcomp := matrixTraceRCLM.hasFDerivAt.comp (fieldConfigToMatrix cfg)
        ((matrixMulRightCLM (V₀_orb n)).hasFDerivAt.comp (fieldConfigToMatrix cfg)
          ((matrixMulRightCLM (δv₂.2 n)).hasFDerivAt.comp (fieldConfigToMatrix cfg) hinv))
      exact hcomp
    have hphi_val (m : Fin N₁) :
        fderiv ℝ (fun u : VertTangent N N₁ N₂ ↦
          Matrix.trace (Ring.inverse (u.1 m) * δv₂.1 m * U₀_orb m))
          (fieldConfigToMatrix cfg) δv₁ =
        -Matrix.trace ((cfg.1 m)⁻¹.1 * δv₁.1 m * (cfg.1 m)⁻¹.1 * δv₂.1 m * U₀_orb m) := by
      erw [DFunLike.congr_fun (hphi_fd m).fderiv δv₁]
      change Matrix.trace (fderiv ℝ Ring.inverse (cfg.1 m).1 (δv₁.1 m) * δv₂.1 m * U₀_orb m) = _
      simp [fderiv_matrix_ringInverse_apply]
    have hpsi_val (n : Fin N₂) :
        fderiv ℝ (fun u : VertTangent N N₁ N₂ ↦
          Matrix.trace (Ring.inverse (u.2 n) * δv₂.2 n * V₀_orb n))
          (fieldConfigToMatrix cfg) δv₁ =
        -Matrix.trace ((cfg.2 n)⁻¹.1 * δv₁.2 n * (cfg.2 n)⁻¹.1 * δv₂.2 n * V₀_orb n) := by
      erw [DFunLike.congr_fun (hpsi_fd n).fderiv δv₁]
      change Matrix.trace (fderiv ℝ Ring.inverse (cfg.2 n).1 (δv₁.2 n) * δv₂.2 n * V₀_orb n) = _
      simp [fderiv_matrix_ringInverse_apply]
    have hsM : DifferentiableAt ℝ
        (fun u : VertTangent N N₁ N₂ ↦
          ∑ m : Fin N₁, Matrix.trace (Ring.inverse (u.1 m) * δv₂.1 m * U₀_orb m))
        (fieldConfigToMatrix cfg) :=
      DifferentiableAt.fun_sum fun m _ ↦ (hphi_fd m).differentiableAt
    have hsN : DifferentiableAt ℝ
        (fun u : VertTangent N N₁ N₂ ↦
          ∑ n : Fin N₂, Matrix.trace (Ring.inverse (u.2 n) * δv₂.2 n * V₀_orb n))
        (fieldConfigToMatrix cfg) :=
      DifferentiableAt.fun_sum fun n _ ↦ (hpsi_fd n).differentiableAt
    have hfn : (fun u ↦ multisymplecticPot U₀_orb V₀_orb x u (fun _ ↦ δv₂) w) =
        fun u ↦
          (∑ m : Fin N₁, Matrix.trace (Ring.inverse (u.1 m) * δv₂.1 m * U₀_orb m)) *
            horizDXi w +
          (∑ n : Fin N₂, Matrix.trace (Ring.inverse (u.2 n) * δv₂.2 n * V₀_orb n)) *
            horizDEta w := by
      ext u
      simp [multisymplecticPot]
    rw [hfn]
    erw [fderiv_add_apply' (hsM.mul_const (horizDXi w)) (hsN.mul_const (horizDEta w)) δv₁,
      fderiv_mul_const_apply' hsM (horizDXi w) δv₁,
      fderiv_mul_const_apply' hsN (horizDEta w) δv₁,
      fderiv_sum_apply' Finset.univ (fun m _ ↦ (hphi_fd m).differentiableAt) δv₁,
      fderiv_sum_apply' Finset.univ (fun n _ ↦ (hpsi_fd n).differentiableAt) δv₁,
      Finset.sum_congr rfl fun m _ ↦ hphi_val m,
      Finset.sum_congr rfl fun n _ ↦ hpsi_val n]
    simp only [Finset.sum_neg_distrib]
  have hev_deriv (δv₁ δv₂ : VertTangent N N₁ N₂) :
      (fderiv ℝ (fun u ↦ multisymplecticPot U₀_orb V₀_orb x u (fun _ ↦ δv₂))
        (fieldConfigToMatrix cfg) δv₁) w =
      fderiv ℝ (fun u ↦ multisymplecticPot U₀_orb V₀_orb x u (fun _ ↦ δv₂) w)
        (fieldConfigToMatrix cfg) δv₁ := by
    have h1 := (ContinuousAlternatingMap.apply ℝ (VertTangent N N₁ N₂)
      (Worldsheet [⋀^Fin 1]→L[ℝ] ℂ) (fun _ ↦ δv₂)).hasFDerivAt.comp
        (fieldConfigToMatrix cfg) hpot_diff.hasFDerivAt
    have h2 := (ContinuousAlternatingMap.apply ℝ Worldsheet ℂ w).hasFDerivAt.comp
      (fieldConfigToMatrix cfg) h1.differentiableAt.hasFDerivAt
    exact (DFunLike.congr_fun h2.fderiv δv₁).symm
  have hpw_phi (m : Fin N₁) :
      ContinuousAlternatingMap.pairedWedge matrixMulBL matrixMulBL.continuous₂
        (maurerCartanPhi cfg.1 m) (maurerCartanPhi cfg.1 m) ![v 0, v 1] =
      ((cfg.1 m)⁻¹.1 * (v 0).1 m) * ((cfg.1 m)⁻¹.1 * (v 1).1 m) -
        ((cfg.1 m)⁻¹.1 * (v 1).1 m) * ((cfg.1 m)⁻¹.1 * (v 0).1 m) := by
    erw [ContinuousAlternatingMap.pairedWedge_apply_one_one]
    simp
  have hpw_psi (n : Fin N₂) :
      ContinuousAlternatingMap.pairedWedge matrixMulBL matrixMulBL.continuous₂
        (maurerCartanPsi cfg.2 n) (maurerCartanPsi cfg.2 n) ![v 0, v 1] =
      ((cfg.2 n)⁻¹.1 * (v 0).2 n) * ((cfg.2 n)⁻¹.1 * (v 1).2 n) -
        ((cfg.2 n)⁻¹.1 * (v 1).2 n) * ((cfg.2 n)⁻¹.1 * (v 0).2 n) := by
    erw [ContinuousAlternatingMap.pairedWedge_apply_one_one]
    simp
  rw [hev_deriv (v 0) (v 1), hev_deriv (v 1) (v 0),
    hterm_deriv (v 0) (v 1), hterm_deriv (v 1) (v 0), multisymplecticForm_fieldConfig_apply]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    hpw_phi, hpw_psi, smul_eq_mul, Matrix.sub_mul, Matrix.trace_sub,
    Finset.sum_sub_distrib, Matrix.mul_assoc]
  ring

end Multisymplectic

end Papers.arxiv_2012_04431

end
