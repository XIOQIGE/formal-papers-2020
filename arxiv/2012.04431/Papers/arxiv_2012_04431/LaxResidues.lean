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

public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.Contour.Residue.SimplePole

/-!
# Adjoint Orbits, Complex Residues, and Rational Lax Connections for Zakharov–Mikhailov Systems

This module develops the adjoint-orbit dressing calculus, matrix-valued complex residue API,
rational Zakharov–Shabat Lax connection components, and spectral partial-fraction identities for
the $GL_N(\mathbb{C})$ Zakharov–Mikhailov integrable system under standard Lean axioms.

## Main declarations

- **Adjoint-orbit dressing & stabilizer quotients**:
  `Papers.«arxiv-2012.04431».adjointOrbit`, `Papers.«arxiv-2012.04431».adjointOrbit_mul_eq_iff`,
  `Papers.«arxiv-2012.04431».orbitStabilizer`,
  `Papers.«arxiv-2012.04431».adjointOrbitQuotientLift`,
  `Papers.«arxiv-2012.04431».dressedU`, `Papers.«arxiv-2012.04431».dressedV`.
- **Matrix complex residues & rational Zakharov–Shabat Lax components**:
  `Papers.«arxiv-2012.04431».analyticAt_matrix_iff`,
  `Papers.«arxiv-2012.04431».meromorphicAt_matrix_iff`,
  `Papers.«arxiv-2012.04431».residue_matrix_apply`,
  `Papers.«arxiv-2012.04431».laxXi`, `Papers.«arxiv-2012.04431».laxEta`,
  `Papers.«arxiv-2012.04431».analyticAt_laxXi`, `Papers.«arxiv-2012.04431».meromorphicAt_laxXi`,
  `Papers.«arxiv-2012.04431».residue_laxXi_pole`,
  `Papers.«arxiv-2012.04431».residue_laxXi_eq_zero_of_ne`,
  `Papers.«arxiv-2012.04431».analyticAt_laxEta`, `Papers.«arxiv-2012.04431».meromorphicAt_laxEta`,
  `Papers.«arxiv-2012.04431».residue_laxEta_pole`,
  `Papers.«arxiv-2012.04431».residue_laxEta_eq_zero_of_ne`.
- **Spectral partial-fraction identities**:
  `Papers.«arxiv-2012.04431».inv_sub_mul_sub_eq`,
  `Papers.«arxiv-2012.04431».inv_sub_mul_sub_poles_eq`.

## Source correspondence

- Section 2.2–2.3 (`\label{CS-ZM}`, `\label{gauge transf phi psi}`): adjoint-orbit fields
  $U_m = \phi_m U_m^{(0)} \phi_m^{-1}$ and $V_n = \psi_n V_n^{(0)} \psi_n^{-1}$ and stabilizer
  quotient invariance.
- Section 2.4 (`\label{sec: Lax connection}`, `\label{A solution}`): rational Lax components
  `laxXi`, `laxEta`, and their complex poles and residues.
- Section 3.3 (eq. (3.8)): spectral partial-fraction identities.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Matrix.Norms.Elementwise

namespace Papers.arxiv_2012_04431

/-! ### 1. Adjoint-Orbit Dressing and Stabilizer Quotient Invariance -/

section AdjointOrbit

/-- Adjoint action $g C g^{-1}$ of $g \in GL_N(\mathbb{C})$ on $C \in \mathfrak{gl}_N(\mathbb{C})$.
-/
def adjointOrbit {N : ℕ} (g : Matrix.GeneralLinearGroup (Fin N) ℂ)
    (C : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  g.1 * C * (g⁻¹).1

/-- Definitional unfolding of `adjointOrbit`. -/
theorem adjointOrbit_def {N : ℕ} (g : Matrix.GeneralLinearGroup (Fin N) ℂ)
    (C : Matrix (Fin N) (Fin N) ℂ) :
    adjointOrbit g C = g.1 * C * (g⁻¹).1 :=
  rfl

@[simp, grind =]
theorem adjointOrbit_apply {N : ℕ} (g : Matrix.GeneralLinearGroup (Fin N) ℂ)
    (C : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    adjointOrbit g C i j =
      ∑ k : Fin N, ∑ l : Fin N, g.1 i k * C k l * (g⁻¹).1 l j := by
  simp only [adjointOrbit, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

private lemma gl_val_mul_inv {N : ℕ} (g : Matrix.GeneralLinearGroup (Fin N) ℂ) :
    g.1 * (g⁻¹).1 = 1 :=
  Units.mul_inv g

private lemma gl_inv_mul_val {N : ℕ} (g : Matrix.GeneralLinearGroup (Fin N) ℂ) :
    (g⁻¹).1 * g.1 = 1 :=
  Units.inv_mul g

@[simp]
theorem adjointOrbit_one {N : ℕ} (C : Matrix (Fin N) (Fin N) ℂ) :
    adjointOrbit 1 C = C := by
  simp [adjointOrbit]

@[simp]
theorem adjointOrbit_zero {N : ℕ} (g : Matrix.GeneralLinearGroup (Fin N) ℂ) :
    adjointOrbit g 0 = 0 := by
  simp [adjointOrbit]

/-- Additivity of `adjointOrbit` in the matrix argument. -/
theorem adjointOrbit_add {N : ℕ} (g : Matrix.GeneralLinearGroup (Fin N) ℂ)
    (C₁ C₂ : Matrix (Fin N) (Fin N) ℂ) :
    adjointOrbit g (C₁ + C₂) = adjointOrbit g C₁ + adjointOrbit g C₂ := by
  simp [adjointOrbit, Matrix.mul_add, Matrix.add_mul]

/-- Subtractivity of `adjointOrbit` in the matrix argument. -/
theorem adjointOrbit_sub {N : ℕ} (g : Matrix.GeneralLinearGroup (Fin N) ℂ)
    (C₁ C₂ : Matrix (Fin N) (Fin N) ℂ) :
    adjointOrbit g (C₁ - C₂) = adjointOrbit g C₁ - adjointOrbit g C₂ := by
  simp [adjointOrbit, Matrix.mul_sub, Matrix.sub_mul]

@[simp]
theorem adjointOrbit_neg {N : ℕ} (g : Matrix.GeneralLinearGroup (Fin N) ℂ)
    (C : Matrix (Fin N) (Fin N) ℂ) :
    adjointOrbit g (-C) = -adjointOrbit g C := by
  simp [adjointOrbit]

@[simp]
theorem adjointOrbit_smul {N : ℕ} (g : Matrix.GeneralLinearGroup (Fin N) ℂ) (c : ℂ)
    (C : Matrix (Fin N) (Fin N) ℂ) :
    adjointOrbit g (c • C) = c • adjointOrbit g C := by
  simp [adjointOrbit]

/-- Multiplicativity of `adjointOrbit` with respect to matrix multiplication. -/
theorem adjointOrbit_matrix_mul {N : ℕ} (g : Matrix.GeneralLinearGroup (Fin N) ℂ)
    (C₁ C₂ : Matrix (Fin N) (Fin N) ℂ) :
    adjointOrbit g (C₁ * C₂) = adjointOrbit g C₁ * adjointOrbit g C₂ := by
  calc
    adjointOrbit g (C₁ * C₂)
        = g.1 * C₁ * ((g⁻¹).1 * g.1) * C₂ * (g⁻¹).1 := by
          rw [gl_inv_mul_val, Matrix.mul_one]
          simp [adjointOrbit, Matrix.mul_assoc]
    _ = adjointOrbit g C₁ * adjointOrbit g C₂ := by
      simp [adjointOrbit, Matrix.mul_assoc]

/-- Group-action composition law $(gh) C (gh)^{-1} = g (h C h^{-1}) g^{-1}$. -/
theorem adjointOrbit_mul {N : ℕ} (g h : Matrix.GeneralLinearGroup (Fin N) ℂ)
    (C : Matrix (Fin N) (Fin N) ℂ) :
    adjointOrbit (g * h) C = adjointOrbit g (adjointOrbit h C) := by
  simp [adjointOrbit, Matrix.mul_assoc]

@[simp]
theorem adjointOrbit_inv_apply_self {N : ℕ} (g : Matrix.GeneralLinearGroup (Fin N) ℂ)
    (C : Matrix (Fin N) (Fin N) ℂ) :
    adjointOrbit g⁻¹ (adjointOrbit g C) = C := by
  rw [← adjointOrbit_mul, inv_mul_cancel, adjointOrbit_one]

@[simp]
theorem adjointOrbit_apply_inv_self {N : ℕ} (g : Matrix.GeneralLinearGroup (Fin N) ℂ)
    (C : Matrix (Fin N) (Fin N) ℂ) :
    adjointOrbit g (adjointOrbit g⁻¹ C) = C := by
  rw [← adjointOrbit_mul, mul_inv_cancel, adjointOrbit_one]

/-- Conjugation by any $g \in GL_N(\mathbb{C})$ is injective on $N \times N$ complex matrices. -/
theorem adjointOrbit_injective {N : ℕ} (g : Matrix.GeneralLinearGroup (Fin N) ℂ) :
    Function.Injective (adjointOrbit g) := by
  intro C₁ C₂ h
  have h' := congrArg (adjointOrbit g⁻¹) h
  simpa using h'

/-- Trace invariance $\mathrm{Tr}(g C g^{-1}) = \mathrm{Tr}(C)$ along adjoint orbits. -/
@[simp]
theorem trace_adjointOrbit {N : ℕ} (g : Matrix.GeneralLinearGroup (Fin N) ℂ)
    (C : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.trace (adjointOrbit g C) = Matrix.trace C := by
  rw [adjointOrbit_def, Matrix.trace_mul_comm, ← Matrix.mul_assoc, gl_inv_mul_val, Matrix.one_mul]

/-- An element $h \in GL_N(\mathbb{C})$ fixes $C$ under `adjointOrbit` if and only if $h$ commutes
with $C$. -/
theorem adjointOrbit_eq_self_iff {N : ℕ} (h : Matrix.GeneralLinearGroup (Fin N) ℂ)
    (C : Matrix (Fin N) (Fin N) ℂ) :
    adjointOrbit h C = C ↔ h.1 * C = C * h.1 := by
  constructor
  · intro heq
    calc
      h.1 * C = (h.1 * C * (h⁻¹).1) * h.1 := by
        rw [Matrix.mul_assoc, gl_inv_mul_val, Matrix.mul_one]
      _ = C * h.1 := by rw [← adjointOrbit_def, heq]
  · intro hcomm
    rw [adjointOrbit_def, hcomm, Matrix.mul_assoc, gl_val_mul_inv, Matrix.mul_one]

/-- Right multiplication of $g \in GL_N(\mathbb{C})$ by $h \in GL_N(\mathbb{C})$ preserves the
adjoint-orbit point $g C g^{-1}$ if and only if $h$ lies in the centralizer stabilizer of $C$. -/
theorem adjointOrbit_mul_eq_iff {N : ℕ} (g h : Matrix.GeneralLinearGroup (Fin N) ℂ)
    (C : Matrix (Fin N) (Fin N) ℂ) :
    adjointOrbit (g * h) C = adjointOrbit g C ↔ h.1 * C = C * h.1 := by
  rw [adjointOrbit_mul, (adjointOrbit_injective g).eq_iff, adjointOrbit_eq_self_iff]

/-- Centralizer stabilizer subgroup $\{h \in GL_N(\mathbb{C}) \mid h C = C h\}$ of a reference
matrix $C \in \mathfrak{gl}_N(\mathbb{C})$. -/
def orbitStabilizer {N : ℕ} (C : Matrix (Fin N) (Fin N) ℂ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin N) ℂ) where
  carrier := {h | h.1 * C = C * h.1}
  one_mem' := by simp
  mul_mem' {h₁ h₂} hh₁ hh₂ := by
    change (h₁.1 * h₂.1) * C = C * (h₁.1 * h₂.1)
    rw [Matrix.mul_assoc, hh₂, ← Matrix.mul_assoc, hh₁, Matrix.mul_assoc]
  inv_mem' {h} hh := by
    change (h⁻¹).1 * C = C * (h⁻¹).1
    calc
      (h⁻¹).1 * C = (h⁻¹).1 * (C * h.1) * (h⁻¹).1 := by
        rw [Matrix.mul_assoc _ _ (h⁻¹).1, Matrix.mul_assoc C, gl_val_mul_inv, Matrix.mul_one]
      _ = (h⁻¹).1 * (h.1 * C) * (h⁻¹).1 := by rw [hh]
      _ = C * (h⁻¹).1 := by
        rw [← Matrix.mul_assoc (h⁻¹).1 h.1 C, gl_inv_mul_val, Matrix.one_mul]

@[simp, grind =]
theorem mem_orbitStabilizer_iff {N : ℕ} {C : Matrix (Fin N) (Fin N) ℂ}
    {h : Matrix.GeneralLinearGroup (Fin N) ℂ} :
    h ∈ orbitStabilizer C ↔ h.1 * C = C * h.1 :=
  Iff.rfl

/-- Canonical descent of `adjointOrbit · C` to the left-coset quotient
$GL_N(\mathbb{C}) / \mathrm{Stab}(C)$. -/
def adjointOrbitQuotientLift {N : ℕ} (C : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.GeneralLinearGroup (Fin N) ℂ ⧸ orbitStabilizer C → Matrix (Fin N) (Fin N) ℂ :=
  Quotient.lift (fun g ↦ adjointOrbit g C) fun g₁ g₂ hrel ↦ by
    have hmem : g₁⁻¹ * g₂ ∈ orbitStabilizer C := QuotientGroup.leftRel_apply.mp hrel
    have heq := (adjointOrbit_mul_eq_iff g₁ (g₁⁻¹ * g₂) C).mpr hmem
    simpa [mul_inv_cancel_left] using heq.symm

@[simp, grind =]
theorem adjointOrbitQuotientLift_mk {N : ℕ} (C : Matrix (Fin N) (Fin N) ℂ)
    (g : Matrix.GeneralLinearGroup (Fin N) ℂ) :
    adjointOrbitQuotientLift C (QuotientGroup.mk g) = adjointOrbit g C :=
  rfl

/-- The descended orbit map from $GL_N(\mathbb{C}) / \mathrm{Stab}(C)$ into
$\mathfrak{gl}_N(\mathbb{C})$ is injective. -/
theorem adjointOrbitQuotientLift_injective {N : ℕ} (C : Matrix (Fin N) (Fin N) ℂ) :
    Function.Injective (adjointOrbitQuotientLift C) := by
  rintro ⟨g₁⟩ ⟨g₂⟩ heq
  apply Quotient.sound
  change QuotientGroup.leftRel (orbitStabilizer C) g₁ g₂
  rw [QuotientGroup.leftRel_apply, mem_orbitStabilizer_iff, ← adjointOrbit_mul_eq_iff g₁]
  have heq' : adjointOrbit g₁ C = adjointOrbit g₂ C := heq
  simpa [mul_inv_cancel_left] using heq'.symm

/-- Dressed defect family $U_m = \phi_m U_m^{(0)} \phi_m^{-1}$ indexed by
$m \in \mathrm{Fin}\, N_1$. -/
def dressedU {N N₁ : ℕ} (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (φ : Fin N₁ → Matrix.GeneralLinearGroup (Fin N) ℂ) (m : Fin N₁) :
    Matrix (Fin N) (Fin N) ℂ :=
  adjointOrbit (φ m) (U₀_orb m)

/-- Definitional unfolding of `dressedU` in matrix multiplication form. -/
theorem dressedU_def {N N₁ : ℕ} (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (φ : Fin N₁ → Matrix.GeneralLinearGroup (Fin N) ℂ) (m : Fin N₁) :
    dressedU U₀_orb φ m = (φ m).1 * U₀_orb m * (φ m)⁻¹.1 :=
  rfl

@[simp, grind =]
theorem dressedU_apply {N N₁ : ℕ} (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (φ : Fin N₁ → Matrix.GeneralLinearGroup (Fin N) ℂ) (m : Fin N₁) :
    dressedU U₀_orb φ m = adjointOrbit (φ m) (U₀_orb m) :=
  rfl

/-- Simultaneous left gauge multiplication $\phi_m \mapsto g \phi_m$ conjugates `dressedU` by
$g$. -/
theorem dressedU_mul_left {N N₁ : ℕ} (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (g : Matrix.GeneralLinearGroup (Fin N) ℂ)
    (φ : Fin N₁ → Matrix.GeneralLinearGroup (Fin N) ℂ) (m : Fin N₁) :
    dressedU U₀_orb (fun m' ↦ g * φ m') m = adjointOrbit g (dressedU U₀_orb φ m) := by
  simp [adjointOrbit_mul]

/-- Dressed defect family $V_n = \psi_n V_n^{(0)} \psi_n^{-1}$ indexed by
$n \in \mathrm{Fin}\, N_2$. -/
def dressedV {N N₂ : ℕ} (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (ψ : Fin N₂ → Matrix.GeneralLinearGroup (Fin N) ℂ) (n : Fin N₂) :
    Matrix (Fin N) (Fin N) ℂ :=
  adjointOrbit (ψ n) (V₀_orb n)

/-- Definitional unfolding of `dressedV` in matrix multiplication form. -/
theorem dressedV_def {N N₂ : ℕ} (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (ψ : Fin N₂ → Matrix.GeneralLinearGroup (Fin N) ℂ) (n : Fin N₂) :
    dressedV V₀_orb ψ n = (ψ n).1 * V₀_orb n * (ψ n)⁻¹.1 :=
  rfl

@[simp, grind =]
theorem dressedV_apply {N N₂ : ℕ} (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (ψ : Fin N₂ → Matrix.GeneralLinearGroup (Fin N) ℂ) (n : Fin N₂) :
    dressedV V₀_orb ψ n = adjointOrbit (ψ n) (V₀_orb n) :=
  rfl

/-- Simultaneous left gauge multiplication $\psi_n \mapsto g \psi_n$ conjugates `dressedV` by
$g$. -/
theorem dressedV_mul_left {N N₂ : ℕ} (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (g : Matrix.GeneralLinearGroup (Fin N) ℂ)
    (ψ : Fin N₂ → Matrix.GeneralLinearGroup (Fin N) ℂ) (n : Fin N₂) :
    dressedV V₀_orb (fun n' ↦ g * ψ n') n = adjointOrbit g (dressedV V₀_orb ψ n) := by
  simp [adjointOrbit_mul]

end AdjointOrbit

/-! ### 2. Matrix Complex Residues and Rational Zakharov–Shabat Lax Components -/

section LaxAndResidues

private def matrixEntryCLM {N : ℕ} (i j : Fin N) : Matrix (Fin N) (Fin N) ℂ →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N ↦ ℂ) j).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N ↦ Fin N → ℂ) i)

@[simp]
private lemma matrixEntryCLM_apply {N : ℕ} (i j : Fin N) (M : Matrix (Fin N) (Fin N) ℂ) :
    matrixEntryCLM i j M = M i j :=
  rfl

private def matrixSingleCLM {N : ℕ} (i j : Fin N) : ℂ →L[ℂ] Matrix (Fin N) (Fin N) ℂ :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight (Matrix.single i j (1 : ℂ))

@[simp]
private lemma matrixSingleCLM_apply {N : ℕ} (i j : Fin N) (c : ℂ) :
    matrixSingleCLM i j c = c • Matrix.single i j (1 : ℂ) :=
  rfl

private lemma matrix_eq_sum_single_one {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    M = ∑ i : Fin N, ∑ j : Fin N, M i j • Matrix.single i j (1 : ℂ) := by
  ext p q
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q] <;> simp +contextual
  · intro i _ hip
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hip]
  · simp

private lemma clm_iteratedDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →L[ℂ] F) {f : ℂ → E}
    {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀) (k : ℕ) :
    iteratedDeriv k (fun z ↦ L (f z)) z₀ = L (iteratedDeriv k f z₀) := by
  have hcd : ContDiffAt ℂ k f z₀ := hf.contDiffAt.of_le le_top
  change iteratedDeriv k (L ∘ f) z₀ = L (iteratedDeriv k f z₀)
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_left hcd le_rfl]
  rfl

private lemma clm_residue {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (L : E →L[ℂ] F) {f : ℂ → E}
    {z₀ : ℂ} (hf : MeromorphicAt f z₀) :
    TauCeti.Contour.residue (fun z ↦ L (f z)) z₀ = L (TauCeti.Contour.residue f z₀) := by
  have hex : ∃ m : ℤ, m ≤ -1 ∧ (m : WithTop ℤ) ≤ meromorphicOrderAt f z₀ := by
    rcases eq_or_ne (meromorphicOrderAt f z₀) ⊤ with htop | htop
    · exact ⟨-1, le_rfl, htop ▸ le_top⟩
    · refine ⟨min (-1) (meromorphicOrderAt f z₀).untop₀, min_le_left _ _, ?_⟩
      rw [← WithTop.coe_untop₀_of_ne_top htop, WithTop.coe_le_coe]
      exact min_le_right _ _
  obtain ⟨m, hm1, hm⟩ := hex
  obtain ⟨φ, hφ_an, hφ_eq⟩ := TauCeti.Contour.exists_analyticAt_eventuallyEq_zpow_smul hf hm
  have hLφ_an : AnalyticAt ℂ (fun z ↦ L (φ z)) z₀ := (L.analyticAt (φ z₀)).comp hφ_an
  have hLf_eq : (fun z ↦ L (f z)) =ᶠ[𝓝[≠] z₀] fun z ↦ (z - z₀) ^ m • L (φ z) := by
    filter_upwards [hφ_eq] with z hz
    rw [hz, L.map_smul_of_tower]
  rw [TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul hm1 hφ_an hφ_eq,
    TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul hm1 hLφ_an hLf_eq,
    map_smul, clm_iteratedDeriv L hφ_an]

/-- A matrix-valued function $F : \mathbb{C} \to M_N(\mathbb{C})$ (equipped with the elementwise
norm) is complex-analytic at $z_0$ if and only if each entry $z \mapsto F(z)_{ij}$ is analytic at
$z_0$. -/
theorem analyticAt_matrix_iff {N : ℕ} {F : ℂ → Matrix (Fin N) (Fin N) ℂ} {z₀ : ℂ} :
    AnalyticAt ℂ F z₀ ↔ ∀ i j : Fin N, AnalyticAt ℂ (fun z ↦ F z i j) z₀ := by
  constructor
  · intro hF i j
    exact ((matrixEntryCLM i j).analyticAt (F z₀)).comp hF
  · intro hF
    have hterm : ∀ i j : Fin N, AnalyticAt ℂ (fun z ↦ matrixSingleCLM i j (F z i j)) z₀ :=
      fun i j ↦ ((matrixSingleCLM i j).analyticAt (F z₀ i j)).comp (f := fun z ↦ F z i j)
        (hF i j)
    have hsum : AnalyticAt ℂ
        (fun z ↦ ∑ i : Fin N, ∑ j : Fin N, matrixSingleCLM i j (F z i j)) z₀ :=
      Finset.analyticAt_fun_sum Finset.univ fun i _ ↦
        Finset.analyticAt_fun_sum Finset.univ fun j _ ↦ hterm i j
    refine hsum.congr (Filter.Eventually.of_forall fun z ↦ ?_)
    simpa using (matrix_eq_sum_single_one (F z)).symm

/-- A matrix-valued function $F : \mathbb{C} \to M_N(\mathbb{C})$ (equipped with the elementwise
norm) is meromorphic at $z_0$ if and only if each entry $z \mapsto F(z)_{ij}$ is meromorphic at
$z_0$. -/
theorem meromorphicAt_matrix_iff {N : ℕ} {F : ℂ → Matrix (Fin N) (Fin N) ℂ} {z₀ : ℂ} :
    MeromorphicAt F z₀ ↔ ∀ i j : Fin N, MeromorphicAt (fun z ↦ F z i j) z₀ := by
  constructor
  · intro hF i j
    obtain ⟨k, hk⟩ := hF
    refine ⟨k, ?_⟩
    have hcomp : AnalyticAt ℂ (fun z ↦ matrixEntryCLM i j (((z - z₀) ^ k • F) z)) z₀ :=
      ((matrixEntryCLM i j).analyticAt _).comp hk
    simpa [Pi.smul_apply] using hcomp
  · intro hF
    have hsum : MeromorphicAt
        (∑ i : Fin N, ∑ j : Fin N, fun z ↦ matrixSingleCLM i j (F z i j)) z₀ := by
      refine MeromorphicAt.sum fun i _ ↦ MeromorphicAt.sum fun j _ ↦ ?_
      obtain ⟨k, hk⟩ := hF i j
      refine ⟨k, ?_⟩
      have hcomp : AnalyticAt ℂ
          (fun z ↦ matrixSingleCLM i j (((z - z₀) ^ k • fun w ↦ F w i j) z)) z₀ :=
        ((matrixSingleCLM i j).analyticAt _).comp hk
      simpa [Pi.smul_apply] using hcomp
    refine hsum.congr (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [Finset.sum_apply, matrixSingleCLM_apply]
    exact (matrix_eq_sum_single_one (F z)).symm

/-- Entrywise evaluation of `TauCeti.Contour.residue` for a matrix-valued function whose entries
are all meromorphic at $z_0$. -/
theorem residue_matrix_apply {N : ℕ} {F : ℂ → Matrix (Fin N) (Fin N) ℂ} {z₀ : ℂ}
    (hF : ∀ i j : Fin N, MeromorphicAt (fun z ↦ F z i j) z₀) (i j : Fin N) :
    TauCeti.Contour.residue F z₀ i j = TauCeti.Contour.residue (fun z ↦ F z i j) z₀ := by
  have hFm : MeromorphicAt F z₀ := meromorphicAt_matrix_iff.mpr hF
  exact (clm_residue (matrixEntryCLM i j) hFm).symm

/-- Companion to `residue_matrix_apply` taking `MeromorphicAt F z₀` directly. -/
theorem residue_matrix_apply_of_meromorphicAt {N : ℕ} {F : ℂ → Matrix (Fin N) (Fin N) ℂ} {z₀ : ℂ}
    (hF : MeromorphicAt F z₀) (i j : Fin N) :
    TauCeti.Contour.residue F z₀ i j = TauCeti.Contour.residue (fun z ↦ F z i j) z₀ :=
  residue_matrix_apply (meromorphicAt_matrix_iff.mp hF) i j

/-- Complex residue commutes with scaling a constant matrix by a scalar function. -/
@[simp]
theorem residue_smul_matrix_const {N : ℕ} (f : ℂ → ℂ) (M : Matrix (Fin N) (Fin N) ℂ) (z₀ : ℂ) :
    TauCeti.Contour.residue (fun z ↦ f z • M) z₀ = TauCeti.Contour.residue f z₀ • M := by
  by_cases hM : M = 0
  · subst hM
    simpa using TauCeti.Contour.residue_eq_zero_of_analyticAt analyticAt_const
  · by_cases hf : MeromorphicAt f z₀
    · let L : ℂ →L[ℂ] Matrix (Fin N) (Fin N) ℂ := (ContinuousLinearMap.id ℂ ℂ).smulRight M
      exact clm_residue L hf
    · have hnot : ¬ MeromorphicAt (fun z ↦ f z • M) z₀ := by
        intro hfm
        have hentry : ∃ i j : Fin N, M i j ≠ 0 := by
          by_contra! hall
          exact hM (Matrix.ext hall)
        obtain ⟨i, j, hij⟩ := hentry
        have hmij : MeromorphicAt (fun z ↦ f z * M i j) z₀ := meromorphicAt_matrix_iff.mp hfm i j
        have hscale : MeromorphicAt (fun z ↦ (M i j)⁻¹ * (f z * M i j)) z₀ :=
          analyticAt_const.meromorphicAt.mul hmij
        refine hf (hscale.congr (Filter.Eventually.of_forall fun z ↦ ?_))
        dsimp
        rw [mul_comm (f z) (M i j), inv_mul_cancel_left₀ hij]
      rw [TauCeti.Contour.residue_of_not_meromorphicAt hnot,
        TauCeti.Contour.residue_of_not_meromorphicAt hf, zero_smul]

/-- The $d\xi$-component $\mathcal{L}_\xi(z) = -U_0 - \sum_{m=1}^{N_1} (z - a_m)^{-1} U_m$ of the
rational Zakharov–Shabat Lax connection. -/
def laxXi {N N₁ : ℕ} (U₀ : Matrix (Fin N) (Fin N) ℂ) (a : Fin N₁ → ℂ)
    (U : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (z : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  -U₀ - ∑ m : Fin N₁, (z - a m)⁻¹ • U m

/-- Definitional unfolding of `laxXi`. -/
theorem laxXi_def {N N₁ : ℕ} (U₀ : Matrix (Fin N) (Fin N) ℂ) (a : Fin N₁ → ℂ)
    (U : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    laxXi U₀ a U z = -U₀ - ∑ m : Fin N₁, (z - a m)⁻¹ • U m :=
  rfl

@[simp]
theorem laxXi_zero_left {N N₁ : ℕ} (a : Fin N₁ → ℂ)
    (U : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    laxXi 0 a U z = -∑ m : Fin N₁, (z - a m)⁻¹ • U m := by
  simp [laxXi]

@[simp, grind =]
theorem laxXi_apply {N N₁ : ℕ} (U₀ : Matrix (Fin N) (Fin N) ℂ) (a : Fin N₁ → ℂ)
    (U : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (i j : Fin N) :
    laxXi U₀ a U z i j = -U₀ i j - ∑ m : Fin N₁, (z - a m)⁻¹ * U m i j := by
  simp [laxXi, Matrix.sum_apply]

/-- Equivariance of `laxXi` under constant $GL_N(\mathbb{C})$ conjugation. -/
theorem adjointOrbit_laxXi {N N₁ : ℕ} (g : Matrix.GeneralLinearGroup (Fin N) ℂ)
    (U₀ : Matrix (Fin N) (Fin N) ℂ) (a : Fin N₁ → ℂ)
    (U : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    adjointOrbit g (laxXi U₀ a U z) =
      laxXi (adjointOrbit g U₀) a (fun m ↦ adjointOrbit g (U m)) z := by
  simp only [laxXi, adjointOrbit_sub, adjointOrbit_neg]
  congr 1
  rw [adjointOrbit_def, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [adjointOrbit_def, Matrix.mul_assoc]

/-- The $d\eta$-component $\mathcal{L}_\eta(z) = -V_0 - \sum_{n=1}^{N_2} (z - b_n)^{-1} V_n$ of
the rational Zakharov–Shabat Lax connection. -/
def laxEta {N N₂ : ℕ} (V₀ : Matrix (Fin N) (Fin N) ℂ) (b : Fin N₂ → ℂ)
    (V : Fin N₂ → Matrix (Fin N) (Fin N) ℂ) (z : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  -V₀ - ∑ n : Fin N₂, (z - b n)⁻¹ • V n

/-- Definitional unfolding of `laxEta`. -/
theorem laxEta_def {N N₂ : ℕ} (V₀ : Matrix (Fin N) (Fin N) ℂ) (b : Fin N₂ → ℂ)
    (V : Fin N₂ → Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    laxEta V₀ b V z = -V₀ - ∑ n : Fin N₂, (z - b n)⁻¹ • V n :=
  rfl

@[simp]
theorem laxEta_zero_left {N N₂ : ℕ} (b : Fin N₂ → ℂ)
    (V : Fin N₂ → Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    laxEta 0 b V z = -∑ n : Fin N₂, (z - b n)⁻¹ • V n := by
  simp [laxEta]

@[simp, grind =]
theorem laxEta_apply {N N₂ : ℕ} (V₀ : Matrix (Fin N) (Fin N) ℂ) (b : Fin N₂ → ℂ)
    (V : Fin N₂ → Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (i j : Fin N) :
    laxEta V₀ b V z i j = -V₀ i j - ∑ n : Fin N₂, (z - b n)⁻¹ * V n i j := by
  simp [laxEta, Matrix.sum_apply]

/-- Equivariance of `laxEta` under constant $GL_N(\mathbb{C})$ conjugation. -/
theorem adjointOrbit_laxEta {N N₂ : ℕ} (g : Matrix.GeneralLinearGroup (Fin N) ℂ)
    (V₀ : Matrix (Fin N) (Fin N) ℂ) (b : Fin N₂ → ℂ)
    (V : Fin N₂ → Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    adjointOrbit g (laxEta V₀ b V z) =
      laxEta (adjointOrbit g V₀) b (fun n ↦ adjointOrbit g (V n)) z :=
  adjointOrbit_laxXi g V₀ b V z

/-- Each entry of `laxXi U₀ a U` is complex-analytic at every point $z_0$ away from the poles
$a_m$. -/
theorem analyticAt_laxXi_apply {N N₁ : ℕ} (U₀ : Matrix (Fin N) (Fin N) ℂ) (a : Fin N₁ → ℂ)
    (U : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) {z₀ : ℂ} (hz₀ : ∀ m : Fin N₁, z₀ ≠ a m)
    (i j : Fin N) :
    AnalyticAt ℂ (fun z ↦ laxXi U₀ a U z i j) z₀ := by
  have hterm : ∀ m : Fin N₁, AnalyticAt ℂ (fun z ↦ (z - a m)⁻¹ * U m i j) z₀ := fun m ↦ by
    simpa [mul_comm] using
      TauCeti.Contour.analyticAt_const_mul_sub_inv (A := U m i j) (Or.inr (hz₀ m))
  have hsum : AnalyticAt ℂ (fun z ↦ -U₀ i j - ∑ m : Fin N₁, (z - a m)⁻¹ * U m i j) z₀ :=
    analyticAt_const.sub (Finset.analyticAt_fun_sum Finset.univ fun m _ ↦ hterm m)
  exact hsum.congr (Filter.Eventually.of_forall fun z ↦ (laxXi_apply U₀ a U z i j).symm)

/-- The matrix function `laxXi U₀ a U` is complex-analytic at every $z_0 \notin \{a_m\}$. -/
theorem analyticAt_laxXi {N N₁ : ℕ} (U₀ : Matrix (Fin N) (Fin N) ℂ) (a : Fin N₁ → ℂ)
    (U : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) {z₀ : ℂ} (hz₀ : ∀ m : Fin N₁, z₀ ≠ a m) :
    AnalyticAt ℂ (laxXi U₀ a U) z₀ :=
  analyticAt_matrix_iff.mpr (analyticAt_laxXi_apply U₀ a U hz₀)

/-- Each entry of `laxXi U₀ a U` is meromorphic at every $z_0 \in \mathbb{C}$. -/
theorem meromorphicAt_laxXi_apply {N N₁ : ℕ} (U₀ : Matrix (Fin N) (Fin N) ℂ) (a : Fin N₁ → ℂ)
    (U : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (z₀ : ℂ) (i j : Fin N) :
    MeromorphicAt (fun z ↦ laxXi U₀ a U z i j) z₀ := by
  have hterm : ∀ m : Fin N₁, MeromorphicAt (fun z ↦ (z - a m)⁻¹ * U m i j) z₀ := fun m ↦
    (((analyticAt_id.sub analyticAt_const).meromorphicAt).inv).mul analyticAt_const.meromorphicAt
  have hsum : MeromorphicAt ((fun _ ↦ -U₀ i j) - ∑ m : Fin N₁, fun z ↦ (z - a m)⁻¹ * U m i j)
      z₀ :=
    analyticAt_const.meromorphicAt.sub (MeromorphicAt.sum fun m _ ↦ hterm m)
  exact hsum.congr (Filter.Eventually.of_forall fun z ↦ by simp [laxXi_apply])

/-- The matrix function `laxXi U₀ a U` is meromorphic at every $z_0 \in \mathbb{C}$. -/
theorem meromorphicAt_laxXi {N N₁ : ℕ} (U₀ : Matrix (Fin N) (Fin N) ℂ) (a : Fin N₁ → ℂ)
    (U : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (z₀ : ℂ) :
    MeromorphicAt (laxXi U₀ a U) z₀ :=
  meromorphicAt_matrix_iff.mpr (meromorphicAt_laxXi_apply U₀ a U z₀)

/-- Entrywise complex residue of `laxXi U₀ a U` at the simple pole $a_m$ when $a$ is injective. -/
theorem residue_laxXi_apply_pole {N N₁ : ℕ} (U₀ : Matrix (Fin N) (Fin N) ℂ) {a : Fin N₁ → ℂ}
    (ha : Function.Injective a) (U : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (m : Fin N₁)
    (i j : Fin N) :
    TauCeti.Contour.residue (fun z ↦ laxXi U₀ a U z i j) (a m) = -U m i j := by
  have hterm : ∀ m' : Fin N₁, MeromorphicAt (fun z ↦ (z - a m')⁻¹ * U m' i j) (a m) := fun m' ↦
    (((analyticAt_id.sub analyticAt_const).meromorphicAt).inv).mul analyticAt_const.meromorphicAt
  have heq : (fun z ↦ laxXi U₀ a U z i j) =
      (fun _ ↦ -U₀ i j) - ∑ m' : Fin N₁, fun z ↦ (z - a m')⁻¹ * U m' i j := by
    ext z
    simp [laxXi_apply]
  rw [heq, TauCeti.Contour.residue_sub analyticAt_const.meromorphicAt
    (MeromorphicAt.sum fun m' _ ↦ hterm m'),
    TauCeti.Contour.residue_eq_zero_of_analyticAt analyticAt_const, zero_sub,
    TauCeti.Contour.residue_sum _ fun m' _ ↦ hterm m', neg_inj]
  rw [Finset.sum_eq_single m]
  · simp only [mul_comm _ (U m i j)]
    exact TauCeti.Contour.residue_const_mul_sub_inv (U m i j) (a m)
  · intro m' _ hm'
    have hne : a m ≠ a m' := fun h ↦ hm' (ha h.symm)
    refine TauCeti.Contour.residue_eq_zero_of_analyticAt ?_
    simpa [mul_comm] using
      TauCeti.Contour.analyticAt_const_mul_sub_inv (A := U m' i j) (Or.inr hne)
  · simp

/-- Matrix complex residue $\mathrm{res}_{z = a_m} \mathcal{L}_\xi(z) = -U_m$ when the marked
poles $a_m$ are pairwise distinct. -/
theorem residue_laxXi_pole {N N₁ : ℕ} (U₀ : Matrix (Fin N) (Fin N) ℂ) {a : Fin N₁ → ℂ}
    (ha : Function.Injective a) (U : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (m : Fin N₁) :
    TauCeti.Contour.residue (fun z ↦ laxXi U₀ a U z) (a m) = -U m := by
  ext i j
  rw [residue_matrix_apply (meromorphicAt_laxXi_apply U₀ a U (a m)),
    residue_laxXi_apply_pole U₀ ha U m i j, Matrix.neg_apply]

/-- Entrywise complex residue of `laxXi U₀ a U` vanishes away from all marked poles $a_m$. -/
theorem residue_laxXi_apply_eq_zero_of_ne {N N₁ : ℕ} (U₀ : Matrix (Fin N) (Fin N) ℂ)
    (a : Fin N₁ → ℂ) (U : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) {z₀ : ℂ}
    (hz₀ : ∀ m : Fin N₁, z₀ ≠ a m) (i j : Fin N) :
    TauCeti.Contour.residue (fun z ↦ laxXi U₀ a U z i j) z₀ = 0 :=
  TauCeti.Contour.residue_eq_zero_of_analyticAt (analyticAt_laxXi_apply U₀ a U hz₀ i j)

/-- Matrix complex residue of `laxXi U₀ a U` vanishes away from all marked poles $a_m$. -/
theorem residue_laxXi_eq_zero_of_ne {N N₁ : ℕ} (U₀ : Matrix (Fin N) (Fin N) ℂ) (a : Fin N₁ → ℂ)
    (U : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) {z₀ : ℂ} (hz₀ : ∀ m : Fin N₁, z₀ ≠ a m) :
    TauCeti.Contour.residue (fun z ↦ laxXi U₀ a U z) z₀ = 0 :=
  TauCeti.Contour.residue_eq_zero_of_analyticAt (analyticAt_laxXi U₀ a U hz₀)

/-- Each entry of `laxEta V₀ b V` is complex-analytic at every point $z_0$ away from the poles
$b_n$. -/
theorem analyticAt_laxEta_apply {N N₂ : ℕ} (V₀ : Matrix (Fin N) (Fin N) ℂ) (b : Fin N₂ → ℂ)
    (V : Fin N₂ → Matrix (Fin N) (Fin N) ℂ) {z₀ : ℂ} (hz₀ : ∀ n : Fin N₂, z₀ ≠ b n)
    (i j : Fin N) :
    AnalyticAt ℂ (fun z ↦ laxEta V₀ b V z i j) z₀ :=
  analyticAt_laxXi_apply V₀ b V hz₀ i j

/-- The matrix function `laxEta V₀ b V` is complex-analytic at every $z_0 \notin \{b_n\}$. -/
theorem analyticAt_laxEta {N N₂ : ℕ} (V₀ : Matrix (Fin N) (Fin N) ℂ) (b : Fin N₂ → ℂ)
    (V : Fin N₂ → Matrix (Fin N) (Fin N) ℂ) {z₀ : ℂ} (hz₀ : ∀ n : Fin N₂, z₀ ≠ b n) :
    AnalyticAt ℂ (laxEta V₀ b V) z₀ :=
  analyticAt_laxXi V₀ b V hz₀

/-- Each entry of `laxEta V₀ b V` is meromorphic at every $z_0 \in \mathbb{C}$. -/
theorem meromorphicAt_laxEta_apply {N N₂ : ℕ} (V₀ : Matrix (Fin N) (Fin N) ℂ) (b : Fin N₂ → ℂ)
    (V : Fin N₂ → Matrix (Fin N) (Fin N) ℂ) (z₀ : ℂ) (i j : Fin N) :
    MeromorphicAt (fun z ↦ laxEta V₀ b V z i j) z₀ :=
  meromorphicAt_laxXi_apply V₀ b V z₀ i j

/-- The matrix function `laxEta V₀ b V` is meromorphic at every $z_0 \in \mathbb{C}$. -/
theorem meromorphicAt_laxEta {N N₂ : ℕ} (V₀ : Matrix (Fin N) (Fin N) ℂ) (b : Fin N₂ → ℂ)
    (V : Fin N₂ → Matrix (Fin N) (Fin N) ℂ) (z₀ : ℂ) :
    MeromorphicAt (laxEta V₀ b V) z₀ :=
  meromorphicAt_laxXi V₀ b V z₀

/-- Entrywise complex residue of `laxEta V₀ b V` at the simple pole $b_n$ when $b$ is injective.
-/
theorem residue_laxEta_apply_pole {N N₂ : ℕ} (V₀ : Matrix (Fin N) (Fin N) ℂ) {b : Fin N₂ → ℂ}
    (hb : Function.Injective b) (V : Fin N₂ → Matrix (Fin N) (Fin N) ℂ) (n : Fin N₂)
    (i j : Fin N) :
    TauCeti.Contour.residue (fun z ↦ laxEta V₀ b V z i j) (b n) = -V n i j :=
  residue_laxXi_apply_pole V₀ hb V n i j

/-- Matrix complex residue $\mathrm{res}_{z = b_n} \mathcal{L}_\eta(z) = -V_n$ when the marked
poles $b_n$ are pairwise distinct. -/
theorem residue_laxEta_pole {N N₂ : ℕ} (V₀ : Matrix (Fin N) (Fin N) ℂ) {b : Fin N₂ → ℂ}
    (hb : Function.Injective b) (V : Fin N₂ → Matrix (Fin N) (Fin N) ℂ) (n : Fin N₂) :
    TauCeti.Contour.residue (fun z ↦ laxEta V₀ b V z) (b n) = -V n :=
  residue_laxXi_pole V₀ hb V n

/-- Entrywise complex residue of `laxEta V₀ b V` vanishes away from all marked poles $b_n$. -/
theorem residue_laxEta_apply_eq_zero_of_ne {N N₂ : ℕ} (V₀ : Matrix (Fin N) (Fin N) ℂ)
    (b : Fin N₂ → ℂ) (V : Fin N₂ → Matrix (Fin N) (Fin N) ℂ) {z₀ : ℂ}
    (hz₀ : ∀ n : Fin N₂, z₀ ≠ b n) (i j : Fin N) :
    TauCeti.Contour.residue (fun z ↦ laxEta V₀ b V z i j) z₀ = 0 :=
  residue_laxXi_apply_eq_zero_of_ne V₀ b V hz₀ i j

/-- Matrix complex residue of `laxEta V₀ b V` vanishes away from all marked poles $b_n$. -/
theorem residue_laxEta_eq_zero_of_ne {N N₂ : ℕ} (V₀ : Matrix (Fin N) (Fin N) ℂ) (b : Fin N₂ → ℂ)
    (V : Fin N₂ → Matrix (Fin N) (Fin N) ℂ) {z₀ : ℂ} (hz₀ : ∀ n : Fin N₂, z₀ ≠ b n) :
    TauCeti.Contour.residue (fun z ↦ laxEta V₀ b V z) z₀ = 0 :=
  residue_laxXi_eq_zero_of_ne V₀ b V hz₀

end LaxAndResidues

/-! ### 3. Spectral Partial-Fraction Identities -/

section PartialFractions

/-- Spectral partial-fraction identity
$((z - a)(w - a))^{-1} = (w - z)^{-1} ((z - a)^{-1} - (w - a)^{-1})$ for $z \neq a$, $w \neq a$,
and $z \neq w$ in $\mathbb{C}$. -/
theorem inv_sub_mul_sub_eq {z w a : ℂ} (hz : z ≠ a) (hw : w ≠ a) (hzw : z ≠ w) :
    ((z - a) * (w - a))⁻¹ = (w - z)⁻¹ * ((z - a)⁻¹ - (w - a)⁻¹) := by
  have hza : z - a ≠ 0 := sub_ne_zero.mpr hz
  have hwa : w - a ≠ 0 := sub_ne_zero.mpr hw
  have hwz : w - z ≠ 0 := sub_ne_zero.mpr hzw.symm
  field_simp
  ring

/-- Two-pole partial-fraction identity
$((z - a)(z - b))^{-1} = (a - b)^{-1} ((z - a)^{-1} - (z - b)^{-1})$ for $a \neq b$, $z \neq a$,
and $z \neq b$ in $\mathbb{C}$. -/
theorem inv_sub_mul_sub_poles_eq {z a b : ℂ} (hab : a ≠ b) (hza : z ≠ a) (hzb : z ≠ b) :
    ((z - a) * (z - b))⁻¹ = (a - b)⁻¹ * ((z - a)⁻¹ - (z - b)⁻¹) := by
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hza' : z - a ≠ 0 := sub_ne_zero.mpr hza
  have hzb' : z - b ≠ 0 := sub_ne_zero.mpr hzb
  field_simp
  ring

end PartialFractions

end Papers.arxiv_2012_04431

end
