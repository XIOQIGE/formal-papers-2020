module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Bobrow, Junjia Zhang, Yi Li, "Hund's
   coupling-assisted ferromagnetic percolation transition in a multiorbital flat band",
   arXiv:2011.10554 (v4), https://arxiv.org/abs/2011.10554, DOI:
   https://doi.org/10.1103/PhysRevB.104.064442. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10554.TorusSpectralBound
import all Papers.arxiv_2011_10554.PercolationOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-Torus Flat-Band Spectral Bound and Many-Body Subspace Characterization

Bloch band-eigenoperator diagonalization, single-particle flat-band spectral bound, and exact
characterization of the `N_e`-particle flat-band subspace on the finite `L₁ × L₂` torus for
`arXiv:2011.10554v4`:

* Bloch band eigenoperators `eigenCreate`, `eigenAnnihilate`, adjointness, CAR, and spectral
  decomposition `singleParticleHam_eq_sum_eigenCreate`.
* Strict top-band spectral inequality `blochHam_eigenvalue_le_bandEfp` and uniqueness of the
  flat-band branch `existsUnique_blochHam_eigenvalue_eq_bandEfp` when `t_{fp}² > 3 t_p t_f`.
* Nonnegativity `phSingleParticleHam_sub_flatBand_nonneg` and exact flat-band kernel equivalence
  `phSingleParticleHam_eq_flatBand_iff_mem_flatBandFockSpan`.
-/

namespace Papers.arxiv_2011_10554

open Complex
open scoped ComplexConjugate Matrix

public section

private lemma orthProjKernel_eq {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]
    (t_f t_fp : ℝ) (m m' : OrbitalSite L₁ L₂) : orthProjKernel t_f t_fp m m' =
      (if m = m' then 1 else 0) -
        ∑ R : FCell L₁ L₂, localizedWavefn t_f t_fp R m * dualWavefn t_f t_fp R m' := rfl
private lemma orthAnnihilate_eq {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]
    (t_f t_fp : ℝ) (m : OrbitalSite L₁ L₂) (σ : Spin) : orthAnnihilate t_f t_fp m σ =
      ∑ m' : OrbitalSite L₁ L₂, (orthProjKernel t_f t_fp m m' : ℂ) • annihilateOp m' σ := rfl
private lemma flatBandFockSpan_zero {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂] (t_f t_fp : ℝ) :
    (flatBandFockSpan t_f t_fp 0 : Submodule ℂ (FockSpace (OrbitalSite L₁ L₂))) =
      Submodule.span ℂ {vacuumState} := rfl
private lemma flatBandFockSpan_succ {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]
    (t_f t_fp : ℝ) (n : ℕ) :
    (flatBandFockSpan t_f t_fp (n + 1) : Submodule ℂ (FockSpace (OrbitalSite L₁ L₂))) =
      ⨆ (R : FCell L₁ L₂) (σ : Spin),
        (flatBandFockSpan t_f t_fp n).map (localizedCreate t_f t_fp R σ) := rfl

/-! ### Bloch Band Eigenoperators and Spectral Diagonalization -/

section EigenOperators

variable {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]

private noncomputable def blochU (t_p t_f t_fp μ_p : ℝ) (k : ℝ × ℝ) :
    Matrix (Fin 5) (Fin 5) ℂ :=
  ((blochHam_isHermitian t_p t_f t_fp μ_p k).eigenvectorUnitary : Matrix (Fin 5) (Fin 5) ℂ)

private lemma blochU_star_mul (t_p t_f t_fp μ_p : ℝ) (k : ℝ × ℝ) (γ γ' : Fin 5) :
    (∑ α : Fin 5, star (blochU t_p t_f t_fp μ_p k α γ) * blochU t_p t_f t_fp μ_p k α γ') =
      if γ = γ' then 1 else 0 := by
  simpa [blochU, Unitary.coe_star, Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply] using
    congrFun (congrFun (Unitary.coe_star_mul_self
      (blochHam_isHermitian t_p t_f t_fp μ_p k).eigenvectorUnitary) γ) γ'

private lemma blochU_mul_star (t_p t_f t_fp μ_p : ℝ) (k : ℝ × ℝ) (α β : Fin 5) :
    (∑ γ : Fin 5, blochU t_p t_f t_fp μ_p k α γ * star (blochU t_p t_f t_fp μ_p k β γ)) =
      if α = β then 1 else 0 := by
  simpa [blochU, Unitary.coe_star, Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply] using
    congrFun (congrFun (Unitary.coe_mul_star_self
      (blochHam_isHermitian t_p t_f t_fp μ_p k).eigenvectorUnitary) α) β

/-- Bloch band creation operator `c†_{q, γ, σ}` diagonalizing `blochHam` at momentum `q`. -/
noncomputable def eigenCreate (t_p t_f t_fp μ_p : ℝ)
    (q : ZMod L₁ × ZMod L₂) (γ : Fin 5) (σ : Spin) : FockOp (OrbitalSite L₁ L₂) :=
  ∑ α : Fin 5, ((blochHam_isHermitian t_p t_f t_fp μ_p
    (torusMomentum L₁ L₂ q)).eigenvectorUnitary : Matrix (Fin 5) (Fin 5) ℂ) α γ •
    blochCreate q α σ

/-- Bloch band annihilation operator `c_{q, γ, σ}` diagonalizing `blochHam` at momentum `q`. -/
noncomputable def eigenAnnihilate (t_p t_f t_fp μ_p : ℝ)
    (q : ZMod L₁ × ZMod L₂) (γ : Fin 5) (σ : Spin) : FockOp (OrbitalSite L₁ L₂) :=
  ∑ α : Fin 5, star (((blochHam_isHermitian t_p t_f t_fp μ_p
    (torusMomentum L₁ L₂ q)).eigenvectorUnitary : Matrix (Fin 5) (Fin 5) ℂ) α γ) •
    blochAnnihilate q α σ

/-- Definitional expansion of `eigenCreate`. -/
lemma eigenCreate_def (t_p t_f t_fp μ_p : ℝ) (q : ZMod L₁ × ZMod L₂) (γ : Fin 5) (σ : Spin) :
    eigenCreate t_p t_f t_fp μ_p q γ σ = ∑ α : Fin 5, ((blochHam_isHermitian t_p t_f t_fp μ_p
      (torusMomentum L₁ L₂ q)).eigenvectorUnitary : Matrix (Fin 5) (Fin 5) ℂ) α γ •
      blochCreate q α σ := by unfold eigenCreate; rfl

/-- Definitional expansion of `eigenAnnihilate`. -/
lemma eigenAnnihilate_def (t_p t_f t_fp μ_p : ℝ) (q : ZMod L₁ × ZMod L₂) (γ : Fin 5)
    (σ : Spin) : eigenAnnihilate t_p t_f t_fp μ_p q γ σ = ∑ α : Fin 5,
      star (((blochHam_isHermitian t_p t_f t_fp μ_p
        (torusMomentum L₁ L₂ q)).eigenvectorUnitary : Matrix (Fin 5) (Fin 5) ℂ) α γ) •
        blochAnnihilate q α σ := by unfold eigenAnnihilate; rfl

private lemma eigenCreate_eq_blochU (t_p t_f t_fp μ_p : ℝ) (q : ZMod L₁ × ZMod L₂) (γ : Fin 5)
    (σ : Spin) : eigenCreate t_p t_f t_fp μ_p q γ σ = ∑ α : Fin 5,
      blochU t_p t_f t_fp μ_p (torusMomentum L₁ L₂ q) α γ • blochCreate q α σ :=
  eigenCreate_def ..

private lemma eigenAnnihilate_eq_blochU (t_p t_f t_fp μ_p : ℝ) (q : ZMod L₁ × ZMod L₂)
    (γ : Fin 5) (σ : Spin) : eigenAnnihilate t_p t_f t_fp μ_p q γ σ = ∑ α : Fin 5,
      star (blochU t_p t_f t_fp μ_p (torusMomentum L₁ L₂ q) α γ) •
        blochAnnihilate q α σ := eigenAnnihilate_def ..

/-- Bloch band annihilation operators annihilate the vacuum state. -/
@[simp] lemma eigenAnnihilate_vacuumState (t_p t_f t_fp μ_p : ℝ)
    (q : ZMod L₁ × ZMod L₂) (γ : Fin 5) (σ : Spin) :
    eigenAnnihilate t_p t_f t_fp μ_p q γ σ vacuumState = 0 := by
  rw [eigenAnnihilate_def]; simp [LinearMap.sum_apply, blochAnnihilate_vacuumState]

/-- `eigenAnnihilate` is the Hermitian adjoint of `eigenCreate` under `fockInner`. -/
theorem fockInner_eigenCreate_left (t_p t_f t_fp μ_p : ℝ)
    (q : ZMod L₁ × ZMod L₂) (γ : Fin 5) (σ : Spin) (φ ψ : FockSpace (OrbitalSite L₁ L₂)) :
    fockInner (eigenCreate t_p t_f t_fp μ_p q γ σ φ) ψ =
      fockInner φ (eigenAnnihilate t_p t_f t_fp μ_p q γ σ ψ) := by
  rw [eigenCreate_def, eigenAnnihilate_def]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, fockInner_sum_left, fockInner_smul_left,
    fockInner_sum_right, fockInner_smul_right, fockInner_blochCreate_left]; rfl

/-- Right-argument adjoint identity for `eigenCreate` and `eigenAnnihilate`. -/
theorem fockInner_eigenCreate_right (t_p t_f t_fp μ_p : ℝ)
    (q : ZMod L₁ × ZMod L₂) (γ : Fin 5) (σ : Spin) (φ ψ : FockSpace (OrbitalSite L₁ L₂)) :
    fockInner φ (eigenCreate t_p t_f t_fp μ_p q γ σ ψ) =
      fockInner (eigenAnnihilate t_p t_f t_fp μ_p q γ σ φ) ψ := by
  rw [← Complex.conj_conj (fockInner φ (eigenCreate t_p t_f t_fp μ_p q γ σ ψ)),
    fockInner_conj_symm, fockInner_eigenCreate_left, fockInner_conj_symm]

/-- Band-eigenoperator canonical anticommutation
`{c_{q,γ,σ}, c†_{q',γ',σ'}} = δ_{q,q'} δ_{γ,γ'} δ_{σ,σ'}`. -/
theorem eigenAnnihilate_mul_eigenCreate_add_swap (t_p t_f t_fp μ_p : ℝ)
    (q q' : ZMod L₁ × ZMod L₂) (γ γ' : Fin 5) (σ σ' : Spin) :
    eigenAnnihilate t_p t_f t_fp μ_p q γ σ * eigenCreate t_p t_f t_fp μ_p q' γ' σ' +
        eigenCreate t_p t_f t_fp μ_p q' γ' σ' * eigenAnnihilate t_p t_f t_fp μ_p q γ σ =
      if q = q' ∧ γ = γ' ∧ σ = σ' then 1 else 0 := by
  rw [eigenAnnihilate_eq_blochU, eigenCreate_eq_blochU]; simp only [Finset.sum_mul]
  simp only [smul_mul_assoc, Finset.mul_sum, mul_smul_comm, smul_smul]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_add_distrib]
  let U := blochU t_p t_f t_fp μ_p
  let k := torusMomentum L₁ L₂ q; let k' := torusMomentum L₁ L₂ q'
  rw [Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ show
      (U k' β γ' * star (U k α γ)) • (blochAnnihilate q α σ * blochCreate q' β σ') +
        (star (U k α γ) * U k' β γ') • (blochCreate q' β σ' * blochAnnihilate q α σ) =
      if q = q' ∧ α = β ∧ σ = σ' then (star (U k α γ) * U k' β γ') • 1 else 0 from by
    rw [mul_comm (U k' β γ'), ← smul_add, blochAnnihilate_mul_blochCreate_add_swap]
    split_ifs <;> simp]
  by_cases hcond : q = q' ∧ σ = σ'
  · rcases hcond with ⟨rfl, rfl⟩
    simp only [true_and, and_true, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.sum_smul]; dsimp only [U, k, k']; rw [blochU_star_mul]
    split_ifs <;> simp_all
  · simp only [show ¬(q = q' ∧ γ = γ' ∧ σ = σ') from fun h ↦ hcond ⟨h.1, h.2.2⟩, ite_false]
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      split_ifs with h; exacts [absurd ⟨h.1, h.2.2⟩ hcond, rfl]

private lemma sum_smul_anticomm {A : Type*} [Ring A] [Algebra ℂ A] {ι : Type*} [Fintype ι]
    (a b : ι → ℂ) (f g : ι → A) (h : ∀ i j, f i * g j + g j * f i = 0) :
    (∑ i, a i • f i) * (∑ j, b j • g j) + (∑ j, b j • g j) * (∑ i, a i • f i) = 0 := by
  simp only [Finset.sum_mul]
  simp only [smul_mul_assoc, Finset.mul_sum, mul_smul_comm, smul_smul]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
    rw [mul_comm (b j), ← smul_add, h i j, smul_zero]

/-- Band-eigenoperator creation operators anticommute. -/
theorem eigenCreate_mul_eigenCreate_add_swap (t_p t_f t_fp μ_p : ℝ)
    (q q' : ZMod L₁ × ZMod L₂) (γ γ' : Fin 5) (σ σ' : Spin) :
    eigenCreate t_p t_f t_fp μ_p q γ σ * eigenCreate t_p t_f t_fp μ_p q' γ' σ' +
        eigenCreate t_p t_f t_fp μ_p q' γ' σ' * eigenCreate t_p t_f t_fp μ_p q γ σ = 0 := by
  rw [eigenCreate_eq_blochU, eigenCreate_eq_blochU]
  exact sum_smul_anticomm _ _ _ _ fun _ _ ↦ blochCreate_mul_blochCreate_add_swap ..

/-- Band-eigenoperator annihilation operators anticommute. -/
theorem eigenAnnihilate_mul_eigenAnnihilate_add_swap (t_p t_f t_fp μ_p : ℝ)
    (q q' : ZMod L₁ × ZMod L₂) (γ γ' : Fin 5) (σ σ' : Spin) :
    eigenAnnihilate t_p t_f t_fp μ_p q γ σ * eigenAnnihilate t_p t_f t_fp μ_p q' γ' σ' +
        eigenAnnihilate t_p t_f t_fp μ_p q' γ' σ' *
          eigenAnnihilate t_p t_f t_fp μ_p q γ σ = 0 := by
  rw [eigenAnnihilate_eq_blochU, eigenAnnihilate_eq_blochU]
  exact sum_smul_anticomm _ _ _ _ fun _ _ ↦ blochAnnihilate_mul_blochAnnihilate_add_swap ..

/-- Inverse unitary expansion of `blochAnnihilate` in the eigenoperator basis. -/
theorem blochAnnihilate_eq_sum_eigenAnnihilate (t_p t_f t_fp μ_p : ℝ)
    (q : ZMod L₁ × ZMod L₂) (α : Fin 5) (σ : Spin) : blochAnnihilate q α σ =
      ∑ γ : Fin 5, ((blochHam_isHermitian t_p t_f t_fp μ_p
        (torusMomentum L₁ L₂ q)).eigenvectorUnitary : Matrix (Fin 5) (Fin 5) ℂ) α γ •
        eigenAnnihilate t_p t_f t_fp μ_p q γ σ := by
  change blochAnnihilate q α σ = ∑ γ : Fin 5,
    blochU t_p t_f t_fp μ_p (torusMomentum L₁ L₂ q) α γ • eigenAnnihilate t_p t_f t_fp μ_p q γ σ
  simp_rw [eigenAnnihilate_eq_blochU, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, blochU_mul_star]
  rw [Finset.sum_eq_single α (fun _ _ hne ↦ by simp [hne.symm])
    (fun h ↦ absurd (Finset.mem_univ α) h)]; simp

/-- Total particle number operator in the Bloch band-eigenoperator basis. -/
theorem totalNumOp_eq_sum_eigenCreate (t_p t_f t_fp μ_p : ℝ) : totalNumOp (OrbitalSite L₁ L₂) =
      ∑ q : ZMod L₁ × ZMod L₂, ∑ γ : Fin 5, ∑ σ : Spin,
        eigenCreate t_p t_f t_fp μ_p q γ σ * eigenAnnihilate t_p t_f t_fp μ_p q γ σ := by
  rw [totalNumOp_eq_sum_blochCreate]; refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_comm]; refine (Finset.sum_congr rfl fun σ _ ↦ ?_).trans Finset.sum_comm
  simp_rw [eigenCreate_eq_blochU, eigenAnnihilate_eq_blochU]; simp only [Finset.sum_mul]
  simp only [smul_mul_assoc, Finset.mul_sum, mul_smul_comm, smul_smul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun γ β ↦ _ •
    (blochCreate q α σ * blochAnnihilate q β σ)), ← Finset.sum_smul,
    mul_comm (star (blochU t_p t_f t_fp μ_p (torusMomentum L₁ L₂ q) _ _)), blochU_mul_star]
  rw [Finset.sum_eq_single α (fun _ _ hne ↦ by simp [hne.symm])
    (fun h ↦ absurd (Finset.mem_univ α) h)]; simp

private lemma blochHam_entry_eq_sum_eigenvalues (t_p t_f t_fp μ_p : ℝ) (k : ℝ × ℝ)
    (α β : Fin 5) : blochHam t_p t_f t_fp μ_p k α β = ∑ γ : Fin 5, blochU t_p t_f t_fp μ_p k α γ *
      ((blochHam_isHermitian t_p t_f t_fp μ_p k).eigenvalues γ : ℂ) *
      star (blochU t_p t_f t_fp μ_p k β γ) := by
  let hA := blochHam_isHermitian t_p t_f t_fp μ_p k
  have hspec := congrFun (congrFun hA.spectral_theorem α) β
  rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply] at hspec; rw [hspec]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single γ (fun _ _ hne ↦ by simp [hne])
    (fun h ↦ absurd (Finset.mem_univ γ) h)]
  simp only [Matrix.diagonal_apply_eq, Function.comp_apply, Matrix.star_apply, blochU]; rfl

/-- Exact eigenoperator diagonalization of `singleParticleHam` at `μ_f = muFCrit`. -/
theorem singleParticleHam_eq_sum_eigenCreate (t_p t_f t_fp μ_p : ℝ) :
    (singleParticleHam t_p t_f t_fp μ_p (muFCrit t_p t_f t_fp μ_p) :
        FockOp (OrbitalSite L₁ L₂)) =
      ∑ q : ZMod L₁ × ZMod L₂, ∑ γ : Fin 5, ∑ σ : Spin, ((blochHam_isHermitian t_p t_f t_fp μ_p
        (torusMomentum L₁ L₂ q)).eigenvalues γ : ℂ) •
        (eigenCreate t_p t_f t_fp μ_p q γ σ * eigenAnnihilate t_p t_f t_fp μ_p q γ σ) := by
  rw [singleParticleHam_eq_sum_blochHam]; refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun γ σ ↦ ((blochHam_isHermitian
    t_p t_f t_fp μ_p (torusMomentum L₁ L₂ q)).eigenvalues γ : ℂ) • _)]
  conv_lhs => arg 2; intro α; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp_rw [blochHam_entry_eq_sum_eigenvalues, Finset.sum_smul]
  conv_lhs => arg 2; intro α; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [eigenCreate_eq_blochU, eigenAnnihilate_eq_blochU, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [Finset.mul_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun β _ ↦ by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]; congr 1; ring

/-- Difference between the flat-band energy multiple of `totalNumOp` and `singleParticleHam`
at `μ_f = muFCrit`, expressed in band eigenoperators. -/
theorem bandEfp_smul_totalNumOp_sub_singleParticleHam (t_p t_f t_fp μ_p : ℝ) :
    ((bandEfp t_p t_f t_fp μ_p : ℝ) : ℂ) • totalNumOp (OrbitalSite L₁ L₂) -
        singleParticleHam t_p t_f t_fp μ_p (muFCrit t_p t_f t_fp μ_p) =
      ∑ q : ZMod L₁ × ZMod L₂, ∑ γ : Fin 5, ∑ σ : Spin,
        ((bandEfp t_p t_f t_fp μ_p - (blochHam_isHermitian t_p t_f t_fp μ_p
          (torusMomentum L₁ L₂ q)).eigenvalues γ : ℝ) : ℂ) •
          (eigenCreate t_p t_f t_fp μ_p q γ σ * eigenAnnihilate t_p t_f t_fp μ_p q γ σ) := by
  rw [totalNumOp_eq_sum_eigenCreate t_p t_f t_fp μ_p, singleParticleHam_eq_sum_eigenCreate,
    Finset.smul_sum]
  simp_rw [← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_sub_distrib, ← sub_smul,
    ofReal_sub]

end EigenOperators

/-! ### Bloch Spectral Bound and Unique Top Eigenvalue -/

section SpectralBound

private lemma blochHam_charpoly_eq_prod {t_p t_f t_fp μ_p : ℝ} (ht_f : t_f ≠ 0) (k : ℝ × ℝ) :
    (∏ i : Fin 5, (Polynomial.X - Polynomial.C
      (((blochHam_isHermitian t_p t_f t_fp μ_p k).eigenvalues i : ℝ) : ℂ))) =
      (Polynomial.X - Polynomial.C (bandEfp t_p t_f t_fp μ_p : ℂ)) *
      (Polynomial.X - Polynomial.C (bandEpPlus t_p μ_p : ℂ)) *
      (Polynomial.X - Polynomial.C (bandE2Plus t_p μ_p k : ℂ)) *
      (Polynomial.X - Polynomial.C (bandE2Minus t_p μ_p k : ℂ)) *
      (Polynomial.X - Polynomial.C (bandE1 t_p t_f μ_p k : ℂ)) := by
  refine ((blochHam_isHermitian t_p t_f t_fp μ_p k).charpoly_eq).symm.trans (Polynomial.funext
    fun E ↦ ?_)
  rw [Matrix.eval_charpoly, show Matrix.scalar (Fin 5) E = E • (1 : Matrix (Fin 5) (Fin 5) ℂ) from
      by ext i j; by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij],
    blochHam_charpoly ht_f k E]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

/-- Every eigenvalue of `blochHam` is bounded above by `bandEfp` when `t_fp² > 3 t_p t_f`. -/
theorem blochHam_eigenvalue_le_bandEfp {t_p t_f t_fp : ℝ}
    (ht_p : 0 < t_p) (ht_f : 0 < t_f) (ht_fp : 0 < t_fp) (htop : 3 * t_p * t_f < t_fp ^ 2)
    (μ_p : ℝ) (k : ℝ × ℝ) (γ : Fin 5) :
    (blochHam_isHermitian t_p t_f t_fp μ_p k).eigenvalues γ ≤ bandEfp t_p t_f t_fp μ_p := by
  set e := (blochHam_isHermitian t_p t_f t_fp μ_p k).eigenvalues
  have hpoly := (congrArg (Polynomial.eval (e γ : ℂ)) (blochHam_charpoly_eq_prod (t_p := t_p)
    (t_f := t_f) (t_fp := t_fp) (μ_p := μ_p) ht_f.ne' k)).symm
  rw [Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ γ) (by simp [e])] at hpoly
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    mul_eq_zero] at hpoly
  rcases (flatBand_strictly_highest_iff ht_p ht_f ht_fp μ_p).mpr htop k with ⟨h1, h2, h3, h4⟩
  rcases hpoly with (((h | h) | h) | h) | h <;>
    have := Complex.ofReal_inj.mp (sub_eq_zero.mp h) <;> linarith

/-- When `t_fp² > 3 t_p t_f`, each `blochHam` matrix has a unique eigenvalue equal to
`bandEfp`. -/
theorem existsUnique_blochHam_eigenvalue_eq_bandEfp {t_p t_f t_fp : ℝ}
    (ht_p : 0 < t_p) (ht_f : 0 < t_f) (ht_fp : 0 < t_fp) (htop : 3 * t_p * t_f < t_fp ^ 2)
    (μ_p : ℝ) (k : ℝ × ℝ) : ∃! γ : Fin 5,
      (blochHam_isHermitian t_p t_f t_fp μ_p k).eigenvalues γ = bandEfp t_p t_f t_fp μ_p := by
  set e := (blochHam_isHermitian t_p t_f t_fp μ_p k).eigenvalues
  have hpoly := blochHam_charpoly_eq_prod (t_p := t_p) (t_f := t_f) (t_fp := t_fp)
    (μ_p := μ_p) ht_f.ne' k
  have heval := congrArg (Polynomial.eval (bandEfp t_p t_f t_fp μ_p : ℂ)) hpoly
  simp only [Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_self, zero_mul, Finset.prod_eq_zero_iff, Finset.mem_univ,
    true_and] at heval
  obtain ⟨γ₀, hγ₀⟩ := heval; let E := bandEfp t_p t_f t_fp μ_p
  let P (x : ℝ) := Polynomial.X - Polynomial.C (x : ℂ)
  have hγ₀' : e γ₀ = E := Complex.ofReal_inj.mp (sub_eq_zero.mp hγ₀).symm
  refine ⟨γ₀, hγ₀', fun γ₁ hγ₁ ↦ by_contra fun hne ↦ ?_⟩
  have hfac : (∏ i : Fin 5, P (e i)) = P E * (P E * ∏ i ∈ (Finset.univ.erase γ₁).erase γ₀,
      P (e i)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ γ₁), show e γ₁ = E from hγ₁]
    congr 1; rw [← Finset.mul_prod_erase (Finset.univ.erase γ₁) _
      (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩), hγ₀']
  have hzero := (congrArg (Polynomial.eval (E : ℂ)) (mul_left_cancel₀
    (Polynomial.X_sub_C_ne_zero _) (show P E * (P E * ∏ i ∈ (Finset.univ.erase γ₁).erase γ₀,
      P (e i)) = P E * (P (bandEpPlus t_p μ_p) * P (bandE2Plus t_p μ_p k) *
      P (bandE2Minus t_p μ_p k) * P (bandE1 t_p t_f μ_p k)) from by
    dsimp [P, E]; rw [← hfac, hpoly]; ring))).symm
  simp only [P, E, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    sub_self, zero_mul, mul_eq_zero, sub_eq_zero, Complex.ofReal_inj] at hzero
  rcases (flatBand_strictly_highest_iff ht_p ht_f ht_fp μ_p).mpr htop k with ⟨h1, h2, h3, h4⟩
  rcases hzero with ((h | h) | h) | h <;> linarith

private lemma phSingleParticleHam_sub_flatBand_re_eq_sum {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]
    (t_p t_f t_fp μ_p U_p U_f J : ℝ) (ψ : FockSpace (OrbitalSite L₁ L₂)) :
    (fockInner ψ (phSingleParticleHam t_p t_f t_fp μ_p (muFCritPh t_p t_f t_fp μ_p U_p U_f J)
      U_p U_f J ψ - ((phFlatBandEnergy t_p t_f t_fp μ_p U_p J : ℝ) : ℂ) •
      totalNumOp (OrbitalSite L₁ L₂) ψ)).re =
      ∑ q : ZMod L₁ × ZMod L₂, ∑ γ : Fin 5, ∑ σ : Spin,
        (bandEfp t_p t_f t_fp (μ_p - U_p / 2 - J / 2) -
          (blochHam_isHermitian t_p t_f t_fp (μ_p - U_p / 2 - J / 2)
            (torusMomentum L₁ L₂ q)).eigenvalues γ) *
          (fockInner (eigenAnnihilate t_p t_f t_fp (μ_p - U_p / 2 - J / 2) q γ σ ψ)
            (eigenAnnihilate t_p t_f t_fp (μ_p - U_p / 2 - J / 2) q γ σ ψ)).re := by
  let μ_p' := μ_p - U_p / 2 - J / 2
  rw [phSingleParticleHam_eq_neg_singleParticleHam, muFCritPh_sub_half_eq_muFCrit,
    phFlatBandEnergy_def, ← bandEfp_def, LinearMap.neg_apply, ofReal_neg, neg_smul,
    sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← LinearMap.smul_apply, ← LinearMap.sub_apply,
    bandEfp_smul_totalNumOp_sub_singleParticleHam]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, mul_apply_eq_comp, fockInner_sum_right,
    fockInner_smul_right, fockInner_eigenCreate_right, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Single-particle flat-band spectral lower bound for `phSingleParticleHam` on the finite torus
when `t_{fp}² > 3 t_p t_f`. -/
theorem phSingleParticleHam_sub_flatBand_nonneg {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]
    {t_p t_f t_fp : ℝ} (ht_p : 0 < t_p) (ht_f : 0 < t_f) (ht_fp : 0 < t_fp)
    (htop : 3 * t_p * t_f < t_fp ^ 2) (μ_p U_p U_f J : ℝ)
    (ψ : FockSpace (OrbitalSite L₁ L₂)) : 0 ≤ (fockInner ψ
      (phSingleParticleHam t_p t_f t_fp μ_p (muFCritPh t_p t_f t_fp μ_p U_p U_f J) U_p U_f J ψ -
        ((phFlatBandEnergy t_p t_f t_fp μ_p U_p J : ℝ) : ℂ) •
          totalNumOp (OrbitalSite L₁ L₂) ψ)).re := by
  rw [phSingleParticleHam_sub_flatBand_re_eq_sum]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun γ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (sub_nonneg.mpr (blochHam_eigenvalue_le_bandEfp ht_p ht_f ht_fp htop _ _ γ))
      (fockInner_self_re_nonneg _)

end SpectralBound

/-! ### Flat-Band Eigenvector, Kernel Characterization, and Commutator Induction -/

section FlatBandGap

variable {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]

/-- Fourier transform of the localized flat-band state at unit cell `0`. -/
noncomputable def blochFlatVec (t_f t_fp : ℝ) (q : ZMod L₁ × ZMod L₂) (α : Fin 5) : ℂ :=
  ∑ R : FCell L₁ L₂, torusChar q R * (localizedWavefn t_f t_fp R (cellOrbital 0 α) : ℂ)

/-- Definitional expansion of `blochFlatVec`. -/
lemma blochFlatVec_def (t_f t_fp : ℝ) (q : ZMod L₁ × ZMod L₂) (α : Fin 5) :
    blochFlatVec t_f t_fp q α =
      ∑ R : FCell L₁ L₂, torusChar q R * (localizedWavefn t_f t_fp R (cellOrbital 0 α) : ℂ) := by
  unfold blochFlatVec; rfl

/-- The `f`-orbital component of `blochFlatVec` equals `t_{fp} / normFactor t_f t_fp`. -/
@[simp] lemma blochFlatVec_four (t_f t_fp : ℝ) (q : ZMod L₁ × ZMod L₂) :
    blochFlatVec t_f t_fp q 4 = ((t_fp / normFactor t_f t_fp : ℝ) : ℂ) := by
  rw [blochFlatVec_def, Finset.sum_eq_single ((0, 0) : FCell L₁ L₂) (fun R _ hne ↦ by
    simp only [cellOrbital_four, localizedWavefn_fSite]
    split_ifs with h; exacts [absurd h.symm hne, by simp])
    (fun h ↦ absurd (Finset.mem_univ ((0, 0) : FCell L₁ L₂)) h)]
  simp [cellOrbital_four, torusChar_zero, localizedWavefn_fSite,
    show (0 : FCell L₁ L₂) = (0, 0) from rfl]

private lemma torusChar_mul_blochFlatVec (t_f t_fp : ℝ) (q : ZMod L₁ × ZMod L₂)
    (R : FCell L₁ L₂) (α : Fin 5) : torusChar q R * blochFlatVec t_f t_fp q α =
      ∑ R'' : FCell L₁ L₂,
        torusChar q R'' * (localizedWavefn t_f t_fp R'' (cellOrbital R α) : ℂ) := by
  rw [blochFlatVec_def, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight R) _ _ fun R' ↦ ?_
  change torusChar q R * (torusChar q R' * _) = torusChar q (R'.1 + R.1, R'.2 + R.2) *
    (localizedWavefn t_f t_fp (R'.1 + R.1, R'.2 + R.2) (cellOrbital R α) : ℂ)
  conv_rhs => rw [localizedWavefn_cellOrbital_shift]
  rw [add_sub_cancel_right, add_sub_cancel_right, torusChar_add]; ring

/-- Bloch-basis expansion of the localized flat-band creation operator `a†_{R₀, σ}`. -/
theorem localizedCreate_eq_sum_blochCreate (t_f t_fp : ℝ) (R₀ : FCell L₁ L₂) (σ : Spin) :
    localizedCreate t_f t_fp R₀ σ = ((1 / Real.sqrt (L₁ * L₂ : ℕ) : ℝ) : ℂ) •
      ∑ q : ZMod L₁ × ZMod L₂, ∑ α : Fin 5,
        (star (torusChar q R₀) * blochFlatVec t_f t_fp q α) • blochCreate q α σ := by
  rw [localizedCreate_def, sum_orbitalSite_eq_sum_cellOrbital]
  simp_rw [createOp_cellOrbital_eq_sum_blochCreate, Finset.smul_sum, smul_smul]
  conv_lhs => rw [Finset.sum_comm]; arg 2; intro α; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← Finset.sum_smul]; congr 1; rw [blochFlatVec_def, Finset.mul_sum, Finset.mul_sum]
  refine (Fintype.sum_equiv (Equiv.subLeft R₀) _ _ fun R ↦ ?_).symm
  change _ = ↑(localizedWavefn t_f t_fp R₀ (cellOrbital (R₀.1 - R.1, R₀.2 - R.2) α)) *
    (_ * star (torusChar q (R₀.1 - R.1, R₀.2 - R.2)))
  conv_rhs => rw [localizedWavefn_cellOrbital_shift]
  rw [sub_sub_cancel, sub_sub_cancel, show star (torusChar q (R₀.1 - R.1, R₀.2 - R.2)) =
    star (torusChar q R₀) * torusChar q R from by
      rw [← torusChar_neg, ← torusChar_neg, show (-(R₀.1 - R.1), -(R₀.2 - R.2)) =
        ((-R₀.1) + R.1, (-R₀.2) + R.2) from Prod.ext (by ring) (by ring)]
      exact torusChar_add q (-R₀.1, -R₀.2) R]; ring

private lemma blochAnnihilate_blochCreate_vacuum (q q' : ZMod L₁ × ZMod L₂) (α β : Fin 5)
    (σ σ' : Spin) : blochAnnihilate q α σ (blochCreate q' β σ' vacuumState) =
      if q = q' ∧ α = β ∧ σ = σ' then vacuumState else 0 := by
  have h := LinearMap.congr_fun (blochAnnihilate_mul_blochCreate_add_swap q q' α β σ σ')
    (vacuumState : FockSpace (OrbitalSite L₁ L₂))
  simp only [LinearMap.add_apply, mul_apply_eq_comp, blochAnnihilate_vacuumState, map_zero,
    add_zero] at h; rw [h]; split_ifs <;> simp

private lemma singleParticleHam_blochCreate_vac {t_p t_f t_fp μ_p : ℝ}
    (q : ZMod L₁ × ZMod L₂) (γ : Fin 5) : singleParticleHam t_p t_f t_fp μ_p
      (muFCrit t_p t_f t_fp μ_p) (blochCreate q γ .up vacuumState) =
      ∑ α : Fin 5, blochHam t_p t_f t_fp μ_p (torusMomentum L₁ L₂ q) α γ •
        blochCreate q α .up vacuumState := by
  rw [singleParticleHam_eq_sum_blochHam]; simp only [LinearMap.sum_apply, LinearMap.smul_apply,
    mul_apply_eq_comp, blochAnnihilate_blochCreate_vacuum]
  rw [Finset.sum_eq_single q (fun _ _ hne ↦ by simp [hne]) (fun h ↦ absurd (Finset.mem_univ q) h)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_eq_single γ (fun _ _ hne ↦ by simp [hne]) (fun h ↦ absurd (Finset.mem_univ γ) h),
    Finset.sum_eq_single Spin.up (fun _ _ hne ↦ by simp [hne])
      (fun h ↦ absurd (Finset.mem_univ Spin.up) h)]; simp

/-- `blochFlatVec t_f t_fp q` is an exact eigenvector of `blochHam` with eigenvalue `bandEfp`. -/
theorem blochHam_mulVec_blochFlatVec {t_p t_f t_fp μ_p : ℝ} (ht_f : t_f ≠ 0)
    (q : ZMod L₁ × ZMod L₂) :
    blochHam t_p t_f t_fp μ_p (torusMomentum L₁ L₂ q) *ᵥ blochFlatVec t_f t_fp q =
      (bandEfp t_p t_f t_fp μ_p : ℂ) • blochFlatVec t_f t_fp q := by
  ext α₀; let c : ℂ := ((1 / Real.sqrt (L₁ * L₂ : ℕ) : ℝ) : ℂ)
  have heig := kineticHam_localizedState_at_muFCrit (L₁ := L₁) (L₂ := L₂)
    (t_p := t_p) (t_f := t_f) (t_fp := t_fp) (μ_p := μ_p) ht_f (0, 0) .up
  rw [← singleParticleHam_def, ← bandEfp_def] at heig
  have hinner := congrArg (fockInner (blochCreate q α₀ .up vacuumState)) heig
  have hloc : localizedState t_f t_fp (0, 0) .up = c • ∑ q' : ZMod L₁ × ZMod L₂, ∑ β : Fin 5,
      blochFlatVec t_f t_fp q' β • blochCreate q' β .up vacuumState := by
    rw [localizedState_def, localizedCreate_eq_sum_blochCreate]
    simp only [c, torusChar_zero, star_one, one_mul, LinearMap.smul_apply, LinearMap.sum_apply]
  have hfock (q' : ZMod L₁ × ZMod L₂) (β : Fin 5) : fockInner (blochCreate q α₀ .up vacuumState)
      (blochCreate q' β .up vacuumState) = if q = q' ∧ α₀ = β then 1 else 0 := by
    rw [fockInner_blochCreate_left, blochAnnihilate_blochCreate_vacuum]
    split_ifs <;> simp_all [fockInner_vacuumState, fockInner_zero_right]
  rw [hloc] at hinner
  simp only [map_smul, map_sum, singleParticleHam_blochCreate_vac, fockInner_smul_right,
    fockInner_sum_right, hfock] at hinner
  rw [Finset.sum_eq_single q (fun _ _ hne ↦ by simp [hne.symm])
      (fun h ↦ absurd (Finset.mem_univ q) h),
    Finset.sum_eq_single q (fun _ _ hne ↦ by simp [hne.symm])
      (fun h ↦ absurd (Finset.mem_univ q) h)] at hinner
  simp only [true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true] at hinner
  simpa [Matrix.mulVec, dotProduct, mul_comm] using mul_left_cancel₀ (by
    dsimp [c]; exact_mod_cast one_div_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr
      (Nat.mul_pos (NeZero.pos L₁) (NeZero.pos L₂)))).ne') (hinner.trans (by ring))

private lemma star_eigenvectorUnitary_mulVec_blochFlatVec_eq_zero {t_p t_f t_fp μ_p : ℝ}
    (ht_f : t_f ≠ 0) (q : ZMod L₁ × ZMod L₂) (γ : Fin 5)
    (hne : (blochHam_isHermitian t_p t_f t_fp μ_p
      (torusMomentum L₁ L₂ q)).eigenvalues γ ≠ bandEfp t_p t_f t_fp μ_p) :
    ((star (blochHam_isHermitian t_p t_f t_fp μ_p
      (torusMomentum L₁ L₂ q)).eigenvectorUnitary : Matrix (Fin 5) (Fin 5) ℂ) *ᵥ
        blochFlatVec t_f t_fp q) γ = 0 := by
  let hA := blochHam_isHermitian t_p t_f t_fp μ_p (torusMomentum L₁ L₂ q)
  let U : Matrix (Fin 5) (Fin 5) ℂ := hA.eigenvectorUnitary
  let H := blochHam t_p t_f t_fp μ_p (torusMomentum L₁ L₂ q); let v := blochFlatVec t_f t_fp q
  have hmulU := congrArg (· * star U) hA.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star] at hmulU
  have hconj : star U * H = Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U := by
    dsimp [U, H]; rwa [star_star, Matrix.mul_assoc, ← Unitary.coe_star,
      Unitary.coe_mul_star_self, Matrix.mul_one] at hmulU
  have heq := congrFun (show (star U * H) *ᵥ v = (bandEfp t_p t_f t_fp μ_p : ℂ) • (star U *ᵥ v)
    from by rw [← Matrix.mulVec_mulVec, blochHam_mulVec_blochFlatVec ht_f q,
      Matrix.mulVec_smul]) γ
  rw [hconj, ← Matrix.mulVec_mulVec] at heq
  simp only [Matrix.mulVec_diagonal, Function.comp_apply, Pi.smul_apply, smul_eq_mul] at heq
  exact (mul_eq_zero.mp (show ((hA.eigenvalues γ : ℂ) - (bandEfp t_p t_f t_fp μ_p : ℂ)) *
      (star U *ᵥ v) γ = 0 from by linear_combination heq)).resolve_left
    (sub_ne_zero.mpr (Complex.ofReal_injective.ne hne))

private lemma eigenvectorUnitary_col_eq_blochFlatVec {t_p t_f t_fp : ℝ}
    (ht_p : 0 < t_p) (ht_f : 0 < t_f) (ht_fp : 0 < t_fp) (htop : 3 * t_p * t_f < t_fp ^ 2)
    (μ_p : ℝ) (q : ZMod L₁ × ZMod L₂) : ∃ (γ₀ : Fin 5) (c : ℂ), c ≠ 0 ∧
      (blochHam_isHermitian t_p t_f t_fp μ_p
        (torusMomentum L₁ L₂ q)).eigenvalues γ₀ = bandEfp t_p t_f t_fp μ_p ∧
      (∀ γ : Fin 5, γ ≠ γ₀ → (blochHam_isHermitian t_p t_f t_fp μ_p
        (torusMomentum L₁ L₂ q)).eigenvalues γ ≠ bandEfp t_p t_f t_fp μ_p) ∧
      ∀ β : Fin 5, blochU t_p t_f t_fp μ_p (torusMomentum L₁ L₂ q) β γ₀ =
        c⁻¹ * blochFlatVec t_f t_fp q β := by
  let hA := blochHam_isHermitian t_p t_f t_fp μ_p (torusMomentum L₁ L₂ q)
  obtain ⟨γ₀, hγ₀, huniq⟩ := existsUnique_blochHam_eigenvalue_eq_bandEfp
    ht_p ht_f ht_fp htop μ_p (torusMomentum L₁ L₂ q)
  have hother : ∀ γ : Fin 5, γ ≠ γ₀ → hA.eigenvalues γ ≠ bandEfp t_p t_f t_fp μ_p :=
    fun γ hne heq ↦ hne (huniq γ heq)
  set w : Fin 5 → ℂ := star (hA.eigenvectorUnitary : Matrix (Fin 5) (Fin 5) ℂ) *ᵥ
    blochFlatVec t_f t_fp q
  have hv (β : Fin 5) : blochFlatVec t_f t_fp q β =
      blochU t_p t_f t_fp μ_p (torusMomentum L₁ L₂ q) β γ₀ * w γ₀ := by
    have hid : ((hA.eigenvectorUnitary : Matrix (Fin 5) (Fin 5) ℂ) *ᵥ w) β =
        blochFlatVec t_f t_fp q β := by
      dsimp only [w]; rw [Matrix.mulVec_mulVec, ← Unitary.coe_star, Unitary.coe_mul_star_self,
        Matrix.one_mulVec]
    rw [← hid, Matrix.mulVec, dotProduct, Finset.sum_eq_single γ₀ (fun γ _ hne ↦ by
      have hz := star_eigenvectorUnitary_mulVec_blochFlatVec_eq_zero ht_f.ne' q γ (hother γ hne)
      change (hA.eigenvectorUnitary : Matrix (Fin 5) (Fin 5) ℂ) β γ * w γ = 0
      dsimp only [w]; rw [hz, mul_zero]) (fun h ↦ absurd (Finset.mem_univ γ₀) h)]; rfl
  have hw0 : w γ₀ ≠ 0 := fun h0 ↦ by
    have h4 := hv 4; rw [h0, mul_zero, blochFlatVec_four] at h4
    exact (by exact_mod_cast div_ne_zero ht_fp.ne' (normFactor_ne_zero (Or.inr ht_fp.ne')) :
      ((t_fp / normFactor t_f t_fp : ℝ) : ℂ) ≠ 0) h4
  refine ⟨γ₀, w γ₀, hw0, hγ₀, hother, fun β ↦ ?_⟩
  rw [hv β, mul_comm _ (w γ₀), ← mul_assoc, inv_mul_cancel₀ hw0, one_mul]

private lemma sum_orthProjKernel_mul_localizedWavefn {t_f t_fp : ℝ} (ht_fp : t_fp ≠ 0)
    (m : OrbitalSite L₁ L₂) (R : FCell L₁ L₂) :
    (∑ m' : OrbitalSite L₁ L₂, orthProjKernel t_f t_fp m m' * localizedWavefn t_f t_fp R m') =
      0 := by
  simp only [orthProjKernel_eq, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [Finset.sum_eq_single m (fun _ _ hne ↦ by simp [hne.symm]) (fun hm ↦ absurd (Finset.mem_univ
    m) hm), ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul, Finset.sum_comm,
    Finset.sum_eq_single R (fun R' _ hne ↦ by
      simp_rw [mul_assoc, ← Finset.mul_sum, sum_dualWavefn_mul_localizedWavefn ht_fp R' R]
      simp [hne]) (fun hR ↦ absurd (Finset.mem_univ R) hR)]
  simp_rw [mul_assoc, ← Finset.mul_sum, sum_dualWavefn_mul_localizedWavefn ht_fp R R]; simp

private lemma orthAnnihilate_apply_eq_zero_of_eigenAnnihilate_eq_zero {t_p t_f t_fp : ℝ}
    (ht_p : 0 < t_p) (ht_f : 0 < t_f) (ht_fp : 0 < t_fp) (htop : 3 * t_p * t_f < t_fp ^ 2)
    (μ_p : ℝ) (ψ : FockSpace (OrbitalSite L₁ L₂))
    (heig : ∀ q (γ : Fin 5) σ, (blochHam_isHermitian t_p t_f t_fp μ_p
      (torusMomentum L₁ L₂ q)).eigenvalues γ ≠ bandEfp t_p t_f t_fp μ_p →
      eigenAnnihilate t_p t_f t_fp μ_p q γ σ ψ = 0) (m : OrbitalSite L₁ L₂) (σ : Spin) :
    orthAnnihilate t_f t_fp m σ ψ = 0 := by
  rw [orthAnnihilate_eq, sum_orbitalSite_eq_sum_cellOrbital]
  simp_rw [annihilateOp_cellOrbital_eq_sum_blochAnnihilate,
    blochAnnihilate_eq_sum_eigenAnnihilate t_p t_f t_fp μ_p]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]; conv_lhs => arg 2; intro α; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun q _ ↦ ?_
  obtain ⟨γ₀, c, _, _, hother, hcol⟩ :=
    eigenvectorUnitary_col_eq_blochFlatVec ht_p ht_f ht_fp htop μ_p q
  let s : ℂ := ((1 / Real.sqrt (L₁ * L₂ : ℕ) : ℝ) : ℂ); let K := orthProjKernel t_f t_fp m
  rw [Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun R _ ↦ show (∑ γ : Fin 5,
      ((K (cellOrbital R α) : ℂ) * (s * (torusChar q R * ((blochHam_isHermitian t_p t_f t_fp μ_p
        (torusMomentum L₁ L₂ q)).eigenvectorUnitary : Matrix (Fin 5) (Fin 5) ℂ) α γ))) •
      eigenAnnihilate t_p t_f t_fp μ_p q γ σ ψ) = ((K (cellOrbital R α) : ℂ) * (s *
      (torusChar q R * (c⁻¹ * blochFlatVec t_f t_fp q α)))) •
      eigenAnnihilate t_p t_f t_fp μ_p q γ₀ σ ψ from by
    rw [Finset.sum_eq_single γ₀ (fun γ _ hne ↦ by rw [heig q γ σ (hother γ hne), smul_zero])
      (fun h ↦ absurd (Finset.mem_univ γ₀) h)]
    change (_ * (_ * (_ * blochU t_p t_f t_fp μ_p (torusMomentum L₁ L₂ q) α γ₀))) • _ = _
    rw [hcol α]]
  simp_rw [← Finset.sum_smul, show (∑ α : Fin 5, ∑ R : FCell L₁ L₂, (K (cellOrbital R α) : ℂ) *
      (s * (torusChar q R * (c⁻¹ * blochFlatVec t_f t_fp q α)))) = 0 from by
    simp_rw [show ∀ α R, (K (cellOrbital R α) : ℂ) * (s * (torusChar q R * (c⁻¹ *
        blochFlatVec t_f t_fp q α))) = (s * c⁻¹) * ((K (cellOrbital R α) : ℂ) *
        (torusChar q R * blochFlatVec t_f t_fp q α)) from fun _ _ ↦ by ring, ← Finset.mul_sum]
    refine mul_eq_zero_of_right _ ?_
    simp_rw [torusChar_mul_blochFlatVec, Finset.mul_sum]
    conv_lhs => arg 2; intro α; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun R'' _ ↦ ?_
    simp_rw [mul_left_comm _ (torusChar q R''), ← Finset.mul_sum]
    refine mul_eq_zero_of_right _ ?_
    norm_cast; rw [Finset.sum_comm, ← sum_orbitalSite_eq_sum_cellOrbital
      (fun m' ↦ K m' * localizedWavefn t_f t_fp R'' m')]
    exact sum_orthProjKernel_mul_localizedWavefn ht_fp.ne' m R'', zero_smul]

/-- If the excitation energy of `ψ` relative to `n * phFlatBandEnergy` has zero real part and
`totalNumOp ψ = n • ψ`, then `ψ` lies in `flatBandFockSpan t_f t_fp n`. -/
theorem mem_flatBandFockSpan_of_phSingleParticleHam_re_eq_zero {t_p t_f t_fp : ℝ}
    (ht_p : 0 < t_p) (ht_f : 0 < t_f) (ht_fp : 0 < t_fp) (htop : 3 * t_p * t_f < t_fp ^ 2)
    (μ_p U_p U_f J : ℝ) (n : ℕ) (ψ : FockSpace (OrbitalSite L₁ L₂))
    (hnum : totalNumOp (OrbitalSite L₁ L₂) ψ = (n : ℂ) • ψ)
    (hzero : (fockInner ψ
      (phSingleParticleHam t_p t_f t_fp μ_p (muFCritPh t_p t_f t_fp μ_p U_p U_f J) U_p U_f J ψ -
        ((phFlatBandEnergy t_p t_f t_fp μ_p U_p J : ℝ) : ℂ) • ((n : ℂ) • ψ))).re = 0) :
    ψ ∈ flatBandFockSpan t_f t_fp n := by
  let μ_p' := μ_p - U_p / 2 - J / 2
  rw [← hnum, phSingleParticleHam_sub_flatBand_re_eq_sum] at hzero
  have hterm_nn (q : ZMod L₁ × ZMod L₂) (γ : Fin 5) (σ : Spin) :
      0 ≤ (bandEfp t_p t_f t_fp μ_p' - (blochHam_isHermitian t_p t_f t_fp μ_p'
        (torusMomentum L₁ L₂ q)).eigenvalues γ) *
        (fockInner (eigenAnnihilate t_p t_f t_fp μ_p' q γ σ ψ)
          (eigenAnnihilate t_p t_f t_fp μ_p' q γ σ ψ)).re :=
    mul_nonneg (sub_nonneg.mpr (blochHam_eigenvalue_le_bandEfp ht_p ht_f ht_fp htop _ _ γ))
      (fockInner_self_re_nonneg _)
  refine mem_flatBandFockSpan_of_orthAnnihilate_eq_zero t_f t_fp n ψ hnum
    (orthAnnihilate_apply_eq_zero_of_eigenAnnihilate_eq_zero ht_p ht_f ht_fp htop μ_p' ψ
      fun q γ σ hne ↦ ?_)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ Finset.sum_nonneg fun γ _ ↦
    Finset.sum_nonneg fun σ _ ↦ hterm_nn q γ σ).mp hzero q (Finset.mem_univ q)
  have hq := (Finset.sum_eq_zero_iff_of_nonneg fun γ' _ ↦
    Finset.sum_nonneg fun σ' _ ↦ hterm_nn q γ' σ').mp hall γ (Finset.mem_univ γ)
  have hγ := (Finset.sum_eq_zero_iff_of_nonneg fun σ' _ ↦
    hterm_nn q γ σ').mp hq σ (Finset.mem_univ σ)
  exact (fockInner_self_re_eq_zero_iff _).mp
    ((mul_eq_zero.mp hγ).resolve_left (sub_ne_zero.mpr hne.symm))

/-- If `ψ` has `n` particles and is an eigenstate of `phSingleParticleHam` with flat-band energy
`n * phFlatBandEnergy`, then `ψ ∈ flatBandFockSpan t_f t_fp n`. -/
theorem mem_flatBandFockSpan_of_phSingleParticleHam_eq {t_p t_f t_fp : ℝ}
    (ht_p : 0 < t_p) (ht_f : 0 < t_f) (ht_fp : 0 < t_fp) (htop : 3 * t_p * t_f < t_fp ^ 2)
    (μ_p U_p U_f J : ℝ) (n : ℕ) (ψ : FockSpace (OrbitalSite L₁ L₂))
    (hnum : totalNumOp (OrbitalSite L₁ L₂) ψ = (n : ℂ) • ψ)
    (heq : phSingleParticleHam t_p t_f t_fp μ_p (muFCritPh t_p t_f t_fp μ_p U_p U_f J)
        U_p U_f J ψ =
      (((n : ℝ) * phFlatBandEnergy t_p t_f t_fp μ_p U_p J : ℝ) : ℂ) • ψ) :
    ψ ∈ flatBandFockSpan t_f t_fp n := by
  refine mem_flatBandFockSpan_of_phSingleParticleHam_re_eq_zero ht_p ht_f ht_fp htop
    μ_p U_p U_f J n ψ hnum ?_
  rw [heq, smul_smul, show ((phFlatBandEnergy t_p t_f t_fp μ_p U_p J : ℝ) : ℂ) * (n : ℂ) =
    (((n : ℝ) * phFlatBandEnergy t_p t_f t_fp μ_p U_p J : ℝ) : ℂ) from by push_cast; ring,
    sub_self, fockInner_zero_right, Complex.zero_re]

private lemma singleParticleHam_comm_blochCreate {t_p t_f t_fp μ_p : ℝ}
    (q : ZMod L₁ × ZMod L₂) (α : Fin 5) (σ : Spin) :
    singleParticleHam t_p t_f t_fp μ_p (muFCrit t_p t_f t_fp μ_p) * blochCreate q α σ -
        blochCreate q α σ * singleParticleHam t_p t_f t_fp μ_p (muFCrit t_p t_f t_fp μ_p) =
      ∑ α' : Fin 5, blochHam t_p t_f t_fp μ_p (torusMomentum L₁ L₂ q) α' α •
        blochCreate q α' σ := by
  rw [singleParticleHam_eq_sum_blochHam]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [show ∀ (q' : ZMod L₁ × ZMod L₂) (α' β' : Fin 5) (σ' : Spin),
      (blochHam t_p t_f t_fp μ_p (torusMomentum L₁ L₂ q') α' β' •
        (blochCreate q' α' σ' * blochAnnihilate q' β' σ')) * blochCreate q α σ -
      blochCreate q α σ * (blochHam t_p t_f t_fp μ_p (torusMomentum L₁ L₂ q') α' β' •
        (blochCreate q' α' σ' * blochAnnihilate q' β' σ')) = if q' = q ∧ β' = α ∧ σ' = σ then
        blochHam t_p t_f t_fp μ_p (torusMomentum L₁ L₂ q) α' α • blochCreate q α' σ else 0
    from fun q' α' β' σ' ↦ by
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, show
        (blochCreate q' α' σ' * blochAnnihilate q' β' σ') * blochCreate q α σ -
          blochCreate q α σ * (blochCreate q' α' σ' * blochAnnihilate q' β' σ') =
          blochCreate q' α' σ' * (blochAnnihilate q' β' σ' * blochCreate q α σ +
            blochCreate q α σ * blochAnnihilate q' β' σ') - (blochCreate q' α' σ' *
            blochCreate q α σ + blochCreate q α σ * blochCreate q' α' σ') *
            blochAnnihilate q' β' σ' from by noncomm_ring,
        blochCreate_mul_blochCreate_add_swap, zero_mul, sub_zero,
        blochAnnihilate_mul_blochCreate_add_swap]
      split_ifs with h; · rcases h with ⟨rfl, rfl, rfl⟩; simp
      · simp]
  rw [Finset.sum_eq_single q (fun _ _ hne ↦ by simp [hne])
    (fun h ↦ absurd (Finset.mem_univ q) h)]
  refine Finset.sum_congr rfl fun α' _ ↦ ?_
  rw [Finset.sum_eq_single α (fun _ _ hne ↦ by simp [hne])
    (fun h ↦ absurd (Finset.mem_univ α) h), Finset.sum_eq_single σ
    (fun _ _ hne ↦ by simp [hne]) (fun h ↦ absurd (Finset.mem_univ σ) h)]; simp

/-- Exact commutator `[phSingleParticleHam, localizedCreate] = phFlatBandEnergy • localizedCreate`
at `μ_f = muFCritPh`. -/
theorem phSingleParticleHam_localizedCreate_comm {t_p t_f t_fp : ℝ} (ht_f : t_f ≠ 0)
    (μ_p U_p U_f J : ℝ) (R₀ : FCell L₁ L₂) (σ : Spin) :
    phSingleParticleHam t_p t_f t_fp μ_p (muFCritPh t_p t_f t_fp μ_p U_p U_f J) U_p U_f J *
        localizedCreate t_f t_fp R₀ σ = localizedCreate t_f t_fp R₀ σ *
      phSingleParticleHam t_p t_f t_fp μ_p (muFCritPh t_p t_f t_fp μ_p U_p U_f J) U_p U_f J +
      (phFlatBandEnergy t_p t_f t_fp μ_p U_p J : ℂ) • localizedCreate t_f t_fp R₀ σ := by
  let μ_p' := μ_p - U_p / 2 - J / 2; let c : ℂ := ((1 / Real.sqrt (L₁ * L₂ : ℕ) : ℝ) : ℂ)
  let H := singleParticleHam (L₁ := L₁) (L₂ := L₂) t_p t_f t_fp μ_p' (muFCrit t_p t_f t_fp μ_p')
  have hL : localizedCreate t_f t_fp R₀ σ = c • ∑ q : ZMod L₁ × ZMod L₂, ∑ α : Fin 5,
      (star (torusChar q R₀) * blochFlatVec t_f t_fp q α) • blochCreate q α σ :=
    localizedCreate_eq_sum_blochCreate t_f t_fp R₀ σ
  have hcomm_sp : H * localizedCreate t_f t_fp R₀ σ - localizedCreate t_f t_fp R₀ σ * H =
      (bandEfp t_p t_f t_fp μ_p' : ℂ) • localizedCreate t_f t_fp R₀ σ := by
    calc H * localizedCreate t_f t_fp R₀ σ - localizedCreate t_f t_fp R₀ σ * H
        = c • ∑ q : ZMod L₁ × ZMod L₂, ∑ α : Fin 5, (star (torusChar q R₀) *
            blochFlatVec t_f t_fp q α) • (H * blochCreate q α σ - blochCreate q α σ * H) := by
          conv_lhs => rw [hL]
          simp only [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul, ← smul_sub,
            ← Finset.sum_sub_distrib]
      _ = c • ∑ q : ZMod L₁ × ZMod L₂, ∑ α' : Fin 5, (∑ α : Fin 5, star (torusChar q R₀) *
            blochFlatVec t_f t_fp q α * blochHam t_p t_f t_fp μ_p'
              (torusMomentum L₁ L₂ q) α' α) • blochCreate q α' σ := by
          congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
          simp_rw [H, singleParticleHam_comm_blochCreate, Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun α' _ ↦ (Finset.sum_smul ..).symm
      _ = (bandEfp t_p t_f t_fp μ_p' : ℂ) • localizedCreate t_f t_fp R₀ σ := by
          rw [hL, smul_comm]; congr 1; rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun α' _ ↦ ?_; rw [smul_smul]; congr 1
          have heig := congrFun (blochHam_mulVec_blochFlatVec (t_p := t_p) (t_f := t_f)
            (t_fp := t_fp) (μ_p := μ_p') ht_f q) α'
          simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at heig
          calc _ = star (torusChar q R₀) * ∑ α : Fin 5, blochHam t_p t_f t_fp μ_p'
                (torusMomentum L₁ L₂ q) α' α * blochFlatVec t_f t_fp q α := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
            _ = _ := by rw [heig]; ring
  rw [phSingleParticleHam_eq_neg_singleParticleHam, muFCritPh_sub_half_eq_muFCrit,
    phFlatBandEnergy_def, ← bandEfp_def, ofReal_neg,
    show (-H) * localizedCreate t_f t_fp R₀ σ = localizedCreate t_f t_fp R₀ σ * (-H) -
      (H * localizedCreate t_f t_fp R₀ σ - localizedCreate t_f t_fp R₀ σ * H) from by
      noncomm_ring, hcomm_sp, sub_eq_add_neg, neg_smul]

/-- Vacuum state is annihilated by `phSingleParticleHam`. -/
@[simp] lemma phSingleParticleHam_vacuumState (t_p t_f t_fp μ_p U_p U_f J : ℝ) :
    phSingleParticleHam t_p t_f t_fp μ_p (muFCritPh t_p t_f t_fp μ_p U_p U_f J)
        U_p U_f J (vacuumState : FockSpace (OrbitalSite L₁ L₂)) = 0 := by
  rw [phSingleParticleHam_eq_neg_singleParticleHam, muFCritPh_sub_half_eq_muFCrit,
    LinearMap.neg_apply, singleParticleHam_eq_sum_blochHam]
  simp [LinearMap.sum_apply, LinearMap.smul_apply, blochAnnihilate_vacuumState]

/-- Every state in `flatBandFockSpan t_f t_fp n` is an exact eigenstate of `phSingleParticleHam`
with energy `n * phFlatBandEnergy`. -/
theorem phSingleParticleHam_eq_of_mem_flatBandFockSpan {t_p t_f t_fp : ℝ} (ht_f : t_f ≠ 0)
    (μ_p U_p U_f J : ℝ) : ∀ (n : ℕ) (ψ : FockSpace (OrbitalSite L₁ L₂)),
      ψ ∈ flatBandFockSpan t_f t_fp n →
      phSingleParticleHam t_p t_f t_fp μ_p (muFCritPh t_p t_f t_fp μ_p U_p U_f J) U_p U_f J ψ =
        (((n : ℝ) * phFlatBandEnergy t_p t_f t_fp μ_p U_p J : ℝ) : ℂ) • ψ := by
  intro n
  let H : FockOp (OrbitalSite L₁ L₂) :=
    phSingleParticleHam t_p t_f t_fp μ_p (muFCritPh t_p t_f t_fp μ_p U_p U_f J) U_p U_f J
  let E := phFlatBandEnergy t_p t_f t_fp μ_p U_p J
  let eigSub (k : ℕ) : Submodule ℂ (FockSpace (OrbitalSite L₁ L₂)) :=
    { carrier := {φ | H φ = (((k : ℝ) * E : ℝ) : ℂ) • φ}
      add_mem' := fun {φ₁ φ₂} h₁ h₂ ↦ by
        simp only [Set.mem_ofPred_eq] at h₁ h₂ ⊢; rw [map_add, h₁, h₂, smul_add]
      zero_mem' := by simp
      smul_mem' := fun c {φ} hφ ↦ by
        simp only [Set.mem_ofPred_eq] at hφ ⊢; rw [map_smul, hφ, smul_comm] }
  suffices hle : ∀ k : ℕ, flatBandFockSpan t_f t_fp k ≤ eigSub k from fun _ hψ ↦ hle n hψ
  intro k; induction k with
  | zero =>
    rw [flatBandFockSpan_zero, Submodule.span_le]; intro φ hφ
    rw [Set.mem_singleton_iff] at hφ; subst hφ; simp [eigSub, H, phSingleParticleHam_vacuumState]
  | succ k ih =>
    rw [flatBandFockSpan_succ]
    refine iSup₂_le fun R σ ↦ Submodule.map_le_iff_le_comap.mpr fun φ hφ ↦ ?_
    have hcomm := LinearMap.congr_fun (phSingleParticleHam_localizedCreate_comm
      (L₁ := L₁) (L₂ := L₂) (t_p := t_p) (t_fp := t_fp) ht_f μ_p U_p U_f J R σ) φ
    simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply] at hcomm
    change H (localizedCreate t_f t_fp R σ φ) =
      ((((k + 1 : ℕ) : ℝ) * E : ℝ) : ℂ) • localizedCreate t_f t_fp R σ φ
    rw [hcomm, (ih hφ : H φ = (((k : ℝ) * E : ℝ) : ℂ) • φ), map_smul, ← add_smul]
    congr 1; push_cast; ring

/-- Exact equivalence between vanishing flat-band excitation real expectation and membership in
`flatBandFockSpan t_f t_fp n` for `n`-particle states (`t_{fp}² > 3 t_p t_f`). -/
theorem phSingleParticleHam_sub_re_eq_zero_iff_mem_flatBandFockSpan {t_p t_f t_fp : ℝ}
    (ht_p : 0 < t_p) (ht_f : 0 < t_f) (ht_fp : 0 < t_fp) (htop : 3 * t_p * t_f < t_fp ^ 2)
    (μ_p U_p U_f J : ℝ) (n : ℕ) (ψ : FockSpace (OrbitalSite L₁ L₂))
    (hnum : totalNumOp (OrbitalSite L₁ L₂) ψ = (n : ℂ) • ψ) :
    (fockInner ψ
      (phSingleParticleHam t_p t_f t_fp μ_p (muFCritPh t_p t_f t_fp μ_p U_p U_f J) U_p U_f J ψ -
        ((phFlatBandEnergy t_p t_f t_fp μ_p U_p J : ℝ) : ℂ) • ((n : ℂ) • ψ))).re = 0 ↔
      ψ ∈ flatBandFockSpan t_f t_fp n := by
  refine ⟨mem_flatBandFockSpan_of_phSingleParticleHam_re_eq_zero ht_p ht_f ht_fp htop
    μ_p U_p U_f J n ψ hnum, fun hmem ↦ ?_⟩
  rw [phSingleParticleHam_eq_of_mem_flatBandFockSpan (t_p := t_p) ht_f.ne' μ_p U_p U_f J n ψ hmem,
    smul_smul, show ((phFlatBandEnergy t_p t_f t_fp μ_p U_p J : ℝ) : ℂ) * (n : ℂ) =
    (((n : ℝ) * phFlatBandEnergy t_p t_f t_fp μ_p U_p J : ℝ) : ℂ) from by push_cast; ring,
    sub_self, fockInner_zero_right, Complex.zero_re]

/-- Exact equivalence between being an `n`-particle flat-band eigenstate of `phSingleParticleHam`
and membership in `flatBandFockSpan t_f t_fp n` (`t_{fp}² > 3 t_p t_f`). -/
theorem phSingleParticleHam_eq_flatBand_iff_mem_flatBandFockSpan {t_p t_f t_fp : ℝ}
    (ht_p : 0 < t_p) (ht_f : 0 < t_f) (ht_fp : 0 < t_fp) (htop : 3 * t_p * t_f < t_fp ^ 2)
    (μ_p U_p U_f J : ℝ) (n : ℕ) (ψ : FockSpace (OrbitalSite L₁ L₂))
    (hnum : totalNumOp (OrbitalSite L₁ L₂) ψ = (n : ℂ) • ψ) :
    phSingleParticleHam t_p t_f t_fp μ_p (muFCritPh t_p t_f t_fp μ_p U_p U_f J) U_p U_f J ψ =
        (((n : ℝ) * phFlatBandEnergy t_p t_f t_fp μ_p U_p J : ℝ) : ℂ) • ψ ↔
      ψ ∈ flatBandFockSpan t_f t_fp n :=
  ⟨mem_flatBandFockSpan_of_phSingleParticleHam_eq ht_p ht_f ht_fp htop μ_p U_p U_f J n ψ hnum,
    phSingleParticleHam_eq_of_mem_flatBandFockSpan (t_p := t_p) ht_f.ne' μ_p U_p U_f J n ψ⟩

end FlatBandGap

end

end Papers.arxiv_2011_10554
