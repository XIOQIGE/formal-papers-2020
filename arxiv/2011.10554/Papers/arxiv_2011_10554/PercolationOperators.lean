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

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2011_10554.FlatBandSpectrum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quasilocality, Overlap Graph, Gram Matrix, and Dual Operators

This module formalizes the single-particle and canonical-operator foundations of Section III.B
(`Eqs. (13)–(15)`) of `arXiv:2011.10554v4`:

* Triangular-lattice nearest-neighbor overlap graph `overlapGraph` on `FCell L₁ L₂`, quasilocality
  of `localizedWavefn` at each `f`-orbital site (`localizedWavefn_fSite`), and vertex-sharing
  incidence `exists_hexVertex_eq_iff_overlapGraph_adj`.
* Gram matrix `gramMatrix t_f t_fp`, strict positive definiteness `gramMatrix_quad_ge` for
  `t_fp ≠ 0`, invertibility `gramMatrix_isUnit`, dual wavefunctions `dualWavefn` (`κ_R(m)`),
  bi-orthogonality `sum_dualWavefn_mul_localizedWavefn`, dual annihilation operators
  `dualAnnihilate` (`b_{R,σ}`), canonical anticommutation
  `{b_{R',σ'}, a†_{R,σ}} = δ_{R,R'} δ_{σ,σ'}`, and orthogonal-complement annihilation operators
  `orthAnnihilate` (`d_σ(m)`) (`Eqs. (13)–(14)`).
* Inductive `N_e`-particle flat-band span `flatBandFockSpan` and its characterization
  `mem_flatBandFockSpan_of_orthAnnihilate_eq_zero` (`Eq. (15)`), combined with the finite-torus
  Bloch spectral lower bound in `TorusSpectralBound.lean`.

## Main declarations

* `Papers.arxiv_2011_10554.overlapGraph`, `Papers.arxiv_2011_10554.gramMatrix`,
  `Papers.arxiv_2011_10554.gramMatrix_quad_ge`, `Papers.arxiv_2011_10554.gramMatrix_isUnit`:
  overlap graph, Gram matrix, and strict positive definiteness.
* `Papers.arxiv_2011_10554.dualWavefn`, `Papers.arxiv_2011_10554.dualAnnihilate`,
  `Papers.arxiv_2011_10554.orthAnnihilate`,
  `Papers.arxiv_2011_10554.dualAnnihilate_mul_localizedCreate_add_swap`,
  `Papers.arxiv_2011_10554.orthAnnihilate_mul_localizedCreate_add_swap`:
  dual basis and orthogonal-complement annihilation operators (`Eqs. (13)–(14)`).
* `Papers.arxiv_2011_10554.flatBandFockSpan`,
  `Papers.arxiv_2011_10554.mem_flatBandFockSpan_of_orthAnnihilate_eq_zero`:
  inductive flat-band `N_e`-particle subspace and orthogonal-annihilation characterization.

## Source correspondence

* `main.tex` (`arXiv:2011.10554v4`): Section III.B (`Eqs. (13)–(15)`, lines 359–386),
  formalized under standard Lean axioms.
-/

namespace Papers.arxiv_2011_10554

open Complex
open scoped ComplexConjugate Matrix

public section

/-! ### Triangular-Lattice Overlap Graph and Quasilocality -/

/-- Nearest-neighbor overlap graph on the triangular `f`-orbital lattice `FCell L₁ L₂`:
two cells `R, R'` are adjacent iff `R' = fNeighbor R i` for some `i : Fin 6`. -/
def overlapGraph (L₁ L₂ : ℕ) : SimpleGraph (FCell L₁ L₂) where
  Adj R R' := R ≠ R' ∧ ∃ i : Fin 6, R' = fNeighbor R i
  symm := ⟨fun R R' ⟨hne, i, hR'⟩ ↦ by
    subst hR'
    refine ⟨hne.symm, Equiv.addRight (3 : Fin 6) i, ?_⟩
    fin_cases i <;> simp⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma overlapGraph_adj_fNeighbor {L₁ L₂ : ℕ} (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    (R : FCell L₁ L₂) (i : Fin 6) :
    (overlapGraph L₁ L₂).Adj R (fNeighbor R i) := by
  have hone₁ : (1 : ZMod L₁) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_one_eq_one_mod, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have hone₂ : (1 : ZMod L₂) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_one_eq_one_mod, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
    omega
  refine ⟨?_, i, rfl⟩
  intro heq
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      fNeighbor_zero, fNeighbor_one, fNeighbor_two, fNeighbor_three,
      fNeighbor_four, fNeighbor_five] at heq
  · exact hone₁ (by linear_combination -congrArg Prod.fst heq)
  · exact hone₂ (by linear_combination -congrArg Prod.snd heq)
  · exact hone₂ (by linear_combination -congrArg Prod.snd heq)
  · exact hone₁ (by linear_combination congrArg Prod.fst heq)
  · exact hone₂ (by linear_combination congrArg Prod.snd heq)
  · exact hone₂ (by linear_combination congrArg Prod.snd heq)

/-- Two distinct plaquettes `R ≠ R'` on an `L₁ × L₂` torus share a honeycomb vertex
`hexVertex R i = hexVertex R' j` iff `R'` is one of the six nearest neighbors of `R`. -/
theorem exists_hexVertex_eq_iff_overlapGraph_adj {L₁ L₂ : ℕ} {R R' : FCell L₁ L₂} (hne : R ≠ R') :
    (∃ i j : Fin 6, hexVertex R i = hexVertex R' j) ↔ (overlapGraph L₁ L₂).Adj R R' := by
  constructor
  · rintro ⟨i, j, hij⟩
    refine ⟨hne, ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        hexVertex_zero, hexVertex_one, hexVertex_two, hexVertex_three,
        hexVertex_four, hexVertex_five, Prod.mk.injEq, reduceCtorEq, false_and] at hij
    · exact absurd (Prod.ext hij.2.1 hij.2.2) hne
    · refine ⟨5, ?_⟩
      simp only [fNeighbor_five]
      exact Prod.ext (by linear_combination -hij.2.1) (by linear_combination -hij.2.2)
    · refine ⟨0, ?_⟩
      simp only [fNeighbor_zero]
      exact Prod.ext (by linear_combination -hij.2.1) hij.2.2.symm
    · exact absurd (Prod.ext hij.2.1 hij.2.2) hne
    · refine ⟨0, ?_⟩
      simp only [fNeighbor_zero]
      exact Prod.ext (by linear_combination -hij.2.1) hij.2.2.symm
    · refine ⟨1, ?_⟩
      simp only [fNeighbor_one]
      exact Prod.ext hij.2.1.symm (by linear_combination -hij.2.2)
    · refine ⟨2, ?_⟩
      simp only [fNeighbor_two]
      exact Prod.ext (by linear_combination -hij.2.1) (by linear_combination -hij.2.2)
    · exact absurd (Prod.ext (by linear_combination hij.2.1) (by linear_combination hij.2.2)) hne
    · refine ⟨1, ?_⟩
      simp only [fNeighbor_one]
      exact Prod.ext (by linear_combination hij.2.1.symm) hij.2.2.symm
    · refine ⟨3, ?_⟩
      simp only [fNeighbor_three]
      exact Prod.ext (by linear_combination -hij.2.1) hij.2.2.symm
    · exact absurd (Prod.ext (by linear_combination hij.2.1) hij.2.2) hne
    · refine ⟨2, ?_⟩
      simp only [fNeighbor_two]
      exact Prod.ext (by linear_combination -hij.2.1) (by linear_combination -hij.2.2)
    · refine ⟨3, ?_⟩
      simp only [fNeighbor_three]
      exact Prod.ext (by linear_combination -hij.2.1) hij.2.2.symm
    · refine ⟨4, ?_⟩
      simp only [fNeighbor_four]
      exact Prod.ext (by linear_combination -hij.2.1) (by linear_combination -hij.2.2)
    · exact absurd (Prod.ext (by linear_combination hij.2.1) hij.2.2) hne
    · refine ⟨4, ?_⟩
      simp only [fNeighbor_four]
      exact Prod.ext hij.2.1.symm (by linear_combination -hij.2.2)
    · refine ⟨5, ?_⟩
      simp only [fNeighbor_five]
      exact Prod.ext (by linear_combination -hij.2.1) (by linear_combination -hij.2.2)
    · exact absurd (Prod.ext hij.2.1 (by linear_combination hij.2.2)) hne
  · rintro ⟨_, k, rfl⟩
    fin_cases k
    · exact ⟨0, 4, by simp [fNeighbor_zero]⟩
    · exact ⟨1, 5, by simp [fNeighbor_one]⟩
    · exact ⟨2, 0, by simp [fNeighbor_two]⟩
    · exact ⟨3, 1, by simp [fNeighbor_three]⟩
    · exact ⟨4, 2, by simp [fNeighbor_four]⟩
    · exact ⟨5, 3, by simp [fNeighbor_five]⟩

/-! ### Gram Matrix, Dual Wavefunctions, and Dual Fermionic Operators (`Eqs. (13)–(14)`) -/

/-- Real Gram matrix `G_{R, R'} = ∑_m φ_R(m) φ_{R'}(m)` of the localized flat-band states. -/
noncomputable def gramMatrix (L₁ L₂ : ℕ) [NeZero L₁] [NeZero L₂] (t_f t_fp : ℝ) :
    Matrix (FCell L₁ L₂) (FCell L₁ L₂) ℝ :=
  fun R R' ↦ ∑ m : OrbitalSite L₁ L₂,
    localizedWavefn t_f t_fp R m * localizedWavefn t_f t_fp R' m

section DualOperators

variable {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]

lemma gramMatrix_apply (t_f t_fp : ℝ) (R R' : FCell L₁ L₂) :
    gramMatrix L₁ L₂ t_f t_fp R R' =
      ∑ m : OrbitalSite L₁ L₂, localizedWavefn t_f t_fp R m * localizedWavefn t_f t_fp R' m := by
  unfold gramMatrix; rfl

lemma gramMatrix_transpose (t_f t_fp : ℝ) :
    (gramMatrix L₁ L₂ t_f t_fp)ᵀ = gramMatrix L₁ L₂ t_f t_fp := by
  ext R R'
  simp [gramMatrix_apply, mul_comm]

/-- Quadratic form coercivity: `vᵀ G v ≥ (t_fp / normFactor t_f t_fp)² ∑_R v_R²`, proving strict
positive definiteness of `gramMatrix t_f t_fp` whenever `t_fp ≠ 0`. -/
theorem gramMatrix_quad_ge (t_f t_fp : ℝ) (v : FCell L₁ L₂ → ℝ) :
    (t_fp / normFactor t_f t_fp) ^ 2 * ∑ R : FCell L₁ L₂, v R ^ 2 ≤
      ∑ R : FCell L₁ L₂, ∑ R' : FCell L₁ L₂,
        v R * gramMatrix L₁ L₂ t_f t_fp R R' * v R' := by
  have hid : (∑ R : FCell L₁ L₂, ∑ R' : FCell L₁ L₂,
      v R * gramMatrix L₁ L₂ t_f t_fp R R' * v R') =
      ∑ m : OrbitalSite L₁ L₂, (∑ R : FCell L₁ L₂, v R * localizedWavefn t_f t_fp R m) ^ 2 := by
    simp only [gramMatrix_apply, Finset.mul_sum, Finset.sum_mul]
    calc
      (∑ R : FCell L₁ L₂, ∑ R' : FCell L₁ L₂, ∑ m : OrbitalSite L₁ L₂,
          v R * (localizedWavefn t_f t_fp R m * localizedWavefn t_f t_fp R' m) * v R')
          = ∑ R : FCell L₁ L₂, ∑ m : OrbitalSite L₁ L₂, ∑ R' : FCell L₁ L₂,
              v R * (localizedWavefn t_f t_fp R m * localizedWavefn t_f t_fp R' m) * v R' := by
            refine Finset.sum_congr rfl fun R _ ↦ ?_
            rw [Finset.sum_comm]
      _ = ∑ m : OrbitalSite L₁ L₂, ∑ R : FCell L₁ L₂, ∑ R' : FCell L₁ L₂,
            v R * (localizedWavefn t_f t_fp R m * localizedWavefn t_f t_fp R' m) * v R' := by
            rw [Finset.sum_comm]
      _ = ∑ m : OrbitalSite L₁ L₂,
            (∑ R : FCell L₁ L₂, v R * localizedWavefn t_f t_fp R m) ^ 2 := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            simp only [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun R _ ↦ Finset.sum_congr rfl fun R' _ ↦ ?_
            ring
  rw [hid]
  have hf_sum : (∑ R₀ : FCell L₁ L₂,
      (∑ R : FCell L₁ L₂, v R * localizedWavefn t_f t_fp R (.fSite R₀)) ^ 2) ≤
      ∑ m : OrbitalSite L₁ L₂, (∑ R : FCell L₁ L₂, v R * localizedWavefn t_f t_fp R m) ^ 2 := by
    rw [← Equiv.sum_comp (orbitalSiteEquiv L₁ L₂).symm]
    simp only [Fintype.sum_sum_type, orbitalSiteEquiv_symm_inl]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hdiag : (∑ R₀ : FCell L₁ L₂,
      (∑ R : FCell L₁ L₂, v R * localizedWavefn t_f t_fp R (.fSite R₀)) ^ 2) =
      (t_fp / normFactor t_f t_fp) ^ 2 * ∑ R₀ : FCell L₁ L₂, v R₀ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun R₀ _ ↦ ?_
    rw [Finset.sum_eq_single R₀]
    · simp only [localizedWavefn_fSite, ↓reduceIte]
      ring
    · intro R _ hne
      simp [localizedWavefn_fSite, hne.symm]
    · intro h
      exact absurd (Finset.mem_univ R₀) h
  linarith

/-- For `t_fp ≠ 0`, `gramMatrix t_f t_fp` is invertible (`IsUnit`). -/
theorem gramMatrix_isUnit {t_f t_fp : ℝ} (ht_fp : t_fp ≠ 0) :
    IsUnit (gramMatrix L₁ L₂ t_f t_fp) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hquad0 : (∑ R : FCell L₁ L₂, ∑ R' : FCell L₁ L₂,
      v R * gramMatrix L₁ L₂ t_f t_fp R R' * v R') = 0 := by
    have hrow : ∀ R : FCell L₁ L₂,
        (∑ R' : FCell L₁ L₂, gramMatrix L₁ L₂ t_f t_fp R R' * v R') = 0 :=
      fun R ↦ congrFun hv_ker R
    refine Finset.sum_eq_zero fun R _ ↦ ?_
    calc
      (∑ R' : FCell L₁ L₂, v R * gramMatrix L₁ L₂ t_f t_fp R R' * v R')
          = v R * ∑ R' : FCell L₁ L₂, gramMatrix L₁ L₂ t_f t_fp R R' * v R' := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun R' _ ↦ by ring
      _ = 0 := by rw [hrow R, mul_zero]
  have hle := gramMatrix_quad_ge t_f t_fp v
  rw [hquad0] at hle
  have hc_pos : 0 < (t_fp / normFactor t_f t_fp) ^ 2 :=
    sq_pos_of_ne_zero (div_ne_zero ht_fp (normFactor_ne_zero (Or.inr ht_fp)))
  have hv_sq_le : (∑ R : FCell L₁ L₂, v R ^ 2) ≤ 0 :=
    nonpos_of_mul_nonpos_right hle hc_pos
  have hv_sq_eq : (∑ R : FCell L₁ L₂, v R ^ 2) = 0 :=
    le_antisymm hv_sq_le (Finset.sum_nonneg fun R _ ↦ sq_nonneg (v R))
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun R _ ↦ sq_nonneg (v R)).mp hv_sq_eq
  exact hv_ne (funext fun R ↦ sq_eq_zero_iff.mp (hall R (Finset.mem_univ R)))

/-- Dual flat-band wavefunction `κ_R(m) = ∑_{R'} (G⁻¹)_{R, R'} φ_{R'}(m)` (`Eq. (13)`). -/
noncomputable def dualWavefn (t_f t_fp : ℝ) (R : FCell L₁ L₂) (m : OrbitalSite L₁ L₂) : ℝ :=
  ∑ R' : FCell L₁ L₂, (gramMatrix L₁ L₂ t_f t_fp)⁻¹ R R' * localizedWavefn t_f t_fp R' m

/-- Bi-orthogonality `∑_m κ_R(m) φ_{R'}(m) = δ_{R, R'}` (Section III.B, following `Eq. (13)`). -/
theorem sum_dualWavefn_mul_localizedWavefn {t_f t_fp : ℝ} (ht_fp : t_fp ≠ 0)
    (R R' : FCell L₁ L₂) :
    (∑ m : OrbitalSite L₁ L₂, dualWavefn t_f t_fp R m * localizedWavefn t_f t_fp R' m) =
      if R = R' then 1 else 0 := by
  calc
    (∑ m : OrbitalSite L₁ L₂, dualWavefn t_f t_fp R m * localizedWavefn t_f t_fp R' m)
        = ∑ m : OrbitalSite L₁ L₂, ∑ R'' : FCell L₁ L₂,
            (gramMatrix L₁ L₂ t_f t_fp)⁻¹ R R'' *
              (localizedWavefn t_f t_fp R'' m * localizedWavefn t_f t_fp R' m) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [dualWavefn, Finset.sum_mul]
          refine Finset.sum_congr rfl fun R'' _ ↦ by ring
    _ = ∑ R'' : FCell L₁ L₂,
          (gramMatrix L₁ L₂ t_f t_fp)⁻¹ R R'' * gramMatrix L₁ L₂ t_f t_fp R'' R' := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun R'' _ ↦ ?_
          rw [← Finset.mul_sum, gramMatrix_apply]
    _ = ((gramMatrix L₁ L₂ t_f t_fp)⁻¹ * gramMatrix L₁ L₂ t_f t_fp) R R' := by
          rw [Matrix.mul_apply]
    _ = if R = R' then 1 else 0 := by
          have hdet : IsUnit (gramMatrix L₁ L₂ t_f t_fp).det :=
            (Matrix.isUnit_iff_isUnit_det (gramMatrix L₁ L₂ t_f t_fp)).mp (gramMatrix_isUnit ht_fp)
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_apply]

/-- Dual flat-band annihilation operator `b_{R, σ} = ∑_m κ_R(m) c_{m, σ}` (`Eq. (13)`). -/
noncomputable def dualAnnihilate (t_f t_fp : ℝ) (R : FCell L₁ L₂) (σ : Spin) :
    FockOp (OrbitalSite L₁ L₂) :=
  ∑ m : OrbitalSite L₁ L₂, (dualWavefn t_f t_fp R m : ℂ) • annihilateOp m σ

/-- Canonical anticommutation `{b_{R', σ'}, a†_{R, σ}} = δ_{R, R'} δ_{σ, σ'}`
(Section III.B, following `Eq. (13)`). -/
theorem dualAnnihilate_mul_localizedCreate_add_swap {t_f t_fp : ℝ} (ht_fp : t_fp ≠ 0)
    (R R' : FCell L₁ L₂) (σ σ' : Spin) :
    dualAnnihilate t_f t_fp R' σ' * localizedCreate t_f t_fp R σ +
      localizedCreate t_f t_fp R σ * dualAnnihilate t_f t_fp R' σ' =
      if R = R' ∧ σ = σ' then 1 else 0 := by
  simp only [dualAnnihilate, localizedCreate_def, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, Finset.smul_sum]
  conv_lhs =>
    arg 2
    rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  have hsum : (∑ m : OrbitalSite L₁ L₂,
      ((∑ m' : OrbitalSite L₁ L₂,
          (localizedWavefn t_f t_fp R m : ℂ) • ((dualWavefn t_f t_fp R' m' : ℂ) •
            (annihilateOp m' σ' * createOp m σ))) +
        ∑ m' : OrbitalSite L₁ L₂,
          (dualWavefn t_f t_fp R' m' : ℂ) • ((localizedWavefn t_f t_fp R m : ℂ) •
            (createOp m σ * annihilateOp m' σ')))) =
      ∑ m : OrbitalSite L₁ L₂,
        if σ = σ' then
          (((dualWavefn t_f t_fp R' m * localizedWavefn t_f t_fp R m : ℝ) : ℂ) •
            (1 : FockOp (OrbitalSite L₁ L₂)))
        else 0 := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    rw [Finset.sum_eq_single m]
    · have hcar := createOp_mul_annihilateOp_add_swap m m σ σ'
      simp only [Prod.mk.injEq, true_and] at hcar
      by_cases hσ : σ = σ'
      · subst hσ
        simp only [↓reduceIte] at hcar ⊢
        calc
          (localizedWavefn t_f t_fp R m : ℂ) • ((dualWavefn t_f t_fp R' m : ℂ) •
              (annihilateOp m σ * createOp m σ)) +
            (dualWavefn t_f t_fp R' m : ℂ) • ((localizedWavefn t_f t_fp R m : ℂ) •
              (createOp m σ * annihilateOp m σ))
              = ((dualWavefn t_f t_fp R' m * localizedWavefn t_f t_fp R m : ℝ) : ℂ) •
                  (createOp m σ * annihilateOp m σ + annihilateOp m σ * createOp m σ) := by
                push_cast
                module
          _ = ((dualWavefn t_f t_fp R' m * localizedWavefn t_f t_fp R m : ℝ) : ℂ) • 1 := by
                rw [hcar]
      · simp only [hσ, ↓reduceIte] at hcar ⊢
        calc
          (localizedWavefn t_f t_fp R m : ℂ) • ((dualWavefn t_f t_fp R' m : ℂ) •
              (annihilateOp m σ' * createOp m σ)) +
            (dualWavefn t_f t_fp R' m : ℂ) • ((localizedWavefn t_f t_fp R m : ℂ) •
              (createOp m σ * annihilateOp m σ'))
              = ((dualWavefn t_f t_fp R' m * localizedWavefn t_f t_fp R m : ℝ) : ℂ) •
                  (createOp m σ * annihilateOp m σ' + annihilateOp m σ' * createOp m σ) := by
                push_cast
                module
          _ = 0 := by rw [hcar, smul_zero]
    · intro m' _ hne
      have hcar := createOp_mul_annihilateOp_add_swap m m' σ σ'
      simp only [Prod.mk.injEq, hne.symm, false_and, ↓reduceIte] at hcar
      calc
        (localizedWavefn t_f t_fp R m : ℂ) • ((dualWavefn t_f t_fp R' m' : ℂ) •
            (annihilateOp m' σ' * createOp m σ)) +
          (dualWavefn t_f t_fp R' m' : ℂ) • ((localizedWavefn t_f t_fp R m : ℂ) •
            (createOp m σ * annihilateOp m' σ'))
            = ((localizedWavefn t_f t_fp R m * dualWavefn t_f t_fp R' m' : ℝ) : ℂ) •
                (createOp m σ * annihilateOp m' σ' + annihilateOp m' σ' * createOp m σ) := by
              push_cast
              module
        _ = 0 := by rw [hcar, smul_zero]
    · intro hm
      exact absurd (Finset.mem_univ m) hm
  rw [hsum]
  by_cases hσ : σ = σ'
  · subst hσ
    simp only [↓reduceIte, and_true, ← Finset.sum_smul, ← ofReal_sum,
      sum_dualWavefn_mul_localizedWavefn ht_fp R' R]
    by_cases hR : R = R' <;> simp [hR, eq_comm]
  · simp [hσ]

/-- Dual annihilation operators anticommute: `b_{R, σ} b_{R', σ'} + b_{R', σ'} b_{R, σ} = 0`. -/
theorem dualAnnihilate_mul_dualAnnihilate_add_swap (t_f t_fp : ℝ)
    (R R' : FCell L₁ L₂) (σ σ' : Spin) :
    dualAnnihilate t_f t_fp R σ * dualAnnihilate t_f t_fp R' σ' +
      dualAnnihilate t_f t_fp R' σ' * dualAnnihilate t_f t_fp R σ = 0 := by
  simp only [dualAnnihilate, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  simp only [Finset.smul_sum]
  conv_lhs =>
    arg 2
    rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun m' _ ↦ ?_
  have hcar := annihilateOp_mul_annihilateOp_add_swap m' m σ σ'
  calc
    (dualWavefn t_f t_fp R' m : ℂ) • ((dualWavefn t_f t_fp R m' : ℂ) •
        (annihilateOp m' σ * annihilateOp m σ')) +
      (dualWavefn t_f t_fp R m' : ℂ) • ((dualWavefn t_f t_fp R' m : ℂ) •
        (annihilateOp m σ' * annihilateOp m' σ))
        = ((dualWavefn t_f t_fp R' m * dualWavefn t_f t_fp R m' : ℝ) : ℂ) •
            (annihilateOp m' σ * annihilateOp m σ' + annihilateOp m σ' * annihilateOp m' σ) := by
          push_cast
          simp only [mul_smul]
          module
    _ = 0 := by rw [hcar, smul_zero]

/-- Orthogonal complement projector kernel
`ψ(m; m') = δ_{m, m'} - ∑_R φ_R(m) κ_R(m')` (Section III.B, following `Eq. (14)`). -/
noncomputable def orthProjKernel (t_f t_fp : ℝ) (m m' : OrbitalSite L₁ L₂) : ℝ :=
  (if m = m' then 1 else 0) -
    ∑ R : FCell L₁ L₂, localizedWavefn t_f t_fp R m * dualWavefn t_f t_fp R m'

/-- Orthogonal-complement annihilation operator
`d_σ(m) = ∑_{m'} ψ(m; m') c_{m', σ}` (Section III.B, following `Eq. (14)`). -/
noncomputable def orthAnnihilate (t_f t_fp : ℝ) (m : OrbitalSite L₁ L₂) (σ : Spin) :
    FockOp (OrbitalSite L₁ L₂) :=
  ∑ m' : OrbitalSite L₁ L₂, (orthProjKernel t_f t_fp m m' : ℂ) • annihilateOp m' σ

/-- Exact decomposition `c_{m, σ} = ∑_R φ_R(m) b_{R, σ} + d_σ(m)` (`Eq. (14)`). -/
theorem annihilateOp_eq_sum_dualAnnihilate_add_orthAnnihilate (t_f t_fp : ℝ)
    (m : OrbitalSite L₁ L₂) (σ : Spin) :
    annihilateOp m σ =
      (∑ R : FCell L₁ L₂, (localizedWavefn t_f t_fp R m : ℂ) • dualAnnihilate t_f t_fp R σ) +
        orthAnnihilate t_f t_fp m σ := by
  have horth : orthAnnihilate t_f t_fp m σ =
      annihilateOp m σ -
        ∑ R : FCell L₁ L₂, (localizedWavefn t_f t_fp R m : ℂ) • dualAnnihilate t_f t_fp R σ := by
    simp only [orthAnnihilate, orthProjKernel, dualAnnihilate, ofReal_sub, sub_smul,
      Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single m]
      · simp
      · intro m' _ hne; simp [hne.symm]
      · intro hm; exact absurd (Finset.mem_univ m) hm
    · simp only [ofReal_sum, Finset.sum_smul, Finset.smul_sum, ofReal_mul, mul_smul]
      rw [Finset.sum_comm]
  rw [horth, add_sub_cancel]

/-- `d_σ(m)` anticommutes with every `a†_{R, σ'}`: `{d_σ(m), a†_{R, σ'}} = 0`
(Section III.B, following `Eq. (14)`). -/
theorem orthAnnihilate_mul_localizedCreate_add_swap {t_f t_fp : ℝ} (ht_fp : t_fp ≠ 0)
    (m : OrbitalSite L₁ L₂) (R : FCell L₁ L₂) (σ σ' : Spin) :
    orthAnnihilate t_f t_fp m σ * localizedCreate t_f t_fp R σ' +
      localizedCreate t_f t_fp R σ' * orthAnnihilate t_f t_fp m σ = 0 := by
  have hk : (∑ m' : OrbitalSite L₁ L₂,
      orthProjKernel t_f t_fp m m' * localizedWavefn t_f t_fp R m') = 0 := by
    simp only [orthProjKernel, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    have hd : (∑ m' : OrbitalSite L₁ L₂,
        (if m = m' then (1 : ℝ) else 0) * localizedWavefn t_f t_fp R m') =
        localizedWavefn t_f t_fp R m := by
      rw [Finset.sum_eq_single m]
      · simp
      · intro m' _ hne; simp [hne.symm]
      · intro hm; exact absurd (Finset.mem_univ m) hm
    rw [hd, Finset.sum_comm]
    have hp : (∑ R' : FCell L₁ L₂, ∑ m' : OrbitalSite L₁ L₂,
        localizedWavefn t_f t_fp R' m * dualWavefn t_f t_fp R' m' *
          localizedWavefn t_f t_fp R m') = localizedWavefn t_f t_fp R m := by
      rw [Finset.sum_eq_single R]
      · simp_rw [mul_assoc, ← Finset.mul_sum, sum_dualWavefn_mul_localizedWavefn ht_fp R R]
        simp
      · intro R' _ hne
        simp_rw [mul_assoc, ← Finset.mul_sum, sum_dualWavefn_mul_localizedWavefn ht_fp R' R]
        simp [hne]
      · intro hR; exact absurd (Finset.mem_univ R) hR
    rw [hp, sub_self]
  simp only [orthAnnihilate, localizedCreate_def, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, Finset.smul_sum]
  conv_lhs =>
    arg 2
    rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  have hsum : (∑ m' : OrbitalSite L₁ L₂,
      ((∑ m'' : OrbitalSite L₁ L₂,
          (localizedWavefn t_f t_fp R m' : ℂ) • ((orthProjKernel t_f t_fp m m'' : ℂ) •
            (annihilateOp m'' σ * createOp m' σ'))) +
        ∑ m'' : OrbitalSite L₁ L₂,
          (orthProjKernel t_f t_fp m m'' : ℂ) • ((localizedWavefn t_f t_fp R m' : ℂ) •
            (createOp m' σ' * annihilateOp m'' σ)))) =
      ∑ m' : OrbitalSite L₁ L₂,
        if σ' = σ then
          (((orthProjKernel t_f t_fp m m' * localizedWavefn t_f t_fp R m' : ℝ) : ℂ) •
            (1 : FockOp (OrbitalSite L₁ L₂)))
        else 0 := by
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    rw [Finset.sum_eq_single m']
    · have hcar := createOp_mul_annihilateOp_add_swap m' m' σ' σ
      simp only [Prod.mk.injEq, true_and] at hcar
      by_cases hσ : σ' = σ
      · subst hσ
        simp only [↓reduceIte] at hcar ⊢
        calc
          (localizedWavefn t_f t_fp R m' : ℂ) • ((orthProjKernel t_f t_fp m m' : ℂ) •
              (annihilateOp m' σ' * createOp m' σ')) +
            (orthProjKernel t_f t_fp m m' : ℂ) • ((localizedWavefn t_f t_fp R m' : ℂ) •
              (createOp m' σ' * annihilateOp m' σ'))
              = ((orthProjKernel t_f t_fp m m' * localizedWavefn t_f t_fp R m' : ℝ) : ℂ) •
                  (createOp m' σ' * annihilateOp m' σ' + annihilateOp m' σ' * createOp m' σ') := by
                push_cast
                module
          _ = ((orthProjKernel t_f t_fp m m' * localizedWavefn t_f t_fp R m' : ℝ) : ℂ) • 1 := by
                rw [hcar]
      · simp only [hσ, ↓reduceIte] at hcar ⊢
        calc
          (localizedWavefn t_f t_fp R m' : ℂ) • ((orthProjKernel t_f t_fp m m' : ℂ) •
              (annihilateOp m' σ * createOp m' σ')) +
            (orthProjKernel t_f t_fp m m' : ℂ) • ((localizedWavefn t_f t_fp R m' : ℂ) •
              (createOp m' σ' * annihilateOp m' σ))
              = ((orthProjKernel t_f t_fp m m' * localizedWavefn t_f t_fp R m' : ℝ) : ℂ) •
                  (createOp m' σ' * annihilateOp m' σ + annihilateOp m' σ * createOp m' σ') := by
                push_cast
                module
          _ = 0 := by rw [hcar, smul_zero]
    · intro m'' _ hne
      have hcar := createOp_mul_annihilateOp_add_swap m' m'' σ' σ
      simp only [Prod.mk.injEq, hne.symm, false_and, ↓reduceIte] at hcar
      calc
        (localizedWavefn t_f t_fp R m' : ℂ) • ((orthProjKernel t_f t_fp m m'' : ℂ) •
            (annihilateOp m'' σ * createOp m' σ')) +
          (orthProjKernel t_f t_fp m m'' : ℂ) • ((localizedWavefn t_f t_fp R m' : ℂ) •
            (createOp m' σ' * annihilateOp m'' σ))
            = ((localizedWavefn t_f t_fp R m' * orthProjKernel t_f t_fp m m'' : ℝ) : ℂ) •
                (createOp m' σ' * annihilateOp m'' σ + annihilateOp m'' σ * createOp m' σ') := by
              push_cast
              module
        _ = 0 := by rw [hcar, smul_zero]
    · intro hm'; exact absurd (Finset.mem_univ m') hm'
  rw [hsum]
  by_cases hσ : σ' = σ
  · subst hσ
    simp only [↓reduceIte, ← Finset.sum_smul, ← ofReal_sum, hk, ofReal_zero, zero_smul]
  · simp [hσ]

/-- `d_σ(m)` anticommutes with every `b_{R, σ'}`: `{d_σ(m), b_{R, σ'}} = 0`
(Section III.B, following `Eq. (14)`). -/
theorem orthAnnihilate_mul_dualAnnihilate_add_swap (t_f t_fp : ℝ)
    (m : OrbitalSite L₁ L₂) (R : FCell L₁ L₂) (σ σ' : Spin) :
    orthAnnihilate t_f t_fp m σ * dualAnnihilate t_f t_fp R σ' +
      dualAnnihilate t_f t_fp R σ' * orthAnnihilate t_f t_fp m σ = 0 := by
  simp only [orthAnnihilate, dualAnnihilate, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm]
  simp only [Finset.smul_sum]
  conv_lhs =>
    arg 2
    rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun m' _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun m'' _ ↦ ?_
  have hcar := annihilateOp_mul_annihilateOp_add_swap m'' m' σ σ'
  calc
    (dualWavefn t_f t_fp R m' : ℂ) • ((orthProjKernel t_f t_fp m m'' : ℂ) •
        (annihilateOp m'' σ * annihilateOp m' σ')) +
      (orthProjKernel t_f t_fp m m'' : ℂ) • ((dualWavefn t_f t_fp R m' : ℂ) •
        (annihilateOp m' σ' * annihilateOp m'' σ))
        = ((orthProjKernel t_f t_fp m m'' * dualWavefn t_f t_fp R m' : ℝ) : ℂ) •
            (annihilateOp m'' σ * annihilateOp m' σ' +
              annihilateOp m' σ' * annihilateOp m'' σ) := by
          push_cast
          simp only [mul_smul]
          module
    _ = 0 := by rw [hcar, smul_zero]

private lemma totalNumOp_eq_sum_numOp :
    totalNumOp (OrbitalSite L₁ L₂) =
      ∑ m : OrbitalSite L₁ L₂, ∑ σ : Spin, numOp m σ := by
  refine LinearMap.ext fun φ ↦ funext fun s ↦ ?_
  have hbasis : ∀ t : Finset (OrbitalSite L₁ L₂ × Spin),
      totalNumOp (OrbitalSite L₁ L₂) (basisState t) s =
        (∑ m : OrbitalSite L₁ L₂, ∑ σ : Spin, numOp m σ) (basisState t) s := by
    intro t
    have hb : totalNumOp (OrbitalSite L₁ L₂) (basisState t) = (t.card : ℂ) • basisState t := by
      convert totalNumOp_basisState (M := OrbitalSite L₁ L₂) t
    rw [hb]
    simp only [LinearMap.sum_apply, Finset.sum_apply, numOp_apply, basisState_apply,
      Pi.smul_apply, smul_eq_mul]
    by_cases hts : t = s
    · subst hts
      simp only [↓reduceIte, mul_one]
      have hc : (t.card : ℂ) = ∑ x : OrbitalSite L₁ L₂ × Spin, if x ∈ t then (1 : ℂ) else 0 := by
        simp
      rw [hc, Fintype.sum_prod_type]
    · simp [Ne.symm hts]
  have hexp : φ = ∑ t : Finset (OrbitalSite L₁ L₂ × Spin), φ t • basisState t := by
    ext u
    rw [Finset.sum_apply, Finset.sum_eq_single u]
    · simp [basisState_apply]
    · intro t _ htu; simp [basisState_apply, htu.symm]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  have hlhs : totalNumOp (OrbitalSite L₁ L₂) φ s =
      ∑ t : Finset (OrbitalSite L₁ L₂ × Spin),
        φ t * totalNumOp (OrbitalSite L₁ L₂) (basisState t) s := by
    conv_lhs => rw [hexp, map_sum]
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
  have hrhs : (∑ m : OrbitalSite L₁ L₂, ∑ σ : Spin, numOp m σ) φ s =
      ∑ t : Finset (OrbitalSite L₁ L₂ × Spin),
        φ t * (∑ m : OrbitalSite L₁ L₂, ∑ σ : Spin, numOp m σ) (basisState t) s := by
    conv_lhs => rw [hexp, map_sum]
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
  rw [hlhs, hrhs]
  exact Finset.sum_congr rfl fun t _ ↦ congrArg (φ t * ·) (hbasis t)

/-- Identity `∑_{R, σ} a†_{R, σ} b_{R, σ} = N̂ - ∑_{m, σ} c†_{m, σ} d_σ(m)`. -/
theorem sum_localizedCreate_mul_dualAnnihilate (t_f t_fp : ℝ) :
    (∑ R : FCell L₁ L₂, ∑ σ : Spin,
        localizedCreate t_f t_fp R σ * dualAnnihilate t_f t_fp R σ) =
      totalNumOp (OrbitalSite L₁ L₂) -
        ∑ m : OrbitalSite L₁ L₂, ∑ σ : Spin,
          createOp m σ * orthAnnihilate t_f t_fp m σ := by
  have hspin : ∀ σ : Spin,
      (∑ R : FCell L₁ L₂, localizedCreate t_f t_fp R σ * dualAnnihilate t_f t_fp R σ) =
        (∑ m : OrbitalSite L₁ L₂, numOp m σ) -
          ∑ m : OrbitalSite L₁ L₂, createOp m σ * orthAnnihilate t_f t_fp m σ := by
    intro σ
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ m : OrbitalSite L₁ L₂,
        numOp m σ - createOp m σ * orthAnnihilate t_f t_fp m σ =
          createOp m σ *
            (∑ R : FCell L₁ L₂, (localizedWavefn t_f t_fp R m : ℂ) •
              dualAnnihilate t_f t_fp R σ) := by
      intro m
      rw [numOp_def, annihilateOp_eq_sum_dualAnnihilate_add_orthAnnihilate t_f t_fp m σ, mul_add,
        add_sub_cancel_right]
    simp_rw [hterm, Finset.mul_sum, mul_smul_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    simp only [localizedCreate_def, Finset.sum_mul, smul_mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [hspin, Finset.sum_sub_distrib, totalNumOp_eq_sum_numOp]
  congr 1 <;> rw [Finset.sum_comm]

/-- Inductive span of `N_e`-fold products of `localizedCreate` acting on `vacuumState`
(`Eq. (15)`). -/
noncomputable def flatBandFockSpan (t_f t_fp : ℝ) : ℕ → Submodule ℂ (FockSpace (OrbitalSite L₁ L₂))
  | 0 => Submodule.span ℂ {vacuumState}
  | n + 1 =>
      ⨆ (R : FCell L₁ L₂) (σ : Spin),
        (flatBandFockSpan t_f t_fp n).map (localizedCreate t_f t_fp R σ)

lemma mem_flatBandFockSpan_of_orthAnnihilate_eq_zero (t_f t_fp : ℝ) :
    ∀ (n : ℕ) (ψ : FockSpace (OrbitalSite L₁ L₂)),
      totalNumOp (OrbitalSite L₁ L₂) ψ = (n : ℂ) • ψ →
      (∀ m σ, orthAnnihilate t_f t_fp m σ ψ = 0) →
      ψ ∈ flatBandFockSpan t_f t_fp n
  | 0, ψ, hnum, _ => by
    have hzero : ∀ s : Finset (OrbitalSite L₁ L₂ × Spin), s ≠ ∅ → ψ s = 0 := by
      intro s hs
      have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
      have hcard : (s.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hne)
      have hcoord := congrFun hnum s
      simp only [Nat.cast_zero, zero_smul, Pi.zero_apply] at hcoord
      have hnum_s : (totalNumOp (OrbitalSite L₁ L₂) ψ) s = (s.card : ℂ) * ψ s := by
        have hself : ∀ t : Finset (OrbitalSite L₁ L₂ × Spin),
            totalNumOp (OrbitalSite L₁ L₂) (basisState t) s =
              if t = s then (s.card : ℂ) else 0 := by
          intro t
          have hb : totalNumOp (OrbitalSite L₁ L₂) (basisState t) =
              (t.card : ℂ) • basisState t := by
            convert totalNumOp_basisState (M := OrbitalSite L₁ L₂) t
          rw [hb]
          by_cases hts : t = s
          · simp [hts, basisState_apply]
          · simp [hts, Ne.symm hts, basisState_apply]
        have hexp : ψ = ∑ t : Finset (OrbitalSite L₁ L₂ × Spin), ψ t • basisState t := by
          ext u
          rw [Finset.sum_apply, Finset.sum_eq_single u]
          · simp [basisState_apply]
          · intro t _ htu; simp [basisState_apply, htu.symm]
          · intro hu; exact absurd (Finset.mem_univ u) hu
        conv_lhs => rw [hexp, map_sum]
        rw [Finset.sum_apply]
        simp_rw [map_smul, Pi.smul_apply, hself, smul_eq_mul]
        rw [Finset.sum_eq_single s]
        · simp [mul_comm]
        · intro t _ hts; simp [hts]
        · intro hs'; exact absurd (Finset.mem_univ s) hs'
      rw [hnum_s] at hcoord
      exact (mul_eq_zero.mp hcoord).resolve_left hcard
    have hvac : ψ = ψ ∅ • vacuumState := by
      ext s
      by_cases hs : s = ∅
      · subst hs; simp [vacuumState_apply]
      · simp [vacuumState_apply, hs, hzero s hs]
    rw [hvac, flatBandFockSpan]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  | n + 1, ψ, hnum, horth => by
    have hproj : ((n + 1 : ℕ) : ℂ) • ψ =
        ∑ R : FCell L₁ L₂, ∑ σ : Spin,
          localizedCreate t_f t_fp R σ (dualAnnihilate t_f t_fp R σ ψ) := by
      have hid := LinearMap.congr_fun (sum_localizedCreate_mul_dualAnnihilate (L₁ := L₁) (L₂ := L₂)
        t_f t_fp) ψ
      simp only [LinearMap.sum_apply, mul_apply_eq_comp, LinearMap.sub_apply, hnum, horth,
        map_zero, Finset.sum_const_zero, sub_zero] at hid
      exact hid.symm
    have hcoeff : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hψ : ψ = (((n + 1 : ℕ) : ℂ)⁻¹) •
        ∑ R : FCell L₁ L₂, ∑ σ : Spin,
          localizedCreate t_f t_fp R σ (dualAnnihilate t_f t_fp R σ ψ) := by
      rw [← hproj, smul_smul, inv_mul_cancel₀ hcoeff, one_smul]
    rw [hψ, flatBandFockSpan]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun R _ ↦ Submodule.sum_mem _ fun σ _ ↦ ?_)
    have hstep_num : totalNumOp (OrbitalSite L₁ L₂) (dualAnnihilate t_f t_fp R σ ψ) =
        (n : ℂ) • dualAnnihilate t_f t_fp R σ ψ := by
      have hcomm_ann : ∀ m : OrbitalSite L₁ L₂,
          totalNumOp (OrbitalSite L₁ L₂) * annihilateOp m σ =
            annihilateOp m σ * (totalNumOp (OrbitalSite L₁ L₂) - 1) := by
        intro m
        rw [totalNumOp_eq_sum_numOp, Finset.sum_mul, mul_sub, mul_one, Finset.mul_sum]
        have hterm : ∀ m' : OrbitalSite L₁ L₂,
            (∑ σ' : Spin, numOp m' σ') * annihilateOp m σ =
              (∑ σ' : Spin, annihilateOp m σ * numOp m' σ') -
                if m' = m then annihilateOp m σ else 0 := by
          intro m'
          rw [Finset.sum_mul]
          have hs : ∀ σ' : Spin,
              numOp m' σ' * annihilateOp m σ =
                annihilateOp m σ * numOp m' σ' -
                  if m' = m ∧ σ' = σ then annihilateOp m σ else 0 := by
            intro σ'
            have h1 := annihilateOp_mul_annihilateOp_add_swap m' m σ' σ
            have h2 := createOp_mul_annihilateOp_add_swap m' m σ' σ
            simp only [Prod.mk.injEq] at h2
            have h1' : annihilateOp m' σ' * annihilateOp m σ =
                -(annihilateOp m σ * annihilateOp m' σ') := eq_neg_of_add_eq_zero_left h1
            have h2' : createOp m' σ' * annihilateOp m σ =
                (if m' = m ∧ σ' = σ then 1 else 0) - annihilateOp m σ * createOp m' σ' :=
              eq_sub_of_add_eq h2
            calc
              numOp m' σ' * annihilateOp m σ
                  = createOp m' σ' * (annihilateOp m' σ' * annihilateOp m σ) := by
                    rw [numOp_def, mul_assoc]
              _ = -(createOp m' σ' * annihilateOp m σ * annihilateOp m' σ') := by
                    rw [h1', mul_neg, mul_assoc]
              _ = -(((if m' = m ∧ σ' = σ then (1 : FockOp (OrbitalSite L₁ L₂)) else 0) -
                      annihilateOp m σ * createOp m' σ') * annihilateOp m' σ') := by
                    rw [h2']
              _ = annihilateOp m σ * numOp m' σ' -
                    if m' = m ∧ σ' = σ then annihilateOp m σ else 0 := by
                    rw [numOp_def, sub_mul, neg_sub, mul_assoc]
                    by_cases hm' : m' = m <;> by_cases hσ' : σ' = σ <;> simp [hm', hσ']
          simp_rw [hs, Finset.sum_sub_distrib]
          congr 1
          by_cases hm' : m' = m
          · subst hm'
            simp
          · simp [hm']
        simp_rw [hterm, Finset.sum_sub_distrib]
        congr 1
        · simp only [Finset.mul_sum]
        · simp
      have hcomm_dual : totalNumOp (OrbitalSite L₁ L₂) * dualAnnihilate t_f t_fp R σ =
          dualAnnihilate t_f t_fp R σ * (totalNumOp (OrbitalSite L₁ L₂) - 1) := by
        simp only [dualAnnihilate, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
          hcomm_ann]
      have hres := LinearMap.congr_fun hcomm_dual ψ
      simp only [mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, hnum,
        map_smul, Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_sub_cancel_right] at hres
      exact hres
    have hstep_orth : ∀ m' σ',
        orthAnnihilate t_f t_fp m' σ' (dualAnnihilate t_f t_fp R σ ψ) = 0 := by
      intro m' σ'
      have hanti := LinearMap.congr_fun
        (orthAnnihilate_mul_dualAnnihilate_add_swap (L₁ := L₁) (L₂ := L₂) t_f t_fp m' R σ' σ) ψ
      simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.zero_apply, horth m' σ',
        map_zero, add_zero] at hanti
      exact hanti
    have ih := mem_flatBandFockSpan_of_orthAnnihilate_eq_zero t_f t_fp n
      (dualAnnihilate t_f t_fp R σ ψ) hstep_num hstep_orth
    exact Submodule.mem_iSup_of_mem R (Submodule.mem_iSup_of_mem σ ⟨_, ih, rfl⟩)

end DualOperators

end

end Papers.arxiv_2011_10554
