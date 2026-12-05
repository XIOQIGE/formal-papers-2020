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

public import Papers.arxiv_2011_10554.TorusFlatBandGap
public import Papers.arxiv_2011_10554.ClusterZeroInteraction
import all Papers.arxiv_2011_10554.FockAlgebra
import all Papers.arxiv_2011_10554.PercolationOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ferromagnetic Percolation Ground-State Theorems and Overlap-Graph Connectivity

Formalizes Theorems 1 and 2 (`Eqs. (11)–(12)`) of `arXiv:2011.10554v4` together with full
triangular-lattice connectivity of `overlapGraph`:

* Ground-state energies `phGroundEnergy` and `totalGroundEnergy` at `μ_f = muFCritPh`, and
  cluster ground-state subspaces `phClusterBasisSpan` and `clusterBasisSpan`.
* Particle-hole unitarity `fockInner_phEquiv`, involution up to sign
  `phEquiv_involutive_up_to_sign`, `phConj (phConj A) = A`, and total-number transformation
  `totalNumOp_phEquiv_iff`.
* Theorem 1 (`phHam_groundSpace_iff`) for `N_e ≤ |Λ_f|`, vanishing above half-filling of the
  flat band (`eq_zero_of_phHam_ground_lt`), and Theorem 2 (`totalHam_groundSpace_iff`) for
  `4|Λ_p| + |Λ_f| ≤ N_e ≤ 4|Λ_p| + 2|Λ_f|`.
* Global connectivity `overlapGraph_connected` on the `L₁ × L₂` torus (`2 ≤ L₁, 2 ≤ L₂`).

## Source correspondence

* `main.tex` (`arXiv:2011.10554v4`): Section III.B (`Theorem 1`, `Theorem 2`, `Eqs. (11)–(12)`,
  lines 330–448), formalized under standard Lean axioms.
-/

namespace Papers.arxiv_2011_10554

open Complex
open scoped ComplexConjugate

public section

/-! ### Ground-State Energies and Cluster Basis Spans -/

section EnergiesAndSpans

/-- Ground-state energy of `phHam` in the `N_e`-particle sector at `μ_f = muFCritPh`. -/
noncomputable def phGroundEnergy (t_p t_f t_fp μ_p U_p U_f J : ℝ) (L₁ L₂ : ℕ)
    [NeZero L₁] [NeZero L₂] (N_e : ℕ) : ℝ :=
  (N_e : ℝ) * phFlatBandEnergy t_p t_f t_fp μ_p U_p J +
    (2 * U_p * Fintype.card (PSite L₁ L₂) + U_f * Fintype.card (FCell L₁ L₂)) / 4

/-- Definitional expansion of `phGroundEnergy`. -/
lemma phGroundEnergy_def (t_p t_f t_fp μ_p U_p U_f J : ℝ) (L₁ L₂ : ℕ)
    [NeZero L₁] [NeZero L₂] (N_e : ℕ) :
    phGroundEnergy t_p t_f t_fp μ_p U_p U_f J L₁ L₂ N_e =
      (N_e : ℝ) * phFlatBandEnergy t_p t_f t_fp μ_p U_p J +
        (2 * U_p * Fintype.card (PSite L₁ L₂) + U_f * Fintype.card (FCell L₁ L₂)) / 4 := by
  unfold phGroundEnergy; rfl

/-- Ground-state energy of `totalHam` in the `N_e`-particle sector at `μ_f = muFCritPh`. -/
noncomputable def totalGroundEnergy (t_p t_f t_fp μ_p U_p U_f J : ℝ) (L₁ L₂ : ℕ)
    [NeZero L₁] [NeZero L₂] (N_e : ℕ) : ℝ :=
  phGroundEnergy t_p t_f t_fp μ_p U_p U_f J L₁ L₂
      (4 * Fintype.card (PSite L₁ L₂) + 2 * Fintype.card (FCell L₁ L₂) - N_e) +
    ((J - 4 * μ_p) * Fintype.card (PSite L₁ L₂) -
      2 * muFCritPh t_p t_f t_fp μ_p U_p U_f J * Fintype.card (FCell L₁ L₂))

/-- Definitional expansion of `totalGroundEnergy`. -/
lemma totalGroundEnergy_def (t_p t_f t_fp μ_p U_p U_f J : ℝ) (L₁ L₂ : ℕ)
    [NeZero L₁] [NeZero L₂] (N_e : ℕ) :
    totalGroundEnergy t_p t_f t_fp μ_p U_p U_f J L₁ L₂ N_e =
      phGroundEnergy t_p t_f t_fp μ_p U_p U_f J L₁ L₂
          (4 * Fintype.card (PSite L₁ L₂) + 2 * Fintype.card (FCell L₁ L₂) - N_e) +
        ((J - 4 * μ_p) * Fintype.card (PSite L₁ L₂) -
          2 * muFCritPh t_p t_f t_fp μ_p U_p U_f J * Fintype.card (FCell L₁ L₂)) := by
  unfold totalGroundEnergy; rfl

variable {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]

/-- `ℂ`-linear span of all particle-hole cluster basis states `|Φ^{(ph)}_{A, {m_k}}⟩` with
`|A| = N_e` (`Eq. (11)`). -/
noncomputable def phClusterBasisSpan (t_f t_fp : ℝ) (N_e : ℕ) :
    Submodule ℂ (FockSpace (OrbitalSite L₁ L₂)) :=
  Submodule.span ℂ { φ | ∃ (A : Finset (FCell L₁ L₂))
    (r : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent → ℕ),
    A.card = N_e ∧ (∀ c, r c ≤ (clusterCellFinset A c).card) ∧
    φ = phClusterBasisState t_f t_fp A r }

/-- `ℂ`-linear span of all hole cluster basis states `|Φ_{A, {m_k}}⟩` with `|A| = N_h`
(`Eq. (12)`). -/
noncomputable def clusterBasisSpan (t_f t_fp : ℝ) (N_h : ℕ) :
    Submodule ℂ (FockSpace (OrbitalSite L₁ L₂)) :=
  Submodule.span ℂ { φ | ∃ (A : Finset (FCell L₁ L₂))
    (r : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent → ℕ),
    A.card = N_h ∧ (∀ c, r c ≤ (clusterCellFinset A c).card) ∧
    φ = clusterBasisState t_f t_fp A r }

/-- Definitional expansion of `phClusterBasisSpan`. -/
lemma phClusterBasisSpan_def (t_f t_fp : ℝ) (N_e : ℕ) :
    phClusterBasisSpan (L₁ := L₁) (L₂ := L₂) t_f t_fp N_e =
      Submodule.span ℂ { φ | ∃ (A : Finset (FCell L₁ L₂))
        (r : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent → ℕ),
        A.card = N_e ∧ (∀ c, r c ≤ (clusterCellFinset A c).card) ∧
        φ = phClusterBasisState t_f t_fp A r } := by
  unfold phClusterBasisSpan; rfl

/-- Definitional expansion of `clusterBasisSpan`. -/
lemma clusterBasisSpan_def (t_f t_fp : ℝ) (N_h : ℕ) :
    clusterBasisSpan (L₁ := L₁) (L₂ := L₂) t_f t_fp N_h =
      Submodule.span ℂ { φ | ∃ (A : Finset (FCell L₁ L₂))
        (r : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent → ℕ),
        A.card = N_h ∧ (∀ c, r c ≤ (clusterCellFinset A c).card) ∧
        φ = clusterBasisState t_f t_fp A r } := by
  unfold clusterBasisSpan; rfl

/-- Any valid `phClusterBasisState t_f t_fp A r` belongs to `phClusterBasisSpan t_f t_fp A.card`. -/
theorem phClusterBasisState_mem_phClusterBasisSpan (t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂))
    {r : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent → ℕ}
    (hr : ∀ c, r c ≤ (clusterCellFinset A c).card) :
    phClusterBasisState t_f t_fp A r ∈ phClusterBasisSpan t_f t_fp A.card := by
  rw [phClusterBasisSpan_def]
  exact Submodule.subset_span ⟨A, r, rfl, hr, rfl⟩

/-- Any valid `clusterBasisState t_f t_fp A r` belongs to `clusterBasisSpan t_f t_fp A.card`. -/
theorem clusterBasisState_mem_clusterBasisSpan (t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂))
    {r : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent → ℕ}
    (hr : ∀ c, r c ≤ (clusterCellFinset A c).card) :
    clusterBasisState t_f t_fp A r ∈ clusterBasisSpan t_f t_fp A.card := by
  rw [clusterBasisSpan_def]
  exact Submodule.subset_span ⟨A, r, rfl, hr, rfl⟩

/-- Every `clusterBasisState t_f t_fp A r` is nonzero when `t_fp ≠ 0` and
`∀ c, r c ≤ (clusterCellFinset A c).card`. -/
theorem clusterBasisState_ne_zero {t_f t_fp : ℝ} (ht_fp : t_fp ≠ 0)
    (A : Finset (FCell L₁ L₂))
    {r : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent → ℕ}
    (hr : ∀ c, r c ≤ (clusterCellFinset A c).card) :
    clusterBasisState t_f t_fp A r ≠ 0 := by
  rw [← phEquiv_phClusterBasisState]
  exact fun h ↦ phClusterBasisState_ne_zero ht_fp A hr ((phEquiv (OrbitalSite L₁ L₂)).injective
    (by simpa using h))

end EnergiesAndSpans

/-! ### Particle-Hole Properties and Number Sector Eigenvalues -/

section ParticleHoleAndNumber

private lemma fockInner_eq {M : Type*} [Fintype M] (φ ψ : FockSpace M) :
    fockInner φ ψ = ∑ s : Finset (M × Spin), conj (φ s) * ψ s := rfl

private lemma phEquiv_apply_def {M : Type*} [Fintype M] [LinearOrder M] (ψ : FockSpace M)
    (s : Finset (M × Spin)) :
    phEquiv M ψ s = phSign sᶜ • ψ sᶜ := rfl

private lemma phEquiv_apply_op {M : Type*} [Fintype M] [LinearOrder M] (A : FockOp M)
    (φ : FockSpace M) :
    phEquiv M (A φ) = phConj A (phEquiv M φ) := by
  rw [phConj_apply, LinearEquiv.symm_apply_apply]

/-- Applying `phEquiv M` twice multiplies every Fock state by a global sign `ε : ℤˣ`. -/
theorem phEquiv_involutive_up_to_sign (M : Type*) [Fintype M] [LinearOrder M] :
    ∃ ε : ℤˣ, ∀ ψ : FockSpace M, phEquiv M (phEquiv M ψ) = (ε : ℂ) • ψ := by
  let _instLT := instLinearOrderModeSpin (M := M).toLT
  let _instDecLT := instLinearOrderModeSpin (M := M).toDecidableLT
  let c : M × Spin → ℕ := fun a ↦
    (@Finset.filter (M × Spin) (fun b ↦ @LT.lt _ _instLT b a)
      (fun b ↦ _instDecLT b a) Finset.univ).card
  refine ⟨(-1 : ℤˣ) ^ (∑ a : M × Spin, c a), fun ψ ↦ funext fun s ↦ ?_⟩
  rw [phEquiv_apply_def, phEquiv_apply_def, compl_compl, Units.smul_def, Units.smul_def,
    zsmul_eq_mul, zsmul_eq_mul, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
  congr 1
  have hpow : phSign sᶜ * phSign s = (-1 : ℤˣ) ^ (∑ a : M × Spin, c a) := by
    change (-1 : ℤˣ) ^ (∑ a ∈ sᶜ, c a) * (-1 : ℤˣ) ^ (∑ a ∈ s, c a) = _
    rw [← pow_add, Finset.sum_compl_add_sum]
  exact_mod_cast hpow

/-- Double particle-hole conjugation `phConj (phConj A)` is the identity on `FockOp M`. -/
theorem phConj_phConj (M : Type*) [Fintype M] [LinearOrder M] (A : FockOp M) :
    phConj (phConj A) = A := by
  obtain ⟨ε, hε⟩ := phEquiv_involutive_up_to_sign M
  have hε2 : (ε : ℂ) * (ε : ℂ) = 1 := by
    calc (ε : ℂ) * (ε : ℂ) = (((ε ^ 2 : ℤˣ) : ℤ) : ℂ) := by push_cast; ring
      _ = 1 := by rw [Int.units_sq]; simp
  have hsymm : ∀ ψ : FockSpace M, (phEquiv M).symm ((phEquiv M).symm ψ) = (ε : ℂ) • ψ :=
    fun ψ ↦ by
      apply (phEquiv M).injective; apply (phEquiv M).injective
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hε, smul_smul, hε2, one_smul]
  refine LinearMap.ext fun ψ ↦ ?_
  rw [phConj_apply, phConj_apply, hsymm, map_smul, hε, smul_smul, hε2, one_smul]

/-- `phEquiv M` preserves the Hermitian Fock inner product `fockInner`. -/
theorem fockInner_phEquiv (M : Type*) [Fintype M] [LinearOrder M] (φ ψ : FockSpace M) :
    fockInner (phEquiv M φ) (phEquiv M ψ) = fockInner φ ψ := by
  rw [fockInner_eq, fockInner_eq]
  simp_rw [phEquiv_apply_def, Units.smul_def, zsmul_eq_mul, map_mul, map_intCast]
  refine (Fintype.sum_equiv ⟨compl, compl, compl_compl, compl_compl⟩ _ _ fun s ↦ ?_).trans rfl
  simp only [Equiv.coe_fn_mk]
  calc ((phSign sᶜ : ℤ) : ℂ) * conj (φ sᶜ) * (((phSign sᶜ : ℤ) : ℂ) * ψ sᶜ)
      = (((phSign sᶜ) ^ 2 : ℤˣ) : ℂ) * (conj (φ sᶜ) * ψ sᶜ) := by push_cast; ring
    _ = conj (φ sᶜ) * ψ sᶜ := by rw [Int.units_sq]; simp

private lemma totalNumOp_eq (M : Type*) [Fintype M] [LinearOrder M] :
    totalNumOp M = ∑ m : M, (numOp m .up + numOp m .down) := rfl

/-- Particle-hole conjugation maps `totalNumOp M` to `2 |M| - totalNumOp M`. -/
theorem phConj_totalNumOp (M : Type*) [Fintype M] [LinearOrder M] :
    phConj (totalNumOp M) = (((2 * Fintype.card M : ℕ) : ℂ) • 1) - totalNumOp M := by
  have phConj_sum : phConj (∑ m : M, (numOp m .up + numOp m .down)) =
      ∑ m : M, phConj (numOp m .up + numOp m .down) := by
    ext ψ s'; simp [phConj_apply]
  rw [totalNumOp_eq, phConj_sum]
  simp_rw [phConj_add, phConj_numOp]
  refine LinearMap.ext fun ψ ↦ funext fun s ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.add_apply,
    one_apply_eq_self, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ]
  push_cast; ring

/-- `phEquiv M` maps the `N_e`-particle subspace onto the `(2|M| - N_e)`-particle subspace. -/
theorem totalNumOp_phEquiv_iff (M : Type*) [Fintype M] [LinearOrder M]
    {N_e : ℕ} (hNe : N_e ≤ 2 * Fintype.card M) (ψ : FockSpace M) :
    totalNumOp M ψ = (N_e : ℂ) • ψ ↔
      totalNumOp M (phEquiv M ψ) = ((2 * Fintype.card M - N_e : ℕ) : ℂ) • phEquiv M ψ := by
  have htr : phEquiv M (totalNumOp M ψ) =
      ((2 * Fintype.card M : ℕ) : ℂ) • phEquiv M ψ - totalNumOp M (phEquiv M ψ) := by
    rw [phEquiv_apply_op, phConj_totalNumOp, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self]
  have hcast : ((2 * Fintype.card M : ℕ) : ℂ) - (N_e : ℂ) =
      ((2 * Fintype.card M - N_e : ℕ) : ℂ) := by
    rw [Nat.cast_sub hNe]
  constructor
  · intro h
    rw [h, map_smul] at htr
    ext s
    have hs := congrFun htr s
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hs ⊢
    rw [← hcast]
    linear_combination hs
  · intro h
    apply (phEquiv M).injective
    rw [map_smul, htr, h]
    ext s
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [← hcast]
    ring

private lemma totalNumOp_localizedCreate_comm {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]
    (t_f t_fp : ℝ) (R : FCell L₁ L₂) (σ : Spin) :
    totalNumOp (OrbitalSite L₁ L₂) * localizedCreate t_f t_fp R σ =
      localizedCreate t_f t_fp R σ * totalNumOp (OrbitalSite L₁ L₂) +
        localizedCreate t_f t_fp R σ := by
  have hcm : ∀ (m m' : OrbitalSite L₁ L₂),
      (numOp m' .up + numOp m' .down) * createOp m σ -
        createOp m σ * (numOp m' .up + numOp m' .down) =
      if m' = m then createOp m σ else 0 := fun m m' ↦ by
    have hs : ∀ τ : Spin, numOp m' τ * createOp m σ - createOp m σ * numOp m' τ =
        if m' = m ∧ τ = σ then createOp m σ else 0 := fun τ ↦ by
      have h1 := createOp_mul_createOp_add_swap (M := OrbitalSite L₁ L₂) m' m τ σ
      have h2 := createOp_mul_annihilateOp_add_swap (M := OrbitalSite L₁ L₂) m m' σ τ
      simp only [Prod.mk.injEq] at h2
      have hhd : numOp m' τ * createOp m σ - createOp m σ * numOp m' τ =
          createOp m' τ * (createOp m σ * annihilateOp m' τ +
            annihilateOp m' τ * createOp m σ) -
          (createOp m' τ * createOp m σ + createOp m σ * createOp m' τ) *
            annihilateOp m' τ := by rw [numOp_def]; noncomm_ring
      rw [hhd, h1, zero_mul, sub_zero]
      by_cases hm : m' = m <;> by_cases hτ : τ = σ
      · subst hm; subst hτ; simp only [and_self, ↓reduceIte] at h2 ⊢; rw [h2, mul_one]
      · have hne : ¬ (m = m' ∧ σ = τ) := fun h ↦ hτ h.2.symm
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at h2
        rw [h2, mul_zero]; simp [hm, hτ]
      · have hne : ¬ (m = m' ∧ σ = τ) := fun h ↦ hm h.1.symm
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at h2
        rw [h2, mul_zero]; simp [hm]
      · have hne : ¬ (m = m' ∧ σ = τ) := fun h ↦ hm h.1.symm
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at h2
        rw [h2, mul_zero]; simp [hm]
    rw [add_mul, mul_add, add_sub_add_comm, hs .up, hs .down]
    cases σ <;> by_cases hm : m' = m <;> simp [hm]
  rw [totalNumOp_eq, localizedCreate_def]
  refine eq_add_of_sub_eq' ?_
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hinner : ∀ m' : OrbitalSite L₁ L₂,
      (numOp m' .up + numOp m' .down) *
          (∑ m : OrbitalSite L₁ L₂, (localizedWavefn t_f t_fp R m : ℂ) • createOp m σ) -
        (∑ m : OrbitalSite L₁ L₂, (localizedWavefn t_f t_fp R m : ℂ) • createOp m σ) *
          (numOp m' .up + numOp m' .down) =
      ∑ m : OrbitalSite L₁ L₂, (localizedWavefn t_f t_fp R m : ℂ) •
        if m' = m then createOp m σ else 0 := fun m' ↦ by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, hcm m m']
  have hcongr : (∑ m' : OrbitalSite L₁ L₂,
      ((numOp m' .up + numOp m' .down) *
          (∑ m : OrbitalSite L₁ L₂, (localizedWavefn t_f t_fp R m : ℂ) • createOp m σ) -
        (∑ m : OrbitalSite L₁ L₂, (localizedWavefn t_f t_fp R m : ℂ) • createOp m σ) *
          (numOp m' .up + numOp m' .down))) =
      ∑ m' : OrbitalSite L₁ L₂, ∑ m : OrbitalSite L₁ L₂,
        (localizedWavefn t_f t_fp R m : ℂ) • if m' = m then createOp m σ else 0 :=
    Finset.sum_congr rfl fun m' _ ↦ hinner m'
  rw [hcongr, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_eq_single m (fun m' _ hne ↦ by simp [hne]) (fun h ↦ absurd (Finset.mem_univ m) h)]
  simp

private lemma flatBandFockSpan_zero_eq {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂] (t_f t_fp : ℝ) :
    (flatBandFockSpan t_f t_fp 0 : Submodule ℂ (FockSpace (OrbitalSite L₁ L₂))) =
      Submodule.span ℂ {vacuumState} := rfl

private lemma flatBandFockSpan_succ_eq {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂] (t_f t_fp : ℝ)
    (n : ℕ) :
    (flatBandFockSpan t_f t_fp (n + 1) : Submodule ℂ (FockSpace (OrbitalSite L₁ L₂))) =
      ⨆ (R : FCell L₁ L₂) (σ : Spin),
        (flatBandFockSpan t_f t_fp n).map (localizedCreate t_f t_fp R σ) := rfl

/-- Every state in `flatBandFockSpan t_f t_fp n` is an exact `n`-particle eigenstate of
`totalNumOp`. -/
theorem totalNumOp_eq_of_mem_flatBandFockSpan {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]
    (t_f t_fp : ℝ) : ∀ (n : ℕ) (ψ : FockSpace (OrbitalSite L₁ L₂)),
      ψ ∈ flatBandFockSpan t_f t_fp n → totalNumOp (OrbitalSite L₁ L₂) ψ = (n : ℂ) • ψ := by
  intro n
  let eig (k : ℕ) : Submodule ℂ (FockSpace (OrbitalSite L₁ L₂)) :=
    { carrier := {φ | totalNumOp (OrbitalSite L₁ L₂) φ = (k : ℂ) • φ}
      add_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_add, ha, hb, smul_add]
      zero_mem' := by simp
      smul_mem' := fun c {a} ha ↦ by
        simp only [Set.mem_ofPred_eq] at ha ⊢; rw [map_smul, ha, smul_comm] }
  suffices hle : ∀ k : ℕ, flatBandFockSpan t_f t_fp k ≤ eig k from fun _ hψ ↦ hle n hψ
  intro k; induction k with
  | zero =>
    rw [flatBandFockSpan_zero_eq, Submodule.span_le]; intro φ hφ
    rw [Set.mem_singleton_iff] at hφ; subst hφ
    dsimp only [eig, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq]
    have hv : (vacuumState : FockSpace (OrbitalSite L₁ L₂)) =
        @basisState (OrbitalSite L₁ L₂) (LinearOrder.toDecidableEq) ∅ := by
      ext s; simp [basisState_apply, vacuumState_apply]
    rw [hv]; simpa using totalNumOp_basisState (M := OrbitalSite L₁ L₂) ∅
  | succ k ih =>
    rw [flatBandFockSpan_succ_eq]
    refine iSup₂_le fun R σ ↦ Submodule.map_le_iff_le_comap.mpr fun φ hφ ↦ ?_
    have hcomm := LinearMap.congr_fun
      (totalNumOp_localizedCreate_comm (L₁ := L₁) (L₂ := L₂) t_f t_fp R σ) φ
    simp only [mul_apply_eq_comp, LinearMap.add_apply] at hcomm
    have ih' : totalNumOp (OrbitalSite L₁ L₂) φ = (k : ℂ) • φ := ih hφ
    change totalNumOp (OrbitalSite L₁ L₂) (localizedCreate t_f t_fp R σ φ) =
      ((k + 1 : ℕ) : ℂ) • localizedCreate t_f t_fp R σ φ
    rw [hcomm, ih', map_smul]
    nth_rw 2 [← one_smul ℂ (localizedCreate t_f t_fp R σ φ)]
    rw [← add_smul]
    congr 1; push_cast; ring

/-- Every `phClusterBasisState t_f t_fp A r` has exactly `A.card` particles. -/
theorem totalNumOp_phClusterBasisState {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]
    (t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂))
    (r : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent → ℕ) :
    totalNumOp (OrbitalSite L₁ L₂) (phClusterBasisState t_f t_fp A r) =
      (A.card : ℂ) • phClusterBasisState t_f t_fp A r :=
  totalNumOp_eq_of_mem_flatBandFockSpan t_f t_fp A.card _
    (phClusterBasisState_mem_flatBandFockSpan t_f t_fp A r)

/-- Every `clusterBasisState t_f t_fp A r` has `4 |Λ_p| + 2 |Λ_f| - A.card` particles. -/
theorem totalNumOp_clusterBasisState {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]
    (t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂))
    (r : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent → ℕ) :
    totalNumOp (OrbitalSite L₁ L₂) (clusterBasisState t_f t_fp A r) =
      ((4 * Fintype.card (PSite L₁ L₂) + 2 * Fintype.card (FCell L₁ L₂) - A.card : ℕ) : ℂ) •
        clusterBasisState t_f t_fp A r := by
  have hle : A.card ≤ 2 * Fintype.card (OrbitalSite L₁ L₂) := by
    rw [card_orbitalSite]; have := Finset.card_le_univ A; omega
  have h42 : 2 * Fintype.card (OrbitalSite L₁ L₂) =
      4 * Fintype.card (PSite L₁ L₂) + 2 * Fintype.card (FCell L₁ L₂) := by
    rw [card_orbitalSite]; ring
  rw [← phEquiv_phClusterBasisState, ← h42]
  exact (totalNumOp_phEquiv_iff (OrbitalSite L₁ L₂) hle _).mp
    (totalNumOp_phClusterBasisState t_f t_fp A r)

end ParticleHoleAndNumber

/-! ### Theorem 1: Ground-State Space of `H^{(ph)}` (`Eq. (11)`) -/

section TheoremOne

variable {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]

private lemma phHam_sub_ground_eq (t_p t_f t_fp μ_p U_p U_f J : ℝ) (N_e : ℕ)
    {ψ : FockSpace (OrbitalSite L₁ L₂)} (hnum : totalNumOp (OrbitalSite L₁ L₂) ψ = (N_e : ℂ) • ψ) :
    phHam t_p t_f t_fp μ_p (muFCritPh t_p t_f t_fp μ_p U_p U_f J) U_p U_f J ψ -
        (phGroundEnergy t_p t_f t_fp μ_p U_p U_f J L₁ L₂ N_e : ℂ) • ψ =
      (phSingleParticleHam t_p t_f t_fp μ_p (muFCritPh t_p t_f t_fp μ_p U_p U_f J) U_p U_f J ψ -
        ((phFlatBandEnergy t_p t_f t_fp μ_p U_p J : ℝ) : ℂ) • totalNumOp (OrbitalSite L₁ L₂) ψ) +
      hubbardNormalHam U_p U_f ψ + hundHam J ψ := by
  rw [phHam_eq_phSingleParticleHam_add_interactions, phGroundEnergy_def, hnum]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, smul_smul]
  ext s
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast; ring

private lemma fockInner_sub_right' {M : Type*} [Fintype M] (φ ψ₁ ψ₂ : FockSpace M) :
    fockInner φ (ψ₁ - ψ₂) = fockInner φ ψ₁ - fockInner φ ψ₂ := by
  rw [sub_eq_add_neg, fockInner_add_right, show -ψ₂ = (-1 : ℂ) • ψ₂ from by ext; simp,
    fockInner_smul_right]; ring

private lemma phHam_re_sub_ground_eq (t_p t_f t_fp μ_p U_p U_f J : ℝ) (N_e : ℕ)
    {ψ : FockSpace (OrbitalSite L₁ L₂)} (hnum : totalNumOp (OrbitalSite L₁ L₂) ψ = (N_e : ℂ) • ψ) :
    (fockInner ψ (phHam t_p t_f t_fp μ_p (muFCritPh t_p t_f t_fp μ_p U_p U_f J)
        U_p U_f J ψ)).re -
      phGroundEnergy t_p t_f t_fp μ_p U_p U_f J L₁ L₂ N_e * (fockInner ψ ψ).re =
      (fockInner ψ (phSingleParticleHam t_p t_f t_fp μ_p
        (muFCritPh t_p t_f t_fp μ_p U_p U_f J) U_p U_f J ψ -
        ((phFlatBandEnergy t_p t_f t_fp μ_p U_p J : ℝ) : ℂ) •
          totalNumOp (OrbitalSite L₁ L₂) ψ)).re +
      (fockInner ψ (hubbardNormalHam U_p U_f ψ)).re + (fockInner ψ (hundHam J ψ)).re := by
  have hdiff := congrArg (fun φ ↦ (fockInner ψ φ).re)
    (phHam_sub_ground_eq t_p t_f t_fp μ_p U_p U_f J N_e hnum)
  rw [fockInner_sub_right', fockInner_smul_right, sub_re, mul_re, ofReal_re, ofReal_im, zero_mul,
    sub_zero] at hdiff
  simpa only [fockInner_add_right, add_re] using hdiff

/-- Variational lower bound for `phHam` in the `N_e`-particle sector when `t_{fp}^2 > 3 t_p t_f`
and `0 ≤ U_p, U_f, J`. -/
theorem phHam_re_ge {t_p t_f t_fp : ℝ} (ht_p : 0 < t_p) (ht_f : 0 < t_f) (ht_fp : 0 < t_fp)
    (htop : 3 * t_p * t_f < t_fp ^ 2) {U_p U_f J : ℝ} (hUp : 0 ≤ U_p) (hUf : 0 ≤ U_f)
    (hJ : 0 ≤ J) (μ_p : ℝ) (N_e : ℕ) {ψ : FockSpace (OrbitalSite L₁ L₂)}
    (hnum : totalNumOp (OrbitalSite L₁ L₂) ψ = (N_e : ℂ) • ψ) :
    phGroundEnergy t_p t_f t_fp μ_p U_p U_f J L₁ L₂ N_e * (fockInner ψ ψ).re ≤
      (fockInner ψ (phHam t_p t_f t_fp μ_p (muFCritPh t_p t_f t_fp μ_p U_p U_f J)
        U_p U_f J ψ)).re := by
  have h1 := phSingleParticleHam_sub_flatBand_nonneg ht_p ht_f ht_fp htop μ_p U_p U_f J ψ
  have h2 := hubbardNormalHam_re_nonneg (L₁ := L₁) (L₂ := L₂) hUp hUf ψ
  have h3 := hundHam_re_nonneg (L₁ := L₁) (L₂ := L₂) hJ ψ
  linarith [phHam_re_sub_ground_eq t_p t_f t_fp μ_p U_p U_f J N_e hnum]

/-- Every `phClusterBasisState t_f t_fp A r` is an exact eigenstate of `phHam` with eigenvalue
`phGroundEnergy ... A.card` (`2 ≤ L₁`, `2 ≤ L₂`, `t_f ≠ 0`). -/
theorem phHam_phClusterBasisState (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) {t_f : ℝ} (ht_f : t_f ≠ 0)
    (t_p t_fp μ_p U_p U_f J : ℝ) (A : Finset (FCell L₁ L₂))
    (r : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent → ℕ) :
    phHam t_p t_f t_fp μ_p (muFCritPh t_p t_f t_fp μ_p U_p U_f J) U_p U_f J
        (phClusterBasisState t_f t_fp A r) =
      (phGroundEnergy t_p t_f t_fp μ_p U_p U_f J L₁ L₂ A.card : ℂ) •
        phClusterBasisState t_f t_fp A r := by
  refine sub_eq_zero.mp ?_
  rw [phHam_sub_ground_eq t_p t_f t_fp μ_p U_p U_f J A.card (totalNumOp_phClusterBasisState ..),
    totalNumOp_phClusterBasisState,
    phSingleParticleHam_eq_of_mem_flatBandFockSpan (t_p := t_p) ht_f μ_p U_p U_f J A.card _
      (phClusterBasisState_mem_flatBandFockSpan t_f t_fp A r),
    smul_smul, show ((phFlatBandEnergy t_p t_f t_fp μ_p U_p J : ℝ) : ℂ) * (A.card : ℂ) =
      (((A.card : ℝ) * phFlatBandEnergy t_p t_f t_fp μ_p U_p J : ℝ) : ℂ) from by
      push_cast; ring,
    sub_self, hubbardNormalHam_phClusterBasisState, hundHam_phClusterBasisState hL₁ hL₂, add_zero,
    add_zero]

private lemma phHam_re_eq_implies_mem_phClusterBasisSpan (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    {t_p t_f t_fp : ℝ} (ht_p : 0 < t_p) (ht_f : 0 < t_f) (ht_fp : 0 < t_fp)
    (htop : 3 * t_p * t_f < t_fp ^ 2) {U_p U_f J : ℝ} (hUp : 0 < U_p) (hUf : 0 < U_f)
    (hJ : 0 < J) (μ_p : ℝ) (N_e : ℕ) {ψ : FockSpace (OrbitalSite L₁ L₂)}
    (hnum : totalNumOp (OrbitalSite L₁ L₂) ψ = (N_e : ℂ) • ψ)
    (heq : (fockInner ψ (phHam t_p t_f t_fp μ_p (muFCritPh t_p t_f t_fp μ_p U_p U_f J)
        U_p U_f J ψ)).re =
      phGroundEnergy t_p t_f t_fp μ_p U_p U_f J L₁ L₂ N_e * (fockInner ψ ψ).re) :
    ψ ∈ phClusterBasisSpan t_f t_fp N_e := by
  classical
  have hdec := phHam_re_sub_ground_eq t_p t_f t_fp μ_p U_p U_f J N_e hnum
  have h1_nn := phSingleParticleHam_sub_flatBand_nonneg ht_p ht_f ht_fp htop μ_p U_p U_f J ψ
  have h2_nn := hubbardNormalHam_re_nonneg (L₁ := L₁) (L₂ := L₂) hUp.le hUf.le ψ
  have h3_nn := hundHam_re_nonneg (L₁ := L₁) (L₂ := L₂) hJ.le ψ
  have h1 : (fockInner ψ (phSingleParticleHam t_p t_f t_fp μ_p
      (muFCritPh t_p t_f t_fp μ_p U_p U_f J) U_p U_f J ψ -
      ((phFlatBandEnergy t_p t_f t_fp μ_p U_p J : ℝ) : ℂ) •
        totalNumOp (OrbitalSite L₁ L₂) ψ)).re = 0 := by linarith
  have h2 : (fockInner ψ (hubbardNormalHam U_p U_f ψ)).re = 0 := by linarith
  have h3 : (fockInner ψ (hundHam J ψ)).re = 0 := by linarith
  rw [hnum] at h1
  have hflat : ψ ∈ flatBandFockSpan t_f t_fp N_e :=
    mem_flatBandFockSpan_of_phSingleParticleHam_re_eq_zero ht_p ht_f ht_fp htop μ_p U_p U_f J N_e
      ψ hnum h1
  have hm : ∀ m, annihilateOp m .up (annihilateOp m .down ψ) = 0 :=
    annihilate_up_down_eq_zero_of_hubbardNormalHam_re_eq_zero hUp hUf h2
  have hf : ∀ R : FCell L₁ L₂, annihilateOp (.fSite R) .up (annihilateOp (.fSite R) .down ψ) = 0 :=
    fun R ↦ hm (.fSite R)
  have hp : ∀ r : PSite L₁ L₂, ∀ o : POrbital,
      annihilateOp (.pSite r o) .up (annihilateOp (.pSite r o) .down ψ) = 0 :=
    fun r o ↦ hm (.pSite r o)
  have hj : ∀ r : PSite L₁ L₂, singletAnnihilate (.pSite r .px) (.pSite r .py) ψ = 0 :=
    singletAnnihilate_eq_zero_of_hundHam_re_eq_zero hJ h3
  rw [eq_sum_spinConfigCoeff_of_fHubbard ht_fp.ne' N_e hflat hf]
  refine Submodule.sum_mem _ fun A hA ↦ ?_
  have hAcard : A.card = N_e := (Finset.mem_powersetCard.mp hA).2
  let fib := (Finset.univ : Finset (A → Spin)).image (spinDownCount A)
  rw [← Finset.sum_fiberwise_of_maps_to (g := spinDownCount A) (t := fib)
    (fun σ _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ σ))]
  refine Submodule.sum_mem _ fun r hr ↦ ?_
  obtain ⟨σr, _, hσr⟩ := Finset.mem_image.mp hr
  have hrle : ∀ c, r c ≤ (clusterCellFinset A c).card := fun c ↦
    hσr ▸ spinDownCount_le_card A σr c
  have hfib_eq : Finset.univ.filter (fun σ : A → Spin ↦ spinDownCount A σ = r) =
      downCountConfigs A r := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_downCountConfigs, funext_iff]
  have hconst : ∀ σ ∈ downCountConfigs A r,
      spinConfigCoeff t_f t_fp ψ A σ = spinConfigCoeff t_f t_fp ψ A σr := by
    intro σ hσ
    have hcnt : ∀ c, spinDownCount A σ c = spinDownCount A σr c := fun c ↦ by
      rw [(mem_downCountConfigs A r σ).mp hσ c, hσr]
    obtain ⟨π, hπcomp, hπeq⟩ := exists_perm_of_spinDownCount_eq A hcnt
    rw [← hπeq]
    exact (spinConfigCoeff_perm_invariant hL₁ hL₂ ht_f.ne' ht_fp.ne' N_e hflat hf hp hj A
      hπcomp σ).symm
  rw [hfib_eq, Finset.sum_congr rfl fun σ hσ ↦ by rw [hconst σ hσ], ← Finset.smul_sum]
  let P : ℂ := ∏ c ∈ clusterComponents A, ((r c).factorial : ℂ)
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun c _ ↦
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsum : (∑ σ ∈ downCountConfigs A r, prodSpinState t_f t_fp A (extendSpin σ)) =
      P⁻¹ • phClusterBasisState t_f t_fp A r := by
    rw [phClusterBasisState_eq_factorial_smul_sum, smul_smul, inv_mul_cancel₀ hP, one_smul]
  rw [hsum, smul_smul]
  refine Submodule.smul_mem _ _ ?_
  rw [phClusterBasisSpan_def]
  exact Submodule.subset_span ⟨A, r, hAcard, hrle, rfl⟩

/-- **Theorem 1 (`Eq. (11)`)**: Under `t_{fp}^2 > 3 t_p t_f`, `t_p, t_f, t_fp > 0`,
`U_p, U_f, J > 0`, `μ_f = muFCritPh`, `2 ≤ L₁, L₂`, and `N_e ≤ |Λ_f|`, the ground-state energy
`phGroundEnergy` is attained by a nonzero `N_e`-particle state and an `N_e`-particle state `ψ`
achieves `phGroundEnergy` iff `ψ ∈ phClusterBasisSpan t_f t_fp N_e`. -/
theorem phHam_groundSpace_iff (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) {t_p t_f t_fp : ℝ}
    (ht_p : 0 < t_p) (ht_f : 0 < t_f) (ht_fp : 0 < t_fp) (htop : 3 * t_p * t_f < t_fp ^ 2)
    {U_p U_f J : ℝ} (hUp : 0 < U_p) (hUf : 0 < U_f) (hJ : 0 < J) (μ_p : ℝ)
    {N_e : ℕ} (hNe : N_e ≤ Fintype.card (FCell L₁ L₂)) :
    (∃ φ : FockSpace (OrbitalSite L₁ L₂), φ ≠ 0 ∧
      totalNumOp (OrbitalSite L₁ L₂) φ = (N_e : ℂ) • φ ∧
      phHam t_p t_f t_fp μ_p (muFCritPh t_p t_f t_fp μ_p U_p U_f J) U_p U_f J φ =
        (phGroundEnergy t_p t_f t_fp μ_p U_p U_f J L₁ L₂ N_e : ℂ) • φ) ∧
    ∀ {ψ : FockSpace (OrbitalSite L₁ L₂)},
      totalNumOp (OrbitalSite L₁ L₂) ψ = (N_e : ℂ) • ψ →
      (phHam t_p t_f t_fp μ_p (muFCritPh t_p t_f t_fp μ_p U_p U_f J) U_p U_f J ψ =
          (phGroundEnergy t_p t_f t_fp μ_p U_p U_f J L₁ L₂ N_e : ℂ) • ψ ↔
        ψ ∈ phClusterBasisSpan t_f t_fp N_e) := by
  refine ⟨?_, fun hnum ↦ ⟨fun heig ↦ ?_, fun hmem ↦ ?_⟩⟩
  · have hleU : N_e ≤ (Finset.univ : Finset (FCell L₁ L₂)).card := by simpa using hNe
    obtain ⟨A, _, hAcard⟩ := Finset.exists_subset_card_eq hleU
    refine ⟨phClusterBasisState t_f t_fp A (fun _ ↦ 0),
      phClusterBasisState_ne_zero ht_fp.ne' A (fun _ ↦ Nat.zero_le _), ?_, ?_⟩
    · rw [← hAcard]; exact totalNumOp_phClusterBasisState t_f t_fp A (fun _ ↦ 0)
    · rw [← hAcard]; exact phHam_phClusterBasisState hL₁ hL₂ ht_f.ne' t_p t_fp μ_p U_p U_f J A
        (fun _ ↦ 0)
  · refine phHam_re_eq_implies_mem_phClusterBasisSpan hL₁ hL₂ ht_p ht_f ht_fp htop hUp hUf hJ μ_p
      N_e hnum ?_
    rw [heig, fockInner_smul_right, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  · have hle : phClusterBasisSpan (L₁ := L₁) (L₂ := L₂) t_f t_fp N_e ≤
        LinearMap.eqLocus (phHam t_p t_f t_fp μ_p (muFCritPh t_p t_f t_fp μ_p U_p U_f J)
          U_p U_f J)
          ((phGroundEnergy t_p t_f t_fp μ_p U_p U_f J L₁ L₂ N_e : ℂ) • LinearMap.id) := by
      rw [phClusterBasisSpan_def, Submodule.span_le]
      rintro φ ⟨A, r, rfl, _, rfl⟩
      exact phHam_phClusterBasisState hL₁ hL₂ ht_f.ne' t_p t_fp μ_p U_p U_f J A r
    exact hle hmem

/-- Above half filling of the lowest flat band (`|Λ_f| < N_e`), no nonzero `N_e`-particle state
can achieve `phGroundEnergy`. -/
theorem eq_zero_of_phHam_ground_lt {t_p t_f t_fp : ℝ}
    (ht_p : 0 < t_p) (ht_f : 0 < t_f) (ht_fp : 0 < t_fp) (htop : 3 * t_p * t_f < t_fp ^ 2)
    {U_p U_f J : ℝ} (hUp : 0 < U_p) (hUf : 0 < U_f) (hJ : 0 < J) (μ_p : ℝ)
    {N_e : ℕ} (hlt : Fintype.card (FCell L₁ L₂) < N_e) {ψ : FockSpace (OrbitalSite L₁ L₂)}
    (hnum : totalNumOp (OrbitalSite L₁ L₂) ψ = (N_e : ℂ) • ψ)
    (heq : phHam t_p t_f t_fp μ_p (muFCritPh t_p t_f t_fp μ_p U_p U_f J) U_p U_f J ψ =
      (phGroundEnergy t_p t_f t_fp μ_p U_p U_f J L₁ L₂ N_e : ℂ) • ψ) :
    ψ = 0 := by
  have hre : (fockInner ψ (phHam t_p t_f t_fp μ_p (muFCritPh t_p t_f t_fp μ_p U_p U_f J)
      U_p U_f J ψ)).re =
      phGroundEnergy t_p t_f t_fp μ_p U_p U_f J L₁ L₂ N_e * (fockInner ψ ψ).re := by
    rw [heq, fockInner_smul_right, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  have hdec := phHam_re_sub_ground_eq t_p t_f t_fp μ_p U_p U_f J N_e hnum
  have h1_nn := phSingleParticleHam_sub_flatBand_nonneg ht_p ht_f ht_fp htop μ_p U_p U_f J ψ
  have h2_nn := hubbardNormalHam_re_nonneg (L₁ := L₁) (L₂ := L₂) hUp.le hUf.le ψ
  have h3_nn := hundHam_re_nonneg (L₁ := L₁) (L₂ := L₂) hJ.le ψ
  have h1 : (fockInner ψ (phSingleParticleHam t_p t_f t_fp μ_p
      (muFCritPh t_p t_f t_fp μ_p U_p U_f J) U_p U_f J ψ -
      ((phFlatBandEnergy t_p t_f t_fp μ_p U_p J : ℝ) : ℂ) •
        totalNumOp (OrbitalSite L₁ L₂) ψ)).re = 0 := by linarith
  have h2 : (fockInner ψ (hubbardNormalHam U_p U_f ψ)).re = 0 := by linarith
  rw [hnum] at h1
  exact eq_zero_of_card_lt_of_fHubbard ht_fp.ne' N_e hlt
    (mem_flatBandFockSpan_of_phSingleParticleHam_re_eq_zero ht_p ht_f ht_fp htop μ_p U_p U_f J N_e
      ψ hnum h1)
    fun R ↦ annihilate_up_down_eq_zero_of_hubbardNormalHam_re_eq_zero hUp hUf h2 (.fSite R)

end TheoremOne

/-! ### Theorem 2: Ground-State Space of `H` (`Eq. (12)`) & Lattice Connectivity -/

section TheoremTwo

variable {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]

private lemma totalHam_re_eq_phHam (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    (t_p t_f t_fp μ_p μ_f U_p U_f J : ℝ) (ψ : FockSpace (OrbitalSite L₁ L₂)) :
    (fockInner ψ (totalHam t_p t_f t_fp μ_p μ_f U_p U_f J ψ)).re =
      (fockInner (phEquiv (OrbitalSite L₁ L₂) ψ)
        (phHam t_p t_f t_fp μ_p μ_f U_p U_f J (phEquiv (OrbitalSite L₁ L₂) ψ))).re +
      ((J - 4 * μ_p) * Fintype.card (PSite L₁ L₂) -
        2 * μ_f * Fintype.card (FCell L₁ L₂)) * (fockInner ψ ψ).re := by
  rw [← fockInner_phEquiv (OrbitalSite L₁ L₂) ψ (totalHam t_p t_f t_fp μ_p μ_f U_p U_f J ψ),
    phEquiv_apply_op, phConj_totalHam hL₁ hL₂, LinearMap.add_apply, LinearMap.smul_apply,
    one_apply_eq_self, fockInner_add_right, fockInner_smul_right, fockInner_phEquiv, add_re,
    mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]

/-- Variational lower bound for `totalHam` at `μ_f = muFCritPh` (`N_e ≤ 4 |Λ_p| + 2 |Λ_f|`). -/
theorem totalHam_re_ge (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) {t_p t_f t_fp : ℝ}
    (ht_p : 0 < t_p) (ht_f : 0 < t_f) (ht_fp : 0 < t_fp) (htop : 3 * t_p * t_f < t_fp ^ 2)
    {U_p U_f J : ℝ} (hUp : 0 ≤ U_p) (hUf : 0 ≤ U_f) (hJ : 0 ≤ J) (μ_p : ℝ) {N_e : ℕ}
    (hNe : N_e ≤ 4 * Fintype.card (PSite L₁ L₂) + 2 * Fintype.card (FCell L₁ L₂))
    {ψ : FockSpace (OrbitalSite L₁ L₂)}
    (hnum : totalNumOp (OrbitalSite L₁ L₂) ψ = (N_e : ℂ) • ψ) :
    totalGroundEnergy t_p t_f t_fp μ_p U_p U_f J L₁ L₂ N_e * (fockInner ψ ψ).re ≤
      (fockInner ψ (totalHam t_p t_f t_fp μ_p (muFCritPh t_p t_f t_fp μ_p U_p U_f J)
        U_p U_f J ψ)).re := by
  have hcard : N_e ≤ 2 * Fintype.card (OrbitalSite L₁ L₂) := by
    rw [card_orbitalSite]; omega
  have hph_num : totalNumOp (OrbitalSite L₁ L₂) (phEquiv (OrbitalSite L₁ L₂) ψ) =
      ((4 * Fintype.card (PSite L₁ L₂) + 2 * Fintype.card (FCell L₁ L₂) - N_e : ℕ) : ℂ) •
        phEquiv (OrbitalSite L₁ L₂) ψ := by
    have h42 : 2 * Fintype.card (OrbitalSite L₁ L₂) =
        4 * Fintype.card (PSite L₁ L₂) + 2 * Fintype.card (FCell L₁ L₂) := by
      rw [card_orbitalSite]; ring
    rw [← h42]
    exact (totalNumOp_phEquiv_iff (OrbitalSite L₁ L₂) hcard ψ).mp hnum
  have hge := phHam_re_ge ht_p ht_f ht_fp htop hUp hUf hJ μ_p _ hph_num
  rw [fockInner_phEquiv] at hge
  rw [totalHam_re_eq_phHam hL₁ hL₂, totalGroundEnergy_def]
  linarith

/-- Every `clusterBasisState t_f t_fp A r` is an exact eigenstate of `totalHam` with eigenvalue
`totalGroundEnergy ... (4 |Λ_p| + 2 |Λ_f| - A.card)` (`2 ≤ L₁, L₂`, `t_f ≠ 0`). -/
theorem totalHam_clusterBasisState (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) {t_f : ℝ} (ht_f : t_f ≠ 0)
    (t_p t_fp μ_p U_p U_f J : ℝ) (A : Finset (FCell L₁ L₂))
    (r : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent → ℕ) :
    totalHam t_p t_f t_fp μ_p (muFCritPh t_p t_f t_fp μ_p U_p U_f J) U_p U_f J
        (clusterBasisState t_f t_fp A r) =
      (totalGroundEnergy t_p t_f t_fp μ_p U_p U_f J L₁ L₂
          (4 * Fintype.card (PSite L₁ L₂) + 2 * Fintype.card (FCell L₁ L₂) - A.card) : ℂ) •
        clusterBasisState t_f t_fp A r := by
  have hle : A.card ≤ 4 * Fintype.card (PSite L₁ L₂) + 2 * Fintype.card (FCell L₁ L₂) := by
    have := Finset.card_le_univ A; omega
  have hsub : 4 * Fintype.card (PSite L₁ L₂) + 2 * Fintype.card (FCell L₁ L₂) -
      (4 * Fintype.card (PSite L₁ L₂) + 2 * Fintype.card (FCell L₁ L₂) - A.card) = A.card := by
    omega
  obtain ⟨ε, hε⟩ := phEquiv_involutive_up_to_sign (OrbitalSite L₁ L₂)
  apply (phEquiv (OrbitalSite L₁ L₂)).injective
  rw [phEquiv_apply_op, phConj_totalHam hL₁ hL₂, ← phEquiv_phClusterBasisState, map_smul, hε,
    LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, map_smul,
    phHam_phClusterBasisState hL₁ hL₂ ht_f t_p t_fp μ_p U_p U_f J A r, smul_smul, smul_smul,
    smul_smul, mul_comm (ε : ℂ), ← add_smul, totalGroundEnergy_def, hsub]
  congr 1; push_cast; ring

/-- **Theorem 2 (`Eq. (12)`)**: Under `t_{fp}^2 > 3 t_p t_f`, `t_p, t_f, t_fp > 0`,
`U_p, U_f, J > 0`, `μ_f = muFCritPh`, `2 ≤ L₁, L₂`, and
`4 |Λ_p| + |Λ_f| ≤ N_e ≤ 4 |Λ_p| + 2 |Λ_f|`, the ground-state energy `totalGroundEnergy` is
attained by a nonzero `N_e`-particle state and an `N_e`-particle state `ψ` achieves
`totalGroundEnergy` iff `ψ ∈ clusterBasisSpan t_f t_fp (4 |Λ_p| + 2 |Λ_f| - N_e)`. -/
theorem totalHam_groundSpace_iff (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) {t_p t_f t_fp : ℝ}
    (ht_p : 0 < t_p) (ht_f : 0 < t_f) (ht_fp : 0 < t_fp) (htop : 3 * t_p * t_f < t_fp ^ 2)
    {U_p U_f J : ℝ} (hUp : 0 < U_p) (hUf : 0 < U_f) (hJ : 0 < J) (μ_p : ℝ) {N_e : ℕ}
    (hNe_lo : 4 * Fintype.card (PSite L₁ L₂) + Fintype.card (FCell L₁ L₂) ≤ N_e)
    (hNe_hi : N_e ≤ 4 * Fintype.card (PSite L₁ L₂) + 2 * Fintype.card (FCell L₁ L₂)) :
    (∃ φ : FockSpace (OrbitalSite L₁ L₂), φ ≠ 0 ∧
      totalNumOp (OrbitalSite L₁ L₂) φ = (N_e : ℂ) • φ ∧
      totalHam t_p t_f t_fp μ_p (muFCritPh t_p t_f t_fp μ_p U_p U_f J) U_p U_f J φ =
        (totalGroundEnergy t_p t_f t_fp μ_p U_p U_f J L₁ L₂ N_e : ℂ) • φ) ∧
    ∀ {ψ : FockSpace (OrbitalSite L₁ L₂)},
      totalNumOp (OrbitalSite L₁ L₂) ψ = (N_e : ℂ) • ψ →
      (totalHam t_p t_f t_fp μ_p (muFCritPh t_p t_f t_fp μ_p U_p U_f J) U_p U_f J ψ =
          (totalGroundEnergy t_p t_f t_fp μ_p U_p U_f J L₁ L₂ N_e : ℂ) • ψ ↔
        ψ ∈ clusterBasisSpan t_f t_fp
          (4 * Fintype.card (PSite L₁ L₂) + 2 * Fintype.card (FCell L₁ L₂) - N_e)) := by
  let N_h := 4 * Fintype.card (PSite L₁ L₂) + 2 * Fintype.card (FCell L₁ L₂) - N_e
  have hNh : N_h ≤ Fintype.card (FCell L₁ L₂) := by omega
  have hNe_back : 4 * Fintype.card (PSite L₁ L₂) + 2 * Fintype.card (FCell L₁ L₂) - N_h = N_e := by
    omega
  constructor
  · have hleU : N_h ≤ (Finset.univ : Finset (FCell L₁ L₂)).card := by simpa using hNh
    obtain ⟨A, _, hAcard⟩ := Finset.exists_subset_card_eq hleU
    refine ⟨clusterBasisState t_f t_fp A (fun _ ↦ 0),
      clusterBasisState_ne_zero ht_fp.ne' A (fun _ ↦ Nat.zero_le _), ?_, ?_⟩
    · rw [totalNumOp_clusterBasisState, hAcard, hNe_back]
    · rw [totalHam_clusterBasisState hL₁ hL₂ ht_f.ne', hAcard, hNe_back]
  · intro ψ hnum
    have h42 : 2 * Fintype.card (OrbitalSite L₁ L₂) =
        4 * Fintype.card (PSite L₁ L₂) + 2 * Fintype.card (FCell L₁ L₂) := by
      rw [card_orbitalSite]; ring
    have hcard : N_e ≤ 2 * Fintype.card (OrbitalSite L₁ L₂) := by omega
    have hph_num : totalNumOp (OrbitalSite L₁ L₂) (phEquiv (OrbitalSite L₁ L₂) ψ) =
        (N_h : ℂ) • phEquiv (OrbitalSite L₁ L₂) ψ := by
      have ht := (totalNumOp_phEquiv_iff (OrbitalSite L₁ L₂) hcard ψ).mp hnum
      simpa [N_h, h42] using ht
    obtain ⟨ε, hε⟩ := phEquiv_involutive_up_to_sign (OrbitalSite L₁ L₂)
    have hε2 : (ε : ℂ) * (ε : ℂ) = 1 := by
      calc (ε : ℂ) * (ε : ℂ) = (((ε ^ 2 : ℤˣ) : ℤ) : ℂ) := by push_cast; ring
        _ = 1 := by rw [Int.units_sq]; simp
    have hph_iff :
        totalHam t_p t_f t_fp μ_p (muFCritPh t_p t_f t_fp μ_p U_p U_f J) U_p U_f J ψ =
            (totalGroundEnergy t_p t_f t_fp μ_p U_p U_f J L₁ L₂ N_e : ℂ) • ψ ↔
          phHam t_p t_f t_fp μ_p (muFCritPh t_p t_f t_fp μ_p U_p U_f J) U_p U_f J
              (phEquiv (OrbitalSite L₁ L₂) ψ) =
            (phGroundEnergy t_p t_f t_fp μ_p U_p U_f J L₁ L₂ N_h : ℂ) •
              phEquiv (OrbitalSite L₁ L₂) ψ := by
      constructor <;> intro h
      · have hp := congrArg (phEquiv (OrbitalSite L₁ L₂)) h
        rw [phEquiv_apply_op, phConj_totalHam hL₁ hL₂, LinearMap.add_apply, LinearMap.smul_apply,
          one_apply_eq_self, map_smul, totalGroundEnergy_def] at hp
        ext s
        have hs := congrFun hp s
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hs ⊢
        change _ = (phGroundEnergy t_p t_f t_fp μ_p U_p U_f J L₁ L₂ N_h : ℂ) *
          phEquiv (OrbitalSite L₁ L₂) ψ s
        push_cast at hs ⊢; linear_combination hs
      · apply (phEquiv (OrbitalSite L₁ L₂)).injective
        rw [phEquiv_apply_op, phConj_totalHam hL₁ hL₂, LinearMap.add_apply, LinearMap.smul_apply,
          one_apply_eq_self, h, map_smul, ← add_smul, totalGroundEnergy_def]
        congr 1; push_cast; ring
    have hmem_iff : phEquiv (OrbitalSite L₁ L₂) ψ ∈ phClusterBasisSpan t_f t_fp N_h ↔
        ψ ∈ clusterBasisSpan t_f t_fp N_h := by
      constructor
      · intro hmem
        have hle : phClusterBasisSpan (L₁ := L₁) (L₂ := L₂) t_f t_fp N_h ≤
            (clusterBasisSpan t_f t_fp N_h).comap (phEquiv (OrbitalSite L₁ L₂)).toLinearMap := by
          rw [phClusterBasisSpan_def, Submodule.span_le]
          rintro φ ⟨A, r, hAcard, hr, rfl⟩
          change phEquiv (OrbitalSite L₁ L₂) (phClusterBasisState t_f t_fp A r) ∈
            clusterBasisSpan t_f t_fp N_h
          rw [phEquiv_phClusterBasisState]
          exact hAcard ▸ clusterBasisState_mem_clusterBasisSpan t_f t_fp A hr
        have hεψ : (ε : ℂ) • ψ ∈ clusterBasisSpan t_f t_fp N_h := by
          simpa [← hε ψ] using hle hmem
        have hψ' := Submodule.smul_mem (clusterBasisSpan t_f t_fp N_h) (ε : ℂ) hεψ
        simpa [smul_smul, hε2] using hψ'
      · intro hmem
        have hle : clusterBasisSpan (L₁ := L₁) (L₂ := L₂) t_f t_fp N_h ≤
            (phClusterBasisSpan t_f t_fp N_h).comap (phEquiv (OrbitalSite L₁ L₂)).toLinearMap := by
          rw [clusterBasisSpan_def, Submodule.span_le]
          rintro φ ⟨A, r, hAcard, hr, rfl⟩
          change phEquiv (OrbitalSite L₁ L₂) (clusterBasisState t_f t_fp A r) ∈
            phClusterBasisSpan t_f t_fp N_h
          rw [← phEquiv_phClusterBasisState, hε]
          exact Submodule.smul_mem _ (ε : ℂ)
            (hAcard ▸ phClusterBasisState_mem_phClusterBasisSpan _ _ A hr)
        exact hle hmem
    have hph_gs :=
      (phHam_groundSpace_iff hL₁ hL₂ ht_p ht_f ht_fp htop hUp hUf hJ μ_p hNh).2 hph_num
    exact hph_iff.trans (hph_gs.trans hmem_iff)

/-- On every periodic torus `L₁ × L₂` with `2 ≤ L₁` and `2 ≤ L₂`, the triangular overlap graph
`overlapGraph L₁ L₂` is connected. -/
theorem overlapGraph_connected (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) :
    (overlapGraph L₁ L₂).Connected := by
  have : Nonempty (FCell L₁ L₂) := ⟨(0, 0)⟩
  refine ⟨fun R₁ R₂ ↦ ?_⟩
  suffices h0 : ∀ R : FCell L₁ L₂, (overlapGraph L₁ L₂).Reachable (0, 0) R from
    (h0 R₁).symm.trans (h0 R₂)
  rintro ⟨x, y⟩
  have hx_steps : ∀ k : ℕ,
      (overlapGraph L₁ L₂).Reachable ((0 : ZMod L₁), (0 : ZMod L₂)) (k, 0) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      refine ih.trans (SimpleGraph.Adj.reachable ?_)
      have h := overlapGraph_adj_fNeighbor hL₁ hL₂ ((k : ZMod L₁), (0 : ZMod L₂)) 0
      simpa [fNeighbor_zero, Nat.cast_add, Nat.cast_one] using h
  have hy_steps : ∀ (x₀ : ZMod L₁) (k : ℕ),
      (overlapGraph L₁ L₂).Reachable (x₀, (0 : ZMod L₂)) (x₀, k) := by
    intro x₀ k; induction k with
    | zero => simp
    | succ k ih =>
      refine ih.trans (SimpleGraph.Adj.reachable ?_)
      have h := overlapGraph_adj_fNeighbor hL₁ hL₂ (x₀, (k : ZMod L₂)) 1
      simpa [fNeighbor_one, Nat.cast_add, Nat.cast_one] using h
  have hx := hx_steps x.val
  have hy := hy_steps x y.val
  rw [ZMod.natCast_zmod_val x] at hx
  rw [ZMod.natCast_zmod_val y] at hy
  exact hx.trans hy

end TheoremTwo

end

end Papers.arxiv_2011_10554
