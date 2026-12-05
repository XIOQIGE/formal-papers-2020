module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Krumm, Philipp A. Hoehn, Markus P.
   Mueller, "Quantum reference frame transformations as symmetries and the paradox of the third
   particle", Quantum 5, 530 (2021) (accepted 2021-06-18; arXiv:2011.01951, updated 2021-08-21),
   https://arxiv.org/abs/2011.01951, DOI: https://doi.org/10.22331/q-2021-08-27-530. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2011_01951.AlignableAndQRF

/-!
# Characterization, Maximal Dimension, and Projection of Alignable States

This module formalizes Section 3.6 of `arXiv:2011.01951` (*Quantum* 5, 530 (2021))
(`qrf.tex:731-771`):
the sector-sum characterization of alignable states (`lem_align`), the maximal-dimension theorem
for subspaces of alignable states (`alignSubspace`, `finrank_le_of_forall_isAlignable`), and the
invariant projection and tomographic completeness of $\mathcal{A}_{\mathrm{phys}}$ on alignable
states (`LemProjection`).

## Main declarations

* `Papers.arxiv_2011_01951.isAlignable_iff_exists_sector_sum`,
  `Papers.arxiv_2011_01951.pureSymEquiv_iff_exists_phase_of_sector_sum`: Lemma 21 (`lem_align`).
* `Papers.arxiv_2011_01951.alignSubspace`, `Papers.arxiv_2011_01951.alignSubspaceEquiv`,
  `Papers.arxiv_2011_01951.forall_isAlignable_alignSubspace`,
  `Papers.arxiv_2011_01951.finrank_alignSubspace`,
  `Papers.arxiv_2011_01951.finrank_le_of_forall_isAlignable`: maximal alignable subspace
  dimension $|\mathcal{G}|^{N-1}$ (`qrf.tex:749-750`).
* `Papers.arxiv_2011_01951.toEuclideanLin_physProj_sector_sum`,
  `Papers.arxiv_2011_01951.invTwirlSym_ketBra_sector_sum`,
  `Papers.arxiv_2011_01951.trace_ketBra_mul_of_isAlignable`,
  `Papers.arxiv_2011_01951.pureSymEquiv_iff_obsEquiv_of_isAlignable`,
  `Papers.arxiv_2011_01951.pureSymEquiv_iff_forall_physSubalgebra_of_isAlignable`:
  Lemma 22 (`LemProjection`).

## Source correspondence

* `arXiv:2011.01951` (*Quantum* 5, 530 (2021)) (`qrf.tex:731-771`): `lem_align`, maximal alignable
  subspace
  dimension (`qrf.tex:749-750`), and `LemProjection`.
-/

public section

namespace Papers.arxiv_2011_01951

open scoped InnerProductSpace Matrix ComplexOrder

/-! ### Private helpers -/

private theorem inv_sqrt_mul_star_inv_sqrt (G : Type*) [Fintype G] :
    (Real.sqrt (Fintype.card G) : ℂ)⁻¹ * star (Real.sqrt (Fintype.card G) : ℂ)⁻¹ =
      (Fintype.card G : ℂ)⁻¹ := by
  have hreal : star (Real.sqrt (Fintype.card G) : ℂ)⁻¹ =
      (Real.sqrt (Fintype.card G) : ℂ)⁻¹ := by simp
  rw [hreal, ← mul_inv]
  congr 1; norm_cast; exact Real.mul_self_sqrt (Nat.cast_nonneg _)

private theorem charState_apply_configOfRel {G : Type*} [CommGroup G] [Fintype G]
    {N : ℕ} [NeZero N] (h : Fin (N - 1) → G) (χ : MulChar G ℂ) (g : G) :
    charState h χ (configOfRel g h) = ((Real.sqrt (Fintype.card G) : ℂ)⁻¹) * χ g⁻¹ := by
  rw [← inner_configKet_left, charState_def, inner_smul_right, inner_sum,
    Finset.sum_eq_single g]
  · rw [inner_smul_right, inner_configKet_self, mul_one]
  · intro g' _ hg'
    have hne : configOfRel g h ≠ configOfRel g' h := fun hc ↦
      hg' ((configOfRel_eq_iff.mp hc).1.symm)
    rw [inner_smul_right, inner_configKet_of_ne hne, mul_zero]
  · simp

private theorem pureSymEquiv_refl {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (ψ : SystemSpace G N) : PureSymEquiv ψ ψ := by
  rw [pureSymEquiv_def]
  have h1 : IsGSystemSymmetry (1 : SystemMat G N) := by
    rw [← globalTransMat_one G N]; exact isGSystemSymmetry_globalTransMat 1
  refine ⟨1, ?_, by simp⟩
  rw [isPhaseSymmetry_def]
  exact ⟨1, h1, 0, by simp⟩

private theorem pureSymEquiv_symm {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] {ψ₁ ψ₂ : SystemSpace G N} (h : PureSymEquiv ψ₁ ψ₂) :
    PureSymEquiv ψ₂ ψ₁ := by
  rw [pureSymEquiv_def] at h ⊢
  rcases h with ⟨U, hU, rfl⟩
  rw [isPhaseSymmetry_def] at hU
  rcases hU with ⟨V, hV, θ, rfl⟩
  refine ⟨Complex.exp ((-θ : ℂ) * Complex.I) • Vᴴ, ?_, ?_⟩
  · rw [isPhaseSymmetry_def]
    exact ⟨Vᴴ, isGSystemSymmetry_conjTranspose hV, -θ, by simp⟩
  · have hunit : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp ((isGSystemSymmetry_def V).mp hV).1
    simp only [map_smul, LinearMap.smul_apply, smul_smul, ← Complex.exp_add,
      ← toEuclideanLin_mul_apply, hunit, toEuclideanLin_one]
    have hexp : ((θ : ℂ) * Complex.I + (-θ : ℂ) * Complex.I) = 0 := by ring
    rw [hexp, Complex.exp_zero, one_smul]

private theorem pureSymEquiv_trans {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] {ψ₁ ψ₂ ψ₃ : SystemSpace G N}
    (h₁₂ : PureSymEquiv ψ₁ ψ₂) (h₂₃ : PureSymEquiv ψ₂ ψ₃) :
    PureSymEquiv ψ₁ ψ₃ := by
  rw [pureSymEquiv_def] at h₁₂ h₂₃ ⊢
  rcases h₁₂ with ⟨U₁, hU₁, rfl⟩
  rcases h₂₃ with ⟨U₂, hU₂, rfl⟩
  rw [isPhaseSymmetry_def] at hU₁ hU₂
  rcases hU₁ with ⟨V₁, hV₁, θ₁, rfl⟩
  rcases hU₂ with ⟨V₂, hV₂, θ₂, rfl⟩
  obtain ⟨f₁, rfl⟩ := isGSystemSymmetry_iff_exists_condTransMat.mp hV₁
  obtain ⟨f₂, rfl⟩ := isGSystemSymmetry_iff_exists_condTransMat.mp hV₂
  refine ⟨Complex.exp (((θ₂ + θ₁ : ℝ) : ℂ) * Complex.I) • condTransMat (f₂ * f₁), ?_, ?_⟩
  · rw [isPhaseSymmetry_def]
    exact ⟨condTransMat (f₂ * f₁), isGSystemSymmetry_condTransMat _, θ₂ + θ₁, rfl⟩
  · simp only [map_smul, LinearMap.smul_apply, smul_smul, ← Complex.exp_add, condTransMat_mul,
      toEuclideanLin_mul_apply]
    push_cast; ring_nf

private theorem ketBra_charState_mem_physSubalgebra {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} (h j : Fin (N - 1) → G) :
    ketBra (charState (N := N) h 1) (charState (N := N) j 1) ∈ physSubalgebra G N := by
  rw [mem_physSubalgebra_iff]
  refine ⟨fun ξ ↦ ?_, fun ξ hξ ↦ ?_⟩
  · rw [toEuclideanLin_ketBra]; exact Submodule.smul_mem _ _ (charState_mem_physSubspace h)
  · rw [toEuclideanLin_ketBra,
      (Submodule.mem_orthogonal _ _).mp hξ _ (charState_mem_physSubspace j), zero_smul]

private theorem ketBra_sum_distrib {ι κ : Type*} (s : Finset ι) (f : ι → EuclideanSpace ℂ κ) :
    ketBra (∑ h ∈ s, f h) (∑ j ∈ s, f j) = ∑ h ∈ s, ∑ j ∈ s, ketBra (f h) (f j) := by
  classical
  have hL : ∀ v : EuclideanSpace ℂ κ, ketBra (∑ h ∈ s, f h) v = ∑ h ∈ s, ketBra (f h) v := by
    intro v; induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih => simp only [Finset.sum_cons, ketBra_add_left, ih]
  have hR : ∀ u : EuclideanSpace ℂ κ, ketBra u (∑ j ∈ s, f j) = ∑ j ∈ s, ketBra u (f j) := by
    intro u; clear hL; induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih => simp only [Finset.sum_cons, ketBra_add_right, ih]
  rw [hL]; exact Finset.sum_congr rfl fun h _ ↦ hR (f h)

/-! ### Characterization of alignable states (`lem_align`) and maximal dimension -/

/-- A state is alignable if and only if it has at most one basis configuration per relative
sector $\mathcal{H}_{\mathbf{h}}$. -/
theorem isAlignable_iff_exists_sector_sum {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] {ψ : SystemSpace G N} :
    IsAlignable ψ ↔
      ∃ (g : (Fin (N - 1) → G) → G) (α : (Fin (N - 1) → G) → ℂ),
        ψ = ∑ h : Fin (N - 1) → G, α h • configKet (configOfRel (g h) h) := by
  refine ⟨fun hψ ↦ ?_, fun ⟨g, α, hψ⟩ ↦ ?_⟩
  · rcases (isParticleAlignable_def 0 ψ).mp (isAlignable_iff_forall_isParticleAlignable.mp hψ 0)
      with ⟨φ, hpe⟩
    obtain ⟨U, hU, hUeq⟩ := (pureSymEquiv_def _ _).mp (pureSymEquiv_symm hpe)
    rw [isPhaseSymmetry_def] at hU
    rcases hU with ⟨V, hV, θ, rfl⟩
    obtain ⟨f, rfl⟩ := isGSystemSymmetry_iff_exists_condTransMat.mp hV
    refine ⟨f, fun h ↦ Complex.exp ((θ : ℂ) * Complex.I) * φ h, ?_⟩
    rw [hUeq, alignKet_def, map_smul, LinearMap.smul_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [map_smul, insertConfig_zero_one, toEuclideanLin_condTransMat_configOfRel, mul_one,
      smul_smul]
  · rw [isAlignable_def]
    refine ⟨0, (isParticleAlignable_def 0 ψ).mpr ⟨∑ h, α h • configKet h, pureSymEquiv_symm ?_⟩⟩
    rw [pureSymEquiv_def]
    refine ⟨condTransMat g, ?_, ?_⟩
    · rw [isPhaseSymmetry_def]; exact ⟨condTransMat g, isGSystemSymmetry_condTransMat g, 0, by simp⟩
    · rw [hψ, alignKet_def, map_sum]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      have hφh : (∑ k : Fin (N - 1) → G, α k • configKet k) h = α h := by
        rw [← inner_configKet_left, inner_sum, Finset.sum_eq_single h]
        · rw [inner_smul_right, inner_configKet_self, mul_one]
        · intro j _ hj; rw [inner_smul_right, inner_configKet_of_ne hj.symm, mul_zero]
        · simp
      rw [hφh, map_smul, insertConfig_zero_one, toEuclideanLin_condTransMat_configOfRel, mul_one]

/-- Two alignable states in sector-sum form are pure-symmetry equivalent if and only if their
sector amplitudes agree up to a uniform global phase. -/
theorem pureSymEquiv_iff_exists_phase_of_sector_sum {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} [NeZero N] {ψ ψ' : SystemSpace G N}
    {g g' : (Fin (N - 1) → G) → G} {α α' : (Fin (N - 1) → G) → ℂ}
    (hψ : ψ = ∑ h : Fin (N - 1) → G, α h • configKet (configOfRel (g h) h))
    (hψ' : ψ' = ∑ h : Fin (N - 1) → G, α' h • configKet (configOfRel (g' h) h)) :
    PureSymEquiv ψ ψ' ↔ ∃ θ : ℝ, ∀ h : Fin (N - 1) → G,
      α h = Complex.exp (θ * Complex.I) * α' h := by
  have hcoeff : ∀ (c : (Fin (N - 1) → G) → ℂ) (h : Fin (N - 1) → G),
      (∑ k : Fin (N - 1) → G, c k • configKet k) h = c h := fun c h ↦ by
    rw [← inner_configKet_left, inner_sum, Finset.sum_eq_single h]
    · rw [inner_smul_right, inner_configKet_self, mul_one]
    · intro k _ hk; rw [inner_smul_right, inner_configKet_of_ne hk.symm, mul_zero]
    · simp
  have hpe_mk : ∀ (φψ : SystemSpace G N) (g₀ : (Fin (N - 1) → G) → G)
      (α₀ : (Fin (N - 1) → G) → ℂ),
      φψ = ∑ h : Fin (N - 1) → G, α₀ h • configKet (configOfRel (g₀ h) h) →
      PureSymEquiv φψ (alignKet 0 (∑ h, α₀ h • configKet h)) := fun φψ g₀ α₀ hφψ ↦ by
    rw [pureSymEquiv_def]
    refine ⟨condTransMat g₀⁻¹, ?_, ?_⟩
    · rw [isPhaseSymmetry_def]
      exact ⟨condTransMat g₀⁻¹, isGSystemSymmetry_condTransMat _, 0, by simp⟩
    · rw [hφψ, alignKet_def, map_sum]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [map_smul, toEuclideanLin_condTransMat_configOfRel, Pi.inv_apply, inv_mul_cancel,
        insertConfig_zero_one, hcoeff α₀ h]
  refine ⟨fun h12 ↦ ?_, fun ⟨θ, hθ⟩ ↦ ?_⟩
  · have h2 := pureSymEquiv_trans h12 (hpe_mk ψ' g' α' hψ')
    obtain ⟨θ, hθ⟩ := exists_phase_eq_of_pureSymEquiv_alignKet h2 (hpe_mk ψ g α hψ)
    refine ⟨θ, fun h ↦ ?_⟩
    simpa [hcoeff, smul_eq_mul] using congrArg (fun v : SystemSpace G (N - 1) ↦ v h) hθ
  · rw [pureSymEquiv_def]
    refine ⟨Complex.exp ((-θ : ℂ) * Complex.I) • condTransMat (g' * g⁻¹), ?_, ?_⟩
    · rw [isPhaseSymmetry_def]
      exact ⟨condTransMat (g' * g⁻¹), isGSystemSymmetry_condTransMat _, -θ, by simp⟩
    · rw [map_smul, LinearMap.smul_apply, hψ, hψ', map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [map_smul, toEuclideanLin_condTransMat_configOfRel, Pi.mul_apply, Pi.inv_apply,
        mul_assoc, inv_mul_cancel, mul_one, smul_smul, hθ h, ← mul_assoc, ← Complex.exp_add]
      have hz : ((-θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I) = 0 := by ring
      rw [hz, Complex.exp_zero, one_mul]

/-- Coherent projection $\Pi_{\mathrm{phys}} |\psi\rangle$ of an alignable state in sector-sum
form. -/
theorem toEuclideanLin_physProj_sector_sum {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] {ψ : SystemSpace G N}
    {g : (Fin (N - 1) → G) → G} {α : (Fin (N - 1) → G) → ℂ}
    (hψ : ψ = ∑ h : Fin (N - 1) → G, α h • configKet (configOfRel (g h) h)) :
    Matrix.toEuclideanLin (physProj G N) ψ =
      ((Real.sqrt (Fintype.card G) : ℂ)⁻¹) • ∑ h : Fin (N - 1) → G, α h • charState h 1 := by
  rw [hψ, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [map_smul, ← physAvgGlobal_eq_physProj, toEuclideanLin_physAvgGlobal_configOfRel, smul_comm]

private noncomputable def alignKetLin (G : Type*) [One G] [Fintype G] (N : ℕ) (i : Fin N) :
    SystemSpace G (N - 1) →ₗ[ℂ] SystemSpace G N where
  toFun := alignKet i
  map_add' φ₁ φ₂ := by simp only [alignKet_def, PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c φ := by
    simp only [alignKet_def, PiLp.smul_apply, smul_eq_mul, ← smul_smul, Finset.smul_sum,
      RingHom.id_apply]

/-- The $i$-aligned subspace
$\{ |e\rangle_i \otimes |\varphi\rangle_{\bar i} \mid |\varphi\rangle_{\bar i} \in
\mathcal{H}^{\otimes (N-1)} \} \subseteq \mathcal{H}^{\otimes N}$. -/
noncomputable def alignSubspace (G : Type*) [One G] [Fintype G] (N : ℕ) (i : Fin N) :
    Submodule ℂ (SystemSpace G N) :=
  LinearMap.range (alignKetLin G N i)

@[simp]
theorem mem_alignSubspace_iff {G : Type*} [One G] [Fintype G] {N : ℕ} {i : Fin N}
    {ψ : SystemSpace G N} :
    ψ ∈ alignSubspace G N i ↔ ∃ φ : SystemSpace G (N - 1), alignKet i φ = ψ :=
  LinearMap.mem_range

theorem alignKet_mem_alignSubspace {G : Type*} [One G] [Fintype G] {N : ℕ}
    (i : Fin N) (φ : SystemSpace G (N - 1)) :
    alignKet i φ ∈ alignSubspace G N i :=
  mem_alignSubspace_iff.mpr ⟨φ, rfl⟩

/-- Linear isomorphism $\mathcal{H}^{\otimes (N-1)} \simeqₗ[ℂ] \mathrm{alignSubspace}(i)$. -/
noncomputable def alignSubspaceEquiv (G : Type*) [One G] [Fintype G] (N : ℕ) (i : Fin N) :
    SystemSpace G (N - 1) ≃ₗ[ℂ] alignSubspace G N i where
  toFun φ := ⟨alignKet i φ, alignKet_mem_alignSubspace i φ⟩
  map_add' φ₁ φ₂ := Subtype.ext ((alignKetLin G N i).map_add φ₁ φ₂)
  map_smul' c φ := Subtype.ext ((alignKetLin G N i).map_smul c φ)
  invFun ψ := WithLp.toLp 2 (fun y ↦ ψ.1 (insertConfig i 1 y))
  left_inv φ := by
    classical
    ext y
    change (alignKet i φ) (insertConfig i 1 y) = φ y
    rw [alignKet_apply, insertConfig_self]
    simp only [↓reduceIte, removeConfig_insertConfig]
  right_inv ψ := by
    classical
    rcases mem_alignSubspace_iff.mp ψ.2 with ⟨φ, hφ⟩
    refine Subtype.ext ?_
    dsimp only
    rw [← hφ]
    exact congrArg (alignKet i) (by
      ext y
      change (alignKet i φ) (insertConfig i 1 y) = φ y
      rw [alignKet_apply, insertConfig_self]
      simp only [↓reduceIte, removeConfig_insertConfig])

@[simp]
theorem coe_alignSubspaceEquiv {G : Type*} [One G] [Fintype G] (N : ℕ) (i : Fin N)
    (φ : SystemSpace G (N - 1)) :
    (alignSubspaceEquiv G N i φ : SystemSpace G N) = alignKet i φ := by rfl

/-- Every vector in `alignSubspace G N i` is alignable. -/
theorem forall_isAlignable_alignSubspace {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} (i : Fin N) :
    ∀ ψ ∈ alignSubspace G N i, IsAlignable ψ := by
  have : NeZero N := ⟨Nat.ne_of_gt i.pos⟩
  intro ψ hψ
  rcases mem_alignSubspace_iff.mp hψ with ⟨φ, rfl⟩
  exact (isAlignable_def _).mpr ⟨i, (isParticleAlignable_def i _).mpr ⟨φ, pureSymEquiv_refl _⟩⟩

/-- Dimension of the $i$-aligned subspace: $|\mathcal{G}|^{N-1}$. -/
theorem finrank_alignSubspace (G : Type*) [One G] [Fintype G] (N : ℕ) (i : Fin N) :
    Module.finrank ℂ (alignSubspace G N i) = Fintype.card G ^ (N - 1) := by
  rw [← (alignSubspaceEquiv G N i).finrank_eq, finrank_euclideanSpace, Fintype.card_fun,
    Fintype.card_fin]

/-- Upper bound on the dimension of any subspace consisting purely of alignable states
(`qrf.tex:749-750`). -/
theorem finrank_le_of_forall_isAlignable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} {W : Submodule ℂ (SystemSpace G N)} (hW : ∀ ψ ∈ W, IsAlignable ψ) :
    Module.finrank ℂ W ≤ Fintype.card G ^ (N - 1) := by
  by_cases hN : N = 0
  · subst hN
    have hbot : W = ⊥ := eq_bot_iff.mpr fun ψ hψ ↦ by
      rcases (isAlignable_def ψ).mp (hW ψ hψ) with ⟨i, _⟩; exact Fin.elim0 i
    rw [hbot, finrank_bot]; exact Nat.zero_le _
  · have : NeZero N := ⟨hN⟩
    let L : W →ₗ[ℂ] physSubspace G N :=
      { toFun := fun ψ ↦
          ⟨Matrix.toEuclideanLin (physProj G N) ψ.1,
            (mem_physSubalgebra_iff.mp (physProj_mem_physSubalgebra G N)).1 ψ.1⟩
        map_add' := fun ψ₁ ψ₂ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun c ψ ↦ Subtype.ext (map_smul _ _ _) }
    have hL_inj : Function.Injective L := by
      rw [injective_iff_map_eq_zero]
      intro ψ hL0
      have hP0 : Matrix.toEuclideanLin (physProj G N) ψ.1 = 0 := congrArg Subtype.val hL0
      obtain ⟨g, α, hdecomp⟩ := isAlignable_iff_exists_sector_sum.mp (hW ψ.1 ψ.2)
      rw [toEuclideanLin_physProj_sector_sum hdecomp] at hP0
      have hsqrt : (Real.sqrt (Fintype.card G) : ℂ)⁻¹ ≠ 0 := by
        apply inv_ne_zero; norm_cast
        exact ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
      have hsum0 : (∑ h : Fin (N - 1) → G, α h • charState h 1) = 0 :=
        (smul_eq_zero.mp hP0).resolve_left hsqrt
      have hα0 : ∀ h : Fin (N - 1) → G, α h = 0 := fun h ↦ by
        have hi := congrArg (fun v : SystemSpace G N ↦ ⟪charState h 1, v⟫_ℂ) hsum0
        rw [inner_zero_right, inner_sum, Finset.sum_eq_single h] at hi
        · rwa [inner_smul_right, inner_charState_self, mul_one] at hi
        · intro j _ hj; rw [inner_smul_right, inner_charState_of_ne (Or.inl hj.symm), mul_zero]
        · simp
      refine Subtype.ext ?_
      rw [hdecomp]; exact Finset.sum_eq_zero fun h _ ↦ by rw [hα0 h, zero_smul]
    calc
      Module.finrank ℂ W ≤ Module.finrank ℂ (physSubspace G N) :=
        LinearMap.finrank_le_finrank_of_injective hL_inj
      _ = Fintype.card G ^ (N - 1) := finrank_physSubspace G N

/-! ### Projection of alignable states (`LemProjection`) -/

private theorem inner_charState_sector_sum {G : Type*} [CommGroup G] [Fintype G]
    {N : ℕ} [NeZero N] (g : (Fin (N - 1) → G) → G) (α : (Fin (N - 1) → G) → ℂ)
    (h : Fin (N - 1) → G) (χ : MulChar G ℂ) :
    ⟪charState h χ,
        ∑ j : Fin (N - 1) → G, α j • configKet (configOfRel (g j) j)⟫_ℂ =
      ((Real.sqrt (Fintype.card G) : ℂ)⁻¹) * star (χ (g h)⁻¹) * α h := by
  rw [inner_sum, Finset.sum_eq_single h]
  · rw [inner_smul_right, ← inner_conj_symm, inner_configKet_left, charState_apply_configOfRel,
      Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal]
    ring
  · intro j _ hj
    rw [inner_smul_right, ← inner_conj_symm, inner_configKet_left, ← inner_configKet_left,
      charState_def, inner_smul_right, inner_sum, Finset.sum_eq_zero]
    · simp
    · intro k _
      have hne : configOfRel (g j) j ≠ configOfRel k h := fun hc ↦
        hj (configOfRel_eq_iff.mp hc).2
      rw [inner_smul_right, inner_configKet_of_ne hne, mul_zero]
  · simp

private theorem physSuperop_ketBra_sector_sum {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} [NeZero N] {ψ : SystemSpace G N}
    {g : (Fin (N - 1) → G) → G} {α : (Fin (N - 1) → G) → ℂ}
    (hψ : ψ = ∑ h : Fin (N - 1) → G, α h • configKet (configOfRel (g h) h)) :
    physSuperop G N (ketBra ψ ψ) =
      ∑ h : Fin (N - 1) → G, ∑ j : Fin (N - 1) → G,
        ((α h * star (α j)) / (Fintype.card G : ℂ)) •
          ketBra (charState h 1) (charState j 1) := by
  rw [physSuperop_eq_physProj_conj, mul_ketBra, ketBra_mul, physProj_conjTranspose,
    toEuclideanLin_physProj_sector_sum hψ, ketBra_smul_left, ketBra_smul_right, smul_smul,
    inv_sqrt_mul_star_inv_sqrt, ketBra_sum_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ketBra_smul_left, ketBra_smul_right, smul_smul, smul_smul, div_eq_mul_inv]
  congr 1; ring

/-- Incoherent twirling projection $\Pi_{\mathrm{inv}}(|\psi\rangle\langle\psi|)$ of an
alignable state in sector-sum form. -/
theorem invTwirlSym_ketBra_sector_sum {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] {ψ : SystemSpace G N}
    {g : (Fin (N - 1) → G) → G} {α : (Fin (N - 1) → G) → ℂ}
    (hψ : ψ = ∑ h : Fin (N - 1) → G, α h • configKet (configOfRel (g h) h)) :
    invTwirlSym G N (ketBra ψ ψ) =
      ∑ h : Fin (N - 1) → G, ∑ j : Fin (N - 1) → G,
        ((α h * star (α j)) / (Fintype.card G : ℂ)) •
          ketBra (charState h 1) (charState j 1) +
      ∑ h : Fin (N - 1) → G,
        ((‖α h‖ ^ 2 : ℝ) / (Fintype.card G : ℂ)) • nonTrivSectorProj h := by
  classical
  rw [invTwirlSym_eq_decomp, physSuperop_ketBra_sector_sum hψ]
  congr 1
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [nonTrivSectorProj_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  rw [toEuclideanLin_ketBra, inner_smul_right, ← inner_conj_symm ψ (charState h χ),
    hψ, inner_charState_sector_sum]
  congr 1
  have hχu : star (χ (g h)⁻¹) * χ (g h)⁻¹ = 1 := by
    rw [MulChar.star_apply_complex, ← MulChar.mul_apply, inv_mul_cancel,
      MulChar.one_apply (Group.isUnit (g h)⁻¹)]
  have hnorm : star (α h) * α h = ((‖α h‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]; rfl
  rw [← Complex.star_def, star_mul, star_mul, star_star]
  calc
    star (α h) * (χ (g h)⁻¹ * star (Real.sqrt (Fintype.card G) : ℂ)⁻¹) *
        ((Real.sqrt (Fintype.card G) : ℂ)⁻¹ * star (χ (g h)⁻¹) * α h)
      = ((Real.sqrt (Fintype.card G) : ℂ)⁻¹ * star (Real.sqrt (Fintype.card G) : ℂ)⁻¹) *
          (star (χ (g h)⁻¹) * χ (g h)⁻¹) * (star (α h) * α h) := by ring
    _ = (Fintype.card G : ℂ)⁻¹ * 1 * ((‖α h‖ ^ 2 : ℝ) : ℂ) := by
          rw [inv_sqrt_mul_star_inv_sqrt, hχu, hnorm]
    _ = ((‖α h‖ ^ 2 : ℝ) / (Fintype.card G : ℂ)) := by
          rw [mul_one, div_eq_mul_inv, mul_comm]

/-- Subnormalized trace decomposition for any alignable state and invariant operator
$A \in \mathcal{A}_{\mathrm{inv}}$. -/
theorem trace_ketBra_mul_of_isAlignable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] {ψ : SystemSpace G N} (hψ : IsAlignable ψ)
    {A : SystemMat G N} (hA : A ∈ invSubalgebra G N) :
    (ketBra ψ ψ * A).trace =
      (physSuperop G N (ketBra ψ ψ) * A).trace +
        ∑ h : Fin (N - 1) → G,
          ⟪charState h 1,
            Matrix.toEuclideanLin (physSuperop G N (ketBra ψ ψ)) (charState h 1)⟫_ℂ *
            (nonTrivSectorProj h * A).trace := by
  obtain ⟨g, α, hdecomp⟩ := isAlignable_iff_exists_sector_sum.mp hψ
  have htr : (ketBra ψ ψ * A).trace = (invTwirlSym G N (ketBra ψ ψ) * A).trace := by
    rw [Matrix.trace_mul_comm (ketBra ψ ψ)]
    nth_rw 1 [← invTwirlSym_eq_self_iff.mpr hA]
    rw [trace_mul_hsAdjoint (invTwirlSym G N) invTwirlSym_conjTranspose,
      hsAdjoint_invTwirlSym, Matrix.trace_mul_comm]
  have hdiag : ∀ h : Fin (N - 1) → G,
      ⟪charState h 1,
        Matrix.toEuclideanLin (physSuperop G N (ketBra ψ ψ)) (charState h 1)⟫_ℂ =
        ((‖α h‖ ^ 2 : ℝ) / (Fintype.card G : ℂ)) := by
    intro h
    rw [physSuperop_ketBra_sector_sum hdecomp, map_sum, LinearMap.sum_apply, inner_sum,
      Finset.sum_eq_single h]
    · rw [map_sum, LinearMap.sum_apply, inner_sum, Finset.sum_eq_single h]
      · rw [map_smul, LinearMap.smul_apply, toEuclideanLin_ketBra, inner_charState_self,
          one_smul, inner_smul_right, inner_charState_self, mul_one,
          ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm (α h)]
        rfl
      · intro j _ hj
        rw [map_smul, LinearMap.smul_apply, toEuclideanLin_ketBra,
          inner_charState_of_ne (Or.inl hj), zero_smul, smul_zero, inner_zero_right]
      · simp
    · intro k _ hk
      rw [map_sum, LinearMap.sum_apply, inner_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [map_smul, LinearMap.smul_apply, toEuclideanLin_ketBra, inner_smul_right,
        inner_smul_right, inner_charState_of_ne (Or.inl hk.symm), mul_zero, mul_zero]
    · simp
  rw [htr, invTwirlSym_ketBra_sector_sum hdecomp, ← physSuperop_ketBra_sector_sum hdecomp,
    add_mul, Matrix.trace_add, Finset.sum_mul, Matrix.trace_sum]
  congr 1
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, hdiag h]

private theorem pureSymEquiv_of_forall_physSubalgebra {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} [NeZero N] {ψ ψ' : SystemSpace G N}
    (hψ : IsAlignable ψ) (hψ' : IsAlignable ψ')
    (hall : ∀ A ∈ physSubalgebra G N,
      ⟪ψ, Matrix.toEuclideanLin A ψ⟫_ℂ = ⟪ψ', Matrix.toEuclideanLin A ψ'⟫_ℂ) :
    PureSymEquiv ψ ψ' := by
  obtain ⟨g, α, hdecomp⟩ := isAlignable_iff_exists_sector_sum.mp hψ
  obtain ⟨g', α', hdecomp'⟩ := isAlignable_iff_exists_sector_sum.mp hψ'
  rw [pureSymEquiv_iff_exists_phase_of_sector_sum hdecomp hdecomp']
  have hprod : ∀ h j : Fin (N - 1) → G, α h * star (α j) = α' h * star (α' j) := by
    intro h j
    have heval : ∀ (φ : SystemSpace G N) (g₀ : (Fin (N - 1) → G) → G)
        (α₀ : (Fin (N - 1) → G) → ℂ),
        φ = ∑ k : Fin (N - 1) → G, α₀ k • configKet (configOfRel (g₀ k) k) →
        ⟪φ, Matrix.toEuclideanLin (ketBra (charState j 1) (charState h 1)) φ⟫_ℂ =
          (α₀ h * star (α₀ j)) / (Fintype.card G : ℂ) := by
      intro φ g₀ α₀ hφ
      rw [toEuclideanLin_ketBra, inner_smul_right, ← inner_conj_symm φ (charState j 1), hφ,
        inner_charState_sector_sum, inner_charState_sector_sum,
        MulChar.one_apply (Group.isUnit (g₀ h)⁻¹), MulChar.one_apply (Group.isUnit (g₀ j)⁻¹),
        star_one, mul_one, ← Complex.star_def, star_mul, div_eq_mul_inv,
        ← inv_sqrt_mul_star_inv_sqrt G]
      ring
    have heq := hall _ (ketBra_charState_mem_physSubalgebra j h)
    rw [heval ψ g α hdecomp, heval ψ' g' α' hdecomp'] at heq
    have hc := congrArg (· * (Fintype.card G : ℂ)) heq
    simpa [Nat.cast_ne_zero.mpr Fintype.card_ne_zero] using hc
  by_cases hall0 : ∀ h : Fin (N - 1) → G, α' h = 0
  · refine ⟨0, fun h ↦ ?_⟩
    have hh := hprod h h
    rw [hall0 h, zero_mul] at hh
    have hc : ((‖α h‖ ^ 2 : ℝ) : ℂ) = 0 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm]; exact hh
    have hnorm0 : ‖α h‖ ^ 2 = 0 := by exact_mod_cast hc
    simp [norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0), hall0 h]
  · push Not at hall0
    obtain ⟨j₀, hj₀⟩ := hall0
    have hnorm : ‖α j₀‖ = ‖α' j₀‖ := by
      have hc : ((‖α j₀‖ ^ 2 : ℝ) : ℂ) = ((‖α' j₀‖ ^ 2 : ℝ) : ℂ) := by
        simpa [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm] using
          hprod j₀ j₀
      have hr : ‖α j₀‖ ^ 2 = ‖α' j₀‖ ^ 2 := by exact_mod_cast hc
      nlinarith [norm_nonneg (α j₀), norm_nonneg (α' j₀)]
    let z : ℂ := α j₀ / α' j₀
    have hz_norm : ‖z‖ = 1 := by rw [norm_div, hnorm, div_self (norm_ne_zero_iff.mpr hj₀)]
    refine ⟨Complex.arg z, fun h ↦ ?_⟩
    rw [show Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z by
      simpa [hz_norm] using Complex.norm_mul_exp_arg_mul_I z]
    have hden : star (α j₀) * α j₀ = star (α' j₀) * α' j₀ := by
      simpa [mul_comm] using hprod j₀ j₀
    have hne0 : star (α' j₀) * α' j₀ ≠ 0 := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
      exact_mod_cast (Complex.normSq_pos.mpr hj₀).ne'
    have heq : α h * (star (α' j₀) * α' j₀) = (z * α' h) * (star (α' j₀) * α' j₀) := by
      calc
        α h * (star (α' j₀) * α' j₀) = α h * star (α j₀) * α j₀ := by rw [← hden]; ring
        _ = α' h * star (α' j₀) * α j₀ := congrArg (· * α j₀) (hprod h j₀)
        _ = (z * α' h) * (star (α' j₀) * α' j₀) := by simp only [z]; field_simp [hj₀]
    exact mul_right_cancel₀ hne0 heq

/-- For alignable states, pure-state symmetry equivalence coincides with observational
equivalence. -/
theorem pureSymEquiv_iff_obsEquiv_of_isAlignable {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} [NeZero N] {ψ ψ' : SystemSpace G N}
    (hψ : IsAlignable ψ) (hψ' : IsAlignable ψ') :
    PureSymEquiv ψ ψ' ↔ ObsEquiv (ketBra ψ ψ) (ketBra ψ' ψ') := by
  refine ⟨fun hpe ↦ ?_, fun hobs ↦ pureSymEquiv_of_forall_physSubalgebra hψ hψ' fun A hA ↦ ?_⟩
  · rcases (pureSymEquiv_def ψ ψ').mp hpe with ⟨U, hU, rfl⟩
    rw [isPhaseSymmetry_def] at hU
    rcases hU with ⟨V, hV, θ, rfl⟩
    refine SymEquiv.obsEquiv ((symEquiv_def _ _).mpr ⟨V, hV, ?_⟩)
    rw [conjAction_apply_eq, map_smul, LinearMap.smul_apply, ketBra_smul_left,
      ketBra_smul_right, smul_smul, mul_ketBra, ketBra_mul, Matrix.conjTranspose_conjTranspose]
    have hunit1 : Complex.exp ((θ : ℂ) * Complex.I) *
        star (Complex.exp ((θ : ℂ) * Complex.I)) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I, ← Complex.exp_add]
      have hz : ((θ : ℂ) * Complex.I + (θ : ℂ) * -Complex.I) = 0 := by ring
      rw [hz, Complex.exp_zero]
    rw [hunit1, one_smul]
  · rw [← trace_ketBra, ← mul_ketBra, ← trace_ketBra, ← mul_ketBra]
    exact (obsEquiv_iff_forall_invSubalgebra.mp hobs) A (physSubalgebra_le_invSubalgebra hA)

/-- Tomographic completeness of $\mathcal{A}_{\mathrm{phys}}$ on alignable states: two
alignable states are pure-symmetry equivalent if and only if they give identical expectation
values on all operators in $\mathcal{A}_{\mathrm{phys}}$. -/
theorem pureSymEquiv_iff_forall_physSubalgebra_of_isAlignable {G : Type*} [CommGroup G]
    [Fintype G] [DecidableEq G] {N : ℕ} [NeZero N] {ψ ψ' : SystemSpace G N}
    (hψ : IsAlignable ψ) (hψ' : IsAlignable ψ') :
    PureSymEquiv ψ ψ' ↔
      ∀ A ∈ physSubalgebra G N,
        ⟪ψ, Matrix.toEuclideanLin A ψ⟫_ℂ = ⟪ψ', Matrix.toEuclideanLin A ψ'⟫_ℂ := by
  classical
  refine ⟨fun hpe A hA ↦ ?_, fun hall ↦ ?_⟩
  · have hobs := (pureSymEquiv_iff_obsEquiv_of_isAlignable hψ hψ').mp hpe
    rw [← trace_ketBra, ← mul_ketBra, ← trace_ketBra, ← mul_ketBra]
    exact (obsEquiv_iff_forall_invSubalgebra.mp hobs) A (physSubalgebra_le_invSubalgebra hA)
  · rw [pureSymEquiv_iff_obsEquiv_of_isAlignable hψ hψ', obsEquiv_iff_forall_invSubalgebra]
    intro A hA
    rw [Matrix.trace_mul_comm A (ketBra ψ ψ), Matrix.trace_mul_comm A (ketBra ψ' ψ'),
      trace_ketBra_mul_of_isAlignable hψ hA, trace_ketBra_mul_of_isAlignable hψ' hA]
    have htr : ∀ φ : SystemSpace G N, (physSuperop G N (ketBra φ φ) * A).trace =
        ⟪φ, Matrix.toEuclideanLin (physSuperop G N A) φ⟫_ℂ := fun φ ↦ by
      rw [physSuperop_eq_physProj_conj, physSuperop_eq_physProj_conj]
      calc
        (physProj G N * ketBra φ φ * physProj G N * A).trace
          = ((physProj G N * ketBra φ φ) * (physProj G N * A)).trace := by simp [mul_assoc]
        _ = ((physProj G N * A) * (physProj G N * ketBra φ φ)).trace := Matrix.trace_mul_comm _ _
        _ = ((physProj G N * A * physProj G N) * ketBra φ φ).trace := by simp [mul_assoc]
        _ = ⟪φ, Matrix.toEuclideanLin (physProj G N * A * physProj G N) φ⟫_ℂ := by
          rw [mul_ketBra, trace_ketBra]
    have hdiag : ∀ (h : Fin (N - 1) → G) (φ : SystemSpace G N),
        ⟪charState h 1, Matrix.toEuclideanLin (physSuperop G N (ketBra φ φ)) (charState h 1)⟫_ℂ =
          ⟪φ, Matrix.toEuclideanLin (ketBra (charState h 1) (charState h 1)) φ⟫_ℂ := by
      intro h φ
      have hadj : LinearMap.adjoint (Matrix.toEuclideanLin (physProj G N)) =
          Matrix.toEuclideanLin (physProj G N) := by
        rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, physProj_conjTranspose]
      have hL : ⟪charState h 1, Matrix.toEuclideanLin (physProj G N) φ⟫_ℂ =
          ⟪charState h 1, φ⟫_ℂ := by
        rw [← LinearMap.adjoint_inner_left, hadj, toEuclideanLin_physProj_charState]; simp
      have hR : ⟪Matrix.toEuclideanLin (physProj G N) φ, charState h 1⟫_ℂ =
          ⟪φ, charState h 1⟫_ℂ := by
        rw [← LinearMap.adjoint_inner_right, hadj, toEuclideanLin_physProj_charState]; simp
      rw [physSuperop_eq_physProj_conj, mul_ketBra, ketBra_mul, physProj_conjTranspose,
        toEuclideanLin_ketBra, inner_smul_right, hL, hR, toEuclideanLin_ketBra, inner_smul_right,
        mul_comm]
    rw [htr ψ, htr ψ', hall _ (physSuperop_mem_physSubalgebra A)]
    congr 1
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [hdiag h ψ, hdiag h ψ', hall _ (ketBra_charState_mem_physSubalgebra h h)]

end Papers.arxiv_2011_01951
