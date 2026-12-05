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

public import Papers.arxiv_2011_01951.SymmetriesAndInvariants
import Mathlib.Tactic.FinCases

/-!
# Alignable States and Quantum Reference Frame Transformations

This module formalizes Sections 3.4--3.5 of `arXiv:2011.01951` (*Quantum* 5, 530 (2021))
(`qrf.tex:634-722`):
non-alignability of relational states $|\mathbf{h}; \mathbf{1}\rangle$, unique sector basis
vectors (`LemUniqueBasisVector`), uniqueness of particle-$i$ aligned state representations
(`LemUniqueness`), and quantum reference frame (QRF) transformations as conditional symmetries
(`lem_align1`) together with their Giacomini--Hamette decomposition and four-particle example.

## Main declarations

* `Papers.arxiv_2011_01951.not_isParticleAlignable_charState_one`,
  `Papers.arxiv_2011_01951.alignedSectorConfig`,
  `Papers.arxiv_2011_01951.existsUnique_configOfRel_eq_at`,
  `Papers.arxiv_2011_01951.alignSectorEquiv`: non-alignability of $|\mathbf{h}; \mathbf{1}\rangle$
  and Lemma 16 (`LemUniqueBasisVector`).
* `Papers.arxiv_2011_01951.exists_phase_eq_of_pureSymEquiv_alignKet`: Lemma 17
  (`LemUniqueness`).
* `Papers.arxiv_2011_01951.qrfShift`, `Papers.arxiv_2011_01951.qrfSymmetry`,
  `Papers.arxiv_2011_01951.qrfTransform`, `Papers.arxiv_2011_01951.refSwapEquiv`,
  `Papers.arxiv_2011_01951.controlledInvTrans`,
  `Papers.arxiv_2011_01951.qrfTransform_eq_refSwap_mul_controlledInvTrans`,
  `Papers.arxiv_2011_01951.toEuclideanLin_qrfTransform_four`: Theorem 18 (`lem_align1`) and
  its four-particle example.

## Source correspondence

* `arXiv:2011.01951` (*Quantum* 5, 530 (2021)) (`qrf.tex:634-722`): `LemUniqueBasisVector`,
  `LemUniqueness`,
  `lem_align1`, and the four-particle QRF transformation example.
-/

public section

namespace Papers.arxiv_2011_01951

open scoped InnerProductSpace Matrix ComplexOrder

/-! ### Private helpers -/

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

/-! ### Non-alignability of relational states and Lemma 16 (`LemUniqueBasisVector`) -/

/-- No relational basis state $|\mathbf{h}; \mathbf{1}\rangle$ is $i$-alignable when
$\mathcal{G}$ is nontrivial. -/
theorem not_isParticleAlignable_charState_one {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] [Nontrivial G] {N : ℕ} [NeZero N] (i : Fin N)
    (h : Fin (N - 1) → G) :
    ¬ IsParticleAlignable i (charState (N := N) h 1) := by
  rw [isParticleAlignable_def]
  rintro ⟨φ, hpe⟩
  rw [pureSymEquiv_def] at hpe
  rcases hpe with ⟨U, hU, heq⟩
  rw [isPhaseSymmetry_def] at hU
  rcases hU with ⟨V, hV, θ, rfl⟩
  have hfix : Matrix.toEuclideanLin V (charState h 1) = charState h 1 :=
    mem_physSubspace_iff_forall_symmetry.mp (charState_mem_physSubspace h) V hV
  rw [map_smul, LinearMap.smul_apply, hfix] at heq
  obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G)
  let x : Fin N → G := configOfRel ((relCoord h i)⁻¹ * g₀) h
  have hxi : x i = g₀ := by simp [x, ← mul_assoc]
  have hlhs : alignKet i φ x = 0 := by rw [alignKet_apply, hxi]; simp [hg₀]
  have hrhs : (Complex.exp ((θ : ℂ) * Complex.I) • charState (N := N) h 1) x =
      Complex.exp ((θ : ℂ) * Complex.I) * (Real.sqrt (Fintype.card G) : ℂ)⁻¹ := by
    rw [PiLp.smul_apply, smul_eq_mul, charState_apply_configOfRel,
      MulChar.one_apply (Group.isUnit ((relCoord h i)⁻¹ * g₀)⁻¹), mul_one]
  have h0 := congrArg (fun v : SystemSpace G N ↦ v x) heq
  rw [hlhs, hrhs] at h0
  have hsqrt : (Real.sqrt (Fintype.card G) : ℂ)⁻¹ ≠ 0 := by
    apply inv_ne_zero; norm_cast
    exact ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
  exact mul_ne_zero (Complex.exp_ne_zero _) hsqrt h0.symm

/-- No relational basis state $|\mathbf{h}; \mathbf{1}\rangle$ is alignable when
$\mathcal{G}$ is nontrivial. -/
theorem not_isAlignable_charState_one {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] [Nontrivial G] {N : ℕ} [NeZero N] (h : Fin (N - 1) → G) :
    ¬ IsAlignable (charState (N := N) h 1) := by
  rw [isAlignable_def]
  rintro ⟨i, hi⟩
  exact not_isParticleAlignable_charState_one i h hi

/-- The unique configuration in relative sector $\mathbf{h}$ whose $i$-th particle sits at
group element `g`, namely $|h_{i-1}^{-1} g, \mathbf{h} h_{i-1}^{-1} g\rangle$. -/
def alignedSectorConfig {N : ℕ} {G : Type*} [Group G]
    (i : Fin N) (h : Fin (N - 1) → G) (g : G) : Fin N → G :=
  configOfRel ((relCoord h i)⁻¹ * g) h

theorem alignedSectorConfig_def {N : ℕ} {G : Type*} [Group G]
    (i : Fin N) (h : Fin (N - 1) → G) (g : G) :
    alignedSectorConfig i h g = configOfRel ((relCoord h i)⁻¹ * g) h := by
  rfl

@[simp]
theorem alignedSectorConfig_apply_self {N : ℕ} {G : Type*} [Group G]
    (i : Fin N) (h : Fin (N - 1) → G) (g : G) :
    alignedSectorConfig i h g i = g := by
  simp [alignedSectorConfig_def, ← mul_assoc]

@[simp]
theorem relTuple_alignedSectorConfig {N : ℕ} [NeZero N] {G : Type*} [Group G]
    (i : Fin N) (h : Fin (N - 1) → G) (g : G) :
    relTuple (alignedSectorConfig i h g) = h := by
  simp [alignedSectorConfig_def]

/-- For every particle index `i`, relative tuple `h`, and group element `g`, there exists a
unique configuration `x` in sector `h` satisfying `x i = g`. -/
theorem existsUnique_configOfRel_eq_at {N : ℕ} {G : Type*} [Group G]
    (i : Fin N) (h : Fin (N - 1) → G) (g : G) :
    ∃! x : Fin N → G, (∃ l : G, x = configOfRel l h) ∧ x i = g := by
  refine ⟨alignedSectorConfig i h g, ⟨⟨(relCoord h i)⁻¹ * g, rfl⟩,
    alignedSectorConfig_apply_self i h g⟩, ?_⟩
  rintro x ⟨⟨l, rfl⟩, hxi⟩
  have hl : l = (relCoord h i)⁻¹ * g := eq_inv_mul_of_mul_eq (by simpa using hxi)
  rw [alignedSectorConfig_def, hl]

/-- Equivalence between particle-$i$-aligned tuples `y : Fin (N - 1) → G` and relative
sector tuples `h : Fin (N - 1) → G`, mapping `y ↦ relTuple (insertConfig i 1 y)`. -/
def alignSectorEquiv (G : Type*) [Group G] {N : ℕ} [NeZero N] (i : Fin N) :
    (Fin (N - 1) → G) ≃ (Fin (N - 1) → G) where
  toFun y := relTuple (insertConfig i 1 y)
  invFun h := removeConfig i (alignedSectorConfig i h 1)
  left_inv y := by
    dsimp only
    have huniq := existsUnique_configOfRel_eq_at i (relTuple (insertConfig i 1 y)) (1 : G)
    have h1 : (∃ l : G, insertConfig i 1 y =
        configOfRel l (relTuple (insertConfig i 1 y))) ∧ insertConfig i (1 : G) y i = 1 :=
      ⟨⟨(insertConfig i 1 y) 0, (configOfRel_zero_relTuple _).symm⟩, insertConfig_self i 1 y⟩
    have h2 : alignedSectorConfig i (relTuple (insertConfig i 1 y)) 1 = insertConfig i 1 y :=
      huniq.unique ⟨⟨_, rfl⟩, alignedSectorConfig_apply_self _ _ _⟩ h1
    rw [h2, removeConfig_insertConfig]
  right_inv h := by
    dsimp only
    have hins : insertConfig i 1 (removeConfig i (alignedSectorConfig i h 1)) =
        alignedSectorConfig i h 1 := by
      nth_rw 1 [← alignedSectorConfig_apply_self i h 1]
      exact insertConfig_removeConfig i (alignedSectorConfig i h 1)
    rw [hins, relTuple_alignedSectorConfig]

theorem alignSectorEquiv_apply (G : Type*) [Group G] {N : ℕ} [NeZero N]
    (i : Fin N) (y : Fin (N - 1) → G) :
    alignSectorEquiv G i y = relTuple (insertConfig i 1 y) := by
  rfl

theorem alignSectorEquiv_symm_apply (G : Type*) [Group G] {N : ℕ} [NeZero N]
    (i : Fin N) (h : Fin (N - 1) → G) :
    (alignSectorEquiv G i).symm h = removeConfig i (alignedSectorConfig i h 1) := by
  rfl

@[simp]
theorem insertConfig_alignSectorEquiv_symm {G : Type*} [Group G] {N : ℕ} [NeZero N]
    (i : Fin N) (h : Fin (N - 1) → G) :
    insertConfig i 1 ((alignSectorEquiv G i).symm h) = alignedSectorConfig i h 1 := by
  rw [alignSectorEquiv_symm_apply]
  nth_rw 1 [← alignedSectorConfig_apply_self i h 1]
  exact insertConfig_removeConfig i (alignedSectorConfig i h 1)

theorem alignSectorEquiv_zero (G : Type*) [Group G] {N : ℕ} [NeZero N] :
    alignSectorEquiv G (0 : Fin N) = Equiv.refl (Fin (N - 1) → G) := by
  ext y j
  rw [alignSectorEquiv_apply, insertConfig_zero_one, relTuple_configOfRel]
  rfl

/-! ### Uniqueness of particle-$i$ aligned representation (`LemUniqueness`) -/

/-- If a state is $i$-alignable, its remaining-$(N-1)$-particle vector $|\varphi\rangle_{\bar i}$
is unique up to a global phase. -/
theorem exists_phase_eq_of_pureSymEquiv_alignKet {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} [NeZero N] {i : Fin N} {ψ : SystemSpace G N}
    {φ₁ φ₂ : SystemSpace G (N - 1)}
    (h₁ : PureSymEquiv ψ (alignKet i φ₁)) (h₂ : PureSymEquiv ψ (alignKet i φ₂)) :
    ∃ θ : ℝ, φ₂ = Complex.exp (θ * Complex.I) • φ₁ := by
  have h₁₂ := pureSymEquiv_trans (pureSymEquiv_symm h₁) h₂
  rw [pureSymEquiv_def] at h₁₂
  rcases h₁₂ with ⟨U, hU, heq⟩
  rw [isPhaseSymmetry_def] at hU
  rcases hU with ⟨V, hV, θ, rfl⟩
  obtain ⟨f, rfl⟩ := isGSystemSymmetry_iff_exists_condTransMat.mp hV
  refine ⟨θ, ?_⟩
  ext y
  let h := alignSectorEquiv G i y
  have hlin : Matrix.toEuclideanLin (condTransMat f) (alignKet i φ₁) =
      ∑ z : Fin (N - 1) → G,
        φ₁ z • configKet (fun k ↦ f (alignSectorEquiv G i z) * insertConfig i 1 z k) := by
    rw [alignKet_def, map_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [map_smul, toEuclideanLin_condTransMat_configKet, alignSectorEquiv_apply]
  have heval : ∀ x : Fin N → G,
      alignKet i φ₂ x = Complex.exp ((θ : ℂ) * Complex.I) *
        ∑ z : Fin (N - 1) → G, φ₁ z *
          ⟪configKet x,
            configKet (fun k ↦ f (alignSectorEquiv G i z) * insertConfig i 1 z k)⟫_ℂ := by
    intro x
    have hc := congrArg (fun v : SystemSpace G N ↦ ⟪configKet x, v⟫_ℂ) heq
    rw [inner_configKet_left, map_smul, LinearMap.smul_apply, hlin, inner_smul_right,
      inner_sum] at hc
    simpa [inner_smul_right] using hc
  have hz_inj : ∀ z : Fin (N - 1) → G,
      (fun k ↦ f (alignSectorEquiv G i z) * insertConfig i 1 z k) =
        (fun k ↦ f h * insertConfig i 1 y k) → z = y := by
    intro z hzeq
    have hrel := congrArg relTuple hzeq
    rw [relTuple_smul_right, relTuple_smul_right, ← alignSectorEquiv_apply,
      ← alignSectorEquiv_apply] at hrel
    exact (alignSectorEquiv G i).injective hrel
  by_cases hfh : f h = 1
  · have hx1 : (fun k ↦ f h * insertConfig i 1 y k) = insertConfig i 1 y := by ext k; simp [hfh]
    have hE := heval (insertConfig i 1 y)
    rw [alignKet_apply, insertConfig_self] at hE
    simp only [↓reduceIte, removeConfig_insertConfig] at hE
    rw [Finset.sum_eq_single y] at hE
    · rw [hx1, inner_configKet_self, mul_one] at hE; simpa [smul_eq_mul] using hE
    · intro z _ hz
      have hne : insertConfig i 1 y ≠
          (fun k ↦ f (alignSectorEquiv G i z) * insertConfig i 1 z k) := fun hc ↦
        hz (hz_inj z (hc.symm.trans hx1.symm))
      rw [inner_configKet_of_ne hne, mul_zero]
    · simp
  · have hE1 := heval (insertConfig i 1 y)
    rw [alignKet_apply, insertConfig_self] at hE1
    simp only [↓reduceIte, removeConfig_insertConfig] at hE1
    rw [Finset.sum_eq_zero] at hE1
    · rw [mul_zero] at hE1
      let x₁ := fun k ↦ f h * insertConfig i 1 y k
      have hE2 := heval x₁
      have hx₁i : x₁ i ≠ 1 := by simp [x₁, hfh]
      rw [alignKet_apply] at hE2
      simp only [hx₁i, ↓reduceIte] at hE2
      rw [Finset.sum_eq_single y] at hE2
      · rw [inner_configKet_self, mul_one] at hE2
        have hφ1 : φ₁ y = 0 := (mul_eq_zero.mp hE2.symm).resolve_left (Complex.exp_ne_zero _)
        simp [hE1, hφ1]
      · intro z _ hz
        have hne : x₁ ≠ (fun k ↦ f (alignSectorEquiv G i z) * insertConfig i 1 z k) := fun hc ↦
          hz (hz_inj z hc.symm)
        rw [inner_configKet_of_ne hne, mul_zero]
      · simp
    · intro z _
      have hne : insertConfig i 1 y ≠
          (fun k ↦ f (alignSectorEquiv G i z) * insertConfig i 1 z k) := by
        intro hc
        have hrel := congrArg relTuple hc
        rw [relTuple_smul_right, ← alignSectorEquiv_apply, ← alignSectorEquiv_apply] at hrel
        have hzy := (alignSectorEquiv G i).injective hrel
        subst hzy
        exact hfh (by simpa using (congrFun hc i).symm)
      rw [inner_configKet_of_ne hne, mul_zero]

/-! ### QRF transformations as conditional symmetries (`lem_align1`) -/

/-- Relative-shift function $g_{\mathbf{h}} = h_{j-1}^{-1} h_{i-1}$ switching from particle
$i$'s frame to particle $j$'s frame. -/
def qrfShift {G : Type*} [CommGroup G] {N : ℕ} (i j : Fin N) (h : Fin (N - 1) → G) : G :=
  (relCoord h j)⁻¹ * relCoord h i

theorem qrfShift_def {G : Type*} [CommGroup G] {N : ℕ} (i j : Fin N) (h : Fin (N - 1) → G) :
    qrfShift i j h = (relCoord h j)⁻¹ * relCoord h i := by
  rfl

/-- Symmetry unitary $U = \bigoplus_{\mathbf{h}} U_{g_{\mathbf{h}}}^{\otimes N} \in
\mathcal{U}_{\mathrm{sym}}$ implementing the QRF change from particle `i` to particle `j`. -/
noncomputable def qrfSymmetry {G : Type*} [CommGroup G] {N : ℕ} [NeZero N] (i j : Fin N) :
    SystemMat G N :=
  condTransMat (qrfShift i j)

theorem qrfSymmetry_def {G : Type*} [CommGroup G] {N : ℕ} [NeZero N] (i j : Fin N) :
    qrfSymmetry (G := G) i j = condTransMat (qrfShift i j) := by
  rfl

theorem isGSystemSymmetry_qrfSymmetry {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (i j : Fin N) :
    IsGSystemSymmetry (qrfSymmetry (G := G) i j) :=
  isGSystemSymmetry_condTransMat (qrfShift i j)

@[simp]
theorem qrfSymmetry_conjTranspose {G : Type*} [CommGroup G] {N : ℕ} [NeZero N] (i j : Fin N) :
    (qrfSymmetry (G := G) i j)ᴴ = qrfSymmetry j i := by
  rw [qrfSymmetry_def, qrfSymmetry_def, condTransMat_conjTranspose]
  congr 1; ext h; simp [qrfShift_def, mul_comm]

/-- Induced $(N-1)$-particle QRF transformation $V_{i \to j} \in
\mathcal{U}(\mathcal{H}^{\otimes (N-1)})$. -/
noncomputable def qrfTransform {G : Type*} [CommGroup G] {N : ℕ} [NeZero N]
    (i j : Fin N) : SystemMat G (N - 1) :=
  permMat ((alignSectorEquiv G i).trans (alignSectorEquiv G j).symm)

theorem qrfTransform_def {G : Type*} [CommGroup G] {N : ℕ} [NeZero N]
    (i j : Fin N) :
    qrfTransform (G := G) i j =
      permMat ((alignSectorEquiv G i).trans (alignSectorEquiv G j).symm) := by
  rfl

theorem qrfTransform_mem_unitaryGroup {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (i j : Fin N) :
    qrfTransform (G := G) i j ∈ Matrix.unitaryGroup (Fin (N - 1) → G) ℂ :=
  permMat_mem_unitaryGroup _

@[simp]
theorem qrfTransform_self {G : Type*} [CommGroup G] [DecidableEq G]
    {N : ℕ} [NeZero N] (i : Fin N) :
    qrfTransform (G := G) i i = 1 := by
  rw [qrfTransform_def, Equiv.self_trans_symm, permMat_one]

@[simp]
theorem qrfTransform_conjTranspose {G : Type*} [CommGroup G]
    {N : ℕ} [NeZero N] (i j : Fin N) :
    (qrfTransform (G := G) i j)ᴴ = qrfTransform j i := by
  rw [qrfTransform_def, qrfTransform_def, permMat_conjTranspose]; rfl

theorem qrfTransform_mul {G : Type*} [CommGroup G] [Fintype G]
    {N : ℕ} [NeZero N] (i j k : Fin N) :
    qrfTransform (G := G) j k * qrfTransform i j = qrfTransform i k := by
  rw [qrfTransform_def, qrfTransform_def, qrfTransform_def, ← permMat_trans]
  congr 1; ext y; simp

/-- Intertwining action $U (|e\rangle_i \otimes |\varphi\rangle_{\bar i}) =
|e\rangle_j \otimes V_{i \to j} |\varphi\rangle_{\bar i}$. -/
theorem toEuclideanLin_qrfSymmetry_alignKet {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} [NeZero N] (i j : Fin N) (φ : SystemSpace G (N - 1)) :
    Matrix.toEuclideanLin (qrfSymmetry i j) (alignKet i φ) =
      alignKet j (Matrix.toEuclideanLin (qrfTransform i j) φ) := by
  let e := (alignSectorEquiv G i).trans (alignSectorEquiv G j).symm
  have hbasis : ∀ y : Fin (N - 1) → G,
      Matrix.toEuclideanLin (qrfSymmetry i j) (configKet (insertConfig i 1 y)) =
        configKet (insertConfig j 1 (e y)) := by
    intro y
    let h := alignSectorEquiv G i y
    have hy : insertConfig i 1 y = configOfRel (relCoord h i)⁻¹ h := by
      have hins : insertConfig i 1 ((alignSectorEquiv G i).symm h) = insertConfig i 1 y := by
        simp [h]
      rw [← hins, insertConfig_alignSectorEquiv_symm, alignedSectorConfig_def, mul_one]
    rw [hy, qrfSymmetry_def, toEuclideanLin_condTransMat_configOfRel, qrfShift_def]
    have hmul : (relCoord h j)⁻¹ * relCoord h i * (relCoord h i)⁻¹ = (relCoord h j)⁻¹ := by
      rw [mul_assoc, mul_inv_cancel, mul_one]
    rw [hmul, ← mul_one (relCoord h j)⁻¹, ← alignedSectorConfig_def,
      ← insertConfig_alignSectorEquiv_symm j h]
    rfl
  rw [alignKet_def, map_sum]
  simp_rw [map_smul, hbasis]
  conv_rhs => rw [← sum_smul_configKet φ, map_sum, alignKet_def]
  simp_rw [map_smul, qrfTransform_def, toEuclideanLin_permMat_configKet]
  have hcoeff : ∀ y : Fin (N - 1) → G,
      (∑ z : Fin (N - 1) → G,
        φ z • configKet (((alignSectorEquiv G i).trans (alignSectorEquiv G j).symm) z)) y =
        φ (((alignSectorEquiv G i).trans (alignSectorEquiv G j).symm).symm y) := by
    intro y
    rw [← inner_configKet_left, inner_sum, Finset.sum_eq_single (e.symm y)]
    · rw [inner_smul_right, Equiv.apply_symm_apply, inner_configKet_self, mul_one]
    · intro z _ hz
      have hne : y ≠ e z := fun hc ↦ hz (by simp [e, hc])
      rw [inner_smul_right, inner_configKet_of_ne hne, mul_zero]
    · simp
  simp_rw [hcoeff]
  have hcomp := e.sum_comp fun y ↦ φ (e.symm y) • configKet (insertConfig j 1 y)
  simp only [Equiv.symm_apply_apply] at hcomp
  exact hcomp

/-- If a state $|\psi\rangle$ is $i$-alignable, it is $j$-alignable for every particle $j$. -/
theorem IsParticleAlignable.of_particle {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] {ψ : SystemSpace G N} {i : Fin N} (j : Fin N)
    (hψ : IsParticleAlignable i ψ) :
    IsParticleAlignable j ψ := by
  rcases (isParticleAlignable_def i ψ).mp hψ with ⟨φ, hpe⟩
  refine (isParticleAlignable_def j ψ).mpr ⟨Matrix.toEuclideanLin (qrfTransform i j) φ, ?_⟩
  refine pureSymEquiv_trans hpe ?_
  rw [pureSymEquiv_def]
  refine ⟨qrfSymmetry i j, ?_, (toEuclideanLin_qrfSymmetry_alignKet i j φ).symm⟩
  rw [isPhaseSymmetry_def]
  exact ⟨qrfSymmetry i j, isGSystemSymmetry_qrfSymmetry i j, 0, by simp⟩

/-- A state is alignable if and only if it is $j$-alignable for every particle $j$. -/
theorem isAlignable_iff_forall_isParticleAlignable {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} [NeZero N] {ψ : SystemSpace G N} :
    IsAlignable ψ ↔ ∀ j : Fin N, IsParticleAlignable j ψ := by
  rw [isAlignable_def]
  exact ⟨fun ⟨_, hi⟩ j ↦ hi.of_particle j, fun h ↦ ⟨0, h 0⟩⟩

private theorem condTransMat_eq_qrfSymmetry_of_at {G : Type*} [CommGroup G]
    {N : ℕ} [NeZero N] (i j : Fin N) (f : (Fin (N - 1) → G) → G)
    (hf : ∀ h : Fin (N - 1) → G, configOfRel (f h * (relCoord h i)⁻¹) h j = 1) :
    condTransMat f = qrfSymmetry i j := by
  suffices hfeq : f = qrfShift i j by rw [hfeq, qrfSymmetry_def]
  ext h
  have hrel : relCoord h j * (f h * (relCoord h i)⁻¹) = 1 := by simpa using hf h
  calc
    f h = (relCoord h j)⁻¹ * (relCoord h j * (f h * (relCoord h i)⁻¹)) * relCoord h i := by
          rw [← mul_assoc, inv_mul_cancel, one_mul, mul_assoc, inv_mul_cancel, mul_one]
    _ = qrfShift i j h := by rw [hrel, mul_one]; rfl

/-- Unique symmetry transformation $U \in \mathcal{U}_{\mathrm{sym}}$ mapping every
$i$-aligned state $|e\rangle_i \otimes |\varphi\rangle_{\bar i}$ to a $j$-aligned state. -/
theorem existsUnique_symmetry_alignKet {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (i j : Fin N) :
    ∃! U : SystemMat G N, IsGSystemSymmetry U ∧
      ∀ φ : SystemSpace G (N - 1), ∃ φ' : SystemSpace G (N - 1),
        Matrix.toEuclideanLin U (alignKet i φ) = alignKet j φ' := by
  refine ⟨qrfSymmetry i j, ⟨isGSystemSymmetry_qrfSymmetry i j, fun φ ↦
    ⟨Matrix.toEuclideanLin (qrfTransform i j) φ, toEuclideanLin_qrfSymmetry_alignKet i j φ⟩⟩, ?_⟩
  rintro U ⟨hU, hmap⟩
  obtain ⟨f, rfl⟩ := isGSystemSymmetry_iff_exists_condTransMat.mp hU
  refine condTransMat_eq_qrfSymmetry_of_at i j f fun h ↦ ?_
  obtain ⟨φ', hφ'⟩ := hmap (configKet ((alignSectorEquiv G i).symm h))
  have hins : insertConfig i 1 ((alignSectorEquiv G i).symm h) =
      configOfRel (relCoord h i)⁻¹ h := by
    rw [insertConfig_alignSectorEquiv_symm, alignedSectorConfig_def, mul_one]
  rw [alignKet_configKet, hins, toEuclideanLin_condTransMat_configOfRel] at hφ'
  let x := configOfRel (f h * (relCoord h i)⁻¹) h
  have hx1 : alignKet j φ' x = 1 := by
    rw [← hφ', configKet_apply_self]
  rw [alignKet_apply] at hx1
  by_contra hne
  have hne' : x j ≠ 1 := hne
  simp [hne'] at hx1

/-- Unique $(N-1)$-particle unitary $V$ implementing the QRF transformation induced by
`qrfSymmetry i j`. -/
theorem existsUnique_qrfTransform {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (i j : Fin N) :
    ∃! V : SystemMat G (N - 1),
      ∀ φ : SystemSpace G (N - 1),
        Matrix.toEuclideanLin (qrfSymmetry i j) (alignKet i φ) =
          alignKet j (Matrix.toEuclideanLin V φ) := by
  refine ⟨qrfTransform i j, toEuclideanLin_qrfSymmetry_alignKet i j, fun V hV ↦ ?_⟩
  refine Matrix.toEuclideanLin.injective ?_
  ext φ y
  have hdiff : alignKet j (Matrix.toEuclideanLin V φ -
      Matrix.toEuclideanLin (qrfTransform i j) φ) = 0 := by
    have hlin : ∀ a b : SystemSpace G (N - 1),
        alignKet j (a - b) = alignKet j a - alignKet j b := fun a b ↦ by
      ext x; by_cases hx : x j = 1 <;> simp [alignKet_apply, hx]
    rw [hlin, (hV φ).symm.trans (toEuclideanLin_qrfSymmetry_alignKet i j φ), sub_self]
  have hnorm : ‖Matrix.toEuclideanLin V φ - Matrix.toEuclideanLin (qrfTransform i j) φ‖ = 0 := by
    rw [← norm_alignKet j, hdiff, norm_zero]
  exact congrArg (fun v : SystemSpace G (N - 1) ↦ v y) (sub_eq_zero.mp (norm_eq_zero.mp hnorm))

/-- Conjugation by `qrfSymmetry i j` belongs to the symmetry channel group
$\mathcal{G}_{\mathrm{sym}}$. -/
theorem isSymmetryChannel_conjChannel_qrfSymmetry {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} [NeZero N] (i j : Fin N) :
    IsSymmetryChannel (conjChannel (qrfSymmetry (G := G) i j)) :=
  (isSymmetryChannel_def _).mpr ⟨qrfSymmetry i j, isGSystemSymmetry_qrfSymmetry i j, rfl⟩

/-- When $i \neq j$ and $|\mathcal{G}| \ge 2$, conjugation by `qrfSymmetry i j` is a proper
conditional translation outside the global translation subgroup $\mathcal{G}$. -/
theorem not_isGlobalTransChannel_conjChannel_qrfSymmetry {G : Type*} [CommGroup G] [Fintype G]
    [Nontrivial G] {N : ℕ} [NeZero N] {i j : Fin N} (hij : i ≠ j) :
    ¬ IsGlobalTransChannel (conjChannel (qrfSymmetry (G := G) i j)) := by
  classical
  rw [isGlobalTransChannel_def]
  rintro ⟨g, hg⟩
  obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G)
  let h₁ : Fin (N - 1) → G := fun _ ↦ 1
  let h₂ : Fin (N - 1) → G := fun k ↦
    if (i.val ≠ 0 ∧ k.val = i.val - 1) ∨ (i.val = 0 ∧ k.val = j.val - 1) then g₀ else 1
  have hshift2 : qrfShift i j h₂ ≠ 1 := by
    by_cases hi0 : i.val = 0
    · have hj0 : j.val ≠ 0 := fun hj ↦ hij (Fin.ext (hi0.trans hj.symm))
      simp [qrfShift_def, relCoord_def, hi0, hj0, h₂, inv_eq_one, hg₀]
    · by_cases hj0 : j.val = 0
      · simp [qrfShift_def, relCoord_def, hi0, hj0, h₂, hg₀]
      · have hne : j.val - 1 ≠ i.val - 1 := fun heq ↦ hij (Fin.ext (by omega))
        simp [qrfShift_def, relCoord_def, hi0, hj0, hne, h₂, hg₀]
  let x₁ := configOfRel 1 h₁
  let x₂ := configOfRel 1 h₂
  have heqM : conjAction (qrfSymmetry i j) (ketBra (configKet x₁) (configKet x₂)) =
      conjAction (globalTransMat G N g) (ketBra (configKet x₁) (configKet x₂)) := by
    have hcongr := LinearMap.congr_fun hg (ketBra (configKet x₁) (configKet x₂))
    rwa [conjChannel_apply, conjChannel_apply] at hcongr
  rw [conjAction_apply_eq, conjAction_apply_eq, mul_ketBra, ketBra_mul,
    Matrix.conjTranspose_conjTranspose, mul_ketBra, ketBra_mul,
    Matrix.conjTranspose_conjTranspose, qrfSymmetry_def,
    toEuclideanLin_condTransMat_configOfRel, toEuclideanLin_condTransMat_configOfRel,
    toEuclideanLin_globalTransMat_configOfRel, toEuclideanLin_globalTransMat_configOfRel] at heqM
  simp only [mul_one] at heqM
  have he : ∀ h : Fin (N - 1) → G, ∀ k : Fin (N - 1) → G,
      ketBra (configKet (configOfRel (qrfShift i j h) h))
        (configKet (configOfRel (qrfShift i j k) k)) =
      ketBra (configKet (configOfRel g h)) (configKet (configOfRel g k)) →
      qrfShift i j h = g ∧ qrfShift i j k = g := by
    intro h k hkb
    have hent := congrArg (fun M : SystemMat G N ↦
      M (configOfRel (qrfShift i j h) h) (configOfRel (qrfShift i j k) k)) hkb
    simp only [ketBra_apply, configKet_apply_self, star_one, mul_one] at hent
    refine ⟨?_, ?_⟩
    · by_contra hne
      have hc : configOfRel (qrfShift i j h) h ≠ configOfRel g h := fun e ↦
        hne (configOfRel_eq_iff.mp e).1
      rw [configKet_apply_of_ne hc, zero_mul] at hent; exact one_ne_zero hent
    · by_contra hne
      have hc : configOfRel (qrfShift i j k) k ≠ configOfRel g k := fun e ↦
        hne (configOfRel_eq_iff.mp e).1
      rw [configKet_apply_of_ne hc, star_zero, mul_zero] at hent; exact one_ne_zero hent
  rcases he h₁ h₂ heqM with ⟨e1, e2⟩
  have hshift1 : qrfShift i j h₁ = 1 := by simp [qrfShift_def, relCoord_def, h₁]
  exact hshift2 (e2.trans (e1.symm.trans hshift1))

private def slotEquiv {N : ℕ} (i : Fin N) : Fin (N - 1) ≃ {k : Fin N // k ≠ i} where
  toFun m := ⟨if m.val < i.val then ⟨m.val, by omega⟩ else ⟨m.val + 1, by omega⟩, by
    intro h
    have hv := congrArg Fin.val h
    split_ifs at hv <;> dsimp only at hv <;> omega⟩
  invFun k := if hk : k.1.val < i.val then ⟨k.1.val, by omega⟩
    else ⟨k.1.val - 1, by have := Fin.val_ne_of_ne k.2; omega⟩
  left_inv m := by
    dsimp only; ext; by_cases hm : m.val < i.val
    · simp [hm]
    · have hgt : ¬ m.val + 1 < i.val := by omega
      simp [hm, hgt]
  right_inv k := by
    dsimp only; ext; by_cases hk : k.1.val < i.val
    · simp [hk]
    · have hne := Fin.val_ne_of_ne k.2
      have hge : ¬ k.1.val - 1 < i.val := by omega
      simp [hk, hge]; omega

private theorem insertConfig_slotEquiv {N : ℕ} {G : Type*} (i : Fin N) (a : G)
    (y : Fin (N - 1) → G) (m : Fin (N - 1)) :
    insertConfig i a y (slotEquiv i m).1 = y m := by
  by_cases hm : m.val < i.val
  · simp [slotEquiv, insertConfig_apply, hm]
  · have h1 : ¬ m.val + 1 < i.val := by omega
    have h2 : m.val + 1 ≠ i.val := by omega
    simp [slotEquiv, insertConfig_apply, hm, h1, h2]

private theorem removeConfig_eq_slotEquiv {N : ℕ} {G : Type*} (i : Fin N)
    (x : Fin N → G) (m : Fin (N - 1)) :
    removeConfig i x m = x (slotEquiv i m).1 := by
  by_cases hm : m.val < i.val <;> simp [slotEquiv, removeConfig_apply, hm]

private def swapSubtypeEquiv {N : ℕ} (i j : Fin N) :
    {k : Fin N // k ≠ i} ≃ {k : Fin N // k ≠ j} where
  toFun k := ⟨Equiv.swap i j k.1, fun hc ↦
    k.2 ((Equiv.swap i j).injective (hc.trans (Equiv.swap_apply_left i j).symm))⟩
  invFun k := ⟨Equiv.swap i j k.1, fun hc ↦
    k.2 ((Equiv.swap i j).injective (hc.trans (Equiv.swap_apply_right i j).symm))⟩
  left_inv k := Subtype.ext (Equiv.swap_apply_self i j k.1)
  right_inv k := Subtype.ext (Equiv.swap_apply_self i j k.1)

private def slotSwapEquiv {N : ℕ} (i j : Fin N) : Fin (N - 1) ≃ Fin (N - 1) :=
  (slotEquiv i).trans ((swapSubtypeEquiv i j).trans (slotEquiv j).symm)

private def slotIndex {N : ℕ} (i j : Fin N) (hij : i ≠ j) : Fin (N - 1) :=
  (slotEquiv i).symm ⟨j, hij.symm⟩

/-- Reference-label swap permutation on $(N-1)$-particle tuples induced on
$\{k \mid k \neq i\} \simeq \{k \mid k \neq j\}$ via `Equiv.swap i j`. -/
def refSwapEquiv {G : Type*} {N : ℕ} (i j : Fin N) :
    (Fin (N - 1) → G) ≃ (Fin (N - 1) → G) :=
  Equiv.piCongrLeft' (fun _ ↦ G) (slotSwapEquiv i j)

private theorem refSwapEquiv_apply {G : Type*} {N : ℕ} (i j : Fin N)
    (y : Fin (N - 1) → G) (k : Fin (N - 1)) :
    refSwapEquiv i j y k =
      y ((slotEquiv i).symm ((swapSubtypeEquiv i j).symm (slotEquiv j k))) := rfl

private def ctrlInvEquiv {G : Type*} [Group G] {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    (Fin (N - 1) → G) ≃ (Fin (N - 1) → G) where
  toFun y m := if m = slotIndex i j hij then (y (slotIndex i j hij))⁻¹
    else (y (slotIndex i j hij))⁻¹ * y m
  invFun y m := if m = slotIndex i j hij then (y (slotIndex i j hij))⁻¹
    else (y (slotIndex i j hij))⁻¹ * y m
  left_inv y := by ext m; by_cases hm : m = slotIndex i j hij <;> simp [hm]
  right_inv y := by ext m; by_cases hm : m = slotIndex i j hij <;> simp [hm]

private theorem ctrlInvEquiv_apply {G : Type*} [Group G] {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    (y : Fin (N - 1) → G) (m : Fin (N - 1)) :
    ctrlInvEquiv hij y m =
      if m = slotIndex i j hij then (y (slotIndex i j hij))⁻¹
      else (y (slotIndex i j hij))⁻¹ * y m := rfl

/-- Controlled inverse-translation operator
$\sum_{g \in \mathcal{G}} |g^{-1}\rangle\langle g|_j \otimes U_{g^{-1}}^{\otimes (N-2)}$
in the Giacomini--Hamette decomposition of $V_{i \to j}$. -/
noncomputable def controlledInvTrans {G : Type*} [CommGroup G] [Fintype G]
    {N : ℕ} {i j : Fin N} (hij : i ≠ j) : SystemMat G (N - 1) :=
  let _ := Classical.decEq G
  let mj := slotIndex i j hij
  ∑ g : G, Matrix.of fun z y ↦
    ∏ m : Fin (N - 1),
      if m = mj then (if z m = g⁻¹ ∧ y m = g then 1 else 0)
      else if z m = g⁻¹ * y m then 1 else 0

private theorem controlledInvTrans_eq_permMat {G : Type*} [CommGroup G] [Fintype G]
    {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    controlledInvTrans (G := G) hij = permMat (ctrlInvEquiv hij) := by
  classical
  refine Matrix.toEuclideanLin.injective ?_
  ext ξ z
  suffices hket : ∀ y : Fin (N - 1) → G,
      Matrix.toEuclideanLin (controlledInvTrans (G := G) hij) (configKet y) =
        configKet (ctrlInvEquiv hij y) by
    have hξ := (sum_smul_configKet ξ).symm
    have heq : Matrix.toEuclideanLin (controlledInvTrans (G := G) hij) ξ =
        Matrix.toEuclideanLin (permMat (ctrlInvEquiv hij)) ξ := by
      conv_lhs => rw [hξ, map_sum]
      conv_rhs => rw [hξ, map_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [map_smul, map_smul, hket y, toEuclideanLin_permMat_configKet]
    exact congrArg (fun v : SystemSpace G (N - 1) ↦ v z) heq
  intro y
  ext w
  change (controlledInvTrans (G := G) hij *ᵥ (configKet y).ofLp) w =
    (configKet (ctrlInvEquiv hij y)).ofLp w
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single y]
  · simp only [configKet_apply_self, mul_one]
    dsimp only [controlledInvTrans]
    simp only [Matrix.sum_apply, Matrix.of_apply]
    let mj := slotIndex i j hij
    have hterm : ∀ g : G,
        (∏ m : Fin (N - 1),
          if m = mj then (if w m = g⁻¹ ∧ y m = g then (1 : ℂ) else 0)
          else if w m = g⁻¹ * y m then 1 else 0) =
        if g = y mj ∧ w = ctrlInvEquiv hij y then 1 else 0 := by
      intro g
      by_cases hgy : g = y mj ∧ w = ctrlInvEquiv hij y
      · rcases hgy with ⟨rfl, rfl⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h)]
        refine Finset.prod_eq_one fun m _ ↦ ?_
        by_cases hm : m = mj <;> simp [ctrlInvEquiv, hm, mj]
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hgy h))]
        by_cases hg : g = y mj
        · subst hg
          obtain ⟨m, hm⟩ : ∃ m, w m ≠ ctrlInvEquiv hij y m := by
            by_contra! hall; exact hgy ⟨rfl, funext hall⟩
          refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
          by_cases hmj : m = mj
          · subst hmj
            rw [ctrlInvEquiv_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hm
            simp only [↓reduceIte, ite_eq_right_iff]
            exact fun h ↦ absurd h.1 hm
          · rw [ctrlInvEquiv_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hmj)] at hm
            simp only [hmj, ↓reduceIte, ite_eq_right_iff]
            exact fun h ↦ absurd h hm
        · refine Finset.prod_eq_zero (Finset.mem_univ mj) ?_
          simp only [↓reduceIte, ite_eq_right_iff]
          exact fun h ↦ absurd h.2 (Ne.symm hg)
    rw [Finset.sum_congr rfl fun g _ ↦ hterm g]
    by_cases hw : w = ctrlInvEquiv hij y
    · subst hw
      rw [Finset.sum_eq_single (y mj)]
      · simp
      · intro g _ hg; simp [hg]
      · simp
    · simp [hw, configKet_apply_of_ne hw]
  · intro u _ hu; simp [configKet_apply_of_ne hu]
  · simp

/-- Giacomini--Hamette decomposition
$V_{i \to j} = \mathbb{F}_{i,j} \sum_{g \in \mathcal{G}} |g^{-1}\rangle\langle g|_j \otimes
U_{g^{-1}}^{\otimes (N-2)}$. -/
theorem qrfTransform_eq_refSwap_mul_controlledInvTrans {G : Type*} [CommGroup G] [Fintype G]
    {N : ℕ} [NeZero N] {i j : Fin N} (hij : i ≠ j) :
    qrfTransform (G := G) i j = permMat (refSwapEquiv i j) * controlledInvTrans hij := by
  rw [controlledInvTrans_eq_permMat, qrfTransform_def, ← permMat_trans]
  congr 1
  ext y k
  let h := alignSectorEquiv G i y
  let g := insertConfig i 1 y j
  have hsi : (slotEquiv i (slotIndex i j hij)).1 = j := by simp [slotIndex]
  have hg : g = y (slotIndex i j hij) := by
    change insertConfig i 1 y j = y (slotIndex i j hij)
    conv_lhs => rw [← hsi]
    exact insertConfig_slotEquiv i 1 y (slotIndex i j hij)
  have hshift : (fun p : Fin N ↦ g⁻¹ * insertConfig i 1 y p) = alignedSectorConfig j h 1 := by
    have huniq := existsUnique_configOfRel_eq_at j h (1 : G)
    have hsec : ∃ l : G, (fun p : Fin N ↦ g⁻¹ * insertConfig i 1 y p) = configOfRel l h := by
      refine ⟨g⁻¹ * (insertConfig i 1 y) 0, ?_⟩
      ext p
      have h0 : insertConfig i 1 y = configOfRel ((insertConfig i 1 y) 0) h := by
        change insertConfig i 1 y = configOfRel ((insertConfig i 1 y) 0) (alignSectorEquiv G i y)
        rw [alignSectorEquiv_apply]
        exact (configOfRel_zero_relTuple (insertConfig i 1 y)).symm
      conv_lhs => rw [h0]
      simp [mul_left_comm]
    exact huniq.unique ⟨hsec, inv_mul_cancel g⟩ ⟨⟨_, rfl⟩, alignedSectorConfig_apply_self j h 1⟩
  rw [Equiv.trans_apply, Equiv.trans_apply, alignSectorEquiv_symm_apply, removeConfig_eq_slotEquiv,
    ← hshift, refSwapEquiv_apply]
  let p' := (slotEquiv j k).1
  have hp' : p' ≠ j := (slotEquiv j k).2
  change g⁻¹ * insertConfig i 1 y p' =
    ctrlInvEquiv hij y ((slotEquiv i).symm ((swapSubtypeEquiv i j).symm (slotEquiv j k)))
  by_cases hpi : p' = i
  · have hswap : (swapSubtypeEquiv i j).symm (slotEquiv j k) = ⟨j, hij.symm⟩ := by
      ext; simp [swapSubtypeEquiv, p', hpi]
    rw [hswap]
    change g⁻¹ * insertConfig i 1 y p' = ctrlInvEquiv hij y (slotIndex i j hij)
    rw [hpi, insertConfig_self, mul_one]; simp [ctrlInvEquiv, hg]
  · have hswap : (swapSubtypeEquiv i j).symm (slotEquiv j k) = ⟨p', hpi⟩ := by
      ext; simp [swapSubtypeEquiv, p', Equiv.swap_apply_of_ne_of_ne hpi hp']
    rw [hswap]
    let m := (slotEquiv i).symm ⟨p', hpi⟩
    have hm_ne : m ≠ slotIndex i j hij := fun hc ↦ by
      have hc' := congrArg (fun t ↦ (slotEquiv i t).1) hc
      simp only [m, slotIndex, Equiv.apply_symm_apply] at hc'
      exact hp' hc'
    have hy : insertConfig i 1 y p' = y m := by
      have hm' : (slotEquiv i m).1 = p' := by simp [m]
      rw [← hm', insertConfig_slotEquiv]
    change g⁻¹ * insertConfig i 1 y p' = ctrlInvEquiv hij y m
    rw [hy]; simp [ctrlInvEquiv, hm_ne, hg]

/-- Four-particle QRF example: $V_{2 \to 3} |g_1, g_3, g_4\rangle =
|g_3^{-1} g_1, g_3^{-1}, g_3^{-1} g_4\rangle$ (with 0-indexed particle labels `1` and `2`). -/
theorem toEuclideanLin_qrfTransform_four {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (g₁ g₃ g₄ : G) :
    Matrix.toEuclideanLin (qrfTransform (G := G) (1 : Fin 4) (2 : Fin 4))
      (configKet ![g₁, g₃, g₄]) =
      configKet ![g₃⁻¹ * g₁, g₃⁻¹, g₃⁻¹ * g₄] := by
  have hij : (1 : Fin 4) ≠ 2 := by decide
  rw [qrfTransform_eq_refSwap_mul_controlledInvTrans hij, toEuclideanLin_mul_apply,
    controlledInvTrans_eq_permMat, toEuclideanLin_permMat_configKet,
    toEuclideanLin_permMat_configKet]
  congr 1; ext k
  have hsi : slotIndex (1 : Fin 4) (2 : Fin 4) hij = 1 := by
    ext; simp [slotIndex, slotEquiv]
  have hk0 : (slotEquiv (1 : Fin 4)).symm
      ((swapSubtypeEquiv (1 : Fin 4) 2).symm (slotEquiv 2 ⟨0, by decide⟩)) = 0 := by
    ext; decide
  have hk1 : (slotEquiv (1 : Fin 4)).symm
      ((swapSubtypeEquiv (1 : Fin 4) 2).symm (slotEquiv 2 ⟨1, by decide⟩)) = 1 := by
    ext; decide
  have hk2 : (slotEquiv (1 : Fin 4)).symm
      ((swapSubtypeEquiv (1 : Fin 4) 2).symm (slotEquiv 2 ⟨2, by decide⟩)) = 2 := by
    ext; decide
  fin_cases k <;> dsimp only
  · rw [refSwapEquiv_apply, hk0]; simp [ctrlInvEquiv, hsi]
  · rw [refSwapEquiv_apply, hk1]; simp [ctrlInvEquiv, hsi]
  · rw [refSwapEquiv_apply, hk2]; simp [ctrlInvEquiv, hsi]

end Papers.arxiv_2011_01951
