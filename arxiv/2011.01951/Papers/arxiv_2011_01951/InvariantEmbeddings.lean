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

public import PaperLib.Analysis.OperatorSpace.Choi
public import Papers.arxiv_2011_01951.AlgProjection

/-!
# Symmetry-Indexed Invariant Embeddings and Completely Positive Extension

Formalizes the symmetry-indexed unital `⋆`-algebra embeddings
$\tilde\Phi^U : \mathcal{A}_{\mathrm{alg}}^{(N)} \to^\star \mathcal{A}_{\mathrm{alg}}^{(N+M)}$
and their completely positive unital extensions $\Phi^U = \tilde\Phi^U \circ \Pi_{\mathrm{alg}}$
(`LemAlternative`, `LemPhiU`, `qrf.tex:924-991`).

## Main declarations

* `Papers.arxiv_2011_01951.symAlgEmbedFull`, `Papers.arxiv_2011_01951.symAlgEmbed`,
  `Papers.arxiv_2011_01951.existsUnique_symAlgEmbed`,
  `Papers.arxiv_2011_01951.exists_ne_symAlgEmbed_one`: Lemma 28 (`LemPhiU`), basis actions,
  uniqueness for $N \ge 2$, and $N = 1$ non-uniqueness.
* `Papers.arxiv_2011_01951.firstParticleAlgEmbed`,
  `Papers.arxiv_2011_01951.existsUnique_firstParticleAlgEmbed`,
  `Papers.arxiv_2011_01951.exists_ne_firstParticleAlgEmbed_one`: Lemma 27 (`LemAlternative`)
  for $\tilde\Phi^{(1)} = \tilde\Phi^{\mathbf{1}}$, with $N = 1$ non-uniqueness.
* `Papers.arxiv_2011_01951.symAlgChannelCP`, `Papers.arxiv_2011_01951.symAlgChannelCP_apply`,
  `Papers.arxiv_2011_01951.symAlgChannelCP_one`: Kraus construction for $\Phi^U$.

## Source correspondence

* `arXiv:2011.01951` (*Quantum* 5, 530 (2021)) (`qrf.tex:920-991`): `LemAlternative`, `LemPhiU`,
  `eqPhi0`--`eqPhi3`,
  `eqEmbAltern`, `eqProjProof`, `eqEmbedOther`.
-/

public section

namespace Papers.arxiv_2011_01951

open scoped InnerProductSpace Matrix ComplexOrder CStarAlgebra

private local instance instNeZeroAddLeftEmb {n : ℕ} (m : ℕ) [NeZero n] : NeZero (n + m) :=
  ⟨by have := NeZero.ne n; omega⟩

/-! ### Symmetry-indexed invariant embeddings (`LemAlternative`, `LemPhiU`, `qrf.tex:924-991`) -/

private noncomputable def symAlgEmbedOfFun {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} (M : ℕ) (f : (Fin (N - 1) → G) → G) :
    SystemMat G N →ₗ[ℂ] SystemMat G (N + M) where
  toFun X :=
    ∑ h : Fin (N - 1) → G, ∑ j : Fin (N - 1) → G,
      ⟪charState h 1, Matrix.toEuclideanLin X (charState j 1)⟫_ℂ •
        (∑ g : Fin M → G,
          ketBra (charState (appendRel h (fun m ↦ (f h)⁻¹ * g m)) 1)
            (charState (appendRel j (fun m ↦ (f j)⁻¹ * g m)) 1)) +
    if Fintype.card G ≤ 1 then 0
    else ∑ h : Fin (N - 1) → G,
      ((((Fintype.card G : ℂ) - 1)⁻¹ * (nonTrivSectorProj h * X).trace) •
        ∑ g : Fin M → G, nonTrivSectorProj (appendRel h g))
  map_add' X Y := by
    simp only [map_add, LinearMap.add_apply, inner_add_right, add_smul, Finset.sum_add_distrib,
      mul_add, Matrix.trace_add]
    split_ifs <;> abel
  map_smul' c X := by
    simp only [map_smul, LinearMap.smul_apply, inner_smul_right, smul_smul, Finset.smul_sum,
      RingHom.id_apply, smul_add, mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    congr 1
    split_ifs
    · simp
    · simp only [Finset.smul_sum, smul_smul]
      exact Finset.sum_congr rfl fun h _ ↦ by congr 1; ring

private theorem symAlgEmbedOfFun_ketBra_charState {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} [NeZero N] (M : ℕ) (f : (Fin (N - 1) → G) → G)
    (h₀ j₀ : Fin (N - 1) → G) :
    symAlgEmbedOfFun M f (ketBra (charState h₀ 1) (charState j₀ 1)) =
      ∑ g : Fin M → G,
        ketBra (charState (appendRel h₀ (fun m ↦ (f h₀)⁻¹ * g m)) 1)
          (charState (appendRel j₀ (fun m ↦ (f j₀)⁻¹ * g m)) 1) := by
  classical
  dsimp only [symAlgEmbedOfFun, LinearMap.coe_mk, AddHom.coe_mk]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero _)
  · rw [Finset.sum_eq_single h₀]
    · rw [Finset.sum_eq_single j₀]
      · simp [toEuclideanLin_ketBra]
      · intro j _ hj; simp [toEuclideanLin_ketBra, inner_charState_of_ne (Or.inl hj.symm)]
      · simp
    · intro h _ hh
      exact Finset.sum_eq_zero fun j _ ↦ by
        simp [toEuclideanLin_ketBra, inner_charState_of_ne (Or.inl hh)]
    · simp
  · split_ifs
    · rfl
    · exact Finset.sum_eq_zero fun h _ ↦ by
        rw [mul_ketBra, toEuclideanLin_nonTrivSectorProj_charState]; simp

private theorem symAlgEmbedOfFun_nonTrivSectorProj {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} [NeZero N] (M : ℕ) (f : (Fin (N - 1) → G) → G)
    (h₀ : Fin (N - 1) → G) :
    symAlgEmbedOfFun M f (nonTrivSectorProj h₀) =
      ∑ g : Fin M → G, nonTrivSectorProj (appendRel h₀ g) := by
  classical
  dsimp only [symAlgEmbedOfFun, LinearMap.coe_mk, AddHom.coe_mk]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (zero_add _)
  · exact Finset.sum_eq_zero fun h _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      simp [toEuclideanLin_nonTrivSectorProj_charState]
  · by_cases hG : Fintype.card G ≤ 1
    · simp [hG, nonTrivSectorProj_eq_zero_of_card_le_one hG]
    · have hne := card_sub_one_ne_zero hG
      simp only [hG, ↓reduceIte]
      rw [Finset.sum_eq_single h₀]
      · simp [trace_nonTrivSectorProj_mul, inv_mul_cancel₀ hne]
      · intro h _ hh; simp [trace_nonTrivSectorProj_mul, hh]
      · simp

private theorem symAlgEmbedOfFun_physProj {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) (f : (Fin (N - 1) → G) → G) :
    symAlgEmbedOfFun M f (physProj G N) = physProj G (N + M) := by
  rw [physProj_def, map_sum]
  have hterm (h : Fin (N - 1) → G) :
      symAlgEmbedOfFun M f (ketBra (charState h 1) (charState h 1)) =
        ∑ g : Fin M → G, ketBra (charState (appendRel h g) 1) (charState (appendRel h g) 1) := by
    rw [symAlgEmbedOfFun_ketBra_charState]
    exact Equiv.sum_comp (Equiv.piCongrRight fun _ : Fin M ↦ Equiv.mulLeft (f h)⁻¹)
      fun g ↦ ketBra (charState (appendRel h g) 1) (charState (appendRel h g) 1)
  rw [Finset.sum_congr rfl fun h _ ↦ hterm h,
    ← Fintype.sum_prod_type (f := fun p : (Fin (N - 1) → G) × (Fin M → G) ↦
      ketBra (charState (appendRel p.1 p.2) 1) (charState (appendRel p.1 p.2) 1))]
  refine (Finset.sum_congr rfl fun p _ ↦ by rw [← appendRelEquiv_apply G N M p]).trans ?_
  exact ((appendRelEquiv G N M).sum_comp
    (fun l ↦ ketBra (charState l 1) (charState l 1))).trans (physProj_def G (N + M)).symm

private theorem symAlgEmbedOfFun_one {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) (f : (Fin (N - 1) → G) → G) :
    symAlgEmbedOfFun M f 1 = 1 := by
  rw [← physProj_add_sum_nonTrivSectorProj G N, map_add, symAlgEmbedOfFun_physProj, map_sum]
  have hp2 : ∑ h : Fin (N - 1) → G, symAlgEmbedOfFun M f (nonTrivSectorProj h) =
      ∑ l : Fin (N + M - 1) → G, nonTrivSectorProj l := by
    rw [Finset.sum_congr rfl fun h _ ↦ symAlgEmbedOfFun_nonTrivSectorProj M f h,
      ← Fintype.sum_prod_type (f := fun p : (Fin (N - 1) → G) × (Fin M → G) ↦
        nonTrivSectorProj (appendRel p.1 p.2))]
    refine (Finset.sum_congr rfl fun p _ ↦ by rw [← appendRelEquiv_apply G N M p]).trans ?_
    exact (appendRelEquiv G N M).sum_comp nonTrivSectorProj
  rw [hp2, physProj_add_sum_nonTrivSectorProj]

private theorem symAlgEmbedOfFun_mul {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) (f : (Fin (N - 1) → G) → G)
    {A B : SystemMat G N} (hA : A ∈ algSubalgebra G N) (hB : B ∈ algSubalgebra G N) :
    symAlgEmbedOfFun M f (A * B) = symAlgEmbedOfFun M f A * symAlgEmbedOfFun M f B := by
  classical
  let L := symAlgEmbedOfFun (N := N) M f
  rcases mem_algSubalgebra_iff.mp hA with ⟨A₀, hA₀, a, rfl⟩
  rcases mem_algSubalgebra_iff.mp hB with ⟨B₀, hB₀, b, rfl⟩
  have hkb (h₁ j₁ h₂ j₂ : Fin (N - 1) → G) :
      L (ketBra (charState h₁ 1) (charState j₁ 1) * ketBra (charState h₂ 1) (charState j₂ 1)) =
      L (ketBra (charState h₁ 1) (charState j₁ 1)) *
        L (ketBra (charState h₂ 1) (charState j₂ 1)) := by
    simp only [L, symAlgEmbedOfFun_ketBra_charState, Finset.sum_mul, ketBra_mul_ketBra]
    by_cases hjh : j₁ = h₂
    · subst hjh
      rw [inner_charState_self, one_smul, symAlgEmbedOfFun_ketBra_charState]
      refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single g₁]
      · simp
      · intro g₂ _ hg₂
        have hne : appendRel j₁ (fun m ↦ (f j₁)⁻¹ * g₁ m) ≠
            appendRel j₁ (fun m ↦ (f j₁)⁻¹ * g₂ m) := fun hc ↦
          hg₂ (funext fun m ↦ (mul_left_cancel (congrFun (appendRel_eq_iff.mp hc).2 m)).symm)
        simp [inner_charState_of_ne (Or.inl hne)]
      · simp
    · rw [inner_charState_of_ne (Or.inl hjh), zero_smul, map_zero]
      symm
      exact Finset.sum_eq_zero fun g₁ _ ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_eq_zero fun g₂ _ ↦ by
          simp [inner_charState_of_ne (Or.inl fun hc ↦ hjh (appendRel_eq_iff.mp hc).1)]
  have hnt (h₁ h₂ : Fin (N - 1) → G) :
      L (nonTrivSectorProj h₁ * nonTrivSectorProj h₂) =
      L (nonTrivSectorProj h₁) * L (nonTrivSectorProj h₂) := by
    simp only [L, nonTrivSectorProj_mul_nonTrivSectorProj, symAlgEmbedOfFun_nonTrivSectorProj,
      Finset.sum_mul]
    by_cases hh : h₁ = h₂
    · subst hh; simp only [↓reduceIte, symAlgEmbedOfFun_nonTrivSectorProj]
      refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single g₁]
      · simp [nonTrivSectorProj_mul_nonTrivSectorProj]
      · intro g₂ _ hg₂
        simp [nonTrivSectorProj_mul_nonTrivSectorProj,
          show appendRel h₁ g₁ ≠ appendRel h₁ g₂ from fun hc ↦ hg₂ (appendRel_eq_iff.mp hc).2.symm]
      · simp
    · simp only [hh, ↓reduceIte, map_zero]; symm
      exact Finset.sum_eq_zero fun g₁ _ ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_eq_zero fun g₂ _ ↦ by
          simp [nonTrivSectorProj_mul_nonTrivSectorProj,
            show appendRel h₁ g₁ ≠ appendRel h₂ g₂ from fun hc ↦ hh (appendRel_eq_iff.mp hc).1]
  have hkb_nt (h₁ j₁ h₂ : Fin (N - 1) → G) :
      L (ketBra (charState h₁ 1) (charState j₁ 1)) * L (nonTrivSectorProj h₂) = 0 := by
    simp only [L, symAlgEmbedOfFun_ketBra_charState, symAlgEmbedOfFun_nonTrivSectorProj,
      Finset.sum_mul]
    exact Finset.sum_eq_zero fun g₁ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun g₂ _ ↦ by
        rw [ketBra_mul, nonTrivSectorProj_conjTranspose, toEuclideanLin_nonTrivSectorProj_charState]
        simp
  have hnt_kb (h₂ h₁ j₁ : Fin (N - 1) → G) :
      L (nonTrivSectorProj h₂) * L (ketBra (charState h₁ 1) (charState j₁ 1)) = 0 := by
    simp only [L, symAlgEmbedOfFun_nonTrivSectorProj, symAlgEmbedOfFun_ketBra_charState,
      Finset.sum_mul]
    exact Finset.sum_eq_zero fun g₂ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun g₁ _ ↦ by
        rw [mul_ketBra, toEuclideanLin_nonTrivSectorProj_charState]; simp
  have hA₀e := physSubalgebra_eq_sum_ketBra hA₀
  have hB₀e := physSubalgebra_eq_sum_ketBra hB₀
  have hA₀P : A₀ * ∑ j, b j • nonTrivSectorProj j = 0 := by
    rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun j _ ↦ by
      rw [mul_smul_comm, mul_nonTrivSectorProj_eq_zero_of_mem_physSubalgebra hA₀, smul_zero]
  have hPB₀ : (∑ h, a h • nonTrivSectorProj h) * B₀ = 0 := by
    rw [Finset.sum_mul]; exact Finset.sum_eq_zero fun h _ ↦ by
      rw [smul_mul_assoc, nonTrivSectorProj_mul_eq_zero_of_mem_physSubalgebra hB₀, smul_zero]
  change L _ = L _ * L _
  rw [add_mul, mul_add, mul_add, hA₀P, hPB₀, add_zero, zero_add, map_add, map_add, map_add,
    add_mul, mul_add, mul_add]
  conv_lhs => rw [hA₀e, hB₀e]
  conv_rhs => rw [hA₀e, hB₀e]
  simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm,
    hkb, hkb_nt, hnt_kb, hnt, smul_zero, Finset.sum_const_zero, add_zero, zero_add]

/-- Symmetry-indexed linear extension $\Phi^U = \tilde\Phi^U \circ \Pi_{\mathrm{alg}}^{(N)} :
\mathcal{L}(\mathcal{H}^{\otimes N}) \to \mathcal{L}(\mathcal{H}^{\otimes (N+M)})$. -/
noncomputable def symAlgEmbedFull {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) (U : SystemMat G N) (hU : IsGSystemSymmetry U) :
    SystemMat G N →ₗ[ℂ] SystemMat G (N + M) :=
  symAlgEmbedOfFun M (symCondFun hU)

/-- Pointwise evaluation of `symAlgEmbedFull M U hU` in the character and sector bases. -/
theorem symAlgEmbedFull_apply {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) (U : SystemMat G N) (hU : IsGSystemSymmetry U)
    (X : SystemMat G N) :
    symAlgEmbedFull M U hU X =
      ∑ h : Fin (N - 1) → G, ∑ j : Fin (N - 1) → G,
        ⟪charState h 1, Matrix.toEuclideanLin X (charState j 1)⟫_ℂ •
          (∑ g : Fin M → G,
            ketBra (charState (appendRel h (fun m ↦ (symCondFun hU h)⁻¹ * g m)) 1)
              (charState (appendRel j (fun m ↦ (symCondFun hU j)⁻¹ * g m)) 1)) +
      if Fintype.card G ≤ 1 then 0
      else ∑ h : Fin (N - 1) → G,
        ((((Fintype.card G : ℂ) - 1)⁻¹ * (nonTrivSectorProj h * X).trace) •
          ∑ g : Fin M → G, nonTrivSectorProj (appendRel h g)) := by
  rfl

/-- `symAlgEmbedFull` preserves the identity matrix. -/
@[simp]
theorem symAlgEmbedFull_one {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) (U : SystemMat G N) (hU : IsGSystemSymmetry U) :
    symAlgEmbedFull M U hU 1 = 1 :=
  symAlgEmbedOfFun_one M (symCondFun hU)

/-- `symAlgEmbedFull` maps every operator into $\mathcal{A}_{\mathrm{alg}}^{(N+M)}$. -/
theorem symAlgEmbedFull_mem_algSubalgebra {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) (U : SystemMat G N) (hU : IsGSystemSymmetry U)
    (X : SystemMat G N) :
    symAlgEmbedFull M U hU X ∈ algSubalgebra G (N + M) := by
  rw [symAlgEmbedFull_apply, mem_algSubalgebra_iff]
  have hphys : ∑ h : Fin (N - 1) → G, ∑ j : Fin (N - 1) → G,
      ⟪charState h 1, Matrix.toEuclideanLin X (charState j 1)⟫_ℂ •
        (∑ g : Fin M → G,
          ketBra (charState (appendRel h (fun m ↦ (symCondFun hU h)⁻¹ * g m)) 1)
            (charState (appendRel j (fun m ↦ (symCondFun hU j)⁻¹ * g m)) 1)) ∈
      physSubalgebra G (N + M) :=
    sum_mem fun h _ ↦ sum_mem fun j _ ↦
      SMulMemClass.smul_mem _ (sum_mem fun g _ ↦ ketBra_charState_mem_physSubalgebra _ _)
  by_cases hG : Fintype.card G ≤ 1
  · exact ⟨_, hphys, fun _ ↦ 0, by simp [hG]⟩
  · refine ⟨_, hphys, fun l ↦ ((Fintype.card G : ℂ) - 1)⁻¹ *
        (nonTrivSectorProj ((appendRelEquiv G N M).symm l).1 * X).trace, ?_⟩
    simp only [hG, ↓reduceIte]; congr 1; simp_rw [Finset.smul_sum]
    rw [← Fintype.sum_prod_type (f := fun p : (Fin (N - 1) → G) × (Fin M → G) ↦
      (((Fintype.card G : ℂ) - 1)⁻¹ * (nonTrivSectorProj p.1 * X).trace) •
        nonTrivSectorProj (appendRel p.1 p.2))]
    refine (Finset.sum_congr rfl fun p _ ↦ ?_).trans ((appendRelEquiv G N M).sum_comp _)
    rw [← appendRelEquiv_apply G N M p, Equiv.symm_apply_apply]

/-- `symAlgEmbedFull` commutes with Hermitian conjugation. -/
@[simp]
theorem symAlgEmbedFull_conjTranspose {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) (U : SystemMat G N) (hU : IsGSystemSymmetry U)
    (X : SystemMat G N) :
    symAlgEmbedFull M U hU Xᴴ = (symAlgEmbedFull M U hU X)ᴴ := by
  rw [symAlgEmbedFull_apply, symAlgEmbedFull_apply, Matrix.conjTranspose_add,
    Matrix.conjTranspose_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
    have hcoeff : ⟪charState h 1, Matrix.toEuclideanLin Xᴴ (charState j 1)⟫_ℂ =
        star ⟪charState j 1, Matrix.toEuclideanLin X (charState h 1)⟫_ℂ := by
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
        ← inner_conj_symm]; rfl
    rw [hcoeff]
    exact congrArg (_ • ·) (Finset.sum_congr rfl fun g _ ↦ (ketBra_conjTranspose _ _).symm)
  · split_ifs
    · simp
    · simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      have htr : (nonTrivSectorProj h * Xᴴ).trace = star (nonTrivSectorProj h * X).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
          nonTrivSectorProj_conjTranspose, Matrix.trace_mul_comm]
      rw [htr, star_mul', star_inv₀, star_sub, star_one, star_natCast, mul_comm]
      exact congrArg (_ • ·)
        (Finset.sum_congr rfl fun g _ ↦ (nonTrivSectorProj_conjTranspose _).symm)

/-- `symAlgEmbedFull` factors through $\Pi_{\mathrm{alg}}^{(N)}$. -/
@[simp]
theorem symAlgEmbedFull_algProj {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) (U : SystemMat G N) (hU : IsGSystemSymmetry U)
    (X : SystemMat G N) :
    symAlgEmbedFull M U hU (algProj G N X) = symAlgEmbedFull M U hU X := by
  classical
  rw [symAlgEmbedFull_apply, symAlgEmbedFull_apply]
  congr 1
  · refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun j _ ↦ congrArg (· • _) ?_
    rw [algProj_apply, map_add, LinearMap.add_apply, inner_add_right]
    refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero _)
    · rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, toEuclideanLin_physProj_charState]
      simp only [↓reduceIte]
      rw [← physProj_conjTranspose G N, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        LinearMap.adjoint_inner_right, toEuclideanLin_physProj_charState]
      simp only [↓reduceIte]
    · split_ifs
      · simp
      · simp [map_sum, map_smul, toEuclideanLin_nonTrivSectorProj_charState]
  · split_ifs with hG
    · rfl
    · have hne := card_sub_one_ne_zero hG
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      congr 2
      rw [algProj_apply, mul_add, Matrix.trace_add,
        nonTrivSectorProj_mul_eq_zero_of_mem_physSubalgebra (physProj_mul_mem_physSubalgebra X) h,
        Matrix.trace_zero, zero_add]
      simp only [hG, ↓reduceIte, Finset.mul_sum, Matrix.trace_sum]
      rw [Finset.sum_eq_single h]
      · simp [Matrix.trace_smul, trace_nonTrivSectorProj_mul, mul_right_comm, inv_mul_cancel₀ hne]
      · intro l _ hl; simp [Matrix.trace_smul, trace_nonTrivSectorProj_mul, hl.symm]
      · simp

/-- Unital `⋆`-algebra embedding $\tilde\Phi^U : \mathcal{A}_{\mathrm{alg}}^{(N)} \to^\star
\mathcal{A}_{\mathrm{alg}}^{(N+M)}$ indexed by $U \in \mathcal{U}_{\mathrm{sym}}$. -/
noncomputable def symAlgEmbed {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) (U : SystemMat G N) (hU : IsGSystemSymmetry U) :
    algSubalgebra G N →⋆ₐ[ℂ] algSubalgebra G (N + M) where
  toFun A := ⟨symAlgEmbedFull M U hU A.1, symAlgEmbedFull_mem_algSubalgebra M U hU A.1⟩
  map_one' := Subtype.ext (symAlgEmbedFull_one M U hU)
  map_mul' A B := Subtype.ext (symAlgEmbedOfFun_mul M (symCondFun hU) A.2 B.2)
  map_zero' := Subtype.ext (map_zero (symAlgEmbedFull M U hU))
  map_add' A B := Subtype.ext (map_add (symAlgEmbedFull M U hU) A.1 B.1)
  map_star' A := Subtype.ext (symAlgEmbedFull_conjTranspose M U hU A.1)
  commutes' c := by
    ext x y
    change symAlgEmbedFull M U hU (algebraMap ℂ (SystemMat G N) c) x y =
      (algebraMap ℂ (SystemMat G (N + M)) c) x y
    rw [Algebra.algebraMap_eq_smul_one, map_smul, symAlgEmbedFull_one,
      Algebra.algebraMap_eq_smul_one]

/-- Coercion of `symAlgEmbed M U hU A` to `SystemMat G (N + M)` equals `symAlgEmbedFull`. -/
@[simp]
theorem symAlgEmbed_coe {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) (U : SystemMat G N) (hU : IsGSystemSymmetry U)
    (A : algSubalgebra G N) :
    (symAlgEmbed M U hU A).1 = symAlgEmbedFull M U hU A.1 := by
  rfl

/-- Action of $\tilde\Phi^U$ on $|\mathbf{h};\mathbf{1}\rangle\langle\mathbf{j};\mathbf{1}|$. -/
theorem symAlgEmbed_ketBra_charState {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) (U : SystemMat G N) (hU : IsGSystemSymmetry U)
    (h j : Fin (N - 1) → G) :
    (symAlgEmbed M U hU
      ⟨ketBra (charState h 1) (charState j 1), ketBra_charState_mem_algSubalgebra h j⟩).1 =
      ∑ g : Fin M → G,
        ketBra (charState (appendRel h (fun m ↦ (symCondFun hU h)⁻¹ * g m)) 1)
          (charState (appendRel j (fun m ↦ (symCondFun hU j)⁻¹ * g m)) 1) :=
  symAlgEmbedOfFun_ketBra_charState M (symCondFun hU) h j

/-- Action of $\tilde\Phi^U$ on $\Pi_{\mathbf{h};\chi\neq\mathbf{1}}$. -/
theorem symAlgEmbed_nonTrivSectorProj {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) (U : SystemMat G N) (hU : IsGSystemSymmetry U)
    (h : Fin (N - 1) → G) :
    (symAlgEmbed M U hU ⟨nonTrivSectorProj h, nonTrivSectorProj_mem_algSubalgebra h⟩).1 =
      ∑ g : Fin M → G, nonTrivSectorProj (appendRel h g) :=
  symAlgEmbedOfFun_nonTrivSectorProj M (symCondFun hU) h

/-- Action of $\tilde\Phi^U$ on relative-sector projectors $\Pi_{\mathbf{h}}$. -/
theorem symAlgEmbed_relSectorProj {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) (U : SystemMat G N) (hU : IsGSystemSymmetry U)
    (h : Fin (N - 1) → G) :
    (symAlgEmbed M U hU ⟨relSectorProj h, relSectorProj_mem_algSubalgebra h⟩).1 =
      ∑ g : Fin M → G, relSectorProj (appendRel h g) := by
  have hdecomp : (⟨relSectorProj h, relSectorProj_mem_algSubalgebra h⟩ : algSubalgebra G N) =
      ⟨ketBra (charState h 1) (charState h 1), ketBra_charState_mem_algSubalgebra h h⟩ +
      ⟨nonTrivSectorProj h, nonTrivSectorProj_mem_algSubalgebra h⟩ :=
    Subtype.ext (relSectorProj_eq_ketBra_add_nonTriv h)
  rw [hdecomp, map_add, Subalgebra.coe_add, symAlgEmbed_ketBra_charState,
    symAlgEmbed_nonTrivSectorProj]
  have hre : ∑ g : Fin M → G,
      ketBra (charState (appendRel h (fun m ↦ (symCondFun hU h)⁻¹ * g m)) 1)
        (charState (appendRel h (fun m ↦ (symCondFun hU h)⁻¹ * g m)) 1) =
      ∑ g : Fin M → G, ketBra (charState (appendRel h g) 1) (charState (appendRel h g) 1) :=
    Equiv.sum_comp (Equiv.piCongrRight fun _ : Fin M ↦ Equiv.mulLeft (symCondFun hU h)⁻¹)
      fun g ↦ ketBra (charState (appendRel h g) 1) (charState (appendRel h g) 1)
  rw [hre, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun g _ ↦ (relSectorProj_eq_ketBra_add_nonTriv (appendRel h g)).symm

/-- Action of $\tilde\Phi^U$ on the relational identity projector $\Pi_{\mathrm{phys}}$. -/
theorem symAlgEmbed_physProj {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) (U : SystemMat G N) (hU : IsGSystemSymmetry U) :
    (symAlgEmbed M U hU ⟨physProj G N,
      mem_algSubalgebra_iff.mpr
        ⟨physProj G N, physProj_mem_physSubalgebra G N, fun _ ↦ 0, by simp⟩⟩).1 =
      physProj G (N + M) :=
  symAlgEmbedOfFun_physProj M (symCondFun hU)

/-- Expansion of $(|x\rangle\langle y|) \otimes \mathbf{1}^{(M)}$ in the split configuration
basis. -/
theorem tensorMat_ketBra_one {G : Type*} [Fintype G] [DecidableEq G] {N M : ℕ}
    (x y : Fin N → G) :
    tensorMat (ketBra (configKet x) (configKet y)) (1 : SystemMat G M) =
      ∑ m : Fin M → G,
        ketBra (configKet ((splitConfigEquiv G N M).symm (x, m)))
          (configKet ((splitConfigEquiv G N M).symm (y, m))) := by
  ext p q
  obtain ⟨⟨px, pm⟩, rfl⟩ := (splitConfigEquiv G N M).symm.surjective p
  obtain ⟨⟨qx, qm⟩, rfl⟩ := (splitConfigEquiv G N M).symm.surjective q
  rw [Matrix.sum_apply, tensorMat_apply, ketBra_apply, Matrix.one_apply]
  simp only [Equiv.apply_symm_apply]
  by_cases hpm : pm = qm
  · subst hpm; rw [Finset.sum_eq_single pm]
    · simp [ketBra_apply, configKet_apply, (splitConfigEquiv G N M).symm.injective.eq_iff,
        Prod.ext_iff]
    · intro m _ hm
      simp [ketBra_apply, configKet_apply, (splitConfigEquiv G N M).symm.injective.eq_iff,
        Prod.ext_iff, hm.symm]
    · simp
  · simp only [hpm, ↓reduceIte, mul_zero]; symm
    exact Finset.sum_eq_zero fun m _ ↦ by
      by_cases hm : pm = m
      · subst hm
        simp [ketBra_apply, configKet_apply, (splitConfigEquiv G N M).symm.injective.eq_iff,
          Prod.ext_iff, Ne.symm hpm]
      · simp [ketBra_apply, configKet_apply, (splitConfigEquiv G N M).symm.injective.eq_iff,
          Prod.ext_iff, hm]

private theorem symAlgEmbed_algProj_alignOp_zero_basis {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} [NeZero N] (M : ℕ) (U : SystemMat G N) (hU : IsGSystemSymmetry U)
    (h j : Fin (N - 1) → G) :
    symAlgEmbedFull M U hU (algProj G N (alignOp 0 (ketBra (configKet h) (configKet j)))) =
      algProj G (N + M) (tensorMat (conjAction U (alignOp 0 (ketBra (configKet h) (configKet j))))
        1) := by
  let f := symCondFun hU
  have hfU : U = condTransMat f := (condTransMat_symCondFun hU).symm
  rw [alignOp_ketBra, alignKet_configKet, alignKet_configKet, insertConfig_zero_one,
    insertConfig_zero_one]
  have hLHS : symAlgEmbedFull M U hU
      (algProj G N (ketBra (configKet (configOfRel 1 h)) (configKet (configOfRel 1 j)))) =
      ((Fintype.card G : ℂ)⁻¹) • ∑ g : Fin M → G,
        ketBra (charState (appendRel h (fun m ↦ (f h)⁻¹ * g m)) 1)
          (charState (appendRel j (fun m ↦ (f j)⁻¹ * g m)) 1) +
      if h = j then ((Fintype.card G : ℂ)⁻¹) •
        ∑ g : Fin M → G, nonTrivSectorProj (appendRel h g) else 0 := by
    rw [algProj_ketBra_configOfRel_same, map_add, map_smul,
      show symAlgEmbedFull M U hU (ketBra (charState h 1) (charState j 1)) = _ from
        symAlgEmbedOfFun_ketBra_charState M f h j]
    congr 1; split_ifs
    · rw [map_smul, show symAlgEmbedFull M U hU (nonTrivSectorProj h) = _ from
        symAlgEmbedOfFun_nonTrivSectorProj M f h]
    · rw [map_zero]
  rw [hLHS, hfU, conjAction_apply_eq, mul_ketBra, ketBra_mul, Matrix.conjTranspose_conjTranspose,
    toEuclideanLin_condTransMat_configOfRel, toEuclideanLin_condTransMat_configOfRel, mul_one,
    mul_one, tensorMat_ketBra_one, map_sum]
  have hterm (m : Fin M → G) :
      algProj G (N + M) (ketBra
        (configKet ((splitConfigEquiv G N M).symm (configOfRel (f h) h, m)))
        (configKet ((splitConfigEquiv G N M).symm (configOfRel (f j) j, m)))) =
      ((Fintype.card G : ℂ)⁻¹) •
        ketBra (charState (appendRel h (fun k ↦ (f h)⁻¹ * m k)) 1)
          (charState (appendRel j (fun k ↦ (f j)⁻¹ * m k)) 1) +
      if h = j then
        ((Fintype.card G : ℂ)⁻¹) • nonTrivSectorProj (appendRel h (fun k ↦ (f h)⁻¹ * m k))
      else 0 := by
    have hm (x : Fin (N - 1) → G) : (splitConfigEquiv G N M).symm (configOfRel (f x) x, m) =
        configOfRel (f x) (appendRel x (fun k ↦ (f x)⁻¹ * m k)) := by
      rw [← splitConfigEquiv_symm_configOfRel]; congr 2; ext k; simp [mul_comm]
    rw [hm h, hm j, algProj_ketBra_configOfRel]
    congr 1
    by_cases hhj : h = j
    · subst hhj; simp
    · simp [hhj, show appendRel h (fun k ↦ (f h)⁻¹ * m k) ≠
        appendRel j (fun k ↦ (f j)⁻¹ * m k) from fun hc ↦ hhj (appendRel_eq_iff.mp hc).1]
  rw [Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_add_distrib, ← Finset.smul_sum]
  congr 1
  by_cases hhj : h = j
  · subst hhj; simp only [↓reduceIte, ← Finset.smul_sum]; congr 1
    exact (Equiv.sum_comp (Equiv.piCongrRight fun _ : Fin M ↦ Equiv.mulLeft (f h)⁻¹)
      fun g ↦ nonTrivSectorProj (appendRel h g)).symm
  · simp [hhj]

/-- Symmetry intertwining equation for $\tilde\Phi^U$ on aligned operators. -/
theorem symAlgEmbed_algProj_alignOp_zero {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) (U : SystemMat G N) (hU : IsGSystemSymmetry U)
    (A_sub : SystemMat G (N - 1)) :
    (symAlgEmbed M U hU ⟨algProj G N (alignOp 0 A_sub), algProj_mem_algSubalgebra _⟩).1 =
      algProj G (N + M) (tensorMat (conjAction U (alignOp 0 A_sub)) 1) := by
  have hlin : alignOp (0 : Fin N) A_sub =
      ∑ h : Fin (N - 1) → G, ∑ j : Fin (N - 1) → G,
        A_sub h j • alignOp 0 (ketBra (configKet h) (configKet j)) := by
    rw [← alignOpZeroLin_apply G N A_sub]
    conv_lhs => rw [mat_eq_sum_ketBra_configKet A_sub]
    simp only [map_sum, map_smul, alignOpZeroLin_apply]
  change symAlgEmbedFull M U hU (algProj G N (alignOp 0 A_sub)) = _
  conv_lhs => rw [hlin]
  conv_rhs =>
    rw [hlin, conjAction_apply_eq]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      ← conjAction_apply_eq]
    rw [← tensorRightOne_apply]
  simp only [map_sum, map_smul, tensorRightOne_apply]
  exact Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun j _ ↦
    congrArg (A_sub h j • ·) (symAlgEmbed_algProj_alignOp_zero_basis M U hU h j)

/-! ### Uniqueness (`LemPhiU` and `LemAlternative`) -/

private theorem algProj_alignOp_zero_card_smul_ketBra {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} [NeZero N] (h j : Fin (N - 1) → G) :
    algProj G N (alignOp 0 ((Fintype.card G : ℂ) • ketBra (configKet h) (configKet j))) =
      ketBra (charState h 1) (charState j 1) +
        if h = j then nonTrivSectorProj h else 0 := by
  classical
  rw [algProj_alignOp_zero]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.sum_eq_single h]
    · rw [Finset.sum_eq_single j]
      · simp [Matrix.smul_apply, ketBra_apply, configKet_def]
      · intro j' _ hj'; simp [Matrix.smul_apply, ketBra_apply, configKet_def, hj'.symm]
      · simp
    · intro h' _ hh'
      exact Finset.sum_eq_zero fun j' _ ↦ by
        simp [Matrix.smul_apply, ketBra_apply, configKet_def, hh'.symm]
    · simp
  · by_cases hhj : h = j
    · subst hhj; simp only [↓reduceIte]; rw [Finset.sum_eq_single h]
      · simp [Matrix.smul_apply, ketBra_apply, configKet_def]
      · intro h' _ hh'; simp [Matrix.smul_apply, ketBra_apply, configKet_def, hh'.symm]
      · simp
    · simp only [hhj, ↓reduceIte]
      exact Finset.sum_eq_zero fun h' _ ↦ by
        by_cases hh' : h' = h
        · subst hh'; simp [Matrix.smul_apply, ketBra_apply, configKet_def, hhj]
        · simp [Matrix.smul_apply, ketBra_apply, configKet_def, Ne.symm hh']

/-- Uniqueness of the symmetry-indexed invariant embedding $\tilde\Phi^U$ for $N \ge 2$. -/
theorem existsUnique_symAlgEmbed {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (hN : 2 ≤ N) (M : ℕ) (U : SystemMat G N) (hU : IsGSystemSymmetry U) :
    ∃! Φ : algSubalgebra G N →⋆ₐ[ℂ] algSubalgebra G (N + M),
      ∀ A_sub : SystemMat G (N - 1),
        (Φ ⟨algProj G N (alignOp 0 A_sub), algProj_mem_algSubalgebra _⟩).1 =
          algProj G (N + M) (tensorMat (conjAction U (alignOp 0 A_sub)) 1) := by
  refine ⟨symAlgEmbed M U hU, symAlgEmbed_algProj_alignOp_zero M U hU, fun Φ hΦ ↦ ?_⟩
  have hΦ_eq (A_sub : SystemMat G (N - 1)) :
      Φ ⟨algProj G N (alignOp 0 A_sub), algProj_mem_algSubalgebra _⟩ =
        symAlgEmbed M U hU ⟨algProj G N (alignOp 0 A_sub), algProj_mem_algSubalgebra _⟩ :=
    Subtype.ext ((hΦ A_sub).trans (symAlgEmbed_algProj_alignOp_zero M U hU A_sub).symm)
  let kb (h j : Fin (N - 1) → G) : algSubalgebra G N :=
    ⟨ketBra (charState h 1) (charState j 1), ketBra_charState_mem_algSubalgebra h j⟩
  let nt (h : Fin (N - 1) → G) : algSubalgebra G N :=
    ⟨nonTrivSectorProj h, nonTrivSectorProj_mem_algSubalgebra h⟩
  have hkb_ne (h j : Fin (N - 1) → G) (hne : h ≠ j) :
      Φ (kb h j) = symAlgEmbed M U hU (kb h j) := by
    have hsub : kb h j = ⟨algProj G N (alignOp 0 ((Fintype.card G : ℂ) •
        ketBra (configKet h) (configKet j))), algProj_mem_algSubalgebra _⟩ :=
      Subtype.ext (by dsimp only [kb]; rw [algProj_alignOp_zero_card_smul_ketBra]; simp [hne])
    rw [hsub]; exact hΦ_eq _
  have hkb_diag (j : Fin (N - 1) → G) : Φ (kb j j) = symAlgEmbed M U hU (kb j j) := by
    by_cases hG : Fintype.card G ≤ 1
    · have hsub : kb j j = ⟨algProj G N (alignOp 0 ((Fintype.card G : ℂ) •
          ketBra (configKet j) (configKet j))), algProj_mem_algSubalgebra _⟩ :=
        Subtype.ext (by
          dsimp only [kb]; rw [algProj_alignOp_zero_card_smul_ketBra]
          simp [nonTrivSectorProj_eq_zero_of_card_le_one hG])
      rw [hsub]; exact hΦ_eq _
    · have _ : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (Nat.lt_of_not_le hG)
      have _ : Nonempty (Fin (N - 1)) := ⟨⟨0, by omega⟩⟩
      obtain ⟨h, hne⟩ := exists_ne j
      have hprod : star (kb h j) * kb h j = kb j j := Subtype.ext <| by
        change (ketBra (charState h 1) (charState j 1))ᴴ * ketBra (charState h 1) (charState j 1) =
          ketBra (charState j 1) (charState j 1)
        rw [ketBra_conjTranspose, ketBra_mul_ketBra, inner_charState_self, one_smul]
      rw [← hprod, map_mul, map_star, map_mul, map_star, hkb_ne h j hne]
  have hnt (j : Fin (N - 1) → G) : Φ (nt j) = symAlgEmbed M U hU (nt j) := by
    have hsum : kb j j + nt j = ⟨algProj G N (alignOp 0 ((Fintype.card G : ℂ) •
        ketBra (configKet j) (configKet j))), algProj_mem_algSubalgebra _⟩ :=
      Subtype.ext (by dsimp only [kb, nt]; rw [algProj_alignOp_zero_card_smul_ketBra]; simp)
    have hadd := hΦ_eq ((Fintype.card G : ℂ) • ketBra (configKet j) (configKet j))
    rw [← hsum, map_add, map_add, hkb_diag j] at hadd
    exact add_left_cancel hadd
  ext ⟨M₀, hM₀⟩ x y
  rcases mem_algSubalgebra_iff.mp hM₀ with ⟨B, hB, a, rfl⟩
  have hsub : (⟨B + ∑ h : Fin (N - 1) → G, a h • nonTrivSectorProj h, hM₀⟩ : algSubalgebra G N) =
      (∑ h : Fin (N - 1) → G, ∑ j : Fin (N - 1) → G,
        ⟪charState h 1, Matrix.toEuclideanLin B (charState j 1)⟫_ℂ • kb h j) +
      ∑ h : Fin (N - 1) → G, a h • nt h := by
    apply Subtype.ext; dsimp only [kb, nt]
    conv_lhs => rw [physSubalgebra_eq_sum_ketBra hB]
    simp
  have heq : Φ ⟨B + ∑ h, a h • nonTrivSectorProj h, hM₀⟩ =
      symAlgEmbed M U hU ⟨B + ∑ h, a h • nonTrivSectorProj h, hM₀⟩ := by
    rw [hsub]; simp only [map_add, map_sum, map_smul]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun j _ ↦
      congrArg (_ • ·) ?_) (Finset.sum_congr rfl fun h _ ↦ by rw [hnt h])
    by_cases hhj : h = j
    · subst hhj; exact hkb_diag h
    · exact hkb_ne h j hhj
  exact congrArg (fun Z : algSubalgebra G (N + M) ↦ Z.1 x y) heq

/-- The particle-$1$ invariant embedding $\tilde\Phi^{(1)} = \tilde\Phi^{\mathbf{1}}$. -/
noncomputable def firstParticleAlgEmbed (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) :
    algSubalgebra G N →⋆ₐ[ℂ] algSubalgebra G (N + M) :=
  symAlgEmbed M 1 (isGSystemSymmetry_one G N)

/-- Defining equality of `firstParticleAlgEmbed`. -/
theorem firstParticleAlgEmbed_def (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) :
    firstParticleAlgEmbed G M = symAlgEmbed M (1 : SystemMat G N) (isGSystemSymmetry_one G N) := by
  rfl

/-- Action of $\tilde\Phi^{(1)}$ on $|\mathbf{h};\mathbf{1}\rangle\langle\mathbf{j};\mathbf{1}|$. -/
theorem firstParticleAlgEmbed_ketBra_charState {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} [NeZero N] (M : ℕ) (h j : Fin (N - 1) → G) :
    (firstParticleAlgEmbed G M
      ⟨ketBra (charState h 1) (charState j 1), ketBra_charState_mem_algSubalgebra h j⟩).1 =
      ∑ g : Fin M → G, ketBra (charState (appendRel h g) 1) (charState (appendRel j g) 1) := by
  rw [firstParticleAlgEmbed_def, symAlgEmbed_ketBra_charState, symCondFun_one]; simp

/-- Action of $\tilde\Phi^{(1)}$ on diagonal projectors
$|\mathbf{h};\mathbf{1}\rangle\langle\mathbf{h};\mathbf{1}|$. -/
theorem firstParticleAlgEmbed_ketBra_charState_diag {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} [NeZero N] (M : ℕ) (h : Fin (N - 1) → G) :
    (firstParticleAlgEmbed G M
      ⟨ketBra (charState h 1) (charState h 1), ketBra_charState_mem_algSubalgebra h h⟩).1 =
      ∑ g : Fin M → G, ketBra (charState (appendRel h g) 1) (charState (appendRel h g) 1) :=
  firstParticleAlgEmbed_ketBra_charState M h h

/-- Action of $\tilde\Phi^{(1)}$ on $\Pi_{\mathbf{h};\chi\neq\mathbf{1}}$. -/
theorem firstParticleAlgEmbed_nonTrivSectorProj {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} [NeZero N] (M : ℕ) (h : Fin (N - 1) → G) :
    (firstParticleAlgEmbed G M ⟨nonTrivSectorProj h, nonTrivSectorProj_mem_algSubalgebra h⟩).1 =
      ∑ g : Fin M → G, nonTrivSectorProj (appendRel h g) :=
  symAlgEmbed_nonTrivSectorProj M 1 (isGSystemSymmetry_one G N) h

/-- Action of $\tilde\Phi^{(1)}$ on relative-sector projectors $\Pi_{\mathbf{h}}$. -/
theorem firstParticleAlgEmbed_relSectorProj {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} [NeZero N] (M : ℕ) (h : Fin (N - 1) → G) :
    (firstParticleAlgEmbed G M ⟨relSectorProj h, relSectorProj_mem_algSubalgebra h⟩).1 =
      ∑ g : Fin M → G, relSectorProj (appendRel h g) :=
  symAlgEmbed_relSectorProj M 1 (isGSystemSymmetry_one G N) h

/-- Action of $\tilde\Phi^{(1)}$ on the relational projector $\Pi_{\mathrm{phys}}$. -/
theorem firstParticleAlgEmbed_physProj (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) :
    (firstParticleAlgEmbed G M ⟨physProj G N,
      mem_algSubalgebra_iff.mpr
        ⟨physProj G N, physProj_mem_physSubalgebra G N, fun _ ↦ 0, by simp⟩⟩).1 =
      physProj G (N + M) :=
  symAlgEmbed_physProj M 1 (isGSystemSymmetry_one G N)

/-- Intertwining property of $\tilde\Phi^{(1)}$ on particle-$1$ aligned operators. -/
theorem firstParticleAlgEmbed_algProj_alignOp_zero {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} [NeZero N] (M : ℕ) (A_sub : SystemMat G (N - 1)) :
    (firstParticleAlgEmbed G M
      ⟨algProj G N (alignOp 0 A_sub), algProj_mem_algSubalgebra _⟩).1 =
      algProj G (N + M) (tensorMat (alignOp 0 A_sub) 1) := by
  simpa [firstParticleAlgEmbed_def, conjAction_apply_eq] using
    symAlgEmbed_algProj_alignOp_zero M (1 : SystemMat G N) (isGSystemSymmetry_one G N) A_sub

/-- Uniqueness of the particle-$1$ invariant embedding $\tilde\Phi^{(1)}$ for $N \ge 2$. -/
theorem existsUnique_firstParticleAlgEmbed {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} [NeZero N] (hN : 2 ≤ N) (M : ℕ) :
    ∃! Φ : algSubalgebra G N →⋆ₐ[ℂ] algSubalgebra G (N + M),
      ∀ A_sub : SystemMat G (N - 1),
        (Φ ⟨algProj G N (alignOp 0 A_sub), algProj_mem_algSubalgebra _⟩).1 =
          algProj G (N + M) (tensorMat (alignOp 0 A_sub) 1) := by
  simpa [firstParticleAlgEmbed_def, conjAction_apply_eq] using
    existsUnique_symAlgEmbed hN M (1 : SystemMat G N) (isGSystemSymmetry_one G N)

/-- Lemmas 27 and 28 sharpness at $N = 1$ (`qrf.tex:947, 974`): for every nontrivial finite abelian
group $\mathcal{G}$ and every $M \in \mathbb{N}$, uniqueness of the unital embedding $\tilde\Phi^U$
fails at $N = 1$ because every aligned operator $\Pi_{\mathrm{alg}}^{(1)}(\hat e_1 \otimes A)$ is a
scalar multiple of $\mathbf{1}$, so the scalar-projection `⋆`-homomorphism also satisfies the
intertwining relation while disagreeing with $\tilde\Phi^U$ on $\Pi_{\mathrm{phys}}^{(1)}$. -/
theorem exists_ne_symAlgEmbed_one {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    [Nontrivial G] (M : ℕ) (U : SystemMat G 1) (hU : IsGSystemSymmetry U) :
    ∃ Φ : algSubalgebra G 1 →⋆ₐ[ℂ] algSubalgebra G (1 + M),
      Φ ≠ symAlgEmbed M U hU ∧
      ∀ A_sub : SystemMat G (1 - 1),
        (Φ ⟨algProj G 1 (alignOp 0 A_sub), algProj_mem_algSubalgebra _⟩).1 =
          algProj G (1 + M) (tensorMat (conjAction U (alignOp 0 A_sub)) 1) := by
  classical
  let e : SystemSpace G 1 := charState (N := 1) Fin.elim0 1
  have he_norm : ⟪e, e⟫_ℂ = 1 := inner_charState_self (N := 1) Fin.elim0 1
  have huniq : (Finset.univ : Finset (Fin 0 → G)) = {Fin.elim0} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext i; exact Fin.elim0 i
  have hact (X : algSubalgebra G 1) :
      Matrix.toEuclideanLin X.1 e = ⟪e, Matrix.toEuclideanLin X.1 e⟫_ℂ • e := by
    rcases mem_algSubalgebra_iff.mp X.2 with ⟨B, hB, a, hX⟩
    have hnt_e : Matrix.toEuclideanLin (nonTrivSectorProj (N := 1) Fin.elim0) e = 0 := by
      rw [nonTrivSectorProj_def, map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun χ hχ ↦ ?_
      rw [toEuclideanLin_ketBra, inner_charState_of_ne (Or.inr (Finset.mem_erase.mp hχ).1),
        zero_smul]
    have hB_eq : B = ⟪e, Matrix.toEuclideanLin B e⟫_ℂ • ketBra e e := by
      conv_lhs => rw [physSubalgebra_eq_sum_ketBra hB, huniq, Finset.sum_singleton,
        Finset.sum_singleton]
    have hXe : Matrix.toEuclideanLin X.1 e = ⟪e, Matrix.toEuclideanLin B e⟫_ℂ • e := by
      rw [hX, huniq, Finset.sum_singleton, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, hnt_e, smul_zero, add_zero]
      conv_lhs => rw [hB_eq]
      rw [map_smul, LinearMap.smul_apply, toEuclideanLin_ketBra, he_norm, one_smul]
    rw [hXe, inner_smul_right, he_norm, mul_one]
  let coeff (X : algSubalgebra G 1) : ℂ := ⟪e, Matrix.toEuclideanLin X.1 e⟫_ℂ
  let Φ : algSubalgebra G 1 →⋆ₐ[ℂ] algSubalgebra G (1 + M) :=
    { toFun := fun X ↦ coeff X • (1 : algSubalgebra G (1 + M))
      map_one' := by
        simp only [coeff, OneMemClass.coe_one, toEuclideanLin_one, he_norm, one_smul]
      map_mul' := fun X Y ↦ by
        have hXY : coeff (X * Y) = coeff X * coeff Y := by
          change ⟪e, Matrix.toEuclideanLin (X.1 * Y.1) e⟫_ℂ = coeff X * coeff Y
          rw [toEuclideanLin_mul_apply, hact Y, map_smul, hact X, smul_smul, inner_smul_right,
            he_norm, mul_one]
          exact mul_comm _ _
        rw [hXY, mul_smul, smul_mul_smul_comm, mul_one, mul_smul]
      map_zero' := by
        simp only [coeff, ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply,
          inner_zero_right, zero_smul]
      map_add' := fun X Y ↦ by
        have hXY : coeff (X + Y) = coeff X + coeff Y := by
          change ⟪e, Matrix.toEuclideanLin (X.1 + Y.1) e⟫_ℂ = coeff X + coeff Y
          rw [map_add, LinearMap.add_apply, inner_add_right]
        rw [hXY, add_smul]
      commutes' := fun c ↦ by
        have hc : coeff (algebraMap ℂ (algSubalgebra G 1) c) = c := by
          rw [Algebra.algebraMap_eq_smul_one]
          change ⟪e, Matrix.toEuclideanLin (c • (1 : SystemMat G 1)) e⟫_ℂ = c
          rw [map_smul, LinearMap.smul_apply, toEuclideanLin_one, inner_smul_right, he_norm,
            mul_one]
        rw [hc, Algebra.algebraMap_eq_smul_one]
      map_star' := fun X ↦ by
        have hX : coeff (star X) = star (coeff X) := by
          change ⟪e, Matrix.toEuclideanLin X.1ᴴ e⟫_ℂ = star ⟪e, Matrix.toEuclideanLin X.1 e⟫_ℂ
          rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
            ← inner_conj_symm, RCLike.star_def]
        rw [hX, star_smul, star_one] }
  refine ⟨Φ, ?_, fun A_sub ↦ ?_⟩
  · intro heq
    let p : algSubalgebra G 1 := ⟨physProj G 1, mem_algSubalgebra_iff.mpr
      ⟨physProj G 1, physProj_mem_physSubalgebra G 1, fun _ ↦ 0, by simp⟩⟩
    have hp_val := congrArg (fun F : algSubalgebra G 1 →⋆ₐ[ℂ] algSubalgebra G (1 + M) ↦ (F p).1)
      heq
    have hΦp : (Φ p).1 = (1 : SystemMat G (1 + M)) := by
      have hcp : coeff p = 1 := by
        change ⟪e, Matrix.toEuclideanLin (physProj G 1) (charState (N := 1) Fin.elim0 1)⟫_ℂ = 1
        rw [toEuclideanLin_physProj_charState]
        simp only [↓reduceIte]
        exact he_norm
      change coeff p • (1 : SystemMat G (1 + M)) = 1
      rw [hcp, one_smul]
    have hsym_p : (symAlgEmbed M U hU p).1 = physProj G (1 + M) := symAlgEmbed_physProj M U hU
    rw [hΦp, hsym_p] at hp_val
    have _ : Nontrivial (MulChar G ℂ) :=
      Fintype.one_lt_card_iff_nontrivial.mp
        (by rw [card_mulChar_complex]; exact Fintype.one_lt_card)
    obtain ⟨χ, hχne⟩ := exists_ne (1 : MulChar G ℂ)
    have hv := congrArg (fun Z : SystemMat G (1 + M) ↦
      Matrix.toEuclideanLin Z (charState (N := 1 + M) (fun _ ↦ 1) χ)) hp_val
    rw [toEuclideanLin_one, toEuclideanLin_physProj_charState] at hv
    simp only [hχne, ↓reduceIte] at hv
    have hn := norm_charState (G := G) (N := 1 + M) (fun _ ↦ 1) χ
    rw [hv, norm_zero] at hn
    exact zero_ne_one hn
  · have hA : A_sub = A_sub Fin.elim0 Fin.elim0 • ketBra (configKet Fin.elim0)
        (configKet Fin.elim0) := by
      ext x y
      have hx : x = Fin.elim0 := funext fun i ↦ Fin.elim0 i
      have hy : y = Fin.elim0 := funext fun i ↦ Fin.elim0 i
      subst hx; subst hy
      simp only [Matrix.smul_apply, ketBra_apply, configKet_apply_self, star_one, mul_one,
        smul_eq_mul]
    have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have h1 : algProj G 1 (alignOp 0 (ketBra (configKet Fin.elim0) (configKet Fin.elim0))) =
        (Fintype.card G : ℂ)⁻¹ • (1 : SystemMat G 1) := by
      have hscaled := algProj_alignOp_zero_card_smul_ketBra (G := G) (N := 1) Fin.elim0 Fin.elim0
      simp only [↓reduceIte] at hscaled
      have hsum : ketBra (charState (N := 1) Fin.elim0 1) (charState (N := 1) Fin.elim0 1) +
          nonTrivSectorProj (N := 1) Fin.elim0 = (1 : SystemMat G 1) := by
        have hp := physProj_add_sum_nonTrivSectorProj G 1
        rw [physProj_def, huniq, Finset.sum_singleton, Finset.sum_singleton] at hp
        exact hp
      rw [hsum, alignOp_smul, map_smul] at hscaled
      have hinv := congrArg ((Fintype.card G : ℂ)⁻¹ • ·) hscaled
      simpa only [smul_smul, inv_mul_cancel₀ hcard, one_smul] using hinv
    have hscalar : (⟨algProj G 1 (alignOp 0 A_sub), algProj_mem_algSubalgebra _⟩ :
        algSubalgebra G 1) =
        (A_sub Fin.elim0 Fin.elim0 * (Fintype.card G : ℂ)⁻¹) • (1 : algSubalgebra G 1) := by
      apply Subtype.ext
      change algProj G 1 (alignOp 0 A_sub) =
        (A_sub Fin.elim0 Fin.elim0 * (Fintype.card G : ℂ)⁻¹) • (1 : SystemMat G 1)
      conv_lhs => rw [hA]
      rw [alignOp_smul, map_smul, h1, smul_smul]
    rw [hscalar, map_smul, map_one, ← symAlgEmbed_algProj_alignOp_zero M U hU A_sub,
      hscalar, map_smul, map_one]

/-- Lemma 27 sharpness at $N = 1$ (`qrf.tex:947`): for every nontrivial finite abelian group
$\mathcal{G}$ and every $M \in \mathbb{N}$, uniqueness of the particle-$1$ embedding
$\tilde\Phi^{(1)}$ fails at $N = 1$. -/
theorem exists_ne_firstParticleAlgEmbed_one {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    [Nontrivial G] (M : ℕ) :
    ∃ Φ : algSubalgebra G 1 →⋆ₐ[ℂ] algSubalgebra G (1 + M),
      Φ ≠ firstParticleAlgEmbed G M ∧
      ∀ A_sub : SystemMat G (1 - 1),
        (Φ ⟨algProj G 1 (alignOp 0 A_sub), algProj_mem_algSubalgebra _⟩).1 =
          algProj G (1 + M) (tensorMat (alignOp 0 A_sub) 1) := by
  simpa only [firstParticleAlgEmbed_def, conjAction_apply_eq, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one] using
    exists_ne_symAlgEmbed_one M (1 : SystemMat G 1) (isGSystemSymmetry_one G 1)

/-! ### Complete positivity and unitality of $\Phi^U$ (`qrf.tex:986`) -/

private def rectKetBra {ι κ : Type*} (ψ : EuclideanSpace ℂ ι) (φ : EuclideanSpace ℂ κ) :
    Matrix ι κ ℂ :=
  Matrix.of fun x y ↦ ψ x * star (φ y)

private theorem rectKetBra_conjTranspose {ι κ : Type*} (ψ : EuclideanSpace ℂ ι)
    (φ : EuclideanSpace ℂ κ) :
    (rectKetBra ψ φ)ᴴ = rectKetBra φ ψ := by
  ext x y; simp [rectKetBra, mul_comm]

private theorem rectKetBra_mul_mat_mul_rectKetBra {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (φ₁ φ₂ : EuclideanSpace ℂ κ) (ψ₁ ψ₂ : EuclideanSpace ℂ ι) (X : Matrix ι ι ℂ) :
    rectKetBra φ₁ ψ₁ * X * rectKetBra ψ₂ φ₂ =
      ⟪ψ₁, Matrix.toEuclideanLin X ψ₂⟫_ℂ • ketBra φ₁ φ₂ := by
  have hinner : ⟪ψ₁, Matrix.toEuclideanLin X ψ₂⟫_ℂ =
      ∑ x₂ : ι, ∑ x₁ : ι, star (ψ₁ x₁) * X x₁ x₂ * ψ₂ x₂ := by
    rw [PiLp.inner_apply]
    have hterm (x₁ : ι) : ⟪ψ₁ x₁, (Matrix.toEuclideanLin X ψ₂) x₁⟫_ℂ =
        ∑ x₂ : ι, star (ψ₁ x₁) * X x₁ x₂ * ψ₂ x₂ := by
      change (X *ᵥ ψ₂.ofLp) x₁ * (starRingEnd ℂ) (ψ₁ x₁) = _
      rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x₂ _ ↦ by rw [← RCLike.star_def]; ring
    rw [Finset.sum_congr rfl fun x₁ _ ↦ hterm x₁, Finset.sum_comm]
  ext y₁ y₂
  simp only [Matrix.mul_apply, rectKetBra, Matrix.of_apply, Matrix.smul_apply, ketBra_apply,
    smul_eq_mul, hinner, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x₂ _ ↦ Finset.sum_congr rfl fun x₁ _ ↦ by ring

private noncomputable def symAlgKraus {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) (U : SystemMat G N) (hU : IsGSystemSymmetry U) :
    (Fin M → G) ⊕ ((Fin (N - 1) → G) × (Fin M → G) × MulChar G ℂ × MulChar G ℂ) →
      CStarMatrix (Fin N → G) (Fin (N + M) → G) ℂ
  | Sum.inl g =>
      CStarMatrix.ofMatrix (∑ h : Fin (N - 1) → G,
        rectKetBra (charState h 1)
          (charState (appendRel h (fun m ↦ (symCondFun hU h)⁻¹ * g m)) 1))
  | Sum.inr (h, g, χ, χ') =>
      let _ := Classical.decEq (MulChar G ℂ)
      if ¬ Fintype.card G ≤ 1 ∧ χ ≠ 1 ∧ χ' ≠ 1 then
        CStarMatrix.ofMatrix (((Real.sqrt ((Fintype.card G : ℝ) - 1) : ℂ)⁻¹) •
          rectKetBra (charState h χ) (charState (appendRel h g) χ'))
      else 0

/-- Completely positive unital extension $\Phi^U = \tilde\Phi^U \circ \Pi_{\mathrm{alg}}^{(N)} :
M_{|\mathcal{G}|^N}(\mathbb{C}) \to_{\mathrm{CP}} M_{|\mathcal{G}|^{N+M}}(\mathbb{C})$. -/
noncomputable def symAlgChannelCP {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) (U : SystemMat G N) (hU : IsGSystemSymmetry U) :
    CStarMatrix (Fin N → G) (Fin N → G) ℂ →CP
      CStarMatrix (Fin (N + M) → G) (Fin (N + M) → G) ℂ :=
  CStarMatrix.krausMap (symAlgKraus M U hU)

private theorem ofMatrix_symm_krausTerm {n m : Type*} [Fintype n]
    (K : CStarMatrix n m ℂ) (X : CStarMatrix n n ℂ) :
    CStarMatrix.ofMatrix.symm (K.conjTranspose * X * K) =
      (CStarMatrix.ofMatrix.symm K)ᴴ * CStarMatrix.ofMatrix.symm X *
        CStarMatrix.ofMatrix.symm K := rfl

private theorem ofMatrix_symm_sum {ι n : Type*} [Fintype ι] (f : ι → CStarMatrix n n ℂ) :
    CStarMatrix.ofMatrix.symm (∑ i : ι, f i) = ∑ i : ι, CStarMatrix.ofMatrix.symm (f i) := by
  ext a b; simp [CStarMatrix.sum_apply, Matrix.sum_apply]

private theorem symAlgChannelCP_inr_sum {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) (U : SystemMat G N) (hU : IsGSystemSymmetry U)
    (X : CStarMatrix (Fin N → G) (Fin N → G) ℂ) :
    ∑ p : (Fin (N - 1) → G) × (Fin M → G) × MulChar G ℂ × MulChar G ℂ,
      CStarMatrix.ofMatrix.symm
        ((symAlgKraus M U hU (Sum.inr p)).conjTranspose * X * symAlgKraus M U hU (Sum.inr p)) =
      if Fintype.card G ≤ 1 then 0
      else ∑ h : Fin (N - 1) → G,
        ((((Fintype.card G : ℂ) - 1)⁻¹ *
          (nonTrivSectorProj h * CStarMatrix.ofMatrix.symm X).trace) •
            ∑ g : Fin M → G, nonTrivSectorProj (appendRel h g)) := by
  classical
  let X₀ := CStarMatrix.ofMatrix.symm X
  simp_rw [Fintype.sum_prod_type]
  by_cases hG : Fintype.card G ≤ 1
  · simp only [hG, ↓reduceIte]
    refine Finset.sum_eq_zero fun h _ ↦ Finset.sum_eq_zero fun g _ ↦
      Finset.sum_eq_zero fun χ _ ↦ Finset.sum_eq_zero fun χ' _ ↦ ?_
    have hk : symAlgKraus M U hU (Sum.inr (h, g, χ, χ')) = 0 := by simp [symAlgKraus, hG]
    rw [hk, CStarMatrix.mul_zero]; rfl
  · simp only [hG, ↓reduceIte]
    have hpos : (0 : ℝ) ≤ (Fintype.card G : ℝ) - 1 :=
      sub_nonneg.mpr (by exact_mod_cast (Nat.lt_of_not_le hG).le)
    have hc : star ((Real.sqrt ((Fintype.card G : ℝ) - 1) : ℂ)⁻¹) *
        ((Real.sqrt ((Fintype.card G : ℝ) - 1) : ℂ)⁻¹) = ((Fintype.card G : ℂ) - 1)⁻¹ := by
      have hsq : (Real.sqrt ((Fintype.card G : ℝ) - 1) : ℂ) *
          (Real.sqrt ((Fintype.card G : ℝ) - 1) : ℂ) = (Fintype.card G : ℂ) - 1 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos, Complex.ofReal_sub,
          Complex.ofReal_natCast, Complex.ofReal_one]
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, hsq]
    have hterm (h : Fin (N - 1) → G) (g : Fin M → G) (χ χ' : MulChar G ℂ) :
        CStarMatrix.ofMatrix.symm
          ((symAlgKraus M U hU (Sum.inr (h, g, χ, χ'))).conjTranspose * X *
            symAlgKraus M U hU (Sum.inr (h, g, χ, χ'))) =
        (if χ ≠ 1 then (((Fintype.card G : ℂ) - 1)⁻¹ *
            ⟪charState h χ, Matrix.toEuclideanLin X₀ (charState h χ)⟫_ℂ) else 0) •
          (if χ' ≠ 1 then ketBra (charState (appendRel h g) χ') (charState (appendRel h g) χ')
            else 0) := by
      by_cases hχ : χ ≠ 1 ∧ χ' ≠ 1
      · have hk : CStarMatrix.ofMatrix.symm (symAlgKraus M U hU (Sum.inr (h, g, χ, χ'))) =
            ((Real.sqrt ((Fintype.card G : ℝ) - 1) : ℂ)⁻¹) •
              rectKetBra (charState h χ) (charState (appendRel h g) χ') := by
          simp [symAlgKraus, hG, hχ.1, hχ.2]
        rw [ofMatrix_symm_krausTerm, hk, Matrix.conjTranspose_smul, Matrix.smul_mul,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, rectKetBra_conjTranspose,
          rectKetBra_mul_mat_mul_rectKetBra, smul_smul]
        simp [hχ.1, hχ.2]; rfl
      · have hk : symAlgKraus M U hU (Sum.inr (h, g, χ, χ')) = 0 := by simp [symAlgKraus, hG, hχ]
        have h0 : (if χ ≠ 1 then (((Fintype.card G : ℂ) - 1)⁻¹ *
            ⟪charState h χ, Matrix.toEuclideanLin X₀ (charState h χ)⟫_ℂ) else 0) •
          (if χ' ≠ 1 then ketBra (charState (appendRel h g) χ') (charState (appendRel h g) χ')
            else 0) = 0 := by
          rcases not_and_or.mp hχ with h1 | h1 <;> simp [h1]
        rw [hk, h0, CStarMatrix.mul_zero]; rfl
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    have htr : (nonTrivSectorProj h * X₀).trace =
        ∑ χ : MulChar G ℂ, if χ ≠ 1 then
          ⟪charState h χ, Matrix.toEuclideanLin X₀ (charState h χ)⟫_ℂ else 0 := by
      rw [← nonTrivSectorProj_conjTranspose h, ← hsInner_def, nonTrivSectorProj_def]
      dsimp only
      change hsInner (∑ χ ∈ Finset.univ.erase (1 : MulChar G ℂ),
        ketBra (charState h χ) (charState h χ)) X₀ = _
      rw [hsInner_def, Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum,
        ← Finset.sum_filter, Finset.filter_ne']
      exact Finset.sum_congr rfl fun χ _ ↦ by rw [← hsInner_def, hsInner_ketBra_left]
    have hsum_g (g : Fin M → G) : ∑ χ : MulChar G ℂ, ∑ χ' : MulChar G ℂ,
        CStarMatrix.ofMatrix.symm
          ((symAlgKraus M U hU (Sum.inr (h, g, χ, χ'))).conjTranspose * X *
            symAlgKraus M U hU (Sum.inr (h, g, χ, χ'))) =
        (((Fintype.card G : ℂ) - 1)⁻¹ * (nonTrivSectorProj h * X₀).trace) •
          nonTrivSectorProj (appendRel h g) := by
      simp_rw [hterm h g, ← Finset.smul_sum, ← Finset.sum_smul]
      refine congrArg₂ (· • ·) ?_ ?_
      · rw [htr, Finset.mul_sum]; exact Finset.sum_congr rfl fun χ _ ↦ by split_ifs <;> simp
      · rw [← Finset.sum_filter, Finset.filter_ne', nonTrivSectorProj_def]
    rw [Finset.sum_congr rfl fun g _ ↦ hsum_g g, Finset.smul_sum]

/-- The underlying linear map of `symAlgChannelCP M U hU` agrees with `symAlgEmbedFull M U hU`. -/
theorem symAlgChannelCP_apply {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) (U : SystemMat G N) (hU : IsGSystemSymmetry U)
    (X : CStarMatrix (Fin N → G) (Fin N → G) ℂ) :
    CStarMatrix.ofMatrix.symm (symAlgChannelCP M U hU X) =
      symAlgEmbedFull M U hU (CStarMatrix.ofMatrix.symm X) := by
  classical
  let X₀ := CStarMatrix.ofMatrix.symm X
  rw [symAlgChannelCP, CStarMatrix.krausMap_apply, ofMatrix_symm_sum, Fintype.sum_sum_type,
    symAlgEmbedFull_apply]
  congr 1
  · have hinl (g : Fin M → G) :
        CStarMatrix.ofMatrix.symm
          ((symAlgKraus M U hU (Sum.inl g)).conjTranspose * X * symAlgKraus M U hU (Sum.inl g)) =
          ∑ h : Fin (N - 1) → G, ∑ j : Fin (N - 1) → G,
            ⟪charState h 1, Matrix.toEuclideanLin X₀ (charState j 1)⟫_ℂ •
              ketBra (charState (appendRel h (fun m ↦ (symCondFun hU h)⁻¹ * g m)) 1)
                (charState (appendRel j (fun m ↦ (symCondFun hU j)⁻¹ * g m)) 1) := by
      rw [ofMatrix_symm_krausTerm]
      change (∑ h, rectKetBra (charState h 1)
          (charState (appendRel h (fun m ↦ (symCondFun hU h)⁻¹ * g m)) 1))ᴴ * X₀ *
        (∑ j, rectKetBra (charState j 1)
          (charState (appendRel j (fun m ↦ (symCondFun hU j)⁻¹ * g m)) 1)) = _
      rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [Matrix.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [rectKetBra_conjTranspose, rectKetBra_mul_mat_mul_rectKetBra]
    rw [Finset.sum_congr rfl fun g _ ↦ hinl g, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.smul_sum]
  · exact symAlgChannelCP_inr_sum M U hU X

/-- The completely positive channel $\Phi^U$ is unital: $\Phi^U(\mathbf{1}) = \mathbf{1}$. -/
@[simp]
theorem symAlgChannelCP_one {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (M : ℕ) (U : SystemMat G N) (hU : IsGSystemSymmetry U) :
    symAlgChannelCP M U hU 1 = 1 := by
  apply CStarMatrix.ofMatrix.symm.injective
  rw [symAlgChannelCP_apply]
  have h1 : (CStarMatrix.ofMatrix.symm (1 : CStarMatrix (Fin N → G) (Fin N → G) ℂ)) = 1 := by
    ext i j; simp [CStarMatrix.one_apply, Matrix.one_apply]
  have h2 : (CStarMatrix.ofMatrix.symm (1 : CStarMatrix (Fin (N + M) → G) (Fin (N + M) → G) ℂ)) =
      1 := by
    ext i j; simp [CStarMatrix.one_apply, Matrix.one_apply]
  rw [h1, h2, symAlgEmbedFull_one]

end Papers.arxiv_2011_01951
