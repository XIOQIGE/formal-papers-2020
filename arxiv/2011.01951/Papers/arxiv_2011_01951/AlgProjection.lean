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

/-!
# Alignable-Subalgebra Projection $\Pi_{\mathrm{alg}}$ and Sector Basis API

This module establishes the Hilbert-Schmidt orthogonal projection properties of
$\Pi_{\mathrm{alg}}$ onto $\mathcal{A}_{\mathrm{alg}}$ (`qrf.tex:828-831, 959-961`), together with
the conditional-translation profile `symCondFun` for $U \in \mathcal{U}_{\mathrm{sym}}$ and
explicit formulas for $\Pi_{\mathrm{alg}}$ on configuration ket-bras and aligned operators.

## Main declarations

* `Papers.arxiv_2011_01951.algProj_mem_algSubalgebra`,
  `Papers.arxiv_2011_01951.algProj_eq_self_iff`,
  `Papers.arxiv_2011_01951.algProj_idem`,
  `Papers.arxiv_2011_01951.algProj_conjTranspose`,
  `Papers.arxiv_2011_01951.hsAdjoint_algProj`,
  `Papers.arxiv_2011_01951.invTwirlSym_comp_algProj`,
  `Papers.arxiv_2011_01951.algProj_comp_invTwirlSym`: orthogonal projection properties of
  $\Pi_{\mathrm{alg}}$ onto $\mathcal{A}_{\mathrm{alg}}$.
* `Papers.arxiv_2011_01951.algProj_ketBra_configOfRel`,
  `Papers.arxiv_2011_01951.algProj_ketBra_configOfRel_same`,
  `Papers.arxiv_2011_01951.algProj_alignOp_zero`: explicit action of $\Pi_{\mathrm{alg}}$ on
  configuration ket-bras and particle-$1$ aligned operators.
* `Papers.arxiv_2011_01951.symCondFun`,
  `Papers.arxiv_2011_01951.relSectorProj_mem_algSubalgebra`:
  conditional-translation profiles and relative-sector projectors in $\mathcal{A}_{\mathrm{alg}}$.

## Source correspondence

* `arXiv:2011.01951` (*Quantum* 5, 530 (2021)) (`qrf.tex:828-831, 959-961`): $\Pi_{\mathrm{alg}}$
  properties and
  equation `eqProjProof`.
-/

public section

namespace Papers.arxiv_2011_01951

open scoped InnerProductSpace Matrix ComplexOrder

private local instance instNeZeroAddLeft {n : ℕ} (m : ℕ) [NeZero n] : NeZero (n + m) :=
  ⟨by have := NeZero.ne n; omega⟩

/-! ### Orthogonal projection API for $\Pi_{\mathrm{alg}}$ (`qrf.tex:831, 959-961`) -/

theorem card_sub_one_ne_zero {G : Type*} [Fintype G] (hG : ¬ Fintype.card G ≤ 1) :
    (Fintype.card G : ℂ) - 1 ≠ 0 := by
  have h1 : 1 < Fintype.card G := Nat.lt_of_not_le hG
  intro hc
  have heq : (Fintype.card G : ℂ) = 1 := sub_eq_zero.mp hc
  have : Fintype.card G = 1 := by exact_mod_cast heq
  omega

theorem nonTrivSectorProj_eq_zero_of_card_le_one {G : Type*} [CommGroup G] [Fintype G]
    {N : ℕ} (hG : Fintype.card G ≤ 1) (h : Fin (N - 1) → G) :
    nonTrivSectorProj h = (0 : SystemMat G N) := by
  classical
  rw [nonTrivSectorProj_def]
  dsimp only
  refine Finset.sum_eq_zero fun χ hχ ↦ ?_
  have hne : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
  have hcard : Fintype.card (MulChar G ℂ) ≤ 1 := by simpa [card_mulChar_complex] using hG
  have hsub := Fintype.card_le_one_iff_subsingleton.mp hcard
  exact absurd (hsub.elim χ 1) hne

theorem trace_nonTrivSectorProj {G : Type*} [CommGroup G] [Fintype G]
    {N : ℕ} [NeZero N] (h : Fin (N - 1) → G) :
    (nonTrivSectorProj h).trace = (Fintype.card G : ℂ) - 1 := by
  classical
  rw [nonTrivSectorProj_def]
  dsimp only
  rw [Matrix.trace_sum, Finset.sum_congr rfl fun χ _ ↦ by rw [trace_ketBra, inner_charState_self],
    Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, card_mulChar_complex, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

theorem trace_nonTrivSectorProj_mul {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} [NeZero N] (h₁ h₂ : Fin (N - 1) → G) :
    (nonTrivSectorProj h₁ * nonTrivSectorProj h₂).trace =
      if h₁ = h₂ then (Fintype.card G : ℂ) - 1 else 0 := by
  rw [nonTrivSectorProj_mul_nonTrivSectorProj]
  split_ifs <;> simp [trace_nonTrivSectorProj]

theorem mem_invSubalgebra_of_mem_algSubalgebra {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} [NeZero N] {A : SystemMat G N} (hA : A ∈ algSubalgebra G N) :
    A ∈ invSubalgebra G N := by
  rcases mem_algSubalgebra_iff.mp hA with ⟨B, hB, a, rfl⟩
  refine add_mem (physSubalgebra_le_invSubalgebra hB)
    (Subalgebra.sum_mem _ fun h _ ↦ Subalgebra.smul_mem _ ?_ _)
  rw [nonTrivSectorProj_def]
  dsimp only
  exact Subalgebra.sum_mem _ fun χ _ ↦ ketBra_charState_self_mem_invSubalgebra h χ

theorem physProj_mul_mem_physSubalgebra {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} (X : SystemMat G N) :
    physProj G N * X * physProj G N ∈ physSubalgebra G N := by
  have hP := mem_physSubalgebra_iff.mp (physProj_mem_physSubalgebra G N)
  rw [mem_physSubalgebra_iff]
  refine ⟨fun ψ ↦ ?_, fun ψ hψ ↦ ?_⟩
  · rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]; exact hP.1 _
  · rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, hP.2 ψ hψ, map_zero, map_zero]

theorem mat_eq_sum_ketBra_configKet {G : Type*} [Fintype G] {N : ℕ} (A : SystemMat G N) :
    A = ∑ h : Fin N → G, ∑ j : Fin N → G, A h j • ketBra (configKet h) (configKet j) := by
  classical
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single a]
  · rw [Matrix.sum_apply, Finset.sum_eq_single b]
    · simp
    · intro j _ hj; simp [configKet_apply_of_ne hj.symm]
    · simp
  · intro h _ hh
    rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [configKet_apply_of_ne hh.symm]
  · simp

private theorem sum_erase_one_mulChar {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (a : G) :
    let _ := Classical.decEq (MulChar G ℂ)
    ∑ χ ∈ Finset.univ.erase (1 : MulChar G ℂ), χ a =
      if a = 1 then (Fintype.card G : ℂ) - 1 else -1 := by
  classical
  have : NeZero (Monoid.exponent Gˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent Gˣ) :=
    MulChar.hasEnoughRootsOfUnity_complex _
  have hsum : ∑ χ : MulChar G ℂ, χ a = if a = 1 then (Fintype.card G : ℂ) else 0 := by
    rw [MulChar.sum_apply_eq_ite]
    simp [Nat.card_eq_fintype_card, Fintype.card_congr toUnits.toEquiv.symm]
  have hsplit : (∑ χ ∈ Finset.univ.erase (1 : MulChar G ℂ), χ a) + (1 : MulChar G ℂ) a =
      ∑ χ : MulChar G ℂ, χ a :=
    Finset.sum_erase_add Finset.univ (fun χ : MulChar G ℂ ↦ χ a) (Finset.mem_univ 1)
  rw [MulChar.one_apply (Group.isUnit a), hsum] at hsplit
  by_cases ha : a = 1
  · subst ha; simp only [↓reduceIte] at hsplit ⊢; exact eq_sub_of_add_eq hsplit
  · simp only [ha, ↓reduceIte] at hsplit ⊢; exact eq_neg_of_add_eq_zero_left hsplit

/-- Every rank-one projector $|\mathbf{h};\mathbf{1}\rangle\langle\mathbf{j};\mathbf{1}|$ belongs
to $\mathcal{A}_{\mathrm{phys}}$. -/
theorem ketBra_charState_mem_physSubalgebra {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} (h j : Fin (N - 1) → G) :
    ketBra (charState h 1) (charState j 1) ∈ physSubalgebra G N := by
  rw [mem_physSubalgebra_iff]
  refine ⟨fun ψ ↦ ?_, fun ψ hψ ↦ ?_⟩
  · rw [toEuclideanLin_ketBra]
    exact Submodule.smul_mem _ _ (charState_mem_physSubspace h)
  · rw [toEuclideanLin_ketBra,
      (Submodule.mem_orthogonal _ _).mp hψ _ (charState_mem_physSubspace j), zero_smul]

/-- Every rank-one operator $|\mathbf{h};\mathbf{1}\rangle\langle\mathbf{j};\mathbf{1}|$ belongs
to $\mathcal{A}_{\mathrm{alg}}$. -/
theorem ketBra_charState_mem_algSubalgebra {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (h j : Fin (N - 1) → G) :
    ketBra (charState h 1) (charState j 1) ∈ algSubalgebra G N :=
  mem_algSubalgebra_iff.mpr ⟨ketBra (charState h 1) (charState j 1),
    ketBra_charState_mem_physSubalgebra h j, fun _ ↦ 0, by simp⟩

/-- Every non-trivial character sector projector $\Pi_{\mathbf{h};\chi\neq\mathbf{1}}$ belongs
to $\mathcal{A}_{\mathrm{alg}}$. -/
theorem nonTrivSectorProj_mem_algSubalgebra {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} [NeZero N] (h : Fin (N - 1) → G) :
    nonTrivSectorProj h ∈ algSubalgebra G N := by
  classical
  exact mem_algSubalgebra_iff.mpr ⟨0, zero_mem _, fun k ↦ if k = h then 1 else 0, by simp⟩

/-- Expansion of any operator $B \in \mathcal{A}_{\mathrm{phys}}$ in the character ket-bra
basis $\{|\mathbf{h};\mathbf{1}\rangle\langle\mathbf{j};\mathbf{1}|\}$. -/
theorem physSubalgebra_eq_sum_ketBra {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} [NeZero N] {B : SystemMat G N} (hB : B ∈ physSubalgebra G N) :
    B = ∑ h : Fin (N - 1) → G, ∑ j : Fin (N - 1) → G,
      ⟪charState h 1, Matrix.toEuclideanLin B (charState j 1)⟫_ℂ •
        ketBra (charState h 1) (charState j 1) := by
  classical
  refine eq_of_toEuclideanLin_charState_eq fun k χ ↦ ?_
  rw [map_sum, LinearMap.sum_apply]
  by_cases hχ : χ = 1
  · subst hχ
    have hmem := (mem_physSubalgebra_iff.mp hB).1 (charState k 1)
    have hfull : ∑ p : (Fin (N - 1) → G) × MulChar G ℂ,
        ⟪charState p.1 p.2, Matrix.toEuclideanLin B (charState k 1)⟫_ℂ •
          charState p.1 p.2 = Matrix.toEuclideanLin B (charState k 1) := by
      simpa [OrthonormalBasis.repr_apply_apply] using
        (charOrthonormalBasis G N).sum_repr (Matrix.toEuclideanLin B (charState k 1))
    have hrepr : ∑ h : Fin (N - 1) → G,
        ⟪charState h 1, Matrix.toEuclideanLin B (charState k 1)⟫_ℂ • charState h 1 =
        Matrix.toEuclideanLin B (charState k 1) := by
      conv_rhs => rw [← hfull, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      symm
      rw [Finset.sum_eq_single 1]
      · intro χ' _ hχ'
        have hz := inner_eq_zero_symm.mp
          ((Submodule.mem_orthogonal _ _).mp (charState_mem_orthogonal_physSubspace h hχ') _ hmem)
        rw [hz, zero_smul]
      · simp
    rw [← hrepr]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single k]
    · rw [map_smul, LinearMap.smul_apply, toEuclideanLin_ketBra, inner_charState_self, one_smul]
    · intro j _ hj
      rw [map_smul, LinearMap.smul_apply, toEuclideanLin_ketBra,
        inner_charState_of_ne (Or.inl hj), zero_smul, smul_zero]
    · simp
  · rw [(mem_physSubalgebra_iff.mp hB).2 _ (charState_mem_orthogonal_physSubspace k hχ)]
    symm
    refine Finset.sum_eq_zero fun h _ ↦ ?_
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, toEuclideanLin_ketBra,
      inner_charState_of_ne (Or.inr (Ne.symm hχ)), zero_smul, smul_zero]

/-- The Hilbert-Schmidt projection $\Pi_{\mathrm{alg}}$ maps every operator into
$\mathcal{A}_{\mathrm{alg}}$. -/
theorem algProj_mem_algSubalgebra {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (X : SystemMat G N) :
    algProj G N X ∈ algSubalgebra G N := by
  rw [algProj_apply, mem_algSubalgebra_iff]
  by_cases hG : Fintype.card G ≤ 1
  · refine ⟨_, physProj_mul_mem_physSubalgebra X, fun _ ↦ 0, ?_⟩; simp [hG]
  · refine ⟨_, physProj_mul_mem_physSubalgebra X,
      fun h ↦ ((Fintype.card G : ℂ) - 1)⁻¹ * (nonTrivSectorProj h * X).trace, ?_⟩
    simp [hG]

/-- Membership in $\mathcal{A}_{\mathrm{alg}}$ is characterized as fixed points of
$\Pi_{\mathrm{alg}}$. -/
theorem algProj_eq_self_iff {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] {A : SystemMat G N} :
    algProj G N A = A ↔ A ∈ algSubalgebra G N := by
  refine ⟨fun h ↦ h ▸ algProj_mem_algSubalgebra A, fun hA ↦ ?_⟩
  rcases mem_algSubalgebra_iff.mp hA with ⟨B, hB, a, rfl⟩
  have hPB : physProj G N * B * physProj G N = B := by
    rw [← physSuperop_eq_physProj_conj, physSuperop_eq_self_iff.mpr hB]
  have hPnt : physProj G N * (∑ h : Fin (N - 1) → G, a h • nonTrivSectorProj h) *
      physProj G N = 0 := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_eq_zero fun h _ ↦ by
      rw [mul_smul_comm, smul_mul_assoc,
        mul_nonTrivSectorProj_eq_zero_of_mem_physSubalgebra (physProj_mem_physSubalgebra G N) h,
        zero_mul, smul_zero]
  rw [algProj_apply, mul_add, add_mul, hPB, hPnt, add_zero]
  by_cases hG : Fintype.card G ≤ 1
  · simp [hG, nonTrivSectorProj_eq_zero_of_card_le_one hG]
  · have hne := card_sub_one_ne_zero hG
    simp only [hG, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [mul_add, Matrix.trace_add, nonTrivSectorProj_mul_eq_zero_of_mem_physSubalgebra hB h,
      Matrix.trace_zero, zero_add, Finset.mul_sum, Matrix.trace_sum]
    have hsum : ∑ j : Fin (N - 1) → G, (nonTrivSectorProj h * (a j • nonTrivSectorProj j)).trace =
        a h * ((Fintype.card G : ℂ) - 1) := by
      rw [Finset.sum_eq_single h]
      · rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul, trace_nonTrivSectorProj_mul,
          ite_eq_left_iff.mpr (fun hc ↦ absurd rfl hc)]
      · intro j _ hj
        rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul, trace_nonTrivSectorProj_mul,
          ite_eq_right_iff.mpr (fun hc ↦ absurd hc hj.symm), mul_zero]
      · simp
    rw [hsum, mul_left_comm, inv_mul_cancel₀ hne, mul_one]

/-- The projection $\Pi_{\mathrm{alg}}$ is idempotent. -/
@[simp]
theorem algProj_idem {G : Type*} [CommGroup G] [Fintype G]
    {N : ℕ} [NeZero N] (X : SystemMat G N) :
    algProj G N (algProj G N X) = algProj G N X := by
  classical
  exact algProj_eq_self_iff.mpr (algProj_mem_algSubalgebra X)

/-- The projection $\Pi_{\mathrm{alg}}$ commutes with Hermitian conjugation. -/
@[simp]
theorem algProj_conjTranspose {G : Type*} [CommGroup G] [Fintype G] (N : ℕ)
    (X : SystemMat G N) :
    algProj G N Xᴴ = (algProj G N X)ᴴ := by
  rw [algProj_apply, algProj_apply, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, physProj_conjTranspose, mul_assoc]
  congr 1
  by_cases hG : Fintype.card G ≤ 1
  · simp [hG]
  · simp only [hG, ↓reduceIte, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Matrix.conjTranspose_smul, nonTrivSectorProj_conjTranspose]
    congr 1
    have htr : (nonTrivSectorProj h * Xᴴ).trace = star (nonTrivSectorProj h * X).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        nonTrivSectorProj_conjTranspose, Matrix.trace_mul_comm]
    rw [htr, star_mul', star_inv₀, star_sub, star_one, star_natCast, mul_comm]

/-- The projection $\Pi_{\mathrm{alg}}$ is self-adjoint with respect to the Hilbert-Schmidt
inner product. -/
@[simp]
theorem hsAdjoint_algProj (G : Type*) [CommGroup G] [Fintype G] (N : ℕ) :
    hsAdjoint (algProj G N) = algProj G N := by
  symm
  refine eq_hsAdjoint_of_forall_hsInner (algProj G N) (algProj G N) fun A B ↦ ?_
  rw [hsInner_def, hsInner_def, ← algProj_conjTranspose, algProj_apply, algProj_apply,
    add_mul, mul_add, Matrix.trace_add, Matrix.trace_add]
  congr 1
  · calc
      (physProj G N * Aᴴ * physProj G N * B).trace
        = ((physProj G N * Aᴴ) * (physProj G N * B)).trace := by simp [mul_assoc]
      _ = ((physProj G N * B) * (physProj G N * Aᴴ)).trace := Matrix.trace_mul_comm _ _
      _ = (((physProj G N * B) * physProj G N) * Aᴴ).trace := by simp [mul_assoc]
      _ = (Aᴴ * (physProj G N * B * physProj G N)).trace := Matrix.trace_mul_comm _ _
  · by_cases hG : Fintype.card G ≤ 1
    · simp [hG]
    · simp only [hG, ↓reduceIte, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [smul_mul_assoc, mul_smul_comm, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
        smul_eq_mul, Matrix.trace_mul_comm Aᴴ (nonTrivSectorProj h)]
      ring

/-- Composing $\Pi_{\mathrm{inv}}$ after $\Pi_{\mathrm{alg}}$ equals $\Pi_{\mathrm{alg}}$. -/
@[simp]
theorem invTwirlSym_comp_algProj (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N : ℕ) [NeZero N] :
    (invTwirlSym G N).comp (algProj G N) = algProj G N := by
  ext X i j
  exact congrArg (fun M : SystemMat G N ↦ M i j)
    (invTwirlSym_eq_self_iff.mpr
      (mem_invSubalgebra_of_mem_algSubalgebra (algProj_mem_algSubalgebra X)))

/-- Composing $\Pi_{\mathrm{alg}}$ after $\Pi_{\mathrm{inv}}$ equals $\Pi_{\mathrm{alg}}$. -/
@[simp]
theorem algProj_comp_invTwirlSym (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N : ℕ) [NeZero N] :
    (algProj G N).comp (invTwirlSym G N) = algProj G N := by
  ext X i j
  have heq : algProj G N (invTwirlSym G N X) = algProj G N X := by
    refine eq_of_forall_hsInner_left fun A ↦ ?_
    calc
      hsInner A (algProj G N (invTwirlSym G N X))
        = hsInner (algProj G N A) (invTwirlSym G N X) := by
            rw [← hsAdjoint_algProj G N, hsInner_hsAdjoint_right, hsAdjoint_algProj]
      _ = hsInner (invTwirlSym G N (algProj G N A)) X := by
            rw [← hsAdjoint_invTwirlSym G N, hsInner_hsAdjoint_right, hsAdjoint_invTwirlSym]
      _ = hsInner (algProj G N A) X := by
            have hcomp : invTwirlSym G N (algProj G N A) = algProj G N A :=
              congrArg (fun L : SystemMat G N →ₗ[ℂ] SystemMat G N ↦ L A)
                (invTwirlSym_comp_algProj G N)
            rw [hcomp]
      _ = hsInner A (algProj G N X) := by
            rw [← hsAdjoint_algProj G N, hsInner_hsAdjoint_right, hsAdjoint_algProj]
  exact congrArg (fun M : SystemMat G N ↦ M i j) heq

/-- Inner product of a character eigenstate $|\mathbf{k};\chi\rangle$ with a configuration ket
$|g, \mathbf{l}g\rangle$. -/
theorem inner_charState_configKet_configOfRel {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} [NeZero N] (k : Fin (N - 1) → G) (χ : MulChar G ℂ)
    (g : G) (l : Fin (N - 1) → G) :
    ⟪charState k χ, configKet (configOfRel g l)⟫_ℂ =
      if k = l then (Real.sqrt (Fintype.card G) : ℂ)⁻¹ * χ g else 0 := by
  rw [charState_def, inner_smul_left, sum_inner]
  have hsqrt : (starRingEnd ℂ) ((Real.sqrt (Fintype.card G) : ℂ)⁻¹) =
      (Real.sqrt (Fintype.card G) : ℂ)⁻¹ := by
    simp [Complex.conj_ofReal]
  rw [hsqrt]
  by_cases hkl : k = l
  · subst hkl
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single g]
    · rw [inner_smul_left, inner_configKet_self, mul_one, starRingEnd_apply,
        MulChar.star_apply_complex]
      have hinv : χ⁻¹ g⁻¹ = χ g := by
        simpa [inv_inv] using (MulChar.inv_apply_unit χ⁻¹ (toUnits g)).symm
      rw [hinv]
    · intro g' _ hg'
      have hne' : configOfRel g' k ≠ configOfRel g k := fun hq ↦
        hg' (configOfRel_eq_iff.mp hq).1
      rw [inner_smul_left, inner_configKet_of_ne hne', mul_zero]
    · simp
  · simp only [hkl, ↓reduceIte]
    have hz : ∑ g' : G, ⟪χ g'⁻¹ • configKet (configOfRel g' k),
        configKet (configOfRel g l)⟫_ℂ = 0 :=
      Finset.sum_eq_zero fun g' _ ↦ by
        have hne' : configOfRel g' k ≠ configOfRel g l := fun hq ↦
          hkl (configOfRel_eq_iff.mp hq).2
        rw [inner_smul_left, inner_configKet_of_ne hne', mul_zero]
    rw [hz, mul_zero]

/-- Explicit action of $\Pi_{\mathrm{alg}}$ on a classical configuration ket-bra
$|g_1, \mathbf{h}g_1\rangle\langle g_2, \mathbf{j}g_2|$. -/
theorem algProj_ketBra_configOfRel {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (g₁ g₂ : G) (h j : Fin (N - 1) → G) :
    algProj G N (ketBra (configKet (configOfRel g₁ h)) (configKet (configOfRel g₂ j))) =
      ((Fintype.card G : ℂ)⁻¹) • ketBra (charState h 1) (charState j 1) +
        if h = j then
          (if g₁ = g₂ then (Fintype.card G : ℂ)⁻¹
            else -((Fintype.card G : ℂ)⁻¹ * ((Fintype.card G : ℂ) - 1)⁻¹)) •
              nonTrivSectorProj h
        else 0 := by
  have hsq : (Real.sqrt (Fintype.card G) : ℂ) * (Real.sqrt (Fintype.card G) : ℂ) =
      (Fintype.card G : ℂ) := by
    norm_cast; exact Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hc : ((Real.sqrt (Fintype.card G) : ℂ)⁻¹) *
      star ((Real.sqrt (Fintype.card G) : ℂ)⁻¹) = (Fintype.card G : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, hsq]
  have hp : physProj G N * ketBra (configKet (configOfRel g₁ h)) (configKet (configOfRel g₂ j)) *
      physProj G N = ((Fintype.card G : ℂ)⁻¹) • ketBra (charState h 1) (charState j 1) := by
    rw [mul_ketBra, ketBra_mul, physProj_conjTranspose, ← physAvgGlobal_eq_physProj,
      toEuclideanLin_physAvgGlobal_configOfRel, toEuclideanLin_physAvgGlobal_configOfRel,
      ketBra_smul_left, ketBra_smul_right, smul_smul, hc]
  rw [algProj_apply, hp]
  congr 1
  by_cases hG : Fintype.card G ≤ 1
  · simp [hG, nonTrivSectorProj_eq_zero_of_card_le_one hG]
  · simp only [hG, ↓reduceIte]
    have hne := card_sub_one_ne_zero hG
    have htr : ∀ k : Fin (N - 1) → G,
        (nonTrivSectorProj k *
          ketBra (configKet (configOfRel g₁ h)) (configKet (configOfRel g₂ j))).trace =
          if k = h ∧ k = j then
            (Fintype.card G : ℂ)⁻¹ * (if g₁ = g₂ then (Fintype.card G : ℂ) - 1 else -1)
          else 0 := by
      intro k
      classical
      rw [← nonTrivSectorProj_conjTranspose k, ← hsInner_def, nonTrivSectorProj_def]
      dsimp only
      change hsInner (∑ χ ∈ Finset.univ.erase (1 : MulChar G ℂ),
        ketBra (charState k χ) (charState k χ)) _ = _
      rw [hsInner_def, Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum]
      have hterm : ∀ χ : MulChar G ℂ,
          ((ketBra (charState k χ) (charState k χ))ᴴ *
            ketBra (configKet (configOfRel g₁ h)) (configKet (configOfRel g₂ j))).trace =
          (if k = h ∧ k = j then (Fintype.card G : ℂ)⁻¹ * χ (g₁ * g₂⁻¹) else 0) := by
        intro χ
        rw [← hsInner_def, hsInner_ketBra, inner_charState_configKet_configOfRel k χ g₁ h,
          ← inner_conj_symm (configKet (configOfRel g₂ j)) (charState k χ),
          inner_charState_configKet_configOfRel k χ g₂ j]
        by_cases hkhj : k = h ∧ k = j
        · rcases hkhj with ⟨rfl, hh⟩
          subst hh
          have hinv2 : χ⁻¹ g₂ = χ g₂⁻¹ := by simpa using MulChar.inv_apply_unit χ (toUnits g₂)
          simp only [and_self, ↓reduceIte, map_mul, map_inv₀, Complex.conj_ofReal,
            ← RCLike.star_def, MulChar.star_apply_complex, hinv2]
          calc
            (Real.sqrt (Fintype.card G) : ℂ)⁻¹ * χ g₁ *
                ((Real.sqrt (Fintype.card G) : ℂ)⁻¹ * χ g₂⁻¹)
              = ((Real.sqrt (Fintype.card G) : ℂ)⁻¹ * (Real.sqrt (Fintype.card G) : ℂ)⁻¹) *
                  (χ g₁ * χ g₂⁻¹) := by ring
            _ = (Fintype.card G : ℂ)⁻¹ * (χ g₁ * χ g₂⁻¹) := by
                  rw [← mul_inv, hsq]
        · by_cases hkh : k = h
          · subst hkh
            have hkj : k ≠ j := fun h' ↦ hkhj ⟨rfl, h'⟩
            simp [hkj]
          · simp [hkh]
      rw [Finset.sum_congr rfl fun χ _ ↦ hterm χ]
      by_cases hkhj : k = h ∧ k = j
      · rcases hkhj with ⟨rfl, hh⟩
        subst hh
        simp only [and_self, ↓reduceIte, ← Finset.mul_sum, sum_erase_one_mulChar, mul_inv_eq_one]
      · simp [hkhj]
    by_cases hh : h = j
    · subst hh
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single h]
      · rw [htr h]
        simp only [and_self, ↓reduceIte]
        by_cases hg : g₁ = g₂
        · subst hg; simp [mul_left_comm, inv_mul_cancel₀ hne]
        · simp [hg, mul_comm ((Fintype.card G : ℂ) - 1)⁻¹]
      · intro k _ hk; rw [htr k]; simp [hk]
      · simp
    · simp only [hh, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [htr k]
      by_cases hkh : k = h
      · subst hkh; simp [hh]
      · simp [hkh]

/-- Specialization of `algProj_ketBra_configOfRel` to equal group elements $g_1 = g_2 = g$. -/
theorem algProj_ketBra_configOfRel_same {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (g : G) (h j : Fin (N - 1) → G) :
    algProj G N (ketBra (configKet (configOfRel g h)) (configKet (configOfRel g j))) =
      ((Fintype.card G : ℂ)⁻¹) • ketBra (charState h 1) (charState j 1) +
        if h = j then ((Fintype.card G : ℂ)⁻¹) • nonTrivSectorProj h else 0 := by
  rw [algProj_ketBra_configOfRel]
  simp

/-- Linear map sending $A_{\bar 1}$ to the particle-$1$ aligned operator
$|e\rangle\langle e|_1 \otimes A_{\bar 1}$. -/
noncomputable def alignOpZeroLin (G : Type*) [One G] (N : ℕ) [NeZero N] :
    SystemMat G (N - 1) →ₗ[ℂ] SystemMat G N where
  toFun := alignOp 0
  map_add' := alignOp_add 0
  map_smul' := alignOp_smul 0

@[simp]
theorem alignOpZeroLin_apply (G : Type*) [One G] (N : ℕ) [NeZero N] (A_sub : SystemMat G (N - 1)) :
    alignOpZeroLin G N A_sub = alignOp 0 A_sub := by
  rfl

/-- Action of $\Pi_{\mathrm{alg}}$ on a particle-$1$ aligned operator
$|e\rangle\langle e|_1 \otimes A_{\bar 1}$. -/
theorem algProj_alignOp_zero {G : Type*} [CommGroup G] [Fintype G]
    {N : ℕ} [NeZero N] (A_sub : SystemMat G (N - 1)) :
    algProj G N (alignOp 0 A_sub) =
      ∑ h : Fin (N - 1) → G, ∑ j : Fin (N - 1) → G,
        (A_sub h j / (Fintype.card G : ℂ)) • ketBra (charState h 1) (charState j 1) +
      ∑ h : Fin (N - 1) → G,
        (A_sub h h / (Fintype.card G : ℂ)) • nonTrivSectorProj h := by
  classical
  have hlin : alignOp (0 : Fin N) A_sub =
      ∑ h : Fin (N - 1) → G, ∑ j : Fin (N - 1) → G,
        A_sub h j • ketBra (configKet (configOfRel 1 h)) (configKet (configOfRel 1 j)) := by
    rw [← alignOpZeroLin_apply G N A_sub]
    conv_lhs => rw [mat_eq_sum_ketBra_configKet A_sub]
    simp only [map_sum, map_smul, alignOpZeroLin_apply]
    refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [alignOp_ketBra, alignKet_configKet, alignKet_configKet, insertConfig_zero_one,
      insertConfig_zero_one]
  rw [hlin, map_sum]
  simp_rw [map_sum, map_smul, algProj_ketBra_configOfRel_same, smul_add, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, div_eq_mul_inv]
  · simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      smul_smul, div_eq_mul_inv]

/-! ### Bipartite splitting and conditional-translation profiles -/

/-- Bipartite configuration splitting relates `(configOfRel a h, fun m ↦ k m * a)` to
`configOfRel a (appendRel h k)`. -/
@[simp]
theorem splitConfigEquiv_symm_configOfRel {G : Type*} [CommGroup G] {N : ℕ} [NeZero N]
    (M : ℕ) (a : G) (h : Fin (N - 1) → G) (k : Fin M → G) :
    (splitConfigEquiv G N M).symm (configOfRel a h, fun m ↦ k m * a) =
      configOfRel a (appendRel h k) := by
  ext i
  rw [splitConfigEquiv_symm_apply, configOfRel_apply, relCoord_def]
  by_cases hi : i.val < N
  · simp only [hi, ↓reduceDIte, configOfRel_apply, relCoord_def]
    by_cases hi0 : i.val = 0
    · simp [hi0]
    · simp [hi0, appendRel_apply, show i.val - 1 < N - 1 by omega]
  · have hN := NeZero.ne N
    have hidx : (⟨i.val - 1 - (N - 1), by omega⟩ : Fin M) = ⟨i.val - N, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    simp [hi, show i.val ≠ 0 by omega, appendRel_apply, show ¬ i.val - 1 < N - 1 by omega, hidx]

/-- The identity matrix belongs to $\mathcal{U}_{\mathrm{sym}}$. -/
theorem isGSystemSymmetry_one (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N : ℕ) [NeZero N] :
    IsGSystemSymmetry (1 : SystemMat G N) := by
  rw [← condTransMat_one]
  exact isGSystemSymmetry_condTransMat 1

/-- Canonical relation-conditional translation function associated to a symmetry
$U \in \mathcal{U}_{\mathrm{sym}}$. -/
noncomputable def symCondFun {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] {U : SystemMat G N} (hU : IsGSystemSymmetry U) :
    (Fin (N - 1) → G) → G :=
  (isGSystemSymmetry_iff_exists_condTransMat.mp hU).choose

/-- Recovering $U = \bigoplus_{\mathbf{h}} U_{f(\mathbf{h})}^{\otimes N}$ from `symCondFun`. -/
theorem condTransMat_symCondFun {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] {U : SystemMat G N} (hU : IsGSystemSymmetry U) :
    condTransMat (symCondFun hU) = U :=
  (isGSystemSymmetry_iff_exists_condTransMat.mp hU).choose_spec.symm

/-- Identifying `symCondFun` when $U$ is explicitly presented as `condTransMat f`. -/
theorem symCondFun_eq_of_condTransMat {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] {U : SystemMat G N} (hU : IsGSystemSymmetry U)
    {f : (Fin (N - 1) → G) → G} (hf : U = condTransMat f) :
    symCondFun hU = f :=
  condTransMat_injective ((condTransMat_symCondFun hU).trans hf)

/-- The canonical conditional translation profile of the identity symmetry is constant `1`. -/
@[simp]
theorem symCondFun_one (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N : ℕ) [NeZero N] :
    symCondFun (isGSystemSymmetry_one G N) = 1 :=
  symCondFun_eq_of_condTransMat (isGSystemSymmetry_one G N) condTransMat_one.symm

/-- Decomposition $\Pi_{\mathbf{h}} = |\mathbf{h};\mathbf{1}\rangle\langle\mathbf{h};\mathbf{1}|
+ \Pi_{\mathbf{h};\chi\neq\mathbf{1}}$ of each relative-sector projector. -/
theorem relSectorProj_eq_ketBra_add_nonTriv {G : Type*} [CommGroup G] [Fintype G]
    {N : ℕ} [NeZero N] (h : Fin (N - 1) → G) :
    relSectorProj h = ketBra (charState h 1) (charState h 1) + nonTrivSectorProj h := by
  classical
  refine eq_of_toEuclideanLin_charState_eq fun j χ ↦ ?_
  rw [map_add, LinearMap.add_apply, toEuclideanLin_ketBra,
    toEuclideanLin_nonTrivSectorProj_charState]
  have hrel : Matrix.toEuclideanLin (relSectorProj h) (charState j χ) =
      if h = j then charState h χ else 0 := by
    simp only [relSectorProj_def, map_sum, LinearMap.sum_apply, toEuclideanLin_ketBra]
    have hcoeff : ∀ d : G, ⟪configKet (configOfRel d h), charState j χ⟫_ℂ =
        if h = j then (Real.sqrt (Fintype.card G) : ℂ)⁻¹ * χ d⁻¹ else 0 := fun d ↦ by
      rw [charState_def, inner_smul_right, inner_sum]
      by_cases hhj : h = j
      · subst hhj
        simp only [↓reduceIte]
        congr 1
        rw [Finset.sum_eq_single d]
        · rw [inner_smul_right, inner_configKet_self, mul_one]
        · intro g _ hg
          have hne : configOfRel d h ≠ configOfRel g h := fun hc ↦
            hg (configOfRel_eq_iff.mp hc).1.symm
          rw [inner_smul_right, inner_configKet_of_ne hne, mul_zero]
        · simp
      · simp only [hhj, ↓reduceIte]
        have hz : ∑ g : G, ⟪configKet (configOfRel d h),
            χ g⁻¹ • configKet (configOfRel g j)⟫_ℂ = 0 :=
          Finset.sum_eq_zero fun g _ ↦ by
            have hne : configOfRel d h ≠ configOfRel g j := fun hc ↦
              hhj (configOfRel_eq_iff.mp hc).2
            rw [inner_smul_right, inner_configKet_of_ne hne, mul_zero]
        rw [hz, mul_zero]
    by_cases hhj : h = j
    · subst hhj
      simp only [↓reduceIte, hcoeff]
      simp_rw [← smul_smul, ← Finset.smul_sum, ← charState_def]
    · simp only [hhj, ↓reduceIte, hcoeff, zero_smul, Finset.sum_const_zero]
  rw [hrel]
  by_cases hhj : h = j
  · subst hhj
    by_cases hχ : χ = 1
    · subst hχ; simp
    · simp [hχ, inner_charState_of_ne (Or.inr (Ne.symm hχ))]
  · simp [hhj, inner_charState_of_ne (Or.inl hhj)]

/-- Every relative-sector projector $\Pi_{\mathbf{h}}$ belongs to $\mathcal{A}_{\mathrm{alg}}$. -/
theorem relSectorProj_mem_algSubalgebra {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (h : Fin (N - 1) → G) :
    relSectorProj h ∈ algSubalgebra G N := by
  rw [relSectorProj_eq_ketBra_add_nonTriv, mem_algSubalgebra_iff]
  refine ⟨_, ketBra_charState_mem_physSubalgebra h h, fun j ↦ if j = h then 1 else 0, by simp⟩

end Papers.arxiv_2011_01951
