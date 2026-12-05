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

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2011_01951.Symmetries

/-!
# Operational Examples, Conditional vs. Global Symmetries, and Cyclic Representations

This module formalizes the operational quantum reference frame examples and counterexamples of
Sections 2.2, 3.1, 3.2, and 3.5 of `arXiv:2011.01951` (*Quantum* 5, 530 (2021)):

1. Single spin-$1/2$ diagonalization and bit convex hull (`ExTrivial`, `qrf.tex:293-305`).
2. Two-qubit collective $\mathrm{SU}(2)$ orbits and qubit subspace preservation (`ExTwoQubits`,
   `qrf.tex:306-315`).
3. Two-qubit local unitary Schmidt canonical states and failure of superposition closure
   (`qrf.tex:318-326`).
4. Conditional vs. global symmetries and the inversion-swap characterization and $\mathbb{Z}_2$
   counterexample (`qrf.tex:441-457`).
5. Cyclic $\mathbb{Z}_n$ Fourier characters (`ExCyclic`, `qrf.tex:494-507`) and center-of-mass
   symmetry (`ExCenterMass`, `qrf.tex:714-721`).

## Main declarations

* `Papers.arxiv_2011_01951.diagTwo`, `Papers.arxiv_2011_01951.pauliXMat`,
  `Papers.arxiv_2011_01951.exists_unique_ordered_diagTwo_of_isHermitian`,
  `Papers.arxiv_2011_01951.diagTwo_isDensityMatrix_and_le_iff_mem_segment`.
* `Papers.arxiv_2011_01951.twoQubitTensorMat`, `Papers.arxiv_2011_01951.twoQubitProdKet`,
  `Papers.arxiv_2011_01951.singletKet`, `Papers.arxiv_2011_01951.twoQubitOrbitClass`,
  `Papers.arxiv_2011_01951.twoQubitOrbitClass_eq_su2_orbit`,
  `Papers.arxiv_2011_01951.twoQubitOrbitClass_eq_of_phase`,
  `Papers.arxiv_2011_01951.exists_specialUnitary_superposition_alignment`.
* `Papers.arxiv_2011_01951.schmidtCanonicalSet`,
  `Papers.arxiv_2011_01951.exists_unitary_twoQubitTensorMat_mem_schmidtCanonicalSet`,
  `Papers.arxiv_2011_01951.not_exists_submodule_eq_schmidtCanonicalSet`.
* `Papers.arxiv_2011_01951.relShiftTwoMat`, `Papers.arxiv_2011_01951.invSwapTwoMat`,
  `Papers.arxiv_2011_01951.isGSystemSymmetry_invSwapTwoMat_iff`,
  `Papers.arxiv_2011_01951.isGSystemSymmetry_invSwapTwoMat_zmod_two`,
  `Papers.arxiv_2011_01951.not_isGSystemSymmetry_invSwapTwoMat_zmod`.
* `Papers.arxiv_2011_01951.cyclicChar`, `Papers.arxiv_2011_01951.cyclicCharEquiv`,
  `Papers.arxiv_2011_01951.charState_cyclicChar_eq`,
  `Papers.arxiv_2011_01951.centerOfMassShift`, `Papers.arxiv_2011_01951.centerOfMassSymmetry`,
  `Papers.arxiv_2011_01951.isGSystemSymmetry_centerOfMassSymmetry`.

## Source correspondence

* `arXiv:2011.01951` (*Quantum* 5, 530 (2021)) (`qrf.tex`): `ExTrivial` (`qrf.tex:293-305`),
  `ExTwoQubits`
  (`qrf.tex:306-315`), Schmidt example (`qrf.tex:318-326`), conditional & inversion-swap
  examples (`qrf.tex:441-457`), `ExCyclic` (`qrf.tex:494-507`),
  `ExCenterMass` (`qrf.tex:714-721`).

## Formalization notes

* The inversion-swap map $V|g_1, g_2\rangle := |g_2^{-1}, g_1^{-1}\rangle$ (`qrf.tex:452-456`)
  satisfies all three $\mathcal{G}$-system symmetry postulates iff $g^2 = 1$ for all
  $g \in \mathcal{G}$; thus it is a symmetry on $\mathbb{Z}_2$ and fails on $\mathbb{Z}_n$ for
  every $n \ge 3$.
-/

public section

namespace Papers.arxiv_2011_01951

open scoped InnerProductSpace Matrix ComplexOrder

private lemma fin2_eq : ∀ i : Fin 2, i = 0 ∨ i = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private def finTwoFunEquiv : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 where
  toFun x := (x 0, x 1)
  invFun p := ![p.1, p.2]
  left_inv x := by ext i; rcases fin2_eq i with rfl | rfl <;> rfl
  right_inv p := by ext <;> rfl

private lemma conjTranspose_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    Uᴴ ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose]
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU

private lemma inner_colVec (A X : Matrix (Fin 2) (Fin 2) ℂ) (j k : Fin 2) :
    ⟪WithLp.toLp 2 (fun i ↦ A i j), WithLp.toLp 2 (fun i ↦ X i k)⟫_ℂ = (Aᴴ * X) j k := by
  rw [Matrix.mul_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, RCLike.star_def, Matrix.conjTranspose_apply]
  exact mul_comm _ _

/-! ### Example 1 (`ExTrivial`, `qrf.tex:293-305`): Single spin-$1/2$ diagonalization -/

/-- Diagonal $2 \times 2$ complex matrix $\mathrm{diag}(a, b)$ with real diagonal entries. -/
def diagTwo (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(a : ℂ), (b : ℂ)]

/-- Defining formula for `diagTwo`. -/
theorem diagTwo_def (a b : ℝ) :
    diagTwo a b = Matrix.diagonal ![(a : ℂ), (b : ℂ)] := by rfl

/-- Entrywise evaluation of `diagTwo`. -/
@[simp]
theorem diagTwo_apply (a b : ℝ) (i j : Fin 2) :
    diagTwo a b i j = if i = j then ![(a : ℂ), (b : ℂ)] i else 0 := by
  simp [diagTwo, Matrix.diagonal_apply]

/-- Trace of a $2 \times 2$ real-diagonal matrix. -/
@[simp]
theorem diagTwo_trace (a b : ℝ) : (diagTwo a b).trace = (a : ℂ) + (b : ℂ) := by
  simp [diagTwo, Matrix.trace_diagonal, Fin.sum_univ_two]

/-- Determinant of a $2 \times 2$ real-diagonal matrix. -/
@[simp]
theorem diagTwo_det (a b : ℝ) : (diagTwo a b).det = (a : ℂ) * (b : ℂ) := by
  simp [diagTwo, Matrix.det_diagonal, Fin.prod_univ_two]

/-- Characterization of `IsDensityMatrix` for a $2 \times 2$ real-diagonal matrix. -/
theorem diagTwo_isDensityMatrix_iff {a b : ℝ} :
    (diagTwo a b).IsDensityMatrix ↔ 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 := by
  rw [Matrix.isDensityMatrix_iff, diagTwo_def, Matrix.posSemidef_diagonal_iff,
    Matrix.trace_diagonal, Fin.sum_univ_two]
  simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, and_assoc]
  norm_cast

/-- The Pauli-$X$ swap matrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
def pauliXMat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]

/-- The Pauli-$X$ matrix is unitary. -/
theorem pauliXMat_mem_unitaryGroup : pauliXMat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j
  rcases fin2_eq i with rfl | rfl <;>
    rcases fin2_eq j with rfl | rfl <;>
    simp [pauliXMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- Conjugation by the Pauli-$X$ matrix swaps the two eigenvalues of `diagTwo`. -/
theorem conjAction_pauliXMat_diagTwo (a b : ℝ) :
    conjAction pauliXMat (diagTwo a b) = diagTwo b a := by
  rw [conjAction_apply_eq]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, pauliXMat, Matrix.conjTranspose_apply,
    Matrix.of_apply, diagTwo_apply]
  rcases fin2_eq i with rfl | rfl <;>
    rcases fin2_eq j with rfl | rfl <;> simp

private theorem conjAction_det_unitary {U ρ : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) : (conjAction U ρ).det = ρ.det := by
  have hUU : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  rw [conjAction_apply_eq, Matrix.det_mul, Matrix.det_mul]
  calc
    U.det * ρ.det * Uᴴ.det = (U * Uᴴ).det * ρ.det := by rw [Matrix.det_mul]; ring
    _ = ρ.det := by rw [hUU, Matrix.det_one, one_mul]

/-- Every $2 \times 2$ Hermitian matrix is unitarily conjugate to a unique ordered real
diagonal matrix `diagTwo λ₁ λ₂` with `λ₂ ≤ λ₁`. -/
theorem exists_unique_ordered_diagTwo_of_isHermitian {ρ : Matrix (Fin 2) (Fin 2) ℂ}
    (hρ : ρ.IsHermitian) :
    ∃! p : ℝ × ℝ, p.2 ≤ p.1 ∧
      ∃ U ∈ Matrix.unitaryGroup (Fin 2) ℂ, conjAction U ρ = diagTwo p.1 p.2 := by
  let V : Matrix (Fin 2) (Fin 2) ℂ := (hρ.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
  have hV_star : Vᴴ ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    conjTranspose_mem_unitaryGroup hρ.eigenvectorUnitary.2
  have hconjV : conjAction Vᴴ ρ = diagTwo (hρ.eigenvalues 0) (hρ.eigenvalues 1) := by
    have hst := hρ.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at hst
    refine (show conjAction Vᴴ ρ =
        (star hρ.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) * ρ *
          (star (star hρ.eigenvectorUnitary) : Matrix (Fin 2) (Fin 2) ℂ) by
        simp [conjAction_apply_eq, V, Matrix.star_eq_conjTranspose]).trans (hst.trans ?_)
    ext i j
    rcases fin2_eq i with rfl | rfl <;>
      rcases fin2_eq j with rfl | rfl <;> simp [diagTwo]
  have hex : ∃ p : ℝ × ℝ, p.2 ≤ p.1 ∧
      ∃ U ∈ Matrix.unitaryGroup (Fin 2) ℂ, conjAction U ρ = diagTwo p.1 p.2 := by
    by_cases hord : hρ.eigenvalues 1 ≤ hρ.eigenvalues 0
    · exact ⟨(hρ.eigenvalues 0, hρ.eigenvalues 1), hord, Vᴴ, hV_star, hconjV⟩
    · refine ⟨(hρ.eigenvalues 1, hρ.eigenvalues 0), le_of_not_ge hord, pauliXMat * Vᴴ,
        Submonoid.mul_mem _ pauliXMat_mem_unitaryGroup hV_star, ?_⟩
      calc
        conjAction (pauliXMat * Vᴴ) ρ = conjAction pauliXMat (conjAction Vᴴ ρ) := by
          simp [conjAction_apply_eq, Matrix.mul_assoc]
        _ = diagTwo (hρ.eigenvalues 1) (hρ.eigenvalues 0) := by
          rw [hconjV, conjAction_pauliXMat_diagTwo]
  rcases hex with ⟨⟨a, b⟩, hab, U, hU, hUeq⟩
  refine ⟨(a, b), ⟨hab, U, hU, hUeq⟩, ?_⟩
  rintro ⟨c, d⟩ ⟨hcd, W, hW, hWeq⟩
  have htr_u (M : Matrix (Fin 2) (Fin 2) ℂ) (x y : ℝ)
      (hM : M ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hMeq : conjAction M ρ = diagTwo x y) :
      (diagTwo x y).trace = ρ.trace := by
    rw [← hMeq, conjAction_apply_eq]
    exact Matrix.trace_conj_of_conjTranspose_mul_self
      (by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hM) ρ
  have htr : a + b = c + d := by
    simpa using congrArg Complex.re ((htr_u U a b hU hUeq).trans (htr_u W c d hW hWeq).symm)
  have hdet : a * b = c * d := by
    have hd : (diagTwo a b).det = (diagTwo c d).det := by
      rw [← hUeq, ← hWeq, conjAction_det_unitary hU, conjAction_det_unitary hW]
    simpa using congrArg Complex.re hd
  have hsq : (a - b) ^ 2 = (c - d) ^ 2 := by
    calc (a - b) ^ 2 = (a + b) ^ 2 - 4 * (a * b) := by ring
      _ = (c + d) ^ 2 - 4 * (c * d) := by rw [htr, hdet]
      _ = (c - d) ^ 2 := by ring
  have hdiff : a - b = c - d :=
    (sq_eq_sq₀ (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd)).mp hsq
  ext <;> dsimp only <;> linarith

/-- Every $2 \times 2$ density matrix is unitarily conjugate to a unique ordered diagonal
density matrix `diagTwo λ₁ λ₂` with `0 ≤ λ₂ ≤ λ₁` and `λ₁ + λ₂ = 1`. -/
theorem exists_unique_ordered_diagTwo_of_isDensityMatrix {ρ : Matrix (Fin 2) (Fin 2) ℂ}
    (hρ : ρ.IsDensityMatrix) :
    ∃! p : ℝ × ℝ, 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 + p.2 = 1 ∧
      ∃ U ∈ Matrix.unitaryGroup (Fin 2) ℂ, conjAction U ρ = diagTwo p.1 p.2 := by
  obtain ⟨p, ⟨hle, U, hU, hUeq⟩, huniq⟩ :=
    exists_unique_ordered_diagTwo_of_isHermitian hρ.isHermitian
  have hU' : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hdiag : (diagTwo p.1 p.2).IsDensityMatrix := by
    rw [← hUeq, conjAction_apply_eq]; exact hρ.conj_of_conjTranspose_mul_self hU'
  obtain ⟨_, hp2, hsum⟩ := diagTwo_isDensityMatrix_iff.mp hdiag
  exact ⟨p, ⟨hp2, hle, hsum, U, hU, hUeq⟩, fun q ⟨_, hqle, _, hqex⟩ ↦ huniq q ⟨hqle, hqex⟩⟩

/-- The ordered $2 \times 2$ diagonal density matrices coincide with the convex segment joining
`diagTwo 1 0` and `diagTwo (1 / 2) (1 / 2)`. -/
theorem diagTwo_isDensityMatrix_and_le_iff_mem_segment (a b : ℝ) :
    (diagTwo a b).IsDensityMatrix ∧ b ≤ a ↔
      ∃ p ∈ Set.Icc (0 : ℝ) 1,
        diagTwo a b = (1 - p) • diagTwo 1 0 + p • diagTwo (1 / 2) (1 / 2) := by
  rw [diagTwo_isDensityMatrix_iff]
  refine ⟨fun ⟨⟨_, hb, hab⟩, hba⟩ ↦ ?_, fun ⟨p, hp, hmat⟩ ↦ ?_⟩
  · refine ⟨2 * b, ⟨by linarith, by linarith⟩, ?_⟩
    have ha : (a : ℂ) = 1 - (b : ℂ) := by exact_mod_cast (by linarith : a = 1 - b)
    ext i j
    rcases fin2_eq i with rfl | rfl <;>
      rcases fin2_eq j with rfl | rfl
    · suffices (a : ℂ) = (1 - ((2 * b : ℝ) : ℂ)) * 1 + ((2 * b : ℝ) : ℂ) * (2 : ℂ)⁻¹ by
        simpa [Matrix.add_apply, Matrix.smul_apply]
      push_cast; rw [ha]; ring
    · simp [Matrix.add_apply, Matrix.smul_apply]
    · simp [Matrix.add_apply, Matrix.smul_apply]
    · suffices (b : ℂ) = (1 - ((2 * b : ℝ) : ℂ)) * 0 + ((2 * b : ℝ) : ℂ) * (2 : ℂ)⁻¹ by
        simpa [Matrix.add_apply, Matrix.smul_apply]
      push_cast; ring
  · have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).re) hmat
    have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 1 1).re) hmat
    simp at h0 h1
    rcases hp with ⟨hp0, hp1⟩
    exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith⟩

/-! ### Example 2 (`ExTwoQubits`, `qrf.tex:306-315`): Two-qubit collective $\mathrm{SU}(2)$ -/

/-- Two-qubit tensor-product matrix $U \otimes V$ acting on `SystemSpace (Fin 2) 2`. -/
def twoQubitTensorMat (U V : Matrix (Fin 2) (Fin 2) ℂ) : SystemMat (Fin 2) 2 :=
  Matrix.of fun x y ↦ U (x 0) (y 0) * V (x 1) (y 1)

/-- Entrywise evaluation of `twoQubitTensorMat`. -/
@[simp]
theorem twoQubitTensorMat_apply (U V : Matrix (Fin 2) (Fin 2) ℂ) (x y : Fin 2 → Fin 2) :
    twoQubitTensorMat U V x y = U (x 0) (y 0) * V (x 1) (y 1) := by rfl

/-- Unitarity of `twoQubitTensorMat U V` when `U` and `V` are unitary. -/
theorem twoQubitTensorMat_mem_unitaryGroup {U V : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    twoQubitTensorMat U V ∈ Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ := by
  have hUU : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hVV : V * Vᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hV
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext x y
  rw [Matrix.mul_apply, ← finTwoFunEquiv.symm.sum_comp, Fintype.sum_prod_type]
  have heq : (∑ a : Fin 2, ∑ b : Fin 2,
      twoQubitTensorMat U V x (finTwoFunEquiv.symm (a, b)) *
        (twoQubitTensorMat U V)ᴴ (finTwoFunEquiv.symm (a, b)) y) =
      (U * Uᴴ) (x 0) (y 0) * (V * Vᴴ) (x 1) (y 1) := by
    simp only [finTwoFunEquiv, Equiv.coe_fn_symm_mk, Matrix.conjTranspose_apply,
      twoQubitTensorMat_apply, Matrix.cons_val_zero, Matrix.cons_val_one, star_mul',
      Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [heq, hUU, hVV]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hne : x 0 ≠ y 0 ∨ x 1 ≠ y 1 := by
      by_contra! hall
      exact hxy (funext fun i ↦ by
        rcases fin2_eq i with rfl | rfl <;> [exact hall.1; exact hall.2])
    rcases hne with h0 | h1
    · simp [hxy, h0]
    · simp [hxy, h1]

/-- Two-qubit product state $|\varphi_1\rangle \otimes |\varphi_2\rangle \in
\mathcal{H}^{\otimes 2}$. -/
def twoQubitProdKet (φ₁ φ₂ : ParticleSpace (Fin 2)) : SystemSpace (Fin 2) 2 :=
  WithLp.toLp 2 fun x ↦ φ₁ (x 0) * φ₂ (x 1)

/-- Coordinate evaluation of `twoQubitProdKet`. -/
@[simp]
theorem twoQubitProdKet_apply (φ₁ φ₂ : ParticleSpace (Fin 2)) (x : Fin 2 → Fin 2) :
    twoQubitProdKet φ₁ φ₂ x = φ₁ (x 0) * φ₂ (x 1) := by rfl

/-- Computational basis product identity $|a\rangle \otimes |b\rangle = |a, b\rangle$. -/
@[simp]
theorem twoQubitProdKet_single (a b : Fin 2) :
    twoQubitProdKet (EuclideanSpace.single a (1 : ℂ)) (EuclideanSpace.single b (1 : ℂ)) =
      configKet ![a, b] := by
  ext x
  obtain ⟨u, v, rfl⟩ : ∃ u v : Fin 2, x = ![u, v] :=
    ⟨x 0, x 1, funext fun i ↦ by rcases fin2_eq i with rfl | rfl <;> rfl⟩
  rcases fin2_eq u with rfl | rfl <;>
    rcases fin2_eq v with rfl | rfl <;>
    rcases fin2_eq a with rfl | rfl <;>
    rcases fin2_eq b with rfl | rfl <;>
    simp [configKet_apply, EuclideanSpace.single, funext_iff, Fin.forall_fin_two]

/-- Action of `twoQubitTensorMat U V` on a product state `twoQubitProdKet φ₁ φ₂`. -/
theorem toEuclideanLin_twoQubitTensorMat_prodKet (U V : Matrix (Fin 2) (Fin 2) ℂ)
    (φ₁ φ₂ : ParticleSpace (Fin 2)) :
    Matrix.toEuclideanLin (twoQubitTensorMat U V) (twoQubitProdKet φ₁ φ₂) =
      twoQubitProdKet (Matrix.toEuclideanLin U φ₁) (Matrix.toEuclideanLin V φ₂) := by
  ext x
  change (twoQubitTensorMat U V *ᵥ (twoQubitProdKet φ₁ φ₂).ofLp) x =
    (U *ᵥ φ₁.ofLp) (x 0) * (V *ᵥ φ₂.ofLp) (x 1)
  rw [Matrix.mulVec, dotProduct, ← finTwoFunEquiv.symm.sum_comp, Fintype.sum_prod_type]
  simp only [finTwoFunEquiv, Equiv.coe_fn_symm_mk, twoQubitTensorMat_apply, twoQubitProdKet_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mulVec, dotProduct, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- The two-qubit singlet state $|\phi_-\rangle = \frac{1}{\sqrt{2}}(|0, 1\rangle -
|1, 0\rangle)$. -/
noncomputable def singletKet : SystemSpace (Fin 2) 2 :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (configKet ![0, 1] - configKet ![1, 0])

/-- The singlet state has unit norm. -/
@[simp]
theorem norm_singletKet : ‖singletKet‖ = 1 := by
  have hne : (![(0 : Fin 2), 1]) ≠ ![1, 0] := fun h ↦ by simpa using congrFun h 0
  have hnsq : ‖configKet (![(0 : Fin 2), 1]) - configKet ![1, 0]‖ ^ 2 = 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), norm_configKet, norm_configKet, inner_configKet_of_ne hne]
    norm_num
  have hnorm : ‖configKet (![(0 : Fin 2), 1]) - configKet ![1, 0]‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hnsq]
  rw [singletKet, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), hnorm,
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]

/-- The singlet state is orthogonal to every diagonal product state $|\varphi\rangle \otimes
|\varphi\rangle$. -/
@[simp]
theorem inner_singletKet_prodKet_self (φ : ParticleSpace (Fin 2)) :
    ⟪singletKet, twoQubitProdKet φ φ⟫_ℂ = 0 := by
  rw [singletKet, inner_smul_left, inner_sub_left, inner_configKet_left, inner_configKet_left]
  simp [mul_comm]

/-- The singlet state is invariant under collective $\mathrm{SU}(2)$ transformations
$U \otimes U$. -/
theorem toEuclideanLin_twoQubitTensorMat_singletKet {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    Matrix.toEuclideanLin (twoQubitTensorMat U U) singletKet = singletKet := by
  have hdet : U 0 0 * U 1 1 - U 0 1 * U 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using (Matrix.mem_specialUnitaryGroup_iff.mp hU).2
  rw [singletKet, map_smul, map_sub]
  congr 1
  rw [← twoQubitProdKet_single 0 1, ← twoQubitProdKet_single 1 0,
    toEuclideanLin_twoQubitTensorMat_prodKet, toEuclideanLin_twoQubitTensorMat_prodKet]
  have hcoord : ∀ a : Fin 2, Matrix.toEuclideanLin U (EuclideanSpace.single a (1 : ℂ)) =
      WithLp.toLp 2 (fun i ↦ U i a) := by
    intro a; ext i
    change (U *ᵥ (EuclideanSpace.single a (1 : ℂ)).ofLp) i = U i a
    simp [Matrix.mulVec, dotProduct, EuclideanSpace.single]
  rw [hcoord 0, hcoord 1]
  ext x
  obtain ⟨a, b, rfl⟩ : ∃ a b : Fin 2, x = ![a, b] :=
    ⟨x 0, x 1, funext fun i ↦ by rcases fin2_eq i with rfl | rfl <;> rfl⟩
  rcases fin2_eq a with rfl | rfl <;>
    rcases fin2_eq b with rfl | rfl
  · simp [configKet_apply, funext_iff, Fin.forall_fin_two, mul_comm]
  · suffices U 0 0 * U 1 1 - U 0 1 * U 1 0 = 1 by
      simpa [configKet_apply, funext_iff, Fin.forall_fin_two]
    linear_combination hdet
  · suffices U 1 0 * U 0 1 - U 1 1 * U 0 0 = -1 by
      simpa [configKet_apply, funext_iff, Fin.forall_fin_two]
    linear_combination -hdet
  · simp [configKet_apply, funext_iff, Fin.forall_fin_two, mul_comm]

/-- $\mathrm{SU}(2)$ acts transitively on unit vectors in $\mathbb{C}^2$. -/
theorem exists_specialUnitary_toEuclideanLin_single_zero_eq {φ : ParticleSpace (Fin 2)}
    (hφ : ‖φ‖ = 1) :
    ∃ U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ,
      Matrix.toEuclideanLin U (EuclideanSpace.single 0 1) = φ := by
  have h1 : ⟪φ, φ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hφ]; simp
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply] at h1
  have hnorm : (starRingEnd ℂ) (φ 0) * φ 0 + (starRingEnd ℂ) (φ 1) * φ 1 = 1 := by
    linear_combination h1
  let U : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![φ 0, -star (φ 1)], ![φ 1, star (φ 0)]]
  have hU_unit : U ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext i j
    rcases fin2_eq i with rfl | rfl <;>
      rcases fin2_eq j with rfl | rfl
    · simp only [U, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
        RCLike.star_def, map_neg, starRingEnd_self_apply]
      linear_combination hnorm
    · simp only [U, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_ne,
        ne_eq, zero_ne_one, not_false_eq_true, star_star]
      ring
    · simp only [U, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_ne,
        ne_eq, one_ne_zero, not_false_eq_true, star_neg, star_star]
      ring
    · simp only [U, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
        RCLike.star_def, starRingEnd_self_apply]
      linear_combination hnorm
  have hU_det : U.det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [U, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.star_def]
    linear_combination hnorm
  refine ⟨U, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨hU_unit, hU_det⟩, ?_⟩
  ext i
  change (U *ᵥ (EuclideanSpace.single 0 (1 : ℂ)).ofLp) i = φ i
  rcases fin2_eq i with rfl | rfl <;>
    simp [U, Matrix.mulVec, dotProduct, EuclideanSpace.single]

/-- Canonical representative of the two-qubit $\mathrm{SU}(2)$ orbit parameterized by angles
$\theta, \varphi \in \mathbb{R}$. -/
noncomputable def twoQubitCanonicalRep (θ φ_ang : ℝ) : SystemSpace (Fin 2) 2 :=
  (Real.cos (θ / 2) : ℂ) • singletKet +
    (Complex.exp (φ_ang * Complex.I) * (Real.sin (θ / 2) : ℂ)) • configKet ![0, 0]

/-- Equivalence class $\mathcal{C}_{\theta, \varphi}$ of two-qubit states with fixed parameters
$(\theta, \varphi)$ and varying single-qubit unit state $|\varphi\rangle$. -/
noncomputable def twoQubitOrbitClass (θ φ_ang : ℝ) : Set (SystemSpace (Fin 2) 2) :=
  {ψ | ∃ φ : ParticleSpace (Fin 2), ‖φ‖ = 1 ∧
    ψ = (Real.cos (θ / 2) : ℂ) • singletKet +
      (Complex.exp (φ_ang * Complex.I) * (Real.sin (θ / 2) : ℂ)) • twoQubitProdKet φ φ}

/-- Each class $\mathcal{C}_{\theta, \varphi}$ coincides with the exact $\mathrm{SU}(2)$ orbit
of `twoQubitCanonicalRep θ φ_ang`. -/
theorem twoQubitOrbitClass_eq_su2_orbit (θ φ_ang : ℝ) :
    twoQubitOrbitClass θ φ_ang =
      {ψ | ∃ U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ,
        Matrix.toEuclideanLin (twoQubitTensorMat U U) (twoQubitCanonicalRep θ φ_ang) = ψ} := by
  ext ψ
  refine ⟨fun ⟨φ, hφ, hψ⟩ ↦ ?_, fun ⟨U, hU, hψ⟩ ↦ ?_⟩
  · obtain ⟨U, hU, hU0⟩ := exists_specialUnitary_toEuclideanLin_single_zero_eq hφ
    refine ⟨U, hU, ?_⟩
    rw [hψ, twoQubitCanonicalRep, map_add, map_smul, map_smul,
      toEuclideanLin_twoQubitTensorMat_singletKet hU, ← twoQubitProdKet_single 0 0,
      toEuclideanLin_twoQubitTensorMat_prodKet, hU0]
  · let φ : ParticleSpace (Fin 2) := Matrix.toEuclideanLin U (EuclideanSpace.single 0 1)
    have hUU : Uᴴ * U = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hU).1
    have hφ : ‖φ‖ = 1 := by
      have hin : ⟪φ, φ⟫_ℂ = 1 := by
        dsimp only [φ]
        nth_rw 1 [← Matrix.conjTranspose_conjTranspose U]
        rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left,
          ← toEuclideanLin_mul_apply, hUU, toEuclideanLin_one]
        simp
      rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hin]; simp
    refine ⟨φ, hφ, ?_⟩
    rw [← hψ, twoQubitCanonicalRep, map_add, map_smul, map_smul,
      toEuclideanLin_twoQubitTensorMat_singletKet hU, ← twoQubitProdKet_single 0 0,
      toEuclideanLin_twoQubitTensorMat_prodKet]

/-- Example 2 phase invariance (`qrf.tex:312`): because $|\varphi\rangle \in \mathbb{C}^2$ ranges
over all unit state vectors (and $(e^{i\gamma}|\varphi\rangle)^{\otimes 2} = e^{2i\gamma}
|\varphi\rangle^{\otimes 2}$ while $|\phi_-\rangle$ is unchanged), the classes
$\mathcal{C}_{\theta, \varphi}$ coincide for all $\varphi \in \mathbb{R}$. -/
theorem twoQubitOrbitClass_eq_of_phase (θ φ₁ φ₂ : ℝ) :
    twoQubitOrbitClass θ φ₁ = twoQubitOrbitClass θ φ₂ := by
  have hsub : ∀ α β : ℝ, twoQubitOrbitClass θ α ⊆ twoQubitOrbitClass θ β := by
    intro α β ψ ⟨φ, hφ_norm, hψ⟩
    let γ : ℝ := (α - β) / 2
    let c : ℂ := Complex.exp ((γ : ℂ) * Complex.I)
    refine ⟨c • φ, ?_, ?_⟩
    · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, hφ_norm]
    · have hprod : twoQubitProdKet (c • φ) (c • φ) = (c * c) • twoQubitProdKet φ φ := by
        ext x
        simp only [twoQubitProdKet_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hcc : Complex.exp ((β : ℂ) * Complex.I) * (c * c) =
          Complex.exp ((α : ℂ) * Complex.I) := by
        simp only [c, ← Complex.exp_add]
        congr 1
        push_cast [γ]
        ring
      rw [hψ, hprod, smul_smul]
      congr 2
      linear_combination (Real.sin (θ / 2) : ℂ) * hcc.symm
  exact Set.Subset.antisymm (hsub φ₁ φ₂) (hsub φ₂ φ₁)

/-- The encoded two-dimensional qubit subspace $\mathrm{span}\{\,|\phi_-\rangle,
|0, 0\rangle\,\} \subseteq \mathcal{H}^{\otimes 2}$. -/
noncomputable def twoQubitQubitSubspace : Submodule ℂ (SystemSpace (Fin 2) 2) :=
  Submodule.span ℂ {singletKet, configKet ![0, 0]}

/-- The encoded qubit subspace has complex dimension $2$. -/
theorem finrank_twoQubitQubitSubspace : Module.finrank ℂ twoQubitQubitSubspace = 2 := by
  let b : Fin 2 → SystemSpace (Fin 2) 2 := ![singletKet, configKet ![0, 0]]
  have hon : Orthonormal ℂ b := by
    rw [orthonormal_iff_ite]
    intro i j
    rcases fin2_eq i with rfl | rfl <;>
      rcases fin2_eq j with rfl | rfl <;>
      simp only [b, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
        zero_ne_one, one_ne_zero]
    · rw [inner_self_eq_norm_sq_to_K, norm_singletKet]; simp
    · simpa [twoQubitProdKet_single] using
        inner_singletKet_prodKet_self (EuclideanSpace.single 0 (1 : ℂ))
    · rw [← inner_conj_symm]
      simpa [twoQubitProdKet_single] using
        congrArg star (inner_singletKet_prodKet_self (EuclideanSpace.single 0 (1 : ℂ)))
    · exact inner_configKet_self _
  have hrange : Set.range b = {singletKet, configKet ![0, 0]} := by ext v; simp [b, or_comm]
  rw [twoQubitQubitSubspace, ← hrange]
  simpa using finrank_span_eq_card hon.linearIndependent

/-- For any unit vector $|\varphi\rangle \in \mathbb{C}^2$, there exists $U \in \mathrm{SU}(2)$
such that $U^\dagger \otimes U^\dagger$ aligns $\alpha|\phi_-\rangle +
\beta|\varphi\rangle\otimes|\varphi\rangle$ to $\alpha|\phi_-\rangle + \beta|0, 0\rangle$
linearly onto the $2$-dimensional qubit subspace. -/
theorem exists_specialUnitary_superposition_alignment {φ : ParticleSpace (Fin 2)}
    (hφ : ‖φ‖ = 1) :
    ∃ U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ,
      Uᴴ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      (∀ α β : ℂ,
        Matrix.toEuclideanLin (twoQubitTensorMat Uᴴ Uᴴ)
          (α • singletKet + β • twoQubitProdKet φ φ) =
            α • singletKet + β • configKet ![0, 0]) ∧
      Submodule.map (Matrix.toEuclideanLin (twoQubitTensorMat Uᴴ Uᴴ))
        (Submodule.span ℂ {singletKet, twoQubitProdKet φ φ}) = twoQubitQubitSubspace := by
  obtain ⟨U, hU, hU0⟩ := exists_specialUnitary_toEuclideanLin_single_zero_eq hφ
  have hU_unit := (Matrix.mem_specialUnitaryGroup_iff.mp hU).1
  have hUstar_su : Uᴴ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    Matrix.mem_specialUnitaryGroup_iff.mpr ⟨conjTranspose_mem_unitaryGroup hU_unit,
      by rw [Matrix.det_conjTranspose, (Matrix.mem_specialUnitaryGroup_iff.mp hU).2, star_one]⟩
  have halign : Matrix.toEuclideanLin Uᴴ φ = EuclideanSpace.single 0 1 := by
    have hUU : Uᴴ * U = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU_unit
    rw [← hU0, ← toEuclideanLin_mul_apply, hUU, toEuclideanLin_one]
  refine ⟨U, hU, hUstar_su, fun α β ↦ ?_, ?_⟩
  · rw [map_add, map_smul, map_smul, toEuclideanLin_twoQubitTensorMat_singletKet hUstar_su,
      toEuclideanLin_twoQubitTensorMat_prodKet, halign, twoQubitProdKet_single]
  · rw [Submodule.map_span, Set.image_pair, toEuclideanLin_twoQubitTensorMat_singletKet hUstar_su,
      toEuclideanLin_twoQubitTensorMat_prodKet, halign, twoQubitProdKet_single,
      twoQubitQubitSubspace]

/-! ### Example 3 (`qrf.tex:318-326`): Two-qubit local unitary Schmidt canonical states -/

/-- Set of ordered two-qubit Schmidt canonical states
$\sqrt{\alpha_0}|0, 0\rangle + \sqrt{\alpha_1}|1, 1\rangle$ with $0 \le \alpha_1 \le \alpha_0$ and
$\alpha_0 + \alpha_1 = 1$. -/
noncomputable def schmidtCanonicalSet : Set (SystemSpace (Fin 2) 2) :=
  {ψ | ∃ α₀ α₁ : ℝ, 0 ≤ α₁ ∧ α₁ ≤ α₀ ∧ α₀ + α₁ = 1 ∧
    ψ = (Real.sqrt α₀ : ℂ) • configKet ![0, 0] + (Real.sqrt α₁ : ℂ) • configKet ![1, 1]}

/-- Every normalized two-qubit state is locally-unitary equivalent under $U \otimes V$ to an
ordered Schmidt canonical state. -/
theorem exists_unitary_twoQubitTensorMat_mem_schmidtCanonicalSet {ψ : SystemSpace (Fin 2) 2}
    (hψ : ‖ψ‖ = 1) :
    ∃ U ∈ Matrix.unitaryGroup (Fin 2) ℂ, ∃ V ∈ Matrix.unitaryGroup (Fin 2) ℂ,
      Matrix.toEuclideanLin (twoQubitTensorMat U V) ψ ∈ schmidtCanonicalSet := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ ψ ![i, j]
  obtain ⟨⟨α₀, α₁⟩, ⟨hle, W, hW, hWeq⟩, _⟩ :=
    exists_unique_ordered_diagTwo_of_isHermitian (Matrix.isHermitian_conjTranspose_mul_self M)
  let V₀ : Matrix (Fin 2) (Fin 2) ℂ := Wᴴ
  let B : Matrix (Fin 2) (Fin 2) ℂ := M * V₀
  have hBB : Bᴴ * B = diagTwo α₀ α₁ := by
    calc Bᴴ * B = W * (Mᴴ * M) * Wᴴ := by simp [B, V₀, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = diagTwo α₀ α₁ := by simpa [conjAction_apply_eq] using hWeq
  have hα_nn : 0 ≤ α₀ ∧ 0 ≤ α₁ := by
    have hp :=
      Matrix.posSemidef_diagonal_iff.mp (hBB ▸ Matrix.posSemidef_conjTranspose_mul_self B)
    exact ⟨by simpa using hp 0, by simpa using hp 1⟩
  have hsum : α₀ + α₁ = 1 := by
    have htr1 : (diagTwo α₀ α₁).trace = (Mᴴ * M).trace := by
      rw [← hWeq, conjAction_apply_eq]
      exact Matrix.trace_conj_of_conjTranspose_mul_self
        (by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW)
        (Mᴴ * M)
    have htr2 : (Mᴴ * M).trace = 1 := by
      have hnorm : ⟪ψ, ψ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ]; simp
      rw [PiLp.inner_apply, ← finTwoFunEquiv.symm.sum_comp, Fintype.sum_prod_type] at hnorm
      rw [Matrix.trace, ← hnorm]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, M,
        Matrix.of_apply, finTwoFunEquiv, Equiv.coe_fn_symm_mk, RCLike.inner_apply,
        RCLike.star_def]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    simpa using congrArg Complex.re (htr1.trans htr2)
  have hα₀_pos : 0 < α₀ := by linarith
  let c : Fin 2 → ParticleSpace (Fin 2) := fun j ↦ WithLp.toLp 2 fun i ↦ B i j
  have hc (j k : Fin 2) : ⟪c j, c k⟫_ℂ = diagTwo α₀ α₁ j k :=
    (inner_colVec B B j k).trans (by rw [hBB])
  let u₀ : ParticleSpace (Fin 2) := (((Real.sqrt α₀)⁻¹ : ℝ) : ℂ) • c 0
  let u₁ : ParticleSpace (Fin 2) :=
    if α₁ = 0 then WithLp.toLp 2 ![-star (u₀ 1), star (u₀ 0)]
    else (((Real.sqrt α₁)⁻¹ : ℝ) : ℂ) • c 1
  let u : Fin 2 → ParticleSpace (Fin 2) := fun j ↦ if j = 0 then u₀ else u₁
  have hu00 : ⟪u₀, u₀⟫_ℂ = 1 := by
    rw [inner_smul_left, inner_smul_right, hc 0 0, Complex.conj_ofReal]
    simp only [diagTwo_apply, ↓reduceIte, Matrix.cons_val_zero]
    norm_cast; field_simp; exact (Real.sq_sqrt hα₀_pos.le).symm
  have hu01 : ⟪u₀, u₁⟫_ℂ = 0 := by
    by_cases h1 : α₁ = 0
    · simp only [u₁, h1, ↓reduceIte, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
        RCLike.star_def, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · simp only [u₁, h1, ↓reduceIte, inner_smul_right]
      have h01 : ⟪u₀, c 1⟫_ℂ = 0 := by
        simp only [u₀, inner_smul_left]
        rw [hc 0 1]
        simp
      rw [h01, mul_zero]
  have hu11 : ⟪u₁, u₁⟫_ℂ = 1 := by
    by_cases h1 : α₁ = 0
    · have hu0s : (starRingEnd ℂ) (u₀ 0) * u₀ 0 + (starRingEnd ℂ) (u₀ 1) * u₀ 1 = 1 := by
        simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply] at hu00
        linear_combination hu00
      simp only [u₁, h1, ↓reduceIte, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
        RCLike.star_def, Matrix.cons_val_zero, Matrix.cons_val_one, map_neg,
        starRingEnd_self_apply]
      linear_combination hu0s
    · have hα₁_pos : 0 < α₁ := lt_of_le_of_ne hα_nn.2 (Ne.symm h1)
      simp only [u₁, h1, ↓reduceIte, inner_smul_left, inner_smul_right, hc 1 1,
        Complex.conj_ofReal, diagTwo_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      norm_cast; field_simp; exact (Real.sq_sqrt hα₁_pos.le).symm
  let U₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ u j i
  have hU₀_unit : U₀ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext j k
    have hj : (U₀ᴴ * U₀) j k = ⟪u j, u k⟫_ℂ := (inner_colVec U₀ U₀ j k).symm
    rw [hj]
    rcases fin2_eq j with rfl | rfl <;>
      rcases fin2_eq k with rfl | rfl
    · change ⟪u₀, u₀⟫_ℂ = 1; exact hu00
    · change ⟪u₀, u₁⟫_ℂ = 0; exact hu01
    · change ⟪u₁, u₀⟫_ℂ = 0; rw [← inner_conj_symm, hu01, map_zero]
    · change ⟪u₁, u₁⟫_ℂ = 1; exact hu11
  let U : Matrix (Fin 2) (Fin 2) ℂ := U₀ᴴ
  let V : Matrix (Fin 2) (Fin 2) ℂ := V₀ᵀ
  have hV_unit : V ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    have hV₀_mul : V₀ * V₀ᴴ = 1 := by
      change Wᴴ * (Wᴴ)ᴴ = 1
      exact Matrix.mem_unitaryGroup_iff.mp (conjTranspose_mem_unitaryGroup hW)
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    calc Vᴴ * V = (V₀ᴴ)ᵀ * V₀ᵀ := rfl
      _ = (V₀ * V₀ᴴ)ᵀ := (Matrix.transpose_mul V₀ V₀ᴴ).symm
      _ = 1 := by rw [hV₀_mul, Matrix.transpose_one]
  refine ⟨U, conjTranspose_mem_unitaryGroup hU₀_unit, V, hV_unit, α₀, α₁, hα_nn.2, hle, hsum, ?_⟩
  have hUB : U * B = diagTwo (Real.sqrt α₀) (Real.sqrt α₁) := by
    ext j k
    have hj : (U * B) j k = ⟪u j, c k⟫_ℂ := (inner_colVec U₀ B j k).symm
    rw [hj]
    rcases fin2_eq j with rfl | rfl <;>
      rcases fin2_eq k with rfl | rfl <;> simp only [u]
    · simp only [↓reduceIte, u₀, inner_smul_left, hc 0 0, Complex.conj_ofReal, diagTwo_apply,
        Matrix.cons_val_zero]
      norm_cast; field_simp; exact (Real.sq_sqrt hα₀_pos.le).symm
    · simp only [↓reduceIte, u₀, inner_smul_left]
      rw [hc 0 1]
      simp
    · simp only [one_ne_zero, ↓reduceIte, diagTwo_apply]
      by_cases h1 : α₁ = 0
      · have hc0u : c 0 = ((Real.sqrt α₀ : ℝ) : ℂ) • u₀ := by
          simp only [u₀, smul_smul]; norm_cast
          rw [mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hα₀_pos), one_smul]
        have hu10 : ⟪u₁, u₀⟫_ℂ = 0 := by rw [← inner_conj_symm, hu01, map_zero]
        rw [hc0u, inner_smul_right, hu10, mul_zero]
      · simp only [u₁, h1, ↓reduceIte, inner_smul_left]
        rw [hc 1 0]
        simp
    · simp only [one_ne_zero, ↓reduceIte, diagTwo_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      by_cases h1 : α₁ = 0
      · have hc1z : c 1 = 0 := inner_self_eq_zero.mp (by rw [hc 1 1, h1]; simp)
        simp [h1, hc1z]
      · have hα₁_pos : 0 < α₁ := lt_of_le_of_ne hα_nn.2 (Ne.symm h1)
        simp only [u₁, h1, ↓reduceIte, inner_smul_left, hc 1 1, Complex.conj_ofReal,
          diagTwo_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
        norm_cast; field_simp; exact (Real.sq_sqrt hα₁_pos.le).symm
  ext x
  have hact : Matrix.toEuclideanLin (twoQubitTensorMat U V) ψ x = (U * B) (x 0) (x 1) := by
    change (twoQubitTensorMat U V *ᵥ ψ.ofLp) x = (U * (M * V₀)) (x 0) (x 1)
    rw [Matrix.mulVec, dotProduct, ← finTwoFunEquiv.symm.sum_comp, Fintype.sum_prod_type]
    simp only [finTwoFunEquiv, Equiv.coe_fn_symm_mk, twoQubitTensorMat_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mul_apply, M, Matrix.of_apply, V,
      Matrix.transpose_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [hact, hUB]
  obtain ⟨a, b, rfl⟩ : ∃ a b : Fin 2, x = ![a, b] :=
    ⟨x 0, x 1, funext fun i ↦ by rcases fin2_eq i with rfl | rfl <;> rfl⟩
  rcases fin2_eq a with rfl | rfl <;>
    rcases fin2_eq b with rfl | rfl <;>
    simp [configKet_apply, funext_iff, Fin.forall_fin_two]

/-- The basis ket $|0, 0\rangle$ belongs to `schmidtCanonicalSet`. -/
theorem configKet_zero_zero_mem_schmidtCanonicalSet :
    configKet ![0, 0] ∈ schmidtCanonicalSet :=
  ⟨1, 0, le_rfl, zero_le_one, by norm_num, by simp⟩

/-- The phase-flipped ket $-|0, 0\rangle$ does not belong to `schmidtCanonicalSet`. -/
theorem neg_configKet_zero_zero_not_mem_schmidtCanonicalSet :
    (-1 : ℂ) • configKet ![0, 0] ∉ schmidtCanonicalSet := by
  rintro ⟨α₀, α₁, _, _, _, h⟩
  have h0 := congrArg (fun v : SystemSpace (Fin 2) 2 ↦ (v ![0, 0]).re) h
  have hne : (![0, 0] : Fin 2 → Fin 2) ≠ ![1, 1] := fun hc ↦ by simpa using congrFun hc 0
  simp [configKet_apply_of_ne hne] at h0
  linarith [Real.sqrt_nonneg α₀]

/-- The ket $|1, 1\rangle$ does not belong to `schmidtCanonicalSet`. -/
theorem configKet_one_one_not_mem_schmidtCanonicalSet :
    configKet ![1, 1] ∉ schmidtCanonicalSet := by
  rintro ⟨α₀, α₁, h1, hle, hsum, h⟩
  have h0 := congrArg (fun v : SystemSpace (Fin 2) 2 ↦ (v ![0, 0]).re) h
  have hne : (![0, 0] : Fin 2 → Fin 2) ≠ ![1, 1] := fun hc ↦ by simpa using congrFun hc 0
  simp [configKet_apply_of_ne hne] at h0
  have hα₀ : α₀ = 0 := by
    have hsq := congrArg (· ^ 2) h0.symm
    rw [Real.sq_sqrt (h1.trans hle)] at hsq
    simpa using hsq
  linarith

/-- The Schmidt canonical set is not the unit sphere of any complex linear subspace of
$\mathcal{H}^{\otimes 2}$. -/
theorem not_exists_submodule_eq_schmidtCanonicalSet :
    ¬ ∃ W : Submodule ℂ (SystemSpace (Fin 2) 2), schmidtCanonicalSet = {ψ ∈ W | ‖ψ‖ = 1} := by
  rintro ⟨W, hW⟩
  have h00 : configKet ![0, 0] ∈ W := by
    have hm := configKet_zero_zero_mem_schmidtCanonicalSet; rw [hW] at hm; exact hm.1
  have hneg : (-1 : ℂ) • configKet ![0, 0] ∈ schmidtCanonicalSet := by
    rw [hW]
    refine ⟨W.smul_mem (-1) h00, ?_⟩
    rw [norm_smul, norm_neg, norm_one, one_mul, norm_configKet]
  exact neg_configKet_zero_zero_not_mem_schmidtCanonicalSet hneg

/-! ### Example 6 (`qrf.tex:441-457`): Conditional symmetries and inversion-swap counterexample -/

/-- Every global translation channel is a symmetry channel of the $\mathcal{G}$-system. -/
theorem IsGlobalTransChannel.isSymmetryChannel {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} [NeZero N] {Φ : SystemMat G N →ₗ[ℂ] SystemMat G N}
    (hΦ : IsGlobalTransChannel Φ) : IsSymmetryChannel Φ := by
  rcases (isGlobalTransChannel_def Φ).mp hΦ with ⟨g, rfl⟩
  exact (isSymmetryChannel_def _).mpr
    ⟨globalTransMat G N g, isGSystemSymmetry_globalTransMat g, rfl⟩

/-- Two-particle conditional translation $U = \bigoplus_{h \in \mathcal{G}} U_h^{\otimes 2}$
acting by $|g_1, g_2\rangle \mapsto |g_2, g_1^{-1} g_2^2\rangle$. -/
noncomputable def relShiftTwoMat {G : Type*} [CommGroup G] : SystemMat G 2 :=
  condTransMat (fun h : Fin 1 → G ↦ h 0)

/-- Defining formula for `relShiftTwoMat`. -/
theorem relShiftTwoMat_def {G : Type*} [CommGroup G] :
    (relShiftTwoMat (G := G)) = condTransMat (fun h : Fin 1 → G ↦ h 0) := by rfl

/-- Action of `relShiftTwoMat` on computational basis kets:
$|x_0, x_1\rangle \mapsto |x_1, x_0^{-1} x_1^2\rangle$. -/
theorem toEuclideanLin_relShiftTwoMat_configKet {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] (x : Fin 2 → G) :
    Matrix.toEuclideanLin (relShiftTwoMat (G := G)) (configKet x) =
      configKet ![x 1, (x 0)⁻¹ * x 1 ^ 2] := by
  rw [relShiftTwoMat_def, toEuclideanLin_condTransMat_configKet]
  congr 1; ext i
  rcases fin2_eq i with rfl | rfl
  · simp [relTuple_apply]
  · simp only [relTuple_apply, sq, Matrix.cons_val_one]; ac_rfl

/-- `relShiftTwoMat` is a valid two-particle $\mathcal{G}$-system symmetry. -/
theorem isGSystemSymmetry_relShiftTwoMat {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] :
    IsGSystemSymmetry (relShiftTwoMat (G := G)) := isGSystemSymmetry_condTransMat _

/-- For any nontrivial finite Abelian group $\mathcal{G}$, the conjugation channel of
`relShiftTwoMat` is not a global translation channel. -/
theorem not_isGlobalTransChannel_conjChannel_relShiftTwoMat {G : Type*} [CommGroup G] [Fintype G]
    [Nontrivial G] :
    ¬ IsGlobalTransChannel (conjChannel (relShiftTwoMat (G := G))) := by
  classical
  intro hglob
  rcases (isGlobalTransChannel_def _).mp hglob with ⟨g, hg⟩
  have hconj (U : SystemMat G 2) (x : Fin 2 → G) :
      conjAction U (ketBra (configKet x) (configKet x)) =
        ketBra (Matrix.toEuclideanLin U (configKet x))
          (Matrix.toEuclideanLin U (configKet x)) := by
    rw [conjAction_apply_eq, mul_ketBra, ketBra_mul, Matrix.conjTranspose_conjTranspose]
  have h1 : ketBra (configKet (![1, 1] : Fin 2 → G)) (configKet ![1, 1]) =
      ketBra (configKet ![g, g]) (configKet ![g, g]) := by
    have h1' := LinearMap.congr_fun hg (ketBra (configKet ![1, 1]) (configKet ![1, 1]))
    simp only [conjChannel_apply, hconj, toEuclideanLin_relShiftTwoMat_configKet,
      toEuclideanLin_globalTransMat_configKet] at h1'
    have hL : (![(1 : G), (1 : G)⁻¹ * 1 ^ 2] : Fin 2 → G) = ![1, 1] := by simp
    have hR : (fun i ↦ g * (![1, 1] : Fin 2 → G) i) = ![g, g] := by
      ext i; rcases fin2_eq i with rfl | rfl <;> simp
    simpa [hL, hR] using h1'
  have hg1 : g = 1 := by
    by_contra hne
    have hvec : (![g, g] : Fin 2 → G) ≠ ![1, 1] := fun hc ↦ hne (congrFun hc 0)
    have hent := congrArg (fun M : SystemMat G 2 ↦ M ![1, 1] ![1, 1]) h1
    simp [ketBra_apply, configKet_apply_of_ne hvec.symm] at hent
  subst hg1
  obtain ⟨a, ha⟩ := exists_ne (1 : G)
  have h2 : ketBra (configKet ![a, a ^ 2]) (configKet ![a, a ^ 2]) =
      ketBra (configKet ![1, a]) (configKet ![1, a]) := by
    have h2' := LinearMap.congr_fun hg (ketBra (configKet ![1, a]) (configKet ![1, a]))
    simp only [conjChannel_apply] at h2'
    rw [hconj, toEuclideanLin_relShiftTwoMat_configKet, globalTransMat_one,
      conjAction_apply_eq, Matrix.conjTranspose_one, one_mul, mul_one] at h2'
    simpa using h2'
  have hvec : (![a, a ^ 2] : Fin 2 → G) ≠ ![1, a] := fun hc ↦ ha (congrFun hc 0)
  have hent := congrArg (fun M : SystemMat G 2 ↦ M ![1, a] ![1, a]) h2
  simp [ketBra_apply, configKet_apply_of_ne hvec.symm] at hent

/-- The two-particle inversion-swap operator $V|g_1, g_2\rangle = |g_2^{-1}, g_1^{-1}\rangle$. -/
noncomputable def invSwapTwoMat {G : Type*} [Group G] : SystemMat G 2 :=
  permMat
    { toFun := fun x i ↦ if i = 0 then (x 1)⁻¹ else (x 0)⁻¹
      invFun := fun x i ↦ if i = 0 then (x 1)⁻¹ else (x 0)⁻¹
      left_inv := fun x ↦ by
        ext i; rcases fin2_eq i with rfl | rfl <;> simp
      right_inv := fun x ↦ by
        ext i; rcases fin2_eq i with rfl | rfl <;> simp }

/-- Action of `invSwapTwoMat` on computational basis kets:
$|x_0, x_1\rangle \mapsto |x_1^{-1}, x_0^{-1}\rangle$. -/
theorem toEuclideanLin_invSwapTwoMat_configKet {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (x : Fin 2 → G) :
    Matrix.toEuclideanLin (invSwapTwoMat (G := G)) (configKet x) =
      configKet ![(x 1)⁻¹, (x 0)⁻¹] := by
  rw [invSwapTwoMat, toEuclideanLin_permMat_configKet]
  congr 1; ext i; rcases fin2_eq i with rfl | rfl <;> rfl

/-- `invSwapTwoMat` is always unitary. -/
theorem invSwapTwoMat_mem_unitaryGroup {G : Type*} [Group G] [Fintype G] [DecidableEq G] :
    (invSwapTwoMat (G := G)) ∈ Matrix.unitaryGroup (Fin 2 → G) ℂ := permMat_mem_unitaryGroup _

/-- `invSwapTwoMat` maps every classical configuration basis ket to a classical configuration
basis ket. -/
theorem invSwapTwoMat_maps_configKet {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (x : Fin 2 → G) :
    ∃ x' : Fin 2 → G,
      Matrix.toEuclideanLin (invSwapTwoMat (G := G)) (configKet x) = configKet x' :=
  ⟨![(x 1)⁻¹, (x 0)⁻¹], toEuclideanLin_invSwapTwoMat_configKet x⟩

/-- `invSwapTwoMat` preserves every relative-position sector $\mathcal{H}_h$ for every finite
Abelian group $\mathcal{G}$. -/
theorem invSwapTwoMat_preserves_relSector {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (g : G) (h : Fin 1 → G) :
    ∃ g' : G,
      Matrix.toEuclideanLin (invSwapTwoMat (G := G)) (configKet (configOfRel g h)) =
        configKet (configOfRel g' h) := by
  refine ⟨(h 0 * g)⁻¹, ?_⟩
  rw [toEuclideanLin_invSwapTwoMat_configKet]
  have h1 : relCoord h (1 : Fin 2) = h 0 := relCoord_succ (N := 2) h 0
  congr 1; ext i
  rcases fin2_eq i with rfl | rfl <;> simp [configOfRel_apply, h1, mul_inv_rev]

/-- Sharp characterization of the inversion-swap symmetry postulate: `invSwapTwoMat` is a
$\mathcal{G}$-system symmetry if and only if every element satisfies $g^2 = 1$. -/
theorem isGSystemSymmetry_invSwapTwoMat_iff {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] :
    IsGSystemSymmetry (invSwapTwoMat (G := G)) ↔ ∀ g : G, g * g = 1 := by
  rw [isGSystemSymmetry_def]
  refine ⟨fun ⟨_, _, _, h3⟩ g ↦ ?_, fun hsq ↦ ?_⟩
  · have hx : configKet ![g, g] =
        Matrix.toEuclideanLin (globalTransMat G 2 g) (configKet ![1, 1]) := by
      rw [toEuclideanLin_globalTransMat_configKet]
      congr 1; ext i; rcases fin2_eq i with rfl | rfl <;> simp
    have hact := h3 g ![g, g] ![1, 1] hx
    rw [toEuclideanLin_invSwapTwoMat_configKet, toEuclideanLin_invSwapTwoMat_configKet,
      toEuclideanLin_globalTransMat_configKet] at hact
    have h0 := congrFun (configKet_injective hact) 0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inv_one, mul_one] at h0
    calc g * g = g⁻¹ * g := by rw [h0]
      _ = 1 := inv_mul_cancel g
  · refine ⟨invSwapTwoMat_mem_unitaryGroup, invSwapTwoMat_maps_configKet,
      invSwapTwoMat_preserves_relSector, fun g x j hxj ↦ ?_⟩
    have hx : x = fun i ↦ g * j i :=
      configKet_injective (hxj.trans (toEuclideanLin_globalTransMat_configKet g j))
    subst hx
    rw [toEuclideanLin_invSwapTwoMat_configKet, toEuclideanLin_invSwapTwoMat_configKet,
      toEuclideanLin_globalTransMat_configKet]
    have hinv : ∀ a : G, a⁻¹ = a := fun a ↦ inv_eq_of_mul_eq_one_right (hsq a)
    congr 1; ext i
    rcases fin2_eq i with rfl | rfl <;> simp [mul_inv_rev, hinv g, mul_comm]

/-- The cyclic group $\mathbb{Z}_2$ in multiplicative notation is nontrivial. -/
theorem nontrivial_multiplicative_zmod_two : Nontrivial (Multiplicative (ZMod 2)) :=
  ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩

/-- On $\mathcal{G} = \mathbb{Z}_2$, the inversion-swap operator `invSwapTwoMat` is a valid
$\mathcal{G}$-system symmetry. -/
theorem isGSystemSymmetry_invSwapTwoMat_zmod_two :
    IsGSystemSymmetry (invSwapTwoMat (G := Multiplicative (ZMod 2))) := by
  rw [isGSystemSymmetry_invSwapTwoMat_iff]
  intro g; fin_cases g <;> rfl

/-- For every $n \ge 3$, the inversion-swap operator on $\mathbb{Z}_n$ fails to be a
$\mathcal{G}$-system symmetry. -/
theorem not_isGSystemSymmetry_invSwapTwoMat_zmod {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    ¬ IsGSystemSymmetry (invSwapTwoMat (G := Multiplicative (ZMod n))) := by
  rw [isGSystemSymmetry_invSwapTwoMat_iff]
  intro h
  have hz : ((2 : ℕ) : ZMod n) = 0 := by
    simpa [one_add_one_eq_two] using congrArg Multiplicative.toAdd
      (h (Multiplicative.ofAdd (1 : ZMod n)))
  have hle : n ≤ 2 := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 n).mp hz)
  omega

/-! ### Example 8 (`ExCyclic`, `qrf.tex:494-507`) and Example 20 (`ExCenterMass`) -/

private noncomputable def zmodRoot (n : ℕ) (z : ZMod n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (z.val : ℂ) / n)

private lemma zmodRoot_add (n : ℕ) [NeZero n] (a b : ZMod n) :
    zmodRoot n (a + b) = zmodRoot n a * zmodRoot n b := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hcast : (a.val : ℂ) + (b.val : ℂ) =
      ((a + b).val : ℂ) + (((a.val + b.val) / n : ℕ) : ℂ) * (n : ℂ) := by
    exact_mod_cast (by rw [ZMod.val_add, mul_comm, Nat.mod_add_div] :
      a.val + b.val = (a + b).val + ((a.val + b.val) / n) * n)
  have hexp : 2 * Real.pi * Complex.I * (a.val : ℂ) / n +
      2 * Real.pi * Complex.I * (b.val : ℂ) / n =
      2 * Real.pi * Complex.I * ((a + b).val : ℂ) / n +
        (((a.val + b.val) / n : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [← add_div, ← mul_add, hcast]; field_simp [hn]
  rw [zmodRoot, zmodRoot, zmodRoot, ← Complex.exp_add, hexp, Complex.exp_add,
    Complex.exp_nat_mul_two_pi_mul_I, mul_one]

private lemma cyclic_exp_eq_zmodRoot (n : ℕ) [NeZero n] (k g : ZMod n) :
    Complex.exp (2 * Real.pi * Complex.I * (k.val * g.val : ℂ) / n) = zmodRoot n (k * g) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  let m := k.val * g.val
  have hcast : (k.val : ℂ) * (g.val : ℂ) =
      ((m : ZMod n).val : ℂ) + ((m / n : ℕ) : ℂ) * (n : ℂ) := by
    exact_mod_cast (by rw [ZMod.val_natCast, mul_comm, Nat.mod_add_div] :
      m = (m : ZMod n).val + (m / n) * n)
  have hexp : 2 * Real.pi * Complex.I * (k.val * g.val : ℂ) / n =
      2 * Real.pi * Complex.I * ((m : ZMod n).val : ℂ) / n +
        ((m / n : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hcast]; field_simp [hn]
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have hmk : (m : ZMod n) = k * g := by simp [m]
  change zmodRoot n (m : ZMod n) = zmodRoot n (k * g)
  rw [hmk]

/-- The $k$-th Fourier character $\chi_k(g) = e^{i \frac{2\pi}{n} k g}$ on
`Multiplicative (ZMod n)`. -/
noncomputable def cyclicChar (n : ℕ) [NeZero n] (k : ZMod n) :
    MulChar (Multiplicative (ZMod n)) ℂ where
  toFun x :=
    Complex.exp (2 * Real.pi * Complex.I * (k.val * (Multiplicative.toAdd x).val : ℂ) / n)
  map_one' := by simp
  map_mul' x y := by
    rw [cyclic_exp_eq_zmodRoot, cyclic_exp_eq_zmodRoot, cyclic_exp_eq_zmodRoot]
    change zmodRoot n (k * (Multiplicative.toAdd x + Multiplicative.toAdd y)) = _
    rw [mul_add, zmodRoot_add]
  map_nonunit' a ha := absurd (Group.isUnit a) ha

/-- Evaluation of `cyclicChar n k` at `Multiplicative.ofAdd g`. -/
@[simp]
theorem cyclicChar_apply (n : ℕ) [NeZero n] (k g : ZMod n) :
    cyclicChar n k (Multiplicative.ofAdd g) =
      Complex.exp (2 * Real.pi * Complex.I * (k.val * g.val : ℂ) / n) := by rfl

/-- Group isomorphism `Multiplicative (ZMod n) ≃* MulChar (Multiplicative (ZMod n)) ℂ` sending
`k` to the Fourier character `cyclicChar n k`. -/
noncomputable def cyclicCharEquiv (n : ℕ) [NeZero n] :
    Multiplicative (ZMod n) ≃* MulChar (Multiplicative (ZMod n)) ℂ := by
  let φ : Multiplicative (ZMod n) →* MulChar (Multiplicative (ZMod n)) ℂ :=
    { toFun := fun k ↦ cyclicChar n (Multiplicative.toAdd k)
      map_one' := DFunLike.ext _ _ fun x ↦ by
        simp [cyclicChar, MulChar.one_apply (Group.isUnit x)]
      map_mul' := fun k₁ k₂ ↦ DFunLike.ext _ _ fun x ↦ by
        change cyclicChar n (Multiplicative.toAdd k₁ + Multiplicative.toAdd k₂)
            (Multiplicative.ofAdd (Multiplicative.toAdd x)) =
          cyclicChar n (Multiplicative.toAdd k₁) (Multiplicative.ofAdd (Multiplicative.toAdd x)) *
            cyclicChar n (Multiplicative.toAdd k₂) (Multiplicative.ofAdd (Multiplicative.toAdd x))
        simp_rw [cyclicChar_apply, cyclic_exp_eq_zmodRoot, add_mul, zmodRoot_add] }
  have hinj : Function.Injective φ := by
    intro k₁ k₂ h
    have h1 := congrArg (fun χ : MulChar (Multiplicative (ZMod n)) ℂ ↦
      χ (Multiplicative.ofAdd (1 : ZMod n))) h
    change cyclicChar n (Multiplicative.toAdd k₁) (Multiplicative.ofAdd (1 : ZMod n)) =
      cyclicChar n (Multiplicative.toAdd k₂) (Multiplicative.ofAdd (1 : ZMod n)) at h1
    rw [cyclicChar_apply, cyclicChar_apply] at h1
    by_cases hn1 : n = 1
    · subst hn1; exact Subsingleton.elim k₁ k₂
    · simp only [ZMod.val_one'' hn1, Nat.cast_one, mul_one] at h1
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp h1
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      have hrat : ((Multiplicative.toAdd k₁).val : ℂ) / n =
          ((Multiplicative.toAdd k₂).val : ℂ) / n + (m : ℂ) :=
        mul_left_cancel₀ h2pi (by linear_combination hm)
      have hint : ((Multiplicative.toAdd k₁).val : ℤ) - ((Multiplicative.toAdd k₂).val : ℤ) =
          m * n := by
        have hrat' : ((Multiplicative.toAdd k₁).val : ℂ) - ((Multiplicative.toAdd k₂).val : ℂ) =
            (m : ℂ) * n := by field_simp [hn] at hrat; linear_combination hrat
        exact_mod_cast hrat'
      have hlt1 := ZMod.val_lt (Multiplicative.toAdd k₁)
      have hlt2 := ZMod.val_lt (Multiplicative.toAdd k₂)
      have hm0 : m = 0 := by
        by_contra hmne
        rcases lt_or_gt_of_ne hmne with hneg | hpos <;> nlinarith
      rw [hm0, zero_mul, sub_eq_zero] at hint
      exact Multiplicative.toAdd.injective (ZMod.val_injective n (by omega))
  exact MulEquiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr
    ⟨hinj, (card_mulChar_complex (Multiplicative (ZMod n))).symm⟩)

/-- Evaluation of `cyclicCharEquiv`. -/
@[simp]
theorem cyclicCharEquiv_apply (n : ℕ) [NeZero n] (k : ZMod n) :
    cyclicCharEquiv n (Multiplicative.ofAdd k) = cyclicChar n k := by rfl

/-- Explicit discrete Fourier transform expansion of the cyclic character eigenstate
$|\mathbf{h}; \chi_k\rangle$. -/
theorem charState_cyclicChar_eq {n : ℕ} [NeZero n] {N : ℕ}
    (h : Fin (N - 1) → Multiplicative (ZMod n)) (k : ZMod n) :
    charState h (cyclicChar n k) =
      ((Real.sqrt n : ℂ)⁻¹) •
        ∑ g : ZMod n,
          Complex.exp (-(2 * Real.pi * Complex.I * (k.val * g.val : ℂ) / n)) •
            configKet (configOfRel (Multiplicative.ofAdd g) h) := by
  rw [charState_def, show Fintype.card (Multiplicative (ZMod n)) = n by simp [ZMod.card]]
  congr 1
  rw [(Equiv.sum_comp (Multiplicative.ofAdd (α := ZMod n)) _).symm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hinv : cyclicChar n k (Multiplicative.ofAdd g)⁻¹ =
      (cyclicChar n k (Multiplicative.ofAdd g))⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← map_mul, mul_inv_cancel, map_one])
  rw [hinv, cyclicChar_apply, Complex.exp_neg]

/-- Eigenvalue law of global translations on the cyclic character eigenstate
$|\mathbf{h}; \chi_k\rangle$. -/
theorem toEuclideanLin_globalTransMat_charState_cyclicChar {n : ℕ} [NeZero n] {N : ℕ}
    (g : ZMod n) (h : Fin (N - 1) → Multiplicative (ZMod n)) (k : ZMod n) :
    Matrix.toEuclideanLin
        (globalTransMat (Multiplicative (ZMod n)) N (Multiplicative.ofAdd g))
        (charState h (cyclicChar n k)) =
      Complex.exp (2 * Real.pi * Complex.I * (k.val * g.val : ℂ) / n) •
        charState h (cyclicChar n k) := by
  rw [toEuclideanLin_globalTransMat_charState, cyclicChar_apply]

/-- Center-of-mass conditional shift $g(\mathbf{h}) = -\lfloor \frac{1}{m} \sum_{j=1}^{N-1}
m_{j+1} h_j \rfloor \pmod n$ on $\mathbb{Z}_n$. -/
noncomputable def centerOfMassShift (n : ℕ) {N : ℕ} (m : Fin N → ℝ)
    (h : Fin (N - 1) → Multiplicative (ZMod n)) : Multiplicative (ZMod n) :=
  Multiplicative.ofAdd
    (-(⌊(∑ j : Fin (N - 1),
        m ⟨j.val + 1, by omega⟩ * ((Multiplicative.toAdd (h j)).val : ℝ)) /
      (∑ i : Fin N, m i)⌋ : ZMod n))

/-- Evaluation of `centerOfMassShift`. -/
theorem centerOfMassShift_apply (n : ℕ) {N : ℕ} (m : Fin N → ℝ)
    (h : Fin (N - 1) → Multiplicative (ZMod n)) :
    centerOfMassShift n m h =
      Multiplicative.ofAdd
        (-(⌊(∑ j : Fin (N - 1),
            m ⟨j.val + 1, by omega⟩ * ((Multiplicative.toAdd (h j)).val : ℝ)) /
          (∑ i : Fin N, m i)⌋ : ZMod n)) := by rfl

/-- Center-of-mass conditional global translation operator $U = \bigoplus_{\mathbf{h}}
U_{g(\mathbf{h})}^{\otimes N}$ on $\ell^2(\mathbb{Z}_n)^{\otimes N}$. -/
noncomputable def centerOfMassSymmetry (n : ℕ) {N : ℕ} [NeZero N] (m : Fin N → ℝ) :
    SystemMat (Multiplicative (ZMod n)) N :=
  condTransMat (centerOfMassShift n m)

/-- Defining equality of `centerOfMassSymmetry`. -/
theorem centerOfMassSymmetry_def (n : ℕ) {N : ℕ} [NeZero N] (m : Fin N → ℝ) :
    centerOfMassSymmetry n m = condTransMat (centerOfMassShift n m) := by rfl

/-- The center-of-mass conditional translation operator is a $\mathcal{G}$-system symmetry. -/
theorem isGSystemSymmetry_centerOfMassSymmetry (n : ℕ) [NeZero n] {N : ℕ} [NeZero N]
    (m : Fin N → ℝ) :
    IsGSystemSymmetry (centerOfMassSymmetry n m) :=
  isGSystemSymmetry_condTransMat (centerOfMassShift n m)

end Papers.arxiv_2011_01951
