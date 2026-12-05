module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Thorne, "$\sigma$-Stable Matrices",
   arXiv:2012.04601, https://arxiv.org/abs/2012.04601v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.StodolaCriterion

/-!
# Definitions and Core API for $\sigma$-Stable Matrices

Core definitions and algebraic API for the formalization of Michael Thorne's preprint
*$\sigma$-Stable Matrices* (`arXiv:2012.04601`, `v1`, 2020-11-30):

1. **Diagonal scaling $M_\sigma = M - (1 - \sigma) D$**: `diagScale`, entrywise evaluation lemmas
   `diagScale_apply_self` and `diagScale_apply_of_ne`, specialization at `0` and `1`, and ring-hom
   / complexification compatibility `diagScale_map` and `diagScale_toComplex`.
2. **$\sigma$-stability predicate**: `IsSigmaStable`, characterizing real square matrices $M$
   admitting a positive threshold $\sigma_0 > 0$ at which `spectralAbscissa (diagScale M σ₀) = 0`
   and for every real $\sigma > \sigma_0$, `diagScale M σ` is Hurwitz stable.
3. **Characteristic-polynomial coefficient polynomials $p_i(\sigma)$**: `charpolyCoeffPoly`,
   with `@[simp]` evaluation `eval_charpolyCoeffPoly`, degree-`n` monic coefficient
   `charpolyCoeffPoly_card`, constant-term determinant formula `eval_charpolyCoeffPoly_zero`,
   and trace formula `eval_charpolyCoeffPoly_pred`.
4. **Real root set $\Omega$ of the coefficient polynomials**: `coeffRealRootSet` and finite root
   set `coeffRealRoots`.
5. **Inverse-diagonal scaled matrix $\bar{M}_0 = -D^{-1} M + I$**: `diagInvScale` and its
   entrywise formulas.
6. **Concrete non-vacuity witnesses**: `coupledTwoByTwoWitness` (real leading eigenvalue at the
   stability threshold $\sigma_0 = 2$) and `oscillatoryThreeByThreeWitness` (purely imaginary
   nonzero leading eigenvalues at the stability threshold $\sigma_0 = 1/2$).

## Main declarations

* `Papers.arxiv_2012_04601.diagScale`
* `Papers.arxiv_2012_04601.IsSigmaStable`
* `Papers.arxiv_2012_04601.charpolyCoeffPoly`
* `Papers.arxiv_2012_04601.coeffRealRootSet`
* `Papers.arxiv_2012_04601.coeffRealRoots`
* `Papers.arxiv_2012_04601.diagInvScale`
* `Papers.arxiv_2012_04601.coupledTwoByTwoWitness`
* `Papers.arxiv_2012_04601.oscillatoryThreeByThreeWitness`

## Source correspondence

* `main.tex` (lines 56–66, ): `diagScale`.
* `main.tex` (line 68): `IsSigmaStable`.
* `main.tex` (lines 70–81): `charpolyCoeffPoly`.
* `main.tex` (lines 95–96): `coeffRealRootSet`, `coeffRealRoots`.
* `main.tex` (lines 116–120): `diagInvScale`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for source statement notes.
-/

@[expose] public section

open Filter Matrix Polynomial Topology

namespace Papers.arxiv_2012_04601

/-! ### 1. Diagonal Scaling $M_\sigma$ -/

section DiagScale

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]

/-- Diagonal scaling $M_\sigma = M - (1 - \sigma) D$ of a square matrix `M`, multiplying its
diagonal entries by `σ` while leaving off-diagonal entries unchanged. -/
def diagScale (M : Matrix ι ι R) (σ : R) : Matrix ι ι R :=
  M - (1 - σ) • Matrix.diagonal M.diag

/-- Definitional unfolding of `diagScale`. -/
theorem diagScale_def (M : Matrix ι ι R) (σ : R) :
    diagScale M σ = M - (1 - σ) • Matrix.diagonal M.diag := rfl

@[simp, grind =] theorem diagScale_apply_self (M : Matrix ι ι R) (σ : R) (i : ι) :
    diagScale M σ i i = σ * M i i := by
  simp only [diagScale, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
    Matrix.diag_apply, smul_eq_mul]
  ring

@[simp] theorem diagScale_apply_of_ne (M : Matrix ι ι R) (σ : R) {i j : ι} (hij : i ≠ j) :
    diagScale M σ i j = M i j := by
  simp only [diagScale, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij,
    smul_eq_mul, mul_zero, sub_zero]

/-- Entrywise characterization of `diagScale`. -/
theorem diagScale_apply (M : Matrix ι ι R) (σ : R) (i j : ι) :
    diagScale M σ i j = if i = j then σ * M i i else M i j := by
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

@[simp] theorem diagScale_one (M : Matrix ι ι R) : diagScale M 1 = M := by
  ext i j
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

/-- Specialization of `diagScale` at `0` on the diagonal. -/
theorem diagScale_zero_apply_self (M : Matrix ι ι R) (i : ι) :
    diagScale M 0 i i = 0 := by
  simp

/-- Specialization of `diagScale` at `0` off the diagonal. -/
theorem diagScale_zero_apply_of_ne (M : Matrix ι ι R) {i j : ι} (hij : i ≠ j) :
    diagScale M 0 i j = M i j :=
  diagScale_apply_of_ne M 0 hij

/-- Mapping a diagonally scaled matrix along a ring homomorphism commutes with `diagScale`. -/
theorem diagScale_map {S : Type*} [CommRing S] (f : R →+* S) (M : Matrix ι ι R) (σ : R) :
    (diagScale M σ).map f = diagScale (M.map f) (f σ) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- Complexification of a real diagonally scaled matrix agrees with complex diagonal scaling. -/
theorem diagScale_toComplex (M : Matrix ι ι ℝ) (σ : ℝ) :
    (diagScale M σ).toComplex = diagScale M.toComplex (σ : ℂ) := by
  rw [Matrix.toComplex_real, Matrix.toComplex_real]
  exact diagScale_map (algebraMap ℝ ℂ) M σ

end DiagScale

/-! ### 2. $\sigma$-Stability Predicate -/

section SigmaStable

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real square matrix `M` is **$\sigma$-stable** if there exists a positive threshold `σ₀ > 0`
such that `diagScale M σ₀` has spectral abscissa `0` and every real `σ > σ₀` yields a Hurwitz-stable
matrix `diagScale M σ`. -/
def IsSigmaStable (M : Matrix ι ι ℝ) : Prop :=
  ∃ σ₀ : ℝ, 0 < σ₀ ∧ (diagScale M σ₀).spectralAbscissa = 0 ∧
    ∀ σ : ℝ, σ₀ < σ → (diagScale M σ).IsHurwitzStable

/-- Definitional unfolding of `IsSigmaStable`. -/
theorem isSigmaStable_def (M : Matrix ι ι ℝ) :
    IsSigmaStable M =
      (∃ σ₀ : ℝ, 0 < σ₀ ∧ (diagScale M σ₀).spectralAbscissa = 0 ∧
        ∀ σ : ℝ, σ₀ < σ → (diagScale M σ).IsHurwitzStable) := rfl

@[grind =] theorem isSigmaStable_iff (M : Matrix ι ι ℝ) :
    IsSigmaStable M ↔
      ∃ σ₀ : ℝ, 0 < σ₀ ∧ (diagScale M σ₀).spectralAbscissa = 0 ∧
        ∀ σ : ℝ, σ₀ < σ → (diagScale M σ).IsHurwitzStable := Iff.rfl

/-- Above the threshold `σ₀` of a $\sigma$-stable matrix, every real `σ > σ₀` makes
`diagScale M σ` have strictly negative spectral abscissa. -/
theorem spectralAbscissa_diagScale_lt_zero_of_gt [Nonempty ι] {M : Matrix ι ι ℝ} {σ₀ σ : ℝ}
    (hgt : ∀ w : ℝ, σ₀ < w → (diagScale M w).IsHurwitzStable)
    (hσ : σ₀ < σ) : (diagScale M σ).spectralAbscissa < 0 :=
  (Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero (diagScale M σ)).mp (hgt σ hσ)

end SigmaStable

/-! ### 3. Coefficient Polynomials $p_i(\sigma)$ of the Characteristic Polynomial -/

section CoeffPoly

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The $i$-th coefficient polynomial $p_i(\sigma) \in \mathbb{R}[X]$ of the characteristic
polynomial of $M_\sigma$, extracted from the characteristic polynomial of the polynomial matrix
$M_X$ over $\mathbb{R}[X]$. -/
noncomputable def charpolyCoeffPoly (M : Matrix ι ι ℝ) (i : ℕ) : ℝ[X] :=
  (diagScale (M.map Polynomial.C) Polynomial.X).charpoly.coeff i

/-- Definitional unfolding of `charpolyCoeffPoly`. -/
theorem charpolyCoeffPoly_def (M : Matrix ι ι ℝ) (i : ℕ) :
    charpolyCoeffPoly M i =
      (diagScale (M.map Polynomial.C) Polynomial.X).charpoly.coeff i := rfl

@[simp, grind =] theorem eval_charpolyCoeffPoly (M : Matrix ι ι ℝ) (i : ℕ) (σ : ℝ) :
    (charpolyCoeffPoly M i).eval σ = (diagScale M σ).charpoly.coeff i := by
  have hmap :
      (diagScale (M.map Polynomial.C) Polynomial.X).map (Polynomial.evalRingHom σ) =
        diagScale M σ := by
    rw [diagScale_map]
    ext a b
    by_cases hab : a = b
    · subst hab
      simp
    · simp [hab]
  have hchar :
      ((diagScale (M.map Polynomial.C) Polynomial.X).charpoly).map (Polynomial.evalRingHom σ) =
        (diagScale M σ).charpoly := by
    rw [← Matrix.charpoly_map, hmap]
  have hcoeff := congrArg (fun q : ℝ[X] ↦ q.coeff i) hchar
  simpa [charpolyCoeffPoly, Polynomial.coeff_map] using hcoeff

/-- The top coefficient polynomial $p_n(\sigma)$ equals the constant polynomial `1`. -/
@[simp] theorem charpolyCoeffPoly_card (M : Matrix ι ι ℝ) :
    charpolyCoeffPoly M (Fintype.card ι) = 1 := by
  have hmon : (diagScale (M.map Polynomial.C) Polynomial.X).charpoly.Monic :=
    Matrix.charpoly_monic _
  have hdeg : (diagScale (M.map Polynomial.C) Polynomial.X).charpoly.natDegree = Fintype.card ι :=
    Matrix.charpoly_natDegree_eq_dim _
  rw [charpolyCoeffPoly, ← hdeg, Polynomial.coeff_natDegree]
  exact hmon.leadingCoeff

/-- Coefficient polynomials $p_i(\sigma)$ vanish identically for $i > \mathrm{card}\,\iota$. -/
theorem charpolyCoeffPoly_eq_zero_of_gt (M : Matrix ι ι ℝ) {i : ℕ} (hi : Fintype.card ι < i) :
    charpolyCoeffPoly M i = 0 := by
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  rw [Matrix.charpoly_natDegree_eq_dim]
  exact hi

/-- Evaluation of the constant-term polynomial $p_0(\sigma)$ equals
`(-1) ^ Fintype.card ι * (diagScale M σ).det`. -/
theorem eval_charpolyCoeffPoly_zero (M : Matrix ι ι ℝ) (σ : ℝ) :
    (charpolyCoeffPoly M 0).eval σ = (-1 : ℝ) ^ Fintype.card ι * (diagScale M σ).det := by
  rw [eval_charpolyCoeffPoly, Matrix.det_eq_sign_charpoly_coeff]
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Evaluation of the degree-$(n-1)$ coefficient polynomial $p_{n-1}(\sigma)$ equals
`-(σ * M.trace)` when `Nonempty ι`. -/
theorem eval_charpolyCoeffPoly_pred [Nonempty ι] (M : Matrix ι ι ℝ) (σ : ℝ) :
    (charpolyCoeffPoly M (Fintype.card ι - 1)).eval σ = -(σ * M.trace) := by
  rw [eval_charpolyCoeffPoly]
  have htr := Matrix.trace_eq_neg_charpoly_coeff (diagScale M σ)
  have htr_scale : (diagScale M σ).trace = σ * M.trace := by
    simp only [Matrix.trace, Matrix.diag_apply, diagScale_apply_self, Finset.mul_sum]
  linarith

/-- For `Nonempty ι`, `0` is always a root of $p_{n-1}(\sigma)$. -/
theorem charpolyCoeffPoly_pred_isRoot_zero [Nonempty ι] (M : Matrix ι ι ℝ) :
    (charpolyCoeffPoly M (Fintype.card ι - 1)).IsRoot 0 := by
  rw [Polynomial.IsRoot.def, eval_charpolyCoeffPoly_pred]
  ring

end CoeffPoly

/-! ### 4. Real Root Set $\Omega$ and Inverse-Diagonal Scaling $\bar{M}_0$ -/

section RootsAndInvScale

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The set $\Omega \subseteq \mathbb{R}$ of all real roots of the coefficient polynomials
$p_0, \dots, p_{n-1}$ of $M_\sigma$. -/
noncomputable def coeffRealRootSet (M : Matrix ι ι ℝ) : Set ℝ :=
  ⋃ i ∈ Finset.range (Fintype.card ι), {r : ℝ | (charpolyCoeffPoly M i).IsRoot r}

/-- Membership characterization for `coeffRealRootSet`. -/
@[simp, grind =] theorem mem_coeffRealRootSet_iff (M : Matrix ι ι ℝ) (r : ℝ) :
    r ∈ coeffRealRootSet M ↔
      ∃ i < Fintype.card ι, (charpolyCoeffPoly M i).IsRoot r := by
  simp [coeffRealRootSet]

/-- Finite `Finset ℝ` collecting all real roots of the nonzero coefficient polynomials
$p_0, \dots, p_{n-1}$ of $M_\sigma$. -/
noncomputable def coeffRealRoots (M : Matrix ι ι ℝ) : Finset ℝ :=
  Finset.biUnion (Finset.range (Fintype.card ι)) fun i ↦ (charpolyCoeffPoly M i).roots.toFinset

/-- When all coefficient polynomials $p_i$ ($i < \mathrm{card}\,\iota$) are nonzero,
`coeffRealRoots M` agrees elementwise with `coeffRealRootSet M`. -/
theorem mem_coeffRealRoots_iff {M : Matrix ι ι ℝ}
    (hne : ∀ i < Fintype.card ι, charpolyCoeffPoly M i ≠ 0) (r : ℝ) :
    r ∈ coeffRealRoots M ↔ ∃ i < Fintype.card ι, (charpolyCoeffPoly M i).IsRoot r := by
  simp only [coeffRealRoots, Finset.mem_biUnion, Finset.mem_range, Multiset.mem_toFinset]
  constructor
  · rintro ⟨i, hi, hr⟩
    exact ⟨i, hi, (Polynomial.mem_roots (hne i hi)).mp hr⟩
  · rintro ⟨i, hi, hr⟩
    exact ⟨i, hi, (Polynomial.mem_roots (hne i hi)).mpr hr⟩

/-- The scaled matrix $\bar{M}_0 = -D^{-1} M + I$ obtained from the diagonal $D$ of $M$. -/
noncomputable def diagInvScale {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  -Matrix.diagonal (fun i ↦ (M i i)⁻¹) * M + 1

/-- Definitional unfolding of `diagInvScale`. -/
theorem diagInvScale_def {κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℝ) :
    diagInvScale M = -Matrix.diagonal (fun i ↦ (M i i)⁻¹) * M + 1 := rfl

@[simp] theorem diagInvScale_apply_self {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ ℝ) {i : κ} (hi : M i i ≠ 0) :
    diagInvScale M i i = 0 := by
  simp [diagInvScale, Matrix.diagonal_mul, inv_mul_cancel₀ hi]

@[simp] theorem diagInvScale_apply_of_ne {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ ℝ) {i j : κ} (hij : i ≠ j) :
    diagInvScale M i j = -(M i i)⁻¹ * M i j := by
  simp [diagInvScale, Matrix.diagonal_mul, hij]

end RootsAndInvScale

/-! ### 5. Concrete Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

/-- Coupled symmetric $2 \times 2$ matrix `[[-1, 2], [2, -1]]`, which is $\sigma$-stable with
threshold $\sigma_0 = 2$ and real leading eigenvalue $0$ at $\sigma_0 = 2$. -/
def coupledTwoByTwoWitness : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(-1 : ℝ), 2], ![2, -1]]

/-- Explicit characteristic polynomial of `diagScale coupledTwoByTwoWitness σ`. -/
theorem charpoly_diagScale_coupledTwoByTwoWitness (σ : ℝ) :
    (diagScale coupledTwoByTwoWitness σ).charpoly =
      Polynomial.X ^ 2 + Polynomial.C (2 * σ) * Polynomial.X + Polynomial.C (σ ^ 2 - 4) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
    diagScale_apply_self, diagScale_apply_of_ne _ _ (by decide : (0 : Fin 2) ≠ 1),
    diagScale_apply_of_ne _ _ (by decide : (1 : Fin 2) ≠ 0)]
  have h00 : coupledTwoByTwoWitness 0 0 = -1 := by simp [coupledTwoByTwoWitness]
  have h11 : coupledTwoByTwoWitness 1 1 = -1 := by simp [coupledTwoByTwoWitness]
  have h01 : coupledTwoByTwoWitness 0 1 = 2 := by simp [coupledTwoByTwoWitness]
  have h10 : coupledTwoByTwoWitness 1 0 = 2 := by simp [coupledTwoByTwoWitness]
  rw [h00, h11, h01, h10]
  simp only [map_neg, map_one, map_mul, map_sub, map_pow, Polynomial.C_ofNat]
  ring

/-- `coupledTwoByTwoWitness` is $\sigma$-stable (`IsSigmaStable coupledTwoByTwoWitness`) with
stability threshold $\sigma_0 = 2 > 0$. -/
theorem isSigmaStable_coupledTwoByTwoWitness : IsSigmaStable coupledTwoByTwoWitness := by
  refine ⟨2, by norm_num, ?_, ?_⟩
  · have hchar : (diagScale coupledTwoByTwoWitness 2).charpoly =
        Polynomial.X ^ 2 + Polynomial.C 4 * Polynomial.X := by
      rw [charpoly_diagScale_coupledTwoByTwoWitness]
      norm_num
    rw [Matrix.spectralAbscissa_real_eq_sSup_charpoly, hchar]
    have hset : {z : ℂ | Polynomial.aeval z
        (Polynomial.X ^ 2 + Polynomial.C (4 : ℝ) * Polynomial.X) = 0} =
        {(-4 : ℂ), (0 : ℂ)} := by
      ext z
      simp only [Set.mem_ofPred_eq, map_add, map_pow, map_mul, Polynomial.aeval_X,
        Polynomial.aeval_C, Complex.coe_algebraMap, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hz
        have hfac : z * (z + 4) = 0 := by
          push_cast at hz
          linear_combination hz
        rcases mul_eq_zero.mp hfac with rfl | h4
        · exact Or.inr rfl
        · exact Or.inl (by linear_combination h4)
      · rintro (rfl | rfl) <;> push_cast <;> norm_num
    rw [hset, Set.image_pair]
    simp only [Complex.zero_re, Complex.neg_re, Complex.re_ofNat]
    rw [csSup_pair (-4 : ℝ) (0 : ℝ)]
    norm_num
  · intro σ hσ
    have hdom : ∀ i : Fin 2,
        diagScale coupledTwoByTwoWitness σ i i +
          (diagScale coupledTwoByTwoWitness σ).offDiagRowSum i < 0 := by
      intro i
      rw [Matrix.offDiagRowSum_def, Finset.sum_erase_eq_sub (Finset.mem_univ i), Fin.sum_univ_two]
      fin_cases i
      · simp [coupledTwoByTwoWitness]
        linarith
      · simp [coupledTwoByTwoWitness]
        linarith
    exact Matrix.isHurwitzStable_of_diag_add_offDiagRowSum_neg hdom

/-- $3 \times 3$ companion matrix `[[0, 1, 0], [0, 0, 1], [-1, -2, -1]]`, which is
$\sigma$-stable with threshold $\sigma_0 = 1/2$ and purely imaginary nonzero leading eigenvalues
$\pm i \sqrt{2}$ at $\sigma_0 = 1/2$. -/
def oscillatoryThreeByThreeWitness : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![(0 : ℝ), 1, 0], ![0, 0, 1], ![-1, -2, -1]]

/-- Definitional unfolding of `oscillatoryThreeByThreeWitness`. -/
theorem oscillatoryThreeByThreeWitness_def :
    oscillatoryThreeByThreeWitness =
      Matrix.of ![![(0 : ℝ), 1, 0], ![0, 0, 1], ![-1, -2, -1]] := rfl

/-- Explicit characteristic polynomial of `diagScale oscillatoryThreeByThreeWitness σ`. -/
theorem charpoly_diagScale_oscillatoryThreeByThreeWitness (σ : ℝ) :
    (diagScale oscillatoryThreeByThreeWitness σ).charpoly =
      Polynomial.X ^ 3 + Polynomial.C σ * Polynomial.X ^ 2 +
        Polynomial.C 2 * Polynomial.X + Polynomial.C 1 := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [oscillatoryThreeByThreeWitness]
  ring

/-- `oscillatoryThreeByThreeWitness` is $\sigma$-stable with threshold $\sigma_0 = 1/2 > 0$. -/
theorem isSigmaStable_oscillatoryThreeByThreeWitness :
    IsSigmaStable oscillatoryThreeByThreeWitness := by
  refine ⟨1 / 2, by norm_num, ?_, ?_⟩
  · have hchar : (diagScale oscillatoryThreeByThreeWitness (1 / 2)).charpoly =
        Polynomial.X ^ 3 + Polynomial.C (1 / 2) * Polynomial.X ^ 2 +
          Polynomial.C 2 * Polynomial.X + Polynomial.C 1 :=
      charpoly_diagScale_oscillatoryThreeByThreeWitness (1 / 2)
    rw [Matrix.spectralAbscissa_real_eq_sSup_charpoly, hchar]
    have hset :
        {z : ℂ | Polynomial.aeval z
          (Polynomial.X ^ 3 + Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2 +
            Polynomial.C 2 * Polynomial.X + Polynomial.C 1) = 0} =
          {(-1 / 2 : ℂ), Complex.I * Real.sqrt 2, -Complex.I * Real.sqrt 2} := by
      ext z
      simp only [Set.mem_ofPred_eq, map_add, map_pow, map_mul, map_one, Polynomial.aeval_X,
        Polynomial.aeval_C, Complex.coe_algebraMap, Set.mem_insert_iff, Set.mem_singleton_iff]
      have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
        exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      constructor
      · intro hz
        have hfac : (z + 1 / 2) * (z - Complex.I * Real.sqrt 2) *
            (z + Complex.I * Real.sqrt 2) = 0 := by
          calc (z + 1 / 2) * (z - Complex.I * Real.sqrt 2) * (z + Complex.I * Real.sqrt 2)
              = z ^ 3 + 1 / 2 * z ^ 2 - Complex.I ^ 2 * ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 * z -
                  1 / 2 * Complex.I ^ 2 * ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 := by ring
            _ = z ^ 3 + (1 / 2 : ℂ) * z ^ 2 + 2 * z + 1 := by
              rw [Complex.I_sq, hsq]
              ring
            _ = 0 := by push_cast at hz; exact hz
        rcases mul_eq_zero.mp hfac with h12 | h3
        · rcases mul_eq_zero.mp h12 with h1 | h2
          · exact Or.inl (by linear_combination h1)
          · exact Or.inr (Or.inl (by linear_combination h2))
        · exact Or.inr (Or.inr (by linear_combination h3))
      · rintro (rfl | rfl | rfl)
        · push_cast; norm_num
        · push_cast
          calc (Complex.I * (Real.sqrt 2 : ℂ)) ^ 3 +
                (1 / 2 : ℂ) * (Complex.I * (Real.sqrt 2 : ℂ)) ^ 2 +
                2 * (Complex.I * (Real.sqrt 2 : ℂ)) + 1
              = Complex.I * (Real.sqrt 2 : ℂ) * (Complex.I ^ 2 * ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 + 2) +
                  ((1 / 2 : ℂ) * Complex.I ^ 2 * ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 + 1) := by ring
            _ = 0 := by rw [Complex.I_sq, hsq]; ring
        · push_cast
          calc (-Complex.I * (Real.sqrt 2 : ℂ)) ^ 3 +
                (1 / 2 : ℂ) * (-Complex.I * (Real.sqrt 2 : ℂ)) ^ 2 +
                2 * (-Complex.I * (Real.sqrt 2 : ℂ)) + 1
              = -Complex.I * (Real.sqrt 2 : ℂ) * (Complex.I ^ 2 * ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 + 2) +
                  ((1 / 2 : ℂ) * Complex.I ^ 2 * ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 + 1) := by ring
            _ = 0 := by rw [Complex.I_sq, hsq]; ring
    rw [hset]
    have himg : Complex.re '' {(-1 / 2 : ℂ), Complex.I * Real.sqrt 2, -Complex.I * Real.sqrt 2} =
        {-1 / 2, 0} := by
      ext x
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
        exists_eq_left]
      simp [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      tauto
    rw [himg]
    rw [csSup_pair (-1 / 2 : ℝ) (0 : ℝ)]
    norm_num
  · intro σ hσ
    rw [← Matrix.isComplexHurwitzStable_map_real_iff]
    have hmap : (diagScale oscillatoryThreeByThreeWitness σ).map (algebraMap ℝ ℂ) =
        (diagScale oscillatoryThreeByThreeWitness σ).toComplex := by
      rw [Matrix.toComplex_real]
      rfl
    rw [hmap, diagScale_toComplex]
    have hchar : (diagScale oscillatoryThreeByThreeWitness.toComplex (σ : ℂ)).charpoly =
        Polynomial.X ^ 3 + Polynomial.C ((σ : ℂ) + Complex.I * (0 : ℂ)) * Polynomial.X ^ 2 +
          Polynomial.C ((2 : ℂ) + Complex.I * (0 : ℂ)) * Polynomial.X +
          Polynomial.C ((1 : ℂ) + Complex.I * (0 : ℂ)) := by
      rw [Matrix.charpoly, Matrix.det_fin_three]
      simp [oscillatoryThreeByThreeWitness, Matrix.toComplex_real]
      ring
    rw [Matrix.isComplexHurwitzStable_fin_three_iff_of_charpoly hchar]
    refine ⟨by linarith, ?_, ?_⟩
    · push_cast
      nlinarith
    · push_cast
      have h2 : 0 < σ ^ 2 * 2 - σ * 1 := by nlinarith
      nlinarith [sq_pos_of_pos h2]

end Witnesses

end Papers.arxiv_2012_04601
