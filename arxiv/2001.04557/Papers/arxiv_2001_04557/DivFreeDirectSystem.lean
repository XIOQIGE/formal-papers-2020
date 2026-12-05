module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathryn P. Drake, Grady B. Wright, "A
   stable algorithm for divergence-free radial basis functions in the flat limit",
   arXiv:2001.04557 (v2), https://arxiv.org/abs/2001.04557, DOI:
   https://doi.org/10.1016/j.jcp.2020.109595. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2001_04557.DivFreeKernel

/-!
# Surface Divergence-Free RBF Interpolant, Direct System, and Stream Function

Formalizes Section 2.2 (Eqs. (3)–(7), lines 221–257) of Kathryn P. Drake and Grady B. Wright,
*A stable algorithm for divergence-free radial basis functions in the flat limit*
(`arXiv:2001.04557v2`).

## Main declarations

* `RadialBasis.divFreeRbfInterpolant`, `RadialBasis.dotProduct_self_divFreeRbfInterpolant`,
  `RadialBasis.vecSurfaceDiv_divFreeRbfInterpolant_sphere`: surface divergence-free RBF interpolant
  and exact surface divergence-freeness.
* `RadialBasis.frameBasisVec`, `RadialBasis.rbfDirectMatrix`,
  `RadialBasis.rbfDirectMatrix_block_eq`, `RadialBasis.transpose_rbfDirectMatrix`,
  `RadialBasis.divFreeRbfInterpolant_eq_on_nodes_iff`: RBF-Direct matrix $A$ and nodal equivalence.
* `RadialBasis.rbfStreamFunction`, `RadialBasis.surfaceCurl_rbfStreamFunction`: global scalar
  stream function $\psi(\mathbf{x})$ recovering $\mathbf{s} = \mathbf{L}\psi$.

## Source correspondence

* `vector_rbf_qr_short_arxiv.tex` (`arXiv:2001.04557v2`),
  Section 2.2 (Eqs. (3)–(7)).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2001_04557
open Papers.arxiv_2001_04557

noncomputable section

open Matrix Metric Set
open scoped ContDiff Matrix Real

namespace RadialBasis

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ## Surface Div-Free RBF Interpolant, Direct System & Stream Function -/

/-- Surface divergence-free radial basis function interpolant
$\mathbf{s}(\mathbf{x}) = \sum_{j=1}^n \Phi_{\mathrm{div}}(\mathbf{x}, \mathbf{y}_j)
(\alpha_j \mathbf{a}_j + \beta_j \mathbf{b}_j)$. -/
def divFreeRbfInterpolant (ψ : ℝ → ℝ) {n : ℕ} (y : Fin n → S2)
    (a b : Fin n → Fin 3 → ℝ) (α β : Fin n → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ∑ j : Fin n, divFreeRbfKernel ψ x (y j).1.ofLp *ᵥ (α j • a j + β j • b j)

theorem divFreeRbfInterpolant_def (ψ : ℝ → ℝ) {n : ℕ} (y : Fin n → S2) (a b : Fin n → Fin 3 → ℝ)
    (α β : Fin n → ℝ) (x : Fin 3 → ℝ) :
    divFreeRbfInterpolant ψ y a b α β x =
      ∑ j : Fin n, divFreeRbfKernel ψ x (y j).1.ofLp *ᵥ (α j • a j + β j • b j) :=
  by rfl

/-- Tangency of the surface divergence-free RBF interpolant everywhere in $\mathbb{R}^3$. -/
@[simp, grind =]
theorem dotProduct_self_divFreeRbfInterpolant (ψ : ℝ → ℝ) {n : ℕ} (y : Fin n → S2)
    (a b : Fin n → Fin 3 → ℝ) (α β : Fin n → ℝ) (x : Fin 3 → ℝ) :
    dotProduct x (divFreeRbfInterpolant ψ y a b α β x) = 0 := by
  simp [divFreeRbfInterpolant_def, dotProduct_sum]

/-- Exact surface divergence-freeness of `divFreeRbfInterpolant` on $\mathbb{S}^2$. -/
theorem vecSurfaceDiv_divFreeRbfInterpolant_sphere (ψ : ℝ → ℝ) {n : ℕ} (y : Fin n → S2)
    (a b : Fin n → Fin 3 → ℝ) (α β : Fin n → ℝ) (x : S2)
    (hψ : ∀ j : Fin n, ContDiffAt ℝ 3 ψ (dotProduct (x.1.ofLp - (y j).1.ofLp)
      (x.1.ofLp - (y j).1.ofLp))) :
    TangentialCalculus.vecSurfaceDiv x.1.ofLp (divFreeRbfInterpolant ψ y a b α β) x.1.ofLp = 0 := by
  have heq : divFreeRbfInterpolant ψ y a b α β =
      fun z ↦ ∑ j : Fin n, divFreeRbfKernel ψ z (y j).1.ofLp *ᵥ (α j • a j + β j • b j) := rfl
  rw [heq, TangentialCalculus.vecSurfaceDiv_sum x.1.ofLp Finset.univ
    fun j _ ↦ differentiableAt_divFreeRbfKernel_mulVec (hψ j) _]
  exact Finset.sum_eq_zero fun j _ ↦ vecSurfaceDiv_divFreeRbfKernel_mulVec_sphere (hψ j) _

/-- Interleaved nodal frame vector selecting `a i` at `2 * i` and `b i` at `2 * i + 1`. -/
def frameBasisVec {n : ℕ} (a b : Fin n → Fin 3 → ℝ) (r : Fin (2 * n)) : Fin 3 → ℝ :=
  let i : Fin n := ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩
  if r.1 % 2 = 0 then a i else b i

theorem frameBasisVec_def {n : ℕ} (a b : Fin n → Fin 3 → ℝ) (r : Fin (2 * n)) :
    frameBasisVec a b r =
      let i : Fin n := ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩
      if r.1 % 2 = 0 then a i else b i :=
  by rfl

private lemma fin_half_two_mul_zero {n : ℕ} (i : Fin n) :
    (⟨(2 * i.1) / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin n) = i := by
  ext; change (2 * i.1) / 2 = i.1; omega

private lemma fin_half_two_mul_one {n : ℕ} (i : Fin n) :
    (⟨(2 * i.1 + 1) / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin n) = i := by
  ext; change (2 * i.1 + 1) / 2 = i.1; omega

@[simp, grind =]
theorem frameBasisVec_even {n : ℕ} (a b : Fin n → Fin 3 → ℝ) (i : Fin n) :
    frameBasisVec a b ⟨2 * i.1, by omega⟩ = a i := by
  rw [frameBasisVec_def]; dsimp only
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : (2 * i.1) % 2 = 0) h),
    fin_half_two_mul_zero]

@[simp, grind =]
theorem frameBasisVec_odd {n : ℕ} (a b : Fin n → Fin 3 → ℝ) (i : Fin n) :
    frameBasisVec a b ⟨2 * i.1 + 1, by omega⟩ = b i := by
  rw [frameBasisVec_def]; dsimp only
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : (2 * i.1 + 1) % 2 ≠ 0)),
    fin_half_two_mul_one]

/-- The `2n × 2n` RBF-Direct interpolation matrix $A$ in orthonormal tangent frames
$(\mathbf{a}_i, \mathbf{b}_i)$. -/
def rbfDirectMatrix (ψ : ℝ → ℝ) {n : ℕ} (y : Fin n → S2) (a b : Fin n → Fin 3 → ℝ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.of fun r s ↦
    let i : Fin n := ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩
    let j : Fin n := ⟨s.1 / 2, Nat.div_lt_of_lt_mul s.2⟩
    dotProduct (frameBasisVec a b r)
      (divFreeRbfKernel ψ (y i).1.ofLp (y j).1.ofLp *ᵥ frameBasisVec a b s)

theorem rbfDirectMatrix_def (ψ : ℝ → ℝ) {n : ℕ} (y : Fin n → S2) (a b : Fin n → Fin 3 → ℝ) :
    rbfDirectMatrix ψ y a b = Matrix.of fun r s ↦
      let i : Fin n := ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩
      let j : Fin n := ⟨s.1 / 2, Nat.div_lt_of_lt_mul s.2⟩
      dotProduct (frameBasisVec a b r)
        (divFreeRbfKernel ψ (y i).1.ofLp (y j).1.ofLp *ᵥ frameBasisVec a b s) :=
  by rfl

private lemma frameBasisVec_add_fin2 {n : ℕ} (a b : Fin n → Fin 3 → ℝ) (i : Fin n) (p : Fin 2)
    (h : 2 * i.1 + p.1 < 2 * n) (c : Fin 3) :
    frameBasisVec a b ⟨2 * i.1 + p.1, h⟩ c =
      TangentialCalculus.tangentBasisMatrix (a i) (b i) c p := by
  fin_cases p
  · change frameBasisVec a b ⟨2 * i.1, by omega⟩ c =
      TangentialCalculus.tangentBasisMatrix (a i) (b i) c 0
    rw [frameBasisVec_even, TangentialCalculus.tangentBasisMatrix_apply_zero]
  · change frameBasisVec a b ⟨2 * i.1 + 1, by omega⟩ c =
      TangentialCalculus.tangentBasisMatrix (a i) (b i) c 1
    rw [frameBasisVec_odd, TangentialCalculus.tangentBasisMatrix_apply_one]

/-- Explicit $2 \times 2$ nodal block entry formula for `rbfDirectMatrix`. -/
theorem rbfDirectMatrix_block_eq (ψ : ℝ → ℝ) {n : ℕ} (y : Fin n → S2) (a b : Fin n → Fin 3 → ℝ)
    (i j : Fin n) (p q : Fin 2) :
    rbfDirectMatrix ψ y a b ⟨2 * i.1 + p.1, by omega⟩ ⟨2 * j.1 + q.1, by omega⟩ =
      ((TangentialCalculus.tangentBasisMatrix (a i) (b i))ᵀ *
        divFreeRbfKernel ψ (y i).1.ofLp (y j).1.ofLp *
        TangentialCalculus.tangentBasisMatrix (a j) (b j)) p q := by
  rw [rbfDirectMatrix_def, Matrix.of_apply]; dsimp only
  have hi : (⟨(2 * i.1 + p.1) / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin n) = i := by
    ext; change (2 * i.1 + p.1) / 2 = i.1; omega
  have hj : (⟨(2 * j.1 + q.1) / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin n) = j := by
    ext; change (2 * j.1 + q.1) / 2 = j.1; omega
  rw [hi, hj]
  simp only [dotProduct, mulVec, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [frameBasisVec_add_fin2 a b i p _ s, frameBasisVec_add_fin2 a b j q _ r]
  ring

/-- Symmetry of the `2n × 2n` RBF-Direct matrix when $\psi$ is $C^2$ at all pairwise node
distances. -/
theorem transpose_rbfDirectMatrix (ψ : ℝ → ℝ) {n : ℕ} (y : Fin n → S2) (a b : Fin n → Fin 3 → ℝ)
    (hψ : ∀ i j : Fin n, ContDiffAt ℝ 2 ψ (dotProduct ((y i).1.ofLp - (y j).1.ofLp)
      ((y i).1.ofLp - (y j).1.ofLp))) :
    (rbfDirectMatrix ψ y a b)ᵀ = rbfDirectMatrix ψ y a b := by
  ext r s
  simp only [Matrix.transpose_apply, rbfDirectMatrix_def, Matrix.of_apply]
  set i : Fin n := ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩
  set j : Fin n := ⟨s.1 / 2, Nat.div_lt_of_lt_mul s.2⟩
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose_divFreeRbfKernel (hψ j i), dotProduct_comm]

/-- Interleaved `2n`-vector $[\alpha_0, \beta_0, \dots, \alpha_{n-1}, \beta_{n-1}]^\mathrm{T}$. -/
def interleaveFrameCoords {n : ℕ} (α β : Fin n → ℝ) : Fin (2 * n) → ℝ :=
  fun r ↦ let i : Fin n := ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩
    if r.1 % 2 = 0 then α i else β i

theorem interleaveFrameCoords_def {n : ℕ} (α β : Fin n → ℝ) :
    interleaveFrameCoords α β = fun r ↦
      let i : Fin n := ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩
      if r.1 % 2 = 0 then α i else β i :=
  by rfl

@[simp, grind =]
theorem interleaveFrameCoords_even {n : ℕ} (α β : Fin n → ℝ) (i : Fin n) :
    interleaveFrameCoords α β ⟨2 * i.1, by omega⟩ = α i := by
  rw [interleaveFrameCoords_def]; dsimp only
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : (2 * i.1) % 2 = 0) h),
    fin_half_two_mul_zero]

@[simp, grind =]
theorem interleaveFrameCoords_odd {n : ℕ} (α β : Fin n → ℝ) (i : Fin n) :
    interleaveFrameCoords α β ⟨2 * i.1 + 1, by omega⟩ = β i := by
  rw [interleaveFrameCoords_def]; dsimp only
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : (2 * i.1 + 1) % 2 ≠ 0)),
    fin_half_two_mul_one]

/-- Interleaved `2n`-vector $[\mathbf{a}_0 \cdot \mathbf{u}_0, \mathbf{b}_0 \cdot \mathbf{u}_0,
\dots]^\mathrm{T}$ of nodal frame projections. -/
def interleaveFrameDots {n : ℕ} (a b u : Fin n → Fin 3 → ℝ) : Fin (2 * n) → ℝ :=
  fun r ↦ let i : Fin n := ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩
    dotProduct (frameBasisVec a b r) (u i)

theorem interleaveFrameDots_def {n : ℕ} (a b u : Fin n → Fin 3 → ℝ) :
    interleaveFrameDots a b u = fun r ↦
      let i : Fin n := ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩
      dotProduct (frameBasisVec a b r) (u i) :=
  by rfl

@[simp, grind =]
theorem interleaveFrameDots_even {n : ℕ} (a b u : Fin n → Fin 3 → ℝ) (i : Fin n) :
    interleaveFrameDots a b u ⟨2 * i.1, by omega⟩ = dotProduct (a i) (u i) := by
  rw [interleaveFrameDots_def]; dsimp only; rw [fin_half_two_mul_zero, frameBasisVec_even]

@[simp, grind =]
theorem interleaveFrameDots_odd {n : ℕ} (a b u : Fin n → Fin 3 → ℝ) (i : Fin n) :
    interleaveFrameDots a b u ⟨2 * i.1 + 1, by omega⟩ = dotProduct (b i) (u i) := by
  rw [interleaveFrameDots_def]; dsimp only; rw [fin_half_two_mul_one, frameBasisVec_odd]

private lemma sum_fin_two_mul_eq {n : ℕ} (f : Fin (2 * n) → ℝ) :
    ∑ t : Fin (2 * n), f t = ∑ i : Fin n, (f ⟨2 * i.1, by omega⟩ + f ⟨2 * i.1 + 1, by omega⟩) := by
  let e : Fin n × Fin 2 ≃ Fin (2 * n) :=
    { toFun := fun ⟨i, p⟩ ↦ ⟨2 * i.1 + p.1, by omega⟩
      invFun := fun t ↦ (⟨t.1 / 2, Nat.div_lt_of_lt_mul t.2⟩, ⟨t.1 % 2, Nat.mod_lt t.1 two_pos⟩)
      left_inv := fun ⟨i, p⟩ ↦ by ext <;> simp <;> omega
      right_inv := fun t ↦ by ext; simp; omega }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Fin.sum_univ_two]; rfl

/-- Entrywise action of the `2n × 2n` RBF-Direct matrix on interleaved coordinate vectors. -/
theorem rbfDirectMatrix_mulVec_apply (ψ : ℝ → ℝ) {n : ℕ} (y : Fin n → S2)
    (a b : Fin n → Fin 3 → ℝ) (α β : Fin n → ℝ) (r : Fin (2 * n)) :
    (rbfDirectMatrix ψ y a b *ᵥ interleaveFrameCoords α β) r =
      dotProduct (frameBasisVec a b r)
        (divFreeRbfInterpolant ψ y a b α β (y ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩).1.ofLp) := by
  rw [mulVec, dotProduct, sum_fin_two_mul_eq, divFreeRbfInterpolant_def, dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [interleaveFrameCoords_even, interleaveFrameCoords_odd, rbfDirectMatrix_def,
    Matrix.of_apply, Matrix.of_apply]
  dsimp only
  rw [fin_half_two_mul_zero, fin_half_two_mul_one, frameBasisVec_even, frameBasisVec_odd]
  simp only [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring

/-- Equivalence of the vector nodal interpolation conditions
$\mathbf{s}(\mathbf{y}_i) = \mathbf{u}_i$ (for tangent vectors $\mathbf{u}_i$) with the
$2n \times 2n$ linear system $A\mathbf{w} = \mathbf{f}$. -/
theorem divFreeRbfInterpolant_eq_on_nodes_iff (ψ : ℝ → ℝ) {n : ℕ} {y : Fin n → S2}
    {a b u : Fin n → Fin 3 → ℝ}
    (hf : ∀ i : Fin n, TangentialCalculus.IsSphereTangentFrame (y i).1.ofLp (a i) (b i))
    (hu : ∀ i : Fin n, dotProduct (y i).1.ofLp (u i) = 0) (α β : Fin n → ℝ) :
    (∀ i : Fin n, divFreeRbfInterpolant ψ y a b α β (y i).1.ofLp = u i) ↔
      rbfDirectMatrix ψ y a b *ᵥ interleaveFrameCoords α β = interleaveFrameDots a b u := by
  constructor
  · intro hinterp; ext r; rw [rbfDirectMatrix_mulVec_apply, hinterp, interleaveFrameDots_def]
  · intro hsys i
    have he := congrFun hsys ⟨2 * i.1, by omega⟩
    have ho := congrFun hsys ⟨2 * i.1 + 1, by omega⟩
    rw [rbfDirectMatrix_mulVec_apply, fin_half_two_mul_zero, frameBasisVec_even,
      interleaveFrameDots_even] at he
    rw [rbfDirectMatrix_mulVec_apply, fin_half_two_mul_one, frameBasisVec_odd,
      interleaveFrameDots_odd] at ho
    have hs_exp := ((hf i).dotProduct_eq_zero_iff_expansion
      (divFreeRbfInterpolant ψ y a b α β (y i).1.ofLp)).mp
      (dotProduct_self_divFreeRbfInterpolant ψ y a b α β (y i).1.ofLp)
    have hu_exp := ((hf i).dotProduct_eq_zero_iff_expansion (u i)).mp (hu i)
    rw [← hs_exp, ← hu_exp, he, ho]

/-- Global scalar stream function $\Psi(\mathbf{x}) = \sum_{j=1}^n \nabla_{\mathbf{x}}^\mathrm{T}
\psi(\|\mathbf{x} - \mathbf{y}_j\|^2) Q(\mathbf{y}_j)\mathbf{c}_j$ associated with a surface
divergence-free RBF interpolant. -/
def rbfStreamFunction (ψ : ℝ → ℝ) {n : ℕ} (y : Fin n → S2)
    (a b : Fin n → Fin 3 → ℝ) (α β : Fin n → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ j : Fin n, kernelColumnStreamFunction ψ (y j).1.ofLp (α j • a j + β j • b j) x

theorem rbfStreamFunction_def (ψ : ℝ → ℝ) {n : ℕ} (y : Fin n → S2) (a b : Fin n → Fin 3 → ℝ)
    (α β : Fin n → ℝ) (x : Fin 3 → ℝ) :
    rbfStreamFunction ψ y a b α β x =
      ∑ j : Fin n, kernelColumnStreamFunction ψ (y j).1.ofLp (α j • a j + β j • b j) x :=
  by rfl

private lemma surfaceCurl_finset_sum {ι : Type*} (s : Finset ι)
    {g : ι → (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (hg : ∀ a ∈ s, DifferentiableAt ℝ (g a) x) :
    TangentialCalculus.surfaceCurl (fun z ↦ ∑ a ∈ s, g a z) x =
      ∑ a ∈ s, TangentialCalculus.surfaceCurl (g a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [TangentialCalculus.surfaceCurl_add (hg a (Finset.mem_insert_self a s))
      (DifferentiableAt.fun_sum fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)]

/-- Pointwise differentiability of each summand of `rbfStreamFunction` when `ψ` is $C^2$. -/
theorem differentiableAt_rbfStreamFunction (ψ : ℝ → ℝ) {n : ℕ} (y : Fin n → S2)
    (a b : Fin n → Fin 3 → ℝ) (α β : Fin n → ℝ) (x : Fin 3 → ℝ)
    (hψ : ∀ j : Fin n, ContDiffAt ℝ 2 ψ (dotProduct (x - (y j).1.ofLp) (x - (y j).1.ofLp))) :
    DifferentiableAt ℝ (rbfStreamFunction ψ y a b α β) x := by
  have hdiff (j : Fin n) : DifferentiableAt ℝ
      (kernelColumnStreamFunction ψ (y j).1.ofLp (α j • a j + β j • b j)) x := by
    let s : (Fin 3 → ℝ) → ℝ := fun z ↦ dotProduct (z - (y j).1.ofLp) (z - (y j).1.ofLp)
    have hs_diff : ∀ z, DifferentiableAt ℝ s z := differentiableAt_dotProduct_sub_self _
    have hs_cont : Continuous s := continuous_iff_continuousAt.mpr fun z ↦ (hs_diff z).continuousAt
    have hev : kernelColumnStreamFunction ψ (y j).1.ofLp (α j • a j + β j • b j) =ᶠ[nhds x]
        fun z ↦ ∑ i : Fin 3, (2 * deriv ψ (s z) * (z i - (y j).1.ofLp i)) *
          (TauCeti.crossProductMatrix ℝ (y j).1.ofLp *ᵥ (α j • a j + β j • b j)) i :=
      ((hs_cont.continuousAt).eventually ((hψ j).eventually (by norm_num))).mono fun z hz ↦ by
        rw [kernelColumnStreamFunction_def,
          ambientGrad_radial_of_differentiableAt (hz.differentiableAt (by norm_num))]
        simp [s, dotProduct, mul_assoc]
    have hd1 : DifferentiableAt ℝ (deriv ψ) (s x) :=
      (contDiffAt_deriv_of_contDiffAt_succ (n := 1) (hψ j)).differentiableAt (by norm_num)
    exact (DifferentiableAt.fun_sum fun i _ ↦ ((((hd1.comp x (hs_diff x)).const_mul 2).mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).differentiableAt.sub
        (differentiableAt_const _))).mul (differentiableAt_const _))).congr_of_eventuallyEq hev
  exact DifferentiableAt.fun_sum fun j _ ↦ hdiff j

/-- Stream function recovery on $\mathbb{R}^3$:
$\mathbf{L}_{\mathbf{x}} \Psi(\mathbf{x}) = \mathbf{s}(\mathbf{x})$. -/
theorem surfaceCurl_rbfStreamFunction (ψ : ℝ → ℝ) {n : ℕ} (y : Fin n → S2)
    (a b : Fin n → Fin 3 → ℝ) (α β : Fin n → ℝ) (x : Fin 3 → ℝ)
    (hψ : ∀ j : Fin n, ContDiffAt ℝ 2 ψ (dotProduct (x - (y j).1.ofLp) (x - (y j).1.ofLp))) :
    TangentialCalculus.surfaceCurl (rbfStreamFunction ψ y a b α β) x =
      divFreeRbfInterpolant ψ y a b α β x := by
  have hdiff (j : Fin n) : DifferentiableAt ℝ
      (kernelColumnStreamFunction ψ (y j).1.ofLp (α j • a j + β j • b j)) x := by
    let s : (Fin 3 → ℝ) → ℝ := fun z ↦ dotProduct (z - (y j).1.ofLp) (z - (y j).1.ofLp)
    have hs_diff : ∀ z, DifferentiableAt ℝ s z := differentiableAt_dotProduct_sub_self _
    have hs_cont : Continuous s := continuous_iff_continuousAt.mpr fun z ↦ (hs_diff z).continuousAt
    have hev : kernelColumnStreamFunction ψ (y j).1.ofLp (α j • a j + β j • b j) =ᶠ[nhds x]
        fun z ↦ ∑ i : Fin 3, (2 * deriv ψ (s z) * (z i - (y j).1.ofLp i)) *
          (TauCeti.crossProductMatrix ℝ (y j).1.ofLp *ᵥ (α j • a j + β j • b j)) i :=
      ((hs_cont.continuousAt).eventually ((hψ j).eventually (by norm_num))).mono fun z hz ↦ by
        rw [kernelColumnStreamFunction_def,
          ambientGrad_radial_of_differentiableAt (hz.differentiableAt (by norm_num))]
        simp [s, dotProduct, mul_assoc]
    have hd1 : DifferentiableAt ℝ (deriv ψ) (s x) :=
      (contDiffAt_deriv_of_contDiffAt_succ (n := 1) (hψ j)).differentiableAt (by norm_num)
    exact (DifferentiableAt.fun_sum fun i _ ↦ ((((hd1.comp x (hs_diff x)).const_mul 2).mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).differentiableAt.sub
        (differentiableAt_const _))).mul (differentiableAt_const _))).congr_of_eventuallyEq hev
  rw [show rbfStreamFunction ψ y a b α β =
    fun z ↦ ∑ j : Fin n, kernelColumnStreamFunction ψ (y j).1.ofLp (α j • a j + β j • b j) z
    from rfl, surfaceCurl_finset_sum Finset.univ fun j _ ↦ hdiff j, divFreeRbfInterpolant_def]
  exact Finset.sum_congr rfl fun j _ ↦ surfaceCurl_kernelColumnStreamFunction (hψ j) _

end RadialBasis

end

end Papers.arxiv_2001_04557
