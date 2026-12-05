module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huu-Quang Nguyen, Ruey-Lin Sheu, Yong Xia,
   "Solving a new type of quadratic optimization problem having a joint numerical range
   constraint", arXiv:2012.10327, https://arxiv.org/abs/2012.10327. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.JointNumericalRange.Convexity
public import PaperLib.Optimization.Conic.YakubovichSLemma

/-!
# Problem `(Po4)`, Joint Numerical Range, and the New $\mathcal{S}$-Procedure Predicates

This module formalizes the foundational definitions and basic equivalences for Problem `(Po4)`
and the new $\mathcal{S}$-procedure from Sections 1 and 2 of Huu-Quang Nguyen, Ruey-Lin Sheu, and
Yong Xia, *Solving a new type of quadratic optimization problem having a joint numerical range
constraint* (`arXiv:2012.10327`), under standard Lean axioms:

1. **Bivariate quadratic objective (`\eqref{F-function}`)**: `bivarQuad`, `bivarQuadMatrix`,
   `isSymm_bivarQuadMatrix`, `bivarQuad_eq_dotProduct_mulVec`, `bivarQuad_sub_eq_inhomogQuad`,
   and `convexOn_bivarQuad_of_posSemidef` when `bivarQuadMatrix θ₁ θ₂ θ₃` is positive semidefinite.
2. **Joint numerical range and Problem `(Po4)` (`\eqref{C-set}`, `\eqref{nls:0}`)**:
   `jointRange`, bridge `jointRange_eq_jointQuadRange` to `Matrix.jointQuadRange`, `z`-space
   feasible set `po4FeasibleSet`, `convex_po4FeasibleSet`, lifted `(x, z)` QCQP feasible set
   `po4LiftedFeasible`, real infimum `po4OptVal`, extended-real infimum `po4OptEReal`, and
   exact optimal-value equivalences `po4OptEReal_eq_lifted` and `po4OptVal_eq_lifted`.
3. **New $\mathcal{S}$-procedure predicates (Section 2, Theorem 1)**:
   `SProcedureCondG1` (`(G₁)`), `SProcedureCondG2` (`(G₂)`), unconditional sufficiency
   `sProcedureCondG1_of_G2`, and diagonal linear-independence helper `linearIndependent_diag_pair`.

## Source correspondence

- Section 1, eq. `(1)–(3)`: `bivarQuad`, `bivarQuadMatrix`, `isSymm_bivarQuadMatrix`,
  `bivarQuad_eq_dotProduct_mulVec`, `bivarQuad_sub_eq_inhomogQuad`,
  `convexOn_bivarQuad_of_posSemidef`, `jointRange`, `jointRange_eq_jointQuadRange`,
  `po4FeasibleSet`, `convex_po4FeasibleSet`, `po4LiftedFeasible`, `po4OptVal`, `po4OptEReal`,
  `po4OptEReal_eq_lifted`, `po4OptVal_eq_lifted`.
- Section 2, Theorem 1 predicates: `SProcedureCondG1`, `SProcedureCondG2`,
  `sProcedureCondG1_of_G2`.

## Formalization Notes

None in the definitions and unconditional `(G₂) → (G₁)` implication; see
`Papers/arxiv_2012_10327/SProcedure.lean` and `README.md#formalization-notes` for the
Slater constraint qualification required for the converse `(G₁) → (G₂)`.
-/

@[expose] public section

open Set Matrix
open scoped MatrixOrder

namespace Papers.arxiv_2012_10327

/-! ### Section 1: Bivariate Quadratic Objective and Problem `(Po4)` -/

section ProblemPo4

/-- The bivariate quadratic objective function
`F(z) = θ₁ z₁² + 2 θ₂ z₁ z₂ + θ₃ z₂² + η₁ z₁ + η₂ z₂` of Problem `(Po4)`. -/
def bivarQuad (θ₁ θ₂ θ₃ η₁ η₂ : ℝ) (z : ℝ × ℝ) : ℝ :=
  θ₁ * z.1 ^ 2 + 2 * θ₂ * z.1 * z.2 + θ₃ * z.2 ^ 2 + η₁ * z.1 + η₂ * z.2

/-- Definitional expansion of `bivarQuad`. -/
lemma bivarQuad_def (θ₁ θ₂ θ₃ η₁ η₂ : ℝ) : bivarQuad θ₁ θ₂ θ₃ η₁ η₂ = fun z : ℝ × ℝ ↦
    θ₁ * z.1 ^ 2 + 2 * θ₂ * z.1 * z.2 + θ₃ * z.2 ^ 2 + η₁ * z.1 + η₂ * z.2 := rfl

/-- Evaluation formula for `bivarQuad`. -/
@[simp, grind =]
lemma bivarQuad_apply (θ₁ θ₂ θ₃ η₁ η₂ : ℝ) (z : ℝ × ℝ) : bivarQuad θ₁ θ₂ θ₃ η₁ η₂ z =
    θ₁ * z.1 ^ 2 + 2 * θ₂ * z.1 * z.2 + θ₃ * z.2 ^ 2 + η₁ * z.1 + η₂ * z.2 := rfl

/-- The `2 × 2` symmetric quadratic matrix `Θ = ![![θ₁, θ₂], ![θ₂, θ₃]]` associated with
`bivarQuad`. -/
def bivarQuadMatrix (θ₁ θ₂ θ₃ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := ![![θ₁, θ₂], ![θ₂, θ₃]]

/-- Definitional expansion of `bivarQuadMatrix`. -/
lemma bivarQuadMatrix_def (θ₁ θ₂ θ₃ : ℝ) :
    bivarQuadMatrix θ₁ θ₂ θ₃ = ![![θ₁, θ₂], ![θ₂, θ₃]] := rfl

/-- `bivarQuadMatrix θ₁ θ₂ θ₃` is symmetric. -/
theorem isSymm_bivarQuadMatrix (θ₁ θ₂ θ₃ : ℝ) : (bivarQuadMatrix θ₁ θ₂ θ₃).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Matrix-vector quadratic form representation of `bivarQuad`. -/
theorem bivarQuad_eq_dotProduct_mulVec (θ₁ θ₂ θ₃ η₁ η₂ : ℝ) (z : ℝ × ℝ) :
    bivarQuad θ₁ θ₂ θ₃ η₁ η₂ z =
      ![z.1, z.2] ⬝ᵥ bivarQuadMatrix θ₁ θ₂ θ₃ *ᵥ ![z.1, z.2] + ![η₁, η₂] ⬝ᵥ ![z.1, z.2] := by
  simp only [bivarQuad_apply, bivarQuadMatrix_def, dotProduct, mulVec, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Representation of `bivarQuad θ₁ θ₂ θ₃ η₁ η₂ z - γ` as a `Matrix.inhomogQuad` on
`Fin 2 → ℝ`. -/
theorem bivarQuad_sub_eq_inhomogQuad (θ₁ θ₂ θ₃ η₁ η₂ γ : ℝ) (z : ℝ × ℝ) :
    bivarQuad θ₁ θ₂ θ₃ η₁ η₂ z - γ =
      Matrix.inhomogQuad (bivarQuadMatrix θ₁ θ₂ θ₃) ![η₁ / 2, η₂ / 2] (-γ) ![z.1, z.2] := by
  rw [bivarQuad_apply, Matrix.inhomogQuad_apply, bivarQuadMatrix_def]
  simp [dotProduct, mulVec, Fin.sum_univ_two]
  ring

/-- When `bivarQuadMatrix θ₁ θ₂ θ₃` is positive semidefinite, `bivarQuad θ₁ θ₂ θ₃ η₁ η₂` is
convex on `ℝ × ℝ`. -/
theorem convexOn_bivarQuad_of_posSemidef {θ₁ θ₂ θ₃ : ℝ}
    (hΘ : (bivarQuadMatrix θ₁ θ₂ θ₃).PosSemidef) (η₁ η₂ : ℝ) :
    ConvexOn ℝ Set.univ (bivarQuad θ₁ θ₂ θ₃ η₁ η₂) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  let w : Fin 2 → ℝ := ![u.1 - v.1, u.2 - v.2]
  have hw : 0 ≤ w ⬝ᵥ bivarQuadMatrix θ₁ θ₂ θ₃ *ᵥ w := by
    simpa using hΘ.dotProduct_mulVec_nonneg w
  have hquad :
      a * bivarQuad θ₁ θ₂ θ₃ η₁ η₂ u + b * bivarQuad θ₁ θ₂ θ₃ η₁ η₂ v -
        bivarQuad θ₁ θ₂ θ₃ η₁ η₂ (a • u + b • v) =
          a * b * (w ⬝ᵥ bivarQuadMatrix θ₁ θ₂ θ₃ *ᵥ w) := by
    have hb_eq : b = 1 - a := by linarith
    simp only [bivarQuad_apply, bivarQuadMatrix_def, w, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_add, Prod.snd_add, smul_eq_mul, dotProduct, mulVec, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hb_eq]; ring
  have hnonneg : 0 ≤ a * b * (w ⬝ᵥ bivarQuadMatrix θ₁ θ₂ θ₃ *ᵥ w) :=
    mul_nonneg (mul_nonneg ha hb) hw
  simp only [smul_eq_mul]
  linarith

/-- The joint numerical range `C = {(f(x), g(x)) | x ∈ ℝⁿ}` of two inhomogeneous quadratic
functions `f(x) = Matrix.inhomogQuad P p p₀ x` and `g(x) = Matrix.inhomogQuad Q q q₀ x`. -/
def jointRange {n : Type*} [Fintype n] (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ) : Set (ℝ × ℝ) :=
  Set.range fun x : n → ℝ ↦ (Matrix.inhomogQuad P p p₀ x, Matrix.inhomogQuad Q q q₀ x)

/-- Definitional expansion of `jointRange`. -/
lemma jointRange_def {n : Type*} [Fintype n] (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ) : jointRange P p p₀ Q q q₀ =
    Set.range fun x : n → ℝ ↦ (Matrix.inhomogQuad P p p₀ x, Matrix.inhomogQuad Q q q₀ x) := rfl

/-- Bridge identifying `jointRange` with the canonical `Matrix.jointQuadRange` carrier. -/
theorem jointRange_eq_jointQuadRange {n : Type*} [Fintype n]
    (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ) (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ) :
    jointRange P p p₀ Q q q₀ = Matrix.jointQuadRange P p p₀ Q q q₀ := rfl

/-- Membership characterization for `jointRange`. -/
@[simp, grind =]
lemma mem_jointRange_iff {n : Type*} [Fintype n] {P : Matrix n n ℝ} {p : n → ℝ} {p₀ : ℝ}
    {Q : Matrix n n ℝ} {q : n → ℝ} {q₀ : ℝ} {z : ℝ × ℝ} :
    z ∈ jointRange P p p₀ Q q q₀ ↔
      ∃ x : n → ℝ, Matrix.inhomogQuad P p p₀ x = z.1 ∧ Matrix.inhomogQuad Q q q₀ x = z.2 := by
  simp [jointRange_def, Prod.ext_iff]

/-- The `z`-space feasible set `C ∩ {z | ∀ i, z.1 * a i + z.2 * b i ≤ c i}` of Problem `(Po4)`. -/
def po4FeasibleSet {n : Type*} [Fintype n] {m : ℕ}
    (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ) (a b c : Fin m → ℝ) : Set (ℝ × ℝ) :=
  jointRange P p p₀ Q q q₀ ∩ {z | ∀ i, z.1 * a i + z.2 * b i ≤ c i}

/-- Definitional expansion of `po4FeasibleSet`. -/
lemma po4FeasibleSet_def {n : Type*} [Fintype n] {m : ℕ}
    (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ) (a b c : Fin m → ℝ) :
    po4FeasibleSet P p p₀ Q q q₀ a b c =
      jointRange P p p₀ Q q q₀ ∩ {z | ∀ i, z.1 * a i + z.2 * b i ≤ c i} := rfl

/-- Membership characterization for `po4FeasibleSet`. -/
@[simp, grind =]
lemma mem_po4FeasibleSet_iff {n : Type*} [Fintype n] {m : ℕ}
    {P : Matrix n n ℝ} {p : n → ℝ} {p₀ : ℝ}
    {Q : Matrix n n ℝ} {q : n → ℝ} {q₀ : ℝ} {a b c : Fin m → ℝ} {z : ℝ × ℝ} :
    z ∈ po4FeasibleSet P p p₀ Q q q₀ a b c ↔
      z ∈ jointRange P p p₀ Q q q₀ ∧ ∀ i, z.1 * a i + z.2 * b i ≤ c i := Iff.rfl

/-- Convexity of `po4FeasibleSet` whenever `jointRange P p p₀ Q q q₀` is convex. -/
theorem convex_po4FeasibleSet {n : Type*} [Fintype n] {m : ℕ}
    {P : Matrix n n ℝ} {p : n → ℝ} {p₀ : ℝ}
    {Q : Matrix n n ℝ} {q : n → ℝ} {q₀ : ℝ}
    (a b c : Fin m → ℝ) (hC : Convex ℝ (jointRange P p p₀ Q q q₀)) :
    Convex ℝ (po4FeasibleSet P p p₀ Q q q₀ a b c) := by
  refine hC.inter fun u hu v hv s t hs ht hst i ↦ ?_
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hu hv ⊢
  have h1 : (s * u.1 + t * v.1) * a i + (s * u.2 + t * v.2) * b i =
      s * (u.1 * a i + u.2 * b i) + t * (v.1 * a i + v.2 * b i) := by ring
  have h2 := add_le_add (mul_le_mul_of_nonneg_left (hu i) hs) (mul_le_mul_of_nonneg_left (hv i) ht)
  have hc : s * c i + t * c i = c i := by linear_combination c i * hst
  linarith

/-- The lifted `(x, z)` feasible set of Problem `(Po4)` in its explicit QCQP reformulation:
`f x = z.1 ∧ g x = z.2 ∧ ∀ i, f x * a i + g x * b i ≤ c i`. -/
def po4LiftedFeasible {n : Type*} [Fintype n] {m : ℕ}
    (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ) (a b c : Fin m → ℝ) :
    Set ((n → ℝ) × (ℝ × ℝ)) :=
  {xz | Matrix.inhomogQuad P p p₀ xz.1 = xz.2.1 ∧
    Matrix.inhomogQuad Q q q₀ xz.1 = xz.2.2 ∧
    ∀ i, Matrix.inhomogQuad P p p₀ xz.1 * a i + Matrix.inhomogQuad Q q q₀ xz.1 * b i ≤ c i}

/-- Definitional expansion of `po4LiftedFeasible`. -/
lemma po4LiftedFeasible_def {n : Type*} [Fintype n] {m : ℕ}
    (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ) (a b c : Fin m → ℝ) :
    po4LiftedFeasible P p p₀ Q q q₀ a b c =
      {xz | Matrix.inhomogQuad P p p₀ xz.1 = xz.2.1 ∧
        Matrix.inhomogQuad Q q q₀ xz.1 = xz.2.2 ∧
        ∀ i, Matrix.inhomogQuad P p p₀ xz.1 * a i +
          Matrix.inhomogQuad Q q q₀ xz.1 * b i ≤ c i} := rfl

/-- Membership characterization for `po4LiftedFeasible`. -/
@[simp, grind =]
lemma mem_po4LiftedFeasible_iff {n : Type*} [Fintype n] {m : ℕ}
    {P : Matrix n n ℝ} {p : n → ℝ} {p₀ : ℝ}
    {Q : Matrix n n ℝ} {q : n → ℝ} {q₀ : ℝ} {a b c : Fin m → ℝ}
    {xz : (n → ℝ) × (ℝ × ℝ)} :
    xz ∈ po4LiftedFeasible P p p₀ Q q q₀ a b c ↔
      Matrix.inhomogQuad P p p₀ xz.1 = xz.2.1 ∧
        Matrix.inhomogQuad Q q q₀ xz.1 = xz.2.2 ∧
        ∀ i, Matrix.inhomogQuad P p p₀ xz.1 * a i +
          Matrix.inhomogQuad Q q q₀ xz.1 * b i ≤ c i := Iff.rfl

/-- Real-valued infimum `sInf` of `bivarQuad θ₁ θ₂ θ₃ η₁ η₂` over `po4FeasibleSet`. -/
noncomputable def po4OptVal {n : Type*} [Fintype n] {m : ℕ}
    (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ)
    (θ₁ θ₂ θ₃ η₁ η₂ : ℝ) (a b c : Fin m → ℝ) : ℝ :=
  sInf (bivarQuad θ₁ θ₂ θ₃ η₁ η₂ '' po4FeasibleSet P p p₀ Q q q₀ a b c)

/-- Definitional expansion of `po4OptVal`. -/
lemma po4OptVal_def {n : Type*} [Fintype n] {m : ℕ}
    (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ)
    (θ₁ θ₂ θ₃ η₁ η₂ : ℝ) (a b c : Fin m → ℝ) :
    po4OptVal P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ a b c =
      sInf (bivarQuad θ₁ θ₂ θ₃ η₁ η₂ '' po4FeasibleSet P p p₀ Q q q₀ a b c) := rfl

/-- Extended-real optimal value `v(Po4) : EReal` of Problem `(Po4)`. -/
noncomputable def po4OptEReal {n : Type*} [Fintype n] {m : ℕ}
    (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ)
    (θ₁ θ₂ θ₃ η₁ η₂ : ℝ) (a b c : Fin m → ℝ) : EReal :=
  ⨅ z ∈ po4FeasibleSet P p p₀ Q q q₀ a b c, (bivarQuad θ₁ θ₂ θ₃ η₁ η₂ z : EReal)

/-- Definitional expansion of `po4OptEReal`. -/
lemma po4OptEReal_def {n : Type*} [Fintype n] {m : ℕ}
    (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ)
    (θ₁ θ₂ θ₃ η₁ η₂ : ℝ) (a b c : Fin m → ℝ) :
    po4OptEReal P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ a b c =
      ⨅ z ∈ po4FeasibleSet P p p₀ Q q q₀ a b c, (bivarQuad θ₁ θ₂ θ₃ η₁ η₂ z : EReal) := rfl

/-- Exact optimal-value equivalence in `EReal` between Problem `(Po4)` and its lifted QCQP
formulation over `(x, z) ∈ ℝⁿ × ℝ²`. -/
theorem po4OptEReal_eq_lifted {n : Type*} [Fintype n] {m : ℕ}
    (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ)
    (θ₁ θ₂ θ₃ η₁ η₂ : ℝ) (a b c : Fin m → ℝ) :
    po4OptEReal P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ a b c =
      ⨅ xz ∈ po4LiftedFeasible P p p₀ Q q q₀ a b c,
        (bivarQuad θ₁ θ₂ θ₃ η₁ η₂ xz.2 : EReal) := by
  rw [po4OptEReal_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun xz ↦ le_iInf fun hxz ↦ ?_
    have hz : xz.2 ∈ po4FeasibleSet P p p₀ Q q q₀ a b c := by
      rw [mem_po4LiftedFeasible_iff] at hxz
      refine ⟨mem_jointRange_iff.mpr ⟨xz.1, hxz.1, hxz.2.1⟩, fun i ↦ ?_⟩
      rw [← hxz.1, ← hxz.2.1]
      exact hxz.2.2 i
    exact iInf₂_le xz.2 hz
  · refine le_iInf fun z ↦ le_iInf fun hz ↦ ?_
    obtain ⟨hz_range, hlin⟩ := mem_po4FeasibleSet_iff.mp hz
    obtain ⟨x, hx1, hx2⟩ := mem_jointRange_iff.mp hz_range
    have hxz : (x, z) ∈ po4LiftedFeasible P p p₀ Q q q₀ a b c := by
      refine mem_po4LiftedFeasible_iff.mpr ⟨hx1, hx2, fun i ↦ ?_⟩
      rw [hx1, hx2]
      exact hlin i
    exact iInf₂_le (x, z) hxz

/-- Real-valued `sInf` equivalence between Problem `(Po4)` and its lifted QCQP formulation. -/
theorem po4OptVal_eq_lifted {n : Type*} [Fintype n] {m : ℕ}
    (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ)
    (θ₁ θ₂ θ₃ η₁ η₂ : ℝ) (a b c : Fin m → ℝ) :
    po4OptVal P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ a b c =
      sInf ((fun xz : (n → ℝ) × (ℝ × ℝ) ↦ bivarQuad θ₁ θ₂ θ₃ η₁ η₂ xz.2) ''
        po4LiftedFeasible P p p₀ Q q q₀ a b c) := by
  rw [po4OptVal_def]; congr 1; ext r
  simp only [mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨hz_range, hlin⟩ := mem_po4FeasibleSet_iff.mp hz
    obtain ⟨x, hx1, hx2⟩ := mem_jointRange_iff.mp hz_range
    exact ⟨(x, z), mem_po4LiftedFeasible_iff.mpr
      ⟨hx1, hx2, fun i ↦ by rw [hx1, hx2]; exact hlin i⟩, rfl⟩
  · rintro ⟨xz, hxz, rfl⟩
    obtain ⟨hx1, hx2, hlin⟩ := mem_po4LiftedFeasible_iff.mp hxz
    exact ⟨xz.2, mem_po4FeasibleSet_iff.mpr
      ⟨mem_jointRange_iff.mpr ⟨xz.1, hx1, hx2⟩,
        fun i ↦ by rw [← hx1, ← hx2]; exact hlin i⟩, rfl⟩

end ProblemPo4

/-! ### Section 2: New $\mathcal{S}$-Procedure Predicates and Unconditional Sufficiency -/

section SProcedureDefs

/-- Statement `(G₁)` of the new $\mathcal{S}$-procedure: for all `(x, z)` with
`f(x) = z₁`, `g(x) = z₂`, and `z₁ a + z₂ b ≤ c`, we have `F(z) - γ ≥ 0`. -/
def SProcedureCondG1 {n : Type*} [Fintype n] {m : ℕ}
    (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ)
    (θ₁ θ₂ θ₃ η₁ η₂ γ : ℝ) (a b c : Fin m → ℝ) : Prop :=
  ∀ (x : n → ℝ) (z : ℝ × ℝ),
    Matrix.inhomogQuad P p p₀ x = z.1 →
    Matrix.inhomogQuad Q q q₀ x = z.2 →
    (∀ i, z.1 * a i + z.2 * b i ≤ c i) →
    bivarQuad θ₁ θ₂ θ₃ η₁ η₂ z - γ ≥ 0

/-- Definitional expansion of `SProcedureCondG1`. -/
lemma SProcedureCondG1_def {n : Type*} [Fintype n] {m : ℕ}
    (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ)
    (θ₁ θ₂ θ₃ η₁ η₂ γ : ℝ) (a b c : Fin m → ℝ) :
    SProcedureCondG1 P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ γ a b c ↔
      ∀ (x : n → ℝ) (z : ℝ × ℝ),
        Matrix.inhomogQuad P p p₀ x = z.1 →
        Matrix.inhomogQuad Q q q₀ x = z.2 →
        (∀ i, z.1 * a i + z.2 * b i ≤ c i) →
        bivarQuad θ₁ θ₂ θ₃ η₁ η₂ z - γ ≥ 0 :=
  Iff.rfl

/-- Evaluation/unfolding characterization for `SProcedureCondG1`. -/
@[simp, grind =]
lemma SProcedureCondG1_iff {n : Type*} [Fintype n] {m : ℕ}
    (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ)
    (θ₁ θ₂ θ₃ η₁ η₂ γ : ℝ) (a b c : Fin m → ℝ) :
    SProcedureCondG1 P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ γ a b c ↔
      ∀ z ∈ po4FeasibleSet P p p₀ Q q q₀ a b c, bivarQuad θ₁ θ₂ θ₃ η₁ η₂ z - γ ≥ 0 := by
  simp only [SProcedureCondG1_def, mem_po4FeasibleSet_iff, mem_jointRange_iff]
  constructor
  · rintro h z ⟨⟨x, hx1, hx2⟩, hlin⟩
    exact h x z hx1 hx2 hlin
  · rintro h x z hx1 hx2 hlin
    exact h z ⟨⟨x, hx1, hx2⟩, hlin⟩

/-- Statement `(G₂)` of the new $\mathcal{S}$-procedure: there exist `α, β ∈ ℝ` and
`μ : Fin m → ℝ` with `μ ≥ 0` such that
`F(z) - γ + α (f(x) - z₁) + β (g(x) - z₂) + ∑ i, μ i (z₁ a i + z₂ b i - c i) ≥ 0`
for all `(x, z) ∈ ℝⁿ × ℝ²`. -/
def SProcedureCondG2 {n : Type*} [Fintype n] {m : ℕ}
    (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ)
    (θ₁ θ₂ θ₃ η₁ η₂ γ : ℝ) (a b c : Fin m → ℝ) : Prop :=
  ∃ (α β : ℝ) (μ : Fin m → ℝ),
    (∀ i, 0 ≤ μ i) ∧
    ∀ (x : n → ℝ) (z : ℝ × ℝ),
      bivarQuad θ₁ θ₂ θ₃ η₁ η₂ z - γ +
        α * (Matrix.inhomogQuad P p p₀ x - z.1) +
        β * (Matrix.inhomogQuad Q q q₀ x - z.2) +
        ∑ i, μ i * (z.1 * a i + z.2 * b i - c i) ≥ 0

/-- Definitional expansion of `SProcedureCondG2`. -/
lemma SProcedureCondG2_def {n : Type*} [Fintype n] {m : ℕ}
    (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ)
    (θ₁ θ₂ θ₃ η₁ η₂ γ : ℝ) (a b c : Fin m → ℝ) :
    SProcedureCondG2 P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ γ a b c ↔
      ∃ (α β : ℝ) (μ : Fin m → ℝ),
        (∀ i, 0 ≤ μ i) ∧
        ∀ (x : n → ℝ) (z : ℝ × ℝ),
          bivarQuad θ₁ θ₂ θ₃ η₁ η₂ z - γ +
            α * (Matrix.inhomogQuad P p p₀ x - z.1) +
            β * (Matrix.inhomogQuad Q q q₀ x - z.2) +
            ∑ i, μ i * (z.1 * a i + z.2 * b i - c i) ≥ 0 :=
  Iff.rfl

/-- Unconditional sufficiency `(G₂) → (G₁)` for the new $\mathcal{S}$-procedure. -/
theorem sProcedureCondG1_of_G2 {n : Type*} [Fintype n] {m : ℕ}
    (P : Matrix n n ℝ) (p : n → ℝ) (p₀ : ℝ)
    (Q : Matrix n n ℝ) (q : n → ℝ) (q₀ : ℝ)
    (θ₁ θ₂ θ₃ η₁ η₂ γ : ℝ) (a b c : Fin m → ℝ)
    (hG2 : SProcedureCondG2 P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ γ a b c) :
    SProcedureCondG1 P p p₀ Q q q₀ θ₁ θ₂ θ₃ η₁ η₂ γ a b c := by
  obtain ⟨α, β, μ, hμ, hpos⟩ := hG2
  intro x z hx1 hx2 hlin
  have hspec := hpos x z
  have h1 : Matrix.inhomogQuad P p p₀ x - z.1 = 0 := sub_eq_zero.mpr hx1
  have h2 : Matrix.inhomogQuad Q q q₀ x - z.2 = 0 := sub_eq_zero.mpr hx2
  have hsum : ∑ i, μ i * (z.1 * a i + z.2 * b i - c i) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ ↦ ?_
    exact mul_nonpos_of_nonneg_of_nonpos (hμ i) (sub_nonpos.mpr (hlin i))
  rw [h1, h2] at hspec
  linarith

/-- Linear independence of two `2 × 2` diagonal matrices with nonzero determinant. -/
theorem linearIndependent_diag_pair (d₁ d₂ : Fin 2 → ℝ)
    (hdet : d₁ 0 * d₂ 1 - d₁ 1 * d₂ 0 ≠ 0) :
    LinearIndependent ℝ ![Matrix.diagonal d₁, Matrix.diagonal d₂] := by
  rw [Fintype.linearIndependent_iff]
  intro coeff hsum i
  have h00 : (∑ j : Fin 2, coeff j • ![Matrix.diagonal d₁, Matrix.diagonal d₂] j) 0 0 = 0 := by
    rw [hsum]; rfl
  have h11 : (∑ j : Fin 2, coeff j • ![Matrix.diagonal d₁, Matrix.diagonal d₂] j) 1 1 = 0 := by
    rw [hsum]; rfl
  simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, Matrix.diagonal_apply_eq] at h00 h11
  have hc0 : (d₁ 0 * d₂ 1 - d₁ 1 * d₂ 0) * coeff 0 = 0 := by
    linear_combination d₂ 1 * h00 - d₂ 0 * h11
  have hc1 : (d₁ 0 * d₂ 1 - d₁ 1 * d₂ 0) * coeff 1 = 0 := by
    linear_combination -d₁ 1 * h00 + d₁ 0 * h11
  fin_cases i
  · exact (mul_eq_zero.mp hc0).resolve_left hdet
  · exact (mul_eq_zero.mp hc1).resolve_left hdet

end SProcedureDefs

end Papers.arxiv_2012_10327
