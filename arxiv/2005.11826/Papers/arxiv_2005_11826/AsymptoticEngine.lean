module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Xin Dong, "Boundary asymptotics of
   the relative Bergman kernel metric for curves", arXiv:2005.11826v3,
   https://arxiv.org/abs/2005.11826, DOI: https://doi.org/10.1007/s00526-022-02347-9. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HyperellipticPeriod.Basic
public import PaperLib.Analysis.Matrix.SiegelSubharmonic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Block Matrix and Bordered Siegel Asymptotic Engine

Reusable block-matrix inversion and bordered Siegel-matrix asymptotic theorems for the nodal,
Cusp I, Cusp II, and Jacobian Bergman-kernel analyses in Robert Xin Dong, *Boundary asymptotics of
the relative Bergman kernel metric for curves* (`arXiv:2005.11826v3`).

## Main declarations

- **Index splitting & reindexing**: `finSplitEquiv`, `det_reindex_finSplitEquiv`,
  `inv_reindex_finSplitEquiv`, `posDef_reindex_finSplitEquiv_iff`,
  `isSymm_reindex_finSplitEquiv_iff`, `borderedSymm_eq_reindex`,
  `siegelQuadForm_reindex_finSplitEquiv`, `monomialVec_comp_finSplitEquiv_symm`.
- **Rank-one bordered matrix**: `borderedMat`, `borderedMat_def`,
  `borderedMat_self_eq_borderedSymm`, `borderedMat_eq_reindex`, `det_borderedMat_eq`,
  `inv_borderedMat_eq`.
- **Matrix perturbation & log bounds**: `tendsto_det_of_tendsto`,
  `eventually_isUnit_det_of_tendsto`, `tendsto_inv_of_tendsto`, `isBigO_det_sub_of_entrywise`,
  `isBigO_inv_sub_of_entrywise`, `isLittleO_inv_sub_of_entrywise`, `eventually_posDef_of_tendsto`,
  `abs_log_one_add_sub_le`, `abs_log_one_add_le`, `isLittleO_rpow_inv_log`.
- **2×2 block inverse & bordered Siegel asymptotics**: `eventually_isUnit_det_borderedMat`,
  `isBigO_inv_borderedMat₁₁_sub`..`isBigO_inv_borderedMat₂₂_sub`,
  `eventually_posDef_borderedSymm_of_tendsto_atTop`, `isBigO_det_borderedSymm_sub_of_log_blowup`,
  `isBigO_log_inv_det_borderedSymm_log_blowup`, `isLittleO_inv_borderedSymm_quadForm_log_blowup`,
  `isLittleO_log_inv_borderedSymm_quadForm_log_blowup`,
  `isLittleO_log_inv_borderedSymm_quadForm_complex_log_blowup`,
  `eventually_posDef_borderedSymm_nondeg`, `isBigO_det_borderedSymm_nondeg`,
  `isBigO_log_inv_det_borderedSymm_nondeg`,
  `isBigO_inv_borderedSymm_nondeg₁₁`..`isBigO_inv_borderedSymm_nondeg₂₂`,
  `isBigO_inv_borderedSymm_quadForm_nondeg`, `isBigO_log_inv_borderedSymm_quadForm_nondeg`.

## Source correspondence

Corresponds to the block-matrix inversion, Siegel imaginary-part inversion, and Jacobian
determinant steps in Sections 3–9 of `main.tex` (`arXiv:2005.11826v3`), supporting
Theorems 1.1, 1.2, 1.3, and 1.5.

## Formalization notes

None in the algebraic and asymptotic matrix identities proved here.
-/

@[expose] public section

open Complex Filter Matrix Metric Set Topology
open scoped Asymptotics BigOperators ComplexConjugate Matrix

namespace Papers.arxiv_2005_11826

/-! ### 1. Index splitting `Fin g ≃ Fin 1 ⊕ Fin (g - 1)` and reindexing bridge -/

section IndexSplitting

/-- Equivalence splitting `Fin g` (`1 ≤ g`) into its leading index `Fin 1` and trailing
indices `Fin (g - 1)`. -/
def finSplitEquiv {g : ℕ} (hg : 1 ≤ g) : Fin g ≃ Fin 1 ⊕ Fin (g - 1) where
  toFun i := if h : i.val = 0 then Sum.inl 0 else Sum.inr ⟨i.val - 1, by omega⟩
  invFun
    | Sum.inl _ => ⟨0, hg⟩
    | Sum.inr j => ⟨j.val + 1, by omega⟩
  left_inv i := by
    by_cases h : i.val = 0
    · simp only [h, ↓reduceDIte]; exact Fin.ext h.symm
    · simp only [h, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
  right_inv
    | Sum.inl i => by fin_cases i; simp
    | Sum.inr j => by simp

@[simp, grind =] theorem finSplitEquiv_zero {g : ℕ} (hg : 1 ≤ g) :
    finSplitEquiv hg ⟨0, hg⟩ = Sum.inl 0 := by simp [finSplitEquiv]
@[simp, grind =] theorem finSplitEquiv_succ {g : ℕ} (hg : 1 ≤ g) (j : Fin (g - 1)) :
    finSplitEquiv hg ⟨j.val + 1, by omega⟩ = Sum.inr j := by simp [finSplitEquiv]
@[simp, grind =] theorem finSplitEquiv_symm_inl {g : ℕ} (hg : 1 ≤ g) (i : Fin 1) :
    (finSplitEquiv hg).symm (Sum.inl i) = ⟨0, hg⟩ := rfl
@[simp, grind =] theorem finSplitEquiv_symm_inr {g : ℕ} (hg : 1 ≤ g) (j : Fin (g - 1)) :
    (finSplitEquiv hg).symm (Sum.inr j) = ⟨j.val + 1, by omega⟩ := rfl

/-- Reindexing by `finSplitEquiv` preserves the determinant. -/
theorem det_reindex_finSplitEquiv {g : ℕ} {R : Type*} [CommRing R] (hg : 1 ≤ g)
    (M : Matrix (Fin g) (Fin g) R) :
    (M.reindex (finSplitEquiv hg) (finSplitEquiv hg)).det = M.det :=
  Matrix.det_reindex_self (finSplitEquiv hg) M

/-- Reindexing by `finSplitEquiv` commutes with matrix inversion. -/
theorem inv_reindex_finSplitEquiv {g : ℕ} {R : Type*} [CommRing R] (hg : 1 ≤ g)
    (M : Matrix (Fin g) (Fin g) R) :
    (M.reindex (finSplitEquiv hg) (finSplitEquiv hg))⁻¹ =
      M⁻¹.reindex (finSplitEquiv hg) (finSplitEquiv hg) := by simp

/-- Reindexing by `finSplitEquiv` preserves symmetry. -/
theorem isSymm_reindex_finSplitEquiv_iff {g : ℕ} {R : Type*} (hg : 1 ≤ g)
    (M : Matrix (Fin g) (Fin g) R) :
    (M.reindex (finSplitEquiv hg) (finSplitEquiv hg)).IsSymm ↔ M.IsSymm := by
  constructor
  · intro h; ext i j
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using
      congrFun (congrFun h.eq (finSplitEquiv hg i)) (finSplitEquiv hg j)
  · intro h; ext a b
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using
      congrFun (congrFun h.eq ((finSplitEquiv hg).symm a)) ((finSplitEquiv hg).symm b)

/-- Reindexing by `finSplitEquiv` preserves real positive definiteness. -/
theorem posDef_reindex_finSplitEquiv_iff {g : ℕ} (hg : 1 ≤ g) (M : Matrix (Fin g) (Fin g) ℝ) :
    (M.reindex (finSplitEquiv hg) (finSplitEquiv hg)).PosDef ↔ M.PosDef := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.submatrix (finSplitEquiv hg).symm.injective⟩
  have heq : M = (M.reindex (finSplitEquiv hg) (finSplitEquiv hg)).submatrix
      (finSplitEquiv hg) (finSplitEquiv hg) := by
    ext i j; simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [heq]; exact h.submatrix (finSplitEquiv hg).injective

/-- Any symmetric real `g × g` matrix (`1 ≤ g`) reindexes via `finSplitEquiv hg` to a
`Matrix.borderedSymm` matrix. -/
theorem borderedSymm_eq_reindex {g : ℕ} (hg : 1 ≤ g) {H : Matrix (Fin g) (Fin g) ℝ}
    (hH : H.IsSymm) :
    H.reindex (finSplitEquiv hg) (finSplitEquiv hg) =
      Matrix.borderedSymm (H ⟨0, hg⟩ ⟨0, hg⟩)
        (fun j : Fin (g - 1) ↦ H ⟨0, hg⟩ ⟨j.val + 1, by omega⟩)
        (Matrix.of fun i j : Fin (g - 1) ↦ H ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩) := by
  ext (i | i) (j | j)
  · fin_cases i; fin_cases j; simp [Matrix.reindex_apply]
  · fin_cases i; simp [Matrix.reindex_apply]
  · fin_cases j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finSplitEquiv_symm_inr,
      finSplitEquiv_symm_inl, Matrix.borderedSymm_apply₂₁]
    exact congrFun (congrFun hH.eq ⟨0, hg⟩) ⟨i.val + 1, by omega⟩
  · simp [Matrix.reindex_apply]

/-- Reindexing `Matrix.siegelQuadForm Z v` along `finSplitEquiv hg`. -/
theorem siegelQuadForm_reindex_finSplitEquiv {g : ℕ} (hg : 1 ≤ g)
    (Z : Matrix (Fin g) (Fin g) ℂ) (v : Fin g → ℂ) :
    Matrix.siegelQuadForm Z v =
      ((star (v ∘ (finSplitEquiv hg).symm)) ⬝ᵥ
        (((Z.map Complex.im).reindex (finSplitEquiv hg) (finSplitEquiv hg))⁻¹.map Complex.ofReal *ᵥ
          (v ∘ (finSplitEquiv hg).symm))).re := by
  rw [Matrix.siegelQuadForm_def, inv_reindex_finSplitEquiv]; congr 1
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Function.comp_apply, Matrix.map_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← (finSplitEquiv hg).symm.sum_comp]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1; rw [← (finSplitEquiv hg).symm.sum_comp]

/-- Reindexing `Hyperelliptic.monomialVec g x` via `(finSplitEquiv hg).symm` splits it into
leading entry `1` and trailing vector `i ↦ x ^ (i.val + 1)`. -/
theorem monomialVec_comp_finSplitEquiv_symm {g : ℕ} (hg : 1 ≤ g) (x : ℂ) :
    Hyperelliptic.monomialVec g x ∘ (finSplitEquiv hg).symm =
      Sum.elim (fun _ : Fin 1 ↦ (1 : ℂ)) (fun i : Fin (g - 1) ↦ x ^ (i.val + 1)) := by
  ext (i | j)
  · fin_cases i; simp [Hyperelliptic.monomialVec_apply]
  · simp [Hyperelliptic.monomialVec_apply]

end IndexSplitting

/-! ### 2. Non-symmetric rank-one bordered matrices and exact Schur inverse -/

section BorderedMat

/-- Non-symmetric rank-one bordering of a square matrix `D` by scalar `a`, row vector `b`,
and column vector `c`. -/
def borderedMat {ι R : Type*} (a : R) (b c : ι → R) (D : Matrix ι ι R) :
    Matrix (Fin 1 ⊕ ι) (Fin 1 ⊕ ι) R :=
  Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ a) (Matrix.replicateRow (Fin 1) b)
    (Matrix.replicateCol (Fin 1) c) D

/-- Unfolding identity for `borderedMat`. -/
theorem borderedMat_def {ι R : Type*} (a : R) (b c : ι → R) (D : Matrix ι ι R) :
    borderedMat a b c D =
      Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ a) (Matrix.replicateRow (Fin 1) b)
        (Matrix.replicateCol (Fin 1) c) D := rfl

@[simp, grind =] theorem borderedMat_apply₁₁ {ι R : Type*} (a : R) (b c : ι → R)
    (D : Matrix ι ι R) (i j : Fin 1) : borderedMat a b c D (Sum.inl i) (Sum.inl j) = a := rfl
@[simp, grind =] theorem borderedMat_apply₁₂ {ι R : Type*} (a : R) (b c : ι → R)
    (D : Matrix ι ι R) (i : Fin 1) (j : ι) : borderedMat a b c D (Sum.inl i) (Sum.inr j) = b j :=
  rfl
@[simp, grind =] theorem borderedMat_apply₂₁ {ι R : Type*} (a : R) (b c : ι → R)
    (D : Matrix ι ι R) (i : ι) (j : Fin 1) : borderedMat a b c D (Sum.inr i) (Sum.inl j) = c i :=
  rfl
@[simp, grind =] theorem borderedMat_apply₂₂ {ι R : Type*} (a : R) (b c : ι → R)
    (D : Matrix ι ι R) (i j : ι) : borderedMat a b c D (Sum.inr i) (Sum.inr j) = D i j := rfl

/-- Symmetric specialization: `borderedMat L u u V = Matrix.borderedSymm L u V`. -/
theorem borderedMat_self_eq_borderedSymm {ι R : Type*} (L : R) (u : ι → R) (V : Matrix ι ι R) :
    borderedMat L u u V = Matrix.borderedSymm L u V := by
  rw [borderedMat_def, Matrix.borderedSymm_def]

/-- Any `g × g` matrix (`1 ≤ g`) reindexes via `finSplitEquiv hg` to a `borderedMat`. -/
theorem borderedMat_eq_reindex {g : ℕ} {R : Type*} (hg : 1 ≤ g) (A : Matrix (Fin g) (Fin g) R) :
    A.reindex (finSplitEquiv hg) (finSplitEquiv hg) =
      borderedMat (A ⟨0, hg⟩ ⟨0, hg⟩)
        (fun j : Fin (g - 1) ↦ A ⟨0, hg⟩ ⟨j.val + 1, by omega⟩)
        (fun i : Fin (g - 1) ↦ A ⟨i.val + 1, by omega⟩ ⟨0, hg⟩)
        (Matrix.of fun i j : Fin (g - 1) ↦ A ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩) := by
  ext (i | i) (j | j)
  · fin_cases i; fin_cases j; simp [Matrix.reindex_apply]
  · fin_cases i; simp [Matrix.reindex_apply]
  · fin_cases j; simp [Matrix.reindex_apply]
  · simp [Matrix.reindex_apply]

/-- Rank-one Schur-complement determinant identity for `borderedMat`:
when `IsUnit D.det`, `(borderedMat a b c D).det = D.det * (a - b ⬝ᵥ (D⁻¹ *ᵥ c))`. -/
theorem det_borderedMat_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (a : R) (b c : ι → R) (D : Matrix ι ι R) (hD : IsUnit D.det) :
    (borderedMat a b c D).det = D.det * (a - b ⬝ᵥ (D⁻¹ *ᵥ c)) := by
  rw [borderedMat_def, Matrix.det_fromBlocks_eq_det_mul_schur _ _ _ _ hD, Matrix.mul_assoc,
    ← Matrix.replicateCol_mulVec, Matrix.replicateRow_mul_replicateCol, Matrix.det_fin_one]; rfl

/-- Explicit block inverse of `borderedMat a b c D` over a field `K` when `D` and the scalar
Schur complement `s = a - b ⬝ᵥ (D⁻¹ *ᵥ c)` are invertible. -/
theorem inv_borderedMat_eq {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (a : K) (b c : ι → K) (D : Matrix ι ι K) (hD : IsUnit D.det)
    (hs : a - b ⬝ᵥ (D⁻¹ *ᵥ c) ≠ 0) :
    let s := a - b ⬝ᵥ (D⁻¹ *ᵥ c)
    let r := b ᵥ* D⁻¹
    let q := D⁻¹ *ᵥ c
    (borderedMat a b c D)⁻¹ =
      Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ s⁻¹)
        (-(s⁻¹ • Matrix.replicateRow (Fin 1) r)) (-(s⁻¹ • Matrix.replicateCol (Fin 1) q))
        (D⁻¹ + s⁻¹ • Matrix.vecMulVec q r) := by
  intro s r q
  have hSmat : (Matrix.of fun _ _ : Fin 1 ↦ a) -
      Matrix.replicateRow (Fin 1) b * D⁻¹ * Matrix.replicateCol (Fin 1) c =
        Matrix.of fun _ _ : Fin 1 ↦ s := by
    rw [Matrix.mul_assoc, ← Matrix.replicateCol_mulVec, Matrix.replicateRow_mul_replicateCol]
    ext i j; rfl
  have hSdet : IsUnit ((Matrix.of fun _ _ : Fin 1 ↦ a) -
      Matrix.replicateRow (Fin 1) b * D⁻¹ * Matrix.replicateCol (Fin 1) c).det := by
    rw [hSmat, Matrix.det_fin_one]; exact isUnit_iff_ne_zero.mpr hs
  have hSinv : (Matrix.of fun _ _ : Fin 1 ↦ s)⁻¹ = Matrix.of fun _ _ : Fin 1 ↦ s⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; simpa [Matrix.mul_apply] using mul_inv_cancel₀ hs
  have hB12 : (Matrix.of fun _ _ : Fin 1 ↦ s⁻¹) * Matrix.replicateRow (Fin 1) b * D⁻¹ =
      s⁻¹ • Matrix.replicateRow (Fin 1) r := by
    rw [Matrix.mul_assoc, ← Matrix.replicateRow_vecMul]; ext i j; simp [Matrix.mul_apply, r]
  have hB21 : D⁻¹ * Matrix.replicateCol (Fin 1) c * (Matrix.of fun _ _ : Fin 1 ↦ s⁻¹) =
      s⁻¹ • Matrix.replicateCol (Fin 1) q := by
    rw [← Matrix.replicateCol_mulVec]; ext i j; simp [Matrix.mul_apply, q, mul_comm]
  have hB22 : D⁻¹ * Matrix.replicateCol (Fin 1) c * (Matrix.of fun _ _ : Fin 1 ↦ s⁻¹) *
      Matrix.replicateRow (Fin 1) b * D⁻¹ = s⁻¹ • Matrix.vecMulVec q r := by
    rw [hB21, Matrix.mul_assoc, ← Matrix.replicateRow_vecMul, Matrix.smul_mul]
    congr 1; exact (Matrix.vecMulVec_eq (Fin 1) q r).symm
  rw [borderedMat_def, Matrix.inv_fromBlocks_eq_of_isUnit _ _ _ _ hD hSdet, hSmat, hSinv,
    hB12, hB22, hB21]

end BorderedMat

/-! ### 3. Matrix continuity, perturbation bounds, positive-definite stability, and log bounds -/

noncomputable section

section PrivateAsymptoticUtils

private lemma tendsto_matrix_iff {α ι 𝕜 : Type*} [TopologicalSpace 𝕜]
    {l : Filter α} {A : α → Matrix ι ι 𝕜} {A₀ : Matrix ι ι 𝕜} :
    Tendsto A l (𝓝 A₀) ↔ ∀ i j : ι, Tendsto (fun x ↦ A x i j) l (𝓝 (A₀ i j)) :=
  tendsto_pi_nhds.trans (forall_congr' fun _ ↦ tendsto_pi_nhds)

private lemma isBigO_fun_sum {α κ E : Type*} [NormedAddCommGroup E] {l : Filter α}
    (s : Finset κ) {f : κ → α → E} {g : α → ℝ} (h : ∀ k ∈ s, f k =O[l] g) :
    (fun x ↦ ∑ k ∈ s, f k x) =O[l] g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Asymptotics.isBigO_zero]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk))

private lemma isLittleO_fun_sum {α κ E : Type*} [NormedAddCommGroup E] {l : Filter α}
    (s : Finset κ) {f : κ → α → E} {g : α → ℝ} (h : ∀ k ∈ s, f k =o[l] g) :
    (fun x ↦ ∑ k ∈ s, f k x) =o[l] g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk))

private lemma isBigO_apply_pi_norm {α ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    {l : Filter α} (v : α → (ι → E)) (i : ι) :
    (fun x ↦ v x i) =O[l] fun x ↦ ‖v x‖ :=
  Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ by
    simpa [Real.norm_of_nonneg (norm_nonneg _)] using norm_le_pi_norm (v x) i)

private lemma eventually_abs_le_half_of_tendsto_zero {α : Type*} {l : Filter α} {f : α → ℝ}
    (hf : Tendsto f l (𝓝 0)) : ∀ᶠ x in l, |f x| ≤ 1 / 2 :=
  (hf.eventually (Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))).mono
    fun _ hx ↦ by simpa [Metric.mem_closedBall, Real.dist_eq] using hx

private lemma eventually_log_sub_eq_log_one_add {α : Type*} {l : Filter α} {Q : α → ℝ} {Q₀ : ℝ}
    (hQ₀ : 0 < Q₀) (ht : Tendsto (fun x ↦ (Q x - Q₀) / Q₀) l (𝓝 0)) :
    (fun x ↦ Real.log (Q x) - Real.log Q₀) =ᶠ[l] fun x ↦ Real.log (1 + (Q x - Q₀) / Q₀) := by
  filter_upwards [eventually_abs_le_half_of_tendsto_zero ht] with x hx
  have h1 : 0 < 1 + (Q x - Q₀) / Q₀ := by linarith [(abs_le.mp hx).1]
  have hQ : Q x = Q₀ * (1 + (Q x - Q₀) / Q₀) := by field_simp [hQ₀.ne']; ring
  conv_lhs => rw [hQ]
  rw [Real.log_mul hQ₀.ne' h1.ne']; ring

private lemma re_star_dotProduct_ofReal_eq_sum {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (v : ι → ℂ) :
    ((star v) ⬝ᵥ (M.map Complex.ofReal *ᵥ v)).re =
      ∑ i : ι, ∑ j : ι, M i j * (conj (v i) * v j).re := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, Matrix.map_apply,
    Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show conj (v i) * ((M i j : ℂ) * v j) = (M i j : ℂ) * (conj (v i) * v j) by ring,
    Complex.re_ofReal_mul]

private lemma re_star_dotProduct_ofReal_eq_re_im {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (v : ι → ℂ) :
    ((star v) ⬝ᵥ (M.map Complex.ofReal *ᵥ v)).re =
      (fun i ↦ (v i).re) ⬝ᵥ (M *ᵥ fun i ↦ (v i).re) +
      (fun i ↦ (v i).im) ⬝ᵥ (M *ᵥ fun i ↦ (v i).im) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, Matrix.map_apply,
    Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]; ring

private lemma re_star_dotProduct_ofReal_nonneg_of_posDef {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (v : ι → ℂ) :
    0 ≤ ((star v) ⬝ᵥ (M.map Complex.ofReal *ᵥ v)).re := by
  rw [re_star_dotProduct_ofReal_eq_re_im]
  exact add_nonneg (by simpa only [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg _)
    (by simpa only [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg _)

private lemma re_star_dotProduct_ofReal_pos_of_posDef {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) {v : ι → ℂ} (hv : v ≠ 0) :
    0 < ((star v) ⬝ᵥ (M.map Complex.ofReal *ᵥ v)).re := by
  have huv : (fun i ↦ (v i).re) ≠ 0 ∨ (fun i ↦ (v i).im) ≠ 0 := by
    by_contra! h; exact hv (funext fun i ↦ Complex.ext (congrFun h.1 i) (congrFun h.2 i))
  rw [re_star_dotProduct_ofReal_eq_re_im]
  rcases huv with hr | hi
  · exact add_pos_of_pos_of_nonneg (by simpa only [star_trivial] using hM.dotProduct_mulVec_pos hr)
      (by simpa only [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg _)
  · exact add_pos_of_nonneg_of_pos
      (by simpa only [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg _)
      (by simpa only [star_trivial] using hM.dotProduct_mulVec_pos hi)

private lemma re_conj_mul_sum_ofReal {ι : Type*} [Fintype ι] (w₀ : ℂ) (c : ι → ℝ) (w : ι → ℂ) :
    (conj w₀ * ∑ i : ι, ((c i : ℂ) * w i)).re = ∑ i : ι, c i * (conj w₀ * w i).re := by
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show conj w₀ * ((c i : ℂ) * w i) = (c i : ℂ) * (conj w₀ * w i) by ring,
    Complex.re_ofReal_mul]

private lemma tendsto_norm_nhdsWithin_zero :
    Tendsto (fun lam : ℂ ↦ ‖lam‖) (𝓝[≠] (0 : ℂ)) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ hlam ↦ norm_pos_iff.mpr hlam)

private lemma tendsto_neg_log_norm_atTop :
    Tendsto (fun lam : ℂ ↦ -Real.log ‖lam‖) (𝓝[≠] (0 : ℂ)) atTop :=
  tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsWithin_zero)

end PrivateAsymptoticUtils

section MatrixAnalysisHelpers

variable {α ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- Determinant convergence from entrywise matrix convergence. -/
theorem tendsto_det_of_tendsto {l : Filter α} {A : α → Matrix ι ι 𝕜} {A₀ : Matrix ι ι 𝕜}
    (hA : Tendsto A l (𝓝 A₀)) : Tendsto (fun x ↦ (A x).det) l (𝓝 A₀.det) := by
  have hentry := tendsto_matrix_iff.mp hA
  simp_rw [Matrix.det_apply']
  exact tendsto_finsetSum _ fun σ _ ↦
    tendsto_const_nhds.mul (tendsto_finsetProd _ fun i _ ↦ hentry (σ i) i)

/-- Eventual invertibility of a converging matrix family whose limit has unit determinant. -/
theorem eventually_isUnit_det_of_tendsto {l : Filter α} {A : α → Matrix ι ι 𝕜} {A₀ : Matrix ι ι 𝕜}
    (hA : Tendsto A l (𝓝 A₀)) (hA₀ : IsUnit A₀.det) : ∀ᶠ x in l, IsUnit (A x).det :=
  ((tendsto_det_of_tendsto hA).eventually (isOpen_ne.mem_nhds hA₀.ne_zero)).mono
    fun _ hx ↦ isUnit_iff_ne_zero.mpr hx

/-- Matrix inverse convergence from entrywise convergence to an invertible limit. -/
theorem tendsto_inv_of_tendsto {l : Filter α} {A : α → Matrix ι ι 𝕜} {A₀ : Matrix ι ι 𝕜}
    (hA : Tendsto A l (𝓝 A₀)) (hA₀ : IsUnit A₀.det) :
    Tendsto (fun x ↦ (A x)⁻¹) l (𝓝 A₀⁻¹) := by
  have hentry := tendsto_matrix_iff.mp hA
  refine tendsto_matrix_iff.mpr fun i j ↦ ?_
  have hinv_eq : ∀ M : Matrix ι ι 𝕜,
      M⁻¹ i j = M.det⁻¹ * (M.updateRow j (Pi.single i (1 : 𝕜))).det := fun M ↦ by
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, Matrix.adjugate_apply]
  simp_rw [hinv_eq]
  refine ((tendsto_det_of_tendsto hA).inv₀ hA₀.ne_zero).mul (tendsto_det_of_tendsto ?_)
  refine tendsto_matrix_iff.mpr fun r c ↦ ?_
  by_cases hr : r = j
  · subst hr; simpa [Matrix.updateRow_self] using tendsto_const_nhds
  · simpa [Matrix.updateRow_ne hr] using hentry r c

private lemma tendsto_dotProduct_inv_mulVec {l : Filter α}
    {u : α → (ι → 𝕜)} {V : α → Matrix ι ι 𝕜} {u₀ : ι → 𝕜} {V₀ : Matrix ι ι 𝕜}
    (hV : Tendsto V l (𝓝 V₀)) (hV₀ : IsUnit V₀.det) (hu : Tendsto u l (𝓝 u₀)) :
    Tendsto (fun x ↦ u x ⬝ᵥ ((V x)⁻¹ *ᵥ u x)) l (𝓝 (u₀ ⬝ᵥ (V₀⁻¹ *ᵥ u₀))) := by
  have hVinv := tendsto_inv_of_tendsto hV hV₀
  simp only [dotProduct, Matrix.mulVec]
  exact tendsto_finsetSum _ fun i _ ↦ (tendsto_pi_nhds.mp hu i).mul
    (tendsto_finsetSum _ fun j _ ↦ (tendsto_matrix_iff.mp hVinv i j).mul (tendsto_pi_nhds.mp hu j))

private lemma isBigO_finset_prod_sub {κ : Type*} {l : Filter α} (s : Finset κ)
    {f : κ → α → 𝕜} {c : κ → 𝕜} {g : α → ℝ}
    (hlim : ∀ k ∈ s, Tendsto (f k) l (𝓝 (c k)))
    (hO : ∀ k ∈ s, (fun x ↦ f k x - c k) =O[l] g) :
    (fun x ↦ (∏ k ∈ s, f k x) - ∏ k ∈ s, c k) =O[l] g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Asymptotics.isBigO_zero]
  | insert a s ha ih =>
    have hprod_eq : ∀ x, (∏ k ∈ insert a s, f k x) - ∏ k ∈ insert a s, c k =
        f a x * ((∏ k ∈ s, f k x) - ∏ k ∈ s, c k) + (f a x - c a) * ∏ k ∈ s, c k := fun x ↦ by
      rw [Finset.prod_insert ha, Finset.prod_insert ha]; ring
    simp_rw [hprod_eq]
    have h1 : (fun x ↦ f a x * ((∏ k ∈ s, f k x) - ∏ k ∈ s, c k)) =O[l] g := by
      simpa using ((hlim a (Finset.mem_insert_self a s)).isBigO_one ℝ).mul
        (ih (fun k hk ↦ hlim k (Finset.mem_insert_of_mem hk))
          (fun k hk ↦ hO k (Finset.mem_insert_of_mem hk)))
    have h2 : (fun x ↦ (f a x - c a) * ∏ k ∈ s, c k) =O[l] g := by
      simpa [mul_comm] using (hO a (Finset.mem_insert_self a s)).const_mul_left (∏ k ∈ s, c k)
    exact h1.add h2

/-- Determinant perturbation bound: if `A x → A₀` and every entry satisfies
`A x i j - A₀ i j = O(g x)`, then `(A x).det - A₀.det = O(g x)`. -/
theorem isBigO_det_sub_of_entrywise {l : Filter α} {A : α → Matrix ι ι 𝕜} {A₀ : Matrix ι ι 𝕜}
    {g : α → ℝ} (hA : Tendsto A l (𝓝 A₀))
    (hO : ∀ i j : ι, (fun x ↦ A x i j - A₀ i j) =O[l] g) :
    (fun x ↦ (A x).det - A₀.det) =O[l] g := by
  have hentry := tendsto_matrix_iff.mp hA
  have hdiff : ∀ x, (A x).det - A₀.det =
      ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : 𝕜) *
        ((∏ i : ι, A x (σ i) i) - ∏ i : ι, A₀ (σ i) i) := fun x ↦ by
    rw [Matrix.det_apply', Matrix.det_apply', ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun σ _ ↦ by ring
  simp_rw [hdiff]
  exact isBigO_fun_sum Finset.univ fun σ _ ↦
    (isBigO_finset_prod_sub Finset.univ (fun i _ ↦ hentry (σ i) i)
      (fun i _ ↦ hO (σ i) i)).const_mul_left _

private lemma eventually_inv_sub_eq {l : Filter α} {A : α → Matrix ι ι 𝕜} {A₀ : Matrix ι ι 𝕜}
    (hA : Tendsto A l (𝓝 A₀)) (hA₀ : IsUnit A₀.det) (i j : ι) :
    (fun x ↦ (A x)⁻¹ i j - A₀⁻¹ i j) =ᶠ[l]
      fun x ↦ -(∑ a : ι, ∑ b : ι, (A x)⁻¹ i a * (A x a b - A₀ a b) * A₀⁻¹ b j) := by
  filter_upwards [eventually_isUnit_det_of_tendsto hA hA₀] with x hx
  have hmat : (A x)⁻¹ - A₀⁻¹ = -((A x)⁻¹ * (A x - A₀) * A₀⁻¹) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul _ hx, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA₀, Matrix.mul_one, neg_sub]
  have hij := congrFun (congrFun hmat i) j
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Finset.sum_mul] at hij
  rw [hij]; congr 1; rw [Finset.sum_comm]

/-- Inverse perturbation `IsBigO` bound: if `A x → A₀` (`IsUnit A₀.det`) and
`A x i j - A₀ i j = O(g x)` entrywise, then `(A x)⁻¹ i j - A₀⁻¹ i j = O(g x)` entrywise. -/
theorem isBigO_inv_sub_of_entrywise {l : Filter α} {A : α → Matrix ι ι 𝕜} {A₀ : Matrix ι ι 𝕜}
    {g : α → ℝ} (hA : Tendsto A l (𝓝 A₀)) (hA₀ : IsUnit A₀.det)
    (hO : ∀ i j : ι, (fun x ↦ A x i j - A₀ i j) =O[l] g) (i j : ι) :
    (fun x ↦ (A x)⁻¹ i j - A₀⁻¹ i j) =O[l] g := by
  have hinv_lim := tendsto_inv_of_tendsto hA hA₀
  refine (Asymptotics.IsBigO.neg_left ?_).congr'
    (eventually_inv_sub_eq hA hA₀ i j).symm EventuallyEq.rfl
  refine isBigO_fun_sum Finset.univ fun a _ ↦ isBigO_fun_sum Finset.univ fun b _ ↦ ?_
  have hprod : (fun x ↦ (A x)⁻¹ i a * (A x a b - A₀ a b)) =O[l] g := by
    simpa using ((tendsto_matrix_iff.mp hinv_lim i a).isBigO_one ℝ).mul (hO a b)
  simpa [mul_comm] using hprod.const_mul_left (A₀⁻¹ b j)

/-- Inverse perturbation `IsLittleO` bound: if `A x → A₀` (`IsUnit A₀.det`) and
`A x i j - A₀ i j = o(g x)` entrywise, then `(A x)⁻¹ i j - A₀⁻¹ i j = o(g x)` entrywise. -/
theorem isLittleO_inv_sub_of_entrywise {l : Filter α} {A : α → Matrix ι ι 𝕜} {A₀ : Matrix ι ι 𝕜}
    {g : α → ℝ} (hA : Tendsto A l (𝓝 A₀)) (hA₀ : IsUnit A₀.det)
    (ho : ∀ i j : ι, (fun x ↦ A x i j - A₀ i j) =o[l] g) (i j : ι) :
    (fun x ↦ (A x)⁻¹ i j - A₀⁻¹ i j) =o[l] g := by
  have hinv_lim := tendsto_inv_of_tendsto hA hA₀
  refine (Asymptotics.IsLittleO.neg_left ?_).congr'
    (eventually_inv_sub_eq hA hA₀ i j).symm EventuallyEq.rfl
  refine isLittleO_fun_sum Finset.univ fun a _ ↦ isLittleO_fun_sum Finset.univ fun b _ ↦ ?_
  have hprod : (fun x ↦ (A x)⁻¹ i a * (A x a b - A₀ a b)) =o[l] g := by
    simpa using ((tendsto_matrix_iff.mp hinv_lim i a).isBigO_one ℝ).mul_isLittleO (ho a b)
  simpa [mul_comm] using hprod.const_mul_left (A₀⁻¹ b j)

end MatrixAnalysisHelpers

section PosDefAndLogHelpers

/-- Openness of real positive definiteness among symmetric matrices: if `V x → V₀` with
`V₀.PosDef` and eventually `(V x).IsSymm`, then eventually `(V x).PosDef`. -/
theorem eventually_posDef_of_tendsto {α ι : Type*} [Finite ι] {l : Filter α}
    {V : α → Matrix ι ι ℝ} {V₀ : Matrix ι ι ℝ}
    (hV₀ : V₀.PosDef) (hV : Tendsto V l (𝓝 V₀)) (hsymm : ∀ᶠ x in l, (V x).IsSymm) :
    ∀ᶠ x in l, (V x).PosDef := by
  let : Fintype ι := Fintype.ofFinite ι
  classical
  by_cases hι : IsEmpty ι
  · exact hsymm.mono fun _ hx ↦
      Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hx)
        fun v hv ↦ absurd (Subsingleton.elim v 0) hv
  · rw [not_isEmpty_iff] at hι
    let S : Set (ι → ℝ) := Metric.sphere (0 : ι → ℝ) 1
    have hq_cont : Continuous (fun v : ι → ℝ ↦ v ⬝ᵥ (V₀ *ᵥ v)) :=
      continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul
        (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j))
    obtain ⟨v₀, hv₀S, hv₀min⟩ := (isCompact_sphere (0 : ι → ℝ) 1).exists_isMinOn
      ⟨Pi.single (Classical.arbitrary ι) 1, by simp [Pi.norm_single]⟩ hq_cont.continuousOn
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
      have : ‖v₀‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using hv₀S
      simp [h0] at this
    set m : ℝ := v₀ ⬝ᵥ (V₀ *ᵥ v₀)
    have hm_pos : 0 < m := by simpa only [star_trivial] using hV₀.dotProduct_mulVec_pos hv₀_ne
    set N : ℝ := (Fintype.card ι : ℝ) ^ 2
    have hN_pos : 0 < N := pow_pos (Nat.cast_pos.mpr Fintype.card_pos) 2
    set ε : ℝ := m / (2 * N)
    have hε_pos : 0 < ε := div_pos hm_pos (by positivity)
    have hentry_close : ∀ᶠ x in l, ∀ i j : ι, |V x i j - V₀ i j| < ε := by
      rw [eventually_all]; intro i; rw [eventually_all]; intro j
      exact ((tendsto_matrix_iff.mp hV i j).eventually (Metric.ball_mem_nhds (V₀ i j) hε_pos)).mono
        fun _ hx ↦ by simpa [Metric.mem_ball, Real.dist_eq] using hx
    filter_upwards [hsymm, hentry_close] with x hxsym hxclose
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hxsym)
      fun v hv ↦ ?_
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : ι → ℝ := ‖v‖⁻¹ • v
    have huS : u ∈ S := by simp [S, u, norm_smul, inv_mul_cancel₀ hvn.ne']
    have hu_le : ∀ i : ι, |u i| ≤ 1 := fun i ↦ by
      have h2 : ‖u‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using huS
      simpa [Real.norm_eq_abs, h2] using norm_le_pi_norm u i
    have hdiff_le : |u ⬝ᵥ (V x *ᵥ u) - u ⬝ᵥ (V₀ *ᵥ u)| ≤ N * ε := by
      rw [show u ⬝ᵥ (V x *ᵥ u) - u ⬝ᵥ (V₀ *ᵥ u) =
          ∑ i : ι, ∑ j : ι, u i * (V x i j - V₀ i j) * u j by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring]
      calc |∑ i : ι, ∑ j : ι, u i * (V x i j - V₀ i j) * u j|
          ≤ ∑ i : ι, ∑ j : ι, |u i * (V x i j - V₀ i j) * u j| :=
            (Finset.abs_sum_le_sum_abs _ _).trans <|
              Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : ι, ∑ _j : ι, ε := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul, abs_mul]
            have h1 := mul_le_mul (hu_le i) (hxclose i j).le (abs_nonneg _) zero_le_one
            linarith [mul_le_mul h1 (hu_le j) (abs_nonneg _) (by positivity)]
        _ = N * ε := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]; ring
    have hu_pos : 0 < u ⬝ᵥ (V x *ᵥ u) := by
      have hge : m ≤ u ⬝ᵥ (V₀ *ᵥ u) := hv₀min huS
      have hNe : N * ε = m / 2 := by dsimp [ε]; field_simp [hN_pos.ne']
      linarith [(abs_le.mp hdiff_le).1]
    have hscale : v ⬝ᵥ (V x *ᵥ v) = ‖v‖ ^ 2 * (u ⬝ᵥ (V x *ᵥ u)) := by
      conv_lhs => rw [show v = ‖v‖ • u by simp [u, smul_smul, mul_inv_cancel₀ hvn.ne']]
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
    rw [star_trivial, hscale]; exact mul_pos (sq_pos_of_pos hvn) hu_pos

/-- Quantitative second-order bound for `Real.log (1 + t)` on `-1 / 2 ≤ t`:
`|Real.log (1 + t) - t| ≤ t ^ 2`. -/
theorem abs_log_one_add_sub_le {t : ℝ} (ht : -(1 / 2 : ℝ) ≤ t) :
    |Real.log (1 + t) - t| ≤ t ^ 2 := by
  have hupper : Real.log (1 + t) - t ≤ 0 := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + t)]
  have hlower : -(t ^ 2) ≤ Real.log (1 + t) - t := by
    let φ : ℝ → ℝ := fun x ↦ x ^ 2 + Real.log (1 + x) - x
    have hderiv : ∀ x : ℝ, -(1 / 2 : ℝ) ≤ x →
        HasDerivAt φ (x * (2 * x + 1) / (1 + x)) x := fun x hx ↦ by
      have hx1 : 0 < 1 + x := by linarith
      have hd1 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      have hd2 : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) (1 / (1 + x)) x := by
        simpa using ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).log hx1.ne'
      refine ((hd1.add hd2).sub (hasDerivAt_id x)).congr_deriv ?_
      field_simp [hx1.ne']; ring
    have hnn : 0 ≤ φ t := by
      have hco : ∀ a b : ℝ, -(1 / 2 : ℝ) ≤ a → ContinuousOn φ (Icc a b) := fun _ _ ha x hx ↦
        (hderiv x (by linarith [hx.1])).continuousAt.continuousWithinAt
      have hdo : ∀ a b : ℝ, -(1 / 2 : ℝ) ≤ a → DifferentiableOn ℝ φ (interior (Icc a b)) :=
        fun _ _ ha x hx ↦ by
          rw [interior_Icc] at hx
          exact (hderiv x (by linarith [hx.1])).differentiableAt.differentiableWithinAt
      rcases le_total 0 t with ht0 | ht0
      · have hmono : MonotoneOn φ (Icc 0 t) :=
          monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
            (hco 0 t (by norm_num)) (hdo 0 t (by norm_num)) (fun x hx ↦ by
              rw [interior_Icc] at hx; rw [(hderiv x (by linarith [hx.1])).deriv]
              exact div_nonneg (mul_nonneg hx.1.le (by linarith [hx.1])) (by linarith [hx.1]))
        simpa [φ] using hmono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
      · have hanti : AntitoneOn φ (Icc t 0) :=
          antitoneOn_of_deriv_nonpos (convex_Icc t 0) (hco t 0 ht) (hdo t 0 ht) (fun x hx ↦ by
            rw [interior_Icc] at hx; rw [(hderiv x (by linarith [hx.1])).deriv]
            exact div_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg hx.2.le (by linarith [hx.1])) (by linarith [hx.1]))
        simpa [φ] using hanti (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
    dsimp only [φ] at hnn; linarith
  exact abs_le.mpr ⟨hlower, hupper.trans (sq_nonneg t)⟩

/-- Quantitative first-order bound for `Real.log (1 + t)` on `|t| ≤ 1 / 2`:
`|Real.log (1 + t)| ≤ 2 * |t|`. -/
theorem abs_log_one_add_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.log (1 + t)| ≤ 2 * |t| := by
  have h2 := abs_log_one_add_sub_le (t := t) (by linarith [(abs_le.mp ht).1])
  have hsq : t ^ 2 ≤ |t| := by rw [← sq_abs]; nlinarith [abs_nonneg t]
  have htri : |Real.log (1 + t)| ≤ |Real.log (1 + t) - t| + |t| := by
    simpa [sub_add_cancel] using abs_add_le (Real.log (1 + t) - t) t
  linarith

private lemma isBigO_log_one_add_of_isBigO {α : Type*} {l : Filter α} {r g : α → ℝ}
    (hr_lim : Tendsto r l (𝓝 0)) (hrO : r =O[l] g) :
    (fun x ↦ Real.log (1 + r x)) =O[l] g :=
  (Asymptotics.IsBigO.of_bound 2 <|
    (eventually_abs_le_half_of_tendsto_zero hr_lim).mono fun _ hx ↦ by
      simpa [Real.norm_eq_abs] using abs_log_one_add_le hx).trans hrO

private lemma isBigO_log_one_add_sub_sq {α : Type*} {l : Filter α} {t : α → ℝ}
    (ht_lim : Tendsto t l (𝓝 0)) :
    (fun x ↦ Real.log (1 + t x) - t x) =O[l] fun x ↦ (t x) ^ 2 :=
  Asymptotics.IsBigO.of_bound 1 <|
    (eventually_abs_le_half_of_tendsto_zero ht_lim).mono fun _ hx ↦ by
      rw [one_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
      exact abs_log_one_add_sub_le (by linarith [(abs_le.mp hx).1])

/-- For every `α > 0`, `‖λ‖ ^ α = o((-Real.log ‖λ‖)⁻¹)` as `λ → 0` (`λ ≠ 0`). -/
theorem isLittleO_rpow_inv_log {α : ℝ} (hα : 0 < α) :
    (fun lam : ℂ ↦ ‖lam‖ ^ α) =o[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ (-Real.log ‖lam‖)⁻¹ := by
  have hzero : Tendsto (fun lam : ℂ ↦ ‖lam‖ ^ α * (-Real.log ‖lam‖)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have hinv_top : Tendsto (fun lam : ℂ ↦ ‖lam‖⁻¹) (𝓝[≠] (0 : ℂ)) atTop :=
      tendsto_inv_nhdsGT_zero.comp tendsto_norm_nhdsWithin_zero
    refine ((isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero.comp hinv_top).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    have hpos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
    rw [Function.comp_apply, Real.log_inv, Real.inv_rpow hpos.le, div_inv_eq_mul, mul_comm]
  rw [Asymptotics.isLittleO_iff_tendsto']
  · exact hzero.congr' (Eventually.of_forall fun _ ↦ (div_inv_eq_mul _ _).symm)
  · filter_upwards [tendsto_neg_log_norm_atTop.eventually_gt_atTop 0] with _ hpos h0
    exact absurd h0 (inv_ne_zero hpos.ne')

end PosDefAndLogHelpers

/-! ### 4. 2×2 block inverse asymptotic engine (`borderedMat`) -/

section BlockInverseAsymptotic

variable {α ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

private lemma isBigO_dotProduct_inv_mulVec {l : Filter α}
    {b c : α → (ι → 𝕜)} {D : α → Matrix ι ι 𝕜} {A₀ : Matrix ι ι 𝕜}
    (hD : Tendsto D l (𝓝 A₀)) (hA₀ : IsUnit A₀.det) :
    (fun x ↦ b x ⬝ᵥ ((D x)⁻¹ *ᵥ c x)) =O[l] fun x ↦ ‖b x‖ * ‖c x‖ := by
  have hinv_lim := tendsto_inv_of_tendsto hD hA₀
  have hsum : ∀ x, b x ⬝ᵥ ((D x)⁻¹ *ᵥ c x) = ∑ i : ι, ∑ j : ι, (D x)⁻¹ i j * (b x i * c x j) :=
    fun x ↦ by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hsum]
  refine isBigO_fun_sum Finset.univ fun i _ ↦ isBigO_fun_sum Finset.univ fun j _ ↦ ?_
  simpa using ((tendsto_matrix_iff.mp hinv_lim i j).isBigO_one ℝ).mul
    ((isBigO_apply_pi_norm b i).mul (isBigO_apply_pi_norm c j))

private lemma isBigO_inv_mulVec_apply {l : Filter α}
    {c : α → (ι → 𝕜)} {D : α → Matrix ι ι 𝕜} {A₀ : Matrix ι ι 𝕜}
    (hD : Tendsto D l (𝓝 A₀)) (hA₀ : IsUnit A₀.det) (i : ι) :
    (fun x ↦ ((D x)⁻¹ *ᵥ c x) i) =O[l] fun x ↦ ‖c x‖ := by
  have hinv_lim := tendsto_inv_of_tendsto hD hA₀
  change (fun x ↦ ∑ j : ι, (D x)⁻¹ i j * c x j) =O[l] fun x ↦ ‖c x‖
  refine isBigO_fun_sum Finset.univ fun j _ ↦ ?_
  simpa using ((tendsto_matrix_iff.mp hinv_lim i j).isBigO_one ℝ).mul (isBigO_apply_pi_norm c j)

private lemma isBigO_vecMul_inv_apply {l : Filter α}
    {b : α → (ι → 𝕜)} {D : α → Matrix ι ι 𝕜} {A₀ : Matrix ι ι 𝕜}
    (hD : Tendsto D l (𝓝 A₀)) (hA₀ : IsUnit A₀.det) (j : ι) :
    (fun x ↦ (b x ᵥ* (D x)⁻¹) j) =O[l] fun x ↦ ‖b x‖ := by
  have hinv_lim := tendsto_inv_of_tendsto hD hA₀
  have heq : ∀ x, (b x ᵥ* (D x)⁻¹) j = ∑ i : ι, (D x)⁻¹ i j * b x i := fun x ↦ by
    simp only [Matrix.vecMul, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  simp_rw [heq]
  refine isBigO_fun_sum Finset.univ fun i _ ↦ ?_
  simpa using ((tendsto_matrix_iff.mp hinv_lim i j).isBigO_one ℝ).mul (isBigO_apply_pi_norm b i)

private lemma schur_ratio_isBigO_and_tendsto {l : Filter α}
    {a₁₁ : α → 𝕜} {a₁₂ a₂₁ : α → (ι → 𝕜)} {a₂₂ : α → Matrix ι ι 𝕜} {A₀ : Matrix ι ι 𝕜}
    (ha₂₂ : Tendsto a₂₂ l (𝓝 A₀)) (hA₀ : IsUnit A₀.det)
    (hsmall : Tendsto (fun x ↦ ‖a₁₁ x‖⁻¹ * ‖a₁₂ x‖ * ‖a₂₁ x‖) l (𝓝 0)) :
    (fun x ↦ (a₁₂ x ⬝ᵥ ((a₂₂ x)⁻¹ *ᵥ a₂₁ x)) / a₁₁ x) =O[l]
        (fun x ↦ ‖a₁₁ x‖⁻¹ * ‖a₁₂ x‖ * ‖a₂₁ x‖) ∧
      Tendsto (fun x ↦ (a₁₂ x ⬝ᵥ ((a₂₂ x)⁻¹ *ᵥ a₂₁ x)) / a₁₁ x) l (𝓝 0) := by
  obtain ⟨C, hC⟩ := (isBigO_dotProduct_inv_mulVec (b := a₁₂) (c := a₂₁) ha₂₂ hA₀).bound
  have hO_div : (fun x ↦ (a₁₂ x ⬝ᵥ ((a₂₂ x)⁻¹ *ᵥ a₂₁ x)) / a₁₁ x) =O[l]
      fun x ↦ ‖a₁₁ x‖⁻¹ * ‖a₁₂ x‖ * ‖a₂₁ x‖ :=
    Asymptotics.IsBigO.of_bound C (hC.mono fun x hx ↦ by
      rw [norm_div, div_eq_inv_mul,
        Real.norm_of_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
          (norm_nonneg _)) (norm_nonneg _))]
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at hx
      have hmul := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr (norm_nonneg (a₁₁ x)))
      linarith)
  exact ⟨hO_div, hO_div.trans_tendsto hsmall⟩

/-- Eventual invertibility of a `2 × 2` block matrix `borderedMat (a₁₁ x) (a₁₂ x) (a₂₁ x) (a₂₂ x)`
when `a₂₂ x → A₀` (`IsUnit A₀.det`), `a₁₁ x ≠ 0` eventually, and
`‖a₁₁ x‖⁻¹ * ‖a₁₂ x‖ * ‖a₂₁ x‖ → 0`. -/
theorem eventually_isUnit_det_borderedMat {l : Filter α}
    {a₁₁ : α → 𝕜} {a₁₂ a₂₁ : α → (ι → 𝕜)} {a₂₂ : α → Matrix ι ι 𝕜} {A₀ : Matrix ι ι 𝕜}
    (ha₂₂ : Tendsto a₂₂ l (𝓝 A₀)) (hA₀ : IsUnit A₀.det)
    (ha₁₁ : ∀ᶠ x in l, a₁₁ x ≠ 0)
    (hsmall : Tendsto (fun x ↦ ‖a₁₁ x‖⁻¹ * ‖a₁₂ x‖ * ‖a₂₁ x‖) l (𝓝 0)) :
    ∀ᶠ x in l, IsUnit (borderedMat (a₁₁ x) (a₁₂ x) (a₂₁ x) (a₂₂ x)).det := by
  have hD := eventually_isUnit_det_of_tendsto ha₂₂ hA₀
  have hδ_lt : ∀ᶠ x in l, ‖(a₁₂ x ⬝ᵥ ((a₂₂ x)⁻¹ *ᵥ a₂₁ x)) / a₁₁ x‖ < 1 / 2 :=
    ((schur_ratio_isBigO_and_tendsto ha₂₂ hA₀ hsmall).2.eventually
      (Metric.ball_mem_nhds (0 : 𝕜) (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun _ hx ↦ by simpa [Metric.mem_ball, dist_zero_right] using hx
  filter_upwards [hD, ha₁₁, hδ_lt] with x hDx h11 hlt
  rw [det_borderedMat_eq _ _ _ _ hDx, IsUnit.mul_iff, and_iff_right hDx, isUnit_iff_ne_zero]
  intro hs0
  have hdiv : (a₁₂ x ⬝ᵥ ((a₂₂ x)⁻¹ *ᵥ a₂₁ x)) / a₁₁ x = 1 := by
    rw [div_eq_one_iff_eq h11]; exact (sub_eq_zero.mp hs0).symm
  rw [hdiv, norm_one] at hlt; linarith

private lemma eventually_inv_borderedMat_and_schur_inv {l : Filter α}
    {a₁₁ : α → 𝕜} {a₁₂ a₂₁ : α → (ι → 𝕜)} {a₂₂ : α → Matrix ι ι 𝕜} {A₀ : Matrix ι ι 𝕜}
    (ha₂₂ : Tendsto a₂₂ l (𝓝 A₀)) (hA₀ : IsUnit A₀.det)
    (ha₁₁ : ∀ᶠ x in l, a₁₁ x ≠ 0)
    (hsmall : Tendsto (fun x ↦ ‖a₁₁ x‖⁻¹ * ‖a₁₂ x‖ * ‖a₂₁ x‖) l (𝓝 0)) :
    let s : α → 𝕜 := fun x ↦ a₁₁ x - a₁₂ x ⬝ᵥ ((a₂₂ x)⁻¹ *ᵥ a₂₁ x)
    (∀ᶠ x in l,
      (borderedMat (a₁₁ x) (a₁₂ x) (a₂₁ x) (a₂₂ x))⁻¹ =
        Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ (s x)⁻¹)
          (-((s x)⁻¹ • Matrix.replicateRow (Fin 1) (a₁₂ x ᵥ* (a₂₂ x)⁻¹)))
          (-((s x)⁻¹ • Matrix.replicateCol (Fin 1) ((a₂₂ x)⁻¹ *ᵥ a₂₁ x)))
          ((a₂₂ x)⁻¹ + (s x)⁻¹ • Matrix.vecMulVec ((a₂₂ x)⁻¹ *ᵥ a₂₁ x) (a₁₂ x ᵥ* (a₂₂ x)⁻¹))) ∧
    ((fun x ↦ (s x)⁻¹ - (a₁₁ x)⁻¹) =O[l] fun x ↦ ‖a₁₁ x‖⁻¹ ^ 2 * ‖a₁₂ x‖ * ‖a₂₁ x‖) ∧
    ((fun x ↦ (s x)⁻¹) =O[l] fun x ↦ ‖a₁₁ x‖⁻¹) := by
  intro s
  have hD := eventually_isUnit_det_of_tendsto ha₂₂ hA₀
  obtain ⟨hδO, hδ_lim⟩ := schur_ratio_isBigO_and_tendsto ha₂₂ hA₀ hsmall
  have hδ_lt : ∀ᶠ x in l, ‖(a₁₂ x ⬝ᵥ ((a₂₂ x)⁻¹ *ᵥ a₂₁ x)) / a₁₁ x‖ ≤ 1 / 2 :=
    (hδ_lim.eventually (Metric.closedBall_mem_nhds (0 : 𝕜) (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun _ hx ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hs_ne : ∀ᶠ x in l, s x ≠ 0 ∧ (1 / 2 : ℝ) * ‖a₁₁ x‖ ≤ ‖s x‖ := by
    filter_upwards [ha₁₁, hδ_lt] with x h11 hlt
    have hs_eq : s x = a₁₁ x * (1 - (a₁₂ x ⬝ᵥ ((a₂₂ x)⁻¹ *ᵥ a₂₁ x)) / a₁₁ x) := by
      dsimp only [s]; field_simp [h11]
    have h1m : (1 / 2 : ℝ) ≤ ‖1 - (a₁₂ x ⬝ᵥ ((a₂₂ x)⁻¹ *ᵥ a₂₁ x)) / a₁₁ x‖ := by
      have := norm_sub_norm_le (1 : 𝕜) ((a₁₂ x ⬝ᵥ ((a₂₂ x)⁻¹ *ᵥ a₂₁ x)) / a₁₁ x)
      rw [norm_one] at this; linarith
    have hnorm : (1 / 2 : ℝ) * ‖a₁₁ x‖ ≤ ‖s x‖ := by
      rw [hs_eq, norm_mul]
      exact (mul_le_mul_of_nonneg_right h1m (norm_nonneg _)).trans_eq (mul_comm _ _)
    exact ⟨norm_pos_iff.mp (lt_of_lt_of_le (mul_pos (by norm_num) (norm_pos_iff.mpr h11)) hnorm),
      hnorm⟩
  have hinv := (hD.and hs_ne).mono fun _ ⟨hDx, hxs⟩ ↦ inv_borderedMat_eq _ _ _ _ hDx hxs.1
  have hsinv_O : (fun x ↦ (s x)⁻¹) =O[l] fun x ↦ ‖a₁₁ x‖⁻¹ := by
    refine Asymptotics.IsBigO.of_bound 2 ?_
    filter_upwards [ha₁₁, hs_ne] with x h11 hxs
    rw [norm_inv, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    have h11_pos : 0 < ‖a₁₁ x‖ := norm_pos_iff.mpr h11
    have hinv_le := inv_anti₀ (by positivity : (0 : ℝ) < (1 / 2) * ‖a₁₁ x‖) hxs.2
    rw [mul_inv, show ((1 / 2 : ℝ))⁻¹ = 2 by norm_num] at hinv_le
    exact hinv_le
  have hdiff_O : (fun x ↦ (s x)⁻¹ - (a₁₁ x)⁻¹) =O[l] fun x ↦ ‖a₁₁ x‖⁻¹ ^ 2 * ‖a₁₂ x‖ * ‖a₂₁ x‖ := by
    have heq : (fun x ↦ (s x)⁻¹ - (a₁₁ x)⁻¹) =ᶠ[l]
        fun x ↦ (s x)⁻¹ * ((a₁₂ x ⬝ᵥ ((a₂₂ x)⁻¹ *ᵥ a₂₁ x)) / a₁₁ x) := by
      filter_upwards [ha₁₁, hs_ne] with x h11 hxs
      have hs0 : s x ≠ 0 := hxs.1
      dsimp only [s] at hs0 ⊢; field_simp [h11, hs0]; ring
    exact (hsinv_O.mul hδO).congr' heq.symm (Eventually.of_forall fun _ ↦ by ring)
  exact ⟨hinv, hdiff_O, hsinv_O⟩

/-- Asymptotic error bound for the `(1, 1)` entry of `(borderedMat a₁₁ a₁₂ a₂₁ a₂₂)⁻¹`. -/
theorem isBigO_inv_borderedMat₁₁_sub {l : Filter α}
    {a₁₁ : α → 𝕜} {a₁₂ a₂₁ : α → (ι → 𝕜)} {a₂₂ : α → Matrix ι ι 𝕜} {A₀ : Matrix ι ι 𝕜}
    (ha₂₂ : Tendsto a₂₂ l (𝓝 A₀)) (hA₀ : IsUnit A₀.det) (ha₁₁ : ∀ᶠ x in l, a₁₁ x ≠ 0)
    (hsmall : Tendsto (fun x ↦ ‖a₁₁ x‖⁻¹ * ‖a₁₂ x‖ * ‖a₂₁ x‖) l (𝓝 0)) :
    (fun x ↦ (borderedMat (a₁₁ x) (a₁₂ x) (a₂₁ x) (a₂₂ x))⁻¹ (Sum.inl 0) (Sum.inl 0) -
        (a₁₁ x)⁻¹) =O[l] fun x ↦ ‖a₁₁ x‖⁻¹ ^ 2 * ‖a₁₂ x‖ * ‖a₂₁ x‖ := by
  obtain ⟨hinv, hdiff, _⟩ := eventually_inv_borderedMat_and_schur_inv ha₂₂ hA₀ ha₁₁ hsmall
  exact hdiff.congr' (hinv.mono fun _ hx ↦ by dsimp only; rw [hx]; simp) EventuallyEq.rfl

/-- Asymptotic error bound for the `(1, 2)` row block of `(borderedMat a₁₁ a₁₂ a₂₁ a₂₂)⁻¹`. -/
theorem isBigO_inv_borderedMat₁₂_sub {l : Filter α}
    {a₁₁ : α → 𝕜} {a₁₂ a₂₁ : α → (ι → 𝕜)} {a₂₂ : α → Matrix ι ι 𝕜} {A₀ : Matrix ι ι 𝕜}
    (ha₂₂ : Tendsto a₂₂ l (𝓝 A₀)) (hA₀ : IsUnit A₀.det) (ha₁₁ : ∀ᶠ x in l, a₁₁ x ≠ 0)
    (hsmall : Tendsto (fun x ↦ ‖a₁₁ x‖⁻¹ * ‖a₁₂ x‖ * ‖a₂₁ x‖) l (𝓝 0)) (j : ι) :
    (fun x ↦ (borderedMat (a₁₁ x) (a₁₂ x) (a₂₁ x) (a₂₂ x))⁻¹ (Sum.inl 0) (Sum.inr j) +
        (a₁₁ x)⁻¹ * (a₁₂ x ᵥ* (a₂₂ x)⁻¹) j) =O[l]
      fun x ↦ ‖a₁₁ x‖⁻¹ ^ 2 * ‖a₁₂ x‖ ^ 2 * ‖a₂₁ x‖ := by
  obtain ⟨hinv, hdiff, _⟩ := eventually_inv_borderedMat_and_schur_inv ha₂₂ hA₀ ha₁₁ hsmall
  refine (hdiff.neg_left.mul (isBigO_vecMul_inv_apply (b := a₁₂) ha₂₂ hA₀ j)).congr'
    (hinv.mono fun _ hx ↦ by dsimp only; rw [hx]; simp [smul_eq_mul]; ring)
    (Eventually.of_forall fun _ ↦ by ring)

/-- Asymptotic error bound for the `(2, 1)` column block of `(borderedMat a₁₁ a₁₂ a₂₁ a₂₂)⁻¹`. -/
theorem isBigO_inv_borderedMat₂₁_sub {l : Filter α}
    {a₁₁ : α → 𝕜} {a₁₂ a₂₁ : α → (ι → 𝕜)} {a₂₂ : α → Matrix ι ι 𝕜} {A₀ : Matrix ι ι 𝕜}
    (ha₂₂ : Tendsto a₂₂ l (𝓝 A₀)) (hA₀ : IsUnit A₀.det) (ha₁₁ : ∀ᶠ x in l, a₁₁ x ≠ 0)
    (hsmall : Tendsto (fun x ↦ ‖a₁₁ x‖⁻¹ * ‖a₁₂ x‖ * ‖a₂₁ x‖) l (𝓝 0)) (i : ι) :
    (fun x ↦ (borderedMat (a₁₁ x) (a₁₂ x) (a₂₁ x) (a₂₂ x))⁻¹ (Sum.inr i) (Sum.inl 0) +
        (a₁₁ x)⁻¹ * ((a₂₂ x)⁻¹ *ᵥ a₂₁ x) i) =O[l]
      fun x ↦ ‖a₁₁ x‖⁻¹ ^ 2 * ‖a₁₂ x‖ * ‖a₂₁ x‖ ^ 2 := by
  obtain ⟨hinv, hdiff, _⟩ := eventually_inv_borderedMat_and_schur_inv ha₂₂ hA₀ ha₁₁ hsmall
  refine (hdiff.neg_left.mul (isBigO_inv_mulVec_apply (c := a₂₁) ha₂₂ hA₀ i)).congr'
    (hinv.mono fun _ hx ↦ by dsimp only; rw [hx]; simp [smul_eq_mul]; ring)
    (Eventually.of_forall fun _ ↦ by ring)

/-- Asymptotic error bound for the `(2, 2)` block of `(borderedMat a₁₁ a₁₂ a₂₁ a₂₂)⁻¹`. -/
theorem isBigO_inv_borderedMat₂₂_sub {l : Filter α}
    {a₁₁ : α → 𝕜} {a₁₂ a₂₁ : α → (ι → 𝕜)} {a₂₂ : α → Matrix ι ι 𝕜} {A₀ : Matrix ι ι 𝕜}
    (ha₂₂ : Tendsto a₂₂ l (𝓝 A₀)) (hA₀ : IsUnit A₀.det) (ha₁₁ : ∀ᶠ x in l, a₁₁ x ≠ 0)
    (hsmall : Tendsto (fun x ↦ ‖a₁₁ x‖⁻¹ * ‖a₁₂ x‖ * ‖a₂₁ x‖) l (𝓝 0)) (i j : ι) :
    (fun x ↦ (borderedMat (a₁₁ x) (a₁₂ x) (a₂₁ x) (a₂₂ x))⁻¹ (Sum.inr i) (Sum.inr j) -
        (a₂₂ x)⁻¹ i j) =O[l] fun x ↦ ‖a₁₁ x‖⁻¹ * ‖a₁₂ x‖ * ‖a₂₁ x‖ := by
  obtain ⟨hinv, _, hsinv⟩ := eventually_inv_borderedMat_and_schur_inv ha₂₂ hA₀ ha₁₁ hsmall
  refine ((hsinv.mul (isBigO_inv_mulVec_apply (c := a₂₁) ha₂₂ hA₀ i)).mul
    (isBigO_vecMul_inv_apply (b := a₁₂) ha₂₂ hA₀ j)).congr'
    (hinv.mono fun _ hx ↦ by dsimp only; rw [hx]; simp [Matrix.vecMulVec_apply, smul_eq_mul]; ring)
    (Eventually.of_forall fun _ ↦ by ring)

end BlockInverseAsymptotic

/-! ### 5. Bordered Siegel asymptotics: logarithmic blowup (Nodal & Cusp II) -/

section BorderedSiegelLogBlowup

private lemma log_blowup_scale_equiv {L : ℂ → ℝ}
    (hL : (fun lam : ℂ ↦ L lam - (-Real.log ‖lam‖) / Real.pi) =O[𝓝[≠] (0 : ℂ)] fun _ ↦ (1 : ℝ)) :
    Tendsto L (𝓝[≠] (0 : ℂ)) atTop ∧
    Tendsto (fun lam : ℂ ↦ L lam / ((-Real.log ‖lam‖) / Real.pi)) (𝓝[≠] (0 : ℂ)) (𝓝 1) ∧
    ((fun lam : ℂ ↦ (-Real.log ‖lam‖)⁻¹) =O[𝓝[≠] (0 : ℂ)] fun lam ↦ (L lam)⁻¹) ∧
    ((fun lam : ℂ ↦ (L lam)⁻¹) =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ (-Real.log ‖lam‖)⁻¹) := by
  have hmlog_top := tendsto_neg_log_norm_atTop
  have hL_top : Tendsto L (𝓝[≠] (0 : ℂ)) atTop := by
    obtain ⟨C, hC⟩ := hL.bound
    refine tendsto_atTop_mono' _ (hC.mono fun _ hlam ↦ ?_)
      ((hmlog_top.atTop_div_const Real.pi_pos).atTop_add (tendsto_const_nhds (x := -C)))
    simp only [Real.norm_eq_abs, norm_one, mul_one] at hlam; linarith [(abs_le.mp hlam).1]
  have hL_ratio : Tendsto (fun lam : ℂ ↦ L lam / ((-Real.log ‖lam‖) / Real.pi))
      (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    have hzero : Tendsto (fun lam : ℂ ↦ (L lam - (-Real.log ‖lam‖) / Real.pi) /
        ((-Real.log ‖lam‖) / Real.pi)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      have hdiv :=
        hL.mul (Asymptotics.isBigO_refl (fun lam : ℂ ↦ ((-Real.log ‖lam‖) / Real.pi)⁻¹) _)
      have hinv0 : Tendsto (fun lam : ℂ ↦ ((-Real.log ‖lam‖) / Real.pi)⁻¹) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (hmlog_top.atTop_div_const Real.pi_pos)
      simpa [div_eq_mul_inv] using hdiv.trans_tendsto (by simpa using hinv0)
    have hadd : Tendsto (fun lam : ℂ ↦ (L lam - (-Real.log ‖lam‖) / Real.pi) /
        ((-Real.log ‖lam‖) / Real.pi) + 1) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
      simpa using hzero.add_const (1 : ℝ)
    refine hadd.congr' ?_
    filter_upwards [hmlog_top.eventually_gt_atTop 0] with lam hpos
    have hlog_ne : Real.log ‖lam‖ ≠ 0 := by linarith
    field_simp [hpos.ne', hlog_ne, Real.pi_pos.ne']; ring
  have hrat_mem := hL_ratio.eventually
    (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))
  have hinv_le1 : (fun lam : ℂ ↦ (-Real.log ‖lam‖)⁻¹) =O[𝓝[≠] (0 : ℂ)] fun lam ↦ (L lam)⁻¹ := by
    refine Asymptotics.IsBigO.of_bound (2 / Real.pi) ?_
    filter_upwards [hrat_mem, hmlog_top.eventually_gt_atTop 0] with lam hrat hpos
    have hLpos : 0 < L lam := by
      have h1 := (lt_div_iff₀ (div_pos hpos Real.pi_pos)).mp hrat.1
      linarith [div_pos hpos Real.pi_pos]
    have hLle := ((div_lt_iff₀ (div_pos hpos Real.pi_pos)).mp hrat.2).le
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      Real.norm_of_nonneg (inv_nonneg.mpr hLpos.le),
      show (-Real.log ‖lam‖)⁻¹ = (2 / Real.pi) * (2 * ((-Real.log ‖lam‖) / Real.pi))⁻¹ by
        field_simp [Real.pi_pos.ne', hpos.ne']]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hLpos hLle) (by positivity)
  have hinv_le2 : (fun lam : ℂ ↦ (L lam)⁻¹) =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ (-Real.log ‖lam‖)⁻¹ := by
    refine Asymptotics.IsBigO.of_bound (2 * Real.pi) ?_
    filter_upwards [hrat_mem, hmlog_top.eventually_gt_atTop 0] with lam hrat hpos
    have hLge := ((lt_div_iff₀ (div_pos hpos Real.pi_pos)).mp hrat.1).le
    have hLpos : 0 < L lam := lt_of_lt_of_le (by positivity) hLge
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      Real.norm_of_nonneg (inv_nonneg.mpr hLpos.le)]
    have h1 := inv_anti₀ (by positivity : (0 : ℝ) < (1 / 2) * ((-Real.log ‖lam‖) / Real.pi)) hLge
    have h2 : ((1 / 2 : ℝ) * ((-Real.log ‖lam‖) / Real.pi))⁻¹ =
        (2 * Real.pi) * (-Real.log ‖lam‖)⁻¹ := by field_simp [Real.pi_pos.ne', hpos.ne']
    linarith
  exact ⟨hL_top, hL_ratio, hinv_le1, hinv_le2⟩

/-- Eventual positive definiteness of `Matrix.borderedSymm (L x) (u x) (V x)` when `V x → V₀`
(`V₀.PosDef`), `u x → u₀`, and `L x → +∞`. -/
theorem eventually_posDef_borderedSymm_of_tendsto_atTop {α ι : Type*} [Finite ι] {l : Filter α}
    {L : α → ℝ} {u : α → (ι → ℝ)} {V : α → Matrix ι ι ℝ} {u₀ : ι → ℝ} {V₀ : Matrix ι ι ℝ}
    (hV₀ : V₀.PosDef) (hV : Tendsto V l (𝓝 V₀)) (hsymm : ∀ᶠ x in l, (V x).IsSymm)
    (hu : Tendsto u l (𝓝 u₀)) (hL : Tendsto L l atTop) :
    ∀ᶠ x in l, (Matrix.borderedSymm (L x) (u x) (V x)).PosDef := by
  let : Fintype ι := Fintype.ofFinite ι
  classical
  have hVpd := eventually_posDef_of_tendsto hV₀ hV hsymm
  have hq_lim := tendsto_dotProduct_inv_mulVec hV (isUnit_iff_ne_zero.mpr hV₀.det_pos.ne') hu
  filter_upwards [hVpd, hsymm, (hL.atTop_add hq_lim.neg).eventually_gt_atTop 0] with
    x hxpd hxsym hxs
  exact (Matrix.posDef_borderedSymm_iff (L x) (u x) hxsym).mpr ⟨hxpd, hxs⟩

variable {α ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Determinant asymptotic for a logarithmic-blowup bordered Siegel matrix:
`det (borderedSymm (L x) (u x) (V x)) = L x * det V₀ + O(1)`. -/
theorem isBigO_det_borderedSymm_sub_of_log_blowup {l : Filter α}
    {L : α → ℝ} {u : α → (ι → ℝ)} {V : α → Matrix ι ι ℝ} {u₀ : ι → ℝ} {V₀ : Matrix ι ι ℝ}
    (hV₀ : V₀.PosDef) (hV : Tendsto V l (𝓝 V₀))
    (hVO : ∀ i j : ι, (fun x ↦ V x i j - V₀ i j) =O[l] fun x ↦ (L x)⁻¹)
    (hu : Tendsto u l (𝓝 u₀)) (hL : Tendsto L l atTop) :
    (fun x ↦ (Matrix.borderedSymm (L x) (u x) (V x)).det - L x * V₀.det) =O[l]
      fun _ ↦ (1 : ℝ) := by
  have hVunit0 : IsUnit V₀.det := isUnit_iff_ne_zero.mpr hV₀.det_pos.ne'
  have hVunit := eventually_isUnit_det_of_tendsto hV hVunit0
  have hLdetO : (fun x ↦ L x * ((V x).det - V₀.det)) =O[l] fun _ ↦ (1 : ℝ) :=
    ((Asymptotics.isBigO_refl L l).mul (isBigO_det_sub_of_entrywise hV hVO)).congr'
      EventuallyEq.rfl ((hL.eventually_gt_atTop 0).mono fun _ hx ↦ mul_inv_cancel₀ hx.ne')
  have hq_lim := (tendsto_det_of_tendsto hV).mul (tendsto_dotProduct_inv_mulVec hV hVunit0 hu)
  refine (hLdetO.sub (hq_lim.isBigO_one ℝ)).congr' ?_ EventuallyEq.rfl
  filter_upwards [hVunit] with _ hx
  rw [Matrix.det_borderedSymm_eq _ _ _ hx]; ring

/-- **Logarithmic determinant asymptotic (Nodal & Cusp II branches of Theorem 1.5)**:
`Real.log (det M(λ))⁻¹ = -Real.log (-Real.log ‖λ‖) + Real.log (π / det V₀) + O((log ‖λ‖)⁻¹)`. -/
theorem isBigO_log_inv_det_borderedSymm_log_blowup
    {L : ℂ → ℝ} {u : ℂ → (ι → ℝ)} {V : ℂ → Matrix ι ι ℝ} {u₀ : ι → ℝ} {V₀ : Matrix ι ι ℝ}
    (hV₀ : V₀.PosDef) (hV : Tendsto V (𝓝[≠] (0 : ℂ)) (𝓝 V₀))
    (hVO : ∀ i j : ι, (fun lam : ℂ ↦ V lam i j - V₀ i j) =O[𝓝[≠] (0 : ℂ)]
      fun lam : ℂ ↦ (-Real.log ‖lam‖)⁻¹)
    (hu : Tendsto u (𝓝[≠] (0 : ℂ)) (𝓝 u₀))
    (hL : (fun lam : ℂ ↦ L lam - (-Real.log ‖lam‖) / Real.pi) =O[𝓝[≠] (0 : ℂ)] fun _ ↦ (1 : ℝ)) :
    (fun lam : ℂ ↦ Real.log ((Matrix.borderedSymm (L lam) (u lam) (V lam)).det)⁻¹ -
        (-Real.log (-Real.log ‖lam‖) + Real.log (Real.pi / V₀.det))) =O[𝓝[≠] (0 : ℂ)]
      fun lam : ℂ ↦ (Real.log ‖lam‖)⁻¹ := by
  have hmlog_top := tendsto_neg_log_norm_atTop
  obtain ⟨hL_top, _, hinv_le1, _⟩ := log_blowup_scale_equiv hL
  have hdet_O := isBigO_det_borderedSymm_sub_of_log_blowup hV₀ hV
    (fun i j ↦ (hVO i j).trans hinv_le1) hu hL_top
  let D : ℂ → ℝ := fun lam ↦ ((-Real.log ‖lam‖) / Real.pi) * V₀.det
  let r : ℂ → ℝ := fun lam ↦ ((Matrix.borderedSymm (L lam) (u lam) (V lam)).det - D lam) / D lam
  have hnum_O : (fun lam : ℂ ↦ (Matrix.borderedSymm (L lam) (u lam) (V lam)).det - D lam)
      =O[𝓝[≠] (0 : ℂ)] fun _ ↦ (1 : ℝ) :=
    (hdet_O.add (hL.const_mul_left V₀.det)).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only [D]; ring) EventuallyEq.rfl
  have hr_O : r =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ (Real.log ‖lam‖)⁻¹ := by
    have hD_inv : (fun lam : ℂ ↦ (D lam)⁻¹) =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ (Real.log ‖lam‖)⁻¹ := by
      refine Asymptotics.IsBigO.of_bound (Real.pi / V₀.det) ?_
      filter_upwards [hmlog_top.eventually_gt_atTop 0] with lam hpos
      have hDpos : 0 < D lam := mul_pos (div_pos hpos Real.pi_pos) hV₀.det_pos
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hDpos.le), Real.norm_eq_abs, abs_inv,
        abs_of_neg (by linarith : Real.log ‖lam‖ < 0),
        show (D lam)⁻¹ = (Real.pi / V₀.det) * (-Real.log ‖lam‖)⁻¹ by
          dsimp only [D]; field_simp [hpos.ne', Real.pi_pos.ne', hV₀.det_pos.ne']]
    simpa [r, div_eq_mul_inv] using hnum_O.mul hD_inv
  have hr_lim : Tendsto r (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
    hr_O.trans_tendsto (by simpa using (tendsto_inv_atTop_zero.comp hmlog_top).neg)
  refine (isBigO_log_one_add_of_isBigO hr_lim hr_O).neg_left.congr' ?_ EventuallyEq.rfl
  filter_upwards [hmlog_top.eventually_gt_atTop 0,
    eventually_abs_le_half_of_tendsto_zero hr_lim] with lam hpos hlam
  have hDpos : 0 < D lam := mul_pos (div_pos hpos Real.pi_pos) hV₀.det_pos
  have h1r_pos : 0 < 1 + r lam := by linarith [(abs_le.mp hlam).1]
  have hdet_eq : (Matrix.borderedSymm (L lam) (u lam) (V lam)).det = D lam * (1 + r lam) := by
    dsimp only [r]; field_simp [hDpos.ne']; ring
  rw [hdet_eq, Real.log_inv, Real.log_mul hDpos.ne' h1r_pos.ne']
  dsimp only [D]
  rw [Real.log_mul (div_pos hpos Real.pi_pos).ne' hV₀.det_pos.ne',
    Real.log_div hpos.ne' Real.pi_pos.ne', Real.log_div Real.pi_pos.ne' hV₀.det_pos.ne']; ring

/-- **Quadratic-form asymptotic for logarithmic-blowup bordered Siegel matrices**:
`Re (W xᴴ (M x)⁻¹ W x) - Re (w_limᴴ V₀⁻¹ w_lim)` equals
`(L x)⁻¹ * ‖w₀_lim - ∑ (V₀⁻¹ u₀)_i w_lim_i‖² + o((L x)⁻¹)`. -/
theorem isLittleO_inv_borderedSymm_quadForm_log_blowup {l : Filter α}
    {L : α → ℝ} {u : α → (ι → ℝ)} {V : α → Matrix ι ι ℝ} {u₀ : ι → ℝ} {V₀ : Matrix ι ι ℝ}
    {w₀ : α → ℂ} {w : α → (ι → ℂ)} {w₀_lim : ℂ} {w_lim : ι → ℂ}
    (hV₀ : V₀.PosDef) (hsymm : ∀ᶠ x in l, (V x).IsSymm)
    (hVo : ∀ i j : ι, (fun x ↦ V x i j - V₀ i j) =o[l] fun x ↦ (L x)⁻¹)
    (hu : Tendsto u l (𝓝 u₀)) (hL : Tendsto L l atTop) (hw₀ : Tendsto w₀ l (𝓝 w₀_lim))
    (hwo : ∀ i : ι, (fun x ↦ w x i - w_lim i) =o[l] fun x ↦ (L x)⁻¹) :
    (fun x ↦
      let W : Fin 1 ⊕ ι → ℂ := Sum.elim (fun _ : Fin 1 ↦ w₀ x) (w x)
      ((star W) ⬝ᵥ ((Matrix.borderedSymm (L x) (u x) (V x))⁻¹.map Complex.ofReal *ᵥ W)).re -
        ((star w_lim) ⬝ᵥ (V₀⁻¹.map Complex.ofReal *ᵥ w_lim)).re -
        (L x)⁻¹ * ‖w₀_lim - ∑ i : ι, (((V₀⁻¹ *ᵥ u₀) i : ℂ) * w_lim i)‖ ^ 2) =o[l]
      fun x ↦ (L x)⁻¹ := by
  have hLinv0 : Tendsto (fun x ↦ (L x)⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp hL
  have hV : Tendsto V l (𝓝 V₀) := tendsto_matrix_iff.mpr fun i j ↦ by
    simpa using ((hVo i j).trans_tendsto hLinv0).add_const (V₀ i j)
  have hw : Tendsto w l (𝓝 w_lim) := tendsto_pi_nhds.mpr fun i ↦ by
    simpa using ((hwo i).trans_tendsto hLinv0).add_const (w_lim i)
  have hVpd := eventually_posDef_of_tendsto hV₀ hV hsymm
  have hVunit : IsUnit V₀.det := isUnit_iff_ne_zero.mpr hV₀.det_pos.ne'
  have hVinv := tendsto_inv_of_tendsto hV hVunit
  have hVinv_o := fun i j ↦ isLittleO_inv_sub_of_entrywise hV hVunit hVo i j
  have hterm1 : (fun x ↦
      ((star (w x)) ⬝ᵥ ((V x)⁻¹.map Complex.ofReal *ᵥ w x)).re -
        ((star w_lim) ⬝ᵥ (V₀⁻¹.map Complex.ofReal *ᵥ w_lim)).re) =o[l] fun x ↦ (L x)⁻¹ := by
    simp_rw [re_star_dotProduct_ofReal_eq_sum, ← Finset.sum_sub_distrib]
    refine isLittleO_fun_sum Finset.univ fun i _ ↦ isLittleO_fun_sum Finset.univ fun j _ ↦ ?_
    have hcij_o : (fun x ↦ (conj (w x i) * w x j).re - (conj (w_lim i) * w_lim j).re) =o[l]
        fun x ↦ (L x)⁻¹ := by
      have hconj_o : (fun x ↦ conj (w x i) - conj (w_lim i)) =o[l] fun x ↦ (L x)⁻¹ :=
        Asymptotics.isLittleO_iff.mpr fun c hc ↦
          (Asymptotics.isLittleO_iff.mp (hwo i) hc).mono fun _ hx ↦ by
            simpa [← map_sub, Complex.norm_conj] using hx
      have hwi_bdd : (fun x ↦ conj (w x i)) =O[l] fun _ ↦ (1 : ℝ) :=
        (Complex.conjCLE.continuous.tendsto _ |>.comp (tendsto_pi_nhds.mp hw i)).isBigO_one ℝ
      have hmul1 : (fun x ↦ conj (w x i) * (w x j - w_lim j)) =o[l] fun x ↦ (L x)⁻¹ := by
        simpa using hwi_bdd.mul_isLittleO (hwo j)
      have hmul_o : (fun x ↦ conj (w x i) * w x j - conj (w_lim i) * w_lim j) =o[l]
          fun x ↦ (L x)⁻¹ :=
        (hmul1.add (hconj_o.const_mul_left (w_lim j))).congr'
          (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
      refine Asymptotics.isLittleO_iff.mpr fun c hc ↦
        (Asymptotics.isLittleO_iff.mp hmul_o hc).mono fun x hx ↦ ?_
      exact (by rw [← Complex.sub_re, Real.norm_eq_abs]; exact Complex.abs_re_le_norm _ :
        ‖(conj (w x i) * w x j).re - (conj (w_lim i) * w_lim j).re‖ ≤
          ‖conj (w x i) * w x j - conj (w_lim i) * w_lim j‖).trans hx
    have h1 : (fun x ↦ (V x)⁻¹ i j * ((conj (w x i) * w x j).re -
        (conj (w_lim i) * w_lim j).re)) =o[l] fun x ↦ (L x)⁻¹ := by
      simpa using ((tendsto_matrix_iff.mp hVinv i j).isBigO_one ℝ).mul_isLittleO hcij_o
    exact (h1.add ((hVinv_o i j).const_mul_left (conj (w_lim i) * w_lim j).re)).congr'
      (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
  let q : α → ℝ := fun x ↦ u x ⬝ᵥ ((V x)⁻¹ *ᵥ u x)
  let s : α → ℝ := fun x ↦ L x - q x
  let αx : α → ℂ := fun x ↦ ∑ i : ι, ((((V x)⁻¹ *ᵥ u x) i : ℝ) : ℂ) * w x i
  let α₀ : ℂ := ∑ i : ι, ((((V₀⁻¹ *ᵥ u₀) i : ℝ) : ℂ) * w_lim i)
  have hq_lim := tendsto_dotProduct_inv_mulVec hV hVunit hu
  have hs_top : Tendsto s l atTop := hL.atTop_add hq_lim.neg
  have hL_div_s : Tendsto (fun x ↦ L x / s x) l (𝓝 1) := by
    have hden : Tendsto (fun x ↦ 1 - q x / L x) l (𝓝 1) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.sub (hq_lim.mul hLinv0)
    have hinv : Tendsto (fun x ↦ (1 - q x / L x)⁻¹) l (𝓝 1) := by simpa using hden.inv₀ one_ne_zero
    exact hinv.congr'
      ((hL.eventually_gt_atTop 0).mono fun _ hx ↦ by dsimp only [s]; field_simp [hx.ne'])
  have hα_lim : Tendsto αx l (𝓝 α₀) := tendsto_finsetSum _ fun i _ ↦ by
    have hVu : Tendsto (fun x ↦ ((V x)⁻¹ *ᵥ u x) i) l (𝓝 ((V₀⁻¹ *ᵥ u₀) i)) := by
      simp only [Matrix.mulVec, dotProduct]
      exact tendsto_finsetSum _ fun j _ ↦
        (tendsto_matrix_iff.mp hVinv i j).mul (tendsto_pi_nhds.mp hu j)
    exact (Complex.continuous_ofReal.tendsto _ |>.comp hVu).mul (tendsto_pi_nhds.mp hw i)
  have hcoeff_zero : Tendsto (fun x ↦ (L x / s x) * ‖w₀ x - αx x‖ ^ 2 - ‖w₀_lim - α₀‖ ^ 2)
      l (𝓝 0) := by
    have h := (hL_div_s.mul (((hw₀.sub hα_lim).norm).pow 2)).sub_const (‖w₀_lim - α₀‖ ^ 2)
    rwa [one_mul, sub_self] at h
  have hterm2 : (fun x ↦ (s x)⁻¹ * ‖w₀ x - αx x‖ ^ 2 - (L x)⁻¹ * ‖w₀_lim - α₀‖ ^ 2) =o[l]
      fun x ↦ (L x)⁻¹ := by
    have ho : (fun x ↦ (L x)⁻¹ * ((L x / s x) * ‖w₀ x - αx x‖ ^ 2 - ‖w₀_lim - α₀‖ ^ 2)) =o[l]
        fun x ↦ (L x)⁻¹ := by
      simpa using (Asymptotics.isBigO_refl (fun x ↦ (L x)⁻¹) l).mul_isLittleO
        ((Asymptotics.isLittleO_one_iff ℝ).mpr hcoeff_zero)
    exact ho.congr' ((hL.eventually_gt_atTop 0).mono fun _ hx ↦ by field_simp [hx.ne'])
      EventuallyEq.rfl
  refine (hterm1.add hterm2).congr' ?_ EventuallyEq.rfl
  filter_upwards [hVpd, hs_top.eventually_gt_atTop 0] with x hxpd hxs
  have hquad := Matrix.inv_borderedSymm_quadForm (L x) (u x) hxpd hxs (w₀ x) (w x)
  dsimp only at hquad ⊢; rw [hquad]; dsimp only [s, q, αx, α₀]; ring

/-- **Logarithmic quadratic-form asymptotic for logarithmic-blowup bordered Siegel matrices**:
when `w_lim ≠ 0`, `log (Re (W xᴴ (M x)⁻¹ W x)) - log Q₀` equals
`(L x)⁻¹ * ‖w₀_lim - ∑ (V₀⁻¹ u₀)_i w_lim_i‖² / Q₀ + o((L x)⁻¹)`. -/
theorem isLittleO_log_inv_borderedSymm_quadForm_log_blowup {l : Filter α}
    {L : α → ℝ} {u : α → (ι → ℝ)} {V : α → Matrix ι ι ℝ} {u₀ : ι → ℝ} {V₀ : Matrix ι ι ℝ}
    {w₀ : α → ℂ} {w : α → (ι → ℂ)} {w₀_lim : ℂ} {w_lim : ι → ℂ}
    (hV₀ : V₀.PosDef) (hsymm : ∀ᶠ x in l, (V x).IsSymm)
    (hVo : ∀ i j : ι, (fun x ↦ V x i j - V₀ i j) =o[l] fun x ↦ (L x)⁻¹)
    (hu : Tendsto u l (𝓝 u₀)) (hL : Tendsto L l atTop) (hw₀ : Tendsto w₀ l (𝓝 w₀_lim))
    (hwo : ∀ i : ι, (fun x ↦ w x i - w_lim i) =o[l] fun x ↦ (L x)⁻¹) (hw_ne : w_lim ≠ 0) :
    let Q₀ : ℝ := ((star w_lim) ⬝ᵥ (V₀⁻¹.map Complex.ofReal *ᵥ w_lim)).re
    (fun x ↦
      let W : Fin 1 ⊕ ι → ℂ := Sum.elim (fun _ : Fin 1 ↦ w₀ x) (w x)
      Real.log ((star W) ⬝ᵥ
          ((Matrix.borderedSymm (L x) (u x) (V x))⁻¹.map Complex.ofReal *ᵥ W)).re -
        Real.log Q₀ -
        (L x)⁻¹ * (‖w₀_lim - ∑ i : ι, (((V₀⁻¹ *ᵥ u₀) i : ℂ) * w_lim i)‖ ^ 2 / Q₀)) =o[l]
      fun x ↦ (L x)⁻¹ := by
  intro Q₀
  have hQ₀_pos : 0 < Q₀ := re_star_dotProduct_ofReal_pos_of_posDef hV₀.inv hw_ne
  set c₀ : ℝ := ‖w₀_lim - ∑ i : ι, (((V₀⁻¹ *ᵥ u₀) i : ℂ) * w_lim i)‖ ^ 2
  let Q : α → ℝ := fun x ↦
    let W : Fin 1 ⊕ ι → ℂ := Sum.elim (fun _ : Fin 1 ↦ w₀ x) (w x)
    ((star W) ⬝ᵥ ((Matrix.borderedSymm (L x) (u x) (V x))⁻¹.map Complex.ofReal *ᵥ W)).re
  let t : α → ℝ := fun x ↦ (Q x - Q₀) / Q₀
  have ht_o : (fun x ↦ t x - (L x)⁻¹ * (c₀ / Q₀)) =o[l] fun x ↦ (L x)⁻¹ :=
    ((isLittleO_inv_borderedSymm_quadForm_log_blowup hV₀ hsymm hVo hu hL hw₀ hwo).const_mul_left
      Q₀⁻¹).congr' (Eventually.of_forall fun _ ↦ by dsimp only [t, Q, c₀]; ring) EventuallyEq.rfl
  have ht_O : t =O[l] fun x ↦ (L x)⁻¹ :=
    (ht_o.isBigO.add ((Asymptotics.isBigO_refl _ l).const_mul_left (c₀ / Q₀))).congr'
      (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
  have ht_lim : Tendsto t l (𝓝 0) := ht_O.trans_tendsto (tendsto_inv_atTop_zero.comp hL)
  have hsq_o : (fun x ↦ (t x) ^ 2) =o[l] fun x ↦ (L x)⁻¹ := by
    simpa [sq, mul_comm] using ht_O.mul_isLittleO ((Asymptotics.isLittleO_one_iff ℝ).mpr ht_lim)
  refine (((isBigO_log_one_add_sub_sq ht_lim).trans_isLittleO hsq_o).add ht_o).congr' ?_
    EventuallyEq.rfl
  filter_upwards [eventually_log_sub_eq_log_one_add hQ₀_pos ht_lim] with x hx
  dsimp only [t, Q, c₀] at hx ⊢; linarith

/-- **Complex-parameter specialization of the logarithmic-blowup log-quadratic-form asymptotic**:
along `𝓝[≠] (0 : ℂ)` with `L λ = (-Real.log ‖λ‖) / π + O(1)` and `O(‖λ‖ ^ α)` (`0 < α`)
errors in `V` and `w`, `log (Re (W λᴴ (M λ)⁻¹ W λ)) - log Q₀` equals
`(π / (-log ‖λ‖)) * (‖w₀_lim - ∑ (V₀⁻¹ u₀)_i w_lim_i‖² / Q₀) + o((-log ‖λ‖)⁻¹)`. -/
theorem isLittleO_log_inv_borderedSymm_quadForm_complex_log_blowup
    {L : ℂ → ℝ} {u : ℂ → (ι → ℝ)} {V : ℂ → Matrix ι ι ℝ} {u₀ : ι → ℝ} {V₀ : Matrix ι ι ℝ}
    {w₀ : ℂ → ℂ} {w : ℂ → (ι → ℂ)} {w₀_lim : ℂ} {w_lim : ι → ℂ} {α : ℝ} (hα : 0 < α)
    (hV₀ : V₀.PosDef) (hsymm : ∀ᶠ lam : ℂ in 𝓝[≠] 0, (V lam).IsSymm)
    (hVO : ∀ i j : ι, (fun lam : ℂ ↦ V lam i j - V₀ i j) =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ α)
    (hu : Tendsto u (𝓝[≠] (0 : ℂ)) (𝓝 u₀))
    (hL : (fun lam : ℂ ↦ L lam - (-Real.log ‖lam‖) / Real.pi) =O[𝓝[≠] (0 : ℂ)] fun _ ↦ (1 : ℝ))
    (hw₀ : Tendsto w₀ (𝓝[≠] (0 : ℂ)) (𝓝 w₀_lim))
    (hwO : ∀ i : ι, (fun lam : ℂ ↦ w lam i - w_lim i) =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ α)
    (hw_ne : w_lim ≠ 0) :
    let Q₀ : ℝ := ((star w_lim) ⬝ᵥ (V₀⁻¹.map Complex.ofReal *ᵥ w_lim)).re
    (fun lam : ℂ ↦
      let W : Fin 1 ⊕ ι → ℂ := Sum.elim (fun _ : Fin 1 ↦ w₀ lam) (w lam)
      Real.log ((star W) ⬝ᵥ ((Matrix.borderedSymm (L lam) (u lam) (V lam))⁻¹.map
          Complex.ofReal *ᵥ W)).re - Real.log Q₀ -
        (Real.pi / (-Real.log ‖lam‖)) *
          (‖w₀_lim - ∑ i : ι, (((V₀⁻¹ *ᵥ u₀) i : ℂ) * w_lim i)‖ ^ 2 / Q₀)) =o[𝓝[≠] (0 : ℂ)]
      fun lam : ℂ ↦ (-Real.log ‖lam‖)⁻¹ := by
  intro Q₀
  obtain ⟨hL_top, hL_ratio, hinv_le1, hinv_le2⟩ := log_blowup_scale_equiv hL
  have hrpow_o := (isLittleO_rpow_inv_log hα).trans_isBigO hinv_le1
  have hbase := (isLittleO_log_inv_borderedSymm_quadForm_log_blowup hV₀ hsymm
    (fun i j ↦ (hVO i j).trans_isLittleO hrpow_o) hu hL_top hw₀
    (fun i ↦ (hwO i).trans_isLittleO hrpow_o) hw_ne).trans_isBigO hinv_le2
  have hLinv_diff : (fun lam : ℂ ↦ (L lam)⁻¹ - Real.pi / (-Real.log ‖lam‖)) =o[𝓝[≠] (0 : ℂ)]
      fun lam : ℂ ↦ (-Real.log ‖lam‖)⁻¹ := by
    have hsub0 : Tendsto (fun lam : ℂ ↦
        (((-Real.log ‖lam‖) / Real.pi) / L lam - 1) * Real.pi) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      have := ((hL_ratio.inv₀ one_ne_zero).sub_const 1).mul_const Real.pi
      simp only [inv_one, sub_self, zero_mul] at this
      exact this.congr fun _ ↦ by rw [inv_div]
    have ho : (fun lam : ℂ ↦ (-Real.log ‖lam‖)⁻¹ *
        ((((-Real.log ‖lam‖) / Real.pi) / L lam - 1) * Real.pi)) =o[𝓝[≠] (0 : ℂ)]
        fun lam : ℂ ↦ (-Real.log ‖lam‖)⁻¹ := by
      simpa using (Asymptotics.isBigO_refl (fun lam : ℂ ↦ (-Real.log ‖lam‖)⁻¹) _).mul_isLittleO
        ((Asymptotics.isLittleO_one_iff ℝ).mpr hsub0)
    refine ho.congr' ?_ EventuallyEq.rfl
    filter_upwards [tendsto_neg_log_norm_atTop.eventually_gt_atTop 0,
      hL_top.eventually_gt_atTop 0] with lam hpos hLpos
    have hlog_ne : Real.log ‖lam‖ ≠ 0 := by linarith
    field_simp [hpos.ne', hlog_ne, hLpos.ne', Real.pi_pos.ne']; ring
  set coeff : ℝ := ‖w₀_lim - ∑ i : ι, (((V₀⁻¹ *ᵥ u₀) i : ℂ) * w_lim i)‖ ^ 2 / Q₀
  exact (hbase.add (hLinv_diff.const_mul_left coeff)).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only [coeff]; ring) EventuallyEq.rfl

end BorderedSiegelLogBlowup

/-! ### 6. Bordered Siegel asymptotics: non-degenerate case (Cusp I) -/

section BorderedSiegelNondeg

private lemma borderedSymm_nondeg_core {α ι : Type*} [Fintype ι] [DecidableEq ι] {l : Filter α}
    {L : α → ℝ} {u : α → (ι → ℝ)} {V : α → Matrix ι ι ℝ} {V₀ : Matrix ι ι ℝ} {ε : α → ℝ}
    (hV₀ : V₀.PosDef) (hsymm : ∀ᶠ x in l, (V x).IsSymm) (hε : Tendsto ε l (𝓝 0))
    (hL : (fun x ↦ L x - 1) =O[l] fun x ↦ (ε x) ^ 2) (hu : ∀ i : ι, (fun x ↦ u x i) =O[l] ε)
    (hV : ∀ i j : ι, (fun x ↦ V x i j - V₀ i j) =O[l] fun x ↦ (ε x) ^ 2) :
    let s : α → ℝ := fun x ↦ L x - u x ⬝ᵥ ((V x)⁻¹ *ᵥ u x)
    Tendsto V l (𝓝 V₀) ∧ (∀ᶠ x in l, (V x).PosDef) ∧ (∀ᶠ x in l, 0 < s x) ∧
    ((fun x ↦ s x - 1) =O[l] fun x ↦ (ε x) ^ 2) ∧
    ((fun x ↦ (s x)⁻¹ - 1) =O[l] fun x ↦ (ε x) ^ 2) ∧
    (∀ᶠ x in l, (Matrix.borderedSymm (L x) (u x) (V x))⁻¹ =
      Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ (s x)⁻¹)
        (-((s x)⁻¹ • Matrix.replicateRow (Fin 1) ((V x)⁻¹ *ᵥ u x)))
        (-((s x)⁻¹ • Matrix.replicateCol (Fin 1) ((V x)⁻¹ *ᵥ u x)))
        ((V x)⁻¹ + (s x)⁻¹ • Matrix.vecMulVec ((V x)⁻¹ *ᵥ u x) ((V x)⁻¹ *ᵥ u x))) := by
  intro s
  have hε2 : Tendsto (fun x ↦ (ε x) ^ 2) l (𝓝 0) := by simpa using hε.pow 2
  have hV_lim : Tendsto V l (𝓝 V₀) := tendsto_matrix_iff.mpr fun i j ↦ by
    simpa using ((hV i j).trans_tendsto hε2).add_const (V₀ i j)
  have hVpd := eventually_posDef_of_tendsto hV₀ hV_lim hsymm
  have hVinv := tendsto_inv_of_tendsto hV_lim (isUnit_iff_ne_zero.mpr hV₀.det_pos.ne')
  have hqO : (fun x ↦ u x ⬝ᵥ ((V x)⁻¹ *ᵥ u x)) =O[l] fun x ↦ (ε x) ^ 2 := by
    have hsum : ∀ x, u x ⬝ᵥ ((V x)⁻¹ *ᵥ u x) = ∑ i : ι, ∑ j : ι, (V x)⁻¹ i j * (u x i * u x j) :=
      fun x ↦ by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hsum]
    refine isBigO_fun_sum Finset.univ fun i _ ↦ isBigO_fun_sum Finset.univ fun j _ ↦ ?_
    simpa [sq] using ((tendsto_matrix_iff.mp hVinv i j).isBigO_one ℝ).mul ((hu i).mul (hu j))
  have hsO : (fun x ↦ s x - 1) =O[l] fun x ↦ (ε x) ^ 2 :=
    (hL.sub hqO).congr' (Eventually.of_forall fun _ ↦ by dsimp only [s]; ring) EventuallyEq.rfl
  have hs_lim : Tendsto s l (𝓝 1) := by simpa using (hsO.trans_tendsto hε2).add_const (1 : ℝ)
  have hs_pos : ∀ᶠ x in l, 0 < s x := hs_lim.eventually (Ioi_mem_nhds one_pos)
  have hsinv_O : (fun x ↦ (s x)⁻¹ - 1) =O[l] fun x ↦ (ε x) ^ 2 := by
    have hbdd : (fun x ↦ (s x)⁻¹) =O[l] fun _ ↦ (1 : ℝ) := (hs_lim.inv₀ one_ne_zero).isBigO_one ℝ
    have hprod : (fun x ↦ -((s x)⁻¹ * (s x - 1))) =O[l] fun x ↦ (ε x) ^ 2 := by
      simpa using (hbdd.mul hsO).neg_left
    exact hprod.congr' (hs_pos.mono fun _ hx ↦ by field_simp [hx.ne']; ring) EventuallyEq.rfl
  have hinv_eq : ∀ᶠ x in l, (Matrix.borderedSymm (L x) (u x) (V x))⁻¹ =
      Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ (s x)⁻¹)
        (-((s x)⁻¹ • Matrix.replicateRow (Fin 1) ((V x)⁻¹ *ᵥ u x)))
        (-((s x)⁻¹ • Matrix.replicateCol (Fin 1) ((V x)⁻¹ *ᵥ u x)))
        ((V x)⁻¹ + (s x)⁻¹ • Matrix.vecMulVec ((V x)⁻¹ *ᵥ u x) ((V x)⁻¹ *ᵥ u x)) := by
    filter_upwards [hVpd, hsymm, hs_pos] with x hxpd hxsym hxs
    exact Matrix.inv_borderedSymm_eq (L x) (u x) hxsym
      (isUnit_iff_ne_zero.mpr hxpd.det_pos.ne') hxs.ne'
  exact ⟨hV_lim, hVpd, hs_pos, hsO, hsinv_O, hinv_eq⟩

/-- Eventual positive definiteness of a non-degenerate bordered Siegel matrix. -/
theorem eventually_posDef_borderedSymm_nondeg {α ι : Type*} [Finite ι] {l : Filter α}
    {L : α → ℝ} {u : α → (ι → ℝ)} {V : α → Matrix ι ι ℝ} {V₀ : Matrix ι ι ℝ} {ε : α → ℝ}
    (hV₀ : V₀.PosDef) (hsymm : ∀ᶠ x in l, (V x).IsSymm) (hε : Tendsto ε l (𝓝 0))
    (hL : (fun x ↦ L x - 1) =O[l] fun x ↦ (ε x) ^ 2) (hu : ∀ i : ι, (fun x ↦ u x i) =O[l] ε)
    (hV : ∀ i j : ι, (fun x ↦ V x i j - V₀ i j) =O[l] fun x ↦ (ε x) ^ 2) :
    ∀ᶠ x in l, (Matrix.borderedSymm (L x) (u x) (V x)).PosDef := by
  let : Fintype ι := Fintype.ofFinite ι
  classical
  obtain ⟨_, hVpd, hs_pos, _, _, _⟩ := borderedSymm_nondeg_core hV₀ hsymm hε hL hu hV
  filter_upwards [hVpd, hsymm, hs_pos] with x hxpd hxsym hxs
  exact (Matrix.posDef_borderedSymm_iff (L x) (u x) hxsym).mpr ⟨hxpd, hxs⟩

variable {α ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Determinant asymptotic for a non-degenerate bordered Siegel matrix:
`det (borderedSymm (L x) (u x) (V x)) = det V₀ + O((ε x)²)`. -/
theorem isBigO_det_borderedSymm_nondeg {l : Filter α}
    {L : α → ℝ} {u : α → (ι → ℝ)} {V : α → Matrix ι ι ℝ} {V₀ : Matrix ι ι ℝ} {ε : α → ℝ}
    (hV₀ : V₀.PosDef) (hsymm : ∀ᶠ x in l, (V x).IsSymm) (hε : Tendsto ε l (𝓝 0))
    (hL : (fun x ↦ L x - 1) =O[l] fun x ↦ (ε x) ^ 2) (hu : ∀ i : ι, (fun x ↦ u x i) =O[l] ε)
    (hV : ∀ i j : ι, (fun x ↦ V x i j - V₀ i j) =O[l] fun x ↦ (ε x) ^ 2) :
    (fun x ↦ (Matrix.borderedSymm (L x) (u x) (V x)).det - V₀.det) =O[l]
      fun x ↦ (ε x) ^ 2 := by
  obtain ⟨hV_lim, hVpd, _, hsO, _, _⟩ := borderedSymm_nondeg_core hV₀ hsymm hε hL hu hV
  have h1 : (fun x ↦ (V x).det * (L x - u x ⬝ᵥ ((V x)⁻¹ *ᵥ u x) - 1)) =O[l] fun x ↦ (ε x) ^ 2 := by
    simpa using ((tendsto_det_of_tendsto hV_lim).isBigO_one ℝ).mul hsO
  refine (h1.add (isBigO_det_sub_of_entrywise hV_lim hV)).congr' ?_ EventuallyEq.rfl
  filter_upwards [hVpd] with _ hxpd
  rw [Matrix.det_borderedSymm_eq _ _ _ (isUnit_iff_ne_zero.mpr hxpd.det_pos.ne')]; ring

/-- **Logarithmic determinant asymptotic (Cusp I branch of Theorem 1.5)**:
`Real.log (det M(x))⁻¹ = -Real.log (det V₀) + O((ε x)²)`. -/
theorem isBigO_log_inv_det_borderedSymm_nondeg {l : Filter α}
    {L : α → ℝ} {u : α → (ι → ℝ)} {V : α → Matrix ι ι ℝ} {V₀ : Matrix ι ι ℝ} {ε : α → ℝ}
    (hV₀ : V₀.PosDef) (hsymm : ∀ᶠ x in l, (V x).IsSymm) (hε : Tendsto ε l (𝓝 0))
    (hL : (fun x ↦ L x - 1) =O[l] fun x ↦ (ε x) ^ 2) (hu : ∀ i : ι, (fun x ↦ u x i) =O[l] ε)
    (hV : ∀ i j : ι, (fun x ↦ V x i j - V₀ i j) =O[l] fun x ↦ (ε x) ^ 2) :
    (fun x ↦ Real.log ((Matrix.borderedSymm (L x) (u x) (V x)).det)⁻¹ - (-Real.log V₀.det)) =O[l]
      fun x ↦ (ε x) ^ 2 := by
  have hε2 : Tendsto (fun x ↦ (ε x) ^ 2) l (𝓝 0) := by simpa using hε.pow 2
  let r : α → ℝ := fun x ↦ ((Matrix.borderedSymm (L x) (u x) (V x)).det - V₀.det) / V₀.det
  have hrO : r =O[l] fun x ↦ (ε x) ^ 2 := by
    simpa [r, div_eq_inv_mul] using
      (isBigO_det_borderedSymm_nondeg hV₀ hsymm hε hL hu hV).const_mul_left V₀.det⁻¹
  have hr_lim : Tendsto r l (𝓝 0) := hrO.trans_tendsto hε2
  refine (isBigO_log_one_add_of_isBigO hr_lim hrO).neg_left.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_log_sub_eq_log_one_add hV₀.det_pos hr_lim] with x hx
  rw [Real.log_inv]; dsimp only [r] at hx ⊢; linarith

/-- Top-left block asymptotic for a non-degenerate bordered Siegel inverse:
`(M x)⁻¹ (inl 0) (inl 0) = 1 + O((ε x)²)`. -/
theorem isBigO_inv_borderedSymm_nondeg₁₁ {l : Filter α}
    {L : α → ℝ} {u : α → (ι → ℝ)} {V : α → Matrix ι ι ℝ} {V₀ : Matrix ι ι ℝ} {ε : α → ℝ}
    (hV₀ : V₀.PosDef) (hsymm : ∀ᶠ x in l, (V x).IsSymm) (hε : Tendsto ε l (𝓝 0))
    (hL : (fun x ↦ L x - 1) =O[l] fun x ↦ (ε x) ^ 2) (hu : ∀ i : ι, (fun x ↦ u x i) =O[l] ε)
    (hV : ∀ i j : ι, (fun x ↦ V x i j - V₀ i j) =O[l] fun x ↦ (ε x) ^ 2) :
    (fun x ↦ (Matrix.borderedSymm (L x) (u x) (V x))⁻¹ (Sum.inl 0) (Sum.inl 0) - 1) =O[l]
      fun x ↦ (ε x) ^ 2 := by
  obtain ⟨_, _, _, _, hsinv_O, hinv_eq⟩ := borderedSymm_nondeg_core hV₀ hsymm hε hL hu hV
  exact hsinv_O.congr' (hinv_eq.mono fun _ hx ↦ by dsimp only; rw [hx]; simp) EventuallyEq.rfl

/-- Top-right row block asymptotic for a non-degenerate bordered Siegel inverse:
`(M x)⁻¹ (inl 0) (inr j) = -(V₀⁻¹ *ᵥ u x) j + O((ε x)²)`. -/
theorem isBigO_inv_borderedSymm_nondeg₁₂ {l : Filter α}
    {L : α → ℝ} {u : α → (ι → ℝ)} {V : α → Matrix ι ι ℝ} {V₀ : Matrix ι ι ℝ} {ε : α → ℝ}
    (hV₀ : V₀.PosDef) (hsymm : ∀ᶠ x in l, (V x).IsSymm) (hε : Tendsto ε l (𝓝 0))
    (hL : (fun x ↦ L x - 1) =O[l] fun x ↦ (ε x) ^ 2) (hu : ∀ i : ι, (fun x ↦ u x i) =O[l] ε)
    (hV : ∀ i j : ι, (fun x ↦ V x i j - V₀ i j) =O[l] fun x ↦ (ε x) ^ 2) (j : ι) :
    (fun x ↦ (Matrix.borderedSymm (L x) (u x) (V x))⁻¹ (Sum.inl 0) (Sum.inr j) +
        (V₀⁻¹ *ᵥ u x) j) =O[l] fun x ↦ (ε x) ^ 2 := by
  obtain ⟨hV_lim, _, _, _, hsinv_O, hinv_eq⟩ := borderedSymm_nondeg_core hV₀ hsymm hε hL hu hV
  have hVunit : IsUnit V₀.det := isUnit_iff_ne_zero.mpr hV₀.det_pos.ne'
  have hVinv := tendsto_inv_of_tendsto hV_lim hVunit
  have hε_bdd : ε =O[l] fun _ ↦ (1 : ℝ) := hε.isBigO_one ℝ
  have hq_diff : (fun x ↦ ((V x)⁻¹ *ᵥ u x) j - (V₀⁻¹ *ᵥ u x) j) =O[l] fun x ↦ (ε x) ^ 2 := by
    rw [show (fun x ↦ ((V x)⁻¹ *ᵥ u x) j - (V₀⁻¹ *ᵥ u x) j) =
        fun x ↦ ∑ k : ι, ((V x)⁻¹ j k - V₀⁻¹ j k) * u x k by
      funext x; simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    refine isBigO_fun_sum Finset.univ fun k _ ↦ ?_
    simpa using (isBigO_inv_sub_of_entrywise hV_lim hVunit hV j k).mul ((hu k).trans hε_bdd)
  have hq_O : (fun x ↦ ((V x)⁻¹ *ᵥ u x) j) =O[l] fun _ ↦ (1 : ℝ) := by
    change (fun x ↦ ∑ k : ι, (V x)⁻¹ j k * u x k) =O[l] fun _ ↦ (1 : ℝ)
    refine isBigO_fun_sum Finset.univ fun k _ ↦ ?_
    simpa using ((tendsto_matrix_iff.mp hVinv j k).isBigO_one ℝ).mul ((hu k).trans hε_bdd)
  have hterm1 : (fun x ↦ -((L x - u x ⬝ᵥ ((V x)⁻¹ *ᵥ u x))⁻¹ - 1) * ((V x)⁻¹ *ᵥ u x) j) =O[l]
      fun x ↦ (ε x) ^ 2 := by simpa using hsinv_O.neg_left.mul hq_O
  refine (hterm1.sub hq_diff).congr' (hinv_eq.mono fun _ hx ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [hx]
  simp only [Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.replicateRow_apply, smul_eq_mul]; ring

/-- Bottom-left column block asymptotic for a non-degenerate bordered Siegel inverse:
`(M x)⁻¹ (inr i) (inl 0) = -(V₀⁻¹ *ᵥ u x) i + O((ε x)²)`. -/
theorem isBigO_inv_borderedSymm_nondeg₂₁ {l : Filter α}
    {L : α → ℝ} {u : α → (ι → ℝ)} {V : α → Matrix ι ι ℝ} {V₀ : Matrix ι ι ℝ} {ε : α → ℝ}
    (hV₀ : V₀.PosDef) (hsymm : ∀ᶠ x in l, (V x).IsSymm) (hε : Tendsto ε l (𝓝 0))
    (hL : (fun x ↦ L x - 1) =O[l] fun x ↦ (ε x) ^ 2) (hu : ∀ i : ι, (fun x ↦ u x i) =O[l] ε)
    (hV : ∀ i j : ι, (fun x ↦ V x i j - V₀ i j) =O[l] fun x ↦ (ε x) ^ 2) (i : ι) :
    (fun x ↦ (Matrix.borderedSymm (L x) (u x) (V x))⁻¹ (Sum.inr i) (Sum.inl 0) +
        (V₀⁻¹ *ᵥ u x) i) =O[l] fun x ↦ (ε x) ^ 2 := by
  refine (isBigO_inv_borderedSymm_nondeg₁₂ hV₀ hsymm hε hL hu hV i).congr' ?_ EventuallyEq.rfl
  filter_upwards [hsymm] with x hxsym
  have hMsym : (Matrix.borderedSymm (L x) (u x) (V x))⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv,
      ((Matrix.isSymm_borderedSymm_iff (L x) (u x) (V x)).mpr hxsym).eq]
  have hij := congrFun (congrFun hMsym.eq (Sum.inl 0)) (Sum.inr i)
  simpa using congrArg (· + (V₀⁻¹ *ᵥ u x) i) hij.symm

/-- Bottom-right block asymptotic for a non-degenerate bordered Siegel inverse:
`(M x)⁻¹ (inr i) (inr j) = V₀⁻¹ i j + O((ε x)²)`. -/
theorem isBigO_inv_borderedSymm_nondeg₂₂ {l : Filter α}
    {L : α → ℝ} {u : α → (ι → ℝ)} {V : α → Matrix ι ι ℝ} {V₀ : Matrix ι ι ℝ} {ε : α → ℝ}
    (hV₀ : V₀.PosDef) (hsymm : ∀ᶠ x in l, (V x).IsSymm) (hε : Tendsto ε l (𝓝 0))
    (hL : (fun x ↦ L x - 1) =O[l] fun x ↦ (ε x) ^ 2) (hu : ∀ i : ι, (fun x ↦ u x i) =O[l] ε)
    (hV : ∀ i j : ι, (fun x ↦ V x i j - V₀ i j) =O[l] fun x ↦ (ε x) ^ 2) (i j : ι) :
    (fun x ↦ (Matrix.borderedSymm (L x) (u x) (V x))⁻¹ (Sum.inr i) (Sum.inr j) - V₀⁻¹ i j) =O[l]
      fun x ↦ (ε x) ^ 2 := by
  obtain ⟨hV_lim, _, _, _, hsinv_O, hinv_eq⟩ := borderedSymm_nondeg_core hV₀ hsymm hε hL hu hV
  have hVunit : IsUnit V₀.det := isUnit_iff_ne_zero.mpr hV₀.det_pos.ne'
  have hVinv := tendsto_inv_of_tendsto hV_lim hVunit
  have hε2 : Tendsto (fun x ↦ (ε x) ^ 2) l (𝓝 0) := by simpa using hε.pow 2
  have hsinv_lim : Tendsto (fun x ↦ (L x - u x ⬝ᵥ ((V x)⁻¹ *ᵥ u x))⁻¹) l (𝓝 1) := by
    simpa using (hsinv_O.trans_tendsto hε2).add_const (1 : ℝ)
  have hqO : ∀ k : ι, (fun x ↦ ((V x)⁻¹ *ᵥ u x) k) =O[l] ε := fun k ↦ by
    change (fun x ↦ ∑ m : ι, (V x)⁻¹ k m * u x m) =O[l] ε
    refine isBigO_fun_sum Finset.univ fun m _ ↦ ?_
    simpa using ((tendsto_matrix_iff.mp hVinv k m).isBigO_one ℝ).mul (hu m)
  have hrank1 : (fun x ↦ (L x - u x ⬝ᵥ ((V x)⁻¹ *ᵥ u x))⁻¹ *
      (((V x)⁻¹ *ᵥ u x) i * ((V x)⁻¹ *ᵥ u x) j)) =O[l] fun x ↦ (ε x) ^ 2 := by
    simpa [sq] using (hsinv_lim.isBigO_one ℝ).mul ((hqO i).mul (hqO j))
  refine ((isBigO_inv_sub_of_entrywise hV_lim hVunit hV i j).add hrank1).congr'
    (hinv_eq.mono fun _ hx ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [hx]
  simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]; ring

/-- Quadratic-form asymptotic for a non-degenerate bordered Siegel matrix (Cusp I):
for `W = (w₀, w)` with `w₀ : ℂ`, `w : ι → ℂ`,
`Re (Wᴴ M(x)⁻¹ W) = (‖w₀‖² + Re (wᴴ V₀⁻¹ w)) - 2 Re (conj w₀ * ∑ (V₀⁻¹ u x)_i w_i) + O(ε²)`. -/
theorem isBigO_inv_borderedSymm_quadForm_nondeg {l : Filter α}
    {L : α → ℝ} {u : α → (ι → ℝ)} {V : α → Matrix ι ι ℝ} {V₀ : Matrix ι ι ℝ} {ε : α → ℝ}
    (hV₀ : V₀.PosDef) (hsymm : ∀ᶠ x in l, (V x).IsSymm) (hε : Tendsto ε l (𝓝 0))
    (hL : (fun x ↦ L x - 1) =O[l] fun x ↦ (ε x) ^ 2) (hu : ∀ i : ι, (fun x ↦ u x i) =O[l] ε)
    (hV : ∀ i j : ι, (fun x ↦ V x i j - V₀ i j) =O[l] fun x ↦ (ε x) ^ 2)
    (w₀ : ℂ) (w : ι → ℂ) :
    let W : Fin 1 ⊕ ι → ℂ := Sum.elim (fun _ : Fin 1 ↦ w₀) w
    let Q₀ : ℝ := ‖w₀‖ ^ 2 + ((star w) ⬝ᵥ (V₀⁻¹.map Complex.ofReal *ᵥ w)).re
    (fun x ↦ ((star W) ⬝ᵥ ((Matrix.borderedSymm (L x) (u x) (V x))⁻¹.map Complex.ofReal *ᵥ W)).re -
        Q₀ + 2 * (conj w₀ * ∑ i : ι, (((V₀⁻¹ *ᵥ u x) i : ℂ) * w i)).re) =O[l]
      fun x ↦ (ε x) ^ 2 := by
  intro W Q₀
  let M : α → Matrix (Fin 1 ⊕ ι) (Fin 1 ⊕ ι) ℝ := fun x ↦ Matrix.borderedSymm (L x) (u x) (V x)
  have hexpand : ∀ x,
      ((star W) ⬝ᵥ ((M x)⁻¹.map Complex.ofReal *ᵥ W)).re - Q₀ +
          2 * (conj w₀ * ∑ i : ι, (((V₀⁻¹ *ᵥ u x) i : ℂ) * w i)).re =
        ‖w₀‖ ^ 2 * ((M x)⁻¹ (Sum.inl 0) (Sum.inl 0) - 1) +
        ∑ j : ι, (conj w₀ * w j).re * ((M x)⁻¹ (Sum.inl 0) (Sum.inr j) + (V₀⁻¹ *ᵥ u x) j) +
        ∑ i : ι, (conj (w i) * w₀).re * ((M x)⁻¹ (Sum.inr i) (Sum.inl 0) + (V₀⁻¹ *ᵥ u x) i) +
        ∑ i : ι, ∑ j : ι, (conj (w i) * w j).re *
          ((M x)⁻¹ (Sum.inr i) (Sum.inr j) - V₀⁻¹ i j) := fun x ↦ by
    have hsum_all : ∀ (A : Matrix (Fin 1 ⊕ ι) (Fin 1 ⊕ ι) ℝ),
        ((star W) ⬝ᵥ (A.map Complex.ofReal *ᵥ W)).re =
          A (Sum.inl 0) (Sum.inl 0) * ‖w₀‖ ^ 2 +
          ∑ j : ι, A (Sum.inl 0) (Sum.inr j) * (conj w₀ * w j).re +
          ∑ i : ι, A (Sum.inr i) (Sum.inl 0) * (conj (w i) * w₀).re +
          ∑ i : ι, ∑ j : ι, A (Sum.inr i) (Sum.inr j) * (conj (w i) * w j).re := fun A ↦ by
      have hre_mul : ∀ (r : ℝ) (a b : ℂ), (a * ((r : ℂ) * b)).re = r * (a * b).re := fun r a b ↦ by
        rw [show a * ((r : ℂ) * b) = (r : ℂ) * (a * b) by ring, Complex.re_ofReal_mul]
      have hw0_norm : (conj w₀ * w₀).re = ‖w₀‖ ^ 2 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_one, W,
        Sum.elim_inl, Sum.elim_inr, Pi.star_apply, Complex.star_def, Matrix.map_apply,
        mul_add, Finset.mul_sum, Complex.add_re, Complex.re_sum, hre_mul, hw0_norm,
        Finset.sum_add_distrib]; ring
    have hconj_symm : ∀ i : ι, (conj (w i) * w₀).re = (conj w₀ * w i).re := fun i ↦ by
      rw [← Complex.conj_re (conj (w i) * w₀), map_mul, Complex.conj_conj, mul_comm]
    dsimp only [Q₀]
    rw [hsum_all (M x)⁻¹, re_star_dotProduct_ofReal_eq_sum, re_conj_mul_sum_ofReal]
    simp_rw [hconj_symm, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      mul_comm (conj w₀ * _).re, mul_comm (conj (w _) * _).re]; ring
  have h11 := (isBigO_inv_borderedSymm_nondeg₁₁ hV₀ hsymm hε hL hu hV).const_mul_left (‖w₀‖ ^ 2)
  have h12 := isBigO_fun_sum Finset.univ fun j _ ↦
    (isBigO_inv_borderedSymm_nondeg₁₂ hV₀ hsymm hε hL hu hV j).const_mul_left (conj w₀ * w j).re
  have h21 := isBigO_fun_sum Finset.univ fun i _ ↦
    (isBigO_inv_borderedSymm_nondeg₂₁ hV₀ hsymm hε hL hu hV i).const_mul_left (conj (w i) * w₀).re
  have h22 := isBigO_fun_sum Finset.univ fun i _ ↦ isBigO_fun_sum Finset.univ fun j _ ↦
    (isBigO_inv_borderedSymm_nondeg₂₂ hV₀ hsymm hε hL hu hV i j).const_mul_left
      (conj (w i) * w j).re
  exact (((h11.add h12).add h21).add h22).congr'
    (Eventually.of_forall fun x ↦ (hexpand x).symm) EventuallyEq.rfl

/-- Logarithmic quadratic-form asymptotic for a non-degenerate bordered Siegel matrix (Cusp I):
when `w₀ ≠ 0`,
`log (Re (Wᴴ M(x)⁻¹ W)) - log Q₀ = (-2 Re (conj w₀ * ∑ (V₀⁻¹ u x)_i w_i)) / Q₀ + O(ε²)`. -/
theorem isBigO_log_inv_borderedSymm_quadForm_nondeg {l : Filter α}
    {L : α → ℝ} {u : α → (ι → ℝ)} {V : α → Matrix ι ι ℝ} {V₀ : Matrix ι ι ℝ} {ε : α → ℝ}
    (hV₀ : V₀.PosDef) (hsymm : ∀ᶠ x in l, (V x).IsSymm) (hε : Tendsto ε l (𝓝 0))
    (hL : (fun x ↦ L x - 1) =O[l] fun x ↦ (ε x) ^ 2) (hu : ∀ i : ι, (fun x ↦ u x i) =O[l] ε)
    (hV : ∀ i j : ι, (fun x ↦ V x i j - V₀ i j) =O[l] fun x ↦ (ε x) ^ 2)
    {w₀ : ℂ} (hw₀ : w₀ ≠ 0) (w : ι → ℂ) :
    let W : Fin 1 ⊕ ι → ℂ := Sum.elim (fun _ : Fin 1 ↦ w₀) w
    let Q₀ : ℝ := ‖w₀‖ ^ 2 + ((star w) ⬝ᵥ (V₀⁻¹.map Complex.ofReal *ᵥ w)).re
    (fun x ↦
      Real.log ((star W) ⬝ᵥ
          ((Matrix.borderedSymm (L x) (u x) (V x))⁻¹.map Complex.ofReal *ᵥ W)).re -
        Real.log Q₀ +
        2 * (conj w₀ * ∑ i : ι, (((V₀⁻¹ *ᵥ u x) i : ℂ) * w i)).re / Q₀) =O[l]
      fun x ↦ (ε x) ^ 2 := by
  intro W Q₀
  have hQ₀_pos : 0 < Q₀ := add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hw₀))
    (re_star_dotProduct_ofReal_nonneg_of_posDef hV₀.inv w)
  let Q : α → ℝ := fun x ↦
    ((star W) ⬝ᵥ ((Matrix.borderedSymm (L x) (u x) (V x))⁻¹.map Complex.ofReal *ᵥ W)).re
  let t : α → ℝ := fun x ↦ (Q x - Q₀) / Q₀
  let lin : α → ℝ := fun x ↦
    -(2 * (conj w₀ * ∑ i : ι, (((V₀⁻¹ *ᵥ u x) i : ℂ) * w i)).re / Q₀)
  have hlinO : lin =O[l] ε := by
    have hreO : (fun x ↦ (conj w₀ * ∑ i : ι, (((V₀⁻¹ *ᵥ u x) i : ℂ) * w i)).re) =O[l] ε := by
      rw [show (fun x ↦ (conj w₀ * ∑ i : ι, (((V₀⁻¹ *ᵥ u x) i : ℂ) * w i)).re) =
          fun x ↦ ∑ i : ι, ∑ j : ι, V₀⁻¹ i j * (conj w₀ * w i).re * u x j by
        funext x; rw [re_conj_mul_sum_ofReal]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      exact isBigO_fun_sum Finset.univ fun i _ ↦ isBigO_fun_sum Finset.univ fun j _ ↦
        (hu j).const_mul_left _
    exact (hreO.const_mul_left (-(2 / Q₀))).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only [lin]; ring) EventuallyEq.rfl
  have ht_sub_lin : (fun x ↦ t x - lin x) =O[l] fun x ↦ (ε x) ^ 2 :=
    ((isBigO_inv_borderedSymm_quadForm_nondeg hV₀ hsymm hε hL hu hV w₀ w).const_mul_left
      Q₀⁻¹).congr' (Eventually.of_forall fun _ ↦ by dsimp only [t, lin, Q, W, Q₀]; ring)
      EventuallyEq.rfl
  have htO : t =O[l] ε := by
    have hsq_le : (fun x ↦ (ε x) ^ 2) =O[l] ε := by
      simpa [sq] using (hε.isBigO_one ℝ).mul (Asymptotics.isBigO_refl ε l)
    exact ((ht_sub_lin.trans hsq_le).add hlinO).congr' (Eventually.of_forall fun _ ↦ by ring)
      EventuallyEq.rfl
  have ht_lim : Tendsto t l (𝓝 0) := htO.trans_tendsto hε
  have hlog_rem : (fun x ↦ Real.log (1 + t x) - t x) =O[l] fun x ↦ (ε x) ^ 2 :=
    (isBigO_log_one_add_sub_sq ht_lim).trans (by simpa [sq] using htO.mul htO)
  refine (hlog_rem.add ht_sub_lin).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_log_sub_eq_log_one_add hQ₀_pos ht_lim] with x hx
  dsimp only [t, Q, lin] at hx ⊢; linarith

end BorderedSiegelNondeg

end

end Papers.arxiv_2005_11826
