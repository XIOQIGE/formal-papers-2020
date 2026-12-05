module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Bemporad and Gionata Cimini,
   "Reduction of the Number of Variables in Parametric Constrained Least-Squares Problems",
   arXiv:2012.10423 (v1), https://arxiv.org/abs/2012.10423v1. Original paper copyright (c) 2020
   Alberto Bemporad and Gionata Cimini, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2012_10423.BasisSVD
public import Papers.arxiv_2012_10423.RankReductionQR

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Feasibility Preservation, Soft-Constraint Slacks, and PCA Validation Metrics

Section 3.2 (`\label{sec:feasibility}`, L360–401) and Example 3.1 (`\label{ex:PCA-basis}`,
L402–428) of Alberto Bemporad and Gionata Cimini, *"Reduction of the Number of Variables in
Parametric Constrained Least-Squares Problems"*, `arXiv:2012.10423v1`:

1. **Feasibility preservation and soft-constraint slack shrinkage**: feasible-anchor `φ₀ = s_f`,
   augmented `(m + 1)`-variable map `basisFeasLift` (`Fin 1 ⊕ Fin m`), full-rank criterion
   `rank_augmentedFeasBasis_eq_iff`, block-matrix penalized cost `softClsCost`, universal
   nonnegative slack feasibility under `HasOnePosPerRow`, binary shrinkage `E_ζ` with row coverage
   (`allOnesSlackShrinkage`), and extended QR bridge `softPCLS_extQR_bridge`.
2. **Validation metrics and concrete `Fin 4 × Fin 3` witness**: guarded `relOptError`,
   `relOptimizerError`, `maxRelConstraintViol`, and rational `4 × 3` full-rank PCA witness.

## Main declarations & source correspondence

- `\label{sec:feasibility}` (L360–401): `exists_feasible_full_infeasible_reduced`,
  `isReducedFeasible_zero_of_feasible_point`, `basisFeasLift`, `augmentedFeasBasis`,
  `rank_augmentedFeasBasis_eq_iff`, `basisFeasLift_feasible_and_dominates_pca`, `HasOnePosPerRow`,
  `HasNonnegRowPos`, `IsSoftFeasible`, `softClsCost`, `IsSoftReducedFeasible`,
  `exists_nonneg_slack_of_hasOnePosPerRow`, `IsSlackShrinkageMatrix`, `allOnesSlackShrinkage`,
  `exists_nonneg_shrunk_slack_of_hasOnePosPerRow`, `exists_infeasible_shrunk_slack_of_zero_row`,
  `softPCLS_extQR_bridge`.
- `\label{ex:PCA-basis}` (L402–417): `relOptError`, `neg_relOptError_eq_source_ratio`,
  `relOptError_nonneg_of_feasible`, `relOptimizerError`, `maxRelConstraintViol`,
  `maxRelConstraintViol_le_zero_iff`, `isUnitaryFullSVD_pcaBenchmark`,
  `frobenius_pcaBenchmark_m_two_lt_m_one`.

## Formalization Notes

1. **Row-coverage requirement on `E_ζ` (`arXiv:2012.10423v1`, L399–400)**: Section 3.2 only states
   `E_ζ ∈ {0, 1}^{n_ζ × \bar n_ζ}` has nonzero columns; preserving universal soft feasibility of
   `V_g * E_ζ` also requires every row of `E_ζ` to contain a `1`
   (`exists_infeasible_shrunk_slack_of_zero_row` vs
   `exists_nonneg_shrunk_slack_of_hasOnePosPerRow`), satisfied by `allOnesSlackShrinkage` for
   `0 < n_ζ` (`isSlackShrinkageMatrix_allOnes`).
2. **Sign convention in relative optimality error (`arXiv:2012.10423v1`, L412)**: Example 3.1 prints
   `(\|A z^* - b - F\theta\| - \|A z^*_r - b - F\theta\|) / \|A z^* - b - F\theta\|`, which is
   nonpositive on feasible `z^*_r`; `relOptError` defines the nonnegative excess
   (`neg_relOptError_eq_source_ratio`).
-/

@[expose] public section

namespace Papers.arxiv_2012_10423

open scoped Matrix InnerProductSpace ComplexOrder

/-! ### 1. Feasibility preservation and soft-constraint slack shrinkage -/

section FeasibilityPreservation
variable {n_c n_e n_i ℓ n m n_zeta n_zeta_bar : ℕ}

/-- Phenomenon noted in Section 3.2 (L362–363): a full problem `\eqref{eq:pCLS-r}` can be feasible
while the reduced problem `\eqref{eq:v-star}` is infeasible for every `v : Fin m → ℝ`. -/
theorem exists_feasible_full_infeasible_reduced :
    ∃ (G : Matrix (Fin 1) (Fin 2) ℝ) (Q₂ : Matrix (Fin 2) (Fin 2) ℝ) (φ₀ : Fin 2 → ℝ)
      (Φ : Matrix (Fin 2) (Fin 1) ℝ) (g : Fin 1 → ℝ) (zBar : Fin 2 → ℝ),
      Φ.IsUnitaryCols ∧ (∃ s_f : Fin 2 → ℝ, (G * Q₂) *ᵥ s_f ≤ g - G *ᵥ zBar) ∧
        ¬ ∃ v : Fin 1 → ℝ, IsReducedFeasible G Q₂ Φ g (basePoint zBar Q₂ φ₀) v := by
  let G : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1]]
  let Q₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let φ₀ : Fin 2 → ℝ := ![0, 2]
  let Φ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![0]]
  let g : Fin 1 → ℝ := ![1]
  let zBar : Fin 2 → ℝ := 0
  refine ⟨G, Q₂, φ₀, Φ, g, zBar, ?_, ⟨0, by intro i; fin_cases i; simp [G, Q₂, g, zBar]⟩, ?_⟩
  · rw [Matrix.isUnitaryCols_iff]; ext a b
    fin_cases a; fin_cases b; simp [Φ, Matrix.mul_apply, Fin.sum_univ_two]
  · rintro ⟨v, hv⟩
    have h0 := (isReducedFeasible_basePoint_iff G Q₂ φ₀ Φ g zBar v).mp hv 0
    simp [G, Q₂, φ₀, Φ, g, zBar, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0

/-- **Approach 1a (`φ₀ = s_f`, L370–372).** If `s_f` is inequality-feasible for `\eqref{eq:pCLS-r}`,
setting `φ₀ = s_f` guarantees `v = 0` is feasible for `\eqref{eq:v-star}` and recovers
`zBar + Q₂ *ᵥ s_f`. -/
theorem isReducedFeasible_zero_of_feasible_point (G : Matrix (Fin n_i) (Fin ℓ) ℝ)
    (Q₂ : Matrix (Fin ℓ) (Fin n) ℝ) (Φ : Matrix (Fin n) (Fin m) ℝ) (g : Fin n_i → ℝ)
    (zBar : Fin ℓ → ℝ) {s_f : Fin n → ℝ} (hs_f : (G * Q₂) *ᵥ s_f ≤ g - G *ᵥ zBar) :
    IsReducedFeasible G Q₂ Φ g (basePoint zBar Q₂ s_f) 0 ∧
      liftReducedSol Q₂ Φ (basePoint zBar Q₂ s_f) 0 = zBar + Q₂ *ᵥ s_f :=
  ⟨by rwa [isReducedFeasible_basePoint_iff, basisLift_zero], by simp [basePoint_def]⟩

/-- **Approach 1b (`\eqref{eq:s-basis-feas}`, L375).** Feasibility-preserving `(m + 1)`-variable
parameterization `s = s_f + v₀ • (sBar_m - s_f) + Φ *ᵥ v`. -/
def basisFeasLift (s_f sBar_m : Fin n → ℝ) (Φ : Matrix (Fin n) (Fin m) ℝ) (v₀ : ℝ)
    (v : Fin m → ℝ) : Fin n → ℝ := s_f + v₀ • (sBar_m - s_f) + Φ *ᵥ v
/-- Definitional formula for `basisFeasLift`. -/
theorem basisFeasLift_def (s_f sBar_m : Fin n → ℝ) (Φ : Matrix (Fin n) (Fin m) ℝ) (v₀ : ℝ)
    (v : Fin m → ℝ) : basisFeasLift s_f sBar_m Φ v₀ v = s_f + v₀ • (sBar_m - s_f) + Φ *ᵥ v := rfl
@[simp, grind =]
theorem basisFeasLift_zero_zero (s_f sBar_m : Fin n → ℝ) (Φ : Matrix (Fin n) (Fin m) ℝ) :
    basisFeasLift s_f sBar_m Φ 0 0 = s_f := by simp [basisFeasLift_def]
@[simp, grind =]
theorem basisFeasLift_one (s_f sBar_m : Fin n → ℝ) (Φ : Matrix (Fin n) (Fin m) ℝ) (v : Fin m → ℝ) :
    basisFeasLift s_f sBar_m Φ 1 v = basisLift sBar_m Φ v := by
  rw [basisFeasLift_def, basisLift_def, one_smul, add_sub_cancel]

/-- Augmented `n × (Fin 1 ⊕ Fin m)` basis matrix `[sBar_m - s_f | Φ]` bundling
`\eqref{eq:s-basis-feas}` as an `(m + 1)`-column affine basis centered at `s_f`. -/
def augmentedFeasBasis (s_f sBar_m : Fin n → ℝ) (Φ : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n) (Fin 1 ⊕ Fin m) ℝ :=
  Matrix.of fun j k ↦ Sum.elim (fun _ ↦ sBar_m j - s_f j) (fun i ↦ Φ j i) k
/-- Definitional formula for `augmentedFeasBasis`. -/
theorem augmentedFeasBasis_def (s_f sBar_m : Fin n → ℝ) (Φ : Matrix (Fin n) (Fin m) ℝ) :
    augmentedFeasBasis s_f sBar_m Φ =
      Matrix.of fun j k ↦ Sum.elim (fun _ ↦ sBar_m j - s_f j) (fun i ↦ Φ j i) k := rfl
/-- Bundled `Fin 1 ⊕ Fin m` action of `augmentedFeasBasis` matches `basisFeasLift`. -/
theorem augmentedFeasBasis_mulVec_eq_basisFeasLift (s_f sBar_m : Fin n → ℝ)
    (Φ : Matrix (Fin n) (Fin m) ℝ) (w : Fin 1 ⊕ Fin m → ℝ) :
    s_f + augmentedFeasBasis s_f sBar_m Φ *ᵥ w =
      basisFeasLift s_f sBar_m Φ (w (Sum.inl 0)) (fun i ↦ w (Sum.inr i)) := by
  ext j
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, augmentedFeasBasis_def, Matrix.of_apply,
    Fintype.sum_sum_type, Fin.sum_univ_one, Sum.elim_inl, Sum.elim_inr, basisFeasLift_def,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- **Full column rank of the augmented feasibility basis `[sBar_m - s_f | Φ]`.**
`augmentedFeasBasis s_f sBar_m Φ` has full column rank `1 + m` if and only if `Φ` has full
column rank `m` and `sBar_m - s_f` does not lie in `Set.range Φ.mulVec`. -/
theorem rank_augmentedFeasBasis_eq_iff (s_f sBar_m : Fin n → ℝ) (Φ : Matrix (Fin n) (Fin m) ℝ) :
    (augmentedFeasBasis s_f sBar_m Φ).rank = 1 + m ↔
      Φ.rank = m ∧ sBar_m - s_f ∉ Set.range Φ.mulVec := by
  have hcard : Fintype.card (Fin 1 ⊕ Fin m) = 1 + m := by simp
  rw [← hcard, Matrix.rank_eq_card_iff_mulVec_injective, rank_eq_width_iff_mulVec_injective]
  have hmul (w : Fin 1 ⊕ Fin m → ℝ) :
      augmentedFeasBasis s_f sBar_m Φ *ᵥ w =
        w (Sum.inl 0) • (sBar_m - s_f) + Φ *ᵥ (fun i ↦ w (Sum.inr i)) := by
    have h := augmentedFeasBasis_mulVec_eq_basisFeasLift s_f sBar_m Φ w
    rw [basisFeasLift_def, add_assoc] at h
    exact add_left_cancel h
  refine ⟨fun hinj ↦ ⟨fun v₁ v₂ hv ↦ ?_, ?_⟩, fun ⟨hΦ, hNotMem⟩ w₁ w₂ hw ↦ ?_⟩
  · have hEq : augmentedFeasBasis s_f sBar_m Φ *ᵥ Sum.elim (0 : Fin 1 → ℝ) v₁ =
        augmentedFeasBasis s_f sBar_m Φ *ᵥ Sum.elim (0 : Fin 1 → ℝ) v₂ := by
      simp [hmul, hv]
    ext i; exact congrFun (hinj hEq) (Sum.inr i)
  · rintro ⟨v, hv⟩
    have hEq : augmentedFeasBasis s_f sBar_m Φ *ᵥ Sum.elim (fun _ ↦ 1) (-v) =
        augmentedFeasBasis s_f sBar_m Φ *ᵥ (0 : Fin 1 ⊕ Fin m → ℝ) := by
      rw [hmul, hmul]
      change (1 : ℝ) • (sBar_m - s_f) + Φ *ᵥ (-v) = (0 : ℝ) • (sBar_m - s_f) + Φ *ᵥ 0
      rw [one_smul, zero_smul, zero_add, Matrix.mulVec_zero, Matrix.mulVec_neg, hv, add_neg_cancel]
    have h0 := congrFun (hinj hEq) (Sum.inl 0); simp at h0
  · let w : Fin 1 ⊕ Fin m → ℝ := w₁ - w₂
    have hw0 : augmentedFeasBasis s_f sBar_m Φ *ᵥ w = 0 := by rw [Matrix.mulVec_sub, hw, sub_self]
    rw [hmul] at hw0
    by_cases h0 : w (Sum.inl 0) = 0
    · have hv : (fun i ↦ w (Sum.inr i)) = 0 := hΦ (by simpa [h0] using hw0)
      ext (i | j)
      · rw [Fin.eq_zero i]; exact sub_eq_zero.mp h0
      · exact sub_eq_zero.mp (congrFun hv j)
    · exfalso; apply hNotMem
      refine ⟨-((w (Sum.inl 0))⁻¹ • (fun i ↦ w (Sum.inr i))), ?_⟩
      have h1 : (w (Sum.inl 0))⁻¹ • (w (Sum.inl 0) • (sBar_m - s_f) +
          Φ *ᵥ (fun i ↦ w (Sum.inr i))) = 0 := by rw [hw0, smul_zero]
      rw [smul_add, smul_smul, inv_mul_cancel₀ h0, one_smul, ← Matrix.mulVec_smul] at h1
      rw [Matrix.mulVec_neg]
      exact (eq_neg_of_add_eq_zero_left h1).symm

/-- If `s_f` satisfies `\eqref{eq:pCLS-ineq-r}`, `basisFeasLift` is feasible at `(0, 0)` and its
infimum cost over feasible `(v₀, v)` is at most `reducedClsCost` at any PCA-feasible `v`. -/
theorem basisFeasLift_feasible_and_dominates_pca (A : Matrix (Fin n_c) (Fin ℓ) ℝ)
    (G : Matrix (Fin n_i) (Fin ℓ) ℝ) (Q₂ : Matrix (Fin ℓ) (Fin n) ℝ) {s_f : Fin n → ℝ}
    (sBar_m : Fin n → ℝ) (Φ : Matrix (Fin n) (Fin m) ℝ) (b : Fin n_c → ℝ) (g : Fin n_i → ℝ)
    (zBar : Fin ℓ → ℝ) (hs_f : (G * Q₂) *ᵥ s_f ≤ g - G *ᵥ zBar) :
    (G * Q₂) *ᵥ basisFeasLift s_f sBar_m Φ 0 0 ≤ g - G *ᵥ zBar ∧
      ∀ v : Fin m → ℝ, IsReducedFeasible G Q₂ Φ g (basePoint zBar Q₂ sBar_m) v →
        sInf ((fun p : ℝ × (Fin m → ℝ) ↦
            elimClsCost A Q₂ b zBar (basisFeasLift s_f sBar_m Φ p.1 p.2)) ''
          {p | (G * Q₂) *ᵥ basisFeasLift s_f sBar_m Φ p.1 p.2 ≤ g - G *ᵥ zBar}) ≤
          reducedClsCost A Q₂ Φ b (basePoint zBar Q₂ sBar_m) v := by
  refine ⟨by simpa using hs_f, fun v hv ↦ ?_⟩
  have hBdd : BddBelow
      ((fun p : ℝ × (Fin m → ℝ) ↦
          elimClsCost A Q₂ b zBar (basisFeasLift s_f sBar_m Φ p.1 p.2)) ''
        {p | (G * Q₂) *ᵥ basisFeasLift s_f sBar_m Φ p.1 p.2 ≤ g - G *ᵥ zBar}) :=
    ⟨0, by
      rintro _ ⟨p, _, rfl⟩; dsimp only
      rw [elimClsCost_eq_pclsCost_lift]; exact pclsCost_nonneg _ _ _⟩
  rw [reducedClsCost_eq_elimClsCost]
  refine csInf_le hBdd ⟨(1, v), ?_, by simp⟩
  simpa only [Set.mem_ofPred_eq, basisFeasLift_one] using
    (isReducedFeasible_basePoint_iff G Q₂ sBar_m Φ g zBar v).mp hv

/-- Soft-constraint matrix condition from L388: every row of `V_g` has one strictly positive entry
and all other entries in that row equal to zero. -/
def HasOnePosPerRow (V_g : Matrix (Fin n_i) (Fin n_zeta) ℝ) : Prop :=
  ∀ r : Fin n_i, ∃ c : Fin n_zeta, 0 < V_g r c ∧ ∀ c' : Fin n_zeta, c' ≠ c → V_g r c' = 0
/-- Definitional characterization of `HasOnePosPerRow`. -/
theorem hasOnePosPerRow_def (V_g : Matrix (Fin n_i) (Fin n_zeta) ℝ) :
    HasOnePosPerRow V_g ↔
      ∀ r : Fin n_i, ∃ c : Fin n_zeta, 0 < V_g r c ∧ ∀ c' : Fin n_zeta, c' ≠ c → V_g r c' = 0 :=
  Iff.rfl
/-- Under `HasOnePosPerRow`, each row has a unique strictly positive entry. -/
theorem HasOnePosPerRow.existsUnique_pos {V_g : Matrix (Fin n_i) (Fin n_zeta) ℝ}
    (hV : HasOnePosPerRow V_g) (r : Fin n_i) : ∃! c : Fin n_zeta, 0 < V_g r c := by
  obtain ⟨c, hpos, hzero⟩ := hV r
  exact ⟨c, hpos, fun c' hc' ↦ by_contra fun hne ↦ hc'.ne' (hzero c' hne)⟩
/-- Entrywise nonnegativity with at least one strictly positive entry in every row. -/
def HasNonnegRowPos (V : Matrix (Fin n_i) (Fin n_zeta) ℝ) : Prop :=
  (∀ r c, 0 ≤ V r c) ∧ ∀ r : Fin n_i, ∃ c : Fin n_zeta, 0 < V r c
/-- Definitional characterization of `HasNonnegRowPos`. -/
theorem hasNonnegRowPos_def (V : Matrix (Fin n_i) (Fin n_zeta) ℝ) :
    HasNonnegRowPos V ↔ (∀ r c, 0 ≤ V r c) ∧ ∀ r : Fin n_i, ∃ c : Fin n_zeta, 0 < V r c := Iff.rfl
/-- Every matrix satisfying `HasOnePosPerRow` satisfies `HasNonnegRowPos`. -/
theorem HasOnePosPerRow.hasNonnegRowPos {V_g : Matrix (Fin n_i) (Fin n_zeta) ℝ}
    (hV : HasOnePosPerRow V_g) : HasNonnegRowPos V_g := by
  refine ⟨fun r c' ↦ ?_, fun r ↦ let ⟨c, hpos, _⟩ := hV r; ⟨c, hpos⟩⟩
  obtain ⟨c, hpos, hzero⟩ := hV r
  rcases eq_or_ne c' c with rfl | hne
  · exact hpos.le
  · rw [hzero c' hne]

/-- Full-space soft inequality constraint `G *ᵥ z ≤ g + V_g *ᵥ ζ` (`\eqref{eq:pCLS-ineq-soft}`). -/
def IsSoftFeasible (G : Matrix (Fin n_i) (Fin ℓ) ℝ) (g : Fin n_i → ℝ)
    (V_g : Matrix (Fin n_i) (Fin n_zeta) ℝ) (z : Fin ℓ → ℝ) (ζ : Fin n_zeta → ℝ) : Prop :=
  G *ᵥ z ≤ g + V_g *ᵥ ζ
/-- Definitional characterization of `IsSoftFeasible`. -/
theorem isSoftFeasible_def (G : Matrix (Fin n_i) (Fin ℓ) ℝ) (g : Fin n_i → ℝ)
    (V_g : Matrix (Fin n_i) (Fin n_zeta) ℝ) (z : Fin ℓ → ℝ) (ζ : Fin n_zeta → ℝ) :
    IsSoftFeasible G g V_g z ζ ↔ G *ᵥ z ≤ g + V_g *ᵥ ζ := Iff.rfl
@[simp, grind =]
theorem isSoftFeasible_iff {G : Matrix (Fin n_i) (Fin ℓ) ℝ} {g : Fin n_i → ℝ}
    {V_g : Matrix (Fin n_i) (Fin n_zeta) ℝ} {z : Fin ℓ → ℝ} {ζ : Fin n_zeta → ℝ} :
    IsSoftFeasible G g V_g z ζ ↔ G *ᵥ z ≤ g + V_g *ᵥ ζ := Iff.rfl

/-- Block-matrix slack-penalized CLS objective (`\eqref{eq:pCLS-cost-soft}`, L390) with diagonal
slack weight matrix `Matrix.diagonal w_zeta`. -/
noncomputable def softClsCost (A : Matrix (Fin n_c) (Fin ℓ) ℝ) (b : Fin n_c → ℝ)
    (w_zeta : Fin n_zeta → ℝ) (z : Fin ℓ → ℝ) (ζ : Fin n_zeta → ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ‖WithLp.toLp 2
      (Matrix.fromBlocks A 0 0 (Matrix.diagonal w_zeta) *ᵥ Sum.elim z ζ - Sum.elim b 0)‖ ^ 2
/-- Definitional formula for `softClsCost`. -/
theorem softClsCost_def (A : Matrix (Fin n_c) (Fin ℓ) ℝ) (b : Fin n_c → ℝ)
    (w_zeta : Fin n_zeta → ℝ) (z : Fin ℓ → ℝ) (ζ : Fin n_zeta → ℝ) :
    softClsCost A b w_zeta z ζ =
      (1 / 2 : ℝ) * ‖WithLp.toLp 2
        (Matrix.fromBlocks A 0 0 (Matrix.diagonal w_zeta) *ᵥ Sum.elim z ζ - Sum.elim b 0)‖ ^ 2 :=
  rfl
/-- Orthogonal block decoupling of `softClsCost` into `pclsCost A b z` plus half squared weighted
slack norm. -/
theorem softClsCost_eq_pclsCost_add (A : Matrix (Fin n_c) (Fin ℓ) ℝ) (b : Fin n_c → ℝ)
    (w_zeta : Fin n_zeta → ℝ) (z : Fin ℓ → ℝ) (ζ : Fin n_zeta → ℝ) :
    softClsCost A b w_zeta z ζ =
      pclsCost A b z + (1 / 2 : ℝ) * ‖WithLp.toLp 2 (Matrix.diagonal w_zeta *ᵥ ζ)‖ ^ 2 := by
  rw [softClsCost_def, pclsCost_def, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, mul_add]
  congr 1 <;> [congr 1; congr 1] <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
  · simp [Matrix.fromBlocks_mulVec]
  · simp [Matrix.fromBlocks_mulVec]
@[simp, grind =]
theorem softClsCost_zero_slack (A : Matrix (Fin n_c) (Fin ℓ) ℝ) (b : Fin n_c → ℝ)
    (w_zeta : Fin n_zeta → ℝ) (z : Fin ℓ → ℝ) :
    softClsCost A b w_zeta z 0 = pclsCost A b z := by simp [softClsCost_eq_pclsCost_add]

/-- Reduced soft inequality constraint `(G * Q₂ * Φ) *ᵥ v ≤ g - G *ᵥ z₀ + V_g *ᵥ ζ`
(`\eqref{eq:pCLS-ineq-r-v-soft}`, L395). -/
def IsSoftReducedFeasible (G : Matrix (Fin n_i) (Fin ℓ) ℝ) (Q₂ : Matrix (Fin ℓ) (Fin n) ℝ)
    (Φ : Matrix (Fin n) (Fin m) ℝ) (g : Fin n_i → ℝ) (z₀ : Fin ℓ → ℝ)
    (V_g : Matrix (Fin n_i) (Fin n_zeta) ℝ) (v : Fin m → ℝ) (ζ : Fin n_zeta → ℝ) : Prop :=
  (G * Q₂ * Φ) *ᵥ v ≤ g - G *ᵥ z₀ + V_g *ᵥ ζ
/-- Definitional characterization of `IsSoftReducedFeasible`. -/
theorem isSoftReducedFeasible_def (G : Matrix (Fin n_i) (Fin ℓ) ℝ) (Q₂ : Matrix (Fin ℓ) (Fin n) ℝ)
    (Φ : Matrix (Fin n) (Fin m) ℝ) (g : Fin n_i → ℝ) (z₀ : Fin ℓ → ℝ)
    (V_g : Matrix (Fin n_i) (Fin n_zeta) ℝ) (v : Fin m → ℝ) (ζ : Fin n_zeta → ℝ) :
    IsSoftReducedFeasible G Q₂ Φ g z₀ V_g v ζ ↔ (G * Q₂ * Φ) *ᵥ v ≤ g - G *ᵥ z₀ + V_g *ᵥ ζ :=
  Iff.rfl
@[simp, grind =]
theorem isSoftReducedFeasible_iff {G : Matrix (Fin n_i) (Fin ℓ) ℝ} {Q₂ : Matrix (Fin ℓ) (Fin n) ℝ}
    {Φ : Matrix (Fin n) (Fin m) ℝ} {g : Fin n_i → ℝ} {z₀ : Fin ℓ → ℝ}
    {V_g : Matrix (Fin n_i) (Fin n_zeta) ℝ} {v : Fin m → ℝ} {ζ : Fin n_zeta → ℝ} :
    IsSoftReducedFeasible G Q₂ Φ g z₀ V_g v ζ ↔ (G * Q₂ * Φ) *ᵥ v ≤ g - G *ᵥ z₀ + V_g *ᵥ ζ :=
  Iff.rfl
/-- Equivalence between `\eqref{eq:pCLS-ineq-r-v-soft}` and `\eqref{eq:pCLS-ineq-soft}` on
`liftReducedSol Q₂ Φ z₀ v`. -/
theorem isSoftReducedFeasible_iff_isSoftFeasible (G : Matrix (Fin n_i) (Fin ℓ) ℝ)
    (Q₂ : Matrix (Fin ℓ) (Fin n) ℝ) (Φ : Matrix (Fin n) (Fin m) ℝ) (g : Fin n_i → ℝ)
    (z₀ : Fin ℓ → ℝ) (V_g : Matrix (Fin n_i) (Fin n_zeta) ℝ) (v : Fin m → ℝ)
    (ζ : Fin n_zeta → ℝ) :
    IsSoftReducedFeasible G Q₂ Φ g z₀ V_g v ζ ↔
      IsSoftFeasible G g V_g (liftReducedSol Q₂ Φ z₀ v) ζ := by
  rw [isSoftReducedFeasible_iff, isSoftFeasible_iff, liftReducedSol_def]
  constructor <;> intro h i
  · have hi := h i; rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢; linarith
  · have hi := h i; rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hi
    simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢; linarith

/-- **Universal soft-constraint feasibility under `HasNonnegRowPos`.** Whenever `V` is entrywise
nonnegative with a strictly positive entry in every row, every `v : Fin m → ℝ` admits `ζ ≥ 0`
satisfying `IsSoftReducedFeasible G Q₂ Φ g z₀ V v ζ`. -/
theorem exists_nonneg_slack_of_hasNonnegRowPos (G : Matrix (Fin n_i) (Fin ℓ) ℝ)
    (Q₂ : Matrix (Fin ℓ) (Fin n) ℝ) (Φ : Matrix (Fin n) (Fin m) ℝ) (g : Fin n_i → ℝ)
    (z₀ : Fin ℓ → ℝ) {V : Matrix (Fin n_i) (Fin n_zeta) ℝ} (hV : HasNonnegRowPos V)
    (v : Fin m → ℝ) :
    ∃ ζ : Fin n_zeta → ℝ, 0 ≤ ζ ∧ IsSoftReducedFeasible G Q₂ Φ g z₀ V v ζ := by
  obtain ⟨hNonneg, hRowPos⟩ := hV; choose col hcol using hRowPos
  let viol : Fin n_i → ℝ := fun r ↦ max 0 (((G * Q₂ * Φ) *ᵥ v) r - (g - G *ᵥ z₀) r)
  let α : Fin n_i → ℝ := fun r ↦ viol r / V r (col r)
  have hα : ∀ r, 0 ≤ α r := fun r ↦ div_nonneg (le_max_left _ _) (hcol r).le
  let ζ : Fin n_zeta → ℝ := ∑ r : Fin n_i, Pi.single (col r) (α r)
  refine ⟨ζ, fun c ↦ ?_, fun r ↦ ?_⟩
  · simp only [ζ, Finset.sum_apply, Pi.zero_apply]
    refine Finset.sum_nonneg fun r _ ↦ ?_
    by_cases h : c = col r <;> simp [h, hα r]
  · have hsum : (V *ᵥ ζ) r = ∑ r' : Fin n_i, V r (col r') * α r' := by
      have hr := congrFun (map_sum V.mulVecLin (fun r' ↦ Pi.single (col r') (α r')) Finset.univ) r
      simp only [Matrix.coe_mulVecLin, Finset.sum_apply] at hr; rw [hr]
      refine Finset.sum_congr rfl fun r' _ ↦ ?_
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hge : viol r ≤ (V *ᵥ ζ) r := by
      rw [hsum, ← mul_div_cancel₀ (viol r) (hcol r).ne']
      exact Finset.single_le_sum (fun r' _ ↦ mul_nonneg (hNonneg r (col r')) (hα r'))
        (Finset.mem_univ r)
    have hmax : ((G * Q₂ * Φ) *ᵥ v) r - (g - G *ᵥ z₀) r ≤ viol r := le_max_right _ _
    simp only [Pi.add_apply]; linarith

/-- **Universal soft-constraint feasibility under `HasOnePosPerRow`
(`\eqref{eq:pCLS-ineq-r-v-soft}`).** -/
theorem exists_nonneg_slack_of_hasOnePosPerRow (G : Matrix (Fin n_i) (Fin ℓ) ℝ)
    (Q₂ : Matrix (Fin ℓ) (Fin n) ℝ) (Φ : Matrix (Fin n) (Fin m) ℝ) (g : Fin n_i → ℝ)
    (z₀ : Fin ℓ → ℝ) {V_g : Matrix (Fin n_i) (Fin n_zeta) ℝ} (hV : HasOnePosPerRow V_g)
    (v : Fin m → ℝ) :
    ∃ ζ : Fin n_zeta → ℝ, 0 ≤ ζ ∧ IsSoftReducedFeasible G Q₂ Φ g z₀ V_g v ζ :=
  exists_nonneg_slack_of_hasNonnegRowPos G Q₂ Φ g z₀ hV.hasNonnegRowPos v

/-- Predicate for `{0, 1}`-valued real matrices (`E_ζ ∈ {0, 1}^{n_ζ × \bar n_ζ}`, L399). -/
def IsBinaryMatrix {p q : ℕ} (E : Matrix (Fin p) (Fin q) ℝ) : Prop :=
  ∀ r c, E r c = 0 ∨ E r c = 1
/-- Definitional characterization of `IsBinaryMatrix`. -/
theorem isBinaryMatrix_def {p q : ℕ} (E : Matrix (Fin p) (Fin q) ℝ) :
    IsBinaryMatrix E ↔ ∀ r c, E r c = 0 ∨ E r c = 1 := Iff.rfl
/-- Binary slack-shrinkage matrix predicate (`L399–400`): `E_zeta` has `{0, 1}` entries, every row
is assigned to at least one shrunk slack (`∃ c, E_zeta r c = 1`), and every shrunk slack column is
nonzero. -/
def IsSlackShrinkageMatrix (E_zeta : Matrix (Fin n_zeta) (Fin n_zeta_bar) ℝ) : Prop :=
  IsBinaryMatrix E_zeta ∧ (∀ r : Fin n_zeta, ∃ c : Fin n_zeta_bar, E_zeta r c = 1) ∧
    (∀ c : Fin n_zeta_bar, ∃ r : Fin n_zeta, E_zeta r c ≠ 0)
/-- Definitional characterization of `IsSlackShrinkageMatrix`. -/
theorem isSlackShrinkageMatrix_def (E_zeta : Matrix (Fin n_zeta) (Fin n_zeta_bar) ℝ) :
    IsSlackShrinkageMatrix E_zeta ↔
      IsBinaryMatrix E_zeta ∧ (∀ r : Fin n_zeta, ∃ c : Fin n_zeta_bar, E_zeta r c = 1) ∧
        (∀ c : Fin n_zeta_bar, ∃ r : Fin n_zeta, E_zeta r c ≠ 0) := Iff.rfl
/-- Single-slack shrinkage column vector `E_ζ = [1 … 1]' : Matrix (Fin n_zeta) (Fin 1) ℝ` (L400). -/
def allOnesSlackShrinkage (n_zeta : ℕ) : Matrix (Fin n_zeta) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
/-- Definitional formula for `allOnesSlackShrinkage`. -/
theorem allOnesSlackShrinkage_def (n_zeta : ℕ) :
    allOnesSlackShrinkage n_zeta = Matrix.of fun _ _ ↦ 1 := rfl
@[simp, grind =]
theorem allOnesSlackShrinkage_apply (n_zeta : ℕ) (r : Fin n_zeta) (c : Fin 1) :
    allOnesSlackShrinkage n_zeta r c = 1 := rfl
/-- For `0 < n_zeta`, `allOnesSlackShrinkage n_zeta` satisfies `IsSlackShrinkageMatrix`. -/
theorem isSlackShrinkageMatrix_allOnes (h : 0 < n_zeta) :
    IsSlackShrinkageMatrix (allOnesSlackShrinkage n_zeta) :=
  ⟨fun _ _ ↦ Or.inr rfl, fun _ ↦ ⟨0, rfl⟩, fun _ ↦ ⟨⟨0, h⟩, one_ne_zero⟩⟩
/-- Right-multiplying `V_g` by any binary matrix `E_zeta` with at least one `1` in every row
preserves `HasNonnegRowPos`. -/
theorem hasNonnegRowPos_mul_of_row_one {V_g : Matrix (Fin n_i) (Fin n_zeta) ℝ}
    (hV : HasNonnegRowPos V_g) {E_zeta : Matrix (Fin n_zeta) (Fin n_zeta_bar) ℝ}
    (hBin : IsBinaryMatrix E_zeta) (hRow : ∀ r : Fin n_zeta, ∃ c : Fin n_zeta_bar, E_zeta r c = 1) :
    HasNonnegRowPos (V_g * E_zeta) := by
  have hENonneg : ∀ s c, 0 ≤ E_zeta s c := fun s c ↦ by
    rcases hBin s c with h0 | h1
    · simp [h0]
    · simp [h1]
  refine ⟨fun r c ↦ ?_, fun r ↦ ?_⟩
  · rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (hV.1 r s) (hENonneg s c)
  · obtain ⟨s, hs⟩ := hV.2 r; obtain ⟨c, hc⟩ := hRow s; refine ⟨c, ?_⟩; rw [Matrix.mul_apply]
    have hle : V_g r s * E_zeta s c ≤ ∑ s' : Fin n_zeta, V_g r s' * E_zeta s' c :=
      Finset.single_le_sum (fun s' _ ↦ mul_nonneg (hV.1 r s') (hENonneg s' c)) (Finset.mem_univ s)
    rw [hc, mul_one] at hle; exact hs.trans_le hle
/-- **Universal soft-constraint feasibility under slack shrinkage `V_g * E_zeta` (L399–401).** -/
theorem exists_nonneg_shrunk_slack_of_hasOnePosPerRow (G : Matrix (Fin n_i) (Fin ℓ) ℝ)
    (Q₂ : Matrix (Fin ℓ) (Fin n) ℝ) (Φ : Matrix (Fin n) (Fin m) ℝ) (g : Fin n_i → ℝ)
    (z₀ : Fin ℓ → ℝ) {V_g : Matrix (Fin n_i) (Fin n_zeta) ℝ} (hV : HasOnePosPerRow V_g)
    {E_zeta : Matrix (Fin n_zeta) (Fin n_zeta_bar) ℝ} (hBin : IsBinaryMatrix E_zeta)
    (hRow : ∀ r : Fin n_zeta, ∃ c : Fin n_zeta_bar, E_zeta r c = 1) (v : Fin m → ℝ) :
    ∃ ζBar : Fin n_zeta_bar → ℝ,
      0 ≤ ζBar ∧ IsSoftReducedFeasible G Q₂ Φ g z₀ (V_g * E_zeta) v ζBar :=
  exists_nonneg_slack_of_hasNonnegRowPos G Q₂ Φ g z₀
    (hasNonnegRowPos_mul_of_row_one hV.hasNonnegRowPos hBin hRow) v
/-- Sharpness witness for L399–400: a binary `2 × 1` matrix `E_zeta` with nonzero columns but a zero
row allows `V_g * E_zeta` to lose soft-constraint feasibility even when `HasOnePosPerRow V_g`. -/
theorem exists_infeasible_shrunk_slack_of_zero_row :
    ∃ (G : Matrix (Fin 2) (Fin 1) ℝ) (Q₂ : Matrix (Fin 1) (Fin 1) ℝ)
      (Φ : Matrix (Fin 1) (Fin 1) ℝ) (g : Fin 2 → ℝ) (z₀ : Fin 1 → ℝ)
      (V_g : Matrix (Fin 2) (Fin 2) ℝ) (E_zeta : Matrix (Fin 2) (Fin 1) ℝ) (v : Fin 1 → ℝ),
      HasOnePosPerRow V_g ∧ IsBinaryMatrix E_zeta ∧
        (∀ c : Fin 1, ∃ r : Fin 2, E_zeta r c ≠ 0) ∧
        ¬ ∃ ζBar : Fin 1 → ℝ, IsSoftReducedFeasible G Q₂ Φ g z₀ (V_g * E_zeta) v ζBar := by
  let G : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(0 : ℝ)], ![1]]
  let V_g : Matrix (Fin 2) (Fin 2) ℝ := 1
  let E_zeta : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![0]]
  refine ⟨G, 1, 1, 0, 0, V_g, E_zeta, ![1], ?_, ?_, ?_, ?_⟩
  · intro r; exact ⟨r, by simp [V_g], fun c' hc' ↦ Matrix.one_apply_ne (Ne.symm hc')⟩
  · intro r c; fin_cases r <;> fin_cases c <;> simp [E_zeta]
  · intro c; fin_cases c; exact ⟨0, by simp [E_zeta]⟩
  · rintro ⟨ζBar, hFeas⟩
    have h1 := hFeas 1; simp [G, V_g, E_zeta, Matrix.mulVec, dotProduct] at h1; linarith

/-- **Extended QR bridge for soft-constrained reduced CLS (`\eqref{eq:extQR}`,
`\eqref{eq:pCLS-ineq-soft}`, `\eqref{eq:pCLS-cost-soft}`, `\eqref{eq:pCLS-ineq-r-v-soft}`).**
Under QR equality elimination `Cᵀ = Q₁ * R₁`, any reduced lift
`z = liftReducedSol Q₂ Φ (basePoint (zBar Q₁ R₁ e) Q₂ φ₀) v` satisfies:
1. `[C 0]` admits an extended orthogonal QR factorization via `extQR_factorization`;
2. `[C 0] *ᵥ Sum.elim z ζ = e` holds automatically for every slack `ζ : Fin n_zeta → ℝ`;
3. `IsSoftFeasible G g V_g z ζ ↔ IsSoftReducedFeasible G Q₂ Φ z₀ V_g v ζ`, and `softClsCost`
   splits into `reducedClsCost` plus the weighted slack penalty;
4. `HasOnePosPerRow V_g` guarantees `∃ ζ ≥ 0` satisfying both `[C 0] *ᵥ Sum.elim z ζ = e` and
   `IsSoftFeasible G g V_g z ζ`. -/
theorem softPCLS_extQR_bridge {A : Matrix (Fin n_c) (Fin ℓ) ℝ}
    {C : Matrix (Fin n_e) (Fin ℓ) ℝ} {G : Matrix (Fin n_i) (Fin ℓ) ℝ}
    {Q₁ : Matrix (Fin ℓ) (Fin n_e) ℝ} {Q₂ : Matrix (Fin ℓ) (Fin n) ℝ}
    {R₁ : Matrix (Fin n_e) (Fin n_e) ℝ}
    (hQ₁ : Q₁ᵀ * Q₁ = 1) (hQ₁₂ : Q₁ᵀ * Q₂ = 0)
    (hproj : Q₁ * Q₁ᵀ + Q₂ * Q₂ᵀ = 1) (hR₁ : IsUnit R₁) (hCT : Cᵀ = Q₁ * R₁)
    (b : Fin n_c → ℝ) (e : Fin n_e → ℝ) (g : Fin n_i → ℝ)
    (w_zeta : Fin n_zeta → ℝ) (V_g : Matrix (Fin n_i) (Fin n_zeta) ℝ)
    (φ₀ : Fin n → ℝ) (Φ : Matrix (Fin n) (Fin m) ℝ) (v : Fin m → ℝ) :
    let z₀ := basePoint (zBar Q₁ R₁ e) Q₂ φ₀
    let z := liftReducedSol Q₂ Φ z₀ v
    (∃ (Q : Matrix (Fin ℓ) (Fin ℓ) ℝ) (R : Matrix (Fin ℓ) (Fin n_e) ℝ),
      let Q_ext : Matrix (Fin ℓ ⊕ Fin n_zeta) (Fin ℓ ⊕ Fin n_zeta) ℝ :=
        Matrix.fromBlocks Q 0 0 (1 : Matrix (Fin n_zeta) (Fin n_zeta) ℝ)
      Q_ext ∈ Matrix.unitaryGroup (Fin ℓ ⊕ Fin n_zeta) ℝ ∧
        (Matrix.fromCols C (0 : Matrix (Fin n_e) (Fin n_zeta) ℝ))ᵀ =
          Q_ext * Matrix.fromRows R (0 : Matrix (Fin n_zeta) (Fin n_e) ℝ)) ∧
    (∀ ζ : Fin n_zeta → ℝ,
      Matrix.fromCols C (0 : Matrix (Fin n_e) (Fin n_zeta) ℝ) *ᵥ Sum.elim z ζ = e ∧
      (IsSoftFeasible G g V_g z ζ ↔ IsSoftReducedFeasible G Q₂ Φ g z₀ V_g v ζ) ∧
      softClsCost A b w_zeta z ζ =
        reducedClsCost A Q₂ Φ b z₀ v +
          (1 / 2 : ℝ) * ‖WithLp.toLp 2 (Matrix.diagonal w_zeta *ᵥ ζ)‖ ^ 2) ∧
    (HasOnePosPerRow V_g →
      ∃ ζ : Fin n_zeta → ℝ, 0 ≤ ζ ∧
        Matrix.fromCols C (0 : Matrix (Fin n_e) (Fin n_zeta) ℝ) *ᵥ Sum.elim z ζ = e ∧
        IsSoftFeasible G g V_g z ζ) := by
  intro z₀ z
  have hz_eq : z = zOfS Q₁ Q₂ R₁ e (basisLift φ₀ Φ v) := by
    dsimp only [z, z₀]
    rw [liftReducedSol_basePoint, zOfS_def, add_comm]
  have heq : ∀ ζ : Fin n_zeta → ℝ,
      Matrix.fromCols C (0 : Matrix (Fin n_e) (Fin n_zeta) ℝ) *ᵥ Sum.elim z ζ = e := fun ζ ↦
    (fromCols_zero_mulVec_eq_iff hQ₁ hQ₁₂ hproj hR₁ hCT e z ζ).mpr ⟨basisLift φ₀ Φ v, hz_eq⟩
  refine ⟨?_, fun ζ ↦ ⟨heq ζ, ?_, ?_⟩, fun hV ↦ ?_⟩
  · obtain ⟨Q, hQ, R, _, _, hQR⟩ := Matrix.exists_qr_factorization Cᵀ
    exact ⟨Q, R, extQR_factorization hQ hQR⟩
  · exact (isSoftReducedFeasible_iff_isSoftFeasible G Q₂ Φ g z₀ V_g v ζ).symm
  · rw [softClsCost_eq_pclsCost_add, reducedClsCost_eq_pclsCost]
  · obtain ⟨ζ, hζ0, hred⟩ := exists_nonneg_slack_of_hasOnePosPerRow G Q₂ Φ g z₀ hV v
    exact ⟨ζ, hζ0, heq ζ, (isSoftReducedFeasible_iff_isSoftFeasible G Q₂ Φ g z₀ V_g v ζ).mp hred⟩

end FeasibilityPreservation

/-! ### 2. Validation metrics (`\label{ex:PCA-basis}`) and concrete `Fin 4 × Fin 3` witness -/

section ValidationMetricsAndWitness
variable {n_c n_i ℓ p : ℕ}

/-- Relative optimality excess `(‖A *ᵥ zStar_r - b - F *ᵥ θ‖₂ - ‖A *ᵥ zStar - b - F *ᵥ θ‖₂) /
‖A *ᵥ zStar - b - F *ᵥ θ‖₂` (`\label{ex:PCA-basis}`, L412, nonnegative convention). -/
noncomputable def relOptError (A : Matrix (Fin n_c) (Fin ℓ) ℝ) (b : Fin n_c → ℝ)
    (F : Matrix (Fin n_c) (Fin p) ℝ) (θ : Fin p → ℝ) (zStar zStar_r : Fin ℓ → ℝ) : ℝ :=
  (‖WithLp.toLp 2 (A *ᵥ zStar_r - b - F *ᵥ θ)‖ - ‖WithLp.toLp 2 (A *ᵥ zStar - b - F *ᵥ θ)‖) /
    ‖WithLp.toLp 2 (A *ᵥ zStar - b - F *ᵥ θ)‖
/-- Definitional formula for `relOptError`. -/
theorem relOptError_def (A : Matrix (Fin n_c) (Fin ℓ) ℝ) (b : Fin n_c → ℝ)
    (F : Matrix (Fin n_c) (Fin p) ℝ) (θ : Fin p → ℝ) (zStar zStar_r : Fin ℓ → ℝ) :
    relOptError A b F θ zStar zStar_r =
      (‖WithLp.toLp 2 (A *ᵥ zStar_r - b - F *ᵥ θ)‖ -
        ‖WithLp.toLp 2 (A *ᵥ zStar - b - F *ᵥ θ)‖) /
        ‖WithLp.toLp 2 (A *ᵥ zStar - b - F *ᵥ θ)‖ := rfl
/-- Negating `relOptError` recovers the literal signed difference printed in L412. -/
theorem neg_relOptError_eq_source_ratio (A : Matrix (Fin n_c) (Fin ℓ) ℝ) (b : Fin n_c → ℝ)
    (F : Matrix (Fin n_c) (Fin p) ℝ) (θ : Fin p → ℝ) (zStar zStar_r : Fin ℓ → ℝ) :
    -relOptError A b F θ zStar zStar_r =
      (‖WithLp.toLp 2 (A *ᵥ zStar - b - F *ᵥ θ)‖ -
        ‖WithLp.toLp 2 (A *ᵥ zStar_r - b - F *ᵥ θ)‖) /
        ‖WithLp.toLp 2 (A *ᵥ zStar - b - F *ᵥ θ)‖ := by rw [relOptError_def]; ring
/-- When `zStar` minimizes `pclsCost A (b + F *ᵥ θ)` over feasible `z`, `zStar_r` is feasible, and
`A *ᵥ zStar - b - F *ᵥ θ ≠ 0`, `0 ≤ relOptError A b F θ zStar zStar_r`. -/
theorem relOptError_nonneg_of_feasible {S_feas : Set (Fin ℓ → ℝ)} (A : Matrix (Fin n_c) (Fin ℓ) ℝ)
    (b : Fin n_c → ℝ) (F : Matrix (Fin n_c) (Fin p) ℝ) (θ : Fin p → ℝ)
    {zStar zStar_r : Fin ℓ → ℝ}
    (hMin : ∀ z ∈ S_feas, pclsCost A (b + F *ᵥ θ) zStar ≤ pclsCost A (b + F *ᵥ θ) z)
    (hz_r : zStar_r ∈ S_feas) (hRes : A *ᵥ zStar - b - F *ᵥ θ ≠ 0) :
    0 ≤ relOptError A b F θ zStar zStar_r := by
  have hle := hMin zStar_r hz_r
  rw [pclsCost_def, pclsCost_def, sub_add_eq_sub_sub, sub_add_eq_sub_sub] at hle
  have hnorm_le : ‖WithLp.toLp 2 (A *ᵥ zStar - b - F *ᵥ θ)‖ ≤
      ‖WithLp.toLp 2 (A *ᵥ zStar_r - b - F *ᵥ θ)‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  have hpos : 0 < ‖WithLp.toLp 2 (A *ᵥ zStar - b - F *ᵥ θ)‖ :=
    norm_pos_iff.mpr fun h0 ↦ hRes (by simpa using congrArg WithLp.ofLp h0)
  rw [relOptError_def]; exact div_nonneg (sub_nonneg.mpr hnorm_le) hpos.le

/-- Relative optimizer error `‖zStar - zStar_r‖₂ / ‖zStar‖₂` (`\label{ex:PCA-basis}`, L413). -/
noncomputable def relOptimizerError (zStar zStar_r : Fin ℓ → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (zStar - zStar_r)‖ / ‖WithLp.toLp 2 zStar‖
/-- Definitional formula for `relOptimizerError`. -/
theorem relOptimizerError_def (zStar zStar_r : Fin ℓ → ℝ) :
    relOptimizerError zStar zStar_r = ‖WithLp.toLp 2 (zStar - zStar_r)‖ / ‖WithLp.toLp 2 zStar‖ :=
  rfl
/-- `relOptimizerError` is nonnegative. -/
theorem relOptimizerError_nonneg (zStar zStar_r : Fin ℓ → ℝ) :
    0 ≤ relOptimizerError zStar zStar_r := div_nonneg (norm_nonneg _) (norm_nonneg _)
/-- For `zStar ≠ 0`, `relOptimizerError zStar zStar_r = 0` holds iff `zStar_r = zStar`. -/
theorem relOptimizerError_eq_zero_iff {zStar zStar_r : Fin ℓ → ℝ} (hz : zStar ≠ 0) :
    relOptimizerError zStar zStar_r = 0 ↔ zStar_r = zStar := by
  have hpos : 0 < ‖WithLp.toLp 2 zStar‖ :=
    norm_pos_iff.mpr fun h0 ↦ hz (by simpa using congrArg WithLp.ofLp h0)
  rw [relOptimizerError_def, div_eq_zero_iff, or_iff_left hpos.ne', norm_eq_zero]
  exact ⟨fun h ↦ (sub_eq_zero.mp (by simpa using congrArg WithLp.ofLp h)).symm, fun h ↦ by simp [h]⟩

/-- Maximum relative inequality-constraint violation `max_i ((G *ᵥ zStar_r)_i - g_i) / |g_i|` over
nonempty `Fin n_i` (`\label{ex:PCA-basis}`, L414). -/
noncomputable def maxRelConstraintViol [NeZero n_i] (G : Matrix (Fin n_i) (Fin ℓ) ℝ)
    (g : Fin n_i → ℝ) (zStar_r : Fin ℓ → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ ((G *ᵥ zStar_r) i - g i) / |g i|
/-- Definitional formula for `maxRelConstraintViol`. -/
theorem maxRelConstraintViol_def [NeZero n_i] (G : Matrix (Fin n_i) (Fin ℓ) ℝ) (g : Fin n_i → ℝ)
    (zStar_r : Fin ℓ → ℝ) :
    maxRelConstraintViol G g zStar_r =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ ((G *ᵥ zStar_r) i - g i) / |g i| := rfl
/-- When `g i ≠ 0` for every `i`, `maxRelConstraintViol G g zStar_r ≤ 0` holds if and only if
`G *ᵥ zStar_r ≤ g`. -/
theorem maxRelConstraintViol_le_zero_iff [NeZero n_i] (G : Matrix (Fin n_i) (Fin ℓ) ℝ)
    {g : Fin n_i → ℝ} (hg : ∀ i : Fin n_i, g i ≠ 0) (zStar_r : Fin ℓ → ℝ) :
    maxRelConstraintViol G g zStar_r ≤ 0 ↔ G *ᵥ zStar_r ≤ g := by
  rw [maxRelConstraintViol_def, Finset.sup'_le_iff]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := h i (Finset.mem_univ i)
    have hpos : 0 < |g i| := abs_pos.mpr (hg i)
    have hmul := mul_le_mul_of_nonneg_right hi hpos.le
    rw [div_mul_cancel₀ _ hpos.ne', zero_mul] at hmul; exact sub_nonpos.mp hmul
  · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h i)) (abs_nonneg _)

/-- Concrete `4 × 4` rational orthogonal Hadamard matrix used in the `Fin 4 × Fin 3` PCA witness. -/
noncomputable def pcaBenchmarkU : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![(1 / 2 : ℝ), 1 / 2, 1 / 2, 1 / 2],
      ![-1 / 2, 1 / 2, -1 / 2, 1 / 2],
      ![1 / 2, -1 / 2, -1 / 2, 1 / 2],
      ![-1 / 2, -1 / 2, 1 / 2, 1 / 2]]
/-- Concrete `3 × 3` non-diagonal rational orthogonal Givens matrix in `ℝ^{3 × 3}`. -/
noncomputable def pcaBenchmarkV : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![(3 / 5 : ℝ), -4 / 5, 0], ![4 / 5, 3 / 5, 0], ![0, 0, 1]]
/-- Distinct strictly positive singular values `![4, 2, 1]` for the `4 × 3` PCA benchmark. -/
def pcaBenchmarkSigma : Fin (min 4 3) → ℝ := ![4, 2, 1]
/-- Four sample vectors in `ℝ³` with sample mean `![1, 2, 3]` and centered matrix
`pcaBenchmarkU * rectDiagMatrix pcaBenchmarkSigma * pcaBenchmarkVᵀ`. -/
noncomputable def pcaBenchmarkSamples (i : Fin 4) (j : Fin 3) : ℝ :=
  (![(1 : ℝ), 2, 3] : Fin 3 → ℝ) j +
    (pcaBenchmarkU * Matrix.rectDiagMatrix pcaBenchmarkSigma * pcaBenchmarkVᵀ) i j

/-- Explicit full unitary SVD verification for `centeredSampleMatrix pcaBenchmarkSamples` on
`Fin 4 × Fin 3` with rank `3` and singular values `![4, 2, 1]`. -/
theorem isUnitaryFullSVD_pcaBenchmark :
    ∃ (hU : pcaBenchmarkU ∈ Matrix.unitaryGroup (Fin 4) ℝ)
      (hV : pcaBenchmarkV ∈ Matrix.unitaryGroup (Fin 3) ℝ),
      (centeredSampleMatrix pcaBenchmarkSamples).IsUnitaryFullSVD
        ⟨pcaBenchmarkU, hU⟩ pcaBenchmarkSigma ⟨pcaBenchmarkV, hV⟩ ∧
        sampleMean pcaBenchmarkSamples = ![1, 2, 3] := by
  have hU : pcaBenchmarkU ∈ Matrix.unitaryGroup (Fin 4) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff']; ext a b; fin_cases a <;> fin_cases b <;>
      simp [pcaBenchmarkU, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_four] <;>
      norm_num
  have hV : pcaBenchmarkV ∈ Matrix.unitaryGroup (Fin 3) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff']; ext a b; fin_cases a <;> fin_cases b <;>
      simp [pcaBenchmarkV, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_three] <;>
      norm_num
  have h1U : (fun _ : Fin 4 ↦ (1 : ℝ)) ᵥ* pcaBenchmarkU = ![0, 0, 0, 2] := by
    ext k; fin_cases k <;> norm_num [pcaBenchmarkU, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
  have h1UD : (![(0 : ℝ), 0, 0, 2] : Fin 4 → ℝ) ᵥ* Matrix.rectDiagMatrix pcaBenchmarkSigma = 0 := by
    ext j; fin_cases j <;> simp [pcaBenchmarkSigma, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
  have hVec0 : (fun _ : Fin 4 ↦ (1 : ℝ)) ᵥ*
      (pcaBenchmarkU * Matrix.rectDiagMatrix pcaBenchmarkSigma * pcaBenchmarkVᵀ) = 0 := by
    rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, h1U, h1UD, Matrix.zero_vecMul]
  have hMean : sampleMean pcaBenchmarkSamples = ![1, 2, 3] := by
    ext j; have hj : ∑ i : Fin 4,
        (pcaBenchmarkU * Matrix.rectDiagMatrix pcaBenchmarkSigma * pcaBenchmarkVᵀ) i j = 0 := by
      simpa [Matrix.vecMul, dotProduct] using congrFun hVec0 j
    rw [sampleMean_apply]; simp only [pcaBenchmarkSamples, Finset.sum_add_distrib, hj, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    fin_cases j <;> norm_num
  have hCent : centeredSampleMatrix pcaBenchmarkSamples =
      pcaBenchmarkU * Matrix.rectDiagMatrix pcaBenchmarkSigma * pcaBenchmarkVᵀ := by
    ext i j; rw [centeredSampleMatrix_apply, hMean, pcaBenchmarkSamples, add_sub_cancel_left]
  refine ⟨hU, hV, (Matrix.isUnitaryFullSVD_def _ _ _ _).mpr ⟨?_, ?_, ?_⟩, hMean⟩
  · intro i; fin_cases i <;> simp [pcaBenchmarkSigma]
  · intro a b hab; fin_cases a <;> fin_cases b <;>
      simp [pcaBenchmarkSigma, Fin.le_iff_val_le_val] at hab ⊢; norm_num at hab ⊢
  · simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hCent

open scoped Matrix.Norms.Frobenius in
/-- Strict Frobenius error reduction on `pcaBenchmarkSamples` as the PCA dimension `m` increases
(`m = 2` achieves error `1 < 5` at `m = 1`), together with non-degenerate box-constraint metric
evaluation on `ℝ³`. -/
theorem frobenius_pcaBenchmark_m_two_lt_m_one :
    let hV : pcaBenchmarkV ∈ Matrix.unitaryGroup (Fin 3) ℝ :=
      isUnitaryFullSVD_pcaBenchmark.choose_spec.choose
    let S := centeredSampleMatrix pcaBenchmarkSamples
    let V₁ := svdLeadingBasis ⟨pcaBenchmarkV, hV⟩ (by decide : 1 ≤ 3)
    let V₂ := svdLeadingBasis ⟨pcaBenchmarkV, hV⟩ (by decide : 2 ≤ 3)
    let Gbox : Matrix (Fin 6) (Fin 3) ℝ :=
      Matrix.of fun r c ↦ if (r : ℕ) < 3 then (if (r : ℕ) = c then 1 else 0)
        else (if (r : ℕ) - 3 = c then -1 else 0)
    let gbox : Fin 6 → ℝ := fun _ ↦ 1
    V₂.IsUnitaryCols ∧ V₂.rank = 2 ∧
      ‖S - (S * V₂) * V₂ᵀ‖ ^ 2 = 1 ∧ ‖S - (S * V₁) * V₁ᵀ‖ ^ 2 = 5 ∧
      (maxRelConstraintViol Gbox gbox ![(1 / 2 : ℝ), -1 / 2, 0] ≤ 0) ∧
      (0 < maxRelConstraintViol Gbox gbox ![(2 : ℝ), 0, 0]) := by
  intro hV S V₁ V₂ Gbox gbox
  obtain ⟨hU, _, hSVD, _⟩ := isUnitaryFullSVD_pcaBenchmark
  have hSVD' : S.IsUnitaryFullSVD ⟨pcaBenchmarkU, hU⟩ pcaBenchmarkSigma ⟨pcaBenchmarkV, hV⟩ := hSVD
  have hσ := Matrix.singularValues_eq_of_isUnitaryFullSVD hSVD'
  have hsv1 : (Matrix.toEuclideanLin S).singularValues 1 = 2 :=
    (hσ ⟨1, by decide⟩).symm.trans (by simp [pcaBenchmarkSigma])
  have hsv2 : (Matrix.toEuclideanLin S).singularValues 2 = 1 :=
    (hσ ⟨2, by decide⟩).symm.trans (by simp [pcaBenchmarkSigma])
  have hF2 : ‖S - (S * V₂) * V₂ᵀ‖ ^ 2 = 1 := by
    rw [(frobenius_norm_sub_mul_svdLeadingBasis_sq hSVD' (by decide : 2 ≤ 3)).1]
    have hfilt : (Finset.univ.filter fun j : Fin (min 3 4) ↦ 2 ≤ (j : ℕ)) = {⟨2, by decide⟩} := by
      ext j; fin_cases j <;> simp
    rw [hfilt, Finset.sum_singleton]
    change ((Matrix.toEuclideanLin S).singularValues 2) ^ 2 = 1; rw [hsv2]; norm_num
  have hF1 : ‖S - (S * V₁) * V₁ᵀ‖ ^ 2 = 5 := by
    rw [(frobenius_norm_sub_mul_svdLeadingBasis_sq hSVD' (by decide : 1 ≤ 3)).1]
    have hfilt : (Finset.univ.filter fun j : Fin (min 3 4) ↦ 1 ≤ (j : ℕ)) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by ext j; fin_cases j <;> simp
    rw [hfilt, Finset.sum_pair (by decide)]
    change ((Matrix.toEuclideanLin S).singularValues 1) ^ 2 +
      ((Matrix.toEuclideanLin S).singularValues 2) ^ 2 = 5; rw [hsv1, hsv2]; norm_num
  have hg : ∀ i : Fin 6, gbox i ≠ 0 := fun _ ↦ one_ne_zero
  refine ⟨isUnitaryCols_svdLeadingBasis _ _, rank_svdLeadingBasis _ _, hF2, hF1, ?_, ?_⟩
  · rw [maxRelConstraintViol_le_zero_iff Gbox hg]
    intro i; fin_cases i <;>
      simp [Gbox, gbox, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  · rw [lt_iff_not_ge, maxRelConstraintViol_le_zero_iff Gbox hg]
    intro hle; have h0 := hle 0
    simp [Gbox, gbox, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0

end ValidationMetricsAndWitness

end Papers.arxiv_2012_10423
