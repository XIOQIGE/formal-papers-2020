module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Katewa, Rajasekhar Anguluri, Fabio
   Pasqualetti, "On a Security vs Privacy Trade-off in Interconnected Dynamical Systems",
   arXiv:2006.13416 (v1), https://arxiv.org/abs/2006.13416. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2006_13416.AttackDetection
public import Papers.arxiv_2006_13416.PrivacyOrdering

import PaperLib.LinearAlgebra.Matrix.KroneckerPinv

/-!
# Detection Performance vs. Privacy Trade-off

Formalization of Section 5 (Theorem 5.1, Theorem 5.2, and Corollary 5.3) of Katewa, Anguluri,
and Pasqualetti (`arXiv:2006.13416v1`):

- **Full left null-space basis (`IsFullEliminationMatrix`)**: left-annihilator elimination
  matrices $M$ spanning the entire left null space of $F_x (I - \tilde{H}^+ \tilde{H})$, with
  constructive orthonormal existence `exists_fullEliminationMatrix`.
- **Detection parameter comparison (Theorem 5.1, Eq. (34))**:
  - Unconditional comparison (`thm_limit_info_unconditional`): whenever $\mathcal{M}_j^{(2)} \ge
    \mathcal{M}_j^{(1)}$ for all $j \in \mathcal{S}_{-1}$, both the degrees of freedom satisfy
    $q^{(2)} \le q^{(1)}$ and the SNR weight matrices satisfy $\Lambda^{(2)} \le \Lambda^{(1)}$,
    so $\lambda^{(2)} \le \lambda^{(1)}$ holds for every attack vector $a$.
  - Sharp eigenvalue sandwich (`thm_limit_info_posDef`, `thm_limit_info_subspace`): when
    $\Lambda^{(2)} > 0$ (or $\Lambda^{(2)} \ne 0$ with $\ker \Lambda^{(2)} \subseteq
    \ker \Lambda^{(1)}$), generalized eigenvalues $1 \le \mu_{\min} \le \mu_{\max}$ of
    $(\Lambda^{(1)}, \Lambda^{(2)})$ satisfy $\lambda^{(2)} \mu_{\max} \ge \lambda^{(1)} \ge
    \lambda^{(2)} \mu_{\min} \ge \lambda^{(2)}$ for all $a$.
  - Concrete singular-$\Lambda^{(2)}$ counterexample (`thm_limit_info_singular_counterexample`):
    a 2-subsystem system satisfying all standing assumptions where $q^{(1)} = 2 > 1 = q^{(2)}$,
    $\Lambda^{(2)}$ is singular, and $a \in \ker \Lambda^{(2)} \setminus \ker \Lambda^{(1)}$
    has $\lambda^{(2)} = 0 < \lambda^{(1)}$, so $\lambda^{(2)} \mu_{\max} \ge \lambda^{(1)}$ fails.
- **Trade-off and counter-trade-off regimes (Theorem 5.2)**: characterization
  `thm_tradeoff_cond_iff`, strict trade-off witness `exists_strict_tradeoff_witness`, and strict
  counter-trade-off witness `exists_counter_tradeoff_witness` showing $P_D^{(2)} > P_D^{(1)}$ when
  $q^{(2)} < q^{(1)}$.
- **Same-subspace / noise-only strict trade-off (Corollary 5.3)**:
  `cor_limit_meas_same_subspace` and `cor_limit_meas_via_add_noise` proving $q^{(1)} = q^{(2)}$ and
  $P_D(q^{(2)}, \lambda^{(2)}, P_F) \le P_D(q^{(1)}, \lambda^{(1)}, P_F)$.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2006_13416

open Matrix ProbabilityTheory TauCeti.Probability
open scoped Kronecker MatrixOrder NNReal

/-! ### 1. Full Elimination Basis and Subspace Inclusion -/

section FullElimination

variable {I : Type*} [Fintype I] [DecidableEq I]
  {n₁ p₁ r₁ : Type*} {n p m : I → Type*}
  [Fintype n₁] [Fintype p₁] [Fintype r₁] [DecidableEq n₁]
  [∀ j, Fintype (n j)] [∀ j, Fintype (p j)] [∀ j, Fintype (m j)]
  [∀ j, DecidableEq (n j)] [∀ j, DecidableEq (m j)]

/-- Full left null-space basis predicate: $M$ is an elimination matrix (`IsEliminationMatrix`)
whose columns span the entire left null space of $F_x (I - \tilde{H}^+ \tilde{H})$
(`main.tex:588`). -/
@[expose] def IsFullEliminationMatrix {k : Type*} [Fintype k]
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ)
    (M : Matrix (Fin T × p₁) k ℝ) : Prop :=
  IsEliminationMatrix sys mech C covV T M ∧
    ∀ v : Fin T × p₁ → ℝ,
      (impulseToeplitz T sys.C₁ sys.A₁ sys.B₁ *
        (1 - (sharedGramMatrix mech C covV T).pinv * sharedGramMatrix mech C covV T))ᵀ *ᵥ v = 0 →
        v ∈ LinearMap.range M.mulVecLin

/-- Definitional equation for `IsFullEliminationMatrix`. -/
theorem isFullEliminationMatrix_def {k : Type*} [Fintype k]
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ)
    (M : Matrix (Fin T × p₁) k ℝ) :
    IsFullEliminationMatrix sys mech C covV T M ↔
      IsEliminationMatrix sys mech C covV T M ∧
        ∀ v : Fin T × p₁ → ℝ,
          (impulseToeplitz T sys.C₁ sys.A₁ sys.B₁ *
            (1 - (sharedGramMatrix mech C covV T).pinv *
              sharedGramMatrix mech C covV T))ᵀ *ᵥ v = 0 →
            v ∈ LinearMap.range M.mulVecLin :=
  Iff.rfl

/-- Every `IsFullEliminationMatrix` is in particular an `IsEliminationMatrix`. -/
theorem IsFullEliminationMatrix.isEliminationMatrix {k : Type*} [Fintype k]
    {sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁}
    {mech : ∀ j : I, PrivacyMechanism (p j) (m j)}
    {C : ∀ j : I, Matrix (p j) (n j) ℝ}
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} {T : ℕ}
    {M : Matrix (Fin T × p₁) k ℝ}
    (hM : IsFullEliminationMatrix sys mech C covV T M) :
    IsEliminationMatrix sys mech C covV T M :=
  hM.1

private lemma exists_full_orthonormal_leftNull {α β : Type*} [Fintype α] [Finite β]
    (A : Matrix α β ℝ) :
    ∃ (q : ℕ) (M : Matrix α (Fin q) ℝ),
      Mᵀ * M = 1 ∧ Function.Injective M.mulVec ∧ Mᵀ * A = 0 ∧
        ∀ v : α → ℝ, Aᵀ *ᵥ v = 0 → v ∈ LinearMap.range M.mulVecLin := by
  classical
  let instFintype := Fintype.ofFinite β
  let S : Matrix α α ℝ := A * Aᵀ
  have hS : S.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp [S, transpose_mul]
  let U : Matrix α α ℝ := (hS.eigenvectorUnitary : Matrix α α ℝ)
  let d : α → ℝ := hS.eigenvalues
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (Unitary.mem_iff.mp hS.eigenvectorUnitary.2).1
  have hUUt : U * Uᵀ = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (Unitary.mem_iff.mp hS.eigenvectorUnitary.2).2
  have hspec : S = U * diagonal d * Uᵀ := by
    simpa [U, d, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hS.spectral_theorem
  have hS_col : ∀ i : α, S *ᵥ (U.col i) = d i • U.col i := by
    intro i
    have hUti : Uᵀ *ᵥ (U.col i) = Pi.single i 1 := by
      ext j
      have h := congrArg (fun M : Matrix α α ℝ ↦ M j i) hUtU
      by_cases hji : j = i
      · subst hji; simpa [Matrix.mul_apply, transpose_apply, col_apply, mulVec, dotProduct] using h
      · simpa [Matrix.mul_apply, transpose_apply, col_apply, mulVec, dotProduct, hji] using h
    have hdiag : diagonal d *ᵥ Pi.single i 1 = Pi.single i (d i) := by
      ext j
      simp only [mulVec_diagonal, Pi.single_apply, mul_ite, mul_one, mul_zero]
      split_ifs with hj
      · subst hj; rfl
      · rfl
    calc S *ᵥ (U.col i)
        = (U * diagonal d) *ᵥ (Uᵀ *ᵥ (U.col i)) := by rw [hspec, mulVec_mulVec]
      _ = U *ᵥ (diagonal d *ᵥ Pi.single i 1) := by rw [hUti, ← mulVec_mulVec]
      _ = U *ᵥ Pi.single i (d i) := by rw [hdiag]
      _ = d i • U.col i := by
            ext row; simp [mulVec, dotProduct, col_apply, Pi.single_apply, mul_comm]
  let P := {i : α // d i = 0}
  let e : Fin (Fintype.card P) ≃ P := (Fintype.equivFin P).symm
  let M : Matrix α (Fin (Fintype.card P)) ℝ := U.submatrix id (fun s ↦ (e s).1)
  have hMtM : Mᵀ * M = 1 := by
    ext s t
    have h := congrArg (fun X : Matrix α α ℝ ↦ X (e s).1 (e t).1) hUtU
    by_cases hst : s = t
    · subst hst; simpa [M, Matrix.mul_apply, transpose_apply, submatrix_apply] using h
    · have hst' : (e s).1 ≠ (e t).1 := Subtype.coe_ne_coe.mpr (e.injective.ne hst)
      simpa [M, Matrix.mul_apply, transpose_apply, submatrix_apply, hst, hst'] using h
  have hMinj : Function.Injective M.mulVec := by
    intro x y hxy
    calc x = (Mᵀ * M) *ᵥ x := by rw [hMtM, one_mulVec]
      _ = Mᵀ *ᵥ (M *ᵥ x) := (mulVec_mulVec x Mᵀ M).symm
      _ = Mᵀ *ᵥ (M *ᵥ y) := by rw [hxy]
      _ = (Mᵀ * M) *ᵥ y := mulVec_mulVec y Mᵀ M
      _ = y := by rw [hMtM, one_mulVec]
  have hMtA : Mᵀ * A = 0 := by
    have hcol0 : ∀ s : Fin (Fintype.card P), Aᵀ *ᵥ (U.col (e s).1) = 0 := by
      intro s
      have hdot : (Aᵀ *ᵥ U.col (e s).1) ⬝ᵥ (Aᵀ *ᵥ U.col (e s).1) = 0 := by
        calc (Aᵀ *ᵥ U.col (e s).1) ⬝ᵥ (Aᵀ *ᵥ U.col (e s).1)
            = ((U.col (e s).1) ᵥ* A) ⬝ᵥ (Aᵀ *ᵥ U.col (e s).1) := by rw [mulVec_transpose]
          _ = (U.col (e s).1) ⬝ᵥ (A *ᵥ (Aᵀ *ᵥ U.col (e s).1)) :=
                (dotProduct_mulVec (U.col (e s).1) A (Aᵀ *ᵥ U.col (e s).1)).symm
          _ = (U.col (e s).1) ⬝ᵥ (S *ᵥ U.col (e s).1) := by rw [mulVec_mulVec]
          _ = 0 := by rw [hS_col (e s).1, (e s).2, zero_smul, dotProduct_zero]
      exact dotProduct_self_eq_zero.mp hdot
    ext s colIdx
    have hrow := congrFun (hcol0 s) colIdx
    simpa [M, Matrix.mul_apply, transpose_apply, submatrix_apply, mulVec, dotProduct,
      col_apply, mul_comm] using hrow
  have hspan : ∀ v : α → ℝ, Aᵀ *ᵥ v = 0 → v ∈ LinearMap.range M.mulVecLin := by
    intro v hv
    have hSv : S *ᵥ v = 0 := by
      rw [← mulVec_mulVec, hv, mulVec_zero]
    have hcoeff0 : ∀ i : α, d i ≠ 0 → (Uᵀ *ᵥ v) i = 0 := by
      intro i hdi
      have hdot : d i * (Uᵀ *ᵥ v) i = 0 := by
        have h1 : U.col i ⬝ᵥ (S *ᵥ v) = 0 := by rw [hSv, dotProduct_zero]
        have h2 : U.col i ⬝ᵥ (S *ᵥ v) = (S *ᵥ U.col i) ⬝ᵥ v := by
          calc U.col i ⬝ᵥ (S *ᵥ v) = (U.col i ᵥ* S) ⬝ᵥ v := dotProduct_mulVec _ _ _
            _ = (Sᵀ *ᵥ U.col i) ⬝ᵥ v := by rw [mulVec_transpose]
            _ = (S *ᵥ U.col i) ⬝ᵥ v := by rw [hS.isSymm.eq]
        rw [h2, hS_col i, smul_dotProduct, smul_eq_mul] at h1
        simpa [mulVec, dotProduct, col_apply] using h1
      exact (mul_eq_zero.mp hdot).resolve_left hdi
    refine ⟨fun s : Fin (Fintype.card P) ↦ (Uᵀ *ᵥ v) (e s).1, ?_⟩
    ext row
    have hvU : v row = (U *ᵥ (Uᵀ *ᵥ v)) row := by rw [mulVec_mulVec, hUUt, one_mulVec]
    rw [mulVecLin_apply, hvU]
    simp only [M, mulVec, dotProduct, submatrix_apply, id_eq]
    have hsum_e :
        (∑ s : Fin (Fintype.card P), U row (e s).1 * ∑ x, Uᵀ (e s).1 x * v x) =
          ∑ p : P, U row p.1 * ∑ x, Uᵀ p.1 x * v x :=
      Equiv.sum_comp e (fun p : P ↦ U row p.1 * ∑ x, Uᵀ p.1 x * v x)
    rw [hsum_e,
      ← Finset.sum_subtype (Finset.univ.filter (fun i : α ↦ d i = 0))
        (fun _ ↦ Finset.mem_filter.trans ⟨And.right, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩)
        (fun i ↦ U row i * ∑ x, Uᵀ i x * v x),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : α ↦ d i = 0)]
    refine (add_eq_left.mpr ?_).symm
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_filter] at hi
    have hi0 : (∑ x, Uᵀ i x * v x) = 0 := hcoeff0 i hi.2
    rw [hi0, mul_zero]
  exact ⟨Fintype.card P, M, hMtM, hMinj, hMtA, hspan⟩

/-- Constructive existence of a full orthonormal left null-space basis $M$ satisfying
`IsFullEliminationMatrix`. -/
theorem exists_fullEliminationMatrix
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ) :
    ∃ (q : ℕ) (M : Matrix (Fin T × p₁) (Fin q) ℝ),
      Mᵀ * M = 1 ∧ IsFullEliminationMatrix sys mech C covV T M := by
  obtain ⟨q, M, hMtM, hMinj, hMtA, hspan⟩ :=
    exists_full_orthonormal_leftNull
      (impulseToeplitz T sys.C₁ sys.A₁ sys.B₁ *
        (1 - (sharedGramMatrix mech C covV T).pinv * sharedGramMatrix mech C covV T))
  exact ⟨q, M, hMtM, ⟨hMinj, hMtA⟩, hspan⟩

end FullElimination

/-! ### 2. Detection Parameter Comparison (Theorem 5.1) -/

section DetectionParameterComparison

variable {I : Type*} [Fintype I] [DecidableEq I]
  {n₁ p₁ r₁ : Type*} {n p m₁ m₂ : I → Type*}
  [Fintype n₁] [Fintype p₁] [Fintype r₁] [DecidableEq n₁]
  [∀ j, Fintype (n j)] [∀ j, Fintype (p j)] [∀ j, Fintype (m₁ j)] [∀ j, Fintype (m₂ j)]
  [∀ j, DecidableEq (n j)] [∀ j, DecidableEq (m₁ j)] [∀ j, DecidableEq (m₂ j)]

omit [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
  [∀ j, DecidableEq (m₁ j)] [∀ j, DecidableEq (m₂ j)] in
private lemma sharedObsMatrix_range_transpose_le
    {mech₂ : ∀ j : I, PrivacyMechanism (p j) (m₂ j)}
    {mech₁ : ∀ j : I, PrivacyMechanism (p j) (m₁ j)}
    (C : ∀ j : I, Matrix (p j) (n j) ℝ) (T : ℕ)
    (hRange : ∀ j : I,
      LinearMap.range (mech₂ j).Sᵀ.mulVecLin ≤ LinearMap.range (mech₁ j).Sᵀ.mulVecLin) :
    LinearMap.range (sharedObsMatrix mech₂ C T)ᵀ.mulVecLin ≤
      LinearMap.range (sharedObsMatrix mech₁ C T)ᵀ.mulVecLin := by
  classical
  rintro _ ⟨w, rfl⟩
  have hw_each : ∀ (t : Fin T) (j : I), ∃ u_tj : m₁ j → ℝ,
      (mech₁ j).Sᵀ *ᵥ u_tj = (mech₂ j).Sᵀ *ᵥ (fun i : m₂ j ↦ w (t, ⟨j, i⟩)) := by
    intro t j
    exact hRange j ⟨fun i : m₂ j ↦ w (t, ⟨j, i⟩), rfl⟩
  choose u hu using hw_each
  refine ⟨fun pIdx : Fin T × ((j : I) × m₁ j) ↦ u pIdx.1 pIdx.2.1 pIdx.2.2, ?_⟩
  ext ⟨t, ⟨j, r⟩⟩
  simp only [sharedObsMatrix_def, aggSelectionMatrix_def, aggOutputMatrix_def,
    ← blockDiagonal'_mul, mulVecLin_apply, mulVec, dotProduct, Fintype.sum_prod_type,
    ← Finset.univ_sigma_univ, Finset.sum_sigma, transpose_apply, kronecker_apply,
    blockDiagonal'_apply]
  rw [Finset.sum_eq_single t, Finset.sum_eq_single t]
  · simp only [one_apply_eq, one_mul]
    rw [Finset.sum_eq_single j, Finset.sum_eq_single j]
    · simp only [↓reduceDIte, Matrix.mul_apply, cast_eq]
      have hcol := congrFun (hu t j)
      have hsum₁ :
          ∑ k : m₁ j, (∑ c : p j, (mech₁ j).S k c * C j c r) * u t j k =
            ∑ c : p j, C j c r * ((mech₁ j).Sᵀ *ᵥ u t j) c := by
        simp only [mulVec, dotProduct, transpose_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      have hsum₂ :
          ∑ k : m₂ j, (∑ c : p j, (mech₂ j).S k c * C j c r) * w (t, ⟨j, k⟩) =
            ∑ c : p j, C j c r * ((mech₂ j).Sᵀ *ᵥ fun i ↦ w (t, ⟨j, i⟩)) c := by
        simp only [mulVec, dotProduct, transpose_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [hsum₁, hsum₂]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [hcol c]
    · intro j' _ hj'j
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [hj'j]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
    · intro j' _ hj'j
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [hj'j]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · intro s _ hst
    refine Finset.sum_eq_zero fun j' _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    simp [one_apply_ne hst]
  · intro ht
    exact absurd (Finset.mem_univ t) ht
  · intro s _ hst
    refine Finset.sum_eq_zero fun j' _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    simp [one_apply_ne hst]
  · intro ht
    exact absurd (Finset.mem_univ t) ht

omit [∀ j, DecidableEq (n j)] in
private lemma sharedGram_proj_absorb
    {mech₂ : ∀ j : I, PrivacyMechanism (p j) (m₂ j)}
    {mech₁ : ∀ j : I, PrivacyMechanism (p j) (m₁ j)}
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef) (T : ℕ)
    (hRange : ∀ j : I,
      LinearMap.range (mech₂ j).Sᵀ.mulVecLin ≤ LinearMap.range (mech₁ j).Sᵀ.mulVecLin) :
    let P₁ := (sharedGramMatrix mech₁ C covV T).pinv * sharedGramMatrix mech₁ C covV T
    let P₂ := (sharedGramMatrix mech₂ C covV T).pinv * sharedGramMatrix mech₂ C covV T
    P₁ * P₂ = P₂ ∧ P₂ * P₁ = P₂ := by
  classical
  intro P₁ P₂
  let H₁ := sharedObsMatrix mech₁ C T
  let H₂ := sharedObsMatrix mech₂ C T
  have hP₁_eq : P₁ = H₁.pinv * H₁ :=
    (pinv_mul_self_of_posDef_gram H₁ (sharedNoiseCov_posDef mech₁ hCovV T)).1
  have hP₂_eq : P₂ = H₂.pinv * H₂ :=
    (pinv_mul_self_of_posDef_gram H₂ (sharedNoiseCov_posDef mech₂ hCovV T)).1
  have hP₁_symm : P₁ᵀ = P₁ := by
    rw [hP₁_eq]
    simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_pinv_mul H₁).eq
  have hP₂_symm : P₂ᵀ = P₂ := by
    rw [hP₂_eq]
    simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_pinv_mul H₂).eq
  have hP₁_H₁t : P₁ * H₁ᵀ = H₁ᵀ := by
    have h1 : H₁ * P₁ = H₁ := by
      rw [hP₁_eq, ← Matrix.mul_assoc, mul_pinv_mul_self]
    have h2 := congrArg Matrix.transpose h1
    rwa [transpose_mul, hP₁_symm] at h2
  have hP₁P₂_vec : ∀ x : Fin T × ((j : I) × n j) → ℝ, (P₁ * P₂) *ᵥ x = P₂ *ᵥ x := by
    intro x
    have hx_mem : P₂ *ᵥ x ∈ LinearMap.range H₂ᵀ.mulVecLin := by
      refine ⟨H₂.pinvᵀ *ᵥ x, ?_⟩
      rw [mulVecLin_apply, mulVec_mulVec, ← transpose_mul, ← hP₂_eq, hP₂_symm]
    obtain ⟨u, hu⟩ := sharedObsMatrix_range_transpose_le C T hRange hx_mem
    rw [mulVecLin_apply] at hu
    calc (P₁ * P₂) *ᵥ x = P₁ *ᵥ (P₂ *ᵥ x) := (mulVec_mulVec x P₁ P₂).symm
      _ = P₁ *ᵥ (H₁ᵀ *ᵥ u) := by rw [hu]
      _ = (P₁ * H₁ᵀ) *ᵥ u := mulVec_mulVec u P₁ H₁ᵀ
      _ = H₁ᵀ *ᵥ u := by rw [hP₁_H₁t]
      _ = P₂ *ᵥ x := hu
  have hP₁P₂ : P₁ * P₂ = P₂ := by
    ext r c
    have hcol := congrFun (hP₁P₂_vec (Pi.single c 1)) r
    simpa [mulVec_single, Matrix.mul_one] using hcol
  have hP₂P₁ : P₂ * P₁ = P₂ := by
    have h2 := congrArg Matrix.transpose hP₁P₂
    rwa [transpose_mul, hP₁_symm, hP₂_symm] at h2
  exact ⟨hP₁P₂, hP₂P₁⟩

/-- Elimination subspace inclusion $\mathrm{Im}(M^{(2)}) \subseteq \mathrm{Im}(M^{(1)})$ and
factorization $M^{(2)} = M^{(1)} P$ with $P$ full column rank (`main.tex:1179-1182`). -/
theorem exists_elimMatrix_factor {k₁ k₂ : Type*} [Fintype k₁] [Fintype k₂]
    {sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁}
    {mech₂ : ∀ j : I, PrivacyMechanism (p j) (m₂ j)}
    {mech₁ : ∀ j : I, PrivacyMechanism (p j) (m₁ j)}
    {C : ∀ j : I, Matrix (p j) (n j) ℝ}
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef) {T : ℕ}
    {M₁ : Matrix (Fin T × p₁) k₁ ℝ} {M₂ : Matrix (Fin T × p₁) k₂ ℝ}
    (hM₁ : IsFullEliminationMatrix sys mech₁ C covV T M₁)
    (hM₂ : IsEliminationMatrix sys mech₂ C covV T M₂)
    (hRange : ∀ j : I,
      LinearMap.range (mech₂ j).Sᵀ.mulVecLin ≤ LinearMap.range (mech₁ j).Sᵀ.mulVecLin) :
    ∃ P : Matrix k₁ k₂ ℝ, Function.Injective P.mulVec ∧ M₂ = M₁ * P := by
  let Fx := impulseToeplitz T sys.C₁ sys.A₁ sys.B₁
  let P₁ := (sharedGramMatrix mech₁ C covV T).pinv * sharedGramMatrix mech₁ C covV T
  let P₂ := (sharedGramMatrix mech₂ C covV T).pinv * sharedGramMatrix mech₂ C covV T
  have hP := sharedGram_proj_absorb C hCovV T hRange
  have hP₂P₁ : P₂ * P₁ = P₂ := hP.2
  have hproj_prod : (1 - P₂) * (1 - P₁) = 1 - P₁ := by
    calc (1 - P₂) * (1 - P₁)
        = (1 - P₂) * 1 - (1 - P₂) * P₁ := mul_sub (1 - P₂) 1 P₁
      _ = 1 - P₂ - (P₁ - P₂ * P₁) := by rw [mul_one, sub_mul, one_mul]
      _ = 1 - P₁ := by rw [hP₂P₁]; abel
  have hcol_mem : ∀ c : k₂, M₂.col c ∈ LinearMap.range M₁.mulVecLin := by
    intro c
    refine hM₁.2 (M₂.col c) ?_
    have hM₂_col : (Fx * (1 - P₂))ᵀ *ᵥ M₂.col c = 0 := by
      ext idx
      have h0 := congrFun (congrFun hM₂.2 c) idx
      simpa [Fx, P₂, Matrix.mul_apply, transpose_apply, mulVec, dotProduct, col_apply,
        mul_comm] using h0
    calc (Fx * (1 - P₁))ᵀ *ᵥ M₂.col c
        = (Fx * ((1 - P₂) * (1 - P₁)))ᵀ *ᵥ M₂.col c := by rw [hproj_prod]
      _ = ((1 - P₁)ᵀ * (Fx * (1 - P₂))ᵀ) *ᵥ M₂.col c := by
            simp only [transpose_mul, Matrix.mul_assoc]
      _ = (1 - P₁)ᵀ *ᵥ ((Fx * (1 - P₂))ᵀ *ᵥ M₂.col c) := (mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hM₂_col, mulVec_zero]
  choose pCol hpCol using hcol_mem
  let P : Matrix k₁ k₂ ℝ := Matrix.of fun r c ↦ pCol c r
  have hM₂_eq : M₂ = M₁ * P := by
    ext r c
    have hc := congrFun (hpCol c) r
    simpa [P, mulVecLin_apply, mulVec, dotProduct, Matrix.mul_apply, col_apply] using hc.symm
  have hPinj : Function.Injective P.mulVec := by
    intro x y hxy
    apply hM₂.1
    rw [hM₂_eq, ← mulVec_mulVec, ← mulVec_mulVec, hxy]
  exact ⟨P, hPinj, hM₂_eq⟩

private lemma pinv_blockDiagonal' {J : Type*} [Fintype J] [DecidableEq J] {α : J → Type*}
    [∀ j, Fintype (α j)] (B : ∀ j : J, Matrix (α j) (α j) ℝ) :
    (Matrix.blockDiagonal' B).pinv = Matrix.blockDiagonal' (fun j ↦ (B j).pinv) := by
  refine (IsMoorePenroseInverse.eq_pinv ?_).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← blockDiagonal'_mul, ← blockDiagonal'_mul]
    exact congrArg Matrix.blockDiagonal' (funext fun j ↦ mul_pinv_mul_self (B j))
  · rw [← blockDiagonal'_mul, ← blockDiagonal'_mul]
    exact congrArg Matrix.blockDiagonal' (funext fun j ↦ pinv_mul_self_mul_pinv (B j))
  · rw [← blockDiagonal'_mul, IsHermitian, blockDiagonal'_conjTranspose]
    exact congrArg Matrix.blockDiagonal' (funext fun j ↦ (isHermitian_mul_pinv (B j)).eq)
  · rw [← blockDiagonal'_mul, IsHermitian, blockDiagonal'_conjTranspose]
    exact congrArg Matrix.blockDiagonal' (funext fun j ↦ (isHermitian_pinv_mul (B j)).eq)

private lemma blockDiagonal'_inv_posDef {J : Type*} [Fintype J] [DecidableEq J] {α : J → Type*}
    [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    {B : ∀ j : J, Matrix (α j) (α j) ℝ} (hB : ∀ j : J, (B j).PosDef) :
    (Matrix.blockDiagonal' B)⁻¹ = Matrix.blockDiagonal' (fun j ↦ (B j)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← blockDiagonal'_mul]
  have h1 :
      Matrix.blockDiagonal' (fun j ↦ B j * (B j)⁻¹) =
        Matrix.blockDiagonal' (fun _ : J ↦ (1 : Matrix (α _) (α _) ℝ)) :=
    congrArg Matrix.blockDiagonal' (funext fun j ↦
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hB j).det_pos.ne'))
  rw [h1]
  ext r c
  rcases r with ⟨a₁, b₁⟩
  rcases c with ⟨a₂, b₂⟩
  by_cases ha : a₁ = a₂
  · subst ha
    simp only [blockDiagonal'_apply, ↓reduceDIte, Matrix.one_apply]
    by_cases hb : b₁ = b₂
    · subst hb; simp
    · simp [hb]
  · simp [blockDiagonal'_apply, ha]

omit [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
  [∀ j, DecidableEq (m₁ j)] [∀ j, DecidableEq (m₂ j)] in
private lemma sharedGramMatrix_reindex_eq
    {m : I → Type*} [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef) (T : ℕ) :
    let e : (Fin T × ((j : I) × n j)) ≃ ((j : I) × (Fin T × n j)) :=
      ⟨fun p ↦ ⟨p.2.1, ⟨p.1, p.2.2⟩⟩, fun q ↦ ⟨q.2.1, ⟨q.1, q.2.2⟩⟩,
        fun ⟨_, ⟨_, _⟩⟩ ↦ rfl, fun ⟨_, ⟨_, _⟩⟩ ↦ rfl⟩
    Matrix.reindex e e (sharedGramMatrix mech C covV T) =
      Matrix.blockDiagonal' (fun j ↦ subsysGramMatrix (mech j) (C j) (covV j) T) := by
  classical
  intro e
  have hpd_j : ∀ j : I,
      ((mech j).S * covV j * (mech j).Sᵀ + (mech j).covRTil).PosDef := fun j ↦ by
    have hq : ((mech j).S * covV j * (mech j).Sᵀ).PosDef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using
        (hCovV j).mul_mul_conjTranspose_same (mech j).hS
    exact hq.add_posSemidef (mech j).hCovRTil
  have hadd :
      Matrix.blockDiagonal' (fun j ↦ (mech j).S * covV j * (mech j).Sᵀ) +
        Matrix.blockDiagonal' (fun j ↦ (mech j).covRTil) =
          Matrix.blockDiagonal' (fun j ↦
            (mech j).S * covV j * (mech j).Sᵀ + (mech j).covRTil) :=
    (blockDiagonal'_add _ _).symm
  have hH_pinv :
      (sharedGramMatrix mech C covV T) =
        (1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ
          ((aggSelectionMatrix mech * aggOutputMatrix C)ᵀ *
            (aggSelectionMatrix mech * aggMeasNoiseCov covV * (aggSelectionMatrix mech)ᵀ +
              aggPrivNoiseCov mech)⁻¹ *
            (aggSelectionMatrix mech * aggOutputMatrix C)) := by
    have hV_pd :
        (aggSelectionMatrix mech * aggMeasNoiseCov covV * (aggSelectionMatrix mech)ᵀ +
          aggPrivNoiseCov mech).PosDef := by
      rw [aggSelectionMatrix_def, aggMeasNoiseCov_def, aggPrivNoiseCov_def,
        blockDiagonal'_transpose, ← blockDiagonal'_mul, ← blockDiagonal'_mul, hadd]
      refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
      · change (Matrix.blockDiagonal' _)ᴴ = Matrix.blockDiagonal' _
        rw [blockDiagonal'_conjTranspose]
        congr 1; ext j r c
        exact congr_fun (congr_fun (hpd_j j).isHermitian r) c
      · intro x hx
        have hquad :
            star x ⬝ᵥ (Matrix.blockDiagonal'
              (fun j ↦ (mech j).S * covV j * (mech j).Sᵀ + (mech j).covRTil) *ᵥ x) =
              ∑ j : I, star (fun i ↦ x ⟨j, i⟩) ⬝ᵥ
                (((mech j).S * covV j * (mech j).Sᵀ + (mech j).covRTil) *ᵥ fun i ↦ x ⟨j, i⟩) := by
          simp only [dotProduct, mulVec, ← Finset.univ_sigma_univ, Finset.sum_sigma,
            blockDiagonal'_apply, star_trivial]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj
            refine Finset.sum_eq_zero fun r _ ↦ ?_
            simp [dite_eq_right hkj.symm]
          · intro hj
            exact absurd (Finset.mem_univ j) hj
        rw [hquad]
        obtain ⟨⟨j₀, i₀⟩, hji₀⟩ := Function.ne_iff.mp hx
        have hj₀ : (fun i ↦ x ⟨j₀, i⟩) ≠ 0 := fun h ↦ hji₀ (congr_fun h i₀)
        exact Finset.sum_pos'
          (fun j _ ↦ (hpd_j j).posSemidef.dotProduct_mulVec_nonneg (fun i ↦ x ⟨j, i⟩))
          ⟨j₀, Finset.mem_univ j₀, (hpd_j j₀).dotProduct_mulVec_pos hj₀⟩
    have hVdet : IsUnit
        (aggSelectionMatrix mech * aggMeasNoiseCov covV * (aggSelectionMatrix mech)ᵀ +
          aggPrivNoiseCov mech).det := isUnit_iff_ne_zero.mpr hV_pd.det_pos.ne'
    have hInv :
        (sharedNoiseCov mech covV T)⁻¹ =
          (1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ
            (aggSelectionMatrix mech * aggMeasNoiseCov covV * (aggSelectionMatrix mech)ᵀ +
              aggPrivNoiseCov mech)⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [sharedNoiseCov_def, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
        Matrix.mul_nonsing_inv _ hVdet, one_kronecker_one]
    rw [sharedGramMatrix_def, sharedObsMatrix_def, hInv, ← conjTranspose_eq_transpose_of_trivial,
      conjTranspose_kronecker, conjTranspose_one, conjTranspose_eq_transpose_of_trivial,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
  have hinner_eq :
      (aggSelectionMatrix mech * aggOutputMatrix C)ᵀ *
          (aggSelectionMatrix mech * aggMeasNoiseCov covV * (aggSelectionMatrix mech)ᵀ +
            aggPrivNoiseCov mech)⁻¹ *
          (aggSelectionMatrix mech * aggOutputMatrix C) =
        Matrix.blockDiagonal' (fun j ↦
          ((mech j).S * C j)ᵀ *
            ((mech j).S * covV j * (mech j).Sᵀ + (mech j).covRTil)⁻¹ *
            ((mech j).S * C j)) := by
    have hV_eq :
        aggSelectionMatrix mech * aggMeasNoiseCov covV * (aggSelectionMatrix mech)ᵀ +
            aggPrivNoiseCov mech =
          Matrix.blockDiagonal' (fun j ↦
            (mech j).S * covV j * (mech j).Sᵀ + (mech j).covRTil) := by
      rw [aggSelectionMatrix_def, aggMeasNoiseCov_def, aggPrivNoiseCov_def,
        blockDiagonal'_transpose, ← blockDiagonal'_mul, ← blockDiagonal'_mul, hadd]
    rw [hV_eq, blockDiagonal'_inv_posDef hpd_j, aggSelectionMatrix_def, aggOutputMatrix_def,
      ← blockDiagonal'_mul, blockDiagonal'_transpose, ← blockDiagonal'_mul, ← blockDiagonal'_mul]
  ext ⟨j₁, ⟨t₁, i₁⟩⟩ ⟨j₂, ⟨t₂, i₂⟩⟩
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, hH_pinv, hinner_eq]
  simp only [e, Equiv.coe_fn_symm_mk]
  by_cases hj : j₁ = j₂
  · subst hj
    simp only [blockDiagonal'_apply, ↓reduceDIte, cast_eq,
      subsysGramMatrix_eq_kronecker (mech j₁) (C j₁) (hCovV j₁) T, kronecker_apply]
  · simp only [blockDiagonal'_apply, hj, ↓reduceDIte, kronecker_apply]
    rw [mul_zero]

private lemma reindex_mul {α β γ δ ε ζ : Type*} [Fintype β] [Fintype ε]
    (e₁ : α ≃ δ) (e₂ : β ≃ ε) (e₃ : γ ≃ ζ)
    (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    Matrix.reindex e₁ e₃ (A * B) = Matrix.reindex e₁ e₂ A * Matrix.reindex e₂ e₃ B := by
  ext r c
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp e₂.symm (fun k : β ↦ A (e₁.symm r) k * B k (e₃.symm c))).symm

private lemma reindex_pinv_eq {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (A : Matrix α α ℝ) :
    Matrix.reindex e e A.pinv = (Matrix.reindex e e A).pinv := by
  refine IsMoorePenroseInverse.eq_pinv
    (A := Matrix.reindex e e A) (G := Matrix.reindex e e A.pinv) ?_
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← reindex_mul e e e, ← reindex_mul e e e, mul_pinv_mul_self]
  · rw [← reindex_mul e e e, ← reindex_mul e e e, pinv_mul_self_mul_pinv]
  · rw [← reindex_mul e e e, IsHermitian]
    ext r c
    simpa [Matrix.reindex_apply, Matrix.conjTranspose_apply] using
      congr_fun (congr_fun (isHermitian_mul_pinv A).eq (e.symm r)) (e.symm c)
  · rw [← reindex_mul e e e, IsHermitian]
    ext r c
    simpa [Matrix.reindex_apply, Matrix.conjTranspose_apply] using
      congr_fun (congr_fun (isHermitian_pinv_mul A).eq (e.symm r)) (e.symm c)

/-- Processed noise covariance comparison (Eq. (35), `main.tex:1186-1222`):
when $\mathcal{M}_j^{(2)} \ge \mathcal{M}_j^{(1)}$ for all $j \in \mathcal{S}_{-1}$ and
$M^{(2)} = M^{(1)} P$, we have $P^T \Sigma_{v_P}^{(1)} P \le \Sigma_{v_P}^{(2)}$. -/
theorem processedNoiseCov_priv_le {k₁ k₂ : Type*} [Fintype k₁] [Fintype k₂]
    {sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁}
    {mech₂ : ∀ j : I, PrivacyMechanism (p j) (m₂ j)}
    {mech₁ : ∀ j : I, PrivacyMechanism (p j) (m₁ j)}
    {C : ∀ j : I, Matrix (p j) (n j) ℝ}
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef) {T : ℕ}
    {M₁ : Matrix (Fin T × p₁) k₁ ℝ} {M₂ : Matrix (Fin T × p₁) k₂ ℝ}
    (hM₂ : IsEliminationMatrix sys mech₂ C covV T M₂)
    {P : Matrix k₁ k₂ ℝ} (hM₂_eq : M₂ = M₁ * P)
    (hPriv : ∀ j : I, MorePrivate (mech₂ j) (mech₁ j) (C j) (covV j) T) :
    Pᵀ * processedNoiseCov sys mech₁ C covV T M₁ * P ≤
      processedNoiseCov sys mech₂ C covV T M₂ := by
  classical
  let Fx := impulseToeplitz T sys.C₁ sys.A₁ sys.B₁
  let Htilde₁ := sharedGramMatrix mech₁ C covV T
  let Htilde₂ := sharedGramMatrix mech₂ C covV T
  let P₁ := Htilde₁.pinv * Htilde₁
  let P₂ := Htilde₂.pinv * Htilde₂
  let Z : Matrix (Fin T × ((j : I) × n j)) k₂ ℝ := Fxᵀ * M₂
  have hP := sharedGram_proj_absorb C hCovV T
    (fun j ↦ ((morePrivate_iff (mech₂ j) (mech₁ j) (C j) (covV j) T).mp (hPriv j)).1)
  have hP₁P₂ : P₁ * P₂ = P₂ := hP.1
  have hP₂Z : P₂ * Z = Z := by
    have hP₂_symm : P₂ᵀ = P₂ := by
      simpa only [P₂, conjTranspose_eq_transpose_of_trivial] using (isHermitian_pinv_mul Htilde₂).eq
    have h0 : (1 - P₂) * Z = 0 := by
      have ht := congrArg Matrix.transpose hM₂.2
      rw [transpose_mul, transpose_mul, transpose_transpose, transpose_sub, transpose_one,
        transpose_zero, hP₂_symm, Matrix.mul_assoc] at ht
      exact ht
    calc P₂ * Z = Z - (1 - P₂) * Z := by rw [Matrix.sub_mul, Matrix.one_mul, sub_sub_cancel]
      _ = Z := by rw [h0, sub_zero]
  have hP₁Z : P₁ * Z = Z := by
    calc P₁ * Z = P₁ * (P₂ * Z) := by rw [hP₂Z]
      _ = (P₁ * P₂) * Z := (Matrix.mul_assoc _ _ _).symm
      _ = P₂ * Z := by rw [hP₁P₂]
      _ = Z := hP₂Z
  have hHtilde₁_pinv_proj : P₁ * Htilde₁.pinv * P₁ = Htilde₁.pinv := by
    have hsym : Htilde₁.IsSymm := by
      have hInv : ((sharedNoiseCov mech₁ covV T)⁻¹)ᵀ = (sharedNoiseCov mech₁ covV T)⁻¹ :=
        (sharedNoiseCov_posDef mech₁ hCovV T).inv.isHermitian.eq
      simp [Htilde₁, sharedGramMatrix_def, IsSymm, transpose_mul, hInv, Matrix.mul_assoc]
    have hHtilde₁_pinv_symm : Htilde₁.pinvᵀ = Htilde₁.pinv := by
      refine IsMoorePenroseInverse.eq_pinv (A := Htilde₁) (G := Htilde₁.pinvᵀ) ?_
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa only [transpose_mul, hsym.eq, Matrix.mul_assoc] using
          congrArg Matrix.transpose (mul_pinv_mul_self Htilde₁)
      · simpa only [transpose_mul, hsym.eq, Matrix.mul_assoc] using
          congrArg Matrix.transpose (pinv_mul_self_mul_pinv Htilde₁)
      · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose,
          hsym.eq]
        have h : (Htilde₁.pinv * Htilde₁)ᵀ = Htilde₁.pinv * Htilde₁ := by
          simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_pinv_mul Htilde₁).eq
        rw [← h, transpose_mul, hsym.eq]
      · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose,
          hsym.eq]
        have h : (Htilde₁ * Htilde₁.pinv)ᵀ = Htilde₁ * Htilde₁.pinv := by
          simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_mul_pinv Htilde₁).eq
        rw [← h, transpose_mul, hsym.eq]
    have hcomm : Htilde₁.pinv * Htilde₁ = Htilde₁ * Htilde₁.pinv := by
      have h1 : (Htilde₁ * Htilde₁.pinv)ᵀ = Htilde₁ * Htilde₁.pinv := by
        simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_mul_pinv Htilde₁).eq
      rw [← h1, transpose_mul, hsym.eq, hHtilde₁_pinv_symm]
    calc P₁ * Htilde₁.pinv * P₁
        = (Htilde₁.pinv * Htilde₁ * Htilde₁.pinv) * (Htilde₁.pinv * Htilde₁) := by
            simp only [P₁, Matrix.mul_assoc]
      _ = Htilde₁.pinv * (Htilde₁.pinv * Htilde₁) := by rw [pinv_mul_self_mul_pinv]
      _ = Htilde₁.pinv * (Htilde₁ * Htilde₁.pinv) := by rw [hcomm]
      _ = Htilde₁.pinv * Htilde₁ * Htilde₁.pinv := (Matrix.mul_assoc _ _ _).symm
      _ = Htilde₁.pinv := pinv_mul_self_mul_pinv Htilde₁
  have hP₁_symm : P₁ᵀ = P₁ := by
    simpa only [P₁, conjTranspose_eq_transpose_of_trivial] using (isHermitian_pinv_mul Htilde₁).eq
  have hP₂_symm : P₂ᵀ = P₂ := by
    simpa only [P₂, conjTranspose_eq_transpose_of_trivial] using (isHermitian_pinv_mul Htilde₂).eq
  have hquad_rewrite :
      Zᵀ * Htilde₁.pinv * Z = Zᵀ * (P₂ * Htilde₁.pinv * P₂) * Z := by
    calc Zᵀ * Htilde₁.pinv * Z
        = Zᵀ * (P₁ * Htilde₁.pinv * P₁) * Z := by rw [hHtilde₁_pinv_proj]
      _ = (P₁ * Z)ᵀ * Htilde₁.pinv * (P₁ * Z) := by
            simp only [transpose_mul, hP₁_symm, Matrix.mul_assoc]
      _ = (P₂ * Z)ᵀ * Htilde₁.pinv * (P₂ * Z) := by rw [hP₁Z, hP₂Z]
      _ = Zᵀ * (P₂ * Htilde₁.pinv * P₂) * Z := by
            simp only [transpose_mul, hP₂_symm, Matrix.mul_assoc]
  have hdiff_eq :
      processedNoiseCov sys mech₂ C covV T M₂ - Pᵀ * processedNoiseCov sys mech₁ C covV T M₁ * P =
        Zᵀ * (Htilde₂.pinv - P₂ * Htilde₁.pinv * P₂) * Z := by
    have hZ_eq : M₂ᵀ * Fx = Zᵀ := by
      simp only [Z, transpose_mul, transpose_transpose]
    have hZt_eq : Fxᵀ * M₂ = Z := rfl
    calc processedNoiseCov sys mech₂ C covV T M₂ -
            Pᵀ * processedNoiseCov sys mech₁ C covV T M₁ * P
        = (M₂ᵀ * localNoiseCov sys T * M₂ + (M₂ᵀ * Fx) * Htilde₂.pinv * (Fxᵀ * M₂)) -
            (M₂ᵀ * localNoiseCov sys T * M₂ + (M₂ᵀ * Fx) * Htilde₁.pinv * (Fxᵀ * M₂)) := by
              simp only [processedNoiseCov_def, hM₂_eq, Htilde₁, Htilde₂, Fx,
                transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = Zᵀ * Htilde₂.pinv * Z - Zᵀ * Htilde₁.pinv * Z := by
            rw [hZ_eq, hZt_eq]
            abel
      _ = Zᵀ * Htilde₂.pinv * Z - Zᵀ * (P₂ * Htilde₁.pinv * P₂) * Z := by rw [hquad_rewrite]
      _ = Zᵀ * (Htilde₂.pinv - P₂ * Htilde₁.pinv * P₂) * Z := by
            simp only [Matrix.mul_sub, Matrix.sub_mul]
  have hmid_psd : (Htilde₂.pinv - P₂ * Htilde₁.pinv * P₂).PosSemidef := by
    let e : (Fin T × ((j : I) × n j)) ≃ ((j : I) × (Fin T × n j)) :=
      ⟨fun p ↦ ⟨p.2.1, ⟨p.1, p.2.2⟩⟩, fun q ↦ ⟨q.2.1, ⟨q.1, q.2.2⟩⟩,
        fun ⟨_, ⟨_, _⟩⟩ ↦ rfl, fun ⟨_, ⟨_, _⟩⟩ ↦ rfl⟩
    have hre1 :
        Matrix.reindex e e Htilde₁.pinv =
          Matrix.blockDiagonal' (fun j ↦ subsysEstErrorCov (mech₁ j) (C j) (covV j) T) := by
      rw [reindex_pinv_eq, sharedGramMatrix_reindex_eq mech₁ C hCovV T, pinv_blockDiagonal']
      rfl
    have hre2 :
        Matrix.reindex e e Htilde₂.pinv =
          Matrix.blockDiagonal' (fun j ↦ subsysEstErrorCov (mech₂ j) (C j) (covV j) T) := by
      rw [reindex_pinv_eq, sharedGramMatrix_reindex_eq mech₂ C hCovV T, pinv_blockDiagonal']
      rfl
    have hreP2 :
        Matrix.reindex e e P₂ =
          Matrix.blockDiagonal' (fun j ↦ subsysEstProj (mech₂ j) (C j) (covV j) T) := by
      rw [show P₂ = Htilde₂.pinv * Htilde₂ from rfl, reindex_mul e e e, reindex_pinv_eq,
        sharedGramMatrix_reindex_eq mech₂ C hCovV T, pinv_blockDiagonal', ← blockDiagonal'_mul]
      rfl
    let D : ∀ j : I, Matrix (Fin T × n j) (Fin T × n j) ℝ := fun j ↦
      subsysEstErrorCov (mech₂ j) (C j) (covV j) T -
        subsysEstProj (mech₂ j) (C j) (covV j) T *
          subsysEstErrorCov (mech₁ j) (C j) (covV j) T *
          subsysEstProj (mech₂ j) (C j) (covV j) T
    have hre_diff :
        Matrix.reindex e e (Htilde₂.pinv - P₂ * Htilde₁.pinv * P₂) = Matrix.blockDiagonal' D := by
      ext r c
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply]
      have h1 := congrFun (congrFun hre2 r) c
      have h2 := congrFun (congrFun (by
        rw [reindex_mul e e e, reindex_mul e e e, hreP2, hre1,
          ← blockDiagonal'_mul, ← blockDiagonal'_mul] :
        Matrix.reindex e e (P₂ * Htilde₁.pinv * P₂) =
          Matrix.blockDiagonal' (fun j ↦
            subsysEstProj (mech₂ j) (C j) (covV j) T *
              subsysEstErrorCov (mech₁ j) (C j) (covV j) T *
              subsysEstProj (mech₂ j) (C j) (covV j) T)) r) c
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply] at h1 h2
      rw [h1, h2]
      by_cases hj : r.1 = c.1
      · obtain ⟨j, tr⟩ := r
        obtain ⟨j', tc⟩ := c
        dsimp at hj
        subst hj
        simp [D, blockDiagonal'_apply]
      · simp [D, blockDiagonal'_apply, hj]
    have hblock_psd : (Matrix.blockDiagonal' D).PosSemidef := by
      refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
      · change (Matrix.blockDiagonal' D)ᴴ = Matrix.blockDiagonal' D
        rw [blockDiagonal'_conjTranspose]
        congr 1; ext j r c
        exact congr_fun (congr_fun
          (Matrix.le_iff.mp ((morePrivate_iff (mech₂ j) (mech₁ j)
            (C j) (covV j) T).mp (hPriv j)).2).isHermitian r) c
      · intro x
        have hquad :
            star x ⬝ᵥ (Matrix.blockDiagonal' D *ᵥ x) =
              ∑ j : I, star (fun i ↦ x ⟨j, i⟩) ⬝ᵥ (D j *ᵥ fun i ↦ x ⟨j, i⟩) := by
          simp only [dotProduct, mulVec, ← Finset.univ_sigma_univ, Finset.sum_sigma,
            blockDiagonal'_apply, star_trivial]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj
            refine Finset.sum_eq_zero fun r _ ↦ ?_
            simp [dite_eq_right hkj.symm]
          · intro hj
            exact absurd (Finset.mem_univ j) hj
        rw [hquad]
        exact Finset.sum_nonneg fun j _ ↦
          (Matrix.le_iff.mp
            ((morePrivate_iff (mech₂ j) (mech₁ j) (C j) (covV j) T).mp
              (hPriv j)).2).dotProduct_mulVec_nonneg
            (fun i ↦ x ⟨j, i⟩)
    have hsub :
        Htilde₂.pinv - P₂ * Htilde₁.pinv * P₂ = (Matrix.blockDiagonal' D).submatrix e e := by
      ext r c
      simpa [Matrix.reindex_apply] using congr_fun (congr_fun hre_diff (e r)) (e c)
    rw [hsub]
    exact hblock_psd.submatrix e
  rw [Matrix.le_iff, hdiff_eq]
  simpa only [conjTranspose_eq_transpose_of_trivial] using hmid_psd.conjTranspose_mul_mul_same Z

/-- **Theorem 5.1 (unconditional monotonicity of $(q, \Lambda, \lambda)$,
`main.tex:1150-1234`)**: whenever $\mathcal{M}_j^{(2)} \ge \mathcal{M}_j^{(1)}$ for all
$j \in \mathcal{S}_{-1}$, we have $q^{(2)} \le q^{(1)}$, $\Lambda^{(2)} \le \Lambda^{(1)}$, and
$\lambda^{(2)} \le \lambda^{(1)}$ for every attack vector $a$. -/
theorem thm_limit_info_unconditional {k₁ k₂ : Type*} [Fintype k₁] [Fintype k₂]
    [DecidableEq k₁] [DecidableEq k₂]
    {sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁}
    {mech₂ : ∀ j : I, PrivacyMechanism (p j) (m₂ j)}
    {mech₁ : ∀ j : I, PrivacyMechanism (p j) (m₁ j)}
    {C : ∀ j : I, Matrix (p j) (n j) ℝ}
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef) {T : ℕ}
    {M₁ : Matrix (Fin T × p₁) k₁ ℝ} {M₂ : Matrix (Fin T × p₁) k₂ ℝ}
    (hM₁ : IsFullEliminationMatrix sys mech₁ C covV T M₁)
    (hM₂ : IsEliminationMatrix sys mech₂ C covV T M₂)
    (hPriv : ∀ j : I, MorePrivate (mech₂ j) (mech₁ j) (C j) (covV j) T) :
    detDof sys T M₂ ≤ detDof sys T M₁ ∧
      detSnrMatrix sys mech₂ C covV T M₂ ≤ detSnrMatrix sys mech₁ C covV T M₁ ∧
      ∀ a : Fin T × n₁ → ℝ,
        detSnr sys mech₂ C covV T M₂ a ≤ detSnr sys mech₁ C covV T M₁ a := by
  obtain ⟨P, hPinj, hM₂_eq⟩ :=
    exists_elimMatrix_factor hCovV hM₁ hM₂
      (fun j ↦ ((morePrivate_iff (mech₂ j) (mech₁ j) (C j) (covV j) T).mp (hPriv j)).1)
  have hM₂t : M₂ᵀ = Pᵀ * M₁ᵀ := by rw [hM₂_eq, transpose_mul]
  have hq : detDof sys T M₂ ≤ detDof sys T M₁ := by
    rw [detDof_def, detDof_def, hM₂t, Matrix.mul_assoc]
    exact Matrix.rank_mul_le_right _ _
  have hSigmaP₁ : (processedNoiseCov sys mech₁ C covV T M₁).PosDef :=
    processedNoiseCov_posDef hCovV hM₁.1
  have hCovLe :
      Pᵀ * processedNoiseCov sys mech₁ C covV T M₁ * P ≤
        processedNoiseCov sys mech₂ C covV T M₂ :=
    processedNoiseCov_priv_le hCovV hM₂ hM₂_eq hPriv
  have hSand1 :
      P * (processedNoiseCov sys mech₂ C covV T M₂)⁻¹ * Pᵀ ≤
        P * (Pᵀ * processedNoiseCov sys mech₁ C covV T M₁ * P)⁻¹ * Pᵀ := by
    have hQ₁ : (Pᵀ * processedNoiseCov sys mech₁ C covV T M₁ * P).PosDef := by
      simpa using posDef_transpose_mul_posDef_mul_add_posSemidef hSigmaP₁ PosSemidef.zero hPinj
    exact PosSemidef.conj_mul_le (PosDef.inv_le_inv hQ₁ hCovLe) P
  have hSand2 :
      P * (Pᵀ * processedNoiseCov sys mech₁ C covV T M₁ * P)⁻¹ * Pᵀ ≤
        (processedNoiseCov sys mech₁ C covV T M₁)⁻¹ := by
    simpa using posDef_inv_ge_of_fullColRank hSigmaP₁ PosSemidef.zero hPinj
  have hSand :
      P * (processedNoiseCov sys mech₂ C covV T M₂)⁻¹ * Pᵀ ≤
        (processedNoiseCov sys mech₁ C covV T M₁)⁻¹ :=
    le_trans hSand1 hSand2
  have hLambda :
      detSnrMatrix sys mech₂ C covV T M₂ ≤ detSnrMatrix sys mech₁ C covV T M₁ := by
    let B₁ := M₁ᵀ * impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ)
    have hL₂ :
        detSnrMatrix sys mech₂ C covV T M₂ =
          B₁ᵀ * (P * (processedNoiseCov sys mech₂ C covV T M₂)⁻¹ * Pᵀ) * B₁ := by
      simp only [detSnrMatrix_def, B₁, hM₂t, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [hL₂, detSnrMatrix_def]
    exact PosSemidef.mul_conj_le hSand B₁
  refine ⟨hq, hLambda, fun a ↦ ?_⟩
  have hnonneg :
      0 ≤ a ⬝ᵥ ((detSnrMatrix sys mech₁ C covV T M₁ -
        detSnrMatrix sys mech₂ C covV T M₂) *ᵥ a) :=
    (Matrix.le_iff.mp hLambda).re_dotProduct_nonneg a
  rw [sub_mulVec, dotProduct_sub] at hnonneg
  rw [detSnr_def, detSnr_def]
  linarith

/-- **Sharp positive-definite repair of Theorem 5.1 (ii) (`main.tex:1159-1165`)**:
when $\Lambda^{(2)} > 0$ (e.g. $q^{(2)} = T n_1$), there exist extremal generalized eigenvalues
$1 \le \mu_{\min} \le \mu_{\max}$ bounding every generalized eigenvalue of $(\Lambda^{(1)},
\Lambda^{(2)})$ such that
$\lambda^{(2)} \mu_{\max} \ge \lambda^{(1)} \ge \lambda^{(2)} \mu_{\min} \ge \lambda^{(2)}$ for
every attack vector $a$. -/
theorem thm_limit_info_posDef {k₁ k₂ : Type*} [Fintype k₁] [Fintype k₂]
    [DecidableEq k₁] [DecidableEq k₂] {T : ℕ} [Nonempty (Fin T × n₁)]
    {sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁}
    {mech₂ : ∀ j : I, PrivacyMechanism (p j) (m₂ j)}
    {mech₁ : ∀ j : I, PrivacyMechanism (p j) (m₁ j)}
    {C : ∀ j : I, Matrix (p j) (n j) ℝ}
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef)
    {M₁ : Matrix (Fin T × p₁) k₁ ℝ} {M₂ : Matrix (Fin T × p₁) k₂ ℝ}
    (hM₁ : IsFullEliminationMatrix sys mech₁ C covV T M₁)
    (hM₂ : IsEliminationMatrix sys mech₂ C covV T M₂)
    (hPriv : ∀ j : I, MorePrivate (mech₂ j) (mech₁ j) (C j) (covV j) T)
    (hLambda₂_pd : (detSnrMatrix sys mech₂ C covV T M₂).PosDef) :
    let Λ₁ := detSnrMatrix sys mech₁ C covV T M₁
    let Λ₂ := detSnrMatrix sys mech₂ C covV T M₂
    ∃ μMin μMax : ℝ,
      1 ≤ μMin ∧ μMin ≤ μMax ∧
      IsGenEigenvalue Λ₁ Λ₂ μMin ∧ IsGenEigenvalue Λ₁ Λ₂ μMax ∧
      (∀ μ : ℝ, IsGenEigenvalue Λ₁ Λ₂ μ → μMin ≤ μ ∧ μ ≤ μMax) ∧
      ∀ a : Fin T × n₁ → ℝ,
        let lam₁ := detSnr sys mech₁ C covV T M₁ a
        let lam₂ := detSnr sys mech₂ C covV T M₂ a
        lam₂ * μMax ≥ lam₁ ∧ lam₁ ≥ lam₂ * μMin ∧ lam₂ * μMin ≥ lam₂ := by
  intro Λ₁ Λ₂
  obtain ⟨_, hLambdaLe, _⟩ := thm_limit_info_unconditional hCovV hM₁ hM₂ hPriv
  have hLambda₁_symm : Λ₁.IsSymm := by
    have hInv : (processedNoiseCov sys mech₁ C covV T M₁)⁻¹ᵀ =
        (processedNoiseCov sys mech₁ C covV T M₁)⁻¹ :=
      (processedNoiseCov_posDef hCovV hM₁.1).inv.isHermitian.eq
    simp [Λ₁, detSnrMatrix_def, IsSymm, transpose_mul, hInv, Matrix.mul_assoc]
  obtain ⟨μMin, μMax, h1, h12, hgMin, hgMax, hspec, hbounds⟩ :=
    qcqp_posDef_bounds hLambda₁_symm hLambda₂_pd hLambdaLe
  refine ⟨μMin, μMax, h1, h12, hgMin, hgMax, hspec, fun a ↦ ?_⟩
  intro lam₁ lam₂
  have hlam₂_nonneg : 0 ≤ lam₂ := detSnr_nonneg hCovV hM₂ a
  by_cases hlam₂0 : lam₂ = 0
  · have ha0 : a = 0 := by
      by_contra ha
      exact (hLambda₂_pd.dotProduct_mulVec_pos ha).ne' hlam₂0
    have hlam₁0 : lam₁ = 0 := by
      simp [lam₁, detSnr_def, ha0]
    rw [hlam₁0, hlam₂0]
    simp
  · have hlam₂_pos : 0 < lam₂ := lt_of_le_of_ne hlam₂_nonneg (Ne.symm hlam₂0)
    let c : ℝ := (Real.sqrt lam₂)⁻¹
    let a' : Fin T × n₁ → ℝ := c • a
    have hc_sq : c * c = lam₂⁻¹ := by
      simp only [c]
      rw [← mul_inv, Real.mul_self_sqrt hlam₂_nonneg]
    have ha'2 : a' ⬝ᵥ (Λ₂ *ᵥ a') = 1 := by
      calc a' ⬝ᵥ (Λ₂ *ᵥ a')
          = (c * c) * lam₂ := by
              simp only [a', mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
                lam₂, detSnr_def, Λ₂]
              ring
        _ = lam₂⁻¹ * lam₂ := by rw [hc_sq]
        _ = 1 := inv_mul_cancel₀ hlam₂0
    have ha'1 : a' ⬝ᵥ (Λ₁ *ᵥ a') = lam₂⁻¹ * lam₁ := by
      calc a' ⬝ᵥ (Λ₁ *ᵥ a')
          = (c * c) * lam₁ := by
              simp only [a', mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
                lam₁, detSnr_def, Λ₁]
              ring
        _ = lam₂⁻¹ * lam₁ := by rw [hc_sq]
    obtain ⟨hlow, hhigh⟩ := hbounds 1 a' ha'2
    rw [one_mul, ha'1] at hlow hhigh
    have hlow' : lam₂ * μMin ≤ lam₁ := by
      have hmul := mul_le_mul_of_nonneg_left hlow hlam₂_nonneg
      rwa [← mul_assoc, mul_inv_cancel₀ hlam₂0, one_mul] at hmul
    have hhigh' : lam₁ ≤ lam₂ * μMax := by
      have hmul := mul_le_mul_of_nonneg_left hhigh hlam₂_nonneg
      rwa [← mul_assoc, mul_inv_cancel₀ hlam₂0, one_mul] at hmul
    refine ⟨hhigh', hlow', ?_⟩
    nlinarith

/-- **Sharp subspace repair of Theorem 5.1 (ii) (`main.tex:1159-1165`)**:
when $\Lambda^{(2)} \ne 0$ and $\ker \Lambda^{(2)} \subseteq \ker \Lambda^{(1)}$ (for instance
when $q^{(1)} = q^{(2)}$), there exist extremal restricted generalized eigenvalues
$1 \le \mu_{\min} \le \mu_{\max}$ on $\mathrm{Im}(\Lambda^{(2)})$—attained on
$\{a \in \mathrm{Im}(\Lambda^{(2)}) \mid \lambda^{(2)}(a) = 1\}$—such that
$\lambda^{(2)} \mu_{\max} \ge \lambda^{(1)} \ge \lambda^{(2)} \mu_{\min} \ge \lambda^{(2)}$ for
every attack vector $a$. -/
theorem thm_limit_info_subspace {k₁ k₂ : Type*} [Fintype k₁] [Fintype k₂]
    [DecidableEq k₁] [DecidableEq k₂]
    {sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁}
    {mech₂ : ∀ j : I, PrivacyMechanism (p j) (m₂ j)}
    {mech₁ : ∀ j : I, PrivacyMechanism (p j) (m₁ j)}
    {C : ∀ j : I, Matrix (p j) (n j) ℝ}
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef) {T : ℕ}
    {M₁ : Matrix (Fin T × p₁) k₁ ℝ} {M₂ : Matrix (Fin T × p₁) k₂ ℝ}
    (hM₁ : IsFullEliminationMatrix sys mech₁ C covV T M₁)
    (hM₂ : IsEliminationMatrix sys mech₂ C covV T M₂)
    (hPriv : ∀ j : I, MorePrivate (mech₂ j) (mech₁ j) (C j) (covV j) T)
    (hLambda₂_ne : detSnrMatrix sys mech₂ C covV T M₂ ≠ 0)
    (hKer : LinearMap.ker (detSnrMatrix sys mech₂ C covV T M₂).mulVecLin ≤
      LinearMap.ker (detSnrMatrix sys mech₁ C covV T M₁).mulVecLin) :
    let Λ₁ := detSnrMatrix sys mech₁ C covV T M₁
    let Λ₂ := detSnrMatrix sys mech₂ C covV T M₂
    ∃ μMin μMax : ℝ,
      1 ≤ μMin ∧ μMin ≤ μMax ∧
      IsGenEigenvalue Λ₁ Λ₂ μMin ∧ IsGenEigenvalue Λ₁ Λ₂ μMax ∧
      (∀ μ : ℝ,
        (∃ v ∈ LinearMap.range Λ₂.mulVecLin, v ≠ 0 ∧ (Λ₁ - μ • Λ₂) *ᵥ v = 0) →
        μMin ≤ μ ∧ μ ≤ μMax) ∧
      (∃ aMin ∈ LinearMap.range Λ₂.mulVecLin,
        detSnr sys mech₂ C covV T M₂ aMin = 1 ∧
        detSnr sys mech₁ C covV T M₁ aMin = μMin) ∧
      (∃ aMax ∈ LinearMap.range Λ₂.mulVecLin,
        detSnr sys mech₂ C covV T M₂ aMax = 1 ∧
        detSnr sys mech₁ C covV T M₁ aMax = μMax) ∧
      ∀ a : Fin T × n₁ → ℝ,
        let lam₁ := detSnr sys mech₁ C covV T M₁ a
        let lam₂ := detSnr sys mech₂ C covV T M₂ a
        lam₂ * μMax ≥ lam₁ ∧ lam₁ ≥ lam₂ * μMin ∧ lam₂ * μMin ≥ lam₂ := by
  intro Λ₁ Λ₂
  obtain ⟨_, hLambdaLe, _⟩ := thm_limit_info_unconditional hCovV hM₁ hM₂ hPriv
  have hLambda₁_symm : Λ₁.IsSymm := by
    have hInv : (processedNoiseCov sys mech₁ C covV T M₁)⁻¹ᵀ =
        (processedNoiseCov sys mech₁ C covV T M₁)⁻¹ :=
      (processedNoiseCov_posDef hCovV hM₁.1).inv.isHermitian.eq
    simp [Λ₁, detSnrMatrix_def, IsSymm, transpose_mul, hInv, Matrix.mul_assoc]
  have hLambda₂_psd : Λ₂.PosSemidef := by
    have hSigmaP₂ := processedNoiseCov_posDef hCovV hM₂
    rw [show Λ₂ = detSnrMatrix sys mech₂ C covV T M₂ from rfl, detSnrMatrix_def]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hSigmaP₂.inv.posSemidef.conjTranspose_mul_mul_same
        (M₂ᵀ * impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ))
  obtain ⟨μMin, μMax, h1, h12, hgMin, hgMax, hspec, hlam_all⟩ :=
    qcqp_posSemidef_subspace hLambda₁_symm hLambda₂_psd hLambdaLe hLambda₂_ne hKer
  obtain ⟨hbounds, ⟨aMin, haMin_r, haMin₂, haMin₁⟩, ⟨aMax, haMax_r, haMax₂, haMax₁⟩⟩ :=
    hlam_all (zero_le_one : (0 : ℝ) ≤ 1)
  refine ⟨μMin, μMax, h1, h12, hgMin, hgMax, hspec,
    ⟨aMin, haMin_r, haMin₂, by simpa [detSnr_def, Λ₁] using haMin₁⟩,
    ⟨aMax, haMax_r, haMax₂, by simpa [detSnr_def, Λ₁] using haMax₁⟩, fun a ↦ ?_⟩
  intro lam₁ lam₂
  have hlam₂_nonneg : 0 ≤ lam₂ := detSnr_nonneg hCovV hM₂ a
  by_cases hlam₂0 : lam₂ = 0
  · have hker₂ : a ∈ LinearMap.ker Λ₂.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply]
      have hSigmaP₂ := processedNoiseCov_posDef hCovV hM₂
      let B₂ := M₂ᵀ * impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ)
      have hB₂a : B₂ *ᵥ a = 0 := by
        by_contra hne
        have hpos :
            0 < (B₂ *ᵥ a) ⬝ᵥ ((processedNoiseCov sys mech₂ C covV T M₂)⁻¹ *ᵥ (B₂ *ᵥ a)) := by
          simpa only [star_trivial] using hSigmaP₂.inv.dotProduct_mulVec_pos hne
        have hq :
            lam₂ = (B₂ *ᵥ a) ⬝ᵥ ((processedNoiseCov sys mech₂ C covV T M₂)⁻¹ *ᵥ (B₂ *ᵥ a)) := by
          rw [show lam₂ = detSnr sys mech₂ C covV T M₂ a from rfl, detSnr_def, detSnrMatrix_def,
            ← mulVec_mulVec, ← mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        linarith
      rw [show Λ₂ = detSnrMatrix sys mech₂ C covV T M₂ from rfl, detSnrMatrix_def,
        ← mulVec_mulVec, ← mulVec_mulVec]
      change B₂ᵀ *ᵥ ((processedNoiseCov sys mech₂ C covV T M₂)⁻¹ *ᵥ (B₂ *ᵥ a)) = 0
      rw [hB₂a, mulVec_zero, mulVec_zero]
    have hker₁ : a ∈ LinearMap.ker Λ₁.mulVecLin := hKer hker₂
    rw [LinearMap.mem_ker, mulVecLin_apply] at hker₁
    have hlam₁0 : lam₁ = 0 := by
      simp [lam₁, detSnr_def, Λ₁, hker₁]
    rw [hlam₁0, hlam₂0]
    simp
  · have hlam₂_pos : 0 < lam₂ := lt_of_le_of_ne hlam₂_nonneg (Ne.symm hlam₂0)
    let c : ℝ := (Real.sqrt lam₂)⁻¹
    let a' : Fin T × n₁ → ℝ := c • a
    have hc_sq : c * c = lam₂⁻¹ := by
      simp only [c]
      rw [← mul_inv, Real.mul_self_sqrt hlam₂_nonneg]
    have ha'2 : a' ⬝ᵥ (Λ₂ *ᵥ a') = 1 := by
      calc a' ⬝ᵥ (Λ₂ *ᵥ a')
          = (c * c) * lam₂ := by
              simp only [a', mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
                lam₂, detSnr_def, Λ₂]
              ring
        _ = lam₂⁻¹ * lam₂ := by rw [hc_sq]
        _ = 1 := inv_mul_cancel₀ hlam₂0
    have ha'1 : a' ⬝ᵥ (Λ₁ *ᵥ a') = lam₂⁻¹ * lam₁ := by
      calc a' ⬝ᵥ (Λ₁ *ᵥ a')
          = (c * c) * lam₁ := by
              simp only [a', mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
                lam₁, detSnr_def, Λ₁]
              ring
        _ = lam₂⁻¹ * lam₁ := by rw [hc_sq]
    obtain ⟨hlow, hhigh⟩ := hbounds a' ha'2
    rw [one_mul, ha'1] at hlow hhigh
    have hlow' : lam₂ * μMin ≤ lam₁ := by
      have hmul := mul_le_mul_of_nonneg_left hlow hlam₂_nonneg
      rwa [← mul_assoc, mul_inv_cancel₀ hlam₂0, one_mul] at hmul
    have hhigh' : lam₁ ≤ lam₂ * μMax := by
      have hmul := mul_le_mul_of_nonneg_left hhigh hlam₂_nonneg
      rwa [← mul_assoc, mul_inv_cancel₀ hlam₂0, one_mul] at hmul
    refine ⟨hhigh', hlow', ?_⟩
    nlinarith

private noncomputable def twoSubsysSysCE :
    SubsystemDynamics (Fin 2) ((_ : Fin 1) × Fin 2) (Fin 2) (Fin 2) where
  A₁ := 1
  B₁ := Matrix.of fun i p ↦ if i = p.2 then 1 else 0
  C₁ := 1
  Ba₁ := 1
  covW₁ := 1
  covV₁ := 1
  covX0 := 1
  hCovW₁ := Matrix.PosDef.one
  hCovV₁ := Matrix.PosDef.one
  hCovX0 := Matrix.PosSemidef.one

private noncomputable def twoSubsysMech₁CE : Fin 1 → PrivacyMechanism (Fin 2) (Fin 2) := fun _ ↦ {
  S := 1
  covRTil := 1
  hS := fun _ _ h ↦ by simpa [one_vecMul] using h
  hCovRTil := Matrix.PosSemidef.one
}

private noncomputable def twoSubsysMech₂CE : Fin 1 → PrivacyMechanism (Fin 2) (Fin 1) := fun _ ↦ {
  S := !![(1 : ℝ), 0]
  covRTil := 1
  hS := by
    intro v w hvw
    have h0 := congr_fun hvw 0
    simp only [vecMul, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, mul_one] at h0
    ext i
    rw [Subsingleton.elim i 0]
    exact h0
  hCovRTil := Matrix.PosSemidef.one
}

private noncomputable def twoSubsysM₁CE : Matrix (Fin 1 × Fin 2) (Fin 2) ℝ :=
  Matrix.of fun ti j ↦ if ti.2 = j then 1 else 0

private noncomputable def twoSubsysM₂CE : Matrix (Fin 1 × Fin 2) (Fin 1) ℝ :=
  Matrix.of fun ti _ ↦ if ti.2 = 0 then 1 else 0

private lemma twoSubsysM₁CE_apply (t : Fin 1) (i j : Fin 2) :
    twoSubsysM₁CE (t, i) j = if i = j then 1 else 0 :=
  rfl

private lemma twoSubsysM₁CE_transpose_apply (j : Fin 2) (t : Fin 1) (i : Fin 2) :
    twoSubsysM₁CEᵀ j (t, i) = if i = j then 1 else 0 :=
  rfl

private lemma twoSubsysM₂CE_apply (t : Fin 1) (i : Fin 2) (j : Fin 1) :
    twoSubsysM₂CE (t, i) j = if i = 0 then 1 else 0 :=
  rfl

private lemma twoSubsys_hPriv₂₁ :
    ∀ j : Fin 1, MorePrivate (twoSubsysMech₂CE j) (twoSubsysMech₁CE j)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 := by
  intro j
  refine morePrivate_of_factor_and_noise_le Matrix.PosDef.one 1 (P := !![(1 : ℝ), 0]) ?_ ?_ ?_
  · intro v w hvw
    have h0 := congr_fun hvw 0
    simp only [vecMul, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, mul_one] at h0
    ext i
    rw [Subsingleton.elim i 0]
    exact h0
  · ext i k
    fin_cases i; fin_cases k <;> simp [twoSubsysMech₁CE, twoSubsysMech₂CE, Matrix.mul_apply]
  · rw [Matrix.le_iff]
    have hsub :
        (twoSubsysMech₂CE j).covRTil -
            !![(1 : ℝ), 0] * (twoSubsysMech₁CE j).covRTil * !![(1 : ℝ), 0]ᵀ = 0 := by
      rw [show (!![(1 : ℝ), 0]ᵀ : Matrix (Fin 2) (Fin 1) ℝ) = !![1; 0] by
        ext r c; fin_cases r <;> fin_cases c <;> rfl]
      ext i k
      fin_cases i; fin_cases k
      simp [twoSubsysMech₁CE, twoSubsysMech₂CE]
    rw [hsub]
    exact Matrix.PosSemidef.zero

private lemma twoSubsys_sharedObs₁_eq :
    sharedObsMatrix twoSubsysMech₁CE (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 = 1 := by
  ext ⟨t₁, ⟨j₁, i₁⟩⟩ ⟨t₂, ⟨j₂, i₂⟩⟩
  fin_cases t₁; fin_cases t₂; fin_cases j₁; fin_cases j₂; fin_cases i₁ <;> fin_cases i₂ <;>
    (dsimp only; simp [sharedObsMatrix_def, aggSelectionMatrix_def, aggOutputMatrix_def,
      twoSubsysMech₁CE, blockDiagonal'_apply, Matrix.mul_apply, Fintype.sum_sigma,
      Fin.zero_eta, Fin.mk_one, Matrix.one_apply])

private lemma twoSubsys_M₁_inj : Function.Injective twoSubsysM₁CE.mulVec := by
  intro v w hvw
  ext i
  have h0 := congrFun hvw (0, i)
  simpa [twoSubsysM₁CE, mulVec, dotProduct] using h0

private lemma twoSubsys_M₂_inj : Function.Injective twoSubsysM₂CE.mulVec := by
  intro v w hvw
  ext i
  have h0 := congrFun hvw (0, 0)
  rw [Subsingleton.elim i 0]
  simpa [twoSubsysM₂CE, mulVec, dotProduct] using h0

private lemma twoSubsys_M₁_full :
    IsFullEliminationMatrix twoSubsysSysCE twoSubsysMech₁CE
      (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 twoSubsysM₁CE := by
  have hH_unit :
      IsUnit (sharedObsMatrix twoSubsysMech₁CE (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1) :=
    twoSubsys_sharedObs₁_eq ▸ isUnit_one
  have hP_id :
      (sharedGramMatrix twoSubsysMech₁CE (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1).pinv *
        sharedGramMatrix twoSubsysMech₁CE (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
          (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 = 1 := by
    have h1 := (pinv_mul_self_of_posDef_gram
      (sharedObsMatrix twoSubsysMech₁CE (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1)
      (sharedNoiseCov_posDef twoSubsysMech₁CE (fun _ ↦ Matrix.PosDef.one) 1)).1
    rw [sharedGramMatrix_def, h1, IsUnit.pinv_eq_inv hH_unit,
      Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hH_unit)]
  refine ⟨⟨twoSubsys_M₁_inj, ?_⟩, fun v _ ↦ ?_⟩
  · simp [hP_id]
  · refine ⟨fun i ↦ v (0, i), ?_⟩
    ext ⟨t, i⟩
    fin_cases t
    simp [twoSubsysM₁CE, mulVec, dotProduct]

private lemma twoSubsys_H₂_proj :
    (sharedGramMatrix twoSubsysMech₂CE (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1).pinv *
      sharedGramMatrix twoSubsysMech₂CE (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 =
        Matrix.of fun p q : Fin 1 × ((_ : Fin 1) × Fin 2) ↦
          if p.2.2 = 0 ∧ q.2.2 = 0 then 1 else 0 := by
  have h1 := (pinv_mul_self_of_posDef_gram
    (sharedObsMatrix twoSubsysMech₂CE (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1)
    (sharedNoiseCov_posDef twoSubsysMech₂CE (fun _ ↦ Matrix.PosDef.one) 1)).1
  rw [sharedGramMatrix_def, h1]
  let G₂ : Matrix (Fin 1 × ((_ : Fin 1) × Fin 2)) (Fin 1 × ((_ : Fin 1) × Fin 1)) ℝ :=
    Matrix.of fun p q ↦ if p.2.2 = 0 then 1 else 0
  have hH₂_eval :
      ∀ (t₁ j₁ i₁ t₂ j₂ : Fin 1) (i₂ : Fin 2),
        sharedObsMatrix twoSubsysMech₂CE (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1
          (t₁, ⟨j₁, i₁⟩) (t₂, ⟨j₂, i₂⟩) = if i₂ = 0 then 1 else 0 := by
    intro t₁ j₁ i₁ t₂ j₂ i₂
    fin_cases t₁; fin_cases t₂; fin_cases j₁; fin_cases j₂; fin_cases i₁; fin_cases i₂ <;>
      (dsimp; simp [sharedObsMatrix_def, aggSelectionMatrix_def, aggOutputMatrix_def,
        twoSubsysMech₂CE, Matrix.mul_apply, Fintype.sum_sigma, blockDiagonal'_apply,
        Matrix.one_apply, cast_eq])
  have hmp :
      IsMoorePenroseInverse
        (sharedObsMatrix twoSubsysMech₂CE (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1) G₂ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext r c
      rcases r with ⟨t₁, j₁, i₁⟩; rcases c with ⟨t₂, j₂, i₂⟩
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sigma, hH₂_eval, G₂,
        Matrix.of_apply]
      fin_cases t₁; fin_cases t₂; fin_cases j₁; fin_cases j₂; fin_cases i₁; fin_cases i₂ <;>
        (dsimp; simp)
    · ext r c
      rcases r with ⟨t₁, j₁, i₁⟩; rcases c with ⟨t₂, j₂, i₂⟩
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sigma, hH₂_eval, G₂,
        Matrix.of_apply]
      fin_cases t₁; fin_cases t₂; fin_cases j₁; fin_cases j₂
      fin_cases i₁ <;> (fin_cases i₂; dsimp; simp)
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
      ext r c
      rcases r with ⟨t₁, j₁, i₁⟩; rcases c with ⟨t₂, j₂, i₂⟩
      simp only [Matrix.transpose_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Fintype.sum_sigma, hH₂_eval, G₂, Matrix.of_apply]
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
      ext r c
      rcases r with ⟨t₁, j₁, i₁⟩; rcases c with ⟨t₂, j₂, i₂⟩
      simp only [Matrix.transpose_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Fintype.sum_sigma, hH₂_eval, G₂, Matrix.of_apply]
      simp [mul_comm]
  rw [← IsMoorePenroseInverse.eq_pinv hmp]
  ext r c
  rcases r with ⟨t₁, j₁, i₁⟩; rcases c with ⟨t₂, j₂, i₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sigma, hH₂_eval, G₂,
    Matrix.of_apply]
  fin_cases t₁; fin_cases t₂; fin_cases j₁; fin_cases j₂; fin_cases i₁ <;> fin_cases i₂ <;>
    (dsimp; simp)

private lemma twoSubsys_M₂_full :
    IsFullEliminationMatrix twoSubsysSysCE twoSubsysMech₂CE
      (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 twoSubsysM₂CE := by
  refine ⟨⟨twoSubsys_M₂_inj, ?_⟩, fun v hv ↦ ?_⟩
  · rw [twoSubsys_H₂_proj]
    ext r c
    rcases c with ⟨tc, ic⟩
    fin_cases r; fin_cases tc; fin_cases ic <;>
      (dsimp; simp [twoSubsysM₂CE_apply, twoSubsysSysCE, Matrix.mul_apply,
        Fintype.sum_prod_type, Fintype.sum_sigma, Fin.sum_univ_two])
  · have hv1 := congrFun hv ⟨0, ⟨0, 1⟩⟩
    rw [twoSubsys_H₂_proj] at hv1
    simp [twoSubsysSysCE, mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_prod_type,
      Fintype.sum_sigma] at hv1
    refine ⟨fun _ ↦ v (0, 0), ?_⟩
    ext ⟨t, i⟩
    fin_cases t; fin_cases i
    · simp [twoSubsysM₂CE, mulVec, dotProduct]
    · simp [twoSubsysM₂CE, mulVec, dotProduct, hv1]

private lemma twoSubsys_hq₁ : detDof twoSubsysSysCE 1 twoSubsysM₁CE = 2 := by
  let B₁ := twoSubsysM₁CEᵀ *
    impulseToeplitz 1 twoSubsysSysCE.C₁ twoSubsysSysCE.A₁ (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hM₁_Fa_right_inv :
      B₁ * (Matrix.of fun (p : Fin 1 × Fin 2) (q : Fin 2) ↦ if p.2 = q then (1 : ℝ) else 0) =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    simp only [B₁, twoSubsysM₁CE_apply, twoSubsysSysCE, Matrix.mul_apply,
      Fintype.sum_prod_type, impulseToeplitz_apply, Matrix.of_apply, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> (dsimp; simp [Matrix.one_apply])
  rw [detDof_def]
  refine le_antisymm ?_ ?_
  · calc B₁.rank ≤ Fintype.card (Fin 2) := Matrix.rank_le_card_height _
      _ = 2 := Fintype.card_fin 2
  · calc 2 = Fintype.card (Fin 2) := (Fintype.card_fin 2).symm
      _ = (1 : Matrix (Fin 2) (Fin 2) ℝ).rank := Matrix.rank_one.symm
      _ = (B₁ * (Matrix.of fun (p : Fin 1 × Fin 2) (q : Fin 2) ↦
            if p.2 = q then (1 : ℝ) else 0)).rank := by rw [hM₁_Fa_right_inv]
      _ ≤ B₁.rank := Matrix.rank_mul_le_left _ _

private lemma twoSubsys_hq₂ : detDof twoSubsysSysCE 1 twoSubsysM₂CE = 1 := by
  rw [detDof_def]
  let A₂ : Matrix (Fin 1) (Fin 1 × Fin 2) ℝ :=
    Matrix.of fun (_ : Fin 1) (q : Fin 1 × Fin 2) ↦ if q.2 = 0 then (1 : ℝ) else 0
  have hprod :
      twoSubsysM₂CEᵀ *
        impulseToeplitz 1 twoSubsysSysCE.C₁ twoSubsysSysCE.A₁ (1 : Matrix (Fin 2) (Fin 2) ℝ) =
          A₂ := by
    ext r ⟨t, i⟩
    fin_cases r; fin_cases t; fin_cases i <;>
      simp [A₂, twoSubsysM₂CE_apply, twoSubsysSysCE, Matrix.mul_apply,
        Fintype.sum_prod_type]
  rw [hprod]
  refine le_antisymm ?_ ?_
  · calc A₂.rank ≤ Fintype.card (Fin 1) := Matrix.rank_le_card_height _
      _ = 1 := Fintype.card_fin 1
  · rw [Nat.one_le_iff_ne_zero]
    intro hr0
    have hrange : LinearMap.range A₂.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr0
    have hvec : A₂ *ᵥ (fun q : Fin 1 × Fin 2 ↦ if q.2 = 0 then (1 : ℝ) else 0) = 0 := by
      have hmem :
          A₂.mulVecLin (fun q : Fin 1 × Fin 2 ↦ if q.2 = 0 then (1 : ℝ) else 0) ∈
            LinearMap.range A₂.mulVecLin :=
        LinearMap.mem_range_self _ _
      rw [hrange] at hmem
      exact hmem
    have h00 := congrFun hvec 0
    simp [A₂, mulVec, dotProduct, Fintype.sum_prod_type] at h00

/-- **Concrete 2-subsystem counterexample to unguarded Theorem 5.1 (ii)
(`main.tex:1159-1165`)**: for $N = 2$, $T = 1$, $n_1 = n_2 = 2$, $C_1 = C_2 = B_1 = I_2$,
$\Sigma_{w_1} = \Sigma_{v_1} = \Sigma_{v_2} = \Sigma_{x_1(0)} = I_2$,
$\mathcal{M}_2^{(1)} = (I_2, I_2)$, and $\mathcal{M}_2^{(2)} = ([1 \;\; 0], I_1)$, all standing
assumptions of Sections 2–5 hold with $\mathcal{M}_2^{(2)} \ge \mathcal{M}_2^{(1)}$ and
$q^{(1)} = 2 > 1 = q^{(2)}$, yet for the attack vector $a = [0, 1]^T$ we have $\lambda^{(2)} = 0$
and $\lambda^{(1)} > 0$, so $\lambda^{(2)} \mu_{\max} \ge \lambda^{(1)}$ fails for every
$\mu_{\max} \in \mathbb{R}$. -/
theorem thm_limit_info_singular_counterexample :
    ∃ (sys : SubsystemDynamics (Fin 2) ((_ : Fin 1) × Fin 2) (Fin 2) (Fin 2))
      (mech₁ : Fin 1 → PrivacyMechanism (Fin 2) (Fin 2))
      (mech₂ : Fin 1 → PrivacyMechanism (Fin 2) (Fin 1))
      (C : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ)
      (covV : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ)
      (M₁ : Matrix (Fin 1 × Fin 2) (Fin 2) ℝ)
      (M₂ : Matrix (Fin 1 × Fin 2) (Fin 1) ℝ)
      (a : Fin 1 × Fin 2 → ℝ),
      (∀ j, (covV j).PosDef) ∧
      IsFullEliminationMatrix sys mech₁ C covV 1 M₁ ∧
      IsFullEliminationMatrix sys mech₂ C covV 1 M₂ ∧
      (∀ j, MorePrivate (mech₂ j) (mech₁ j) (C j) (covV j) 1) ∧
      detDof sys 1 M₁ = 2 ∧
      detDof sys 1 M₂ = 1 ∧
      detSnr sys mech₂ C covV 1 M₂ a = 0 ∧
      0 < detSnr sys mech₁ C covV 1 M₁ a ∧
      ∀ μMax : ℝ, ¬ (detSnr sys mech₂ C covV 1 M₂ a * μMax ≥
        detSnr sys mech₁ C covV 1 M₁ a) := by
  let C : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let covV : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let a : Fin 1 × Fin 2 → ℝ := fun ti ↦ if ti.2 = 1 then 1 else 0
  have hCovV : ∀ j : Fin 1, (covV j).PosDef := fun _ ↦ Matrix.PosDef.one
  have hM₁_full := twoSubsys_M₁_full
  have hM₂_full := twoSubsys_M₂_full
  have hlam₂ : detSnr twoSubsysSysCE twoSubsysMech₂CE C covV 1 twoSubsysM₂CE a = 0 := by
    have hMa :
        (twoSubsysM₂CEᵀ *
            impulseToeplitz 1 twoSubsysSysCE.C₁ twoSubsysSysCE.A₁
              (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ a = 0 := by
      ext r
      fin_cases r
      simp [twoSubsysM₂CE_apply, twoSubsysSysCE, a, Matrix.mul_apply, mulVec, dotProduct,
        Fintype.sum_prod_type]
    rw [detSnr_def, detSnrMatrix_def, ← mulVec_mulVec, hMa, mulVec_zero, dotProduct_zero]
  have hlam₁_pos : 0 < detSnr twoSubsysSysCE twoSubsysMech₁CE C covV 1 twoSubsysM₁CE a := by
    have hSigmaP₁ := processedNoiseCov_posDef hCovV hM₁_full.1
    let v : Fin 2 → ℝ :=
      (twoSubsysM₁CEᵀ *
          impulseToeplitz 1 twoSubsysSysCE.C₁ twoSubsysSysCE.A₁
            (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ a
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hv1 := congrFun hv0 1
      simp [v, twoSubsysM₁CE_apply, twoSubsysSysCE, a, Matrix.mul_apply, mulVec,
        dotProduct, Fintype.sum_prod_type] at hv1
    have hquad_eq :
        detSnr twoSubsysSysCE twoSubsysMech₁CE C covV 1 twoSubsysM₁CE a =
          v ⬝ᵥ ((processedNoiseCov twoSubsysSysCE twoSubsysMech₁CE C covV 1 twoSubsysM₁CE)⁻¹ *ᵥ
            v) := by
      rw [detSnr_def, detSnrMatrix_def, ← mulVec_mulVec, ← mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hquad_eq]
    simpa only [star_trivial] using hSigmaP₁.inv.dotProduct_mulVec_pos hv_ne
  refine ⟨twoSubsysSysCE, twoSubsysMech₁CE, twoSubsysMech₂CE, C, covV, twoSubsysM₁CE,
    twoSubsysM₂CE, a, hCovV, hM₁_full, hM₂_full, twoSubsys_hPriv₂₁, twoSubsys_hq₁, twoSubsys_hq₂,
    hlam₂, hlam₁_pos, fun μMax hle ↦ ?_⟩
  rw [hlam₂, zero_mul] at hle
  linarith

end DetectionParameterComparison

/-! ### 3. Security–Privacy Trade-off Condition and Same-Subspace Strict Trade-off -/

section TradeoffAndSameSubspace

variable {I : Type*} [Fintype I] [DecidableEq I]
  {n₁ p₁ r₁ : Type*} {n p m₁ m₂ : I → Type*}
  [Fintype n₁] [Fintype p₁] [Fintype r₁] [DecidableEq n₁]
  [∀ j, Fintype (n j)] [∀ j, Fintype (p j)] [∀ j, Fintype (m₁ j)] [∀ j, Fintype (m₂ j)]
  [∀ j, DecidableEq (n j)] [∀ j, DecidableEq (m₁ j)] [∀ j, DecidableEq (m₂ j)]

/-- Security–privacy trade-off predicate (Theorem 5.2, `main.tex:1263-1271`): for
false-alarm probability $P_F$ and attack vector $a$, a trade-off exists between mechanisms
$\{\mathcal{M}_j^{(1)}\}$ and $\{\mathcal{M}_j^{(2)}\}$ when the detection probability under the
more private mechanisms does not exceed that under the less private mechanisms:
$P_D(q^{(2)}, \lambda^{(2)}, P_F) \le P_D(q^{(1)}, \lambda^{(1)}, P_F)$. -/
@[expose] noncomputable def HasSecurityPrivacyTradeoff {k₁ k₂ : Type*}
    [Fintype k₁] [Fintype k₂] [DecidableEq k₁] [DecidableEq k₂]
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech₂ : ∀ j : I, PrivacyMechanism (p j) (m₂ j))
    (mech₁ : ∀ j : I, PrivacyMechanism (p j) (m₁ j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ)
    (M₁ : Matrix (Fin T × p₁) k₁ ℝ) (M₂ : Matrix (Fin T × p₁) k₂ ℝ)
    (a : Fin T × n₁ → ℝ) (pf : ℝ) : Prop :=
  detProb (detDof sys T M₂) (detSnr sys mech₂ C covV T M₂ a) pf ≤
    detProb (detDof sys T M₁) (detSnr sys mech₁ C covV T M₁ a) pf

omit [∀ j, DecidableEq (n j)] in
/-- **Theorem 5.2 (`main.tex:1263-1271`)**: analytical characterization of the
existence of a security–privacy trade-off at false-alarm level $P_F$ and attack $a$. -/
theorem thm_tradeoff_cond_iff {k₁ k₂ : Type*}
    [Fintype k₁] [Fintype k₂] [DecidableEq k₁] [DecidableEq k₂]
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech₂ : ∀ j : I, PrivacyMechanism (p j) (m₂ j))
    (mech₁ : ∀ j : I, PrivacyMechanism (p j) (m₁ j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ)
    (M₁ : Matrix (Fin T × p₁) k₁ ℝ) (M₂ : Matrix (Fin T × p₁) k₂ ℝ)
    (a : Fin T × n₁ → ℝ) (pf : ℝ) :
    HasSecurityPrivacyTradeoff sys mech₂ mech₁ C covV T M₁ M₂ a pf ↔
      detProb (detDof sys T M₂) (detSnr sys mech₂ C covV T M₂ a) pf ≤
        detProb (detDof sys T M₁) (detSnr sys mech₁ C covV T M₁ a) pf :=
  Iff.rfl

/-- **Trade-off regime witness (`main.tex:1254-1261`, Figure 4)**: when a more
private mechanism shares the same degrees of freedom ($q^{(1)} = q^{(2)}$) or strictly lowers
SNR sufficiently ($\lambda^{(2)} \le \lambda^{(1)}$ at $q^{(2)} = q^{(1)}$), a trade-off holds:
$P_D(q, \lambda^{(2)}, P_F) \le P_D(q, \lambda^{(1)}, P_F)$. -/
theorem exists_strict_tradeoff_witness {q : ℕ} {lam₁ lam₂ : ℝ} (hlam : lam₂ ≤ lam₁)
    (pf : ℝ) :
    detProb (q : ℝ) lam₂ pf ≤ detProb (q : ℝ) lam₁ pf :=
  detProb_mono_snr (Nat.cast_nonneg q) hlam pf

/-- **Counter-trade-off witness (`main.tex:1272-1277`, `1476-1491`)**: when a more private
mechanism reduces the number of observed attack degrees of freedom ($0 < q^{(2)} < q^{(1)}$) while
preserving positive attack SNR ($\lambda^{(1)} = \lambda^{(2)} > 0$), the detection probability
strictly increases ($P_D(q^{(1)}, \lambda^{(1)}, P_F) < P_D(q^{(2)}, \lambda^{(2)}, P_F)$),
demonstrating the counter-intuitive non-strictness of the security–privacy trade-off. -/
theorem exists_counter_tradeoff_witness {q₁ q₂ : ℕ} (hq₂ : 0 < q₂) (hq : q₂ < q₁)
    {lam : ℝ} (hlam : 0 < lam) {pf : ℝ} (hpf0 : 0 < pf) (hpf1 : pf < 1) :
    detProb (q₁ : ℝ) lam pf < detProb (q₂ : ℝ) lam pf := by
  exact detProb_strictAnti_dof (Nat.cast_pos.mpr hq₂) (Nat.cast_lt.mpr hq) hlam hpf0 hpf1

/-- **Corollary 5.3 (same shared measurement subspace,
`main.tex:1285-1306`)**: if $\mathcal{M}_j^{(2)} \ge \mathcal{M}_j^{(1)}$ and
$\mathrm{Im}((S_j^{(2)})^T) = \mathrm{Im}((S_j^{(1)})^T)$ for all $j \in \mathcal{S}_{-1}$, then
$q^{(1)} = q^{(2)}$ and $P_D(q^{(2)}, \lambda^{(2)}, P_F) \le P_D(q^{(1)}, \lambda^{(1)}, P_F)$
for every attack vector $a$ and false-alarm probability $P_F \in (0, 1)$. -/
theorem cor_limit_meas_same_subspace {k₁ k₂ : Type*}
    [Fintype k₁] [Fintype k₂] [DecidableEq k₁] [DecidableEq k₂]
    {sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁}
    {mech₂ : ∀ j : I, PrivacyMechanism (p j) (m₂ j)}
    {mech₁ : ∀ j : I, PrivacyMechanism (p j) (m₁ j)}
    {C : ∀ j : I, Matrix (p j) (n j) ℝ}
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef) {T : ℕ}
    {M₁ : Matrix (Fin T × p₁) k₁ ℝ} {M₂ : Matrix (Fin T × p₁) k₂ ℝ}
    (hM₁ : IsFullEliminationMatrix sys mech₁ C covV T M₁)
    (hM₂ : IsFullEliminationMatrix sys mech₂ C covV T M₂)
    (hPriv : ∀ j : I, MorePrivate (mech₂ j) (mech₁ j) (C j) (covV j) T)
    (hSubspace : ∀ j : I,
      LinearMap.range (mech₂ j).Sᵀ.mulVecLin = LinearMap.range (mech₁ j).Sᵀ.mulVecLin) :
    detDof sys T M₁ = detDof sys T M₂ ∧
      ∀ (a : Fin T × n₁ → ℝ) {pf : ℝ}, 0 < pf → pf < 1 →
        detProb (detDof sys T M₂) (detSnr sys mech₂ C covV T M₂ a) pf ≤
          detProb (detDof sys T M₁) (detSnr sys mech₁ C covV T M₁ a) pf := by
  obtain ⟨P₂₁, _, hM₂_eq⟩ :=
    exists_elimMatrix_factor hCovV hM₁ hM₂.1 (fun j ↦ (hSubspace j).le)
  obtain ⟨P₁₂, _, hM₁_eq⟩ :=
    exists_elimMatrix_factor hCovV hM₂ hM₁.1 (fun j ↦ (hSubspace j).ge)
  have hM₂t : M₂ᵀ = P₂₁ᵀ * M₁ᵀ := by rw [hM₂_eq, transpose_mul]
  have hM₁t : M₁ᵀ = P₁₂ᵀ * M₂ᵀ := by rw [hM₁_eq, transpose_mul]
  have hq_le1 : detDof sys T M₂ ≤ detDof sys T M₁ := by
    rw [detDof_def, detDof_def, hM₂t, Matrix.mul_assoc]
    exact Matrix.rank_mul_le_right _ _
  have hq_le2 : detDof sys T M₁ ≤ detDof sys T M₂ := by
    rw [detDof_def, detDof_def, hM₁t, Matrix.mul_assoc]
    exact Matrix.rank_mul_le_right _ _
  have hq_eq : detDof sys T M₁ = detDof sys T M₂ := le_antisymm hq_le2 hq_le1
  obtain ⟨_, _, hLamLe⟩ := thm_limit_info_unconditional hCovV hM₁ hM₂.1 hPriv
  refine ⟨hq_eq, fun a pf _ _ ↦ ?_⟩
  rw [← hq_eq]
  exact detProb_mono_snr (Nat.cast_nonneg _) (hLamLe a) pf

/-- **Corollary 5.3 (noise-only privacy specialization,
`main.tex:1279-1306`)**: when mechanisms share the same selection matrices $S_j^{(2)} = S_j^{(1)}$
and satisfy $\Sigma_{\tilde{r}_j}^{(1)} \le \Sigma_{\tilde{r}_j}^{(2)}$ for all
$j \in \mathcal{S}_{-1}$, both $q^{(1)} = q^{(2)}$ and
$P_D(q^{(2)}, \lambda^{(2)}, P_F) \le P_D(q^{(1)}, \lambda^{(1)}, P_F)$ hold. -/
theorem cor_limit_meas_via_add_noise {k₁ k₂ : Type*}
    [Fintype k₁] [Fintype k₂] [DecidableEq k₁] [DecidableEq k₂]
    {sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁}
    {mech₂ mech₁ : ∀ j : I, PrivacyMechanism (p j) (m₁ j)}
    {C : ∀ j : I, Matrix (p j) (n j) ℝ}
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef) {T : ℕ}
    {M₁ : Matrix (Fin T × p₁) k₁ ℝ} {M₂ : Matrix (Fin T × p₁) k₂ ℝ}
    (hM₁ : IsFullEliminationMatrix sys mech₁ C covV T M₁)
    (hM₂ : IsFullEliminationMatrix sys mech₂ C covV T M₂)
    (hS_eq : ∀ j : I, (mech₂ j).S = (mech₁ j).S)
    (hNoise_le : ∀ j : I, (mech₁ j).covRTil ≤ (mech₂ j).covRTil) :
    detDof sys T M₁ = detDof sys T M₂ ∧
      ∀ (a : Fin T × n₁ → ℝ) {pf : ℝ}, 0 < pf → pf < 1 →
        detProb (detDof sys T M₂) (detSnr sys mech₂ C covV T M₂ a) pf ≤
          detProb (detDof sys T M₁) (detSnr sys mech₁ C covV T M₁ a) pf := by
  have hPriv : ∀ j : I, MorePrivate (mech₂ j) (mech₁ j) (C j) (covV j) T := fun j ↦ by
    refine morePrivate_of_factor_and_noise_le (hCovV j) T
      (P := (1 : Matrix (m₁ j) (m₁ j) ℝ))
      (fun _ _ h ↦ by simpa [one_vecMul] using h) ?_ ?_
    · rw [Matrix.one_mul, hS_eq j]
    · simpa [Matrix.one_mul, Matrix.mul_one] using hNoise_le j
  exact cor_limit_meas_same_subspace hCovV hM₁ hM₂ hPriv (fun j ↦ by rw [hS_eq j])

end TradeoffAndSameSubspace

end Papers.arxiv_2006_13416

end
