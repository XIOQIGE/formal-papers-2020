module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Immanuel Bomze, Markus Gabl, "Uncertainty Preferences in Robust Mixed-Integer Linear Optimization
with Endogenous Uncertainty", arXiv:2011.14875 (SIOPT 2022, DOI: 10.1137/20m1355422),
https://arxiv.org/abs/2011.14875. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.Conic.MixedSlaterDuality

import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Modeling Uncertainty Preferences: Regret and RLT Bounds

Formalization of Section 3.1 of Bomze and Gabl, *Uncertainty Preferences
in Robust Mixed-Integer Linear Optimization with Endogenous Uncertainty* (`arXiv:2011.14875`):

1. **Column-wise regret reformulation (Section 3.1.1)**:
   - Sufficient condition for interior column-wise feasibility (`lem_sufficientCondforAss1`) and its
     strictly positive strengthening (`lem_sufficientCondforAss1_strict`).
   - Unconditional homogenization equivalence between the optimistic counterpart and its conic LP
     (`optimisticVal_eq_conicPrimalOptVal`).
   - Exact repaired conic strong-duality reformulation under either strictly positive interior
     feasibility (`thm_wbdCwiseRef_primalSlater`, `thm_regUpp_eq_of_primalSlater`) or dual Slater
     feasibility (`thm_wbdCwiseRef_dualSlater`, `thm_regUpp_eq_of_dualSlater`).
   - Explicit counterexample (`counterexample_thm_wbdCwiseRef_boundary_x`) demonstrating that
     allowing boundary `x_i = 0` in Assumption 1(d1) leaves the conic dual infeasible even when the
     optimistic counterpart has finite optimal value `0` and `x = 0` is uniquely robustly optimal.
2. **RLT / McCormick LP relaxation for max-regret (Section 3.1.2)**:
   - Generic LP-dual upper bound (`regret_le_sInf_lpDual_of_le_sSup_lp`).
   - Box-splitting equivalence between `[-1, 1]^q` and `[0, 1]^{q ⊕ q}` (`box_splitting_image_eq`,
     `sSup_regret_box_eq_sSup_unitCube`).
   - Validity of the lifted RLT and McCormick envelope constraints for binary vectors
     (`isRltMcCormickFeasible_of_binary`, `binary_regret_le_rlt_lp_relaxation`).
3. **Intended-domain non-vacuity witness**: a concrete `Fin 2` second-order-cone instance
   simultaneously satisfying the hypotheses of Lemma 4 and repaired Theorem 5 under both primal
   and dual Slater (`exists_preferences_nonvacuity_witness`).

## Main declarations

- `Papers.«arxiv-2011.14875».lem_sufficientCondforAss1`,
  `Papers.«arxiv-2011.14875».lem_sufficientCondforAss1_strict`.
- `Papers.«arxiv-2011.14875».IsOptimisticFeasible`,
  `Papers.«arxiv-2011.14875».IsRegretDualFeasible`,
  `Papers.«arxiv-2011.14875».optimisticVal`,
  `Papers.«arxiv-2011.14875».regretDualVal`,
  `Papers.«arxiv-2011.14875».optimisticVal_eq_conicPrimalOptVal`,
  `Papers.«arxiv-2011.14875».thm_wbdCwiseRef_primalSlater`,
  `Papers.«arxiv-2011.14875».thm_wbdCwiseRef_dualSlater`,
  `Papers.«arxiv-2011.14875».thm_regUpp_eq_of_primalSlater`,
  `Papers.«arxiv-2011.14875».thm_regUpp_eq_of_dualSlater`,
  `Papers.«arxiv-2011.14875».counterexample_thm_wbdCwiseRef_boundary_x`.
- `Papers.«arxiv-2011.14875».regret_le_sInf_lpDual_of_le_sSup_lp`,
  `Papers.«arxiv-2011.14875».box_splitting_image_eq`,
  `Papers.«arxiv-2011.14875».sSup_regret_box_eq_sSup_unitCube`,
  `Papers.«arxiv-2011.14875».IsRltMcCormickFeasible`,
  `Papers.«arxiv-2011.14875».rltRegretObj`,
  `Papers.«arxiv-2011.14875».isRltMcCormickFeasible_of_binary`,
  `Papers.«arxiv-2011.14875».binary_regret_le_rlt_lp_relaxation`.
- `Papers.«arxiv-2011.14875».exists_preferences_nonvacuity_witness`.

## Source correspondence

Corresponds to Section 3.1 of `SIOPT-final-arXiv.tex`:
- Assumption 1, Lemma 4: `lem_sufficientCondforAss1`,
  `lem_sufficientCondforAss1_strict`.
- Theorem 5 / `(REG-UPP)`: `optimisticVal_eq_conicPrimalOptVal`,
  `thm_wbdCwiseRef_primalSlater`, `thm_wbdCwiseRef_dualSlater`, `thm_regUpp_eq_of_primalSlater`,
  `thm_regUpp_eq_of_dualSlater`, `counterexample_thm_wbdCwiseRef_boundary_x`.
- Section 3.1.2: `regret_le_sInf_lpDual_of_le_sSup_lp`, `box_splitting_image_eq`,
  `sSup_regret_box_eq_sSup_unitCube`, `isRltMcCormickFeasible_of_binary`,
  `binary_regret_le_rlt_lp_relaxation`.

## Formalization Notes

- **Dimension typo in Theorem 5**: the dual multiplier sign condition is printed
  as `-z ∈ ℝ^n_+` in the theorem display and proof summary instead of `-z ∈ ℝ^m_+` (matching the
  `m` constraints and the earlier column-wise dual display).
- **Cone typo in the proof of Theorem 5**: the intermediate homogenized primal
  problem displays `(w_i^0, w_i^⊤)^⊤ ∈ (K_i^s)^*` instead of `∈ K_i^s`.
- **Boundary condition in Assumption 1(d1) for Theorem 5**: allowing
  `x_i = 0` in Assumption 1(d1) yields `(x_i, x_i u_i) = (0, 0) ∉ int(K_i^s)` and does not imply
  strong conic duality; `counterexample_thm_wbdCwiseRef_boundary_x` exhibits a second-order-cone
  instance satisfying Assumption 1(a, b, c, d1) with finite optimistic value `0` and uniquely
  robustly optimal `x = 0` whose conic dual is infeasible. Requiring strictly positive `x > 0`
  (or the strict-inequality condition d' of Lemma 4, which implies strict positivity via
  `lem_sufficientCondforAss1_strict`) repairs strong duality and dual attainment.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2011_14875

private lemma prodLp_ext {α β : Type*} {x y : WithLp 2 (α × β)}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  (WithLp.equiv 2 (α × β)).injective (Prod.ext h₁ h₂)

private lemma inner_euclideanSpace_eq_dotProduct {ι : Type*} [Fintype ι]
    (x y : EuclideanSpace ℝ ι) : inner ℝ x y = x.ofLp ⬝ᵥ y.ofLp := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-! ### Section 3.1.1: Column-wise uncertainty, Lemma 4, and Theorem 5 -/

section Lemma4
variable {n m q q_b : Type*} [Fintype n] [Finite m] [Fintype q] [Fintype q_b]

private lemma exists_interior_strict_of_strict
    {U : n → Set (EuclideanSpace ℝ q)} {U_rhs : Set (EuclideanSpace ℝ q_b)}
    (hU_conv : ∀ i, Convex ℝ (U i)) (hUrhs_conv : Convex ℝ U_rhs)
    (hU_int : ∀ i, (interior (U i)).Nonempty) (hUrhs_int : (interior U_rhs).Nonempty)
    {a0 : n → m → ℝ} {A : n → Matrix m q ℝ} {b0 : m → ℝ} {B : Matrix m q_b ℝ}
    {x : n → ℝ} {u : n → EuclideanSpace ℝ q} (hu : ∀ i, u i ∈ U i)
    {u_rhs : EuclideanSpace ℝ q_b} (hu_rhs : u_rhs ∈ U_rhs)
    (hstrict : ∀ k : m, (∑ i, x i • (a0 i + A i *ᵥ (u i).ofLp)) k < (b0 + B *ᵥ u_rhs.ofLp) k) :
    ∃ (u' : n → EuclideanSpace ℝ q) (u'_rhs : EuclideanSpace ℝ q_b),
      (∀ i, u' i ∈ interior (U i)) ∧ u'_rhs ∈ interior U_rhs ∧
      ∀ k : m, (∑ i, x i • (a0 i + A i *ᵥ (u' i).ofLp)) k < (b0 + B *ᵥ u'_rhs.ofLp) k := by
  classical
  let _ := Fintype.ofFinite m
  choose u0 hu0 using hU_int
  obtain ⟨u0_rhs, hu0_rhs⟩ := hUrhs_int
  let d : m → ℝ := fun k ↦
    (∑ i, x i • (A i *ᵥ (u0 i - u i).ofLp)) k - (B *ᵥ (u0_rhs - u_rhs).ofLp) k
  let eps : m → ℝ := fun k ↦
    (b0 + B *ᵥ u_rhs.ofLp) k - (∑ i, x i • (a0 i + A i *ᵥ (u i).ofLp)) k
  have heps : ∀ k : m, 0 < eps k := fun k ↦ sub_pos.mpr (hstrict k)
  let M : ℝ := 2 * (1 + ∑ k : m, |d k| / eps k)
  have hsum_nn : 0 ≤ ∑ k : m, |d k| / eps k :=
    Finset.sum_nonneg fun k _ ↦ div_nonneg (abs_nonneg _) (heps k).le
  have hM_pos : 0 < M := by linarith
  let t : ℝ := M⁻¹
  have ht_pos : 0 < t := inv_pos.mpr hM_pos
  have ht_le1 : t ≤ 1 := by rw [inv_le_one₀ hM_pos]; linarith
  let u' : n → EuclideanSpace ℝ q := fun i ↦ (1 - t) • u i + t • u0 i
  let u'_rhs : EuclideanSpace ℝ q_b := (1 - t) • u_rhs + t • u0_rhs
  refine ⟨u', u'_rhs, fun i ↦ (hU_conv i).combo_self_interior_mem_interior (hu i) (hu0 i)
      (sub_nonneg.mpr ht_le1) ht_pos (by ring),
    hUrhs_conv.combo_self_interior_mem_interior hu_rhs hu0_rhs (sub_nonneg.mpr ht_le1)
      ht_pos (by ring), fun k ↦ ?_⟩
  have hu'_eq : ∀ i, (u' i).ofLp = (u i).ofLp + t • (u0 i - u i).ofLp := fun i ↦ by
    ext j; simp [u']; ring
  have hurhs_eq : u'_rhs.ofLp = u_rhs.ofLp + t • (u0_rhs - u_rhs).ofLp := by
    ext j; simp [u'_rhs]; ring
  have hdiff : (∑ i, x i • (a0 i + A i *ᵥ (u' i).ofLp)) k - (b0 + B *ᵥ u'_rhs.ofLp) k =
      t * d k - eps k := by
    simp only [hu'_eq, hurhs_eq, Matrix.mulVec_add, Matrix.mulVec_smul, d, eps,
      Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsplit :
        ∑ i : n, x i * (a0 i k + ((A i *ᵥ (u i).ofLp) k + t * (A i *ᵥ (u0 i - u i).ofLp) k)) =
          (∑ i : n, x i * (a0 i k + (A i *ᵥ (u i).ofLp) k)) +
            t * ∑ i : n, x i * (A i *ᵥ (u0 i - u i).ofLp) k := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit]; ring
  have hterm : |d k| / eps k < M := by
    have hle := Finset.single_le_sum (f := fun j : m ↦ |d j| / eps j)
      (fun j _ ↦ div_nonneg (abs_nonneg _) (heps j).le) (Finset.mem_univ k)
    linarith
  have h2 : d k < M * eps k := (le_abs_self (d k)).trans_lt ((div_lt_iff₀ (heps k)).mp hterm)
  have h3 := mul_lt_mul_of_pos_left h2 ht_pos
  have hcancel : t * (M * eps k) = eps k := by
    dsimp [t]; rw [← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul]
  linarith

/-- Sufficient condition for interior column-wise feasibility: if `x` and `(u, u_rhs)` satisfy
the column-wise linear system with strict inequality in every row over convex sets `U i` and
`U_rhs` with nonempty interiors, then there exist interior points `u' i ∈ int (U i)` and
`u'_rhs ∈ int U_rhs` satisfying the inequalities with the same `x`. -/
theorem lem_sufficientCondforAss1
    {U : n → Set (EuclideanSpace ℝ q)} {U_rhs : Set (EuclideanSpace ℝ q_b)}
    (hU_conv : ∀ i, Convex ℝ (U i)) (hUrhs_conv : Convex ℝ U_rhs)
    (hU_int : ∀ i, (interior (U i)).Nonempty) (hUrhs_int : (interior U_rhs).Nonempty)
    {a0 : n → m → ℝ} {A : n → Matrix m q ℝ} {b0 : m → ℝ} {B : Matrix m q_b ℝ}
    {x : n → ℝ}
    {u : n → EuclideanSpace ℝ q} (hu : ∀ i, u i ∈ U i)
    {u_rhs : EuclideanSpace ℝ q_b} (hu_rhs : u_rhs ∈ U_rhs)
    (hstrict : ∀ k : m, (∑ i, x i • (a0 i + A i *ᵥ (u i).ofLp)) k < (b0 + B *ᵥ u_rhs.ofLp) k) :
    ∃ (u' : n → EuclideanSpace ℝ q) (u'_rhs : EuclideanSpace ℝ q_b),
      (∀ i, u' i ∈ interior (U i)) ∧ u'_rhs ∈ interior U_rhs ∧
      ∀ k : m, (∑ i, x i • (a0 i + A i *ᵥ (u' i).ofLp)) k ≤ (b0 + B *ᵥ u'_rhs.ofLp) k := by
  obtain ⟨u', u'_rhs, hu', hurhs', hlt⟩ := exists_interior_strict_of_strict
    hU_conv hUrhs_conv hU_int hUrhs_int hu hu_rhs hstrict
  exact ⟨u', u'_rhs, hu', hurhs', fun k ↦ (hlt k).le⟩

/-- Strictly positive strengthening of `lem_sufficientCondforAss1`: for `x ≥ 0` under the same
strict-inequality hypotheses, there exist strictly positive `x' > 0` and interior points
`u' i ∈ int (U i)`, `u'_rhs ∈ int U_rhs` preserving strict inequality in every row. -/
theorem lem_sufficientCondforAss1_strict
    {U : n → Set (EuclideanSpace ℝ q)} {U_rhs : Set (EuclideanSpace ℝ q_b)}
    (hU_conv : ∀ i, Convex ℝ (U i)) (hUrhs_conv : Convex ℝ U_rhs)
    (hU_int : ∀ i, (interior (U i)).Nonempty) (hUrhs_int : (interior U_rhs).Nonempty)
    {a0 : n → m → ℝ} {A : n → Matrix m q ℝ} {b0 : m → ℝ} {B : Matrix m q_b ℝ}
    {x : n → ℝ} (hx : ∀ i, 0 ≤ x i)
    {u : n → EuclideanSpace ℝ q} (hu : ∀ i, u i ∈ U i)
    {u_rhs : EuclideanSpace ℝ q_b} (hu_rhs : u_rhs ∈ U_rhs)
    (hstrict : ∀ k : m, (∑ i, x i • (a0 i + A i *ᵥ (u i).ofLp)) k < (b0 + B *ᵥ u_rhs.ofLp) k) :
    ∃ (x' : n → ℝ) (u' : n → EuclideanSpace ℝ q) (u'_rhs : EuclideanSpace ℝ q_b),
      (∀ i, 0 < x' i) ∧ (∀ i, u' i ∈ interior (U i)) ∧ u'_rhs ∈ interior U_rhs ∧
      ∀ k : m, (∑ i, x' i • (a0 i + A i *ᵥ (u' i).ofLp)) k < (b0 + B *ᵥ u'_rhs.ofLp) k := by
  classical
  let _ := Fintype.ofFinite m
  obtain ⟨u', u'_rhs, hu'_int, hurhs_int, hstrict_u'⟩ := exists_interior_strict_of_strict
    hU_conv hUrhs_conv hU_int hUrhs_int hu hu_rhs hstrict
  let eps' : m → ℝ := fun k ↦
    (b0 + B *ᵥ u'_rhs.ofLp) k - (∑ i, x i • (a0 i + A i *ᵥ (u' i).ofLp)) k
  have heps' : ∀ k : m, 0 < eps' k := fun k ↦ sub_pos.mpr (hstrict_u' k)
  let s : m → ℝ := fun k ↦ (∑ i, (a0 i + A i *ᵥ (u' i).ofLp)) k
  let N : ℝ := 2 * (1 + ∑ k : m, |s k| / eps' k)
  have hsum_nn : 0 ≤ ∑ k : m, |s k| / eps' k :=
    Finset.sum_nonneg fun k _ ↦ div_nonneg (abs_nonneg _) (heps' k).le
  have hN_pos : 0 < N := by linarith
  let δ : ℝ := N⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr hN_pos
  refine ⟨fun i ↦ x i + δ, u', u'_rhs, fun i ↦ by linarith [hx i], hu'_int, hurhs_int, fun k ↦ ?_⟩
  have hsplit : (∑ i, (x i + δ) • (a0 i + A i *ᵥ (u' i).ofLp)) k =
      (∑ i, x i • (a0 i + A i *ᵥ (u' i).ofLp)) k + δ * s k := by
    simp only [s, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit]
  have hterm : |s k| / eps' k < N := by
    have hle := Finset.single_le_sum (f := fun j : m ↦ |s j| / eps' j)
      (fun j _ ↦ div_nonneg (abs_nonneg _) (heps' j).le) (Finset.mem_univ k)
    linarith
  have h2 : s k < N * eps' k := (le_abs_self (s k)).trans_lt ((div_lt_iff₀ (heps' k)).mp hterm)
  have h3 := mul_lt_mul_of_pos_left h2 hδ_pos
  have hcancel : δ * (N * eps' k) = eps' k := by
    dsimp [δ]; rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
  rw [hcancel] at h3
  simp only [eps', Pi.add_apply] at h3 ⊢
  linarith

end Lemma4

section ColumnWiseRegretDefs
variable {n m q q_b : Type*} [Fintype q] [Fintype q_b]

/-- Primal feasibility for the column-wise optimistic counterpart: `y ≥ 0`,
`u i ∈ (K i).unitSlice`, `u_rhs ∈ K_rhs.unitSlice`, and
`∑ i, y i • (a0 i + A i *ᵥ u i) ≤ b0 + B *ᵥ u_rhs`. -/
def IsOptimisticFeasible [Fintype n] (a0 : n → m → ℝ) (A : n → Matrix m q ℝ) (b0 : m → ℝ)
    (B : Matrix m q_b ℝ)
    (K : n → ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q)))
    (K_rhs : ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q_b)))
    (y : n → ℝ) (u : n → EuclideanSpace ℝ q) (u_rhs : EuclideanSpace ℝ q_b) : Prop :=
  (∀ i, 0 ≤ y i) ∧ (∀ i, u i ∈ (K i).unitSlice) ∧ u_rhs ∈ K_rhs.unitSlice ∧
    ∀ k : m, (∑ i, y i • (a0 i + A i *ᵥ (u i).ofLp)) k ≤ (b0 + B *ᵥ u_rhs.ofLp) k

/-- Definitional equality for `IsOptimisticFeasible`. -/
lemma isOptimisticFeasible_def [Fintype n] (a0 : n → m → ℝ) (A : n → Matrix m q ℝ) (b0 : m → ℝ)
    (B : Matrix m q_b ℝ)
    (K : n → ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q)))
    (K_rhs : ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q_b)))
    (y : n → ℝ) (u : n → EuclideanSpace ℝ q) (u_rhs : EuclideanSpace ℝ q_b) :
    IsOptimisticFeasible a0 A b0 B K K_rhs y u u_rhs =
      ((∀ i, 0 ≤ y i) ∧ (∀ i, u i ∈ (K i).unitSlice) ∧ u_rhs ∈ K_rhs.unitSlice ∧
        ∀ k : m, (∑ i, y i • (a0 i + A i *ᵥ (u i).ofLp)) k ≤ (b0 + B *ᵥ u_rhs.ofLp) k) := rfl

@[simp, grind =] lemma isOptimisticFeasible_iff [Fintype n] {a0 : n → m → ℝ}
    {A : n → Matrix m q ℝ} {b0 : m → ℝ} {B : Matrix m q_b ℝ}
    {K : n → ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q))}
    {K_rhs : ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q_b))}
    {y : n → ℝ} {u : n → EuclideanSpace ℝ q} {u_rhs : EuclideanSpace ℝ q_b} :
    IsOptimisticFeasible a0 A b0 B K K_rhs y u u_rhs ↔
      (∀ i, 0 ≤ y i) ∧ (∀ i, u i ∈ (K i).unitSlice) ∧ u_rhs ∈ K_rhs.unitSlice ∧
        ∀ k : m, (∑ i, y i • (a0 i + A i *ᵥ (u i).ofLp)) k ≤ (b0 + B *ᵥ u_rhs.ofLp) k := .rfl

/-- Extended-real optimal value of the column-wise optimistic counterpart. -/
noncomputable def optimisticVal [Fintype n] (c0 : n → ℝ) (a0 : n → m → ℝ)
    (A : n → Matrix m q ℝ) (b0 : m → ℝ) (B : Matrix m q_b ℝ)
    (K : n → ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q)))
    (K_rhs : ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q_b))) : EReal :=
  sInf ((fun p : (n → ℝ) × (n → EuclideanSpace ℝ q) × EuclideanSpace ℝ q_b ↦
      ((c0 ⬝ᵥ p.1 : ℝ) : EReal)) ''
    {p | IsOptimisticFeasible a0 A b0 B K K_rhs p.1 p.2.1 p.2.2})

/-- Definitional formula for `optimisticVal`. -/
lemma optimisticVal_def [Fintype n] (c0 : n → ℝ) (a0 : n → m → ℝ) (A : n → Matrix m q ℝ)
    (b0 : m → ℝ) (B : Matrix m q_b ℝ)
    (K : n → ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q)))
    (K_rhs : ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q_b))) :
    optimisticVal c0 a0 A b0 B K K_rhs =
      sInf ((fun p : (n → ℝ) × (n → EuclideanSpace ℝ q) × EuclideanSpace ℝ q_b ↦
          ((c0 ⬝ᵥ p.1 : ℝ) : EReal)) ''
        {p | IsOptimisticFeasible a0 A b0 B K K_rhs p.1 p.2.1 p.2.2}) := rfl

/-- Conic dual feasibility for the column-wise regret dual (with corrected multiplier dimension
`-z ∈ ℝ^m_+`). -/
def IsRegretDualFeasible [Fintype m] (c0 : n → ℝ) (a0 : n → m → ℝ) (A : n → Matrix m q ℝ)
    (B : Matrix m q_b ℝ)
    (K : n → ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q)))
    (K_rhs : ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q_b)))
    (z : EuclideanSpace ℝ m) (τ : ℝ) : Prop :=
  (∀ k : m, z.ofLp k ≤ 0) ∧
    WithLp.toLp 2 (τ, WithLp.toLp 2 (Bᵀ *ᵥ z.ofLp)) ∈
      ProperCone.innerDual (K_rhs : Set (WithLp 2 (ℝ × EuclideanSpace ℝ q_b))) ∧
    ∀ i : n, WithLp.toLp 2 (c0 i - a0 i ⬝ᵥ z.ofLp, WithLp.toLp 2 (-((A i)ᵀ *ᵥ z.ofLp))) ∈
      ProperCone.innerDual (K i : Set (WithLp 2 (ℝ × EuclideanSpace ℝ q)))

/-- Definitional equality for `IsRegretDualFeasible`. -/
lemma isRegretDualFeasible_def [Fintype m] (c0 : n → ℝ) (a0 : n → m → ℝ) (A : n → Matrix m q ℝ)
    (B : Matrix m q_b ℝ)
    (K : n → ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q)))
    (K_rhs : ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q_b)))
    (z : EuclideanSpace ℝ m) (τ : ℝ) :
    IsRegretDualFeasible c0 a0 A B K K_rhs z τ =
      ((∀ k : m, z.ofLp k ≤ 0) ∧
        WithLp.toLp 2 (τ, WithLp.toLp 2 (Bᵀ *ᵥ z.ofLp)) ∈
          ProperCone.innerDual (K_rhs : Set (WithLp 2 (ℝ × EuclideanSpace ℝ q_b))) ∧
        ∀ i : n, WithLp.toLp 2 (c0 i - a0 i ⬝ᵥ z.ofLp, WithLp.toLp 2 (-((A i)ᵀ *ᵥ z.ofLp))) ∈
          ProperCone.innerDual (K i : Set (WithLp 2 (ℝ × EuclideanSpace ℝ q)))) := rfl

@[simp, grind =] lemma isRegretDualFeasible_iff [Fintype m] {c0 : n → ℝ} {a0 : n → m → ℝ}
    {A : n → Matrix m q ℝ} {B : Matrix m q_b ℝ}
    {K : n → ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q))}
    {K_rhs : ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q_b))}
    {z : EuclideanSpace ℝ m} {τ : ℝ} :
    IsRegretDualFeasible c0 a0 A B K K_rhs z τ ↔
      (∀ k : m, z.ofLp k ≤ 0) ∧
        WithLp.toLp 2 (τ, WithLp.toLp 2 (Bᵀ *ᵥ z.ofLp)) ∈
          ProperCone.innerDual (K_rhs : Set (WithLp 2 (ℝ × EuclideanSpace ℝ q_b))) ∧
        ∀ i : n, WithLp.toLp 2 (c0 i - a0 i ⬝ᵥ z.ofLp, WithLp.toLp 2 (-((A i)ᵀ *ᵥ z.ofLp))) ∈
          ProperCone.innerDual (K i : Set (WithLp 2 (ℝ × EuclideanSpace ℝ q))) := .rfl

/-- Extended-real optimal value of the column-wise regret conic dual. -/
noncomputable def regretDualVal [Fintype m] (c0 : n → ℝ) (a0 : n → m → ℝ) (A : n → Matrix m q ℝ)
    (b0 : m → ℝ) (B : Matrix m q_b ℝ)
    (K : n → ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q)))
    (K_rhs : ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q_b))) : EReal :=
  sSup ((fun p : EuclideanSpace ℝ m × ℝ ↦ ((b0 ⬝ᵥ p.1.ofLp - p.2 : ℝ) : EReal)) ''
    {p | IsRegretDualFeasible c0 a0 A B K K_rhs p.1 p.2})

/-- Definitional formula for `regretDualVal`. -/
lemma regretDualVal_def [Fintype m] (c0 : n → ℝ) (a0 : n → m → ℝ) (A : n → Matrix m q ℝ)
    (b0 : m → ℝ) (B : Matrix m q_b ℝ)
    (K : n → ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q)))
    (K_rhs : ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q_b))) :
    regretDualVal c0 a0 A b0 B K K_rhs =
      sSup ((fun p : EuclideanSpace ℝ m × ℝ ↦ ((b0 ⬝ᵥ p.1.ofLp - p.2 : ℝ) : EReal)) ''
        {p | IsRegretDualFeasible c0 a0 A B K K_rhs p.1 p.2}) := rfl

end ColumnWiseRegretDefs

section ColumnWiseRegret
variable {n m q q_b : Type*} [Fintype n] [Fintype m] [Fintype q] [Fintype q_b]

/-- Primal variable space for the homogenized conic LP of the column-wise optimistic counterpart:
`((w_i)_{i : n}, (v_0, v), s)` in `((∏_i (ℝ × ℝ^q)) × (ℝ × ℝ^{q_b})) × ℝ^m`. -/
abbrev HomPrimalSpace (n m q q_b : Type*) :=
  WithLp 2 (WithLp 2 (PiLp 2 (fun _ : n ↦ WithLp 2 (ℝ × EuclideanSpace ℝ q)) ×
    WithLp 2 (ℝ × EuclideanSpace ℝ q_b)) × EuclideanSpace ℝ m)

/-- Constraint operator for the homogenized conic LP of the column-wise optimistic counterpart,
mapping `((w, v), s)` to `(v.fst, ∑_i (w_i^0 a0_i + A_i w_i) - B v_snd + s)`. -/
noncomputable def homConicMap (a0 : n → m → ℝ) (A : n → Matrix m q ℝ) (B : Matrix m q_b ℝ) :
    HomPrimalSpace n m q q_b →L[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ m) :=
  LinearMap.toContinuousLinearMap
    { toFun p := WithLp.toLp 2 (p.fst.snd.fst, WithLp.toLp 2 fun k : m ↦
        (∑ i : n, ((p.fst.fst.ofLp i).fst * a0 i k + (A i *ᵥ (p.fst.fst.ofLp i).snd.ofLp) k)) -
          (B *ᵥ p.fst.snd.snd.ofLp) k + p.snd.ofLp k)
      map_add' p₁ p₂ := by
        refine prodLp_ext rfl ?_; ext k
        simp only [WithLp.add_fst, WithLp.add_snd, WithLp.ofLp_add, Pi.add_apply,
          Matrix.mulVec_add, add_mul, Finset.sum_add_distrib, WithLp.toLp_snd, WithLp.ofLp_toLp]
        ring
      map_smul' r p := by
        refine prodLp_ext rfl ?_; ext k
        simp only [WithLp.smul_fst, WithLp.smul_snd, WithLp.ofLp_smul, Pi.smul_apply,
          Matrix.mulVec_smul, smul_eq_mul, RingHom.id_apply, WithLp.toLp_snd, WithLp.ofLp_toLp]
        have hsum : ∑ i : n, (r * (p.fst.fst.ofLp i).fst * a0 i k +
            r * (A i *ᵥ (p.fst.fst.ofLp i).snd.ofLp) k) =
            ∑ i : n, r * ((p.fst.fst.ofLp i).fst * a0 i k +
              (A i *ᵥ (p.fst.fst.ofLp i).snd.ofLp) k) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsum, ← Finset.mul_sum]; ring }

/-- Definitional formula for `homConicMap`. -/
lemma homConicMap_def (a0 : n → m → ℝ) (A : n → Matrix m q ℝ) (B : Matrix m q_b ℝ)
    (p : HomPrimalSpace n m q q_b) :
    homConicMap a0 A B p = WithLp.toLp 2 (p.fst.snd.fst, WithLp.toLp 2 fun k : m ↦
      (∑ i : n, ((p.fst.fst.ofLp i).fst * a0 i k + (A i *ᵥ (p.fst.fst.ofLp i).snd.ofLp) k)) -
        (B *ᵥ p.fst.snd.snd.ofLp) k + p.snd.ofLp k) := rfl

/-- Right-hand side `(1, b0)` for the homogenized conic LP. -/
noncomputable def homConicRhs (b0 : m → ℝ) : WithLp 2 (ℝ × EuclideanSpace ℝ m) :=
  WithLp.toLp 2 ((1 : ℝ), WithLp.toLp 2 b0)

/-- Cost vector `((c0_i, 0)_i, (0, 0), 0)` for the homogenized conic LP. -/
noncomputable def homConicCost (c0 : n → ℝ) (m q q_b : Type*) : HomPrimalSpace n m q q_b :=
  WithLp.toLp 2 (WithLp.toLp 2
    (WithLp.toLp 2 fun i : n ↦ WithLp.toLp 2 (c0 i, (0 : EuclideanSpace ℝ q)),
      (0 : WithLp 2 (ℝ × EuclideanSpace ℝ q_b))),
    (0 : EuclideanSpace ℝ m))

/-- Finite $L^2$ indexed product of proper cones on `PiLp 2 E`. -/
def piLpCone {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] (K : ∀ i, ProperCone ℝ (E i)) : ProperCone ℝ (PiLp 2 E) where
  carrier := {x | ∀ i, x.ofLp i ∈ K i}
  add_mem' ha hb i := (K i).add_mem (ha i) (hb i)
  zero_mem' i := (K i).zero_mem
  smul_mem' c _ ha i := (K i).smul_mem (ha i) c.2
  isClosed' := by
    rw [show {x : PiLp 2 E | ∀ i, x.ofLp i ∈ K i} =
      ⋂ i, {x : PiLp 2 E | x.ofLp i ∈ K i} by ext x; simp]
    exact isClosed_iInter fun i ↦ (K i).isClosed.preimage (PiLp.continuous_apply 2 _ i)

private lemma mem_piLpCone_iff {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] {K : ∀ i, ProperCone ℝ (E i)} {x : PiLp 2 E} :
    x ∈ piLpCone K ↔ ∀ i, x.ofLp i ∈ K i := .rfl

private theorem mem_interior_piLpCone_iff {ι : Type*} [Finite ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {K : ∀ i, ProperCone ℝ (E i)} {x : PiLp 2 E} :
    x ∈ interior (piLpCone K : Set (PiLp 2 E)) ↔ ∀ i, x.ofLp i ∈ interior (K i : Set (E i)) := by
  let _ := Fintype.ofFinite ι
  let e : PiLp 2 E ≃ₜ (∀ i, E i) := (PiLp.continuousLinearEquiv 2 ℝ E).toHomeomorph
  have hpre : (piLpCone K : Set (PiLp 2 E)) = e ⁻¹' Set.univ.pi (fun i ↦ (K i : Set (E i))) := by
    ext y; simp [e, mem_piLpCone_iff]
  rw [hpre, ← e.preimage_interior, Set.mem_preimage, interior_pi_set Set.finite_univ, Set.mem_pi]
  exact ⟨fun h i ↦ h i (Set.mem_univ i), fun h i _ ↦ h i⟩

private theorem innerDual_piLpCone {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    (K : ∀ i, ProperCone ℝ (E i)) :
    ProperCone.innerDual (piLpCone K : Set (PiLp 2 E)) =
      piLpCone fun i ↦ ProperCone.innerDual (K i : Set (E i)) := by
  classical
  ext y
  simp only [ProperCone.mem_innerDual, SetLike.mem_coe, mem_piLpCone_iff]
  refine ⟨fun h i x hx ↦ ?_, fun hy x hx ↦ ?_⟩
  · let z : PiLp 2 E := WithLp.toLp 2 (Pi.single i x)
    have hz : z ∈ piLpCone K := fun j ↦ by
      rcases eq_or_ne j i with rfl | hji
      · simpa [z] using hx
      · simp [z, Pi.single_eq_of_ne hji]
    have hpos : 0 ≤ inner ℝ z y := h hz
    rw [PiLp.inner_apply, Finset.sum_eq_single i] at hpos
    · simpa [z] using hpos
    · intro j _ hji; simp [z, Pi.single_eq_of_ne hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · change 0 ≤ inner ℝ x y
    rw [PiLp.inner_apply]
    exact Finset.sum_nonneg fun i _ ↦ hy i (hx i)

/-- Non-polyhedral cone block `(piLpCone K).prodLp K_rhs` of the homogenized conic LP. -/
noncomputable def homConicCone₁ (K : n → ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q)))
    (K_rhs : ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q_b))) :
    ProperCone ℝ (WithLp 2 (PiLp 2 (fun _ : n ↦ WithLp 2 (ℝ × EuclideanSpace ℝ q)) ×
      WithLp 2 (ℝ × EuclideanSpace ℝ q_b))) :=
  (piLpCone K).prodLp K_rhs

/-- Full proper cone `homConicCone₁ K K_rhs × nonnegOrthant m` of the homogenized conic LP. -/
noncomputable def homConicCone
    (K : n → ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q)))
    (K_rhs : ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q_b))) :
    ProperCone ℝ (HomPrimalSpace n m q q_b) :=
  (homConicCone₁ K K_rhs).prodLp (ProperCone.nonnegOrthant m)

private lemma inner_homConicCost (c0 : n → ℝ) (p : HomPrimalSpace n m q q_b) :
    inner ℝ (homConicCost c0 m q q_b) p = ∑ i : n, c0 i * (p.fst.fst.ofLp i).fst := by
  rw [homConicCost, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  simp only [inner_zero_left, add_zero, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [WithLp.prod_inner_apply]; simp [mul_comm]

private lemma homConicMap_adjoint_apply (a0 : n → m → ℝ) (A : n → Matrix m q ℝ)
    (B : Matrix m q_b ℝ) (y : WithLp 2 (ℝ × EuclideanSpace ℝ m)) :
    (homConicMap a0 A B).adjoint y = WithLp.toLp 2
      (WithLp.toLp 2
        (WithLp.toLp 2 fun i : n ↦ WithLp.toLp 2 (a0 i ⬝ᵥ y.snd.ofLp,
          WithLp.toLp 2 ((A i)ᵀ *ᵥ y.snd.ofLp)),
         WithLp.toLp 2 (y.fst, WithLp.toLp 2 (-(Bᵀ *ᵥ y.snd.ofLp)))),
       y.snd) := by
  apply ext_inner_left ℝ; intro p
  have hL : inner ℝ (WithLp.toLp 2 (p.fst.snd.fst, WithLp.toLp 2 fun k : m ↦
      (∑ i : n, ((p.fst.fst.ofLp i).fst * a0 i k + (A i *ᵥ (p.fst.fst.ofLp i).snd.ofLp) k)) -
        (B *ᵥ p.fst.snd.snd.ofLp) k + p.snd.ofLp k)) y =
      p.fst.snd.fst * y.fst +
        ∑ k : m, ((∑ i : n, ((p.fst.fst.ofLp i).fst * a0 i k +
          (A i *ᵥ (p.fst.fst.ofLp i).snd.ofLp) k)) -
            (B *ᵥ p.fst.snd.snd.ofLp) k + p.snd.ofLp k) * y.snd.ofLp k := by
    rw [WithLp.prod_inner_apply, inner_euclideanSpace_eq_dotProduct]
    simp [RCLike.inner_apply, dotProduct, mul_comm]
  have hR : inner ℝ p (WithLp.toLp 2 (WithLp.toLp 2
      (WithLp.toLp 2 fun i : n ↦ WithLp.toLp 2 (a0 i ⬝ᵥ y.snd.ofLp,
        WithLp.toLp 2 ((A i)ᵀ *ᵥ y.snd.ofLp)),
       WithLp.toLp 2 (y.fst, WithLp.toLp 2 (-(Bᵀ *ᵥ y.snd.ofLp)))), y.snd)) =
      (∑ i : n, ((p.fst.fst.ofLp i).fst * (a0 i ⬝ᵥ y.snd.ofLp) +
        (A i *ᵥ (p.fst.fst.ofLp i).snd.ofLp) ⬝ᵥ y.snd.ofLp)) +
      (p.fst.snd.fst * y.fst - (B *ᵥ p.fst.snd.snd.ofLp) ⬝ᵥ y.snd.ofLp) +
      p.snd.ofLp ⬝ᵥ y.snd.ofLp := by
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, PiLp.inner_apply,
      inner_euclideanSpace_eq_dotProduct]
    have hR1 : ∑ i : n, inner ℝ (p.fst.fst.ofLp i) (WithLp.toLp 2 (a0 i ⬝ᵥ y.snd.ofLp,
        WithLp.toLp 2 ((A i)ᵀ *ᵥ y.snd.ofLp))) =
        ∑ i : n, ((p.fst.fst.ofLp i).fst * (a0 i ⬝ᵥ y.snd.ofLp) +
          (A i *ᵥ (p.fst.fst.ofLp i).snd.ofLp) ⬝ᵥ y.snd.ofLp) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [WithLp.prod_inner_apply, inner_euclideanSpace_eq_dotProduct]
        simp [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, mul_comm]
    have hR2 : inner ℝ p.fst.snd (WithLp.toLp 2 (y.fst, WithLp.toLp 2 (-(Bᵀ *ᵥ y.snd.ofLp)))) =
        p.fst.snd.fst * y.fst - (B *ᵥ p.fst.snd.snd.ofLp) ⬝ᵥ y.snd.ofLp := by
      rw [WithLp.prod_inner_apply, inner_euclideanSpace_eq_dotProduct]
      simp [RCLike.inner_apply, dotProduct_neg, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        mul_comm, sub_eq_add_neg]
    congr 1; congr 1
  rw [ContinuousLinearMap.adjoint_inner_right, homConicMap_def, hL, hR]
  have hs1 : ∑ k : m, (∑ i : n, ((p.fst.fst.ofLp i).fst * a0 i k +
      (A i *ᵥ (p.fst.fst.ofLp i).snd.ofLp) k)) * y.snd.ofLp k =
      ∑ i : n, ((p.fst.fst.ofLp i).fst * (a0 i ⬝ᵥ y.snd.ofLp) +
        (A i *ᵥ (p.fst.fst.ofLp i).snd.ofLp) ⬝ᵥ y.snd.ofLp) := by
    simp only [Finset.sum_mul, add_mul, Finset.sum_add_distrib, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun k i ↦ (p.fst.fst.ofLp i).fst * a0 i k * y.snd.ofLp k),
      Finset.sum_comm (f := fun k i ↦ (A i *ᵥ (p.fst.fst.ofLp i).snd.ofLp) k * y.snd.ofLp k)]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hs2 : ∑ k : m, ((∑ i : n, ((p.fst.fst.ofLp i).fst * a0 i k +
      (A i *ᵥ (p.fst.fst.ofLp i).snd.ofLp) k)) -
        (B *ᵥ p.fst.snd.snd.ofLp) k + p.snd.ofLp k) * y.snd.ofLp k =
      (∑ i : n, ((p.fst.fst.ofLp i).fst * (a0 i ⬝ᵥ y.snd.ofLp) +
        (A i *ᵥ (p.fst.fst.ofLp i).snd.ofLp) ⬝ᵥ y.snd.ofLp)) -
      (B *ᵥ p.fst.snd.snd.ofLp) ⬝ᵥ y.snd.ofLp + p.snd.ofLp ⬝ᵥ y.snd.ofLp := by
    have hsplit : ∑ k : m, ((∑ i : n, ((p.fst.fst.ofLp i).fst * a0 i k +
        (A i *ᵥ (p.fst.fst.ofLp i).snd.ofLp) k)) -
          (B *ᵥ p.fst.snd.snd.ofLp) k + p.snd.ofLp k) * y.snd.ofLp k =
        (∑ k : m, (∑ i : n, ((p.fst.fst.ofLp i).fst * a0 i k +
          (A i *ᵥ (p.fst.fst.ofLp i).snd.ofLp) k)) * y.snd.ofLp k) -
        ∑ k : m, (B *ᵥ p.fst.snd.snd.ofLp) k * y.snd.ofLp k +
        ∑ k : m, p.snd.ofLp k * y.snd.ofLp k := by
      simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hsplit, hs1]; rfl
  rw [hs2]; ring

/-- Exact identification of dual feasibility for the homogenized conic LP with
`IsRegretDualFeasible`. -/
theorem mem_homConic_dualFeasible_iff {c0 : n → ℝ} {a0 : n → m → ℝ} {A : n → Matrix m q ℝ}
    {B : Matrix m q_b ℝ}
    {K : n → ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q))}
    {K_rhs : ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q_b))}
    {y : WithLp 2 (ℝ × EuclideanSpace ℝ m)} :
    y ∈ (homConicCone K K_rhs).dualFeasible (homConicMap a0 A B) (homConicCost c0 m q q_b) ↔
      IsRegretDualFeasible c0 a0 A B K K_rhs y.snd (-y.fst) := by
  rw [ProperCone.mem_dualFeasible_iff, homConicCone, homConicCone₁, ProperCone.innerDual_prodLp,
    ProperCone.innerDual_prodLp, innerDual_piLpCone,
    (ProperCone.isSelfDual_nonnegOrthant m).innerDual_eq, ProperCone.mem_prodLp_iff,
    ProperCone.mem_prodLp_iff, mem_piLpCone_iff, homConicMap_adjoint_apply,
    isRegretDualFeasible_iff]
  have h1 : ∀ i : n, ((homConicCost c0 m q q_b - WithLp.toLp 2 (WithLp.toLp 2
      (WithLp.toLp 2 fun j : n ↦ WithLp.toLp 2 (a0 j ⬝ᵥ y.snd.ofLp,
        WithLp.toLp 2 ((A j)ᵀ *ᵥ y.snd.ofLp)),
       WithLp.toLp 2 (y.fst, WithLp.toLp 2 (-(Bᵀ *ᵥ y.snd.ofLp)))), y.snd)).fst.fst.ofLp i) =
      WithLp.toLp 2 (c0 i - a0 i ⬝ᵥ y.snd.ofLp,
        WithLp.toLp 2 (-((A i)ᵀ *ᵥ y.snd.ofLp))) := fun i ↦ by
    refine prodLp_ext (by simp [homConicCost]) ?_; ext j; simp [homConicCost]
  have h2 : (homConicCost c0 m q q_b - WithLp.toLp 2 (WithLp.toLp 2
      (WithLp.toLp 2 fun i : n ↦ WithLp.toLp 2 (a0 i ⬝ᵥ y.snd.ofLp,
        WithLp.toLp 2 ((A i)ᵀ *ᵥ y.snd.ofLp)),
       WithLp.toLp 2 (y.fst, WithLp.toLp 2 (-(Bᵀ *ᵥ y.snd.ofLp)))), y.snd)).fst.snd =
      WithLp.toLp 2 (-y.fst, WithLp.toLp 2 (Bᵀ *ᵥ y.snd.ofLp)) := by
    refine prodLp_ext (by simp [homConicCost]) ?_; ext j; simp [homConicCost]
  have h3 : (homConicCost c0 m q q_b - WithLp.toLp 2 (WithLp.toLp 2
      (WithLp.toLp 2 fun i : n ↦ WithLp.toLp 2 (a0 i ⬝ᵥ y.snd.ofLp,
        WithLp.toLp 2 ((A i)ᵀ *ᵥ y.snd.ofLp)),
       WithLp.toLp 2 (y.fst, WithLp.toLp 2 (-(Bᵀ *ᵥ y.snd.ofLp)))), y.snd)).snd = -y.snd := by
    ext k; simp [homConicCost]
  simp only [h1, h2, h3, ProperCone.mem_nonnegOrthant_iff, WithLp.ofLp_neg, Pi.neg_apply,
    Left.nonneg_neg_iff]
  tauto

/-- Exact equality between `regretDualVal` and the conic dual optimal value of the homogenized
conic LP. -/
theorem regretDualVal_eq_conicDualOptVal (c0 : n → ℝ) (a0 : n → m → ℝ) (A : n → Matrix m q ℝ)
    (b0 : m → ℝ) (B : Matrix m q_b ℝ)
    (K : n → ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q)))
    (K_rhs : ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q_b))) :
    regretDualVal c0 a0 A b0 B K K_rhs =
      (homConicCone K K_rhs).dualOptVal (homConicMap a0 A B) (homConicRhs b0)
        (homConicCost c0 m q q_b) := by
  rw [regretDualVal_def, ProperCone.dualOptVal_def]
  congr 1; ext v; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨z, τ⟩, hfeas, rfl⟩
    refine ⟨WithLp.toLp 2 (-τ, z), mem_homConic_dualFeasible_iff.mpr (by simpa using hfeas), ?_⟩
    congr 1
    rw [homConicRhs, WithLp.prod_inner_apply, inner_euclideanSpace_eq_dotProduct]
    simp [sub_eq_add_neg, add_comm]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨⟨y.snd, -y.fst⟩, mem_homConic_dualFeasible_iff.mp hy, ?_⟩
    congr 1
    rw [homConicRhs, WithLp.prod_inner_apply, inner_euclideanSpace_eq_dotProduct]
    simp [sub_eq_add_neg, add_comm]

private lemma homConicMap_homPoint_eq (a0 : n → m → ℝ) (A : n → Matrix m q ℝ)
    (b0 : m → ℝ) (B : Matrix m q_b ℝ)
    (y : n → ℝ) (u : n → EuclideanSpace ℝ q) (u_rhs : EuclideanSpace ℝ q_b) :
    homConicMap a0 A B (WithLp.toLp 2 (WithLp.toLp 2
      (WithLp.toLp 2 fun i ↦ WithLp.toLp 2 (y i, y i • u i),
        WithLp.toLp 2 ((1 : ℝ), u_rhs)),
      WithLp.toLp 2 fun k : m ↦
        (b0 + B *ᵥ u_rhs.ofLp) k - (∑ i, y i • (a0 i + A i *ᵥ (u i).ofLp)) k)) =
      homConicRhs b0 := by
  rw [homConicMap_def, homConicRhs]
  refine prodLp_ext rfl ?_; ext k
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_toLp, WithLp.ofLp_smul,
    Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hsum : ∑ i : n, (y i * a0 i k + y i * (A i *ᵥ (u i).ofLp) k) =
      ∑ i : n, y i * (a0 i k + (A i *ᵥ (u i).ofLp) k) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]; ring

/-- **Unconditional homogenization equivalence**: when every column cone
`K i` is salient with trivial zero slice and nonempty unit slice, the column-wise optimistic
counterpart optimal value equals the primal optimal value of the homogenized conic LP. -/
theorem optimisticVal_eq_conicPrimalOptVal (c0 : n → ℝ) (a0 : n → m → ℝ) (A : n → Matrix m q ℝ)
    (b0 : m → ℝ) (B : Matrix m q_b ℝ)
    {K : n → ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q))}
    (hsal : ∀ i, (K i).IsSalient) (hzero : ∀ i, (K i).HasTrivialZeroSlice)
    (hne : ∀ i, (K i).unitSlice.Nonempty)
    (K_rhs : ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q_b))) :
    optimisticVal c0 a0 A b0 B K K_rhs =
      (homConicCone K K_rhs).primalOptVal (homConicMap a0 A B) (homConicRhs b0)
        (homConicCost c0 m q q_b) := by
  rw [optimisticVal_def, ProperCone.primalOptVal_def]
  congr 1; ext val; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨y, u, u_rhs⟩, ⟨hy, hu, hurhs, hineq⟩, rfl⟩
    refine ⟨WithLp.toLp 2 (WithLp.toLp 2
        (WithLp.toLp 2 fun i ↦ WithLp.toLp 2 (y i, y i • u i),
          WithLp.toLp 2 ((1 : ℝ), u_rhs)),
        WithLp.toLp 2 fun k : m ↦
          (b0 + B *ᵥ u_rhs.ofLp) k - (∑ i, y i • (a0 i + A i *ᵥ (u i).ofLp)) k),
      ⟨⟨⟨fun i ↦ (ProperCone.mem_iff_exists_unitSlice_of_isSalient_of_hasTrivialZeroSlice
            (hsal i) (hzero i) (hne i)).mpr ⟨y i, u i, hy i, hu i, rfl⟩,
          ProperCone.mem_unitSlice_iff.mp hurhs⟩,
        fun k ↦ sub_nonneg.mpr (hineq k)⟩,
        homConicMap_homPoint_eq a0 A b0 B y u u_rhs⟩, ?_⟩
    congr 1; rw [inner_homConicCost, dotProduct]; rfl
  · rintro ⟨p, ⟨⟨⟨hw, hv⟩, hs⟩, hAp⟩, rfl⟩
    have hpersp : ∀ i : n, ∃ (yi : ℝ) (ui : EuclideanSpace ℝ q),
        0 ≤ yi ∧ ui ∈ (K i).unitSlice ∧ p.fst.fst.ofLp i = WithLp.toLp 2 (yi, yi • ui) :=
      fun i ↦ (ProperCone.mem_iff_exists_unitSlice_of_isSalient_of_hasTrivialZeroSlice
        (hsal i) (hzero i) (hne i)).mp (hw i)
    choose y u hy hu hpeq using hpersp
    have hvfst : p.fst.snd.fst = 1 :=
      congrArg (fun z : WithLp 2 (ℝ × EuclideanSpace ℝ m) ↦ z.fst) hAp
    have hurhs : p.fst.snd.snd ∈ K_rhs.unitSlice := by
      rw [ProperCone.mem_unitSlice_iff]
      rwa [show WithLp.toLp 2 ((1 : ℝ), p.fst.snd.snd) = p.fst.snd from prodLp_ext hvfst.symm rfl]
    have hrow : ∀ k : m,
        (∑ i, y i • (a0 i + A i *ᵥ (u i).ofLp)) k ≤ (b0 + B *ᵥ p.fst.snd.snd.ofLp) k := fun k ↦ by
      have hk := congrArg (fun z : WithLp 2 (ℝ × EuclideanSpace ℝ m) ↦ z.snd.ofLp k) hAp
      rw [homConicMap_def, homConicRhs] at hk
      simp only [WithLp.toLp_snd, WithLp.ofLp_toLp] at hk
      have hsum : (∑ i : n, ((p.fst.fst.ofLp i).fst * a0 i k +
          (A i *ᵥ (p.fst.fst.ofLp i).snd.ofLp) k)) =
          (∑ i : n, y i • (a0 i + A i *ᵥ (u i).ofLp)) k := by
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hpeq i]
        simp only [WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_smul, Matrix.mulVec_smul,
          Pi.smul_apply, smul_eq_mul]
        ring
      rw [hsum] at hk
      have hsk : 0 ≤ p.snd.ofLp k := hs k
      simp only [Pi.add_apply]; linarith
    refine ⟨⟨y, u, p.fst.snd.snd⟩, ⟨hy, hu, hurhs, hrow⟩, ?_⟩
    congr 1; rw [inner_homConicCost, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hpeq i]; rfl

/-- **Column-wise regret conic strong duality (primal Slater)**: if every column cone `K i`
is salient with trivial zero slice, and there exists a *strictly positive* `x > 0` with interior
`u i ∈ int (K i).unitSlice`, `u_rhs ∈ int K_rhs.unitSlice` satisfying the column-wise inequalities,
then strong duality holds between the optimistic counterpart and the regret conic dual, and
whenever the optimistic value is `> ⊥`, a dual optimal pair `(z*, τ*)` exists. -/
theorem thm_wbdCwiseRef_primalSlater (c0 : n → ℝ) (a0 : n → m → ℝ) (A : n → Matrix m q ℝ)
    (b0 : m → ℝ) (B : Matrix m q_b ℝ)
    {K : n → ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q))}
    (hsal : ∀ i, (K i).IsSalient) (hzero : ∀ i, (K i).HasTrivialZeroSlice)
    {K_rhs : ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q_b))}
    {x : n → ℝ} (hx : ∀ i, 0 < x i)
    {u : n → EuclideanSpace ℝ q} (hu : ∀ i, u i ∈ interior (K i).unitSlice)
    {u_rhs : EuclideanSpace ℝ q_b} (hu_rhs : u_rhs ∈ interior K_rhs.unitSlice)
    (hineq : ∀ k : m, (∑ i, x i • (a0 i + A i *ᵥ (u i).ofLp)) k ≤ (b0 + B *ᵥ u_rhs.ofLp) k) :
    regretDualVal c0 a0 A b0 B K K_rhs = optimisticVal c0 a0 A b0 B K K_rhs ∧
      (⊥ < optimisticVal c0 a0 A b0 B K K_rhs →
        ∃ z τ, IsRegretDualFeasible c0 a0 A B K K_rhs z τ ∧
          ((b0 ⬝ᵥ z.ofLp - τ : ℝ) : EReal) = optimisticVal c0 a0 A b0 B K K_rhs) := by
  have hne : ∀ i, (K i).unitSlice.Nonempty := fun i ↦ ⟨u i, interior_subset (hu i)⟩
  have hM : (homConicCone₁ K K_rhs).HasMixedPrimalSlater m (homConicMap a0 A B)
      (homConicRhs b0) := by
    refine ⟨WithLp.toLp 2 (WithLp.toLp 2 fun i ↦ WithLp.toLp 2 (x i, x i • u i),
        WithLp.toLp 2 ((1 : ℝ), u_rhs)), ?_,
      WithLp.toLp 2 fun k : m ↦
        (b0 + B *ᵥ u_rhs.ofLp) k - (∑ i, x i • (a0 i + A i *ᵥ (u i).ofLp)) k,
      fun k ↦ sub_nonneg.mpr (hineq k), homConicMap_homPoint_eq a0 A b0 B x u u_rhs⟩
    rw [homConicCone₁, ProperCone.mem_interior_prodLp_iff, mem_interior_piLpCone_iff]
    exact ⟨fun i ↦ ProperCone.mem_interior_of_pos_of_mem_interior_unitSlice (hx i) (hu i),
      ProperCone.mem_interior_one_of_mem_interior_unitSlice hu_rhs⟩
  have hP := optimisticVal_eq_conicPrimalOptVal c0 a0 A b0 B hsal hzero hne K_rhs
  have hD := regretDualVal_eq_conicDualOptVal c0 a0 A b0 B K K_rhs
  refine ⟨by rw [hD, hP]; exact hM.dualOptVal_eq_primalOptVal, fun hbot ↦ ?_⟩
  rw [hP] at hbot ⊢
  obtain ⟨y, hyOpt, hyEq⟩ := hM.exists_isDualOptimal_of_bot_lt_primalOptVal hbot
  refine ⟨y.snd, -y.fst, mem_homConic_dualFeasible_iff.mp hyOpt.1, ?_⟩
  have hinner : inner ℝ (homConicRhs b0) y = b0 ⬝ᵥ y.snd.ofLp - (-y.fst) := by
    rw [homConicRhs, WithLp.prod_inner_apply, inner_euclideanSpace_eq_dotProduct]; simp [add_comm]
  rwa [← hinner]

/-- **Column-wise regret conic strong duality (dual Slater)**: if every column cone `K i` is salient
with trivial zero slice and nonempty unit slice, and the regret conic dual admits a Slater point
`(z, τ)` (strictly negative `z < 0` and strictly interior dual slacks), then strong duality holds:
`regretDualVal = optimisticVal`. -/
theorem thm_wbdCwiseRef_dualSlater (c0 : n → ℝ) (a0 : n → m → ℝ) (A : n → Matrix m q ℝ)
    (b0 : m → ℝ) (B : Matrix m q_b ℝ)
    {K : n → ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q))}
    (hsal : ∀ i, (K i).IsSalient) (hzero : ∀ i, (K i).HasTrivialZeroSlice)
    (hne : ∀ i, (K i).unitSlice.Nonempty)
    {K_rhs : ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q_b))}
    {z : EuclideanSpace ℝ m} {τ : ℝ}
    (hz : ∀ k : m, z.ofLp k < 0)
    (hKrhs : WithLp.toLp 2 (τ, WithLp.toLp 2 (Bᵀ *ᵥ z.ofLp)) ∈
      interior (ProperCone.innerDual (K_rhs : Set (WithLp 2 (ℝ × EuclideanSpace ℝ q_b))) :
        Set (WithLp 2 (ℝ × EuclideanSpace ℝ q_b))))
    (hK : ∀ i : n, WithLp.toLp 2 (c0 i - a0 i ⬝ᵥ z.ofLp, WithLp.toLp 2 (-((A i)ᵀ *ᵥ z.ofLp))) ∈
      interior (ProperCone.innerDual (K i : Set (WithLp 2 (ℝ × EuclideanSpace ℝ q))) :
        Set (WithLp 2 (ℝ × EuclideanSpace ℝ q)))) :
    regretDualVal c0 a0 A b0 B K K_rhs = optimisticVal c0 a0 A b0 B K K_rhs := by
  have hDS : (homConicCone K K_rhs).HasDualSlater (homConicMap a0 A B)
      (homConicCost c0 m q q_b) := by
    refine ⟨WithLp.toLp 2 (-τ, z), ?_⟩
    rw [homConicCone, homConicCone₁, ProperCone.innerDual_prodLp, ProperCone.innerDual_prodLp,
      innerDual_piLpCone, (ProperCone.isSelfDual_nonnegOrthant m).innerDual_eq,
      ProperCone.mem_interior_prodLp_iff, ProperCone.mem_interior_prodLp_iff,
      mem_interior_piLpCone_iff, ProperCone.mem_interior_nonnegOrthant_iff,
      homConicMap_adjoint_apply]
    refine ⟨⟨fun i ↦ ?_, ?_⟩, fun k ↦ ?_⟩
    · convert hK i using 1
      refine prodLp_ext (by simp [homConicCost]) ?_; ext j; simp [homConicCost]
    · convert hKrhs using 1
      refine prodLp_ext (by simp [homConicCost]) ?_; ext j; simp [homConicCost]
    · simpa [homConicCost] using hz k
  rw [regretDualVal_eq_conicDualOptVal,
    optimisticVal_eq_conicPrimalOptVal c0 a0 A b0 B hsal hzero hne]
  exact hDS.dualOptVal_eq_primalOptVal

/-- Full `(REG-UPP)` optimal-value equivalence under strictly positive interior feasibility per
regime: when every regime has finite optimistic value `v s` attained by the conic dual, the
`(REG-UPP)` infimum equals its column-wise conic reformulation infimum in `EReal`. -/
theorem thm_regUpp_eq_of_primalSlater {σ : Type*}
    (c0 : n → ℝ) (a0 : n → m → ℝ) (A : n → Matrix m q ℝ) (b0 : m → ℝ) (B : Matrix m q_b ℝ)
    (K : σ → n → ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q)))
    (K_rhs : σ → ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q_b)))
    (Ropt : σ → Set (n → ℝ)) (γ : σ → ℝ) (α : ℝ) (β : ℝ → ℝ)
    (v : σ → ℝ)
    (hsal : ∀ s i, (K s i).IsSalient) (hzero : ∀ s i, (K s i).HasTrivialZeroSlice)
    (hval : ∀ s, optimisticVal c0 a0 A b0 B (K s) (K_rhs s) = (v s : EReal))
    (hSlater : ∀ s, ∃ (x : n → ℝ) (u : n → EuclideanSpace ℝ q) (u_rhs : EuclideanSpace ℝ q_b),
      (∀ i, 0 < x i) ∧ (∀ i, u i ∈ interior (K s i).unitSlice) ∧
      u_rhs ∈ interior (K_rhs s).unitSlice ∧
      ∀ k : m, (∑ i, x i • (a0 i + A i *ᵥ (u i).ofLp)) k ≤ (b0 + B *ᵥ u_rhs.ofLp) k) :
    sInf ((fun p : σ × (n → ℝ) × ℝ ↦ ((γ p.1 + α * (c0 ⬝ᵥ p.2.1) + β p.2.2 : ℝ) : EReal)) ''
        {p | p.2.1 ∈ Ropt p.1 ∧ c0 ⬝ᵥ p.2.1 - v p.1 ≤ p.2.2}) =
      sInf ((fun p : σ × (n → ℝ) × EuclideanSpace ℝ m × ℝ × ℝ ↦
          ((γ p.1 + α * (c0 ⬝ᵥ p.2.1) + β p.2.2.2.2 : ℝ) : EReal)) ''
        {p | p.2.1 ∈ Ropt p.1 ∧
          IsRegretDualFeasible c0 a0 A B (K p.1) (K_rhs p.1) p.2.2.1 p.2.2.2.1 ∧
          c0 ⬝ᵥ p.2.1 - b0 ⬝ᵥ p.2.2.1.ofLp + p.2.2.2.1 ≤ p.2.2.2.2}) := by
  congr 1; ext val; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨s, x, ρ⟩, ⟨hx, hρ⟩, rfl⟩
    obtain ⟨xs, us, urhs, hxs, hus, hurhs, hineq⟩ := hSlater s
    have hbot : ⊥ < optimisticVal c0 a0 A b0 B (K s) (K_rhs s) := by
      rw [hval s]; exact EReal.bot_lt_coe (v s)
    obtain ⟨z, τ, hfeas, heq⟩ :=
      (thm_wbdCwiseRef_primalSlater c0 a0 A b0 B (hsal s) (hzero s) hxs hus hurhs hineq).2 hbot
    rw [hval s, EReal.coe_eq_coe_iff] at heq
    exact ⟨⟨s, x, z, τ, ρ⟩, ⟨hx, hfeas, by linarith⟩, rfl⟩
  · rintro ⟨⟨s, x, z, τ, ρ⟩, ⟨hx, hfeas, hρ⟩, rfl⟩
    obtain ⟨xs, us, urhs, hxs, hus, hurhs, hineq⟩ := hSlater s
    have hgap :=
      (thm_wbdCwiseRef_primalSlater c0 a0 A b0 B (hsal s) (hzero s) hxs hus hurhs hineq).1
    have hle : ((b0 ⬝ᵥ z.ofLp - τ : ℝ) : EReal) ≤ (v s : EReal) := by
      rw [← hval s, ← hgap, regretDualVal_def]; exact le_sSup ⟨⟨z, τ⟩, hfeas, rfl⟩
    have hle' : b0 ⬝ᵥ z.ofLp - τ ≤ v s := EReal.coe_le_coe_iff.mp hle
    exact ⟨⟨s, x, ρ⟩, ⟨hx, by linarith⟩, rfl⟩

/-- Full `(REG-UPP)` optimal-value equivalence under dual Slater feasibility per regime for
continuous `β`: the `(REG-UPP)` infimum equals its column-wise conic reformulation infimum in
`EReal`. -/
theorem thm_regUpp_eq_of_dualSlater {σ : Type*}
    (c0 : n → ℝ) (a0 : n → m → ℝ) (A : n → Matrix m q ℝ) (b0 : m → ℝ) (B : Matrix m q_b ℝ)
    (K : σ → n → ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q)))
    (K_rhs : σ → ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q_b)))
    (Ropt : σ → Set (n → ℝ)) (γ : σ → ℝ) (α : ℝ) (β : ℝ → ℝ)
    (hβ_cont : Continuous β) (v : σ → ℝ)
    (hsal : ∀ s i, (K s i).IsSalient) (hzero : ∀ s i, (K s i).HasTrivialZeroSlice)
    (hne : ∀ s i, (K s i).unitSlice.Nonempty)
    (hval : ∀ s, optimisticVal c0 a0 A b0 B (K s) (K_rhs s) = (v s : EReal))
    (hDualSlater : ∀ s, ∃ (z : EuclideanSpace ℝ m) (τ : ℝ),
      (∀ k : m, z.ofLp k < 0) ∧
      WithLp.toLp 2 (τ, WithLp.toLp 2 (Bᵀ *ᵥ z.ofLp)) ∈
        interior (ProperCone.innerDual (K_rhs s : Set (WithLp 2 (ℝ × EuclideanSpace ℝ q_b))) :
          Set (WithLp 2 (ℝ × EuclideanSpace ℝ q_b))) ∧
      ∀ i : n, WithLp.toLp 2 (c0 i - a0 i ⬝ᵥ z.ofLp, WithLp.toLp 2 (-((A i)ᵀ *ᵥ z.ofLp))) ∈
        interior (ProperCone.innerDual (K s i : Set (WithLp 2 (ℝ × EuclideanSpace ℝ q))) :
          Set (WithLp 2 (ℝ × EuclideanSpace ℝ q)))) :
    sInf ((fun p : σ × (n → ℝ) × ℝ ↦ ((γ p.1 + α * (c0 ⬝ᵥ p.2.1) + β p.2.2 : ℝ) : EReal)) ''
        {p | p.2.1 ∈ Ropt p.1 ∧ c0 ⬝ᵥ p.2.1 - v p.1 ≤ p.2.2}) =
      sInf ((fun p : σ × (n → ℝ) × EuclideanSpace ℝ m × ℝ × ℝ ↦
          ((γ p.1 + α * (c0 ⬝ᵥ p.2.1) + β p.2.2.2.2 : ℝ) : EReal)) ''
        {p | p.2.1 ∈ Ropt p.1 ∧
          IsRegretDualFeasible c0 a0 A B (K p.1) (K_rhs p.1) p.2.2.1 p.2.2.2.1 ∧
          c0 ⬝ᵥ p.2.1 - b0 ⬝ᵥ p.2.2.1.ofLp + p.2.2.2.1 ≤ p.2.2.2.2}) := by
  have hgap : ∀ s, regretDualVal c0 a0 A b0 B (K s) (K_rhs s) = (v s : EReal) := fun s ↦ by
    obtain ⟨z, τ, hz, hKrhs, hK⟩ := hDualSlater s
    exact (thm_wbdCwiseRef_dualSlater c0 a0 A b0 B (hsal s) (hzero s) (hne s) hz hKrhs hK).trans
      (hval s)
  refine le_antisymm ?_ ?_
  · rw [le_sInf_iff]
    rintro _ ⟨⟨s, x, z, τ, ρ⟩, ⟨hx, hfeas, hρ⟩, rfl⟩
    have hle : ((b0 ⬝ᵥ z.ofLp - τ : ℝ) : EReal) ≤ (v s : EReal) := by
      rw [← hgap s, regretDualVal_def]; exact le_sSup ⟨⟨z, τ⟩, hfeas, rfl⟩
    have hle' : b0 ⬝ᵥ z.ofLp - τ ≤ v s := EReal.coe_le_coe_iff.mp hle
    exact sInf_le ⟨⟨s, x, ρ⟩, ⟨hx, by linarith⟩, rfl⟩
  · rw [le_sInf_iff]
    rintro _ ⟨⟨s, x, ρ⟩, ⟨hx, hρ⟩, rfl⟩
    set L : EReal := sInf ((fun p : σ × (n → ℝ) × EuclideanSpace ℝ m × ℝ × ℝ ↦
        ((γ p.1 + α * (c0 ⬝ᵥ p.2.1) + β p.2.2.2.2 : ℝ) : EReal)) ''
      {p | p.2.1 ∈ Ropt p.1 ∧
        IsRegretDualFeasible c0 a0 A B (K p.1) (K_rhs p.1) p.2.2.1 p.2.2.2.1 ∧
        c0 ⬝ᵥ p.2.1 - b0 ⬝ᵥ p.2.2.1.ofLp + p.2.2.2.1 ≤ p.2.2.2.2})
    have happrox : ∀ ε : ℝ, 0 < ε →
        L ≤ ((γ s + α * (c0 ⬝ᵥ x) + β (ρ + ε) : ℝ) : EReal) := fun ε hε ↦ by
      have hlt : ((v s - ε : ℝ) : EReal) < regretDualVal c0 a0 A b0 B (K s) (K_rhs s) := by
        rw [hgap s, EReal.coe_lt_coe_iff]; linarith
      rw [regretDualVal_def, lt_sSup_iff] at hlt
      obtain ⟨_, ⟨⟨z, τ⟩, hfeas, rfl⟩, hlt_val⟩ := hlt
      have hlt' : v s - ε < b0 ⬝ᵥ z.ofLp - τ := EReal.coe_lt_coe_iff.mp hlt_val
      exact sInf_le ⟨⟨s, x, z, τ, ρ + ε⟩, ⟨hx, hfeas, by linarith⟩, rfl⟩
    have h_le_all : ∀ δ : ℝ, 0 < δ →
        L ≤ ((γ s + α * (c0 ⬝ᵥ x) + β ρ + δ : ℝ) : EReal) := fun δ hδ ↦ by
      have hnhds : Metric.ball (β ρ) δ ∈ nhds (β ρ) := Metric.ball_mem_nhds (β ρ) hδ
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hβ_cont.continuousAt.preimage_mem_nhds hnhds)
      have hε : 0 < r / 2 := half_pos hr
      have hmem : ρ + r / 2 ∈ Metric.ball ρ r := by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hε]; linarith
      have hβ_dist : |β (ρ + r / 2) - β ρ| < δ := by
        simpa [Metric.mem_ball, Real.dist_eq] using hball hmem
      have hβ_le : β (ρ + r / 2) ≤ β ρ + δ := by linarith [(le_abs_self _).trans hβ_dist.le]
      exact (happrox (r / 2) hε).trans (EReal.coe_le_coe_iff.mpr (by linarith))
    rcases eq_bot_or_bot_lt L with hbot | hbot
    · rw [hbot]; exact bot_le
    · have htop : L < ⊤ := (h_le_all 1 zero_lt_one).trans_lt (EReal.coe_lt_top _)
      have hL_eq : L = (L.toReal : EReal) := (EReal.coe_toReal htop.ne hbot.ne').symm
      rw [hL_eq, EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have h := h_le_all δ hδ
      rwa [hL_eq, EReal.coe_le_coe_iff] at h

/-- **Boundary `x_i = 0` counterexample to column-wise regret conic duality**: on `n = Fin 2`,
`m = Fin 3`, `q = Fin 2`, `q_b = Fin 1` with Lorentz second-order cones
`K_i = secondOrderCone (EuclideanSpace ℝ (Fin 2))` and
`K_rhs = secondOrderCone (EuclideanSpace ℝ (Fin 1))`, interior column-wise feasibility holds at
`x = 0` with `0 ∈ int (K_i).unitSlice`, `x = 0` is the unique robustly optimal solution, and the
optimistic counterpart has finite optimal value `0`, yet the regret conic dual problem is
infeasible (`regretDualVal = ⊥ ≠ 0`). -/
theorem counterexample_thm_wbdCwiseRef_boundary_x :
    let K : Fin 2 → ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :=
      fun _ ↦ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))
    let K_rhs : ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))) :=
      ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 1))
    let c0 : Fin 2 → ℝ := ![0, -1]
    let a0 : Fin 2 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 1]]
    let A : Fin 2 → Matrix (Fin 3) (Fin 2) ℝ :=
      ![Matrix.of fun r c ↦ match r, c with
          | 0, 0 => -1 | 1, 1 => -1 | _, _ => 0,
        Matrix.of fun r c ↦ match r, c with
          | 1, 0 => 1 | 2, 0 => -1 | _, _ => 0]
    let b0 : Fin 3 → ℝ := 0
    let B : Matrix (Fin 3) (Fin 1) ℝ := 0
    (∀ i, (K i).IsSalient ∧ (K i).HasTrivialZeroSlice ∧ IsCompact (K i).unitSlice) ∧
    (∃ (x : Fin 2 → ℝ) (u : Fin 2 → EuclideanSpace ℝ (Fin 2)) (u_rhs : EuclideanSpace ℝ (Fin 1)),
      (∀ i, 0 ≤ x i) ∧ (∀ i, u i ∈ interior (K i).unitSlice) ∧
      u_rhs ∈ interior K_rhs.unitSlice ∧
      ∀ k : Fin 3, (∑ i, x i • (a0 i + A i *ᵥ (u i).ofLp)) k ≤ (b0 + B *ᵥ u_rhs.ofLp) k) ∧
    (∀ x : Fin 2 → ℝ, (∀ i, 0 ≤ x i) →
      (∀ (u : Fin 2 → EuclideanSpace ℝ (Fin 2)) (u_rhs : EuclideanSpace ℝ (Fin 1)),
        (∀ i, u i ∈ (K i).unitSlice) → u_rhs ∈ K_rhs.unitSlice →
        ∀ k : Fin 3, (∑ i, x i • (a0 i + A i *ᵥ (u i).ofLp)) k ≤ (b0 + B *ᵥ u_rhs.ofLp) k) →
      x = 0) ∧
    optimisticVal c0 a0 A b0 B K K_rhs = (0 : EReal) ∧
    (∀ (z : EuclideanSpace ℝ (Fin 3)) (τ : ℝ), ¬ IsRegretDualFeasible c0 a0 A B K K_rhs z τ) ∧
    regretDualVal c0 a0 A b0 B K K_rhs ≠ optimisticVal c0 a0 A b0 B K K_rhs := by
  intro K K_rhs c0 a0 A b0 B
  have h0_int2 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (K 0).unitSlice := by
    rw [ProperCone.unitSlice_secondOrderCone]
    exact interior_mono Metric.ball_subset_closedBall
      (by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self zero_lt_one)
  have h0_int1 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior K_rhs.unitSlice := by
    rw [ProperCone.unitSlice_secondOrderCone]
    exact interior_mono Metric.ball_subset_closedBall
      (by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self zero_lt_one)
  have hcone : ∀ i, (K i).IsSalient ∧ (K i).HasTrivialZeroSlice ∧ IsCompact (K i).unitSlice :=
    fun i ↦ ⟨ProperCone.isSalient_secondOrderCone, ProperCone.hasTrivialZeroSlice_secondOrderCone _,
      (ProperCone.isCompact_unitSlice_iff_hasTrivialZeroSlice ⟨0, by simp [K]⟩).mpr
        (ProperCone.hasTrivialZeroSlice_secondOrderCone _)⟩
  have hd1 : ∃ (x : Fin 2 → ℝ) (u : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (u_rhs : EuclideanSpace ℝ (Fin 1)),
      (∀ i, 0 ≤ x i) ∧ (∀ i, u i ∈ interior (K i).unitSlice) ∧
      u_rhs ∈ interior K_rhs.unitSlice ∧
      ∀ k : Fin 3, (∑ i, x i • (a0 i + A i *ᵥ (u i).ofLp)) k ≤ (b0 + B *ᵥ u_rhs.ofLp) k :=
    ⟨0, fun _ ↦ 0, 0, fun _ ↦ le_rfl, fun _ ↦ h0_int2, h0_int1, fun k ↦ by simp [b0, B]⟩
  have hrob : ∀ x : Fin 2 → ℝ, (∀ i, 0 ≤ x i) →
      (∀ (u : Fin 2 → EuclideanSpace ℝ (Fin 2)) (u_rhs : EuclideanSpace ℝ (Fin 1)),
        (∀ i, u i ∈ (K i).unitSlice) → u_rhs ∈ K_rhs.unitSlice →
        ∀ k : Fin 3, (∑ i, x i • (a0 i + A i *ᵥ (u i).ofLp)) k ≤ (b0 + B *ᵥ u_rhs.ofLp) k) →
      x = 0 := fun x hx hfeas ↦ by
    have h0 := hfeas (fun _ ↦ 0) 0 (fun _ ↦ by simp [K]) (by simp [K_rhs]) 0
    have h1 := hfeas (fun _ ↦ 0) 0 (fun _ ↦ by simp [K]) (by simp [K_rhs]) 1
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      WithLp.ofLp_zero, Matrix.mulVec_zero, Pi.zero_apply, add_zero, a0, b0, B,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, zero_add] at h0 h1
    ext i; fin_cases i
    · exact le_antisymm h0 (hx 0)
    · exact le_antisymm h1 (hx 1)
  have hopt_val : optimisticVal c0 a0 A b0 B K K_rhs = (0 : EReal) := by
    refine le_antisymm ?_ ?_
    · rw [optimisticVal_def]
      exact sInf_le ⟨⟨0, fun _ ↦ 0, 0⟩, ⟨fun _ ↦ le_rfl, fun _ ↦ by simp [K],
        by simp [K_rhs], fun k ↦ by simp [b0, B]⟩, by simp⟩
    · rw [optimisticVal_def, le_sInf_iff]
      rintro _ ⟨⟨y, u, u_rhs⟩, ⟨hy, hu, _, hineq⟩, rfl⟩
      change ((0 : ℝ) : EReal) ≤ ((c0 ⬝ᵥ y : ℝ) : EReal)
      rw [EReal.coe_le_coe_iff]
      have hnorm : ∀ i : Fin 2, ((u i).ofLp 0) ^ 2 + ((u i).ofLp 1) ^ 2 ≤ 1 := fun i ↦ by
        have hmem := hu i
        rw [ProperCone.unitSlice_secondOrderCone, Metric.mem_closedBall, dist_zero_right] at hmem
        have hsq : ‖u i‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hmem 2
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
        simpa [Real.norm_eq_abs, sq_abs] using hsq
      have hr0 := hineq 0; have hr1 := hineq 1; have hr2 := hineq 2
      simp only [Fin.sum_univ_two, Fin.sum_univ_one, Finset.sum_apply, Pi.smul_apply,
        Pi.add_apply, smul_eq_mul, Matrix.mulVec, dotProduct, a0, A, b0, B, Matrix.zero_apply,
        Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply] at hr0 hr1 hr2
      norm_num at hr0 hr1 hr2
      have hrow0 : y 0 * (1 - (u 0).ofLp 0) ≤ 0 := by linarith
      have hrow1 : y 0 * (-(u 0).ofLp 1) + y 1 * (1 + (u 1).ofLp 0) ≤ 0 := by linarith
      have hrow2 : y 1 * (1 - (u 1).ofLp 0) ≤ 0 := by linarith
      have hu0_le : (u 0).ofLp 0 ≤ 1 := by nlinarith [hnorm 0, sq_nonneg ((u 0).ofLp 1)]
      have hu1_le : (u 1).ofLp 0 ≤ 1 := by nlinarith [hnorm 1, sq_nonneg ((u 1).ofLp 1)]
      dsimp at hy
      have hy0q : y 0 * (u 0).ofLp 1 = 0 := by
        rcases eq_or_lt_of_le (hy 0) with hy0 | hy0
        · rw [← hy0, zero_mul]
        · have hp1 : (u 0).ofLp 0 = 1 := by nlinarith
          have hq1 : (u 0).ofLp 1 = 0 := by nlinarith [hnorm 0]
          rw [hq1, mul_zero]
      have hy1_zero : y 1 = 0 := by
        rcases eq_or_lt_of_le (hy 1) with hy1 | hy1
        · exact hy1.symm
        · have hp2 : (u 1).ofLp 0 = 1 := by nlinarith
          nlinarith
      simp [c0, dotProduct, Fin.sum_univ_two, hy1_zero]
  have hdual_infeas : ∀ (z : EuclideanSpace ℝ (Fin 3)) (τ : ℝ),
      ¬ IsRegretDualFeasible c0 a0 A B K K_rhs z τ := fun z τ ⟨hz, _, hK⟩ ↦ by
    have hK0 := hK 0; have hK1 := hK 1
    rw [ProperCone.innerDual_secondOrderCone, ProperCone.mem_secondOrderCone_iff] at hK0 hK1
    have hsq0 : ‖(WithLp.toLp 2 (-((A 0)ᵀ *ᵥ z.ofLp)) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤
        (c0 0 - a0 0 ⬝ᵥ z.ofLp) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hK0 2
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq0
    have ha00 : a0 0 ⬝ᵥ z.ofLp = z.ofLp 0 := by
      simp [a0, dotProduct, Fin.sum_univ_three]
    have hAt0 : (-((A 0)ᵀ *ᵥ z.ofLp)) 0 = z.ofLp 0 ∧ (-((A 0)ᵀ *ᵥ z.ofLp)) 1 = z.ofLp 1 := by
      constructor <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, A, Function.swap]
    simp only [hAt0.1, hAt0.2, ha00, c0, Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs] at hsq0
    have hz1 : z.ofLp 1 = 0 := by nlinarith
    have hnorm1 : |z.ofLp 2| ≤
        ‖(WithLp.toLp 2 (-((A 1)ᵀ *ᵥ z.ofLp)) : EuclideanSpace ℝ (Fin 2))‖ := by
      have hcoord := PiLp.norm_apply_le
        (WithLp.toLp 2 (-((A 1)ᵀ *ᵥ z.ofLp)) : EuclideanSpace ℝ (Fin 2)) 0
      have hAt1 : (-((A 1)ᵀ *ᵥ z.ofLp)) 0 = z.ofLp 2 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, A, hz1, Function.swap]
      simpa [hAt1, Real.norm_eq_abs] using hcoord
    have ha01 : a0 1 ⬝ᵥ z.ofLp = z.ofLp 2 := by
      simp [a0, dotProduct, Fin.sum_univ_three, hz1]
    have hrhs1 : c0 1 - a0 1 ⬝ᵥ z.ofLp = -1 - z.ofLp 2 := by simp [c0, ha01]
    have habs : |z.ofLp 2| = -z.ofLp 2 := abs_of_nonpos (hz 2)
    have hK1' : ‖(WithLp.toLp 2 (-((A 1)ᵀ *ᵥ z.ofLp)) : EuclideanSpace ℝ (Fin 2))‖ ≤
        c0 1 - a0 1 ⬝ᵥ z.ofLp := hK1
    linarith
  have hdual_val : regretDualVal c0 a0 A b0 B K K_rhs = ⊥ := by
    rw [regretDualVal_def]
    have hempty : {p : EuclideanSpace ℝ (Fin 3) × ℝ |
        IsRegretDualFeasible c0 a0 A B K K_rhs p.1 p.2} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun ⟨z, τ⟩ ↦ hdual_infeas z τ
    simp only [hempty, Set.image_empty, sSup_empty]
  refine ⟨hcone, hd1, hrob, hopt_val, hdual_infeas, ?_⟩
  rw [hdual_val, hopt_val]; exact EReal.bot_ne_coe 0

end ColumnWiseRegret

/-! ### Section 3.1.2: RLT / McCormick LP relaxation for max-regret -/

section RltBounds
variable {m n q : Type*}

/-- Generic LP-dual upper bound for regret relaxations: if a standard-form LP maximizing
`f ⬝ᵥ z` over `{z ≥ 0 | A *ᵥ z = b}` is feasible and bounded above, then its supremum equals the
dual infimum `inf {b ⬝ᵥ w | Aᵀ *ᵥ w ≥ f}`, and any quantity `r` bounded above by the primal
supremum admits a dual upper-bounding certificate. -/
theorem regret_le_sInf_lpDual_of_le_sSup_lp [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {f : n → ℝ} {r : ℝ}
    (hfeas : ∃ z : n → ℝ, A *ᵥ z = b ∧ ∀ j, 0 ≤ z j)
    (hbdd : BddAbove ((f ⬝ᵥ ·) '' {z : n → ℝ | A *ᵥ z = b ∧ ∀ j, 0 ≤ z j}))
    (hr : r ≤ sSup ((f ⬝ᵥ ·) '' {z : n → ℝ | A *ᵥ z = b ∧ ∀ j, 0 ≤ z j})) :
    sSup ((f ⬝ᵥ ·) '' {z : n → ℝ | A *ᵥ z = b ∧ ∀ j, 0 ≤ z j}) =
        sInf ((b ⬝ᵥ ·) '' {w : m → ℝ | ∀ j, f j ≤ (Aᵀ *ᵥ w) j}) ∧
      r ≤ sInf ((b ⬝ᵥ ·) '' {w : m → ℝ | ∀ j, f j ≤ (Aᵀ *ᵥ w) j}) ∧
      ∃ w : m → ℝ, (∀ j, f j ≤ (Aᵀ *ᵥ w) j) ∧ r ≤ b ⬝ᵥ w := by
  have hP : ∃ z : n → ℝ, LinearProgramming.IsPrimalFeasible A b z := hfeas
  have hbdd' :
      BddBelow (((-f) ⬝ᵥ ·) '' {z : n → ℝ | LinearProgramming.IsPrimalFeasible A b z}) := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨-M, fun _ ⟨z, hz, hEq⟩ ↦ ?_⟩
    dsimp at hEq; rw [← hEq, neg_dotProduct]; exact neg_le_neg (hM ⟨z, hz, rfl⟩)
  obtain ⟨zStar, yStar, hzOpt, hyOpt, hEq⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_eq_of_bddBelow hP hbdd'
  let wStar : m → ℝ := -yStar
  have hwStar_feas : ∀ j, f j ≤ (Aᵀ *ᵥ wStar) j := fun j ↦ by
    have hj := hyOpt.isDualFeasible.le j
    simp only [wStar, Matrix.mulVec_neg, Pi.neg_apply] at hj ⊢; linarith
  have hval_eq : f ⬝ᵥ zStar = b ⬝ᵥ wStar := by
    simp only [wStar, dotProduct_neg]; rw [neg_dotProduct] at hEq; linarith
  have hsup : sSup ((f ⬝ᵥ ·) '' {z : n → ℝ | A *ᵥ z = b ∧ ∀ j, 0 ≤ z j}) = f ⬝ᵥ zStar := by
    refine le_antisymm (csSup_le ⟨f ⬝ᵥ zStar, zStar, hzOpt.isPrimalFeasible, rfl⟩ ?_)
      (le_csSup hbdd ⟨zStar, hzOpt.isPrimalFeasible, rfl⟩)
    rintro _ ⟨z, hz, rfl⟩
    have hle := hzOpt.le_dotProduct hz; rw [neg_dotProduct, neg_dotProduct] at hle; linarith
  have hinf : sInf ((b ⬝ᵥ ·) '' {w : m → ℝ | ∀ j, f j ≤ (Aᵀ *ᵥ w) j}) = b ⬝ᵥ wStar := by
    have hlb : ∀ w : m → ℝ, (∀ j, f j ≤ (Aᵀ *ᵥ w) j) → b ⬝ᵥ wStar ≤ b ⬝ᵥ w := fun w hw ↦ by
      have hy : LinearProgramming.IsDualFeasible A (-f) (-w) := fun j ↦ by
        simp only [Matrix.mulVec_neg, Pi.neg_apply]; linarith [hw j]
      have hle := hyOpt.dotProduct_le hy; simp only [dotProduct_neg] at hle
      simpa [wStar, dotProduct_neg] using neg_le_neg hle
    exact le_antisymm
      (csInf_le ⟨b ⬝ᵥ wStar, by rintro _ ⟨w, hw, rfl⟩; exact hlb w hw⟩ ⟨wStar, hwStar_feas, rfl⟩)
      (le_csInf ⟨b ⬝ᵥ wStar, wStar, hwStar_feas, rfl⟩ fun _ ⟨w, hw, hEw⟩ ↦ hEw ▸ hlb w hw)
  have heq_opt : sSup ((f ⬝ᵥ ·) '' {z : n → ℝ | A *ᵥ z = b ∧ ∀ j, 0 ≤ z j}) =
      sInf ((b ⬝ᵥ ·) '' {w : m → ℝ | ∀ j, f j ≤ (Aᵀ *ᵥ w) j}) := by rw [hsup, hinf, hval_eq]
  exact ⟨heq_opt, heq_opt ▸ hr, wStar, hwStar_feas, by linarith⟩

/-- Block matrix `(C, -C)` obtained by splitting symmetric box coordinates `u ∈ [-1, 1]^q` into
`[0, 1]^{q ⊕ q}`. -/
def splitBoxMatrix (C : Matrix n q ℝ) : Matrix n (q ⊕ q) ℝ :=
  Matrix.of fun i j ↦ Sum.elim (C i) (fun k ↦ -C i k) j

/-- Definitional entry formula for `splitBoxMatrix`. -/
lemma splitBoxMatrix_def (C : Matrix n q ℝ) :
    splitBoxMatrix C = Matrix.of fun i j ↦ Sum.elim (C i) (fun k ↦ -C i k) j := rfl

@[simp, grind =] lemma splitBoxMatrix_apply_inl (C : Matrix n q ℝ) (i : n) (j : q) :
    splitBoxMatrix C i (.inl j) = C i j := rfl

@[simp, grind =] lemma splitBoxMatrix_apply_inr (C : Matrix n q ℝ) (i : n) (j : q) :
    splitBoxMatrix C i (.inr j) = -C i j := rfl

/-- Box-splitting identity: the affine image of `[-1, 1]^q` under `u ↦ c0 + C *ᵥ u`
equals the affine image of `[0, 1]^{q ⊕ q}` under `w ↦ c0 + splitBoxMatrix C *ᵥ w`. -/
theorem box_splitting_image_eq [Fintype q] (c0 : n → ℝ) (C : Matrix n q ℝ) :
    {v : n → ℝ | ∃ u : q → ℝ, (∀ j, -1 ≤ u j ∧ u j ≤ 1) ∧ v = c0 + C *ᵥ u} =
      {v : n → ℝ | ∃ w : q ⊕ q → ℝ, (∀ j, 0 ≤ w j ∧ w j ≤ 1) ∧
        v = c0 + splitBoxMatrix C *ᵥ w} := by
  ext v; simp only [Set.mem_ofPred_eq]; refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨Sum.elim (fun j ↦ max (u j) 0) (fun j ↦ max (-u j) 0), fun j ↦ ?_, ?_⟩
    · rcases j with j | j
      · exact ⟨le_max_right _ _, max_le (hu j).2 zero_le_one⟩
      · exact ⟨le_max_right _ _, max_le (by linarith [(hu j).1]) zero_le_one⟩
    · congr 1; ext i
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, splitBoxMatrix_apply_inl,
        splitBoxMatrix_apply_inr, Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib]
      rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases le_total 0 (u j) with hj | hj
      · rw [max_eq_left hj, max_eq_right (by linarith : -u j ≤ 0)]; ring
      · rw [max_eq_right hj, max_eq_left (by linarith : 0 ≤ -u j)]; ring
  · rintro ⟨w, hw, rfl⟩
    refine ⟨fun j ↦ w (.inl j) - w (.inr j), fun j ↦ ?_, ?_⟩
    · constructor <;> linarith [(hw (.inl j)).1, (hw (.inl j)).2, (hw (.inr j)).1, (hw (.inr j)).2]
    · congr 1; ext i
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, splitBoxMatrix_apply_inl,
        splitBoxMatrix_apply_inr, neg_mul, Finset.sum_neg_distrib]
      rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact max-regret supremum invariance under box splitting `[-1, 1]^q` to `[0, 1]^{q ⊕ q}`. -/
theorem sSup_regret_box_eq_sSup_unitCube [Fintype n] [Fintype q]
    (c0 : n → ℝ) (C : Matrix n q ℝ) (x : n → ℝ) (Y : Set (n → ℝ)) :
    sSup {r : ℝ | ∃ (u : q → ℝ) (y : n → ℝ), (∀ j, -1 ≤ u j ∧ u j ≤ 1) ∧ y ∈ Y ∧
        r = (c0 + C *ᵥ u) ⬝ᵥ x - (c0 + C *ᵥ u) ⬝ᵥ y} =
      sSup {r : ℝ | ∃ (w : q ⊕ q → ℝ) (y : n → ℝ), (∀ j, 0 ≤ w j ∧ w j ≤ 1) ∧ y ∈ Y ∧
        r = (c0 + splitBoxMatrix C *ᵥ w) ⬝ᵥ x - (c0 + splitBoxMatrix C *ᵥ w) ⬝ᵥ y} := by
  congr 1; ext r; simp only [Set.mem_ofPred_eq]
  have himg := box_splitting_image_eq c0 C
  refine ⟨?_, ?_⟩
  · rintro ⟨u, y, hu, hy, rfl⟩
    have hmem : c0 + C *ᵥ u ∈ {v : n → ℝ | ∃ w : q ⊕ q → ℝ, (∀ j, 0 ≤ w j ∧ w j ≤ 1) ∧
        v = c0 + splitBoxMatrix C *ᵥ w} := by rw [← himg]; exact ⟨u, hu, rfl⟩
    obtain ⟨w, hw, heq⟩ := hmem; exact ⟨w, y, hw, hy, by rw [heq]⟩
  · rintro ⟨w, y, hw, hy, rfl⟩
    have hmem : c0 + splitBoxMatrix C *ᵥ w ∈ {v : n → ℝ | ∃ u : q → ℝ,
        (∀ j, -1 ≤ u j ∧ u j ≤ 1) ∧ v = c0 + C *ᵥ u} := by rw [himg]; exact ⟨w, hw, rfl⟩
    obtain ⟨u, hu, heq⟩ := hmem; exact ⟨u, y, hu, hy, by rw [heq]⟩

/-- Feasibility of the RLT–McCormick lifted LP relaxation for binary linear
programs `E *ᵥ y = d`, `y ∈ [0, 1]^n`, `u ∈ [0, 1]^p`, with lifted bilinear variables
`ψ i j ≈ y i * u j`. -/
def IsRltMcCormickFeasible [Fintype n] {p : Type*} (E : Matrix m n ℝ) (d : m → ℝ)
    (y : n → ℝ) (u : p → ℝ) (ψ : n → p → ℝ) : Prop :=
  E *ᵥ y = d ∧ (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ (∀ j, 0 ≤ u j ∧ u j ≤ 1) ∧
    (∀ j, E *ᵥ (fun i ↦ ψ i j) = u j • d) ∧
    ∀ i j, 0 ≤ ψ i j ∧ ψ i j ≤ u j ∧ ψ i j ≤ y i ∧ y i + u j - 1 ≤ ψ i j

/-- Definitional equality for `IsRltMcCormickFeasible`. -/
lemma isRltMcCormickFeasible_def [Fintype n] {p : Type*} (E : Matrix m n ℝ) (d : m → ℝ)
    (y : n → ℝ) (u : p → ℝ) (ψ : n → p → ℝ) :
    IsRltMcCormickFeasible E d y u ψ =
      (E *ᵥ y = d ∧ (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ (∀ j, 0 ≤ u j ∧ u j ≤ 1) ∧
        (∀ j, E *ᵥ (fun i ↦ ψ i j) = u j • d) ∧
        ∀ i j, 0 ≤ ψ i j ∧ ψ i j ≤ u j ∧ ψ i j ≤ y i ∧ y i + u j - 1 ≤ ψ i j) := rfl

@[simp, grind =] lemma isRltMcCormickFeasible_iff [Fintype n] {p : Type*} {E : Matrix m n ℝ}
    {d : m → ℝ} {y : n → ℝ} {u : p → ℝ} {ψ : n → p → ℝ} :
    IsRltMcCormickFeasible E d y u ψ ↔
      E *ᵥ y = d ∧ (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ (∀ j, 0 ≤ u j ∧ u j ≤ 1) ∧
        (∀ j, E *ᵥ (fun i ↦ ψ i j) = u j • d) ∧
        ∀ i j, 0 ≤ ψ i j ∧ ψ i j ≤ u j ∧ ψ i j ≤ y i ∧ y i + u j - 1 ≤ ψ i j := .rfl

/-- Linearized max-regret objective for the RLT–McCormick LP relaxation. -/
def rltRegretObj [Fintype n] {p : Type*} [Fintype p] (c0 : n → ℝ) (Cbar : Matrix n p ℝ)
    (x y : n → ℝ) (u : p → ℝ) (ψ : n → p → ℝ) : ℝ :=
  c0 ⬝ᵥ x + (Cbarᵀ *ᵥ x) ⬝ᵥ u - c0 ⬝ᵥ y - ∑ i : n, ∑ j : p, Cbar i j * ψ i j

/-- Definitional formula for `rltRegretObj`. -/
lemma rltRegretObj_def [Fintype n] {p : Type*} [Fintype p] (c0 : n → ℝ) (Cbar : Matrix n p ℝ)
    (x y : n → ℝ) (u : p → ℝ) (ψ : n → p → ℝ) :
    rltRegretObj c0 Cbar x y u ψ =
      c0 ⬝ᵥ x + (Cbarᵀ *ᵥ x) ⬝ᵥ u - c0 ⬝ᵥ y - ∑ i : n, ∑ j : p, Cbar i j * ψ i j := rfl

/-- Exact algebraic agreement of `rltRegretObj` with the bilinear regret expression when
`ψ i j = y i * u j`. -/
theorem rltRegretObj_mul_eq [Fintype n] {p : Type*} [Fintype p] (c0 : n → ℝ) (Cbar : Matrix n p ℝ)
    (x y : n → ℝ) (u : p → ℝ) :
    rltRegretObj c0 Cbar x y u (fun i j ↦ y i * u j) =
      (c0 + Cbar *ᵥ u) ⬝ᵥ x - (c0 + Cbar *ᵥ u) ⬝ᵥ y := by
  rw [rltRegretObj_def, add_dotProduct, add_dotProduct]
  have h1 : (Cbar *ᵥ u) ⬝ᵥ x = (Cbarᵀ *ᵥ x) ⬝ᵥ u := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have h2 : (Cbar *ᵥ u) ⬝ᵥ y = ∑ i : n, ∑ j : p, Cbar i j * (y i * u j) := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, h2]; ring

/-- Validity of the RLT–McCormick lifting: every binary feasible `y ∈ {0, 1}^n` with `E *ᵥ y = d`
and every `u ∈ [0, 1]^p` lift via `ψ i j = y i * u j` to an RLT–McCormick feasible point. -/
theorem isRltMcCormickFeasible_of_binary [Fintype n] {p : Type*} {E : Matrix m n ℝ} {d : m → ℝ}
    {y : n → ℝ} {u : p → ℝ}
    (hEy : E *ᵥ y = d) (hy : ∀ i, y i = 0 ∨ y i = 1) (hu : ∀ j, 0 ≤ u j ∧ u j ≤ 1) :
    IsRltMcCormickFeasible E d y u (fun i j ↦ y i * u j) := by
  refine ⟨hEy, fun i ↦ ?_, hu, fun j ↦ ?_, fun i j ↦ ?_⟩
  · rcases hy i with h | h <;> simp [h]
  · ext k; have hk := congrFun hEy k
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hk ⊢
    rw [← hk, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  · rcases hy i with h | h
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [h, zero_mul] <;> linarith [(hu j).1, (hu j).2]
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [h, one_mul] <;> linarith [(hu j).1, (hu j).2]

/-- The lifted RLT–McCormick LP relaxation upper-bounds the exact binary max-regret. -/
theorem binary_regret_le_rlt_lp_relaxation [Fintype n] {p : Type*} [Fintype p]
    {E : Matrix m n ℝ} {d : m → ℝ} (c0 : n → ℝ) (Cbar : Matrix n p ℝ) (x : n → ℝ)
    (hne : ∃ (y : n → ℝ) (u : p → ℝ),
      E *ᵥ y = d ∧ (∀ i, y i = 0 ∨ y i = 1) ∧ (∀ j, 0 ≤ u j ∧ u j ≤ 1))
    (hbdd : BddAbove ((fun t : (n → ℝ) × (p → ℝ) × (n → p → ℝ) ↦
        rltRegretObj c0 Cbar x t.1 t.2.1 t.2.2) ''
      {t | IsRltMcCormickFeasible E d t.1 t.2.1 t.2.2})) :
    sSup {r : ℝ | ∃ (y : n → ℝ) (u : p → ℝ), E *ᵥ y = d ∧ (∀ i, y i = 0 ∨ y i = 1) ∧
        (∀ j, 0 ≤ u j ∧ u j ≤ 1) ∧ r = (c0 + Cbar *ᵥ u) ⬝ᵥ x - (c0 + Cbar *ᵥ u) ⬝ᵥ y} ≤
      sSup ((fun t : (n → ℝ) × (p → ℝ) × (n → p → ℝ) ↦
          rltRegretObj c0 Cbar x t.1 t.2.1 t.2.2) ''
        {t | IsRltMcCormickFeasible E d t.1 t.2.1 t.2.2}) := by
  obtain ⟨y₀, u₀, hEy₀, hy₀, hu₀⟩ := hne
  refine csSup_le ⟨_, y₀, u₀, hEy₀, hy₀, hu₀, rfl⟩ ?_
  rintro _ ⟨y, u, hEy, hy, hu, rfl⟩
  rw [← rltRegretObj_mul_eq]
  exact le_csSup hbdd ⟨⟨y, u, fun i j ↦ y i * u j⟩, isRltMcCormickFeasible_of_binary hEy hy hu, rfl⟩

end RltBounds

/-! ### Concrete intended-domain non-vacuity witness -/

section NonVacuityWitness

/-- Concrete `Fin 2` second-order-cone instance simultaneously satisfying the hypotheses of
`lem_sufficientCondforAss1_strict`, `thm_wbdCwiseRef_primalSlater`, and
`thm_wbdCwiseRef_dualSlater`. -/
theorem exists_preferences_nonvacuity_witness :
    let K : Fin 2 → ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :=
      fun _ ↦ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))
    let K_rhs : ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))) :=
      ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 1))
    let c0 : Fin 2 → ℝ := ![3, 3]
    let a0 : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let b0 : Fin 2 → ℝ := ![4, 4]
    let B : Matrix (Fin 2) (Fin 1) ℝ := 0
    (∀ i, (K i).IsSalient ∧ (K i).HasTrivialZeroSlice ∧ (K i).unitSlice.Nonempty) ∧
    (∃ (x : Fin 2 → ℝ) (u : Fin 2 → EuclideanSpace ℝ (Fin 2)) (u_rhs : EuclideanSpace ℝ (Fin 1)),
      (∀ i, 0 < x i) ∧ (∀ i, u i ∈ interior (K i).unitSlice) ∧
      u_rhs ∈ interior K_rhs.unitSlice ∧
      ∀ k : Fin 2, (∑ i, x i • (a0 i + A i *ᵥ (u i).ofLp)) k < (b0 + B *ᵥ u_rhs.ofLp) k) ∧
    (∃ (z : EuclideanSpace ℝ (Fin 2)) (τ : ℝ),
      (∀ k : Fin 2, z.ofLp k < 0) ∧
      WithLp.toLp 2 (τ, WithLp.toLp 2 (Bᵀ *ᵥ z.ofLp)) ∈
        interior (ProperCone.innerDual (K_rhs : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)))) :
          Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)))) ∧
      ∀ i : Fin 2, WithLp.toLp 2 (c0 i - a0 i ⬝ᵥ z.ofLp, WithLp.toLp 2 (-((A i)ᵀ *ᵥ z.ofLp))) ∈
        interior (ProperCone.innerDual (K i : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) :
          Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))))) ∧
    regretDualVal c0 a0 A b0 B K K_rhs = optimisticVal c0 a0 A b0 B K K_rhs := by
  intro K K_rhs c0 a0 A b0 B
  have hcone : ∀ i, (K i).IsSalient ∧ (K i).HasTrivialZeroSlice ∧ (K i).unitSlice.Nonempty :=
    fun i ↦ ⟨ProperCone.isSalient_secondOrderCone,
      ProperCone.hasTrivialZeroSlice_secondOrderCone _, ⟨0, by simp [K]⟩⟩
  have h0_int2 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (K 0).unitSlice := by
    rw [ProperCone.unitSlice_secondOrderCone]
    exact interior_mono Metric.ball_subset_closedBall
      (by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self zero_lt_one)
  have h0_int1 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior K_rhs.unitSlice := by
    rw [ProperCone.unitSlice_secondOrderCone]
    exact interior_mono Metric.ball_subset_closedBall
      (by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self zero_lt_one)
  have hP : ∃ (x : Fin 2 → ℝ) (u : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (u_rhs : EuclideanSpace ℝ (Fin 1)),
      (∀ i, 0 < x i) ∧ (∀ i, u i ∈ interior (K i).unitSlice) ∧
      u_rhs ∈ interior K_rhs.unitSlice ∧
      ∀ k : Fin 2, (∑ i, x i • (a0 i + A i *ᵥ (u i).ofLp)) k < (b0 + B *ᵥ u_rhs.ofLp) k :=
    ⟨fun _ ↦ 1, fun _ ↦ 0, 0, fun _ ↦ zero_lt_one, fun _ ↦ h0_int2, h0_int1, fun k ↦ by
      fin_cases k <;> simp [Fin.sum_univ_two, a0, b0, B]⟩
  have hD : ∃ (z : EuclideanSpace ℝ (Fin 2)) (τ : ℝ),
      (∀ k : Fin 2, z.ofLp k < 0) ∧
      WithLp.toLp 2 (τ, WithLp.toLp 2 (Bᵀ *ᵥ z.ofLp)) ∈
        interior (ProperCone.innerDual (K_rhs : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)))) :
          Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)))) ∧
      ∀ i : Fin 2, WithLp.toLp 2 (c0 i - a0 i ⬝ᵥ z.ofLp, WithLp.toLp 2 (-((A i)ᵀ *ᵥ z.ofLp))) ∈
        interior (ProperCone.innerDual (K i : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) :
          Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) := by
    refine ⟨!₂[-1, -1], 1, fun k ↦ by fin_cases k <;> simp, ?_, fun i ↦ ?_⟩
    · rw [ProperCone.innerDual_secondOrderCone, ProperCone.mem_interior_secondOrderCone_iff]
      simp [B]
    · rw [ProperCone.innerDual_secondOrderCone, ProperCone.mem_interior_secondOrderCone_iff]
      have hnorm : ‖(WithLp.toLp 2 (-((A i)ᵀ *ᵥ (!₂[-1, -1] : EuclideanSpace ℝ (Fin 2)).ofLp)) :
          EuclideanSpace ℝ (Fin 2))‖ < 4 := by
        have hsq : ‖(WithLp.toLp 2 (-((A i)ᵀ *ᵥ (!₂[-1, -1] : EuclideanSpace ℝ (Fin 2)).ofLp)) :
            EuclideanSpace ℝ (Fin 2))‖ ^ 2 < 4 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [A]; norm_num
        nlinarith [norm_nonneg (WithLp.toLp 2 (-((A i)ᵀ *ᵥ
          (!₂[-1, -1] : EuclideanSpace ℝ (Fin 2)).ofLp)) : EuclideanSpace ℝ (Fin 2))]
      have hrhs : c0 i - a0 i ⬝ᵥ (!₂[-1, -1] : EuclideanSpace ℝ (Fin 2)).ofLp = 4 := by
        fin_cases i <;> simp [c0, a0, dotProduct, Fin.sum_univ_two] <;> norm_num
      change ‖WithLp.toLp 2 (-((A i)ᵀ *ᵥ (!₂[-1, -1] : EuclideanSpace ℝ (Fin 2)).ofLp))‖ <
        c0 i - a0 i ⬝ᵥ (!₂[-1, -1] : EuclideanSpace ℝ (Fin 2)).ofLp
      rw [hrhs]; exact hnorm
  obtain ⟨x, u, u_rhs, hx, hu, hurhs, hstrict⟩ := hP
  exact ⟨hcone, ⟨x, u, u_rhs, hx, hu, hurhs, hstrict⟩, hD,
    (thm_wbdCwiseRef_primalSlater c0 a0 A b0 B
      (fun _ ↦ ProperCone.isSalient_secondOrderCone)
      (fun _ ↦ ProperCone.hasTrivialZeroSlice_secondOrderCone _)
      hx hu hurhs fun k ↦ (hstrict k).le).1⟩

end NonVacuityWitness

end Papers.arxiv_2011_14875
