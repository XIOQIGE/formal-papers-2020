module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Immanuel Bomze, Markus Gabl, "Uncertainty Preferences in Robust Mixed-Integer Linear Optimization
with Endogenous Uncertainty", arXiv:2011.14875 (SIOPT 2022, DOI: 10.1137/20m1355422),
https://arxiv.org/abs/2011.14875. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.IntegerProgramming.DifferenceConstraints
public import PaperLib.Optimization.LinearProgramming.StrongDuality

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Shortest Path Problem, Network Flows, and Box Uncertainty under Endogenous Uncertainty

This module formalizes Section 4 (the shortest path problem with endogenous arc-weight uncertainty
under box, interval, and correlated interval uncertainty), Appendix A (generalization to totally
unimodular binary network flow problems and the interval max-regret reformulation), Example 1 (the
three-arc endogenous shortest path problem), and Example 4 (correlated versus uncorrelated interval
uncertainty on a four-arc diamond graph) of Bomze and Gabl (arXiv:2011.14875).

## Main declarations

- **Directed incidence matrices and exact LP relaxations**:
  `directedIncidenceMatrix`, `isTotallyUnimodular_directedIncidenceMatrix`, `sToTDemand`,
  `sInf_binary_le_eq_sInf_unitBox_le`, `sInf_binary_eq_eq_sInf_unitBox_eq`,
  `sInf_binary_spp_eq_sInf_nonneg_spp`.
- **Interval max-regret reformulation (Appendix A and Section 4.2.1)**:
  `intervalWorstCaseCost`, `intervalBinaryMaxRegret`,
  `intervalBinaryMaxRegret_eq_sSup_sub_sInf`, `intervalBinaryMaxRegret_eq_sInf_dual`,
  `counterexample_thm_maxRegretRef_bLow`, `counterexample_thm_maxRegretRef_unconstrained_z`,
  `sppIntervalMaxRegret`, `sppIntervalMaxRegret_eq_sInf_dual`.
- **Box and correlated interval uncertainty (Section 4.2)**:
  `unitBox`, `sSup_unitBox_dotProduct_eq_sum_abs`, `sInf_unitBox_dotProduct_eq_neg_sum_abs`,
  `sSup_unitBox_correlated_eq`, `sInf_unitBox_correlated_eq`, `predictability_correlated_eq`,
  `sInf_robustSpp_correlated_eq_lp`, `sSup_correlated_eq_sSup_diagonal`,
  `sInf_correlated_eq_sInf_diagonal`, `predictability_correlated_eq_diagonal`.
- **Concrete examples (Examples 1 and 4)**:
  `exmp1Low`, `exmp1High`, `arcWorstCase`, `arcBestCase`, `arcMaxRegret`,
  `exmp1_U0_worstCase`, `exmp1_U1_E1_metrics`, `exmp1_U1_E2_metrics`, `exmp1_U1_E3_worstCase`,
  `exmp1_U2_E3_metrics`, `exmp1_U2_E1_E2_worstCase`, `diamondSrc`, `diamondDst`,
  `diamondPathUpper`, `diamondPathLower`, `sppCorrelatedMaxRegret`,
  `diamond_uncorrelated_maxRegret_upper`, `diamond_uncorrelated_maxRegret_lower`,
  `diamond_correlated_maxRegret_upper`, `diamond_correlated_maxRegret_lower`.

## Source correspondence

- Example 1: `exmp1Low`, `exmp1High`, `exmp1_U0_worstCase`,
  `exmp1_U1_E1_metrics`, `exmp1_U1_E2_metrics`, `exmp1_U1_E3_worstCase`, `exmp1_U2_E3_metrics`,
  `exmp1_U2_E1_E2_worstCase`.
- Section 4: `directedIncidenceMatrix`, `isTotallyUnimodular_directedIncidenceMatrix`,
  `sToTDemand`, `sInf_binary_le_eq_sInf_unitBox_le`, `sInf_binary_eq_eq_sInf_unitBox_eq`,
  `sInf_binary_spp_eq_sInf_nonneg_spp`, `unitBox`, `sSup_unitBox_dotProduct_eq_sum_abs`,
  `sInf_unitBox_dotProduct_eq_neg_sum_abs`, `sSup_unitBox_correlated_eq`,
  `sInf_unitBox_correlated_eq`, `predictability_correlated_eq`, `sInf_robustSpp_correlated_eq_lp`.
- Section 4.2.1: `intervalWorstCaseCost`, `sppIntervalMaxRegret`,
  `sppIntervalMaxRegret_eq_sInf_dual`.
- Section 4.2.2 and Example 4: `sSup_correlated_eq_sSup_diagonal`,
  `sInf_correlated_eq_sInf_diagonal`, `predictability_correlated_eq_diagonal`, `diamondSrc`,
  `diamondDst`, `diamondPathUpper`, `diamondPathLower`, `sppCorrelatedMaxRegret`,
  `diamond_uncorrelated_maxRegret_upper`, `diamond_uncorrelated_maxRegret_lower`,
  `diamond_correlated_maxRegret_upper`, `diamond_correlated_maxRegret_lower`.
- Appendix A (Theorem 8): `intervalBinaryMaxRegret`,
  `intervalBinaryMaxRegret_eq_sSup_sub_sInf`, `intervalBinaryMaxRegret_eq_sInf_dual`,
  `counterexample_thm_maxRegretRef_bLow`, `counterexample_thm_maxRegretRef_unconstrained_z`.

## Formalization Notes

1. In Theorem 8, the stated dual formula uses the lower right-hand-side bound
   `bLow` instead of the upper bound `bHigh`, even though the proof observes that maximizing regret
   makes `E *ᵥ y ≤ b(v)` as loose as possible (`b = bHigh`). In addition, the dual multiplier
   vector `z` is written as unconstrained in `ℝ^{q + |A|}`, whereas dualizing `E *ᵥ y ≤ bHigh`
   and `y ≤ 1` with `y ≥ 0` requires `z ≤ 0`. Both discrepancies are confirmed by explicit
   counterexamples (`counterexample_thm_maxRegretRef_bLow` and
   `counterexample_thm_maxRegretRef_unconstrained_z`), and the corrected statement is proved as
   `intervalBinaryMaxRegret_eq_sInf_dual`.
2. In the proof of Theorem 8, the final two lines write `+ c_xᵀ y` instead of
   `- c_xᵀ y` as a typographical slip; the identity `c(u)ᵀ (x - y) ≤ cHighᵀ x - c_xᵀ y` holds with
   a minus sign.
3. In Example 1, the table row for `E_3` under `U_2` prints max-regret `3`;
   however, with the intervals `E_1 ∈ [2, 5]`, `E_2 ∈ [2, 5]`, `E_3 ∈ [1, 4]` under `U_2`, the
   exact max-regret of choosing `E_3` against `{E_1, E_2, E_3}` is `max_c (c_3 - min(c_1, c_2, c_3))
   = 4 - 2 = 2` (attained at `c_3 = 4, c_1 = 2`; when `c_3 = 1`, regret is `0`). The formalization
   verifies the exact value `2` for `E_3` under `U_2` together with all remaining table entries.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2011_14875

/-! ### 1. Directed Incidence Matrices and Exact LP Relaxations -/

section IncidenceAndTU

/-- Node-arc incidence matrix of a directed graph with arc endpoints `src, dst : A → V`.
Entry `(v, a)` equals `1` if `dst a = v ≠ src a`, `-1` if `src a = v ≠ dst a`, and `0` otherwise
(including self-loops). -/
def directedIncidenceMatrix {V A : Type*} [DecidableEq V] (src dst : A → V) : Matrix V A ℤ :=
  Matrix.of fun v a ↦ (if dst a = v then (1 : ℤ) else 0) - (if src a = v then (1 : ℤ) else 0)

/-- Definitional unfolding of `directedIncidenceMatrix`. -/
lemma directedIncidenceMatrix_def {V A : Type*} [DecidableEq V] (src dst : A → V) :
    directedIncidenceMatrix src dst =
      Matrix.of fun v a ↦
        (if dst a = v then (1 : ℤ) else 0) - (if src a = v then (1 : ℤ) else 0) :=
  rfl

/-- Coordinate evaluation of `directedIncidenceMatrix`. -/
@[simp, grind =]
lemma directedIncidenceMatrix_apply {V A : Type*} [DecidableEq V] (src dst : A → V) (v : V)
    (a : A) :
    directedIncidenceMatrix src dst v a =
      (if dst a = v then (1 : ℤ) else 0) - (if src a = v then (1 : ℤ) else 0) :=
  rfl

/-- Every directed graph node-arc incidence matrix is totally unimodular. -/
theorem isTotallyUnimodular_directedIncidenceMatrix {V A : Type*} [DecidableEq V]
    (src dst : A → V) :
    (directedIncidenceMatrix src dst).IsTotallyUnimodular := by
  rw [← Matrix.transpose_isTotallyUnimodular_iff]
  have htr : (directedIncidenceMatrix src dst)ᵀ =
      Matrix.of fun a v ↦ Pi.single (M := fun _ ↦ ℤ) (dst a) 1 v -
        Pi.single (M := fun _ ↦ ℤ) (src a) 1 v := by
    ext a v
    simp [directedIncidenceMatrix_apply, Pi.single_apply, eq_comm]
  rw [htr]
  exact Matrix.isTotallyUnimodular_of_single_sub_single dst src

/-- Unit `s`-to-`t` flow demand vector on vertex set `V`: `-1` at `s`, `+1` at `t` (for `s ≠ t`),
and `0` elsewhere. -/
def sToTDemand {V : Type*} [DecidableEq V] (s t : V) : V → ℤ :=
  fun v ↦ (if v = t then (1 : ℤ) else 0) - (if v = s then (1 : ℤ) else 0)

/-- Definitional unfolding of `sToTDemand`. -/
lemma sToTDemand_def {V : Type*} [DecidableEq V] (s t : V) :
    sToTDemand s t = fun v ↦ (if v = t then (1 : ℤ) else 0) - (if v = s then (1 : ℤ) else 0) :=
  rfl

/-- Coordinate evaluation of `sToTDemand`. -/
@[simp, grind =]
lemma sToTDemand_apply {V : Type*} [DecidableEq V] (s t v : V) :
    sToTDemand s t v = (if v = t then (1 : ℤ) else 0) - (if v = s then (1 : ℤ) else 0) :=
  rfl

/-- For a vector `x` in `[0, 1]^n`, integrality is equivalent to every coordinate being `0` or `1`.
-/
private lemma mem_intPoints_and_unitBox_iff {n : Type*} {x : n → ℝ} :
    ((∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ x ∈ intPoints n) ↔ ∀ i, x i = 0 ∨ x i = 1 := by
  refine ⟨fun ⟨hbox, hxZ⟩ i ↦ ?_, fun hbin ↦ ⟨fun i ↦ ?_, mem_intPoints_iff.mpr fun i ↦ ?_⟩⟩
  · obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hxZ i
    have h0 : (0 : ℤ) ≤ z := by exact_mod_cast (hz ▸ (hbox i).1)
    have h1 : z ≤ 1 := by exact_mod_cast (hz ▸ (hbox i).2)
    rcases (show z = 0 ∨ z = 1 by omega) with rfl | rfl <;> simp [← hz]
  · rcases hbin i with h0 | h1
    · simp [h0]
    · simp [h1]
  · rcases hbin i with h0 | h1
    · exact ⟨0, by simp [h0]⟩
    · exact ⟨1, by simp [h1]⟩

private lemma sInf_dotProduct_convexHull_eq {n : Type*} [Fintype n] (c : n → ℝ)
    {S : Set (n → ℝ)} (hS_ne : S.Nonempty) (hS_bdd : BddBelow ((c ⬝ᵥ ·) '' S)) :
    sInf ((c ⬝ᵥ ·) '' convexHull ℝ S) = sInf ((c ⬝ᵥ ·) '' S) := by
  have hle_hull : ∀ x ∈ convexHull ℝ S, sInf ((c ⬝ᵥ ·) '' S) ≤ c ⬝ᵥ x := by
    intro x hx
    let H : Set (n → ℝ) := {y | sInf ((c ⬝ᵥ ·) '' S) ≤ c ⬝ᵥ y}
    have hH : Convex ℝ H := fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ by
      change sInf ((c ⬝ᵥ ·) '' S) ≤ c ⬝ᵥ (a • y₁ + b • y₂)
      change sInf ((c ⬝ᵥ ·) '' S) ≤ c ⬝ᵥ y₁ at hy₁; change sInf ((c ⬝ᵥ ·) '' S) ≤ c ⬝ᵥ y₂ at hy₂
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left hy₁ ha; have h2 := mul_le_mul_of_nonneg_left hy₂ hb
      calc sInf ((c ⬝ᵥ ·) '' S) = (a + b) * sInf ((c ⬝ᵥ ·) '' S) := by rw [hab, one_mul]
        _ = a * sInf ((c ⬝ᵥ ·) '' S) + b * sInf ((c ⬝ᵥ ·) '' S) := add_mul _ _ _
        _ ≤ a * (c ⬝ᵥ y₁) + b * (c ⬝ᵥ y₂) := add_le_add h1 h2
    exact convexHull_min (fun y hy ↦ csInf_le hS_bdd ⟨y, hy, rfl⟩) hH hx
  exact le_antisymm
    (csInf_le_csInf ⟨sInf ((c ⬝ᵥ ·) '' S), by rintro _ ⟨x, hx, rfl⟩; exact hle_hull x hx⟩
      (hS_ne.image _) (Set.image_mono (subset_convexHull ℝ S)))
    (le_csInf ((hS_ne.mono (subset_convexHull ℝ S)).image _)
      (by rintro _ ⟨x, hx, rfl⟩; exact hle_hull x hx))

private lemma finite_binary_set {n : Type*} [Finite n] :
    ({x : n → ℝ | ∀ i, x i = 0 ∨ x i = 1}).Finite :=
  (Set.Finite.pi fun _ ↦ Set.toFinite _).subset
    (show {x : n → ℝ | ∀ i, x i = 0 ∨ x i = 1} ⊆
        Set.pi Set.univ fun _ : n ↦ ({(0 : ℝ), 1} : Set ℝ) from fun _ hx i _ ↦ hx i)

private lemma exists_sInf_attained_of_finite {α : Type*} {S : Set α} (hfin : S.Finite)
    (hne : S.Nonempty) (f : α → ℝ) : ∃ y ∈ S, (∀ z ∈ S, f y ≤ f z) ∧ sInf (f '' S) = f y := by
  obtain ⟨y, hy_mem, hy_min⟩ := hfin.toFinset.exists_min_image f (by simpa using hne)
  have hyS : y ∈ S := hfin.mem_toFinset.mp hy_mem
  have hmin : ∀ z ∈ S, f y ≤ f z := fun z hz ↦ hy_min z (hfin.mem_toFinset.mpr hz)
  exact ⟨y, hyS, hmin, (show IsLeast (f '' S) (f y) from
    ⟨⟨y, hyS, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact hmin z hz⟩).csInf_eq⟩

/-- **Exact LP relaxation for totally unimodular binary inequality programs**: if `E : Matrix m n ℤ`
is totally unimodular and `b : m → ℤ`, then whenever the continuous relaxation
`{x ∈ [0, 1]^n | E *ᵥ x ≤ b}` is nonempty, the infimum of `c ⬝ᵥ x` over binary feasible points
equals its infimum over the `[0, 1]^n` relaxation. -/
theorem sInf_binary_le_eq_sInf_unitBox_le {m n : Type*} [Finite m] [Fintype n]
    {E : Matrix m n ℤ} (hE : E.IsTotallyUnimodular) (b : m → ℤ) (c : n → ℝ)
    (hfeas : ∃ x : n → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
      E.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ fun j ↦ (b j : ℝ)) :
    sInf ((c ⬝ᵥ ·) '' {x : n → ℝ | (∀ i, x i = 0 ∨ x i = 1) ∧
        E.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ fun j ↦ (b j : ℝ)}) =
      sInf ((c ⬝ᵥ ·) '' {x : n → ℝ | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
        E.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ fun j ↦ (b j : ℝ)}) := by
  classical
  let E_ℝ : Matrix m n ℝ := E.map (Int.cast : ℤ → ℝ)
  let b_ℝ : m → ℝ := fun j ↦ (b j : ℝ)
  let P : Set (n → ℝ) := {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ E_ℝ *ᵥ x ≤ b_ℝ}
  let B : Set (n → ℝ) := {x | (∀ i, x i = 0 ∨ x i = 1) ∧ E_ℝ *ᵥ x ≤ b_ℝ}
  have hB_eq : P ∩ intPoints n = B := by
    ext x
    simp only [Set.mem_inter_iff, P, B, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨hbox, hEx⟩, hxZ⟩ ↦ ⟨mem_intPoints_and_unitBox_iff.mp ⟨hbox, hxZ⟩, hEx⟩,
      fun ⟨hbin, hEx⟩ ↦ ⟨⟨(mem_intPoints_and_unitBox_iff.mpr hbin).1, hEx⟩,
        (mem_intPoints_and_unitBox_iff.mpr hbin).2⟩⟩
  let A_big : Matrix (m ⊕ (n ⊕ n)) n ℤ :=
    Matrix.fromRows E (Matrix.fromRows (1 : Matrix n n ℤ) (-(1 : Matrix n n ℤ)))
  let rhs_big : m ⊕ (n ⊕ n) → ℤ := Sum.elim b (Sum.elim (fun _ ↦ (1 : ℤ)) (fun _ ↦ 0))
  have hA_tu : A_big.IsTotallyUnimodular := by
    let e : m ⊕ (n ⊕ n) → (m ⊕ n) ⊕ n := fun
      | Sum.inl j => Sum.inl (Sum.inl j) | Sum.inr (Sum.inl i) => Sum.inl (Sum.inr i)
      | Sum.inr (Sum.inr i) => Sum.inr i
    have hsub : A_big = (Matrix.fromRows (Matrix.fromRows E (1 : Matrix n n ℤ))
        (-(1 : Matrix n n ℤ))).submatrix e id := by ext r i; rcases r with j | (k | k) <;> rfl
    rw [hsub]; exact hE.fromRows_one.fromRows_neg_one.submatrix e id
  have hP_eq : P =
      (A_big.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun k ↦ (rhs_big k : ℝ)) := by
    ext x; rw [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
    simp only [P, Set.mem_ofPred_eq, Pi.le_def, Sum.forall]
    have hrow : ∀ k : m ⊕ (n ⊕ n), ((A_big.map (Int.cast : ℤ → ℝ)) *ᵥ x) k =
        match k with
        | Sum.inl j => (E_ℝ *ᵥ x) j
        | Sum.inr (Sum.inl i) => x i
        | Sum.inr (Sum.inr i) => -x i := fun k ↦ by
      rcases k with j | (i | i)
      · rfl
      · simp [A_big, Matrix.mulVec, dotProduct, Matrix.one_apply, apply_ite]
      · simp [A_big, Matrix.mulVec, dotProduct, Matrix.one_apply, apply_ite]
    simp only [hrow, rhs_big, Sum.elim_inl, Sum.elim_inr, Int.cast_one, Int.cast_zero, neg_nonpos]
    exact ⟨fun ⟨hbox, hEx⟩ ↦ ⟨hEx, fun i ↦ (hbox i).2, fun i ↦ (hbox i).1⟩,
      fun ⟨hEx, hhi, hlo⟩ ↦ ⟨fun i ↦ ⟨hlo i, hhi i⟩, hEx⟩⟩
  have hP_bdd : Bornology.IsBounded P :=
    (isCompact_univ_pi fun _ : n ↦ isCompact_Icc).isBounded.subset
      (show P ⊆ Set.pi Set.univ fun _ : n ↦ Set.Icc (0 : ℝ) 1 from fun _ ⟨hbox, _⟩ i _ ↦ hbox i)
  have hhull : convexHull ℝ B = P := by
    rw [← hB_eq, ← integerHull_def, hP_eq]
    exact hA_tu.integerHull_halfspacePolyhedron_eq rhs_big (hP_eq ▸ hP_bdd)
  have hP_ne : P.Nonempty := hfeas
  have hB_ne : B.Nonempty := convexHull_nonempty_iff.mp (hhull.symm ▸ hP_ne)
  have hB_bdd : BddBelow ((c ⬝ᵥ ·) '' B) :=
    ((finite_binary_set.subset (fun (_ : n → ℝ) (hx : _ ∈ B) ↦ hx.1)).image (c ⬝ᵥ ·)).bddBelow
  simpa only [P, B, E_ℝ, b_ℝ, hhull] using (sInf_dotProduct_convexHull_eq c hB_ne hB_bdd).symm

/-- **Exact LP relaxation for totally unimodular binary equality programs**: if `E : Matrix m n ℤ`
is totally unimodular and `d : m → ℤ`, then whenever `{x ∈ [0, 1]^n | E *ᵥ x = d}` is nonempty,
the infimum of `c ⬝ᵥ x` over binary feasible points equals its infimum over `{x ∈ [0, 1]^n |
E *ᵥ x = d}`. -/
theorem sInf_binary_eq_eq_sInf_unitBox_eq {m n : Type*} [Finite m] [Fintype n]
    {E : Matrix m n ℤ} (hE : E.IsTotallyUnimodular) (d : m → ℤ) (c : n → ℝ)
    (hfeas : ∃ x : n → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
      E.map (Int.cast : ℤ → ℝ) *ᵥ x = fun j ↦ (d j : ℝ)) :
    sInf ((c ⬝ᵥ ·) '' {x : n → ℝ | (∀ i, x i = 0 ∨ x i = 1) ∧
        E.map (Int.cast : ℤ → ℝ) *ᵥ x = fun j ↦ (d j : ℝ)}) =
      sInf ((c ⬝ᵥ ·) '' {x : n → ℝ | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
        E.map (Int.cast : ℤ → ℝ) *ᵥ x = fun j ↦ (d j : ℝ)}) := by
  let E_ℝ : Matrix m n ℝ := E.map (Int.cast : ℤ → ℝ)
  let d_ℝ : m → ℝ := fun j ↦ (d j : ℝ)
  let P : Set (n → ℝ) := {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ E_ℝ *ᵥ x = d_ℝ}
  let B : Set (n → ℝ) := {x | (∀ i, x i = 0 ∨ x i = 1) ∧ E_ℝ *ᵥ x = d_ℝ}
  have hP_box : P = {x : n → ℝ | (fun _ ↦ ((0 : ℤ) : ℝ)) ≤ x ∧ x ≤ (fun _ ↦ ((1 : ℤ) : ℝ)) ∧
      (fun j ↦ (d j : ℝ)) ≤ E_ℝ *ᵥ x ∧ E_ℝ *ᵥ x ≤ (fun j ↦ (d j : ℝ))} := by
    ext x; simp only [P, d_ℝ, Set.mem_ofPred_eq, Int.cast_zero, Int.cast_one, Pi.le_def]
    exact ⟨fun ⟨hb, hEq⟩ ↦ ⟨fun i ↦ (hb i).1, fun i ↦ (hb i).2,
        fun j ↦ (congrFun hEq j).ge, fun j ↦ (congrFun hEq j).le⟩,
      fun ⟨h0, h1, hge, hle⟩ ↦ ⟨fun i ↦ ⟨h0 i, h1 i⟩, funext fun j ↦ le_antisymm (hle j) (hge j)⟩⟩
  have hB_eq : P ∩ intPoints n = B := by
    ext x; simp only [Set.mem_inter_iff, P, B, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨hbox, hEx⟩, hxZ⟩ ↦ ⟨mem_intPoints_and_unitBox_iff.mp ⟨hbox, hxZ⟩, hEx⟩,
      fun ⟨hbin, hEx⟩ ↦ ⟨⟨(mem_intPoints_and_unitBox_iff.mpr hbin).1, hEx⟩,
        (mem_intPoints_and_unitBox_iff.mpr hbin).2⟩⟩
  have hhull : convexHull ℝ B = P := by
    rw [← hB_eq, ← integerHull_def, hP_box]
    exact hE.integerHull_box_inter_eq (fun _ ↦ 0) (fun _ ↦ 1) d d
  have hP_ne : P.Nonempty := hfeas
  have hB_ne : B.Nonempty := convexHull_nonempty_iff.mp (hhull.symm ▸ hP_ne)
  have hB_bdd : BddBelow ((c ⬝ᵥ ·) '' B) :=
    ((finite_binary_set.subset (fun (_ : n → ℝ) (hx : _ ∈ B) ↦ hx.1)).image (c ⬝ᵥ ·)).bddBelow
  simpa only [P, B, E_ℝ, d_ℝ, hhull] using (sInf_dotProduct_convexHull_eq c hB_ne hB_bdd).symm

/-- Evaluates `(directedIncidenceMatrix src dst).map Int.cast *ᵥ x` at `v` as inflow minus outflow.
-/
private lemma directedIncidenceMatrix_mulVec_apply {V A : Type*} [DecidableEq V] [Fintype A]
    (src dst : A → V) (x : A → ℝ) (v : V) :
    ((directedIncidenceMatrix src dst).map (Int.cast : ℤ → ℝ) *ᵥ x) v =
      (∑ a : A, if dst a = v then x a else 0) - ∑ a : A, if src a = v then x a else 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, directedIncidenceMatrix_apply,
    Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul]

/-- The support `{a | 0 < x a}` of a flow vector `x : A → ℝ`. -/
private noncomputable def posSupport {A : Type*} [Fintype A] (x : A → ℝ) : Finset A :=
  let _ := Classical.decPred fun a : A ↦ 0 < x a
  Finset.univ.filter fun a ↦ 0 < x a

/-- In a nonnegative `s`-to-`t` flow (`s ≠ t`), any vertex `v ≠ t` that is either `s` or receives
positive inflow must have an outgoing arc with positive flow. -/
private lemma exists_outgoing_pos_arc {V A : Type*} [DecidableEq V] [Fintype A]
    {src dst : A → V} {s t : V} {x : A → ℝ} (hx0 : ∀ a, 0 ≤ x a)
    (hflow : (directedIncidenceMatrix src dst).map (Int.cast : ℤ → ℝ) *ᵥ x =
      fun v ↦ (sToTDemand s t v : ℝ))
    {v : V} (hvt : v ≠ t) (hv : v = s ∨ ∃ a : A, dst a = v ∧ 0 < x a) :
    ∃ a : A, src a = v ∧ 0 < x a := by
  have hv_eq := congrFun hflow v
  rw [directedIncidenceMatrix_mulVec_apply, sToTDemand_apply] at hv_eq
  simp only [hvt, ↓reduceIte, Int.cast_sub, Int.cast_zero, Int.cast_ite, Int.cast_one] at hv_eq
  have hout_pos : 0 < ∑ a : A, if src a = v then x a else 0 := by
    rcases hv with rfl | ⟨a₀, hdst, hxpos⟩
    · simp only [↓reduceIte] at hv_eq
      have hin : 0 ≤ ∑ a : A, if dst a = v then x a else 0 :=
        Finset.sum_nonneg fun a _ ↦ by split_ifs <;> [exact hx0 a; exact le_rfl]
      linarith
    · have hin : 0 < ∑ a : A, if dst a = v then x a else 0 :=
        Finset.sum_pos' (fun a _ ↦ by split_ifs <;> [exact hx0 a; exact le_rfl])
          ⟨a₀, Finset.mem_univ a₀, by simp [hdst, hxpos]⟩
      by_cases hvs : v = s
      · subst hvs; simp only [↓reduceIte] at hv_eq; linarith
      · simp only [hvs, ↓reduceIte] at hv_eq; linarith
  by_contra hno
  push Not at hno
  have hout_zero : (∑ a : A, if src a = v then x a else 0) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ by
      split_ifs with hsrc
      · exact le_antisymm (hno a hsrc) (hx0 a)
      · rfl
  linarith

/-- A finite list of arcs `l` forms a directed walk from `v₀` to `v₁`. -/
private def IsArcWalk {V A : Type*} (src dst : A → V) : V → V → List A → Prop
  | v₀, v₁, [] => v₀ = v₁
  | v₀, v₁, a :: tl => src a = v₀ ∧ IsArcWalk src dst (dst a) v₁ tl

private lemma directedIncidenceMatrix_mulVec_walk {V A : Type*} [DecidableEq V] [Fintype A]
    [DecidableEq A] (src dst : A → V) :
    ∀ {l : List A} {v₀ v₁ : V}, l.Nodup → IsArcWalk src dst v₀ v₁ l →
      (directedIncidenceMatrix src dst).map (Int.cast : ℤ → ℝ) *ᵥ
        (fun a : A ↦ if a ∈ l then (1 : ℝ) else 0) = fun v ↦ (sToTDemand v₀ v₁ v : ℝ) := by
  intro l; induction l with
  | nil =>
    intro v₀ v₁ _ h; subst h; ext v
    rw [directedIncidenceMatrix_mulVec_apply, sToTDemand_apply]; simp
  | cons a tl ih =>
    intro v₀ v₁ hnd ⟨hsrc, htl⟩
    obtain ⟨ha_not, htl_nd⟩ := List.nodup_cons.mp hnd
    have hind : (fun b : A ↦ if b ∈ a :: tl then (1 : ℝ) else 0) =
        (fun b : A ↦ if b = a then (1 : ℝ) else 0) +
          (fun b : A ↦ if b ∈ tl then (1 : ℝ) else 0) := by
      ext b; simp only [List.mem_cons, Pi.add_apply]
      by_cases hba : b = a
      · subst hba; simp [ha_not]
      · simp [hba]
    have hsingle : (directedIncidenceMatrix src dst).map (Int.cast : ℤ → ℝ) *ᵥ
        (fun b : A ↦ if b = a then (1 : ℝ) else 0) =
        fun v ↦ (sToTDemand (src a) (dst a) v : ℝ) := by
      ext v; rw [directedIncidenceMatrix_mulVec_apply, sToTDemand_apply]
      have h1 : (∑ b : A, if dst b = v then (if b = a then (1 : ℝ) else 0) else 0) =
          if v = dst a then 1 else 0 := by
        rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [hba])
          (fun ha ↦ absurd (Finset.mem_univ a) ha)]
        by_cases h : dst a = v <;> simp [h, Ne.symm]
      have h2 : (∑ b : A, if src b = v then (if b = a then (1 : ℝ) else 0) else 0) =
          if v = src a then 1 else 0 := by
        rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [hba])
          (fun ha ↦ absurd (Finset.mem_univ a) ha)]
        by_cases h : src a = v <;> simp [h, Ne.symm]
      rw [h1, h2]; simp
    rw [hind, Matrix.mulVec_add, hsingle, ih htl_nd htl]
    ext v; simp only [Pi.add_apply, sToTDemand_apply, hsrc, Int.cast_sub, Int.cast_ite,
      Int.cast_one, Int.cast_zero]; ring

/-- Appending an arc `e` to a walk from `v₀` to `src e` gives a walk from `v₀` to `dst e`. -/
private lemma isArcWalk_append_singleton {V A : Type*} {src dst : A → V} {v₀ v₁ : V}
    {l : List A} {e : A} (hl : IsArcWalk src dst v₀ v₁ l) (he : src e = v₁) :
    IsArcWalk src dst v₀ (dst e) (l ++ [e]) := by
  induction l generalizing v₀ with
  | nil => exact ⟨hl ▸ he, rfl⟩
  | cons a tl ih => exact ⟨hl.1, ih hl.2⟩

/-- Splitting a walk `l₁ ++ a :: l₂` at an interior arc yields a subwalk `l₂` starting at `dst a`.
-/
private lemma isArcWalk_suffix_of_append {V A : Type*} {src dst : A → V} {v₀ v₁ : V}
    {l₁ l₂ : List A} {a : A} (hl : IsArcWalk src dst v₀ v₁ (l₁ ++ a :: l₂)) :
    IsArcWalk src dst (dst a) v₁ l₂ := by
  induction l₁ generalizing v₀ with
  | nil => exact hl.2
  | cons b tl ih => exact ih hl.2

private lemma nodup_append_singleton {α : Type*} {l : List α} {a : α}
    (hl : l.Nodup) (ha : a ∉ l) : (l ++ [a]).Nodup :=
  List.nodup_append.mpr ⟨hl, List.nodup_singleton a, fun _ hx _ hy ↦ by
    rintro rfl; simp only [List.mem_singleton] at hy; exact ha (hy ▸ hx)⟩

private lemma exists_pos_path_or_cycle {V A : Type*} [Finite V] [DecidableEq V] [Fintype A]
    [DecidableEq A] {src dst : A → V} {s t : V} (hst : s ≠ t) {x : A → ℝ} (hx0 : ∀ a, 0 ≤ x a)
    (hflow : (directedIncidenceMatrix src dst).map (Int.cast : ℤ → ℝ) *ᵥ x =
      fun v ↦ (sToTDemand s t v : ℝ)) :
    (∃ l : List A, l ≠ [] ∧ l.Nodup ∧ (∀ a ∈ l, 0 < x a) ∧
      (directedIncidenceMatrix src dst).map (Int.cast : ℤ → ℝ) *ᵥ
        (fun a : A ↦ if a ∈ l then (1 : ℝ) else 0) = fun v ↦ (sToTDemand s t v : ℝ)) ∨
    (∃ l : List A, l ≠ [] ∧ l.Nodup ∧ (∀ a ∈ l, 0 < x a) ∧
      (directedIncidenceMatrix src dst).map (Int.cast : ℤ → ℝ) *ᵥ
        (fun a : A ↦ if a ∈ l then (1 : ℝ) else 0) = 0) := by
  have : Fintype V := Fintype.ofFinite V
  let Goal := (∃ l : List A, l ≠ [] ∧ l.Nodup ∧ (∀ a ∈ l, 0 < x a) ∧
      (directedIncidenceMatrix src dst).map (Int.cast : ℤ → ℝ) *ᵥ
        (fun a : A ↦ if a ∈ l then (1 : ℝ) else 0) = fun v ↦ (sToTDemand s t v : ℝ)) ∨
    (∃ l : List A, l ≠ [] ∧ l.Nodup ∧ (∀ a ∈ l, 0 < x a) ∧
      (directedIncidenceMatrix src dst).map (Int.cast : ℤ → ℝ) *ᵥ
        (fun a : A ↦ if a ∈ l then (1 : ℝ) else 0) = 0)
  have step : ∀ (k : ℕ) (cur : V) (acc : List A),
      IsArcWalk src dst s cur acc → (s :: acc.map dst).Nodup → (∀ a ∈ acc, 0 < x a) →
      (∀ v ∈ s :: acc.map dst, v ≠ t) → (cur = s ∨ ∃ a ∈ acc, dst a = cur) →
      Fintype.card V - (s :: acc.map dst).length = k → Goal := by
    intro k; induction k with
    | zero =>
      intro _ acc _ hnd _ hnot _ hcard
      have hlen : Fintype.card V ≤ (s :: acc.map dst).length := Nat.sub_eq_zero_iff_le.mp hcard
      have hfull : (s :: acc.map dst).toFinset = Finset.univ := Finset.eq_univ_of_card _
        (le_antisymm (Finset.card_le_univ _) (List.toFinset_card_of_nodup hnd ▸ hlen))
      exact False.elim (hnot t (List.mem_toFinset.mp (hfull ▸ Finset.mem_univ t)) rfl)
    | succ k ih =>
      intro cur acc hwalk hnd hpos hnot hcur_in hcard
      have hacc_nd : acc.Nodup := List.Nodup.of_map dst (List.nodup_cons.mp hnd).2
      have hcur_mem : cur ∈ s :: acc.map dst := by
        rcases hcur_in with rfl | ⟨a, ha, rfl⟩
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem s (List.mem_map_of_mem ha)
      have hcur_cond : cur = s ∨ ∃ a : A, dst a = cur ∧ 0 < x a := by
        rcases hcur_in with rfl | ⟨a, ha, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨a, rfl, hpos a ha⟩
      obtain ⟨e, he_src, he_pos⟩ := exists_outgoing_pos_arc hx0 hflow (hnot cur hcur_mem) hcur_cond
      have hwalk_ext := isArcWalk_append_singleton hwalk he_src
      have hpos_ext : ∀ a ∈ acc ++ [e], 0 < x a := fun a ha ↦ by
        simp only [List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl <;> [exact hpos a ha; exact he_pos]
      by_cases hdst_t : dst e = t
      · have hnd_ext := nodup_append_singleton hacc_nd fun hm ↦
          hnot (dst e) (List.mem_cons_of_mem s (List.mem_map_of_mem hm)) hdst_t
        exact Or.inl ⟨acc ++ [e], by simp, hnd_ext, hpos_ext,
          directedIncidenceMatrix_mulVec_walk src dst hnd_ext (hdst_t ▸ hwalk_ext)⟩
      · by_cases hdst_mem : dst e ∈ s :: acc.map dst
        · refine Or.inr ?_
          rcases List.mem_cons.mp hdst_mem with hdst_s | hdst_map
          · have hnd_ext := nodup_append_singleton hacc_nd fun hm ↦
              (List.nodup_cons.mp hnd).1 (hdst_s ▸ List.mem_map_of_mem hm)
            refine ⟨acc ++ [e], by simp, hnd_ext, hpos_ext, ?_⟩
            rw [directedIncidenceMatrix_mulVec_walk src dst hnd_ext (hdst_s ▸ hwalk_ext)]
            ext v; simp [sToTDemand_apply]
          · obtain ⟨a₁, ha₁_mem, ha₁_dst⟩ := List.mem_map.mp hdst_map
            obtain ⟨pref, suff, rfl⟩ := List.append_of_mem ha₁_mem
            have hwalk_cyc : IsArcWalk src dst (dst e) (dst e) (suff ++ [e]) := by
              have h := isArcWalk_suffix_of_append (l₁ := pref) (a := a₁) (l₂ := suff ++ [e])
                (by simpa [List.append_assoc] using hwalk_ext)
              rw [ha₁_dst] at h; exact h
            have hnd_cyc := nodup_append_singleton
              (List.nodup_cons.mp (List.nodup_append.mp hacc_nd).2.1).2 fun hm ↦ by
                have hmap_nd := (List.nodup_cons.mp hnd).2
                rw [List.map_append, List.map_cons] at hmap_nd
                exact (List.nodup_cons.mp (List.nodup_append.mp hmap_nd).2.1).1
                  (ha₁_dst ▸ List.mem_map_of_mem hm)
            refine ⟨suff ++ [e], by simp, hnd_cyc, fun a ha ↦ ?_, ?_⟩
            · simp only [List.mem_append, List.mem_singleton] at ha
              rcases ha with ha | rfl <;> [exact hpos a (by simp [ha]); exact he_pos]
            · rw [directedIncidenceMatrix_mulVec_walk src dst hnd_cyc hwalk_cyc]
              ext v; simp [sToTDemand_apply]
        · have hnd_ext : (s :: (acc ++ [e]).map dst).Nodup := by
            rw [List.map_append, List.map_singleton, ← List.cons_append]
            exact nodup_append_singleton hnd hdst_mem
          refine ih (dst e) (acc ++ [e]) hwalk_ext hnd_ext hpos_ext (fun v hv ↦ ?_)
            (Or.inr ⟨e, by simp, rfl⟩) ?_
          · rw [List.map_append, List.map_singleton, ← List.cons_append, List.mem_append,
              List.mem_singleton] at hv
            rcases hv with hv | rfl <;> [exact hnot v hv; exact hdst_t]
          · rw [List.map_append, List.map_singleton, ← List.cons_append, List.length_append,
              List.length_singleton]; omega
  exact step (Fintype.card V - 1) s [] rfl (List.nodup_singleton s) (by simp)
    (by simp [hst]) (Or.inl rfl) (by simp)

private lemma card_posSupport_peel_lt {A : Type*} [Fintype A] [DecidableEq A]
    {x : A → ℝ} {l : List A} {a₀ : A} {scale : ℝ}
    (hx0 : ∀ a, 0 ≤ x a) (ha₀ : a₀ ∈ l) (hpos : 0 < x a₀) (hscale : 0 < scale) :
    (posSupport (scale • (x - x a₀ • fun a : A ↦ if a ∈ l then (1 : ℝ) else 0))).card <
      (posSupport x).card := by
  let p : A → ℝ := fun a ↦ if a ∈ l then 1 else 0
  let x' : A → ℝ := scale • (x - x a₀ • p)
  have hsub : posSupport x' ⊆ (posSupport x).erase a₀ := by
    intro a ha; simp only [posSupport, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · rintro rfl
      simp only [x', Pi.smul_apply, Pi.sub_apply, smul_eq_mul, p, ha₀, ↓reduceIte, mul_one,
        sub_self, mul_zero] at ha; exact lt_irrefl 0 ha
    · simp only [posSupport, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hle; push Not at hle
      have hx0a : x a = 0 := le_antisymm hle (hx0 a)
      have hpa : 0 ≤ p a := by simp only [p]; split_ifs <;> norm_num
      have hx'a : x' a ≤ 0 := by
        simp only [x', Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hx0a]
        exact mul_nonpos_of_nonneg_of_nonpos hscale.le (by nlinarith)
      linarith
  have ha₀_in : a₀ ∈ posSupport x := by
    simp only [posSupport, Finset.mem_filter, Finset.mem_univ, true_and]; exact hpos
  have h1 : (posSupport x').card ≤ (posSupport x).card - 1 := by
    simpa [Finset.card_erase_of_mem ha₀_in] using Finset.card_le_card hsub
  have hpos_card : 0 < (posSupport x).card := Finset.card_pos.mpr ⟨a₀, ha₀_in⟩
  change (posSupport x').card < (posSupport x).card
  omega

/-- **Exact nonnegative LP relaxation for the shortest path problem**: for a directed graph with
incidence matrix `E = directedIncidenceMatrix src dst`, demand `d = sToTDemand s t` (`s ≠ t`), and
nonnegative arc weights `c : A → ℝ`, if there exists a binary `s`-to-`t` flow, then the infimum of
`c ⬝ᵥ x` over binary `s`-to-`t` flows equals its infimum over nonnegative continuous `s`-to-`t`
flows (`x ≥ 0, E *ᵥ x = d`). -/
theorem sInf_binary_spp_eq_sInf_nonneg_spp {V A : Type*} [Finite V] [DecidableEq V] [Fintype A]
    (src dst : A → V) {s t : V} (hst : s ≠ t) {c : A → ℝ} (hc : ∀ a, 0 ≤ c a)
    (hfeas : ∃ x : A → ℝ, (∀ a, x a = 0 ∨ x a = 1) ∧
      (directedIncidenceMatrix src dst).map (Int.cast : ℤ → ℝ) *ᵥ x =
        fun v ↦ (sToTDemand s t v : ℝ)) :
    sInf ((c ⬝ᵥ ·) '' {x : A → ℝ | (∀ a, x a = 0 ∨ x a = 1) ∧
        (directedIncidenceMatrix src dst).map (Int.cast : ℤ → ℝ) *ᵥ x =
          fun v ↦ (sToTDemand s t v : ℝ)}) =
      sInf ((c ⬝ᵥ ·) '' {x : A → ℝ | (∀ a, 0 ≤ x a) ∧
        (directedIncidenceMatrix src dst).map (Int.cast : ℤ → ℝ) *ᵥ x =
          fun v ↦ (sToTDemand s t v : ℝ)}) := by
  classical
  let E_ℝ : Matrix V A ℝ := (directedIncidenceMatrix src dst).map (Int.cast : ℤ → ℝ)
  let d_ℝ : V → ℝ := fun v ↦ (sToTDemand s t v : ℝ)
  let B : Set (A → ℝ) := {x | (∀ a, x a = 0 ∨ x a = 1) ∧ E_ℝ *ᵥ x = d_ℝ}
  let F : Set (A → ℝ) := {x | (∀ a, 0 ≤ x a) ∧ E_ℝ *ᵥ x = d_ℝ}
  have hB_sub : B ⊆ F := fun x ⟨hbin, hEq⟩ ↦
    ⟨fun a ↦ by rcases hbin a with h0 | h1 <;> linarith, hEq⟩
  have hB_ne : B.Nonempty := hfeas
  have hB_bdd : BddBelow ((c ⬝ᵥ ·) '' B) :=
    ((finite_binary_set.subset (fun (_ : A → ℝ) (hx : _ ∈ B) ↦ hx.1)).image (c ⬝ᵥ ·)).bddBelow
  have hF_bdd : BddBelow ((c ⬝ᵥ ·) '' F) :=
    ⟨0, by rintro _ ⟨x, ⟨hx0, -⟩, rfl⟩; exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (hc a) (hx0 a)⟩
  have hpeel : ∀ (k : ℕ) (x : A → ℝ), x ∈ F → (posSupport x).card ≤ k →
      sInf ((c ⬝ᵥ ·) '' B) ≤ c ⬝ᵥ x := by
    intro k; induction k with
    | zero =>
      intro x ⟨hx0, hEq⟩ hcard
      have hxzero : x = 0 := by
        ext a; by_contra hne
        have hpos : 0 < x a := lt_of_le_of_ne (hx0 a) (Ne.symm hne)
        have : 0 < (posSupport x).card := Finset.card_pos.mpr ⟨a, by simp [posSupport, hpos]⟩
        omega
      rw [hxzero, Matrix.mulVec_zero] at hEq
      have ht := congrFun hEq t
      simp [d_ℝ, sToTDemand_apply, hst.symm] at ht
    | succ k ih =>
      intro x hxF hcard
      rcases exists_pos_path_or_cycle hst hxF.1 hxF.2 with
        ⟨l, hl_ne, -, hl_pos, hl_flow⟩ | ⟨l, hl_ne, -, hl_pos, hl_flow⟩
      · let p : A → ℝ := fun a ↦ if a ∈ l then 1 else 0
        have hp_flow : E_ℝ *ᵥ p = d_ℝ := hl_flow
        have hp_B : p ∈ B := ⟨fun a ↦ by simp only [p]; split_ifs <;> simp, hp_flow⟩
        have hinf_le_p : sInf ((c ⬝ᵥ ·) '' B) ≤ c ⬝ᵥ p := csInf_le hB_bdd ⟨p, hp_B, rfl⟩
        have hS_ne : l.toFinset.Nonempty :=
          let ⟨a, ha⟩ := List.exists_mem_of_ne_nil l hl_ne; ⟨a, List.mem_toFinset.mpr ha⟩
        obtain ⟨a₀, ha₀_mem, ha₀_min⟩ := l.toFinset.exists_min_image x hS_ne
        let ε : ℝ := x a₀; have ha₀_l : a₀ ∈ l := List.mem_toFinset.mp ha₀_mem
        have hε_pos : 0 < ε := hl_pos a₀ ha₀_l
        have hε_le : ∀ a ∈ l, ε ≤ x a := fun a ha ↦ ha₀_min a (List.mem_toFinset.mpr ha)
        by_cases hε_ge1 : 1 ≤ ε
        · refine hinf_le_p.trans (Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (hc a))
          simp only [p]; split_ifs with ha <;> [exact hε_ge1.trans (hε_le a ha); exact hxF.1 a]
        · have h1ε_pos : 0 < 1 - ε := by linarith
          let x' : A → ℝ := (1 - ε)⁻¹ • (x - ε • p)
          have hx'_nonneg : ∀ a, 0 ≤ x' a := fun a ↦ by
            simp only [x', Pi.smul_apply, Pi.sub_apply, smul_eq_mul, p]
            refine mul_nonneg (inv_nonneg.mpr h1ε_pos.le) ?_
            split_ifs with ha <;> [linarith [hε_le a ha]; linarith [hxF.1 a]]
          have hx'_flow : E_ℝ *ᵥ x' = d_ℝ := by
            simp only [x', Matrix.mulVec_smul, Matrix.mulVec_sub, hxF.2, hp_flow]
            ext v; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
            have hne : 1 - ε ≠ 0 := h1ε_pos.ne'; field_simp [hne]
          have hcard' : (posSupport x').card ≤ k := Nat.lt_succ_iff.mp
            ((card_posSupport_peel_lt hxF.1 ha₀_l hε_pos (inv_pos.mpr h1ε_pos)).trans_le hcard)
          have hih := ih x' ⟨hx'_nonneg, hx'_flow⟩ hcard'
          have hconv : c ⬝ᵥ x = ε * (c ⬝ᵥ p) + (1 - ε) * (c ⬝ᵥ x') := by
            simp only [x', dotProduct_smul, dotProduct_sub, smul_eq_mul]
            have hne : 1 - ε ≠ 0 := h1ε_pos.ne'; field_simp [hne]; ring
          rw [hconv]; nlinarith
      · let q : A → ℝ := fun a ↦ if a ∈ l then 1 else 0
        have hq_flow : E_ℝ *ᵥ q = 0 := hl_flow
        have hS_ne : l.toFinset.Nonempty :=
          let ⟨a, ha⟩ := List.exists_mem_of_ne_nil l hl_ne; ⟨a, List.mem_toFinset.mpr ha⟩
        obtain ⟨a₀, ha₀_mem, ha₀_min⟩ := l.toFinset.exists_min_image x hS_ne
        let ε : ℝ := x a₀; have ha₀_l : a₀ ∈ l := List.mem_toFinset.mp ha₀_mem
        have hε_pos : 0 < ε := hl_pos a₀ ha₀_l
        have hε_le : ∀ a ∈ l, ε ≤ x a := fun a ha ↦ ha₀_min a (List.mem_toFinset.mpr ha)
        let x' : A → ℝ := (1 : ℝ) • (x - ε • q)
        have hx'_nonneg : ∀ a, 0 ≤ x' a := fun a ↦ by
          simp only [x', one_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, q]
          split_ifs with ha <;> [linarith [hε_le a ha]; linarith [hxF.1 a]]
        have hx'_flow : E_ℝ *ᵥ x' = d_ℝ := by
          simp only [x', one_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, hxF.2, hq_flow, smul_zero,
            sub_zero]
        have hcard' : (posSupport x').card ≤ k := Nat.lt_succ_iff.mp
          ((card_posSupport_peel_lt hxF.1 ha₀_l hε_pos zero_lt_one).trans_le hcard)
        have hcq : 0 ≤ c ⬝ᵥ q := Finset.sum_nonneg fun a _ ↦ by
          simp only [q]; split_ifs <;> [exact mul_nonneg (hc a) zero_le_one; simp]
        have hle_obj : c ⬝ᵥ x' ≤ c ⬝ᵥ x := by
          simp only [x', one_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]; nlinarith
        exact (ih x' ⟨hx'_nonneg, hx'_flow⟩ hcard').trans hle_obj
  refine le_antisymm ?_ (csInf_le_csInf hF_bdd (hB_ne.image _) (Set.image_mono hB_sub))
  refine le_csInf ((hB_ne.mono hB_sub).image _) ?_
  rintro _ ⟨x, hxF, rfl⟩; exact hpeel (posSupport x).card x hxF le_rfl

end IncidenceAndTU

/-! ### 2. Interval Max-Regret Reformulation (Appendix A and Section 4.2.1) -/

section IntervalMaxRegret

/-- Worst-case cost vector `c_x` for a binary decision `x` under interval uncertainty
`[cLow, cHigh]`: entry `i` equals `cHigh i` if `x i = 1` and `cLow i` if `x i = 0`. -/
def intervalWorstCaseCost {n : Type*} (cLow cHigh x : n → ℝ) : n → ℝ :=
  fun i ↦ cLow i + x i * (cHigh i - cLow i)

lemma intervalWorstCaseCost_def {n : Type*} (cLow cHigh x : n → ℝ) :
    intervalWorstCaseCost cLow cHigh x = fun i ↦ cLow i + x i * (cHigh i - cLow i) := rfl

@[simp, grind =]
lemma intervalWorstCaseCost_apply {n : Type*} (cLow cHigh x : n → ℝ) (i : n) :
    intervalWorstCaseCost cLow cHigh x i = cLow i + x i * (cHigh i - cLow i) := rfl

private lemma dotProduct_sub_le_intervalWorstCaseCost {n : Type*} [Fintype n]
    {cLow cHigh c x y : n → ℝ} (hc : ∀ i, cLow i ≤ c i ∧ c i ≤ cHigh i)
    (hx : ∀ i, x i = 0 ∨ x i = 1) (hy : ∀ i, y i = 0 ∨ y i = 1) :
    c ⬝ᵥ x - c ⬝ᵥ y ≤ cHigh ⬝ᵥ x - intervalWorstCaseCost cLow cHigh x ⬝ᵥ y := by
  simp only [dotProduct, ← Finset.sum_sub_distrib, intervalWorstCaseCost_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have ⟨hlo, hhi⟩ := hc i
  rcases hx i with h | h <;> rcases hy i with k | k <;> simp only [h, k] <;> linarith

private lemma intervalWorstCaseCost_mem_and_dotProduct {n : Type*} [Fintype n]
    {cLow cHigh x : n → ℝ} (hle : ∀ i, cLow i ≤ cHigh i) (hx : ∀ i, x i = 0 ∨ x i = 1) :
    (∀ i, cLow i ≤ intervalWorstCaseCost cLow cHigh x i ∧
      intervalWorstCaseCost cLow cHigh x i ≤ cHigh i) ∧
    intervalWorstCaseCost cLow cHigh x ⬝ᵥ x = cHigh ⬝ᵥ x := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · rcases hx i with h | h <;>
      [simp only [intervalWorstCaseCost_apply, h]; simp only [intervalWorstCaseCost_apply, h]] <;>
      constructor <;> linarith [hle i]
  · simp only [dotProduct, intervalWorstCaseCost_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases hx i with h | h <;> simp [h]

/-- Max-regret of a decision `x` for a binary linear program `min {c ⬝ᵥ y | E *ᵥ y ≤ b, y ∈
{0, 1}^n}` under interval objective uncertainty `c ∈ [cLow, cHigh]` and interval right-hand-side
uncertainty `b ∈ [bLow, bHigh]`. -/
noncomputable def intervalBinaryMaxRegret {m n : Type*} [Fintype n]
    (E : Matrix m n ℤ) (cLow cHigh : n → ℝ) (bLow bHigh : m → ℤ) (x : n → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (c : n → ℝ) (b : m → ℝ) (y : n → ℝ),
    (∀ i, cLow i ≤ c i ∧ c i ≤ cHigh i) ∧
    (∀ j, (bLow j : ℝ) ≤ b j ∧ b j ≤ (bHigh j : ℝ)) ∧
    (∀ i, y i = 0 ∨ y i = 1) ∧
    E.map (Int.cast : ℤ → ℝ) *ᵥ y ≤ b ∧
    r = c ⬝ᵥ x - c ⬝ᵥ y}

/-- Definitional unfolding of `intervalBinaryMaxRegret`. -/
lemma intervalBinaryMaxRegret_def {m n : Type*} [Fintype n]
    (E : Matrix m n ℤ) (cLow cHigh : n → ℝ) (bLow bHigh : m → ℤ) (x : n → ℝ) :
    intervalBinaryMaxRegret E cLow cHigh bLow bHigh x =
      sSup {r : ℝ | ∃ (c : n → ℝ) (b : m → ℝ) (y : n → ℝ),
        (∀ i, cLow i ≤ c i ∧ c i ≤ cHigh i) ∧
        (∀ j, (bLow j : ℝ) ≤ b j ∧ b j ≤ (bHigh j : ℝ)) ∧
        (∀ i, y i = 0 ∨ y i = 1) ∧
        E.map (Int.cast : ℤ → ℝ) *ᵥ y ≤ b ∧
        r = c ⬝ᵥ x - c ⬝ᵥ y} :=
  rfl

/-- Equivalence between the joint supremum definition of `intervalBinaryMaxRegret` and the nested
`sSup_c (c ⬝ᵥ x - sInf_{y, b} c ⬝ᵥ y)` max-regret formula. -/
theorem intervalBinaryMaxRegret_eq_sSup_sub_sInf {m n : Type*} [Fintype n]
    (E : Matrix m n ℤ) {cLow cHigh : n → ℝ} (hc : ∀ i, cLow i ≤ cHigh i)
    {bLow bHigh : m → ℤ} (hb : ∀ j, bLow j ≤ bHigh j)
    {x : n → ℝ}
    (hfeas : ∃ y : n → ℝ, (∀ i, y i = 0 ∨ y i = 1) ∧
      E.map (Int.cast : ℤ → ℝ) *ᵥ y ≤ fun j ↦ (bHigh j : ℝ)) :
    intervalBinaryMaxRegret E cLow cHigh bLow bHigh x =
      sSup ((fun c : n → ℝ ↦ c ⬝ᵥ x -
          sInf ((c ⬝ᵥ ·) '' {y : n → ℝ | (∀ i, y i = 0 ∨ y i = 1) ∧
            ∃ b : m → ℝ, (∀ j, (bLow j : ℝ) ≤ b j ∧ b j ≤ (bHigh j : ℝ)) ∧
              E.map (Int.cast : ℤ → ℝ) *ᵥ y ≤ b})) ''
        {c : n → ℝ | ∀ i, cLow i ≤ c i ∧ c i ≤ cHigh i}) := by
  let E_ℝ : Matrix m n ℝ := E.map (Int.cast : ℤ → ℝ)
  let bHigh_ℝ : m → ℝ := fun j ↦ (bHigh j : ℝ)
  let Y : Set (n → ℝ) := {y | (∀ i, y i = 0 ∨ y i = 1) ∧
    ∃ b : m → ℝ, (∀ j, (bLow j : ℝ) ≤ b j ∧ b j ≤ bHigh_ℝ j) ∧ E_ℝ *ᵥ y ≤ b}
  let C : Set (n → ℝ) := {c | ∀ i, cLow i ≤ c i ∧ c i ≤ cHigh i}
  let S : Set ℝ := {r | ∃ (c : n → ℝ) (b : m → ℝ) (y : n → ℝ),
    (∀ i, cLow i ≤ c i ∧ c i ≤ cHigh i) ∧
    (∀ j, (bLow j : ℝ) ≤ b j ∧ b j ≤ (bHigh j : ℝ)) ∧
    (∀ i, y i = 0 ∨ y i = 1) ∧ E_ℝ *ᵥ y ≤ b ∧ r = c ⬝ᵥ x - c ⬝ᵥ y}
  have hY_ne : Y.Nonempty := let ⟨y, hb', hl⟩ := hfeas
    ⟨y, hb', bHigh_ℝ, fun j ↦ ⟨Int.cast_le.mpr (hb j), le_rfl⟩, hl⟩
  have hY_fin : Y.Finite := finite_binary_set.subset fun _ hy ↦ hy.1
  have hS_ne : S.Nonempty := let ⟨y, hb', b, hbm, hl⟩ := hY_ne
    ⟨cLow ⬝ᵥ x - cLow ⬝ᵥ y, cLow, b, y, fun i ↦ ⟨le_rfl, hc i⟩, hbm, hb', hl, rfl⟩
  let M : ℝ := ∑ i : n, (|cLow i| + |cHigh i|) * (|x i| + 1)
  have hbound_c : ∀ c ∈ C, ∀ y ∈ Y, c ⬝ᵥ x - c ⬝ᵥ y ≤ M := by
    intro c hc_mem y hy_mem
    simp only [dotProduct, ← Finset.sum_sub_distrib, M]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hci : |c i| ≤ |cLow i| + |cHigh i| := by
      have ⟨h1, h2⟩ := hc_mem i; rw [abs_le]
      constructor <;> linarith [neg_abs_le (cLow i), le_abs_self (cHigh i), abs_nonneg (cLow i),
        abs_nonneg (cHigh i)]
    have hyi : |y i| ≤ 1 := by
      rcases hy_mem.1 i with h0 | h1
      · simp [h0]
      · simp [h1]
    calc c i * x i - c i * y i ≤ |c i * x i - c i * y i| := le_abs_self _
      _ ≤ |c i * x i| + |c i * y i| := abs_sub _ _
      _ = |c i| * |x i| + |c i| * |y i| := by rw [abs_mul, abs_mul]
      _ ≤ (|cLow i| + |cHigh i|) * |x i| + (|cLow i| + |cHigh i|) * 1 := by gcongr
      _ = (|cLow i| + |cHigh i|) * (|x i| + 1) := by ring
  have hS_bdd : BddAbove S := ⟨M, by
    rintro r ⟨c, b, y, hc_mem, hb_mem, hy_bin, hy_le, rfl⟩
    exact hbound_c c hc_mem y ⟨hy_bin, b, hb_mem, hy_le⟩⟩
  have hN_bdd : BddAbove ((fun c : n → ℝ ↦ c ⬝ᵥ x - sInf ((c ⬝ᵥ ·) '' Y)) '' C) := ⟨M, by
    rintro _ ⟨c, hc_mem, rfl⟩; dsimp only
    obtain ⟨y, hy_mem, -, hinf⟩ := exists_sInf_attained_of_finite hY_fin hY_ne (c ⬝ᵥ ·)
    rw [hinf]; exact hbound_c c hc_mem y hy_mem⟩
  have hC_ne : C.Nonempty := ⟨cLow, fun i ↦ ⟨le_rfl, hc i⟩⟩
  change sSup S = sSup ((fun c : n → ℝ ↦ c ⬝ᵥ x - sInf ((c ⬝ᵥ ·) '' Y)) '' C)
  refine le_antisymm (csSup_le hS_ne ?_) (csSup_le (hC_ne.image _) ?_)
  · rintro r ⟨c, b, y, hc_mem, hb_mem, hy_bin, hy_le, rfl⟩
    have hinf_le := csInf_le (hY_fin.image (c ⬝ᵥ ·)).bddBelow ⟨y, ⟨hy_bin, b, hb_mem, hy_le⟩, rfl⟩
    exact (show c ⬝ᵥ x - c ⬝ᵥ y ≤ c ⬝ᵥ x - sInf ((c ⬝ᵥ ·) '' Y) by linarith).trans
      (le_csSup hN_bdd ⟨c, hc_mem, rfl⟩)
  · rintro _ ⟨c, hc_mem, rfl⟩; dsimp only
    obtain ⟨y, ⟨hy_bin, b, hb_mem, hy_le⟩, -, hinf⟩ :=
      exists_sInf_attained_of_finite hY_fin hY_ne (c ⬝ᵥ ·)
    rw [hinf]; exact le_csSup hS_bdd ⟨c, b, y, hc_mem, hb_mem, hy_bin, hy_le, rfl⟩

/-- **Interval max-regret LP-dual reformulation**: for a totally
unimodular matrix `E : Matrix m n ℤ`, integer right-hand-side bounds `bLow ≤ bHigh`, real objective
bounds `cLow ≤ cHigh`, and binary `x ∈ {0, 1}^n`, assuming `{y ∈ {0, 1}^n | E *ᵥ y ≤ bHigh}` is
nonempty, the interval max-regret equals the dual LP infimum over nonpositive multipliers
`z₁ ≤ 0, z₂ ≤ 0` with `Eᵀ *ᵥ z₁ + z₂ ≤ intervalWorstCaseCost cLow cHigh x` and right-hand-side
bound `bHigh`. -/
theorem intervalBinaryMaxRegret_eq_sInf_dual {m n : Type*} [Fintype m] [Fintype n]
    {E : Matrix m n ℤ} (hE : E.IsTotallyUnimodular)
    {cLow cHigh : n → ℝ} (hc : ∀ i, cLow i ≤ cHigh i)
    {bLow bHigh : m → ℤ} (hb : ∀ j, bLow j ≤ bHigh j)
    {x : n → ℝ} (hx : ∀ i, x i = 0 ∨ x i = 1)
    (hfeas : ∃ y : n → ℝ, (∀ i, y i = 0 ∨ y i = 1) ∧
      E.map (Int.cast : ℤ → ℝ) *ᵥ y ≤ fun j ↦ (bHigh j : ℝ)) :
    intervalBinaryMaxRegret E cLow cHigh bLow bHigh x =
      sInf {val : ℝ | ∃ (z₁ : m → ℝ) (z₂ : n → ℝ),
        (∀ j, z₁ j ≤ 0) ∧ (∀ i, z₂ i ≤ 0) ∧
        (E.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ z₁ + z₂ ≤ intervalWorstCaseCost cLow cHigh x ∧
        val = cHigh ⬝ᵥ x - ((fun j ↦ (bHigh j : ℝ)) ⬝ᵥ z₁ + (fun _ ↦ (1 : ℝ)) ⬝ᵥ z₂)} := by
  classical
  let E_ℝ : Matrix m n ℝ := E.map (Int.cast : ℤ → ℝ)
  let bHigh_ℝ : m → ℝ := fun j ↦ (bHigh j : ℝ)
  let c_x : n → ℝ := intervalWorstCaseCost cLow cHigh x
  let B : Set (n → ℝ) := {y | (∀ i, y i = 0 ∨ y i = 1) ∧ E_ℝ *ᵥ y ≤ bHigh_ℝ}
  let P : Set (n → ℝ) := {y | (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ E_ℝ *ᵥ y ≤ bHigh_ℝ}
  have hB_fin : B.Finite := finite_binary_set.subset fun _ hy ↦ hy.1
  have hstep1 : intervalBinaryMaxRegret E cLow cHigh bLow bHigh x =
      cHigh ⬝ᵥ x - sInf ((c_x ⬝ᵥ ·) '' B) := by
    obtain ⟨y₀, hy₀_mem, hy₀_min, hinf⟩ := exists_sInf_attained_of_finite hB_fin hfeas (c_x ⬝ᵥ ·)
    rw [intervalBinaryMaxRegret_def, hinf]
    have ⟨hcx_mem, hcx_dot⟩ := intervalWorstCaseCost_mem_and_dotProduct hc hx
    refine IsGreatest.csSup_eq ⟨⟨c_x, bHigh_ℝ, y₀, hcx_mem,
      fun j ↦ ⟨Int.cast_le.mpr (hb j), le_rfl⟩, hy₀_mem.1, hy₀_mem.2, by rw [hcx_dot]⟩, ?_⟩
    rintro r ⟨c, b, y, hc_mem, hb_mem, hy_bin, hy_le, rfl⟩
    linarith [dotProduct_sub_le_intervalWorstCaseCost hc_mem hx hy_bin,
      hy₀_min y ⟨hy_bin, fun j ↦ (hy_le j).trans (hb_mem j).2⟩]
  have hP_feas : ∃ y : n → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ E_ℝ *ᵥ y ≤ bHigh_ℝ := by
    obtain ⟨y, hy_bin, hy_le⟩ := hfeas
    exact ⟨y, fun i ↦ by rcases hy_bin i with h0 | h1 <;> constructor <;> linarith, hy_le⟩
  have hstep2 : sInf ((c_x ⬝ᵥ ·) '' B) = sInf ((c_x ⬝ᵥ ·) '' P) :=
    sInf_binary_le_eq_sInf_unitBox_le hE bHigh c_x hP_feas
  let A_lp : Matrix (m ⊕ n) n ℝ := Matrix.fromRows (-E_ℝ) (-(1 : Matrix n n ℝ))
  let b_lp : m ⊕ n → ℝ := Sum.elim (-bHigh_ℝ) (fun _ ↦ (-1 : ℝ))
  have hprimal_iff : ∀ y : n → ℝ, LinearProgramming.IsIneqPrimalFeasible A_lp b_lp y ↔ y ∈ P := by
    intro y; rw [LinearProgramming.isIneqPrimalFeasible_iff]
    simp only [P, Set.mem_ofPred_eq, Sum.forall]
    have hmul : ∀ k : m ⊕ n, (A_lp *ᵥ y) k =
        match k with | Sum.inl j => -(E_ℝ *ᵥ y) j | Sum.inr i => -y i := fun k ↦ by
      cases k <;> simp [A_lp, Matrix.mulVec, dotProduct, Matrix.one_apply, apply_ite]
    simp only [hmul, b_lp, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, neg_le_neg_iff]
    exact ⟨fun ⟨⟨hEy, hy1⟩, hy0⟩ ↦ ⟨fun i ↦ ⟨hy0 i, hy1 i⟩, hEy⟩,
      fun ⟨hbox, hEy⟩ ↦ ⟨⟨hEy, fun i ↦ (hbox i).2⟩, fun i ↦ (hbox i).1⟩⟩
  have hD_lp_feas : ∃ w, LinearProgramming.IsIneqDualFeasible A_lp c_x w := by
    let w : m ⊕ n → ℝ := Sum.elim 0 (fun i ↦ max 0 (-c_x i))
    refine ⟨w, fun i ↦ ?_, fun k ↦ by cases k <;> simp [w]⟩
    have htr : (A_lpᵀ *ᵥ w) i = -max 0 (-c_x i) := by
      simp [A_lp, w, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply, apply_ite]
    rw [htr]; linarith [le_max_right (0 : ℝ) (-c_x i)]
  obtain ⟨y_opt, w_opt, hy_opt, hw_opt, hgap⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible
      (let ⟨y, hy⟩ := hP_feas; ⟨y, (hprimal_iff y).mpr hy⟩) hD_lp_feas
  have hP_sInf : sInf ((c_x ⬝ᵥ ·) '' P) = c_x ⬝ᵥ y_opt := by
    have hset : {y' : n → ℝ | LinearProgramming.IsIneqPrimalFeasible A_lp b_lp y'} = P :=
      Set.ext hprimal_iff
    rw [← hset, ← hy_opt.dotProduct_eq_sInf]
  have hdual_trans : ∀ (z₁ : m → ℝ) (z₂ : n → ℝ),
      ((∀ j, z₁ j ≤ 0) ∧ (∀ i, z₂ i ≤ 0) ∧ E_ℝᵀ *ᵥ z₁ + z₂ ≤ c_x) ↔
      LinearProgramming.IsIneqDualFeasible A_lp c_x (Sum.elim (-z₁) (-z₂)) := by
    intro z₁ z₂; rw [LinearProgramming.isIneqDualFeasible_iff]
    have hmul : ∀ i : n, (A_lpᵀ *ᵥ Sum.elim (-z₁) (-z₂)) i = (E_ℝᵀ *ᵥ z₁ + z₂) i := fun i ↦ by
      simp [A_lp, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply, apply_ite]
    simp only [hmul, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Left.nonneg_neg_iff]
    exact ⟨fun ⟨h1, h2, hle⟩ ↦ ⟨hle, h1, h2⟩, fun ⟨hle, h1, h2⟩ ↦ ⟨h1, h2, hle⟩⟩
  have hdual_obj : ∀ (z₁ : m → ℝ) (z₂ : n → ℝ),
      b_lp ⬝ᵥ Sum.elim (-z₁) (-z₂) = bHigh_ℝ ⬝ᵥ z₁ + (fun _ ↦ (1 : ℝ)) ⬝ᵥ z₂ := fun z₁ z₂ ↦ by
    simp [b_lp, dotProduct, Fintype.sum_sum_type]
  have hleast : IsLeast {val : ℝ | ∃ (z₁ : m → ℝ) (z₂ : n → ℝ),
      (∀ j, z₁ j ≤ 0) ∧ (∀ i, z₂ i ≤ 0) ∧ E_ℝᵀ *ᵥ z₁ + z₂ ≤ c_x ∧
      val = cHigh ⬝ᵥ x - (bHigh_ℝ ⬝ᵥ z₁ + (fun _ ↦ (1 : ℝ)) ⬝ᵥ z₂)}
      (cHigh ⬝ᵥ x - b_lp ⬝ᵥ w_opt) := by
    let z₁_opt : m → ℝ := fun j ↦ -w_opt (Sum.inl j)
    let z₂_opt : n → ℝ := fun i ↦ -w_opt (Sum.inr i)
    have hw_eq : Sum.elim (-z₁_opt) (-z₂_opt) = w_opt := by ext k; cases k <;> simp [z₁_opt, z₂_opt]
    have ⟨hz1, hz2, hle⟩ := (hdual_trans z₁_opt z₂_opt).mpr (hw_eq ▸ hw_opt.isIneqDualFeasible)
    refine ⟨⟨z₁_opt, z₂_opt, hz1, hz2, hle, by rw [← hdual_obj, hw_eq]⟩, ?_⟩
    rintro val ⟨z₁, z₂, hz1', hz2', hle', rfl⟩
    have hopt_ge := hw_opt.dotProduct_le ((hdual_trans z₁ z₂).mp ⟨hz1', hz2', hle'⟩)
    rw [hdual_obj] at hopt_ge; linarith
  rw [hstep1, hstep2, hP_sInf, hgap]; exact hleast.csInf_eq.symm

/-- **Counterexample for lower-bound RHS in interval max-regret duality**: using `bLow` for `bHigh`
in the dual objective fails even on a `1 × 1` totally unimodular instance (`E = 1`, `bLow = 0`,
`bHigh = 1`, `cLow = cHigh = -1`, `x = 0`), where true `intervalBinaryMaxRegret` is `1` while the
`bLow`-formula yields `0`. -/
theorem counterexample_thm_maxRegretRef_bLow :
    let E : Matrix (Fin 1) (Fin 1) ℤ := 1
    let cLow : Fin 1 → ℝ := fun _ ↦ -1; let cHigh : Fin 1 → ℝ := fun _ ↦ -1
    let bLow : Fin 1 → ℤ := fun _ ↦ 0; let bHigh : Fin 1 → ℤ := fun _ ↦ 1
    let x : Fin 1 → ℝ := fun _ ↦ 0
    E.IsTotallyUnimodular ∧ (∀ i, cLow i ≤ cHigh i) ∧ (∀ j, bLow j ≤ bHigh j) ∧
    (∀ i, x i = 0 ∨ x i = 1) ∧
    (∃ y : Fin 1 → ℝ, (∀ i, y i = 0 ∨ y i = 1) ∧
      E.map (Int.cast : ℤ → ℝ) *ᵥ y ≤ fun j ↦ (bHigh j : ℝ)) ∧
    intervalBinaryMaxRegret E cLow cHigh bLow bHigh x = 1 ∧
    sInf {val : ℝ | ∃ (z₁ : Fin 1 → ℝ) (z₂ : Fin 1 → ℝ),
      (∀ j, z₁ j ≤ 0) ∧ (∀ i, z₂ i ≤ 0) ∧
      (E.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ z₁ + z₂ ≤ intervalWorstCaseCost cLow cHigh x ∧
      val = cHigh ⬝ᵥ x - ((fun j ↦ (bLow j : ℝ)) ⬝ᵥ z₁ + (fun _ ↦ (1 : ℝ)) ⬝ᵥ z₂)} = 0 := by
  refine ⟨Matrix.one_isTotallyUnimodular, fun _ ↦ le_rfl, fun _ ↦ zero_le_one,
    fun _ ↦ Or.inl rfl, ⟨fun _ ↦ 1, fun _ ↦ Or.inr rfl, fun j ↦ by simp⟩, ?_, ?_⟩
  · rw [intervalBinaryMaxRegret_eq_sInf_dual Matrix.one_isTotallyUnimodular
      (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one) (fun _ ↦ Or.inl rfl)
      ⟨fun _ ↦ 1, fun _ ↦ Or.inr rfl, fun j ↦ by simp⟩]
    refine IsLeast.csInf_eq ⟨⟨fun _ ↦ -1, fun _ ↦ 0, fun _ ↦ by norm_num, fun _ ↦ le_rfl,
      fun i ↦ by fin_cases i; simp [intervalWorstCaseCost_apply], by simp [dotProduct]⟩, ?_⟩
    rintro val ⟨z₁, z₂, _, _, hle, rfl⟩
    have h0 := hle 0
    simp only [Pi.add_apply, intervalWorstCaseCost_apply, zero_mul, add_zero, Matrix.mulVec,
      dotProduct, Fin.sum_univ_one, Matrix.transpose_apply, Matrix.map_apply, Matrix.one_apply_eq,
      Int.cast_one, one_mul] at h0
    simp only [dotProduct, Fin.sum_univ_one, Int.cast_one, mul_zero, one_mul, zero_sub]; linarith
  · refine IsLeast.csInf_eq ⟨⟨fun _ ↦ -1, fun _ ↦ 0, fun _ ↦ by norm_num, fun _ ↦ le_rfl,
      fun i ↦ by fin_cases i; simp [intervalWorstCaseCost_apply], by simp [dotProduct]⟩, ?_⟩
    rintro val ⟨z₁, z₂, _, hz2, _, rfl⟩
    have h2 := hz2 0
    simp only [dotProduct, Fin.sum_univ_one, Int.cast_zero, zero_mul, mul_zero, one_mul,
      zero_add, zero_sub]; linarith

/-- **Counterexample for unconstrained dual sign in interval max-regret duality**: omitting the sign
restriction `z ≤ 0` makes the stated dual minimization unbounded below on a `1 × 1` totally
unimodular instance (`E = -1`, `bLow = bHigh = 1`, `cLow = cHigh = 0`, `x = 0`), whereas true
`intervalBinaryMaxRegret` is `0`. -/
theorem counterexample_thm_maxRegretRef_unconstrained_z :
    let E : Matrix (Fin 1) (Fin 1) ℤ := -(1 : Matrix (Fin 1) (Fin 1) ℤ)
    let cLow : Fin 1 → ℝ := fun _ ↦ 0; let cHigh : Fin 1 → ℝ := fun _ ↦ 0
    let bLow : Fin 1 → ℤ := fun _ ↦ 1; let bHigh : Fin 1 → ℤ := fun _ ↦ 1
    let x : Fin 1 → ℝ := fun _ ↦ 0
    E.IsTotallyUnimodular ∧ (∀ i, cLow i ≤ cHigh i) ∧ (∀ j, bLow j ≤ bHigh j) ∧
    (∀ i, x i = 0 ∨ x i = 1) ∧
    (∃ y : Fin 1 → ℝ, (∀ i, y i = 0 ∨ y i = 1) ∧
      E.map (Int.cast : ℤ → ℝ) *ᵥ y ≤ fun j ↦ (bHigh j : ℝ)) ∧
    intervalBinaryMaxRegret E cLow cHigh bLow bHigh x = 0 ∧
    ∀ M : ℝ, ∃ (z₁ : Fin 1 → ℝ) (z₂ : Fin 1 → ℝ),
      (E.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ z₁ + z₂ ≤ intervalWorstCaseCost cLow cHigh x ∧
      cHigh ⬝ᵥ x - ((fun j ↦ (bHigh j : ℝ)) ⬝ᵥ z₁ + (fun _ ↦ (1 : ℝ)) ⬝ᵥ z₂) < M := by
  have hE : (-(1 : Matrix (Fin 1) (Fin 1) ℤ)).IsTotallyUnimodular :=
    Matrix.one_isTotallyUnimodular.neg
  have hfeas : ∃ y : Fin 1 → ℝ, (∀ i, y i = 0 ∨ y i = 1) ∧
      (-(1 : Matrix (Fin 1) (Fin 1) ℤ)).map (Int.cast : ℤ → ℝ) *ᵥ y ≤ fun _ ↦ ((1 : ℤ) : ℝ) :=
    ⟨fun _ ↦ 0, fun _ ↦ Or.inl rfl, fun j ↦ by simp [Matrix.mulVec, dotProduct]⟩
  refine ⟨hE, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ Or.inl rfl, hfeas, ?_, ?_⟩
  · rw [intervalBinaryMaxRegret_eq_sInf_dual hE (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
      (fun _ ↦ Or.inl rfl) hfeas]
    refine IsLeast.csInf_eq ⟨⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ le_rfl, fun _ ↦ le_rfl,
      fun i ↦ by fin_cases i; simp [Matrix.mulVec, dotProduct, intervalWorstCaseCost_apply],
      by simp [dotProduct]⟩, ?_⟩
    rintro val ⟨z₁, z₂, hz1, hz2, _, rfl⟩
    have h1 := hz1 0; have h2 := hz2 0
    simp only [dotProduct, Fin.sum_univ_one, Int.cast_one, mul_zero, one_mul, zero_sub]; linarith
  · intro M; let t : ℝ := max 1 (1 - M)
    refine ⟨fun _ ↦ t, fun _ ↦ 0, fun i ↦ ?_, ?_⟩
    · fin_cases i
      have h1 : ((-(1 : Matrix (Fin 1) (Fin 1) ℤ)) 0 0 : ℤ) = -1 := rfl
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.transpose_apply,
        Matrix.map_apply, add_zero, intervalWorstCaseCost_apply, zero_mul]
      have hval : ((-(1 : Matrix (Fin 1) (Fin 1) ℤ)) 0 0 : ℝ) * t = -t := by rw [h1]; norm_num
      change ((-(1 : Matrix (Fin 1) (Fin 1) ℤ)) 0 0 : ℝ) * t ≤ 0
      rw [hval]; linarith [le_max_left (1 : ℝ) (1 - M)]
    · simp only [dotProduct, Fin.sum_univ_one, Int.cast_one, mul_zero, one_mul, add_zero, zero_sub]
      linarith [le_max_right (1 : ℝ) (1 - M)]

/-- Interval max-regret of a binary vector `x` for the shortest path problem with incidence matrix
`E`, demand `d`, and interval arc weights `[cLow, cHigh]`. -/
noncomputable def sppIntervalMaxRegret {V A : Type*} [Fintype A]
    (E : Matrix V A ℤ) (d : V → ℤ) (cLow cHigh x : A → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (c y : A → ℝ),
    (∀ a, cLow a ≤ c a ∧ c a ≤ cHigh a) ∧
    (∀ a, y a = 0 ∨ y a = 1) ∧
    E.map (Int.cast : ℤ → ℝ) *ᵥ y = (fun v ↦ (d v : ℝ)) ∧
    r = c ⬝ᵥ x - c ⬝ᵥ y}

/-- Definitional unfolding of `sppIntervalMaxRegret`. -/
lemma sppIntervalMaxRegret_def {V A : Type*} [Fintype A]
    (E : Matrix V A ℤ) (d : V → ℤ) (cLow cHigh x : A → ℝ) :
    sppIntervalMaxRegret E d cLow cHigh x =
      sSup {r : ℝ | ∃ (c y : A → ℝ),
        (∀ a, cLow a ≤ c a ∧ c a ≤ cHigh a) ∧
        (∀ a, y a = 0 ∨ y a = 1) ∧
        E.map (Int.cast : ℤ → ℝ) *ᵥ y = (fun v ↦ (d v : ℝ)) ∧
        r = c ⬝ᵥ x - c ⬝ᵥ y} :=
  rfl

/-- **Karasan–Pinar–Yaman SPP max-regret dual reformulation**: for a directed graph
with `s ≠ t`, nonnegative interval arc weights `0 ≤ cLow ≤ cHigh`, and a binary vector `x`,
assuming a binary `s`-to-`t` path exists, `sppIntervalMaxRegret` equals the dual LP infimum
`inf {cHigh ⬝ᵥ x - d ⬝ᵥ z | Eᵀ *ᵥ z ≤ intervalWorstCaseCost cLow cHigh x}`. -/
theorem sppIntervalMaxRegret_eq_sInf_dual {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]
    (src dst : A → V) {s t : V} (hst : s ≠ t)
    {cLow cHigh : A → ℝ} (hc0 : ∀ a, 0 ≤ cLow a) (hc : ∀ a, cLow a ≤ cHigh a)
    {x : A → ℝ} (hx : ∀ a, x a = 0 ∨ x a = 1)
    (hfeas : ∃ y : A → ℝ, (∀ a, y a = 0 ∨ y a = 1) ∧
      (directedIncidenceMatrix src dst).map (Int.cast : ℤ → ℝ) *ᵥ y =
        fun v ↦ (sToTDemand s t v : ℝ)) :
    sppIntervalMaxRegret (directedIncidenceMatrix src dst) (sToTDemand s t) cLow cHigh x =
      sInf {val : ℝ | ∃ z : V → ℝ,
        ((directedIncidenceMatrix src dst).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ z ≤
          intervalWorstCaseCost cLow cHigh x ∧
        val = cHigh ⬝ᵥ x - (fun v ↦ (sToTDemand s t v : ℝ)) ⬝ᵥ z} := by
  let E := directedIncidenceMatrix src dst; let d := sToTDemand s t
  let E_ℝ : Matrix V A ℝ := E.map (Int.cast : ℤ → ℝ); let d_ℝ : V → ℝ := fun v ↦ (d v : ℝ)
  let c_x : A → ℝ := intervalWorstCaseCost cLow cHigh x
  let B : Set (A → ℝ) := {y | (∀ a, y a = 0 ∨ y a = 1) ∧ E_ℝ *ᵥ y = d_ℝ}
  let F : Set (A → ℝ) := {y | (∀ a, 0 ≤ y a) ∧ E_ℝ *ᵥ y = d_ℝ}
  have hB_fin : B.Finite := finite_binary_set.subset fun (_ : A → ℝ) (hy : _ ∈ B) ↦ hy.1
  have ⟨hcx_mem, hcx_dot⟩ := intervalWorstCaseCost_mem_and_dotProduct hc hx
  have hcx_nonneg : ∀ a, 0 ≤ c_x a := fun a ↦ (hc0 a).trans (hcx_mem a).1
  have hstep1 : sppIntervalMaxRegret E d cLow cHigh x = cHigh ⬝ᵥ x - sInf ((c_x ⬝ᵥ ·) '' B) := by
    obtain ⟨y₀, hy₀_mem, hy₀_min, hinf⟩ := exists_sInf_attained_of_finite hB_fin hfeas (c_x ⬝ᵥ ·)
    rw [sppIntervalMaxRegret_def, hinf]
    refine IsGreatest.csSup_eq ⟨⟨c_x, y₀, hcx_mem, hy₀_mem.1, hy₀_mem.2, by rw [hcx_dot]⟩, ?_⟩
    rintro r ⟨c, y, hc_mem, hy_bin, hy_eq, rfl⟩
    linarith [dotProduct_sub_le_intervalWorstCaseCost hc_mem hx hy_bin, hy₀_min y ⟨hy_bin, hy_eq⟩]
  have hstep2 : sInf ((c_x ⬝ᵥ ·) '' B) = sInf ((c_x ⬝ᵥ ·) '' F) :=
    sInf_binary_spp_eq_sInf_nonneg_spp src dst hst hcx_nonneg hfeas
  have hP_std : ∃ y, LinearProgramming.IsPrimalFeasible E_ℝ d_ℝ y :=
    let ⟨y, hy_bin, hy_eq⟩ := hfeas
    ⟨y, hy_eq, fun a ↦ by rcases hy_bin a with h0 | h1 <;> linarith⟩
  obtain ⟨y_opt, z_opt, hy_opt, hz_opt, hgap⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_of_feasible hP_std
      ⟨0, fun a ↦ by simpa using hcx_nonneg a⟩
  have hF_sInf : sInf ((c_x ⬝ᵥ ·) '' F) = c_x ⬝ᵥ y_opt := by
    have hset : {y' : A → ℝ | LinearProgramming.IsPrimalFeasible E_ℝ d_ℝ y'} = F := by
      ext y; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
    rw [← hset]
    exact (show IsLeast ((c_x ⬝ᵥ ·) '' {y' | LinearProgramming.IsPrimalFeasible E_ℝ d_ℝ y'})
      (c_x ⬝ᵥ y_opt) from ⟨⟨y_opt, hy_opt.isPrimalFeasible, rfl⟩,
        by rintro _ ⟨y', hy', rfl⟩; exact hy_opt.le_dotProduct hy'⟩).csInf_eq
  rw [hstep1, hstep2, hF_sInf, hgap]
  exact (show IsLeast {val : ℝ | ∃ z : V → ℝ, E_ℝᵀ *ᵥ z ≤ c_x ∧ val = cHigh ⬝ᵥ x - d_ℝ ⬝ᵥ z}
    (cHigh ⬝ᵥ x - d_ℝ ⬝ᵥ z_opt) from
    ⟨⟨z_opt, hz_opt.isDualFeasible, rfl⟩,
      by rintro val ⟨z, hz, rfl⟩; linarith [hz_opt.dotProduct_le hz]⟩).csInf_eq.symm

end IntervalMaxRegret

/-! ### 3. Structured Box and Correlated Interval Uncertainty (Section 4.2) -/

section BoxAndCorrelated

/-- The `ℓ∞` unit box `U_Box = {u : q → ℝ | ∀ j, |u j| ≤ 1}`. -/
def unitBox (q : Type*) : Set (q → ℝ) :=
  {u | ∀ j, |u j| ≤ 1}

/-- Definitional unfolding of `unitBox`. -/
lemma unitBox_def (q : Type*) : unitBox q = {u | ∀ j, |u j| ≤ 1} :=
  rfl

/-- Membership characterization for `unitBox`. -/
@[simp, grind =]
lemma mem_unitBox_iff {q : Type*} {u : q → ℝ} : u ∈ unitBox q ↔ ∀ j, |u j| ≤ 1 :=
  Iff.rfl

/-- Support function of the unit `ℓ∞`-box: `sup {g ⬝ᵥ u | u ∈ unitBox q} = ∑ j, |g j|`. -/
theorem sSup_unitBox_dotProduct_eq_sum_abs {q : Type*} [Fintype q] (g : q → ℝ) :
    sSup ((g ⬝ᵥ ·) '' unitBox q) = ∑ j : q, |g j| := by
  classical
  let u_star : q → ℝ := fun j ↦ if 0 ≤ g j then 1 else -1
  have hu_mem : u_star ∈ unitBox q := fun j ↦ by simp only [u_star]; split_ifs <;> norm_num
  have hu_val : g ⬝ᵥ u_star = ∑ j : q, |g j| := by
    simp only [dotProduct, u_star]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · rw [mul_neg_one, abs_of_neg (not_le.mp h)]
  refine IsGreatest.csSup_eq ⟨⟨u_star, hu_mem, hu_val⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc
    g j * u j ≤ |g j * u j| := le_abs_self _
    _ = |g j| * |u j| := abs_mul _ _
    _ ≤ |g j| * 1 := mul_le_mul_of_nonneg_left (hu j) (abs_nonneg _)
    _ = |g j| := mul_one _

/-- Minimum of a linear functional over the unit `ℓ∞`-box:
`inf {g ⬝ᵥ u | u ∈ unitBox q} = -∑ j, |g j|`. -/
theorem sInf_unitBox_dotProduct_eq_neg_sum_abs {q : Type*} [Fintype q] (g : q → ℝ) :
    sInf ((g ⬝ᵥ ·) '' unitBox q) = -∑ j : q, |g j| := by
  classical
  let u_star : q → ℝ := fun j ↦ if 0 ≤ g j then -1 else 1
  refine IsLeast.csInf_eq ⟨⟨u_star, fun j ↦ by simp only [u_star]; split_ifs <;> norm_num, ?_⟩, ?_⟩
  · simp only [dotProduct, u_star, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h
    · rw [mul_neg_one, abs_of_nonneg h]
    · rw [mul_one, abs_of_neg (not_le.mp h), neg_neg]
  · rintro _ ⟨u, hu, rfl⟩
    simp only [dotProduct, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h1 : -(g j * u j) ≤ |g j| := calc
      -(g j * u j) ≤ |g j * u j| := neg_le_abs _
      _ = |g j| * |u j| := abs_mul _ _
      _ ≤ |g j| * 1 := mul_le_mul_of_nonneg_left (hu j) (abs_nonneg _)
      _ = |g j| := mul_one _
    linarith

private lemma affine_cost_dotProduct {A q : Type*} [Fintype A] [Fintype q]
    (c0 x : A → ℝ) (C : Matrix A q ℝ) (u : q → ℝ) :
    (c0 + C *ᵥ u) ⬝ᵥ x = c0 ⬝ᵥ x + (Cᵀ *ᵥ x) ⬝ᵥ u := by
  rw [add_dotProduct, dotProduct_comm (C *ᵥ u) x, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]

/-- Worst-case cost under correlated interval uncertainty (`C ≥ 0, x ≥ 0`):
`sup_{u ∈ unitBox q} (c0 + C *ᵥ u) ⬝ᵥ x = (c0 + C *ᵥ 1) ⬝ᵥ x`. -/
theorem sSup_unitBox_correlated_eq {A q : Type*} [Fintype A] [Fintype q]
    (c0 : A → ℝ) {C : Matrix A q ℝ} (hC : ∀ a j, 0 ≤ C a j)
    {x : A → ℝ} (hx : ∀ a, 0 ≤ x a) :
    sSup ((fun u : q → ℝ ↦ (c0 + C *ᵥ u) ⬝ᵥ x) '' unitBox q) =
      (c0 + C *ᵥ fun _ ↦ (1 : ℝ)) ⬝ᵥ x := by
  have hnonneg : ∀ j, 0 ≤ (Cᵀ *ᵥ x) j := fun j ↦
    Finset.sum_nonneg fun a _ ↦ mul_nonneg (hC a j) (hx a)
  refine IsGreatest.csSup_eq ⟨⟨fun _ ↦ 1, fun _ ↦ by simp, rfl⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩; dsimp only; rw [affine_cost_dotProduct, affine_cost_dotProduct]
  have hle : (Cᵀ *ᵥ x) ⬝ᵥ u ≤ (Cᵀ *ᵥ x) ⬝ᵥ fun _ ↦ (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
    rw [mul_one]; exact mul_le_of_le_one_right (hnonneg j) (le_of_abs_le (hu j))
  linarith

/-- Best-case cost under correlated interval uncertainty (`C ≥ 0, x ≥ 0`):
`inf_{u ∈ unitBox q} (c0 + C *ᵥ u) ⬝ᵥ x = c0 ⬝ᵥ x - ∑ j, (Cᵀ *ᵥ x) j`. -/
theorem sInf_unitBox_correlated_eq {A q : Type*} [Fintype A] [Fintype q]
    (c0 : A → ℝ) {C : Matrix A q ℝ} (hC : ∀ a j, 0 ≤ C a j)
    {x : A → ℝ} (hx : ∀ a, 0 ≤ x a) :
    sInf ((fun u : q → ℝ ↦ (c0 + C *ᵥ u) ⬝ᵥ x) '' unitBox q) =
      c0 ⬝ᵥ x - ∑ j : q, (Cᵀ *ᵥ x) j := by
  have hnonneg : ∀ j, 0 ≤ (Cᵀ *ᵥ x) j := fun j ↦
    Finset.sum_nonneg fun a _ ↦ mul_nonneg (hC a j) (hx a)
  refine IsLeast.csInf_eq ⟨⟨fun _ ↦ -1, fun _ ↦ by norm_num, by
    dsimp only; rw [affine_cost_dotProduct]; simp [dotProduct, sub_eq_add_neg]⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩; dsimp only; rw [affine_cost_dotProduct]
  have hge : -(∑ j : q, (Cᵀ *ᵥ x) j) ≤ (Cᵀ *ᵥ x) ⬝ᵥ u := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have huj : -1 ≤ u j := (abs_le.mp (hu j)).1; nlinarith [hnonneg j]
  linarith

/-- Predictability range (worst-case minus best-case) under correlated interval uncertainty
(`C ≥ 0, x ≥ 0`): equals `2 * ∑ j, (Cᵀ *ᵥ x) j`. -/
theorem predictability_correlated_eq {A q : Type*} [Fintype A] [Fintype q]
    (c0 : A → ℝ) {C : Matrix A q ℝ} (hC : ∀ a j, 0 ≤ C a j)
    {x : A → ℝ} (hx : ∀ a, 0 ≤ x a) :
    sSup ((fun u : q → ℝ ↦ (c0 + C *ᵥ u) ⬝ᵥ x) '' unitBox q) -
        sInf ((fun u : q → ℝ ↦ (c0 + C *ᵥ u) ⬝ᵥ x) '' unitBox q) =
      2 * ∑ j : q, (Cᵀ *ᵥ x) j := by
  rw [sSup_unitBox_correlated_eq c0 hC hx, sInf_unitBox_correlated_eq c0 hC hx,
    affine_cost_dotProduct]
  simp only [dotProduct, mul_one]; ring

/-- **Exact LP linearization of robust SPP under correlated interval uncertainty**:
for `0 ≤ c0`, `0 ≤ C`, `s ≠ t`, and a feasible binary `s`-to-`t` path, minimizing the worst-case
cost over binary `s`-to-`t` flows equals the nonnegative linear program with objective
`c0 + C *ᵥ 1`. -/
theorem sInf_robustSpp_correlated_eq_lp {V A q : Type*} [Finite V] [DecidableEq V] [Fintype A]
    [Fintype q] (src dst : A → V) {s t : V} (hst : s ≠ t)
    {c0 : A → ℝ} (hc0 : ∀ a, 0 ≤ c0 a)
    {C : Matrix A q ℝ} (hC : ∀ a j, 0 ≤ C a j)
    (hfeas : ∃ x : A → ℝ, (∀ a, x a = 0 ∨ x a = 1) ∧
      (directedIncidenceMatrix src dst).map (Int.cast : ℤ → ℝ) *ᵥ x =
        fun v ↦ (sToTDemand s t v : ℝ)) :
    sInf ((fun x : A → ℝ ↦ sSup ((fun u : q → ℝ ↦ (c0 + C *ᵥ u) ⬝ᵥ x) '' unitBox q)) ''
        {x : A → ℝ | (∀ a, x a = 0 ∨ x a = 1) ∧
          (directedIncidenceMatrix src dst).map (Int.cast : ℤ → ℝ) *ᵥ x =
            fun v ↦ (sToTDemand s t v : ℝ)}) =
      sInf (((c0 + C *ᵥ fun _ ↦ (1 : ℝ)) ⬝ᵥ ·) ''
        {x : A → ℝ | (∀ a, 0 ≤ x a) ∧
          (directedIncidenceMatrix src dst).map (Int.cast : ℤ → ℝ) *ᵥ x =
            fun v ↦ (sToTDemand s t v : ℝ)}) := by
  let cBar : A → ℝ := c0 + C *ᵥ fun _ ↦ (1 : ℝ)
  have hcBar : ∀ a, 0 ≤ cBar a := fun a ↦
    add_nonneg (hc0 a) (Finset.sum_nonneg fun j _ ↦ by simpa using hC a j)
  rw [Set.image_congr (g := (cBar ⬝ᵥ ·)) fun x hx ↦
    sSup_unitBox_correlated_eq c0 hC fun a ↦ by rcases hx.1 a with h0 | h1 <;> linarith]
  exact sInf_binary_spp_eq_sInf_nonneg_spp src dst hst hcBar hfeas

private lemma diagonal_mulVec_one_nonneg {A q : Type*} [DecidableEq A] [Fintype q]
    {C : Matrix A q ℝ} (hC : ∀ a j, 0 ≤ C a j) (a b : A) :
    0 ≤ Matrix.diagonal (C *ᵥ fun _ ↦ (1 : ℝ)) a b := by
  by_cases hab : a = b
  · subst hab; simp only [Matrix.diagonal_apply_eq]
    exact Finset.sum_nonneg fun j _ ↦ by simpa using hC a j
  · simp [Matrix.diagonal_apply_ne _ hab]

/-- Equivalence of worst-case performance between correlated interval uncertainty `C *ᵥ u` and
uncorrelated diagonal interval uncertainty `Matrix.diagonal (C *ᵥ 1) *ᵥ w`. -/
theorem sSup_correlated_eq_sSup_diagonal {A q : Type*} [Fintype A] [DecidableEq A] [Fintype q]
    (c0 : A → ℝ) {C : Matrix A q ℝ} (hC : ∀ a j, 0 ≤ C a j)
    {x : A → ℝ} (hx : ∀ a, 0 ≤ x a) :
    sSup ((fun u : q → ℝ ↦ (c0 + C *ᵥ u) ⬝ᵥ x) '' unitBox q) =
      sSup ((fun w : A → ℝ ↦ (c0 + Matrix.diagonal (C *ᵥ fun _ ↦ (1 : ℝ)) *ᵥ w) ⬝ᵥ x) ''
        unitBox A) := by
  rw [sSup_unitBox_correlated_eq c0 hC hx,
    sSup_unitBox_correlated_eq c0 (diagonal_mulVec_one_nonneg hC) hx]
  congr 1; ext a; simp [Matrix.mulVec_diagonal]

/-- Equivalence of best-case performance between correlated interval uncertainty `C *ᵥ u` and
uncorrelated diagonal interval uncertainty `Matrix.diagonal (C *ᵥ 1) *ᵥ w`. -/
theorem sInf_correlated_eq_sInf_diagonal {A q : Type*} [Fintype A] [DecidableEq A] [Fintype q]
    (c0 : A → ℝ) {C : Matrix A q ℝ} (hC : ∀ a j, 0 ≤ C a j)
    {x : A → ℝ} (hx : ∀ a, 0 ≤ x a) :
    sInf ((fun u : q → ℝ ↦ (c0 + C *ᵥ u) ⬝ᵥ x) '' unitBox q) =
      sInf ((fun w : A → ℝ ↦ (c0 + Matrix.diagonal (C *ᵥ fun _ ↦ (1 : ℝ)) *ᵥ w) ⬝ᵥ x) ''
        unitBox A) := by
  rw [sInf_unitBox_correlated_eq c0 hC hx,
    sInf_unitBox_correlated_eq c0 (diagonal_mulVec_one_nonneg hC) hx]
  congr 1
  calc ∑ j : q, (Cᵀ *ᵥ x) j = (C *ᵥ fun _ ↦ (1 : ℝ)) ⬝ᵥ x := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]; simp [dotProduct]
    _ = ∑ a : A, ((Matrix.diagonal (C *ᵥ fun _ ↦ (1 : ℝ)))ᵀ *ᵥ x) a := by
        simp [dotProduct, Matrix.diagonal_transpose, Matrix.mulVec_diagonal]

/-- Equivalence of predictability range between correlated interval uncertainty `C *ᵥ u` and
uncorrelated diagonal interval uncertainty `Matrix.diagonal (C *ᵥ 1) *ᵥ w`. -/
theorem predictability_correlated_eq_diagonal {A q : Type*} [Fintype A] [DecidableEq A] [Fintype q]
    (c0 : A → ℝ) {C : Matrix A q ℝ} (hC : ∀ a j, 0 ≤ C a j)
    {x : A → ℝ} (hx : ∀ a, 0 ≤ x a) :
    sSup ((fun u : q → ℝ ↦ (c0 + C *ᵥ u) ⬝ᵥ x) '' unitBox q) -
        sInf ((fun u : q → ℝ ↦ (c0 + C *ᵥ u) ⬝ᵥ x) '' unitBox q) =
      sSup ((fun w : A → ℝ ↦ (c0 + Matrix.diagonal (C *ᵥ fun _ ↦ (1 : ℝ)) *ᵥ w) ⬝ᵥ x) ''
          unitBox A) -
        sInf ((fun w : A → ℝ ↦ (c0 + Matrix.diagonal (C *ᵥ fun _ ↦ (1 : ℝ)) *ᵥ w) ⬝ᵥ x) ''
          unitBox A) := by
  rw [sSup_correlated_eq_sSup_diagonal c0 hC hx, sInf_correlated_eq_sInf_diagonal c0 hC hx]

end BoxAndCorrelated

/-! ### 4. Concrete Examples: Example 1 (`exmp:ShortestPath`) and Example 4
(`exmp:CorrelatedIntervallUncertainty`) -/

section Example1

/-- Lower travel-time bounds for the three-arc, three-regime shortest path example
(regimes `0, 1, 2` correspond to `U_0, U_1, U_2`; arcs `0, 1, 2` correspond to `E_1, E_2, E_3`). -/
def exmp1Low : Fin 3 → Fin 3 → ℝ
  | 0, _ => 4 | 1, 0 => 3 | 1, 1 => 2 | 1, 2 => 3 | 2, 0 => 2 | 2, 1 => 2 | 2, 2 => 1

/-- Upper travel-time bounds for the three-arc, three-regime shortest path example
(regimes `0, 1, 2` correspond to `U_0, U_1, U_2`; arcs `0, 1, 2` correspond to `E_1, E_2, E_3`). -/
def exmp1High : Fin 3 → Fin 3 → ℝ
  | 0, _ => 5 | 1, 0 => 4 | 1, 1 => 4 | 1, 2 => 5 | 2, 0 => 5 | 2, 1 => 5 | 2, 2 => 4

/-- Definitional unfolding of `exmp1Low`. -/
lemma exmp1Low_def (s e : Fin 3) :
    exmp1Low s e =
      match s, e with
      | 0, _ => 4 | 1, 0 => 3 | 1, 1 => 2 | 1, 2 => 3 | 2, 0 => 2 | 2, 1 => 2 | 2, 2 => 1 := by
  fin_cases s <;> fin_cases e <;> rfl

/-- Definitional unfolding of `exmp1High`. -/
lemma exmp1High_def (s e : Fin 3) :
    exmp1High s e =
      match s, e with
      | 0, _ => 5 | 1, 0 => 4 | 1, 1 => 4 | 1, 2 => 5 | 2, 0 => 5 | 2, 1 => 5 | 2, 2 => 4 := by
  fin_cases s <;> fin_cases e <;> rfl

/-- Worst-case travel time of choosing a single arc `e` under interval bounds `[lo, hi]`. -/
noncomputable def arcWorstCase (lo hi : Fin 3 → ℝ) (e : Fin 3) : ℝ :=
  sSup {r : ℝ | ∃ c : Fin 3 → ℝ, (∀ i, lo i ≤ c i ∧ c i ≤ hi i) ∧ r = c e}

lemma arcWorstCase_def (lo hi : Fin 3 → ℝ) (e : Fin 3) :
    arcWorstCase lo hi e =
      sSup {r : ℝ | ∃ c : Fin 3 → ℝ, (∀ i, lo i ≤ c i ∧ c i ≤ hi i) ∧ r = c e} := rfl

/-- Best-case travel time of choosing a single arc `e` under interval bounds `[lo, hi]`. -/
noncomputable def arcBestCase (lo hi : Fin 3 → ℝ) (e : Fin 3) : ℝ :=
  sInf {r : ℝ | ∃ c : Fin 3 → ℝ, (∀ i, lo i ≤ c i ∧ c i ≤ hi i) ∧ r = c e}

lemma arcBestCase_def (lo hi : Fin 3 → ℝ) (e : Fin 3) :
    arcBestCase lo hi e =
      sInf {r : ℝ | ∃ c : Fin 3 → ℝ, (∀ i, lo i ≤ c i ∧ c i ≤ hi i) ∧ r = c e} := rfl

/-- Max-regret of choosing a single arc `e` against all arcs `e' : Fin 3` under interval bounds
`[lo, hi]`. -/
noncomputable def arcMaxRegret (lo hi : Fin 3 → ℝ) (e : Fin 3) : ℝ :=
  sSup {r : ℝ | ∃ (c : Fin 3 → ℝ) (e' : Fin 3), (∀ i, lo i ≤ c i ∧ c i ≤ hi i) ∧ r = c e - c e'}

lemma arcMaxRegret_def (lo hi : Fin 3 → ℝ) (e : Fin 3) :
    arcMaxRegret lo hi e =
      sSup {r : ℝ | ∃ (c : Fin 3 → ℝ) (e' : Fin 3),
        (∀ i, lo i ≤ c i ∧ c i ≤ hi i) ∧ r = c e - c e'} := rfl

private lemma arcWorstCase_eq {lo hi : Fin 3 → ℝ} (hle : ∀ i, lo i ≤ hi i) (e : Fin 3) :
    arcWorstCase lo hi e = hi e :=
  IsGreatest.csSup_eq ⟨⟨hi, fun i ↦ ⟨hle i, le_rfl⟩, rfl⟩,
    by rintro r ⟨c, hc, rfl⟩; exact (hc e).2⟩

private lemma arcBestCase_eq {lo hi : Fin 3 → ℝ} (hle : ∀ i, lo i ≤ hi i) (e : Fin 3) :
    arcBestCase lo hi e = lo e :=
  IsLeast.csInf_eq ⟨⟨lo, fun i ↦ ⟨le_rfl, hle i⟩, rfl⟩,
    by rintro r ⟨c, hc, rfl⟩; exact (hc e).1⟩

private lemma arcMaxRegret_eq {lo hi : Fin 3 → ℝ} (hle : ∀ i, lo i ≤ hi i) (e : Fin 3)
    {e₁ e₂ : Fin 3} (h1 : e₁ ≠ e) (h2 : e₂ ≠ e) (hcov : ∀ j : Fin 3, j = e ∨ j = e₁ ∨ j = e₂) :
    arcMaxRegret lo hi e = max 0 (hi e - min (lo e₁) (lo e₂)) := by
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · by_cases hpos : 0 ≤ hi e - min (lo e₁) (lo e₂)
    · rw [max_eq_right hpos]
      let c : Fin 3 → ℝ := fun i ↦ if i = e then hi e else lo i
      have hc : ∀ i, lo i ≤ c i ∧ c i ≤ hi i := fun i ↦ by
        simp only [c]; split_ifs with h
        · subst h; exact ⟨hle i, le_rfl⟩
        · exact ⟨le_rfl, hle i⟩
      rcases le_total (lo e₁) (lo e₂) with hmin | hmin
      · exact ⟨c, e₁, hc, by simp [c, h1, min_eq_left hmin]⟩
      · exact ⟨c, e₂, hc, by simp [c, h2, min_eq_right hmin]⟩
    · rw [max_eq_left (le_of_not_ge hpos)]
      exact ⟨lo, e, fun i ↦ ⟨le_rfl, hle i⟩, by ring⟩
  · rintro r ⟨c, e', hc, rfl⟩
    rcases hcov e' with he' | he' | he'
    · rw [he', sub_self]; exact le_max_left _ _
    · rw [he']; exact (show c e - c e₁ ≤ hi e - min (lo e₁) (lo e₂) by
        linarith [(hc e).2, (hc e₁).1, min_le_left (lo e₁) (lo e₂)]).trans (le_max_right _ _)
    · rw [he']; exact (show c e - c e₂ ≤ hi e - min (lo e₁) (lo e₂) by
        linarith [(hc e).2, (hc e₂).1, min_le_right (lo e₁) (lo e₂)]).trans (le_max_right _ _)

/-- Under the baseline regime `U_0` of the three-arc shortest path example, every arc has worst-case
travel time `5`. -/
theorem exmp1_U0_worstCase (e : Fin 3) :
    arcWorstCase (exmp1Low 0) (exmp1High 0) e = 5 := by
  rw [arcWorstCase_eq (fun i ↦ by fin_cases i <;> norm_num [exmp1Low, exmp1High])]
  fin_cases e <;> rfl

private lemma exmp1_U1_le (i : Fin 3) : exmp1Low 1 i ≤ exmp1High 1 i := by
  fin_cases i <;> norm_num [exmp1Low, exmp1High]

private lemma exmp1_U2_le (i : Fin 3) : exmp1Low 2 i ≤ exmp1High 2 i := by
  fin_cases i <;> norm_num [exmp1Low, exmp1High]

/-- In the three-arc shortest path example, traversing `E_1` under `U_1` gives worst-case `4`,
max-regret
`2`, best-case `3`, and predictability range `1`. -/
theorem exmp1_U1_E1_metrics :
    arcWorstCase (exmp1Low 1) (exmp1High 1) 0 = 4 ∧
    arcMaxRegret (exmp1Low 1) (exmp1High 1) 0 = 2 ∧
    arcBestCase (exmp1Low 1) (exmp1High 1) 0 = 3 ∧
    arcWorstCase (exmp1Low 1) (exmp1High 1) 0 - arcBestCase (exmp1Low 1) (exmp1High 1) 0 = 1 := by
  rw [arcWorstCase_eq exmp1_U1_le, arcBestCase_eq exmp1_U1_le,
    arcMaxRegret_eq exmp1_U1_le 0 (e₁ := 1) (e₂ := 2) (by decide) (by decide) (by decide)]
  norm_num [exmp1Low, exmp1High]

/-- In the three-arc shortest path example, traversing `E_2` under `U_1` gives worst-case `4`,
max-regret
`1`, best-case `2`, and predictability range `2`. -/
theorem exmp1_U1_E2_metrics :
    arcWorstCase (exmp1Low 1) (exmp1High 1) 1 = 4 ∧
    arcMaxRegret (exmp1Low 1) (exmp1High 1) 1 = 1 ∧
    arcBestCase (exmp1Low 1) (exmp1High 1) 1 = 2 ∧
    arcWorstCase (exmp1Low 1) (exmp1High 1) 1 - arcBestCase (exmp1Low 1) (exmp1High 1) 1 = 2 := by
  rw [arcWorstCase_eq exmp1_U1_le, arcBestCase_eq exmp1_U1_le,
    arcMaxRegret_eq exmp1_U1_le 1 (e₁ := 0) (e₂ := 2) (by decide) (by decide) (by decide)]
  norm_num [exmp1Low, exmp1High]

/-- In the three-arc shortest path example, under `U_1`, arc `E_3` has worst-case `5` and is not
robustly optimal (compared to worst-case `4` for `E_1` and `E_2`). -/
theorem exmp1_U1_E3_worstCase : arcWorstCase (exmp1Low 1) (exmp1High 1) 2 = 5 := by
  rw [arcWorstCase_eq exmp1_U1_le]; rfl

/-- In the three-arc shortest path example, traversing `E_3` under `U_2` gives worst-case `4`,
max-regret `2`, best-case `1`, and predictability range `3`. -/
theorem exmp1_U2_E3_metrics :
    arcWorstCase (exmp1Low 2) (exmp1High 2) 2 = 4 ∧
    arcMaxRegret (exmp1Low 2) (exmp1High 2) 2 = 2 ∧
    arcBestCase (exmp1Low 2) (exmp1High 2) 2 = 1 ∧
    arcWorstCase (exmp1Low 2) (exmp1High 2) 2 - arcBestCase (exmp1Low 2) (exmp1High 2) 2 = 3 := by
  rw [arcWorstCase_eq exmp1_U2_le, arcBestCase_eq exmp1_U2_le,
    arcMaxRegret_eq exmp1_U2_le 2 (e₁ := 0) (e₂ := 1) (by decide) (by decide) (by decide)]
  norm_num [exmp1Low, exmp1High]

/-- In the three-arc shortest path example, under `U_2`, arcs `E_1` and `E_2` both have
worst-case `5` and are therefore not robustly optimal (compared to worst-case `4` for `E_3`). -/
theorem exmp1_U2_E1_E2_worstCase :
    arcWorstCase (exmp1Low 2) (exmp1High 2) 0 = 5 ∧
    arcWorstCase (exmp1Low 2) (exmp1High 2) 1 = 5 := by
  rw [arcWorstCase_eq exmp1_U2_le, arcWorstCase_eq exmp1_U2_le]; exact ⟨rfl, rfl⟩

end Example1

section Example4

/-- Source vertices of the four-arc diamond graph:
arc `0`: `0 → 1` (`1 → 2`), arc `1`: `0 → 2` (`1 → 3`), arc `2`: `1 → 3` (`2 → 4`),
arc `3`: `2 → 3` (`3 → 4`). -/
def diamondSrc : Fin 4 → Fin 4
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2

/-- Destination vertices of the four-arc diamond graph. -/
def diamondDst : Fin 4 → Fin 4
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 3

lemma diamondSrc_def (a : Fin 4) :
    diamondSrc a = match a with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 := by fin_cases a <;> rfl

lemma diamondDst_def (a : Fin 4) :
    diamondDst a = match a with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 3 := by fin_cases a <;> rfl

/-- Upper path `1 → 2 → 4` (arcs `0` and `2`) in the four-arc diamond graph. -/
def diamondPathUpper : Fin 4 → ℝ := fun a ↦ if a = 0 ∨ a = 2 then 1 else 0

/-- Lower path `1 → 3 → 4` (arcs `1` and `3`) in the four-arc diamond graph. -/
def diamondPathLower : Fin 4 → ℝ := fun a ↦ if a = 1 ∨ a = 3 then 1 else 0

lemma diamondPathUpper_def :
    diamondPathUpper = fun a : Fin 4 ↦ if a = 0 ∨ a = 2 then 1 else 0 := rfl

lemma diamondPathLower_def :
    diamondPathLower = fun a : Fin 4 ↦ if a = 1 ∨ a = 3 then 1 else 0 := rfl

private lemma diamond_binary_flow_iff {y : Fin 4 → ℝ} :
    ((∀ a, y a = 0 ∨ y a = 1) ∧
      (directedIncidenceMatrix diamondSrc diamondDst).map (Int.cast : ℤ → ℝ) *ᵥ y =
        fun v ↦ (sToTDemand (0 : Fin 4) 3 v : ℝ)) ↔
      y = diamondPathUpper ∨ y = diamondPathLower := by
  refine ⟨fun ⟨hbin, hflow⟩ ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrFun hflow 0; have h1 := congrFun hflow 1; have h2 := congrFun hflow 2
    simp only [directedIncidenceMatrix_mulVec_apply, sToTDemand_apply, Fin.sum_univ_four,
      diamondSrc, diamondDst] at h0 h1 h2; norm_num at h0 h1 h2
    rcases hbin 0 with hy0 | hy0
    · have hy2 : y 2 = 0 := by linarith
      have hy1 : y 1 = 1 := by linarith
      have hy3 : y 3 = 1 := by linarith
      right; ext a; fin_cases a <;> simp [diamondPathLower, hy0, hy1, hy2, hy3]
    · have hy2 : y 2 = 1 := by linarith
      have hy1 : y 1 = 0 := by linarith
      have hy3 : y 3 = 0 := by linarith
      left; ext a; fin_cases a <;> simp [diamondPathUpper, hy0, hy1, hy2, hy3]
  · rcases h with rfl | rfl
    · refine ⟨fun a ↦ by fin_cases a <;> simp [diamondPathUpper], ?_⟩
      ext v; rw [directedIncidenceMatrix_mulVec_apply, sToTDemand_apply]
      fin_cases v <;> norm_num [Fin.sum_univ_four, diamondSrc, diamondDst, diamondPathUpper]
    · refine ⟨fun a ↦ by fin_cases a <;> simp [diamondPathLower], ?_⟩
      ext v; rw [directedIncidenceMatrix_mulVec_apply, sToTDemand_apply]
      fin_cases v <;> norm_num [Fin.sum_univ_four, diamondSrc, diamondDst, diamondPathLower]

/-- On the four-arc diamond graph under uncorrelated interval uncertainty
`[1, 2]^4`, the upper diamond path `1 → 2 → 4` has max-regret `2`. -/
theorem diamond_uncorrelated_maxRegret_upper :
    sppIntervalMaxRegret (directedIncidenceMatrix diamondSrc diamondDst)
      (sToTDemand (0 : Fin 4) 3) (fun _ ↦ 1) (fun _ ↦ 2) diamondPathUpper = 2 := by
  have hL := diamond_binary_flow_iff.mpr (Or.inr rfl)
  rw [sppIntervalMaxRegret_def]; refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · let c : Fin 4 → ℝ := fun a ↦ if a = 0 ∨ a = 2 then 2 else 1
    refine ⟨c, diamondPathLower, fun a ↦ by fin_cases a <;> norm_num [c], hL.1, hL.2, ?_⟩
    norm_num [dotProduct, Fin.sum_univ_four, c, diamondPathUpper, diamondPathLower]
  · rintro r ⟨c, y, hc, hy_bin, hy_flow, rfl⟩
    rcases diamond_binary_flow_iff.mp ⟨hy_bin, hy_flow⟩ with rfl | rfl
    · norm_num
    · have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
      simp only [dotProduct, Fin.sum_univ_four, diamondPathUpper, diamondPathLower]
      norm_num; linarith

/-- On the four-arc diamond graph under uncorrelated interval uncertainty
`[1, 2]^4`, the lower diamond path `1 → 3 → 4` has max-regret `2`. -/
theorem diamond_uncorrelated_maxRegret_lower :
    sppIntervalMaxRegret (directedIncidenceMatrix diamondSrc diamondDst)
      (sToTDemand (0 : Fin 4) 3) (fun _ ↦ 1) (fun _ ↦ 2) diamondPathLower = 2 := by
  have hU := diamond_binary_flow_iff.mpr (Or.inl rfl)
  rw [sppIntervalMaxRegret_def]; refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · let c : Fin 4 → ℝ := fun a ↦ if a = 1 ∨ a = 3 then 2 else 1
    refine ⟨c, diamondPathUpper, fun a ↦ by fin_cases a <;> norm_num [c], hU.1, hU.2, ?_⟩
    norm_num [dotProduct, Fin.sum_univ_four, c, diamondPathUpper, diamondPathLower]
  · rintro r ⟨c, y, hc, hy_bin, hy_flow, rfl⟩
    rcases diamond_binary_flow_iff.mp ⟨hy_bin, hy_flow⟩ with rfl | rfl
    · have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
      simp only [dotProduct, Fin.sum_univ_four, diamondPathUpper, diamondPathLower]
      norm_num; linarith
    · norm_num

/-- Max-regret for the SPP under correlated box uncertainty `c(u) = c0 + C *ᵥ u`, `u ∈ unitBox q`.
-/
noncomputable def sppCorrelatedMaxRegret {V A q : Type*} [Fintype A] [Fintype q]
    (E : Matrix V A ℤ) (d : V → ℤ) (c0 : A → ℝ) (C : Matrix A q ℝ) (x : A → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (u : q → ℝ) (y : A → ℝ),
    u ∈ unitBox q ∧ (∀ a, y a = 0 ∨ y a = 1) ∧
    E.map (Int.cast : ℤ → ℝ) *ᵥ y = (fun v ↦ (d v : ℝ)) ∧
    r = (c0 + C *ᵥ u) ⬝ᵥ x - (c0 + C *ᵥ u) ⬝ᵥ y}

lemma sppCorrelatedMaxRegret_def {V A q : Type*} [Fintype A] [Fintype q]
    (E : Matrix V A ℤ) (d : V → ℤ) (c0 : A → ℝ) (C : Matrix A q ℝ) (x : A → ℝ) :
    sppCorrelatedMaxRegret E d c0 C x = sSup {r : ℝ | ∃ (u : q → ℝ) (y : A → ℝ),
      u ∈ unitBox q ∧ (∀ a, y a = 0 ∨ y a = 1) ∧
      E.map (Int.cast : ℤ → ℝ) *ᵥ y = (fun v ↦ (d v : ℝ)) ∧
      r = (c0 + C *ᵥ u) ⬝ᵥ x - (c0 + C *ᵥ u) ⬝ᵥ y} := rfl

/-- On the four-arc diamond graph under correlated interval uncertainty
`c(u) = 1.5 • 1 + 0.5 • 1 * u` (`u ∈ [-1, 1]`), the upper diamond path has max-regret `0`. -/
theorem diamond_correlated_maxRegret_upper :
    sppCorrelatedMaxRegret (directedIncidenceMatrix diamondSrc diamondDst)
      (sToTDemand (0 : Fin 4) 3) (fun _ ↦ (3 / 2 : ℝ))
      (Matrix.of fun (_ : Fin 4) (_ : Fin 1) ↦ (1 / 2 : ℝ)) diamondPathUpper = 0 := by
  have hU := diamond_binary_flow_iff.mpr (Or.inl rfl)
  rw [sppCorrelatedMaxRegret_def]
  refine IsGreatest.csSup_eq ⟨⟨0, diamondPathUpper, fun _ ↦ by simp, hU.1, hU.2, by ring⟩, ?_⟩
  rintro r ⟨u, y, _, hy_bin, hy_flow, rfl⟩
  rcases diamond_binary_flow_iff.mp ⟨hy_bin, hy_flow⟩ with rfl | rfl
  · norm_num
  · simp only [dotProduct, Fin.sum_univ_four, Pi.add_apply, Matrix.mulVec, Fin.sum_univ_one,
      Matrix.of_apply, diamondPathUpper, diamondPathLower]; norm_num

/-- On the four-arc diamond graph under correlated interval uncertainty
`c(u) = 1.5 • 1 + 0.5 • 1 * u` (`u ∈ [-1, 1]`), the lower diamond path has max-regret `0`. -/
theorem diamond_correlated_maxRegret_lower :
    sppCorrelatedMaxRegret (directedIncidenceMatrix diamondSrc diamondDst)
      (sToTDemand (0 : Fin 4) 3) (fun _ ↦ (3 / 2 : ℝ))
      (Matrix.of fun (_ : Fin 4) (_ : Fin 1) ↦ (1 / 2 : ℝ)) diamondPathLower = 0 := by
  have hL := diamond_binary_flow_iff.mpr (Or.inr rfl)
  rw [sppCorrelatedMaxRegret_def]
  refine IsGreatest.csSup_eq ⟨⟨0, diamondPathLower, fun _ ↦ by simp, hL.1, hL.2, by ring⟩, ?_⟩
  rintro r ⟨u, y, _, hy_bin, hy_flow, rfl⟩
  rcases diamond_binary_flow_iff.mp ⟨hy_bin, hy_flow⟩ with rfl | rfl
  · simp only [dotProduct, Fin.sum_univ_four, Pi.add_apply, Matrix.mulVec, Fin.sum_univ_one,
      Matrix.of_apply, diamondPathUpper, diamondPathLower]; norm_num
  · norm_num

end Example4

end Papers.arxiv_2011_14875
