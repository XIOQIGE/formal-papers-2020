module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas B. Martinsen, Anastasios M. Lekkas,
   Sébastien Gros, "Optimal model-based trajectory planning with static polygonal constraints",
   arXiv:2010.14428 (v1), https://arxiv.org/abs/2010.14428, DOI:
   https://doi.org/10.1109/TCST.2021.3094617. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2010_14428.GraphSearch
public import Papers.arxiv_2010_14428.TriangleGeometry

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formal Counterexamples to Source Discrepancies in `arXiv:2010.14428v1`

Constructs formal counterexamples on genuine planar triangles and continuous-time optimal
control problems for the three mathematical discrepancies identified in `content/method.tex`
(documented in `README.md` under `## Formalization Notes`), together with a joint end-to-end
non-vacuity witness for the repaired planner:

1. **Note 1 (Lemma 3, Theorem 1, Theorem 2, `content/method.tex:187-283`)**:
   On a 2D minimum-time single-integrator (`\dot{x} = u`, `‖u‖ ≤ 1`, `J ≡ 1`) with admissible
   Euclidean heuristic `h(x, y) = dist x y` and a 5-triangle planar triangulation, evaluating
   `\underline{Q}` at the unique free-endpoint optimal terminal state `x_M^{free} = (1, 0)` of
   `V(x₀, [T₀, T₁]) = 1` overestimates `Q(x₀, [T₀, T₁, T₂], x_f) = √104 < 1 + √101`, causing
   Algorithm 1 to terminate early with the suboptimal path `[T₀, T₃, T₄]` of cost `1 + √101`.
2. **Note 2 (Lemma 4, `content/method.tex:261-267`)**:
   Concrete traces of `alg1Step` showing that `openList` need not retain a prefix of either a
   length-1 complete walk `[T₀]` (when `x_f ∈ T₀`) or an already-discovered complete walk
   `[T₀, T₁]` (when `x_f ∈ T₁`).
3. **Note 3 (Local coordinate Eq. `(14)`, `content/method.tex:372-377`)**:
   For every non-degenerate planar triangle `T` (and concretely on Figure 3), `p' = (0, 1)`
   satisfies `0 ≤ p' ≤ 1` and `p'_1 - p'_2 ≤ 0` yet maps outside `T`, while vertex `v_2` at
   `p' = (1, 0)` violates `p'_1 - p'_2 ≤ 0`.
4. **Joint non-vacuity witness**:
   Instantiates `ControlProblem.alg1Run_optimal_for_controlProblem` with the repaired
   `jointInfLowerBound` on the Erratum 1 triangulation, proving that all hypotheses hold jointly
   and `alg1Run` returns the globally optimal simple walk `[0, 1, 2]`.

## Main declarations

* `Papers.arxiv_2010_14428.erratum1Problem`, `Papers.arxiv_2010_14428.erratum1Heuristic`,
  `Papers.arxiv_2010_14428.erratum1Heuristic_admissible`:
  2D single-integrator minimum-time control problem and admissible Euclidean heuristic.
* `Papers.arxiv_2010_14428.erratum1_refutes_lemma3`,
  `Papers.arxiv_2010_14428.erratum1_refutes_theorem1`,
  `Papers.arxiv_2010_14428.erratum1_refutes_alg1`:
  Formal counterexamples to Lemma 3, Theorem 1, and Theorem 2.
* `Papers.arxiv_2010_14428.erratum2_length1_goal_not_in_openList`,
  `Papers.arxiv_2010_14428.erratum2_expanded_goal_not_in_openList`:
  Formal counterexamples to the literal prefix claim of Lemma 4.
* `Papers.arxiv_2010_14428.paperLocalCoordIneqs`,
  `Papers.arxiv_2010_14428.erratum3_paper_ineq_admits_exterior_point`,
  `Papers.arxiv_2010_14428.erratum3_paper_ineq_excludes_vertex2`,
  `Papers.arxiv_2010_14428.erratum3_fig3_exterior_witness`,
  `Papers.arxiv_2010_14428.erratum3_fig3_excludes_vertex2`:
  Formal counterexamples to Eq. `(14)` in general and on Figure 3.
* `Papers.arxiv_2010_14428.erratum1_joint_nonvacuity_witness`:
  End-to-end non-vacuity witness for `ControlProblem.alg1Run_optimal_for_controlProblem`.

## Source correspondence

* `content/method.tex:187-283` (Lemma 3, Theorem 1, Theorem 2),
  `content/method.tex:261-267` (Lemma 4), and `content/method.tex:372-377` (Eq. `(14)`).
-/

public section

open MeasureTheory Set

namespace Papers.arxiv_2010_14428

section GraphSearchEvalHelpers

private lemma popMinBy_singleton {Tri : Type*} (lb : List Tri → EReal) (S : List Tri) :
    popMinBy lb [S] = some (S, []) := by
  cases h : popMinBy lb [S] with
  | none =>
    have heq := (popMinBy_eq_none_iff (lb := lb) (L := [S])).mp h
    simp at heq
  | some p =>
    rcases p with ⟨S', rest⟩
    have hperm := popMinBy_perm h
    rw [List.perm_singleton] at hperm
    injection hperm with h1 h2
    subst h1 h2
    rfl

private lemma popMinBy_pair_cases {Tri : Type*} (lb : List Tri → EReal) (S₁ S₂ : List Tri) :
    (popMinBy lb [S₁, S₂] = some (S₁, [S₂]) ∧ lb S₁ ≤ lb S₂) ∨
      (popMinBy lb [S₁, S₂] = some (S₂, [S₁]) ∧ lb S₂ ≤ lb S₁) := by
  cases h : popMinBy lb [S₁, S₂] with
  | none =>
    have heq := (popMinBy_eq_none_iff (lb := lb) (L := [S₁, S₂])).mp h
    simp at heq
  | some p =>
    rcases p with ⟨S', rest⟩
    have hperm := popMinBy_perm h
    have hmin := popMinBy_min h
    have hlen : (S' :: rest).length = [S₁, S₂].length := hperm.length_eq
    simp only [List.length_cons, List.length_nil] at hlen
    cases rest with
    | nil => simp at hlen
    | cons r rs =>
      cases rs with
      | cons _ _ => simp at hlen
      | nil =>
        have hmem1 : S' ∈ [S₁, S₂] := hperm.mem_iff.mp List.mem_cons_self
        have hmem2 : r ∈ [S₁, S₂] := hperm.mem_iff.mp (List.mem_cons_of_mem _ List.mem_cons_self)
        simp only [List.mem_cons] at hmem1 hmem2
        rcases hmem1 with rfl | rfl | hnil1
        · rcases hmem2 with rfl | rfl | hnil2
          · have hsub : S₂ ∈ [r, r] :=
              hperm.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hsub
            rcases hsub with rfl | rfl <;> exact Or.inl ⟨rfl, le_rfl⟩
          · exact Or.inl ⟨rfl, hmin r (List.mem_cons_of_mem _ List.mem_cons_self)⟩
          · simp at hnil2
        · rcases hmem2 with rfl | rfl | hnil2
          · exact Or.inr ⟨rfl, hmin r List.mem_cons_self⟩
          · have hsub : S₁ ∈ [r, r] := hperm.mem_iff.mpr List.mem_cons_self
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hsub
            rcases hsub with rfl | rfl <;> exact Or.inr ⟨rfl, le_rfl⟩
          · simp at hnil2
        · simp at hnil1

end GraphSearchEvalHelpers

/-! ### Section 1: Erratum 1 Counterexample (`Lemma 3`, `Theorem 1`, `Theorem 2` / `Algorithm 1`) -/

section Erratum1

private noncomputable def pt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

@[simp]
private lemma pt_apply_zero (x y : ℝ) : pt x y 0 = x := rfl

@[simp]
private lemma pt_apply_one (x y : ℝ) : pt x y 1 = y := rfl

private lemma fin2_norm_sq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, sq]

private lemma fin2_dist_sq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, fin2_norm_sq]
  simp

private lemma dist_pt_pt (x₁ y₁ x₂ y₂ : ℝ) :
    dist (pt x₁ y₁) (pt x₂ y₂) = Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [← Real.sqrt_sq dist_nonneg, fin2_dist_sq]
  simp

private noncomputable def mkPlanarTri (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2))
    (hcross : planarCross (v₁ - v₀) (v₂ - v₀) ≠ 0) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) where
  points := ![v₀, v₁, v₂]
  independent := (planarCross_ne_zero_iff_affineIndependent v₀ v₁ v₂).mp hcross

private lemma mem_triangle_of_weights (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {p : EuclideanSpace ℝ (Fin 2)} (a₀ a₁ a₂ : ℝ)
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hsum : a₀ + a₁ + a₂ = 1)
    (hp : a₀ • T.points 0 + a₁ • T.points 1 + a₂ • T.points 2 = p) :
    p ∈ T.closedInterior := by
  refine (mem_closedInterior_iff_barycentric T).mpr ⟨![a₀, a₁, a₂], ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> assumption
  · simpa [Fin.sum_univ_three, add_assoc] using hsum
  · simpa [Fin.sum_univ_three, add_assoc] using hp

/-- Five-triangle planar triangulation witnessing Erratum 1:
- `0`: `conv {(-1, -10), (1, 0), (1, 10)}` (contains `x₀ = (0, 0)`),
- `1`: `conv {(1, 0), (2, 0), (1, 10)}` (shares edge `[(1, 0), (1, 10)]` with `0`),
- `2`: `conv {(2, 0), (2, 10), (1, 10)}` (shares edge `[(2, 0), (1, 10)]` with `1`, contains `x_f`),
- `3`: `conv {(-1, -10), (1, 10), (-1, 20)}` (shares edge `[(-1, -10), (1, 10)]` with `0`),
- `4`: `conv {(-1, 20), (1, 10), (2, 10)}` (shares edge `[(-1, 20), (1, 10)]` with `3`,
  contains `x_f = (2, 10)`). -/
noncomputable def erratum1Tri : Fin 5 → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))
  | 0 => mkPlanarTri (pt (-1) (-10)) (pt 1 0) (pt 1 10) (by simp [planarCross_def]; norm_num)
  | 1 => mkPlanarTri (pt 1 0) (pt 2 0) (pt 1 10) (by simp [planarCross_def]; norm_num)
  | 2 => mkPlanarTri (pt 2 0) (pt 2 10) (pt 1 10) (by simp [planarCross_def]; norm_num)
  | 3 => mkPlanarTri (pt (-1) (-10)) (pt 1 10) (pt (-1) 20) (by simp [planarCross_def]; norm_num)
  | 4 => mkPlanarTri (pt (-1) 20) (pt 1 10) (pt 2 10) (by simp [planarCross_def]; norm_num)

/-- Edge-sharing adjacency graph on the 5-triangle Erratum 1 triangulation (`0 ~ 1 ~ 2`,
`0 ~ 3 ~ 4`). -/
def erratum1Adj : SimpleGraph (Fin 5) where
  Adj i j :=
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
    (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
    (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨
    (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun i h ↦ by
    fin_cases i <;> simp at h⟩

/-- Explicit neighbor lists for `erratum1Adj`. -/
def erratum1Neighbors : Fin 5 → List (Fin 5)
  | 0 => [1, 3]
  | 1 => [0, 2]
  | 2 => [1]
  | 3 => [0, 4]
  | 4 => [3]

/-- `erratum1Neighbors` enumerates the exact neighborhood of every vertex in `erratum1Adj`. -/
theorem mem_erratum1Neighbors_iff (u v : Fin 5) :
    v ∈ erratum1Neighbors u ↔ erratum1Adj.Adj u v := by
  fin_cases u <;> fin_cases v <;> simp [erratum1Neighbors, erratum1Adj]

/-- Every neighbor list in `erratum1Neighbors` is duplicate-free. -/
theorem erratum1Neighbors_nodup (T : Fin 5) : (erratum1Neighbors T).Nodup := by
  fin_cases T <;> simp [erratum1Neighbors]

/-- 2D unit-speed single integrator (`\dot{x} = u`, `‖u‖ ≤ 1`) with minimum-time cost `J ≡ 1` on
the 5-triangle triangulation `erratum1Tri`. -/
noncomputable def erratum1Problem :
    ControlProblem (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) (Fin 5) where
  f := fun _x u ↦ u
  J := fun _ _ _ ↦ 1
  stateSet := Set.univ
  controlSet := Metric.closedBall 0 1
  pos := id
  tri := erratum1Tri
  adj := erratum1Adj
  t₀ := 0

/-- Definitional unfolding of `erratum1Problem`. -/
theorem erratum1Problem_def :
    erratum1Problem =
      { f := fun _x u ↦ u
        J := fun _ _ _ ↦ 1
        stateSet := Set.univ
        controlSet := Metric.closedBall 0 1
        pos := id
        tri := erratum1Tri
        adj := erratum1Adj
        t₀ := 0 } := by
  rfl

@[simp]
theorem erratum1Problem_f : erratum1Problem.f = fun _x u ↦ u := by rfl

@[simp]
theorem erratum1Problem_J : erratum1Problem.J = fun _ _ _ ↦ 1 := by rfl

@[simp]
theorem erratum1Problem_stateSet : erratum1Problem.stateSet = Set.univ := by rfl

@[simp]
theorem erratum1Problem_controlSet :
    erratum1Problem.controlSet = Metric.closedBall 0 1 := by rfl

@[simp]
theorem erratum1Problem_pos : erratum1Problem.pos = id := by rfl

@[simp]
theorem erratum1Problem_tri : erratum1Problem.tri = erratum1Tri := by rfl

@[simp]
theorem erratum1Problem_adj : erratum1Problem.adj = erratum1Adj := by rfl

@[simp]
theorem erratum1Problem_t₀ : erratum1Problem.t₀ = 0 := by rfl

/-- `erratum1Problem` satisfies Assumption 1 (`J ≡ 1 ≥ 0`). -/
theorem erratum1Problem_nonnegCost : erratum1Problem.NonnegCost := by
  rw [ControlProblem.nonnegCost_def]
  intro _ _ _
  norm_num

/-- `erratum1Problem` has time-invariant running cost. -/
theorem erratum1Problem_isAutonomous : erratum1Problem.IsAutonomous := by
  rw [ControlProblem.isAutonomous_def]
  intro _ _ _
  rfl

/-- Straight-line planar Euclidean distance heuristic `h(x, y) = dist x y`. -/
noncomputable def erratum1Heuristic (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dist x y

/-- Definitional unfolding of `erratum1Heuristic`. -/
theorem erratum1Heuristic_def (x y : EuclideanSpace ℝ (Fin 2)) :
    erratum1Heuristic x y = dist x y := by
  rfl

private lemma ftc_finset_breakpoints {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f f' : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (F : Finset ℝ)
    (hderiv : ∀ x ∈ Ioo a b \ (F : Set ℝ), HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' volume a b) :
    ∫ y in a..b, f' y = f b - f a := by
  induction F using Finset.induction_on generalizing a b with
  | empty =>
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont ?_ hint
    intro x hx
    exact hderiv x ⟨hx, by simp⟩
  | @insert p F _ ih =>
    by_cases hpa : p ≤ a
    · refine ih hab hcont (fun x hx ↦ hderiv x ⟨hx.1, ?_⟩) hint
      simp only [Finset.coe_insert, Set.mem_insert_iff, not_or]
      exact ⟨fun hxp ↦ by linarith [hx.1.1], hx.2⟩
    · by_cases hbp : b ≤ p
      · refine ih hab hcont (fun x hx ↦ hderiv x ⟨hx.1, ?_⟩) hint
        simp only [Finset.coe_insert, Set.mem_insert_iff, not_or]
        exact ⟨fun hxp ↦ by linarith [hx.1.2], hx.2⟩
      · push Not at hpa hbp
        have hint1 : IntervalIntegrable f' volume a p := by
          refine hint.mono_set ?_
          rw [uIcc_of_le hpa.le, uIcc_of_le hab]
          exact Icc_subset_Icc le_rfl hbp.le
        have hint2 : IntervalIntegrable f' volume p b := by
          refine hint.mono_set ?_
          rw [uIcc_of_le hbp.le, uIcc_of_le hab]
          exact Icc_subset_Icc hpa.le le_rfl
        have h1 : ∫ y in a..p, f' y = f p - f a := by
          refine ih hpa.le (hcont.mono (Icc_subset_Icc le_rfl hbp.le)) ?_ hint1
          intro x hx
          refine hderiv x ⟨⟨hx.1.1, hx.1.2.trans hbp⟩, ?_⟩
          simp only [Finset.coe_insert, Set.mem_insert_iff, not_or]
          exact ⟨hx.1.2.ne, hx.2⟩
        have h2 : ∫ y in p..b, f' y = f b - f p := by
          refine ih hbp.le (hcont.mono (Icc_subset_Icc hpa.le le_rfl)) ?_ hint2
          intro x hx
          refine hderiv x ⟨⟨hpa.trans hx.1.1, hx.1.2⟩, ?_⟩
          simp only [Finset.coe_insert, Set.mem_insert_iff, not_or]
          exact ⟨hx.1.1.ne', hx.2⟩
        rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, h1, h2]
        abel

private lemma dist_end_le_trajCost {x₀ : EuclideanSpace ℝ (Fin 2)} {S : List (Fin 5)}
    {x u : ℝ → EuclideanSpace ℝ (Fin 2)} {t : Fin (S.length + 1) → ℝ}
    (htraj : FeasibleTraj erratum1Problem x₀ S x u t) :
    dist x₀ (x (t (Fin.last S.length))) ≤ trajCost erratum1Problem S x u t := by
  set a := t 0
  set b := t (Fin.last S.length)
  have hab : a ≤ b := htraj.t_mono (Fin.zero_le _)
  obtain ⟨F, hF⟩ := htraj.hasDeriv
  have hftc : ∫ s in a..b, u s = x b - x a :=
    ftc_finset_breakpoints hab htraj.cont F hF htraj.f_int
  have hdist : dist x₀ (x b) = ‖x b - x a‖ := by
    rw [← htraj.init_eq, dist_eq_norm, norm_sub_rev]
  rw [hdist, ← hftc, trajCost_eq_integral htraj]
  have hcost_eq : ∫ s in a..b, erratum1Problem.J s (x s) (u s) = ∫ _ in a..b, (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun _ _ ↦ by simp
  rw [hcost_eq]
  calc
    ‖∫ s in a..b, u s‖ ≤ ∫ s in a..b, ‖u s‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ _ in a..b, (1 : ℝ) := by
      refine intervalIntegral.integral_mono_on hab htraj.f_int.norm intervalIntegrable_const ?_
      intro s hs
      have hu := htraj.control_mem s hs
      simpa [Metric.mem_closedBall] using hu

/-- Euclidean straight-line distance satisfies Assumption 2 for
`erratum1Problem`. -/
theorem erratum1Heuristic_admissible :
    erratum1Problem.IsAdmissibleHeuristic erratum1Heuristic := by
  rw [ControlProblem.isAdmissibleHeuristic_def]
  intro x_M x_f S _
  rw [ControlProblem.fixedValue_def]
  refine le_sInf ?_
  rintro c ⟨x, u, t, htraj, hfin, rfl⟩
  rw [EReal.coe_le_coe_iff, erratum1Heuristic_def]
  have hle := dist_end_le_trajCost htraj
  rwa [hfin] at hle

private lemma affine_seg_mem_convex {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : Convex ℝ C)
    {v : EuclideanSpace ℝ (Fin 2)} {a b s : ℝ} (ha : a • v ∈ C) (hb : b • v ∈ C)
    (hs : s ∈ Icc a b) :
    s • v ∈ C := by
  rcases eq_or_lt_of_le (hs.1.trans hs.2) with rfl | hlt
  · have hseq : s = a := le_antisymm hs.2 hs.1
    rwa [hseq]
  · have hpos : 0 < b - a := sub_pos.mpr hlt
    let θ : ℝ := (s - a) / (b - a)
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hs.1) hpos.le
    have hθ1 : 0 ≤ 1 - θ := by
      rw [sub_nonneg, div_le_one hpos]
      linarith [hs.2]
    have hθ_sum : (1 - θ) + θ = 1 := by ring
    have hcomb : (1 - θ) • (a • v) + θ • (b • v) = s • v := by
      rw [smul_smul, smul_smul, ← add_smul]
      congr 1
      dsimp [θ]
      field_simp [hpos.ne']
      ring
    rw [← hcomb]
    exact hC ha hb hθ1 hθ0 hθ_sum

private lemma tri0_mem_pt00 : pt 0 0 ∈ (erratum1Tri 0).closedInterior := by
  refine mem_triangle_of_weights (erratum1Tri 0) (1 / 2) 0 (1 / 2) (by norm_num) le_rfl
    (by norm_num) (by norm_num) ?_
  ext k
  fin_cases k <;> simp [erratum1Tri, mkPlanarTri]

private lemma tri0_mem_pt1_10 : pt 1 10 ∈ (erratum1Tri 0).closedInterior := by
  refine mem_triangle_of_weights (erratum1Tri 0) 0 0 1 le_rfl le_rfl zero_le_one (by norm_num) ?_
  ext k
  fin_cases k <;> simp [erratum1Tri, mkPlanarTri]

private lemma tri0_mem_pt10 : pt 1 0 ∈ (erratum1Tri 0).closedInterior := by
  refine mem_triangle_of_weights (erratum1Tri 0) 0 1 0 le_rfl zero_le_one le_rfl (by norm_num) ?_
  ext k
  fin_cases k <;> simp [erratum1Tri, mkPlanarTri]

private lemma tri0_mem_pt15 : pt 1 5 ∈ (erratum1Tri 0).closedInterior := by
  refine mem_triangle_of_weights (erratum1Tri 0) 0 (1 / 2) (1 / 2) le_rfl (by norm_num)
    (by norm_num) (by norm_num) ?_
  ext k
  fin_cases k <;> simp [erratum1Tri, mkPlanarTri] <;> norm_num

private lemma tri1_mem_pt10 : pt 1 0 ∈ (erratum1Tri 1).closedInterior := by
  refine mem_triangle_of_weights (erratum1Tri 1) 1 0 0 zero_le_one le_rfl le_rfl (by norm_num) ?_
  ext k
  fin_cases k <;> simp [erratum1Tri, mkPlanarTri]

private lemma tri1_mem_pt15 : pt 1 5 ∈ (erratum1Tri 1).closedInterior := by
  refine mem_triangle_of_weights (erratum1Tri 1) (1 / 2) 0 (1 / 2) (by norm_num) le_rfl
    (by norm_num) (by norm_num) ?_
  ext k
  fin_cases k <;> simp [erratum1Tri, mkPlanarTri] <;> norm_num

private lemma tri1_mem_pt43_203 : pt (4 / 3) (20 / 3) ∈ (erratum1Tri 1).closedInterior := by
  refine mem_triangle_of_weights (erratum1Tri 1) 0 (1 / 3) (2 / 3) le_rfl (by norm_num)
    (by norm_num) (by norm_num) ?_
  ext k
  fin_cases k <;> simp [erratum1Tri, mkPlanarTri] <;> norm_num

private lemma tri2_mem_pt43_203 : pt (4 / 3) (20 / 3) ∈ (erratum1Tri 2).closedInterior := by
  refine mem_triangle_of_weights (erratum1Tri 2) (1 / 3) 0 (2 / 3) (by norm_num) le_rfl
    (by norm_num) (by norm_num) ?_
  ext k
  fin_cases k <;> simp [erratum1Tri, mkPlanarTri] <;> norm_num

private lemma tri2_mem_pt2_10 : pt 2 10 ∈ (erratum1Tri 2).closedInterior := by
  refine mem_triangle_of_weights (erratum1Tri 2) 0 1 0 le_rfl zero_le_one le_rfl (by norm_num) ?_
  ext k
  fin_cases k <;> simp [erratum1Tri, mkPlanarTri]

private lemma tri3_mem_pt1_10 : pt 1 10 ∈ (erratum1Tri 3).closedInterior := by
  refine mem_triangle_of_weights (erratum1Tri 3) 0 1 0 le_rfl zero_le_one le_rfl (by norm_num) ?_
  ext k
  fin_cases k <;> simp [erratum1Tri, mkPlanarTri]

private lemma tri4_mem_pt1_10 : pt 1 10 ∈ (erratum1Tri 4).closedInterior := by
  refine mem_triangle_of_weights (erratum1Tri 4) 0 1 0 le_rfl zero_le_one le_rfl (by norm_num) ?_
  ext k
  fin_cases k <;> simp [erratum1Tri, mkPlanarTri]

private lemma tri4_mem_pt2_10 : pt 2 10 ∈ (erratum1Tri 4).closedInterior := by
  refine mem_triangle_of_weights (erratum1Tri 4) 0 0 1 le_rfl le_rfl zero_le_one (by norm_num) ?_
  ext k
  fin_cases k <;> simp [erratum1Tri, mkPlanarTri]

private lemma mem_tri1_coord0_ge_one {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ (erratum1Tri 1).closedInterior) : 1 ≤ p 0 := by
  obtain ⟨α, hα0, hα1, rfl⟩ := (mem_closedInterior_iff_barycentric (erratum1Tri 1)).mp hp
  have hsum : α 0 + α 1 + α 2 = 1 := by simpa [Fin.sum_univ_three, add_assoc] using hα1
  rw [Fin.sum_univ_three]
  simp [erratum1Tri, mkPlanarTri]
  linarith [hα0 0, hα0 1, hα0 2]

private lemma mem_tri3_coord0_le_one {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ (erratum1Tri 3).closedInterior) : p 0 ≤ 1 := by
  obtain ⟨α, hα0, hα1, rfl⟩ := (mem_closedInterior_iff_barycentric (erratum1Tri 3)).mp hp
  have hsum : α 0 + α 1 + α 2 = 1 := by simpa [Fin.sum_univ_three, add_assoc] using hα1
  rw [Fin.sum_univ_three]
  simp [erratum1Tri, mkPlanarTri]
  linarith [hα0 0, hα0 1, hα0 2]

private lemma mem_tri4_coord1_ge_ten {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ (erratum1Tri 4).closedInterior) : 10 ≤ p 1 := by
  obtain ⟨α, hα0, hα1, rfl⟩ := (mem_closedInterior_iff_barycentric (erratum1Tri 4)).mp hp
  have hsum : α 0 + α 1 + α 2 = 1 := by simpa [Fin.sum_univ_three, add_assoc] using hα1
  rw [Fin.sum_univ_three]
  simp [erratum1Tri, mkPlanarTri]
  linarith [hα0 0, hα0 1, hα0 2]

private lemma erratum1_prefix01_freeValue_eq :
    erratum1Problem.freeValue (pt 0 0) [0, 1] = 1 := by
  apply le_antisymm
  · rw [ControlProblem.freeValue_def]
    let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ s • pt 1 0
    let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ pt 1 0
    let t : Fin 3 → ℝ := fun | 0 => 0 | 1 => 1 | 2 => 1
    have hnorm : ‖pt 1 0‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), fin2_norm_sq]
      simp
    have htraj : FeasibleTraj erratum1Problem (pt 0 0) [0, 1] x u t :=
      { seq_nonempty := by decide
        t_zero := rfl
        t_mono := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [t]
        init_eq := by
          change (0 : ℝ) • pt 1 0 = pt 0 0
          ext k; fin_cases k <;> simp
        cont := (continuous_id.smul continuous_const).continuousOn
        state_mem := fun _ _ ↦ trivial
        control_mem := fun _ _ ↦ by
          simp [Metric.mem_closedBall, u, hnorm]
        f_int := intervalIntegrable_const
        J_int := intervalIntegrable_const
        hasDeriv := ⟨∅, fun s _ ↦ by
          simpa [x, u] using (hasDerivAt_id s).smul_const (pt 1 0)⟩
        tri_mem := fun i s hs ↦ by
          rw [ControlProblem.mem_triRegion_iff]
          simp only [erratum1Problem_pos, id_eq, erratum1Problem_tri]
          fin_cases i
          · change s • pt 1 0 ∈ (erratum1Tri 0).closedInterior
            have h0 : (0 : ℝ) • pt 1 0 ∈ (erratum1Tri 0).closedInterior := by
              convert tri0_mem_pt00 using 1
              ext k; fin_cases k <;> simp
            have h1 : (1 : ℝ) • pt 1 0 ∈ (erratum1Tri 0).closedInterior := by
              rw [one_smul]
              exact tri0_mem_pt10
            exact affine_seg_mem_convex (convex_closedInterior (erratum1Tri 0)) h0 h1 hs
          · have hseq : s = 1 := le_antisymm hs.2 hs.1
            change s • pt 1 0 ∈ (erratum1Tri 1).closedInterior
            rw [hseq, one_smul]
            exact tri1_mem_pt10 }
    have hcost : trajCost erratum1Problem [0, 1] x u t = 1 := by
      have ht0 : t 0 = 0 := rfl
      have ht2 : t 2 = 1 := rfl
      rw [trajCost_eq_integral htraj]
      simp [ht0, ht2]
    refine sInf_le ⟨x, u, t, htraj, ?_⟩
    rw [hcost]
    exact EReal.coe_one
  · rw [ControlProblem.freeValue_def]
    refine le_sInf ?_
    rintro c ⟨x, u, t, htraj, rfl⟩
    change ((1 : ℝ) : EReal) ≤ (trajCost erratum1Problem [0, 1] x u t : EReal)
    rw [EReal.coe_le_coe_iff]
    have hmem : x (t (Fin.last [0, 1].length)) ∈ (erratum1Tri 1).closedInterior := by
      have hm := htraj.last_mem_triRegion
      rw [ControlProblem.mem_triRegion_iff] at hm
      simpa using hm
    have hx0 : 1 ≤ x (t (Fin.last [0, 1].length)) 0 := mem_tri1_coord0_ge_one hmem
    have hnorm_ge : 1 ≤ dist (pt 0 0) (x (t (Fin.last [0, 1].length))) := by
      have hsq : 1 ≤ dist (pt 0 0) (x (t (Fin.last [0, 1].length))) ^ 2 := by
        rw [fin2_dist_sq]
        simp only [pt_apply_zero, pt_apply_one, zero_sub, even_two, Even.neg_pow]
        nlinarith [sq_nonneg (x (t (Fin.last [0, 1].length)) 1)]
      nlinarith [dist_nonneg (x := pt 0 0) (y := x (t (Fin.last [0, 1].length)))]
    exact hnorm_ge.trans (dist_end_le_trajCost htraj)

private lemma erratum1_prefix01_unique_free_minimizer
    {x_M : EuclideanSpace ℝ (Fin 2)}
    (hmin : erratum1Problem.fixedValue (pt 0 0) [0, 1] x_M =
      erratum1Problem.freeValue (pt 0 0) [0, 1]) :
    x_M = pt 1 0 := by
  rw [erratum1_prefix01_freeValue_eq, ControlProblem.fixedValue_def] at hmin
  have hlt : sInf {c : EReal | ∃ x u t,
      FeasibleTraj erratum1Problem (pt 0 0) [0, 1] x u t ∧
        x (t (Fin.last [0, 1].length)) = x_M ∧
        (trajCost erratum1Problem [0, 1] x u t : EReal) = c} < (2 : EReal) := by
    rw [hmin]
    exact EReal.coe_lt_coe_iff.mpr (by norm_num)
  obtain ⟨c, ⟨x, u, t, htraj, hfin, rfl⟩, _⟩ := sInf_lt_iff.mp hlt
  have hmem : x_M ∈ (erratum1Tri 1).closedInterior := by
    have hm := hfin ▸ htraj.last_mem_triRegion
    rw [ControlProblem.mem_triRegion_iff] at hm
    simpa using hm
  have hx0 : 1 ≤ x_M 0 := mem_tri1_coord0_ge_one hmem
  have hle_all : ∀ ε : ℝ, 0 < ε → dist (pt 0 0) x_M ≤ 1 + ε := by
    intro ε hε
    have hltε : sInf {c : EReal | ∃ x u t,
        FeasibleTraj erratum1Problem (pt 0 0) [0, 1] x u t ∧
          x (t (Fin.last [0, 1].length)) = x_M ∧
          (trajCost erratum1Problem [0, 1] x u t : EReal) = c} < ((1 + ε : ℝ) : EReal) := by
      rw [hmin]
      exact EReal.coe_lt_coe_iff.mpr (by linarith)
    obtain ⟨c', ⟨x', u', t', htraj', hfin', rfl⟩, hc'⟩ := sInf_lt_iff.mp hltε
    have hc'' : trajCost erratum1Problem [0, 1] x' u' t' ≤ 1 + ε :=
      (EReal.coe_lt_coe_iff.mp hc').le
    have hd := dist_end_le_trajCost htraj'
    rw [hfin'] at hd
    exact hd.trans hc''
  have hdist_le : dist (pt 0 0) x_M ≤ 1 := le_of_forall_pos_le_add fun ε hε ↦ hle_all ε hε
  have hsq_le : (x_M 0) ^ 2 + (x_M 1) ^ 2 ≤ 1 := by
    have hsq : dist (pt 0 0) x_M ^ 2 ≤ 1 := by nlinarith [dist_nonneg (x := pt 0 0) (y := x_M)]
    rw [fin2_dist_sq] at hsq
    simp only [pt_apply_zero, pt_apply_one, zero_sub, even_two, Even.neg_pow] at hsq
    exact hsq
  have hx0_eq : x_M 0 = 1 := by nlinarith [sq_nonneg (x_M 0 - 1), sq_nonneg (x_M 1)]
  have hx1_eq : x_M 1 = 0 := by nlinarith [sq_nonneg (x_M 1)]
  ext k
  fin_cases k <;> simp [hx0_eq, hx1_eq]

private lemma erratum1_path012_fixedValue_le :
    erratum1Problem.fixedValue (pt 0 0) [0, 1, 2] (pt 2 10) ≤ (Real.sqrt 104 : EReal) := by
  let L : ℝ := Real.sqrt 104
  have hL_pos : 0 < L := Real.sqrt_pos.mpr (by norm_num)
  have hL_sq : L ^ 2 = 104 := Real.sq_sqrt (by norm_num)
  let v : EuclideanSpace ℝ (Fin 2) := L⁻¹ • pt 2 10
  have hv_norm : ‖v‖ = 1 := by
    have hpt : ‖pt 2 10‖ = L := by
      rw [← Real.sqrt_sq (norm_nonneg _), fin2_norm_sq]
      simp [L]
      norm_num
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL_pos.le), hpt, inv_mul_cancel₀ hL_pos.ne']
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ s • v
  let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ v
  let t : Fin 4 → ℝ := fun | 0 => 0 | 1 => L / 2 | 2 => 2 * L / 3 | 3 => L
  have hx_mul : ∀ c : ℝ, (c * L) • v = c • pt 2 10 := by
    intro c
    dsimp [v]
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hL_pos.ne', mul_one]
  have hx_half : (L / 2) • v = pt 1 5 := by
    have h : (1 / 2 * L) • v = (1 / 2 : ℝ) • pt 2 10 := hx_mul (1 / 2)
    have h1 : (1 / 2 : ℝ) * L = L / 2 := by ring
    rw [h1] at h
    rw [h]
    ext k; fin_cases k <;> simp; norm_num
  have hx_two_thirds : (2 * L / 3) • v = pt (4 / 3) (20 / 3) := by
    have h : (2 / 3 * L) • v = (2 / 3 : ℝ) • pt 2 10 := hx_mul (2 / 3)
    have h1 : (2 / 3 : ℝ) * L = 2 * L / 3 := by ring
    rw [h1] at h
    rw [h]
    ext k; fin_cases k <;> simp <;> norm_num
  have hx_full : L • v = pt 2 10 := by
    have h : (1 * L) • v = (1 : ℝ) • pt 2 10 := hx_mul 1
    simpa using h
  have htraj : FeasibleTraj erratum1Problem (pt 0 0) [0, 1, 2] x u t :=
    { seq_nonempty := by decide
      t_zero := rfl
      t_mono := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [t] <;> linarith
      init_eq := by
        change (0 : ℝ) • v = pt 0 0
        ext k; fin_cases k <;> simp
      cont := (continuous_id.smul continuous_const).continuousOn
      state_mem := fun _ _ ↦ trivial
      control_mem := fun _ _ ↦ by simp [Metric.mem_closedBall, u, hv_norm]
      f_int := intervalIntegrable_const
      J_int := intervalIntegrable_const
      hasDeriv := ⟨∅, fun s _ ↦ by
        simpa [x, u] using (hasDerivAt_id s).smul_const v⟩
      tri_mem := fun i s hs ↦ by
        rw [ControlProblem.mem_triRegion_iff]
        simp only [erratum1Problem_pos, id_eq, erratum1Problem_tri]
        fin_cases i
        · change s • v ∈ (erratum1Tri 0).closedInterior
          have ha : (0 : ℝ) • v ∈ (erratum1Tri 0).closedInterior := by
            convert tri0_mem_pt00 using 1
            ext k; fin_cases k <;> simp
          have hb : (L / 2) • v ∈ (erratum1Tri 0).closedInterior := by
            rw [hx_half]
            exact tri0_mem_pt15
          exact affine_seg_mem_convex (convex_closedInterior (erratum1Tri 0)) ha hb hs
        · change s • v ∈ (erratum1Tri 1).closedInterior
          have ha : (L / 2) • v ∈ (erratum1Tri 1).closedInterior := by
            rw [hx_half]
            exact tri1_mem_pt15
          have hb : (2 * L / 3) • v ∈ (erratum1Tri 1).closedInterior := by
            rw [hx_two_thirds]
            exact tri1_mem_pt43_203
          exact affine_seg_mem_convex (convex_closedInterior (erratum1Tri 1)) ha hb hs
        · change s • v ∈ (erratum1Tri 2).closedInterior
          have ha : (2 * L / 3) • v ∈ (erratum1Tri 2).closedInterior := by
            rw [hx_two_thirds]
            exact tri2_mem_pt43_203
          have hb : L • v ∈ (erratum1Tri 2).closedInterior := by
            rw [hx_full]
            exact tri2_mem_pt2_10
          exact affine_seg_mem_convex (convex_closedInterior (erratum1Tri 2)) ha hb hs }
  have hfin : x (t (Fin.last [0, 1, 2].length)) = pt 2 10 := by
    change L • v = pt 2 10
    exact hx_full
  have hcost : trajCost erratum1Problem [0, 1, 2] x u t = L := by
    have ht0 : t 0 = 0 := rfl
    have ht3 : t 3 = L := rfl
    rw [trajCost_eq_integral htraj]
    simp [ht0, ht3]
  rw [ControlProblem.fixedValue_def]
  refine sInf_le ⟨x, u, t, htraj, hfin, ?_⟩
  rw [hcost]

private lemma sqrt_104_lt_one_add_sqrt_101 : Real.sqrt 104 < 1 + Real.sqrt 101 := by
  have h104 : Real.sqrt 104 ^ 2 = 104 := Real.sq_sqrt (by norm_num)
  have h101 : Real.sqrt 101 ^ 2 = 101 := Real.sq_sqrt (by norm_num)
  have h101_gt : (10 : ℝ) < Real.sqrt 101 := by
    nlinarith [Real.sqrt_nonneg 101]
  nlinarith [Real.sqrt_nonneg 104, Real.sqrt_nonneg 101]

/-- **Erratum 1 (Part A — Refutation of Lemma 3)**:
For `erratum1Problem` with `x₀ = (0, 0)` and `x_f = (2, 10)`:
1. `V(x₀, [0, 1]) = 1` with unique free-endpoint optimal terminal state `x_M^{free} = (1, 0)`;
2. Evaluating `\underline{Q}` at `x_M^{free}` yields `1 + √101`, which strictly exceeds
   `Q(x₀, [0, 1, 2], x_f) ≤ √104`. -/
theorem erratum1_refutes_lemma3 :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let x_f : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 10]
    let x_M_free : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    erratum1Problem.freeValue x₀ [0, 1] = 1 ∧
      (∀ x_M, erratum1Problem.fixedValue x₀ [0, 1] x_M =
        erratum1Problem.freeValue x₀ [0, 1] → x_M = x_M_free) ∧
      erratum1Problem.freeLowerBoundAt erratum1Heuristic x₀ [0, 1] x_M_free x_f =
        ((1 + Real.sqrt 101 : ℝ) : EReal) ∧
      erratum1Problem.fixedValue x₀ [0, 1, 2] x_f <
        erratum1Problem.freeLowerBoundAt erratum1Heuristic x₀ [0, 1] x_M_free x_f := by
  have hlb :
      erratum1Problem.freeLowerBoundAt erratum1Heuristic (pt 0 0) [0, 1] (pt 1 0) (pt 2 10) =
        ((1 + Real.sqrt 101 : ℝ) : EReal) := by
    rw [ControlProblem.freeLowerBoundAt_def, erratum1_prefix01_freeValue_eq,
      erratum1Heuristic_def, dist_pt_pt]
    norm_num
  refine ⟨erratum1_prefix01_freeValue_eq, fun _ h ↦ erratum1_prefix01_unique_free_minimizer h,
    hlb, ?_⟩
  change erratum1Problem.fixedValue (pt 0 0) [0, 1, 2] (pt 2 10) <
    erratum1Problem.freeLowerBoundAt erratum1Heuristic (pt 0 0) [0, 1] (pt 1 0) (pt 2 10)
  rw [hlb]
  exact erratum1_path012_fixedValue_le.trans_lt
    (EReal.coe_lt_coe_iff.mpr sqrt_104_lt_one_add_sqrt_101)

private lemma erratum1_path034_fixedValue_le :
    erratum1Problem.fixedValue (pt 0 0) [0, 3, 4] (pt 2 10) ≤
      ((1 + Real.sqrt 101 : ℝ) : EReal) := by
  let L₁ : ℝ := Real.sqrt 101
  have hL₁_pos : 0 < L₁ := Real.sqrt_pos.mpr (by norm_num)
  have hL₁_sq : L₁ ^ 2 = 101 := Real.sq_sqrt (by norm_num)
  let v₁ : EuclideanSpace ℝ (Fin 2) := L₁⁻¹ • pt 1 10
  let v₂ : EuclideanSpace ℝ (Fin 2) := pt 1 0
  have hv₁_norm : ‖v₁‖ = 1 := by
    have hpt : ‖pt 1 10‖ = L₁ := by
      rw [← Real.sqrt_sq (norm_nonneg _), fin2_norm_sq]
      simp [L₁]
      norm_num
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL₁_pos.le), hpt,
      inv_mul_cancel₀ hL₁_pos.ne']
  have hv₂_norm : ‖v₂‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), fin2_norm_sq]
    simp [v₂]
  have hx_end1 : L₁ • v₁ = pt 1 10 := by
    dsimp [v₁]
    rw [smul_smul, mul_inv_cancel₀ hL₁_pos.ne', one_smul]
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦
    if s ≤ L₁ then s • v₁ else pt 1 10 + (s - L₁) • v₂
  let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦
    if s ≤ L₁ then v₁ else v₂
  let t : Fin 4 → ℝ := fun | 0 => 0 | 1 => L₁ | 2 => L₁ | 3 => L₁ + 1
  have hcont_left : ContinuousOn x (Icc 0 L₁) :=
    ((continuous_id.smul continuous_const : Continuous (fun s : ℝ ↦ s • v₁)).continuousOn).congr
      fun s hs ↦ by simp [x, hs.2]
  have hcont_right : ContinuousOn x (Icc L₁ (L₁ + 1)) := by
    have hc : ContinuousOn (fun s : ℝ ↦ pt 1 10 + (s - L₁) • v₂) (Icc L₁ (L₁ + 1)) :=
      continuousOn_const.add
        ((continuous_id.sub continuous_const).smul continuous_const).continuousOn
    refine hc.congr fun s hs ↦ ?_
    by_cases hle : s ≤ L₁
    · have hseq : s = L₁ := le_antisymm hle hs.1
      simp [x, hseq, hx_end1]
    · simp [x, hle]
  have hcont : ContinuousOn x (Icc (t 0) (t (Fin.last [0, 3, 4].length))) := by
    change ContinuousOn x (Icc 0 (L₁ + 1))
    rw [← Icc_union_Icc_eq_Icc hL₁_pos.le (by linarith)]
    exact hcont_left.union_of_isClosed hcont_right isClosed_Icc isClosed_Icc
  have hf_int1 : IntervalIntegrable (fun s ↦ erratum1Problem.f (x s) (u s)) volume 0 L₁ := by
    refine (intervalIntegrable_const (c := v₁)).congr fun s hs ↦ ?_
    rw [uIoc_of_le hL₁_pos.le] at hs
    simp [u, hs.2]
  have hf_int2 :
      IntervalIntegrable (fun s ↦ erratum1Problem.f (x s) (u s)) volume L₁ (L₁ + 1) := by
    refine (intervalIntegrable_const (c := v₂)).congr fun s hs ↦ ?_
    rw [uIoc_of_le (by linarith)] at hs
    simp [u, not_le.mpr hs.1]
  have htraj : FeasibleTraj erratum1Problem (pt 0 0) [0, 3, 4] x u t :=
    { seq_nonempty := by decide
      t_zero := rfl
      t_mono := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [t] <;> linarith
      init_eq := by
        change x 0 = pt 0 0
        simp only [x, hL₁_pos.le, ↓reduceIte]
        ext k; fin_cases k <;> simp
      cont := hcont
      state_mem := fun _ _ ↦ trivial
      control_mem := fun s _ ↦ by
        dsimp [u]
        split_ifs <;> simp [Metric.mem_closedBall, hv₁_norm, hv₂_norm]
      f_int := hf_int1.trans hf_int2
      J_int := intervalIntegrable_const
      hasDeriv := ⟨{L₁}, fun s hs ↦ by
        dsimp [t] at hs
        have hne : s ≠ L₁ := by simpa using hs.2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hd : HasDerivAt (fun r : ℝ ↦ r • v₁) v₁ s := by
            simpa using (hasDerivAt_id s).smul_const v₁
          have heq : x =ᶠ[nhds s] (fun r : ℝ ↦ r • v₁) := by
            filter_upwards [Iio_mem_nhds hlt] with r hr
            simp [x, hr.le]
          simp only [erratum1Problem_f, u, hlt.le, ↓reduceIte]
          exact hd.congr_of_eventuallyEq heq
        · have hd : HasDerivAt (fun r : ℝ ↦ pt 1 10 + (r - L₁) • v₂) v₂ s := by
            have h1 : HasDerivAt (fun r : ℝ ↦ r - L₁) 1 s := (hasDerivAt_id s).sub_const L₁
            simpa using (h1.smul_const v₂).const_add (pt 1 10)
          have heq : x =ᶠ[nhds s] (fun r : ℝ ↦ pt 1 10 + (r - L₁) • v₂) := by
            filter_upwards [Ioi_mem_nhds hgt] with r hr
            simp [x, not_le.mpr hr]
          simp only [erratum1Problem_f, u, not_le.mpr hgt, ↓reduceIte]
          exact hd.congr_of_eventuallyEq heq⟩
      tri_mem := fun i s hs ↦ by
        rw [ControlProblem.mem_triRegion_iff]
        simp only [erratum1Problem_pos, id_eq, erratum1Problem_tri]
        fin_cases i
        · have hle : s ≤ L₁ := hs.2
          change x s ∈ (erratum1Tri 0).closedInterior
          simp only [x, hle, ↓reduceIte]
          have ha : (0 : ℝ) • v₁ ∈ (erratum1Tri 0).closedInterior := by
            convert tri0_mem_pt00 using 1
            ext k; fin_cases k <;> simp
          have hb : L₁ • v₁ ∈ (erratum1Tri 0).closedInterior := by
            rw [hx_end1]
            exact tri0_mem_pt1_10
          exact affine_seg_mem_convex (convex_closedInterior (erratum1Tri 0)) ha hb hs
        · have hseq : s = L₁ := le_antisymm hs.2 hs.1
          change x s ∈ (erratum1Tri 3).closedInterior
          simp only [x, hseq, le_rfl, ↓reduceIte, hx_end1]
          exact tri3_mem_pt1_10
        · change x s ∈ (erratum1Tri 4).closedInterior
          by_cases hle : s ≤ L₁
          · have hseq : s = L₁ := le_antisymm hle hs.1
            simp only [x, hseq, le_rfl, ↓reduceIte, hx_end1]
            exact tri4_mem_pt1_10
          · dsimp [t] at hs
            simp only [x, hle, ↓reduceIte]
            have hshift : pt 1 10 + (s - L₁) • v₂ =
                (1 - (s - L₁)) • pt 1 10 + (s - L₁) • pt 2 10 := by
              ext k; fin_cases k <;> simp [v₂] <;> ring
            rw [hshift]
            have h0 : 0 ≤ s - L₁ := by linarith [hs.1]
            have h1 : 0 ≤ 1 - (s - L₁) := by linarith [hs.2]
            exact (convex_closedInterior (erratum1Tri 4)) tri4_mem_pt1_10 tri4_mem_pt2_10
              h1 h0 (by ring) }
  have hfin : x (t (Fin.last [0, 3, 4].length)) = pt 2 10 := by
    have hnle : ¬ L₁ + 1 ≤ L₁ := by linarith
    change x (L₁ + 1) = pt 2 10
    simp only [x, hnle, ↓reduceIte]
    ext k; fin_cases k <;> simp [v₂]; norm_num
  have hcost : trajCost erratum1Problem [0, 3, 4] x u t = 1 + Real.sqrt 101 := by
    have ht0 : t 0 = 0 := rfl
    rw [trajCost_eq_integral htraj]
    simp [ht0]
    ring
  rw [ControlProblem.fixedValue_def]
  refine sInf_le ⟨x, u, t, htraj, hfin, ?_⟩
  rw [hcost]

private lemma dist_sum_ge_one_add_sqrt_101 {q : EuclideanSpace ℝ (Fin 2)}
    (hq0 : q 0 ≤ 1) (hq1 : 10 ≤ q 1) :
    1 + Real.sqrt 101 ≤ dist (pt 0 0) q + dist q (pt 2 10) := by
  have hd1 : Real.sqrt ((q 0) ^ 2 + 100) ≤ dist (pt 0 0) q := by
    rw [← Real.sqrt_sq dist_nonneg, fin2_dist_sq]
    refine Real.sqrt_le_sqrt ?_
    simp only [pt_apply_zero, pt_apply_one, zero_sub, even_two, Even.neg_pow]
    nlinarith
  have hd2 : 2 - q 0 ≤ dist q (pt 2 10) := by
    have hsq : (2 - q 0) ^ 2 ≤ dist q (pt 2 10) ^ 2 := by
      rw [fin2_dist_sq]
      simp only [pt_apply_zero, pt_apply_one]
      nlinarith [sq_nonneg (q 1 - 10)]
    nlinarith [dist_nonneg (x := q) (y := pt 2 10)]
  have hsq100 : Real.sqrt ((q 0) ^ 2 + 100) ^ 2 = (q 0) ^ 2 + 100 :=
    Real.sq_sqrt (by positivity)
  have hsq101 : Real.sqrt 101 ^ 2 = 101 := Real.sq_sqrt (by norm_num)
  have h101_ge_one : (1 : ℝ) ≤ Real.sqrt 101 := by
    nlinarith [Real.sqrt_nonneg 101]
  have halg : Real.sqrt 101 ≤ Real.sqrt ((q 0) ^ 2 + 100) + (1 - q 0) := by
    nlinarith [Real.sqrt_nonneg ((q 0) ^ 2 + 100), Real.sqrt_nonneg 101]
  linarith

private lemma erratum1_path034_fixedValue_eq :
    erratum1Problem.fixedValue (pt 0 0) [0, 3, 4] (pt 2 10) =
      ((1 + Real.sqrt 101 : ℝ) : EReal) := by
  apply le_antisymm erratum1_path034_fixedValue_le
  rw [ControlProblem.fixedValue_def]
  refine le_sInf ?_
  rintro c ⟨x, u, t, htraj, hfin, rfl⟩
  rw [EReal.coe_le_coe_iff]
  have ht02 : t 0 ≤ t 2 := htraj.t_mono (by decide)
  have ht23 : t 2 ≤ t 3 := htraj.t_mono (by decide)
  have ht03 : t 0 ≤ t 3 := le_trans ht02 ht23
  let q := x (t 2)
  have hq3 : q ∈ (erratum1Tri 3).closedInterior := by
    have hm := htraj.tri_mem 1 (t 2) ⟨htraj.t_mono (by decide), le_rfl⟩
    rw [ControlProblem.mem_triRegion_iff] at hm
    simpa [q] using hm
  have hq4 : q ∈ (erratum1Tri 4).closedInterior := by
    have hm := htraj.tri_mem 2 (t 2) ⟨le_rfl, htraj.t_mono (by decide)⟩
    rw [ControlProblem.mem_triRegion_iff] at hm
    simpa [q] using hm
  obtain ⟨F, hF⟩ := htraj.hasDeriv
  have hf_int : IntervalIntegrable u volume (t 0) (t 3) := htraj.f_int
  have hf_int1 : IntervalIntegrable u volume (t 0) (t 2) := by
    refine hf_int.mono_set ?_
    rw [uIcc_of_le ht02, uIcc_of_le ht03]
    exact Icc_subset_Icc le_rfl ht23
  have hf_int2 : IntervalIntegrable u volume (t 2) (t 3) := by
    refine hf_int.mono_set ?_
    rw [uIcc_of_le ht23, uIcc_of_le ht03]
    exact Icc_subset_Icc ht02 le_rfl
  have hftc1 : ∫ s in t 0..t 2, u s = q - x (t 0) := by
    refine ftc_finset_breakpoints ht02 (htraj.cont.mono (Icc_subset_Icc le_rfl ht23)) F ?_ hf_int1
    intro s hs
    exact hF s ⟨⟨hs.1.1, hs.1.2.trans_le ht23⟩, hs.2⟩
  have hftc2 : ∫ s in t 2..t 3, u s = x (t 3) - q := by
    refine ftc_finset_breakpoints ht23 (htraj.cont.mono (Icc_subset_Icc ht02 le_rfl)) F ?_ hf_int2
    intro s hs
    exact hF s ⟨⟨ht02.trans_lt hs.1.1, hs.1.2⟩, hs.2⟩
  have hd1 : dist (pt 0 0) q ≤ t 2 - t 0 := by
    rw [← htraj.init_eq, dist_eq_norm, norm_sub_rev, ← hftc1]
    calc
      ‖∫ s in t 0..t 2, u s‖ ≤ ∫ s in t 0..t 2, ‖u s‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht02
      _ ≤ ∫ _ in t 0..t 2, (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on ht02 hf_int1.norm intervalIntegrable_const ?_
        intro s hs
        have hu := htraj.control_mem s ⟨hs.1, hs.2.trans ht23⟩
        simpa [Metric.mem_closedBall] using hu
      _ = t 2 - t 0 := by simp
  have hd2 : dist q (pt 2 10) ≤ t 3 - t 2 := by
    have hfin' : x (t 3) = pt 2 10 := hfin
    rw [← hfin', dist_eq_norm, norm_sub_rev, ← hftc2]
    calc
      ‖∫ s in t 2..t 3, u s‖ ≤ ∫ s in t 2..t 3, ‖u s‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht23
      _ ≤ ∫ _ in t 2..t 3, (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on ht23 hf_int2.norm intervalIntegrable_const ?_
        intro s hs
        have hu := htraj.control_mem s ⟨ht02.trans hs.1, hs.2⟩
        simpa [Metric.mem_closedBall] using hu
      _ = t 3 - t 2 := by simp
  have hcost : trajCost erratum1Problem [0, 3, 4] x u t = t 3 - t 0 := by
    rw [trajCost_eq_integral htraj]
    have h1 : ∫ s in t 0..t (Fin.last [0, 3, 4].length), erratum1Problem.J s (x s) (u s) =
        ∫ _ in t 0..t 3, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun _ _ ↦ by simp
    rw [h1]
    simp
  have hbound := dist_sum_ge_one_add_sqrt_101
    (mem_tri3_coord0_le_one hq3) (mem_tri4_coord1_ge_ten hq4)
  linarith

/-- **Erratum 1 (Part B — Refutation of Theorem 1)**:
The complete sequence `S* = [0, 3, 4]` satisfies the paper's termination inequality
`Q(x₀, S*, x_f) ≤ V(x₀, [0, 1]) + h(x_M^{free}, x_f) = 1 + √101`, yet the extension `[0, 1, 2]`
has strictly smaller fixed-endpoint cost `Q(x₀, [0, 1, 2], x_f) < Q(x₀, [0, 3, 4], x_f)`. -/
theorem erratum1_refutes_theorem1 :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let x_f : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 10]
    let x_M_free : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    erratum1Problem.IsCompleteSeq x₀ x_f [0, 3, 4] ∧
      erratum1Problem.IsCompleteSeq x₀ x_f [0, 1, 2] ∧
      erratum1Problem.fixedValue x₀ [0, 3, 4] x_f ≤
        erratum1Problem.freeLowerBoundAt erratum1Heuristic x₀ [0, 1] x_M_free x_f ∧
      erratum1Problem.fixedValue x₀ [0, 1, 2] x_f <
        erratum1Problem.fixedValue x₀ [0, 3, 4] x_f := by
  dsimp only
  obtain ⟨_, _, hlb0, hlt0⟩ := erratum1_refutes_lemma3
  have hlb :
      erratum1Problem.freeLowerBoundAt erratum1Heuristic (pt 0 0) [0, 1] (pt 1 0) (pt 2 10) =
        ((1 + Real.sqrt 101 : ℝ) : EReal) := hlb0
  have hlt :
      erratum1Problem.fixedValue (pt 0 0) [0, 1, 2] (pt 2 10) <
        erratum1Problem.freeLowerBoundAt erratum1Heuristic (pt 0 0) [0, 1] (pt 1 0) (pt 2 10) :=
    hlt0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ControlProblem.isCompleteSeq_def]
    refine ⟨by decide, ?_, ?_⟩
    · rw [ControlProblem.mem_triRegion_iff]
      exact tri0_mem_pt00
    · rw [ControlProblem.mem_triRegion_iff]
      exact tri4_mem_pt2_10
  · rw [ControlProblem.isCompleteSeq_def]
    refine ⟨by decide, ?_, ?_⟩
    · rw [ControlProblem.mem_triRegion_iff]
      exact tri0_mem_pt00
    · rw [ControlProblem.mem_triRegion_iff]
      exact tri2_mem_pt2_10
  · change erratum1Problem.fixedValue (pt 0 0) [0, 3, 4] (pt 2 10) ≤
      erratum1Problem.freeLowerBoundAt erratum1Heuristic (pt 0 0) [0, 1] (pt 1 0) (pt 2 10)
    rw [hlb, erratum1_path034_fixedValue_eq]
  · change erratum1Problem.fixedValue (pt 0 0) [0, 1, 2] (pt 2 10) <
      erratum1Problem.fixedValue (pt 0 0) [0, 3, 4] (pt 2 10)
    rw [erratum1_path034_fixedValue_eq, ← hlb]
    exact hlt

/-- Paper's heuristic lower bound `\underline{Q}^{paper}(x₀, S, x_f)` evaluated at the unique
free-endpoint minimizer of `V(x₀, S)` on reachable prefixes (`x₀ = (0, 0)` on `[0]` and `[0, 3]`,
`x_M^{free} = (1, 0)` on `[0, 1]`). -/
noncomputable def erratum1PaperLb (S : List (Fin 5)) : EReal :=
  if S = [0] then
    erratum1Problem.freeLowerBoundAt erratum1Heuristic (pt 0 0) [0] (pt 0 0) (pt 2 10)
  else if S = [0, 1] then
    erratum1Problem.freeLowerBoundAt erratum1Heuristic (pt 0 0) [0, 1] (pt 1 0) (pt 2 10)
  else if S = [0, 3] then
    erratum1Problem.freeLowerBoundAt erratum1Heuristic (pt 0 0) [0, 3] (pt 0 0) (pt 2 10)
  else
    erratum1Problem.jointInfLowerBound erratum1Heuristic (pt 0 0) S (pt 2 10)

private lemma erratum1_prefix03_freeValue_eq :
    erratum1Problem.freeValue (pt 0 0) [0, 3] = 0 := by
  apply le_antisymm
  · rw [ControlProblem.freeValue_def]
    let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ pt 0 0
    let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let t : Fin 3 → ℝ := fun _ ↦ 0
    have hmem3 : pt 0 0 ∈ (erratum1Tri 3).closedInterior := by
      refine mem_triangle_of_weights (erratum1Tri 3) (1 / 2) (1 / 2) 0 (by norm_num) (by norm_num)
        le_rfl (by norm_num) ?_
      ext k; fin_cases k <;> simp [erratum1Tri, mkPlanarTri]
    have htraj : FeasibleTraj erratum1Problem (pt 0 0) [0, 3] x u t :=
      { seq_nonempty := by decide
        t_zero := rfl
        t_mono := fun _ _ _ ↦ le_rfl
        init_eq := rfl
        cont := continuousOn_const
        state_mem := fun _ _ ↦ trivial
        control_mem := fun _ _ ↦ by simp [u]
        f_int := IntervalIntegrable.refl
        J_int := IntervalIntegrable.refl
        hasDeriv := ⟨∅, fun s hs ↦ by simp [t] at hs⟩
        tri_mem := fun i _ _ ↦ by
          rw [ControlProblem.mem_triRegion_iff]
          simp only [erratum1Problem_pos, id_eq, erratum1Problem_tri]
          fin_cases i
          · exact tri0_mem_pt00
          · exact hmem3 }
    have hcost : trajCost erratum1Problem [0, 3] x u t = 0 := by
      rw [trajCost_def]
      simp [t, intervalIntegral.integral_same]
    refine sInf_le ⟨x, u, t, htraj, ?_⟩
    rw [hcost]
    rfl
  · exact erratum1Problem.freeValue_nonneg erratum1Problem_nonnegCost (pt 0 0) [0, 3]

private lemma erratum1PaperLb_prefix01 :
    erratum1PaperLb [0, 1] = ((1 + Real.sqrt 101 : ℝ) : EReal) := by
  have hne : ([0, 1] : List (Fin 5)) ≠ [0] := by decide
  simp only [erratum1PaperLb, hne, ↓reduceIte]
  obtain ⟨_, _, hlb, _⟩ := erratum1_refutes_lemma3
  exact hlb

private lemma erratum1PaperLb_prefix03 :
    erratum1PaperLb [0, 3] = (Real.sqrt 104 : EReal) := by
  have hne1 : ([0, 3] : List (Fin 5)) ≠ [0] := by decide
  have hne2 : ([0, 3] : List (Fin 5)) ≠ [0, 1] := by decide
  simp only [erratum1PaperLb, hne1, hne2, ↓reduceIte, ControlProblem.freeLowerBoundAt_def,
    erratum1_prefix03_freeValue_eq, erratum1Heuristic_def, zero_add]
  congr 1
  rw [dist_pt_pt]
  norm_num

/-- **Erratum 1 (Part C — Refutation of Theorem 2 / Algorithm 1)**:
Running Algorithm 1 (`alg1Run`) with the paper's lower bound `erratum1PaperLb`
terminates in 3 iterations returning the suboptimal path `[0, 3, 4]` of cost `1 + √101`, missing
the strictly cheaper simple minimal goal walk `[0, 1, 2]`. -/
theorem erratum1_refutes_alg1 :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let x_f : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 10]
    let isGoal : Fin 5 → Bool := fun T ↦ decide (T = 2 ∨ T = 4)
    let costQ : List (Fin 5) → EReal := fun S ↦ erratum1Problem.fixedValue x₀ S x_f
    let st₀ := PlannerState.initWithGoalCheck isGoal costQ (0 : Fin 5)
    let fuel := simplePotential (Fintype.card (Fin 5)) st₀.openList + 1
    alg1Run fuel true erratum1Neighbors isGoal erratum1PaperLb costQ st₀ =
        (some [0, 3, 4], ((1 + Real.sqrt 101 : ℝ) : EReal)) ∧
      IsMinimalGoalWalk erratum1Adj 0 isGoal [0, 1, 2] ∧
      ([0, 1, 2] : List (Fin 5)).Nodup ∧
      costQ [0, 1, 2] < ((1 + Real.sqrt 101 : ℝ) : EReal) := by
  intro x₀ x_f isGoal costQ st₀ fuel
  have hgoal0 : isGoal 0 = false := by decide
  have hst₀ : st₀ = ⟨[[0]], none, ⊤⟩ := by
    simp [st₀, PlannerState.initWithGoalCheck_of_not_goal hgoal0, PlannerState.init_def]
  have hstep1 : alg1Step true erratum1Neighbors isGoal erratum1PaperLb costQ ⟨[[0]], none, ⊤⟩ =
      .continue ⟨[[0, 3], [0, 1]], none, ⊤⟩ := by
    rw [alg1Step_def, popMinBy_singleton]
    simp [expandCandidates_def, erratum1Neighbors, expandNeighbors_def, expandNeighbor_def,
      isGoal]
  have hlt_lb : erratum1PaperLb [0, 3] < erratum1PaperLb [0, 1] := by
    rw [erratum1PaperLb_prefix03, erratum1PaperLb_prefix01]
    exact EReal.coe_lt_coe_iff.mpr sqrt_104_lt_one_add_sqrt_101
  have hpop2 : popMinBy erratum1PaperLb [[0, 3], [0, 1]] = some ([0, 3], [[0, 1]]) := by
    rcases popMinBy_pair_cases erratum1PaperLb [0, 3] [0, 1] with ⟨h, _⟩ | ⟨_, hle⟩
    · exact h
    · exact absurd hle (not_le.mpr hlt_lb)
  have hcost034 : costQ [0, 3, 4] = ((1 + Real.sqrt 101 : ℝ) : EReal) :=
    erratum1_path034_fixedValue_eq
  have hstep2 :
      alg1Step true erratum1Neighbors isGoal erratum1PaperLb costQ ⟨[[0, 3], [0, 1]], none, ⊤⟩ =
        .continue ⟨[[0, 1]], some [0, 3, 4], ((1 + Real.sqrt 101 : ℝ) : EReal)⟩ := by
    have h1_ne_top : (1 : EReal) ≠ ⊤ := EReal.coe_ne_top 1
    rw [alg1Step_def, hpop2]
    simp [expandCandidates_def, erratum1Neighbors, expandNeighbors_def, expandNeighbor_def,
      isGoal, hcost034, h1_ne_top]
  have hstep3 :
      alg1Step true erratum1Neighbors isGoal erratum1PaperLb costQ
          ⟨[[0, 1]], some [0, 3, 4], ((1 + Real.sqrt 101 : ℝ) : EReal)⟩ =
        .terminated (some [0, 3, 4]) ((1 + Real.sqrt 101 : ℝ) : EReal) := by
    rw [alg1Step_def, popMinBy_singleton]
    simp [erratum1PaperLb_prefix01]
  have hfuel_ge : 3 ≤ fuel := by
    dsimp [fuel]
    rw [hst₀]
    simp [simplePotential_def]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hfuel_ge
  have hrun : alg1Run fuel true erratum1Neighbors isGoal erratum1PaperLb costQ st₀ =
      (some [0, 3, 4], ((1 + Real.sqrt 101 : ℝ) : EReal)) := by
    rw [hst₀, hk, show 3 + k = (k + 2) + 1 by omega, alg1Run_succ, hstep1]
    dsimp only
    rw [show k + 2 = (k + 1) + 1 by omega, alg1Run_succ, hstep2]
    dsimp only
    rw [alg1Run_succ, hstep3]
  have hwalk012 : IsMinimalGoalWalk erratum1Adj 0 isGoal [0, 1, 2] := by
    rw [isMinimalGoalWalk_def]
    refine ⟨by decide, rfl, ?_, by decide, ?_⟩
    · simp [erratum1Adj]
    · intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      rcases i with _ | _ | i
      · simp [isGoal]
      · simp [isGoal]
      · omega
  refine ⟨hrun, hwalk012, by decide, ?_⟩
  change erratum1Problem.fixedValue (pt 0 0) [0, 1, 2] (pt 2 10) < ((1 + Real.sqrt 101 : ℝ) : EReal)
  exact erratum1_path012_fixedValue_le.trans_lt
    (EReal.coe_lt_coe_iff.mpr sqrt_104_lt_one_add_sqrt_101)

end Erratum1

/-! ### Section 2: Erratum 2 Counterexamples (Lemma 4) -/

section Erratum2

private def chain2Adj : SimpleGraph (Fin 2) where
  Adj i j := i ≠ j
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

private def chain2Neighbors : Fin 2 → List (Fin 2)
  | 0 => [1]
  | 1 => [0]

/-- **Erratum 2 (Part A — Length-1 complete sequence `[0]` when `x_f ∈ T₀`)**:
Starting from `PlannerState.init 0` on `0 ~ 1` with `isGoal 0 = true` and `isGoal 1 = false`,
a single step of `alg1Step` produces `openList = [[0, 1]]` and `bestSeq = none`, so `openList`
contains no prefix of the complete sequence `[0]`. -/
theorem erratum2_length1_goal_not_in_openList :
    let adj : SimpleGraph (Fin 2) :=
      { Adj := fun i j ↦ i ≠ j
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ h rfl⟩ }
    let neighbors : Fin 2 → List (Fin 2) := fun i ↦ if i = 0 then [1] else [0]
    let isGoal : Fin 2 → Bool := fun i ↦ decide (i = 0)
    let lb : List (Fin 2) → EReal := fun _ ↦ 0
    let costQ : List (Fin 2) → EReal := fun _ ↦ 1
    ∃ st₁,
      alg1Step true neighbors isGoal lb costQ (PlannerState.init 0) = .continue st₁ ∧
      IsMinimalGoalWalk adj 0 isGoal [0] ∧
      (¬ ∃ S' ∈ st₁.openList, S' <+: [0]) ∧
      st₁.bestSeq = none := by
  intro adj neighbors isGoal lb costQ
  refine ⟨⟨[[0, 1]], none, ⊤⟩, ?_, ?_, ?_, rfl⟩
  · rw [alg1Step_def, PlannerState.init_def, popMinBy_singleton]
    simp [expandCandidates_def, neighbors, expandNeighbors_def, expandNeighbor_def, isGoal]
  · rw [isMinimalGoalWalk_def]
    refine ⟨by decide, rfl, List.isChain_singleton 0, by decide, fun i hi ↦ by simp at hi⟩
  · simp

/-- **Erratum 2 (Part B — Expanded complete sequence `[0, 1]`)**:
On `0 ~ 1 ~ 2` with `isGoal 0 = false`, `isGoal 1 = true`, `isGoal 2 = false`, one step of
`alg1Step` from `PlannerState.init 0` sets `bestSeq = some [0, 1]` and `openList = []`,
leaving no prefix of `[0, 1]` or `[0, 1, 2]` in `openList`. -/
theorem erratum2_expanded_goal_not_in_openList :
    let adj : SimpleGraph (Fin 3) :=
      { Adj := fun i j ↦
          (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
        symm := ⟨fun _ _ h ↦ by
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
        loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩ }
    let neighbors : Fin 3 → List (Fin 3) := fun i ↦
      if i = 0 then [1] else if i = 1 then [0, 2] else [1]
    let isGoal : Fin 3 → Bool := fun i ↦ decide (i = 1)
    let lb : List (Fin 3) → EReal := fun _ ↦ 0
    let costQ : List (Fin 3) → EReal := fun _ ↦ 1
    ∃ st₁,
      alg1Step false neighbors isGoal lb costQ (PlannerState.init 0) = .continue st₁ ∧
      IsMinimalGoalWalk adj 0 isGoal [0, 1] ∧
      ([0, 1, 2] : List (Fin 3)).IsChain adj.Adj ∧
      (¬ ∃ S' ∈ st₁.openList, S' <+: [0, 1]) ∧
      (¬ ∃ S' ∈ st₁.openList, S' <+: [0, 1, 2]) := by
  intro adj neighbors isGoal lb costQ
  refine ⟨⟨[], some [0, 1], 1⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have h1_lt_top : (1 : EReal) < ⊤ := EReal.coe_lt_top 1
    rw [alg1Step_def, PlannerState.init_def, popMinBy_singleton]
    simp [expandCandidates_def, neighbors, expandNeighbors_def, expandNeighbor_def, isGoal, costQ,
      h1_lt_top]
  · rw [isMinimalGoalWalk_def]
    refine ⟨by decide, rfl, ?_, by decide, fun i hi ↦ ?_⟩
    · simp [adj]
    · simp only [List.length_cons, List.length_nil] at hi
      rcases i with _ | i
      · simp [isGoal]
      · omega
  · simp [adj]
  · simp
  · simp

end Erratum2

/-! ### Section 3: Erratum 3 Counterexample (Local Coordinate Eq. `(14)`) -/

section Erratum3

/-- Unamended local-coordinate inequalities from Eq. `(14)` (`content/method.tex:372-377`):
`0 ≤ p'_1 ≤ 1`, `0 ≤ p'_2 ≤ 1`, and `p'_1 - p'_2 ≤ 0`. -/
def paperLocalCoordIneqs (p' : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (0 ≤ p' 0 ∧ p' 0 ≤ 1) ∧ (0 ≤ p' 1 ∧ p' 1 ≤ 1) ∧ p' 0 - p' 1 ≤ 0

/-- Definitional unfolding of `paperLocalCoordIneqs`. -/
theorem paperLocalCoordIneqs_def (p' : EuclideanSpace ℝ (Fin 2)) :
    paperLocalCoordIneqs p' =
      ((0 ≤ p' 0 ∧ p' 0 ≤ 1) ∧ (0 ≤ p' 1 ∧ p' 1 ≤ 1) ∧ p' 0 - p' 1 ≤ 0) := by
  rfl

/-- **Erratum 3 (Universal Exterior Counterexample)**:
For every non-degenerate planar triangle `T`, `p' = (0, 1)` satisfies `paperLocalCoordIneqs p'`,
yet `localToGlobal T p' ∉ T.closedInterior`. -/
theorem erratum3_paper_ineq_admits_exterior_point
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    let p' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    paperLocalCoordIneqs p' ∧ localToGlobal T p' ∉ T.closedInterior := by
  intro p'
  refine ⟨by norm_num [paperLocalCoordIneqs_def, p'], ?_⟩
  rw [localToGlobal_mem_closedInterior_iff]
  norm_num [p']

/-- **Erratum 3 (Universal Vertex Exclusion Counterexample)**:
For every non-degenerate planar triangle `T`, vertex `v_2 = T.points 1 ∈ T.closedInterior` has
unique local coordinates `p' = (1, 0)`, which violate `paperLocalCoordIneqs p'`. -/
theorem erratum3_paper_ineq_excludes_vertex2
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    let p' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    T.points 1 ∈ T.closedInterior ∧
      localToGlobal T p' = T.points 1 ∧
      ¬ paperLocalCoordIneqs p' := by
  intro p'
  refine ⟨T.point_mem_closedInterior 1, ?_, ?_⟩
  · rw [localToGlobal_eq_barycentric]
    simp [p']
  · norm_num [paperLocalCoordIneqs_def, p']

/-- Concrete Figure 3 witness that `p' = (0, 1)` satisfies `paperLocalCoordIneqs` yet maps
outside `fig3Triangle.closedInterior`. -/
theorem erratum3_fig3_exterior_witness :
    let p' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    paperLocalCoordIneqs p' ∧
      localToGlobal fig3Triangle p' ∉ fig3Triangle.closedInterior :=
  erratum3_paper_ineq_admits_exterior_point fig3Triangle

/-- Concrete Figure 3 witness that vertex `v_2 = fig3Triangle.points 1` in
`fig3Triangle.closedInterior` has local coordinates `p' = (1, 0)` violating
`paperLocalCoordIneqs`. -/
theorem erratum3_fig3_excludes_vertex2 :
    let p' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    fig3Triangle.points 1 ∈ fig3Triangle.closedInterior ∧
      localToGlobal fig3Triangle p' = fig3Triangle.points 1 ∧
      ¬ paperLocalCoordIneqs p' :=
  erratum3_paper_ineq_excludes_vertex2 fig3Triangle

end Erratum3

/-! ### Section 4: Joint End-to-End Non-Vacuity Witness for the Repaired Planner -/

section NonVacuityWitness

/-- **Joint End-to-End Non-Vacuity Witness**:
All hypotheses of `ControlProblem.alg1Run_optimal_for_controlProblem` hold jointly on
`erratum1Problem` with the repaired lower bound `jointInfLowerBound erratum1Heuristic`, and
`alg1Run` returns the globally optimal simple minimal goal walk `[0, 1, 2]`. -/
theorem erratum1_joint_nonvacuity_witness :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let x_f : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 10]
    let isGoal : Fin 5 → Bool := fun T ↦ decide (T = 2 ∨ T = 4)
    let costQ : List (Fin 5) → EReal := fun S ↦ erratum1Problem.fixedValue x₀ S x_f
    let lb : List (Fin 5) → EReal := fun S ↦
      erratum1Problem.jointInfLowerBound erratum1Heuristic x₀ S x_f
    let st₀ := PlannerState.initWithGoalCheck isGoal costQ (0 : Fin 5)
    let fuel := simplePotential (Fintype.card (Fin 5)) st₀.openList + 1
    erratum1Problem.IsAutonomous ∧
      erratum1Problem.IsAdmissibleHeuristic erratum1Heuristic ∧
      (∀ u v, v ∈ erratum1Neighbors u ↔ erratum1Adj.Adj u v) ∧
      (∀ T, (erratum1Neighbors T).Nodup) ∧
      alg1Run fuel true erratum1Neighbors isGoal lb costQ st₀ =
        (some [0, 1, 2], costQ [0, 1, 2]) ∧
      IsMinimalGoalWalk erratum1Adj 0 isGoal [0, 1, 2] ∧
      ([0, 1, 2] : List (Fin 5)).Nodup ∧
      ∀ W, IsMinimalGoalWalk erratum1Adj 0 isGoal W → W.Nodup →
        costQ [0, 1, 2] ≤ costQ W := by
  intro x₀ x_f isGoal costQ lb st₀ fuel
  have hgoal0 : isGoal 0 = false := by decide
  have hst₀ : st₀ = ⟨[[0]], none, ⊤⟩ := by
    simp [st₀, PlannerState.initWithGoalCheck_of_not_goal hgoal0, PlannerState.init_def]
  have hcost034 : costQ [0, 3, 4] = ((1 + Real.sqrt 101 : ℝ) : EReal) :=
    erratum1_path034_fixedValue_eq
  have hcost012_lt : costQ [0, 1, 2] < costQ [0, 3, 4] := by
    rw [hcost034]
    change erratum1Problem.fixedValue (pt 0 0) [0, 1, 2] (pt 2 10) <
      ((1 + Real.sqrt 101 : ℝ) : EReal)
    exact erratum1_path012_fixedValue_le.trans_lt
      (EReal.coe_lt_coe_iff.mpr sqrt_104_lt_one_add_sqrt_101)
  have hcost012_ne_top : costQ [0, 1, 2] ≠ ⊤ := ne_top_of_lt hcost012_lt
  have hlb01_le : lb [0, 1] ≤ costQ [0, 1, 2] :=
    erratum1Problem.jointInfLowerBound_sound erratum1Problem_isAutonomous
      erratum1Heuristic_admissible x₀ x_f (by decide : ([0, 1] : List (Fin 5)) ≠ []) ⟨[2], rfl⟩
  have hstep1 : alg1Step true erratum1Neighbors isGoal lb costQ ⟨[[0]], none, ⊤⟩ =
      .continue ⟨[[0, 3], [0, 1]], none, ⊤⟩ := by
    rw [alg1Step_def, popMinBy_singleton]
    simp [expandCandidates_def, erratum1Neighbors, expandNeighbors_def, expandNeighbor_def,
      isGoal]
  have hfuel_ge : 4 ≤ fuel := by
    dsimp [fuel]
    rw [hst₀]
    simp [simplePotential_def]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hfuel_ge
  have hrun : alg1Run fuel true erratum1Neighbors isGoal lb costQ st₀ =
      (some [0, 1, 2], costQ [0, 1, 2]) := by
    rw [hst₀, hk, show 4 + k = (k + 3) + 1 by omega, alg1Run_succ, hstep1]
    dsimp only
    rcases popMinBy_pair_cases lb [0, 3] [0, 1] with ⟨hpop2, _⟩ | ⟨hpop2, _⟩
    · have hstep2 : alg1Step true erratum1Neighbors isGoal lb costQ ⟨[[0, 3], [0, 1]], none, ⊤⟩ =
          .continue ⟨[[0, 1]], some [0, 3, 4], costQ [0, 3, 4]⟩ := by
        have h1_ne_top : (1 : EReal) ≠ ⊤ := EReal.coe_ne_top 1
        rw [alg1Step_def, hpop2]
        simp [expandCandidates_def, erratum1Neighbors, expandNeighbors_def, expandNeighbor_def,
          isGoal, hcost034, h1_ne_top]
      have hnot_stop3 : ¬ (costQ [0, 3, 4] ≤ lb [0, 1]) :=
        not_le.mpr (hlb01_le.trans_lt hcost012_lt)
      have hstep3 :
          alg1Step true erratum1Neighbors isGoal lb costQ
              ⟨[[0, 1]], some [0, 3, 4], costQ [0, 3, 4]⟩ =
            .continue ⟨[], some [0, 1, 2], costQ [0, 1, 2]⟩ := by
        rw [alg1Step_def, popMinBy_singleton]
        simp [hnot_stop3, expandCandidates_def, erratum1Neighbors, expandNeighbors_def,
          expandNeighbor_def, isGoal, hcost012_lt]
      have hstep4 :
          alg1Step true erratum1Neighbors isGoal lb costQ
              ⟨[], some [0, 1, 2], costQ [0, 1, 2]⟩ =
            .terminated (some [0, 1, 2]) (costQ [0, 1, 2]) := by
        rw [alg1Step_def, popMinBy_nil]
      rw [show k + 3 = (k + 2) + 1 by omega, alg1Run_succ, hstep2]
      dsimp only
      rw [show k + 2 = (k + 1) + 1 by omega, alg1Run_succ, hstep3]
      dsimp only
      rw [alg1Run_succ, hstep4]
    · have hstep2 : alg1Step true erratum1Neighbors isGoal lb costQ ⟨[[0, 3], [0, 1]], none, ⊤⟩ =
          .continue ⟨[[0, 3]], some [0, 1, 2], costQ [0, 1, 2]⟩ := by
        rw [alg1Step_def, hpop2]
        simp [expandCandidates_def, erratum1Neighbors, expandNeighbors_def, expandNeighbor_def,
          isGoal, hcost012_ne_top]
      rw [show k + 3 = (k + 2) + 1 by omega, alg1Run_succ, hstep2]
      dsimp only
      by_cases hstop3 : costQ [0, 1, 2] ≤ lb [0, 3]
      · have hstep3 :
            alg1Step true erratum1Neighbors isGoal lb costQ
                ⟨[[0, 3]], some [0, 1, 2], costQ [0, 1, 2]⟩ =
              .terminated (some [0, 1, 2]) (costQ [0, 1, 2]) := by
          rw [alg1Step_def, popMinBy_singleton]
          simp [hstop3]
        rw [show k + 2 = (k + 1) + 1 by omega, alg1Run_succ, hstep3]
      · have hnot_lt : ¬ (costQ [0, 3, 4] < costQ [0, 1, 2]) := not_lt.mpr hcost012_lt.le
        have hstep3 :
            alg1Step true erratum1Neighbors isGoal lb costQ
                ⟨[[0, 3]], some [0, 1, 2], costQ [0, 1, 2]⟩ =
              .continue ⟨[], some [0, 1, 2], costQ [0, 1, 2]⟩ := by
          rw [alg1Step_def, popMinBy_singleton]
          simp [hstop3, expandCandidates_def, erratum1Neighbors, expandNeighbors_def,
            expandNeighbor_def, isGoal, hnot_lt]
        have hstep4 :
            alg1Step true erratum1Neighbors isGoal lb costQ
                ⟨[], some [0, 1, 2], costQ [0, 1, 2]⟩ =
              .terminated (some [0, 1, 2]) (costQ [0, 1, 2]) := by
          rw [alg1Step_def, popMinBy_nil]
        rw [show k + 2 = (k + 1) + 1 by omega, alg1Run_succ, hstep3]
        dsimp only
        rw [alg1Run_succ, hstep4]
  obtain ⟨_, hwalk, hnodup, hopt⟩ := erratum1Problem.alg1Run_optimal_for_controlProblem
    erratum1Problem_isAutonomous erratum1Heuristic_admissible
    mem_erratum1Neighbors_iff erratum1Neighbors_nodup hrun
  exact ⟨erratum1Problem_isAutonomous, erratum1Heuristic_admissible,
    mem_erratum1Neighbors_iff, erratum1Neighbors_nodup, hrun, hwalk, hnodup, hopt⟩

end NonVacuityWitness

end Papers.arxiv_2010_14428
