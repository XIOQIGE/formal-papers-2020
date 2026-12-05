module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Hinz, Sara van de Geer, "Deep ReLU
   Programming", arXiv:2011.14895, https://arxiv.org/abs/2011.14895. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2011_14895.FindVertex
public import Papers.arxiv_2011_14895.LocalMinima

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Deep ReLU Simplex (`DRLSimplex`) Main Loop

This module formalizes the vertex-iterating phase of the Deep ReLU Simplex algorithm from Peter
Hinz and Sara van de Geer, *Deep ReLU Programming* (`arXiv:2011.14895`), proved under standard Lean
axioms. It covers correlation-maximizing axis selection (`alg:chooseAxis`), the repaired
vertex-iterating main step and loop (`alg:main`), finite termination on regular networks,
local-minimum soundness at termination, unboundedness detection, and end-to-end composition with
`findVertexRepaired`.

## Main declarations

- `chooseAxis`, `chooseAxis_spec`: normalized-correlation axis selection (`alg:chooseAxis`) and
  strict-positivity equivalence.
- `VertexIterate`, `BitVerified`, `VertexInvariant`, `vertexInvariant_def`,
  `VertexIterate.ofFindVertex`, `vertexInvariant_of_findVertexInvariant`,
  `VertexInvariant.isRegularVertex`: state iterate and loop invariant across vertex steps and
  compatible activation flips.
- `DRLStepResult`, `DRLOutcome`, `drlSimplexStep`, `drlSimplexStep_spec`: repaired main step of
  Algorithm 5 (`alg:main`) using `-∇_s`, positive `0 < α` threshold, zero-initialized
  `nextFlipIdx`, and last-column updating in `UpdateAxisNewRegion`.
- `runDRLSimplex`, `runDRLSimplex_spec`, `runDRLSimplex_of_localMin`,
  `runDRLSimplex_of_unbounded`, `runDRLSimplex_of_continue`, `solveDRLSimplex`,
  `solveDRLSimplex_spec`: well-founded finite termination of DRLSimplex and full end-to-end
  composition from any initial point `x₀`.

## Source correspondence

Formalizes `DRLProgramming.tex`:
- §4.1.4 (`sec:drlp`, `alg:chooseAxis`, `alg:main`): `chooseAxis`, `chooseAxis_spec`,
  `VertexIterate`, `VertexInvariant`, `drlSimplexStep`, `drlSimplexStep_spec`, `runDRLSimplex`,
  `runDRLSimplex_spec`, `solveDRLSimplex`, `solveDRLSimplex_spec`.

## Formalization Notes

- Algorithm 5 (`alg:main`, lines 825–843 of `DRLProgramming.tex`) calls `ChooseAxis` with `+∇_s`
  and tests `α < 0` (contradicting the text at line 804 specifying `-∇_s`), leaves
  `nextFlipIndex` uninitialized on entry from `FindVertex`, and passes the removed row index `i`
  to `UpdateAxisNewRegion` at line 834 even though line 831 appends the newly hit neuron at the
  end of `C`. In this module, `drlSimplexStep` repairs all three discrepancies by passing
  `-f.gradient it.s` with `0 < α`, initializing `nextFlipIdx := 0` in `VertexIterate.ofFindVertex`,
  and passing the newly appended last index to `updateAxisNewRegion`.
-/

public section

open Matrix

namespace Papers.arxiv_2011_14895

/-! ### Private Algebraic, Matrix Reindexing, and Regularity Helpers -/

section Helpers

/-- Sign multiplier `2 * (actVal b - 1 / 2) = ±1` is nonzero. -/
private theorem orientSign_ne_zero (b : Bool) : 2 * (actVal b - 1 / 2) ≠ 0 := by
  cases b <;> norm_num

/-- Column space of `f.orientedNormalMatrix s (C ∘ e)` equals that of
`f.orientedNormalMatrix s C` for any index equivalence `e`. -/
private theorem colSubspace_orientedNormalMatrix_comp_equiv {L : ℕ} {n : Fin (L + 1) → ℕ}
    (f : ReLUNetwork n) (s : ActivationPattern n) {k₁ k₂ : ℕ} (e : Fin k₁ ≃ Fin k₂)
    (C : Fin k₂ → NeuronIdx n) :
    Matrix.colSubspace (f.orientedNormalMatrix s (C ∘ e)) =
      Matrix.colSubspace (f.orientedNormalMatrix s C) := by
  rw [f.colSubspace_orientedNormalMatrix_eq_span, f.colSubspace_orientedNormalMatrix_eq_span]
  have hrange : Set.range (C ∘ e) = Set.range C := e.surjective.range_comp C
  rw [hrange]

/-- Reindexing rows of `P` and columns of `f.orientedNormalMatrix s C` by an equivalence `e`
preserves `IsFullRankLeftPinv`. -/
private theorem isFullRankLeftPinv_orientedNormalMatrix_comp_equiv {L : ℕ} {n : Fin (L + 1) → ℕ}
    (f : ReLUNetwork n) (s : ActivationPattern n) {k₁ k₂ : ℕ} (e : Fin k₁ ≃ Fin k₂)
    {C : Fin k₂ → NeuronIdx n} {P : Matrix (Fin k₂) (Fin (n 0)) ℝ}
    (hP : IsFullRankLeftPinv (f.orientedNormalMatrix s C) P) :
    IsFullRankLeftPinv (f.orientedNormalMatrix s (C ∘ e)) (Matrix.of fun i r ↦ P (e i) r) := by
  rw [isFullRankLeftPinv_iff] at hP ⊢
  refine ⟨?_, ?_⟩
  · ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hmul : ∑ r : Fin (n 0), (Matrix.of fun a b ↦ P (e a) b) i r *
        f.orientedNormalMatrix s (C ∘ e) r j = (P * f.orientedNormalMatrix s C) (e i) (e j) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Matrix.of_apply, ReLUNetwork.orientedNormalMatrix_apply,
        ReLUNetwork.orientedNormalMatrix_apply]
      rfl
    rw [hmul, hP.1, Matrix.one_apply]
    simp [e.apply_eq_iff_eq]
  · intro i
    rw [colSubspace_orientedNormalMatrix_comp_equiv]
    exact hP.2 (e i)

/-- Reindexing `removeCol (f.orientedNormalMatrix s C)` agrees with `f.orientedNormalMatrix s`
restricted via `idx.succAbove`. -/
private theorem removeCol_orientedNormalMatrix {L : ℕ} {n : Fin (L + 1) → ℕ}
    (f : ReLUNetwork n) (s : ActivationPattern n) {m : ℕ}
    (C : Fin (m + 1) → NeuronIdx n) (idx : Fin (m + 1)) :
    removeCol (f.orientedNormalMatrix s C) idx =
      f.orientedNormalMatrix s (fun q : Fin m ↦ C (idx.succAbove q)) := by
  ext r q
  rw [removeCol_apply, ReLUNetwork.orientedNormalMatrix_apply,
    ReLUNetwork.orientedNormalMatrix_apply]

end Helpers

/-! ### Normalized-Correlation Axis Selection (`alg:chooseAxis`) -/

/-- The `ChooseAxis` procedure (Algorithm 4 `alg:chooseAxis`): selects the row `idx` of `P`
maximizing normalized correlation `⟨v, WithLp.toLp 2 (P i)⟩ / ‖WithLp.toLp 2 (P i)‖`, returning
`(WithLp.toLp 2 (P idx), ⟨v, WithLp.toLp 2 (P idx)⟩, idx)`. -/
noncomputable def chooseAxis {m n₀ : ℕ} (hm : 0 < m) (P : Matrix (Fin m) (Fin n₀) ℝ)
    (v : EuclideanSpace ℝ (Fin n₀)) :
    EuclideanSpace ℝ (Fin n₀) × ℝ × Fin m := by
  classical
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let score : Fin m → ℝ := fun i ↦ inner ℝ v (WithLp.toLp 2 (P i)) / ‖WithLp.toLp 2 (P i)‖
  let idx := ((Finset.univ : Finset (Fin m)).exists_max_image score hne).choose
  let a := WithLp.toLp 2 (P idx)
  exact (a, inner ℝ v a, idx)

/-- Specification of `chooseAxis`: returns row `idx` of `P` and its inner product with `v`,
maximizes the normalized correlation across all rows, and has strictly positive inner product if
and only if some row has strictly positive inner product with `v` (when all rows are nonzero). -/
theorem chooseAxis_spec {m n₀ : ℕ} (hm : 0 < m) (P : Matrix (Fin m) (Fin n₀) ℝ)
    (v : EuclideanSpace ℝ (Fin n₀)) :
    let res := chooseAxis hm P v
    res.1 = WithLp.toLp 2 (P res.2.2) ∧
      res.2.1 = inner ℝ v res.1 ∧
      (∀ i : Fin m,
        inner ℝ v (WithLp.toLp 2 (P i)) / ‖WithLp.toLp 2 (P i)‖ ≤
          inner ℝ v res.1 / ‖res.1‖) ∧
      ((∀ i : Fin m, WithLp.toLp 2 (P i) ≠ 0) →
        (0 < res.2.1 ↔ ∃ i : Fin m, 0 < inner ℝ v (WithLp.toLp 2 (P i)))) := by
  classical
  let hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let score : Fin m → ℝ := fun i ↦ inner ℝ v (WithLp.toLp 2 (P i)) / ‖WithLp.toLp 2 (P i)‖
  have hmax := ((Finset.univ : Finset (Fin m)).exists_max_image score hne).choose_spec.2
  refine ⟨rfl, rfl, fun i ↦ hmax i (Finset.mem_univ i), fun hnz ↦ ?_⟩
  set idx := ((Finset.univ : Finset (Fin m)).exists_max_image score hne).choose
  constructor
  · intro hpos
    exact ⟨idx, hpos⟩
  · rintro ⟨i, hi⟩
    have hni : 0 < ‖WithLp.toLp 2 (P i)‖ := norm_pos_iff.mpr (hnz i)
    have hnidx : 0 < ‖WithLp.toLp 2 (P idx)‖ := norm_pos_iff.mpr (hnz idx)
    have hscore_i : 0 < score i := div_pos hi hni
    have hscore_idx : 0 < score idx := lt_of_lt_of_le hscore_i (hmax i (Finset.mem_univ i))
    have hinner := mul_pos hscore_idx hnidx
    change (inner ℝ v (WithLp.toLp 2 (P idx)) / ‖WithLp.toLp 2 (P idx)‖) *
        ‖WithLp.toLp 2 (P idx)‖ > 0 at hinner
    rwa [div_mul_cancel₀ _ hnidx.ne'] at hinner

/-! ### Vertex Iterate, Invariant, and Repaired Main Step (`alg:main`) -/

/-- State iterate during phase 2 (`DRLSimplex` main loop) tracking `(x, s, C, P, nextFlipIdx)`. -/
@[ext]
structure VertexIterate {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n) where
  /-- Current vertex `x ∈ ℝ^{n₀}`. -/
  x : EuclideanSpace ℝ (Fin (n 0))
  /-- Current compatible activation pattern `s ∈ S^C(x)`. -/
  s : ActivationPattern n
  /-- Ordered bijection `C : Fin n₀ → NeuronIdx n` onto `C(x)`. -/
  C : Fin (n 0) → NeuronIdx n
  /-- Exact inverse / full-rank left pseudoinverse `A⁺ ∈ ℝ^{n₀ × n₀}` of `orientedNormalMatrix s C`.
  -/
  P : Matrix (Fin (n 0)) (Fin (n 0)) ℝ
  /-- Number of critical indices `C 0, …, C (nextFlipIdx - 1)` whose opposite bit has already been
  checked at `x`. -/
  nextFlipIdx : ℕ

/-- Construct an initial `VertexIterate` from the terminal iterate of `FindVertex`, initializing
`nextFlipIdx := 0`. -/
def VertexIterate.ofFindVertex {L : ℕ} {n : Fin (L + 1) → ℕ} {f : ReLUNetwork n}
    (it : FindVertexIterate f (n 0)) : VertexIterate f :=
  ⟨it.x, it.s, it.C, it.P, 0⟩

/-- Predicate recording that the region-separating direction opposite to `s` at critical neuron
`c` has already been verified nonnegative at `x` via some compatible pattern `sPrev ∈ S^C(x)`. -/
def BitVerified {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n)
    (x : EuclideanSpace ℝ (Fin (n 0))) (s : ActivationPattern n) (c : NeuronIdx n) : Prop :=
  ∃ sPrev ∈ f.compatiblePatterns x,
    sPrev c.1 c.2 = !(s c.1 c.2) ∧
    0 ≤ inner ℝ (f.feasibleAxis x sPrev c) (f.gradient sPrev)

/-- Loop invariant maintained across all iterations of `DRLSimplex`:
1. `it.nextFlipIdx ≤ n 0`,
2. `it.s ∈ S^C(it.x)`,
3. `it.C` is injective with `Set.range it.C = C(it.x)`,
4. `it.P` is the full-rank left pseudoinverse of `orientedNormalMatrix it.s it.C`,
5. every index `j < it.nextFlipIdx` satisfies `BitVerified f it.x it.s (it.C j)`. -/
def VertexInvariant {L : ℕ} {n : Fin (L + 1) → ℕ} {f : ReLUNetwork n}
    (it : VertexIterate f) : Prop :=
  it.nextFlipIdx ≤ n 0 ∧
    it.s ∈ f.compatiblePatterns it.x ∧
    Function.Injective it.C ∧
    Set.range it.C = (f.criticalIndices it.x : Set (NeuronIdx n)) ∧
    IsFullRankLeftPinv (f.orientedNormalMatrix it.s it.C) it.P ∧
    ∀ j : Fin (n 0), j.val < it.nextFlipIdx → BitVerified f it.x it.s (it.C j)

/-- Definitional unfolding lemma for `VertexInvariant`. -/
theorem vertexInvariant_def {L : ℕ} {n : Fin (L + 1) → ℕ} {f : ReLUNetwork n}
    (it : VertexIterate f) :
    VertexInvariant it ↔
      it.nextFlipIdx ≤ n 0 ∧
        it.s ∈ f.compatiblePatterns it.x ∧
        Function.Injective it.C ∧
        Set.range it.C = (f.criticalIndices it.x : Set (NeuronIdx n)) ∧
        IsFullRankLeftPinv (f.orientedNormalMatrix it.s it.C) it.P ∧
        ∀ j : Fin (n 0), j.val < it.nextFlipIdx → BitVerified f it.x it.s (it.C j) :=
  Iff.rfl

/-- Any terminal `FindVertexIterate` satisfying `FindVertexInvariant` at a regular point induces
a `VertexIterate` satisfying `VertexInvariant`. -/
theorem vertexInvariant_of_findVertexInvariant {L : ℕ} {n : Fin (L + 1) → ℕ}
    {f : ReLUNetwork n} {it : FindVertexIterate f (n 0)}
    (hit : FindVertexInvariant it) (hreg : f.IsRegularPoint it.x) :
    VertexInvariant (VertexIterate.ofFindVertex it) := by
  have hreach := findVertex_reached_isRegularVertex hit hreg
  rw [findVertexInvariant_def] at hit
  exact ⟨Nat.zero_le _, hit.1, hit.2.1, hreach.2.1, hit.2.2.2.1,
    fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩

/-- Under `VertexInvariant`, any regular point `it.x` is automatically a regular vertex of `f`. -/
theorem VertexInvariant.isRegularVertex {L : ℕ} {n : Fin (L + 1) → ℕ} {f : ReLUNetwork n}
    {it : VertexIterate f} (hit : VertexInvariant it) (hreg : f.IsRegularPoint it.x) :
    f.IsRegularVertex it.x := by
  rw [vertexInvariant_def] at hit
  have hEqFin : Finset.univ.image it.C = f.criticalIndices it.x := by
    ext c
    simpa only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range,
      Finset.mem_coe] using (Set.ext_iff.mp hit.2.2.2.1 c)
  have hcard : (f.criticalIndices it.x).card = n 0 := by
    rw [← hEqFin, Finset.card_image_of_injective _ hit.2.2.1, Finset.card_univ, Fintype.card_fin]
  have hdf : f.criticalDf it.x = 0 := by
    have hsum := hreg.card_criticalIndices_eq
    omega
  exact (f.isRegularVertex_def it.x).mpr ⟨(f.isVertex_def it.x).mpr hdf, hreg⟩

/-- Outcome of a single `DRLSimplex` step. -/
inductive DRLStepResult {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n)
  /-- Continue from an updated vertex iterate (after edge descent or activation flip). -/
  | stepCont (it : VertexIterate f)
  /-- Terminate at a verified local minimum vertex. -/
  | localMin (x : EuclideanSpace ℝ (Fin (n 0)))
  /-- Terminate after detecting a descent ray unbounded below. -/
  | unbounded

/-- Final outcome of running `DRLSimplex`. -/
inductive DRLOutcome {L : ℕ} (n : Fin (L + 1) → ℕ)
  /-- Local minimum reached. -/
  | localMin (x : EuclideanSpace ℝ (Fin (n 0)))
  /-- Objective function is unbounded below on `ℝ^{n₀}`. -/
  | unbounded

/-- Dimension-`m + 1` descent update helper avoiding dependent `Fin` casts in `drlSimplexStep`. -/
private noncomputable def drlDescentStepAux {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n)
    {m : ℕ} (e : Fin (m + 1) ≃ Fin (n 0)) (it : VertexIterate f)
    (aPlus : EuclideanSpace ℝ (Fin (n 0))) (idx : Fin (n 0)) : DRLStepResult f :=
  let idx' := e.symm idx
  let P0 : Matrix (Fin (m + 1)) (Fin (n 0)) ℝ := Matrix.of fun i r ↦ it.P (e i) r
  let C0 : Fin (m + 1) → NeuronIdx n := fun i ↦ it.C (e i)
  let PMinus := removePseudorow P0 idx'
  let CMinus : Fin m → NeuronIdx n := fun q ↦ C0 (idx'.succAbove q)
  let ignore := Finset.univ.image CMinus
  match f.advanceMaxResult it.x aPlus it.s ignore with
  | none => .unbounded
  | some (tStar, cStar) =>
      let x' := it.x + tStar • aPlus
      let PPlus := f.addAxis PMinus CMinus it.s cStar
      let CPlus : Fin (m + 1) → NeuronIdx n := Fin.snoc CMinus cStar
      let PPlus' : Matrix (Fin (n 0)) (Fin (n 0)) ℝ := Matrix.of fun i r ↦ PPlus (e.symm i) r
      let C' : Fin (n 0) → NeuronIdx n := fun i ↦ CPlus (e.symm i)
      let s' := flipPattern it.s cStar
      let P' := f.updateAxisNewRegion PPlus' (e (Fin.last m)) C' s' cStar
      .stepCont ⟨x', s', C', P', 0⟩

/-- Repaired single iteration of Algorithm 5 (`alg:main`): selects the best-correlated feasible axis
against `-∇_s`, descends maximally along it when `0 < α` (detecting unboundedness if no blocking
neuron exists, or transitioning to the adjacent vertex and region), otherwise flips the next
unchecked critical neuron until all `n₀` opposite directions are verified nonnegative. -/
noncomputable def drlSimplexStep {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n)
    (it : VertexIterate f) : DRLStepResult f :=
  if hn : 0 < n 0 then
    let res := chooseAxis hn it.P (-f.gradient it.s)
    let aPlus := res.1
    let α := res.2.1
    let idx := res.2.2
    if 0 < α then
      let m := n 0 - 1
      let e : Fin (m + 1) ≃ Fin (n 0) := finCongr (Nat.sub_add_cancel hn)
      drlDescentStepAux f e it aPlus idx
    else if hfl : it.nextFlipIdx < n 0 then
      let j : Fin (n 0) := ⟨it.nextFlipIdx, hfl⟩
      let c := it.C j
      let s' := flipPattern it.s c
      let P' := f.updateAxisNewRegion it.P j it.C s' c
      .stepCont ⟨it.x, s', it.C, P', it.nextFlipIdx + 1⟩
    else
      .localMin it.x
  else
    .localMin it.x

/-- Soundness of `drlDescentStepAux` under `VertexInvariant` and regularity. -/
private theorem drlDescentStepAux_spec {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n)
    (hreg : f.IsRegular) {m : ℕ} (e : Fin (m + 1) ≃ Fin (n 0)) {it : VertexIterate f}
    (hit : VertexInvariant it) (idx : Fin (n 0))
    (haPlus : WithLp.toLp 2 (it.P idx) = f.feasibleAxis it.x it.s (it.C idx))
    (hpos : 0 < inner ℝ (-f.gradient it.s) (WithLp.toLp 2 (it.P idx))) :
    match drlDescentStepAux f e it (WithLp.toLp 2 (it.P idx)) idx with
    | .unbounded => ∀ M : ℝ, ∃ y : EuclideanSpace ℝ (Fin (n 0)), f.eval y < M
    | .stepCont it' =>
        VertexInvariant it' ∧ f.IsRegularVertex it'.x ∧ f.eval it'.x < f.eval it.x
    | .localMin _ => False := by
    rw [vertexInvariant_def] at hit
    let aPlus : EuclideanSpace ℝ (Fin (n 0)) := WithLp.toLp 2 (it.P idx)
    have hreg_x : f.IsRegularPoint it.x := (f.isRegular_def).mp hreg it.x
    have hsx : it.s ∈ f.compatiblePatterns it.x := hit.2.1
    have hC_inj : Function.Injective it.C := hit.2.2.1
    have hC_range : Set.range it.C = (f.criticalIndices it.x : Set (NeuronIdx n)) := hit.2.2.2.1
    have hC_sub : ∀ k : Fin (n 0), it.C k ∈ f.criticalIndices it.x := fun k ↦ by
      rw [← Finset.mem_coe, ← hC_range]; exact ⟨k, rfl⟩
    let idx' := e.symm idx
    let P0 : Matrix (Fin (m + 1)) (Fin (n 0)) ℝ := Matrix.of fun i r ↦ it.P (e i) r
    let C0 : Fin (m + 1) → NeuronIdx n := fun i ↦ it.C (e i)
    let PMinus := removePseudorow P0 idx'
    let CMinus : Fin m → NeuronIdx n := fun q ↦ C0 (idx'.succAbove q)
    let ignore := Finset.univ.image CMinus
    have hP0 : IsFullRankLeftPinv (f.orientedNormalMatrix it.s C0) P0 :=
      isFullRankLeftPinv_orientedNormalMatrix_comp_equiv f it.s e hit.2.2.2.2.1
    have hPMinus : IsFullRankLeftPinv (f.orientedNormalMatrix it.s CMinus) PMinus := by
      rw [← removeCol_orientedNormalMatrix f it.s C0 idx']
      exact (removePseudorow_isFullRankLeftPinv hP0 idx').2
    have hign : ∀ c ∈ ignore,
        f.subjReluArgs it.s it.x c.1 c.2 = 0 ∧ inner ℝ aPlus (f.normalVec it.s c.1 c.2) = 0 := by
      intro c hc
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hc
      let k := e (idx'.succAbove q)
      have hck : CMinus q = it.C k := rfl
      have hne_idx : idx ≠ k := by
        intro hEq
        have := congrArg e.symm hEq
        simp only [idx', k, Equiv.symm_apply_apply] at this
        exact (Fin.succAbove_ne idx' q).symm this
      have hc_subj : it.C k ∈ f.subjCriticalIndices it.s it.x := by
        rw [← hreg_x.criticalIndices_eq_subj hsx]; exact hC_sub k
      refine ⟨f.subjReluArgs_eq_zero_of_mem_subjCriticalIndices hc_subj, ?_⟩
      have hor0 : inner ℝ aPlus (f.orientedNormalVec it.s (it.C k).1 (it.C k).2) = 0 := by
        change inner ℝ (WithLp.toLp 2 (it.P idx))
          (f.orientedNormalVec it.s (it.C k).1 (it.C k).2) = 0
        rw [haPlus, f.inner_feasibleAxis_orientedNormalVec hreg_x hsx (hC_sub idx) (hC_sub k)]
        simp [show it.C idx ≠ it.C k from fun h ↦ hne_idx (hC_inj h)]
      rw [f.inner_orientedNormalVec_eq, mul_eq_zero] at hor0
      exact hor0.resolve_left (orientSign_ne_zero _)
    have hzero : ∀ c : NeuronIdx n,
        f.subjReluArgs it.s it.x c.1 c.2 = 0 →
        0 ≤ inner ℝ aPlus (f.orientedNormalVec it.s c.1 c.2) := by
      intro c hc0
      by_cases hn0 : f.normalVec it.s c.1 c.2 = 0
      · rw [f.inner_orientedNormalVec_eq, hn0, inner_zero_right, mul_zero]
      · have hc_subj : c ∈ f.subjCriticalIndices it.s it.x :=
          (f.mem_subjCriticalIndices_iff_eq_zero_and_ne_zero it.s it.x c).mpr ⟨hc0, hn0⟩
        have hc_crit : c ∈ f.criticalIndices it.x := by rwa [hreg_x.criticalIndices_eq_subj hsx]
        have ha_eq : aPlus = f.feasibleAxis it.x it.s (it.C idx) := haPlus
        rw [ha_eq, f.inner_feasibleAxis_orientedNormalVec hreg_x hsx (hC_sub idx) hc_crit]
        split_ifs <;> norm_num
    have hgrad : inner ℝ aPlus (f.gradient it.s) < 0 := by
      have hpos' : 0 < inner ℝ (-f.gradient it.s) aPlus := hpos
      rw [real_inner_comm, inner_neg_right] at hpos'
      linarith
    dsimp only [drlDescentStepAux]
    cases hadv : f.advanceMaxResult it.x aPlus it.s ignore with
    | none =>
      exact f.advanceMax_none_unbounded_below hsx hign hadv hgrad
    | some p =>
      rcases p with ⟨tStar, cStar⟩
      dsimp only
      obtain ⟨htStar_pos, hcStar_not, ⟨hcStar_inner, hcStar_norm⟩,
          hcStar_zero, hseg, hign_zero⟩ :=
        f.advanceMax_some_spec hsx hign hzero hadv
      let x' := it.x + tStar • aPlus
      have hreg_x' : f.IsRegularPoint x' := (f.isRegular_def).mp hreg x'
      have hsx' : it.s ∈ f.compatiblePatterns x' := (hseg tStar ⟨htStar_pos.le, le_rfl⟩).1
      have heval_lt : f.eval x' < f.eval it.x := by
        rw [(hseg tStar ⟨htStar_pos.le, le_rfl⟩).2]
        nlinarith
      have hcStar_notCol :
          f.orientedNormalVec it.s cStar.1 cStar.2 ∉
            Matrix.colSubspace (f.orientedNormalMatrix it.s CMinus) := by
        intro hmem
        have horth : aPlus ∈ (Matrix.colSubspace (f.orientedNormalMatrix it.s CMinus))ᗮ := by
          rw [f.colSubspace_orientedNormalMatrix_eq_span, Submodule.mem_orthogonal]
          intro u hu
          refine Submodule.span_induction ?_ (inner_zero_left _) ?_ ?_ hu
          · rintro _ ⟨v, ⟨q, rfl⟩, rfl⟩
            rw [real_inner_comm, f.inner_orientedNormalVec_eq]
            have h0 := (hign (CMinus q) (by simp [ignore])).2
            rw [h0, mul_zero]
          · intro _ _ _ _ h1 h2; rw [inner_add_left, h1, h2, add_zero]
          · intro _ _ _ hu1; rw [inner_smul_left, RCLike.conj_to_real, hu1, mul_zero]
        have h0 := (Submodule.mem_orthogonal _ _).mp horth _ hmem
        rw [real_inner_comm] at h0
        linarith
      have hPPlus : IsFullRankLeftPinv (f.orientedNormalMatrix it.s (Fin.snoc CMinus cStar))
          (f.addAxis PMinus CMinus it.s cStar) :=
        (f.addAxis_isFullRankLeftPinv hPMinus hcStar_notCol).2
      let PPlus' : Matrix (Fin (n 0)) (Fin (n 0)) ℝ :=
        Matrix.of fun i r ↦ f.addAxis PMinus CMinus it.s cStar (e.symm i) r
      let CPlus : Fin (m + 1) → NeuronIdx n := Fin.snoc CMinus cStar
      let C' : Fin (n 0) → NeuronIdx n := fun i ↦ CPlus (e.symm i)
      have hPPlus' : IsFullRankLeftPinv (f.orientedNormalMatrix it.s C') PPlus' :=
        isFullRankLeftPinv_orientedNormalMatrix_comp_equiv f it.s e.symm hPPlus
      have hCMinus_inj : Function.Injective CMinus := fun q₁ q₂ hq ↦
        Fin.succAbove_right_injective (e.injective (hC_inj hq))
      have hCPlus_inj : Function.Injective CPlus := by
        intro i j hij
        cases i using Fin.lastCases with
        | last =>
          cases j using Fin.lastCases with
          | last => rfl
          | cast q =>
            simp only [CPlus, Fin.snoc_last, Fin.snoc_castSucc] at hij
            exact absurd (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, hij.symm⟩) hcStar_not
        | cast p =>
          cases j using Fin.lastCases with
          | last =>
            simp only [CPlus, Fin.snoc_castSucc, Fin.snoc_last] at hij
            exact absurd (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, hij⟩) hcStar_not
          | cast q =>
            simp only [CPlus, Fin.snoc_castSucc] at hij
            rw [hCMinus_inj hij]
      have hC'_inj : Function.Injective C' := hCPlus_inj.comp e.symm.injective
      have hC'_sub : ∀ k : Fin (n 0), C' k ∈ f.criticalIndices x' := by
        intro k
        rw [hreg_x'.criticalIndices_eq_subj hsx', f.mem_subjCriticalIndices_iff_eq_zero_and_ne_zero]
        cases hk : e.symm k using Fin.lastCases with
        | last =>
          have hCk : C' k = cStar := by simp [C', CPlus, hk]
          rw [hCk]
          exact ⟨hcStar_zero, hcStar_norm⟩
        | cast q =>
          have hCk : C' k = CMinus q := by simp [C', CPlus, hk]
          rw [hCk]
          have hmem_ign : CMinus q ∈ ignore := Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩
          have hmem_subj : CMinus q ∈ f.subjCriticalIndices it.s it.x := by
            rw [← hreg_x.criticalIndices_eq_subj hsx]
            exact hC_sub (e (idx'.succAbove q))
          exact ⟨hign_zero _ hmem_ign, f.normalVec_ne_zero_of_mem_subjCriticalIndices hmem_subj⟩
      have hEqFin' : Finset.univ.image C' = f.criticalIndices x' := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro c hc
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hc
          exact hC'_sub k
        · rw [Finset.card_image_of_injective _ hC'_inj, Finset.card_univ, Fintype.card_fin]
          exact hreg_x'.card_criticalIndices_le
      have hC'_range : Set.range C' = (f.criticalIndices x' : Set (NeuronIdx n)) := by
        rw [← hEqFin', Finset.coe_image, Finset.coe_univ, Set.image_univ]
      let s' := flipPattern it.s cStar
      have hs' : s' ∈ f.compatiblePatterns x' :=
        f.flipPattern_mem_compatiblePatterns_of_subjReluArgs hsx' hcStar_zero
      have hIndep' : IsFullColRank (f.orientedNormalMatrix s' C') :=
        f.isFullColRank_orientedNormalMatrix_of_isRegularPoint hreg_x' hs' hC'_inj hC'_sub
      let idxLast : Fin (n 0) := e (Fin.last m)
      have hclast : C' idxLast = cStar := by simp [C', CPlus, idxLast]
      have hDual' : ∀ k : Fin (n 0), k ≠ idxLast → ∀ j : Fin (n 0),
          inner ℝ (WithLp.toLp 2 (PPlus' k)) (f.orientedNormalVec s' (C' j).1 (C' j).2) =
            if k = j then 1 else 0 := by
        intro k hk j
        have hrow := f.row_leftPinv_eq_feasibleAxis hreg_x' hsx' hC'_inj hC'_range hPPlus' k
        have hcne : C' k ≠ cStar := by
          rw [← hclast]
          exact fun h ↦ hk (hC'_inj h)
        have hbit : it.s (C' k).1 (C' k).2 = s' (C' k).1 (C' k).2 :=
          (flipPattern_ne it.s hcne).symm
        have hax : f.feasibleAxis x' it.s (C' k) = f.feasibleAxis x' s' (C' k) :=
          f.feasibleAxis_eq_of_eq_bit_of_isRegularPoint hreg_x' (hC'_sub k) hsx' hs' hbit
        rw [hrow, hax, f.inner_feasibleAxis_orientedNormalVec hreg_x' hs' (hC'_sub k) (hC'_sub j)]
        simp [hC'_inj.eq_iff]
      have hP' : IsFullRankLeftPinv (f.orientedNormalMatrix s' C')
          (f.updateAxisNewRegion PPlus' idxLast C' s' cStar) :=
        (f.updateAxisNewRegion_isFullRankLeftPinv hclast hIndep' hDual').1
      have hinv' : VertexInvariant
          ⟨x', s', C', f.updateAxisNewRegion PPlus' idxLast C' s' cStar, 0⟩ :=
        ⟨Nat.zero_le _, hs', hC'_inj, hC'_range, hP', fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
      exact ⟨hinv', hinv'.isRegularVertex hreg_x', heval_lt⟩

/-- Soundness of `drlSimplexStep` on any regular network under `VertexInvariant`:
- `.localMin x`: `x = it.x` is a regular vertex local minimum of `f.eval`,
- `.unbounded`: `f.eval` is unbounded below on `ℝ^{n₀}`,
- `.stepCont it'`: `it'` preserves `VertexInvariant`, visits a regular vertex with nonincreasing
  `f.eval`, and either strictly decreases `f.eval` or stays at `it.x` while advancing
  `nextFlipIdx` by `1`. -/
theorem drlSimplexStep_spec {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n)
    (hreg : f.IsRegular) {it : VertexIterate f} (hit : VertexInvariant it) :
    match drlSimplexStep f it with
    | .localMin x => x = it.x ∧ f.IsRegularVertex x ∧ IsLocalMin f.eval x
    | .unbounded => ∀ M : ℝ, ∃ y : EuclideanSpace ℝ (Fin (n 0)), f.eval y < M
    | .stepCont it' =>
        VertexInvariant it' ∧
          f.IsRegularVertex it'.x ∧
          f.eval it'.x ≤ f.eval it.x ∧
          ((f.eval it'.x < f.eval it.x) ∨
            (it'.x = it.x ∧ it.nextFlipIdx < n 0 ∧ it'.nextFlipIdx = it.nextFlipIdx + 1)) := by
  have hreg_x : f.IsRegularPoint it.x := (f.isRegular_def).mp hreg it.x
  have hvtx_x : f.IsRegularVertex it.x := hit.isRegularVertex hreg_x
  rw [vertexInvariant_def] at hit
  unfold drlSimplexStep
  dsimp only
  by_cases hn : 0 < n 0
  · rw [dite_eq_left_of_eq_true (eq_true hn)]
    let res := chooseAxis hn it.P (-f.gradient it.s)
    have hspec := chooseAxis_spec hn it.P (-f.gradient it.s)
    have hC_sub : ∀ k : Fin (n 0), it.C k ∈ f.criticalIndices it.x := fun k ↦ by
      rw [← Finset.mem_coe, ← hit.2.2.2.1]; exact ⟨k, rfl⟩
    have hrows : ∀ k : Fin (n 0), WithLp.toLp 2 (it.P k) = f.feasibleAxis it.x it.s (it.C k) :=
      fun k ↦ f.row_leftPinv_eq_feasibleAxis hreg_x hit.2.1 hit.2.2.1 hit.2.2.2.1 hit.2.2.2.2.1 k
    have hnz : ∀ k : Fin (n 0), WithLp.toLp 2 (it.P k) ≠ 0 := fun k ↦ by
      rw [hrows k]; exact f.feasibleAxis_ne_zero hreg_x hit.2.1 (hC_sub k)
    split_ifs with hpos
    · let m := n 0 - 1
      let e : Fin (m + 1) ≃ Fin (n 0) := finCongr (Nat.sub_add_cancel hn)
      have ha1 : res.1 = WithLp.toLp 2 (it.P res.2.2) := hspec.1
      have ha2 : res.2.1 = inner ℝ (-f.gradient it.s) res.1 := hspec.2.1
      have hpos' : 0 < inner ℝ (-f.gradient it.s) (WithLp.toLp 2 (it.P res.2.2)) := by
        rw [← ha1, ← ha2]; exact hpos
      have hit_inv : VertexInvariant it := (vertexInvariant_def it).mpr hit
      have hdesc := drlDescentStepAux_spec f hreg e hit_inv res.2.2 (hrows res.2.2) hpos'
      have hres_eq : drlDescentStepAux f e it res.1 res.2.2 =
          drlDescentStepAux f e it (WithLp.toLp 2 (it.P res.2.2)) res.2.2 := by
        rw [ha1]
      change match drlDescentStepAux f e it res.1 res.2.2 with
          | .localMin x => x = it.x ∧ f.IsRegularVertex x ∧ IsLocalMin f.eval x
          | .unbounded => ∀ M : ℝ, ∃ y : EuclideanSpace ℝ (Fin (n 0)), f.eval y < M
          | .stepCont it' =>
              VertexInvariant it' ∧ f.IsRegularVertex it'.x ∧ f.eval it'.x ≤ f.eval it.x ∧
                ((f.eval it'.x < f.eval it.x) ∨
                  (it'.x = it.x ∧ it.nextFlipIdx < n 0 ∧ it'.nextFlipIdx = it.nextFlipIdx + 1))
      rw [hres_eq]
      cases hd : drlDescentStepAux f e it (WithLp.toLp 2 (it.P res.2.2)) res.2.2 with
      | localMin x => rw [hd] at hdesc; exact absurd hdesc False.elim
      | unbounded => rw [hd] at hdesc; exact hdesc
      | stepCont it' =>
        rw [hd] at hdesc
        exact ⟨hdesc.1, hdesc.2.1, hdesc.2.2.le, Or.inl hdesc.2.2⟩
    · rename_i hfl
      have hall_nonneg :
          ∀ k : Fin (n 0), 0 ≤ inner ℝ (f.feasibleAxis it.x it.s (it.C k)) (f.gradient it.s) := by
        intro k
        by_contra hlt
        push Not at hlt
        have hk_pos : 0 < inner ℝ (-f.gradient it.s) (WithLp.toLp 2 (it.P k)) := by
          rw [hrows k, real_inner_comm, inner_neg_right]; linarith
        have hpos' : 0 < res.2.1 := (hspec.2.2.2 hnz).mpr ⟨k, hk_pos⟩
        exact hpos hpos'
      let j : Fin (n 0) := ⟨it.nextFlipIdx, hfl⟩
      let c := it.C j
      let s' := flipPattern it.s c
      have hc_subj : c ∈ f.subjCriticalIndices it.s it.x := by
        rw [← hreg_x.criticalIndices_eq_subj hit.2.1]; exact hC_sub j
      have hs' : s' ∈ f.compatiblePatterns it.x :=
        f.flipPattern_mem_compatiblePatterns_of_subjReluArgs hit.2.1
          (f.subjReluArgs_eq_zero_of_mem_subjCriticalIndices hc_subj)
      have hIndep' : IsFullColRank (f.orientedNormalMatrix s' it.C) :=
        f.isFullColRank_orientedNormalMatrix_of_isRegularPoint hreg_x hs' hit.2.2.1 hC_sub
      have hDual' : ∀ k : Fin (n 0), k ≠ j → ∀ q : Fin (n 0),
          inner ℝ (WithLp.toLp 2 (it.P k)) (f.orientedNormalVec s' (it.C q).1 (it.C q).2) =
            if k = q then 1 else 0 := by
        intro k hk q
        have hcne : it.C k ≠ c := fun h ↦ hk (hit.2.2.1 h)
        have hbit : it.s (it.C k).1 (it.C k).2 = s' (it.C k).1 (it.C k).2 :=
          (flipPattern_ne it.s hcne).symm
        have hax : f.feasibleAxis it.x it.s (it.C k) = f.feasibleAxis it.x s' (it.C k) :=
          f.feasibleAxis_eq_of_eq_bit_of_isRegularPoint hreg_x (hC_sub k) hit.2.1 hs' hbit
        rw [hrows k, hax, f.inner_feasibleAxis_orientedNormalVec hreg_x hs' (hC_sub k) (hC_sub q)]
        simp [hit.2.2.1.eq_iff]
      have hP' : IsFullRankLeftPinv (f.orientedNormalMatrix s' it.C)
          (f.updateAxisNewRegion it.P j it.C s' c) :=
        (f.updateAxisNewRegion_isFullRankLeftPinv rfl hIndep' hDual').1
      have hbit_ver : ∀ i : Fin (n 0), i.val < it.nextFlipIdx + 1 →
          BitVerified f it.x s' (it.C i) := by
        intro i hi
        by_cases hij : i = j
        · refine ⟨it.s, hit.2.1, ?_, by rw [hij]; exact hall_nonneg j⟩
          change it.s (it.C i).1 (it.C i).2 = !(flipPattern it.s c (it.C i).1 (it.C i).2)
          rw [hij, flipPattern_self, Bool.not_not]
        · have hilt : i.val < it.nextFlipIdx := by
            have : i.val ≠ it.nextFlipIdx := fun h ↦ hij (Fin.ext h)
            omega
          obtain ⟨sPrev, hsPrev, hbitPrev, hgradPrev⟩ := hit.2.2.2.2.2 i hilt
          refine ⟨sPrev, hsPrev, ?_, hgradPrev⟩
          have hcne : it.C i ≠ c := fun h ↦ hij (hit.2.2.1 h)
          change sPrev (it.C i).1 (it.C i).2 = !(flipPattern it.s c (it.C i).1 (it.C i).2)
          rw [flipPattern_ne it.s hcne]
          exact hbitPrev
      have hinv' : VertexInvariant
          ⟨it.x, s', it.C, f.updateAxisNewRegion it.P j it.C s' c, it.nextFlipIdx + 1⟩ :=
        ⟨Nat.succ_le_of_lt hfl, hs', hit.2.2.1, hit.2.2.2.1, hP', hbit_ver⟩
      exact ⟨hinv', hvtx_x, le_rfl, Or.inr ⟨rfl, hfl, rfl⟩⟩
    · rename_i hfl
      have hall_nonneg :
          ∀ k : Fin (n 0), 0 ≤ inner ℝ (f.feasibleAxis it.x it.s (it.C k)) (f.gradient it.s) := by
        intro k
        by_contra hlt
        push Not at hlt
        have hk_pos : 0 < inner ℝ (-f.gradient it.s) (WithLp.toLp 2 (it.P k)) := by
          rw [hrows k, real_inner_comm, inner_neg_right]; linarith
        have hpos' : 0 < res.2.1 := (hspec.2.2.2 hnz).mpr ⟨k, hk_pos⟩
        exact hpos hpos'
      have hmin : IsLocalMin f.eval it.x := by
        rw [f.isLocalMin_iff_exists_critical_bit hvtx_x]
        intro r c hc
        have hcr : c ∈ Set.range it.C := by rwa [hit.2.2.2.1]
        obtain ⟨j, rfl⟩ := hcr
        by_cases hsame : it.s (it.C j).1 (it.C j).2 = r
        · exact ⟨it.s, hit.2.1, hsame, hall_nonneg j⟩
        · have hne : r = !(it.s (it.C j).1 (it.C j).2) := by
            cases hr : r <;> cases hsj : it.s (it.C j).1 (it.C j).2 <;> simp_all
          have hjlt : j.val < it.nextFlipIdx := by
            have := hit.1; have := j.isLt; omega
          obtain ⟨sPrev, hsPrev, hbitPrev, hgradPrev⟩ := hit.2.2.2.2.2 j hjlt
          exact ⟨sPrev, hsPrev, hbitPrev.trans hne.symm, hgradPrev⟩
      exact ⟨rfl, hvtx_x, hmin⟩
  · rw [dite_eq_right_of_eq_false (eq_false hn)]
    have hn0 : n 0 = 0 := Nat.eq_zero_of_not_pos hn
    have hmin : IsLocalMin f.eval it.x := by
      rw [f.isLocalMin_iff_exists_critical_bit hvtx_x]
      intro r c hc
      have hcr : c ∈ Set.range it.C := by rwa [hit.2.2.2.1]
      obtain ⟨j, _⟩ := hcr
      exact Fin.elim0 (hn0 ▸ j)
    exact ⟨rfl, hvtx_x, hmin⟩

/-! ### Finite Termination and End-to-End `solveDRLSimplex` -/

/-- Number of regular vertices of `f` having objective value strictly below `f.eval x`. -/
private noncomputable def cardRegularVerticesBelow {L : ℕ} {n : Fin (L + 1) → ℕ}
    (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0))) : ℕ := by
  classical
  exact (f.finite_regularVertices.toFinset.filter fun y ↦ f.eval y < f.eval x).card

/-- Strict objective decrease to another regular vertex strictly decreases
`cardRegularVerticesBelow`. -/
private theorem cardRegularVerticesBelow_lt_of_lt {L : ℕ} {n : Fin (L + 1) → ℕ}
    (f : ReLUNetwork n) {x x' : EuclideanSpace ℝ (Fin (n 0))}
    (hx' : f.IsRegularVertex x') (hlt : f.eval x' < f.eval x) :
    cardRegularVerticesBelow f x' < cardRegularVerticesBelow f x := by
  classical
  unfold cardRegularVerticesBelow
  refine Finset.card_lt_card ⟨fun y hy ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hy ⊢
    exact ⟨hy.1, hy.2.trans hlt⟩
  · have hx'_mem : x' ∈ f.finite_regularVertices.toFinset.filter fun y ↦ f.eval y < f.eval x := by
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨hx', hlt⟩
    have hx'_not := hsub hx'_mem
    simp only [Finset.mem_filter, lt_self_iff_false, and_false] at hx'_not

/-- Well-founded main loop `runDRLSimplex` executing `drlSimplexStep` from a valid
`VertexIterate`, terminating finitely with either a local minimum vertex or unboundedness. -/
noncomputable def runDRLSimplex {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n)
    (hreg : f.IsRegular) (it : VertexIterate f) (hit : VertexInvariant it) :
    DRLOutcome n :=
  let hstep_spec := drlSimplexStep_spec f hreg hit
  match drlSimplexStep f it, hstep_spec with
  | .localMin x, _ => .localMin x
  | .unbounded, _ => .unbounded
  | .stepCont it', hspec => runDRLSimplex f hreg it' hspec.1
termination_by (cardRegularVerticesBelow f it.x, n 0 - it.nextFlipIdx)
decreasing_by
  rcases hspec with ⟨_, hx', _, hlt | ⟨hx_eq, _, hnext⟩⟩
  · exact Prod.Lex.left _ _ (cardRegularVerticesBelow_lt_of_lt f hx' hlt)
  · rw [hx_eq, hnext]
    exact Prod.Lex.right _ (by omega)

/-- Unfolding lemma for `runDRLSimplex` in the `.localMin` step case. -/
theorem runDRLSimplex_of_localMin {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n)
    (hreg : f.IsRegular) {it : VertexIterate f} (hit : VertexInvariant it)
    {x : EuclideanSpace ℝ (Fin (n 0))} (hstep : drlSimplexStep f it = .localMin x) :
    runDRLSimplex f hreg it hit = .localMin x := by
  conv_lhs => rw [runDRLSimplex]
  generalize hres : drlSimplexStep_spec f hreg hit = hs
  clear hres
  revert hs
  rw [hstep]
  intro hs
  rfl

/-- Unfolding lemma for `runDRLSimplex` in the `.unbounded` step case. -/
theorem runDRLSimplex_of_unbounded {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n)
    (hreg : f.IsRegular) {it : VertexIterate f} (hit : VertexInvariant it)
    (hstep : drlSimplexStep f it = .unbounded) :
    runDRLSimplex f hreg it hit = .unbounded := by
  conv_lhs => rw [runDRLSimplex]
  generalize hres : drlSimplexStep_spec f hreg hit = hs
  clear hres
  revert hs
  rw [hstep]
  intro hs
  rfl

/-- Unfolding lemma for `runDRLSimplex` in the `.stepCont` step case. -/
theorem runDRLSimplex_of_continue {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n)
    (hreg : f.IsRegular) {it it' : VertexIterate f} (hit : VertexInvariant it)
    (hstep : drlSimplexStep f it = .stepCont it') :
    runDRLSimplex f hreg it hit =
      runDRLSimplex f hreg it' (by
        have hspec := drlSimplexStep_spec f hreg hit
        rw [hstep] at hspec
        exact hspec.1) := by
  conv_lhs => rw [runDRLSimplex]
  generalize hres : drlSimplexStep_spec f hreg hit = hs
  clear hres
  revert hs
  rw [hstep]
  intro hs
  rfl

/-- Soundness of `runDRLSimplex`: terminates either at a regular vertex local minimum `x` with
`f.eval x ≤ f.eval it.x`, or with a certificate that `f.eval` is unbounded below on `ℝ^{n₀}`. -/
theorem runDRLSimplex_spec {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n)
    (hreg : f.IsRegular) (it : VertexIterate f) (hit : VertexInvariant it) :
    match runDRLSimplex f hreg it hit with
    | .localMin x => f.IsRegularVertex x ∧ IsLocalMin f.eval x ∧ f.eval x ≤ f.eval it.x
    | .unbounded => ∀ M : ℝ, ∃ y : EuclideanSpace ℝ (Fin (n 0)), f.eval y < M := by
  have hstep_spec := drlSimplexStep_spec f hreg hit
  cases hstep : drlSimplexStep f it with
  | localMin x =>
    rw [hstep] at hstep_spec
    rw [runDRLSimplex_of_localMin f hreg hit hstep]
    rcases hstep_spec with ⟨rfl, hvtx, hmin⟩
    exact ⟨hvtx, hmin, le_rfl⟩
  | unbounded =>
    rw [hstep] at hstep_spec
    rw [runDRLSimplex_of_unbounded f hreg hit hstep]
    exact hstep_spec
  | stepCont it' =>
    rw [hstep] at hstep_spec
    rw [runDRLSimplex_of_continue f hreg hit hstep]
    have hrec := runDRLSimplex_spec f hreg it' hstep_spec.1
    cases hrun : runDRLSimplex f hreg it' hstep_spec.1 with
    | localMin x =>
      rw [hrun] at hrec
      exact ⟨hrec.1, hrec.2.1, hrec.2.2.trans hstep_spec.2.2.1⟩
    | unbounded =>
      rw [hrun] at hrec
      exact hrec
termination_by (cardRegularVerticesBelow f it.x, n 0 - it.nextFlipIdx)
decreasing_by
  rw [hstep] at hstep_spec
  rcases hstep_spec with ⟨_, hx', _, hlt | ⟨hx_eq, _, hnext⟩⟩
  · exact Prod.Lex.left _ _ (cardRegularVerticesBelow_lt_of_lt f hx' hlt)
  · rw [hx_eq, hnext]
    exact Prod.Lex.right _ (by omega)

/-- Auxiliary wrapper for `solveDRLSimplex` separating the option match so `cases` abstracts
cleanly in `solveDRLSimplexAux_spec`. -/
private noncomputable def solveDRLSimplexAux {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n)
    (hreg : f.IsRegular) (x₀ : EuclideanSpace ℝ (Fin (n 0))) :
    (opt : Option (FindVertexIterate f (n 0))) →
    (match opt with
      | none => ∀ M : ℝ, ∃ y : EuclideanSpace ℝ (Fin (n 0)), f.eval y < M
      | some it => FindVertexInvariant it ∧ f.IsRegularVertex it.x ∧ f.eval it.x ≤ f.eval x₀) →
    DRLOutcome n
  | none, _ => .unbounded
  | some it, hspec =>
      runDRLSimplex f hreg (VertexIterate.ofFindVertex it)
        (vertexInvariant_of_findVertexInvariant hspec.1 ((f.isRegular_def).mp hreg it.x))

/-- Auxiliary soundness theorem for `solveDRLSimplexAux`. -/
private theorem solveDRLSimplexAux_spec {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n)
    (hreg : f.IsRegular) (x₀ : EuclideanSpace ℝ (Fin (n 0)))
    (opt : Option (FindVertexIterate f (n 0)))
    (hopt : match opt with
      | none => ∀ M : ℝ, ∃ y : EuclideanSpace ℝ (Fin (n 0)), f.eval y < M
      | some it => FindVertexInvariant it ∧ f.IsRegularVertex it.x ∧ f.eval it.x ≤ f.eval x₀) :
    match solveDRLSimplexAux f hreg x₀ opt hopt with
    | .localMin x => f.IsRegularVertex x ∧ IsLocalMin f.eval x ∧ f.eval x ≤ f.eval x₀
    | .unbounded => ∀ M : ℝ, ∃ y : EuclideanSpace ℝ (Fin (n 0)), f.eval y < M := by
  cases opt with
  | none => exact hopt
  | some it =>
    dsimp only [solveDRLSimplexAux]
    have hinv := vertexInvariant_of_findVertexInvariant hopt.1 ((f.isRegular_def).mp hreg it.x)
    have hrun := runDRLSimplex_spec f hreg (VertexIterate.ofFindVertex it) hinv
    cases hres : runDRLSimplex f hreg (VertexIterate.ofFindVertex it) hinv with
    | localMin x =>
      rw [hres] at hrun
      exact ⟨hrun.1, hrun.2.1, hrun.2.2.trans hopt.2.2⟩
    | unbounded =>
      rw [hres] at hrun
      exact hrun

/-- Full end-to-end Deep ReLU Simplex solver starting from `x₀`: runs `findVertexRepaired` to
locate a regular vertex and then runs `runDRLSimplex` to a local minimum or unboundedness
certificate. -/
noncomputable def solveDRLSimplex {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n)
    (hreg : f.IsRegular) (hvert : ∃ x₀, f.IsVertex x₀)
    (x₀ : EuclideanSpace ℝ (Fin (n 0))) : DRLOutcome n :=
  solveDRLSimplexAux f hreg x₀ (findVertexRepaired f x₀)
    (findVertexRepaired_spec f hreg hvert x₀)

/-- End-to-end soundness of `solveDRLSimplex`: on any regular ReLU network admitting a vertex and
any initial point `x₀`, `solveDRLSimplex` returns either `.localMin x` (a regular vertex local
minimum satisfying `f.eval x ≤ f.eval x₀`) or `.unbounded` (with `f.eval` unbounded below on
`ℝ^{n₀}`). -/
theorem solveDRLSimplex_spec {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n)
    (hreg : f.IsRegular) (hvert : ∃ x₀, f.IsVertex x₀)
    (x₀ : EuclideanSpace ℝ (Fin (n 0))) :
    match solveDRLSimplex f hreg hvert x₀ with
    | .localMin x => f.IsRegularVertex x ∧ IsLocalMin f.eval x ∧ f.eval x ≤ f.eval x₀
    | .unbounded => ∀ M : ℝ, ∃ y : EuclideanSpace ℝ (Fin (n 0)), f.eval y < M :=
  solveDRLSimplexAux_spec f hreg x₀ (findVertexRepaired f x₀)
    (findVertexRepaired_spec f hreg hvert x₀)

end Papers.arxiv_2011_14895
