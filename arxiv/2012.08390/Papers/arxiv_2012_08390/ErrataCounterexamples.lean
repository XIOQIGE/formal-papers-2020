module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Ihringer, "Switching for Small
   Strongly Regular Graphs", arXiv:2012.08390 (source file paper_all_srgs_v16.tex, 2022 revision),
   https://arxiv.org/abs/2012.08390. Original paper copyright (c) 2020-2022 the author(s),
   licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.Ring

/-!
# Errata Counterexamples for Quadratic Form SRG Formulas

Compiling counterexamples under standard Lean axioms on genuine `ZMod`-vector carriers
(`Fin 6 → ZMod 2` and `Fin 4 → ZMod 3`) for three quadratic-form discrepancies in
Ferdinand Ihringer, *Switching for Small Strongly Regular Graphs* (`arXiv:2012.08390`):

1. **Literal `VO^-(6, 2)` form (Section 3.5, lines 647–651)**:
   Over `𝔽₂`, $x_i^2 = x_i$, so the literal diagonal tail in
   $Q_{\mathrm{lit}}^-(x) = x_0^2 + x_0 x_1 + x_1^2 + x_2^2 + x_3^2 + x_4^2 + x_5^2$
   simplifies to $x_0 + x_0 x_1 + x_1 + x_2 + x_3 + x_4 + x_5$, which vanishes on $31$ nonzero
   vectors of `Fin 6 → ZMod 2`. Thus the resulting graph is $31$-regular and is not an
   `SRG(64, 27, 10, 12)` (`not_isSRGWith_voMinusLiteral`).

2. **Literal `VO^+(6, 2)` form (Section 3.6, lines 714–716)**:
   Taking $(\alpha, \beta) = (1, 0)$ in the literal formula produces
   $Q_{\mathrm{lit}}^+(x) = x_0^2 + x_1^2 + x_2^2 + x_3^2 + x_4^2 + x_5^2
   = x_0 + x_1 + x_2 + x_3 + x_4 + x_5$ over `𝔽₂`, a linear functional taking value $0$ on $31$
   nonzero vectors and value $1$ on $32$ vectors. Both resulting graphs ($31$-regular and
   $32$-regular) fail to be `SRG(64, 28, 12, 12)` (`not_isSRGWith_voPlusLiteral_zero` and
   `not_isSRGWith_voPlusLiteral_one`).

3. **Transposed `VNO^+(4, 3)` and `VNO^-(4, 3)` forms (Sections 3.8–3.9, lines 867 & 935)**:
   On `Fin 4 → ZMod 3`, the indefinite form $Q_{\mathrm{indef}}(x) = x_0^2 - x_1^2 + x_2^2 + x_3^2$
   has $30$ vectors with $Q_{\mathrm{indef}}(v) = 1$ (giving a $30$-regular graph, not
   `SRG(81, 24, 9, 6)`), while the sum-of-four-squares form
   $Q_{\mathrm{sum}}(x) = x_0^2 + x_1^2 + x_2^2 + x_3^2$ has $24$ vectors with
   $Q_{\mathrm{sum}}(v) = 1$ (giving a $24$-regular graph, not `SRG(81, 30, 9, 12)`).
-/

@[expose] public section

namespace Papers.arxiv_2012_08390

section CayleyHelpers

/-- Symmetric difference graph on an additive commutative group `V` induced by an even predicate
`P` (`P (-x) ↔ P x`), joining distinct vertices `x` and `y` when `P (x - y)` holds. -/
def evenDiffGraph {V : Type*} [AddCommGroup V] (P : V → Prop)
    (hEven : ∀ x, P (-x) ↔ P x) : SimpleGraph V where
  Adj x y := x ≠ y ∧ P (x - y)
  symm := ⟨fun x y h ↦ ⟨h.1.symm, by
    rw [← neg_sub]
    exact (hEven (x - y)).mpr h.2⟩⟩
  loopless := ⟨fun x h ↦ h.1 rfl⟩

/-- Adjacency characterization for `evenDiffGraph`. -/
@[simp, grind =]
theorem evenDiffGraph_adj {V : Type*} [AddCommGroup V] (P : V → Prop)
    (hEven : ∀ x, P (-x) ↔ P x) (x y : V) :
    (evenDiffGraph P hEven).Adj x y ↔ x ≠ y ∧ P (x - y) :=
  Iff.rfl

instance instDecidableRelEvenDiffGraph {V : Type*} [AddCommGroup V] [DecidableEq V]
    (P : V → Prop) [DecidablePred P] (hEven : ∀ x, P (-x) ↔ P x) :
    DecidableRel (evenDiffGraph P hEven).Adj :=
  fun x y ↦ decidable_of_iff (x ≠ y ∧ P (x - y)) (evenDiffGraph_adj P hEven x y).symm

/-- Every vertex in `evenDiffGraph P hEven` has degree equal to the number of nonzero vectors
satisfying `P`. -/
lemma evenDiffGraph_isRegularOfDegree {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    (P : V → Prop) [DecidablePred P] (hEven : ∀ x, P (-x) ↔ P x) {k : ℕ}
    (hk : (Finset.univ.filter fun v : V ↦ v ≠ 0 ∧ P v).card = k) :
    (evenDiffGraph P hEven).IsRegularOfDegree k := by
  intro x
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hk]
  refine Finset.card_bij (fun y _ ↦ x - y) ?_ ?_ ?_
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset, evenDiffGraph_adj] at hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_ne_zero.mpr hy.1, hy.2⟩
  · intro y₁ _ y₂ _ h
    exact sub_right_inj.mp h
  · intro v hv
    rcases Finset.mem_filter.mp hv with ⟨_, hv0, hvP⟩
    refine ⟨x - v, ?_, sub_sub_cancel x v⟩
    rw [SimpleGraph.mem_neighborFinset, evenDiffGraph_adj]
    refine ⟨fun h ↦ hv0 (sub_eq_self.mp h.symm), ?_⟩
    simpa [sub_sub_cancel] using hvP

end CayleyHelpers

section VOMinusLiteral

/-- Literal quadratic form written for `VO^-(6, 2)` on `Fin 6 → ZMod 2`:
`Q(x) = x₀² + x₀ x₁ + x₁² + x₂² + x₃² + x₄² + x₅²`. -/
def voMinusLiteralForm (x : Fin 6 → ZMod 2) : ZMod 2 :=
  x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2

/-- Definitional unfolding of `voMinusLiteralForm`. -/
@[simp, grind =]
theorem voMinusLiteralForm_apply (x : Fin 6 → ZMod 2) :
    voMinusLiteralForm x =
      x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 :=
  rfl

/-- Symmetry of `voMinusLiteralForm` under negation. -/
lemma voMinusLiteralForm_neg (x : Fin 6 → ZMod 2) :
    voMinusLiteralForm (-x) = voMinusLiteralForm x := by
  simp only [voMinusLiteralForm_apply, Pi.neg_apply]
  ring

/-- Graph on `Fin 6 → ZMod 2` joining distinct `x` and `y` when `voMinusLiteralForm (x - y) = 0`. -/
def voMinusLiteralGraph : SimpleGraph (Fin 6 → ZMod 2) :=
  evenDiffGraph (fun x ↦ voMinusLiteralForm x = 0)
    (fun x ↦ by rw [voMinusLiteralForm_neg])

instance instDecidableRelVoMinusLiteralGraphAdj : DecidableRel voMinusLiteralGraph.Adj :=
  instDecidableRelEvenDiffGraph _ _

/-- Adjacency characterization for `voMinusLiteralGraph`. -/
@[simp, grind =]
theorem voMinusLiteralGraph_adj (x y : Fin 6 → ZMod 2) :
    voMinusLiteralGraph.Adj x y ↔ x ≠ y ∧ voMinusLiteralForm (x - y) = 0 :=
  Iff.rfl

/-- Exactly `31` nonzero vectors in `Fin 6 → ZMod 2` satisfy `voMinusLiteralForm v = 0`. -/
theorem card_voMinusLiteral_zero_ne :
    (Finset.univ.filter fun v : Fin 6 → ZMod 2 ↦ v ≠ 0 ∧ voMinusLiteralForm v = 0).card = 31 := by
  decide

/-- The graph `voMinusLiteralGraph` is `31`-regular (rather than `27`-regular). -/
theorem voMinusLiteralGraph_isRegularOfDegree : voMinusLiteralGraph.IsRegularOfDegree 31 :=
  evenDiffGraph_isRegularOfDegree _ _ card_voMinusLiteral_zero_ne

/-- Counterexample: `voMinusLiteralGraph` is not an `SRG(64, 27, 10, 12)` because its degree at
`0` is `31 ≠ 27`. -/
theorem not_isSRGWith_voMinusLiteral : ¬voMinusLiteralGraph.IsSRGWith 64 27 10 12 := by
  intro h
  have hdeg : voMinusLiteralGraph.degree 0 = 27 := h.regular 0
  rw [voMinusLiteralGraph_isRegularOfDegree 0] at hdeg
  omega

end VOMinusLiteral

section VOPlusLiteral

/-- Literal quadratic form written for `VO^+(6, 2)` on `Fin 6 → ZMod 2`:
`Q(x) = x₀² + x₁² + x₂² + x₃² + x₄² + x₅²`. -/
def voPlusLiteralForm (x : Fin 6 → ZMod 2) : ZMod 2 :=
  x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2

/-- Definitional unfolding of `voPlusLiteralForm`. -/
@[simp, grind =]
theorem voPlusLiteralForm_apply (x : Fin 6 → ZMod 2) :
    voPlusLiteralForm x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 :=
  rfl

/-- Symmetry of `voPlusLiteralForm` under negation. -/
lemma voPlusLiteralForm_neg (x : Fin 6 → ZMod 2) :
    voPlusLiteralForm (-x) = voPlusLiteralForm x := by
  simp only [voPlusLiteralForm_apply, Pi.neg_apply]
  ring

/-- Graph on `Fin 6 → ZMod 2` joining distinct `x` and `y` when `voPlusLiteralForm (x - y) = 0`. -/
def voPlusLiteralZeroGraph : SimpleGraph (Fin 6 → ZMod 2) :=
  evenDiffGraph (fun x ↦ voPlusLiteralForm x = 0)
    (fun x ↦ by rw [voPlusLiteralForm_neg])

instance instDecidableRelVoPlusLiteralZeroGraphAdj : DecidableRel voPlusLiteralZeroGraph.Adj :=
  instDecidableRelEvenDiffGraph _ _

/-- Adjacency characterization for `voPlusLiteralZeroGraph`. -/
@[simp, grind =]
theorem voPlusLiteralZeroGraph_adj (x y : Fin 6 → ZMod 2) :
    voPlusLiteralZeroGraph.Adj x y ↔ x ≠ y ∧ voPlusLiteralForm (x - y) = 0 :=
  Iff.rfl

/-- Graph on `Fin 6 → ZMod 2` joining distinct `x` and `y` when `voPlusLiteralForm (x - y) = 1`. -/
def voPlusLiteralOneGraph : SimpleGraph (Fin 6 → ZMod 2) :=
  evenDiffGraph (fun x ↦ voPlusLiteralForm x = 1)
    (fun x ↦ by rw [voPlusLiteralForm_neg])

instance instDecidableRelVoPlusLiteralOneGraphAdj : DecidableRel voPlusLiteralOneGraph.Adj :=
  instDecidableRelEvenDiffGraph _ _

/-- Adjacency characterization for `voPlusLiteralOneGraph`. -/
@[simp, grind =]
theorem voPlusLiteralOneGraph_adj (x y : Fin 6 → ZMod 2) :
    voPlusLiteralOneGraph.Adj x y ↔ x ≠ y ∧ voPlusLiteralForm (x - y) = 1 :=
  Iff.rfl

/-- Exactly `31` nonzero vectors in `Fin 6 → ZMod 2` satisfy `voPlusLiteralForm v = 0`. -/
theorem card_voPlusLiteral_zero_ne :
    (Finset.univ.filter fun v : Fin 6 → ZMod 2 ↦ v ≠ 0 ∧ voPlusLiteralForm v = 0).card = 31 := by
  decide

/-- Exactly `32` nonzero vectors in `Fin 6 → ZMod 2` satisfy `voPlusLiteralForm v = 1`. -/
theorem card_voPlusLiteral_one_ne :
    (Finset.univ.filter fun v : Fin 6 → ZMod 2 ↦ v ≠ 0 ∧ voPlusLiteralForm v = 1).card = 32 := by
  decide

/-- The graph `voPlusLiteralZeroGraph` is `31`-regular. -/
theorem voPlusLiteralZeroGraph_isRegularOfDegree : voPlusLiteralZeroGraph.IsRegularOfDegree 31 :=
  evenDiffGraph_isRegularOfDegree _ _ card_voPlusLiteral_zero_ne

/-- The graph `voPlusLiteralOneGraph` is `32`-regular. -/
theorem voPlusLiteralOneGraph_isRegularOfDegree : voPlusLiteralOneGraph.IsRegularOfDegree 32 :=
  evenDiffGraph_isRegularOfDegree _ _ card_voPlusLiteral_one_ne

/-- Counterexample: `voPlusLiteralZeroGraph` is not an `SRG(64, 28, 12, 12)` because its degree at
`0` is `31 ≠ 28`. -/
theorem not_isSRGWith_voPlusLiteral_zero : ¬voPlusLiteralZeroGraph.IsSRGWith 64 28 12 12 := by
  intro h
  have hdeg : voPlusLiteralZeroGraph.degree 0 = 28 := h.regular 0
  rw [voPlusLiteralZeroGraph_isRegularOfDegree 0] at hdeg
  omega

/-- Counterexample: `voPlusLiteralOneGraph` is not an `SRG(64, 28, 12, 12)` because its degree at
`0` is `32 ≠ 28`. -/
theorem not_isSRGWith_voPlusLiteral_one : ¬voPlusLiteralOneGraph.IsSRGWith 64 28 12 12 := by
  intro h
  have hdeg : voPlusLiteralOneGraph.degree 0 = 28 := h.regular 0
  rw [voPlusLiteralOneGraph_isRegularOfDegree 0] at hdeg
  omega

end VOPlusLiteral

section VNOTransposition

/-- Indefinite quadratic form on `Fin 4 → ZMod 3`: `Q(x) = x₀² - x₁² + x₂² + x₃²`. -/
def vnoIndefForm (x : Fin 4 → ZMod 3) : ZMod 3 :=
  x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2

/-- Definitional unfolding of `vnoIndefForm`. -/
@[simp, grind =]
theorem vnoIndefForm_apply (x : Fin 4 → ZMod 3) :
    vnoIndefForm x = x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 :=
  rfl

/-- Symmetry of `vnoIndefForm` under negation. -/
lemma vnoIndefForm_neg (x : Fin 4 → ZMod 3) :
    vnoIndefForm (-x) = vnoIndefForm x := by
  simp only [vnoIndefForm_apply, Pi.neg_apply]
  ring

/-- Cayley-type graph on `Fin 4 → ZMod 3` joining distinct `x` and `y` when
`vnoIndefForm (x - y) = 1`. -/
def vnoIndefGraph : SimpleGraph (Fin 4 → ZMod 3) :=
  evenDiffGraph (fun x ↦ vnoIndefForm x = 1)
    (fun x ↦ by rw [vnoIndefForm_neg])

instance instDecidableRelVnoIndefGraphAdj : DecidableRel vnoIndefGraph.Adj :=
  instDecidableRelEvenDiffGraph _ _

/-- Adjacency characterization for `vnoIndefGraph`. -/
@[simp, grind =]
theorem vnoIndefGraph_adj (x y : Fin 4 → ZMod 3) :
    vnoIndefGraph.Adj x y ↔ x ≠ y ∧ vnoIndefForm (x - y) = 1 :=
  Iff.rfl

/-- Exactly `30` nonzero vectors in `Fin 4 → ZMod 3` satisfy `vnoIndefForm v = 1`. -/
theorem card_vnoIndef_one_ne :
    (Finset.univ.filter fun v : Fin 4 → ZMod 3 ↦ v ≠ 0 ∧ vnoIndefForm v = 1).card = 30 := by
  decide

/-- The graph `vnoIndefGraph` is `30`-regular (matching `VNO^-(4, 3)` rather than `VNO^+(4, 3)`). -/
theorem vnoIndefGraph_isRegularOfDegree : vnoIndefGraph.IsRegularOfDegree 30 :=
  evenDiffGraph_isRegularOfDegree _ _ card_vnoIndef_one_ne

/-- Counterexample: `vnoIndefGraph` is not an `SRG(81, 24, 9, 6)` because its degree at `0` is
`30 ≠ 24`. -/
theorem not_isSRGWith_vnoIndef_81_24_9_6 : ¬vnoIndefGraph.IsSRGWith 81 24 9 6 := by
  intro h
  have hdeg : vnoIndefGraph.degree 0 = 24 := h.regular 0
  rw [vnoIndefGraph_isRegularOfDegree 0] at hdeg
  omega

/-- Sum-of-four-squares quadratic form on `Fin 4 → ZMod 3`: `Q(x) = x₀² + x₁² + x₂² + x₃²`. -/
def vnoSumForm (x : Fin 4 → ZMod 3) : ZMod 3 :=
  x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2

/-- Definitional unfolding of `vnoSumForm`. -/
@[simp, grind =]
theorem vnoSumForm_apply (x : Fin 4 → ZMod 3) :
    vnoSumForm x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 :=
  rfl

/-- Symmetry of `vnoSumForm` under negation. -/
lemma vnoSumForm_neg (x : Fin 4 → ZMod 3) :
    vnoSumForm (-x) = vnoSumForm x := by
  simp only [vnoSumForm_apply, Pi.neg_apply]
  ring

/-- Cayley-type graph on `Fin 4 → ZMod 3` joining distinct `x` and `y` when
`vnoSumForm (x - y) = 1`. -/
def vnoSumGraph : SimpleGraph (Fin 4 → ZMod 3) :=
  evenDiffGraph (fun x ↦ vnoSumForm x = 1)
    (fun x ↦ by rw [vnoSumForm_neg])

instance instDecidableRelVnoSumGraphAdj : DecidableRel vnoSumGraph.Adj :=
  instDecidableRelEvenDiffGraph _ _

/-- Adjacency characterization for `vnoSumGraph`. -/
@[simp, grind =]
theorem vnoSumGraph_adj (x y : Fin 4 → ZMod 3) :
    vnoSumGraph.Adj x y ↔ x ≠ y ∧ vnoSumForm (x - y) = 1 :=
  Iff.rfl

/-- Exactly `24` nonzero vectors in `Fin 4 → ZMod 3` satisfy `vnoSumForm v = 1`. -/
theorem card_vnoSum_one_ne :
    (Finset.univ.filter fun v : Fin 4 → ZMod 3 ↦ v ≠ 0 ∧ vnoSumForm v = 1).card = 24 := by
  decide

/-- The graph `vnoSumGraph` is `24`-regular (matching `VNO^+(4, 3)` rather than `VNO^-(4, 3)`). -/
theorem vnoSumGraph_isRegularOfDegree : vnoSumGraph.IsRegularOfDegree 24 :=
  evenDiffGraph_isRegularOfDegree _ _ card_vnoSum_one_ne

/-- Counterexample: `vnoSumGraph` is not an `SRG(81, 30, 9, 12)` because its degree at `0` is
`24 ≠ 30`. -/
theorem not_isSRGWith_vnoSum_81_30_9_12 : ¬vnoSumGraph.IsSRGWith 81 30 9 12 := by
  intro h
  have hdeg : vnoSumGraph.degree 0 = 30 := h.regular 0
  rw [vnoSumGraph_isRegularOfDegree 0] at hdeg
  omega

end VNOTransposition

end Papers.arxiv_2012_08390
