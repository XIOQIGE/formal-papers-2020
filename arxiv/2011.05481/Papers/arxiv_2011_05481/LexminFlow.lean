module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Gurvich, "Balanced flows for
   transshipment problems", arXiv:2011.05481v1, https://arxiv.org/abs/2011.05481v1. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.LexminAttainment
public import PaperLib.Optimization.Multiobjective.LexminOrder
public import Papers.arxiv_2011_05481.Defs

import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Lexmin Linear Programming and Weakly Feasible Flow Sets

This module formalizes Section 1 (Lexmin Linear Programming) of Vladimir Gurvich,
*Balanced flows for transshipment problems* (`arXiv:2011.05481v1`), connecting the paper's
ratio-vector and level-set-size definitions on `Fin m → ℝ` and `Arrow Q → ℝ` directly to
`PaperLib.Optimization.Multiobjective.LexminOrder` and
`PaperLib.Optimization.Multiobjective.LexminAttainment` (`Optimization.ratioVec`,
`Optimization.levelSetSize`, `Optimization.LexminLt`, `PaperLib.Optimization.IsLexminMin`, and
`PaperLib.Optimization.existsUnique_isLexminMin`).

## Main declarations

* `Papers.arxiv_2011_05481.flowRatioVec`, `flowLevelSetSize`, `flowLexminLt`: flow-level
  definitions on `TauCeti.Assignment Q ℝ` via `flowToVec`, with strict-order and `Equiv` bridge
  lemmas connecting `Fin m → ℝ`, `Arrow Q → ℝ`, and `TauCeti.Assignment Q ℝ`.
* `Papers.arxiv_2011_05481.weaklyFeasibleSet`: the set `{v : Arrow Q → ℝ | IsWeaklyFeasible d
  (vecToFlow v)}`, proved convex (`convex_weaklyFeasibleSet`), closed
  (`isClosed_weaklyFeasibleSet`), and contained in the nonnegative orthant
  (`nonneg_weaklyFeasibleSet`).
* `Papers.arxiv_2011_05481.proposition_1_perm_and_midpoint`,
  `proposition_1_perm_and_midpoint_mem`, `proposition_1_flow`,
  `isLexminMin_iff_forall_not_lexminLt`: Proposition 1 (incomparable distinct vectors have
  permuted ratio vectors and their midpoint strictly improves both) and the resulting equivalence
  between strict lexmin dominance and lexmin minimality on convex sets (yielding uniqueness on
  arbitrary convex sets without closedness or nonemptiness).
* `Papers.arxiv_2011_05481.corollary_1_unique_lexmin`,
  `existsUnique_isLexminMin_weaklyFeasibleSet`, `existsUnique_weaklyFeasible_lexmin`,
  `TransshipmentProblem.existsUnique_weaklyFeasible_lexmin`: repaired sharp statement of
  Corollary 1 (requiring nonemptiness and closedness of `K`) and its specialization to
  transshipment problems admitting a weakly feasible flow.

## Source correspondence

* Section 1 (Lexmin Linear Programming) of `arXiv:2011.05481v1`: ratio vector `r(x)`, level-set
  size `L(z, x)`, strict precedence `x ≺ y`, Proposition 1 (`proposition_1_perm_and_midpoint`),
  uniqueness on convex sets (`main.tex` line 300 → `isLexminMin_iff_forall_not_lexminLt`), and
  Corollary 1 (`corollary_1_unique_lexmin`).

## Implementation notes

* Corollary 1 in Section 1 of `arXiv:2011.05481v1` (`main.tex` lines 302–305) states existence and
  uniqueness of a lexmin minimizer for "every convex set `K ⊆ ℝ_≥^m`", omitting nonemptiness
  (`K.Nonempty`) and closedness (`IsClosed K`), although Section 1 opens (`main.tex` line 263) by
  introducing `K` as a convex polyhedral region. Both hypotheses are necessary (see `Sharpness.lean`
  and `README.md` (`## Formalization Notes`)) and are made explicit in `corollary_1_unique_lexmin`.
-/

public section

namespace Papers.arxiv_2011_05481

open Finset Set

/-! ### Ratio Vectors, Level-Set Sizes, and Lexmin Order on Flows -/

section LexminBridge

variable {V : Type*} {Q : V → V → Type*}

/-- Coordinatewise weighted ratio vector `e ↦ x e / lam e` of a flow `x` with respect to
capacities `lam`, viewed on `Arrow Q → ℝ`. -/
noncomputable def flowRatioVec (lam x : TauCeti.Assignment Q ℝ) : Arrow Q → ℝ :=
  Optimization.ratioVec (flowToVec lam) (flowToVec x)

theorem flowRatioVec_def (lam x : TauCeti.Assignment Q ℝ) :
    flowRatioVec lam x = Optimization.ratioVec (flowToVec lam) (flowToVec x) :=
  (rfl)

@[simp, grind =]
theorem flowRatioVec_apply (lam x : TauCeti.Assignment Q ℝ) {u v : V} (e : Q u v) :
    flowRatioVec lam x ⟨u, v, e⟩ = x e / lam e := by
  rw [flowRatioVec_def, Optimization.ratioVec_apply, flowToVec_apply, flowToVec_apply]

@[simp]
theorem flowRatioVec_vecToFlow (lam : TauCeti.Assignment Q ℝ) (v : Arrow Q → ℝ) :
    flowRatioVec lam (vecToFlow v) = Optimization.ratioVec (flowToVec lam) v := by
  rw [flowRatioVec_def, flowToVec_vecToFlow]

variable [Fintype V] [∀ u w, Fintype (Q u w)]

/-- Number of arcs `e : Arrow Q` whose flow-to-capacity ratio `x e / lam e` is at least `z`. -/
noncomputable def flowLevelSetSize (lam x : TauCeti.Assignment Q ℝ) (z : ℝ) : ℕ :=
  Optimization.levelSetSize (flowToVec lam) (flowToVec x) z

theorem flowLevelSetSize_def (lam x : TauCeti.Assignment Q ℝ) (z : ℝ) :
    flowLevelSetSize lam x z = Optimization.levelSetSize (flowToVec lam) (flowToVec x) z :=
  (rfl)

theorem flowLevelSetSize_antitone (lam x : TauCeti.Assignment Q ℝ) :
    Antitone (flowLevelSetSize lam x) :=
  Optimization.levelSetSize_antitone (flowToVec lam) (flowToVec x)

@[simp]
theorem flowLevelSetSize_vecToFlow (lam : TauCeti.Assignment Q ℝ) (v : Arrow Q → ℝ) (z : ℝ) :
    flowLevelSetSize lam (vecToFlow v) z = Optimization.levelSetSize (flowToVec lam) v z := by
  rw [flowLevelSetSize_def, flowToVec_vecToFlow]

/-- Strict lexicographic minimax ("lexmin") order on `TauCeti.Assignment Q ℝ` with respect to
capacities `lam`, induced via `flowToVec` from `Optimization.LexminLt`. -/
def flowLexminLt (lam x y : TauCeti.Assignment Q ℝ) : Prop :=
  Optimization.LexminLt (flowToVec lam) (flowToVec x) (flowToVec y)

theorem flowLexminLt_def (lam x y : TauCeti.Assignment Q ℝ) :
    flowLexminLt lam x y = Optimization.LexminLt (flowToVec lam) (flowToVec x) (flowToVec y) :=
  (rfl)

theorem flowLexminLt_iff (lam x y : TauCeti.Assignment Q ℝ) :
    flowLexminLt lam x y ↔ Optimization.LexminLt (flowToVec lam) (flowToVec x) (flowToVec y) :=
  Iff.rfl

@[simp]
theorem flowLexminLt_vecToFlow_iff (lam : TauCeti.Assignment Q ℝ) (u v : Arrow Q → ℝ) :
    flowLexminLt lam (vecToFlow u) (vecToFlow v) ↔
      Optimization.LexminLt (flowToVec lam) u v := by
  rw [flowLexminLt_iff, flowToVec_vecToFlow, flowToVec_vecToFlow]

theorem flowLexminLt_irrefl (lam x : TauCeti.Assignment Q ℝ) : ¬ flowLexminLt lam x x :=
  Optimization.lexminLt_irrefl (flowToVec lam) (flowToVec x)

theorem flowLexminLt_asymm {lam x y : TauCeti.Assignment Q ℝ} (hxy : flowLexminLt lam x y) :
    ¬ flowLexminLt lam y x :=
  Optimization.lexminLt_asymm hxy

theorem flowLexminLt_trans {lam x y w : TauCeti.Assignment Q ℝ}
    (hxy : flowLexminLt lam x y) (hyw : flowLexminLt lam y w) : flowLexminLt lam x w :=
  Optimization.lexminLt_trans hxy hyw

theorem isStrictOrder_flowLexminLt (lam : TauCeti.Assignment Q ℝ) :
    IsStrictOrder (TauCeti.Assignment Q ℝ) (flowLexminLt lam) where
  irrefl := flowLexminLt_irrefl lam
  trans _ _ _ := flowLexminLt_trans

end LexminBridge

section EquivBridge

variable {ι κ : Type*}

/-- Reindexing weights and vectors along `e : κ ≃ ι` preserves `Optimization.ratioVec`. -/
theorem ratioVec_comp_equiv (e : κ ≃ ι) (lam x : ι → ℝ) :
    Optimization.ratioVec (lam ∘ e) (x ∘ e) = Optimization.ratioVec lam x ∘ e :=
  Optimization.ratioVec_comp lam x e

/-- Reindexing along any indexing equivalence `e : κ ≃ ι` (for instance `Fin m ≃ Arrow Q`)
preserves `PaperLib.Optimization.IsLexminMin`. -/
theorem isLexminMin_comp_equiv [Fintype ι] [Fintype κ] (e : κ ≃ ι)
    (lam : ι → ℝ) (K : Set (ι → ℝ)) (x : ι → ℝ) :
    PaperLib.Optimization.IsLexminMin (lam ∘ e) ((fun w : κ → ℝ ↦ w ∘ e.symm) ⁻¹' K) (x ∘ e) ↔
      PaperLib.Optimization.IsLexminMin lam K x := by
  rw [PaperLib.Optimization.isLexminMin_iff, PaperLib.Optimization.isLexminMin_iff]
  have hxcomp : (x ∘ e) ∘ e.symm = x := by
    ext i
    simp
  simp only [Set.mem_preimage, hxcomp]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hmin y hy hne
    have hne' : y ∘ e ≠ x ∘ e := fun h ↦ hne (by
      ext i
      simpa using congr_fun h (e.symm i))
    have hycomp : (y ∘ e) ∘ e.symm = y := by
      ext i
      simp
    exact (Optimization.lexminLt_comp_equiv e lam x y).mp
      (hmin (y ∘ e) (by simpa [hycomp] using hy) hne')
  · intro hmin w hw hne
    have hne' : w ∘ e.symm ≠ x := fun h ↦ hne (by
      ext k
      simpa using congr_fun h (e k))
    have hlt := hmin (w ∘ e.symm) hw hne'
    rw [← Optimization.lexminLt_comp_equiv e lam x (w ∘ e.symm)] at hlt
    have hwcomp : (w ∘ e.symm) ∘ e = w := by
      ext k
      simp
    simpa [hwcomp] using hlt

/-- Under any numbering `e : Fin m ≃ Arrow Q` of the arcs, `flowLexminLt` agrees with
`Optimization.LexminLt` on `Fin m → ℝ`. -/
theorem flowLexminLt_iff_fin {V : Type*} {Q : V → V → Type*}
    [Fintype V] [∀ u w, Fintype (Q u w)] {m : ℕ} (e : Fin m ≃ Arrow Q)
    (lam x y : TauCeti.Assignment Q ℝ) :
    flowLexminLt lam x y ↔
      Optimization.LexminLt (flowToVec lam ∘ e) (flowToVec x ∘ e) (flowToVec y ∘ e) :=
  (Optimization.lexminLt_comp_equiv e (flowToVec lam) (flowToVec x) (flowToVec y)).symm

end EquivBridge

/-! ### Convexity, Closedness, and Nonnegativity of Weakly Feasible Flows -/

section WeaklyFeasibleSet

variable {V : Type*} (Q : V → V → Type*) [Fintype V] [∀ u w, Fintype (Q u w)] (d : V → ℝ)

/-- The set of all weakly feasible flows for `(Q, d)`, embedded in `Arrow Q → ℝ`. -/
def weaklyFeasibleSet : Set (Arrow Q → ℝ) :=
  {v | IsWeaklyFeasible d (vecToFlow v)}

theorem weaklyFeasibleSet_def :
    weaklyFeasibleSet Q d = {v | IsWeaklyFeasible d (vecToFlow v)} :=
  (rfl)

@[simp, grind =]
theorem mem_weaklyFeasibleSet {v : Arrow Q → ℝ} :
    v ∈ weaklyFeasibleSet Q d ↔ IsWeaklyFeasible d (vecToFlow v) := by
  rw [weaklyFeasibleSet_def]
  rfl

theorem flowToVec_mem_weaklyFeasibleSet_iff (x : TauCeti.Assignment Q ℝ) :
    flowToVec x ∈ weaklyFeasibleSet Q d ↔ IsWeaklyFeasible d x := by
  rw [mem_weaklyFeasibleSet, vecToFlow_flowToVec]

private lemma excessAt_smul_add_smul (a b : ℝ) (x y : TauCeti.Assignment Q ℝ) (v : V) :
    TauCeti.excessAt (a • x + b • y) v =
      a * TauCeti.excessAt x v + b * TauCeti.excessAt y v := by
  simp only [TauCeti.excessAt_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- The set `weaklyFeasibleSet Q d` of weakly feasible flows is convex. -/
theorem convex_weaklyFeasibleSet : Convex ℝ (weaklyFeasibleSet Q d) := by
  intro u hu w hw a b ha hb hab
  rw [mem_weaklyFeasibleSet, isWeaklyFeasible_iff] at hu hw ⊢
  have hu0 := (vecToFlow_nonneg_iff u).1 hu.1
  have hw0 := (vecToFlow_nonneg_iff w).1 hw.1
  refine ⟨(vecToFlow_nonneg_iff _).2 fun e ↦ ?_, fun v ↦ ?_⟩
  · simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hu0 e)) (mul_nonneg hb (hw0 e))
  · rw [vecToFlow_smul_add_smul, excessAt_smul_add_smul, hu.2 v, hw.2 v]
    calc
      a * -d v + b * -d v = (a + b) * -d v := by ring
      _ = -d v := by rw [hab, one_mul]

/-- The set `weaklyFeasibleSet Q d` of weakly feasible flows is closed in `Arrow Q → ℝ`. -/
theorem isClosed_weaklyFeasibleSet : IsClosed (weaklyFeasibleSet Q d) := by
  have hset :
      weaklyFeasibleSet Q d =
        (⋂ e : Arrow Q, {v : Arrow Q → ℝ | 0 ≤ v e}) ∩
          ⋂ u : V, {v : Arrow Q → ℝ | TauCeti.excessAt (vecToFlow v) u = -d u} := by
    ext v
    simp only [mem_weaklyFeasibleSet, isWeaklyFeasible_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
    rw [vecToFlow_nonneg_iff]
    simp only [Pi.le_def, Pi.zero_apply]
  rw [hset]
  refine IsClosed.inter (isClosed_iInter fun e ↦ ?_) (isClosed_iInter fun u ↦ ?_)
  · exact isClosed_le continuous_const (continuous_apply e)
  · have hcont : Continuous fun v : Arrow Q → ℝ ↦ TauCeti.excessAt (vecToFlow v) u := by
      simp_rw [TauCeti.excessAt_def, vecToFlow_apply]
      refine Continuous.sub
        (continuous_finsetSum _ fun w _ ↦ continuous_finsetSum _ fun e _ ↦
          continuous_apply (⟨w, u, e⟩ : Arrow Q))
        (continuous_finsetSum _ fun w _ ↦ continuous_finsetSum _ fun e _ ↦
          continuous_apply (⟨u, w, e⟩ : Arrow Q))
    exact isClosed_eq hcont continuous_const

/-- Every coordinate of a vector in `weaklyFeasibleSet Q d` is nonnegative. -/
theorem nonneg_weaklyFeasibleSet : ∀ v ∈ weaklyFeasibleSet Q d, ∀ e, 0 ≤ v e :=
  fun _ hv e ↦ (vecToFlow_nonneg_iff _).1 ((mem_weaklyFeasibleSet Q d).1 hv).nonneg e

variable {Q d}

/-- Characterization of `PaperLib.Optimization.IsLexminMin` on `weaklyFeasibleSet Q d` in terms of
`IsWeaklyFeasible` and `flowLexminLt`. -/
theorem isLexminMin_weaklyFeasibleSet_iff (lam x : TauCeti.Assignment Q ℝ) :
    PaperLib.Optimization.IsLexminMin (flowToVec lam) (weaklyFeasibleSet Q d) (flowToVec x) ↔
      IsWeaklyFeasible d x ∧
        ∀ y : TauCeti.Assignment Q ℝ, IsWeaklyFeasible d y → y ≠ x → flowLexminLt lam x y := by
  rw [PaperLib.Optimization.isLexminMin_iff, flowToVec_mem_weaklyFeasibleSet_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h y hy hne
    have hne_v : flowToVec y ≠ flowToVec x := fun heq ↦ hne (flowToVec_injective heq)
    exact h (flowToVec y) ((flowToVec_mem_weaklyFeasibleSet_iff Q d y).2 hy) hne_v
  · intro h v hv hne
    have hne_f : vecToFlow v ≠ x := fun heq ↦
      hne (by simpa [flowToVec_vecToFlow] using congrArg flowToVec heq)
    have hlt := h (vecToFlow v) ((mem_weaklyFeasibleSet Q d).1 hv) hne_f
    rwa [flowLexminLt_iff, flowToVec_vecToFlow] at hlt

end WeaklyFeasibleSet

/-! ### Proposition 1: Permutation Equivalence and Strict Midpoint Improvement -/

section Proposition1

/-- If two distinct vectors `x, y` are incomparable under `Optimization.LexminLt lam` (for
strictly positive weights `lam`), then the ratio vector of `x` is a coordinate permutation of the
ratio vector of `y`, and their midpoint `(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y` is strictly lexmin
smaller than both `x` and `y`. -/
theorem proposition_1_perm_and_midpoint {ι : Type*} [Fintype ι] {lam : ι → ℝ}
    (hlam : ∀ i, 0 < lam i) {x y : ι → ℝ} (hne : x ≠ y)
    (hnxy : ¬ Optimization.LexminLt lam x y) (hnyx : ¬ Optimization.LexminLt lam y x) :
    (∃ σ : Equiv.Perm ι, Optimization.ratioVec lam x = Optimization.ratioVec lam y ∘ σ) ∧
      Optimization.LexminLt lam ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) x ∧
      Optimization.LexminLt lam ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) y := by
  have hlevel : ∀ z, Optimization.levelSetSize lam x z = Optimization.levelSetSize lam y z := by
    rcases Optimization.exists_eq_or_lexminLt lam x y with h | h | h
    · exact h
    · exact (hnxy h).elim
    · exact (hnyx h).elim
  exact ⟨(Optimization.levelSetSize_eq_iff_exists_perm lam x y).mp hlevel,
    Optimization.lexminLt_midpoint_of_not_lexminLt hne hlam hnxy hnyx⟩

/-- Convex-set variant of `proposition_1_perm_and_midpoint`: when `x, y ∈ K` and `K` is convex, the
strictly improved midpoint `(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y` also lies in `K`. -/
theorem proposition_1_perm_and_midpoint_mem {ι : Type*} [Fintype ι] {lam : ι → ℝ}
    (hlam : ∀ i, 0 < lam i) {K : Set (ι → ℝ)} (hK : Convex ℝ K) {x y : ι → ℝ}
    (hx : x ∈ K) (hy : y ∈ K) (hne : x ≠ y)
    (hnxy : ¬ Optimization.LexminLt lam x y) (hnyx : ¬ Optimization.LexminLt lam y x) :
    (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ K ∧
      (∃ σ : Equiv.Perm ι, Optimization.ratioVec lam x = Optimization.ratioVec lam y ∘ σ) ∧
      Optimization.LexminLt lam ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) x ∧
      Optimization.LexminLt lam ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) y := by
  refine ⟨hK hx hy (by norm_num) (by norm_num) (by norm_num), ?_⟩
  exact proposition_1_perm_and_midpoint hlam hne hnxy hnyx

/-- Specialization of `proposition_1_perm_and_midpoint_mem` to weakly feasible flows: two distinct
incomparable weakly feasible flows have permuted ratio vectors, and their midpoint is weakly
feasible and strictly lexmin smaller than both. -/
theorem proposition_1_flow {V : Type*} {Q : V → V → Type*}
    [Fintype V] [∀ u w, Fintype (Q u w)] {d : V → ℝ} {lam : TauCeti.Assignment Q ℝ}
    (hlam : ∀ {u v} (e : Q u v), 0 < lam e) {x y : TauCeti.Assignment Q ℝ}
    (hx : IsWeaklyFeasible d x) (hy : IsWeaklyFeasible d y) (hne : x ≠ y)
    (hnxy : ¬ flowLexminLt lam x y) (hnyx : ¬ flowLexminLt lam y x) :
    IsWeaklyFeasible d ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ∧
      (∃ σ : Equiv.Perm (Arrow Q), flowRatioVec lam x = flowRatioVec lam y ∘ σ) ∧
      flowLexminLt lam ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) x ∧
      flowLexminLt lam ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) y := by
  have hlam' : ∀ e : Arrow Q, 0 < flowToVec lam e := fun ⟨u, v, e⟩ ↦ by
    rw [flowToVec_apply]
    exact hlam e
  have hne' : flowToVec x ≠ flowToVec y := fun h ↦ hne (flowToVec_injective h)
  have hprop := proposition_1_perm_and_midpoint_mem hlam' (convex_weaklyFeasibleSet Q d)
    ((flowToVec_mem_weaklyFeasibleSet_iff Q d x).mpr hx)
    ((flowToVec_mem_weaklyFeasibleSet_iff Q d y).mpr hy)
    hne' hnxy hnyx
  rcases hprop with ⟨hm_mem, hperm, hmx, hmy⟩
  have hmid : flowToVec ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) =
      (1 / 2 : ℝ) • flowToVec x + (1 / 2 : ℝ) • flowToVec y := by
    apply vecToFlow_injective
    rw [vecToFlow_smul_add_smul, vecToFlow_flowToVec, vecToFlow_flowToVec, vecToFlow_flowToVec]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← flowToVec_mem_weaklyFeasibleSet_iff, hmid]
    exact hm_mem
  · exact hperm
  · rw [flowLexminLt_iff, hmid]
    exact hmx
  · rw [flowLexminLt_iff, hmid]
    exact hmy

/-- On any convex set `K` with strictly positive weights `lam`, a point `x ∈ K` strictly
lexmin-precedes every distinct point of `K` if and only if no point of `K` strictly
lexmin-precedes `x`. -/
theorem isLexminMin_iff_forall_not_lexminLt {ι : Type*} [Fintype ι] {lam : ι → ℝ}
    (hlam : ∀ i, 0 < lam i) {K : Set (ι → ℝ)} (hK : Convex ℝ K) (x : ι → ℝ) :
    PaperLib.Optimization.IsLexminMin lam K x ↔
      x ∈ K ∧ ∀ y ∈ K, ¬ Optimization.LexminLt lam y x := by
  rw [PaperLib.Optimization.isLexminMin_iff]
  refine and_congr_right fun hx ↦ ⟨fun h y hy ↦ ?_, fun h y hy hne ↦ ?_⟩
  · by_cases hne : y = x
    · subst hne
      exact Optimization.lexminLt_irrefl lam y
    · exact Optimization.lexminLt_asymm (h y hy hne)
  · by_contra hnxy
    have hnyx : ¬ Optimization.LexminLt lam y x := h y hy
    obtain ⟨hm_mem, _, hmx, _⟩ :=
      proposition_1_perm_and_midpoint_mem hlam hK hx hy (Ne.symm hne) hnxy hnyx
    exact h _ hm_mem hmx

end Proposition1

/-! ### Corollary 1: Existence and Uniqueness of the Lexmin Solution -/

section Corollary1

/-- Repaired sharp existence-and-uniqueness theorem for lexmin linear programming: for every
nonempty, closed, convex subset `K ⊆ ι → ℝ` contained in the nonnegative orthant and every strictly
positive weight vector `lam`, there exists a unique lexmin minimizer in `K`. -/
theorem corollary_1_unique_lexmin {ι : Type*} [Fintype ι] {lam : ι → ℝ}
    (hlam : ∀ i, 0 < lam i) {K : Set (ι → ℝ)} (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) (hK_nonneg : ∀ x ∈ K, ∀ i, 0 ≤ x i) :
    ∃! xStar : ι → ℝ, PaperLib.Optimization.IsLexminMin lam K xStar :=
  PaperLib.Optimization.existsUnique_isLexminMin hlam hK_ne hK_closed hK_conv hK_nonneg

/-- Existence and uniqueness of a lexmin minimizer on `weaklyFeasibleSet Q d`. -/
theorem existsUnique_isLexminMin_weaklyFeasibleSet {V : Type*} {Q : V → V → Type*}
    [Fintype V] [∀ u w, Fintype (Q u w)]
    {d : V → ℝ} {lam : TauCeti.Assignment Q ℝ}
    (hlam : ∀ {u v} (e : Q u v), 0 < lam e)
    (hne : ∃ x : TauCeti.Assignment Q ℝ, IsWeaklyFeasible d x) :
    ∃! vStar : Arrow Q → ℝ,
      PaperLib.Optimization.IsLexminMin (flowToVec lam) (weaklyFeasibleSet Q d) vStar := by
  obtain ⟨x₀, hx₀⟩ := hne
  refine corollary_1_unique_lexmin (lam := flowToVec lam) (fun ⟨u, v, e⟩ ↦ ?_)
    ⟨flowToVec x₀, (flowToVec_mem_weaklyFeasibleSet_iff Q d x₀).mpr hx₀⟩
    (isClosed_weaklyFeasibleSet Q d) (convex_weaklyFeasibleSet Q d)
    (nonneg_weaklyFeasibleSet Q d)
  rw [flowToVec_apply]
  exact hlam e

/-- Existence and uniqueness of a weakly feasible lexmin flow for any transshipment network with
strictly positive capacities and at least one weakly feasible flow. -/
theorem existsUnique_weaklyFeasible_lexmin {V : Type*} {Q : V → V → Type*}
    [Fintype V] [∀ u w, Fintype (Q u w)]
    {d : V → ℝ} {lam : TauCeti.Assignment Q ℝ}
    (hlam : ∀ {u v} (e : Q u v), 0 < lam e)
    (hne : ∃ x : TauCeti.Assignment Q ℝ, IsWeaklyFeasible d x) :
    ∃! xStar : TauCeti.Assignment Q ℝ,
      IsWeaklyFeasible d xStar ∧
        ∀ y : TauCeti.Assignment Q ℝ, IsWeaklyFeasible d y → y ≠ xStar →
          flowLexminLt lam xStar y := by
  obtain ⟨vStar, hvStar, hvStar_uniq⟩ := existsUnique_isLexminMin_weaklyFeasibleSet hlam hne
  refine ⟨vecToFlow vStar, ?_, ?_⟩
  · have hv' : PaperLib.Optimization.IsLexminMin (flowToVec lam) (weaklyFeasibleSet Q d)
        (flowToVec (vecToFlow vStar)) := by
      simpa [flowToVec_vecToFlow] using hvStar
    exact (isLexminMin_weaklyFeasibleSet_iff lam (vecToFlow vStar)).mp hv'
  · intro x' hx'
    have hx'' : PaperLib.Optimization.IsLexminMin (flowToVec lam)
        (weaklyFeasibleSet Q d) (flowToVec x') :=
      (isLexminMin_weaklyFeasibleSet_iff lam x').mpr hx'
    have heq : flowToVec x' = vStar := hvStar_uniq (flowToVec x') hx''
    simpa using congrArg vecToFlow heq

/-- Existence and uniqueness of a weakly feasible lexmin flow on a `TransshipmentProblem`. -/
theorem TransshipmentProblem.existsUnique_weaklyFeasible_lexmin {V : Type*} {Q : V → V → Type*}
    [Fintype V] [∀ u w, Fintype (Q u w)] (P : TransshipmentProblem V Q)
    (hne : ∃ x : TauCeti.Assignment Q ℝ, IsWeaklyFeasible P.demand x) :
    ∃! xStar : TauCeti.Assignment Q ℝ,
      IsWeaklyFeasible P.demand xStar ∧
        ∀ y : TauCeti.Assignment Q ℝ, IsWeaklyFeasible P.demand y → y ≠ xStar →
          flowLexminLt P.cap xStar y :=
  Papers.arxiv_2011_05481.existsUnique_weaklyFeasible_lexmin P.cap_pos hne

end Corollary1

end Papers.arxiv_2011_05481
