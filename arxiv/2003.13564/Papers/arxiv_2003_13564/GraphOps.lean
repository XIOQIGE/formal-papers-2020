module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Lemonnier, John van de Wetering,
   Aleks Kissinger, "Hypergraph Simplification: Linking the Path-sum Approach to the
   ZH-calculus", arXiv:2003.13564, https://arxiv.org/abs/2003.13564, DOI:
   https://doi.org/10.4204/EPTCS.340.10. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2003_13564.BoolPoly
public import Papers.arxiv_2003_13564.ZHDiagram
public import Papers.arxiv_2003_13564.HypergraphNormalForm
public import Papers.arxiv_2003_13564.PathSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local Complementation, Pivoting, Hyper-Local Complementation, and Regular Hyper-Pivot

This module formalizes Section 4.1 (`sec:hlc`) and the graph-theoretic and regular hyper-pivot
portions of Section 4.2 (`s:hyper-pivot`) of Lemonnier, van de Wetering, and Kissinger,
*"Hypergraph Simplification: Linking the Path-sum Approach to the ZH-calculus"*
(`arXiv:2003.13564`, EPTCS 340.10).

## Main definitions

* `Papers.arxiv_2003_13564.localComp`:
  local complementation $G \star u$ on `SimpleGraph V` (Definition 4.3).
* `Papers.arxiv_2003_13564.pivot`:
  graph pivot $G \star u \star v \star u$ along an edge $uv$ (Definition 4.8).
* `Papers.arxiv_2003_13564.hlocalCompLHS`, `Papers.arxiv_2003_13564.hlocalCompRHS`:
  LHS and RHS ZH-diagrams of hyper-local complementation (Proposition 4.4, `eq:hlocal-comp`).
* `Papers.arxiv_2003_13564.rhpLHS`, `Papers.arxiv_2003_13564.rhpRHS`:
  LHS and RHS ZH-diagrams of the regular hyper-pivot rule (Proposition 4.10, (RHP)).

## Main results

* `Papers.arxiv_2003_13564.localComp_involutive`, `Papers.arxiv_2003_13564.pivot_adj_of_ne`,
  `Papers.arxiv_2003_13564.pivot_symm`, `Papers.arxiv_2003_13564.pivot_involutive`:
  structural graph-theoretic theorems for local complementation and pivoting.
* `Papers.arxiv_2003_13564.prop_hlocal_comp`, `Papers.arxiv_2003_13564.eq_local_comp`,
  `Papers.arxiv_2003_13564.hlocal_comp_corresponds_omega`:
  hyper-local complementation (Proposition 4.4), simple-graph local complementation
  (Eq. `eq:local-comp`), and exact correspondence with the `[ω]` path-sum rule (§4.1).
* `Papers.arxiv_2003_13564.prop_hyper_pivot`, `Papers.arxiv_2003_13564.prop_pivot`,
  `Papers.arxiv_2003_13564.self_loop_removal`:
  regular hyper-pivot (Proposition 4.10), graph pivoting (Proposition 4.9), and self-loop removal.
* `Papers.arxiv_2003_13564.rhp_derives_HS1_unlabeled`,
  `Papers.arxiv_2003_13564.rhp_derives_BA1`, `Papers.arxiv_2003_13564.rhp_derives_BA2`:
  derivations of `(HS1)` (unlabeled), `(BA1)`, and `(BA2)` from `(RHP)` (`main.tex:949-951`).
-/

public section

namespace Papers.arxiv_2003_13564

open Cslib Finset BigOperators Matrix

/-! ### Definitions 4.3 & 4.8: Local Complementation and Pivoting on `SimpleGraph V` -/

/-- Definition 4.3 (`main.tex:769-771`): the *local complementation* $G \star u$ of a simple graph
`G` about a vertex `u` complements adjacency among neighbors of `u` and leaves all other edges
unchanged. -/
def localComp {V : Type*} (G : SimpleGraph V) (u : V) : SimpleGraph V where
  Adj v w := v ≠ w ∧ ((G.Adj u v ∧ G.Adj u w) ∧ ¬G.Adj v w ∨
                      ¬(G.Adj u v ∧ G.Adj u w) ∧ G.Adj v w)
  symm := ⟨fun v w h ↦ by
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with ⟨⟨huv, huw⟩, hnvw⟩ | ⟨hnot, hvw⟩
    · exact Or.inl ⟨⟨huw, huv⟩, fun hwv ↦ hnvw hwv.symm⟩
    · exact Or.inr ⟨fun ⟨huw, huv⟩ ↦ hnot ⟨huv, huw⟩, hvw.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem localComp_adj_iff {V : Type*} (G : SimpleGraph V) (u v w : V) :
    (localComp G u).Adj v w ↔
      v ≠ w ∧ ((G.Adj u v ∧ G.Adj u w) ∧ ¬G.Adj v w ∨
               ¬(G.Adj u v ∧ G.Adj u w) ∧ G.Adj v w) :=
  Iff.rfl

/-- Local complementation about `u` does not change the neighborhood of `u`. -/
@[simp] theorem localComp_adj_self_left {V : Type*} (G : SimpleGraph V) (u v : V) :
    (localComp G u).Adj u v ↔ G.Adj u v := by
  simp only [localComp_adj_iff, G.loopless.irrefl u, false_and, not_false_eq_true, true_and,
    false_or]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩

@[simp] theorem localComp_adj_self_right {V : Type*} (G : SimpleGraph V) (u v : V) :
    (localComp G u).Adj v u ↔ G.Adj v u := by
  rw [SimpleGraph.adj_comm, localComp_adj_self_left, SimpleGraph.adj_comm]

/-- Local complementation is an involution: $(G \star u) \star u = G$. -/
theorem localComp_involutive {V : Type*} (G : SimpleGraph V) (u : V) :
    localComp (localComp G u) u = G := by
  ext v w
  simp only [localComp_adj_iff]
  by_cases hne : v = w
  · subst hne; simp
  · by_cases hN : G.Adj u v ∧ G.Adj u w
    · have huv : u ≠ v := hN.1.ne
      have huw : u ≠ w := hN.2.ne
      by_cases hvw : G.Adj v w <;> simp [hne, hN, hvw, huv, huw]
    · by_cases hvw : G.Adj v w <;> simp [hne, hN, hvw] <;> tauto

/-- Definition 4.8 (`main.tex:912-914`): the *pivot* of a simple graph `G` along an edge `uv`
is $G \star u \star v \star u$. -/
def pivot {V : Type*} (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  localComp (localComp (localComp G u) v) u

theorem pivot_eq_localComp {V : Type*} (G : SimpleGraph V) (u v : V) :
    pivot G u v = localComp (localComp (localComp G u) v) u := by rfl

/-- Adjacency characterization of `pivot G u v` for vertices `x, y ∉ {u, v}` (`main.tex:915`):
pivoting along `uv` complements adjacency between two vertices `x ≠ y` outside `{u, v}` if and
only if they lie in two distinct sets among $N(u)\setminus N(v)$, $N(v)\setminus N(u)$, and
$N(u)\cap N(v)$, equivalently `Xor' (G.Adj u x ∧ G.Adj v y) (G.Adj u y ∧ G.Adj v x)`. -/
theorem pivot_adj_of_ne {V : Type*} (G : SimpleGraph V) {u v x y : V}
    (huv : G.Adj u v) (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v) :
    (pivot G u v).Adj x y ↔
      x ≠ y ∧
        (((G.Adj u x ∧ G.Adj v y) ∧ ¬(G.Adj u y ∧ G.Adj v x) ∨
          ¬(G.Adj u x ∧ G.Adj v y) ∧ (G.Adj u y ∧ G.Adj v x)) ∧ ¬G.Adj x y ∨
         ¬((G.Adj u x ∧ G.Adj v y) ∧ ¬(G.Adj u y ∧ G.Adj v x) ∨
           ¬(G.Adj u x ∧ G.Adj v y) ∧ (G.Adj u y ∧ G.Adj v x)) ∧ G.Adj x y) := by
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [pivot, localComp_adj_iff, hxy, huv, huv.symm, ne_eq, not_false_eq_true, true_and]
    have hvu_ne : v ≠ u := huv.ne.symm
    have hux_ne : u ≠ x := hxu.symm
    have hvx_ne : v ≠ x := hxv.symm
    have huy_ne : u ≠ y := hyu.symm
    have hvy_ne : v ≠ y := hyv.symm
    by_cases h1 : G.Adj u x <;> by_cases h2 : G.Adj v x <;>
    by_cases h3 : G.Adj u y <;> by_cases h4 : G.Adj v y <;>
    by_cases h5 : G.Adj x y <;>
      simp [h1, h2, h3, h4, h5, hvu_ne, hux_ne, hvx_ne, huy_ne, hvy_ne]

/-- Pivoting along edge `uv` preserves the edge `{u, v}`. -/
theorem pivot_adj_uv {V : Type*} (G : SimpleGraph V) {u v : V} (huv : G.Adj u v) :
    (pivot G u v).Adj u v := by
  simp [pivot, huv]

/-- Pivoting along edge `uv` swaps the external neighborhoods of `u` and `v`. -/
theorem pivot_adj_u {V : Type*} (G : SimpleGraph V) {u v x : V}
    (huv : G.Adj u v) (hxu : x ≠ u) (hxv : x ≠ v) :
    (pivot G u v).Adj u x ↔ G.Adj v x := by
  have hvu : G.Adj v u := huv.symm
  have hvu_ne : v ≠ u := huv.ne.symm
  have hux : u ≠ x := hxu.symm
  have hvx : v ≠ x := hxv.symm
  simp only [pivot, localComp_adj_self_left, localComp_adj_iff, huv, hvu, hvu_ne, hux, hvx, ne_eq,
    not_false_eq_true, true_and]
  by_cases h1 : G.Adj u x <;> by_cases h2 : G.Adj v x <;> simp [h1, h2]

theorem pivot_adj_v {V : Type*} (G : SimpleGraph V) {u v x : V}
    (huv : G.Adj u v) (hxu : x ≠ u) (hxv : x ≠ v) :
    (pivot G u v).Adj v x ↔ G.Adj u x := by
  have hvu : G.Adj v u := huv.symm
  have huv_ne : u ≠ v := huv.ne
  have hvu_ne : v ≠ u := huv.ne.symm
  have hux : u ≠ x := hxu.symm
  have hvx : v ≠ x := hxv.symm
  simp only [pivot, localComp_adj_iff, huv, hvu, huv_ne, hvu_ne, hux, hvx, ne_eq,
    not_false_eq_true, true_and]
  by_cases h1 : G.Adj u x <;> by_cases h2 : G.Adj v x <;> simp [h1, h2]

/-- Pivoting along an edge `uv` is symmetric in `u` and `v`:
$G \star u \star v \star u = G \star v \star u \star v$. -/
theorem pivot_symm {V : Type*} (G : SimpleGraph V) {u v : V} (huv : G.Adj u v) :
    pivot G u v = pivot G v u := by
  ext x y
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases hxu : x = u
    · subst hxu
      by_cases hyv : y = v
      · subst hyv
        exact ⟨fun _ ↦ (pivot_adj_uv G huv.symm).symm, fun _ ↦ pivot_adj_uv G huv⟩
      · rw [pivot_adj_u G huv (Ne.symm hxy) hyv, pivot_adj_v G huv.symm hyv (Ne.symm hxy)]
    · by_cases hxv : x = v
      · subst hxv
        by_cases hyu : y = u
        · subst hyu
          exact ⟨fun _ ↦ pivot_adj_uv G huv.symm, fun _ ↦ (pivot_adj_uv G huv).symm⟩
        · rw [pivot_adj_v G huv hyu (Ne.symm hxy), pivot_adj_u G huv.symm (Ne.symm hxy) hyu]
      · by_cases hyu : y = u
        · subst hyu
          rw [SimpleGraph.adj_comm]
          conv_rhs => rw [SimpleGraph.adj_comm]
          rw [pivot_adj_u G huv hxu hxv, pivot_adj_v G huv.symm hxv hxu]
        · by_cases hyv : y = v
          · subst hyv
            rw [SimpleGraph.adj_comm]
            conv_rhs => rw [SimpleGraph.adj_comm]
            rw [pivot_adj_v G huv hxu hxv, pivot_adj_u G huv.symm hxv hxu]
          · rw [pivot_adj_of_ne G huv hxu hxv hyu hyv,
              pivot_adj_of_ne G huv.symm hxv hxu hyv hyu]
            tauto

/-- Pivoting is an involution for any pair of vertices `u, v`:
$(G \star u \star v \star u) \star u \star v \star u = G$. -/
theorem pivot_involutive {V : Type*} (G : SimpleGraph V) (u v : V) :
    pivot (pivot G u v) u v = G := by
  simp only [pivot, localComp_involutive]

/-! ### Proposition 4.4 (`prop:hlocal-comp`, `eq:hlocal-comp`): Hyper-Local Complementation -/

/-- Helper: product of `(if ∀ s ∈ G_j, x s = true then a_j else 1)` over `j : Fin n`. -/
theorem prod_list_hbox_weight {w : ℕ} {α : Type*} (l : List α)
    (lbl : α → ℂ) (legs : α → List (Fin w)) (assign : BitString w) :
    ((l.map fun a ↦ ZHNode.hBox (lbl a) (legs a)).map fun v ↦ v.weight assign).prod =
      (l.map fun a ↦ if ∀ u ∈ legs a, assign u = true then lbl a else 1).prod := by
  simp [List.map_map, Function.comp_def, ZHNode.weight_hBox]

/-- Left-hand side ZH-diagram of hyper-local complementation (Proposition 4.4, `eq:hlocal-comp`):
`k` boundary spiders, one internal central spider $y_0$ carrying a $\frac{\pi}{2}$ phase H-box,
and `n` unlabeled H-boxes connecting $y_0$ to the boundary spider groups `groups j`. -/
@[expose] noncomputable def hlocalCompLHS (k n : ℕ) (groups : Fin n → Finset (Fin k)) :
    ZHDiagram k 0 where
  numWires := k + 1
  inWire := Fin.castSucc
  outWire := Fin.elim0
  nodes :=
    ZHNode.hBox (Complex.exp (Complex.I * (Real.pi / 2))) [Fin.last k] ::
    (List.finRange n).map fun j ↦
      ZHNode.hBox (-1) (Fin.last k :: (groups j).toList.map Fin.castSucc)

/-- Ordered pairs `(j, j')` in `Fin n × Fin n` with `j < j'`. -/
@[expose] def strictPairs (n : ℕ) : List (Fin n × Fin n) :=
  ((List.finRange n).flatMap fun j ↦ (List.finRange n).map fun j' ↦ (j, j')).filter
    fun p ↦ decide (p.1 < p.2)

/-- Right-hand side ZH-diagram of hyper-local complementation (Proposition 4.4, `eq:hlocal-comp`):
scalar $\sqrt{2} e^{i\pi/4}$, one $-\frac{\pi}{2}$ H-box on each group `groups j`, and one
unlabeled H-box on `groups j ∪ groups j'` for every pair `j < j'`. -/
@[expose] noncomputable def hlocalCompRHS (k n : ℕ) (groups : Fin n → Finset (Fin k)) :
    ZHDiagram k 0 where
  numWires := k
  inWire := id
  outWire := Fin.elim0
  nodes :=
    ZHNode.hBox (((Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.pi / 4))) [] ::
    ((List.finRange n).map fun j ↦
      ZHNode.hBox (Complex.exp (Complex.I * (-(Real.pi / 2)))) (groups j).toList) ++
    ((strictPairs n).map fun p ↦
      ZHNode.hBox (-1) (groups p.1 ∪ groups p.2).toList)

/-- Core algebraic identity behind hyper-local complementation (`main.tex:780-815`):
for any `n` Booleans `m : Fin n → Bool`,
$$1 + i \prod_{j=1}^n (-1)^{m_j}
= (1 + i) \left(\prod_{j=1}^n (-i)^{m_j}\right) \left(\prod_{j < j'} (-1)^{m_j m_{j'}}\right).$$ -/
theorem hlocal_comp_core_identity {n : ℕ} (m : Fin n → Bool) :
    1 + Complex.I * (∏ j : Fin n, negOneBit (m j)) =
      (1 + Complex.I) * (∏ j : Fin n, powBit (-Complex.I) (m j)) *
        (∏ j : Fin n, ∏ j' ∈ Finset.univ.filter (fun j' : Fin n ↦ j < j'),
          negOneBit (m j && m j')) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hL : (∏ j : Fin (n + 1), negOneBit (m j)) =
        negOneBit (m 0) * ∏ j : Fin n, negOneBit (m j.succ) := Fin.prod_univ_succ _
    have hR1 : (∏ j : Fin (n + 1), powBit (-Complex.I) (m j)) =
        powBit (-Complex.I) (m 0) * ∏ j : Fin n, powBit (-Complex.I) (m j.succ) :=
      Fin.prod_univ_succ _
    have hR2 :
        (∏ j : Fin (n + 1), ∏ j' ∈ Finset.univ.filter (fun j' : Fin (n + 1) ↦ j < j'),
          negOneBit (m j && m j')) =
        (∏ j : Fin n, negOneBit (m 0 && m j.succ)) *
        (∏ j : Fin n, ∏ j' ∈ Finset.univ.filter (fun j' : Fin n ↦ j < j'),
          negOneBit (m j.succ && m j'.succ)) := by
      rw [Fin.prod_univ_succ]
      congr 1
      · symm
        refine Finset.prod_nbij (fun j : Fin n ↦ j.succ) ?_ ?_ ?_ ?_
        · intro j _
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, Fin.succ_pos j⟩
        · intro j₁ _ j₂ _ h; exact Fin.succ_injective _ h
        · intro j' hj'
          rw [Finset.mem_coe, Finset.mem_filter] at hj'
          exact ⟨j'.pred (ne_of_gt hj'.2), Finset.mem_coe.mpr (Finset.mem_univ _),
            Fin.succ_pred _ _⟩
        · intro j _; rfl
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        symm
        refine Finset.prod_nbij (fun j' : Fin n ↦ j'.succ) ?_ ?_ ?_ ?_
        · intro j' hj'
          rw [Finset.mem_filter] at hj' ⊢
          exact ⟨Finset.mem_univ _, Fin.succ_lt_succ_iff.mpr hj'.2⟩
        · intro a _ b _ h; exact Fin.succ_injective _ h
        · intro j' hj'
          rw [Finset.mem_coe, Finset.mem_filter] at hj'
          have hne : j' ≠ 0 := by
            intro h0; subst h0; exact (Fin.not_lt_zero j.succ) hj'.2
          refine ⟨j'.pred hne, ?_, Fin.succ_pred _ _⟩
          rw [Finset.mem_coe, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [← Fin.succ_lt_succ_iff, Fin.succ_pred]
          exact hj'.2
        · intro _ _; rfl
    rw [hL, hR1, hR2]
    set P := ∏ j : Fin n, negOneBit (m j.succ)
    set Q1 := ∏ j : Fin n, powBit (-Complex.I) (m j.succ)
    set Q2 := ∏ j : Fin n, ∏ j' ∈ Finset.univ.filter (fun j' : Fin n ↦ j < j'),
      negOneBit (m j.succ && m j'.succ)
    have hih : 1 + Complex.I * P = (1 + Complex.I) * Q1 * Q2 := ih (fun j ↦ m j.succ)
    have hPsq : P * P = 1 := by
      have : P = negOneBit (BoolPoly.boolXorFin fun j ↦ m j.succ) := prod_negOneBit_fin _
      rw [this, negOneBit_and_mul_self]
    cases hm0 : m 0 with
    | false =>
      simp only [negOneBit_false, one_mul, powBit_false, Bool.false_and, Finset.prod_const_one]
      exact hih
    | true =>
      simp only [negOneBit_true, powBit_true, Bool.true_and]
      have hfactor :
          (1 + Complex.I) * (-Complex.I * Q1) * (P * Q2) =
            ((1 + Complex.I) * Q1 * Q2) * (-Complex.I * P) := by ring
      rw [hfactor, ← hih]
      have hcalc : (1 + Complex.I * P) * (-Complex.I * P) =
          -Complex.I * P - (Complex.I ^ 2) * (P * P) := by ring
      rw [hcalc, Complex.I_sq, hPsq]
      ring

private theorem strictPairs_prod {n : ℕ} (f : Fin n → Fin n → ℂ) :
    ((strictPairs n).map fun p ↦ f p.1 p.2).prod =
      ∏ j : Fin n, ∏ j' ∈ Finset.univ.filter (fun j' : Fin n ↦ j < j'), f j j' := by
  classical
  have h1 : ∀ l : List (Fin n),
      (((l.flatMap fun j ↦ (List.finRange n).map fun j' ↦ (j, j')).filter
          fun p ↦ decide (p.1 < p.2)).map fun p ↦ f p.1 p.2).prod =
      (l.map fun j ↦ (((List.finRange n).filter fun j' ↦ decide (j < j')).map
          fun j' ↦ f j j').prod).prod := by
    intro l
    induction l with
    | nil => simp
    | cons j t ih =>
      simp only [List.flatMap_cons, List.filter_append, List.map_append, List.prod_append, ih,
        List.map_cons, List.prod_cons]
      congr 1
      rw [List.filter_map, List.map_map]
      rfl
  rw [strictPairs, h1, prod_map_finRange]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hnodup : ((List.finRange n).filter fun j' ↦ decide (j < j')).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.prod_toFinset _ hnodup]
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext j'
  simp

/-- Proposition 4.4 (`prop:hlocal-comp`, `eq:hlocal-comp`, `main.tex:780-788`):
the hyper-local complementation rule holds in the ZH-calculus for every `k, n : ℕ` and every
family of `n` boundary spider groups `groups : Fin n → Finset (Fin k)`. -/
theorem prop_hlocal_comp (k n : ℕ) (groups : Fin n → Finset (Fin k)) :
    (hlocalCompLHS k n groups).eval = (hlocalCompRHS k n groups).eval := by
  classical
  ext y x
  dsimp only [hlocalCompLHS, hlocalCompRHS]
  rw [ZHDiagram.eval_apply, ZHDiagram.eval_apply]
  -- Evaluate the LHS by splitting `BitString (k + 1)` into `(x, y0)`.
  let heqEquiv : BitString (k + 1) ≃ BitString k × Bool :=
    { toFun := fun f ↦ (Fin.init f, f (Fin.last k))
      invFun := fun p ↦ Fin.snoc (α := fun _ ↦ Bool) p.1 p.2
      left_inv := fun f ↦ Fin.snoc_init_self f
      right_inv := fun ⟨g, c⟩ ↦
        Prod.ext (funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ Bool) c g i)
          (Fin.snoc_last (α := fun _ ↦ Bool) c g) }
  rw [← Equiv.sum_comp heqEquiv.symm, Fintype.sum_prod_type]
  have hcondL : ∀ (g : BitString k) (y0 : Bool),
      ((∀ i : Fin k, Fin.snoc (α := fun _ ↦ Bool) g y0 i.castSucc = x i) ∧
       (∀ j : Fin 0, Fin.snoc (α := fun _ ↦ Bool) g y0 (Fin.elim0 j) = y j)) ↔ g = x := by
    intro g y0
    simp only [Fin.snoc_castSucc, IsEmpty.forall_iff, and_true, funext_iff]
  have hcondR : ∀ g : BitString k,
      ((∀ i : Fin k, g i = x i) ∧ (∀ j : Fin 0, g (Fin.elim0 j) = y j)) ↔ g = x := by
    intro g; simp [funext_iff]
  simp only [heqEquiv, Equiv.coe_fn_symm_mk, id_eq]
  simp_rw [hcondL, hcondR]
  rw [Finset.sum_ite_eq' Finset.univ x]
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm]
  have hsumL :
      (∑ y0 : Bool, ∑ g : BitString k,
        if g = x then
          ((ZHNode.hBox (Complex.exp (Complex.I * (Real.pi / 2))) [Fin.last k] ::
            (List.finRange n).map fun j ↦
              ZHNode.hBox (-1) (Fin.last k :: (groups j).toList.map Fin.castSucc)).map
            fun v ↦ v.weight (Fin.snoc (α := fun _ ↦ Bool) g y0)).prod
        else 0) =
      1 + Complex.I * ∏ j : Fin n, negOneBit (monomialBool (groups j) x) := by
    have hcollapse : ∀ y0 : Bool,
        (∑ g : BitString k,
          if g = x then
            ((ZHNode.hBox (Complex.exp (Complex.I * (Real.pi / 2))) [Fin.last k] ::
              (List.finRange n).map fun j ↦
                ZHNode.hBox (-1) (Fin.last k :: (groups j).toList.map Fin.castSucc)).map
              fun v ↦ v.weight (Fin.snoc (α := fun _ ↦ Bool) g y0)).prod
          else 0) =
        ((ZHNode.hBox (Complex.exp (Complex.I * (Real.pi / 2))) [Fin.last k] ::
          (List.finRange n).map fun j ↦
            ZHNode.hBox (-1) (Fin.last k :: (groups j).toList.map Fin.castSucc)).map
          fun v ↦ v.weight (Fin.snoc (α := fun _ ↦ Bool) x y0)).prod := fun y0 ↦ by simp
    simp_rw [hcollapse, Fintype.sum_bool, List.map_cons, List.prod_cons, prod_list_hbox_weight]
    have hI : Complex.exp (Complex.I * (Real.pi / 2 : ℂ)) = Complex.I := by
      rw [mul_comm]; exact Complex.exp_pi_div_two_mul_I
    have hw_f : (ZHNode.hBox (Complex.exp (Complex.I * (Real.pi / 2))) [Fin.last k]).weight
        (Fin.snoc (α := fun _ ↦ Bool) x false) = 1 := by simp [ZHNode.weight_hBox]
    have hw_t : (ZHNode.hBox (Complex.exp (Complex.I * (Real.pi / 2))) [Fin.last k]).weight
        (Fin.snoc (α := fun _ ↦ Bool) x true) = Complex.I := by
      simp [ZHNode.weight_hBox, hI]
    have hpf : ((List.finRange n).map fun j ↦
        if ∀ u ∈ Fin.last k :: (groups j).toList.map Fin.castSucc,
          Fin.snoc (α := fun _ ↦ Bool) x false u = true then (-1 : ℂ) else 1).prod = 1 := by
      refine List.prod_eq_one fun c hc ↦ ?_
      rcases List.mem_map.mp hc with ⟨j, _, rfl⟩
      simp
    have hpt : ((List.finRange n).map fun j ↦
        if ∀ u ∈ Fin.last k :: (groups j).toList.map Fin.castSucc,
          Fin.snoc (α := fun _ ↦ Bool) x true u = true then (-1 : ℂ) else 1).prod =
        ∏ j : Fin n, negOneBit (monomialBool (groups j) x) := by
      rw [prod_map_finRange]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hiff : (∀ u ∈ Fin.last k :: (groups j).toList.map Fin.castSucc,
          Fin.snoc (α := fun _ ↦ Bool) x true u = true) ↔ monomialBool (groups j) x = true := by
        simp [monomialBool_eq_true_iff]
      rw [if_congr hiff rfl rfl]
      cases monomialBool (groups j) x <;> simp
    rw [hw_f, hw_t, hpf, hpt]
    ring
  rw [hsumL]
  -- Evaluate the RHS.
  simp only [List.map_cons, List.prod_cons, List.map_append, List.prod_append,
    prod_list_hbox_weight]
  have hscalar :
      (ZHNode.hBox
        (((Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.pi / 4))) []).weight x =
        1 + Complex.I := by
    simp only [ZHNode.weight_hBox, List.not_mem_nil, IsEmpty.forall_iff, implies_true, ↓reduceIte]
    have h1 : Complex.exp (Complex.I * (Real.pi / 4 : ℂ)) = phaseExp (1 / 8 : ℝ) := by
      rw [phaseExp_eq_exp]; congr 1; push_cast; ring
    rw [h1]
    exact sqrt_two_mul_phaseExp_eighth
  have hnegI : Complex.exp (Complex.I * (-(Real.pi / 2 : ℂ))) = -Complex.I := by
    rw [mul_neg, mul_comm, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have hR1 :
      ((List.finRange n).map fun j ↦
        if ∀ u ∈ (groups j).toList, x u = true then
          Complex.exp (Complex.I * (-(Real.pi / 2 : ℂ))) else 1).prod =
      ∏ j : Fin n, powBit (-Complex.I) (monomialBool (groups j) x) := by
    rw [prod_map_finRange]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hnegI]
    have hiff : (∀ u ∈ (groups j).toList, x u = true) ↔ monomialBool (groups j) x = true := by
      simp [monomialBool_eq_true_iff]
    rw [if_congr hiff rfl rfl]
    cases monomialBool (groups j) x <;> simp
  have hR2 :
      ((strictPairs n).map fun p ↦
        if ∀ u ∈ (groups p.1 ∪ groups p.2).toList, x u = true then (-1 : ℂ) else 1).prod =
      ∏ j : Fin n, ∏ j' ∈ Finset.univ.filter (fun j' : Fin n ↦ j < j'),
        negOneBit (monomialBool (groups j) x && monomialBool (groups j') x) := by
    rw [strictPairs_prod (fun j j' ↦
      if ∀ u ∈ (groups j ∪ groups j').toList, x u = true then (-1 : ℂ) else 1)]
    refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun j' _ ↦ ?_
    have hiff : (∀ u ∈ (groups j ∪ groups j').toList, x u = true) ↔
        (monomialBool (groups j) x && monomialBool (groups j') x) = true := by
      simp [monomialBool_eq_true_iff, or_imp, forall_and]
    rw [if_congr hiff rfl rfl]
    cases monomialBool (groups j) x && monomialBool (groups j') x <;> simp
  rw [hscalar, hR1, hR2]
  exact hlocal_comp_core_identity (fun j ↦ monomialBool (groups j) x)

/-- Equation `eq:local-comp` (`main.tex:774`): simple-graph local complementation in ZH notation,
obtained as the singleton-group specialization of Proposition 4.4 (`prop:hlocal-comp`). -/
theorem eq_local_comp (k n : ℕ) (neighbors : Fin n → Fin k) :
    (hlocalCompLHS k n (fun j ↦ {neighbors j})).eval =
      (hlocalCompRHS k n (fun j ↦ {neighbors j})).eval :=
  prop_hlocal_comp k n (fun j ↦ {neighbors j})

/-- Section 4.1 correspondence (`main.tex:798-815`): the integer remainder of degree `≥ 3`
terms in $-\frac14 \overline{Q}$ drops out of $e^{2\pi i (-\frac14 \overline{Q})}$, matching
the RHS of `[ω]` identically to `hlocalCompRHS`. -/
theorem hlocal_comp_corresponds_omega {k n : ℕ} (groups : Fin n → Finset (Fin k))
    (x : BitString k) :
    ((Real.sqrt 2 : ℝ) : ℂ) *
      phaseExp ((1 / 8 : ℝ) -
        (1 / 4 : ℝ) * (BoolPoly.bigXor (fun j ↦ BoolPoly.ofMonomial (groups j))).evalLiftReal x) =
      (hlocalCompRHS k n groups).eval Fin.elim0 x := by
  have hL :
      ((Real.sqrt 2 : ℝ) : ℂ) *
        phaseExp ((1 / 8 : ℝ) -
          (1 / 4 : ℝ) * (BoolPoly.bigXor (fun j ↦ BoolPoly.ofMonomial (groups j))).evalLiftReal x) =
      (hlocalCompLHS k n groups).eval Fin.elim0 x := by
    rw [BoolPoly.eval_lift_real, BoolPoly.evalBool_bigXor]
    have hf : (fun j ↦ (BoolPoly.ofMonomial (groups j)).evalBool x) =
        fun j ↦ monomialBool (groups j) x := by
      funext j; exact BoolPoly.evalBool_ofMonomial (groups j) x
    rw [hf]
    rw [prop_hlocal_comp]
    have hRHS_eval : (hlocalCompRHS k n groups).eval Fin.elim0 x =
        1 + Complex.I * ∏ j : Fin n, negOneBit (monomialBool (groups j) x) := by
      rw [← prop_hlocal_comp]
      classical
      dsimp only [hlocalCompLHS]
      rw [ZHDiagram.eval_apply]
      let heqEquiv : BitString (k + 1) ≃ BitString k × Bool :=
        { toFun := fun f ↦ (Fin.init f, f (Fin.last k))
          invFun := fun p ↦ Fin.snoc (α := fun _ ↦ Bool) p.1 p.2
          left_inv := fun f ↦ Fin.snoc_init_self f
          right_inv := fun ⟨g, c⟩ ↦
            Prod.ext (funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ Bool) c g i)
              (Fin.snoc_last (α := fun _ ↦ Bool) c g) }
      rw [← Equiv.sum_comp heqEquiv.symm, Fintype.sum_prod_type, Finset.sum_comm]
      have hcond : ∀ (g : BitString k) (y0 : Bool),
          ((∀ i : Fin k, Fin.snoc (α := fun _ ↦ Bool) g y0 i.castSucc = x i) ∧
           (∀ j : Fin 0, Fin.snoc (α := fun _ ↦ Bool) g y0 (Fin.elim0 j) = Fin.elim0 j)) ↔
          g = x := by
        intro g y0; simp only [Fin.snoc_castSucc, IsEmpty.forall_iff, and_true, funext_iff]
      simp only [heqEquiv, Equiv.coe_fn_symm_mk]
      simp_rw [hcond]
      have hcoll : ∀ y0 : Bool,
          (∑ g : BitString k, if g = x then
            ((ZHNode.hBox (Complex.exp (Complex.I * (Real.pi / 2))) [Fin.last k] ::
              (List.finRange n).map fun j ↦
                ZHNode.hBox (-1) (Fin.last k :: (groups j).toList.map Fin.castSucc)).map
              fun v ↦ v.weight (Fin.snoc (α := fun _ ↦ Bool) g y0)).prod else 0) =
          ((ZHNode.hBox (Complex.exp (Complex.I * (Real.pi / 2))) [Fin.last k] ::
            (List.finRange n).map fun j ↦
              ZHNode.hBox (-1) (Fin.last k :: (groups j).toList.map Fin.castSucc)).map
            fun v ↦ v.weight (Fin.snoc (α := fun _ ↦ Bool) x y0)).prod := fun y0 ↦ by simp
      simp_rw [hcoll, Fintype.sum_bool, List.map_cons, List.prod_cons, prod_list_hbox_weight]
      have hI : Complex.exp (Complex.I * (Real.pi / 2 : ℂ)) = Complex.I := by
        rw [mul_comm]; exact Complex.exp_pi_div_two_mul_I
      have hw_f : (ZHNode.hBox (Complex.exp (Complex.I * (Real.pi / 2))) [Fin.last k]).weight
          (Fin.snoc (α := fun _ ↦ Bool) x false) = 1 := by simp [ZHNode.weight_hBox]
      have hw_t : (ZHNode.hBox (Complex.exp (Complex.I * (Real.pi / 2))) [Fin.last k]).weight
          (Fin.snoc (α := fun _ ↦ Bool) x true) = Complex.I := by simp [ZHNode.weight_hBox, hI]
      have hpf : ((List.finRange n).map fun j ↦
          if ∀ u ∈ Fin.last k :: (groups j).toList.map Fin.castSucc,
            Fin.snoc (α := fun _ ↦ Bool) x false u = true then (-1 : ℂ) else 1).prod = 1 := by
        refine List.prod_eq_one fun c hc ↦ ?_
        rcases List.mem_map.mp hc with ⟨j, _, rfl⟩; simp
      have hpt : ((List.finRange n).map fun j ↦
          if ∀ u ∈ Fin.last k :: (groups j).toList.map Fin.castSucc,
            Fin.snoc (α := fun _ ↦ Bool) x true u = true then (-1 : ℂ) else 1).prod =
          ∏ j : Fin n, negOneBit (monomialBool (groups j) x) := by
        rw [prod_map_finRange]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hiff : (∀ u ∈ Fin.last k :: (groups j).toList.map Fin.castSucc,
            Fin.snoc (α := fun _ ↦ Bool) x true u = true) ↔ monomialBool (groups j) x = true := by
          simp [monomialBool_eq_true_iff]
        rw [if_congr hiff rfl rfl]
        cases monomialBool (groups j) x <;> simp
      rw [hw_f, hw_t, hpf, hpt]; ring
    rw [hRHS_eval, prod_negOneBit_fin, sub_eq_add_neg,
      show -(1 / 4 * bitToReal (BoolPoly.boolXorFin fun j ↦ monomialBool (groups j) x)) =
        -(1 / 4 : ℝ) * bitToReal (BoolPoly.boolXorFin fun j ↦ monomialBool (groups j) x) by ring,
      phaseExp_add, ← mul_assoc, sqrt_two_mul_phaseExp_eighth]
    cases BoolPoly.boolXorFin fun j ↦ monomialBool (groups j) x with
    | false => simp [phaseExp_zero]
    | true =>
      simp only [bitToReal_true, mul_one, negOneBit_true]
      have hnegI : phaseExp (-(1 / 4 : ℝ)) = -Complex.I := by
        rw [phaseExp_eq_exp]
        have h1 : 2 * (Real.pi : ℂ) * Complex.I * ((-(1 / 4 : ℝ) : ℝ) : ℂ) =
            -((Real.pi / 2 : ℂ) * Complex.I) := by push_cast; ring
        rw [h1, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
      rw [hnegI]
      ring_nf
      rw [Complex.I_sq]
      ring
  rw [hL, prop_hlocal_comp]

/-! ### Propositions 4.9 & 4.10 (`prop:pivot`, `prop:hyper-pivot` / (RHP)) -/

/-- Left-hand side ZH-diagram of the regular hyper-pivot rule (RHP)
(Proposition 4.10, `eq:regular-hyper-pivot`, `main.tex:928-933`):
two internal Z-spiders $y_0, y_1$ connected by an unlabeled H-box $(-1)$, `n` left unlabeled
H-boxes connecting $y_0$ to `leftGroups i`, and `m` right unlabeled H-boxes connecting $y_1$
to `rightGroups j`. -/
@[expose] noncomputable def rhpLHS (k n m : ℕ) (leftGroups : Fin n → Finset (Fin k))
    (rightGroups : Fin m → Finset (Fin k)) : ZHDiagram k 0 where
  numWires := k + 2
  inWire := Fin.castAdd 2
  outWire := Fin.elim0
  nodes :=
    ZHNode.hBox (-1) [⟨k, by omega⟩, ⟨k + 1, by omega⟩] ::
    ((List.finRange n).map fun i ↦
      ZHNode.hBox (-1) (⟨k, by omega⟩ :: (leftGroups i).toList.map (Fin.castAdd 2))) ++
    ((List.finRange m).map fun j ↦
      ZHNode.hBox (-1) (⟨k + 1, by omega⟩ :: (rightGroups j).toList.map (Fin.castAdd 2)))

/-- Right-hand side ZH-diagram of the regular hyper-pivot rule (RHP):
scalar `2` and `n × m` unlabeled H-boxes connecting `leftGroups i ∪ rightGroups j`. -/
@[expose] noncomputable def rhpRHS (k n m : ℕ) (leftGroups : Fin n → Finset (Fin k))
    (rightGroups : Fin m → Finset (Fin k)) : ZHDiagram k 0 where
  numWires := k
  inWire := id
  outWire := Fin.elim0
  nodes :=
    ZHNode.hBox 2 [] ::
    ((List.finRange n).flatMap fun i ↦
      (List.finRange m).map fun j ↦
        ZHNode.hBox (-1) (leftGroups i ∪ rightGroups j).toList)

private theorem prod_flatMap_finRange {n m : ℕ} (f : Fin n → Fin m → ℂ) :
    (((List.finRange n).flatMap fun i ↦ (List.finRange m).map fun j ↦ f i j).prod) =
      ∏ i : Fin n, ∏ j : Fin m, f i j := by
  have h1 : ∀ l : List (Fin n),
      ((l.flatMap fun i ↦ (List.finRange m).map fun j ↦ f i j).prod) =
      (l.map fun i ↦ ∏ j : Fin m, f i j).prod := by
    intro l
    induction l with
    | nil => simp
    | cons i t ih =>
      simp only [List.flatMap_cons, List.prod_append, ih, List.map_cons, List.prod_cons,
        prod_map_finRange]
  rw [h1, prod_map_finRange]

/-- Proposition 4.10 (`prop:hyper-pivot`, `eq:regular-hyper-pivot` (RHP), `main.tex:928-935`):
the regular hyper-pivot rule holds in the ZH-calculus for all `n, m : ℕ` and arbitrary boundary
spider groups `leftGroups` and `rightGroups`. -/
theorem prop_hyper_pivot (k n m : ℕ) (leftGroups : Fin n → Finset (Fin k))
    (rightGroups : Fin m → Finset (Fin k)) :
    (rhpLHS k n m leftGroups rightGroups).eval =
      (rhpRHS k n m leftGroups rightGroups).eval := by
  classical
  ext y x
  dsimp only [rhpLHS, rhpRHS]
  rw [ZHDiagram.eval_apply, ZHDiagram.eval_apply]
  -- Split `BitString (k + 2)` into `(g : BitString k) × (y0 : Bool) × (y1 : Bool)`.
  let eqv : BitString (k + 2) ≃ BitString k × (Bool × Bool) :=
    { toFun := fun a ↦ (fun i ↦ a (Fin.castAdd 2 i), (a ⟨k, by omega⟩, a ⟨k + 1, by omega⟩))
      invFun := fun p ↦ fun w ↦
        if h1 : w.val < k then p.1 ⟨w.val, h1⟩
        else if w.val = k then p.2.1
        else p.2.2
      left_inv := fun a ↦ by
        funext w
        dsimp only
        by_cases h1 : w.val < k
        · simp only [h1, ↓reduceDIte, Fin.castAdd_mk, Fin.eta]
        · simp only [h1, ↓reduceDIte]
          by_cases h2 : w.val = k
          · simp only [h2, ↓reduceIte]
            congr 1; ext; exact h2.symm
          · simp only [h2, ↓reduceIte]
            congr 1; ext; dsimp; omega
      right_inv := fun ⟨g, ⟨b0, b1⟩⟩ ↦ by
        ext i
        · simp [i.isLt]
        · simp
        · simp }
  rw [← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type]
  have hcondL : ∀ (g : BitString k) (b : Bool × Bool),
      ((∀ i : Fin k, eqv.symm (g, b) (Fin.castAdd 2 i) = x i) ∧
       (∀ j : Fin 0, eqv.symm (g, b) (Fin.elim0 j) = y j)) ↔ g = x := by
    intro g b
    simp [eqv, funext_iff]
  have hcondR : ∀ g : BitString k,
      ((∀ i : Fin k, g i = x i) ∧ (∀ j : Fin 0, g (Fin.elim0 j) = y j)) ↔ g = x := by
    intro g; simp [funext_iff]
  simp only [id_eq]
  simp_rw [hcondL, hcondR]
  rw [Finset.sum_ite_eq' Finset.univ x]
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm]
  have hcoll : ∀ b : Bool × Bool,
      (∑ g : BitString k,
        if g = x then
          ((ZHNode.hBox (-1) [⟨k, by omega⟩, ⟨k + 1, by omega⟩] ::
            ((List.finRange n).map fun i ↦
              ZHNode.hBox (-1) (⟨k, by omega⟩ :: (leftGroups i).toList.map (Fin.castAdd 2))) ++
            ((List.finRange m).map fun j ↦
              ZHNode.hBox (-1)
                (⟨k + 1, by omega⟩ :: (rightGroups j).toList.map (Fin.castAdd 2)))).map
            fun v ↦ v.weight (eqv.symm (g, b))).prod
        else 0) =
      negOneBit (b.1 && b.2) *
      (∏ i : Fin n, negOneBit (b.1 && monomialBool (leftGroups i) x)) *
      (∏ j : Fin m, negOneBit (b.2 && monomialBool (rightGroups j) x)) := by
    intro ⟨y0, y1⟩
    rw [Finset.sum_ite_eq' Finset.univ x]
    simp only [Finset.mem_univ, ↓reduceIte, List.map_cons, List.prod_cons, List.map_append,
      List.prod_append, prod_list_hbox_weight, prod_map_finRange]
    congr 1
    · congr 1
      · simp only [ZHNode.weight_hBox, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, eqv, Equiv.coe_fn_symm_mk, lt_self_iff_false, ↓reduceDIte,
          Nat.add_eq_left, one_ne_zero, ↓reduceIte]
        cases y0 <;> cases y1 <;> simp
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hiff : (∀ u ∈ ⟨k, by omega⟩ :: (leftGroups i).toList.map (Fin.castAdd 2),
            eqv.symm (x, (y0, y1)) u = true) ↔
            (y0 && monomialBool (leftGroups i) x) = true := by
          simp [eqv, monomialBool_eq_true_iff]
        rw [if_congr hiff rfl rfl]
        cases y0 && monomialBool (leftGroups i) x <;> simp
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hiff : (∀ u ∈ ⟨k + 1, by omega⟩ :: (rightGroups j).toList.map (Fin.castAdd 2),
          eqv.symm (x, (y0, y1)) u = true) ↔
          (y1 && monomialBool (rightGroups j) x) = true := by
        simp [eqv, monomialBool_eq_true_iff]
      rw [if_congr hiff rfl rfl]
      cases y1 && monomialBool (rightGroups j) x <;> simp
  simp_rw [hcoll, Fintype.sum_prod_type]
  -- Simplify LHS sum using `prod_negOneBit_and_fin`.
  set qL := BoolPoly.boolXorFin fun i ↦ monomialBool (leftGroups i) x
  set qR := BoolPoly.boolXorFin fun j ↦ monomialBool (rightGroups j) x
  have hLHS :
      (∑ y0 : Bool, ∑ y1 : Bool,
        negOneBit (y0 && y1) *
        (∏ i : Fin n, negOneBit (y0 && monomialBool (leftGroups i) x)) *
        (∏ j : Fin m, negOneBit (y1 && monomialBool (rightGroups j) x))) =
      2 * negOneBit (qL && qR) := by
    have hpL : ∀ y0 : Bool,
        (∏ i : Fin n, negOneBit (y0 && monomialBool (leftGroups i) x)) = negOneBit (qL && y0) := by
      intro y0
      have h1 : (∏ i : Fin n, negOneBit (y0 && monomialBool (leftGroups i) x)) =
          ∏ i : Fin n, negOneBit (monomialBool (leftGroups i) x && y0) := by
        refine Finset.prod_congr rfl fun i _ ↦ by rw [Bool.and_comm]
      rw [h1]
      exact prod_negOneBit_and_fin (fun i ↦ monomialBool (leftGroups i) x) y0
    have hpR : ∀ y1 : Bool,
        (∏ j : Fin m, negOneBit (y1 && monomialBool (rightGroups j) x)) = negOneBit (qR && y1) := by
      intro y1
      have h1 : (∏ j : Fin m, negOneBit (y1 && monomialBool (rightGroups j) x)) =
          ∏ j : Fin m, negOneBit (monomialBool (rightGroups j) x && y1) := by
        refine Finset.prod_congr rfl fun j _ ↦ by rw [Bool.and_comm]
      rw [h1]
      exact prod_negOneBit_and_fin (fun j ↦ monomialBool (rightGroups j) x) y1
    simp_rw [hpL, hpR, Fintype.sum_bool]
    cases qL <;> cases qR <;> norm_num
  rw [hLHS]
  -- Evaluate the RHS.
  rw [List.map_cons, List.prod_cons]
  have hsc : (ZHNode.hBox 2 []).weight x = 2 := by simp [ZHNode.weight_hBox]
  rw [hsc]
  congr 1
  have hmap_flat :
      (((List.finRange n).flatMap fun i ↦
          (List.finRange m).map fun j ↦
            ZHNode.hBox (-1) (leftGroups i ∪ rightGroups j).toList).map fun v ↦ v.weight x).prod =
      ∏ i : Fin n, ∏ j : Fin m,
        negOneBit (monomialBool (leftGroups i) x && monomialBool (rightGroups j) x) := by
    rw [List.map_flatMap]
    have hfm :
        (((List.finRange n).flatMap fun i ↦
          ((List.finRange m).map fun j ↦
            ZHNode.hBox (-1) (leftGroups i ∪ rightGroups j).toList).map fun v ↦ v.weight x).prod) =
        (((List.finRange n).flatMap fun i ↦
          (List.finRange m).map fun j ↦
            negOneBit (monomialBool (leftGroups i) x && monomialBool (rightGroups j) x)).prod) := by
      congr 1
      refine List.flatMap_congr fun i _ ↦ ?_
      rw [List.map_map]
      refine List.map_congr_left fun j _ ↦ ?_
      simp only [Function.comp_apply, ZHNode.weight_hBox]
      have hiff : (∀ u ∈ (leftGroups i ∪ rightGroups j).toList, x u = true) ↔
          (monomialBool (leftGroups i) x && monomialBool (rightGroups j) x) = true := by
        simp [monomialBool_eq_true_iff, or_imp, forall_and]
      rw [if_congr hiff rfl rfl]
      cases monomialBool (leftGroups i) x && monomialBool (rightGroups j) x <;> simp
    rw [hfm, prod_flatMap_finRange]
  rw [hmap_flat]
  have hRprod :
      (∏ i : Fin n, ∏ j : Fin m,
        negOneBit (monomialBool (leftGroups i) x && monomialBool (rightGroups j) x)) =
      negOneBit (qL && qR) := by
    have hinner : ∀ i : Fin n,
        (∏ j : Fin m,
          negOneBit (monomialBool (leftGroups i) x && monomialBool (rightGroups j) x)) =
        negOneBit (qR && monomialBool (leftGroups i) x) := by
      intro i
      have h1 : (∏ j : Fin m,
          negOneBit (monomialBool (leftGroups i) x && monomialBool (rightGroups j) x)) =
          ∏ j : Fin m,
            negOneBit (monomialBool (rightGroups j) x && monomialBool (leftGroups i) x) :=
        Finset.prod_congr rfl fun j _ ↦ by rw [Bool.and_comm]
      rw [h1]
      exact prod_negOneBit_and_fin (fun j ↦ monomialBool (rightGroups j) x)
        (monomialBool (leftGroups i) x)
    simp_rw [hinner]
    have h2 : (∏ i : Fin n, negOneBit (qR && monomialBool (leftGroups i) x)) =
        ∏ i : Fin n, negOneBit (monomialBool (leftGroups i) x && qR) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [Bool.and_comm]
    rw [h2]
    exact prod_negOneBit_and_fin (fun i ↦ monomialBool (leftGroups i) x) qR
  exact hRprod.symm

/-- Proposition 4.9 (`prop:pivot`, `main.tex:919-922`): the pivoting rule in the ZH-calculus for
all `n, m : ℕ`, obtained as the singleton-group specialization of Proposition 4.10. -/
theorem prop_pivot (k n m : ℕ) (leftVerts : Fin n → Fin k) (rightVerts : Fin m → Fin k) :
    (rhpLHS k n m (fun i ↦ {leftVerts i}) (fun j ↦ {rightVerts j})).eval =
      (rhpRHS k n m (fun i ↦ {leftVerts i}) (fun j ↦ {rightVerts j})).eval :=
  prop_hyper_pivot k n m (fun i ↦ {leftVerts i}) (fun j ↦ {rightVerts j})

/-- Self-loop removal (`main.tex:924`): an unlabeled 2-legged H-box connected twice to the same
spider reduces to a 1-legged unlabeled H-box (phase $\pi$) on that spider (via Lemma 2.5). -/
theorem self_loop_removal :
    ({ numWires := 1, inWire := fun _ ↦ 0, outWire := fun _ ↦ 0,
       nodes := [.hBox (-1) [0, 0]] } : ZHDiagram 1 1).eval =
    ({ numWires := 1, inWire := fun _ ↦ 0, outWire := fun _ ↦ 0,
       nodes := [.hBox (-1) [0]] } : ZHDiagram 1 1).eval := by
  ext y x
  simp only [ZHDiagram.eval_apply, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, ZHNode.weight_hBox, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, and_self]

/-! ### Remark (`main.tex:949-951`): Deriving `(HS1)`, `(BA1)`, and `(BA2)` from `(RHP)` -/

/-- Remark (`main.tex:949-951`): unlabeled `(HS1)` is the `n = 1, m = 1` instance of `(RHP)`. -/
theorem rhp_derives_HS1_unlabeled (a b : ℕ) :
    (rhpLHS (a + b) 1 1
      (fun _ ↦ Finset.univ.image (Fin.castAdd b))
      (fun _ ↦ Finset.univ.image (Fin.natAdd a))).eval =
    (rhpRHS (a + b) 1 1
      (fun _ ↦ Finset.univ.image (Fin.castAdd b))
      (fun _ ↦ Finset.univ.image (Fin.natAdd a))).eval :=
  prop_hyper_pivot (a + b) 1 1 _ _

/-- Remark (`main.tex:949-951`): `(BA1)` follows from `(RHP)` after expanding the grey spider
via `(XS)` and applying `(ZS1)`/`(HS2)`. -/
theorem rhp_derives_BA1 (m n : ℕ) (y : BitString n) (x : BitString m) :
    (zSpiderMatrix 1 n * xSpiderMatrix m 1) y x =
      (1 / 2 : ℂ) * ∑ z : Bool,
        (if ∀ j : Fin n, y j = z then (1 : ℂ) else 0) *
        (∑ w : Bool, negOneBit (z && w) * ∏ i : Fin m, negOneBit (x i && w)) := by
  rw [ZHDiagram.zh_rule_BA1]
  have hinner : ∀ z : Bool,
      (∑ w : Bool, negOneBit (z && w) * ∏ i : Fin m, negOneBit (x i && w)) =
        if z = BoolPoly.boolXorFin x then 2 else 0 := by
    intro z
    have hp : ∀ w : Bool, (∏ i : Fin m, negOneBit (x i && w)) =
        negOneBit (BoolPoly.boolXorFin x && w) := fun w ↦ prod_negOneBit_and_fin x w
    simp_rw [hp, Fintype.sum_bool]
    cases z <;> cases BoolPoly.boolXorFin x <;> norm_num
  simp_rw [hinner, Fintype.sum_bool]
  cases h : BoolPoly.boolXorFin x with
  | false =>
    simp only [↓reduceIte, Bool.true_eq_false, mul_zero, zero_add]
    by_cases hy : ∀ j : Fin n, y j = false
    · simp [hy]
    · simp only [iff_false_intro hy, ↓reduceIte, zero_mul, mul_zero]
      push Not at hy
      rcases hy with ⟨j, hj⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by cases hyj : y j <;> simp_all)
  | true =>
    simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
    by_cases hy : ∀ j : Fin n, y j = true
    · simp [hy]
    · simp only [iff_false_intro hy, ↓reduceIte, zero_mul, mul_zero]
      push Not at hy
      rcases hy with ⟨j, hj⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by cases hyj : y j <;> simp_all)

/-- Remark (`main.tex:949-951`): `(BA2)` follows directly from `(RHP)` with `m` singleton left
groups and `1` right group of size `n` (scaled by `1 / 2` from `(XS)`). -/
theorem rhp_derives_BA2 (m n : ℕ) (y : BitString n) (x : BitString m) :
    (hBoxMatrix 1 n (-1) * xSpiderMatrix m 1) y x =
      (1 / 2 : ℂ) *
        (rhpLHS (m + n) m 1
          (fun i ↦ {Fin.castAdd n i}) (fun _ ↦ Finset.univ.image (Fin.natAdd m))).eval
          Fin.elim0 (Fin.addCases x y) := by
  rw [ZHDiagram.zh_rule_BA2, prop_hyper_pivot]
  dsimp only [rhpRHS]
  rw [ZHDiagram.eval_apply]
  let xy : BitString (m + n) := Fin.addCases x y
  have hcond : ∀ g : BitString (m + n),
      ((∀ i : Fin (m + n), g i = xy i) ∧
       (∀ j : Fin 0, g (Fin.elim0 j) = Fin.elim0 j)) ↔ g = xy := by
    intro g; simp [funext_iff]
  simp only [id_eq]
  change _ = (1 / 2 : ℂ) * ∑ g : BitString (m + n),
    if (∀ i : Fin (m + n), g i = xy i) ∧ (∀ j : Fin 0, g (Fin.elim0 j) = Fin.elim0 j) then
      (((ZHNode.hBox 2 [] ::
        ((List.finRange m).flatMap fun i ↦
          (List.finRange 1).map fun _ ↦
            ZHNode.hBox (-1)
              (({Fin.castAdd n i} : Finset (Fin (m + n))) ∪
                Finset.univ.image (Fin.natAdd m)).toList)).map
        fun v ↦ v.weight g).prod)
    else 0
  simp_rw [hcond]
  rw [Finset.sum_eq_single xy
    (fun g _ hg ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hg) (by simp)]
  simp only [↓reduceIte, List.map_cons, List.prod_cons, ZHNode.weight_hBox,
    List.not_mem_nil, IsEmpty.forall_iff, implies_true]
  rw [← mul_assoc]
  have hhalf : (1 / 2 : ℂ) * 2 = 1 := by norm_num
  rw [hhalf, one_mul, List.map_flatMap]
  have hprod :
      (((List.finRange m).flatMap fun i ↦
        ((List.finRange 1).map fun _ ↦
          ZHNode.hBox (-1)
            (({Fin.castAdd n i} : Finset (Fin (m + n))) ∪
              Finset.univ.image (Fin.natAdd m)).toList).map
        fun v ↦ v.weight xy).prod) =
      ∏ i : Fin m, if x i = true ∧ ∀ j : Fin n, y j = true then (-1 : ℂ) else 1 := by
    have hsimp :
        (((List.finRange m).flatMap fun i ↦
          ((List.finRange 1).map fun _ ↦
            ZHNode.hBox (-1)
              (({Fin.castAdd n i} : Finset (Fin (m + n))) ∪
                Finset.univ.image (Fin.natAdd m)).toList).map
          fun v ↦ v.weight xy)) =
        (List.finRange m).map fun i ↦
          if x i = true ∧ ∀ j : Fin n, y j = true then (-1 : ℂ) else 1 := by
      have hfm : ∀ l : List (Fin m),
          (l.flatMap fun i ↦
            ((List.finRange 1).map fun _ ↦
              ZHNode.hBox (-1)
                (({Fin.castAdd n i} : Finset (Fin (m + n))) ∪
                  Finset.univ.image (Fin.natAdd m)).toList).map
            fun v ↦ v.weight xy) =
          l.map fun i ↦ if x i = true ∧ ∀ j : Fin n, y j = true then (-1 : ℂ) else 1 := by
        intro l
        induction l with
        | nil => simp
        | cons i t ih =>
          rw [List.flatMap_cons, List.map_cons, ih]
          simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
            List.cons_append, List.nil_append, ZHNode.weight_hBox]
          congr 1
          have hiff :
              (∀ u ∈ (({Fin.castAdd n i} : Finset (Fin (m + n))) ∪
                  Finset.univ.image (Fin.natAdd m)).toList,
                xy u = true) ↔
              x i = true ∧ ∀ j : Fin n, y j = true := by
            simp only [xy, Finset.mem_toList, Finset.mem_union, Finset.mem_singleton,
              Finset.mem_image, Finset.mem_univ, true_and, or_imp, forall_and, forall_eq,
              Fin.addCases_left, forall_exists_index, forall_apply_eq_imp_iff, Fin.addCases_right]
          rw [if_congr hiff rfl rfl]
      exact hfm (List.finRange m)
    rw [hsimp, prod_map_finRange]
  exact hprod.symm

end Papers.arxiv_2003_13564
