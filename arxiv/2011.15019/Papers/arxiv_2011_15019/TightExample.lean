module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesús García Díaz, "A 3-2/b(G)-approximation
   algorithm for the graph burning problem", arXiv:2011.15019v1,
   https://arxiv.org/abs/2011.15019v1. Original paper copyright (c) 2020 the author, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2011_15019.Complexity
import Mathlib.Tactic.FinCases

/-!
# Tight Example for the BGP Algorithm (Section 3.2, Figures 4–6, Table 1, Equation (8))

This module formalizes Section 3.2 (`Tight example`, `main.tex` L351–417) of `arXiv:2011.15019v1`
(*A $3-2/b(G)$-approximation algorithm for the graph burning problem*):

- **Connected-component lower bound (`le_burningNumber_of_pairwise_not_reachable`,
  `natCard_connectedComponent_le_burningNumber`)**: the burning number of any finite simple graph
  is at least its number of connected components (Section 3.2, L353).
- **Exact 14-vertex tight example graph (`tightGraph : SimpleGraph (Fin 14)`, Figure 4 `fig:3`)**:
  reconstructed uniquely from Table 1 (`tab:1`, L384–414) and Figures 5–6 (`fig:4`–`fig:5`),
  consisting of a 10-vertex tree rooted at `C` (`2`), a 3-vertex path `K–L–M` (`10–11–12`), and an
  isolated vertex `N` (`13`).
- **Exact burning number (`burningNumber_tightGraph`)**: `b(tightGraph) = 3`, achieved by the
  optimal sequence `s^* = (C, L, N)` (Figure 5, `fig:4`).
- **Tight BGP execution (`isBgpOutput_tightGraph_worst`, `tight_example_approximation_factor`)**:
  the sequence `s = (N, K, A, E, I, G, J)` (Figure 6, `fig:5`, Table 1 `tab:1`) is a valid BGP
  output of length `7 = 3 * 3 - 2` (Equation (8) `eq:8`), proving the `3 - 2 / b(G)` factor is
  tight.
- **Initial-vertex sensitivity and BGP+ improvement (`isBgpOutput_tightGraph_optimal`,
  `bgpPlusExec_tightGraph_optimal`)**: starting BGP from `C` yields an optimal length-`3` burning
  sequence, confirming Section 3.2 (L416).
-/

public section

open Cslib.Algorithms.Lean.KCenter

namespace Papers.arxiv_2011_15019

/-! ### Connected-Component Lower Bound on Burning Number -/

section ComponentLowerBound

variable {V : Type*} [Fintype V]

/-- If `m` vertices `f 0, …, f (m - 1)` lie in pairwise distinct connected components of `G`, then
`m ≤ G.burningNumber` (Section 3.2, L353). -/
theorem le_burningNumber_of_pairwise_not_reachable {G : SimpleGraph V} {m : ℕ} (f : Fin m → V)
    (hsep : ∀ i j : Fin m, i ≠ j → ¬ G.Reachable (f i) (f j)) :
    m ≤ G.burningNumber := by
  obtain ⟨s, hs⟩ := G.exists_isBurningSeq_burningNumber
  have hex : ∀ i : Fin m, ∃ t : Fin G.burningNumber, G.Reachable (s t) (f i) := by
    intro i
    obtain ⟨t, ht⟩ := SimpleGraph.isBurningSeq_iff.mp hs (f i)
    exact ⟨t, SimpleGraph.edist_ne_top_iff_reachable.mp
      (ne_top_of_le_ne_top (ENat.natCast_ne_top _) ht)⟩
  choose g hg using hex
  have hginj : Function.Injective g := by
    intro i j hij
    by_contra hne
    exact hsep i j hne ((hg i).symm.trans (hij ▸ hg j))
  have hcard := Fintype.card_le_of_injective g hginj
  simpa only [Fintype.card_fin] using hcard

/-- The burning number of any finite simple graph is at least the number of its connected
components (Section 3.2, L353). -/
theorem natCard_connectedComponent_le_burningNumber (G : SimpleGraph V) :
    Nat.card G.ConnectedComponent ≤ G.burningNumber := by
  obtain ⟨s, hs⟩ := G.exists_isBurningSeq_burningNumber
  have hsurj :
      Function.Surjective (fun t : Fin G.burningNumber ↦ G.connectedComponentMk (s t)) := by
    intro c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h v =>
      obtain ⟨t, ht⟩ := SimpleGraph.isBurningSeq_iff.mp hs v
      have hreach : G.Reachable (s t) v :=
        SimpleGraph.edist_ne_top_iff_reachable.mp
          (ne_top_of_le_ne_top (ENat.natCast_ne_top _) ht)
      exact ⟨t, SimpleGraph.ConnectedComponent.sound hreach⟩
  have hle := Nat.card_le_card_of_surjective _ hsurj
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using hle

end ComponentLowerBound

/-! ### Exact 14-Vertex Tight Example Graph (`tightGraph`, Figure 4 / Table 1) -/

section TightGraphDef

/-- Boolean adjacency predicate of the 14-vertex tight example graph (`A=0, B=1, C=2, D=3, E=4,
F=5, G=6, H=7, I=8, J=9, K=10, L=11, M=12, N=13`, Figure 4 `fig:3` and Table 1 `tab:1`). -/
@[expose] def tightAdjBool (u v : Fin 14) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && b == 1) ||
  (a == 1 && b == 2) ||
  (a == 2 && b == 3) ||
  (a == 3 && b == 4) ||
  (a == 2 && b == 5) ||
  (a == 5 && b == 6) ||
  (a == 2 && b == 7) ||
  (a == 7 && b == 8) ||
  (a == 7 && b == 9) ||
  (a == 10 && b == 11) ||
  (a == 11 && b == 12)

/-- The 14-vertex tight example graph `G` from Section 3.2 (Figure 4 `fig:3`, Table 1 `tab:1`):
Component 1 is a 10-vertex tree rooted at `C = 2` with branches `2-1-0`, `2-3-4`, `2-5-6`, and
`2-7-{8, 9}`; Component 2 is the 3-vertex path `10-11-12` (`K-L-M`); Component 3 is the isolated
vertex `13` (`N`). -/
@[expose] def tightGraph : SimpleGraph (Fin 14) where
  Adj u v := tightAdjBool u v = true
  symm := ⟨fun u v h ↦ by revert u v h; decide⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

/-- Computable adjacency decidability for `tightGraph`. -/
instance instDecidableRelTightGraphAdj : DecidableRel tightGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (tightAdjBool u v = true))

private def tightDepth : Fin 14 → ℕ
  | ⟨2, _⟩ => 0
  | ⟨1, _⟩ | ⟨3, _⟩ | ⟨5, _⟩ | ⟨7, _⟩ => 1
  | _ => 2

private def tightBranch : Fin 14 → ℕ
  | ⟨0, _⟩ | ⟨1, _⟩ => 0
  | ⟨3, _⟩ | ⟨4, _⟩ => 1
  | ⟨5, _⟩ | ⟨6, _⟩ => 2
  | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => 3
  | _ => 4

/-- Closed-form distance table `tightDistOpt u v : Option ℕ` for `tightGraph` (`none` encodes
`∞` between distinct connected components). -/
private def tightDistOpt (u v : Fin 14) : Option ℕ :=
  if u = v then some 0
  else if u.val < 10 ∧ v.val < 10 then
    if u.val = 2 ∨ v.val = 2 then some (tightDepth u + tightDepth v)
    else if tightBranch u = tightBranch v then
      if tightDepth u = tightDepth v then some 2 else some 1
    else some (tightDepth u + tightDepth v)
  else if 10 ≤ u.val ∧ u.val ≤ 12 ∧ 10 ≤ v.val ∧ v.val ≤ 12 then
    some (Int.natAbs ((u.val : ℤ) - (v.val : ℤ)))
  else none

/-- Extended-natural distance table for `tightGraph`. -/
def tightDist (u v : Fin 14) : ℕ∞ :=
  match tightDistOpt u v with
  | some d => (d : ℕ∞)
  | none => ⊤

private lemma edist_eq_of_one_step {V : Type*} (G : SimpleGraph V) (δ : V → V → ℕ∞)
    (h0 : ∀ u, δ u u = 0)
    (heq0 : ∀ u v, δ u v = 0 → u = v)
    (hlip : ∀ u v z, G.Adj u v → δ u z ≤ 1 + δ v z)
    (hstep : ∀ u v (k : ℕ), δ u v = ((k + 1 : ℕ) : ℕ∞) → ∃ w, G.Adj u w ∧ δ w v = (k : ℕ∞))
    (u v : V) :
    G.edist u v = δ u v := by
  refine le_antisymm ?_ ?_
  · cases hδ : δ u v with
    | top => exact le_top
    | coe k =>
      induction k generalizing u with
      | zero =>
        have huv : u = v := heq0 u v hδ
        subst huv
        simp
      | succ k ih =>
        obtain ⟨w, hadj, hw⟩ := hstep u v k hδ
        calc
          G.edist u v ≤ G.edist u w + G.edist w v := G.edist_triangle
          _ ≤ 1 + (k : ℕ∞) :=
            add_le_add (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le (ih w hw)
          _ = ((k + 1 : ℕ) : ℕ∞) := by push_cast; rw [add_comm]
  · rw [G.edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨w, rfl⟩
    induction w with
    | nil => simp [h0]
    | @cons a b c hadj w' ih =>
      calc
        δ a c ≤ 1 + δ b c := hlip a b c hadj
        _ ≤ 1 + (w'.length : ℕ∞) := add_le_add le_rfl ih
        _ = ((w'.length + 1 : ℕ) : ℕ∞) := by push_cast; rw [add_comm]

private def optAddOne : Option ℕ → Option ℕ
  | some d => some (d + 1)
  | none => none

private def optLe : Option ℕ → Option ℕ → Bool
  | some a, some b => decide (a ≤ b)
  | some _, none => true
  | none, some _ => false
  | none, none => true

private lemma optLe_iff_tightDist_le (x y : Option ℕ) :
    optLe x y = true ↔
      (match x with | some d => (d : ℕ∞) | none => ⊤) ≤
        (match y with | some d => (d : ℕ∞) | none => ⊤) := by
  cases x <;> cases y <;> simp [optLe]

private lemma tightDist_eq_add_one (x : Option ℕ) :
    (match optAddOne x with | some d => (d : ℕ∞) | none => ⊤) =
      1 + (match x with | some d => (d : ℕ∞) | none => ⊤) := by
  cases x with
  | none => simp [optAddOne]
  | some d =>
    simp only [optAddOne]
    push_cast
    rw [add_comm]

private lemma tightDistOpt_diag : ∀ u : Fin 14, tightDistOpt u u = some 0 := by decide

private lemma tightDistOpt_eq_zero : ∀ u v : Fin 14, tightDistOpt u v = some 0 → u = v := by
  decide

private lemma tightDistOpt_lip_one (z : Fin 14) :
    ∀ u v : Fin 14, tightAdjBool u v = true →
      optLe (tightDistOpt u z) (optAddOne (tightDistOpt v z)) = true := by
  fin_cases z <;> decide

private def tightStepCheck (u v : Fin 14) : Bool :=
  match tightDistOpt u v with
  | some (k + 1) => (List.finRange 14).any fun w ↦ tightAdjBool u w && (tightDistOpt w v == some k)
  | _ => true

private lemma tightStepCheck_true : ∀ u v : Fin 14, tightStepCheck u v = true := by decide

private lemma tightDistOpt_step :
    ∀ u v : Fin 14, ∀ d : ℕ, tightDistOpt u v = some (d + 1) →
      ∃ w : Fin 14, tightAdjBool u w = true ∧ tightDistOpt w v = some d := by
  intro u v d hd
  have h := tightStepCheck_true u v
  unfold tightStepCheck at h
  rw [hd] at h
  obtain ⟨w, -, hw⟩ := List.any_eq_true.mp h
  rw [Bool.and_eq_true, beq_iff_eq] at hw
  exact ⟨w, hw.1, hw.2⟩

/-- Exact extended-distance evaluation on `tightGraph`: `tightGraph.edist = tightDist`. -/
theorem tightGraph_edist_eq (u v : Fin 14) : tightGraph.edist u v = tightDist u v := by
  refine edist_eq_of_one_step tightGraph tightDist ?_ ?_ ?_ ?_ u v
  · intro x
    simp [tightDist, tightDistOpt_diag x]
  · intro x y hxy
    unfold tightDist at hxy
    cases hopt : tightDistOpt x y with
    | none => simp [hopt] at hxy
    | some d =>
      simp only [hopt] at hxy
      have hd0 : d = 0 := Nat.cast_injective hxy
      exact tightDistOpt_eq_zero x y (hd0 ▸ hopt)
  · intro x y z hadj
    have hle := tightDistOpt_lip_one z x y hadj
    rw [optLe_iff_tightDist_le, tightDist_eq_add_one] at hle
    exact hle
  · intro x y k hxy
    unfold tightDist at hxy
    cases hopt : tightDistOpt x y with
    | none =>
      rw [hopt] at hxy
      exact absurd hxy.symm (ENat.natCast_ne_top (k + 1))
    | some d =>
      simp only [hopt] at hxy
      have hdk : d = k + 1 := Nat.cast_injective hxy
      obtain ⟨w, hadj, hw⟩ := tightDistOpt_step x y k (hdk ▸ hopt)
      exact ⟨w, hadj, by simp [tightDist, hw]⟩

end TightGraphDef

/-! ### Burning Number and Tight BGP Execution (Figures 5–6, Table 1, Equation (8)) -/

section TightResults

/-- Figure 5 (`fig:4`): `s^* = (C, L, N)` (`![2, 11, 13]`) is a burning sequence of length `3` for
`tightGraph`. -/
theorem isBurningSeq_tightGraph_optimal :
    tightGraph.IsBurningSeq 3 ![2, 11, 13] := by
  rw [SimpleGraph.isBurningSeq_iff]
  intro y
  have h : ∃ i : Fin 3,
      tightDist ((![2, 11, 13] : Fin 3 → Fin 14) i) y ≤ ((3 - 1 - i.val : ℕ) : ℕ∞) := by
    revert y
    decide
  obtain ⟨i, hi⟩ := h
  exact ⟨i, by rwa [tightGraph_edist_eq]⟩

/-- Section 3.2 (L353): `tightGraph` has exact burning number `b(tightGraph) = 3`. -/
theorem burningNumber_tightGraph : tightGraph.burningNumber = 3 := by
  refine le_antisymm
    (tightGraph.burningNumber_le_of_isBurningSeq isBurningSeq_tightGraph_optimal) ?_
  refine le_burningNumber_of_pairwise_not_reachable (![2, 11, 13] : Fin 3 → Fin 14) ?_
  intro i j hij hreach
  have hne_top : tightGraph.edist ((![2, 11, 13] : Fin 3 → Fin 14) i)
      ((![2, 11, 13] : Fin 3 → Fin 14) j) ≠ ⊤ :=
    SimpleGraph.edist_ne_top_iff_reachable.mpr hreach
  rw [tightGraph_edist_eq] at hne_top
  have htop : ∀ a b : Fin 3, a ≠ b →
      tightDist ((![2, 11, 13] : Fin 3 → Fin 14) a) ((![2, 11, 13] : Fin 3 → Fin 14) b) = ⊤ := by
    decide
  exact hne_top (htop i j hij)

/-- Worst-case BGP burning sequence `s = (N, K, A, E, I, G, J)` from Figure 6 (`fig:5`) and
Table 1 (`tab:1`). -/
def tightWorstSeq : List (Fin 14) :=
  [13, 10, 0, 4, 8, 6, 9]

/-- Optimal BGP burning sequence `s^* = (C, L, N)` obtained when starting BGP from `C = 2`. -/
def tightOptimalSeq : List (Fin 14) :=
  [2, 11, 13]

private lemma tightDist_centerDist_eq (S : Finset (Fin 14)) (v : Fin 14) :
    distToSet tightGraph S v = centerDist tightDist S v :=
  distToSet_congr_edist tightGraph tightGraph_edist_eq S v

private lemma tightGraph_isFarthestFirst_step {L : List (Fin 14)} {x : Fin 14}
    (hL : IsFarthestFirstTraversal tightGraph L)
    (hmax : ∀ y : Fin 14, centerDist tightDist L.toFinset y ≤ centerDist tightDist L.toFinset x) :
    IsFarthestFirstTraversal tightGraph (L ++ [x]) := by
  refine hL.snoc x fun y ↦ ?_
  rw [tightDist_centerDist_eq, tightDist_centerDist_eq]
  exact hmax y

/-- Figure 6 (`fig:5`), Table 1 (`tab:1`), and Equation (8) (`eq:8`):
`s = (N, K, A, E, I, G, J)` is a valid BGP execution (`IsBgpOutput`) on `tightGraph` of exact
length `7 = 3 * b(tightGraph) - 2`. -/
theorem isBgpOutput_tightGraph_worst : IsBgpOutput tightGraph tightWorstSeq := by
  have hff : IsFarthestFirstTraversal tightGraph tightWorstSeq := by
    have h0 : IsFarthestFirstTraversal tightGraph [] := isFarthestFirstTraversal_nil tightGraph
    have h1 : IsFarthestFirstTraversal tightGraph [13] :=
      tightGraph_isFarthestFirst_step h0 (by decide)
    have h2 : IsFarthestFirstTraversal tightGraph [13, 10] :=
      tightGraph_isFarthestFirst_step h1 (by decide)
    have h3 : IsFarthestFirstTraversal tightGraph [13, 10, 0] :=
      tightGraph_isFarthestFirst_step h2 (by decide)
    have h4 : IsFarthestFirstTraversal tightGraph [13, 10, 0, 4] :=
      tightGraph_isFarthestFirst_step h3 (by decide)
    have h5 : IsFarthestFirstTraversal tightGraph [13, 10, 0, 4, 8] :=
      tightGraph_isFarthestFirst_step h4 (by decide)
    have h6 : IsFarthestFirstTraversal tightGraph [13, 10, 0, 4, 8, 6] :=
      tightGraph_isFarthestFirst_step h5 (by decide)
    exact tightGraph_isFarthestFirst_step h6 (by decide)
  have hburn : tightGraph.IsBurningSeq tightWorstSeq.length tightWorstSeq.get := by
    rw [SimpleGraph.isBurningSeq_iff]
    intro y
    have h : ∃ i : Fin tightWorstSeq.length,
        tightDist (tightWorstSeq.get i) y ≤ ((tightWorstSeq.length - 1 - i.val : ℕ) : ℕ∞) := by
      revert y
      decide
    obtain ⟨i, hi⟩ := h
    exact ⟨i, by rwa [tightGraph_edist_eq]⟩
  have hmin : ∀ m : ℕ, 0 < m → m < tightWorstSeq.length →
      ¬ tightGraph.IsBurningSeq (tightWorstSeq.take m).length (tightWorstSeq.take m).get := by
    intro m hm hlt hbm
    have hJ := SimpleGraph.isBurningSeq_iff.mp hbm (9 : Fin 14)
    obtain ⟨i, hi⟩ := hJ
    rw [tightGraph_edist_eq] at hi
    have hbad : ∀ m : Fin 7, 0 < m.val →
        ∀ i : Fin (tightWorstSeq.take m.val).length,
          ¬ tightDist ((tightWorstSeq.take m.val).get i) 9 ≤
            (((tightWorstSeq.take m.val).length - 1 - i.val : ℕ) : ℕ∞) := by
      decide
    exact hbad ⟨m, hlt⟩ hm i hi
  exact isBgpOutput_iff.mpr ⟨by decide, hff, hburn, hmin⟩

/-- **Tightness of the `3 - 2 / b(G)` bound (Section 3.2, Equation (8) `eq:8`)**: `tightGraph` has
burning number `3` and admits a valid BGP execution of exact length `7 = 3 * 3 - 2`, attaining the
upper bound `3 - 2 / b(G)` with equality. -/
theorem tight_example_approximation_factor :
    tightGraph.burningNumber = 3 ∧
      IsBgpOutput tightGraph tightWorstSeq ∧
      tightWorstSeq.length = 3 * tightGraph.burningNumber - 2 ∧
      (tightWorstSeq.length : ℝ) / (tightGraph.burningNumber : ℝ) =
        3 - 2 / (tightGraph.burningNumber : ℝ) := by
  refine ⟨burningNumber_tightGraph, isBgpOutput_tightGraph_worst, ?_, ?_⟩
  · rw [burningNumber_tightGraph]
    rfl
  · rw [show tightWorstSeq.length = 3 * tightGraph.burningNumber - 2 by
      rw [burningNumber_tightGraph]; rfl]
    exact eq_7_approx_factor tightGraph.one_le_burningNumber

/-- Section 3.2 (L416): starting BGP from `C = 2` on `tightGraph` produces the optimal length-`3`
burning sequence `(C, L, N)`. -/
theorem isBgpOutput_tightGraph_optimal : IsBgpOutput tightGraph tightOptimalSeq := by
  have hff : IsFarthestFirstTraversal tightGraph tightOptimalSeq := by
    have h0 : IsFarthestFirstTraversal tightGraph [] := isFarthestFirstTraversal_nil tightGraph
    have h1 : IsFarthestFirstTraversal tightGraph [2] :=
      tightGraph_isFarthestFirst_step h0 (by decide)
    have h2 : IsFarthestFirstTraversal tightGraph [2, 11] :=
      tightGraph_isFarthestFirst_step h1 (by decide)
    exact tightGraph_isFarthestFirst_step h2 (by decide)
  have hburn : tightGraph.IsBurningSeq tightOptimalSeq.length tightOptimalSeq.get := by
    rw [SimpleGraph.isBurningSeq_iff]
    intro y
    have h : ∃ i : Fin tightOptimalSeq.length,
        tightDist (tightOptimalSeq.get i) y ≤
          ((tightOptimalSeq.length - 1 - i.val : ℕ) : ℕ∞) := by
      revert y
      decide
    obtain ⟨i, hi⟩ := h
    exact ⟨i, by rwa [tightGraph_edist_eq]⟩
  have hmin : ∀ m : ℕ, 0 < m → m < tightOptimalSeq.length →
      ¬ tightGraph.IsBurningSeq (tightOptimalSeq.take m).length (tightOptimalSeq.take m).get := by
    intro m hm hlt hbm
    have hle := tightGraph.burningNumber_le_of_isBurningSeq hbm
    have hlen : (tightOptimalSeq.take m).length = m := List.length_take_of_le hlt.le
    rw [burningNumber_tightGraph, hlen] at hle
    have : tightOptimalSeq.length = 3 := rfl
    omega
  exact isBgpOutput_iff.mpr ⟨by decide, hff, hburn, hmin⟩

/-- Section 3.2 (L416): running `bgpPlusExec` on `tightGraph` with vertex ordering
`[2, 11, 13, …]` finds an optimal length-`3` burning sequence (strictly improving on the
worst-case BGP length `7`). -/
theorem bgpPlusExec_tightGraph_optimal :
    let P : List (Fin 14) := [2, 11, 13, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 12]
    (bgpPlusExec tightGraph P).length = tightGraph.burningNumber ∧
      (bgpPlusExec tightGraph P).length < tightWorstSeq.length := by
  let P : List (Fin 14) := [2, 11, 13, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 12]
  have hP : ∀ v : Fin 14, v ∈ P := by decide
  have hspec := bgpPlusExec_spec tightGraph hP
  have hge : tightGraph.burningNumber ≤ (bgpPlusExec tightGraph P).length :=
    tightGraph.burningNumber_le_of_isBurningSeq hspec.1.isBurningSeq
  have hC : (bgpExec tightGraph P 2).length = 3 := by
    have hed : tightGraph.edist = tightDist := funext fun u ↦ funext fun v ↦ tightGraph_edist_eq u v
    rw [bgpExec_eq_bgpLoop_edist tightGraph hP 2, hed, Fintype.card_fin]
    have hne1 : (bgpBurnInit (2 : Fin 14)).currBurned ≠ Finset.univ := by
      rw [bgpBurnInit_currBurned]
      decide
    have harg1 : P.argmax (centerDist tightDist ([2] : List (Fin 14)).toFinset) = some 11 := by
      decide
    rw [bgpLoop_succ_of_ne_univ tightGraph tightDist P 13 [2] hne1 harg1]
    have hst1 : bgpBurnStep tightGraph (bgpBurnInit 2) 11 = bgpBurnTrace tightGraph 2 [11] := by
      rw [show ([11] : List (Fin 14)) = [] ++ [11] from rfl,
        bgpBurnTrace_append_singleton, bgpBurnTrace_nil]
    have hne2 : (bgpBurnStep tightGraph (bgpBurnInit 2) 11).currBurned ≠ Finset.univ := by
      rw [hst1, (bgpBurnTrace_invariant tightGraph 2 [11]).2.2]
      intro huniv
      have h13 : (13 : Fin 14) ∈ tightGraph.burnedFinset [2, 11].length [2, 11].get :=
        huniv ▸ Finset.mem_univ 13
      obtain ⟨i, hi⟩ := SimpleGraph.mem_burnedFinset.mp h13
      rw [tightGraph_edist_eq] at hi
      have hbad : ∀ j : Fin [2, 11].length,
          ¬ tightDist ([2, 11].get j) 13 ≤ (([2, 11].length - 1 - j.val : ℕ) : ℕ∞) := by
        decide
      exact hbad i hi
    have harg2 : P.argmax (centerDist tightDist ([2, 11] : List (Fin 14)).toFinset) = some 13 := by
      decide
    change (bgpLoop tightGraph tightDist P 13 [2, 11] _).length = 3
    rw [bgpLoop_succ_of_ne_univ tightGraph tightDist P 12 [2, 11] hne2 harg2]
    have hst2 :
        bgpBurnStep tightGraph (bgpBurnStep tightGraph (bgpBurnInit 2) 11) 13 =
          bgpBurnTrace tightGraph 2 [11, 13] := by
      rw [hst1, show ([11, 13] : List (Fin 14)) = [11] ++ [13] from rfl,
        bgpBurnTrace_append_singleton]
    have heq3 :
        (bgpBurnStep tightGraph (bgpBurnStep tightGraph (bgpBurnInit 2) 11) 13).currBurned =
          Finset.univ := by
      rw [hst2, (bgpBurnTrace_invariant tightGraph 2 [11, 13]).2.2]
      exact (isBgpOutput_tightGraph_optimal.isBurningSeq)
    change (bgpLoop tightGraph tightDist P 12 [2, 11, 13] _).length = 3
    rw [bgpLoop_succ_of_eq_univ tightGraph tightDist P 11 [2, 11, 13] heq3]
    rfl
  have hle : (bgpPlusExec tightGraph P).length ≤ 3 := (hspec.2.1 2).trans hC.le
  have heq3 : (bgpPlusExec tightGraph P).length = 3 := by
    rw [burningNumber_tightGraph] at hge
    omega
  refine ⟨heq3.trans burningNumber_tightGraph.symm, ?_⟩
  rw [heq3]
  decide

/-- Joint non-vacuity witness for Theorems 1 and 2 and the `O(n^3)` complexity bounds on the
non-degenerate 14-vertex graph `tightGraph`. -/
theorem nonvacuity_main_theorems :
    ∃ (G : SimpleGraph (Fin 14)) (_ : DecidableRel G.Adj) (L₁ L₂ : List (Fin 14)),
      G.burningNumber = 3 ∧
        IsAlg1Output G G.burningNumber L₁ ∧
        IsBgpOutput G L₂ ∧
        L₁.length = 7 ∧
        L₂.length = 7 ∧
        alg1OpCount G ≤ 6 * (Fintype.card (Fin 14)) ^ 3 := by
  let P : List (Fin 14) := List.finRange 14
  have hP : ∀ v : Fin 14, v ∈ P := fun v ↦ List.mem_finRange v
  let L₁ := alg1Exec tightGraph P tightGraph.burningNumber 0 0
  have h1 := isAlg1Output_alg1Exec tightGraph hP tightGraph.one_le_burningNumber 0 0
  refine ⟨tightGraph, instDecidableRelTightGraphAdj, L₁, tightWorstSeq,
    burningNumber_tightGraph, h1, isBgpOutput_tightGraph_worst, ?_, rfl,
    alg1OpCount_le_cubic tightGraph⟩
  rw [h1.length_eq, burningNumber_tightGraph]

end TightResults

end Papers.arxiv_2011_15019
