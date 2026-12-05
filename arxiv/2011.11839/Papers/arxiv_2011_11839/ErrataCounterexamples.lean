module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Higgins, "Structural Equivalence
   in Graphs and Complete Skeletons", arXiv:2011.11839, https://arxiv.org/abs/2011.11839.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_11839.PrimeGraphSeries
public import Papers.arxiv_2011_11839.RankLow
public import Papers.arxiv_2011_11839.RankFiveSkeletons

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Counterexamples to Literal Compiled Discrepancies in `arXiv:2011.11839`

This module formalizes concrete counterexamples and universal refutations (strictly under standard
Lean axioms) for the four compiled statement discrepancies in Jonathan Higgins, *"Structural
Equivalence in Graphs and Complete Skeletons"* (`arXiv:2011.11839`):

1. **Theorem 3.1**: the prose statement writes "largest and
   second smallest" instead of "largest and second largest" (as defined right before the theorem).
   `erratum31Graph` ($K_5 + K_3 + K_2 + K_1$, class sizes `5, 3, 2, 1`) refutes the literal
   "second smallest" wording at `(p, q) = (5, 3)` (`not_thm31_second_smallest`).
2. **Theorem 3.4**: strict subgraph inclusion
   $\tilde{\Gamma}^{(i)} \subsetneq \tilde{\Gamma}^{(i-1)}$ holds for all $i \ge 2$, but at
   $i = 1$ even on prime-labeled finite graphs both vertex inclusion (`erratum34GraphA` on
   `{3, 5}`) and edge inclusion (`erratum34GraphB = K_3 + K_2` on `{2, 3, 5, 7, 11}`, where
   `{2, 3}` is an edge of $\tilde{\Gamma}^{(1)}$ absent from $\Gamma$) fail (`not_thm34_at_one`).
3. **Lemma 4.6**: the inequality is reversed as
   $|V(\Gamma)| - |V(S\Omega(\Gamma))| \ge k$ instead of $\le k$; `pathGraph 5` gives $5 - 5 = 0$
   with `-1`-eigenvalue multiplicity $1$ (`not_lemma46_literal`).
4. **Theorem 5.5 / Figure 7**: Figure 7 lists `15` of the `16`
   five-vertex complete skeleton structures, omitting `SimpleGraph.houseGraph` (`= (pathGraph 5)ᶜ`,
   `not_fig7_exhaustive`).
-/

@[expose] public section

namespace Papers.arxiv_2011_11839

open SimpleGraph PaperLib.SimpleGraph

/-! ### 1. Theorem 3.1: "Second Smallest" vs. "Second Largest" Class Size -/

section Theorem31Erratum

/-- Size of the second smallest structural equivalence class of a finite graph `G` (or `0` if
fewer than two classes exist). -/
noncomputable def secondSmallestClassSize {V : Type*} (G : SimpleGraph V) [Finite V] : ℕ :=
  ((classCardinalities G).reverse.drop 1).headD 0

/-- Definitional expansion of `secondSmallestClassSize`. -/
theorem secondSmallestClassSize_def {V : Type*} (G : SimpleGraph V) [Finite V] :
    secondSmallestClassSize G = ((classCardinalities G).reverse.drop 1).headD 0 := rfl

/-- Block index for `erratum31Graph` (`K_5 + K_3 + K_2 + K_1` on `Fin 11`). -/
def erratum31Block (v : Fin 11) : Fin 4 :=
  if v.val ≤ 4 then 0 else if v.val ≤ 7 then 1 else if v.val ≤ 9 then 2 else 3

/-- Disjoint union `K_5 + K_3 + K_2 + K_1` on `Fin 11`, having structural equivalence classes of
sizes `5, 3, 2, 1`. -/
def erratum31Graph : SimpleGraph (Fin 11) where
  Adj u v := u ≠ v ∧ erratum31Block u = erratum31Block v
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

/-- Decidability of adjacency in `erratum31Graph`. -/
instance instDecidableRelErratum31GraphAdj : DecidableRel erratum31Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ erratum31Block u = erratum31Block v))

private lemma erratum31Graph_adj_check :
    ∀ u v : Fin 11,
      (∀ w : Fin 11, w ≠ u → w ≠ v →
        (erratum31Graph.Adj u w ↔ erratum31Graph.Adj v w)) ↔
        erratum31Block u = erratum31Block v := by
  decide

/-- Two vertices of `erratum31Graph` are structurally equivalent iff they lie in the same block
of `erratum31Block`. -/
theorem erratum31Graph_structurallyEquiv_iff (u v : Fin 11) :
    StructurallyEquiv erratum31Graph u v ↔ erratum31Block u = erratum31Block v := by
  rw [structurallyEquiv_iff_forall_ne]
  exact erratum31Graph_adj_check u v

private def erratum31Rep : Fin 4 → Fin 11
  | 0 => 0
  | 1 => 5
  | 2 => 8
  | 3 => 10

private lemma erratum31Block_rep : ∀ i : Fin 4, erratum31Block (erratum31Rep i) = i := by
  decide

private def erratum31QuotientEquiv :
    Quotient (structuralEquivSetoid erratum31Graph) ≃ Fin 4 where
  toFun := Quotient.lift erratum31Block fun a b hab ↦
    (erratum31Graph_structurallyEquiv_iff a b).mp hab
  invFun i := Quotient.mk (structuralEquivSetoid erratum31Graph) (erratum31Rep i)
  left_inv q := Quotient.inductionOn q fun v ↦
    Quotient.sound ((erratum31Graph_structurallyEquiv_iff _ _).mpr
      (erratum31Block_rep (erratum31Block v)))
  right_inv i := erratum31Block_rep i

private lemma erratum31Graph_classCardinalities :
    classCardinalities erratum31Graph = [5, 3, 2, 1] := by
  classical
  have hsorted : ([5, 3, 2, 1] : List ℕ).Pairwise (· ≥ ·) := by decide
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1)
    (pairwise_classCardinalities erratum31Graph) hsorted ?_
  rw [← Multiset.coe_eq_coe]
  let instF := Fintype.ofFinite (Quotient (structuralEquivSetoid erratum31Graph))
  have hcoe : (classCardinalities erratum31Graph : Multiset ℕ) =
      (@Finset.univ (Quotient (structuralEquivSetoid erratum31Graph)) instF).val.map
        (fun C ↦ Nat.card (ClassSubtype erratum31Graph C)) :=
    Multiset.sort_eq _ _
  have huniv :
      (@Finset.univ (Quotient (structuralEquivSetoid erratum31Graph)) instF).val =
        (Finset.univ : Finset (Fin 4)).val.map erratum31QuotientEquiv.symm := by
    have hmap : Finset.univ.map erratum31QuotientEquiv.symm.toEmbedding =
        (@Finset.univ (Quotient (structuralEquivSetoid erratum31Graph)) instF) := by
      ext C
      simp only [Finset.mem_map, Finset.mem_univ, Equiv.coe_toEmbedding, true_and, iff_true]
      exact ⟨erratum31QuotientEquiv C, erratum31QuotientEquiv.symm_apply_apply C⟩
    rw [← hmap, Finset.map_val]
    rfl
  rw [hcoe, huniv, Multiset.map_map]
  have hcard : ∀ i : Fin 4,
      Nat.card (ClassSubtype erratum31Graph (erratum31QuotientEquiv.symm i)) =
        Fintype.card {v : Fin 11 // erratum31Block v = i} := fun i ↦ by
    change Nat.card {v : Fin 11 //
      Quotient.mk (structuralEquivSetoid erratum31Graph) v =
        Quotient.mk (structuralEquivSetoid erratum31Graph) (erratum31Rep i)} = _
    rw [← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun v ↦ ?_)
    rw [Quotient.eq]
    change StructurallyEquiv erratum31Graph v (erratum31Rep i) ↔ _
    rw [erratum31Graph_structurallyEquiv_iff, erratum31Block_rep]
  have hval : (fun i : Fin 4 ↦ Nat.card (ClassSubtype erratum31Graph
      (erratum31QuotientEquiv.symm i))) = ![5, 3, 2, 1] := by
    ext i
    rw [hcard i]
    fin_cases i <;> decide
  change (Finset.univ : Finset (Fin 4)).val.map (fun i ↦
    Nat.card (ClassSubtype erratum31Graph (erratum31QuotientEquiv.symm i))) = _
  rw [hval]
  decide

/-- Concrete refutation of Theorem 3.1's literal "second smallest" phrasing on
`erratum31Graph` ($K_5 + K_3 + K_2 + K_1$): `numEquivClasses = 4 ≥ 2`, `(5, 3)` is an edge of
`tildeGraph erratum31Graph`, yet `5 + 3 > 5 = largestClassSize` and
`3 > 2 = secondSmallestClassSize`. -/
theorem erratum31_counterexample :
    2 ≤ numEquivClasses erratum31Graph ∧
      largestClassSize erratum31Graph = 5 ∧
      secondLargestClassSize erratum31Graph = 3 ∧
      secondSmallestClassSize erratum31Graph = 2 ∧
      ∃ (hp : 5 ∈ Monoid.primeSpectrum (sepGroup erratum31Graph))
        (hq : 3 ∈ Monoid.primeSpectrum (sepGroup erratum31Graph)),
        (tildeGraph erratum31Graph).Adj ⟨5, hp⟩ ⟨3, hq⟩ ∧
          ¬ (5 + 3 ≤ largestClassSize erratum31Graph ∨
            (5 ≤ largestClassSize erratum31Graph ∧
              3 ≤ secondSmallestClassSize erratum31Graph)) := by
  have hcl := erratum31Graph_classCardinalities
  have hnum : numEquivClasses erratum31Graph = 4 := by
    rw [← length_classCardinalities, hcl]; rfl
  have hmax : largestClassSize erratum31Graph = 5 := by
    rw [largestClassSize_def, hcl]; rfl
  have h2max : secondLargestClassSize erratum31Graph = 3 := by
    rw [secondLargestClassSize_def, hcl]; rfl
  have h2min : secondSmallestClassSize erratum31Graph = 2 := by
    rw [secondSmallestClassSize_def, hcl]; rfl
  have hp5 : 5 ∈ Monoid.primeSpectrum (sepGroup erratum31Graph) :=
    (mem_primeSpectrum_sepGroup_iff erratum31Graph).mpr ⟨by decide, by omega⟩
  have hq3 : 3 ∈ Monoid.primeSpectrum (sepGroup erratum31Graph) :=
    (mem_primeSpectrum_sepGroup_iff erratum31Graph).mpr ⟨by decide, by omega⟩
  have hadj : (tildeGraph erratum31Graph).Adj ⟨5, hp5⟩ ⟨3, hq3⟩ := by
    refine (tildeGraph_adj_iff_of_lt erratum31Graph (by omega)
      (by change (3 : ℕ) < 5; omega)).mpr (Or.inr ?_)
    dsimp only
    omega
  exact ⟨by omega, hmax, h2max, h2min, hp5, hq3, hadj, by omega⟩

/-- Universal refutation of the literal "second smallest" statement of Theorem 3.1
(, `Structural_equivalence_paper.tex:318`). -/
theorem not_thm31_second_smallest :
    ¬ (∀ {V : Type} [Finite V] (G : SimpleGraph V), 2 ≤ numEquivClasses G →
      ∀ p q : Monoid.primeSpectrum (sepGroup G), (q : ℕ) < (p : ℕ) →
        ((tildeGraph G).Adj p q ↔
          (p : ℕ) + (q : ℕ) ≤ largestClassSize G ∨
            ((p : ℕ) ≤ largestClassSize G ∧ (q : ℕ) ≤ secondSmallestClassSize G))) := by
  intro h
  obtain ⟨h2, _, _, _, hp5, hq3, hadj, hnot⟩ := erratum31_counterexample
  exact hnot ((h erratum31Graph h2 ⟨5, hp5⟩ ⟨3, hq3⟩ (by change (3 : ℕ) < 5; omega)).mp hadj)

end Theorem31Erratum

/-! ### 2. Theorem 3.4 at `i = 1`: Failure of Subgraph Inclusion `tilde^{(1)} ⊂ Γ` -/

section Theorem34Erratum

/-- Prime vertex set `{3, 5}` on which `K_2` has `2 ∈ V(\tilde{Γ}) \ V(Γ)`. -/
def erratum34VertsA : Finset ℕ := {3, 5}

/-- Complete graph `K_2` on the prime vertex set `{3, 5}`. -/
def erratum34GraphA : SimpleGraph erratum34VertsA := ⊤

/-- Even on a nonempty prime-labeled finite graph `erratum34GraphA` (`{3, 5}`), `2` lies in
`sepPrimeSupport erratum34GraphA 1` yet `2 ∉ erratum34VertsA`. -/
theorem erratum34_vertex_not_subset_at_one :
    Nonempty erratum34VertsA ∧
      2 ∈ sepPrimeSupport erratum34GraphA 1 ∧
      2 ∉ erratum34VertsA := by
  have h2mem : (2 : ℕ) ∈ Monoid.primeSpectrum (sepGroup erratum34GraphA) := by
    rw [mem_primeSpectrum_sepGroup_iff]
    refine ⟨Nat.prime_two, ?_⟩
    have h1 : numEquivClasses erratum34GraphA = 1 := by
      have hsub : ∀ u v : erratum34VertsA,
          Quotient.mk (structuralEquivSetoid erratum34GraphA) u =
            Quotient.mk (structuralEquivSetoid erratum34GraphA) v := fun u v ↦
        Quotient.sound (structurallyEquiv_completeGraph _ u v)
      have hsubQ : Subsingleton (Quotient (structuralEquivSetoid erratum34GraphA)) :=
        ⟨fun a b ↦ Quotient.inductionOn₂ a b hsub⟩
      rw [numEquivClasses_def, Nat.card_eq_one_iff_exists]
      exact ⟨Quotient.mk _ ⟨3, by decide⟩, fun q ↦ Subsingleton.elim q _⟩
    have hsum := sum_classCardinalities erratum34GraphA
    have hlen := length_classCardinalities erratum34GraphA
    rw [h1] at hlen
    cases hl : classCardinalities erratum34GraphA with
    | nil => simp [hl] at hlen
    | cons a t =>
      cases t with
      | nil =>
        have hcard2 : Nat.card erratum34VertsA = 2 := by
          rw [Nat.card_eq_fintype_card, Fintype.card_coe]
          decide
        rw [hl, hcard2] at hsum
        simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
        rw [largestClassSize_def, hl, hsum]
        decide
      | cons _ _ => simp [hl] at hlen
  refine ⟨⟨⟨3, by decide⟩⟩, ?_, by decide⟩
  exact (mem_sepPrimeSupport_iff erratum34GraphA (i := 1) le_rfl).mpr h2mem

/-- Prime vertex set `{2, 3, 5, 7, 11}`. -/
def erratum34VertsB : Finset ℕ := {2, 3, 5, 7, 11}

/-- Boolean block selector for `erratum34GraphB` (`true` on `{2, 5, 7}`, `false` on `{3, 11}`). -/
def erratum34InFirstBlock (x : ℕ) : Bool :=
  x == 2 || x == 5 || x == 7

/-- Disjoint union `K_3 + K_2` on the prime vertex set `{2, 3, 5, 7, 11}`, with `K_3` on
`{2, 5, 7}` and `K_2` on `{3, 11}`. -/
def erratum34GraphB : SimpleGraph erratum34VertsB where
  Adj u v := u ≠ v ∧ erratum34InFirstBlock u.1 = erratum34InFirstBlock v.1
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

/-- Decidability of adjacency in `erratum34GraphB`. -/
instance instDecidableRelErratum34GraphBAdj : DecidableRel erratum34GraphB.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ erratum34InFirstBlock u.1 = erratum34InFirstBlock v.1))

private lemma erratum34GraphB_adj_check :
    ∀ u v : erratum34VertsB,
      (∀ w : erratum34VertsB, w ≠ u → w ≠ v →
        (erratum34GraphB.Adj u w ↔ erratum34GraphB.Adj v w)) ↔
        erratum34InFirstBlock u.1 = erratum34InFirstBlock v.1 := by
  decide

private lemma erratum34GraphB_structurallyEquiv_iff (u v : erratum34VertsB) :
    StructurallyEquiv erratum34GraphB u v ↔
      erratum34InFirstBlock u.1 = erratum34InFirstBlock v.1 := by
  rw [structurallyEquiv_iff_forall_ne]
  exact erratum34GraphB_adj_check u v

private def erratum34QuotientEquivB :
    Quotient (structuralEquivSetoid erratum34GraphB) ≃ Bool where
  toFun := Quotient.lift (fun v : erratum34VertsB ↦ erratum34InFirstBlock v.1) fun a b hab ↦
    (erratum34GraphB_structurallyEquiv_iff a b).mp hab
  invFun b := Quotient.mk (structuralEquivSetoid erratum34GraphB)
    (if b then ⟨2, by decide⟩ else ⟨3, by decide⟩)
  left_inv q := Quotient.inductionOn q fun v ↦
    Quotient.sound ((erratum34GraphB_structurallyEquiv_iff _ _).mpr (by
      have hv := v.2
      simp only [erratum34VertsB, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with h | h | h | h | h <;> simp [erratum34InFirstBlock, h]))
  right_inv b := by cases b <;> decide

private lemma erratum34GraphB_classCardinalities :
    classCardinalities erratum34GraphB = [3, 2] := by
  classical
  have hsorted : ([3, 2] : List ℕ).Pairwise (· ≥ ·) := by decide
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1)
    (pairwise_classCardinalities erratum34GraphB) hsorted ?_
  rw [← Multiset.coe_eq_coe]
  let instF := Fintype.ofFinite (Quotient (structuralEquivSetoid erratum34GraphB))
  have hcoe : (classCardinalities erratum34GraphB : Multiset ℕ) =
      (@Finset.univ (Quotient (structuralEquivSetoid erratum34GraphB)) instF).val.map
        (fun C ↦ Nat.card (ClassSubtype erratum34GraphB C)) :=
    Multiset.sort_eq _ _
  have huniv :
      (@Finset.univ (Quotient (structuralEquivSetoid erratum34GraphB)) instF).val =
        (Finset.univ : Finset Bool).val.map erratum34QuotientEquivB.symm := by
    have hmap : Finset.univ.map erratum34QuotientEquivB.symm.toEmbedding =
        (@Finset.univ (Quotient (structuralEquivSetoid erratum34GraphB)) instF) := by
      ext C
      simp only [Finset.mem_map, Finset.mem_univ, Equiv.coe_toEmbedding, true_and, iff_true]
      exact ⟨erratum34QuotientEquivB C, erratum34QuotientEquivB.symm_apply_apply C⟩
    rw [← hmap, Finset.map_val]
    rfl
  rw [hcoe, huniv, Multiset.map_map]
  have hcard : ∀ b : Bool,
      Nat.card (ClassSubtype erratum34GraphB (erratum34QuotientEquivB.symm b)) =
        Fintype.card {v : erratum34VertsB // erratum34InFirstBlock v.1 = b} := fun b ↦ by
    change Nat.card {v : erratum34VertsB //
      Quotient.mk (structuralEquivSetoid erratum34GraphB) v =
        erratum34QuotientEquivB.symm b} = _
    rw [← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun v ↦ ?_)
    have hb_eq : erratum34InFirstBlock
        (if b then (⟨2, by decide⟩ : erratum34VertsB) else ⟨3, by decide⟩).1 = b := by
      cases b <;> decide
    change Quotient.mk (structuralEquivSetoid erratum34GraphB) v =
      Quotient.mk (structuralEquivSetoid erratum34GraphB) _ ↔ _
    rw [Quotient.eq]
    change StructurallyEquiv erratum34GraphB v _ ↔ _
    rw [erratum34GraphB_structurallyEquiv_iff, hb_eq]
  have htrue : Fintype.card {v : erratum34VertsB // erratum34InFirstBlock v.1 = true} = 3 := by
    decide
  have hfalse : Fintype.card {v : erratum34VertsB // erratum34InFirstBlock v.1 = false} = 2 := by
    decide
  have hval : (fun b : Bool ↦ Nat.card (ClassSubtype erratum34GraphB
      (erratum34QuotientEquivB.symm b))) = fun b : Bool ↦ if b then 3 else 2 := by
    ext b
    rw [hcard b]
    cases b
    · exact hfalse
    · exact htrue
  change (Finset.univ : Finset Bool).val.map (fun b ↦
    Nat.card (ClassSubtype erratum34GraphB (erratum34QuotientEquivB.symm b))) = _
  rw [hval]
  decide

/-- Concrete refutation of Theorem 3.4 at `i = 1` even when `V(\tilde{Γ}) ⊂ V(Γ)`:
on `erratum34GraphB = K_3 + K_2` over `{2, 3, 5, 7, 11}`, we have
`sepPrimeSupport erratum34GraphB 1 = {2, 3} ⊂ erratum34VertsB` and
`sepPrimeAdj erratum34GraphB 1 2 3`, yet `2` and `3` are not adjacent in `erratum34GraphB`. -/
theorem erratum34_edge_counterexample_at_one :
    Nonempty erratum34VertsB ∧
      sepPrimeSupport erratum34GraphB 1 = {2, 3} ∧
      sepPrimeSupport erratum34GraphB 1 ⊂ erratum34VertsB ∧
      sepPrimeAdj erratum34GraphB 1 2 3 ∧
      ¬ erratum34GraphB.Adj ⟨2, by decide⟩ ⟨3, by decide⟩ := by
  have hcl := erratum34GraphB_classCardinalities
  have hnum : numEquivClasses erratum34GraphB = 2 := by
    rw [← length_classCardinalities, hcl]; rfl
  have hmax : largestClassSize erratum34GraphB = 3 := by
    rw [largestClassSize_def, hcl]; rfl
  have h2max : secondLargestClassSize erratum34GraphB = 2 := by
    rw [secondLargestClassSize_def, hcl]; rfl
  have hsup : sepPrimeSupport erratum34GraphB 1 = {2, 3} := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, sepPrimeSupport_succ]
    change Nat.primesInIcc 2 (largestClassSize erratum34GraphB) = {2, 3}
    rw [hmax]
    decide
  have hp2 : 2 ∈ Monoid.primeSpectrum (sepGroup erratum34GraphB) :=
    (mem_primeSpectrum_sepGroup_iff erratum34GraphB).mpr ⟨Nat.prime_two, by omega⟩
  have hq3 : 3 ∈ Monoid.primeSpectrum (sepGroup erratum34GraphB) :=
    (mem_primeSpectrum_sepGroup_iff erratum34GraphB).mpr ⟨Nat.prime_three, by omega⟩
  have hadj : (tildeGraph erratum34GraphB).Adj ⟨2, hp2⟩ ⟨3, hq3⟩ := by
    rw [adj_comm]
    refine (tildeGraph_adj_iff_of_lt erratum34GraphB (by omega)
      (by change (2 : ℕ) < 3; omega)).mpr (Or.inr ?_)
    dsimp only
    omega
  have hadj1 : sepPrimeAdj erratum34GraphB 1 2 3 :=
    (sepPrimeAdj_iff erratum34GraphB (i := 1) le_rfl).mpr ⟨hp2, hq3, hadj⟩
  refine ⟨⟨⟨2, by decide⟩⟩, hsup, ?_, hadj1, fun hadj ↦ absurd hadj.2 (by decide)⟩
  rw [hsup]
  decide

/-- Universal refutation of Theorem 3.4 (,
`Structural_equivalence_paper.tex:360`) at `i = 1`: even for nonempty finite graphs on prime
subsets `S : Finset ℕ`, `sepPrimeSupport G 1 ⊂ S` and edge preservation
`sepPrimeAdj G 1 p q → G.Adj ⟨p, _⟩ ⟨q, _⟩` fail. -/
theorem not_thm34_at_one :
    ¬ (∀ (S : Finset ℕ) (G : SimpleGraph S), Nonempty S →
      sepPrimeSupport G 1 ⊂ S ∧
        ∀ (p q : ℕ) (hp : p ∈ S) (hq : q ∈ S), sepPrimeAdj G 1 p q → G.Adj ⟨p, hp⟩ ⟨q, hq⟩) := by
  intro h
  obtain ⟨hne, _, _, hadj1, hnadj⟩ := erratum34_edge_counterexample_at_one
  exact hnadj ((h erratum34VertsB erratum34GraphB hne).2 2 3 (by decide) (by decide) hadj1)

end Theorem34Erratum

/-! ### 3. Lemma 4.6 and Theorem 5.5 / Figure 7 Refutations -/

section Lemma46AndFig7Errata

/-- Universal refutation of the literal reversed inequality in Lemma 4.6
(, `Structural_equivalence_paper.tex:561-564`), witnessed by
`pathGraph 5`. -/
theorem not_lemma46_literal :
    ¬ (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → (-1 : ℝ) ∈ G.spectrumMultiset →
      G.eigenvalueMultiplicity (-1) ≤
        Fintype.card V - Fintype.card (Quotient (trueTwinSetoid G))) := by
  intro h
  obtain ⟨hconn, hspec, hlt⟩ := pathGraph_five_not_lemma_four_six
  exact hlt.not_ge (h (Fin 5) (pathGraph 5) hconn hspec)

/-- Universal refutation of Figure 7's completeness claim in Theorem 5.5
(, `Structural_equivalence_paper.tex:834-840`), witnessed by
`SimpleGraph.houseGraph` (`= (pathGraph 5)ᶜ`). -/
theorem not_fig7_exhaustive :
    ¬ (∀ (V : Type) (G : SimpleGraph V) [Fintype (Quotient (trueTwinSetoid G))],
      Fintype.card (Quotient (trueTwinSetoid G)) = 5 →
      ∃ i : Fin 15, Nonempty (skeletonStructure G ≃g fig7Skeleton i)) := by
  intro h
  obtain ⟨hcard, hnone⟩ := houseGraph_counterexample_fig7
  obtain ⟨i, hi⟩ := h (Fin 5) houseGraph hcard
  obtain ⟨e⟩ := hi
  exact (hnone i).false e

end Lemma46AndFig7Errata

end Papers.arxiv_2011_11839
