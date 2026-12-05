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

public import Papers.arxiv_2011_05481.GaleHoffman

import Mathlib.Data.Finset.Lattice.Fold

/-!
# Weak Solvability Criterion, Two-Pole Fatal-Cut Check, and Symmetric Digraphs

This module formalizes the weak solvability criterion (Section 3, Proposition 2), the explicit
parametric two-pole check `M = D / min_e λ_e` for fatal cuts (Section 4), and the definition and
cut-symmetry properties of symmetric digraphs (Section 5) in Vladimir Gurvich, *Balanced flows for
transshipment problems* (`arXiv:2011.05481v1`).

## Main declarations

* `Papers.arxiv_2011_05481.weakly_solvable_iff_no_fatal_cut`,
  `Papers.arxiv_2011_05481.TransshipmentProblem.isWeaklyFeasible_iff_no_fatal_cut`: Proposition 2
  in Section 3 (a transshipment problem is weakly solvable if and only if it contains no fatal cut).
* `Papers.arxiv_2011_05481.IsFatalCut.const_mul`,
  `Papers.arxiv_2011_05481.exists_isFatalCut_iff_twoPoleMinCutCap_lt`: invariance of fatal cuts
  under capacity scaling and explicit Section 4 two-pole criterion testing existence of a fatal cut
  via scaling factor `M = D / min_e λ_e`.
* `Papers.arxiv_2011_05481.IsSymmetricDigraph`,
  `Papers.arxiv_2011_05481.cutCapacity_flip_of_isSymmetricDigraph`: symmetric digraphs with
  capacities (Section 5) and invariance of cut capacities under cut reversal.

## Source correspondence

* Section 3, Proposition 2 (`main.tex` lines 546–550) of `arXiv:2011.05481v1`.
* Section 4 (Verifying weak solvability, `main.tex` lines 638–660 →
  `IsFatalCut.const_mul`, `exists_isFatalCut_iff_twoPoleMinCutCap_lt`) of `arXiv:2011.05481v1`.
* Section 5 (Related works — Symmetric digraphs, `main.tex` lines 854–869) of
  `arXiv:2011.05481v1`.
-/

public section

namespace Papers.arxiv_2011_05481

open Finset

/-! ### Weak solvability criterion and parametric two-pole fatal-cut check -/

section WeakSolvability

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [DecidableEq V] [∀ u v, Fintype (Q u v)]

private theorem isWeaklyFeasible_of_no_fatal_cut_empty [IsEmpty (Arrow Q)]
    {d : V → ℝ} (hd : ∑ v, d v = 0) (lam : TauCeti.Assignment Q ℝ)
    (hno : ∀ C : ProperCut V, ¬ IsFatalCut d lam C) :
    ∃ x : TauCeti.Assignment Q ℝ, IsWeaklyFeasible d x := by
  have hzero_arrow : ∀ {u v : V} (e : Q u v), False := fun {u v} e ↦
    IsEmpty.false (⟨u, v, e⟩ : Arrow Q)
  have hlam_zero : ∀ C : ProperCut V, cutCapacity lam C = 0 := by
    intro C
    rw [cutCapacity_def, TauCeti.arrowSum_def]
    exact Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦
      Finset.sum_eq_zero fun e _ ↦ (hzero_arrow e).elim
  have hdef_nonpos : ∀ C : ProperCut V, cutDeficiency d C ≤ 0 := by
    intro C
    by_contra hlt
    rw [not_le] at hlt
    exact hno C ((isFatalCut_iff d lam C).2 ⟨hlt, hlam_zero C⟩)
  have hd_zero : ∀ v : V, d v = 0 := by
    intro v
    by_cases hsub : (Finset.univ : Finset V).card ≤ 1
    · have huniv : Finset.univ = ({v} : Finset V) := by
        ext w
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Finset.card_le_one.1 hsub w (Finset.mem_univ w) v (Finset.mem_univ v)
      have hdv : d v = ∑ w : V, d w := by
        rw [huniv, Finset.sum_singleton]
      rw [hdv, hd]
    · have hgt : 1 < (Finset.univ : Finset V).card := not_le.1 hsub
      obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.1 hgt
      have hne : ∃ w : V, w ≠ v := by
        by_cases hva : a = v
        · exact ⟨b, fun hbv ↦ hab (hva.trans hbv.symm)⟩
        · exact ⟨a, hva⟩
      obtain ⟨w, hne⟩ := hne
      let C1 : ProperCut V := ProperCut.ofMemNotMem hne.symm
      let C2 : ProperCut V := C1.flip
      have h1 : d v ≤ 0 := by
        simpa [C1, cutDeficiency_def] using hdef_nonpos C1
      have h2 : -d v ≤ 0 := by
        have hc := hdef_nonpos C2
        rw [cutDeficiency_flip hd] at hc
        simpa [C1, cutDeficiency_def] using hc
      linarith
  refine ⟨0, (isWeaklyFeasible_iff d 0).2 ⟨fun _ _ _ ↦ le_rfl, fun v ↦ ?_⟩⟩
  rw [TauCeti.excessAt_zero, hd_zero v, neg_zero]

private theorem isWeaklyFeasible_of_no_fatal_cut_nonempty [Nonempty (Arrow Q)]
    {d : V → ℝ} (hd : ∑ v, d v = 0) {lam : TauCeti.Assignment Q ℝ}
    (hlam : ∀ {u v} (e : Q u v), 0 < lam e)
    (hno : ∀ C : ProperCut V, ¬ IsFatalCut d lam C) :
    ∃ x : TauCeti.Assignment Q ℝ, IsWeaklyFeasible d x := by
  classical
  let s : Finset (Arrow Q) := Finset.univ
  have hsne : s.Nonempty := Finset.univ_nonempty
  let lamMin : ℝ := s.inf' hsne (fun a ↦ lam a.2.2)
  have hlamMin_pos : 0 < lamMin :=
    (Finset.lt_inf'_iff hsne).2 fun a _ ↦ hlam a.2.2
  have hlamMin_le : ∀ {u v} (e : Q u v), lamMin ≤ lam e := fun {u v} e ↦
    Finset.inf'_le (fun a : Arrow Q ↦ lam a.2.2) (Finset.mem_univ ⟨u, v, e⟩)
  let M : ℝ := (totalSupply d + 1) / lamMin
  have hM_pos : 0 < M := div_pos (add_pos_of_nonneg_of_pos (totalSupply_nonneg d) one_pos)
    hlamMin_pos
  let lamScaled : TauCeti.Assignment Q ℝ := fun _ _ e ↦ M * lam e
  have hlamScaled_nonneg : 0 ≤ lamScaled := fun _ _ e ↦
    mul_nonneg hM_pos.le (hlam e).le
  have hno_def : ∀ C : ProperCut V, ¬ IsDeficientCut d lamScaled C := by
    intro C hdef
    rw [isDeficientCut_iff] at hdef
    by_cases hcap0 : cutCapacity lam C = 0
    · have hpos_def : 0 < cutDeficiency d C := by
        have hscaled0 : cutCapacity lamScaled C = 0 := by
          rw [cutCapacity_def] at hcap0 ⊢
          have hzero_orig : ∀ u ∈ C.left, ∀ v ∈ C.right, ∀ e : Q u v, lam e = 0 :=
            (TauCeti.arrowSum_eq_zero_iff_of_nonneg (fun _ _ e ↦ (hlam e).le)).1 hcap0
          rw [TauCeti.arrowSum_def]
          exact Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦
            Finset.sum_eq_zero fun e _ ↦ by
              simp [lamScaled, hzero_orig u hu v hv e]
        linarith
      exact hno C ((isFatalCut_iff d lam C).2 ⟨hpos_def, hcap0⟩)
    · have hcap_pos : 0 < cutCapacity lam C :=
        lt_of_le_of_ne (cutCapacity_nonneg (fun _ _ e ↦ (hlam e).le) C) (Ne.symm hcap0)
      obtain ⟨u, hu, v, hv, ⟨e⟩⟩ := (cutCapacity_pos_iff hlam C).1 hcap_pos
      have hle_cap : lamMin ≤ cutCapacity lam C := by
        have h1 : lamMin ≤ lam e := hlamMin_le e
        have hnonneg_lam : (0 : TauCeti.Assignment Q ℝ) ≤ lam := fun _ _ e' ↦ (hlam e').le
        have h2 : lam e ≤ TauCeti.arrowSum lam C.left C.right :=
          TauCeti.apply_le_arrowSum (f := lam) hnonneg_lam hu hv e
        rw [cutCapacity_def]
        exact h1.trans h2
      have hscaled_eq : cutCapacity lamScaled C = M * cutCapacity lam C := by
        rw [cutCapacity_def, cutCapacity_def, TauCeti.arrowSum_def, TauCeti.arrowSum_def]
        simp_rw [lamScaled, ← Finset.mul_sum]
      have hD_lt : totalSupply d < cutCapacity lamScaled C := by
        rw [hscaled_eq]
        calc
          totalSupply d < totalSupply d + 1 := lt_add_one (totalSupply d)
          _ = M * lamMin := by
            dsimp [M]
            field_simp [hlamMin_pos.ne']
          _ ≤ M * cutCapacity lam C := mul_le_mul_of_nonneg_left hle_cap hM_pos.le
      have hdef_le := cutDeficiency_le_totalSupply d C
      linarith
  obtain ⟨x, hx⟩ := (gale_hoffman_criterion hd hlamScaled_nonneg).2 hno_def
  exact ⟨x, hx.isWeaklyFeasible⟩

/-- Under balanced demands (`∑ v, d v = 0`) and strictly positive arc capacities
(`∀ {u v} (e : Q u v), 0 < lam e`), a weakly feasible flow exists if and only if no proper cut is
fatal (`∀ C : ProperCut V, ¬ IsFatalCut d lam C`). -/
theorem weakly_solvable_iff_no_fatal_cut {d : V → ℝ} (hd : ∑ v, d v = 0)
    {lam : TauCeti.Assignment Q ℝ} (hlam : ∀ {u v} (e : Q u v), 0 < lam e) :
    (∃ x : TauCeti.Assignment Q ℝ, IsWeaklyFeasible d x) ↔
      ∀ C : ProperCut V, ¬ IsFatalCut d lam C := by
  constructor
  · intro hx C hC
    exact not_exists_isWeaklyFeasible_of_isFatalCut hlam hC hx
  · intro hno
    by_cases hne : Nonempty (Arrow Q)
    · exact isWeaklyFeasible_of_no_fatal_cut_nonempty hd hlam hno
    · have : IsEmpty (Arrow Q) := not_nonempty_iff.1 hne
      exact isWeaklyFeasible_of_no_fatal_cut_empty hd lam hno

/-- Weak solvability criterion stated for a `TransshipmentProblem`: `P` admits a weakly
feasible flow if and only if `P` has no fatal cut. -/
theorem TransshipmentProblem.isWeaklyFeasible_iff_no_fatal_cut
    (P : TransshipmentProblem V Q) :
    (∃ x : TauCeti.Assignment Q ℝ, IsWeaklyFeasible P.demand x) ↔
      ∀ C : ProperCut V, ¬ IsFatalCut P.demand P.cap C :=
  weakly_solvable_iff_no_fatal_cut P.sum_demand_eq_zero P.cap_pos

/-- Every fatal cut remains fatal when arc capacities are scaled by any constant `z : ℝ`. -/
theorem IsFatalCut.const_mul {d : V → ℝ} {lam : TauCeti.Assignment Q ℝ} {C : ProperCut V}
    (hC : IsFatalCut d lam C) (z : ℝ) :
    IsFatalCut d (fun u v (e : Q u v) ↦ z * lam e) C := by
  obtain ⟨hdef, hcap0⟩ := (isFatalCut_iff d lam C).1 hC
  refine (isFatalCut_iff d _ C).2 ⟨hdef, ?_⟩
  have hmul : cutCapacity (fun u v (e : Q u v) ↦ z * lam e) C = z * cutCapacity lam C := by
    simp only [cutCapacity_def, TauCeti.arrowSum_def, ← Finset.mul_sum]
  rw [hmul, hcap0, mul_zero]

/-- Under balanced demands (`∑ v, d v = 0`) and strictly positive capacities on a network with at
least one arc, a fatal cut exists if and only if scaling capacities by
`M = totalSupply d / min_e (lam e)` yields a two-pole minimum cut capacity strictly below
`totalSupply d`. -/
theorem exists_isFatalCut_iff_twoPoleMinCutCap_lt [Nonempty (Arrow Q)]
    {d : V → ℝ} (hd : ∑ v, d v = 0) {lam : TauCeti.Assignment Q ℝ}
    (hlam : ∀ {u v} (e : Q u v), 0 < lam e) :
    let lamMin := Finset.univ.inf' Finset.univ_nonempty (fun a : Arrow Q ↦ lam a.2.2)
    let M := totalSupply d / lamMin
    (∃ C : ProperCut V, IsFatalCut d lam C) ↔
      twoPoleMinCutCap d (fun u v (e : Q u v) ↦ M * lam e) < totalSupply d := by
  intro lamMin M
  have hlamMin_pos : 0 < lamMin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun a _ ↦ hlam a.2.2
  have hlamMin_le : ∀ {u v} (e : Q u v), lamMin ≤ lam e := fun {u v} e ↦
    Finset.inf'_le (fun a : Arrow Q ↦ lam a.2.2) (Finset.mem_univ ⟨u, v, e⟩)
  let lamScaled : TauCeti.Assignment Q ℝ := fun u v (e : Q u v) ↦ M * lam e
  have hcap_lt_iff :
      twoPoleMinCutCap d lamScaled < totalSupply d ↔
        ∃ C : ProperCut V, IsDeficientCut d lamScaled C := by
    have heq := (twoPoleMinCutCap_eq_totalSupply_iff hd lamScaled).not
    push Not at heq
    have hle := twoPoleMinCutCap_le_totalSupply d lamScaled
    constructor
    · intro hlt
      exact heq.1 hlt.ne
    · intro hdef
      exact lt_of_le_of_ne hle (heq.2 hdef)
  rw [hcap_lt_iff]
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨C, (hC.const_mul M).isDeficientCut⟩
  · rintro ⟨C, hdef⟩
    refine ⟨C, (isFatalCut_iff d lam C).2 ?_⟩
    rw [isDeficientCut_iff] at hdef
    by_cases hcap0 : cutCapacity lam C = 0
    · have hzero : ∀ u ∈ C.left, ∀ v ∈ C.right, ∀ e : Q u v, lam e = 0 := by
        rw [cutCapacity_def] at hcap0
        exact (TauCeti.arrowSum_eq_zero_iff_of_nonneg (fun _ _ e ↦ (hlam e).le)).1 hcap0
      have hscaled0 : cutCapacity lamScaled C = 0 := by
        rw [cutCapacity_def, TauCeti.arrowSum_def]
        exact Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦
          Finset.sum_eq_zero fun e _ ↦ by simp [lamScaled, hzero u hu v hv e]
      exact ⟨by linarith, hcap0⟩
    · exfalso
      have hcap_pos : 0 < cutCapacity lam C :=
        lt_of_le_of_ne (cutCapacity_nonneg (fun _ _ e ↦ (hlam e).le) C) (Ne.symm hcap0)
      obtain ⟨u, hu, v, hv, ⟨e⟩⟩ := (cutCapacity_pos_iff hlam C).1 hcap_pos
      have hle_cap : lamMin ≤ cutCapacity lam C := by
        rw [cutCapacity_def]
        exact (hlamMin_le e).trans
          (TauCeti.apply_le_arrowSum (f := lam) (fun _ _ e' ↦ (hlam e').le) hu hv e)
      have hscaled_eq : cutCapacity lamScaled C = M * cutCapacity lam C := by
        rw [cutCapacity_def, cutCapacity_def, TauCeti.arrowSum_def, TauCeti.arrowSum_def]
        simp_rw [lamScaled, ← Finset.mul_sum]
      have hM_nn : 0 ≤ M := div_nonneg (totalSupply_nonneg d) hlamMin_pos.le
      have hD_le : totalSupply d ≤ cutCapacity lamScaled C := by
        rw [hscaled_eq]
        calc
          totalSupply d = M * lamMin := by
            dsimp [M]
            field_simp [hlamMin_pos.ne']
          _ ≤ M * cutCapacity lam C := mul_le_mul_of_nonneg_left hle_cap hM_nn
      have hdef_le := cutDeficiency_le_totalSupply d C
      linarith

end WeakSolvability

/-! ### Symmetric digraphs with capacities -/

section SymmetricDigraphs

variable {V : Type*} {Q : V → V → Type*}

/-- A directed network `Q` with capacities `lam` is *symmetric* if each arc `e' : Q u w` is paired
via an involutive bijection `rev u w : Q u w ≃ Q w u` with an oppositely directed arc
`e'' = rev u w e'` of the same capacity `lam e'' = lam e'`. -/
def IsSymmetricDigraph (lam : TauCeti.Assignment Q ℝ) : Prop :=
  ∃ rev : ∀ u w, Q u w ≃ Q w u,
    (∀ {u w} (e : Q u w), rev w u (rev u w e) = e) ∧
      ∀ {u w} (e : Q u w), lam (rev u w e) = lam e

theorem isSymmetricDigraph_def (lam : TauCeti.Assignment Q ℝ) :
    IsSymmetricDigraph lam =
      ∃ rev : ∀ u w, Q u w ≃ Q w u,
        (∀ {u w} (e : Q u w), rev w u (rev u w e) = e) ∧
          ∀ {u w} (e : Q u w), lam (rev u w e) = lam e :=
  (rfl)

theorem isSymmetricDigraph_iff (lam : TauCeti.Assignment Q ℝ) :
    IsSymmetricDigraph lam ↔
      ∃ rev : ∀ u w, Q u w ≃ Q w u,
        (∀ {u w} (e : Q u w), rev w u (rev u w e) = e) ∧
          ∀ {u w} (e : Q u w), lam (rev u w e) = lam e :=
  Iff.rfl

/-- On a symmetric digraph, reversing any proper cut preserves its capacity (`λ_{C'} = λ_C`). -/
theorem cutCapacity_flip_of_isSymmetricDigraph [Fintype V] [DecidableEq V] [∀ u w, Fintype (Q u w)]
    {lam : TauCeti.Assignment Q ℝ} (hsym : IsSymmetricDigraph lam) (C : ProperCut V) :
    cutCapacity lam C.flip = cutCapacity lam C := by
  obtain ⟨rev, _, hcap⟩ := (isSymmetricDigraph_iff lam).1 hsym
  rw [cutCapacity_def, cutCapacity_def, ProperCut.flip_left, ProperCut.flip_right,
    TauCeti.arrowSum_def, TauCeti.arrowSum_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  exact (Fintype.sum_equiv (rev u w) _ _ fun e ↦ (hcap e).symm).symm

end SymmetricDigraphs

end Papers.arxiv_2011_05481
