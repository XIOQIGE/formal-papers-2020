module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami and Sai Sandeep,
   "$\boldsymbol{d}$-To-1 Hardness of Coloring $\mathbf{3}$-Colorable Graphs with $O(1)$ Colors",
   lipics-icalp-2020-62, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2020.62. Original paper
   copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import CslibFrontier.Computability.PCP.Approximation.LabelCover
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact $d$-to-1 and $d$-to-$d$ Label Cover

This file formalizes the Label Cover definitions, conjectures, and polynomial-time reductions
used in Guruswami and Sandeep (ICALP 2020):

* Exact $d$-to-1 Label Cover (`IsExactDTo1`, `GapExactDTo1`, `GapMultigraphExactDTo1`) and the
  (Exact) $d$-to-1 Conjecture (`ExactDTo1Conjecture`, `MultigraphExactDTo1Conjecture`,
  Conjecture 3).
* The $d$-to-$d$ relation (`dToDRel`, `DToDConstraint`, `dToDEval`), $t$-valid partial labelings
  (`IsTValidLabeling`, `isatVal`), and the $d$-to-$d$ Conjecture (`GapDToDLabelCover`,
  `DToDConjecture`, Conjecture 4).
* The polynomial-time reduction from the multigraph exact $d$-to-1 Conjecture to the $d$-to-$d$
  Conjecture (`multigraphExactDTo1Conjecture_imp_dToDConjecture`, following Dinur–Mossel–Regev).
* Section 4: the polynomial-time reduction from the multigraph exact $d$-to-1 Conjecture to the
  multigraph exact $(d + 1)$-to-1 Conjecture (`multigraphExactDTo1Conjecture_succ`).
-/

public section

namespace Papers.lipics_icalp_2020_62

open Cslib.Complexity Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM
open scoped BigOperators

/-! ### Exact $d$-to-1 Label Cover (Definition 2 and Conjecture 3) -/

/-- A projection `π : Fin (d * R) → Fin R` is **exact `d`-to-1** when every right label
`b : Fin R` has exactly `d` preimages. -/
@[expose] def IsExactDTo1 (d R : ℕ) (π : Fin (d * R) → Fin R) : Prop :=
  ∀ b : Fin R, (Finset.univ.filter fun a : Fin (d * R) => π a = b).card = d

/-- A Label Cover instance is a well-formed exact `d`-to-1 instance when all endpoints are in
range and every edge constraint is exact `d`-to-1. -/
@[expose] def IsExactDTo1Instance (d R : ℕ) (g : Encoded.Graph (Fin (d * R) → Fin R)) : Prop :=
  g.WellFormed ∧ ∀ e ∈ g.edges, IsExactDTo1 d R e.constraint

/-- A bipartite constraint graph is **simple** when it has no parallel edges (same `(src, dst)`
pair). -/
@[expose] def IsSimpleBipartite {C : Type} (g : Encoded.Graph C) : Prop :=
  (g.edges.map fun e => (e.src, e.dst)).Nodup

/-- Every single-edge constraint graph is simple. -/
theorem isSimpleBipartite_singleton {C : Type} (n : ℕ) (e : Encoded.Edge C) :
    IsSimpleBipartite (⟨n, [e]⟩ : Encoded.Graph C) := by
  simp [IsSimpleBipartite]

/-- The multigraph **exact `d`-to-1 Label Cover** gap problem with left alphabet `Fin (d * R)`,
right alphabet `Fin R`, perfect completeness `1`, and soundness `ε`. -/
noncomputable def GapMultigraphExactDTo1 (d R : ℕ) (ε : ℝ) :
    PromiseProblem (Encoded.Graph (Fin (d * R) → Fin R)) :=
  (GapLabelCover (Fin (d * R)) (Fin R) 1 ε).restrict {g | IsExactDTo1Instance d R g}

/-- The simple-graph **exact `d`-to-1 Label Cover** gap problem (Conjecture 3). -/
noncomputable def GapExactDTo1 (d R : ℕ) (ε : ℝ) :
    PromiseProblem (Encoded.Graph (Fin (d * R) → Fin R)) :=
  (GapMultigraphExactDTo1 d R ε).restrict {g | IsSimpleBipartite g}

theorem mem_yes_GapExactDTo1 {d R : ℕ} {ε : ℝ} {g : Encoded.Graph (Fin (d * R) → Fin R)} :
    g ∈ (GapExactDTo1 d R ε).yes ↔
      (g ∈ (GapLabelCover (Fin (d * R)) (Fin R) 1 ε).yes ∧ IsExactDTo1Instance d R g) ∧
        IsSimpleBipartite g :=
  Iff.rfl

/-- **Conjecture 3 (Exact `d`-to-1 Conjecture)**: for every `ε ∈ (0, 1)`, there exists `R > 0`
such that `GapExactDTo1 d R ε` is NP-hard. Stated as an explicit `Prop` hypothesis. -/
@[expose] def ExactDTo1Conjecture (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ R : ℕ, 0 < R ∧
    PromiseProblem.NPHard (Encoded.Graph.encoding (encPi (encFinEnum (Fin R))))
      (GapExactDTo1 d R ε)

/-- The **multigraph exact `d`-to-1 Conjecture**: the same conjecture allowing parallel edges
between the same pair of vertices (Section 2.1 and Section 4). -/
@[expose] def MultigraphExactDTo1Conjecture (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ R : ℕ, 0 < R ∧
    PromiseProblem.NPHard (Encoded.Graph.encoding (encPi (encFinEnum (Fin R))))
      (GapMultigraphExactDTo1 d R ε)

/-- The simple-graph exact `d`-to-1 Conjecture immediately implies the multigraph variant, since
restricting to simple graphs narrows the promise. -/
theorem exactDTo1Conjecture_imp_multigraph {d : ℕ} (h : ExactDTo1Conjecture d) :
    MultigraphExactDTo1Conjecture d := by
  intro ε hε0 hε1
  obtain ⟨R, hR, hhard⟩ := h ε hε0 hε1
  exact ⟨R, hR, hhard.mono Set.inter_subset_left Set.inter_subset_left⟩

/-! ### Helper lemmas for `GapLabelCover` satisfaction counts -/

private theorem card_filter_add_card_filter_not' {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬p x).card = s.card := by
  have h := Finset.sum_filter_add_sum_filter_not s p (fun _ => (1 : ℕ))
  simpa using h

private theorem card_satEdges_le_of_no_gapLabelCover {d R : ℕ} {ε : ℝ}
    {g : Encoded.Graph (Fin (d * R) → Fin R)}
    (hno : g ∈ (GapLabelCover (Fin (d * R)) (Fin R) 1 ε).no)
    (ℓ : ℕ → Fin (d * R)) (r : ℕ → Fin R) :
    ((Finset.univ.filter fun i : Fin g.edges.length =>
      (g.edges.get i).constraint (ℓ (g.edges.get i).src) = r (g.edges.get i).dst).card : ℝ) ≤
      ε * (g.edges.length : ℝ) := by
  have hval : 1 - (g.toGraph projectionEval).unsatVal ≤ ε := hno.1
  let σ : ℕ → Fin (d * R) × Fin R := fun v => (ℓ v, r v)
  have hle : (g.toGraph projectionEval).unsatVal ≤ (g.toGraph projectionEval).unsatFrac σ :=
    ConstraintGraph.unsatVal_le _ σ
  have hfrac : 1 - (g.toGraph projectionEval).unsatFrac σ ≤ ε := by linarith
  have hlen : (Fintype.card (Fin g.edges.length) : ℝ) = (g.edges.length : ℝ) := by simp
  have hmul := ConstraintGraph.card_mul_unsatFrac (g.toGraph projectionEval) σ
  rw [hlen] at hmul
  have hcompl :
      (Finset.univ.filter fun i : Fin g.edges.length =>
        (g.edges.get i).constraint (ℓ (g.edges.get i).src) = r (g.edges.get i).dst).card +
      ((g.toGraph projectionEval).unsatEdges σ).card = g.edges.length := by
    have hun : (g.toGraph projectionEval).unsatEdges σ =
        Finset.univ.filter fun i : Fin g.edges.length =>
          ¬((g.edges.get i).constraint (ℓ (g.edges.get i).src) = r (g.edges.get i).dst) := by
      ext i
      simp [ConstraintGraph.mem_unsatEdges, satisfies_toGraph_projectionEval_iff, σ]
    rw [hun]
    simpa [Fintype.card_fin] using card_filter_add_card_filter_not'
      (Finset.univ : Finset (Fin g.edges.length))
      (fun i : Fin g.edges.length =>
        (g.edges.get i).constraint (ℓ (g.edges.get i).src) = r (g.edges.get i).dst)
  have hcomplR :
      ((Finset.univ.filter fun i : Fin g.edges.length =>
        (g.edges.get i).constraint (ℓ (g.edges.get i).src) = r (g.edges.get i).dst).card : ℝ) +
      (((g.toGraph projectionEval).unsatEdges σ).card : ℝ) = (g.edges.length : ℝ) := by
    exact_mod_cast hcompl
  have hE0 : (0 : ℝ) ≤ (g.edges.length : ℝ) := Nat.cast_nonneg _
  have hmul' : (g.edges.length : ℝ) * (1 - (g.toGraph projectionEval).unsatFrac σ) ≤
      (g.edges.length : ℝ) * ε := mul_le_mul_of_nonneg_left hfrac hE0
  nlinarith

private theorem edges_nonempty_of_no_gapLabelCover {d R : ℕ} {ε : ℝ}
    {g : Encoded.Graph (Fin (d * R) → Fin R)}
    (hno : g ∈ (GapLabelCover (Fin (d * R)) (Fin R) 1 ε).no) :
    0 < g.edges.length := by
  by_contra h0
  have hlen : g.edges.length = 0 := by omega
  have : IsEmpty (Fin g.edges.length) := by rw [hlen]; infer_instance
  have hval0 : (g.toGraph projectionEval).unsatVal = 0 := ConstraintGraph.unsatVal_of_isEmpty _
  have h1 : 1 - (g.toGraph projectionEval).unsatVal ≤ ε := hno.1
  have h2 : ε < 1 := hno.2
  linarith

private theorem mem_no_gapLabelCover_of_forall {d R : ℕ} (hd : 0 < d) (hR : 0 < R)
    {ε : ℝ} (hε1 : ε < 1) {g : Encoded.Graph (Fin (d * R) → Fin R)}
    (hne : 0 < g.edges.length)
    (hbound : ∀ (ℓ : ℕ → Fin (d * R)) (r : ℕ → Fin R),
      ((Finset.univ.filter fun i : Fin g.edges.length =>
        (g.edges.get i).constraint (ℓ (g.edges.get i).src) = r (g.edges.get i).dst).card : ℝ) ≤
        ε * (g.edges.length : ℝ)) :
    g ∈ (GapLabelCover (Fin (d * R)) (Fin R) 1 ε).no := by
  have : Nonempty (Fin (d * R) × Fin R) := ⟨⟨⟨0, by positivity⟩, ⟨0, hR⟩⟩⟩
  refine ⟨?_, hε1⟩
  dsimp only
  obtain ⟨σ, hσ⟩ := ConstraintGraph.exists_unsatFrac_eq_unsatVal (g.toGraph projectionEval)
  rw [← hσ]
  have hlen : (Fintype.card (Fin g.edges.length) : ℝ) = (g.edges.length : ℝ) := by simp
  have hmul := ConstraintGraph.card_mul_unsatFrac (g.toGraph projectionEval) σ
  rw [hlen] at hmul
  have hcompl :
      (Finset.univ.filter fun i : Fin g.edges.length =>
        (g.edges.get i).constraint (σ (g.edges.get i).src).1 = (σ (g.edges.get i).dst).2).card +
      ((g.toGraph projectionEval).unsatEdges σ).card = g.edges.length := by
    have hun : (g.toGraph projectionEval).unsatEdges σ =
        Finset.univ.filter fun i : Fin g.edges.length =>
          ¬((g.edges.get i).constraint (σ (g.edges.get i).src).1 =
            (σ (g.edges.get i).dst).2) := by
      ext i
      simp [ConstraintGraph.mem_unsatEdges, satisfies_toGraph_projectionEval_iff]
    rw [hun]
    simpa [Fintype.card_fin] using card_filter_add_card_filter_not'
      (Finset.univ : Finset (Fin g.edges.length))
      (fun i : Fin g.edges.length =>
        (g.edges.get i).constraint (σ (g.edges.get i).src).1 = (σ (g.edges.get i).dst).2)
  have hcomplR :
      ((Finset.univ.filter fun i : Fin g.edges.length =>
        (g.edges.get i).constraint (σ (g.edges.get i).src).1 =
          (σ (g.edges.get i).dst).2).card : ℝ) +
      (((g.toGraph projectionEval).unsatEdges σ).card : ℝ) = (g.edges.length : ℝ) := by
    exact_mod_cast hcompl
  have hb := hbound (fun v => (σ v).1) (fun v => (σ v).2)
  have hEpos : (0 : ℝ) < (g.edges.length : ℝ) := by exact_mod_cast hne
  nlinarith

private theorem satisfiable_of_yes_gapLabelCover {d R : ℕ} (hd : 0 < d) (hR : 0 < R) {ε : ℝ}
    {g : Encoded.Graph (Fin (d * R) → Fin R)}
    (hyes : g ∈ (GapLabelCover (Fin (d * R)) (Fin R) 1 ε).yes) :
    ∃ (ℓ : ℕ → Fin (d * R)) (r : ℕ → Fin R),
      ∀ e ∈ g.edges, e.constraint (ℓ e.src) = r e.dst := by
  have : Nonempty (Fin (d * R) × Fin R) := ⟨⟨⟨0, by positivity⟩, ⟨0, hR⟩⟩⟩
  have hval : 1 ≤ 1 - (g.toGraph projectionEval).unsatVal := hyes
  have h0 : (g.toGraph projectionEval).unsatVal = 0 :=
    le_antisymm (by linarith) (ConstraintGraph.unsatVal_nonneg _)
  exact (satisfiable_toGraph_projectionEval_iff g).mp
    ((ConstraintGraph.unsatVal_eq_zero_iff _).mp h0)

private theorem mem_yes_gapLabelCover_of_satisfiable {d R : ℕ} (hd : 0 < d) (hR : 0 < R) {ε : ℝ}
    {g : Encoded.Graph (Fin (d * R) → Fin R)}
    (hsat : ∃ (ℓ : ℕ → Fin (d * R)) (r : ℕ → Fin R),
      ∀ e ∈ g.edges, e.constraint (ℓ e.src) = r e.dst) :
    g ∈ (GapLabelCover (Fin (d * R)) (Fin R) 1 ε).yes := by
  have : Nonempty (Fin (d * R) × Fin R) := ⟨⟨⟨0, by positivity⟩, ⟨0, hR⟩⟩⟩
  have h0 : (g.toGraph projectionEval).unsatVal = 0 :=
    (ConstraintGraph.unsatVal_eq_zero_iff _).mpr
      ((satisfiable_toGraph_projectionEval_iff g).mpr hsat)
  change 1 ≤ 1 - (g.toGraph projectionEval).unsatVal
  linarith

/-- Any no-instance of `GapLabelCover (Fin (d * R)) (Fin R) 1 ε` satisfies `1 / R ≤ ε`, since
averaging over constant right labelings satisfies at least a `1 / R` fraction of constraints. -/
theorem inv_le_of_no_gapLabelCover {d R : ℕ} (hd : 0 < d) (hR : 0 < R) {ε : ℝ}
    {g : Encoded.Graph (Fin (d * R) → Fin R)}
    (hno : g ∈ (GapLabelCover (Fin (d * R)) (Fin R) 1 ε).no) :
    1 / (R : ℝ) ≤ ε := by
  have hne : 0 < g.edges.length := edges_nonempty_of_no_gapLabelCover hno
  let ℓ₀ : ℕ → Fin (d * R) := fun _ => ⟨0, by positivity⟩
  have hsum : ∑ b : Fin R,
      (Finset.univ.filter fun i : Fin g.edges.length =>
        (g.edges.get i).constraint (ℓ₀ (g.edges.get i).src) = b).card = g.edges.length := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin g.edges.length)))
      (t := (Finset.univ : Finset (Fin R)))
      (f := fun i : Fin g.edges.length => (g.edges.get i).constraint (ℓ₀ (g.edges.get i).src))
      (fun _ _ => Finset.mem_univ _)
    simpa [Fintype.card_fin] using hpart.symm
  have hsumR : (g.edges.length : ℝ) = ∑ b : Fin R,
      ((Finset.univ.filter fun i : Fin g.edges.length =>
        (g.edges.get i).constraint (ℓ₀ (g.edges.get i).src) = b).card : ℝ) := by
    exact_mod_cast hsum.symm
  have hle : (g.edges.length : ℝ) ≤ (R : ℝ) * (ε * (g.edges.length : ℝ)) := by
    conv_lhs => rw [hsumR]
    calc ∑ b : Fin R, ((Finset.univ.filter fun i : Fin g.edges.length =>
            (g.edges.get i).constraint (ℓ₀ (g.edges.get i).src) = b).card : ℝ)
        ≤ ∑ _b : Fin R, (ε * (g.edges.length : ℝ)) :=
          Finset.sum_le_sum fun b _ => card_satEdges_le_of_no_gapLabelCover hno ℓ₀ (fun _ => b)
      _ = (R : ℝ) * (ε * (g.edges.length : ℝ)) := by
          simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
  have hEpos : (0 : ℝ) < (g.edges.length : ℝ) := by exact_mod_cast hne
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  rw [div_le_iff₀ hRpos]
  nlinarith

/-! ### Section 4: Multigraph exact $d$-to-1 implies exact $(d + 1)$-to-1 -/

/-- Extend a projection `π : Fin (d * R) → Fin R` to `Fin ((d + 1) * R) → Fin R` by shifting the
new block of `R` labels cyclically by `j : Fin R`. -/
def extendDTo1 (d R : ℕ) (hR : 0 < R) (π : Fin (d * R) → Fin R) (j : Fin R)
    (a : Fin ((d + 1) * R)) : Fin R :=
  if h : a.1 < d * R then π ⟨a.1, h⟩
  else ⟨(a.1 - d * R + j.1) % R, Nat.mod_lt _ hR⟩

/-- Extending an exact `d`-to-1 constraint by a cyclic shift on the new block of `R` labels yields
an exact `(d + 1)`-to-1 constraint. -/
theorem isExactDTo1_extendDTo1 {d R : ℕ} (hR : 0 < R) {π : Fin (d * R) → Fin R}
    (hπ : IsExactDTo1 d R π) (j : Fin R) :
    IsExactDTo1 (d + 1) R (extendDTo1 d R hR π j) := by
  intro b
  let S := Finset.univ.filter fun a : Fin ((d + 1) * R) => extendDTo1 d R hR π j a = b
  let S₁ := S.filter fun a : Fin ((d + 1) * R) => a.1 < d * R
  let S₂ := S.filter fun a : Fin ((d + 1) * R) => ¬(a.1 < d * R)
  have hsplit : S₁.card + S₂.card = S.card :=
    card_filter_add_card_filter_not' S (fun a => a.1 < d * R)
  have hS₁ : S₁.card = d := by
    have hfib : (Finset.univ.filter fun a : Fin (d * R) => π a = b).card = d := hπ b
    have hbij : S₁.card = (Finset.univ.filter fun a : Fin (d * R) => π a = b).card := by
      refine Finset.card_bij (fun (a : Fin ((d + 1) * R)) ha =>
          ⟨a.1, (Finset.mem_filter.mp ha).2⟩) ?_ ?_ ?_
      · intro a ha
        have haS := (Finset.mem_filter.mp ha).1
        have halt : a.1 < d * R := (Finset.mem_filter.mp ha).2
        have heq := (Finset.mem_filter.mp haS).2
        simp only [extendDTo1, halt, ↓reduceDIte] at heq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
      · intro a₁ _ a₂ _ h
        exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro a ha
        have haeq := (Finset.mem_filter.mp ha).2
        refine ⟨⟨a.1, by nlinarith [a.2]⟩, ?_, Fin.ext rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, a.2⟩
        simp only [extendDTo1, a.2, ↓reduceDIte]
        exact haeq
    exact hbij.trans hfib
  have hS₂ : S₂.card = 1 := by
    let r₀ : ℕ := (b.1 + R - j.1) % R
    have hr₀ : r₀ < R := Nat.mod_lt _ hR
    let a₀ : Fin ((d + 1) * R) := ⟨d * R + r₀, by rw [Nat.add_mul, one_mul]; omega⟩
    have hmod : (r₀ + j.1) % R = b.1 := by
      have hj : j.1 < R := j.2
      have hb : b.1 < R := b.2
      have h1 : (r₀ + j.1) % R = (b.1 + R - j.1 + j.1) % R := by
        dsimp only [r₀]
        rw [Nat.mod_add_mod]
      rw [h1]
      have h2 : b.1 + R - j.1 + j.1 = b.1 + R := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
    have hS₂_eq : S₂ = {a₀} := by
      ext a
      simp only [S₂, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨heq, hge⟩
        have hge' : d * R ≤ a.1 := Nat.le_of_not_lt hge
        have hr : a.1 - d * R < R := by
          have ha : a.1 < (d + 1) * R := a.2
          have hmul : (d + 1) * R = d * R + R := by ring
          omega
        simp only [extendDTo1, hge, ↓reduceDIte] at heq
        have hval : (a.1 - d * R + j.1) % R = b.1 := congrArg Fin.val heq
        have hdiff : a.1 - d * R = r₀ := by
          have hj : j.1 < R := j.2
          have hb : b.1 < R := b.2
          by_cases hsum : a.1 - d * R + j.1 < R
          · rw [Nat.mod_eq_of_lt hsum] at hval
            have : b.1 + R - j.1 = (a.1 - d * R) + R := by omega
            dsimp only [r₀]
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
          · have hlt2 : a.1 - d * R + j.1 - R < R := by omega
            have hmod2 : (a.1 - d * R + j.1) % R = a.1 - d * R + j.1 - R := by
              have hsub : a.1 - d * R + j.1 = (a.1 - d * R + j.1 - R) + R := by omega
              conv_lhs => rw [hsub]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
            rw [hmod2] at hval
            have : b.1 + R - j.1 = a.1 - d * R := by omega
            dsimp only [r₀]
            rw [this, Nat.mod_eq_of_lt hr]
        exact Fin.ext (by dsimp only [a₀]; omega)
      · rintro rfl
        refine ⟨?_, by dsimp only [a₀]; omega⟩
        simp only [extendDTo1, a₀, show ¬(d * R + r₀ < d * R) by omega, ↓reduceDIte,
          Nat.add_sub_cancel_left]
        exact Fin.ext hmod
    rw [hS₂_eq, Finset.card_singleton]
  change S.card = d + 1
  omega

/-- The Section 4 reduction lifting a multigraph exact `d`-to-1 instance to a multigraph exact
`(d + 1)`-to-1 instance by replacing each constraint with `R` cyclic extensions. -/
def liftDTo1Graph (d R : ℕ) (hR : 0 < R) (g : Encoded.Graph (Fin (d * R) → Fin R)) :
    Encoded.Graph (Fin ((d + 1) * R) → Fin R) where
  vertices := g.vertices
  edges := g.edges.flatMap fun e =>
    (List.finRange R).map fun j => ⟨e.src, e.dst, extendDTo1 d R hR e.constraint j⟩

/-- `liftDTo1Graph` is computable in polynomial time for fixed `d` and `R`. -/
theorem computableInPolyTime_liftDTo1Graph (d R : ℕ) (hR : 0 < R) :
    ComputableInPolyTime (liftDTo1Graph d R hR)
      (Encoded.Graph.encoding (encPi (encFinEnum (Fin R))))
      (Encoded.Graph.encoding (encPi (encFinEnum (Fin R)))) := by
  let encC₁ := encPi (Index := Fin (d * R)) (encFinEnum (Fin R))
  let encC₂ := encPi (Index := Fin ((d + 1) * R)) (encFinEnum (Fin R))
  let encG₁ := Encoded.Graph.encoding encC₁
  let encE₁ := Encoded.Edge.encoding encC₁
  unfold liftDTo1Graph
  refine Encoded.Graph.isPolyTime_mk (Encoded.Graph.isPolyTime_vertices .id') ?_
  refine ComputableInPolyTime.flatMapWithInput (Encoded.Graph.isPolyTime_edges .id') ?_
  refine ComputableInPolyTime.mapConst (List.finRange R) fun j _ => ?_
  have hedge : ComputableInPolyTime (fun p : Encoded.Graph (Fin (d * R) → Fin R) ×
      Encoded.Edge (Fin (d * R) → Fin R) => p.2) (encPair encG₁ encE₁) encE₁ :=
    ComputableInPolyTime.snd encG₁ encE₁
  have hcon : ComputableInPolyTime
      (fun p : Encoded.Graph (Fin (d * R) → Fin R) × Encoded.Edge (Fin (d * R) → Fin R) =>
        extendDTo1 d R hR p.2.constraint j) (encPair encG₁ encE₁) encC₂ :=
    (ComputableInPolyTime.of_finite (encIn := encC₁) (encOut := encC₂)
      (fun π => extendDTo1 d R hR π j)).comp (Encoded.Edge.isPolyTime_constraint hedge)
  exact Encoded.Edge.isPolyTime_mk (Encoded.Edge.isPolyTime_src hedge)
    (Encoded.Edge.isPolyTime_dst hedge) hcon

private theorem getElem_liftDTo1Edges {d R : ℕ} (hR : 0 < R)
    (l : List (Encoded.Edge (Fin (d * R) → Fin R))) (i : ℕ) (j : Fin R) (hi : i < l.length)
    (hk : i * R + j.1 < (l.flatMap fun e =>
      (List.finRange R).map fun j' =>
        (⟨e.src, e.dst, extendDTo1 d R hR e.constraint j'⟩ :
          Encoded.Edge (Fin ((d + 1) * R) → Fin R))).length) :
    (l.flatMap fun e =>
      (List.finRange R).map fun j' =>
        (⟨e.src, e.dst, extendDTo1 d R hR e.constraint j'⟩ :
          Encoded.Edge (Fin ((d + 1) * R) → Fin R)))[i * R + j.1]'hk =
      ⟨(l[i]'hi).src, (l[i]'hi).dst, extendDTo1 d R hR (l[i]'hi).constraint j⟩ := by
  induction l generalizing i with
  | nil => simp at hi
  | cons e₀ tl ih =>
    simp only [List.flatMap_cons]
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem_append_left (by simp [j.2])]
      simp
    | succ i' =>
      have hlen_head : ((List.finRange R).map fun j' =>
          (⟨e₀.src, e₀.dst, extendDTo1 d R hR e₀.constraint j'⟩ :
            Encoded.Edge (Fin ((d + 1) * R) → Fin R))).length = R := by simp
      have hge : R ≤ (i' + 1) * R + j.1 := by nlinarith
      rw [List.getElem_append_right (by omega)]
      have hidx : (i' + 1) * R + j.1 - R = i' * R + j.1 := by
        rw [Nat.add_mul, one_mul]; omega
      simp only [hlen_head, hidx, List.getElem_cons_succ]
      exact ih i' (by simpa using hi) (by
        have := hk
        simp only [List.flatMap_cons, List.length_append, hlen_head] at this
        omega)

/-- **Section 4**: For every `d ≥ 1`, the multigraph exact `d`-to-1 Conjecture implies the
multigraph exact `(d + 1)`-to-1 Conjecture. -/
theorem multigraphExactDTo1Conjecture_succ {d : ℕ} (hd : 1 ≤ d)
    (hConj : MultigraphExactDTo1Conjecture d) :
    MultigraphExactDTo1Conjecture (d + 1) := by
  intro ε hε0 hε1
  obtain ⟨R, hR, hhard⟩ := hConj (ε / 2) (by linarith) (by linarith)
  refine ⟨R, hR, hhard.trans ⟨liftDTo1Graph d R hR, computableInPolyTime_liftDTo1Graph d R hR,
    ?_, ?_⟩⟩
  · -- Completeness
    intro g ⟨hyes, hwf, hexact⟩
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨ℓ, r, hsat⟩ := satisfiable_of_yes_gapLabelCover (by omega) hR hyes
      refine mem_yes_gapLabelCover_of_satisfiable (by omega) hR
        ⟨fun u => ⟨(ℓ u).1, by nlinarith [(ℓ u).2]⟩, r, fun e he => ?_⟩
      simp only [liftDTo1Graph, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at he
      obtain ⟨e₀, he₀, j, rfl⟩ := he
      simp only [extendDTo1, (ℓ e₀.src).2, ↓reduceDIte]
      exact hsat e₀ he₀
    · intro e he
      simp only [liftDTo1Graph, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at he
      obtain ⟨e₀, he₀, _, rfl⟩ := he
      exact hwf e₀ he₀
    · intro e he
      simp only [liftDTo1Graph, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at he
      obtain ⟨e₀, he₀, j, rfl⟩ := he
      exact isExactDTo1_extendDTo1 hR (hexact e₀ he₀) j
  · -- Soundness
    intro g ⟨hno, hwf, hexact⟩
    have hinvR : 1 / (R : ℝ) ≤ ε / 2 := inv_le_of_no_gapLabelCover (by omega) hR hno
    have hne : 0 < g.edges.length := edges_nonempty_of_no_gapLabelCover hno
    have hlen' : (liftDTo1Graph d R hR g).edges.length = g.edges.length * R := by
      simp [liftDTo1Graph, List.length_flatMap, List.map_const']
    have hne' : 0 < (liftDTo1Graph d R hR g).edges.length := by rw [hlen']; positivity
    refine ⟨mem_no_gapLabelCover_of_forall (by omega) hR hε1 hne' fun ℓ' r => ?_, ?_, ?_⟩
    · -- Count satisfied edges by grouping into the R copies of each edge e ∈ g.edges
      let g' := liftDTo1Graph d R hR g
      let ℓ : ℕ → Fin (d * R) := fun u =>
        if h : (ℓ' u).1 < d * R then ⟨(ℓ' u).1, h⟩ else ⟨0, by positivity⟩
      let sat' := Finset.univ.filter fun k : Fin g'.edges.length =>
        (g'.edges.get k).constraint (ℓ' (g'.edges.get k).src) = r (g'.edges.get k).dst
      have hget : ∀ (i : Fin g.edges.length) (j : Fin R),
          g'.edges.get ⟨i.1 * R + j.1, by rw [hlen']; nlinarith [i.2, j.2]⟩ =
            ⟨(g.edges.get i).src, (g.edges.get i).dst,
              extendDTo1 d R hR (g.edges.get i).constraint j⟩ :=
        fun i j => getElem_liftDTo1Edges hR g.edges i.1 j i.2
          (by change i.1 * R + j.1 < g'.edges.length; rw [hlen']; nlinarith [i.2, j.2])
      have hdiv_lt (k : Fin g'.edges.length) : k.1 / R < g.edges.length := by
        have hk : k.1 < R * g.edges.length := by
          have hk0 : k.1 < g'.edges.length := k.2
          linarith [hlen', mul_comm g.edges.length R]
        exact Nat.div_lt_of_lt_mul hk
      have hcard_eq : sat'.card = ∑ i : Fin g.edges.length,
          (Finset.univ.filter fun j : Fin R =>
            extendDTo1 d R hR (g.edges.get i).constraint j (ℓ' (g.edges.get i).src) =
              r (g.edges.get i).dst).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij
          (fun (k : Fin g'.edges.length) _ =>
            (⟨⟨k.1 / R, hdiv_lt k⟩, ⟨k.1 % R, Nat.mod_lt _ hR⟩⟩ :
              Σ _ : Fin g.edges.length, Fin R))
          ?_ ?_ ?_
        · intro k hk
          have hkeq := (Finset.mem_filter.mp hk).2
          refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ?_⟩⟩
          let i : Fin g.edges.length := ⟨k.1 / R, hdiv_lt k⟩
          let j : Fin R := ⟨k.1 % R, Nat.mod_lt _ hR⟩
          have hk_eq : k = ⟨i.1 * R + j.1, by rw [hlen']; nlinarith [i.2, j.2]⟩ := by
            ext; dsimp only [i, j]; rw [mul_comm (k.1 / R) R]; exact (Nat.div_add_mod k.1 R).symm
          rw [hk_eq, hget i j] at hkeq
          exact hkeq
        · intro k₁ _ k₂ _ heq
          have h1 : k₁.1 / R = k₂.1 / R := congrArg (fun p => p.1.1) heq
          have h2 : k₁.1 % R = k₂.1 % R := congrArg (fun p => p.2.1) heq
          exact Fin.ext (by
            have hm1 := Nat.div_add_mod k₁.1 R
            have hm2 := Nat.div_add_mod k₂.1 R
            rw [h1, h2] at hm1
            omega)
        · rintro ⟨i, j⟩ hij
          have hij' := (Finset.mem_filter.mp (Finset.mem_sigma.mp hij).2).2
          let k : Fin g'.edges.length := ⟨i.1 * R + j.1, by rw [hlen']; nlinarith [i.2, j.2]⟩
          refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [show k = ⟨i.1 * R + j.1, _⟩ from rfl, hget i j]
            exact hij'
          · refine Sigma.ext (Fin.ext ?_) (heq_of_eq (Fin.ext ?_))
            · dsimp only [k]
              rw [mul_comm i.1 R, Nat.mul_add_div hR, Nat.div_eq_of_lt j.2, add_zero]
            · dsimp only [k]
              rw [mul_comm i.1 R, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
      -- Bound each edge i's contribution
      have hterm (i : Fin g.edges.length) :
          (Finset.univ.filter fun j : Fin R =>
            extendDTo1 d R hR (g.edges.get i).constraint j (ℓ' (g.edges.get i).src) =
              r (g.edges.get i).dst).card ≤
          (if (g.edges.get i).constraint (ℓ (g.edges.get i).src) = r (g.edges.get i).dst
            then R else 0) + 1 := by
        by_cases hlt : (ℓ' (g.edges.get i).src).1 < d * R
        · have hext (j : Fin R) :
              extendDTo1 d R hR (g.edges.get i).constraint j (ℓ' (g.edges.get i).src) =
                (g.edges.get i).constraint (ℓ (g.edges.get i).src) := by
            simp only [extendDTo1, ℓ, hlt, ↓reduceDIte]
          simp_rw [hext]
          split_ifs with hsat
          · exact (Finset.card_le_univ _).trans (by simp)
          · have : (Finset.univ.filter fun _j : Fin R =>
                (g.edges.get i).constraint (ℓ (g.edges.get i).src) =
                  r (g.edges.get i).dst) = ∅ := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false]; exact hsat
            rw [this, Finset.card_empty]
            exact Nat.zero_le _
        · have hinj : (Finset.univ.filter fun j : Fin R =>
              extendDTo1 d R hR (g.edges.get i).constraint j (ℓ' (g.edges.get i).src) =
                r (g.edges.get i).dst).card ≤ 1 := by
            refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => ?_
            have h₁ := (Finset.mem_filter.mp hj₁).2
            have h₂ := (Finset.mem_filter.mp hj₂).2
            simp only [extendDTo1, hlt, ↓reduceDIte] at h₁ h₂
            have hmod : (((ℓ' (g.edges.get i).src).1 - d * R + j₁.1) % R) =
                (((ℓ' (g.edges.get i).src).1 - d * R + j₂.1) % R) :=
              congrArg Fin.val (h₁.trans h₂.symm)
            have hcong : j₁.1 ≡ j₂.1 [MOD R] := by
              have hc : (ℓ' (g.edges.get i).src).1 - d * R + j₁.1 ≡
                  (ℓ' (g.edges.get i).src).1 - d * R + j₂.1 [MOD R] := hmod
              exact Nat.ModEq.add_left_cancel' _ hc
            exact Fin.ext (by
              rw [← Nat.mod_eq_of_lt j₁.2, ← Nat.mod_eq_of_lt j₂.2]
              exact hcong)
          omega
      have hsum_le : (sat'.card : ℝ) ≤
          (R : ℝ) * ((Finset.univ.filter fun i : Fin g.edges.length =>
            (g.edges.get i).constraint (ℓ (g.edges.get i).src) =
              r (g.edges.get i).dst).card : ℝ) + (g.edges.length : ℝ) := by
        have hnat : sat'.card ≤
            R * (Finset.univ.filter fun i : Fin g.edges.length =>
              (g.edges.get i).constraint (ℓ (g.edges.get i).src) =
                r (g.edges.get i).dst).card + g.edges.length := by
          rw [hcard_eq]
          calc ∑ i : Fin g.edges.length,
                (Finset.univ.filter fun j : Fin R =>
                  extendDTo1 d R hR (g.edges.get i).constraint j (ℓ' (g.edges.get i).src) =
                    r (g.edges.get i).dst).card
              ≤ ∑ i : Fin g.edges.length,
                  ((if (g.edges.get i).constraint (ℓ (g.edges.get i).src) =
                      r (g.edges.get i).dst then R else 0) + 1) :=
                Finset.sum_le_sum fun i _ => hterm i
            _ = (∑ i : Fin g.edges.length,
                  if (g.edges.get i).constraint (ℓ (g.edges.get i).src) =
                    r (g.edges.get i).dst then R else 0) + g.edges.length := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  smul_eq_mul, mul_one]
            _ = R * (Finset.univ.filter fun i : Fin g.edges.length =>
                  (g.edges.get i).constraint (ℓ (g.edges.get i).src) =
                    r (g.edges.get i).dst).card + g.edges.length := by
                rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
                  smul_eq_mul, mul_comm]
        exact_mod_cast hnat
      have hsat_le := card_satEdges_le_of_no_gapLabelCover hno ℓ r
      have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
      have h1le : (1 : ℝ) ≤ (ε / 2) * (R : ℝ) := (div_le_iff₀ hRpos).mp hinvR
      have hE0 : (0 : ℝ) ≤ (g.edges.length : ℝ) := Nat.cast_nonneg _
      have hmul_len : (g'.edges.length : ℝ) = (g.edges.length : ℝ) * (R : ℝ) := by
        exact_mod_cast hlen'
      rw [hmul_len]
      have hstep1 : (R : ℝ) * ((Finset.univ.filter fun i : Fin g.edges.length =>
            (g.edges.get i).constraint (ℓ (g.edges.get i).src) =
              r (g.edges.get i).dst).card : ℝ) ≤
          (R : ℝ) * ((ε / 2) * (g.edges.length : ℝ)) :=
        mul_le_mul_of_nonneg_left hsat_le hRpos.le
      have hstep2 : (g.edges.length : ℝ) ≤ (ε / 2) * (R : ℝ) * (g.edges.length : ℝ) := by
        nlinarith
      change (sat'.card : ℝ) ≤ ε * ((g.edges.length : ℝ) * (R : ℝ))
      linarith
    · intro e he
      simp only [liftDTo1Graph, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at he
      obtain ⟨e₀, he₀, _, rfl⟩ := he
      exact hwf e₀ he₀
    · intro e he
      simp only [liftDTo1Graph, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at he
      obtain ⟨e₀, he₀, j, rfl⟩ := he
      exact isExactDTo1_extendDTo1 hR (hexact e₀ he₀) j

/-! ### $d$-to-$d$ Label Cover (Conjecture 4) -/

/-- The canonical block-equality relation `d ↔ d` on `Fin (d * R) × Fin (d * R)`:
two labels match iff they lie in the same size-`d` block (`a / d = b / d`). -/
def dToDRel (d R : ℕ) (a b : Fin (d * R)) : Bool :=
  decide (a.1 / d = b.1 / d)

private theorem div_d_lt_R {d R : ℕ} (a : Fin (d * R)) : a.1 / d < R := by
  have ha : a.1 < d * R := a.2
  exact Nat.div_lt_of_lt_mul ha

/-- Block characterization of `dToDRel`: for `d > 0`, `dToDRel d R a b = true` iff there exist
a block `i : Fin R` and offsets `p, q : Fin d` with `a = d * i + p` and `b = d * i + q`. -/
theorem dToDRel_eq_true_iff {d R : ℕ} (hd : 0 < d) (a b : Fin (d * R)) :
    dToDRel d R a b = true ↔
      ∃ (i : Fin R) (p q : Fin d), a.1 = d * i.1 + p.1 ∧ b.1 = d * i.1 + q.1 := by
  simp only [dToDRel, decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨⟨a.1 / d, div_d_lt_R a⟩,
      ⟨a.1 % d, Nat.mod_lt _ hd⟩, ⟨b.1 % d, Nat.mod_lt _ hd⟩,
      (Nat.div_add_mod a.1 d).symm, ?_⟩
    dsimp only
    rw [h]
    exact (Nat.div_add_mod b.1 d).symm
  · rintro ⟨i, p, q, ha, hb⟩
    rw [ha, hb, Nat.mul_add_div hd, Nat.mul_add_div hd, Nat.div_eq_of_lt p.2, Nat.div_eq_of_lt q.2]

/-- A `d`-to-`d` constraint descriptor consists of two permutations `(π₁, π₂)` of `Fin (d * R)`. -/
abbrev DToDConstraint (d R : ℕ) : Type :=
  Equiv.Perm (Fin (d * R)) × Equiv.Perm (Fin (d * R))

/-- Evaluator for a `d`-to-`d` constraint `(π₁, π₂)`: `(a, b)` satisfies the constraint iff
`(π₁⁻¹(a), π₂⁻¹(b)) ∈ d ↔ d`. -/
def dToDEval (d R : ℕ) (c : DToDConstraint d R) (a b : Fin (d * R)) : Bool :=
  dToDRel d R (c.1.symm a) (c.2.symm b)

theorem dToDEval_eq_dToDRel (d R : ℕ) (c : DToDConstraint d R) (a b : Fin (d * R)) :
    dToDEval d R c a b = dToDRel d R (c.1.symm a) (c.2.symm b) := by
  rw [dToDEval]

/-- A `t`-valid partial labeling `(S, L)` of a `d`-to-`d` Label Cover instance `g`: `S` is a subset
of the declared vertices `Finset.range g.vertices`, each vertex `v ∈ S` receives at most `t` labels
`L v`, and every edge induced inside `S` has at least one satisfying label pair. -/
@[expose] def IsTValidLabeling (d R t : ℕ) (g : Encoded.Graph (DToDConstraint d R))
    (S : Finset ℕ) (L : ℕ → Finset (Fin (d * R))) : Prop :=
  S ⊆ Finset.range g.vertices ∧
    (∀ v ∈ S, (L v).card ≤ t) ∧
    ∀ e ∈ g.edges, e.src ∈ S → e.dst ∈ S →
      ∃ a ∈ L e.src, ∃ b ∈ L e.dst, dToDEval d R e.constraint a b = true

/-- `isat_t(g)`: the maximum relative size `|S| / |V|` of a vertex subset `S ⊆ V` admitting a
`t`-valid partial labeling of `g` (Conjecture 4). -/
noncomputable def isatVal (d R t : ℕ) (g : Encoded.Graph (DToDConstraint d R)) : ℝ :=
  sSup { x : ℝ | ∃ (S : Finset ℕ) (L : ℕ → Finset (Fin (d * R))),
    IsTValidLabeling d R t g S L ∧ x = (S.card : ℝ) / (g.vertices : ℝ) }

private theorem isatVal_set_nonempty (d R t : ℕ) (g : Encoded.Graph (DToDConstraint d R)) :
    { x : ℝ | ∃ (S : Finset ℕ) (L : ℕ → Finset (Fin (d * R))),
      IsTValidLabeling d R t g S L ∧ x = (S.card : ℝ) / (g.vertices : ℝ) }.Nonempty :=
  ⟨0, ∅, fun _ => ∅, ⟨Finset.empty_subset _, by simp, by simp⟩, by simp⟩

private theorem isatVal_set_finite (d R t : ℕ) (g : Encoded.Graph (DToDConstraint d R)) :
    { x : ℝ | ∃ (S : Finset ℕ) (L : ℕ → Finset (Fin (d * R))),
      IsTValidLabeling d R t g S L ∧ x = (S.card : ℝ) / (g.vertices : ℝ) }.Finite := by
  refine ((Set.finite_range fun k : Fin (g.vertices + 1) =>
    (k.1 : ℝ) / (g.vertices : ℝ))).subset ?_
  rintro x ⟨S, L, hval, rfl⟩
  have hle : S.card ≤ g.vertices := by
    simpa [Finset.card_range] using Finset.card_le_card hval.1
  exact ⟨⟨S.card, Nat.lt_succ_of_le hle⟩, rfl⟩

/-- `isatVal d R t g < c` iff every `t`-valid partial labeling `(S, L)` satisfies
`|S| < c * g.vertices`. -/
theorem isatVal_lt_iff {d R t : ℕ} {g : Encoded.Graph (DToDConstraint d R)}
    (hg : 0 < g.vertices) {c : ℝ} :
    isatVal d R t g < c ↔
      ∀ (S : Finset ℕ) (L : ℕ → Finset (Fin (d * R))),
        IsTValidLabeling d R t g S L → (S.card : ℝ) < c * (g.vertices : ℝ) := by
  have hVpos : (0 : ℝ) < (g.vertices : ℝ) := by exact_mod_cast hg
  have hne := isatVal_set_nonempty d R t g
  have hfin := isatVal_set_finite d R t g
  constructor
  · intro hlt S L hval
    have hle : (S.card : ℝ) / (g.vertices : ℝ) ≤ isatVal d R t g :=
      le_csSup hfin.bddAbove ⟨S, L, hval, rfl⟩
    exact (div_lt_iff₀ hVpos).mp (hle.trans_lt hlt)
  · intro hall
    obtain ⟨S, L, hval, heq⟩ := hne.csSup_mem hfin
    change sSup _ < c
    rw [heq]
    exact (div_lt_iff₀ hVpos).mpr (hall S L hval)

/-- The **`d`-to-`d` Label Cover** gap problem with alphabet `Fin (d * R)`, list-size parameter `t`,
and soundness threshold `ε` (Conjecture 4). Instances are well-formed loopless constraint graphs. -/
noncomputable def GapDToDLabelCover (d R t : ℕ) (ε : ℝ) :
    PromiseProblem (Encoded.Graph (DToDConstraint d R)) where
  yes := {g | g.WellFormed ∧ 0 < g.vertices ∧ (∀ e ∈ g.edges, e.src ≠ e.dst) ∧
    (g.toGraph (dToDEval d R)).Satisfiable}
  no := {g | g.WellFormed ∧ 0 < g.vertices ∧ (∀ e ∈ g.edges, e.src ≠ e.dst) ∧
    0 < t ∧ isatVal d R t g < min ε 1}
  disjoint := Set.disjoint_left.mpr fun g hyes hno => by
    obtain ⟨_, hV, _, ⟨σ, hσ⟩⟩ := hyes
    obtain ⟨_, _, _, ht, hlt⟩ := hno
    have hvalid : IsTValidLabeling d R t g (Finset.range g.vertices) (fun v => {σ v}) := by
      refine ⟨Finset.Subset.rfl, fun _ _ => by simp; omega, fun e he _ _ => ?_⟩
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp he
      have hsat := hσ i
      simp only [ConstraintGraph.Satisfies, Encoded.Graph.toGraph, hi] at hsat
      exact ⟨σ e.src, Finset.mem_singleton_self _, σ e.dst, Finset.mem_singleton_self _, hsat⟩
    have hlt' := (isatVal_lt_iff hV).mp hlt (Finset.range g.vertices) (fun v => {σ v}) hvalid
    rw [Finset.card_range] at hlt'
    have hVpos : (0 : ℝ) < (g.vertices : ℝ) := by exact_mod_cast hV
    have hmin : min ε 1 ≤ 1 := min_le_right _ _
    nlinarith

theorem mem_yes_GapDToDLabelCover {d R t : ℕ} {ε : ℝ}
    {g : Encoded.Graph (DToDConstraint d R)} :
    g ∈ (GapDToDLabelCover d R t ε).yes ↔
      g.WellFormed ∧ 0 < g.vertices ∧ (∀ e ∈ g.edges, e.src ≠ e.dst) ∧
        (g.toGraph (dToDEval d R)).Satisfiable :=
  Iff.rfl

theorem mem_no_GapDToDLabelCover {d R t : ℕ} {ε : ℝ}
    {g : Encoded.Graph (DToDConstraint d R)} :
    g ∈ (GapDToDLabelCover d R t ε).no ↔
      g.WellFormed ∧ 0 < g.vertices ∧ (∀ e ∈ g.edges, e.src ≠ e.dst) ∧
        0 < t ∧ isatVal d R t g < min ε 1 :=
  Iff.rfl

/-- **Conjecture 4 (`d`-to-`d` Conjecture)**: for every `ε ∈ (0, 1)` and `t > 0`, there exists
`R > 0` such that `GapDToDLabelCover d R t ε` is NP-hard. Stated as an explicit `Prop` hypothesis.
-/
@[expose] def DToDConjecture (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ t : ℕ, 0 < t → ∃ R : ℕ, 0 < R ∧
    PromiseProblem.NPHard (Encoded.Graph.encoding (encFinite (DToDConstraint d R)))
      (GapDToDLabelCover d R t ε)

/-! ### Polynomial-time reduction: Conjecture 3 → Conjecture 4 -/

private theorem exists_perm_of_isExactDTo1 {d R : ℕ} (hd : 0 < d)
    {π : Fin (d * R) → Fin R} (hπ : IsExactDTo1 d R π) :
    ∃ σ : Equiv.Perm (Fin (d * R)),
      ∀ x : Fin (d * R), π (σ x) = ⟨x.1 / d, div_d_lt_R x⟩ := by
  classical
  have hfib (b : Fin R) :
      Nonempty (Fin d ≃ ↥(Finset.univ.filter fun a : Fin (d * R) => π a = b)) := by
    have hcard : Fintype.card ↥(Finset.univ.filter fun a : Fin (d * R) => π a = b) = d := by
      rw [Fintype.card_coe]; exact hπ b
    exact ⟨(Fintype.equivFinOfCardEq hcard).symm⟩
  let e (b : Fin R) : Fin d ≃ ↥(Finset.univ.filter fun a : Fin (d * R) => π a = b) :=
    Classical.choice (hfib b)
  let f : Fin (d * R) → Fin (d * R) := fun x =>
    (e ⟨x.1 / d, div_d_lt_R x⟩ ⟨x.1 % d, Nat.mod_lt _ hd⟩).1
  have hf_val (x : Fin (d * R)) : π (f x) = ⟨x.1 / d, div_d_lt_R x⟩ :=
    (Finset.mem_filter.mp (e ⟨x.1 / d, div_d_lt_R x⟩ ⟨x.1 % d, Nat.mod_lt _ hd⟩).2).2
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hdiv : x.1 / d = y.1 / d := congrArg Fin.val ((hf_val x).symm.trans
      ((congrArg π hxy).trans (hf_val y)))
    let b : Fin R := ⟨x.1 / d, div_d_lt_R x⟩
    have hb_eq : (⟨y.1 / d, div_d_lt_R y⟩ : Fin R) = b := Fin.ext hdiv.symm
    have hsub : e b ⟨x.1 % d, Nat.mod_lt _ hd⟩ = e b ⟨y.1 % d, Nat.mod_lt _ hd⟩ := by
      apply Subtype.ext
      conv_rhs => rw [← hb_eq]
      exact hxy
    have hmod : x.1 % d = y.1 % d := congrArg Fin.val ((e b).injective hsub)
    exact Fin.ext (by
      have hm1 := Nat.div_add_mod x.1 d
      have hm2 := Nat.div_add_mod y.1 d
      rw [hdiv, hmod] at hm1
      omega)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), hf_val⟩

/-- Choose a canonical permutation aligning the `d`-element fibers of an exact `d`-to-1 projection
`π` with the size-`d` blocks of `Fin (d * R)`. -/
noncomputable def permOfExactDTo1 (d R : ℕ) (hd : 0 < d)
    (π : Fin (d * R) → Fin R) : Equiv.Perm (Fin (d * R)) :=
  @dite _ (IsExactDTo1 d R π) (Classical.propDecidable _)
    (fun h => (exists_perm_of_isExactDTo1 hd h).choose)
    (fun _ => Equiv.refl _)

private theorem permOfExactDTo1_spec {d R : ℕ} (hd : 0 < d)
    {π : Fin (d * R) → Fin R} (hπ : IsExactDTo1 d R π) (x : Fin (d * R)) :
    π (permOfExactDTo1 d R hd π x) = ⟨x.1 / d, div_d_lt_R x⟩ := by
  classical
  simp only [permOfExactDTo1, hπ, ↓reduceDIte]
  exact (exists_perm_of_isExactDTo1 hd hπ).choose_spec x

private theorem dToDEval_permOfExactDTo1_iff {d R : ℕ} (hd : 0 < d)
    {π₁ π₂ : Fin (d * R) → Fin R} (h₁ : IsExactDTo1 d R π₁) (h₂ : IsExactDTo1 d R π₂)
    (a b : Fin (d * R)) :
    dToDEval d R (permOfExactDTo1 d R hd π₁, permOfExactDTo1 d R hd π₂) a b = true ↔
      π₁ a = π₂ b := by
  let σ₁ := permOfExactDTo1 d R hd π₁
  let σ₂ := permOfExactDTo1 d R hd π₂
  have h1 := permOfExactDTo1_spec hd h₁ (σ₁.symm a)
  have h2 := permOfExactDTo1_spec hd h₂ (σ₂.symm b)
  simp only [σ₁, σ₂, Equiv.apply_symm_apply] at h1 h2
  simp only [dToDEval, dToDRel, decide_eq_true_eq]
  rw [h1, h2]
  exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩

/-- Parametric edge-pair expansion helper (keeps constraint encodings abstract for fast
polynomial-time compilation). -/
private def dTo1ExpandGraph {C₁ C₂ : Type} (M : ℕ) (comb : C₁ → C₁ → C₂)
    (g : Encoded.Graph C₁) : Encoded.Graph C₂ where
  vertices := if g.edges.isEmpty then 1 else M * g.edges.length
  edges :=
    if g.edges.isEmpty then []
    else
      g.edges.flatMap fun ea =>
        (g.edges.filter fun eb => ea.dst == eb.dst).flatMap fun eb =>
          (g.edges.zipIdx.filter fun p₁ => p₁.1.src == ea.src).flatMap fun p₁ =>
            (g.edges.zipIdx.filter fun p₂ => p₂.1.src == eb.src).flatMap fun p₂ =>
              (List.finRange M).flatMap fun r₁ =>
                (List.finRange M).flatMap fun r₂ =>
                  if p₁.2 == p₂.2 && r₁ == r₂ then []
                  else [⟨p₁.2 * M + r₁.1, p₂.2 * M + r₂.1, comb ea.constraint eb.constraint⟩]

private theorem computableInPolyTime_dTo1ExpandGraph {C₁ C₂ : Type}
    {enc₁ : C₁ ↪ List Bool} {enc₂ : C₂ ↪ List Bool} (M : ℕ) {comb : C₁ → C₁ → C₂}
    (hcomb : ComputableInPolyTime (fun p : C₁ × C₁ => comb p.1 p.2) (encPair enc₁ enc₁) enc₂) :
    ComputableInPolyTime (dTo1ExpandGraph M comb)
      (Encoded.Graph.encoding enc₁) (Encoded.Graph.encoding enc₂) := by
  let encG := Encoded.Graph.encoding enc₁
  let encE := Encoded.Edge.encoding enc₁
  let encP := encPair encE encUnary
  let encE₂ := Encoded.Edge.encoding enc₂
  unfold dTo1ExpandGraph
  have hcond : ComputableInPolyTime (fun g : Encoded.Graph C₁ => g.edges.isEmpty) encG encBool :=
    (ComputableInPolyTime.listIsEmpty' encE).comp (Encoded.Graph.isPolyTime_edges .id')
  refine Encoded.Graph.isPolyTime_mk
    (hcond.ite (.const 1)
      (ComputableInPolyTime.unary_mul' (.const M)
        ((ComputableInPolyTime.length_list encE).comp (Encoded.Graph.isPolyTime_edges .id'))))
    (hcond.ite (.const []) ?_)
  refine ComputableInPolyTime.flatMapWithInput (Encoded.Graph.isPolyTime_edges .id') ?_
  have h1g : ComputableInPolyTime (fun x : Encoded.Graph C₁ × Encoded.Edge C₁ => x.1)
      (encPair encG encE) encG := .fst encG encE
  have h1a : ComputableInPolyTime (fun x : Encoded.Graph C₁ × Encoded.Edge C₁ => x.2)
      (encPair encG encE) encE := .snd encG encE
  refine ComputableInPolyTime.flatMapWithInput
    (ComputableInPolyTime.filterWithInput (Encoded.Graph.isPolyTime_edges h1g)
      (ComputableInPolyTime.unary_beq
        (Encoded.Edge.isPolyTime_dst (h1a.comp (.fst (encPair encG encE) encE)))
        (Encoded.Edge.isPolyTime_dst (.snd (encPair encG encE) encE)))) ?_
  have h2g := h1g.comp (.fst (encPair encG encE) encE)
  have h2a := h1a.comp (.fst (encPair encG encE) encE)
  have h2b := ComputableInPolyTime.snd (encPair encG encE) encE
  have hzip2 := (ComputableInPolyTime.zipIdx encE).comp (Encoded.Graph.isPolyTime_edges h2g)
  refine ComputableInPolyTime.flatMapWithInput
    (ComputableInPolyTime.filterWithInput hzip2
      (ComputableInPolyTime.unary_beq
        (Encoded.Edge.isPolyTime_src ((ComputableInPolyTime.fst encE encUnary).comp
          (.snd (encPair (encPair encG encE) encE) encP)))
        (Encoded.Edge.isPolyTime_src (h2a.comp (.fst (encPair (encPair encG encE) encE) encP))))) ?_
  have h3g := h2g.comp (.fst (encPair (encPair encG encE) encE) encP)
  have h3a := h2a.comp (.fst (encPair (encPair encG encE) encE) encP)
  have h3b := h2b.comp (.fst (encPair (encPair encG encE) encE) encP)
  have h3p1 := ComputableInPolyTime.snd (encPair (encPair encG encE) encE) encP
  have hzip3 := (ComputableInPolyTime.zipIdx encE).comp (Encoded.Graph.isPolyTime_edges h3g)
  refine ComputableInPolyTime.flatMapWithInput
    (ComputableInPolyTime.filterWithInput hzip3
      (ComputableInPolyTime.unary_beq
        (Encoded.Edge.isPolyTime_src ((ComputableInPolyTime.fst encE encUnary).comp
          (.snd (encPair (encPair (encPair encG encE) encE) encP) encP)))
        (Encoded.Edge.isPolyTime_src
          (h3b.comp (.fst (encPair (encPair (encPair encG encE) encE) encP) encP))))) ?_
  let enc3 := encPair (encPair (encPair encG encE) encE) encP
  have h4a := h3a.comp (.fst enc3 encP)
  have h4b := h3b.comp (.fst enc3 encP)
  have h4i1 := (ComputableInPolyTime.snd encE encUnary).comp (h3p1.comp (.fst enc3 encP))
  have h4i2 := (ComputableInPolyTime.snd encE encUnary).comp (.snd enc3 encP)
  have h4con := hcomb.comp
    ((Encoded.Edge.isPolyTime_constraint h4a).prod (Encoded.Edge.isPolyTime_constraint h4b))
  refine ComputableInPolyTime.flatMapConst (List.finRange M) fun r₁ _ => ?_
  refine ComputableInPolyTime.flatMapConst (List.finRange M) fun r₂ _ => ?_
  have hguard := ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.unary_beq h4i1 h4i2).prod (.const (r₁ == r₂)))
  have hedge4 := Encoded.Edge.isPolyTime_mk
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' h4i1 (.const M))
      (.const r₁.1))
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' h4i2 (.const M))
      (.const r₂.1))
    h4con
  have hsingle := (ComputableInPolyTime.cons encE₂).comp (hedge4.prod (.const []))
  exact hguard.ite (.const []) hsingle

/-- The polynomial-time reduction from a multigraph exact `d`-to-1 Label Cover instance `g` to a
`d`-to-`d` Label Cover instance on `M * |E(g)|` vertices (representing `M` degree-weighted copies
of each left vertex, with `d`-to-`d` constraints between distinct copies sharing a right neighbor).
-/
noncomputable def dTo1ToDToDGraph (d R M : ℕ) (hd : 0 < d) :
    Encoded.Graph (Fin (d * R) → Fin R) → Encoded.Graph (DToDConstraint d R) :=
  dTo1ExpandGraph M
    (fun π₁ π₂ => (permOfExactDTo1 d R hd π₁, permOfExactDTo1 d R hd π₂))

/-- `dTo1ToDToDGraph` is computable in polynomial time for fixed `d`, `R`, `M`. -/
theorem computableInPolyTime_dTo1ToDToDGraph (d R M : ℕ) (hd : 0 < d) :
    ComputableInPolyTime (dTo1ToDToDGraph d R M hd)
      (Encoded.Graph.encoding (encPi (encFinEnum (Fin R))))
      (Encoded.Graph.encoding (encFinite (DToDConstraint d R))) := by
  unfold dTo1ToDToDGraph
  exact computableInPolyTime_dTo1ExpandGraph
    (enc₁ := encPi (Index := Fin (d * R)) (encFinEnum (Fin R)))
    (enc₂ := encFinite (DToDConstraint d R)) M
    (comb := fun π₁ π₂ => (permOfExactDTo1 d R hd π₁, permOfExactDTo1 d R hd π₂))
    (ComputableInPolyTime.of_finite _)

private theorem mem_edges_dTo1ToDToDGraph_iff {d R M : ℕ} (hd : 0 < d)
    {g : Encoded.Graph (Fin (d * R) → Fin R)} (hne : g.edges.isEmpty = false)
    (e : Encoded.Edge (DToDConstraint d R)) :
    e ∈ (dTo1ToDToDGraph d R M hd g).edges ↔
      ∃ ea ∈ g.edges, ∃ eb ∈ g.edges, ea.dst = eb.dst ∧
      ∃ p₁ ∈ g.edges.zipIdx, p₁.1.src = ea.src ∧
      ∃ p₂ ∈ g.edges.zipIdx, p₂.1.src = eb.src ∧
      ∃ (r₁ r₂ : Fin M), (p₁.2 ≠ p₂.2 ∨ r₁ ≠ r₂) ∧
      e = ⟨p₁.2 * M + r₁.1, p₂.2 * M + r₂.1,
        (permOfExactDTo1 d R hd ea.constraint, permOfExactDTo1 d R hd eb.constraint)⟩ := by
  simp only [dTo1ToDToDGraph, dTo1ExpandGraph, hne, Bool.false_eq_true, ↓reduceIte,
    List.mem_flatMap, List.mem_filter, beq_iff_eq, List.mem_finRange, true_and]
  constructor
  · rintro ⟨ea, hea, eb, ⟨heb, hdst⟩, p₁, ⟨hp₁, hs₁⟩, p₂, ⟨hp₂, hs₂⟩, r₁, r₂, hmem⟩
    split_ifs at hmem with hsame
    · cases hmem
    · simp only [Bool.and_eq_true, beq_iff_eq, not_and_or] at hsame
      exact ⟨ea, hea, eb, heb, hdst, p₁, hp₁, hs₁, p₂, hp₂, hs₂, r₁, r₂, hsame,
        List.mem_singleton.mp hmem⟩
  · rintro ⟨ea, hea, eb, heb, hdst, p₁, hp₁, hs₁, p₂, hp₂, hs₂, r₁, r₂, hne', rfl⟩
    refine ⟨ea, hea, eb, ⟨heb, hdst⟩, p₁, ⟨hp₁, hs₁⟩, p₂, ⟨hp₂, hs₂⟩, r₁, r₂, ?_⟩
    have hcond : ¬(p₁.2 == p₂.2 && r₁ == r₂) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq, not_and_or]; exact hne'
    simp [hcond]

private theorem exists_pad_fin {α : Type*} [Nonempty α] {t : ℕ}
    (s : Finset α) (hs : s.card ≤ t) :
    ∃ f : Fin t → α, ∀ a ∈ s, ∃ j : Fin t, f j = a := by
  classical
  let e : Fin s.card ≃ ↥s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let a₀ : α := Classical.arbitrary α
  refine ⟨fun j => if h : j.1 < s.card then (e ⟨j.1, h⟩).1 else a₀, fun a ha => ?_⟩
  let k := e.symm ⟨a, ha⟩
  refine ⟨⟨k.1, lt_of_lt_of_le k.2 hs⟩, ?_⟩
  simp [k, k.2]

private theorem getD_eq_getElem' {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem getElem_mem_zipIdx {α : Type*} (l : List α) (i : ℕ) (hi : i < l.length) :
    (l[i]'hi, i) ∈ l.zipIdx := by
  rw [List.mem_iff_getElem]
  exact ⟨i, by simp [hi], by simp⟩

/-- **Conjecture 3 (multigraph) implies Conjecture 4** (following Dinur–Mossel–Regev):
if the multigraph exact `d`-to-1 Conjecture holds for `d ≥ 1`, then the `d`-to-`d` Conjecture holds
for the same `d`. -/
theorem multigraphExactDTo1Conjecture_imp_dToDConjecture {d : ℕ} (hd : 1 ≤ d)
    (hConj : MultigraphExactDTo1Conjecture d) : DToDConjecture d := by
  intro ε hε0 hε1 t ht
  have hd0 : 0 < d := by omega
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  let ε₁ : ℝ := min (ε / (4 * (t : ℝ) ^ 2)) (1 / 2)
  have hε₁0 : 0 < ε₁ := lt_min (by positivity) (by norm_num)
  have hε₁1 : ε₁ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨R, hR, hhard⟩ := hConj ε₁ hε₁0 hε₁1
  let M : ℕ := Nat.ceil (2 / ε) + 1
  have hM : 0 < M := Nat.succ_pos _
  have hMge : 2 / ε ≤ (M : ℝ) := by
    have h1 : 2 / ε ≤ (Nat.ceil (2 / ε) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 / ε) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_succ _
    exact h1.trans h2
  refine ⟨R, hR, hhard.trans ⟨dTo1ToDToDGraph d R M hd0,
    computableInPolyTime_dTo1ToDToDGraph d R M hd0, ?_, ?_⟩⟩
  · -- Completeness
    intro g ⟨hyes, _, hexact⟩
    by_cases hempty : g.edges.isEmpty = true
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro e he; simp [dTo1ToDToDGraph, dTo1ExpandGraph, hempty] at he
      · simp [dTo1ToDToDGraph, dTo1ExpandGraph, hempty]
      · intro e he; simp [dTo1ToDToDGraph, dTo1ExpandGraph, hempty] at he
      · refine ⟨fun _ => ⟨0, by positivity⟩, fun i => ?_⟩
        have hlen : (dTo1ToDToDGraph d R M hd0 g).edges.length = 0 := by
          simp [dTo1ToDToDGraph, dTo1ExpandGraph, hempty]
        exact absurd i.2 (by omega)
    · have hne : g.edges.isEmpty = false := Bool.eq_false_iff.mpr hempty
      have hlen_pos : 0 < g.edges.length := by
        cases h : g.edges with
        | nil => simp [h] at hne
        | cons _ _ => simp
      obtain ⟨ℓ, r, hsat⟩ := satisfiable_of_yes_gapLabelCover hd0 hR hyes
      refine ⟨?_, ?_, ?_, ?_⟩
      · -- WellFormed
        intro e he
        rw [mem_edges_dTo1ToDToDGraph_iff hd0 hne] at he
        obtain ⟨_, _, _, _, _, p₁, hp₁, _, p₂, hp₂, _, r₁, r₂, _, rfl⟩ := he
        have hi₁ : p₁.2 < g.edges.length := by
          have := List.mem_zipIdx hp₁; omega
        have hi₂ : p₂.2 < g.edges.length := by
          have := List.mem_zipIdx hp₂; omega
        simp only [dTo1ToDToDGraph, dTo1ExpandGraph, hne, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by nlinarith [r₁.2], by nlinarith [r₂.2]⟩
      · simp only [dTo1ToDToDGraph, dTo1ExpandGraph, hne, Bool.false_eq_true, ↓reduceIte]
        positivity
      · -- Loopless
        intro e he heq
        rw [mem_edges_dTo1ToDToDGraph_iff hd0 hne] at he
        obtain ⟨_, _, _, _, _, p₁, _, _, p₂, _, _, r₁, r₂, hdiff, rfl⟩ := he
        dsimp only at heq
        have hdiv : p₁.2 = p₂.2 := by
          have h1 : (p₁.2 * M + r₁.1) / M = p₁.2 := by
            rw [mul_comm p₁.2 M, Nat.mul_add_div hM, Nat.div_eq_of_lt r₁.2, add_zero]
          have h2 : (p₂.2 * M + r₂.1) / M = p₂.2 := by
            rw [mul_comm p₂.2 M, Nat.mul_add_div hM, Nat.div_eq_of_lt r₂.2, add_zero]
          rw [← h1, ← h2, heq]
        have hmod : r₁ = r₂ := Fin.ext (by
          have h1 : (p₁.2 * M + r₁.1) % M = r₁.1 := by
            rw [mul_comm p₁.2 M, Nat.mul_add_mod, Nat.mod_eq_of_lt r₁.2]
          have h2 : (p₂.2 * M + r₂.1) % M = r₂.1 := by
            rw [mul_comm p₂.2 M, Nat.mul_add_mod, Nat.mod_eq_of_lt r₂.2]
          rw [← h1, ← h2, heq])
        exact hdiff.elim (fun h => h hdiv) (fun h => h hmod)
      · -- Satisfiable
        let defaultEdge : Encoded.Edge (Fin (d * R) → Fin R) :=
          g.edges.head (by cases h : g.edges <;> simp_all)
        let τ : ℕ → Fin (d * R) := fun w => ℓ (g.edges.getD (w / M) defaultEdge).src
        refine ⟨τ, fun i => ?_⟩
        have he := (mem_edges_dTo1ToDToDGraph_iff hd0 hne _).mp (List.get_mem _ i)
        obtain ⟨ea, hea, eb, heb, hdst, p₁, hp₁, hs₁, p₂, hp₂, hs₂, r₁, r₂, _, hEq⟩ := he
        simp only [ConstraintGraph.Satisfies, Encoded.Graph.toGraph, hEq]
        have hdiv₁ : (p₁.2 * M + r₁.1) / M = p₁.2 := by
          rw [mul_comm p₁.2 M, Nat.mul_add_div hM, Nat.div_eq_of_lt r₁.2, add_zero]
        have hdiv₂ : (p₂.2 * M + r₂.1) / M = p₂.2 := by
          rw [mul_comm p₂.2 M, Nat.mul_add_div hM, Nat.div_eq_of_lt r₂.2, add_zero]
        have hget₁ : g.edges.getD p₁.2 defaultEdge = p₁.1 := by
          obtain ⟨_, hlt, heq⟩ := List.mem_zipIdx hp₁
          rw [getD_eq_getElem' _ _ _ (by omega)]
          simpa using heq.symm
        have hget₂ : g.edges.getD p₂.2 defaultEdge = p₂.1 := by
          obtain ⟨_, hlt, heq⟩ := List.mem_zipIdx hp₂
          rw [getD_eq_getElem' _ _ _ (by omega)]
          simpa using heq.symm
        dsimp only [τ]
        rw [hdiv₁, hdiv₂, hget₁, hget₂, hs₁, hs₂]
        rw [dToDEval_permOfExactDTo1_iff hd0 (hexact ea hea) (hexact eb heb)]
        rw [hsat ea hea, hsat eb heb, hdst]
  · -- Soundness
    intro g ⟨hno, _, hexact⟩
    have hlen_pos : 0 < g.edges.length := edges_nonempty_of_no_gapLabelCover hno
    have hne : g.edges.isEmpty = false := by
      cases h : g.edges with
      | nil => simp [h] at hlen_pos
      | cons _ _ => rfl
    let G' := dTo1ToDToDGraph d R M hd0 g
    have hV' : G'.vertices = M * g.edges.length := by
      simp [G', dTo1ToDToDGraph, dTo1ExpandGraph, hne]
    have hV'pos : 0 < G'.vertices := by rw [hV']; positivity
    refine ⟨?_, hV'pos, ?_, ht, ?_⟩
    · -- WellFormed
      intro e he
      rw [mem_edges_dTo1ToDToDGraph_iff hd0 hne] at he
      obtain ⟨_, _, _, _, _, p₁, hp₁, _, p₂, hp₂, _, r₁, r₂, _, rfl⟩ := he
      have hi₁ : p₁.2 < g.edges.length := by have := List.mem_zipIdx hp₁; omega
      have hi₂ : p₂.2 < g.edges.length := by have := List.mem_zipIdx hp₂; omega
      rw [hV']
      exact ⟨by nlinarith [r₁.2], by nlinarith [r₂.2]⟩
    · -- Loopless
      intro e he heq
      rw [mem_edges_dTo1ToDToDGraph_iff hd0 hne] at he
      obtain ⟨_, _, _, _, _, p₁, _, _, p₂, _, _, r₁, r₂, hdiff, rfl⟩ := he
      dsimp only at heq
      have hdiv : p₁.2 = p₂.2 := by
        have h1 : (p₁.2 * M + r₁.1) / M = p₁.2 := by
          rw [mul_comm p₁.2 M, Nat.mul_add_div hM, Nat.div_eq_of_lt r₁.2, add_zero]
        have h2 : (p₂.2 * M + r₂.1) / M = p₂.2 := by
          rw [mul_comm p₂.2 M, Nat.mul_add_div hM, Nat.div_eq_of_lt r₂.2, add_zero]
        rw [← h1, ← h2, heq]
      have hmod : r₁ = r₂ := Fin.ext (by
        have h1 : (p₁.2 * M + r₁.1) % M = r₁.1 := by
          rw [mul_comm p₁.2 M, Nat.mul_add_mod, Nat.mod_eq_of_lt r₁.2]
        have h2 : (p₂.2 * M + r₂.1) % M = r₂.1 := by
          rw [mul_comm p₂.2 M, Nat.mul_add_mod, Nat.mod_eq_of_lt r₂.2]
        rw [← h1, ← h2, heq])
      exact hdiff.elim (fun h => h hdiv) (fun h => h hmod)
    · -- isatVal d R t G' < min ε 1 = ε
      rw [min_eq_left hε1.le, isatVal_lt_iff hV'pos]
      intro S L hvalid
      by_contra hge
      push Not at hge
      classical
      let defaultEdge : Encoded.Edge (Fin (d * R) → Fin R) :=
        g.edges.head (by cases h : g.edges <;> simp_all)
      let srcOf (w : ℕ) : ℕ := (g.edges.getD (w / M) defaultEdge).src
      let Su (u : ℕ) : Finset ℕ := S.filter fun w => srcOf w = u
      let Uall : Finset ℕ := (Finset.univ : Finset (Fin g.edges.length)).image
        fun i => (g.edges.get i).src
      let Ugood : Finset ℕ := Uall.filter fun u => 2 ≤ (Su u).card
      have hsrc_mem (w : ℕ) (hw : w ∈ S) : srcOf w ∈ Uall := by
        have hwlt : w < M * g.edges.length := by
          have := Finset.mem_range.mp (hvalid.1 hw); rwa [hV'] at this
        have hdiv : w / M < g.edges.length := Nat.div_lt_of_lt_mul hwlt
        refine Finset.mem_image.mpr ⟨⟨w / M, hdiv⟩, Finset.mem_univ _, ?_⟩
        dsimp only [srcOf]
        rw [getD_eq_getElem' _ _ _ hdiv]
        rfl
      have hpart : S.card = ∑ u ∈ Uall, (Su u).card := by
        simpa [Su] using Finset.card_eq_sum_card_fiberwise (f := srcOf) hsrc_mem
      -- Upper bound |Su u| ≤ M * deg_g(u)
      let deg (u : ℕ) : ℕ :=
        (Finset.univ.filter fun i : Fin g.edges.length => (g.edges.get i).src = u).card
      have hSu_le (u : ℕ) : (Su u).card ≤ M * deg u := by
        have hinj : (Su u).card ≤
            ((Finset.univ.filter fun i : Fin g.edges.length => (g.edges.get i).src = u) ×ˢ
              (Finset.univ : Finset (Fin M))).card := by
          refine Finset.card_le_card_of_injOn
            (fun w => (if hlt : w / M < g.edges.length then ⟨w / M, hlt⟩ else ⟨0, hlen_pos⟩,
              ⟨w % M, Nat.mod_lt _ hM⟩))
            (fun w hw => ?_) (fun w₁ hw₁ w₂ hw₂ heq => ?_)
          · have hwS : w ∈ S := (Finset.mem_filter.mp hw).1
            have hwsrc : srcOf w = u := (Finset.mem_filter.mp hw).2
            have hwlt : w < M * g.edges.length := by
              have := Finset.mem_range.mp (hvalid.1 hwS); rwa [hV'] at this
            have hdiv : w / M < g.edges.length := Nat.div_lt_of_lt_mul hwlt
            refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              Finset.mem_univ _⟩
            simp only [hdiv, ↓reduceDIte]
            have : (g.edges.get ⟨w / M, hdiv⟩).src = srcOf w := by
              dsimp only [srcOf]; rw [getD_eq_getElem' _ _ _ hdiv]; rfl
            rw [this, hwsrc]
          · have hlt₁ : w₁ / M < g.edges.length := by
              have := Finset.mem_range.mp (hvalid.1 (Finset.mem_filter.mp hw₁).1)
              rw [hV'] at this; exact Nat.div_lt_of_lt_mul this
            have hlt₂ : w₂ / M < g.edges.length := by
              have := Finset.mem_range.mp (hvalid.1 (Finset.mem_filter.mp hw₂).1)
              rw [hV'] at this; exact Nat.div_lt_of_lt_mul this
            have h1 : w₁ / M = w₂ / M := by
              have := congrArg (fun p => p.1.1) heq
              simpa [hlt₁, hlt₂] using this
            have h2 : w₁ % M = w₂ % M := congrArg (fun p => p.2.1) heq
            have hm1 := Nat.div_add_mod w₁ M
            have hm2 := Nat.div_add_mod w₂ M
            rw [h1, h2] at hm1
            omega
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm] at hinj
        exact hinj
      -- Split sum over Uall into Ugood and Uall \ Ugood
      have hbad_le : ∑ u ∈ Uall.filter (fun u => ¬(2 ≤ (Su u).card)), (Su u).card ≤
          g.edges.length := by
        calc ∑ u ∈ Uall.filter (fun u => ¬(2 ≤ (Su u).card)), (Su u).card
            ≤ ∑ _u ∈ Uall.filter (fun u => ¬(2 ≤ (Su u).card)), 1 :=
              Finset.sum_le_sum fun u hu => by have := (Finset.mem_filter.mp hu).2; omega
          _ = (Uall.filter (fun u => ¬(2 ≤ (Su u).card))).card := by simp
          _ ≤ Uall.card := Finset.card_filter_le _ _
          _ ≤ g.edges.length := Finset.card_image_le.trans (by simp)
      have hgood_sum : S.card ≤ M * (∑ u ∈ Ugood, deg u) + g.edges.length := by
        rw [hpart, ← Finset.sum_filter_add_sum_filter_not Uall (fun u => 2 ≤ (Su u).card)]
        have h1 : ∑ u ∈ Ugood, (Su u).card ≤ M * ∑ u ∈ Ugood, deg u := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun u _ => hSu_le u
        exact Nat.add_le_add h1 hbad_le
      have hgood_edges_eq : ∑ u ∈ Ugood, deg u =
          (Finset.univ.filter fun i : Fin g.edges.length => (g.edges.get i).src ∈ Ugood).card := by
        have hpart' := Finset.card_eq_sum_card_fiberwise
          (s := Finset.univ.filter fun i : Fin g.edges.length => (g.edges.get i).src ∈ Ugood)
          (t := Ugood) (f := fun i : Fin g.edges.length => (g.edges.get i).src)
          (fun i hi => (Finset.mem_filter.mp hi).2)
        rw [hpart']
        refine Finset.sum_congr rfl fun u hu => ?_
        dsimp only [deg]
        congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨h ▸ hu, h⟩, fun h => h.2⟩
      -- Deduce at least (ε / 2) * |E| edges have src ∈ Ugood
      let Egood := Finset.univ.filter fun i : Fin g.edges.length => (g.edges.get i).src ∈ Ugood
      have hEgood_ge : (ε / 2) * (g.edges.length : ℝ) ≤ (Egood.card : ℝ) := by
        have h1 : (S.card : ℝ) ≤ (M : ℝ) * (Egood.card : ℝ) + (g.edges.length : ℝ) := by
          rw [← hgood_edges_eq]; exact_mod_cast hgood_sum
        have h2 : ε * ((M : ℝ) * (g.edges.length : ℝ)) ≤ (S.card : ℝ) := by
          rwa [hV', Nat.cast_mul] at hge
        have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
        have h2le : (2 : ℝ) ≤ (M : ℝ) * ε := (div_le_iff₀ hε0).mp hMge
        have hEpos : (0 : ℝ) < (g.edges.length : ℝ) := by exact_mod_cast hlen_pos
        nlinarith
      -- Pick two distinct vertices w₁ u ≠ w₂ u in Su u for every u ∈ Ugood
      have htwo (u : ℕ) (hu : u ∈ Ugood) : ∃ p : ℕ × ℕ, p.1 ∈ Su u ∧ p.2 ∈ Su u ∧ p.1 ≠ p.2 := by
        have hcard2 : 1 < (Su u).card := by
          have := (Finset.mem_filter.mp hu).2; omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard2
        exact ⟨(a, b), ha, hb, hab⟩
      let w₁ (u : ℕ) : ℕ := if h : u ∈ Ugood then (htwo u h).choose.1 else 0
      let w₂ (u : ℕ) : ℕ := if h : u ∈ Ugood then (htwo u h).choose.2 else 0
      have hw₁_mem {u : ℕ} (hu : u ∈ Ugood) : w₁ u ∈ Su u := by
        simp only [w₁, hu, ↓reduceDIte]; exact (htwo u hu).choose_spec.1
      have hw₂_mem {u : ℕ} (hu : u ∈ Ugood) : w₂ u ∈ Su u := by
        simp only [w₂, hu, ↓reduceDIte]; exact (htwo u hu).choose_spec.2.1
      have hw_ne {u : ℕ} (hu : u ∈ Ugood) : w₁ u ≠ w₂ u := by
        simp only [w₁, w₂, hu, ↓reduceDIte]; exact (htwo u hu).choose_spec.2.2
      -- Define list labelings LX and LY of size ≤ t
      let LX (u : ℕ) : Finset (Fin (d * R)) := if u ∈ Ugood then L (w₁ u) else ∅
      let hasGoodDst (y : ℕ) : Prop := ∃ e ∈ g.edges, e.src ∈ Ugood ∧ e.dst = y
      let LY (y : ℕ) : Finset (Fin R) :=
        if h : hasGoodDst y then (L (w₂ h.choose.src)).image h.choose.constraint else ∅
      have hLX_card (u : ℕ) : (LX u).card ≤ t := by
        dsimp only [LX]
        split_ifs with hu
        · exact hvalid.2.1 (w₁ u) (Finset.mem_filter.mp (hw₁_mem hu)).1
        · simp
      have hLY_card (y : ℕ) : (LY y).card ≤ t := by
        dsimp only [LY]
        split_ifs with hy
        · exact Finset.card_image_le.trans
            (hvalid.2.1 (w₂ hy.choose.src)
              (Finset.mem_filter.mp (hw₂_mem hy.choose_spec.2.1)).1)
        · simp
      -- Every good edge is satisfied by some pair in LX × LY
      have hgood_sat (i : Fin g.edges.length) (hi : i ∈ Egood) :
          ∃ a ∈ LX (g.edges.get i).src, ∃ b ∈ LY (g.edges.get i).dst,
            (g.edges.get i).constraint a = b := by
        let ea := g.edges.get i
        have hea : ea ∈ g.edges := List.get_mem _ i
        have hu : ea.src ∈ Ugood := (Finset.mem_filter.mp hi).2
        have hy : hasGoodDst ea.dst := ⟨ea, hea, hu, rfl⟩
        let eb := hy.choose
        have heb : eb ∈ g.edges := hy.choose_spec.1
        have hu' : eb.src ∈ Ugood := hy.choose_spec.2.1
        have hdst : ea.dst = eb.dst := hy.choose_spec.2.2.symm
        let u₁ := w₁ ea.src
        let u₂ := w₂ eb.src
        have hu₁_Su : u₁ ∈ Su ea.src := hw₁_mem hu
        have hu₂_Su : u₂ ∈ Su eb.src := hw₂_mem hu'
        have hu₁_S : u₁ ∈ S := (Finset.mem_filter.mp hu₁_Su).1
        have hu₂_S : u₂ ∈ S := (Finset.mem_filter.mp hu₂_Su).1
        have hu₁_ne_u₂ : u₁ ≠ u₂ := by
          by_cases hsrc : ea.src = eb.src
          · dsimp only [u₁, u₂]; rw [← hsrc]; exact hw_ne hu
          · intro heq
            have h1 := (Finset.mem_filter.mp hu₁_Su).2
            have h2 := (Finset.mem_filter.mp hu₂_Su).2
            rw [heq] at h1
            exact hsrc (h1.symm.trans h2)
        -- Show edge (u₁, u₂, (σ ea, σ eb)) is in G'.edges
        have hu₁_lt : u₁ < M * g.edges.length := by
          have := Finset.mem_range.mp (hvalid.1 hu₁_S); rwa [hV'] at this
        have hu₂_lt : u₂ < M * g.edges.length := by
          have := Finset.mem_range.mp (hvalid.1 hu₂_S); rwa [hV'] at this
        have hi₁_lt : u₁ / M < g.edges.length := Nat.div_lt_of_lt_mul hu₁_lt
        have hi₂_lt : u₂ / M < g.edges.length := Nat.div_lt_of_lt_mul hu₂_lt
        have hedge_mem : (⟨u₁, u₂,
            (permOfExactDTo1 d R hd0 ea.constraint,
             permOfExactDTo1 d R hd0 eb.constraint)⟩ :
            Encoded.Edge (DToDConstraint d R)) ∈ G'.edges := by
          rw [mem_edges_dTo1ToDToDGraph_iff hd0 hne]
          refine ⟨ea, hea, eb, heb, hdst,
            (g.edges[u₁ / M]'hi₁_lt, u₁ / M), getElem_mem_zipIdx g.edges (u₁ / M) hi₁_lt, ?_,
            (g.edges[u₂ / M]'hi₂_lt, u₂ / M), getElem_mem_zipIdx g.edges (u₂ / M) hi₂_lt, ?_,
            ⟨u₁ % M, Nat.mod_lt _ hM⟩, ⟨u₂ % M, Nat.mod_lt _ hM⟩, ?_, ?_⟩
          · have h1 := (Finset.mem_filter.mp hu₁_Su).2
            dsimp only [srcOf] at h1
            rwa [getD_eq_getElem' _ _ _ hi₁_lt] at h1
          · have h2 := (Finset.mem_filter.mp hu₂_Su).2
            dsimp only [srcOf] at h2
            rwa [getD_eq_getElem' _ _ _ hi₂_lt] at h2
          · by_contra hsame
            push Not at hsame
            apply hu₁_ne_u₂
            have hdiv : u₁ / M = u₂ / M := hsame.1
            have hmod : u₁ % M = u₂ % M := congrArg Fin.val hsame.2
            have hm1 := Nat.div_add_mod u₁ M
            have hm2 := Nat.div_add_mod u₂ M
            rw [hdiv, hmod] at hm1
            omega
          · congr 1
            · rw [mul_comm]; exact (Nat.div_add_mod u₁ M).symm
            · rw [mul_comm]; exact (Nat.div_add_mod u₂ M).symm
        obtain ⟨a, haL, b, hbL, hsat_ab⟩ := hvalid.2.2 _ hedge_mem hu₁_S hu₂_S
        have heq_ab : ea.constraint a = eb.constraint b :=
          (dToDEval_permOfExactDTo1_iff hd0 (hexact ea hea) (hexact eb heb) a b).mp hsat_ab
        refine ⟨a, ?_, eb.constraint b, ?_, heq_ab⟩
        · change a ∈ LX ea.src
          simp only [LX, hu, ↓reduceIte]
          exact haL
        · change eb.constraint b ∈ LY ea.dst
          simp only [LY, hy, ↓reduceDIte]
          exact Finset.mem_image.mpr ⟨b, hbL, rfl⟩
      -- Pad LX and LY to Fin t-indexed families and average over Fin t × Fin t
      have : Nonempty (Fin (d * R)) := ⟨⟨0, by positivity⟩⟩
      have : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
      choose α hα using fun u => exists_pad_fin (LX u) (hLX_card u)
      choose β hβ using fun y => exists_pad_fin (LY y) (hLY_card y)
      have hcov_card : Egood.card ≤ ∑ pq : Fin t × Fin t,
          (Finset.univ.filter fun i : Fin g.edges.length =>
            (g.edges.get i).constraint (α (g.edges.get i).src pq.1) =
              β (g.edges.get i).dst pq.2).card := by
        calc Egood.card
            = ∑ _i ∈ Egood, 1 := by simp
          _ ≤ ∑ i ∈ Egood, ∑ pq : Fin t × Fin t,
                (if (g.edges.get i).constraint (α (g.edges.get i).src pq.1) =
                    β (g.edges.get i).dst pq.2 then 1 else 0) := by
              refine Finset.sum_le_sum fun i hi => ?_
              obtain ⟨a, ha, b, hb, hab⟩ := hgood_sat i hi
              obtain ⟨p, hp⟩ := hα (g.edges.get i).src a ha
              obtain ⟨q, hq⟩ := hβ (g.edges.get i).dst b hb
              have h1 : 1 ≤ (if (g.edges.get i).constraint (α (g.edges.get i).src p) =
                  β (g.edges.get i).dst q then 1 else 0) := by
                rw [hp, hq]
                simp only [hab, ↓reduceIte, le_refl]
              exact h1.trans (Finset.single_le_sum
                (f := fun pq : Fin t × Fin t =>
                  if (g.edges.get i).constraint (α (g.edges.get i).src pq.1) =
                    β (g.edges.get i).dst pq.2 then 1 else 0)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ (p, q)))
          _ = ∑ pq : Fin t × Fin t, ∑ i ∈ Egood,
                (if (g.edges.get i).constraint (α (g.edges.get i).src pq.1) =
                    β (g.edges.get i).dst pq.2 then 1 else 0) := Finset.sum_comm
          _ ≤ ∑ pq : Fin t × Fin t,
                (Finset.univ.filter fun i : Fin g.edges.length =>
                  (g.edges.get i).constraint (α (g.edges.get i).src pq.1) =
                    β (g.edges.get i).dst pq.2).card := by
              refine Finset.sum_le_sum fun pq _ => ?_
              rw [Finset.sum_boole, Nat.cast_id]
              exact Finset.card_le_card fun i hi => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                exact hi.2
      have hsum_upper : (∑ pq : Fin t × Fin t,
          ((Finset.univ.filter fun i : Fin g.edges.length =>
            (g.edges.get i).constraint (α (g.edges.get i).src pq.1) =
              β (g.edges.get i).dst pq.2).card : ℝ)) ≤
          ((t : ℝ) ^ 2) * (ε₁ * (g.edges.length : ℝ)) := by
        calc ∑ pq : Fin t × Fin t,
              ((Finset.univ.filter fun i : Fin g.edges.length =>
                (g.edges.get i).constraint (α (g.edges.get i).src pq.1) =
                  β (g.edges.get i).dst pq.2).card : ℝ)
            ≤ ∑ _pq : Fin t × Fin t, (ε₁ * (g.edges.length : ℝ)) :=
              Finset.sum_le_sum fun pq _ =>
                card_satEdges_le_of_no_gapLabelCover hno (fun u => α u pq.1) (fun y => β y pq.2)
          _ = ((t : ℝ) ^ 2) * (ε₁ * (g.edges.length : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
                nsmul_eq_mul, Nat.cast_mul, sq]
      have hcovR : (Egood.card : ℝ) ≤ ((t : ℝ) ^ 2) * (ε₁ * (g.edges.length : ℝ)) := by
        have h1 : (Egood.card : ℝ) ≤ ∑ pq : Fin t × Fin t,
            ((Finset.univ.filter fun i : Fin g.edges.length =>
              (g.edges.get i).constraint (α (g.edges.get i).src pq.1) =
                β (g.edges.get i).dst pq.2).card : ℝ) := by exact_mod_cast hcov_card
        exact h1.trans hsum_upper
      have hε₁_le : ε₁ ≤ ε / (4 * (t : ℝ) ^ 2) := min_le_left _ _
      have hEpos : (0 : ℝ) < (g.edges.length : ℝ) := by exact_mod_cast hlen_pos
      have ht2pos : (0 : ℝ) < (t : ℝ) ^ 2 := by positivity
      have hcontra : ((t : ℝ) ^ 2) * (ε₁ * (g.edges.length : ℝ)) ≤
          (ε / 4) * (g.edges.length : ℝ) := by
        have h1 : (t : ℝ) ^ 2 * ε₁ ≤ ε / 4 := by
          have := mul_le_mul_of_nonneg_left hε₁_le ht2pos.le
          have hsimp : (t : ℝ) ^ 2 * (ε / (4 * (t : ℝ) ^ 2)) = ε / 4 := by
            field_simp [ht2pos.ne']
          linarith
        nlinarith
      have hpos : (0 : ℝ) < ε * (g.edges.length : ℝ) := mul_pos hε0 hEpos
      linarith

/-- **Conjecture 3 (simple graph) implies Conjecture 4**. -/
theorem exactDTo1Conjecture_imp_dToDConjecture {d : ℕ} (hd : 1 ≤ d)
    (hConj : ExactDTo1Conjecture d) : DToDConjecture d :=
  multigraphExactDTo1Conjecture_imp_dToDConjecture hd (exactDTo1Conjecture_imp_multigraph hConj)

end Papers.lipics_icalp_2020_62
