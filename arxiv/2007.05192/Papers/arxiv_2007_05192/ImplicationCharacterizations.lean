module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Ellerman, "Negation and Implication
   in Partition Logic", arXiv:2007.05192 (v1), https://arxiv.org/abs/2007.05192. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2007_05192.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.FinCases

/-!
# Three Equivalent Characterizations of Partition Implication

Formalization under standard Lean axioms of the three equivalent characterizations of partition
implication `partImp`: the adjunctive characterization via ditset inclusion, the graph-theoretic
characterization via connected components of truth-labelled graphs (together with the four-point
example on `Fin 4`), and the ditset characterization via the partition-theoretic interior operator
(together with the `Fin 3` counterexample showing that ditset intersection need not be a ditset,
and the ditset formulas for join and meet).

## Main declarations

- `dit_inter_subset_dit_iff_le_partImp`, `isPartitionRel_sUnion`, `dit_partImp_eq_sUnion`,
  `partImp_eq_ofPartitionRel_sUnion`: adjunctive characterization of `partImp`.
- `boolOpGraph`, `graphBoolOp`, `impGraph`, `boolOpGraph_imp_eq_impGraph`,
  `reachable_impGraph_iff`, `ofSetoid_reachableSetoid_impGraph_eq`, `graphBoolOp_imp_eq_partImp`,
  `exSigma4`, `exPi4`, `exImp4`, `partImp_exSigma4_exPi4`, `impGraph_exSigma4_exPi4_adj_iff`,
  `ofSetoid_reachableSetoid_impGraph_exSigma4_exPi4`: graph-theoretic definition of Boolean
  partition operations and the four-element example.
- `equivClosure`, `equivClosure_eq_sInter`, `relInterior`, `isPartitionRel_relInterior`,
  `relInterior_subset`, `subset_relInterior_iff_of_isPartitionRel`,
  `not_isPartitionRel_dit_inter_fin3`, `dit_partImp_eq_relInterior`,
  `partImp_eq_ofPartitionRel_relInterior`, `dit_sup_eq_union`, `dit_inf_eq_relInterior_inter`,
  `inf_eq_ofPartitionRel_relInterior`: partition-interior operator, `Fin 3` ditset-intersection
  counterexample, and ditset formulations of implication, join, and meet.

## Source correspondence

- `Negation-implicationInPartitionLogic2.tex` (`arXiv:2007.05192v1`):
  - Section 4.1 (lines 332–369): adjunctive characterization `dit τ ∩ dit σ ⊆ dit π ↔ τ ≤ σ ⇒ π`.
  - Section 4.2 (lines 370–438, Example 2, Figure 2): graph-theoretic construction `G(σ ⇒ π)` and
    four-point example `U = {a, b, c, d}`.
  - Section 4.3 (lines 439–483): partition-interior operator `int(S)` and ditset definitions of
    implication, join, and meet.
-/

public section

namespace Papers.arxiv_2007_05192

universe u

section AdjunctiveImplication

variable {U : Type u}

/-- Adjunctive characterization of partition implication:
`dit τ ∩ dit σ ⊆ dit π` if and only if `τ ≤ partImp σ π`. -/
theorem dit_inter_subset_dit_iff_le_partImp (τ σ π : (Setoid.Partitions U)ᵒᵈ) :
    dit τ ∩ dit σ ⊆ dit π ↔ τ ≤ partImp σ π := by
  refine ⟨fun hsub ↦ ?_, fun hle p ⟨hpτ, hpσ⟩ ↦ ?_⟩
  · rw [le_iff_toSetoid_le]
    intro u v huv
    rcases (toSetoid_partImp_iff σ π u v).mp huv with rfl | ⟨huvπ, x, huxπ, huxσ⟩
    · exact (toSetoid τ).refl' u
    · by_contra huvτ
      by_cases huxτ : toSetoid τ u x
      · have hxvτ : ¬ toSetoid τ x v :=
          fun hxvτ ↦ huvτ ((toSetoid τ).trans' huxτ hxvτ)
        have hxvπ : toSetoid π x v :=
          (toSetoid π).trans' ((toSetoid π).symm' huxπ) huvπ
        by_cases hxvσ : toSetoid σ x v
        · have huvσ : ¬ toSetoid σ u v :=
            fun huvσ ↦ huxσ ((toSetoid σ).trans' huvσ ((toSetoid σ).symm' hxvσ))
          have huv_mem : (u, v) ∈ dit π :=
            hsub ⟨mem_dit_iff_not_toSetoid.mpr huvτ, mem_dit_iff_not_toSetoid.mpr huvσ⟩
          exact (mem_dit_iff_not_toSetoid.mp huv_mem) huvπ
        · have hxv_mem : (x, v) ∈ dit π :=
            hsub ⟨mem_dit_iff_not_toSetoid.mpr hxvτ, mem_dit_iff_not_toSetoid.mpr hxvσ⟩
          exact (mem_dit_iff_not_toSetoid.mp hxv_mem) hxvπ
      · have hux_mem : (u, x) ∈ dit π :=
          hsub ⟨mem_dit_iff_not_toSetoid.mpr huxτ, mem_dit_iff_not_toSetoid.mpr huxσ⟩
        exact (mem_dit_iff_not_toSetoid.mp hux_mem) huxπ
  · by_contra hpπ
    have hpi : toSetoid π p.1 p.2 := by
      simpa [mem_dit_iff_not_toSetoid] using hpπ
    have himp : toSetoid (partImp σ π) p.1 p.2 :=
      (toSetoid_partImp_iff σ π p.1 p.2).mpr
        (Or.inr ⟨hpi, p.2, hpi, mem_dit_iff_not_toSetoid.mp hpσ⟩)
    exact (mem_dit_iff_not_toSetoid.mp hpτ) ((le_iff_toSetoid_le.mp hle) himp)

/-- Arbitrary unions of partition relations are partition relations (dually, arbitrary
intersections of equivalence relations are equivalence relations). -/
theorem isPartitionRel_sUnion {𝒮 : Set (Set (U × U))} (h𝒮 : ∀ R ∈ 𝒮, IsPartitionRel R) :
    IsPartitionRel (⋃₀ 𝒮) := by
  rw [isPartitionRel_iff]
  refine ⟨fun u ⟨R, hR𝒮, huu⟩ ↦ (isPartitionRel_iff.mp (h𝒮 R hR𝒮)).1 u huu, ?_, ?_⟩
  · rintro u v ⟨R, hR𝒮, huv⟩
    exact ⟨R, hR𝒮, (isPartitionRel_iff.mp (h𝒮 R hR𝒮)).2.1 u v huv⟩
  · rintro u v ⟨R, hR𝒮, huv⟩ a
    rcases (isPartitionRel_iff.mp (h𝒮 R hR𝒮)).2.2 u v huv a with hua | hav
    · exact Or.inl ⟨R, hR𝒮, hua⟩
    · exact Or.inr ⟨R, hR𝒮, hav⟩

/-- Union-of-ditsets characterization of partition implication:
`dit (partImp σ π)` is the union of all `dit τ` satisfying `dit τ ∩ dit σ ⊆ dit π`. -/
theorem dit_partImp_eq_sUnion (σ π : (Setoid.Partitions U)ᵒᵈ) :
    dit (partImp σ π) =
      ⋃₀ {R : Set (U × U) | ∃ τ : (Setoid.Partitions U)ᵒᵈ, R = dit τ ∧ dit τ ∩ dit σ ⊆ dit π} := by
  ext p
  simp only [Set.mem_sUnion, Set.mem_ofPred_eq]
  refine ⟨fun hp ↦ ⟨dit (partImp σ π),
      ⟨partImp σ π, rfl, (dit_inter_subset_dit_iff_le_partImp _ σ π).mpr le_rfl⟩, hp⟩, ?_⟩
  rintro ⟨R, ⟨τ, rfl, hsub⟩, hpτ⟩
  exact le_iff_dit_subset.mp ((dit_inter_subset_dit_iff_le_partImp τ σ π).mp hsub) hpτ

/-- Partition implication recovered directly from the union of all `dit τ` satisfying
`dit τ ∩ dit σ ⊆ dit π`. -/
theorem partImp_eq_ofPartitionRel_sUnion (σ π : (Setoid.Partitions U)ᵒᵈ) :
    partImp σ π =
      ofPartitionRel
        (⋃₀ {R : Set (U × U) |
          ∃ τ : (Setoid.Partitions U)ᵒᵈ, R = dit τ ∧ dit τ ∩ dit σ ⊆ dit π})
        (isPartitionRel_sUnion fun _ ⟨τ, hR, _⟩ ↦ hR ▸ isPartitionRel_dit τ) := by
  rw [← dit_inj, dit_ofPartitionRel, dit_partImp_eq_sUnion]

end AdjunctiveImplication

section GraphTheoreticImplication

variable {U : Type u}

/-- Graph `G(σ # π)` on `U` associated to a binary Boolean truth function `op : Bool → Bool → Bool`
and partitions `σ, π`: an edge `{u, v}` (`u ≠ v`) is retained precisely when `op` evaluates to
`false` (`F_{σ # π}`) on the distinction truth values of `(u, v)` in `σ` and `π`. -/
def boolOpGraph (op : Bool → Bool → Bool) (σ π : (Setoid.Partitions U)ᵒᵈ) : SimpleGraph U where
  Adj u v :=
    u ≠ v ∧
      op (@decide ((u, v) ∈ dit σ) (Classical.propDecidable _))
        (@decide ((u, v) ∈ dit π) (Classical.propDecidable _)) = false
  symm := ⟨fun u v h ↦ by
    have hdσ : ((u, v) ∈ dit σ) ↔ ((v, u) ∈ dit σ) := by
      simp only [mem_dit_iff_not_toSetoid]
      exact ⟨fun hne hvu ↦ hne ((toSetoid σ).symm' hvu), fun hne huv ↦ hne ((toSetoid σ).symm' huv)⟩
    have hdπ : ((u, v) ∈ dit π) ↔ ((v, u) ∈ dit π) := by
      simp only [mem_dit_iff_not_toSetoid]
      exact ⟨fun hne hvu ↦ hne ((toSetoid π).symm' hvu), fun hne huv ↦ hne ((toSetoid π).symm' huv)⟩
    refine ⟨h.1.symm, ?_⟩
    exact (congrArg₂ op (decide_eq_decide.mpr hdσ) (decide_eq_decide.mpr hdπ)).symm.trans h.2⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional characterization of adjacency in `boolOpGraph`. -/
@[simp, grind =]
theorem boolOpGraph_adj_iff (op : Bool → Bool → Bool) (σ π : (Setoid.Partitions U)ᵒᵈ) (u v : U) :
    (boolOpGraph op σ π).Adj u v ↔
      u ≠ v ∧
        op (@decide ((u, v) ∈ dit σ) (Classical.propDecidable _))
          (@decide ((u, v) ∈ dit π) (Classical.propDecidable _)) = false :=
  Iff.rfl

/-- Partition `σ # π` defined via the connected components of `boolOpGraph op σ π`. -/
def graphBoolOp (op : Bool → Bool → Bool) (σ π : (Setoid.Partitions U)ᵒᵈ) :
    (Setoid.Partitions U)ᵒᵈ :=
  ofSetoid (boolOpGraph op σ π).reachableSetoid

/-- Definitional unfolding of `graphBoolOp`. -/
theorem graphBoolOp_def (op : Bool → Bool → Bool) (σ π : (Setoid.Partitions U)ᵒᵈ) :
    graphBoolOp op σ π = ofSetoid (boolOpGraph op σ π).reachableSetoid :=
  (rfl)

/-- Implication graph `G(σ ⇒ π)` on `U`: retains precisely the links labelled `(T_σ, F_π)`, i.e.,
distinct pairs `(u, v)` distinguished by `σ` and undistinguished by `π`. -/
def impGraph (σ π : (Setoid.Partitions U)ᵒᵈ) : SimpleGraph U where
  Adj u v := u ≠ v ∧ (u, v) ∈ dit σ ∧ (u, v) ∈ indit π
  symm := ⟨fun _ _ h ↦ by
    refine ⟨h.1.symm, ?_, ?_⟩
    · rw [mem_dit_iff_not_toSetoid] at h ⊢
      exact fun hvu ↦ h.2.1 ((toSetoid σ).symm' hvu)
    · rw [mem_indit_iff_toSetoid] at h ⊢
      exact (toSetoid π).symm' h.2.2⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional characterization of adjacency in `impGraph`. -/
@[simp, grind =]
theorem impGraph_adj_iff (σ π : (Setoid.Partitions U)ᵒᵈ) (u v : U) :
    (impGraph σ π).Adj u v ↔ u ≠ v ∧ (u, v) ∈ dit σ ∧ (u, v) ∈ indit π :=
  Iff.rfl

/-- Specializing `boolOpGraph` to Boolean implication `fun a b ↦ !a || b` recovers `impGraph`. -/
theorem boolOpGraph_imp_eq_impGraph (σ π : (Setoid.Partitions U)ᵒᵈ) :
    boolOpGraph (fun a b ↦ !a || b) σ π = impGraph σ π := by
  ext u v
  simp only [boolOpGraph_adj_iff, impGraph_adj_iff, Bool.or_eq_false_iff, Bool.not_eq_false',
    decide_eq_true_eq, decide_eq_false_iff_not, indit_eq_compl_dit, Set.mem_compl_iff]

/-- Connected-components characterization of `G(σ ⇒ π)`: two vertices `u, v : U` lie in the same
connected component of `impGraph σ π` if and only if they are equated by
`toSetoid (partImp σ π)`. -/
theorem reachable_impGraph_iff (σ π : (Setoid.Partitions U)ᵒᵈ) (u v : U) :
    (impGraph σ π).Reachable u v ↔ toSetoid (partImp σ π) u v := by
  refine ⟨fun h ↦ ?_, fun huv ↦ ?_⟩
  · obtain ⟨p⟩ := h
    induction p with
    | nil => exact (toSetoid (partImp σ π)).refl' _
    | cons hxy _ ih =>
      obtain ⟨-, hσxy, hπxy⟩ := (impGraph_adj_iff σ π _ _).mp hxy
      rw [mem_dit_iff_not_toSetoid] at hσxy
      rw [mem_indit_iff_toSetoid] at hπxy
      have hxy_imp : toSetoid (partImp σ π) _ _ :=
        (toSetoid_partImp_iff σ π _ _).mpr (Or.inr ⟨hπxy, _, hπxy, hσxy⟩)
      exact (toSetoid (partImp σ π)).trans' hxy_imp ih
  · rcases (toSetoid_partImp_iff σ π u v).mp huv with rfl | ⟨huvπ, x, huxπ, huxσ⟩
    · exact SimpleGraph.Reachable.refl u
    · have hux_ne : u ≠ x := by
        rintro rfl
        exact huxσ ((toSetoid σ).refl' u)
      have hadj_ux : (impGraph σ π).Adj u x :=
        ⟨hux_ne, mem_dit_iff_not_toSetoid.mpr huxσ, mem_indit_iff_toSetoid.mpr huxπ⟩
      by_cases hxv_eq : x = v
      · exact hxv_eq ▸ hadj_ux.reachable
      · have hxvπ : toSetoid π x v :=
          (toSetoid π).trans' ((toSetoid π).symm' huxπ) huvπ
        by_cases hxvσ : toSetoid σ x v
        · have huvσ : ¬ toSetoid σ u v :=
            fun huvσ ↦ huxσ ((toSetoid σ).trans' huvσ ((toSetoid σ).symm' hxvσ))
          have huv_ne : u ≠ v := by
            rintro rfl
            exact huvσ ((toSetoid σ).refl' u)
          exact SimpleGraph.Adj.reachable
            ⟨huv_ne, mem_dit_iff_not_toSetoid.mpr huvσ, mem_indit_iff_toSetoid.mpr huvπ⟩
        · have hadj_xv : (impGraph σ π).Adj x v :=
            ⟨hxv_eq, mem_dit_iff_not_toSetoid.mpr hxvσ, mem_indit_iff_toSetoid.mpr hxvπ⟩
          exact hadj_ux.reachable.trans hadj_xv.reachable

/-- The connected-components partition `ofSetoid (impGraph σ π).reachableSetoid` coincides with
`partImp σ π`. -/
theorem ofSetoid_reachableSetoid_impGraph_eq (σ π : (Setoid.Partitions U)ᵒᵈ) :
    ofSetoid (impGraph σ π).reachableSetoid = partImp σ π := by
  rw [← toSetoid_inj, toSetoid_ofSetoid]
  ext u v
  exact reachable_impGraph_iff σ π u v

/-- `graphBoolOp (fun a b ↦ !a || b) σ π` equals `partImp σ π`. -/
theorem graphBoolOp_imp_eq_partImp (σ π : (Setoid.Partitions U)ᵒᵈ) :
    graphBoolOp (fun a b ↦ !a || b) σ π = partImp σ π := by
  rw [graphBoolOp_def, boolOpGraph_imp_eq_impGraph, ofSetoid_reachableSetoid_impGraph_eq]

/-- Four-element partition `σ = {{a}, {b, c, d}}` on `Fin 4` (`0 = a, 1 = b, 2 = c, 3 = d`). -/
def exSigma4 : (Setoid.Partitions (Fin 4))ᵒᵈ :=
  ofSetoid (Setoid.ker fun x : Fin 4 ↦ x = 0)

/-- Four-element partition `π = {{a, b}, {c, d}}` on `Fin 4` (`0 = a, 1 = b, 2 = c, 3 = d`). -/
def exPi4 : (Setoid.Partitions (Fin 4))ᵒᵈ :=
  ofSetoid (Setoid.ker fun x : Fin 4 ↦ x.val < 2)

/-- Four-element partition `{{a, b}, {c}, {d}}` on `Fin 4` (`0 = a, 1 = b, 2 = c, 3 = d`). -/
def exImp4 : (Setoid.Partitions (Fin 4))ᵒᵈ :=
  ofSetoid (Setoid.ker fun x : Fin 4 ↦ if x.val < 2 then (0 : Fin 4) else x)

private lemma toSetoid_exSigma4_iff (u v : Fin 4) :
    toSetoid exSigma4 u v ↔ (u = 0 ↔ v = 0) := by
  rw [exSigma4, toSetoid_ofSetoid]
  exact eq_iff_iff

private lemma toSetoid_exPi4_iff (u v : Fin 4) :
    toSetoid exPi4 u v ↔ (u.val < 2 ↔ v.val < 2) := by
  rw [exPi4, toSetoid_ofSetoid]
  exact eq_iff_iff

private lemma toSetoid_exImp4_iff (u v : Fin 4) :
    toSetoid exImp4 u v ↔
      ((if u.val < 2 then (0 : Fin 4) else u) = (if v.val < 2 then (0 : Fin 4) else v)) := by
  rw [exImp4, toSetoid_ofSetoid]
  rfl

/-- Blocks of `exSigma4` are `{{0}, {1, 2, 3}}`. -/
theorem blocks_exSigma4 :
    blocks exSigma4 = {({0} : Set (Fin 4)), ({1, 2, 3} : Set (Fin 4))} := by
  ext B
  rw [mem_blocks_iff_exists_toSetoid]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, ?_⟩
  · subst hy
    fin_cases y
    · left
      ext x
      fin_cases x <;> simp [toSetoid_exSigma4_iff]
    · right
      ext x
      fin_cases x <;> simp [toSetoid_exSigma4_iff]
    · right
      ext x
      fin_cases x <;> simp [toSetoid_exSigma4_iff]
    · right
      ext x
      fin_cases x <;> simp [toSetoid_exSigma4_iff]
  · rintro (rfl | rfl)
    · refine ⟨0, ?_⟩
      ext x
      fin_cases x <;> simp [toSetoid_exSigma4_iff]
    · refine ⟨1, ?_⟩
      ext x
      fin_cases x <;> simp [toSetoid_exSigma4_iff]

/-- Blocks of `exPi4` are `{{0, 1}, {2, 3}}`. -/
theorem blocks_exPi4 :
    blocks exPi4 = {({0, 1} : Set (Fin 4)), ({2, 3} : Set (Fin 4))} := by
  ext B
  rw [mem_blocks_iff_exists_toSetoid]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, ?_⟩
  · subst hy
    fin_cases y
    · left
      ext x
      fin_cases x <;> simp [toSetoid_exPi4_iff]
    · left
      ext x
      fin_cases x <;> simp [toSetoid_exPi4_iff]
    · right
      ext x
      fin_cases x <;> simp [toSetoid_exPi4_iff]
    · right
      ext x
      fin_cases x <;> simp [toSetoid_exPi4_iff]
  · rintro (rfl | rfl)
    · refine ⟨0, ?_⟩
      ext x
      fin_cases x <;> simp [toSetoid_exPi4_iff]
    · refine ⟨2, ?_⟩
      ext x
      fin_cases x <;> simp [toSetoid_exPi4_iff]

/-- Blocks of `exImp4` are `{{0, 1}, {2}, {3}}`. -/
theorem blocks_exImp4 :
    blocks exImp4 = {({0, 1} : Set (Fin 4)), ({2} : Set (Fin 4)), ({3} : Set (Fin 4))} := by
  ext B
  rw [mem_blocks_iff_exists_toSetoid]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, ?_⟩
  · subst hy
    fin_cases y
    · left
      ext x
      fin_cases x <;> simp [toSetoid_exImp4_iff]
    · left
      ext x
      fin_cases x <;> simp [toSetoid_exImp4_iff]
    · right; left
      ext x
      fin_cases x <;> simp [toSetoid_exImp4_iff]
    · right; right
      ext x
      fin_cases x <;> simp [toSetoid_exImp4_iff]
  · rintro (rfl | rfl | rfl)
    · refine ⟨0, ?_⟩
      ext x
      fin_cases x <;> simp [toSetoid_exImp4_iff]
    · refine ⟨2, ?_⟩
      ext x
      fin_cases x <;> simp [toSetoid_exImp4_iff]
    · refine ⟨3, ?_⟩
      ext x
      fin_cases x <;> simp [toSetoid_exImp4_iff]

/-- On `Fin 4`, `partImp exSigma4 exPi4 = exImp4`. -/
theorem partImp_exSigma4_exPi4 : partImp exSigma4 exPi4 = exImp4 := by
  apply toSetoid_injective
  ext u v
  rw [toSetoid_partImp_iff, toSetoid_exImp4_iff]
  fin_cases u <;> fin_cases v <;>
    simp only [toSetoid_exSigma4_iff, toSetoid_exPi4_iff] <;> decide

/-- The implication graph `impGraph exSigma4 exPi4` on `Fin 4` retains solely the undirected edge
between `0` (`a`) and `1` (`b`). -/
theorem impGraph_exSigma4_exPi4_adj_iff (u v : Fin 4) :
    (impGraph exSigma4 exPi4).Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
  rw [impGraph_adj_iff, mem_dit_iff_not_toSetoid, mem_indit_iff_toSetoid]
  fin_cases u <;> fin_cases v <;> simp [toSetoid_exSigma4_iff, toSetoid_exPi4_iff]

/-- Connected components of `impGraph exSigma4 exPi4` recover `exImp4 = {{0, 1}, {2}, {3}}`. -/
theorem ofSetoid_reachableSetoid_impGraph_exSigma4_exPi4 :
    ofSetoid (impGraph exSigma4 exPi4).reachableSetoid = exImp4 := by
  rw [ofSetoid_reachableSetoid_impGraph_eq, partImp_exSigma4_exPi4]

end GraphTheoreticImplication

section DitsetInteriorImplication

variable {U : Type u}

/-- Reflexive, symmetric, and transitive closure of a binary relation `S : Set (U × U)`. -/
def equivClosure (S : Set (U × U)) : Set (U × U) :=
  {p | Relation.EqvGen (fun x y ↦ (x, y) ∈ S) p.1 p.2}

/-- Definitional unfolding of `equivClosure`. -/
theorem equivClosure_def (S : Set (U × U)) :
    equivClosure S = {p | Relation.EqvGen (fun x y ↦ (x, y) ∈ S) p.1 p.2} :=
  (rfl)

/-- Membership characterization for `equivClosure`. -/
@[simp, grind =]
theorem mem_equivClosure_iff {S : Set (U × U)} {p : U × U} :
    p ∈ equivClosure S ↔ Relation.EqvGen (fun x y ↦ (x, y) ∈ S) p.1 p.2 :=
  Iff.rfl

/-- Every relation `S` is contained in `equivClosure S`. -/
theorem subset_equivClosure (S : Set (U × U)) : S ⊆ equivClosure S :=
  fun _ hp ↦ Relation.EqvGen.rel _ _ hp

/-- `equivClosure S` is an equivalence relation on `U`. -/
theorem isEquivRelSet_equivClosure (S : Set (U × U)) : IsEquivRelSet (equivClosure S) := by
  rw [isEquivRelSet_iff]
  exact ⟨fun u ↦ Relation.EqvGen.refl u,
    fun _ _ h ↦ Relation.EqvGen.symm _ _ h,
    fun _ _ _ h₁ h₂ ↦ Relation.EqvGen.trans _ _ _ h₁ h₂⟩

/-- `equivClosure S` is contained in every equivalence relation `E` containing `S`. -/
theorem equivClosure_subset_of_isEquivRelSet {S E : Set (U × U)}
    (hE : IsEquivRelSet E) (hSE : S ⊆ E) :
    equivClosure S ⊆ E := by
  rintro ⟨x, y⟩ (hxy : Relation.EqvGen (fun a b ↦ (a, b) ∈ S) x y)
  have hE' := isEquivRelSet_iff.mp hE
  induction hxy with
  | rel a b hab => exact hSE hab
  | refl a => exact hE'.1 a
  | symm a b _ ih => exact hE'.2.1 a b ih
  | trans a b c _ _ ih₁ ih₂ => exact hE'.2.2 a b c ih₁ ih₂

/-- `equivClosure S` equals the intersection of all equivalence relations containing `S`. -/
theorem equivClosure_eq_sInter (S : Set (U × U)) :
    equivClosure S = ⋂₀ {E : Set (U × U) | IsEquivRelSet E ∧ S ⊆ E} := by
  apply Set.Subset.antisymm
  · intro p hp E ⟨hE, hSE⟩
    exact equivClosure_subset_of_isEquivRelSet hE hSE hp
  · intro p hp
    exact hp (equivClosure S) ⟨isEquivRelSet_equivClosure S, subset_equivClosure S⟩

/-- Partition-theoretic interior `int(S) := (equivClosure Sᶜ)ᶜ` of a binary relation
`S : Set (U × U)`, yielding the largest ditset contained in `S`. -/
def relInterior (S : Set (U × U)) : Set (U × U) :=
  (equivClosure Sᶜ)ᶜ

/-- Definitional unfolding of `relInterior`. -/
theorem relInterior_def (S : Set (U × U)) : relInterior S = (equivClosure Sᶜ)ᶜ :=
  (rfl)

/-- `relInterior S` is always a partition relation (ditset). -/
theorem isPartitionRel_relInterior (S : Set (U × U)) : IsPartitionRel (relInterior S) := by
  rw [relInterior_def, isPartitionRel_compl_iff_isEquivRelSet]
  exact isEquivRelSet_equivClosure Sᶜ

/-- `relInterior S` is contained in `S`. -/
theorem relInterior_subset (S : Set (U × U)) : relInterior S ⊆ S := by
  rw [relInterior_def, Set.compl_subset_comm]
  exact subset_equivClosure Sᶜ

/-- Universal property of `relInterior`: for any partition relation `R`, `R ⊆ relInterior S` if
and only if `R ⊆ S`. -/
theorem subset_relInterior_iff_of_isPartitionRel {R S : Set (U × U)} (hR : IsPartitionRel R) :
    R ⊆ relInterior S ↔ R ⊆ S := by
  refine ⟨fun h ↦ h.trans (relInterior_subset S), fun hRS ↦ ?_⟩
  rw [relInterior_def, Set.subset_compl_comm]
  exact equivClosure_subset_of_isEquivRelSet
    (isEquivRelSet_compl_iff_isPartitionRel.mpr hR) (Set.compl_subset_compl.mpr hRS)

/-- Three-element partition `{{0, 1}, {2}}` on `Fin 3`. -/
def exSigma3 : (Setoid.Partitions (Fin 3))ᵒᵈ :=
  ofSetoid (Setoid.ker fun x : Fin 3 ↦ x = 2)

/-- Three-element partition `{{0}, {1, 2}}` on `Fin 3`. -/
def exPi3 : (Setoid.Partitions (Fin 3))ᵒᵈ :=
  ofSetoid (Setoid.ker fun x : Fin 3 ↦ x = 0)

private lemma toSetoid_exSigma3_iff (u v : Fin 3) :
    toSetoid exSigma3 u v ↔ (u = 2 ↔ v = 2) := by
  rw [exSigma3, toSetoid_ofSetoid]
  exact eq_iff_iff

private lemma toSetoid_exPi3_iff (u v : Fin 3) :
    toSetoid exPi3 u v ↔ (u = 0 ↔ v = 0) := by
  rw [exPi3, toSetoid_ofSetoid]
  exact eq_iff_iff

/-- Counterexample on `Fin 3`: the intersection of two ditsets need not be a ditset (violating
anti-transitivity for `(0, 2)` at intermediate point `1`), so `relInterior` is not a topological
interior operator. -/
theorem not_isPartitionRel_dit_inter_fin3 :
    ¬ IsPartitionRel (dit exSigma3 ∩ dit exPi3) := by
  intro hpart
  have h02 : ((0 : Fin 3), (2 : Fin 3)) ∈ dit exSigma3 ∩ dit exPi3 := by
    simp only [Set.mem_inter_iff, mem_dit_iff_not_toSetoid, toSetoid_exSigma3_iff,
      toSetoid_exPi3_iff]
    decide
  rcases (isPartitionRel_iff.mp hpart).2.2 0 2 h02 1 with h01 | h12
  · have : ((0 : Fin 3), (1 : Fin 3)) ∈ dit exSigma3 := h01.1
    rw [mem_dit_iff_not_toSetoid, toSetoid_exSigma3_iff] at this
    exact this (by decide)
  · have : ((1 : Fin 3), (2 : Fin 3)) ∈ dit exPi3 := h12.2
    rw [mem_dit_iff_not_toSetoid, toSetoid_exPi3_iff] at this
    exact this (by decide)

/-- Partition-interior characterization of implication:
`dit (partImp σ π) = relInterior ((dit σ)ᶜ ∪ dit π)`. -/
theorem dit_partImp_eq_relInterior (σ π : (Setoid.Partitions U)ᵒᵈ) :
    dit (partImp σ π) = relInterior ((dit σ)ᶜ ∪ dit π) := by
  have hchar : ∀ τ : (Setoid.Partitions U)ᵒᵈ,
      dit τ ⊆ relInterior ((dit σ)ᶜ ∪ dit π) ↔ dit τ ⊆ dit (partImp σ π) := by
    intro τ
    rw [subset_relInterior_iff_of_isPartitionRel (isPartitionRel_dit τ),
      ← le_iff_dit_subset, ← dit_inter_subset_dit_iff_le_partImp]
    refine ⟨fun h p ⟨hpτ, hpσ⟩ ↦ ?_, fun h p hpτ ↦ ?_⟩
    · rcases h hpτ with hpnotσ | hpπ
      · exact False.elim (hpnotσ hpσ)
      · exact hpπ
    · by_cases hpσ : p ∈ dit σ
      · exact Or.inr (h ⟨hpτ, hpσ⟩)
      · exact Or.inl hpσ
  apply Set.Subset.antisymm
  · exact (hchar (partImp σ π)).mpr (Set.Subset.rfl : dit (partImp σ π) ⊆ dit (partImp σ π))
  · let τ := ofPartitionRel (relInterior ((dit σ)ᶜ ∪ dit π)) (isPartitionRel_relInterior _)
    have hτ : dit τ = relInterior ((dit σ)ᶜ ∪ dit π) := dit_ofPartitionRel _ _
    exact hτ ▸ (hchar τ).mp (hτ ▸ Set.Subset.rfl)

/-- Partition implication recovered directly from `relInterior ((dit σ)ᶜ ∪ dit π)`. -/
theorem partImp_eq_ofPartitionRel_relInterior (σ π : (Setoid.Partitions U)ᵒᵈ) :
    partImp σ π =
      ofPartitionRel (relInterior ((dit σ)ᶜ ∪ dit π)) (isPartitionRel_relInterior _) := by
  rw [← dit_inj, dit_ofPartitionRel, dit_partImp_eq_relInterior]

/-- Ditset formula for join: `dit (σ ⊔ π) = dit σ ∪ dit π` (no interior operator is needed for
join). -/
theorem dit_sup_eq_union (σ π : (Setoid.Partitions U)ᵒᵈ) :
    dit (σ ⊔ π) = dit σ ∪ dit π := by
  ext ⟨u, v⟩
  rw [Set.mem_union, mem_dit_iff_not_toSetoid, mem_dit_iff_not_toSetoid,
    mem_dit_iff_not_toSetoid, toSetoid_sup, Setoid.inf_iff_and, not_and_or]

/-- Ditset formula for meet: `dit (σ ⊓ π) = relInterior (dit σ ∩ dit π)`. -/
theorem dit_inf_eq_relInterior_inter (σ π : (Setoid.Partitions U)ᵒᵈ) :
    dit (σ ⊓ π) = relInterior (dit σ ∩ dit π) := by
  have hchar : ∀ τ : (Setoid.Partitions U)ᵒᵈ,
      dit τ ⊆ relInterior (dit σ ∩ dit π) ↔ dit τ ⊆ dit (σ ⊓ π) := by
    intro τ
    rw [subset_relInterior_iff_of_isPartitionRel (isPartitionRel_dit τ),
      Set.subset_inter_iff, ← le_iff_dit_subset, ← le_iff_dit_subset, ← le_iff_dit_subset,
      le_inf_iff]
  apply Set.Subset.antisymm
  · exact (hchar (σ ⊓ π)).mpr (Set.Subset.rfl : dit (σ ⊓ π) ⊆ dit (σ ⊓ π))
  · let τ := ofPartitionRel (relInterior (dit σ ∩ dit π)) (isPartitionRel_relInterior _)
    have hτ : dit τ = relInterior (dit σ ∩ dit π) := dit_ofPartitionRel _ _
    exact hτ ▸ (hchar τ).mp (hτ ▸ Set.Subset.rfl)

/-- Partition meet recovered directly from `relInterior (dit σ ∩ dit π)`. -/
theorem inf_eq_ofPartitionRel_relInterior (σ π : (Setoid.Partitions U)ᵒᵈ) :
    σ ⊓ π = ofPartitionRel (relInterior (dit σ ∩ dit π)) (isPartitionRel_relInterior _) := by
  rw [← dit_inj, dit_ofPartitionRel, dit_inf_eq_relInterior_inter]

end DitsetInteriorImplication

end Papers.arxiv_2007_05192
