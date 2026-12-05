module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gershom Bazerman, Raymond Puzio, "The
   Topological and Logical Structure of Concurrency and Dependency via Distributive Lattices",
   arXiv:2004.05688 (v1), https://arxiv.org/abs/2004.05688. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Nucleus
public import Papers.arxiv_2004_05688.BrunsLakser

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Order

/-!
# Version Parameterizations of Dependency Structures and Ponuclei

Formalization of Section 4 (version parameterizations, induced poset operations, ponuclei,
counterexamples to Lemma 4.1, Figure 4, and Theorem 4.2, and the sharp repaired nucleus-lifting
theorem on the Bruns–Lakser completion) of Gershom Bazerman and Raymond Puzio, *The Topological
and Logical Structure of Concurrency and Dependency via Distributive Lattices*
(`arXiv:2004.05688v1`), verified under standard Lean axioms.

## Main declarations

- `IsVersionParam`, `HasSingleEventSubst`, `HasSingleEventSubst.image_mem_deps_of_idempotent`:
  version parameterizations of a `DSC`, single-event substitution, and proof that idempotence plus
  single-event substitution implies simultaneous dependency substitution.
- `pvpDirect`, `pvpUnion`: induced direct-image and contraction/union endofunctions on
  `CompleteEventSet D.toPreDSC`, with monotonicity, idempotence, and join and bottom preservation
  (plus inflationarity and top preservation for `pvpUnion`).
- `Ponucleus`, `InflPonucleus`, `InflPonucleus.orderIsoNucleus`: ponuclei and inflationary ponuclei
  on arbitrary posets and their order isomorphism with `Nucleus` on meet-semilattices.
- `pvpUnion_map_inf_iff_forall_isEnabled`, `pvpDirect_map_inf_iff_forall_isEnabled`: exact
  characterization showing `pvpUnion` and `pvpDirect` preserve binary meets if and only if the
  version parameterization fixes every enabled event.
- `s7VersionParam`, `pvpUnion_s7_not_map_inf`, `pvpDirect_s7_not_map_inf`, `range_pvpUnion_s7`,
  `card_range_pvpUnion_s7`, `not_map_inf_of_s7_fig4_range`, `not_exists_nucleus_bl_s7_fig4_range`:
  counterexamples on the running example `S₇` for Lemma 4.1 and Figure 4.
- `blPosetMap`, `d4DSC`, `j4Nucleus`, `blPosetMap_j4Nucleus_not_map_inf`, `d6DSC`, `j6Nucleus`,
  `not_exists_latticeHom_daIdeal_d6`, `blPosetMap_j6Nucleus_not_map_inf`: the join-irreducible
  basis extension and 13-element / 26-element counterexamples to Theorem 4.2.
- `blLiftNucleus`, `exists_frameHom_nucleus_lift_iff`,
  `daIdealOrderIsoLowerSetPosetSupIrred_blLiftNucleus`, `s7UpgradeNucleus`, `s7LiftedNucleus`:
  sharp repaired nucleus-lifting theorem for `DAIdeal P` and non-vacuous instantiation on `S₇`.

## Source correspondence

- `topo-logic-draft.tex`: Section 4, Definition 4.1 (lines 345–352),
  Definition 4.2 (lines 353–355), Lemma 4.1 (lines 357–367), Theorem 4.2 (lines 371–384), and
  Figure 4 (lines 386–417).

## Formalization Notes

1. **Definition 4.1 (`topo-logic-draft.tex`, lines 345–352)**: Literal single-event substitution
   (`HasSingleEventSubst`) plus idempotence (`v (v e) = v e`) does not alone keep `X ∪ v(X)`
   complete when `v e` requires prerequisites not enabled by `e` (witnessed on `Fin 3` in
   `exists_hasSingleEventSubst_idempotent_not_complete_union_image`). Accordingly, `IsVersionParam`
   includes `image_mem_deps_apply : ∀ e Y, Y ∈ D.deps e → Y.image v ∈ D.deps (v e)`.
2. **Lemma 4.1 and Figure 4 (`topo-logic-draft.tex`, lines 357–417)**: On the running example
   `s7DSC` (`a` depends on `{b}` or `{c}`) with `s7VersionParam` (`a ↦ a, b ↦ c, c ↦ c`), both
   single-event and simultaneous dependency substitution hold, yet both `pvpUnion` (`X ↦ X ∪ v(X)`)
   and `pvpDirect` (`X ↦ v(X)`) fail binary meet preservation at `X = {a, b}` and `Y = {a, c}`
   (`X ⊓ Y = ∅` maps to `∅`, while the images have meet `{a, c}`). Moreover, `pvpUnion` has `5`
   fixed points (`{∅, {c}, {b, c}, {a, c}, {a, b, c}}`) rather than the `3` underlined in Figure 4,
   and the 3-element closure operator of Figure 4 fails binary meet preservation at `{b} ⊓ {c} = ∅`
   on both `S₇` and `BL(S₇)`. In general, `pvpUnion` (and `pvpDirect`) preserves binary meets on
   `rdp(D)` if and only if `v` fixes every enabled event of `D`.
3. **Theorem 4.2 (`topo-logic-draft.tex`, lines 371–384)**: Preservation of binary meets and
   existing joins by an inflationary ponucleus `j : P → P` (even when `j` also fixes `⊥` and `⊤`)
   does not imply that `blEmbed P ∘ j` preserves admissible joins or that the join-irreducible basis
   extension `blPosetMap j` preserves binary meets, as demonstrated on the 13-element poset of
   `d4DSC` and the 26-element poset of `d6DSC`. The sharp necessary and sufficient condition for
   lifting a `Nucleus P` to a join-preserving `Nucleus (DAIdeal P)` extending `j` is that
   `blEmbed P ∘ j` preserves joins of admissible subsets (`blLiftNucleus`,
   `exists_frameHom_nucleus_lift_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2004_05688

/-! ### 1. Version Parameterizations and Induced Poset Operations -/

section VersionParameterizations

/-- A **version parameterization** of a dependency structure with choice `D : DSC E` is an
idempotent event endofunction `v : E → E` compatible with substituting higher versions across
possible dependency sets of both arbitrary events and upgraded events. -/
structure IsVersionParam {E : Type*} [DecidableEq E] [Finite E] (D : DSC E) (v : E → E) :
    Prop where
  /-- No higher version is itself upgraded to a strictly higher event. -/
  idempotent : ∀ e : E, v (v e) = v e
  /-- Substituting `v` across any possible dependency set of `d` yields a dependency set of `d`. -/
  image_mem_deps : ∀ ⦃d : E⦄ ⦃Y : Finset E⦄, Y ∈ D.deps d → Y.image v ∈ D.deps d
  /-- Substituting `v` across any possible dependency set of `e` enables the higher version `v e`.
  -/
  image_mem_deps_apply : ∀ ⦃e : E⦄ ⦃Y : Finset E⦄, Y ∈ D.deps e → Y.image v ∈ D.deps (v e)

/-- Unfolding equivalence for `IsVersionParam`. -/
@[simp, grind =]
lemma isVersionParam_iff {E : Type*} [DecidableEq E] [Finite E] {D : DSC E} {v : E → E} :
    IsVersionParam D v ↔ (∀ e : E, v (v e) = v e) ∧
      (∀ ⦃d : E⦄ ⦃Y : Finset E⦄, Y ∈ D.deps d → Y.image v ∈ D.deps d) ∧
      (∀ ⦃e : E⦄ ⦃Y : Finset E⦄, Y ∈ D.deps e → Y.image v ∈ D.deps (v e)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- The identity map on events is always a version parameterization. -/
lemma isVersionParam_id {E : Type*} [DecidableEq E] [Finite E] (D : DSC E) :
    IsVersionParam D id :=
  ⟨fun _ ↦ rfl, fun {_ _} hY ↦ by simp [hY], fun {_ _} hY ↦ by simp [hY]⟩

/-- Single-event version substitution: replacing any single element `e ∈ Y` in a dependency set
`Y ∈ D.deps d` by `v e` produces another valid dependency set of `d`. -/
def HasSingleEventSubst {E : Type*} [DecidableEq E] [Finite E] (D : DSC E) (v : E → E) : Prop :=
  ∀ ⦃d : E⦄ ⦃Y : Finset E⦄, Y ∈ D.deps d → ∀ ⦃e : E⦄, e ∈ Y → insert (v e) (Y.erase e) ∈ D.deps d

/-- Definitional unfolding of `HasSingleEventSubst`. -/
lemma hasSingleEventSubst_def {E : Type*} [DecidableEq E] [Finite E] (D : DSC E) (v : E → E) :
    HasSingleEventSubst D v = (∀ ⦃d : E⦄ ⦃Y : Finset E⦄, Y ∈ D.deps d →
      ∀ ⦃e : E⦄, e ∈ Y → insert (v e) (Y.erase e) ∈ D.deps d) := rfl

/-- Characterization of `HasSingleEventSubst`. -/
@[simp, grind =]
lemma hasSingleEventSubst_iff {E : Type*} [DecidableEq E] [Finite E] {D : DSC E} {v : E → E} :
    HasSingleEventSubst D v ↔ ∀ ⦃d : E⦄ ⦃Y : Finset E⦄, Y ∈ D.deps d →
      ∀ ⦃e : E⦄, e ∈ Y → insert (v e) (Y.erase e) ∈ D.deps d := Iff.rfl

/-- On any `DSC`, single-event substitution together with idempotence of `v` implies simultaneous
substitution `Y.image v ∈ D.deps d` for every `Y ∈ D.deps d`. -/
theorem HasSingleEventSubst.image_mem_deps_of_idempotent {E : Type*} [DecidableEq E] [Finite E]
    {D : DSC E} {v : E → E} (hsub : HasSingleEventSubst D v) (hidem : ∀ e : E, v (v e) = v e) :
    ∀ ⦃d : E⦄ ⦃Y : Finset E⦄, Y ∈ D.deps d → Y.image v ∈ D.deps d := by
  suffices h : ∀ n : ℕ, ∀ ⦃d : E⦄ ⦃Y : Finset E⦄,
      (Y.filter fun x ↦ v x ≠ x).card = n → Y ∈ D.deps d → Y.image v ∈ D.deps d from
    fun _ _ hY ↦ h _ rfl hY
  intro n; induction n with
  | zero =>
    intro d Y hcard hY
    have hemp : Y.filter (fun x ↦ v x ≠ x) = ∅ := Finset.card_eq_zero.mp hcard
    have hfix : ∀ x ∈ Y, v x = x := fun x hx ↦ by
      by_contra hne; exact Finset.notMem_empty x (hemp ▸ Finset.mem_filter.mpr ⟨hx, hne⟩)
    have himg : Y.image v = Y := by
      ext y; simp only [Finset.mem_image]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rwa [← hxy, hfix x hx], fun hy ↦ ⟨y, hy, hfix y hy⟩⟩
    rwa [himg]
  | succ k ih =>
    intro d Y hcard hY
    obtain ⟨e, he_mem⟩ := Finset.card_pos.mp (by omega : 0 < (Y.filter fun x ↦ v x ≠ x).card)
    obtain ⟨heY, _⟩ := Finset.mem_filter.mp he_mem
    let Y' : Finset E := insert (v e) (Y.erase e)
    have hY'_img : Y'.image v = Y.image v := by
      rw [Finset.image_insert, hidem e, ← Finset.image_insert, Finset.insert_erase heY]
    have hfilter : Y'.filter (fun x ↦ v x ≠ x) = (Y.filter fun x ↦ v x ≠ x).erase e := by
      ext x; simp only [Y', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun ⟨h, hvx⟩ ↦ h.elim (fun hxe ↦ absurd (hxe ▸ hidem e) hvx)
        (fun ⟨hne, hxY⟩ ↦ ⟨hne, hxY, hvx⟩), fun ⟨hne, hxY, hvx⟩ ↦ ⟨Or.inr ⟨hne, hxY⟩, hvx⟩⟩
    have hcard' : (Y'.filter fun x ↦ v x ≠ x).card = k := by
      rw [hfilter, Finset.card_erase_of_mem he_mem, hcard]; rfl
    rw [← hY'_img]; exact ih hcard' (hsub hY heY)

/-- Literal single-event substitution plus idempotence (Definition 4.1) does not alone keep
`X ∪ v(X)` complete when `image_mem_deps_apply` is omitted: on `Fin 3` with `D(0) = D(1) = {∅}`,
`D(2) = {{0}}`, `v(0) = 0`, `v(1) = v(2) = 2`, `{1}` is complete yet `{1, 2}` is not. -/
theorem exists_hasSingleEventSubst_idempotent_not_complete_union_image :
    ∃ (D : DSC (Fin 3)) (v : Fin 3 → Fin 3) (X : CompleteEventSet D.toPreDSC),
      HasSingleEventSubst D v ∧ (∀ e, v (v e) = v e) ∧
        ¬ IsCompleteEventSet D.toPreDSC (X.carrier ∪ X.carrier.image v) := by
  let D : DSC (Fin 3) :=
    { deps := fun | 0 => {∅} | 1 => {∅} | 2 => {{0}}
      complete_of_mem_deps := by decide
      notMem_of_mem_deps := by decide }
  let v : Fin 3 → Fin 3 := fun | 0 => 0 | 1 => 2 | 2 => 2
  exact ⟨D, v, ⟨{1}, by decide⟩, by rw [hasSingleEventSubst_iff]; decide, by decide, by decide⟩

/-- Under a version parameterization `v`, `X.image v` is complete whenever `X` is complete. -/
lemma isCompleteEventSet_image_of_isVersionParam {E : Type*} [DecidableEq E] [Finite E]
    (D : DSC E) {v : E → E} (hv : IsVersionParam D v) {X : Finset E}
    (hX : IsCompleteEventSet D.toPreDSC X) : IsCompleteEventSet D.toPreDSC (X.image v) := by
  intro x hx; obtain ⟨e, heX, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨Y, hYD, hYX⟩ := hX e heX
  exact ⟨Y.image v, hv.image_mem_deps_apply hYD, Finset.image_subset_image hYX⟩

/-- Under a version parameterization `v`, `X ∪ X.image v` is complete whenever `X` is complete. -/
lemma isCompleteEventSet_union_image_of_isVersionParam {E : Type*} [DecidableEq E] [Finite E]
    (D : DSC E) {v : E → E} (hv : IsVersionParam D v) {X : Finset E}
    (hX : IsCompleteEventSet D.toPreDSC X) : IsCompleteEventSet D.toPreDSC (X ∪ X.image v) :=
  isCompleteEventSet_union hX (isCompleteEventSet_image_of_isVersionParam D hv hX)

/-- Direct-image poset version parameterization `X ↦ X.image v` on `CompleteEventSet D.toPreDSC`.
-/
def pvpDirect {E : Type*} [DecidableEq E] [Finite E] (D : DSC E) {v : E → E}
    (hv : IsVersionParam D v) (X : CompleteEventSet D.toPreDSC) : CompleteEventSet D.toPreDSC :=
  ⟨X.carrier.image v, isCompleteEventSet_image_of_isVersionParam D hv X.isComplete⟩

/-- Underlying carrier finset of `pvpDirect D hv X`. -/
@[simp, grind =]
lemma pvpDirect_carrier {E : Type*} [DecidableEq E] [Finite E] (D : DSC E) {v : E → E}
    (hv : IsVersionParam D v) (X : CompleteEventSet D.toPreDSC) :
    (pvpDirect D hv X).carrier = X.carrier.image v := rfl

/-- Union/contraction poset version parameterization `X ↦ X ∪ X.image v` on
`CompleteEventSet D.toPreDSC`, sending lower and higher event sets to their union. -/
def pvpUnion {E : Type*} [DecidableEq E] [Finite E] (D : DSC E) {v : E → E}
    (hv : IsVersionParam D v) (X : CompleteEventSet D.toPreDSC) : CompleteEventSet D.toPreDSC :=
  ⟨X.carrier ∪ X.carrier.image v,
    isCompleteEventSet_union_image_of_isVersionParam D hv X.isComplete⟩

/-- Underlying carrier finset of `pvpUnion D hv X`. -/
@[simp, grind =]
lemma pvpUnion_carrier {E : Type*} [DecidableEq E] [Finite E] (D : DSC E) {v : E → E}
    (hv : IsVersionParam D v) (X : CompleteEventSet D.toPreDSC) :
    (pvpUnion D hv X).carrier = X.carrier ∪ X.carrier.image v := rfl

section PosetVersionParamProps

variable {E : Type*} [DecidableEq E]

private lemma image_image_eq_of_idempotent {v : E → E} (hidem : ∀ e : E, v (v e) = v e)
    (S : Finset E) : (S.image v).image v = S.image v := by
  rw [Finset.image_image]; exact Finset.image_congr fun x _ ↦ hidem x

/-- `pvpDirect` is monotone with respect to subset inclusion. -/
lemma pvpDirect_monotone [Finite E] (D : DSC E) {v : E → E} (hv : IsVersionParam D v) :
    Monotone (pvpDirect D hv) := fun _ _ hXY ↦ Finset.image_subset_image hXY

/-- `pvpDirect` is idempotent. -/
@[simp] lemma pvpDirect_idempotent [Finite E] (D : DSC E) {v : E → E} (hv : IsVersionParam D v)
    (X : CompleteEventSet D.toPreDSC) : pvpDirect D hv (pvpDirect D hv X) = pvpDirect D hv X :=
  CompleteEventSet.ext (image_image_eq_of_idempotent hv.idempotent X.carrier)

/-- `pvpDirect` preserves the bottom (empty) complete event set. -/
@[simp] lemma pvpDirect_bot [Finite E] (D : DSC E) {v : E → E} (hv : IsVersionParam D v) :
    pvpDirect D hv ⊥ = ⊥ := CompleteEventSet.ext (Finset.image_empty v)

/-- `pvpDirect` preserves binary joins (unions) of complete event sets. -/
@[simp] lemma pvpDirect_sup [Fintype E] (D : DSC E) {v : E → E} (hv : IsVersionParam D v)
    (X Y : CompleteEventSet D.toPreDSC) :
    pvpDirect D hv (X ⊔ Y) = pvpDirect D hv X ⊔ pvpDirect D hv Y := by
  apply CompleteEventSet.ext; simp [Finset.image_union]

/-- `pvpUnion` is inflationary (`X ≤ pvpUnion D hv X`). -/
lemma le_pvpUnion [Finite E] (D : DSC E) {v : E → E} (hv : IsVersionParam D v)
    (X : CompleteEventSet D.toPreDSC) : X ≤ pvpUnion D hv X := Finset.subset_union_left

/-- `pvpUnion` is monotone with respect to subset inclusion. -/
lemma pvpUnion_monotone [Finite E] (D : DSC E) {v : E → E} (hv : IsVersionParam D v) :
    Monotone (pvpUnion D hv) :=
  fun _ _ hXY ↦ Finset.union_subset_union hXY (Finset.image_subset_image hXY)

/-- `pvpUnion` is idempotent. -/
@[simp] lemma pvpUnion_idempotent [Finite E] (D : DSC E) {v : E → E} (hv : IsVersionParam D v)
    (X : CompleteEventSet D.toPreDSC) : pvpUnion D hv (pvpUnion D hv X) = pvpUnion D hv X := by
  apply CompleteEventSet.ext
  simp only [pvpUnion_carrier, Finset.image_union,
    image_image_eq_of_idempotent hv.idempotent X.carrier]
  ext x; simp only [Finset.mem_union]; tauto

/-- `pvpUnion` preserves the bottom (empty) complete event set. -/
@[simp] lemma pvpUnion_bot [Finite E] (D : DSC E) {v : E → E} (hv : IsVersionParam D v) :
    pvpUnion D hv ⊥ = ⊥ := by apply CompleteEventSet.ext; simp

/-- `pvpUnion` decomposes as the join of the identity with `pvpDirect`. -/
lemma pvpUnion_eq_sup_pvpDirect [Fintype E] (D : DSC E) {v : E → E} (hv : IsVersionParam D v)
    (X : CompleteEventSet D.toPreDSC) : pvpUnion D hv X = X ⊔ pvpDirect D hv X := by
  apply CompleteEventSet.ext; simp

/-- `pvpUnion` preserves binary joins of complete event sets. -/
@[simp] lemma pvpUnion_sup [Fintype E] (D : DSC E) {v : E → E} (hv : IsVersionParam D v)
    (X Y : CompleteEventSet D.toPreDSC) :
    pvpUnion D hv (X ⊔ Y) = pvpUnion D hv X ⊔ pvpUnion D hv Y := by
  apply CompleteEventSet.ext
  simp only [pvpUnion_carrier, completeEventSet_sup_carrier, Finset.image_union]
  ext x; simp only [Finset.mem_union]; tauto

/-- `pvpUnion` fixes the top element of `CompleteEventSet D.toPreDSC`. -/
@[simp] lemma pvpUnion_top [Fintype E] (D : DSC E) {v : E → E} (hv : IsVersionParam D v) :
    pvpUnion D hv ⊤ = ⊤ := eq_top_iff.mpr (le_pvpUnion D hv ⊤)

/-- `pvpUnion` commutes with finite indexed suprema. -/
lemma pvpUnion_finset_sup {ι : Type*} [Fintype E] (D : DSC E) {v : E → E}
    (hv : IsVersionParam D v) (s : Finset ι) (g : ι → CompleteEventSet D.toPreDSC) :
    pvpUnion D hv (s.sup g) = s.sup (fun i ↦ pvpUnion D hv (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t _ ih => simp [Finset.sup_insert, ih]

/-- `pvpUnion` preserves arbitrary suprema in `CompleteEventSet D.toPreDSC`. -/
lemma pvpUnion_sSup [Fintype E] (D : DSC E) {v : E → E} (hv : IsVersionParam D v)
    (S : Set (CompleteEventSet D.toPreDSC)) :
    pvpUnion D hv (sSup S) = ⨆ X ∈ S, pvpUnion D hv X := by
  have hS : sSup S = S.toFinite.toFinset.sup id := by
    rw [Finset.sup_eq_iSup]
    exact le_antisymm (sSup_le fun X hX ↦ le_iSup₂_of_le X ((Set.Finite.mem_toFinset _).mpr hX)
      le_rfl) (iSup₂_le fun X hX ↦ le_sSup ((Set.Finite.mem_toFinset _).mp hX))
  rw [hS, pvpUnion_finset_sup, Finset.sup_eq_iSup]
  exact le_antisymm
    (iSup₂_le fun X hX ↦ le_iSup₂_of_le X ((Set.Finite.mem_toFinset _).mp hX) le_rfl)
    (iSup₂_le fun X hX ↦ le_iSup₂_of_le X ((Set.Finite.mem_toFinset _).mpr hX) le_rfl)

end PosetVersionParamProps

end VersionParameterizations

/-! ### 2. Ponuclei and Inflationary Ponuclei -/

section Ponuclei

private lemma isGLB_pair_inf {P : Type*} [SemilatticeInf P] (a b : P) :
    IsGLB ({a, b} : Set P) (a ⊓ b) :=
  ⟨by rintro x (rfl | rfl) <;> [exact inf_le_left; exact inf_le_right],
    fun _ hu ↦ le_inf (hu (Set.mem_insert a _)) (hu (Set.mem_insert_of_mem a rfl))⟩

/-- A **ponucleus** on a partially ordered set `P` is a monotone, idempotent endofunction
preserving existing binary greatest lower bounds. -/
structure Ponucleus (P : Type*) [PartialOrder P] where
  /-- The underlying endofunction on `P`. -/
  toFun : P → P
  /-- Monotonicity of `toFun`. -/
  monotone' : Monotone toFun
  /-- Idempotence of `toFun`. -/
  idempotent' : ∀ x : P, toFun (toFun x) = toFun x
  /-- Preservation of existing binary greatest lower bounds. -/
  map_glb' : ∀ ⦃a b c : P⦄, IsGLB {a, b} c → IsGLB {toFun a, toFun b} (toFun c)

namespace Ponucleus

/-- Coercion of a `Ponucleus P` to an endofunction `P → P`. -/
instance instFunLike {P : Type*} [PartialOrder P] : FunLike (Ponucleus P) P P where
  coe := Ponucleus.toFun
  coe_injective p q h := by cases p; cases q; congr

@[ext] lemma ext {P : Type*} [PartialOrder P] {p q : Ponucleus P} (h : ∀ x : P, p x = q x) :
    p = q := DFunLike.ext p q h

/-- Every ponucleus is monotone. -/
lemma monotone {P : Type*} [PartialOrder P] (p : Ponucleus P) : Monotone p := p.monotone'

/-- Every ponucleus is idempotent. -/
@[simp] lemma idempotent {P : Type*} [PartialOrder P] (p : Ponucleus P) (x : P) : p (p x) = p x :=
  p.idempotent' x

/-- Every ponucleus preserves existing binary greatest lower bounds. -/
lemma map_isGLB {P : Type*} [PartialOrder P] (p : Ponucleus P) {a b c : P}
    (h : IsGLB {a, b} c) : IsGLB {p a, p b} (p c) := p.map_glb' h

/-- Pointwise partial order on `Ponucleus P`. -/
instance instPartialOrder {P : Type*} [PartialOrder P] : PartialOrder (Ponucleus P) :=
  PartialOrder.lift (fun p : Ponucleus P ↦ (p : P → P)) DFunLike.coe_injective

/-- On a meet-semilattice, a ponucleus preserves binary meets. -/
@[simp] lemma map_inf {P : Type*} [SemilatticeInf P] (p : Ponucleus P) (a b : P) :
    p (a ⊓ b) = p a ⊓ p b :=
  (p.map_isGLB (isGLB_pair_inf a b)).unique (isGLB_pair_inf (p a) (p b))

/-- Construct a `Ponucleus` on a meet-semilattice from an idempotent binary-meet-preserving map. -/
def ofSemilatticeInf {P : Type*} [SemilatticeInf P] (f : P → P)
    (hinf : ∀ a b : P, f (a ⊓ b) = f a ⊓ f b) (hidem : ∀ x : P, f (f x) = f x) : Ponucleus P where
  toFun := f
  monotone' a b hab := inf_eq_left.mp (by rw [← hinf a b, inf_eq_left.mpr hab])
  idempotent' := hidem
  map_glb' a b c hc := by
    rw [hc.unique (isGLB_pair_inf a b), hinf]; exact isGLB_pair_inf (f a) (f b)

@[simp] lemma ofSemilatticeInf_apply {P : Type*} [SemilatticeInf P] (f : P → P)
    (hinf : ∀ a b : P, f (a ⊓ b) = f a ⊓ f b) (hidem : ∀ x : P, f (f x) = f x) (x : P) :
    ofSemilatticeInf f hinf hidem x = f x := rfl

/-- On a meet-semilattice, preserving existing binary greatest lower bounds is equivalent to
preserving binary meets `⊓`. -/
theorem forall_isGLB_iff_map_inf {P : Type*} [SemilatticeInf P] (f : P → P) :
    (∀ ⦃a b c : P⦄, IsGLB {a, b} c → IsGLB {f a, f b} (f c)) ↔
      ∀ a b : P, f (a ⊓ b) = f a ⊓ f b :=
  ⟨fun h a b ↦ (h (isGLB_pair_inf a b)).unique (isGLB_pair_inf (f a) (f b)), fun hinf a b c hc ↦ by
    rw [hc.unique (isGLB_pair_inf a b), hinf]; exact isGLB_pair_inf (f a) (f b)⟩

end Ponucleus

/-- An **inflationary ponucleus** on a poset `P` is a ponucleus satisfying `x ≤ j x` for all `x`.
On meet-semilattices, inflationary ponuclei coincide with nuclei (`Nucleus P`). -/
structure InflPonucleus (P : Type*) [PartialOrder P] extends Ponucleus P where
  /-- Inflationarity (`x ≤ toFun x`). -/
  le_apply' : ∀ x : P, x ≤ toFun x

namespace InflPonucleus

/-- Coercion of an `InflPonucleus P` to an endofunction `P → P`. -/
instance instFunLike {P : Type*} [PartialOrder P] : FunLike (InflPonucleus P) P P where
  coe p := p.toFun
  coe_injective p q h := by
    cases p with | mk p₁ _ => cases q with | mk q₁ _ => congr; exact Ponucleus.ext (congrFun h)

@[ext] lemma ext {P : Type*} [PartialOrder P] {p q : InflPonucleus P} (h : ∀ x : P, p x = q x) :
    p = q := DFunLike.ext p q h

/-- Inflationarity `x ≤ p x` of an inflationary ponucleus. -/
lemma le_apply {P : Type*} [PartialOrder P] (p : InflPonucleus P) (x : P) : x ≤ p x := p.le_apply' x

/-- Monotonicity of an inflationary ponucleus. -/
lemma monotone {P : Type*} [PartialOrder P] (p : InflPonucleus P) : Monotone p :=
  p.toPonucleus.monotone

/-- Idempotence of an inflationary ponucleus. -/
@[simp] lemma idempotent {P : Type*} [PartialOrder P] (p : InflPonucleus P) (x : P) :
    p (p x) = p x := p.toPonucleus.idempotent x

/-- Any inflationary ponucleus on a poset with `⊤` fixes `⊤`. -/
@[simp] lemma map_top {Q : Type*} [PartialOrder Q] [OrderTop Q] (p : InflPonucleus Q) : p ⊤ = ⊤ :=
  eq_top_iff.mpr (p.le_apply ⊤)

/-- Pointwise partial order on `InflPonucleus P`. -/
instance instPartialOrder {P : Type*} [PartialOrder P] : PartialOrder (InflPonucleus P) :=
  PartialOrder.lift (fun p : InflPonucleus P ↦ (p : P → P)) DFunLike.coe_injective

/-- Binary meet preservation of an inflationary ponucleus on a meet-semilattice. -/
@[simp] lemma map_inf {P : Type*} [SemilatticeInf P] (p : InflPonucleus P) (a b : P) :
    p (a ⊓ b) = p a ⊓ p b := p.toPonucleus.map_inf a b

/-- Convert an `InflPonucleus P` on a meet-semilattice to a Mathlib `Nucleus P`. -/
def toNucleus {P : Type*} [SemilatticeInf P] (p : InflPonucleus P) : Nucleus P :=
  ⟨⟨p, p.map_inf⟩, fun x ↦ (p.idempotent x).le, p.le_apply⟩

@[simp] lemma toNucleus_apply {P : Type*} [SemilatticeInf P] (p : InflPonucleus P) (x : P) :
    p.toNucleus x = p x := rfl

/-- Convert a Mathlib `Nucleus P` to an `InflPonucleus P`. -/
def ofNucleus {P : Type*} [SemilatticeInf P] (n : Nucleus P) : InflPonucleus P :=
  ⟨Ponucleus.ofSemilatticeInf n (fun a b ↦ Nucleus.map_inf (n := n) (x := a) (y := b))
    n.idempotent, fun _ ↦ Nucleus.le_apply⟩

@[simp] lemma ofNucleus_apply {P : Type*} [SemilatticeInf P] (n : Nucleus P) (x : P) :
    ofNucleus n x = n x := rfl

/-- Canonical order isomorphism `InflPonucleus P ≃o Nucleus P` on any meet-semilattice `P`. -/
def orderIsoNucleus (P : Type*) [SemilatticeInf P] : InflPonucleus P ≃o Nucleus P where
  toFun := toNucleus
  invFun := ofNucleus
  left_inv _ := by ext; rfl
  right_inv _ := by apply Nucleus.ext; intro; rfl
  map_rel_iff' := Iff.rfl

end InflPonucleus

end Ponuclei

/-! ### 3. Meet-Preservation Characterization, Lemma 4.1, and Figure 4 -/

section MeetPreservationAndFigure4

private lemma exists_witness_of_isEnabled_ne {E : Type*} [Fintype E] [DecidableEq E]
    (D : DSC E) {v : E → E} (hv : IsVersionParam D v) {b : E} (hb : D.IsEnabled b)
    (hvb : v b ≠ b) :
    ∃ X₁ X₂ : CompleteEventSet D.toPreDSC,
      pvpDirect D hv X₁ = X₂ ∧ pvpDirect D hv X₂ = X₂ ∧
      v b ∈ X₂.carrier ∧ v b ∉ (pvpUnion D hv (X₁ ⊓ X₂)).carrier := by
  obtain ⟨Y, hYD⟩ := hb
  set c : E := v b
  have hvc : v c = c := hv.idempotent b
  have hYv : Y.image v ∈ D.deps c := hv.image_mem_deps_apply hYD
  have hc_not_Yv : c ∉ Y.image v := D.notMem_of_mem_deps hYv
  have hc_not_Y : c ∉ Y := fun hcY ↦ hc_not_Yv (hvc ▸ Finset.mem_image_of_mem v hcY)
  let X₁ : CompleteEventSet D.toPreDSC := ⟨insert b Y, D.isCompleteEventSet_insert hYD⟩
  let X₂ : CompleteEventSet D.toPreDSC := ⟨insert c (Y.image v), D.isCompleteEventSet_insert hYv⟩
  have hc_not_X₁ : c ∉ X₁.carrier := by
    simp only [X₁, Finset.mem_insert, not_or]; exact ⟨hvb, hc_not_Y⟩
  have hfix_X₂ : ∀ z ∈ X₂.carrier, v z = z := fun z hz ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hzYv
    · exact hvc
    · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hzYv; exact hv.idempotent w
  refine ⟨X₁, X₂, CompleteEventSet.ext (Finset.image_insert _ _ _), ?_,
    Finset.mem_insert_self c _, fun hc_mem ↦ ?_⟩
  · apply CompleteEventSet.ext; ext z; simp only [pvpDirect_carrier, Finset.mem_image]
    exact ⟨fun ⟨w, hw, hwz⟩ ↦ by rwa [← hwz, hfix_X₂ w hw], fun hz ↦ ⟨z, hz, hfix_X₂ z hz⟩⟩
  · rcases Finset.mem_union.mp hc_mem with hc_inf | hc_img
    · exact hc_not_X₁ ((inf_le_left (a := X₁) (b := X₂)) hc_inf)
    · obtain ⟨z, hz_inf, hvz⟩ := Finset.mem_image.mp hc_img
      have hz_eq : z = c := (hfix_X₂ z ((inf_le_right (a := X₁) (b := X₂)) hz_inf)).symm.trans hvz
      exact hc_not_X₁ (hz_eq ▸ (inf_le_left (a := X₁) (b := X₂)) hz_inf)

/-- Exact characterization of meet preservation for `pvpUnion`: on any `DSC`, `pvpUnion D hv`
preserves binary meets on `CompleteEventSet D.toPreDSC` if and only if `v` fixes every enabled
event (equivalently `pvpUnion D hv = id`). -/
theorem pvpUnion_map_inf_iff_forall_isEnabled {E : Type*} [Fintype E] [DecidableEq E]
    (D : DSC E) {v : E → E} (hv : IsVersionParam D v) :
    (∀ X Y : CompleteEventSet D.toPreDSC,
      pvpUnion D hv (X ⊓ Y) = pvpUnion D hv X ⊓ pvpUnion D hv Y) ↔
      ∀ e : E, D.IsEnabled e → v e = e := by
  refine ⟨fun hinf b hb ↦ ?_, fun hfix X Y ↦ ?_⟩
  · by_contra hvb
    obtain ⟨X₁, X₂, hp₁, _, hcX₂, hc_not⟩ := exists_witness_of_isEnabled_ne D hv hb hvb
    have hX₂_le : X₂ ≤ pvpUnion D hv X₁ ⊓ pvpUnion D hv X₂ := le_inf
      (hp₁ ▸ pvpUnion_eq_sup_pvpDirect D hv X₁ ▸ le_sup_right) (le_pvpUnion D hv X₂)
    exact hc_not (hinf X₁ X₂ ▸ hX₂_le hcX₂)
  · have hid : ∀ Z : CompleteEventSet D.toPreDSC, pvpUnion D hv Z = Z := fun Z ↦ by
      apply CompleteEventSet.ext; ext x
      simp only [pvpUnion_carrier, Finset.mem_union, Finset.mem_image]
      refine ⟨fun h ↦ h.elim id fun ⟨y, hy, hxy⟩ ↦ ?_, Or.inl⟩
      obtain ⟨W, hWD, _⟩ := Z.isComplete y hy
      rwa [← hxy, hfix y ⟨W, hWD⟩]
    rw [hid, hid, hid]

/-- Exact characterization of meet preservation for `pvpDirect`: on any `DSC`, `pvpDirect D hv`
preserves binary meets on `CompleteEventSet D.toPreDSC` if and only if `v` fixes every enabled
event. -/
theorem pvpDirect_map_inf_iff_forall_isEnabled {E : Type*} [Fintype E] [DecidableEq E]
    (D : DSC E) {v : E → E} (hv : IsVersionParam D v) :
    (∀ X Y : CompleteEventSet D.toPreDSC,
      pvpDirect D hv (X ⊓ Y) = pvpDirect D hv X ⊓ pvpDirect D hv Y) ↔
      ∀ e : E, D.IsEnabled e → v e = e := by
  refine ⟨fun hinf b hb ↦ ?_, fun hfix X Y ↦ ?_⟩
  · by_contra hvb
    obtain ⟨X₁, X₂, hp₁, hp₂, hcX₂, hc_not⟩ := exists_witness_of_isEnabled_ne D hv hb hvb
    have hc_rhs : v b ∈ (pvpDirect D hv X₁ ⊓ pvpDirect D hv X₂).carrier := by
      rwa [hp₁, hp₂, inf_idem]
    rw [← hinf X₁ X₂] at hc_rhs
    exact hc_not (Finset.mem_union_right _ hc_rhs)
  · have hid : ∀ Z : CompleteEventSet D.toPreDSC, pvpDirect D hv Z = Z := fun Z ↦ by
      apply CompleteEventSet.ext; ext x; simp only [pvpDirect_carrier, Finset.mem_image]
      refine ⟨fun ⟨y, hy, hxy⟩ ↦ ?_, fun hx ↦ ?_⟩
      · obtain ⟨W, hWD, _⟩ := Z.isComplete y hy; rwa [← hxy, hfix y ⟨W, hWD⟩]
      · obtain ⟨W, hWD, _⟩ := Z.isComplete x hx; exact ⟨x, hx, hfix x ⟨W, hWD⟩⟩
    rw [hid, hid, hid]

/-- The version policy on `s7DSC` declaring `c` to be a higher version of `b` (`a ↦ a`, `b ↦ c`,
`c ↦ c`). -/
def s7VersionParam : S7Event → S7Event
  | .a => .a
  | .b => .c
  | .c => .c

/-- Unapplied unfolding equation for `s7VersionParam`. -/
lemma s7VersionParam_def :
    s7VersionParam = fun x ↦ match x with | .a => .a | .b => .c | .c => .c := rfl

@[simp] lemma s7VersionParam_a : s7VersionParam .a = .a := rfl
@[simp] lemma s7VersionParam_b : s7VersionParam .b = .c := rfl
@[simp] lemma s7VersionParam_c : s7VersionParam .c = .c := rfl

/-- `s7VersionParam` is a valid version parameterization of `s7DSC`. -/
theorem isVersionParam_s7VersionParam : IsVersionParam s7DSC s7VersionParam := by
  rw [isVersionParam_iff]; decide

/-- `s7VersionParam` also satisfies single-event substitution on `s7DSC`. -/
theorem hasSingleEventSubst_s7VersionParam : HasSingleEventSubst s7DSC s7VersionParam := by
  rw [hasSingleEventSubst_iff]; decide

/-- Complete event set `{b}` in `s7DSC`. -/
def s7SetB : CompleteEventSet s7DSC.toPreDSC := ⟨{.b}, by decide⟩
/-- Complete event set `{c}` in `s7DSC`. -/
def s7SetC : CompleteEventSet s7DSC.toPreDSC := ⟨{.c}, by decide⟩
/-- Complete event set `{b, c}` in `s7DSC`. -/
def s7SetBC : CompleteEventSet s7DSC.toPreDSC := ⟨{.b, .c}, by decide⟩
/-- Complete event set `{a, b}` in `s7DSC`. -/
def s7SetAB : CompleteEventSet s7DSC.toPreDSC := ⟨{.a, .b}, by decide⟩
/-- Complete event set `{a, c}` in `s7DSC`. -/
def s7SetAC : CompleteEventSet s7DSC.toPreDSC := ⟨{.a, .c}, by decide⟩
/-- Complete event set `{a, b, c}` in `s7DSC`. -/
def s7SetABC : CompleteEventSet s7DSC.toPreDSC := ⟨{.a, .b, .c}, by decide⟩

private lemma eq_bot_of_carrier_subset_singleton_a
    {Z : CompleteEventSet s7DSC.toPreDSC} (hZ : Z.carrier ⊆ {.a}) : Z = ⊥ := by
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  have hxa : x = .a := Finset.mem_singleton.mp (hZ hx)
  subst hxa
  obtain ⟨Y, hYD, hYZ⟩ := Z.isComplete .a hx
  exact absurd ⟨Y, hYD, hYZ.trans hZ⟩
    (by decide : ¬ ∃ Y ∈ s7DSC.deps .a, Y ⊆ ({.a} : Finset S7Event))

/-- In `S₇`, `{a, b} ⊓ {a, c} = ⊥` (`∅`), since `{a}` is not complete. -/
theorem s7SetAB_inf_s7SetAC : s7SetAB ⊓ s7SetAC = ⊥ := by
  refine eq_bot_of_carrier_subset_singleton_a fun x hx ↦ ?_
  have hx1 : x ∈ ({.a, .b} : Finset S7Event) := (inf_le_left (a := s7SetAB) (b := s7SetAC)) hx
  have hx2 : x ∈ ({.a, .c} : Finset S7Event) := (inf_le_right (a := s7SetAB) (b := s7SetAC)) hx
  revert hx1 hx2; cases x <;> decide

/-- In `S₇`, `{b} ⊓ {c} = ⊥`. -/
theorem s7SetB_inf_s7SetC : s7SetB ⊓ s7SetC = ⊥ := by
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  have hx1 : x ∈ ({.b} : Finset S7Event) := (inf_le_left (a := s7SetB) (b := s7SetC)) hx
  have hx2 : x ∈ ({.c} : Finset S7Event) := (inf_le_right (a := s7SetB) (b := s7SetC)) hx
  revert hx1 hx2; cases x <;> decide

/-- On `s7DSC` with `s7VersionParam`, `pvpUnion` fails to preserve binary meets at `X = {a, b}` and
`Y = {a, c}`. -/
theorem pvpUnion_s7_not_map_inf :
    pvpUnion s7DSC isVersionParam_s7VersionParam (s7SetAB ⊓ s7SetAC) ≠
      pvpUnion s7DSC isVersionParam_s7VersionParam s7SetAB ⊓
        pvpUnion s7DSC isVersionParam_s7VersionParam s7SetAC := by
  have hpAB : pvpUnion s7DSC isVersionParam_s7VersionParam s7SetAB = s7SetABC := by decide
  have hpAC : pvpUnion s7DSC isVersionParam_s7VersionParam s7SetAC = s7SetAC := by decide
  rw [s7SetAB_inf_s7SetAC, pvpUnion_bot, hpAB, hpAC,
    inf_eq_right.mpr (by decide : s7SetAC ≤ s7SetABC)]; decide

/-- Consequently, `pvpUnion` on `s7DSC` is not a ponucleus. -/
theorem not_exists_ponucleus_pvpUnion_s7 :
    ¬ ∃ p : Ponucleus (CompleteEventSet s7DSC.toPreDSC),
      ⇑p = pvpUnion s7DSC isVersionParam_s7VersionParam :=
  fun ⟨p, hp⟩ ↦ pvpUnion_s7_not_map_inf (hp ▸ p.map_inf s7SetAB s7SetAC)

/-- On `s7DSC` with `s7VersionParam`, `pvpDirect` fails to preserve binary meets at `X = {a, b}`
and `Y = {a, c}`. -/
theorem pvpDirect_s7_not_map_inf :
    pvpDirect s7DSC isVersionParam_s7VersionParam (s7SetAB ⊓ s7SetAC) ≠
      pvpDirect s7DSC isVersionParam_s7VersionParam s7SetAB ⊓
        pvpDirect s7DSC isVersionParam_s7VersionParam s7SetAC := by
  have hpAB : pvpDirect s7DSC isVersionParam_s7VersionParam s7SetAB = s7SetAC := by decide
  have hpAC : pvpDirect s7DSC isVersionParam_s7VersionParam s7SetAC = s7SetAC := by decide
  rw [s7SetAB_inf_s7SetAC, pvpDirect_bot, hpAB, hpAC, inf_idem]; decide

/-- Consequently, `pvpDirect` on `s7DSC` is not a ponucleus. -/
theorem not_exists_ponucleus_pvpDirect_s7 :
    ¬ ∃ p : Ponucleus (CompleteEventSet s7DSC.toPreDSC),
      ⇑p = pvpDirect s7DSC isVersionParam_s7VersionParam :=
  fun ⟨p, hp⟩ ↦ pvpDirect_s7_not_map_inf (hp ▸ p.map_inf s7SetAB s7SetAC)

/-- The range (fixed-point set) of `pvpUnion` on `S₇` under `s7VersionParam` consists of the `5`
complete event sets `∅`, `{c}`, `{b, c}`, `{a, c}`, and `{a, b, c}`. -/
theorem range_pvpUnion_s7 :
    Set.range (pvpUnion s7DSC isVersionParam_s7VersionParam) =
      {⊥, s7SetC, s7SetBC, s7SetAC, s7SetABC} := by
  ext X; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]; revert X; decide

/-- The fixed-point set of `pvpUnion` on `S₇` has cardinality `5` (not `3`). -/
theorem card_range_pvpUnion_s7 :
    Nat.card (Set.range (pvpUnion s7DSC isVersionParam_s7VersionParam)) = 5 := by
  let e : Set.range (pvpUnion s7DSC isVersionParam_s7VersionParam) ≃
      {X : CompleteEventSet s7DSC.toPreDSC //
        pvpUnion s7DSC isVersionParam_s7VersionParam X = X} :=
    ⟨fun X ↦ ⟨X.1, by obtain ⟨Y, hY⟩ := X.2; rw [← hY, pvpUnion_idempotent]⟩,
      fun X ↦ ⟨X.1, X.1, X.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]; decide

/-- Any inflationary endofunction on `S₇` whose range is the 3-element set `{∅, {b, c}, {a, b, c}}`
fails to preserve binary meets at `{b} ⊓ {c} = ∅`. -/
theorem not_map_inf_of_s7_fig4_range
    {f : CompleteEventSet s7DSC.toPreDSC → CompleteEventSet s7DSC.toPreDSC}
    (hle : ∀ X, X ≤ f X) (hrange : Set.range f = {⊥, s7SetBC, s7SetABC}) :
    f (s7SetB ⊓ s7SetC) ≠ f s7SetB ⊓ f s7SetC := by
  have hf_bot : f ⊥ = ⊥ := by
    obtain ⟨X, hX⟩ : (⊥ : CompleteEventSet s7DSC.toPreDSC) ∈ Set.range f := by rw [hrange]; simp
    exact eq_bot_iff.mpr (hX ▸ hle X) ▸ hX
  have hBC : ∀ Z : CompleteEventSet s7DSC.toPreDSC, ¬ Z ≤ ⊥ → s7SetBC ≤ f Z := fun Z hZ ↦ by
    rcases (hrange ▸ Set.mem_range_self Z : f Z ∈ ({⊥, s7SetBC, s7SetABC} : Set _)) with h | h | h
    · exact False.elim (hZ (h ▸ hle Z))
    · exact h.symm.le
    · exact (by decide : s7SetBC ≤ s7SetABC).trans h.symm.le
  intro heq; rw [s7SetB_inf_s7SetC, hf_bot] at heq
  exact (by decide : ¬ s7SetBC ≤ ⊥) (heq ▸ le_inf (hBC s7SetB (by decide)) (hBC s7SetC (by decide)))

/-- In any meet-semilattice with `⊥`, the empty set is admissible with least upper bound `⊥`. -/
lemma isAdmissible_empty {P : Type*} [SemilatticeInf P] [OrderBot P] :
    IsAdmissible (∅ : Set P) := by
  refine ⟨⊥, ⟨by simp, fun _ _ ↦ bot_le⟩, fun x ↦ ?_⟩
  simp only [Set.image_empty, inf_bot_eq]; exact ⟨by simp, fun _ _ ↦ bot_le⟩

/-- In any meet-semilattice with `⊥`, `DAIdeal.blEmbed P ⊥ = ⊥`. -/
@[simp] lemma DAIdeal.blEmbed_bot {P : Type*} [SemilatticeInf P] [OrderBot P] :
    DAIdeal.blEmbed P (⊥ : P) = ⊥ := by
  rw [DAIdeal.blEmbed_eq_iSup_of_isAdmissible isAdmissible_empty ⟨by simp, fun _ _ ↦ bot_le⟩]; simp

/-- No `Nucleus` on `DAIdeal (CompleteEventSet s7DSC.toPreDSC)` has fixed-point set
`{⊥, blEmbed {b, c}, ⊤}`. -/
theorem not_exists_nucleus_bl_s7_fig4_range :
    ¬ ∃ n : Nucleus (DAIdeal (CompleteEventSet s7DSC.toPreDSC)),
      Set.range n = {⊥, DAIdeal.blEmbed _ s7SetBC, ⊤} := by
  rintro ⟨n, hrange⟩
  let P := CompleteEventSet s7DSC.toPreDSC
  have hn_bot : n ⊥ = ⊥ := by
    obtain ⟨I, hI⟩ : (⊥ : DAIdeal P) ∈ Set.range n := by rw [hrange]; simp
    exact eq_bot_iff.mpr (hI ▸ (Nucleus.le_apply : I ≤ n I)) ▸ hI
  have hne : ∀ Z : P, ¬ Z ≤ ⊥ → ¬ DAIdeal.blEmbed P Z ≤ ⊥ := fun Z hZ h ↦
    hZ (DAIdeal.blEmbed_le_iff.mp (DAIdeal.blEmbed_bot (P := P) ▸ h))
  have hBC : ∀ Z : P, ¬ Z ≤ ⊥ → DAIdeal.blEmbed P s7SetBC ≤ n (DAIdeal.blEmbed P Z) :=
    fun Z hZ ↦ by
      rcases (hrange ▸ Set.mem_range_self _ :
          n (DAIdeal.blEmbed P Z) ∈ ({⊥, DAIdeal.blEmbed P s7SetBC, ⊤} : Set _)) with h | h | h
      · exact False.elim (hne Z hZ (h ▸ Nucleus.le_apply))
      · exact h.symm.le
      · exact h.symm ▸ le_top
  have hinf_eq : n (DAIdeal.blEmbed P s7SetB) ⊓ n (DAIdeal.blEmbed P s7SetC) = ⊥ := by
    rw [← map_inf n, ← DAIdeal.blEmbed_inf, s7SetB_inf_s7SetC, DAIdeal.blEmbed_bot, hn_bot]
  exact hne s7SetBC (by decide)
    (hinf_eq ▸ le_inf (hBC s7SetB (by decide)) (hBC s7SetC (by decide)))

end MeetPreservationAndFigure4

/-! ### 4. Join-Irreducible Basis Extension `blPosetMap` and Counterexamples (`d4DSC`, `d6DSC`) -/

section BasisExtensionCounterexamples

/-- Extension of an endomap `j : P → P` on a finite poset `P` to
`LowerSet {p : P // PosetSupIrred p}` sending `K` to `⨆ p ∈ K, posetSupIrredEmbed P (j p.1)`. -/
noncomputable def blPosetMap {P : Type*} [PartialOrder P] [Finite P] (j : P → P)
    (K : LowerSet {p : P // PosetSupIrred p}) : LowerSet {p : P // PosetSupIrred p} :=
  ⨆ p ∈ K, DAIdeal.posetSupIrredEmbed P (j p.1)

/-- Definitional unfolding of `blPosetMap`. -/
lemma blPosetMap_def {P : Type*} [PartialOrder P] [Finite P] (j : P → P) :
    blPosetMap j = fun K ↦ ⨆ p ∈ K, DAIdeal.posetSupIrredEmbed P (j p.1) := rfl

/-- Membership in `blPosetMap j K`: `q ∈ blPosetMap j K ↔ ∃ p ∈ K, q.1 ≤ j p.1`. -/
@[simp, grind =]
lemma mem_blPosetMap_iff {P : Type*} [PartialOrder P] [Finite P] {j : P → P}
    {K : LowerSet {p : P // PosetSupIrred p}} {q : {p : P // PosetSupIrred p}} :
    q ∈ blPosetMap j K ↔ ∃ p ∈ K, q.1 ≤ j p.1 := by
  simp [blPosetMap]

/-- `blPosetMap j` is always monotone with respect to inclusion of downsets. -/
lemma blPosetMap_monotone {P : Type*} [PartialOrder P] [Finite P] (j : P → P) :
    Monotone (blPosetMap j) :=
  fun _ _ hKL _ hq ↦ let ⟨p, hp, hqp⟩ := mem_blPosetMap_iff.mp hq
    mem_blPosetMap_iff.mpr ⟨p, hKL hp, hqp⟩

/-- `blPosetMap j` preserves arbitrary joins (`iSup`) of downsets. -/
lemma blPosetMap_iSup {ι : Sort*} {P : Type*} [PartialOrder P] [Finite P] (j : P → P)
    (K : ι → LowerSet {p : P // PosetSupIrred p}) :
    blPosetMap j (⨆ i, K i) = ⨆ i, blPosetMap j (K i) := by
  apply SetLike.ext; intro q; simp only [mem_blPosetMap_iff, LowerSet.mem_iSup_iff]
  exact ⟨fun ⟨p, ⟨i, hp⟩, hqp⟩ ↦ ⟨i, p, hp, hqp⟩, fun ⟨i, p, hp, hqp⟩ ↦ ⟨p, ⟨i, hp⟩, hqp⟩⟩

/-- If `j` is inflationary (`∀ x, x ≤ j x`), then `blPosetMap j` is inflationary. -/
lemma le_blPosetMap_of_le_apply {P : Type*} [PartialOrder P] [Finite P] {j : P → P}
    (hle : ∀ x : P, x ≤ j x) (K : LowerSet {p : P // PosetSupIrred p}) : K ≤ blPosetMap j K :=
  fun q hq ↦ mem_blPosetMap_iff.mpr ⟨q, hq, hle q.1⟩

/-- If `j` is monotone, idempotent, and inflationary, then `blPosetMap j` is idempotent. -/
lemma blPosetMap_idempotent {P : Type*} [PartialOrder P] [Finite P] {j : P → P}
    (hmono : Monotone j) (hidem : ∀ x : P, j (j x) = j x) (hle : ∀ x : P, x ≤ j x)
    (K : LowerSet {p : P // PosetSupIrred p}) :
    blPosetMap j (blPosetMap j K) = blPosetMap j K := by
  refine le_antisymm (fun q hq ↦ ?_) (le_blPosetMap_of_le_apply hle _)
  obtain ⟨r, hr, hqr⟩ := mem_blPosetMap_iff.mp hq
  obtain ⟨p, hp, hrp⟩ := mem_blPosetMap_iff.mp hr
  exact mem_blPosetMap_iff.mpr ⟨p, hp, hqr.trans ((hmono hrp).trans_eq (hidem p.1))⟩

private lemma posetSupIrred_of_card_eq_one {E : Type*} {D : PreDSC E}
    {X : CompleteEventSet D} (hcard : X.carrier.card = 1) : PosetSupIrred X := by
  intro hlub
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard
  have hsub : ∀ Y : CompleteEventSet D, Y < X → Y ≤ ⊥ := fun Y hYX ↦ by
    change Y.carrier ⊆ ∅
    rw [Finset.ssubset_singleton_iff.mp (he ▸ hYX : Y.carrier ⊂ {e})]
  have hempty : ({e} : Finset E) ⊆ ∅ := he ▸ (hlub.2 hsub : X.carrier ⊆ ∅)
  exact Finset.notMem_empty e (hempty (Finset.mem_singleton_self e))

private lemma posetSupIrred_of_erase_ub {E : Type*} [DecidableEq E] {D : PreDSC E}
    {X : CompleteEventSet D} {e : E} (he : e ∈ X.carrier)
    (hcomp : IsCompleteEventSet D (X.carrier.erase e))
    (hnot : ∀ Y : CompleteEventSet D, Y < X → e ∉ Y.carrier) : PosetSupIrred X := by
  intro hlub
  let M : CompleteEventSet D := ⟨X.carrier.erase e, hcomp⟩
  have hXM : X ≤ M := hlub.2 fun Y hYX ↦ Finset.subset_erase.mpr ⟨hYX.1, hnot Y hYX⟩
  exact (Finset.mem_erase.mp (hXM he)).1 rfl

/-! #### 4-Event, 13-Element DSC `d4DSC` -/

/-- Events `a`, `b`, `c`, `w` of the 13-element counterexample `d4DSC`. -/
inductive D4Event : Type | a | b | c | w deriving DecidableEq, Repr

/-- `Fintype` structure on `D4Event` enumerating `a`, `b`, `c`, and `w`. -/
instance instFintypeD4Event : Fintype D4Event :=
  ⟨{.a, .b, .c, .w}, fun x ↦ by cases x <;> decide⟩

/-- The 4-event DSC `d4DSC`: `a, b, c` have empty prerequisites and `w` depends on `{a}` or
`{b, c}`. -/
def d4DSC : DSC D4Event where
  deps | .a => {∅} | .b => {∅} | .c => {∅} | .w => {{.a}, {.b, .c}}
  complete_of_mem_deps := by decide
  notMem_of_mem_deps := by decide

/-- The reachable dependency poset of `d4DSC` has `13` elements. -/
theorem card_completeEventSet_d4DSC : Fintype.card (CompleteEventSet d4DSC.toPreDSC) = 13 := by
  decide

/-- Complete event set `{a, w}` in `d4DSC`. -/
def d4SetAW : CompleteEventSet d4DSC.toPreDSC := ⟨{.a, .w}, by decide⟩

/-- Inflationary join-preserving nucleus `j4Nucleus(X) = X ⊔ {a, w}` on `CompleteEventSet d4DSC`. -/
def j4Nucleus : Nucleus (CompleteEventSet d4DSC.toPreDSC) where
  toFun X := ⟨X.carrier ∪ d4SetAW.carrier, isCompleteEventSet_union X.isComplete d4SetAW.isComplete⟩
  map_inf' X Y := by
    refine le_antisymm (le_inf
      (Finset.union_subset_union_left (inf_le_left (a := X) (b := Y)))
      (Finset.union_subset_union_left (inf_le_right (a := X) (b := Y)))) ?_
    have hZcomp : IsCompleteEventSet d4DSC.toPreDSC ((X.carrier ∩ Y.carrier).erase .w) := by
      intro x hx; obtain ⟨hxne, _⟩ := Finset.mem_erase.mp hx
      cases x <;> [exact ⟨∅, by decide, Finset.empty_subset _⟩;
        exact ⟨∅, by decide, Finset.empty_subset _⟩;
        exact ⟨∅, by decide, Finset.empty_subset _⟩; exact False.elim (hxne rfl)]
    have hZle : (⟨(X.carrier ∩ Y.carrier).erase .w, hZcomp⟩ :
        CompleteEventSet d4DSC.toPreDSC) ≤ X ⊓ Y :=
      le_inf ((Finset.erase_subset _ _).trans Finset.inter_subset_left)
        ((Finset.erase_subset _ _).trans Finset.inter_subset_right)
    let JX : CompleteEventSet d4DSC.toPreDSC :=
      ⟨X.carrier ∪ d4SetAW.carrier, isCompleteEventSet_union X.isComplete d4SetAW.isComplete⟩
    let JY : CompleteEventSet d4DSC.toPreDSC :=
      ⟨Y.carrier ∪ d4SetAW.carrier, isCompleteEventSet_union Y.isComplete d4SetAW.isComplete⟩
    intro e he
    have heX : e ∈ X.carrier ∪ d4SetAW.carrier := (inf_le_left (a := JX) (b := JY)) he
    have heY : e ∈ Y.carrier ∪ d4SetAW.carrier := (inf_le_right (a := JX) (b := JY)) he
    change e ∈ (X ⊓ Y).carrier ∪ d4SetAW.carrier
    by_cases heaw : e ∈ d4SetAW.carrier
    · exact Finset.mem_union_right _ heaw
    · exact Finset.mem_union_left _ (hZle (Finset.mem_erase.mpr ⟨fun h ↦ heaw (by subst h; decide),
        Finset.mem_inter.mpr ⟨(Finset.mem_union.mp heX).resolve_right heaw,
          (Finset.mem_union.mp heY).resolve_right heaw⟩⟩))
  idempotent' X := by
    change (X.carrier ∪ d4SetAW.carrier) ∪ d4SetAW.carrier ⊆ X.carrier ∪ d4SetAW.carrier
    rw [Finset.union_assoc, Finset.union_idempotent]
  le_apply' _ := Finset.subset_union_left

@[simp] lemma j4Nucleus_carrier (X : CompleteEventSet d4DSC.toPreDSC) :
    (j4Nucleus X).carrier = X.carrier ∪ d4SetAW.carrier := rfl

/-- `j4Nucleus` preserves binary joins (`SupHom`). -/
@[simp] lemma j4Nucleus_map_sup (X Y : CompleteEventSet d4DSC.toPreDSC) :
    j4Nucleus (X ⊔ Y) = j4Nucleus X ⊔ j4Nucleus Y := by
  apply CompleteEventSet.ext; ext x
  simp only [j4Nucleus_carrier, completeEventSet_sup_carrier, Finset.mem_union]; tauto

/-- Although `j4Nucleus` is an inflationary join-preserving ponucleus (`Nucleus` and `SupHom`) on
`CompleteEventSet d4DSC.toPreDSC`, its join-irreducible basis extension `blPosetMap j4Nucleus`
fails to preserve binary meets on `LowerSet {p // PosetSupIrred p}`. -/
theorem blPosetMap_j4Nucleus_not_map_inf :
    ∃ K₁ K₂ : LowerSet {p : CompleteEventSet d4DSC.toPreDSC // PosetSupIrred p},
      blPosetMap j4Nucleus (K₁ ⊓ K₂) ≠ blPosetMap j4Nucleus K₁ ⊓ blPosetMap j4Nucleus K₂ := by
  let P := CompleteEventSet d4DSC.toPreDSC
  let Xa : P := ⟨{.a}, by decide⟩
  let Xb : P := ⟨{.b}, by decide⟩
  let Xc : P := ⟨{.c}, by decide⟩
  have hqa : PosetSupIrred Xa := posetSupIrred_of_card_eq_one rfl
  have hqb : PosetSupIrred Xb := posetSupIrred_of_card_eq_one rfl
  have hqc : PosetSupIrred Xc := posetSupIrred_of_card_eq_one rfl
  refine ⟨DAIdeal.posetSupIrredEmbed P Xb, DAIdeal.posetSupIrredEmbed P Xc, fun heq ↦ ?_⟩
  have hBC_bot : Xb ⊓ Xc = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
    have h1 : x ∈ ({.b} : Finset D4Event) := (inf_le_left (a := Xb) (b := Xc)) hx
    have h2 : x ∈ ({.c} : Finset D4Event) := (inf_le_right (a := Xb) (b := Xc)) hx
    revert h1 h2; cases x <;> decide
  have hq_rhs : (⟨Xa, hqa⟩ : {p : P // PosetSupIrred p}) ∈
      blPosetMap j4Nucleus (DAIdeal.posetSupIrredEmbed P Xb) ⊓
        blPosetMap j4Nucleus (DAIdeal.posetSupIrredEmbed P Xc) := by
    rw [LowerSet.mem_inf_iff, mem_blPosetMap_iff, mem_blPosetMap_iff]
    exact ⟨⟨⟨Xb, hqb⟩, DAIdeal.mem_posetSupIrredEmbed_iff.mpr le_rfl,
        show Xa ≤ j4Nucleus Xb from by decide⟩,
      ⟨⟨Xc, hqc⟩, DAIdeal.mem_posetSupIrredEmbed_iff.mpr le_rfl,
        show Xa ≤ j4Nucleus Xc from by decide⟩⟩
  rw [← heq, ← DAIdeal.posetSupIrredEmbed_inf, hBC_bot, mem_blPosetMap_iff] at hq_rhs
  obtain ⟨p, hp_bot, _⟩ := hq_rhs
  exact not_posetSupIrred_bot (eq_bot_iff.mpr (DAIdeal.mem_posetSupIrredEmbed_iff.mp hp_bot) ▸ p.2)

/-! #### 7-Event, 26-Element DSC `d6DSC` (Preserving `⊥` and `⊤`) -/

/-- Events `r, a, b, c, w, u, v` of the 26-element counterexample `d6DSC`. -/
inductive D6Event : Type | r | a | b | c | w | u | v deriving DecidableEq, Repr

/-- `Fintype` structure on `D6Event` enumerating `r`, `a`, `b`, `c`, `w`, `u`, and `v`. -/
instance instFintypeD6Event : Fintype D6Event :=
  ⟨{.r, .a, .b, .c, .w, .u, .v}, fun x ↦ by cases x <;> decide⟩

/-- The 7-event DSC `d6DSC`: root `r` has no prerequisites, `a, b, c` depend on `{r}`, `w` depends
on `{r, a}` or `{r, b, c}`, and `u, v` each depend on `{r, b, c}`. -/
def d6DSC : DSC D6Event where
  deps
    | .r => {∅} | .a => {{.r}} | .b => {{.r}} | .c => {{.r}}
    | .w => {{.r, .a}, {.r, .b, .c}} | .u => {{.r, .b, .c}} | .v => {{.r, .b, .c}}
  complete_of_mem_deps := by
    intro e Y hY; cases e <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hY
    · subst hY; exact isCompleteEventSet_empty _
    all_goals first | (subst hY; decide) | (rcases hY with rfl | rfl <;> decide)
  notMem_of_mem_deps := by
    intro e Y hY; cases e <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hY
    all_goals first | (subst hY; decide) | (rcases hY with rfl | rfl <;> decide)

/-- The reachable dependency poset of `d6DSC` has `26` elements. -/
theorem card_completeEventSet_d6DSC : Fintype.card (CompleteEventSet d6DSC.toPreDSC) = 26 := by
  let masks : List (D6Event → Bool) :=
    (List.product [false, true] (List.product [false, true] (List.product [false, true]
    (List.product [false, true] (List.product [false, true]
      (List.product [false, true] [false, true])))))).map fun ⟨b0, b1, b2, b3, b4, b5, b6⟩ x ↦
      match x with
      | .r => b0 | .a => b1 | .b => b2 | .c => b3 | .w => b4 | .u => b5 | .v => b6
  have hmem : ∀ m : D6Event → Bool, m ∈ masks := fun m ↦ List.mem_map.mpr
    ⟨(m .r, m .a, m .b, m .c, m .w, m .u, m .v),
      by cases m .r <;> cases m .a <;> cases m .b <;> cases m .c <;>
        cases m .w <;> cases m .u <;> cases m .v <;> decide, by funext x; cases x <;> rfl⟩
  have hnd : masks.Nodup := by
    have hb : ([false, true] : List Bool).Nodup := by decide
    refine List.Nodup.map (fun ⟨a0, a1, a2, a3, a4, a5, a6⟩ ⟨b0, b1, b2, b3, b4, b5, b6⟩ h ↦ ?_)
      (hb.product (hb.product (hb.product (hb.product (hb.product (hb.product hb))))))
    have h0 := congrFun h .r; have h1 := congrFun h .a; have h2 := congrFun h .b
    have h3 := congrFun h .c; have h4 := congrFun h .w; have h5 := congrFun h .u
    have h6 := congrFun h .v; dsimp at h0 h1 h2 h3 h4 h5 h6
    subst h0 h1 h2 h3 h4 h5 h6; rfl
  let valid := masks.filter fun m ↦ decide (IsCompleteEventSet d6DSC.toPreDSC (Finset.univ.filter
    fun x ↦ m x))
  let eqv : CompleteEventSet d6DSC.toPreDSC ≃ {m : D6Event → Bool // m ∈ valid} :=
    { toFun := fun X ↦ ⟨fun x ↦ decide (x ∈ X.carrier), List.mem_filter.mpr ⟨hmem _, by
        have hs : (Finset.univ.filter fun x : D6Event ↦ decide (x ∈ X.carrier)) = X.carrier := by
          ext x; simp
        rw [hs]; exact decide_eq_true X.isComplete⟩⟩
      invFun := fun m ↦ ⟨Finset.univ.filter fun x ↦ m.1 x,
        of_decide_eq_true (List.mem_filter.mp m.2).2⟩
      left_inv := fun X ↦ by apply CompleteEventSet.ext; ext x; simp
      right_inv := fun m ↦ by apply Subtype.ext; funext x; simp }
  let fFin : Fintype {m : D6Event → Bool // m ∈ valid} :=
    ⟨valid.attach.toFinset, fun m ↦ List.mem_toFinset.mpr (List.mem_attach _ m)⟩
  rw [@Fintype.card_congr _ _ _ fFin eqv]
  change valid.attach.toFinset.card = 26
  rw [List.toFinset_card_of_nodup (List.Nodup.attach (List.Nodup.filter _ hnd)), List.length_attach]
  decide

private lemma d6_mem_r_of_ne_bot {X : CompleteEventSet d6DSC.toPreDSC} (hX : X ≠ ⊥) :
    .r ∈ X.carrier := by
  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ hX (CompleteEventSet.ext hemp)
  obtain ⟨Y, hYD, hYX⟩ := X.isComplete e he
  cases e <;> simp only [d6DSC, Finset.mem_insert, Finset.mem_singleton] at hYD
  · exact he
  all_goals first | (subst hYD; exact hYX (by decide)) |
    (rcases hYD with rfl | rfl <;> exact hYX (by decide))

/-- Complete event set `{r}` in `d6DSC`. -/
def d6SetR : CompleteEventSet d6DSC.toPreDSC := ⟨{.r}, by decide⟩
/-- Complete event set `{r, a, w}` in `d6DSC`. -/
def d6SetRAW : CompleteEventSet d6DSC.toPreDSC := ⟨{.r, .a, .w}, by decide⟩
/-- Complete event set `{r, b}` in `d6DSC`. -/
def d6SetRB : CompleteEventSet d6DSC.toPreDSC := ⟨{.r, .b}, by decide⟩
/-- Complete event set `{r, c}` in `d6DSC`. -/
def d6SetRC : CompleteEventSet d6DSC.toPreDSC := ⟨{.r, .c}, by decide⟩
/-- Complete event set `{r, b, c}` in `d6DSC`. -/
def d6SetRBC : CompleteEventSet d6DSC.toPreDSC := ⟨{.r, .b, .c}, by decide⟩
/-- Complete event set `{r, b, c, w}` in `d6DSC`. -/
def d6SetRBCW : CompleteEventSet d6DSC.toPreDSC := ⟨{.r, .b, .c, .w}, by decide⟩
/-- Complete event set `{r, b, c, u}` in `d6DSC`. -/
def d6SetRBCU : CompleteEventSet d6DSC.toPreDSC := ⟨{.r, .b, .c, .u}, by decide⟩
/-- Complete event set `{r, b, c, v}` in `d6DSC`. -/
def d6SetRBCV : CompleteEventSet d6DSC.toPreDSC := ⟨{.r, .b, .c, .v}, by decide⟩

/-- Underlying endofunction of `j6Nucleus` on `CompleteEventSet d6DSC.toPreDSC`. -/
noncomputable def j6Fun (X : CompleteEventSet d6DSC.toPreDSC) : CompleteEventSet d6DSC.toPreDSC :=
  @ite _ (X = ⊥) (Classical.propDecidable _) ⊥
    ⟨X.carrier ∪ d6SetRAW.carrier, isCompleteEventSet_union X.isComplete d6SetRAW.isComplete⟩

private lemma j6Fun_carrier_of_ne_bot {X : CompleteEventSet d6DSC.toPreDSC} (hX : X ≠ ⊥) :
    (j6Fun X).carrier = X.carrier ∪ d6SetRAW.carrier := by simp [j6Fun, hX]

private lemma j6Fun_mono : Monotone j6Fun := fun X Y hXY ↦ by
  by_cases hX : X = ⊥ <;> by_cases hY : Y = ⊥ <;> simp only [j6Fun, hX, hY, ↓reduceIte]
  · exact le_rfl
  · exact bot_le
  · exact False.elim (hX (eq_bot_iff.mpr (hY ▸ hXY)))
  · exact Finset.union_subset_union_left hXY

/-- Inflationary join-preserving nucleus `j6Nucleus` on `CompleteEventSet d6DSC`, sending `⊥ ↦ ⊥`
and `X ↦ X ⊔ {r, a, w}` for `X ≠ ⊥`. -/
noncomputable def j6Nucleus : Nucleus (CompleteEventSet d6DSC.toPreDSC) where
  toFun := j6Fun
  map_inf' X Y := by
    refine le_antisymm (le_inf (j6Fun_mono inf_le_left) (j6Fun_mono inf_le_right)) ?_
    by_cases hX : X = ⊥
    · subst hX; simp [j6Fun]
    by_cases hY : Y = ⊥
    · subst hY; simp [j6Fun]
    have hrX := d6_mem_r_of_ne_bot hX; have hrY := d6_mem_r_of_ne_bot hY
    have hXY_ne : X ⊓ Y ≠ ⊥ := fun hbot ↦ (by decide : ¬ d6SetR ≤ ⊥)
      (hbot ▸ le_inf (Finset.singleton_subset_iff.mpr hrX) (Finset.singleton_subset_iff.mpr hrY))
    intro e he
    have heX : e ∈ (j6Fun X).carrier := (inf_le_left (a := j6Fun X) (b := j6Fun Y)) he
    have heY : e ∈ (j6Fun Y).carrier := (inf_le_right (a := j6Fun X) (b := j6Fun Y)) he
    change e ∈ (j6Fun (X ⊓ Y)).carrier
    rw [j6Fun_carrier_of_ne_bot hX] at heX; rw [j6Fun_carrier_of_ne_bot hY] at heY
    rw [j6Fun_carrier_of_ne_bot hXY_ne]
    by_cases he_raw : e ∈ d6SetRAW.carrier
    · exact Finset.mem_union_right _ he_raw
    · have hex : e ∈ X.carrier := (Finset.mem_union.mp heX).resolve_right he_raw
      have hey : e ∈ Y.carrier := (Finset.mem_union.mp heY).resolve_right he_raw
      obtain ⟨W₁, hW₁D, hW₁X⟩ := X.isComplete e hex
      obtain ⟨W₂, hW₂D, hW₂Y⟩ := Y.isComplete e hey
      have huniq : W₁ = W₂ := by
        cases e <;> simp only [d6DSC, Finset.mem_singleton] at hW₁D hW₂D
        · exact absurd (by decide : D6Event.r ∈ d6SetRAW.carrier) he_raw
        · exact absurd (by decide : D6Event.a ∈ d6SetRAW.carrier) he_raw
        · exact hW₁D.trans hW₂D.symm
        · exact hW₁D.trans hW₂D.symm
        · exact absurd (by decide : D6Event.w ∈ d6SetRAW.carrier) he_raw
        · exact hW₁D.trans hW₂D.symm
        · exact hW₁D.trans hW₂D.symm
      have hle : (⟨insert e W₁, d6DSC.isCompleteEventSet_insert hW₁D⟩ :
          CompleteEventSet d6DSC.toPreDSC) ≤ X ⊓ Y := le_inf
        (Finset.insert_subset_iff.mpr ⟨hex, hW₁X⟩)
        (Finset.insert_subset_iff.mpr ⟨hey, huniq ▸ hW₂Y⟩)
      exact Finset.mem_union_left _ (hle (Finset.mem_insert_self e W₁))
  idempotent' X := by
    by_cases hX : X = ⊥
    · subst hX; simp [j6Fun]
    by_cases hY : j6Fun X = ⊥
    · rw [hY]; simp [j6Fun]
    change (j6Fun (j6Fun X)).carrier ⊆ (j6Fun X).carrier
    rw [j6Fun_carrier_of_ne_bot hY, j6Fun_carrier_of_ne_bot hX,
      Finset.union_assoc, Finset.union_idempotent]
  le_apply' X := by
    by_cases hX : X = ⊥
    · simp [j6Fun, hX]
    · simp only [j6Fun, hX, ↓reduceIte]; exact Finset.subset_union_left

/-- `j6Nucleus` fixes `⊥`. -/
@[simp] lemma j6Nucleus_bot : j6Nucleus ⊥ = ⊥ := by change j6Fun ⊥ = ⊥; simp [j6Fun]

/-- `j6Nucleus` fixes `⊤`. -/
lemma j6Nucleus_top : j6Nucleus ⊤ = ⊤ := map_top j6Nucleus

/-- Carrier of `j6Nucleus X` for nonempty `X`. -/
lemma j6Nucleus_apply_of_ne_bot {X : CompleteEventSet d6DSC.toPreDSC} (hX : X ≠ ⊥) :
    (j6Nucleus X).carrier = X.carrier ∪ d6SetRAW.carrier := j6Fun_carrier_of_ne_bot hX

/-- `j6Nucleus` preserves all binary joins (`SupHom`). -/
@[simp] lemma j6Nucleus_map_sup (X Y : CompleteEventSet d6DSC.toPreDSC) :
    j6Nucleus (X ⊔ Y) = j6Nucleus X ⊔ j6Nucleus Y := by
  by_cases hX : X = ⊥
  · subst hX; simp
  by_cases hY : Y = ⊥
  · subst hY; simp
  have hXY : X ⊔ Y ≠ ⊥ := fun h ↦ hX (eq_bot_iff.mpr (h ▸ le_sup_left))
  apply CompleteEventSet.ext
  rw [completeEventSet_sup_carrier, j6Nucleus_apply_of_ne_bot hXY,
    j6Nucleus_apply_of_ne_bot hX, j6Nucleus_apply_of_ne_bot hY, completeEventSet_sup_carrier]
  ext x; simp only [Finset.mem_union]; tauto

/-- In `d6DSC`, the pair `{d6SetRB, d6SetRC}` (`{{r, b}, {r, c}}`) is admissible with least upper
bound `d6SetRBC` (`{r, b, c}`). -/
theorem isAdmissible_d6_pair_rb_rc :
    IsAdmissible ({d6SetRB, d6SetRC} : Set (CompleteEventSet d6DSC.toPreDSC)) := by
  have hsup : d6SetRB ⊔ d6SetRC = d6SetRBC :=
    CompleteEventSet.ext (by rw [completeEventSet_sup_carrier]; decide)
  refine ⟨d6SetRBC, ⟨by rintro Z (rfl | rfl) <;> decide, fun U hU ↦ hsup ▸ sup_le
    (hU (Set.mem_insert _ _)) (hU (Set.mem_insert_of_mem _ rfl))⟩, fun X ↦
    ⟨by rintro _ ⟨s, rfl | rfl, rfl⟩ <;> exact inf_le_inf_left X (by decide), fun U hU ↦ ?_⟩⟩
  have hB : X ⊓ d6SetRB ≤ U := hU ⟨d6SetRB, Set.mem_insert _ _, rfl⟩
  have hC : X ⊓ d6SetRC ≤ U := hU ⟨d6SetRC, Set.mem_insert_of_mem _ rfl, rfl⟩
  by_cases hX : X = ⊥
  · subst hX; simp
  · have hrX := d6_mem_r_of_ne_bot hX
    intro e he
    have heX : e ∈ X.carrier := (inf_le_left (a := X) (b := d6SetRBC)) he
    have heRBC : e ∈ ({.r, .b, .c} : Finset D6Event) := (inf_le_right (a := X) (b := d6SetRBC)) he
    rcases (by revert heRBC; cases e <;> decide : e = .r ∨ e = .b ∨ e = .c) with rfl | rfl | rfl
    · exact ((le_inf (Finset.singleton_subset_iff.mpr hrX) (by decide) :
        d6SetR ≤ X ⊓ d6SetRB).trans hB) (by decide)
    · exact ((le_inf (Finset.insert_subset_iff.mpr ⟨hrX, Finset.singleton_subset_iff.mpr heX⟩)
        le_rfl : d6SetRB ≤ X ⊓ d6SetRB).trans hB) (by decide)
    · exact ((le_inf (Finset.insert_subset_iff.mpr ⟨hrX, Finset.singleton_subset_iff.mpr heX⟩)
        le_rfl : d6SetRC ≤ X ⊓ d6SetRC).trans hC) (by decide)

private lemma posetSupIrred_d6SetRBCW : PosetSupIrred d6SetRBCW := by
  refine posetSupIrred_of_erase_ub (e := .w) (by decide) (by decide) fun Y hY hwY ↦ ?_
  obtain ⟨W, hWD, hWY⟩ := Y.isComplete .w hwY
  simp only [d6DSC, Finset.mem_insert, Finset.mem_singleton] at hWD
  rcases hWD with rfl | rfl
  · exact absurd (hY.1 (hWY (by decide)) : D6Event.a ∈ d6SetRBCW.carrier) (by decide)
  · exact hY.not_ge fun z hz ↦ (by revert hz; cases z <;> decide :
      z = .w ∨ z ∈ ({.r, .b, .c} : Finset D6Event)).elim (fun h ↦ h ▸ hwY) (fun h ↦ hWY h)

private lemma posetSupIrred_d6SetRBCU : PosetSupIrred d6SetRBCU := by
  refine posetSupIrred_of_erase_ub (e := .u) (by decide) (by decide) fun Y hY huY ↦ ?_
  obtain ⟨W, hWD, hWY⟩ := Y.isComplete .u huY
  simp only [d6DSC, Finset.mem_singleton] at hWD; subst hWD
  exact hY.not_ge fun z hz ↦ (by revert hz; cases z <;> decide :
    z = .u ∨ z ∈ ({.r, .b, .c} : Finset D6Event)).elim (fun h ↦ h ▸ huY) (fun h ↦ hWY h)

private lemma posetSupIrred_d6SetRBCV : PosetSupIrred d6SetRBCV := by
  refine posetSupIrred_of_erase_ub (e := .v) (by decide) (by decide) fun Y hY hvY ↦ ?_
  obtain ⟨W, hWD, hWY⟩ := Y.isComplete .v hvY
  simp only [d6DSC, Finset.mem_singleton] at hWD; subst hWD
  exact hY.not_ge fun z hz ↦ (by revert hz; cases z <;> decide :
    z = .v ∨ z ∈ ({.r, .b, .c} : Finset D6Event)).elim (fun h ↦ h ▸ hvY) (fun h ↦ hWY h)

/-- On `d6DSC`, `DAIdeal.blEmbed _ ∘ j6Nucleus` fails to preserve the admissible join
`d6SetRB ⊔ d6SetRC = d6SetRBC`. -/
theorem blEmbed_comp_j6Nucleus_not_admissible_join :
    DAIdeal.blEmbed _ (j6Nucleus d6SetRBC) ≠
      DAIdeal.blEmbed _ (j6Nucleus d6SetRB) ⊔ DAIdeal.blEmbed _ (j6Nucleus d6SetRC) := by
  intro heq
  let P := CompleteEventSet d6DSC.toPreDSC
  let e := DAIdeal.daIdealOrderIsoLowerSetPosetSupIrred P
  let q : {p : P // PosetSupIrred p} := ⟨d6SetRBCW, posetSupIrred_d6SetRBCW⟩
  have h1 := congrArg e heq
  rw [map_sup, DAIdeal.daIdealOrderIsoLowerSetPosetSupIrred_blEmbed,
    DAIdeal.daIdealOrderIsoLowerSetPosetSupIrred_blEmbed,
    DAIdeal.daIdealOrderIsoLowerSetPosetSupIrred_blEmbed] at h1
  have hq_lhs : q ∈ DAIdeal.posetSupIrredEmbed P (j6Nucleus d6SetRBC) := by
    rw [DAIdeal.mem_posetSupIrredEmbed_iff]
    change d6SetRBCW.carrier ⊆ (j6Nucleus d6SetRBC).carrier
    rw [j6Nucleus_apply_of_ne_bot (by decide)]; decide
  rw [h1, LowerSet.mem_sup_iff, DAIdeal.mem_posetSupIrredEmbed_iff,
    DAIdeal.mem_posetSupIrredEmbed_iff] at hq_lhs
  rcases hq_lhs with hleB | hleC
  · have hc : D6Event.c ∈ (j6Nucleus d6SetRB).carrier := hleB (by decide)
    rw [j6Nucleus_apply_of_ne_bot (by decide)] at hc; exact absurd hc (by decide)
  · have hb : D6Event.b ∈ (j6Nucleus d6SetRC).carrier := hleC (by decide)
    rw [j6Nucleus_apply_of_ne_bot (by decide)] at hb; exact absurd hb (by decide)

/-- Despite `j6Nucleus` preserving `⊥`, `⊤`, binary meets, and binary joins, no `LatticeHom` on
`DAIdeal (CompleteEventSet d6DSC.toPreDSC)` extends `j6Nucleus` along `DAIdeal.blEmbed`. -/
theorem not_exists_latticeHom_daIdeal_d6 :
    ¬ ∃ φ : LatticeHom (DAIdeal (CompleteEventSet d6DSC.toPreDSC))
        (DAIdeal (CompleteEventSet d6DSC.toPreDSC)),
      ∀ p, φ (DAIdeal.blEmbed _ p) = DAIdeal.blEmbed _ (j6Nucleus p) := by
  rintro ⟨φ, hφ⟩
  let P := CompleteEventSet d6DSC.toPreDSC
  have hsup : d6SetRB ⊔ d6SetRC = d6SetRBC :=
    CompleteEventSet.ext (by rw [completeEventSet_sup_carrier]; decide)
  have hlub : IsLUB ({d6SetRB, d6SetRC} : Set P) d6SetRBC :=
    ⟨by rintro _ (rfl | rfl) <;> decide,
      fun _ hw ↦ hsup ▸ sup_le (hw (Set.mem_insert _ _)) (hw (Set.mem_insert_of_mem _ rfl))⟩
  have hbl : DAIdeal.blEmbed P d6SetRBC =
      DAIdeal.blEmbed P d6SetRB ⊔ DAIdeal.blEmbed P d6SetRC := by
    rw [DAIdeal.blEmbed_eq_iSup_of_isAdmissible isAdmissible_d6_pair_rb_rc hlub]
    exact le_antisymm (iSup₂_le fun s hs ↦ by rcases hs with rfl | rfl <;>
      [exact le_sup_left; exact le_sup_right])
      (sup_le (le_biSup (DAIdeal.blEmbed P) (Set.mem_insert _ _))
        (le_biSup (DAIdeal.blEmbed P) (Set.mem_insert_of_mem _ rfl)))
  have hmap := congrArg φ hbl
  rw [map_sup, hφ, hφ, hφ] at hmap
  exact blEmbed_comp_j6Nucleus_not_admissible_join hmap

/-- Even though `j6Nucleus` fixes `⊥` and `⊤` and preserves all binary meets and joins on
`CompleteEventSet d6DSC.toPreDSC`, `blPosetMap j6Nucleus` fails to preserve binary meets on
`LowerSet {p // PosetSupIrred p}`. -/
theorem blPosetMap_j6Nucleus_not_map_inf :
    ∃ K₁ K₂ : LowerSet {p : CompleteEventSet d6DSC.toPreDSC // PosetSupIrred p},
      blPosetMap j6Nucleus (K₁ ⊓ K₂) ≠ blPosetMap j6Nucleus K₁ ⊓ blPosetMap j6Nucleus K₂ := by
  let P := CompleteEventSet d6DSC.toPreDSC
  let qu : {p : P // PosetSupIrred p} := ⟨d6SetRBCU, posetSupIrred_d6SetRBCU⟩
  let qv : {p : P // PosetSupIrred p} := ⟨d6SetRBCV, posetSupIrred_d6SetRBCV⟩
  let qw : {p : P // PosetSupIrred p} := ⟨d6SetRBCW, posetSupIrred_d6SetRBCW⟩
  let K₁ := DAIdeal.posetSupIrredEmbed P d6SetRBCU
  let K₂ := DAIdeal.posetSupIrredEmbed P d6SetRBCV
  refine ⟨K₁, K₂, fun heq ↦ ?_⟩
  have hqw_rhs : qw ∈ blPosetMap j6Nucleus K₁ ⊓ blPosetMap j6Nucleus K₂ := by
    rw [LowerSet.mem_inf_iff, mem_blPosetMap_iff, mem_blPosetMap_iff]
    refine ⟨⟨qu, DAIdeal.mem_posetSupIrredEmbed_iff.mpr le_rfl, ?_⟩,
      ⟨qv, DAIdeal.mem_posetSupIrredEmbed_iff.mpr le_rfl, ?_⟩⟩ <;>
      [change d6SetRBCW.carrier ⊆ (j6Nucleus d6SetRBCU).carrier;
       change d6SetRBCW.carrier ⊆ (j6Nucleus d6SetRBCV).carrier] <;>
      rw [j6Nucleus_apply_of_ne_bot (by decide)] <;> decide
  rw [← heq, ← DAIdeal.posetSupIrredEmbed_inf, mem_blPosetMap_iff] at hqw_rhs
  obtain ⟨p, hp_inf, hqw_le⟩ := hqw_rhs
  have hp_le_rbc : p.1 ≤ d6SetRBC := fun z hz ↦ by
    have hz1 := (inf_le_left (a := d6SetRBCU) (b := d6SetRBCV)) (hp_inf hz)
    have hz2 := (inf_le_right (a := d6SetRBCU) (b := d6SetRBCV)) (hp_inf hz)
    revert hz1 hz2; cases z <;> decide
  have hnot_rbc : ¬ PosetSupIrred d6SetRBC := by
    rw [posetSupIrred_iff, not_not]
    have hsup : d6SetRB ⊔ d6SetRC = d6SetRBC :=
      CompleteEventSet.ext (by rw [completeEventSet_sup_carrier]; decide)
    exact ⟨fun _ hy ↦ hy.le, fun _ hw ↦ hsup ▸ sup_le
      (hw (by decide : d6SetRB < d6SetRBC)) (hw (by decide : d6SetRC < d6SetRBC))⟩
  have hp_ne_bot : p.1 ≠ ⊥ := fun hb ↦ not_posetSupIrred_bot (hb ▸ p.2)
  have hrp : .r ∈ p.1.carrier := d6_mem_r_of_ne_bot hp_ne_bot
  have hnot_bc : ¬ (D6Event.b ∈ p.1.carrier ∧ D6Event.c ∈ p.1.carrier) := fun ⟨hbp, hcp⟩ ↦
    hnot_rbc (le_antisymm hp_le_rbc (fun z hz ↦ by
      rcases (by revert hz; cases z <;> decide : z = .r ∨ z = .b ∨ z = .c) with
        rfl | rfl | rfl <;> assumption) ▸ p.2)
  rw [not_and_or] at hnot_bc
  rcases hnot_bc with hnb | hnc
  · have hb : D6Event.b ∈ (j6Nucleus p.1).carrier := hqw_le (by decide)
    rw [j6Nucleus_apply_of_ne_bot hp_ne_bot] at hb
    exact hnb ((Finset.mem_union.mp hb).resolve_right (by decide))
  · have hc : D6Event.c ∈ (j6Nucleus p.1).carrier := hqw_le (by decide)
    rw [j6Nucleus_apply_of_ne_bot hp_ne_bot] at hc
    exact hnc ((Finset.mem_union.mp hc).resolve_right (by decide))

end BasisExtensionCounterexamples

/-! ### 5. Sharp Repaired Theorem 4.2 (`blLiftNucleus`) and Non-Vacuity on `S₇` -/

section RepairedTheorem42

section GeneralSemilattice

variable {P : Type*} [SemilatticeInf P]

/-- For any inflationary `j : Nucleus P`, the indexed supremum of `blEmbed P (j x)` is `⊤`. -/
lemma iSup_blEmbed_apply_eq_top (j : Nucleus P) : ⨆ x : P, DAIdeal.blEmbed P (j x) = ⊤ :=
  eq_top_iff.mpr <| (DAIdeal.sSup_blEmbed_eq ⊤).symm.le.trans <|
    iSup₂_le fun x _ ↦ le_iSup_of_le x (DAIdeal.blEmbed_le_iff.mpr Nucleus.le_apply)

/-- Canonical `FrameHom` lifting `DAIdeal.blEmbed P ∘ j` for a `Nucleus P` whose composition with
`DAIdeal.blEmbed P` preserves joins of admissible subsets. -/
noncomputable def blLiftFrameHom (j : Nucleus P)
    (hadm : ∀ ⦃S : Set P⦄ ⦃u : P⦄, IsAdmissible S → IsLUB S u →
      DAIdeal.blEmbed P (j u) = ⨆ s ∈ S, DAIdeal.blEmbed P (j s)) :
    FrameHom (DAIdeal P) (DAIdeal P) :=
  DAIdeal.liftFrameHom (fun p ↦ DAIdeal.blEmbed P (j p))
    (fun a b ↦ by rw [map_inf j a b, DAIdeal.blEmbed_inf]) (iSup_blEmbed_apply_eq_top j) hadm

/-- For any meet-semilattice `P` and any `j : Nucleus P` such that `DAIdeal.blEmbed P ∘ j` preserves
admissible joins, `DAIdeal.liftFrameHom` lifts `j` to a join-preserving `Nucleus (DAIdeal P)`
extending `j` along `DAIdeal.blEmbed P`. -/
noncomputable def blLiftNucleus (j : Nucleus P)
    (hadm : ∀ ⦃S : Set P⦄ ⦃u : P⦄, IsAdmissible S → IsLUB S u →
      DAIdeal.blEmbed P (j u) = ⨆ s ∈ S, DAIdeal.blEmbed P (j s)) :
    Nucleus (DAIdeal P) where
  toFun := blLiftFrameHom j hadm
  map_inf' := map_inf (blLiftFrameHom j hadm)
  idempotent' I := by
    change blLiftFrameHom j hadm (⨆ a ∈ I, DAIdeal.blEmbed P (j a)) ≤
      ⨆ a ∈ I, DAIdeal.blEmbed P (j a)
    rw [map_iSup₂]; refine iSup₂_le fun a ha ↦ ?_
    have hbl : blLiftFrameHom j hadm (DAIdeal.blEmbed P (j a)) = DAIdeal.blEmbed P (j a) := by
      rw [blLiftFrameHom, DAIdeal.liftFrameHom_blEmbed, j.idempotent]
    exact hbl.le.trans (le_biSup (fun x ↦ DAIdeal.blEmbed P (j x)) ha)
  le_apply' I := (DAIdeal.sSup_blEmbed_eq I).symm.le.trans <|
    iSup₂_mono fun _ _ ↦ DAIdeal.blEmbed_le_iff.mpr Nucleus.le_apply

/-- Explicit formula for `blLiftNucleus`: `blLiftNucleus j hadm I = ⨆ a ∈ I, blEmbed P (j a)`. -/
lemma blLiftNucleus_apply (j : Nucleus P)
    (hadm : ∀ ⦃S : Set P⦄ ⦃u : P⦄, IsAdmissible S → IsLUB S u →
      DAIdeal.blEmbed P (j u) = ⨆ s ∈ S, DAIdeal.blEmbed P (j s))
    (I : DAIdeal P) : blLiftNucleus j hadm I = ⨆ a ∈ I, DAIdeal.blEmbed P (j a) := rfl

/-- `blLiftNucleus` extends `j` along `DAIdeal.blEmbed P`. -/
@[simp] theorem blLiftNucleus_blEmbed (j : Nucleus P)
    (hadm : ∀ ⦃S : Set P⦄ ⦃u : P⦄, IsAdmissible S → IsLUB S u →
      DAIdeal.blEmbed P (j u) = ⨆ s ∈ S, DAIdeal.blEmbed P (j s))
    (p : P) : blLiftNucleus j hadm (DAIdeal.blEmbed P p) = DAIdeal.blEmbed P (j p) := by
  change blLiftFrameHom j hadm (DAIdeal.blEmbed P p) = _
  rw [blLiftFrameHom, DAIdeal.liftFrameHom_blEmbed]

/-- `blLiftNucleus` preserves arbitrary suprema (`sSup`) in `DAIdeal P`. -/
theorem blLiftNucleus_map_sSup (j : Nucleus P)
    (hadm : ∀ ⦃S : Set P⦄ ⦃u : P⦄, IsAdmissible S → IsLUB S u →
      DAIdeal.blEmbed P (j u) = ⨆ s ∈ S, DAIdeal.blEmbed P (j s))
    (𝒮 : Set (DAIdeal P)) :
    blLiftNucleus j hadm (sSup 𝒮) = ⨆ I ∈ 𝒮, blLiftNucleus j hadm I := by
  change blLiftFrameHom j hadm (sSup 𝒮) = ⨆ I ∈ 𝒮, blLiftFrameHom j hadm I
  rw [map_sSup, sSup_image]

/-- `blLiftNucleus` preserves binary joins (`⊔`) in `DAIdeal P`. -/
@[simp] theorem blLiftNucleus_map_sup (j : Nucleus P)
    (hadm : ∀ ⦃S : Set P⦄ ⦃u : P⦄, IsAdmissible S → IsLUB S u →
      DAIdeal.blEmbed P (j u) = ⨆ s ∈ S, DAIdeal.blEmbed P (j s))
    (I J : DAIdeal P) :
    blLiftNucleus j hadm (I ⊔ J) = blLiftNucleus j hadm I ⊔ blLiftNucleus j hadm J :=
  map_sup (blLiftFrameHom j hadm) I J

/-- Uniqueness: `blLiftNucleus j hadm` is the unique `sSup`-preserving `Nucleus (DAIdeal P)`
extending `j` along `DAIdeal.blEmbed P`. -/
theorem blLiftNucleus_unique {j : Nucleus P}
    {hadm : ∀ ⦃S : Set P⦄ ⦃u : P⦄, IsAdmissible S → IsLUB S u →
      DAIdeal.blEmbed P (j u) = ⨆ s ∈ S, DAIdeal.blEmbed P (j s)}
    {N : Nucleus (DAIdeal P)} (hsSup : ∀ 𝒮 : Set (DAIdeal P), N (sSup 𝒮) = ⨆ I ∈ 𝒮, N I)
    (hN : ∀ p : P, N (DAIdeal.blEmbed P p) = DAIdeal.blEmbed P (j p)) :
    N = blLiftNucleus j hadm := by
  let φ : FrameHom (DAIdeal P) (DAIdeal P) :=
    ⟨⟨⟨N, map_inf N⟩, map_top N⟩, fun 𝒮 ↦ by dsimp only; rw [hsSup, sSup_image]⟩
  have hφ : φ = blLiftFrameHom j hadm := DAIdeal.liftFrameHom_unique hN
  apply Nucleus.ext; intro I; exact DFunLike.congr_fun hφ I

/-- Necessary and sufficient condition for lifting a `Nucleus P` to `DAIdeal P`: there exists an
`sSup`-preserving `Nucleus (DAIdeal P)` extending `j` along `DAIdeal.blEmbed P` if and only if
`DAIdeal.blEmbed P ∘ j` preserves joins of admissible subsets. -/
theorem exists_frameHom_nucleus_lift_iff (j : Nucleus P) :
    (∃ N : Nucleus (DAIdeal P),
      (∀ 𝒮 : Set (DAIdeal P), N (sSup 𝒮) = ⨆ I ∈ 𝒮, N I) ∧
      ∀ p : P, N (DAIdeal.blEmbed P p) = DAIdeal.blEmbed P (j p)) ↔
    (∀ ⦃S : Set P⦄ ⦃u : P⦄, IsAdmissible S → IsLUB S u →
      DAIdeal.blEmbed P (j u) = ⨆ s ∈ S, DAIdeal.blEmbed P (j s)) := by
  refine ⟨fun ⟨N, hsSup, hN⟩ S u hAdm hu ↦ ?_,
    fun hadm ↦ ⟨blLiftNucleus j hadm, blLiftNucleus_map_sSup j hadm, blLiftNucleus_blEmbed j hadm⟩⟩
  let φ : FrameHom (DAIdeal P) (DAIdeal P) :=
    ⟨⟨⟨N, map_inf N⟩, map_top N⟩, fun 𝒮 ↦ by dsimp only; rw [hsSup, sSup_image]⟩
  calc DAIdeal.blEmbed P (j u) = φ (DAIdeal.blEmbed P u) := (hN u).symm
    _ = φ (⨆ s ∈ S, DAIdeal.blEmbed P s) := by
        rw [DAIdeal.blEmbed_eq_iSup_of_isAdmissible hAdm hu]
    _ = ⨆ s ∈ S, φ (DAIdeal.blEmbed P s) := map_iSup₂ φ _
    _ = ⨆ s ∈ S, DAIdeal.blEmbed P (j s) := by
        simp only [φ, FrameHom.coe_mk, InfTopHom.coe_mk, InfHom.coe_mk, hN]

end GeneralSemilattice

/-- On a finite meet-semilattice `P`, when `DAIdeal.blEmbed P ∘ j` preserves admissible joins,
`blLiftNucleus j hadm` corresponds under `DAIdeal.daIdealOrderIsoLowerSetPosetSupIrred P` to the
join-irreducible basis extension `blPosetMap j`. -/
theorem daIdealOrderIsoLowerSetPosetSupIrred_blLiftNucleus {P : Type*} [SemilatticeInf P]
    [Finite P] (j : Nucleus P)
    (hadm : ∀ ⦃S : Set P⦄ ⦃u : P⦄, IsAdmissible S → IsLUB S u →
      DAIdeal.blEmbed P (j u) = ⨆ s ∈ S, DAIdeal.blEmbed P (j s))
    (I : DAIdeal P) :
    DAIdeal.daIdealOrderIsoLowerSetPosetSupIrred P (blLiftNucleus j hadm I) =
      blPosetMap j (DAIdeal.daIdealOrderIsoLowerSetPosetSupIrred P I) := by
  let e := DAIdeal.daIdealOrderIsoLowerSetPosetSupIrred P
  have hI_eq : I = ⨆ p ∈ e I, DAIdeal.blEmbed P p.1 := by
    apply e.injective; rw [map_iSup₂]; apply SetLike.ext; intro q; rw [LowerSet.mem_iSup₂_iff]
    simp only [e, DAIdeal.daIdealOrderIsoLowerSetPosetSupIrred_blEmbed,
      DAIdeal.mem_posetSupIrredEmbed_iff]
    exact ⟨fun hq ↦ ⟨q, hq, le_rfl⟩, fun ⟨p, hp, hqp⟩ ↦ (e I).lower hqp hp⟩
  conv_lhs => rw [hI_eq]
  change e (blLiftFrameHom j hadm (⨆ p ∈ e I, DAIdeal.blEmbed P p.1)) = blPosetMap j (e I)
  rw [map_iSup₂, map_iSup₂]
  simp only [blLiftFrameHom, DAIdeal.liftFrameHom_blEmbed,
    e, DAIdeal.daIdealOrderIsoLowerSetPosetSupIrred_blEmbed]; rfl

/-! #### Non-Vacuity Instantiation on the Non-Distributive Running Example `S₇` -/

/-- Underlying endofunction of `s7UpgradeNucleus` on `CompleteEventSet s7DSC.toPreDSC`. -/
def s7UpgradeFun (X : CompleteEventSet s7DSC.toPreDSC) : CompleteEventSet s7DSC.toPreDSC :=
  if hX : X = ⊥ then ⊥ else
    ⟨insert .a X.carrier, by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxX
      · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ hX (CompleteEventSet.ext hemp)
        cases e with
        | a =>
          obtain ⟨Y, hYD, hYX⟩ := X.isComplete .a he
          exact ⟨Y, hYD, hYX.trans (Finset.subset_insert _ _)⟩
        | b =>
          exact ⟨{.b}, by decide, Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem he)⟩
        | c =>
          exact ⟨{.c}, by decide, Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem he)⟩
      · obtain ⟨Y, hYD, hYX⟩ := X.isComplete x hxX
        exact ⟨Y, hYD, hYX.trans (Finset.subset_insert _ _)⟩⟩

private lemma s7UpgradeFun_carrier_of_ne_bot {X : CompleteEventSet s7DSC.toPreDSC} (hX : X ≠ ⊥) :
    (s7UpgradeFun X).carrier = insert .a X.carrier := by simp [s7UpgradeFun, hX]

private lemma s7UpgradeFun_mono : Monotone s7UpgradeFun := fun X Y hXY ↦ by
  by_cases hX : X = ⊥ <;> by_cases hY : Y = ⊥ <;> simp only [s7UpgradeFun, hX, hY, ↓reduceDIte]
  · exact le_rfl
  · exact bot_le
  · exact False.elim (hX (eq_bot_iff.mpr (hY ▸ hXY)))
  · exact Finset.insert_subset_insert .a hXY

/-- Nontrivial nucleus on the non-distributive reachable dependency poset `S₇` (`s7DSC`) that
eagerly fires event `a` whenever `b` or `c` is present (`∅ ↦ ∅`, nonempty `X ↦ insert a X`). -/
def s7UpgradeNucleus : Nucleus (CompleteEventSet s7DSC.toPreDSC) where
  toFun := s7UpgradeFun
  map_inf' X Y := by
    refine le_antisymm (le_inf (s7UpgradeFun_mono inf_le_left) (s7UpgradeFun_mono inf_le_right)) ?_
    by_cases hX : X = ⊥
    · subst hX; simp [s7UpgradeFun]
    by_cases hY : Y = ⊥
    · subst hY; simp [s7UpgradeFun]
    let Z := s7UpgradeFun X ⊓ s7UpgradeFun Y
    have hZcomp : IsCompleteEventSet s7DSC.toPreDSC (Z.carrier.erase .a) := by
      intro x hx; obtain ⟨hxne, _⟩ := Finset.mem_erase.mp hx
      cases x <;> [exact False.elim (hxne rfl);
        exact ⟨∅, by decide, Finset.empty_subset _⟩; exact ⟨∅, by decide, Finset.empty_subset _⟩]
    have hZsub : Z.carrier.erase .a ⊆ X.carrier ∧ Z.carrier.erase .a ⊆ Y.carrier := by
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;> obtain ⟨hxne, hxZ⟩ := Finset.mem_erase.mp hx
      · have h1 : x ∈ (s7UpgradeFun X).carrier :=
          (inf_le_left (a := s7UpgradeFun X) (b := s7UpgradeFun Y)) hxZ
        rw [s7UpgradeFun_carrier_of_ne_bot hX] at h1
        exact (Finset.mem_insert.mp h1).resolve_left hxne
      · have h1 : x ∈ (s7UpgradeFun Y).carrier :=
          (inf_le_right (a := s7UpgradeFun X) (b := s7UpgradeFun Y)) hxZ
        rw [s7UpgradeFun_carrier_of_ne_bot hY] at h1
        exact (Finset.mem_insert.mp h1).resolve_left hxne
    have hZle : (⟨Z.carrier.erase .a, hZcomp⟩ : CompleteEventSet s7DSC.toPreDSC) ≤ X ⊓ Y :=
      le_inf hZsub.1 hZsub.2
    by_cases hXY : X ⊓ Y = ⊥
    · have hemp : Z.carrier.erase .a = ∅ := Finset.subset_empty.mp (hZle.trans_eq hXY)
      have hZbot : Z = ⊥ := eq_bot_of_carrier_subset_singleton_a fun x hx ↦
        (em (x = .a)).elim Finset.mem_singleton.mpr fun hxa ↦
          False.elim (Finset.notMem_empty x (hemp ▸ Finset.mem_erase.mpr ⟨hxa, hx⟩))
      exact hZbot.le.trans bot_le
    · intro x hxZ
      rw [s7UpgradeFun_carrier_of_ne_bot hXY, Finset.mem_insert]
      exact (em (x = .a)).elim Or.inl fun hxa ↦ Or.inr (hZle (Finset.mem_erase.mpr ⟨hxa, hxZ⟩))
  idempotent' X := by
    by_cases hX : X = ⊥
    · subst hX; simp [s7UpgradeFun]
    by_cases hY : s7UpgradeFun X = ⊥
    · rw [hY]; simp [s7UpgradeFun]
    change (s7UpgradeFun (s7UpgradeFun X)).carrier ⊆ (s7UpgradeFun X).carrier
    rw [s7UpgradeFun_carrier_of_ne_bot hY, s7UpgradeFun_carrier_of_ne_bot hX, Finset.insert_idem]
  le_apply' X := by
    by_cases hX : X = ⊥
    · simp [s7UpgradeFun, hX]
    · simp only [s7UpgradeFun, hX, ↓reduceDIte]; exact Finset.subset_insert _ _

/-- `s7UpgradeNucleus` is strictly nontrivial (`≠ ⊥` and `≠ ⊤`). -/
theorem s7UpgradeNucleus_nontrivial : s7UpgradeNucleus ≠ ⊥ ∧ s7UpgradeNucleus ≠ ⊤ := by
  refine ⟨fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · have h := DFunLike.congr_fun hbot s7SetB
    rw [Nucleus.bot_apply] at h; exact (by decide : s7UpgradeFun s7SetB ≠ s7SetB) h
  · have h := DFunLike.congr_fun htop ⊥
    rw [Nucleus.top_apply] at h
    exact (fun ht : (⊤ : CompleteEventSet s7DSC.toPreDSC) = ⊥ ↦
      (by decide : ¬ s7SetB ≤ ⊥) (ht ▸ le_top)) h.symm

/-- `DAIdeal.blEmbed _ ∘ s7UpgradeNucleus` preserves joins of all admissible subsets of `S₇`. -/
theorem s7UpgradeNucleus_admissible_join :
    ∀ ⦃S : Set (CompleteEventSet s7DSC.toPreDSC)⦄ ⦃u : CompleteEventSet s7DSC.toPreDSC⦄,
      IsAdmissible S → IsLUB S u →
        DAIdeal.blEmbed _ (s7UpgradeNucleus u) =
          ⨆ s ∈ S, DAIdeal.blEmbed _ (s7UpgradeNucleus s) := by
  let P := CompleteEventSet s7DSC.toPreDSC
  have hcomm : ∀ X : P, DAIdeal.posetSupIrredEmbed P (s7UpgradeNucleus X) =
      blPosetMap s7UpgradeNucleus (DAIdeal.posetSupIrredEmbed P X) := by
    intro X; apply SetLike.ext; intro q
    simp only [DAIdeal.mem_posetSupIrredEmbed_iff, mem_blPosetMap_iff]
    refine ⟨fun hq ↦ ?_, fun ⟨p, hpX, hqp⟩ ↦
      hqp.trans ((Nucleus.monotone (n := s7UpgradeNucleus)) hpX)⟩
    have hq_ne_bot : q.1 ≠ ⊥ := fun hb ↦ not_posetSupIrred_bot (hb ▸ q.2)
    have hX_ne_bot : X ≠ ⊥ := fun hXb ↦ hq_ne_bot (eq_bot_iff.mpr (by
      simpa only [s7UpgradeNucleus, Nucleus.coe_mk, InfHom.coe_mk, s7UpgradeFun, hXb,
        ↓reduceDIte] using hq))
    obtain ⟨e, heq, hea⟩ : ∃ e ∈ q.1.carrier, e ≠ .a := by
      by_contra! hall
      exact hq_ne_bot (eq_bot_of_carrier_subset_singleton_a
        fun z hz ↦ Finset.mem_singleton.mpr (hall z hz))
    have heX : e ∈ X.carrier := by
      have h1 : e ∈ insert .a X.carrier := by
        have h2 := hq heq; rwa [show (s7UpgradeNucleus X).carrier = insert .a X.carrier from
          s7UpgradeFun_carrier_of_ne_bot hX_ne_bot] at h2
      exact (Finset.mem_insert.mp h1).resolve_left hea
    have hnot_bc : ¬ (S7Event.b ∈ q.1.carrier ∧ S7Event.c ∈ q.1.carrier) := by
      intro ⟨hbq, hcq⟩
      obtain ⟨_, hsup⟩ := posetSupIrred_iff_supIrred.mp q.2
      by_cases haq : .a ∈ q.1.carrier
      · have hYeq : q.1 = s7SetABC := CompleteEventSet.ext (by
          ext z; exact ⟨fun _ ↦ by cases z <;> decide, fun _ ↦ by cases z <;> assumption⟩)
        have habc : s7SetAB ⊔ s7SetAC = s7SetABC :=
          CompleteEventSet.ext (by rw [completeEventSet_sup_carrier]; decide)
        rcases hsup (hYeq ▸ habc) with h | h <;> rw [hYeq] at h <;> revert h <;> decide
      · have hYeq : q.1 = s7SetBC := CompleteEventSet.ext (by
          ext z; refine ⟨fun hz ↦ by cases z <;> [exact False.elim (haq hz); decide; decide],
            fun hz ↦ by rcases (by revert hz; cases z <;> decide : z = .b ∨ z = .c) with
              rfl | rfl <;> assumption⟩)
        have hbc : s7SetB ⊔ s7SetC = s7SetBC :=
          CompleteEventSet.ext (by rw [completeEventSet_sup_carrier]; decide)
        rcases hsup (hYeq ▸ hbc) with h | h <;> rw [hYeq] at h <;> revert h <;> decide
    cases e with
    | a => exact False.elim (hea rfl)
    | b =>
      refine ⟨⟨s7SetB, posetSupIrred_of_card_eq_one rfl⟩,
        Finset.singleton_subset_iff.mpr heX, fun z hz ↦ ?_⟩
      change z ∈ (s7UpgradeFun s7SetB).carrier
      cases z <;> [decide; decide; exact False.elim (hnot_bc ⟨heq, hz⟩)]
    | c =>
      refine ⟨⟨s7SetC, posetSupIrred_of_card_eq_one rfl⟩,
        Finset.singleton_subset_iff.mpr heX, fun z hz ↦ ?_⟩
      change z ∈ (s7UpgradeFun s7SetC).carrier
      cases z <;> [decide; exact False.elim (hnot_bc ⟨hz, heq⟩); decide]
  intro S u hAdm hu
  let e := DAIdeal.daIdealOrderIsoLowerSetPosetSupIrred P
  apply e.injective
  rw [map_iSup₂, DAIdeal.daIdealOrderIsoLowerSetPosetSupIrred_blEmbed, hcomm u]
  have hbl := congrArg e (DAIdeal.blEmbed_eq_iSup_of_isAdmissible hAdm hu)
  rw [DAIdeal.daIdealOrderIsoLowerSetPosetSupIrred_blEmbed, map_iSup₂] at hbl
  rw [hbl, blPosetMap_iSup]
  refine iSup_congr fun s ↦ ?_
  by_cases hs : s ∈ S
  · rw [iSup_pos hs, iSup_pos hs]
    change blPosetMap s7UpgradeNucleus (e (DAIdeal.blEmbed P s)) =
      e (DAIdeal.blEmbed P (s7UpgradeNucleus s))
    dsimp only [e]
    rw [DAIdeal.daIdealOrderIsoLowerSetPosetSupIrred_blEmbed,
      DAIdeal.daIdealOrderIsoLowerSetPosetSupIrred_blEmbed, hcomm s]
  · simp [hs, blPosetMap]

/-- Non-vacuous lifted nucleus on the 9-element Bruns–Lakser frame
`DAIdeal (CompleteEventSet s7DSC.toPreDSC)` induced by `s7UpgradeNucleus` via `blLiftNucleus`. -/
noncomputable def s7LiftedNucleus : Nucleus (DAIdeal (CompleteEventSet s7DSC.toPreDSC)) :=
  blLiftNucleus s7UpgradeNucleus s7UpgradeNucleus_admissible_join

/-- The lifted nucleus `s7LiftedNucleus` on `BL(S₇)` is strictly nontrivial (`≠ ⊥` and `≠ ⊤`). -/
theorem s7LiftedNucleus_nontrivial : s7LiftedNucleus ≠ ⊥ ∧ s7LiftedNucleus ≠ ⊤ := by
  let P := CompleteEventSet s7DSC.toPreDSC
  refine ⟨fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · have h := DFunLike.congr_fun hbot (DAIdeal.blEmbed P s7SetB)
    rw [s7LiftedNucleus, blLiftNucleus_blEmbed, Nucleus.bot_apply] at h
    exact (by decide : s7UpgradeFun s7SetB ≠ s7SetB) (DAIdeal.blEmbed_injective P h)
  · have h := DFunLike.congr_fun htop (DAIdeal.blEmbed P ⊥)
    rw [s7LiftedNucleus, blLiftNucleus_blEmbed, Nucleus.top_apply] at h
    have hs7bot : s7UpgradeNucleus ⊥ = ⊥ := rfl
    rw [hs7bot, DAIdeal.blEmbed_bot] at h
    have hB_ne : ¬ DAIdeal.blEmbed P s7SetB ≤ ⊥ := by
      rw [← DAIdeal.blEmbed_bot, DAIdeal.blEmbed_le_iff]; decide
    exact hB_ne (h.symm ▸ le_top)

end RepairedTheorem42

end Papers.arxiv_2004_05688
