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

public import PaperLib.Order.Lattice.AntichainBirkhoff
public import PaperLib.Order.Lattice.ForbiddenSublattice
public import Mathlib.Logic.Relation
public import Mathlib.Order.ModularLattice
public import Mathlib.Order.Sublocale
public import Mathlib.Order.UpperLower.Principal
public import Papers.arxiv_2004_05688.BrunsLakser

import Mathlib.Order.Minimal

/-!
# Lattice Representation of DSCs and Finite Locales

Formalization of Section 3.3 (lattice characterization of reachable dependency posets via upper
semimodularity and absence of `M₃` sublattices, underlying dependency structures `uds`, and event
renaming equivalence) and Section 3.4 (Bruns–Lakser nuclei on downset frames, least-sublocale
optimality, and the correspondence between normalized DSCs and Bruns–Lakser posites) of Gershom
Bazerman and Raymond Puzio, *The Topological and Logical Structure of Concurrency and Dependency
via Distributive Lattices* (`arXiv:2004.05688v1`), verified under standard Lean axioms.

## Main declarations

- `instIsUpperModularLatticeCompleteEventSet`, `not_exists_injective_latticeHom_diamondM3`,
  `isEmpty_sublattice_orderIso_diamondM3`, `not_isModularLattice_s7`: forward direction of the
  representation theorem (Section 3.3, Figures 2 and 3), showing every `rdp D` is upper
  semimodular and `M₃`-free while `S₇` is non-modular (`N₅`-containing).
- `existsUnique_infIrred_separating_of_covBy`, `UdsEvent`, `udsCarrier`, `uds`,
  `rdpUdsOrderIso`: converse direction of the representation theorem (Section 3.3), constructing
  the canonical underlying dependency structure `uds L` on meet-irreducible elements and proving
  `L ≃o CompleteEventSet (uds L).toPreDSC`.
- `DSC.Iso`, `DSC.IsNormalized`, `uds_isNormalized`, `udsRdpIso`,
  `dscIso_iff_isNormalized_uds`, `unreachableDSC`, `isEmpty_iso_uds_unreachableDSC`,
  `redundantDSC`, `isEmpty_iso_uds_redundantDSC`: event-renaming isomorphism of DSCs, proving
  `D` is isomorphic to `uds (rdp D)` if and only if `D` is normalized (every event is enabled and
  alternative dependency sets form an antichain under inclusion).
- `l11DSC`, `card_completeEventSet_l11DSC`, `inPaperQL`, `l11_eqvGen_inPaperQL_strict_lt`,
  `card_quotient_inPaperQL_l11`, `not_exists_preDSC_quotient_inPaperQL_l11`: `11`-element
  reachable dependency lattice `L₁₁` demonstrating that quotienting join-irreducibles by `Q(L)`
  violates DSC cycle-freeness and collapses event cardinality below `log₂ |L₁₁|`.
- `doubleBasis`, `doubleBasisJoins`, `naiveIdempotents`, `naiveBL`, `not_map_inf_naiveBL_s7`,
  `not_map_inf_naiveBL_boolCube`, `sInf_sublocale_doubleBasis_fin_two`: formalization of the
  stepwise `bl` construction and counterexamples showing failure of binary meet preservation and
  collapse of the `doubleBasis`-generated sublocale on `Fin 2`.
- `jBL`, `jBL_Iic`, `jBLRangeOrderIso`, `jBLRangeOrderIsoDAIdeal`, `le_jBL_of_forall_Iic`,
  `jBL_greatest_fixing_Iic`, `toSublocale_jBL_least`, `sInf_sublocale_range_Iic_eq_jBL`:
  repaired Bruns–Lakser nucleus `jBL : Nucleus (LowerSet P)`, proving `Set.range (jBL P) ≃o
  DAIdeal P` and characterizing `(jBL P).toSublocale` as the least sublocale containing all
  principal downsets `LowerSet.Iic p`.
- `BLPosite`, `DSC.toBLPosite`, `BLPosite.toDSC`, `BLPosite.Iso`,
  `blPositeToDSCToBLPositeIso`, `dscToBLPositeToDSCIso`: equivalence between normalized DSCs up
  to event renaming and finite Bruns–Lakser posites up to nucleus-preserving order isomorphism.

## Source correspondence

- `topo-logic-draft.tex`: Section 3.3 (lines 237–300, Figures 2
  and 3, Theorem 3.3), Section 3.4 (lines 302–341, Definition 3.2, Lemmas 3.4–3.5, Theorem 3.6).

## Formalization Notes

1. **Quotient `FD(L)/Q(L)` in Theorem 3.3 (`topo-logic-draft.tex`, line 297)**: defining `uds(L)`
   by quotienting join-irreducibles `J(L)` via `Q(L) = {(a, b) | ∃ x < a ⊔ b, x ⊔ a = x ⊔ b =
   a ⊔ b}` fails on the `4`-event, `11`-element DSC lattice `L₁₁` (`l11DSC`): the transitive
   closure of `Q(L₁₁)` identifies `{0, 1}` with `{0, 1, 2}` even though `{0, 1} < {0, 1, 2}`
   (creating a self-dependency cycle in `FD(L₁₁)/Q(L₁₁)`), and leaves only `3` equivalence classes
   (`2³ = 8 < 11`). Constructing `uds L` via minimal enabling covers of meet-irreducibles `M(L)`
   yields `L ≃o rdp (uds L)` unconditionally and `D ≅ uds (rdp D)` on normalized DSCs (note also
   that DSCs with unreachable events or redundant superset dependencies require normalization
   before `uds ∘ rdp` is an isomorphism).
2. **Stepwise `bl` definition and Lemma 3.4 (`topo-logic-draft.tex`, lines 314–323)**: taking
   arbitrary joins of `doubleBasis P = {Iic p | PosetSupIrred p}` followed by meets does not
   yield a meet-preserving closure operator (`naiveBL` fails `naiveBL (I ⊓ J) = naiveBL I ⊓
   naiveBL J` on both `S₇` and `Bool × Bool × Bool`, because principal downsets `Iic x` of
   join-reducible `x` are strictly larger than joins of `Iic j` in `LowerSet P`). Moreover, in
   Lemma 3.5 (`topo-logic-draft.tex`, lines 327–332), requiring a sublocale only to preserve
   `doubleBasis P` omits `Iic ⊥` (giving `{⊤}` of cardinality `1` rather than `2` on `Fin 2`).
   Defining `jBL I = {x | ∀ j, PosetSupIrred j → j ≤ x → j ∈ I}` gives a genuine `Nucleus`
   fixing `Iic p` for all `p : P` whose sublocale is the least sublocale containing
   `Set.range LowerSet.Iic`.
-/

@[expose] public section

namespace Papers.arxiv_2004_05688

/-! ### 1. Forward Direction: Upper Semimodularity, `M₃`-Freeness, and Non-Modularity of `S₇` -/

section ForwardDirection

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- For every dependency structure with choice `D`, its reachable dependency lattice
`CompleteEventSet D.toPreDSC` is upper semimodular (`IsUpperModularLattice`). -/
instance instIsUpperModularLatticeCompleteEventSet (D : DSC E) :
    IsUpperModularLattice (CompleteEventSet D.toPreDSC) where
  covBy_sup_of_inf_covBy {X Y} hcov := by
    obtain ⟨e, _, hX_eq⟩ := (covBy_iff_exists_insert D).mp hcov
    have heY : e ∉ Y.carrier := fun heY ↦ by
      have hXY : X ≤ Y := fun x hx ↦ by
        rcases Finset.mem_insert.mp (hX_eq ▸ hx) with rfl | hx_inf
        · exact heY
        · exact (inf_le_right (a := X) (b := Y)) hx_inf
      exact hcov.lt.ne (inf_eq_left.mpr hXY)
    refine (covBy_iff_exists_insert D).mpr ⟨e, heY, ?_⟩
    rw [completeEventSet_sup_carrier, hX_eq, Finset.insert_union]
    exact congrArg (insert e) (Finset.union_eq_right.mpr (inf_le_right (a := X) (b := Y)))

/-- No dependency structure with choice `D` admits an injective lattice homomorphism from
`DiamondM3` into `CompleteEventSet D.toPreDSC`. -/
theorem not_exists_injective_latticeHom_diamondM3 (D : DSC E) :
    ¬ ∃ f : LatticeHom DiamondM3 (CompleteEventSet D.toPreDSC), Function.Injective f := by
  rintro ⟨f, hf⟩
  let M := f .bot; let A := f .a; let B := f .b; let C := f .c; let T := f .top
  have hMA_le : M ≤ A := sup_eq_right.mp (by change f .bot ⊔ f .a = f .a; rw [← map_sup]; rfl)
  have hMA : M < A := lt_of_le_of_ne hMA_le fun h ↦ by cases (hf h : DiamondM3.bot = .a)
  obtain ⟨Z, hMZ, hZA, hcard⟩ := exists_sdiff_card_one_of_lt D hMA
  obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hcard
  have heZ : e ∈ Z.carrier := (Finset.mem_sdiff.mp (he_eq ▸ Finset.mem_singleton_self e)).1
  have hZ_sub : Z.carrier ⊆ insert e M.carrier := fun z hz ↦ by
    by_cases hzM : z ∈ M.carrier
    · exact Finset.mem_insert_of_mem hzM
    · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp
        (he_eq ▸ Finset.mem_sdiff.mpr ⟨hz, hzM⟩)))
  have hAT : A ≤ T := sup_eq_right.mp (by change f .a ⊔ f .top = f .top; rw [← map_sup]; rfl)
  have hBC : B ⊔ C = T := by change f .b ⊔ f .c = f .top; rw [← map_sup]; rfl
  have he_BC : e ∈ B.carrier ∪ C.carrier := by
    rw [← completeEventSet_sup_carrier, hBC]; exact hAT (hZA heZ)
  rcases Finset.mem_union.mp he_BC with heB | heC
  · have hAB : A ⊓ B = M := by change f .a ⊓ f .b = f .bot; rw [← map_inf]; rfl
    have hMB : M ≤ B := hAB ▸ inf_le_right
    exact hMZ.not_ge (hAB ▸ le_inf hZA (hZ_sub.trans (Finset.insert_subset_iff.mpr ⟨heB, hMB⟩)))
  · have hAC : A ⊓ C = M := by change f .a ⊓ f .c = f .bot; rw [← map_inf]; rfl
    have hMC : M ≤ C := hAC ▸ inf_le_right
    exact hMZ.not_ge (hAC ▸ le_inf hZA (hZ_sub.trans (Finset.insert_subset_iff.mpr ⟨heC, hMC⟩)))

/-- Every sublattice of `CompleteEventSet D.toPreDSC` has no order isomorphism to `DiamondM3`. -/
theorem isEmpty_sublattice_orderIso_diamondM3 (D : DSC E)
    (K : Sublattice (CompleteEventSet D.toPreDSC)) :
    IsEmpty (K ≃o DiamondM3) :=
  ⟨fun e ↦ not_exists_injective_latticeHom_diamondM3 D
    (exists_sublattice_orderIso_iff_exists_injective_latticeHom.mp ⟨K, ⟨e⟩⟩)⟩

/-- Every sublattice of `CompleteEventSet D.toPreDSC` has no order isomorphism to
`ModularM (Fin 3)`. -/
theorem isEmpty_sublattice_orderIso_modularM_fin_three (D : DSC E)
    (K : Sublattice (CompleteEventSet D.toPreDSC)) :
    IsEmpty (K ≃o ModularM (Fin 3)) :=
  ⟨fun e ↦ (isEmpty_sublattice_orderIso_diamondM3 D K).false
    (e.trans DiamondM3.orderIsoModularMFinThree.symm)⟩

/-- The reachable dependency lattice `CompleteEventSet s7DSC.toPreDSC` (`S₇`) is not modular
(containing `PentagonN5` as a sublattice). -/
theorem not_isModularLattice_s7 :
    ¬ IsModularLattice (CompleteEventSet s7DSC.toPreDSC) := by
  rw [not_isModularLattice_iff]
  let d : CompleteEventSet s7DSC.toPreDSC := ⟨{.a, .b}, by decide⟩
  let e : CompleteEventSet s7DSC.toPreDSC := ⟨{.a, .c}, by decide⟩
  let f : CompleteEventSet s7DSC.toPreDSC := ⟨{.b}, by decide⟩
  have hde_bot : d ⊓ e = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
    obtain ⟨Z, hZd, hZe, hxZ⟩ := mem_completeEventSet_inf_iff.mp hx
    have hx_eq_a : ∀ z ∈ Z.carrier, z = S7Event.a := fun z hz ↦ by
      have hzd : z ∈ ({S7Event.a, .b} : Finset S7Event) := hZd hz
      have hze : z ∈ ({S7Event.a, .c} : Finset S7Event) := hZe hz
      fin_cases z <;> simp_all
    obtain ⟨Y, hYD, hYZ⟩ := Z.isComplete .a (hx_eq_a x hxZ ▸ hxZ)
    rw [s7DSC_deps_a] at hYD
    rcases Finset.mem_insert.mp hYD with rfl | hYc
    · exact absurd (hx_eq_a .b (hYZ (Finset.mem_singleton_self S7Event.b))) (by decide)
    · rw [Finset.mem_singleton] at hYc; subst hYc
      exact absurd (hx_eq_a .c (hYZ (Finset.mem_singleton_self S7Event.c))) (by decide)
  have hd_le_ef : d ≤ e ⊔ f := by
    change ({S7Event.a, .b} : Finset S7Event) ⊆ (e ⊔ f).carrier
    rw [completeEventSet_sup_carrier]; decide
  refine ⟨d, e, f, by decide, ?_⟩
  rw [hde_bot, bot_sup_eq, inf_eq_left.mpr hd_le_ef]; decide

/-- `CompleteEventSet s7DSC.toPreDSC` (`S₇`) contains a five-element pentagon sublattice
order-isomorphic to `PentagonN5`. -/
theorem exists_sublattice_pentagonN5_s7 :
    ∃ K : Sublattice (CompleteEventSet s7DSC.toPreDSC), Nonempty (K ≃o PentagonN5) :=
  not_isModularLattice_iff_exists_sublattice_pentagonN5.mp not_isModularLattice_s7

end ForwardDirection

/-! ### 2. Converse Direction: Unique Separating Meet-Irreducibles and `uds` -/

section ConverseDirection

private lemma semilattice_le_iff_forall_infIrred {L : Type*} [Lattice L] [Finite L] {x y : L} :
    y ≤ x ↔ ∀ m : L, InfIrred m → x ≤ m → y ≤ m := by
  refine ⟨fun hyx _ _ hxm ↦ hyx.trans hxm, fun h ↦ ?_⟩
  by_contra hnyx
  obtain ⟨m, hxm, hm_max⟩ :=
    exists_maximal_ge_of_wellFoundedGT (fun z : L ↦ x ≤ z ∧ ¬ y ≤ z) x ⟨le_rfl, hnyx⟩
  have hm_irred : InfIrred m := by
    refine ⟨fun hmax ↦ hm_max.prop.2 ?_, fun a b hab ↦ ?_⟩
    · exact le_sup_right.trans (hmax (le_sup_left : m ≤ m ⊔ y))
    · by_contra! hne
      have hma : m < a := lt_of_le_of_ne (hab ▸ inf_le_left) hne.1.symm
      have hmb : m < b := lt_of_le_of_ne (hab ▸ inf_le_right) hne.2.symm
      have hya : y ≤ a := by
        by_contra hnya
        exact hma.not_ge (hm_max.le_of_ge ⟨hm_max.prop.1.trans hma.le, hnya⟩ hma.le)
      have hyb : y ≤ b := by
        by_contra hnyb
        exact hmb.not_ge (hm_max.le_of_ge ⟨hm_max.prop.1.trans hmb.le, hnyb⟩ hmb.le)
      exact hm_max.prop.2 (hab ▸ le_inf hya hyb)
  exact hm_max.prop.2 (h m hm_irred hxm)

private lemma inf_eq_of_covBy_of_ne {L : Type*} [Lattice L] {x u v : L}
    (hu : x ⋖ u) (hv : x ⋖ v) (hne : u ≠ v) : u ⊓ v = x := by
  rcases hu.eq_or_eq (le_inf hu.le hv.le) inf_le_left with h | h
  · exact h
  · have huv : u ≤ v := inf_eq_left.mp h
    rcases hv.eq_or_eq hu.le huv with rfl | rfl
    · exact False.elim (hu.lt.ne rfl)
    · exact False.elim (hne rfl)

private lemma exists_injective_latticeHom_diamondM3_of_three_atoms {L : Type*} [Lattice L]
    {x a₁ a₂ y t : L} (ha₁ : x ⋖ a₁) (ha₂ : x ⋖ a₂) (hy : x ⋖ y)
    (h12_inf : a₁ ⊓ a₂ = x) (h1y_inf : a₁ ⊓ y = x) (h2y_inf : a₂ ⊓ y = x)
    (h12_sup : a₁ ⊔ a₂ = t) (h1y_sup : a₁ ⊔ y = t) (h2y_sup : a₂ ⊔ y = t) (ha₁_lt_t : a₁ < t) :
    ∃ f : LatticeHom DiamondM3 L, Function.Injective f := by
  let g : DiamondM3 → L | .bot => x | .a => a₁ | .b => a₂ | .c => y | .top => t
  have hxt : x < t := ha₁.lt.trans ha₁_lt_t
  have ha₂_le_t : a₂ ≤ t := h12_sup ▸ le_sup_right
  have hy_le_t : y ≤ t := h1y_sup ▸ le_sup_right
  have f_sup : ∀ u v : DiamondM3, g (u ⊔ v) = g u ⊔ g v := fun u v ↦ by
    cases u <;> cases v <;> dsimp only [g]
    exacts [(sup_idem x).symm, (sup_eq_right.mpr ha₁.le).symm, (sup_eq_right.mpr ha₂.le).symm,
      (sup_eq_right.mpr hy.le).symm, (sup_eq_right.mpr hxt.le).symm,
      (sup_eq_left.mpr ha₁.le).symm, (sup_idem a₁).symm, h12_sup.symm, h1y_sup.symm,
      (sup_eq_right.mpr ha₁_lt_t.le).symm, (sup_eq_left.mpr ha₂.le).symm,
      (sup_comm a₂ a₁ ▸ h12_sup).symm, (sup_idem a₂).symm, h2y_sup.symm,
      (sup_eq_right.mpr ha₂_le_t).symm, (sup_eq_left.mpr hy.le).symm,
      (sup_comm y a₁ ▸ h1y_sup).symm, (sup_comm y a₂ ▸ h2y_sup).symm, (sup_idem y).symm,
      (sup_eq_right.mpr hy_le_t).symm, (sup_eq_left.mpr hxt.le).symm,
      (sup_eq_left.mpr ha₁_lt_t.le).symm, (sup_eq_left.mpr ha₂_le_t).symm,
      (sup_eq_left.mpr hy_le_t).symm, (sup_idem t).symm]
  have f_inf : ∀ u v : DiamondM3, g (u ⊓ v) = g u ⊓ g v := fun u v ↦ by
    cases u <;> cases v <;> dsimp only [g]
    exacts [(inf_idem x).symm, (inf_eq_left.mpr ha₁.le).symm, (inf_eq_left.mpr ha₂.le).symm,
      (inf_eq_left.mpr hy.le).symm, (inf_eq_left.mpr hxt.le).symm,
      (inf_eq_right.mpr ha₁.le).symm, (inf_idem a₁).symm, h12_inf.symm, h1y_inf.symm,
      (inf_eq_left.mpr ha₁_lt_t.le).symm, (inf_eq_right.mpr ha₂.le).symm,
      (inf_comm a₂ a₁ ▸ h12_inf).symm, (inf_idem a₂).symm, h2y_inf.symm,
      (inf_eq_left.mpr ha₂_le_t).symm, (inf_eq_right.mpr hy.le).symm,
      (inf_comm y a₁ ▸ h1y_inf).symm, (inf_comm y a₂ ▸ h2y_inf).symm, (inf_idem y).symm,
      (inf_eq_left.mpr hy_le_t).symm, (inf_eq_right.mpr hxt.le).symm,
      (inf_eq_right.mpr ha₁_lt_t.le).symm, (inf_eq_right.mpr ha₂_le_t).symm,
      (inf_eq_right.mpr hy_le_t).symm, (inf_idem t).symm]
  refine ⟨⟨⟨g, f_sup⟩, f_inf⟩, fun u v huv ↦ ?_⟩
  have ha₂_lt_t : a₂ < t := lt_of_le_of_ne ha₂_le_t fun h ↦ by
    subst h; exact ha₁.lt.not_ge (by rw [← h12_inf]; exact le_inf le_rfl ha₁_lt_t.le)
  have hy_lt_t : y < t := lt_of_le_of_ne hy_le_t fun h ↦ by
    subst h; exact ha₁.lt.not_ge (by rw [← h1y_inf]; exact le_inf le_rfl ha₁_lt_t.le)
  have hne12 : a₁ ≠ a₂ := fun h ↦ ha₁.lt.ne (by rw [← h12_inf, h, inf_idem])
  have hne1y : a₁ ≠ y := fun h ↦ ha₁.lt.ne (by rw [← h1y_inf, h, inf_idem])
  have hne2y : a₂ ≠ y := fun h ↦ ha₂.lt.ne (by rw [← h2y_inf, h, inf_idem])
  change g u = g v at huv
  cases u <;> cases v <;> dsimp only [g] at huv
  exacts [rfl, (ha₁.lt.ne huv).elim, (ha₂.lt.ne huv).elim, (hy.lt.ne huv).elim, (hxt.ne huv).elim,
    (ha₁.lt.ne huv.symm).elim, rfl, (hne12 huv).elim, (hne1y huv).elim, (ha₁_lt_t.ne huv).elim,
    (ha₂.lt.ne huv.symm).elim, (hne12 huv.symm).elim, rfl, (hne2y huv).elim,
    (ha₂_lt_t.ne huv).elim, (hy.lt.ne huv.symm).elim, (hne1y huv.symm).elim,
    (hne2y huv.symm).elim, rfl, (hy_lt_t.ne huv).elim, (hxt.ne huv.symm).elim,
    (ha₁_lt_t.ne huv.symm).elim, (ha₂_lt_t.ne huv.symm).elim, (hy_lt_t.ne huv.symm).elim, rfl]

/-- In a finite upper semimodular lattice `L` containing no `DiamondM3` sublattice, every covering
pair `x ⋖ y` is separated (`x ≤ m` and `¬ y ≤ m`) by a **unique** meet-irreducible element `m`. -/
theorem existsUnique_infIrred_separating_of_covBy {L : Type*} [Lattice L] [Finite L]
    [IsUpperModularLattice L] (hM3 : ∀ K : Sublattice L, IsEmpty (K ≃o DiamondM3))
    {x₀ y₀ : L} (hcov₀ : x₀ ⋖ y₀) :
    ∃! m : {m : L // InfIrred m}, x₀ ≤ m.1 ∧ ¬ y₀ ≤ m.1 := by
  have hex : ∃ m : {m : L // InfIrred m}, x₀ ≤ m.1 ∧ ¬ y₀ ≤ m.1 := by
    by_contra! hall
    exact hcov₀.lt.not_ge (semilattice_le_iff_forall_infIrred.mpr fun m hm hxm ↦ hall ⟨m, hm⟩ hxm)
  obtain ⟨m₀, hm₀⟩ := hex
  refine ⟨m₀, hm₀, fun n₀ hn₀ ↦ ?_⟩
  by_contra hne₀
  let Bad : L → Prop := fun z ↦ ∃ w : L, z ⋖ w ∧
    ∃ m₁ m₂ : {m : L // InfIrred m}, m₁ ≠ m₂ ∧ z ≤ m₁.1 ∧ ¬ w ≤ m₁.1 ∧ z ≤ m₂.1 ∧ ¬ w ≤ m₂.1
  obtain ⟨x, _, hx_max⟩ := exists_maximal_ge_of_wellFoundedGT Bad x₀
    ⟨y₀, hcov₀, n₀, m₀, hne₀, hn₀.1, hn₀.2, hm₀.1, hm₀.2⟩
  obtain ⟨y, hxy, m₁, m₂, hm_ne, hxm₁, hym₁, hxm₂, hym₂⟩ := hx_max.prop
  have hx_eq_inf : x = m₁.1 ⊓ m₂.1 := by
    refine le_antisymm (le_inf hxm₁ hxm₂) ?_
    by_contra hnot_le
    have hlt : x < m₁.1 ⊓ m₂.1 := lt_of_le_not_ge (le_inf hxm₁ hxm₂) hnot_le
    have hy_inf_eq : y ⊓ (m₁.1 ⊓ m₂.1) = x :=
      (hxy.eq_or_eq (le_inf hxy.le hlt.le) inf_le_left).resolve_right
        fun heq ↦ hym₁ ((inf_eq_left.mp heq).trans inf_le_left)
    have hBad' : Bad (m₁.1 ⊓ m₂.1) := ⟨y ⊔ (m₁.1 ⊓ m₂.1),
      covBy_sup_of_inf_covBy_left (hy_inf_eq ▸ hxy), m₁, m₂, hm_ne,
      inf_le_left, fun h ↦ hym₁ (le_sup_left.trans h),
      inf_le_right, fun h ↦ hym₂ (le_sup_left.trans h)⟩
    exact hlt.not_ge (hx_max.le_of_ge hBad' hlt.le)
  have hlt_m₁ : x < m₁.1 := lt_of_le_of_ne hxm₁ fun heq ↦ by
    have hm12_lt : m₁.1 < m₂.1 := lt_of_le_of_ne (inf_eq_left.mp (hx_eq_inf.symm.trans heq))
      fun h ↦ hm_ne (Subtype.ext h)
    exact hym₂ (m₁.2.eq_uniqueCover_of_covBy (heq ▸ hxy) ▸
      m₁.2.lt_iff_uniqueCover_le.mp hm12_lt)
  have hlt_m₂ : x < m₂.1 := lt_of_le_of_ne hxm₂ fun heq ↦ by
    have hm21_lt : m₂.1 < m₁.1 := lt_of_le_of_ne (inf_eq_right.mp (hx_eq_inf.symm.trans heq))
      fun h ↦ hm_ne (Subtype.ext h.symm)
    exact hym₁ (m₂.2.eq_uniqueCover_of_covBy (heq ▸ hxy) ▸
      m₂.2.lt_iff_uniqueCover_le.mp hm21_lt)
  obtain ⟨a₁, ha₁_cov, ha₁_le⟩ := exists_covBy_le_of_lt hlt_m₁
  obtain ⟨a₂, ha₂_cov, ha₂_le⟩ := exists_covBy_le_of_lt hlt_m₂
  have hna₂_m₁ : ¬ a₂ ≤ m₁.1 := fun h ↦ ha₂_cov.lt.not_ge (hx_eq_inf ▸ le_inf h ha₂_le)
  have h12_inf : a₁ ⊓ a₂ = x :=
    inf_eq_of_covBy_of_ne ha₁_cov ha₂_cov (fun h ↦ hna₂_m₁ (h ▸ ha₁_le))
  have h1y_inf : a₁ ⊓ y = x :=
    inf_eq_of_covBy_of_ne ha₁_cov hxy (fun h ↦ hym₁ (h ▸ ha₁_le))
  have h2y_inf : a₂ ⊓ y = x :=
    inf_eq_of_covBy_of_ne ha₂_cov hxy (fun h ↦ hym₂ (h ▸ ha₂_le))
  have ha₁_cov_ay : a₁ ⋖ a₁ ⊔ y :=
    sup_comm y a₁ ▸ covBy_sup_of_inf_covBy_left (by rw [inf_comm, h1y_inf]; exact hxy)
  have hy_le_a12 : y ≤ a₁ ⊔ a₂ := by
    by_contra hny
    have hnay : ¬ a₁ ⊔ y ≤ a₁ ⊔ a₂ := fun h ↦ hny (le_sup_right.trans h)
    have hex_m₃ : ∃ m₃ : L, InfIrred m₃ ∧ a₁ ⊔ a₂ ≤ m₃ ∧ ¬ a₁ ⊔ y ≤ m₃ := by
      by_contra! hall; exact hnay (semilattice_le_iff_forall_infIrred.mpr hall)
    obtain ⟨m₃, hm₃, ha12_m₃, hnay_m₃⟩ := hex_m₃
    have hm₃_val : m₃ = m₁.1 := congrArg Subtype.val <| by
      by_contra hne₃
      exact ha₁_cov.lt.not_ge (hx_max.le_of_ge ⟨a₁ ⊔ y, ha₁_cov_ay, ⟨m₃, hm₃⟩, m₁, hne₃,
        le_sup_left.trans ha12_m₃, hnay_m₃, ha₁_le, fun h ↦ hym₁ (le_sup_right.trans h)⟩ ha₁_cov.le)
    exact hna₂_m₁ (le_sup_right.trans (hm₃_val ▸ ha12_m₃))
  have ha₁_cov_12 : a₁ ⋖ a₁ ⊔ a₂ :=
    sup_comm a₂ a₁ ▸ covBy_sup_of_inf_covBy_left (by rw [inf_comm, h12_inf]; exact ha₂_cov)
  have ha₂_cov_12 : a₂ ⋖ a₁ ⊔ a₂ := covBy_sup_of_inf_covBy_left (h12_inf ▸ ha₁_cov)
  have h1y_sup : a₁ ⊔ y = a₁ ⊔ a₂ :=
    (ha₁_cov_12.eq_or_eq le_sup_left (sup_le le_sup_left hy_le_a12)).resolve_left
      (fun h ↦ ha₁_cov_ay.lt.ne h.symm)
  have ha₂_cov_2y : a₂ ⋖ a₂ ⊔ y :=
    sup_comm y a₂ ▸ covBy_sup_of_inf_covBy_left (by rw [inf_comm, h2y_inf]; exact hxy)
  have h2y_sup : a₂ ⊔ y = a₁ ⊔ a₂ :=
    (ha₂_cov_12.eq_or_eq le_sup_left (sup_le le_sup_right hy_le_a12)).resolve_left
      (fun h ↦ ha₂_cov_2y.lt.ne h.symm)
  obtain ⟨f, hf⟩ := exists_injective_latticeHom_diamondM3_of_three_atoms ha₁_cov ha₂_cov hxy
    h12_inf h1y_inf h2y_inf rfl h1y_sup h2y_sup ha₁_cov_12.lt
  obtain ⟨K, ⟨e⟩⟩ := exists_sublattice_orderIso_iff_exists_injective_latticeHom.mpr ⟨f, hf⟩
  exact (hM3 K).false e

/-- Event type of the underlying dependency structure `uds L` of a lattice `L`: the subtype of
meet-irreducible elements `{m : L // InfIrred m}`. -/
abbrev UdsEvent (L : Type*) [SemilatticeInf L] : Type _ :=
  {m : L // InfIrred m}

/-- Canonical event set associated to an element `x : L` in `uds L`: the finite set of
meet-irreducible elements `m` not above `x` (`¬ x ≤ m.1`). -/
noncomputable def udsCarrier {L : Type*} [Lattice L] [Finite L] (x : L) :
    Finset (UdsEvent L) :=
  ({m : UdsEvent L | ¬ x ≤ m.1}).toFinite.toFinset

@[simp, grind =]
lemma mem_udsCarrier_iff {L : Type*} [Lattice L] [Finite L] {x : L} {m : UdsEvent L} :
    m ∈ udsCarrier x ↔ ¬ x ≤ m.1 := by
  simp [udsCarrier]

lemma udsCarrier_subset_iff {L : Type*} [Lattice L] [Finite L] {x y : L} :
    udsCarrier x ⊆ udsCarrier y ↔ x ≤ y := by
  rw [semilattice_le_iff_forall_infIrred]
  refine ⟨fun h m hm hym ↦ ?_, fun h m hm ↦ ?_⟩
  · by_contra hnxm
    exact (mem_udsCarrier_iff (m := ⟨m, hm⟩)).mp
      (h ((mem_udsCarrier_iff (m := ⟨m, hm⟩)).mpr hnxm)) hym
  · exact mem_udsCarrier_iff.mpr fun hny ↦ (mem_udsCarrier_iff.mp hm) (h m.1 m.2 hny)

lemma udsCarrier_injective (L : Type*) [Lattice L] [Finite L] :
    Function.Injective (udsCarrier (L := L)) :=
  fun _ _ h ↦ le_antisymm (udsCarrier_subset_iff.mp h.subset)
    (udsCarrier_subset_iff.mp h.superset)

@[simp]
lemma udsCarrier_bot {L : Type*} [Lattice L] [OrderBot L] [Finite L] :
    udsCarrier (⊥ : L) = ∅ := by ext m; simp

/-- Enabling predicate for `m : UdsEvent L`: `udsEnables m x` holds when `x ≤ m.1` and `x` is
covered by some `y` with `¬ y ≤ m.1`. -/
def udsEnables {L : Type*} [Lattice L] (m : UdsEvent L) (x : L) : Prop :=
  ∃ y : L, x ⋖ y ∧ x ≤ m.1 ∧ ¬ y ≤ m.1

lemma udsEnables_def {L : Type*} [Lattice L] (m : UdsEvent L) (x : L) :
    udsEnables m x = ∃ y : L, x ⋖ y ∧ x ≤ m.1 ∧ ¬ y ≤ m.1 := rfl

@[simp, grind =]
lemma udsEnables_iff {L : Type*} [Lattice L] {m : UdsEvent L} {x : L} :
    udsEnables m x ↔ ∃ y : L, x ⋖ y ∧ x ≤ m.1 ∧ ¬ y ≤ m.1 := Iff.rfl

private lemma exists_minimal_udsEnables_le {L : Type*} [Lattice L] [Finite L] {x : L}
    {n : UdsEvent L} (hnx : ¬ x ≤ n.1) :
    ∃ z : L, Minimal (udsEnables n) z ∧ z ≤ x := by
  have hzn_lt : x ⊓ n.1 < x := lt_of_le_of_ne inf_le_left fun h ↦ hnx (inf_eq_left.mp h)
  obtain ⟨y, hcov, hyx⟩ := exists_covBy_le_of_lt hzn_lt
  have hen : udsEnables n (x ⊓ n.1) :=
    ⟨y, hcov, inf_le_right, fun hyn ↦ hcov.lt.not_ge (le_inf hyx hyn)⟩
  obtain ⟨z, hzx, hz_min⟩ := exists_minimal_le_of_wellFoundedLT (udsEnables n) (x ⊓ n.1) hen
  exact ⟨z, hz_min, hzx.trans inf_le_left⟩

/-- The **underlying dependency structure** `uds L` of a finite lattice `L`, whose events are
`UdsEvent L` and whose dependency sets for `m` are `udsCarrier x` for minimal elements `x`
enabling `m`. -/
noncomputable def uds (L : Type*) [Lattice L] [Finite L] : DSC (UdsEvent L) where
  deps m := ({x : L | Minimal (udsEnables m) x}.toFinite.image udsCarrier).toFinset
  complete_of_mem_deps := by
    intro m Y hY n hnY
    obtain ⟨x, _, rfl⟩ := (Set.Finite.mem_toFinset _).mp hY
    obtain ⟨z, hz_min, hzx⟩ := exists_minimal_udsEnables_le (mem_udsCarrier_iff.mp hnY)
    exact ⟨udsCarrier z, (Set.Finite.mem_toFinset _).mpr ⟨z, hz_min, rfl⟩,
      udsCarrier_subset_iff.mpr hzx⟩
  notMem_of_mem_deps := by
    intro m Y hY hmY
    obtain ⟨x, hx_min, rfl⟩ := (Set.Finite.mem_toFinset _).mp hY
    exact (mem_udsCarrier_iff.mp hmY) hx_min.prop.choose_spec.2.1

@[simp]
lemma mem_uds_deps_iff {L : Type*} [Lattice L] [Finite L] {m : UdsEvent L}
    {Y : Finset (UdsEvent L)} :
    Y ∈ (uds L).deps m ↔ ∃ x : L, Minimal (udsEnables m) x ∧ Y = udsCarrier x := by
  simp [uds, eq_comm]

/-- For every `x : L`, `udsCarrier x` is a complete event set of `uds L`. -/
theorem isCompleteEventSet_udsCarrier {L : Type*} [Lattice L] [Finite L] (x : L) :
    IsCompleteEventSet (uds L).toPreDSC (udsCarrier x) := fun _ hn ↦ by
  obtain ⟨z, hz_min, hzx⟩ := exists_minimal_udsEnables_le (mem_udsCarrier_iff.mp hn)
  exact ⟨udsCarrier z, mem_uds_deps_iff.mpr ⟨z, hz_min, rfl⟩, udsCarrier_subset_iff.mpr hzx⟩

/-- In a finite bounded-below upper semimodular lattice `L` with no `DiamondM3` sublattice, every
complete event set of `uds L` is of the form `udsCarrier x` for a unique `x : L`. -/
theorem exists_udsCarrier_eq_of_isCompleteEventSet {L : Type*} [Lattice L] [OrderBot L] [Finite L]
    [IsUpperModularLattice L] (hM3 : ∀ K : Sublattice L, IsEmpty (K ≃o DiamondM3))
    {S : Finset (UdsEvent L)} (hS : IsCompleteEventSet (uds L).toPreDSC S) :
    ∃ x : L, udsCarrier x = S := by
  classical
  suffices h : ∀ k : ℕ, ∀ S : Finset (UdsEvent L),
      IsCompleteEventSet (uds L).toPreDSC S → S.card = k → ∃ x : L, udsCarrier x = S from
    h S.card S hS rfl
  intro k
  induction k with
  | zero =>
    intro S _ hcard
    exact ⟨⊥, udsCarrier_bot.trans (Finset.card_eq_zero.mp hcard).symm⟩
  | succ k ih =>
    intro S hSc hcard
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨m, hmS, hS'_comp⟩ := exists_erase_isComplete (uds L) hSc hne
    have hcard' : (S.erase m).card = k := by
      have := Finset.card_erase_of_mem hmS; omega
    obtain ⟨w, hw_eq⟩ := ih (S.erase m) hS'_comp hcard'
    have hwm : w ≤ m.1 := by
      by_contra hnwm
      have : m ∈ S.erase m := hw_eq ▸ mem_udsCarrier_iff.mpr hnwm
      exact (Finset.notMem_erase m S) this
    obtain ⟨Y, hYD, hYS⟩ := hSc m hmS
    have hmY : m ∉ Y := (uds L).notMem_of_mem_deps hYD
    have hYS' : Y ⊆ S.erase m := Finset.subset_erase.mpr ⟨hYS, hmY⟩
    obtain ⟨x, hx_min, rfl⟩ := mem_uds_deps_iff.mp hYD
    obtain ⟨y, hxy, _, hym⟩ := hx_min.prop
    have hxw : x ≤ w := udsCarrier_subset_iff.mp (hw_eq ▸ hYS')
    have hyw_inf : y ⊓ w = x := by
      rcases hxy.eq_or_eq (le_inf hxy.le hxw) inf_le_left with h | h
      · exact h
      · exact False.elim (hym ((inf_eq_left.mp h).trans hwm))
    have hw_cov : w ⋖ y ⊔ w := covBy_sup_of_inf_covBy_left (hyw_inf ▸ hxy)
    refine ⟨y ⊔ w, ?_⟩
    have hins : insert m (S.erase m) = S := Finset.insert_erase hmS
    rw [← hins, ← hw_eq]
    ext n
    rw [mem_udsCarrier_iff, Finset.mem_insert, mem_udsCarrier_iff]
    refine ⟨fun hnyw ↦ ?_, fun h ↦ ?_⟩
    · by_cases hnw : ¬ w ≤ n.1
      · exact Or.inr hnw
      · push Not at hnw
        obtain ⟨u, _, hu_uniq⟩ := existsUnique_infIrred_separating_of_covBy hM3 hw_cov
        have hn_eq : n = u := hu_uniq n ⟨hnw, hnyw⟩
        have hm_eq : m = u := hu_uniq m ⟨hwm, fun hle ↦ hym (le_sup_left.trans hle)⟩
        exact Or.inl (hn_eq.trans hm_eq.symm)
    · rcases h with rfl | hnw
      · exact fun hle ↦ hym (le_sup_left.trans hle)
      · exact fun hle ↦ hnw (le_sup_right.trans hle)

/-- **Converse Representation Isomorphism (`rdp ∘ uds ≃o id`)**: every finite bounded-below upper
semimodular lattice `L` containing no `DiamondM3` sublattice is canonically order-isomorphic to
`CompleteEventSet (uds L).toPreDSC`. -/
noncomputable def rdpUdsOrderIso (L : Type*) [Lattice L] [OrderBot L] [Finite L]
    [IsUpperModularLattice L] (hM3 : ∀ K : Sublattice L, IsEmpty (K ≃o DiamondM3)) :
    L ≃o CompleteEventSet (uds L).toPreDSC where
  toEquiv := Equiv.ofBijective
    (fun x : L ↦ (⟨udsCarrier x, isCompleteEventSet_udsCarrier x⟩ :
      CompleteEventSet (uds L).toPreDSC))
    ⟨fun _ _ h ↦ udsCarrier_injective L (congrArg CompleteEventSet.carrier h),
     fun X ↦ by
      obtain ⟨x, hx⟩ := exists_udsCarrier_eq_of_isCompleteEventSet hM3 X.isComplete
      exact ⟨x, CompleteEventSet.ext hx⟩⟩
  map_rel_iff' := udsCarrier_subset_iff

@[simp]
lemma rdpUdsOrderIso_carrier {L : Type*} [Lattice L] [OrderBot L] [Finite L]
    [IsUpperModularLattice L] (hM3 : ∀ K : Sublattice L, IsEmpty (K ≃o DiamondM3)) (x : L) :
    (rdpUdsOrderIso L hM3 x).carrier = udsCarrier x := rfl

end ConverseDirection

/-! ### 3. Event-Renaming Isomorphism, Normalized DSCs, and `uds ∘ rdp` -/

section DSCIsoAndNormalized

/-- An isomorphism of dependency structures with choice ("equivalence up to event renaming") is a
bijection `equiv : E₁ ≃ E₂` transporting alternative dependency sets between `D₁` and `D₂`. -/
structure DSC.Iso {E₁ E₂ : Type*} [Finite E₁] [Finite E₂] (D₁ : DSC E₁) (D₂ : DSC E₂) where
  /-- Bijection renaming events of `D₁` to events of `D₂`. -/
  equiv : E₁ ≃ E₂
  /-- Compatibility of alternative dependency sets under `equiv`. -/
  deps_equiv : ∀ (e : E₁) (Y : Finset E₂),
    Y ∈ D₂.deps (equiv e) ↔ ∃ X ∈ D₁.deps e, X.map equiv.toEmbedding = Y

/-- Identity isomorphism of a DSC. -/
def DSC.Iso.refl {E : Type*} [Finite E] (D : DSC E) : DSC.Iso D D where
  equiv := Equiv.refl E
  deps_equiv _ Y :=
    ⟨fun h ↦ ⟨Y, h, Finset.map_refl⟩, fun ⟨_, hX, hXY⟩ ↦ by subst hXY; simpa using hX⟩

/-- Inverse of a DSC isomorphism. -/
def DSC.Iso.symm {E₁ E₂ : Type*} [Finite E₁] [Finite E₂] {D₁ : DSC E₁} {D₂ : DSC E₂}
    (φ : DSC.Iso D₁ D₂) : DSC.Iso D₂ D₁ where
  equiv := φ.equiv.symm
  deps_equiv e₂ X := by
    have h := φ.deps_equiv (φ.equiv.symm e₂) (X.map φ.equiv.toEmbedding)
    rw [φ.equiv.apply_symm_apply] at h
    refine ⟨fun hX ↦ ⟨X.map φ.equiv.toEmbedding, h.mpr ⟨X, hX, rfl⟩, by ext a; simp⟩,
      fun ⟨Y, hY, hYX⟩ ↦ ?_⟩
    subst hYX
    have hmap : (Y.map φ.equiv.symm.toEmbedding).map φ.equiv.toEmbedding = Y := by ext b; simp
    obtain ⟨X', hX', hX'eq⟩ := h.mp (hmap.symm ▸ hY)
    have heq : X' = Y.map φ.equiv.symm.toEmbedding := by
      ext a
      have hm : φ.equiv a ∈ X'.map φ.equiv.toEmbedding ↔
          φ.equiv a ∈ (Y.map φ.equiv.symm.toEmbedding).map φ.equiv.toEmbedding := by
        rw [hX'eq, hmap]
      simpa using hm
    exact heq ▸ hX'

/-- Composition of DSC isomorphisms. -/
def DSC.Iso.trans {E₁ E₂ E₃ : Type*} [Finite E₁] [Finite E₂] [Finite E₃]
    {D₁ : DSC E₁} {D₂ : DSC E₂} {D₃ : DSC E₃}
    (φ₁ : DSC.Iso D₁ D₂) (φ₂ : DSC.Iso D₂ D₃) : DSC.Iso D₁ D₃ where
  equiv := φ₁.equiv.trans φ₂.equiv
  deps_equiv e₁ Z := by
    change Z ∈ D₃.deps (φ₂.equiv (φ₁.equiv e₁)) ↔ _
    rw [φ₂.deps_equiv]
    refine ⟨fun ⟨Y, hY, hYZ⟩ ↦ ?_, fun ⟨X, hX, hXZ⟩ ↦ ?_⟩
    · obtain ⟨X, hX, hXY⟩ := (φ₁.deps_equiv e₁ Y).mp hY
      exact ⟨X, hX, by rw [← hYZ, ← hXY, Finset.map_map]; rfl⟩
    · exact ⟨X.map φ₁.equiv.toEmbedding, (φ₁.deps_equiv e₁ _).mpr ⟨X, hX, rfl⟩,
        by rw [← hXZ, Finset.map_map]; rfl⟩

/-- Any DSC isomorphism `φ : DSC.Iso D₁ D₂` induces a canonical order isomorphism between
`CompleteEventSet D₁.toPreDSC` and `CompleteEventSet D₂.toPreDSC`. -/
def DSC.Iso.completeEventSetOrderIso {E₁ E₂ : Type*} [Finite E₁] [Finite E₂]
    {D₁ : DSC E₁} {D₂ : DSC E₂} (φ : DSC.Iso D₁ D₂) :
    CompleteEventSet D₁.toPreDSC ≃o CompleteEventSet D₂.toPreDSC where
  toFun X := ⟨X.carrier.map φ.equiv.toEmbedding, fun e₂ he₂ ↦ by
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_map.mp he₂
    obtain ⟨Y, hY, hYX⟩ := X.isComplete e₁ he₁
    exact ⟨Y.map φ.equiv.toEmbedding, (φ.deps_equiv e₁ _).mpr ⟨Y, hY, rfl⟩,
      Finset.map_subset_map.mpr hYX⟩⟩
  invFun Z := ⟨Z.carrier.map φ.equiv.symm.toEmbedding, fun e₁ he₁ ↦ by
    obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_map.mp he₁
    obtain ⟨W, hW, hWZ⟩ := Z.isComplete e₂ he₂
    exact ⟨W.map φ.equiv.symm.toEmbedding, (φ.symm.deps_equiv e₂ _).mpr ⟨W, hW, rfl⟩,
      Finset.map_subset_map.mpr hWZ⟩⟩
  left_inv X := by ext a; simp
  right_inv Z := by ext b; simp
  map_rel_iff' := Finset.map_subset_map

/-- A DSC `D` is **normalized** (irredundant) if every event is enabled (`D.NonemptyDepSets`) and
for each event `e`, its collection `D.deps e` of alternative dependency sets is an antichain under
subset inclusion (no dependency set strictly contains another). -/
def DSC.IsNormalized {E : Type*} [Finite E] (D : DSC E) : Prop :=
  D.NonemptyDepSets ∧ ∀ (e : E) ⦃Y₁ Y₂ : Finset E⦄,
    Y₁ ∈ D.deps e → Y₂ ∈ D.deps e → Y₁ ⊆ Y₂ → Y₁ = Y₂

lemma DSC.isNormalized_def {E : Type*} [Finite E] (D : DSC E) :
    D.IsNormalized = (D.NonemptyDepSets ∧ ∀ (e : E) ⦃Y₁ Y₂ : Finset E⦄,
      Y₁ ∈ D.deps e → Y₂ ∈ D.deps e → Y₁ ⊆ Y₂ → Y₁ = Y₂) := rfl

@[simp, grind =]
lemma DSC.isNormalized_iff {E : Type*} [Finite E] {D : DSC E} :
    D.IsNormalized ↔ D.NonemptyDepSets ∧ ∀ (e : E) ⦃Y₁ Y₂ : Finset E⦄,
      Y₁ ∈ D.deps e → Y₂ ∈ D.deps e → Y₁ ⊆ Y₂ → Y₁ = Y₂ := Iff.rfl

private lemma DSC.Iso.isNormalized_imp {E₁ E₂ : Type*} [Finite E₁] [Finite E₂]
    {D₁ : DSC E₁} {D₂ : DSC E₂} (φ : DSC.Iso D₁ D₂) (h : D₁.IsNormalized) :
    D₂.IsNormalized := by
  obtain ⟨hNe, hAnti⟩ := h
  refine ⟨fun b ↦ ?_, fun b W₁ W₂ hW₁ hW₂ hsub ↦ ?_⟩
  · obtain ⟨X, hX⟩ := hNe (φ.equiv.symm b)
    have hb := φ.deps_equiv (φ.equiv.symm b) (X.map φ.equiv.toEmbedding)
    rw [φ.equiv.apply_symm_apply] at hb
    exact ⟨X.map φ.equiv.toEmbedding, hb.mpr ⟨X, hX, rfl⟩⟩
  · have hb₁ := φ.deps_equiv (φ.equiv.symm b) W₁
    have hb₂ := φ.deps_equiv (φ.equiv.symm b) W₂
    rw [φ.equiv.apply_symm_apply] at hb₁ hb₂
    obtain ⟨X₁, hX₁, rfl⟩ := hb₁.mp hW₁
    obtain ⟨X₂, hX₂, rfl⟩ := hb₂.mp hW₂
    rw [hAnti _ hX₁ hX₂ (Finset.map_subset_map.mp hsub)]

/-- `DSC.IsNormalized` is invariant under DSC isomorphism. -/
theorem DSC.Iso.isNormalized_iff {E₁ E₂ : Type*} [Finite E₁] [Finite E₂]
    {D₁ : DSC E₁} {D₂ : DSC E₂} (φ : DSC.Iso D₁ D₂) :
    D₁.IsNormalized ↔ D₂.IsNormalized :=
  ⟨φ.isNormalized_imp, φ.symm.isNormalized_imp⟩

/-- For every finite lattice `L`, `uds L` is normalized. -/
theorem uds_isNormalized (L : Type*) [Lattice L] [Finite L] : (uds L).IsNormalized := by
  refine ⟨fun m ↦ ?_, fun m Y₁ Y₂ hY₁ hY₂ hsub ↦ ?_⟩
  · have hen : udsEnables m m.1 :=
      ⟨m.2.uniqueCover, m.2.covBy_uniqueCover, le_rfl, m.2.covBy_uniqueCover.lt.not_ge⟩
    obtain ⟨x, _, hx_min⟩ := exists_minimal_le_of_wellFoundedLT (udsEnables m) m.1 hen
    exact ⟨udsCarrier x, mem_uds_deps_iff.mpr ⟨x, hx_min, rfl⟩⟩
  · obtain ⟨x₁, hx₁, rfl⟩ := mem_uds_deps_iff.mp hY₁
    obtain ⟨x₂, hx₂, rfl⟩ := mem_uds_deps_iff.mp hY₂
    exact congrArg udsCarrier (hx₂.eq_of_le hx₁.prop (udsCarrier_subset_iff.mp hsub))

/-- The running example `s7DSC` is normalized. -/
theorem isNormalized_s7DSC : s7DSC.IsNormalized := by
  rw [DSC.isNormalized_iff, PreDSC.nonemptyDepSets_iff]
  refine ⟨fun e ↦ by cases e <;> decide, fun e Y₁ Y₂ hY₁ hY₂ hsub ↦ ?_⟩
  cases e <;> simp only [s7DSC_deps_a, s7DSC_deps_b, s7DSC_deps_c,
    Finset.mem_insert, Finset.mem_singleton] at hY₁ hY₂
  · rcases hY₁ with rfl | rfl <;> rcases hY₂ with rfl | rfl
    · rfl
    · exact absurd hsub (by decide)
    · exact absurd hsub (by decide)
    · rfl
  · subst hY₁ hY₂; rfl
  · subst hY₁ hY₂; rfl

section RdpMeetIrreducibles

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Maximum complete event set of `D` not containing `e`. -/
def maxAvoiding (D : DSC E) (e : E) : CompleteEventSet D.toPreDSC where
  carrier := (Finset.univ.filter fun W : CompleteEventSet D.toPreDSC ↦
    e ∉ W.carrier).biUnion CompleteEventSet.carrier
  isComplete' := isCompleteEventSet_biUnion D.toPreDSC _ _ fun W _ ↦ W.isComplete

@[simp]
lemma notMem_maxAvoiding_carrier (D : DSC E) (e : E) :
    e ∉ (maxAvoiding D e).carrier := fun he ↦ by
  obtain ⟨W, hW, heW⟩ := Finset.mem_biUnion.mp he
  exact (Finset.mem_filter.mp hW).2 heW

@[simp]
lemma le_maxAvoiding_iff (D : DSC E) {e : E} {W : CompleteEventSet D.toPreDSC} :
    W ≤ maxAvoiding D e ↔ e ∉ W.carrier :=
  ⟨fun h heW ↦ notMem_maxAvoiding_carrier D e (h heW), fun heW _ hxW ↦
    Finset.mem_biUnion.mpr ⟨W, Finset.mem_filter.mpr ⟨Finset.mem_univ W, heW⟩, hxW⟩⟩

private def insertMaxAvoiding (D : DSC E) {e : E} (he : D.IsEnabled e) :
    CompleteEventSet D.toPreDSC where
  carrier := insert e (maxAvoiding D e).carrier
  isComplete' := by
    obtain ⟨Y, hYD⟩ := he
    have hYle : Y ⊆ (maxAvoiding D e).carrier :=
      (le_maxAvoiding_iff D (W := ⟨Y, D.complete_of_mem_deps hYD⟩)).mpr
        (D.notMem_of_mem_deps hYD)
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxM
    · exact ⟨Y, hYD, hYle.trans (Finset.subset_insert _ _)⟩
    · obtain ⟨Z, hZD, hZM⟩ := (maxAvoiding D e).isComplete x hxM
      exact ⟨Z, hZD, hZM.trans (Finset.subset_insert _ _)⟩

/-- For every enabled event `e` of `D`, `maxAvoiding D e` is meet-irreducible in
`CompleteEventSet D.toPreDSC`. -/
theorem infIrred_maxAvoiding (D : DSC E) {e : E} (he : D.IsEnabled e) :
    InfIrred (maxAvoiding D e) := by
  rw [infIrred_iff_existsUnique_covBy]
  refine ⟨insertMaxAvoiding D he,
    (covBy_iff_exists_insert D).mpr ⟨e, notMem_maxAvoiding_carrier D e, rfl⟩, fun Z hZ ↦ ?_⟩
  have heZ : e ∈ Z.carrier := by
    by_contra hneZ; exact hZ.lt.not_ge ((le_maxAvoiding_iff D).mpr hneZ)
  have hle : insertMaxAvoiding D he ≤ Z := Finset.insert_subset_iff.mpr ⟨heZ, hZ.le⟩
  rcases hZ.eq_or_eq (covBy_iff_exists_insert D |>.mpr
    ⟨e, notMem_maxAvoiding_carrier D e, rfl⟩).le hle with heq | heq
  · exact False.elim ((notMem_maxAvoiding_carrier D e)
      (heq ▸ Finset.mem_insert_self e (maxAvoiding D e).carrier))
  · exact heq.symm

/-- Canonical bijection between enabled events of `D` and meet-irreducible elements of
`CompleteEventSet D.toPreDSC`. -/
noncomputable def enabledEventEquivUdsEvent (D : DSC E) :
    {e : E // D.IsEnabled e} ≃ UdsEvent (CompleteEventSet D.toPreDSC) :=
  Equiv.ofBijective
    (fun e ↦ ⟨maxAvoiding D e.1, infIrred_maxAvoiding D e.2⟩)
    ⟨fun e₁ e₂ h ↦ by
      have hM : maxAvoiding D e₁.1 = maxAvoiding D e₂.1 := congrArg Subtype.val h
      by_contra hne
      have he₂_not : e₂.1 ∉ (insertMaxAvoiding D e₁.2).carrier := by
        change e₂.1 ∉ insert e₁.1 (maxAvoiding D e₁.1).carrier
        rw [Finset.mem_insert, not_or]
        exact ⟨fun heq ↦ hne (Subtype.ext heq.symm), hM ▸ notMem_maxAvoiding_carrier D e₂.1⟩
      have hle : insertMaxAvoiding D e₁.2 ≤ maxAvoiding D e₁.1 :=
        hM.symm ▸ (le_maxAvoiding_iff D).mpr he₂_not
      exact (notMem_maxAvoiding_carrier D e₁.1) (hle (Finset.mem_insert_self e₁.1 _)),
     fun m ↦ by
      obtain ⟨e, he_not, hu_eq⟩ := (covBy_iff_exists_insert D).mp m.2.covBy_uniqueCover
      have he_en : D.IsEnabled e := (D.mem_exists_complete_iff_isEnabled).mp
        ⟨m.2.uniqueCover.carrier, m.2.uniqueCover.isComplete, hu_eq ▸ Finset.mem_insert_self e _⟩
      refine ⟨⟨e, he_en⟩, Subtype.ext (le_antisymm ?_ ((le_maxAvoiding_iff D).mpr he_not))⟩
      by_contra hnot_le
      have huc : m.2.uniqueCover ≤ maxAvoiding D e := m.2.lt_iff_uniqueCover_le.mp
        (lt_of_le_not_ge ((le_maxAvoiding_iff D).mpr he_not) hnot_le)
      exact (notMem_maxAvoiding_carrier D e) (huc (hu_eq ▸ Finset.mem_insert_self e _))⟩

@[simp]
lemma coe_enabledEventEquivUdsEvent_apply (D : DSC E) (e : {e : E // D.IsEnabled e}) :
    ((enabledEventEquivUdsEvent D e : UdsEvent (CompleteEventSet D.toPreDSC)) :
      CompleteEventSet D.toPreDSC) = maxAvoiding D e.1 := rfl

private lemma udsEnables_maxAvoiding_iff (D : DSC E) {e : E} (he : D.IsEnabled e)
    (X : CompleteEventSet D.toPreDSC) :
    udsEnables ⟨maxAvoiding D e, infIrred_maxAvoiding D he⟩ X ↔
      e ∉ X.carrier ∧ ∃ Y ∈ D.deps e, Y ⊆ X.carrier := by
  rw [udsEnables_iff]
  refine ⟨fun ⟨Z, hXZ, hXm, hZm⟩ ↦ ?_, fun ⟨heX, Y, hYD, hYX⟩ ↦ ?_⟩
  · have heX : e ∉ X.carrier := (le_maxAvoiding_iff D).mp hXm
    have heZ : e ∈ Z.carrier := by
      by_contra hneZ; exact hZm ((le_maxAvoiding_iff D).mpr hneZ)
    obtain ⟨e', _, hZ_eq⟩ := (covBy_iff_exists_insert D).mp hXZ
    have hee' : e = e' :=
      (Finset.mem_insert.mp (hZ_eq ▸ heZ)).resolve_right fun hx ↦ heX hx
    subst hee'
    obtain ⟨Y, hYD, hYZ⟩ := Z.isComplete e heZ
    refine ⟨heX, Y, hYD, fun y hy ↦ ?_⟩
    rcases Finset.mem_insert.mp (hZ_eq ▸ hYZ hy) with rfl | hyX
    · exact (D.notMem_of_mem_deps hYD hy).elim
    · exact hyX
  · let Z : CompleteEventSet D.toPreDSC := ⟨insert e X.carrier, fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hxX
      · exact ⟨Y, hYD, hYX.trans (Finset.subset_insert _ _)⟩
      · obtain ⟨W, hWD, hWX⟩ := X.isComplete x hxX
        exact ⟨W, hWD, hWX.trans (Finset.subset_insert _ _)⟩⟩
    exact ⟨Z, (covBy_iff_exists_insert D).mpr ⟨e, heX, rfl⟩,
      (le_maxAvoiding_iff D).mpr heX, fun hZm ↦
        (notMem_maxAvoiding_carrier D e) (hZm (Finset.mem_insert_self e X.carrier))⟩

/-- **Roundtrip Isomorphism (`D ≅ uds (rdp D)`)**: every normalized DSC `D` is canonically
isomorphic up to event renaming to `uds (CompleteEventSet D.toPreDSC)`. -/
noncomputable def udsRdpIso (D : DSC E) (hD : D.IsNormalized) :
    DSC.Iso D (uds (CompleteEventSet D.toPreDSC)) where
  equiv := (Equiv.subtypeUnivEquiv hD.1).symm.trans (enabledEventEquivUdsEvent D)
  deps_equiv e W := by
    let φ : E ≃ UdsEvent (CompleteEventSet D.toPreDSC) :=
      (Equiv.subtypeUnivEquiv hD.1).symm.trans (enabledEventEquivUdsEvent D)
    have hφ_apply : ∀ a : E, φ a = ⟨maxAvoiding D a, infIrred_maxAvoiding D (hD.1 a)⟩ :=
      fun _ ↦ rfl
    have hmap_carrier : ∀ X : CompleteEventSet D.toPreDSC,
        X.carrier.map φ.toEmbedding = udsCarrier X := fun X ↦ by
      ext m; obtain ⟨a, rfl⟩ := φ.surjective m
      rw [Finset.mem_map_equiv, Equiv.symm_apply_apply, mem_udsCarrier_iff, hφ_apply,
        le_maxAvoiding_iff, not_not]
    change W ∈ (uds (CompleteEventSet D.toPreDSC)).deps (φ e) ↔
      ∃ Y ∈ D.deps e, Y.map φ.toEmbedding = W
    rw [mem_uds_deps_iff, hφ_apply e]
    refine ⟨fun ⟨X, hX_min, hWX⟩ ↦ ?_, fun ⟨Y, hYD, hYW⟩ ↦ ?_⟩
    · subst hWX
      obtain ⟨_, Y, hYD, hYX⟩ := (udsEnables_maxAvoiding_iff D (hD.1 e) X).mp hX_min.prop
      let Yset : CompleteEventSet D.toPreDSC := ⟨Y, D.complete_of_mem_deps hYD⟩
      have hYen : udsEnables ⟨maxAvoiding D e, infIrred_maxAvoiding D (hD.1 e)⟩ Yset :=
        (udsEnables_maxAvoiding_iff D (hD.1 e) Yset).mpr
          ⟨D.notMem_of_mem_deps hYD, Y, hYD, le_rfl⟩
      have hXY_eq : X = Yset := (hX_min.eq_of_le hYen hYX).symm
      exact ⟨Y, hYD, hXY_eq ▸ hmap_carrier Yset⟩
    · subst hYW
      let Yset : CompleteEventSet D.toPreDSC := ⟨Y, D.complete_of_mem_deps hYD⟩
      refine ⟨Yset, ?_, hmap_carrier Yset⟩
      rw [minimal_iff]
      refine ⟨(udsEnables_maxAvoiding_iff D (hD.1 e) Yset).mpr
        ⟨D.notMem_of_mem_deps hYD, Y, hYD, le_rfl⟩, fun Z hZen hZY ↦ ?_⟩
      obtain ⟨_, Y', hY'D, hY'Z⟩ := (udsEnables_maxAvoiding_iff D (hD.1 e) Z).mp hZen
      have hY_sub : Y ⊆ Z.carrier := (hD.2 e hY'D hYD (hY'Z.trans hZY)) ▸ hY'Z
      exact CompleteEventSet.ext (Finset.Subset.antisymm hY_sub hZY)

/-- A DSC `D` is isomorphic to `uds (CompleteEventSet D.toPreDSC)` if and only if `D` is
normalized. -/
theorem dscIso_iff_isNormalized_uds (D : DSC E) :
    Nonempty (DSC.Iso D (uds (CompleteEventSet D.toPreDSC))) ↔ D.IsNormalized :=
  ⟨fun ⟨φ⟩ ↦ φ.isNormalized_iff.mpr (uds_isNormalized _), fun hD ↦ ⟨udsRdpIso D hD⟩⟩

end RdpMeetIrreducibles

/-- One-event DSC with an unreachable event (`deps () = ∅`). -/
def unreachableDSC : DSC Unit where
  deps _ := ∅
  complete_of_mem_deps _ _ h := by cases h
  notMem_of_mem_deps _ _ h := by cases h

/-- Because `unreachableDSC` is not normalized (its event is unreachable), it is not isomorphic
to `uds (CompleteEventSet unreachableDSC.toPreDSC)`. -/
theorem isEmpty_iso_uds_unreachableDSC :
    IsEmpty (DSC.Iso unreachableDSC (uds (CompleteEventSet unreachableDSC.toPreDSC))) :=
  ⟨fun φ ↦ Finset.not_nonempty_empty (((dscIso_iff_isNormalized_uds unreachableDSC).mp ⟨φ⟩).1 ())⟩

/-- Two-event DSC with enabled events where `true` has a redundant superset dependency set
`deps true = {∅, {false}}`. -/
def redundantDSC : DSC Bool where
  deps
    | false => {∅}
    | true => {∅, {false}}
  complete_of_mem_deps := by decide
  notMem_of_mem_deps := by decide

/-- `redundantDSC` satisfies `NonemptyDepSets`, yet is not isomorphic to
`uds (CompleteEventSet redundantDSC.toPreDSC)` because `{false}` is a redundant strict superset of
`∅` in `redundantDSC.deps true`. -/
theorem isEmpty_iso_uds_redundantDSC :
    redundantDSC.NonemptyDepSets ∧
      IsEmpty (DSC.Iso redundantDSC (uds (CompleteEventSet redundantDSC.toPreDSC))) := by
  refine ⟨fun b ↦ by cases b <;> decide, ⟨fun φ ↦ ?_⟩⟩
  have hnorm : redundantDSC.IsNormalized := (dscIso_iff_isNormalized_uds redundantDSC).mp ⟨φ⟩
  exact absurd (hnorm.2 true (by decide) (by decide) (Finset.empty_subset _) :
    (∅ : Finset Bool) = {false}) (by decide)

end DSCIsoAndNormalized

/-! ### 4. Source Discrepancy on `FD(L) / Q(L)`: The `11`-Element Lattice `L₁₁` -/

section Erratum2L11

/-- Four-event normalized DSC `l11DSC` (`0 ↦ {∅}`, `1 ↦ {{0}, {2, 3}}`, `2 ↦ {{3}, {0, 1}}`,
`3 ↦ {∅}`) whose reachable dependency lattice `L₁₁` has cardinality `11`. -/
def l11DSC : DSC (Fin 4) where
  deps
    | 0 => {∅}
    | 1 => {{0}, {2, 3}}
    | 2 => {{3}, {0, 1}}
    | 3 => {∅}
  complete_of_mem_deps := by decide
  notMem_of_mem_deps := by decide

/-- The reachable dependency lattice `CompleteEventSet l11DSC.toPreDSC` (`L₁₁`) has cardinality
`11`. -/
theorem card_completeEventSet_l11DSC :
    Fintype.card (CompleteEventSet l11DSC.toPreDSC) = 11 := by decide

/-- The binary relation `Q(L)` on join-irreducible elements `{j : L // PosetSupIrred j}` defined
by `∃ x : L, x < a.1 ⊔ b.1 ∧ x ⊔ a.1 = a.1 ⊔ b.1 ∧ x ⊔ b.1 = a.1 ⊔ b.1`. -/
def inPaperQL (L : Type*) [Lattice L] (a b : {j : L // PosetSupIrred j}) : Prop :=
  ∃ x : L, x < a.1 ⊔ b.1 ∧ x ⊔ a.1 = a.1 ⊔ b.1 ∧ x ⊔ b.1 = a.1 ⊔ b.1

lemma inPaperQL_def (L : Type*) [Lattice L] (a b : {j : L // PosetSupIrred j}) :
    inPaperQL L a b =
      ∃ x : L, x < a.1 ⊔ b.1 ∧ x ⊔ a.1 = a.1 ⊔ b.1 ∧ x ⊔ b.1 = a.1 ⊔ b.1 := rfl

private lemma posetSupIrred_of_witness {P : Type*} [PartialOrder P] (x w : P)
    (hub : ∀ y : P, y < x → y ≤ w) (hnle : ¬ x ≤ w) :
    PosetSupIrred x := fun hlub ↦ hnle (hlub.2 hub)

/-- On `L₁₁ = CompleteEventSet l11DSC.toPreDSC`, the equivalence closure of `inPaperQL L₁₁`
identifies two strictly comparable join-irreducible elements (`{0, 1} < {0, 1, 2}`), creating a
self-dependency cycle when quotienting the free dependency structure `FD(L₁₁)`. -/
theorem l11_eqvGen_inPaperQL_strict_lt :
    ∃ a b : {j : CompleteEventSet l11DSC.toPreDSC // PosetSupIrred j},
      a < b ∧ Relation.EqvGen (inPaperQL (CompleteEventSet l11DSC.toPreDSC)) a b := by
  let x₀₁ : CompleteEventSet l11DSC.toPreDSC := ⟨{0, 1}, by decide⟩
  let x₁₂₃ : CompleteEventSet l11DSC.toPreDSC := ⟨{1, 2, 3}, by decide⟩
  let x₀₁₂ : CompleteEventSet l11DSC.toPreDSC := ⟨{0, 1, 2}, by decide⟩
  let j₀₁ : {j : CompleteEventSet l11DSC.toPreDSC // PosetSupIrred j} :=
    ⟨x₀₁, posetSupIrred_of_witness x₀₁ ⟨{0}, by decide⟩ (by decide) (by decide)⟩
  let j₁₂₃ : {j : CompleteEventSet l11DSC.toPreDSC // PosetSupIrred j} :=
    ⟨x₁₂₃, posetSupIrred_of_witness x₁₂₃ ⟨{2, 3}, by decide⟩ (by decide) (by decide)⟩
  let j₀₁₂ : {j : CompleteEventSet l11DSC.toPreDSC // PosetSupIrred j} :=
    ⟨x₀₁₂, posetSupIrred_of_witness x₀₁₂ x₀₁ (by decide) (by decide)⟩
  have hrel1 : inPaperQL (CompleteEventSet l11DSC.toPreDSC) j₀₁ j₁₂₃ := by
    refine ⟨⟨{0, 2, 3}, by decide⟩, ?_, ?_, ?_⟩ <;>
      simp only [completeEventSet_lt_iff, completeEventSet_ext_iff, completeEventSet_sup_carrier]
      <;> decide
  have hrel2 : inPaperQL (CompleteEventSet l11DSC.toPreDSC) j₁₂₃ j₀₁₂ := by
    refine ⟨⟨{0, 3}, by decide⟩, ?_, ?_, ?_⟩ <;>
      simp only [completeEventSet_lt_iff, completeEventSet_ext_iff, completeEventSet_sup_carrier]
      <;> decide
  exact ⟨j₀₁, j₀₁₂, show x₀₁ < x₀₁₂ by decide,
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hrel1) (Relation.EqvGen.rel _ _ hrel2)⟩

/-- On `L₁₁`, the quotient of `{j : L₁₁ // PosetSupIrred j}` by `Relation.EqvGen (inPaperQL L₁₁)`
has cardinality `3`. -/
theorem card_quotient_inPaperQL_l11 :
    Nat.card (Quotient (Relation.EqvGen.setoid
      (inPaperQL (CompleteEventSet l11DSC.toPreDSC)))) = 3 := by
  let x₀ : rdp l11DSC := ⟨{0}, by decide⟩; let x₃ : rdp l11DSC := ⟨{3}, by decide⟩
  let x₀₁ : rdp l11DSC := ⟨{0, 1}, by decide⟩; let x₂₃ : rdp l11DSC := ⟨{2, 3}, by decide⟩
  let x₀₁₂ : rdp l11DSC := ⟨{0, 1, 2}, by decide⟩; let x₁₂₃ : rdp l11DSC := ⟨{1, 2, 3}, by decide⟩
  let j₀ : {j : rdp l11DSC // PosetSupIrred j} :=
    ⟨x₀, posetSupIrred_of_witness x₀ ⊥ (by decide) (by decide)⟩
  let j₃ : {j : rdp l11DSC // PosetSupIrred j} :=
    ⟨x₃, posetSupIrred_of_witness x₃ ⊥ (by decide) (by decide)⟩
  let j₀₁ : {j : rdp l11DSC // PosetSupIrred j} :=
    ⟨x₀₁, posetSupIrred_of_witness x₀₁ x₀ (by decide) (by decide)⟩
  let j₂₃ : {j : rdp l11DSC // PosetSupIrred j} :=
    ⟨x₂₃, posetSupIrred_of_witness x₂₃ x₃ (by decide) (by decide)⟩
  let j₀₁₂ : {j : rdp l11DSC // PosetSupIrred j} :=
    ⟨x₀₁₂, posetSupIrred_of_witness x₀₁₂ x₀₁ (by decide) (by decide)⟩
  let j₁₂₃ : {j : rdp l11DSC // PosetSupIrred j} :=
    ⟨x₁₂₃, posetSupIrred_of_witness x₁₂₃ x₂₃ (by decide) (by decide)⟩
  have hcls : ∀ j : {j : rdp l11DSC // PosetSupIrred j},
      j = j₀ ∨ j = j₃ ∨ j = j₀₁ ∨ j = j₂₃ ∨ j = j₀₁₂ ∨ j = j₁₂₃ := by
    rintro ⟨X, hX⟩
    have hnot : ∀ Y : rdp l11DSC, Y ∉ ({x₀, x₃, x₀₁, x₂₃, x₀₁₂, x₁₂₃} : Finset (rdp l11DSC)) →
        IsLUB {Z : rdp l11DSC | Z < Y} Y := fun Y hY ↦ ⟨fun _ hZ ↦ hZ.le, fun U hU ↦ by
      revert hY hU
      change Y ∉ ({x₀, x₃, x₀₁, x₂₃, x₀₁₂, x₁₂₃} : Finset (rdp l11DSC)) →
        (∀ Z : rdp l11DSC, Z < Y → Z ≤ U) → Y ≤ U
      revert U Y; decide⟩
    by_contra! hne; refine hX (hnot X ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ hne.1 (Subtype.ext h), fun h ↦ hne.2.1 (Subtype.ext h),
      fun h ↦ hne.2.2.1 (Subtype.ext h), fun h ↦ hne.2.2.2.1 (Subtype.ext h),
      fun h ↦ hne.2.2.2.2.1 (Subtype.ext h), fun h ↦ hne.2.2.2.2.2 (Subtype.ext h)⟩
  have hrel1 : inPaperQL (rdp l11DSC) j₀₁ j₁₂₃ := by
    refine ⟨⟨{0, 2, 3}, by decide⟩, ?_, ?_, ?_⟩ <;>
      simp only [completeEventSet_lt_iff, completeEventSet_ext_iff, completeEventSet_sup_carrier]
      <;> decide
  have hrel2 : inPaperQL (rdp l11DSC) j₁₂₃ j₀₁₂ := by
    refine ⟨⟨{0, 3}, by decide⟩, ?_, ?_, ?_⟩ <;>
      simp only [completeEventSet_lt_iff, completeEventSet_ext_iff, completeEventSet_sup_carrier]
      <;> decide
  have hrel3 : inPaperQL (rdp l11DSC) j₀₁₂ j₂₃ := by
    refine ⟨⟨{0, 1, 3}, by decide⟩, ?_, ?_, ?_⟩ <;>
      simp only [completeEventSet_lt_iff, completeEventSet_ext_iff, completeEventSet_sup_carrier]
      <;> decide
  let tag : {j : rdp l11DSC // PosetSupIrred j} → Fin 3 := fun j ↦
    if j.1.carrier = {0} then 0 else if j.1.carrier = {3} then 1 else 2
  have hmem_J : ∀ j : {j : rdp l11DSC // PosetSupIrred j},
      j.1 ∈ ({x₀, x₃, x₀₁, x₂₃, x₀₁₂, x₁₂₃} : Finset (rdp l11DSC)) := by
    intro j; rcases hcls j with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have htag_rel : ∀ a b, inPaperQL (rdp l11DSC) a b → tag a = tag b := by
    intro a b ⟨x, hlt, hxa, hxb⟩
    by_cases hab_eq : a = b
    · rw [hab_eq]
    · have hne_val : a.1 ≠ b.1 := fun h ↦ hab_eq (Subtype.ext h)
      have hn_atom : ∀ s : rdp l11DSC, (s = x₀ ∨ s = x₃) →
          ∀ v ∈ ({x₀, x₃, x₀₁, x₂₃, x₀₁₂, x₁₂₃} : Finset (rdp l11DSC)),
            s ≠ v → ∀ w : rdp l11DSC, w < s ⊔ v → ¬ (w ⊔ s = s ⊔ v ∧ w ⊔ v = s ⊔ v) := by
        intro s hs v hv hne w hw ⟨h1, h2⟩
        revert hs hv hne hw h1 h2
        simp only [completeEventSet_lt_iff, completeEventSet_ext_iff, completeEventSet_sup_carrier,
          Finset.mem_insert, Finset.mem_singleton]
        revert w v s; decide
      have ha0 : a.1.carrier ≠ {0} := fun h ↦
        hn_atom a.1 (Or.inl (CompleteEventSet.ext h)) b.1 (hmem_J b) hne_val x hlt ⟨hxa, hxb⟩
      have hb0 : b.1.carrier ≠ {0} := fun h ↦
        hn_atom b.1 (Or.inl (CompleteEventSet.ext h)) a.1 (hmem_J a) hne_val.symm x
          (sup_comm a.1 b.1 ▸ hlt) ⟨sup_comm a.1 b.1 ▸ hxb, sup_comm a.1 b.1 ▸ hxa⟩
      have ha3 : a.1.carrier ≠ {3} := fun h ↦
        hn_atom a.1 (Or.inr (CompleteEventSet.ext h)) b.1 (hmem_J b) hne_val x hlt ⟨hxa, hxb⟩
      have hb3 : b.1.carrier ≠ {3} := fun h ↦
        hn_atom b.1 (Or.inr (CompleteEventSet.ext h)) a.1 (hmem_J a) hne_val.symm x
          (sup_comm a.1 b.1 ▸ hlt) ⟨sup_comm a.1 b.1 ▸ hxb, sup_comm a.1 b.1 ▸ hxa⟩
      simp [tag, ha0, hb0, ha3, hb3]
  have htag_eqv : ∀ a b, Relation.EqvGen (inPaperQL (rdp l11DSC)) a b → tag a = tag b :=
    fun _ _ hab ↦ by
      induction hab with
      | rel u v huv => exact htag_rel u v huv
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have htag_0 : ∀ a, tag a = 0 → a = j₀ := fun a ha ↦ by
    rcases hcls a with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | exact absurd ha (by decide)
  have htag_1 : ∀ a, tag a = 1 → a = j₃ := fun a ha ↦ by
    rcases hcls a with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | exact absurd ha (by decide)
  have heqv_2 : ∀ a, tag a = 2 → Relation.EqvGen (inPaperQL (rdp l11DSC)) a j₀₁ := fun a ha ↦ by
    rcases hcls a with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd ha (by decide)
    · exact absurd ha (by decide)
    · exact .refl _
    · exact .symm _ _ (.trans _ _ _ (.rel _ _ hrel1)
        (.trans _ _ _ (.rel _ _ hrel2) (.rel _ _ hrel3)))
    · exact .symm _ _ (.trans _ _ _ (.rel _ _ hrel1) (.rel _ _ hrel2))
    · exact .symm _ _ (.rel _ _ hrel1)
  let qToFin : Quotient (Relation.EqvGen.setoid (inPaperQL (rdp l11DSC))) → Fin 3 :=
    Quotient.lift tag htag_eqv
  let finToQ : Fin 3 → Quotient (Relation.EqvGen.setoid (inPaperQL (rdp l11DSC)))
    | 0 => Quotient.mk _ j₀ | 1 => Quotient.mk _ j₃ | 2 => Quotient.mk _ j₀₁
  have hbij : Function.Bijective qToFin := by
    refine ⟨?_, fun i ↦ ⟨finToQ i, ?_⟩⟩
    · intro q₁ q₂
      refine Quotient.inductionOn₂ q₁ q₂ fun a b hab ↦ ?_
      change tag a = tag b at hab
      apply Quotient.sound
      generalize hk : tag a = k
      fin_cases k
      · rw [htag_0 a hk, htag_0 b (hab.symm.trans hk)]
      · rw [htag_1 a hk, htag_1 b (hab.symm.trans hk)]
      · exact .trans _ _ _ (heqv_2 a hk) (.symm _ _ (heqv_2 b (hab.symm.trans hk)))
    · fin_cases i
      · exact (by decide : tag j₀ = 0)
      · exact (by decide : tag j₃ = 1)
      · exact (by decide : tag j₀₁ = 2)
  rw [Nat.card_congr (Equiv.ofBijective qToFin hbij), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- No `PreDSC` over the `3`-element quotient `J(L₁₁) / Q(L₁₁)` has reachable dependency poset in
bijection with `L₁₁` (`11` elements vs at most `2³ = 8` subsets). -/
theorem not_exists_preDSC_quotient_inPaperQL_l11
    (D' : PreDSC (Quotient (Relation.EqvGen.setoid
      (inPaperQL (CompleteEventSet l11DSC.toPreDSC))))) :
    IsEmpty (CompleteEventSet D' ≃ CompleteEventSet l11DSC.toPreDSC) := by
  classical
  refine ⟨fun e ↦ ?_⟩
  let Q := Quotient (Relation.EqvGen.setoid (inPaperQL (CompleteEventSet l11DSC.toPreDSC)))
  have hpos : 0 < Nat.card Q := by rw [card_quotient_inPaperQL_l11]; omega
  have _ : Finite Q := Nat.finite_of_card_ne_zero hpos.ne'
  let _ : Fintype Q := Fintype.ofFinite Q
  have hcardQ : Fintype.card Q = 3 := by
    rw [← Nat.card_eq_fintype_card, card_quotient_inPaperQL_l11]
  have hle8 : Fintype.card (CompleteEventSet D') ≤ 8 := by
    calc Fintype.card (CompleteEventSet D')
      _ ≤ Fintype.card (Finset Q) :=
          Fintype.card_le_of_injective _ (fun _ _ h ↦ CompleteEventSet.ext h)
      _ = 2 ^ Fintype.card Q := Fintype.card_finset
      _ = 8 := by rw [hcardQ]; rfl
  have heq11 : Fintype.card (CompleteEventSet D') = 11 := by
    rw [Fintype.card_congr e, card_completeEventSet_l11DSC]
  omega

end Erratum2L11

/-! ### 5. Finite Locales, Stepwise `naiveBL` Counterexamples, and the Repaired Nucleus `jBL` -/

section FiniteLocalesAndNucleus

/-- The **double basis** of `LowerSet P`: principal downsets `LowerSet.Iic p` of poset
join-irreducible elements `p : P`. -/
def doubleBasis (P : Type*) [PartialOrder P] : Set (LowerSet P) :=
  {I | ∃ p : P, PosetSupIrred p ∧ I = LowerSet.Iic p}

/-- Arbitrary joins (`sSup`) in `LowerSet P` of subsets of `doubleBasis P`. -/
def doubleBasisJoins (P : Type*) [PartialOrder P] : Set (LowerSet P) :=
  {U | ∃ S ⊆ doubleBasis P, U = sSup S}

/-- Arbitrary meets (`sInf`) in `LowerSet P` of subsets of `doubleBasisJoins P`. -/
def naiveIdempotents (P : Type*) [PartialOrder P] : Set (LowerSet P) :=
  {V | ∃ T ⊆ doubleBasisJoins P, V = sInf T}

/-- The stepwise closure operator `naiveBL P` sending `I : LowerSet P` to the infimum of all
elements of `naiveIdempotents P` above `I`. -/
noncomputable def naiveBL (P : Type*) [PartialOrder P] (I : LowerSet P) : LowerSet P :=
  sInf {V ∈ naiveIdempotents P | I ≤ V}

private lemma naiveBL_Iic_of_posetSupIrred {P : Type*} [PartialOrder P] {j : P}
    (hj : PosetSupIrred j) : naiveBL P (LowerSet.Iic j) = LowerSet.Iic j := by
  refine le_antisymm ?_ (le_sInf fun V hV ↦ hV.2)
  refine sInf_le ⟨⟨{LowerSet.Iic j}, ?_, sInf_singleton.symm⟩, le_rfl⟩
  rintro _ rfl
  exact ⟨{LowerSet.Iic j}, fun _ h ↦ h ▸ ⟨j, hj, rfl⟩, sSup_singleton.symm⟩

private lemma naiveBL_Iic_eq_top_of_forall_not_le {P : Type*} [PartialOrder P] {x : P}
    (hx : ∀ p : P, PosetSupIrred p → ¬ x ≤ p) : naiveBL P (LowerSet.Iic x) = ⊤ := by
  rw [eq_top_iff]
  refine le_sInf fun V ⟨⟨T, hT, hVT⟩, hxV⟩ ↦ ?_
  subst hVT
  have hT_empty : T = ∅ := Set.ext fun U ↦ ⟨fun hUT ↦ by
    obtain ⟨S, hS, hUS⟩ := hT hUT
    subst hUS
    obtain ⟨I, hIS, hxI⟩ := LowerSet.mem_sSup_iff.mp
      ((le_sInf_iff.mp hxV (sSup S) hUT) (LowerSet.mem_Iic_iff.mpr le_rfl))
    obtain ⟨p, hp, rfl⟩ := hS hIS
    exact hx p hp (LowerSet.mem_Iic_iff.mp hxI), fun h ↦ h.elim⟩
  rw [hT_empty, sInf_empty]

/-- On `S₇ = CompleteEventSet s7DSC.toPreDSC`, `naiveBL` fails binary meet preservation
(`naiveBL (I ⊓ J) ≠ naiveBL I ⊓ naiveBL J`), so `naiveBL` is not a nucleus. -/
theorem not_map_inf_naiveBL_s7 :
    ∃ I J : LowerSet (CompleteEventSet s7DSC.toPreDSC),
      naiveBL _ (I ⊓ J) ≠ naiveBL _ I ⊓ naiveBL _ J := by
  let S₇ := CompleteEventSet s7DSC.toPreDSC
  let xbc : S₇ := ⟨{.b, .c}, by decide⟩
  let xab : S₇ := ⟨{.a, .b}, by decide⟩
  let xb : S₇ := ⟨{.b}, by decide⟩
  have hj_ab : PosetSupIrred xab := posetSupIrred_of_witness xab xb (by decide) (by decide)
  have hj_b : PosetSupIrred xb := posetSupIrred_of_witness xb ⊥ (by decide) (by decide)
  have hbc_no : ∀ p : S₇, PosetSupIrred p → ¬ xbc ≤ p := fun p hp hle ↦
    hp ⟨fun _ hy ↦ hy.le, fun u hu ↦ by
      clear hp; revert hle hu
      change xbc ≤ p → (∀ y : S₇, y < p → y ≤ u) → p ≤ u
      revert u p; decide⟩
  have hinf : (LowerSet.Iic xbc : LowerSet S₇) ⊓ LowerSet.Iic xab = LowerSet.Iic xb := by
    ext z; change (z ≤ xbc ∧ z ≤ xab) ↔ z ≤ xb; revert z; decide
  refine ⟨LowerSet.Iic xbc, LowerSet.Iic xab, ?_⟩
  rw [hinf, naiveBL_Iic_of_posetSupIrred hj_b, naiveBL_Iic_eq_top_of_forall_not_le hbc_no,
    naiveBL_Iic_of_posetSupIrred hj_ab, top_inf_eq]
  exact fun heq ↦ absurd
    (LowerSet.mem_Iic_iff.mp (heq ▸ LowerSet.mem_Iic_iff.mpr le_rfl) : xab ≤ xb) (by decide)

/-- Even on the finite Boolean algebra `Bool × Bool × Bool`, `naiveBL` fails binary meet
preservation (`naiveBL (I ⊓ J) ≠ naiveBL I ⊓ naiveBL J`). -/
theorem not_map_inf_naiveBL_boolCube :
    ∃ I J : LowerSet (Bool × Bool × Bool),
      naiveBL _ (I ⊓ J) ≠ naiveBL _ I ⊓ naiveBL _ J := by
  let B₃ := Bool × Bool × Bool
  let x : B₃ := (true, true, false)
  let j : B₃ := (false, false, true)
  let a : B₃ := (true, false, false)
  have hj : PosetSupIrred j := posetSupIrred_iff_supIrred.mpr
    ⟨fun h ↦ by have := h (bot_le : (false, false, false) ≤ j); exact absurd this.2.2 (by decide),
     fun ⟨u₁, u₂, u₃⟩ ⟨v₁, v₂, v₃⟩ huv ↦ by
      cases u₁ <;> cases u₂ <;> cases u₃ <;> cases v₁ <;> cases v₂ <;> cases v₃ <;>
        first | exact Or.inl rfl | exact Or.inr rfl | exact absurd huv (by decide)⟩
  have ha : PosetSupIrred a := posetSupIrred_iff_supIrred.mpr
    ⟨fun h ↦ by have := h (bot_le : (false, false, false) ≤ a); exact absurd this.1 (by decide),
     fun ⟨u₁, u₂, u₃⟩ ⟨v₁, v₂, v₃⟩ huv ↦ by
      cases u₁ <;> cases u₂ <;> cases u₃ <;> cases v₁ <;> cases v₂ <;> cases v₃ <;>
        first | exact Or.inl rfl | exact Or.inr rfl | exact absurd huv (by decide)⟩
  have hx_no : ∀ p : B₃, PosetSupIrred p → ¬ x ≤ p := by
    rintro ⟨p₁, p₂, p₃⟩ hp ⟨hp₁, hp₂, _⟩
    have hsup := (posetSupIrred_iff_supIrred.mp hp).2
    have h1 : p₁ = true := eq_top_iff.mpr hp₁
    have h2 : p₂ = true := eq_top_iff.mpr hp₂
    subst h1 h2
    cases p₃
    · rcases @hsup (true, false, false) (false, true, false) rfl with h | h <;> cases h
    · rcases @hsup (true, true, false) (false, false, true) rfl with h | h <;> cases h
  refine ⟨LowerSet.Iic x, LowerSet.Iic j, fun heq ↦ ?_⟩
  have h_rhs : naiveBL B₃ (LowerSet.Iic x) ⊓ naiveBL B₃ (LowerSet.Iic j) = LowerSet.Iic j := by
    rw [naiveBL_Iic_eq_top_of_forall_not_le hx_no, naiveBL_Iic_of_posetSupIrred hj, top_inf_eq]
  have hsub : LowerSet.Iic x ⊓ LowerSet.Iic j ≤ LowerSet.Iic a := fun ⟨z₁, z₂, z₃⟩ hz ↦ by
    have hzx : (z₁, z₂, z₃) ≤ x := hz.1
    have hzj : (z₁, z₂, z₃) ≤ j := hz.2
    exact ⟨le_top, hzj.2.1, hzx.2.2⟩
  have hle_a : naiveBL B₃ (LowerSet.Iic x ⊓ LowerSet.Iic j) ≤ LowerSet.Iic a := by
    rw [← naiveBL_Iic_of_posetSupIrred ha]
    exact le_sInf fun V hV ↦ sInf_le ⟨hV.1, hsub.trans hV.2⟩
  rw [heq, h_rhs] at hle_a
  exact absurd ((LowerSet.mem_Iic_iff.mp (hle_a (LowerSet.mem_Iic_iff.mpr le_rfl))).2.2 :
    true ≤ false) (by decide)

/-- On `P = Fin 2`, the least sublocale of `LowerSet (Fin 2)` containing `doubleBasis (Fin 2)` is
`⊥` (`{⊤}` of cardinality `1`), omitting `LowerSet.Iic 0`. -/
theorem sInf_sublocale_doubleBasis_fin_two :
    sInf {S : Sublocale (LowerSet (Fin 2)) |
      doubleBasis (Fin 2) ⊆ (S : Set (LowerSet (Fin 2)))} = ⊥ ∧
      Nat.card (⊥ : Sublocale (LowerSet (Fin 2))) = 1 := by
  have hdb : doubleBasis (Fin 2) ⊆
      ((⊥ : Sublocale (LowerSet (Fin 2))) : Set (LowerSet (Fin 2))) := by
    rintro I ⟨p, hp, rfl⟩
    fin_cases p
    · exact False.elim (not_posetSupIrred_bot (hp : PosetSupIrred (⊥ : Fin 2)))
    · have htop : (LowerSet.Iic (1 : Fin 2) : LowerSet (Fin 2)) = ⊤ := by
        ext x
        simp only [SetLike.mem_coe, LowerSet.mem_Iic_iff, LowerSet.mem_top, iff_true]
        fin_cases x <;> decide
      change LowerSet.Iic (1 : Fin 2) ∈ (⊥ : Sublocale (LowerSet (Fin 2)))
      rw [htop]
      exact Sublocale.top_mem
  refine ⟨eq_bot_iff.mpr (sInf_le hdb), ?_⟩
  let _ : Unique (⊥ : Sublocale (LowerSet (Fin 2))) :=
    { default := ⟨⊤, Sublocale.top_mem⟩
      uniq := fun ⟨I, hI⟩ ↦ Subtype.ext <| by
        have hbot : (⊥ : Sublocale (LowerSet (Fin 2))) =
            (⊤ : Nucleus (LowerSet (Fin 2))).toSublocale := by
          rw [nucleusIsoSublocale.eq_toSublocale]
          exact OrderIso.map_bot nucleusIsoSublocale
        rw [hbot, Nucleus.mem_toSublocale] at hI
        obtain ⟨_, rfl⟩ := hI; rfl }
  exact Nat.card_unique

/-- **Repaired Bruns–Lakser Nucleus** `jBL P : Nucleus (LowerSet P)` on the frame of downsets of
an arbitrary poset `P`, sending `I` to `{x : P | ∀ j : P, PosetSupIrred j → j ≤ x → j ∈ I}`. -/
def jBL (P : Type*) [PartialOrder P] : Nucleus (LowerSet P) where
  toFun I :=
    ⟨{x : P | ∀ j : P, PosetSupIrred j → j ≤ x → j ∈ I},
     fun _ _ hba ha j hj hjb ↦ ha j hj (hjb.trans hba)⟩
  map_inf' I J := by
    ext x
    exact ⟨fun h ↦ ⟨fun j hj hjx ↦ (h j hj hjx).1, fun j hj hjx ↦ (h j hj hjx).2⟩,
      fun ⟨hI, hJ⟩ j hj hjx ↦ ⟨hI j hj hjx, hJ j hj hjx⟩⟩
  idempotent' _ _ hx j hj hjx := hx j hj hjx j hj le_rfl
  le_apply' I _ hx _ _ hjx := I.lower hjx hx

@[simp, grind =]
lemma mem_jBL_iff {P : Type*} [PartialOrder P] {I : LowerSet P} {x : P} :
    x ∈ jBL P I ↔ ∀ j : P, PosetSupIrred j → j ≤ x → j ∈ I := Iff.rfl

/-- For any finite poset `P`, `jBL P` fixes every principal downset `LowerSet.Iic p`. -/
@[simp]
theorem jBL_Iic {P : Type*} [PartialOrder P] [Finite P] (p : P) :
    jBL P (LowerSet.Iic p) = LowerSet.Iic p := by
  ext x
  simp only [SetLike.mem_coe, mem_jBL_iff, LowerSet.mem_Iic_iff]
  exact le_iff_forall_posetSupIrred.symm

/-- Canonical order isomorphism `Set.range (jBL P) ≃o LowerSet {p : P // PosetSupIrred p}` for any
poset `P`. -/
def jBLRangeOrderIso (P : Type*) [PartialOrder P] :
    Set.range (jBL P) ≃o LowerSet {p : P // PosetSupIrred p} where
  toFun I := ⟨{j | j.1 ∈ I.1}, fun _ _ hba ha ↦ I.1.lower hba ha⟩
  invFun K :=
    ⟨⟨{x : P | ∀ j : {p : P // PosetSupIrred p}, j.1 ≤ x → j ∈ K},
      fun _ _ hba ha j hjb ↦ ha j (hjb.trans hba)⟩,
     Nucleus.mem_range.mpr <| by
      ext x
      exact ⟨fun hx j hjx ↦ hx j.1 j.2 hjx ⟨j.1, j.2⟩ le_rfl,
        fun hx j hj hjx k hkj ↦ hx k (hkj.trans hjx)⟩⟩
  left_inv I := by
    apply Subtype.ext; ext x
    have hI : jBL P I.1 = I.1 := Nucleus.mem_range.mp I.2
    change (∀ j : {p : P // PosetSupIrred p}, j.1 ≤ x → j.1 ∈ I.1) ↔ x ∈ I.1
    conv_rhs => rw [← hI]
    exact ⟨fun h j hj hjx ↦ h ⟨j, hj⟩ hjx, fun h j hjx ↦ h j.1 j.2 hjx⟩
  right_inv K := by
    ext j; exact ⟨fun h ↦ h j le_rfl, fun hj k hkj ↦ K.lower hkj hj⟩
  map_rel_iff' {I₁ I₂} := by
    refine ⟨fun h x hx ↦ ?_, fun h j hj ↦ h hj⟩
    have h₂ : jBL P I₂.1 = I₂.1 := Nucleus.mem_range.mp I₂.2
    change x ∈ I₂.1
    rw [← h₂, mem_jBL_iff]
    exact fun j hj hjx ↦ @h ⟨j, hj⟩ (I₁.1.lower hjx hx)

/-- For any finite meet-semilattice `P`, the locale `Set.range (jBL P)` presented by `jBL P` is
order-isomorphic to the Bruns–Lakser completion `DAIdeal P`. -/
noncomputable def jBLRangeOrderIsoDAIdeal (P : Type*) [SemilatticeInf P] [Finite P] :
    Set.range (jBL P) ≃o DAIdeal P :=
  (jBLRangeOrderIso P).trans (DAIdeal.daIdealOrderIsoLowerSetPosetSupIrred P).symm

/-- On `P = Fin 2`, `Set.range (jBL (Fin 2))` has cardinality `2` (contrasting with cardinality `1`
when omitting `LowerSet.Iic 0`). -/
theorem card_range_jBL_fin_two : Nat.card (Set.range (jBL (Fin 2))) = 2 := by
  rw [Nat.card_congr (jBLRangeOrderIsoDAIdeal (Fin 2)).toEquiv,
    Nat.card_congr (DAIdeal.bl_finite_distrib_idempotent (Fin 2)).toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma lowerSet_mem_himp_iff {P : Type*} [PartialOrder P] {I J : LowerSet P} {x : P} :
    x ∈ I ⇨ J ↔ ∀ y : P, y ≤ x → y ∈ I → y ∈ J := by
  have hIic : x ∈ I ⇨ J ↔ LowerSet.Iic x ≤ I ⇨ J :=
    ⟨fun hx y hyx ↦ (I ⇨ J).lower hyx hx, fun h ↦ h (LowerSet.mem_Iic_iff.mpr le_rfl)⟩
  rw [hIic, le_himp_iff]
  exact ⟨fun h y hyx hyI ↦ h ⟨hyx, hyI⟩, fun h y ⟨hyx, hyI⟩ ↦ h y hyx hyI⟩

/-- Every nucleus `n` on `LowerSet P` fixing all principal downsets `LowerSet.Iic p` satisfies
`n ≤ jBL P`. -/
theorem le_jBL_of_forall_Iic {P : Type*} [PartialOrder P] (n : Nucleus (LowerSet P))
    (hn : ∀ p : P, n (LowerSet.Iic p) = LowerSet.Iic p) :
    n ≤ jBL P := by
  intro I x hx j hj hjx
  by_contra hjI
  have hnot_lub : ¬ IsLUB {y : P | y < j} j := hj
  obtain ⟨w, hw_ub, hnjw⟩ : ∃ w : P, (∀ y : P, y < j → y ≤ w) ∧ ¬ j ≤ w := by
    by_contra! hall; exact hnot_lub ⟨fun _ hy ↦ hy.le, fun w hw ↦ hall w hw⟩
  have hI_le : I ≤ LowerSet.Iic j ⇨ LowerSet.Iic w := fun z hz ↦
    lowerSet_mem_himp_iff.mpr fun y hyz hyj ↦ by
      rw [LowerSet.mem_Iic_iff] at hyj ⊢
      rcases lt_or_eq_of_le hyj with hlt | rfl
      · exact hw_ub y hlt
      · exact False.elim (hjI (I.lower hyz hz))
  have hn_himp : n (LowerSet.Iic j ⇨ LowerSet.Iic w) = LowerSet.Iic j ⇨ LowerSet.Iic w := by
    simpa only [hn w] using n.map_himp_apply (LowerSet.Iic j) (LowerSet.Iic w)
  have hx_himp : x ∈ LowerSet.Iic j ⇨ LowerSet.Iic w := hn_himp ▸ n.monotone hI_le hx
  exact hnjw (LowerSet.mem_Iic_iff.mp
    ((lowerSet_mem_himp_iff.mp hx_himp) j hjx (LowerSet.mem_Iic_iff.mpr le_rfl)))

/-- **Greatest-Nucleus Optimality**: for any finite poset `P`, `jBL P` is the greatest nucleus on
`LowerSet P` fixing every principal downset `LowerSet.Iic p`. -/
theorem jBL_greatest_fixing_Iic (P : Type*) [PartialOrder P] [Finite P] :
    IsGreatest {n : Nucleus (LowerSet P) | ∀ p : P, n (LowerSet.Iic p) = LowerSet.Iic p}
      (jBL P) :=
  ⟨jBL_Iic, fun n hn ↦ le_jBL_of_forall_Iic n hn⟩

/-- **Least-Sublocale Optimality**: for any finite poset `P`, `(jBL P).toSublocale` is the least
sublocale of `LowerSet P` containing `Set.range (LowerSet.Iic : P → LowerSet P)`. -/
theorem toSublocale_jBL_least (P : Type*) [PartialOrder P] [Finite P] :
    IsLeast {S : Sublocale (LowerSet P) |
      Set.range (LowerSet.Iic : P → LowerSet P) ⊆ (S : Set (LowerSet P))}
      (jBL P).toSublocale := by
  refine ⟨fun _ ⟨p, hp⟩ ↦ hp ▸ Nucleus.mem_toSublocale.mpr ⟨LowerSet.Iic p, jBL_Iic p⟩,
    fun S hS ↦ ?_⟩
  have hn : ∀ p : P, S.toNucleus (LowerSet.Iic p) = LowerSet.Iic p := fun p ↦
    Nucleus.mem_range.mp (S.range_toNucleus ▸ hS ⟨p, rfl⟩)
  have hid : S.toNucleus.toSublocale = S := by
    rw [nucleusIsoSublocale.eq_toSublocale, nucleusIsoSublocale.symm_eq_toNucleus]
    exact OrderIso.apply_symm_apply nucleusIsoSublocale S
  exact hid ▸ Nucleus.toSublocale_le_toSublocale.mpr (le_jBL_of_forall_Iic S.toNucleus hn)

/-- Infimum characterization of `(jBL P).toSublocale` as the intersection (`sInf`) of all
sublocales containing `Set.range LowerSet.Iic`. -/
theorem sInf_sublocale_range_Iic_eq_jBL (P : Type*) [PartialOrder P] [Finite P] :
    sInf {S : Sublocale (LowerSet P) |
      Set.range (LowerSet.Iic : P → LowerSet P) ⊆ (S : Set (LowerSet P))} =
      (jBL P).toSublocale :=
  le_antisymm (sInf_le (toSublocale_jBL_least P).1)
    (le_sInf fun _ hS ↦ (toSublocale_jBL_least P).2 hS)

end FiniteLocalesAndNucleus

/-! ### 6. Equivalence Between Normalized DSCs and Finite Bruns–Lakser Posites -/

section BLPositeEquivalence

private lemma posetSupIrred_map_orderIso {P₁ P₂ : Type*} [PartialOrder P₁] [PartialOrder P₂]
    (f : P₁ ≃o P₂) {a : P₁} (ha : PosetSupIrred a) : PosetSupIrred (f a) :=
  fun hlub ↦ ha ⟨fun _ hy ↦ hy.le, fun u hu ↦ f.le_iff_le.mp <| hlub.2 fun z hz ↦ by
    have hsz : f.symm z < a := by
      simpa only [f.symm_apply_apply] using f.symm.lt_iff_lt.mpr hz
    exact f.symm_apply_le.mp (hu hsz)⟩

private lemma posetSupIrred_orderIso_iff {P₁ P₂ : Type*} [PartialOrder P₁] [PartialOrder P₂]
    (e : P₁ ≃o P₂) {x : P₁} : PosetSupIrred (e x) ↔ PosetSupIrred x :=
  ⟨fun h ↦ by simpa only [e.symm_apply_apply] using posetSupIrred_map_orderIso e.symm h,
    posetSupIrred_map_orderIso e⟩

private lemma orderIso_covBy_iff {P₁ P₂ : Type*} [PartialOrder P₁] [PartialOrder P₂]
    (f : P₁ ≃o P₂) {x y : P₁} : f x ⋖ f y ↔ x ⋖ y := by
  refine ⟨fun h ↦ ⟨f.lt_iff_lt.mp h.lt, fun z hxz hzy ↦
    h.2 (f.lt_iff_lt.mpr hxz) (f.lt_iff_lt.mpr hzy)⟩,
    fun h ↦ ⟨f.lt_iff_lt.mpr h.lt, fun z hxz hzy ↦ ?_⟩⟩
  have h1 : x < f.symm z := by simpa only [f.symm_apply_apply] using f.symm.lt_iff_lt.mpr hxz
  have h2 : f.symm z < y := by simpa only [f.symm_apply_apply] using f.symm.lt_iff_lt.mpr hzy
  exact h.2 h1 h2

/-- Naturality of `jBL` with respect to order isomorphisms: `lowerSetOrderIsoOfOrderIso e`
intertwines `jBL P₁` and `jBL P₂`. -/
theorem lowerSetOrderIso_jBL {P₁ P₂ : Type*} [PartialOrder P₁] [PartialOrder P₂]
    (e : P₁ ≃o P₂) (I : LowerSet P₁) :
    lowerSetOrderIsoOfOrderIso e (jBL P₁ I) = jBL P₂ (lowerSetOrderIsoOfOrderIso e I) := by
  ext y
  change e.symm y ∈ jBL P₁ I ↔ y ∈ jBL P₂ (lowerSetOrderIsoOfOrderIso e I)
  simp only [mem_jBL_iff]
  refine ⟨fun h j₂ hj₂ hj₂y ↦ h (e.symm j₂) ((posetSupIrred_orderIso_iff e.symm).mpr hj₂)
    (e.symm.monotone hj₂y), fun h j₁ hj₁ hj₁x ↦ ?_⟩
  have hmem : e j₁ ∈ lowerSetOrderIsoOfOrderIso e I :=
    h (e j₁) ((posetSupIrred_orderIso_iff e).mpr hj₁) (e.le_symm_apply.mp hj₁x)
  change e.symm (e j₁) ∈ I at hmem
  simpa using hmem

/-- A finite **Bruns–Lakser posite** generated by an upper semimodular `M₃`-free lattice `Carrier`,
canonically presenting the downset frame `LowerSet Carrier` equipped with `jBL Carrier`. -/
structure BLPosite.{u} where
  /-- Underlying finite bounded-below upper semimodular lattice. -/
  Carrier : Type u
  /-- Lattice structure on `Carrier`. -/
  [instLattice : Lattice Carrier]
  /-- Least element `⊥` of `Carrier`. -/
  [instOrderBot : OrderBot Carrier]
  /-- Finiteness of `Carrier`. -/
  [instFinite : Finite Carrier]
  /-- Upper semimodularity of `Carrier`. -/
  [instUpperModular : IsUpperModularLattice Carrier]
  /-- Absence of `DiamondM3` sublattices in `Carrier`. -/
  isEmpty_diamondM3 : ∀ K : Sublattice Carrier, IsEmpty (K ≃o DiamondM3)

/-- Canonical `Lattice` instance on the carrier of a `BLPosite`. -/
instance BLPosite.instLatticeCarrier (P : BLPosite) : Lattice P.Carrier := P.instLattice

/-- Canonical `OrderBot` instance on the carrier of a `BLPosite`. -/
instance BLPosite.instOrderBotCarrier (P : BLPosite) : OrderBot P.Carrier := P.instOrderBot

/-- Canonical `Finite` instance on the carrier of a `BLPosite`. -/
instance BLPosite.instFiniteCarrier (P : BLPosite) : Finite P.Carrier := P.instFinite

/-- Canonical `IsUpperModularLattice` instance on the carrier of a `BLPosite`. -/
instance BLPosite.instUpperModularCarrier (P : BLPosite) : IsUpperModularLattice P.Carrier :=
  P.instUpperModular

/-- Canonical Bruns–Lakser nucleus `jBL P.Carrier` on the downset frame `LowerSet P.Carrier`. -/
def BLPosite.nucleus (P : BLPosite) : Nucleus (LowerSet P.Carrier) :=
  jBL P.Carrier

/-- Map sending any DSC `D` to its induced Bruns–Lakser posite `(CompleteEventSet D.toPreDSC, jBL)`.
-/
noncomputable def DSC.toBLPosite {E : Type*} [Fintype E] [DecidableEq E] (D : DSC E) :
    BLPosite where
  Carrier := CompleteEventSet D.toPreDSC
  isEmpty_diamondM3 := isEmpty_sublattice_orderIso_diamondM3 D

/-- Map sending any Bruns–Lakser posite `P` to its normalized underlying dependency structure
`uds P.Carrier`. -/
noncomputable def BLPosite.toDSC (P : BLPosite) : DSC (UdsEvent P.Carrier) :=
  uds P.Carrier

/-- `P.toDSC` is always normalized. -/
theorem BLPosite.isNormalized_toDSC (P : BLPosite) : P.toDSC.IsNormalized :=
  uds_isNormalized P.Carrier

/-- Isomorphism of Bruns–Lakser posites: an order isomorphism `equiv : P₁.Carrier ≃o P₂.Carrier`
(which automatically induces a `jBL`-preserving frame isomorphism between `LowerSet P₁.Carrier` and
`LowerSet P₂.Carrier` via `lowerSetOrderIso_jBL`). -/
structure BLPosite.Iso (P₁ P₂ : BLPosite) where
  /-- Underlying lattice order isomorphism. -/
  equiv : P₁.Carrier ≃o P₂.Carrier

/-- Induced frame isomorphism `LowerSet P₁.Carrier ≃o LowerSet P₂.Carrier` of a `BLPosite.Iso`. -/
def BLPosite.Iso.lowerSetOrderIso {P₁ P₂ : BLPosite} (φ : BLPosite.Iso P₁ P₂) :
    LowerSet P₁.Carrier ≃o LowerSet P₂.Carrier :=
  lowerSetOrderIsoOfOrderIso φ.equiv

/-- Every `BLPosite.Iso` strictly intertwines the Bruns–Lakser nuclei `P₁.nucleus` and
`P₂.nucleus`. -/
theorem BLPosite.Iso.map_nucleus {P₁ P₂ : BLPosite} (φ : BLPosite.Iso P₁ P₂)
    (I : LowerSet P₁.Carrier) :
    φ.lowerSetOrderIso (P₁.nucleus I) = P₂.nucleus (φ.lowerSetOrderIso I) :=
  lowerSetOrderIso_jBL φ.equiv I

/-- Functoriality of `DSC.toBLPosite` on DSC isomorphisms. -/
noncomputable def DSC.Iso.toBLPositeIso {E₁ E₂ : Type*} [Fintype E₁] [DecidableEq E₁]
    [Fintype E₂] [DecidableEq E₂] {D₁ : DSC E₁} {D₂ : DSC E₂} (φ : DSC.Iso D₁ D₂) :
    BLPosite.Iso D₁.toBLPosite D₂.toBLPosite :=
  ⟨φ.completeEventSetOrderIso⟩

/-- Functoriality of `BLPosite.toDSC` on Bruns–Lakser posite isomorphisms. -/
noncomputable def BLPosite.Iso.toDSCIso {P₁ P₂ : BLPosite} (φ : BLPosite.Iso P₁ P₂) :
    DSC.Iso P₁.toDSC P₂.toDSC where
  equiv := φ.equiv.infIrredCongr.toEquiv
  deps_equiv m Y := by
    let ψ := φ.equiv.infIrredCongr.toEquiv
    have hmap : ∀ x : P₁.Carrier, (udsCarrier x).map ψ.toEmbedding = udsCarrier (φ.equiv x) := by
      intro x; ext n; obtain ⟨k, rfl⟩ := ψ.surjective n
      rw [Finset.mem_map_equiv, Equiv.symm_apply_apply, mem_udsCarrier_iff, mem_udsCarrier_iff]
      change ¬ x ≤ k.1 ↔ ¬ φ.equiv x ≤ φ.equiv k.1
      rw [φ.equiv.le_iff_le]
    have hen : ∀ x : P₁.Carrier, udsEnables (ψ m) (φ.equiv x) ↔ udsEnables m x := by
      intro x; rw [udsEnables_iff, udsEnables_iff]
      refine ⟨fun ⟨y₂, hcov₂, hx₂, hy₂⟩ ↦ ⟨φ.equiv.symm y₂, ?_, φ.equiv.le_iff_le.mp hx₂, ?_⟩,
        fun ⟨y₁, hcov₁, hx₁, hy₁⟩ ↦ ⟨φ.equiv y₁, (orderIso_covBy_iff φ.equiv).mpr hcov₁,
          φ.equiv.le_iff_le.mpr hx₁, fun h ↦ hy₁ (φ.equiv.le_iff_le.mp h)⟩⟩
      · exact (orderIso_covBy_iff φ.equiv).mp (by simpa only [φ.equiv.apply_symm_apply] using hcov₂)
      · change ¬ y₂ ≤ φ.equiv m.1 at hy₂
        exact fun h ↦ hy₂ (by simpa only [φ.equiv.apply_symm_apply] using φ.equiv.le_iff_le.mpr h)
    have hmin : ∀ x : P₁.Carrier, Minimal (udsEnables (ψ m)) (φ.equiv x) ↔
        Minimal (udsEnables m) x := by
      intro x; simp only [minimal_iff, hen]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun z hz hzx ↦ φ.equiv.injective
          (h2 ((hen z).mpr hz) (φ.equiv.monotone hzx))⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun z hz hzx ↦ ?_⟩⟩
      have heq := h2 ((hen (φ.equiv.symm z)).mp (by simpa only [φ.equiv.apply_symm_apply] using hz))
        (φ.equiv.symm_apply_le.mpr hzx)
      exact (congrArg φ.equiv heq).trans (φ.equiv.apply_symm_apply z)
    change Y ∈ (uds P₂.Carrier).deps (ψ m) ↔
      ∃ X ∈ (uds P₁.Carrier).deps m, X.map ψ.toEmbedding = Y
    rw [mem_uds_deps_iff]
    refine ⟨fun ⟨x₂, hx₂, hYx₂⟩ ↦ ?_, fun ⟨X, hX, hXY⟩ ↦ ?_⟩
    · subst hYx₂
      refine ⟨udsCarrier (φ.equiv.symm x₂), mem_uds_deps_iff.mpr ⟨φ.equiv.symm x₂,
        (hmin (φ.equiv.symm x₂)).mp (by simpa only [φ.equiv.apply_symm_apply] using hx₂), rfl⟩, ?_⟩
      simpa only [φ.equiv.apply_symm_apply] using hmap (φ.equiv.symm x₂)
    · subst hXY
      obtain ⟨x₁, hx₁, rfl⟩ := mem_uds_deps_iff.mp hX
      exact ⟨φ.equiv x₁, (hmin x₁).mpr hx₁, hmap x₁⟩

/-- **Posite-to-DSC Roundtrip**: every finite Bruns–Lakser posite `P` is canonically isomorphic to
`P.toDSC.toBLPosite` (equipped with `UdsEvent` `Fintype` and `DecidableEq` instances). -/
noncomputable def blPositeToDSCToBLPositeIso (P : BLPosite) :
    let _ : Fintype (UdsEvent P.Carrier) := Fintype.ofFinite (UdsEvent P.Carrier)
    let _ : DecidableEq (UdsEvent P.Carrier) := Classical.decEq (UdsEvent P.Carrier)
    BLPosite.Iso P P.toDSC.toBLPosite := by
  classical
  let _ : Fintype (UdsEvent P.Carrier) := Fintype.ofFinite (UdsEvent P.Carrier)
  exact ⟨rdpUdsOrderIso P.Carrier P.isEmpty_diamondM3⟩

/-- **DSC-to-Posite Roundtrip**: every normalized DSC `D` is canonically isomorphic up to event
renaming to `D.toBLPosite.toDSC`. -/
noncomputable def dscToBLPositeToDSCIso {E : Type*} [Fintype E] [DecidableEq E]
    (D : DSC E) (hD : D.IsNormalized) :
    DSC.Iso D D.toBLPosite.toDSC :=
  udsRdpIso D hD

end BLPositeEquivalence

end Papers.arxiv_2004_05688
