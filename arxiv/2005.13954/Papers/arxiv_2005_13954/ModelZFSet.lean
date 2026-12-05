module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ciarán Dunne, J. B. Wells, Fairouz
   Kamareddine, "Adding an Abstraction Barrier to ZF Set Theory", arXiv:2005.13954,
   https://arxiv.org/abs/2005.13954. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.SetTheory.ZFC.Basic
public import Papers.arxiv_2005_13954.Interpretation

/-!
# Concrete `ZFSet` Model, Satisfiability, and Abstraction-Barrier Witnesses

This module instantiates the general first-order development of `Papers.arxiv_2005_13954` on
Mathlib's canonical cumulative hierarchy `ZFSet.{u}`, proving `ZFSet.{u} ⊨ ZF` and deducing
unconditional satisfiability of both `ZF` and `ZFP` together with concrete intended-domain
non-vacuity and abstraction-barrier witnesses inside `zfpInterpretation.Model ZFSet.{0}`.

## Main definitions

* `instZFStructureZFSet`: The canonical `L_ZF`-structure on `ZFSet.{u}` interpreting `∈` as
  `ZFSet` membership.

## Main results

* `zfset_models_zf`: `ZFSet.{u} ⊨ ZF` for every universe level `u`.
* `model_zfp_zfSet`: `zfpInterpretation.Model ZFSet.{u} ⊨ ZFP` for every universe level `u`.
* `zf_isSatisfiable`, `zfp_isSatisfiable`: Unconditional first-order satisfiability of `ZF` and
  `ZFP`.
* `zfp_concrete_abstraction_barrier_witness`: Joint non-degenerate intended-domain witness inside
  `zfpInterpretation.Model ZFSet.{0}` exhibiting distinct sets, pairs, mixed sets containing pairs,
  and mixed pairs containing sets, while ruling out Kuratowski's accidental membership
  `{∅} ∈ (∅, ∅)` and accidental equality `{(∅, ∅)} = ({∅}, {∅})`.
* `zfSet_kuratowski_leakage_witness`: Contrasting concrete instantiation of Kuratowski's accidental
  membership and equality in `ZFSet.{0} ⊨ ZF`.
-/

public section

namespace Papers.arxiv_2005_13954

universe u

open FirstOrder Language

/-! ### Canonical `L_ZF`-Structure on Mathlib's `ZFSet` -/

/-- Canonical `L_ZF`-structure on Mathlib's `ZFSet.{u}`, interpreting the single binary relation
symbol `∈` as `ZFSet` membership. -/
instance instZFStructureZFSet : L_ZF.Structure ZFSet.{u} where
  funMap f := Empty.elim f
  RelMap {n} r v :=
    match n, r with
    | 2, () => v 0 ∈ v 1
    | 0, r => Empty.elim r
    | 1, r => Empty.elim r
    | _ + 3, r => Empty.elim r

@[simp]
theorem zfMem_zfSet_iff (a b : ZFSet.{u}) : zfMem a b ↔ a ∈ b :=
  Iff.rfl

@[simp]
theorem zfSubset_zfSet_iff (a b : ZFSet.{u}) : zfSubset a b ↔ a ⊆ b :=
  ZFSet.subset_def.symm

/-- Mathlib's `ZFSet.{u}` satisfies all axioms of `ZF` (Definition 2.1, including the 2-parameter
Replacement schema) at every universe level `u`. -/
theorem zfset_models_zf : ZFSet.{u} ⊨ ZF := by
  refine ⟨fun ψ hψ ↦ ?_⟩
  rcases hψ with hbase | ⟨φ, rfl⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hbase
    rcases hbase with rfl | rfl | rfl | rfl | rfl
    · -- Extensionality
      rw [models_elimSentence, models_zfExtensionality]
      intro x y h
      exact ZFSet.ext h
    · -- Union
      rw [models_elimSentence, models_zfUnion]
      intro x
      exact ⟨ZFSet.sUnion x, fun a ↦ ZFSet.mem_sUnion⟩
    · -- Power Set
      rw [models_elimSentence, models_zfPowerSet]
      intro x
      refine ⟨x.powerset, fun z ↦ ?_⟩
      simp [ZFSet.mem_powerset]
    · -- Infinity
      rw [models_elimSentence, models_zfInfinity]
      refine ⟨ZFSet.omega, ⟨∅, ZFSet.omega_zero, fun b ↦ ZFSet.notMem_empty b⟩, fun x hx ↦ ?_⟩
      refine ⟨insert x x, ZFSet.omega_succ hx, fun c ↦ ?_⟩
      simp [ZFSet.mem_insert_iff, or_comm]
    · -- Foundation
      rw [models_elimSentence, models_zfFoundation]
      intro x
      have hemp : evalTerm (zfEmptyTerm (n := 1)) ![x] = some (∅ : ZFSet.{u}) :=
        evalTerm_zfEmptyTerm_eq_some ![x] ZFSet.notMem_empty (fun y hy ↦ (ZFSet.eq_empty y).2 hy)
      rw [hemp]
      by_cases hx : x = ∅
      · exact Or.inl hx
      · obtain ⟨y, hyx, hdisj⟩ := ZFSet.regularity x hx
        refine Or.inr ⟨y, hyx, ?_⟩
        rintro ⟨b, hbx, hby⟩
        exact ZFSet.notMem_empty b (hdisj ▸ ZFSet.mem_inter.2 ⟨hbx, hby⟩)
  · -- 2-parameter Replacement schema
    rw [models_elimSentence, models_zfReplacement]
    intro c₁ c₂ x hfun
    classical
    let g : ZFSet.{u} → ZFSet.{u} := fun a ↦
      if h : ∃ b : ZFSet.{u}, φ.Realize ![a, b, c₁, c₂] then h.choose else ∅
    have : ZFSet.Definable₁ g := Classical.allZFSetDefinable (n := 1) (fun s ↦ g (s 0))
    refine ⟨ZFSet.image g x, fun b ↦ ?_⟩
    rw [zfMem_zfSet_iff, ZFSet.mem_image]
    constructor
    · rintro ⟨a, hax, rfl⟩
      obtain ⟨b₀, hb₀, huniq⟩ := hfun a hax
      have hex : ∃ b' : ZFSet.{u}, φ.Realize ![a, b', c₁, c₂] := ⟨b₀, hb₀⟩
      have hga : g a = hex.choose := by simp [g, hex]
      exact ⟨a, hax, hga.symm ▸ hex.choose_spec⟩
    · rintro ⟨a, hax, hab⟩
      obtain ⟨b₀, hb₀, huniq⟩ := hfun a hax
      have hex : ∃ b' : ZFSet.{u}, φ.Realize ![a, b', c₁, c₂] := ⟨b₀, hb₀⟩
      have hga : g a = hex.choose := by simp [g, hex]
      have heq : hex.choose = b := (huniq _ hex.choose_spec).trans (huniq b hab).symm
      exact ⟨a, hax, hga.trans heq⟩

instance instZFSetModelsZF : ZFSet.{u} ⊨ ZF :=
  zfset_models_zf

/-- The interpreted `L_ZFP`-structure `zfpInterpretation.Model ZFSet.{u}` is a concrete model of
`ZFP` at every universe level `u`. -/
theorem model_zfp_zfSet :
    @Theory.Model L_ZFP (zfpInterpretation.Model ZFSet.{u}) _ ZFP :=
  model_zfp_of_model_zf (M := ZFSet.{u})

instance instModelZFPZFSet : zfpInterpretation.Model ZFSet.{u} ⊨ ZFP :=
  model_zfp_zfSet

/-- `ZF` is satisfiable (witnessed by `ZFSet.{0}`). -/
theorem zf_isSatisfiable : ZF.IsSatisfiable :=
  Theory.Model.isSatisfiable ZFSet.{0}

/-- `ZFP` is satisfiable, obtained via Theorem 4.10 (`zfp_isSatisfiable_of_zf_isSatisfiable`)
from `zf_isSatisfiable`. -/
theorem zfp_isSatisfiable : ZFP.IsSatisfiable :=
  zfp_isSatisfiable_of_zf_isSatisfiable zf_isSatisfiable

/-! ### Intended-Domain Non-Vacuity & Abstraction-Barrier Contrast Witnesses -/

/-- Joint non-degenerate intended-domain witness inside `zfpInterpretation.Model ZFSet.{0} ⊨ ZFP`:
exhibits concrete distinct ZFP sets (`wZero = ∅`, `wOne = {∅}`, `wMixedSet = {(∅, ∅)}`) and ZFP
ordered pairs (`wPair00 = (∅, ∅)`, `wPair11 = ({∅}, {∅})`, `wMixedPair = ({∅}, ∅)`), confirming:
1. sets may contain pairs (`(∅, ∅) ∈ {(∅, ∅)}`) and pairs may contain sets (`{∅} π₁ ({∅}, ∅)`),
2. sets and pairs are strictly separated (`{(∅, ∅)} ≠ ({∅}, {∅})`),
3. pairs have no members (`{∅} ∉ (∅, ∅)`), and
4. ordered pairs distinguish their coordinates (`(∅, ∅) ≠ ({∅}, ∅)`). -/
theorem zfp_concrete_abstraction_barrier_witness :
    let N := zfpInterpretation.Model ZFSet.{0}
    (N ⊨ ZFP) ∧
    ∃ wZero wOne wPair00 wPair11 wMixedSet wMixedPair : N,
      zfpIsSet wZero ∧
      zfpIsSet wOne ∧
      zfpIsSet wMixedSet ∧
      zfpIsPair wPair00 ∧
      zfpIsPair wPair11 ∧
      zfpIsPair wMixedPair ∧
      (∀ a : N, ¬ zfpMem a wZero) ∧
      zfpMem wZero wOne ∧
      zfpMem wPair00 wMixedSet ∧
      zfpProj1 wOne wMixedPair ∧
      zfpProj2 wZero wMixedPair ∧
      wZero ≠ wOne ∧
      wMixedSet ≠ wPair11 ∧
      ¬ zfpMem wOne wPair00 ∧
      wPair00 ≠ wMixedPair := by
  let N := zfpInterpretation.Model ZFSet.{0}
  refine ⟨instModelZFPZFSet, ?_⟩
  let wZero : N := zfpEmpty N
  have hwZero_set : zfpIsSet wZero := zfpIsSet_zfpEmpty
  have hwZero_emp : ∀ a : N, ¬ zfpMem a wZero := not_zfpMem_zfpEmpty
  obtain ⟨wOne, hwOne_set, hwOne_mem⟩ := zfp_set_pair wZero wZero
  let wPair00 : N := zfpPair wZero wZero
  let wPair11 : N := zfpPair wOne wOne
  obtain ⟨wMixedSet, hwMixedSet_set, hwMixedSet_mem⟩ := zfp_set_pair wPair00 wPair00
  let wMixedPair : N := zfpPair wOne wZero
  have h0_mem_1 : zfpMem wZero wOne := (hwOne_mem wZero).2 (Or.inl rfl)
  have h0_ne_1 : wZero ≠ wOne := fun h ↦ hwZero_emp wZero (h ▸ h0_mem_1)
  refine ⟨wZero, wOne, wPair00, wPair11, wMixedSet, wMixedPair,
    hwZero_set, hwOne_set, hwMixedSet_set,
    zfpIsPair_zfpPair wZero wZero, zfpIsPair_zfpPair wOne wOne, zfpIsPair_zfpPair wOne wZero,
    hwZero_emp, h0_mem_1, (hwMixedSet_mem wPair00).2 (Or.inl rfl),
    zfpProj1_zfpPair wOne wZero, zfpProj2_zfpPair wOne wZero,
    h0_ne_1,
    zfp_set_ne_pair hwMixedSet_set,
    not_zfpMem_zfpPair wOne wZero wZero,
    fun h ↦ h0_ne_1 (zfpPair_inj.1 h).1⟩

/-- Contrasting concrete witness in `ZFSet.{0} ⊨ ZF` (Section 2.3, L450–455): under Kuratowski's
encoding `⟨a, b⟩ = {{a}, {a, b}}`, accidental membership `{0} ∈ ⟨0, 0⟩` and accidental equality
`{⟨0, 0⟩} = ⟨1, 1⟩` both hold, illustrating the representation leakage removed by `ZFP`. -/
theorem zfSet_kuratowski_leakage_witness :
    (ZFSet.{0} ⊨ ZF) ∧
    (∃ z0 z1 : ZFSet.{0},
      z0 = zfEmpty ZFSet.{0} ∧
      z1 = zfSingleton z0 ∧
      z0 ≠ z1 ∧
      zfMem (zfSingleton z0) (zfKPair z0 z0) ∧
      zfSingleton (zfKPair z0 z0) = zfKPair z1 z1) := by
  refine ⟨instZFSetModelsZF, zfEmpty ZFSet.{0}, zfSingleton (zfEmpty ZFSet.{0}), rfl, rfl, ?_,
    zfKPair_accidental_mem (zfEmpty ZFSet.{0}) (zfEmpty ZFSet.{0}),
    zfKPair_accidental_eq (zfEmpty ZFSet.{0})⟩
  intro h
  have hmem : zfMem (zfEmpty ZFSet.{0}) (zfSingleton (zfEmpty ZFSet.{0})) :=
    zfMem_zfSingleton.2 rfl
  rw [← h] at hmem
  exact not_zfMem_zfEmpty (zfEmpty ZFSet.{0}) hmem

end Papers.arxiv_2005_13954

end
