module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julio César Hernández Arzusa,
   "Pseudocompact and precompact subsemigroups of topological groups", arXiv:2012.10570v1,
   https://arxiv.org/abs/2012.10570 (2020-12-18).
   Original paper copyright (c) 2020 Julio César Hernández Arzusa, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2012_10570.PseudocompactSubsemigroups

import Mathlib.Analysis.Real.Cardinality
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Instances.ZMod

/-!
# Intended-Domain Witnesses and Proof-Step Counterexamples

This module provides:
1. Joint non-vacuity witnesses showing that the hypotheses of the main theorems of
   `arXiv:2012.10570v1` are jointly satisfiable on genuine, non-degenerate topological groups and
   subsemigroups (infinite, non-abelian, non-metrizable, and non-compact examples, as well as
   non-group open-shift continuous-division semigroups).
2. Compiling counterexamples on genuine $T_2$ topological groups for the two proof-step notes in
   `main.tex` (`arXiv:2012.10570v1`, lines 112 and 154).

## Main declarations

- `Papers.«arxiv-2012.10570».witness_main_theorems_nonabelian_nonmetrizable`:
  non-degenerate joint witness on
  `Multiplicative UnitAddCircle × Equiv.Perm (Fin 3) × (ℝ → Multiplicative (ZMod 2))` for
  Lemma 2.2, Theorem 2.5, Proposition 2.6, Theorem 2.7, Theorem 2.10, and Corollary 2.11.
- `Papers.«arxiv-2012.10570».witness_noncompact_locally_compact_cor_1010`:
  non-compact locally compact witness on `Multiplicative ℤ × Multiplicative UnitAddCircle` for
  Corollary 2.8.
- `Papers.«arxiv-2012.10570».witness_rothman_embedding_positive_reals` and
  `Papers.«arxiv-2012.10570».witness_cor_132_unitAddCircle`:
  witnesses for Rothman's embedding (on the non-group semigroup $(\mathbb{R}_{>1}, +)$) and its
  pseudocompact group consequence (on `Multiplicative UnitAddCircle`).
- `Papers.«arxiv-2012.10570».erratum_line_112_quotient_not_second_countable`:
  counterexample to the proof-step claim on line 112 of `main.tex` that $G/N$ has a countable
  base.
- `Papers.«arxiv-2012.10570».erratum_line_154_intersection_not_normal_in_G`:
  counterexample to the proof-step claim on line 154 of `main.tex` that
  $H = \bigcap_{s \in \overline{S}} s K s^{-1}$ is normal in $G$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2012.10570v1`), lines 112 and
154, and `README.md#formalization-notes`.

## Formalization notes

Documents and disproves the two non-fatal proof-step claims on lines 112 and 154 of
`main.tex` (`arXiv:2012.10570v1`).
-/

@[expose] public section

open Filter Set Topology TopologicalSpace
open scoped Pointwise

namespace Papers.arxiv_2012_10570

section NonVacuityWitnesses

/-- Non-degenerate joint witness on a compact, non-abelian, non-metrizable $T_2$ topological group
`G = Multiplicative UnitAddCircle × Equiv.Perm (Fin 3) × (ℝ → Multiplicative (ZMod 2))` (with
discrete topology on `Equiv.Perm (Fin 3)`) with a proper infinite open clopen submonoid `S`
containing a proper uncountable normal admissible subgroup `N`. -/
theorem witness_main_theorems_nonabelian_nonmetrizable :
    let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
    let G := Multiplicative UnitAddCircle × Equiv.Perm (Fin 3) × (ℝ → Multiplicative (ZMod 2))
    ∃ (S : Submonoid G) (N : Subgroup G),
      (S : Set G) ≠ Set.univ ∧ (N : Set G) ≠ {1} ∧ (N : Set G) ⊂ (S : Set G) ∧
      IsOpen (S : Set G) ∧ IsPseudocompact (S : Set G) ∧
      IsPrecompactSet (S : Set G) ∧
      N.Normal ∧ IsAdmissibleSubgroup N ∧
      (∃ H : Subgroup G, (H : Set G) = S) ∧ HasSuslinProperty (S : Set G) := by
  let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  have _ : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  have _ : IsTopologicalGroup (Equiv.Perm (Fin 3)) :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  let G := Multiplicative UnitAddCircle × Equiv.Perm (Fin 3) × (ℝ → Multiplicative (ZMod 2))
  let S : Submonoid G :=
    { carrier := { g : G | g.2.1 = 1 }
      one_mem' := rfl
      mul_mem' := fun {a b} ha hb ↦ by
        change a.2.1 * b.2.1 = 1
        rw [show a.2.1 = 1 from ha, show b.2.1 = 1 from hb, mul_one] }
  let N : Subgroup G :=
    { carrier := { g : G | g.1 = 1 ∧ g.2.1 = 1 }
      one_mem' := ⟨rfl, rfl⟩
      mul_mem' := fun {a b} ha hb ↦
        ⟨by change a.1 * b.1 = 1; rw [show a.1 = 1 from ha.1, show b.1 = 1 from hb.1, mul_one],
         by
           change a.2.1 * b.2.1 = 1
           rw [show a.2.1 = 1 from ha.2, show b.2.1 = 1 from hb.2, mul_one]⟩
      inv_mem' := fun {a} ha ↦
        ⟨by change a.1⁻¹ = 1; rw [show a.1 = 1 from ha.1, inv_one],
         by change a.2.1⁻¹ = 1; rw [show a.2.1 = 1 from ha.2, inv_one]⟩ }
  have hS_ne_univ : (S : Set G) ≠ Set.univ := by
    intro heq
    have hmem : (1, Equiv.swap (0 : Fin 3) 1, 1) ∈ (S : Set G) := heq.symm ▸ mem_univ _
    have hswap : Equiv.swap (0 : Fin 3) 1 = 1 := hmem
    have : (1 : Fin 3) = 0 := by simpa using congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) hswap
    exact absurd this (by decide)
  have hN_ne_one : (N : Set G) ≠ {1} := by
    intro heq
    let f : ℝ → Multiplicative (ZMod 2) := fun _ ↦ Multiplicative.ofAdd 1
    have hmem : (1, 1, f) ∈ (N : Set G) := ⟨rfl, rfl⟩
    rw [heq, mem_singleton_iff] at hmem
    have hf0 : f 0 = 1 := congrArg (fun g : G ↦ g.2.2 0) hmem
    have : (1 : ZMod 2) = 0 := hf0
    exact absurd this (by decide)
  have hNS_ssub : (N : Set G) ⊂ (S : Set G) := by
    refine ⟨fun g hg ↦ hg.2, fun hsub ↦ ?_⟩
    let z : UnitAddCircle := ((1 / 2 : ℝ) : UnitAddCircle)
    have hz0 : z ≠ 0 := by
      intro hz
      have hmem : (1 / 2 : ℝ) ∈ AddSubgroup.zmultiples (1 : ℝ) :=
        (QuotientAddGroup.eq_zero_iff _).mp hz
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
      have hm_eq : (m : ℝ) = 1 / 2 := by simpa using hm
      have hle : |(m : ℝ)| < 1 := by rw [hm_eq]; norm_num
      have hm0 : m = 0 := by
        by_contra hne0
        have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne0
        linarith
      subst hm0
      norm_num at hm_eq
    have hmemS : (Multiplicative.ofAdd z, 1, 1) ∈ (S : Set G) := rfl
    have hmemN : (Multiplicative.ofAdd z, 1, 1) ∈ (N : Set G) := hsub hmemS
    exact hz0 hmemN.1
  have hS_open : IsOpen (S : Set G) :=
    (isOpen_discrete {(1 : Equiv.Perm (Fin 3))}).preimage (continuous_fst.comp continuous_snd)
  have hS_closed : IsClosed (S : Set G) :=
    (isClosed_singleton (x := (1 : Equiv.Perm (Fin 3)))).preimage
      (continuous_fst.comp continuous_snd)
  have hS_comp : IsCompact (S : Set G) := hS_closed.isCompact
  have : CompactSpace (S : Set G) := isCompact_iff_compactSpace.mp hS_comp
  have : IsPseudocompact (S : Set G) := inferInstance
  have hS_pre : IsPrecompactSet (S : Set G) :=
    lemma_810_isPrecompactSet_of_isOpen_isPseudocompact_submonoid S hS_open
  have hN_norm : N.Normal := ⟨fun n hn g ↦
    ⟨by change g.1 * n.1 * g.1⁻¹ = 1; rw [show n.1 = 1 from hn.1, mul_one, mul_inv_cancel],
     by change g.2.1 * n.2.1 * g.2.1⁻¹ = 1; rw [show n.2.1 = 1 from hn.2, mul_one, mul_inv_cancel]⟩⟩
  let U : ℕ → Set G := fun n ↦
    { g : G | dist (Multiplicative.toAdd g.1) (0 : UnitAddCircle) < (1 / 2 : ℝ) ^ (n + 1) ∧
      g.2.1 = 1 }
  have hN_adm : IsAdmissibleSubgroup N := by
    refine isAdmissibleSubgroup_iff.mpr ⟨U, fun n ↦ ⟨?_, ?_, ?_⟩, ?_⟩
    · have hU_open : IsOpen (U n) := by
        have h1 : IsOpen ((fun g : G ↦ Multiplicative.toAdd g.1) ⁻¹'
            Metric.ball (0 : UnitAddCircle) ((1 / 2 : ℝ) ^ (n + 1))) :=
          Metric.isOpen_ball.preimage (continuous_toAdd.comp continuous_fst)
        have h2 : IsOpen ((fun g : G ↦ g.2.1) ⁻¹' {(1 : Equiv.Perm (Fin 3))}) :=
          (isOpen_discrete _).preimage (continuous_fst.comp continuous_snd)
        exact h1.inter h2
      exact hU_open.mem_nhds ⟨by simp, rfl⟩
    · ext g
      simp only [U, Set.mem_inv, Set.mem_ofPred_eq, dist_zero_right]
      rw [Prod.fst_inv, Prod.snd_inv, Prod.fst_inv, toAdd_inv, norm_neg, inv_eq_one]
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      refine ⟨?_, by change a.2.1 * b.2.1 = 1; rw [ha.2, hb.2, mul_one]⟩
      change dist (Multiplicative.toAdd (a.1 * b.1)) (0 : UnitAddCircle) < (1 / 2 : ℝ) ^ (n + 1)
      rw [toAdd_mul, dist_zero_right]
      have htri : ‖Multiplicative.toAdd a.1 + Multiplicative.toAdd b.1‖ ≤
          ‖Multiplicative.toAdd a.1‖ + ‖Multiplicative.toAdd b.1‖ := norm_add_le _ _
      have ha' : ‖Multiplicative.toAdd a.1‖ < (1 / 2 : ℝ) ^ (n + 2) := by
        simpa [dist_zero_right] using ha.1
      have hb' : ‖Multiplicative.toAdd b.1‖ < (1 / 2 : ℝ) ^ (n + 2) := by
        simpa [dist_zero_right] using hb.1
      have hpow : (1 / 2 : ℝ) ^ (n + 2) + (1 / 2 : ℝ) ^ (n + 2) = (1 / 2 : ℝ) ^ (n + 1) := by
        ring
      linarith
    · ext g
      simp only [N, Subgroup.coe_set_mk, Submonoid.coe_set_mk, Set.mem_ofPred_eq, mem_iInter, U]
      constructor
      · rintro ⟨hg1, hg2⟩ n
        refine ⟨?_, hg2⟩
        have hg1' : Multiplicative.toAdd g.1 = 0 := hg1
        simp [hg1']
      · intro h
        refine ⟨?_, (h 0).2⟩
        have hdist0 : dist (Multiplicative.toAdd g.1) (0 : UnitAddCircle) = 0 := by
          apply le_antisymm _ dist_nonneg
          by_contra hpos
          push Not at hpos
          obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
          have hle := (h n).1
          have : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ n :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
          linarith
        exact dist_eq_zero.mp hdist0
  have hH_sub := theorem_2810_isSubgroup_of_isPrecompactSet_isPseudocompact_admissible_normal
    S.toSubsemigroup ⟨1, S.one_mem⟩ hS_pre ⟨N, hN_norm, hN_adm, hNS_ssub.le⟩
  have hSuslin := cor_1212_hasSuslinProperty_of_isOpen_isPseudocompact_submonoid S hS_open
  exact ⟨S, N, hS_ne_univ, hN_ne_one, hNS_ssub, hS_open, inferInstance, hS_pre, hN_norm, hN_adm,
    hH_sub, hSuslin⟩

/-- Non-compact locally compact witness on
`G = Multiplicative ℤ × Multiplicative UnitAddCircle` with the non-trivial open pseudocompact
submonoid `S = {1} × Multiplicative UnitAddCircle`. -/
theorem witness_noncompact_locally_compact_cor_1010 :
    let G := Multiplicative ℤ × Multiplicative UnitAddCircle
    ∃ S : Submonoid G,
      ¬ CompactSpace G ∧ (S : Set G) ≠ {1} ∧ IsOpen (S : Set G) ∧
      IsPseudocompact (S : Set G) ∧
      (∃ H : Subgroup G, (H : Set G) = S) ∧ IsCompact (S : Set G) := by
  intro G
  let S : Submonoid G :=
    { carrier := { g : G | g.1 = 1 }
      one_mem' := rfl
      mul_mem' := fun {a b} ha hb ↦ by
        change a.1 * b.1 = 1
        rw [show a.1 = 1 from ha, show b.1 = 1 from hb, mul_one] }
  have hG_nc : ¬ CompactSpace G := by
    intro hc
    have hc1 : CompactSpace (Multiplicative ℤ) :=
      isCompact_univ_iff.mp (by
        have himg : Prod.fst '' (Set.univ : Set G) = Set.univ := by
          rw [Set.image_univ]
          exact Prod.fst_surjective.range_eq
        rw [← himg]
        exact isCompact_univ.image continuous_fst)
    have hfin : Finite (Multiplicative ℤ) :=
      Set.finite_univ_iff.mp isCompact_univ.finite_of_discrete
    exact (not_finite_iff_infinite.mpr (inferInstance : Infinite (Multiplicative ℤ))) hfin
  have hS_ne_one : (S : Set G) ≠ {1} := by
    intro heq
    let z : UnitAddCircle := ((1 / 2 : ℝ) : UnitAddCircle)
    have hz0 : z ≠ 0 := by
      intro hz
      have hmem : (1 / 2 : ℝ) ∈ AddSubgroup.zmultiples (1 : ℝ) :=
        (QuotientAddGroup.eq_zero_iff _).mp hz
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
      have hm_eq : (m : ℝ) = 1 / 2 := by simpa using hm
      have hle : |(m : ℝ)| < 1 := by rw [hm_eq]; norm_num
      have hm0 : m = 0 := by
        by_contra hne0
        have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne0
        linarith
      subst hm0
      norm_num at hm_eq
    have hmem : ((1 : Multiplicative ℤ), Multiplicative.ofAdd z) ∈ (S : Set G) := rfl
    rw [heq, mem_singleton_iff] at hmem
    exact hz0 (congrArg Prod.snd hmem)
  have hS_open : IsOpen (S : Set G) :=
    (isOpen_discrete {(1 : Multiplicative ℤ)}).preimage continuous_fst
  let eS : (S : Set G) ≃ₜ Multiplicative UnitAddCircle :=
    { toFun := fun g ↦ g.1.2
      invFun := fun z ↦ ⟨(1, z), rfl⟩
      left_inv := fun g ↦ Subtype.ext (Prod.ext g.2.symm rfl)
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_snd.comp continuous_subtype_val
      continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _ }
  have hS_ps : IsPseudocompact (S : Set G) :=
    (Homeomorph.isPseudocompact_iff eS).mpr inferInstance
  obtain ⟨hgrp, hcomp⟩ :=
    coro_1010_isCompact_subgroup_of_locallyCompact_isOpen_isPseudocompact_submonoid S hS_open
  exact ⟨S, hG_nc, hS_ne_one, hS_open, hS_ps, hgrp, hcomp⟩

/-- Witness for Rothman's embedding theorem on the genuine non-group commutative cancellative
topological semigroup $(\mathbb{R}_{>1}, +)$: it satisfies open shifts and continuous division
(and is not a group), so it embeds as an open subsemigroup of a $T_2$ commutative topological
group. -/
theorem witness_rothman_embedding_positive_reals :
    ∃ (S : Type) (_ : CommSemigroup S) (_ : IsCancelMul S) (_ : TopologicalSpace S)
      (_ : ContinuousMul S) (_ : T2Space S) (_ : Nonempty S),
      HasOpenShifts S ∧
      HasContinuousDivision S ∧
      (¬ ∃ one : S, ∀ x : S, one * x = x) ∧
      ∃ (G : Type) (_ : CommGroup G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
        (_ : T2Space G) (ι : S → G),
        IsEmbedding ι ∧ IsOpen (Set.range ι) ∧ ∀ x y : S, ι (x * y) = ι x * ι y := by
  let cS : CommSemigroup { x : ℝ // 1 < x } :=
    { mul := fun x y ↦ ⟨x.1 + y.1, by linarith [x.2, y.2]⟩
      mul_assoc := fun x y z ↦ Subtype.ext (add_assoc x.1 y.1 z.1)
      mul_comm := fun x y ↦ Subtype.ext (add_comm x.1 y.1) }
  let _ := cS
  let _ : TopologicalSpace { x : ℝ // 1 < x } := inferInstance
  have _ : T2Space { x : ℝ // 1 < x } := inferInstance
  have _ : Nonempty { x : ℝ // 1 < x } := ⟨⟨2, by norm_num⟩⟩
  let _ : IsCancelMul { x : ℝ // 1 < x } :=
    { mul_left_cancel := fun a b c h ↦
        Subtype.ext (add_left_cancel (show a.1 + b.1 = a.1 + c.1 from congrArg Subtype.val h))
      mul_right_cancel := fun a b c h ↦
        Subtype.ext (add_right_cancel (show b.1 + a.1 = c.1 + a.1 from congrArg Subtype.val h)) }
  let _ : ContinuousMul { x : ℝ // 1 < x } :=
    ⟨((continuous_subtype_val.comp continuous_fst).add
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  have hshift_left :
      ∀ a : { x : ℝ // 1 < x }, IsOpenMap (fun x : { x : ℝ // 1 < x } ↦ a * x) := by
    intro a U hUo
    obtain ⟨O, hOo, hOU⟩ := isOpen_induced_iff.mp hUo
    have himg : (fun x : { x : ℝ // 1 < x } ↦ a * x) '' U =
        Subtype.val ⁻¹' (((fun r : ℝ ↦ a.1 + r) '' O) ∩ Set.Ioi (a.1 + 1)) := by
      ext y
      simp only [mem_image]
      constructor
      · rintro ⟨x, hxU, rfl⟩
        have hxO : x.1 ∈ O := (Set.ext_iff.mp hOU x).mpr hxU
        refine ⟨⟨x.1, hxO, rfl⟩, ?_⟩
        change a.1 + 1 < a.1 + x.1
        linarith [x.2]
      · rintro ⟨⟨r, hrO, hre⟩, hlt⟩
        have hlt' : a.1 + 1 < y.1 := hlt
        have hre' : a.1 + r = y.1 := hre
        have hr_gt : 1 < r := by linarith
        have hrU : (⟨r, hr_gt⟩ : { x : ℝ // 1 < x }) ∈ U :=
          (Set.ext_iff.mp hOU ⟨r, hr_gt⟩).mp hrO
        exact ⟨⟨r, hr_gt⟩, hrU, Subtype.ext hre'⟩
    rw [himg]
    exact (((Homeomorph.addLeft a.1).isOpenMap O hOo).inter isOpen_Ioi).preimage
      continuous_subtype_val
  have hopen : HasOpenShifts { x : ℝ // 1 < x } :=
    ⟨hshift_left, fun a U hUo ↦ by
      have heq : (fun x : { x : ℝ // 1 < x } ↦ x * a) = fun x ↦ a * x :=
        funext fun x ↦ mul_comm x a
      rw [heq]
      exact hshift_left a U hUo⟩
  have hdiv : HasContinuousDivision { x : ℝ // 1 < x } := by
    intro x y V hVo hyV
    obtain ⟨O, hOo, hOV⟩ := isOpen_induced_iff.mp hVo
    have hyO : y.1 ∈ O := (Set.ext_iff.mp hOV y).mpr hyV
    obtain ⟨δ, hδpos, hδball⟩ := Metric.isOpen_iff.mp hOo y.1 hyO
    let ε : ℝ := min δ (y.1 - 1)
    have hεpos : 0 < ε := lt_min hδpos (by linarith [y.2])
    let U : Set { x : ℝ // 1 < x } := { u | |u.1 - x.1| < ε / 2 }
    let W : Set { x : ℝ // 1 < x } := { w | |w.1 - (x.1 + y.1)| < ε / 2 }
    have hUo : IsOpen U :=
      (isOpen_Iio.preimage ((continuous_subtype_val.sub continuous_const).abs))
    have hWo : IsOpen W :=
      (isOpen_Iio.preimage ((continuous_subtype_val.sub continuous_const).abs))
    have hxU : x ∈ U := by change |x.1 - x.1| < ε / 2; simpa using half_pos hεpos
    have hxyW : x * y ∈ W := by
      change |(x.1 + y.1) - (x.1 + y.1)| < ε / 2
      simpa using half_pos hεpos
    have hyxW : y * x ∈ W := by
      change |(y.1 + x.1) - (x.1 + y.1)| < ε / 2
      simpa [add_comm] using half_pos hεpos
    have hsubL : ∀ u ∈ U, W ⊆ u • V := fun u hu w hw ↦ by
      have hwu_gt : 1 < w.1 - u.1 := by
        have h1 : |u.1 - x.1| < ε / 2 := hu
        have h2 : |w.1 - (x.1 + y.1)| < ε / 2 := hw
        have hle : ε ≤ y.1 - 1 := min_le_right _ _
        linarith [(abs_lt.mp h1).2, (abs_lt.mp h2).1]
      have hwu_ball : w.1 - u.1 ∈ Metric.ball y.1 δ := by
        have h1 : |u.1 - x.1| < ε / 2 := hu
        have h2 : |w.1 - (x.1 + y.1)| < ε / 2 := hw
        have hle : ε ≤ δ := min_le_left _ _
        rw [Metric.mem_ball, Real.dist_eq]
        calc |(w.1 - u.1) - y.1|
            = |(w.1 - (x.1 + y.1)) - (u.1 - x.1)| := by ring_nf
          _ ≤ |w.1 - (x.1 + y.1)| + |u.1 - x.1| := abs_sub _ _
          _ < ε / 2 + ε / 2 := add_lt_add h2 h1
          _ = ε := add_halves ε
          _ ≤ δ := hle
      have hwu_V : (⟨w.1 - u.1, hwu_gt⟩ : { x : ℝ // 1 < x }) ∈ V := by
        rw [← hOV]
        exact hδball hwu_ball
      refine ⟨⟨w.1 - u.1, hwu_gt⟩, hwu_V, Subtype.ext ?_⟩
      change u.1 + (w.1 - u.1) = w.1
      ring
    have hsubR : ∀ u ∈ U, W ⊆ (· * u) '' V := fun u hu w hw ↦ by
      obtain ⟨v, hv, huv⟩ := hsubL u hu hw
      exact ⟨v, hv, by simpa [mul_comm] using huv⟩
    exact ⟨⟨U, W, hUo, hxU, hWo, hxyW, hsubL⟩, ⟨U, W, hUo, hxU, hWo, hyxW, hsubR⟩⟩
  have hno_one : ¬ ∃ one : { x : ℝ // 1 < x }, ∀ x : { x : ℝ // 1 < x }, one * x = x := by
    rintro ⟨one, hone⟩
    have heq : one.1 + (2 : ℝ) = 2 := congrArg Subtype.val (hone ⟨2, by norm_num⟩)
    linarith [one.2]
  exact ⟨{ x : ℝ // 1 < x }, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hopen, hdiv, hno_one,
    rothman_embedding_of_comm_cancellative { x : ℝ // 1 < x } hopen hdiv⟩

/-- Joint non-vacuity witness for the pseudocompact Rothman consequence on
`Multiplicative UnitAddCircle` (an infinite compact connected commutative $T_2$ group). -/
theorem witness_cor_132_unitAddCircle :
    HasOpenShifts (Multiplicative UnitAddCircle) ∧
    HasContinuousDivision (Multiplicative UnitAddCircle) ∧
    ∃ (one : Multiplicative UnitAddCircle)
      (inv : Multiplicative UnitAddCircle → Multiplicative UnitAddCircle),
      (∀ x, one * x = x) ∧ (∀ x, x * one = x) ∧
      (∀ x, inv x * x = one) ∧ (∀ x, x * inv x = one) ∧ Continuous inv := by
  have hopen : HasOpenShifts (Multiplicative UnitAddCircle) :=
    ⟨fun a _ hU ↦ (Homeomorph.mulLeft a).isOpenMap _ hU,
     fun a _ hU ↦ (Homeomorph.mulRight a).isOpenMap _ hU⟩
  have hdiv : HasContinuousDivision (Multiplicative UnitAddCircle) := by
    intro x y V hVo hyV
    have hmulL : (fun p : Multiplicative UnitAddCircle × Multiplicative UnitAddCircle ↦
        p.1⁻¹ * p.2) ⁻¹' V ∈ 𝓝 (x, x * y) :=
      (continuous_fst.inv.mul continuous_snd).continuousAt.preimage_mem_nhds
        (by simpa using hVo.mem_nhds hyV)
    rcases mem_nhds_prod_iff.mp hmulL with ⟨U₁, hU₁, W₁, hW₁, hUW₁⟩
    obtain ⟨U₀, hU₀U₁, hU₀o, hxU₀⟩ := mem_nhds_iff.mp hU₁
    obtain ⟨W₀, hW₀W₁, hW₀o, hxyW₀⟩ := mem_nhds_iff.mp hW₁
    have hsubL : ∀ u ∈ U₀, W₀ ⊆ u • V := fun u hu w hw ↦ by
      have hmem : u⁻¹ * w ∈ V := hUW₁ (Set.mk_mem_prod (hU₀U₁ hu) (hW₀W₁ hw))
      exact ⟨u⁻¹ * w, hmem, by simp⟩
    have hsubR : ∀ u ∈ U₀, W₀ ⊆ (· * u) '' V := fun u hu w hw ↦ by
      obtain ⟨v, hv, huv⟩ := hsubL u hu hw
      exact ⟨v, hv, by simpa [mul_comm] using huv⟩
    exact ⟨⟨U₀, W₀, hU₀o, hxU₀, hW₀o, hxyW₀, hsubL⟩,
      ⟨U₀, W₀, hU₀o, hxU₀, hW₀o, by simpa [mul_comm] using hxyW₀, hsubR⟩⟩
  exact ⟨hopen, hdiv,
    cor_132_isGroup_of_comm_cancellative_isPseudocompact (Multiplicative UnitAddCircle) hopen hdiv⟩

end NonVacuityWitnesses

section ErrataCounterexamples

/-- Counterexample to the proof-step claim on line 112 of the source paper that $G/N$ has a
countable base whenever $N$ is an admissible normal subgroup of $G$ contained in a precompact
pseudocompact subsemigroup $S \subseteq G$. Taking $G = \mathrm{Multiplicative}\,\mathbb{R}$
with the discrete topology and $S = N = \{1\}$ satisfies all hypotheses, yet
$G/N \cong \mathrm{Multiplicative}\,\mathbb{R}$ is uncountable and discrete, hence fails
`SecondCountableTopology`. -/
theorem erratum_line_112_quotient_not_second_countable :
    ∃ (G : Type) (_ : Group G) (tG : TopologicalSpace G) (_ : @IsTopologicalGroup G tG _)
      (_ : @T2Space G tG) (S : Subsemigroup G) (N : Subgroup G),
      (S : Set G).Nonempty ∧
      @IsPrecompactSet G _ tG S ∧
      @IsPseudocompact (S : Set G) (@instTopologicalSpaceSubtype G (fun x ↦ x ∈ (S : Set G)) tG) ∧
      N.Normal ∧ @IsAdmissibleSubgroup G _ tG N ∧ (N : Set G) ⊆ S ∧
      ¬ @SecondCountableTopology (G ⧸ N) (@QuotientGroup.instTopologicalSpace G tG _ N) := by
  let tG : TopologicalSpace (Multiplicative ℝ) := ⊥
  have hdisc : @DiscreteTopology (Multiplicative ℝ) tG := ⟨rfl⟩
  have hgrp : @IsTopologicalGroup (Multiplicative ℝ) tG _ :=
    let _ : TopologicalSpace (Multiplicative ℝ) := tG
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  have ht2 : @T2Space (Multiplicative ℝ) tG :=
    let _ : TopologicalSpace (Multiplicative ℝ) := tG
    inferInstance
  let S : Subsemigroup (Multiplicative ℝ) :=
    { carrier := {(1 : Multiplicative ℝ)}
      mul_mem' := fun {a b} ha hb ↦ by
        rw [mem_singleton_iff.mp ha, mem_singleton_iff.mp hb, mul_one]
        exact mem_singleton _ }
  let N : Subgroup (Multiplicative ℝ) := ⊥
  have hS_ne : (S : Set (Multiplicative ℝ)).Nonempty := ⟨1, mem_singleton _⟩
  have hS_pre : @IsPrecompactSet (Multiplicative ℝ) _ tG S :=
    let _ : TopologicalSpace (Multiplicative ℝ) := tG
    IsCompact.isPrecompactSet isCompact_singleton
  have hS_ps : @IsPseudocompact (S : Set (Multiplicative ℝ))
      (@instTopologicalSpaceSubtype (Multiplicative ℝ)
        (fun x ↦ x ∈ (S : Set (Multiplicative ℝ))) tG) := by
    let _ : TopologicalSpace (Multiplicative ℝ) := tG
    have : CompactSpace (S : Set (Multiplicative ℝ)) :=
      isCompact_iff_compactSpace.mp isCompact_singleton
    exact inferInstance
  have hN_norm : N.Normal := inferInstance
  have hN_adm : @IsAdmissibleSubgroup (Multiplicative ℝ) _ tG N := by
    let _ : TopologicalSpace (Multiplicative ℝ) := tG
    refine isAdmissibleSubgroup_iff.mpr
      ⟨fun _ ↦ {(1 : Multiplicative ℝ)}, fun _ ↦ ⟨?_, ?_, ?_⟩, ?_⟩
    · exact (isOpen_discrete _).mem_nhds (mem_singleton _)
    · ext x; simp
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      have ha1 : a = 1 := ha
      have hb1 : b = 1 := hb
      simp [ha1, hb1]
    · ext x; simp [N]
  have hNS : (N : Set (Multiplicative ℝ)) ⊆ S := by
    intro x hx
    change x = 1 at hx
    exact hx ▸ mem_singleton _
  have hnot_sc : ¬ @SecondCountableTopology (Multiplicative ℝ ⧸ N)
      (@QuotientGroup.instTopologicalSpace (Multiplicative ℝ) tG _ N) := by
    intro hsc
    let _ : TopologicalSpace (Multiplicative ℝ) := tG
    let _ : SecondCountableTopology (Multiplicative ℝ ⧸ N) := hsc
    have hN_open : IsOpen (N : Set (Multiplicative ℝ)) := isOpen_discrete _
    have hQ_disc : DiscreteTopology (Multiplicative ℝ ⧸ N) := by
      rw [discreteTopology_iff_isOpen_singleton]
      intro q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
      have himg : QuotientGroup.mk' N '' ((Homeomorph.mulLeft x) '' (N : Set (Multiplicative ℝ))) =
          {QuotientGroup.mk' N x} := by
        ext y
        simp only [mem_image, Homeomorph.coe_mulLeft, SetLike.mem_coe, mem_singleton_iff]
        constructor
        · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
          change QuotientGroup.mk (x * h) = QuotientGroup.mk x
          rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff h).mpr hh, mul_one]
        · rintro rfl
          exact ⟨x * 1, ⟨1, N.one_mem, rfl⟩, by simp⟩
      rw [← himg]
      exact QuotientGroup.isOpenQuotientMap_mk.isOpenMap _
        ((Homeomorph.mulLeft x).isOpenMap _ hN_open)
    have _ : SeparableSpace (Multiplicative ℝ ⧸ N) := inferInstance
    obtain ⟨D, hDc, hDd⟩ := exists_countable_dense (Multiplicative ℝ ⧸ N)
    have hD_univ : D = Set.univ := (isClosed_discrete D).closure_eq.symm.trans hDd.closure_eq
    have hQ_cnt : Countable (Multiplicative ℝ ⧸ N) := by
      rw [← Set.countable_univ_iff, ← hD_univ]
      exact hDc
    have hbij :
        Function.Bijective (QuotientGroup.mk' N : Multiplicative ℝ → Multiplicative ℝ ⧸ N) :=
      ⟨fun a b hab ↦ by
        have hker : a * b⁻¹ ∈ N := (QuotientGroup.eq_one_iff _).mp (by
          change QuotientGroup.mk (a * b⁻¹) = 1
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
          have hab' : QuotientGroup.mk a = QuotientGroup.mk b := hab
          rw [hab', mul_inv_cancel])
        have h1 : a * b⁻¹ = 1 := hker
        exact eq_of_mul_inv_eq_one h1, QuotientGroup.mk'_surjective N⟩
    have hR_cnt : Countable (Multiplicative ℝ) :=
      Function.Injective.countable hbij.1
    exact Cardinal.not_countable_real (Set.countable_univ_iff.mpr hR_cnt)
  exact ⟨Multiplicative ℝ, inferInstance, tG, hgrp, ht2, S, N, hS_ne, hS_pre, hS_ps,
    hN_norm, hN_adm, hNS, hnot_sc⟩

/-- Counterexample to the proof-step claim on line 154 of the source paper that
$H = \bigcap_{s \in \overline{S}} s K s^{-1}$ (where $K = S \cap S^{-1}$) is a normal subgroup
of $G$. Taking $G = S_3 = \mathrm{Equiv.Perm}\,(\mathrm{Fin}\, 3)$ with the discrete topology and
$S = \{1, (0\;1)\}$ satisfies every hypothesis of the theorem, and $H = S$, yet $H$ is not
normal in $G$ (conjugating $(0\;1)$ by $(1\;2)$ yields $(0\;2) \notin S$). -/
theorem erratum_line_154_intersection_not_normal_in_G :
    let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
    let G := Equiv.Perm (Fin 3)
    ∃ (S : Subsemigroup G) (H : Subgroup G),
      (S : Set G).Nonempty ∧ IsOpen (S : Set G) ∧
      IsPrecompactSet (S : Set G) ∧
      (H : Set G) =
        { x : G | ∀ s ∈ closure (S : Set G), s⁻¹ * x * s ∈ (S : Set G) ∩ (S : Set G)⁻¹ } ∧
      ¬ H.Normal := by
  let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  have _ : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  have _ : IsTopologicalGroup (Equiv.Perm (Fin 3)) :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  let G := Equiv.Perm (Fin 3)
  let σ : G := Equiv.swap 0 1
  let τ : G := Equiv.swap 1 2
  let S : Subsemigroup G :=
    { carrier := {1, σ}
      mul_mem' := by
        intro a b ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact Or.inl (one_mul 1)
        · exact Or.inr (one_mul σ)
        · exact Or.inr (mul_one σ)
        · exact Or.inl (Equiv.swap_mul_self 0 1) }
  have hS_ne : (S : Set G).Nonempty := ⟨1, Or.inl rfl⟩
  have hS_open : IsOpen (S : Set G) := isOpen_discrete _
  have hS_pre : IsPrecompactSet (S : Set G) :=
    (IsCompact.isPrecompactSet isCompact_univ).mono (Set.subset_univ _)
  have hS_closed : IsClosed (S : Set G) := isClosed_discrete _
  have hcl : closure (S : Set G) = S := hS_closed.closure_eq
  have hS_inv : (S : Set G)⁻¹ = S := by
    ext x
    simp only [Set.mem_inv, SetLike.mem_coe, S, Subsemigroup.mem_mk, mem_insert_iff,
      mem_singleton_iff]
    constructor
    · rintro (hx | hx)
      · exact Or.inl (by simpa using hx)
      · right
        have hx' : x⁻¹ = σ := hx
        rw [← inv_inv x, hx', Equiv.swap_inv]
    · rintro (rfl | rfl)
      · exact Or.inl inv_one
      · exact Or.inr (Equiv.swap_inv 0 1)
  let H : Subgroup G :=
    { carrier := {1, σ}
      one_mem' := Or.inl rfl
      mul_mem' := S.mul_mem'
      inv_mem' := fun {x} hx ↦ by
        change x⁻¹ ∈ (S : Set G)
        rw [← hS_inv, Set.mem_inv, inv_inv]
        exact hx }
  have hH_eq : (H : Set G) =
      { x : G | ∀ s ∈ closure (S : Set G), s⁻¹ * x * s ∈ (S : Set G) ∩ (S : Set G)⁻¹ } := by
    rw [hcl, hS_inv, inter_self]
    ext x
    simp only [SetLike.mem_coe, H, Subgroup.mem_mk, Set.mem_ofPred_eq, S]
    constructor
    · rintro (rfl | rfl) s hs
      · simp
      · rcases hs with rfl | rfl
        · simp
        · right
          decide
    · intro hx
      have hx1 := hx 1 (Or.inl rfl)
      simp only [inv_one, one_mul, mul_one] at hx1
      exact hx1
  have hnot_norm : ¬ H.Normal := by
    intro hnorm
    have hconj : τ * σ * τ⁻¹ ∈ H := hnorm.conj_mem σ (Or.inr rfl) τ
    have hne1 : τ * σ * τ⁻¹ ≠ (1 : G) := by decide
    have hneσ : τ * σ * τ⁻¹ ≠ σ := by decide
    rcases hconj with h1 | hσ
    · exact hne1 h1
    · exact hneσ hσ
  exact ⟨S, H, hS_ne, hS_open, hS_pre, hH_eq, hnot_norm⟩

end ErrataCounterexamples

end Papers.arxiv_2012_10570
