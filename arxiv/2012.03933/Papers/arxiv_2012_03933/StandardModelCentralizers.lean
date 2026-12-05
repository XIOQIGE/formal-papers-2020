module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Nasmith, "An Exceptional
   Combinatorial Sequence and Standard Model Particles", arXiv:2012.03933,
   https://arxiv.org/abs/2012.03933. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03933.Sl5StandardModelGrading
public import Papers.arxiv_2012_03933.StandardModelOperators

import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E7.Datum

/-!
# Standard Model Isomorphism and Centralizers inside `e₇`

Formalizes the Lie algebra isomorphisms for `g_SM` and its centralizers from Section 6 of
Benjamin Nasmith's *An Exceptional Combinatorial Sequence and Standard Model Particles*
(`arXiv:2012.03933`):

* `smInE7_equiv : smInE7 ≃ₗ⁅ℂ⁆ ℂ × sl (Fin 2) ℂ × sl (Fin 3) ℂ`;
* `centralizer_smInE7_equiv : lieCentralizer ℂ (smInE7 : Set _) ≃ₗ⁅ℂ⁆ ℂ × ℂ × sl (Fin 3) ℂ`
  (`finrank = 10`, with right-handed neutrino `sl₃`);
* `centralizer_smDerivedInE7_equiv : lieCentralizer ℂ (smDerivedInE7 : Set _) ≃ₗ⁅ℂ⁆ ℂ × sl₄`
  (`finrank = 16`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2012_03933

open scoped TensorProduct Matrix
open LieAlgebra LieAlgebra.SpecialLinear TauCeti.DynkinType

section LieEquivSMAndCentralizers

private lemma e7_orth_roots_56 (γ : Fin 126) :
    (e7Root γ 0 = 0 ∧ e7Root γ 1 = 0 ∧ e7Root γ 2 = 0 ∧ e7Root γ 3 = 0) ↔
      γ ∈ e7SubRoots nuRRootSet := by
  simp only [← e7RootVec_eq, mem_e7SubRoots_iff, ← e7CorootVec_eq]
  revert γ; exact forall_fin126 fun a b ↦ by revert b; fin_cases a <;> decide

private lemma e7_orth_roots_456 (γ : Fin 126) :
    (e7Root γ 0 = 0 ∧ e7Root γ 1 = 0 ∧ e7Root γ 2 = 0) ↔
      γ ∈ e7SubRoots sl4CentralRootSet := by
  simp only [← e7RootVec_eq, mem_e7SubRoots_iff, ← e7CorootVec_eq]
  revert γ; exact forall_fin126 fun a b ↦ by revert b; fin_cases a <;> decide

private lemma e7_coroot_zero_three_split (δ : Fin 126) :
    e7CorootVec δ 3 = 0 →
      (∀ j ∈ smRootSet, e7CorootVec δ j = 0) ∨
      (∀ j ∈ sl4CentralRootSet, e7CorootVec δ j = 0) := by
  revert δ; exact forall_fin126 fun a b ↦ by revert b; fin_cases a <;> decide

private lemma e7CorootVec_ne_zero_exists (γ : Fin 126) :
    ∃ j : Fin 7, e7CorootVec γ j ≠ 0 := by
  revert γ; exact forall_fin126 fun a b ↦ by revert b; fin_cases a <;> decide

private lemma e7Coroot_support_nonempty {Rsupp : Finset (Fin 7)} {γ : Fin 126}
    (hγ : γ ∈ e7SubRoots Rsupp) : ∃ j ∈ Rsupp, e7Coroot γ j ≠ 0 := by
  obtain ⟨j, hj⟩ := e7CorootVec_ne_zero_exists γ
  rw [e7CorootVec_eq] at hj
  refine ⟨j, ?_, hj⟩
  by_contra hnot
  exact hj ((mem_e7SubRoots_iff Rsupp γ).mp hγ j hnot)

private lemma e7_orth_root_bracket_zero {α γ : Fin 126}
    (hα : α ∈ e7SubRoots smRootSet) (hγ : γ ∈ e7SubRoots sl4CentralRootSet) :
    ⁅e7E α, e7E γ⁆ = 0 := by
  obtain ⟨i, hi, hai⟩ := e7Coroot_support_nonempty hα
  obtain ⟨j, hj, hγj⟩ := e7Coroot_support_nonempty hγ
  have hγi : e7Coroot γ i = 0 := (mem_e7SubRoots_iff sl4CentralRootSet γ).mp hγ i
    (by fin_cases i <;> simp_all [smRootSet_def, sl4CentralRootSet_def])
  have hαj : e7Coroot α j = 0 := (mem_e7SubRoots_iff smRootSet α).mp hα j
    (by fin_cases j <;> simp_all [smRootSet_def, sl4CentralRootSet_def])
  have hα3 : e7Coroot α 3 = 0 := (mem_e7SubRoots_iff smRootSet α).mp hα 3 (by decide)
  have hγ3 : e7Coroot γ 3 = 0 := (mem_e7SubRoots_iff sl4CentralRootSet γ).mp hγ 3 (by decide)
  apply lie_e7E_e7E_eq_zero
  · rintro ⟨δ, hδ⟩
    have hadd := e7Coroot_add_eq hδ.symm
    have h3 : e7CorootVec δ 3 = 0 := by
      rw [e7CorootVec_eq, ← congrFun hadd 3, Pi.add_apply, hα3, hγ3, add_zero]
    rcases e7_coroot_zero_three_split δ h3 with hsm | hsl4
    · have hi0 := hsm i hi
      rw [e7CorootVec_eq, ← congrFun hadd i, Pi.add_apply, hγi, add_zero] at hi0
      exact hai hi0
    · have hj0 := hsl4 j hj
      rw [e7CorootVec_eq, ← congrFun hadd j, Pi.add_apply, hαj, zero_add] at hj0
      exact hγj hj0
  · intro h0
    have hmul : e7CartanConcrete *ᵥ (e7Coroot α + e7Coroot γ) = 0 := by
      rw [Matrix.mulVec_add, e7CartanConcrete_eq, ← e7Root_eq_mulVec, ← e7Root_eq_mulVec, h0]
    have h2 := congrArg (e7TwiceInvTable *ᵥ ·) hmul
    rw [Matrix.mulVec_mulVec, e7TwiceInvTable_mul, Matrix.mulVec_zero, Matrix.smul_mulVec,
      Matrix.one_mulVec] at h2
    have hi2 := congrFun h2 i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.zero_apply, hγi, add_zero] at hi2
    exact hai (by omega)

private lemma centralizer_span_relations {Hidx Rsupp Rcent : Finset (Fin 7)}
    (hRsub : smRootSet ⊆ Rsupp) (hRH : Rsupp ⊆ Hidx)
    (hcent_roots : ∀ γ : Fin 126, (∀ j ∈ Hidx, e7Root γ j = 0) ↔ γ ∈ e7SubRoots Rcent)
    (hRcent_sub : Rcent ⊆ sl4CentralRootSet)
    {x : simpleLieAlgebra .E7 valid_E7}
    (hx : x ∈ lieCentralizer ℂ (e7SpanSubalgebra Hidx Rsupp hRH : Set _)) :
    (∀ γ : Fin 126, e7Bas.repr x (.inr γ) ≠ 0 → γ ∈ e7SubRoots Rcent) ∧
      (∑ j : Fin 7, e7Bas.repr x (.inl j) * (CartanMatrix.E 7 0 j : ℂ) = 0 ∧
       ∑ j : Fin 7, e7Bas.repr x (.inl j) * (CartanMatrix.E 7 1 j : ℂ) = 0 ∧
       ∑ j : Fin 7, e7Bas.repr x (.inl j) * (CartanMatrix.E 7 2 j : ℂ) = 0) := by
  rw [mem_lieCentralizer_iff] at hx
  let c : Fin 7 → ℂ := fun j ↦ e7Bas.repr x (.inl j)
  let d : Fin 126 → ℂ := fun γ ↦ e7Bas.repr x (.inr γ)
  have hdr : ∀ γ, d γ ≠ 0 → γ ∈ e7SubRoots Rcent := fun γ hd ↦ (hcent_roots γ).mp fun j hj ↦ by
    have hbr := hx (e7H j) (e7H_mem_e7SpanSubalgebra hRH hj)
    have hrep := congrArg (fun v ↦ e7Bas.repr v (.inr γ)) hbr
    conv_lhs at hrep => rw [e7_eq_sum_repr x, lie_add, lie_sum, lie_sum]
    simp only [lie_smul, lie_e7H_e7H, lie_e7H_e7E, smul_zero, Finset.sum_const_zero, zero_add,
      map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
      at hrep
    simp only [← e7Bas_inr, e7Bas.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
      Sum.inr.injEq] at hrep
    rw [Finset.sum_eq_single γ (fun δ _ hδ ↦ by simp [hδ]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      at hrep
    simp only [↓reduceIte, map_zero, Finsupp.zero_apply, mul_eq_zero] at hrep
    exact Int.cast_injective (α := ℂ) (by simpa using hrep.resolve_left hd)
  have he_eq : ∀ i ∈ smRootSet, ∑ j : Fin 7, c j * (CartanMatrix.E 7 i j : ℂ) = 0 :=
    fun i hi ↦ by
      let si := e7Simple i
      have hbr := hx (e7E si)
        (e7E_mem_e7SpanSubalgebra hRH (e7Simple_mem_e7SubRoots (hRsub hi)))
      have hsum_e : ∑ γ : Fin 126, d γ • ⁅e7E si, e7E γ⁆ = 0 := Finset.sum_eq_zero fun γ _ ↦ by
        by_cases hd : d γ = 0
        · simp [hd]
        · rw [e7_orth_root_bracket_zero (e7Simple_mem_e7SubRoots hi)
            (e7SubRoots_mono hRcent_sub (hdr γ hd)), smul_zero]
      have hrep := congrArg (fun v ↦ e7Bas.repr v (.inr si)) hbr
      conv_lhs at hrep => rw [e7_eq_sum_repr x, lie_add, lie_sum, lie_sum]
      simp_rw [lie_smul] at hrep
      change e7Bas.repr ((∑ j : Fin 7, c j • ⁅e7E si, e7H j⁆) +
        ∑ γ : Fin 126, d γ • ⁅e7E si, e7E γ⁆) (.inr si) = e7Bas.repr 0 (.inr si) at hrep
      rw [hsum_e, add_zero] at hrep
      dsimp only [si] at hrep
      simp only [← lie_skew (e7E (e7Simple i)), lie_e7H_e7E, e7Root_e7Simple, smul_neg,
        Finset.sum_neg_distrib, map_neg, Finsupp.neg_apply, map_sum,
        Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Finsupp.smul_apply, smul_eq_mul] at hrep
      simp only [← e7Bas_inr, e7Bas.repr_self, Finsupp.single_eq_same, mul_one, map_zero,
        Finsupp.zero_apply, neg_eq_zero] at hrep
      simpa only [mul_comm] using hrep
  exact ⟨hdr, he_eq 0 (by decide), he_eq 1 (by decide), he_eq 2 (by decide)⟩

private lemma a4_z0_image_eq_opB :
    let htA4 := valid_A.mpr (by decide : 1 ≤ 4)
    let k1 : Fin (TauCeti.DynkinType.A 4).rank := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩
    (a4ToSl5InE7Equiv (leviCentralElement (.A 4) htA4 k1) : simpleLieAlgebra .E7 valid_E7) =
      (3 / 5 : ℂ) • opB := by
  let htA4 := valid_A.mpr (by decide : 1 ≤ 4)
  let k1 : Fin (TauCeti.DynkinType.A 4).rank := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩
  let q0 : Fin (TauCeti.DynkinType.A 4).rank → ℚ := fun x ↦
    (![(3 / 5 : ℚ), 6 / 5, 4 / 5, 2 / 5] : Fin 4 → ℚ) (finCongr (rank_A 4) x)
  have hq : fundamentalCoweight ((TauCeti.DynkinType.A 4).rationalBase htA4)
      ((TauCeti.DynkinType.A 4).simpleSupportEquiv htA4 k1) = q0 := by
    let b := (TauCeti.DynkinType.A 4).rationalBase htA4
    let PR := (TauCeti.DynkinType.A 4).rationalRootSystem htA4
    apply PR.toLinearMap.flip.toPerfPair.injective
    apply b.toWeightBasis.ext; intro s
    obtain ⟨i, rfl⟩ := ((TauCeti.DynkinType.A 4).simpleSupportEquiv htA4).surjective s
    rw [b.toWeightBasis_apply, TauCeti.DynkinType.coe_simpleSupportEquiv]
    change PR.toLinearMap (PR.root ((TauCeti.DynkinType.A 4).simpleIndex htA4 i)) _ =
      PR.toLinearMap (PR.root ((TauCeti.DynkinType.A 4).simpleIndex htA4 i)) q0
    have hL : PR.toLinearMap (PR.root ((TauCeti.DynkinType.A 4).simpleIndex htA4 i))
        (fundamentalCoweight b ((TauCeti.DynkinType.A 4).simpleSupportEquiv htA4 k1)) =
        if i = k1 then (1 : ℚ) else 0 := by
      rw [← TauCeti.DynkinType.coe_simpleSupportEquiv (.A 4) htA4 i]
      split_ifs with hik
      · subst hik; exact toLinearMap_root_fundamentalCoweight_self b _
      · exact toLinearMap_root_fundamentalCoweight_of_ne b
          (fun h ↦ hik ((TauCeti.DynkinType.A 4).simpleSupportEquiv htA4 |>.injective h))
    dsimp only [PR] at hL ⊢
    rw [hL, TauCeti.DynkinType.toLinearMap_rationalRootSystem, dotProduct]
    simp only [TauCeti.DynkinType.root_rationalRootSystem, TauCeti.DynkinType.root_simpleIndex,
      TauCeti.DynkinType.cartanMatrix_A]
    rw [Fintype.sum_equiv (finCongr (rank_A 4)) _
      (fun x : Fin 4 ↦ (CartanMatrix.A 4 (finCongr (rank_A 4) i) x : ℚ) *
        ![(3 / 5 : ℚ), 6 / 5, 4 / 5, 2 / 5] x) (fun c ↦ by simp only [q0]; rfl)]
    have hij : (i = k1) ↔ (finCongr (rank_A 4) i = 1) := by
      rw [← (finCongr (rank_A 4)).apply_eq_iff_eq]; rfl
    rw [if_congr hij rfl rfl, Fin.sum_univ_four]
    generalize finCongr (rank_A 4) i = m
    fin_cases m <;> simp [CartanMatrix.A] <;> norm_num
  change (a4ToSl5InE7Equiv (leviCentralElement (.A 4) htA4 k1)).1 = (3 / 5 : ℂ) • opB
  rw [leviCentralElement_def, map_sum, AddSubmonoidClass.coe_finsetSum]
  simp only [SetLike.val_smul, map_smul, a4ToSl5InE7Equiv_h, hq]
  rw [Fintype.sum_equiv (finCongr (rank_A 4)) _
    (fun m : Fin 4 ↦ ((![(3 / 5 : ℚ), 6 / 5, 4 / 5, 2 / 5] : Fin 4 → ℚ) m : ℂ) •
      e7H (![1, 3, 2, 0] m)) (fun c ↦ by simp only [q0])]
  rw [opB_def, cartanElement_def, Finset.smul_sum, Fin.sum_univ_four, Fin.sum_univ_seven]
  simp only [smul_smul, bVecRat_def, smOpVecRat_def]; norm_num; abel

private lemma e7_bVecRat_zero_iff_sm (γ : Fin 126) (hγ : γ ∈ e7SubRoots sl5NodeSet) :
    rootWeight bVecRat γ = 0 ↔ γ ∈ e7SubRoots smRootSet := by
  have hc0 : ∀ r : Fin 126, r ∈ e7SubRoots sl5NodeSet →
      rootWeightSix 3 r = 0 → e7CorootVec r 3 = 0 :=
    forall_fin126 fun a b ↦ by revert b; fin_cases a <;> decide
  have hmem : ∀ r : Fin 126, r ∈ e7SubRoots smRootSet → rootWeightSix 3 r = 0 :=
    forall_fin126 fun a b ↦ by revert b; fin_cases a <;> decide
  refine ⟨fun h0 ↦ ?_, fun hsub ↦ ?_⟩
  · rw [show bVecRat = smOpVecRat 3 from rfl, rootWeight_smOpVecRat] at h0
    have h60 : rootWeightSix 3 γ = 0 := by
      exact_mod_cast (div_eq_zero_iff.mp h0).resolve_right (by norm_num)
    rw [mem_e7SubRoots_iff]; intro j hj
    by_cases h3 : j = 3
    · subst h3; rw [← e7CorootVec_eq]; exact hc0 γ hγ h60
    · exact (mem_e7SubRoots_iff sl5NodeSet γ).mp hγ j
        fun hm ↦ hj (by fin_cases j <;> simp_all [sl5NodeSet_def, smRootSet_def])
  · rw [show bVecRat = smOpVecRat 3 from rfl, rootWeight_smOpVecRat, hmem γ hsub, Int.cast_zero,
      zero_div]

private lemma smInE7_comap_eq_map_a4Levi :
    a4Levi.map a4ToSl5InE7Equiv.toLieHom = smInE7.comap sl5InE7.incl := by
  let htA4 := valid_A.mpr (by decide : 1 ≤ 4)
  let k1 : Fin (TauCeti.DynkinType.A 4).rank := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩
  let z0 := leviCentralElement (.A 4) htA4 k1
  have hz0_eq : (a4ToSl5InE7Equiv z0 : simpleLieAlgebra .E7 valid_E7) = (3 / 5 : ℂ) • opB :=
    a4_z0_image_eq_opB
  have hmem_z0 : ∀ x : sl5InE7,
      a4ToSl5InE7Equiv.symm x ∈ a4Levi ↔ ⁅(3 / 5 : ℂ) • opB, x.1⁆ = 0 := fun x ↦ by
    rw [TauCeti.PopovProof.mem_leviSubalgebra_iff_mem_gradeSubmodule_zero,
      mem_gradeSubmodule_iff_bracket_leviCentralElement, Int.cast_zero, zero_smul]
    have heq : (a4ToSl5InE7Equiv ⁅z0, a4ToSl5InE7Equiv.symm x⁆ :
        simpleLieAlgebra .E7 valid_E7) = ⁅(3 / 5 : ℂ) • opB, x.1⁆ := by
      rw [a4ToSl5InE7Equiv.map_lie, LieSubalgebra.coe_bracket,
        a4ToSl5InE7Equiv.apply_symm_apply, hz0_eq]
    have h0eq : (a4ToSl5InE7Equiv 0 : simpleLieAlgebra .E7 valid_E7) = 0 := by
      rw [map_zero, ZeroMemClass.coe_zero]
    constructor
    · intro h
      exact heq.symm.trans ((congrArg (fun u ↦ (a4ToSl5InE7Equiv u :
        simpleLieAlgebra .E7 valid_E7)) h).trans h0eq)
    · intro h
      exact a4ToSl5InE7Equiv.injective (Subtype.ext (heq.trans (h.trans h0eq.symm)))
  have hH (j : Fin 7) : ⁅opB, e7H j⁆ = 0 := by
    rw [opB_def, cartanElement_def, sum_lie]
    simp only [smul_lie, lie_e7H_e7H, smul_zero, Finset.sum_const_zero]
  have hE (δ : Fin 126) : ⁅opB, e7E δ⁆ = (rootWeight bVecRat δ : ℂ) • e7E δ := by
    rw [opB_def, lie_cartanElement_e7E_rat]
  ext x; rw [LieSubalgebra.mem_map, LieSubalgebra.mem_comap]; change _ ↔ x.1 ∈ smInE7
  rw [smInE7_def (by decide)]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hbr : ⁅(3 / 5 : ℂ) • opB, (a4ToSl5InE7Equiv y : simpleLieAlgebra .E7 valid_E7)⁆ = 0 :=
      (hmem_z0 (a4ToSl5InE7Equiv y)).mp (by simpa using hy)
    have hx_sl5 : (a4ToSl5InE7Equiv y).1 ∈ e7SpanSubalgebra sl5NodeSet sl5NodeSet
        Finset.Subset.rfl := by
      rw [← sl5InE7_def]; exact (a4ToSl5InE7Equiv y).2
    have hcoord_sm : ∀ γ, e7Bas.repr (a4ToSl5InE7Equiv y).1 (.inr γ) ≠ 0 →
        γ ∈ e7SubRoots smRootSet := fun γ hd ↦ by
      have h5 : γ ∈ e7SubRoots sl5NodeSet := by_contra fun hn ↦
        hd (e7Bas_repr_e7SpanSubalgebra_inr hx_sl5 hn)
      refine (e7_bVecRat_zero_iff_sm γ h5).mp (Rat.cast_injective (α := ℂ) ?_)
      have hbr' := congrArg (fun v ↦ e7Bas.repr v (.inr γ)) hbr
      rw [smul_lie, map_smul, Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.zero_apply] at hbr'
      have hbr0 : e7Bas.repr ⁅opB, (a4ToSl5InE7Equiv y).1⁆ (.inr γ) = 0 :=
        (mul_eq_zero.mp hbr').resolve_left (by norm_num)
      conv_lhs at hbr0 => rw [e7_eq_sum_repr (a4ToSl5InE7Equiv y).1, lie_add, lie_sum, lie_sum]
      simp only [lie_smul, hH, hE, smul_zero, Finset.sum_const_zero, zero_add, map_sum, map_smul,
        Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul] at hbr0
      simp only [← e7Bas_inr, e7Bas.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
        Sum.inr.injEq] at hbr0
      rw [Finset.sum_eq_single γ (fun δ _ hδ ↦ by simp [hδ]) (fun h ↦ absurd (Finset.mem_univ _) h)]
        at hbr0
      simp only [↓reduceIte, Rat.cast_zero] at hbr0 ⊢
      exact (mul_eq_zero.mp hbr0).resolve_left hd
    change (a4ToSl5InE7Equiv y).1 ∈ _
    rw [mem_e7SpanSubalgebra_iff, e7_eq_sum_repr (a4ToSl5InE7Equiv y).1]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun j _ ↦ ?_) (Submodule.sum_mem _ fun γ _ ↦ ?_)
    · by_cases hj : j ∈ sl5NodeSet
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (.inl ⟨j, hj, rfl⟩))
      · rw [e7Bas_repr_e7SpanSubalgebra_inl hx_sl5 hj, zero_smul]; exact Submodule.zero_mem _
    · by_cases hγ : γ ∈ e7SubRoots smRootSet
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (.inr ⟨γ, hγ, rfl⟩))
      · have hd : e7Bas.repr (a4ToSl5InE7Equiv y).1 (.inr γ) = 0 :=
          by_contra fun hd ↦ hγ (hcoord_sm γ hd)
        rw [hd, zero_smul]; exact Submodule.zero_mem _
  · intro hx
    refine ⟨a4ToSl5InE7Equiv.symm x, ?_,
      by rw [LieEquiv.coe_toLieHom, a4ToSl5InE7Equiv.apply_symm_apply]⟩
    rw [hmem_z0, smul_lie, smul_eq_zero]; right
    rw [opB_def]
    exact lie_cartanElement_mem_span_eq_zero bVecRat (fun r hr ↦ (e7_bVecRat_zero_iff_sm r
      (e7SubRoots_mono (by decide) hr)).mpr hr) hx

/-- **Standard Model isomorphism**: `smInE7 ≃ₗ⁅ℂ⁆ ℂ × sl (Fin 2) ℂ × sl (Fin 3) ℂ`. -/
noncomputable def smInE7_equiv :
    smInE7 ≃ₗ⁅ℂ⁆ ℂ × sl (Fin 2) ℂ × sl (Fin 3) ℂ :=
  let eComap : smInE7 ≃ₗ⁅ℂ⁆ smInE7.comap sl5InE7.incl :=
    { toFun := fun x ↦ ⟨⟨x.1, nested_sequence_le.2.1 x.2⟩, x.2⟩
      invFun := fun y ↦ ⟨y.1.1, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := rfl }
  eComap.trans ((LieEquiv.ofSubalgebras _ _ a4ToSl5InE7Equiv
    smInE7_comap_eq_map_a4Levi).symm.trans sl5_threeGrading_zero_equiv_sm)

private lemma lieCentralizer_smInE7_mem_iff (x : simpleLieAlgebra .E7 valid_E7) :
    x ∈ lieCentralizer ℂ (smInE7 : Set (simpleLieAlgebra .E7 valid_E7)) ↔
      ∃ (a b : ℂ) (y : e7SpanSubalgebra nuRRootSet nuRRootSet Finset.Subset.rfl),
        x = a • opB + b • opH + y.1 := by
  let S3 := e7SpanSubalgebra nuRRootSet nuRRootSet Finset.Subset.rfl
  have hBsm : ∀ r : Fin 126, r ∈ e7SubRoots smRootSet → rootWeight bVecRat r = 0 :=
    forall_fin126 fun a b ↦ by
      simp only [show bVecRat = smOpVecRat 3 from rfl, rootWeight_smOpVecRat]
      have hd : ∀ x : Fin 14, ∀ y : Fin 9, ⟨9 * x.1 + y.1, by omega⟩ ∈ e7SubRoots smRootSet →
          rootWeightSix 3 ⟨9 * x.1 + y.1, by omega⟩ = 0 := fun x y ↦ by
        revert y; fin_cases x <;> decide
      intro hr; simp [hd a b hr]
  have hHsm : ∀ r : Fin 126, r ∈ e7SubRoots smRootSet → rootWeight hVecRat r = 0 :=
    forall_fin126 fun a b ↦ by
      simp only [show hVecRat = smOpVecRat 6 from rfl, rootWeight_smOpVecRat]
      have hd : ∀ x : Fin 14, ∀ y : Fin 9, ⟨9 * x.1 + y.1, by omega⟩ ∈ e7SubRoots smRootSet →
          rootWeightSix 6 ⟨9 * x.1 + y.1, by omega⟩ = 0 := fun x y ↦ by
        revert y; fin_cases x <;> decide
      intro hr; simp [hd a b hr]
  have hnu_cent : ∀ y : S3,
      y.1 ∈ lieCentralizer ℂ (smInE7 : Set (simpleLieAlgebra .E7 valid_E7)) := by
    rintro ⟨y, hy⟩
    refine (mem_lieCentralizer_iff ℂ _ y).mpr fun z hz ↦ ?_
    have hz' : z ∈ e7SpanSubalgebra sl5NodeSet smRootSet (by decide) :=
      smInE7_def (by decide) ▸ SetLike.mem_coe.mp hz
    clear hz
    rw [mem_e7SpanSubalgebra_iff] at hz' hy
    induction hz' using Submodule.span_induction with
    | mem a ha =>
      rcases ha with ⟨i, hi, rfl⟩ | ⟨α, hα, rfl⟩
      · induction hy using Submodule.span_induction with
        | mem w hw =>
          rcases hw with ⟨j, _, rfl⟩ | ⟨γ, hγ, rfl⟩
          · exact lie_e7H_e7H _ _
          · have h0 : e7Root γ i = 0 := by
              have h56 := (e7_orth_roots_56 γ).mpr hγ
              fin_cases i <;> simp_all [sl5NodeSet_def]
            rw [lie_e7H_e7E, h0, Int.cast_zero, zero_smul]
        | zero => simp
        | add _ _ _ _ ha hb => rw [lie_add, ha, hb, add_zero]
        | smul c _ _ ha => rw [lie_smul, ha, smul_zero]
      · induction hy using Submodule.span_induction with
        | mem w hw =>
          rcases hw with ⟨j, hj, rfl⟩ | ⟨γ, hγ, rfl⟩
          · rw [← lie_skew, lie_e7H_e7E]
            have hdec : ∀ a : Fin 126, a ∈ e7SubRoots smRootSet →
                ∀ b ∈ nuRRootSet, e7RootVec a b = 0 :=
              forall_fin126 fun x y ↦ by revert y; fin_cases x <;> decide
            have h0 : e7Root α j = 0 := by simpa only [e7RootVec_eq] using hdec α hα j hj
            rw [h0, Int.cast_zero, zero_smul, neg_zero]
          · exact e7_orth_root_bracket_zero hα (e7SubRoots_mono (by decide) hγ)
        | zero => simp
        | add _ _ _ _ ha hb => rw [lie_add, ha, hb, add_zero]
        | smul c _ _ ha => rw [lie_smul, ha, smul_zero]
    | zero => simp
    | add _ _ _ _ ha hb => rw [add_lie, ha, hb, add_zero]
    | smul c _ _ ha => rw [smul_lie, ha, smul_zero]
  constructor
  · intro hx
    have hx' : x ∈ lieCentralizer ℂ
        (e7SpanSubalgebra sl5NodeSet smRootSet (by decide) : Set _) := by
      simpa only [← smInE7_def] using hx
    obtain ⟨hdr, hc0, hc1, hc2⟩ := centralizer_span_relations (by decide) (by decide)
      (fun γ ↦ by simpa [sl5NodeSet_def] using e7_orth_roots_56 γ) (by decide) hx'
    let c : Fin 7 → ℂ := fun j ↦ e7Bas.repr x (.inl j)
    let d : Fin 126 → ℂ := fun γ ↦ e7Bas.repr x (.inr γ)
    rw [CartanMatrix.E_seven_eq, Fin.sum_univ_seven] at hc0 hc1 hc2
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Int.cast_zero, mul_zero, add_zero, zero_add, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
      at hc0 hc1 hc2
    have h0 : c 0 = (1 / 3 : ℂ) * c 3 := by linear_combination (2 / 3 : ℂ) * hc0 + (1 / 3) * hc2
    have h1 : c 1 = (1 / 2 : ℂ) * c 3 := by linear_combination (1 / 2 : ℂ) * hc1
    have h2 : c 2 = (2 / 3 : ℂ) * c 3 := by linear_combination (1 / 3 : ℂ) * hc0 + (2 / 3) * hc2
    let a : ℂ := (1 / 2 : ℂ) * c 3 - (3 / 5 : ℂ) * c 4
    let b : ℂ := (2 / 5 : ℂ) * c 4
    let y : simpleLieAlgebra .E7 valid_E7 :=
      (c 5 - (2 / 3 : ℂ) * c 4) • e7H 5 + (c 6 - (1 / 3 : ℂ) * c 4) • e7H 6 +
        ∑ γ : Fin 126, d γ • e7E γ
    have hy_mem : y ∈ S3 := by
      rw [mem_e7SpanSubalgebra_iff]
      refine Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (.inl ⟨5, by decide, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (.inl ⟨6, by decide, rfl⟩))))
        (Submodule.sum_mem _ fun γ _ ↦ ?_)
      by_cases hd : d γ = 0
      · simp [hd]
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (.inr ⟨γ, hdr γ hd, rfl⟩))
    refine ⟨a, b, ⟨y, hy_mem⟩, ?_⟩
    rw [e7_eq_sum_repr x, opB_def, opH_def, cartanElement_def, cartanElement_def,
      Fin.sum_univ_seven, Fin.sum_univ_seven, Fin.sum_univ_seven]
    simp only [bVecRat_def, hVecRat_def, smOpVecRat_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have hsplit : a • ((((2 / 3 : ℚ) : ℂ) • e7H 0) + ((1 : ℚ) : ℂ) • e7H 1 +
        ((4 / 3 : ℚ) : ℂ) • e7H 2 + ((2 : ℚ) : ℂ) • e7H 3 + ((0 : ℚ) : ℂ) • e7H 4 +
        ((0 : ℚ) : ℂ) • e7H 5 + ((0 : ℚ) : ℂ) • e7H 6) +
        b • ((((1 : ℚ) : ℂ) • e7H 0) + ((3 / 2 : ℚ) : ℂ) • e7H 1 + ((2 : ℚ) : ℂ) • e7H 2 +
        ((3 : ℚ) : ℂ) • e7H 3 + ((5 / 2 : ℚ) : ℂ) • e7H 4 + ((5 / 3 : ℚ) : ℂ) • e7H 5 +
        ((5 / 6 : ℚ) : ℂ) • e7H 6) +
        ((c 5 - 2 / 3 * c 4) • e7H 5 + (c 6 - 1 / 3 * c 4) • e7H 6) =
        c 0 • e7H 0 + c 1 • e7H 1 + c 2 • e7H 2 + c 3 • e7H 3 +
        c 4 • e7H 4 + c 5 • e7H 5 + c 6 • e7H 6 := by
      simp only [smul_add, smul_smul, a, b, h0, h1, h2]; norm_num; module
    dsimp only [y]
    rw [← hsplit]; abel
  · rintro ⟨a, b, y, rfl⟩
    let CS := lieCentralizer ℂ (smInE7 : Set (simpleLieAlgebra .E7 valid_E7))
    have hB_cent : opB ∈ CS := (mem_lieCentralizer_iff ℂ _ opB).mpr fun z hz ↦ by
      have hz' : z ∈ e7SpanSubalgebra sl5NodeSet smRootSet (by decide) :=
        smInE7_def (by decide) ▸ SetLike.mem_coe.mp hz
      rw [← lie_skew, neg_eq_zero, opB_def]
      exact lie_cartanElement_mem_span_eq_zero bVecRat hBsm hz'
    have hH_cent : opH ∈ CS := (mem_lieCentralizer_iff ℂ _ opH).mpr fun z hz ↦ by
      have hz' : z ∈ e7SpanSubalgebra sl5NodeSet smRootSet (by decide) :=
        smInE7_def (by decide) ▸ SetLike.mem_coe.mp hz
      rw [← lie_skew, neg_eq_zero, opH_def]
      exact lie_cartanElement_mem_span_eq_zero hVecRat hHsm hz'
    exact CS.add_mem (CS.add_mem (CS.smul_mem a hB_cent) (CS.smul_mem b hH_cent)) (hnu_cent y)

private def lieEquivProdRight {L₁ L₂ L₂' : Type*} [LieRing L₁] [LieAlgebra ℂ L₁]
    [LieRing L₂] [LieAlgebra ℂ L₂] [LieRing L₂'] [LieAlgebra ℂ L₂']
    (e : L₂ ≃ₗ⁅ℂ⁆ L₂') : (L₁ × L₂) ≃ₗ⁅ℂ⁆ (L₁ × L₂') where
  toFun p := (p.1, e p.2)
  invFun p := (p.1, e.symm p.2)
  left_inv p := Prod.ext rfl (e.symm_apply_apply p.2)
  right_inv p := Prod.ext rfl (e.apply_symm_apply p.2)
  map_add' _ _ := Prod.ext rfl (e.map_add _ _)
  map_smul' _ _ := Prod.ext rfl (e.map_smul _ _)
  map_lie' {p q} := Prod.ext rfl (e.map_lie p.2 q.2)

private lemma e7_nuR_bVecRat_zero :
    ∀ r : Fin 126, r ∈ e7SubRoots nuRRootSet → rootWeight bVecRat r = 0 :=
  forall_fin126 fun a b ↦ by
    simp only [show bVecRat = smOpVecRat 3 from rfl, rootWeight_smOpVecRat]
    have hd : ∀ x : Fin 14, ∀ y : Fin 9, ⟨9 * x.1 + y.1, by omega⟩ ∈ e7SubRoots nuRRootSet →
        rootWeightSix 3 ⟨9 * x.1 + y.1, by omega⟩ = 0 := fun x y ↦ by
      revert y; fin_cases x <;> decide
    intro hr; simp [hd a b hr]

private lemma e7_nuR_hVecRat_zero :
    ∀ r : Fin 126, r ∈ e7SubRoots nuRRootSet → rootWeight hVecRat r = 0 :=
  forall_fin126 fun a b ↦ by
    simp only [show hVecRat = smOpVecRat 6 from rfl, rootWeight_smOpVecRat]
    have hd : ∀ x : Fin 14, ∀ y : Fin 9, ⟨9 * x.1 + y.1, by omega⟩ ∈ e7SubRoots nuRRootSet →
        rootWeightSix 6 ⟨9 * x.1 + y.1, by omega⟩ = 0 := fun x y ↦ by
      revert y; fin_cases x <;> decide
    intro hr; simp [hd a b hr]

/-- **Section 6 centralizer theorem (`main.tex:539`)**:
`C_{e₇}(g_SM) ≃ₗ⁅ℂ⁆ ℂ × ℂ × sl (Fin 3) ℂ` (dimension `10`). -/
noncomputable def centralizer_smInE7_equiv :
    lieCentralizer ℂ (smInE7 : Set (simpleLieAlgebra .E7 valid_E7)) ≃ₗ⁅ℂ⁆
      ℂ × ℂ × sl (Fin 3) ℂ := by
  let S3 := e7SpanSubalgebra nuRRootSet nuRRootSet Finset.Subset.rfl
  have hS3_coord : ∀ y : S3, e7Bas.repr y.1 (.inl 3) = 0 ∧ e7Bas.repr y.1 (.inl 4) = 0 := fun y ↦
    ⟨e7Bas_repr_e7SpanSubalgebra_inl y.2 (by decide),
     e7Bas_repr_e7SpanSubalgebra_inl y.2 (by decide)⟩
  have hB34 : e7Bas.repr opB (.inl 3) = 2 ∧ e7Bas.repr opB (.inl 4) = 0 := by
    rw [opB_def, e7Bas_repr_cartanElement_inl, e7Bas_repr_cartanElement_inl]
    norm_num [bVecRat_def, smOpVecRat_def]
  have hH34 : e7Bas.repr opH (.inl 3) = 3 ∧ e7Bas.repr opH (.inl 4) = (5 / 2 : ℂ) := by
    rw [opH_def, e7Bas_repr_cartanElement_inl, e7Bas_repr_cartanElement_inl]
    norm_num [hVecRat_def, smOpVecRat_def]
  have hcomm_B : ∀ y : S3, ⁅opB, y.1⁆ = 0 := fun y ↦ by
    rw [opB_def]; exact lie_cartanElement_mem_span_eq_zero bVecRat e7_nuR_bVecRat_zero y.2
  have hcomm_H : ∀ y : S3, ⁅opH, y.1⁆ = 0 := fun y ↦ by
    rw [opH_def]; exact lie_cartanElement_mem_span_eq_zero hVecRat e7_nuR_hVecRat_zero y.2
  have hBH : ⁅opB, opH⁆ = 0 := by rw [opB_def, opH_def, lie_cartanElement_cartanElement]
  let φ : ℂ × ℂ × S3 →ₗ⁅ℂ⁆ lieCentralizer ℂ (smInE7 : Set (simpleLieAlgebra .E7 valid_E7)) :=
    { toFun := fun p ↦ ⟨p.1 • opB + p.2.1 • opH + p.2.2.1,
        (lieCentralizer_smInE7_mem_iff _).mpr ⟨p.1, p.2.1, p.2.2, rfl⟩⟩
      map_add' := fun p q ↦ Subtype.ext (by simp [add_smul]; abel)
      map_smul' := fun r p ↦ Subtype.ext (by simp [smul_add, smul_smul])
      map_lie' := fun {p q} ↦ Subtype.ext <| by
        rw [LieSubalgebra.coe_bracket]
        simp only [LieAlgebra.Prod.bracket_apply,
          show ∀ u v : ℂ, ⁅u, v⁆ = 0 from fun u v ↦ by
            rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self], zero_smul, zero_add]
        have hHB : ⁅opH, opB⁆ = 0 := by rw [← lie_skew, hBH, neg_zero]
        have h1 : ∀ y : S3, ⁅y.1, opB⁆ = 0 := fun y ↦ by rw [← lie_skew, hcomm_B y, neg_zero]
        have h2 : ∀ y : S3, ⁅y.1, opH⁆ = 0 := fun y ↦ by rw [← lie_skew, hcomm_H y, neg_zero]
        simp [add_lie, lie_add, smul_lie, lie_smul, lie_self, hBH, hHB, hcomm_B, hcomm_H, h1, h2] }
  let e1 : (ℂ × ℂ × S3) ≃ₗ⁅ℂ⁆
      lieCentralizer ℂ (smInE7 : Set (simpleLieAlgebra .E7 valid_E7)) := LieEquiv.ofBijective φ
    ⟨fun p q h ↦ by
      have hv : p.1 • opB + p.2.1 • opH + p.2.2.1 = q.1 • opB + q.2.1 • opH + q.2.2.1 :=
        congrArg Subtype.val h
      have r3 := congrArg (fun v ↦ e7Bas.repr v (.inl 3)) hv
      have r4 := congrArg (fun v ↦ e7Bas.repr v (.inl 4)) hv
      simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
        smul_eq_mul, hB34.1, hB34.2, hH34.1, hH34.2, (hS3_coord p.2.2).1, (hS3_coord p.2.2).2,
        (hS3_coord q.2.2).1, (hS3_coord q.2.2).2, mul_zero, add_zero] at r3 r4
      have hb : p.2.1 = q.2.1 := by linear_combination (2 / 5 : ℂ) * r4
      have ha : p.1 = q.1 := by rw [hb] at r3; linear_combination (1 / 2 : ℂ) * r3
      rw [ha, hb] at hv
      exact Prod.ext ha (Prod.ext hb (Subtype.ext (add_left_cancel hv))),
     fun x ↦ by
      obtain ⟨a, b, y, hx⟩ := (lieCentralizer_smInE7_mem_iff x.1).mp x.2
      exact ⟨(a, b, y), Subtype.ext hx.symm⟩⟩
  exact e1.symm.trans (lieEquivProdRight (lieEquivProdRight nuRSubalgebra_equiv))

theorem finrank_centralizer_smInE7 :
    Module.finrank ℂ (lieCentralizer ℂ (smInE7 : Set (simpleLieAlgebra .E7 valid_E7))) = 10 := by
  rw [LinearEquiv.finrank_eq centralizer_smInE7_equiv.toLinearEquiv, Module.finrank_prod,
    Module.finrank_prod, Module.finrank_self, TauCeti.finrank_sl, Fintype.card_fin]
  norm_num

/-- Centralizer of `[g_SM, g_SM] = sl₂ × sl₃` in `e₇`: `C_{e₇}([g_SM, g_SM]) ≃ₗ⁅ℂ⁆ ℂ × sl₄`. -/
noncomputable def centralizer_smDerivedInE7_equiv :
    lieCentralizer ℂ (smDerivedInE7 : Set (simpleLieAlgebra .E7 valid_E7)) ≃ₗ⁅ℂ⁆
      ℂ × sl (Fin 4) ℂ := by
  let S4 := e7SpanSubalgebra sl4CentralRootSet sl4CentralRootSet Finset.Subset.rfl
  let w3Int : Fin 7 → ℤ := ![4, 6, 8, 12, 9, 6, 3]
  let w3Vec : Fin 7 → ℚ := ![1 / 3, 1 / 2, 2 / 3, 1, 3 / 4, 1 / 2, 1 / 4]
  let w3 : simpleLieAlgebra .E7 valid_E7 := cartanElement (fun j ↦ (w3Vec j : ℂ))
  have hw3_div : ∀ r : Fin 126, rootWeight w3Vec r =
      ((∑ j : Fin 7, w3Int j * e7RootVec r j : ℤ) : ℚ) / 12 := fun r ↦ by
    have heq : ∀ j : Fin 7, w3Vec j = (w3Int j : ℚ) / 12 := fun j ↦ by
      fin_cases j <;> simp [w3Vec, w3Int] <;> norm_num
    simp only [rootWeight_def, heq, Int.cast_sum, Int.cast_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hw3_S4 : ∀ r : Fin 126, r ∈ e7SubRoots sl4CentralRootSet → rootWeight w3Vec r = 0 :=
    forall_fin126 fun a b ↦ by
      have hd : ∀ x : Fin 14, ∀ y : Fin 9,
          ⟨9 * x.1 + y.1, by omega⟩ ∈ e7SubRoots sl4CentralRootSet →
          ∑ j : Fin 7, w3Int j * e7RootVec ⟨9 * x.1 + y.1, by omega⟩ j = 0 := fun x y ↦ by
        revert y; fin_cases x <;> decide
      intro hr; rw [hw3_div, hd a b hr, Int.cast_zero, zero_div]
  have hw3_sm : ∀ r : Fin 126, r ∈ e7SubRoots smRootSet → rootWeight w3Vec r = 0 :=
    forall_fin126 fun a b ↦ by
      have hd : ∀ x : Fin 14, ∀ y : Fin 9,
          ⟨9 * x.1 + y.1, by omega⟩ ∈ e7SubRoots smRootSet →
          ∑ j : Fin 7, w3Int j * e7RootVec ⟨9 * x.1 + y.1, by omega⟩ j = 0 := fun x y ↦ by
        revert y; fin_cases x <;> decide
      intro hr; rw [hw3_div, hd a b hr, Int.cast_zero, zero_div]
  have hw3_comm_S4 : ∀ y : S4, ⁅w3, y.1⁆ = 0 := fun y ↦
    lie_cartanElement_mem_span_eq_zero w3Vec hw3_S4 y.2
  let CD := lieCentralizer ℂ (smDerivedInE7 : Set (simpleLieAlgebra .E7 valid_E7))
  have hw3_cent : w3 ∈ CD := (mem_lieCentralizer_iff ℂ _ w3).mpr fun z hz ↦ by
    have hz' : z ∈ e7SpanSubalgebra smRootSet smRootSet Finset.Subset.rfl :=
      smDerivedInE7_def ▸ SetLike.mem_coe.mp hz
    rw [← lie_skew, neg_eq_zero]
    exact lie_cartanElement_mem_span_eq_zero w3Vec hw3_sm hz'
  have hS4_cent : ∀ y : S4, y.1 ∈ CD := by
    rintro ⟨y, hy⟩
    refine (mem_lieCentralizer_iff ℂ _ y).mpr fun z hz ↦ ?_
    have hz' : z ∈ e7SpanSubalgebra smRootSet smRootSet Finset.Subset.rfl :=
      smDerivedInE7_def ▸ SetLike.mem_coe.mp hz
    clear hz
    rw [mem_e7SpanSubalgebra_iff] at hz' hy
    induction hz' using Submodule.span_induction with
    | mem a ha =>
      rcases ha with ⟨i, hi, rfl⟩ | ⟨α, hα, rfl⟩
      · induction hy using Submodule.span_induction with
        | mem w hw =>
          rcases hw with ⟨j, _, rfl⟩ | ⟨γ, hγ, rfl⟩
          · exact lie_e7H_e7H _ _
          · have h0 : e7Root γ i = 0 := by
              have h456 := (e7_orth_roots_456 γ).mpr hγ
              fin_cases i <;> simp_all [smRootSet_def]
            rw [lie_e7H_e7E, h0, Int.cast_zero, zero_smul]
        | zero => simp
        | add _ _ _ _ ha hb => rw [lie_add, ha, hb, add_zero]
        | smul c _ _ ha => rw [lie_smul, ha, smul_zero]
      · induction hy using Submodule.span_induction with
        | mem w hw =>
          rcases hw with ⟨j, hj, rfl⟩ | ⟨γ, hγ, rfl⟩
          · rw [← lie_skew, lie_e7H_e7E]
            have hdec : ∀ a : Fin 126, a ∈ e7SubRoots smRootSet →
                ∀ b ∈ sl4CentralRootSet, e7RootVec a b = 0 :=
              forall_fin126 fun x y ↦ by revert y; fin_cases x <;> decide
            have h0 : e7Root α j = 0 := by simpa only [e7RootVec_eq] using hdec α hα j hj
            rw [h0, Int.cast_zero, zero_smul, neg_zero]
          · exact e7_orth_root_bracket_zero hα hγ
        | zero => simp
        | add _ _ _ _ ha hb => rw [lie_add, ha, hb, add_zero]
        | smul c _ _ ha => rw [lie_smul, ha, smul_zero]
    | zero => simp
    | add _ _ _ _ ha hb => rw [add_lie, ha, hb, add_zero]
    | smul c _ _ ha => rw [smul_lie, ha, smul_zero]
  have hS4_3 : ∀ y : S4, e7Bas.repr y.1 (.inl 3) = 0 := fun y ↦
    e7Bas_repr_e7SpanSubalgebra_inl y.2 (by decide)
  have hw3_3 : e7Bas.repr w3 (.inl 3) = 1 := by
    rw [show w3 = cartanElement (fun j ↦ (w3Vec j : ℂ)) from rfl, e7Bas_repr_cartanElement_inl]
    norm_num [w3Vec]
  have hsurj : ∀ x ∈ CD, ∃ (a : ℂ) (y : S4), a • w3 + y.1 = x := fun x hx ↦ by
    have hx' : x ∈ lieCentralizer ℂ
        (e7SpanSubalgebra smRootSet smRootSet Finset.Subset.rfl : Set _) := by
      simpa only [← smDerivedInE7_def] using hx
    obtain ⟨hdr, hc0, hc1, hc2⟩ := centralizer_span_relations Finset.Subset.rfl Finset.Subset.rfl
      (fun γ ↦ by simpa [smRootSet_def] using e7_orth_roots_456 γ) Finset.Subset.rfl hx'
    let c : Fin 7 → ℂ := fun j ↦ e7Bas.repr x (.inl j)
    let d : Fin 126 → ℂ := fun γ ↦ e7Bas.repr x (.inr γ)
    rw [CartanMatrix.E_seven_eq, Fin.sum_univ_seven] at hc0 hc1 hc2
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Int.cast_zero, mul_zero, add_zero, zero_add, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
      at hc0 hc1 hc2
    have h0 : c 0 = (1 / 3 : ℂ) * c 3 := by linear_combination (2 / 3 : ℂ) * hc0 + (1 / 3) * hc2
    have h1 : c 1 = (1 / 2 : ℂ) * c 3 := by linear_combination (1 / 2 : ℂ) * hc1
    have h2 : c 2 = (2 / 3 : ℂ) * c 3 := by linear_combination (1 / 3 : ℂ) * hc0 + (2 / 3) * hc2
    let y : simpleLieAlgebra .E7 valid_E7 :=
      (c 4 - (3 / 4 : ℂ) * c 3) • e7H 4 + (c 5 - (1 / 2 : ℂ) * c 3) • e7H 5 +
      (c 6 - (1 / 4 : ℂ) * c 3) • e7H 6 + ∑ γ : Fin 126, d γ • e7E γ
    have hy_mem : y ∈ S4 := by
      rw [mem_e7SpanSubalgebra_iff]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (.inl ⟨4, by decide, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (.inl ⟨5, by decide, rfl⟩))))
        (Submodule.smul_mem _ _ (Submodule.subset_span (.inl ⟨6, by decide, rfl⟩))))
        (Submodule.sum_mem _ fun γ _ ↦ ?_)
      by_cases hd : d γ = 0
      · simp [hd]
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (.inr ⟨γ, hdr γ hd, rfl⟩))
    refine ⟨c 3, ⟨y, hy_mem⟩, ?_⟩
    dsimp only [w3]
    rw [e7_eq_sum_repr x, cartanElement_def, Fin.sum_univ_seven, Fin.sum_univ_seven]
    simp only [w3Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsplit : c 3 • ((((1 / 3 : ℚ) : ℂ) • e7H 0) + ((1 / 2 : ℚ) : ℂ) • e7H 1 +
        ((2 / 3 : ℚ) : ℂ) • e7H 2 + ((1 : ℚ) : ℂ) • e7H 3 + ((3 / 4 : ℚ) : ℂ) • e7H 4 +
        ((1 / 2 : ℚ) : ℂ) • e7H 5 + ((1 / 4 : ℚ) : ℂ) • e7H 6) +
        ((c 4 - 3 / 4 * c 3) • e7H 4 + (c 5 - 1 / 2 * c 3) • e7H 5 +
          (c 6 - 1 / 4 * c 3) • e7H 6) =
        c 0 • e7H 0 + c 1 • e7H 1 + c 2 • e7H 2 + c 3 • e7H 3 +
        c 4 • e7H 4 + c 5 • e7H 5 + c 6 • e7H 6 := by
      simp only [smul_add, smul_smul, h0, h1, h2]; norm_num; module
    dsimp only [y]
    calc _ = (c 3 • _ + ((c 4 - 3 / 4 * c 3) • e7H 4 + (c 5 - 1 / 2 * c 3) • e7H 5 +
        (c 6 - 1 / 4 * c 3) • e7H 6)) + ∑ γ : Fin 126, d γ • e7E γ := by abel
      _ = _ := by rw [hsplit]
  let φ : ℂ × S4 →ₗ⁅ℂ⁆ CD :=
    { toFun := fun p ↦ ⟨p.1 • w3 + p.2.1,
        CD.add_mem (CD.smul_mem p.1 hw3_cent) (hS4_cent p.2)⟩
      map_add' := fun p q ↦ Subtype.ext (by simp [add_smul]; abel)
      map_smul' := fun r p ↦ Subtype.ext (by simp [smul_add, smul_smul])
      map_lie' := fun {p q} ↦ Subtype.ext <| by
        rw [LieSubalgebra.coe_bracket]
        simp only [LieAlgebra.Prod.bracket_apply,
          show ∀ u v : ℂ, ⁅u, v⁆ = 0 from fun u v ↦ by
            rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self], zero_smul, zero_add]
        have h1 : ∀ y : S4, ⁅y.1, w3⁆ = 0 := fun y ↦ by rw [← lie_skew, hw3_comm_S4 y, neg_zero]
        simp [add_lie, lie_add, smul_lie, lie_smul, lie_self, hw3_comm_S4, h1] }
  let e1 : (ℂ × S4) ≃ₗ⁅ℂ⁆ CD := LieEquiv.ofBijective φ
    ⟨fun p q h ↦ by
      have hv : p.1 • w3 + p.2.1 = q.1 • w3 + q.2.1 := congrArg Subtype.val h
      have r3 := congrArg (fun v ↦ e7Bas.repr v (.inl 3)) hv
      simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
        smul_eq_mul, hw3_3, hS4_3 p.2, hS4_3 q.2, mul_one, add_zero] at r3
      rw [r3] at hv
      exact Prod.ext r3 (Subtype.ext (add_left_cancel hv)),
     fun x ↦ by
      obtain ⟨a, y, hx⟩ := hsurj x.1 x.2
      exact ⟨(a, y), Subtype.ext hx⟩⟩
  exact e1.symm.trans (lieEquivProdRight sl4CentralSubalgebra_equiv)

theorem finrank_centralizer_smDerivedInE7 :
    Module.finrank ℂ (lieCentralizer ℂ (smDerivedInE7 : Set (simpleLieAlgebra .E7 valid_E7))) =
      16 := by
  rw [LinearEquiv.finrank_eq centralizer_smDerivedInE7_equiv.toLinearEquiv, Module.finrank_prod,
    Module.finrank_self, TauCeti.finrank_sl, Fintype.card_fin]
  norm_num

end LieEquivSMAndCentralizers

end Papers.arxiv_2012_03933
