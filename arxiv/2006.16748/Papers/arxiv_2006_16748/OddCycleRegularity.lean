module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mousumi Mandal, Dipak Kumar Pradhan,
   "Symbolic powers in weighted oriented graphs", arXiv:2006.16748v1,
   https://arxiv.org/abs/2006.16748. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.RingTheory.GradedResolution.CastelnuovoMumfordReg.Syzygy
public import Mathlib.Data.Rat.Init
public import Papers.arxiv_2006_16748.OddCycleConductor

import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Category.GradedModuleCat.Concentrated
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Castelnuovo–Mumford Regularity in Weighted Oriented Odd Cycles

This module formalizes the Castelnuovo–Mumford regularity theorems on symbolic and ordinary powers
of the weighted edge ideal $\tilde{I} = I(D) \subseteq R = K[x_0, \dots, x_{2n}]$ of a weighted
oriented odd cycle $D$ on $C_{2n+1}$ ($n \ge 1$) whose nontrivial-weight vertices
$V^+ = \{x \mid w(x) \neq 1\}$ are sinks and $V^+ \neq \emptyset$, from Section 4 of
`main.tex` (`arXiv:2006.16748v1`) under standard Lean axioms.

Setting $w_v = \max \{w(x) \mid x \in V^+\}$ and $w = \sum_{x \in V^+} (w(x) - 1)$, we establish:
1. Graded ideal subquotients $\tilde{I}^{(s)} / \tilde{I}^s$ in `TauCeti.GradedModuleCat`,
   Artinian finite-dimensionality under irrelevant-ideal power annihilation, and
   $\mathrm{reg}(\tilde{I}^{(s)}) \le \mathrm{reg}(\tilde{I}^s)$ for every $s \in \mathbb{N}$.
2. Exact graded subquotient regularity
   $\mathrm{reg}(\tilde{I}^{(s)} / \tilde{I}^s) = (s - n - 1)(1 + w_v) + 2w + 2n + 1$ for
   $s \ge n + 1$.
3. Equality $\mathrm{reg}(\tilde{I}^{(s)}) = \mathrm{reg}(\tilde{I}^s)$ for all $s \in \mathbb{N}$
   when $V^+ = \{v\}$ is a singleton sink.
4. Concrete odd-cycle witnesses over `ℚ` on $C_5$ with two sinks of distinct weights and on $C_3$
   with a single sink.

## Main declarations

- Graded ideal subquotient API: `idealQuotientFactorHom`, `idealSubquotientObj`,
  `shortComplexOfIdealPair`, `shortExact_shortComplexOfIdealPair`,
  `finite_idealSubquotientObj_of_pow_idealOfVars_mul_le`,
  `castelnuovoMumfordReg_le_of_shortExact_finite`,
  `le_castelnuovoMumfordReg_of_mem_minimalMonomialExponents`.
- Odd-cycle regularity results: `reg_symbolicPower_le_reg_pow_of_oddCycle`,
  `reg_idealSubquotient_symbolicPower_pow_of_oddCycle`,
  `reg_symbolicPower_eq_reg_pow_of_oddCycle_singleton`.
- Concrete odd-cycle witnesses: `c5TwoSinkDigraph`, `c5TwoSinkWeights`,
  `witness_c5TwoSink_regularity`, `c3SingleSinkDigraph`, `c3SingleSinkWeights`,
  `witness_c3SingleSink_regularity`.

## Source correspondence

Corresponds to Section 4 (lines 639–717) of `main.tex`
(`arXiv:2006.16748v1`):
- `\label{maximal.2}` (lines 639–653): `reg_symbolicPower_le_reg_pow_of_oddCycle`.
- `\label{maximal.4}` (lines 656–683): `reg_idealSubquotient_symbolicPower_pow_of_oddCycle`.
- `\label{maximal.5}` (lines 688–717): `reg_symbolicPower_eq_reg_pow_of_oddCycle_singleton`.
-/

@[expose] public section

namespace Papers.arxiv_2006_16748

open SimpleGraph MvPolynomial

universe u

attribute [local instance] TauCeti.mvPolynomialIntegerGradedAlgebra

section LocalHelpers

private def finOfNatOdd (n k : ℕ) : Fin (2 * n + 1) :=
  ⟨k % (2 * n + 1), Nat.mod_lt k (Nat.succ_pos _)⟩

private lemma finOfNatOdd_add_one (n k : ℕ) : finOfNatOdd n (k + 1) = finOfNatOdd n k + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.ext (by omega)
  · ext; have h1 : (1 : Fin (2 * n + 1)).val = 1 := by
      change 1 % (2 * n + 1) = 1; exact Nat.mod_eq_of_lt (by omega)
    change (k + 1) % (2 * n + 1) = (k % (2 * n + 1) + (1 : Fin (2 * n + 1)).val) % (2 * n + 1)
    rw [h1, Nat.mod_add_mod]

private lemma cycleGraph_adj_add_one {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 * n + 1)) :
    (cycleGraph (2 * n + 1)).Adj i (i + 1) := by
  refine cycleGraph_adj'.mpr (Or.inr ?_)
  rw [add_sub_cancel_left]; exact Nat.mod_eq_of_lt (by omega : 1 < 2 * n + 1)

private lemma cycleGraph_neighbors {n : ℕ} (hn : 1 ≤ n) {x y : Fin (2 * n + 1)}
    (hadj : (cycleGraph (2 * n + 1)).Adj x y) : y = x - 1 ∨ y = x + 1 := by
  have h1v : (1 : Fin (2 * n + 1)).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < 2 * n + 1)
  exact (cycleGraph_adj'.mp hadj).elim
    (fun h1 ↦ Or.inl ((sub_sub_cancel x y).symm.trans (by rw [Fin.ext (h1.trans h1v.symm)])))
    (fun h2 ↦ Or.inr ((add_sub_cancel x y).symm.trans (by rw [Fin.ext (h2.trans h1v.symm)])))

private lemma exists_subset_isMinimalVertexCover_of_finite {V : Type*} [Finite V]
    {G : SimpleGraph V} {C : Set V} (hC : G.IsVertexCover C) :
    ∃ D : Set V, D ⊆ C ∧ G.IsMinimalVertexCover D := by
  have hnot : (C.toFinite.toFinset : Set V) ∉ G.indepLowerSet.alexanderDual := by
    rw [Set.Finite.coe_toFinset, SimpleGraph.notMem_alexanderDual_indepLowerSet_iff]; exact hC
  obtain ⟨T, hTC, hTmin⟩ := LowerSet.exists_subset_isMinimalNonFace hnot
  have hsub : (T : Set V) ⊆ (C.toFinite.toFinset : Set V) := Finset.coe_subset.mpr hTC
  rw [Set.Finite.coe_toFinset] at hsub
  exact ⟨(T : Set V), hsub, SimpleGraph.isMinimalNonFace_alexanderDual_indepLowerSet_iff.mp hTmin⟩

private lemma finset_prod_mem_pow {R ι : Type*} [CommSemiring R] (I : Ideal R)
    (s : Finset ι) (f : ι → R) (hf : ∀ i ∈ s, f i ∈ I) : ∏ i ∈ s, f i ∈ I ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top]
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.card_insert_of_notMem hat, pow_succ']
    exact Ideal.mul_mem_mul (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma monomial_nsmul_one_eq_pow {V R : Type*} [CommSemiring R] (c : V →₀ ℕ) (t : ℕ) :
    (monomial c (1 : R)) ^ t = monomial (t • c) (1 : R) := by
  induction t with
  | zero => rw [pow_zero, zero_smul, monomial_zero', map_one]
  | succ k ih => rw [pow_succ, ih, monomial_mul_monomial, one_mul, succ_nsmul]

private lemma monomial_one_mem_pow_idealOfVars {V K : Type*} [Field K]
    {α : V →₀ ℕ} {d : ℕ} (hd : d ≤ α.degree) : monomial α (1 : K) ∈ (idealOfVars V K) ^ d := by
  classical
  rw [mem_pow_idealOfVars_iff]; intro u hu
  have hsupp : (monomial α (1 : K)).support = {α} := by
    rw [support_monomial, ite_eq_right one_ne_zero]
  rw [hsupp, Finset.mem_singleton] at hu; exact hu ▸ hd

end LocalHelpers

/-! ### 1. Graded ideal subquotients, Artinian finiteness, and symbolic regularity bound -/

section GradedIdealSubquotient

private lemma withTop_withBot_add_one_le {a b : WithTop (WithBot ℤ)} (h : a ≤ b) :
    a + (((1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) ≤
      b + (((1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) := by
  cases a with
  | top => rw [top_le_iff] at h; subst h; exact le_rfl
  | coe ra => cases b with
    | top => exact le_top
    | coe rb => cases ra with
      | bot => exact WithTop.coe_le_coe.mpr bot_le
      | coe za => cases rb with
        | bot => exact False.elim (not_le_of_gt (WithBot.bot_lt_coe za) (WithTop.coe_le_coe.mp h))
        | coe zb =>
          have h' := WithBot.coe_le_coe.mp (WithTop.coe_le_coe.mp h)
          change (((za + 1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) ≤
            (((zb + 1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ))
          exact WithTop.coe_le_coe.mpr (WithBot.coe_le_coe.mpr (by omega))

/-- Every monomial ideal in `MvPolynomial (Fin m) K` is homogeneous with respect to
`TauCeti.mvPolynomialIntegerGrade K m`. -/
theorem isHomogeneous_mvPolynomialIntegerGrade_of_isMonomialIdeal {K : Type*} [CommRing K]
    {m : ℕ} {I : Ideal (MvPolynomial (Fin m) K)} (hI : IsMonomialIdeal I) :
    I.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K m) := by
  rw [hI.eq_span_monomial]
  refine Ideal.homogeneous_span (TauCeti.mvPolynomialIntegerGrade K m) _ ?_
  rintro _ ⟨α, _, rfl⟩; refine ⟨(α.degree : ℤ), ?_⟩
  rw [TauCeti.mvPolynomialIntegerGrade_natCast, mem_homogeneousSubmodule]
  exact isHomogeneous_monomial 1 rfl

/-- `weightedEdgeIdeal K D w ^ s` is homogeneous with respect to
`TauCeti.mvPolynomialIntegerGrade K m`. -/
theorem isHomogeneous_weightedEdgeIdeal_pow {K : Type*} [CommRing K] {m : ℕ}
    (D : Digraph (Fin m)) (w : Fin m → ℕ) (s : ℕ) :
    ((weightedEdgeIdeal K D w) ^ s).IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K m) :=
  isHomogeneous_mvPolynomialIntegerGrade_of_isMonomialIdeal
    ((isMonomialIdeal_weightedEdgeIdeal K D w).pow s)

/-- `symbolicPower (weightedEdgeIdeal K D w) s` is homogeneous with respect to
`TauCeti.mvPolynomialIntegerGrade K m`. -/
theorem isHomogeneous_symbolicPower_weightedEdgeIdeal {K : Type*} [Field K] {m : ℕ}
    (D : Digraph (Fin m)) (w : Fin m → ℕ) (s : ℕ) :
    (symbolicPower (weightedEdgeIdeal K D w) s).IsHomogeneous
      (TauCeti.mvPolynomialIntegerGrade K m) :=
  isHomogeneous_mvPolynomialIntegerGrade_of_isMonomialIdeal
    (isMonomialIdeal_symbolicPower (isMonomialIdeal_weightedEdgeIdeal K D w) s)

/-- Canonical graded surjection `R ⧸ J ⟶ R ⧸ I` induced by `J ≤ I`. -/
noncomputable def idealQuotientFactorHom {K : Type u} [Field K] {m : ℕ}
    {I J : Ideal (MvPolynomial (Fin m) K)}
    (hI : I.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K m))
    (hJ : J.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K m)) (hJI : J ≤ I) :
    Ideal.quotientObj J hJ ⟶ Ideal.quotientObj I hI :=
  TauCeti.GradedModuleCat.ofHom (Submodule.factor hJI)
    (TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hy ↦ by
      rw [add_zero]; obtain ⟨a, ha, rfl⟩ := (Ideal.mem_quotientObj_piece_iff J hJ).mp hy
      exact (Ideal.mem_quotientObj_piece_iff I hI).mpr ⟨a, ha, rfl⟩)

/-- Definitional unfolding of `idealQuotientFactorHom`. -/
lemma idealQuotientFactorHom_def {K : Type u} [Field K] {m : ℕ}
    {I J : Ideal (MvPolynomial (Fin m) K)}
    (hI : I.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K m))
    (hJ : J.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K m)) (hJI : J ≤ I) :
    idealQuotientFactorHom hI hJ hJI = TauCeti.GradedModuleCat.ofHom (Submodule.factor hJI)
      (TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hy ↦ by
        rw [add_zero]; obtain ⟨a, ha, rfl⟩ := (Ideal.mem_quotientObj_piece_iff J hJ).mp hy
        exact (Ideal.mem_quotientObj_piece_iff I hI).mpr ⟨a, ha, rfl⟩) := rfl

/-- Graded subquotient `I ⧸ J` (`J ≤ I`), realized as the graded kernel of
`idealQuotientFactorHom : R ⧸ J ⟶ R ⧸ I`. -/
noncomputable def idealSubquotientObj {K : Type u} [Field K] {m : ℕ}
    (I J : Ideal (MvPolynomial (Fin m) K))
    (hI : I.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K m))
    (hJ : J.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K m)) (hJI : J ≤ I) :
    TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialIntegerGrade K m) :=
  TauCeti.GradedModuleCat.kernelObj (idealQuotientFactorHom hI hJ hJI)

/-- Definitional unfolding of `idealSubquotientObj`. -/
lemma idealSubquotientObj_def {K : Type u} [Field K] {m : ℕ}
    (I J : Ideal (MvPolynomial (Fin m) K))
    (hI : I.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K m))
    (hJ : J.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K m)) (hJI : J ≤ I) :
    idealSubquotientObj I J hI hJ hJI =
      TauCeti.GradedModuleCat.kernelObj (idealQuotientFactorHom hI hJ hJI) := rfl

/-- Canonical short complex `0 ⟶ I ⧸ J ⟶ R ⧸ J ⟶ R ⧸ I ⟶ 0` in `GradedModuleCat`. -/
noncomputable def shortComplexOfIdealPair {K : Type u} [Field K] {m : ℕ}
    (I J : Ideal (MvPolynomial (Fin m) K))
    (hI : I.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K m))
    (hJ : J.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K m)) (hJI : J ≤ I) :
    CategoryTheory.ShortComplex
      (TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialIntegerGrade K m)) :=
  CategoryTheory.ShortComplex.mk
    (TauCeti.GradedModuleCat.kernelι (idealQuotientFactorHom hI hJ hJI))
    (idealQuotientFactorHom hI hJ hJI)
    (TauCeti.GradedModuleCat.kernelι_comp (idealQuotientFactorHom hI hJ hJI))

/-- Definitional unfolding of `shortComplexOfIdealPair`. -/
lemma shortComplexOfIdealPair_def {K : Type u} [Field K] {m : ℕ}
    (I J : Ideal (MvPolynomial (Fin m) K))
    (hI : I.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K m))
    (hJ : J.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K m)) (hJI : J ≤ I) :
    shortComplexOfIdealPair I J hI hJ hJI = CategoryTheory.ShortComplex.mk
      (TauCeti.GradedModuleCat.kernelι (idealQuotientFactorHom hI hJ hJI))
      (idealQuotientFactorHom hI hJ hJI)
      (TauCeti.GradedModuleCat.kernelι_comp (idealQuotientFactorHom hI hJ hJI)) := rfl

/-- `shortComplexOfIdealPair` is a short exact sequence in `GradedModuleCat`. -/
theorem shortExact_shortComplexOfIdealPair {K : Type u} [Field K] {m : ℕ}
    (I J : Ideal (MvPolynomial (Fin m) K))
    (hI : I.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K m))
    (hJ : J.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K m)) (hJI : J ≤ I) :
    (shortComplexOfIdealPair I J hI hJ hJI).ShortExact where
  exact := TauCeti.GradedModuleCat.exact_iff.mpr fun y ↦
    ⟨fun hy ↦ ⟨⟨y, hy⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.2⟩
  mono_f := (TauCeti.GradedModuleCat.mono_iff_injective _).mpr Subtype.val_injective
  epi_g := (TauCeti.GradedModuleCat.epi_iff_surjective _).mpr fun q ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q; exact ⟨Ideal.Quotient.mk J a, rfl⟩

/-- An element `x` of `idealSubquotientObj I J hI hJ hJI` has degree `p` if and only if its class
in `R ⧸ J` has a representative in `mvPolynomialIntegerGrade K m p`. -/
@[simp, grind =]
theorem mem_idealSubquotientObj_piece_iff {K : Type u} [Field K] {m : ℕ}
    {I J : Ideal (MvPolynomial (Fin m) K)}
    {hI : I.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K m)}
    {hJ : J.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K m)}
    {hJI : J ≤ I} {p : ℤ} {x : idealSubquotientObj I J hI hJ hJI} :
    x ∈ (idealSubquotientObj I J hI hJ hJI).grading.piece p ↔
      ∃ a ∈ TauCeti.mvPolynomialIntegerGrade K m p, Ideal.Quotient.mk J a = x.1 :=
  (TauCeti.GradedModuleCat.mem_kernelCone_pt_piece_iff _).trans
    (Ideal.mem_quotientObj_piece_iff J hJ)

/-- A degree-`p` element `a ∈ I \ J` witnesses
`(idealSubquotientObj I J hI hJ hJI).grading.piece p ≠ ⊥`. -/
theorem idealSubquotientObj_piece_ne_bot_of_mem {K : Type u} [Field K] {m : ℕ}
    {I J : Ideal (MvPolynomial (Fin m) K)}
    (hI : I.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K m))
    (hJ : J.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K m))
    (hJI : J ≤ I) {p : ℤ} {a : MvPolynomial (Fin m) K} (ha_I : a ∈ I) (ha_J : a ∉ J)
    (ha_deg : a ∈ TauCeti.mvPolynomialIntegerGrade K m p) :
    (idealSubquotientObj I J hI hJ hJI).grading.piece p ≠ ⊥ := fun hbot ↦ by
  let x : idealSubquotientObj I J hI hJ hJI :=
    ⟨Ideal.Quotient.mk J a, Ideal.Quotient.eq_zero_iff_mem.mpr ha_I⟩
  exact ha_J (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val ((Submodule.eq_bot_iff _).mp
    hbot x (mem_idealSubquotientObj_piece_iff.mpr ⟨a, ha_deg, rfl⟩))))

/-- If every degree-`p` element of `I` lies in `J`, then
`(idealSubquotientObj I J hI hJ hJI).grading.piece p = ⊥`. -/
theorem idealSubquotientObj_piece_eq_bot_of_forall_mem {K : Type u} [Field K] {m : ℕ}
    {I J : Ideal (MvPolynomial (Fin m) K)}
    (hI : I.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K m))
    (hJ : J.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K m))
    (hJI : J ≤ I) {p : ℤ} (hall : ∀ a ∈ I, a ∈ TauCeti.mvPolynomialIntegerGrade K m p → a ∈ J) :
    (idealSubquotientObj I J hI hJ hJI).grading.piece p = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx
  obtain ⟨a, ha_deg, ha_eq⟩ := mem_idealSubquotientObj_piece_iff.mp hx
  have ha_I : a ∈ I := by
    have hker : (idealQuotientFactorHom hI hJ hJI).hom x.1 = 0 := x.2
    rw [← ha_eq] at hker; exact Ideal.Quotient.eq_zero_iff_mem.mp hker
  exact Subtype.ext (ha_eq.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr (hall a ha_I ha_deg)))

private theorem idealSubquotientObj_piece_finite {K : Type u} [Field K] {m : ℕ}
    (I J : Ideal (MvPolynomial (Fin m) K))
    (hI : I.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K m))
    (hJ : J.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K m)) (hJI : J ≤ I) (p : ℤ) :
    Module.Finite K ((idealSubquotientObj I J hI hJ hJI).grading.piece p) := by
  have hgrad_fin : Module.Finite K (TauCeti.mvPolynomialIntegerGrade K m p) := by
    rcases lt_or_ge p 0 with hlt | hge
    · rw [TauCeti.mvPolynomialIntegerGrade_of_neg K m hlt]; infer_instance
    · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hge
      rw [TauCeti.mvPolynomialIntegerGrade_natCast]
      exact Module.Finite.of_fg (homogeneousSubmodule_fg (Fin m) K q)
  let mkJ : TauCeti.mvPolynomialIntegerGrade K m p →ₗ[K]
      (Ideal.quotientObj J hJ).grading.piece p :=
    ((Ideal.Quotient.mkₐ K J).toLinearMap.restrictScalars K).restrict fun a ha ↦
      (Ideal.mem_quotientObj_piece_iff J hJ).mpr ⟨a, ha, rfl⟩
  have hQ_fin : Module.Finite K ((Ideal.quotientObj J hJ).grading.piece p) :=
    Module.Finite.of_surjective mkJ fun ⟨y, hy⟩ ↦ by
      obtain ⟨a, ha, rfl⟩ := (Ideal.mem_quotientObj_piece_iff J hJ).mp hy; exact ⟨⟨a, ha⟩, rfl⟩
  let inc : (idealSubquotientObj I J hI hJ hJI).grading.piece p →ₗ[K]
      (Ideal.quotientObj J hJ).grading.piece p :=
    { toFun := fun x ↦ ⟨x.1.1, (TauCeti.GradedModuleCat.mem_kernelCone_pt_piece_iff _).mp x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact Module.Finite.of_injective inc fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg
    (fun z : (Ideal.quotientObj J hJ).grading.piece p ↦ (z : MvPolynomial (Fin m) K ⧸ J)) h))

/-- If `I` is a monomial ideal and `𝔪 ^ N * I ≤ J`, then `idealSubquotientObj I J` is
finite-dimensional over `K`. -/
theorem finite_idealSubquotientObj_of_pow_idealOfVars_mul_le {K : Type u} [Field K] {m : ℕ}
    {I J : Ideal (MvPolynomial (Fin m) K)} (hImon : IsMonomialIdeal I)
    (hI : I.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K m))
    (hJ : J.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K m))
    (hJI : J ≤ I) {N : ℕ} (hpow : (idealOfVars (Fin m) K) ^ N * I ≤ J) :
    Module.Finite K (idealSubquotientObj I J hI hJ hJI) := by
  classical
  let D_gen : ℕ := (minimalMonomialFinset I).sup Finsupp.degree
  let M := idealSubquotientObj I J hI hJ hJI
  have hvanish : ∀ p : ℤ, p < 0 ∨ ((D_gen + N : ℕ) : ℤ) ≤ p → M.grading.piece p = ⊥ := by
    intro p hp
    refine idealSubquotientObj_piece_eq_bot_of_forall_mem hI hJ hJI fun a haI ha_deg ↦ ?_
    rcases hp with hlt | hge
    · rw [TauCeti.mvPolynomialIntegerGrade_of_neg K m hlt, Submodule.mem_bot] at ha_deg
      exact ha_deg ▸ J.zero_mem
    · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (le_trans (Int.natCast_nonneg _) hge)
      have hq_ge : D_gen + N ≤ q := Int.ofNat_le.mp hge
      rw [TauCeti.mvPolynomialIntegerGrade_natCast, mem_homogeneousSubmodule] at ha_deg
      rw [a.as_sum]; refine Ideal.sum_mem _ fun β hβ ↦ ?_
      have hβ_deg : β.degree = q := by
        rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]; exact ha_deg (mem_support_iff.mp hβ)
      obtain ⟨α, hα_min, hα_le⟩ := exists_minimalMonomialExponents_le
        (mem_monomialUpperSet_iff.mpr (hImon.mem_iff.mp haI β hβ))
      have hα_deg : α.degree ≤ D_gen :=
        Finset.le_sup (f := Finsupp.degree) (mem_minimalMonomialFinset_iff.mpr hα_min)
      have hsub_deg : N ≤ (β - α).degree := by
        have hdeg_add : (β - α).degree + α.degree = β.degree := by
          rw [← map_add Finsupp.degree, tsub_add_cancel_of_le hα_le]
        omega
      rw [show monomial β (a.coeff β) =
          C (a.coeff β) * (monomial (β - α) (1 : K) * monomial α (1 : K)) by
        rw [monomial_mul_monomial, one_mul, tsub_add_cancel_of_le hα_le, C_mul_monomial, mul_one]]
      exact Ideal.mul_mem_left _ _ (hpow (Ideal.mul_mem_mul
        (monomial_one_mem_pow_idealOfVars hsub_deg) hα_min.prop))
  have hfin : {p : ℤ | M.grading.piece p ≠ ⊥}.Finite :=
    (Set.finite_Ico (0 : ℤ) (D_gen + N : ℕ)).subset fun p hp ↦
      ⟨by by_contra! hlt; exact hp (hvanish p (Or.inl hlt)),
       by by_contra! hge; exact hp (hvanish p (Or.inr hge))⟩
  let S := hfin.toFinset
  have hpiece_fin (p : S) := idealSubquotientObj_piece_finite I J hI hJ hJI p.1
  let ψ : (∀ p : S, M.grading.piece p.1) →ₗ[K] M :=
    { toFun := fun g ↦ ∑ p : S, (g p : M)
      map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c g ↦ by simp [Finset.smul_sum] }
  refine Module.Finite.of_surjective ψ fun x ↦
    ⟨fun p ↦ DirectSum.decompose M.grading.piece x p.1, ?_⟩
  change ∑ p : S, (DirectSum.decompose M.grading.piece x p.1 : M) = x
  rw [Finset.sum_coe_sort S (fun q ↦ (DirectSum.decompose M.grading.piece x q : M))]
  conv_rhs => rw [← DirectSum.sum_support_decompose M.grading.piece x]
  symm; refine Finset.sum_subset (fun q hq ↦ hfin.mem_toFinset.mpr fun hbot ↦ ?_)
    (fun q _ hq ↦ by rw [DFinsupp.notMem_support_iff.mp hq]; rfl)
  have hne0 : (DirectSum.decompose M.grading.piece x) q ≠ 0 := DFinsupp.mem_support_iff.mp hq
  exact hne0 (Subtype.ext ((Submodule.eq_bot_iff (M.grading.piece q)).mp hbot _
    (DirectSum.decompose M.grading.piece x q).2))

/-- If `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` is short exact with `X₁` finite-dimensional over `K` and `X₃`
finitely generated over `K[x₁, …, xₘ]`, then `reg X₃ ≤ reg X₂`. -/
theorem castelnuovoMumfordReg_le_of_shortExact_finite {K : Type u} [Field K] {m : ℕ}
    {S : CategoryTheory.ShortComplex
      (TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialIntegerGrade K m))}
    (hS : S.ShortExact) [Module.Finite K S.X₁] [Module.Finite (MvPolynomial (Fin m) K) S.X₃] :
    TauCeti.castelnuovoMumfordReg S.X₃ ≤ TauCeti.castelnuovoMumfordReg S.X₂ := by
  classical
  have h1_le_2 : TauCeti.castelnuovoMumfordReg S.X₁ ≤ TauCeti.castelnuovoMumfordReg S.X₂ := by
    rw [TauCeti.castelnuovoMumfordReg_eq_maxDeg_of_finite S.X₁]
    by_cases hne : S.X₁.grading.finite_piece_ne_bot.toFinset.Nonempty
    · obtain ⟨d₀, hd₀_mem, hd₀_max⟩ :=
        Finset.exists_mem_eq_sup _ hne (fun p : ℤ ↦ (p : WithBot ℤ))
      rw [hd₀_max]
      have htop (q : ℤ) (hq : q > d₀) : S.X₁.grading.piece q = ⊥ := by_contra fun hqne ↦
        not_lt_of_ge (WithBot.coe_le_coe.mp (hd₀_max ▸ Finset.le_sup
          (f := fun p : ℤ ↦ (p : WithBot ℤ))
          (S.X₁.grading.finite_piece_ne_bot.mem_toFinset.mpr hqne))) hq
      have hns1 := TauCeti.not_subsingleton_gradedExt_top_of_finite S.X₁
        (S.X₁.grading.finite_piece_ne_bot.mem_toFinset.mp hd₀_mem) htop
      obtain ⟨b, hb⟩ := TauCeti.exists_boundedBelow_of_finite S.X₃
      have hsub3 := TauCeti.subsingleton_gradedExt_of_gt S.X₃ b hb (m + 1)
        (Nat.lt_succ_self m) (d₀ + m)
      let Y := ((TauCeti.GradedModuleCat.shift (TauCeti.mvPolynomialIntegerGrade K m)) ^
        (d₀ + m)).functor.obj (TauCeti.mvPolynomialResidueObj K m)
      have hns2 : ¬ Subsingleton (TauCeti.GradedExt.{u}
          (TauCeti.GradedModuleCat.shift (TauCeti.mvPolynomialIntegerGrade K m))
          S.X₂ (TauCeti.mvPolynomialResidueObj K m) m (d₀ + m)) := fun hsub2 ↦ hns1 <|
        subsingleton_of_forall_eq 0 fun x₁ ↦ by
          obtain ⟨x₂, rfl⟩ := CategoryTheory.Abelian.Ext.contravariant_sequence_exact₁ hS Y x₁
            (add_comm 1 m) (hsub3.elim _ 0)
          rw [hsub2.elim x₂ 0, CategoryTheory.Abelian.Ext.comp_zero]
      simpa [add_sub_cancel_right] using TauCeti.le_castelnuovoMumfordReg_of_not_subsingleton hns2
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sup_empty]; exact bot_le
  have hadd_neg_le : TauCeti.castelnuovoMumfordReg S.X₁ +
      (((-1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) ≤ TauCeti.castelnuovoMumfordReg S.X₁ := by
    cases hval : TauCeti.castelnuovoMumfordReg S.X₁ with
    | top => exact le_top
    | coe r => cases r with
      | bot => exact le_rfl
      | coe z =>
        exact WithTop.coe_le_coe.mpr (WithBot.coe_le_coe.mpr (by change z + (-1) ≤ z; omega))
  exact (TauCeti.castelnuovoMumfordReg_le_max_of_shortExact₃ hS).trans
    (max_le (hadd_neg_le.trans h1_le_2) le_rfl)

/-- Lower bound on `Ideal.castelnuovoMumfordReg` from any minimal monomial generator: if
`α ∈ minimalMonomialExponents J`, then `α.degree ≤ Ideal.castelnuovoMumfordReg J hJ`. -/
theorem le_castelnuovoMumfordReg_of_mem_minimalMonomialExponents {K : Type u} [Field K] {m : ℕ}
    {J : Ideal (MvPolynomial (Fin m) K)} (hJmon : IsMonomialIdeal J)
    (hJ : J.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K m))
    {α : Fin m →₀ ℕ} (hα : α ∈ minimalMonomialExponents J) :
    (((α.degree : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) ≤
      Ideal.castelnuovoMumfordReg J hJ := by
  let J_obj := TauCeti.GradedModuleCat.ofIdeal (TauCeti.mvPolynomialIntegerGrade K m) J hJ
  let k_obj := TauCeti.mvPolynomialResidueObj K m
  let 𝔪 := idealOfVars (Fin m) K
  have hcoeff_zero : ∀ b ∈ 𝔪, ∀ x ∈ J, (b * x).coeff α = 0 := fun b hb x hx ↦ by
    rw [coeff_mul]; refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    by_cases hbq : b.coeff pq.1 = 0
    · rw [hbq, zero_mul]
    · by_cases hxq : x.coeff pq.2 = 0
      · rw [hxq, mul_zero]
      · have hpq_eq : pq.1 + pq.2 = α := Finset.mem_antidiagonal.mp hpq
        have hb0 : pq.1 ≠ 0 := fun h0 ↦ by
          have hconst : constantCoeff b = 0 :=
            RingHom.mem_ker.mp ((ker_constantCoeff (σ := Fin m) (R := K)) ▸ hb)
          rw [constantCoeff_eq, ← h0] at hconst; exact hbq hconst
        have hlt : pq.2 < α := lt_of_le_of_ne (hpq_eq ▸ le_add_self) fun h ↦
          hb0 (add_right_cancel (hpq_eq.trans (by rw [h, zero_add])))
        exact absurd hlt (not_lt_of_ge (hα.2 (mem_monomialUpperSet_iff.mpr
          (hJmon.mem_iff.mp hx pq.2 (mem_support_iff.mpr hxq))) hlt.le))
  let ψ : J_obj →ₗ[K] k_obj :=
    (TauCeti.mvPolynomialQuotientVarsAlgEquiv K m).symm.toLinearMap.comp
      ((lcoeff K α).comp ((J.subtype).restrictScalars K))
  have hψ_smul (a : MvPolynomial (Fin m) K) (x : J_obj) : ψ (a • x) = a • ψ x := by
    let c := constantCoeff a; let b := a - C c
    have hb : b ∈ 𝔪 := by
      change b ∈ idealOfVars (Fin m) K; rw [← ker_constantCoeff, RingHom.mem_ker]; simp [b, c]
    have ha_eq : a = C c + b := (add_sub_cancel _ _).symm
    have hlhs : ψ (a • x) =
        (TauCeti.mvPolynomialQuotientVarsAlgEquiv K m).symm (c * x.1.coeff α) := by
      dsimp only [ψ]; simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
        LinearMap.restrictScalars_apply, lcoeff_apply]
      have hmul : (J.subtype) (a • x) = C c * x.1 + b * x.1 := by
        change a * x.1 = C c * x.1 + b * x.1; rw [← add_mul, ← ha_eq]
      rw [hmul, AddMonoidAlgebra.coeff_add]
      change (TauCeti.mvPolynomialQuotientVarsAlgEquiv K m).symm
        ((C c * x.1).coeff α + (b * x.1).coeff α) = _
      rw [hcoeff_zero b hb x.1 x.2, add_zero, coeff_C_mul]
    have hsmul_b : b • ψ x = 0 := by
      obtain ⟨r, hr⟩ := (TauCeti.mvPolynomialQuotientVarsAlgEquiv K m).symm.surjective (ψ x)
      rw [← hr, TauCeti.mvPolynomialQuotientVarsAlgEquiv_symm_apply]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ hb)
    have hrhs : a • ψ x =
        (TauCeti.mvPolynomialQuotientVarsAlgEquiv K m).symm (c * x.1.coeff α) := by
      rw [ha_eq, add_smul, hsmul_b, add_zero,
        show C c • ψ x = c • ψ x by rw [← algebraMap_eq, algebraMap_smul], ← map_smul]; rfl
    exact hlhs.trans hrhs.symm
  let φ : J_obj ⟶ k_obj.shiftObj (α.degree : ℤ) :=
    TauCeti.GradedModuleCat.ofHom ⟨⟨ψ, ψ.map_add⟩, hψ_smul⟩
      (TauCeti.LinearMap.isHomogeneous_def.mpr fun p x hx ↦ by
        rw [add_zero, TauCeti.GradedModuleCat.mem_shiftObj_piece_iff]
        by_cases hp : p = (α.degree : ℤ)
        · subst hp; rw [sub_self, TauCeti.GradedModuleCat.piece_eq_top_of_concentrated
            (fun _ hq ↦ TauCeti.mvPolynomialResidueObj_piece_eq_bot K m hq)]
          exact Submodule.mem_top
        · have hx_piece := (TauCeti.GradedModuleCat.mem_ofIdeal_piece_iff hJ).mp hx
          have hcoeff : x.1.coeff α = 0 := by
            rcases lt_or_ge p 0 with hlt | hge
            · rw [TauCeti.mvPolynomialIntegerGrade_of_neg K m hlt, Submodule.mem_bot] at hx_piece
              rw [hx_piece]; rfl
            · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hge
              rw [TauCeti.mvPolynomialIntegerGrade_natCast, mem_homogeneousSubmodule] at hx_piece
              exact hx_piece.coeff_eq_zero fun hdeg ↦ hp (congrArg Nat.cast
                (hdeg.symm.trans (by rw [Finsupp.degree_eq_weight_one, ← Pi.one_def])))
          change (TauCeti.mvPolynomialQuotientVarsAlgEquiv K m).symm (x.1.coeff α) ∈ _
          rw [hcoeff, map_zero]; exact Submodule.zero_mem _)
  have hφ0 : φ ≠ 0 := fun h0 ↦ by
    have hev := LinearMap.congr_fun (congrArg TauCeti.GradedModuleCat.Hom.hom h0)
      ⟨monomial α (1 : K), hα.prop⟩
    change (TauCeti.mvPolynomialQuotientVarsAlgEquiv K m).symm
      ((monomial α (1 : K)).coeff α) = 0 at hev
    rw [coeff_monomial, ite_eq_left rfl] at hev
    exact one_ne_zero ((map_eq_zero_iff _
      (TauCeti.mvPolynomialQuotientVarsAlgEquiv K m).symm.injective).mp hev)
  have hns : ¬ Subsingleton (TauCeti.GradedExt.{u}
      (TauCeti.GradedModuleCat.shift (TauCeti.mvPolynomialIntegerGrade K m))
      J_obj k_obj 0 (α.degree : ℤ)) := fun hsub ↦
    hφ0 ((((CategoryTheory.Abelian.Ext.linearEquiv₀ (R := K)).trans
      (TauCeti.GradedModuleCat.homShiftPowEquiv _ _ _
        (α.degree : ℤ))).toEquiv.subsingleton_congr.mp hsub).elim φ 0)
  rw [Ideal.castelnuovoMumfordReg_def]
  simpa using TauCeti.le_castelnuovoMumfordReg_of_not_subsingleton hns

/-- **Symbolic regularity inequality on weighted oriented odd cycles**: on `C_{2n+1}` (`1 ≤ n`)
with positive weights where elements of `V^+` are sinks and `V^+ ≠ ∅`,
`reg (I(D)^(s)) ≤ reg (I(D)^s)` for all `s : ℕ`. -/
theorem reg_symbolicPower_le_reg_pow_of_oddCycle {K : Type u} [Field K] {n : ℕ} (hn : 1 ≤ n)
    {D : Digraph (Fin (2 * n + 1))} (hDG : D.IsOrientationOf (cycleGraph (2 * n + 1)))
    {w : Fin (2 * n + 1) → ℕ} (hw : ∀ x, 1 ≤ w x)
    (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) (hne : (nonTrivialVertices w).Nonempty)
    (s : ℕ) :
    Ideal.castelnuovoMumfordReg (symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) s)
        (isHomogeneous_symbolicPower_weightedEdgeIdeal D w s) ≤
      Ideal.castelnuovoMumfordReg ((MvPolynomial.weightedEdgeIdeal K D w) ^ s)
        (isHomogeneous_weightedEdgeIdeal_pow D w s) := by
  let I := weightedEdgeIdeal K D w
  let hsym := isHomogeneous_symbolicPower_weightedEdgeIdeal (K := K) D w s
  let hpow := isHomogeneous_weightedEdgeIdeal_pow (K := K) D w s
  rcases eq_or_ne s 0 with rfl | hs0
  · have htop : (⊤ : Ideal (MvPolynomial (Fin (2 * n + 1)) K)).IsHomogeneous
        (TauCeti.mvPolynomialIntegerGrade K (2 * n + 1)) := Ideal.IsHomogeneous.top _
    have hs1 : Ideal.castelnuovoMumfordReg (symbolicPower I 0) hsym =
        Ideal.castelnuovoMumfordReg ⊤ htop := by congr 1; exact symbolicPower_zero I
    have hs2 : Ideal.castelnuovoMumfordReg (I ^ 0) hpow =
        Ideal.castelnuovoMumfordReg ⊤ htop := by congr 1; simp
    rw [hs1, hs2]
  · have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hs0
    rw [Ideal.castelnuovoMumfordReg_eq_quotient_add_one (symbolicPower I s) hsym
        (symbolicPower_weightedEdgeIdeal_ne_bot_of_oddCycle hn hDG w s)
        (symbolicPower_weightedEdgeIdeal_ne_top_of_oddCycle hDG hw hsink hs1),
      Ideal.castelnuovoMumfordReg_eq_quotient_add_one (I ^ s) hpow
        (weightedEdgeIdeal_pow_ne_bot_of_oddCycle hn hDG w s)
        (fun htop ↦ weightedEdgeIdeal_ne_top K D w
          (top_unique (htop ▸ Ideal.pow_le_self (by omega))))]
    let S :=
      shortComplexOfIdealPair (symbolicPower I s) (I ^ s) hsym hpow (pow_le_symbolicPower I s)
    have hfin1 : Module.Finite K S.X₁ := finite_idealSubquotientObj_of_pow_idealOfVars_mul_le
      (isMonomialIdeal_symbolicPower (isMonomialIdeal_weightedEdgeIdeal K D w) s)
      hsym hpow (pow_le_symbolicPower I s)
      (pow_idealOfVars_mul_symbolicPower_le_pow hn hDG hw hsink hne s)
    have hfin3 : Module.Finite (MvPolynomial (Fin (2 * n + 1)) K) S.X₃ :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ (MvPolynomial (Fin (2 * n + 1)) K)
        (symbolicPower I s)).toLinearMap Ideal.Quotient.mk_surjective
    exact withTop_withBot_add_one_le (castelnuovoMumfordReg_le_of_shortExact_finite
      (shortExact_shortComplexOfIdealPair (symbolicPower I s) (I ^ s) hsym hpow
        (pow_le_symbolicPower I s)))

end GradedIdealSubquotient

/-! ### 2. Exact subquotient regularity and single-sink equality -/

section OddCycleSubquotientRegularity

private lemma monomial_mem_iSup_finset_iff {ι V R : Type*} [CommSemiring R] [Nontrivial R]
    (s : Finset ι) (J : ι → Ideal (MvPolynomial V R))
    (hJ : ∀ i ∈ s, IsMonomialIdeal (J i)) (β : V →₀ ℕ) :
    monomial β (1 : R) ∈ (⨆ i ∈ s, J i) ↔ ∃ i ∈ s, monomial β (1 : R) ∈ J i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hJt := isMonomialIdeal_iSup fun i ↦
      isMonomialIdeal_iSup fun hi ↦ hJ i (Finset.mem_insert_of_mem hi)
    have hsplit : (⨆ i ∈ insert a t, J i) = J a ⊔ (⨆ i ∈ t, J i) := by
      refine le_antisymm (iSup₂_le fun i hi ↦ ?_)
        (sup_le (le_iSup_of_le a (le_iSup_of_le (Finset.mem_insert_self a t) le_rfl))
          (iSup₂_le fun i hi ↦
            le_iSup_of_le i (le_iSup_of_le (Finset.mem_insert_of_mem hi) le_rfl)))
      rcases Finset.mem_insert.mp hi with rfl | hit
      · exact le_sup_left
      · exact le_sup_of_le_right (le_iSup_of_le i (le_iSup_of_le hit le_rfl))
    rw [hsplit, (hJ a (Finset.mem_insert_self a t)).monomial_mem_sup_iff hJt,
      ih fun i hi ↦ hJ i (Finset.mem_insert_of_mem hi)]; simp

private lemma oddCycle_topDeg_witness_mem_sdiff {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    {D : Digraph (Fin (2 * n + 1))} (hDG : D.IsOrientationOf (cycleGraph (2 * n + 1)))
    {w : Fin (2 * n + 1) → ℕ} (hw : ∀ x, 1 ≤ w x)
    (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) (hne : (nonTrivialVertices w).Nonempty)
    {s : ℕ} (hs : n + 1 ≤ s) :
    ∃ β₀ : Fin (2 * n + 1) →₀ ℕ,
      monomial β₀ (1 : K) ∈ symbolicPower (weightedEdgeIdeal K D w) s ∧
      monomial β₀ (1 : K) ∉ (weightedEdgeIdeal K D w) ^ s ∧
      β₀.degree =
        (s - (n + 1)) * (1 + maxNonTrivialWeight w) + 2 * excessWeightSum w + 2 * n + 1 := by
  classical
  obtain ⟨v, hv_mem, hv_eq⟩ := exists_mem_eq_maxNonTrivialWeight hne
  have hv_adj : (cycleGraph (2 * n + 1)).Adj v (v + 1) := cycleGraph_adj_add_one hn v
  have hD_adj : D.Adj (v + 1) v := (hDG.adj_or_adj_of_adj hv_adj).elim
    (fun h ↦ False.elim (hsink v hv_mem (v + 1) h)) id
  have hw_v1 : w (v + 1) = 1 :=
    not_not.mp (mt mem_nonTrivialVertices_iff.mpr fun h ↦ hsink (v + 1) h v hD_adj)
  have hv_ne_v1 : v ≠ v + 1 := hv_adj.ne
  have hv_w : 2 ≤ w v := by have := hw v; have := mem_nonTrivialVertices_iff.mp hv_mem; omega
  let e_exp := weightedEdgeExponent w (v + 1) v
  let f_exp : Fin (2 * n + 1) →₀ ℕ := ∑ j : Fin (2 * n + 1), Finsupp.single j (w j - 1)
  let c_exp : Fin (2 * n + 1) →₀ ℕ := ∑ j : Fin (2 * n + 1), Finsupp.single j (w j)
  let β₀ := (s - (n + 1)) • e_exp + f_exp + c_exp
  refine ⟨β₀, ?_, ?_, ?_⟩
  · have hk1 : 1 ≤ s / (n + 1) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < n + 1)).mpr (by simpa using hs)
    rw [symbolicPower_weightedEdgeIdeal_eq_iSup_of_oddCycle hn hDG hw hsink s]
    refine Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem (Finset.mem_Iic.mpr hk1) ?_)
    rw [show monomial β₀ (1 : K) = (weightedEdgeMonomial K w (v + 1) v) ^ (s - (n + 1)) *
        (monomial f_exp (1 : K) * oddCycleWeightedMonomial K w) by
      rw [weightedEdgeMonomial_eq_monomial, oddCycleWeightedMonomial_eq_monomial,
        monomial_nsmul_one_eq_pow, monomial_mul_monomial, monomial_mul_monomial,
        one_mul, one_mul, ← add_assoc], one_mul, pow_one]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow
      (weightedEdgeMonomial_mem_weightedEdgeIdeal K w hD_adj) _)
      (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
  · intro hmem
    have hsum_le := sum_div_weight_le_of_mem_weightedEdgeIdeal_pow hDG.isLoopless hw hsink hmem
    have hf_apply (i : Fin (2 * n + 1)) : f_exp i = w i - 1 := by
      dsimp only [f_exp]; rw [Finset.sum_apply', Finset.sum_eq_single i
        (fun j _ hji ↦ Finsupp.single_eq_of_ne hji.symm)
        (fun hi ↦ False.elim (hi (Finset.mem_univ i))), Finsupp.single_eq_same]
    have he_v : e_exp v = w v := by
      dsimp only [e_exp]; rw [weightedEdgeExponent_apply,
        ite_eq_right hv_ne_v1.symm, ite_eq_left rfl, zero_add]
    have he_v1 : e_exp (v + 1) = 1 := by
      dsimp only [e_exp]; rw [weightedEdgeExponent_apply, ite_eq_left rfl,
        ite_eq_right hv_ne_v1, add_zero]
    have he_other {i : Fin (2 * n + 1)} (h1 : i ≠ v) (h2 : i ≠ v + 1) : e_exp i = 0 := by
      dsimp only [e_exp]
      rw [weightedEdgeExponent_apply, ite_eq_right h2.symm, ite_eq_right h1.symm]
    have hdiv_apply (i : Fin (2 * n + 1)) : β₀ i / w i =
        if i = v then 1 + (s - (n + 1)) else if i = v + 1 then 1 + (s - (n + 1)) else 1 := by
      have hβi : β₀ i = (s - (n + 1)) * e_exp i + (w i - 1) + w i := by
        dsimp only [β₀]; rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.coe_smul,
          Pi.smul_apply, smul_eq_mul, hf_apply, oddCycleWeightedMonomial_exponent_apply]
      by_cases hiv : i = v
      · rw [ite_eq_left hiv, hβi, hiv, he_v,
          show (s - (n + 1)) * w v + (w v - 1) + w v =
            (1 + (s - (n + 1))) * w v + (w v - 1) by ring,
          add_comm ((1 + (s - (n + 1))) * w v), Nat.add_mul_div_right _ _ (hw v),
          Nat.div_eq_of_lt (by omega : w v - 1 < w v), zero_add]
      · by_cases hiv1 : i = v + 1
        · rw [ite_eq_right hiv, ite_eq_left hiv1, hβi, hiv1, he_v1, mul_one, hw_v1, Nat.sub_self,
            add_zero, Nat.div_one, add_comm]
        · rw [ite_eq_right hiv, ite_eq_right hiv1, hβi, he_other hiv hiv1, mul_zero, zero_add,
            show w i - 1 + w i = (w i - 1) + 1 * w i by ring, Nat.add_mul_div_right _ _ (hw i),
            Nat.div_eq_of_lt (by have := hw i; omega), zero_add]
    have hsum_eq : ∑ i : Fin (2 * n + 1), β₀ i / w i = 2 * s - 1 := by
      simp_rw [hdiv_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), ite_eq_left rfl]
      have hv1_in : v + 1 ∈ Finset.univ.erase v :=
        Finset.mem_erase.mpr ⟨hv_ne_v1.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hv1_in, ite_eq_right hv_ne_v1.symm, ite_eq_left rfl,
        ← add_assoc, Finset.sum_congr rfl fun i hi ↦ by
          rw [ite_eq_right (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1,
            ite_eq_right (Finset.mem_erase.mp hi).1],
        Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hv1_in,
        Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]; omega
    omega
  · have he_deg : e_exp.degree = 1 + maxNonTrivialWeight w := by
      dsimp only [e_exp]; rw [weightedEdgeExponent_def, map_add, Finsupp.degree_single,
        Finsupp.degree_single, hv_eq]
    have hf_deg : f_exp.degree = excessWeightSum w := by
      dsimp only [f_exp]; rw [map_sum Finsupp.degree _ Finset.univ, excessWeightSum_eq_univ_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finsupp.degree_single j (w j - 1)
    dsimp only [β₀]; rw [map_add, map_add, map_nsmul Finsupp.degree, smul_eq_mul, he_deg, hf_deg,
      degree_oddCycleWeightedExponent hw]; omega

private lemma oddCycle_monomial_mem_pow_of_gt {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    {D : Digraph (Fin (2 * n + 1))} (hDG : D.IsOrientationOf (cycleGraph (2 * n + 1)))
    {w : Fin (2 * n + 1) → ℕ} (hw : ∀ x, 1 ≤ w x)
    (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) (hne : (nonTrivialVertices w).Nonempty)
    {s : ℕ} (hs : n + 1 ≤ s) {β : Fin (2 * n + 1) →₀ ℕ}
    (hβ_sym : monomial β (1 : K) ∈ symbolicPower (weightedEdgeIdeal K D w) s)
    (hβ_gt : (s - (n + 1)) * (1 + maxNonTrivialWeight w) + 2 * excessWeightSum w + 2 * n + 1 <
      β.degree) : monomial β (1 : K) ∈ (weightedEdgeIdeal K D w) ^ s := by
  classical
  let I := weightedEdgeIdeal K D w
  have hI_mon := isMonomialIdeal_weightedEdgeIdeal K D w
  let c_exp : Fin (2 * n + 1) →₀ ℕ := ∑ i : Fin (2 * n + 1), Finsupp.single i (w i)
  have hspan_c : Ideal.span ({oddCycleWeightedMonomial K w} :
      Set (MvPolynomial (Fin (2 * n + 1)) K)) =
      Ideal.span ((fun m ↦ monomial m (1 : K)) '' {c_exp}) := by
    rw [oddCycleWeightedMonomial_eq_monomial, Set.image_singleton]
  rw [symbolicPower_weightedEdgeIdeal_eq_iSup_of_oddCycle hn hDG hw hsink s] at hβ_sym
  have hJ_mon : ∀ t ∈ Finset.Iic (s / (n + 1)), IsMonomialIdeal (I ^ (s - t * (n + 1)) *
      Ideal.span {oddCycleWeightedMonomial K w} ^ t) := fun t _ ↦ by
    rw [hspan_c]; exact (hI_mon.pow _).mul ((isMonomialIdeal_span_monomial_image _).pow t)
  obtain ⟨t, ht, hβ_t⟩ := (monomial_mem_iSup_finset_iff _ _ hJ_mon β).mp hβ_sym
  have htn_le : t * (n + 1) ≤ s :=
    (Nat.le_div_iff_mul_le (by omega : 0 < n + 1)).mp (Finset.mem_Iic.mp ht)
  rcases eq_or_ne t 0 with rfl | ht0
  · simpa using hβ_t
  · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
    have hspan_mon : IsMonomialIdeal (Ideal.span {oddCycleWeightedMonomial K w} ^ t) := by
      rw [hspan_c]; exact (isMonomialIdeal_span_monomial_image _).pow t
    obtain ⟨μ, hμ_mem, γ, hγ_mem, hle_β⟩ := ((hI_mon.pow _).mem_monomialUpperSet_mul_iff
      hspan_mon).mp (mem_monomialUpperSet_iff.mpr hβ_t)
    rw [mem_monomialUpperSet_iff] at hμ_mem hγ_mem
    obtain ⟨f, hf_edge, hf_le⟩ := exists_weightedEdgeExponent_le_of_mem_pow hμ_mem
    let μ₀ : Fin (2 * n + 1) →₀ ℕ := ∑ r, f r
    have hμ₀_mem : monomial μ₀ (1 : K) ∈ I ^ (s - t * (n + 1)) := by
      have hprod_eq : monomial μ₀ (1 : K) =
          ∏ r : Fin (s - t * (n + 1)), monomial (f r) (1 : K) := by
        dsimp only [μ₀]
        induction (Finset.univ : Finset (Fin (s - t * (n + 1)))) using Finset.cons_induction with
        | empty => simp [monomial_zero']
        | cons r s' _ ih =>
          rw [Finset.sum_cons, Finset.prod_cons, ← ih, monomial_mul_monomial, one_mul]
      rw [hprod_eq]; simpa [Finset.card_univ, Fintype.card_fin] using finset_prod_mem_pow I
        Finset.univ (fun r ↦ monomial (f r) (1 : K)) fun r _ ↦ by
          obtain ⟨u, v, huv, hfr⟩ := hf_edge r
          rw [hfr, ← weightedEdgeMonomial_eq_monomial]
          exact weightedEdgeMonomial_mem_weightedEdgeIdeal K w huv
    have hμ₀_deg : μ₀.degree ≤ (s - t * (n + 1)) * (1 + maxNonTrivialWeight w) := by
      dsimp only [μ₀]; rw [map_sum Finsupp.degree _ Finset.univ]
      calc ∑ r : Fin (s - t * (n + 1)), (f r).degree
          ≤ ∑ _ : Fin (s - t * (n + 1)), (1 + maxNonTrivialWeight w) :=
            Finset.sum_le_sum fun r _ ↦ by
              obtain ⟨u, v, huv, hfr⟩ := hf_edge r
              have hwv := le_maxNonTrivialWeight hw hne v
              rw [hfr, weightedEdgeExponent_def, map_add, Finsupp.degree_single,
                Finsupp.degree_single]; omega
        _ = _ := by simp [Finset.sum_const, smul_eq_mul]
    have hγ_le : t • c_exp ≤ γ := by
      have hspan_eq : Ideal.span ({oddCycleWeightedMonomial K w} :
            Set (MvPolynomial (Fin (2 * n + 1)) K)) ^ t =
          Ideal.span ((fun m ↦ monomial m (1 : K)) '' {t • c_exp}) := by
        rw [Ideal.span_singleton_pow, oddCycleWeightedMonomial_eq_monomial,
          monomial_nsmul_one_eq_pow, Set.image_singleton]
      rw [hspan_eq, mem_ideal_span_monomial_image] at hγ_mem
      have hsupp : (monomial γ (1 : K)).support = {γ} := by
        rw [support_monomial, ite_eq_right one_ne_zero]
      obtain ⟨δ, hδ, hδγ⟩ := hγ_mem γ (by rw [hsupp]; exact Finset.mem_singleton_self _)
      rw [Set.mem_singleton_iff] at hδ; exact hδ ▸ hδγ
    let α := β - (μ₀ + t • c_exp)
    have hβ_eq : β = α + μ₀ + t • c_exp := by
      dsimp only [α]; rw [add_assoc, tsub_add_cancel_of_le ((add_le_add hf_le hγ_le).trans hle_β)]
    have hw_bound := excessWeightSum_le_n_mul_maxNonTrivialWeight_sub_one hn hDG hsink
    have hw_max_ge := two_le_maxNonTrivialWeight hw hne
    have hα_deg : (t - 1) * maxNonTrivialWeight w + excessWeightSum w + 1 ≤ α.degree := by
      have hc_deg : (t • c_exp).degree = t * (2 * n + 1 + excessWeightSum w) := by
        rw [map_nsmul Finsupp.degree, smul_eq_mul, degree_oddCycleWeightedExponent hw]
      have hdeg_split : β.degree = α.degree + μ₀.degree + t * (2 * n + 1 + excessWeightSum w) := by
        rw [hβ_eq, map_add, map_add, hc_deg]
      have hd_cmp : (s - t * (n + 1)) * (1 + maxNonTrivialWeight w) +
            ((t - 1) * maxNonTrivialWeight w + excessWeightSum w) +
            t * (2 * n + 1 + excessWeightSum w) ≤
          (s - (n + 1)) * (1 + maxNonTrivialWeight w) + 2 * excessWeightSum w + 2 * n + 1 := by
        zify [hs, htn_le, ht1, (by omega : 1 ≤ maxNonTrivialWeight w)] at hw_bound ⊢; nlinarith
      omega
    have hc_pow_mem :
        monomial (t • c_exp) (1 : K) ∈ Ideal.span {oddCycleWeightedMonomial K w} ^ t := by
      rw [← monomial_nsmul_one_eq_pow, ← oddCycleWeightedMonomial_eq_monomial]
      exact Ideal.pow_mem_pow (Ideal.subset_span rfl) t
    have htail_mem := pow_idealOfVars_mul_span_oddCycleWeightedMonomial_pow_le hn hDG hw hsink hne
      ht1 (Ideal.mul_mem_mul (monomial_one_mem_pow_idealOfVars hα_deg) hc_pow_mem)
    rw [show monomial β (1 : K) = monomial μ₀ (1 : K) *
        (monomial α (1 : K) * monomial (t • c_exp) (1 : K)) by
      rw [hβ_eq, monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul, add_comm α μ₀,
        add_assoc], ← Nat.sub_add_cancel htn_le, pow_add]
    exact Ideal.mul_mem_mul hμ₀_mem htail_mem

/-- **Exact subquotient regularity on weighted oriented odd cycles**: on `C_{2n+1}` (`1 ≤ n`) with
positive weights where elements of `V^+` are sinks and `V^+ ≠ ∅`, for every `s ≥ n + 1`,
`reg (I(D)^(s) / I(D)^s) = (s - (n + 1)) * (1 + w_v) + 2 * w + 2 * n + 1`. -/
theorem reg_idealSubquotient_symbolicPower_pow_of_oddCycle {K : Type u} [Field K] {n : ℕ}
    (hn : 1 ≤ n) {D : Digraph (Fin (2 * n + 1))} (hDG : D.IsOrientationOf (cycleGraph (2 * n + 1)))
    {w : Fin (2 * n + 1) → ℕ} (hw : ∀ x, 1 ≤ w x)
    (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) (hne : (nonTrivialVertices w).Nonempty)
    {s : ℕ} (hs : n + 1 ≤ s) :
    TauCeti.castelnuovoMumfordReg (idealSubquotientObj
        (symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) s)
        ((MvPolynomial.weightedEdgeIdeal K D w) ^ s)
        (isHomogeneous_symbolicPower_weightedEdgeIdeal D w s)
        (isHomogeneous_weightedEdgeIdeal_pow D w s) (pow_le_symbolicPower _ s)) =
      (((((s - (n + 1)) * (1 + maxNonTrivialWeight w) +
          2 * excessWeightSum w + 2 * n + 1 : ℕ) : ℤ) : WithBot ℤ) :
        WithTop (WithBot ℤ)) := by
  classical
  let I := weightedEdgeIdeal K D w
  let hsym := isHomogeneous_symbolicPower_weightedEdgeIdeal (K := K) D w s
  let hpow := isHomogeneous_weightedEdgeIdeal_pow (K := K) D w s
  let M := idealSubquotientObj (symbolicPower I s) (I ^ s) hsym hpow (pow_le_symbolicPower I s)
  let D₀ := (s - (n + 1)) * (1 + maxNonTrivialWeight w) + 2 * excessWeightSum w + 2 * n + 1
  have hfin := finite_idealSubquotientObj_of_pow_idealOfVars_mul_le
    (isMonomialIdeal_symbolicPower (isMonomialIdeal_weightedEdgeIdeal K D w) s)
    hsym hpow (pow_le_symbolicPower I s)
    (pow_idealOfVars_mul_symbolicPower_le_pow_of_ge hn hDG hw hsink hne hs)
  have hsym_mon := isMonomialIdeal_symbolicPower (isMonomialIdeal_weightedEdgeIdeal K D w) s
  have hD₀_ne_bot : M.grading.piece (D₀ : ℤ) ≠ ⊥ := by
    obtain ⟨β₀, hβ₀_sym, hβ₀_not_pow, hβ₀_deg⟩ :=
      oddCycle_topDeg_witness_mem_sdiff (K := K) hn hDG hw hsink hne hs
    have hβ₀_grade :
        monomial β₀ (1 : K) ∈ TauCeti.mvPolynomialIntegerGrade K (2 * n + 1) (D₀ : ℤ) := by
      rw [TauCeti.mvPolynomialIntegerGrade_natCast, mem_homogeneousSubmodule]
      exact isHomogeneous_monomial 1 (congrArg Nat.cast hβ₀_deg)
    exact idealSubquotientObj_piece_ne_bot_of_mem hsym hpow (pow_le_symbolicPower I s)
      hβ₀_sym hβ₀_not_pow hβ₀_grade
  have hgt_eq_bot : ∀ q : ℤ, q > (D₀ : ℤ) → M.grading.piece q = ⊥ := fun q hq ↦
    idealSubquotientObj_piece_eq_bot_of_forall_mem hsym hpow (pow_le_symbolicPower I s)
      fun a ha_sym ha_deg ↦ by
        obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (le_trans (Int.natCast_nonneg D₀) hq.le)
        rw [TauCeti.mvPolynomialIntegerGrade_natCast, mem_homogeneousSubmodule] at ha_deg
        rw [a.as_sum]; refine Ideal.sum_mem _ fun β hβ ↦ ?_
        have hβ_deg : β.degree = m := by
          rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]; exact ha_deg (mem_support_iff.mp hβ)
        rw [← mul_one (a.coeff β), ← C_mul_monomial]
        exact Ideal.mul_mem_left _ _ (oddCycle_monomial_mem_pow_of_gt hn hDG hw hsink hne hs
          (hsym_mon.mem_iff.mp ha_sym β hβ) (hβ_deg.symm ▸ Int.ofNat_lt.mp hq))
  rw [TauCeti.castelnuovoMumfordReg_eq_maxDeg_of_finite M]
  have hmem_finset := M.grading.finite_piece_ne_bot.mem_toFinset.mpr hD₀_ne_bot
  have hsup_eq : M.grading.finite_piece_ne_bot.toFinset.sup (fun d : ℤ ↦ (d : WithBot ℤ)) =
      ((D₀ : ℤ) : WithBot ℤ) := by
    refine le_antisymm (Finset.sup_le fun d hd ↦ ?_) (Finset.le_sup hmem_finset)
    by_contra! hgt
    exact M.grading.finite_piece_ne_bot.mem_toFinset.mp hd
      (hgt_eq_bot d (WithBot.coe_lt_coe.mp hgt))
  rw [hsup_eq]

private lemma minimal_edge_exponent_symbolicPower_of_oddCycle {K : Type*} [Field K] {n : ℕ}
    (hn : 1 ≤ n) {D : Digraph (Fin (2 * n + 1))} (hDG : D.IsOrientationOf (cycleGraph (2 * n + 1)))
    {w : Fin (2 * n + 1) → ℕ} (hw : ∀ x, 1 ≤ w x)
    (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) {v : Fin (2 * n + 1)}
    (_hv : v ∈ nonTrivialVertices w) (s : ℕ) :
    sinkWeightedExponent w (s • (Finsupp.single v 1 + Finsupp.single (v + 1) 1)) ∈
      minimalMonomialExponents (symbolicPower (weightedEdgeIdeal K D w) s) := by
  classical
  let G := cycleGraph (2 * n + 1)
  have hadj_v : G.Adj v (v + 1) := cycleGraph_adj_add_one hn v
  have hv_ne : v ≠ v + 1 := hadj_v.ne
  let a : Fin (2 * n + 1) →₀ ℕ := s • (Finsupp.single v 1 + Finsupp.single (v + 1) 1)
  have ha_v : a v = s := by
    dsimp only [a]; rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.add_apply,
      Finsupp.single_apply, Finsupp.single_apply, ite_eq_left rfl, ite_eq_right hv_ne.symm]; omega
  have ha_v1 : a (v + 1) = s := by
    dsimp only [a]; rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.add_apply,
      Finsupp.single_apply, Finsupp.single_apply, ite_eq_right hv_ne, ite_eq_left rfl]; omega
  have ha_other {x : Fin (2 * n + 1)} (h1 : x ≠ v) (h2 : x ≠ v + 1) : a x = 0 := by
    dsimp only [a]; rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.add_apply,
      Finsupp.single_apply, Finsupp.single_apply, ite_eq_right h1.symm, ite_eq_right h2.symm]; simp
  have ha_cov : ∀ C : Finset (Fin (2 * n + 1)),
      IsStrongVertexCover D w (C : Set (Fin (2 * n + 1))) → s ≤ ∑ x ∈ C, a x := fun C hC ↦ by
    rcases ((isStrongVertexCover_iff_isMinimalVertexCover_of_sinks hDG hsink).mp hC).isVertexCover
        hadj_v with hvC | hv1C
    · exact ha_v ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_coe.mp hvC)
    · exact ha_v1 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_coe.mp hv1C)
  have hcover_pair (z₁ z₂ : Fin (2 * n + 1)) (hz : G.Adj z₁ z₂) :
      ∃ C : Finset (Fin (2 * n + 1)),
        IsStrongVertexCover D w (C : Set (Fin (2 * n + 1))) ∧ z₁ ∈ C ∧ z₂ ∉ C := by
    let S := Finset.univ.image fun j : Fin n ↦ z₂ + finOfNatOdd n (2 * j.val)
    have hz2_S : z₂ ∈ S := Finset.mem_image.mpr
      ⟨⟨0, hn⟩, Finset.mem_univ _, by
        simp [show finOfNatOdd n 0 = 0 from Fin.ext (Nat.zero_mod _)]⟩
    have hS_ind : G.IsIndepSet (S : Set (Fin (2 * n + 1))) := by
      intro x hx y hy hxy hadj
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      have hfin_eq (a b : ℕ) (ha : a < 2 * n + 1) (hb : b < 2 * n + 1)
          (heq : z₂ + finOfNatOdd n a = z₂ + finOfNatOdd n b) : a = b := by
        have hval := congrArg Fin.val (add_left_cancel heq)
        change a % (2 * n + 1) = b % (2 * n + 1) at hval
        rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval
      rcases cycleGraph_neighbors hn hadj with h1 | h2
      · have heq1 : z₂ + finOfNatOdd n (2 * j₁.val) = z₂ + finOfNatOdd n (2 * j₂.val) + 1 :=
          sub_eq_iff_eq_add.mp h1.symm
        have heq2 : finOfNatOdd n (2 * j₂.val + 1) = finOfNatOdd n (2 * j₁.val) := by
          rw [finOfNatOdd_add_one]
          exact add_left_cancel
            ((add_assoc z₂ (finOfNatOdd n (2 * j₂.val)) 1).symm.trans heq1.symm)
        have := hfin_eq (2 * j₂.val + 1) (2 * j₁.val) (by omega) (by omega)
          (congrArg (z₂ + ·) heq2); omega
      · have heq2 : finOfNatOdd n (2 * j₂.val) = finOfNatOdd n (2 * j₁.val + 1) := by
          rw [finOfNatOdd_add_one]
          exact add_left_cancel ((add_assoc z₂ (finOfNatOdd n (2 * j₁.val)) 1).symm.trans
            h2.symm).symm
        have := hfin_eq (2 * j₂.val) (2 * j₁.val + 1) (by omega) (by omega)
          (congrArg (z₂ + ·) heq2); omega
    have hcov : G.IsVertexCover ((Sᶜ : Finset _) : Set (Fin (2 * n + 1))) := by
      rw [Finset.coe_compl, ← isIndepSet_compl_iff_isVertexCover, compl_compl]; exact hS_ind
    obtain ⟨C, hCS, hCmin⟩ := exists_subset_isMinimalVertexCover_of_finite hcov
    let Cf : Finset (Fin (2 * n + 1)) := C.toFinite.toFinset
    have hCf_coe : (Cf : Set (Fin (2 * n + 1))) = C := Set.Finite.coe_toFinset _
    have hz2_not_Cf : z₂ ∉ Cf := fun h ↦
      (Finset.mem_compl.mp (Finset.mem_coe.mp (hCS (hCf_coe ▸ Finset.mem_coe.mpr h)))) hz2_S
    have hz1_Cf : z₁ ∈ Cf := (hCf_coe ▸ hCmin).isVertexCover hz |>.elim Finset.mem_coe.mp
      fun h ↦ False.elim (hz2_not_Cf (Finset.mem_coe.mp h))
    exact ⟨Cf, (isStrongVertexCover_iff_isMinimalVertexCover_of_sinks hDG hsink).mpr
      (hCf_coe ▸ hCmin), hz1_Cf, hz2_not_Cf⟩
  rw [mem_minimalMonomialExponents_symbolicPower_weightedEdgeIdeal_iff_of_sinks
    hDG.isLoopless hw hsink]
  refine ⟨a, rfl, ⟨ha_cov, fun a' ha' hle ↦ ?_⟩⟩
  obtain ⟨C₁, hC₁_str, hv_C₁, hv1_notC₁⟩ := hcover_pair v (v + 1) hadj_v
  obtain ⟨C₂, hC₂_str, hv1_C₂, hv_notC₂⟩ := hcover_pair (v + 1) v hadj_v.symm
  have ha'_v : s ≤ a' v := (Finset.sum_eq_single v (fun x hx hxv ↦ Nat.le_zero.mp
    ((hle x).trans_eq (ha_other hxv fun h ↦ hv1_notC₁ (h ▸ hx))))
    fun hnot ↦ False.elim (hnot hv_C₁)) ▸ ha' C₁ hC₁_str
  have ha'_v1 : s ≤ a' (v + 1) := (Finset.sum_eq_single (v + 1) (fun x hx hxv1 ↦
    Nat.le_zero.mp ((hle x).trans_eq (ha_other (fun h ↦ hv_notC₂ (h ▸ hx)) hxv1)))
    fun hnot ↦ False.elim (hnot hv1_C₂)) ▸ ha' C₂ hC₂_str
  intro x; by_cases hxv : x = v
  · subst hxv; exact ha_v ▸ ha'_v
  · by_cases hxv1 : x = v + 1
    · subst hxv1; exact ha_v1 ▸ ha'_v1
    · rw [ha_other hxv hxv1]; exact Nat.zero_le _

/-- **Single-sink regularity equality on weighted oriented odd cycles**: on `C_{2n+1}` (`1 ≤ n`)
with positive weights where `V^+ = {v}` is a singleton sink,
`reg (I(D)^(s)) = reg (I(D)^s)` for all `s : ℕ`. -/
theorem reg_symbolicPower_eq_reg_pow_of_oddCycle_singleton {K : Type u} [Field K] {n : ℕ}
    (hn : 1 ≤ n) {D : Digraph (Fin (2 * n + 1))} (hDG : D.IsOrientationOf (cycleGraph (2 * n + 1)))
    {w : Fin (2 * n + 1) → ℕ} (hw : ∀ x, 1 ≤ w x)
    (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) {v : Fin (2 * n + 1)}
    (hsingle : nonTrivialVertices w = {v}) (s : ℕ) :
    Ideal.castelnuovoMumfordReg (symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) s)
        (isHomogeneous_symbolicPower_weightedEdgeIdeal D w s) =
      Ideal.castelnuovoMumfordReg ((MvPolynomial.weightedEdgeIdeal K D w) ^ s)
        (isHomogeneous_weightedEdgeIdeal_pow D w s) := by
  let I := weightedEdgeIdeal K D w
  let hsym := isHomogeneous_symbolicPower_weightedEdgeIdeal (K := K) D w s
  let hpow := isHomogeneous_weightedEdgeIdeal_pow (K := K) D w s
  have hne : (nonTrivialVertices w).Nonempty := ⟨v, hsingle ▸ Set.mem_singleton v⟩
  by_cases hs_le : s ≤ n
  · have heq := symbolicPower_weightedEdgeIdeal_eq_pow_of_oddCycle_le (K := K) hn hDG hw hsink hs_le
    congr 1
  · have hs : n + 1 ≤ s := by omega
    have hs1 : 1 ≤ s := by omega
    refine le_antisymm (reg_symbolicPower_le_reg_pow_of_oddCycle hn hDG hw hsink hne s) ?_
    have hv : v ∈ nonTrivialVertices w := hsingle ▸ Set.mem_singleton v
    have hD_adj : D.Adj (v + 1) v := (hDG.adj_or_adj_of_adj (cycleGraph_adj_add_one hn v)).elim
      (fun h ↦ False.elim (hsink v hv (v + 1) h)) id
    have hw_v1 : w (v + 1) = 1 :=
      not_not.mp (mt mem_nonTrivialVertices_iff.mpr fun h ↦ hsink (v + 1) h v hD_adj)
    let β := sinkWeightedExponent w (s • (Finsupp.single v 1 + Finsupp.single (v + 1) 1))
    have hβ_deg : β.degree = s * (w v + 1) := by
      have hβ_eq : β = Finsupp.single v (s * w v) + Finsupp.single (v + 1) s := by
        dsimp only [β]; simp only [smul_add, sinkWeightedExponent_add, Finsupp.smul_single,
          smul_eq_mul, mul_one, sinkWeightedExponent_single, hw_v1]
      rw [hβ_eq, map_add, Finsupp.degree_single, Finsupp.degree_single]; ring
    have hreg_ge := hβ_deg ▸ le_castelnuovoMumfordReg_of_mem_minimalMonomialExponents
      (isMonomialIdeal_symbolicPower (isMonomialIdeal_weightedEdgeIdeal K D w) s)
      hsym (minimal_edge_exponent_symbolicPower_of_oddCycle (K := K) hn hDG hw hsink hv s)
    have hreg_sym_eq := Ideal.castelnuovoMumfordReg_eq_quotient_add_one (symbolicPower I s) hsym
      (symbolicPower_weightedEdgeIdeal_ne_bot_of_oddCycle hn hDG w s)
      (symbolicPower_weightedEdgeIdeal_ne_top_of_oddCycle hDG hw hsink hs1)
    have hreg_pow_eq := Ideal.castelnuovoMumfordReg_eq_quotient_add_one (I ^ s) hpow
      (weightedEdgeIdeal_pow_ne_bot_of_oddCycle hn hDG w s)
      (fun htop ↦ weightedEdgeIdeal_ne_top K D w (top_unique (htop ▸ Ideal.pow_le_self (by omega))))
    have hsub_reg :=
      reg_idealSubquotient_symbolicPower_pow_of_oddCycle (K := K) hn hDG hw hsink hne hs
    rw [maxNonTrivialWeight_singleton hsingle, excessWeightSum_singleton hsingle] at hsub_reg
    have hsub_le_quot : TauCeti.castelnuovoMumfordReg (idealSubquotientObj (symbolicPower I s)
          (I ^ s) hsym hpow (pow_le_symbolicPower I s)) ≤
        TauCeti.castelnuovoMumfordReg (Ideal.quotientObj (symbolicPower I s) hsym) := by
      have harith :
          ((s - (n + 1)) * (1 + w v) + 2 * (w v - 1) + 2 * n + 1) + 1 ≤ s * (w v + 1) := by
        have hwv : 2 ≤ w v := by have := hw v; have := mem_nonTrivialVertices_iff.mp hv; omega
        zify [hs, (by omega : 1 ≤ w v)]; nlinarith
      have harithZ : (((s - (n + 1)) * (1 + w v) + 2 * (w v - 1) + 2 * n + 1 : ℕ) : ℤ) + 1 ≤
          ((s * (w v + 1) : ℕ) : ℤ) := by exact_mod_cast harith
      have hge_quot_plus :
          ((((((s - (n + 1)) * (1 + w v) + 2 * (w v - 1) + 2 * n + 1 : ℕ) : ℤ) + 1 : ℤ) :
              WithBot ℤ) : WithTop (WithBot ℤ)) ≤
            TauCeti.castelnuovoMumfordReg (Ideal.quotientObj (symbolicPower I s) hsym) +
              (((1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) := by
        rw [← hreg_sym_eq]
        exact le_trans (WithTop.coe_le_coe.mpr (WithBot.coe_le_coe.mpr harithZ)) hreg_ge
      rw [hsub_reg]
      cases hq : TauCeti.castelnuovoMumfordReg (Ideal.quotientObj (symbolicPower I s) hsym) with
      | top => exact le_top
      | coe r => cases r with
        | bot =>
          exfalso; rw [hq] at hge_quot_plus
          have hbot : (WithTop.some (⊥ : WithBot ℤ) : WithTop (WithBot ℤ)) +
              (((1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) = WithTop.some (⊥ : WithBot ℤ) := rfl
          rw [hbot] at hge_quot_plus
          exact not_le_of_gt (WithTop.coe_lt_coe.mpr (WithBot.bot_lt_coe _)) hge_quot_plus
        | coe z =>
          rw [hq] at hge_quot_plus
          change _ ≤ (((z + 1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) at hge_quot_plus
          have hz := WithBot.coe_le_coe.mp (WithTop.coe_le_coe.mp hge_quot_plus)
          exact WithTop.coe_le_coe.mpr (WithBot.coe_le_coe.mpr (by omega))
    have hquot_le := (TauCeti.castelnuovoMumfordReg_le_max_of_shortExact₂
      (shortExact_shortComplexOfIdealPair (symbolicPower I s) (I ^ s) hsym hpow
        (pow_le_symbolicPower I s))).trans (max_le hsub_le_quot le_rfl)
    rw [hreg_sym_eq, hreg_pow_eq]; exact withTop_withBot_add_one_le hquot_le

end OddCycleSubquotientRegularity

/-! ### 3. Domain-authentic odd-cycle witnesses over `ℚ` -/

section Witnesses

/-- Weighted orientation of `C₅` with two sinks `{1, 3}` of distinct nontrivial weights `3` and `2`:
arcs `0 → 1`, `2 → 1`, `2 → 3`, `4 → 3`, `0 → 4`. -/
def c5TwoSinkDigraph : Digraph (Fin 5) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨
    (u = 4 ∧ v = 3) ∨ (u = 0 ∧ v = 4)

/-- Definitional unfolding of `c5TwoSinkDigraph`. -/
lemma c5TwoSinkDigraph_def :
    c5TwoSinkDigraph = ⟨fun u v : Fin 5 ↦
      (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨
      (u = 4 ∧ v = 3) ∨ (u = 0 ∧ v = 4)⟩ := rfl

/-- Adjacency characterization of `c5TwoSinkDigraph`. -/
@[simp, grind =]
theorem c5TwoSinkDigraph_adj (u v : Fin 5) :
    c5TwoSinkDigraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨
      (u = 4 ∧ v = 3) ∨ (u = 0 ∧ v = 4) := Iff.rfl

/-- Weight profile `(1, 3, 1, 2, 1)` on `Fin 5`. -/
def c5TwoSinkWeights : Fin 5 → ℕ := ![1, 3, 1, 2, 1]

/-- Definitional unfolding of `c5TwoSinkWeights`. -/
lemma c5TwoSinkWeights_def : c5TwoSinkWeights = ![1, 3, 1, 2, 1] := rfl

/-- `c5TwoSinkDigraph` is an orientation of `cycleGraph 5`. -/
theorem isOrientationOf_c5TwoSinkDigraph : c5TwoSinkDigraph.IsOrientationOf (cycleGraph 5) := by
  refine ⟨fun u v h1 h2 ↦ ?_, ?_⟩
  · fin_cases u <;> fin_cases v <;> simp_all
  · ext u v; simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
      c5TwoSinkDigraph_adj, cycleGraph_adj']; fin_cases u <;> fin_cases v <;> decide

/-- On `C₅` with two sinks `{1, 3}` of weights `(3, 2)` over `ℚ`, for `s = 2` symbolic and
ordinary powers agree, and for `s = 3` we have `reg(I^(3)/I^3) = 11` and
`reg(I^(3)) ≤ reg(I^3)`. -/
theorem witness_c5TwoSink_regularity :
    symbolicPower (MvPolynomial.weightedEdgeIdeal ℚ c5TwoSinkDigraph c5TwoSinkWeights) 2 =
      (MvPolynomial.weightedEdgeIdeal ℚ c5TwoSinkDigraph c5TwoSinkWeights) ^ 2 ∧
    TauCeti.castelnuovoMumfordReg (idealSubquotientObj
        (symbolicPower (MvPolynomial.weightedEdgeIdeal ℚ c5TwoSinkDigraph c5TwoSinkWeights) 3)
        ((MvPolynomial.weightedEdgeIdeal ℚ c5TwoSinkDigraph c5TwoSinkWeights) ^ 3)
        (isHomogeneous_symbolicPower_weightedEdgeIdeal c5TwoSinkDigraph c5TwoSinkWeights 3)
        (isHomogeneous_weightedEdgeIdeal_pow c5TwoSinkDigraph c5TwoSinkWeights 3)
        (pow_le_symbolicPower _ 3)) = (((11 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) ∧
    Ideal.castelnuovoMumfordReg
        (symbolicPower (MvPolynomial.weightedEdgeIdeal ℚ c5TwoSinkDigraph c5TwoSinkWeights) 3)
        (isHomogeneous_symbolicPower_weightedEdgeIdeal c5TwoSinkDigraph c5TwoSinkWeights 3) ≤
      Ideal.castelnuovoMumfordReg
        ((MvPolynomial.weightedEdgeIdeal ℚ c5TwoSinkDigraph c5TwoSinkWeights) ^ 3)
        (isHomogeneous_weightedEdgeIdeal_pow c5TwoSinkDigraph c5TwoSinkWeights 3) := by
  have hw : ∀ x : Fin 5, 1 ≤ c5TwoSinkWeights x := fun x ↦ by fin_cases x <;> decide
  have hsink : ∀ x ∈ nonTrivialVertices c5TwoSinkWeights, c5TwoSinkDigraph.IsSink x :=
    fun x hx ↦ by
      fin_cases x
      · exact False.elim (mem_nonTrivialVertices_iff.mp hx rfl)
      · intro y hy; simp [c5TwoSinkDigraph_adj] at hy
      · exact False.elim (mem_nonTrivialVertices_iff.mp hx rfl)
      · intro y hy; simp [c5TwoSinkDigraph_adj] at hy
      · exact False.elim (mem_nonTrivialVertices_iff.mp hx rfl)
  have hne : (nonTrivialVertices c5TwoSinkWeights).Nonempty :=
    ⟨1, mem_nonTrivialVertices_iff.mpr (by decide)⟩
  have hmax : maxNonTrivialWeight c5TwoSinkWeights = 3 := by
    have hfilt : (@Finset.filter (Fin 5) (fun x ↦ x ∈ nonTrivialVertices c5TwoSinkWeights)
        (Classical.decPred _) Finset.univ) = {1, 3} := by
      ext x; fin_cases x <;> simp [c5TwoSinkWeights_def, mem_nonTrivialVertices_iff]
    rw [maxNonTrivialWeight_def, hfilt, Finset.sup_insert, Finset.sup_singleton]; decide
  have hexc : excessWeightSum c5TwoSinkWeights = 3 := by rw [excessWeightSum_eq_univ_sum]; decide
  refine ⟨symbolicPower_weightedEdgeIdeal_eq_pow_of_oddCycle_le (n := 2) (by decide)
      isOrientationOf_c5TwoSinkDigraph hw hsink (by decide), ?_,
    reg_symbolicPower_le_reg_pow_of_oddCycle (n := 2) (by decide)
      isOrientationOf_c5TwoSinkDigraph hw hsink hne 3⟩
  have hreg := reg_idealSubquotient_symbolicPower_pow_of_oddCycle (K := ℚ) (n := 2) (by decide)
    isOrientationOf_c5TwoSinkDigraph hw hsink hne (s := 3) (by decide)
  rwa [hmax, hexc] at hreg

/-- Weighted orientation of `C₃` with single sink `0` of weight `2`: arcs `1 → 0`, `2 → 0`,
`1 → 2`. -/
def c3SingleSinkDigraph : Digraph (Fin 3) where
  Adj u v := (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 2)

/-- Definitional unfolding of `c3SingleSinkDigraph`. -/
lemma c3SingleSinkDigraph_def :
    c3SingleSinkDigraph =
      ⟨fun u v : Fin 3 ↦ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 2)⟩ := rfl

/-- Adjacency characterization of `c3SingleSinkDigraph`. -/
@[simp, grind =]
theorem c3SingleSinkDigraph_adj (u v : Fin 3) :
    c3SingleSinkDigraph.Adj u v ↔
      (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 2) := Iff.rfl

/-- Single-sink weight profile `(2, 1, 1)` on `Fin 3`. -/
def c3SingleSinkWeights : Fin 3 → ℕ := ![2, 1, 1]

/-- Definitional unfolding of `c3SingleSinkWeights`. -/
lemma c3SingleSinkWeights_def : c3SingleSinkWeights = ![2, 1, 1] := rfl

/-- `c3SingleSinkDigraph` is an orientation of `cycleGraph 3`. -/
theorem isOrientationOf_c3SingleSinkDigraph :
    c3SingleSinkDigraph.IsOrientationOf (cycleGraph 3) := by
  refine ⟨fun u v h1 h2 ↦ ?_, ?_⟩
  · fin_cases u <;> fin_cases v <;> simp_all
  · ext u v; simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
      c3SingleSinkDigraph_adj, cycleGraph_adj']; fin_cases u <;> fin_cases v <;> decide

/-- Single-sink equality and subquotient witness on `C₃` with `V⁺ = {0}` and `w 0 = 2` over `ℚ`:
`reg(I^(2)) = reg(I^2)` and `reg(I^(2) / I^2) = 5`. -/
theorem witness_c3SingleSink_regularity :
    Ideal.castelnuovoMumfordReg
        (symbolicPower (MvPolynomial.weightedEdgeIdeal ℚ c3SingleSinkDigraph c3SingleSinkWeights) 2)
        (isHomogeneous_symbolicPower_weightedEdgeIdeal c3SingleSinkDigraph c3SingleSinkWeights 2) =
      Ideal.castelnuovoMumfordReg
        ((MvPolynomial.weightedEdgeIdeal ℚ c3SingleSinkDigraph c3SingleSinkWeights) ^ 2)
        (isHomogeneous_weightedEdgeIdeal_pow c3SingleSinkDigraph c3SingleSinkWeights 2) ∧
    TauCeti.castelnuovoMumfordReg (idealSubquotientObj
        (symbolicPower (MvPolynomial.weightedEdgeIdeal ℚ c3SingleSinkDigraph c3SingleSinkWeights) 2)
        ((MvPolynomial.weightedEdgeIdeal ℚ c3SingleSinkDigraph c3SingleSinkWeights) ^ 2)
        (isHomogeneous_symbolicPower_weightedEdgeIdeal c3SingleSinkDigraph c3SingleSinkWeights 2)
        (isHomogeneous_weightedEdgeIdeal_pow c3SingleSinkDigraph c3SingleSinkWeights 2)
        (pow_le_symbolicPower _ 2)) = (((5 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) := by
  have hw : ∀ x : Fin 3, 1 ≤ c3SingleSinkWeights x := fun x ↦ by fin_cases x <;> decide
  have hsingle : nonTrivialVertices c3SingleSinkWeights = {0} := by
    ext x; fin_cases x <;> simp [c3SingleSinkWeights_def, mem_nonTrivialVertices_iff]
  have hsink : ∀ x ∈ nonTrivialVertices c3SingleSinkWeights, c3SingleSinkDigraph.IsSink x := by
    intro x hx; rw [hsingle, Set.mem_singleton_iff] at hx; subst hx
    intro y hy; simp [c3SingleSinkDigraph_adj] at hy
  refine ⟨reg_symbolicPower_eq_reg_pow_of_oddCycle_singleton (n := 1) (by decide)
      isOrientationOf_c3SingleSinkDigraph hw hsink hsingle 2, ?_⟩
  have hreg := reg_idealSubquotient_symbolicPower_pow_of_oddCycle (K := ℚ) (n := 1) (by decide)
    isOrientationOf_c3SingleSinkDigraph hw hsink ⟨0, hsingle ▸ Set.mem_singleton 0⟩ (s := 2)
    (by decide)
  rwa [maxNonTrivialWeight_singleton hsingle, excessWeightSum_singleton hsingle] at hreg

end Witnesses

end Papers.arxiv_2006_16748
