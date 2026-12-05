module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. P. McCarthy, "The Ergodic Theorem for
   Random Walks on Finite Quantum Groups", arXiv:2004.01234 (v2),
   https://arxiv.org/abs/2004.01234, DOI: https://doi.org/10.1080/00927872.2021.1908551.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.PureState
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2004_01234.Irreducibility
public import Papers.arxiv_2004_01234.SpectralAndDuals

/-!
# Coset Subalgebras and Pure-State Random Walks

This module formalizes Section 4.3.1 (*Pure States*) of J. P. McCarthy, *"The Ergodic Theorem for
Random Walks on Finite Quantum Groups"*, `arXiv:2004.01234v2` (Comm. Algebra 49:9, 2021,
3850--3871), under standard Lean axioms.

Section 4.3.1 defines Wang's left and right coset $*$-subalgebras $F(G/H)$ and $F(H \backslash G)$
and normal quantum subgroup homomorphisms (`IsNormalQuantumSubgroupHom`), verifies normality of
the trivial counit subgroup $\varepsilon : F(G) \to \mathbb{C}$ with
$F(G/\{e\}) = F(G) = F(\{e\}\backslash G)$, constructs pure-state ergodic random walks on
$\widehat{S_3}$ from its two-dimensional irreducible unitary representation (both in the real
orthonormal basis `symmThreeIrrepPureState` and in the complex unitary basis `symmThreeV2PureState`
matching `main.tex:732` once the omitted imaginary unit $i$ in $e^{\mp 5\pi i/6}$ is restored),
and documents the missing-$i$ typo at `main.tex:732`. Support-inclusion convolution monotonicity
on `GroupFunctionAlgebra G` is included as a supporting result.

## Main declarations

- `Papers.arxiv_2004_01234.stateSupportProj_conv_mono_groupFunctionAlgebra`,
  `Papers.arxiv_2004_01234.stateSupportProj_convPow_mono_groupFunctionAlgebra`: classical
  support-projection monotonicity under convolution and convolution powers.
- `Papers.arxiv_2004_01234.leftCosetSubalgebra`,
  `Papers.arxiv_2004_01234.rightCosetSubalgebra`,
  `Papers.arxiv_2004_01234.IsNormalQuantumSubgroupHom`,
  `Papers.arxiv_2004_01234.isNormalQuantumSubgroupHom_counit`: Wang's left/right coset
  $*$-subalgebras, normal quantum subgroups, and normality of the trivial subgroup.
- `Papers.arxiv_2004_01234.symmThreeV2PrintedPureStateFn`,
  `Papers.arxiv_2004_01234.symmThreeV2PrintedPureState_not_mem_stateSpace`: verification that the
  literal real exponents $e^{\mp 5\pi/6}$ in `main.tex:732` fail Hermiticity due to the omitted
  imaginary unit $i$.
- `Papers.arxiv_2004_01234.vectorStateOfRep`,
  `Papers.arxiv_2004_01234.vectorStateOfRep_mem_stateSpace`,
  `Papers.arxiv_2004_01234.vectorStateOfRep_mem_extremePoints`: vector states of unital
  $*$-representations and pure-state extremality for surjective representations.
- `Papers.arxiv_2004_01234.symmThreeStdStarAlgHom`, `Papers.arxiv_2004_01234.symmThreeXi`,
  `Papers.arxiv_2004_01234.symmThreeIrrepPureState`,
  `Papers.arxiv_2004_01234.surjective_symmThreeStdStarAlgHom`,
  `Papers.arxiv_2004_01234.isIrreducible_symmThreeStdStarAlgHom`,
  `Papers.arxiv_2004_01234.symmThreeIrrepPureState_mem_extremePoints`,
  `Papers.arxiv_2004_01234.isErgodicWalk_symmThreeIrrepPureState`,
  `Papers.arxiv_2004_01234.symmThreeV2Xi`, `Papers.arxiv_2004_01234.symmThreeV2PureState`,
  `Papers.arxiv_2004_01234.symmThreeV2PureState_mem_extremePoints`,
  `Papers.arxiv_2004_01234.symmThreeV2PureState_single_eval`,
  `Papers.arxiv_2004_01234.isErgodicWalk_symmThreeV2PureState`: pure-state ergodic random walks on
  $\widehat{S_3}$.

## Source correspondence

- `main.tex` (`arXiv:2004.01234v2`):
  - §4.3.1 (`main.tex:716-733`): `leftCosetSubalgebra`, `rightCosetSubalgebra`,
    `IsNormalQuantumSubgroupHom`, `leftCosetSubalgebra_counit_eq_top`,
    `rightCosetSubalgebra_counit_eq_top`, `isNormalQuantumSubgroupHom_counit`,
    `symmThreeV2PrintedPureStateFn`, `symmThreeV2PrintedPureState_not_mem_stateSpace`,
    `vectorStateOfRep`, `vectorStateOfRep_mem_stateSpace`, `vectorStateOfRep_mem_extremePoints`,
    `symmThreeStdMat`, `symmThreeStdStarAlgHom`, `symmThreeXi`, `norm_symmThreeXi`,
    `symmThreeIrrepPureState`, `surjective_symmThreeStdStarAlgHom`,
    `isIrreducible_symmThreeStdStarAlgHom`, `symmThreeIrrepPureState_mem_extremePoints`,
    `isErgodicWalk_symmThreeIrrepPureState`, `symmThreeV2Xi`, `symmThreeV2PureState`,
    `symmThreeV2PureState_mem_extremePoints`, `symmThreeV2PureState_single_eval`,
    `isErgodicWalk_symmThreeV2PureState`, plus supporting classical monotonicity lemmas
    `stateSupportProj_conv_mono_groupFunctionAlgebra` and
    `stateSupportProj_convPow_mono_groupFunctionAlgebra`.

## Formalization notes

- Section 4.3.1 (`main.tex:732`): the displayed expansion of the $\widehat{S_3}$ pure state prints
  $e^{-5\pi/6}/\sqrt{3}\,\delta_{(123)} + e^{5\pi/6}/\sqrt{3}\,\delta_{(132)}$, omitting the
  imaginary unit $i$ in the exponents. Without $i$, the two real coefficients are unequal and the
  functional fails $\varphi(x^*) = \overline{\varphi(x)}$
  (`symmThreeV2PrintedPureState_not_mem_stateSpace`). Restoring $i$ yields the exact matrix
  coefficients of `symmThreeV2PureState` (`symmThreeV2PureState_single_eval`), which is pure and
  ergodic (`symmThreeV2PureState_mem_extremePoints`, `isErgodicWalk_symmThreeV2PureState`), as is
  the real-basis vector state `symmThreeIrrepPureState`.
-/

public section
noncomputable section

namespace Papers.arxiv_2004_01234

open Coalgebra Filter HopfAlgebra Topology
open scoped CStarAlgebra ComplexOrder InnerProductSpace Matrix MonoidAlgebra Pointwise
  TensorProduct

/-! ### Section 4.3.1: Classical Support Monotonicity and Wang's Coset Subalgebras -/

section ClassicalSupportMonotonicity

variable {G : Type*} [Group G] [Fintype G]

omit [Fintype G] in
private lemma set_pow_subset_pow {S T : Set G} (h : S ⊆ T) (k : ℕ) : S ^ k ⊆ T ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', pow_succ']
      exact Set.mul_subset_mul h ih

/-- On `GroupFunctionAlgebra G`, support-projection inclusion is monotone under state
convolution: if $p_\nu \le p_\mu$ and $p_{\nu'} \le p_{\mu'}$, then
$p_{\nu \star \nu'} \le p_{\mu \star \mu'}$. -/
theorem stateSupportProj_conv_mono_groupFunctionAlgebra
    {ν μ ν' μ' : WeakDual ℂ (GroupFunctionAlgebra G)}
    (hν : ν ∈ TauCeti.stateSpace (GroupFunctionAlgebra G))
    (hμ : μ ∈ TauCeti.stateSpace (GroupFunctionAlgebra G))
    (hν' : ν' ∈ TauCeti.stateSpace (GroupFunctionAlgebra G))
    (hμ' : μ' ∈ TauCeti.stateSpace (GroupFunctionAlgebra G))
    (h1 : stateSupportProj hν ≤ stateSupportProj hμ)
    (h2 : stateSupportProj hν' ≤ stateSupportProj hμ') :
    stateSupportProj (WeakDual.conv_mem_stateSpace hν hν') ≤
      stateSupportProj (WeakDual.conv_mem_stateSpace hμ hμ') := by
  simp only [stateSupportProj_def, GroupFunctionAlgebra.supportProjection_eq_indicatorProj,
    GroupFunctionAlgebra.indicatorProj_le_indicatorProj_iff] at h1 h2 ⊢
  rw [support_conv_groupFunctionAlgebra hν hν', support_conv_groupFunctionAlgebra hμ hμ']
  exact Set.mul_subset_mul h1 h2

/-- On `GroupFunctionAlgebra G`, support-projection inclusion $p_\nu \le p_\mu$ implies
$p_{\nu^{\star k}} \le p_{\mu^{\star k}}$ for every $k \in \mathbb{N}$. -/
theorem stateSupportProj_convPow_mono_groupFunctionAlgebra
    {ν μ : WeakDual ℂ (GroupFunctionAlgebra G)}
    (hν : ν ∈ TauCeti.stateSpace (GroupFunctionAlgebra G))
    (hμ : μ ∈ TauCeti.stateSpace (GroupFunctionAlgebra G))
    (h : stateSupportProj hν ≤ stateSupportProj hμ) (k : ℕ) :
    stateSupportProj (ν.convPow_mem_stateSpace hν k) ≤
      stateSupportProj (μ.convPow_mem_stateSpace hμ k) := by
  simp only [stateSupportProj_def, GroupFunctionAlgebra.supportProjection_eq_indicatorProj,
    GroupFunctionAlgebra.indicatorProj_le_indicatorProj_iff,
    support_convPow_groupFunctionAlgebra hν k,
    support_convPow_groupFunctionAlgebra hμ k] at h ⊢
  exact set_pow_subset_pow h k

end ClassicalSupportMonotonicity

section CosetSubalgebras

variable {A B : Type*} [CStarHopfAlgebra A] [CStarHopfAlgebra B]

private lemma map_id_lTensor_mul (π_hom : A →⋆ₐ[ℂ] B) (x y : A ⊗[ℂ] A) :
    TensorProduct.map LinearMap.id π_hom.toLinearMap (x * y) =
      TensorProduct.map LinearMap.id π_hom.toLinearMap x *
        TensorProduct.map LinearMap.id π_hom.toLinearMap y := by
  change (Algebra.TensorProduct.map (AlgHom.id ℂ A) π_hom.toAlgHom) (x * y) =
    (Algebra.TensorProduct.map (AlgHom.id ℂ A) π_hom.toAlgHom) x *
      (Algebra.TensorProduct.map (AlgHom.id ℂ A) π_hom.toAlgHom) y
  exact map_mul _ x y

private lemma map_rTensor_id_mul (π_hom : A →⋆ₐ[ℂ] B) (x y : A ⊗[ℂ] A) :
    TensorProduct.map π_hom.toLinearMap LinearMap.id (x * y) =
      TensorProduct.map π_hom.toLinearMap LinearMap.id x *
        TensorProduct.map π_hom.toLinearMap LinearMap.id y := by
  change (Algebra.TensorProduct.map π_hom.toAlgHom (AlgHom.id ℂ A)) (x * y) =
    (Algebra.TensorProduct.map π_hom.toAlgHom (AlgHom.id ℂ A)) x *
      (Algebra.TensorProduct.map π_hom.toAlgHom (AlgHom.id ℂ A)) y
  exact map_mul _ x y

private lemma map_id_lTensor_star (π_hom : A →⋆ₐ[ℂ] B) (x : A ⊗[ℂ] A) :
    TensorProduct.map LinearMap.id π_hom.toLinearMap (star x) =
      star (TensorProduct.map LinearMap.id π_hom.toLinearMap x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
      rw [TensorProduct.star_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
        TensorProduct.star_tmul, LinearMap.id_apply, LinearMap.id_apply,
        AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, StarAlgHom.coe_toAlgHom, map_star]
  | add x y hx hy => rw [star_add, map_add, hx, hy, map_add, star_add]

private lemma map_rTensor_id_star (π_hom : A →⋆ₐ[ℂ] B) (x : A ⊗[ℂ] A) :
    TensorProduct.map π_hom.toLinearMap LinearMap.id (star x) =
      star (TensorProduct.map π_hom.toLinearMap LinearMap.id x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
      rw [TensorProduct.star_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
        TensorProduct.star_tmul, LinearMap.id_apply, LinearMap.id_apply,
        AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, StarAlgHom.coe_toAlgHom, map_star]
  | add x y hx hy => rw [star_add, map_add, hx, hy, map_add, star_add]

/-- Wang's left coset $*$-subalgebra $F(G/H) = \{f \in F(G) \mid (I \otimes \pi)\Delta(f) =
f \otimes 1_{F(H)}\}$ associated with a quantum subgroup homomorphism $\pi : F(G) \to F(H)$. -/
def leftCosetSubalgebra (π_hom : A →⋆ₐ[ℂ] B) : StarSubalgebra ℂ A where
  carrier := {f : A |
    TensorProduct.map LinearMap.id π_hom.toLinearMap (Coalgebra.comul (R := ℂ) f) =
      f ⊗ₜ[ℂ] (1 : B)}
  mul_mem' {a b} ha hb := by
    change TensorProduct.map LinearMap.id π_hom.toLinearMap
      (Coalgebra.comul (R := ℂ) (a * b)) = _
    rw [Bialgebra.comul_mul, map_id_lTensor_mul, ha, hb,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  one_mem' := by
    change TensorProduct.map LinearMap.id π_hom.toLinearMap
      (Coalgebra.comul (R := ℂ) (1 : A)) = _
    rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul,
      LinearMap.id_apply, AlgHom.toLinearMap_apply, StarAlgHom.coe_toAlgHom, map_one]
  add_mem' {a b} ha hb := by
    change TensorProduct.map LinearMap.id π_hom.toLinearMap
      (Coalgebra.comul (R := ℂ) (a + b)) = _
    rw [map_add, map_add, ha, hb, TensorProduct.add_tmul]
  zero_mem' := by
    change TensorProduct.map LinearMap.id π_hom.toLinearMap
      (Coalgebra.comul (R := ℂ) (0 : A)) = _
    rw [map_zero, map_zero, TensorProduct.zero_tmul]
  algebraMap_mem' c := by
    change TensorProduct.map LinearMap.id π_hom.toLinearMap
      (Coalgebra.comul (R := ℂ) (algebraMap ℂ A c)) = _
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, Bialgebra.comul_one,
      Algebra.TensorProduct.one_def, TensorProduct.map_tmul, LinearMap.id_apply,
      AlgHom.toLinearMap_apply, StarAlgHom.coe_toAlgHom, map_one, TensorProduct.smul_tmul']
  star_mem' {a} ha := by
    change TensorProduct.map LinearMap.id π_hom.toLinearMap
      (Coalgebra.comul (R := ℂ) (star a)) = _
    rw [TauCeti.StarCoalgebra.comul_star, map_id_lTensor_star, ha, TensorProduct.star_tmul,
      star_one]

/-- Membership characterization for Wang's left coset $*$-subalgebra `leftCosetSubalgebra`. -/
@[simp, grind =]
theorem mem_leftCosetSubalgebra_iff {π_hom : A →⋆ₐ[ℂ] B} {f : A} :
    f ∈ leftCosetSubalgebra π_hom ↔
      TensorProduct.map LinearMap.id π_hom.toLinearMap (Coalgebra.comul (R := ℂ) f) =
        f ⊗ₜ[ℂ] (1 : B) := Iff.rfl

/-- Definitional carrier formula for `leftCosetSubalgebra`. -/
theorem leftCosetSubalgebra_def (π_hom : A →⋆ₐ[ℂ] B) :
    (leftCosetSubalgebra π_hom : Set A) =
      {f : A | TensorProduct.map LinearMap.id π_hom.toLinearMap (Coalgebra.comul (R := ℂ) f) =
        f ⊗ₜ[ℂ] (1 : B)} :=
  Set.ext fun _ ↦ mem_leftCosetSubalgebra_iff

/-- Wang's right coset $*$-subalgebra
$F(H \backslash G) = \{f \in F(G) \mid (\pi \otimes I)\Delta(f) = 1_{F(H)} \otimes f\}$
associated with a quantum subgroup homomorphism $\pi : F(G) \to F(H)$. -/
def rightCosetSubalgebra (π_hom : A →⋆ₐ[ℂ] B) : StarSubalgebra ℂ A where
  carrier := {f : A |
    TensorProduct.map π_hom.toLinearMap LinearMap.id (Coalgebra.comul (R := ℂ) f) =
      (1 : B) ⊗ₜ[ℂ] f}
  mul_mem' {a b} ha hb := by
    change TensorProduct.map π_hom.toLinearMap LinearMap.id
      (Coalgebra.comul (R := ℂ) (a * b)) = _
    rw [Bialgebra.comul_mul, map_rTensor_id_mul, ha, hb,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  one_mem' := by
    change TensorProduct.map π_hom.toLinearMap LinearMap.id
      (Coalgebra.comul (R := ℂ) (1 : A)) = _
    rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul,
      LinearMap.id_apply, AlgHom.toLinearMap_apply, StarAlgHom.coe_toAlgHom, map_one]
  add_mem' {a b} ha hb := by
    change TensorProduct.map π_hom.toLinearMap LinearMap.id
      (Coalgebra.comul (R := ℂ) (a + b)) = _
    rw [map_add, map_add, ha, hb, TensorProduct.tmul_add]
  zero_mem' := by
    change TensorProduct.map π_hom.toLinearMap LinearMap.id
      (Coalgebra.comul (R := ℂ) (0 : A)) = _
    rw [map_zero, map_zero, TensorProduct.tmul_zero]
  algebraMap_mem' c := by
    change TensorProduct.map π_hom.toLinearMap LinearMap.id
      (Coalgebra.comul (R := ℂ) (algebraMap ℂ A c)) = _
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, Bialgebra.comul_one,
      Algebra.TensorProduct.one_def, TensorProduct.map_tmul, LinearMap.id_apply,
      AlgHom.toLinearMap_apply, StarAlgHom.coe_toAlgHom, map_one, TensorProduct.tmul_smul]
  star_mem' {a} ha := by
    change TensorProduct.map π_hom.toLinearMap LinearMap.id
      (Coalgebra.comul (R := ℂ) (star a)) = _
    rw [TauCeti.StarCoalgebra.comul_star, map_rTensor_id_star, ha, TensorProduct.star_tmul,
      star_one]

/-- Membership characterization for Wang's right coset $*$-subalgebra `rightCosetSubalgebra`. -/
@[simp, grind =]
theorem mem_rightCosetSubalgebra_iff {π_hom : A →⋆ₐ[ℂ] B} {f : A} :
    f ∈ rightCosetSubalgebra π_hom ↔
      TensorProduct.map π_hom.toLinearMap LinearMap.id (Coalgebra.comul (R := ℂ) f) =
        (1 : B) ⊗ₜ[ℂ] f := Iff.rfl

/-- Definitional carrier formula for `rightCosetSubalgebra`. -/
theorem rightCosetSubalgebra_def (π_hom : A →⋆ₐ[ℂ] B) :
    (rightCosetSubalgebra π_hom : Set A) =
      {f : A | TensorProduct.map π_hom.toLinearMap LinearMap.id (Coalgebra.comul (R := ℂ) f) =
        (1 : B) ⊗ₜ[ℂ] f} :=
  Set.ext fun _ ↦ mem_rightCosetSubalgebra_iff

/-- Wang's normality condition for a quantum subgroup homomorphism $\pi : F(G) \to F(H)$:
$\pi$ is a quantum subgroup homomorphism and its left and right coset subalgebras coincide
($F(G/H) = F(H \backslash G)$). -/
def IsNormalQuantumSubgroupHom (π_hom : A →⋆ₐ[ℂ] B) : Prop :=
  IsQuantumSubgroupHom π_hom ∧ leftCosetSubalgebra π_hom = rightCosetSubalgebra π_hom

/-- Equivalence characterization of `IsNormalQuantumSubgroupHom`. -/
@[simp, grind =]
theorem isNormalQuantumSubgroupHom_iff {π_hom : A →⋆ₐ[ℂ] B} :
    IsNormalQuantumSubgroupHom π_hom ↔
      IsQuantumSubgroupHom π_hom ∧ leftCosetSubalgebra π_hom = rightCosetSubalgebra π_hom :=
  Iff.rfl

/-- Definitional unfolding of `IsNormalQuantumSubgroupHom`. -/
theorem isNormalQuantumSubgroupHom_def (π_hom : A →⋆ₐ[ℂ] B) :
    IsNormalQuantumSubgroupHom π_hom =
      (IsQuantumSubgroupHom π_hom ∧ leftCosetSubalgebra π_hom = rightCosetSubalgebra π_hom) :=
  propext isNormalQuantumSubgroupHom_iff

private lemma counitStarAlgHom_toLinearMap_eq :
    (CStarHopfAlgebra.counitStarAlgHom A).toLinearMap = Coalgebra.counit (R := ℂ) :=
  LinearMap.ext CStarHopfAlgebra.counitStarAlgHom_apply

/-- Every element of $F(G)$ lies in the left coset subalgebra $F(G/\{e\})$ of the trivial
quantum subgroup $\varepsilon : F(G) \to \mathbb{C}$. -/
theorem leftCosetSubalgebra_counit_eq_top :
    leftCosetSubalgebra (CStarHopfAlgebra.counitStarAlgHom A) = ⊤ := by
  ext f; simp only [StarSubalgebra.mem_top, iff_true, mem_leftCosetSubalgebra_iff,
    counitStarAlgHom_toLinearMap_eq]
  exact Coalgebra.lTensor_counit_comul f

/-- Every element of $F(G)$ lies in the right coset subalgebra $F(\{e\}\backslash G)$ of the
trivial quantum subgroup $\varepsilon : F(G) \to \mathbb{C}$. -/
theorem rightCosetSubalgebra_counit_eq_top :
    rightCosetSubalgebra (CStarHopfAlgebra.counitStarAlgHom A) = ⊤ := by
  ext f; simp only [StarSubalgebra.mem_top, iff_true, mem_rightCosetSubalgebra_iff,
    counitStarAlgHom_toLinearMap_eq]
  exact Coalgebra.rTensor_counit_comul f

/-- The trivial subgroup $\varepsilon : F(G) \to \mathbb{C}$ is a normal quantum subgroup of
every compact/finite quantum group $G$. -/
theorem isNormalQuantumSubgroupHom_counit :
    IsNormalQuantumSubgroupHom (CStarHopfAlgebra.counitStarAlgHom A) := by
  rw [isNormalQuantumSubgroupHom_iff, isQuantumSubgroupHom_iff]
  refine ⟨⟨fun c ↦ ⟨c • (1 : A), ?_⟩, fun a ↦ ?_⟩,
    leftCosetSubalgebra_counit_eq_top.trans rightCosetSubalgebra_counit_eq_top.symm⟩
  · rw [CStarHopfAlgebra.counitStarAlgHom_apply, map_smul, Bialgebra.counit_one, smul_eq_mul,
      mul_one]
  · rw [CStarHopfAlgebra.counitStarAlgHom_apply, counitStarAlgHom_toLinearMap_eq]
    calc Coalgebra.comul (R := ℂ) (Coalgebra.counit (R := ℂ) a)
        = Coalgebra.comul (R := ℂ) (Coalgebra.counit (R := ℂ) a • (1 : ℂ)) := by
            rw [smul_eq_mul, mul_one]
      _ = (Coalgebra.counit (R := ℂ) a) ⊗ₜ[ℂ] (1 : ℂ) := by
            rw [map_smul, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
              TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      _ = LinearMap.rTensor ℂ (Coalgebra.counit (R := ℂ))
            (LinearMap.lTensor A (Coalgebra.counit (R := ℂ)) (Coalgebra.comul (R := ℂ) a)) := by
            rw [Coalgebra.lTensor_counit_comul, LinearMap.rTensor_tmul]
      _ = TensorProduct.map (Coalgebra.counit (R := ℂ)) (Coalgebra.counit (R := ℂ))
            (Coalgebra.comul (R := ℂ) a) := by
            rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor]

end CosetSubalgebras

/-! ### Section 4.3.1: Pure-State Ergodic Walk on $\widehat{S_3}$ -/

section SymmThreePureState

/-- The 3-cycle $(0\ 1\ 2)$ in $S_3 = \mathrm{Equiv.Perm}\ (\mathrm{Fin}\ 3)$. -/
def symmThreeCycle012 : Equiv.Perm (Fin 3) :=
  Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2

/-- The inverse 3-cycle $(0\ 2\ 1)$ in $S_3 = \mathrm{Equiv.Perm}\ (\mathrm{Fin}\ 3)$. -/
def symmThreeCycle021 : Equiv.Perm (Fin 3) :=
  Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1

private lemma symmThree_perm_cases (σ : Equiv.Perm (Fin 3)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 1 2 ∨ σ = Equiv.swap 0 2 ∨
      σ = symmThreeCycle012 ∨ σ = symmThreeCycle021 := by
  revert σ; decide

/-- The literal $\widehat{S_3}$ coefficient expansion displayed at `main.tex:732`:
$u = \delta_e + \frac{2\sqrt{2}}{3}\delta_{(12)} - \frac{\sqrt{2}}{3}\delta_{(23)}
- \frac{\sqrt{2}}{3}\delta_{(13)} + \frac{e^{-5\pi/6}}{\sqrt{3}}\delta_{(123)}
+ \frac{e^{5\pi/6}}{\sqrt{3}}\delta_{(132)}$, omitting the imaginary unit $i$ in the two
exponential factors. -/
def symmThreeV2PrintedPureStateFn (σ : Equiv.Perm (Fin 3)) : ℂ :=
  if σ = 1 then 1
  else if σ = Equiv.swap 0 1 then (((2 * Real.sqrt 2 / 3 : ℝ)) : ℂ)
  else if σ = Equiv.swap 1 2 then (((-Real.sqrt 2 / 3 : ℝ)) : ℂ)
  else if σ = Equiv.swap 0 2 then (((-Real.sqrt 2 / 3 : ℝ)) : ℂ)
  else if σ = symmThreeCycle012 then
    (((Real.exp (-5 * Real.pi / 6) / Real.sqrt 3 : ℝ)) : ℂ)
  else if σ = symmThreeCycle021 then
    (((Real.exp (5 * Real.pi / 6) / Real.sqrt 3 : ℝ)) : ℂ)
  else 0

/-- Definitional unfolding of `symmThreeV2PrintedPureStateFn`. -/
theorem symmThreeV2PrintedPureStateFn_def :
    symmThreeV2PrintedPureStateFn = fun σ : Equiv.Perm (Fin 3) ↦
      if σ = 1 then 1
      else if σ = Equiv.swap 0 1 then (((2 * Real.sqrt 2 / 3 : ℝ)) : ℂ)
      else if σ = Equiv.swap 1 2 then (((-Real.sqrt 2 / 3 : ℝ)) : ℂ)
      else if σ = Equiv.swap 0 2 then (((-Real.sqrt 2 / 3 : ℝ)) : ℂ)
      else if σ = symmThreeCycle012 then
        (((Real.exp (-5 * Real.pi / 6) / Real.sqrt 3 : ℝ)) : ℂ)
      else if σ = symmThreeCycle021 then
        (((Real.exp (5 * Real.pi / 6) / Real.sqrt 3 : ℝ)) : ℂ)
      else 0 := by
  rfl

/-- Pointwise evaluation formula for `symmThreeV2PrintedPureStateFn`. -/
@[simp, grind =]
theorem symmThreeV2PrintedPureStateFn_apply (σ : Equiv.Perm (Fin 3)) :
    symmThreeV2PrintedPureStateFn σ =
      if σ = 1 then 1
      else if σ = Equiv.swap 0 1 then (((2 * Real.sqrt 2 / 3 : ℝ)) : ℂ)
      else if σ = Equiv.swap 1 2 then (((-Real.sqrt 2 / 3 : ℝ)) : ℂ)
      else if σ = Equiv.swap 0 2 then (((-Real.sqrt 2 / 3 : ℝ)) : ℂ)
      else if σ = symmThreeCycle012 then
        (((Real.exp (-5 * Real.pi / 6) / Real.sqrt 3 : ℝ)) : ℂ)
      else if σ = symmThreeCycle021 then
        (((Real.exp (5 * Real.pi / 6) / Real.sqrt 3 : ℝ)) : ℂ)
      else 0 := by
  rfl

/-- Without the omitted imaginary unit $i$ in $e^{\mp 5\pi i/6}$ at `main.tex:732`, the literal
functional `MonoidAlgebra.posDefFunctional symmThreeV2PrintedPureStateFn` fails Hermiticity
$\varphi(x^*) = \overline{\varphi(x)}$ on $x = \delta_{(123)}$ (since $(123)^{-1} = (132)$ while
$e^{5\pi/6}/\sqrt{3} \neq e^{-5\pi/6}/\sqrt{3}$) and therefore is not a state. -/
theorem symmThreeV2PrintedPureState_not_mem_stateSpace :
    MonoidAlgebra.posDefFunctional symmThreeV2PrintedPureStateFn ∉
      TauCeti.stateSpace (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) := by
  intro hmem
  have hpos : (MonoidAlgebra.posDefFunctional symmThreeV2PrintedPureStateFn).IsPositive :=
    WeakDual.isPositive_of_mem_stateSpace hmem
  have hstar := hpos.map_star (MonoidAlgebra.single symmThreeCycle012 (1 : ℂ))
  have hinv : symmThreeCycle012⁻¹ = symmThreeCycle021 := by decide
  rw [MonoidAlgebra.star_single_group, star_one, hinv, MonoidAlgebra.posDefFunctional_single,
    MonoidAlgebra.posDefFunctional_single, one_mul, one_mul] at hstar
  have h1 : symmThreeCycle012 ≠ 1 ∧ symmThreeCycle012 ≠ Equiv.swap 0 1 ∧
      symmThreeCycle012 ≠ Equiv.swap 1 2 ∧ symmThreeCycle012 ≠ Equiv.swap 0 2 := by decide
  have h2 : symmThreeCycle021 ≠ 1 ∧ symmThreeCycle021 ≠ Equiv.swap 0 1 ∧
      symmThreeCycle021 ≠ Equiv.swap 1 2 ∧ symmThreeCycle021 ≠ Equiv.swap 0 2 ∧
      symmThreeCycle021 ≠ symmThreeCycle012 := by decide
  have hval1 : symmThreeV2PrintedPureStateFn symmThreeCycle012 =
      (((Real.exp (-5 * Real.pi / 6) / Real.sqrt 3 : ℝ)) : ℂ) := by
    simp [symmThreeV2PrintedPureStateFn_apply, h1]
  have hval2 : symmThreeV2PrintedPureStateFn symmThreeCycle021 =
      (((Real.exp (5 * Real.pi / 6) / Real.sqrt 3 : ℝ)) : ℂ) := by
    simp [symmThreeV2PrintedPureStateFn_apply, h2]
  rw [hval1, hval2, Complex.star_def, Complex.conj_ofReal] at hstar
  have hreal : Real.exp (5 * Real.pi / 6) / Real.sqrt 3 =
      Real.exp (-5 * Real.pi / 6) / Real.sqrt 3 := Complex.ofReal_injective hstar
  have hexp : Real.exp (5 * Real.pi / 6) = Real.exp (-5 * Real.pi / 6) :=
    (div_left_inj₀ (Real.sqrt_ne_zero'.mpr (by norm_num))).mp hreal
  have hlt : -5 * Real.pi / 6 < 5 * Real.pi / 6 := by linarith [Real.pi_pos]
  exact ne_of_gt (Real.exp_strictMono hlt) hexp

/-- Vector functional $a \mapsto \langle \xi, \pi(a)\xi \rangle_{\mathbb{C}}$ induced by a unital
$*$-representation $\pi : A \to^* (H \to_L[\mathbb{C}] H)$ and a vector $\xi \in H$. -/
def vectorStateOfRep {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) :
    WeakDual ℂ A :=
  StrongDual.toWeakDual
    (LinearMap.mkContinuous
      { toFun := fun a ↦ ⟪ξ, π a ξ⟫_ℂ
        map_add' := fun a b ↦ by simp [map_add]
        map_smul' := fun c a ↦ by simp [map_smul] }
      (‖ξ‖ ^ 2) fun a ↦ by
        calc ‖⟪ξ, π a ξ⟫_ℂ‖ ≤ ‖ξ‖ * ‖π a ξ‖ := norm_inner_le_norm _ _
          _ ≤ ‖ξ‖ * (‖π a‖ * ‖ξ‖) :=
              mul_le_mul_of_nonneg_left ((π a).le_opNorm ξ) (norm_nonneg _)
          _ ≤ ‖ξ‖ * (‖a‖ * ‖ξ‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right
                  (NonUnitalStarAlgHom.norm_apply_le π.toNonUnitalStarAlgHom a)
                  (norm_nonneg _)) (norm_nonneg _)
          _ = ‖ξ‖ ^ 2 * ‖a‖ := by ring)

/-- Evaluation formula `(vectorStateOfRep π ξ) a = ⟪ξ, π a ξ⟫_ℂ`. -/
@[simp, grind =]
theorem vectorStateOfRep_apply {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (a : A) :
    vectorStateOfRep π ξ a = ⟪ξ, π a ξ⟫_ℂ := by
  simp [vectorStateOfRep]

/-- When $\xi \in H$ is a unit vector, `vectorStateOfRep π ξ` belongs to `TauCeti.stateSpace A`. -/
theorem vectorStateOfRep_mem_stateSpace {A H : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {ξ : H} (hξ : ‖ξ‖ = 1) :
    vectorStateOfRep π ξ ∈ TauCeti.stateSpace A := by
  rw [TauCeti.mem_stateSpace_iff_map_one]
  refine ⟨fun a ha ↦ ?_, ?_⟩
  · obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
    rw [vectorStateOfRep_apply, map_mul, map_star, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]
    simp
  · rw [vectorStateOfRep_apply, map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K, hξ]
    norm_num

/-- Every unit-vector state $a \mapsto \langle \xi, \pi(a)\xi \rangle_{\mathbb{C}}$ of a
surjective unital $*$-representation $\pi : A \to^* (H \to_L[\mathbb{C}] H)$ is a pure state
(`∈ Set.extremePoints ℝ (TauCeti.stateSpace A)`). -/
theorem vectorStateOfRep_mem_extremePoints {A H : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Surjective π) {ξ : H} (hξ : ‖ξ‖ = 1) :
    vectorStateOfRep π ξ ∈ Set.extremePoints ℝ (TauCeti.stateSpace A) := by
  let ω := vectorStateOfRep π ξ
  have hω_mem : ω ∈ TauCeti.stateSpace A := vectorStateOfRep_mem_stateSpace π hξ
  refine ⟨hω_mem, fun φ₁ hφ₁ φ₂ hφ₂ ⟨u, v, hu, hv, _, hcomb⟩ ↦ ?_⟩
  let P : H →L[ℂ] H := InnerProductSpace.rankOne ℂ ξ ξ
  have hP_apply (w : H) : P w = ⟪ξ, w⟫_ℂ • ξ := InnerProductSpace.rankOne_apply ξ ξ w
  have hξ_inner : ⟪ξ, ξ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hξ]; norm_num
  have hPξ : P ξ = ξ := by rw [hP_apply, hξ_inner, one_smul]
  have hP_proj : P.adjoint = P ∧ P ∘L P = P := by
    refine ⟨?_, ?_⟩
    · ext w
      refine ext_inner_left ℂ fun z ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_right, hP_apply, hP_apply, inner_smul_left,
        inner_smul_right, inner_conj_symm, mul_comm]
    · ext w
      rw [ContinuousLinearMap.comp_apply, hP_apply, hP_apply, inner_smul_right, hξ_inner, mul_one]
  obtain ⟨b, hb⟩ := hπ (1 - P)
  let q : A := star b * b
  have hπq : π q = 1 - P := by
    rw [map_mul, map_star, hb, star_sub, star_one, ContinuousLinearMap.star_eq_adjoint, hP_proj.1]
    ext w
    have hP2 : P (P w) = P w := by
      rw [← ContinuousLinearMap.comp_apply, hP_proj.2]
    simp [mul_apply_eq_comp, sub_apply, one_apply_eq_self, hP2]
  have hωq : ω q = 0 := by
    rw [vectorStateOfRep_apply, hπq, sub_apply, one_apply_eq_self, hPξ, sub_self,
      inner_zero_right]
  have hφ₁_pos := WeakDual.isPositive_of_mem_stateSpace hφ₁
  have hφ₂_pos := WeakDual.isPositive_of_mem_stateSpace hφ₂
  have hφ₁_zero_of_ω_star_mul_self (x : A) (hωx : ω (star x * x) = 0) :
      φ₁ (star x * x) = 0 := by
    have hre_sum : u * (φ₁ (star x * x)).re + v * (φ₂ (star x * x)).re = 0 := by
      have hx_eq := DFunLike.congr_fun hcomb (star x * x)
      change u • φ₁ (star x * x) + v • φ₂ (star x * x) = ω (star x * x) at hx_eq
      rw [hωx] at hx_eq
      have hre := congrArg Complex.re hx_eq
      simpa [Complex.add_re, Complex.smul_re, smul_eq_mul, Complex.zero_re] using hre
    have hre1 : 0 ≤ (φ₁ (star x * x)).re :=
      (Complex.nonneg_iff.mp (hφ₁_pos (star x * x) (star_mul_self_nonneg x))).1
    have hre2 : 0 ≤ (φ₂ (star x * x)).re :=
      (Complex.nonneg_iff.mp (hφ₂_pos (star x * x) (star_mul_self_nonneg x))).1
    exact Complex.ext (by rw [Complex.zero_re]; nlinarith)
      (Complex.nonneg_iff.mp (hφ₁_pos (star x * x) (star_mul_self_nonneg x))).2.symm
  have hφ₁q : φ₁ q = 0 := hφ₁_zero_of_ω_star_mul_self b hωq
  have hb_null : b ∈ φ₁.leftNullIdeal hφ₁_pos :=
    (WeakDual.mem_leftNullIdeal_iff hφ₁_pos).mpr hφ₁q
  have hker_φ₁ : ∀ x : A, π x = 0 → φ₁ x = 0 := fun x hx ↦ by
    have hωx2 : ω (star x * x) = 0 := by
      rw [vectorStateOfRep_apply, map_mul, hx, mul_zero, zero_apply, inner_zero_right]
    exact hφ₁_pos.apply_eq_zero_of_mem_leftNullIdeal
      ((WeakDual.mem_leftNullIdeal_iff hφ₁_pos).mpr (hφ₁_zero_of_ω_star_mul_self x hωx2))
  have hmul_b_zero : ∀ y : A, φ₁ (y * b) = 0 := fun y ↦
    hφ₁_pos.apply_eq_zero_of_mem_leftNullIdeal
      ((WeakDual.isClosedLeftIdeal_leftNullIdeal φ₁ hφ₁_pos).mul_mem y hb_null)
  have hstar_b_mul_zero : ∀ y : A, φ₁ (star b * y) = 0 := fun y ↦ by
    have h := hmul_b_zero (star y)
    have hs := hφ₁_pos.map_star (star y * b)
    rw [star_mul, star_star, h, star_zero] at hs
    exact hs
  let e : A := 1 - q
  have hπe : π e = P := by
    rw [map_sub, map_one, hπq, sub_sub_cancel]
  have hφ₁_eae (a : A) : φ₁ (e * a * e) = φ₁ a := by
    have hexp : e * a * e =
        a - star b * (b * a) - (a * star b) * b + star b * (b * (a * star b) * b) := by
      dsimp [e, q]; noncomm_ring
    rw [hexp, map_add, map_sub, map_sub, hstar_b_mul_zero, hmul_b_zero, hstar_b_mul_zero,
      sub_zero, sub_zero, add_zero]
  have hker_eae (a : A) : e * a * e - ω a • e ∈ RingHom.ker π := by
    rw [RingHom.mem_ker, map_sub, map_mul, map_mul, map_smul, hπe]
    ext w
    rw [sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, smul_apply, zero_apply, hP_apply,
      hP_apply, map_smul, inner_smul_right, smul_smul, mul_comm (⟪ξ, w⟫_ℂ)]
    simp [ω]
  have hdiff (a : A) : φ₁ (e * a * e) = ω a * φ₁ e := by
    have h0 := hker_φ₁ (e * a * e - ω a • e) (hker_eae a)
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h0
    exact h0
  have hφ₁e : φ₁ e = 1 := by
    have h1 := hdiff 1
    rw [hφ₁_eae 1, TauCeti.map_one_of_mem_stateSpace hφ₁,
      TauCeti.map_one_of_mem_stateSpace hω_mem, one_mul] at h1
    exact h1.symm
  refine DFunLike.ext _ _ fun a ↦ ?_
  rw [← hφ₁_eae a, hdiff a, hφ₁e, mul_one]

private def symmThreeEmbedMat : Matrix (Fin 3) (Fin 2) ℂ :=
  Matrix.of ![![1 / (Real.sqrt 2 : ℂ), 1 / (Real.sqrt 6 : ℂ)],
    ![-1 / (Real.sqrt 2 : ℂ), 1 / (Real.sqrt 6 : ℂ)],
    ![0, -2 / (Real.sqrt 6 : ℂ)]]

private lemma symmThreeEmbedMat_conjTranspose :
    symmThreeEmbedMatᴴ = symmThreeEmbedMat.transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symmThreeEmbedMat]

private def symmThreePermMat (σ : Equiv.Perm (Fin 3)) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ if σ j = i then 1 else 0

private lemma symmThreePermMat_eval :
    symmThreePermMat 1 = Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] ∧
    symmThreePermMat (Equiv.swap 0 1) = Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]] ∧
    symmThreePermMat (Equiv.swap 1 2) = Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]] ∧
    symmThreePermMat (Equiv.swap 0 2) = Matrix.of ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]] ∧
    symmThreePermMat symmThreeCycle012 = Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]] ∧
    symmThreePermMat symmThreeCycle021 = Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [symmThreePermMat, symmThreeCycle012, symmThreeCycle021, Equiv.swap_apply_def]

private lemma symmThree_sqrt_facts :
    (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 ∧
    (((Real.sqrt 3 : ℝ) : ℂ)) ^ 2 = 3 ∧
    (((Real.sqrt 6 : ℝ) : ℂ)) ^ 2 = 6 ∧
    (((Real.sqrt 2 : ℝ) : ℂ)) ≠ 0 ∧
    (((Real.sqrt 6 : ℝ) : ℂ)) ≠ 0 ∧
    (((Real.sqrt 2 : ℝ) : ℂ)) * ((Real.sqrt 3 : ℝ) : ℂ) = ((Real.sqrt 6 : ℝ) : ℂ) :=
  ⟨by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
   by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
   by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6),
   Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)),
   Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)),
   by exact_mod_cast (Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) 3).symm⟩

private lemma symmThreeEmbedMat_conjTranspose_mul_self :
    symmThreeEmbedMatᴴ * symmThreeEmbedMat = 1 := by
  obtain ⟨hsq2, _, hsq6, h2_ne, h6_ne, _⟩ := symmThree_sqrt_facts
  rw [symmThreeEmbedMat_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, symmThreeEmbedMat,
      Matrix.one_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.cons_val, zero_ne_one, one_ne_zero, ↓reduceIte]
  · field_simp [h2_ne]; linear_combination (norm := ring) (-1 : ℂ) * hsq2
  · ring
  · ring
  · field_simp [h6_ne]; linear_combination (norm := ring) (-1 : ℂ) * hsq6

private lemma symmThreeEmbedMat_proj_perm (σ : Equiv.Perm (Fin 3)) :
    symmThreeEmbedMat * (symmThreeEmbedMatᴴ * symmThreePermMat σ * symmThreeEmbedMat) =
      symmThreePermMat σ * symmThreeEmbedMat := by
  obtain ⟨hsq2, _, hsq6, h2_ne, h6_ne, _⟩ := symmThree_sqrt_facts
  obtain ⟨hp1, hp01, hp12, hp02, hp012, hp021⟩ := symmThreePermMat_eval
  rw [symmThreeEmbedMat_conjTranspose]
  rcases symmThree_perm_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [hp1, hp01, hp12, hp02, hp012, hp021]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.transpose_apply,
        symmThreeEmbedMat, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.cons_val] <;>
      field_simp [h2_ne, h6_ne] <;>
      ring_nf <;>
      simp only [hsq2, hsq6] <;>
      ring

/-- Explicit two-dimensional unitary matrix representation of
$S_3 = \mathrm{Equiv.Perm}\ (\mathrm{Fin}\ 3)$ on the zero-sum hyperplane of $\mathbb{C}^3$. -/
def symmThreeStdMat : Equiv.Perm (Fin 3) →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun σ := symmThreeEmbedMatᴴ * symmThreePermMat σ * symmThreeEmbedMat
  map_one' := by
    have hp1 : symmThreePermMat (1 : Equiv.Perm (Fin 3)) = 1 := by
      ext i j; simp [symmThreePermMat, Matrix.one_apply, eq_comm]
    rw [hp1, Matrix.mul_one, symmThreeEmbedMat_conjTranspose_mul_self]
  map_mul' σ τ := by
    have hpmul : symmThreePermMat (σ * τ) = symmThreePermMat σ * symmThreePermMat τ := by
      ext i j
      simp only [symmThreePermMat, Matrix.mul_apply, Equiv.Perm.coe_mul, Function.comp_apply,
        Matrix.of_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single (τ j)]
      · simp only [↓reduceIte]; rfl
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    calc symmThreeEmbedMatᴴ * symmThreePermMat (σ * τ) * symmThreeEmbedMat
        = symmThreeEmbedMatᴴ *
            (symmThreePermMat σ * (symmThreePermMat τ * symmThreeEmbedMat)) := by
            rw [hpmul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = symmThreeEmbedMatᴴ * (symmThreePermMat σ * (symmThreeEmbedMat *
            (symmThreeEmbedMatᴴ * symmThreePermMat τ * symmThreeEmbedMat))) := by
            rw [symmThreeEmbedMat_proj_perm τ]
      _ = (symmThreeEmbedMatᴴ * symmThreePermMat σ * symmThreeEmbedMat) *
            (symmThreeEmbedMatᴴ * symmThreePermMat τ * symmThreeEmbedMat) := by
            simp only [Matrix.mul_assoc]

private lemma symmThreeStdMat_star_eq_inv (σ : Equiv.Perm (Fin 3)) :
    star (symmThreeStdMat σ) = symmThreeStdMat σ⁻¹ := by
  have hpstar : (symmThreePermMat σ)ᴴ = symmThreePermMat σ⁻¹ := by
    ext i j
    simp only [symmThreePermMat, Matrix.conjTranspose_apply, Matrix.of_apply, Equiv.Perm.inv_def]
    by_cases h : σ i = j
    · have hs : σ.symm j = i := (Equiv.symm_apply_eq σ).mpr h.symm
      simp [h, hs]
    · have hs : σ.symm j ≠ i := fun hc ↦ h ((Equiv.symm_apply_eq σ).mp hc).symm
      simp [h, hs]
  change (symmThreeEmbedMatᴴ * symmThreePermMat σ * symmThreeEmbedMat)ᴴ =
    symmThreeEmbedMatᴴ * symmThreePermMat σ⁻¹ * symmThreeEmbedMat
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hpstar, Matrix.mul_assoc]

private def symmThreeStdMatrixAlgHom :
    MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  MonoidAlgebra.lift ℂ (Matrix (Fin 2) (Fin 2) ℂ) (Equiv.Perm (Fin 3)) symmThreeStdMat

/-- The two-dimensional irreducible $*$-representation
$\pi_{\mathrm{std}} : \mathbb{C}[S_3] \to^* \mathcal{B}(\mathbb{C}^2)$ of the dual quantum group
algebra $F(\widehat{S_3}) = \mathbb{C}[S_3]$. -/
def symmThreeStdStarAlgHom :
    MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) →⋆ₐ[ℂ]
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)).toStarAlgHom.comp
    { toAlgHom := symmThreeStdMatrixAlgHom
      map_star' := fun a ↦ by
        change symmThreeStdMatrixAlgHom (star a) = star (symmThreeStdMatrixAlgHom a)
        induction a using MonoidAlgebra.induction_linear with
        | zero => simp
        | add x y hx hy => rw [star_add, map_add, map_add, star_add, hx, hy]
        | single σ c =>
            simp [symmThreeStdMatrixAlgHom, MonoidAlgebra.star_single_group,
              symmThreeStdMat_star_eq_inv] }

private lemma symmThreeStdStarAlgHom_eq_toEuclideanCLM
    (a : MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) :
    symmThreeStdStarAlgHom a =
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)) (symmThreeStdMatrixAlgHom a) :=
  rfl

/-- McCarthy's unit vector $\xi = (1/\sqrt{3}, \sqrt{2}/\sqrt{3}) \in \mathbb{C}^2$ defining the
real-basis pure-state random walk on $\widehat{S_3}$. -/
def symmThreeXi : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![((1 / Real.sqrt 3 : ℝ) : ℂ), ((Real.sqrt 2 / Real.sqrt 3 : ℝ) : ℂ)]

/-- `symmThreeXi` is a unit vector in `EuclideanSpace ℂ (Fin 2)`. -/
theorem norm_symmThreeXi : ‖symmThreeXi‖ = 1 := by
  have hsq : ‖symmThreeXi‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [symmThreeXi, WithLp.ofLp_toLp, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, div_pow, one_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  nlinarith [norm_nonneg symmThreeXi]

/-- The real-basis pure-state random walk $u(a) = \langle \xi, \pi_{\mathrm{std}}(a)\xi \rangle$
on $F(\widehat{S_3}) = \mathbb{C}[S_3]$. -/
def symmThreeIrrepPureState : WeakDual ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) :=
  vectorStateOfRep symmThreeStdStarAlgHom symmThreeXi

/-- Definitional unfolding of `symmThreeIrrepPureState`. -/
theorem symmThreeIrrepPureState_def :
    symmThreeIrrepPureState = vectorStateOfRep symmThreeStdStarAlgHom symmThreeXi := by
  rfl

/-- Evaluation formula
`symmThreeIrrepPureState a = ⟪symmThreeXi, symmThreeStdStarAlgHom a symmThreeXi⟫_ℂ`. -/
@[simp, grind =]
theorem symmThreeIrrepPureState_apply (a : MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) :
    symmThreeIrrepPureState a = ⟪symmThreeXi, symmThreeStdStarAlgHom a symmThreeXi⟫_ℂ := by
  simp [symmThreeIrrepPureState]

private lemma symmThreeStdMat_eval_basis :
    symmThreeStdMat 1 = Matrix.of ![![(1 : ℂ), 0], ![0, 1]] ∧
    symmThreeStdMat (Equiv.swap 0 1) = Matrix.of ![![(-1 : ℂ), 0], ![0, 1]] ∧
    symmThreeStdMat (Equiv.swap 1 2) =
      Matrix.of ![![((1 / 2 : ℝ) : ℂ), ((Real.sqrt 3 / 2 : ℝ) : ℂ)],
        ![((Real.sqrt 3 / 2 : ℝ) : ℂ), ((-1 / 2 : ℝ) : ℂ)]] ∧
    symmThreeStdMat (Equiv.swap 0 2) =
      Matrix.of ![![((1 / 2 : ℝ) : ℂ), ((-Real.sqrt 3 / 2 : ℝ) : ℂ)],
        ![((-Real.sqrt 3 / 2 : ℝ) : ℂ), ((-1 / 2 : ℝ) : ℂ)]] ∧
    symmThreeStdMat symmThreeCycle012 =
      Matrix.of ![![((-1 / 2 : ℝ) : ℂ), ((-Real.sqrt 3 / 2 : ℝ) : ℂ)],
        ![((Real.sqrt 3 / 2 : ℝ) : ℂ), ((-1 / 2 : ℝ) : ℂ)]] ∧
    symmThreeStdMat symmThreeCycle021 =
      Matrix.of ![![((-1 / 2 : ℝ) : ℂ), ((Real.sqrt 3 / 2 : ℝ) : ℂ)],
        ![((-Real.sqrt 3 / 2 : ℝ) : ℂ), ((-1 / 2 : ℝ) : ℂ)]] := by
  obtain ⟨hsq2, _, hsq6, h2_ne, h6_ne, h236⟩ := symmThree_sqrt_facts
  have h263 : ((Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt 6 : ℂ) * (Real.sqrt 3 : ℂ) = 6 := by
    calc ((Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt 6 : ℂ) * (Real.sqrt 3 : ℂ)
        = (((Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt 3 : ℂ)) * (Real.sqrt 6 : ℂ) := by ring
      _ = 6 := by rw [h236]; linear_combination hsq6
  obtain ⟨_, hp01, hp12, hp02, hp012, hp021⟩ := symmThreePermMat_eval
  refine ⟨by rw [map_one]; ext i j; fin_cases i <;> fin_cases j <;> simp,
    ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [symmThreeStdMat, MonoidHom.coe_mk, OneHom.coe_mk,
      symmThreeEmbedMat_conjTranspose, hp01, hp12, hp02, hp012, hp021]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply,
        symmThreeEmbedMat, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.cons_val, Complex.ofReal_div, Complex.ofReal_neg,
        Complex.ofReal_one, Complex.ofReal_ofNat] <;>
      field_simp [h2_ne, h6_ne] <;>
      ring_nf <;>
      simp only [hsq2, hsq6, h263]

/-- The two-dimensional $*$-representation `symmThreeStdStarAlgHom` of $\mathbb{C}[S_3]$ onto
$\mathcal{B}(\mathbb{C}^2) \cong M_2(\mathbb{C})$ is surjective. -/
theorem surjective_symmThreeStdStarAlgHom : Function.Surjective symmThreeStdStarAlgHom := by
  intro T
  let Φ := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)
  obtain ⟨M, rfl⟩ := Φ.surjective T
  obtain ⟨h1, h01, h12, h02, h012, h021⟩ := symmThreeStdMat_eval_basis
  let s3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)
  have hs3_ne : s3 ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  let b00 : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) :=
    (1 / 2 : ℂ) • (MonoidAlgebra.single 1 1 - MonoidAlgebra.single (Equiv.swap 0 1) 1)
  let b11 : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) :=
    (1 / 2 : ℂ) • (MonoidAlgebra.single 1 1 + MonoidAlgebra.single (Equiv.swap 0 1) 1)
  let b01 : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) :=
    (1 / (2 * s3)) • ((MonoidAlgebra.single (Equiv.swap 1 2) 1 -
      MonoidAlgebra.single (Equiv.swap 0 2) 1) +
      (MonoidAlgebra.single symmThreeCycle021 1 - MonoidAlgebra.single symmThreeCycle012 1))
  let b10 : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) :=
    (1 / (2 * s3)) • ((MonoidAlgebra.single (Equiv.swap 1 2) 1 -
      MonoidAlgebra.single (Equiv.swap 0 2) 1) -
      (MonoidAlgebra.single symmThreeCycle021 1 - MonoidAlgebra.single symmThreeCycle012 1))
  refine ⟨M 0 0 • b00 + M 0 1 • b01 + M 1 0 • b10 + M 1 1 • b11, ?_⟩
  rw [symmThreeStdStarAlgHom_eq_toEuclideanCLM]
  refine congrArg Φ ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [symmThreeStdMatrixAlgHom, b00, b01, b10, b11, map_add, map_sub, map_smul,
       MonoidAlgebra.lift_single, one_smul, h1, h01, h12, h02, h012, h021, Matrix.add_apply,
       Matrix.sub_apply, Matrix.smul_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
       Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
       Matrix.cons_val_fin_one, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_neg,
       Complex.ofReal_one, Complex.ofReal_ofNat]
     field_simp [hs3_ne]
     ring)

/-- The two-dimensional $*$-representation `symmThreeStdStarAlgHom` is irreducible. -/
theorem isIrreducible_symmThreeStdStarAlgHom : symmThreeStdStarAlgHom.IsIrreducible := by
  rw [StarAlgHom.isIrreducible_iff,
    NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_commutant_eq_bot]
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have h1 : symmThreeStdStarAlgHom 1 = 0 := DFunLike.congr_fun h0 1
    rw [map_one] at h1
    exact one_ne_zero h1
  · rw [eq_bot_iff]
    intro T hT
    rw [VonNeumannAlgebra.mem_bot]
    rw [NonUnitalStarAlgHom.mem_commutant_iff] at hT
    have hcomm_all : ∀ S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
        T * S = S * T := fun S ↦ by
      obtain ⟨a, rfl⟩ := surjective_symmThreeStdStarAlgHom S
      exact hT a
    let Φ := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)
    let M : Matrix (Fin 2) (Fin 2) ℂ := Φ.symm T
    have hTM : Φ M = T := Φ.apply_symm_apply T
    have hM01 : M 0 1 = 0 := by
      have hc := congrArg (fun op ↦ (Φ.symm op) 0 1)
        (hcomm_all (Φ (Matrix.of ![![(1 : ℂ), 0], ![0, 0]])))
      simpa [M, Matrix.mul_apply, Fin.sum_univ_two] using hc.symm
    have hM10 : M 1 0 = 0 := by
      have hc := congrArg (fun op ↦ (Φ.symm op) 1 0)
        (hcomm_all (Φ (Matrix.of ![![(1 : ℂ), 0], ![0, 0]])))
      simpa [M, Matrix.mul_apply, Fin.sum_univ_two] using hc
    have hM11 : M 1 1 = M 0 0 := by
      have hc := congrArg (fun op ↦ (Φ.symm op) 0 1)
        (hcomm_all (Φ (Matrix.of ![![(0 : ℂ), 1], ![0, 0]])))
      simpa [M, Matrix.mul_apply, Fin.sum_univ_two] using hc.symm
    refine ⟨M 0 0, ?_⟩
    rw [← hTM, Algebra.algebraMap_eq_smul_one, ← map_one Φ, ← map_smul Φ]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hM01, hM10, hM11]

/-- The $\widehat{S_3}$ functional `symmThreeIrrepPureState` is a pure state on
$\mathbb{C}[S_3]$. -/
theorem symmThreeIrrepPureState_mem_extremePoints :
    symmThreeIrrepPureState ∈
      Set.extremePoints ℝ (TauCeti.stateSpace (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) :=
  vectorStateOfRep_mem_extremePoints surjective_symmThreeStdStarAlgHom norm_symmThreeXi

private lemma symmThreeIrrepPureState_single_eval :
    symmThreeIrrepPureState (MonoidAlgebra.single (Equiv.swap 0 1) 1) = (1 / 3 : ℂ) ∧
    symmThreeIrrepPureState (MonoidAlgebra.single (Equiv.swap 1 2) 1) =
      (((2 * (Real.sqrt 2 * Real.sqrt 3) - 1) / 6 : ℝ) : ℂ) ∧
    symmThreeIrrepPureState (MonoidAlgebra.single (Equiv.swap 0 2) 1) =
      (((-(2 * (Real.sqrt 2 * Real.sqrt 3)) - 1) / 6 : ℝ) : ℂ) ∧
    symmThreeIrrepPureState (MonoidAlgebra.single symmThreeCycle012 1) = (-1 / 2 : ℂ) ∧
    symmThreeIrrepPureState (MonoidAlgebra.single symmThreeCycle021 1) = (-1 / 2 : ℂ) := by
  obtain ⟨_, h01, h12, h02, h012, h021⟩ := symmThreeStdMat_eval_basis
  obtain ⟨hsq2_c, hsq3_c, _, _, _, _⟩ := symmThree_sqrt_facts
  have hcube3_c : (((Real.sqrt 3 : ℝ) : ℂ)) ^ 3 = 3 * ((Real.sqrt 3 : ℝ) : ℂ) := by
    calc (((Real.sqrt 3 : ℝ) : ℂ)) ^ 3 = (((Real.sqrt 3 : ℝ) : ℂ)) ^ 2 * (Real.sqrt 3 : ℂ) := by
          ring
      _ = 3 * ((Real.sqrt 3 : ℝ) : ℂ) := by rw [hsq3_c]
  have h3_ne : (((Real.sqrt 3 : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hxi_star (i : Fin 2) : star (symmThreeXi.ofLp i) = symmThreeXi.ofLp i := by
    fin_cases i <;> (rw [Complex.star_def]; exact Complex.conj_ofReal _)
  have hu_eval (τ : Equiv.Perm (Fin 3)) :
      symmThreeIrrepPureState (MonoidAlgebra.single τ 1) =
        ∑ i : Fin 2, ∑ j : Fin 2,
          symmThreeXi.ofLp i * (symmThreeStdMat τ i j * symmThreeXi.ofLp j) := by
    rw [symmThreeIrrepPureState_apply, symmThreeStdStarAlgHom_eq_toEuclideanCLM]
    simp only [symmThreeStdMatrixAlgHom, MonoidAlgebra.lift_single, one_smul]
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanCLM_toLp]
    simp [Fin.sum_univ_two, dotProduct, Matrix.mulVec, hxi_star]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [hu_eval]
    simp only [h01, h12, h02, h012, h021, symmThreeXi, WithLp.ofLp_toLp, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one,
      Complex.ofReal_ofNat, Complex.ofReal_neg]
    field_simp [h3_ne]
    ring_nf
    try rw [hcube3_c]
    rw [hsq2_c, hsq3_c]
    ring

/-- The random walk driven by the pure state `symmThreeIrrepPureState` on $\widehat{S_3}$ is
ergodic, showing that pure states on finite quantum groups can generate ergodic walks. -/
theorem isErgodicWalk_symmThreeIrrepPureState : IsErgodicWalk symmThreeIrrepPureState := by
  let u : Equiv.Perm (Fin 3) → ℂ := fun σ ↦ symmThreeIrrepPureState (MonoidAlgebra.single σ 1)
  have heq : symmThreeIrrepPureState = MonoidAlgebra.posDefFunctional u :=
    (MonoidAlgebra.posDefFunctional_basis_eval symmThreeIrrepPureState).symm
  rw [heq, isErgodicWalk_posDefFunctional_iff (heq ▸ symmThreeIrrepPureState_mem_extremePoints.1)]
  intro σ hnorm
  obtain ⟨hu01, hu12, hu02, hu012, hu021⟩ := symmThreeIrrepPureState_single_eval
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h6_pos : 0 < Real.sqrt 2 * Real.sqrt 3 :=
    mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr (by norm_num))
  have h6_sq : (Real.sqrt 2 * Real.sqrt 3) ^ 2 = 6 := by
    calc (Real.sqrt 2 * Real.sqrt 3) ^ 2 = Real.sqrt 2 ^ 2 * Real.sqrt 3 ^ 2 := by ring
      _ = 6 := by rw [hsq2, hsq3]; norm_num
  rcases symmThree_perm_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exfalso; dsimp only [u] at hnorm; rw [hu01] at hnorm; norm_num at hnorm
  · exfalso
    dsimp only [u] at hnorm
    rw [hu12, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 6),
      div_eq_one_iff_eq (by norm_num : (6 : ℝ) ≠ 0),
      abs_eq (by norm_num : (0 : ℝ) ≤ 6)] at hnorm
    rcases hnorm with hpos | hneg <;> nlinarith
  · exfalso
    dsimp only [u] at hnorm
    rw [hu02, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 6),
      div_eq_one_iff_eq (by norm_num : (6 : ℝ) ≠ 0),
      abs_eq (by norm_num : (0 : ℝ) ≤ 6)] at hnorm
    rcases hnorm with hpos | hneg <;> nlinarith
  · exfalso; dsimp only [u] at hnorm; rw [hu012] at hnorm; norm_num at hnorm
  · exfalso; dsimp only [u] at hnorm; rw [hu021] at hnorm; norm_num at hnorm

/-- Unit vector $\eta_{\mathrm{v2}} = \frac{1}{\sqrt{6}}(1 - \sqrt{2}, -i(1 + \sqrt{2})) \in
\mathbb{C}^2$, the image of $\xi = (1, \sqrt{2})/\sqrt{3}$ under the unitary change of basis from
the diagonalized complex irreducible representation of $S_3$ to `symmThreeStdStarAlgHom`. -/
def symmThreeV2Xi : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2
    ![(((1 - Real.sqrt 2) / Real.sqrt 6 : ℝ) : ℂ),
      -((((1 + Real.sqrt 2) / Real.sqrt 6 : ℝ) : ℂ) * Complex.I)]

/-- `symmThreeV2Xi` is a unit vector in `EuclideanSpace ℂ (Fin 2)`. -/
theorem norm_symmThreeV2Xi : ‖symmThreeV2Xi‖ = 1 := by
  have hsq : ‖symmThreeV2Xi‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [symmThreeV2Xi, WithLp.ofLp_toLp, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_neg, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith
  nlinarith [norm_nonneg symmThreeV2Xi]

/-- The pure state on $F(\widehat{S_3}) = \mathbb{C}[S_3]$ realizing the complex unitary
representation expansion of Section 4.3.1 (`main.tex:732`) with the imaginary unit $i$ restored in
$e^{\mp 5\pi i / 6}$. -/
def symmThreeV2PureState : WeakDual ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) :=
  vectorStateOfRep symmThreeStdStarAlgHom symmThreeV2Xi

/-- Evaluation formula for `symmThreeV2PureState`. -/
@[simp, grind =]
theorem symmThreeV2PureState_apply (a : MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) :
    symmThreeV2PureState a = ⟪symmThreeV2Xi, symmThreeStdStarAlgHom a symmThreeV2Xi⟫_ℂ := by
  simp [symmThreeV2PureState]

/-- `symmThreeV2PureState` is a pure state on $\mathbb{C}[S_3]$. -/
theorem symmThreeV2PureState_mem_extremePoints :
    symmThreeV2PureState ∈
      Set.extremePoints ℝ (TauCeti.stateSpace (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) :=
  vectorStateOfRep_mem_extremePoints surjective_symmThreeStdStarAlgHom norm_symmThreeV2Xi

private lemma exp_neg_five_pi_div_six_I_div_sqrt_three :
    Complex.exp ((-5 * Real.pi / 6 : ℝ) * Complex.I) / ((Real.sqrt 3 : ℝ) : ℂ) =
      (-1 / 2 : ℂ) - ((Real.sqrt 3 / 6 : ℝ) : ℂ) * Complex.I := by
  have hcos : Real.cos (-5 * Real.pi / 6) = -(Real.sqrt 3 / 2) := by
    rw [show (-5 * Real.pi / 6 : ℝ) = -(Real.pi - Real.pi / 6) by ring,
      Real.cos_neg, Real.cos_pi_sub, Real.cos_pi_div_six]
  have hsin : Real.sin (-5 * Real.pi / 6) = -(1 / 2) := by
    rw [show (-5 * Real.pi / 6 : ℝ) = -(Real.pi - Real.pi / 6) by ring,
      Real.sin_neg, Real.sin_pi_sub, Real.sin_pi_div_six]
  have hs3_ne : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  push_cast
  field_simp [hs3_ne]
  ring_nf
  rw [hsq3]
  ring

private lemma exp_five_pi_div_six_I_div_sqrt_three :
    Complex.exp ((5 * Real.pi / 6 : ℝ) * Complex.I) / ((Real.sqrt 3 : ℝ) : ℂ) =
      (-1 / 2 : ℂ) + ((Real.sqrt 3 / 6 : ℝ) : ℂ) * Complex.I := by
  have hcos : Real.cos (5 * Real.pi / 6) = -(Real.sqrt 3 / 2) := by
    rw [show (5 * Real.pi / 6 : ℝ) = Real.pi - Real.pi / 6 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_six]
  have hsin : Real.sin (5 * Real.pi / 6) = 1 / 2 := by
    rw [show (5 * Real.pi / 6 : ℝ) = Real.pi - Real.pi / 6 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_six]
  have hs3_ne : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  push_cast
  field_simp [hs3_ne]
  ring_nf
  rw [hsq3]
  ring

/-- Exact evaluation of `symmThreeV2PureState` on all six basis elements of $\mathbb{C}[S_3]$,
matching `main.tex:732` with the imaginary unit $i$ restored in $e^{\mp 5\pi i / 6}$. -/
theorem symmThreeV2PureState_single_eval :
    symmThreeV2PureState (MonoidAlgebra.single (1 : Equiv.Perm (Fin 3)) 1) = 1 ∧
    symmThreeV2PureState (MonoidAlgebra.single (Equiv.swap 0 1) 1) =
      (((2 * Real.sqrt 2 / 3 : ℝ)) : ℂ) ∧
    symmThreeV2PureState (MonoidAlgebra.single (Equiv.swap 1 2) 1) =
      (((-Real.sqrt 2 / 3 : ℝ)) : ℂ) ∧
    symmThreeV2PureState (MonoidAlgebra.single (Equiv.swap 0 2) 1) =
      (((-Real.sqrt 2 / 3 : ℝ)) : ℂ) ∧
    symmThreeV2PureState (MonoidAlgebra.single symmThreeCycle012 1) =
      Complex.exp ((-5 * Real.pi / 6 : ℝ) * Complex.I) / ((Real.sqrt 3 : ℝ) : ℂ) ∧
    symmThreeV2PureState (MonoidAlgebra.single symmThreeCycle021 1) =
      Complex.exp ((5 * Real.pi / 6 : ℝ) * Complex.I) / ((Real.sqrt 3 : ℝ) : ℂ) := by
  obtain ⟨h1, h01, h12, h02, h012, h021⟩ := symmThreeStdMat_eval_basis
  obtain ⟨hsq2, _, hsq6, _, h6_ne, _⟩ := symmThree_sqrt_facts
  have hxi_star0 : star (symmThreeV2Xi.ofLp 0) =
      (((1 - Real.sqrt 2) / Real.sqrt 6 : ℝ) : ℂ) := by
    simp [symmThreeV2Xi]
  have hxi_star1 : star (symmThreeV2Xi.ofLp 1) =
      (((1 + Real.sqrt 2) / Real.sqrt 6 : ℝ) : ℂ) * Complex.I := by
    simp [symmThreeV2Xi]
  have hu_eval (τ : Equiv.Perm (Fin 3)) :
      symmThreeV2PureState (MonoidAlgebra.single τ 1) =
        ∑ i : Fin 2, ∑ j : Fin 2,
          star (symmThreeV2Xi.ofLp i) * (symmThreeStdMat τ i j * symmThreeV2Xi.ofLp j) := by
    rw [symmThreeV2PureState_apply, symmThreeStdStarAlgHom_eq_toEuclideanCLM]
    simp only [symmThreeStdMatrixAlgHom, MonoidAlgebra.lift_single, one_smul]
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanCLM_toLp]
    simp only [Fin.sum_univ_two, dotProduct, Matrix.mulVec, Pi.star_apply]
    ring
  rw [exp_neg_five_pi_div_six_I_div_sqrt_three, exp_five_pi_div_six_I_div_sqrt_three]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [hu_eval]
    simp only [Fin.sum_univ_two, hxi_star0, hxi_star1]
    simp only [h1, h01, h12, h02, h012, h021, symmThreeV2Xi, WithLp.ofLp_toLp, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_div,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one,
      Complex.ofReal_ofNat, Complex.ofReal_neg]
    field_simp [h6_ne]
    ring_nf
    simp only [Complex.I_sq, hsq2, hsq6]
    ring

/-- The pure state `symmThreeV2PureState` on $\widehat{S_3}$ drives an ergodic random walk. -/
theorem isErgodicWalk_symmThreeV2PureState : IsErgodicWalk symmThreeV2PureState := by
  let u : Equiv.Perm (Fin 3) → ℂ := fun σ ↦ symmThreeV2PureState (MonoidAlgebra.single σ 1)
  have heq : symmThreeV2PureState = MonoidAlgebra.posDefFunctional u :=
    (MonoidAlgebra.posDefFunctional_basis_eval symmThreeV2PureState).symm
  rw [heq, isErgodicWalk_posDefFunctional_iff (heq ▸ symmThreeV2PureState_mem_extremePoints.1)]
  intro σ hnorm
  obtain ⟨_, hu01, hu12, hu02, hu012, hu021⟩ := symmThreeV2PureState_single_eval
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rcases symmThree_perm_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exfalso; dsimp only [u] at hnorm
    rw [hu01, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at hnorm
    nlinarith
  · exfalso; dsimp only [u] at hnorm
    rw [hu12, Complex.norm_real, Real.norm_eq_abs, neg_div, abs_neg,
      abs_of_pos (by positivity)] at hnorm
    nlinarith
  · exfalso; dsimp only [u] at hnorm
    rw [hu02, Complex.norm_real, Real.norm_eq_abs, neg_div, abs_neg,
      abs_of_pos (by positivity)] at hnorm
    nlinarith
  · exfalso; dsimp only [u] at hnorm
    rw [hu012, norm_div, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos h3_pos, one_div, inv_eq_one] at hnorm
    nlinarith
  · exfalso; dsimp only [u] at hnorm
    rw [hu021, norm_div, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos h3_pos, one_div, inv_eq_one] at hnorm
    nlinarith

end SymmThreePureState


end Papers.arxiv_2004_01234
