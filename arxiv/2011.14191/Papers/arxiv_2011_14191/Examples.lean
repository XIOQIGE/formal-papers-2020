module

public import PaperLib.Dynamics.Topological.ChainRecurrence
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Nat.Pairing
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Papers.arxiv_2011_14191.Basic

import Mathlib.LinearAlgebra.Basis.Cardinality
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Examples and Counterexamples for Linear Shifts and Linear Cellular Automata

Section 7 of Ceccherini-Silberstein, Coornaert, and Phung (`arXiv:2011.14191`): failure of the
descending chain condition and closed image property for infinite-dimensional alphabets, product
linear cellular automata `τ_f`, Examples (1)–(3) on limit sets and nilpotency, and sharp
characterizations and concrete counterexamples for two statement discrepancies in Section 7.3.

## Main declarations

* `Papers.arxiv_2011_14191.piLinearSubshift`,
  `exists_strictAnti_submodule_of_not_finiteDimensional`,
  `exists_strictAnti_linearSubshift_of_not_finiteDimensional`: failure of the descending chain
  condition for linear subshifts over any infinite-dimensional alphabet.
* `Papers.arxiv_2011_14191.shiftSubLinearCA`, `hasLinearMemorySet_shiftSubLinearCA`,
  `isLinearCA_shiftSubLinearCA`, `not_isClosed_range_shiftSubLinearCA`,
  `exists_not_isClosed_range_linearCA_of_not_finiteDimensional`: failure of the closed image
  property over any nonperiodic group and infinite-dimensional alphabet.
* `Papers.arxiv_2011_14191.prodLinearCA`, `hasLinearMemorySet_prodLinearCA`,
  `isLinearCA_prodLinearCA`, `limitSet_prodLinearCA`, `isNilpotentMap_prodLinearCA_iff`: product
  linear cellular automata, limit sets, and nilpotency equivalence.
* `Papers.arxiv_2011_14191.isPointwiseNilpotent_prodLinearCA_iff_of_finite`,
  `isPointwiseNilpotent_prodLinearCA_iff_of_infinite`,
  `not_isPointwiseNilpotent_prodLinearCA_of_infinite_of_not_isNilpotentMap`: finite vs. infinite
  group dichotomy for pointwise nilpotency of product linear cellular automata.
* `Papers.arxiv_2011_14191.exists_limitSet_zero_not_isPointwiseNilpotent`: Example (1),
  trivial limit set `{0}` without pointwise nilpotency.
* `Papers.arxiv_2011_14191.exists_shiftDown_linearMap_of_not_finiteDimensional`,
  `shiftDownLinearMap`, `erratum_pointwiseNilpotent_prodLinearCA_infinite_group`,
  `erratum_example2_not_surjective_of_nontrivial_complement`: Example (2), its repaired countable-
  basis / finite-group version, and concrete counterexamples.
* `Papers.arxiv_2011_14191.ex3NatMap`, `limitSet_ex3NatMap`, `image_limitSet_ex3NatMap`,
  `exists_image_limitSet_ssubset_limitSet`: Example (3), strict inclusion
  `τ_f(Ω(τ_f)) ⊂ Ω(τ_f)`.

## Source correspondence

* Ceccherini-Silberstein, Coornaert, Phung, *On linear shifts of finite type and their
  endomorphisms*, `arXiv:2011.14191`:
  - Subsection 7.1: `piLinearSubshift`,
    `exists_strictAnti_linearSubshift_of_not_finiteDimensional`.
  - Subsection 7.2: `shiftSubLinearCA`, `not_isClosed_range_shiftSubLinearCA`,
    `exists_not_isClosed_range_linearCA_of_not_finiteDimensional`.
  - Subsection 7.3 (Equation (7.1), Examples (1)–(3)):
    `prodLinearCA`, `limitSet_prodLinearCA`, `isNilpotentMap_prodLinearCA_iff`,
    `isPointwiseNilpotent_prodLinearCA_iff_of_finite`,
    `isPointwiseNilpotent_prodLinearCA_iff_of_infinite`,
    `exists_limitSet_zero_not_isPointwiseNilpotent`,
    `exists_shiftDown_linearMap_of_not_finiteDimensional`, `shiftDownLinearMap`,
    `exists_image_limitSet_ssubset_limitSet`.

## Formalization Notes

Two statements in Subsection 7.3 of `arXiv:2011.14191` require refinement (see `README.md`
`## Formalization Notes` for full details):

1. Subsection 7.3 states that `f` is pointwise nilpotent iff `τ_f` is pointwise nilpotent (and
   claims in Example (2) that `τ_f` is pointwise nilpotent for arbitrary `G`). This holds for
   finite `G` (`isPointwiseNilpotent_prodLinearCA_iff_of_finite`), whereas for infinite `G`, `τ_f`
   is pointwise nilpotent iff `f` is globally nilpotent
   (`isPointwiseNilpotent_prodLinearCA_iff_of_infinite`). Counterexample:
   `erratum_pointwiseNilpotent_prodLinearCA_infinite_group` (`G = Multiplicative ℤ`, `A = ℕ →₀ ℚ`).
2. Example (2) defines `f(e_0) = 0`, `f(e_n) = e_{n-1}` (`n ≥ 1`), and `f|_{A₂} = 0` on
   `A = A₁ ⊕ A₂`, and claims `f` and `τ_f` are surjective with `Ω(τ_f) = A^G`. In general
   `Ω(f) = A₁` and `Ω(τ_f) = A₁^G` (`exists_shiftDown_linearMap_of_not_finiteDimensional`), so
   surjectivity and `Ω(τ_f) = A^G` require `A₂ = ⊥` (`shiftDownLinearMap`). Counterexample:
   `erratum_example2_not_surjective_of_nontrivial_complement` (`A = (ℕ →₀ ℚ) × ℚ`).
-/

namespace Papers.arxiv_2011_14191

@[expose] public section

/-! ### Private basis toolkit for infinite-dimensional vector spaces -/

section BasisHelpers
variable {K A ι : Type*} [Field K] [AddCommGroup A] [Module K A]

private lemma infinite_ofVectorSpaceIndex_of_not_finiteDimensional
    (hA : ¬ FiniteDimensional K A) : Infinite (Module.Basis.ofVectorSpaceIndex K A) := by
  rw [← not_finite_iff_infinite]
  exact fun _ ↦ hA (Module.Finite.of_basis (Module.Basis.ofVectorSpace K A))
private lemma basis_sum_support_repr (b : Module.Basis ι K A) (x : A) :
    ∑ i ∈ (b.repr x).support, b.repr x i • b i = x := by
  simpa [Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr x
private lemma basis_repr_eq_zero_of_mem_span (b : Module.Basis ι K A) {s : Set ι} {i : ι}
    (hi : i ∉ s) {x : A} (hx : x ∈ Submodule.span K (b '' s)) : b.repr x i = 0 := by
  classical
  have hle : Submodule.span K (b '' s) ≤ LinearMap.ker (b.coord i) := by
    rw [Submodule.span_le]; rintro _ ⟨j, hj, rfl⟩
    simp [LinearMap.mem_ker, Module.Basis.coord_apply, show j ≠ i from fun h ↦ hi (h ▸ hj)]
  exact LinearMap.mem_ker.mp (hle hx)
private lemma isCompl_span_image_compl (b : Module.Basis ι K A) (s : Set ι) :
    IsCompl (Submodule.span K (b '' s)) (Submodule.span K (b '' sᶜ)) :=
  ⟨Submodule.disjoint_def.mpr fun _ hxs hxsc ↦ b.repr.injective <| Finsupp.ext fun i ↦ by
      rw [map_zero, Finsupp.zero_apply]
      by_cases hi : i ∈ s
      · exact basis_repr_eq_zero_of_mem_span b (by simpa using hi) hxsc
      · exact basis_repr_eq_zero_of_mem_span b hi hxs,
    by rw [codisjoint_iff, ← Submodule.span_union, ← Set.image_union, Set.union_compl_self,
        Set.image_univ, b.span_eq]⟩
private noncomputable def basisNatEndo (b : Module.Basis ι K A) (emb : ℕ ↪ ι) (v : ℕ → A) :
    A →ₗ[K] A := by
  classical exact b.constr K fun i ↦ if hi : ∃ n : ℕ, emb n = i then v hi.choose else 0
private lemma basisNatEndo_apply_emb (b : Module.Basis ι K A) (emb : ℕ ↪ ι) (v : ℕ → A) (n : ℕ) :
    basisNatEndo b emb v (b (emb n)) = v n := by
  classical
  have hex : ∃ m : ℕ, emb m = emb n := ⟨n, rfl⟩
  dsimp only [basisNatEndo]
  rw [Module.Basis.constr_basis, dite_eq_left_of_eq_true (eq_true hex),
    emb.injective hex.choose_spec]
private lemma basisNatEndo_apply_not_mem (b : Module.Basis ι K A) (emb : ℕ ↪ ι) (v : ℕ → A)
    {i : ι} (hi : i ∉ Set.range emb) : basisNatEndo b emb v (b i) = 0 := by
  classical
  have hne : ¬ ∃ n : ℕ, emb n = i := fun ⟨n, hn⟩ ↦ hi ⟨n, hn⟩
  dsimp only [basisNatEndo]
  rw [Module.Basis.constr_basis, dite_eq_right_of_eq_false (eq_false hne)]
private lemma basisNatEndo_apply_mem_span_compl (b : Module.Basis ι K A) (emb : ℕ ↪ ι) (v : ℕ → A)
    {x : A} (hx : x ∈ Submodule.span K (b '' (Set.range emb)ᶜ)) :
    basisNatEndo b emb v x = 0 := by
  have hle : Submodule.span K (b '' (Set.range emb)ᶜ) ≤ LinearMap.ker (basisNatEndo b emb v) := by
    rw [Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩
    exact LinearMap.mem_ker.mpr (basisNatEndo_apply_not_mem b emb v hi)
  exact LinearMap.mem_ker.mp (hle hx)
private lemma linearMap_iterate_eq_pow (f : A →ₗ[K] A) (m : ℕ) (x : A) :
    f^[m] x = (f ^ m : Module.End K A) x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply, ih, pow_succ, mul_apply_eq_comp]
private lemma nat_add_one_iterate (m r : ℕ) : ((· + 1)^[m]) r = r + m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', ih, Nat.add_assoc]
private lemma basisNatEndo_natMap_iterate_emb (b : Module.Basis ι K A) (emb : ℕ ↪ ι) (h : ℕ → ℕ)
    (m n : ℕ) :
    (basisNatEndo b emb fun k ↦ b (emb (h k)))^[m] (b (emb n)) = b (emb (h^[m] n)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, basisNatEndo_apply_emb]
private lemma basisNatEndo_iterate_not_mem (b : Module.Basis ι K A) (emb : ℕ ↪ ι)
    (v : ℕ → A) {m : ℕ} (hm : 1 ≤ m) {i : ι} (hi : i ∉ Set.range emb) :
    (basisNatEndo b emb v)^[m] (b i) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  rw [Function.iterate_succ_apply, basisNatEndo_apply_not_mem b emb v hi]
  exact (Function.IsFixedPt.iterate (map_zero _) k).eq

private lemma repr_iterate_basisNatEndo_eq_zero (b : Module.Basis ι K A) (emb : ℕ ↪ ι)
    (h : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) {i : ι} (hi : ∀ n : ℕ, emb (h^[m] n) ≠ i) (x : A) :
    b.repr ((basisNatEndo b emb fun k ↦ b (emb (h k)))^[m] x) i = 0 := by
  classical
  let f := basisNatEndo b emb fun k ↦ b (emb (h k))
  have hcomp : (b.coord i).comp (f ^ m : Module.End K A) = 0 := by
    apply b.ext; intro j
    rw [LinearMap.comp_apply, LinearMap.zero_apply, ← linearMap_iterate_eq_pow]
    by_cases hj : j ∈ Set.range emb
    · rcases hj with ⟨n, rfl⟩; rw [basisNatEndo_natMap_iterate_emb]
      simp [Module.Basis.coord_apply, hi n]
    · rw [basisNatEndo_iterate_not_mem b emb _ hm hj, map_zero]
  simpa only [LinearMap.comp_apply, LinearMap.zero_apply, Module.Basis.coord_apply,
    ← linearMap_iterate_eq_pow] using LinearMap.congr_fun hcomp x

private lemma limitSet_basisNatEndo_natMap (b : Module.Basis ι K A) (emb : ℕ ↪ ι) (h : ℕ → ℕ) :
    Dynamics.limitSet (basisNatEndo b emb fun k ↦ b (emb (h k))) =
      (Submodule.span K ((fun n ↦ b (emb n)) '' Dynamics.limitSet h) : Set A) := by
  classical
  let f := basisNatEndo b emb fun k ↦ b (emb (h k))
  ext y; rw [Dynamics.mem_limitSet_iff, SetLike.mem_coe]
  refine ⟨fun hy ↦ ?_, fun hy m ↦ ?_⟩
  · rw [← basis_sum_support_repr b y]
    refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
    have hne : b.repr y i ≠ 0 := Finsupp.mem_support_iff.mp hi
    by_cases himem : i ∈ Set.range emb
    · rcases himem with ⟨k, rfl⟩
      refine Submodule.subset_span ⟨k, ?_, rfl⟩
      by_contra hnot
      rw [Dynamics.mem_limitSet_iff] at hnot; push Not at hnot
      rcases hnot with ⟨m, hm⟩
      have hm_pos : 1 ≤ m := by
        cases m with | zero => exact (hm ⟨k, rfl⟩).elim | succ t => exact Nat.succ_pos t
      rcases hy m with ⟨x, rfl⟩
      exact hne (repr_iterate_basisNatEndo_eq_zero b emb h hm_pos
        (fun n hEq ↦ hm ⟨n, emb.injective hEq⟩) x)
    · exfalso; rcases hy 1 with ⟨x, rfl⟩
      exact hne (repr_iterate_basisNatEndo_eq_zero b emb h le_rfl (fun _ hEq ↦ himem ⟨_, hEq⟩) x)
  · have hle : Submodule.span K ((fun n ↦ b (emb n)) '' Dynamics.limitSet h) ≤
        LinearMap.range (f ^ m : Module.End K A) := by
      rw [Submodule.span_le]; rintro _ ⟨k, hk, rfl⟩
      rcases Dynamics.mem_limitSet_iff.mp hk m with ⟨n, hn⟩
      exact ⟨b (emb n), by
        rw [← linearMap_iterate_eq_pow, basisNatEndo_natMap_iterate_emb b emb h m n, hn]⟩
    rcases hle hy with ⟨x, hx⟩; exact ⟨x, (linearMap_iterate_eq_pow f m x).trans hx⟩
end BasisHelpers

/-! ### Section 7.1: Failure of the descending chain condition -/

section DescendingChainCondition
variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]

/-- The full product linear subshift `V^G ⊆ A^G` determined by a `K`-subspace `V ≤ A`. -/
def piLinearSubshift (G : Type*) [Group G] [UniformSpace A] [DiscreteTopology A]
    (V : Submodule K A) : LinearSubshift K G A where
  carrier := {x : G → A | ∀ g : G, x g ∈ V}
  add_mem' hx hy g := V.add_mem (hx g) (hy g)
  zero_mem' _ := V.zero_mem
  smul_mem' c _ hx g := V.smul_mem c (hx g)
  isClosed' := by
    rw [show {x : G → A | ∀ g : G, x g ∈ V} = ⋂ g : G, (fun x : G → A ↦ x g) ⁻¹' (V : Set A) by
      ext x; simp]
    exact isClosed_iInter fun g ↦ (isClosed_discrete (V : Set A)).preimage (continuous_apply g)
  shift_mem' k _ hx g := hx (k⁻¹ * g)

variable {G : Type*} [Group G]
theorem coe_piLinearSubshift [UniformSpace A] [DiscreteTopology A] (V : Submodule K A) :
    (piLinearSubshift G V : Set (G → A)) = {x : G → A | ∀ g : G, x g ∈ V} := rfl
@[simp, grind =]
theorem mem_piLinearSubshift [UniformSpace A] [DiscreteTopology A] {V : Submodule K A}
    {x : G → A} : x ∈ piLinearSubshift G V ↔ ∀ g : G, x g ∈ V := Iff.rfl

/-- Inclusion of product linear subshifts `V^G ≤ W^G` is equivalent to `V ≤ W`. -/
theorem piLinearSubshift_le_iff [UniformSpace A] [DiscreteTopology A] {V W : Submodule K A} :
    piLinearSubshift G V ≤ piLinearSubshift G W ↔ V ≤ W :=
  ⟨fun h a ha ↦ h (x := Function.const G a) (fun _ ↦ ha) 1, fun h _ hx g ↦ h (hx g)⟩

/-- The map `V ↦ V^G` from subspaces of `A` to linear subshifts of `A^G` is strictly monotone. -/
theorem piLinearSubshift_strictMono [UniformSpace A] [DiscreteTopology A] :
    StrictMono (piLinearSubshift (K := K) (A := A) G) := fun _ _ hVW ↦ by
  rw [lt_iff_le_not_ge, piLinearSubshift_le_iff, piLinearSubshift_le_iff]
  exact lt_iff_le_not_ge.mp hVW

/-- Every infinite-dimensional vector space admits a strictly descending chain of subspaces. -/
theorem exists_strictAnti_submodule_of_not_finiteDimensional
    (hA : ¬ FiniteDimensional K A) : ∃ V : ℕ → Submodule K A, StrictAnti V := by
  classical
  let b := Module.Basis.ofVectorSpace K A
  have hinf : Infinite (Module.Basis.ofVectorSpaceIndex K A) :=
    infinite_ofVectorSpaceIndex_of_not_finiteDimensional hA
  let emb : ℕ ↪ Module.Basis.ofVectorSpaceIndex K A := Infinite.natEmbedding _
  refine ⟨fun n ↦ Submodule.span K (b '' {i | ∀ k < n, i ≠ emb k}), fun m n hmn ↦ ?_⟩
  rw [lt_iff_le_not_ge]
  refine ⟨Submodule.span_mono (Set.image_mono fun _ hi k hkm ↦ hi k (lt_trans hkm hmn)),
    fun hle ↦ ?_⟩
  have hmem_m : b (emb m) ∈ Submodule.span K (b '' {i | ∀ k < m, i ≠ emb k}) :=
    Submodule.subset_span ⟨emb m, fun k hkm hEq ↦ Nat.ne_of_gt hkm (emb.injective hEq), rfl⟩
  have hzero : b.repr (b (emb m)) (emb m) = 0 :=
    basis_repr_eq_zero_of_mem_span b (fun h ↦ (Set.mem_ofPred_eq.mp h) m hmn rfl) (hle hmem_m)
  simp at hzero

/-- Over any group `G` and any infinite-dimensional discrete alphabet `A`, `A^G` does not satisfy
the descending chain condition for linear subshifts. -/
theorem exists_strictAnti_linearSubshift_of_not_finiteDimensional
    [UniformSpace A] [DiscreteTopology A] (hA : ¬ FiniteDimensional K A) :
    ∃ S : ℕ → LinearSubshift K G A, StrictAnti S := by
  obtain ⟨V, hV⟩ := exists_strictAnti_submodule_of_not_finiteDimensional hA
  exact ⟨fun n ↦ piLinearSubshift G (V n),
    (piLinearSubshift_strictMono (G := G)).comp_strictAnti hV⟩
end DescendingChainCondition

/-! ### Section 7.2: Failure of the closed image property -/

section ClosedImageCounterexample
variable {K G A : Type*} [Field K] [Group G] [AddCommGroup A] [Module K A]

/-- The linear cellular automaton `(shiftSubLinearCA g ψ x) h = x (h * g) - ψ (x h)` with memory
set `{1, g}` and local map `y ↦ y g - ψ (y 1)`. -/
def shiftSubLinearCA (g : G) (ψ : A →ₗ[K] A) : (G → A) → (G → A) :=
  fun x h ↦ x (h * g) - ψ (x h)
theorem shiftSubLinearCA_def (g : G) (ψ : A →ₗ[K] A) (x : G → A) :
    shiftSubLinearCA g ψ x = fun h ↦ x (h * g) - ψ (x h) := rfl
@[simp, grind =]
theorem shiftSubLinearCA_apply (g : G) (ψ : A →ₗ[K] A) (x : G → A) (h : G) :
    shiftSubLinearCA g ψ x h = x (h * g) - ψ (x h) := rfl

/-- `shiftSubLinearCA g ψ` has linear memory set `{1, g}`. -/
theorem hasLinearMemorySet_shiftSubLinearCA [DecidableEq G] (g : G) (ψ : A →ₗ[K] A) :
    HasLinearMemorySet K (shiftSubLinearCA g ψ) ({1, g} : Finset G) := by
  rw [hasLinearMemorySet_def]
  let μ : (↥(({1, g} : Finset G) : Set G) → A) →ₗ[K] A :=
    { toFun := fun y ↦ y ⟨g, by simp⟩ - ψ (y ⟨1, by simp⟩)
      map_add' := fun _ _ ↦ by simp [map_add]; abel
      map_smul' := fun _ _ ↦ by simp [map_smul, smul_sub] }
  exact ⟨μ, fun x h ↦ by simp [μ, mul_one]⟩

/-- `shiftSubLinearCA g ψ` is a `K`-linear cellular automaton. -/
theorem isLinearCA_shiftSubLinearCA (g : G) (ψ : A →ₗ[K] A) :
    IsLinearCA K (shiftSubLinearCA g ψ) := by
  classical exact ⟨{1, g}, hasLinearMemorySet_shiftSubLinearCA g ψ⟩

private lemma zpow_injective_of_not_isOfFinOrder {g : G} (hg : ¬ IsOfFinOrder g) :
    Function.Injective (fun k : ℤ ↦ g ^ k) := by
  intro k₁ k₂ hEq; dsimp only at hEq; by_contra hne
  have hsub : g ^ (k₁ - k₂) = 1 := by rw [zpow_sub, hEq, mul_inv_cancel]
  have hpow : g ^ (k₁ - k₂).natAbs = 1 := by
    rcases Int.natAbs_eq (k₁ - k₂) with h | h
    · rw [h, zpow_natCast] at hsub; exact hsub
    · rw [h, zpow_neg, zpow_natCast] at hsub; exact inv_eq_one.mp hsub
  exact hg (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨(k₁ - k₂).natAbs, Int.natAbs_pos.mpr (sub_ne_zero.mpr hne), hpow⟩)

/-- For an element `g : G` of infinite order and the linear shift `ψ` sending an infinite basis
sequence `a i ↦ a (i + 1)` and vanishing on the complementary basis vectors, the image of
`shiftSubLinearCA g ψ` is not closed in the product topology on `G → A`. -/
theorem not_isClosed_range_shiftSubLinearCA [TopologicalSpace A] {ι : Type*}
    (b : Module.Basis ι K A) (emb : ℕ ↪ ι) {g : G} (hg : ¬ IsOfFinOrder g)
    {ψ : A →ₗ[K] A} (hψ_emb : ∀ n : ℕ, ψ (b (emb n)) = b (emb (n + 1)))
    (hψ_compl : ∀ i : ι, i ∉ Set.range emb → ψ (b i) = 0) :
    ¬ IsClosed (Set.range (shiftSubLinearCA g ψ)) := by
  classical
  have hψ_eq : ψ = basisNatEndo b emb fun n ↦ b (emb (n + 1)) := by
    apply b.ext; intro i
    by_cases hi : i ∈ Set.range emb
    · rcases hi with ⟨n, rfl⟩; rw [hψ_emb, basisNatEndo_apply_emb]
    · rw [hψ_compl i hi, basisNatEndo_apply_not_mem b emb _ hi]
  let a : ℕ → A := fun n ↦ b (emb n)
  have hψ_iter : ∀ m n : ℕ, ψ^[m] (a n) = a (n + m) := fun m n ↦ by
    rw [hψ_eq, basisNatEndo_natMap_iterate_emb b emb (· + 1) m n, nat_add_one_iterate]
  have hψ_repr_zero : ∀ m k : ℕ, k < m → ∀ y : A, b.repr (ψ^[m] y) (emb k) = 0 := by
    intro m k hkm y; rw [hψ_eq]
    refine repr_iterate_basisNatEndo_eq_zero b emb (· + 1) (by omega) (fun n hEq ↦ ?_) y
    have := emb.injective hEq; rw [nat_add_one_iterate] at this; omega
  have hginj : Function.Injective (fun k : ℤ ↦ g ^ k) := zpow_injective_of_not_isOfFinOrder hg
  let z' : G → A := fun h ↦ if ∃ j : ℕ, h = g ^ (-(j : ℤ)) then a 0 else 0
  have hz'_neg : ∀ j : ℕ, z' (g ^ (-(j : ℤ))) = a 0 := fun j ↦
    ite_eq_left_of_eq_true _ _ (eq_true ⟨j, rfl⟩)
  have hz'_pos : ∀ k : ℤ, 0 < k → z' (g ^ k) = 0 := fun k hk ↦
    ite_eq_right_of_eq_false _ _ (eq_false fun ⟨j, hj⟩ ↦ by have := hginj hj; omega)
  have hz'_not_mem : ∀ h : G, (¬ ∃ k : ℤ, h = g ^ k) → z' h = 0 := fun h hh ↦
    ite_eq_right_of_eq_false _ _ (eq_false fun ⟨j, hj⟩ ↦ hh ⟨-(j : ℤ), hj⟩)
  have hz'_not_range : z' ∉ Set.range (shiftSubLinearCA g ψ) := by
    rintro ⟨x, hx⟩
    have hstep : ∀ h : G, x (h * g) = ψ (x h) + z' h := fun h ↦
      (eq_add_of_sub_eq (congr_fun hx h)).trans (add_comm _ _)
    have hind : ∀ N : ℕ,
        x g = ψ^[N + 1] (x (g ^ (-(N : ℤ)))) + ∑ j ∈ Finset.range (N + 1), a j := fun N ↦ by
      induction N with
      | zero =>
        have hz1 : z' 1 = a 0 := by simpa using hz'_neg 0
        simpa [one_mul, hz1] using hstep 1
      | succ N ih =>
        have hmul : g ^ (-((N + 1 : ℕ) : ℤ)) * g = g ^ (-(N : ℤ)) := by
          rw [← zpow_add_one]; congr 1; omega
        have hnext := hstep (g ^ (-((N + 1 : ℕ) : ℤ))); rw [hmul, hz'_neg (N + 1)] at hnext
        have hlin : ∀ y₁ y₂ : A, ψ^[N + 1] (y₁ + y₂) = ψ^[N + 1] y₁ + ψ^[N + 1] y₂ := fun _ _ ↦ by
          rw [linearMap_iterate_eq_pow, linearMap_iterate_eq_pow, linearMap_iterate_eq_pow,
            map_add]
        rw [ih, hnext, hlin, ← Function.iterate_succ_apply, hψ_iter, zero_add,
          Finset.sum_range_succ (n := N + 1), add_assoc, add_comm (a (N + 1))]
    have hcoord : ∀ N : ℕ, b.repr (x g) (emb N) = 1 := fun N ↦ by
      have hsum : b.repr (∑ j ∈ Finset.range (N + 1), a j) (emb N) = 1 := by
        change b.coord (emb N) (∑ j ∈ Finset.range (N + 1), a j) = 1
        rw [map_sum, Finset.sum_eq_single N]
        · simp [a, Module.Basis.coord_apply]
        · intro j _ hne
          simp [a, Module.Basis.coord_apply, show emb j ≠ emb N from fun h ↦ hne (emb.injective h)]
        · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self N))).elim
      rw [hind N, map_add, Finsupp.add_apply, hψ_repr_zero (N + 1) N (Nat.lt_succ_self N),
        zero_add, hsum]
    let S := (b.repr (x g)).support
    have hcard := Finset.card_le_card (show (Finset.range (S.card + 1)).image emb ⊆ S from
      fun _ hi ↦ by
        rcases Finset.mem_image.mp hi with ⟨N, _, rfl⟩
        exact Finsupp.mem_support_iff.mpr (by rw [hcoord N]; exact one_ne_zero))
    rw [Finset.card_image_of_injective _ emb.injective, Finset.card_range] at hcard; omega
  have hz'_closure : z' ∈ closure (Set.range (shiftSubLinearCA g ψ)) := by
    rw [mem_closure_iff_nhds]; intro U hU
    rw [nhds_pi, Filter.mem_pi'] at hU; rcases hU with ⟨F, t, ht, hFt⟩
    have hneg_inj : Function.Injective (fun j : ℕ ↦ g ^ (-(j : ℤ))) := fun _ _ hEq ↦ by
      have := hginj hEq; omega
    obtain ⟨N, hN⟩ := (F.finite_toSet.preimage hneg_inj.injOn).bddAbove
    let u : ℤ → A := fun k ↦
      if k < -(N : ℤ) then 0
      else if k ≤ 0 then ∑ r ∈ Finset.range (k + N).toNat, a r
      else ψ^[(k - 1).toNat] (∑ r ∈ Finset.range (N + 1), a r)
    let xN : G → A := fun h ↦ if hk : ∃ k : ℤ, h = g ^ k then u hk.choose else 0
    have hxN_zpow : ∀ k : ℤ, xN (g ^ k) = u k := fun k ↦ by
      have hex : ∃ m : ℤ, g ^ k = g ^ m := ⟨k, rfl⟩
      dsimp only [xN]; rw [dite_eq_left_of_eq_true (eq_true hex), (hginj hex.choose_spec).symm]
    have hxN_not : ∀ h : G, (¬ ∃ k : ℤ, h = g ^ k) → xN h = 0 := fun h hh ↦ by
      dsimp only [xN]; rw [dite_eq_right_of_eq_false (eq_false hh)]
    have htau_eq : ∀ h ∈ F, shiftSubLinearCA g ψ xN h = z' h := fun h hh ↦ by
      by_cases hpow : ∃ k : ℤ, h = g ^ k
      · rcases hpow with ⟨k, rfl⟩
        rw [shiftSubLinearCA_apply, ← zpow_add_one, hxN_zpow, hxN_zpow]
        by_cases hkpos : 0 < k
        · rw [hz'_pos k hkpos]
          simp only [u, show ¬ k < -(N : ℤ) by omega, show ¬ k ≤ 0 by omega,
            show ¬ k + 1 < -(N : ℤ) by omega, show ¬ k + 1 ≤ 0 by omega, ↓reduceIte,
            show (k + 1 - 1).toNat = (k - 1).toNat + 1 by omega,
            Function.iterate_succ_apply', sub_self]
        · have hk_le : k ≤ 0 := Int.not_lt.mp hkpos
          let j : ℕ := (-k).toNat
          have hkj : k = -(j : ℤ) := by omega
          have hjN : j ≤ N := hN (show g ^ (-(j : ℤ)) ∈ (F : Set G) by rwa [← hkj])
          have h3 : ¬ k + 1 < -(N : ℤ) := by omega
          have hu_k : u k = ∑ r ∈ Finset.range (k + N).toNat, a r := by
            simp only [u, show ¬ k < -(N : ℤ) by omega, hk_le, ↓reduceIte]
          have hu_k1 : u (k + 1) = ∑ r ∈ Finset.range ((k + N).toNat + 1), a r := by
            by_cases hk0 : k + 1 ≤ 0
            · simp only [u, h3, hk0, ↓reduceIte,
                show (k + 1 + N).toNat = (k + N).toNat + 1 by omega]
            · simp only [u, h3, hk0, ↓reduceIte, show (k + 1 - 1).toNat = 0 by omega,
                Function.iterate_zero_apply, show (k + N).toNat + 1 = N + 1 by omega]
          have hsum_ψ : ∑ r ∈ Finset.range (k + N).toNat, ψ (a r) =
              ∑ r ∈ Finset.range (k + N).toNat, a (r + 1) :=
            Finset.sum_congr rfl fun r _ ↦ hψ_emb r
          rw [hu_k, hu_k1, Finset.sum_range_succ', map_sum, hsum_ψ, add_sub_cancel_left, hkj,
            hz'_neg j]
      · have hpow_mul : ¬ ∃ k : ℤ, h * g = g ^ k := fun ⟨k, hk⟩ ↦
          hpow ⟨k - 1, by rw [zpow_sub_one, ← hk, mul_inv_cancel_right]⟩
        rw [shiftSubLinearCA_apply, hxN_not _ hpow_mul, hxN_not _ hpow, map_zero, sub_zero,
          hz'_not_mem _ hpow]
    exact ⟨shiftSubLinearCA g ψ xN,
      hFt fun h hh ↦ by rw [htau_eq h hh]; exact mem_of_mem_nhds (ht h), ⟨xN, rfl⟩⟩
  exact fun hclosed ↦ hz'_not_range (hclosed.closure_eq ▸ hz'_closure)

/-- Over any nonperiodic group `G` and any infinite-dimensional vector space alphabet `A`, there
exists a `K`-linear cellular automaton on `G → A` whose range is not closed. -/
theorem exists_not_isClosed_range_linearCA_of_not_finiteDimensional [TopologicalSpace A]
    (hG : ∃ g : G, ¬ IsOfFinOrder g) (hA : ¬ FiniteDimensional K A) :
    ∃ τ : (G → A) → (G → A), IsLinearCA K τ ∧ ¬ IsClosed (Set.range τ) := by
  obtain ⟨g, hg⟩ := hG
  let b := Module.Basis.ofVectorSpace K A
  have hinf : Infinite (Module.Basis.ofVectorSpaceIndex K A) :=
    infinite_ofVectorSpaceIndex_of_not_finiteDimensional hA
  let emb : ℕ ↪ Module.Basis.ofVectorSpaceIndex K A := Infinite.natEmbedding _
  let ψ : A →ₗ[K] A := basisNatEndo b emb fun n ↦ b (emb (n + 1))
  exact ⟨shiftSubLinearCA g ψ, isLinearCA_shiftSubLinearCA g ψ,
    not_isClosed_range_shiftSubLinearCA b emb hg
      (fun n ↦ basisNatEndo_apply_emb b emb _ n)
      (fun i hi ↦ basisNatEndo_apply_not_mem b emb _ hi)⟩
end ClosedImageCounterexample

/-! ### Section 7.3: Product linear cellular automata, nilpotency, and Examples (1)–(3) -/

section ProductLinearCA
variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]

/-- The product linear cellular automaton `τ_f = ∏_{g ∈ G} f` on `G → A` with memory set `{1}`
and local map `f : A →ₗ[K] A`. -/
def prodLinearCA (G : Type*) (f : A →ₗ[K] A) : (G → A) → (G → A) :=
  fun x g ↦ f (x g)

section
variable {G : Type*}
theorem prodLinearCA_def (f : A →ₗ[K] A) (x : G → A) :
    prodLinearCA G f x = fun g ↦ f (x g) := rfl
@[simp, grind =]
theorem prodLinearCA_apply (f : A →ₗ[K] A) (x : G → A) (g : G) :
    prodLinearCA G f x g = f (x g) := rfl
@[simp, grind =]
theorem prodLinearCA_zero (f : A →ₗ[K] A) : prodLinearCA G f 0 = 0 := by ext g; simp
theorem prodLinearCA_add (f : A →ₗ[K] A) (x y : G → A) :
    prodLinearCA G f (x + y) = prodLinearCA G f x + prodLinearCA G f y := by ext g; simp
theorem prodLinearCA_smul (f : A →ₗ[K] A) (c : K) (x : G → A) :
    prodLinearCA G f (c • x) = c • prodLinearCA G f x := by ext g; simp

/-- Iteration of `prodLinearCA G f` acts coordinatewise by iterating `f`. -/
@[simp, grind =]
theorem prodLinearCA_iterate (f : A →ₗ[K] A) (n : ℕ) (x : G → A) (g : G) :
    (prodLinearCA G f)^[n] x g = f^[n] (x g) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply, prodLinearCA_apply]

/-- The `n`-th iterated range of `prodLinearCA G f` is the Cartesian power `(f^[n](A))^G`. -/
theorem range_iterate_prodLinearCA (f : A →ₗ[K] A) (n : ℕ) :
    Set.range ((prodLinearCA G f)^[n]) = {x : G → A | ∀ g : G, x g ∈ Set.range (f^[n])} := by
  ext x
  refine ⟨fun ⟨y, hy⟩ g ↦ ⟨y g, (prodLinearCA_iterate f n y g).symm.trans (congr_fun hy g)⟩,
    fun hx ↦ ?_⟩
  choose y hy using hx
  exact ⟨y, funext fun g ↦ (prodLinearCA_iterate f n y g).trans (hy g)⟩

/-- The limit set of `prodLinearCA G f` is the Cartesian power `(limitSet f)^G`. -/
theorem limitSet_prodLinearCA (f : A →ₗ[K] A) :
    Dynamics.limitSet (prodLinearCA G f) = {x : G → A | ∀ g : G, x g ∈ Dynamics.limitSet f} := by
  ext x; simp only [Dynamics.mem_limitSet_iff, range_iterate_prodLinearCA, Set.mem_ofPred_eq]
  exact forall_comm

/-- The image of `limitSet (prodLinearCA G f)` under `prodLinearCA G f` is `(f '' limitSet f)^G`. -/
theorem image_limitSet_prodLinearCA (f : A →ₗ[K] A) :
    prodLinearCA G f '' Dynamics.limitSet (prodLinearCA G f) =
      {x : G → A | ∀ g : G, x g ∈ f '' Dynamics.limitSet f} := by
  ext x
  refine ⟨fun ⟨y, hy, hxy⟩ g ↦ ⟨y g, (limitSet_prodLinearCA (G := G) f ▸ hy) g, congr_fun hxy g⟩,
    fun hx ↦ ?_⟩
  choose y hy_mem hy_eq using hx
  exact ⟨y, (limitSet_prodLinearCA (G := G) f).symm ▸ hy_mem, funext hy_eq⟩
end

variable {G : Type*} [Group G]

/-- `prodLinearCA G f` has linear memory set `{1}`. -/
theorem hasLinearMemorySet_prodLinearCA (f : A →ₗ[K] A) :
    HasLinearMemorySet K (prodLinearCA G f) ({1} : Finset G) := by
  rw [hasLinearMemorySet_def]
  let μ : (↥(({1} : Finset G) : Set G) → A) →ₗ[K] A :=
    { toFun := fun y ↦ f (y ⟨1, by simp⟩)
      map_add' := fun _ _ ↦ map_add f _ _, map_smul' := fun c _ ↦ map_smul f c _ }
  exact ⟨μ, fun x g ↦ by simp [μ, mul_one]⟩

/-- `prodLinearCA G f` is a `K`-linear cellular automaton. -/
theorem isLinearCA_prodLinearCA (f : A →ₗ[K] A) : IsLinearCA K (prodLinearCA G f) :=
  ⟨{1}, hasLinearMemorySet_prodLinearCA f⟩

/-- `prodLinearCA G f` is surjective if and only if `f` is surjective. -/
theorem surjective_prodLinearCA_iff (f : A →ₗ[K] A) :
    Function.Surjective (prodLinearCA G f) ↔ Function.Surjective f := by
  refine ⟨fun h a ↦ let ⟨x, hx⟩ := h (Function.const G a); ⟨x 1, congr_fun hx 1⟩, fun h x ↦ ?_⟩
  choose y hy using fun g ↦ h (x g); exact ⟨y, funext hy⟩

/-- `prodLinearCA G f` is nilpotent if and only if `f` is nilpotent. -/
theorem isNilpotentMap_prodLinearCA_iff (f : A →ₗ[K] A) :
    Dynamics.IsNilpotentMap (prodLinearCA G f) ↔ Dynamics.IsNilpotentMap f := by
  simp only [Dynamics.isNilpotentMap_iff]
  refine ⟨fun ⟨x₀, n₀, hn₀, h⟩ ↦ ⟨x₀ 1, n₀, hn₀, fun a ↦ by
      simpa [prodLinearCA_iterate] using congr_fun (h (Function.const G a)) 1⟩,
    fun ⟨a₀, n₀, hn₀, h⟩ ↦ ⟨Function.const G a₀, n₀, hn₀, fun x ↦ funext fun g ↦ by
      rw [prodLinearCA_iterate]; exact h (x g)⟩⟩

/-- If `prodLinearCA G f` is pointwise nilpotent, then `f` is pointwise nilpotent. -/
theorem isPointwiseNilpotent_of_prodLinearCA {f : A →ₗ[K] A}
    (h : Dynamics.IsPointwiseNilpotent (prodLinearCA G f)) :
    Dynamics.IsPointwiseNilpotent f := by
  rw [Dynamics.isPointwiseNilpotent_iff] at h ⊢; rcases h with ⟨x₀, hx₀⟩
  refine ⟨x₀ 1, fun a ↦ ?_⟩; rcases hx₀ (Function.const G a) with ⟨n₀, hn₀, h⟩
  exact ⟨n₀, hn₀, fun n hn ↦ by simpa [prodLinearCA_iterate] using congr_fun (h n hn) 1⟩

/-- Over a finite group `G`, `prodLinearCA G f` is pointwise nilpotent iff `f` is pointwise
nilpotent. -/
theorem isPointwiseNilpotent_prodLinearCA_iff_of_finite [Finite G] (f : A →ₗ[K] A) :
    Dynamics.IsPointwiseNilpotent (prodLinearCA G f) ↔ Dynamics.IsPointwiseNilpotent f := by
  refine ⟨isPointwiseNilpotent_of_prodLinearCA, fun hf ↦ ?_⟩
  classical
  have : Fintype G := Fintype.ofFinite G
  rw [Dynamics.isPointwiseNilpotent_iff] at hf ⊢; rcases hf with ⟨a₀, ha₀⟩
  refine ⟨Function.const G a₀, fun x ↦ ?_⟩; choose n_g _ hn_eq using fun g : G ↦ ha₀ (x g)
  refine ⟨max 1 (Finset.univ.sup n_g), le_max_left _ _, fun n hn ↦ funext fun g ↦ ?_⟩
  rw [prodLinearCA_iterate]
  exact hn_eq g n
    ((Finset.le_sup (f := n_g) (Finset.mem_univ g)).trans ((le_max_right 1 _).trans hn))

/-- Over an infinite group `G`, `prodLinearCA G f` is pointwise nilpotent iff `f` is globally
nilpotent. -/
theorem isPointwiseNilpotent_prodLinearCA_iff_of_infinite [Infinite G] (f : A →ₗ[K] A) :
    Dynamics.IsPointwiseNilpotent (prodLinearCA G f) ↔ Dynamics.IsNilpotentMap f := by
  refine ⟨fun hpw ↦ ?_, fun hnil ↦
    ((isNilpotentMap_prodLinearCA_iff (G := G) f).mpr hnil).isPointwiseNilpotent⟩
  classical
  rw [Dynamics.isPointwiseNilpotent_iff] at hpw; rcases hpw with ⟨x₀, hx₀⟩
  have hx₀_const : ∀ g : G, x₀ g = x₀ 1 := by
    rcases hx₀ (0 : G → A) with ⟨n₀, _, hn₀⟩; intro g
    have hg := congr_fun (hn₀ n₀ le_rfl) g; have h1 := congr_fun (hn₀ n₀ le_rfl) 1
    rw [prodLinearCA_iterate] at hg h1; exact hg.symm.trans h1
  by_contra hnot
  have hex : ∀ k : ℕ, ∃ a : A, f^[k + 1] a ≠ x₀ 1 := fun k ↦ by
    by_contra hall; push Not at hall
    exact hnot (Dynamics.isNilpotentMap_iff.mpr ⟨x₀ 1, k + 1, Nat.succ_pos k, hall⟩)
  choose a ha using hex
  let emb : ℕ ↪ G := Infinite.natEmbedding G
  let x : G → A := fun g ↦ if hg : ∃ k : ℕ, emb k = g then a hg.choose else 0
  have hx_emb : ∀ k : ℕ, x (emb k) = a k := fun k ↦ by
    have hmem : ∃ m : ℕ, emb m = emb k := ⟨k, rfl⟩
    dsimp only [x]; rw [dite_eq_left_of_eq_true (eq_true hmem), emb.injective hmem.choose_spec]
  rcases hx₀ x with ⟨n₀, _, hn₀⟩
  have heq := congr_fun (hn₀ (n₀ + 1) (Nat.le_succ n₀)) (emb n₀)
  rw [prodLinearCA_iterate, hx_emb, hx₀_const] at heq; exact ha n₀ heq

/-- Disproof of the unrestricted pointwise-nilpotency equivalence: over any infinite group `G`, if
`f` is not globally nilpotent, then `prodLinearCA G f` is not pointwise nilpotent. -/
theorem not_isPointwiseNilpotent_prodLinearCA_of_infinite_of_not_isNilpotentMap [Infinite G]
    {f : A →ₗ[K] A} (hnot : ¬ Dynamics.IsNilpotentMap f) :
    ¬ Dynamics.IsPointwiseNilpotent (prodLinearCA G f) := by
  rwa [isPointwiseNilpotent_prodLinearCA_iff_of_infinite]
end ProductLinearCA

/-! ### Section 7.3, Example (1): Trivial limit set without pointwise nilpotency -/

section Example1
variable {K G A : Type*} [Field K] [Group G] [AddCommGroup A] [Module K A]

/-- Over any group `G` and any infinite-dimensional vector space `A`, there exists `f : A →ₗ[K] A`
with `limitSet f = {0}` and `limitSet (prodLinearCA G f) = {0}` such that `prodLinearCA G f` is
neither pointwise nilpotent nor nilpotent. -/
theorem exists_limitSet_zero_not_isPointwiseNilpotent (hA : ¬ FiniteDimensional K A) :
    ∃ f : A →ₗ[K] A,
      Dynamics.limitSet f = {0} ∧
      Dynamics.limitSet (prodLinearCA G f) = {0} ∧
      ¬ Dynamics.IsPointwiseNilpotent (prodLinearCA G f) ∧
      ¬ Dynamics.IsNilpotentMap (prodLinearCA G f) := by
  classical
  let b := Module.Basis.ofVectorSpace K A
  have hinf : Infinite (Module.Basis.ofVectorSpaceIndex K A) :=
    infinite_ofVectorSpaceIndex_of_not_finiteDimensional hA
  let emb : ℕ ↪ Module.Basis.ofVectorSpaceIndex K A := Infinite.natEmbedding _
  let f : A →ₗ[K] A := basisNatEndo b emb fun n ↦ b (emb (n + 1))
  have hlim_f : Dynamics.limitSet f = {0} := by
    have hnat : Dynamics.limitSet (· + 1 : ℕ → ℕ) = ∅ := by
      ext k; simp only [Dynamics.mem_limitSet_iff, Set.mem_empty_iff_false, iff_false]
      intro hk; rcases hk (k + 1) with ⟨r, hr⟩; rw [nat_add_one_iterate] at hr; omega
    rw [limitSet_basisNatEndo_natMap b emb (· + 1), hnat, Set.image_empty, Submodule.span_empty,
      Submodule.bot_coe]
  have hlim_tau : Dynamics.limitSet (prodLinearCA G f) = {0} := by
    rw [limitSet_prodLinearCA, hlim_f]; ext x; simp [funext_iff]
  have hnot_pw_f : ¬ Dynamics.IsPointwiseNilpotent f := by
    rw [Dynamics.isPointwiseNilpotent_iff_zero]
    intro hpw; rcases hpw (b (emb 0)) with ⟨n₀, _, hn₀⟩
    have hzero := hn₀ n₀ le_rfl
    rw [basisNatEndo_natMap_iterate_emb b emb (· + 1), nat_add_one_iterate] at hzero
    exact b.ne_zero (emb (0 + n₀)) hzero
  have hnot_pw_tau : ¬ Dynamics.IsPointwiseNilpotent (prodLinearCA G f) :=
    fun h ↦ hnot_pw_f (isPointwiseNilpotent_of_prodLinearCA h)
  exact ⟨f, hlim_f, hlim_tau, hnot_pw_tau, fun h ↦ hnot_pw_tau h.isPointwiseNilpotent⟩
end Example1

/-! ### Subsection 7.3, Example (2): Shift-down operator, repairs, and counterexamples -/

section Example2
variable {K G A : Type*} [Field K] [Group G] [AddCommGroup A] [Module K A]

/-- Faithful general analysis of the shift-down operator `f(e_0) = 0`, `f(e_{n+1}) = e_n`,
`f|_{A_2} = 0` on any infinite-dimensional vector space `A = A_1 ⊕ A_2`: `f` is pointwise
nilpotent and not nilpotent, `limitSet f = A_1`, and `limitSet (prodLinearCA G f) = A_1^G`. -/
theorem exists_shiftDown_linearMap_of_not_finiteDimensional (hA : ¬ FiniteDimensional K A) :
    ∃ (e : ℕ → A) (A₂ : Submodule K A) (f : A →ₗ[K] A),
      LinearIndependent K e ∧ IsCompl (Submodule.span K (Set.range e)) A₂ ∧
      f (e 0) = 0 ∧ (∀ n : ℕ, f (e (n + 1)) = e n) ∧ (∀ a ∈ A₂, f a = 0) ∧
      Dynamics.IsPointwiseNilpotent f ∧ ¬ Dynamics.IsNilpotentMap f ∧
      ¬ Dynamics.IsNilpotentMap (prodLinearCA G f) ∧
      Dynamics.limitSet f = (Submodule.span K (Set.range e) : Set A) ∧
      Dynamics.limitSet (prodLinearCA G f) =
        {x : G → A | ∀ g : G, x g ∈ Submodule.span K (Set.range e)} := by
  classical
  let b := Module.Basis.ofVectorSpace K A
  have hinf : Infinite (Module.Basis.ofVectorSpaceIndex K A) :=
    infinite_ofVectorSpaceIndex_of_not_finiteDimensional hA
  let emb : ℕ ↪ Module.Basis.ofVectorSpaceIndex K A := Infinite.natEmbedding _
  let e : ℕ → A := fun n ↦ b (emb n)
  let A₁ : Submodule K A := Submodule.span K (Set.range e)
  let A₂ : Submodule K A := Submodule.span K (b '' (Set.range emb)ᶜ)
  let f : A →ₗ[K] A := basisNatEndo b emb fun n ↦ match n with | 0 => 0 | k + 1 => e k
  let sUp : A →ₗ[K] A := basisNatEndo b emb fun n ↦ e (n + 1)
  have hcompl : IsCompl (Submodule.span K (Set.range e)) A₂ := by
    rw [show Set.range e = b '' Set.range emb by ext x; simp [e]]
    exact isCompl_span_image_compl b (Set.range emb)
  have hf0 : f (e 0) = 0 := basisNatEndo_apply_emb b emb _ 0
  have hf_succ : ∀ n : ℕ, f (e (n + 1)) = e n := fun n ↦ basisNatEndo_apply_emb b emb _ (n + 1)
  have hf_iter_emb : ∀ m n : ℕ, f^[m] (e n) = if m ≤ n then e (n - m) else 0 := fun m ↦ by
    induction m with
    | zero => intro n; simp
    | succ m ih =>
      intro n; rw [Function.iterate_succ_apply]
      cases n with
      | zero => rw [hf0]; simp [(Function.IsFixedPt.iterate (map_zero f) m).eq]
      | succ k =>
        rw [hf_succ, ih]
        by_cases hmk : m ≤ k
        · simp [hmk, Nat.succ_le_succ hmk]
        · simp [hmk, show ¬ m + 1 ≤ k + 1 from fun h ↦ hmk (Nat.le_of_succ_le_succ h)]
  have hf_pw : Dynamics.IsPointwiseNilpotent f := by
    rw [Dynamics.isPointwiseNilpotent_iff_zero]; intro x
    let deg : Module.Basis.ofVectorSpaceIndex K A → ℕ :=
      fun i ↦ if hi : ∃ n : ℕ, emb n = i then hi.choose + 1 else 1
    refine ⟨max 1 ((b.repr x).support.sup deg), le_max_left _ _, fun n hn ↦ ?_⟩
    rw [← basis_sum_support_repr b x, linearMap_iterate_eq_pow, map_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_; rw [map_smul, ← linearMap_iterate_eq_pow]
    have hdeg_le : deg i ≤ n :=
      (Finset.le_sup (f := deg) hi).trans ((le_max_right 1 _).trans hn)
    by_cases himem : i ∈ Set.range emb
    · rcases himem with ⟨k, rfl⟩
      have hex : ∃ m : ℕ, emb m = emb k := ⟨k, rfl⟩
      have hdeg_k : deg (emb k) = k + 1 := by
        dsimp only [deg]; rw [dite_eq_left_of_eq_true (eq_true hex), emb.injective hex.choose_spec]
      rw [hdeg_k] at hdeg_le
      rw [show b (emb k) = e k from rfl, hf_iter_emb,
        ite_eq_right_of_eq_false _ _ (eq_false (by omega)), smul_zero]
    · rw [basisNatEndo_iterate_not_mem b emb _ (le_trans (le_max_left 1 _) hn) himem, smul_zero]
  have hf_not_nil : ¬ Dynamics.IsNilpotentMap f := by
    rw [Dynamics.isNilpotentMap_iff_exists_iterate_eq_zero]; rintro ⟨n₀, _, hn₀⟩
    have h0 : f^[n₀] (e n₀) = 0 := congr_fun hn₀ (e n₀)
    rw [hf_iter_emb] at h0; simp only [le_rfl, ↓reduceIte, Nat.sub_self] at h0
    exact b.ne_zero (emb 0) h0
  have hf_range_le : LinearMap.range f ≤ A₁ := by
    rintro _ ⟨x, rfl⟩; rw [← basis_sum_support_repr b x, map_sum]
    refine Submodule.sum_mem A₁ fun i _ ↦ ?_; rw [map_smul]; refine Submodule.smul_mem A₁ _ ?_
    by_cases hi : i ∈ Set.range emb
    · rcases hi with ⟨n, rfl⟩; cases n with
      | zero => simp [e, hf0]
      | succ k => rw [show b (emb (k + 1)) = e (k + 1) from rfl, hf_succ]
                  exact Submodule.subset_span ⟨k, rfl⟩
    · rw [basisNatEndo_apply_not_mem b emb _ hi]; exact A₁.zero_mem
  have hsUp_mem : ∀ y ∈ A₁, sUp y ∈ A₁ ∧ f (sUp y) = y := fun y hy ↦ by
    refine Submodule.span_induction (p := fun y _ ↦ sUp y ∈ A₁ ∧ f (sUp y) = y) ?_ (by simp)
      (fun _ _ _ _ hu hv ↦ ⟨by rw [map_add]; exact A₁.add_mem hu.1 hv.1,
        by rw [map_add, map_add, hu.2, hv.2]⟩)
      (fun c _ _ hu ↦ ⟨by rw [map_smul]; exact A₁.smul_mem c hu.1,
        by rw [map_smul, map_smul, hu.2]⟩) hy
    rintro _ ⟨n, rfl⟩; rw [show e n = b (emb n) from rfl, basisNatEndo_apply_emb]
    exact ⟨Submodule.subset_span ⟨n + 1, rfl⟩, hf_succ n⟩
  have hlim_f : Dynamics.limitSet f = (A₁ : Set A) := by
    ext y; rw [Dynamics.mem_limitSet_iff, SetLike.mem_coe]
    refine ⟨fun hy ↦ let ⟨x, hx⟩ := hy 1; hx ▸ hf_range_le ⟨x, rfl⟩, fun hy m ↦ ⟨sUp^[m] y, ?_⟩⟩
    induction m generalizing y with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
        ih (sUp y) (hsUp_mem y hy).1, (hsUp_mem y hy).2]
  exact ⟨e, A₂, f, b.linearIndependent.comp emb emb.injective, hcompl, hf0, hf_succ,
    fun _ ha ↦ basisNatEndo_apply_mem_span_compl b emb _ ha, hf_pw, hf_not_nil,
    fun h ↦ hf_not_nil ((isNilpotentMap_prodLinearCA_iff (G := G) f).mp h), hlim_f,
    by rw [limitSet_prodLinearCA, hlim_f]; rfl⟩

/-- The shift-down linear operator for a countable basis `b : Module.Basis ℕ K A`, sending
`b 0 ↦ 0` and `b (n + 1) ↦ b n` (repaired `A₂ = ⊥` case of Example (2)). -/
noncomputable def shiftDownLinearMap (b : Module.Basis ℕ K A) : A →ₗ[K] A :=
  b.constr K fun n ↦ match n with | 0 => 0 | k + 1 => b k
theorem shiftDownLinearMap_def (b : Module.Basis ℕ K A) :
    shiftDownLinearMap b = b.constr K fun n ↦ match n with | 0 => 0 | k + 1 => b k := rfl
@[simp, grind =]
theorem shiftDownLinearMap_zero (b : Module.Basis ℕ K A) : shiftDownLinearMap b (b 0) = 0 := by
  simp [shiftDownLinearMap, Module.Basis.constr_basis]
@[simp, grind =]
theorem shiftDownLinearMap_succ (b : Module.Basis ℕ K A) (n : ℕ) :
    shiftDownLinearMap b (b (n + 1)) = b n := by
  simp [shiftDownLinearMap, Module.Basis.constr_basis]

private lemma shiftDownLinearMap_iterate_basis (b : Module.Basis ℕ K A) (m n : ℕ) :
    (shiftDownLinearMap b)^[m] (b n) = if m ≤ n then b (n - m) else 0 := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    cases n with
    | zero => rw [shiftDownLinearMap_zero]; simp [(Function.IsFixedPt.iterate (map_zero _) m).eq]
    | succ k =>
      rw [shiftDownLinearMap_succ, ih]
      by_cases hmk : m ≤ k
      · simp [hmk, Nat.succ_le_succ hmk]
      · simp [hmk, show ¬ m + 1 ≤ k + 1 from fun h ↦ hmk (Nat.le_of_succ_le_succ h)]

/-- `shiftDownLinearMap b` is surjective on a space with countable basis `b`. -/
theorem surjective_shiftDownLinearMap (b : Module.Basis ℕ K A) :
    Function.Surjective (shiftDownLinearMap b) := by
  let sUp : A →ₗ[K] A := b.constr K fun n ↦ b (n + 1)
  have hcomp : (shiftDownLinearMap b).comp sUp = LinearMap.id := by
    apply b.ext; intro n; simp [sUp, Module.Basis.constr_basis]
  exact fun y ↦ ⟨sUp y, LinearMap.congr_fun hcomp y⟩
/-- `prodLinearCA G (shiftDownLinearMap b)` is surjective for a countable basis `b`. -/
theorem surjective_prodLinearCA_shiftDownLinearMap (b : Module.Basis ℕ K A) :
    Function.Surjective (prodLinearCA G (shiftDownLinearMap b)) :=
  (surjective_prodLinearCA_iff (G := G) (shiftDownLinearMap b)).mpr
    (surjective_shiftDownLinearMap b)
/-- The limit set of `prodLinearCA G (shiftDownLinearMap b)` is `Set.univ`. -/
theorem limitSet_prodLinearCA_shiftDownLinearMap (b : Module.Basis ℕ K A) :
    Dynamics.limitSet (prodLinearCA G (shiftDownLinearMap b)) = Set.univ :=
  (Dynamics.limitSet_eq_univ_iff_surjective _).mpr
    (surjective_prodLinearCA_shiftDownLinearMap (G := G) b)
/-- `shiftDownLinearMap b` is pointwise nilpotent. -/
theorem isPointwiseNilpotent_shiftDownLinearMap (b : Module.Basis ℕ K A) :
    Dynamics.IsPointwiseNilpotent (shiftDownLinearMap b) := by
  rw [Dynamics.isPointwiseNilpotent_iff_zero]; intro x
  refine ⟨(b.repr x).support.sup id + 1, Nat.succ_pos _, fun n hn ↦ ?_⟩
  rw [← basis_sum_support_repr b x, linearMap_iterate_eq_pow, map_sum]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [map_smul, ← linearMap_iterate_eq_pow, shiftDownLinearMap_iterate_basis]
  have hkle : k ≤ (b.repr x).support.sup id := Finset.le_sup (f := id) hk
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), smul_zero]
/-- `shiftDownLinearMap b` is not nilpotent. -/
theorem not_isNilpotentMap_shiftDownLinearMap (b : Module.Basis ℕ K A) :
    ¬ Dynamics.IsNilpotentMap (shiftDownLinearMap b) := by
  rw [Dynamics.isNilpotentMap_iff_exists_iterate_eq_zero]; rintro ⟨n₀, _, hn₀⟩
  have h0 : (shiftDownLinearMap b)^[n₀] (b n₀) = 0 := congr_fun hn₀ (b n₀)
  rw [shiftDownLinearMap_iterate_basis] at h0; simp only [le_rfl, ↓reduceIte, Nat.sub_self] at h0
  exact b.ne_zero 0 h0
/-- `prodLinearCA G (shiftDownLinearMap b)` is not nilpotent. -/
theorem not_isNilpotentMap_prodLinearCA_shiftDownLinearMap (b : Module.Basis ℕ K A) :
    ¬ Dynamics.IsNilpotentMap (prodLinearCA G (shiftDownLinearMap b)) := by
  rw [isNilpotentMap_prodLinearCA_iff]; exact not_isNilpotentMap_shiftDownLinearMap b
/-- Repaired Example (2): over a finite group `G`, `prodLinearCA G (shiftDownLinearMap b)` is
pointwise nilpotent (as well as surjective and not nilpotent). -/
theorem isPointwiseNilpotent_prodLinearCA_shiftDownLinearMap_of_finite [Finite G]
    (b : Module.Basis ℕ K A) :
    Dynamics.IsPointwiseNilpotent (prodLinearCA G (shiftDownLinearMap b)) :=
  (isPointwiseNilpotent_prodLinearCA_iff_of_finite (G := G) _).mpr
    (isPointwiseNilpotent_shiftDownLinearMap b)
/-- Over an infinite group `G`, `prodLinearCA G (shiftDownLinearMap b)` is not pointwise
nilpotent even though `shiftDownLinearMap b` is pointwise nilpotent and surjective. -/
theorem not_isPointwiseNilpotent_prodLinearCA_shiftDownLinearMap_of_infinite [Infinite G]
    (b : Module.Basis ℕ K A) :
    ¬ Dynamics.IsPointwiseNilpotent (prodLinearCA G (shiftDownLinearMap b)) :=
  not_isPointwiseNilpotent_prodLinearCA_of_infinite_of_not_isNilpotentMap
    (not_isNilpotentMap_shiftDownLinearMap b)
private lemma not_finiteDimensional_nat_finsupp_rat : ¬ FiniteDimensional ℚ (ℕ →₀ ℚ) := by
  intro _; obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℚ) (M := ℕ →₀ ℚ)
  have : Finite ℕ := basis_finite_of_finite_spans s.finite_toSet hs Finsupp.basisSingleOne
  exact not_finite ℕ
/-- Concrete counterexample to the unrestricted pointwise-nilpotency equivalence and to Example (2)
over infinite groups: on `G = Multiplicative ℤ` and `A = ℕ →₀ ℚ` (`A₂ = ⊥`), `f` is surjective
and pointwise nilpotent with `limitSet τ_f = Set.univ`, yet `τ_f` is not pointwise nilpotent. -/
theorem erratum_pointwiseNilpotent_prodLinearCA_infinite_group :
    ∃ f : (ℕ →₀ ℚ) →ₗ[ℚ] (ℕ →₀ ℚ), ¬ FiniteDimensional ℚ (ℕ →₀ ℚ) ∧
      f (Finsupp.single 0 1) = 0 ∧ (∀ n : ℕ, f (Finsupp.single (n + 1) 1) = Finsupp.single n 1) ∧
      Function.Surjective f ∧ Dynamics.limitSet (prodLinearCA (Multiplicative ℤ) f) = Set.univ ∧
      Dynamics.IsPointwiseNilpotent f ∧
      ¬ Dynamics.IsPointwiseNilpotent (prodLinearCA (Multiplicative ℤ) f) := by
  let b : Module.Basis ℕ ℚ (ℕ →₀ ℚ) := Finsupp.basisSingleOne
  exact ⟨shiftDownLinearMap b, not_finiteDimensional_nat_finsupp_rat,
    by simpa [b] using shiftDownLinearMap_zero b,
    fun n ↦ by simpa [b] using shiftDownLinearMap_succ b n, surjective_shiftDownLinearMap b,
    limitSet_prodLinearCA_shiftDownLinearMap (G := Multiplicative ℤ) b,
    isPointwiseNilpotent_shiftDownLinearMap b,
    not_isPointwiseNilpotent_prodLinearCA_shiftDownLinearMap_of_infinite (G := Multiplicative ℤ) b⟩

/-- Concrete counterexample to the unrestricted surjectivity and full-limit-set claim in
Example (2): on `A = (ℕ →₀ ℚ) × ℚ` with `e n = (Finsupp.single n 1, 0)` and nontrivial complement
`A₂ = {0} × ℚ`, neither `f` nor `prodLinearCA G f` is surjective and
`limitSet (prodLinearCA G f) ≠ Set.univ`. -/
theorem erratum_example2_not_surjective_of_nontrivial_complement :
    ∃ (e : ℕ → (ℕ →₀ ℚ) × ℚ) (A₂ : Submodule ℚ ((ℕ →₀ ℚ) × ℚ))
      (f : ((ℕ →₀ ℚ) × ℚ) →ₗ[ℚ] ((ℕ →₀ ℚ) × ℚ)),
      ¬ FiniteDimensional ℚ ((ℕ →₀ ℚ) × ℚ) ∧ LinearIndependent ℚ e ∧
      IsCompl (Submodule.span ℚ (Set.range e)) A₂ ∧ A₂ ≠ ⊥ ∧
      f (e 0) = 0 ∧ (∀ n : ℕ, f (e (n + 1)) = e n) ∧ (∀ a ∈ A₂, f a = 0) ∧
      ¬ Function.Surjective f ∧ ¬ Function.Surjective (prodLinearCA G f) ∧
      Dynamics.limitSet (prodLinearCA G f) ≠ Set.univ := by
  let b : Module.Basis ℕ ℚ (ℕ →₀ ℚ) := Finsupp.basisSingleOne
  let e : ℕ → (ℕ →₀ ℚ) × ℚ := fun n ↦ (Finsupp.single n 1, 0)
  let A₁ : Submodule ℚ ((ℕ →₀ ℚ) × ℚ) := Submodule.span ℚ (Set.range e)
  let A₂ : Submodule ℚ ((ℕ →₀ ℚ) × ℚ) := LinearMap.ker (LinearMap.fst ℚ (ℕ →₀ ℚ) ℚ)
  let f : ((ℕ →₀ ℚ) × ℚ) →ₗ[ℚ] ((ℕ →₀ ℚ) × ℚ) :=
    (LinearMap.inl ℚ (ℕ →₀ ℚ) ℚ).comp ((shiftDownLinearMap b).comp (LinearMap.fst ℚ (ℕ →₀ ℚ) ℚ))
  have hnot_fd : ¬ FiniteDimensional ℚ ((ℕ →₀ ℚ) × ℚ) := fun _ ↦
    not_finiteDimensional_nat_finsupp_rat
      (Module.Finite.of_surjective (LinearMap.fst ℚ (ℕ →₀ ℚ) ℚ) Prod.fst_surjective)
  have hlinInd : LinearIndependent ℚ e := by
    rw [show e = LinearMap.inl ℚ (ℕ →₀ ℚ) ℚ ∘ b by ext n <;> simp [e, b]]
    exact b.linearIndependent.map' (LinearMap.inl ℚ (ℕ →₀ ℚ) ℚ)
      (LinearMap.ker_eq_bot.mpr fun _ _ h ↦ congr_arg Prod.fst h)
  have hA₁_mem : ∀ p : (ℕ →₀ ℚ) × ℚ, p ∈ A₁ ↔ p.2 = 0 := fun p ↦ by
    refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
    · have hle : A₁ ≤ LinearMap.ker (LinearMap.snd ℚ (ℕ →₀ ℚ) ℚ) := by
        rw [Submodule.span_le]; rintro _ ⟨n, rfl⟩; simp [e]
      exact LinearMap.mem_ker.mp (hle hp)
    · have h1 : p.1 ∈ Submodule.span ℚ (Set.range b) := by rw [b.span_eq]; trivial
      have hset : LinearMap.inl ℚ (ℕ →₀ ℚ) ℚ '' Set.range b = Set.range e := by
        ext q; simp [e, b]
      rw [show p = LinearMap.inl ℚ (ℕ →₀ ℚ) ℚ p.1 from Prod.ext rfl hp]
      dsimp only [A₁]; rw [← hset, ← Submodule.map_span]; exact Submodule.mem_map_of_mem h1
  have hcompl : IsCompl A₁ A₂ := ⟨Submodule.disjoint_def.mpr fun p hp1 hp2 ↦
    Prod.ext (LinearMap.mem_ker.mp hp2) ((hA₁_mem p).mp hp1), by
    rw [codisjoint_iff, eq_top_iff]; intro p _
    rw [show p = (p.1, 0) + (0, p.2) by ext <;> simp]
    exact Submodule.add_mem_sup ((hA₁_mem (p.1, 0)).mpr rfl) (by simp [A₂])⟩
  have hA₂_ne : A₂ ≠ ⊥ := fun hbot ↦ by
    have hmem : ((0 : ℕ →₀ ℚ), (1 : ℚ)) ∈ A₂ := by simp [A₂]
    rw [hbot, Submodule.mem_bot] at hmem; exact one_ne_zero (congr_arg Prod.snd hmem)
  have hf_not_surj : ¬ Function.Surjective f := fun hsurj ↦ by
    obtain ⟨p, hp⟩ := hsurj (0, 1); have := congr_arg Prod.snd hp; simp [f] at this
  have htau_not_surj : ¬ Function.Surjective (prodLinearCA G f) :=
    fun h ↦ hf_not_surj ((surjective_prodLinearCA_iff (G := G) f).mp h)
  refine ⟨e, A₂, f, hnot_fd, hlinInd, hcompl, hA₂_ne, ?_, ?_, ?_, hf_not_surj, htau_not_surj,
    fun h ↦ htau_not_surj ((Dynamics.limitSet_eq_univ_iff_surjective _).mp h)⟩
  · ext <;> simp [f, e, show Finsupp.single 0 (1 : ℚ) = b 0 from rfl]
  · intro n; ext <;> simp [f, e, show Finsupp.single (n + 1) (1 : ℚ) = b (n + 1) from rfl,
      show Finsupp.single n (1 : ℚ) = b n from rfl]
  · intro a ha; have ha1 : a.1 = 0 := LinearMap.mem_ker.mp ha; ext <;> simp [f, ha1]
end Example2

/-! ### Section 7.3, Example (3): Non-strict invariance of the limit set -/

section Example3

/-- Explicit model on `ℕ` for Example (3): `0 ↦ 0`, `1 ↦ 0`, and `Nat.pair a b + 2` represents
the element at distance `a + 1` above `1` with `b` elements strictly above it in a finite chain
terminating at `1 ↦ 0`. -/
def ex3NatMap : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | m + 2 => match (Nat.unpair m).1 with
    | 0 => 1
    | a + 1 => Nat.pair a ((Nat.unpair m).2 + 1) + 2
theorem ex3NatMap_def (n : ℕ) :
    ex3NatMap n = match n with
      | 0 => 0 | 1 => 0
      | m + 2 => match (Nat.unpair m).1 with
        | 0 => 1 | a + 1 => Nat.pair a ((Nat.unpair m).2 + 1) + 2 := by cases n <;> rfl
@[simp, grind =] theorem ex3NatMap_zero : ex3NatMap 0 = 0 := rfl
@[simp, grind =] theorem ex3NatMap_one : ex3NatMap 1 = 0 := rfl
private lemma ex3NatMap_pair_zero (b : ℕ) : ex3NatMap (Nat.pair 0 b + 2) = 1 := by
  simp [ex3NatMap, Nat.unpair_pair]
private lemma ex3NatMap_pair_succ (a b : ℕ) :
    ex3NatMap (Nat.pair (a + 1) b + 2) = Nat.pair a (b + 1) + 2 := by
  simp [ex3NatMap, Nat.unpair_pair]
private lemma ex3NatMap_iterate_pair (a b : ℕ) :
    ex3NatMap^[a + 1] (Nat.pair a b + 2) = 1 := by
  induction a generalizing b with
  | zero => simp [ex3NatMap_pair_zero]
  | succ a ih => rw [Function.iterate_succ_apply, ex3NatMap_pair_succ, ih (b + 1)]
private lemma ex3NatMap_iterate_eq_pair_le (k : ℕ) :
    ∀ (a b x : ℕ), ex3NatMap^[k] x = Nat.pair a b + 2 → k ≤ b := by
  induction k with
  | zero => intro _ b _ _; exact Nat.zero_le b
  | succ k ih =>
    intro a b x hEq; rw [Function.iterate_succ_apply'] at hEq
    generalize hy : ex3NatMap^[k] x = y at hEq
    rcases y with _ | _ | m
    · simp [ex3NatMap_zero] at hEq
    · simp [ex3NatMap_one] at hEq
    · simp only [ex3NatMap] at hEq
      cases ha' : (Nat.unpair m).1 with
      | zero => simp [ha'] at hEq
      | succ c =>
        simp only [ha'] at hEq
        have hpair : Nat.pair c ((Nat.unpair m).2 + 1) = Nat.pair a b := by omega
        have hcb : c = a ∧ (Nat.unpair m).2 + 1 = b := by
          simpa [Nat.unpair_pair] using congr_arg Nat.unpair hpair
        have hy_eq : ex3NatMap^[k] x = Nat.pair (a + 1) (Nat.unpair m).2 + 2 := by
          calc ex3NatMap^[k] x = m + 2 := hy
            _ = Nat.pair (Nat.unpair m).1 (Nat.unpair m).2 + 2 := by rw [Nat.pair_unpair]
            _ = Nat.pair (a + 1) (Nat.unpair m).2 + 2 := by rw [ha', hcb.1]
        have hle := ih (a + 1) (Nat.unpair m).2 x hy_eq; omega
/-- The limit set of `ex3NatMap` is `{0, 1}`. -/
theorem limitSet_ex3NatMap : Dynamics.limitSet ex3NatMap = {0, 1} := by
  ext n; rw [Dynamics.mem_limitSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hn ↦ ?_, fun hn m ↦ ?_⟩
  · rcases n with _ | _ | m
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso; rcases hn ((Nat.unpair m).2 + 1) with ⟨x, hx⟩
      have hEq : ex3NatMap^[(Nat.unpair m).2 + 1] x =
          Nat.pair (Nat.unpair m).1 (Nat.unpair m).2 + 2 := by rwa [Nat.pair_unpair]
      have hle := ex3NatMap_iterate_eq_pair_le ((Nat.unpair m).2 + 1)
        (Nat.unpair m).1 (Nat.unpair m).2 x hEq; omega
  · rcases hn with rfl | rfl
    · exact ⟨0, (Function.IsFixedPt.iterate ex3NatMap_zero m).eq⟩
    · rcases m with _ | a
      · exact ⟨1, rfl⟩
      · exact ⟨Nat.pair a 0 + 2, ex3NatMap_iterate_pair a 0⟩
/-- The image of the limit set of `ex3NatMap` is `{0}`, strictly contained in `{0, 1}`. -/
theorem image_limitSet_ex3NatMap : ex3NatMap '' Dynamics.limitSet ex3NatMap = {0} := by
  rw [limitSet_ex3NatMap, Set.image_pair, ex3NatMap_zero, ex3NatMap_one, Set.pair_eq_singleton]

variable {K G A : Type*} [Field K] [Group G] [AddCommGroup A] [Module K A]

/-- Over any group `G` and any infinite-dimensional vector space `A`, there exists a linear map
`f : A →ₗ[K] A` such that `limitSet f = span {e 0, e 1}`, `f '' limitSet f = span {e 0}`, and
`τ_f '' limitSet τ_f ⊂ limitSet τ_f` strictly. -/
theorem exists_image_limitSet_ssubset_limitSet (hA : ¬ FiniteDimensional K A) :
    ∃ (e : ℕ → A) (f : A →ₗ[K] A),
      LinearIndependent K e ∧
      Dynamics.limitSet f = (Submodule.span K ({e 0, e 1} : Set A) : Set A) ∧
      f '' Dynamics.limitSet f = (Submodule.span K ({e 0} : Set A) : Set A) ∧
      prodLinearCA G f '' Dynamics.limitSet (prodLinearCA G f) ⊂
        Dynamics.limitSet (prodLinearCA G f) := by
  classical
  let b := Module.Basis.ofVectorSpace K A
  have hinf : Infinite (Module.Basis.ofVectorSpaceIndex K A) :=
    infinite_ofVectorSpaceIndex_of_not_finiteDimensional hA
  let emb : ℕ ↪ Module.Basis.ofVectorSpaceIndex K A := Infinite.natEmbedding _
  let e : ℕ → A := fun n ↦ b (emb n)
  let f : A →ₗ[K] A := basisNatEndo b emb fun n ↦ e (ex3NatMap n)
  have hf_emb : ∀ n : ℕ, f (e n) = e (ex3NatMap n) := fun n ↦ basisNatEndo_apply_emb b emb _ n
  have hlim_f : Dynamics.limitSet f = (Submodule.span K ({e 0, e 1} : Set A) : Set A) := by
    rw [limitSet_basisNatEndo_natMap b emb ex3NatMap, limitSet_ex3NatMap, Set.image_pair]
  have himg_f : f '' Dynamics.limitSet f = (Submodule.span K ({e 0} : Set A) : Set A) := by
    rw [hlim_f]; change ((Submodule.span K ({e 0, e 1} : Set A)).map f : Set A) = _
    rw [Submodule.map_span, Set.image_pair, hf_emb 0, hf_emb 1, ex3NatMap_zero, ex3NatMap_one,
      Set.pair_eq_singleton]
  have he1_not_span0 : e 1 ∉ Submodule.span K ({e 0} : Set A) := fun hmem ↦ by
    rw [show ({e 0} : Set A) = b '' {emb 0} by simp [e]] at hmem
    have hnot : emb 1 ∉ ({emb 0} : Set _) := fun hEq ↦
      Nat.one_ne_zero (emb.injective (Set.mem_singleton_iff.mp hEq))
    have hzero := basis_repr_eq_zero_of_mem_span b hnot hmem; simp [e] at hzero
  have hssub :
      prodLinearCA G f '' Dynamics.limitSet (prodLinearCA G f) ⊂
        Dynamics.limitSet (prodLinearCA G f) := by
    rw [Set.ssubset_iff_subset_ne]
    refine ⟨Set.image_subset_iff.mpr (Dynamics.mapsTo_limitSet (prodLinearCA G f)), fun hEq ↦ ?_⟩
    have hconst_mem : Function.const G (e 1) ∈ Dynamics.limitSet (prodLinearCA G f) := by
      rw [limitSet_prodLinearCA, hlim_f]
      exact fun _ ↦ Submodule.subset_span (Set.mem_insert_of_mem (e 0) (Set.mem_singleton (e 1)))
    rw [← hEq, image_limitSet_prodLinearCA, himg_f] at hconst_mem
    exact he1_not_span0 (hconst_mem 1)
  exact ⟨e, f, b.linearIndependent.comp emb emb.injective, hlim_f, himg_f, hssub⟩
end Example3

end

end Papers.arxiv_2011_14191
