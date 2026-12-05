module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Papers.arxiv_2011_14191.Basic
public import TauCeti.GroupTheory.Amenable.Foelner

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Linear Garden of Eden Theorem for Strongly Irreducible Linear SFTs

This module proves the Linear Garden of Eden Theorem of Ceccherini-Silberstein and Coornaert
(2012) for linear cellular automata on linear subshifts over amenable groups (characterized by
`TauCeti.HasFoelnerSets G`) with finite-dimensional alphabet `A` over a field `K`.

## Main declarations

* `Papers.arxiv_2011_14191.rightInterior`: the right `E`-interior of a finite subset `F ⊆ G`,
  together with `rightInterior_def` and `mem_rightInterior`.
* `Papers.arxiv_2011_14191.exists_right_foelner_finset`: right Følner sets from
  `TauCeti.HasFoelnerSets G`.
* `Papers.arxiv_2011_14191.isPreInjectiveOn_of_surjective_of_hasFoelnerSets`: Moore's
  direction — every surjective linear cellular automaton on any linear subshift over a group with
  Følner sets is pre-injective.
* `Papers.arxiv_2011_14191.surjective_of_isPreInjectiveOn_of_isClosed_range_of_hasFoelnerSets`:
  Myhill's direction — every pre-injective linear cellular automaton with closed image on a
  strongly irreducible linear SFT over a group with Følner sets is surjective.
* `Papers.arxiv_2011_14191.surjective_iff_isPreInjectiveOn_of_isClosed_range_of_hasFoelnerSets`:
  the combined Linear Garden of Eden equivalence.

## Source correspondence

* T. Ceccherini-Silberstein and M. Coornaert, *A Garden of Eden theorem for linear subshifts*,
  Ergodic Theory Dynam. Systems 32 (2012), 81–102: Theorem 1.2 (cited in Ceccherini-Silberstein,
  Coornaert, Phung, *On linear shifts of finite type and their endomorphisms*, `arXiv:2011.14191`,
  Section 5, proof of Corollary 1.7).
-/

open Finset
open scoped Pointwise symmDiff

namespace Papers.arxiv_2011_14191

@[expose] public section

/-! ### Right Følner sets, interiors, and packing -/

section RightFoelner
variable {G : Type*} [Group G]

/-- The right `E`-interior of a finite subset `F ⊆ G`, consisting of elements `g ∈ F`
whose right translate `g * E` remains inside `F`. -/
def rightInterior [DecidableEq G] (F E : Finset G) : Finset G :=
  F.filter (fun g ↦ ∀ e ∈ E, g * e ∈ F)

theorem rightInterior_def [DecidableEq G] (F E : Finset G) :
    rightInterior F E = F.filter (fun g ↦ ∀ e ∈ E, g * e ∈ F) := rfl

@[simp, grind =] theorem mem_rightInterior [DecidableEq G] {F E : Finset G} {g : G} :
    g ∈ rightInterior F E ↔ g ∈ F ∧ ∀ e ∈ E, g * e ∈ F :=
  Finset.mem_filter

/-- Every group with left Følner sets admits right Følner sets: for any finite `K₀ ⊆ G` and
`ε > 0`, there is a finite nonempty `F ⊆ G` with `|(F * {k}) \ F| < ε · |F|` for all `k ∈ K₀`. -/
theorem exists_right_foelner_finset [DecidableEq G] (hG : TauCeti.HasFoelnerSets G)
    (K₀ : Finset G) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset G, F.Nonempty ∧ ∀ k ∈ K₀, (#((F * ({k} : Finset G)) \ F) : ℝ) < ε * #F := by
  obtain ⟨F₀, hF₀, hlt⟩ := (TauCeti.hasFoelnerSets_iff.mp hG) (K₀.image (·⁻¹)) ε hε
  refine ⟨F₀.image (·⁻¹), hF₀.image _, fun k hk ↦ ?_⟩
  have hcardF : #(F₀.image (·⁻¹)) = #F₀ := Finset.card_image_of_injective F₀ inv_injective
  have hcard : #((F₀.image (·⁻¹) * ({k} : Finset G)) \ F₀.image (·⁻¹)) ≤ #((k⁻¹ • F₀) ∆ F₀) := by
    refine Finset.card_le_card_of_injOn Inv.inv (fun x hx ↦ ?_)
      (fun _ _ _ _ hxy ↦ inv_injective hxy)
    rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_mul] at hx
    rcases hx with ⟨⟨f, hf, k', hk', rfl⟩, hnotF⟩
    rw [Finset.mem_singleton] at hk'; subst hk'
    rw [Finset.mem_image] at hf; rcases hf with ⟨f₀, hf₀, rfl⟩
    rw [Finset.mem_coe, Finset.mem_symmDiff]
    left
    refine ⟨?_, fun hmem ↦ hnotF (Finset.mem_image.mpr ⟨_, hmem, inv_inv _⟩)⟩
    rw [mul_inv_rev, inv_inv]
    exact Finset.smul_mem_smul_finset hf₀
  calc (#((F₀.image (·⁻¹) * ({k} : Finset G)) \ F₀.image (·⁻¹)) : ℝ)
      ≤ (#((k⁻¹ • F₀) ∆ F₀) : ℝ) := by exact_mod_cast hcard
    _ < ε * #F₀ := hlt k⁻¹ (Finset.mem_image_of_mem _ hk)
    _ = ε * #(F₀.image (·⁻¹)) := by rw [hcardF]

private lemma card_sdiff_rightInterior_le [DecidableEq G] (F E : Finset G) :
    #(F \ rightInterior F E) ≤ ∑ e ∈ E, #((F * ({e} : Finset G)) \ F) := by
  have hsub : F \ rightInterior F E ⊆ E.biUnion (fun e ↦ F.filter (fun g ↦ g * e ∉ F)) := by
    intro g hg
    rw [Finset.mem_sdiff, mem_rightInterior] at hg
    rcases hg with ⟨hgF, hnot⟩
    push Not at hnot
    obtain ⟨e, heE, hge⟩ := hnot hgF
    exact Finset.mem_biUnion.mpr ⟨e, heE, Finset.mem_filter.mpr ⟨hgF, hge⟩⟩
  calc #(F \ rightInterior F E)
      ≤ #(E.biUnion (fun e ↦ F.filter (fun g ↦ g * e ∉ F))) := Finset.card_le_card hsub
    _ ≤ ∑ e ∈ E, #(F.filter (fun g ↦ g * e ∉ F)) := Finset.card_biUnion_le
    _ ≤ ∑ e ∈ E, #((F * ({e} : Finset G)) \ F) := by
        refine Finset.sum_le_sum fun e _ ↦
          Finset.card_le_card_of_injOn (· * e) (fun g hg ↦ ?_)
            (fun _ _ _ _ h ↦ mul_right_cancel h)
        rw [Finset.mem_coe, Finset.mem_filter] at hg
        rw [Finset.mem_coe, Finset.mem_sdiff]
        exact ⟨Finset.mul_mem_mul hg.1 (Finset.mem_singleton_self e), hg.2⟩

private lemma card_mul_sdiff_le [DecidableEq G] (F E : Finset G) :
    #((F * E) \ F) ≤ ∑ e ∈ E, #((F * ({e} : Finset G)) \ F) := by
  have hsub : (F * E) \ F ⊆ E.biUnion (fun e ↦ (F * ({e} : Finset G)) \ F) := by
    intro g hg
    rw [Finset.mem_sdiff, Finset.mem_mul] at hg
    rcases hg with ⟨⟨f, hf, e, he, rfl⟩, hnot⟩
    exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_sdiff.mpr
      ⟨Finset.mul_mem_mul hf (Finset.mem_singleton_self e), hnot⟩⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

private lemma sum_nat_lt_of_forall_lt {α : Type*} (E : Finset α) (f : α → ℕ)
    {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε)
    (hstep : ∀ e ∈ E, (f e : ℝ) < (ε / ((#E : ℝ) + 1)) * M) :
    (∑ e ∈ E, (f e : ℝ)) < ε * M := by
  have hden : (0 : ℝ) < (#E : ℝ) + 1 := by positivity
  have hstep' : (0 : ℝ) < (ε / ((#E : ℝ) + 1)) * M := by positivity
  have hsum : (∑ e ∈ E, (f e : ℝ)) ≤ (#E : ℝ) * ((ε / ((#E : ℝ) + 1)) * M) := by
    calc (∑ e ∈ E, (f e : ℝ))
        ≤ ∑ _e ∈ E, ((ε / ((#E : ℝ) + 1)) * M) := Finset.sum_le_sum fun e he ↦ (hstep e he).le
      _ = (#E : ℝ) * ((ε / ((#E : ℝ) + 1)) * M) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hlt : (#E : ℝ) * ((ε / ((#E : ℝ) + 1)) * M) <
      ((#E : ℝ) + 1) * ((ε / ((#E : ℝ) + 1)) * M) :=
    mul_lt_mul_of_pos_right (lt_add_one (#E : ℝ)) hstep'
  have heq : ((#E : ℝ) + 1) * ((ε / ((#E : ℝ) + 1)) * M) = ε * M := by
    rw [← mul_assoc, mul_div_cancel₀ _ hden.ne']
  exact hsum.trans_lt (hlt.trans_eq heq)

private lemma exists_right_foelner_two_sets [DecidableEq G] (hG : TauCeti.HasFoelnerSets G)
    (E₁ E₂ : Finset G) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    ∃ F : Finset G, F.Nonempty ∧
      (#(F \ rightInterior F E₁) : ℝ) < ε₁ * #F ∧
      (#(F \ rightInterior F E₂) : ℝ) < ε₂ * #F ∧
      (#((F * E₂) \ F) : ℝ) < ε₂ * #F := by
  let δ : ℝ := min (ε₁ / ((#E₁ : ℝ) + 1)) (ε₂ / ((#E₂ : ℝ) + 1))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨F, hF, hlt⟩ := exists_right_foelner_finset hG (E₁ ∪ E₂) hδ
  have hFpos : (0 : ℝ) < #F := by exact_mod_cast hF.card_pos
  have hsum₁ : (∑ e ∈ E₁, (#((F * ({e} : Finset G)) \ F) : ℝ)) < ε₁ * #F :=
    sum_nat_lt_of_forall_lt E₁ (fun e ↦ #((F * ({e} : Finset G)) \ F)) hFpos hε₁ fun e he ↦
      (hlt e (Finset.mem_union_left _ he)).trans_le
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  have hsum₂ : (∑ e ∈ E₂, (#((F * ({e} : Finset G)) \ F) : ℝ)) < ε₂ * #F :=
    sum_nat_lt_of_forall_lt E₂ (fun e ↦ #((F * ({e} : Finset G)) \ F)) hFpos hε₂ fun e he ↦
      (hlt e (Finset.mem_union_right _ he)).trans_le
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
  refine ⟨F, hF, ?_, ?_, ?_⟩
  · have hle : (#(F \ rightInterior F E₁) : ℝ) ≤
        ((∑ e ∈ E₁, #((F * ({e} : Finset G)) \ F) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (card_sdiff_rightInterior_le F E₁)
    rw [Nat.cast_sum] at hle
    exact hle.trans_lt hsum₁
  · have hle : (#(F \ rightInterior F E₂) : ℝ) ≤
        ((∑ e ∈ E₂, #((F * ({e} : Finset G)) \ F) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (card_sdiff_rightInterior_le F E₂)
    rw [Nat.cast_sum] at hle
    exact hle.trans_lt hsum₂
  · have hle : (#((F * E₂) \ F) : ℝ) ≤
        ((∑ e ∈ E₂, #((F * ({e} : Finset G)) \ F) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (card_mul_sdiff_le F E₂)
    rw [Nat.cast_sum] at hle
    exact hle.trans_lt hsum₂

private lemma exists_separated_subset [DecidableEq G] (R P : Finset G)
    (h1P : (1 : G) ∈ P) (hPinv : ∀ p ∈ P, p⁻¹ ∈ P) :
    ∃ T : Finset G, T ⊆ R ∧
      (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → t₂ ∉ t₁ • P) ∧
      #R ≤ #T * #P := by
  let 𝒮 : Finset (Finset G) :=
    R.powerset.filter (fun T ↦ ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → t₂ ∉ t₁ • P)
  have h𝒮ne : 𝒮.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      fun _ h ↦ (Finset.notMem_empty _ h).elim⟩⟩
  obtain ⟨T, hT𝒮, hTmax⟩ := Finset.exists_max_image 𝒮 Finset.card h𝒮ne
  rw [Finset.mem_filter, Finset.mem_powerset] at hT𝒮
  rcases hT𝒮 with ⟨hTR, hTsep⟩
  refine ⟨T, hTR, hTsep, ?_⟩
  have hcov : R ⊆ T.biUnion (fun t ↦ t • P) := by
    intro r hrR
    by_cases hrT : r ∈ T
    · exact Finset.mem_biUnion.mpr ⟨r, hrT, by simpa using Finset.smul_mem_smul_finset (a := r) h1P⟩
    · have hnot : insert r T ∉ 𝒮 := fun hins ↦ by
        have hle := hTmax (insert r T) hins
        rw [Finset.card_insert_of_notMem hrT] at hle
        omega
      have hsub : insert r T ⊆ R := Finset.insert_subset_iff.mpr ⟨hrR, hTR⟩
      have hfail : ¬ ∀ t₁ ∈ insert r T, ∀ t₂ ∈ insert r T, t₁ ≠ t₂ → t₂ ∉ t₁ • P :=
        fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, h⟩)
      push Not at hfail
      obtain ⟨t₁, ht₁, t₂, ht₂, hne, hmem⟩ := hfail
      rw [Finset.mem_insert] at ht₁ ht₂
      rcases ht₁ with rfl | ht₁T <;> rcases ht₂ with rfl | ht₂T
      · exact (hne rfl).elim
      · rw [Finset.mem_smul_finset] at hmem
        rcases hmem with ⟨p, hpP, hEq⟩
        have hrEq : t₂ • p⁻¹ = t₁ := by
          simp only [smul_eq_mul] at hEq ⊢
          rw [← hEq, mul_inv_cancel_right]
        exact Finset.mem_biUnion.mpr ⟨t₂, ht₂T,
          Finset.mem_smul_finset.mpr ⟨p⁻¹, hPinv p hpP, hrEq⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨t₁, ht₁T, hmem⟩
      · exact (hTsep t₁ ht₁T t₂ ht₂T hne hmem).elim
  calc #R ≤ #(T.biUnion (fun t ↦ t • P)) := Finset.card_le_card hcov
    _ ≤ ∑ t ∈ T, #(t • P) := Finset.card_biUnion_le
    _ = ∑ _t ∈ T, #P := Finset.sum_congr rfl fun t _ ↦ Finset.card_smul_finset t P
    _ = #T * #P := by simp

omit [Group G] in
private lemma false_of_foelner_packing_ineq [DecidableEq G] {F R P : Finset G}
    (hRF : R ⊆ F) (hP : P.Nonempty) {d b t : ℕ}
    (hR : (#(F \ R) : ℝ) < (1 / 2 : ℝ) * #F)
    (hb : (b : ℝ) < (1 / (2 * (#P : ℝ) * ((d : ℝ) + 1))) * #F)
    (hpack : #R ≤ t * #P) (hcard : t ≤ d * b) : False := by
  have hPpos : (0 : ℝ) < #P := by exact_mod_cast hP.card_pos
  have hdpos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hsplit : (#(F \ R) : ℝ) + (#R : ℝ) = #F := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hRF
  have hRgt : (1 / 2 : ℝ) * #F < #R := by linarith
  have hpackR : (#R : ℝ) ≤ (t : ℝ) * #P := by exact_mod_cast hpack
  have hcardR : (t : ℝ) ≤ (d : ℝ) * b := by exact_mod_cast hcard
  have hle1 : (t : ℝ) * #P ≤ ((d : ℝ) + 1) * (b : ℝ) * #P := by
    have h1 : (t : ℝ) * #P ≤ (d : ℝ) * (b : ℝ) * #P := by nlinarith
    have h2 : (0 : ℝ) ≤ (b : ℝ) * #P := by positivity
    linarith
  have hlt2 : ((d : ℝ) + 1) * (b : ℝ) * #P <
      ((d : ℝ) + 1) * ((1 / (2 * (#P : ℝ) * ((d : ℝ) + 1))) * #F) * #P := by
    have hpos : (0 : ℝ) < ((d : ℝ) + 1) * #P := by positivity
    have := mul_lt_mul_of_pos_left hb hpos
    linarith
  have heq : ((d : ℝ) + 1) * ((1 / (2 * (#P : ℝ) * ((d : ℝ) + 1))) * #F) * #P =
      (1 / 2 : ℝ) * #F := by field_simp
  linarith

end RightFoelner

/-! ### Finite-dimensional pattern submodule dimension bounds -/

section PatternFinrank
variable {K G A : Type*} [Field K] [AddCommGroup A] [Module K A]

private lemma coeFinsetFunEquiv (F : Finset G) :
    Nonempty ((↥(F : Set G) → A) ≃ₗ[K] (↥F → A)) :=
  ⟨LinearEquiv.funCongrLeft K A (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_coe.symm)⟩

variable [FiniteDimensional K A]

private lemma finiteDimensional_coe_finset_fun (F : Finset G) :
    FiniteDimensional K (↥(F : Set G) → A) :=
  let ⟨e⟩ := coeFinsetFunEquiv (K := K) (A := A) F
  e.symm.finiteDimensional

private lemma finrank_coe_finset_fun (F : Finset G) :
    Module.finrank K (↥(F : Set G) → A) = Module.finrank K A * #F := by
  let ⟨e⟩ := coeFinsetFunEquiv (K := K) (A := A) F
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, smul_eq_mul, mul_comm]

private lemma finrank_patternSubmodule_le_add_sdiff [Group G] [UniformSpace A] [DecidableEq G]
    (L : LinearSubshift K G A) {C F : Finset G} (hCF : C ⊆ F) :
    Module.finrank K (L.patternSubmodule (F : Set G)) ≤
      Module.finrank K (L.patternSubmodule (C : Set G)) + Module.finrank K A * #(F \ C) := by
  have : FiniteDimensional K (↥(F : Set G) → A) := finiteDimensional_coe_finset_fun F
  have : FiniteDimensional K (↥(C : Set G) → A) := finiteDimensional_coe_finset_fun C
  have : FiniteDimensional K (↥((F \ C : Finset G) : Set G) → A) :=
    finiteDimensional_coe_finset_fun (F \ C)
  let res : L.patternSubmodule (F : Set G) →ₗ[K] L.patternSubmodule (C : Set G) :=
    { toFun := fun p ↦ ⟨fun c ↦ p.1 ⟨c.1, hCF c.2⟩, by
        rcases p.2 with ⟨x, hxL, hxEq⟩
        refine ⟨x, hxL, funext fun c ↦ ?_⟩
        have h := congr_fun hxEq ⟨c.1, hCF c.2⟩
        rw [restrictLinearMap_apply, Set.domRestrict_apply] at h
        exact h⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let toDiff : LinearMap.ker res →ₗ[K] (↥((F \ C : Finset G) : Set G) → A) :=
    { toFun := fun v g ↦ v.1.1 ⟨g.1, (Finset.mem_sdiff.mp g.2).1⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective toDiff := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    apply Subtype.ext; apply Subtype.ext; ext ⟨g, hgF⟩
    by_cases hgC : g ∈ C
    · exact congr_fun (congr_arg Subtype.val (LinearMap.mem_ker.mp v.2)) ⟨g, hgC⟩
    · have hmem : g ∈ F \ C := Finset.mem_sdiff.mpr ⟨hgF, hgC⟩
      exact congr_fun hv ⟨g, hmem⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker res
  have h1 : Module.finrank K (LinearMap.range res) ≤
      Module.finrank K (L.patternSubmodule (C : Set G)) := Submodule.finrank_le _
  have h2 : Module.finrank K (LinearMap.ker res) ≤ Module.finrank K A * #(F \ C) := by
    calc Module.finrank K (LinearMap.ker res)
        ≤ Module.finrank K (↥((F \ C : Finset G) : Set G) → A) :=
            LinearMap.finrank_le_finrank_of_injective hinj
      _ = Module.finrank K A * #(F \ C) := finrank_coe_finset_fun (F \ C)
  omega

end PatternFinrank

/-! ### Moore's direction: surjectivity implies pre-injectivity -/

section MooreDirection
variable {K G A : Type*} [Field K] [Group G] [AddCommGroup A] [Module K A]
  [FiniteDimensional K A] [UniformSpace A]

/-- **Moore's direction of the Linear Garden of Eden Theorem**: over a group with Følner sets and
a finite-dimensional alphabet `A`, every surjective linear cellular automaton on a linear subshift
`Λ` is pre-injective. -/
theorem isPreInjectiveOn_of_surjective_of_hasFoelnerSets
    (hG : TauCeti.HasFoelnerSets G)
    {Λ : LinearSubshift K G A} {τ : Λ → Λ}
    (hτ : IsLinearCAOn Λ Λ τ) (hsurj : Function.Surjective τ) :
    IsPreInjectiveOn Λ Λ τ := by
  classical
  by_contra hnot
  rw [isPreInjectiveOn_iff_injective_finite_support hτ] at hnot
  push Not at hnot
  obtain ⟨x₀, hfin, hτx₀, hx₀_ne⟩ := hnot
  let S : Finset G := hfin.toFinset
  have hmemS : ∀ g : G, g ∈ S ↔ x₀.1 g ≠ 0 := fun g ↦ by
    simp [S, Function.mem_support]
  have hSne : S.Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    apply hx₀_ne; apply Subtype.ext; ext g
    by_contra hne
    have : g ∈ S := (hmemS g).mpr hne
    rw [hEmp] at this; exact Finset.notMem_empty g this
  obtain ⟨g₀, hg₀S⟩ := hSne
  have hxg₀ : x₀.1 g₀ ≠ 0 := (hmemS g₀).mp hg₀S
  have hτ_orig : IsLinearCAOn Λ Λ τ := hτ
  rcases hτ with ⟨τ', ⟨M₀, hM₀⟩, hτeq⟩
  let M : Finset G := insert 1 M₀
  have h1M : (1 : G) ∈ M := Finset.mem_insert_self 1 M₀
  obtain ⟨μ, hμ⟩ := hM₀.mono (Finset.subset_insert 1 M₀)
  let P : Finset G := S * S.image (·⁻¹)
  have h1P : (1 : G) ∈ P := by
    simpa [P] using Finset.mul_mem_mul hg₀S (Finset.mem_image_of_mem (·⁻¹) hg₀S)
  have hPinv : ∀ p ∈ P, p⁻¹ ∈ P := by
    intro p hp
    rw [Finset.mem_mul] at hp
    rcases hp with ⟨s₁, hs₁, _, hs₂, rfl⟩
    rw [Finset.mem_image] at hs₂
    rcases hs₂ with ⟨s₂, hs₂, rfl⟩
    rw [mul_inv_rev, inv_inv]
    exact Finset.mul_mem_mul hs₂ (Finset.mem_image_of_mem (·⁻¹) hs₁)
  have hPne : P.Nonempty := ⟨1, h1P⟩
  have hPpos : (0 : ℝ) < #P := by exact_mod_cast hPne.card_pos
  have hε₂ : (0 : ℝ) < 1 / (2 * (#P : ℝ) * ((Module.finrank K A : ℝ) + 1)) := by positivity
  obtain ⟨F, -, hF_int, -, hF_out⟩ :=
    exists_right_foelner_two_sets hG S M (by norm_num : (0 : ℝ) < 1 / 2) hε₂
  obtain ⟨T, hTR, hTsep, hTpack⟩ := exists_separated_subset (rightInterior F S) P h1P hPinv
  have hFMsub : F ⊆ F * M := fun g hg ↦ by simpa using Finset.mul_mem_mul hg h1M
  have : FiniteDimensional K (↥((F * M : Finset G) : Set G) → A) :=
    finiteDimensional_coe_finset_fun (F * M)
  have : FiniteDimensional K (↥(F : Set G) → A) := finiteDimensional_coe_finset_fun F
  let τF : Λ.patternSubmodule ((F * M : Finset G) : Set G) →ₗ[K]
      Λ.patternSubmodule (F : Set G) :=
    { toFun := fun p ↦
        ⟨fun g ↦ μ (fun m ↦ p.1 ⟨g.1 * m.1, Finset.mul_mem_mul g.2 m.2⟩), by
          rcases p.2 with ⟨x, hxΛ, hxEq⟩
          refine ⟨(τ ⟨x, hxΛ⟩).1, (τ ⟨x, hxΛ⟩).2, funext fun g ↦ ?_⟩
          rw [restrictLinearMap_apply, Set.domRestrict_apply, hτeq ⟨x, hxΛ⟩, hμ x g.1]
          congr 1; ext ⟨m, hm⟩
          have h := congr_fun hxEq ⟨g.1 * m, Finset.mul_mem_mul g.2 hm⟩
          rw [restrictLinearMap_apply, Set.domRestrict_apply] at h
          exact h⟩
      map_add' := fun p q ↦ by
        apply Subtype.ext; ext g
        exact μ.map_add (fun m ↦ p.1 ⟨g.1 * m.1, _⟩) (fun m ↦ q.1 ⟨g.1 * m.1, _⟩)
      map_smul' := fun c p ↦ by
        apply Subtype.ext; ext g
        exact μ.map_smul c (fun m ↦ p.1 ⟨g.1 * m.1, _⟩) }
  have hτF_surj : Function.Surjective τF := by
    intro q
    rcases q.2 with ⟨y, hyΛ, hyEq⟩
    obtain ⟨x, hx⟩ := hsurj ⟨y, hyΛ⟩
    refine ⟨⟨((F * M : Finset G) : Set G).domRestrict x.1, ⟨x.1, x.2, rfl⟩⟩, ?_⟩
    apply Subtype.ext; ext g
    change μ (fun m ↦ x.1 (g.1 * m.1)) = q.1 g
    rw [← hμ x.1 g.1, ← hτeq x, hx]
    have h := congr_fun hyEq g
    rw [restrictLinearMap_apply, Set.domRestrict_apply] at h
    exact h
  let v : ↥T → LinearMap.ker τF := fun t ↦
    ⟨⟨((F * M : Finset G) : Set G).domRestrict (shiftAct t.1 x₀.1),
      ⟨shiftAct t.1 x₀.1, Λ.shift_mem t.1 x₀.2, rfl⟩⟩, by
      rw [LinearMap.mem_ker]
      apply Subtype.ext; ext g
      change μ (fun m ↦ shiftAct t.1 x₀.1 (g.1 * m.1)) = 0
      rw [← hμ (shiftAct t.1 x₀.1) g.1, ← LinearSubshift.coe_smul_group Λ t.1 x₀,
        ← hτeq (t.1 • x₀), hτ_orig.shift_equivariant, hτx₀]
      rfl⟩
  have hv_lin : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc t
    have htg₀F : t.1 * g₀ ∈ F := (mem_rightInterior.mp (hTR t.2)).2 g₀ hg₀S
    have htg₀FM : t.1 * g₀ ∈ F * M := hFMsub htg₀F
    have heval : (∑ t' : ↥T, c t' • (v t').1.1) ⟨t.1 * g₀, htg₀FM⟩ = 0 := by
      have h0 := congr_fun (congr_arg (fun z : LinearMap.ker τF ↦ z.1.1) hc) ⟨t.1 * g₀, htg₀FM⟩
      simpa [Finset.sum_apply] using h0
    rw [Finset.sum_apply, Finset.sum_eq_single t] at heval
    · have hval : c t • x₀.1 g₀ = 0 := by
        simpa [v, Set.domRestrict_apply, shiftAct_apply] using heval
      exact (smul_eq_zero.mp hval).resolve_right hxg₀
    · intro t' _ hne
      have hzero : x₀.1 (t'.1⁻¹ * (t.1 * g₀)) = 0 := by
        by_contra hne0
        have hs' : t'.1⁻¹ * (t.1 * g₀) ∈ S := (hmemS _).mpr hne0
        have hEq : t'.1 * (t'.1⁻¹ * (t.1 * g₀) * g₀⁻¹) = t.1 := by
          rw [← mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right]
        have hmemP : t'.1⁻¹ * (t.1 * g₀) * g₀⁻¹ ∈ P :=
          Finset.mul_mem_mul hs' (Finset.mem_image_of_mem (·⁻¹) hg₀S)
        exact hTsep t'.1 t'.2 t.1 t.2 (fun h ↦ hne (Subtype.ext h))
          (Finset.mem_smul_finset.mpr ⟨_, hmemP, hEq⟩)
      simp [v, Set.domRestrict_apply, shiftAct_apply, hzero]
    · intro hnt; exact (hnt (Finset.mem_univ t)).elim
  have hT_le_ker : #T ≤ Module.finrank K (LinearMap.ker τF) := by
    simpa [Fintype.card_coe] using hv_lin.fintype_card_le_finrank
  have hrk := LinearMap.finrank_range_add_finrank_ker τF
  rw [LinearMap.range_eq_top.mpr hτF_surj, finrank_top] at hrk
  have hres := finrank_patternSubmodule_le_add_sdiff Λ hFMsub
  have hT_le : #T ≤ Module.finrank K A * #((F * M) \ F) := by omega
  exact false_of_foelner_packing_ineq (Finset.filter_subset _ F) hPne hF_int hF_out hTpack hT_le

end MooreDirection

/-! ### Myhill's direction: pre-injectivity with closed image implies surjectivity -/

section MyhillDirection
variable {K G A : Type*} [Field K] [Group G] [AddCommGroup A] [Module K A]
  [UniformSpace A]

/-- If a linear subshift `Γ` is strictly contained in `Λ`, there is a finite window `E` with
`1 ∈ E` on which `Γ` has strictly fewer admissible patterns than `Λ`. -/
private lemma exists_finset_patternSubmodule_lt {Γ Λ : LinearSubshift K G A}
    (hΓΛ : Γ ≤ Λ) (hstrict : ∃ y ∈ Λ, y ∉ Γ) :
    ∃ E : Finset G, (1 : G) ∈ E ∧
      Γ.patternSubmodule (E : Set G) < Λ.patternSubmodule (E : Set G) := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨y, hyΛ, hyΓ⟩ := hstrict
  have hy_clos : y ∈ closure (Γ : Set (G → A)) := by
    rw [mem_closure_iff_nhds]
    intro U hU
    rw [nhds_pi, Filter.mem_pi] at hU
    obtain ⟨I, hIfin, t, ht, hsub⟩ := hU
    let E : Finset G := insert 1 hIfin.toFinset
    have hle : Γ.patternSubmodule (E : Set G) ≤ Λ.patternSubmodule (E : Set G) :=
      fun p ⟨x, hxΓ, hxEq⟩ ↦ ⟨x, hΓΛ hxΓ, hxEq⟩
    have heq : Γ.patternSubmodule (E : Set G) = Λ.patternSubmodule (E : Set G) :=
      hle.eq_or_lt.resolve_right (hnot E (Finset.mem_insert_self 1 _))
    have hyE : (E : Set G).domRestrict y ∈ Γ.patternSubmodule (E : Set G) := by
      rw [heq]; exact ⟨y, hyΛ, rfl⟩
    obtain ⟨z, hzΓ, hzEq⟩ := hyE
    refine ⟨z, hsub fun g hgI ↦ ?_, hzΓ⟩
    have hgE : g ∈ E := Finset.mem_insert_of_mem (hIfin.mem_toFinset.mpr hgI)
    have hzg : z g = y g := by
      have h1 := congr_fun hzEq ⟨g, hgE⟩
      rw [restrictLinearMap_apply, Set.domRestrict_apply] at h1
      exact h1
    rw [hzg]
    exact mem_of_mem_nhds (ht g)
  rw [Γ.isClosed.closure_eq] at hy_clos
  exact hyΓ hy_clos

/-- From `Γ.patternSubmodule E < Λ.patternSubmodule E`, extract a configuration `x₀ ∈ Λ` and a
linear functional `φ` on `E → A` vanishing on `Γ_E` and evaluating to `1` on `x₀|_E`. -/
private lemma exists_functional_vanishing_on_subshift {Γ Λ : LinearSubshift K G A}
    {E : Finset G} (hlt : Γ.patternSubmodule (E : Set G) < Λ.patternSubmodule (E : Set G)) :
    ∃ (x₀ : G → A) (φ : (↥(E : Set G) → A) →ₗ[K] K),
      x₀ ∈ Λ ∧
      (∀ p ∈ Γ.patternSubmodule (E : Set G), φ p = 0) ∧
      φ ((E : Set G).domRestrict x₀) = 1 := by
  have hnotle : ¬ Λ.patternSubmodule (E : Set G) ≤ Γ.patternSubmodule (E : Set G) :=
    not_le_of_gt hlt
  rw [IsConcreteLE.not_le_iff_exists] at hnotle
  obtain ⟨p₀, ⟨x₀, hx₀Λ, rfl⟩, hp₀_not⟩ := hnotle
  let W := Γ.patternSubmodule (E : Set G)
  have hq0 : W.mkQ ((E : Set G).domRestrict x₀) ≠ 0 := by
    intro h0
    exact hp₀_not ((Submodule.Quotient.mk_eq_zero W).mp h0)
  let ℬ := Module.Basis.ofVectorSpace K ((↥(E : Set G) → A) ⧸ W)
  have hrepr_ne : ℬ.repr (W.mkQ ((E : Set G).domRestrict x₀)) ≠ 0 :=
    fun h ↦ hq0 (ℬ.repr.injective (h.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hrepr_ne
  let ψ : (↥(E : Set G) → A) →ₗ[K] K := (ℬ.coord i).comp W.mkQ
  have hψx₀ : ψ ((E : Set G).domRestrict x₀) ≠ 0 := hi
  refine ⟨x₀, (ψ ((E : Set G).domRestrict x₀))⁻¹ • ψ, hx₀Λ, fun p hp ↦ ?_, ?_⟩
  · simp [ψ, (Submodule.Quotient.mk_eq_zero W).mpr hp]
  · simp [inv_mul_cancel₀ hψx₀]

/-- Inductive multi-gluing of patterns on finitely many `Δ`-separated translates of `E` inside a
strongly irreducible linear subshift `Λ`. -/
private lemma multi_glue_of_stronglyIrreducible [DecidableEq G] {Λ : LinearSubshift K G A}
    {Δ E : Finset G}
    (hΔ : ∀ (x y : G → A), x ∈ Λ → y ∈ Λ → ∀ (U V : Finset G),
      Disjoint (U : Set G) ((V : Set G) * (Δ : Set G)) →
      ∃ z ∈ Λ, (∀ u ∈ U, z u = x u) ∧ (∀ v ∈ V, z v = y v))
    (T : Finset G)
    (hsep : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ →
      Disjoint ((t₁ • E : Finset G) : Set G) (((t₂ • E : Finset G) : Set G) * (Δ : Set G)))
    (f : G → (G → A)) (hf : ∀ t ∈ T, f t ∈ Λ) :
    ∃ z ∈ Λ, ∀ t ∈ T, ∀ e ∈ E, z (t * e) = f t (t * e) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0, zero_mem Λ, fun _ ht ↦ (Finset.notMem_empty _ ht).elim⟩
  | @insert t T' ht ih =>
    have hsep' : ∀ t₁ ∈ T', ∀ t₂ ∈ T', t₁ ≠ t₂ →
        Disjoint ((t₁ • E : Finset G) : Set G) (((t₂ • E : Finset G) : Set G) * (Δ : Set G)) :=
      fun t₁ ht₁ t₂ ht₂ hne ↦
        hsep t₁ (Finset.mem_insert_of_mem ht₁) t₂ (Finset.mem_insert_of_mem ht₂) hne
    obtain ⟨y, hyΛ, hyEq⟩ := ih hsep' fun t' ht' ↦ hf t' (Finset.mem_insert_of_mem ht')
    let U : Finset G := t • E
    let V : Finset G := T'.biUnion (fun t' ↦ t' • E)
    have hdisj : Disjoint (U : Set G) ((V : Set G) * (Δ : Set G)) := by
      rw [Set.disjoint_left]
      intro g hgU hgVΔ
      rw [Set.mem_mul] at hgVΔ
      rcases hgVΔ with ⟨v, hvV, δ, hδΔ, rfl⟩
      rw [Finset.mem_coe, Finset.mem_biUnion] at hvV
      rcases hvV with ⟨t', ht'T', hvt'⟩
      have hne : t ≠ t' := fun hEq ↦ ht (hEq ▸ ht'T')
      exact Set.disjoint_left.mp
        (hsep t (Finset.mem_insert_self t T') t' (Finset.mem_insert_of_mem ht'T') hne)
        hgU ⟨v, Finset.mem_coe.mpr hvt', δ, hδΔ, rfl⟩
    obtain ⟨z, hzΛ, hzU, hzV⟩ := hΔ (f t) y (hf t (Finset.mem_insert_self t T')) hyΛ U V hdisj
    refine ⟨z, hzΛ, fun t'' ht'' e heE ↦ ?_⟩
    rw [Finset.mem_insert] at ht''
    rcases ht'' with rfl | ht''T'
    · exact hzU (t'' * e) (Finset.smul_mem_smul_finset heE)
    · rw [hzV (t'' * e) (Finset.mem_biUnion.mpr ⟨t'', ht''T', Finset.smul_mem_smul_finset heE⟩)]
      exact hyEq t'' ht''T' e heE

/-- Step A of Myhill's proof: strong irreducibility produces a rank gap of at least `#T` between
`Λ_F` and `Γ_F` whenever `T ⊆ rightInterior F E` is `Δ`-separated. -/
private lemma finrank_patternSubmodule_ge_add_card [FiniteDimensional K A] [DecidableEq G]
    {Γ Λ : LinearSubshift K G A} (hΓΛ : Γ ≤ Λ) {Δ E F T : Finset G}
    (hΔ : ∀ (x y : G → A), x ∈ Λ → y ∈ Λ → ∀ (U V : Finset G),
      Disjoint (U : Set G) ((V : Set G) * (Δ : Set G)) →
      ∃ z ∈ Λ, (∀ u ∈ U, z u = x u) ∧ (∀ v ∈ V, z v = y v))
    (hlt : Γ.patternSubmodule (E : Set G) < Λ.patternSubmodule (E : Set G))
    (hTF : T ⊆ rightInterior F E)
    (hsep : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ →
      Disjoint ((t₁ • E : Finset G) : Set G) (((t₂ • E : Finset G) : Set G) * (Δ : Set G))) :
    Module.finrank K (Γ.patternSubmodule (F : Set G)) + #T ≤
      Module.finrank K (Λ.patternSubmodule (F : Set G)) := by
  have : FiniteDimensional K (↥(F : Set G) → A) := finiteDimensional_coe_finset_fun F
  obtain ⟨x₀, φ, hx₀Λ, hφΓ, hφx₀⟩ := exists_functional_vanishing_on_subshift hlt
  let Φ : Λ.patternSubmodule (F : Set G) →ₗ[K] (↥T → K) :=
    { toFun := fun p t ↦
        φ (fun e : ↥(E : Set G) ↦ p.1 ⟨t.1 * e.1, (mem_rightInterior.mp (hTF t.2)).2 e.1 e.2⟩)
      map_add' := fun p q ↦ funext fun t ↦
        φ.map_add (fun e ↦ p.1 ⟨t.1 * e.1, _⟩) (fun e ↦ q.1 ⟨t.1 * e.1, _⟩)
      map_smul' := fun c p ↦ funext fun t ↦
        φ.map_smul c (fun e ↦ p.1 ⟨t.1 * e.1, _⟩) }
  have hΦ_surj : Function.Surjective Φ := by
    intro c
    let f : G → (G → A) := fun t ↦ if ht : t ∈ T then c ⟨t, ht⟩ • shiftAct t x₀ else 0
    have hf : ∀ t ∈ T, f t ∈ Λ := fun t ht ↦ by
      simp only [f, ht, ↓reduceDIte]
      exact SMulMemClass.smul_mem (c ⟨t, ht⟩) (Λ.shift_mem t hx₀Λ)
    obtain ⟨z, hzΛ, hzEq⟩ := multi_glue_of_stronglyIrreducible hΔ T hsep f hf
    refine ⟨⟨(F : Set G).domRestrict z, ⟨z, hzΛ, rfl⟩⟩, funext fun t ↦ ?_⟩
    have hpat : (fun e : ↥(E : Set G) ↦ z (t.1 * e.1)) =
        c t • (E : Set G).domRestrict x₀ := by
      ext ⟨e, he⟩
      rw [hzEq t.1 t.2 e he]
      simp [f, t.2, Set.domRestrict_apply, shiftAct_apply]
    change φ (fun e : ↥(E : Set G) ↦ z (t.1 * e.1)) = c t
    rw [hpat, φ.map_smul, hφx₀, smul_eq_mul, mul_one]
  let incl : Γ.patternSubmodule (F : Set G) →ₗ[K] LinearMap.ker Φ :=
    { toFun := fun p ↦
        ⟨⟨p.1, let ⟨y, hyΓ, hyEq⟩ := p.2; ⟨y, hΓΛ hyΓ, hyEq⟩⟩, by
          rw [LinearMap.mem_ker]
          ext t
          rcases p.2 with ⟨y, hyΓ, hyEq⟩
          have hpat : (fun e : ↥(E : Set G) ↦
              p.1 ⟨t.1 * e.1, (mem_rightInterior.mp (hTF t.2)).2 e.1 e.2⟩) =
              (E : Set G).domRestrict (shiftAct t.1⁻¹ y) := by
            ext ⟨e, he⟩
            have h := congr_fun hyEq ⟨t.1 * e, (mem_rightInterior.mp (hTF t.2)).2 e he⟩
            rw [restrictLinearMap_apply, Set.domRestrict_apply] at h
            simpa [Set.domRestrict_apply, shiftAct_apply] using h.symm
          change φ (fun e : ↥(E : Set G) ↦ p.1 ⟨t.1 * e.1, _⟩) = 0
          rw [hpat]
          exact hφΓ _ ⟨shiftAct t.1⁻¹ y, Γ.shift_mem t.1⁻¹ hyΓ, rfl⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hincl_inj : Function.Injective incl := fun _ _ h ↦
    Subtype.ext (congr_arg (fun z : LinearMap.ker Φ ↦ z.1.1) h)
  have hker_ge : Module.finrank K (Γ.patternSubmodule (F : Set G)) ≤
      Module.finrank K (LinearMap.ker Φ) :=
    LinearMap.finrank_le_finrank_of_injective hincl_inj
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.mpr hΦ_surj, finrank_top, Module.finrank_pi, Fintype.card_coe] at hrk
  omega

/-- Collar truncation for linear SFTs: if `D` is a symmetric SFT window for `Λ` and `x ∈ Λ`
vanishes on the collar `C \ rightInterior C (D * D)`, then truncating `x` to `0` outside `C`
produces a configuration in `Λ`. -/
private lemma collar_truncation_mem [DecidableEq G] {Λ : LinearSubshift K G A}
    {D C : Finset G} (hDinv : ∀ d ∈ D, d⁻¹ ∈ D)
    (hΛ_sft : (Λ : Set (G → A)) = sftSet (D : Set G) (Λ.patternSubmodule (D : Set G) : Set _))
    {x : G → A} (hxΛ : x ∈ Λ)
    (hcollar : ∀ g ∈ C \ rightInterior C (D * D), x g = 0) :
    (fun g : G ↦ if g ∈ C then x g else 0) ∈ Λ := by
  rw [← SetLike.mem_coe, hΛ_sft, mem_sftSet]
  intro g
  by_cases hall : ∀ d ∈ D, g * d ∈ C
  · have hEq : (D : Set G).domRestrict (shiftAct g⁻¹ fun h ↦ if h ∈ C then x h else 0) =
        (D : Set G).domRestrict (shiftAct g⁻¹ x) := by
      ext ⟨d, hd⟩
      simp [Set.domRestrict_apply, shiftAct_apply, hall d hd]
    rw [hEq]
    exact ⟨shiftAct g⁻¹ x, Λ.shift_mem g⁻¹ hxΛ, rfl⟩
  · push Not at hall
    obtain ⟨d₂, hd₂D, hgd₂⟩ := hall
    have hzero : (D : Set G).domRestrict (shiftAct g⁻¹ fun h ↦ if h ∈ C then x h else 0) = 0 := by
      ext ⟨d₁, hd₁D⟩
      simp only [Set.domRestrict_apply, shiftAct_apply, inv_inv, Pi.zero_apply]
      split_ifs with hgd₁
      · refine hcollar (g * d₁) (Finset.mem_sdiff.mpr ⟨hgd₁, fun hmem ↦ hgd₂ ?_⟩)
        have hprod : d₁⁻¹ * d₂ ∈ D * D := Finset.mul_mem_mul (hDinv d₁ hd₁D) hd₂D
        simpa [mul_assoc] using (mem_rightInterior.mp hmem).2 (d₁⁻¹ * d₂) hprod
      · rfl
    rw [hzero]
    exact (Λ.patternSubmodule (D : Set G)).zero_mem

/-- Step B of Myhill's proof: SFT collar truncation and pre-injectivity yield an upper bound on
`finrank (Λ_C)` in terms of `finrank (Γ_F)` plus the collar size. -/
private lemma finrank_patternSubmodule_le_of_preInjective [FiniteDimensional K A] [DecidableEq G]
    {Λ Γ : LinearSubshift K G A} {τ : Λ → Λ} (hτ : IsLinearCAOn Λ Λ τ)
    (hpre : IsPreInjectiveOn Λ Λ τ)
    (hΓ_img : ∀ x : Λ, (τ x).1 ∈ Γ)
    {D M F : Finset G} (hDinv : ∀ d ∈ D, d⁻¹ ∈ D) (hMinv : ∀ m ∈ M, m⁻¹ ∈ M)
    (hΛ_sft : (Λ : Set (G → A)) = sftSet (D : Set G) (Λ.patternSubmodule (D : Set G) : Set _))
    {τ' : (G → A) → (G → A)} (hτeq : ∀ x : Λ, (τ x : G → A) = τ' x.1)
    {μ : (↥(M : Set G) → A) →ₗ[K] A} (hμ : ∀ x g, τ' x g = μ (fun m ↦ x (g * m.1))) :
    let C := rightInterior F M
    let B := C \ rightInterior C (D * D)
    Module.finrank K (Λ.patternSubmodule (C : Set G)) ≤
      Module.finrank K (Γ.patternSubmodule (F : Set G)) + Module.finrank K A * #B := by
  intro C B
  have : FiniteDimensional K (↥(F : Set G) → A) := finiteDimensional_coe_finset_fun F
  have : FiniteDimensional K (↥(C : Set G) → A) := finiteDimensional_coe_finset_fun C
  have : FiniteDimensional K (↥(B : Set G) → A) := finiteDimensional_coe_finset_fun B
  let resB : Λ.patternSubmodule (C : Set G) →ₗ[K] (↥(B : Set G) → A) :=
    { toFun := fun p g ↦ p.1 ⟨g.1, (Finset.mem_sdiff.mp g.2).1⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let extZero : (↥(C : Set G) → A) →ₗ[K] (G → A) :=
    { toFun := fun p g ↦ if hg : g ∈ C then p ⟨g, hg⟩ else 0
      map_add' := fun p q ↦ funext fun g ↦ by by_cases hg : g ∈ C <;> simp [hg]
      map_smul' := fun c p ↦ funext fun g ↦ by by_cases hg : g ∈ C <;> simp [hg] }
  have hext_mem : ∀ v : LinearMap.ker resB, extZero v.1.1 ∈ Λ := fun v ↦ by
    rcases v.1.2 with ⟨x, hxΛ, hxEq⟩
    have hEq : extZero v.1.1 = fun g ↦ if g ∈ C then x g else 0 := by
      ext g
      by_cases hg : g ∈ C
      · simp only [extZero, LinearMap.coe_mk, AddHom.coe_mk, hg, ↓reduceDIte, ↓reduceIte]
        have h := congr_fun hxEq ⟨g, hg⟩
        rw [restrictLinearMap_apply, Set.domRestrict_apply] at h
        exact h.symm
      · simp [extZero, hg]
    rw [hEq]
    refine collar_truncation_mem hDinv hΛ_sft hxΛ fun g hgB ↦ ?_
    have hgC : g ∈ C := (Finset.mem_sdiff.mp hgB).1
    have h0 := congr_fun (LinearMap.mem_ker.mp v.2) ⟨g, hgB⟩
    have hgx := congr_fun hxEq ⟨g, hgC⟩
    rw [restrictLinearMap_apply, Set.domRestrict_apply] at hgx
    simpa [resB] using hgx.trans h0
  let extMap : LinearMap.ker resB →ₗ[K] Λ :=
    { toFun := fun v ↦ ⟨extZero v.1.1, hext_mem v⟩
      map_add' := fun u v ↦ Subtype.ext (extZero.map_add u.1.1 v.1.1)
      map_smul' := fun c v ↦ Subtype.ext (extZero.map_smul c v.1.1) }
  let ψ : LinearMap.ker resB →ₗ[K] Γ.patternSubmodule (F : Set G) :=
    { toFun := fun v ↦
        ⟨(F : Set G).domRestrict (τ (extMap v)).1, ⟨(τ (extMap v)).1, hΓ_img (extMap v), rfl⟩⟩
      map_add' := fun u v ↦ by
        apply Subtype.ext
        have h := congr_arg Subtype.val (hτ.toLinearMap.map_add (extMap u) (extMap v))
        ext g
        simpa [Set.domRestrict_apply, IsLinearCAOn.toLinearMap_apply] using congr_fun h g.1
      map_smul' := fun c v ↦ by
        apply Subtype.ext
        have h : (τ (c • extMap v) : G → A) = c • (τ (extMap v) : G → A) :=
          congr_arg Subtype.val (hτ.toLinearMap.map_smul c (extMap v))
        ext g
        change (τ (extMap (c • v))).1 g.1 = c • (τ (extMap v)).1 g.1
        rw [extMap.map_smul]
        exact congr_fun h g.1 }
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hτ_zero : τ (extMap v) = 0 := by
      apply Subtype.ext; ext g
      by_cases hgF : g ∈ F
      · simpa [ψ, Set.domRestrict_apply] using congr_fun (congr_arg Subtype.val hv) ⟨g, hgF⟩
      · rw [hτeq (extMap v), hμ (extMap v).1 g]
        have harg : (fun m : ↥(M : Set G) ↦ (extMap v).1 (g * m.1)) = 0 := by
          ext ⟨m, hmM⟩
          have hgm : g * m ∉ C := fun hmem ↦ hgF <| by
            simpa [mul_assoc] using (mem_rightInterior.mp hmem).2 m⁻¹ (hMinv m hmM)
          simp [extMap, extZero, hgm]
        rw [harg, map_zero]; rfl
    have hfin : (Function.support (extMap v).1).Finite :=
      C.finite_toSet.subset fun g hg ↦ by
        by_contra hnot
        have hnotC : g ∉ C := hnot
        exact hg (by simp [extMap, extZero, hnotC])
    have hy0 : extMap v = 0 :=
      (isPreInjectiveOn_iff_injective_finite_support hτ).mp hpre (extMap v) hfin hτ_zero
    apply Subtype.ext; apply Subtype.ext; ext ⟨c, hcC⟩
    have hc : (extMap v).1 c = 0 := congr_fun (congr_arg Subtype.val hy0) c
    have hcC' : c ∈ C := hcC
    simpa [extMap, extZero, hcC'] using hc
  have hker_le : Module.finrank K (LinearMap.ker resB) ≤
      Module.finrank K (Γ.patternSubmodule (F : Set G)) :=
    LinearMap.finrank_le_finrank_of_injective hψ_inj
  have hrng_le : Module.finrank K (LinearMap.range resB) ≤ Module.finrank K A * #B := by
    calc Module.finrank K (LinearMap.range resB)
        ≤ Module.finrank K (↥(B : Set G) → A) := Submodule.finrank_le (LinearMap.range resB)
      _ = Module.finrank K A * #B := finrank_coe_finset_fun B
  have hrk := LinearMap.finrank_range_add_finrank_ker resB
  omega

/-- **Myhill's direction of the Linear Garden of Eden Theorem**: over a group with Følner sets and
a finite-dimensional alphabet `A`, every pre-injective linear cellular automaton with closed image
on a strongly irreducible linear SFT `Λ` is surjective. -/
theorem surjective_of_isPreInjectiveOn_of_isClosed_range_of_hasFoelnerSets
    [FiniteDimensional K A] (hG : TauCeti.HasFoelnerSets G)
    {Λ : LinearSubshift K G A}
    (hSFT : IsSFT (Λ : Set (G → A)))
    (hirred : IsStronglyIrreducible (Λ : Set (G → A)))
    {τ : Λ → Λ} (hτ : IsLinearCAOn Λ Λ τ)
    (hclosed : IsClosed (Subtype.val '' Set.range τ))
    (hpre : IsPreInjectiveOn Λ Λ τ) :
    Function.Surjective τ := by
  classical
  by_contra hnot
  let Γ : LinearSubshift K G A :=
    { carrier := Subtype.val '' Set.range τ
      add_mem' := by
        rintro _ _ ⟨_, ⟨x, rfl⟩, rfl⟩ ⟨_, ⟨y, rfl⟩, rfl⟩
        exact ⟨τ (x + y), ⟨x + y, rfl⟩, by
          simpa [IsLinearCAOn.toLinearMap_apply] using
            congr_arg Subtype.val (hτ.toLinearMap.map_add x y)⟩
      zero_mem' := ⟨τ 0, ⟨0, rfl⟩, by
        simpa [IsLinearCAOn.toLinearMap_apply] using
          congr_arg Subtype.val hτ.toLinearMap.map_zero⟩
      smul_mem' := by
        rintro c _ ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨τ (c • x), ⟨c • x, rfl⟩, by
          exact congr_arg Subtype.val (hτ.toLinearMap.map_smul c x)⟩
      isClosed' := hclosed
      shift_mem' := by
        rintro g _ ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨τ (g • x), ⟨g • x, rfl⟩, by
          rw [hτ.shift_equivariant, LinearSubshift.coe_smul_group]⟩ }
  have hΓΛ : Γ ≤ Λ := by rintro _ ⟨y, -, rfl⟩; exact y.2
  have hΓ_img : ∀ x : Λ, (τ x).1 ∈ Γ := fun x ↦ ⟨τ x, ⟨x, rfl⟩, rfl⟩
  have hstrict : ∃ y ∈ Λ, y ∉ Γ := by
    rw [Function.Surjective] at hnot; push Not at hnot
    obtain ⟨y₀, hy₀⟩ := hnot
    refine ⟨y₀.1, y₀.2, ?_⟩
    rintro ⟨_, ⟨x, rfl⟩, hx⟩
    exact hy₀ x (Subtype.ext hx)
  obtain ⟨E, h1E, hltE⟩ := exists_finset_patternSubmodule_lt hΓΛ hstrict
  rcases hirred with ⟨Δ₀, hΔ₀⟩
  let Δ : Finset G := insert 1 (Δ₀ ∪ Δ₀.image (·⁻¹))
  have h1Δ : (1 : G) ∈ Δ := Finset.mem_insert_self 1 _
  have hΔinv : ∀ δ ∈ Δ, δ⁻¹ ∈ Δ := fun δ hδ ↦ by
    simp only [Δ, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hδ ⊢
    rcases hδ with rfl | hδ | ⟨u, hu, rfl⟩
    · exact Or.inl inv_one
    · exact Or.inr (Or.inr ⟨δ, hδ, rfl⟩)
    · exact Or.inr (Or.inl (by simpa using hu))
  have hΔ₀Δ : Δ₀ ⊆ Δ := fun δ hδ ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _ hδ)
  have hΔ : ∀ (x y : G → A), x ∈ Λ → y ∈ Λ → ∀ (U V : Finset G),
      Disjoint (U : Set G) ((V : Set G) * (Δ : Set G)) →
      ∃ z ∈ Λ, (∀ u ∈ U, z u = x u) ∧ (∀ v ∈ V, z v = y v) := fun x y hx hy U V hdisj ↦
    hΔ₀ x y hx hy U V (hdisj.mono_right (Set.mul_subset_mul_left (Finset.coe_subset.mpr hΔ₀Δ)))
  rcases hSFT with ⟨D₀, P₀, hDP₀⟩
  let D : Finset G := insert 1 (D₀ ∪ D₀.image (·⁻¹))
  have h1D : (1 : G) ∈ D := Finset.mem_insert_self 1 _
  have hDinv : ∀ d ∈ D, d⁻¹ ∈ D := fun d hd ↦ by
    simp only [D, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hd ⊢
    rcases hd with rfl | hd | ⟨u, hu, rfl⟩
    · exact Or.inl inv_one
    · exact Or.inr (Or.inr ⟨d, hd, rfl⟩)
    · exact Or.inr (Or.inl (by simpa using hu))
  have hD₀D : D₀ ⊆ D := fun d hd ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _ hd)
  have hΛ_sft : (Λ : Set (G → A)) =
      sftSet (D : Set G) (Λ.patternSubmodule (D : Set G) : Set _) := by
    rw [LinearSubshift.coe_patternSubmodule, hDP₀]
    exact sftSet_eq_sftSet_patternSet (Finset.coe_subset.mpr hD₀D)
  rcases hτ with ⟨τ', ⟨M₀, hM₀⟩, hτeq⟩
  let M : Finset G := insert 1 (M₀ ∪ M₀.image (·⁻¹))
  have h1M : (1 : G) ∈ M := Finset.mem_insert_self 1 _
  have hMinv : ∀ m ∈ M, m⁻¹ ∈ M := fun m hm ↦ by
    simp only [M, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hm ⊢
    rcases hm with rfl | hm | ⟨u, hu, rfl⟩
    · exact Or.inl inv_one
    · exact Or.inr (Or.inr ⟨m, hm, rfl⟩)
    · exact Or.inr (Or.inl (by simpa using hu))
  have hM₀M : M₀ ⊆ M := fun m hm ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _ hm)
  obtain ⟨μ, hμ⟩ := hM₀.mono hM₀M
  let P : Finset G := E * Δ * E.image (·⁻¹)
  have h1P : (1 : G) ∈ P := by
    have h1ED : (1 : G) ∈ E * Δ := by simpa using Finset.mul_mem_mul h1E h1Δ
    simpa [P] using Finset.mul_mem_mul h1ED (Finset.mem_image_of_mem (·⁻¹) h1E)
  have hPinv : ∀ p ∈ P, p⁻¹ ∈ P := by
    intro p hp
    rw [Finset.mem_mul] at hp
    rcases hp with ⟨ed, hed, _, he₂, rfl⟩
    rw [Finset.mem_mul] at hed
    rcases hed with ⟨e₁, he₁, δ, hδ, rfl⟩
    rw [Finset.mem_image] at he₂
    rcases he₂ with ⟨e₂, he₂, rfl⟩
    have hEq : (e₁ * δ * e₂⁻¹)⁻¹ = e₂ * δ⁻¹ * e₁⁻¹ := by
      simp [mul_inv_rev, mul_assoc]
    rw [hEq]
    exact Finset.mul_mem_mul (Finset.mul_mem_mul he₂ (hΔinv δ hδ))
      (Finset.mem_image_of_mem (·⁻¹) he₁)
  have hPne : P.Nonempty := ⟨1, h1P⟩
  have hPpos : (0 : ℝ) < #P := by exact_mod_cast hPne.card_pos
  let L : Finset G := D * D * M
  have hε₂ : (0 : ℝ) < 1 / (2 * (#P : ℝ) * ((Module.finrank K A : ℝ) + 1)) := by positivity
  obtain ⟨F, -, hF_intE, hF_intL, -⟩ :=
    exists_right_foelner_two_sets hG E L (by norm_num : (0 : ℝ) < 1 / 2) hε₂
  obtain ⟨T, hTF, hTsepP, hTpack⟩ := exists_separated_subset (rightInterior F E) P h1P hPinv
  have hTsep : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ →
      Disjoint ((t₁ • E : Finset G) : Set G) (((t₂ • E : Finset G) : Set G) * (Δ : Set G)) := by
    intro t₁ ht₁ t₂ ht₂ hne
    rw [Set.disjoint_left]
    intro g hg₁ hg₂
    rw [Finset.mem_coe, Finset.mem_smul_finset] at hg₁
    rcases hg₁ with ⟨e₁, he₁, rfl⟩
    rw [Set.mem_mul] at hg₂
    rcases hg₂ with ⟨x, hx, δ, hδ, hEq⟩
    rw [Finset.mem_coe, Finset.mem_smul_finset] at hx
    rcases hx with ⟨e₂, he₂, rfl⟩
    have ht₂Eq : t₁ * (e₁ * δ⁻¹ * e₂⁻¹) = t₂ := by
      have := congr_arg (· * (δ⁻¹ * e₂⁻¹)) hEq.symm
      simpa [mul_assoc] using this
    have hmemP : e₁ * δ⁻¹ * e₂⁻¹ ∈ P :=
      Finset.mul_mem_mul (Finset.mul_mem_mul he₁ (hΔinv δ hδ))
        (Finset.mem_image_of_mem (·⁻¹) he₂)
    exact hTsepP t₁ ht₁ t₂ ht₂ hne (Finset.mem_smul_finset.mpr ⟨_, hmemP, ht₂Eq⟩)
  have hstepA := finrank_patternSubmodule_ge_add_card hΓΛ hΔ hltE hTF hTsep
  let C : Finset G := rightInterior F M
  let C₀ : Finset G := rightInterior C (D * D)
  let B : Finset G := C \ C₀
  have hCF : C ⊆ F := Finset.filter_subset _ F
  have hC₀C : C₀ ⊆ C := Finset.filter_subset _ C
  have hstepB : Module.finrank K (Λ.patternSubmodule (C : Set G)) ≤
      Module.finrank K (Γ.patternSubmodule (F : Set G)) + Module.finrank K A * #B :=
    finrank_patternSubmodule_le_of_preInjective
      (D := D) (M := M) (F := F)
      ⟨τ', ⟨M, μ, hμ⟩, hτeq⟩ hpre hΓ_img hDinv hMinv hΛ_sft hτeq hμ
  have hresFC := finrank_patternSubmodule_le_add_sdiff Λ hCF
  have hLsub : rightInterior F L ⊆ C₀ := by
    intro g hg
    rcases mem_rightInterior.mp hg with ⟨hgF, hgL⟩
    have h1DD : (1 : G) ∈ D * D := by simpa using Finset.mul_mem_mul h1D h1D
    refine mem_rightInterior.mpr ⟨mem_rightInterior.mpr ⟨hgF, fun m hmM ↦ ?_⟩, fun u huDD ↦ ?_⟩
    · simpa using hgL (1 * m) (Finset.mul_mem_mul h1DD hmM)
    · refine mem_rightInterior.mpr ⟨?_, fun m hmM ↦ ?_⟩
      · simpa using hgL (u * 1) (Finset.mul_mem_mul huDD h1M)
      · simpa [mul_assoc] using hgL (u * m) (Finset.mul_mem_mul huDD hmM)
  have hcollar_le : #(F \ C) + #B ≤ #(F \ rightInterior F L) := by
    have hdisj : Disjoint (F \ C) B :=
      Finset.disjoint_left.mpr fun g hg₁ hg₂ ↦
        (Finset.mem_sdiff.mp hg₁).2 (Finset.mem_sdiff.mp hg₂).1
    have hunion : (F \ C) ∪ B ⊆ F \ rightInterior F L := by
      intro g hg
      rw [Finset.mem_union] at hg
      rcases hg with hg | hg
      · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hg).1,
          fun h ↦ (Finset.mem_sdiff.mp hg).2 (hC₀C (hLsub h))⟩
      · exact Finset.mem_sdiff.mpr ⟨hCF (Finset.mem_sdiff.mp hg).1,
          fun h ↦ (Finset.mem_sdiff.mp hg).2 (hLsub h)⟩
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hunion
  have hT_le : #T ≤ Module.finrank K A * #(F \ rightInterior F L) := by
    have h1 : #T ≤ Module.finrank K A * #(F \ C) + Module.finrank K A * #B := by omega
    calc #T ≤ Module.finrank K A * #(F \ C) + Module.finrank K A * #B := h1
      _ = Module.finrank K A * (#(F \ C) + #B) := (Nat.mul_add _ _ _).symm
      _ ≤ Module.finrank K A * #(F \ rightInterior F L) := Nat.mul_le_mul_left _ hcollar_le
  exact false_of_foelner_packing_ineq (Finset.filter_subset _ F) hPne hF_intE hF_intL hTpack hT_le

/-- **Linear Garden of Eden Theorem** (Ceccherini-Silberstein & Coornaert, 2012): over a group
with Følner sets and a finite-dimensional alphabet `A`, a linear cellular automaton with closed
image on a strongly irreducible linear SFT is surjective if and only if it is pre-injective. -/
theorem surjective_iff_isPreInjectiveOn_of_isClosed_range_of_hasFoelnerSets
    [FiniteDimensional K A] (hG : TauCeti.HasFoelnerSets G)
    {Λ : LinearSubshift K G A}
    (hSFT : IsSFT (Λ : Set (G → A)))
    (hirred : IsStronglyIrreducible (Λ : Set (G → A)))
    {τ : Λ → Λ} (hτ : IsLinearCAOn Λ Λ τ)
    (hclosed : IsClosed (Subtype.val '' Set.range τ)) :
    Function.Surjective τ ↔ IsPreInjectiveOn Λ Λ τ :=
  ⟨isPreInjectiveOn_of_surjective_of_hasFoelnerSets hG hτ,
    surjective_of_isPreInjectiveOn_of_isClosed_range_of_hasFoelnerSets
      hG hSFT hirred hτ hclosed⟩

end MyhillDirection

end

end Papers.arxiv_2011_14191
