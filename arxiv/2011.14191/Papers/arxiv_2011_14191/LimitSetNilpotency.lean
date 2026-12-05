module

public import Papers.arxiv_2011_14191.Restriction
public import Papers.arxiv_2011_14191.SpaceTime

import PaperLib.GroupTheory.SubgroupGrowth.PolynomialGrowth
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Limit Sets and Nilpotency of Linear Cellular Automata

This module formalizes the countable space-time inverse system, the limit set linear subshift
`limitSetLinearSubshift`, the structural and stability properties of limit sets for linear cellular
automata over finitely generated groups and linear-sofic subshifts, and the characterizations of
nilpotency for linear cellular automata on linear-sofic and topologically mixing linear subshifts.

## Main declarations

* `Papers.arxiv_2011_14191.countableSpaceTimeSpace`, `countableSpaceTime_mono`,
  `countableSpaceTimeHoriz`, `countableSpaceTimeVert`, `countableSpaceTimeVert_horiz`,
  `exists_exhausting_memorySeq`, `backwardOrbit_of_countableSpaceTime`: countable space-time
  inverse system associated with an exhausting sequence `(M n)` satisfying `(M-1)`–`(M-3)` and
  its glued backward orbits.
* `Papers.arxiv_2011_14191.limitSetLinearSubshift`, `limitSetLinearSubshift_le`,
  `limitSetLinearSubshift_eq_iInf`, `limitSetLinearSubshiftEquiv`,
  `limitSetLinearSubshiftUniformEquiv`, `iterateRangeLinearSubshiftEquiv`, `isSFT_bot`:
  the limit set as a `LinearSubshift`, its linear and uniform equivalences, and SFT property of `⊥`.
* `Papers.arxiv_2011_14191.isSubshift_limitSet`,
  `recurrence_hierarchy_subset_limitSet_of_isLinearCAOn`,
  `isStable_of_isSFT_limitSet_of_fg`, `isStable_of_finiteDimensional_limitSet_of_fg`,
  `limitSet_properties_of_fg`: limit-set properties for linear CAs over finitely generated groups.
* `Papers.arxiv_2011_14191.isStable_of_isSFT_limitSet_of_isLinearSofic`,
  `isStable_of_finiteDimensional_limitSet_of_isLinearSofic`,
  `limitSet_properties_of_isLinearSofic`: extension to arbitrary groups and linear-sofic subshifts.
* `Papers.arxiv_2011_14191.isNilpotentMap_iff_limitSet_eq_singleton_zero_of_isLinearSofic`:
  nilpotency of a linear CA on a linear-sofic subshift iff its limit set is `{0}`.
* `Papers.arxiv_2011_14191.tfae_isNilpotentMap_of_fg_of_isTopologicallyMixing`,
  `tfae_isNilpotentMap_of_isLinearSofic_of_isTopologicallyMixing`: five-way equivalence between
  nilpotency, pointwise nilpotency, finite-dimensionality of an iterated image,
  finite-dimensionality of the limit set, and triviality of the limit set.
* `Papers.arxiv_2011_14191.isTopologicallyMixing_top`,
  `nonvacuity_char_nilpotent_top`: topological mixing of the full shift `⊤` over any group
  `G`, with joint inhabitation checks on finitely generated `Multiplicative ℤ` and
  `FreeGroup (Fin 2)` and non-finitely-generated `Multiplicative ℚ`.

## Source correspondence

* Ceccherini-Silberstein, Coornaert, Phung, *On linear shifts of finite type and their
  endomorphisms*, `arXiv:2011.14191`:
  - Section 3.2 (Definition 3.3): `countableSpaceTimeSpace`, `countableSpaceTimeHoriz`,
    `countableSpaceTimeVert`, `countableSpaceTimeVert_horiz`, `exists_exhausting_memorySeq`.
  - Section 1 & Section 5 (Theorem 1.5): `isSubshift_limitSet`,
    `recurrence_hierarchy_subset_limitSet_of_isLinearCAOn`,
    `isStable_of_isSFT_limitSet_of_fg`, `isStable_of_finiteDimensional_limitSet_of_fg`,
    `limitSet_properties_of_fg`.
  - Section 1 & Section 5 (Corollary 1.6):
    `isStable_of_isSFT_limitSet_of_isLinearSofic`,
    `isStable_of_finiteDimensional_limitSet_of_isLinearSofic`,
    `limitSet_properties_of_isLinearSofic`.
  - Section 1 & Section 5 (Theorem 1.8):
    `isNilpotentMap_iff_limitSet_eq_singleton_zero_of_isLinearSofic`.
  - Section 1 & Section 5 (Theorem 1.9):
    `tfae_isNilpotentMap_of_fg_of_isTopologicallyMixing`.
  - Section 1 & Section 5 (Corollary 1.10):
    `tfae_isNilpotentMap_of_isLinearSofic_of_isTopologicallyMixing`.
-/

open scoped Pointwise
namespace Papers.arxiv_2011_14191
@[expose] public section

/-! ### Countable space-time inverse system -/

section CountableSpaceTime
variable {K G A : Type*} [Field K] [Group G] [AddCommGroup A] [Module K A] [UniformSpace A]

/-- The `(i, j)`-th space-time pattern space `L_{M_{i+j}} ≤ A^{M_{i+j}}` in the countable
space-time inverse system associated with `M : ℕ → Finset G`. -/
noncomputable def countableSpaceTimeSpace (L : LinearSubshift K G A) (M : ℕ → Finset G)
    (i j : ℕ) : Submodule K (↥((M (i + j) : Finset G) : Set G) → A) :=
  L.patternSubmodule ((M (i + j) : Finset G) : Set G)
theorem countableSpaceTimeSpace_def (L : LinearSubshift K G A) (M : ℕ → Finset G) (i j : ℕ) :
    countableSpaceTimeSpace L M i j = L.patternSubmodule ((M (i + j) : Finset G) : Set G) := rfl
@[simp, grind =] theorem mem_countableSpaceTimeSpace {L : LinearSubshift K G A}
    {M : ℕ → Finset G} {i j : ℕ} {p : ↥((M (i + j) : Finset G) : Set G) → A} :
    p ∈ countableSpaceTimeSpace L M i j ↔
      ∃ x ∈ L, ((M (i + j) : Finset G) : Set G).domRestrict x = p := Iff.rfl

private lemma finset_subset_succ_of_one_mem {M : ℕ → Finset G} (h1 : (1 : G) ∈ M 1)
    (hMul : ∀ a b : ℕ, (M a : Set G) * (M b : Set G) ⊆ M (a + b)) (n : ℕ) :
    M n ⊆ M (n + 1) := fun g hg ↦ by
  have hmem : g * 1 ∈ (M n : Set G) * (M 1 : Set G) := Set.mul_mem_mul hg h1
  exact Finset.mem_coe.mp (by simpa only [mul_one] using hMul n 1 hmem)

/-- Monotonicity `M m ⊆ M n` (`m ≤ n`) induced by `1 ∈ M 1` and `(M-2)`. -/
theorem countableSpaceTime_mono {M : ℕ → Finset G} (h1 : (1 : G) ∈ M 1)
    (hMul : ∀ a b : ℕ, (M a : Set G) * (M b : Set G) ⊆ M (a + b)) : Monotone M := fun _ _ hmn ↦ by
  induction hmn with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans (finset_subset_succ_of_one_mem h1 hMul _)

private lemma mem_add_one_of_mem {M : ℕ → Finset G} {Mτ : Finset G} (hM1 : M 1 = Mτ)
    (hMul : ∀ a b : ℕ, (M a : Set G) * (M b : Set G) ⊆ M (a + b)) {i j : ℕ} {g m : G}
    (hg : g ∈ M (i + j)) (hm : m ∈ Mτ) : g * m ∈ M (i + (j + 1)) :=
  hMul (i + j) 1 (Set.mul_mem_mul hg (hM1 ▸ hm))

/-- The unit-horizontal transition map `p_{i j} : L_{i+1, j} →ₗ[K] L_{i j}` given by restriction
to `M (i + j) ⊆ M ((i + 1) + j)`. -/
noncomputable def countableSpaceTimeHoriz (L : LinearSubshift K G A) (M : ℕ → Finset G)
    (h1 : (1 : G) ∈ M 1) (hMul : ∀ a b : ℕ, (M a : Set G) * (M b : Set G) ⊆ M (a + b))
    (i j : ℕ) :
    countableSpaceTimeSpace L M (i + 1) j →ₗ[K] countableSpaceTimeSpace L M i j where
  toFun σ :=
    ⟨fun g ↦ σ.1 ⟨g.1, countableSpaceTime_mono h1 hMul (by omega : i + j ≤ (i + 1) + j) g.2⟩, by
      rcases (mem_countableSpaceTimeSpace (L := L)).mp σ.2 with ⟨x, hxL, hxEq⟩
      refine (mem_countableSpaceTimeSpace (L := L)).mpr ⟨x, hxL, ?_⟩; ext ⟨g, hg⟩
      simpa [Set.domRestrict_apply] using congr_fun hxEq
        ⟨g, countableSpaceTime_mono h1 hMul (by omega : i + j ≤ (i + 1) + j) hg⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem countableSpaceTimeHoriz_def (L : LinearSubshift K G A) (M : ℕ → Finset G)
    (h1 : (1 : G) ∈ M 1) (hMul : ∀ a b : ℕ, (M a : Set G) * (M b : Set G) ⊆ M (a + b))
    (i j : ℕ) (σ : countableSpaceTimeSpace L M (i + 1) j)
    (g : ↥((M (i + j) : Finset G) : Set G)) :
    (countableSpaceTimeHoriz L M h1 hMul i j σ).1 g =
      σ.1 ⟨g.1, countableSpaceTime_mono h1 hMul (by omega : i + j ≤ (i + 1) + j) g.2⟩ := rfl
@[grind =] theorem countableSpaceTimeHoriz_apply (L : LinearSubshift K G A) (M : ℕ → Finset G)
    (h1 : (1 : G) ∈ M 1) (hMul : ∀ a b : ℕ, (M a : Set G) * (M b : Set G) ⊆ M (a + b))
    (i j : ℕ) (σ : countableSpaceTimeSpace L M (i + 1) j)
    (g : ↥((M (i + j) : Finset G) : Set G)) :
    (countableSpaceTimeHoriz L M h1 hMul i j σ).1 g =
      σ.1 ⟨g.1, countableSpaceTime_mono h1 hMul (by omega : i + j ≤ (i + 1) + j) g.2⟩ := rfl

omit [UniformSpace A] in
private lemma ambientCountableVert_domRestrict {τExt : (G → A) → (G → A)} {Mτ : Finset G}
    (hMτ : HasLinearMemorySet K τExt Mτ) {M : ℕ → Finset G} (hM1 : M 1 = Mτ)
    (hMul : ∀ a b : ℕ, (M a : Set G) * (M b : Set G) ⊆ M (a + b)) (i j : ℕ) (x : G → A) :
    ((restrictLinearMap K A ((M (i + j) : Finset G) : Set G)).comp
      ((linearEndOfHasLinearMemorySet hMτ).comp
        (extZeroLinearMap K A ((M (i + (j + 1)) : Finset G) : Set G))))
      (((M (i + (j + 1)) : Finset G) : Set G).domRestrict x) =
      ((M (i + j) : Finset G) : Set G).domRestrict (τExt x) := by
  ext ⟨g, hg⟩
  simp only [LinearMap.comp_apply, restrictLinearMap_apply, Set.domRestrict_apply]
  change τExt (extZeroLinearMap K A ((M (i + (j + 1)) : Finset G) : Set G)
    (((M (i + (j + 1)) : Finset G) : Set G).domRestrict x)) g = τExt x g
  refine hMτ.eq_of_eqOn fun m hm ↦ ?_
  have hgm : g * m ∈ M (i + (j + 1)) := mem_add_one_of_mem hM1 hMul hg hm
  rw [extZeroLinearMap_apply_mem K A _ hgm, Set.domRestrict_apply]

/-- The unit-vertical transition map `q_{i j} : L_{i, j+1} →ₗ[K] L_{i j}` induced by `τ`. -/
noncomputable def countableSpaceTimeVert {L : LinearSubshift K G A} {τ : L → L}
    {τExt : (G → A) → (G → A)} {Mτ : Finset G} (hMτ : HasLinearMemorySet K τExt Mτ)
    (hext : ∀ x : L, (τ x : G → A) = τExt x.1) {M : ℕ → Finset G} (hM1 : M 1 = Mτ)
    (hMul : ∀ a b : ℕ, (M a : Set G) * (M b : Set G) ⊆ M (a + b)) (i j : ℕ) :
    countableSpaceTimeSpace L M i (j + 1) →ₗ[K] countableSpaceTimeSpace L M i j where
  toFun σ :=
    ⟨((restrictLinearMap K A ((M (i + j) : Finset G) : Set G)).comp
      ((linearEndOfHasLinearMemorySet hMτ).comp
        (extZeroLinearMap K A ((M (i + (j + 1)) : Finset G) : Set G)))) σ.1, by
      rcases (mem_countableSpaceTimeSpace (L := L)).mp σ.2 with ⟨x, hxL, hxEq⟩
      refine (mem_countableSpaceTimeSpace (L := L)).mpr ⟨(τ ⟨x, hxL⟩).1, (τ ⟨x, hxL⟩).2, ?_⟩
      rw [← hxEq, ambientCountableVert_domRestrict hMτ hM1 hMul i j x, hext ⟨x, hxL⟩]⟩
  map_add' σ₁ σ₂ := Subtype.ext (map_add _ σ₁.1 σ₂.1)
  map_smul' c σ := Subtype.ext (map_smul _ c σ.1)
theorem countableSpaceTimeVert_def {L : LinearSubshift K G A} {τ : L → L}
    {τExt : (G → A) → (G → A)} {Mτ : Finset G} (hMτ : HasLinearMemorySet K τExt Mτ)
    (hext : ∀ x : L, (τ x : G → A) = τExt x.1) {M : ℕ → Finset G} (hM1 : M 1 = Mτ)
    (hMul : ∀ a b : ℕ, (M a : Set G) * (M b : Set G) ⊆ M (a + b)) (i j : ℕ)
    (σ : countableSpaceTimeSpace L M i (j + 1)) (g : ↥((M (i + j) : Finset G) : Set G)) :
    (countableSpaceTimeVert hMτ hext hM1 hMul i j σ).1 g =
      τExt (extZeroLinearMap K A ((M (i + (j + 1)) : Finset G) : Set G) σ.1) g.1 := rfl
@[grind =] theorem countableSpaceTimeVert_apply {L : LinearSubshift K G A} {τ : L → L}
    {τExt : (G → A) → (G → A)} {Mτ : Finset G} (hMτ : HasLinearMemorySet K τExt Mτ)
    (hext : ∀ x : L, (τ x : G → A) = τExt x.1) {M : ℕ → Finset G} (hM1 : M 1 = Mτ)
    (hMul : ∀ a b : ℕ, (M a : Set G) * (M b : Set G) ⊆ M (a + b)) (i j : ℕ)
    (σ : countableSpaceTimeSpace L M i (j + 1)) (g : ↥((M (i + j) : Finset G) : Set G)) :
    (countableSpaceTimeVert hMτ hext hM1 hMul i j σ).1 g =
      τExt (extZeroLinearMap K A ((M (i + (j + 1)) : Finset G) : Set G) σ.1) g.1 := rfl
/-- Evaluation of `countableSpaceTimeVert` on a pattern coming from a configuration `x : L`. -/
theorem countableSpaceTimeVert_of_domRestrict {L : LinearSubshift K G A} {τ : L → L}
    {τExt : (G → A) → (G → A)} {Mτ : Finset G} (hMτ : HasLinearMemorySet K τExt Mτ)
    (hext : ∀ x : L, (τ x : G → A) = τExt x.1) {M : ℕ → Finset G} (hM1 : M 1 = Mτ)
    (hMul : ∀ a b : ℕ, (M a : Set G) * (M b : Set G) ⊆ M (a + b)) (i j : ℕ)
    (x : L) (σ : countableSpaceTimeSpace L M i (j + 1))
    (hσ : σ.1 = ((M (i + (j + 1)) : Finset G) : Set G).domRestrict x.1) :
    (countableSpaceTimeVert hMτ hext hM1 hMul i j σ).1 =
      ((M (i + j) : Finset G) : Set G).domRestrict (τ x).1 := by
  have h := ambientCountableVert_domRestrict hMτ hM1 hMul i j x.1
  rw [← hσ] at h; ext ⟨g, hg⟩
  have hval := congr_fun h ⟨g, hg⟩
  simp only [LinearMap.comp_apply, restrictLinearMap_apply, Set.domRestrict_apply] at hval
  change (countableSpaceTimeVert hMτ hext hM1 hMul i j σ).1 ⟨g, hg⟩ = (τ x).1 g
  rw [countableSpaceTimeVert_apply, hext x]; exact hval

/-- Commutation of unit-horizontal and unit-vertical transition maps:
`q_{i, j} ∘ p_{i, j+1} = p_{i, j} ∘ q_{i+1, j}`. -/
theorem countableSpaceTimeVert_horiz {L : LinearSubshift K G A} {τ : L → L}
    {τExt : (G → A) → (G → A)} {Mτ : Finset G} (hMτ : HasLinearMemorySet K τExt Mτ)
    (hext : ∀ x : L, (τ x : G → A) = τExt x.1) {M : ℕ → Finset G} (hM1 : M 1 = Mτ)
    (h1Mτ : (1 : G) ∈ Mτ) (hMul : ∀ a b : ℕ, (M a : Set G) * (M b : Set G) ⊆ M (a + b))
    (i j : ℕ) (σ : countableSpaceTimeSpace L M (i + 1) (j + 1)) :
    countableSpaceTimeVert hMτ hext hM1 hMul i j
        (countableSpaceTimeHoriz L M (hM1 ▸ h1Mτ) hMul i (j + 1) σ) =
      countableSpaceTimeHoriz L M (hM1 ▸ h1Mτ) hMul i j
        (countableSpaceTimeVert hMτ hext hM1 hMul (i + 1) j σ) := by
  rcases (mem_countableSpaceTimeSpace (L := L)).mp σ.2 with ⟨x, hxL, hxEq⟩
  have hhoriz : (countableSpaceTimeHoriz L M (hM1 ▸ h1Mτ) hMul i (j + 1) σ).1 =
      ((M (i + (j + 1)) : Finset G) : Set G).domRestrict x := by
    ext ⟨g, hg⟩
    rw [countableSpaceTimeHoriz_apply, Set.domRestrict_apply]
    simpa [Set.domRestrict_apply] using
      (congr_fun hxEq ⟨g, countableSpaceTime_mono (hM1 ▸ h1Mτ) hMul (by omega) hg⟩).symm
  have h1 := countableSpaceTimeVert_of_domRestrict hMτ hext hM1 hMul i j ⟨x, hxL⟩ _ hhoriz
  have h2 := countableSpaceTimeVert_of_domRestrict hMτ hext hM1 hMul (i + 1) j ⟨x, hxL⟩ σ hxEq.symm
  apply Subtype.ext; ext ⟨g, hg⟩
  rw [h1, countableSpaceTimeHoriz_apply, h2]; rfl

private noncomputable def exhaustingSeqAux [DecidableEq G] (e : ℕ → G) (Mτ : Finset G) :
    ℕ → Finset G
  | 0 => {1}
  | 1 => Mτ
  | n + 2 =>
    insert (e n) <| Finset.univ.biUnion fun k : Fin (n + 1) ↦
      exhaustingSeqAux e Mτ (k.1 + 1) * exhaustingSeqAux e Mτ (n + 1 - k.1)

private lemma exhaustingSeqAux_mul [DecidableEq G] (e : ℕ → G) (Mτ : Finset G) :
    ∀ m i j : ℕ, i + j = m →
      (exhaustingSeqAux e Mτ i : Set G) * (exhaustingSeqAux e Mτ j : Set G) ⊆
        exhaustingSeqAux e Mτ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro i j hij
    rcases i with _ | i
    · simp only [Nat.zero_add] at hij; subst hij
      rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [exhaustingSeqAux, Finset.mem_coe, Finset.mem_singleton] at ha; subst ha; simpa using hb
    · rcases j with _ | j
      · simp only [Nat.add_zero] at hij; subst hij
        rintro _ ⟨a, ha, b, hb, rfl⟩
        rw [exhaustingSeqAux, Finset.mem_coe, Finset.mem_singleton] at hb; subst hb; simpa using ha
      · have hm : m = (i + j) + 2 := by omega
        subst hm
        rintro _ ⟨a, ha, b, hb, rfl⟩
        rw [Finset.mem_coe, exhaustingSeqAux, Finset.mem_insert, Finset.mem_biUnion]
        right
        refine ⟨⟨i, by omega⟩, Finset.mem_univ _, Finset.mul_mem_mul (Finset.mem_coe.mp ha) ?_⟩
        simpa only [show i + j + 1 - i = j + 1 by omega] using Finset.mem_coe.mp hb

/-- Every countable group admits a sequence `M : ℕ → Finset G` satisfying `(M-1)`–`(M-3)` for a
given finite subset `Mτ : Finset G`. -/
theorem exists_exhausting_memorySeq [Countable G] (Mτ : Finset G) :
    ∃ M : ℕ → Finset G,
      M 0 = {1} ∧ M 1 = Mτ ∧ (∀ i j : ℕ, (M i : Set G) * (M j : Set G) ⊆ M (i + j)) ∧
        ∀ g : G, ∃ n : ℕ, g ∈ M n := by
  classical
  have _ : Nonempty G := ⟨1⟩
  obtain ⟨e, he⟩ := exists_surjective_nat G
  refine ⟨exhaustingSeqAux e Mτ, by simp [exhaustingSeqAux], by simp [exhaustingSeqAux],
    fun i j ↦ exhaustingSeqAux_mul e Mτ (i + j) i j rfl, fun g ↦ ?_⟩
  obtain ⟨n, rfl⟩ := he g
  exact ⟨n + 2, by rw [exhaustingSeqAux]; exact Finset.mem_insert_self (e n) _⟩

/-- Gluing a compatible thread `(c i j)` of the countable space-time inverse system (under
`(M-1)`–`(M-3)`) produces a backward orbit in `BackwardOrbit τ` matching `(c 0 0)` at `1 : G`. -/
theorem backwardOrbit_of_countableSpaceTime {L : LinearSubshift K G A} {τ : L → L}
    {τExt : (G → A) → (G → A)} {Mτ : Finset G} (hMτ : HasLinearMemorySet K τExt Mτ)
    (hext : ∀ x : L, (τ x : G → A) = τExt x.1) {M : ℕ → Finset G}
    (hM0 : M 0 = {1}) (hM1 : M 1 = Mτ) (h1Mτ : (1 : G) ∈ Mτ)
    (hMul : ∀ a b : ℕ, (M a : Set G) * (M b : Set G) ⊆ M (a + b))
    (hExh : ∀ g : G, ∃ n : ℕ, g ∈ M n) (c : ∀ i j : ℕ, countableSpaceTimeSpace L M i j)
    (hcHoriz : ∀ i j : ℕ,
      countableSpaceTimeHoriz L M (hM1 ▸ h1Mτ) hMul i j (c (i + 1) j) = c i j)
    (hcVert : ∀ i j : ℕ,
      countableSpaceTimeVert hMτ hext hM1 hMul i j (c i (j + 1)) = c i j) :
    ∃ s : ℕ → L, s ∈ BackwardOrbit τ ∧
      ∀ (i j : ℕ), ((M (i + j) : Finset G) : Set G).domRestrict (s j).1 = (c i j).1 ∧
        (s 0).1 1 = (c 0 0).1 ⟨1, by rw [hM0]; exact Finset.mem_singleton_self 1⟩ := by
  have hmono : Monotone M := countableSpaceTime_mono (hM1 ▸ h1Mτ) hMul
  have hcHoriz_le : ∀ {i i' : ℕ} (hi : i ≤ i') (j : ℕ)
      (g : ↥((M (i + j) : Finset G) : Set G)),
      (c i' j).1 ⟨g.1, hmono (by omega : i + j ≤ i' + j) g.2⟩ = (c i j).1 g := by
    intro i i' hi j g
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
    induction d with
    | zero => rfl
    | succ d ih =>
      have hstep := congr_fun (congr_arg Subtype.val (hcHoriz (i + d) j))
        ⟨g.1, hmono (by omega : i + j ≤ (i + d) + j) g.2⟩
      rw [countableSpaceTimeHoriz_apply] at hstep
      exact hstep.trans (ih (Nat.le_add_right i d))
  let sFun : ℕ → G → A := fun j g ↦
    (c (hExh g).choose j).1 ⟨g, hmono (by omega : (hExh g).choose ≤ (hExh g).choose + j)
      (hExh g).choose_spec⟩
  have hsAgree : ∀ i j : ℕ, ((M (i + j) : Finset G) : Set G).domRestrict (sFun j) = (c i j).1 := by
    intro i j; ext ⟨g, hg⟩
    let i₀ := (hExh g).choose
    have hg0 : g ∈ M (i₀ + j) := hmono (by omega : i₀ ≤ i₀ + j) (hExh g).choose_spec
    exact (hcHoriz_le (le_max_right i i₀) j ⟨g, hg0⟩).symm.trans
      (hcHoriz_le (le_max_left i i₀) j ⟨g, hg⟩)
  have hsMem : ∀ j : ℕ, sFun j ∈ L := fun j ↦
    L.mem_of_forall_exhausting_patternSubmodule (M := fun i ↦ M (i + j))
      (fun _ _ hmn ↦ hmono (by omega)) (fun g ↦ ⟨(hExh g).choose,
        hmono (by omega) (hExh g).choose_spec⟩) fun i ↦ by rw [hsAgree i j]; exact (c i j).2
  let s : ℕ → L := fun j ↦ ⟨sFun j, hsMem j⟩
  refine ⟨s, mem_backwardOrbit.mpr fun j ↦ Subtype.ext (funext fun g ↦ ?_),
    fun i j ↦ ⟨hsAgree i j, ?_⟩⟩
  · obtain ⟨i, hi⟩ := hExh g
    have hgij : g ∈ M (i + j) := hmono (by omega : i ≤ i + j) hi
    have hv := countableSpaceTimeVert_of_domRestrict hMτ hext hM1 hMul i j (s (j + 1))
      (c i (j + 1)) (hsAgree i (j + 1)).symm
    have hstep := congr_fun (congr_arg Subtype.val (hcVert i j)) ⟨g, hgij⟩
    have hv' := (congr_fun hv ⟨g, hgij⟩).symm.trans hstep
    simpa [s, Set.domRestrict_apply] using hv'.trans (congr_fun (hsAgree i j) ⟨g, hgij⟩).symm
  · have h0 := congr_fun (hsAgree 0 0) ⟨1, by rw [hM0]; exact Finset.mem_singleton_self 1⟩
    simpa [s, Set.domRestrict_apply] using h0

end CountableSpaceTime

/-! ### `limitSetLinearSubshift` and basic bridges -/

section LimitSetSubshift
variable {K G A : Type*} [Field K] [Group G] [AddCommGroup A] [Module K A]

/-- For a linear CA `τ : L → L` over finite-dimensional discrete `A`, `Dynamics.limitSet τ`
viewed inside `G → A` as a `LinearSubshift K G A`. -/
def limitSetLinearSubshift [FiniteDimensional K A] [UniformSpace A] [DiscreteTopology A]
    (L : LinearSubshift K G A) (τ : L → L) (hτ : IsLinearCAOn L L τ) :
    LinearSubshift K G A where
  carrier := Subtype.val '' Dynamics.limitSet τ
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, (limitSetSubmodule hτ).add_mem hx hy, rfl⟩
  zero_mem' := ⟨0, (limitSetSubmodule hτ).zero_mem, rfl⟩
  smul_mem' := by
    rintro c _ ⟨x, hx, rfl⟩
    exact ⟨c • x, (limitSetSubmodule hτ).smul_mem c hx, rfl⟩
  isClosed' :=
    (L.isClosed.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed).mp
      (isClosed_limitSet_of_isLinearCAOn hτ)
  shift_mem' := by
    rintro g _ ⟨x, hx, rfl⟩
    refine ⟨g • x, Dynamics.mem_limitSet_iff.mpr fun n ↦ ?_, rfl⟩
    rcases Dynamics.mem_limitSet_iff.mp hx n with ⟨y, hy⟩
    exact ⟨g • y, by rw [(hτ.iterate n).shift_equivariant g y, hy]⟩

section Bridges
variable [FiniteDimensional K A] [UniformSpace A] [DiscreteTopology A]
variable (L : LinearSubshift K G A) (τ : L → L) (hτ : IsLinearCAOn L L τ)

@[simp, grind =] theorem coe_limitSetLinearSubshift :
    (limitSetLinearSubshift L τ hτ : Set (G → A)) = Subtype.val '' Dynamics.limitSet τ := rfl
@[simp, grind =] theorem mem_limitSetLinearSubshift {x : G → A} :
    x ∈ limitSetLinearSubshift L τ hτ ↔ ∃ y ∈ Dynamics.limitSet τ, (y : G → A) = x := Iff.rfl

/-- `limitSetLinearSubshift L τ hτ` is contained in the ambient linear subshift `L`. -/
theorem limitSetLinearSubshift_le : limitSetLinearSubshift L τ hτ ≤ L := by
  rintro x ⟨y, _, rfl⟩; exact y.2

/-- `limitSetLinearSubshift L τ hτ` equals the infimum `⨅ n, iterateRangeLinearSubshift L τ hτ n`.
-/
theorem limitSetLinearSubshift_eq_iInf :
    limitSetLinearSubshift L τ hτ = ⨅ n : ℕ, iterateRangeLinearSubshift L τ hτ n :=
  SetLike.coe_injective (coe_iInf_iterateRangeLinearSubshift L τ hτ).symm

/-- `limitSetLinearSubshift L τ hτ` is contained in every `iterateRangeLinearSubshift L τ hτ n`. -/
theorem limitSetLinearSubshift_le_iterateRange (n : ℕ) :
    limitSetLinearSubshift L τ hτ ≤ iterateRangeLinearSubshift L τ hτ n := by
  rw [limitSetLinearSubshift_eq_iInf]; exact iInf_le (iterateRangeLinearSubshift L τ hτ) n

/-- Canonical `K`-linear equivalence `limitSetLinearSubshift L τ hτ ≃ₗ[K] limitSetSubmodule hτ`. -/
noncomputable def limitSetLinearSubshiftEquiv :
    limitSetLinearSubshift L τ hτ ≃ₗ[K] limitSetSubmodule hτ where
  toFun x := ⟨⟨x.1, limitSetLinearSubshift_le L τ hτ x.2⟩, by
    rcases (mem_limitSetLinearSubshift L τ hτ).mp x.2 with ⟨y, hy, hyx⟩
    exact (Subtype.ext hyx : y = ⟨x.1, limitSetLinearSubshift_le L τ hτ x.2⟩) ▸ hy⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun y := ⟨y.1.1, (mem_limitSetLinearSubshift L τ hτ).mpr ⟨y.1, y.2, rfl⟩⟩
  left_inv _ := Subtype.ext rfl; right_inv _ := Subtype.ext (Subtype.ext rfl)

@[simp, grind =] theorem limitSetLinearSubshiftEquiv_apply (x : limitSetLinearSubshift L τ hτ) :
    ((limitSetLinearSubshiftEquiv L τ hτ x : limitSetSubmodule hτ) : G → A) = x.1 := rfl
@[simp, grind =] theorem limitSetLinearSubshiftEquiv_symm_apply (y : limitSetSubmodule hτ) :
    ((limitSetLinearSubshiftEquiv L τ hτ).symm y : G → A) = y.1.1 := rfl

/-- Canonical uniform equivalence `limitSetLinearSubshift L τ hτ ≃ᵤ Dynamics.limitSet τ`. -/
noncomputable def limitSetLinearSubshiftUniformEquiv :
    limitSetLinearSubshift L τ hτ ≃ᵤ Dynamics.limitSet τ where
  toEquiv := (limitSetLinearSubshiftEquiv L τ hτ).toEquiv
  uniformContinuous_toFun := (uniformContinuous_subtype_val.subtype_mk _).subtype_mk _
  uniformContinuous_invFun :=
    (uniformContinuous_subtype_val.comp uniformContinuous_subtype_val).subtype_mk _

@[simp, grind =] theorem limitSetLinearSubshiftUniformEquiv_apply
    (x : limitSetLinearSubshift L τ hτ) :
    ((limitSetLinearSubshiftUniformEquiv L τ hτ x : Dynamics.limitSet τ) : G → A) = x.1 := rfl
@[simp, grind =] theorem limitSetLinearSubshiftUniformEquiv_symm_apply
    (y : Dynamics.limitSet τ) :
    ((limitSetLinearSubshiftUniformEquiv L τ hτ).symm y : G → A) = y.1.1 := rfl

omit [FiniteDimensional K A] [DiscreteTopology A] in
private lemma toLinearMap_pow_apply :
    ∀ (n : ℕ) (x : L), (hτ.toLinearMap ^ n) x = τ^[n] x
  | 0, _ => rfl
  | n + 1, x => by
    rw [pow_succ']
    change hτ.toLinearMap ((hτ.toLinearMap ^ n) x) = τ^[n + 1] x
    rw [toLinearMap_pow_apply n x, Function.iterate_succ_apply']; rfl

/-- Canonical `K`-linear equivalence
`iterateRangeLinearSubshift L τ hτ n ≃ₗ[K] LinearMap.range (hτ.toLinearMap ^ n)`. -/
noncomputable def iterateRangeLinearSubshiftEquiv (n : ℕ) :
    iterateRangeLinearSubshift L τ hτ n ≃ₗ[K] LinearMap.range (hτ.toLinearMap ^ n) where
  toFun z :=
    ⟨⟨z.1, by
      rcases (mem_iterateRangeLinearSubshift L τ hτ n).mp z.2 with ⟨y, hy⟩
      exact hy ▸ (τ^[n] y).2⟩, by
      rcases (mem_iterateRangeLinearSubshift L τ hτ n).mp z.2 with ⟨y, hy⟩
      exact ⟨y, Subtype.ext (by rw [toLinearMap_pow_apply L τ hτ n y]; exact hy)⟩⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun y :=
    ⟨y.1.1, by
      rcases y.2 with ⟨x, hx⟩
      refine (mem_iterateRangeLinearSubshift L τ hτ n).mpr ⟨x, ?_⟩
      rw [← toLinearMap_pow_apply L τ hτ n x, hx]⟩
  left_inv _ := Subtype.ext rfl; right_inv _ := Subtype.ext (Subtype.ext rfl)

@[simp, grind =] theorem iterateRangeLinearSubshiftEquiv_apply (n : ℕ)
    (z : iterateRangeLinearSubshift L τ hτ n) :
    ((iterateRangeLinearSubshiftEquiv L τ hτ n z : LinearMap.range (hτ.toLinearMap ^ n)) :
      G → A) = z.1 := rfl
@[simp, grind =] theorem iterateRangeLinearSubshiftEquiv_symm_apply (n : ℕ)
    (y : LinearMap.range (hτ.toLinearMap ^ n)) :
    ((iterateRangeLinearSubshiftEquiv L τ hτ n).symm y : G → A) = y.1.1 := rfl

/-- Finite-dimensionality equivalence between `iterateRangeLinearSubshift L τ hτ n` and
`LinearMap.range (hτ.toLinearMap ^ n)`. -/
theorem finiteDimensional_iterateRangeLinearSubshift_iff (n : ℕ) :
    FiniteDimensional K (iterateRangeLinearSubshift L τ hτ n) ↔
      FiniteDimensional K (LinearMap.range (hτ.toLinearMap ^ n)) :=
  ⟨fun _ ↦ (iterateRangeLinearSubshiftEquiv L τ hτ n).finiteDimensional,
    fun _ ↦ (iterateRangeLinearSubshiftEquiv L τ hτ n).symm.finiteDimensional⟩

/-- Finite-dimensionality equivalence between `limitSetLinearSubshift L τ hτ` and
`limitSetSubmodule hτ`. -/
theorem finiteDimensional_limitSetLinearSubshift_iff :
    FiniteDimensional K (limitSetLinearSubshift L τ hτ) ↔
      FiniteDimensional K (limitSetSubmodule hτ) :=
  ⟨fun _ ↦ (limitSetLinearSubshiftEquiv L τ hτ).finiteDimensional,
    fun _ ↦ (limitSetLinearSubshiftEquiv L τ hτ).symm.finiteDimensional⟩

end Bridges

/-- Over any `T1Space` alphabet `A`, the trivial linear subshift `⊥ ⊆ G → A` is of finite type
with defining window `{1}` and pattern set `{0}`. -/
theorem isSFT_bot [UniformSpace A] [T1Space A] :
    IsSFT ((⊥ : LinearSubshift K G A) : Set (G → A)) := by
  refine ⟨({1} : Finset G), ({0} : Set (↥(({1} : Finset G) : Set G) → A)), ?_⟩
  ext x; rw [SetLike.mem_coe, LinearSubshift.mem_bot, mem_sftSet]
  refine ⟨fun hx g ↦ ?_, fun hx ↦ funext fun g ↦ ?_⟩
  · subst hx; ext ⟨d, _⟩; simp
  · have hg := hx g; rw [Set.mem_singleton_iff] at hg
    simpa [domRestrict_shiftAct_inv_apply] using congr_fun hg ⟨1, Finset.mem_singleton_self 1⟩

end LimitSetSubshift

/-! ### Limit set theorems for finitely generated groups and linear-sofic subshifts -/

section LimitSetTheorems
variable {K G A : Type*} [Field K] [Group G] [AddCommGroup A] [Module K A] [FiniteDimensional K A]
  [UniformSpace A]

private lemma countable_of_fg [Group.FG G] : Countable G := by
  obtain ⟨S, hSfin, φ, hφ⟩ := Group.fg_iff_exists_freeGroup_hom_surjective.mp ‹Group.FG G›
  have : Finite S := hSfin
  have : Countable (FreeGroup S) :=
    Function.Surjective.countable (f := FreeGroup.mk) Quot.exists_rep
  exact hφ.countable

/-- For any linear CA `τ : L → L` over a finite-dimensional discrete alphabet `A`, `Ω(τ)` viewed
in `G → A` is a subshift (`IsClosed` and shift-invariant). -/
theorem isSubshift_limitSet [DiscreteTopology A] (L : LinearSubshift K G A) {τ : L → L}
    (hτ : IsLinearCAOn L L τ) : IsSubshift (Subtype.val '' Dynamics.limitSet τ) :=
  (limitSetLinearSubshift L τ hτ).isSubshift

/-- For any linear CA `τ : L → L` over a finite-dimensional alphabet with discrete uniformity, the
full recurrence hierarchy `Per(τ) ⊆ Rec(τ) ⊆ NW(τ) ⊆ CR(τ) ⊆ Ω(τ)` holds. -/
theorem recurrence_hierarchy_subset_limitSet_of_isLinearCAOn [DiscreteUniformity A]
    {L : LinearSubshift K G A} {τ : L → L} (hτ : IsLinearCAOn L L τ) :
    Function.periodicPts τ ⊆ Dynamics.recurrentSet τ ∧
      Dynamics.recurrentSet τ ⊆ Dynamics.nonwanderingSet τ ∧
      Dynamics.nonwanderingSet τ ⊆ Dynamics.chainRecurrentSet τ ∧
      Dynamics.chainRecurrentSet τ ⊆ Dynamics.limitSet τ :=
  Dynamics.recurrence_hierarchy_subset_limitSet hτ.uniformContinuous
    (isClosed_range_iterate_of_isLinearCAOn hτ)

/-- Over a finitely generated group `G`, if `Ω(τ)` is an SFT then `τ` is stable. -/
theorem isStable_of_isSFT_limitSet_of_fg [Group.FG G] [DiscreteTopology A]
    (L : LinearSubshift K G A) {τ : L → L} (hτ : IsLinearCAOn L L τ)
    (hsft : IsSFT (Subtype.val '' Dynamics.limitSet τ)) : Dynamics.IsStable τ := by
  have : Countable G := countable_of_fg
  obtain ⟨n₀, hn₀⟩ := (isSFT_iff_dcc_of_countable (limitSetLinearSubshift L τ hτ)).mp hsft
    (iterateRangeLinearSubshift L τ hτ) (iterateRangeLinearSubshift_antitone L τ hτ)
    (limitSetLinearSubshift_eq_iInf L τ hτ).symm
  refine (Dynamics.isStable_iff).mpr ⟨n₀ + 1, Nat.le_add_left 1 n₀, ?_⟩
  have heq : (iterateRangeLinearSubshift L τ hτ (n₀ + 2) : Set (G → A)) =
      (iterateRangeLinearSubshift L τ hτ (n₀ + 1) : Set (G → A)) := by
    rw [hn₀ (n₀ + 2) (by omega), hn₀ (n₀ + 1) (by omega)]
  rw [coe_iterateRangeLinearSubshift, coe_iterateRangeLinearSubshift] at heq
  exact Set.image_injective.mpr Subtype.val_injective heq

/-- Over a finitely generated group `G`, if `Ω(τ)` is finite-dimensional then `τ` is stable. -/
theorem isStable_of_finiteDimensional_limitSet_of_fg [Group.FG G] [DiscreteTopology A]
    (L : LinearSubshift K G A) {τ : L → L} (hτ : IsLinearCAOn L L τ)
    [FiniteDimensional K (limitSetLinearSubshift L τ hτ)] : Dynamics.IsStable τ :=
  isStable_of_isSFT_limitSet_of_fg L hτ
    (isSFT_of_fg_of_finiteDimensional (limitSetLinearSubshift L τ hτ))

/-- Limit-set properties for linear CAs over finitely generated groups:
`Ω(τ)` is a linear subshift of `G → A`, `τ(Ω(τ)) = Ω(τ)`,
`Per(τ) ⊆ Rec(τ) ⊆ NW(τ) ⊆ CR(τ) ⊆ Ω(τ)`, SFT `Ω(τ)` implies stability of `τ`, and
finite-dimensional `Ω(τ)` implies stability of `τ`. -/
theorem limitSet_properties_of_fg [Group.FG G] [DiscreteUniformity A]
    (L : LinearSubshift K G A) {τ : L → L} (hτ : IsLinearCAOn L L τ) :
    (∃ L' : LinearSubshift K G A, (L' : Set (G → A)) = Subtype.val '' Dynamics.limitSet τ) ∧
      τ '' Dynamics.limitSet τ = Dynamics.limitSet τ ∧
      (Function.periodicPts τ ⊆ Dynamics.recurrentSet τ ∧
        Dynamics.recurrentSet τ ⊆ Dynamics.nonwanderingSet τ ∧
        Dynamics.nonwanderingSet τ ⊆ Dynamics.chainRecurrentSet τ ∧
        Dynamics.chainRecurrentSet τ ⊆ Dynamics.limitSet τ) ∧
      (IsSFT (Subtype.val '' Dynamics.limitSet τ) → Dynamics.IsStable τ) ∧
      (FiniteDimensional K (limitSetLinearSubshift L τ hτ) → Dynamics.IsStable τ) :=
  ⟨⟨limitSetLinearSubshift L τ hτ, rfl⟩, image_limitSet_eq_of_isLinearCAOn hτ,
    recurrence_hierarchy_subset_limitSet_of_isLinearCAOn hτ,
    isStable_of_isSFT_limitSet_of_fg L hτ,
    fun _ ↦ isStable_of_finiteDimensional_limitSet_of_fg L hτ⟩

/-- Over an arbitrary group `G` and a linear-sofic subshift `L`, if `Ω(τ)` is an SFT then `τ`
is stable. -/
theorem isStable_of_isSFT_limitSet_of_isLinearSofic [DiscreteTopology A]
    (L : LinearSubshift K G A) (hsofic : IsLinearSofic L) {τ : L → L}
    (hτ : IsLinearCAOn L L τ) (hsft : IsSFT (Subtype.val '' Dynamics.limitSet τ)) :
    Dynamics.IsStable τ := by
  classical
  rcases isLinearSofic_iff_exists_hasLinearSoficMemorySet.mp hsofic with ⟨ML, hML⟩
  rcases isLinearCAOn_iff_exists_hasLinearCAMemorySetOn.mp hτ with ⟨Mτ, hMτ⟩
  rcases hsft with ⟨D, P, hDP⟩
  let H : Subgroup G := Subgroup.closure ((ML ∪ Mτ ∪ D : Finset G) : Set G)
  have hMLH : (ML : Set G) ⊆ (H : Set G) :=
    (Finset.coe_subset.mpr (Finset.subset_union_left.trans Finset.subset_union_left)).trans
      Subgroup.subset_closure
  have hMτH : (Mτ : Set G) ⊆ (H : Set G) :=
    (Finset.coe_subset.mpr (Finset.subset_union_right.trans Finset.subset_union_left)).trans
      Subgroup.subset_closure
  have hDH : (D : Set G) ⊆ (H : Set G) :=
    (Finset.coe_subset.mpr Finset.subset_union_right).trans Subgroup.subset_closure
  let LH := restrictSubshift L H hML hMLH
  let τH := restrictCA L τ H hML hMLH hMτ hMτH
  have hτH : IsLinearCAOn LH LH τH := isLinearCAOn_restrictCA hML hMLH hMτ hMτH
  let DH : Finset H := finsetPreimageSubgroup H D hDH
  let PH : Set (↥(DH : Set H) → A) :=
    {p | (fun d : ↥(D : Set G) ↦ p ⟨⟨d.1, hDH d.2⟩, mem_finsetPreimageSubgroup.mpr d.2⟩) ∈ P}
  have hsftH : IsSFT (Subtype.val '' Dynamics.limitSet τH) := by
    refine ⟨DH, PH, Set.ext fun y ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨y', hy', rfl⟩ h
      let e := linearSubshiftEquivPiRestrict L H hML hMLH
      let x : L := e.symm (fun _ : G ⧸ H ↦ y')
      have hx_lim : x ∈ Dynamics.limitSet τ :=
        (mem_limitSet_iff_forall_coset hML hMLH hMτ hMτH x).mpr fun c ↦ by simpa [x, e] using hy'
      have hx_sft : x.1 ∈ sftSet (D : Set G) P := hDP ▸ ⟨x, hx_lim, rfl⟩
      have hxh := hx_sft h.1
      change (fun d : ↥(D : Set G) ↦ ((DH : Set H).domRestrict (shiftAct h⁻¹ y'.1))
        ⟨⟨d.1, hDH d.2⟩, mem_finsetPreimageSubgroup.mpr d.2⟩) ∈ P
      convert hxh using 1
      ext ⟨d, hd⟩
      have hxval : x.1 (h.1 * d) = y'.1 (h * ⟨d, hDH hd⟩) := by
        simp only [x, e, linearSubshiftEquivPiRestrict_symm_apply]
        change y'.1 (cosetSubgroupPart H ((h * ⟨d, hDH hd⟩ : H) : G)) = y'.1 (h * ⟨d, hDH hd⟩)
        rw [cosetSubgroupPart_coe]
      simpa [Set.domRestrict_apply, shiftAct_apply] using hxval.symm
    · intro hy
      let x : G → A := (configEquivCosetPiSubgroupEquiv H).symm (fun _ : G ⧸ H ↦ y)
      have hx_sft : x ∈ sftSet (D : Set G) P := fun g ↦ by
        have hyh : (fun d : ↥(D : Set G) ↦ y (cosetSubgroupPart H g * ⟨d.1, hDH d.2⟩)) ∈ P := by
          simpa only [PH, Set.mem_ofPred_eq, domRestrict_shiftAct_inv_apply] using
            hy (cosetSubgroupPart H g)
        convert hyh using 1; ext ⟨d, hd⟩
        simp only [domRestrict_shiftAct_inv_apply, x, configEquivCosetPiSubgroupEquiv_symm_apply]
        have hmul : g * d = cosetRep H (g : G ⧸ H) * (cosetSubgroupPart H g * ⟨d, hDH hd⟩).1 := by
          rw [Subgroup.coe_mul, ← mul_assoc, cosetRep_mul_cosetSubgroupPart]
        rw [hmul, cosetSubgroupPart_cosetRep_mul]
      have hx_img : x ∈ Subtype.val '' Dynamics.limitSet τ := hDP.symm ▸ hx_sft
      rcases hx_img with ⟨x', hx'_lim, hx'_eq⟩
      refine ⟨linearSubshiftEquivPiRestrict L H hML hMLH x' ((1 : G) : G ⧸ H),
        (mem_limitSet_iff_forall_coset hML hMLH hMτ hMτH x').mp hx'_lim ((1 : G) : G ⧸ H),
        funext fun h ↦ ?_⟩
      change x'.1 (cosetRep H ((1 : G) : G ⧸ H) * h.1) = y h
      rw [cosetRep_one, one_mul, hx'_eq]; simp [x]
  exact (isStable_iff_restrictCA hML hMLH hMτ hMτH).mpr
    (isStable_of_isSFT_limitSet_of_fg LH hτH hsftH)

/-- Over an arbitrary group `G` and a linear-sofic subshift `L`, if `Ω(τ)` is finite-dimensional
then `τ` is stable. -/
theorem isStable_of_finiteDimensional_limitSet_of_isLinearSofic [DiscreteTopology A]
    (L : LinearSubshift K G A) (hsofic : IsLinearSofic L) {τ : L → L}
    (hτ : IsLinearCAOn L L τ) [FiniteDimensional K (limitSetLinearSubshift L τ hτ)] :
    Dynamics.IsStable τ := by
  classical
  rcases isLinearSofic_iff_exists_hasLinearSoficMemorySet.mp hsofic with ⟨ML, hML⟩
  rcases isLinearCAOn_iff_exists_hasLinearCAMemorySetOn.mp hτ with ⟨Mτ, hMτ⟩
  let H : Subgroup G := Subgroup.closure ((ML ∪ Mτ : Finset G) : Set G)
  have hMLH : (ML : Set G) ⊆ (H : Set G) :=
    (Finset.coe_subset.mpr Finset.subset_union_left).trans Subgroup.subset_closure
  have hMτH : (Mτ : Set G) ⊆ (H : Set G) :=
    (Finset.coe_subset.mpr Finset.subset_union_right).trans Subgroup.subset_closure
  have _ : FiniteDimensional K (limitSetSubmodule hτ) :=
    (finiteDimensional_limitSetLinearSubshift_iff L τ hτ).mp inferInstance
  have _ : FiniteDimensional K (limitSetSubmodule (isLinearCAOn_restrictCA hML hMLH hMτ hMτH)) :=
    finiteDimensional_limitSet_restrictCA_of_finiteDimensional hML hMLH hMτ hMτH
  have _ : FiniteDimensional K
      (limitSetLinearSubshift (restrictSubshift L H hML hMLH)
        (restrictCA L τ H hML hMLH hMτ hMτH) (isLinearCAOn_restrictCA hML hMLH hMτ hMτH)) :=
    (finiteDimensional_limitSetLinearSubshift_iff _ _ _).mpr inferInstance
  exact (isStable_iff_restrictCA hML hMLH hMτ hMτH).mpr
    (isStable_of_finiteDimensional_limitSet_of_fg _ _)

/-- Limit-set properties for linear CAs on linear-sofic subshifts over arbitrary groups:
`Ω(τ)` is a linear subshift of `G → A`, `τ(Ω(τ)) = Ω(τ)`,
`Per(τ) ⊆ Rec(τ) ⊆ NW(τ) ⊆ CR(τ) ⊆ Ω(τ)`, SFT `Ω(τ)` implies stability of `τ`, and
finite-dimensional `Ω(τ)` implies stability of `τ`. -/
theorem limitSet_properties_of_isLinearSofic [DiscreteUniformity A]
    (L : LinearSubshift K G A) (hsofic : IsLinearSofic L) {τ : L → L}
    (hτ : IsLinearCAOn L L τ) :
    (∃ L' : LinearSubshift K G A, (L' : Set (G → A)) = Subtype.val '' Dynamics.limitSet τ) ∧
      τ '' Dynamics.limitSet τ = Dynamics.limitSet τ ∧
      (Function.periodicPts τ ⊆ Dynamics.recurrentSet τ ∧
        Dynamics.recurrentSet τ ⊆ Dynamics.nonwanderingSet τ ∧
        Dynamics.nonwanderingSet τ ⊆ Dynamics.chainRecurrentSet τ ∧
        Dynamics.chainRecurrentSet τ ⊆ Dynamics.limitSet τ) ∧
      (IsSFT (Subtype.val '' Dynamics.limitSet τ) → Dynamics.IsStable τ) ∧
      (FiniteDimensional K (limitSetLinearSubshift L τ hτ) → Dynamics.IsStable τ) :=
  ⟨⟨limitSetLinearSubshift L τ hτ, rfl⟩, image_limitSet_eq_of_isLinearCAOn hτ,
    recurrence_hierarchy_subset_limitSet_of_isLinearCAOn hτ,
    isStable_of_isSFT_limitSet_of_isLinearSofic L hsofic hτ,
    fun _ ↦ isStable_of_finiteDimensional_limitSet_of_isLinearSofic L hsofic hτ⟩

end LimitSetTheorems

/-! ### Nilpotency characterizations for linear cellular automata -/

section NilpotencyCharacterizations
variable {K G A : Type*} [Field K] [Group G] [AddCommGroup A] [Module K A] [UniformSpace A]

private lemma limitSet_eq_singleton_zero_of_isNilpotentMap {L : LinearSubshift K G A}
    {τ : L → L} (hτ : IsLinearCAOn L L τ) (hnil : Dynamics.IsNilpotentMap τ) :
    Dynamics.limitSet τ = {0} := by
  obtain ⟨x₀, hx₀⟩ := hnil.limitSet_eq_singleton
  have h0 : (0 : L) ∈ Dynamics.limitSet τ := (limitSetSubmodule hτ).zero_mem
  rw [hx₀, Set.mem_singleton_iff] at h0; rwa [← h0] at hx₀

private lemma isSFT_limitSet_of_eq_singleton_zero [T1Space A] {L : LinearSubshift K G A}
    {τ : L → L} (hlim : Dynamics.limitSet τ = {0}) :
    IsSFT (Subtype.val '' Dynamics.limitSet τ) := by
  have himg : Subtype.val '' Dynamics.limitSet τ = ((⊥ : LinearSubshift K G A) : Set (G → A)) := by
    rw [hlim, Set.image_singleton]; ext x
    rw [Set.mem_singleton_iff, SetLike.mem_coe, LinearSubshift.mem_bot]
    rfl
  rw [himg]; exact isSFT_bot

private lemma isNilpotentMap_of_isStable_of_limitSet_eq_singleton_zero {L : LinearSubshift K G A}
    {τ : L → L} (hstab : Dynamics.IsStable τ) (hlim : Dynamics.limitSet τ = {0}) :
    Dynamics.IsNilpotentMap τ := by
  obtain ⟨n₀, hn₀, hrange⟩ := hstab.range_eq_limitSet
  refine ⟨0, n₀, hn₀, fun x ↦ ?_⟩
  have hx : τ^[n₀] x ∈ Dynamics.limitSet τ := hrange ▸ ⟨x, rfl⟩
  rwa [hlim, Set.mem_singleton_iff] at hx

/-- For arbitrary groups and linear-sofic subshifts over a finite-dimensional discrete alphabet,
`τ` is nilpotent if and only if `Ω(τ) = {0}`. -/
theorem isNilpotentMap_iff_limitSet_eq_singleton_zero_of_isLinearSofic
    [FiniteDimensional K A] [DiscreteTopology A] (L : LinearSubshift K G A)
    (hsofic : IsLinearSofic L) {τ : L → L} (hτ : IsLinearCAOn L L τ) :
    Dynamics.IsNilpotentMap τ ↔ Dynamics.limitSet τ = {0} :=
  ⟨limitSet_eq_singleton_zero_of_isNilpotentMap hτ, fun hlim ↦
    isNilpotentMap_of_isStable_of_limitSet_eq_singleton_zero
      (isStable_of_isSFT_limitSet_of_isLinearSofic L hsofic hτ
        (isSFT_limitSet_of_eq_singleton_zero hlim)) hlim⟩

private lemma tfae_five_of_cycle {P₁ P₂ P₃ P₄ P₅ : Prop}
    (h₁₂ : P₁ ↔ P₂) (h₁₃ : P₁ → P₃) (h₃₄ : P₃ → P₄) (h₄₅ : P₄ → P₅) (h₅₁ : P₅ → P₁) :
    [P₁, P₂, P₃, P₄, P₅].TFAE := by
  intro x hx y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl <;> tauto

private lemma exists_finiteDimensional_iterateRange_of_isNilpotentMap
    [FiniteDimensional K A] [DiscreteTopology A] {L : LinearSubshift K G A} {τ : L → L}
    (hτ : IsLinearCAOn L L τ) (hnil : Dynamics.IsNilpotentMap τ) :
    ∃ n₀ : ℕ, FiniteDimensional K (iterateRangeLinearSubshift L τ hτ n₀) := by
  obtain ⟨n₀, _, hzero⟩ :=
    (Dynamics.isNilpotentMap_iff_exists_iterate_eq_zero hτ.toLinearMap).mp hnil
  have : Subsingleton (iterateRangeLinearSubshift L τ hτ n₀) := by
    refine ⟨fun a b ↦ Subtype.ext ?_⟩
    rcases (mem_iterateRangeLinearSubshift L τ hτ n₀).mp a.2 with ⟨x, hxa⟩
    rcases (mem_iterateRangeLinearSubshift L τ hτ n₀).mp b.2 with ⟨y, hyb⟩
    have hx0 : τ^[n₀] x = 0 := congr_fun hzero x; have hy0 : τ^[n₀] y = 0 := congr_fun hzero y
    rw [← hxa, ← hyb, hx0, hy0]
  exact ⟨n₀, inferInstance⟩
private lemma finiteDimensional_limitSet_of_exists_iterateRange
    [FiniteDimensional K A] [DiscreteTopology A] {L : LinearSubshift K G A} {τ : L → L}
    (hτ : IsLinearCAOn L L τ)
    (h : ∃ n₀ : ℕ, FiniteDimensional K (iterateRangeLinearSubshift L τ hτ n₀)) :
    FiniteDimensional K (limitSetLinearSubshift L τ hτ) := by
  rcases h with ⟨n₀, _⟩
  let incl : limitSetLinearSubshift L τ hτ →ₗ[K] iterateRangeLinearSubshift L τ hτ n₀ :=
    { toFun := fun x ↦ ⟨x.1, limitSetLinearSubshift_le_iterateRange L τ hτ n₀ x.2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact FiniteDimensional.of_injective incl fun _ _ h ↦
    Subtype.ext (congrArg (Subtype.val : iterateRangeLinearSubshift L τ hτ n₀ → G → A) h)
private lemma isTopologicallyTransitive_of_continuous_surjective_equivariant
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]
    (htrans : MulAction.IsTopologicallyTransitive G X) (f : X → Y) (hfcont : Continuous f)
    (hfsurj : Function.Surjective f) (hfequiv : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    MulAction.IsTopologicallyTransitive G Y := by
  rw [MulAction.isTopologicallyTransitive_iff_inter_smul] at htrans ⊢
  intro U V hUo ⟨u, hu⟩ hVo ⟨v, hv⟩
  rcases hfsurj u with ⟨u', rfl⟩; rcases hfsurj v with ⟨v', rfl⟩
  rcases htrans (f ⁻¹' U) (f ⁻¹' V) (hUo.preimage hfcont) ⟨u', hu⟩
    (hVo.preimage hfcont) ⟨v', hv⟩ with ⟨g, x, hxu, ⟨y, hyv, rfl⟩⟩
  refine ⟨g, f (g • y), hxu, ⟨f y, hyv, (hfequiv g y).symm⟩⟩

private lemma isNilpotentMap_of_isPointwiseNilpotent_of_fg_of_isTopologicallyMixing
    [Group.FG G] [Infinite G] [DiscreteUniformity A]
    (L : LinearSubshift K G A) (hmix : MulAction.IsTopologicallyMixing G L)
    {τ : L → L} (hτ : IsLinearCAOn L L τ) (hpn : Dynamics.IsPointwiseNilpotent τ) :
    Dynamics.IsNilpotentMap τ := by
  have hpn0 : ∀ x : L, ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, τ^[n] x = 0 :=
    (Dynamics.isPointwiseNilpotent_iff_zero hτ.toLinearMap).mp hpn
  have _ : Nonempty L := ⟨0⟩
  have _ : Countable G := countable_of_fg
  have _ : TopologicalSpace.IsCompletelyMetrizableSpace (G → A) :=
    TopologicalSpace.IsCompletelyMetrizableSpace.pi_countable
  have _ : TopologicalSpace.IsCompletelyMetrizableSpace L := L.isClosed.isCompletelyMetrizableSpace
  have _ : BaireSpace L := BaireSpace.of_completelyPseudoMetrizable
  let X : ℕ → Set L := fun n ↦ {x : L | τ^[n + 1] x = 0}
  have hXcl : ∀ n : ℕ, IsClosed (X n) := fun n ↦
    isClosed_singleton.preimage (hτ.iterate (n + 1)).continuous
  have hXcov : (⋃ n : ℕ, X n) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨n₀, hn₀, hzero⟩ := hpn0 x; refine ⟨n₀ - 1, ?_⟩
    change τ^[n₀ - 1 + 1] x = 0; rw [Nat.sub_add_cancel hn₀]; exact hzero n₀ le_rfl
  obtain ⟨n₀, hn₀_int⟩ := nonempty_interior_of_iUnion_of_closed hXcl hXcov
  have hXinv : ∀ g : G, g • X n₀ ⊆ X n₀ := by
    rintro g _ ⟨x, hx, rfl⟩; change τ^[n₀ + 1] (g • x) = 0
    have hzero : τ^[n₀ + 1] x = 0 := hx
    rw [(hτ.iterate (n₀ + 1)).shift_equivariant g x, hzero]
    exact Subtype.ext (by rw [LinearSubshift.coe_smul_group]; exact shiftAct_zero g)
  have hXuniv : X n₀ = Set.univ :=
    MulAction.eq_univ_of_isClosed_isInvariant_nonempty_interior
      hmix.isTopologicallyTransitive (hXcl n₀) hXinv hn₀_int
  refine ⟨0, n₀ + 1, Nat.succ_pos n₀, fun x ↦ ?_⟩
  exact show x ∈ X n₀ by rw [hXuniv]; trivial

/-- Characterization of nilpotency for linear CAs on topologically mixing linear subshifts over
finitely generated infinite groups (with no SFT or linear-sofic assumption on `L`): nilpotency,
pointwise nilpotency, finite-dimensionality of an iterated image, finite-dimensionality of `Ω(τ)`,
and `Ω(τ) = {0}` are all equivalent. -/
theorem tfae_isNilpotentMap_of_fg_of_isTopologicallyMixing
    [Group.FG G] [Infinite G] [FiniteDimensional K A] [DiscreteUniformity A]
    (L : LinearSubshift K G A) (hmix : MulAction.IsTopologicallyMixing G L)
    {τ : L → L} (hτ : IsLinearCAOn L L τ) :
    List.TFAE
      [Dynamics.IsNilpotentMap τ,
        Dynamics.IsPointwiseNilpotent τ,
        ∃ n₀ : ℕ, FiniteDimensional K (iterateRangeLinearSubshift L τ hτ n₀),
        FiniteDimensional K (limitSetLinearSubshift L τ hτ),
        Dynamics.limitSet τ = {0}] := by
  refine tfae_five_of_cycle
    ⟨fun h ↦ h.isPointwiseNilpotent,
      isNilpotentMap_of_isPointwiseNilpotent_of_fg_of_isTopologicallyMixing L hmix hτ⟩
    (exists_finiteDimensional_iterateRange_of_isNilpotentMap hτ)
    (finiteDimensional_limitSet_of_exists_iterateRange hτ) ?_ ?_
  · intro _
    obtain ⟨n₀, _, hrange⟩ := (isStable_of_finiteDimensional_limitSet_of_fg L hτ).range_eq_limitSet
    let f : L → limitSetLinearSubshift L τ hτ := fun x ↦
      ⟨(τ^[n₀] x).1, (mem_limitSetLinearSubshift L τ hτ).mpr ⟨τ^[n₀] x, hrange ▸ ⟨x, rfl⟩, rfl⟩⟩
    have hf_cont : Continuous f :=
      (continuous_subtype_val.comp (hτ.iterate n₀).continuous).subtype_mk _
    have hf_surj : Function.Surjective f := fun y ↦ by
      rcases (mem_limitSetLinearSubshift L τ hτ).mp y.2 with ⟨z, hz, hzy⟩
      rw [← hrange] at hz; rcases hz with ⟨x, rfl⟩; exact ⟨x, Subtype.ext hzy⟩
    have hf_equiv : ∀ (g : G) (x : L), f (g • x) = g • f x := fun g x ↦ by
      apply Subtype.ext
      change (τ^[n₀] (g • x) : G → A) = shiftAct g (τ^[n₀] x).1
      rw [(hτ.iterate n₀).shift_equivariant g x]; rfl
    have htrans_lim : MulAction.IsTopologicallyTransitive G (limitSetLinearSubshift L τ hτ) :=
      isTopologicallyTransitive_of_continuous_surjective_equivariant
        hmix.isTopologicallyTransitive f hf_cont hf_surj hf_equiv
    have hbot : limitSetLinearSubshift L τ hτ = ⊥ :=
      eq_bot_of_isTopologicallyTransitive_of_finiteDimensional
        (limitSetLinearSubshift L τ hτ) htrans_lim
    ext x; rw [Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ (limitSetSubmodule hτ).zero_mem⟩
    have hxbot : x.1 ∈ (⊥ : LinearSubshift K G A) := by
      rw [← hbot]; exact (mem_limitSetLinearSubshift L τ hτ).mpr ⟨x, hx, rfl⟩
    exact Subtype.ext (LinearSubshift.mem_bot.mp hxbot)
  · intro hlim
    exact isNilpotentMap_of_isStable_of_limitSet_eq_singleton_zero
      (isStable_of_isSFT_limitSet_of_fg L hτ (isSFT_limitSet_of_eq_singleton_zero hlim)) hlim

private lemma isNilpotentMap_of_isPointwiseNilpotent_linear
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {f : V →ₗ[K] V} (hf : Dynamics.IsPointwiseNilpotent f) : Dynamics.IsNilpotentMap f := by
  have hpow : ∀ (k : ℕ) (v : V), (f ^ k) v = f^[k] v := fun k v ↦ by
    induction k generalizing v with
    | zero => rfl
    | succ k ih => rw [pow_succ]; change (f ^ k) (f v) = _; rw [ih, Function.iterate_succ_apply]
  have hf0 : ∀ v : V, ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, f^[n] v = 0 :=
    (Dynamics.isPointwiseNilpotent_iff_zero f).mp hf
  let b := Module.finBasis K V
  choose n hn_pos hn_zero using fun i ↦ hf0 (b i)
  let N : ℕ := 1 + Finset.univ.sup n
  have hpowN : f ^ N = 0 := b.ext fun i ↦ by
    rw [hpow N (b i), LinearMap.zero_apply]
    exact hn_zero i N (Nat.le_trans (Finset.le_sup (Finset.mem_univ i)) (Nat.le_add_left _ 1))
  refine ⟨0, N, Nat.le_add_right 1 _, fun v ↦ ?_⟩
  rw [← hpow N v, hpowN, LinearMap.zero_apply]

/-- Characterization of nilpotency for linear CAs on topologically mixing linear-sofic subshifts
over arbitrary infinite groups: nilpotency, pointwise nilpotency, finite-dimensionality of an
iterated image, finite-dimensionality of `Ω(τ)`, and `Ω(τ) = {0}` are all equivalent. -/
theorem tfae_isNilpotentMap_of_isLinearSofic_of_isTopologicallyMixing
    [Infinite G] [FiniteDimensional K A] [DiscreteUniformity A]
    (L : LinearSubshift K G A) (hsofic : IsLinearSofic L)
    (hmix : MulAction.IsTopologicallyMixing G L) {τ : L → L} (hτ : IsLinearCAOn L L τ) :
    List.TFAE
      [Dynamics.IsNilpotentMap τ,
        Dynamics.IsPointwiseNilpotent τ,
        ∃ n₀ : ℕ, FiniteDimensional K (iterateRangeLinearSubshift L τ hτ n₀),
        FiniteDimensional K (limitSetLinearSubshift L τ hτ),
        Dynamics.limitSet τ = {0}] := by
  classical
  by_cases hfg : Group.FG G
  · exact tfae_isNilpotentMap_of_fg_of_isTopologicallyMixing L hmix hτ
  · rcases isLinearSofic_iff_exists_hasLinearSoficMemorySet.mp hsofic with ⟨ML, hML⟩
    rcases isLinearCAOn_iff_exists_hasLinearCAMemorySetOn.mp hτ with ⟨Mτ, hMτ⟩
    let H : Subgroup G := Subgroup.closure ((ML ∪ Mτ : Finset G) : Set G)
    have hMLH : (ML : Set G) ⊆ (H : Set G) :=
      (Finset.coe_subset.mpr Finset.subset_union_left).trans Subgroup.subset_closure
    have hMτH : (Mτ : Set G) ⊆ (H : Set G) :=
      (Finset.coe_subset.mpr Finset.subset_union_right).trans Subgroup.subset_closure
    let LH := restrictSubshift L H hML hMLH
    let τH := restrictCA L τ H hML hMLH hMτ hMτH
    have hτH : IsLinearCAOn LH LH τH := isLinearCAOn_restrictCA hML hMLH hMτ hMτH
    have _ : Infinite (G ⧸ H) := by
      rw [← not_finite_iff_infinite]; intro hfin
      have _ : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
      exact hfg ((Group.fg_iff_fg_of_finiteIndex H).mpr inferInstance)
    refine tfae_five_of_cycle ?_
      (exists_finiteDimensional_iterateRange_of_isNilpotentMap hτ)
      (finiteDimensional_limitSet_of_exists_iterateRange hτ) ?_ ?_
    · refine ⟨fun h ↦ h.isPointwiseNilpotent, fun hpn ↦ ?_⟩
      have hpnH : Dynamics.IsPointwiseNilpotent τH :=
        isPointwiseNilpotent_restrictCA_of_isPointwiseNilpotent hML hMLH hMτ hMτH hpn
      have hnilH : Dynamics.IsNilpotentMap τH := by
        by_cases hfinH : Finite H
        · have _ : FiniteDimensional K (H → A) := FiniteDimensional.finiteDimensional_pi' K _
          have _ : FiniteDimensional K LH :=
            FiniteDimensional.of_injective LH.toSubmodule.subtype Subtype.val_injective
          exact isNilpotentMap_of_isPointwiseNilpotent_linear (f := hτH.toLinearMap) hpnH
        · have _ : Infinite H := not_finite_iff_infinite.mp hfinH
          have hmixH : MulAction.IsTopologicallyMixing H LH :=
            isTopologicallyMixing_restrictSubshift hML hMLH hmix
          exact ((tfae_isNilpotentMap_of_fg_of_isTopologicallyMixing LH hmixH hτH).out 2 1).mp hpnH
      exact (isNilpotentMap_iff_restrictCA hML hMLH hMτ hMτH).mpr hnilH
    · intro _
      have _ : FiniteDimensional K (limitSetSubmodule hτ) :=
        (finiteDimensional_limitSetLinearSubshift_iff L τ hτ).mp inferInstance
      exact (limitSet_eq_singleton_zero_of_infinite_index hML hMLH hMτ hMτH).2
    · exact (isNilpotentMap_iff_limitSet_eq_singleton_zero_of_isLinearSofic L hsofic hτ).mpr

end NilpotencyCharacterizations

/-! ### Topological mixing of the full shift and joint non-vacuity checks -/

section MixingTopAndSanity
variable {K G A : Type*} [Field K] [Group G] [AddCommGroup A] [Module K A] [UniformSpace A]

/-- The full shift `(⊤ : LinearSubshift K G A)` over any group `G` and uniform space `A` is
topologically mixing. -/
theorem isTopologicallyMixing_top :
    MulAction.IsTopologicallyMixing G (⊤ : LinearSubshift K G A) := by
  classical
  rw [MulAction.isTopologicallyMixing_iff]
  intro U V hUo ⟨u, hu⟩ hVo ⟨v, hv⟩
  obtain ⟨U₀, hU₀o, rfl⟩ := isOpen_induced_iff.mp hUo
  obtain ⟨V₀, hV₀o, rfl⟩ := isOpen_induced_iff.mp hVo
  have hUu : U₀ ∈ nhds u.1 := hU₀o.mem_nhds hu
  have hVv : V₀ ∈ nhds v.1 := hV₀o.mem_nhds hv
  rw [nhds_pi, Filter.mem_pi'] at hUu hVv
  rcases hUu with ⟨I, s, hs, hsU⟩; rcases hVv with ⟨J, t, ht, htV⟩
  refine ⟨I * J.image (·⁻¹), fun g hg ↦ ?_⟩
  let z : G → A := fun k ↦ if k ∈ I then u.1 k else v.1 (g⁻¹ * k)
  have hzU : ⟨z, LinearSubshift.mem_top z⟩ ∈
      (Subtype.val : (⊤ : LinearSubshift K G A) → G → A) ⁻¹' U₀ := by
    refine hsU fun i hi ↦ ?_
    have hi' : i ∈ I := hi
    change z i ∈ s i
    simp only [z, hi', ↓reduceIte]
    exact mem_of_mem_nhds (hs i)
  let y : G → A := shiftAct g⁻¹ z
  have hyV : ⟨y, LinearSubshift.mem_top y⟩ ∈
      (Subtype.val : (⊤ : LinearSubshift K G A) → G → A) ⁻¹' V₀ := by
    refine htV fun j hj ↦ ?_
    have hgj : g * j ∉ I := fun hmem ↦ hg <|
      Finset.mem_mul.mpr ⟨g * j, hmem, j⁻¹, Finset.mem_image_of_mem (·⁻¹) hj, by simp⟩
    have hyval : y j = v.1 j := by simp [y, z, hgj]
    change y j ∈ t j; rw [hyval]; exact mem_of_mem_nhds (ht j)
  refine ⟨⟨z, LinearSubshift.mem_top z⟩, hzU, ⟨⟨y, LinearSubshift.mem_top y⟩, hyV, Subtype.ext ?_⟩⟩
  change shiftAct g y = z; simp [y]

private lemma isSFT_top : IsSFT ((⊤ : LinearSubshift K G A) : Set (G → A)) :=
  ⟨({1} : Finset G), Set.univ, by ext x; simp [mem_sftSet]⟩

private lemma infinite_freeGroup_fin_two : Infinite (FreeGroup (Fin 2)) := by
  let φ : FreeGroup (Fin 2) →* Multiplicative ℤ :=
    FreeGroup.lift fun _ ↦ Multiplicative.ofAdd (1 : ℤ)
  refine Infinite.of_surjective φ fun n ↦
    ⟨(FreeGroup.of (0 : Fin 2)) ^ Multiplicative.toAdd n, ?_⟩
  rw [map_zpow, FreeGroup.lift_apply_of]; simp [← ofAdd_zsmul]

private lemma not_isNilpotentMap_id_top [Nontrivial A] :
    ¬ Dynamics.IsNilpotentMap (id : (⊤ : LinearSubshift K G A) → _) := by
  rintro ⟨x₀, n₀, _, hx₀⟩
  have h0 := hx₀ 0
  have h1 := hx₀ ⟨Function.const G (exists_ne (0 : A)).choose, LinearSubshift.mem_top _⟩
  have hne : (0 : (⊤ : LinearSubshift K G A)) ≠
      ⟨Function.const G (exists_ne (0 : A)).choose, LinearSubshift.mem_top _⟩ := fun h ↦
    (exists_ne (0 : A)).choose_spec (congr_fun (congr_arg Subtype.val h) 1).symm
  exact hne (by simpa using h0.trans h1.symm)

private lemma isLinearCAOn_zero (L₁ L₂ : LinearSubshift K G A) :
    IsLinearCAOn L₁ L₂ (fun _ ↦ 0) :=
  ⟨0, ⟨∅, 0, fun _ _ ↦ rfl⟩, fun _ ↦ rfl⟩

/-- Joint non-vacuity sanity check: the full shift over finitely generated `Multiplicative ℤ` and
`FreeGroup (Fin 2)` as well as non-finitely-generated `Multiplicative ℚ` satisfies all hypotheses of
`tfae_isNilpotentMap_of_fg_of_isTopologicallyMixing` (when finitely generated) and
`tfae_isNilpotentMap_of_isLinearSofic_of_isTopologicallyMixing`, and the zero and identity linear
CAs realize both the nilpotent and non-nilpotent regimes. -/
theorem nonvacuity_char_nilpotent_top :
    (let _ : UniformSpace ℚ := ⊥
      have _ : DiscreteUniformity ℚ := ⟨rfl⟩
      Group.FG (Multiplicative ℤ) ∧ Infinite (Multiplicative ℤ) ∧
        IsLinearSofic (⊤ : LinearSubshift ℚ (Multiplicative ℤ) ℚ) ∧
        MulAction.IsTopologicallyMixing (Multiplicative ℤ)
          (⊤ : LinearSubshift ℚ (Multiplicative ℤ) ℚ) ∧
        IsLinearCAOn (⊤ : LinearSubshift ℚ (Multiplicative ℤ) ℚ)
          (⊤ : LinearSubshift ℚ (Multiplicative ℤ) ℚ) (fun _ ↦ 0) ∧
        IsLinearCAOn (⊤ : LinearSubshift ℚ (Multiplicative ℤ) ℚ)
          (⊤ : LinearSubshift ℚ (Multiplicative ℤ) ℚ) id ∧
        Dynamics.IsNilpotentMap (fun _ : ↥(⊤ : LinearSubshift ℚ (Multiplicative ℤ) ℚ) ↦
          (0 : ↥(⊤ : LinearSubshift ℚ (Multiplicative ℤ) ℚ))) ∧
        ¬ Dynamics.IsNilpotentMap (id : (⊤ : LinearSubshift ℚ (Multiplicative ℤ) ℚ) → _)) ∧
    (let _ : UniformSpace ℚ := ⊥
      have _ : DiscreteUniformity ℚ := ⟨rfl⟩
      Group.FG (FreeGroup (Fin 2)) ∧ Infinite (FreeGroup (Fin 2)) ∧
        IsLinearSofic (⊤ : LinearSubshift ℚ (FreeGroup (Fin 2)) ℚ) ∧
        MulAction.IsTopologicallyMixing (FreeGroup (Fin 2))
          (⊤ : LinearSubshift ℚ (FreeGroup (Fin 2)) ℚ) ∧
        IsLinearCAOn (⊤ : LinearSubshift ℚ (FreeGroup (Fin 2)) ℚ)
          (⊤ : LinearSubshift ℚ (FreeGroup (Fin 2)) ℚ) (fun _ ↦ 0) ∧
        IsLinearCAOn (⊤ : LinearSubshift ℚ (FreeGroup (Fin 2)) ℚ)
          (⊤ : LinearSubshift ℚ (FreeGroup (Fin 2)) ℚ) id ∧
        Dynamics.IsNilpotentMap (fun _ : ↥(⊤ : LinearSubshift ℚ (FreeGroup (Fin 2)) ℚ) ↦
          (0 : ↥(⊤ : LinearSubshift ℚ (FreeGroup (Fin 2)) ℚ))) ∧
        ¬ Dynamics.IsNilpotentMap (id : (⊤ : LinearSubshift ℚ (FreeGroup (Fin 2)) ℚ) → _)) ∧
    (let _ : UniformSpace ℚ := ⊥
      have _ : DiscreteUniformity ℚ := ⟨rfl⟩
      ¬ Group.FG (Multiplicative ℚ) ∧ Infinite (Multiplicative ℚ) ∧
        IsLinearSofic (⊤ : LinearSubshift ℚ (Multiplicative ℚ) ℚ) ∧
        MulAction.IsTopologicallyMixing (Multiplicative ℚ)
          (⊤ : LinearSubshift ℚ (Multiplicative ℚ) ℚ) ∧
        IsLinearCAOn (⊤ : LinearSubshift ℚ (Multiplicative ℚ) ℚ)
          (⊤ : LinearSubshift ℚ (Multiplicative ℚ) ℚ) (fun _ ↦ 0) ∧
        IsLinearCAOn (⊤ : LinearSubshift ℚ (Multiplicative ℚ) ℚ)
          (⊤ : LinearSubshift ℚ (Multiplicative ℚ) ℚ) id ∧
        Dynamics.IsNilpotentMap (fun _ : ↥(⊤ : LinearSubshift ℚ (Multiplicative ℚ) ℚ) ↦
          (0 : ↥(⊤ : LinearSubshift ℚ (Multiplicative ℚ) ℚ))) ∧
        ¬ Dynamics.IsNilpotentMap (id : (⊤ : LinearSubshift ℚ (Multiplicative ℚ) ℚ) → _)) := by
  let _ : UniformSpace ℚ := ⊥
  have _ : DiscreteUniformity ℚ := ⟨rfl⟩
  have hFGZ : Group.FG (Multiplicative ℤ) := AddGroup.fg_iff_mul_fg.mp inferInstance
  have _ : Infinite (FreeGroup (Fin 2)) := infinite_freeGroup_fin_two
  have _ : Infinite (Multiplicative ℚ) := Infinite.of_injective Multiplicative.ofAdd
    (fun _ _ h ↦ Multiplicative.ofAdd.injective h)
  exact ⟨⟨hFGZ, inferInstance, isSFT_top.isLinearSofic, isTopologicallyMixing_top,
      isLinearCAOn_zero _ _, IsLinearCAOn.id _, ⟨0, 1, le_rfl, fun _ ↦ rfl⟩,
      not_isNilpotentMap_id_top⟩,
    ⟨inferInstance, inferInstance, isSFT_top.isLinearSofic, isTopologicallyMixing_top,
      isLinearCAOn_zero _ _, IsLinearCAOn.id _, ⟨0, 1, le_rfl, fun _ ↦ rfl⟩,
      not_isNilpotentMap_id_top⟩,
    ⟨Group.not_fg_multiplicative_rat, inferInstance, isSFT_top.isLinearSofic,
      isTopologicallyMixing_top, isLinearCAOn_zero _ _, IsLinearCAOn.id _,
      ⟨0, 1, le_rfl, fun _ ↦ rfl⟩, not_isNilpotentMap_id_top⟩⟩

end MixingTopAndSanity
end

end Papers.arxiv_2011_14191
