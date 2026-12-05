module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prasadini Mahapatra, Arpit Chandan Swain,
   Divya Singh, "Wavelet Sets and Generalized Scaling Sets on Vilenkin Group", arXiv:2008.06185,
   https://arxiv.org/abs/2008.06185. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2008_06185.WaveletSets
public import Papers.arxiv_2008_06185.RefinableMRA

/-!
# Generalized Scaling Sets on the Locally Compact Vilenkin Group $G$

This module formalizes Section 4 ("Generalized scaling sets", `main.tex:545-846`) of Mahapatra,
Swain, and Singh, *Wavelet Sets and Generalized Scaling Sets on Vilenkin Group*
(`arXiv:2008.06185v1`), under standard Lean axioms.

## Main declarations

- `mapI`, `mapI_eq_projU_dilate_of_mem_unitSubgroup`, `surjOn_mapI_unitSubgroup`,
  `not_injOn_mapI_unitSubgroup`, `iterate_mapI_eq_projU_dilate`: the map $I : U^* \to U^*$ and
  its iterated identity $I^j(\omega) = \rho(B^j \omega)$.
- `mapI_eq_mapI_iff_sub_eq_deltaElem`, `mapI_eq_mapI_iff`,
  `mapI_eq_mapI_iff_literal_of_notMem_or_mem`, `exists_counterexample_lemma4_1_unswapped`:
  Lemma 4.1 (sharp symmetric form, literal ordered form, and unswapped counterexample).
- `upsilonSeq`, `bijOn_mapI_of_compl_eq`, `bijOn_iterate_mapI_upsilonSeq`,
  `measurableSet_upsilonSeq`, `isTranslationCongruent_dilate_upsilonSeq`,
  `isTranslationCongruent_dilate_upsilonSeq_nhdSubgroup_one`: Theorem 4.2 and witness $U_1^*$.
- `IsGeneralizedScalingSet`, `isGeneralizedScalingSet_iff_exists_isWaveletSet`,
  `singleWaveletSet`, `isWaveletSet_singleWaveletSet`, `exampleScalingSet`,
  `isGeneralizedScalingSet_example`: Definition 4.3, Lemma 4.5, explicit single wavelet set for
  every $p \ge 2$, and Example 4.4.
- `periodizedIndicator`, `periodizedIndicator_dilate_neg_one_of_isGeneralizedScalingSet`,
  `isGeneralizedScalingSet_iff`, `isWaveletSet_diff_of_nhds_zero`,
  `isGeneralizedScalingSet_of_nhds_zero`: Remark, Theorem 4.6, and Theorem 4.7.
-/

public section

namespace Papers.arxiv_2008_06185

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal

/-! ### 1. The Map $I : U^* \to U^*$ and Its Iterates -/

private theorem mem_unitSubgroup_of_mem_nhdSubgroup {p : ℕ} {l : ℤ} (hl : 0 ≤ l)
    {x : LcVilenkinGroup p} (hx : x ∈ nhdSubgroup p l) : x ∈ unitSubgroup p := by
  rw [unitSubgroup_def]; exact nhdSubgroup_antitone p hl hx

/-- The map $I : U^* \to U^*$ defined by $I(\omega) = B\omega$ for $\omega \in U_1^*$ and
$I(\omega) = B(\omega \oplus 0.(p-\sigma))$ for $\omega \in U^* \setminus U_1^*$ where
$\sigma = \omega_1$. -/
noncomputable def mapI (p : ℕ) (ω : LcVilenkinGroup p) : LcVilenkinGroup p := by
  classical
  exact if ω ∈ nhdSubgroup p 1 then dilate p 1 ω else dilate p 1 (ω + deltaElem p (-ω 1))

theorem mapI_def (p : ℕ) (ω : LcVilenkinGroup p) [Decidable (ω ∈ nhdSubgroup p 1)] :
    mapI p ω =
      if ω ∈ nhdSubgroup p 1 then dilate p 1 ω else dilate p 1 (ω + deltaElem p (-ω 1)) := by
  unfold mapI
  split_ifs <;> rfl

@[simp]
theorem mapI_of_mem_nhdSubgroup_one {p : ℕ} {ω : LcVilenkinGroup p} (hω : ω ∈ nhdSubgroup p 1) :
    mapI p ω = dilate p 1 ω := by
  classical
  rw [mapI_def, ite_eq_left_iff.mpr fun h ↦ absurd hω h]

@[simp]
theorem mapI_of_notMem_nhdSubgroup_one {p : ℕ} {ω : LcVilenkinGroup p}
    (hω : ω ∉ nhdSubgroup p 1) :
    mapI p ω = dilate p 1 (ω + deltaElem p (-ω 1)) := by
  classical
  rw [mapI_def, ite_eq_right_iff.mpr fun h ↦ absurd h hω]

theorem mem_nhdSubgroup_one_iff_of_mem_unitSubgroup {p : ℕ} {ω : LcVilenkinGroup p}
    (hω : ω ∈ unitSubgroup p) :
    ω ∈ nhdSubgroup p 1 ↔ ω 1 = 0 := by
  rw [mem_nhdSubgroup_iff]
  refine ⟨fun h ↦ h 1 le_rfl, fun h1 j hj ↦ ?_⟩
  rcases lt_or_eq_of_le hj with hlt | rfl
  · exact mem_unitSubgroup_iff.mp hω j (by omega)
  · exact h1

theorem mapI_eq_dilate_add_deltaElem_of_mem_unitSubgroup {p : ℕ} {ω : LcVilenkinGroup p}
    (hω : ω ∈ unitSubgroup p) :
    mapI p ω = dilate p 1 (ω + deltaElem p (-ω 1)) := by
  by_cases h1 : ω ∈ nhdSubgroup p 1
  · rw [mapI_of_mem_nhdSubgroup_one h1,
      (mem_nhdSubgroup_one_iff_of_mem_unitSubgroup hω).mp h1, neg_zero, deltaElem_zero, add_zero]
  · exact mapI_of_notMem_nhdSubgroup_one h1

theorem mapI_eq_projU_dilate_of_mem_unitSubgroup {p : ℕ} {ω : LcVilenkinGroup p}
    (hω : ω ∈ unitSubgroup p) :
    mapI p ω = projU p (dilate p 1 ω) := by
  rw [mapI_eq_dilate_add_deltaElem_of_mem_unitSubgroup hω]
  ext j
  rw [dilate_apply, LcVilenkinGroup.add_apply, deltaElem_apply, projU_apply, dilate_apply]
  by_cases hj : j ≤ 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
    rcases lt_or_eq_of_le hj with hlt | rfl
    · rw [ite_eq_right_iff.mpr (by omega), add_zero]
      exact mem_unitSubgroup_iff.mp hω (j + 1) (by omega)
    · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, ite_eq_right_iff.mpr (by omega), add_zero]

theorem mapI_mem_unitSubgroup {p : ℕ} {ω : LcVilenkinGroup p} (hω : ω ∈ unitSubgroup p) :
    mapI p ω ∈ unitSubgroup p := by
  rw [mapI_eq_projU_dilate_of_mem_unitSubgroup hω]; exact projU_mem_unitSubgroup _

theorem measurable_mapI (p : ℕ) : Measurable (mapI p) := by
  classical
  have hdelta : Measurable (fun ω : LcVilenkinGroup p ↦ deltaElem p (-ω 1)) := by
    rw [measurable_iff_eval]; intro j
    by_cases hj : j = 1
    · subst hj
      have hfun : (fun ω : LcVilenkinGroup p ↦ deltaElem p (-ω 1) 1) = fun ω ↦ -ω 1 := by
        funext ω; simp
      rw [hfun]
      exact (Measurable.of_discrete (f := fun a : ZMod p ↦ -a)).comp (measurable_eval p 1)
    · have hfun : (fun ω : LcVilenkinGroup p ↦ deltaElem p (-ω 1) j) = fun _ ↦ 0 := by
        funext ω; simp [hj]
      rw [hfun]; exact measurable_const
  have hfun : mapI p = fun ω ↦
      if ω ∈ (nhdSubgroup p 1 : Set (LcVilenkinGroup p)) then dilate p 1 ω
      else dilate p 1 (ω + deltaElem p (-ω 1)) := funext fun ω ↦ mapI_def p ω
  rw [hfun]
  exact Measurable.ite (measurableSet_nhdSubgroup p 1) (measurable_dilate p 1)
    ((measurable_dilate p 1).comp (measurable_id.add hdelta))

theorem surjOn_mapI_unitSubgroup (p : ℕ) :
    Set.SurjOn (mapI p) (unitSubgroup p : Set (LcVilenkinGroup p))
      (unitSubgroup p : Set (LcVilenkinGroup p)) := by
  intro u hu
  have hmem1 : dilate p (-1) u ∈ nhdSubgroup p 1 := by
    rw [mem_nhdSubgroup_dilate_iff, show (1 : ℤ) + -1 = 0 by ring, ← unitSubgroup_def]
    exact hu
  exact ⟨dilate p (-1) u, mem_unitSubgroup_of_mem_nhdSubgroup (by omega) hmem1, by
    rw [mapI_of_mem_nhdSubgroup_one hmem1, dilate_apply_dilate_neg]⟩

theorem not_injOn_mapI_unitSubgroup {p : ℕ} (hp : 2 ≤ p) :
    ¬ Set.InjOn (mapI p) (unitSubgroup p : Set (LcVilenkinGroup p)) := by
  have : Fact (1 < p) := ⟨by omega⟩
  intro hinj
  have h0 : (0 : LcVilenkinGroup p) ∈ (unitSubgroup p : Set (LcVilenkinGroup p)) :=
    (unitSubgroup p).zero_mem
  have hd : deltaElem p 1 ∈ (unitSubgroup p : Set (LcVilenkinGroup p)) :=
    deltaElem_mem_unitSubgroup p 1
  have heq : mapI p 0 = mapI p (deltaElem p 1) := by
    rw [mapI_eq_projU_dilate_of_mem_unitSubgroup h0, mapI_eq_projU_dilate_of_mem_unitSubgroup hd,
      map_zero, map_zero]
    ext j
    rw [LcVilenkinGroup.zero_apply, projU_apply, dilate_apply, deltaElem_apply]
    by_cases hj : j ≤ 0
    · simp [hj]
    · simp [hj, show j + 1 ≠ 1 by omega]
  have h1 := congr_arg (fun x : LcVilenkinGroup p ↦ x 1) (hinj h0 hd heq)
  simp at h1

private theorem dilate_one_mem_discreteSubgroup {p : ℕ} {h : LcVilenkinGroup p}
    (hh : h ∈ discreteSubgroup p) :
    dilate p 1 h ∈ discreteSubgroup p := by
  rw [mem_discreteSubgroup_iff]; intro j hj
  rw [dilate_apply]; exact mem_discreteSubgroup_iff.mp hh (j + 1) (by omega)

theorem iterate_mapI_mem_unitSubgroup {p : ℕ} (j : ℕ) {ω : LcVilenkinGroup p}
    (hω : ω ∈ unitSubgroup p) :
    (mapI p)^[j] ω ∈ unitSubgroup p := by
  induction j with
  | zero => exact hω
  | succ j ih => rw [Function.iterate_succ_apply']; exact mapI_mem_unitSubgroup ih

theorem iterate_mapI_eq_projU_dilate {p : ℕ} (j : ℕ) {ω : LcVilenkinGroup p}
    (hω : ω ∈ unitSubgroup p) :
    (mapI p)^[j] ω = projU p (dilate p (j : ℤ) ω) := by
  induction j with
  | zero => simp [projU_eq_self_of_mem hω]
  | succ j ih =>
    rw [Function.iterate_succ_apply',
      mapI_eq_projU_dilate_of_mem_unitSubgroup (iterate_mapI_mem_unitSubgroup j hω), ih]
    have hdiff : dilate p 1 (projU p (dilate p (j : ℤ) ω)) -
        dilate p 1 (dilate p (j : ℤ) ω) ∈ discreteSubgroup p := by
      rw [← map_sub]
      refine dilate_one_mem_discreteSubgroup ?_
      have hsub : projU p (dilate p (j : ℤ) ω) - dilate p (j : ℤ) ω =
          -projH p (dilate p (j : ℤ) ω) := by
        rw [sub_eq_iff_eq_add, eq_comm, neg_add_eq_iff_eq_add, add_comm, projU_add_projH]
      rw [hsub]; exact (discreteSubgroup p).neg_mem (projH_mem_discreteSubgroup _)
    rw [(projU_eq_iff_sub_mem_discreteSubgroup _ _).mpr hdiff, ← dilate_add,
      Nat.cast_succ, add_comm (j : ℤ) 1]

theorem exists_discreteSubgroup_iterate_mapI_eq {p : ℕ} (j : ℕ) {ω : LcVilenkinGroup p}
    (hω : ω ∈ unitSubgroup p) :
    ∃ h ∈ discreteSubgroup p, (mapI p)^[j] ω = dilate p (j : ℤ) ω + h := by
  refine ⟨-projH p (dilate p (j : ℤ) ω),
    (discreteSubgroup p).neg_mem (projH_mem_discreteSubgroup _), ?_⟩
  rw [iterate_mapI_eq_projU_dilate j hω, ← sub_eq_add_neg, eq_sub_iff_add_eq, projU_add_projH]

/-! ### 2. Lemma 4.1: Fiber Characterization of $I$ -/

theorem mapI_eq_mapI_iff_forall_ne_one {p : ℕ} {ω₁ ω₂ : LcVilenkinGroup p}
    (h₁ : ω₁ ∈ unitSubgroup p) (h₂ : ω₂ ∈ unitSubgroup p) :
    mapI p ω₁ = mapI p ω₂ ↔ ∀ j ≠ 1, ω₁ j = ω₂ j := by
  rw [mapI_eq_projU_dilate_of_mem_unitSubgroup h₁, mapI_eq_projU_dilate_of_mem_unitSubgroup h₂,
    LcVilenkinGroup.ext_iff, funext_iff]
  constructor
  · intro h j hj
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · rw [mem_unitSubgroup_iff.mp h₁ j (by omega), mem_unitSubgroup_iff.mp h₂ j (by omega)]
    · have h' := h (j - 1)
      change projU p (dilate p 1 ω₁) (j - 1) = projU p (dilate p 1 ω₂) (j - 1) at h'
      rwa [projU_apply, projU_apply, ite_eq_right_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega), dilate_apply, dilate_apply, sub_add_cancel] at h'
  · intro h j
    rw [projU_apply, projU_apply]
    by_cases hj : j ≤ 0
    · simp [hj]
    · simp only [hj, ↓reduceIte, dilate_apply]; exact h (j + 1) (by omega)

theorem mapI_eq_mapI_iff_sub_eq_deltaElem {p : ℕ} {ω₁ ω₂ : LcVilenkinGroup p}
    (h₁ : ω₁ ∈ unitSubgroup p) (h₂ : ω₂ ∈ unitSubgroup p) :
    mapI p ω₁ = mapI p ω₂ ↔ ω₁ - ω₂ = deltaElem p (ω₁ 1 - ω₂ 1) := by
  rw [mapI_eq_mapI_iff_forall_ne_one h₁ h₂, LcVilenkinGroup.ext_iff, funext_iff]
  constructor
  · intro h j
    rw [LcVilenkinGroup.sub_apply, deltaElem_apply]
    by_cases hj : j = 1
    · subst hj; simp
    · simp [hj, h j hj]
  · intro h j hj
    have h' := h j
    change (ω₁ - ω₂) j = deltaElem p (ω₁ 1 - ω₂ 1) j at h'
    rwa [LcVilenkinGroup.sub_apply, deltaElem_apply,
      ite_eq_right_iff.mpr fun hc ↦ absurd hc hj, sub_eq_zero] at h'

/-- Sharp symmetric version of Lemma 4.1 (`main.tex:585-590`): for $\omega_1, \omega_2 \in U^*$,
$I(\omega_1) = I(\omega_2)$ iff either one lies in $U^* \setminus U_1^*$ and the other in $U_1^*$
with difference equal to $\delta_{\sigma}$, both lie in $U_1^*$ and are equal, or both lie in
$U^* \setminus U_1^*$ and agree on all coordinates other than $1$. -/
theorem mapI_eq_mapI_iff {p : ℕ} {ω₁ ω₂ : LcVilenkinGroup p}
    (h₁ : ω₁ ∈ unitSubgroup p) (h₂ : ω₂ ∈ unitSubgroup p) :
    mapI p ω₁ = mapI p ω₂ ↔
      ((ω₁ ∉ nhdSubgroup p 1 ∧ ω₂ ∈ nhdSubgroup p 1 ∧ ω₁ - ω₂ = deltaElem p (ω₁ 1)) ∨
        (ω₂ ∉ nhdSubgroup p 1 ∧ ω₁ ∈ nhdSubgroup p 1 ∧ ω₂ - ω₁ = deltaElem p (ω₂ 1))) ∨
      (ω₁ ∈ nhdSubgroup p 1 ∧ ω₂ ∈ nhdSubgroup p 1 ∧ ω₁ = ω₂) ∨
      (ω₁ ∉ nhdSubgroup p 1 ∧ ω₂ ∉ nhdSubgroup p 1 ∧ ∀ j ≠ 1, ω₁ j = ω₂ j) := by
  by_cases hm₁ : ω₁ ∈ nhdSubgroup p 1 <;> by_cases hm₂ : ω₂ ∈ nhdSubgroup p 1
  · have h10 := (mem_nhdSubgroup_one_iff_of_mem_unitSubgroup h₁).mp hm₁
    have h20 := (mem_nhdSubgroup_one_iff_of_mem_unitSubgroup h₂).mp hm₂
    rw [mapI_eq_mapI_iff_sub_eq_deltaElem h₁ h₂, h10, h20, sub_self, deltaElem_zero, sub_eq_zero]
    simp [hm₁, hm₂]
  · have h10 := (mem_nhdSubgroup_one_iff_of_mem_unitSubgroup h₁).mp hm₁
    rw [eq_comm, mapI_eq_mapI_iff_sub_eq_deltaElem h₂ h₁, h10, sub_zero]
    simp [hm₁, hm₂]
  · have h20 := (mem_nhdSubgroup_one_iff_of_mem_unitSubgroup h₂).mp hm₂
    rw [mapI_eq_mapI_iff_sub_eq_deltaElem h₁ h₂, h20, sub_zero]
    simp [hm₁, hm₂]
  · rw [mapI_eq_mapI_iff_forall_ne_one h₁ h₂]; simp [hm₁, hm₂]

/-- Literal unswapped equivalence of Lemma 4.1 (`main.tex:585-590`) under the ordering hypothesis
$\omega_1 \notin U_1^* \lor \omega_2 \in U_1^*$. -/
theorem mapI_eq_mapI_iff_literal_of_notMem_or_mem {p : ℕ} {ω₁ ω₂ : LcVilenkinGroup p}
    (h₁ : ω₁ ∈ unitSubgroup p) (h₂ : ω₂ ∈ unitSubgroup p)
    (hord : ω₁ ∉ nhdSubgroup p 1 ∨ ω₂ ∈ nhdSubgroup p 1) :
    mapI p ω₁ = mapI p ω₂ ↔
      (ω₁ ∉ nhdSubgroup p 1 ∧ ω₂ ∈ nhdSubgroup p 1 ∧ ω₁ - ω₂ = deltaElem p (ω₁ 1)) ∨
      (ω₁ ∈ nhdSubgroup p 1 ∧ ω₂ ∈ nhdSubgroup p 1 ∧ ω₁ = ω₂) ∨
      (ω₁ ∉ nhdSubgroup p 1 ∧ ω₂ ∉ nhdSubgroup p 1 ∧ ∀ j ≠ 1, ω₁ j = ω₂ j) := by
  rw [mapI_eq_mapI_iff h₁ h₂]
  rcases hord with h1n | h2m
  · simp [h1n]
  · simp [h2m]

/-- Counterexample showing that the unswapped literal statement of Lemma 4.1 fails when
$\omega_1 = 0 \in U_1^*$ and $\omega_2 = \delta_1 \in U^* \setminus U_1^*$ (for any $p \ge 2$). -/
theorem exists_counterexample_lemma4_1_unswapped {p : ℕ} (hp : 2 ≤ p) :
    ∃ ω₁ ∈ unitSubgroup p, ∃ ω₂ ∈ unitSubgroup p,
      mapI p ω₁ = mapI p ω₂ ∧
      ¬ ((ω₁ ∉ nhdSubgroup p 1 ∧ ω₂ ∈ nhdSubgroup p 1 ∧ ω₁ - ω₂ = deltaElem p (ω₁ 1)) ∨
        (ω₁ ∈ nhdSubgroup p 1 ∧ ω₂ ∈ nhdSubgroup p 1 ∧ ω₁ = ω₂) ∨
        (ω₁ ∉ nhdSubgroup p 1 ∧ ω₂ ∉ nhdSubgroup p 1 ∧ ∀ j ≠ 1, ω₁ j = ω₂ j)) := by
  have : Fact (1 < p) := ⟨by omega⟩
  refine ⟨0, (unitSubgroup p).zero_mem, deltaElem p 1, deltaElem_mem_unitSubgroup p 1, ?_, ?_⟩
  · rw [mapI_eq_mapI_iff_sub_eq_deltaElem (unitSubgroup p).zero_mem
      (deltaElem_mem_unitSubgroup p 1)]
    simp [deltaElem_neg]
  · have h0 : (0 : LcVilenkinGroup p) ∈ nhdSubgroup p 1 := (nhdSubgroup p 1).zero_mem
    have hd : deltaElem p 1 ∉ nhdSubgroup p 1 := by
      rw [mem_nhdSubgroup_one_iff_of_mem_unitSubgroup (deltaElem_mem_unitSubgroup p 1)]; simp
    simp [h0, hd]

/-! ### 3. Theorem 4.2: Recursive Sets $\Upsilon_n$ and Translation Congruence of
$B^{n+1}\Upsilon_n$ -/

/-- The recursive sequence of subsets $\Upsilon_0 = \mathcal{U}$ and
$\Upsilon_{n+1} = \mathcal{U} \cap I^{-1}(\Upsilon_n)$ (`main.tex:607`). -/
noncomputable def upsilonSeq (p : ℕ) (𝒰 : Set (LcVilenkinGroup p)) :
    ℕ → Set (LcVilenkinGroup p)
  | 0 => 𝒰
  | n + 1 => 𝒰 ∩ mapI p ⁻¹' upsilonSeq p 𝒰 n

@[simp]
theorem upsilonSeq_zero (p : ℕ) (𝒰 : Set (LcVilenkinGroup p)) :
    upsilonSeq p 𝒰 0 = 𝒰 := by rfl

@[simp]
theorem upsilonSeq_succ (p : ℕ) (𝒰 : Set (LcVilenkinGroup p)) (n : ℕ) :
    upsilonSeq p 𝒰 (n + 1) = 𝒰 ∩ mapI p ⁻¹' upsilonSeq p 𝒰 n := by rfl

theorem upsilonSeq_subset (p : ℕ) (𝒰 : Set (LcVilenkinGroup p)) (n : ℕ) :
    upsilonSeq p 𝒰 n ⊆ 𝒰 := by
  cases n with
  | zero => exact Subset.rfl
  | succ n => exact Set.inter_subset_left

/-- First step of Theorem 4.2 (`main.tex:613`): under the complement-shift condition
$U^* \setminus \mathcal{U} = \bigcup_{\sigma=1}^{p-1} \rho(\mathcal{U} \oplus 0.\sigma)$,
the restriction $I|_{\mathcal{U}} : \mathcal{U} \to U^*$ is bijective. -/
theorem bijOn_mapI_of_compl_eq {p : ℕ} (hp : 2 ≤ p) {𝒰 : Set (LcVilenkinGroup p)}
    (hsub : 𝒰 ⊆ (unitSubgroup p : Set (LcVilenkinGroup p)))
    (hcompl : (unitSubgroup p : Set (LcVilenkinGroup p)) \ 𝒰 =
      ⋃ σ ∈ Finset.Ico 1 p,
        projU p '' ((fun ω ↦ ω + deltaElem p (σ : ZMod p)) '' 𝒰)) :
    Set.BijOn (mapI p) 𝒰 (unitSubgroup p : Set (LcVilenkinGroup p)) := by
  have : NeZero p := ⟨by omega⟩
  refine ⟨fun ω hω ↦ mapI_mem_unitSubgroup (hsub hω), ?_, ?_⟩
  · intro ω₁ hω₁ ω₂ hω₂ heq
    by_contra hne
    have hdiff := (mapI_eq_mapI_iff_sub_eq_deltaElem (hsub hω₁) (hsub hω₂)).mp heq
    have hc_ne : ω₁ 1 - ω₂ 1 ≠ 0 := fun h0 ↦
      hne (by rwa [h0, deltaElem_zero, sub_eq_zero] at hdiff)
    set σ := (ω₁ 1 - ω₂ 1).val
    have hσ_pos : 1 ≤ σ :=
      Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hc_ne ((ZMod.val_eq_zero _).mp h0)
    have hω₁_eq : ω₁ = projU p (ω₂ + deltaElem p (σ : ZMod p)) := by
      have hadd : ω₂ + deltaElem p (σ : ZMod p) = ω₁ := by
        rw [ZMod.natCast_zmod_val, ← hdiff, add_sub_cancel]
      rw [hadd, projU_eq_self_of_mem (hsub hω₁)]
    have hmem_compl : ω₁ ∈ (unitSubgroup p : Set (LcVilenkinGroup p)) \ 𝒰 := by
      rw [hcompl]
      exact Set.mem_iUnion₂.mpr ⟨σ, Finset.mem_Ico.mpr ⟨hσ_pos, ZMod.val_lt _⟩,
        ω₂ + deltaElem p (σ : ZMod p), ⟨ω₂, hω₂, rfl⟩, hω₁_eq.symm⟩
    exact hmem_compl.2 hω₁
  · intro u hu
    rcases surjOn_mapI_unitSubgroup p hu with ⟨ω, hωU, rfl⟩
    by_cases hω : ω ∈ 𝒰
    · exact ⟨ω, hω, rfl⟩
    · have hmem_compl : ω ∈ (unitSubgroup p : Set (LcVilenkinGroup p)) \ 𝒰 := ⟨hωU, hω⟩
      rw [hcompl] at hmem_compl
      rcases Set.mem_iUnion₂.mp hmem_compl with ⟨σ, _, _, ⟨ω₀, hω₀, rfl⟩, rfl⟩
      have haddU : ω₀ + deltaElem p (σ : ZMod p) ∈ unitSubgroup p :=
        (unitSubgroup p).add_mem (hsub hω₀) (deltaElem_mem_unitSubgroup p _)
      refine ⟨ω₀, hω₀, ?_⟩
      rw [projU_eq_self_of_mem haddU, mapI_eq_mapI_iff_forall_ne_one (hsub hω₀) haddU]
      intro j hj
      rw [LcVilenkinGroup.add_apply, deltaElem_apply,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc hj, add_zero]

/-- Inductive bijection in Theorem 4.2 (`main.tex:643`): for every $n \in \mathbb{N}$,
$I^{n+1}|_{\Upsilon_n} : \Upsilon_n \to U^*$ is bijective. -/
theorem bijOn_iterate_mapI_upsilonSeq {p : ℕ} (hp : 2 ≤ p) {𝒰 : Set (LcVilenkinGroup p)}
    (hsub : 𝒰 ⊆ (unitSubgroup p : Set (LcVilenkinGroup p)))
    (hcompl : (unitSubgroup p : Set (LcVilenkinGroup p)) \ 𝒰 =
      ⋃ σ ∈ Finset.Ico 1 p,
        projU p '' ((fun ω ↦ ω + deltaElem p (σ : ZMod p)) '' 𝒰))
    (n : ℕ) :
    Set.BijOn ((mapI p)^[n + 1]) (upsilonSeq p 𝒰 n)
      (unitSubgroup p : Set (LcVilenkinGroup p)) := by
  have hbij0 := bijOn_mapI_of_compl_eq hp hsub hcompl
  induction n with
  | zero => simpa [upsilonSeq_zero] using hbij0
  | succ n ih =>
    have hstep : Set.BijOn (mapI p) (upsilonSeq p 𝒰 (n + 1)) (upsilonSeq p 𝒰 n) := by
      refine ⟨fun _ hω ↦ hω.2, hbij0.injOn.mono Set.inter_subset_left, fun y hy ↦ ?_⟩
      rcases hbij0.surjOn (hsub (upsilonSeq_subset p 𝒰 n hy)) with ⟨x, hx𝒰, hxy⟩
      exact ⟨x, ⟨hx𝒰, by rwa [Set.mem_preimage, hxy]⟩, hxy⟩
    simpa only [Function.iterate_succ] using ih.comp hstep

theorem measurableSet_upsilonSeq {p : ℕ} {𝒰 : Set (LcVilenkinGroup p)}
    (h𝒰 : MeasurableSet 𝒰) (n : ℕ) :
    MeasurableSet (upsilonSeq p 𝒰 n) := by
  induction n with
  | zero => exact h𝒰
  | succ n ih => exact h𝒰.inter (ih.preimage (measurable_mapI p))

/-- Theorem 4.2: if $\mathcal{U} \subseteq U^*$ is measurable and
$U^* \setminus \mathcal{U} = \bigcup_{\sigma=1}^{p-1} \rho(\mathcal{U} \oplus 0.\sigma)$,
then $B^{n+1}\Upsilon_n$ is $H^\perp$-translation congruent to $U^*$ for all $n \in \mathbb{N}$. -/
theorem isTranslationCongruent_dilate_upsilonSeq {p : ℕ} (hp : 2 ≤ p)
    {𝒰 : Set (LcVilenkinGroup p)} (h𝒰 : MeasurableSet 𝒰)
    (hsub : 𝒰 ⊆ (unitSubgroup p : Set (LcVilenkinGroup p)))
    (hcompl : (unitSubgroup p : Set (LcVilenkinGroup p)) \ 𝒰 =
      ⋃ σ ∈ Finset.Ico 1 p,
        projU p '' ((fun ω ↦ ω + deltaElem p (σ : ZMod p)) '' 𝒰))
    (n : ℕ) :
    IsTranslationCongruent p (dilate p ((n : ℤ) + 1) '' upsilonSeq p 𝒰 n)
      (unitSubgroup p : Set (LcVilenkinGroup p)) := by
  rw [isTranslationCongruent_unitSubgroup_iff_bijOn_projU hp]
  refine ⟨measurableSet_image_dilate ((n : ℤ) + 1) (measurableSet_upsilonSeq h𝒰 n), ?_⟩
  have hβ : Set.BijOn (dilate p (-((n : ℤ) + 1)))
      (dilate p ((n : ℤ) + 1) '' upsilonSeq p 𝒰 n) (upsilonSeq p 𝒰 n) :=
    ⟨by rintro _ ⟨ω, hω, rfl⟩; rwa [dilate_neg_apply_dilate],
      (dilate p (-((n : ℤ) + 1))).injective.injOn,
      fun ω hω ↦ ⟨dilate p ((n : ℤ) + 1) ω, ⟨ω, hω, rfl⟩, dilate_neg_apply_dilate p _ ω⟩⟩
  refine ((bijOn_iterate_mapI_upsilonSeq hp hsub hcompl n).comp hβ).congr ?_
  rintro _ ⟨ω, hω, rfl⟩
  simp only [Function.comp_apply, dilate_neg_apply_dilate]
  rw [iterate_mapI_eq_projU_dilate (n + 1) (hsub (upsilonSeq_subset p 𝒰 n hω)), Nat.cast_succ]

/-- Concrete witness verifying the complement-shift hypothesis of Theorem 4.2 for
$\mathcal{U} = U_1^*$ (`nhdSubgroup p 1`) for every $p \ge 2$. -/
theorem compl_nhdSubgroup_one_eq_biUnion_projU_add_deltaElem {p : ℕ} (hp : 2 ≤ p) :
    (unitSubgroup p : Set (LcVilenkinGroup p)) \ (nhdSubgroup p 1 : Set (LcVilenkinGroup p)) =
      ⋃ σ ∈ Finset.Ico 1 p,
        projU p '' ((fun ω ↦ ω + deltaElem p (σ : ZMod p)) ''
          (nhdSubgroup p 1 : Set (LcVilenkinGroup p))) := by
  have : NeZero p := ⟨by omega⟩
  ext ω
  simp only [Set.mem_sdiff, SetLike.mem_coe, Set.mem_iUnion, Finset.mem_Ico, Set.mem_image]
  constructor
  · rintro ⟨hωU, hω1⟩
    have hc_ne : ω 1 ≠ 0 := fun h0 ↦ hω1 ((mem_nhdSubgroup_one_iff_of_mem_unitSubgroup hωU).mpr h0)
    set σ := (ω 1).val
    have hσ_pos : 1 ≤ σ :=
      Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hc_ne ((ZMod.val_eq_zero _).mp h0)
    refine ⟨σ, ⟨hσ_pos, ZMod.val_lt _⟩, ω, ⟨ω - deltaElem p (ω 1), ?_, ?_⟩,
      projU_eq_self_of_mem hωU⟩
    · have hsubU : ω - deltaElem p (ω 1) ∈ unitSubgroup p :=
        (unitSubgroup p).sub_mem hωU (deltaElem_mem_unitSubgroup p _)
      rw [mem_nhdSubgroup_one_iff_of_mem_unitSubgroup hsubU]; simp
    · rw [ZMod.natCast_zmod_val, sub_add_cancel]
  · rintro ⟨σ, ⟨hσ_pos, hσ_lt⟩, _, ⟨ω₀, hω₀, rfl⟩, rfl⟩
    have hω₀U : ω₀ ∈ unitSubgroup p := mem_unitSubgroup_of_mem_nhdSubgroup (by omega) hω₀
    have haddU : ω₀ + deltaElem p (σ : ZMod p) ∈ unitSubgroup p :=
      (unitSubgroup p).add_mem hω₀U (deltaElem_mem_unitSubgroup p _)
    rw [projU_eq_self_of_mem haddU]
    refine ⟨haddU, fun hmem1 ↦ ?_⟩
    have h1 := (mem_nhdSubgroup_one_iff_of_mem_unitSubgroup haddU).mp hmem1
    rw [LcVilenkinGroup.add_apply, (mem_nhdSubgroup_one_iff_of_mem_unitSubgroup hω₀U).mp hω₀,
      zero_add, deltaElem_apply, ite_eq_left rfl] at h1
    have hval := congr_arg ZMod.val h1
    rw [ZMod.val_natCast_of_lt hσ_lt, ZMod.val_zero] at hval; omega

/-- Non-vacuity witness for Theorem 4.2: for every $p \ge 2$ and $n \in \mathbb{N}$,
$B^{n+1}\Upsilon_n(U_1^*)$ is $H^\perp$-translation congruent to $U^*$. -/
theorem isTranslationCongruent_dilate_upsilonSeq_nhdSubgroup_one {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    IsTranslationCongruent p
      (dilate p ((n : ℤ) + 1) '' upsilonSeq p (nhdSubgroup p 1 : Set (LcVilenkinGroup p)) n)
      (unitSubgroup p : Set (LcVilenkinGroup p)) :=
  isTranslationCongruent_dilate_upsilonSeq hp (measurableSet_nhdSubgroup p 1)
    (fun _ hω ↦ mem_unitSubgroup_of_mem_nhdSubgroup (by omega) hω)
    (compl_nhdSubgroup_one_eq_biUnion_projU_add_deltaElem hp) n

/-! ### 4. Definition 4.3, Lemma 4.5, Single Wavelet Set Witness, and Example 4.4 -/

/-- Definition 4.3 (`main.tex:669-671`): a measurable subset $S \subseteq G^*$ is called a
generalized scaling set if $\mu^*(S) = \frac{1}{p - 1}$ and $BS \setminus S$ is a wavelet set. -/
def IsGeneralizedScalingSet (p : ℕ) (hp : 2 ≤ p) (S : Set (LcVilenkinGroup p)) : Prop :=
  MeasurableSet S ∧
    lcVilenkinHaar p hp S = ((p - 1 : ℕ) : ℝ≥0∞)⁻¹ ∧
    IsWaveletSet p hp ((dilate p 1 '' S) \ S)

theorem isGeneralizedScalingSet_def {p : ℕ} (hp : 2 ≤ p) (S : Set (LcVilenkinGroup p)) :
    IsGeneralizedScalingSet p hp S ↔
      MeasurableSet S ∧
        lcVilenkinHaar p hp S = ((p - 1 : ℕ) : ℝ≥0∞)⁻¹ ∧
        IsWaveletSet p hp ((dilate p 1 '' S) \ S) :=
  Iff.rfl

/-- Unfolding `TilesByDilationAe` into measurability, pairwise a.e.-disjointness, and a.e.
covering of `Set.univ`. -/
theorem tilesByDilationAe_iff {p : ℕ} (hp : 2 ≤ p) (Ω : Set (LcVilenkinGroup p)) :
    TilesByDilationAe p hp Ω ↔
      MeasurableSet Ω ∧
        Pairwise (fun j₁ j₂ : ℤ ↦
          AEDisjoint (lcVilenkinHaar p hp) (dilate p j₁ '' Ω) (dilate p j₂ '' Ω)) ∧
        (⋃ j : ℤ, dilate p j '' Ω) =ᵐ[lcVilenkinHaar p hp] Set.univ := by
  rw [tilesByDilationAe_iff_tsum_indicator_eq_one hp,
    pairwise_aeDisjoint_and_iUnion_ae_eq_univ_iff_tsum_indicator_eq_one
      (lcVilenkinHaar p hp) (fun j : ℤ ↦ dilate p j '' Ω)]
  refine and_congr_right fun _ ↦ eventually_congr (ae_of_all _ fun ω ↦ ?_)
  have hEq :
      (∑' j : ℤ, (dilate p j '' Ω).indicator (1 : LcVilenkinGroup p → ℝ≥0∞) ω) =
        ∑' j : ℤ, Ω.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (dilate p j ω) := by
    rw [← (Equiv.neg ℤ).tsum_eq]; congr 1; ext j
    change (dilate p (-j) '' Ω).indicator (1 : LcVilenkinGroup p → ℝ≥0∞) ω = _
    rw [indicator_image_dilate, neg_neg]; rfl
  rw [hEq]

theorem IsWaveletSet.measure_eq_one {p : ℕ} {hp : 2 ≤ p} {Ω : Set (LcVilenkinGroup p)}
    (hΩ_meas : MeasurableSet Ω) (hΩ : IsWaveletSet p hp Ω) :
    lcVilenkinHaar p hp Ω = 1 :=
  ((isWaveletSet_iff hp hΩ_meas).mp hΩ).2.measure_eq_one_of_unitSubgroup hp

/-- If $\Omega$ is a measurable wavelet set and $\Omega'$ is measurable with $\Omega' = \Omega$
a.e., then $\Omega'$ is also a wavelet set. -/
theorem IsWaveletSet.congr_ae {p : ℕ} {hp : 2 ≤ p} {Ω Ω' : Set (LcVilenkinGroup p)}
    (hΩ_meas : MeasurableSet Ω) (hΩ : IsWaveletSet p hp Ω) (hΩ' : MeasurableSet Ω')
    (hae : Ω' =ᵐ[lcVilenkinHaar p hp] Ω) :
    IsWaveletSet p hp Ω' := by
  obtain ⟨htile, hcong⟩ := (isWaveletSet_iff hp hΩ_meas).mp hΩ
  rw [isWaveletSet_iff hp hΩ']
  have hind_ae : Ω'.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) =ᵐ[lcVilenkinHaar p hp]
      Ω.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) := by
    filter_upwards [eventuallyEqSet_iff.mp hae] with ω hω
    by_cases hm : ω ∈ Ω
    · rw [Set.indicator_of_mem (hω.mpr hm), Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem (mt hω.mp hm), Set.indicator_of_notMem hm]
  constructor
  · rw [tilesByDilationAe_iff_tsum_indicator_eq_one hp] at htile ⊢
    refine ⟨hΩ', ?_⟩
    have hall : ∀ᵐ ω ∂lcVilenkinHaar p hp, ∀ j : ℤ,
        Ω'.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (dilate p j ω) =
          Ω.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (dilate p j ω) :=
      ae_all_iff.mpr fun j ↦ (quasiMeasurePreserving_dilate hp j).ae_eq_comp hind_ae
    filter_upwards [hall, htile.2] with ω hω h1
    simpa only [hω] using h1
  · rw [isAeTranslationCongruent_unitSubgroup_iff_tsum_indicator_eq_one hp] at hcong ⊢
    refine ⟨hΩ', ?_⟩
    have hall : ∀ᵐ ω ∂lcVilenkinHaar p hp, ∀ α : ℕ,
        Ω'.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (ω + hElem p α) =
          Ω.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (ω + hElem p α) :=
      ae_all_iff.mpr fun α ↦
        (measurePreserving_add_right (lcVilenkinHaar p hp)
          (hElem p α)).quasiMeasurePreserving.ae_eq_comp hind_ae
    filter_upwards [hall, hcong.2] with ω hω h1
    simpa only [hω] using h1

private theorem tsum_inv_pow_succ_eq_inv_sub_one {p : ℕ} (hp : 2 ≤ p) :
    (∑' j : ℕ, (p : ℝ≥0∞) ^ (-((j : ℤ) + 1))) = ((p - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have hp0 : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hptop : (p : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top p
  have hp1_ne0 : ((p - 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ j : ℕ,
      (p : ℝ≥0∞) ^ (-((j : ℤ) + 1)) = (p : ℝ≥0∞)⁻¹ * ((p : ℝ≥0∞)⁻¹) ^ j := fun j ↦ by
    rw [show -((j : ℤ) + 1) = (-1 : ℤ) + -(j : ℤ) by ring,
      ENNReal.zpow_add hp0 hptop, zpow_neg_one, ENNReal.zpow_neg, zpow_natCast, ENNReal.inv_pow]
  simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - (p : ℝ≥0∞)⁻¹ = ((p - 1 : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ := by
    refine ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.mpr hp0) ?_
    have hadd : ((p - 1 : ℕ) : ℝ≥0∞) + 1 = (p : ℝ≥0∞) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ p)
    calc (1 : ℝ≥0∞) = (p : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ := (ENNReal.mul_inv_cancel hp0 hptop).symm
      _ = (((p - 1 : ℕ) : ℝ≥0∞) + 1) * (p : ℝ≥0∞)⁻¹ := by rw [hadd]
      _ = ((p - 1 : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ + (p : ℝ≥0∞)⁻¹ := by rw [add_mul, one_mul]
  rw [hsub, ENNReal.mul_inv (Or.inl hp1_ne0) (Or.inl (ENNReal.natCast_ne_top _)), inv_inv,
    mul_comm (((p - 1 : ℕ) : ℝ≥0∞)⁻¹), ← mul_assoc, ENNReal.inv_mul_cancel hp0 hptop, one_mul]

private theorem image_dilate_ae_eq {p : ℕ} (hp : 2 ≤ p) (n : ℤ)
    {A B : Set (LcVilenkinGroup p)} (h : A =ᵐ[lcVilenkinHaar p hp] B) :
    (dilate p n '' A) =ᵐ[lcVilenkinHaar p hp] (dilate p n '' B) := by
  rw [eventuallyEqSet_iff]
  filter_upwards [(quasiMeasurePreserving_dilate hp (-n)).ae (eventuallyEqSet_iff.mp h)] with ω hω
  simpa only [mem_image_dilate_iff] using hω

private theorem image_dilate_ae_le {p : ℕ} (hp : 2 ≤ p) (n : ℤ)
    {A B : Set (LcVilenkinGroup p)} (h : A ≤ᵐ[lcVilenkinHaar p hp] B) :
    (dilate p n '' A) ≤ᵐ[lcVilenkinHaar p hp] (dilate p n '' B) := by
  filter_upwards [(quasiMeasurePreserving_dilate hp (-n)).ae h] with ω hω hmem
  exact (mem_image_dilate_iff n B ω).mpr (hω ((mem_image_dilate_iff n A ω).mp hmem))

private theorem lcVilenkinHaar_iUnion_dilate_neg_succ {p : ℕ} (hp : 2 ≤ p)
    {Ω : Set (LcVilenkinGroup p)} (hΩ : MeasurableSet Ω)
    (hdisj : Pairwise fun j₁ j₂ : ℤ ↦
      AEDisjoint (lcVilenkinHaar p hp) (dilate p j₁ '' Ω) (dilate p j₂ '' Ω))
    (hμΩ : lcVilenkinHaar p hp Ω = 1) :
    lcVilenkinHaar p hp (⋃ j : ℕ, dilate p (-((j : ℤ) + 1)) '' Ω) =
      ((p - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have hpair : Pairwise fun j₁ j₂ : ℕ ↦
      AEDisjoint (lcVilenkinHaar p hp)
        (dilate p (-((j₁ : ℤ) + 1)) '' Ω) (dilate p (-((j₂ : ℤ) + 1)) '' Ω) :=
    fun _ _ hne ↦ hdisj (by omega)
  rw [measure_iUnion₀ hpair fun _ ↦ (measurableSet_image_dilate _ hΩ).nullMeasurableSet]
  simp_rw [lcVilenkinHaar_image_dilate hp _ hΩ, hμΩ, mul_one]
  exact tsum_inv_pow_succ_eq_inv_sub_one hp

private theorem ae_eq_of_ae_le_of_measure_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hle : A ≤ᵐ[μ] B) (hμ : μ A = μ B) (hfin : μ A ≠ ∞) :
    A =ᵐ[μ] B := by
  have hAB0 : μ (A \ B) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hle] with x hx hmem using hmem.2 (hx hmem.1)
  have hBA0 : μ (B \ A) = 0 := by
    have hsplitB : μ (B \ A) + μ (B ∩ A) = μ B := measure_sdiff_add_inter B hA
    have hsplitA : μ (A \ B) + μ (A ∩ B) = μ A := measure_sdiff_add_inter A hB
    rw [hAB0, zero_add, Set.inter_comm] at hsplitA
    have hfinI : μ (B ∩ A) ≠ ∞ := ne_top_of_le_ne_top hfin (by rw [← hsplitA])
    rw [← hμ, ← hsplitA] at hsplitB
    have hEq : μ (B \ A) + μ (B ∩ A) = 0 + μ (B ∩ A) := by rw [zero_add]; exact hsplitB
    exact (ENNReal.add_left_inj hfinI).mp hEq
  rw [eventuallyEqSet_iff]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hAB0,
    measure_eq_zero_iff_ae_notMem.mp hBA0] with x hx1 hx2
  exact ⟨fun h ↦ by_contra fun hnb ↦ hx1 ⟨h, hnb⟩, fun h ↦ by_contra fun hna ↦ hx2 ⟨h, hna⟩⟩

private theorem image_dilate_one_iUnion_neg_succ {p : ℕ} (Ω : Set (LcVilenkinGroup p)) :
    dilate p 1 '' (⋃ j : ℕ, dilate p (-((j : ℤ) + 1)) '' Ω) =
      ⋃ k : ℕ, dilate p (-(k : ℤ)) '' Ω := by
  ext ω
  simp only [mem_image_dilate_iff, Set.mem_iUnion]
  refine exists_congr fun k ↦ ?_
  rw [← dilate_add, show -(-((k : ℤ) + 1)) + (-1 : ℤ) = -(-(k : ℤ)) by omega]

private theorem iUnion_dilate_neg_nat_eq_union {p : ℕ} (Ω : Set (LcVilenkinGroup p)) :
    (⋃ k : ℕ, dilate p (-(k : ℤ)) '' Ω) =
      Ω ∪ (⋃ j : ℕ, dilate p (-((j : ℤ) + 1)) '' Ω) := by
  ext ω; simp only [Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
      left; rwa [Nat.cast_zero, neg_zero, mem_image_dilate_iff, neg_zero, dilate_zero] at hk
    | succ j => right; exact ⟨j, by simpa only [Nat.cast_succ] using hk⟩
  · rintro (h0 | ⟨j, hj⟩)
    · exact ⟨0, by rwa [Nat.cast_zero, neg_zero, mem_image_dilate_iff, neg_zero, dilate_zero]⟩
    · exact ⟨j + 1, by simpa only [Nat.cast_succ] using hj⟩

/-- If $S$ is a generalized scaling set, then $S = \bigcup_{j=1}^\infty B^{-j}(BS \setminus S)$
modulo null sets. -/
theorem ae_eq_iUnion_dilate_diff_of_isGeneralizedScalingSet {p : ℕ} (hp : 2 ≤ p)
    {S : Set (LcVilenkinGroup p)} (hGS : IsGeneralizedScalingSet p hp S) :
    S =ᵐ[lcVilenkinHaar p hp]
      ⋃ j : ℕ, dilate p (-((j : ℤ) + 1)) '' ((dilate p 1 '' S) \ S) := by
  rcases hGS with ⟨hS, hμS, hΩ_ws⟩
  set Ω := (dilate p 1 '' S) \ S
  have hΩ : MeasurableSet Ω := (measurableSet_image_dilate 1 hS).diff hS
  set T := ⋃ j : ℕ, dilate p (-((j : ℤ) + 1)) '' Ω
  obtain ⟨htile, _⟩ := (isWaveletSet_iff hp hΩ).mp hΩ_ws
  obtain ⟨_, hdisj, _⟩ := (tilesByDilationAe_iff hp Ω).mp htile
  have hT_meas : MeasurableSet T :=
    MeasurableSet.iUnion fun _ ↦ measurableSet_image_dilate _ hΩ
  have hμT : lcVilenkinHaar p hp T = ((p - 1 : ℕ) : ℝ≥0∞)⁻¹ :=
    lcVilenkinHaar_iUnion_dilate_neg_succ hp hΩ hdisj (hΩ_ws.measure_eq_one hΩ)
  have htele : ∀ N : ℕ, S ⊆
      (⋃ j ∈ Finset.range N, dilate p (-((j : ℤ) + 1)) '' Ω) ∪ dilate p (-(N : ℤ)) '' S := by
    intro N; induction N with
    | zero =>
      intro ω hω; right
      rwa [Nat.cast_zero, neg_zero, mem_image_dilate_iff, neg_zero, dilate_zero]
    | succ N ih =>
      intro ω hω
      rcases ih hω with hpre | htail
      · left
        rcases Set.mem_iUnion₂.mp hpre with ⟨j, hj, hωj⟩
        exact Set.mem_iUnion₂.mpr ⟨j,
          Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)), hωj⟩
      · rw [mem_image_dilate_iff, neg_neg] at htail
        by_cases hnext : dilate p ((N : ℤ) + 1) ω ∈ S
        · right; rwa [mem_image_dilate_iff, neg_neg, Nat.cast_succ]
        · left
          refine Set.mem_iUnion₂.mpr ⟨N, Finset.mem_range.mpr (Nat.lt_succ_self N), ?_⟩
          rw [mem_image_dilate_iff, neg_neg]
          refine ⟨?_, hnext⟩
          rw [mem_image_dilate_iff, ← dilate_add, show (-1 : ℤ) + ((N : ℤ) + 1) = (N : ℤ) by ring]
          exact htail
  have hdiff_sub : ∀ N : ℕ, S \ T ⊆ dilate p (-(N : ℤ)) '' S := fun N ω hω ↦ by
    rcases htele N hω.1 with hpre | htail
    · exfalso; apply hω.2
      rcases Set.mem_iUnion₂.mp hpre with ⟨j, _, hωj⟩
      exact Set.mem_iUnion.mpr ⟨j, hωj⟩
    · exact htail
  have hμS_fin : lcVilenkinHaar p hp S ≠ ∞ := by
    rw [hμS]; exact ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (by omega))
  have hST0 : lcVilenkinHaar p hp (S \ T) = 0 := by
    refine ENNReal.eq_zero_of_le_mul_pow (ε := (lcVilenkinHaar p hp S).toNNReal)
      (r := (p : ℝ≥0∞)⁻¹)
      (ENNReal.inv_lt_one.mpr (Nat.one_lt_cast.mpr (by omega))) fun N ↦ ?_
    rw [ENNReal.coe_toNNReal hμS_fin, mul_comm, ← ENNReal.inv_pow, ← zpow_natCast,
      ← ENNReal.zpow_neg, ← lcVilenkinHaar_image_dilate hp (-(N : ℤ)) hS]
    exact measure_mono (hdiff_sub N)
  have hSleT : S ≤ᵐ[lcVilenkinHaar p hp] T := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hST0] with ω hω hωS
    exact by_contra fun hωT ↦ hω ⟨hωS, hωT⟩
  exact ae_eq_of_ae_le_of_measure_eq hS hT_meas hSleT (hμS.trans hμT.symm) hμS_fin

/-- Lemma 4.5 (`main.tex:693-715`): a measurable subset $S \subseteq G^*$ is a generalized scaling
set if and only if $S = \bigcup_{j=1}^\infty B^{-j}\Omega$ modulo null sets for some measurable
wavelet set $\Omega$. -/
theorem isGeneralizedScalingSet_iff_exists_isWaveletSet {p : ℕ} (hp : 2 ≤ p)
    {S : Set (LcVilenkinGroup p)} (hS : MeasurableSet S) :
    IsGeneralizedScalingSet p hp S ↔
      ∃ Ω : Set (LcVilenkinGroup p), MeasurableSet Ω ∧ IsWaveletSet p hp Ω ∧
        S =ᵐ[lcVilenkinHaar p hp] ⋃ j : ℕ, dilate p (-((j : ℤ) + 1)) '' Ω := by
  constructor
  · intro hGS
    exact ⟨(dilate p 1 '' S) \ S, (measurableSet_image_dilate 1 hS).diff hS, hGS.2.2,
      ae_eq_iUnion_dilate_diff_of_isGeneralizedScalingSet hp hGS⟩
  · rintro ⟨Ω, hΩ, hΩ_ws, hae⟩
    obtain ⟨htile, _⟩ := (isWaveletSet_iff hp hΩ).mp hΩ_ws
    obtain ⟨_, hdisj, _⟩ := (tilesByDilationAe_iff hp Ω).mp htile
    set T := ⋃ j : ℕ, dilate p (-((j : ℤ) + 1)) '' Ω
    have hμS : lcVilenkinHaar p hp S = ((p - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [measure_congr hae]
      exact lcVilenkinHaar_iUnion_dilate_neg_succ hp hΩ hdisj (hΩ_ws.measure_eq_one hΩ)
    have hdiff_ae : ((dilate p 1 '' S) \ S) =ᵐ[lcVilenkinHaar p hp] Ω := by
      have hdil_ae := image_dilate_ae_eq hp 1 hae
      have hdisj_ΩT : AEDisjoint (lcVilenkinHaar p hp) Ω T := by
        rw [AEDisjoint, Set.inter_iUnion]
        refine measure_iUnion_null fun j ↦ ?_
        have h0 : dilate p 0 '' Ω = Ω := by ext ω; simp
        have hdj : lcVilenkinHaar p hp
            ((dilate p 0 '' Ω) ∩ (dilate p (-((j : ℤ) + 1)) '' Ω)) = 0 :=
          hdisj (show (0 : ℤ) ≠ -((j : ℤ) + 1) by omega)
        rwa [h0] at hdj
      have hBS_T : dilate p 1 '' T = Ω ∪ T := by
        rw [image_dilate_one_iUnion_neg_succ, iUnion_dilate_neg_nat_eq_union]
      rw [eventuallyEqSet_iff]
      filter_upwards [eventuallyEqSet_iff.mp hae, eventuallyEqSet_iff.mp hdil_ae,
        measure_eq_zero_iff_ae_notMem.mp hdisj_ΩT] with ω hST hBS hdisj'
      rw [Set.mem_sdiff, hST, hBS, hBS_T, Set.mem_union]
      exact ⟨fun ⟨hU, hnT⟩ ↦ hU.resolve_right hnT,
        fun hωΩ ↦ ⟨Or.inl hωΩ, fun hωT ↦ hdisj' ⟨hωΩ, hωT⟩⟩⟩
    exact ⟨hS, hμS, hΩ_ws.congr_ae hΩ ((measurableSet_image_dilate 1 hS).diff hS) hdiff_ae⟩

/-! #### Explicit Single Wavelet Set Construction and Example 4.4 -/

/-- Auxiliary set $\Lambda \subseteq U^*$ consisting of all $\omega \in U^*$ whose first non-$1$
coordinate among $\omega_1, \omega_2, \dots$ is $0$ (`main.tex:489-491`). -/
def singleLambda (p : ℕ) : Set (LcVilenkinGroup p) :=
  ⋃ m : ℕ, {ω : LcVilenkinGroup p |
    ω ∈ unitSubgroup p ∧ (∀ k : ℕ, k < m → ω ((k : ℤ) + 1) = 1) ∧ ω ((m : ℤ) + 1) = 0}

theorem mem_singleLambda_iff {p : ℕ} (ω : LcVilenkinGroup p) :
    ω ∈ singleLambda p ↔
      ω ∈ unitSubgroup p ∧
        ∃ m : ℕ, (∀ k : ℕ, k < m → ω ((k : ℤ) + 1) = 1) ∧ ω ((m : ℤ) + 1) = 0 := by
  simp only [singleLambda, Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨fun ⟨m, hU, h1, h0⟩ ↦ ⟨hU, m, h1, h0⟩, fun ⟨hU, m, h1, h0⟩ ↦ ⟨m, hU, h1, h0⟩⟩

theorem singleLambda_subset_unitSubgroup (p : ℕ) :
    singleLambda p ⊆ (unitSubgroup p : Set (LcVilenkinGroup p)) :=
  fun _ hω ↦ ((mem_singleLambda_iff _).mp hω).1

theorem measurableSet_singleLambda (p : ℕ) : MeasurableSet (singleLambda p) := by
  refine MeasurableSet.iUnion fun m ↦ ?_
  have hEq : {ω : LcVilenkinGroup p |
      ω ∈ unitSubgroup p ∧ (∀ k : ℕ, k < m → ω ((k : ℤ) + 1) = 1) ∧ ω ((m : ℤ) + 1) = 0} =
      (unitSubgroup p : Set (LcVilenkinGroup p)) ∩
        (⋂ k ∈ Finset.range m, (fun ω : LcVilenkinGroup p ↦ ω ((k : ℤ) + 1)) ⁻¹' {1}) ∩
        ((fun ω : LcVilenkinGroup p ↦ ω ((m : ℤ) + 1)) ⁻¹' {0}) := by
    ext ω; simp [Finset.mem_range, and_assoc]
  rw [hEq]
  exact ((measurableSet_unitSubgroup p).inter
    (MeasurableSet.biInter (Finset.countable_toSet (Finset.range m)) fun k _ ↦
      measurable_eval p ((k : ℤ) + 1) (measurableSet_singleton 1))).inter
    (measurable_eval p ((m : ℤ) + 1) (measurableSet_singleton 0))

/-- Explicit single wavelet set
$\Omega = (U^* \setminus \Lambda) \cup (\Lambda \oplus \omega_{[1]})$ for every base $p \ge 2$. -/
def singleWaveletSet (p : ℕ) : Set (LcVilenkinGroup p) :=
  ((unitSubgroup p : Set (LcVilenkinGroup p)) \ singleLambda p) ∪
    ((fun ω ↦ ω + hElem p 1) '' singleLambda p)

theorem measurableSet_singleWaveletSet (p : ℕ) : MeasurableSet (singleWaveletSet p) := by
  have himg : (fun ω ↦ ω + hElem p 1) '' singleLambda p =
      (fun ω ↦ -hElem p 1 + ω) ⁻¹' singleLambda p := by
    ext ω; simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨x, hx, hEq⟩ ↦ by rwa [← hEq, show -hElem p 1 + (x + hElem p 1) = x by abel],
      fun hx ↦ ⟨-hElem p 1 + ω, hx, by abel⟩⟩
  refine ((measurableSet_unitSubgroup p).diff (measurableSet_singleLambda p)).union ?_
  rw [himg]; exact (measurableSet_singleLambda p).preimage (measurable_const_add _)

private theorem hElem_one_apply {p : ℕ} (hp : 2 ≤ p) (j : ℤ) :
    hElem p 1 j = if j = 0 then 1 else 0 := by
  rcases lt_trichotomy j 0 with hlt | rfl | hgt
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.ne), hElem_apply_of_nonpos hp 1 hlt.le]
    have hrad : 1 < Vilenkin.radix (constBase p) (-j).toNat := by
      rw [radix_constBase]
      exact lt_of_lt_of_le (by omega : 1 < p) (Nat.le_self_pow (by omega : (-j).toNat ≠ 0) p)
    rw [Vilenkin.digit_eq_zero_of_lt hrad, Nat.cast_zero]
  · rw [ite_eq_left rfl, hElem_apply_of_nonpos hp 1 le_rfl, show (-0 : ℤ).toNat = 0 by rfl,
      Vilenkin.digit_def, Vilenkin.radix_zero, Nat.div_one, Nat.mod_eq_of_lt (by omega : 1 < p),
      Nat.cast_one]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hgt.ne'), hElem_apply_of_pos p 1 hgt]

/-- Exact $H^\perp$-translation congruence of `singleWaveletSet p` to $U^*$. -/
theorem isTranslationCongruent_singleWaveletSet {p : ℕ} (hp : 2 ≤ p) :
    IsTranslationCongruent p (singleWaveletSet p)
      (unitSubgroup p : Set (LcVilenkinGroup p)) := by
  rw [isTranslationCongruent_unitSubgroup_iff_bijOn_projU hp]
  have hproj1 : ∀ x ∈ singleLambda p, projU p (x + hElem p 1) = x := fun x hx ↦ by
    rw [projU_add_of_mem_discreteSubgroup _ (hElem_mem_discreteSubgroup p 1),
      projU_eq_self_of_mem (singleLambda_subset_unitSubgroup p hx)]
  refine ⟨measurableSet_singleWaveletSet p, fun ω _ ↦ projU_mem_unitSubgroup ω, ?_, fun u hu ↦ ?_⟩
  · intro ω₁ hω₁ ω₂ hω₂ heq
    rcases hω₁ with h1 | ⟨x₁, hx₁, rfl⟩ <;> rcases hω₂ with h2 | ⟨x₂, hx₂, rfl⟩
    · rwa [projU_eq_self_of_mem h1.1, projU_eq_self_of_mem h2.1] at heq
    · rw [projU_eq_self_of_mem h1.1, hproj1 x₂ hx₂] at heq; exact absurd (heq ▸ hx₂) h1.2
    · rw [projU_eq_self_of_mem h2.1, hproj1 x₁ hx₁] at heq; exact absurd (heq ▸ hx₁) h2.2
    · rw [hproj1 x₁ hx₁, hproj1 x₂ hx₂] at heq; rw [heq]
  · by_cases hL : u ∈ singleLambda p
    · exact ⟨u + hElem p 1, Or.inr ⟨u, hL, rfl⟩, hproj1 u hL⟩
    · exact ⟨u, Or.inl ⟨hu, hL⟩, projU_eq_self_of_mem hu⟩

private theorem exists_first_nonzero_coord {p : ℕ} {ξ : LcVilenkinGroup p} (hne0 : ξ ≠ 0) :
    ∃ j₀ : ℤ, (∀ j < j₀, ξ j = 0) ∧ ξ j₀ ≠ 0 := by
  rcases ξ.exists_lower_bound with ⟨k₀, hk₀⟩
  have hex : ∃ m : ℕ, ξ (k₀ + (m : ℤ)) ≠ 0 := by
    by_contra hnot; push Not at hnot; apply hne0; ext j
    rcases lt_or_ge j k₀ with hlt | hge
    · exact hk₀ j hlt
    · rw [← show k₀ + ((j - k₀).toNat : ℤ) = j by omega]; exact hnot (j - k₀).toNat
  refine ⟨k₀ + (Nat.find hex : ℤ), fun j hj ↦ ?_, Nat.find_spec hex⟩
  rcases lt_or_ge j k₀ with hlt | hge
  · exact hk₀ j hlt
  · rw [← show k₀ + ((j - k₀).toNat : ℤ) = j by omega]
    exact not_not.mp (Nat.find_min hex (by omega))

private theorem zero_notMem_image_dilate_singleWaveletSet {p : ℕ} (hp : 2 ≤ p) (n : ℤ) :
    (0 : LcVilenkinGroup p) ∉ dilate p n '' singleWaveletSet p := by
  have : Fact (1 < p) := ⟨by omega⟩
  intro hmem; rw [mem_image_dilate_iff, map_zero] at hmem
  rcases hmem with h1 | ⟨x, hx, hEq⟩
  · exact h1.2 ((mem_singleLambda_iff 0).mpr
      ⟨(unitSubgroup p).zero_mem, 0, fun _ hk ↦ absurd hk (Nat.not_lt_zero _), rfl⟩)
  · have h0 := congr_arg (fun y : LcVilenkinGroup p ↦ y 0) hEq
    rw [LcVilenkinGroup.add_apply, mem_unitSubgroup_iff.mp (singleLambda_subset_unitSubgroup p hx)
      0 le_rfl, hElem_one_apply hp 0, ite_eq_left rfl, zero_add, LcVilenkinGroup.zero_apply] at h0
    exact one_ne_zero h0

private theorem mem_image_dilate_singleWaveletSet_iff {p : ℕ} (hp : 2 ≤ p)
    {ξ : LcVilenkinGroup p} {j₀ : ℤ}
    (hmin : ∀ j < j₀, ξ j = 0) (hne : ξ j₀ ≠ 0) (n : ℤ) :
    ξ ∈ dilate p n '' singleWaveletSet p ↔
      (n = 1 - j₀ ∧
        ¬ ∃ m : ℕ, (∀ k : ℕ, k < m → ξ (j₀ + (k : ℤ)) = 1) ∧ ξ (j₀ + (m : ℤ)) = 0) ∨
      (n = -j₀ ∧
        ∃ m : ℕ, (∀ k : ℕ, k < m → ξ (j₀ + (k : ℤ)) = 1) ∧ ξ (j₀ + (m : ℤ)) = 0) := by
  have : Fact (1 < p) := ⟨by omega⟩
  rw [mem_image_dilate_iff, singleWaveletSet, Set.mem_union]
  refine or_congr ?_ ?_
  · rw [Set.mem_sdiff, SetLike.mem_coe, mem_singleLambda_iff]
    constructor
    · rintro ⟨hU, hnot⟩
      have hle : -n ≤ j₀ - 1 := by
        by_contra hgt
        have h0 := mem_unitSubgroup_iff.mp hU (j₀ + n) (by omega)
        rw [dilate_apply, add_neg_cancel_right] at h0; exact hne h0
      have hge : j₀ - 1 ≤ -n := by
        by_contra hlt; apply hnot
        refine ⟨hU, 0, fun _ hk ↦ absurd hk (Nat.not_lt_zero _), ?_⟩
        rw [dilate_apply, Nat.cast_zero, zero_add]; exact hmin (1 + -n) (by omega)
      have hn : n = 1 - j₀ := by omega
      subst hn
      refine ⟨rfl, fun ⟨m, h1, h0⟩ ↦ hnot ⟨hU, m, fun k hk ↦ ?_, ?_⟩⟩
      · rw [dilate_apply, show (k : ℤ) + 1 + -(1 - j₀) = j₀ + (k : ℤ) by ring]; exact h1 k hk
      · rw [dilate_apply, show (m : ℤ) + 1 + -(1 - j₀) = j₀ + (m : ℤ) by ring]; exact h0
    · rintro ⟨rfl, hnot⟩
      have hU : dilate p (-(1 - j₀)) ξ ∈ unitSubgroup p :=
        mem_unitSubgroup_iff.mpr fun j hj ↦ by rw [dilate_apply]; exact hmin _ (by omega)
      refine ⟨hU, fun ⟨_, m, h1, h0⟩ ↦ hnot ⟨m, fun k hk ↦ ?_, ?_⟩⟩
      · simpa only [dilate_apply, show (k : ℤ) + 1 + -(1 - j₀) = j₀ + (k : ℤ) by ring] using h1 k hk
      · simpa only [dilate_apply, show (m : ℤ) + 1 + -(1 - j₀) = j₀ + (m : ℤ) by ring] using h0
  · simp only [Set.mem_image, mem_singleLambda_iff]
    constructor
    · rintro ⟨x, ⟨hxU, m, hx1, hx0⟩, hEq⟩
      have hcoord : ∀ j : ℤ, ξ (j - n) = x j + if j = 0 then 1 else 0 := fun j ↦ by
        have h := congr_arg (fun y : LcVilenkinGroup p ↦ y j) hEq
        rw [LcVilenkinGroup.add_apply, hElem_one_apply hp j, dilate_apply, ← sub_eq_add_neg] at h
        exact h.symm
      have h0_eq : ξ (-n) = 1 := by
        have h := hcoord 0
        rwa [zero_sub, mem_unitSubgroup_iff.mp hxU 0 le_rfl, ite_eq_left rfl, zero_add] at h
      have hlt_eq : ∀ j < -n, ξ j = 0 := fun j hj ↦ by
        have h := hcoord (j + n)
        rwa [add_sub_cancel_right, mem_unitSubgroup_iff.mp hxU (j + n) (by omega),
          ite_eq_right_iff.mpr (by omega), add_zero] at h
      have hn : n = -j₀ := by
        rcases lt_trichotomy (-n) j₀ with hlt | heq | hgt
        · exact absurd (hmin (-n) hlt) (by rw [h0_eq]; exact one_ne_zero)
        · omega
        · exact absurd (hlt_eq j₀ hgt) hne
      subst hn; refine ⟨rfl, m + 1, fun k hk ↦ ?_, ?_⟩
      · cases k with
        | zero => simpa using h0_eq
        | succ k =>
          have h := hcoord ((k : ℤ) + 1)
          rw [sub_neg_eq_add, add_comm ((k : ℤ) + 1), ite_eq_right_iff.mpr (by omega),
            add_zero, hx1 k (by omega)] at h
          rwa [Nat.cast_succ]
      · have h := hcoord ((m : ℤ) + 1)
        rw [sub_neg_eq_add, add_comm ((m : ℤ) + 1), ite_eq_right_iff.mpr (by omega),
          add_zero, hx0] at h
        rwa [Nat.cast_succ]
    · rintro ⟨rfl, m, h1, h0⟩
      cases m with
      | zero => rw [Nat.cast_zero, add_zero] at h0; exact absurd h0 hne
      | succ m =>
        refine ⟨dilate p j₀ ξ - hElem p 1, ⟨?_, m, fun k hk ↦ ?_, ?_⟩, by simp⟩
        · rw [mem_unitSubgroup_iff]; intro j hj
          rw [LcVilenkinGroup.sub_apply, dilate_apply, hElem_one_apply hp j]
          rcases lt_or_eq_of_le hj with hlt | rfl
          · rw [ite_eq_right_iff.mpr (by omega), sub_zero]; exact hmin (j + j₀) (by omega)
          · rw [ite_eq_left rfl, zero_add]
            have h10 := h1 0 (Nat.zero_lt_succ m)
            rw [Nat.cast_zero, add_zero] at h10; rw [h10, sub_self]
        · rw [LcVilenkinGroup.sub_apply, dilate_apply, hElem_one_apply hp,
            ite_eq_right_iff.mpr (by omega), sub_zero, add_comm]
          simpa only [Nat.cast_succ] using h1 (k + 1) (Nat.succ_lt_succ hk)
        · rw [LcVilenkinGroup.sub_apply, dilate_apply, hElem_one_apply hp,
            ite_eq_right_iff.mpr (by omega), sub_zero, add_comm]
          simpa only [Nat.cast_succ] using h0

/-- For every integer base $p \ge 2$, $\Omega = (U^* \setminus \Lambda) \cup (\Lambda \oplus
\omega_{[1]})$ is a single wavelet set in $G^*$. -/
theorem isWaveletSet_singleWaveletSet {p : ℕ} (hp : 2 ≤ p) :
    IsWaveletSet p hp (singleWaveletSet p) := by
  rw [isWaveletSet_iff hp (measurableSet_singleWaveletSet p), tilesByDilationAe_iff hp]
  refine ⟨⟨measurableSet_singleWaveletSet p, ?_, ?_⟩,
    (isTranslationCongruent_singleWaveletSet hp).isAeTranslationCongruent_unitSubgroup hp⟩
  · intro n₁ n₂ hne
    refine Disjoint.aedisjoint (Set.disjoint_left.mpr fun ξ h1 h2 ↦ hne ?_)
    have hξ0 : ξ ≠ 0 := fun h0 ↦ zero_notMem_image_dilate_singleWaveletSet hp n₁ (h0 ▸ h1)
    rcases exists_first_nonzero_coord hξ0 with ⟨j₀, hmin, hj₀⟩
    rw [mem_image_dilate_singleWaveletSet_iff hp hmin hj₀] at h1 h2
    rcases h1 with ⟨rfl, hnP⟩ | ⟨rfl, hP⟩ <;> rcases h2 with ⟨rfl, hnP'⟩ | ⟨rfl, hP'⟩
    · rfl
    · exact absurd hP' hnP
    · exact absurd hP hnP'
    · rfl
  · have hunion : (⋃ n : ℤ, dilate p n '' singleWaveletSet p) =
        Set.univ \ {(0 : LcVilenkinGroup p)} := by
      ext ξ
      simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
      refine ⟨fun ⟨n, hmem⟩ h0 ↦ zero_notMem_image_dilate_singleWaveletSet hp n (h0 ▸ hmem),
        fun hne0 ↦ ?_⟩
      rcases exists_first_nonzero_coord hne0 with ⟨j₀, hmin, hj₀⟩
      by_cases hP : ∃ m : ℕ,
          (∀ k : ℕ, k < m → ξ (j₀ + (k : ℤ)) = 1) ∧ ξ (j₀ + (m : ℤ)) = 0
      · exact ⟨-j₀, (mem_image_dilate_singleWaveletSet_iff hp hmin hj₀ _).mpr (Or.inr ⟨rfl, hP⟩)⟩
      · exact ⟨1 - j₀,
          (mem_image_dilate_singleWaveletSet_iff hp hmin hj₀ _).mpr (Or.inl ⟨rfl, hP⟩)⟩
    rw [hunion, eventuallyEqSet_iff]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (lcVilenkinHaar_singleton_zero hp)] with ω hω
    simp [hω]

/-- Explicit generalized scaling set $S = \bigcup_{j=1}^\infty B^{-j}\Omega$ constructed from
`singleWaveletSet p`. -/
def exampleScalingSet (p : ℕ) : Set (LcVilenkinGroup p) :=
  ⋃ j : ℕ, dilate p (-((j : ℤ) + 1)) '' singleWaveletSet p

theorem measurableSet_exampleScalingSet (p : ℕ) : MeasurableSet (exampleScalingSet p) :=
  MeasurableSet.iUnion fun _ ↦ measurableSet_image_dilate _ (measurableSet_singleWaveletSet p)

/-- For every $p \ge 2$, `exampleScalingSet p` is a generalized scaling set in $G^*$. -/
theorem isGeneralizedScalingSet_example {p : ℕ} (hp : 2 ≤ p) :
    IsGeneralizedScalingSet p hp (exampleScalingSet p) :=
  (isGeneralizedScalingSet_iff_exists_isWaveletSet hp (measurableSet_exampleScalingSet p)).mpr
    ⟨singleWaveletSet p, measurableSet_singleWaveletSet p,
      isWaveletSet_singleWaveletSet hp, by rfl⟩

/-! ### 5. Periodized Indicator, Consistency Equation Remark, Theorem 4.6, and Theorem 4.7 -/

/-- The $H^\perp$-periodized indicator $\eta(S, \omega) = \sum_{\alpha \in \mathbb{N}}
\mathbf{1}_S(\omega + h_{[\alpha]})$ (`main.tex:751`). -/
noncomputable def periodizedIndicator (p : ℕ) (S : Set (LcVilenkinGroup p))
    (ω : LcVilenkinGroup p) : ℝ≥0∞ :=
  ∑' α : ℕ, S.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (ω + hElem p α)

theorem periodizedIndicator_def (p : ℕ) (S : Set (LcVilenkinGroup p))
    (ω : LcVilenkinGroup p) :
    periodizedIndicator p S ω =
      ∑' α : ℕ, S.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (ω + hElem p α) := by rfl

theorem measurable_periodizedIndicator {p : ℕ} {S : Set (LcVilenkinGroup p)}
    (hS : MeasurableSet S) :
    Measurable (periodizedIndicator p S) :=
  Measurable.tsum fun _ ↦
    (measurable_const.indicator hS).comp (measurable_id.add measurable_const)

theorem periodizedIndicator_add_hElem {p : ℕ} (hp : 2 ≤ p) (S : Set (LcVilenkinGroup p))
    (ω : LcVilenkinGroup p) (β : ℕ) :
    periodizedIndicator p S (ω + hElem p β) = periodizedIndicator p S ω := by
  rw [periodizedIndicator_def, periodizedIndicator_def, ← (hElemSubEquiv p hp β).tsum_eq]
  congr 1; ext α
  rw [show ω + hElem p β + hElem p (hElemSubEquiv p hp β α) = ω + hElem p α by
    rw [hElem_hElemSubEquiv hp]; abel]

theorem periodizedIndicator_congr_ae {p : ℕ} (hp : 2 ≤ p) {S T : Set (LcVilenkinGroup p)}
    (h : S =ᵐ[lcVilenkinHaar p hp] T) :
    periodizedIndicator p S =ᵐ[lcVilenkinHaar p hp] periodizedIndicator p T := by
  have hind : S.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) =ᵐ[lcVilenkinHaar p hp]
      T.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) := by
    filter_upwards [eventuallyEqSet_iff.mp h] with ω hω
    by_cases hm : ω ∈ T
    · rw [Set.indicator_of_mem (hω.mpr hm), Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem (mt hω.mp hm), Set.indicator_of_notMem hm]
  have hall : ∀ᵐ ω ∂lcVilenkinHaar p hp, ∀ α : ℕ,
      S.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (ω + hElem p α) =
        T.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (ω + hElem p α) :=
    ae_all_iff.mpr fun α ↦
      (measurePreserving_add_right (lcVilenkinHaar p hp)
        (hElem p α)).quasiMeasurePreserving.ae_eq_comp hind
  filter_upwards [hall] with ω hω
  simp only [periodizedIndicator_def, hω]

theorem periodizedIndicator_ne_top_ae_of_measure_ne_top {p : ℕ} (hp : 2 ≤ p)
    {S : Set (LcVilenkinGroup p)} (hS : MeasurableSet S)
    (hfin : lcVilenkinHaar p hp S ≠ ∞) :
    ∀ᵐ ω ∂lcVilenkinHaar p hp, periodizedIndicator p S ω ≠ ∞ := by
  have hlint : ∫⁻ g : Vilenkin.Group (constBase p),
      periodizedIndicator p S (ofVilenkinGroup p g)
        ∂Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp) ≠ ∞ := by
    simp_rw [periodizedIndicator_def]
    rwa [← lcVilenkinHaar_eq_lintegral_tsum hp hS]
  have hae_U : ∀ᵐ g ∂Vilenkin.haarMeasure (constBase p) (fun _ ↦ hp),
      periodizedIndicator p S (ofVilenkinGroup p g) ≠ ∞ :=
    (ae_lt_top ((measurable_periodizedIndicator hS).comp (measurable_ofVilenkinGroup p))
      hlint).mono fun _ h ↦ h.ne
  have hmeas_ne : MeasurableSet {ω : LcVilenkinGroup p | periodizedIndicator p S ω ≠ ∞} :=
    ((measurable_periodizedIndicator hS) (measurableSet_singleton ∞)).compl
  rw [ae_lcVilenkinHaar_iff hp hmeas_ne]
  intro α
  filter_upwards [hae_U] with g hg
  rwa [cosetEmbed_apply, add_comm, periodizedIndicator_add_hElem hp]

/-- Remark (`main.tex:729-736`): consistency equation for a generalized scaling set $S$ and its
associated wavelet set $\Omega = BS \setminus S$. -/
theorem periodizedIndicator_dilate_neg_one_of_isGeneralizedScalingSet {p : ℕ} (hp : 2 ≤ p)
    {S : Set (LcVilenkinGroup p)} (hGS : IsGeneralizedScalingSet p hp S) :
    let Ω := (dilate p 1 '' S) \ S
    ∀ᵐ ω ∂lcVilenkinHaar p hp,
      (∑' α : ℕ, S.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (dilate p (-1) (ω + hElem p α))) =
        (∑' α : ℕ, (⋃ k : ℕ, dilate p (-(k : ℤ)) '' Ω).indicator (1 : LcVilenkinGroup p → ℝ≥0∞)
          (ω + hElem p α)) ∧
      (∑' α : ℕ, (⋃ k : ℕ, dilate p (-(k : ℤ)) '' Ω).indicator (1 : LcVilenkinGroup p → ℝ≥0∞)
          (ω + hElem p α)) =
        ∑' k : ℕ, ∑' α : ℕ,
          (dilate p (-(k : ℤ)) '' Ω).indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (ω + hElem p α) := by
  intro Ω
  have hΩ : MeasurableSet Ω := (measurableSet_image_dilate 1 hGS.1).diff hGS.1
  have haeBS : (dilate p 1 '' S) =ᵐ[lcVilenkinHaar p hp] (⋃ k : ℕ, dilate p (-(k : ℤ)) '' Ω) := by
    rw [← image_dilate_one_iUnion_neg_succ Ω]
    exact image_dilate_ae_eq hp 1 (ae_eq_iUnion_dilate_diff_of_isGeneralizedScalingSet hp hGS)
  obtain ⟨htile, _⟩ := (isWaveletSet_iff hp hΩ).mp hGS.2.2
  obtain ⟨_, hdisj, _⟩ := (tilesByDilationAe_iff hp Ω).mp htile
  have hpair_neg : Pairwise fun k₁ k₂ : ℕ ↦
      AEDisjoint (lcVilenkinHaar p hp)
        (dilate p (-(k₁ : ℤ)) '' Ω) (dilate p (-(k₂ : ℤ)) '' Ω) :=
    fun _ _ hne ↦ hdisj (by omega)
  have hsum_ind : ∀ᵐ x ∂lcVilenkinHaar p hp,
      (∑' k : ℕ, (dilate p (-(k : ℤ)) '' Ω).indicator (1 : LcVilenkinGroup p → ℝ≥0∞) x) =
        (⋃ k : ℕ, dilate p (-(k : ℤ)) '' Ω).indicator (1 : LcVilenkinGroup p → ℝ≥0∞) x :=
    (pairwise_aeDisjoint_and_iUnion_ae_eq_iff_tsum_indicator
      (lcVilenkinHaar p hp) (fun k : ℕ ↦ dilate p (-(k : ℤ)) '' Ω)
      (⋃ k : ℕ, dilate p (-(k : ℤ)) '' Ω)).mp ⟨hpair_neg, by rfl⟩
  have hall_ind : ∀ᵐ ω ∂lcVilenkinHaar p hp, ∀ α : ℕ,
      (∑' k : ℕ, (dilate p (-(k : ℤ)) '' Ω).indicator (1 : LcVilenkinGroup p → ℝ≥0∞)
          (ω + hElem p α)) =
        (⋃ k : ℕ, dilate p (-(k : ℤ)) '' Ω).indicator (1 : LcVilenkinGroup p → ℝ≥0∞)
          (ω + hElem p α) :=
    ae_all_iff.mpr fun α ↦
      (measurePreserving_add_right (lcVilenkinHaar p hp)
        (hElem p α)).quasiMeasurePreserving.ae_eq_comp hsum_ind
  filter_upwards [periodizedIndicator_congr_ae hp haeBS, hall_ind] with ω hω1 hω2
  have hpt : ∀ α : ℕ,
      S.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (dilate p (-1) (ω + hElem p α)) =
        (dilate p 1 '' S).indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (ω + hElem p α) := fun α ↦ by
    rw [indicator_image_dilate]; rfl
  refine ⟨by simp_rw [hpt]; exact hω1, ?_⟩
  calc (∑' α : ℕ, (⋃ k : ℕ, dilate p (-(k : ℤ)) '' Ω).indicator
          (1 : LcVilenkinGroup p → ℝ≥0∞) (ω + hElem p α))
      = ∑' α : ℕ, ∑' k : ℕ, (dilate p (-(k : ℤ)) '' Ω).indicator
          (1 : LcVilenkinGroup p → ℝ≥0∞) (ω + hElem p α) := by
        congr 1; ext α; exact (hω2 α).symm
    _ = ∑' k : ℕ, ∑' α : ℕ, (dilate p (-(k : ℤ)) '' Ω).indicator
          (1 : LcVilenkinGroup p → ℝ≥0∞) (ω + hElem p α) := tsum_comm

/-- Pointwise identity for the periodized indicator across $0.\sigma$ shifts (`main.tex:771-775`):
$\sum_{\sigma = 0}^{p - 1} \eta_S(\omega \oplus 0.\sigma) = \eta_{BS}(B\omega)$. -/
theorem sum_range_periodizedIndicator_add_deltaElem {p : ℕ} (hp : 2 ≤ p)
    (S : Set (LcVilenkinGroup p)) (ω : LcVilenkinGroup p) :
    ∑ σ ∈ Finset.range p, periodizedIndicator p S (ω + deltaElem p (σ : ZMod p)) =
      periodizedIndicator p (dilate p 1 '' S) (dilate p 1 ω) := by
  let e : Fin p × ℕ ≃ ℕ :=
    { toFun := fun q ↦ q.1.1 + p * q.2
      invFun := fun γ ↦ (⟨γ % p, Nat.mod_lt γ (by omega)⟩, γ / p)
      left_inv := fun ⟨⟨σ, hσ⟩, α⟩ ↦ by
        ext
        · dsimp; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hσ]
        · dsimp; rw [mul_comm p α, Nat.add_mul_div_right _ _ (by omega),
            Nat.div_eq_of_lt hσ, zero_add]
      right_inv := fun γ ↦ Nat.mod_add_div γ p }
  rw [periodizedIndicator_def, ← e.tsum_eq,
    tsum_prod (f := fun (σ : Fin p) (α : ℕ) ↦
      (dilate p 1 '' S).indicator (1 : LcVilenkinGroup p → ℝ≥0∞)
        (dilate p 1 ω + hElem p (e (σ, α)))),
    tsum_fintype, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [periodizedIndicator_def]; congr 1; ext α; rw [indicator_image_dilate]
  have harg : dilate p (-1) (dilate p 1 ω + hElem p (σ.1 + p * α)) =
      ω + deltaElem p (σ.1 : ZMod p) + hElem p α := by
    rw [map_add, dilate_neg_apply_dilate, dilate_neg_one_hElem hp]
    have hdiv : (σ.1 + p * α) / p = α := by
      rw [mul_comm p α, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt σ.2, zero_add]
    have hcast : ((σ.1 + p * α : ℕ) : ZMod p) = (σ.1 : ZMod p) := by push_cast; simp
    rw [hdiv, hcast, add_assoc]
  change S.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (ω + deltaElem p (σ.1 : ZMod p) + hElem p α) =
    S.indicator (1 : LcVilenkinGroup p → ℝ≥0∞)
      (dilate p (-1) (dilate p 1 ω + hElem p (σ.1 + p * α)))
  rw [harg]

private theorem periodizedIndicator_dilate_one_ae_eq_add {p : ℕ} (hp : 2 ≤ p)
    {S : Set (LcVilenkinGroup p)}
    (hle : S ≤ᵐ[lcVilenkinHaar p hp] (dilate p 1 '' S)) :
    ∀ᵐ y ∂lcVilenkinHaar p hp,
      periodizedIndicator p (dilate p 1 '' S) y =
        periodizedIndicator p S y + periodizedIndicator p ((dilate p 1 '' S) \ S) y := by
  have hind : ∀ᵐ x ∂lcVilenkinHaar p hp,
      (dilate p 1 '' S).indicator (1 : LcVilenkinGroup p → ℝ≥0∞) x =
        S.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) x +
          ((dilate p 1 '' S) \ S).indicator (1 : LcVilenkinGroup p → ℝ≥0∞) x := by
    filter_upwards [hle] with x hx
    by_cases hS : x ∈ S
    · simp [hS, hx hS]
    · by_cases hBS : x ∈ dilate p 1 '' S <;> simp [hS, hBS]
  have hall : ∀ᵐ y ∂lcVilenkinHaar p hp, ∀ α : ℕ,
      (dilate p 1 '' S).indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (y + hElem p α) =
        S.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (y + hElem p α) +
          ((dilate p 1 '' S) \ S).indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (y + hElem p α) :=
    ae_all_iff.mpr fun α ↦
      (measurePreserving_add_right (lcVilenkinHaar p hp)
        (hElem p α)).quasiMeasurePreserving.ae_eq_comp hind
  filter_upwards [hall] with y hy
  simp only [periodizedIndicator_def, hy, tsum_add]

private theorem image_dilate_mono_ae {p : ℕ} (hp : 2 ≤ p) {S : Set (LcVilenkinGroup p)}
    (hle : S ≤ᵐ[lcVilenkinHaar p hp] (dilate p 1 '' S)) :
    ∀ {j₁ j₂ : ℤ}, j₁ ≤ j₂ →
      (dilate p j₁ '' S) ≤ᵐ[lcVilenkinHaar p hp] (dilate p j₂ '' S) := by
  have hstep : ∀ k : ℕ, S ≤ᵐ[lcVilenkinHaar p hp] (dilate p (k : ℤ) '' S) := fun k ↦ by
    induction k with
    | zero =>
      have h0 : dilate p 0 '' S = S := by ext ω; simp
      rw [Nat.cast_zero, h0]
    | succ k ih =>
      have hcomp : dilate p ((k : ℤ) + 1) '' S = dilate p (k : ℤ) '' (dilate p 1 '' S) := by
        ext ω; simp only [mem_image_dilate_iff, ← dilate_add]
        rw [show -((k : ℤ) + 1) = -1 + -(k : ℤ) by omega]
      exact ih.trans (by rw [Nat.cast_succ, hcomp]; exact image_dilate_ae_le hp (k : ℤ) hle)
  intro j₁ j₂ hle_j
  have hcomp : dilate p j₂ '' S = dilate p j₁ '' (dilate p ((j₂ - j₁).toNat : ℤ) '' S) := by
    ext ω; simp only [mem_image_dilate_iff, ← dilate_add]
    rw [show -j₂ = -((j₂ - j₁).toNat : ℤ) + -j₁ by omega]
  rw [hcomp]; exact image_dilate_ae_le hp j₁ (hstep (j₂ - j₁).toNat)

private theorem pairwise_aeDisjoint_dilate_diff_of_ae_le {p : ℕ} (hp : 2 ≤ p)
    {S : Set (LcVilenkinGroup p)} (hle : S ≤ᵐ[lcVilenkinHaar p hp] (dilate p 1 '' S)) :
    Pairwise fun j₁ j₂ : ℤ ↦
      AEDisjoint (lcVilenkinHaar p hp)
        (dilate p j₁ '' ((dilate p 1 '' S) \ S)) (dilate p j₂ '' ((dilate p 1 '' S) \ S)) := by
  have hlt : ∀ {a b : ℤ}, a < b →
      AEDisjoint (lcVilenkinHaar p hp)
        (dilate p a '' ((dilate p 1 '' S) \ S)) (dilate p b '' ((dilate p 1 '' S) \ S)) := by
    intro a b hab
    rw [AEDisjoint, measure_eq_zero_iff_ae_notMem]
    filter_upwards [image_dilate_mono_ae hp hle (show a + 1 ≤ b by omega)] with ω hω ⟨ha, hb⟩
    rw [mem_image_dilate_iff] at ha hb
    have ha' : ω ∈ dilate p (a + 1) '' S := by
      rw [mem_image_dilate_iff]
      have h1 := (mem_image_dilate_iff 1 S _).mp ha.1
      rwa [← dilate_add, show (-1 : ℤ) + -a = -(a + 1) by ring] at h1
    exact hb.2 ((mem_image_dilate_iff b S ω).mp (hω ha'))
  intro j₁ j₂ hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hlt h
  · exact (hlt h).symm

/-- Characterization of generalized scaling sets via Haar measure, a.e. $B$-expansion,
a.e. indicator convergence $\lim_{k\to\infty}\mathbf{1}_S(B^{-k}\omega) = 1$, and the
periodized shift equation. -/
theorem isGeneralizedScalingSet_iff {p : ℕ} (hp : 2 ≤ p) {S : Set (LcVilenkinGroup p)}
    (hS : MeasurableSet S) :
    IsGeneralizedScalingSet p hp S ↔
      lcVilenkinHaar p hp S = ((p - 1 : ℕ) : ℝ≥0∞)⁻¹ ∧
      S ≤ᵐ[lcVilenkinHaar p hp] (dilate p 1 '' S) ∧
      (∀ᵐ ω ∂lcVilenkinHaar p hp,
        Filter.Tendsto
          (fun k : ℕ ↦ S.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (dilate p (-(k : ℤ)) ω))
          Filter.atTop (𝓝 1)) ∧
      (∀ᵐ ω ∂lcVilenkinHaar p hp,
        ∑ σ ∈ Finset.range p, periodizedIndicator p S (ω + deltaElem p (σ : ZMod p)) =
          periodizedIndicator p S (dilate p 1 ω) + 1) := by
  set Ω := (dilate p 1 '' S) \ S
  have hΩ : MeasurableSet Ω := (measurableSet_image_dilate 1 hS).diff hS
  set T := ⋃ j : ℕ, dilate p (-((j : ℤ) + 1)) '' Ω
  constructor
  · intro hGS
    have haeS : S =ᵐ[lcVilenkinHaar p hp] T :=
      ae_eq_iUnion_dilate_diff_of_isGeneralizedScalingSet hp hGS
    obtain ⟨htile, hcong⟩ := (isWaveletSet_iff hp hΩ).mp hGS.2.2
    obtain ⟨_, _, hcov⟩ := (tilesByDilationAe_iff hp Ω).mp htile
    have hT_le : T ≤ᵐ[lcVilenkinHaar p hp] (dilate p 1 '' T) := ae_of_all _ fun ω hω ↦ by
      rw [image_dilate_one_iUnion_neg_succ, iUnion_dilate_neg_nat_eq_union]; exact Or.inr hω
    have hSleBS : S ≤ᵐ[lcVilenkinHaar p hp] (dilate p 1 '' S) := by
      filter_upwards [eventuallyEqSet_iff.mp haeS, hT_le,
        eventuallyEqSet_iff.mp (image_dilate_ae_eq hp 1 haeS)] with ω h1 h2 h3 hSω
      exact h3.mpr (h2 (h1.mp hSω))
    refine ⟨hGS.2.1, hSleBS, ?_, ?_⟩
    · have hall_ST : ∀ᵐ ω ∂lcVilenkinHaar p hp, ∀ k : ℕ,
          (dilate p (-(k : ℤ)) ω ∈ S ↔ dilate p (-(k : ℤ)) ω ∈ T) :=
        ae_all_iff.mpr fun k ↦
          (quasiMeasurePreserving_dilate hp (-(k : ℤ))).ae (eventuallyEqSet_iff.mp haeS)
      filter_upwards [eventuallyEqSet_iff.mp hcov, hall_ST] with ω hcovω hST
      rcases Set.mem_iUnion.mp (hcovω.mpr trivial) with ⟨n, hn⟩
      refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨(n + 1).toNat, fun k hk ↦ ?_⟩)
      have hmemT : dilate p (-(k : ℤ)) ω ∈ T := by
        refine Set.mem_iUnion.mpr ⟨(k - n - 1).toNat, ?_⟩
        rw [mem_image_dilate_iff, ← dilate_add]
        rw [mem_image_dilate_iff] at hn
        rwa [show -(-(((k - n - 1).toNat : ℤ) + 1)) + -(k : ℤ) = -n by omega]
      dsimp only; rw [Set.indicator_of_mem ((hST k).mpr hmemT)]; rfl
    · have hΩ1 : ∀ᵐ y ∂lcVilenkinHaar p hp, periodizedIndicator p Ω y = 1 :=
        ((isAeTranslationCongruent_unitSubgroup_iff_tsum_indicator_eq_one hp Ω).mp hcong).2
      have hy : ∀ᵐ y ∂lcVilenkinHaar p hp,
          periodizedIndicator p (dilate p 1 '' S) y = periodizedIndicator p S y + 1 := by
        filter_upwards [periodizedIndicator_dilate_one_ae_eq_add hp hSleBS, hΩ1] with y h1 h2
        rw [h1, h2]
      filter_upwards [(quasiMeasurePreserving_dilate hp 1).ae hy] with ω hω
      rw [sum_range_periodizedIndicator_add_deltaElem hp S ω, hω]
  · rintro ⟨hμS, hSleBS, htend, hshift⟩
    refine ⟨hS, hμS, ?_⟩
    rw [isWaveletSet_iff hp hΩ, tilesByDilationAe_iff hp]
    have hμS_fin : lcVilenkinHaar p hp S ≠ ∞ := by
      rw [hμS]; exact ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (by omega))
    have hcong : IsAeTranslationCongruent p hp Ω (unitSubgroup p : Set (LcVilenkinGroup p)) := by
      rw [isAeTranslationCongruent_unitSubgroup_iff_tsum_indicator_eq_one hp]; refine ⟨hΩ, ?_⟩
      have hshift' : ∀ᵐ ω ∂lcVilenkinHaar p hp,
          periodizedIndicator p (dilate p 1 '' S) (dilate p 1 ω) =
            periodizedIndicator p S (dilate p 1 ω) + 1 := by
        filter_upwards [hshift] with ω hω
        rwa [sum_range_periodizedIndicator_add_deltaElem hp S ω] at hω
      have hy1 : ∀ᵐ y ∂lcVilenkinHaar p hp,
          periodizedIndicator p (dilate p 1 '' S) y = periodizedIndicator p S y + 1 := by
        filter_upwards [(quasiMeasurePreserving_dilate hp (-1)).ae hshift'] with y hy
        simpa only [dilate_apply_dilate_neg] using hy
      filter_upwards [hy1, periodizedIndicator_dilate_one_ae_eq_add hp hSleBS,
        periodizedIndicator_ne_top_ae_of_measure_ne_top hp hS hμS_fin] with y h1 h2 hfin_y
      exact (ENNReal.add_right_inj hfin_y).mp (h2.symm.trans h1)
    have hdisj := pairwise_aeDisjoint_dilate_diff_of_ae_le hp hSleBS
    have hμT : lcVilenkinHaar p hp T = ((p - 1 : ℕ) : ℝ≥0∞)⁻¹ :=
      lcVilenkinHaar_iUnion_dilate_neg_succ hp hΩ hdisj (hcong.measure_eq_one_of_unitSubgroup hp)
    have hTleS : T ≤ᵐ[lcVilenkinHaar p hp] S := by
      have h0 : dilate p 0 '' S = S := by ext ω; simp
      have hall_j : ∀ᵐ ω ∂lcVilenkinHaar p hp, ∀ j : ℕ, ω ∈ dilate p (-(j : ℤ)) '' S → ω ∈ S :=
        ae_all_iff.mpr fun j ↦
          (image_dilate_mono_ae hp hSleBS (show -(j : ℤ) ≤ 0 by omega)).mono fun ω hω hmem ↦ by
            simpa only [h0] using hω hmem
      filter_upwards [hall_j] with ω hω hωT
      rcases Set.mem_iUnion.mp hωT with ⟨j, hj⟩
      rw [mem_image_dilate_iff] at hj
      refine hω j (by
        rw [mem_image_dilate_iff, neg_neg]
        have h1 := (mem_image_dilate_iff 1 S _).mp hj.1
        rwa [← dilate_add, show (-1 : ℤ) + -(-((j : ℤ) + 1)) = (j : ℤ) by ring] at h1)
    have hTS_ae : T =ᵐ[lcVilenkinHaar p hp] S :=
      ae_eq_of_ae_le_of_measure_eq (MeasurableSet.iUnion fun _ ↦ measurableSet_image_dilate _ hΩ)
        hS hTleS (hμT.trans hμS.symm)
        (by rw [hμT]; exact ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (by omega)))
    have hcov : (⋃ n : ℤ, dilate p n '' Ω) =ᵐ[lcVilenkinHaar p hp] Set.univ := by
      have hall_TS : ∀ᵐ ω ∂lcVilenkinHaar p hp, ∀ k : ℕ,
          (dilate p (-(k : ℤ)) ω ∈ T ↔ dilate p (-(k : ℤ)) ω ∈ S) :=
        ae_all_iff.mpr fun k ↦
          (quasiMeasurePreserving_dilate hp (-(k : ℤ))).ae (eventuallyEqSet_iff.mp hTS_ae)
      rw [eventuallyEqSet_iff]
      filter_upwards [htend, hall_TS] with ω hlim hTS
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      rcases (hlim.eventually (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr zero_lt_one))).exists with
        ⟨k, hk⟩
      have hmemS : dilate p (-(k : ℤ)) ω ∈ S := by
        by_contra hnot; rw [Set.indicator_of_notMem hnot] at hk; exact lt_irrefl 0 hk
      rcases Set.mem_iUnion.mp ((hTS k).mpr hmemS) with ⟨j, hj⟩
      refine Set.mem_iUnion.mpr ⟨(k : ℤ) - ((j : ℤ) + 1), ?_⟩
      rw [mem_image_dilate_iff] at hj ⊢; rw [← dilate_add] at hj
      rwa [show -((k : ℤ) - ((j : ℤ) + 1)) = -(-((j : ℤ) + 1)) + -(k : ℤ) by ring]
    exact ⟨⟨hΩ, hdisj, hcov⟩, hcong⟩

private theorem continuous_ofVilenkinGroup (p : ℕ) : Continuous (ofVilenkinGroup p) := by
  refine (@continuous_inf_rng _ _ (ofVilenkinGroup p) _
    (TopologicalSpace.induced (projH p) ⊥)
    (TopologicalSpace.induced (toVilenkinGroup p) inferInstance)).mpr ⟨?_, ?_⟩
  · rw [continuous_induced_rng, show projH p ∘ ofVilenkinGroup p = fun _ ↦ 0 from
      funext fun g ↦ projH_eq_zero_of_mem (ofVilenkinGroup_mem_unitSubgroup g)]
    exact @continuous_const _ _ _ ⊥ 0
  · rw [continuous_induced_rng,
      show toVilenkinGroup p ∘ ofVilenkinGroup p = id from funext toVilenkinGroup_ofVilenkinGroup]
    exact continuous_id

private theorem exists_nhdSubgroup_subset_of_mem_nhds_zero {p : ℕ}
    {S : Set (LcVilenkinGroup p)} (hnhds : S ∈ 𝓝 (0 : LcVilenkinGroup p)) :
    ∃ N : ℕ, (nhdSubgroup p (N : ℤ) : Set (LcVilenkinGroup p)) ⊆ S := by
  have hpre : ofVilenkinGroup p ⁻¹' S ∈ 𝓝 (0 : Vilenkin.Group (constBase p)) :=
    (continuous_ofVilenkinGroup p).continuousAt.preimage_mem_nhds (by simpa using hnhds)
  rw [nhds_pi, Filter.mem_pi] at hpre
  rcases hpre with ⟨I, hIfin, t, ht, htS⟩
  set N := hIfin.toFinset.sup id + 1
  refine ⟨N, fun ω hω ↦ ?_⟩
  rw [← ofVilenkinGroup_toVilenkinGroup_of_mem (mem_unitSubgroup_of_mem_nhdSubgroup (by omega) hω)]
  refine htS fun k hk ↦ ?_
  have hkN : k < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) (hIfin.mem_toFinset.mpr hk))
  rw [toVilenkinGroup_apply, mem_nhdSubgroup_iff.mp hω ((k : ℤ) + 1) (by omega)]
  exact mem_of_mem_nhds (ht k)

/-- Sufficient condition for $BS \setminus S$ to be a wavelet set: if a measurable set
$S \subseteq G^*$ of finite Haar measure contains a neighborhood of $0$, is $B^{-1}$-invariant,
and satisfies $1 + \eta_S(\omega) = \sum_{\alpha} \mathbf{1}_S(B^{-1}(\omega + h_{[\alpha]}))$
a.e., then $BS \setminus S$ is a wavelet set. -/
theorem isWaveletSet_diff_of_nhds_zero {p : ℕ} (hp : 2 ≤ p)
    {S : Set (LcVilenkinGroup p)} (hS : MeasurableSet S)
    (hfin : lcVilenkinHaar p hp S ≠ ∞)
    (hnhds : S ∈ 𝓝 (0 : LcVilenkinGroup p))
    (hinv : dilate p (-1) '' S ⊆ S)
    (heq : ∀ᵐ ω ∂lcVilenkinHaar p hp,
      1 + periodizedIndicator p S ω =
        ∑' α : ℕ, S.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (dilate p (-1) (ω + hElem p α))) :
    IsWaveletSet p hp ((dilate p 1 '' S) \ S) := by
  set Ω := (dilate p 1 '' S) \ S
  have hΩ : MeasurableSet Ω := (measurableSet_image_dilate 1 hS).diff hS
  have hSsubBS : S ⊆ dilate p 1 '' S := fun ω hω ↦
    ⟨dilate p (-1) ω, hinv ⟨ω, hω, rfl⟩, dilate_apply_dilate_neg p 1 ω⟩
  have hSleBS : S ≤ᵐ[lcVilenkinHaar p hp] (dilate p 1 '' S) := ae_of_all _ hSsubBS
  rw [isWaveletSet_iff hp hΩ, tilesByDilationAe_iff hp]
  have hcong : IsAeTranslationCongruent p hp Ω (unitSubgroup p : Set (LcVilenkinGroup p)) := by
    rw [isAeTranslationCongruent_unitSubgroup_iff_tsum_indicator_eq_one hp]; refine ⟨hΩ, ?_⟩
    filter_upwards [heq, periodizedIndicator_dilate_one_ae_eq_add hp hSleBS,
      periodizedIndicator_ne_top_ae_of_measure_ne_top hp hS hfin] with ω hω hsplit hfin_ω
    have hpt : (∑' α : ℕ, S.indicator (1 : LcVilenkinGroup p → ℝ≥0∞)
          (dilate p (-1) (ω + hElem p α))) = periodizedIndicator p (dilate p 1 '' S) ω := by
      rw [periodizedIndicator_def]; congr 1; ext α; rw [indicator_image_dilate]; rfl
    rw [hpt, hsplit, add_comm 1] at hω
    exact ((ENNReal.add_right_inj hfin_ω).mp hω).symm
  have hmono : ∀ {a b : ℤ}, a ≤ b → dilate p a '' S ⊆ dilate p b '' S := by
    have hstep : ∀ k : ℕ, S ⊆ dilate p (k : ℤ) '' S := fun k ↦ by
      induction k with
      | zero => intro ω hω; simpa using hω
      | succ k ih =>
        intro ω hω
        have h2 := hSsubBS ((mem_image_dilate_iff _ S ω).mp (ih hω))
        rw [mem_image_dilate_iff] at h2 ⊢; rw [← dilate_add] at h2
        rwa [show -((k + 1 : ℕ) : ℤ) = -1 + -(k : ℤ) by omega]
    intro a b hab ω hω
    rw [mem_image_dilate_iff] at hω ⊢
    have h1 := hstep (b - a).toNat hω
    rw [mem_image_dilate_iff, ← dilate_add] at h1
    rwa [show -b = -((b - a).toNat : ℤ) + -a by omega]
  have hcov : (⋃ n : ℤ, dilate p n '' Ω) =ᵐ[lcVilenkinHaar p hp] Set.univ := by
    rcases exists_nhdSubgroup_subset_of_mem_nhds_zero hnhds with ⟨N, hNS⟩
    have hreach : ∀ ω : LcVilenkinGroup p, ∃ m : ℤ, ω ∈ dilate p m '' S := fun ω ↦ by
      rcases ω.exists_lower_bound with ⟨k₀, hk₀⟩
      refine ⟨(N : ℤ) - k₀ + 1, (mem_image_dilate_iff _ S ω).mpr (hNS ?_)⟩
      exact mem_nhdSubgroup_iff.mpr fun j hj ↦ by
        rw [dilate_apply]; exact hk₀ (j + -((N : ℤ) - k₀ + 1)) (by omega)
    have hcompl_sub : (⋃ n : ℤ, dilate p n '' Ω)ᶜ ⊆ ⋂ n : ℕ, dilate p (-(n : ℤ)) '' S := by
      intro ω hnot; rw [Set.mem_iInter]; intro n; by_contra hnotS
      rcases hreach ω with ⟨m, hm⟩
      have hex : ∃ r : ℕ, ω ∈ dilate p (-(n : ℤ) + (r : ℤ)) '' S :=
        ⟨(m + (n : ℤ)).toNat, hmono (by omega) hm⟩
      classical
      set r₀ := Nat.find hex
      have hr₀_pos : 0 < r₀ := Nat.pos_of_ne_zero fun h0 ↦ by
        have hspec := Nat.find_spec hex
        rw [show Nat.find hex = 0 from h0, Nat.cast_zero, add_zero] at hspec; exact hnotS hspec
      have hmem1 := Nat.find_spec hex
      have hnot0 := Nat.find_min hex (Nat.sub_lt hr₀_pos zero_lt_one)
      apply hnot; refine Set.mem_iUnion.mpr ⟨-(n : ℤ) + ((r₀ - 1 : ℕ) : ℤ), ?_⟩
      rw [mem_image_dilate_iff]
      refine ⟨?_, fun hmem ↦ hnot0 ((mem_image_dilate_iff _ S ω).mpr hmem)⟩
      rw [mem_image_dilate_iff, ← dilate_add]; rw [mem_image_dilate_iff] at hmem1
      rwa [show (-1 : ℤ) + -(-(n : ℤ) + ((r₀ - 1 : ℕ) : ℤ)) = -(-(n : ℤ) + (r₀ : ℤ)) by omega]
    have hzero : lcVilenkinHaar p hp (⋂ n : ℕ, dilate p (-(n : ℤ)) '' S) = 0 := by
      refine ENNReal.eq_zero_of_le_mul_pow (ε := (lcVilenkinHaar p hp S).toNNReal)
        (r := (p : ℝ≥0∞)⁻¹) (ENNReal.inv_lt_one.mpr (Nat.one_lt_cast.mpr (by omega))) fun n ↦ ?_
      rw [ENNReal.coe_toNNReal hfin, mul_comm, ← ENNReal.inv_pow, ← zpow_natCast,
        ← ENNReal.zpow_neg, ← lcVilenkinHaar_image_dilate hp (-(n : ℤ)) hS]
      exact measure_mono (Set.iInter_subset _ n)
    rw [eventuallyEqSet_iff]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_mono_null hcompl_sub hzero)] with ω hω
    exact ⟨fun _ ↦ trivial, fun _ ↦ not_not.mp hω⟩
  exact ⟨⟨hΩ, pairwise_aeDisjoint_dilate_diff_of_ae_le hp hSleBS, hcov⟩, hcong⟩

/-- Under the hypotheses of `isWaveletSet_diff_of_nhds_zero`, $S$ is a generalized scaling set. -/
theorem isGeneralizedScalingSet_of_nhds_zero {p : ℕ} (hp : 2 ≤ p)
    {S : Set (LcVilenkinGroup p)} (hS : MeasurableSet S)
    (hfin : lcVilenkinHaar p hp S ≠ ∞)
    (hnhds : S ∈ 𝓝 (0 : LcVilenkinGroup p))
    (hinv : dilate p (-1) '' S ⊆ S)
    (heq : ∀ᵐ ω ∂lcVilenkinHaar p hp,
      1 + periodizedIndicator p S ω =
        ∑' α : ℕ, S.indicator (1 : LcVilenkinGroup p → ℝ≥0∞) (dilate p (-1) (ω + hElem p α))) :
    IsGeneralizedScalingSet p hp S := by
  have hws := isWaveletSet_diff_of_nhds_zero hp hS hfin hnhds hinv heq
  have hΩ : MeasurableSet ((dilate p 1 '' S) \ S) := (measurableSet_image_dilate 1 hS).diff hS
  have hSsubBS : S ⊆ dilate p 1 '' S := fun ω hω ↦
    ⟨dilate p (-1) ω, hinv ⟨ω, hω, rfl⟩, dilate_apply_dilate_neg p 1 ω⟩
  have hμBS : lcVilenkinHaar p hp ((dilate p 1 '' S) \ S) + lcVilenkinHaar p hp S =
      lcVilenkinHaar p hp (dilate p 1 '' S) := by
    have hsplit : lcVilenkinHaar p hp ((dilate p 1 '' S) \ S) +
        lcVilenkinHaar p hp ((dilate p 1 '' S) ∩ S) = lcVilenkinHaar p hp (dilate p 1 '' S) :=
      measure_sdiff_add_inter (dilate p 1 '' S) hS
    rwa [Set.inter_eq_right.mpr hSsubBS] at hsplit
  rw [lcVilenkinHaar_image_dilate hp 1 hS, zpow_one, hws.measure_eq_one hΩ,
    show (p : ℝ≥0∞) = ((p - 1 : ℕ) : ℝ≥0∞) + 1 by
      exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ p)).symm,
    add_mul, one_mul] at hμBS
  have hprod1 : ((p - 1 : ℕ) : ℝ≥0∞) * lcVilenkinHaar p hp S = 1 :=
    ((ENNReal.add_left_inj hfin).mp hμBS).symm
  refine ⟨hS, ?_, hws⟩
  calc lcVilenkinHaar p hp S
      = ((p - 1 : ℕ) : ℝ≥0∞)⁻¹ * (((p - 1 : ℕ) : ℝ≥0∞) * lcVilenkinHaar p hp S) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega))
          (ENNReal.natCast_ne_top _), one_mul]
    _ = ((p - 1 : ℕ) : ℝ≥0∞)⁻¹ := by rw [hprod1, mul_one]

end Papers.arxiv_2008_06185
