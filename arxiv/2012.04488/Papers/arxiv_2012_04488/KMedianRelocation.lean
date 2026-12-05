module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandeep Silwal, "A Concentration Inequality
   for the Facility Location Problem", arXiv:2012.04488 (v2), https://arxiv.org/abs/2012.04488.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Papers.arxiv_2012_04488.GridAndRegularity

import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# $k$-Median Objective, Regularity, and Relocation Bounds (`Theorem B in \cite{median}`)

This module formalizes the $k$-median objective on $[0, 1]^2 \subseteq \mathbb{R}^2$, attainment
of optimal $k$-median facility sets, Lipschitz/continuity/measurability/integrability regularity,
and the deterministic pigeonhole facility-relocation and ball-density bounds underlying
`Theorem B in \cite{median}` (`main.tex`, lines 155–161) of Sandeep
Silwal, *A Concentration Inequality for the Facility Location Problem* (`arXiv:2012.04488v2`).

## Main declarations

* Definitions & attainment: `IsAdmissibleKMedianSet`, `isAdmissibleKMedianSet_def`,
  `isAdmissibleKMedianSet_iff`, `kMedianSetCost`, `kMedianSetCost_def`, `kMedianSetCost_nonneg`,
  `kMedianCost`, `kMedianCost_def`, `IsOptimalKMedianSet`, `isOptimalKMedianSet_def`,
  `isOptimalKMedianSet_iff`, `exists_isAdmissibleKMedianSet_superset`,
  `exists_isAdmissibleKMedianSet`, `kMedianCost_le_of_isAdmissible`, `exists_isOptimalKMedianSet`.
* Bounds, symmetry & regularity: `kMedianCost_nonneg`, `kMedianCost_le_sqrt_two_mul`,
  `kMedianCost_eq_zero_of_le`, `kMedianCost_comp_equiv`, `abs_kMedianCost_sub_le_sum_norm`,
  `lipschitzWith_kMedianCost`, `continuous_kMedianCost`, `measurable_kMedianCost`,
  `integrable_kMedianCost`.
* Relocation & ball-density bounds: `kMedianCost_le_cons`, `kMedianCost_cons_sub_le_infDist`,
  `exists_relocated_kMedianSet_aux`, `exists_relocated_kMedianSet_cost_le`,
  `kMedianCost_cons_sub_le`, `card_ballIndices_mul_le_of_le_infDist`.

## Source correspondence

* `main.tex` (`arXiv:2012.04488v2`):
  - Section 1 (`Theorem B in \cite{median}`, lines 155–161): $k$-median objective, attainment,
    regularity, and deterministic relocation / ball-density bounds used for the $k$-median
    concentration theorem.

## Formalization Notes

The literal statement of `Theorem B in \cite{median}` (`main.tex`,
lines 158–161) omits the leading factor `2` (or large-deviation threshold $t \ge K \sqrt{n / k}$);
this module provides the deterministic $k$-median foundations (`kMedianCost`, attainment,
regularity, and relocation estimates) used to prove both the all-$t \ge 0$ factor-`2` bound and
the large-deviation factor-`1` bound in `Papers/arxiv-2012.04488/KMedianConcentration.lean`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2012_04488

private lemma norm_sub_triangle (x y z : EuclideanSpace ℝ (Fin 2)) :
    ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
  simpa [sub_add_sub_cancel] using norm_add_le (x - y) (y - z)

/-! ### 1. $k$-Median Objective, Attainment, and Regularity -/

/-- A finite facility set `F` is `k`-median admissible in $[0, 1]^2$ if `F.card = k` and
`↑F ⊆ unitSquare`. -/
def IsAdmissibleKMedianSet (k : ℕ) (F : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  F.card = k ∧ (↑F : Set (EuclideanSpace ℝ (Fin 2))) ⊆ unitSquare

/-- Definitional unfolding of `IsAdmissibleKMedianSet`. -/
theorem isAdmissibleKMedianSet_def (k : ℕ) (F : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsAdmissibleKMedianSet k F ↔
      F.card = k ∧ (↑F : Set (EuclideanSpace ℝ (Fin 2))) ⊆ unitSquare := Iff.rfl

/-- Characterization of `IsAdmissibleKMedianSet`. -/
@[simp, grind =]
theorem isAdmissibleKMedianSet_iff {k : ℕ} {F : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsAdmissibleKMedianSet k F ↔
      F.card = k ∧ (↑F : Set (EuclideanSpace ℝ (Fin 2))) ⊆ unitSquare := Iff.rfl

/-- The $k$-median assignment cost $\sum_{i=1}^n \mathrm{dist}(X_i, F)$ for a configuration
`X` and finite facility set `F`. -/
noncomputable def kMedianSetCost {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin 2))
    (F : Finset (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  ∑ i : Fin n, Metric.infDist (X i) (↑F : Set (EuclideanSpace ℝ (Fin 2)))

/-- Definitional unfolding of `kMedianSetCost`. -/
theorem kMedianSetCost_def {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin 2))
    (F : Finset (EuclideanSpace ℝ (Fin 2))) :
    kMedianSetCost X F =
      ∑ i : Fin n, Metric.infDist (X i) (↑F : Set (EuclideanSpace ℝ (Fin 2))) := by rfl

/-- Nonnegativity of `kMedianSetCost`. -/
theorem kMedianSetCost_nonneg {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin 2))
    (F : Finset (EuclideanSpace ℝ (Fin 2))) : 0 ≤ kMedianSetCost X F :=
  Finset.sum_nonneg fun _ _ ↦ Metric.infDist_nonneg

/-- Optimal $k$-median cost $\inf_{|F|=k,\, F \subseteq [0,1]^2} \sum_{i=1}^n \mathrm{dist}(X_i, F)$
for an $n$-tuple `X`. -/
noncomputable def kMedianCost (k : ℕ) {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sInf (kMedianSetCost X '' {F | IsAdmissibleKMedianSet k F})

/-- Definitional unfolding of `kMedianCost`. -/
theorem kMedianCost_def (k : ℕ) {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin 2)) :
    kMedianCost k X = sInf (kMedianSetCost X '' {F | IsAdmissibleKMedianSet k F}) := by rfl

/-- Predicate stating that `F` is an optimal $k$-median set for `X`. -/
def IsOptimalKMedianSet (k : ℕ) {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin 2))
    (F : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  IsAdmissibleKMedianSet k F ∧ kMedianSetCost X F = kMedianCost k X

/-- Definitional unfolding of `IsOptimalKMedianSet`. -/
theorem isOptimalKMedianSet_def (k : ℕ) {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin 2))
    (F : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsOptimalKMedianSet k X F ↔
      IsAdmissibleKMedianSet k F ∧ kMedianSetCost X F = kMedianCost k X := Iff.rfl

/-- Characterization of `IsOptimalKMedianSet`. -/
@[simp, grind =]
theorem isOptimalKMedianSet_iff {k n : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin 2)}
    {F : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsOptimalKMedianSet k X F ↔
      IsAdmissibleKMedianSet k F ∧ kMedianSetCost X F = kMedianCost k X := Iff.rfl

/-- Any finite subset `F₀ ⊆ unitSquare` of cardinality at most `k` extends to an admissible
$k$-median set `F ⊇ F₀`. -/
theorem exists_isAdmissibleKMedianSet_superset {k : ℕ}
    {F₀ : Finset (EuclideanSpace ℝ (Fin 2))}
    (hF₀_sub : (↑F₀ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ unitSquare)
    (hF₀_card : F₀.card ≤ k) :
    ∃ F, F₀ ⊆ F ∧ IsAdmissibleKMedianSet k F := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hF₀_empty : F₀ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hF₀_card)
    subst hF₀_empty; exact ⟨∅, Finset.Subset.refl _, rfl, by simp⟩
  · let M := k + F₀.card
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    let f : Fin M → EuclideanSpace ℝ (Fin 2) := fun j ↦
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(j.1 : ℝ) / (M : ℝ), 0]
    have hf_inj : Function.Injective f := fun j₁ j₂ h ↦ by
      have h0 : (f j₁) 0 = (f j₂) 0 := congrArg (fun p ↦ p 0) h
      change (j₁.1 : ℝ) / (M : ℝ) = (j₂.1 : ℝ) / (M : ℝ) at h0
      exact Fin.ext (by exact_mod_cast (div_left_inj₀ hM_pos.ne').mp h0)
    have hf_mem : ∀ j : Fin M, f j ∈ unitSquare := fun j ↦ by
      rw [mem_unitSquare_iff]; intro i; fin_cases i
      · change (j.1 : ℝ) / (M : ℝ) ∈ Set.Icc (0 : ℝ) 1
        exact ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast j.2.le)⟩
      · change (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1; exact ⟨le_rfl, zero_le_one⟩
    let pts : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image f
    have hpts_card : pts.card = M := by
      rw [Finset.card_image_of_injective Finset.univ hf_inj, Finset.card_univ, Fintype.card_fin]
    have hpts_sub : pts ⊆ (pts \ F₀) ∪ F₀ := fun p hp ↦ by
      by_cases hpF : p ∈ F₀ <;> simp [hp, hpF]
    have hle_sum : pts.card ≤ (pts \ F₀).card + F₀.card :=
      (Finset.card_le_card hpts_sub).trans (Finset.card_union_le _ _)
    have hdiff_ge : k - F₀.card ≤ (pts \ F₀).card := by omega
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hdiff_ge
    have hdisj : Disjoint F₀ T :=
      Finset.disjoint_left.mpr fun p hpF hpT ↦ (Finset.mem_sdiff.mp (hT_sub hpT)).2 hpF
    refine ⟨F₀ ∪ T, Finset.subset_union_left, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, hT_card]; omega
    · intro p hp
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hp) with hp0 | hpT
      · exact hF₀_sub (Finset.mem_coe.mpr hp0)
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp (hT_sub hpT)).1
        exact hf_mem j

/-- For every `k : ℕ`, there exists an admissible $k$-median set in `unitSquare`. -/
theorem exists_isAdmissibleKMedianSet (k : ℕ) :
    ∃ F, IsAdmissibleKMedianSet k F :=
  let ⟨F, _, hF⟩ := exists_isAdmissibleKMedianSet_superset (k := k) (F₀ := ∅) (by simp) (by simp)
  ⟨F, hF⟩

private lemma bddBelow_kMedianSetCost_image (k : ℕ) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin 2)) :
    BddBelow (kMedianSetCost X '' {F | IsAdmissibleKMedianSet k F}) :=
  ⟨0, by rintro _ ⟨F, _, rfl⟩; exact kMedianSetCost_nonneg X F⟩

private lemma nonempty_kMedianSetCost_image (k : ℕ) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin 2)) :
    (kMedianSetCost X '' {F | IsAdmissibleKMedianSet k F}).Nonempty :=
  let ⟨F, hF⟩ := exists_isAdmissibleKMedianSet k
  ⟨kMedianSetCost X F, F, hF, rfl⟩

/-- `kMedianCost k X` is bounded above by `kMedianSetCost X F` for every admissible `F`. -/
theorem kMedianCost_le_of_isAdmissible {k n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin 2))
    {F : Finset (EuclideanSpace ℝ (Fin 2))} (hF : IsAdmissibleKMedianSet k F) :
    kMedianCost k X ≤ kMedianSetCost X F :=
  csInf_le (bddBelow_kMedianSetCost_image k X) ⟨F, hF, rfl⟩

/-- For every `k > 0` and every `X`, there exists an optimal $k$-median set in `unitSquare`. -/
theorem exists_isOptimalKMedianSet {k n : ℕ} (hk : 0 < k)
    (X : Fin n → EuclideanSpace ℝ (Fin 2)) :
    ∃ F, IsOptimalKMedianSet k X F := by
  classical
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  let tupleCost : (Fin k → EuclideanSpace ℝ (Fin 2)) → ℝ := fun Φ ↦
    ∑ i : Fin n, Finset.univ.inf' Finset.univ_nonempty (fun j : Fin k ↦ ‖X i - Φ j‖)
  have hcont : Continuous tupleCost := by dsimp only [tupleCost]; fun_prop
  have hKpi : IsCompact (Set.univ.pi fun _ : Fin k ↦ unitSquare) :=
    isCompact_univ_pi fun _ ↦ isCompact_unitSquare
  have hKne : (Set.univ.pi fun _ : Fin k ↦ unitSquare).Nonempty :=
    ⟨fun _ ↦ 0, fun _ _ ↦ zero_mem_unitSquare⟩
  obtain ⟨Φ, hΦ_mem, hΦ_min⟩ := hKpi.exists_isMinOn hKne hcont.continuousOn
  let F₀ : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image Φ
  have hF₀_ne : F₀.Nonempty := Finset.univ_nonempty.image Φ
  have hF₀_sub : (↑F₀ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ unitSquare := fun p hp ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    exact hΦ_mem j (Set.mem_univ j)
  have hF₀_card : F₀.card ≤ k := Finset.card_image_le.trans_eq (Fintype.card_fin k)
  obtain ⟨Fstar, hF₀_Fstar, hFstar_adm⟩ := exists_isAdmissibleKMedianSet_superset hF₀_sub hF₀_card
  have hF₀_eq : kMedianSetCost X F₀ = tupleCost Φ := by
    rw [kMedianSetCost_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [infDist_coe_eq_inf' hF₀_ne, Finset.inf'_image]; rfl
  have hFstar_le : kMedianSetCost X Fstar ≤ tupleCost Φ := by
    rw [← hF₀_eq, kMedianSetCost_def, kMedianSetCost_def]
    exact Finset.sum_le_sum fun i _ ↦ infDist_le_infDist_of_subset hF₀_ne hF₀_Fstar (X i)
  have hle_all : ∀ F, IsAdmissibleKMedianSet k F → kMedianSetCost X Fstar ≤ kMedianSetCost X F := by
    intro F hF
    let e : Fin k ≃ F := Fintype.equivOfCardEq (by simp [Fintype.card_coe, hF.1])
    let Ψ : Fin k → EuclideanSpace ℝ (Fin 2) := fun j ↦ (e j).1
    have hΨ_mem : Ψ ∈ Set.univ.pi (fun _ : Fin k ↦ unitSquare) := fun j _ ↦ hF.2 (e j).2
    have hF_ne : F.Nonempty := Finset.card_pos.mp (by rw [hF.1]; exact hk)
    have hΨ_cost : tupleCost Ψ = kMedianSetCost X F := by
      dsimp only [tupleCost]; rw [kMedianSetCost_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [infDist_coe_eq_inf' hF_ne]
      refine le_antisymm
        (Finset.le_inf' hF_ne _ fun f hf ↦ ?_)
        (Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ Finset.inf'_le _ (e j).2)
      have hle := Finset.inf'_le (s := Finset.univ) (f := fun j : Fin k ↦ ‖X i - Ψ j‖)
        (Finset.mem_univ (e.symm ⟨f, hf⟩))
      simpa only [Ψ, Equiv.apply_symm_apply] using hle
    exact hFstar_le.trans ((isMinOn_iff.mp hΦ_min Ψ hΨ_mem).trans_eq hΨ_cost)
  refine ⟨Fstar, hFstar_adm, le_antisymm ?_ (kMedianCost_le_of_isAdmissible X hFstar_adm)⟩
  exact le_csInf (nonempty_kMedianSetCost_image k X) fun _ ⟨F, hF, hEq⟩ ↦ hEq ▸ hle_all F hF

/-- Nonnegativity of `kMedianCost`. -/
theorem kMedianCost_nonneg (k : ℕ) {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ kMedianCost k X :=
  le_csInf (nonempty_kMedianSetCost_image k X) fun _ ⟨F, _, hEq⟩ ↦ hEq ▸ kMedianSetCost_nonneg X F

/-- When `0 < k` and every point of `X` lies in `unitSquare`, `kMedianCost k X ≤ n * √2`. -/
theorem kMedianCost_le_sqrt_two_mul {k n : ℕ} (hk : 0 < k)
    {X : Fin n → EuclideanSpace ℝ (Fin 2)} (hX : ∀ i, X i ∈ unitSquare) :
    kMedianCost k X ≤ (n : ℝ) * Real.sqrt 2 := by
  obtain ⟨F, hF⟩ := exists_isAdmissibleKMedianSet k
  obtain ⟨f₀, hf₀⟩ := Finset.card_pos.mp (by rw [hF.1]; exact hk)
  refine (kMedianCost_le_of_isAdmissible X hF).trans ?_
  rw [kMedianSetCost_def]
  calc ∑ i : Fin n, Metric.infDist (X i) (↑F : Set (EuclideanSpace ℝ (Fin 2)))
      ≤ ∑ _i : Fin n, Real.sqrt 2 := Finset.sum_le_sum fun i _ ↦
          (infDist_le_norm_sub_of_mem hf₀ (X i)).trans
            (dist_le_sqrt_two_of_mem_unitSquare (hX i) (hF.2 (Finset.mem_coe.mpr hf₀)))
    _ = (n : ℝ) * Real.sqrt 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- When `n ≤ k` and every point of `X` lies in `unitSquare`, `kMedianCost k X = 0`. -/
theorem kMedianCost_eq_zero_of_le {k n : ℕ} (hkn : n ≤ k)
    {X : Fin n → EuclideanSpace ℝ (Fin 2)} (hX : ∀ i, X i ∈ unitSquare) :
    kMedianCost k X = 0 := by
  classical
  let F₀ : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image X
  have hF₀_sub : (↑F₀ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ unitSquare := fun p hp ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    exact hX i
  obtain ⟨F, hF₀_F, hF⟩ := exists_isAdmissibleKMedianSet_superset hF₀_sub
    ((Finset.card_image_le.trans_eq (Fintype.card_fin n)).trans hkn)
  have hzero : kMedianSetCost X F = 0 := by
    rw [kMedianSetCost_def]
    refine Finset.sum_eq_zero fun i _ ↦ le_antisymm ?_ Metric.infDist_nonneg
    exact (infDist_le_norm_sub_of_mem (hF₀_F (Finset.mem_image_of_mem X (Finset.mem_univ i)))
      (X i)).trans (by simp)
  exact le_antisymm ((kMedianCost_le_of_isAdmissible X hF).trans_eq hzero) (kMedianCost_nonneg k X)

/-- Permutation invariance of `kMedianCost k`. -/
theorem kMedianCost_comp_equiv {k n m : ℕ} (e : Fin n ≃ Fin m)
    (X : Fin m → EuclideanSpace ℝ (Fin 2)) :
    kMedianCost k (X ∘ e) = kMedianCost k X := by
  have hset : ∀ F : Finset (EuclideanSpace ℝ (Fin 2)),
      kMedianSetCost (X ∘ e) F = kMedianSetCost X F := fun F ↦ by
    rw [kMedianSetCost_def, kMedianSetCost_def]
    exact Equiv.sum_comp e (fun i ↦ Metric.infDist (X i) (↑F : Set (EuclideanSpace ℝ (Fin 2))))
  rw [kMedianCost_def, kMedianCost_def]; simp_rw [hset]

private lemma kMedianCost_le_add_sum_norm {k n : ℕ} (X Y : Fin n → EuclideanSpace ℝ (Fin 2)) :
    kMedianCost k X ≤ kMedianCost k Y + ∑ i : Fin n, ‖X i - Y i‖ := by
  rw [kMedianCost_def (X := Y)]
  have hle : kMedianCost k X - ∑ i : Fin n, ‖X i - Y i‖ ≤
      sInf (kMedianSetCost Y '' {F | IsAdmissibleKMedianSet k F}) := by
    refine le_csInf (nonempty_kMedianSetCost_image k Y) ?_
    rintro _ ⟨F, hF, rfl⟩
    have hFX := kMedianCost_le_of_isAdmissible X hF
    have hcost : kMedianSetCost X F ≤ kMedianSetCost Y F + ∑ i : Fin n, ‖X i - Y i‖ := by
      rw [kMedianSetCost_def, kMedianSetCost_def, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simpa only [dist_eq_norm] using
        Metric.infDist_le_infDist_add_dist (x := X i) (y := Y i) (s := (↑F : Set _))
    linarith
  linarith

/-- Symmetric Lipschitz bound for `kMedianCost`. -/
theorem abs_kMedianCost_sub_le_sum_norm {k n : ℕ}
    (X Y : Fin n → EuclideanSpace ℝ (Fin 2)) :
    |kMedianCost k X - kMedianCost k Y| ≤ ∑ i : Fin n, ‖X i - Y i‖ := by
  rw [abs_sub_le_iff]
  refine ⟨by linarith [kMedianCost_le_add_sum_norm (k := k) X Y], ?_⟩
  have hYX := kMedianCost_le_add_sum_norm (k := k) Y X
  have hrev : ∑ i : Fin n, ‖Y i - X i‖ = ∑ i : Fin n, ‖X i - Y i‖ :=
    Finset.sum_congr rfl fun i _ ↦ norm_sub_rev (Y i) (X i)
  linarith

/-- `kMedianCost k` is `n`-Lipschitz on `Fin n → EuclideanSpace ℝ (Fin 2)`. -/
theorem lipschitzWith_kMedianCost (k n : ℕ) :
    LipschitzWith (n : ℝ≥0) (kMedianCost k (n := n)) := by
  refine LipschitzWith.of_dist_le_mul fun X Y ↦ ?_
  rw [Real.dist_eq]
  refine (abs_kMedianCost_sub_le_sum_norm X Y).trans ?_
  calc ∑ i : Fin n, ‖X i - Y i‖
      ≤ ∑ _i : Fin n, dist X Y := Finset.sum_le_sum fun i _ ↦ by
          rw [← dist_eq_norm]; exact dist_le_pi_dist X Y i
    _ = (n : ℝ) * dist X Y := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Continuity of `kMedianCost k`. -/
theorem continuous_kMedianCost (k n : ℕ) :
    Continuous (kMedianCost k (n := n)) :=
  (lipschitzWith_kMedianCost k n).continuous

/-- Borel measurability of `kMedianCost k`. -/
theorem measurable_kMedianCost (k n : ℕ) :
    Measurable (kMedianCost k (n := n)) :=
  (continuous_kMedianCost k n).measurable

/-- Integrability of `kMedianCost k` under `uniformSampleMeasure n`. -/
theorem integrable_kMedianCost (k n : ℕ) :
    Integrable (kMedianCost k (n := n)) (uniformSampleMeasure n) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hEq : (kMedianCost 0 (n := n)) = fun _ ↦ (0 : ℝ) := funext fun X ↦ by
      have hle := kMedianCost_le_of_isAdmissible X (F := ∅) ⟨rfl, by simp⟩
      simp only [kMedianSetCost_def, Finset.coe_empty, Metric.infDist_empty,
        Finset.sum_const_zero] at hle
      exact le_antisymm hle (kMedianCost_nonneg 0 X)
    rw [hEq]; exact integrable_const 0
  · refine Integrable.of_bound (measurable_kMedianCost k n).aestronglyMeasurable
      ((n : ℝ) * Real.sqrt 2) ?_
    filter_upwards [ae_forall_mem_unitSquare_uniformSampleMeasure n] with X hX
    rw [Real.norm_eq_abs, abs_of_nonneg (kMedianCost_nonneg k X)]
    exact kMedianCost_le_sqrt_two_mul hk hX

/-! ### 2. Deterministic Relocation and Ball-Lower-Bound Lemmas -/

/-- Prepending a point `x` cannot decrease `kMedianCost k`. -/
theorem kMedianCost_le_cons (k : ℕ) {s : ℕ} (x : EuclideanSpace ℝ (Fin 2))
    (S : Fin s → EuclideanSpace ℝ (Fin 2)) :
    kMedianCost k S ≤ kMedianCost k (Fin.cons x S) := by
  refine le_csInf (nonempty_kMedianSetCost_image k (Fin.cons x S)) ?_
  rintro _ ⟨F, hF, rfl⟩
  refine (kMedianCost_le_of_isAdmissible S hF).trans ?_
  rw [kMedianSetCost_def, kMedianSetCost_def, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  linarith [Metric.infDist_nonneg (x := x) (s := (↑F : Set (EuclideanSpace ℝ (Fin 2))))]

/-- Inserting `x` adds at most `Metric.infDist x F_S` when `F_S` is optimal for `S`. -/
theorem kMedianCost_cons_sub_le_infDist {k s : ℕ} {S : Fin s → EuclideanSpace ℝ (Fin 2)}
    {F_S : Finset (EuclideanSpace ℝ (Fin 2))} (hFS : IsOptimalKMedianSet k S F_S)
    (x : EuclideanSpace ℝ (Fin 2)) :
    kMedianCost k (Fin.cons x S) - kMedianCost k S ≤
      Metric.infDist x (↑F_S : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hle : kMedianCost k (Fin.cons x S) ≤ kMedianSetCost (Fin.cons x S) F_S :=
    kMedianCost_le_of_isAdmissible (Fin.cons x S) hFS.1
  rw [kMedianSetCost_def, Fin.sum_univ_succ] at hle
  simp only [Fin.cons_zero, Fin.cons_succ] at hle
  rw [← kMedianSetCost_def S F_S, hFS.2] at hle
  linarith

private lemma relocate_erase_add_cost_le {k s : ℕ} (_hk : 0 < k)
    {S : Fin s → EuclideanSpace ℝ (Fin 2)} {F_S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hFS : IsOptimalKMedianSet k S F_S) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitSquare)
    (hx_not : x ∉ F_S) (r : ℝ) {f_a f_b : EuclideanSpace ℝ (Fin 2)} (hfa : f_a ∈ F_S)
    (hfb : f_b ∈ F_S) (hab : f_a ≠ f_b) (π : Fin s → EuclideanSpace ℝ (Fin 2))
    (hπ : ∀ j, π j ∈ F_S ∧ ‖S j - π j‖ = Metric.infDist (S j) (↑F_S : Set _)) :
    let F' := insert x (F_S.erase f_a)
    IsAdmissibleKMedianSet k F' ∧ x ∈ F' ∧
      kMedianSetCost S F' ≤ kMedianCost k S +
        ((Finset.univ.filter (fun j : Fin s ↦ π j = f_a)).card : ℝ) * ‖f_a - f_b‖ -
        ∑ j ∈ ballIndices S x r, (Metric.infDist (S j) (↑F_S : Set _) - r) := by
  classical
  dsimp only
  let F' := insert x (F_S.erase f_a)
  have hx_not' : x ∉ F_S.erase f_a := fun h ↦ hx_not (Finset.mem_of_mem_erase h)
  have hF'_adm : IsAdmissibleKMedianSet k F' := by
    refine ⟨?_, fun f hf ↦ ?_⟩
    · rw [Finset.card_insert_of_notMem hx_not', Finset.card_erase_of_mem hfa, hFS.1.1]; omega
    · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hf) with rfl | hf'
      · exact hx
      · exact hFS.1.2 (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hf'))
  have hfb' : f_b ∈ F' := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hfb⟩)
  let B := ballIndices S x r
  let A := Finset.univ.filter (fun j : Fin s ↦ π j = f_a)
  have hB_sum : ∑ j ∈ B, Metric.infDist (S j) (↑F' : Set _) ≤
      ∑ j ∈ B, Metric.infDist (S j) (↑F_S : Set _) -
        ∑ j ∈ B, (Metric.infDist (S j) (↑F_S : Set _) - r) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_dist : ‖x - S j‖ ≤ r := mem_ballIndices_iff.mp hj
    have hinf : Metric.infDist (S j) (↑F' : Set _) ≤ r :=
      (infDist_le_norm_sub_of_mem (Finset.mem_insert_self x _) (S j)).trans
        (by rwa [norm_sub_rev])
    linarith
  have hrest_sum : ∑ j ∈ Finset.univ \ B, Metric.infDist (S j) (↑F' : Set _) ≤
      ∑ j ∈ Finset.univ \ B, Metric.infDist (S j) (↑F_S : Set _) +
        (A.card : ℝ) * ‖f_a - f_b‖ := by
    have hpt : ∀ j ∈ Finset.univ \ B, Metric.infDist (S j) (↑F' : Set _) ≤
        Metric.infDist (S j) (↑F_S : Set _) + if j ∈ A then ‖f_a - f_b‖ else 0 := fun j _ ↦ by
      by_cases hjA : j ∈ A
      · have hpi : π j = f_a := (Finset.mem_filter.mp hjA).2
        have h1 : Metric.infDist (S j) (↑F' : Set _) ≤ ‖S j - f_b‖ :=
          infDist_le_norm_sub_of_mem hfb' (S j)
        have htri := norm_sub_triangle (S j) f_a f_b
        have h2 : ‖S j - f_a‖ = Metric.infDist (S j) (↑F_S : Set _) := by rw [← hpi]; exact (hπ j).2
        rw [ite_eq_left_iff.mpr fun h ↦ (h hjA).elim]; linarith
      · have hne : π j ≠ f_a := fun heq ↦ hjA (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩)
        have hmem : π j ∈ F' := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, (hπ j).1⟩)
        rw [ite_eq_right_iff.mpr fun h ↦ (hjA h).elim, add_zero]
        exact (infDist_le_norm_sub_of_mem hmem (S j)).trans_eq (hπ j).2
    have hsum1 := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib] at hsum1
    have hsum2 : ∑ j ∈ Finset.univ \ B, (if j ∈ A then ‖f_a - f_b‖ else 0) ≤
        (A.card : ℝ) * ‖f_a - f_b‖ := by
      calc ∑ j ∈ Finset.univ \ B, (if j ∈ A then ‖f_a - f_b‖ else 0)
          ≤ ∑ j : Fin s, (if j ∈ A then ‖f_a - f_b‖ else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ by
              split_ifs <;> positivity
        _ = ∑ _j ∈ A, ‖f_a - f_b‖ := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        _ = (A.card : ℝ) * ‖f_a - f_b‖ := by rw [Finset.sum_const, nsmul_eq_mul]
    linarith
  have hsplit' := Finset.sum_sdiff (s₁ := B) (s₂ := Finset.univ)
    (f := fun j : Fin s ↦ Metric.infDist (S j) (↑F' : Set _)) (Finset.subset_univ B)
  have hsplitS := Finset.sum_sdiff (s₁ := B) (s₂ := Finset.univ)
    (f := fun j : Fin s ↦ Metric.infDist (S j) (↑F_S : Set _)) (Finset.subset_univ B)
  refine ⟨hF'_adm, Finset.mem_insert_self x _, ?_⟩
  change kMedianSetCost S F' ≤ _
  rw [kMedianSetCost_def, ← hsplit', ← hFS.2, kMedianSetCost_def, ← hsplitS]
  linarith

private lemma relocate_k_one {s : ℕ} {S : Fin s → EuclideanSpace ℝ (Fin 2)}
    (hS : ∀ j, S j ∈ unitSquare) {F_S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hFS : IsOptimalKMedianSet 1 S F_S) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitSquare)
    (r : ℝ) :
    ∃ F', IsAdmissibleKMedianSet 1 F' ∧ x ∈ F' ∧
      kMedianSetCost S F' ≤ kMedianCost 1 S + 8 * ((s : ℝ) + 1) / ((1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) -
        ∑ j ∈ ballIndices S x r, (Metric.infDist (S j) (↑F_S : Set _) - r) := by
  refine ⟨{x}, ⟨rfl, fun p hp ↦ by
      simp only [Finset.mem_coe, Finset.mem_singleton] at hp; rwa [hp]⟩,
    Finset.mem_singleton_self x, ?_⟩
  let B := ballIndices S x r
  have hB_sum : ∑ j ∈ B, Metric.infDist (S j) (↑({x} : Finset _) : Set _) ≤
      ∑ j ∈ B, Metric.infDist (S j) (↑F_S : Set _) -
        ∑ j ∈ B, (Metric.infDist (S j) (↑F_S : Set _) - r) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_dist : ‖x - S j‖ ≤ r := mem_ballIndices_iff.mp hj
    have hinf : Metric.infDist (S j) (↑({x} : Finset _) : Set _) ≤ r :=
      (infDist_le_norm_sub_of_mem (Finset.mem_singleton_self x) (S j)).trans
        (by rwa [norm_sub_rev])
    linarith
  have hrest_sum : ∑ j ∈ Finset.univ \ B, Metric.infDist (S j) (↑({x} : Finset _) : Set _) ≤
      ∑ j ∈ Finset.univ \ B, Metric.infDist (S j) (↑F_S : Set _) + (s : ℝ) * Real.sqrt 2 := by
    calc ∑ j ∈ Finset.univ \ B, Metric.infDist (S j) (↑({x} : Finset _) : Set _)
        ≤ ∑ _j ∈ Finset.univ \ B, Real.sqrt 2 := Finset.sum_le_sum fun j _ ↦
            (infDist_le_norm_sub_of_mem (Finset.mem_singleton_self x) (S j)).trans
              (dist_le_sqrt_two_of_mem_unitSquare (hS j) hx)
      _ = ((Finset.univ \ B).card : ℝ) * Real.sqrt 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (s : ℝ) * Real.sqrt 2 := mul_le_mul_of_nonneg_right (by
            exact_mod_cast (Finset.card_le_univ (Finset.univ \ B)).trans_eq (Fintype.card_fin s))
            (Real.sqrt_nonneg 2)
      _ ≤ ∑ j ∈ Finset.univ \ B, Metric.infDist (S j) (↑F_S : Set _) + (s : ℝ) * Real.sqrt 2 := by
          linarith [Finset.sum_nonneg (s := Finset.univ \ B)
            (fun j _ ↦ Metric.infDist_nonneg (x := S j) (s := (↑F_S : Set _)))]
  have hsqrt2_le : Real.sqrt 2 ≤ 8 := by
    calc Real.sqrt 2 ≤ Real.sqrt (8 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 8 := Real.sqrt_sq (by norm_num)
  have h8 : (s : ℝ) * Real.sqrt 2 ≤ 8 * ((s : ℝ) + 1) / ((1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
    simp only [Nat.cast_one, Real.one_rpow, div_one]; nlinarith [Nat.cast_nonneg (α := ℝ) s]
  have hsplit' := Finset.sum_sdiff (s₁ := B) (s₂ := Finset.univ)
    (f := fun j : Fin s ↦ Metric.infDist (S j) (↑({x} : Finset _) : Set _))
    (Finset.subset_univ B)
  have hsplitS := Finset.sum_sdiff (s₁ := B) (s₂ := Finset.univ)
    (f := fun j : Fin s ↦ Metric.infDist (S j) (↑F_S : Set _)) (Finset.subset_univ B)
  rw [kMedianSetCost_def, ← hsplit', ← hFS.2, kMedianSetCost_def, ← hsplitS]; linarith

private lemma relocate_k_two {s : ℕ} {S : Fin s → EuclideanSpace ℝ (Fin 2)}
    {F_S : Finset (EuclideanSpace ℝ (Fin 2))} (hFS : IsOptimalKMedianSet 2 S F_S)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitSquare) (hx_not : x ∉ F_S) (r : ℝ) :
    ∃ F', IsAdmissibleKMedianSet 2 F' ∧ x ∈ F' ∧
      kMedianSetCost S F' ≤ kMedianCost 2 S + 8 * ((s : ℝ) + 1) / ((2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) -
        ∑ j ∈ ballIndices S x r, (Metric.infDist (S j) (↑F_S : Set _) - r) := by
  classical
  have hFS_ne : F_S.Nonempty := Finset.card_pos.mp (by rw [hFS.1.1]; decide)
  choose π hπ_mem hπ_dist using fun j : Fin s ↦ exists_mem_norm_sub_eq_infDist hFS_ne (S j)
  let fiber : EuclideanSpace ℝ (Fin 2) → Finset (Fin s) :=
    fun f ↦ Finset.univ.filter (fun j ↦ π j = f)
  have hsum_card : ∑ f ∈ F_S, ((fiber f).card : ℝ) = (s : ℝ) := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := F_S)
      (f := π) fun j _ ↦ hπ_mem j).symm.trans (Fintype.card_fin s)
  have hfa_ex : ∃ f_a ∈ F_S, ((fiber f_a).card : ℝ) ≤ (s : ℝ) / 2 := by
    by_contra hgt; push Not at hgt
    have hsum_gt : (s : ℝ) < ∑ f ∈ F_S, ((fiber f).card : ℝ) := by
      calc (s : ℝ) = ∑ _f ∈ F_S, ((s : ℝ) / 2) := by
            rw [Finset.sum_const, hFS.1.1, nsmul_eq_mul]; ring
        _ < ∑ f ∈ F_S, ((fiber f).card : ℝ) := Finset.sum_lt_sum_of_nonempty hFS_ne hgt
    linarith
  obtain ⟨f_a, hfa, hfa_card⟩ := hfa_ex
  have herase_ne : (F_S.erase f_a).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hfa, hFS.1.1]; decide
  obtain ⟨f_b, hfb_er⟩ := herase_ne
  obtain ⟨hF'_adm, hxF', hcost⟩ := relocate_erase_add_cost_le (by decide) hFS hx hx_not r hfa
    (Finset.mem_of_mem_erase hfb_er) (Finset.mem_erase.mp hfb_er).1.symm π
    fun j ↦ ⟨hπ_mem j, hπ_dist j⟩
  refine ⟨_, hF'_adm, hxF', hcost.trans ?_⟩
  have hnorm : ‖f_a - f_b‖ ≤ Real.sqrt 2 := dist_le_sqrt_two_of_mem_unitSquare
    (hFS.1.2 (Finset.mem_coe.mpr hfa))
    (hFS.1.2 (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hfb_er)))
  have h232 : ((2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
    have hsq : (((2 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ 4 ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ ((2 : ℕ) : ℝ)) (3 / 2 : ℝ)]
  have hsqrt2_le2 : Real.sqrt 2 ≤ 2 := by
    calc Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 2 := Real.sqrt_sq (by norm_num)
  have h1 : ((fiber f_a).card : ℝ) * ‖f_a - f_b‖ ≤ ((s : ℝ) / 2) * 2 :=
    mul_le_mul hfa_card (hnorm.trans hsqrt2_le2) (norm_nonneg _) (by positivity)
  have h2 : 2 * ((s : ℝ) + 1) ≤ 8 * ((s : ℝ) + 1) / ((2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) s]
  linarith

private lemma relocate_k_ge_three {k s : ℕ} (hk3 : 3 ≤ k)
    {S : Fin s → EuclideanSpace ℝ (Fin 2)} {F_S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hFS : IsOptimalKMedianSet k S F_S) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitSquare)
    (hx_not : x ∉ F_S) (r : ℝ) :
    ∃ F', IsAdmissibleKMedianSet k F' ∧ x ∈ F' ∧
      kMedianSetCost S F' ≤ kMedianCost k S + 8 * ((s : ℝ) + 1) / (k : ℝ) ^ (3 / 2 : ℝ) -
        ∑ j ∈ ballIndices S x r, (Metric.infDist (S j) (↑F_S : Set _) - r) := by
  classical
  have hk : 0 < k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hFS_ne : F_S.Nonempty := Finset.card_pos.mp (by rw [hFS.1.1]; exact hk)
  choose π hπ_mem hπ_dist using fun j : Fin s ↦ exists_mem_norm_sub_eq_infDist hFS_ne (S j)
  let fiber : EuclideanSpace ℝ (Fin 2) → Finset (Fin s) :=
    fun f ↦ Finset.univ.filter (fun j ↦ π j = f)
  have hsum_card : ∑ f ∈ F_S, ((fiber f).card : ℝ) = (s : ℝ) := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := F_S)
      (f := π) fun j _ ↦ hπ_mem j).symm.trans (Fintype.card_fin s)
  let G : Finset (EuclideanSpace ℝ (Fin 2)) :=
    F_S.filter (fun f ↦ ((fiber f).card : ℝ) ≤ 2 * (s : ℝ) / (k : ℝ))
  have hG_sub : G ⊆ F_S := Finset.filter_subset _ F_S
  have hG_half : (k : ℝ) / 2 ≤ (G.card : ℝ) := by
    by_cases hrem : (F_S \ G).Nonempty
    · have hrem' := hrem; obtain ⟨f₀, hf₀⟩ := hrem'
      have hf₀_gt : 2 * (s : ℝ) / (k : ℝ) < ((fiber f₀).card : ℝ) :=
        lt_of_not_ge fun hle ↦ (Finset.mem_sdiff.mp hf₀).2
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hf₀).1, hle⟩)
      have hs : 0 < s := by
        have hpos : 0 < (fiber f₀).card := by
          exact_mod_cast (show (0 : ℝ) < ((fiber f₀).card : ℝ) by
            linarith [show (0 : ℝ) ≤ 2 * (s : ℝ) / (k : ℝ) by positivity])
        obtain ⟨j, _⟩ := Finset.card_pos.mp hpos; exact Fin.pos j
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
      have hlt : ((F_S \ G).card : ℝ) * (2 * (s : ℝ) / (k : ℝ)) <
          ∑ f ∈ F_S \ G, ((fiber f).card : ℝ) := by
        have hlt1 := Finset.sum_lt_sum_of_nonempty hrem fun f hf ↦
          lt_of_not_ge fun hle ↦ (Finset.mem_sdiff.mp hf).2
            (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hf).1, hle⟩)
        rwa [Finset.sum_const, nsmul_eq_mul] at hlt1
      have hsum_rem : ∑ f ∈ F_S \ G, ((fiber f).card : ℝ) ≤ (s : ℝ) := by
        rw [← hsum_card]
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦
          Nat.cast_nonneg _
      have hrem_lt : ((F_S \ G).card : ℝ) < (k : ℝ) / 2 := by
        have h2 := (lt_div_iff₀ (by positivity : 0 < 2 * (s : ℝ) / (k : ℝ))).mpr
          (hlt.trans_le hsum_rem)
        have hEq : (s : ℝ) / (2 * (s : ℝ) / (k : ℝ)) = (k : ℝ) / 2 := by
          field_simp [hs_pos.ne', hk_pos.ne']
        linarith
      have hle_k : G.card ≤ k := (Finset.card_le_card hG_sub).trans_eq hFS.1.1
      have hcard_sdiff : ((F_S \ G).card : ℝ) = (k : ℝ) - (G.card : ℝ) := by
        rw [Finset.card_sdiff_of_subset hG_sub, hFS.1.1, Nat.cast_sub hle_k]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hrem
      have hEq : G.card = k := le_antisymm
        ((Finset.card_le_card hG_sub).trans_eq hFS.1.1) (hFS.1.1 ▸ Finset.card_le_card hrem)
      rw [hEq]; linarith
  have hG_ge2 : 2 ≤ G.card := by
    have hk3' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    have : 1 < G.card := by exact_mod_cast (show (1 : ℝ) < (G.card : ℝ) by linarith)
    omega
  let L := Nat.sqrt (G.card - 1)
  have hL_pos : 0 < L := Nat.sqrt_pos.mpr (by omega)
  have hL_sq_lt : L ^ 2 < G.card := by
    have h1 : L ^ 2 ≤ G.card - 1 := by simpa [sq] using Nat.sqrt_le (G.card - 1)
    omega
  have hG_le_succ : G.card ≤ (L + 1) ^ 2 := by
    have h1 : G.card - 1 < (L + 1) * (L + 1) := Nat.lt_succ_sqrt (G.card - 1)
    have h2 : (L + 1) ^ 2 = (L + 1) * (L + 1) := sq (L + 1)
    omega
  have hL_real : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  let cell : EuclideanSpace ℝ (Fin 2) → Fin L × Fin L := fun f ↦
    (⟨min ⌊f 0 * (L : ℝ)⌋₊ (L - 1),
        Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hL_pos Nat.one_pos)⟩,
     ⟨min ⌊f 1 * (L : ℝ)⌋₊ (L - 1),
        Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hL_pos Nat.one_pos)⟩)
  have hcard_lt : (Finset.univ : Finset (Fin L × Fin L)).card < G.card := by
    simpa [Fintype.card_prod, Fintype.card_fin, sq] using hL_sq_lt
  obtain ⟨f_a, hfaG, f_b, hfbG, hab, hcell⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt (f := cell)
      (fun _ _ ↦ Finset.mem_univ _)
  have hfa : f_a ∈ F_S := hG_sub hfaG
  have hfb : f_b ∈ F_S := hG_sub hfbG
  have hcoord_le : ∀ c : Fin 2, |f_a c - f_b c| ≤ 1 / (L : ℝ) := fun c ↦ by
    have hc_eq : min ⌊f_a c * (L : ℝ)⌋₊ (L - 1) = min ⌊f_b c * (L : ℝ)⌋₊ (L - 1) := by
      fin_cases c
      · exact congrArg (fun p ↦ p.1.1) hcell
      · exact congrArg (fun p ↦ p.2.1) hcell
    set j := min ⌊f_a c * (L : ℝ)⌋₊ (L - 1)
    have hbounds : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → min ⌊t * (L : ℝ)⌋₊ (L - 1) = j →
        (j : ℝ) ≤ t * (L : ℝ) ∧ t * (L : ℝ) ≤ (j : ℝ) + 1 := fun {t} ht0 ht1 hj ↦ by
      rw [← hj]; refine ⟨?_, ?_⟩
      · rw [Nat.cast_min]; exact min_le_iff.mpr (Or.inl (Nat.floor_le (mul_nonneg ht0 hL_real.le)))
      · rcases le_total ⌊t * (L : ℝ)⌋₊ (L - 1) with hmin | hmin
        · rw [min_eq_left hmin]; exact (Nat.lt_floor_add_one (t * (L : ℝ))).le
        · rw [min_eq_right hmin, Nat.cast_sub hL_pos]; have h1 : t * (L : ℝ) ≤ (L : ℝ) := by
            nlinarith
          simpa using h1
    have hfa_u := mem_unitSquare_iff.mp (hFS.1.2 (Finset.mem_coe.mpr hfa)) c
    have hfb_u := mem_unitSquare_iff.mp (hFS.1.2 (Finset.mem_coe.mpr hfb)) c
    have ha_b := hbounds hfa_u.1 hfa_u.2 rfl
    have hb_b := hbounds hfb_u.1 hfb_u.2 hc_eq.symm
    have habs : |(f_a c - f_b c) * (L : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hEq : f_a c - f_b c = ((f_a c - f_b c) * (L : ℝ)) / (L : ℝ) := by
      field_simp [hL_real.ne']
    rw [hEq, abs_div, abs_of_pos hL_real]; exact div_le_div_of_nonneg_right habs hL_real.le
  have hnorm_L : ‖f_a - f_b‖ ≤ Real.sqrt 2 / (L : ℝ) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hc2 : ∀ c : Fin 2, ‖(f_a - f_b) c‖ ^ 2 ≤ (1 / (L : ℝ)) ^ 2 := fun c ↦ by
      change |f_a c - f_b c| ^ 2 ≤ (1 / (L : ℝ)) ^ 2
      exact pow_le_pow_left₀ (abs_nonneg _) (hcoord_le c) 2
    have hsum : ‖(f_a - f_b) 0‖ ^ 2 + ‖(f_a - f_b) 1‖ ^ 2 ≤ (Real.sqrt 2 / (L : ℝ)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      linarith [hc2 0, hc2 1, show (2 : ℝ) / (L : ℝ) ^ 2 = 2 * (1 / (L : ℝ)) ^ 2 by ring]
    exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by positivity))
  have hk_le_8L2 : (k : ℝ) ≤ 8 * (L : ℝ) ^ 2 := by
    have hnat : G.card ≤ 4 * L ^ 2 := hG_le_succ.trans (by
      have : (L + 1) ^ 2 ≤ (2 * L) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      linarith)
    linarith [show (G.card : ℝ) ≤ 4 * (L : ℝ) ^ 2 by exact_mod_cast hnat]
  have hnorm_k : ‖f_a - f_b‖ ≤ 4 / Real.sqrt (k : ℝ) := by
    refine hnorm_L.trans ?_
    rw [div_le_div_iff₀ hL_real (Real.sqrt_pos.mpr hk_pos)]
    have hsq : (Real.sqrt 2 * Real.sqrt (k : ℝ)) ^ 2 ≤ (4 * (L : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hk_pos.le]; nlinarith
    nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg (k : ℝ)]
  obtain ⟨hF'_adm, hxF', hcost⟩ := relocate_erase_add_cost_le hk hFS hx hx_not r hfa hfb hab π
    fun j ↦ ⟨hπ_mem j, hπ_dist j⟩
  refine ⟨_, hF'_adm, hxF', hcost.trans ?_⟩
  have hk32 : (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) ^ (3 / 2 : ℝ) := by
    calc (k : ℝ) * Real.sqrt (k : ℝ)
        = (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
      _ = (k : ℝ) ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add hk_pos _ _).symm
      _ = (k : ℝ) ^ (3 / 2 : ℝ) := by norm_num
  have hmul : ((fiber f_a).card : ℝ) * ‖f_a - f_b‖ ≤
      8 * ((s : ℝ) + 1) / (k : ℝ) ^ (3 / 2 : ℝ) := by
    calc ((fiber f_a).card : ℝ) * ‖f_a - f_b‖
        ≤ (2 * (s : ℝ) / (k : ℝ)) * (4 / Real.sqrt (k : ℝ)) :=
          mul_le_mul (Finset.mem_filter.mp hfaG).2 hnorm_k (norm_nonneg _) (by positivity)
      _ = 8 * (s : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) := by ring
      _ = 8 * (s : ℝ) / (k : ℝ) ^ (3 / 2 : ℝ) := by rw [hk32]
      _ ≤ 8 * ((s : ℝ) + 1) / (k : ℝ) ^ (3 / 2 : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg hk_pos.le _)
  linarith

/-- **Pigeonhole facility relocation bound (with membership `x ∈ F'`)**: if `F_S` is optimal for
`S` in `unitSquare` and `x ∈ unitSquare` with `x ∉ F_S`, then for any `r : ℝ` there exists an
admissible $k$-median set `F'` containing `x` and saving `infDist (S j) F_S - r` on every point
`j ∈ ballIndices S x r` at total relocation cost at most `8 * (s + 1) / k^(3/2)`. -/
theorem exists_relocated_kMedianSet_aux {k s : ℕ} (hk : 0 < k)
    {S : Fin s → EuclideanSpace ℝ (Fin 2)} (hS : ∀ j, S j ∈ unitSquare)
    {F_S : Finset (EuclideanSpace ℝ (Fin 2))} (hFS : IsOptimalKMedianSet k S F_S)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitSquare) (hx_not : x ∉ F_S) (r : ℝ) :
    ∃ F', IsAdmissibleKMedianSet k F' ∧ x ∈ F' ∧
      kMedianSetCost S F' ≤ kMedianCost k S + 8 * ((s : ℝ) + 1) / (k : ℝ) ^ (3 / 2 : ℝ) -
        ∑ j ∈ ballIndices S x r, (Metric.infDist (S j) (↑F_S : Set _) - r) := by
  rcases Nat.lt_trichotomy k 2 with hk1 | rfl | hk3
  · have hk_eq : k = 1 := by omega
    subst hk_eq; simpa only [Nat.cast_one] using relocate_k_one hS hFS hx r
  · simpa only [Nat.cast_ofNat] using relocate_k_two hFS hx hx_not r
  · exact relocate_k_ge_three hk3 hFS hx hx_not r

/-- **Pigeonhole facility relocation bound**: if `F_S` is optimal for `S` in `unitSquare` and
`x ∈ unitSquare` with `x ∉ F_S`, then for any `r : ℝ` there exists an admissible $k$-median set
`F'` saving `infDist (S j) F_S - r` on every point `j ∈ ballIndices S x r` at total relocation
cost at most `8 * (s + 1) / k^(3/2)`. -/
theorem exists_relocated_kMedianSet_cost_le {k s : ℕ} (hk : 0 < k)
    {S : Fin s → EuclideanSpace ℝ (Fin 2)} (hS : ∀ j, S j ∈ unitSquare)
    {F_S : Finset (EuclideanSpace ℝ (Fin 2))} (hFS : IsOptimalKMedianSet k S F_S)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitSquare) (hx_not : x ∉ F_S) (r : ℝ) :
    ∃ F', IsAdmissibleKMedianSet k F' ∧
      kMedianSetCost S F' ≤ kMedianCost k S + 8 * ((s : ℝ) + 1) / (k : ℝ) ^ (3 / 2 : ℝ) -
        ∑ j ∈ ballIndices S x r, (Metric.infDist (S j) (↑F_S : Set _) - r) :=
  let ⟨F', hF', _, hcost⟩ := exists_relocated_kMedianSet_aux hk hS hFS hx hx_not r
  ⟨F', hF', hcost⟩

/-- Deterministic insertion increment bound: adding `x ∈ unitSquare` increases `kMedianCost k`
by at most `8 * (s + 1) / k^(3/2)`. -/
theorem kMedianCost_cons_sub_le {k s : ℕ} (hk : 0 < k)
    {S : Fin s → EuclideanSpace ℝ (Fin 2)} (hS : ∀ j, S j ∈ unitSquare)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitSquare) :
    kMedianCost k (Fin.cons x S) - kMedianCost k S ≤
      8 * ((s : ℝ) + 1) / (k : ℝ) ^ (3 / 2 : ℝ) := by
  obtain ⟨F_S, hFS⟩ := exists_isOptimalKMedianSet hk S
  by_cases hxF : x ∈ F_S
  · have h0 : Metric.infDist x (↑F_S : Set (EuclideanSpace ℝ (Fin 2))) = 0 :=
      le_antisymm ((infDist_le_norm_sub_of_mem hxF x).trans (by simp)) Metric.infDist_nonneg
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    exact ((kMedianCost_cons_sub_le_infDist hFS x).trans_eq h0).trans (by positivity)
  · obtain ⟨F', hF', hxF', hcost⟩ := exists_relocated_kMedianSet_aux hk hS hFS hx hxF (-1)
    have hB : ballIndices S x (-1) = ∅ := by
      ext j; simp only [mem_ballIndices_iff, notMem_empty, iff_false, not_le]
      linarith [norm_nonneg (x - S j)]
    rw [hB, Finset.sum_empty, sub_zero] at hcost
    have hcons_le : kMedianCost k (Fin.cons x S) ≤ kMedianSetCost S F' := by
      refine (kMedianCost_le_of_isAdmissible (Fin.cons x S) hF').trans_eq ?_
      rw [kMedianSetCost_def, Fin.sum_univ_succ, kMedianSetCost_def]
      have h0 : Metric.infDist x (↑F' : Set _) = 0 :=
        le_antisymm ((infDist_le_norm_sub_of_mem hxF' x).trans (by simp)) Metric.infDist_nonneg
      simp [h0]
    linarith

/-- Lower bound on ball density around an isolated point `x`: if `0 < r` and
`3 * r ≤ Metric.infDist x F_S`, then `|(ballIndices S x r)| * r ≤ 8 * (s + 1) / k^(3/2)`. -/
theorem card_ballIndices_mul_le_of_le_infDist {k s : ℕ} (hk : 0 < k)
    {S : Fin s → EuclideanSpace ℝ (Fin 2)} (hS : ∀ j, S j ∈ unitSquare)
    {F_S : Finset (EuclideanSpace ℝ (Fin 2))} (hFS : IsOptimalKMedianSet k S F_S)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitSquare) {r : ℝ} (hr : 0 < r)
    (hinf : 3 * r ≤ Metric.infDist x (↑F_S : Set (EuclideanSpace ℝ (Fin 2)))) :
    ((ballIndices S x r).card : ℝ) * r ≤ 8 * ((s : ℝ) + 1) / (k : ℝ) ^ (3 / 2 : ℝ) := by
  have hx_not : x ∉ F_S := fun hxF ↦ by
    have h0 : Metric.infDist x (↑F_S : Set (EuclideanSpace ℝ (Fin 2))) = 0 :=
      le_antisymm ((infDist_le_norm_sub_of_mem hxF x).trans (by simp)) Metric.infDist_nonneg
    linarith
  obtain ⟨F', hF', hcost⟩ := exists_relocated_kMedianSet_cost_le hk hS hFS hx hx_not r
  have hopt : kMedianCost k S ≤ kMedianSetCost S F' := hFS.2 ▸ kMedianCost_le_of_isAdmissible S hF'
  have hFS_ne : F_S.Nonempty := Finset.card_pos.mp (by rw [hFS.1.1]; exact hk)
  have hterm : ∀ j ∈ ballIndices S x r,
      r ≤ Metric.infDist (S j) (↑F_S : Set (EuclideanSpace ℝ (Fin 2))) - r := fun j hj ↦ by
    obtain ⟨f, hf, hdf⟩ := exists_mem_norm_sub_eq_infDist hFS_ne (S j)
    have htri := norm_sub_triangle x (S j) f
    have hxf : Metric.infDist x (↑F_S : Set _) ≤ ‖x - f‖ := infDist_le_norm_sub_of_mem hf x
    have hxj : ‖x - S j‖ ≤ r := mem_ballIndices_iff.mp hj
    linarith
  have hsum_ge : ((ballIndices S x r).card : ℝ) * r ≤
      ∑ j ∈ ballIndices S x r, (Metric.infDist (S j) (↑F_S : Set _) - r) := by
    calc ((ballIndices S x r).card : ℝ) * r
        = ∑ _j ∈ ballIndices S x r, r := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ ballIndices S x r, (Metric.infDist (S j) (↑F_S : Set _) - r) :=
          Finset.sum_le_sum hterm
  linarith

end Papers.arxiv_2012_04488
