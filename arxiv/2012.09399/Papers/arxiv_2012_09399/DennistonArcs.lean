module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanat Abdukhalikov, Duy Ho, "Extended
   cyclic codes, maximal arcs and ovoids", arXiv:2012.09399, https://arxiv.org/abs/2012.09399.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2012_09399.PolarGeometry
public import Papers.arxiv_2012_09399.ProjectiveCodes

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Papers.arxiv_2012_09399.CyclicStructure

/-!
# Maximal Arcs and the Denniston Construction

Formalizes maximal arc bounds and dichotomy, the Denniston construction and characterization
(Equation (1)), and its polar-coordinate presentation (Theorem 2, Equation (2)) in Section 4 of
`arXiv:2012.09399v2` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2012.09399».arc_card_le`,
  `Papers.«arxiv-2012.09399».maximalArc_line_inter_eq_zero_or`,
  `Papers.«arxiv-2012.09399».dvd_card_of_isMaximalArc`,
  `Papers.«arxiv-2012.09399».isHyperoval_iff_isMaximalArc_two`:
  elementary bounds and line-intersection dichotomy for maximal `{k; t}`-arcs in `PG(2, q)`.
* `Papers.«arxiv-2012.09399».dennistonCurve`, `Papers.«arxiv-2012.09399».dennistonSet`,
  `Papers.«arxiv-2012.09399».dennistonProjSet`, `Papers.«arxiv-2012.09399».polarDennistonSet`,
  `Papers.«arxiv-2012.09399».polarDennistonArc`:
  affine, projective, and polar Denniston point sets.
* `Papers.«arxiv-2012.09399».dennistonSet_eq_polarDennistonSet`,
  `Papers.«arxiv-2012.09399».dennistonProjSet_eq_polarDennistonArc`:
  Theorem 2 (Equation (2), Section 4).
* `Papers.«arxiv-2012.09399».denniston_maximalArc_iff`,
  `Papers.«arxiv-2012.09399».denniston_addSubgroup_maximalArc`:
  Equation (1) (Section 4): `dennistonProjSet F δ Delta` is a maximal `{qt - q + t; t}`-arc iff
  `Delta` is an additive subgroup of `F`.

## Source correspondence

* `main.tex` (`arXiv:2012.09399v2`): Section 4 (`sec-arcs`), Equation (1) and Theorem 2.
-/

public section

namespace Papers.arxiv_2012_09399

open Matrix Polynomial Set TauCeti
open scoped LinearAlgebra.Projectivization

/-! ### 1. Maximal Arc Bounds and Dichotomy -/

section MaximalArcBounds

section FiniteHelpers

variable {F : Type*} [Field F] [Finite F]

private lemma linesThrough_finite (P : ℙ F (Fin 3 → F)) :
    {L : Submodule F (Fin 3 → F) | Module.finrank F L = 2 ∧ P.submodule ≤ L}.Finite := by
  let _ := Fintype.ofFinite F
  exact Set.finite_of_ncard_ne_zero (by rw [ncard_lines_through_point]; positivity)

private lemma ncard_sdiff_singleton_eq_sum_lines (P : ℙ F (Fin 3 → F))
    (S : Set (ℙ F (Fin 3 → F))) :
    (S \ {P}).ncard = ∑ L ∈ (linesThrough_finite P).toFinset,
      ({Q : ℙ F (Fin 3 → F) | Q ∈ S ∧ Q.submodule ≤ L} \ {P}).ncard := by
  let _ := Fintype.ofFinite F
  classical
  let sP := (linesThrough_finite P).toFinset
  let f : Submodule F (Fin 3 → F) → Finset (ℙ F (Fin 3 → F)) := fun L ↦
    ({Q : ℙ F (Fin 3 → F) | Q ∈ S ∧ Q.submodule ≤ L} \ {P}).toFinite.toFinset
  have hpart : (S \ {P}).toFinite.toFinset = sP.biUnion f := by
    ext Q; simp only [Set.Finite.mem_toFinset, Set.mem_sdiff, Set.mem_singleton_iff,
      Finset.mem_biUnion, sP, f]
    exact ⟨fun ⟨hQS, hQP⟩ ↦ let ⟨L, hL, _⟩ := exists_unique_line_of_ne (Ne.symm hQP)
      ⟨L, ⟨hL.1, hL.2.1⟩, ⟨hQS, hL.2.2⟩, hQP⟩, fun ⟨_, _, ⟨hQS, _⟩, hQP⟩ ↦ ⟨hQS, hQP⟩⟩
  have hdisj : (sP : Set (Submodule F (Fin 3 → F))).PairwiseDisjoint f := by
    intro L₁ hL₁ L₂ hL₂ hne
    refine Finset.disjoint_left.mpr fun Q hQ₁ hQ₂ ↦ ?_
    simp only [f, Set.Finite.mem_toFinset, Set.mem_sdiff, Set.mem_singleton_iff] at hQ₁ hQ₂
    simp only [Finset.mem_coe, sP, Set.Finite.mem_toFinset] at hL₁ hL₂
    obtain ⟨_, _, huniq⟩ := exists_unique_line_of_ne (Ne.symm hQ₁.2)
    exact hne ((huniq L₁ ⟨hL₁.1, hL₁.2, hQ₁.1.2⟩).trans (huniq L₂ ⟨hL₂.1, hL₂.2, hQ₂.1.2⟩).symm)
  rw [Set.ncard_eq_toFinset_card (S \ {P}) (Set.toFinite _), hpart, Finset.card_biUnion hdisj]
  simp_rw [f, ← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  exact Finset.sum_congr (by ext; simp [sP]) fun _ _ ↦ rfl

private lemma line_ncard_sdiff_le {t : ℕ} {S : Set (ℙ F (Fin 3 → F))}
    (hle : ∀ L : Submodule F (Fin 3 → F), Module.finrank F L = 2 →
      {P : ℙ F (Fin 3 → F) | P ∈ S ∧ P.submodule ≤ L}.ncard ≤ t)
    {P : ℙ F (Fin 3 → F)} (hPS : P ∈ S) {M : Submodule F (Fin 3 → F)}
    (hM : M ∈ (linesThrough_finite P).toFinset) :
    ({Q : ℙ F (Fin 3 → F) | Q ∈ S ∧ Q.submodule ≤ M} \ {P}).ncard ≤ t - 1 := by
  have hM' := (Set.Finite.mem_toFinset _).mp hM
  rw [Set.ncard_sdiff_singleton_of_mem (show P ∈ {Q | Q ∈ S ∧ Q.submodule ≤ M} from ⟨hPS, hM'.2⟩)]
  have := hle M hM'.1; omega

end FiniteHelpers

variable {F : Type*} [Field F] [Fintype F]

private lemma card_linesThrough (P : ℙ F (Fin 3 → F)) :
    (linesThrough_finite P).toFinset.card = Fintype.card F + 1 := by
  rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_lines_through_point]

/-- Upper bound `k ≤ (q + 1)(t - 1) + 1` for a `{k; t}`-arc in `PG(2, q)`. -/
theorem arc_card_le {k t : ℕ} {S : Set (ℙ F (Fin 3 → F))} (hS : IsArc F k t S) (ht : 1 ≤ t) :
    k ≤ (Fintype.card F + 1) * (t - 1) + 1 := by
  classical
  obtain ⟨rfl, hle, L₀, _, hL₀_eq⟩ := isArc_iff.mp hS
  obtain ⟨P, hPS, _⟩ := Set.nonempty_of_ncard_ne_zero (by omega :
    ({Q : ℙ F (Fin 3 → F) | Q ∈ S ∧ Q.submodule ≤ L₀}).ncard ≠ 0)
  have hsum := Finset.sum_le_card_nsmul (linesThrough_finite P).toFinset _ (t - 1)
    fun M hM ↦ line_ncard_sdiff_le hle hPS hM
  rw [← ncard_sdiff_singleton_eq_sum_lines, card_linesThrough, smul_eq_mul,
    Set.ncard_sdiff_singleton_of_mem hPS] at hsum
  have hS_ne : S.ncard ≠ 0 := fun h0 ↦
    ((Set.ncard_eq_zero (hs := Set.toFinite S)).mp h0).subset hPS
  omega

/-- Every projective line meets a maximal `{k; t}`-arc (`1 ≤ t`) in `0` or `t` points. -/
theorem maximalArc_line_inter_eq_zero_or {k t : ℕ} {S : Set (ℙ F (Fin 3 → F))}
    (hS : IsMaximalArc F k t S) (ht : 1 ≤ t) {L : Submodule F (Fin 3 → F)}
    (hL : Module.finrank F L = 2) :
    {P : ℙ F (Fin 3 → F) | P ∈ S ∧ P.submodule ≤ L}.ncard = 0 ∨
      {P : ℙ F (Fin 3 → F) | P ∈ S ∧ P.submodule ≤ L}.ncard = t := by
  classical
  by_cases hne : ({P : ℙ F (Fin 3 → F) | P ∈ S ∧ P.submodule ≤ L}).Nonempty
  · right
    obtain ⟨P, hPS, hPL⟩ := hne
    obtain ⟨hArc, hk_eq⟩ := isMaximalArc_iff.mp hS
    obtain ⟨rfl, hle, _⟩ := isArc_iff.mp hArc
    let sP := (linesThrough_finite P).toFinset
    have hS_ne : S.ncard ≠ 0 := fun h0 ↦
      ((Set.ncard_eq_zero (hs := Set.toFinite S)).mp h0).subset hPS
    have hsum : ∑ M ∈ sP, ({Q : ℙ F (Fin 3 → F) | Q ∈ S ∧ Q.submodule ≤ M} \ {P}).ncard =
        sP.card * (t - 1) := by
      rw [← ncard_sdiff_singleton_eq_sum_lines, card_linesThrough,
        Set.ncard_sdiff_singleton_of_mem hPS, hk_eq]; omega
    have hLmem : L ∈ sP := (Set.Finite.mem_toFinset _).mpr ⟨hL, hPL⟩
    have hL_eq : ({Q : ℙ F (Fin 3 → F) | Q ∈ S ∧ Q.submodule ≤ L} \ {P}).ncard = t - 1 := by
      by_contra hlt
      have hstrict := Finset.sum_lt_sum (fun M hM ↦ line_ncard_sdiff_le hle hPS hM)
        ⟨L, hLmem, lt_of_le_of_ne (line_ncard_sdiff_le hle hPS hLmem) hlt⟩
      rw [Finset.sum_const, smul_eq_mul] at hstrict
      change ∑ M ∈ sP, _ < sP.card * (t - 1) at hstrict
      rw [hsum] at hstrict; exact lt_irrefl _ hstrict
    rw [Set.ncard_sdiff_singleton_of_mem
      (show P ∈ {Q | Q ∈ S ∧ Q.submodule ≤ L} from ⟨hPS, hPL⟩)] at hL_eq
    have hL_ne : {Q : ℙ F (Fin 3 → F) | Q ∈ S ∧ Q.submodule ≤ L}.ncard ≠ 0 := fun h0 ↦
      ((Set.ncard_eq_zero (hs := Set.toFinite _)).mp h0).subset ⟨hPS, hPL⟩
    omega
  · left; rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]

/-- For a maximal `{k; t}`-arc with `1 ≤ t < q`, `t` divides `q`. -/
theorem dvd_card_of_isMaximalArc {k t : ℕ} {S : Set (ℙ F (Fin 3 → F))}
    (hS : IsMaximalArc F k t S) (ht1 : 1 ≤ t) (htq : t < Fintype.card F) :
    t ∣ Fintype.card F := by
  classical
  obtain ⟨hArc, hk_eq⟩ := isMaximalArc_iff.mp hS
  obtain ⟨hS_card, _⟩ := isArc_iff.mp hArc
  have hlt : S.ncard < Nat.card (ℙ F (Fin 3 → F)) := by
    rw [hS_card, hk_eq, card_proj3_points]; have htm : t - 1 < Fintype.card F := by omega
    nlinarith
  obtain ⟨R, hRS⟩ : ∃ R : ℙ F (Fin 3 → F), R ∉ S := by
    by_contra hall; push Not at hall
    rw [Set.eq_univ_iff_forall.mpr hall, Set.ncard_univ] at hlt; exact lt_irrefl _ hlt
  have hdvd_sum : t ∣ S.ncard := by
    rw [← Set.sdiff_singleton_eq_self hRS, ncard_sdiff_singleton_eq_sum_lines]
    refine Finset.dvd_sum fun L hL ↦ ?_
    have hR0 : R ∉ {Q : ℙ F (Fin 3 → F) | Q ∈ S ∧ Q.submodule ≤ L} := fun h ↦ hRS h.1
    rw [Set.sdiff_singleton_eq_self hR0]
    rcases maximalArc_line_inter_eq_zero_or hS ht1
      ((Set.Finite.mem_toFinset _).mp hL).1 with h0 | ht
    · rw [h0]; exact dvd_zero t
    · rw [ht]
  have hdvdZ : (t : ℤ) ∣ ((Fintype.card F : ℤ) + 1) * ((t : ℤ) - 1) + 1 := by
    rw [hS_card, hk_eq] at hdvd_sum; zify [ht1] at hdvd_sum; exact hdvd_sum
  have hqZ : (t : ℤ) ∣ (Fintype.card F : ℤ) := by
    have hsub : (Fintype.card F : ℤ) = ((Fintype.card F : ℤ) * (t : ℤ) + (t : ℤ)) -
        (((Fintype.card F : ℤ) + 1) * ((t : ℤ) - 1) + 1) := by ring
    rw [hsub]; exact dvd_sub (dvd_add (dvd_mul_left _ _) dvd_rfl) hdvdZ
  exact Int.natCast_dvd_natCast.mp hqZ

/-- A hyperoval in `PG(2, q)` is equivalently a maximal `{q + 2; 2}`-arc. -/
theorem isHyperoval_iff_isMaximalArc_two {H : Set (ℙ F (Fin 3 → F))} :
    IsHyperoval F H ↔ IsMaximalArc F (Fintype.card F + 2) 2 H := by
  classical
  rw [isHyperoval_iff, isMaximalArc_iff, isArc_iff]
  refine ⟨fun ⟨hH_card, hle⟩ ↦ ?_, fun ⟨⟨hH_card, hle, _⟩, _⟩ ↦ ⟨hH_card, hle⟩⟩
  have h2 : 1 < H.toFinite.toFinset.card := by
    have := Fintype.one_lt_card (α := F)
    rw [← Set.ncard_eq_toFinset_card H H.toFinite]; omega
  obtain ⟨P₁, hP₁, P₂, hP₂, h12⟩ := Finset.one_lt_card.mp h2
  obtain ⟨L, ⟨hL2, hPL₁, hPL₂⟩, _⟩ := exists_unique_line_of_ne h12
  have hsub : ({P₁, P₂} : Set _) ⊆ {P : ℙ F (Fin 3 → F) | P ∈ H ∧ P.submodule ≤ L} := by
    rintro P (rfl | rfl)
    · exact ⟨(Set.Finite.mem_toFinset H.toFinite).mp hP₁, hPL₁⟩
    · exact ⟨(Set.Finite.mem_toFinset H.toFinite).mp hP₂, hPL₂⟩
  have hge : 2 ≤ {P : ℙ F (Fin 3 → F) | P ∈ H ∧ P.submodule ≤ L}.ncard :=
    (Set.ncard_pair h12) ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
  exact ⟨⟨hH_card, hle, L, hL2, le_antisymm (hle L hL2) hge⟩, by ring⟩

end MaximalArcBounds

/-! ### 2. Denniston Construction and Polar Presentation (Theorem 2) -/

section DennistonDefs

section ExplicitF

variable (F : Type*) [Field F]

/-- The affine conic (or origin when `lam = 0`) `D_λ = {(x, y) | x^2 + δ x y + y^2 = λ}`. -/
def dennistonCurve (δ lam : F) : Set (F × F) :=
  {p : F × F | p.1 ^ 2 + δ * p.1 * p.2 + p.2 ^ 2 = lam}

theorem dennistonCurve_def (δ lam : F) :
    dennistonCurve F δ lam = {p : F × F | p.1 ^ 2 + δ * p.1 * p.2 + p.2 ^ 2 = lam} := (rfl)

/-- The Denniston affine point set `⋃ λ ∈ Δ, D_λ` in `F × F`. -/
def dennistonSet (δ : F) (Delta : Set F) : Set (F × F) := ⋃ lam ∈ Delta, dennistonCurve F δ lam

theorem dennistonSet_def (δ : F) (Delta : Set F) :
    dennistonSet F δ Delta = ⋃ lam ∈ Delta, dennistonCurve F δ lam := (rfl)

/-- Embedding `(x, y) ↦ [(x, y, 1)]` of `AG(2, q)` into `PG(2, q)`. -/
def pairToProj3 (p : F × F) : ℙ F (Fin 3 → F) :=
  Projectivization.mk F ![p.1, p.2, 1] (fun h ↦ one_ne_zero (congrFun h 2))

theorem pairToProj3_def (p : F × F) : pairToProj3 F p =
    Projectivization.mk F ![p.1, p.2, 1] (fun h ↦ one_ne_zero (congrFun h 2)) := (rfl)

/-- Projective image of `dennistonSet F δ Delta` in `PG(2, q)`. -/
def dennistonProjSet (δ : F) (Delta : Set F) : Set (ℙ F (Fin 3 → F)) :=
  pairToProj3 F '' dennistonSet F δ Delta

theorem dennistonProjSet_def (δ : F) (Delta : Set F) :
    dennistonProjSet F δ Delta = pairToProj3 F '' dennistonSet F δ Delta := (rfl)

/-- Polar Denniston set `⋃ λ ∈ Λ, λ S` inside a quadratic extension `K / F`. -/
def polarDennistonSet {K : Type*} [Field K] [Algebra F K] (Lambda : Set F) : Set K :=
  ⋃ lam ∈ Lambda, {w : K | ∃ u ∈ unitCircle F K, w = algebraMap F K lam * u}

theorem polarDennistonSet_def {K : Type*} [Field K] [Algebra F K] (Lambda : Set F) :
    polarDennistonSet F Lambda =
      ⋃ lam ∈ Lambda, {w : K | ∃ u ∈ unitCircle F K, w = algebraMap F K lam * u} := (rfl)

end ExplicitF

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

@[simp, grind =]
theorem mem_dennistonCurve {δ lam : F} {p : F × F} :
    p ∈ dennistonCurve F δ lam ↔ p.1 ^ 2 + δ * p.1 * p.2 + p.2 ^ 2 = lam := Iff.rfl

@[simp, grind =]
theorem mem_dennistonSet {δ : F} {Delta : Set F} {p : F × F} :
    p ∈ dennistonSet F δ Delta ↔ p.1 ^ 2 + δ * p.1 * p.2 + p.2 ^ 2 ∈ Delta := by
  simp only [dennistonSet_def, Set.mem_iUnion, mem_dennistonCurve, exists_prop]
  exact ⟨fun ⟨_, hi, heq⟩ ↦ heq ▸ hi, fun h ↦ ⟨_, h, rfl⟩⟩

theorem pairToProj3_injective : Function.Injective (pairToProj3 F) := by
  intro p q h; rw [pairToProj3_def, pairToProj3_def, Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨c, hc⟩ := h; have hc1 : c = 1 := by simpa using congrFun hc 2
  ext <;> [simpa [hc1] using (congrFun hc 0).symm; simpa [hc1] using (congrFun hc 1).symm]

@[simp, grind =]
theorem mem_dennistonProjSet {δ : F} {Delta : Set F} {P : ℙ F (Fin 3 → F)} :
    P ∈ dennistonProjSet F δ Delta ↔ ∃ p ∈ dennistonSet F δ Delta, pairToProj3 F p = P := Iff.rfl

@[simp, grind =]
theorem mem_polarDennistonSet {Lambda : Set F} {w : K} :
    w ∈ polarDennistonSet F Lambda ↔
      ∃ lam ∈ Lambda, ∃ u ∈ unitCircle F K, w = algebraMap F K lam * u := by
  simp [polarDennistonSet_def]

/-- Projective image of `polarDennistonSet F Lambda` in `PG(2, q)` via `affineToProj3`. -/
noncomputable def polarDennistonArc {ξ : K} (hξ : ξ ∉ Set.range (algebraMap F K))
    (hKF : Module.finrank F K = 2) (Lambda : Set F) : Set (ℙ F (Fin 3 → F)) :=
  affineToProj3 hξ hKF '' polarDennistonSet F Lambda

theorem polarDennistonArc_def {ξ : K} (hξ : ξ ∉ Set.range (algebraMap F K))
    (hKF : Module.finrank F K = 2) (Lambda : Set F) :
    polarDennistonArc hξ hKF Lambda = affineToProj3 hξ hKF '' polarDennistonSet F Lambda := (rfl)

@[simp, grind =]
theorem mem_polarDennistonArc {ξ : K} (hξ : ξ ∉ Set.range (algebraMap F K))
    (hKF : Module.finrank F K = 2) {Lambda : Set F} {P : ℙ F (Fin 3 → F)} :
    P ∈ polarDennistonArc hξ hKF Lambda ↔
      ∃ w ∈ polarDennistonSet F Lambda, affineToProj3 hξ hKF w = P := Iff.rfl

end DennistonDefs

section PolarTheorem

variable {F K : Type*} [Field F] [Finite F] [CharP F 2] [Field K] [Algebra F K]

omit [Finite F] [CharP F 2] in
private lemma not_exists_root_of_irreducible_quad {δ : F}
    (hirr : Irreducible (X ^ 2 + C δ * X + 1 : F[X])) : ¬ ∃ t : F, t ^ 2 + δ * t + 1 = 0 := by
  rintro ⟨t, ht⟩
  have hdeg : (X ^ 2 + C δ * X + 1 : F[X]).natDegree = 2 := by compute_degree!
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr (by simp [ht] : (X ^ 2 + C δ * X + 1).IsRoot t)
  rcases hirr.isUnit_or_isUnit hq with hu | hu
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu; rw [natDegree_X_sub_C] at this; omega
  · have hq0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have := natDegree_mul (X_sub_C_ne_zero t) hu.ne_zero
    rw [← hq, hdeg, natDegree_X_sub_C, hq0] at this; omega

/-- Any root `u : K` of an irreducible quadratic `X^2 + δ X + 1` over `F` lies in `S \ F`
(hence `u ≠ 1`) and has relative trace `δ`. -/
theorem unitCircle_of_root_quadratic (hKF : Module.finrank F K = 2) {δ : F}
    (hirr : Irreducible (X ^ 2 + C δ * X + 1 : F[X])) {u : K}
    (hu_root : aeval u (X ^ 2 + C δ * X + 1) = 0) :
    u ∉ Set.range (algebraMap F K) ∧ u ≠ 1 ∧ u ∈ unitCircle F K ∧ Algebra.trace F K u = δ := by
  let _ := Fintype.ofFinite F
  have hno := not_exists_root_of_irreducible_quad hirr
  have hu_eq : u ^ 2 + algebraMap F K δ * u + 1 = 0 := by
    simpa [aeval_add, aeval_mul, aeval_C, aeval_X] using hu_root
  have hu_notF : u ∉ Set.range (algebraMap F K) := by
    rintro ⟨t, rfl⟩; refine hno ⟨t, (algebraMap F K).injective (by simpa using hu_eq)⟩
  have hcharK : CharP K 2 := charP_of_injective_algebraMap (algebraMap F K).injective 2
  have huq : u ^ Fintype.card F = algebraMap F K δ + u := by
    have h := TauCeti.FiniteField.pow_card_eq_neg_sub_of_not_exists_root (K := F) (L := K) hno
      (by rw [map_one]; exact hu_eq)
    rwa [CharTwo.neg_eq, sub_eq_add_neg, CharTwo.neg_eq] at h
  have htr : Algebra.trace F K u = δ := (algebraMap F K).injective <| by
    rw [trace_kf_eq_add_frobenius hKF, huq, add_left_comm, CharTwo.add_self_eq_zero, add_zero]
  have hnorm : u ∈ unitCircle F K := by
    rw [mem_unitCircle, ← (algebraMap F K).injective.eq_iff, norm_kf_eq_mul_frobenius hKF, huq,
      map_one, show u * (algebraMap F K δ + u) = u ^ 2 + algebraMap F K δ * u by ring,
      ← CharTwo.add_eq_zero]
    simpa [add_assoc] using hu_eq
  exact ⟨hu_notF, fun h ↦ hu_notF ⟨1, by rw [map_one, h]⟩, hnorm, htr⟩

/-- In the basis `{1, u}` for a root `u` of `X^2 + δ X + 1`,
`N_{K/F}(x + y u) = x^2 + δ x y + y^2`. -/
theorem norm_add_smul_eq_of_root (hKF : Module.finrank F K = 2) {δ : F}
    (hirr : Irreducible (X ^ 2 + C δ * X + 1 : F[X])) {u : K}
    (hu_root : aeval u (X ^ 2 + C δ * X + 1) = 0) (x y : F) :
    Algebra.norm F (algebraMap F K x + y • u) = x ^ 2 + δ * x * y + y ^ 2 := by
  let _ := Fintype.ofFinite F
  have : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
  obtain ⟨_, _, huS, htr⟩ := unitCircle_of_root_quadratic hKF hirr hu_root
  have hnorm : Algebra.norm F (algebraMap F K x + y • u) =
      Algebra.norm F (algebraMap F K x) + Algebra.norm F (y • u) +
        Algebra.trace F K (algebraMap F K x * (y • u) ^ Fintype.card F) := by
    apply (algebraMap F K).injective
    have hadd := map_add (FiniteField.frobeniusAlgHom F K) (algebraMap F K x) (y • u)
    simp only [FiniteField.frobeniusAlgHom_apply] at hadd
    simp only [norm_kf_eq_mul_frobenius hKF, trace_kf_eq_add_frobenius hKF, map_add]
    rw [hadd, mul_pow, frobenius_card_comp_self hKF, frobenius_algebraMap]
    ring
  have h1 : Algebra.norm F (algebraMap F K x) = x ^ 2 := by rw [Algebra.norm_algebraMap, hKF]
  have h2 : Algebra.norm F (y • u) = y ^ 2 := by
    rw [Algebra.smul_def, map_mul, Algebra.norm_algebraMap, hKF, mem_unitCircle.mp huS, mul_one]
  have h3 : Algebra.trace F K (algebraMap F K x * (y • u) ^ Fintype.card F) = δ * x * y := by
    have htrq : Algebra.trace F K (u ^ Fintype.card F) = δ := (algebraMap F K).injective <| by
      rw [trace_kf_eq_add_frobenius hKF, frobenius_card_comp_self hKF, add_comm,
        ← trace_kf_eq_add_frobenius hKF, htr]
    have harg : algebraMap F K x * (y • u) ^ Fintype.card F =
        (x * y) • u ^ Fintype.card F := by
      rw [Algebra.smul_def, mul_pow, frobenius_algebraMap, Algebra.smul_def, map_mul]
      ring
    rw [harg, map_smul, smul_eq_mul, htrq]; ring
  rw [hnorm, h1, h2, h3]; ring

/-- **Theorem 2 (Equation (2), Section 4)**: polar-coordinate equivalence between
`polarDennistonSet F Lambda` and `dennistonSet F δ (sq '' Lambda)`. -/
theorem dennistonSet_eq_polarDennistonSet (hKF : Module.finrank F K = 2) {δ : F}
    (hirr : Irreducible (X ^ 2 + C δ * X + 1 : F[X])) {u : K}
    (hu_root : aeval u (X ^ 2 + C δ * X + 1) = 0) (Lambda : Set F) (x y : F) :
    algebraMap F K x + y • u ∈ polarDennistonSet F Lambda ↔
      (x, y) ∈ dennistonSet F δ ((fun lam : F ↦ lam ^ 2) '' Lambda) := by
  have : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
  rw [mem_polarDennistonSet, mem_dennistonSet]
  constructor
  · rintro ⟨lam, hlam, v, hvS, heq⟩
    exact ⟨lam, hlam, by rw [← norm_add_smul_eq_of_root hKF hirr hu_root x y, heq, map_mul,
      Algebra.norm_algebraMap, hKF, mem_unitCircle.mp hvS, mul_one]⟩
  · rintro ⟨lam, hlam, heq⟩; dsimp only at heq
    rw [← norm_add_smul_eq_of_root hKF hirr hu_root x y] at heq
    by_cases h0 : lam = 0
    · subst h0
      have heq0 : Algebra.norm F (algebraMap F K x + y • u) = 0 :=
        heq.symm.trans (zero_pow (by norm_num))
      rw [Algebra.norm_eq_zero_iff] at heq0
      exact ⟨0, hlam, 1, by rw [mem_unitCircle, map_one], by rw [heq0, map_zero, zero_mul]⟩
    · refine ⟨lam, hlam, (algebraMap F K x + y • u) * (algebraMap F K lam)⁻¹, ?_, ?_⟩
      · rw [mem_unitCircle, map_mul, Algebra.norm_inv, Algebra.norm_algebraMap, hKF, ← heq,
          mul_inv_cancel₀ (pow_ne_zero 2 h0)]
      · rw [mul_left_comm, mul_inv_cancel₀ ((map_ne_zero (algebraMap F K)).mpr h0), mul_one]

/-- Projective identification `dennistonProjSet F δ (sq '' Lambda) = polarDennistonArc`. -/
theorem dennistonProjSet_eq_polarDennistonArc (hKF : Module.finrank F K = 2) {δ : F}
    (hirr : Irreducible (X ^ 2 + C δ * X + 1 : F[X])) {u : K}
    (hu_root : aeval u (X ^ 2 + C δ * X + 1) = 0)
    (hu_notF : u ∉ Set.range (algebraMap F K) :=
      (unitCircle_of_root_quadratic hKF hirr hu_root).1) (Lambda : Set F) :
    dennistonProjSet F δ ((fun lam : F ↦ lam ^ 2) '' Lambda) =
      polarDennistonArc hu_notF hKF Lambda := by
  have hpt (x y : F) : pairToProj3 F (x, y) =
      affineToProj3 hu_notF hKF (algebraMap F K x + y • u) := by
    rw [pairToProj3_def, affineToProj3_eq_mk]
    have h01 := polarBasis_repr_add_smul hu_notF hKF x y
    congr 1; ext r; fin_cases r <;> [exact h01.1.symm; exact h01.2.symm; rfl]
  ext P; constructor
  · rintro ⟨⟨x, y⟩, hxy, rfl⟩
    exact ⟨algebraMap F K x + y • u,
      (dennistonSet_eq_polarDennistonSet hKF hirr hu_root Lambda x y).mpr hxy, (hpt x y).symm⟩
  · rintro ⟨w, hw, rfl⟩
    let x := (polarBasis hu_notF hKF).repr w 0; let y := (polarBasis hu_notF hKF).repr w 1
    rw [eq_polarBasis_repr hu_notF hKF w] at hw ⊢
    exact ⟨(x, y), (dennistonSet_eq_polarDennistonSet hKF hirr hu_root Lambda x y).mp hw, hpt x y⟩

end PolarTheorem

/-! ### 3. Denniston Maximal-Arc Equivalence (Equation (1)) -/

section DennistonEquivalence

private lemma delta_ne_zero_of_irred {F : Type*} [Field F] [CharP F 2] {δ : F}
    (hirr : Irreducible (X ^ 2 + C δ * X + 1 : F[X])) : δ ≠ 0 := by
  rintro rfl
  exact not_exists_root_of_irreducible_quad hirr ⟨1, by simp [CharTwo.add_self_eq_zero]⟩

private lemma quad_form_eq_zero_iff {F : Type*} [Field F] {δ : F}
    (hirr : Irreducible (X ^ 2 + C δ * X + 1 : F[X])) (x y : F) :
    x ^ 2 + δ * x * y + y ^ 2 = 0 ↔ x = 0 ∧ y = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hy⟩ ↦ by simp [hx, hy]⟩
  by_cases hy : y = 0
  · subst hy; simp only [mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0)] at h
    exact ⟨sq_eq_zero_iff.mp h, rfl⟩
  · exfalso; refine not_exists_root_of_irreducible_quad hirr ⟨x * y⁻¹, ?_⟩
    calc (x * y⁻¹) ^ 2 + δ * (x * y⁻¹) + 1 = (x ^ 2 + δ * x * y + y ^ 2) * (y⁻¹) ^ 2 := by
          field_simp
      _ = 0 := by rw [h, zero_mul]

private lemma one_add_mul_add_sq_ne_zero {F : Type*} [Field F] {δ : F}
    (hirr : Irreducible (X ^ 2 + C δ * X + 1 : F[X])) (u : F) : 1 + δ * u + u ^ 2 ≠ 0 :=
  fun h ↦ one_ne_zero ((quad_form_eq_zero_iff hirr u 1).mp (by linear_combination h)).2

private lemma sq_bijective {F : Type*} [Field F] [Finite F] [CharP F 2] :
    Function.Bijective (fun x : F ↦ x ^ 2) :=
  ⟨fun x y h ↦ sub_eq_zero.mp (eq_zero_of_pow_eq_zero (by
    rw [CharTwo.sub_eq_add, CharTwo.add_sq, show x ^ 2 + y ^ 2 = 0 from by
      dsimp at h; rw [h, CharTwo.add_self_eq_zero]])),
    fun y ↦ let ⟨x, hx⟩ := FiniteField.isSquare_of_char_two (ringChar.eq F 2) y
      ⟨x, by dsimp only; rw [sq, ← hx]⟩⟩

private lemma ncard_dennistonCurve_zero {F : Type*} [Field F] {δ : F}
    (hirr : Irreducible (X ^ 2 + C δ * X + 1 : F[X])) : (dennistonCurve F δ 0).ncard = 1 := by
  have heq : dennistonCurve F δ 0 = {(0, 0)} := by
    ext ⟨x, y⟩; simp [quad_form_eq_zero_iff hirr]
  rw [heq, Set.ncard_singleton]

private lemma ncard_dennistonCurve_ne_zero {F : Type*} [Field F] [Fintype F] [CharP F 2] {δ : F}
    (hirr : Irreducible (X ^ 2 + C δ * X + 1 : F[X])) {lam : F} (h0 : lam ≠ 0) :
    (dennistonCurve F δ lam).ncard = Fintype.card F + 1 := by
  classical
  obtain ⟨K, _, _, _, _, hKF, _, hsplit⟩ := exists_quadratic_extension_char_two F
  obtain ⟨u, hu_root⟩ := hsplit (X ^ 2 + C δ * X + 1) hirr (by compute_degree!)
  obtain ⟨hu_notF, _, _, _⟩ := unitCircle_of_root_quadratic hKF hirr hu_root
  have : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
  let e : F × F ≃ K :=
    { toFun := fun p ↦ algebraMap F K p.1 + p.2 • u
      invFun := fun w ↦ ((polarBasis hu_notF hKF).repr w 0, (polarBasis hu_notF hKF).repr w 1)
      left_inv := fun ⟨x, y⟩ ↦ Prod.ext (polarBasis_repr_add_smul hu_notF hKF x y).1
        (polarBasis_repr_add_smul hu_notF hKF x y).2
      right_inv := fun w ↦ (eq_polarBasis_repr hu_notF hKF w).symm }
  obtain ⟨w₀, hw₀⟩ := FiniteField.unitsMap_norm_surjective F K (Units.mk0 lam h0)
  have hbij : Set.BijOn (fun v : unitCircleSubgroup F K ↦ e.symm ((w₀ * (v : Kˣ) : Kˣ) : K))
      Set.univ (dennistonCurve F δ lam) := by
    refine ⟨fun v _ ↦ ?_, fun v₁ _ v₂ _ h ↦
      Subtype.ext (Units.ext (by simpa using e.symm.injective h)), fun p hp ↦ ?_⟩
    · rw [mem_dennistonCurve, ← norm_add_smul_eq_of_root hKF hirr hu_root]
      change Algebra.norm F (e (e.symm _)) = lam
      rw [e.apply_symm_apply]
      simpa [map_mul, mem_unitCircleSubgroup.mp v.2] using congrArg Units.val hw₀
    · have hp_norm : Algebra.norm F (e p) = lam := by
        change Algebra.norm F (algebraMap F K p.1 + p.2 • u) = lam
        rw [norm_add_smul_eq_of_root hKF hirr hu_root]; exact mem_dennistonCurve.mp hp
      have hp0 : e p ≠ 0 := Algebra.norm_ne_zero_iff.mp (hp_norm ▸ h0)
      let v₀ : Kˣ := w₀⁻¹ * Units.mk0 (e p) hp0
      have hv₀ : v₀ ∈ unitCircleSubgroup F K := by
        rw [mem_unitCircleSubgroup, Units.val_mul, map_mul, Units.val_inv_eq_inv_val,
          Algebra.norm_inv, Units.val_mk0, hp_norm,
          show Algebra.norm F (w₀ : K) = lam from congrArg Units.val hw₀,
          inv_mul_cancel₀ h0]
      exact ⟨⟨v₀, hv₀⟩, Set.mem_univ _, by simp [v₀]⟩
  rw [← Nat.card_coe_set_eq, Nat.card_congr ((Set.BijOn.equiv _ hbij).symm.trans
    (Equiv.Set.univ _)), natCard_unitCircleSubgroup hKF]

private lemma ncard_dennistonSet_sum {F : Type*} [Field F] [Finite F] {δ : F} (Delta : Set F) :
    (dennistonSet F δ Delta).ncard =
      ∑ lam ∈ Delta.toFinite.toFinset, (dennistonCurve F δ lam).ncard := by
  let _ := Fintype.ofFinite F; classical
  let s := Delta.toFinite.toFinset
  let f : F → Finset (F × F) := fun lam ↦ (dennistonCurve F δ lam).toFinite.toFinset
  have hpart : (dennistonSet F δ Delta).toFinite.toFinset = s.biUnion f := by
    ext ⟨x, y⟩; simp only [Set.Finite.mem_toFinset, mem_dennistonSet, Finset.mem_biUnion, s, f,
      mem_dennistonCurve]
    exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, h1, h2⟩ ↦ h2 ▸ h1⟩
  have hdisj : (s : Set F).PairwiseDisjoint f := fun l₁ _ l₂ _ hne ↦
    Finset.disjoint_left.mpr fun p h1 h2 ↦ hne <| by
      simp only [f, Set.Finite.mem_toFinset, mem_dennistonCurve] at h1 h2; exact h1.symm.trans h2
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _), hpart, Finset.card_biUnion hdisj]
  simp_rw [f, ← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  exact Finset.sum_congr (by ext; simp [s]) fun _ _ ↦ rfl

private lemma ncard_dennistonProjSet_of_zero_mem {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {δ : F} (hirr : Irreducible (X ^ 2 + C δ * X + 1 : F[X])) {Delta : Set F}
    (h0 : (0 : F) ∈ Delta) :
    (dennistonProjSet F δ Delta).ncard = (Fintype.card F + 1) * (Delta.ncard - 1) + 1 := by
  classical
  rw [dennistonProjSet_def, Set.ncard_image_of_injective _ pairToProj3_injective,
    ncard_dennistonSet_sum]
  let s := Delta.toFinite.toFinset
  have h0s : (0 : F) ∈ s := (Set.Finite.mem_toFinset _).mpr h0
  rw [← Finset.add_sum_erase s _ h0s, ncard_dennistonCurve_zero hirr]
  have hsum : ∑ lam ∈ s.erase 0, (dennistonCurve F δ lam).ncard =
      ∑ _lam ∈ s.erase 0, (Fintype.card F + 1) :=
    Finset.sum_congr rfl fun lam hl ↦
      ncard_dennistonCurve_ne_zero hirr (Finset.ne_of_mem_erase hl)
  rw [hsum, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem h0s,
    Set.ncard_eq_toFinset_card Delta (Set.toFinite _)]; ring

private lemma ncard_dennistonProjSet_of_zero_notMem {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {δ : F} (hirr : Irreducible (X ^ 2 + C δ * X + 1 : F[X])) {Delta : Set F}
    (h0 : (0 : F) ∉ Delta) :
    (dennistonProjSet F δ Delta).ncard = Delta.ncard * (Fintype.card F + 1) := by
  classical
  rw [dennistonProjSet_def, Set.ncard_image_of_injective _ pairToProj3_injective,
    ncard_dennistonSet_sum]
  have hsum : ∑ lam ∈ Delta.toFinite.toFinset, (dennistonCurve F δ lam).ncard =
      ∑ _lam ∈ Delta.toFinite.toFinset, (Fintype.card F + 1) :=
    Finset.sum_congr rfl fun lam hl ↦
      ncard_dennistonCurve_ne_zero hirr fun heq ↦ h0 (heq ▸ (Set.Finite.mem_toFinset _).mp hl)
  rw [hsum, Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card Delta (Set.toFinite _)]

private lemma pairToProj3_submodule_le_orthHyperplane {F : Type*} [Field F] (a b c x y : F) :
    (pairToProj3 F (x, y)).submodule ≤ orthHyperplane ![a, b, c] ↔ a * x + b * y + c = 0 := by
  rw [pairToProj3_def, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem,
    mem_orthHyperplane]
  simp [dotProduct, Fin.sum_univ_three, add_assoc]

private lemma ncard_line_inter_dennistonProjSet_through_origin {F : Type*} [Field F] [Finite F]
    [CharP F 2] {δ : F} (hirr : Irreducible (X ^ 2 + C δ * X + 1 : F[X])) (Delta : Set F)
    {a b : F} (hab : a ≠ 0 ∨ b ≠ 0) :
    {P : ℙ F (Fin 3 → F) | P ∈ dennistonProjSet F δ Delta ∧
      P.submodule ≤ orthHyperplane ![a, b, 0]}.ncard = Delta.ncard := by
  let S₀ : Set F := {s : F | s ^ 2 * (b ^ 2 + δ * b * a + a ^ 2) ∈ Delta}
  have hμ0 : b ^ 2 + δ * b * a + a ^ 2 ≠ 0 := fun h ↦ by
    rcases (quad_form_eq_zero_iff hirr b a).mp h with ⟨rfl, rfl⟩
    exact hab.elim (fun h ↦ h rfl) (fun h ↦ h rfl)
  have hbij1 : Set.BijOn (fun s : F ↦ pairToProj3 F (s * b, s * a)) S₀
      {P : ℙ F (Fin 3 → F) | P ∈ dennistonProjSet F δ Delta ∧
        P.submodule ≤ orthHyperplane ![a, b, 0]} := by
    refine ⟨fun s hs ↦ ⟨⟨(s * b, s * a), ?_, rfl⟩, ?_⟩, fun s₁ _ s₂ _ h ↦ ?_, ?_⟩
    · rw [mem_dennistonSet]
      exact (show (s * b) ^ 2 + δ * (s * b) * (s * a) + (s * a) ^ 2 =
        s ^ 2 * (b ^ 2 + δ * b * a + a ^ 2) by ring) ▸ hs
    · rw [pairToProj3_submodule_le_orthHyperplane, add_zero,
        show a * (s * b) + b * (s * a) = s * (a * b) + s * (a * b) by ring,
        CharTwo.add_self_eq_zero]
    · have hp := pairToProj3_injective h
      exact hab.elim (fun ha ↦ mul_right_cancel₀ ha (congrArg Prod.snd hp))
        (fun hb ↦ mul_right_cancel₀ hb (congrArg Prod.fst hp))
    · rintro P ⟨⟨⟨x, y⟩, hxy, rfl⟩, hPL⟩
      rw [pairToProj3_submodule_le_orthHyperplane, add_zero, CharTwo.add_eq_zero] at hPL
      obtain ⟨s, hsb, hsa⟩ : ∃ s : F, s * b = x ∧ s * a = y := hab.elim
        (fun ha ↦ ⟨y * a⁻¹, by field_simp [ha]; rw [mul_comm y b, ← hPL], by field_simp [ha]⟩)
        (fun hb ↦ ⟨x * b⁻¹, by field_simp [hb], by field_simp [hb]; rw [mul_comm x a, hPL]⟩)
      refine ⟨s, ?_, by simp only [hsb, hsa]⟩
      rw [Set.mem_ofPred_eq, show s ^ 2 * (b ^ 2 + δ * b * a + a ^ 2) =
        (s * b) ^ 2 + δ * (s * b) * (s * a) + (s * a) ^ 2 by ring, hsb, hsa]
      exact mem_dennistonSet.mp hxy
  have hbij2 : Set.BijOn (fun s : F ↦ s ^ 2 * (b ^ 2 + δ * b * a + a ^ 2)) S₀ Delta :=
    ⟨fun _ hs ↦ hs, fun _ _ _ _ h ↦ sq_bijective.injective (mul_right_cancel₀ hμ0 h), fun d hd ↦
      let ⟨s, hs⟩ := sq_bijective.surjective (d * (b ^ 2 + δ * b * a + a ^ 2)⁻¹)
      ⟨s, by dsimp only at hs; rw [Set.mem_ofPred_eq, hs, mul_assoc, inv_mul_cancel₀ hμ0, mul_one]
             exact hd, by dsimp only at hs ⊢; rw [hs, mul_assoc, inv_mul_cancel₀ hμ0, mul_one]⟩⟩
  rw [← hbij1.ncard_eq, hbij2.ncard_eq]

private noncomputable def halfTrace (F : Type*) [Field F] [CharP F 2] : F →+ ZMod 2 :=
  let _ : Algebra (ZMod 2) F := ZMod.algebra F 2
  (Algebra.trace (ZMod 2) F).toAddMonoidHom

private lemma halfTrace_sq_add_self {F : Type*} [Field F] [Finite F] [CharP F 2] (z : F) :
    halfTrace F (z ^ 2 + z) = 0 := by
  let _ := Fintype.ofFinite F
  let _ : Algebra (ZMod 2) F := ZMod.algebra F 2
  apply (algebraMap (ZMod 2) F).injective
  rw [map_zero]
  change algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F (z ^ 2 + z)) = 0
  rw [FiniteField.algebraMap_trace_eq_sum_pow]
  set m := Module.finrank (ZMod 2) F
  have hcard : Nat.card F = 2 ^ m := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F), Nat.card_zmod]
  have hterm : ∀ i : ℕ, (z ^ 2 + z) ^ (Nat.card (ZMod 2) ^ i) =
      z ^ (2 ^ (i + 1)) + z ^ (2 ^ i) := by
    intro i; rw [Nat.card_zmod]
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ (2 : ℕ) i, pow_mul, ih, CharTwo.add_sq, ← pow_mul, ← pow_mul,
        ← pow_succ (2 : ℕ) (i + 1), ← pow_succ (2 : ℕ) i]
  simp_rw [hterm]
  have hsub : ∀ i : ℕ, z ^ (2 ^ (i + 1)) + z ^ (2 ^ i) = z ^ (2 ^ (i + 1)) - z ^ (2 ^ i) :=
    fun i ↦ by rw [sub_eq_add_neg, CharTwo.neg_eq]
  simp_rw [hsub]
  rw [Finset.sum_range_sub (fun i ↦ z ^ (2 ^ i)), pow_zero, pow_one, ← hcard,
    Nat.card_eq_fintype_card, FiniteField.pow_card, sub_self]

private lemma halfTrace_surjective {F : Type*} [Field F] [Finite F] [CharP F 2] :
    Function.Surjective (halfTrace F) := by
  let _ := Fintype.ofFinite F
  let _ : Algebra (ZMod 2) F := ZMod.algebra F 2
  have hex : ∃ y : F, halfTrace F y ≠ 0 := by
    by_contra hall; push Not at hall
    set m := Module.finrank (ZMod 2) F
    have hm : 0 < m := Module.finrank_pos
    let P : F[X] := ∑ i ∈ Finset.range m, X ^ (2 ^ i)
    have hP_eval : ∀ y : F, P.eval y = 0 := fun y ↦ by
      have hy := congrArg (algebraMap (ZMod 2) F) (hall y)
      rw [map_zero] at hy
      change algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F y) = 0 at hy
      rw [FiniteField.algebraMap_trace_eq_sum_pow] at hy
      simpa [P, Nat.card_zmod, Polynomial.eval_finsetSum] using hy
    have hP_ne : P ≠ 0 := by
      intro h0
      have hcoeff : P.coeff (2 ^ (m - 1)) = 1 := by
        dsimp only [P]
        rw [← Polynomial.lcoeff_apply, map_sum]
        simp_rw [Polynomial.lcoeff_apply, coeff_X_pow]
        rw [Finset.sum_eq_single (m - 1)]
        · simp
        · intro i _ hi
          exact ite_eq_right_iff.mpr fun heq ↦
            absurd (Nat.pow_right_injective (by norm_num : 1 < 2) heq.symm) hi
        · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.sub_lt hm zero_lt_one)) hmem
      rw [h0, coeff_zero] at hcoeff; exact zero_ne_one hcoeff
    have hP_deg : P.natDegree < Fintype.card F := by
      have hle : P.natDegree ≤ 2 ^ (m - 1) := by
        refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
        rw [natDegree_X_pow]
        exact Nat.pow_le_pow_right (by norm_num) (Nat.le_pred_of_lt (Finset.mem_range.mp hi))
      have hcard : Fintype.card F = 2 ^ m := by
        rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := F), ZMod.card]
      have hlt : 2 ^ (m - 1) < 2 ^ m :=
        Nat.pow_lt_pow_right (by norm_num) (Nat.sub_lt hm zero_lt_one)
      omega
    have hroots : (Finset.univ : Finset F).card ≤ P.roots.card := by
      have : (Finset.univ : Finset F).val ≤ P.roots := by
        rw [Multiset.le_iff_subset Finset.univ.nodup]
        intro y _; exact (mem_roots hP_ne).mpr (hP_eval y)
      exact Multiset.card_le_card this
    have := Polynomial.card_roots' P
    rw [Finset.card_univ] at hroots; omega
  obtain ⟨y, hy⟩ := hex
  have hy1 : halfTrace F y = 1 := ((by decide : ∀ c : ZMod 2, c = 1 ↔ c ≠ 0) _).mpr hy
  intro c; fin_cases c
  · exact ⟨0, map_zero _⟩
  · exact ⟨y, hy1⟩

private lemma halfTrace_eq_zero_iff {F : Type*} [Field F] [Finite F] [CharP F 2] (w : F) :
    halfTrace F w = 0 ↔ ∃ z : F, z ^ 2 + z = w := by
  let _ := Fintype.ofFinite F
  let f : F →+ F :=
    { toFun := fun z ↦ z ^ 2 + z
      map_zero' := by simp
      map_add' := fun x y ↦ by rw [CharTwo.add_sq]; ring }
  have hker_f : Nat.card f.ker = 2 := by
    classical
    have hset : (f.ker : Set F) = {0, 1} := by
      ext z
      change z ^ 2 + z = 0 ↔ z = 0 ∨ z = 1
      rw [show z ^ 2 + z = z * (z + 1) by ring, mul_eq_zero, CharTwo.add_eq_zero]
    change Nat.card (f.ker : Set F) = 2
    rw [Nat.card_coe_set_eq, hset, Set.ncard_pair zero_ne_one]
  have hrange_f : Nat.card f.range = Fintype.card F / 2 := by
    have hmul := AddSubgroup.card_mul_index f.ker
    rw [hker_f, AddSubgroup.index_eq_card,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv,
      Nat.card_eq_fintype_card (α := F)] at hmul
    omega
  have hker_tr : Nat.card (halfTrace F).ker = Fintype.card F / 2 := by
    have hmul := AddSubgroup.card_mul_index (halfTrace F).ker
    have htop : (halfTrace F).range = ⊤ :=
      AddMonoidHom.range_eq_top.mpr halfTrace_surjective
    rw [AddSubgroup.index_eq_card,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (halfTrace F)).toEquiv,
      htop, Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_zmod,
      Nat.card_eq_fintype_card (α := F)] at hmul
    omega
  have hsub : f.range ≤ (halfTrace F).ker := by
    rintro w ⟨z, rfl⟩; exact halfTrace_sq_add_self z
  have heq : f.range = (halfTrace F).ker :=
    AddSubgroup.eq_of_le_of_card_ge hsub (by rw [hrange_f, hker_tr])
  change w ∈ (halfTrace F).ker ↔ w ∈ f.range
  rw [heq]

private lemma halfTrace_eq_one_iff {F : Type*} [Field F] [CharP F 2] (w : F) :
    halfTrace F w = 1 ↔ halfTrace F w ≠ 0 :=
  (by decide : ∀ c : ZMod 2, c = 1 ↔ c ≠ 0) (halfTrace F w)

private lemma ncard_artinSchreier_fiber_of_zero {F : Type*} [Field F] [Finite F] [CharP F 2]
    {w : F} (hw : halfTrace F w = 0) : {z : F | z ^ 2 + z = w}.ncard = 2 := by
  obtain ⟨z₀, rfl⟩ := (halfTrace_eq_zero_iff w).mp hw
  have hset : {z : F | z ^ 2 + z = z₀ ^ 2 + z₀} = {z₀, z₀ + 1} := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hdiff : z ^ 2 + z = z₀ ^ 2 + z₀ ↔ (z - z₀) * ((z - z₀) + 1) = 0 := by
      have h1 : (z - z₀) * ((z - z₀) + 1) = (z - z₀) ^ 2 + (z - z₀) := by ring
      rw [h1, CharTwo.sub_eq_add, CharTwo.add_sq, ← CharTwo.add_eq_zero]
      constructor <;> intro h <;> linear_combination h
    rw [hdiff, mul_eq_zero, CharTwo.add_eq_zero, sub_eq_zero, sub_eq_iff_eq_add, add_comm 1 z₀]
  rw [hset, Set.ncard_pair (fun h ↦ by simp at h)]

private lemma halfTrace_inv_sq_eq_one {F : Type*} [Field F] [Finite F] [CharP F 2] {δ : F}
    (hirr : Irreducible (X ^ 2 + C δ * X + 1 : F[X])) (u : F) :
    halfTrace F ((1 + δ * u + u ^ 2) * (δ ^ 2)⁻¹) = 1 := by
  rw [halfTrace_eq_one_iff]; simp only [ne_eq, halfTrace_eq_zero_iff]
  rintro ⟨z, hz⟩
  have hδ := delta_ne_zero_of_irred hirr
  refine not_exists_root_of_irreducible_quad hirr ⟨u + δ * z, ?_⟩
  have hmul : (u + δ * z) ^ 2 + δ * (u + δ * z) + 1 =
      (1 + δ * u + u ^ 2) + δ ^ 2 * (z ^ 2 + z) := by rw [CharTwo.add_sq]; ring
  rw [hmul, hz, mul_comm _ (δ ^ 2)⁻¹, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hδ), one_mul,
    CharTwo.add_self_eq_zero]

private lemma halfTrace_nondeg {F : Type*} [Field F] [Finite F] [CharP F 2] (a : F) :
    (∀ z : F, halfTrace F (a * z) = 0) ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun h z ↦ by simp [h]⟩
  by_contra ha
  obtain ⟨y, hy⟩ := halfTrace_surjective (F := F) 1
  have h1 := h (a⁻¹ * y)
  rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul, hy] at h1
  exact one_ne_zero h1

private lemma sum_halfTrace_sign_ne_zero {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {w : F} (hw : w ≠ 0) :
    (∑ a : F, if halfTrace F (a * w) = 0 then (1 : ℤ) else -1) = 0 := by
  classical
  have hbij : Function.Bijective (fun a : F ↦ a * w) :=
    ⟨mul_left_injective₀ hw,
      fun y ↦ ⟨y * w⁻¹, by dsimp; rw [mul_assoc, inv_mul_cancel₀ hw, mul_one]⟩⟩
  rw [Fintype.sum_bijective (fun a : F ↦ a * w) hbij _
    (fun x : F ↦ if halfTrace F x = 0 then (1 : ℤ) else -1) (fun _ ↦ rfl)]
  have hmul := AddSubgroup.card_mul_index (halfTrace F).ker
  have htop : (halfTrace F).range = ⊤ := AddMonoidHom.range_eq_top.mpr halfTrace_surjective
  rw [AddSubgroup.index_eq_card,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (halfTrace F)).toEquiv, htop,
    Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_zmod] at hmul
  have hker : (Finset.univ.filter fun x : F ↦ halfTrace F x = 0).card =
      Nat.card (halfTrace F).ker := by
    rw [Nat.card_eq_fintype_card (α := (halfTrace F).ker)]
    refine (Fintype.card_of_subtype (Finset.univ.filter fun x : F ↦ halfTrace F x = 0)
      fun x ↦ ?_).symm
    simp [AddMonoidHom.mem_ker]
  have hcompl : (Finset.univ.filter fun x : F ↦ halfTrace F x ≠ 0).card =
      Fintype.card F - (Finset.univ.filter fun x : F ↦ halfTrace F x = 0).card := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun x : F ↦ halfTrace F x = 0)
    simp only [Finset.card_univ, ne_eq] at this ⊢; omega
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one,
    mul_neg_one, hcompl, hker]
  have hcard_eq : Fintype.card F = Nat.card F := Nat.card_eq_fintype_card.symm
  omega

private lemma ncard_line_inter_dennistonProjSet_infty {F : Type*} [Field F] {δ : F}
    (Delta : Set F) :
    {P : ℙ F (Fin 3 → F) | P ∈ dennistonProjSet F δ Delta ∧
      P.submodule ≤ orthHyperplane ![0, 0, 1]}.ncard = 0 := by
  have he : {P : ℙ F (Fin 3 → F) | P ∈ dennistonProjSet F δ Delta ∧
      P.submodule ≤ orthHyperplane ![0, 0, 1]} = ∅ := by
    ext P; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨⟨x, y⟩, _, rfl⟩ hle
    rw [pairToProj3_submodule_le_orthHyperplane] at hle
    simp at hle
  rw [he, Set.ncard_empty]

private lemma ncard_curve_inter_affine_line {F : Type*} [Field F] [Finite F] [DecidableEq F]
    [CharP F 2] {δ : F} (hirr : Irreducible (X ^ 2 + C δ * X + 1 : F[X])) {a b lam : F}
    (hab : a ≠ 0 ∨ b ≠ 0) :
    let u : F := if b ≠ 0 then a * b⁻¹ else 0
    let c : F := (if b ≠ 0 then b ^ 2 else a ^ 2) * (1 + δ * u + u ^ 2) * (δ ^ 2)⁻¹
    {p : F × F | p ∈ dennistonCurve F δ lam ∧ a * p.1 + b * p.2 + 1 = 0}.ncard =
      if halfTrace F (c * lam) = 1 then 2 else 0 := by
  intro u c
  have hδ : δ ≠ 0 := delta_ne_zero_of_irred hirr
  have hα : 1 + δ * u + u ^ 2 ≠ 0 := one_add_mul_add_sq_ne_zero hirr u
  let w : F := c * lam + (1 + δ * u + u ^ 2) * (δ ^ 2)⁻¹
  have hnc : {p : F × F | p ∈ dennistonCurve F δ lam ∧ a * p.1 + b * p.2 + 1 = 0}.ncard =
      {z : F | z ^ 2 + z = w}.ncard := by
    by_cases hb : b ≠ 0
    · have hu : u = a * b⁻¹ := by simp [u, hb]
      have hc_eq : c = b ^ 2 * (1 + δ * u + u ^ 2) * (δ ^ 2)⁻¹ := by simp [c, hb]
      let α : F := 1 + δ * u + u ^ 2
      have hα' : α ≠ 0 := hα
      have hc0 : c ≠ 0 := by
        rw [hc_eq]
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hb) hα') (inv_ne_zero (pow_ne_zero 2 hδ))
      have hline (x y : F) : a * x + b * y + 1 = 0 ↔ y = u * x + b⁻¹ := by
        rw [hu]
        have hmul : a * x + b * y + 1 = b * (y + (a * b⁻¹ * x + b⁻¹)) := by
          field_simp [hb]; ring
        rw [hmul, mul_eq_zero_iff_left hb, CharTwo.add_eq_zero]
      have hquad (x : F) :
          x ^ 2 + δ * x * (u * x + b⁻¹) + (u * x + b⁻¹) ^ 2 = lam ↔
            ((α * b * δ⁻¹) * x) ^ 2 + (α * b * δ⁻¹) * x = w := by
        have hpoly : c * (x ^ 2 + δ * x * (u * x + b⁻¹) + (u * x + b⁻¹) ^ 2) =
            ((α * b * δ⁻¹) * x) ^ 2 + (α * b * δ⁻¹) * x + α * (δ ^ 2)⁻¹ := by
          rw [hc_eq, CharTwo.add_sq]
          have hsub : x ^ 2 + δ * x * (u * x + b⁻¹) + ((u * x) ^ 2 + (b⁻¹) ^ 2) =
              α * x ^ 2 + δ * b⁻¹ * x + (b⁻¹) ^ 2 := by dsimp [α]; ring
          change b ^ 2 * α * (δ ^ 2)⁻¹ *
              (x ^ 2 + δ * x * (u * x + b⁻¹) + ((u * x) ^ 2 + (b⁻¹) ^ 2)) = _
          rw [hsub]; field_simp [hb, hδ]
        rw [← mul_right_inj' hc0, hpoly]
        change _ + α * (δ ^ 2)⁻¹ = c * lam ↔ _ = c * lam + α * (δ ^ 2)⁻¹
        rw [← CharTwo.add_eq_zero, add_assoc, CharTwo.add_eq_zero,
          add_comm (α * (δ ^ 2)⁻¹) (c * lam)]
      have hbij : Set.BijOn (fun p : F × F ↦ (α * b * δ⁻¹) * p.1)
          {p : F × F | p ∈ dennistonCurve F δ lam ∧ a * p.1 + b * p.2 + 1 = 0}
          {z : F | z ^ 2 + z = w} := by
        refine ⟨fun ⟨x, y⟩ ⟨hc, hl⟩ ↦ ?_, fun ⟨x₁, y₁⟩ ⟨_, hl₁⟩ ⟨x₂, y₂⟩ ⟨_, hl₂⟩ h ↦ ?_, ?_⟩
        · have hy := (hline x y).mp hl
          rw [Set.mem_ofPred_eq, ← hquad x, ← hy]
          exact mem_dennistonCurve.mp hc
        · have hx12 : x₁ = x₂ :=
            mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hα' hb) (inv_ne_zero hδ)) h
          have hy12 : y₁ = y₂ := ((hline x₁ y₁).mp hl₁).trans (hx12 ▸ ((hline x₂ y₂).mp hl₂).symm)
          exact Prod.ext hx12 hy12
        · intro z hz
          let x : F := (δ * b⁻¹ * α⁻¹) * z
          have hx_eq : (α * b * δ⁻¹) * x = z := by
            calc (α * b * δ⁻¹) * x = (α * α⁻¹) * (b * b⁻¹) * (δ⁻¹ * δ) * z := by
                  dsimp [x]; ring
              _ = z := by
                rw [mul_inv_cancel₀ hα', mul_inv_cancel₀ hb, inv_mul_cancel₀ hδ, mul_one, mul_one,
                  one_mul]
          refine ⟨(x, u * x + b⁻¹), ⟨?_, (hline x _).mpr rfl⟩, hx_eq⟩
          rw [mem_dennistonCurve, hquad x, hx_eq]; exact hz
      exact hbij.ncard_eq
    · have hb0 : b = 0 := not_not.mp hb
      have ha : a ≠ 0 := hab.resolve_right hb
      have hu : u = 0 := by simp [u, hb0]
      have hc_eq : c = a ^ 2 * (δ ^ 2)⁻¹ := by simp [c, hb0, hu]
      have hc0 : c ≠ 0 := by
        rw [hc_eq]; exact mul_ne_zero (pow_ne_zero 2 ha) (inv_ne_zero (pow_ne_zero 2 hδ))
      have hline (x y : F) : a * x + b * y + 1 = 0 ↔ x = a⁻¹ := by
        rw [hb0, zero_mul, add_zero]
        have hmul : a * x + 1 = a * (x + a⁻¹) := by field_simp [ha]
        rw [hmul, mul_eq_zero_iff_left ha, CharTwo.add_eq_zero]
      have hquad (y : F) :
          (a⁻¹) ^ 2 + δ * a⁻¹ * y + y ^ 2 = lam ↔ ((a * δ⁻¹) * y) ^ 2 + (a * δ⁻¹) * y = w := by
        have hpoly : c * ((a⁻¹) ^ 2 + δ * a⁻¹ * y + y ^ 2) =
            ((a * δ⁻¹) * y) ^ 2 + (a * δ⁻¹) * y + (δ ^ 2)⁻¹ := by
          rw [hc_eq]; field_simp [ha, hδ]; ring
        rw [← mul_right_inj' hc0, hpoly]
        change _ + (δ ^ 2)⁻¹ = c * lam ↔ _ = c * lam + (1 + δ * u + u ^ 2) * (δ ^ 2)⁻¹
        rw [hu, mul_zero, add_zero, zero_pow (by norm_num), add_zero, one_mul,
          ← CharTwo.add_eq_zero, add_assoc, CharTwo.add_eq_zero, add_comm (δ ^ 2)⁻¹ (c * lam)]
      have hbij : Set.BijOn (fun p : F × F ↦ (a * δ⁻¹) * p.2)
          {p : F × F | p ∈ dennistonCurve F δ lam ∧ a * p.1 + b * p.2 + 1 = 0}
          {z : F | z ^ 2 + z = w} := by
        refine ⟨fun ⟨x, y⟩ ⟨hc, hl⟩ ↦ ?_, fun ⟨x₁, y₁⟩ ⟨_, hl₁⟩ ⟨x₂, y₂⟩ ⟨_, hl₂⟩ h ↦ ?_, ?_⟩
        · have hx := (hline x y).mp hl
          rw [Set.mem_ofPred_eq, ← hquad y, ← hx]
          exact mem_dennistonCurve.mp hc
        · have hy12 : y₁ = y₂ := mul_left_cancel₀ (mul_ne_zero ha (inv_ne_zero hδ)) h
          have hx12 : x₁ = x₂ := ((hline x₁ y₁).mp hl₁).trans ((hline x₂ y₂).mp hl₂).symm
          exact Prod.ext hx12 hy12
        · intro z hz
          let y : F := (δ * a⁻¹) * z
          have hy_eq : (a * δ⁻¹) * y = z := by
            calc (a * δ⁻¹) * y = (a * a⁻¹) * (δ⁻¹ * δ) * z := by dsimp [y]; ring
              _ = z := by rw [mul_inv_cancel₀ ha, inv_mul_cancel₀ hδ, one_mul, one_mul]
          refine ⟨(a⁻¹, y), ⟨?_, (hline a⁻¹ y).mpr rfl⟩, hy_eq⟩
          rw [mem_dennistonCurve, hquad y, hy_eq]; exact hz
      exact hbij.ncard_eq
  rw [hnc]
  have hw_tr : halfTrace F w = halfTrace F (c * lam) + 1 := by
    dsimp [w]; rw [map_add, halfTrace_inv_sq_eq_one hirr u]
  split_ifs with h1
  · have hw0 : halfTrace F w = 0 := by rw [hw_tr, h1]; decide
    exact ncard_artinSchreier_fiber_of_zero hw0
  · have h0 : halfTrace F (c * lam) = 0 := by
      by_contra hne; exact h1 ((halfTrace_eq_one_iff (c * lam)).mpr hne)
    have hw1 : halfTrace F w ≠ 0 := by rw [hw_tr, h0]; decide
    have he : {z : F | z ^ 2 + z = w} = ∅ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hz; apply hw1; rw [← hz]; exact halfTrace_sq_add_self z
    rw [he, Set.ncard_empty]

private lemma ncard_line_inter_dennistonProjSet_affine {F : Type*} [Field F] [Finite F]
    [DecidableEq F] [CharP F 2] {δ : F} (hirr : Irreducible (X ^ 2 + C δ * X + 1 : F[X]))
    (Delta : Set F) {a b : F} (hab : a ≠ 0 ∨ b ≠ 0) :
    let u : F := if b ≠ 0 then a * b⁻¹ else 0
    let c : F := (if b ≠ 0 then b ^ 2 else a ^ 2) * (1 + δ * u + u ^ 2) * (δ ^ 2)⁻¹
    c ≠ 0 ∧ {P : ℙ F (Fin 3 → F) | P ∈ dennistonProjSet F δ Delta ∧
      P.submodule ≤ orthHyperplane ![a, b, 1]}.ncard =
        2 * {lam ∈ Delta | halfTrace F (c * lam) = 1}.ncard := by
  let _ := Fintype.ofFinite F; classical
  intro u c
  have hδ : δ ≠ 0 := delta_ne_zero_of_irred hirr
  have hα : 1 + δ * u + u ^ 2 ≠ 0 := one_add_mul_add_sq_ne_zero hirr u
  have hlead : (if b ≠ 0 then b ^ 2 else a ^ 2) ≠ 0 := by
    split_ifs with hb
    · exact pow_ne_zero 2 hb
    · exact pow_ne_zero 2 (hab.resolve_right hb)
  refine ⟨mul_ne_zero (mul_ne_zero hlead hα) (inv_ne_zero (pow_ne_zero 2 hδ)), ?_⟩
  let A : Set (F × F) := {p : F × F | p ∈ dennistonSet F δ Delta ∧ a * p.1 + b * p.2 + 1 = 0}
  have himg : pairToProj3 F '' A = {P : ℙ F (Fin 3 → F) | P ∈ dennistonProjSet F δ Delta ∧
      P.submodule ≤ orthHyperplane ![a, b, 1]} := by
    ext P; simp only [Set.mem_image, A, Set.mem_ofPred_eq, mem_dennistonProjSet]
    constructor
    · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
      exact ⟨⟨p, hp1, rfl⟩, (pairToProj3_submodule_le_orthHyperplane a b 1 p.1 p.2).mpr hp2⟩
    · rintro ⟨⟨p, hp1, rfl⟩, hle⟩
      exact ⟨p, ⟨hp1, (pairToProj3_submodule_le_orthHyperplane a b 1 p.1 p.2).mp hle⟩, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ pairToProj3_injective]
  let s : Finset F := Delta.toFinite.toFinset
  let f : F → Finset (F × F) := fun lam ↦
    {p : F × F | p ∈ dennistonCurve F δ lam ∧ a * p.1 + b * p.2 + 1 = 0}.toFinite.toFinset
  have hpart : A.toFinite.toFinset = s.biUnion f := by
    ext ⟨x, y⟩
    simp only [Set.Finite.mem_toFinset, A, Set.mem_ofPred_eq, mem_dennistonSet,
      Finset.mem_biUnion, s, f, mem_dennistonCurve]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨_, h1, rfl, h2⟩, fun ⟨_, h1, h2, h3⟩ ↦ ⟨h2 ▸ h1, h3⟩⟩
  have hdisj : (s : Set F).PairwiseDisjoint f := fun l₁ _ l₂ _ hne ↦
    Finset.disjoint_left.mpr fun p h1 h2 ↦ hne <| by
      simp only [f, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, mem_dennistonCurve] at h1 h2
      exact h1.1.symm.trans h2.1
  rw [Set.ncard_eq_toFinset_card A (Set.toFinite _), hpart, Finset.card_biUnion hdisj]
  have hsum : ∑ lam ∈ s, (f lam).card =
      ∑ lam ∈ s, (if halfTrace F (c * lam) = 1 then 2 else 0) :=
    Finset.sum_congr rfl fun lam _ ↦ by
      rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      exact ncard_curve_inter_affine_line hirr hab
  rw [hsum]
  have hfilt : (s.filter fun lam ↦ halfTrace F (c * lam) = 1).card =
      {lam ∈ Delta | halfTrace F (c * lam) = 1}.ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext lam; simp [s]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
    mul_zero, add_zero, mul_comm, hfilt]

private lemma exists_line_inter_dennistonProjSet_of_ne_zero {F : Type*} [Field F] [Finite F]
    [CharP F 2] {δ : F} (hirr : Irreducible (X ^ 2 + C δ * X + 1 : F[X])) (Delta : Set F)
    {c : F} (hc : c ≠ 0) :
    ∃ a b : F, (a ≠ 0 ∨ b ≠ 0) ∧
      {P : ℙ F (Fin 3 → F) | P ∈ dennistonProjSet F δ Delta ∧
        P.submodule ≤ orthHyperplane ![a, b, 1]}.ncard =
          2 * {lam ∈ Delta | halfTrace F (c * lam) = 1}.ncard := by
  classical
  obtain ⟨s, hs⟩ := sq_bijective.surjective c
  have hs0 : s ≠ 0 := fun h ↦ hc (by rw [← hs, h]; norm_num)
  have hδ := delta_ne_zero_of_irred hirr
  have hb0 : s * δ ≠ 0 := mul_ne_zero hs0 hδ
  refine ⟨0, s * δ, Or.inr hb0, ?_⟩
  have h := (ncard_line_inter_dennistonProjSet_affine hirr Delta (a := 0) (b := s * δ)
    (Or.inr hb0)).2
  have hc_eq : (if s * δ ≠ 0 then (s * δ) ^ 2 else (0 : F) ^ 2) *
      (1 + δ * (if s * δ ≠ 0 then 0 * (s * δ)⁻¹ else 0) +
        (if s * δ ≠ 0 then 0 * (s * δ)⁻¹ else 0) ^ 2) * (δ ^ 2)⁻¹ = c := by
    simp only [hb0, ↓reduceIte, zero_mul, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_one, mul_pow, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 2 hδ)]
    exact hs
  change {P : ℙ F (Fin 3 → F) | P ∈ dennistonProjSet F δ Delta ∧
    P.submodule ≤ orthHyperplane ![0, s * δ, 1]}.ncard =
      2 * {lam ∈ Delta | halfTrace F (_ * lam) = 1}.ncard at h
  rwa [hc_eq] at h

private lemma halfTrace_dual_card_mul {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (A : AddSubgroup F) :
    let V : AddSubgroup F :=
      { carrier := {x : F | ∀ c ∈ A, halfTrace F (c * x) = 0}
        zero_mem' := fun _ _ ↦ by simp
        add_mem' := fun hx₁ hx₂ c hc ↦ by rw [mul_add, map_add, hx₁ c hc, hx₂ c hc, add_zero]
        neg_mem' := fun hx c hc ↦ by rw [mul_neg, map_neg, hx c hc, neg_zero] }
    Nat.card A * Nat.card V = Fintype.card F := by
  intro V
  let _ : Algebra (ZMod 2) F := ZMod.algebra F 2
  have hsmul (r : ZMod 2) (x : F) : r • x = if r = 0 then 0 else x := by
    fin_cases r
    · change (0 : ZMod 2) • x = _; rw [zero_smul]; rfl
    · change (1 : ZMod 2) • x = _; rw [one_smul]; rfl
  let A_sub : Submodule (ZMod 2) F :=
    { toAddSubmonoid := A.toAddSubmonoid
      smul_mem' := fun r x hx ↦ by rw [hsmul]; split_ifs; exacts [A.zero_mem, hx] }
  let V_sub : Submodule (ZMod 2) F :=
    { toAddSubmonoid := V.toAddSubmonoid
      smul_mem' := fun r x hx ↦ by rw [hsmul]; split_ifs; exacts [V.zero_mem, hx] }
  let Φ : F →ₗ[ZMod 2] Module.Dual (ZMod 2) F :=
    { toFun := fun x ↦
        { toFun := fun y ↦ halfTrace F (x * y)
          map_add' := fun y₁ y₂ ↦ by rw [mul_add, map_add]
          map_smul' := fun r y ↦ by
            fin_cases r
            · change halfTrace F (x * ((0 : ZMod 2) • y)) = (0 : ZMod 2) • halfTrace F (x * y)
              rw [zero_smul, mul_zero, map_zero, zero_smul]
            · change halfTrace F (x * ((1 : ZMod 2) • y)) = (1 : ZMod 2) • halfTrace F (x * y)
              rw [one_smul, one_smul] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by simp [add_mul, map_add]
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by
        fin_cases r
        · change halfTrace F (((0 : ZMod 2) • x) * y) = (0 : ZMod 2) • halfTrace F (x * y)
          rw [zero_smul, zero_mul, map_zero, zero_smul]
        · change halfTrace F (((1 : ZMod 2) • x) * y) = (1 : ZMod 2) • halfTrace F (x * y)
          rw [one_smul, one_smul] }
  have hΦ_inj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).mpr fun x hx ↦
    (halfTrace_nondeg x).mp fun y ↦ DFunLike.congr_fun hx y
  have hΦ_bij : Function.Bijective Φ := ⟨hΦ_inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (_root_.Subspace.dual_finrank_eq (K := ZMod 2) (V := F)).symm).mp hΦ_inj⟩
  let e : F ≃ₗ[ZMod 2] Module.Dual (ZMod 2) F := LinearEquiv.ofBijective Φ hΦ_bij
  have hV_eq : V_sub = A_sub.dualAnnihilator.comap (e : F →ₗ[ZMod 2] Module.Dual (ZMod 2) F) := by
    ext x
    rw [Submodule.mem_comap, Submodule.mem_dualAnnihilator]
    change (∀ c ∈ A, halfTrace F (c * x) = 0) ↔ ∀ c ∈ A_sub, (Φ x) c = 0
    exact forall₂_congr fun c _ ↦ by simp [Φ, mul_comm c x]
  have hfin_V :
      Module.finrank (ZMod 2) V_sub = Module.finrank (ZMod 2) A_sub.dualAnnihilator := by
    rw [hV_eq, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]
  have hsum_fin := _root_.Subspace.finrank_add_finrank_dualAnnihilator_eq A_sub
  rw [← hfin_V] at hsum_fin
  have hA_card : Nat.card A = 2 ^ Module.finrank (ZMod 2) A_sub := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := A_sub)
    rw [Nat.card_zmod 2] at h; exact h
  have hV_card : Nat.card V = 2 ^ Module.finrank (ZMod 2) V_sub := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := V_sub)
    rw [Nat.card_zmod 2] at h; exact h
  have hF_card : Fintype.card F = 2 ^ Module.finrank (ZMod 2) F := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F)
    rw [Nat.card_zmod 2, Nat.card_eq_fintype_card] at h; exact h
  rw [hA_card, hV_card, hF_card, ← pow_add, hsum_fin]

private lemma isMaximalArc_dennistonProjSet_addSubgroup {F : Type*} [Field F] [Fintype F]
    [CharP F 2] {δ : F} (hirr : Irreducible (X ^ 2 + C δ * X + 1 : F[X])) (H : AddSubgroup F) :
    IsMaximalArc F ((Fintype.card F + 1) * ((H : Set F).ncard - 1) + 1) (H : Set F).ncard
      (dennistonProjSet F δ (H : Set F)) := by
  classical
  refine isMaximalArc_iff.mpr ⟨isArc_iff.mpr ⟨ncard_dennistonProjSet_of_zero_mem hirr H.zero_mem,
    fun L hL ↦ ?_, ⟨orthHyperplane ![1, 0, 0], ?_, ?_⟩⟩, rfl⟩
  · obtain ⟨v, hv0, rfl⟩ :=
      exists_orthHyperplane_eq (k := 3) (by omega : Module.finrank F L + 1 = 3)
    have hv_eq : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
    by_cases hc0 : v 2 = 0
    · have hab : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h; push Not at h
        exact hv0 (by ext i; fin_cases i <;> simp [h.1, h.2, hc0])
      rw [hv_eq, hc0, ncard_line_inter_dennistonProjSet_through_origin hirr (H : Set F) hab]
    · let a : F := v 0 * (v 2)⁻¹; let b : F := v 1 * (v 2)⁻¹
      have hscale : ![a, b, 1] = (v 2)⁻¹ • v := by
        ext i; fin_cases i <;> simp [a, b, mul_comm, hc0]
      have horth : orthHyperplane v = orthHyperplane ![a, b, 1] := by
        rw [hscale]; ext w
        simp [mem_orthHyperplane, smul_dotProduct, inv_ne_zero hc0]
      rw [horth]
      by_cases hab : a ≠ 0 ∨ b ≠ 0
      · obtain ⟨_, hinter⟩ := ncard_line_inter_dennistonProjSet_affine hirr (H : Set F) hab
        let c : F := (if b ≠ 0 then b ^ 2 else a ^ 2) *
          (1 + δ * (if b ≠ 0 then a * b⁻¹ else 0) + (if b ≠ 0 then a * b⁻¹ else 0) ^ 2) *
          (δ ^ 2)⁻¹
        change {P : ℙ F (Fin 3 → F) | P ∈ dennistonProjSet F δ (H : Set F) ∧
          P.submodule ≤ orthHyperplane ![a, b, 1]}.ncard =
            2 * {lam ∈ (H : Set F) | halfTrace F (c * lam) = 1}.ncard at hinter
        rw [hinter]
        let φ : H →+ ZMod 2 :=
          { toFun := fun x ↦ halfTrace F (c * (x : F))
            map_zero' := by simp
            map_add' := fun x y ↦ by simp [mul_add] }
        by_cases hall : ∀ x : H, φ x = 0
        · have he : {lam ∈ (H : Set F) | halfTrace F (c * lam) = 1} = ∅ := by
            ext lam; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
            intro hlam h1
            have h0 := hall ⟨lam, hlam⟩
            dsimp [φ] at h0; rw [h0] at h1; exact zero_ne_one h1
          rw [he, Set.ncard_empty, mul_zero]; exact Nat.zero_le _
        · push Not at hall
          obtain ⟨x₀, hx₀⟩ := hall
          have hx₀1 : φ x₀ = 1 := (halfTrace_eq_one_iff (c * (x₀ : F))).mpr hx₀
          have hsurj : Function.Surjective φ := fun r ↦ by
            fin_cases r
            · exact ⟨0, map_zero _⟩
            · exact ⟨x₀, hx₀1⟩
          have hmul := AddSubgroup.card_mul_index φ.ker
          rw [AddSubgroup.index_eq_card,
            Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv,
            AddMonoidHom.range_eq_top.mpr hsurj, Nat.card_congr AddSubgroup.topEquiv.toEquiv,
            Nat.card_zmod] at hmul
          have hbij : Set.BijOn (fun y : φ.ker ↦ (x₀ : F) + ((y : H) : F)) Set.univ
              {lam ∈ (H : Set F) | halfTrace F (c * lam) = 1} := by
            refine ⟨fun ⟨y, hy⟩ _ ↦ ⟨H.add_mem x₀.2 y.2, ?_⟩,
              fun y₁ _ y₂ _ h ↦ Subtype.ext (Subtype.ext (add_left_cancel h)),
              fun lam ⟨hlam, h1⟩ ↦ ?_⟩
            · have hy0 : φ y = 0 := hy
              rw [mul_add, map_add]
              change φ x₀ + φ y = 1
              rw [hx₀1, hy0, add_zero]
            · let d : H := ⟨lam, hlam⟩ - x₀
              have hd : d ∈ φ.ker := by
                change φ (⟨lam, hlam⟩ - x₀) = 0
                rw [map_sub, sub_eq_zero]
                exact h1.trans hx₀1.symm
              exact ⟨⟨d, hd⟩, Set.mem_univ _, by simp [d]⟩
          have hnc_ker : {lam ∈ (H : Set F) | halfTrace F (c * lam) = 1}.ncard =
              Nat.card φ.ker := by
            rw [← hbij.ncard_eq, Set.ncard_univ]
          rw [hnc_ker, mul_comm 2, hmul]
          exact (Nat.card_coe_set_eq (H : Set F)).le
      · have ha0 : a = 0 := by tauto
        have hb0 : b = 0 := by tauto
        rw [ha0, hb0, ncard_line_inter_dennistonProjSet_infty]
        exact Nat.zero_le _
  · have h10 : (![1, 0, 0] : Fin 3 → F) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    exact Nat.succ_injective (finrank_orthHyperplane_add_one h10)
  · exact ncard_line_inter_dennistonProjSet_through_origin hirr (H : Set F) (Or.inl one_ne_zero)

/-- **Denniston maximal-arc theorem (Equation (1), Section 4)**: for every additive subgroup
`H ≤ F` of order `t = Nat.card H`, `dennistonProjSet F δ (H : Set F)` is a maximal
`{qt - q + t; t}`-arc in `PG(2, q)`. -/
theorem denniston_addSubgroup_maximalArc {F : Type*} [Field F] [Fintype F] [CharP F 2] {δ : F}
    (hirr : Irreducible (X ^ 2 + C δ * X + 1 : F[X])) (H : AddSubgroup F) :
    IsMaximalArc F (Fintype.card F * Nat.card H - Fintype.card F + Nat.card H) (Nat.card H)
      (dennistonProjSet F δ (H : Set F)) := by
  have hnc : (H : Set F).ncard = Nat.card H := (Nat.card_coe_set_eq (H : Set F)).symm
  have ht1 : 1 ≤ Nat.card H := Nat.card_pos
  have hqt : Fintype.card F ≤ Fintype.card F * Nat.card H :=
    Nat.le_mul_of_pos_right (Fintype.card F) ht1
  have hk : Fintype.card F * Nat.card H - Fintype.card F + Nat.card H =
      (Fintype.card F + 1) * ((H : Set F).ncard - 1) + 1 := by
    rw [hnc]; zify [ht1, hqt]; ring
  rw [hk, ← hnc]
  exact isMaximalArc_dennistonProjSet_addSubgroup hirr H

/-- **Denniston characterization (Equation (1), Section 4)**:
`dennistonProjSet F δ Delta` is a maximal `{(q + 1)(|Delta| - 1) + 1; |Delta|}`-arc in
`PG(2, q)` iff `Delta` is the underlying set of an additive subgroup of `F`. -/
theorem denniston_maximalArc_iff {F : Type*} [Field F] [Fintype F] [CharP F 2] {δ : F}
    (hirr : Irreducible (X ^ 2 + C δ * X + 1 : F[X])) (Delta : Set F) :
    IsMaximalArc F ((Fintype.card F + 1) * (Delta.ncard - 1) + 1) Delta.ncard
      (dennistonProjSet F δ Delta) ↔ ∃ H : AddSubgroup F, (H : Set F) = Delta := by
  classical
  refine ⟨fun hMax ↦ ?_, fun ⟨H, hH⟩ ↦ hH ▸ isMaximalArc_dennistonProjSet_addSubgroup hirr H⟩
  obtain ⟨hArc, _⟩ := isMaximalArc_iff.mp hMax
  obtain ⟨hcard_proj, _, _⟩ := isArc_iff.mp hArc
  have h0 : (0 : F) ∈ Delta := by
    by_contra h0_not
    have h1 := ncard_dennistonProjSet_of_zero_notMem hirr h0_not
    rw [hcard_proj] at h1
    have hq : 1 < Fintype.card F := Fintype.one_lt_card
    rcases Nat.eq_zero_or_pos Delta.ncard with h0d | hpos
    · rw [h0d] at h1; omega
    · have : (Fintype.card F + 1) * (Delta.ncard - 1) + 1 <
          Delta.ncard * (Fintype.card F + 1) := by zify [hpos]; nlinarith
      omega
  let t : ℕ := Delta.ncard
  have ht1 : 1 ≤ t := (Set.ncard_pos (Set.toFinite Delta)).mpr ⟨0, h0⟩
  let sDelta : Finset F := Delta.toFinite.toFinset
  have hs_card : sDelta.card = t := (Set.ncard_eq_toFinset_card Delta (Set.toFinite Delta)).symm
  let N : F → ℕ := fun c ↦ {lam ∈ Delta | halfTrace F (c * lam) = 1}.ncard
  let W : F → ℤ := fun c ↦ ∑ lam ∈ sDelta, if halfTrace F (c * lam) = 0 then (1 : ℤ) else -1
  have hW_eq (c : F) : W c = (t : ℤ) - 2 * (N c : ℤ) := by
    have hterm (lam : F) : (if halfTrace F (c * lam) = 0 then (1 : ℤ) else -1) =
        1 - (if halfTrace F (c * lam) = 1 then (2 : ℤ) else 0) := by
      have h10 := halfTrace_eq_one_iff (c * lam)
      split_ifs with h0c h1c <;> simp_all
    simp_rw [W, hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hs_card]
    have hfilt : (sDelta.filter fun lam ↦ halfTrace F (c * lam) = 1).card = N c := by
      dsimp only [N]; rw [← Set.ncard_coe_finset]; congr 1; ext lam; simp [sDelta]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_zero,
      add_zero, hfilt, mul_comm (N c : ℤ) 2]
  have hW_cases (c : F) : W c = (t : ℤ) ∨ W c = 0 := by
    by_cases hc : c = 0
    · left; subst hc; simp [W, hs_card]
    · obtain ⟨a, b, _, hinter⟩ := exists_line_inter_dennistonProjSet_of_ne_zero hirr Delta hc
      have hL0 : (![a, b, 1] : Fin 3 → F) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 2)
      have hL2 : Module.finrank F (orthHyperplane ![a, b, 1]) = 2 :=
        Nat.succ_injective (finrank_orthHyperplane_add_one hL0)
      rcases maximalArc_line_inter_eq_zero_or hMax ht1 hL2 with h0L | htL
      · left; rw [hinter] at h0L; have hN : N c = 0 := by dsimp [N]; omega
        rw [hW_eq, hN]; simp
      · right; rw [hinter] at htL; have h2N : 2 * N c = t := htL
        rw [hW_eq, ← h2N]; push_cast; ring
  have hsum_W : ∑ c : F, W c = (Fintype.card F : ℤ) := by
    simp_rw [W]
    rw [Finset.sum_comm]
    have h0s : (0 : F) ∈ sDelta := (Set.Finite.mem_toFinset _).mpr h0
    rw [← Finset.add_sum_erase sDelta _ h0s]
    have h0_eq : (∑ c : F, if halfTrace F (c * 0) = 0 then (1 : ℤ) else -1) =
        (Fintype.card F : ℤ) := by simp
    have hother : ∑ lam ∈ sDelta.erase 0,
        (∑ c : F, if halfTrace F (c * lam) = 0 then (1 : ℤ) else -1) = 0 :=
      Finset.sum_eq_zero fun lam hlam ↦ sum_halfTrace_sign_ne_zero (Finset.ne_of_mem_erase hlam)
    rw [h0_eq, hother, add_zero]
  have hW_iff (c : F) : W c = (t : ℤ) ↔ ∀ lam ∈ Delta, halfTrace F (c * lam) = 0 := by
    constructor
    · intro hWc lam hlam
      have hN0 : N c = 0 := by rw [hW_eq] at hWc; omega
      have he : {lam ∈ Delta | halfTrace F (c * lam) = 1} = ∅ :=
        (Set.ncard_eq_zero (hs := Set.toFinite _)).mp hN0
      by_contra hne
      have h1 : halfTrace F (c * lam) = 1 := (halfTrace_eq_one_iff (c * lam)).mpr hne
      have : lam ∈ ({lam ∈ Delta | halfTrace F (c * lam) = 1} : Set F) := ⟨hlam, h1⟩
      rw [he] at this; exact this
    · intro hall
      have hN0 : N c = 0 := by
        dsimp [N]
        have he : {lam ∈ Delta | halfTrace F (c * lam) = 1} = ∅ := by
          ext lam; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro hlam h1; rw [hall lam hlam] at h1; exact zero_ne_one h1
        rw [he, Set.ncard_empty]
      rw [hW_eq, hN0]; simp
  let A : AddSubgroup F :=
    { carrier := {c : F | ∀ lam ∈ Delta, halfTrace F (c * lam) = 0}
      zero_mem' := fun _ _ ↦ by simp
      add_mem' := fun hx₁ hx₂ lam hlam ↦ by
        rw [add_mul, map_add, hx₁ lam hlam, hx₂ lam hlam, add_zero]
      neg_mem' := fun hx lam hlam ↦ by rw [neg_mul, map_neg, hx lam hlam, neg_zero] }
  let sA : Finset F := Finset.univ.filter fun c : F ↦ W c = (t : ℤ)
  have hA_card : sA.card = Nat.card A := by
    rw [Nat.card_eq_fintype_card (α := A)]
    refine (Fintype.card_of_subtype sA fun c ↦ ?_).symm
    simp only [sA, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hW_iff c
  have hsum_A : ∑ c : F, W c = (Nat.card A : ℤ) * (t : ℤ) := by
    have hsplit : ∑ c : F, W c = ∑ c : F, if c ∈ sA then (t : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [sA, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hWc
      · exact hWc
      · exact (hW_cases c).resolve_left hWc
    rw [hsplit, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hA_card]
  have hAt : Nat.card A * t = Fintype.card F := by
    have hz : ((Nat.card A * t : ℕ) : ℤ) = (Fintype.card F : ℤ) := by
      push_cast; rw [← hsum_A, hsum_W]
    exact Nat.cast_injective hz
  let V : AddSubgroup F :=
    { carrier := {x : F | ∀ c ∈ A, halfTrace F (c * x) = 0}
      zero_mem' := fun _ _ ↦ by simp
      add_mem' := fun hx₁ hx₂ c hc ↦ by rw [mul_add, map_add, hx₁ c hc, hx₂ c hc, add_zero]
      neg_mem' := fun hx c hc ↦ by rw [mul_neg, map_neg, hx c hc, neg_zero] }
  have hAV : Nat.card A * Nat.card V = Fintype.card F := halfTrace_dual_card_mul A
  have hV_card : Nat.card V = t :=
    Nat.mul_left_cancel (Nat.card_pos (α := A)) (hAV.trans hAt.symm)
  have hsub : Delta ⊆ (V : Set F) := fun x hx c hc ↦ hc x hx
  have hV_ncard : (V : Set F).ncard ≤ Delta.ncard := by
    rw [← Nat.card_coe_set_eq]; exact hV_card.le
  exact ⟨V, (Set.eq_of_subset_of_ncard_le hsub hV_ncard (Set.toFinite (V : Set F))).symm⟩

end DennistonEquivalence

end Papers.arxiv_2012_09399

end
