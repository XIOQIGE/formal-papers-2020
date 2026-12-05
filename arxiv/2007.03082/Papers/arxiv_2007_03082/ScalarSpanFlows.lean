module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Włodzimierz Bryc, Jacek Wesołowski,
   Agnieszka Zięba, "Flows in near algebras with applications to harnesses", arXiv:2007.03082,
   https://arxiv.org/abs/2007.03082, DOI: https://doi.org/10.4064/cm8549-1-2022. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2007_03082.EndPairFlows

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases

/-!
# Scalar-Span Embeddings and Two-Way Flows in the Neutral Span

Formalization of the scalar-span flow characterization (Proposition 3.11, Eq. (3.25),
`main.tex` lines 900--925) of Bryc--Wesołowski--Zięba (*Flows in near
algebras with applications to harnesses*, `arXiv:2007.03082v3`):

1. **Canonical scalar-span embedding**:
   `DoubleNearAlgebra.spanMap` embeds `LeftNearAlgebra.Pair ℝ` into any real double near algebra
   `V` via `(u₁, u₂) ↦ u₁ • rone + u₂ • lone`, preserving both multiplications (`spanMap_lmul`,
   `spanMap_rmul`), `quadCurve` (`spanMap_quadCurve`), and unit/flow-generator predicates on
   nontrivial `V` (`spanMap_injective`, `linearIndependent_rone_lone`, `isLUnit_spanMap_iff`,
   `isRUnit_spanMap_iff`, `isFlowGenerator_spanMap_iff`).
2. **Classification in `span ℝ {rone, lone}` (Proposition 3.11, Eq. (3.25))**:
   `DoubleNearAlgebra.isFlowGenerator_smul_rone_add_smul_lone_iff` (`γ ∈ [-1, 0] ∧ 0 ≤ β + γ`),
   `DoubleNearAlgebra.isTwoWayFlow_mem_span_exists`,
   `DoubleNearAlgebra.isTwoWayFlow_iff_of_mem_span`, and
   `DoubleNearAlgebra.isTwoWayFlow_and_mem_span_iff` (all assuming `[Nontrivial V]`).

## Main declarations

- `DoubleNearAlgebra.spanMap`, `DoubleNearAlgebra.spanMap_def`, `DoubleNearAlgebra.spanMap_apply`,
  `DoubleNearAlgebra.spanMap_lone`, `DoubleNearAlgebra.spanMap_rone`,
  `DoubleNearAlgebra.spanMap_lmul`, `DoubleNearAlgebra.spanMap_rmul`,
  `DoubleNearAlgebra.spanMap_quadCurve`, `DoubleNearAlgebra.spanMap_eq_zero_iff`,
  `DoubleNearAlgebra.spanMap_injective`, `DoubleNearAlgebra.linearIndependent_rone_lone`,
  `DoubleNearAlgebra.isLUnit_spanMap_iff`, `DoubleNearAlgebra.isRUnit_spanMap_iff`,
  `DoubleNearAlgebra.isFlowGenerator_spanMap_iff`
- `DoubleNearAlgebra.isFlowGenerator_smul_rone_add_smul_lone_iff`,
  `DoubleNearAlgebra.isTwoWayFlow_mem_span_exists`,
  `DoubleNearAlgebra.isTwoWayFlow_iff_of_mem_span`,
  `DoubleNearAlgebra.isTwoWayFlow_and_mem_span_iff`

## Source correspondence

- `main.tex` (Section 3.1, lines 900--925):
  - Proposition 3.11 (Eq. (3.25)): `spanMap`, `spanMap_injective`,
    `linearIndependent_rone_lone`, `isFlowGenerator_spanMap_iff`,
    `isFlowGenerator_smul_rone_add_smul_lone_iff`, `isTwoWayFlow_mem_span_exists`,
    `isTwoWayFlow_iff_of_mem_span`, `isTwoWayFlow_and_mem_span_iff`
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2007_03082

namespace DoubleNearAlgebra

open DoubleMonoid (lone rone lone_lmul lmul_lone rone_rmul rmul_rone)
open LeftNearAlgebra (Pair)

/-! ### 1. Canonical scalar-span embedding -/

section SpanEmbedding

/-- Canonical `ℝ`-linear embedding `LeftNearAlgebra.Pair ℝ →ₗ[ℝ] V` sending
`(u₁, u₂)` to `u₁ • rone + u₂ • lone`. -/
def spanMap (V : Type*) [AddCommGroup V] [Module ℝ V] [DoubleMonoid V] :
    Pair ℝ →ₗ[ℝ] V where
  toFun p := p.fst • rone + p.snd • lone
  map_add' a b := by
    simp only [Pair.add_fst, Pair.add_snd, add_smul]
    abel
  map_smul' r a := by
    rw [Pair.smul_fst, Pair.smul_snd, smul_add, _root_.smul_smul, _root_.smul_smul]
    rfl

/-- Definitional formula for `DoubleNearAlgebra.spanMap`. -/
theorem spanMap_def (V : Type*) [AddCommGroup V] [Module ℝ V] [DoubleMonoid V] :
    (spanMap V : Pair ℝ → V) = fun p ↦ p.fst • rone + p.snd • lone := rfl

@[simp, grind =]
theorem spanMap_apply {V : Type*} [AddCommGroup V] [Module ℝ V] [DoubleMonoid V]
    (p : Pair ℝ) : spanMap V p = p.fst • rone + p.snd • lone := rfl

@[grind =]
theorem spanMap_lone (V : Type*) [AddCommGroup V] [Module ℝ V] [DoubleMonoid V] :
    spanMap V (lone : Pair ℝ) = lone := by
  simp only [spanMap_apply, pair_lone_fst, pair_lone_snd, zero_smul, one_smul, zero_add]

@[grind =]
theorem spanMap_rone (V : Type*) [AddCommGroup V] [Module ℝ V] [DoubleMonoid V] :
    spanMap V (rone : Pair ℝ) = rone := by
  simp only [spanMap_apply, pair_rone_eq_one, Pair.one_fst, Pair.one_snd, one_smul, zero_smul,
    add_zero]

/-- `DoubleNearAlgebra.spanMap` preserves `⋉`. -/
theorem spanMap_lmul {V : Type*} [AddCommGroup V] [Module ℝ V] [DoubleMonoid V]
    [DoubleNearAlgebra ℝ V] (a b : Pair ℝ) :
    spanMap V (a ⋉ b) = spanMap V a ⋉ spanMap V b := by
  simp only [spanMap_apply, pair_lmul_fst, pair_lmul_snd]
  rw [lmul_add ℝ, lmul_smul, lmul_smul, lmul_rone ℝ, lmul_lone,
    mul_comm a.fst b.snd, mul_comm a.snd b.snd]
  simp only [add_smul, smul_add, _root_.smul_smul]
  abel

/-- `DoubleNearAlgebra.spanMap` preserves `⋊`. -/
theorem spanMap_rmul {V : Type*} [AddCommGroup V] [Module ℝ V] [DoubleMonoid V]
    [DoubleNearAlgebra ℝ V] (a b : Pair ℝ) :
    spanMap V (a ⋊ b) = spanMap V a ⋊ spanMap V b := by
  simp only [spanMap_apply, pair_rmul_eq_mul, Pair.mul_fst, Pair.mul_snd]
  rw [rmul_add ℝ, rmul_smul, rmul_smul, rmul_rone, rmul_lone ℝ,
    mul_comm a.fst b.fst, mul_comm a.snd b.fst]
  simp only [add_smul, smul_add, _root_.smul_smul]
  abel

/-- `DoubleNearAlgebra.spanMap` commutes with `quadCurve`. -/
theorem spanMap_quadCurve {V : Type*} [AddCommGroup V] [Module ℝ V] [DoubleMonoid V]
    (h : Pair ℝ) (r : ℝ) :
    spanMap V (quadCurve h r) = quadCurve (spanMap V h) r := by
  simp only [quadCurve_def, map_add, map_smul, spanMap_rone, spanMap_lone]

private lemma smul_lone_eq_zero_iff {V : Type*} [AddCommGroup V] [Module ℝ V] [DoubleMonoid V]
    [DoubleNearAlgebra ℝ V] [Nontrivial V] {c : ℝ} :
    c • (lone : V) = 0 ↔ c = 0 := by
  refine ⟨fun hc ↦ ?_, fun hc ↦ by rw [hc, zero_smul]⟩
  by_contra hc0
  have hlone0 : (lone : V) = 0 := by
    calc (lone : V) = c⁻¹ • (c • lone) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
      _ = 0 := by rw [hc, smul_zero]
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  apply hx
  calc x = x ⋉ lone := (lmul_lone x).symm
    _ = x ⋉ 0 := by rw [hlone0]
    _ = 0 := lmul_zero ℝ x

/-- On any nontrivial real double near algebra, `spanMap V p = 0` iff `p = 0`. -/
theorem spanMap_eq_zero_iff {V : Type*} [AddCommGroup V] [Module ℝ V] [DoubleMonoid V]
    [DoubleNearAlgebra ℝ V] [Nontrivial V] (p : Pair ℝ) :
    spanMap V p = 0 ↔ p = 0 := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ by rw [hp, map_zero]⟩
  have hall : ∀ x : V, p.fst • x + p.snd • lone = 0 := fun x ↦ by
    have h := congrArg (fun z : V ↦ x ⋊ z) hp
    simpa only [spanMap_apply, rmul_add ℝ, rmul_smul, rmul_rone, rmul_lone ℝ, rmul_zero ℝ] using h
  have hp2 : p.snd = 0 := by
    have h0 := hall 0
    rwa [smul_zero, zero_add, smul_lone_eq_zero_iff] at h0
  have hp1 : p.fst = 0 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    have hx0 := hall x
    rw [hp2, zero_smul, add_zero] at hx0
    by_contra hp1
    have hx0' : x = 0 := calc
      x = p.fst⁻¹ • (p.fst • x) := by rw [smul_smul, inv_mul_cancel₀ hp1, one_smul]
      _ = 0 := by rw [hx0, smul_zero]
    exact hx hx0'
  exact Pair.ext hp1 hp2

/-- `DoubleNearAlgebra.spanMap` is injective on every nontrivial real double near algebra. -/
theorem spanMap_injective {V : Type*} [AddCommGroup V] [Module ℝ V] [DoubleMonoid V]
    [DoubleNearAlgebra ℝ V] [Nontrivial V] :
    Function.Injective (spanMap V) := by
  intro a b hab
  have hsub : spanMap V (a - b) = 0 := by rw [map_sub, hab, sub_self]
  exact sub_eq_zero.mp ((spanMap_eq_zero_iff (a - b)).mp hsub)

/-- In any nontrivial real double near algebra, the neutral elements `rone` and `lone` are
linearly independent over `ℝ`. -/
theorem linearIndependent_rone_lone {V : Type*} [AddCommGroup V] [Module ℝ V] [DoubleMonoid V]
    [DoubleNearAlgebra ℝ V] [Nontrivial V] :
    LinearIndependent ℝ ![(rone : V), lone] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmap : spanMap V ⟨c 0, c 1⟩ = 0 := by
    simpa [spanMap_apply, Fin.sum_univ_two] using hc
  have h0 := (spanMap_eq_zero_iff ⟨c 0, c 1⟩).mp hmap
  intro i
  fin_cases i
  · exact congrArg Pair.fst h0
  · exact congrArg Pair.snd h0

/-- `spanMap V p` is `⋉`-invertible in `V` iff `p` is `⋉`-invertible in `Pair ℝ`. -/
theorem isLUnit_spanMap_iff {V : Type*} [AddCommGroup V] [Module ℝ V] [DoubleMonoid V]
    [DoubleNearAlgebra ℝ V] [Nontrivial V] {p : Pair ℝ} :
    IsLUnit (spanMap V p) ↔ IsLUnit p := by
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · rw [isLUnit_pair_iff_isUnit_snd, isUnit_iff_ne_zero]
    intro hp2
    have hp_val : spanMap V p = p.fst • rone := by simp [spanMap_apply, hp2]
    have hlone : (lone : V) = p.fst • rone := by
      calc (lone : V) = w.inv ⋉ w.val := w.inv_lmul_val.symm
        _ = w.inv ⋉ (p.fst • rone) := by rw [hw, hp_val]
        _ = p.fst • (w.inv ⋉ rone) := lmul_smul p.fst w.inv rone
        _ = p.fst • rone := by rw [lmul_rone ℝ]
    have hcontra : (lone : Pair ℝ) = ⟨p.fst, 0⟩ := spanMap_injective (V := V)
      (by rw [spanMap_lone, spanMap_apply, zero_smul, add_zero, hlone])
    have h10 := congrArg Pair.snd hcontra
    norm_num at h10
  · exact ⟨⟨spanMap V p, spanMap V u.inv,
      by rw [← spanMap_lmul (V := V), ← hu, u.val_lmul_inv, spanMap_lone],
      by rw [← spanMap_lmul (V := V), ← hu, u.inv_lmul_val, spanMap_lone]⟩, rfl⟩

/-- `spanMap V p` is `⋊`-invertible in `V` iff `p` is `⋊`-invertible in `Pair ℝ`. -/
theorem isRUnit_spanMap_iff {V : Type*} [AddCommGroup V] [Module ℝ V] [DoubleMonoid V]
    [DoubleNearAlgebra ℝ V] [Nontrivial V] {p : Pair ℝ} :
    IsRUnit (spanMap V p) ↔ IsRUnit p := by
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · rw [isRUnit_pair_iff_isUnit_fst, isUnit_iff_ne_zero]
    intro hp1
    have hp_val : spanMap V p = p.snd • lone := by simp [spanMap_apply, hp1]
    have hrone : (rone : V) = p.snd • lone := by
      calc (rone : V) = w.inv ⋊ w.val := w.inv_rmul_val.symm
        _ = w.inv ⋊ (p.snd • lone) := by rw [hw, hp_val]
        _ = p.snd • (w.inv ⋊ lone) := rmul_smul p.snd w.inv lone
        _ = p.snd • lone := by rw [rmul_lone ℝ]
    have hcontra : (rone : Pair ℝ) = ⟨0, p.snd⟩ := spanMap_injective (V := V)
      (by rw [spanMap_rone, spanMap_apply, zero_smul, zero_add, hrone])
    have h10 := congrArg Pair.fst hcontra
    norm_num at h10
  · exact ⟨⟨spanMap V p, spanMap V u.inv,
      by rw [← spanMap_rmul (V := V), ← hu, u.val_rmul_inv, spanMap_rone],
      by rw [← spanMap_rmul (V := V), ← hu, u.inv_rmul_val, spanMap_rone]⟩, rfl⟩

private def mapLUnit {V : Type*} [AddCommGroup V] [Module ℝ V] [DoubleMonoid V]
    [DoubleNearAlgebra ℝ V] (u : LUnit (Pair ℝ)) : LUnit V where
  val := spanMap V u.val
  inv := spanMap V u.inv
  val_lmul_inv := by rw [← spanMap_lmul, u.val_lmul_inv, spanMap_lone]
  inv_lmul_val := by rw [← spanMap_lmul, u.inv_lmul_val, spanMap_lone]

private def mapRUnit {V : Type*} [AddCommGroup V] [Module ℝ V] [DoubleMonoid V]
    [DoubleNearAlgebra ℝ V] (u : RUnit (Pair ℝ)) : RUnit V where
  val := spanMap V u.val
  inv := spanMap V u.inv
  val_rmul_inv := by rw [← spanMap_rmul, u.val_rmul_inv, spanMap_rone]
  inv_rmul_val := by rw [← spanMap_rmul, u.inv_rmul_val, spanMap_rone]

private lemma isFlowGenerator_spanMap_mp {V : Type*} [AddCommGroup V] [Module ℝ V]
    [DoubleMonoid V] [DoubleNearAlgebra ℝ V] [Nontrivial V] {p : Pair ℝ}
    (hg : IsFlowGenerator (spanMap V p)) : IsFlowGenerator p := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    rw [← isLUnit_spanMap_iff (V := V), spanMap_quadCurve]
    exact hg.1 u hu
  · intro r u hr hru huP hhuP
    rw [← isRUnit_spanMap_iff (V := V), spanMap_lmul, spanMap_quadCurve]
    exact hg.2.1 r u hr hru (mapLUnit huP) (by simp only [mapLUnit, hhuP, spanMap_quadCurve])
  · intro r s u hr hrs hsu hsP huP hhsP hhuP wrsP wruP wsuLP hwrsP hwruP hwsuLP
    obtain ⟨zV, hzV_val, hzV_inv⟩ := hg.2.2 r s u hr hrs hsu (mapLUnit hsP) (mapLUnit huP)
      (by simp only [mapLUnit, hhsP, spanMap_quadCurve])
      (by simp only [mapLUnit, hhuP, spanMap_quadCurve])
      (mapRUnit wrsP) (mapRUnit wruP) (mapLUnit wsuLP)
      (by simp only [mapRUnit, mapLUnit, hwrsP, spanMap_lmul, spanMap_quadCurve])
      (by simp only [mapRUnit, mapLUnit, hwruP, spanMap_lmul, spanMap_quadCurve])
      (by simp only [mapLUnit, hwsuLP, spanMap_lmul, spanMap_quadCurve])
    have hzP_is : IsLUnit (wrsP.inv ⋊ wsuLP.inv) := by
      rw [← isLUnit_spanMap_iff (V := V), spanMap_rmul]
      exact ⟨zV, hzV_val⟩
    refine ⟨hzP_is.unit, IsLUnit.unit_val _, spanMap_injective (V := V) ?_⟩
    have hzeq : mapLUnit hzP_is.unit = zV := LUnit.ext <| by
      simp only [mapLUnit, IsLUnit.unit_val, spanMap_rmul]
      exact hzV_val.symm
    have hinv_eq : spanMap V hzP_is.unit.inv = zV.inv := congrArg LUnit.inv hzeq
    simpa only [mapLUnit, mapRUnit, spanMap_rmul] using hzV_inv.trans hinv_eq.symm

private lemma isFlowGenerator_spanMap_mpr {V : Type*} [AddCommGroup V] [Module ℝ V]
    [DoubleMonoid V] [DoubleNearAlgebra ℝ V] [Nontrivial V] {p : Pair ℝ}
    (hg : IsFlowGenerator p) : IsFlowGenerator (spanMap V p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    rw [← spanMap_quadCurve]
    exact isLUnit_spanMap_iff.mpr (hg.1 u hu)
  · intro r u hr hru huV hhuV
    have huP_is : IsLUnit (quadCurve p u) :=
      (isLUnit_spanMap_iff (V := V)).mp (by rw [spanMap_quadCurve]; exact ⟨huV, hhuV⟩)
    let huP := huP_is.unit
    have hhuP : huP.val = quadCurve p u := IsLUnit.unit_val _
    have hu_eq : huV = mapLUnit huP :=
      LUnit.ext (by simp only [mapLUnit, hhuP, spanMap_quadCurve, hhuV])
    rw [hu_eq, ← spanMap_quadCurve,
      show (mapLUnit huP).inv = spanMap V huP.inv from rfl, ← spanMap_lmul, isRUnit_spanMap_iff]
    exact hg.2.1 r u hr hru huP hhuP
  · intro r s u hr hrs hsu hsV huV hhsV hhuV wrsV wruV wsuLV hwrsV hwruV hwsuLV
    have hsP_is : IsLUnit (quadCurve p s) :=
      (isLUnit_spanMap_iff (V := V)).mp (by rw [spanMap_quadCurve]; exact ⟨hsV, hhsV⟩)
    have huP_is : IsLUnit (quadCurve p u) :=
      (isLUnit_spanMap_iff (V := V)).mp (by rw [spanMap_quadCurve]; exact ⟨huV, hhuV⟩)
    let hsP := hsP_is.unit; let huP := huP_is.unit
    have hhsP : hsP.val = quadCurve p s := IsLUnit.unit_val _
    have hhuP : huP.val = quadCurve p u := IsLUnit.unit_val _
    have hs_eq : hsV = mapLUnit hsP :=
      LUnit.ext (by simp only [mapLUnit, hhsP, spanMap_quadCurve, hhsV])
    have hu_eq : huV = mapLUnit huP :=
      LUnit.ext (by simp only [mapLUnit, hhuP, spanMap_quadCurve, hhuV])
    have hwrs_is : IsRUnit (hsP.inv ⋉ quadCurve p r) := by
      rw [← isRUnit_spanMap_iff (V := V), spanMap_lmul, spanMap_quadCurve]
      exact ⟨wrsV, by simpa only [hs_eq, mapLUnit] using hwrsV⟩
    have hwru_is : IsRUnit (huP.inv ⋉ quadCurve p r) := by
      rw [← isRUnit_spanMap_iff (V := V), spanMap_lmul, spanMap_quadCurve]
      exact ⟨wruV, by simpa only [hu_eq, mapLUnit] using hwruV⟩
    have hwsuL_is : IsLUnit (huP.inv ⋉ quadCurve p s) := by
      rw [← isLUnit_spanMap_iff (V := V), spanMap_lmul, spanMap_quadCurve]
      exact ⟨wsuLV, by simpa only [hu_eq, mapLUnit] using hwsuLV⟩
    let wrsP := hwrs_is.unit; let wruP := hwru_is.unit; let wsuLP := hwsuL_is.unit
    have hwrsP : wrsP.val = hsP.inv ⋉ quadCurve p r := IsRUnit.unit_val _
    have hwruP : wruP.val = huP.inv ⋉ quadCurve p r := IsRUnit.unit_val _
    have hwsuLP : wsuLP.val = huP.inv ⋉ quadCurve p s := IsLUnit.unit_val _
    have hwrs_eq : wrsV = mapRUnit wrsP := RUnit.ext <| by
      rw [hwrsV, hs_eq]
      change spanMap V hsP.inv ⋉ quadCurve (spanMap V p) r = spanMap V wrsP.val
      rw [← spanMap_quadCurve, ← spanMap_lmul, ← hwrsP]
    have hwru_eq : wruV = mapRUnit wruP := RUnit.ext <| by
      rw [hwruV, hu_eq]
      change spanMap V huP.inv ⋉ quadCurve (spanMap V p) r = spanMap V wruP.val
      rw [← spanMap_quadCurve, ← spanMap_lmul, ← hwruP]
    have hwsuL_eq : wsuLV = mapLUnit wsuLP := LUnit.ext <| by
      rw [hwsuLV, hu_eq]
      change spanMap V huP.inv ⋉ quadCurve (spanMap V p) s = spanMap V wsuLP.val
      rw [← spanMap_quadCurve, ← spanMap_lmul, ← hwsuLP]
    obtain ⟨zP, hzP_val, hzP_inv⟩ := hg.2.2 r s u hr hrs hsu hsP huP hhsP hhuP
      wrsP wruP wsuLP hwrsP hwruP hwsuLP
    refine ⟨mapLUnit zP, ?_, ?_⟩
    · simp only [mapLUnit, hzP_val, spanMap_rmul, hwrs_eq, hwsuL_eq, mapRUnit]
    · simp only [mapLUnit, ← hzP_inv, spanMap_rmul, hwru_eq, hwsuL_eq, mapRUnit]

/-- `spanMap V p` is a flow generator in a nontrivial real double near algebra `V` iff `p` is a
flow generator in `Pair ℝ`. -/
theorem isFlowGenerator_spanMap_iff {V : Type*} [AddCommGroup V] [Module ℝ V] [DoubleMonoid V]
    [DoubleNearAlgebra ℝ V] [Nontrivial V] (p : Pair ℝ) :
    IsFlowGenerator (spanMap V p) ↔ IsFlowGenerator p :=
  ⟨isFlowGenerator_spanMap_mp, isFlowGenerator_spanMap_mpr⟩

end SpanEmbedding

/-! ### 2. Classification of scalar-span two-way flows -/

section SpanTwoWayFlow

private lemma isUnit_smul_of_ne_zero {L : Type*} [Ring L] [Algebra ℝ L] {c : ℝ} (hc : c ≠ 0)
    {x : L} (hx : IsUnit x) : IsUnit (c • x) := by
  let u := hx.unit
  refine ⟨⟨c • (u : L), c⁻¹ • (↑u⁻¹ : L), ?_, ?_⟩, rfl⟩ <;>
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, _root_.smul_smul,
      mul_inv_cancel₀ hc, inv_mul_cancel₀ hc, one_smul, Units.mul_inv, Units.inv_mul]

private lemma isUnit_ring_inverse {L : Type*} [Ring L] {x : L} (hx : IsUnit x) :
    IsUnit (Ring.inverse x) := by
  let u := hx.unit
  rw [show x = (u : L) from rfl, Ring.inverse_unit]
  exact (u⁻¹).isUnit

private lemma b_real_pos_of_mem_Icc {ρ α r s : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hα : 0 ≤ α)
    (hr : 0 ≤ r) (hrs : r < s) :
    0 < α * r * s + ρ * (r + s) + 1 - ρ := by
  have hs : 0 < s := lt_of_le_of_lt hr hrs
  rcases eq_or_lt_of_le hρ.1 with rfl | hρ_pos
  · have : 0 ≤ α * r * s := mul_nonneg (mul_nonneg hα hr) hs.le
    linarith
  · have h1 : 0 ≤ α * r * s := mul_nonneg (mul_nonneg hα hr) hs.le
    have h2 : 0 < ρ * s := mul_pos hρ_pos hs
    have h3 : 0 ≤ ρ * r := mul_nonneg hρ_pos.le hr
    have h4 : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ.2
    linarith

private lemma pair_real_isFlowGenerator_mp (β γ : ℝ)
    (hg : IsFlowGenerator (⟨β, γ⟩ : Pair ℝ)) :
    γ ∈ Set.Icc (-1 : ℝ) 0 ∧ 0 ≤ β + γ := by
  have hcond : ∀ r s : ℝ, 0 ≤ r → r < s → (1 - r) * (1 - s) * γ + r * s * β + 1 ≠ 0 := by
    intro r s hr hrs
    have hs : 0 < s := lt_of_le_of_lt hr hrs
    have hHs : IsUnit ((1 - s) • γ + 1) := by
      have hL := hg.1 s hs
      rw [pair_quadCurve_eq, isLUnit_pair_iff_isUnit_snd, isUnit_iff_ne_zero, smul_eq_mul] at hL
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp hL).2
    let hsL := (hg.1 s hs).unit
    have hhsL : hsL.val = quadCurve (⟨β, γ⟩ : Pair ℝ) s := IsLUnit.unit_val _
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · simpa only [sub_zero, one_mul, zero_mul, add_zero, smul_eq_mul, isUnit_iff_ne_zero]
        using hHs
    · have hw := hg.2.1 r s hr_pos hrs hsL hhsL
      rw [pair_wru_eq β γ hs.ne' hHs hsL hhsL, isRUnit_pair_iff_isUnit_fst, isUnit_iff_ne_zero,
        smul_eq_mul, smul_eq_mul, smul_eq_mul] at hw
      exact (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hw).2).1
  have hγ0 : γ ≤ 0 := by
    by_contra hlt
    have hγ_pos : 0 < γ := lt_of_not_ge hlt
    have hs_pos : 0 < 1 + γ⁻¹ := by positivity
    have h0 := hcond 0 (1 + γ⁻¹) le_rfl hs_pos
    have heq : (1 - (0 : ℝ)) * (1 - (1 + γ⁻¹)) * γ + 0 * (1 + γ⁻¹) * β + 1 = 0 := by
      field_simp [hγ_pos.ne']; ring
    exact h0 heq
  have hγ1 : -1 ≤ γ := by
    by_contra hlt
    have hγ_lt : γ < -1 := lt_of_not_ge hlt
    have hγ_ne : γ ≠ 0 := by linarith
    have hs_pos : 0 < 1 + γ⁻¹ := by
      rw [show 1 + γ⁻¹ = (γ + 1) / γ by field_simp [hγ_ne]]
      exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    have h0 := hcond 0 (1 + γ⁻¹) le_rfl hs_pos
    have heq : (1 - (0 : ℝ)) * (1 - (1 + γ⁻¹)) * γ + 0 * (1 + γ⁻¹) * β + 1 = 0 := by
      field_simp [hγ_ne]; ring
    exact h0 heq
  have hβγ : 0 ≤ β + γ := by
    by_contra hlt
    have hneg : β + γ < 0 := lt_of_not_ge hlt
    let d : ℝ := (β - γ) ^ 2 - 4 * (β + γ)
    have hd_pos : 0 < d := by dsimp [d]; nlinarith [sq_nonneg (β - γ)]
    let r₀ : ℝ := ((β - γ) + √d) / (-(2 * (β + γ)))
    have hden_pos : 0 < -(2 * (β + γ)) := by linarith
    have hnum_pos : 0 < (β - γ) + √d := by
      have hsq : (β - γ) ^ 2 < d := by dsimp [d]; linarith
      have habs : |β - γ| < √d := Real.lt_sqrt_of_sq_lt (by simpa [sq_abs] using hsq)
      linarith [neg_abs_le (β - γ)]
    have h0 := hcond r₀ (r₀ + 1) (div_pos hnum_pos hden_pos).le (lt_add_one r₀)
    have hroot : (1 - r₀) * (1 - (r₀ + 1)) * γ + r₀ * (r₀ + 1) * β + 1 = 0 := by
      have hrew : (1 - r₀) * (1 - (r₀ + 1)) * γ + r₀ * (r₀ + 1) * β + 1 =
          (β + γ) * r₀ ^ 2 + (β - γ) * r₀ + 1 := by ring
      rw [hrew]; dsimp [r₀]
      field_simp [hden_pos.ne', hneg.ne]
      nlinarith [Real.sq_sqrt hd_pos.le, show d = (β - γ) ^ 2 - 4 * (β + γ) from rfl]
    exact h0 hroot
  exact ⟨⟨hγ1, hγ0⟩, hβγ⟩

private lemma pair_real_isFlowGenerator_iff (β γ : ℝ) :
    IsFlowGenerator (⟨β, γ⟩ : Pair ℝ) ↔ γ ∈ Set.Icc (-1 : ℝ) 0 ∧ 0 ≤ β + γ := by
  refine ⟨pair_real_isFlowGenerator_mp β γ, ?_⟩
  rintro ⟨⟨hγ1, hγ0⟩, hβγ⟩
  have hb : ∀ r s : ℝ, 0 ≤ r → r < s → IsUnit (((1 - r) * (1 - s)) • γ + (r * s) • β + 1) := by
    intro r s hr hrs
    have hpos := b_real_pos_of_mem_Icc (ρ := -γ) (α := β + γ) ⟨by linarith, by linarith⟩
      hβγ hr hrs
    rw [smul_eq_mul, smul_eq_mul, isUnit_iff_ne_zero]
    linarith
  have hflow := isTwoWayFlow_pair_of_exists_b hb
  have hH_unit : ∀ t : ℝ, 0 < t → IsUnit ((1 - t) • γ + 1) := fun t ht ↦ by
    simpa only [sub_zero, one_mul, zero_mul, zero_smul, add_zero] using hb 0 t le_rfl ht
  have hL : ∀ u : ℝ, 0 < u → IsLUnit (quadCurve (⟨β, γ⟩ : Pair ℝ) u) := fun u hu ↦ by
    rw [pair_quadCurve_eq, isLUnit_pair_iff_isUnit_snd]
    exact isUnit_smul_of_ne_zero hu.ne' (hH_unit u hu)
  have hR : ∀ r u : ℝ, 0 < r → r < u → ∀ hu : LUnit (Pair ℝ),
      hu.val = quadCurve (⟨β, γ⟩ : Pair ℝ) u →
      IsRUnit (hu.inv ⋉ quadCurve (⟨β, γ⟩ : Pair ℝ) r) := fun r u hr hru huL hhuL ↦ by
    rw [pair_wru_eq β γ (hr.trans hru).ne' (hH_unit u (hr.trans hru)) huL hhuL,
      isRUnit_pair_iff_isUnit_fst]
    exact isUnit_smul_of_ne_zero (div_ne_zero (sub_pos.mpr hru).ne' (hr.trans hru).ne')
      ((hb r u hr.le hru).mul (isUnit_ring_inverse (hH_unit u (hr.trans hru))))
  refine isFlowGenerator_of_isTwoWayFlow hL hR (x := fun s r u ↦ _) ?_ hflow
  intro r s u hr hrs hsu huL hhuL wru hwru
  exact (pair_xsru_eq β γ hr hrs hsu (hH_unit u (lt_of_le_of_lt hr (hrs.trans hsu)))
    (fun hr' ↦ hH_unit r hr') (hb r u hr (hrs.trans hsu)) huL hhuL wru hwru).symm

/-- Characterization of flow generators in the two-dimensional neutral span `span ℝ {rone, lone}`
inside any nontrivial real double near algebra: `β • rone + γ • lone` is a flow generator iff
`γ ∈ [-1, 0]` and `0 ≤ β + γ`. -/
theorem isFlowGenerator_smul_rone_add_smul_lone_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    [DoubleMonoid V] [DoubleNearAlgebra ℝ V] [Nontrivial V] (β γ : ℝ) :
    IsFlowGenerator (β • (rone : V) + γ • lone) ↔ γ ∈ Set.Icc (-1 : ℝ) 0 ∧ 0 ≤ β + γ := by
  change IsFlowGenerator (spanMap V ⟨β, γ⟩) ↔ _
  rw [isFlowGenerator_spanMap_iff, pair_real_isFlowGenerator_iff]

private lemma endPairB_real_eq {β γ a c : ℝ} (hHc : c ≠ 0 → (1 - c) * γ + 1 ≠ 0) :
    endPairB β γ a c = (β + γ) * a * c + (-γ) * (a + c) + 1 - (-γ) := by
  by_cases hc : c = 0
  · subst hc
    simp only [endPairB_zero, smul_eq_mul]
    ring
  · rw [endPairB_ne_zero β γ a hc]
    have hH : (1 - c) * γ + 1 ≠ 0 := hHc hc
    simp only [smul_eq_mul, Ring.inverse_eq_inv]
    field_simp [hH]
    ring

private lemma spanMap_pairFlow_eq {V : Type*} [AddCommGroup V] [Module ℝ V] [DoubleMonoid V]
    {ρ α r s u : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hα : 0 ≤ α)
    (hr : 0 ≤ r) (hrs : r < s) (hsu : s < u) :
    spanMap V (
      (⟨((u - s) / (u - r)) •
          (Ring.inverse (endPairB (α + ρ) (-ρ) r u) * endPairB (α + ρ) (-ρ) s u),
        ((s - r) / (u - r)) •
          (Ring.inverse (endPairB (α + ρ) (-ρ) u r) * endPairB (α + ρ) (-ρ) s r)⟩ : Pair ℝ)) =
      let b : ℝ → ℝ → ℝ := fun a c ↦ α * a * c + ρ * (a + c) + 1 - ρ
      ((u - s) * b s u / ((u - r) * b r u)) • (rone : V) +
        ((s - r) * b r s / ((u - r) * b r u)) • lone := by
  have hu : 0 < u := lt_of_le_of_lt hr (hrs.trans hsu)
  have hHc : ∀ c : ℝ, 0 < c → (1 - c) * (-ρ) + 1 ≠ 0 := fun c hc ↦ by
    have hpos := b_real_pos_of_mem_Icc hρ hα le_rfl hc
    linarith [show (1 - c) * (-ρ) + 1 = α * 0 * c + ρ * (0 + c) + 1 - ρ by ring]
  have hB1 : endPairB (α + ρ) (-ρ) r u = α * r * u + ρ * (r + u) + 1 - ρ := by
    simpa [add_neg_cancel_right] using endPairB_real_eq (β := α + ρ) (γ := -ρ) (fun _ ↦ hHc u hu)
  have hB2 : endPairB (α + ρ) (-ρ) s u = α * s * u + ρ * (s + u) + 1 - ρ := by
    simpa [add_neg_cancel_right] using endPairB_real_eq (β := α + ρ) (γ := -ρ) (fun _ ↦ hHc u hu)
  have hB3 : endPairB (α + ρ) (-ρ) u r = α * u * r + ρ * (u + r) + 1 - ρ := by
    simpa [add_neg_cancel_right] using
      endPairB_real_eq (β := α + ρ) (γ := -ρ) (fun hrne ↦ hHc r (hr.lt_of_ne' hrne))
  have hB4 : endPairB (α + ρ) (-ρ) s r = α * s * r + ρ * (s + r) + 1 - ρ := by
    simpa [add_neg_cancel_right] using
      endPairB_real_eq (β := α + ρ) (γ := -ρ) (fun hrne ↦ hHc r (hr.lt_of_ne' hrne))
  have hur_ne : u - r ≠ 0 := sub_ne_zero.mpr (hrs.trans hsu).ne'
  have hbru_pos := b_real_pos_of_mem_Icc hρ hα hr (hrs.trans hsu)
  rw [spanMap_apply, hB1, hB2, hB3, hB4]
  simp only [smul_eq_mul, Ring.inverse_eq_inv]
  congr 1
  · congr 1
    field_simp [hur_ne, hbru_pos.ne']
  · congr 1
    have hbur_ne : α * u * r + ρ * (u + r) + 1 - ρ ≠ 0 := by
      have heq : α * u * r + ρ * (u + r) + 1 - ρ = α * r * u + ρ * (r + u) + 1 - ρ := by ring
      rw [heq]
      exact hbru_pos.ne'
    field_simp [hur_ne, hbur_ne]
    ring

/-- Forward characterization of two-way flows taking values in `span ℝ {rone, lone}` inside any
nontrivial real double near algebra: every such flow has the two-parameter bilinear representation
with `ρ ∈ [0, 1]` and `0 ≤ α`. -/
theorem isTwoWayFlow_mem_span_exists {V : Type*} [AddCommGroup V] [Module ℝ V] [DoubleMonoid V]
    [DoubleNearAlgebra ℝ V] [Nontrivial V] {x : ℝ → ℝ → ℝ → V} (hx : IsTwoWayFlow x)
    (hx_span : ∀ r s u : ℝ, 0 ≤ r → r < s → s < u →
      x s r u ∈ Submodule.span ℝ ({(rone : V), lone} : Set V)) :
    ∃ ρ ∈ Set.Icc (0 : ℝ) 1, ∃ α ≥ (0 : ℝ), ∀ r s u : ℝ, 0 ≤ r → r < s → s < u →
      let b : ℝ → ℝ → ℝ := fun a c ↦ α * a * c + ρ * (a + c) + 1 - ρ
      x s r u = ((u - s) * b s u / ((u - r) * b r u)) • rone +
        ((s - r) * b r s / ((u - r) * b r u)) • lone := by
  obtain ⟨h, ⟨hL_h, hR_h, hrepr⟩, -⟩ := existsUnique_generator_of_isTwoWayFlow hx
  have hx12 : x (1 / 2) 0 1 = quadCurve h (1 / 2) := by
    have h1 := hrepr 0 (1 / 2) 1 le_rfl (by norm_num) (by norm_num) (1 : LUnit V)
      (by rw [LUnit.one_val, quadCurve_one]) (1 : RUnit V)
      (by rw [RUnit.one_val, LUnit.one_inv, quadCurve_zero, lmul_rone ℝ])
    simpa only [LUnit.one_inv, RUnit.one_inv, rone_rmul, lone_lmul] using h1
  have hmem_half : quadCurve h (1 / 2) ∈ Submodule.span ℝ ({(rone : V), lone} : Set V) := by
    rw [← hx12]
    exact hx_span 0 (1 / 2) 1 le_rfl (by norm_num) (by norm_num)
  have hmem_h : h ∈ Submodule.span ℝ ({(rone : V), lone} : Set V) := by
    have hh_sub : quadCurve h (1 / 2) - (1 / 2 : ℝ) • rone - (1 / 2 : ℝ) • lone =
        (1 / 4 : ℝ) • h := by
      rw [quadCurve_def, show (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 by norm_num,
        show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num]
      abel
    have hh_eq : h = (4 : ℝ) • (quadCurve h (1 / 2) - (1 / 2 : ℝ) • rone - (1 / 2 : ℝ) • lone) :=
      by rw [hh_sub, smul_smul]; norm_num
    rw [hh_eq]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.sub_mem _ hmem_half
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))))
  rw [Submodule.mem_span_pair] at hmem_h
  obtain ⟨β, γ, hβγ_eq⟩ := hmem_h
  have hgenV : IsFlowGenerator h :=
    isFlowGenerator_of_isTwoWayFlow hL_h (fun r u hr hru hu hhu ↦ hR_h r u hr.le hru hu hhu)
      hrepr hx
  rw [← hβγ_eq] at hgenV
  obtain ⟨hγ_Icc, hβα⟩ := (isFlowGenerator_smul_rone_add_smul_lone_iff (V := V) β γ).mp hgenV
  let ρ : ℝ := -γ
  let α : ℝ := β + γ
  have hρ_Icc : ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hγ_Icc.2], by linarith [hγ_Icc.1]⟩
  have hα_nonneg : 0 ≤ α := hβα
  refine ⟨ρ, hρ_Icc, α, hα_nonneg, fun r s u hr hrs hsu ↦ ?_⟩
  let p : Pair ℝ := ⟨α + ρ, -ρ⟩
  have hp_eq : spanMap V p = h := by
    simpa only [spanMap_apply, p, ρ, α, add_neg_cancel_right, neg_neg] using hβγ_eq
  have hp_gen : IsFlowGenerator p := by
    simpa only [p, ρ, α, add_neg_cancel_right, neg_neg] using
      (pair_real_isFlowGenerator_iff β γ).mpr ⟨hγ_Icc, hβα⟩
  have hu : 0 < u := lt_of_le_of_lt hr (hrs.trans hsu)
  let huP := (hp_gen.1 u hu).unit
  have hhuP : huP.val = quadCurve p u := IsLUnit.unit_val _
  have hwruP_is : IsRUnit (huP.inv ⋉ quadCurve p r) :=
    hr.eq_or_lt.elim (fun h0 ↦ by subst h0; rw [quadCurve_zero, lmul_rone ℝ]; exact isRUnit_rone)
      (fun hrp ↦ hp_gen.2.1 r u hrp (hrs.trans hsu) huP hhuP)
  let wruP := hwruP_is.unit
  have hwruP : wruP.val = huP.inv ⋉ quadCurve p r := IsRUnit.unit_val _
  have hflow_eq := hrepr r s u hr hrs hsu (mapLUnit huP)
    (by simp only [mapLUnit, hhuP, spanMap_quadCurve, hp_eq]) (mapRUnit wruP)
    (by simp only [mapRUnit, mapLUnit, hwruP, spanMap_lmul, spanMap_quadCurve, hp_eq])
  have hb_unit : ∀ a c : ℝ, 0 ≤ a → a < c →
      IsUnit (((1 - a) * (1 - c)) • (-ρ) + (a * c) • (α + ρ) + 1) := fun a c ha hac ↦ by
    have hpos := b_real_pos_of_mem_Icc hρ_Icc hα_nonneg ha hac
    rw [smul_eq_mul, smul_eq_mul, isUnit_iff_ne_zero]
    linarith
  have hP_repr := pair_xsru_eq (α + ρ) (-ρ) hr hrs hsu
    (by simpa only [sub_zero, one_mul, zero_mul, zero_smul, add_zero] using hb_unit 0 u le_rfl hu)
    (fun hrp ↦ by
      simpa only [sub_zero, one_mul, zero_mul, zero_smul, add_zero] using hb_unit 0 r le_rfl hrp)
    (hb_unit r u hr (hrs.trans hsu)) huP hhuP wruP hwruP
  have hV_eq : x s r u = spanMap V (wruP.inv ⋊ (huP.inv ⋉ quadCurve p s)) := by
    rw [hflow_eq]
    simp only [mapRUnit, mapLUnit, spanMap_rmul, spanMap_lmul, spanMap_quadCurve, hp_eq]
  rw [hV_eq, hP_repr]
  exact spanMap_pairFlow_eq hρ_Icc hα_nonneg hr hrs hsu

/-- Equivalence characterizing two-way flows known to take values in `span ℝ {rone, lone}`
inside any nontrivial real double near algebra. -/
theorem isTwoWayFlow_iff_of_mem_span {V : Type*} [AddCommGroup V] [Module ℝ V] [DoubleMonoid V]
    [DoubleNearAlgebra ℝ V] [Nontrivial V] {x : ℝ → ℝ → ℝ → V}
    (hx_span : ∀ r s u : ℝ, 0 ≤ r → r < s → s < u →
      x s r u ∈ Submodule.span ℝ ({(rone : V), lone} : Set V)) :
    IsTwoWayFlow x ↔
      ∃ ρ ∈ Set.Icc (0 : ℝ) 1, ∃ α ≥ (0 : ℝ), ∀ r s u : ℝ, 0 ≤ r → r < s → s < u →
        let b : ℝ → ℝ → ℝ := fun a c ↦ α * a * c + ρ * (a + c) + 1 - ρ
        x s r u = ((u - s) * b s u / ((u - r) * b r u)) • rone +
          ((s - r) * b r s / ((u - r) * b r u)) • lone := by
  refine ⟨fun hx ↦ isTwoWayFlow_mem_span_exists hx hx_span, ?_⟩
  rintro ⟨ρ, hρ, α, hα, hform⟩
  have hb : ∀ r s : ℝ, 0 ≤ r → r < s →
      IsUnit (((1 - r) * (1 - s)) • (-ρ) + (r * s) • (α + ρ) + 1) := fun r s hr hrs ↦ by
    have hpos := b_real_pos_of_mem_Icc hρ hα hr hrs
    rw [smul_eq_mul, smul_eq_mul, isUnit_iff_ne_zero]
    linarith
  have hflowP := isTwoWayFlow_pair_of_exists_b hb
  have hflowV : IsTwoWayFlow (fun s r u ↦ spanMap V (
      (⟨((u - s) / (u - r)) • (Ring.inverse (endPairB (α + ρ) (-ρ) r u) *
            endPairB (α + ρ) (-ρ) s u),
        ((s - r) / (u - r)) • (Ring.inverse (endPairB (α + ρ) (-ρ) u r) *
            endPairB (α + ρ) (-ρ) s r)⟩ : Pair ℝ))) := by
    refine ⟨fun r s u hr hrs hsu ↦ ?_, fun r s t u hr hrs hst htu ↦ ?_,
        fun r s₁ s₂ u hr hrs₁ hs₁u hrs₂ hs₂u ↦ ?_⟩
    · exact ⟨isLUnit_spanMap_iff.mpr (hflowP.1 r s u hr hrs hsu).1,
        isRUnit_spanMap_iff.mpr (hflowP.1 r s u hr hrs hsu).2⟩
    · refine ⟨?_, ?_⟩
      · have h := congrArg (spanMap V) (hflowP.2.1 r s t u hr hrs hst htu).1
        simpa only [spanMap_rmul] using h
      · have h := congrArg (spanMap V) (hflowP.2.1 r s t u hr hrs hst htu).2
        simpa only [spanMap_lmul] using h
    · have h := congrArg (spanMap V) (hflowP.2.2 r s₁ s₂ u hr hrs₁ hs₁u hrs₂ hs₂u)
      simpa only [map_add, map_smul, map_sub, spanMap_rone, spanMap_lone] using h
  have heq : ∀ r s u : ℝ, 0 ≤ r → r < s → s < u →
      spanMap V (
        ⟨((u - s) / (u - r)) • (Ring.inverse (endPairB (α + ρ) (-ρ) r u) *
              endPairB (α + ρ) (-ρ) s u),
         ((s - r) / (u - r)) • (Ring.inverse (endPairB (α + ρ) (-ρ) u r) *
              endPairB (α + ρ) (-ρ) s r)⟩) = x s r u := fun r s u hr hrs hsu ↦
    (spanMap_pairFlow_eq hρ hα hr hrs hsu).trans (hform r s u hr hrs hsu).symm
  refine ⟨fun r s u hr hrs hsu ↦ ?_, fun r s t u hr hrs hst htu ↦ ?_,
      fun r s₁ s₂ u hr hrs₁ hs₁u hrs₂ hs₂u ↦ ?_⟩
  · rw [← heq r s u hr hrs hsu]; exact hflowV.1 r s u hr hrs hsu
  · rw [← heq r s u hr hrs (hst.trans htu), ← heq s t u (hr.trans hrs.le) hst htu,
      ← heq r t u hr (hrs.trans hst) htu, ← heq r s t hr hrs hst]
    exact hflowV.2.1 r s t u hr hrs hst htu
  · rw [← heq r s₁ u hr hrs₁ hs₁u, ← heq r s₂ u hr hrs₂ hs₂u]
    exact hflowV.2.2 r s₁ s₂ u hr hrs₁ hs₁u hrs₂ hs₂u

/-- Complete unconditional characterization of two-way flows taking values in `span ℝ {rone, lone}`
inside any nontrivial real double near algebra. -/
theorem isTwoWayFlow_and_mem_span_iff {V : Type*} [AddCommGroup V] [Module ℝ V] [DoubleMonoid V]
    [DoubleNearAlgebra ℝ V] [Nontrivial V] (x : ℝ → ℝ → ℝ → V) :
    (IsTwoWayFlow x ∧ ∀ r s u : ℝ, 0 ≤ r → r < s → s < u →
      x s r u ∈ Submodule.span ℝ ({(rone : V), lone} : Set V)) ↔
      ∃ ρ ∈ Set.Icc (0 : ℝ) 1, ∃ α ≥ (0 : ℝ), ∀ r s u : ℝ, 0 ≤ r → r < s → s < u →
        let b : ℝ → ℝ → ℝ := fun a c ↦ α * a * c + ρ * (a + c) + 1 - ρ
        x s r u = ((u - s) * b s u / ((u - r) * b r u)) • rone +
          ((s - r) * b r s / ((u - r) * b r u)) • lone := by
  refine ⟨fun ⟨hx, hspan⟩ ↦ isTwoWayFlow_mem_span_exists hx hspan, ?_⟩
  rintro ⟨ρ, hρ, α, hα, hform⟩
  have hspan : ∀ r s u : ℝ, 0 ≤ r → r < s → s < u →
      x s r u ∈ Submodule.span ℝ ({(rone : V), lone} : Set V) := by
    intro r s u hr hrs hsu
    rw [hform r s u hr hrs hsu]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  exact ⟨(isTwoWayFlow_iff_of_mem_span hspan).mpr ⟨ρ, hρ, α, hα, hform⟩, hspan⟩

end SpanTwoWayFlow

end DoubleNearAlgebra

end Papers.arxiv_2007_03082
