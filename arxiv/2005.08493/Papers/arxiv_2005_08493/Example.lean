module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Dalby, "$X^*$ with weak* uniform
   Kadec-Klee property has Property($K^*$)", arXiv:2005.08493, https://arxiv.org/abs/2005.08493.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Normed.Lp.DirectSumDual
public import PaperLib.Analysis.Normed.Lp.Opial
public import Papers.arxiv_2005_08493.Defs

import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Counterexample Space for the Converse of the Main Implication

This module formalizes the `ℓ²`-direct sum counterexample space
`X = (ℓ₂ ⊕ ℓ₃ ⊕ ⋯ ⊕ ℓ_{n+2} ⊕ ⋯)₂` studied in the Example of Section 3 of Dalby's paper,
together with its explicit predual `DalbyPredual = (ℓ₂ ⊕ ℓ_{3/2} ⊕ ℓ_{4/3} ⊕ ⋯)₂` satisfying
`DalbySpace ≃ₗᵢ[ℝ] StrongDual ℝ DalbyPredual`.

We establish that `DalbySpace` and `DalbyPredual` are separable reflexive Banach spaces satisfying
Opial's property and Property($K$), that their duals satisfy Property($K^*$), and that
`DalbySpace` fails the uniform Kadec–Klee property (Sims). Consequently, viewing `DalbySpace` as
the dual of either `StrongDual ℝ DalbySpace` or `DalbyPredual` yields a separable reflexive Banach
space `E` whose dual `StrongDual ℝ E` has Property($K^*$) (and a weak-star sequentially compact
closed unit ball) while failing the weak-star uniform Kadec–Klee property, showing that the
converse of the main implication does not hold.

## Main declarations

* `dalbySummand`, `DalbySpace`: the summands `ℓ^{n+2}(ℕ; ℝ)` and their `ℓ²`-direct sum `X`.
* `dalbyPredualSummand`, `DalbyPredual`: the conjugate-exponent summands and their `ℓ²`-direct
  sum predual.
* `dalbyPredualDualEquiv`, `dalbySpaceDualEquiv`,
  `hasPropertyKStar_iff_of_linearIsometryEquiv`,
  `hasWeakStarUniformKadecKlee_iff_of_linearIsometryEquiv`,
  `weakStarOpialModulus_eq_of_linearIsometryEquiv`: explicit linear isometric equivalences
  `DalbySpace ≃ₗᵢ[ℝ] StrongDual ℝ DalbyPredual` and
  `DalbyPredual ≃ₗᵢ[ℝ] StrongDual ℝ DalbySpace`, and predual-isometry invariance of dual
  properties.
* `dalbySpace_separableSpace`, `dalbyPredual_separableSpace`, `dalbySpace_reflexive`,
  `dalbyPredual_reflexive`: separability and reflexivity of `DalbySpace` and `DalbyPredual`.
* `dalbySpace_hasOpial`, `dalbyPredual_hasOpial`, `dalbySpace_strongDual_hasOpial`: Opial's
  property on `DalbySpace`, `DalbyPredual`, and `StrongDual ℝ DalbySpace`.
* `dalbySpace_hasPropertyK`, `dalbyPredual_hasPropertyK`, `dalbySpace_hasPropertyKStar`,
  `dalbySpace_strongDual_hasPropertyKStar`, `dalbyPredual_hasPropertyKStar`: Property($K$) and
  Property($K^*$) on `DalbySpace`, `StrongDual ℝ DalbySpace`, and `DalbyPredual`.
* `tendsto_toWeakSpace_lp_single_one`, `tendsto_toWeakSpace_of_continuousLinearMap`,
  `norm_lp_single_add_single`: weak-nullity of unit coordinate vectors in `ℓᵖ` (`1 < p < ∞`),
  weak continuity of bounded linear maps, and two-coordinate `ℓᵖ` norm formula.
* `dalbySpace_not_hasUniformKadecKlee`,
  `dalbySpace_strongDual_not_hasWeakStarUniformKadecKlee`,
  `dalbyPredual_not_hasWeakStarUniformKadecKlee`, `dalbyPredual_counterexample`: failure of the
  uniform Kadec–Klee property on `DalbySpace` and failure of the weak-star uniform Kadec–Klee
  property on the duals of `StrongDual ℝ DalbySpace` and `DalbyPredual`.

## Source correspondence

- Specification file: `main.tex`.
- Abstract (`main.tex:47-48`), Section 1 (`main.tex:68`), and Section 3 Example
  (`main.tex:132-166`).

## Formalization notes

- In `main.tex:152-154`, the intermediate inequality `liminf y_n^*(y_∞) ≥ ‖y_∞‖_p^2` used to
  argue that `DalbySpace` satisfies Property($D$) and the uniform Opial condition is false for
  `p > 2` (and in fact `opialModulus ℝ DalbySpace 1 = 0`; see `Errata.lean`). Here we establish
  Property($K$) and Property($K^*$) directly via `lp.hasOpial_of_forall` and
  `hasPropertyK_of_hasOpial`, preserving the paper's headline counterexample unconditionally.
-/

public section

namespace Papers.arxiv_2005_08493

open Filter Function NormedSpace Set
open scoped ENNReal Topology

section Definitions

private lemma one_lt_nat_add_two (n : ℕ) : (1 : ℝ≥0∞) < (n : ℝ≥0∞) + 2 := by
  calc
    (1 : ℝ≥0∞) < 2 := by norm_num
    _ ≤ (n : ℝ≥0∞) + 2 := le_add_self

private lemma nat_add_two_ne_top (n : ℕ) : ((n : ℝ≥0∞) + 2) ≠ ∞ :=
  ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top n, ENNReal.ofNat_ne_top⟩

private lemma conjExponent_nat_add_two_ne_top (n : ℕ) :
    ((n : ℝ≥0∞) + 2).conjExponent ≠ ∞ := by
  have hconj := ENNReal.HolderConjugate.conjExponent (one_lt_nat_add_two n).le
  exact ((ENNReal.HolderConjugate.lt_top_iff_one_lt _ _).2 (one_lt_nat_add_two n)).ne

private lemma one_lt_conjExponent_nat_add_two (n : ℕ) :
    (1 : ℝ≥0∞) < ((n : ℝ≥0∞) + 2).conjExponent := by
  have hconj := (ENNReal.HolderConjugate.conjExponent (one_lt_nat_add_two n).le).symm
  exact (ENNReal.HolderConjugate.lt_top_iff_one_lt _ _).1 (nat_add_two_ne_top n).lt_top

/-- Scoped `Fact` witness that `1 ≤ (n : ℝ≥0∞) + 2` for each summand index `n : ℕ`. -/
scoped instance instFactOneLeNatAddTwo (n : ℕ) : Fact (1 ≤ (n : ℝ≥0∞) + 2) :=
  ⟨(one_lt_nat_add_two n).le⟩

/-- Scoped `Fact` witness that `1 ≤ ((n : ℝ≥0∞) + 2).conjExponent` for each summand index `n`. -/
scoped instance instFactOneLeConjExponentNatAddTwo (n : ℕ) :
    Fact (1 ≤ ((n : ℝ≥0∞) + 2).conjExponent) :=
  ⟨(one_lt_conjExponent_nat_add_two n).le⟩

/-- The `n`-th summand `ℓ^{n+2}(ℕ; ℝ)` of Dalby's counterexample space. -/
abbrev dalbySummand (n : ℕ) : Type :=
  lp (fun _ : ℕ ↦ ℝ) ((n : ℝ≥0∞) + 2)

/-- Dalby's counterexample space `X = (ℓ₂ ⊕ ℓ₃ ⊕ ⋯ ⊕ ℓ_{n+2} ⊕ ⋯)₂`. -/
abbrev DalbySpace : Type :=
  lp dalbySummand 2

/-- The `n`-th summand `ℓ^{(n+2)/(n+1)}(ℕ; ℝ)` of the explicit predual of `DalbySpace`. -/
abbrev dalbyPredualSummand (n : ℕ) : Type :=
  lp (fun _ : ℕ ↦ ℝ) ((n : ℝ≥0∞) + 2).conjExponent

/-- The explicit predual `(ℓ₂ ⊕ ℓ_{3/2} ⊕ ℓ_{4/3} ⊕ ⋯)₂` whose strong dual is isometrically
isomorphic to `DalbySpace`. -/
abbrev DalbyPredual : Type :=
  lp dalbyPredualSummand 2

end Definitions

section IsometricDuality

/-- Coordinatewise linear isometric equivalence between `ℓᵖ`-direct sums induced by a family of
fiberwise linear isometric equivalences. -/
private noncomputable def lpCongrLeft {ι : Type*} {E F : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : ∀ i, E i ≃ₗᵢ[ℝ] F i) :
    lp E p ≃ₗᵢ[ℝ] lp F p where
  toFun x := ⟨fun i ↦ e i (x i), by
    refine (lp.memℓp x).norm.mono fun i ↦ ?_
    simp only [(e i).norm_map, le_rfl]⟩
  invFun y := ⟨fun i ↦ (e i).symm (y i), by
    refine (lp.memℓp y).norm.mono fun i ↦ ?_
    simp only [(e i).symm.norm_map, le_rfl]⟩
  left_inv x := by
    ext i
    exact (e i).symm_apply_apply (x i)
  right_inv y := by
    ext i
    exact (e i).apply_symm_apply (y i)
  map_add' x y := by
    ext i
    exact map_add (e i) (x i) (y i)
  map_smul' c x := by
    ext i
    exact map_smul (e i) c (x i)
  norm_map' x := by
    rcases eq_or_ne p ∞ with rfl | hp
    · simp only [lp.norm_eq_ciSup]
      congr 1
      ext i
      exact (e i).norm_map (x i)
    · have hp₀ : 0 < p.toReal :=
        ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
      simp only [lp.norm_eq_tsum_rpow hp₀]
      congr 1
      refine tsum_congr fun i ↦ ?_
      change ‖e i (x i)‖ ^ p.toReal = ‖x i‖ ^ p.toReal
      rw [(e i).norm_map]

/-- Explicit linear isometric equivalence identifying `DalbySpace` with the continuous dual
`StrongDual ℝ DalbyPredual`. -/
noncomputable def dalbyPredualDualEquiv :
    DalbySpace ≃ₗᵢ[ℝ] StrongDual ℝ DalbyPredual := by
  have h2 : (2 : ℝ≥0∞).HolderConjugate 2 :=
    ENNReal.holderConjugate_iff.2 ENNReal.inv_two_add_inv_two
  refine (lpCongrLeft 2 fun n ↦ ?_).trans
    (lp.directSumDualEquiv ℝ dalbyPredualSummand 2 2 ENNReal.ofNat_ne_top)
  have hconj : ((n : ℝ≥0∞) + 2).HolderConjugate ((n : ℝ≥0∞) + 2).conjExponent :=
    ENNReal.HolderConjugate.conjExponent (one_lt_nat_add_two n).le
  exact lp.dualEquiv ℝ ℕ ((n : ℝ≥0∞) + 2) ((n : ℝ≥0∞) + 2).conjExponent
    (conjExponent_nat_add_two_ne_top n)

/-- Explicit linear isometric equivalence identifying `DalbyPredual` with the continuous dual
`StrongDual ℝ DalbySpace`. -/
noncomputable def dalbySpaceDualEquiv :
    DalbyPredual ≃ₗᵢ[ℝ] StrongDual ℝ DalbySpace := by
  have h2 : (2 : ℝ≥0∞).HolderConjugate 2 :=
    ENNReal.holderConjugate_iff.2 ENNReal.inv_two_add_inv_two
  refine (lpCongrLeft 2 fun n ↦ ?_).trans
    (lp.directSumDualEquiv ℝ dalbySummand 2 2 ENNReal.ofNat_ne_top)
  have hconj : (((n : ℝ≥0∞) + 2).conjExponent).HolderConjugate ((n : ℝ≥0∞) + 2) :=
    (ENNReal.HolderConjugate.conjExponent (one_lt_nat_add_two n).le).symm
  exact lp.dualEquiv ℝ ℕ ((n : ℝ≥0∞) + 2).conjExponent ((n : ℝ≥0∞) + 2)
    (nat_add_two_ne_top n)

/-- Contravariant linear isometric equivalence on `StrongDual` induced by `e : E ≃ₗᵢ[𝕜] F`. -/
private noncomputable def strongDualCongr {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (e : E ≃ₗᵢ[𝕜] F) :
    StrongDual 𝕜 E ≃ₗᵢ[𝕜] StrongDual 𝕜 F where
  toFun φ := φ.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  invFun ψ := ψ.comp e.toContinuousLinearEquiv.toContinuousLinearMap
  left_inv φ := by ext x; simp
  right_inv ψ := by ext y; simp
  map_add' φ ψ := by ext y; simp
  map_smul' c φ := by ext y; simp
  norm_map' φ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun y ↦ ?_
      change ‖φ (e.symm y)‖ ≤ ‖φ‖ * ‖y‖
      simpa only [e.symm.norm_map] using φ.le_opNorm (e.symm y)
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
      have h := (φ.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap).le_opNorm (e x)
      change ‖φ (e.symm (e x))‖ ≤ ‖φ.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap‖ *
        ‖e x‖ at h
      rw [e.symm_apply_apply, e.norm_map] at h
      exact h

private lemma tendsto_toWeakDual_strongDualCongr_iff {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (e : E ≃ₗᵢ[𝕜] F)
    {u : ℕ → StrongDual 𝕜 E} {x : StrongDual 𝕜 E} :
    Tendsto (fun n ↦ StrongDual.toWeakDual (strongDualCongr e (u n))) atTop
        (𝓝 (StrongDual.toWeakDual (strongDualCongr e x))) ↔
      Tendsto (fun n ↦ StrongDual.toWeakDual (u n)) atTop (𝓝 (StrongDual.toWeakDual x)) := by
  rw [tendsto_toWeakDual_iff_forall_eval_tendsto, tendsto_toWeakDual_iff_forall_eval_tendsto]
  constructor
  · intro h v
    simpa [strongDualCongr] using h (e v)
  · intro h w
    simpa [strongDualCongr] using h (e.symm w)

private lemma hasPropertyKStar_of_linearIsometryEquiv {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (f : E ≃ₗᵢ[𝕜] F)
    (hF : HasPropertyKStar 𝕜 F) : HasPropertyKStar 𝕜 E := by
  obtain ⟨K, hK, hprop⟩ := hasPropertyKStar_iff.1 hF
  refine hasPropertyKStar_iff.2 ⟨K, hK, fun u x hu_le hu_weak hu_norm hlim ↦ ?_⟩
  let df := strongDualCongr f
  have hv_le (n : ℕ) : ‖df (u n)‖ ≤ 1 := by rw [df.norm_map]; exact hu_le n
  have hv_weak : Tendsto (fun n ↦ StrongDual.toWeakDual (df (u n))) atTop
      (𝓝 (StrongDual.toWeakDual (0 : StrongDual 𝕜 F))) := by
    rw [← map_zero df]
    exact (tendsto_toWeakDual_strongDualCongr_iff f).2 hu_weak
  have hv_norm : Tendsto (fun n ↦ ‖df (u n)‖) atTop (𝓝 1) := by
    simpa only [df.norm_map] using hu_norm
  have hv_lim : liminf (fun n ↦ ‖df (u n) - df x‖) atTop ≤ 1 := by
    simpa only [← map_sub, df.norm_map] using hlim
  simpa only [df.norm_map] using hprop hv_le hv_weak hv_norm hv_lim

/-- Linear isometric equivalences of preduals preserve and reflect `HasPropertyKStar`. -/
theorem hasPropertyKStar_iff_of_linearIsometryEquiv {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (e : E ≃ₗᵢ[𝕜] F) :
    HasPropertyKStar 𝕜 E ↔ HasPropertyKStar 𝕜 F :=
  ⟨hasPropertyKStar_of_linearIsometryEquiv e.symm, hasPropertyKStar_of_linearIsometryEquiv e⟩

private lemma hasWeakStarUniformKadecKlee_of_linearIsometryEquiv {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (f : E ≃ₗᵢ[𝕜] F)
    (hF : HasWeakStarUniformKadecKlee 𝕜 F) : HasWeakStarUniformKadecKlee 𝕜 E := by
  refine hasWeakStarUniformKadecKlee_iff.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, h⟩ := hasWeakStarUniformKadecKlee_iff.1 hF hε
  refine ⟨δ, hδ, fun u x hu_le hsep hweak ↦ ?_⟩
  let df := strongDualCongr f
  have hv_le (n : ℕ) : ‖df (u n)‖ ≤ 1 := by rw [df.norm_map]; exact hu_le n
  have hv_sep : IsEpsSeparated ε (df ∘ u) := by
    rw [isEpsSeparated_iff, seqSep_def]
    have hfun : (fun p : ℕ × ℕ ↦ ‖(df ∘ u) p.1 - (df ∘ u) p.2‖) =
        fun p : ℕ × ℕ ↦ ‖u p.1 - u p.2‖ := by
      ext p
      simp only [Function.comp_apply, ← map_sub, df.norm_map]
    rw [hfun, ← seqSep_def]
    exact isEpsSeparated_iff.1 hsep
  have hv_weak : Tendsto (fun n ↦ StrongDual.toWeakDual (df (u n))) atTop
      (𝓝 (StrongDual.toWeakDual (df x))) :=
    (tendsto_toWeakDual_strongDualCongr_iff f).2 hweak
  simpa only [df.norm_map] using h hv_le hv_sep hv_weak

/-- Linear isometric equivalences of preduals preserve and reflect
`HasWeakStarUniformKadecKlee`. -/
theorem hasWeakStarUniformKadecKlee_iff_of_linearIsometryEquiv {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (e : E ≃ₗᵢ[𝕜] F) :
    HasWeakStarUniformKadecKlee 𝕜 E ↔ HasWeakStarUniformKadecKlee 𝕜 F :=
  ⟨hasWeakStarUniformKadecKlee_of_linearIsometryEquiv e.symm,
    hasWeakStarUniformKadecKlee_of_linearIsometryEquiv e⟩

private lemma weakStarOpialModulus_le_of_linearIsometryEquiv {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (f : E ≃ₗᵢ[𝕜] F) (c : ℝ) :
    weakStarOpialModulus 𝕜 F c ≤ weakStarOpialModulus 𝕜 E c := by
  rw [weakStarOpialModulus_def 𝕜 E c]
  refine le_sInf ?_
  rintro d ⟨u, x, hc, hx, hu_weak, hu_lim, rfl⟩
  let df := strongDualCongr f
  have hv_weak : Tendsto (fun n ↦ StrongDual.toWeakDual (df (u n))) atTop
      (𝓝 (StrongDual.toWeakDual (0 : StrongDual 𝕜 F))) := by
    rw [← map_zero df]
    exact (tendsto_toWeakDual_strongDualCongr_iff f).2 hu_weak
  have hv_lim : (1 : EReal) ≤ liminf (fun n ↦ (‖df (u n)‖ : EReal)) atTop := by
    simpa only [df.norm_map] using hu_lim
  have hmod := weakStarOpialModulus_le_of_witness hc (by rwa [df.norm_map] : c ≤ ‖df x‖)
    hv_weak hv_lim
  simpa only [← map_sub, df.norm_map] using hmod

/-- Linear isometric equivalences of preduals preserve `weakStarOpialModulus`. -/
theorem weakStarOpialModulus_eq_of_linearIsometryEquiv {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (e : E ≃ₗᵢ[𝕜] F) (c : ℝ) :
    weakStarOpialModulus 𝕜 E c = weakStarOpialModulus 𝕜 F c :=
  le_antisymm (weakStarOpialModulus_le_of_linearIsometryEquiv e.symm c)
    (weakStarOpialModulus_le_of_linearIsometryEquiv e c)

end IsometricDuality

section PositiveProperties

/-- `DalbySpace` is a separable Banach space. -/
theorem dalbySpace_separableSpace : TopologicalSpace.SeparableSpace DalbySpace := by
  have hsum : ∀ n : ℕ, TopologicalSpace.SeparableSpace (dalbySummand n) :=
    fun n ↦ lp.separableSpace (nat_add_two_ne_top n)
  exact lp.separableSpace ENNReal.ofNat_ne_top

/-- `DalbyPredual` is a separable Banach space. -/
theorem dalbyPredual_separableSpace : TopologicalSpace.SeparableSpace DalbyPredual := by
  have hsum : ∀ n : ℕ, TopologicalSpace.SeparableSpace (dalbyPredualSummand n) :=
    fun n ↦ lp.separableSpace (conjExponent_nat_add_two_ne_top n)
  exact lp.separableSpace ENNReal.ofNat_ne_top

/-- `DalbySpace` is reflexive (`Surjective (inclusionInDoubleDual ℝ DalbySpace)`). -/
theorem dalbySpace_reflexive : Surjective (inclusionInDoubleDual ℝ DalbySpace) :=
  lp.surjective_inclusionInDoubleDual_of_forall (by norm_num) ENNReal.ofNat_ne_top fun n ↦
    lp.surjective_inclusionInDoubleDual (one_lt_nat_add_two n) (nat_add_two_ne_top n)

/-- `DalbyPredual` is reflexive (`Surjective (inclusionInDoubleDual ℝ DalbyPredual)`). -/
theorem dalbyPredual_reflexive : Surjective (inclusionInDoubleDual ℝ DalbyPredual) :=
  lp.surjective_inclusionInDoubleDual_of_forall (by norm_num) ENNReal.ofNat_ne_top fun n ↦
    lp.surjective_inclusionInDoubleDual (one_lt_conjExponent_nat_add_two n)
      (conjExponent_nat_add_two_ne_top n)

/-- `DalbySpace` satisfies Opial's property (`NormedSpace.HasOpial ℝ DalbySpace`). -/
theorem dalbySpace_hasOpial : NormedSpace.HasOpial ℝ DalbySpace := by
  have _ : ∀ n : ℕ, NormedSpace.HasOpial ℝ (dalbySummand n) :=
    fun n ↦ lp.hasOpial (nat_add_two_ne_top n)
  exact lp.hasOpial_of_forall ENNReal.ofNat_ne_top

/-- `DalbyPredual` satisfies Opial's property (`NormedSpace.HasOpial ℝ DalbyPredual`). -/
theorem dalbyPredual_hasOpial : NormedSpace.HasOpial ℝ DalbyPredual := by
  have _ : ∀ n : ℕ, NormedSpace.HasOpial ℝ (dalbyPredualSummand n) :=
    fun n ↦ lp.hasOpial (conjExponent_nat_add_two_ne_top n)
  exact lp.hasOpial_of_forall ENNReal.ofNat_ne_top

/-- The strong dual `StrongDual ℝ DalbySpace` satisfies Opial's property. -/
theorem dalbySpace_strongDual_hasOpial :
    NormedSpace.HasOpial ℝ (StrongDual ℝ DalbySpace) :=
  dalbySpaceDualEquiv.hasOpial_iff.1 dalbyPredual_hasOpial

/-- `DalbySpace` has Sims's Property($K$). -/
theorem dalbySpace_hasPropertyK : HasPropertyK ℝ DalbySpace :=
  hasPropertyK_of_hasOpial dalbySpace_hasOpial

/-- `DalbyPredual` has Sims's Property($K$). -/
theorem dalbyPredual_hasPropertyK : HasPropertyK ℝ DalbyPredual :=
  hasPropertyK_of_hasOpial dalbyPredual_hasOpial

/-- The dual of `StrongDual ℝ DalbySpace` (isometric to `DalbySpace`) has Property($K^*$). -/
theorem dalbySpace_strongDual_hasPropertyKStar :
    HasPropertyKStar ℝ (StrongDual ℝ DalbySpace) :=
  (hasPropertyKStar_strongDual_iff dalbySpace_reflexive).2 dalbySpace_hasPropertyK

/-- `StrongDual ℝ DalbyPredual` (isometric to `DalbySpace`) has Property($K^*$). -/
theorem dalbyPredual_hasPropertyKStar : HasPropertyKStar ℝ DalbyPredual :=
  (hasPropertyKStar_iff_of_linearIsometryEquiv dalbySpaceDualEquiv).2
    dalbySpace_strongDual_hasPropertyKStar

/-- `StrongDual ℝ DalbySpace` has Property($K^*$). -/
theorem dalbySpace_hasPropertyKStar : HasPropertyKStar ℝ DalbySpace :=
  (hasPropertyKStar_iff_of_linearIsometryEquiv dalbyPredualDualEquiv).2
    ((hasPropertyKStar_strongDual_iff dalbyPredual_reflexive).2 dalbyPredual_hasPropertyK)

end PositiveProperties

section FailureOfUKK

/-- Standard unit coordinate vectors `lp.single p k 1` in `ℓᵖ(ℕ; ℝ)` are weakly null for
`1 < p < ∞`. -/
theorem tendsto_toWeakSpace_lp_single_one {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₁ : 1 < p)
    (hp_top : p ≠ ∞) :
    Tendsto (fun k : ℕ ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) p) (lp.single p k 1)) atTop
      (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) p) 0)) := by
  have hconj : p.conjExponent.HolderConjugate p :=
    (ENNReal.HolderConjugate.conjExponent hp₁.le).symm
  have hq_top : p.conjExponent ≠ ∞ :=
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt _ p).2 hp₁).ne
  have hq_pos : 0 < p.conjExponent.toReal :=
    (ENNReal.HolderConjugate.toReal_of_ne_top hq_top hp_top).pos
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro F
  simp only [map_zero]
  have hsumm : Summable (fun k : ℕ ↦ ‖F (lp.single p k 1)‖ ^ p.conjExponent.toReal) :=
    summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (ContinuousLinearMap.sum_norm_lp_single_rpow_le hq_top F)
  have hrpow0 := hsumm.tendsto_atTop_zero
  have hcont : Continuous (fun t : ℝ ↦ (max 0 t) ^ (1 / p.conjExponent.toReal)) :=
    (continuous_const.max continuous_id).rpow_const fun _ ↦ Or.inr (by positivity)
  have hnorm0 : Tendsto (fun k : ℕ ↦ ‖F (lp.single p k 1)‖) atTop (𝓝 0) := by
    have hcomp := (hcont.tendsto 0).comp hrpow0
    simp only [max_self, Real.zero_rpow (one_div_ne_zero hq_pos.ne')] at hcomp
    refine hcomp.congr fun k ↦ ?_
    dsimp only [Function.comp_apply]
    rw [max_eq_right (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
  exact tendsto_zero_iff_norm_tendsto_zero.2 hnorm0

/-- Every continuous linear map preserves sequential weak convergence. -/
theorem tendsto_toWeakSpace_of_continuousLinearMap {𝕜 E F : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) {u : ℕ → E} {x : E}
    (hu : Tendsto (fun k ↦ toWeakSpace 𝕜 E (u k)) atTop (𝓝 (toWeakSpace 𝕜 E x))) :
    Tendsto (fun k ↦ toWeakSpace 𝕜 F (T (u k))) atTop (𝓝 (toWeakSpace 𝕜 F (T x))) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hu ⊢
  intro G
  exact hu (G.comp T)

/-- Norm of a two-coordinate scalar vector `lp.single p i a + lp.single p j b` (`i ≠ j`,
`p ≠ ∞`). -/
theorem norm_lp_single_add_single {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {i j : ℕ} (hij : i ≠ j) (a b : ℝ) :
    ‖lp.single (E := fun _ : ℕ ↦ ℝ) p i a + lp.single (E := fun _ : ℕ ↦ ℝ) p j b‖ =
      (|a| ^ p.toReal + |b| ^ p.toReal) ^ (1 / p.toReal) := by
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top
  let f : ℕ → ℝ := fun m ↦ if m = i then a else b
  have hsum_eq : ∑ m ∈ ({i, j} : Finset ℕ), lp.single (E := fun _ : ℕ ↦ ℝ) p m (f m) =
      lp.single p i a + lp.single p j b := by
    rw [Finset.sum_pair hij]
    simp [f, hij.symm]
  have hrpow := lp.norm_sum_single hp_pos (E := fun _ : ℕ ↦ ℝ) f {i, j}
  rw [hsum_eq, Finset.sum_pair hij] at hrpow
  simp only [f, ↓reduceIte, hij.symm, Real.norm_eq_abs] at hrpow
  calc
    ‖lp.single (E := fun _ : ℕ ↦ ℝ) p i a + lp.single (E := fun _ : ℕ ↦ ℝ) p j b‖
        = (‖lp.single (E := fun _ : ℕ ↦ ℝ) p i a +
            lp.single (E := fun _ : ℕ ↦ ℝ) p j b‖ ^ p.toReal) ^ (1 / p.toReal) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    _ = (|a| ^ p.toReal + |b| ^ p.toReal) ^ (1 / p.toReal) := by rw [hrpow]

/-- **Sims's counterexample**: `DalbySpace` does not satisfy the uniform Kadec–Klee property. -/
theorem dalbySpace_not_hasUniformKadecKlee :
    ¬ NormedSpace.HasUniformKadecKlee ℝ DalbySpace := by
  intro hukk
  obtain ⟨δ, hδ, hprop⟩ :=
    NormedSpace.hasUniformKadecKlee_iff.1 hukk (show (0 : ℝ) < 1 / 2 by norm_num)
  have htend_inv : Tendsto (fun n : ℕ ↦ -((1 : ℝ) / ((n : ℝ) + 2))) atTop (𝓝 0) := by
    have h1 :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      refine h1.congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      push_cast
      ring
    simpa only [neg_zero] using h2.neg
  have htend_rpow : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-((1 : ℝ) / ((n : ℝ) + 2)))) atTop (𝓝 1) := by
    have hcont : Continuous (fun t : ℝ ↦ (2 : ℝ) ^ t) :=
      Real.continuous_const_rpow (by norm_num)
    have hcomp := (hcont.tendsto 0).comp htend_inv
    rw [Real.rpow_zero] at hcomp
    exact hcomp.congr fun _ ↦ rfl
  obtain ⟨n, hn⟩ := (htend_rpow.eventually (Ioi_mem_nhds (sub_lt_self 1 hδ))).exists
  let p : ℝ≥0∞ := (n : ℝ≥0∞) + 2
  have hp_top : p ≠ ∞ := nat_add_two_ne_top n
  have hp₁ : 1 < p := one_lt_nat_add_two n
  have hp_toReal : p.toReal = (n : ℝ) + 2 := by
    dsimp [p]
    rw [ENNReal.toReal_add (ENNReal.natCast_ne_top n) ENNReal.ofNat_ne_top,
      ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
  let c : ℝ := (2 : ℝ) ^ (-((1 : ℝ) / p.toReal))
  have hc_gt : 1 - δ < c := by simpa only [c, hp_toReal] using hn
  have hc_pos : 0 < c := Real.rpow_pos_of_pos zero_lt_two _
  have hc_mul : c * (2 : ℝ) ^ (1 / p.toReal) = 1 := by
    dsimp only [c]
    rw [← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero]
  let v : ℕ → dalbySummand n :=
    fun k ↦ c • (lp.single p 0 1 + lp.single p (k + 1) 1)
  let vInf : dalbySummand n := c • lp.single p 0 1
  let emb : dalbySummand n →L[ℝ] DalbySpace :=
    lp.singleContinuousLinearMap ℝ dalbySummand 2 n
  let u : ℕ → DalbySpace := fun k ↦ emb (v k)
  let x : DalbySpace := emb vInf
  have hu_norm (k : ℕ) : ‖u k‖ = 1 := by
    change ‖lp.single 2 n (v k)‖ = 1
    rw [lp.norm_single zero_lt_two]
    dsimp only [v]
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le,
      norm_lp_single_add_single hp_top (Nat.succ_ne_zero k).symm]
    simp only [abs_one, Real.one_rpow, one_add_one_eq_two, hc_mul]
  have hu_sep : IsEpsSeparated (1 / 2) u := by
    refine isEpsSeparated_iff.2 (lt_of_lt_of_le (by norm_num : (1 / 2 : ℝ) < 1) ?_)
    rw [le_seqSep_iff]
    intro j k hjk
    have hjk1 : j + 1 ≠ k + 1 := Nat.succ_ne_succ_iff.2 hjk
    have hdiff : u j - u k =
        lp.single 2 n (c • (lp.single p (j + 1) 1 + lp.single p (k + 1) (-1))) := by
      change lp.single 2 n (v j) - lp.single 2 n (v k) = _
      rw [← lp.single_sub]
      congr 1
      dsimp only [v]
      rw [← smul_sub, lp.single_neg]
      congr 1
      abel
    rw [hdiff, lp.norm_single zero_lt_two, norm_smul, Real.norm_of_nonneg hc_pos.le,
      norm_lp_single_add_single hp_top hjk1]
    simp only [abs_one, abs_neg, Real.one_rpow, one_add_one_eq_two, hc_mul, le_rfl]
  have hv_weak : Tendsto (fun k ↦ toWeakSpace ℝ (dalbySummand n) (v k)) atTop
      (𝓝 (toWeakSpace ℝ (dalbySummand n) vInf)) := by
    have h0 := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1
      (tendsto_toWeakSpace_lp_single_one hp₁ hp_top)
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro g
    have hg0 : Tendsto (fun k ↦ g (lp.single p (k + 1) 1)) atTop (𝓝 0) := by
      have hcomp := (h0 g).comp (tendsto_add_atTop_nat 1)
      rw [map_zero] at hcomp
      exact hcomp.congr fun _ ↦ rfl
    have hlin : Tendsto (fun k ↦ c * (g (lp.single p 0 1) + g (lp.single p (k + 1) 1))) atTop
        (𝓝 (c * (g (lp.single p 0 1) + 0))) :=
      ((tendsto_const_nhds.add hg0).const_mul c)
    simpa only [v, vInf, map_smul, map_add, smul_eq_mul, add_zero] using hlin
  have hu_weak : Tendsto (fun k ↦ toWeakSpace ℝ DalbySpace (u k)) atTop
      (𝓝 (toWeakSpace ℝ DalbySpace x)) :=
    tendsto_toWeakSpace_of_continuousLinearMap emb hv_weak
  have hx_norm : ‖x‖ = c := by
    change ‖lp.single 2 n vInf‖ = c
    rw [lp.norm_single zero_lt_two]
    dsimp only [vInf]
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le,
      lp.norm_single (zero_lt_one.trans hp₁), Real.norm_eq_abs, abs_one, mul_one]
  have hlt := hprop hu_norm hu_sep hu_weak
  rw [hx_norm] at hlt
  linarith

/-- The dual of `StrongDual ℝ DalbySpace` fails the weak-star uniform Kadec–Klee property. -/
theorem dalbySpace_strongDual_not_hasWeakStarUniformKadecKlee :
    ¬ HasWeakStarUniformKadecKlee ℝ (StrongDual ℝ DalbySpace) :=
  not_hasWeakStarUniformKadecKlee_strongDual_of_not_hasUniformKadecKlee
    dalbySpace_reflexive dalbySpace_not_hasUniformKadecKlee

/-- `StrongDual ℝ DalbyPredual` (isometric to `DalbySpace`) fails the weak-star uniform
Kadec–Klee property. -/
theorem dalbyPredual_not_hasWeakStarUniformKadecKlee :
    ¬ HasWeakStarUniformKadecKlee ℝ DalbyPredual :=
  fun h ↦ dalbySpace_strongDual_not_hasWeakStarUniformKadecKlee
    ((hasWeakStarUniformKadecKlee_iff_of_linearIsometryEquiv dalbySpaceDualEquiv).1 h)

/-- **Main Counterexample (`DalbyPredual`)**: `DalbyPredual` is a separable reflexive Banach space
whose strong dual is linearly isometric to `DalbySpace`, satisfies Property($K^*$), and fails the
weak-star uniform Kadec–Klee property. -/
theorem dalbyPredual_counterexample :
    TopologicalSpace.SeparableSpace DalbyPredual ∧
      Surjective (inclusionInDoubleDual ℝ DalbyPredual) ∧
      Nonempty (DalbySpace ≃ₗᵢ[ℝ] StrongDual ℝ DalbyPredual) ∧
      HasPropertyKStar ℝ DalbyPredual ∧
      ¬ HasWeakStarUniformKadecKlee ℝ DalbyPredual :=
  ⟨dalbyPredual_separableSpace, dalbyPredual_reflexive, ⟨dalbyPredualDualEquiv⟩,
    dalbyPredual_hasPropertyKStar, dalbyPredual_not_hasWeakStarUniformKadecKlee⟩

end FailureOfUKK

end Papers.arxiv_2005_08493
