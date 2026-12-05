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

public import PaperLib.Analysis.NormedSpace.NearlyUniformConvexity
public import PaperLib.Analysis.NormedSpace.Opial
public import Mathlib.Data.EReal.Operations
public import TauCeti.Analysis.Normed.Module.DualitySet

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Definitions for Property($K^*$), Opial's Modulus, Weak* UKK, and Property($D$)

This module formalizes all definitions from Section 2 of Dalby's paper together with Opial's
modulus on a dual space, Property($D$) via the duality map, and reflexivity transfer lemmas back
to the predual.

## Main declarations

* `HasPropertyK`, `hasPropertyK_iff`, `hasPropertyK_of_hasOpial`: Sims's Property($K$) and its
  derivation from `NormedSpace.HasOpial`.
* `HasPropertyKStar`, `hasPropertyKStar_iff`, `hasPropertyKStar_iff_unbounded`: Property($K^*$)
  on the dual space and its equivalence without the explicit unit-ball constraint over `RCLike`
  scalars.
* `opialModulus`, `opialModulus_def`, `opialModulus_lt_zero_eq_top`, `opialModulus_le_of_witness`,
  `zero_le_opialModulus_of_one_le`, `HasUniformOpialCondition`, `hasUniformOpialCondition_iff`,
  `hasUniformOpialCondition_iff_hasUniformOpialLiminf`: `EReal`-valued Opial modulus and the
  uniform Opial condition, proved equivalent to `NormedSpace.HasUniformOpialLiminf`.
* `weakStarOpialModulus`, `weakStarOpialModulus_def`, `weakStarOpialModulus_lt_zero_eq_top`,
  `weakStarOpialModulus_le_of_witness`, `norm_le_liminf_of_tendsto_weakDual`,
  `Tendsto.isBounded_range_of_toWeakDual`, `zero_le_weakStarOpialModulus_of_one_le`: weak-star
  Opial modulus on `StrongDual`, weak-star lower semicontinuity of the dual norm, Banach–Steinhaus
  boundedness of weak-star convergent sequences, and nonnegativity at `1 ≤ c`.
* `HasWeakStarUniformKadecKlee`, `hasWeakStarUniformKadecKlee_iff`,
  `HasWeakStarUniformKadecKleeLiteral`, `hasWeakStarUniformKadecKleeLiteral_iff`: the weak-star
  uniform Kadec–Klee property (repaired limit bound and literal source statement).
* `HasPropertyD`, `hasPropertyD_iff`: Property($D$) of Dalby and Sims via `TauCeti.dualitySet`.
* `hasPropertyKStar_strongDual_iff`,
  `not_hasWeakStarUniformKadecKlee_strongDual_of_not_hasUniformKadecKlee`: reflexivity transfer
  between `StrongDual 𝕜 E` and `E`.

## Source correspondence

- Specification file: `main.tex`.
- Section 2 (`main.tex:74-82`): `HasPropertyK`, `HasPropertyKStar`.
- Section 2 (`main.tex:84-93`): `opialModulus`, `HasUniformOpialCondition`.
- Section 2 (`main.tex:95-103`) and `main.tex:126`: `HasWeakStarUniformKadecKlee`,
  `HasWeakStarUniformKadecKleeLiteral`.
- Section 3 (`main.tex:107, 109, 112`): `weakStarOpialModulus`.
- Section 3 (`main.tex:136-144`): `HasPropertyD`.

## Formalization notes

- In `main.tex:101`, the definition of the weak* uniform Kadec–Klee property concludes
  `‖x_n^*‖ < 1 - δ` instead of the limit-norm bound `‖x^*‖ < 1 - δ` actually used in the proof
  at `main.tex:126` (and matching `NormedSpace.HasUniformKadecKlee`). `HasWeakStarUniformKadecKlee`
  captures the intended repaired definition, while `HasWeakStarUniformKadecKleeLiteral` preserves
  the literal source formula for explicit refutation.
- In `main.tex:89` and `main.tex:107, 109, 112`, the infima defining `opialModulus` and
  `weakStarOpialModulus` can run over an empty set (when `c < 0` or in finite-dimensional spaces).
  We take values in `EReal` so the empty infimum evaluates to `⊤` (`+∞`) rather than a totalized
  real default `0`.
-/

public section

namespace Papers.arxiv_2005_08493

open Bornology Filter NormedSpace Set
open scoped Topology

section WeakDualHelpers

/-- A family in `StrongDual 𝕜 E` converges in the weak-star topology if and only if its evaluation
at every vector `v : E` converges in `𝕜`. -/
theorem tendsto_toWeakDual_iff_forall_eval_tendsto {α 𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    {l : Filter α} {u : α → StrongDual 𝕜 E} {x : StrongDual 𝕜 E} :
    Tendsto (fun n ↦ StrongDual.toWeakDual (u n)) l (𝓝 (StrongDual.toWeakDual x)) ↔
      ∀ v : E, Tendsto (fun n ↦ u n v) l (𝓝 (x v)) :=
  _root_.tendsto_iff_forall_eval_tendsto_topDualPairing

/-- **Sequential weak-star lower semicontinuity of the dual norm**: if `u n` converges weak-star
to `x` in `StrongDual 𝕜 E`, then `(‖x‖ : EReal) ≤ liminf (fun n ↦ (‖u n‖ : EReal)) atTop`. -/
theorem norm_le_liminf_of_tendsto_weakDual {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {u : ℕ → StrongDual 𝕜 E}
    {x : StrongDual 𝕜 E}
    (hu : Tendsto (fun n ↦ StrongDual.toWeakDual (u n)) atTop (𝓝 (StrongDual.toWeakDual x))) :
    (‖x‖ : EReal) ≤ liminf (fun n ↦ (‖u n‖ : EReal)) atTop := by
  have hL_nonneg : 0 ≤ liminf (fun n ↦ (‖u n‖ : EReal)) atTop :=
    le_liminf_of_le (isCoboundedUnder_ge_of_le atTop fun _ ↦ le_top)
      (Eventually.of_forall fun n ↦ EReal.coe_nonneg.2 (norm_nonneg (u n)))
  cases hlim : liminf (fun n ↦ (‖u n‖ : EReal)) atTop with
  | bot =>
    rw [hlim] at hL_nonneg
    exact absurd hL_nonneg (not_le_of_gt EReal.bot_lt_zero)
  | top => exact le_top
  | coe L =>
    rw [EReal.coe_le_coe_iff]
    rw [hlim, EReal.coe_nonneg] at hL_nonneg
    refine x.opNorm_le_bound hL_nonneg fun v ↦ ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := ε / (‖v‖ + 1)
    have hδ : 0 < δ := div_pos hε (add_pos_of_nonneg_of_pos (norm_nonneg v) zero_lt_one)
    have hM_lt : liminf (fun n ↦ (‖u n‖ : EReal)) atTop < ((L + δ : ℝ) : EReal) := by
      rw [hlim, EReal.coe_lt_coe_iff]
      exact lt_add_of_pos_right L hδ
    have hfreq : ∃ᶠ n in atTop, ‖u n‖ < L + δ := by
      have hf := frequently_lt_of_liminf_lt
        (isCoboundedUnder_ge_of_le atTop fun _ ↦ le_top) hM_lt
      simpa only [EReal.coe_lt_coe_iff] using hf
    have hv_tendsto : Tendsto (fun n ↦ ‖u n v‖) atTop (𝓝 ‖x v‖) :=
      ((tendsto_toWeakDual_iff_forall_eval_tendsto.1 hu) v).norm
    have hbound : ‖x v‖ ≤ (L + δ) * ‖v‖ := by
      by_contra! hlt
      obtain ⟨n, hn_norm, hn_eval⟩ :=
        (hfreq.and_eventually (hv_tendsto.eventually (Ioi_mem_nhds hlt))).exists
      have h1 : ‖u n v‖ ≤ (L + δ) * ‖v‖ :=
        (u n).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right hn_norm.le (norm_nonneg v))
      linarith
    have hδv : δ * ‖v‖ ≤ ε := by
      have hv_pos : 0 < ‖v‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg v) zero_lt_one
      calc
        δ * ‖v‖ = ε * (‖v‖ / (‖v‖ + 1)) := by dsimp [δ]; ring
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one hv_pos).2 (le_add_of_nonneg_right zero_le_one)) hε.le
        _ = ε := mul_one ε
    linarith [show (L + δ) * ‖v‖ = L * ‖v‖ + δ * ‖v‖ by ring]

/-- Every weak-star convergent sequence in `StrongDual 𝕜 E` over a Banach space `E` is
operator-norm bounded (via the Banach–Steinhaus theorem). -/
theorem Tendsto.isBounded_range_of_toWeakDual {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {u : ℕ → StrongDual 𝕜 E}
    {x : StrongDual 𝕜 E}
    (hu : Tendsto (fun n ↦ StrongDual.toWeakDual (u n)) atTop (𝓝 (StrongDual.toWeakDual x))) :
    IsBounded (range u) := by
  have hpt : ∀ v : E, ∃ C : ℝ, ∀ n : ℕ, ‖u n v‖ ≤ C := by
    intro v
    have hv := tendsto_toWeakDual_iff_forall_eval_tendsto.1 hu v
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hv 1 zero_lt_one
    refine ⟨‖x v‖ + 1 + ∑ k ∈ Finset.range N, ‖u k v‖, fun n ↦ ?_⟩
    rcases lt_or_ge n N with hn | hn
    · have hsum : ‖u n v‖ ≤ ∑ k ∈ Finset.range N, ‖u k v‖ :=
        Finset.single_le_sum (f := fun k ↦ ‖u k v‖) (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_range.2 hn)
      have hnonneg : 0 ≤ ‖x v‖ + 1 := add_nonneg (norm_nonneg (x v)) zero_le_one
      linarith
    · have hdist : ‖u n v - x v‖ < 1 := by simpa only [dist_eq_norm] using hN n hn
      have htri : ‖u n v‖ ≤ ‖u n v - x v‖ + ‖x v‖ := by
        simpa only [sub_add_cancel] using norm_add_le (u n v - x v) (x v)
      have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range N, ‖u k v‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
  obtain ⟨C, hC⟩ := banach_steinhaus (g := u) hpt
  refine isBounded_iff_forall_norm_le.2 ⟨C, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact hC n

private lemma coe_liminf_eq_liminf_coe {a : ℕ → ℝ}
    (hcobdd : atTop.IsCoboundedUnder (· ≥ ·) a)
    (hbdd : atTop.IsBoundedUnder (· ≥ ·) a) :
    ((liminf a atTop : ℝ) : EReal) = liminf (fun n ↦ (a n : EReal)) atTop :=
  EReal.coe_strictMono.monotone.map_liminf_of_continuousAt a
    continuous_coe_real_ereal.continuousAt hcobdd hbdd

end WeakDualHelpers

section PropertyK

/-- A normed space `E` has **Property($K$)** if there exists `K ∈ [0, 1)` such that whenever a
sequence `(u n)` converges weakly to `0`, `‖u n‖ → 1`, and `liminf ‖u n - x‖ ≤ 1`, one has
`‖x‖ ≤ K`. -/
def HasPropertyK (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] : Prop :=
  ∃ K ∈ Set.Ico (0 : ℝ) 1, ∀ ⦃u : ℕ → E⦄ ⦃x : E⦄,
    Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E 0)) →
    Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 1) →
    liminf (fun n ↦ ‖u n - x‖) atTop ≤ 1 →
    ‖x‖ ≤ K

/-- Defining characterization of `HasPropertyK`. -/
@[simp, grind =]
theorem hasPropertyK_iff {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    HasPropertyK 𝕜 E ↔
      ∃ K ∈ Set.Ico (0 : ℝ) 1, ∀ ⦃u : ℕ → E⦄ ⦃x : E⦄,
        Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E 0)) →
        Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 1) →
        liminf (fun n ↦ ‖u n - x‖) atTop ≤ 1 →
        ‖x‖ ≤ K :=
  Iff.rfl

/-- Every space satisfying Opial's property has Property($K$) with witness `K = 0`. -/
theorem hasPropertyK_of_hasOpial {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (h : NormedSpace.HasOpial 𝕜 E) :
    HasPropertyK 𝕜 E := by
  refine ⟨0, ⟨le_rfl, zero_lt_one⟩, fun u x hu_weak hu_norm hlim ↦ ?_⟩
  by_contra! hx_pos
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp only [h0, norm_zero, lt_irrefl] at hx_pos
  have hlt := h.liminf_lt_liminf_add hu_weak (neg_ne_zero.2 hx_ne)
  rw [hu_norm.liminf_eq] at hlt
  simp only [← sub_eq_add_neg] at hlt
  exact hlt.not_ge hlim

/-- A dual space `StrongDual 𝕜 E` has **Property($K^*$)** if there exists `K ∈ [0, 1)` such that
whenever a sequence `(u n)` in the closed unit ball of `StrongDual 𝕜 E` converges weak-star to
`0`, `‖u n‖ → 1`, and `liminf ‖u n - x‖ ≤ 1`, one has `‖x‖ ≤ K`. -/
def HasPropertyKStar (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] : Prop :=
  ∃ K ∈ Set.Ico (0 : ℝ) 1, ∀ ⦃u : ℕ → StrongDual 𝕜 E⦄ ⦃x : StrongDual 𝕜 E⦄,
    (∀ n, ‖u n‖ ≤ 1) →
    Tendsto (fun n ↦ StrongDual.toWeakDual (u n)) atTop
      (𝓝 (StrongDual.toWeakDual (0 : StrongDual 𝕜 E))) →
    Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 1) →
    liminf (fun n ↦ ‖u n - x‖) atTop ≤ 1 →
    ‖x‖ ≤ K

/-- Defining characterization of `HasPropertyKStar`. -/
@[simp, grind =]
theorem hasPropertyKStar_iff {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    HasPropertyKStar 𝕜 E ↔
      ∃ K ∈ Set.Ico (0 : ℝ) 1, ∀ ⦃u : ℕ → StrongDual 𝕜 E⦄ ⦃x : StrongDual 𝕜 E⦄,
        (∀ n, ‖u n‖ ≤ 1) →
        Tendsto (fun n ↦ StrongDual.toWeakDual (u n)) atTop
          (𝓝 (StrongDual.toWeakDual (0 : StrongDual 𝕜 E))) →
        Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 1) →
        liminf (fun n ↦ ‖u n - x‖) atTop ≤ 1 →
        ‖x‖ ≤ K :=
  Iff.rfl

/-- Over `RCLike` scalars, `HasPropertyKStar` is equivalent to the same condition without the
global unit-ball hypothesis `∀ n, ‖u n‖ ≤ 1`, by rescaling `(u n)` by `(max 1 ‖u n‖)⁻¹`. -/
theorem hasPropertyKStar_iff_unbounded {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    HasPropertyKStar 𝕜 E ↔
      ∃ K ∈ Set.Ico (0 : ℝ) 1, ∀ ⦃u : ℕ → StrongDual 𝕜 E⦄ ⦃x : StrongDual 𝕜 E⦄,
        Tendsto (fun n ↦ StrongDual.toWeakDual (u n)) atTop
          (𝓝 (StrongDual.toWeakDual (0 : StrongDual 𝕜 E))) →
        Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 1) →
        liminf (fun n ↦ ‖u n - x‖) atTop ≤ 1 →
        ‖x‖ ≤ K := by
  rw [hasPropertyKStar_iff]
  constructor
  · rintro ⟨K, hK, hprop⟩
    refine ⟨K, hK, fun u x hu_weak hu_norm hlim ↦ ?_⟩
    let c : ℕ → ℝ := fun n ↦ (max 1 ‖u n‖)⁻¹
    let v : ℕ → StrongDual 𝕜 E := fun n ↦ ((c n : ℝ) : 𝕜) • u n
    have hc_pos (n : ℕ) : 0 < max 1 ‖u n‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hc_nonneg (n : ℕ) : 0 ≤ c n := inv_nonneg.2 (hc_pos n).le
    have hv_le_one (n : ℕ) : ‖v n‖ ≤ 1 := by
      dsimp [v, c]
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (hc_nonneg n)]
      exact (mul_le_mul_of_nonneg_left (le_max_right 1 ‖u n‖) (hc_nonneg n)).trans_eq
        (inv_mul_cancel₀ (hc_pos n).ne')
    have hc_tendsto : Tendsto c atTop (𝓝 1) := by
      have hmax : Tendsto (fun n ↦ max 1 ‖u n‖) atTop (𝓝 (max 1 1)) :=
        tendsto_const_nhds.max hu_norm
      rw [max_self] at hmax
      simpa only [c, inv_one] using hmax.inv₀ one_ne_zero
    have hv_norm : Tendsto (fun n ↦ ‖v n‖) atTop (𝓝 1) := by
      have hmul : Tendsto (fun n ↦ c n * ‖u n‖) atTop (𝓝 (1 * 1)) := hc_tendsto.mul hu_norm
      rw [mul_one] at hmul
      refine hmul.congr fun n ↦ ?_
      dsimp [v]
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (hc_nonneg n)]
    have hv_weak : Tendsto (fun n ↦ StrongDual.toWeakDual (v n)) atTop
        (𝓝 (StrongDual.toWeakDual (0 : StrongDual 𝕜 E))) := by
      rw [tendsto_toWeakDual_iff_forall_eval_tendsto] at hu_weak ⊢
      intro y
      have hsc : Tendsto (fun n ↦ ((c n : ℝ) : 𝕜)) atTop (𝓝 ((1 : ℝ) : 𝕜)) :=
        (RCLike.continuous_ofReal.tendsto 1).comp hc_tendsto
      simpa only [v, smul_apply, smul_eq_mul, RCLike.ofReal_one, zero_apply, mul_zero] using
        hsc.mul (hu_weak y)
    have hv_diff : Tendsto (fun n ↦ ‖v n - u n‖) atTop (𝓝 0) := by
      have hmul : Tendsto (fun n ↦ |c n - 1| * ‖u n‖) atTop (𝓝 (|1 - 1| * 1)) :=
        ((hc_tendsto.sub_const 1).abs).mul hu_norm
      simp only [sub_self, abs_zero, zero_mul] at hmul
      refine hmul.congr fun n ↦ ?_
      have hsub : v n - u n = ((c n - 1 : ℝ) : 𝕜) • u n := by
        simp only [v, RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, one_smul]
      rw [hsub, norm_smul, RCLike.norm_ofReal]
    have hu_sub_bdd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖u n - x‖) :=
      (isBoundedUnder_le_add hu_norm.isBoundedUnder_le isBoundedUnder_const).mono_le
        (Eventually.of_forall fun n ↦ norm_sub_le (u n) x)
    have hv_sub_bdd_ge : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ ‖v n - x‖) :=
      isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩
    have hsum_cobdd :
        IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ‖v n - u n‖ + ‖u n - x‖) :=
      (isBoundedUnder_le_add hv_diff.isBoundedUnder_le hu_sub_bdd).isCoboundedUnder_ge
    have hlim_v : liminf (fun n ↦ ‖v n - x‖) atTop ≤ 1 := by
      calc
        liminf (fun n ↦ ‖v n - x‖) atTop
            ≤ liminf (fun n ↦ ‖v n - u n‖ + ‖u n - x‖) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_) hv_sub_bdd_ge hsum_cobdd
          simpa only [sub_add_sub_cancel] using norm_add_le (v n - u n) (u n - x)
        _ ≤ limsup (fun n ↦ ‖v n - u n‖) atTop + liminf (fun n ↦ ‖u n - x‖) atTop :=
          liminf_add_le (isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩)
            hv_diff.isBoundedUnder_le (isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩)
            hu_sub_bdd.isCoboundedUnder_ge
        _ = 0 + liminf (fun n ↦ ‖u n - x‖) atTop := by rw [hv_diff.limsup_eq]
        _ ≤ 1 := by simpa only [zero_add] using hlim
    exact hprop hv_le_one hv_weak hv_norm hlim_v
  · rintro ⟨K, hK, hprop⟩
    exact ⟨K, hK, fun u x _ hu_weak hu_norm hlim ↦ hprop hu_weak hu_norm hlim⟩

end PropertyK

section OpialModulus

/-- **Opial's modulus** `r_E(c)` of a seminormed space `E`, taking values in `EReal` so that
empty witness sets evaluate to `⊤`. -/
@[expose] noncomputable def opialModulus (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (c : ℝ) : EReal :=
  sInf {d : EReal | ∃ (u : ℕ → E) (x : E),
    0 ≤ c ∧ c ≤ ‖x‖ ∧
    Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E 0)) ∧
    (1 : EReal) ≤ liminf (fun n ↦ (‖u n‖ : EReal)) atTop ∧
    d = liminf (fun n ↦ (‖u n - x‖ : EReal)) atTop - 1}

/-- Defining `sInf` formula for `opialModulus`. -/
theorem opialModulus_def (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (c : ℝ) :
    opialModulus 𝕜 E c =
      sInf {d : EReal | ∃ (u : ℕ → E) (x : E),
        0 ≤ c ∧ c ≤ ‖x‖ ∧
        Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E 0)) ∧
        (1 : EReal) ≤ liminf (fun n ↦ (‖u n‖ : EReal)) atTop ∧
        d = liminf (fun n ↦ (‖u n - x‖ : EReal)) atTop - 1} :=
  rfl

/-- For `c < 0`, the defining witness set of `opialModulus` is empty, so
`opialModulus 𝕜 E c = ⊤`. -/
theorem opialModulus_lt_zero_eq_top {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {c : ℝ} (hc : c < 0) :
    opialModulus 𝕜 E c = ⊤ := by
  rw [opialModulus_def]
  have hempty : {d : EReal | ∃ (u : ℕ → E) (x : E),
      0 ≤ c ∧ c ≤ ‖x‖ ∧
      Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E 0)) ∧
      (1 : EReal) ≤ liminf (fun n ↦ (‖u n‖ : EReal)) atTop ∧
      d = liminf (fun n ↦ (‖u n - x‖ : EReal)) atTop - 1} = ∅ := by
    ext d
    simp [hc.not_ge]
  rw [hempty, sInf_empty]

/-- Upper bound on `opialModulus 𝕜 E c` from an admissible weakly null witness pair `(u, x)`. -/
theorem opialModulus_le_of_witness {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {c : ℝ} (hc : 0 ≤ c)
    {u : ℕ → E} {x : E} (hx : c ≤ ‖x‖)
    (hu_weak : Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E 0)))
    (hu_liminf : (1 : EReal) ≤ liminf (fun n ↦ (‖u n‖ : EReal)) atTop) :
    opialModulus 𝕜 E c ≤ liminf (fun n ↦ (‖u n - x‖ : EReal)) atTop - 1 :=
  sInf_le ⟨u, x, hc, hx, hu_weak, hu_liminf, rfl⟩

/-- For `1 ≤ c`, sequential weak lower semicontinuity of the norm ensures
`0 ≤ opialModulus 𝕜 E c` over `RCLike` scalars. -/
theorem zero_le_opialModulus_of_one_le {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {c : ℝ} (hc : 1 ≤ c) :
    0 ≤ opialModulus 𝕜 E c := by
  rw [opialModulus_def]
  refine le_sInf ?_
  rintro d ⟨u, x, -, hx, hu_weak, -, rfl⟩
  have hsub_weak : Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n - x)) atTop
      (𝓝 (toWeakSpace 𝕜 E (-x))) := by
    simpa only [map_sub, map_zero, zero_sub, map_neg] using
      hu_weak.sub (tendsto_const_nhds (x := toWeakSpace 𝕜 E x))
  have hwlsc : ‖-x‖ ≤ liminf (fun n ↦ ‖u n - x‖) atTop :=
    NormedSpace.norm_le_liminf_of_tendsto_weak hsub_weak
  rw [norm_neg] at hwlsc
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hu_weak.isBounded_range_of_toWeakSpace
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ‖u n - x‖) :=
    isCoboundedUnder_ge_of_le atTop fun n ↦
      (norm_sub_le (u n) x).trans (add_le_add (hC (u n) (mem_range_self n)) le_rfl)
  have hbdd : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ ‖u n - x‖) :=
    isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩
  have h1_le : (1 : EReal) ≤ liminf (fun n ↦ (‖u n - x‖ : EReal)) atTop := by
    rw [← coe_liminf_eq_liminf_coe hcobdd hbdd]
    exact EReal.coe_le_coe_iff.2 (hc.trans (hx.trans hwlsc))
  exact (EReal.sub_nonneg (.inr (EReal.coe_ne_top 1)) (.inr (EReal.coe_ne_bot 1))).2 h1_le

/-- A seminormed space `E` satisfies the **uniform Opial condition** if `0 < opialModulus 𝕜 E c`
for every `c > 0`. -/
def HasUniformOpialCondition (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] : Prop :=
  ∀ c : ℝ, 0 < c → (0 : EReal) < opialModulus 𝕜 E c

/-- Defining characterization of `HasUniformOpialCondition`. -/
@[simp, grind =]
theorem hasUniformOpialCondition_iff {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    HasUniformOpialCondition 𝕜 E ↔ ∀ c : ℝ, 0 < c → (0 : EReal) < opialModulus 𝕜 E c :=
  Iff.rfl

/-- Over `RCLike` scalars, `HasUniformOpialCondition 𝕜 E` is equivalent to
`NormedSpace.HasUniformOpialLiminf 𝕜 E`. -/
theorem hasUniformOpialCondition_iff_hasUniformOpialLiminf {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    HasUniformOpialCondition 𝕜 E ↔ NormedSpace.HasUniformOpialLiminf 𝕜 E := by
  rw [hasUniformOpialCondition_iff, NormedSpace.hasUniformOpialLiminf_iff]
  constructor
  · intro h c hc
    have hpos : (0 : EReal) < opialModulus 𝕜 E c := h c hc
    obtain ⟨a, ha0, ha⟩ := exists_between hpos
    have ha_ne_top : a ≠ ⊤ := ha.ne_top
    have ha_ne_bot : a ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) ha0.le
    lift a to ℝ using ⟨ha_ne_top, ha_ne_bot⟩
    have ha_pos : 0 < a := EReal.coe_pos.1 ha0
    refine ⟨a, ha_pos, fun u y hu_lim hu_weak hy ↦ ?_⟩
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hu_weak.isBounded_range_of_toWeakSpace
    have hu_cobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ‖u n‖) :=
      isCoboundedUnder_ge_of_le atTop fun n ↦ hC (u n) (mem_range_self n)
    have hu_bdd : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ ‖u n‖) :=
      isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩
    have huy_cobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ‖u n + y‖) :=
      isCoboundedUnder_ge_of_le atTop fun n ↦
        (norm_add_le (u n) y).trans (add_le_add (hC (u n) (mem_range_self n)) le_rfl)
    have huy_bdd : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ ‖u n + y‖) :=
      isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩
    have hu_ereal : (1 : EReal) ≤ liminf (fun n ↦ (‖u n‖ : EReal)) atTop := by
      rw [← coe_liminf_eq_liminf_coe hu_cobdd hu_bdd]
      exact EReal.coe_le_coe_iff.2 hu_lim
    have hmod_le := opialModulus_le_of_witness (𝕜 := 𝕜) (E := E) hc.le
      (by rwa [norm_neg] : c ≤ ‖-y‖) hu_weak hu_ereal
    have hlt : (a : EReal) < liminf (fun n ↦ (‖u n - -y‖ : EReal)) atTop - 1 :=
      ha.trans_le hmod_le
    simp only [sub_neg_eq_add] at hlt
    rw [← coe_liminf_eq_liminf_coe huy_cobdd huy_bdd, ← EReal.coe_one, ← EReal.coe_sub,
      EReal.coe_lt_coe_iff] at hlt
    linarith
  · intro h c hc
    obtain ⟨r, hr, hbound⟩ := h hc
    refine lt_of_lt_of_le (EReal.coe_pos.2 hr) ?_
    rw [opialModulus_def]
    refine le_sInf ?_
    rintro d ⟨u, x, -, hx, hu_weak, hu_ereal, rfl⟩
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hu_weak.isBounded_range_of_toWeakSpace
    have hu_cobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ‖u n‖) :=
      isCoboundedUnder_ge_of_le atTop fun n ↦ hC (u n) (mem_range_self n)
    have hu_bdd : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ ‖u n‖) :=
      isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩
    have hux_cobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ‖u n - x‖) :=
      isCoboundedUnder_ge_of_le atTop fun n ↦
        (norm_sub_le (u n) x).trans (add_le_add (hC (u n) (mem_range_self n)) le_rfl)
    have hux_bdd : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ ‖u n - x‖) :=
      isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩
    have hu_lim : 1 ≤ liminf (fun n ↦ ‖u n‖) atTop := by
      rw [← coe_liminf_eq_liminf_coe hu_cobdd hu_bdd] at hu_ereal
      exact EReal.coe_le_coe_iff.1 hu_ereal
    have hle := hbound hu_lim hu_weak (by rwa [norm_neg] : c ≤ ‖-x‖)
    simp only [← sub_eq_add_neg] at hle
    rw [← coe_liminf_eq_liminf_coe hux_cobdd hux_bdd, ← EReal.coe_one, ← EReal.coe_sub,
      EReal.coe_le_coe_iff]
    linarith

end OpialModulus

section WeakStarOpialModulus

/-- The **weak-star Opial modulus** `r_{E^*}(c)` of `StrongDual 𝕜 E`, taking values in `EReal` so
that empty witness sets evaluate to `⊤`. -/
@[expose] noncomputable def weakStarOpialModulus (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (c : ℝ) : EReal :=
  sInf {d : EReal | ∃ (u : ℕ → StrongDual 𝕜 E) (x : StrongDual 𝕜 E),
    0 ≤ c ∧ c ≤ ‖x‖ ∧
    Tendsto (fun n ↦ StrongDual.toWeakDual (u n)) atTop
      (𝓝 (StrongDual.toWeakDual (0 : StrongDual 𝕜 E))) ∧
    (1 : EReal) ≤ liminf (fun n ↦ (‖u n‖ : EReal)) atTop ∧
    d = liminf (fun n ↦ (‖u n - x‖ : EReal)) atTop - 1}

/-- Defining `sInf` formula for `weakStarOpialModulus`. -/
theorem weakStarOpialModulus_def (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (c : ℝ) :
    weakStarOpialModulus 𝕜 E c =
      sInf {d : EReal | ∃ (u : ℕ → StrongDual 𝕜 E) (x : StrongDual 𝕜 E),
        0 ≤ c ∧ c ≤ ‖x‖ ∧
        Tendsto (fun n ↦ StrongDual.toWeakDual (u n)) atTop
          (𝓝 (StrongDual.toWeakDual (0 : StrongDual 𝕜 E))) ∧
        (1 : EReal) ≤ liminf (fun n ↦ (‖u n‖ : EReal)) atTop ∧
        d = liminf (fun n ↦ (‖u n - x‖ : EReal)) atTop - 1} :=
  rfl

/-- For `c < 0`, the defining witness set of `weakStarOpialModulus` is empty, so
`weakStarOpialModulus 𝕜 E c = ⊤`. -/
theorem weakStarOpialModulus_lt_zero_eq_top {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {c : ℝ} (hc : c < 0) :
    weakStarOpialModulus 𝕜 E c = ⊤ := by
  rw [weakStarOpialModulus_def]
  have hempty : {d : EReal | ∃ (u : ℕ → StrongDual 𝕜 E) (x : StrongDual 𝕜 E),
      0 ≤ c ∧ c ≤ ‖x‖ ∧
      Tendsto (fun n ↦ StrongDual.toWeakDual (u n)) atTop
        (𝓝 (StrongDual.toWeakDual (0 : StrongDual 𝕜 E))) ∧
      (1 : EReal) ≤ liminf (fun n ↦ (‖u n‖ : EReal)) atTop ∧
      d = liminf (fun n ↦ (‖u n - x‖ : EReal)) atTop - 1} = ∅ := by
    ext d
    simp [hc.not_ge]
  rw [hempty, sInf_empty]

/-- Upper bound on `weakStarOpialModulus 𝕜 E c` from an admissible weak-star null witness pair
`(u, x)`. -/
theorem weakStarOpialModulus_le_of_witness {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {c : ℝ} (hc : 0 ≤ c)
    {u : ℕ → StrongDual 𝕜 E} {x : StrongDual 𝕜 E} (hx : c ≤ ‖x‖)
    (hu_weak : Tendsto (fun n ↦ StrongDual.toWeakDual (u n)) atTop
      (𝓝 (StrongDual.toWeakDual (0 : StrongDual 𝕜 E))))
    (hu_liminf : (1 : EReal) ≤ liminf (fun n ↦ (‖u n‖ : EReal)) atTop) :
    weakStarOpialModulus 𝕜 E c ≤ liminf (fun n ↦ (‖u n - x‖ : EReal)) atTop - 1 :=
  sInf_le ⟨u, x, hc, hx, hu_weak, hu_liminf, rfl⟩

/-- For `1 ≤ c`, sequential weak-star lower semicontinuity of the dual norm ensures
`0 ≤ weakStarOpialModulus 𝕜 E c`. -/
theorem zero_le_weakStarOpialModulus_of_one_le {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {c : ℝ} (hc : 1 ≤ c) :
    0 ≤ weakStarOpialModulus 𝕜 E c := by
  rw [weakStarOpialModulus_def]
  refine le_sInf ?_
  rintro d ⟨u, x, -, hx, hu_weak, -, rfl⟩
  have hsub_weak : Tendsto (fun n ↦ StrongDual.toWeakDual (u n - x)) atTop
      (𝓝 (StrongDual.toWeakDual (-x))) := by
    simpa only [map_sub, map_zero, zero_sub, map_neg] using
      hu_weak.sub (tendsto_const_nhds (x := StrongDual.toWeakDual x))
  have hwlsc := norm_le_liminf_of_tendsto_weakDual hsub_weak
  rw [norm_neg] at hwlsc
  have h1_le : (1 : EReal) ≤ liminf (fun n ↦ (‖u n - x‖ : EReal)) atTop :=
    (EReal.coe_le_coe_iff.2 (hc.trans hx)).trans hwlsc
  exact (EReal.sub_nonneg (.inr (EReal.coe_ne_top 1)) (.inr (EReal.coe_ne_bot 1))).2 h1_le

end WeakStarOpialModulus

section WeakStarUKK

/-- A dual space `StrongDual 𝕜 E` has the **weak-star uniform Kadec–Klee property** if for every
`ε > 0` there exists `δ > 0` such that the weak-star limit `x` of any `ε`-separated sequence `(u n)`
in the closed unit ball of `StrongDual 𝕜 E` satisfies `‖x‖ < 1 - δ`. -/
def HasWeakStarUniformKadecKlee (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] : Prop :=
  ∀ ⦃ε : ℝ⦄, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧
      ∀ ⦃u : ℕ → StrongDual 𝕜 E⦄ ⦃x : StrongDual 𝕜 E⦄,
        (∀ n, ‖u n‖ ≤ 1) →
        IsEpsSeparated ε u →
        Tendsto (fun n ↦ StrongDual.toWeakDual (u n)) atTop (𝓝 (StrongDual.toWeakDual x)) →
        ‖x‖ < 1 - δ

/-- Defining characterization of `HasWeakStarUniformKadecKlee`. -/
@[simp, grind =]
theorem hasWeakStarUniformKadecKlee_iff {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    HasWeakStarUniformKadecKlee 𝕜 E ↔
      ∀ ⦃ε : ℝ⦄, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧
          ∀ ⦃u : ℕ → StrongDual 𝕜 E⦄ ⦃x : StrongDual 𝕜 E⦄,
            (∀ n, ‖u n‖ ≤ 1) →
            IsEpsSeparated ε u →
            Tendsto (fun n ↦ StrongDual.toWeakDual (u n)) atTop
              (𝓝 (StrongDual.toWeakDual x)) →
            ‖x‖ < 1 - δ :=
  Iff.rfl

/-- Literal source statement of the weak-star uniform Kadec–Klee property, concluding
`∀ n, ‖u n‖ < 1 - δ` instead of `‖x‖ < 1 - δ` (preserved for documenting the source discrepancy). -/
def HasWeakStarUniformKadecKleeLiteral (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] : Prop :=
  ∀ ⦃ε : ℝ⦄, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧
      ∀ ⦃u : ℕ → StrongDual 𝕜 E⦄ ⦃x : StrongDual 𝕜 E⦄,
        (∀ n, ‖u n‖ ≤ 1) →
        IsEpsSeparated ε u →
        Tendsto (fun n ↦ StrongDual.toWeakDual (u n)) atTop (𝓝 (StrongDual.toWeakDual x)) →
        ∀ n, ‖u n‖ < 1 - δ

/-- Defining characterization of `HasWeakStarUniformKadecKleeLiteral`. -/
@[simp, grind =]
theorem hasWeakStarUniformKadecKleeLiteral_iff {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    HasWeakStarUniformKadecKleeLiteral 𝕜 E ↔
      ∀ ⦃ε : ℝ⦄, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧
          ∀ ⦃u : ℕ → StrongDual 𝕜 E⦄ ⦃x : StrongDual 𝕜 E⦄,
            (∀ n, ‖u n‖ ≤ 1) →
            IsEpsSeparated ε u →
            Tendsto (fun n ↦ StrongDual.toWeakDual (u n)) atTop
              (𝓝 (StrongDual.toWeakDual x)) →
            ∀ n, ‖u n‖ < 1 - δ :=
  Iff.rfl

end WeakStarUKK

section PropertyD

/-- A normed space `E` has **Property($D$)** if there exists a nondecreasing strictly positive
function `α : ℝ → ℝ` on `(0, ∞)` such that whenever `u n ⇀ x` with `x ≠ 0`, `‖u n - x‖ → 1`,
and `uStar n ∈ TauCeti.dualitySet 𝕜 (u n)` for all `n`, one has
`α ‖x‖ ≤ liminf (fun n ↦ RCLike.re (uStar n x)) atTop`. -/
def HasPropertyD (𝕜 E : Type*) [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    Prop :=
  ∃ α : ℝ → ℝ, MonotoneOn α (Set.Ioi 0) ∧ (∀ t : ℝ, 0 < t → 0 < α t) ∧
    ∀ ⦃u : ℕ → E⦄ ⦃x : E⦄ ⦃uStar : ℕ → StrongDual 𝕜 E⦄,
      Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E x)) →
      x ≠ 0 →
      Tendsto (fun n ↦ ‖u n - x‖) atTop (𝓝 1) →
      (∀ n, uStar n ∈ TauCeti.dualitySet 𝕜 (u n)) →
      α ‖x‖ ≤ liminf (fun n ↦ RCLike.re (uStar n x)) atTop

/-- Defining characterization of `HasPropertyD`. -/
@[simp, grind =]
theorem hasPropertyD_iff {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    HasPropertyD 𝕜 E ↔
      ∃ α : ℝ → ℝ, MonotoneOn α (Set.Ioi 0) ∧ (∀ t : ℝ, 0 < t → 0 < α t) ∧
        ∀ ⦃u : ℕ → E⦄ ⦃x : E⦄ ⦃uStar : ℕ → StrongDual 𝕜 E⦄,
          Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E x)) →
          x ≠ 0 →
          Tendsto (fun n ↦ ‖u n - x‖) atTop (𝓝 1) →
          (∀ n, uStar n ∈ TauCeti.dualitySet 𝕜 (u n)) →
          α ‖x‖ ≤ liminf (fun n ↦ RCLike.re (uStar n x)) atTop :=
  Iff.rfl

end PropertyD

section ReflexivityTransfer

private lemma tendsto_toWeakDual_ofSurjective_iff {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E))
    {u : ℕ → E} {x : E} :
    Tendsto (fun n ↦ StrongDual.toWeakDual
        (LinearIsometryEquiv.ofSurjective (inclusionInDoubleDualLi 𝕜) hE (u n))) atTop
      (𝓝 (StrongDual.toWeakDual
        (LinearIsometryEquiv.ofSurjective (inclusionInDoubleDualLi 𝕜) hE x))) ↔
      Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E x)) := by
  rw [tendsto_toWeakDual_iff_forall_eval_tendsto,
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  simp only [LinearIsometryEquiv.coe_ofSurjective, inclusionInDoubleDualLi,
    LinearIsometry.coe_mk, ContinuousLinearMap.coe_coe, dual_def]

/-- In a reflexive normed space over `RCLike` scalars, `StrongDual 𝕜 E` has Property($K^*$) if
and only if `E` has Property($K$). -/
theorem hasPropertyKStar_strongDual_iff {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E)) :
    HasPropertyKStar 𝕜 (StrongDual 𝕜 E) ↔ HasPropertyK 𝕜 E := by
  let e : E ≃ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E) :=
    LinearIsometryEquiv.ofSurjective (inclusionInDoubleDualLi 𝕜) hE
  constructor
  · intro hKStar
    rw [hasPropertyKStar_iff_unbounded] at hKStar
    obtain ⟨K, hK, hprop⟩ := hKStar
    refine hasPropertyK_iff.2 ⟨K, hK, fun u x hu_weak hu_norm hlim ↦ ?_⟩
    have hv_weak : Tendsto (fun n ↦ StrongDual.toWeakDual (e (u n))) atTop
        (𝓝 (StrongDual.toWeakDual (0 : StrongDual 𝕜 (StrongDual 𝕜 E)))) := by
      rw [← map_zero e]
      exact (tendsto_toWeakDual_ofSurjective_iff hE).2 hu_weak
    have hv_norm : Tendsto (fun n ↦ ‖e (u n)‖) atTop (𝓝 1) := by
      simpa only [e.norm_map] using hu_norm
    have hv_lim : liminf (fun n ↦ ‖e (u n) - e x‖) atTop ≤ 1 := by
      simpa only [← map_sub, e.norm_map] using hlim
    simpa only [e.norm_map] using hprop hv_weak hv_norm hv_lim
  · intro hK
    obtain ⟨K, hK, hprop⟩ := hasPropertyK_iff.1 hK
    refine hasPropertyKStar_iff.2 ⟨K, hK, fun v φ _ hv_weak hv_norm hlim ↦ ?_⟩
    have hu_weak : Tendsto (fun n ↦ toWeakSpace 𝕜 E (e.symm (v n))) atTop
        (𝓝 (toWeakSpace 𝕜 E 0)) := by
      refine (tendsto_toWeakDual_ofSurjective_iff hE).1 ?_
      simpa only [e, LinearIsometryEquiv.apply_symm_apply, map_zero] using hv_weak
    have hu_norm : Tendsto (fun n ↦ ‖e.symm (v n)‖) atTop (𝓝 1) := by
      simpa only [e.symm.norm_map] using hv_norm
    have hu_lim : liminf (fun n ↦ ‖e.symm (v n) - e.symm φ‖) atTop ≤ 1 := by
      simpa only [← map_sub, e.symm.norm_map] using hlim
    simpa only [e.symm.norm_map] using hprop hu_weak hu_norm hu_lim

/-- In a reflexive normed space over `RCLike` scalars, failure of the uniform Kadec–Klee property
on `E` implies failure of the weak-star uniform Kadec–Klee property on `StrongDual 𝕜 E`. -/
theorem not_hasWeakStarUniformKadecKlee_strongDual_of_not_hasUniformKadecKlee {𝕜 E : Type*}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E))
    (hnot : ¬ NormedSpace.HasUniformKadecKlee 𝕜 E) :
    ¬ HasWeakStarUniformKadecKlee 𝕜 (StrongDual 𝕜 E) := by
  intro hws
  apply hnot
  refine NormedSpace.hasUniformKadecKlee_iff.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, h⟩ := hasWeakStarUniformKadecKlee_iff.1 hws hε
  refine ⟨δ, hδ, fun u x hu_norm hsep hweak ↦ ?_⟩
  let e : E ≃ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E) :=
    LinearIsometryEquiv.ofSurjective (inclusionInDoubleDualLi 𝕜) hE
  have hv_ball (n : ℕ) : ‖e (u n)‖ ≤ 1 := by
    rw [e.norm_map, hu_norm n]
  have hv_sep : IsEpsSeparated ε (e ∘ u) := by
    rw [isEpsSeparated_iff, seqSep_def]
    have hfun : (fun p : ℕ × ℕ ↦ ‖(e ∘ u) p.1 - (e ∘ u) p.2‖) =
        fun p : ℕ × ℕ ↦ ‖u p.1 - u p.2‖ := by
      ext p
      simp only [Function.comp_apply, ← map_sub, e.norm_map]
    rw [hfun, ← seqSep_def]
    exact isEpsSeparated_iff.1 hsep
  have hv_weak : Tendsto (fun n ↦ StrongDual.toWeakDual (e (u n))) atTop
      (𝓝 (StrongDual.toWeakDual (e x))) :=
    (tendsto_toWeakDual_ofSurjective_iff hE).2 hweak
  simpa only [e.norm_map] using h hv_ball hv_sep hv_weak

end ReflexivityTransfer

end Papers.arxiv_2005_08493
