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

public import Mathlib.Analysis.Normed.Module.WeakDual
public import Papers.arxiv_2005_08493.Defs
public import TauCeti.Analysis.Normed.Lp.Basic

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Weak* Uniform Kadec–Klee Duals Have Property($K^*$)

This module formalizes Section 3 (lines 105–130) of Dalby's paper: the relationship between
Opial's modulus at `1` and Property($K$) / Property($K^*$), the positivity of the weak-star Opial
modulus `r_{E^*}(1)` when `E^*` has the weak-star uniform Kadec–Klee property, the main theorem
that `E^*` has Property($K^*$), and infinite-dimensional non-vacuity witnesses on `ℓ²(ℕ; ℝ)`. All
declarations are proved under standard Lean axioms.

## Main declarations

* `zero_lt_opialModulus_one_iff`, `hasPropertyK_of_zero_lt_opialModulus_one`: exact uniform-margin
  characterization of `0 < opialModulus 𝕜 E 1` and derivation of `HasPropertyK 𝕜 E`.
* `zero_lt_weakStarOpialModulus_one_iff`,
  `hasPropertyKStar_of_zero_lt_weakStarOpialModulus_one`: exact uniform-margin characterization of
  `0 < weakStarOpialModulus 𝕜 E 1` and derivation of `HasPropertyKStar 𝕜 E`.
* `zero_lt_weakStarOpialModulus_one_of_hasWeakStarUniformKadecKlee`: positivity of
  `weakStarOpialModulus 𝕜 E 1` under `HasWeakStarUniformKadecKlee 𝕜 E`.
* `hasPropertyKStar_of_hasWeakStarUniformKadecKlee`: main theorem that
  `HasWeakStarUniformKadecKlee 𝕜 E` implies `HasPropertyKStar 𝕜 E`.
* `hasWeakStarUniformKadecKlee_of_hasUniformKadecKlee_strongDual`,
  `hasWeakStarUniformKadecKlee_lp_two_real`, `hasPropertyKStar_lp_two_real`: reflexivity transfer
  from `HasUniformKadecKlee` on `StrongDual` and non-vacuity witnesses on `ℓ²(ℕ; ℝ)`.

## Source correspondence

- Specification file: `main.tex`.
- Section 3 (`main.tex:107`): `hasPropertyK_of_zero_lt_opialModulus_one`,
  `hasPropertyKStar_of_zero_lt_weakStarOpialModulus_one`, `zero_lt_opialModulus_one_iff`,
  `zero_lt_weakStarOpialModulus_one_iff`.
- Section 3, Proposition 3.1 (`main.tex:109-130`):
  `zero_lt_weakStarOpialModulus_one_of_hasWeakStarUniformKadecKlee`.
- Abstract and Section 1 (`main.tex:47, 62`) combined with Section 3 (`main.tex:107, 109`):
  `hasPropertyKStar_of_hasWeakStarUniformKadecKlee`.

## Formalization notes

- In `main.tex:107`, Dalby cites [1] for the equivalence between Property($K$) and `r_X(1) > 0`
  on separable Banach spaces (and its dual transfer to Property($K^*$) and `r_{X^*}(1) > 0`).
  The `(←)` implications hold unconditionally (`hasPropertyK_of_zero_lt_opialModulus_one`,
  `hasPropertyKStar_of_zero_lt_weakStarOpialModulus_one`) and suffice for the main theorem, while
  the `(→)` implications fail on `DalbySpace` (`Errata.lean`); `zero_lt_opialModulus_one_iff` and
  `zero_lt_weakStarOpialModulus_one_iff` give the exact uniform-margin equivalences.
- In Proposition 3.1 (`main.tex:120-128`), `δ > 0` is chosen at separation `ε / 2` before
  specializing to `ε < δ`. Extracting a subsequence with fixed separation `≥ 5 / 8` from
  `x_n^* ⇀* 0` and `liminf ‖x_n^*‖ ≥ 1` fixes `δ` upfront at separation `1 / 4` and removes the
  unused completeness and weak-star sequential compactness assumptions.
-/

public section

namespace Papers.arxiv_2005_08493

open Bornology Filter NormedSpace Set
open scoped ENNReal Topology

section LiminfHelpers

private lemma coe_liminf_eq_liminf_coe_real {a : ℕ → ℝ}
    (hcobdd : atTop.IsCoboundedUnder (· ≥ ·) a) (hbdd : atTop.IsBoundedUnder (· ≥ ·) a) :
    ((liminf a atTop : ℝ) : EReal) = liminf (fun n ↦ (a n : EReal)) atTop :=
  EReal.coe_strictMono.monotone.map_liminf_of_continuousAt a
    continuous_coe_real_ereal.continuousAt hcobdd hbdd

private lemma liminf_ereal_le_one_add_of_sub_one_le {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {r : ℝ}
    (hle : liminf (fun n ↦ (a n : EReal)) atTop - 1 ≤ (r : EReal)) :
    liminf (fun n ↦ (a n : EReal)) atTop ≤ ((1 + r : ℝ) : EReal) := by
  cases hlim : liminf (fun n ↦ (a n : EReal)) atTop with
  | bot =>
    have h0 : 0 ≤ liminf (fun n ↦ (a n : EReal)) atTop :=
      le_liminf_of_le (isCoboundedUnder_ge_of_le atTop fun _ ↦ le_top)
        (Eventually.of_forall fun n ↦ EReal.coe_nonneg.2 (ha n))
    exact absurd (hlim ▸ h0) (not_le_of_gt EReal.bot_lt_zero)
  | top => rw [hlim] at hle; exact absurd hle (not_le_of_gt (EReal.coe_lt_top r))
  | coe A =>
    rw [hlim, ← EReal.coe_one, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
    exact EReal.coe_le_coe_iff.2 (by linarith)

private lemma eventually_lt_norm_of_lt_one {F : Type*} [SeminormedAddCommGroup F] {u : ℕ → F}
    (hu : (1 : EReal) ≤ liminf (fun n ↦ (‖u n‖ : EReal)) atTop) {c : ℝ} (hc : c < 1) :
    ∀ᶠ n in atTop, c < ‖u n‖ := by
  simpa only [EReal.coe_lt_coe_iff] using
    eventually_lt_of_lt_liminf ((EReal.coe_lt_coe_iff.2 hc).trans_le hu)
      (isBoundedUnder_of ⟨0, fun _ ↦ EReal.coe_nonneg.2 (norm_nonneg _)⟩)

private lemma exists_strictMono_forall_of_frequently {P : ℕ → ℕ → Prop}
    (hP : ∀ k, ∃ᶠ n in atTop, P k n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, P k (φ k) := by
  have hex (k N : ℕ) : ∃ n ≥ N, P k n := Filter.frequently_atTop.1 (hP k) N
  let φ : ℕ → ℕ := fun k ↦ Nat.rec (Classical.choose (hex 0 0))
    (fun m prev ↦ Classical.choose (hex (m + 1) (prev + 1))) k
  refine ⟨φ, strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (Classical.choose_spec (hex (k + 1) (φ k + 1))).1, fun k ↦ ?_⟩
  cases k with
  | zero => exact (Classical.choose_spec (hex 0 0)).2
  | succ m => exact (Classical.choose_spec (hex (m + 1) (φ m + 1))).2

private lemma exists_norm_le_one_lt_apply {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {f : StrongDual 𝕜 E} {c : ℝ}
    (hc : 0 ≤ c) (hlt : c < ‖f‖) :
    ∃ y : E, ‖y‖ ≤ 1 ∧ c < ‖f y‖ := by
  by_contra! hle
  refine hlt.not_ge (f.opNorm_le_bound hc fun z ↦ ?_)
  rcases eq_or_lt_of_le (norm_nonneg z) with hz0 | hz_pos
  · by_contra! hfz
    rw [← hz0, mul_zero] at hfz
    let R : ℝ := (c + 1) / ‖f z‖
    have hR_pos : 0 < R := div_pos (by linarith) hfz
    have hRz : ‖((R : ℝ) : 𝕜) • z‖ ≤ 1 := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hR_pos, ← hz0, mul_zero]; exact zero_le_one
    have hbound := hle (((R : ℝ) : 𝕜) • z) hRz
    rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos hR_pos] at hbound
    linarith [div_mul_cancel₀ (c + 1) hfz.ne']
  · let y : E := ((‖z‖⁻¹ : ℝ) : 𝕜) • z
    have hy : ‖y‖ ≤ 1 := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hz_pos.le),
        inv_mul_cancel₀ hz_pos.ne']
    have hbound := hle y hy
    rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hz_pos.le)] at hbound
    exact mul_comm c ‖z‖ ▸ (inv_mul_le_iff₀ hz_pos).1 hbound

private lemma norm_le_of_tendsto_norm_one_of_liminf_le {𝕜 F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] {r : ℝ} (hr_pos : 0 < r) (hr_half : r ≤ 1 / 2)
    {u : ℕ → F} {x : F} (hu_norm : Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 1))
    (hlim : liminf (fun n ↦ ‖u n - x‖) atTop ≤ 1 + r / 2)
    (hmod : ∀ y : F, 1 ≤ ‖y‖ → (r : EReal) < liminf (fun n ↦ (‖u n - y‖ : EReal)) atTop - 1) :
    ‖x‖ ≤ 1 - r / 2 := by
  by_contra! hx_gt
  have hx_pos : 0 < ‖x‖ := by linarith
  classical
  let y : F := if 1 ≤ ‖x‖ then x else ((‖x‖⁻¹ : ℝ) : 𝕜) • x
  have hy_norm : 1 ≤ ‖y‖ := by
    dsimp only [y]; split_ifs with hx1
    · exact hx1
    · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hx_pos.le),
        inv_mul_cancel₀ hx_pos.ne']
  let c₀ : ℝ := max 0 (1 - ‖x‖)
  have hxy_norm : ‖x - y‖ ≤ c₀ := by
    dsimp only [y, c₀]; split_ifs with hx1
    · rw [sub_self, norm_zero]; exact le_max_left 0 _
    · have hsub : x - ((‖x‖⁻¹ : ℝ) : 𝕜) • x = ((1 - ‖x‖⁻¹ : ℝ) : 𝕜) • x := by
        simp only [RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, one_smul]
      have hinv : 1 ≤ ‖x‖⁻¹ := (one_le_inv₀ hx_pos).2 (le_of_not_ge hx1)
      rw [hsub, norm_smul, RCLike.norm_ofReal, abs_of_nonpos (by linarith), neg_sub, sub_mul,
        inv_mul_cancel₀ hx_pos.ne', one_mul]
      exact le_max_right 0 _
  obtain ⟨N₀, hN₀⟩ :=
    eventually_atTop.1 (hu_norm.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)))
  have hux_bdd_le : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖u n - x‖) :=
    ⟨2 + ‖x‖, eventually_map.2 (eventually_atTop.2 ⟨N₀, fun n hn ↦
      (norm_sub_le (u n) x).trans (add_le_add (hN₀ n hn).le le_rfl)⟩)⟩
  have hux_bdd : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ ‖u n - x‖) :=
    isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩
  have huy_cobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ‖u n - y‖) :=
    isCoboundedUnder_ge_of_eventually_le atTop (x := 2 + ‖y‖)
      (eventually_atTop.2 ⟨N₀, fun n hn ↦
        (norm_sub_le (u n) y).trans (add_le_add (hN₀ n hn).le le_rfl)⟩)
  have huy_bdd : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ ‖u n - y‖) :=
    isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩
  have huy_le : liminf (fun n ↦ ‖u n - y‖) atTop ≤ 1 + r / 2 + c₀ := by
    have htri (n : ℕ) : ‖u n - y‖ ≤ c₀ + ‖u n - x‖ := by
      linarith [show ‖u n - y‖ ≤ ‖u n - x‖ + ‖x - y‖ by
        simpa only [sub_add_sub_cancel] using norm_add_le (u n - x) (x - y)]
    have hsum_cobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ c₀ + ‖u n - x‖) :=
      isCoboundedUnder_ge_of_eventually_le atTop (x := c₀ + (2 + ‖x‖))
        (eventually_atTop.2 ⟨N₀, fun n hn ↦
          add_le_add le_rfl ((norm_sub_le (u n) x).trans (add_le_add (hN₀ n hn).le le_rfl))⟩)
    calc
      liminf (fun n ↦ ‖u n - y‖) atTop ≤ liminf (fun n ↦ c₀ + ‖u n - x‖) atTop :=
        liminf_le_liminf (Eventually.of_forall htri) huy_bdd hsum_cobdd
      _ ≤ limsup (fun _ : ℕ ↦ c₀) atTop + liminf (fun n ↦ ‖u n - x‖) atTop :=
        liminf_add_le isBoundedUnder_const isBoundedUnder_const hux_bdd
          hux_bdd_le.isCoboundedUnder_ge
      _ = c₀ + liminf (fun n ↦ ‖u n - x‖) atTop := by rw [limsup_const]
      _ ≤ 1 + r / 2 + c₀ := by linarith
  have hlt_ereal := hmod y hy_norm
  rw [← coe_liminf_eq_liminf_coe_real huy_cobdd huy_bdd, ← EReal.coe_one, ← EReal.coe_sub,
    EReal.coe_lt_coe_iff] at hlt_ereal
  have h1x_nonneg : 0 ≤ 1 - ‖x‖ := by
    by_contra! hneg; linarith [show c₀ = 0 from max_eq_left hneg.le]
  linarith [max_eq_right h1x_nonneg]

private lemma exists_strictMono_smul_inv_norm_liminf_le {𝕜 F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] {u : ℕ → F} {x : F} {r : ℝ}
    (hx_le : ‖x‖ ≤ 1 + r)
    (hu_liminf : (1 : EReal) ≤ liminf (fun n ↦ (‖u n‖ : EReal)) atTop)
    (hux_liminf : liminf (fun n ↦ (‖u n - x‖ : EReal)) atTop ≤ ((1 + r : ℝ) : EReal)) :
    ∃ (θ : ℕ → ℕ) (L : ℝ), StrictMono θ ∧ 1 ≤ L ∧ (∀ k, 0 < ‖u (θ k)‖) ∧
      Tendsto (fun k ↦ ‖u (θ k)‖) atTop (𝓝 L) ∧
      liminf (fun k ↦ ‖(((‖u (θ k)‖⁻¹ : ℝ) : 𝕜) • u (θ k)) - x‖) atTop ≤ 1 + r := by
  have hfreq_step (k : ℕ) :
      ∃ᶠ n in atTop, ‖u n - x‖ < 1 + r + 1 / ((k : ℝ) + 1) ∧ (1 / 2 : ℝ) < ‖u n‖ := by
    have hlt_ereal :
        liminf (fun n ↦ (‖u n - x‖ : EReal)) atTop < ((1 + r + 1 / ((k : ℝ) + 1) : ℝ) : EReal) :=
      hux_liminf.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right (1 + r) (by positivity)))
    have hfreq : ∃ᶠ n in atTop, ‖u n - x‖ < 1 + r + 1 / ((k : ℝ) + 1) := by
      simpa only [EReal.coe_lt_coe_iff] using
        frequently_lt_of_liminf_lt (isCoboundedUnder_ge_of_le atTop fun _ ↦ le_top) hlt_ereal
    exact hfreq.and_eventually (eventually_lt_norm_of_lt_one hu_liminf (by norm_num))
  obtain ⟨φ, hφ, hφ_prop⟩ := exists_strictMono_forall_of_frequently hfreq_step
  have hφ_bdd (k : ℕ) : ‖u (φ k)‖ ∈ Set.Icc (0 : ℝ) (3 + 2 * r) := by
    refine ⟨norm_nonneg _, ?_⟩
    have htri : ‖u (φ k)‖ ≤ ‖u (φ k) - x‖ + ‖x‖ := by
      simpa only [sub_add_cancel] using norm_add_le (u (φ k) - x) x
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg k)
    linarith [(hφ_prop k).1, div_le_one_of_le₀ hk_ge (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
  obtain ⟨L, -, ψ, hψ, hL_tendsto⟩ := isCompact_Icc.tendsto_subseq hφ_bdd
  let θ : ℕ → ℕ := φ ∘ ψ
  have hθ : StrictMono θ := hφ.comp hψ
  have hL_ge_one : 1 ≤ L := by
    by_contra! hL_lt
    have hev_m := eventually_lt_norm_of_lt_one hu_liminf (show (L + 1) / 2 < 1 by linarith)
    linarith [ge_of_tendsto hL_tendsto ((hθ.tendsto_atTop.eventually hev_m).mono fun _ hk ↦ hk.le)]
  have hL_pos : 0 < L := zero_lt_one.trans_le hL_ge_one
  have hw_pos (k : ℕ) : 0 < ‖u (θ k)‖ :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans (hφ_prop (ψ k)).2
  refine ⟨θ, L, hθ, hL_ge_one, hw_pos, hL_tendsto, ?_⟩
  let v : ℕ → F := fun k ↦ ((‖u (θ k)‖⁻¹ : ℝ) : 𝕜) • u (θ k)
  have hmaj_tendsto :
      Tendsto (fun k ↦ |‖u (θ k)‖⁻¹ - L⁻¹| * ‖u (θ k)‖ + (1 + r) + L⁻¹ / ((ψ k : ℝ) + 1))
        atTop (𝓝 (1 + r)) := by
    have h1 : Tendsto (fun k ↦ |‖u (θ k)‖⁻¹ - L⁻¹| * ‖u (θ k)‖) atTop (𝓝 (|L⁻¹ - L⁻¹| * L)) :=
      (((hL_tendsto.inv₀ hL_pos.ne').sub_const L⁻¹).abs).mul hL_tendsto
    have hnat : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun k ↦ L⁻¹ / ((ψ k : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using
        (hnat.comp hψ.tendsto_atTop).const_mul L⁻¹
    simpa only [sub_self, abs_zero, zero_mul, zero_add, add_zero] using
      (h1.add_const (1 + r)).add h2
  have hv_bound (k : ℕ) :
      ‖v k - x‖ ≤ |‖u (θ k)‖⁻¹ - L⁻¹| * ‖u (θ k)‖ + (1 + r) + L⁻¹ / ((ψ k : ℝ) + 1) := by
    have hdecomp : v k - x =
        ((‖u (θ k)‖⁻¹ - L⁻¹ : ℝ) : 𝕜) • u (θ k) + ((L⁻¹ : ℝ) : 𝕜) • (u (θ k) - x) +
          ((1 - L⁻¹ : ℝ) : 𝕜) • (-x) := by
      simp only [v, RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, one_smul, smul_sub, smul_neg]
      abel
    have hL_inv_le : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL_ge_one
    have h1 : ‖((‖u (θ k)‖⁻¹ - L⁻¹ : ℝ) : 𝕜) • u (θ k)‖ = |‖u (θ k)‖⁻¹ - L⁻¹| * ‖u (θ k)‖ := by
      rw [norm_smul, RCLike.norm_ofReal]
    have h2 : ‖((L⁻¹ : ℝ) : 𝕜) • (u (θ k) - x)‖ ≤ L⁻¹ * (1 + r + 1 / ((ψ k : ℝ) + 1)) := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hL_pos.le)]
      exact mul_le_mul_of_nonneg_left (hφ_prop (ψ k)).1.le (inv_nonneg.2 hL_pos.le)
    have h3 : ‖((1 - L⁻¹ : ℝ) : 𝕜) • (-x)‖ ≤ (1 - L⁻¹) * (1 + r) := by
      rw [norm_smul, norm_neg, RCLike.norm_ofReal, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left hx_le (by linarith)
    rw [hdecomp]
    refine norm_add₃_le.trans ?_
    linarith [show L⁻¹ * (1 + r + 1 / ((ψ k : ℝ) + 1)) + (1 - L⁻¹) * (1 + r) =
      (1 + r) + L⁻¹ / ((ψ k : ℝ) + 1) by ring]
  exact (liminf_le_liminf (Eventually.of_forall hv_bound)
    (isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩)
    hmaj_tendsto.isBoundedUnder_le.isCoboundedUnder_ge).trans_eq hmaj_tendsto.liminf_eq

private lemma zero_lt_sInf_modulus_one_iff {𝕜 F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (IsNull : (ℕ → F) → Prop)
    (hlsc : ∀ {u : ℕ → F} (x : F), IsNull u →
      (‖x‖ : EReal) ≤ liminf (fun n ↦ (‖u n - x‖ : EReal)) atTop)
    (hscale : ∀ {u : ℕ → F} {θ : ℕ → ℕ} {L : ℝ}, StrictMono θ → 0 < L →
      Tendsto (fun k ↦ ‖u (θ k)‖) atTop (𝓝 L) → IsNull u →
      IsNull (fun k ↦ ((‖u (θ k)‖⁻¹ : ℝ) : 𝕜) • u (θ k))) :
    (0 : EReal) <
        sInf {d : EReal | ∃ (u : ℕ → F) (x : F),
          0 ≤ (1 : ℝ) ∧ 1 ≤ ‖x‖ ∧ IsNull u ∧
          (1 : EReal) ≤ liminf (fun n ↦ (‖u n‖ : EReal)) atTop ∧
          d = liminf (fun n ↦ (‖u n - x‖ : EReal)) atTop - 1} ↔
      ∃ K ∈ Set.Ico (0 : ℝ) 1, ∃ δ : ℝ, 0 < δ ∧
        ∀ ⦃u : ℕ → F⦄ ⦃x : F⦄, IsNull u → Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 1) →
          liminf (fun n ↦ ‖u n - x‖) atTop ≤ 1 + δ → ‖x‖ ≤ K := by
  constructor
  · intro hpos
    obtain ⟨a, ha0, ha⟩ := exists_between hpos
    lift a to ℝ using ⟨ha.ne_top, ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) ha0.le⟩
    set r : ℝ := min a (1 / 2)
    have hr_pos : 0 < r := lt_min (EReal.coe_pos.1 ha0) (by norm_num)
    have hr_lt := (EReal.coe_le_coe_iff.2 (min_le_left a (1 / 2))).trans_lt ha
    refine ⟨1 - r / 2, ⟨by linarith [min_le_right a (1 / 2)], by linarith⟩, r / 2, half_pos hr_pos,
      fun u x hu_null hu_norm hlim ↦ ?_⟩
    have hu_ereal : (1 : EReal) ≤ liminf (fun n ↦ (‖u n‖ : EReal)) atTop :=
      ((continuous_coe_real_ereal.tendsto 1).comp hu_norm).liminf_eq.symm.le
    exact norm_le_of_tendsto_norm_one_of_liminf_le (𝕜 := 𝕜) hr_pos (min_le_right _ _) hu_norm hlim
      fun y hy ↦ hr_lt.trans_le (sInf_le ⟨u, y, zero_le_one, hy, hu_null, hu_ereal, rfl⟩)
  · rintro ⟨K, ⟨-, hK1⟩, δ, hδ, hprop⟩
    refine lt_of_lt_of_le (EReal.coe_pos.2 (half_pos hδ)) (le_sInf ?_)
    rintro d ⟨u, x, -, hx1, hu_null, hu_liminf, rfl⟩
    by_contra! hd_lt
    have hA_le := liminf_ereal_le_one_add_of_sub_one_le (fun n ↦ norm_nonneg (u n - x)) hd_lt.le
    have hx_le : ‖x‖ ≤ 1 + δ / 2 := EReal.coe_le_coe_iff.1 ((hlsc x hu_null).trans hA_le)
    obtain ⟨θ, L, hθ, hL1, hw_pos, hL_tendsto, hv_liminf⟩ :=
      exists_strictMono_smul_inv_norm_liminf_le (𝕜 := 𝕜) hx_le hu_liminf hA_le
    let v : ℕ → F := fun k ↦ ((‖u (θ k)‖⁻¹ : ℝ) : 𝕜) • u (θ k)
    have hv_norm : Tendsto (fun k ↦ ‖v k‖) atTop (𝓝 1) := by
      have hv_eq (k : ℕ) : ‖v k‖ = 1 := by
        simp only [v, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 (hw_pos k).le),
          inv_mul_cancel₀ (hw_pos k).ne']
      simpa only [hv_eq] using tendsto_const_nhds
    have hv_null : IsNull v := hscale hθ (zero_lt_one.trans_le hL1) hL_tendsto hu_null
    linarith [hx1, hprop hv_null hv_norm (hv_liminf.trans (by linarith))]

end LiminfHelpers

section OpialModulusAndPropertyK

/-- Exact uniform-margin characterization of `0 < opialModulus 𝕜 E 1` over `RCLike` scalars:
`opialModulus 𝕜 E 1` is strictly positive if and only if there exist `K ∈ [0, 1)` and `δ > 0`
such that every weakly null normalized sequence `(u n)` with `liminf ‖u n - x‖ ≤ 1 + δ`
satisfies `‖x‖ ≤ K`. -/
theorem zero_lt_opialModulus_one_iff {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    (0 : EReal) < opialModulus 𝕜 E 1 ↔
      ∃ K ∈ Set.Ico (0 : ℝ) 1, ∃ δ : ℝ, 0 < δ ∧
        ∀ ⦃u : ℕ → E⦄ ⦃x : E⦄,
          Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E 0)) →
          Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 1) →
          liminf (fun n ↦ ‖u n - x‖) atTop ≤ 1 + δ →
          ‖x‖ ≤ K := by
  rw [opialModulus_def]
  refine zero_lt_sInf_modulus_one_iff (𝕜 := 𝕜) _ (fun {u} x hu_weak ↦ ?_)
    (fun {u θ L} hθ hL hL_tendsto hu_weak ↦ ?_)
  · have hsub : Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n - x)) atTop (𝓝 (toWeakSpace 𝕜 E (-x))) := by
      simpa only [map_sub, map_zero, zero_sub, map_neg] using
        hu_weak.sub (tendsto_const_nhds (x := toWeakSpace 𝕜 E x))
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hu_weak.isBounded_range_of_toWeakSpace
    have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ‖u n - x‖) :=
      isCoboundedUnder_ge_of_le atTop fun n ↦
        (norm_sub_le (u n) x).trans (add_le_add (hC (u n) (mem_range_self n)) le_rfl)
    have hbdd : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ ‖u n - x‖) :=
      isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩
    have hw := NormedSpace.norm_le_liminf_of_tendsto_weak hsub
    rw [norm_neg] at hw
    exact (EReal.coe_le_coe_iff.2 hw).trans_eq (coe_liminf_eq_liminf_coe_real hcobdd hbdd)
  · have hinv : Tendsto (fun k ↦ ((‖u (θ k)‖⁻¹ : ℝ) : 𝕜)) atTop (𝓝 ((L⁻¹ : ℝ) : 𝕜)) :=
      (RCLike.continuous_ofReal.tendsto L⁻¹).comp (hL_tendsto.inv₀ hL.ne')
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro g
    have hg := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1
      (hu_weak.comp hθ.tendsto_atTop) g
    simpa only [map_smul, smul_eq_mul, map_zero, mul_zero] using hinv.mul hg

/-- If Opial's modulus at `1` is strictly positive over `RCLike` scalars, then `E` has
Property($K$). -/
theorem hasPropertyK_of_zero_lt_opialModulus_one {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (h : (0 : EReal) < opialModulus 𝕜 E 1) :
    HasPropertyK 𝕜 E := by
  obtain ⟨K, hK, δ, hδ, hprop⟩ := zero_lt_opialModulus_one_iff.1 h
  exact hasPropertyK_iff.2
    ⟨K, hK, fun u x hu_weak hu_norm hlim ↦ hprop hu_weak hu_norm (by linarith)⟩

end OpialModulusAndPropertyK

section WeakStarOpialModulusAndPropertyKStar

/-- Exact uniform-margin characterization of `0 < weakStarOpialModulus 𝕜 E 1` over `RCLike`
scalars: `weakStarOpialModulus 𝕜 E 1` is strictly positive if and only if there exist
`K ∈ [0, 1)` and `δ > 0` such that every weak-star null normalized sequence `(u n)` in
`StrongDual 𝕜 E` with `liminf ‖u n - x‖ ≤ 1 + δ` satisfies `‖x‖ ≤ K`. -/
theorem zero_lt_weakStarOpialModulus_one_iff {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    (0 : EReal) < weakStarOpialModulus 𝕜 E 1 ↔
      ∃ K ∈ Set.Ico (0 : ℝ) 1, ∃ δ : ℝ, 0 < δ ∧
        ∀ ⦃u : ℕ → StrongDual 𝕜 E⦄ ⦃x : StrongDual 𝕜 E⦄,
          Tendsto (fun n ↦ StrongDual.toWeakDual (u n)) atTop
            (𝓝 (StrongDual.toWeakDual (0 : StrongDual 𝕜 E))) →
          Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 1) →
          liminf (fun n ↦ ‖u n - x‖) atTop ≤ 1 + δ →
          ‖x‖ ≤ K := by
  rw [weakStarOpialModulus_def]
  refine zero_lt_sInf_modulus_one_iff (𝕜 := 𝕜) _ (fun {u} x hu_weak ↦ ?_)
    (fun {u θ L} hθ hL hL_tendsto hu_weak ↦ ?_)
  · have hsub : Tendsto (fun n ↦ StrongDual.toWeakDual (u n - x)) atTop
        (𝓝 (StrongDual.toWeakDual (-x))) := by
      simpa only [map_sub, map_zero, zero_sub, map_neg] using
        hu_weak.sub (tendsto_const_nhds (x := StrongDual.toWeakDual x))
    simpa only [norm_neg] using norm_le_liminf_of_tendsto_weakDual hsub
  · have hinv : Tendsto (fun k ↦ ((‖u (θ k)‖⁻¹ : ℝ) : 𝕜)) atTop (𝓝 ((L⁻¹ : ℝ) : 𝕜)) :=
      (RCLike.continuous_ofReal.tendsto L⁻¹).comp (hL_tendsto.inv₀ hL.ne')
    rw [tendsto_toWeakDual_iff_forall_eval_tendsto]
    intro y
    have hy := tendsto_toWeakDual_iff_forall_eval_tendsto.1 (hu_weak.comp hθ.tendsto_atTop) y
    simpa only [smul_apply, smul_eq_mul, zero_apply, mul_zero] using hinv.mul hy

/-- If the weak-star Opial modulus at `1` is strictly positive over `RCLike` scalars, then `E` has
Property($K^*$). -/
theorem hasPropertyKStar_of_zero_lt_weakStarOpialModulus_one {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (h : (0 : EReal) < weakStarOpialModulus 𝕜 E 1) :
    HasPropertyKStar 𝕜 E := by
  obtain ⟨K, hK, δ, hδ, hprop⟩ := zero_lt_weakStarOpialModulus_one_iff.1 h
  exact hasPropertyKStar_iff_unbounded.2
    ⟨K, hK, fun u x hu_weak hu_norm hlim ↦ hprop hu_weak hu_norm (by linarith)⟩

end WeakStarOpialModulusAndPropertyKStar

section MainTheorem

/-- If `StrongDual 𝕜 E` has the weak-star uniform Kadec–Klee property over `RCLike` scalars, then
its weak-star Opial modulus at `1` is strictly positive: `0 < weakStarOpialModulus 𝕜 E 1`. -/
theorem zero_lt_weakStarOpialModulus_one_of_hasWeakStarUniformKadecKlee {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (hukk : HasWeakStarUniformKadecKlee 𝕜 E) :
    (0 : EReal) < weakStarOpialModulus 𝕜 E 1 := by
  obtain ⟨δ, hδ_pos, hδ⟩ := hasWeakStarUniformKadecKlee_iff.1 hukk (by norm_num : (0 : ℝ) < 1 / 4)
  set ε : ℝ := min (1 / 2) (δ / 2)
  have hε_pos : 0 < ε := lt_min (by norm_num) (half_pos hδ_pos)
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_delta : ε ≤ δ / 2 := min_le_right _ _
  have h1ε_pos : 0 < 1 + ε := by linarith
  by_contra! hle0
  have hlt_ε : weakStarOpialModulus 𝕜 E 1 < ((ε / 2 : ℝ) : EReal) :=
    hle0.trans_lt (EReal.coe_pos.2 (half_pos hε_pos))
  rw [weakStarOpialModulus_def, sInf_lt_iff] at hlt_ε
  obtain ⟨d, ⟨u, x, -, hx1, hu_weak, hu_liminf, rfl⟩, hd_lt⟩ := hlt_ε
  have hfreq_ux : ∃ᶠ n in atTop, ‖u n - x‖ < 1 + ε := by
    have hlt_ereal : liminf (fun n ↦ (‖u n - x‖ : EReal)) atTop < ((1 + ε : ℝ) : EReal) :=
      (liminf_ereal_le_one_add_of_sub_one_le (fun n ↦ norm_nonneg (u n - x)) hd_lt.le).trans_lt
        (EReal.coe_lt_coe_iff.2 (by linarith))
    simpa only [EReal.coe_lt_coe_iff] using
      frequently_lt_of_liminf_lt (isCoboundedUnder_ge_of_le atTop fun _ ↦ le_top) hlt_ereal
  have hev_u : ∀ᶠ n in atTop, (3 / 4 : ℝ) < ‖u n‖ :=
    eventually_lt_norm_of_lt_one hu_liminf (by norm_num)
  obtain ⟨φ, hφ, hφ_prop⟩ :=
    exists_strictMono_forall_of_frequently fun _ ↦ hfreq_ux.and_eventually hev_u
  let w : ℕ → StrongDual 𝕜 E := u ∘ φ
  have hw_weak : Tendsto (fun k ↦ StrongDual.toWeakDual (w k)) atTop
      (𝓝 (StrongDual.toWeakDual (0 : StrongDual 𝕜 E))) :=
    hu_weak.comp hφ.tendsto_atTop
  choose y hy_norm hy_eval using fun k : ℕ ↦
    exists_norm_le_one_lt_apply (f := w k) (c := 3 / 4) (by norm_num) (hφ_prop k).2
  have hstep (N : ℕ) : ∃ m ≥ N, ∀ k < N, ‖w m (y k)‖ < 1 / 8 := by
    have hev_small : ∀ᶠ m in atTop, ∀ k ∈ Finset.range N, ‖w m (y k)‖ < 1 / 8 := by
      rw [eventually_all_finset]
      intro k _
      have hk := (tendsto_toWeakDual_iff_forall_eval_tendsto.1 hw_weak (y k)).norm
      rw [zero_apply, norm_zero] at hk
      exact hk.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
    obtain ⟨m, hm⟩ := ((eventually_ge_atTop N).and hev_small).exists
    exact ⟨m, hm.1, fun k hk ↦ hm.2 k (Finset.mem_range.2 hk)⟩
  let ψ : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ Classical.choose (hstep (prev + 1)))
  have hψ_succ (n : ℕ) :
      ψ n + 1 ≤ ψ (n + 1) ∧ ∀ k < ψ n + 1, ‖w (ψ (n + 1)) (y k)‖ < 1 / 8 :=
    Classical.choose_spec (hstep (ψ n + 1))
  have hψ : StrictMono ψ :=
    strictMono_nat_of_lt_succ fun n ↦ Nat.lt_of_succ_le (hψ_succ n).1
  have hw_pair {i j : ℕ} (hij : i < j) : (5 / 8 : ℝ) ≤ ‖w (ψ i) - w (ψ j)‖ := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hij)
    have hi_lt : ψ i < ψ m + 1 := Nat.lt_succ_of_le (hψ.monotone (Nat.lt_succ_iff.1 hij))
    have hsmall : ‖w (ψ (m + 1)) (y (ψ i))‖ < 1 / 8 := (hψ_succ m).2 (ψ i) hi_lt
    have hlarge : (3 / 4 : ℝ) < ‖w (ψ i) (y (ψ i))‖ := hy_eval (ψ i)
    have hdiff : ‖w (ψ i) (y (ψ i))‖ - ‖w (ψ (m + 1)) (y (ψ i))‖ ≤
        ‖(w (ψ i) - w (ψ (m + 1))) (y (ψ i))‖ := by
      simpa only [sub_apply] using
        norm_sub_norm_le (w (ψ i) (y (ψ i))) (w (ψ (m + 1)) (y (ψ i)))
    have hop : ‖(w (ψ i) - w (ψ (m + 1))) (y (ψ i))‖ ≤ ‖w (ψ i) - w (ψ (m + 1))‖ :=
      ((w (ψ i) - w (ψ (m + 1))).le_opNorm (y (ψ i))).trans
        (mul_le_of_le_one_right (norm_nonneg _) (hy_norm (ψ i)))
    linarith
  let v : ℕ → StrongDual 𝕜 E := fun k ↦ (((1 + ε)⁻¹ : ℝ) : 𝕜) • (w (ψ k) - x)
  let z : StrongDual 𝕜 E := (((1 + ε)⁻¹ : ℝ) : 𝕜) • (-x)
  have hv_ball (k : ℕ) : ‖v k‖ ≤ 1 := by
    dsimp only [v]
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 h1ε_pos.le)]
    exact (mul_le_mul_of_nonneg_left (hφ_prop (ψ k)).1.le (inv_nonneg.2 h1ε_pos.le)).trans_eq
      (inv_mul_cancel₀ h1ε_pos.ne')
  have hv_sep : IsEpsSeparated (1 / 4) v := by
    rw [isEpsSeparated_iff]
    refine lt_of_lt_of_le (by norm_num : (1 / 4 : ℝ) < 5 / 12) (le_seqSep_iff.2 fun i j hij ↦ ?_)
    have hsub : v i - v j = (((1 + ε)⁻¹ : ℝ) : 𝕜) • (w (ψ i) - w (ψ j)) := by
      ext p; simp only [v, smul_apply, sub_apply]; ring
    have hnorm_ge : (5 / 8 : ℝ) ≤ ‖w (ψ i) - w (ψ j)‖ := by
      rcases hij.lt_or_gt with hlt | hgt
      · exact hw_pair hlt
      · rw [norm_sub_rev]; exact hw_pair hgt
    have hinv_ge : (2 / 3 : ℝ) ≤ (1 + ε)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) h1ε_pos]; linarith
    rw [hsub, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 h1ε_pos.le)]
    nlinarith
  have hv_weak : Tendsto (fun k ↦ StrongDual.toWeakDual (v k)) atTop
      (𝓝 (StrongDual.toWeakDual z)) := by
    rw [tendsto_toWeakDual_iff_forall_eval_tendsto]
    intro p
    have hp := tendsto_toWeakDual_iff_forall_eval_tendsto.1
      (hw_weak.comp hψ.tendsto_atTop) p
    have hsub := hp.sub (tendsto_const_nhds (x := x p))
    simpa only [v, z, smul_apply, sub_apply, zero_apply, neg_apply, zero_sub] using
      hsub.const_smul (((1 + ε)⁻¹ : ℝ) : 𝕜)
  have hz_lt : ‖z‖ < 1 - δ := hδ hv_ball hv_sep hv_weak
  rw [show ‖z‖ = (1 + ε)⁻¹ * ‖x‖ by
    simp only [z, norm_smul, norm_neg, RCLike.norm_ofReal,
      abs_of_nonneg (inv_nonneg.2 h1ε_pos.le)]] at hz_lt
  have hx_lt : ‖x‖ < (1 + ε) * (1 - δ) := (inv_mul_lt_iff₀ h1ε_pos).1 hz_lt
  nlinarith

/-- If `StrongDual 𝕜 E` has the weak-star uniform Kadec–Klee property over `RCLike` scalars, then
`StrongDual 𝕜 E` has Property($K^*$). -/
theorem hasPropertyKStar_of_hasWeakStarUniformKadecKlee {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (hukk : HasWeakStarUniformKadecKlee 𝕜 E) :
    HasPropertyKStar 𝕜 E :=
  hasPropertyKStar_of_zero_lt_weakStarOpialModulus_one
    (zero_lt_weakStarOpialModulus_one_of_hasWeakStarUniformKadecKlee hukk)

end MainTheorem

section Witnesses

/-- For a reflexive normed space `E` over `RCLike` scalars, if `StrongDual 𝕜 E` has the uniform
Kadec–Klee property, then `E` satisfies `HasWeakStarUniformKadecKlee 𝕜 E`. -/
theorem hasWeakStarUniformKadecKlee_of_hasUniformKadecKlee_strongDual {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E))
    [NormedSpace.HasUniformKadecKlee 𝕜 (StrongDual 𝕜 E)] :
    HasWeakStarUniformKadecKlee 𝕜 E := by
  refine hasWeakStarUniformKadecKlee_iff.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, h⟩ :=
    NormedSpace.HasUniformKadecKlee.exists_forall_closedBall_norm_lt_one_sub (𝕜 := 𝕜)
      (E := StrongDual 𝕜 E) hε
  refine ⟨δ, hδ, fun u x hu_ball hu_sep hu_weak ↦ h hu_ball hu_sep ?_⟩
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro F
  obtain ⟨y, rfl⟩ := hE F
  exact tendsto_toWeakDual_iff_forall_eval_tendsto.1 hu_weak y

/-- Infinite-dimensional non-vacuity witness: `ℓ²(ℕ; ℝ)` has a weak-star sequentially compact dual
unit ball and satisfies `HasWeakStarUniformKadecKlee ℝ (lp (fun _ : ℕ ↦ ℝ) 2)`. -/
theorem hasWeakStarUniformKadecKlee_lp_two_real :
    IsSeqCompact
      (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) 1) ∧
    HasWeakStarUniformKadecKlee ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  have _ : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
    lp.separableSpace (by norm_num)
  have _ : (2 : ℝ≥0∞).HolderConjugate 2 :=
    ENNReal.holderConjugate_iff.2 ENNReal.inv_two_add_inv_two
  have _ : NormedSpace.HasUniformKadecKlee ℝ (StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) :=
    ((lp.dualEquiv ℝ ℕ 2 2 (by norm_num)).hasUniformKadecKlee_iff).1 inferInstance
  exact ⟨WeakDual.isSeqCompact_closedBall ℝ (lp (fun _ : ℕ ↦ ℝ) 2) 0 1,
    hasWeakStarUniformKadecKlee_of_hasUniformKadecKlee_strongDual
      (lp.surjective_inclusionInDoubleDual (by norm_num) (by norm_num))⟩

/-- Infinite-dimensional non-vacuity witness: `ℓ²(ℕ; ℝ)` satisfies
`0 < weakStarOpialModulus ℝ (lp (fun _ : ℕ ↦ ℝ) 2) 1` and
`HasPropertyKStar ℝ (lp (fun _ : ℕ ↦ ℝ) 2)`. -/
theorem hasPropertyKStar_lp_two_real :
    (0 : EReal) < weakStarOpialModulus ℝ (lp (fun _ : ℕ ↦ ℝ) 2) 1 ∧
      HasPropertyKStar ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  ⟨zero_lt_weakStarOpialModulus_one_of_hasWeakStarUniformKadecKlee
      hasWeakStarUniformKadecKlee_lp_two_real.2,
    hasPropertyKStar_of_hasWeakStarUniformKadecKlee hasWeakStarUniformKadecKlee_lp_two_real.2⟩

end Witnesses

end Papers.arxiv_2005_08493
