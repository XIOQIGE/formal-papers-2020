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

public import Papers.arxiv_2005_08493.Defs

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Equivalence of Property($D$) and the Uniform Opial Condition

This module proves the Dalby–Sims characterization of the uniform Opial condition via the duality
map under standard Lean axioms: a normed space satisfies Property($D$) if and only if it satisfies
the uniform Opial condition (`HasUniformOpialCondition`, equivalently
`NormedSpace.HasUniformOpialLiminf`).

## Main declarations

* `hasUniformOpialLiminf_of_hasPropertyD`: every normed space over `ℝ` or `ℂ` with `HasPropertyD`
  satisfies `NormedSpace.HasUniformOpialLiminf`.
* `hasPropertyD_of_hasUniformOpialLiminf`: every normed space over `ℝ` or `ℂ` with
  `NormedSpace.HasUniformOpialLiminf` satisfies `HasPropertyD`.
* `hasPropertyD_iff_hasUniformOpialLiminf`: equivalence between `HasPropertyD` and
  `NormedSpace.HasUniformOpialLiminf`.
* `hasUniformOpialCondition_of_hasPropertyD`, `hasPropertyD_of_hasUniformOpialCondition`,
  `hasPropertyD_iff_hasUniformOpialCondition`: equivalence between `HasPropertyD` and
  `HasUniformOpialCondition`.

## Source correspondence

- Specification file: `main.tex`.
- Section 3 (`main.tex:136-146`): equivalence between Property($D$) and the uniform Opial
  condition.
-/

public section

namespace Papers.arxiv_2005_08493

open Bornology Filter NormedSpace Set
open scoped Topology

section Helpers

private lemma dualitySet_re_self {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {z : E} {f : StrongDual 𝕜 E} (hf : f ∈ TauCeti.dualitySet 𝕜 z) :
    RCLike.re (f z) = ‖z‖ ^ 2 := by
  obtain ⟨hfz, -⟩ := TauCeti.mem_dualitySet_iff.1 hf
  rw [hfz, ← RCLike.ofReal_pow, RCLike.ofReal_re]

private lemma dualitySet_re_apply_le {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {z w : E} {f : StrongDual 𝕜 E} (hf : f ∈ TauCeti.dualitySet 𝕜 z) :
    RCLike.re (f w) ≤ ‖z‖ * (‖z + w‖ - ‖z‖) := by
  have hfz : RCLike.re (f z) = ‖z‖ ^ 2 := dualitySet_re_self hf
  obtain ⟨-, hfn⟩ := TauCeti.mem_dualitySet_iff.1 hf
  have hre : RCLike.re (f w) = RCLike.re (f (z + w)) - RCLike.re (f z) := by
    rw [← map_sub, ← map_sub, add_sub_cancel_left]
  have hbound : RCLike.re (f (z + w)) ≤ ‖z‖ * ‖z + w‖ :=
    (RCLike.re_le_norm _).trans ((f.le_opNorm (z + w)).trans_eq (by rw [hfn]))
  linarith [show ‖z‖ * (‖z + w‖ - ‖z‖) = ‖z‖ * ‖z + w‖ - ‖z‖ ^ 2 by ring]

private lemma dualitySet_re_apply_ge {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {z x : E} {f : StrongDual 𝕜 E} (hf : f ∈ TauCeti.dualitySet 𝕜 z) :
    ‖z‖ * (‖z‖ - ‖z - x‖) ≤ RCLike.re (f x) := by
  have hfz : RCLike.re (f z) = ‖z‖ ^ 2 := dualitySet_re_self hf
  obtain ⟨-, hfn⟩ := TauCeti.mem_dualitySet_iff.1 hf
  have hre : RCLike.re (f x) = RCLike.re (f z) - RCLike.re (f (z - x)) := by
    rw [← map_sub, ← map_sub, sub_sub_cancel]
  have hbound : RCLike.re (f (z - x)) ≤ ‖z‖ * ‖z - x‖ :=
    (RCLike.re_le_norm _).trans ((f.le_opNorm (z - x)).trans_eq (by rw [hfn]))
  linarith [show ‖z‖ * (‖z‖ - ‖z - x‖) = ‖z‖ ^ 2 - ‖z‖ * ‖z - x‖ by ring]

private lemma alpha_norm_smul_le_of_tendsto {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {α : ℝ → ℝ}
    (hα_prop : ∀ ⦃u : ℕ → E⦄ ⦃x : E⦄ ⦃uStar : ℕ → StrongDual 𝕜 E⦄,
      Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E x)) →
      x ≠ 0 →
      Tendsto (fun n ↦ ‖u n - x‖) atTop (𝓝 1) →
      (∀ n, uStar n ∈ TauCeti.dualitySet 𝕜 (u n)) →
      α ‖x‖ ≤ liminf (fun n ↦ RCLike.re (uStar n x)) atTop)
    {v : ℕ → E} {x : E} {θ S T : ℝ}
    (hv_weak : Tendsto (fun k ↦ toWeakSpace 𝕜 E (v k)) atTop (𝓝 (toWeakSpace 𝕜 E 0)))
    (hv_norm : Tendsto (fun k ↦ ‖v k‖) atTop (𝓝 1)) (hx : x ≠ 0) (hθ : θ ≠ 0)
    (hS : Tendsto (fun k ↦ ‖v k + ((θ : ℝ) : 𝕜) • x‖) atTop (𝓝 S))
    (hT : Tendsto (fun k ↦ ‖v k + ((2 * θ : ℝ) : 𝕜) • x‖) atTop (𝓝 T)) :
    α ‖((θ : ℝ) : 𝕜) • x‖ ≤ S * (T - S) := by
  let w : E := ((θ : ℝ) : 𝕜) • x
  let z : ℕ → E := fun k ↦ v k + w
  have hw_ne : w ≠ 0 := by
    have hpos : 0 < ‖w‖ := by
      dsimp [w]
      rw [norm_smul, RCLike.norm_ofReal]
      exact mul_pos (abs_pos.2 hθ) (norm_pos_iff.2 hx)
    exact norm_pos_iff.1 hpos
  have hz_weak : Tendsto (fun k ↦ toWeakSpace 𝕜 E (z k)) atTop (𝓝 (toWeakSpace 𝕜 E w)) := by
    simpa only [z, map_add, map_zero, zero_add] using
      hv_weak.add (tendsto_const_nhds (x := toWeakSpace 𝕜 E w))
  have hz_sub : Tendsto (fun k ↦ ‖z k - w‖) atTop (𝓝 1) := by
    simpa only [z, add_sub_cancel_right] using hv_norm
  let j : ℕ → StrongDual 𝕜 E := fun k ↦ (TauCeti.dualitySet_nonempty 𝕜 (z k)).choose
  have hj (k : ℕ) : j k ∈ TauCeti.dualitySet 𝕜 (z k) :=
    (TauCeti.dualitySet_nonempty 𝕜 (z k)).choose_spec
  have hα_le : α ‖w‖ ≤ liminf (fun k ↦ RCLike.re (j k w)) atTop :=
    hα_prop hz_weak hw_ne hz_sub hj
  have hzw_eq (k : ℕ) : z k + w = v k + ((2 * θ : ℝ) : 𝕜) • x := by
    dsimp [z, w]
    rw [add_assoc, ← add_smul, ← RCLike.ofReal_add, ← two_mul]
  have hzw_lim : Tendsto (fun k ↦ ‖z k + w‖) atTop (𝓝 T) := by
    simpa only [hzw_eq] using hT
  have hupper_lim :
      Tendsto (fun k ↦ ‖z k‖ * (‖z k + w‖ - ‖z k‖)) atTop (𝓝 (S * (T - S))) :=
    hS.mul (hzw_lim.sub hS)
  obtain ⟨B', hB'⟩ := isBounded_iff_forall_norm_le.1 hz_weak.isBounded_range_of_toWeakSpace
  have hj_bdd : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ RCLike.re (j k w)) := by
    refine isBoundedUnder_of ⟨-(B' * ‖w‖), fun k ↦ ?_⟩
    obtain ⟨-, hfn⟩ := TauCeti.mem_dualitySet_iff.1 (hj k)
    have habs : |RCLike.re (j k w)| ≤ B' * ‖w‖ :=
      (RCLike.abs_re_le_norm _).trans (((j k).le_opNorm w).trans
        (hfn ▸ mul_le_mul_of_nonneg_right (hB' (z k) (mem_range_self k)) (norm_nonneg w)))
    exact neg_le_of_abs_le habs
  have hlim_le : liminf (fun k ↦ RCLike.re (j k w)) atTop ≤ S * (T - S) :=
    (liminf_le_liminf (Eventually.of_forall fun k ↦ dualitySet_re_apply_le (hj k))
      hj_bdd hupper_lim.isCoboundedUnder_ge).trans_eq hupper_lim.liminf_eq
  exact hα_le.trans hlim_le

private lemma one_le_liminf_norm_add_smul_of_hasPropertyD {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (hD : HasPropertyD 𝕜 E) {v : ℕ → E} {x : E}
    (hv_weak : Tendsto (fun k ↦ toWeakSpace 𝕜 E (v k)) atTop (𝓝 (toWeakSpace 𝕜 E 0)))
    (hv_norm : Tendsto (fun k ↦ ‖v k‖) atTop (𝓝 1)) (hx : x ≠ 0) (t : ℝ) :
    1 ≤ liminf (fun k ↦ ‖v k + ((t : ℝ) : 𝕜) • x‖) atTop := by
  obtain ⟨α, -, hα_pos, hα_prop⟩ := hasPropertyD_iff.1 hD
  obtain ⟨C₀, hC₀⟩ := isBounded_iff_forall_norm_le.1 hv_weak.isBounded_range_of_toWeakSpace
  let C : ℝ := max C₀ 0
  have hvn_le (k : ℕ) : ‖v k‖ ≤ C := (hC₀ (v k) (mem_range_self k)).trans (le_max_left _ _)
  have hadd_le (s : ℝ) (k : ℕ) : ‖v k + ((s : ℝ) : 𝕜) • x‖ ≤ C + |s| * ‖x‖ := by
    calc
      ‖v k + ((s : ℝ) : 𝕜) • x‖ ≤ ‖v k‖ + ‖((s : ℝ) : 𝕜) • x‖ := norm_add_le _ _
      _ = ‖v k‖ + |s| * ‖x‖ := by rw [norm_smul, RCLike.norm_ofReal]
      _ ≤ C + |s| * ‖x‖ := add_le_add (hvn_le k) le_rfl
  have hcobdd (s : ℝ) :
      IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖v k + ((s : ℝ) : 𝕜) • x‖) :=
    isCoboundedUnder_ge_of_le atTop (hadd_le s)
  have hbdd (s : ℝ) :
      IsBoundedUnder (· ≥ ·) atTop (fun k ↦ ‖v k + ((s : ℝ) : 𝕜) • x‖) :=
    isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩
  let g : ℝ → ℝ := fun s ↦ liminf (fun k ↦ ‖v k + ((s : ℝ) : 𝕜) • x‖) atTop
  have hg0 : g 0 = 1 := by
    simpa only [g, RCLike.ofReal_zero, zero_smul, add_zero] using hv_norm.liminf_eq
  have hg_lip (s₁ s₂ : ℝ) : g s₁ ≤ g s₂ + |s₁ - s₂| * ‖x‖ := by
    have hpt (k : ℕ) :
        ‖v k + ((s₁ : ℝ) : 𝕜) • x‖ ≤ ‖v k + ((s₂ : ℝ) : 𝕜) • x‖ + |s₁ - s₂| * ‖x‖ := by
      have hdecomp : v k + ((s₁ : ℝ) : 𝕜) • x =
          (v k + ((s₂ : ℝ) : 𝕜) • x) + ((s₁ - s₂ : ℝ) : 𝕜) • x := by
        rw [RCLike.ofReal_sub, sub_smul]
        abel
      rw [hdecomp]
      exact (norm_add_le _ _).trans_eq (by rw [norm_smul, RCLike.norm_ofReal])
    have hcobdd_sum : IsCoboundedUnder (· ≥ ·) atTop
        (fun k ↦ ‖v k + ((s₂ : ℝ) : 𝕜) • x‖ + |s₁ - s₂| * ‖x‖) :=
      isCoboundedUnder_ge_of_le atTop fun k ↦ add_le_add (hadd_le s₂ k) le_rfl
    exact (liminf_le_liminf (Eventually.of_forall hpt) (hbdd s₁) hcobdd_sum).trans_eq
      (liminf_add_const atTop (fun k ↦ ‖v k + ((s₂ : ℝ) : 𝕜) • x‖) (|s₁ - s₂| * ‖x‖)
        (hcobdd s₂) (hbdd s₂))
  have hg_cont : Continuous g := by
    rw [Metric.continuous_iff]
    intro s ε hε
    have hx_pos1 : 0 < ‖x‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg x) zero_lt_one
    refine ⟨ε / (‖x‖ + 1), div_pos hε hx_pos1, fun s' hs' ↦ ?_⟩
    rw [Real.dist_eq] at hs' ⊢
    have habs : |g s' - g s| ≤ |s' - s| * ‖x‖ := abs_sub_le_iff.2
      ⟨by linarith [hg_lip s' s], by rw [abs_sub_comm]; linarith [hg_lip s s']⟩
    have hmul : |s' - s| * ‖x‖ < ε :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)).trans_lt
        ((mul_lt_mul_of_pos_right hs' hx_pos1).trans_eq (div_mul_cancel₀ ε hx_pos1.ne'))
    exact habs.trans_lt hmul
  have hg_coercive (s : ℝ) : |s| * ‖x‖ - 1 ≤ g s := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ k in atTop, ‖v k‖ < 1 + ε :=
      hv_norm.eventually (Iio_mem_nhds (lt_add_of_pos_right 1 hε))
    have hle : |s| * ‖x‖ - 1 - ε ≤ g s := by
      refine le_liminf_of_le (hcobdd s) (hev.mono fun k hk ↦ ?_)
      have htri : |s| * ‖x‖ ≤ ‖v k + ((s : ℝ) : 𝕜) • x‖ + ‖v k‖ := by
        calc
          |s| * ‖x‖ = ‖((s : ℝ) : 𝕜) • x‖ := by rw [norm_smul, RCLike.norm_ofReal]
          _ = ‖(v k + ((s : ℝ) : 𝕜) • x) + (-v k)‖ := by abel_nf
          _ ≤ ‖v k + ((s : ℝ) : 𝕜) • x‖ + ‖v k‖ := by
            simpa only [norm_neg] using norm_add_le (v k + ((s : ℝ) : 𝕜) • x) (-v k)
      linarith
    linarith
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
  let R₀ : ℝ := 2 / ‖x‖
  have h0_mem : (0 : ℝ) ∈ Icc (-R₀) R₀ :=
    ⟨by linarith [div_pos zero_lt_two hx_pos], by linarith [div_pos zero_lt_two hx_pos]⟩
  obtain ⟨t₀, -, ht₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, h0_mem⟩ hg_cont.continuousOn
  have hg_t₀_le_one : g t₀ ≤ 1 := hg0 ▸ ht₀_min h0_mem
  have hg_global_min (s : ℝ) : g t₀ ≤ g s := by
    by_cases hs : s ∈ Icc (-R₀) R₀
    · exact ht₀_min hs
    · have hR₀_lt : R₀ < |s| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hs
        rcases hs with hs | hs
        · exact lt_of_lt_of_le (by linarith) (neg_le_abs s)
        · exact hs.trans_le (le_abs_self s)
      have h2_le : 2 ≤ |s| * ‖x‖ := by
        have hmul := mul_lt_mul_of_pos_right hR₀_lt hx_pos
        dsimp [R₀] at hmul
        rw [div_mul_cancel₀ 2 hx_pos.ne'] at hmul
        exact hmul.le
      linarith [hg_coercive s]
  suffices h1_le_t₀ : 1 ≤ g t₀ from h1_le_t₀.trans (hg_global_min t)
  by_contra! ht₀_lt
  have ht₀_ne : t₀ ≠ 0 := by rintro rfl; exact ht₀_lt.ne hg0
  obtain ⟨σ₁, hσ₁_lim, hσ₁_top⟩ := exists_seq_tendsto_liminf (f := (atTop : Filter ℕ))
    (u := fun k ↦ ‖v k + ((t₀ : ℝ) : 𝕜) • x‖) (hcobdd t₀) (hbdd t₀)
  obtain ⟨S, hS_mem, σ₂, hσ₂_mono, hσ₂_lim⟩ :=
    isCompact_Icc.tendsto_subseq (s := Icc (0 : ℝ) (C + |t₀ / 2| * ‖x‖))
      fun k ↦ ⟨norm_nonneg _, hadd_le (t₀ / 2) (σ₁ k)⟩
  let ψ : ℕ → ℕ := fun k ↦ σ₁ (σ₂ k)
  have hψ_top : Tendsto ψ atTop atTop := hσ₁_top.comp hσ₂_mono.tendsto_atTop
  have hgt₀_le_S : g t₀ ≤ S := by
    have hcomp := hψ_top.liminf_le_liminf_comp
      (u := fun k ↦ ‖v k + ((t₀ / 2 : ℝ) : 𝕜) • x‖)
      (isCoboundedUnder_ge_of_le _ (hadd_le (t₀ / 2))) (hbdd (t₀ / 2))
    exact (hg_global_min (t₀ / 2)).trans (hcomp.trans_eq hσ₂_lim.liminf_eq)
  have h2_div : (2 * (t₀ / 2) : ℝ) = t₀ := by ring
  have hT_lim :
      Tendsto (fun k ↦ ‖v (ψ k) + ((2 * (t₀ / 2) : ℝ) : 𝕜) • x‖) atTop (𝓝 (g t₀)) := by
    rw [h2_div]
    exact hσ₁_lim.comp hσ₂_mono.tendsto_atTop
  have hα_le := alpha_norm_smul_le_of_tendsto hα_prop
    (hv_weak.comp hψ_top) (hv_norm.comp hψ_top) hx (div_ne_zero ht₀_ne two_ne_zero)
    hσ₂_lim hT_lim
  have hw_pos : 0 < ‖((t₀ / 2 : ℝ) : 𝕜) • x‖ := by
    rw [norm_smul, RCLike.norm_ofReal]
    exact mul_pos (abs_pos.2 (div_ne_zero ht₀_ne two_ne_zero)) hx_pos
  have hnonpos : S * (g t₀ - S) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hS_mem.1 (sub_nonpos.2 hgt₀_le_S)
  linarith [hα_pos _ hw_pos]

end Helpers

/-- Every normed space over `ℝ` or `ℂ` satisfying Property($D$) satisfies the liminf uniform Opial
property. -/
theorem hasUniformOpialLiminf_of_hasPropertyD {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (hD : HasPropertyD 𝕜 E) :
    NormedSpace.HasUniformOpialLiminf 𝕜 E := by
  obtain ⟨α, hα_mono, hα_pos, hα_prop⟩ := hasPropertyD_iff.1 hD
  refine NormedSpace.hasUniformOpialLiminf_iff.2 fun c hc ↦ ?_
  have hc4 : 0 < c / 4 := by linarith
  have hαc4 : 0 < α (c / 4) := hα_pos (c / 4) hc4
  let r : ℝ := min (1 / 2) (α (c / 4) / 3)
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hr_half : r ≤ 1 / 2 := min_le_left _ _
  have hr_α : r ≤ α (c / 4) / 3 := min_le_right _ _
  refine ⟨r, hr_pos, fun u y hu_lim hu_weak hy ↦ ?_⟩
  by_contra! hM_lt
  obtain ⟨C₀, hC₀⟩ := isBounded_iff_forall_norm_le.1 hu_weak.isBounded_range_of_toWeakSpace
  let C : ℝ := max C₀ 0
  have hun_le (n : ℕ) : ‖u n‖ ≤ C := (hC₀ (u n) (mem_range_self n)).trans (le_max_left _ _)
  have hun_add_le (n : ℕ) : ‖u n + y‖ ≤ C + ‖y‖ :=
    (norm_add_le (u n) y).trans (add_le_add (hun_le n) le_rfl)
  set M : ℝ := liminf (fun n ↦ ‖u n + y‖) atTop
  obtain ⟨φ, hφ_lim, hφ_top⟩ := exists_seq_tendsto_liminf (f := (atTop : Filter ℕ))
    (u := fun n ↦ ‖u n + y‖) (isCoboundedUnder_ge_of_le atTop hun_add_le)
    (isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩)
  obtain ⟨τ, hτ_lim, hτ_top⟩ := exists_seq_tendsto_liminf (f := (atTop : Filter ℕ))
    (u := fun k ↦ ‖u (φ k)‖) (isCoboundedUnder_ge_of_le atTop fun k ↦ hun_le (φ k))
    (isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩)
  set L : ℝ := liminf (fun k ↦ ‖u (φ k)‖) atTop
  have h1_le_L : 1 ≤ L :=
    hu_lim.trans (hφ_top.liminf_le_liminf_comp (u := fun n ↦ ‖u n‖)
      (isCoboundedUnder_ge_of_le _ hun_le) (isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩))
  have hL_pos : 0 < L := zero_lt_one.trans_le h1_le_L
  let ψ₁ : ℕ → ℕ := fun k ↦ φ (τ k)
  have hψ₁_top : Tendsto ψ₁ atTop atTop := hφ_top.comp hτ_top
  let v : ℕ → E := fun k ↦ ((L⁻¹ : ℝ) : 𝕜) • u (ψ₁ k)
  let x : E := ((L⁻¹ : ℝ) : 𝕜) • y
  have hv_weak : Tendsto (fun k ↦ toWeakSpace 𝕜 E (v k)) atTop (𝓝 (toWeakSpace 𝕜 E 0)) := by
    simpa only [Function.comp_def, v, map_smul, map_zero, smul_zero] using
      (hu_weak.comp hψ₁_top).const_smul ((L⁻¹ : ℝ) : 𝕜)
  have hv_norm : Tendsto (fun k ↦ ‖v k‖) atTop (𝓝 1) := by
    have hmul : Tendsto (fun k ↦ L⁻¹ * ‖u (ψ₁ k)‖) atTop (𝓝 (L⁻¹ * L)) :=
      tendsto_const_nhds.mul hτ_lim
    rw [inv_mul_cancel₀ hL_pos.ne'] at hmul
    refine hmul.congr fun k ↦ ?_
    dsimp [v]
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hL_pos.le)]
  have hvx_norm : Tendsto (fun k ↦ ‖v k + x‖) atTop (𝓝 (L⁻¹ * M)) := by
    have hmul : Tendsto (fun k ↦ L⁻¹ * ‖u (ψ₁ k) + y‖) atTop (𝓝 (L⁻¹ * M)) :=
      tendsto_const_nhds.mul (hφ_lim.comp hτ_top)
    refine hmul.congr fun k ↦ ?_
    dsimp [v, x]
    rw [← smul_add, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hL_pos.le)]
  have hy_pos : 0 < ‖y‖ := hc.trans_le hy
  have hx_norm : ‖x‖ = L⁻¹ * ‖y‖ := by
    dsimp [x]
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hL_pos.le)]
  have hx_ne : x ≠ 0 := norm_pos_iff.1 (hx_norm ▸ mul_pos (inv_pos.2 hL_pos) hy_pos)
  have h1_le_ML : 1 ≤ L⁻¹ * M := by
    have h := one_le_liminf_norm_add_smul_of_hasPropertyD hD hv_weak hv_norm hx_ne 1
    simpa only [RCLike.ofReal_one, one_smul, hvx_norm.liminf_eq] using h
  have hL_le_M : L ≤ M := by
    have hmul := mul_le_mul_of_nonneg_left h1_le_ML hL_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hL_pos.ne', one_mul, mul_one] at hmul
  have hML_lt : L⁻¹ * M < 1 + r := by
    have hlt : M < L * (1 + r) :=
      hM_lt.trans_le ((one_mul (1 + r)).symm.le.trans
        (mul_le_mul_of_nonneg_right h1_le_L (by linarith)))
    have hmul := mul_lt_mul_of_pos_left hlt (inv_pos.2 hL_pos)
    rwa [← mul_assoc, inv_mul_cancel₀ hL_pos.ne', one_mul] at hmul
  have h1_le_half : 1 ≤ liminf (fun k ↦ ‖v k + ((1 / 2 : ℝ) : 𝕜) • x‖) atTop :=
    one_le_liminf_norm_add_smul_of_hasPropertyD hD hv_weak hv_norm hx_ne (1 / 2)
  let B : ℝ := L⁻¹ * C + (1 / 2) * ‖x‖
  have hhalf_le (k : ℕ) : ‖v k + ((1 / 2 : ℝ) : 𝕜) • x‖ ≤ B := by
    have hvk_le : ‖v k‖ ≤ L⁻¹ * C := by
      dsimp [v]
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hL_pos.le)]
      exact mul_le_mul_of_nonneg_left (hun_le (ψ₁ k)) (inv_nonneg.2 hL_pos.le)
    have hwx_eq : ‖((1 / 2 : ℝ) : 𝕜) • x‖ = (1 / 2) * ‖x‖ := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
    exact (norm_add_le _ _).trans (hwx_eq ▸ add_le_add hvk_le le_rfl)
  obtain ⟨S, -, σ, hσ_mono, hσ_lim⟩ :=
    isCompact_Icc.tendsto_subseq (s := Icc (0 : ℝ) B) fun k ↦ ⟨norm_nonneg _, hhalf_le k⟩
  have h1_le_S : 1 ≤ S := by
    have hcomp := hσ_mono.tendsto_atTop.liminf_le_liminf_comp
      (u := fun k ↦ ‖v k + ((1 / 2 : ℝ) : 𝕜) • x‖)
      (isCoboundedUnder_ge_of_le _ hhalf_le)
      (isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩)
    exact h1_le_half.trans (hcomp.trans_eq hσ_lim.liminf_eq)
  have hS_upper : S ≤ (1 + L⁻¹ * M) / 2 := by
    have hconv_pt (k : ℕ) :
        ‖v (σ k) + ((1 / 2 : ℝ) : 𝕜) • x‖ ≤
          (1 / 2) * ‖v (σ k)‖ + (1 / 2) * ‖v (σ k) + x‖ := by
      have hdecomp : v (σ k) + ((1 / 2 : ℝ) : 𝕜) • x =
          ((1 / 2 : ℝ) : 𝕜) • v (σ k) + ((1 / 2 : ℝ) : 𝕜) • (v (σ k) + x) := by
        rw [smul_add, ← add_assoc, ← add_smul, ← RCLike.ofReal_add]
        norm_num
      rw [hdecomp]
      refine (norm_add_le _ _).trans_eq ?_
      simp only [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    have hrhs_lim :
        Tendsto (fun k ↦ (1 / 2) * ‖v (σ k)‖ + (1 / 2) * ‖v (σ k) + x‖) atTop
          (𝓝 ((1 / 2) * 1 + (1 / 2) * (L⁻¹ * M))) :=
      (tendsto_const_nhds.mul (hv_norm.comp hσ_mono.tendsto_atTop)).add
        (tendsto_const_nhds.mul (hvx_norm.comp hσ_mono.tendsto_atTop))
    linarith [le_of_tendsto_of_tendsto hσ_lim hrhs_lim (Eventually.of_forall hconv_pt)]
  have hT_lim :
      Tendsto (fun k ↦ ‖v (σ k) + ((2 * (1 / 2) : ℝ) : 𝕜) • x‖) atTop (𝓝 (L⁻¹ * M)) := by
    have h2 : ((2 * (1 / 2) : ℝ) : 𝕜) = 1 := by norm_num
    simpa only [Function.comp_def, h2, one_smul] using hvx_norm.comp hσ_mono.tendsto_atTop
  have hα_le := alpha_norm_smul_le_of_tendsto hα_prop
    (hv_weak.comp hσ_mono.tendsto_atTop) (hv_norm.comp hσ_mono.tendsto_atTop)
    hx_ne (by norm_num : (1 / 2 : ℝ) ≠ 0) hσ_lim hT_lim
  let w : E := ((1 / 2 : ℝ) : 𝕜) • x
  have hc4_le_w : c / 4 ≤ ‖w‖ := by
    have hw_norm : ‖w‖ = (1 / 2) * ‖x‖ := by
      dsimp [w]
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
    rw [hw_norm, hx_norm]
    have hdiv : c / 4 ≤ ‖y‖ / (2 * L) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith [show (1 / 2) * (L⁻¹ * ‖y‖) = ‖y‖ / (2 * L) by ring]
  have hα_c4_le_w : α (c / 4) ≤ α ‖w‖ := hα_mono hc4 (hc4.trans_le hc4_le_w) hc4_le_w
  have hprod_le : S * (L⁻¹ * M - S) ≤ (1 + r / 2) * r := by nlinarith
  nlinarith

/-- Every normed space over `ℝ` or `ℂ` satisfying the liminf uniform Opial property satisfies
Property($D$). -/
theorem hasPropertyD_of_hasUniformOpialLiminf {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hOp : NormedSpace.HasUniformOpialLiminf 𝕜 E) :
    HasPropertyD 𝕜 E := by
  let S : ℝ → Set ℝ := fun c ↦
    {r : ℝ | 0 ≤ r ∧ r ≤ 1 ∧ ∀ ⦃u : ℕ → E⦄ ⦃y : E⦄,
      1 ≤ liminf (fun n ↦ ‖u n‖) atTop →
      Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E 0)) →
      c ≤ ‖y‖ →
      1 + r ≤ liminf (fun n ↦ ‖u n + y‖) atTop}
  let ψ : ℝ → ℝ := fun c ↦ sSup (S c)
  have hS_bdd (c : ℝ) : BddAbove (S c) := ⟨1, fun _ hr ↦ hr.2.1⟩
  have hS_pos_mem {c : ℝ} (hc : 0 < c) : ∃ r₀ ∈ S c, 0 < r₀ := by
    obtain ⟨r, hr_pos, hr_bound⟩ := hOp.uniform_opial hc
    refine ⟨min r 1, ⟨le_min hr_pos.le zero_le_one, min_le_right _ _, ?_⟩,
      lt_min hr_pos zero_lt_one⟩
    intro u y hu_lim hu_weak hy
    linarith [min_le_left r 1, hr_bound hu_lim hu_weak hy]
  have hS_nonempty {c : ℝ} (hc : 0 < c) : (S c).Nonempty :=
    let ⟨r₀, hr₀, _⟩ := hS_pos_mem hc; ⟨r₀, hr₀⟩
  have hψ_pos {c : ℝ} (hc : 0 < c) : 0 < ψ c :=
    let ⟨r₀, hr₀_mem, hr₀_pos⟩ := hS_pos_mem hc
    hr₀_pos.trans_le (le_csSup (hS_bdd c) hr₀_mem)
  have hψ_mono : MonotoneOn ψ (Ioi 0) := by
    intro c₁ hc₁ c₂ _ hc₁₂
    refine csSup_le_csSup (hS_bdd c₂) (hS_nonempty hc₁) ?_
    rintro r ⟨hr0, hr1, hbound⟩
    exact ⟨hr0, hr1, fun u y hu_lim hu_weak hy ↦ hbound hu_lim hu_weak (hc₁₂.trans hy)⟩
  let α : ℝ → ℝ := fun t ↦ t * ψ t / 2
  refine hasPropertyD_iff.2 ⟨α, ?_, ?_, ?_⟩
  · intro t₁ ht₁ t₂ ht₂ ht₁₂
    have hmul : t₁ * ψ t₁ ≤ t₂ * ψ t₂ :=
      mul_le_mul ht₁₂ (hψ_mono ht₁ ht₂ ht₁₂) (hψ_pos ht₁).le (le_of_lt ht₂)
    dsimp [α]
    linarith
  · intro t ht
    exact div_pos (mul_pos ht (hψ_pos ht)) zero_lt_two
  · intro u x uStar hu_weak hx hu_sub huStar
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
    obtain ⟨r, hr_mem, hr_gt⟩ :=
      exists_lt_of_lt_csSup (hS_nonempty hx_pos) (half_lt_self (hψ_pos hx_pos))
    have hv_weak : Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n - x)) atTop (𝓝 (toWeakSpace 𝕜 E 0)) := by
      simpa only [map_sub, sub_self, map_zero] using
        hu_weak.sub (tendsto_const_nhds (x := toWeakSpace 𝕜 E x))
    have h1r_le : 1 + r ≤ liminf (fun n ↦ ‖u n‖) atTop := by
      simpa only [sub_add_cancel] using hr_mem.2.2 hu_sub.liminf_eq.symm.le hv_weak le_rfl
    have hx_le_lim : ‖x‖ ≤ liminf (fun n ↦ ‖u n‖) atTop :=
      NormedSpace.norm_le_liminf_of_tendsto_weak hu_weak
    obtain ⟨C₀, hC₀⟩ := isBounded_iff_forall_norm_le.1 hu_weak.isBounded_range_of_toWeakSpace
    let B : ℝ := max C₀ 0
    have hun_le (n : ℕ) : ‖u n‖ ≤ B := (hC₀ (u n) (mem_range_self n)).trans (le_max_left _ _)
    let a : ℕ → ℝ := fun n ↦ RCLike.re (uStar n x)
    have ha_abs (n : ℕ) : |a n| ≤ B * ‖x‖ := by
      obtain ⟨-, hfn⟩ := TauCeti.mem_dualitySet_iff.1 (huStar n)
      exact (RCLike.abs_re_le_norm _).trans
        (((uStar n).le_opNorm x).trans
          (hfn ▸ mul_le_mul_of_nonneg_right (hun_le n) (norm_nonneg x)))
    obtain ⟨φ, hφ_lim, hφ_top⟩ := exists_seq_tendsto_liminf (f := (atTop : Filter ℕ)) (u := a)
      (isCoboundedUnder_ge_of_le atTop fun n ↦ (le_abs_self (a n)).trans (ha_abs n))
      (isBoundedUnder_of ⟨-(B * ‖x‖), fun n ↦ neg_le_of_abs_le (ha_abs n)⟩)
    obtain ⟨S, -, σ, hσ_mono, hσ_lim⟩ :=
      isCompact_Icc.tendsto_subseq (s := Icc (0 : ℝ) B)
        fun k ↦ ⟨norm_nonneg _, hun_le (φ k)⟩
    have hlim_le_S : liminf (fun n ↦ ‖u n‖) atTop ≤ S := by
      have hcomp := (hφ_top.comp hσ_mono.tendsto_atTop).liminf_le_liminf_comp
        (u := fun n ↦ ‖u n‖) (isCoboundedUnder_ge_of_le _ hun_le)
        (isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩)
      exact hcomp.trans_eq hσ_lim.liminf_eq
    have hx_le_S : ‖x‖ ≤ S := hx_le_lim.trans hlim_le_S
    have hhalf_le_S : ψ ‖x‖ / 2 ≤ S - 1 := by linarith
    have hlower_lim :
        Tendsto (fun k ↦ ‖u (φ (σ k))‖ * (‖u (φ (σ k))‖ - ‖u (φ (σ k)) - x‖)) atTop
          (𝓝 (S * (S - 1))) :=
      hσ_lim.mul (hσ_lim.sub (hu_sub.comp (hφ_top.comp hσ_mono.tendsto_atTop)))
    have ha_sub_lim : Tendsto (fun k ↦ a (φ (σ k))) atTop (𝓝 (liminf a atTop)) :=
      hφ_lim.comp hσ_mono.tendsto_atTop
    have hS_prod_le : S * (S - 1) ≤ liminf a atTop :=
      le_of_tendsto_of_tendsto hlower_lim ha_sub_lim
        (Eventually.of_forall fun k ↦ dualitySet_re_apply_ge (huStar (φ (σ k))))
    have hα_le_prod : α ‖x‖ ≤ S * (S - 1) := by
      have hmul : ‖x‖ * (ψ ‖x‖ / 2) ≤ S * (S - 1) :=
        mul_le_mul hx_le_S hhalf_le_S (by positivity [hψ_pos hx_pos]) (hx_pos.le.trans hx_le_S)
      linarith [show α ‖x‖ = ‖x‖ * (ψ ‖x‖ / 2) by dsimp [α]; ring]
    exact hα_le_prod.trans hS_prod_le

/-- A normed space over `ℝ` or `ℂ` satisfies Property($D$) if and only if it satisfies the liminf
uniform Opial property. -/
theorem hasPropertyD_iff_hasUniformOpialLiminf {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    HasPropertyD 𝕜 E ↔ NormedSpace.HasUniformOpialLiminf 𝕜 E :=
  ⟨hasUniformOpialLiminf_of_hasPropertyD, hasPropertyD_of_hasUniformOpialLiminf⟩

/-- Every normed space over `ℝ` or `ℂ` satisfying Property($D$) satisfies the uniform Opial
condition. -/
theorem hasUniformOpialCondition_of_hasPropertyD {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (hD : HasPropertyD 𝕜 E) :
    HasUniformOpialCondition 𝕜 E :=
  hasUniformOpialCondition_iff_hasUniformOpialLiminf.2 (hasUniformOpialLiminf_of_hasPropertyD hD)

/-- Every normed space over `ℝ` or `ℂ` satisfying the uniform Opial condition satisfies
Property($D$). -/
theorem hasPropertyD_of_hasUniformOpialCondition {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (hOp : HasUniformOpialCondition 𝕜 E) :
    HasPropertyD 𝕜 E :=
  hasPropertyD_of_hasUniformOpialLiminf (hasUniformOpialCondition_iff_hasUniformOpialLiminf.1 hOp)

/-- A normed space over `ℝ` or `ℂ` satisfies Property($D$) if and only if it satisfies the uniform
Opial condition. -/
theorem hasPropertyD_iff_hasUniformOpialCondition {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    HasPropertyD 𝕜 E ↔ HasUniformOpialCondition 𝕜 E :=
  hasPropertyD_iff_hasUniformOpialLiminf.trans
    hasUniformOpialCondition_iff_hasUniformOpialLiminf.symm

end Papers.arxiv_2005_08493
