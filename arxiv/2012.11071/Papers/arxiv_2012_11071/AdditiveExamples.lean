module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Josef Diblík, Alexandra
   Rodkina, Zdeněk Šmarda, "Stabilization of cycles for difference equations with a noisy PF
   control", arXiv:2012.11071, https://arxiv.org/abs/2012.11071, DOI:
   https://doi.org/10.1016/j.automatica.2020.108862. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11071.AdditiveSmallNoise

/-!
# Proportional Feedback Impulse Cycle Stabilization: Additive Counterexample & Non-Vacuity

This module provides the concrete Beverton–Holt counterexample (`addExampleMap`,
`refute_th_additive_unshifted_lower_bound`) refuting the unshifted lower phase bound in
Theorem `\label{th:additive}` (and Equation `\label{add_2star}`) of E. Braverman, J. Diblík,
A. Rodkina, and Z. Šmarda, *Stabilization of cycles for difference equations with a noisy PF
control* (`arXiv:2012.11071v1`), together with joint non-vacuity witnesses for Theorem
`\label{th:additive}` at both period $k = 1$ (`nonvacuous_addPFOrbit`) and period $k = 2$
## Main declarations

- `addExampleMap`, `isPFSlopeMap_addExampleMap`, `addExampleMap_pos`,
  `addExample_isAddNoiseBound`: Beverton–Holt verification map $f(x) = 5 x / (1 + x)$ on $[0, 1]$.
- `refute_th_additive_unshifted_lower_bound`: compiling counterexample under
  (`uniformSymmMeasure`, `uniformSymmNoise`) showing $\liminf_{m \to \infty} x_{m+1} < f(\hat{x}_1)$
  almost surely when $\ell = \delta_0 = 1 / 8$.
- `nonvacuous_addPFOrbit`, `nonvacuous_addPFOrbit_cycle`: joint intended-domain non-vacuity
  witnesses for repaired Theorem `\label{th:additive}` at periods $k = 1$ and $k = 2$.

## Source correspondence

Corresponds to `PF_impulse_cycle_AUT_for_arxiv.tex`
(`arXiv:2012.11071v1`, Section 4, lines 945–1026).

## Formalization Notes

- **Impulse-step lower endpoint shift in `\label{th:additive}`**: Formalizes the counterexample
  (`refute_th_additive_unshifted_lower_bound`) showing that at period $k = 1$ with
  $\ell = \delta_0$, the lower blurred-cycle endpoint is $\max\{f(\hat{x}_1) - \ell, 0\}$ rather
  than $f(\hat{x}_1)$.
-/

@[expose] public section

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped Topology

namespace Papers.arxiv_2012_11071

section CounterexampleAndNonVacuity

/-- Beverton–Holt map $f(x) = 5 x / (1 + x)$ on $[0, \infty)$ (extended by $0$ on $(-\infty, 0)$),
satisfying both `IsPFSlopeMap` at $b = 1$ and strict positivity on $(0, \infty)$. -/
noncomputable def addExampleMap (x : ℝ) : ℝ :=
  if 0 ≤ x then 5 * x / (1 + x) else 0

/-- Definitional unfolding of `addExampleMap`. -/
theorem addExampleMap_def (x : ℝ) :
    addExampleMap x = if 0 ≤ x then 5 * x / (1 + x) else 0 := by rfl

/-- `addExampleMap` satisfies `IsPFSlopeMap` at threshold $b = 1$. -/
theorem isPFSlopeMap_addExampleMap : IsPFSlopeMap addExampleMap 1 := by
  refine ⟨zero_lt_one, ?_, ?_, by simp [addExampleMap], ?_, ?_,
    by norm_num [addExampleMap], ?_⟩
  · intro x hx
    rw [Set.mem_Ici] at hx ⊢
    simp only [addExampleMap, hx, ↓reduceIte]
    exact div_nonneg (by linarith) (by linarith)
  · have hcont : ContinuousOn (fun x : ℝ ↦ 5 * x / (1 + x)) (Set.Ici 0) :=
      (continuousOn_const.mul continuousOn_id).div
        (continuousOn_const.add continuousOn_id) fun x hx ↦ by linarith [Set.mem_Ici.mp hx]
    exact hcont.congr fun x hx ↦ by simp [addExampleMap, Set.mem_Ici.mp hx]
  · intro x₁ hx₁ x₂ hx₂ hlt
    simp only [addExampleMap, hx₁.1.le, hx₂.1.le, ↓reduceIte]
    rw [div_lt_div_iff₀ (by linarith [hx₁.1]) (by linarith [hx₂.1])]
    nlinarith
  · intro x₁ hx₁ x₂ hx₂ hlt
    dsimp only
    simp only [addExampleMap, hx₁.1.le, hx₂.1.le, ↓reduceIte]
    have h1 : 5 * x₁ / (1 + x₁) / x₁ = 5 / (1 + x₁) := by field_simp [hx₁.1.ne']
    have h2 : 5 * x₂ / (1 + x₂) / x₂ = 5 / (1 + x₂) := by field_simp [hx₂.1.ne']
    rw [h1, h2]
    exact div_lt_div_of_pos_left (by norm_num) (by linarith [hx₁.1]) (by linarith)
  · intro x hx
    have hx_pos : 0 < x := zero_lt_one.trans hx
    simp only [addExampleMap, hx_pos.le, zero_le_one, ↓reduceIte]
    have h1 : 5 * x / (1 + x) / x = 5 / (1 + x) := by field_simp [hx_pos.ne']
    rw [h1, div_lt_iff₀ (by linarith)]
    linarith

/-- `addExampleMap` is strictly positive on $(0, \infty)$. -/
theorem addExampleMap_pos : ∀ x > 0, 0 < addExampleMap x := by
  intro x hx
  simp only [addExampleMap, hx.le, ↓reduceIte]
  exact div_pos (by linarith) (by linarith)

private lemma not_ae_false_uniformSymm_add
    (h : ∀ᵐ _ : UniformSymmSampleSpace ∂uniformSymmMeasure, False) : False := by
  have h0 : uniformSymmMeasure Set.univ = 0 := by simpa using ae_iff.mp h
  exact one_ne_zero (measure_univ.symm.trans h0)

private lemma addExample_controlParam_two : pfControlParam addExampleMap 1 1 2 = 1 / 3 := by
  have hf := isPFSlopeMap_addExampleMap
  have hiter : pfIterInv addExampleMap 1 1 2 = 2 / 3 := by
    have hmem : (2 / 3 : ℝ) ∈ Set.Icc 0 (pfThreshold addExampleMap 1 1) := by
      rw [hf.pfThreshold_one]; norm_num
    have hval : (addExampleMap^[1]) (2 / 3) = 2 := by norm_num [addExampleMap]
    have h := pfIterInv_iterate hf 1 hmem
    rwa [hval] at h
  rw [pfControlParam_def, hiter, pfPsi_of_pos addExampleMap 1 (by norm_num),
    Function.iterate_one, show addExampleMap (2 / 3) = 2 by norm_num [addExampleMap]]
  norm_num

private lemma addExample_isAddNoiseBound : IsAddNoiseBound addExampleMap 1 1 2 (1 / 8) := by
  have hf := isPFSlopeMap_addExampleMap
  have hν := addExample_controlParam_two
  have hb1 : pfThreshold addExampleMap 1 1 = 1 := hf.pfThreshold_one
  refine ⟨by norm_num, lt_min ?_ ?_⟩
  · rw [hb1, hν]
    norm_num [addExampleMap]
  · have hbdd : BddAbove
        ((fun x ↦ (addExampleMap^[1]) (pfControlParam addExampleMap 1 1 2 * x) - x) ''
          Set.Icc 0 2) := by
      refine ⟨10, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      rw [Function.iterate_one, hν]
      simp only [addExampleMap, show 0 ≤ 1 / 3 * x by linarith [hx.1], ↓reduceIte]
      have hdiv : 5 * (1 / 3 * x) / (1 + 1 / 3 * x) ≤ 5 := by
        rw [div_le_iff₀ (by linarith [hx.1])]
        linarith [hx.2]
      linarith [hx.1]
    have h1_mem : (1 : ℝ) ∈ Set.Icc 0 2 := by norm_num
    have hex1 : (addExampleMap^[1]) (pfControlParam addExampleMap 1 1 2 * 1) - 1 = 1 / 4 := by
      rw [Function.iterate_one, hν]
      norm_num [addExampleMap]
    calc
      (1 / 8 : ℝ) < 1 / 4 := by norm_num
      _ = (addExampleMap^[1]) (pfControlParam addExampleMap 1 1 2 * 1) - 1 := hex1.symm
      _ ≤ addMaxExcess addExampleMap 1 (pfControlParam addExampleMap 1 1 2) 2 :=
        le_csSup hbdd ⟨1, h1_mem, rfl⟩

/-- Counterexample refuting the unshifted lower bound $f^j(\hat{x}_1) \le x_{k m + j}$ in
Theorem `\label{th:additive}` (and Equation `\label{add_2star}`): for `addExampleMap`
($f(x) = 5 x / (1 + x)$ on $[0, \infty)$), $b = 1$, $k = 1$, $x^* = 2 \in (0, f(1))$,
$\delta_0 = \ell_0 = 1 / 8$, and $x_0 = 2$ under (`uniformSymmMeasure`, `uniformSymmNoise`),
$\liminf_{m \to \infty} x_{m \cdot 1 + 1}(\omega) < f(\hat{x}_1)$ almost surely. -/
theorem refute_th_additive_unshifted_lower_bound :
    let f := addExampleMap
    let b : ℝ := 1
    let xStar : ℝ := 2
    let δ₀ : ℝ := 1 / 8
    let ℓ₀ : ℝ := 1 / 8
    let ν : ℝ := pfControlParam f b 1 xStar
    IsPFSlopeMap f b ∧
    (∀ x > 0, 0 < f x) ∧
    IsPFDensityNoise uniformSymmMeasure uniformSymmNoise uniformSymmDensity ∧
    xStar ∈ Set.Ioo 0 (f b) ∧
    IsAddNoiseBound f b 1 xStar δ₀ ∧
    0 < ℓ₀ ∧ ℓ₀ ≤ δ₀ ∧
    0 < f (addLowerBound f b 1 xStar δ₀) ∧
    (∀ᵐ ω ∂uniformSymmMeasure,
      Filter.liminf (fun m ↦ addPFOrbit f 1 ν ℓ₀ uniformSymmNoise 2 ω (m * 1 + 1))
        Filter.atTop < f (addLowerBound f b 1 xStar δ₀)) ∧
    (¬ ∃ M : ℕ, ∀ᵐ ω ∂uniformSymmMeasure, ∀ m ≥ M,
      f (addLowerBound f b 1 xStar δ₀) ≤
        addPFOrbit f 1 ν ℓ₀ uniformSymmNoise 2 ω (m * 1 + 1)) := by
  let f := addExampleMap
  let b : ℝ := 1
  let xStar : ℝ := 2
  let δ₀ : ℝ := 1 / 8
  let ℓ₀ : ℝ := 1 / 8
  let ν : ℝ := pfControlParam f b 1 xStar
  have hf := isPFSlopeMap_addExampleMap
  have hν : ν = 1 / 3 := addExample_controlParam_two
  have hδ₀ := addExample_isAddNoiseBound
  have hxStar : xStar ∈ Set.Ioo 0 (f b) := by norm_num [xStar, f, b, addExampleMap]
  set y₁ := addLowerSkeleton f b 1 xStar δ₀
  set y₂ := addUpperSkeleton f b 1 xStar δ₀
  have hy₁_pos : 0 < y₁ := addLowerSkeleton_pos hf le_rfl hxStar hδ₀
  have hy₁_lt : y₁ < 2 := addLowerSkeleton_lt_self hf le_rfl hxStar hδ₀
  have heq_y₁ : addExampleMap (ν * y₁) = y₁ + 1 / 8 := by
    have h := iterate_controlParam_mul_addLowerSkeleton_sub hf le_rfl hxStar hδ₀
    rw [Function.iterate_one] at h
    linarith
  have hy₁_gt_one : 1 < y₁ := by
    have h138_le : (13 / 8 : ℝ) ≤ y₁ := by
      rw [show y₁ = addLowerSkeleton f b 1 xStar δ₀ from rfl, addLowerSkeleton_def]
      refine le_csSup ⟨xStar, fun x hx ↦ hx.1.2⟩ ⟨⟨by norm_num, by norm_num [xStar]⟩, ?_⟩
      simp only [Function.iterate_one, show pfControlParam f b 1 xStar = ν from rfl, hν]
      norm_num [f, addExampleMap, δ₀]
    linarith
  have hy₁_lo_pos : 0 < f (addLowerBound f b 1 xStar δ₀) := by
    change 0 < addExampleMap (ν * y₁)
    linarith
  have hg_lip : ∀ {u v : ℝ}, 1 ≤ u → u ≤ v →
      addExampleMap (ν * v) - addExampleMap (ν * u) ≤ (15 / 16) * (v - u) := by
    intro u v hu huv
    have hu_nn : 0 ≤ ν * u := by rw [hν]; linarith
    have hv_nn : 0 ≤ ν * v := by rw [hν]; linarith
    simp only [addExampleMap, hu_nn, hv_nn, ↓reduceIte]
    rw [hν]
    have hdiff : 5 * (1 / 3 * v) / (1 + 1 / 3 * v) - 5 * (1 / 3 * u) / (1 + 1 / 3 * u) =
        15 * (v - u) / ((3 + v) * (3 + u)) := by
      field_simp [show 1 + 1 / 3 * v ≠ 0 by linarith, show 1 + 1 / 3 * u ≠ 0 by linarith,
        show 3 + v ≠ 0 by linarith, show 3 + u ≠ 0 by linarith]
      ring
    rw [hdiff, show (15 / 16 : ℝ) * (v - u) = 15 * (v - u) / 16 by ring,
      div_le_div_iff₀ (by nlinarith) (by norm_num)]
    nlinarith [sub_nonneg.mpr huv,
      mul_nonneg (sub_nonneg.mpr (hu.trans huv)) (sub_nonneg.mpr hu)]
  have hy₂_lt_three : y₂ < 3 := by
    have htop := addUpperSkeleton_lt_div hf le_rfl hxStar hδ₀
    rw [hf.pfThreshold_one] at htop
    change y₂ < 1 / ν at htop
    rw [hν] at htop
    linarith
  let R : ℕ := Nat.floor ((3 - y₁) / (1 / 1024)) + 1
  have hS_pos : 0 < uniformSymmMeasure {ω | uniformSymmNoise 0 ω ∈ Set.Icc (-1 : ℝ) (-127 / 128)} :=
    isPFDensityNoise_uniformSymm.measure_Icc_pos le_rfl (by norm_num) (by norm_num) 0
  have hae_lt : ∀ᵐ ω ∂uniformSymmMeasure,
      Filter.liminf (fun m ↦ addPFOrbit f 1 ν ℓ₀ uniformSymmNoise 2 ω (m * 1 + 1))
        Filter.atTop < f (addLowerBound f b 1 xStar δ₀) := by
    filter_upwards [isPFDensityNoise_uniformSymm.ae_forall_mem_Icc,
      isPFDensityNoise_uniformSymm.ae_exists_addPFSkeleton_mem_Icc hf le_rfl hxStar hδ₀
        (by norm_num) le_rfl (z₀ := (2 : ℝ)) (by norm_num) (show (0 : ℝ) < 3 - y₂ by linarith),
      ae_forall_exists_ge_shiftBlock_mem isPFDensityNoise_uniformSymm.iIndepFun
        isPFDensityNoise_uniformSymm.measurable isPFDensityNoise_uniformSymm.identDistrib
        0 (R + 1) measurableSet_Icc hS_pos] with ω hω ⟨M₀, hM₀⟩ hinf
    have step_down : ∀ {z c : ℝ}, 1 ≤ z → c ∈ Set.Icc (-1 : ℝ) (-127 / 128) →
        max (addExampleMap (ν * z) + ℓ₀ * c) 0 ≤
          max (y₁ + δ₀ + (15 / 16) * (max z y₁ - y₁) + (-δ₀ + 1 / 1024)) 0 := by
      intro z c hz hc
      have hlc : ℓ₀ * c ≤ -δ₀ + 1 / 1024 := by
        dsimp only [ℓ₀, δ₀]
        linarith [hc.2]
      have hfz : addExampleMap (ν * z) ≤ y₁ + δ₀ + (15 / 16) * (max z y₁ - y₁) := by
        dsimp only [δ₀]
        rcases le_or_gt y₁ z with hy₁z | hzy₁
        · rw [max_eq_left hy₁z]
          linarith [hg_lip hy₁_gt_one.le hy₁z]
        · rw [max_eq_right hzy₁.le, sub_self, mul_zero, add_zero]
          have hmono : addExampleMap (ν * z) ≤ addExampleMap (ν * y₁) :=
            hf.strictMonoOn_Icc.monotoneOn
              ⟨by rw [hν]; positivity, by rw [hν]; linarith⟩
              ⟨by rw [hν]; positivity, by rw [hν]; linarith⟩
              (mul_le_mul_of_nonneg_left hzy₁.le (by rw [hν]; positivity))
          linarith
      exact max_le_max_right 0 (by linarith)
    have hinf_sub : ∀ N : ℕ, ∃ m ≥ N,
        addPFOrbit f 1 ν ℓ₀ uniformSymmNoise 2 ω (m * 1 + 1) ≤ y₁ + 31 / 1024 := by
      intro N
      obtain ⟨q, hq, hblock⟩ := hinf (max M₀ N)
      let idx0 := 0 + q * (R + 1)
      have hidx0_ge : M₀ ≤ idx0 := (le_max_left M₀ N).trans (by dsimp only [idx0]; nlinarith)
      have hidx0_N : N ≤ idx0 := (le_max_right M₀ N).trans (by dsimp only [idx0]; nlinarith)
      have hzm_Icc := hM₀ idx0 hidx0_ge
      have hprog : ∀ d ≤ R,
          addPFSkeleton f 1 ν ℓ₀ (fun n ↦ uniformSymmNoise (n + 1) ω) 2 (idx0 + d) ≤ y₁ + 1 / 32 ∨
            addPFSkeleton f 1 ν ℓ₀ (fun n ↦ uniformSymmNoise (n + 1) ω) 2 (idx0 + d) +
              (1 / 1024 : ℝ) * (d : ℝ) ≤ 3 := by
        intro d hd
        induction d with
        | zero =>
          right
          simp only [Nat.cast_zero, mul_zero, add_zero]
          linarith [hzm_Icc.2]
        | succ d ihd =>
          have hd_lt : d < R := Nat.lt_of_succ_le hd
          have hstay_d := hM₀ (idx0 + d) (hidx0_ge.trans (Nat.le_add_right idx0 d))
          have hchi_d : uniformSymmNoise (idx0 + d + 1) ω ∈ Set.Icc (-1 : ℝ) (-127 / 128) := by
            simpa [idx0, Nat.add_assoc] using hblock ⟨d, Nat.lt_succ_of_lt hd_lt⟩
          rw [← Nat.add_assoc, addPFSkeleton_succ]
          rcases ihd hd_lt.le with hsmall | hdec
          · left
            have hsd := step_down (hy₁_gt_one.le.trans hstay_d.1) hchi_d
            have hmax_z : max (addPFSkeleton f 1 ν ℓ₀ (fun n ↦ uniformSymmNoise (n + 1) ω)
                2 (idx0 + d)) y₁ ≤ y₁ + 1 / 32 := max_le hsmall (by linarith)
            refine hsd.trans (max_le ?_ (by linarith [hy₁_pos]))
            linarith [hstay_d.1]
          · by_cases hcur :
                addPFSkeleton f 1 ν ℓ₀ (fun n ↦ uniformSymmNoise (n + 1) ω) 2 (idx0 + d) ≤
                  y₁ + 1 / 32
            · left
              have hsd := step_down (hy₁_gt_one.le.trans hstay_d.1) hchi_d
              have hmax_z : max (addPFSkeleton f 1 ν ℓ₀ (fun n ↦ uniformSymmNoise (n + 1) ω)
                  2 (idx0 + d)) y₁ ≤ y₁ + 1 / 32 := max_le hcur (by linarith)
              refine hsd.trans (max_le ?_ (by linarith [hy₁_pos]))
              linarith [hstay_d.1]
            · push Not at hcur
              right
              have hsd := step_down (hy₁_gt_one.le.trans hstay_d.1) hchi_d
              have hmax_z : max (addPFSkeleton f 1 ν ℓ₀ (fun n ↦ uniformSymmNoise (n + 1) ω)
                  2 (idx0 + d)) y₁ =
                  addPFSkeleton f 1 ν ℓ₀ (fun n ↦ uniformSymmNoise (n + 1) ω) 2 (idx0 + d) :=
                max_eq_left (by linarith)
              rw [hmax_z] at hsd
              have hstep_le : max ((f^[1]) (ν * addPFSkeleton f 1 ν ℓ₀
                  (fun n ↦ uniformSymmNoise (n + 1) ω) 2 (idx0 + d)) +
                  ℓ₀ * uniformSymmNoise (idx0 + d + 1) ω) 0 ≤
                  addPFSkeleton f 1 ν ℓ₀ (fun n ↦ uniformSymmNoise (n + 1) ω) 2 (idx0 + d) -
                    1 / 1024 := by
                rw [Function.iterate_one]
                refine hsd.trans (max_le ?_ (by linarith))
                linarith
              rw [Nat.cast_add, Nat.cast_one]
              linarith
      have hR_le : addPFSkeleton f 1 ν ℓ₀ (fun n ↦ uniformSymmNoise (n + 1) ω) 2 (idx0 + R) ≤
          y₁ + 1 / 32 := by
        refine (hprog R le_rfl).elim id fun hcontra ↦ False.elim ?_
        have hR_gt : (3 - y₁) / (1 / 1024) < (R : ℝ) :=
          (Nat.lt_floor_add_one _).trans_eq (by dsimp only [R]; rw [Nat.cast_add, Nat.cast_one])
        rw [div_lt_iff₀ (by norm_num)] at hR_gt
        have hstay_R := hM₀ (idx0 + R) (hidx0_ge.trans (Nat.le_add_right idx0 R))
        linarith [hstay_R.1]
      refine ⟨idx0 + R, hidx0_N.trans (Nat.le_add_right idx0 R), ?_⟩
      have hchi_R : uniformSymmNoise ((idx0 + R) * 1 + 1) ω ∈ Set.Icc (-1 : ℝ) (-127 / 128) := by
        simpa [idx0, Nat.add_assoc] using hblock ⟨R, Nat.lt_succ_self R⟩
      have hstay_R := hM₀ (idx0 + R) (hidx0_ge.trans (Nat.le_add_right idx0 R))
      rw [addPFOrbit_mul_add le_rfl le_rfl, addPFOrbit_mul_eq_addPFSkeleton]
      simp only [Nat.sub_self, Function.iterate_zero_apply, Nat.mul_one]
      rw [Nat.mul_one] at hchi_R
      have hsd := step_down (hy₁_gt_one.le.trans hstay_R.1) hchi_R
      have hmax_z : max (addPFSkeleton f 1 ν ℓ₀ (fun n ↦ uniformSymmNoise (n + 1) ω)
          2 (idx0 + R)) y₁ ≤ y₁ + 1 / 32 := max_le hR_le (by linarith)
      have hmax_le : max (y₁ + δ₀ + 15 / 16 * (max (addPFSkeleton f 1 ν ℓ₀
          (fun n ↦ uniformSymmNoise (n + 1) ω) 2 (idx0 + R)) y₁ - y₁) + (-δ₀ + 1 / 1024)) 0 ≤
          y₁ + 31 / 1024 :=
        max_le (by linarith) (by linarith [hy₁_pos])
      exact hsd.trans hmax_le
    have hbdd_ge : Filter.IsBoundedUnder (· ≥ ·) atTop
        (fun m ↦ addPFOrbit f 1 ν ℓ₀ uniformSymmNoise 2 ω (m * 1 + 1)) :=
      isBoundedUnder_of_eventually_ge (eventually_atTop.mpr ⟨0, fun m _ ↦
        hf.addPFOrbit_nonneg 1 ν ℓ₀ uniformSymmNoise (by norm_num) ω (m * 1 + 1)⟩)
    have hliminf_le : Filter.liminf
        (fun m ↦ addPFOrbit f 1 ν ℓ₀ uniformSymmNoise 2 ω (m * 1 + 1)) atTop ≤ y₁ + 31 / 1024 :=
      liminf_le_of_frequently_le (frequently_atTop.mpr hinf_sub) hbdd_ge
    change Filter.liminf (fun m ↦ addPFOrbit f 1 ν ℓ₀ uniformSymmNoise 2 ω (m * 1 + 1))
      atTop < addExampleMap (ν * y₁)
    linarith
  refine ⟨hf, addExampleMap_pos, isPFDensityNoise_uniformSymm, hxStar, hδ₀,
    by norm_num [ℓ₀], by norm_num [ℓ₀, δ₀], hy₁_lo_pos, hae_lt, ?_⟩
  rintro ⟨M, hM⟩
  refine not_ae_false_uniformSymm_add ?_
  filter_upwards [hae_lt, hM,
    isPFDensityNoise_uniformSymm.ae_liminf_limsup_addPFOrbit_blurred_cycle hf le_rfl hxStar hδ₀
      (by norm_num) (x₀ := (2 : ℝ)) (by norm_num)
      (isAddNoisePropagation_one hf hxStar (by norm_num) le_rfl)] with ω hlt hge hlim
  have hbdd_le := (hlim 1 le_rfl le_rfl).2.1
  have hle := le_liminf_of_le hbdd_le.isCobounded_ge (eventually_atTop.mpr ⟨M, hge⟩)
  linarith

/-- Joint non-vacuity witness instantiating
`IsPFDensityNoise.ae_liminf_limsup_addPFOrbit_blurred_cycle` at period $k = 1$ on `addExampleMap`
with $b = 1$, target $x^* = 2 \in (0, f(1))$, admissible noise bound $\delta_0 = 1 / 8$,
perturbation amplitude $\ell = 1 / 8$, initial condition $x_0 = 2 > 0$, and
(`uniformSymmMeasure`, `uniformSymmNoise`). -/
theorem nonvacuous_addPFOrbit :
    let f := addExampleMap
    let b : ℝ := 1
    let xStar : ℝ := 2
    let δ₀ : ℝ := 1 / 8
    let ℓ : ℝ := 1 / 8
    IsPFSlopeMap f b ∧
    (∀ x > 0, 0 < f x) ∧
    IsPFDensityNoise uniformSymmMeasure uniformSymmNoise uniformSymmDensity ∧
    xStar ∈ Set.Ioo 0 (f b) ∧
    IsAddNoiseBound f b 1 xStar δ₀ ∧
    0 < ℓ ∧ ℓ ≤ δ₀ ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ 1 →
      (f^[j - 1]) (max (f (addLowerBound f b 1 xStar δ₀) - ℓ) 0) <
        (f^[j]) (pfControlParam f b 1 xStar * xStar) ∧
      (f^[j]) (pfControlParam f b 1 xStar * xStar) <
        (f^[j - 1]) (f (addUpperBound f b 1 xStar δ₀) + ℓ)) ∧
    (∀ᵐ ω ∂uniformSymmMeasure, ∀ j : ℕ, 1 ≤ j → j ≤ 1 →
      Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
        (fun m ↦ addPFOrbit f 1 (pfControlParam f b 1 xStar) ℓ uniformSymmNoise 2 ω (m * 1 + j)) ∧
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun m ↦ addPFOrbit f 1 (pfControlParam f b 1 xStar) ℓ uniformSymmNoise 2 ω (m * 1 + j)) ∧
      (f^[j - 1]) (max (f (addLowerBound f b 1 xStar δ₀) - ℓ) 0) ≤
        Filter.liminf
          (fun m ↦ addPFOrbit f 1 (pfControlParam f b 1 xStar) ℓ uniformSymmNoise 2 ω (m * 1 + j))
          Filter.atTop ∧
      Filter.limsup
          (fun m ↦ addPFOrbit f 1 (pfControlParam f b 1 xStar) ℓ uniformSymmNoise 2 ω (m * 1 + j))
          Filter.atTop ≤
        (f^[j - 1]) (f (addUpperBound f b 1 xStar δ₀) + ℓ)) := by
  let f := addExampleMap
  let b : ℝ := 1
  let xStar : ℝ := 2
  let δ₀ : ℝ := 1 / 8
  let ℓ : ℝ := 1 / 8
  have hf := isPFSlopeMap_addExampleMap
  have hδ₀ := addExample_isAddNoiseBound
  have hxStar : xStar ∈ Set.Ioo 0 (f b) := by norm_num [xStar, f, b, addExampleMap]
  refine ⟨hf, addExampleMap_pos, isPFDensityNoise_uniformSymm, hxStar, hδ₀,
    by norm_num [ℓ], by norm_num [ℓ, δ₀], ?_,
    isPFDensityNoise_uniformSymm.ae_liminf_limsup_addPFOrbit_blurred_cycle hf le_rfl hxStar hδ₀
      (by norm_num [ℓ]) (by norm_num)
      (isAddNoisePropagation_one hf hxStar (by norm_num [ℓ]) (by norm_num [ℓ, δ₀]))⟩
  intro j hj₁ hj₂
  have hj_eq : j = 1 := by omega
  subst hj_eq
  simp only [Nat.sub_self, Function.iterate_zero_apply, Function.iterate_one]
  have hx_lo_pos : 0 < addLowerBound f b 1 xStar δ₀ := addLowerBound_pos hf le_rfl hxStar hδ₀
  have hx_lo_lt : addLowerBound f b 1 xStar δ₀ < pfControlParam f b 1 xStar * xStar :=
    addLowerBound_lt_controlParam_mul hf le_rfl hxStar hδ₀
  have hx_hi_gt : pfControlParam f b 1 xStar * xStar < addUpperBound f b 1 xStar δ₀ :=
    controlParam_mul_lt_addUpperBound hf le_rfl hxStar hδ₀
  have hx_hi_lt : addUpperBound f b 1 xStar δ₀ < b := by
    have h := addUpperBound_lt_pfThreshold hf le_rfl hxStar hδ₀
    rwa [hf.pfThreshold_one] at h
  have hf_lo_lt : f (addLowerBound f b 1 xStar δ₀) < f (pfControlParam f b 1 xStar * xStar) :=
    hf.strictMonoOn_Icc ⟨hx_lo_pos.le, (hx_lo_lt.trans (hx_hi_gt.trans hx_hi_lt)).le⟩
      ⟨(hx_lo_pos.trans hx_lo_lt).le, (hx_hi_gt.trans hx_hi_lt).le⟩ hx_lo_lt
  have hf_hi_gt : f (pfControlParam f b 1 xStar * xStar) < f (addUpperBound f b 1 xStar δ₀) :=
    hf.strictMonoOn_Icc ⟨(hx_lo_pos.trans hx_lo_lt).le, (hx_hi_gt.trans hx_hi_lt).le⟩
      ⟨(hx_lo_pos.trans (hx_lo_lt.trans hx_hi_gt)).le, hx_hi_lt.le⟩ hx_hi_gt
  have hf_mid_pos : 0 < f (pfControlParam f b 1 xStar * xStar) :=
    hf.pos_of_mem_Ioc ⟨hx_lo_pos.trans hx_lo_lt, (hx_hi_gt.trans hx_hi_lt).le⟩
  refine ⟨max_lt (by linarith [show (0 : ℝ) < ℓ by norm_num [ℓ]]) hf_mid_pos,
    by linarith [show (0 : ℝ) < ℓ by norm_num [ℓ]]⟩

/-- Multi-period ($k = 2$) joint non-vacuity witness instantiating
`IsPFDensityNoise.ae_liminf_limsup_addPFOrbit_blurred_cycle` on `addExampleMap` with $b = 1$,
period $k = 2$, target $x^* = 2 \in (0, f(1))$, initial state $x_0 = 2 > 0$, and
(`uniformSymmMeasure`, `uniformSymmNoise`). -/
theorem nonvacuous_addPFOrbit_cycle :
    let f := addExampleMap
    let b : ℝ := 1
    let xStar : ℝ := 2
    ∃ δ₀ ℓ : ℝ,
      IsPFSlopeMap f b ∧
      (∀ x > 0, 0 < f x) ∧
      IsPFDensityNoise uniformSymmMeasure uniformSymmNoise uniformSymmDensity ∧
      xStar ∈ Set.Ioo 0 (f b) ∧
      IsAddNoiseBound f b 2 xStar δ₀ ∧
      0 < ℓ ∧ ℓ ≤ δ₀ ∧
      IsAddNoisePropagation f b 2 xStar δ₀ 2 ℓ ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 2 →
        (f^[j - 1]) (max (f (addLowerBound f b 2 xStar δ₀) - ℓ) 0) <
          (f^[j]) (pfControlParam f b 2 xStar * xStar) ∧
        (f^[j]) (pfControlParam f b 2 xStar * xStar) <
          (f^[j - 1]) (f (addUpperBound f b 2 xStar δ₀) + ℓ)) ∧
      (∀ᵐ ω ∂uniformSymmMeasure, ∀ j : ℕ, 1 ≤ j → j ≤ 2 →
        Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
          (fun m ↦ addPFOrbit f 2 (pfControlParam f b 2 xStar) ℓ uniformSymmNoise 2 ω (m * 2 + j)) ∧
        Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
          (fun m ↦ addPFOrbit f 2 (pfControlParam f b 2 xStar) ℓ uniformSymmNoise 2 ω (m * 2 + j)) ∧
        (f^[j - 1]) (max (f (addLowerBound f b 2 xStar δ₀) - ℓ) 0) ≤
          Filter.liminf
            (fun m ↦ addPFOrbit f 2 (pfControlParam f b 2 xStar) ℓ uniformSymmNoise 2 ω (m * 2 + j))
            Filter.atTop ∧
        Filter.limsup
            (fun m ↦ addPFOrbit f 2 (pfControlParam f b 2 xStar) ℓ uniformSymmNoise 2 ω (m * 2 + j))
            Filter.atTop ≤
          (f^[j - 1]) (f (addUpperBound f b 2 xStar δ₀) + ℓ)) := by
  let f := addExampleMap
  let b : ℝ := 1
  let xStar : ℝ := 2
  have hf := isPFSlopeMap_addExampleMap
  have hxStar : xStar ∈ Set.Ioo 0 (f b) := by norm_num [xStar, f, b, addExampleMap]
  obtain ⟨δ₀, hδ₀⟩ := exists_isAddNoiseBound hf (by decide : 1 ≤ 2) hxStar
  obtain ⟨ℓMax, hℓMax_pos, hℓMax⟩ :=
    exists_isAddNoisePropagation hf (by decide : 1 ≤ 2) hxStar hδ₀ (by norm_num : (0 : ℝ) < 2)
  let ℓ := min (δ₀ / 2) (ℓMax / 2)
  have hℓ_pos : 0 < ℓ := lt_min (half_pos hδ₀.pos) (half_pos hℓMax_pos)
  have hℓ_le_δ₀ : ℓ ≤ δ₀ := (min_le_left _ _).trans (half_le_self hδ₀.pos.le)
  have hℓ_le_max : ℓ ≤ ℓMax := (min_le_right _ _).trans (half_le_self hℓMax_pos.le)
  have hprop := hℓMax ℓ hℓ_pos.le hℓ_le_max
  refine ⟨δ₀, ℓ, hf, addExampleMap_pos, isPFDensityNoise_uniformSymm, hxStar, hδ₀,
    hℓ_pos, hℓ_le_δ₀, hprop, ?_,
    isPFDensityNoise_uniformSymm.ae_liminf_limsup_addPFOrbit_blurred_cycle hf (by decide : 1 ≤ 2)
      hxStar hδ₀ hℓ_pos (by norm_num : (0 : ℝ) < 2) hprop⟩
  have hx_lo_pos : 0 < addLowerBound f b 2 xStar δ₀ := addLowerBound_pos hf (by decide) hxStar hδ₀
  have hx_lo_lt : addLowerBound f b 2 xStar δ₀ < pfControlParam f b 2 xStar * xStar :=
    addLowerBound_lt_controlParam_mul hf (by decide) hxStar hδ₀
  have hx_hi_gt : pfControlParam f b 2 xStar * xStar < addUpperBound f b 2 xStar δ₀ :=
    controlParam_mul_lt_addUpperBound hf (by decide) hxStar hδ₀
  have hx_hi_lt_B : addUpperBound f b 2 xStar δ₀ < pfThreshold f b 2 :=
    addUpperBound_lt_pfThreshold hf (by decide) hxStar hδ₀
  have hx_hi_lt_b : addUpperBound f b 2 xStar δ₀ < b :=
    hx_hi_lt_B.trans_le (hf.pfThreshold_le_self (by decide))
  have hf_lo_lt : f (addLowerBound f b 2 xStar δ₀) < f (pfControlParam f b 2 xStar * xStar) :=
    hf.strictMonoOn_Icc ⟨hx_lo_pos.le, (hx_lo_lt.trans (hx_hi_gt.trans hx_hi_lt_b)).le⟩
      ⟨(hx_lo_pos.trans hx_lo_lt).le, (hx_hi_gt.trans hx_hi_lt_b).le⟩ hx_lo_lt
  have hf_hi_gt : f (pfControlParam f b 2 xStar * xStar) < f (addUpperBound f b 2 xStar δ₀) :=
    hf.strictMonoOn_Icc ⟨(hx_lo_pos.trans hx_lo_lt).le, (hx_hi_gt.trans hx_hi_lt_b).le⟩
      ⟨(hx_lo_pos.trans (hx_lo_lt.trans hx_hi_gt)).le, hx_hi_lt_b.le⟩ hx_hi_gt
  have hf_mid_pos : 0 < f (pfControlParam f b 2 xStar * xStar) :=
    hf.pos_of_mem_Ioc ⟨hx_lo_pos.trans hx_lo_lt, (hx_hi_gt.trans hx_hi_lt_b).le⟩
  have h1_lo : max (f (addLowerBound f b 2 xStar δ₀) - ℓ) 0 <
      f (pfControlParam f b 2 xStar * xStar) :=
    max_lt (by linarith) hf_mid_pos
  have h1_hi : f (pfControlParam f b 2 xStar * xStar) < f (addUpperBound f b 2 xStar δ₀) + ℓ := by
    linarith
  have htop_b : f (addUpperBound f b 2 xStar δ₀) + ℓ ≤ b := by
    have h1 := hprop.2 le_rfl
    have h2 : pfThreshold f b 1 = b := hf.pfThreshold_one
    linarith
  intro j hj₁ hj₂
  interval_cases j
  · simp only [Nat.sub_self, Function.iterate_zero_apply, Function.iterate_one]
    exact ⟨h1_lo, h1_hi⟩
  · simp only [show 2 - 1 = 1 by decide, Function.iterate_succ_apply']
    refine ⟨hf.strictMonoOn_Icc ⟨le_max_right _ _, (h1_lo.trans (h1_hi.trans_le htop_b)).le⟩
      ⟨hf_mid_pos.le, (h1_hi.trans_le htop_b).le⟩ h1_lo,
      hf.strictMonoOn_Icc ⟨hf_mid_pos.le, (h1_hi.trans_le htop_b).le⟩
        ⟨hf_mid_pos.le.trans h1_hi.le, htop_b⟩ h1_hi⟩

end CounterexampleAndNonVacuity

end Papers.arxiv_2012_11071
