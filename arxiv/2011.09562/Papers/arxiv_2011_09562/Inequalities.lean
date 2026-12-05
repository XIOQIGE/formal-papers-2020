module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Dahan Kassim, Nasser Eddine Tatar,
   "Convergence of solutions of fractional differential equations to power-type functions",
   arXiv:2011.09562, https://arxiv.org/abs/2011.09562. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HilferFractional.CaputoAsymptotics

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Function Classes and Nonlinear Integral Inequalities (`arXiv:2011.09562v1`, Section 3)

Formalizes the function spaces and nonlinear integral inequalities of Section 3 of
Kassim–Tatar (`arXiv:2011.09562v1`) under standard Lean axioms:

1. **Function classes $H_k$, $M$, and $\Phi$**:
   - `InClassHk`: positive functions $h \in L^1((0, \infty))$ with $s \mapsto s^k h(s)$ integrable
     on $(1, \infty)$ for $k > -1$, with positive and negative witnesses.
   - `InClassM`: Carathéodory nonnegative functions
     $F : (0, \infty) \times [0, \infty) \to [0, \infty)$ satisfying
     $0 \le F(\tau, s) - F(\tau, r) \le H(\tau)(s - r)$ for some continuous weight $H$ on
     $[0, \infty)$, together with `InClassM.lipWeight`, monotonicity, interval integrability of
     compositions $s \mapsto F(s, u(s))$, and witnesses.
   - `InClassPhi`: continuous, nondecreasing, positive functions $\varphi$ on $[0, \infty)$
     satisfying $v^{-1} \varphi(w) \le \varphi(w / v)$ for $w > 0$ and $v \ge 1$, together with
     sublinear growth, divergence and global surjectivity of `ODE.bihariPrimitive φ ξ₀`, and
     power-type witnesses.
2. **Bihari-type power-weight growth inequality**: `bihari_rpow_growth_bound` and
   `bihari_rpow_growth_bound_le_one`, bounding continuous nonnegative solutions of
   $z(\tau) \le c_1 + c_2 \tau^\gamma + c_3 \tau^\gamma \int_0^\tau g(s)\varphi(z(s))\,\mathrm{d}s$
   on $[0, 1)$ and $[1, \infty)$.
3. **Grönwall-type inequality for class $M$**: `gronwall_classM_bound` (for positive constants
   $c_1, c_2, c_3, c_4 > 0$) and `gronwall_classM_bound_nonneg` (for nonnegative constants
   $c_1, c_3, c_4 \ge 0$ via right-limit approximation).
4. **Hölder conjugate exponent equivalence**: `holderConjugate_mul_sub_one_add_one_pos_iff`.
5. **Hölder–Beta fractional kernel inequality (repaired)**: `integral_sub_rpow_mul_rpow_mul_le`,
   establishing the sharp exponent $1 / p$ on the Beta-function prefactor.
6. **Nonlinear Bihari-type power inequality (repaired)**: `bihari_rpow_prod_bound` and
   `bihari_rpow_prod_bound_of_tendsto`, establishing the sharp $q$-th powers on $K_1$ and $K_2$.

## Main declarations

- `Papers.«arxiv-2011.09562».InClassHk`, `Papers.«arxiv-2011.09562».exists_inClassHk`,
  `Papers.«arxiv-2011.09562».not_inClassHk_one`.
- `Papers.«arxiv-2011.09562».InClassM`, `Papers.«arxiv-2011.09562».InClassM.lipWeight`,
  `Papers.«arxiv-2011.09562».InClassM.intervalIntegrable_comp`,
  `Papers.«arxiv-2011.09562».InClassM.intervalIntegrable_of_integrableOn`.
- `Papers.«arxiv-2011.09562».InClassPhi`, `Papers.«arxiv-2011.09562».InClassPhi.sublinear`,
  `Papers.«arxiv-2011.09562».InClassPhi.mul_le`,
  `Papers.«arxiv-2011.09562».InClassPhi.tendsto_bihariPrimitive_atTop`,
  `Papers.«arxiv-2011.09562».InClassPhi.Ici_subset_image_bihariPrimitive`.
- `Papers.«arxiv-2011.09562».bihari_rpow_growth_bound`,
  `Papers.«arxiv-2011.09562».bihari_rpow_growth_bound_le_one`.
- `Papers.«arxiv-2011.09562».gronwall_classM_bound`,
  `Papers.«arxiv-2011.09562».gronwall_classM_bound_nonneg`.
- `Papers.«arxiv-2011.09562».holderConjugate_mul_sub_one_add_one_pos_iff`.
- `Papers.«arxiv-2011.09562».integral_sub_rpow_mul_rpow_mul_le`.
- `Papers.«arxiv-2011.09562».bihari_rpow_prod_bound`,
  `Papers.«arxiv-2011.09562».bihari_rpow_prod_bound_of_tendsto`.

## Source correspondence

- `kassim.tex` (`\label{sec3}`, lines 397–519):
  - `\label{space_l}`: `InClassHk`.
  - `\label{space_h}`: `InClassM`.
  - `\label{space_f}`: `InClassPhi`.
  - `\label{lem:3.1.1}`: `bihari_rpow_growth_bound`, `bihari_rpow_growth_bound_le_one`.
  - `\label{lem:4.2.2}`: `gronwall_classM_bound`, `gronwall_classM_bound_nonneg`.
  - `\label{rem:equiv}`: `holderConjugate_mul_sub_one_add_one_pos_iff`.
  - `\label{lem:rec2}`: `integral_sub_rpow_mul_rpow_mul_le` (repaired).
  - `\label{lem:res1}`: `bihari_rpow_prod_bound`, `bihari_rpow_prod_bound_of_tendsto` (repaired).

See `README.md#formalization-notes` and `Papers/arxiv-2011.09562/Errata.lean` for the
counterexamples and sharp repairs to Lemma 3.4 and Lemma 3.5.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2011_09562

/-! ### 1. Function Classes $H_k$, $M$, and $\Phi$ -/

section FunctionClasses

/-- The weighted integrability class $H_k$ of positive integrable functions $h$ on $(0, \infty)$
such that $s \mapsto s^k h(s)$ is integrable on $(1, \infty)$ for $k > -1$. -/
def InClassHk (k : ℝ) (h : ℝ → ℝ) : Prop :=
  -1 < k ∧ IntegrableOn h (Ioi 0) ∧ (∀ s > 0, 0 < h s) ∧
    IntegrableOn (fun s ↦ s ^ k * h s) (Ioi 1)

/-- Definitional unfolding of `InClassHk`. -/
theorem inClassHk_def (k : ℝ) (h : ℝ → ℝ) :
    InClassHk k h = (-1 < k ∧ IntegrableOn h (Ioi 0) ∧ (∀ s > 0, 0 < h s) ∧
      IntegrableOn (fun s ↦ s ^ k * h s) (Ioi 1)) := rfl

/-- Characterization of membership in `InClassHk`. -/
@[simp, grind =]
theorem inClassHk_iff {k : ℝ} {h : ℝ → ℝ} :
    InClassHk k h ↔ -1 < k ∧ IntegrableOn h (Ioi 0) ∧ (∀ s > 0, 0 < h s) ∧
      IntegrableOn (fun s ↦ s ^ k * h s) (Ioi 1) := Iff.rfl

private lemma integrableOn_one_add_rpow_Ioi_zero {r : ℝ} (hr : 1 < r) :
    IntegrableOn (fun s : ℝ ↦ (1 + s) ^ (-r)) (Ioi 0) := by
  have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc 0 1) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have h2 : IntegrableOn (fun s : ℝ ↦ s ^ (-r)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ (1 + s) ^ (-r)) (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact (continuousOn_const.add continuousOn_id).rpow_const fun s hs ↦
      Or.inl (by have hs0 : 0 < s := hs; change 1 + s ≠ 0; linarith)
  have hpiece1 : IntegrableOn (fun s : ℝ ↦ (1 + s) ^ (-r)) (Ioc 0 1) := by
    refine h1.mono' (hmeas.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have h1s : 1 ≤ 1 + s := by linarith [hs.1]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos h1s (by linarith)
  have hpiece2 : IntegrableOn (fun s : ℝ ↦ (1 + s) ^ (-r)) (Ioi 1) := by
    refine h2.mono'
      (hmeas.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 1 < s)
    have hs0 : 0 < s := zero_lt_one.trans hs
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact Real.rpow_le_rpow_of_nonpos hs0 (by linarith) (by linarith)
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact hpiece1.union hpiece2

/-- Positive non-vacuity witness for `InClassHk`: for every $k > -1$, there exists a function
in $H_k$. -/
theorem exists_inClassHk {k : ℝ} (hk : -1 < k) : ∃ h : ℝ → ℝ, InClassHk k h := by
  let m : ℕ := Nat.ceil k
  have hkm : k ≤ (m : ℝ) := Nat.le_ceil k
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  let h : ℝ → ℝ := fun s ↦ (1 + s) ^ (-((m : ℝ) + 2))
  refine ⟨h, hk, integrableOn_one_add_rpow_Ioi_zero (by linarith), fun s hs ↦ ?_, ?_⟩
  · exact Real.rpow_pos_of_pos (by linarith) _
  · have h2 : IntegrableOn (fun s : ℝ ↦ s ^ (-2 : ℝ)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ s ^ k * h s) (volume.restrict (Ioi 1)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact (continuousOn_id.rpow_const fun s (hs : 1 < s) ↦ Or.inl (zero_lt_one.trans hs).ne').mul
        ((continuousOn_const.add continuousOn_id).rpow_const
          fun s hs ↦ Or.inl (by have hs1 : 1 < s := hs; change 1 + s ≠ 0; linarith))
    refine h2.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 1 < s)
    have hs0 : 0 < s := zero_lt_one.trans hs
    have h1s : 0 < 1 + s := by linarith
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hs0.le _) (Real.rpow_nonneg h1s.le _))]
    have hsk : s ^ k ≤ s ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le hs.le hkm
    have hsm : s ^ (m : ℝ) ≤ (1 + s) ^ (m : ℝ) :=
      Real.rpow_le_rpow hs0.le (by linarith) hm_nn
    calc s ^ k * (1 + s) ^ (-((m : ℝ) + 2))
        ≤ (1 + s) ^ (m : ℝ) * (1 + s) ^ (-((m : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_right (hsk.trans hsm) (Real.rpow_nonneg h1s.le _)
      _ = (1 + s) ^ (-2 : ℝ) := by
          rw [← Real.rpow_add h1s, show (m : ℝ) + -((m : ℝ) + 2) = -2 by ring]
      _ ≤ s ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos hs0 (by linarith) (by norm_num)

/-- Negative witness for `InClassHk`: the constant function `1` does not belong to `InClassHk k`
for any `k : ℝ`. -/
theorem not_inClassHk_one (k : ℝ) : ¬ InClassHk k (fun _ ↦ 1) := by
  rintro ⟨_, hint, _, _⟩
  rw [integrableOn_const_iff] at hint
  simp [Real.volume_Ioi] at hint

/-- The function class $M$ of Carathéodory nonnegative functions $F : (0, \infty) \times
[0, \infty) \to [0, \infty)$ satisfying $0 \le F(\tau, s) - F(\tau, r) \le H(\tau)(s - r)$ for
some continuous function $H$ on $[0, \infty)$. -/
def InClassM (F : ℝ → ℝ → ℝ) : Prop :=
  (∀ τ > 0, ∀ r ≥ 0, 0 ≤ F τ r) ∧
    (∀ r ≥ 0, AEStronglyMeasurable (fun τ ↦ F τ r) (volume.restrict (Ioi 0))) ∧
    ∃ H : ℝ → ℝ, ContinuousOn H (Ici 0) ∧
      ∀ τ > 0, ∀ r s : ℝ, 0 ≤ r → r ≤ s →
        0 ≤ F τ s - F τ r ∧ F τ s - F τ r ≤ H τ * (s - r)

/-- Definitional unfolding of `InClassM`. -/
theorem inClassM_def (F : ℝ → ℝ → ℝ) :
    InClassM F = ((∀ τ > 0, ∀ r ≥ 0, 0 ≤ F τ r) ∧
      (∀ r ≥ 0, AEStronglyMeasurable (fun τ ↦ F τ r) (volume.restrict (Ioi 0))) ∧
      ∃ H : ℝ → ℝ, ContinuousOn H (Ici 0) ∧
        ∀ τ > 0, ∀ r s : ℝ, 0 ≤ r → r ≤ s →
          0 ≤ F τ s - F τ r ∧ F τ s - F τ r ≤ H τ * (s - r)) := rfl

/-- Characterization of membership in `InClassM`. -/
@[simp, grind =]
theorem inClassM_iff {F : ℝ → ℝ → ℝ} :
    InClassM F ↔ (∀ τ > 0, ∀ r ≥ 0, 0 ≤ F τ r) ∧
      (∀ r ≥ 0, AEStronglyMeasurable (fun τ ↦ F τ r) (volume.restrict (Ioi 0))) ∧
      ∃ H : ℝ → ℝ, ContinuousOn H (Ici 0) ∧
        ∀ τ > 0, ∀ r s : ℝ, 0 ≤ r → r ≤ s →
          0 ≤ F τ s - F τ r ∧ F τ s - F τ r ≤ H τ * (s - r) := Iff.rfl

/-- Continuous Lipschitz weight function $H$ on $[0, \infty)$ witnessing `InClassM F`. -/
noncomputable def InClassM.lipWeight {F : ℝ → ℝ → ℝ} (hF : InClassM F) : ℝ → ℝ :=
  Classical.choose hF.2.2

/-- Continuity of `InClassM.lipWeight` on $[0, \infty)$. -/
theorem continuousOn_lipWeight {F : ℝ → ℝ → ℝ} (hF : InClassM F) :
    ContinuousOn hF.lipWeight (Ici 0) :=
  (Classical.choose_spec hF.2.2).1

/-- Defining monotonicity and Lipschitz bound satisfied by `InClassM.lipWeight`. -/
theorem lipWeight_spec {F : ℝ → ℝ → ℝ} (hF : InClassM F) :
    ∀ τ > 0, ∀ r s : ℝ, 0 ≤ r → r ≤ s →
      0 ≤ F τ s - F τ r ∧ F τ s - F τ r ≤ hF.lipWeight τ * (s - r) :=
  (Classical.choose_spec hF.2.2).2

/-- Nonnegativity of `InClassM.lipWeight` on $[0, \infty)$. -/
theorem lipWeight_nonneg {F : ℝ → ℝ → ℝ} (hF : InClassM F) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ hF.lipWeight τ := by
  have hpos : ∀ t > 0, 0 ≤ hF.lipWeight t := fun t ht ↦ by
    have hsp := lipWeight_spec hF t ht 0 1 le_rfl zero_le_one
    linarith
  rcases hτ.eq_or_lt with rfl | ht
  · exact ge_of_tendsto ((continuousOn_lipWeight hF 0 self_mem_Ici).mono Ioi_subset_Ici_self)
      (eventually_nhdsWithin_of_forall hpos)
  · exact hpos τ ht

/-- Right-argument monotonicity of functions in `InClassM`. -/
theorem InClassM.mono_right {F : ℝ → ℝ → ℝ} (hF : InClassM F) {τ r s : ℝ}
    (hτ : 0 < τ) (hr : 0 ≤ r) (hrs : r ≤ s) : F τ r ≤ F τ s :=
  sub_nonneg.mp (lipWeight_spec hF τ hτ r s hr hrs).1

/-- Constructor for `InClassM` when $s \mapsto F(s, r)$ is continuous on $(0, \infty)$ for each
$r \ge 0$. -/
theorem InClassM.of_continuousOn {F : ℝ → ℝ → ℝ} {H : ℝ → ℝ}
    (hnonneg : ∀ τ > 0, ∀ r ≥ 0, 0 ≤ F τ r)
    (hcontF : ∀ r ≥ 0, ContinuousOn (fun τ ↦ F τ r) (Ioi 0))
    (hcontH : ContinuousOn H (Ici 0))
    (hlip : ∀ τ > 0, ∀ r s : ℝ, 0 ≤ r → r ≤ s →
      0 ≤ F τ s - F τ r ∧ F τ s - F τ r ≤ H τ * (s - r)) :
    InClassM F :=
  ⟨hnonneg, fun r hr ↦ (hcontF r hr).aestronglyMeasurable measurableSet_Ioi, H, hcontH, hlip⟩

private lemma InClassM.abs_sub_le {F : ℝ → ℝ → ℝ} (hF : InClassM F) {τ r s : ℝ}
    (hτ : 0 < τ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |F τ r - F τ s| ≤ hF.lipWeight τ * |r - s| := by
  rcases le_total r s with hrs | hsr
  · have hsp := lipWeight_spec hF τ hτ r s hr hrs
    rw [abs_sub_comm (F τ r) (F τ s), abs_of_nonneg hsp.1, abs_sub_comm r s,
      abs_of_nonneg (sub_nonneg.mpr hrs)]
    exact hsp.2
  · have hsp := lipWeight_spec hF τ hτ s r hs hsr
    rw [abs_of_nonneg hsp.1, abs_of_nonneg (sub_nonneg.mpr hsr)]
    exact hsp.2

/-- Interval integrability of the composition $s \mapsto F(s, u(s))$ on $[0, T]$ for $T \ge 0$,
$F \in M$, $u$ continuous and nonnegative on $[0, T]$, and $s \mapsto F(s, 0)$ interval
integrable on $[0, T]$. -/
theorem InClassM.intervalIntegrable_comp {F : ℝ → ℝ → ℝ} (hF : InClassM F)
    {u : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hu_cont : ContinuousOn u (Icc 0 T))
    (hu_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ u s)
    (hF0 : IntervalIntegrable (fun s ↦ F s 0) volume 0 T) :
    IntervalIntegrable (fun s ↦ F s (u s)) volume 0 T := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · exact IntervalIntegrable.refl
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT] at hF0 ⊢
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
  have hM_nn : 0 ≤ M := (norm_nonneg (u 0)).trans (hM 0 ⟨le_rfl, hT⟩)
  let N : ℕ → ℕ := fun n ↦ Nat.floor ((2 : ℝ) ^ n * M) + 1
  let uApprox : ℕ → ℝ → ℝ := fun n s ↦ (Nat.floor ((2 : ℝ) ^ n * u s) : ℝ) / (2 : ℝ) ^ n
  let gApprox : ℕ → ℝ → ℝ := fun n s ↦
    ∑ k ∈ Finset.range (N n),
      ({s ∈ Ioo 0 T | Nat.floor ((2 : ℝ) ^ n * u s) = k}).indicator
        (fun t ↦ F t ((k : ℝ) / (2 : ℝ) ^ n)) s
  have hgApprox_meas : ∀ n, AEStronglyMeasurable (gApprox n) μ := by
    intro n
    refine Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ ?_
    have hF_meas : AEStronglyMeasurable (fun t ↦ F t ((k : ℝ) / (2 : ℝ) ^ n)) μ :=
      (hF.2.1 ((k : ℝ) / (2 : ℝ) ^ n) (by positivity)).mono_measure
        (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)
    refine hF_meas.indicator ?_
    let A₁ : Set ℝ := Icc 0 T ∩ u ⁻¹' Ici ((k : ℝ) / (2 : ℝ) ^ n)
    let A₂ : Set ℝ := Icc 0 T ∩ u ⁻¹' Ici (((k : ℝ) + 1) / (2 : ℝ) ^ n)
    have hA₁ : MeasurableSet A₁ :=
      (hu_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).measurableSet
    have hA₂ : MeasurableSet A₂ :=
      (hu_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).measurableSet
    have hset_eq : {s ∈ Ioo 0 T | Nat.floor ((2 : ℝ) ^ n * u s) = k} =
        Ioo 0 T ∩ (A₁ ∩ (Icc 0 T \ A₂)) := by
      ext s
      simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ici, Set.mem_sdiff, A₁, A₂]
      constructor
      · rintro ⟨hs, hk⟩
        have hs_cc : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
        have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have hfl := (Nat.floor_eq_iff (mul_nonneg h2n.le (hu_nonneg s hs_cc))).mp hk
        refine ⟨hs, ⟨hs_cc, (div_le_iff₀' h2n).mpr hfl.1⟩, hs_cc, fun ⟨_, hle⟩ ↦ ?_⟩
        linarith [(div_le_iff₀' h2n).mp hle]
      · rintro ⟨hs, ⟨hs_cc, h1⟩, _, h2⟩
        have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        refine ⟨hs, (Nat.floor_eq_iff (mul_nonneg h2n.le (hu_nonneg s hs_cc))).mpr
          ⟨(div_le_iff₀' h2n).mp h1, ?_⟩⟩
        by_contra hnot
        push Not at hnot
        exact h2 ⟨hs_cc, (div_le_iff₀' h2n).mpr hnot⟩
    rw [hset_eq]
    exact measurableSet_Ioo.inter (hA₁.inter (measurableSet_Icc.diff hA₂))
  have hgApprox_eq : ∀ n, ∀ s ∈ Ioo 0 T, gApprox n s = F s (uApprox n s) := by
    intro n s hs
    have hs_cc : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
    have hu_le : u s ≤ M := (Real.norm_of_nonneg (hu_nonneg s hs_cc)).symm ▸ hM s hs_cc
    have hfl_mem : Nat.floor ((2 : ℝ) ^ n * u s) ∈ Finset.range (N n) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.floor_mono (mul_le_mul_of_nonneg_left hu_le (by positivity))))
    dsimp only [gApprox, uApprox]
    rw [Finset.sum_eq_single_of_mem (Nat.floor ((2 : ℝ) ^ n * u s)) hfl_mem]
    · simp only [Set.indicator_apply, mem_ofPred_eq, hs, and_self, ↓reduceIte]
    · intro k _ hkne
      simp only [Set.indicator_apply, mem_ofPred_eq, hkne.symm, and_false, ↓reduceIte]
  have hF_meas : AEStronglyMeasurable (fun s ↦ F s (u s)) μ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop hgApprox_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs_cc : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
    have hlim : Tendsto (fun n : ℕ ↦ hF.lipWeight s * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim
    rw [hgApprox_eq n s hs, Real.norm_eq_abs]
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hu_approx_nn : 0 ≤ uApprox n s := div_nonneg (Nat.cast_nonneg _) h2n.le
    refine (hF.abs_sub_le hs.1 hu_approx_nn (hu_nonneg s hs_cc)).trans
      (mul_le_mul_of_nonneg_left ?_ (lipWeight_nonneg hF hs.1.le))
    have hfl1 : (Nat.floor ((2 : ℝ) ^ n * u s) : ℝ) ≤ (2 : ℝ) ^ n * u s :=
      Nat.floor_le (mul_nonneg h2n.le (hu_nonneg s hs_cc))
    have hfl2 : (2 : ℝ) ^ n * u s < (Nat.floor ((2 : ℝ) ^ n * u s) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h1 : uApprox n s ≤ u s := (div_le_iff₀' h2n).mpr hfl1
    have h2 : u s - uApprox n s ≤ (1 / 2 : ℝ) ^ n := by
      refine le_of_mul_le_mul_right ?_ h2n
      dsimp only [uApprox]
      rw [sub_mul, div_mul_cancel₀ _ h2n.ne', one_div, inv_pow, inv_mul_cancel₀ h2n.ne']
      linarith
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]
    exact h2
  have hdom : Integrable (fun s ↦ F s 0 + hF.lipWeight s * u s) μ := by
    have hcont_lip : ContinuousOn (fun s ↦ hF.lipWeight s * u s) (Icc 0 T) :=
      ((continuousOn_lipWeight hF).mono Icc_subset_Ici_self).mul hu_cont
    exact hF0.add (hcont_lip.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  refine hdom.mono' hF_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hs_cc : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
  have hnn : 0 ≤ F s (u s) := hF.1 s hs.1 (u s) (hu_nonneg s hs_cc)
  have hsp := lipWeight_spec hF s hs.1 0 (u s) le_rfl (hu_nonneg s hs_cc)
  rw [Real.norm_of_nonneg hnn]
  linarith

private lemma InClassM.intervalIntegrable_zero_of_intervalIntegrable {F : ℝ → ℝ → ℝ}
    (hF : InClassM F) {c T : ℝ} (hc : 0 ≤ c) (hT : 0 ≤ T)
    (hFc : IntervalIntegrable (fun s ↦ F s c) volume 0 T) :
    IntervalIntegrable (fun s ↦ F s 0) volume 0 T := by
  rcases hT.eq_or_lt with rfl | _
  · exact IntervalIntegrable.refl
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT] at hFc ⊢
  refine hFc.mono' ((hF.2.1 0 le_rfl).mono_measure
    (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Real.norm_of_nonneg (hF.1 s hs.1 0 le_rfl)]
  exact hF.mono_right hs.1 le_rfl hc

/-- Interval integrability of $s \mapsto F(s, r)$ on $[0, T]$ for all $r \ge 0$ and $T > 0$
whenever $F \in M$ and $s \mapsto F(s, c)$ is integrable on $(0, \infty)$ for some $c \ge 0$. -/
theorem InClassM.intervalIntegrable_of_integrableOn {F : ℝ → ℝ → ℝ} (hF : InClassM F)
    {c : ℝ} (hc : 0 ≤ c) (hFc : IntegrableOn (fun s ↦ F s c) (Ioi 0)) :
    ∀ r ≥ 0, ∀ T > 0, IntervalIntegrable (fun s ↦ F s r) volume 0 T := by
  intro r hr T hT
  have hFc_int : IntervalIntegrable (fun s ↦ F s c) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr
      (hFc.mono_set Ioo_subset_Ioi_self)
  have hF0 : IntervalIntegrable (fun s ↦ F s 0) volume 0 T :=
    hF.intervalIntegrable_zero_of_intervalIntegrable hc hT.le hFc_int
  exact hF.intervalIntegrable_comp hT.le continuousOn_const (fun _ _ ↦ hr) hF0

/-- Positive witness for `InClassM`: $F(\tau, r) = e^{-\tau} r$ belongs to $M$. -/
theorem inClassM_exp_neg_mul : InClassM (fun τ r ↦ Real.exp (-τ) * r) := by
  refine InClassM.of_continuousOn (H := fun τ ↦ Real.exp (-τ))
    (fun τ _ r hr ↦ mul_nonneg (Real.exp_pos (-τ)).le hr)
    (fun r _ ↦ (by fun_prop : Continuous fun τ : ℝ ↦ Real.exp (-τ) * r).continuousOn)
    (by fun_prop : Continuous fun τ : ℝ ↦ Real.exp (-τ)).continuousOn
    fun τ _ r s _ hrs ↦ ?_
  rw [← mul_sub]
  exact ⟨mul_nonneg (Real.exp_pos (-τ)).le (sub_nonneg.mpr hrs), le_rfl⟩

/-- Negative witness for `InClassM`: $F(\tau, r) = r^2$ does not belong to $M$. -/
theorem not_inClassM_sq : ¬ InClassM (fun _ r ↦ r ^ 2) := by
  intro h
  let r : ℝ := max (h.lipWeight 1) 0
  have hsp := (lipWeight_spec h 1 zero_lt_one r (r + 1) (le_max_right _ _) (by linarith)).2
  have hle1 : h.lipWeight 1 ≤ r := le_max_left _ _
  have hle2 : 0 ≤ r := le_max_right _ _
  nlinarith

/-- The function class $\Phi$ of continuous, nondecreasing, positive functions $\varphi$ on
$[0, \infty)$ satisfying $v^{-1} \varphi(w) \le \varphi(w / v)$ for all $w > 0$ and $v \ge 1$. -/
def InClassPhi (φ : ℝ → ℝ) : Prop :=
  ContinuousOn φ (Ici 0) ∧ MonotoneOn φ (Ici 0) ∧ (∀ w > 0, 0 < φ w) ∧
    ∀ w > 0, ∀ v ≥ 1, (1 / v) * φ w ≤ φ (w / v)

/-- Definitional unfolding of `InClassPhi`. -/
theorem inClassPhi_def (φ : ℝ → ℝ) :
    InClassPhi φ = (ContinuousOn φ (Ici 0) ∧ MonotoneOn φ (Ici 0) ∧ (∀ w > 0, 0 < φ w) ∧
      ∀ w > 0, ∀ v ≥ 1, (1 / v) * φ w ≤ φ (w / v)) := rfl

/-- Characterization of membership in `InClassPhi`. -/
@[simp, grind =]
theorem inClassPhi_iff {φ : ℝ → ℝ} :
    InClassPhi φ ↔ ContinuousOn φ (Ici 0) ∧ MonotoneOn φ (Ici 0) ∧ (∀ w > 0, 0 < φ w) ∧
      ∀ w > 0, ∀ v ≥ 1, (1 / v) * φ w ≤ φ (w / v) := Iff.rfl

/-- Nonnegativity of $\varphi \in \Phi$ on $[0, \infty)$. -/
theorem InClassPhi.nonneg {φ : ℝ → ℝ} (hφ : InClassPhi φ) {w : ℝ} (hw : 0 ≤ w) : 0 ≤ φ w := by
  rcases hw.eq_or_lt with rfl | hw_pos
  · exact ge_of_tendsto ((hφ.1 0 self_mem_Ici).mono Ioi_subset_Ici_self)
      (eventually_nhdsWithin_of_forall fun y hy ↦ (hφ.2.2.1 y hy).le)
  · exact (hφ.2.2.1 w hw_pos).le

/-- Multiplicative homogeneity bound $\varphi(v w) \le v \varphi(w)$ for $\varphi \in \Phi$,
$w \ge 0$, and $v \ge 1$. -/
theorem InClassPhi.mul_le {φ : ℝ → ℝ} (hφ : InClassPhi φ) {w : ℝ} (hw : 0 ≤ w)
    {v : ℝ} (hv : 1 ≤ v) : φ (v * w) ≤ v * φ w := by
  rcases hw.eq_or_lt with rfl | hw_pos
  · rw [mul_zero]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hv (hφ.nonneg le_rfl)
  · have hv_pos : 0 < v := zero_lt_one.trans_le hv
    have hsub := hφ.2.2.2 (v * w) (mul_pos hv_pos hw_pos) v hv
    rw [mul_div_cancel_left₀ _ hv_pos.ne'] at hsub
    have hmul := mul_le_mul_of_nonneg_left hsub hv_pos.le
    rwa [← mul_assoc, mul_one_div_cancel hv_pos.ne', one_mul] at hmul

/-- Sublinear growth bound $\varphi(w) \le \varphi(1) w$ for $\varphi \in \Phi$ and $w \ge 1$. -/
theorem InClassPhi.sublinear {φ : ℝ → ℝ} (hφ : InClassPhi φ) {w : ℝ} (hw : 1 ≤ w) :
    φ w ≤ φ 1 * w := by
  simpa only [mul_one, mul_comm] using hφ.mul_le zero_le_one hw

/-- Divergence of the Bihari reciprocal primitive `ODE.bihariPrimitive φ ξ₀` at $+\infty$ for
$\varphi \in \Phi$ and $\xi_0 > 0$. -/
theorem InClassPhi.tendsto_bihariPrimitive_atTop {φ : ℝ → ℝ} (hφ : InClassPhi φ)
    {ξ₀ : ℝ} (hξ₀ : 0 < ξ₀) :
    Tendsto (ODE.bihariPrimitive φ ξ₀) atTop atTop :=
  (ODE.tendsto_bihariPrimitive_atTop_of_le_mul hξ₀ (hφ.1.mono Ioi_subset_Ici_self) hφ.2.2.1
    ⟨φ 1, hφ.2.2.1 1 zero_lt_one, fun _ hσ ↦ hφ.sublinear hσ⟩).1

/-- Global surjectivity of `ODE.bihariPrimitive φ ξ₀` onto $[0, \infty)$ for $\varphi \in \Phi$
and $\xi_0 > 0$. -/
theorem InClassPhi.Ici_subset_image_bihariPrimitive {φ : ℝ → ℝ} (hφ : InClassPhi φ)
    {ξ₀ : ℝ} (hξ₀ : 0 < ξ₀) :
    Ici (0 : ℝ) ⊆ (ODE.bihariPrimitive φ ξ₀) '' Ioi 0 :=
  ODE.Ici_subset_image_bihariPrimitive_of_tendsto hξ₀ (hφ.1.mono Ioi_subset_Ici_self) hφ.2.2.1
    (hφ.tendsto_bihariPrimitive_atTop hξ₀)

/-- Positive power-type witness for `InClassPhi`: $\varphi(\tau) = \tau^r$ belongs to $\Phi$ for
$0 < r \le 1$. -/
theorem inClassPhi_rpow {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    InClassPhi (fun τ ↦ τ ^ r) := by
  refine ⟨continuousOn_id.rpow_const fun _ _ ↦ Or.inr hr0.le,
    fun _ hx _ _ hxy ↦ Real.rpow_le_rpow hx hxy hr0.le,
    fun _ hw ↦ Real.rpow_pos_of_pos hw r, fun w hw v hv ↦ ?_⟩
  have hv_pos : 0 < v := zero_lt_one.trans_le hv
  have hvr_pos : 0 < v ^ r := Real.rpow_pos_of_pos hv_pos r
  have hvr_le : v ^ r ≤ v := (Real.rpow_le_rpow_of_exponent_le hv hr1).trans_eq (Real.rpow_one v)
  dsimp only
  rw [Real.div_rpow hw.le hv_pos.le, one_div, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hvr_pos hvr_le) (Real.rpow_nonneg hw.le r)

/-- Negative witness for `InClassPhi`: $\varphi(\tau) = \tau^2$ does not belong to $\Phi$. -/
theorem not_inClassPhi_sq : ¬ InClassPhi (fun τ ↦ τ ^ 2) := by
  intro h
  have hsub := h.2.2.2 1 zero_lt_one 2 (by norm_num)
  norm_num at hsub

end FunctionClasses

private lemma mem_image_bihariPrimitive_of_tendsto_of_le {ω : ℝ → ℝ} {ξ₀ a y : ℝ}
    (hξ₀ : 0 < ξ₀) (hω_cont : ContinuousOn ω (Ioi 0)) (hω_pos : ∀ σ > 0, 0 < ω σ)
    (htend : Tendsto (ODE.bihariPrimitive ω ξ₀) atTop atTop)
    (ha : 0 < a) (hay : ODE.bihariPrimitive ω ξ₀ a ≤ y) :
    y ∈ (ODE.bihariPrimitive ω ξ₀) '' Ioi 0 := by
  obtain ⟨R, haR, hyR⟩ := ((eventually_ge_atTop a).and (htend.eventually_ge_atTop y)).exists
  obtain ⟨M, hM, rfl⟩ := intermediate_value_Icc haR
    (fun r hr ↦ (ODE.hasDerivAt_bihariPrimitive hξ₀ (ha.trans_le hr.1)
      hω_cont hω_pos).continuousAt.continuousWithinAt)
    ⟨hay, hyR⟩
  exact ⟨M, ha.trans_le hM.1, rfl⟩

/-! ### 2. Bihari-Type Power-Weight Growth Inequality -/

section BihariRpowGrowth

/-- Bihari-type power-weight growth bound on $[0, 1]$ for continuous nonnegative solutions of
$z(t) \le c_1 + c_2 t^\gamma + c_3 t^\gamma \int_0^t g(s)\varphi(z(s))\,\mathrm{d}s$. -/
theorem bihari_rpow_growth_bound_le_one {g z φ : ℝ → ℝ} {γ c₁ c₂ c₃ ξ₀ τ : ℝ}
    (hg_cont : ContinuousOn g (Ici 0)) (hg_nonneg : ∀ s ≥ 0, 0 ≤ g s)
    (hz_cont : ContinuousOn z (Ici 0)) (hz_nonneg : ∀ s ≥ 0, 0 ≤ z s)
    (hφ : InClassPhi φ) (hγ : 0 ≤ γ) (hξ₀ : 0 < ξ₀) (hc12 : 0 < |c₁| + |c₂|)
    (hle : ∀ t ≥ 0,
      z t ≤ c₁ + c₂ * t ^ γ + c₃ * t ^ γ * ∫ s in (0 : ℝ)..t, g s * φ (z s))
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    z τ ≤ ODE.bihariInv φ ξ₀
      (ODE.bihariPrimitive φ ξ₀ (|c₁| + |c₂|) + |c₃| * ∫ s in (0 : ℝ)..τ, g s) := by
  have hsub : Icc 0 τ ⊆ Ici 0 := Icc_subset_Ici_self
  have hint_le : ∀ t ∈ Icc 0 τ,
      z t ≤ (|c₁| + |c₂|) + ∫ s in (0 : ℝ)..t, (|c₃| * g s) * φ (z s) := by
    intro t ht
    have ht_nn : 0 ≤ t := ht.1
    have ht_le1 : t ≤ 1 := ht.2.trans hτ.2
    have htp_nn : 0 ≤ t ^ γ := Real.rpow_nonneg ht_nn γ
    have htp_le1 : t ^ γ ≤ 1 := Real.rpow_le_one ht_nn ht_le1 hγ
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, g s * φ (z s) :=
      intervalIntegral.integral_nonneg ht_nn fun s hs ↦
        mul_nonneg (hg_nonneg s hs.1) (hφ.nonneg (hz_nonneg s hs.1))
    have h1 : c₁ ≤ |c₁| := le_abs_self c₁
    have h2 : c₂ * t ^ γ ≤ |c₂| :=
      (mul_le_mul_of_nonneg_right (le_abs_self c₂) htp_nn).trans
        ((mul_le_mul_of_nonneg_left htp_le1 (abs_nonneg c₂)).trans_eq (mul_one _))
    have h3 : c₃ * t ^ γ * ∫ s in (0 : ℝ)..t, g s * φ (z s) ≤
        |c₃| * ∫ s in (0 : ℝ)..t, g s * φ (z s) := by
      calc c₃ * t ^ γ * ∫ s in (0 : ℝ)..t, g s * φ (z s)
          ≤ (|c₃| * t ^ γ) * ∫ s in (0 : ℝ)..t, g s * φ (z s) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self c₃) htp_nn)
              hint_nn
        _ ≤ (|c₃| * 1) * ∫ s in (0 : ℝ)..t, g s * φ (z s) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htp_le1 (abs_nonneg c₃))
              hint_nn
        _ = |c₃| * ∫ s in (0 : ℝ)..t, g s * φ (z s) := by rw [mul_one]
    have hcongr : |c₃| * ∫ s in (0 : ℝ)..t, g s * φ (z s) =
        ∫ s in (0 : ℝ)..t, (|c₃| * g s) * φ (z s) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    linarith [hle t ht_nn]
  obtain ⟨hcV, hV_bound⟩ := ODE.bihari_lasalle_add_integral
    (hz_cont.mono hsub) (fun t ht ↦ hz_nonneg t ht.1)
    (continuousOn_const.mul (hg_cont.mono hsub))
    (fun s hs ↦ mul_nonneg (abs_nonneg c₃) (hg_nonneg s hs.1))
    hc12 hξ₀ hφ.1 hφ.2.1 hφ.2.2.1 hint_le τ ⟨hτ.1, le_rfl⟩
  have hcongr_g : (∫ s in (0 : ℝ)..τ, ((fun _ : ℝ ↦ |c₃|) * g) s) =
      |c₃| * ∫ s in (0 : ℝ)..τ, g s := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ rfl
  rw [hcongr_g] at hV_bound
  have hg_int_nn : 0 ≤ |c₃| * ∫ s in (0 : ℝ)..τ, g s :=
    mul_nonneg (abs_nonneg c₃) (intervalIntegral.integral_nonneg hτ.1 fun s hs ↦ hg_nonneg s hs.1)
  have hy_mem := mem_image_bihariPrimitive_of_tendsto_of_le hξ₀
    (hφ.1.mono Ioi_subset_Ici_self) hφ.2.2.1 (hφ.tendsto_bihariPrimitive_atTop hξ₀)
    hc12 (le_add_of_nonneg_right hg_int_nn)
  have hV_le := ODE.le_bihariInv_of_bihariPrimitive_le hξ₀
    (hφ.1.mono Ioi_subset_Ici_self) hφ.2.2.1 (hc12.trans_le hcV) hy_mem hV_bound
  exact (hint_le τ ⟨hτ.1, le_rfl⟩).trans hV_le

/-- Bihari-type power-weight growth bound on $[0, 1)$ and $[1, \infty)$ for continuous
nonnegative solutions of
$z(\tau) \le c_1 + c_2 \tau^\gamma + c_3 \tau^\gamma \int_0^\tau g(s)\varphi(z(s))\,\mathrm{d}s$. -/
theorem bihari_rpow_growth_bound {g z φ : ℝ → ℝ} {γ c₁ c₂ c₃ ξ₀ : ℝ}
    (hg_cont : ContinuousOn g (Ici 0)) (hg_nonneg : ∀ τ ≥ 0, 0 ≤ g τ)
    (hz_cont : ContinuousOn z (Ici 0)) (hz_nonneg : ∀ τ ≥ 0, 0 ≤ z τ)
    (hφ : InClassPhi φ) (hγ : 0 ≤ γ) (hξ₀ : 0 < ξ₀) (hc12 : 0 < |c₁| + |c₂|)
    (hle : ∀ τ ≥ 0,
      z τ ≤ c₁ + c₂ * τ ^ γ + c₃ * τ ^ γ * ∫ s in (0 : ℝ)..τ, g s * φ (z s)) :
    (∀ τ, 0 ≤ τ → τ < 1 →
      z τ ≤ ODE.bihariInv φ ξ₀
        (ODE.bihariPrimitive φ ξ₀ (|c₁| + |c₂|) + |c₃| * ∫ s in (0 : ℝ)..τ, g s)) ∧
    (∀ τ, 1 ≤ τ →
      z τ ≤ τ ^ γ * ODE.bihariInv φ ξ₀
        (ODE.bihariPrimitive φ ξ₀
          (|c₁| + |c₂| + |c₃| * φ (ODE.bihariInv φ ξ₀
            (ODE.bihariPrimitive φ ξ₀ (|c₁| + |c₂|) + |c₃| * ∫ s in (0 : ℝ)..1, g s)) *
            ∫ s in (0 : ℝ)..1, g s) +
          |c₃| * ∫ s in (1 : ℝ)..τ, s ^ γ * g s)) := by
  refine ⟨fun τ hτ0 hτ1 ↦ bihari_rpow_growth_bound_le_one
    hg_cont hg_nonneg hz_cont hz_nonneg hφ hγ hξ₀ hc12 hle ⟨hτ0, hτ1.le⟩, ?_⟩
  intro τ hτ1
  let C : ℝ := ODE.bihariPrimitive φ ξ₀ (|c₁| + |c₂|) + |c₃| * ∫ s in (0 : ℝ)..1, g s
  let M : ℝ := ODE.bihariInv φ ξ₀ C
  let A : ℝ := |c₁| + |c₂| + |c₃| * φ M * ∫ s in (0 : ℝ)..1, g s
  have hC_nn : 0 ≤ |c₃| * ∫ s in (0 : ℝ)..1, g s :=
    mul_nonneg (abs_nonneg c₃)
      (intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ hg_nonneg s hs.1)
  have hC_mem : C ∈ (ODE.bihariPrimitive φ ξ₀) '' Ioi 0 :=
    mem_image_bihariPrimitive_of_tendsto_of_le hξ₀
      (hφ.1.mono Ioi_subset_Ici_self) hφ.2.2.1 (hφ.tendsto_bihariPrimitive_atTop hξ₀)
      hc12 (le_add_of_nonneg_right hC_nn)
  have hM_pos : 0 < M := ODE.bihariInv_pos hC_mem
  have hA_pos : 0 < A := by
    have hterm : 0 ≤ |c₃| * φ M * ∫ s in (0 : ℝ)..1, g s :=
      mul_nonneg (mul_nonneg (abs_nonneg c₃) (hφ.nonneg hM_pos.le))
        (intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ hg_nonneg s hs.1)
    linarith
  have hz_le_M : ∀ s ∈ Icc (0 : ℝ) 1, z s ≤ M := by
    intro s hs
    have hs_bound := bihari_rpow_growth_bound_le_one
      hg_cont hg_nonneg hz_cont hz_nonneg hφ hγ hξ₀ hc12 hle hs
    let Cs : ℝ := ODE.bihariPrimitive φ ξ₀ (|c₁| + |c₂|) + |c₃| * ∫ r in (0 : ℝ)..s, g r
    have hCs_nn : 0 ≤ |c₃| * ∫ r in (0 : ℝ)..s, g r :=
      mul_nonneg (abs_nonneg c₃)
        (intervalIntegral.integral_nonneg hs.1 fun r hr ↦ hg_nonneg r hr.1)
    have hCs_mem : Cs ∈ (ODE.bihariPrimitive φ ξ₀) '' Ioi 0 :=
      mem_image_bihariPrimitive_of_tendsto_of_le hξ₀
        (hφ.1.mono Ioi_subset_Ici_self) hφ.2.2.1 (hφ.tendsto_bihariPrimitive_atTop hξ₀)
        hc12 (le_add_of_nonneg_right hCs_nn)
    have hg01_int : IntervalIntegrable g volume 0 1 :=
      ContinuousOn.intervalIntegrable
        (by rw [uIcc_of_le zero_le_one]; exact hg_cont.mono Icc_subset_Ici_self)
    have hint_mono : (∫ r in (0 : ℝ)..s, g r) ≤ ∫ r in (0 : ℝ)..1, g r :=
      intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
        (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ hg_nonneg r hr.1.le)
        hg01_int
    have hCs_le_C : Cs ≤ C := add_le_add_right
      (mul_le_mul_of_nonneg_left hint_mono (abs_nonneg c₃)) _
    exact hs_bound.trans
      (ODE.bihariInv_monoOn hξ₀ (hφ.1.mono Ioi_subset_Ici_self) hφ.2.2.1 hCs_mem hC_mem hCs_le_C)
  let u : ℝ → ℝ := fun t ↦ t ^ (-γ) * z t
  have hu_cont : ContinuousOn u (Icc 1 τ) :=
    ((continuousOn_id (s := Icc 1 τ)).rpow_const
      fun t ht ↦ Or.inl (zero_lt_one.trans_le ht.1).ne').mul
      (hz_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr zero_le_one)))
  have hu_nn : ∀ t ∈ Icc 1 τ, 0 ≤ u t := fun t ht ↦
    mul_nonneg (Real.rpow_nonneg (zero_le_one.trans ht.1) _)
      (hz_nonneg t (zero_le_one.trans ht.1))
  let β : ℝ → ℝ := fun s ↦ |c₃| * s ^ γ * g s
  have hβ_cont : ContinuousOn β (Icc 1 τ) :=
    (continuousOn_const.mul ((continuousOn_id (s := Icc 1 τ)).rpow_const
      fun s hs ↦ Or.inl (zero_lt_one.trans_le hs.1).ne')).mul
      (hg_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr zero_le_one)))
  have hβ_nn : ∀ s ∈ Icc 1 τ, 0 ≤ β s := fun s hs ↦
    mul_nonneg (mul_nonneg (abs_nonneg c₃) (Real.rpow_nonneg (zero_le_one.trans hs.1) _))
      (hg_nonneg s (zero_le_one.trans hs.1))
  have hu_le : ∀ t ∈ Icc 1 τ, u t ≤ A + ∫ s in (1 : ℝ)..t, β s * φ (u s) := by
    intro t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ht.1
    have ht_neg_pos : 0 < t ^ (-γ) := Real.rpow_pos_of_pos ht_pos (-γ)
    have ht_neg_le1 : t ^ (-γ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos ht.1 (neg_nonpos.mpr hγ)
    have hmul_le := mul_le_mul_of_nonneg_left (hle t ht_pos.le) ht_neg_pos.le
    have h_eq : t ^ (-γ) * (c₁ + c₂ * t ^ γ + c₃ * t ^ γ * ∫ s in (0 : ℝ)..t, g s * φ (z s)) =
        c₁ * t ^ (-γ) + c₂ + c₃ * ∫ s in (0 : ℝ)..t, g s * φ (z s) := by
      have hinv : t ^ (-γ) * t ^ γ = 1 := by
        rw [← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero]
      calc t ^ (-γ) * (c₁ + c₂ * t ^ γ + c₃ * t ^ γ * ∫ s in (0 : ℝ)..t, g s * φ (z s))
          = c₁ * t ^ (-γ) + c₂ * (t ^ (-γ) * t ^ γ) +
              c₃ * (t ^ (-γ) * t ^ γ) * ∫ s in (0 : ℝ)..t, g s * φ (z s) := by ring
        _ = c₁ * t ^ (-γ) + c₂ + c₃ * ∫ s in (0 : ℝ)..t, g s * φ (z s) := by
            rw [hinv, mul_one, mul_one]
    rw [h_eq] at hmul_le
    have hc1_le : c₁ * t ^ (-γ) ≤ |c₁| :=
      (mul_le_mul_of_nonneg_right (le_abs_self c₁) ht_neg_pos.le).trans
        ((mul_le_mul_of_nonneg_left ht_neg_le1 (abs_nonneg c₁)).trans_eq (mul_one _))
    have hc2_le : c₂ ≤ |c₂| := le_abs_self c₂
    have hgφ_cont : ContinuousOn (fun s ↦ g s * φ (z s)) (Icc 0 t) :=
      (hg_cont.mono Icc_subset_Ici_self).mul
        (hφ.1.comp (hz_cont.mono Icc_subset_Ici_self) fun s hs ↦ hz_nonneg s hs.1)
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, g s * φ (z s) :=
      intervalIntegral.integral_nonneg ht_pos.le fun s hs ↦
        mul_nonneg (hg_nonneg s hs.1) (hφ.nonneg (hz_nonneg s hs.1))
    have hc3_le : c₃ * ∫ s in (0 : ℝ)..t, g s * φ (z s) ≤
        |c₃| * ∫ s in (0 : ℝ)..t, g s * φ (z s) :=
      mul_le_mul_of_nonneg_right (le_abs_self c₃) hint_nn
    have hint01 : IntervalIntegrable (fun s ↦ g s * φ (z s)) volume 0 1 :=
      ContinuousOn.intervalIntegrable
        (by rw [uIcc_of_le zero_le_one]; exact hgφ_cont.mono (Icc_subset_Icc_right ht.1))
    have hint1t : IntervalIntegrable (fun s ↦ g s * φ (z s)) volume 1 t :=
      ContinuousOn.intervalIntegrable
        (by rw [uIcc_of_le ht.1]; exact hgφ_cont.mono (Icc_subset_Icc_left zero_le_one))
    have hadj : (∫ s in (0 : ℝ)..t, g s * φ (z s)) =
        (∫ s in (0 : ℝ)..1, g s * φ (z s)) + (∫ s in (1 : ℝ)..t, g s * φ (z s)) :=
      (intervalIntegral.integral_add_adjacent_intervals hint01 hint1t).symm
    have hint01_le : (∫ s in (0 : ℝ)..1, g s * φ (z s)) ≤ φ M * ∫ s in (0 : ℝ)..1, g s := by
      have hle_pt : ∀ s ∈ Icc (0 : ℝ) 1, g s * φ (z s) ≤ φ M * g s := fun s hs ↦ by
        rw [mul_comm (φ M)]
        exact mul_le_mul_of_nonneg_left
          (hφ.2.1 (hz_nonneg s hs.1) hM_pos.le (hz_le_M s hs)) (hg_nonneg s hs.1)
      have hMg_int : IntervalIntegrable (fun s ↦ φ M * g s) volume 0 1 :=
        ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le zero_le_one]
          exact continuousOn_const.mul (hg_cont.mono Icc_subset_Ici_self))
      have hm := intervalIntegral.integral_mono_on zero_le_one hint01 hMg_int hle_pt
      rwa [intervalIntegral.integral_const_mul] at hm
    have hint1t_le : |c₃| * (∫ s in (1 : ℝ)..t, g s * φ (z s)) ≤
        ∫ s in (1 : ℝ)..t, β s * φ (u s) := by
      rw [← intervalIntegral.integral_const_mul]
      have hβφ_cont : ContinuousOn (fun s ↦ β s * φ (u s)) (Icc 1 t) :=
        (hβ_cont.mono (Icc_subset_Icc_right ht.2)).mul
          (hφ.1.comp (hu_cont.mono (Icc_subset_Icc_right ht.2))
            fun s hs ↦ hu_nn s ⟨hs.1, hs.2.trans ht.2⟩)
      have hβφ_int : IntervalIntegrable (fun s ↦ β s * φ (u s)) volume 1 t :=
        ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht.1]; exact hβφ_cont)
      refine intervalIntegral.integral_mono_on ht.1 (hint1t.const_mul |c₃|)
        hβφ_int fun s hs ↦ ?_
      have hs_pos : 0 < s := zero_lt_one.trans_le hs.1
      have hsp_ge1 : 1 ≤ s ^ γ := Real.one_le_rpow hs.1 hγ
      have hφ_mul := hφ.mul_le
        (mul_nonneg (Real.rpow_nonneg hs_pos.le (-γ)) (hz_nonneg s hs_pos.le))
        hsp_ge1
      have hsp_eq : s ^ γ * (s ^ (-γ) * z s) = z s := by
        rw [← mul_assoc, ← Real.rpow_add hs_pos, add_neg_cancel, Real.rpow_zero, one_mul]
      rw [hsp_eq] at hφ_mul
      dsimp only [β, u]
      have hmul_g : g s * φ (z s) ≤ s ^ γ * g s * φ (s ^ (-γ) * z s) := by
        calc g s * φ (z s)
            ≤ g s * (s ^ γ * φ (s ^ (-γ) * z s)) :=
              mul_le_mul_of_nonneg_left hφ_mul (hg_nonneg s hs_pos.le)
          _ = s ^ γ * g s * φ (s ^ (-γ) * z s) := by ring
      calc |c₃| * (g s * φ (z s))
          ≤ |c₃| * (s ^ γ * g s * φ (s ^ (-γ) * z s)) :=
            mul_le_mul_of_nonneg_left hmul_g (abs_nonneg c₃)
        _ = |c₃| * s ^ γ * g s * φ (s ^ (-γ) * z s) := by ring
    calc t ^ (-γ) * z t
        ≤ c₁ * t ^ (-γ) + c₂ + c₃ * ∫ s in (0 : ℝ)..t, g s * φ (z s) := hmul_le
      _ ≤ |c₁| + |c₂| + |c₃| * ((∫ s in (0 : ℝ)..1, g s * φ (z s)) +
            (∫ s in (1 : ℝ)..t, g s * φ (z s))) := by
          rw [← hadj]; linarith
      _ = |c₁| + |c₂| + |c₃| * (∫ s in (0 : ℝ)..1, g s * φ (z s)) +
            |c₃| * (∫ s in (1 : ℝ)..t, g s * φ (z s)) := by ring
      _ ≤ |c₁| + |c₂| + |c₃| * (φ M * ∫ s in (0 : ℝ)..1, g s) +
            ∫ s in (1 : ℝ)..t, β s * φ (u s) :=
          add_le_add
            (add_le_add_right (mul_le_mul_of_nonneg_left hint01_le (abs_nonneg c₃)) _)
            hint1t_le
      _ = A + ∫ s in (1 : ℝ)..t, β s * φ (u s) := by dsimp only [A]; ring
  obtain ⟨hAV, hV_bound⟩ := ODE.bihari_lasalle_add_integral
    hu_cont hu_nn hβ_cont hβ_nn hA_pos hξ₀ hφ.1 hφ.2.1 hφ.2.2.1 hu_le τ ⟨hτ1, le_rfl⟩
  have hβ_int : (∫ s in (1 : ℝ)..τ, β s) = |c₃| * ∫ s in (1 : ℝ)..τ, s ^ γ * g s := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [β]; ring
  rw [hβ_int] at hV_bound
  have hτ_pos : 0 < τ := zero_lt_one.trans_le hτ1
  have hint1τ_nn : 0 ≤ |c₃| * ∫ s in (1 : ℝ)..τ, s ^ γ * g s :=
    mul_nonneg (abs_nonneg c₃) (intervalIntegral.integral_nonneg hτ1
      fun s hs ↦ mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hs.1) _)
        (hg_nonneg s (zero_le_one.trans hs.1)))
  have hy_mem := mem_image_bihariPrimitive_of_tendsto_of_le hξ₀
    (hφ.1.mono Ioi_subset_Ici_self) hφ.2.2.1 (hφ.tendsto_bihariPrimitive_atTop hξ₀)
    hA_pos (le_add_of_nonneg_right hint1τ_nn)
  have hV_le := ODE.le_bihariInv_of_bihariPrimitive_le hξ₀
    (hφ.1.mono Ioi_subset_Ici_self) hφ.2.2.1 (hA_pos.trans_le hAV) hy_mem hV_bound
  have hu_le_inv : τ ^ (-γ) * z τ ≤
      ODE.bihariInv φ ξ₀ (ODE.bihariPrimitive φ ξ₀ A + |c₃| * ∫ s in (1 : ℝ)..τ, s ^ γ * g s) :=
    (hu_le τ ⟨hτ1, le_rfl⟩).trans hV_le
  have hmul := mul_le_mul_of_nonneg_left hu_le_inv (Real.rpow_nonneg hτ_pos.le γ)
  have hinv_pow : τ ^ γ * (τ ^ (-γ) * z τ) = z τ := by
    rw [← mul_assoc, ← Real.rpow_add hτ_pos, add_neg_cancel, Real.rpow_zero, one_mul]
  rwa [hinv_pow] at hmul

end BihariRpowGrowth

/-! ### 3. Grönwall-Type Inequality for Class $M$ -/

section GronwallClassM

private lemma InClassM.intervalIntegrable_add_const {F : ℝ → ℝ → ℝ} (hF : InClassM F)
    {c d T : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hT : 0 ≤ T)
    (hFc : IntervalIntegrable (fun s ↦ F s c) volume 0 T) :
    IntervalIntegrable (fun s ↦ F s (c + d)) volume 0 T := by
  have hF0 : IntervalIntegrable (fun s ↦ F s 0) volume 0 T :=
    hF.intervalIntegrable_zero_of_intervalIntegrable hc hT hFc
  exact hF.intervalIntegrable_comp hT continuousOn_const (fun _ _ ↦ add_nonneg hc hd) hF0

/-- Grönwall-type exponential bound for inequalities involving functions in class $M$ with
strictly positive constants $c_1, c_2, c_3, c_4 > 0$. -/
theorem gronwall_classM_bound {z h : ℝ → ℝ} {F₁ F₂ : ℝ → ℝ → ℝ} {γ c₁ c₂ c₃ c₄ : ℝ}
    (hz_cont : ContinuousOn z (Ici 0)) (hz_nonneg : ∀ τ ≥ 0, 0 ≤ z τ)
    (hh_cont : ContinuousOn h (Ici 0)) (hh_nonneg : ∀ τ ≥ 0, 0 ≤ h τ)
    (hF₁ : InClassM F₁) (hF₂ : InClassM F₂)
    (hF₁_int : ∀ T > 0, IntervalIntegrable (fun s ↦ F₁ s c₃) volume 0 T)
    (hF₂_int : ∀ T > 0, IntervalIntegrable (fun s ↦ F₂ s c₄) volume 0 T)
    (hγ : 0 < γ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hc₄ : 0 < c₄)
    (hle : ∀ τ ≥ 0, z τ ≤ c₁ * τ ^ γ +
      c₂ * τ ^ γ * ∫ s in (0 : ℝ)..τ, (F₁ s (z s + c₃) + F₂ s (z s + c₄) + h s)) :
    ∀ τ > 0, z τ ≤ τ ^ γ *
      ((c₁ + c₂ * ∫ s in (0 : ℝ)..τ, (F₁ s c₃ + F₂ s c₄ + h s)) *
        Real.exp (c₂ * ∫ s in (0 : ℝ)..τ, s ^ γ * (hF₁.lipWeight s + hF₂.lipWeight s))) := by
  intro τ hτ
  have hF₁_0 : IntervalIntegrable (fun s ↦ F₁ s 0) volume 0 τ :=
    hF₁.intervalIntegrable_zero_of_intervalIntegrable hc₃.le hτ.le (hF₁_int τ hτ)
  have hF₂_0 : IntervalIntegrable (fun s ↦ F₂ s 0) volume 0 τ :=
    hF₂.intervalIntegrable_zero_of_intervalIntegrable hc₄.le hτ.le (hF₂_int τ hτ)
  have hF₁_comp : IntervalIntegrable (fun s ↦ F₁ s (z s + c₃)) volume 0 τ :=
    hF₁.intervalIntegrable_comp hτ.le ((hz_cont.mono Icc_subset_Ici_self).add continuousOn_const)
      (fun s hs ↦ add_nonneg (hz_nonneg s hs.1) hc₃.le) hF₁_0
  have hF₂_comp : IntervalIntegrable (fun s ↦ F₂ s (z s + c₄)) volume 0 τ :=
    hF₂.intervalIntegrable_comp hτ.le ((hz_cont.mono Icc_subset_Ici_self).add continuousOn_const)
      (fun s hs ↦ add_nonneg (hz_nonneg s hs.1) hc₄.le) hF₂_0
  have hh_int : IntervalIntegrable h volume 0 τ :=
    ContinuousOn.intervalIntegrable
      (by rw [uIcc_of_le hτ.le]; exact hh_cont.mono Icc_subset_Ici_self)
  have hsum_comp_int :
      IntervalIntegrable (fun s ↦ F₁ s (z s + c₃) + F₂ s (z s + c₄) + h s) volume 0 τ :=
    (hF₁_comp.add hF₂_comp).add hh_int
  have hsum_c_int : IntervalIntegrable (fun s ↦ F₁ s c₃ + F₂ s c₄ + h s) volume 0 τ :=
    ((hF₁_int τ hτ).add (hF₂_int τ hτ)).add hh_int
  let U : ℝ → ℝ := fun t ↦
    c₁ + c₂ * ∫ s in (0 : ℝ)..t, (F₁ s (z s + c₃) + F₂ s (z s + c₄) + h s)
  let α : ℝ → ℝ := fun t ↦ c₁ + c₂ * ∫ s in (0 : ℝ)..t, (F₁ s c₃ + F₂ s c₄ + h s)
  let β : ℝ → ℝ := fun s ↦ c₂ * s ^ γ * (hF₁.lipWeight s + hF₂.lipWeight s)
  have hU_cont : ContinuousOn U (Icc 0 τ) := by
    have hint_icc : IntegrableOn (fun s ↦ F₁ s (z s + c₃) + F₂ s (z s + c₄) + h s)
        [[0, τ]] volume := by
      rw [uIcc_of_le hτ.le]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.le).mp hsum_comp_int
    rw [← uIcc_of_le hτ.le]
    exact continuousOn_const.add
      (continuousOn_const.mul (intervalIntegral.continuousOn_primitive_interval hint_icc))
  have hα_cont : ContinuousOn α (Icc 0 τ) := by
    have hint_icc : IntegrableOn (fun s ↦ F₁ s c₃ + F₂ s c₄ + h s) [[0, τ]] volume := by
      rw [uIcc_of_le hτ.le]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.le).mp hsum_c_int
    rw [← uIcc_of_le hτ.le]
    exact continuousOn_const.add
      (continuousOn_const.mul (intervalIntegral.continuousOn_primitive_interval hint_icc))
  have hα_mono : MonotoneOn α (Icc 0 τ) := by
    intro t₁ ht₁ t₂ ht₂ ht12
    have hsub : uIcc t₁ t₂ ⊆ uIcc 0 τ := by
      rw [uIcc_of_le ht12, uIcc_of_le hτ.le]
      exact Icc_subset_Icc ht₁.1 ht₂.2
    have hint_nn : 0 ≤ ∫ s in t₁..t₂, (F₁ s c₃ + F₂ s c₄ + h s) := by
      rw [intervalIntegral.integral_of_le ht12, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
      have hs_pos : 0 < s := ht₁.1.trans_lt hs.1
      exact add_nonneg (add_nonneg (hF₁.1 s hs_pos c₃ hc₃.le) (hF₂.1 s hs_pos c₄ hc₄.le))
        (hh_nonneg s hs_pos.le)
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hsum_c_int.mono_set (by
        rw [uIcc_of_le ht₁.1, uIcc_of_le hτ.le]
        exact Icc_subset_Icc_right ht₁.2))
      (hsum_c_int.mono_set hsub)
    dsimp only [α]
    nlinarith
  have hβ_cont : ContinuousOn β (Icc 0 τ) :=
    (continuousOn_const.mul ((continuousOn_id (s := Icc 0 τ)).rpow_const
      fun _ _ ↦ Or.inr hγ.le)).mul
      (((continuousOn_lipWeight hF₁).mono Icc_subset_Ici_self).add
        ((continuousOn_lipWeight hF₂).mono Icc_subset_Ici_self))
  have hβ_nn : ∀ s ∈ Icc 0 τ, 0 ≤ β s := fun s hs ↦
    mul_nonneg (mul_nonneg hc₂.le (Real.rpow_nonneg hs.1 γ))
      (add_nonneg (lipWeight_nonneg hF₁ hs.1) (lipWeight_nonneg hF₂ hs.1))
  have hU_le : ∀ t ∈ Icc 0 τ, U t ≤ α t + ∫ s in (0 : ℝ)..t, β s * U s := by
    intro t ht
    have hsub : uIcc 0 t ⊆ uIcc 0 τ := by
      rw [uIcc_of_le ht.1, uIcc_of_le hτ.le]
      exact Icc_subset_Icc_right ht.2
    have hcomp_t :
        IntervalIntegrable (fun s ↦ F₁ s (z s + c₃) + F₂ s (z s + c₄) + h s) volume 0 t :=
      hsum_comp_int.mono_set hsub
    have hc_t : IntervalIntegrable (fun s ↦ F₁ s c₃ + F₂ s c₄ + h s) volume 0 t :=
      hsum_c_int.mono_set hsub
    have hcongr_rhs : (∫ s in (0 : ℝ)..t, β s * U s) =
        c₂ * ∫ s in (0 : ℝ)..t, s ^ γ * (hF₁.lipWeight s + hF₂.lipWeight s) * U s := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [β]; ring
    have hβU_integrable :
        IntervalIntegrable (fun s ↦ s ^ γ * (hF₁.lipWeight s + hF₂.lipWeight s) * U s)
          volume 0 t := by
      have hcont_fn : ContinuousOn
          (fun s ↦ s ^ γ * (hF₁.lipWeight s + hF₂.lipWeight s) * U s) (Icc 0 t) :=
        ((((continuousOn_id (s := Icc 0 t)).rpow_const fun _ _ ↦ Or.inr hγ.le).mul
          (((continuousOn_lipWeight hF₁).mono Icc_subset_Ici_self).add
            ((continuousOn_lipWeight hF₂).mono Icc_subset_Ici_self)))).mul
          (hU_cont.mono (Icc_subset_Icc_right ht.2))
      exact ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht.1]; exact hcont_fn)
    have hint_mono :
        (∫ s in (0 : ℝ)..t, (F₁ s (z s + c₃) + F₂ s (z s + c₄) + h s)) ≤
          ∫ s in (0 : ℝ)..t, ((F₁ s c₃ + F₂ s c₄ + h s) +
            s ^ γ * (hF₁.lipWeight s + hF₂.lipWeight s) * U s) := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mp hcomp_t)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mp (hc_t.add hβU_integrable))
        measurableSet_Ioo fun s hs ↦ ?_
      have hs_pos : 0 < s := hs.1
      have hsp1 := (lipWeight_spec hF₁ s hs_pos c₃ (z s + c₃) hc₃.le
        (le_add_of_nonneg_left (hz_nonneg s hs_pos.le))).2
      have hsp2 := (lipWeight_spec hF₂ s hs_pos c₄ (z s + c₄) hc₄.le
        (le_add_of_nonneg_left (hz_nonneg s hs_pos.le))).2
      have hzs : z s ≤ s ^ γ * U s := by
        have hz_eq := hle s hs_pos.le
        dsimp only [U]
        linarith
      have hF₁_le : F₁ s (z s + c₃) ≤ F₁ s c₃ + hF₁.lipWeight s * (s ^ γ * U s) := by
        have h1 : hF₁.lipWeight s * (z s + c₃ - c₃) ≤ hF₁.lipWeight s * (s ^ γ * U s) := by
          rw [add_sub_cancel_right]
          exact mul_le_mul_of_nonneg_left hzs (lipWeight_nonneg hF₁ hs_pos.le)
        linarith
      have hF₂_le : F₂ s (z s + c₄) ≤ F₂ s c₄ + hF₂.lipWeight s * (s ^ γ * U s) := by
        have h2 : hF₂.lipWeight s * (z s + c₄ - c₄) ≤ hF₂.lipWeight s * (s ^ γ * U s) := by
          rw [add_sub_cancel_right]
          exact mul_le_mul_of_nonneg_left hzs (lipWeight_nonneg hF₂ hs_pos.le)
        linarith
      linarith
    rw [intervalIntegral.integral_add hc_t hβU_integrable] at hint_mono
    rw [hcongr_rhs]
    dsimp only [U, α]
    nlinarith
  have hc_pos : 0 < α τ := by
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..τ, (F₁ s c₃ + F₂ s c₄ + h s) := by
      rw [intervalIntegral.integral_of_le hτ.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
      exact add_nonneg (add_nonneg (hF₁.1 s hs.1 c₃ hc₃.le) (hF₂.1 s hs.1 c₄ hc₄.le))
        (hh_nonneg s hs.1.le)
    dsimp only [α]
    nlinarith
  have hU_nn : ∀ t ∈ Icc 0 τ, 0 ≤ U t := by
    intro t ht
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, (F₁ s (z s + c₃) + F₂ s (z s + c₄) + h s) := by
      rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
      exact add_nonneg
        (add_nonneg (hF₁.1 s hs.1 (z s + c₃) (add_nonneg (hz_nonneg s hs.1.le) hc₃.le))
          (hF₂.1 s hs.1 (z s + c₄) (add_nonneg (hz_nonneg s hs.1.le) hc₄.le)))
        (hh_nonneg s hs.1.le)
    dsimp only [U]
    nlinarith
  have hU_le_const : ∀ t ∈ Icc 0 τ, U t ≤ α τ + ∫ s in (0 : ℝ)..t, β s * id (U s) :=
    fun t ht ↦ (hU_le t ht).trans
      (add_le_add_left (hα_mono ht ⟨hτ.le, le_rfl⟩ ht.2) (∫ s in (0 : ℝ)..t, β s * U s))
  obtain ⟨hV_ge, hV_bound⟩ := ODE.bihari_lasalle_add_integral hU_cont hU_nn hβ_cont hβ_nn
    hc_pos zero_lt_one continuousOn_id monotoneOn_id (fun _ hr ↦ hr) hU_le_const
    τ ⟨hτ.le, le_rfl⟩
  have hV_pos : 0 < α τ + ∫ s in (0 : ℝ)..τ, β s * id (U s) := hc_pos.trans_le hV_ge
  have hprim_V : ODE.bihariPrimitive id 1 (α τ + ∫ s in (0 : ℝ)..τ, β s * id (U s)) =
      Real.log (α τ + ∫ s in (0 : ℝ)..τ, β s * id (U s)) := by
    rw [ODE.bihariPrimitive_def]
    exact (integral_inv_of_pos zero_lt_one hV_pos).trans (by rw [div_one])
  have hprim_α : ODE.bihariPrimitive id 1 (α τ) = Real.log (α τ) := by
    rw [ODE.bihariPrimitive_def]
    exact (integral_inv_of_pos zero_lt_one hc_pos).trans (by rw [div_one])
  rw [hprim_V, hprim_α, ← Real.log_exp (∫ s in (0 : ℝ)..τ, β s),
    ← Real.log_mul hc_pos.ne' (Real.exp_pos _).ne',
    Real.log_le_log_iff hV_pos (mul_pos hc_pos (Real.exp_pos _))] at hV_bound
  have hU_τ : U τ ≤ α τ * Real.exp (∫ s in (0 : ℝ)..τ, β s) :=
    (hU_le_const τ ⟨hτ.le, le_rfl⟩).trans hV_bound
  have hβ_int : (∫ s in (0 : ℝ)..τ, β s) =
      c₂ * ∫ s in (0 : ℝ)..τ, s ^ γ * (hF₁.lipWeight s + hF₂.lipWeight s) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [β]; ring
  rw [hβ_int] at hU_τ
  have hz_τ : z τ ≤ τ ^ γ * U τ := by
    have hz_eq := hle τ hτ.le
    dsimp only [U]
    linarith
  exact hz_τ.trans (mul_le_mul_of_nonneg_left hU_τ (Real.rpow_nonneg hτ.le γ))

/-- Grönwall-type exponential bound for inequalities involving functions in class $M$ with
nonnegative constants $c_1, c_3, c_4 \ge 0$ and $c_2 > 0$. -/
theorem gronwall_classM_bound_nonneg {z h : ℝ → ℝ} {F₁ F₂ : ℝ → ℝ → ℝ} {γ c₁ c₂ c₃ c₄ : ℝ}
    (hz_cont : ContinuousOn z (Ici 0)) (hz_nonneg : ∀ τ ≥ 0, 0 ≤ z τ)
    (hh_cont : ContinuousOn h (Ici 0)) (hh_nonneg : ∀ τ ≥ 0, 0 ≤ h τ)
    (hF₁ : InClassM F₁) (hF₂ : InClassM F₂)
    (hF₁_int : ∀ T > 0, IntervalIntegrable (fun s ↦ F₁ s c₃) volume 0 T)
    (hF₂_int : ∀ T > 0, IntervalIntegrable (fun s ↦ F₂ s c₄) volume 0 T)
    (hγ : 0 < γ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 < c₂) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄)
    (hle : ∀ τ ≥ 0, z τ ≤ c₁ * τ ^ γ +
      c₂ * τ ^ γ * ∫ s in (0 : ℝ)..τ, (F₁ s (z s + c₃) + F₂ s (z s + c₄) + h s)) :
    ∀ τ > 0, z τ ≤ τ ^ γ *
      ((c₁ + c₂ * ∫ s in (0 : ℝ)..τ, (F₁ s c₃ + F₂ s c₄ + h s)) *
        Real.exp (c₂ * ∫ s in (0 : ℝ)..τ, s ^ γ * (hF₁.lipWeight s + hF₂.lipWeight s))) := by
  intro τ hτ
  let I₀ : ℝ := ∫ s in (0 : ℝ)..τ, (F₁ s c₃ + F₂ s c₄ + h s)
  let L₀ : ℝ := ∫ s in (0 : ℝ)..τ, (hF₁.lipWeight s + hF₂.lipWeight s)
  let E₁ : ℝ := Real.exp (c₂ * ∫ s in (0 : ℝ)..τ, s ^ γ * (hF₁.lipWeight s + hF₂.lipWeight s))
  have hh_int : IntervalIntegrable h volume 0 τ :=
    ContinuousOn.intervalIntegrable
      (by rw [uIcc_of_le hτ.le]; exact hh_cont.mono Icc_subset_Ici_self)
  have hL_int : IntervalIntegrable (fun s ↦ hF₁.lipWeight s + hF₂.lipWeight s) volume 0 τ :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hτ.le]
      exact ((continuousOn_lipWeight hF₁).mono Icc_subset_Ici_self).add
        ((continuousOn_lipWeight hF₂).mono Icc_subset_Ici_self))
  have hsum_c_int : IntervalIntegrable (fun s ↦ F₁ s c₃ + F₂ s c₄ + h s) volume 0 τ :=
    ((hF₁_int τ hτ).add (hF₂_int τ hτ)).add hh_int
  have hbound_eps : ∀ ε > 0, z τ ≤ τ ^ γ * ((c₁ + ε + c₂ * (I₀ + ε * L₀)) * E₁) := by
    intro ε hε
    have hF₁_eps : ∀ T > 0, IntervalIntegrable (fun s ↦ F₁ s (c₃ + ε)) volume 0 T :=
      fun T hT ↦ hF₁.intervalIntegrable_add_const hc₃ hε.le hT.le (hF₁_int T hT)
    have hF₂_eps : ∀ T > 0, IntervalIntegrable (fun s ↦ F₂ s (c₄ + ε)) volume 0 T :=
      fun T hT ↦ hF₂.intervalIntegrable_add_const hc₄ hε.le hT.le (hF₂_int T hT)
    have hle_eps : ∀ t ≥ 0, z t ≤ (c₁ + ε) * t ^ γ +
        c₂ * t ^ γ * ∫ s in (0 : ℝ)..t, (F₁ s (z s + (c₃ + ε)) + F₂ s (z s + (c₄ + ε)) + h s) := by
      intro t ht
      have hc1_le : c₁ * t ^ γ ≤ (c₁ + ε) * t ^ γ :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg ht γ)
      rcases ht.eq_or_lt with rfl | ht_pos
      · have hz0 : z 0 ≤ c₁ * 0 ^ γ := by simpa using hle 0 le_rfl
        simpa using hz0.trans hc1_le
      have hF₁_t0 : IntervalIntegrable (fun s ↦ F₁ s 0) volume 0 t :=
        hF₁.intervalIntegrable_zero_of_intervalIntegrable hc₃ ht (hF₁_int t ht_pos)
      have hF₂_t0 : IntervalIntegrable (fun s ↦ F₂ s 0) volume 0 t :=
        hF₂.intervalIntegrable_zero_of_intervalIntegrable hc₄ ht (hF₂_int t ht_pos)
      have hh_t : IntervalIntegrable h volume 0 t :=
        ContinuousOn.intervalIntegrable
          (by rw [uIcc_of_le ht]; exact hh_cont.mono Icc_subset_Ici_self)
      have hz_cc : ContinuousOn z (Icc 0 t) := hz_cont.mono Icc_subset_Ici_self
      have hint_t1 :
          IntervalIntegrable (fun s ↦ F₁ s (z s + c₃) + F₂ s (z s + c₄) + h s) volume 0 t :=
        ((hF₁.intervalIntegrable_comp ht (hz_cc.add continuousOn_const)
          (fun s hs ↦ add_nonneg (hz_nonneg s hs.1) hc₃) hF₁_t0).add
          (hF₂.intervalIntegrable_comp ht (hz_cc.add continuousOn_const)
            (fun s hs ↦ add_nonneg (hz_nonneg s hs.1) hc₄) hF₂_t0)).add hh_t
      have hint_t2 : IntervalIntegrable
          (fun s ↦ F₁ s (z s + (c₃ + ε)) + F₂ s (z s + (c₄ + ε)) + h s) volume 0 t :=
        ((hF₁.intervalIntegrable_comp ht (hz_cc.add continuousOn_const)
          (fun s hs ↦ add_nonneg (hz_nonneg s hs.1) (add_nonneg hc₃ hε.le)) hF₁_t0).add
          (hF₂.intervalIntegrable_comp ht (hz_cc.add continuousOn_const)
            (fun s hs ↦ add_nonneg (hz_nonneg s hs.1) (add_nonneg hc₄ hε.le)) hF₂_t0)).add hh_t
      have hint_mono :
          (∫ s in (0 : ℝ)..t, (F₁ s (z s + c₃) + F₂ s (z s + c₄) + h s)) ≤
            ∫ s in (0 : ℝ)..t, (F₁ s (z s + (c₃ + ε)) + F₂ s (z s + (c₄ + ε)) + h s) := by
        rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_mono_on
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp hint_t1)
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp hint_t2)
          measurableSet_Ioo fun s hs ↦ ?_
        have h1 := hF₁.mono_right hs.1 (add_nonneg (hz_nonneg s hs.1.le) hc₃)
          ((le_add_of_nonneg_right hε.le).trans_eq (add_assoc (z s) c₃ ε))
        have h2 := hF₂.mono_right hs.1 (add_nonneg (hz_nonneg s hs.1.le) hc₄)
          ((le_add_of_nonneg_right hε.le).trans_eq (add_assoc (z s) c₄ ε))
        linarith
      have hmul_int := mul_le_mul_of_nonneg_left hint_mono
        (mul_nonneg hc₂.le (Real.rpow_nonneg ht γ))
      linarith [hle t ht]
    have hgron := gronwall_classM_bound hz_cont hz_nonneg hh_cont hh_nonneg hF₁ hF₂
      hF₁_eps hF₂_eps hγ (by linarith) hc₂ (by linarith) (by linarith) hle_eps τ hτ
    have hint_eps_le :
        (∫ s in (0 : ℝ)..τ, (F₁ s (c₃ + ε) + F₂ s (c₄ + ε) + h s)) ≤ I₀ + ε * L₀ := by
      have hcomb_int : IntervalIntegrable
          (fun s ↦ (F₁ s c₃ + F₂ s c₄ + h s) + ε * (hF₁.lipWeight s + hF₂.lipWeight s))
          volume 0 τ :=
        hsum_c_int.add (hL_int.const_mul ε)
      have hint_sum_eps :
          IntervalIntegrable (fun s ↦ F₁ s (c₃ + ε) + F₂ s (c₄ + ε) + h s) volume 0 τ :=
        ((hF₁_eps τ hτ).add (hF₂_eps τ hτ)).add hh_int
      have hm : (∫ s in (0 : ℝ)..τ, (F₁ s (c₃ + ε) + F₂ s (c₄ + ε) + h s)) ≤
          ∫ s in (0 : ℝ)..τ,
            ((F₁ s c₃ + F₂ s c₄ + h s) + ε * (hF₁.lipWeight s + hF₂.lipWeight s)) := by
        rw [intervalIntegral.integral_of_le hτ.le, intervalIntegral.integral_of_le hτ.le,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_mono_on
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hτ.le).mp hint_sum_eps)
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hτ.le).mp hcomb_int)
          measurableSet_Ioo fun s hs ↦ ?_
        have h1 := (lipWeight_spec hF₁ s hs.1 c₃ (c₃ + ε) hc₃ (by linarith)).2
        have h2 := (lipWeight_spec hF₂ s hs.1 c₄ (c₄ + ε) hc₄ (by linarith)).2
        rw [add_sub_cancel_left] at h1 h2
        linarith
      rw [intervalIntegral.integral_add hsum_c_int (hL_int.const_mul ε),
        intervalIntegral.integral_const_mul] at hm
      exact hm
    have hcoeff_le : c₁ + ε + c₂ * ∫ s in (0 : ℝ)..τ, (F₁ s (c₃ + ε) + F₂ s (c₄ + ε) + h s) ≤
        c₁ + ε + c₂ * (I₀ + ε * L₀) := by
      linarith [mul_le_mul_of_nonneg_left hint_eps_le hc₂.le]
    exact hgron.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hcoeff_le (Real.exp_pos _).le) (Real.rpow_nonneg hτ.le γ))
  have hlim : Tendsto (fun ε : ℝ ↦ τ ^ γ * ((c₁ + ε + c₂ * (I₀ + ε * L₀)) * E₁))
      (𝓝[>] 0) (𝓝 (τ ^ γ * ((c₁ + c₂ * I₀) * E₁))) := by
    have h_aff : Tendsto (fun ε : ℝ ↦ τ ^ γ * ((c₁ + ε + c₂ * (I₀ + ε * L₀)) * E₁))
        (𝓝 0) (𝓝 (τ ^ γ * ((c₁ + 0 + c₂ * (I₀ + 0 * L₀)) * E₁))) :=
      (((tendsto_const_nhds.add tendsto_id).add
        (tendsto_const_nhds.mul (tendsto_const_nhds.add
          (tendsto_id.mul tendsto_const_nhds)))).mul tendsto_const_nhds).const_mul (τ ^ γ)
    simpa only [add_zero, zero_mul] using h_aff.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hbound_eps)

end GronwallClassM

/-! ### 4. Hölder Conjugate Exponent Equivalence -/

section HolderEquivalence

/-- Equivalence $p(\alpha - 1) + 1 > 0 \iff q\alpha > 1$ for Hölder conjugate exponents
$1 / p + 1 / q = 1$ with $p, q > 1$ and $\alpha > 0$. -/
theorem holderConjugate_mul_sub_one_add_one_pos_iff {p q α : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1) (hα : 0 < α) :
    0 < p * (α - 1) + 1 ↔ 1 < q * α := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hpα : 0 < p * α := mul_pos hp_pos hα
  have hqα : 0 < q * α := mul_pos hq_pos hα
  have hpq_mul : p * q = p + q := by
    have h1 : (p + q) / (p * q) = 1 := by
      calc (p + q) / (p * q) = 1 / q + 1 / p := by field_simp
        _ = 1 := by rw [add_comm, hpq]
    exact ((div_eq_one_iff_eq (mul_pos hp_pos hq_pos).ne').mp h1).symm
  have heq : (p * (α - 1) + 1) / (p * α) = (q * α - 1) / (q * α) := by
    have hid : q * (p * (α - 1) + 1) = p * (q * α - 1) := by
      calc q * (p * (α - 1) + 1)
          = (p * q) * α - (p * q - q) := by ring
        _ = (p * q) * α - p := by rw [hpq_mul, add_sub_cancel_right]
        _ = p * (q * α - 1) := by ring
    field_simp [hp_pos.ne', hq_pos.ne', hα.ne']
    linarith
  rw [← div_pos_iff_of_pos_right hpα, heq, div_pos_iff_of_pos_right hqα, sub_pos]

end HolderEquivalence

/-! ### 5. Hölder–Beta Fractional Kernel Inequality (Repaired) -/

section HolderBeta

private lemma memLp_of_integrable_norm_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {p : ℝ} (hp : 0 < p) (hf_meas : AEStronglyMeasurable f μ)
    (hf_int : Integrable (fun x ↦ ‖f x‖ ^ p) μ) :
    MemLp f (ENNReal.ofReal p) μ := by
  have hq0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  have h1 : MemLp (fun x ↦ ‖f x‖ ^ (ENNReal.ofReal p).toReal)
      (ENNReal.ofReal p / ENNReal.ofReal p) μ := by
    rw [ENNReal.div_self hq0 ENNReal.ofReal_ne_top, memLp_one_iff_integrable]
    simpa only [ENNReal.toReal_ofReal hp.le] using hf_int
  exact (memLp_norm_rpow_iff hf_meas hq0 ENNReal.ofReal_ne_top).mp h1

/-- Sharp repaired Hölder–Beta integral inequality: for conjugate exponents `1 / p + 1 / r = 1`
with `r > 1`, parameters `υ > 1 / r` and `λ + 1 > 1 / r`, nonnegative continuous `g` on `[0, ∞)`,
and `τ > 0`,
`∫ 0..τ (τ - s)^(υ - 1) s^λ g(s) ds ≤ K_{p(υ - 1) + 1, pλ}^(1 / p) τ^(υ + λ - 1 / r)
  (∫ 0..τ g(s)^r ds)^(1 / r)`. -/
theorem integral_sub_rpow_mul_rpow_mul_le {υ lam r p τ : ℝ} {g : ℝ → ℝ}
    (hr : 1 < r) (hpr : 1 / p + 1 / r = 1) (hυ : 1 / r < υ) (hlam : 1 / r < lam + 1)
    (hg_cont : ContinuousOn g (Ici 0)) (hg_nonneg : ∀ s ≥ 0, 0 ≤ g s) (hτ : 0 < τ) :
    (∫ s in (0 : ℝ)..τ, (τ - s) ^ (υ - 1) * s ^ lam * g s) ≤
      ((Real.Gamma (p * lam + 1) * Real.Gamma (p * (υ - 1) + 1)) /
        Real.Gamma (p * lam + p * (υ - 1) + 2)) ^ (1 / p) *
        τ ^ (υ + lam - 1 / r) * (∫ s in (0 : ℝ)..τ, g s ^ r) ^ (1 / r) := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hp_gt : 1 < p := by
    have h1p : p⁻¹ = 1 - r⁻¹ := by simpa only [one_div] using eq_sub_of_add_eq hpr
    have h1p_pos : 0 < p⁻¹ := by rw [h1p, sub_pos, inv_lt_one_iff₀]; exact Or.inr hr
    have h1p_lt : p⁻¹ < 1 := by rw [h1p, sub_lt_self_iff]; exact inv_pos.mpr hr_pos
    have hinv : 1 < (p⁻¹)⁻¹ := (one_lt_inv₀ h1p_pos).mpr h1p_lt
    simpa only [inv_inv] using hinv
  have hp_pos : 0 < p := zero_lt_one.trans hp_gt
  have hp_conj : p.HolderConjugate r :=
    Real.holderConjugate_iff.mpr ⟨hp_gt, by simpa only [one_div] using hpr⟩
  have hpr_mul : p * (1 / r) = p - 1 := by
    have h1r : 1 / r = 1 - 1 / p := eq_sub_of_add_eq' hpr
    rw [h1r, mul_sub, mul_one, mul_one_div_cancel hp_pos.ne']
  have hυ_p : 0 < p * (υ - 1) + 1 := by nlinarith
  have hlam_p : 0 < p * lam + 1 := by nlinarith
  let μ : Measure ℝ := volume.restrict (Ioo 0 τ)
  let f₁ : ℝ → ℝ := fun s ↦ (τ - s) ^ (υ - 1) * s ^ lam
  have hf₁_nn : ∀ s ∈ Ioo 0 τ, 0 ≤ f₁ s := fun s hs ↦
    mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) (Real.rpow_nonneg hs.1.le _)
  have hg_nn : ∀ s ∈ Ioo 0 τ, 0 ≤ g s := fun s hs ↦ hg_nonneg s hs.1.le
  have hf₁_cont : ContinuousOn f₁ (Ioo 0 τ) :=
    (((continuousOn_const (s := Ioo 0 τ)).sub continuousOn_id).rpow_const
      fun s hs ↦ Or.inl (sub_pos.mpr hs.2).ne').mul
      ((continuousOn_id (s := Ioo 0 τ)).rpow_const fun s hs ↦ Or.inl hs.1.ne')
  have hf₁_meas : AEStronglyMeasurable f₁ μ :=
    hf₁_cont.aestronglyMeasurable measurableSet_Ioo
  have hf₁_norm_int : Integrable (fun s ↦ ‖f₁ s‖ ^ p) μ := by
    have h0 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hτ.le).mp
      (intervalIntegrable_sub_rpow_mul_sub_rpow hlam_p hυ_p hτ.le)
    refine h0.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
    have hts : 0 < τ - s := sub_pos.mpr hs.2
    rw [Real.norm_of_nonneg (hf₁_nn s hs)]
    dsimp only [f₁]
    rw [Real.mul_rpow (Real.rpow_nonneg hts.le _) (Real.rpow_nonneg hs.1.le _),
      ← Real.rpow_mul hts.le, ← Real.rpow_mul hs.1.le, sub_zero, add_sub_cancel_right,
      add_sub_cancel_right, mul_comm (υ - 1) p, mul_comm lam p, mul_comm (s ^ _)]
  have hf₁_memLp : MemLp f₁ (ENNReal.ofReal p) μ :=
    memLp_of_integrable_norm_rpow hp_pos hf₁_meas hf₁_norm_int
  have hg_cont_cc : ContinuousOn g (Icc 0 τ) := hg_cont.mono Icc_subset_Ici_self
  have hg_meas : AEStronglyMeasurable g μ :=
    (hg_cont_cc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hgr_int : Integrable (fun s ↦ g s ^ r) μ :=
    (hg_cont_cc.rpow_const fun _ _ ↦ Or.inr hr_pos.le).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hg_norm_int : Integrable (fun s ↦ ‖g s‖ ^ r) μ :=
    hgr_int.congr (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
      dsimp only; rw [Real.norm_of_nonneg (hg_nn s hs)])
  have hg_memLp : MemLp g (ENNReal.ofReal r) μ :=
    memLp_of_integrable_norm_rpow hr_pos hg_meas hg_norm_int
  have h_holder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hp_conj
    (ae_restrict_of_forall_mem measurableSet_Ioo hf₁_nn)
    (ae_restrict_of_forall_mem measurableSet_Ioo hg_nn) hf₁_memLp hg_memLp
  have hGυ : 0 < Real.Gamma (p * (υ - 1) + 1) := Real.Gamma_pos_of_pos hυ_p
  have hGlam : 0 < Real.Gamma (p * lam + 1) := Real.Gamma_pos_of_pos hlam_p
  have hGsum : 0 < Real.Gamma (p * lam + p * (υ - 1) + 2) :=
    Real.Gamma_pos_of_pos (by linarith)
  have hscale_eq : ∀ u ∈ Ioo (0 : ℝ) 1,
      τ ^ (p * (υ - 1) + p * lam) *
        (u ^ ((p * lam + 1) - 1) * (1 - u) ^ ((p * (υ - 1) + 1) - 1)) =
      (τ - τ * u) ^ (p * (υ - 1)) * (τ * u) ^ (p * lam) := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
    rw [add_sub_cancel_right, add_sub_cancel_right,
      show τ - τ * u = τ * (1 - u) by ring,
      Real.mul_rpow hτ.le hu1.le, Real.mul_rpow hτ.le hu0.le,
      Real.rpow_add hτ]
    ring
  have hint_f₁p : (∫ s in Ioo 0 τ, f₁ s ^ p) =
      (Real.Gamma (p * lam + 1) * Real.Gamma (p * (υ - 1) + 1) /
        Real.Gamma (p * lam + p * (υ - 1) + 2)) * τ ^ (p * (υ + lam - 1 / r)) := by
    have hcongr1 : (∫ s in Ioo 0 τ, f₁ s ^ p) =
        ∫ s in (0 : ℝ)..τ, (τ - s) ^ (p * (υ - 1)) * s ^ (p * lam) := by
      rw [intervalIntegral.integral_of_le hτ.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hts : 0 < τ - s := sub_pos.mpr hs.2
      dsimp only [f₁]
      rw [Real.mul_rpow (Real.rpow_nonneg hts.le _) (Real.rpow_nonneg hs.1.le _),
        ← Real.rpow_mul hts.le, ← Real.rpow_mul hs.1.le, mul_comm (υ - 1) p, mul_comm lam p]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun s : ℝ ↦ (τ - s) ^ (p * (υ - 1)) * s ^ (p * lam)) (a := (0 : ℝ)) (b := 1) hτ.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
    have hsub_int : (∫ s in (0 : ℝ)..τ, (τ - s) ^ (p * (υ - 1)) * s ^ (p * lam)) =
        τ * ∫ u in (0 : ℝ)..1, (τ - τ * u) ^ (p * (υ - 1)) * (τ * u) ^ (p * lam) := by
      rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul]
    have hcongr2 : (∫ u in (0 : ℝ)..1, (τ - τ * u) ^ (p * (υ - 1)) * (τ * u) ^ (p * lam)) =
        τ ^ (p * (υ - 1) + p * lam) *
          ∫ u in (0 : ℝ)..1, u ^ ((p * lam + 1) - 1) * (1 - u) ^ ((p * (υ - 1) + 1) - 1) := by
      rw [← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ (hscale_eq u hu).symm
    rw [hcongr1, hsub_int, hcongr2, TauCeti.integral_rpow_mul_one_sub_rpow hlam_p hυ_p,
      ProbabilityTheory.beta]
    have hexp : 1 + (p * (υ - 1) + p * lam) = p * (υ + lam - 1 / r) := by
      calc 1 + (p * (υ - 1) + p * lam)
          = p * υ + p * lam - (p - 1) := by ring
        _ = p * υ + p * lam - p * (1 / r) := by rw [hpr_mul]
        _ = p * (υ + lam - 1 / r) := by ring
    have hτ_pow : τ * τ ^ (p * (υ - 1) + p * lam) = τ ^ (p * (υ + lam - 1 / r)) := by
      calc τ * τ ^ (p * (υ - 1) + p * lam)
          = τ ^ (1 : ℝ) * τ ^ (p * (υ - 1) + p * lam) := by rw [Real.rpow_one]
        _ = τ ^ (1 + (p * (υ - 1) + p * lam)) := by rw [← Real.rpow_add hτ]
        _ = τ ^ (p * (υ + lam - 1 / r)) := by rw [hexp]
    have hg_exp : (p * lam + 1) + (p * (υ - 1) + 1) = p * lam + p * (υ - 1) + 2 := by ring
    rw [hg_exp]
    calc τ * (τ ^ (p * (υ - 1) + p * lam) *
            (Real.Gamma (p * lam + 1) * Real.Gamma (p * (υ - 1) + 1) /
              Real.Gamma (p * lam + p * (υ - 1) + 2)))
        = (Real.Gamma (p * lam + 1) * Real.Gamma (p * (υ - 1) + 1) /
            Real.Gamma (p * lam + p * (υ - 1) + 2)) *
            (τ * τ ^ (p * (υ - 1) + p * lam)) := by ring
      _ = (Real.Gamma (p * lam + 1) * Real.Gamma (p * (υ - 1) + 1) /
            Real.Gamma (p * lam + p * (υ - 1) + 2)) * τ ^ (p * (υ + lam - 1 / r)) := by
          rw [hτ_pow]
  have h_beta_val : (∫ s in Ioo 0 τ, f₁ s ^ p) ^ (1 / p) =
      ((Real.Gamma (p * lam + 1) * Real.Gamma (p * (υ - 1) + 1)) /
        Real.Gamma (p * lam + p * (υ - 1) + 2)) ^ (1 / p) * τ ^ (υ + lam - 1 / r) := by
    rw [hint_f₁p, Real.mul_rpow (div_nonneg (mul_nonneg hGlam.le hGυ.le) hGsum.le)
        (Real.rpow_nonneg hτ.le _),
      ← Real.rpow_mul hτ.le, mul_comm (p * _), ← mul_assoc, one_div_mul_cancel hp_pos.ne', one_mul]
  rw [intervalIntegral.integral_of_le hτ.le, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hτ.le, integral_Ioc_eq_integral_Ioo]
  exact h_holder.trans_eq (by rw [h_beta_val])

end HolderBeta

/-! ### 6. Nonlinear Bihari-Type Power Inequality (Repaired) -/

section BihariRpowProd

private lemma add_rpow_le_two_rpow_sub_one_mul {a b q : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 1 ≤ q) :
    (a + b) ^ q ≤ 2 ^ (q - 1) * (a ^ q + b ^ q) := by
  have hconv := (convexOn_rpow hq).2 ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = (a + b) / 2 := by
    rw [smul_eq_mul, smul_eq_mul]; ring
  dsimp only at hconv
  rw [hmid, smul_eq_mul, smul_eq_mul, Real.div_rpow (add_nonneg ha hb) (by norm_num)] at hconv
  have h2q : 0 < (2 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) q
  have hmul := mul_le_mul_of_nonneg_left hconv h2q.le
  rw [mul_div_cancel₀ _ h2q.ne'] at hmul
  refine hmul.trans_eq ?_
  calc (2 : ℝ) ^ q * (1 / 2 * a ^ q + 1 / 2 * b ^ q)
      = ((2 : ℝ) ^ q * (2 : ℝ) ^ (-1 : ℝ)) * (a ^ q + b ^ q) := by norm_num; ring
    _ = (2 : ℝ) ^ (q - 1) * (a ^ q + b ^ q) := by
        rw [← Real.rpow_add (by norm_num), sub_eq_add_neg]

private lemma nonneg_of_continuousOn_pos_Ioi {φ : ℝ → ℝ}
    (hc : ContinuousOn φ (Ici 0)) (hp : ∀ r > 0, 0 < φ r) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ φ r := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · exact ge_of_tendsto ((hc 0 self_mem_Ici).mono Ioi_subset_Ici_self)
      (eventually_nhdsWithin_of_forall fun y hy ↦ (hp y hy).le)
  · exact (hp r hr_pos).le

private lemma omega_prod_props {φ₁ φ₂ : ℝ → ℝ} {q : ℝ} (hq : 1 < q)
    (hφ₁_cont : ContinuousOn φ₁ (Ici 0)) (hφ₁_mono : MonotoneOn φ₁ (Ici 0))
    (hφ₁_pos : ∀ r > 0, 0 < φ₁ r)
    (hφ₂_cont : ContinuousOn φ₂ (Ici 0)) (hφ₂_mono : MonotoneOn φ₂ (Ici 0))
    (hφ₂_pos : ∀ r > 0, 0 < φ₂ r) :
    let ω : ℝ → ℝ := fun s ↦ φ₁ (s ^ (1 / q)) ^ q * φ₂ (s ^ (1 / q)) ^ q
    ContinuousOn ω (Ici 0) ∧ MonotoneOn ω (Ici 0) ∧ (∀ r > 0, 0 < ω r) := by
  intro ω
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hpow_cont : ContinuousOn (fun s : ℝ ↦ s ^ (1 / q)) (Ici 0) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by positivity)
  have hpow_mem : MapsTo (fun s : ℝ ↦ s ^ (1 / q)) (Ici 0) (Ici 0) := fun _ hs ↦
    Real.rpow_nonneg hs _
  have hω_cont : ContinuousOn ω (Ici 0) :=
    ((hφ₁_cont.comp hpow_cont hpow_mem).rpow_const fun _ _ ↦ Or.inr hq_pos.le).mul
      ((hφ₂_cont.comp hpow_cont hpow_mem).rpow_const fun _ _ ↦ Or.inr hq_pos.le)
  have hω_mono : MonotoneOn ω (Ici 0) := by
    intro r₁ hr₁ r₂ hr₂ hr12
    have hp1 : 0 ≤ r₁ ^ (1 / q) := Real.rpow_nonneg hr₁ _
    have hp2 : 0 ≤ r₂ ^ (1 / q) := Real.rpow_nonneg hr₂ _
    have hp12 : r₁ ^ (1 / q) ≤ r₂ ^ (1 / q) := Real.rpow_le_rpow hr₁ hr12 (by positivity)
    have hnn1 := nonneg_of_continuousOn_pos_Ioi hφ₁_cont hφ₁_pos hp1
    have hnn2 := nonneg_of_continuousOn_pos_Ioi hφ₂_cont hφ₂_pos hp1
    exact mul_le_mul (Real.rpow_le_rpow hnn1 (hφ₁_mono hp1 hp2 hp12) hq_pos.le)
      (Real.rpow_le_rpow hnn2 (hφ₂_mono hp1 hp2 hp12) hq_pos.le)
      (Real.rpow_nonneg hnn2 _)
      (Real.rpow_nonneg (nonneg_of_continuousOn_pos_Ioi hφ₁_cont hφ₁_pos hp2) _)
  have hω_pos : ∀ r > 0, 0 < ω r := fun r hr ↦ by
    have hrp : 0 < r ^ (1 / q) := Real.rpow_pos_of_pos hr _
    exact mul_pos (Real.rpow_pos_of_pos (hφ₁_pos _ hrp) _)
      (Real.rpow_pos_of_pos (hφ₂_pos _ hrp) _)
  exact ⟨hω_cont, hω_mono, hω_pos⟩

/-- Sharp repaired nonlinear Bihari-type power inequality (local image form): if
$z(s) \le K_1 + K_2 \bigl(\int_0^s h(r)^q \varphi_1(z(r))^q
\varphi_2(z(r))^q\,\mathrm{d}r\bigr)^{1/q}$
for $s > 0$ with $q > 1$ and $K_1 > 0$, and
$E(2^{q - 1} K_1^q) + 2^{q - 1} K_2^q \int_0^\tau h(s)^q\,\mathrm{d}s \in E((0, \infty))$,
then
$z(\tau) \le \bigl[E^{-1}\bigl(E(2^{q - 1} K_1^q) +
2^{q - 1} K_2^q \int_0^\tau h(s)^q\,\mathrm{d}s\bigr)\bigr]^{1/q}$. -/
theorem bihari_rpow_prod_bound {h z φ₁ φ₂ : ℝ → ℝ} {q K₁ K₂ ξ₀ τ : ℝ}
    (hh_cont : ContinuousOn h (Ici 0)) (hh_nonneg : ∀ s ≥ 0, 0 ≤ h s)
    (hz_cont : ContinuousOn z (Ici 0)) (hz_nonneg : ∀ s ≥ 0, 0 ≤ z s)
    (hφ₁_cont : ContinuousOn φ₁ (Ici 0)) (hφ₁_mono : MonotoneOn φ₁ (Ici 0))
    (hφ₁_pos : ∀ r > 0, 0 < φ₁ r)
    (hφ₂_cont : ContinuousOn φ₂ (Ici 0)) (hφ₂_mono : MonotoneOn φ₂ (Ici 0))
    (hφ₂_pos : ∀ r > 0, 0 < φ₂ r)
    (hq : 1 < q) (hK₁ : 0 < K₁) (hK₂ : 0 ≤ K₂) (hξ₀ : 0 < ξ₀) (hτ : 0 < τ)
    (hle : ∀ s > 0, z s ≤ K₁ + K₂ *
      (∫ r in (0 : ℝ)..s, h r ^ q * φ₁ (z r) ^ q * φ₂ (z r) ^ q) ^ (1 / q))
    (hrange : ODE.bihariPrimitive
        (fun s ↦ φ₁ (s ^ (1 / q)) ^ q * φ₂ (s ^ (1 / q)) ^ q) ξ₀ (2 ^ (q - 1) * K₁ ^ q) +
        2 ^ (q - 1) * K₂ ^ q * ∫ s in (0 : ℝ)..τ, h s ^ q ∈
      (ODE.bihariPrimitive
        (fun s ↦ φ₁ (s ^ (1 / q)) ^ q * φ₂ (s ^ (1 / q)) ^ q) ξ₀) '' Ioi 0) :
    z τ ≤ (ODE.bihariInv
      (fun s ↦ φ₁ (s ^ (1 / q)) ^ q * φ₂ (s ^ (1 / q)) ^ q) ξ₀
      (ODE.bihariPrimitive
        (fun s ↦ φ₁ (s ^ (1 / q)) ^ q * φ₂ (s ^ (1 / q)) ^ q) ξ₀ (2 ^ (q - 1) * K₁ ^ q) +
        2 ^ (q - 1) * K₂ ^ q * ∫ s in (0 : ℝ)..τ, h s ^ q)) ^ (1 / q) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  let ω : ℝ → ℝ := fun s ↦ φ₁ (s ^ (1 / q)) ^ q * φ₂ (s ^ (1 / q)) ^ q
  obtain ⟨hω_cont, hω_mono, hω_pos⟩ :=
    omega_prod_props hq hφ₁_cont hφ₁_mono hφ₁_pos hφ₂_cont hφ₂_mono hφ₂_pos
  have hh_cc : ContinuousOn h (Icc 0 τ) := hh_cont.mono Icc_subset_Ici_self
  have hz_cc : ContinuousOn z (Icc 0 τ) := hz_cont.mono Icc_subset_Ici_self
  let u : ℝ → ℝ := fun t ↦ z t ^ q
  let β : ℝ → ℝ := fun s ↦ 2 ^ (q - 1) * K₂ ^ q * h s ^ q
  let c : ℝ := 2 ^ (q - 1) * K₁ ^ q
  have hc : 0 < c := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hK₁ _)
  have hu_cont : ContinuousOn u (Icc 0 τ) := hz_cc.rpow_const fun _ _ ↦ Or.inr hq_pos.le
  have hu_nn : ∀ t ∈ Icc 0 τ, 0 ≤ u t := fun t ht ↦ Real.rpow_nonneg (hz_nonneg t ht.1) _
  have hβ_cont : ContinuousOn β (Icc 0 τ) :=
    continuousOn_const.mul (hh_cc.rpow_const fun _ _ ↦ Or.inr hq_pos.le)
  have hβ_nn : ∀ s ∈ Icc 0 τ, 0 ≤ β s := fun s hs ↦
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hK₂ _))
      (Real.rpow_nonneg (hh_nonneg s hs.1) _)
  let g : ℝ → ℝ := fun s ↦ h s ^ q * φ₁ (z s) ^ q * φ₂ (z s) ^ q
  have hg_cont : ContinuousOn g (Icc 0 τ) :=
    ((hh_cc.rpow_const fun _ _ ↦ Or.inr hq_pos.le).mul
      ((hφ₁_cont.comp hz_cc fun s hs ↦ hz_nonneg s hs.1).rpow_const
        fun _ _ ↦ Or.inr hq_pos.le)).mul
      ((hφ₂_cont.comp hz_cc fun s hs ↦ hz_nonneg s hs.1).rpow_const
        fun _ _ ↦ Or.inr hq_pos.le)
  have hg_nn : ∀ s ∈ Icc 0 τ, 0 ≤ g s := fun s hs ↦
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (hh_nonneg s hs.1) _)
      (Real.rpow_nonneg (nonneg_of_continuousOn_pos_Ioi hφ₁_cont hφ₁_pos (hz_nonneg s hs.1)) _))
      (Real.rpow_nonneg (nonneg_of_continuousOn_pos_Ioi hφ₂_cont hφ₂_pos (hz_nonneg s hs.1)) _)
  have hz0_le : z 0 ≤ K₁ := by
    have hg_int : IntegrableOn g [[0, τ]] volume := by
      rw [uIcc_of_le hτ.le]
      exact hg_cont.integrableOn_Icc
    have hG_cont : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, g s) (Icc 0 τ) := by
      rw [← uIcc_of_le hτ.le]
      exact intervalIntegral.continuousOn_primitive_interval hg_int
    have hnhd : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 τ] 0 :=
      nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT hτ) Ioc_subset_Icc_self)
    have hG0 : Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, g s) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hG_cont 0 ⟨le_rfl, hτ.le⟩).mono_left hnhd
    have hpow0 : Tendsto (fun t ↦ (∫ s in (0 : ℝ)..t, g s) ^ (1 / q)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow (by positivity : (1 / q : ℝ) ≠ 0)] using
        (Real.continuousAt_rpow_const 0 (1 / q) (Or.inr (by positivity))).tendsto.comp hG0
    exact le_of_tendsto_of_tendsto ((hz_cc 0 ⟨le_rfl, hτ.le⟩).mono_left hnhd)
      (by simpa using tendsto_const_nhds.add (hpow0.const_mul K₂))
      (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ hle t ht)
  have hu_le : ∀ t ∈ Icc 0 τ, u t ≤ c + ∫ s in (0 : ℝ)..t, β s * ω (u s) := by
    intro t ht
    have hcongr_int : (∫ s in (0 : ℝ)..t, β s * ω (u s)) =
        2 ^ (q - 1) * K₂ ^ q * ∫ s in (0 : ℝ)..t, g s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs
      have huz : u s ^ (1 / q) = z s := by
        dsimp only [u]
        rw [← Real.rpow_mul (hz_nonneg s hs.1),
          mul_one_div_cancel hq_pos.ne', Real.rpow_one]
      dsimp only [β, ω, g]; rw [huz]; ring
    rw [hcongr_int]
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simp only [intervalIntegral.integral_same, mul_zero, add_zero]
      calc z 0 ^ q ≤ K₁ ^ q := Real.rpow_le_rpow (hz_nonneg 0 le_rfl) hz0_le hq_pos.le
        _ = 1 * K₁ ^ q := (one_mul _).symm
        _ ≤ 2 ^ (q - 1) * K₁ ^ q := mul_le_mul_of_nonneg_right
            (Real.one_le_rpow (by norm_num) (by linarith)) (Real.rpow_nonneg hK₁.le _)
    · have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, g s :=
        intervalIntegral.integral_nonneg ht.1 fun s hs ↦ hg_nn s ⟨hs.1, hs.2.trans ht.2⟩
      have hpow_term : (K₂ * (∫ s in (0 : ℝ)..t, g s) ^ (1 / q)) ^ q =
          K₂ ^ q * ∫ s in (0 : ℝ)..t, g s := by
        rw [Real.mul_rpow hK₂ (Real.rpow_nonneg hint_nn _), ← Real.rpow_mul hint_nn,
          one_div_mul_cancel hq_pos.ne', Real.rpow_one]
      refine (Real.rpow_le_rpow (hz_nonneg t ht.1) (hle t ht_pos) hq_pos.le).trans
        ((add_rpow_le_two_rpow_sub_one_mul hK₁.le
          (mul_nonneg hK₂ (Real.rpow_nonneg hint_nn _)) hq.le).trans_eq ?_)
      rw [hpow_term]; dsimp only [c]; ring
  obtain ⟨hcV, hV_bound⟩ := ODE.bihari_lasalle_add_integral hu_cont hu_nn hβ_cont hβ_nn
    hc hξ₀ hω_cont hω_mono hω_pos hu_le τ ⟨hτ.le, le_rfl⟩
  have hβ_int : (∫ s in (0 : ℝ)..τ, β s) = 2 ^ (q - 1) * K₂ ^ q * ∫ s in (0 : ℝ)..τ, h s ^ q :=
    intervalIntegral.integral_const_mul (2 ^ (q - 1) * K₂ ^ q) (fun s ↦ h s ^ q)
  rw [hβ_int] at hV_bound
  have hV_le := ODE.le_bihariInv_of_bihariPrimitive_le hξ₀
    (hω_cont.mono Ioi_subset_Ici_self) hω_pos (hc.trans_le hcV) hrange hV_bound
  have h1 := Real.rpow_le_rpow (hu_nn τ ⟨hτ.le, le_rfl⟩)
    ((hu_le τ ⟨hτ.le, le_rfl⟩).trans hV_le) (by positivity : 0 ≤ 1 / q)
  dsimp only [u] at h1
  rwa [← Real.rpow_mul (hz_nonneg τ hτ.le), mul_one_div_cancel hq_pos.ne', Real.rpow_one] at h1

/-- Sharp repaired nonlinear Bihari-type power inequality (global non-explosion form): if
$z(s) \le K_1 + K_2 \bigl(\int_0^s h(r)^q \varphi_1(z(r))^q
\varphi_2(z(r))^q\,\mathrm{d}r\bigr)^{1/q}$
for $s > 0$ with $q > 1$ and $K_1 > 0$, and $E(\xi) \to +\infty$ as $\xi \to +\infty$, then
$z(\tau) \le \bigl[E^{-1}\bigl(E(2^{q - 1} K_1^q) +
2^{q - 1} K_2^q \int_0^\tau h(s)^q\,\mathrm{d}s\bigr)\bigr]^{1/q}$. -/
theorem bihari_rpow_prod_bound_of_tendsto {h z φ₁ φ₂ : ℝ → ℝ} {q K₁ K₂ ξ₀ τ : ℝ}
    (hh_cont : ContinuousOn h (Ici 0)) (hh_nonneg : ∀ s ≥ 0, 0 ≤ h s)
    (hz_cont : ContinuousOn z (Ici 0)) (hz_nonneg : ∀ s ≥ 0, 0 ≤ z s)
    (hφ₁_cont : ContinuousOn φ₁ (Ici 0)) (hφ₁_mono : MonotoneOn φ₁ (Ici 0))
    (hφ₁_pos : ∀ r > 0, 0 < φ₁ r)
    (hφ₂_cont : ContinuousOn φ₂ (Ici 0)) (hφ₂_mono : MonotoneOn φ₂ (Ici 0))
    (hφ₂_pos : ∀ r > 0, 0 < φ₂ r)
    (hq : 1 < q) (hK₁ : 0 < K₁) (hK₂ : 0 ≤ K₂) (hξ₀ : 0 < ξ₀) (hτ : 0 < τ)
    (hle : ∀ s > 0, z s ≤ K₁ + K₂ *
      (∫ r in (0 : ℝ)..s, h r ^ q * φ₁ (z r) ^ q * φ₂ (z r) ^ q) ^ (1 / q))
    (hdiv : Tendsto (ODE.bihariPrimitive
        (fun s ↦ φ₁ (s ^ (1 / q)) ^ q * φ₂ (s ^ (1 / q)) ^ q) ξ₀) atTop atTop) :
    z τ ≤ (ODE.bihariInv
      (fun s ↦ φ₁ (s ^ (1 / q)) ^ q * φ₂ (s ^ (1 / q)) ^ q) ξ₀
      (ODE.bihariPrimitive
        (fun s ↦ φ₁ (s ^ (1 / q)) ^ q * φ₂ (s ^ (1 / q)) ^ q) ξ₀ (2 ^ (q - 1) * K₁ ^ q) +
        2 ^ (q - 1) * K₂ ^ q * ∫ s in (0 : ℝ)..τ, h s ^ q)) ^ (1 / q) := by
  let ω : ℝ → ℝ := fun s ↦ φ₁ (s ^ (1 / q)) ^ q * φ₂ (s ^ (1 / q)) ^ q
  obtain ⟨hω_cont, _, hω_pos⟩ :=
    omega_prod_props hq hφ₁_cont hφ₁_mono hφ₁_pos hφ₂_cont hφ₂_mono hφ₂_pos
  have hω_oi : ContinuousOn ω (Ioi 0) := hω_cont.mono Ioi_subset_Ici_self
  let c : ℝ := 2 ^ (q - 1) * K₁ ^ q
  have hc : 0 < c := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hK₁ _)
  let y : ℝ := ODE.bihariPrimitive ω ξ₀ c + 2 ^ (q - 1) * K₂ ^ q * ∫ s in (0 : ℝ)..τ, h s ^ q
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..τ, h s ^ q :=
    intervalIntegral.integral_nonneg hτ.le fun s hs ↦ Real.rpow_nonneg (hh_nonneg s hs.1) _
  have hcy : ODE.bihariPrimitive ω ξ₀ c ≤ y :=
    le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hK₂ _)) hint_nn)
  exact bihari_rpow_prod_bound hh_cont hh_nonneg hz_cont hz_nonneg hφ₁_cont hφ₁_mono hφ₁_pos
    hφ₂_cont hφ₂_mono hφ₂_pos hq hK₁ hK₂ hξ₀ hτ hle
    (mem_image_bihariPrimitive_of_tendsto_of_le hξ₀ hω_oi hω_pos hdiv hc hcy)

end BihariRpowProd

end Papers.arxiv_2011_09562
