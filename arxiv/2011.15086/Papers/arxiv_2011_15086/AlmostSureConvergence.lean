module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Wu, "A randomised trapezoidal
   quadrature", arXiv:2011.15086, https://arxiv.org/abs/2011.15086. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_15086.RandomisedTrapezoidal

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Order.Lattice.Nat
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian

/-!
# Almost Sure Pathwise Convergence of Randomised Trapezoidal Quadrature

This module formalizes Theorem 3.3 of Yue Wu,
*A randomised trapezoidal quadrature* (`arXiv:2011.15086v3`), establishing almost sure pathwise
convergence rates for summable step-size sequences $(h_m)_{m \in \mathbb{N}} \subset (0, 1)$ for all
$p \in [2, \infty)$ and every $\epsilon > 0$ (in particular, all $\epsilon \in (0, 1/2)$) via
Hoeffding's sub-Gaussian concentration inequality and the Borel–Cantelli lemma under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2011_15086.randomisedTrapezoidal_almost_sure_convergence`: pathwise almost sure
  convergence rate $O(h_m^{1/2 + \sigma - \epsilon})$ for $g \in W^{\sigma,p}(0, T; \mathbb{R}^d)$
  at any $p \in [2, \infty)$ and any $\epsilon > 0$, exhibiting a measurable random threshold
  $m_0^\epsilon : \Omega \to \mathbb{N}$ and a measurable full-measure set $A_\epsilon$ with
  $P(A_\epsilon) = 1$.
* `Papers.arxiv_2011_15086.randomisedTrapezoidal_almost_sure_convergence_Ioo`: specialization of
  Theorem 3.3 to $\epsilon \in (0, 1/2)$ as stated in `main_v3.tex`.

## Source correspondence

* Theorem 3.3 (`\label{th3:Rie_pathwise}`, `main_v3.tex`, Section 3.2):
  `randomisedTrapezoidal_almost_sure_convergence` and
  `randomisedTrapezoidal_almost_sure_convergence_Ioo`.

## Formalization Notes

* In `main_v3.tex` (Section 3.2, Theorem 3.3 / `\label{eq4:errRie4}`), the error exponent is
  written $\frac{1}{2} + \gamma - \epsilon$ (a typographical slip for the Sobolev regularity
  exponent $\sigma$), and the clause "such that for all $\omega \in A$ and $m \ge m_0(\omega)$" is
  duplicated in the prose.
* In `main_v3.tex` (Theorem 3.3), applying Markov's inequality at a fixed integrability exponent
  $p \in [2, \infty)$ yields
  $\sum_m P(\max_{n \le N_{h_m}} \|E_m^n\| > h_m^{1/2 + \sigma - \epsilon}) \lesssim
  \sum_m h_m^{p \epsilon}$,
  which only converges for arbitrary summable $(h_m)$ when $p \epsilon \ge 1$ rather than for all
  $\epsilon \in (0, 1/2)$ at fixed $p \ge 2$. Here we establish the full $\epsilon \in (0, 1/2)$
  (indeed all $\epsilon > 0$) conclusion at fixed $p \ge 2$ using the deterministic subinterval
  bounds `exists_det_bound_rtqIncrement` together with Hoeffding's inequality for independent
  bounded zero-mean increments.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2011_15086

section AlmostSureHelpers

private def clipToInterval {d : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin d)) (T t : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  g (max 0 (min t T))

private theorem continuous_clipToInterval {d : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hT : 0 ≤ T) (hg : ContinuousOn g (Set.Icc 0 T)) : Continuous (clipToInterval g T) :=
  hg.comp_continuous (by fun_prop) fun t ↦ ⟨le_max_left 0 _, max_le hT (min_le_right t T)⟩

private theorem clipToInterval_eq_of_mem {d : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin d)) {T t : ℝ}
    (ht : t ∈ Set.Icc 0 T) : clipToInterval g T t = g t := by
  simp [clipToInterval, min_eq_left ht.2, max_eq_right ht.1]

private theorem measurable_stepRandomisedTrapezoidal_of_continuous {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {g : ℝ → EuclideanSpace ℝ (Fin d)} (hg : Continuous g) (h : ℝ)
    {τ : ℕ → Ω → ℝ} {N : ℕ} (hτ_meas : ∀ i < N, Measurable (τ i)) {n : ℕ} (hn : n ≤ N) :
    Measurable (stepRandomisedTrapezoidal g h τ n) := by
  have hterm : ∀ i ∈ Finset.range n,
      Measurable (fun ω ↦ g ((i : ℝ) * h + τ i ω * h) + g ((i : ℝ) * h + (1 - τ i ω) * h)) := by
    intro i hi
    have hiN : i < N := lt_of_lt_of_le (Finset.mem_range.mp hi) hn
    have h1 : Continuous (fun r : ℝ ↦ g ((i : ℝ) * h + r * h)) := by fun_prop
    have h2 : Continuous (fun r : ℝ ↦ g ((i : ℝ) * h + (1 - r) * h)) := by fun_prop
    exact (h1.measurable.comp (hτ_meas i hiN)).add (h2.measurable.comp (hτ_meas i hiN))
  have hsum : Measurable (fun ω ↦ ∑ i ∈ Finset.range n,
      (g ((i : ℝ) * h + τ i ω * h) + g ((i : ℝ) * h + (1 - τ i ω) * h))) :=
    Finset.measurable_sum (Finset.range n) hterm
  convert hsum.const_smul (h / 2) using 1
  ext ω
  simp [stepRandomisedTrapezoidal_apply]

private theorem stepPartialIntegral_clipToInterval_eq {d : ℕ}
    (g : ℝ → EuclideanSpace ℝ (Fin d)) {T h : ℝ} (hh : 0 < h) {k : ℕ}
    (hkh : (k : ℝ) * h ≤ T) :
    stepPartialIntegral (clipToInterval g T) h k = stepPartialIntegral g h k := by
  simp only [stepPartialIntegral_apply]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have h0kh : (0 : ℝ) ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh.le
  rw [Set.uIcc_of_le h0kh] at ht
  exact clipToInterval_eq_of_mem g ⟨ht.1, ht.2.trans hkh⟩

private theorem stepRandomisedTrapezoidal_clipToInterval_eq {d : ℕ} {Ω : Type*}
    (g : ℝ → EuclideanSpace ℝ (Fin d)) {T h : ℝ} (hh : 0 < h)
    {τ : ℕ → Ω → ℝ} {N k : ℕ} (hkN : k ≤ N) (hNh : (N : ℝ) * h ≤ T)
    {ω : Ω} (hω : ∀ i < N, τ i ω ∈ Set.Icc 0 1) :
    stepRandomisedTrapezoidal (clipToInterval g T) h τ k ω =
      stepRandomisedTrapezoidal g h τ k ω := by
  simp only [stepRandomisedTrapezoidal_apply]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i < k := Finset.mem_range.mp hi
  have hiN : i < N := lt_of_lt_of_le hik hkN
  have hτi := hω i hiN
  have hi1_le : ((i + 1 : ℕ) : ℝ) * h ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hiN)) hh.le).trans hNh
  have hpt1 : (i : ℝ) * h + τ i ω * h ∈ Set.Icc 0 T := by
    refine ⟨add_nonneg (mul_nonneg (Nat.cast_nonneg i) hh.le)
      (mul_nonneg hτi.1 hh.le), ?_⟩
    have h1 : (i : ℝ) * h + τ i ω * h ≤ (i : ℝ) * h + 1 * h := by nlinarith [hτi.2]
    have h2 : (i : ℝ) * h + 1 * h = ((i + 1 : ℕ) : ℝ) * h := by push_cast; ring
    linarith
  have hpt2 : (i : ℝ) * h + (1 - τ i ω) * h ∈ Set.Icc 0 T := by
    refine ⟨add_nonneg (mul_nonneg (Nat.cast_nonneg i) hh.le)
      (mul_nonneg (sub_nonneg.mpr hτi.2) hh.le), ?_⟩
    have h1 : (i : ℝ) * h + (1 - τ i ω) * h ≤ (i : ℝ) * h + 1 * h := by nlinarith [hτi.1]
    have h2 : (i : ℝ) * h + 1 * h = ((i + 1 : ℕ) : ℝ) * h := by push_cast; ring
    linarith
  rw [clipToInterval_eq_of_mem g hpt1, clipToInterval_eq_of_mem g hpt2]

private theorem partialSups_congr_le {f₁ f₂ : ℕ → ℝ} {n : ℕ}
    (h : ∀ k ≤ n, f₁ k = f₂ k) : partialSups f₁ n = partialSups f₂ n := by
  induction n with
  | zero => simp [partialSups_zero, h 0 le_rfl]
  | succ k ih =>
    change partialSups f₁ (Order.succ k) = partialSups f₂ (Order.succ k)
    simp only [partialSups_succ]
    congr 1
    · exact ih fun j hj ↦ h j (Nat.le_succ_of_le hj)
    · exact h (k + 1) le_rfl

private theorem partialSups_eq_zero_of_le {f : ℕ → ℝ} {n : ℕ}
    (h : ∀ k ≤ n, f k = 0) : partialSups f n = 0 := by
  induction n with
  | zero => simp [partialSups_zero, h 0 le_rfl]
  | succ k ih =>
    change partialSups f (Order.succ k) = 0
    rw [partialSups_succ, Order.succ_eq_add_one, ih fun j hj ↦ h j (Nat.le_succ_of_le hj),
      h (k + 1) le_rfl, max_self]

private theorem exists_le_of_lt_partialSups {f : ℕ → ℝ} {n : ℕ} {r : ℝ}
    (h : r < partialSups f n) : ∃ k ≤ n, r < f k := by
  induction n with
  | zero =>
    simp only [partialSups_zero] at h
    exact ⟨0, le_rfl, h⟩
  | succ k ih =>
    change r < partialSups f (Order.succ k) at h
    rw [partialSups_succ, lt_sup_iff] at h
    rcases h with hlt | hlt
    · rcases ih hlt with ⟨j, hjk, hj⟩
      exact ⟨j, Nat.le_succ_of_le hjk, hj⟩
    · exact ⟨k + 1, le_rfl, hlt⟩

private theorem measurable_nat_sInf_upward {Ω : Type*} [MeasurableSpace Ω]
    {B : ℕ → Set Ω} (hB : ∀ m, MeasurableSet (B m)) :
    Measurable (fun ω : Ω ↦ sInf {k : ℕ | ∀ m ≥ k, ω ∈ B m}) := by
  let S : Ω → Set ℕ := fun ω ↦ {k : ℕ | ∀ m ≥ k, ω ∈ B m}
  let Tset : ℕ → Set Ω := fun k ↦ ⋂ m ≥ k, B m
  have hT_meas : ∀ k, MeasurableSet (Tset k) := fun k ↦
    MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦ hB m
  let A : Set Ω := ⋃ k : ℕ, Tset k
  have hA_meas : MeasurableSet A := MeasurableSet.iUnion hT_meas
  refine measurable_to_countable fun ω₀ ↦ ?_
  have hpre0 : (fun ω ↦ sInf (S ω)) ⁻¹' {0} = Tset 0 ∪ Aᶜ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_compl_iff]
    constructor
    · intro h0
      by_cases hne : (S ω).Nonempty
      · left
        have hmem : sInf (S ω) ∈ S ω := Nat.sInf_mem hne
        rw [h0] at hmem
        simp only [Tset, Set.mem_iInter]
        exact hmem
      · right
        intro hA
        simp only [A, Tset, Set.mem_iUnion, Set.mem_iInter] at hA
        rcases hA with ⟨r, hr⟩
        exact hne ⟨r, hr⟩
    · rintro (h0 | hnotA)
      · have hmem : 0 ∈ S ω := by
          simp only [Tset, Set.mem_iInter] at h0
          exact h0
        exact le_antisymm (Nat.sInf_le hmem) (Nat.zero_le _)
      · have hemp : S ω = ∅ := by
          ext r
          simp only [Set.mem_empty_iff_false, iff_false]
          intro hr
          apply hnotA
          simp only [A, Tset, Set.mem_iUnion, Set.mem_iInter]
          exact ⟨r, hr⟩
        rw [hemp, Nat.sInf_empty]
  have hpre_succ : ∀ k : ℕ, (fun ω ↦ sInf (S ω)) ⁻¹' {k + 1} = Tset (k + 1) \ Tset k := by
    intro k
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff]
    constructor
    · intro hk1
      have hne : (S ω).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, Nat.sInf_empty] at hk1
        omega
      have hmem : k + 1 ∈ S ω := by
        have hm := Nat.sInf_mem hne
        rwa [hk1] at hm
      have hnotk : k ∉ S ω := fun hk ↦ by
        have hle := Nat.sInf_le hk
        omega
      refine ⟨?_, ?_⟩
      · simp only [Tset, Set.mem_iInter]; exact hmem
      · intro hkT; apply hnotk; simp only [Tset, Set.mem_iInter] at hkT; exact hkT
    · rintro ⟨hk1, hnotk⟩
      have hmem1 : k + 1 ∈ S ω := by simp only [Tset, Set.mem_iInter] at hk1; exact hk1
      have hnotmemk : k ∉ S ω := fun hk ↦
        hnotk (by simp only [Tset, Set.mem_iInter]; exact hk)
      have hle : sInf (S ω) ≤ k + 1 := Nat.sInf_le hmem1
      have hge : k + 1 ≤ sInf (S ω) := by
        by_contra hlt
        push Not at hlt
        have hinf_le : sInf (S ω) ≤ k := Nat.le_of_lt_succ hlt
        have hinf_mem : sInf (S ω) ∈ S ω := Nat.sInf_mem ⟨k + 1, hmem1⟩
        exact hnotmemk fun m hm ↦ hinf_mem m (hinf_le.trans hm)
      exact le_antisymm hle hge
  rcases Nat.eq_zero_or_pos (sInf (S ω₀)) with h0 | hpos
  · rw [h0, hpre0]
    exact (hT_meas 0).union hA_meas.compl
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hk, hpre_succ k]
    exact (hT_meas (k + 1)).diff (hT_meas k)

private theorem abs_coord_le_norm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    |v j| ≤ ‖v‖ := by
  have hsq : |v j| ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [sq_abs, EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (v i)) (Finset.mem_univ j)
  have h := sq_le_sq.mp hsq
  rwa [abs_abs, abs_of_nonneg (norm_nonneg v)] at h

private theorem exists_coord_ge_div_sqrt {d : ℕ} (hd : 0 < d) (v : EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : 0 ≤ R) (hv : R < ‖v‖) :
    ∃ j : Fin d, R / Real.sqrt d ≤ |v j| := by
  by_contra hnone
  push Not at hnone
  have hsum_lt : ∑ j : Fin d, (v j) ^ 2 < R ^ 2 := by
    have h1 : ∑ j : Fin d, (v j) ^ 2 < ∑ _j : Fin d, (R / Real.sqrt d) ^ 2 := by
      refine Finset.sum_lt_sum_of_nonempty
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd)) fun j _ ↦ ?_
      have hj := hnone j
      have hnn : 0 ≤ R / Real.sqrt d := div_nonneg hR (Real.sqrt_nonneg d)
      have hsq : |v j| ^ 2 < (R / Real.sqrt d) ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_nonneg (abs_nonneg _), abs_of_nonneg hnn]; exact hj)
      rwa [sq_abs] at hsq
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hcard : ∑ _j : Fin d, (R / Real.sqrt d) ^ 2 = R ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
        Real.sq_sqrt hd_pos.le, mul_div_cancel₀ _ hd_pos.ne']
    linarith
  have hv_sq : R ^ 2 < ‖v‖ ^ 2 := sq_lt_sq.mpr (by
    rw [abs_of_nonneg hR, abs_of_nonneg (norm_nonneg v)]
    exact hv)
  rw [EuclideanSpace.real_norm_sq_eq] at hv_sq
  linarith

private theorem exp_neg_le_rpow_div {c h ε : ℝ} (hc : 0 < c) (hh : 0 < h) {k : ℕ} (hk : 1 ≤ k) :
    Real.exp (-c * h ^ (-2 * ε)) ≤ ((k : ℝ) / c) ^ k * h ^ (2 * (k : ℝ) * ε) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  let y : ℝ := c * h ^ (-2 * ε)
  have hy_pos : 0 < y := mul_pos hc (Real.rpow_pos_of_pos hh _)
  have h1 : y / k ≤ Real.exp (y / k) := by
    have hadd := Real.add_one_le_exp (y / k)
    linarith
  have h2 : (y / k) ^ k ≤ Real.exp y := by
    calc (y / k) ^ k ≤ Real.exp (y / k) ^ k :=
          pow_le_pow_left₀ (div_nonneg hy_pos.le hk_pos.le) h1 k
      _ = Real.exp ((k : ℝ) * (y / k)) := (Real.exp_nat_mul (y / k) k).symm
      _ = Real.exp y := by rw [mul_div_cancel₀ _ hk_pos.ne']
  have h3 : Real.exp (-y) ≤ ((y / k) ^ k)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (pow_pos (div_pos hy_pos hk_pos) k) h2
  have h4 : ((y / k) ^ k)⁻¹ = ((k : ℝ) / c) ^ k * h ^ (2 * (k : ℝ) * ε) := by
    dsimp only [y]
    rw [← inv_pow, inv_div, div_eq_mul_inv, mul_inv, mul_comm c⁻¹, ← mul_assoc,
      ← div_eq_mul_inv, div_pow, mul_pow, ← Real.rpow_neg hh.le, neg_mul, neg_neg,
      ← Real.rpow_natCast (h ^ (2 * ε)) k, ← Real.rpow_mul hh.le, mul_div_right_comm, ← div_pow]
    congr 2
    ring
  calc Real.exp (-c * h ^ (-2 * ε)) = Real.exp (-y) := by dsimp only [y]; ring_nf
    _ ≤ ((y / k) ^ k)⁻¹ := h3
    _ = ((k : ℝ) / c) ^ k * h ^ (2 * (k : ℝ) * ε) := h4

private theorem integrable_rtqIncrement {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g g' : ℝ → EuclideanSpace ℝ (Fin d)} {T σ p : ℝ} {N i : ℕ} {τ : ℕ → Ω → ℝ}
    (hreg : HasFracSobolevReg g g' T σ p) (hτ : IsIIDUniformUnit P N τ) (hi : i < N) :
    Integrable (rtqIncrement g T N τ i) P := by
  have _ : IsProbabilityMeasure P := hτ.iIndepFun.isProbabilityMeasure
  have hint := (integrable_const (∫ t in gridNode T N i..gridNode T N (i + 1), g t)).sub
    (Integrable.smul (gridStep T N / 2)
      ((integrable_eval_uniform hreg hτ hi).add
        (integrable_eval_one_sub_uniform hreg hτ hi)))
  refine hint.congr (.of_forall fun ω ↦ ?_)
  simp [rtqIncrement_apply]

private theorem hoeffding_rtq_coord_bound {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {g g' : ℝ → EuclideanSpace ℝ (Fin d)}
    {T σ p : ℝ} {N : ℕ} {τ : ℕ → Ω → ℝ} (hreg : HasFracSobolevReg g g' T σ p)
    (hτ : IsIIDUniformUnit P N τ) (hN : 0 < N) {M : ℕ → ℝ} (hM_nn : ∀ i < N, 0 ≤ M i)
    (hM_bd : ∀ i < N, ∀ ω, τ i ω ∈ Set.Icc 0 1 → ‖rtqIncrement g T N τ i ω‖ ≤ M i)
    {S2 : ℝ} (hS2 : ∑ i ∈ Finset.range N, M i ^ 2 ≤ S2)
    {n : ℕ} (hn : n ≤ N) (j : Fin d) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | r ≤ |(∑ i ∈ Finset.range n, rtqIncrement g T N τ i ω) j|} ≤
      2 * Real.exp (-r ^ 2 / (2 * S2)) := by
  let gC := clipToInterval g T
  have hgC_cont : Continuous gC := continuous_clipToInterval hreg.T_pos.le hreg.continuousOn
  let φ : ℕ → ℝ → ℝ := fun i u ↦
    if u ∈ Set.Icc (0 : ℝ) 1 then
      ((∫ t in gridNode T N i..gridNode T N (i + 1), g t) -
        (gridStep T N / 2) •
          (gC (gridNode T N i + u * gridStep T N) +
            gC (gridNode T N i + (1 - u) * gridStep T N))) j
    else 0
  have hφ_meas : ∀ i, Measurable (φ i) := fun i ↦ by
    have hcont : Continuous (fun u : ℝ ↦
        ((∫ t in gridNode T N i..gridNode T N (i + 1), g t) -
          (gridStep T N / 2) •
            (gC (gridNode T N i + u * gridStep T N) +
              gC (gridNode T N i + (1 - u) * gridStep T N))) j) := by
      have hvec : Continuous (fun u : ℝ ↦
          (∫ t in gridNode T N i..gridNode T N (i + 1), g t) -
            (gridStep T N / 2) •
              (gC (gridNode T N i + u * gridStep T N) +
                gC (gridNode T N i + (1 - u) * gridStep T N))) := by fun_prop
      exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hvec
    exact hcont.measurable.ite measurableSet_Icc measurable_const
  let X : Fin N → Ω → ℝ := fun i ω ↦ φ i.1 (τ i.1 ω)
  have hX_indep : iIndepFun X P :=
    hτ.iIndepFun.comp (fun i : Fin N ↦ φ i.1) (fun i ↦ hφ_meas i.1)
  have hφ_eq : ∀ i < N, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      φ i u =
        ((∫ t in gridNode T N i..gridNode T N (i + 1), g t) -
          (gridStep T N / 2) •
            (g (gridNode T N i + u * gridStep T N) +
              g (gridNode T N i + (1 - u) * gridStep T N))) j := by
    intro i hi u hu
    have ha0 := gridNode_mem_Icc hreg.T_pos.le hN.ne' hi.le
    have hb0 := gridNode_mem_Icc hreg.T_pos.le hN.ne' (Nat.succ_le_of_lt hi)
    have hu1 := gridNode_add_step_mul_mem_Icc hreg.T_pos.le N i hu
    have hu2 := gridNode_add_step_mul_mem_Icc hreg.T_pos.le N i
      ⟨sub_nonneg.mpr hu.2, sub_le_self 1 hu.1⟩
    simp only [φ, hu, ↓reduceIte, gC,
      clipToInterval_eq_of_mem g ⟨ha0.1.trans hu1.1, hu1.2.trans hb0.2⟩,
      clipToInterval_eq_of_mem g ⟨ha0.1.trans hu2.1, hu2.2.trans hb0.2⟩]
  have hX_eq_of_mem : ∀ (i : Fin N), ∀ ω, τ i.1 ω ∈ Set.Icc 0 1 →
      X i ω = (rtqIncrement g T N τ i.1 ω) j := fun i ω hω ↦ by
    dsimp only [X]
    rw [hφ_eq i.1 i.2 (τ i.1 ω) hω, rtqIncrement_apply]
  have hX_mem_Icc : ∀ (i : Fin N), ∀ ω, X i ω ∈ Set.Icc (-M i.1) (M i.1) := by
    intro i ω
    by_cases hω : τ i.1 ω ∈ Set.Icc 0 1
    · rw [hX_eq_of_mem i ω hω, Set.mem_Icc, ← abs_le]
      exact (abs_coord_le_norm _ j).trans (hM_bd i.1 i.2 ω hω)
    · simp only [X, φ, hω, ↓reduceIte]
      exact ⟨neg_nonpos.mpr (hM_nn i.1 i.2), hM_nn i.1 i.2⟩
  have hX_int_zero : ∀ (i : Fin N), P[X i] = 0 := by
    intro i
    have hae : X i =ᵐ[P] fun ω ↦ (rtqIncrement g T N τ i.1 ω) j :=
      (hτ.ae_mem_Icc i.2).mono fun ω hω ↦ hX_eq_of_mem i ω hω
    rw [integral_congr_ae hae]
    have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm
      (integrable_rtqIncrement hreg hτ i.2)
    simp only [EuclideanSpace.coe_proj] at hcomm
    rw [hcomm, integral_rtqIncrement_eq_zero hreg hτ i.2]
    simp
  let s : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ i.1 < n
  let c : Fin N → ℝ≥0 := fun i ↦ (⟨M i.1, hM_nn i.1 i.2⟩ : ℝ≥0) ^ 2
  have hsubG : ∀ i ∈ s, HasSubgaussianMGF (X i) (c i) P := by
    intro i _
    have hsub := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      ((hφ_meas i.1).comp (hτ.measurable i.2)).aemeasurable
      (.of_forall (hX_mem_Icc i)) (hX_int_zero i)
    have hc_eq : (‖M i.1 - -M i.1‖₊ / 2) ^ 2 = c i := by
      ext
      simp only [c, NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, NNReal.coe_ofNat,
        sub_neg_eq_add, Real.norm_of_nonneg (add_nonneg (hM_nn i.1 i.2) (hM_nn i.1 i.2))]
      exact (by ring : ((M i.1 + M i.1) / 2) ^ 2 = M i.1 ^ 2)
    rwa [hc_eq] at hsub
  have hc_sum_eq_range : ((∑ i ∈ s, c i : ℝ≥0) : ℝ) = ∑ i ∈ Finset.range n, M i ^ 2 := by
    rw [NNReal.coe_sum]
    refine Finset.sum_nbij (fun i : Fin N ↦ i.1) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr hi
    · intro i₁ _ i₂ _ h12
      exact Fin.ext h12
    · intro k hk
      have hkn : k < n := Finset.mem_range.mp hk
      refine ⟨⟨k, lt_of_lt_of_le hkn hn⟩, ?_, rfl⟩
      simp [s, hkn]
    · intro i _
      exact NNReal.coe_pow (⟨M i.1, hM_nn i.1 i.2⟩ : ℝ≥0) 2
  have hc_sum_le : ((∑ i ∈ s, c i : ℝ≥0) : ℝ) ≤ S2 := by
    rw [hc_sum_eq_range]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
      fun _ _ _ ↦ sq_nonneg _).trans hS2
  have htail_bound : ∀ (Y : Fin N → Ω → ℝ), iIndepFun Y P →
      (∀ i ∈ s, HasSubgaussianMGF (Y i) (c i) P) →
      ((∑ i ∈ s, c i) = 0 → ∀ ω, ∑ i ∈ s, Y i ω = 0) →
      P.real {ω | r ≤ ∑ i ∈ s, Y i ω} ≤ Real.exp (-r ^ 2 / (2 * S2)) := by
    intro Y hY_indep hY_subG hY_zero
    have h1 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY_indep hY_subG hr
    rcases eq_or_lt_of_le (NNReal.coe_nonneg (∑ i ∈ s, c i)) with hc0 | hcpos
    · have h0 : ∑ i ∈ s, c i = 0 := NNReal.coe_eq_zero.mp hc0.symm
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · rw [h0, NNReal.coe_zero, mul_zero, div_zero, Real.exp_zero] at h1
        simp
      · have hemp : {ω | r ≤ ∑ i ∈ s, Y i ω} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, hY_zero h0 ω]
          exact hr_pos
        rw [hemp, measureReal_empty]
        exact (Real.exp_pos _).le
    · have hdiv_le : -r ^ 2 / (2 * ((∑ i ∈ s, c i : ℝ≥0) : ℝ)) ≤
          -r ^ 2 / (2 * S2) := by
        rw [neg_div, neg_div]
        exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg r) (by positivity)
          (mul_le_mul_of_nonneg_left hc_sum_le zero_le_two))
      exact h1.trans (Real.exp_le_exp.mpr hdiv_le)
  have hX_zero : (∑ i ∈ s, c i) = 0 → ∀ ω, ∑ i ∈ s, X i ω = 0 := by
    intro h0 ω
    have hci0 : ∀ i ∈ s, c i = 0 := (Finset.sum_eq_zero_iff).mp h0
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hMi0 : M i.1 = 0 := by
      have hc0 : (c i : ℝ) = 0 := congrArg NNReal.toReal (hci0 i hi)
      change M i.1 ^ 2 = 0 at hc0
      exact sq_eq_zero_iff.mp hc0
    have hmem := hX_mem_Icc i ω
    rw [hMi0, neg_zero] at hmem
    exact le_antisymm hmem.2 hmem.1
  have hnegX_indep : iIndepFun (fun (i : Fin N) ω ↦ -X i ω) P :=
    hX_indep.comp (fun _ x ↦ -x) fun _ ↦ measurable_neg
  have hnegX_subG : ∀ i ∈ s, HasSubgaussianMGF (fun ω ↦ -X i ω) (c i) P :=
    fun i hi ↦ (hsubG i hi).neg
  have hnegX_zero : (∑ i ∈ s, c i) = 0 →
      ∀ ω, ∑ i ∈ s, (-X i ω) = 0 := fun h0 ω ↦ by
    simp [hX_zero h0 ω]
  let G : Set Ω := {ω | ∀ i < N, τ i ω ∈ Set.Icc 0 1}
  have hG_ae : ∀ᵐ ω ∂P, ω ∈ G := hτ.ae_all_mem_Icc
  have hG_compl0 : P Gᶜ = 0 := ae_iff.mp hG_ae
  have hsub_union :
      {ω | r ≤ |(∑ i ∈ Finset.range n, rtqIncrement g T N τ i ω) j|} ∩ G ⊆
        {ω | r ≤ ∑ i ∈ s, X i ω} ∪
          {ω | r ≤ ∑ i ∈ s, (-X i ω)} := by
    intro ω ⟨hωr, hωG⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hωr ⊢
    have hsum_eq : ∑ i ∈ s, X i ω =
        (∑ i ∈ Finset.range n, rtqIncrement g T N τ i ω) j := by
      have hbij : ∑ i ∈ s, X i ω = ∑ i ∈ Finset.range n, (rtqIncrement g T N τ i ω) j := by
        refine Finset.sum_nbij (fun i : Fin N ↦ i.1) ?_ ?_ ?_ ?_
        · intro i hi
          simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr hi
        · intro i₁ _ i₂ _ h12
          exact Fin.ext h12
        · intro k hk
          have hkn : k < n := Finset.mem_range.mp hk
          refine ⟨⟨k, lt_of_lt_of_le hkn hn⟩, ?_, rfl⟩
          simp [s, hkn]
        · intro i _
          exact hX_eq_of_mem i ω (hωG i.1 i.2)
      rw [hbij]
      simpa only [EuclideanSpace.coe_proj] using
        (map_sum (EuclideanSpace.proj (𝕜 := ℝ) j)
          (fun i ↦ rtqIncrement g T N τ i ω) (Finset.range n)).symm
    rw [← hsum_eq, le_abs] at hωr
    rcases hωr with hpos | hneg
    · exact Or.inl hpos
    · right
      simpa only [Finset.sum_neg_distrib] using hneg
  have hmeas_inter :
      P.real {ω | r ≤ |(∑ i ∈ Finset.range n, rtqIncrement g T N τ i ω) j|} ≤
        P.real ({ω | r ≤ |(∑ i ∈ Finset.range n, rtqIncrement g T N τ i ω) j|} ∩ G) := by
    have hcov : {ω | r ≤ |(∑ i ∈ Finset.range n, rtqIncrement g T N τ i ω) j|} ⊆
        ({ω | r ≤ |(∑ i ∈ Finset.range n, rtqIncrement g T N τ i ω) j|} ∩ G) ∪ Gᶜ := by
      intro ω hω
      by_cases hG : ω ∈ G
      · exact Or.inl ⟨hω, hG⟩
      · exact Or.inr hG
    have hGc_real : P.real Gᶜ = 0 := by simp [Measure.real, hG_compl0]
    calc P.real {ω | r ≤ |(∑ i ∈ Finset.range n, rtqIncrement g T N τ i ω) j|} ≤
          P.real (({ω | r ≤ |(∑ i ∈ Finset.range n, rtqIncrement g T N τ i ω) j|} ∩ G) ∪ Gᶜ) :=
          measureReal_mono hcov
      _ ≤ P.real ({ω | r ≤ |(∑ i ∈ Finset.range n, rtqIncrement g T N τ i ω) j|} ∩ G) +
            P.real Gᶜ := measureReal_union_le _ _
      _ = P.real ({ω | r ≤ |(∑ i ∈ Finset.range n, rtqIncrement g T N τ i ω) j|} ∩ G) := by
          rw [hGc_real, add_zero]
  calc P.real {ω | r ≤ |(∑ i ∈ Finset.range n, rtqIncrement g T N τ i ω) j|} ≤
        P.real ({ω | r ≤ |(∑ i ∈ Finset.range n, rtqIncrement g T N τ i ω) j|} ∩ G) := hmeas_inter
    _ ≤ P.real ({ω | r ≤ ∑ i ∈ s, X i ω} ∪
          {ω | r ≤ ∑ i ∈ s, (-X i ω)}) := measureReal_mono hsub_union
    _ ≤ P.real {ω | r ≤ ∑ i ∈ s, X i ω} +
          P.real {ω | r ≤ ∑ i ∈ s, (-X i ω)} := measureReal_union_le _ _
    _ ≤ Real.exp (-r ^ 2 / (2 * S2)) + Real.exp (-r ^ 2 / (2 * S2)) :=
        add_le_add (htail_bound X hX_indep hsubG hX_zero)
          (htail_bound (fun i ω ↦ -X i ω) hnegX_indep hnegX_subG hnegX_zero)
    _ = 2 * Real.exp (-r ^ 2 / (2 * S2)) := by ring

private theorem measurable_partialSups_nat_le {Ω : Type*} [MeasurableSpace Ω]
    {f : ℕ → Ω → ℝ} {n : ℕ} (hf : ∀ k ≤ n, Measurable (f k)) :
    Measurable (fun ω ↦ partialSups (fun k ↦ f k ω) n) := by
  induction n with
  | zero => simpa [partialSups_zero] using hf 0 le_rfl
  | succ k ih =>
    have hsucc : (fun ω ↦ partialSups (fun j ↦ f j ω) (Order.succ k)) =
        fun ω ↦ max (partialSups (fun j ↦ f j ω) k) (f (k + 1) ω) := by
      ext ω
      rw [partialSups_succ]
      rfl
    rw [show (k + 1 : ℕ) = Order.succ k from rfl, hsucc]
    exact (ih fun j hj ↦ hf j (Nat.le_succ_of_le hj)).sup (hf (k + 1) le_rfl)

end AlmostSureHelpers

/-! ### Almost sure pathwise convergence -/

section AlmostSureConvergence

/-- **Almost sure pathwise convergence of randomised trapezoidal quadrature** (`main_v3.tex`,
Theorem 3.3 / `\label{th3:Rie_pathwise}`):
Let $g \in W^{\sigma,p}(0, T; \mathbb{R}^d)$ with $\sigma \in [1, 2)$ and $p \in [2, \infty)$, let
$(h_m)_{m \in \mathbb{N}} \subset (0, 1)$ be a summable sequence of step sizes
($\sum_{m=0}^\infty h_m < \infty$), and suppose for each $m \in \mathbb{N}$ that
$(\tau^{(m)}_i)_{i < N_{h_m}}$ is an i.i.d. $\mathcal{U}(0, 1)$ sequence on
$(\Omega, \mathcal{F}, P)$ with $N_{h_m} = \lfloor T / h_m \rfloor$. Then for every
$\epsilon > 0$ (in particular, every $\epsilon \in (0, 1/2)$), there exist a measurable random
variable $m_0^\epsilon : \Omega \to \mathbb{N}$ and a measurable set $A_\epsilon$ with
$P(A_\epsilon) = 1$ such that for every $\omega \in A_\epsilon$ and every
$m \ge m_0^\epsilon(\omega)$,
$$\max_{n \in \{0, 1, \ldots, N_{h_m}\}}
  \bigl\| I^n[g] - RQ_{h_m}^{\tau^{(m)}, n}[g](\omega) \bigr\|
  \le h_m^{\frac{1}{2} + \sigma - \epsilon}.$$ -/
theorem randomisedTrapezoidal_almost_sure_convergence {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {g g' : ℝ → EuclideanSpace ℝ (Fin d)}
    {T σ p ε : ℝ} (hreg : HasFracSobolevReg g g' T σ p)
    {h : ℕ → ℝ} (hh_pos : ∀ m, 0 < h m) (hh_lt_one : ∀ m, h m < 1) (hh_sum : Summable h)
    {τ : ℕ → ℕ → Ω → ℝ} (hτ : ∀ m, IsIIDUniformUnit P (Nat.floor (T / h m)) (τ m))
    (hε_pos : 0 < ε) :
    ∃ (m₀ : Ω → ℕ) (A : Set Ω),
      Measurable m₀ ∧ MeasurableSet A ∧ P A = 1 ∧
        ∀ ω ∈ A, ∀ m ≥ m₀ ω, ∀ n ≤ Nat.floor (T / h m),
          ‖stepPartialIntegral g (h m) n - stepRandomisedTrapezoidal g (h m) (τ m) n ω‖ ≤
            h m ^ (1 / 2 + σ - ε) := by
  let gC := clipToInterval g T
  have hgC_cont : Continuous gC := continuous_clipToInterval hreg.T_pos.le hreg.continuousOn
  let N : ℕ → ℕ := fun m ↦ Nat.floor (T / h m)
  have hNh_le : ∀ m, (N m : ℝ) * h m ≤ T := fun m ↦ by
    have hfl : (N m : ℝ) ≤ T / h m :=
      Nat.floor_le (div_nonneg hreg.T_pos.le (hh_pos m).le)
    exact (mul_le_mul_of_nonneg_right hfl (hh_pos m).le).trans_eq
      (div_mul_cancel₀ T (hh_pos m).ne')
  let M : ℕ → Ω → ℝ := fun m ω ↦
    partialSups
      (fun k ω' ↦ ‖stepPartialIntegral gC (h m) k - stepRandomisedTrapezoidal gC (h m) (τ m) k ω'‖)
      (N m) ω
  have hM_meas : ∀ m, Measurable (M m) := fun m ↦ by
    have hM_eq : M m = fun ω ↦ partialSups
        (fun k ↦ ‖stepPartialIntegral gC (h m) k - stepRandomisedTrapezoidal gC (h m) (τ m) k ω‖)
        (N m) := by
      ext ω; dsimp only [M]; rw [Pi.partialSups_apply]
    rw [hM_eq]
    exact measurable_partialSups_nat_le fun k hk ↦
      ((measurable_const (a := stepPartialIntegral gC (h m) k)).sub
        (measurable_stepRandomisedTrapezoidal_of_continuous hgC_cont (h m) (N := N m)
          (fun i hi ↦ (hτ m).measurable hi) hk)).norm
  let G_m : ℕ → Set Ω := fun m ↦ {ω | ∀ i < N m, τ m i ω ∈ Set.Icc 0 1}
  have hGm_meas : ∀ m, MeasurableSet (G_m m) := fun m ↦ by
    have heq : G_m m = ⋂ i ∈ Finset.range (N m), (τ m i) ⁻¹' Set.Icc 0 1 := by
      ext ω; simp [G_m, Finset.mem_range]
    rw [heq]
    exact Finset.measurableSet_biInter _ fun i hi ↦
      (hτ m).measurable (Finset.mem_range.mp hi) measurableSet_Icc
  have hGm_ae : ∀ m, ∀ᵐ ω ∂P, ω ∈ G_m m := fun m ↦ (hτ m).ae_all_mem_Icc
  let G : Set Ω := ⋂ m : ℕ, G_m m
  have hG_meas : MeasurableSet G := MeasurableSet.iInter hGm_meas
  have hG_ae : ∀ᵐ ω ∂P, ω ∈ G := by
    simp only [G, Set.mem_iInter]
    exact ae_all_iff.mpr hGm_ae
  have hM_eq_on_Gm : ∀ m, ∀ ω ∈ G_m m,
      M m ω = partialSups
        (fun k ↦ ‖stepPartialIntegral g (h m) k - stepRandomisedTrapezoidal g (h m) (τ m) k ω‖)
        (N m) := by
    intro m ω hωm
    dsimp only [M]
    rw [Pi.partialSups_apply]
    refine partialSups_congr_le fun k hkN ↦ ?_
    have hkh : (k : ℝ) * h m ≤ T :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkN) (hh_pos m).le).trans (hNh_le m)
    rw [stepPartialIntegral_clipToInterval_eq g (hh_pos m) hkh,
      stepRandomisedTrapezoidal_clipToInterval_eq g (hh_pos m) hkN (hNh_le m) hωm]
  have hM_eq_on_G : ∀ m, ∀ ω ∈ G,
      M m ω = partialSups
        (fun k ↦ ‖stepPartialIntegral g (h m) k - stepRandomisedTrapezoidal g (h m) (τ m) k ω‖)
        (N m) := fun m ω hω ↦ hM_eq_on_Gm m ω (Set.mem_iInter.mp hω m)
  let E_m : ℕ → Set Ω := fun m ↦ {ω | h m ^ (1 / 2 + σ - ε) < M m ω}
  have hEm_meas : ∀ m, MeasurableSet (E_m m) := fun m ↦
    measurableSet_lt measurable_const (hM_meas m)
  have hEm_zero_of_N0 : ∀ m, N m = 0 → P.real (E_m m) = 0 := by
    intro m hN0
    have hemp : E_m m = ∅ := by
      ext ω
      have hM0 : M m ω = 0 := by
        simp [M, hN0, stepPartialIntegral_zero, stepRandomisedTrapezoidal_zero]
      simp only [E_m, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, hM0]
      exact (Real.rpow_pos_of_pos (hh_pos m) _).le
    rw [hemp, measureReal_empty]
  let K : ℝ := 2 * T ^ ((p - 2) / (2 * p)) * fracSobolevNorm g g' T σ p
  have hK_nn : 0 ≤ K :=
    mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hreg.T_pos.le _))
      (fracSobolevNorm_nonneg g g' T σ p)
  have hexists_const : ∃ C : ℝ, 0 ≤ C ∧ ∀ m, P.real (E_m m) ≤ C * h m := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · refine ⟨0, le_rfl, fun m ↦ ?_⟩
      have hemp : E_m m = ∅ := by
        ext ω
        have hM0 : M m ω = 0 := by
          dsimp only [M]
          rw [Pi.partialSups_apply]
          exact partialSups_eq_zero_of_le fun k _ ↦ norm_eq_zero.mpr (Subsingleton.elim _ _)
        simp only [E_m, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, hM0]
        exact (Real.rpow_pos_of_pos (hh_pos m) _).le
      rw [hemp, measureReal_empty, zero_mul]
    · rcases eq_or_lt_of_le hK_nn with hK0 | hK_pos
      · refine ⟨0, le_rfl, fun m ↦ ?_⟩
        rw [zero_mul]
        rcases Nat.eq_zero_or_pos (N m) with hN0 | hNm
        · exact (hEm_zero_of_N0 m hN0).le
        · have hTm_pos : 0 < (N m : ℝ) * h m := mul_pos (Nat.cast_pos.mpr hNm) (hh_pos m)
          obtain ⟨hreg_m, hnorm_m⟩ := hreg.restrict hTm_pos (hNh_le m)
          have hstep_m : gridStep ((N m : ℝ) * h m) (N m) = h m := by
            rw [gridStep_apply, mul_div_cancel_left₀ (h m) (Nat.cast_ne_zero.mpr hNm.ne')]
          obtain ⟨M_m, _, hMm_bd, hMm_sum⟩ := exists_det_bound_rtqIncrement hreg_m hNm
          rw [hstep_m] at hMm_sum
          have hexp_nn : 0 ≤ (p - 2) / (2 * p) :=
            div_nonneg (sub_nonneg.mpr hreg.two_le_p)
              (mul_nonneg zero_le_two (le_trans zero_le_two hreg.two_le_p))
          have hT_mono : ((N m : ℝ) * h m) ^ ((p - 2) / (2 * p)) ≤ T ^ ((p - 2) / (2 * p)) :=
            Real.rpow_le_rpow hTm_pos.le (hNh_le m) hexp_nn
          have hsum_le0 : (∑ i ∈ Finset.range (N m), M_m i ^ 2) ^ (1 / 2 : ℝ) ≤ 0 := by
            calc (∑ i ∈ Finset.range (N m), M_m i ^ 2) ^ (1 / 2 : ℝ) ≤
                  2 * ((N m : ℝ) * h m) ^ ((p - 2) / (2 * p)) * h m ^ (1 / 2 + σ) *
                    fracSobolevNorm g g' ((N m : ℝ) * h m) σ p := hMm_sum
              _ = (2 * ((N m : ℝ) * h m) ^ ((p - 2) / (2 * p)) *
                    fracSobolevNorm g g' ((N m : ℝ) * h m) σ p) * h m ^ (1 / 2 + σ) := by ring
              _ ≤ K * h m ^ (1 / 2 + σ) := by
                  have h1 : 2 * ((N m : ℝ) * h m) ^ ((p - 2) / (2 * p)) ≤
                      2 * T ^ ((p - 2) / (2 * p)) :=
                    mul_le_mul_of_nonneg_left hT_mono zero_le_two
                  have h2 := mul_le_mul h1 hnorm_m (fracSobolevNorm_nonneg _ _ _ _ _)
                    (mul_nonneg zero_le_two (Real.rpow_nonneg hreg.T_pos.le _))
                  exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (hh_pos m).le _)
              _ = 0 := by rw [← hK0, zero_mul]
          have hMmi_zero : ∀ i < N m, M_m i = 0 := by
            have hsq0 : ∑ i ∈ Finset.range (N m), M_m i ^ 2 = 0 := by
              have hle := Real.rpow_le_rpow
                (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _) hsum_le0
                (by norm_num : (0 : ℝ) ≤ 2)
              rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
                show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one,
                Real.zero_rpow (by norm_num)] at hle
              exact le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            intro i hi
            have hsqi : M_m i ^ 2 = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsq0 i
                (Finset.mem_range.mpr hi)
            exact sq_eq_zero_iff.mp hsqi
          have hdisj : E_m m ∩ G_m m = ∅ := by
            ext ω
            simp only [Set.mem_inter_iff, E_m, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
              iff_false, not_and]
            intro hωE hωG
            rw [hM_eq_on_Gm m ω hωG] at hωE
            have hsup0 : partialSups
                (fun k ↦ ‖stepPartialIntegral g (h m) k -
                  stepRandomisedTrapezoidal g (h m) (τ m) k ω‖) (N m) = 0 := by
              refine partialSups_eq_zero_of_le fun k hkN ↦ ?_
              rw [← hstep_m, ← partialIntegral_eq_stepPartialIntegral,
                ← randomisedTrapezoidal_eq_stepRandomisedTrapezoidal,
                ← min_eq_left hkN, ← rtqStoppedError_apply,
                rtqStoppedError_eq_sum hTm_pos.le hreg_m.continuousOn (N m) (τ m) k ω,
                min_eq_left hkN]
              refine norm_eq_zero.mpr (Finset.sum_eq_zero fun i hi ↦ ?_)
              have hiN : i < N m := lt_of_lt_of_le (Finset.mem_range.mp hi) hkN
              have hle := (hMm_bd i hiN ω (hωG i hiN)).trans_eq (hMmi_zero i hiN)
              exact norm_le_zero_iff.mp hle
            rw [hsup0] at hωE
            exact not_lt.mpr (Real.rpow_pos_of_pos (hh_pos m) _).le hωE
          have hGc0_enn : P (G_m m)ᶜ = 0 := ae_iff.mp (hGm_ae m)
          have hGc0 : P.real (G_m m)ᶜ = 0 := by rw [Measure.real, hGc0_enn, ENNReal.toReal_zero]
          have hcov : E_m m ⊆ (E_m m ∩ G_m m) ∪ (G_m m)ᶜ := fun ω hω ↦
            if hG : ω ∈ G_m m then Or.inl ⟨hω, hG⟩ else Or.inr hG
          calc P.real (E_m m) ≤ P.real ((E_m m ∩ G_m m) ∪ (G_m m)ᶜ) := measureReal_mono hcov
            _ ≤ P.real (E_m m ∩ G_m m) + P.real (G_m m)ᶜ := measureReal_union_le _ _
            _ = 0 := by rw [hdisj, measureReal_empty, hGc0, add_zero]
      · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
        let c : ℝ := 1 / (2 * (d : ℝ) * K ^ 2)
        have hc_pos : 0 < c :=
          div_pos zero_lt_one (mul_pos (mul_pos zero_lt_two hd_pos) (sq_pos_of_pos hK_pos))
        let k : ℕ := Nat.ceil (1 / ε) + 1
        have hk1 : 1 ≤ k := Nat.le_add_left 1 _
        have hk_eps : 2 ≤ 2 * (k : ℝ) * ε := by
          have hceil : 1 / ε ≤ (k : ℝ) :=
            (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast Nat.le_succ _)
          have h1 : 1 ≤ (k : ℝ) * ε := by
            have := mul_le_mul_of_nonneg_right hceil hε_pos.le
            rwa [div_mul_cancel₀ 1 hε_pos.ne'] at this
          linarith
        let C : ℝ := (T + 1) * (d : ℝ) * 2 * ((k : ℝ) / c) ^ k
        have hC_nn : 0 ≤ C :=
          mul_nonneg
            (mul_nonneg (mul_nonneg (by linarith [hreg.T_pos]) hd_pos.le) zero_le_two)
            (pow_nonneg (div_nonneg (Nat.cast_nonneg k) hc_pos.le) k)
        refine ⟨C, hC_nn, fun m ↦ ?_⟩
        rcases Nat.eq_zero_or_pos (N m) with hN0 | hNm
        · rw [hEm_zero_of_N0 m hN0]
          exact mul_nonneg hC_nn (hh_pos m).le
        · have hTm_pos : 0 < (N m : ℝ) * h m := mul_pos (Nat.cast_pos.mpr hNm) (hh_pos m)
          obtain ⟨hreg_m, hnorm_m⟩ := hreg.restrict hTm_pos (hNh_le m)
          have hstep_m : gridStep ((N m : ℝ) * h m) (N m) = h m := by
            rw [gridStep_apply, mul_div_cancel_left₀ (h m) (Nat.cast_ne_zero.mpr hNm.ne')]
          obtain ⟨M_m, hMm_nn, hMm_bd, hMm_sum⟩ := exists_det_bound_rtqIncrement hreg_m hNm
          rw [hstep_m] at hMm_sum
          have hexp_nn : 0 ≤ (p - 2) / (2 * p) :=
            div_nonneg (sub_nonneg.mpr hreg.two_le_p)
              (mul_nonneg zero_le_two (le_trans zero_le_two hreg.two_le_p))
          have hT_mono : ((N m : ℝ) * h m) ^ ((p - 2) / (2 * p)) ≤ T ^ ((p - 2) / (2 * p)) :=
            Real.rpow_le_rpow hTm_pos.le (hNh_le m) hexp_nn
          have hsum_rpow : (∑ i ∈ Finset.range (N m), M_m i ^ 2) ^ (1 / 2 : ℝ) ≤
              K * h m ^ (1 / 2 + σ) := by
            calc (∑ i ∈ Finset.range (N m), M_m i ^ 2) ^ (1 / 2 : ℝ) ≤
                  2 * ((N m : ℝ) * h m) ^ ((p - 2) / (2 * p)) * h m ^ (1 / 2 + σ) *
                    fracSobolevNorm g g' ((N m : ℝ) * h m) σ p := hMm_sum
              _ = (2 * ((N m : ℝ) * h m) ^ ((p - 2) / (2 * p)) *
                    fracSobolevNorm g g' ((N m : ℝ) * h m) σ p) * h m ^ (1 / 2 + σ) := by ring
              _ ≤ K * h m ^ (1 / 2 + σ) := by
                  have h1 : 2 * ((N m : ℝ) * h m) ^ ((p - 2) / (2 * p)) ≤
                      2 * T ^ ((p - 2) / (2 * p)) :=
                    mul_le_mul_of_nonneg_left hT_mono zero_le_two
                  have h2 := mul_le_mul h1 hnorm_m (fracSobolevNorm_nonneg _ _ _ _ _)
                    (mul_nonneg zero_le_two (Real.rpow_nonneg hreg.T_pos.le _))
                  exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (hh_pos m).le _)
          let S2 : ℝ := K ^ 2 * h m ^ (1 + 2 * σ)
          have hS2 : ∑ i ∈ Finset.range (N m), M_m i ^ 2 ≤ S2 := by
            have hsq := pow_le_pow_left₀
              (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _) hsum_rpow 2
            rw [← Real.rpow_natCast ((∑ i ∈ Finset.range (N m), M_m i ^ 2) ^ (1 / 2 : ℝ)) 2,
              ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
              show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one,
              mul_pow, ← Real.rpow_natCast (h m ^ (1 / 2 + σ)) 2,
              ← Real.rpow_mul (hh_pos m).le,
              show (1 / 2 + σ) * ((2 : ℕ) : ℝ) = 1 + 2 * σ by norm_num; ring] at hsq
            exact hsq
          let r : ℝ := h m ^ (1 / 2 + σ - ε) / Real.sqrt d
          have hr_pos : 0 < r :=
            div_pos (Real.rpow_pos_of_pos (hh_pos m) _) (Real.sqrt_pos.mpr hd_pos)
          let B_nj : ℕ → Fin d → Set Ω := fun n j ↦
            {ω | r ≤ |(∑ i ∈ Finset.range n,
              rtqIncrement g ((N m : ℝ) * h m) (N m) (τ m) i ω) j|}
          have hsub_union : E_m m ∩ G_m m ⊆
              ⋃ n ∈ Finset.range (N m + 1), ⋃ j : Fin d, B_nj n j := by
            intro ω ⟨hωE, hωG⟩
            simp only [E_m, Set.mem_ofPred_eq] at hωE
            rw [hM_eq_on_Gm m ω hωG] at hωE
            rcases exists_le_of_lt_partialSups hωE with ⟨n, hnN, hn_gt⟩
            rw [← hstep_m, ← partialIntegral_eq_stepPartialIntegral,
              ← randomisedTrapezoidal_eq_stepRandomisedTrapezoidal,
              ← min_eq_left hnN, ← rtqStoppedError_apply,
              rtqStoppedError_eq_sum hTm_pos.le hreg_m.continuousOn (N m) (τ m) n ω,
              min_eq_left hnN, hstep_m] at hn_gt
            rcases exists_coord_ge_div_sqrt hd _ (Real.rpow_pos_of_pos (hh_pos m) _).le hn_gt with
              ⟨j, hj⟩
            simp only [Set.mem_iUnion, Finset.mem_range, B_nj, Set.mem_ofPred_eq]
            exact ⟨n, Nat.lt_succ_of_le hnN, j, hj⟩
          have hexp_eq : -r ^ 2 / (2 * S2) = -c * h m ^ (-2 * ε) := by
            dsimp only [r, S2, c]
            rw [div_pow, Real.sq_sqrt hd_pos.le,
              ← Real.rpow_natCast (h m ^ (1 / 2 + σ - ε)) 2,
              ← Real.rpow_mul (hh_pos m).le,
              show (1 / 2 + σ - ε) * ((2 : ℕ) : ℝ) = (1 + 2 * σ) + (-2 * ε) by norm_num; ring,
              Real.rpow_add (hh_pos m)]
            have hpow_ne : h m ^ (1 + 2 * σ) ≠ 0 := (Real.rpow_pos_of_pos (hh_pos m) _).ne'
            field_simp [hd_pos.ne', hK_pos.ne', hpow_ne]
          have htail_each : ∀ n ∈ Finset.range (N m + 1), ∀ j : Fin d,
              P.real (B_nj n j) ≤ 2 * (((k : ℝ) / c) ^ k * h m ^ 2) := by
            intro n hn j
            have hnN : n ≤ N m := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
            have hh1 := hoeffding_rtq_coord_bound hreg_m (hτ m) hNm hMm_nn hMm_bd hS2
              hnN j hr_pos.le
            rw [hexp_eq] at hh1
            have hexp2 := exp_neg_le_rpow_div (ε := ε) hc_pos (hh_pos m) hk1
            have hrpow_le : h m ^ (2 * (k : ℝ) * ε) ≤ h m ^ 2 := by
              rw [← Real.rpow_natCast (h m) 2]
              exact Real.rpow_le_rpow_of_exponent_ge (hh_pos m) (hh_lt_one m).le
                (by simpa using hk_eps)
            exact hh1.trans (mul_le_mul_of_nonneg_left
              (hexp2.trans (mul_le_mul_of_nonneg_left hrpow_le
                (pow_nonneg (div_nonneg (Nat.cast_nonneg k) hc_pos.le) k))) zero_le_two)
          have hN_le : (N m : ℝ) + 1 ≤ (T + 1) * (h m)⁻¹ := by
            have hfl : (N m : ℝ) ≤ T / h m :=
              Nat.floor_le (div_nonneg hreg.T_pos.le (hh_pos m).le)
            calc (N m : ℝ) + 1 ≤ T / h m + 1 := by linarith
              _ = (T + h m) * (h m)⁻¹ := by
                  rw [div_eq_mul_inv, add_mul, mul_inv_cancel₀ (hh_pos m).ne']
              _ ≤ (T + 1) * (h m)⁻¹ :=
                  mul_le_mul_of_nonneg_right (by linarith [hh_lt_one m])
                    (inv_nonneg.mpr (hh_pos m).le)
          have hGc0_enn : P (G_m m)ᶜ = 0 := ae_iff.mp (hGm_ae m)
          have hGc0 : P.real (G_m m)ᶜ = 0 := by rw [Measure.real, hGc0_enn, ENNReal.toReal_zero]
          have hcov : E_m m ⊆ (E_m m ∩ G_m m) ∪ (G_m m)ᶜ := fun ω hω ↦
            if hG : ω ∈ G_m m then Or.inl ⟨hω, hG⟩ else Or.inr hG
          calc P.real (E_m m) ≤ P.real ((E_m m ∩ G_m m) ∪ (G_m m)ᶜ) := measureReal_mono hcov
            _ ≤ P.real (E_m m ∩ G_m m) + P.real (G_m m)ᶜ := measureReal_union_le _ _
            _ = P.real (E_m m ∩ G_m m) := by rw [hGc0, add_zero]
            _ ≤ P.real (⋃ n ∈ Finset.range (N m + 1), ⋃ j : Fin d, B_nj n j) :=
                measureReal_mono hsub_union (measure_ne_top P _)
            _ ≤ ∑ n ∈ Finset.range (N m + 1), P.real (⋃ j : Fin d, B_nj n j) :=
                measureReal_biUnion_finset_le _ _
            _ ≤ ∑ n ∈ Finset.range (N m + 1), ∑ j : Fin d, P.real (B_nj n j) :=
                Finset.sum_le_sum fun n _ ↦ measureReal_iUnion_fintype_le _
            _ ≤ ∑ _n ∈ Finset.range (N m + 1), ∑ _j : Fin d,
                  (2 * (((k : ℝ) / c) ^ k * h m ^ 2)) :=
                Finset.sum_le_sum fun n hn ↦ Finset.sum_le_sum fun j _ ↦ htail_each n hn j
            _ = ((N m : ℝ) + 1) * ((d : ℝ) * (2 * (((k : ℝ) / c) ^ k * h m ^ 2))) := by
                simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((T + 1) * (h m)⁻¹) * ((d : ℝ) * (2 * (((k : ℝ) / c) ^ k * h m ^ 2))) :=
                mul_le_mul_of_nonneg_right hN_le
                  (mul_nonneg hd_pos.le (mul_nonneg zero_le_two
                    (mul_nonneg (pow_nonneg (div_nonneg (Nat.cast_nonneg k) hc_pos.le) k)
                      (sq_nonneg _))))
            _ = C * h m := by
                dsimp only [C]
                have hinv : (h m)⁻¹ * h m ^ 2 = h m := by
                  rw [sq, ← mul_assoc, inv_mul_cancel₀ (hh_pos m).ne', one_mul]
                calc ((T + 1) * (h m)⁻¹) * ((d : ℝ) * (2 * (((k : ℝ) / c) ^ k * h m ^ 2))) =
                      ((T + 1) * (d : ℝ) * 2 * ((k : ℝ) / c) ^ k) * ((h m)⁻¹ * h m ^ 2) := by
                      ring
                  _ = ((T + 1) * (d : ℝ) * 2 * ((k : ℝ) / c) ^ k) * h m := by rw [hinv]
  rcases hexists_const with ⟨C_bound, _, hEm_real_le⟩
  have hsum_Em : (∑' m, P (E_m m)) ≠ ⊤ := by
    have hsumm_real : Summable (fun m ↦ P.real (E_m m)) :=
      Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hEm_real_le (hh_sum.mul_left C_bound)
    have heq_enn : (fun m ↦ P (E_m m)) = fun m ↦ ENNReal.ofReal (P.real (E_m m)) := by
      ext m; rw [ofReal_measureReal]
    rw [heq_enn, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsumm_real]
    exact ENNReal.ofReal_ne_top
  have hbc : ∀ᵐ ω ∂P, ∀ᶠ m in atTop, ω ∉ E_m m := ae_eventually_notMem hsum_Em
  let B : ℕ → Set Ω := fun m ↦ G ∩ (E_m m)ᶜ
  have hB_meas : ∀ m, MeasurableSet (B m) := fun m ↦ hG_meas.inter (hEm_meas m).compl
  let A : Set Ω := ⋃ k : ℕ, ⋂ m ≥ k, B m
  let m₀ : Ω → ℕ := fun ω ↦ sInf {k : ℕ | ∀ m ≥ k, ω ∈ B m}
  have hA_meas : MeasurableSet A :=
    MeasurableSet.iUnion fun k ↦ MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦ hB_meas m
  have hm₀_meas : Measurable m₀ := measurable_nat_sInf_upward hB_meas
  have hA_ae : ∀ᵐ ω ∂P, ω ∈ A := by
    filter_upwards [hG_ae, hbc] with ω hωG hωbc
    rw [eventually_atTop] at hωbc
    rcases hωbc with ⟨k, hk⟩
    simp only [A, B, Set.mem_iUnion, Set.mem_iInter, Set.mem_inter_iff, Set.mem_compl_iff]
    exact ⟨k, fun m hm ↦ ⟨hωG, hk m hm⟩⟩
  have hA_prob : P A = 1 := by
    have hcompl0 : P Aᶜ = 0 := ae_iff.mp hA_ae
    have huniv : P A + P Aᶜ = P Set.univ := measure_add_measure_compl hA_meas
    rw [hcompl0, add_zero, measure_univ] at huniv
    exact huniv
  refine ⟨m₀, A, hm₀_meas, hA_meas, hA_prob, ?_⟩
  intro ω hωA m hm n hn
  have hne : {k : ℕ | ∀ r ≥ k, ω ∈ B r}.Nonempty := by
    simp only [A, Set.mem_iUnion, Set.mem_iInter] at hωA
    rcases hωA with ⟨k, hk⟩
    exact ⟨k, hk⟩
  have hm_mem : ω ∈ B m := (Nat.sInf_mem hne) m hm
  have hωG : ω ∈ G := hm_mem.1
  have hωnotE : ω ∉ E_m m := hm_mem.2
  simp only [E_m, Set.mem_ofPred_eq, not_lt] at hωnotE
  rw [hM_eq_on_G m ω hωG] at hωnotE
  have hle_sup :
      ‖stepPartialIntegral g (h m) n - stepRandomisedTrapezoidal g (h m) (τ m) n ω‖ ≤
        partialSups
          (fun k ↦ ‖stepPartialIntegral g (h m) k -
            stepRandomisedTrapezoidal g (h m) (τ m) k ω‖) (N m) :=
    le_partialSups_of_le
      (fun k ↦ ‖stepPartialIntegral g (h m) k -
        stepRandomisedTrapezoidal g (h m) (τ m) k ω‖) hn
  exact hle_sup.trans hωnotE

/-- Specialization of Theorem 3.3 to
$\epsilon \in (0, 1/2)$ as stated in `main_v3.tex`, Section 3.2. -/
theorem randomisedTrapezoidal_almost_sure_convergence_Ioo {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {g g' : ℝ → EuclideanSpace ℝ (Fin d)}
    {T σ p : ℝ} (hreg : HasFracSobolevReg g g' T σ p)
    {h : ℕ → ℝ} (hh_pos : ∀ m, 0 < h m) (hh_lt_one : ∀ m, h m < 1) (hh_sum : Summable h)
    {τ : ℕ → ℕ → Ω → ℝ} (hτ : ∀ m, IsIIDUniformUnit P (Nat.floor (T / h m)) (τ m))
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ (m₀ : Ω → ℕ) (A : Set Ω),
      Measurable m₀ ∧ MeasurableSet A ∧ P A = 1 ∧
        ∀ ω ∈ A, ∀ m ≥ m₀ ω, ∀ n ≤ Nat.floor (T / h m),
          ‖stepPartialIntegral g (h m) n - stepRandomisedTrapezoidal g (h m) (τ m) n ω‖ ≤
            h m ^ (1 / 2 + σ - ε) :=
  randomisedTrapezoidal_almost_sure_convergence hreg hh_pos hh_lt_one hh_sum hτ hε.1

end AlmostSureConvergence

end Papers.arxiv_2011_15086
