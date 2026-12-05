module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Goutam Haldar, "Uniqueness of a meromorphic
   function and its linear difference polynomial sharing two sets with finite weight",
   arXiv:2009.12854, https://arxiv.org/abs/2009.12854. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_12854.Defs

import PaperLib.Analysis.Complex.CasoratiWeierstrass
import PaperLib.Analysis.Nevanlinna.SecondMainTheorem
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Meromorphic.RCLike

/-!
# Section 1 Examples and Example 1.4 Disproof

Formalization of Section 1 examples from `main.tex`
(`arXiv:2009.12854v1`, lines 143--167), plus the refutation and repair of `Example 1.4`.

## Main declarations

* `Papers.arxiv_2009_12854.exampleL146Theta`, `Papers.arxiv_2009_12854.exampleL146Set`,
  `Papers.arxiv_2009_12854.exampleL146Theta_pow_four_notMem_literal`,
  `Papers.arxiv_2009_12854.literalSetL146_eq`,
  `Papers.arxiv_2009_12854.exampleL146Set_eq_roots`,
  `Papers.arxiv_2009_12854.exampleL146Fn_sharesSet`,
  `Papers.arxiv_2009_12854.exampleL146Fn_sharesValue_top`,
  `Papers.arxiv_2009_12854.exampleL146Fn_not_eventuallyEq_fwdDiff`
* `Papers.arxiv_2009_12854.exampleL151Fn`,
  `Papers.arxiv_2009_12854.exampleL151Fn_not_finiteOrder`,
  `Papers.arxiv_2009_12854.exampleL151Fn_sharesSet`
* `Papers.arxiv_2009_12854.example11_eval`, `Papers.arxiv_2009_12854.example12_eval`,
  `Papers.arxiv_2009_12854.example13_eval`, `Papers.arxiv_2009_12854.example13_exists_shifts`
* `Papers.arxiv_2009_12854.example_1_4_disproof`,
  `Papers.arxiv_2009_12854.example_1_4_repaired`,
  `Papers.arxiv_2009_12854.example14WitnessP_spec`

## Source correspondence

* `main.tex` (`arXiv:2009.12854v1`):
  - Lines 146--147: unnumbered example for `P(z) = z^5 - 1`.
  - Lines 151--153: infinite-order example `2^{z/c} e^{\sin(2\pi z/c)} / (\sin(2\pi z/c) - 1)`.
  - Lines 157--164 (`\label{1.1}`--`\label{1.3}`): `Examples 1.1--1.3`.
  - Lines 165--167: `Example 1.4` disproof and repair.

## Formalization Notes

* Line 146 writes `{1, \theta, \theta^2, \theta^3, \theta^5}` (`\theta^5 = 1`), omitting `\theta^4`.
* `Example 1.4` (`\label{1.4}`, lines 165--167) selects `p = n\pi` (`n \in \mathbb{Z}`), which
  violates `p \ne 0` when `n = 0` and gives `L(z, f) = 2f(z) \ne f(z)` for every nonzero `n`.
-/

public section

open Filter Function MeromorphicOn Metric Polynomial Real Set ValueDistribution
open scoped fwdDiff Topology

namespace Papers.arxiv_2009_12854

section Helpers

private lemma mero_of_diff {f : ℂ → ℂ} (hf : Differentiable ℂ f) : Meromorphic f :=
  fun z ↦ (hf.analyticAt z).meromorphicAt
private lemma char_top_congr_cod {f g : ℂ → ℂ} (hfg : f =ᶠ[codiscrete ℂ] g) :
    characteristic f ⊤ =ᶠ[atTop] characteristic g ⊤ :=
  (eventually_ge_atTop (1 : ℝ)).mono fun _ h ↦ characteristic_congr_codiscrete hfg (by linarith)
private lemma hasOrderLE_congr_cod {f g : ℂ → ℂ} (hfg : f =ᶠ[codiscrete ℂ] g) (σ : ℝ) :
    HasOrderLE f σ ↔ HasOrderLE g σ := by
  simp only [hasOrderLE_iff]
  exact forall₂_congr fun _ _ ↦ ⟨fun h ↦ h.congr' (char_top_congr_cod hfg) .rfl,
    fun h ↦ h.congr' (char_top_congr_cod hfg).symm .rfl⟩
private lemma isTransc_of_codiscrete_eq {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hfg : f =ᶠ[codiscrete ℂ] g) (hg : IsTranscendental g) : IsTranscendental f := by
  have heq := char_top_congr_cod hfg; rw [isTranscendental_def] at hg ⊢
  exact ⟨hf, by filter_upwards [heq, hg.2.1] with r hr hp; rwa [hr],
    hg.2.2.congr' (heq.mono fun r hr ↦ by dsimp only; rw [hr])⟩
private lemma meroOrderAt_ne_top_of_diff {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    {z₀ : ℂ} (hz₀ : h z₀ ≠ 0) (z : ℂ) : meromorphicOrderAt h z ≠ ⊤ := fun htop ↦ by
  have h0 := (Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero
    (mero_of_diff hh)).mp ⟨z, htop⟩
  exact hz₀ (((hh z₀).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    continuousAt_const).mp (mem_codiscrete_iff_forall_mem_nhdsNE.mp h0 z₀)).eq_of_nhds
private lemma codiscrete_ne_zero_of_diff {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    {z₀ : ℂ} (hz₀ : h z₀ ≠ 0) : {z : ℂ | h z ≠ 0} ∈ codiscrete ℂ :=
  (mero_of_diff hh).meromorphicOn.codiscreteWithin_setOfPred_ne_zero
    fun z _ ↦ meroOrderAt_ne_top_of_diff hh hz₀ z
private lemma eventuallyEq_cod_fwdDiff_iter {f g : ℂ → ℂ} (hfg : f =ᶠ[codiscrete ℂ] g)
    (c : ℂ) (k : ℕ) : (Δ_[c])^[k] f =ᶠ[codiscrete ℂ] (Δ_[c])^[k] g := by
  induction k with | zero => exact hfg | succ k ih =>
    simp only [Function.iterate_succ_apply']
    have hsh : (fun z ↦ (Δ_[c])^[k] f (z + c)) =ᶠ[codiscrete ℂ]
        fun z ↦ (Δ_[c])^[k] g (z + c) := mem_codiscrete_iff_forall_mem_nhdsNE.mpr fun x ↦
      Tendsto.eventually (Filter.map_add_right_nhdsNE (c := c) (a := x)).le
        (mem_codiscrete_iff_forall_mem_nhdsNE.mp ih (x + c))
    filter_upwards [ih, hsh] with z hz hzc; change _ - _ = _ - _; rw [hzc, hz]
private lemma not_const_cod (g : ℂ → ℂ) (α β : ℂ) (hg : ∀ z, g z = α) (hne : α ≠ β) :
    ¬ (g =ᶠ[codiscrete ℂ] fun _ ↦ β) := fun h ↦
  let ⟨z, hz⟩ := Filter.Eventually.exists (mem_codiscrete_iff_forall_mem_nhdsNE.mp h 0)
  hne ((hg z).symm.trans hz)
private lemma not_sumOne_const {k : ℕ} (b : Fin (k + 1) → ℂ → ℂ) (s : ℂ)
    (hs : ∀ z, ∑ j, b j z = s) (hne : s ≠ 1) : ¬ SatisfiesSumOne b :=
  (satisfiesSumOne_def b).not.mpr (not_const_cod _ s 1 hs hne)
private lemma not_sumZero_const {k : ℕ} (b : Fin (k + 1) → ℂ → ℂ) (s : ℂ)
    (hs : ∀ z, ∑ j, b j z = s) (hne : s ≠ 0) : ¬ SatisfiesSumZero b :=
  (satisfiesSumZero_def b).not.mpr (not_const_cod _ s 0 hs hne)
private lemma isLinearDiffCoeffs_const {k : ℕ} {f : ℂ → ℂ} (hf : IsTranscendental f)
    {b : Fin (k + 1) → ℂ → ℂ} (hc : ∀ j, ∃ α : ℂ, b j = fun _ ↦ α)
    (htop : b ⟨k, Nat.lt_succ_self k⟩ 0 ≠ 0) : IsLinearDiffCoeffs f b :=
  (isLinearDiffCoeffs_def f b).mpr ⟨fun j ↦ (hc j).elim fun α hα ↦ hα ▸
    isSmallFunction_const hf α, let ⟨α, hα⟩ := hc ⟨k, Nat.lt_succ_self k⟩; not_const_cod _ α 0
      (fun z ↦ by simp [hα]) (by simpa [hα] using htop)⟩
private lemma isFiniteOrder_cexp_mul (a : ℂ) : IsFiniteNevanlinnaOrder
    (fun z : ℂ ↦ Complex.exp (a * z)) := (isFiniteNevanlinnaOrder_iff_isFiniteOrder
  (by fun_prop)).mpr (TauCeti.orderLE_cexp_mul a).isFiniteOrder
private lemma isFiniteOrder_const_add_cexp_pair (a b₁ b₂ α₁ α₂ : ℂ) : IsFiniteNevanlinnaOrder
    (fun z : ℂ ↦ a + b₁ * Complex.exp (α₁ * z) + b₂ * Complex.exp (α₂ * z)) :=
  (isFiniteNevanlinnaOrder_iff_isFiniteOrder (by fun_prop)).mpr (((TauCeti.orderLE_const a 1).add
    ((TauCeti.orderLE_cexp_mul α₁).const_mul b₁)).add
    ((TauCeti.orderLE_cexp_mul α₂).const_mul b₂)).isFiniteOrder
private lemma isFiniteOrder_mul {f g : ℂ → ℂ} (hmf : Meromorphic f) (hmg : Meromorphic g)
    (hf : IsFiniteNevanlinnaOrder f) (hg : IsFiniteNevanlinnaOrder g) :
    IsFiniteNevanlinnaOrder (f * g) :=
  nevanlinnaOrder_lt_top_iff.mp ((nevanlinnaOrder_mul_le hmf hmg).trans_lt
    (max_lt (nevanlinnaOrder_lt_top_iff.mpr hf) (nevanlinnaOrder_lt_top_iff.mpr hg)))
private lemma isFiniteOrder_div {f g : ℂ → ℂ} (hmf : Meromorphic f) (hmg : Meromorphic g)
    (hf : IsFiniteNevanlinnaOrder f) (hg : IsFiniteNevanlinnaOrder g) :
    IsFiniteNevanlinnaOrder (f / g) := by
  rw [div_eq_mul_inv, ← nevanlinnaOrder_lt_top_iff]
  refine (nevanlinnaOrder_mul_le hmf hmg.inv).trans_lt ?_
  rw [nevanlinnaOrder_inv hmg]
  exact max_lt (nevanlinnaOrder_lt_top_iff.mpr hf) (nevanlinnaOrder_lt_top_iff.mpr hg)
private lemma isTransc_cexp_mul {a : ℂ} (ha : a ≠ 0) :
    IsTranscendental (fun z : ℂ ↦ Complex.exp (a * z)) := by
  simpa using (Complex.isTranscendentalEntire_const_mul_exp_add
    (a := 1) (c := 0) one_ne_zero ha).isTranscendental
private lemma cexp_ofReal_log {x : ℝ} (hx : 0 < x) :
    Complex.exp (Real.log x : ℂ) = x := by rw [← Complex.ofReal_exp, Real.exp_log hx]
private lemma complex_sin_eq_exp_sub (w : ℂ) : Complex.sin w =
    (Complex.exp (w * Complex.I) - Complex.exp (-(w * Complex.I))) / (2 * Complex.I) := by
  change (Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I)) * Complex.I / 2 = _
  rw [show -w * Complex.I = -(w * Complex.I) by ring]; field_simp [Complex.I_ne_zero]
  rw [Complex.I_sq]; ring

end Helpers

/-! ### Unnumbered Example: `P(z) = z^5 - 1` (`main.tex:146`) -/

section ExampleL146

/-- The primitive fifth root of unity `θ = exp (2πi / 5)`. -/
noncomputable def exampleL146Theta : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)
/-- Definitional formula for `exampleL146Theta`. -/
theorem exampleL146Theta_def : exampleL146Theta =
    Complex.exp (2 * Real.pi * Complex.I / 5) := by unfold exampleL146Theta; rfl
/-- `exampleL146Theta ^ 5 = 1`. -/
theorem theta_pow_five_eq_one : exampleL146Theta ^ 5 = 1 := by
  rw [exampleL146Theta_def, ← Complex.exp_nat_mul]
  convert Complex.exp_two_pi_mul_I using 2; push_cast; ring
private lemma theta_pow_ne_one {j : ℕ} (hj0 : 0 < j) (hj5 : j < 5) :
    exampleL146Theta ^ j ≠ 1 := fun h ↦ by
  rw [exampleL146Theta_def, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have hjc : ((j : ℤ) : ℂ) = ((5 * n : ℤ) : ℂ) := mul_right_cancel₀
    (b := (2 : ℂ) * Real.pi * Complex.I) (by simp) (by push_cast; linear_combination 5 * hn)
  have : (j : ℤ) = 5 * n := by exact_mod_cast hjc
  omega
/-- `exampleL146Theta ≠ 1`. -/
theorem exampleL146Theta_ne_one : exampleL146Theta ≠ 1 := by
  simpa using theta_pow_ne_one (j := 1) (by omega) (by omega)
private lemma theta_pow_eq_iff {i j : ℕ} (hi : i < 5) (hj : j < 5) :
    exampleL146Theta ^ i = exampleL146Theta ^ j ↔ i = j := by
  refine ⟨fun hij ↦ ?_, fun h ↦ h ▸ rfl⟩
  wlog hle : i ≤ j generalizing i j; · exact (this hj hi hij.symm (le_of_not_ge hle)).symm
  rcases eq_or_lt_of_le hle with rfl | hlt; · rfl
  exact absurd (mul_left_cancel₀ (pow_ne_zero i (exampleL146Theta_def ▸ Complex.exp_ne_zero _))
    (by rw [← pow_add, Nat.add_sub_cancel' hle, hij, mul_one]))
    (theta_pow_ne_one (by omega) (by omega))
/-- Because `θ^5 = 1`, the literal set `{1, θ, θ^2, θ^3, θ^5}` omits `θ^4`. -/
theorem exampleL146Theta_pow_four_notMem_literal :
    exampleL146Theta ^ 4 ∉ ({(1 : ℂ), exampleL146Theta, exampleL146Theta ^ 2,
      exampleL146Theta ^ 3, exampleL146Theta ^ 5} : Set ℂ) := by
  simp only [mem_insert_iff, mem_singleton_iff, theta_pow_five_eq_one]
  have h {j : ℕ} (hj : j < 4) (he : exampleL146Theta ^ 4 = exampleL146Theta ^ j) : False :=
    absurd ((theta_pow_eq_iff (by omega) (by omega)).mp he) (by omega)
  rintro (e | e | e | e | e) <;> first | exact h (j := 0) (by omega) (by simpa using e) |
    exact h (j := 1) (by omega) (by simpa using e) | exact h (j := 2) (by omega) e |
    exact h (j := 3) (by omega) e
/-- The literal source set `{1, θ, θ^2, θ^3, θ^5}` equals `{1, θ, θ^2, θ^3}`. -/
theorem literalSetL146_eq : ({(1 : ℂ), exampleL146Theta, exampleL146Theta ^ 2,
    exampleL146Theta ^ 3, exampleL146Theta ^ 5} : Set ℂ) =
    {1, exampleL146Theta, exampleL146Theta ^ 2, exampleL146Theta ^ 3} := by
  ext z; simp only [mem_insert_iff, mem_singleton_iff, theta_pow_five_eq_one]; tauto
/-- The exact zero set `S = {1, θ, θ^2, θ^3, θ^4}` of `z^5 - 1` in `WithTop ℂ`. -/
noncomputable def exampleL146Set : Set (WithTop ℂ) := {((1 : ℂ) : WithTop ℂ),
  (exampleL146Theta : WithTop ℂ), ((exampleL146Theta ^ 2 : ℂ) : WithTop ℂ),
  ((exampleL146Theta ^ 3 : ℂ) : WithTop ℂ), ((exampleL146Theta ^ 4 : ℂ) : WithTop ℂ)}
/-- Definitional formula for `exampleL146Set`. -/
theorem exampleL146Set_def : exampleL146Set = {((1 : ℂ) : WithTop ℂ),
    (exampleL146Theta : WithTop ℂ), ((exampleL146Theta ^ 2 : ℂ) : WithTop ℂ),
    ((exampleL146Theta ^ 3 : ℂ) : WithTop ℂ), ((exampleL146Theta ^ 4 : ℂ) : WithTop ℂ)} := by
  unfold exampleL146Set; rfl
private lemma mem_exampleL146Set_iff (a : WithTop ℂ) :
    a ∈ exampleL146Set ↔ ∃ j : ℕ, j < 5 ∧ a = ((exampleL146Theta ^ j : ℂ) : WithTop ℂ) := by
  rw [exampleL146Set_def]; simp only [mem_insert_iff, mem_singleton_iff]
  refine ⟨?_, fun ⟨j, hj, h⟩ ↦ by interval_cases j <;> simp [h]⟩
  rintro (rfl | rfl | rfl | rfl | rfl) <;> [exact ⟨0, by omega, by simp⟩;
    exact ⟨1, by omega, by simp⟩; exact ⟨2, by omega, rfl⟩;
    exact ⟨3, by omega, rfl⟩; exact ⟨4, by omega, rfl⟩]
/-- The elements of `exampleL146Set` are precisely the finite roots of `z^5 - 1 = 0`. -/
theorem exampleL146Set_eq_roots (z : ℂ) : (z : WithTop ℂ) ∈ exampleL146Set ↔ z ^ 5 - 1 = 0 := by
  rw [mem_exampleL146Set_iff]; refine ⟨fun ⟨j, _, hj⟩ ↦ ?_, fun hz ↦ ?_⟩
  · obtain rfl := WithTop.coe_injective hj
    rw [← pow_mul, mul_comm j 5, pow_mul, theta_pow_five_eq_one, one_pow, sub_self]
  · have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (by
      rw [Complex.exp_nat_mul, Complex.exp_log hz0, sub_eq_zero.mp hz] :
        Complex.exp ((5 : ℕ) * Complex.log z) = 1)
    refine ⟨(n % 5).toNat, by omega, ?_⟩
    have hmod : ((n % 5).toNat : ℂ) = (n : ℂ) - 5 * (n / 5 : ℤ) := by
      exact_mod_cast (by omega : ((n % 5).toNat : ℤ) = n - 5 * (n / 5))
    rw [WithTop.coe_inj, exampleL146Theta_def, ← Complex.exp_nat_mul, show
      ((n % 5).toNat : ℂ) * (2 * Real.pi * Complex.I / 5) = Complex.log z - (n / 5 : ℤ) *
        (2 * Real.pi * Complex.I) by rw [hmod]; linear_combination -((1 / 5 : ℂ) * hn),
      Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one, Complex.exp_log hz0]
/-- Function `f(z) = (1 + θ^(1/k))^(z/c) * sin(2πz/c) / (exp(2πiz/c) - 1)`. -/
noncomputable def exampleL146Fn (c : ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  ((1 + Complex.exp (2 * Real.pi * Complex.I / (5 * (k : ℂ)))) ^ (z / c)) *
    Complex.sin (2 * Real.pi * z / c) / (Complex.exp (2 * Real.pi * Complex.I * z / c) - 1)
/-- Definitional formula for `exampleL146Fn`. -/
theorem exampleL146Fn_def (c : ℂ) (k : ℕ) (z : ℂ) : exampleL146Fn c k z =
    ((1 + Complex.exp (2 * Real.pi * Complex.I / (5 * (k : ℂ)))) ^ (z / c)) *
      Complex.sin (2 * Real.pi * z / c) /
      (Complex.exp (2 * Real.pi * Complex.I * z / c) - 1) := by unfold exampleL146Fn; rfl
private noncomputable def muL146 (k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (5 * (k : ℂ)))
private lemma muL146_pow_k {k : ℕ} (hk : 1 ≤ k) : muL146 k ^ k = exampleL146Theta := by
  rw [muL146, exampleL146Theta_def, ← Complex.exp_nat_mul]; congr 1
  field_simp [(Nat.cast_ne_zero.mpr (by omega) : (k : ℂ) ≠ 0)]
private lemma one_add_muL146_ne_zero (k : ℕ) : 1 + muL146 k ≠ 0 := fun h ↦ by
  rcases eq_or_ne k 0 with rfl | hk; · simp [muL146] at h
  have hpow : exampleL146Theta = (-1 : ℂ) ^ k := by
    rw [← muL146_pow_k (Nat.pos_of_ne_zero hk), eq_neg_of_add_eq_zero_right h]
  rcases neg_one_pow_eq_or ℂ k with h1 | h1
  · exact exampleL146Theta_ne_one (hpow.trans h1)
  · have := theta_pow_five_eq_one; rw [hpow, h1] at this; norm_num at this
private noncomputable def entireL146 (c : ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (Complex.log (1 + muL146 k) * (z / c)) *
    (1 + Complex.exp (-(2 * Real.pi * Complex.I * z / c))) / (2 * Complex.I)
private lemma entireL146_diff (c : ℂ) (k : ℕ) : Differentiable ℂ (entireL146 c k) := by
  unfold entireL146; fun_prop
private lemma entireL146_zero (c : ℂ) (k : ℕ) : entireL146 c k 0 = 1 / Complex.I := by
  simp only [entireL146, zero_div, mul_zero, Complex.exp_zero, neg_zero, one_mul]
  rw [show (1 + 1 : ℂ) = 2 by norm_num]; field_simp [Complex.I_ne_zero]
private lemma entireL146_shift {c : ℂ} (hc : c ≠ 0) (k : ℕ) (z : ℂ) :
    entireL146 c k (z + c) = (1 + muL146 k) * entireL146 c k z := by
  simp only [entireL146, show Complex.log (1 + muL146 k) * ((z + c) / c) = Complex.log
      (1 + muL146 k) * (z / c) + Complex.log (1 + muL146 k) by field_simp [hc], show -(2 * Real.pi
      * Complex.I * (z + c) / c) = -(2 * Real.pi * Complex.I * z / c) + -(2 * Real.pi * Complex.I)
      by field_simp [hc]; ring, Complex.exp_add, Complex.exp_log (one_add_muL146_ne_zero k),
    Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]; ring
private lemma entireL146_fwdDiff_iter {c : ℂ} (hc : c ≠ 0) (k n : ℕ) :
    (Δ_[c])^[n] (entireL146 c k) = fun z ↦ muL146 k ^ n * entireL146 c k z := by
  induction n with | zero => ext z; simp | succ n ih =>
    rw [Function.iterate_succ_apply', ih]; ext z
    change muL146 k ^ n * entireL146 c k (z + c) - muL146 k ^ n * entireL146 c k z = _
    rw [entireL146_shift hc k z, pow_succ]; ring
/-- Codiscrete identity showing `exampleL146Fn c k` agrees with an entire exponential sum. -/
theorem exampleL146Fn_eventuallyEq_codiscrete {c : ℂ} (hc : c ≠ 0) (k : ℕ) :
    exampleL146Fn c k =ᶠ[codiscrete ℂ] fun z ↦
      Complex.exp (Complex.log (1 + Complex.exp (2 * Real.pi * Complex.I / (5 * (k : ℂ)))) *
          (z / c)) * (1 + Complex.exp (-(2 * Real.pi * Complex.I * z / c))) /
        (2 * Complex.I) := by
  change exampleL146Fn c k =ᶠ[codiscrete ℂ] entireL146 c k
  filter_upwards [codiscrete_ne_zero_of_diff (h := fun z ↦ Complex.exp (2 * Real.pi * Complex.I *
    z / c) - 1) (by fun_prop) (z₀ := c / 2) (by rw [show 2 * Real.pi * Complex.I * (c / 2) / c =
      Real.pi * Complex.I by field_simp [hc], Complex.exp_pi_mul_I]; norm_num)] with z hz
  let A := 2 * Real.pi * Complex.I * z / c
  rw [exampleL146Fn_def]; change ((1 + muL146 k) ^ (z / c)) * Complex.sin (2 * Real.pi * z / c) /
    (Complex.exp A - 1) = entireL146 c k z
  rw [Complex.cpow_def_of_ne_zero (one_add_muL146_ne_zero k), complex_sin_eq_exp_sub (2 *
    Real.pi * z / c), show (2 * Real.pi * z / c) * Complex.I = A by dsimp [A]; ring]
  change _ * ((Complex.exp A - Complex.exp (-A)) / (2 * Complex.I)) / (Complex.exp A - 1) =
    Complex.exp (Complex.log (1 + muL146 k) * (z / c)) * (1 + Complex.exp (-A)) / (2 * Complex.I)
  have hE : Complex.exp A - 1 ≠ 0 := hz; field_simp [hE, Complex.I_ne_zero]
  linear_combination -(by simp [← Complex.exp_add] : Complex.exp A * Complex.exp (-A) = 1)
private lemma exampleL146Fn_cod_entire {c : ℂ} (hc : c ≠ 0) (k : ℕ) :
    exampleL146Fn c k =ᶠ[codiscrete ℂ] entireL146 c k :=
  exampleL146Fn_eventuallyEq_codiscrete hc k
/-- For `c ≠ 0`, `exampleL146Fn c k` is meromorphic on `ℂ`. -/
theorem exampleL146Fn_meromorphic {c : ℂ} (hc : c ≠ 0) (k : ℕ) :
    Meromorphic (exampleL146Fn c k) := fun z ↦
  ((entireL146_diff c k).analyticAt z).meromorphicAt.congr (Filter.EventuallyEq.symm
    (mem_codiscrete_iff_forall_mem_nhdsNE.mp (exampleL146Fn_cod_entire hc k) z))
/-- For `c ≠ 0`, `exampleL146Fn c k` is transcendental meromorphic. -/
theorem exampleL146Fn_transcendental {c : ℂ} (hc : c ≠ 0) (k : ℕ) :
    IsTranscendental (exampleL146Fn c k) := by
  have hent : Complex.IsTranscendentalEntire (entireL146 c k) := by
    rw [Complex.isTranscendentalEntire_iff]; refine ⟨entireL146_diff c k, fun P hP ↦ ?_⟩
    have hP0 : P ≠ 0 := fun h0 ↦ one_div_ne_zero Complex.I_ne_zero
      (by have hz := congr_fun hP 0; rwa [h0, Polynomial.eval_zero, entireL146_zero] at hz)
    have hpoly : P.comp (Polynomial.X + Polynomial.C c) = Polynomial.C (1 + muL146 k) * P :=
      Polynomial.funext fun z ↦ by
        simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_C, Polynomial.eval_mul, ← congr_fun hP (z + c), ← congr_fun hP z]
        exact entireL146_shift hc k z
    have hlead := congr_arg Polynomial.leadingCoeff hpoly
    rw [Polynomial.leadingCoeff_comp (by simp), (Polynomial.monic_X_add_C c).leadingCoeff,
      one_pow, mul_one, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C] at hlead
    have hmu1 : 1 = 1 + muL146 k := mul_right_cancel₀
      (Polynomial.leadingCoeff_ne_zero.mpr hP0) (by simpa [one_mul] using hlead)
    exact Complex.exp_ne_zero _ (show muL146 k = 0 by linear_combination -hmu1)
  exact isTransc_of_codiscrete_eq (exampleL146Fn_meromorphic hc k)
    (exampleL146Fn_cod_entire hc k) hent.isTranscendental
/-- For `c ≠ 0`, `exampleL146Fn c k` has finite Nevanlinna order. -/
theorem exampleL146Fn_finiteOrder {c : ℂ} (hc : c ≠ 0) (k : ℕ) :
    IsFiniteNevanlinnaOrder (exampleL146Fn c k) := by
  simp only [isFiniteNevanlinnaOrder_def, hasOrderLE_congr_cod (exampleL146Fn_cod_entire hc k)]
  rw [← isFiniteNevanlinnaOrder_def, show entireL146 c k = fun z ↦ 0 + (1 / (2 * Complex.I)) *
      Complex.exp ((Complex.log (1 + muL146 k) / c) * z) + (1 / (2 * Complex.I)) * Complex.exp
      ((Complex.log (1 + muL146 k) / c - 2 * Real.pi * Complex.I / c) * z) by
    ext z; simp only [entireL146, zero_add]; rw [mul_add, mul_one, ← Complex.exp_add]; ring_nf]
  exact isFiniteOrder_const_add_cexp_pair _ _ _ _ _
/-- For `c ≠ 0`, `exampleL146Fn c k` does not vanish identically. -/
theorem exampleL146Fn_not_eventuallyEq_zero {c : ℂ} (hc : c ≠ 0) (k : ℕ) :
    ¬ (exampleL146Fn c k =ᶠ[codiscrete ℂ] 0) :=
  fun h ↦ (exampleL146Fn_transcendental hc k).not_eventuallyEq_codiscrete_const ⟨0, h⟩
/-- For `c ≠ 0` and `1 ≤ k`, `(Δ_[c])^[k] (exampleL146Fn c k) = θ * exampleL146Fn c k`. -/
theorem exampleL146Fn_fwdDiff_iter {c : ℂ} (hc : c ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    (Δ_[c])^[k] (exampleL146Fn c k) =ᶠ[codiscrete ℂ]
      fun z ↦ exampleL146Theta * exampleL146Fn c k z := by
  have hdiff := eventuallyEq_cod_fwdDiff_iter (exampleL146Fn_cod_entire hc k) c k
  rw [entireL146_fwdDiff_iter hc k k, muL146_pow_k hk] at hdiff
  filter_upwards [hdiff, exampleL146Fn_cod_entire hc k] with z hz1 hz2; rw [hz1, hz2]
private lemma valueMultiplicity_const_mul {α : ℂ} (hα : α ≠ 0) {g : ℂ → ℂ} (hg : Meromorphic g)
    (a₀ z : ℂ) : valueMultiplicity (fun w ↦ α * g w) ((α * a₀ : ℂ) : WithTop ℂ) z =
      valueMultiplicity g (a₀ : WithTop ℂ) z := by
  have hm1 : Meromorphic (fun w ↦ α * g w - α * a₀) :=
    ((Meromorphic.const α).mul hg).sub (Meromorphic.const (α * a₀))
  have hm2 : Meromorphic (fun w ↦ g w - a₀) := hg.sub (Meromorphic.const a₀)
  rw [valueMultiplicity_coe_eq_zeroMultiplicity, valueMultiplicity_coe_eq_zeroMultiplicity,
    zeroMultiplicity_def, zeroMultiplicity_def, divisor_apply hm1.meromorphicOn (mem_univ z),
    divisor_apply hm2.meromorphicOn (mem_univ z), show (fun w ↦ α * g w - α * a₀) =
      α • (fun w ↦ g w - a₀) by ext w; simp [mul_sub],
    meromorphicOrderAt_const_smul_eq_meromorphicOrderAt hα]
private lemma theta_pow_mod_five (n : ℕ) : exampleL146Theta ^ (n % 5) = exampleL146Theta ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 5]
  rw [pow_add, pow_mul, theta_pow_five_eq_one, one_pow, one_mul]
private lemma exampleL146Fn_fwdDiff_entire {c : ℂ} (hc : c ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    (Δ_[c])^[k] (exampleL146Fn c k) =ᶠ[codiscrete ℂ]
      fun z ↦ exampleL146Theta * entireL146 c k z := by
  filter_upwards [exampleL146Fn_fwdDiff_iter hc hk, exampleL146Fn_cod_entire hc k] with z hz1 hz2
  rw [hz1, hz2]
/-- For `c ≠ 0` and `1 ≤ k`, `exampleL146Fn c k` and `(Δ_[c])^[k] (exampleL146Fn c k)` share
`exampleL146Set` with any weight `w`. -/
theorem exampleL146Fn_sharesSet {c : ℂ} (hc : c ≠ 0) {k : ℕ} (hk : 1 ≤ k) (w : WithTop ℕ) :
    SharesSet (exampleL146Fn c k) ((Δ_[c])^[k] (exampleL146Fn c k)) exampleL146Set w := by
  let g := entireL146 c k
  have hstep (j : ℕ) (z : ℂ) : valueMultiplicity (fun u ↦ exampleL146Theta * g u)
      ((exampleL146Theta ^ (j + 1) : ℂ) : WithTop ℂ) z =
      valueMultiplicity g ((exampleL146Theta ^ j : ℂ) : WithTop ℂ) z := by
    simpa [pow_succ'] using valueMultiplicity_const_mul (exampleL146Theta_def ▸
      Complex.exp_ne_zero _) (mero_of_diff (entireL146_diff c k)) (exampleL146Theta ^ j) z
  rw [sharesSet_def, Set.ext_iff]; rintro ⟨z, i⟩
  simp only [mem_weightedSetPoints, mem_exampleL146Set_iff]; constructor
  · rintro ⟨_, ⟨j, _, rfl⟩, hi⟩; refine ⟨_, ⟨(j + 1) % 5, Nat.mod_lt _ (by omega), rfl⟩, ?_⟩
    rwa [valueMultiplicity_congr_codiscrete (exampleL146Fn_fwdDiff_entire hc hk) _ z,
      theta_pow_mod_five, hstep j z,
      ← valueMultiplicity_congr_codiscrete (exampleL146Fn_cod_entire hc k) _ z]
  · rintro ⟨_, ⟨j, hj, rfl⟩, hi⟩; refine ⟨_, ⟨(j + 4) % 5, Nat.mod_lt _ (by omega), rfl⟩, ?_⟩
    rwa [valueMultiplicity_congr_codiscrete (exampleL146Fn_cod_entire hc k) _ z,
      ← hstep ((j + 4) % 5) z, ← theta_pow_mod_five, show ((j + 4) % 5 + 1) % 5 = j by omega,
      ← valueMultiplicity_congr_codiscrete (exampleL146Fn_fwdDiff_entire hc hk) _ z]
/-- For `c ≠ 0` and `1 ≤ k`, `exampleL146Fn c k` and `(Δ_[c])^[k] (exampleL146Fn c k)` share
`⊤` with weight `0`. -/
theorem exampleL146Fn_sharesValue_top {c : ℂ} (hc : c ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    SharesValue (exampleL146Fn c k) ((Δ_[c])^[k] (exampleL146Fn c k)) ⊤ 0 := by
  rw [sharesValue_iff]; intro z
  simp_rw [valueMultiplicity_congr_codiscrete (exampleL146Fn_cod_entire hc k) ⊤ z,
    valueMultiplicity_congr_codiscrete (exampleL146Fn_fwdDiff_entire hc hk) ⊤ z,
    valueMultiplicity_top_eq_poleMultiplicity,
    poleMultiplicity_eq_zero_of_analyticAt ((entireL146_diff c k).analyticAt z),
    poleMultiplicity_eq_zero_of_analyticAt (((entireL146_diff c k).const_mul _).analyticAt z)]
/-- For `c ≠ 0` and `1 ≤ k`, `exampleL146Fn c k` is not codiscretely equal to
`(Δ_[c])^[k] (exampleL146Fn c k)`. -/
theorem exampleL146Fn_not_eventuallyEq_fwdDiff {c : ℂ} (hc : c ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    ¬ (exampleL146Fn c k =ᶠ[codiscrete ℂ] (Δ_[c])^[k] (exampleL146Fn c k)) := fun heq ↦ by
  have hg_eq : entireL146 c k =ᶠ[codiscrete ℂ] fun z ↦ exampleL146Theta * entireL146 c k z := by
    filter_upwards [exampleL146Fn_cod_entire hc k, exampleL146Fn_fwdDiff_iter hc hk, heq]
      with z hzf hzd hfeq; have h1 := hzf.symm.trans hfeq; rwa [hzd, hzf] at h1
  have hval := ((entireL146_diff c k).continuous.continuousAt
    |>.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    ((entireL146_diff c k).const_mul _).continuous.continuousAt).mp
    (mem_codiscrete_iff_forall_mem_nhdsNE.mp hg_eq 0) |>.eq_of_nhds
  rw [entireL146_zero] at hval
  exact exampleL146Theta_ne_one (mul_right_cancel₀ (one_div_ne_zero Complex.I_ne_zero)
    (by simpa [one_mul] using hval)).symm

end ExampleL146

/-! ### Unnumbered Example: Infinite-Order Witness (`main.tex:151`) -/

section ExampleL151

/-- Function `f(z) = 2^(z/c) * exp(sin(2πz/c)) / (sin(2πz/c) - 1)` of infinite order. -/
noncomputable def exampleL151Fn (c z : ℂ) : ℂ :=
  Complex.exp ((Real.log 2 : ℂ) * (z / c)) *
    Complex.exp (Complex.sin (2 * Real.pi * z / c)) / (Complex.sin (2 * Real.pi * z / c) - 1)
/-- Definitional formula for `exampleL151Fn`. -/
theorem exampleL151Fn_def (c z : ℂ) : exampleL151Fn c z = Complex.exp ((Real.log 2 : ℂ) *
    (z / c)) * Complex.exp (Complex.sin (2 * Real.pi * z / c)) /
    (Complex.sin (2 * Real.pi * z / c) - 1) := by unfold exampleL151Fn; rfl
/-- For every `c : ℂ`, `exampleL151Fn c` is meromorphic on `ℂ`. -/
theorem exampleL151Fn_meromorphic (c : ℂ) : Meromorphic (exampleL151Fn c) :=
  (mero_of_diff (by fun_prop)).div (mero_of_diff (by fun_prop))
/-- Shift identity: `exampleL151Fn c (z + c) = 2 * exampleL151Fn c z` for `c ≠ 0`. -/
theorem exampleL151Fn_shift {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    exampleL151Fn c (z + c) = 2 * exampleL151Fn c z := by
  rw [exampleL151Fn_def, exampleL151Fn_def, show (Real.log 2 : ℂ) * ((z + c) / c) =
      (Real.log 2 : ℂ) * (z / c) + Real.log 2 by field_simp [hc],
    show 2 * Real.pi * (z + c) / c = 2 * Real.pi * z / c + 2 * Real.pi by field_simp [hc],
    Complex.exp_add, cexp_ofReal_log (by norm_num), Complex.sin_add_two_pi]; push_cast; ring
/-- For `c ≠ 0`, `(Δ_[c])^[k] (exampleL151Fn c) = exampleL151Fn c` identically. -/
theorem exampleL151Fn_fwdDiff_iter {c : ℂ} (hc : c ≠ 0) (k : ℕ) :
    (Δ_[c])^[k] (exampleL151Fn c) = exampleL151Fn c := by
  have h1 : Δ_[c] (exampleL151Fn c) = exampleL151Fn c := by
    ext z; change exampleL151Fn c (z + c) - exampleL151Fn c z = _
    rw [exampleL151Fn_shift hc z]; ring
  induction k with | zero => simp | succ k ih => rw [Function.iterate_succ_apply', ih, h1]
/-- For `c ≠ 0`, `exampleL151Fn c` shares every `S` with `(Δ_[c])^[k] (exampleL151Fn c)`. -/
theorem exampleL151Fn_sharesSet {c : ℂ} (hc : c ≠ 0) (k : ℕ) (S : Set (WithTop ℂ)) :
    SharesSet (exampleL151Fn c) ((Δ_[c])^[k] (exampleL151Fn c)) S 3 := by
  rw [exampleL151Fn_fwdDiff_iter hc k, sharesSet_def]
/-- For `c ≠ 0`, `exampleL151Fn c` shares `⊤` with `(Δ_[c])^[k] (exampleL151Fn c)`, weight `0`. -/
theorem exampleL151Fn_sharesValue_top {c : ℂ} (hc : c ≠ 0) (k : ℕ) :
    SharesValue (exampleL151Fn c) ((Δ_[c])^[k] (exampleL151Fn c)) ⊤ 0 := by
  rw [exampleL151Fn_fwdDiff_iter hc k, sharesValue_def]
/-- For `c ≠ 0`, `exampleL151Fn c` does not have finite Nevanlinna order. -/
theorem exampleL151Fn_not_finiteOrder {c : ℂ} (hc : c ≠ 0) :
    ¬ IsFiniteNevanlinnaOrder (exampleL151Fn c) := by
  intro hf_fin
  let u : ℂ → ℂ := fun z ↦ Complex.exp (Complex.sin (2 * Real.pi * z / c))
  let v : ℂ → ℂ := fun z ↦ Complex.exp (-((Real.log 2 : ℂ) / c) * z)
  let d : ℂ → ℂ := fun z ↦ Complex.sin (2 * Real.pi * z / c) - 1
  have hu_diff : Differentiable ℂ u := by fun_prop
  have heq_cod : u =ᶠ[codiscrete ℂ] (exampleL151Fn c * v) * d := by
    filter_upwards [codiscrete_ne_zero_of_diff (h := d) (by fun_prop) (z₀ := 0) (by simp [d])]
      with z hz
    dsimp only [u, v, d, Pi.mul_apply]; symm
    rw [exampleL151Fn_def, mul_right_comm _ (v z), div_mul_cancel₀ _ hz, mul_right_comm,
      ← Complex.exp_add, show (Real.log 2 : ℂ) * (z / c) + -((Real.log 2 : ℂ) / c) * z = 0 by
        ring, Complex.exp_zero, one_mul]
  have hd_fin : IsFiniteNevanlinnaOrder d := by
    rw [show d = fun z ↦ -1 + (1 / (2 * Complex.I)) * Complex.exp (((2 * Real.pi / c) *
        Complex.I) * z) + (-(1 / (2 * Complex.I))) * Complex.exp ((-((2 * Real.pi / c) *
        Complex.I)) * z) by ext z; dsimp only [d]; rw [complex_sin_eq_exp_sub]; ring_nf]
    exact isFiniteOrder_const_add_cexp_pair _ _ _ _ _
  have hu_fin : IsFiniteNevanlinnaOrder u := by
    have hv_m : Meromorphic v := mero_of_diff (by fun_prop)
    have hmul := isFiniteOrder_mul ((exampleL151Fn_meromorphic c).mul hv_m)
      (mero_of_diff (f := d) (by fun_prop)) (isFiniteOrder_mul (exampleL151Fn_meromorphic c) hv_m
      hf_fin (isFiniteOrder_cexp_mul _)) hd_fin
    simp_rw [isFiniteNevanlinnaOrder_def, hasOrderLE_congr_cod heq_cod] at hmul ⊢; exact hmul
  let a : ℂ := c / (2 * Real.pi); let α : ℝ := Real.exp (1 / (4 * (‖a‖ + 1)))
  refine not_isSubnormal_of_exponential_growth (C := 1 / 6) (α := α) (by norm_num)
    (Real.one_lt_exp_iff.mpr (by positivity)) ?_ hu_fin.isSubnormal
  filter_upwards [eventually_ge_atTop (max (4 * (‖a‖ + 1) * Real.pi) 1)] with r hr
  let R : ℝ := r / (4 * (‖a‖ + 1)); let w : ℂ := a * ((Real.pi / 2 : ℂ) + Complex.I * R)
  have hpi_le : Real.pi ≤ R :=
    (le_div_iff₀ (by positivity)).mpr (by linarith [(le_max_left _ _).trans hr])
  have hw_le : ‖w‖ ≤ r / 2 := by
    have htri : ‖(Real.pi / 2 : ℂ) + Complex.I * R‖ ≤ Real.pi / 2 + R :=
      (norm_add_le _ _).trans_eq (by
        simp [abs_of_nonneg Real.pi_pos.le, abs_of_nonneg (Real.pi_pos.le.trans hpi_le)])
    have h1 : ‖w‖ ≤ ‖a‖ * (2 * R) := by
      simpa [w, norm_mul] using mul_le_mul_of_nonneg_left
        (htri.trans (by linarith [Real.pi_pos])) (norm_nonneg a)
    have h2 : ‖a‖ * (2 * R) ≤ (‖a‖ + 1) * (2 * R) := mul_le_mul_of_nonneg_right (by linarith)
      (mul_nonneg (by norm_num) (Real.pi_pos.le.trans hpi_le))
    exact (h1.trans h2).trans_eq
      (by dsimp only [R]; field_simp [(by positivity : ‖a‖ + 1 ≠ 0)]; ring)
  have huw : Real.cosh R ≤ posLog ‖u w‖ := by
    have hnorm : ‖u w‖ = Real.exp (Real.cosh R) := by
      simp only [u, show 2 * Real.pi * w / c = Complex.I * R + Real.pi / 2 by
        dsimp only [w, a]; field_simp [hc, Real.pi_ne_zero]; ring, Complex.sin_add_pi_div_two]
      rw [mul_comm Complex.I _, Complex.cos_mul_I, ← Complex.ofReal_cosh, Complex.norm_exp,
        Complex.ofReal_re]
    rw [hnorm, Real.posLog_def]; simp [Real.log_exp]
  have hr1 : 1 ≤ r := (le_max_right _ _).trans hr
  have hpos := posLog_norm_le_characteristic_of_differentiable hu_diff w (R := r) (by linarith)
  have hmul : (r + ‖w‖) / (r - ‖w‖) * characteristic u ⊤ r ≤ 3 * characteristic u ⊤ r :=
    mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ (by linarith)]; linarith)
      (characteristic_nonneg hr1)
  rw [show α ^ r = Real.exp R by rw [← Real.exp_mul]; congr 1; dsimp only [R]; ring]
  rw [Real.cosh_eq] at huw; linarith [Real.exp_pos (-R)]

end ExampleL151

/-! ### Examples 1.1, 1.2, and 1.3 (`main.tex:157-164`) -/

section Examples11to13

/-- Function `f(z) = exp ((log 3 / p) * z)` for the first linear-difference example. -/
noncomputable def example11Fn (p z : ℂ) : ℂ := Complex.exp (((Real.log 3 : ℂ) / p) * z)
/-- Definitional formula for `example11Fn`. -/
theorem example11Fn_def (p z : ℂ) :
    example11Fn p z = Complex.exp (((Real.log 3 : ℂ) / p) * z) := by unfold example11Fn; rfl
/-- Coefficient functions `[ -2, 1 ]` for `L(z, f) = f(z + p) - 2 f(z)`. -/
def example11B : Fin 2 → ℂ → ℂ := ![fun _ ↦ -2, fun _ ↦ 1]
/-- Shift constants `[ 0, p ]`. -/
def example11C (p : ℂ) : Fin 2 → ℂ := ![0, p]
/-- Expansion of `L(z, f) = f(z + p) - 2 f(z)`. -/
theorem example11_poly_eq (p : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    evalLinearDiffPoly example11B (example11C p) f z = f (z + p) - 2 * f z := by
  simp [evalLinearDiffPoly_def, example11B, example11C, Fin.sum_univ_two]; ring
/-- For `p ≠ 0`, `example11Fn p` is transcendental meromorphic. -/
theorem example11Fn_transcendental {p : ℂ} (hp : p ≠ 0) : IsTranscendental (example11Fn p) :=
  isTransc_cexp_mul (div_ne_zero (Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne') hp)
/-- `example11Fn p` has finite Nevanlinna order. -/
theorem example11Fn_finiteOrder (p : ℂ) : IsFiniteNevanlinnaOrder (example11Fn p) :=
  isFiniteOrder_cexp_mul _
/-- For `p ≠ 0`, `example11B` gives admissible small-function coefficients for `example11Fn p`. -/
theorem example11B_admissible {p : ℂ} (hp : p ≠ 0) :
    IsLinearDiffCoeffs (example11Fn p) example11B :=
  isLinearDiffCoeffs_const (example11Fn_transcendental hp)
    (fun j ↦ by fin_cases j <;> exact ⟨_, rfl⟩) (by simp [example11B])
/-- `example11B` does not satisfy the sum-one condition. -/
theorem example11B_not_sumOne : ¬ SatisfiesSumOne example11B :=
  not_sumOne_const _ (-1) (fun _ ↦ by simp [example11B, Fin.sum_univ_two]; norm_num) (by norm_num)
/-- `example11B` does not satisfy the sum-zero condition. -/
theorem example11B_not_sumZero : ¬ SatisfiesSumZero example11B := not_sumZero_const _ (-1)
  (fun _ ↦ by simp [example11B, Fin.sum_univ_two]; norm_num) (by norm_num)
/-- For `p ≠ 0`, `L(z, f) = f(z)` identically for `example11Fn p`. -/
theorem example11_eval {p : ℂ} (hp : p ≠ 0) (z : ℂ) :
    evalLinearDiffPoly example11B (example11C p) (example11Fn p) z = example11Fn p z := by
  rw [example11_poly_eq, example11Fn_def, example11Fn_def, show ((Real.log 3 : ℂ) / p) * (z + p) =
    ((Real.log 3 : ℂ) / p) * z + Real.log 3 by field_simp [hp],
    Complex.exp_add, cexp_ofReal_log (by norm_num)]; push_cast; ring

/-- Function `f(z) = exp ((iπ / p) * z)` for the second linear-difference example. -/
noncomputable def example12Fn (p z : ℂ) : ℂ := Complex.exp ((Complex.I * Real.pi / p) * z)
/-- Definitional formula for `example12Fn`. -/
theorem example12Fn_def (p z : ℂ) :
    example12Fn p z = Complex.exp ((Complex.I * Real.pi / p) * z) := by unfold example12Fn; rfl
/-- Coefficient functions `[ 3, 1, -1 ]` for `L(z, f) = -f(z - 2p) + f(z - p) + 3 f(z)`. -/
def example12B : Fin 3 → ℂ → ℂ := ![fun _ ↦ 3, fun _ ↦ 1, fun _ ↦ -1]
/-- Shift constants `[ 0, -p, -2p ]`. -/
def example12C (p : ℂ) : Fin 3 → ℂ := ![0, -p, -(2 * p)]
/-- Expansion of `L(z, f) = -f(z - 2p) + f(z - p) + 3 f(z)`. -/
theorem example12_poly_eq (p : ℂ) (f : ℂ → ℂ) (z : ℂ) : evalLinearDiffPoly example12B
    (example12C p) f z = -f (z - 2 * p) + f (z - p) + 3 * f z := by
  simp [evalLinearDiffPoly_def, example12B, example12C, Fin.sum_univ_three, ← sub_eq_add_neg]
  ring
/-- For `p ≠ 0`, `example12Fn p` is transcendental meromorphic. -/
theorem example12Fn_transcendental {p : ℂ} (hp : p ≠ 0) : IsTranscendental (example12Fn p) :=
  isTransc_cexp_mul (div_ne_zero (mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hp)
/-- `example12Fn p` has finite Nevanlinna order. -/
theorem example12Fn_finiteOrder (p : ℂ) : IsFiniteNevanlinnaOrder (example12Fn p) :=
  isFiniteOrder_cexp_mul _
/-- For `p ≠ 0`, `example12B` gives admissible small-function coefficients for `example12Fn p`. -/
theorem example12B_admissible {p : ℂ} (hp : p ≠ 0) :
    IsLinearDiffCoeffs (example12Fn p) example12B :=
  isLinearDiffCoeffs_const (example12Fn_transcendental hp)
    (fun j ↦ by fin_cases j <;> exact ⟨_, rfl⟩) (by simp [example12B])
/-- `example12B` does not satisfy the sum-one condition. -/
theorem example12B_not_sumOne : ¬ SatisfiesSumOne example12B :=
  not_sumOne_const example12B 3 (fun _ ↦ by simp [example12B, Fin.sum_univ_three]) (by norm_num)
/-- `example12B` does not satisfy the sum-zero condition. -/
theorem example12B_not_sumZero : ¬ SatisfiesSumZero example12B :=
  not_sumZero_const example12B 3 (fun _ ↦ by simp [example12B, Fin.sum_univ_three]) (by norm_num)
/-- For `p ≠ 0`, `L(z, f) = f(z)` identically for `example12Fn p`. -/
theorem example12_eval {p : ℂ} (hp : p ≠ 0) (z : ℂ) :
    evalLinearDiffPoly example12B (example12C p) (example12Fn p) z = example12Fn p z := by
  rw [example12_poly_eq, example12Fn_def, example12Fn_def, example12Fn_def,
    show (Complex.I * Real.pi / p) * (z - p) = (Complex.I * Real.pi / p) * z +
      -(Real.pi * Complex.I) by field_simp [hp]; ring,
    show (Complex.I * Real.pi / p) * (z - 2 * p) = (Complex.I * Real.pi / p) * z +
      -(2 * Real.pi * Complex.I) by field_simp [hp]; ring]
  simp_rw [Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, Complex.exp_two_pi_mul_I]; ring

/-- Coefficient functions `[ -1, 1, 1, 1 ]` for `L(z, f) = f(z+c₃) + f(z+c₂) + f(z+c₁) - f(z)`. -/
def example13B : Fin 4 → ℂ → ℂ := ![fun _ ↦ -1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1]
/-- Shift constants `[ 0, c₁, c₂, c₃ ]`. -/
def example13C (c₁ c₂ c₃ : ℂ) : Fin 4 → ℂ := ![0, c₁, c₂, c₃]
/-- Expansion of `L(z, f) = f(z + c₃) + f(z + c₂) + f(z + c₁) - f(z)`. -/
theorem example13_poly_eq (c₁ c₂ c₃ : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    evalLinearDiffPoly example13B (example13C c₁ c₂ c₃) f z =
      f (z + c₃) + f (z + c₂) + f (z + c₁) - f z := by
  simp [evalLinearDiffPoly_def, example13B, example13C, Fin.sum_univ_four]; ring
/-- `Complex.exp` is transcendental meromorphic. -/
theorem example13Fn_transcendental : IsTranscendental Complex.exp := isTranscendental_exp
/-- `Complex.exp` has finite Nevanlinna order. -/
theorem example13Fn_finiteOrder : IsFiniteNevanlinnaOrder Complex.exp :=
  isFiniteNevanlinnaOrder_cexp
/-- `example13B` gives admissible small-function coefficients for `Complex.exp`. -/
theorem example13B_admissible : IsLinearDiffCoeffs Complex.exp example13B :=
  isLinearDiffCoeffs_const isTranscendental_exp (fun j ↦ by fin_cases j <;> exact ⟨_, rfl⟩)
    (by simp [example13B])
/-- `example13B` does not satisfy the sum-one condition. -/
theorem example13B_not_sumOne : ¬ SatisfiesSumOne example13B :=
  not_sumOne_const _ 2 (fun _ ↦ by simp [example13B, Fin.sum_univ_four]; norm_num) (by norm_num)
/-- `example13B` does not satisfy the sum-zero condition. -/
theorem example13B_not_sumZero : ¬ SatisfiesSumZero example13B :=
  not_sumZero_const _ 2 (fun _ ↦ by simp [example13B, Fin.sum_univ_four]; norm_num) (by norm_num)
/-- General evaluation `L(z, exp) = (-1 + exp c₁ + exp c₂ + exp c₃) * exp z`. -/
theorem example13_eval_general (c₁ c₂ c₃ z : ℂ) : evalLinearDiffPoly example13B
    (example13C c₁ c₂ c₃) Complex.exp z =
      (-1 + Complex.exp c₁ + Complex.exp c₂ + Complex.exp c₃) * Complex.exp z := by
  rw [example13_poly_eq, Complex.exp_add, Complex.exp_add, Complex.exp_add]; ring
/-- When `exp c₁ + exp c₂ + exp c₃ = 2`, `L(z, exp) = exp z` identically. -/
theorem example13_eval {c₁ c₂ c₃ : ℂ}
    (hsum : Complex.exp c₁ + Complex.exp c₂ + Complex.exp c₃ = 2) (z : ℂ) :
    evalLinearDiffPoly example13B (example13C c₁ c₂ c₃) Complex.exp z = Complex.exp z := by
  rw [example13_eval_general]; linear_combination Complex.exp z * hsum
/-- Non-vacuity witness showing shifts with `exp c₁ + exp c₂ + exp c₃ = 2` exist. -/
theorem example13_exists_shifts : ∃ c₁ c₂ c₃ : ℂ,
    Complex.exp c₁ + Complex.exp c₂ + Complex.exp c₃ = 2 := ⟨0, (Real.log 2 : ℂ),
  Real.pi * Complex.I, by rw [Complex.exp_zero, cexp_ofReal_log (by norm_num),
    Complex.exp_pi_mul_I]; norm_num⟩

end Examples11to13

/-! ### Example 1.4 (`main.tex:165`): Formal Disproof and Positive Repair -/

section Example14

/-- Function `f(z) = exp z / (1 - cos ((iπ / p) * z))` from the fourth example. -/
noncomputable def example14Fn (p z : ℂ) : ℂ :=
  Complex.exp z / (1 - Complex.cos ((Complex.I * Real.pi / p) * z))
/-- Definitional formula for `example14Fn`. -/
theorem example14Fn_def (p z : ℂ) : example14Fn p z =
    Complex.exp z / (1 - Complex.cos ((Complex.I * Real.pi / p) * z)) := by
  unfold example14Fn; rfl
/-- Coefficient functions `[ -1, 1, 2 ]` for `L(z, f) = 2 f(z + 2ip) + f(z - 2ip) - f(z)`. -/
def example14B : Fin 3 → ℂ → ℂ := ![fun _ ↦ -1, fun _ ↦ 1, fun _ ↦ 2]
/-- Shift constants `[ 0, -2ip, 2ip ]`. -/
def example14C (p : ℂ) : Fin 3 → ℂ := ![0, -(2 * Complex.I * p), 2 * Complex.I * p]
/-- Expansion of `L(z, f) = 2 f(z + 2ip) + f(z - 2ip) - f(z)`. -/
theorem example14_poly_eq (p : ℂ) (f : ℂ → ℂ) (z : ℂ) : evalLinearDiffPoly example14B
    (example14C p) f z = 2 * f (z + 2 * Complex.I * p) + f (z - 2 * Complex.I * p) - f z := by
  simp [evalLinearDiffPoly_def, example14B, example14C, Fin.sum_univ_three, ← sub_eq_add_neg]
  ring
/-- For every `p : ℂ`, `example14Fn p` is meromorphic on `ℂ`. -/
theorem example14Fn_meromorphic (p : ℂ) : Meromorphic (example14Fn p) :=
  (mero_of_diff Complex.differentiable_exp).div (mero_of_diff (by fun_prop))
/-- For every `p : ℂ`, `example14Fn p` has finite Nevanlinna order. -/
theorem example14Fn_finiteOrder (p : ℂ) : IsFiniteNevanlinnaOrder (example14Fn p) := by
  let d : ℂ → ℂ := fun z ↦ 1 - Complex.cos ((Complex.I * Real.pi / p) * z)
  have hd_fin : IsFiniteNevanlinnaOrder d := by
    rw [show d = fun z ↦ 1 + (-1 / 2 : ℂ) * Complex.exp (((Complex.I * Real.pi / p) * Complex.I) *
        z) + (-1 / 2 : ℂ) * Complex.exp ((-((Complex.I * Real.pi / p) * Complex.I)) * z) by
      ext z; dsimp only [d]; change 1 - (Complex.exp _ + Complex.exp _) / 2 = _
      simp only [mul_assoc, neg_mul]; ring_nf]
    exact isFiniteOrder_const_add_cexp_pair _ _ _ _ _
  exact isFiniteOrder_div (mero_of_diff Complex.differentiable_exp)
    (mero_of_diff (f := d) (by fun_prop)) isFiniteNevanlinnaOrder_cexp hd_fin
private lemma unintegratedCounting_ge_card {f : ℂ → ℂ} {r : ℝ} {s : Finset ℂ}
    (hs : ∀ z ∈ s, z ∈ closedBall (0 : ℂ) r ∧ 1 ≤ poleMultiplicity f z) :
    (s.card : ℝ) ≤ unintegratedCounting f r := by
  classical
  have hfin : {z : ℂ | z ∈ closedBall (0 : ℂ) r ∧ 0 < poleMultiplicity f z}.Finite :=
    ((divisor f univ).toClosedBall r).finiteSupport (isCompact_closedBall (0 : ℂ) |r|) |>.subset
      fun z ⟨hz1, hz2⟩ h0 ↦ by
        rw [Function.locallyFinsuppWithin.toClosedBall_eval_within _
          (closedBall_subset_closedBall (le_abs_self r) hz1)] at h0
        simp [poleMultiplicity_def, h0] at hz2
  rw [unintegratedCounting_def, finsum_mem_eq_sum_of_subset _ (fun z ⟨hz1, hz2⟩ ↦
    Finset.mem_coe.mpr (hfin.mem_toFinset.mpr ⟨hz1, Nat.pos_of_ne_zero
      fun h0 ↦ hz2 (by simp [h0])⟩)) fun z hz ↦ (hfin.mem_toFinset.mp hz).1]
  calc (s.card : ℝ) = ∑ _ ∈ s, (1 : ℝ) := by simp
    _ ≤ ∑ z ∈ s, (poleMultiplicity f z : ℝ) :=
        Finset.sum_le_sum fun z hz ↦ by exact_mod_cast (hs z hz).2
    _ ≤ ∑ z ∈ hfin.toFinset, (poleMultiplicity f z : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg
        (fun z hz ↦ hfin.mem_toFinset.mpr ⟨(hs z hz).1, (hs z hz).2⟩) fun _ _ _ ↦ by positivity
/-- For `p ≠ 0`, `example14Fn p` is transcendental meromorphic. -/
theorem example14Fn_transcendental {p : ℂ} (hp : p ≠ 0) : IsTranscendental (example14Fn p) := by
  let d : ℂ → ℂ := fun z ↦ 1 - Complex.cos ((Complex.I * Real.pi / p) * z)
  have hd_diff : Differentiable ℂ d := by fun_prop
  have hd_ord := meroOrderAt_ne_top_of_diff hd_diff (z₀ := p / Complex.I) (by
    dsimp only [d]; rw [show (Complex.I * Real.pi / p) * (p / Complex.I) = Real.pi by
      field_simp [hp, Complex.I_ne_zero], Complex.cos_pi]; norm_num)
  let step : ℂ := -(2 * Complex.I * p); have hstep_ne : step ≠ 0 := by simp [step, hp]
  let L : ℝ := ‖step‖; have hL_pos : 0 < L := norm_pos_iff.mpr hstep_ne
  have hpole (m : ℕ) : 1 ≤ poleMultiplicity (example14Fn p) ((m : ℂ) * step) := by
    let w : ℂ := (m : ℂ) * step
    have hdan := hd_diff.analyticAt w; have hean := Complex.differentiable_exp.analyticAt w
    have hda_ne0 : analyticOrderAt d w ≠ 0 := by
      rw [ne_eq, hdan.analyticOrderAt_eq_zero]; dsimp only [d]
      rw [show (Complex.I * Real.pi / p) * w = 0 + (m : ℤ) * (2 * Real.pi) by
        dsimp only [w, step]; field_simp [hp]; push_cast; rw [Complex.I_sq]; ring,
        Complex.cos_add_int_mul_two_pi, Complex.cos_zero, sub_self]; simp
    rw [poleMultiplicity_def, divisor_apply (example14Fn_meromorphic p).meromorphicOn
      (mem_univ w), show example14Fn p = Complex.exp / d from rfl, meromorphicOrderAt_div
      hean.meromorphicAt hdan.meromorphicAt, hean.meromorphicOrderAt_eq,
      hean.analyticOrderAt_eq_zero.mpr (Complex.exp_ne_zero w), hdan.meromorphicOrderAt_eq]
    cases hao : analyticOrderAt d w with
    | top => exact absurd (by rw [hdan.meromorphicOrderAt_eq, hao]; rfl) (hd_ord w)
    | coe k => simp [hao] at hda_ne0 ⊢; omega
  have hlower (r : ℝ) (hr : max (4 * L) 2 ≤ r) :
      r / (4 * L) * Real.log 2 ≤ characteristic (example14Fn p) ⊤ r := by
    have hr_pos : 0 < r := by linarith [le_max_right (4 * L) 2]
    let N : ℕ := Nat.floor (r / (2 * L))
    let s : Finset ℂ := (Finset.Icc 1 N).image (fun m : ℕ ↦ (m : ℂ) * step)
    have hcard : s.card = N := by rw [Finset.card_image_of_injective _ fun _ _ hm ↦
      Nat.cast_injective (mul_right_cancel₀ hstep_ne hm), Nat.card_Icc]; omega
    have hunint : (N : ℝ) ≤ unintegratedCounting (example14Fn p) (r / 2) := by
      simpa [hcard] using unintegratedCounting_ge_card (s := s) (r := r / 2) fun z hz ↦ by
        rcases Finset.mem_image.mp hz with ⟨m, hm, rfl⟩; refine ⟨?_, hpole m⟩
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_natCast]
        exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2).trans
          (Nat.floor_le (div_nonneg hr_pos.le (by positivity)))) hL_pos.le).trans_eq
          (by field_simp [hL_pos.ne'])
    have hN_ge : r / (4 * L) ≤ (N : ℝ) := by
      have := Nat.sub_one_lt_floor (r / (2 * L))
      have := (one_le_div (by positivity : (0 : ℝ) < 4 * L)).mpr ((le_max_left _ _).trans hr)
      linarith [show r / (2 * L) = r / (4 * L) + r / (4 * L) by ring]
    have hlog := unintegratedCounting_mul_log_div_le_logCounting_sub (example14Fn p)
      (half_pos hr_pos) (by linarith : r / 2 ≤ r)
    rw [show r / (r / 2) = 2 by field_simp [hr_pos.ne']] at hlog
    have := logCounting_nonneg (f := example14Fn p) (e := ⊤)
      (by linarith [(le_max_right (4 * L) 2).trans hr] : 1 ≤ r / 2)
    have hchar : logCounting (example14Fn p) ⊤ r ≤ characteristic (example14Fn p) ⊤ r :=
      le_add_of_nonneg_left (proximity_nonneg r)
    linarith [mul_le_mul_of_nonneg_right (hN_ge.trans hunint)
      (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hT_pos (r : ℝ) (hr : max (4 * L) 2 ≤ r) : 0 < characteristic (example14Fn p) ⊤ r := by
    have hr_pos : 0 < r := by linarith [le_max_right (4 * L) 2]
    linarith [hlower r hr, mul_pos (div_pos hr_pos (by positivity : (0 : ℝ) < 4 * L)) hlog2]
  rw [isTranscendental_def]; refine ⟨example14Fn_meromorphic p,
    (eventually_ge_atTop (max (4 * L) 2)).mono hT_pos, squeeze_zero_norm'
    (a := fun r : ℝ ↦ (4 * L / Real.log 2) * (Real.log r / r)) ?_
    (by simpa [Real.rpow_one] using ((isLittleO_log_rpow_atTop
      zero_lt_one).tendsto_div_nhds_zero).const_mul (4 * L / Real.log 2))⟩
  filter_upwards [eventually_ge_atTop (max (4 * L) 2)] with r hr
  have hr1 : 1 ≤ r := by linarith [le_max_right (4 * L) 2]
  rw [Real.norm_of_nonneg (div_nonneg (Real.log_nonneg hr1) (hT_pos r hr).le)]
  exact (div_le_div_of_nonneg_left (Real.log_nonneg hr1) (mul_pos (div_pos (by linarith)
    (by positivity)) hlog2) (hlower r hr)).trans_eq
    (by field_simp [(by linarith : r ≠ 0), hL_pos.ne', hlog2.ne'])
/-- For `p ≠ 0`, `example14B` gives admissible small-function coefficients for `example14Fn p`. -/
theorem example14B_admissible {p : ℂ} (hp : p ≠ 0) :
    IsLinearDiffCoeffs (example14Fn p) example14B :=
  isLinearDiffCoeffs_const (example14Fn_transcendental hp)
    (fun j ↦ by fin_cases j <;> exact ⟨_, rfl⟩) (by simp [example14B])
/-- `example14B` does not satisfy the sum-one condition. -/
theorem example14B_not_sumOne : ¬ SatisfiesSumOne example14B :=
  not_sumOne_const example14B 2 (fun _ ↦ by simp [example14B, Fin.sum_univ_three]) (by norm_num)
/-- `example14B` does not satisfy the sum-zero condition. -/
theorem example14B_not_sumZero : ¬ SatisfiesSumZero example14B :=
  not_sumZero_const example14B 2 (fun _ ↦ by simp [example14B, Fin.sum_univ_three]) (by norm_num)
/-- General identity: `L(z, f) = (-1 + 2 e^(2ip) + e^(-2ip)) * f(z)` for `example14Fn p`. -/
theorem example14_eval_general {p : ℂ} (hp : p ≠ 0) (z : ℂ) :
    evalLinearDiffPoly example14B (example14C p) (example14Fn p) z = (-1 + 2 * Complex.exp
      (2 * Complex.I * p) + Complex.exp (-(2 * Complex.I * p))) * example14Fn p z := by
  rw [example14_poly_eq, example14Fn_def, example14Fn_def, example14Fn_def,
    show (Complex.I * Real.pi / p) * (z + 2 * Complex.I * p) = (Complex.I * Real.pi / p) * z -
      2 * Real.pi by field_simp [hp]; ring_nf; rw [Complex.I_sq]; ring,
    show (Complex.I * Real.pi / p) * (z - 2 * Complex.I * p) = (Complex.I * Real.pi / p) * z +
      2 * Real.pi by field_simp [hp]; ring_nf; rw [Complex.I_sq]; ring,
    Complex.cos_sub_two_pi, Complex.cos_add_two_pi]
  simp_rw [Complex.exp_add, Complex.exp_sub, Complex.exp_neg]
  field_simp [Complex.exp_ne_zero (2 * Complex.I * p)]; ring
/-- Setting `n = 0` in `p = n * π` gives `p = 0`, violating `p ≠ 0` and degenerating `f`. -/
theorem example14_zero_param_invalid :
    ((0 : ℤ) : ℂ) * Real.pi = 0 ∧ ∀ z, example14Fn (((0 : ℤ) : ℂ) * Real.pi) z = 0 := by
  simp [example14Fn_def]
/-- Formal refutation: for every `n : ℤ` with `n ≠ 0`, setting `p = n * π` gives `p ≠ 0`,
`L(z, f) = 2 * f(z)` identically, and `L(1, f) ≠ f(1)`. -/
theorem example_1_4_disproof (n : ℤ) (hn : n ≠ 0) : let p : ℂ := (n : ℂ) * Real.pi
    p ≠ 0 ∧ (∀ z : ℂ, evalLinearDiffPoly example14B (example14C p) (example14Fn p) z =
        2 * example14Fn p z) ∧
      evalLinearDiffPoly example14B (example14C p) (example14Fn p) 1 ≠ example14Fn p 1 := by
  intro p; have hp : p ≠ 0 := by simp [p, hn, Real.pi_ne_zero]
  have heval (z : ℂ) : evalLinearDiffPoly example14B (example14C p) (example14Fn p) z =
      2 * example14Fn p z := by rw [example14_eval_general hp z, show 2 * Complex.I * p =
    (n : ℂ) * (2 * Real.pi * Complex.I) by dsimp only [p]; ring, Complex.exp_neg,
    Complex.exp_int_mul_two_pi_mul_I]; ring
  refine ⟨hp, heval, fun h2eq ↦ ?_⟩; rw [heval 1, example14Fn_def] at h2eq
  have hden : 1 - Complex.cos ((Complex.I * Real.pi / p) * 1) ≠ 0 := by
    rw [show (Complex.I * Real.pi / p) * 1 = (((n : ℝ)⁻¹ : ℝ) : ℂ) * Complex.I by
      dsimp only [p]; push_cast; field_simp [Real.pi_ne_zero, Int.cast_ne_zero.mpr hn],
      Complex.cos_mul_I, ← Complex.ofReal_cosh]; intro h0
    have hre := congr_arg Complex.re h0
    rw [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re, Real.cosh_eq] at hre
    have hinv : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Int.cast_ne_zero.mpr hn)
    linarith [Real.add_one_lt_exp hinv, Real.add_one_lt_exp (neg_ne_zero.mpr hinv)]
  exact div_ne_zero (Complex.exp_ne_zero 1) hden (by linear_combination h2eq)
/-- Positive repair: for `p ≠ 0` satisfying `2 e^(2ip) + e^(-2ip) = 2`, `L(z, f) = f(z)`. -/
theorem example_1_4_repaired {p : ℂ} (hp : p ≠ 0) (hcond : 2 * Complex.exp (2 * Complex.I * p) +
    Complex.exp (-(2 * Complex.I * p)) = 2) (z : ℂ) :
    evalLinearDiffPoly example14B (example14C p) (example14Fn p) z = example14Fn p z := by
  rw [example14_eval_general hp z, show -1 + 2 * Complex.exp (2 * Complex.I * p) +
    Complex.exp (-(2 * Complex.I * p)) = 1 by linear_combination hcond, one_mul]
/-- Concrete non-zero parameter `p` satisfying `2 e^(2ip) + e^(-2ip) = 2`. -/
noncomputable def example14WitnessP : ℂ := Complex.log ((1 + Complex.I) / 2) / (2 * Complex.I)
/-- Definitional formula for `example14WitnessP`. -/
theorem example14WitnessP_def : example14WitnessP =
    Complex.log ((1 + Complex.I) / 2) / (2 * Complex.I) := by unfold example14WitnessP; rfl
/-- Verification that `example14WitnessP` is non-zero and satisfies `2 e^(2ip) + e^(-2ip) = 2`. -/
theorem example14WitnessP_spec : example14WitnessP ≠ 0 ∧ 2 * Complex.exp
    (2 * Complex.I * example14WitnessP) + Complex.exp (-(2 * Complex.I * example14WitnessP)) =
    2 := by
  have hw_ne : ((1 + Complex.I) / 2 : ℂ) ≠ 0 := fun h0 ↦ by simpa using congr_arg Complex.im h0
  have hexp : Complex.exp (2 * Complex.I * example14WitnessP) = (1 + Complex.I) / 2 := by
    rw [show 2 * Complex.I * example14WitnessP = Complex.log ((1 + Complex.I) / 2) by
      rw [example14WitnessP_def]; field_simp [Complex.I_ne_zero], Complex.exp_log hw_ne]
  refine ⟨fun hp0 ↦ ?_, ?_⟩
  · rw [hp0, mul_zero, Complex.exp_zero] at hexp; simpa using congr_arg Complex.im hexp
  have h1I : (1 + Complex.I : ℂ) ≠ 0 := fun h0 ↦ by simpa using congr_arg Complex.im h0
  rw [Complex.exp_neg, hexp, show ((1 + Complex.I) / 2 : ℂ)⁻¹ = 1 - Complex.I by
    field_simp [h1I]; linear_combination Complex.I_sq]; ring

end Example14

end Papers.arxiv_2009_12854
