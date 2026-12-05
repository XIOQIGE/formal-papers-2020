module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Stilck França, Raul Garcia-Patron,
   "A game of quantum advantage: linking verification and simulation", arXiv:2011.12173,
   https://arxiv.org/abs/2011.12173, DOI: https://doi.org/10.22331/q-2022-06-30-753. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_12173.Preliminaries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mirror Descent and Rejection Sampling for Gibbs Distributions

This module formalizes Sections 3.2 and 3.3 of Daniel Stilck França and Raul Garcia-Patron,
*A game of quantum advantage: linking verification and simulation* (`arXiv:2011.12173`,
`main.tex` L517–685):

## Main definitions

* `Papers.arxiv_2011_12173.partitionFun`, `gibbsDist`: Gibbs probability measure
  `μ(x) = exp(-H(x)) / Z`.
* `Papers.arxiv_2011_12173.mirrorDescentHamiltonian`, `mirrorDescentDist`: mirror descent
  iterates `μ_t ∝ exp(-(ε / 4) ∑_{i < t} f_i)` (Algorithm 1, `alg:HUtomo`).
* `Papers.arxiv_2011_12173.rejectionRatio`, `rejectionOutputDist`, `mirrorDescentM`:
  rejection sampling quantities (Algorithm 2, `alg:rejection`).

## Main results

* `mirrorDescent_klBits_le` (Lemma 3.1, `lem:mirrordesc`): `S(ν ‖ μ_t) ≤ S(ν ‖ 𝒰) - t ε² / 16`.
* `mirrorDescent_tvDist_le`, `mirrorDescent_terminates_tvDist_le` (Theorem 3.1,
  `cor:highentropy`): TV error decay `‖μ_t - ν‖_{TV} ≤ √(2(S(ν ‖ 𝒰) - t ε² / 16))` and
  convergence to `‖μ_t - ν‖_{TV} ≤ ε` within `T ≤ 16 ε⁻² S(ν ‖ 𝒰)` iterations.
* `mirrorDescent_finset_converges`: convergence on a fixed finite family `f₁, …, f_k` to
  `|𝔼_ν(f_i) - 𝔼_{μ_t}(f_i)| ≤ ε` for all `i` within `16 ε⁻² S(ν ‖ 𝒰)` iterations.
* `rejectionSampling_correct`, `geometric_expected_trials`, `rejectionSampling_expectedTrials_le`
  (Lemma 3.2, `lem:rejectionsamp`): exactness of rejection sampling and expected-trial bound
  `M_t = 2^n / Z_t ≤ exp((ε / 4) t)`.
-/

public section

namespace Papers.arxiv_2011_12173

open Finset Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators

/-! ### Gibbs distributions and partition functions -/

/-- Partition function `Z(H) = ∑ x, exp(-H(x))` of a real-valued Hamiltonian `H` on a finite
state space. -/
@[expose] noncomputable def partitionFun {α : Type*} [Fintype α] (H : α → ℝ) : ℝ :=
  ∑ x : α, Real.exp (-H x)

/-- Finite-sum formula for `partitionFun`. -/
theorem partitionFun_eq_sum {α : Type*} [Fintype α] (H : α → ℝ) :
    partitionFun H = ∑ x : α, Real.exp (-H x) :=
  rfl

/-- The partition function on a nonempty finite space is strictly positive. -/
theorem partitionFun_pos {α : Type*} [Fintype α] [Nonempty α] (H : α → ℝ) :
    0 < partitionFun H :=
  Finset.sum_pos (fun x _ ↦ Real.exp_pos (-H x)) Finset.univ_nonempty

/-- The Gibbs probability distribution `μ(x) = exp(-H(x)) / Z(H)` on a nonempty finite space. -/
noncomputable def gibbsDist {α : Type*} [Fintype α] [Nonempty α] (H : α → ℝ) : PMF α :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (Real.exp (-H x) / partitionFun H)) (by
    have hpos : 0 < partitionFun H := partitionFun_pos H
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ div_nonneg (Real.exp_pos _).le hpos.le),
      ← Finset.sum_div, show ∑ x : α, Real.exp (-H x) = partitionFun H from rfl,
      div_self hpos.ne', ENNReal.ofReal_one])

/-- Pointwise real probability of a Gibbs distribution. -/
theorem gibbsDist_toReal {α : Type*} [Fintype α] [Nonempty α] (H : α → ℝ) (x : α) :
    (gibbsDist H x).toReal = Real.exp (-H x) / partitionFun H := by
  rw [gibbsDist, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le (partitionFun_pos H).le)]

/-- Every point has strictly positive probability under a Gibbs distribution. -/
theorem gibbsDist_toReal_pos {α : Type*} [Fintype α] [Nonempty α] (H : α → ℝ) (x : α) :
    0 < (gibbsDist H x).toReal := by
  rw [gibbsDist_toReal]
  exact div_pos (Real.exp_pos _) (partitionFun_pos H)

/-- Every point belongs to the support of a Gibbs distribution. -/
theorem mem_support_gibbsDist {α : Type*} [Fintype α] [Nonempty α] (H : α → ℝ) (x : α) :
    x ∈ (gibbsDist H).support := by
  rw [PMF.mem_support_iff]
  intro h
  have hpos := gibbsDist_toReal_pos H x
  rw [h, ENNReal.toReal_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Any distribution on `α` has support contained in the support of any Gibbs distribution. -/
theorem support_subset_gibbsDist {α : Type*} [Fintype α] [Nonempty α] (ν : PMF α) (H : α → ℝ) :
    ν.support ⊆ (gibbsDist H).support :=
  fun x _ ↦ mem_support_gibbsDist H x

/-- The Gibbs distribution with zero Hamiltonian is the uniform distribution on `{0, 1}^n`. -/
theorem gibbsDist_zero (n : ℕ) :
    gibbsDist (fun _ : BitString n ↦ (0 : ℝ)) = uniformBitString n := by
  ext x
  have hZ : partitionFun (fun _ : BitString n ↦ (0 : ℝ)) = (2 : ℝ) ^ n := by
    simp [partitionFun]
  have h1 : (gibbsDist (fun _ : BitString n ↦ (0 : ℝ)) x).toReal =
      (uniformBitString n x).toReal := by
    rw [gibbsDist_toReal, hZ, uniformBitString_toReal]
    simp [div_eq_inv_mul]
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp h1

/-! ### Mirror descent iterates and Lemma 3.1 (`lem:mirrordesc`) -/

/-- Accumulated mirror descent Hamiltonian `H_t(x) = (ε / 4) ∑_{i < t} f_i(x)`
(`main.tex` L558, L649). -/
@[expose] noncomputable def mirrorDescentHamiltonian {n : ℕ} (ε : ℝ)
    (f : ℕ → BitString n → ℝ) (t : ℕ) (x : BitString n) : ℝ :=
  (ε / 4) * ∑ i ∈ Finset.range t, f i x

/-- Finite-sum formula for `mirrorDescentHamiltonian`. -/
theorem mirrorDescentHamiltonian_eq_sum {n : ℕ} (ε : ℝ) (f : ℕ → BitString n → ℝ) (t : ℕ)
    (x : BitString n) :
    mirrorDescentHamiltonian ε f t x = (ε / 4) * ∑ i ∈ Finset.range t, f i x :=
  rfl

/-- Mirror descent iterate `μ_t(x) = exp(-H_t(x)) / Z_t` (`main.tex` L558). -/
@[expose] noncomputable def mirrorDescentDist {n : ℕ} (ε : ℝ)
    (f : ℕ → BitString n → ℝ) (t : ℕ) : PMF (BitString n) :=
  gibbsDist (mirrorDescentHamiltonian ε f t)

/-- Gibbs representation of `mirrorDescentDist`. -/
theorem mirrorDescentDist_eq_gibbs {n : ℕ} (ε : ℝ) (f : ℕ → BitString n → ℝ) (t : ℕ) :
    mirrorDescentDist ε f t = gibbsDist (mirrorDescentHamiltonian ε f t) :=
  rfl

/-- At `t = 0`, the mirror descent distribution is the uniform distribution `𝒰`. -/
theorem mirrorDescentDist_zero {n : ℕ} (ε : ℝ) (f : ℕ → BitString n → ℝ) :
    mirrorDescentDist ε f 0 = uniformBitString n := by
  have hH : mirrorDescentHamiltonian ε f 0 = fun _ ↦ (0 : ℝ) := by
    ext x
    simp [mirrorDescentHamiltonian]
  rw [mirrorDescentDist, hH, gibbsDist_zero]

/-- Elementary quadratic upper bound `exp(-u) ≤ 1 - u + u² / 2` for `u ≥ 0`. -/
private theorem exp_neg_le_one_sub_add_sq_div_two {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hderiv : ∀ t : ℝ, HasDerivAt g (-1 + t + Real.exp (-t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2) (-1 + t) t := by
      have ha : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) - x) (0 - 1) t :=
        (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      have hb : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) ((2 * t ^ 1) / 2) t :=
        (hasDerivAt_pow 2 t).div_const 2
      convert ha.add hb using 1
      ring
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-t) * (-1)) t :=
      (hasDerivAt_neg t).exp
    convert h1.sub h2 using 1
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) ?_
    intro t _
    rw [(hderiv t).deriv]
    linarith [Real.add_one_le_exp (-t)]
  have h0 : g 0 ≤ g u := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu hu
  simp only [g, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, neg_zero, Real.exp_zero, sub_self] at h0
  linarith

/-- Exact one-step KL identity for an exponential-weights / mirror descent update
`H' x = H x + η * g x`. -/
theorem klNats_gibbsDist_add {α : Type*} [Fintype α] [Nonempty α]
    (ν : PMF α) (H g : α → ℝ) (η : ℝ) :
    klNats ν (gibbsDist (fun x ↦ H x + η * g x)) - klNats ν (gibbsDist H) =
      η * expectVal ν g +
        Real.log (expectVal (gibbsDist H) (fun x ↦ Real.exp (-η * g x))) := by
  let H' : α → ℝ := fun x ↦ H x + η * g x
  have hZ : 0 < partitionFun H := partitionFun_pos H
  have hZ' : 0 < partitionFun H' := partitionFun_pos H'
  have hratio : expectVal (gibbsDist H) (fun x ↦ Real.exp (-η * g x)) =
      partitionFun H' / partitionFun H := by
    simp only [expectVal_eq_sum, gibbsDist_toReal, partitionFun, H']
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [div_mul_eq_mul_div, ← Real.exp_add]
    congr 2
    ring
  rw [hratio, klNats_eq_sum, klNats_eq_sum, ← Finset.sum_sub_distrib]
  have hterm (x : α) :
      (ν x).toReal * Real.log ((ν x).toReal / (gibbsDist H' x).toReal) -
      (ν x).toReal * Real.log ((ν x).toReal / (gibbsDist H x).toReal) =
      (ν x).toReal * (η * g x + Real.log (partitionFun H' / partitionFun H)) := by
    by_cases hν : (ν x).toReal = 0
    · simp [hν]
    have hν_pos : 0 < (ν x).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hν)
    have hμ_pos : 0 < (gibbsDist H x).toReal := gibbsDist_toReal_pos H x
    have hμ'_pos : 0 < (gibbsDist H' x).toReal := gibbsDist_toReal_pos H' x
    rw [← mul_sub, Real.log_div hν_pos.ne' hμ'_pos.ne', Real.log_div hν_pos.ne' hμ_pos.ne']
    have hsub : (Real.log (ν x).toReal - Real.log (gibbsDist H' x).toReal) -
        (Real.log (ν x).toReal - Real.log (gibbsDist H x).toReal) =
        Real.log (gibbsDist H x).toReal - Real.log (gibbsDist H' x).toReal := by ring
    rw [hsub, gibbsDist_toReal, gibbsDist_toReal,
      Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_div (Real.exp_pos _).ne' hZ'.ne',
      Real.log_exp, Real.log_exp, Real.log_div hZ'.ne' hZ.ne']
    simp only [H']
    ring
  rw [Finset.sum_congr rfl (fun x _ ↦ hterm x),
    Finset.sum_congr rfl (fun x _ ↦ mul_add _ _ _), Finset.sum_add_distrib,
    ← Finset.sum_mul, PMF.sum_toReal, one_mul, expectVal_eq_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ by ring

/-- One-step relative entropy decrease in nats under mirror descent with step `ε / 4`. -/
theorem klNats_gibbsDist_step_le {α : Type*} [Fintype α] [Nonempty α]
    (ν : PMF α) (H g : α → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hg : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1)
    (hdist : ε ≤ expectVal (gibbsDist H) g - expectVal ν g) :
    klNats ν (gibbsDist (fun x ↦ H x + (ε / 4) * g x)) ≤
      klNats ν (gibbsDist H) - ε ^ 2 / 16 := by
  have hid := klNats_gibbsDist_add ν H g (ε / 4)
  have hexp_pos : 0 < expectVal (gibbsDist H) (fun x ↦ Real.exp (-(ε / 4) * g x)) :=
    Finset.sum_pos (fun x _ ↦ mul_pos (gibbsDist_toReal_pos H x) (Real.exp_pos _))
      Finset.univ_nonempty
  have hmgf : expectVal (gibbsDist H) (fun x ↦ Real.exp (-(ε / 4) * g x)) ≤
      1 - (ε / 4) * expectVal (gibbsDist H) g + (ε / 4) ^ 2 / 2 := by
    have hpt : ∀ x, Real.exp (-(ε / 4) * g x) ≤ 1 - (ε / 4) * g x + (ε / 4) ^ 2 / 2 := fun x ↦ by
      have hu : 0 ≤ (ε / 4) * g x := mul_nonneg (by linarith) (hg x).1
      have h1 := exp_neg_le_one_sub_add_sq_div_two hu
      have hsq : ((ε / 4) * g x) ^ 2 ≤ (ε / 4) ^ 2 := by
        have hg2 : g x ^ 2 ≤ 1 := by nlinarith [(hg x).1, (hg x).2]
        nlinarith [sq_nonneg (ε / 4)]
      rw [neg_mul]
      linarith
    calc expectVal (gibbsDist H) (fun x ↦ Real.exp (-(ε / 4) * g x))
        ≤ expectVal (gibbsDist H) (fun x ↦ 1 - (ε / 4) * g x + (ε / 4) ^ 2 / 2) :=
          expectVal_mono _ hpt
      _ = 1 - (ε / 4) * expectVal (gibbsDist H) g + (ε / 4) ^ 2 / 2 := by
          simp only [expectVal_eq_sum, mul_add, mul_sub, mul_one, Finset.sum_add_distrib,
            Finset.sum_sub_distrib, ← Finset.sum_mul, PMF.sum_toReal, one_mul, Finset.mul_sum]
          congr 2
          refine Finset.sum_congr rfl fun x _ ↦ by ring
  have hlog : Real.log (expectVal (gibbsDist H) (fun x ↦ Real.exp (-(ε / 4) * g x))) ≤
      -(ε / 4) * expectVal (gibbsDist H) g + (ε / 4) ^ 2 / 2 :=
    (Real.log_le_sub_one_of_pos hexp_pos).trans (by linarith)
  have hstep : klNats ν (gibbsDist (fun x ↦ H x + (ε / 4) * g x)) - klNats ν (gibbsDist H) ≤
      -(ε / 4) * (expectVal (gibbsDist H) g - expectVal ν g) + (ε / 4) ^ 2 / 2 := by
    linarith
  nlinarith

/-- One-step relative entropy decrease in bits under mirror descent with step `ε / 4`. -/
theorem klBits_gibbsDist_step_le {α : Type*} [Fintype α] [Nonempty α]
    (ν : PMF α) (H g : α → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hg : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1)
    (hdist : ε ≤ expectVal (gibbsDist H) g - expectVal ν g) :
    klBits ν (gibbsDist (fun x ↦ H x + (ε / 4) * g x)) ≤
      klBits ν (gibbsDist H) - ε ^ 2 / 16 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2
      _ = 1 := Real.log_exp 1
  have hnats := klNats_gibbsDist_step_le ν H g hε hg hdist
  have hdiv := div_le_div_of_nonneg_right hnats hlog2_pos.le
  rw [sub_div] at hdiv
  have h16 : ε ^ 2 / 16 ≤ (ε ^ 2 / 16) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    nlinarith [sq_nonneg ε]
  simp only [klBits_eq_div_log_two] at *
  linarith

/-- **Lemma 3.1** (`lem:mirrordesc`, `main.tex` L570–576):
The distributions `μ_t` of Algorithm 1 (mirror descent) satisfy
`S(ν ‖ μ_t) ≤ -t * ε² / 16 + S(ν ‖ 𝒰)` (in bits, and also in nats). -/
theorem mirrorDescent_klBits_le {n : ℕ} (ν : PMF (BitString n)) {ε : ℝ} (hε : 0 ≤ ε)
    (f : ℕ → BitString n → ℝ) (t : ℕ)
    (hf : ∀ i < t, ∀ x, f i x ∈ Set.Icc (0 : ℝ) 1)
    (hdist : ∀ i < t, ε ≤ expectVal (mirrorDescentDist ε f i) (f i) - expectVal ν (f i)) :
    klBits ν (mirrorDescentDist ε f t) ≤
      -(t : ℝ) * (ε ^ 2 / 16) + klBits ν (uniformBitString n) := by
  induction t with
  | zero =>
    rw [mirrorDescentDist_zero]
    simp
  | succ k ih =>
    have hstep_H : mirrorDescentHamiltonian ε f (k + 1) =
        fun x ↦ mirrorDescentHamiltonian ε f k x + (ε / 4) * f k x := by
      ext x
      simp only [mirrorDescentHamiltonian, Finset.sum_range_succ, mul_add]
    have hstep := klBits_gibbsDist_step_le ν (mirrorDescentHamiltonian ε f k) (f k) hε
      (hf k (Nat.lt_succ_self k)) (hdist k (Nat.lt_succ_self k))
    have ihk := ih (fun i hi ↦ hf i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ hdist i (Nat.lt_succ_of_lt hi))
    rw [mirrorDescentDist] at ihk
    rw [mirrorDescentDist, hstep_H]
    push_cast
    linarith

/-- **Theorem 3.1, part 1** (`cor:highentropy`, Eq. `equ:totalvariationperiteration`,
`main.tex` L595): at every step `t` of mirror descent,
`‖μ_t - ν‖_{TV} ≤ √(2 (S(ν ‖ 𝒰) - t ε² / 16))`. -/
theorem mirrorDescent_tvDist_le {n : ℕ} (ν : PMF (BitString n)) {ε : ℝ} (hε : 0 ≤ ε)
    (f : ℕ → BitString n → ℝ) (t : ℕ)
    (hf : ∀ i < t, ∀ x, f i x ∈ Set.Icc (0 : ℝ) 1)
    (hdist : ∀ i < t, ε ≤ expectVal (mirrorDescentDist ε f i) (f i) - expectVal ν (f i)) :
    dist (mirrorDescentDist ε f t) ν ≤
      Real.sqrt (2 * (klBits ν (uniformBitString n) - (t : ℝ) * (ε ^ 2 / 16))) := by
  have hpin : dist (mirrorDescentDist ε f t) ν ≤
      Real.sqrt (2 * klBits ν (mirrorDescentDist ε f t)) :=
    tvDist_le_sqrt_two_mul_klBits (support_subset_gibbsDist ν (mirrorDescentHamiltonian ε f t))
  have hkl := mirrorDescent_klBits_le ν hε f t hf hdist
  exact hpin.trans (Real.sqrt_le_sqrt (by linarith))

/-- Iteration bound: no valid sequence of `t` distinguishing functions with advantage `ε > 0`
can exceed `16 ε⁻² S(ν ‖ 𝒰)` steps. -/
theorem mirrorDescent_steps_le {n : ℕ} (ν : PMF (BitString n)) {ε : ℝ} (hε : 0 < ε)
    (f : ℕ → BitString n → ℝ) (t : ℕ)
    (hf : ∀ i < t, ∀ x, f i x ∈ Set.Icc (0 : ℝ) 1)
    (hdist : ∀ i < t, ε ≤ expectVal (mirrorDescentDist ε f i) (f i) - expectVal ν (f i)) :
    (t : ℝ) ≤ 16 * klBits ν (uniformBitString n) / ε ^ 2 := by
  have hnn : 0 ≤ klBits ν (mirrorDescentDist ε f t) :=
    klBits_nonneg (support_subset_gibbsDist ν _)
  have hkl := mirrorDescent_klBits_le ν hε.le f t hf hdist
  rw [le_div_iff₀ (sq_pos_of_pos hε)]
  linarith

/-- Recursive execution of Algorithm 1 (`alg:HUtomo`, `main.tex` L532–554) driven by a
distinguisher oracle `oracle : PMF (BitString n) → Option (BitString n → ℝ)`:
returns `(t, f)` where `t ≤ T` is the stopping round and `f i` (`i < t`) are the received
distinguishing functions. -/
noncomputable def runMirrorDescent {n : ℕ} (ε : ℝ)
    (oracle : PMF (BitString n) → Option (BitString n → ℝ)) :
    ℕ → ℕ × (ℕ → BitString n → ℝ)
  | 0 => (0, fun _ _ ↦ 0)
  | k + 1 =>
    let res := runMirrorDescent ε oracle k
    if res.1 < k then
      res
    else
      match oracle (mirrorDescentDist ε res.2 k) with
      | none => res
      | some g => (k + 1, Function.update res.2 k g)

private theorem mirrorDescentHamiltonian_congr {n : ℕ} (ε : ℝ)
    {f₁ f₂ : ℕ → BitString n → ℝ} {t : ℕ} (h : ∀ i < t, f₁ i = f₂ i) :
    mirrorDescentHamiltonian ε f₁ t = mirrorDescentHamiltonian ε f₂ t := by
  ext x
  simp only [mirrorDescentHamiltonian]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [h i (Finset.mem_range.mp hi)]

private theorem mirrorDescentDist_congr {n : ℕ} (ε : ℝ)
    {f₁ f₂ : ℕ → BitString n → ℝ} {t : ℕ} (h : ∀ i < t, f₁ i = f₂ i) :
    mirrorDescentDist ε f₁ t = mirrorDescentDist ε f₂ t := by
  simp only [mirrorDescentDist, mirrorDescentHamiltonian_congr ε h]

/-- Invariant of `runMirrorDescent`: it stops at `t ≤ T`, every recorded `f i` (`i < t`) was
returned by `oracle (μ_i)`, and if `t < T` then `oracle (μ_t) = none`. -/
theorem runMirrorDescent_spec {n : ℕ} (ε : ℝ)
    (oracle : PMF (BitString n) → Option (BitString n → ℝ)) (T : ℕ) :
    let res := runMirrorDescent ε oracle T
    res.1 ≤ T ∧
    (∀ i < res.1, oracle (mirrorDescentDist ε res.2 i) = some (res.2 i)) ∧
    (res.1 < T → oracle (mirrorDescentDist ε res.2 res.1) = none) := by
  induction T with
  | zero =>
    simp [runMirrorDescent]
  | succ k ih =>
    rcases ih with ⟨hle, hrec, hstop⟩
    change (let res := if (runMirrorDescent ε oracle k).1 < k then
        runMirrorDescent ε oracle k
      else match oracle (mirrorDescentDist ε (runMirrorDescent ε oracle k).2 k) with
        | none => runMirrorDescent ε oracle k
        | some g => (k + 1, Function.update (runMirrorDescent ε oracle k).2 k g)
      res.1 ≤ k + 1 ∧
      (∀ i < res.1, oracle (mirrorDescentDist ε res.2 i) = some (res.2 i)) ∧
      (res.1 < k + 1 → oracle (mirrorDescentDist ε res.2 res.1) = none))
    by_cases hlt : (runMirrorDescent ε oracle k).1 < k
    · simp only [hlt, ↓reduceIte]
      exact ⟨Nat.le_succ_of_le hle, hrec, fun _ ↦ hstop hlt⟩
    · have heq : (runMirrorDescent ε oracle k).1 = k := le_antisymm hle (not_lt.mp hlt)
      simp only [hlt, ↓reduceIte]
      cases hor : oracle (mirrorDescentDist ε (runMirrorDescent ε oracle k).2 k) with
      | none =>
        refine ⟨Nat.le_succ_of_le hle, hrec, fun _ ↦ ?_⟩
        rw [heq]
        exact hor
      | some g =>
        dsimp only
        refine ⟨le_rfl, ?_, fun h ↦ absurd h (lt_irrefl _)⟩
        intro i hi
        have hcongr : mirrorDescentDist ε
            (Function.update (runMirrorDescent ε oracle k).2 k g) i =
            mirrorDescentDist ε (runMirrorDescent ε oracle k).2 i :=
          mirrorDescentDist_congr ε fun j hj ↦ by
            have hjk : j ≠ k := by omega
            simp [Function.update, hjk]
        rw [hcongr]
        by_cases hik : i = k
        · subst hik
          simp [Function.update, hor]
        · have hik' : i < k := by omega
          have hik'' : i < (runMirrorDescent ε oracle k).1 := by omega
          simp only [Function.update, hik, ↓reduceDIte]
          exact hrec i hik''

/-- **Theorem 3.1** (`cor:highentropy`, `main.tex` L583–599):
Given any sound distinguisher oracle for `ν` with parameter `ε > 0`, Algorithm 1
(`runMirrorDescent`) with budget `T = ⌈16 ε⁻² S(ν ‖ 𝒰)⌉ + 1` halts at a round
`t ≤ 16 ε⁻² S(ν ‖ 𝒰)` whose output Gibbs distribution `μ_t` satisfies `‖μ_t - ν‖_{TV} ≤ ε`. -/
theorem mirrorDescent_terminates_tvDist_le {n : ℕ} (ν : PMF (BitString n)) {ε : ℝ} (hε : 0 < ε)
    (oracle : PMF (BitString n) → Option (BitString n → ℝ))
    (hsound : ∀ μ g, oracle μ = some g →
      (∀ x, g x ∈ Set.Icc (0 : ℝ) 1) ∧ ε ≤ expectVal μ g - expectVal ν g)
    (hcomplete : ∀ μ, oracle μ = none →
      ∀ g : BitString n → ℝ, (∀ x, g x ∈ Set.Icc (0 : ℝ) 1) →
        expectVal μ g - expectVal ν g < ε) :
    let T := Nat.ceil (16 * klBits ν (uniformBitString n) / ε ^ 2) + 1
    let res := runMirrorDescent ε oracle T
    (res.1 : ℝ) ≤ 16 * klBits ν (uniformBitString n) / ε ^ 2 ∧
    (∀ i < res.1, (∀ x, res.2 i x ∈ Set.Icc (0 : ℝ) 1) ∧
      ε ≤ expectVal (mirrorDescentDist ε res.2 i) (res.2 i) - expectVal ν (res.2 i)) ∧
    dist (mirrorDescentDist ε res.2 res.1) ν ≤ ε := by
  intro T res
  have ⟨_, hrec, hstop⟩ := runMirrorDescent_spec ε oracle T
  have hvalid : ∀ i < res.1, (∀ x, res.2 i x ∈ Set.Icc (0 : ℝ) 1) ∧
      ε ≤ expectVal (mirrorDescentDist ε res.2 i) (res.2 i) - expectVal ν (res.2 i) :=
    fun i hi ↦ hsound _ _ (hrec i hi)
  have hsteps : (res.1 : ℝ) ≤ 16 * klBits ν (uniformBitString n) / ε ^ 2 :=
    mirrorDescent_steps_le ν hε res.2 res.1 (fun i hi ↦ (hvalid i hi).1)
      (fun i hi ↦ (hvalid i hi).2)
  have hlt : res.1 < T := by
    have hceil : 16 * klBits ν (uniformBitString n) / ε ^ 2 ≤
        (Nat.ceil (16 * klBits ν (uniformBitString n) / ε ^ 2) : ℝ) := Nat.le_ceil _
    have hle_nat : res.1 ≤ Nat.ceil (16 * klBits ν (uniformBitString n) / ε ^ 2) := by
      exact_mod_cast hsteps.trans hceil
    omega
  have hnone := hstop hlt
  exact ⟨hsteps, hvalid, tvDist_le_of_forall_expectVal_sub_lt _ ν (hcomplete _ hnone)⟩

/-- Finite test-family convergence of mirror descent (used in Theorems 2.3 and 6.1):
given `f₁, …, f_k : {0, 1}^n → [0, 1]` and `ε > 0`, mirror descent converges in at most
`t ≤ 16 ε⁻² S(ν ‖ 𝒰)` iterations to a Gibbs distribution `μ_t` built from `{f_i, 1 - f_i}`
such that `|𝔼_ν(f_i) - 𝔼_{μ_t}(f_i)| ≤ ε` for all `i`. -/
theorem mirrorDescent_finset_converges {n k : ℕ} (ν : PMF (BitString n)) {ε : ℝ} (hε : 0 < ε)
    (f : Fin k → BitString n → ℝ) (hf : ∀ i x, f i x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (t : ℕ) (g : ℕ → BitString n → ℝ),
      (t : ℝ) ≤ 16 * klBits ν (uniformBitString n) / ε ^ 2 ∧
      (∀ j < t, ∃ i : Fin k, g j = f i ∨ g j = fun x ↦ 1 - f i x) ∧
      (∀ j < t, ∀ x, g j x ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ i : Fin k, |expectVal ν (f i) - expectVal (mirrorDescentDist ε g t) (f i)| ≤ ε := by
  classical
  let oracle : PMF (BitString n) → Option (BitString n → ℝ) := fun μ ↦
    if h1 : ∃ i : Fin k, ε < expectVal μ (f i) - expectVal ν (f i) then
      some (f h1.choose)
    else if h2 : ∃ i : Fin k, ε < expectVal ν (f i) - expectVal μ (f i) then
      some (fun x ↦ 1 - f h2.choose x)
    else
      none
  let T := Nat.ceil (16 * klBits ν (uniformBitString n) / ε ^ 2) + 1
  let res := runMirrorDescent ε oracle T
  have ⟨_, hrec, hstop⟩ := runMirrorDescent_spec ε oracle T
  have hor_prop : ∀ μ g', oracle μ = some g' →
      (∃ i : Fin k, g' = f i ∨ g' = fun x ↦ 1 - f i x) ∧
      (∀ x, g' x ∈ Set.Icc (0 : ℝ) 1) ∧
      ε ≤ expectVal μ g' - expectVal ν g' := by
    intro μ g' hor
    dsimp only [oracle] at hor
    split_ifs at hor with h1 h2
    · cases hor
      exact ⟨⟨h1.choose, Or.inl rfl⟩, hf h1.choose, h1.choose_spec.le⟩
    · cases hor
      refine ⟨⟨h2.choose, Or.inr rfl⟩, fun x ↦ ?_, ?_⟩
      · exact ⟨by linarith [(hf h2.choose x).2], by linarith [(hf h2.choose x).1]⟩
      · rw [expectVal_one_sub, expectVal_one_sub]
        linarith [h2.choose_spec]
  have hvalid : ∀ j < res.1,
      (∃ i : Fin k, res.2 j = f i ∨ res.2 j = fun x ↦ 1 - f i x) ∧
      (∀ x, res.2 j x ∈ Set.Icc (0 : ℝ) 1) ∧
      ε ≤ expectVal (mirrorDescentDist ε res.2 j) (res.2 j) - expectVal ν (res.2 j) :=
    fun j hj ↦ hor_prop _ _ (hrec j hj)
  have hsteps : (res.1 : ℝ) ≤ 16 * klBits ν (uniformBitString n) / ε ^ 2 :=
    mirrorDescent_steps_le ν hε res.2 res.1 (fun j hj ↦ (hvalid j hj).2.1)
      (fun j hj ↦ (hvalid j hj).2.2)
  have hlt : res.1 < T := by
    have hceil : 16 * klBits ν (uniformBitString n) / ε ^ 2 ≤
        (Nat.ceil (16 * klBits ν (uniformBitString n) / ε ^ 2) : ℝ) := Nat.le_ceil _
    have hle_nat : res.1 ≤ Nat.ceil (16 * klBits ν (uniformBitString n) / ε ^ 2) := by
      exact_mod_cast hsteps.trans hceil
    omega
  have hnone := hstop hlt
  refine ⟨res.1, res.2, hsteps, fun j hj ↦ (hvalid j hj).1, fun j hj ↦ (hvalid j hj).2.1, ?_⟩
  intro i
  dsimp only [oracle] at hnone
  by_cases h1 : ∃ j : Fin k, ε < expectVal (mirrorDescentDist ε res.2 res.1) (f j) -
      expectVal ν (f j)
  · rw [dite_eq_left h1] at hnone
    cases hnone
  · rw [dite_eq_right h1] at hnone
    by_cases h2 : ∃ j : Fin k, ε < expectVal ν (f j) -
        expectVal (mirrorDescentDist ε res.2 res.1) (f j)
    · rw [dite_eq_left h2] at hnone
      cases hnone
    · push Not at h1 h2
      rw [abs_le]
      exact ⟨by linarith [h1 i], h2 i⟩

/-! ### Rejection sampling (Algorithm 2 and Lemma 3.2 `lem:rejectionsamp`) -/

/-- Acceptance probability `μ(x) / (M * γ(x))` at candidate `x` in rejection sampling
(Algorithm 2, `main.tex` L637–641). -/
@[expose] noncomputable def rejectionRatio {α : Type*} (μ γ : PMF α) (M : ℝ) (x : α) : ℝ :=
  (μ x).toReal / (M * (γ x).toReal)

/-- Ratio formula for `rejectionRatio`. -/
theorem rejectionRatio_eq_div {α : Type*} (μ γ : PMF α) (M : ℝ) (x : α) :
    rejectionRatio μ γ M x = (μ x).toReal / (M * (γ x).toReal) :=
  rfl

/-- Overall one-trial acceptance probability `∑ x, γ(x) * (μ(x) / (M * γ(x)))` equals `M⁻¹`. -/
theorem rejectionAcceptProb_eq_inv {α : Type*} [Fintype α] (μ γ : PMF α) {M : ℝ} (hM : 0 < M)
    (hsupp : μ.support ⊆ γ.support) :
    ∑ x : α, (γ x).toReal * rejectionRatio μ γ M x = M⁻¹ := by
  have hterm (x : α) : (γ x).toReal * rejectionRatio μ γ M x = (μ x).toReal / M := by
    by_cases hμ : μ x = 0
    · simp [rejectionRatio, hμ]
    · have hγ : γ x ≠ 0 := (PMF.mem_support_iff γ x).mp (hsupp ((PMF.mem_support_iff μ x).mpr hμ))
      have hγ_pos : 0 < (γ x).toReal := ENNReal.toReal_pos hγ (PMF.apply_ne_top _ _)
      rw [rejectionRatio]
      field_simp [hM.ne', hγ_pos.ne']
  simp only [hterm, ← Finset.sum_div, PMF.sum_toReal, one_div]

/-- Exact output distribution of rejection sampling conditional on acceptance (Algorithm 2). -/
noncomputable def rejectionOutputDist {α : Type*} [Fintype α] (μ γ : PMF α) (M : ℝ)
    (hM : 0 < M) (hsupp : μ.support ⊆ γ.support) : PMF α :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal ((γ x).toReal * rejectionRatio μ γ M x * M)) (by
    have hnn : ∀ x : α, 0 ≤ (γ x).toReal * rejectionRatio μ γ M x * M := fun x ↦ by
      unfold rejectionRatio
      positivity
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hnn x), ← Finset.sum_mul,
      rejectionAcceptProb_eq_inv μ γ hM hsupp, inv_mul_cancel₀ hM.ne', ENNReal.ofReal_one])

/-- **Correctness of rejection sampling** (`main.tex` L627–629): conditioned on acceptance,
Algorithm 2 outputs a sample distributed identically to `μ`. -/
theorem rejectionSampling_correct {α : Type*} [Fintype α] (μ γ : PMF α) {M : ℝ} (hM : 0 < M)
    (hsupp : μ.support ⊆ γ.support) :
    rejectionOutputDist μ γ M hM hsupp = μ := by
  ext x
  have hval : (γ x).toReal * rejectionRatio μ γ M x * M = (μ x).toReal := by
    by_cases hμ : μ x = 0
    · simp [rejectionRatio, hμ]
    · have hγ : γ x ≠ 0 := (PMF.mem_support_iff γ x).mp (hsupp ((PMF.mem_support_iff μ x).mpr hμ))
      have hγ_pos : 0 < (γ x).toReal := ENNReal.toReal_pos hγ (PMF.apply_ne_top _ _)
      rw [rejectionRatio]
      field_simp [hM.ne', hγ_pos.ne']
  rw [rejectionOutputDist, PMF.ofFintype_apply, hval, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]

/-- Expected number of trials of a geometric random variable with success probability `p ∈ (0, 1]`
equals `p⁻¹` (`main.tex` L629). -/
theorem geometric_expected_trials {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * (1 - p) ^ k * p = p⁻¹ := by
  have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hq1 : 1 - p < 1 := by linarith
  have hnorm : ‖(1 - p : ℝ)‖ < 1 := by rw [Real.norm_of_nonneg hq0]; exact hq1
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have h2 := hasSum_geometric_of_norm_lt_one hnorm
  have h3 : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * (1 - p) ^ k)
      ((1 - p) / (1 - (1 - p)) ^ 2 + (1 - (1 - p))⁻¹) := by
    have hadd := h1.add h2
    refine hadd.congr_fun fun k ↦ ?_
    push_cast
    ring
  have h4 := h3.mul_right p
  rw [h4.tsum_eq]
  field_simp [hp0.ne']
  ring

/-- Envelope constant `M_t = 2^n / Z_t` for rejection sampling from `μ_t` with uniform proposal
`𝒰` (`main.tex` L651). -/
@[expose] noncomputable def mirrorDescentM {n : ℕ} (ε : ℝ) (f : ℕ → BitString n → ℝ) (t : ℕ) : ℝ :=
  (2 : ℝ) ^ n / partitionFun (mirrorDescentHamiltonian ε f t)

/-- `M_t` is strictly positive. -/
theorem mirrorDescentM_pos {n : ℕ} (ε : ℝ) (f : ℕ → BitString n → ℝ) (t : ℕ) :
    0 < mirrorDescentM ε f t :=
  div_pos (by positivity) (partitionFun_pos _)

/-- Acceptance ratio identity (`main.tex` L654): for `μ_t` and `M_t = 2^n / Z_t` with uniform
proposal `𝒰`, `μ_t(x) / (M_t 𝒰(x)) = exp(-H_t(x))` (computable without knowing `Z_t`). -/
theorem mirrorDescent_rejectionRatio_eq {n : ℕ} (ε : ℝ) (f : ℕ → BitString n → ℝ)
    (t : ℕ) (x : BitString n) :
    rejectionRatio (mirrorDescentDist ε f t) (uniformBitString n) (mirrorDescentM ε f t) x =
      Real.exp (-mirrorDescentHamiltonian ε f t x) := by
  have hZ : 0 < partitionFun (mirrorDescentHamiltonian ε f t) := partitionFun_pos _
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [rejectionRatio, mirrorDescentDist, gibbsDist_toReal, uniformBitString_toReal, mirrorDescentM]
  field_simp [hZ.ne', h2.ne']

/-- **Lemma 3.2** (`lem:rejectionsamp`, `main.tex` L657–682):
At iteration `t` of Algorithm 1 with `[0, 1]`-valued test functions `f_0, …, f_{t-1}` and
`ε ≥ 0`, rejection sampling with uniform proposal `𝒰` and `M_t = 2^n / Z_t` has valid
acceptance probabilities `exp(-H_t(x)) ≤ 1`, satisfies `1 ≤ M_t`, and requires at most
`M_t ≤ exp((ε / 4) * t)` trials (and evaluations of `H_t`) in expectation. -/
theorem rejectionSampling_expectedTrials_le {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (f : ℕ → BitString n → ℝ) (t : ℕ) (hf : ∀ i < t, ∀ x, f i x ∈ Set.Icc (0 : ℝ) 1) :
    (∀ x, rejectionRatio (mirrorDescentDist ε f t) (uniformBitString n)
      (mirrorDescentM ε f t) x ≤ 1) ∧
    1 ≤ mirrorDescentM ε f t ∧
    mirrorDescentM ε f t ≤ Real.exp ((ε / 4) * t) := by
  have hH_bounds : ∀ x : BitString n,
      0 ≤ mirrorDescentHamiltonian ε f t x ∧ mirrorDescentHamiltonian ε f t x ≤ (ε / 4) * t := by
    intro x
    simp only [mirrorDescentHamiltonian]
    constructor
    · exact mul_nonneg (by linarith)
        (Finset.sum_nonneg fun i hi ↦ (hf i (Finset.mem_range.mp hi) x).1)
    · have hsum : ∑ i ∈ Finset.range t, f i x ≤ t := by
        calc ∑ i ∈ Finset.range t, f i x ≤ ∑ _i ∈ Finset.range t, (1 : ℝ) :=
              Finset.sum_le_sum fun i hi ↦ (hf i (Finset.mem_range.mp hi) x).2
          _ = t := by simp
      exact mul_le_mul_of_nonneg_left hsum (by linarith)
  have hZ_le : partitionFun (mirrorDescentHamiltonian ε f t) ≤ (2 : ℝ) ^ n := by
    calc partitionFun (mirrorDescentHamiltonian ε f t)
        ≤ ∑ _x : BitString n, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ ↦ Real.exp_le_one_iff.mpr (by linarith [(hH_bounds x).1])
      _ = (2 : ℝ) ^ n := by simp
  have hZ_ge : (2 : ℝ) ^ n * Real.exp (-((ε / 4) * t)) ≤
      partitionFun (mirrorDescentHamiltonian ε f t) := by
    calc (2 : ℝ) ^ n * Real.exp (-((ε / 4) * t))
        = ∑ _x : BitString n, Real.exp (-((ε / 4) * t)) := by simp
      _ ≤ partitionFun (mirrorDescentHamiltonian ε f t) :=
          Finset.sum_le_sum fun x _ ↦ Real.exp_le_exp.mpr (by linarith [(hH_bounds x).2])
  have hZ_pos : 0 < partitionFun (mirrorDescentHamiltonian ε f t) := partitionFun_pos _
  refine ⟨fun x ↦ ?_, ?_, ?_⟩
  · rw [mirrorDescent_rejectionRatio_eq]
    exact Real.exp_le_one_iff.mpr (by linarith [(hH_bounds x).1])
  · rw [mirrorDescentM, one_le_div hZ_pos]
    exact hZ_le
  · rw [mirrorDescentM, div_le_iff₀ hZ_pos]
    have hmul := mul_le_mul_of_nonneg_left hZ_ge (Real.exp_pos ((ε / 4) * t)).le
    have hcancel : Real.exp ((ε / 4) * t) * ((2 : ℝ) ^ n * Real.exp (-((ε / 4) * t))) =
        (2 : ℝ) ^ n := by
      rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith

end Papers.arxiv_2011_12173
