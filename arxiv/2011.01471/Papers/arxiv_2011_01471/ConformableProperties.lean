module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prakash Kumar Das, "New multi-hump exact
   solitons of a coupled Korteweg-de-Vries system with conformable derivative describing shallow
   water waves via RCAM", arXiv:2011.01471, https://arxiv.org/abs/2011.01471v1, DOI:
   https://doi.org/10.1088/1402-4896/abb738. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_01471.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Conformable Derivative Properties and Traveling-Wave Reduction (`arXiv:2011.01471`)

Formalizes the conformable-calculus foundations and PDE-to-ODE traveling-wave reduction of
Prakash Kumar Das (`arXiv:2011.01471`, `FcKdV_IOP.tex`), verified under standard Lean axioms:

* **Definition 2.1 (`FcKdV_IOP.tex:143-149`, )**: uniqueness, evaluation, and a
  non-vacuity witness (`Real.sqrt` at order `1 / 2`) for the right-hand boundary conformable
  derivative at `t = 0`.
* **Section 2 Properties 1–6 (`FcKdV_IOP.tex:151-159`)**: linearity, power rule, constant rule,
  product rule, classical-derivative relation, and both a counterexample
  (`conformableDeriv_div_paper_erratum`) refuting the printed `+`-sign quotient rule in
  Property 5 (`FcKdV_IOP.tex:157`) and its sharp `-`-sign repair (`conformableDeriv_div_repair`).
* **Theorem 2.2 (`FcKdV_IOP.tex:160-162`)**: the conformable chain rule.
* **Classical Hirota–Satsuma Limit (`FcKdV_IOP.tex:132`)**: equivalence of the coupled conformable
  KdV system at `α = β = 1` with the classical Hirota–Satsuma coupled KdV system.
* **Section 4 Traveling-Wave Reduction (`FcKdV_IOP.tex:233-256`, –)**:
  first-order and arbitrary-order `n`-th conformable derivatives along the conformable
  traveling-wave coordinate `\xi(x, t)`, positivity and squaring identities for the wave parameters
  `\lambda_1, \lambda_2`, and the exact pointwise equivalence between the coupled conformable KdV
  PDE system and the reduced third-order coupled ODE system.
-/

namespace Papers.arxiv_2011_01471

public section

open Filter Set

/-! ### 1. Conformable Derivative at Zero (Definition 2.1, ) -/

/-- Uniqueness of the conformable derivative at `t = 0` defined via the right-hand limit. -/
theorem HasConformableDerivAtZero.unique {α : ℝ} {f : ℝ → ℝ} {f₁' f₂' : ℝ}
    (h₁ : HasConformableDerivAtZero α f f₁') (h₂ : HasConformableDerivAtZero α f f₂') :
    f₁' = f₂' := by
  rw [hasConformableDerivAtZero_iff] at h₁ h₂
  exact h₁.unique h₂

/-- Evaluation of `conformableDerivAtZero` when the right-hand boundary limit exists. -/
theorem HasConformableDerivAtZero.conformableDerivAtZero_eq {α : ℝ} {f : ℝ → ℝ} {f' : ℝ}
    (h : HasConformableDerivAtZero α f f') :
    conformableDerivAtZero α f = f' := by
  rw [hasConformableDerivAtZero_iff] at h
  rw [conformableDerivAtZero_apply]
  exact h.weightedConformableDerivAtZero_eq

/-- Non-vacuity witness for the conformable derivative at `t = 0`: `Real.sqrt` has order-`1 / 2`
conformable derivative `1 / 2` at `t = 0`, and
`conformableDerivAtZero (1 / 2) Real.sqrt = 1 / 2`. -/
theorem hasConformableDerivAtZero_sqrt_half :
    HasConformableDerivAtZero (1 / 2) Real.sqrt (1 / 2) ∧
      conformableDerivAtZero (1 / 2) Real.sqrt = 1 / 2 := by
  rw [hasConformableDerivAtZero_iff, conformableDerivAtZero_apply]
  exact FractionalCalculus.weightedConformableDerivAtZero_khalil_sqrt

/-! ### 2. Properties of the Conformable Derivative (Section 2, Properties 1–6) -/

/-- Linearity of the conformable derivative under real linear combinations. -/
theorem conformableDeriv_linear_comb_paper {α a b t : ℝ} {f g : ℝ → ℝ}
    (hf : ConformableDifferentiableAt α f t) (hg : ConformableDifferentiableAt α g t) :
    conformableDeriv α (fun s ↦ a * f s + b * g s) t =
      a * conformableDeriv α f t + b * conformableDeriv α g t :=
  conformableDeriv_linear_comb hf hg

/-- Conformable power rule on the positive half-line: `T_α(s ↦ s ^ p)(t) = p * t ^ (p - α)`. -/
theorem conformableDeriv_rpow_paper (α p : ℝ) {t : ℝ} (ht : 0 < t) :
    conformableDeriv α (fun s : ℝ ↦ s ^ p) t = p * t ^ (p - α) :=
  conformableDeriv_rpow α p ht

/-- The conformable derivative of any constant function vanishes identically. -/
theorem conformableDeriv_const_paper (α c t : ℝ) :
    conformableDeriv α (fun _ : ℝ ↦ c) t = 0 :=
  conformableDeriv_const α c t

/-- Product rule for the conformable derivative at `t > 0`. -/
theorem conformableDeriv_mul_paper {α t : ℝ} {f g : ℝ → ℝ} (ht : 0 < t)
    (hf : ConformableDifferentiableAt α f t) (hg : ConformableDifferentiableAt α g t) :
    conformableDeriv α (fun s ↦ f s * g s) t =
      f t * conformableDeriv α g t + g t * conformableDeriv α f t :=
  conformableDeriv_mul ht hf hg

/-- Counterexample refuting the printed `+`-sign conformable quotient rule under all standing
hypotheses (`0 < α ≤ 1`, `0 < t`, conformable differentiability of `f` and `g`, and `g t ≠ 0`).
Taking `f = g = id` at `t = 1` gives `T_α(f / g)(1) = 0 ≠ 2`. -/
theorem conformableDeriv_div_paper_erratum :
    ∀ α : ℝ, 0 < α → α ≤ 1 →
      ∃ (f g : ℝ → ℝ) (t : ℝ),
        0 < t ∧
        ConformableDifferentiableAt α f t ∧
        ConformableDifferentiableAt α g t ∧
        g t ≠ 0 ∧
        conformableDeriv α (fun s ↦ f s / g s) t ≠
          (g t * conformableDeriv α f t + f t * conformableDeriv α g t) / (g t) ^ 2 := by
  intro α _ _
  refine ⟨id, id, 1, by norm_num, ?_, ?_, one_ne_zero, ?_⟩
  · exact (conformableDifferentiableAt_iff_differentiableAt (by norm_num)).mpr differentiableAt_id
  · exact (conformableDifferentiableAt_iff_differentiableAt (by norm_num)).mpr differentiableAt_id
  · have hev : (fun s : ℝ ↦ id s / id s) =ᶠ[nhds (1 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with s hs
      exact div_self (ne_of_gt hs)
    have hlhs : conformableDeriv α (fun s : ℝ ↦ id s / id s) 1 = 0 := by
      rw [conformableDeriv_congr_of_eventuallyEq hev (by norm_num), conformableDeriv_const]
    have hid : conformableDeriv α (id : ℝ → ℝ) 1 = 1 := by
      rw [conformableDeriv_eq_mul_deriv α id (by norm_num), Real.one_rpow, deriv_id, one_mul]
    rw [hlhs, hid]
    norm_num

/-- Sharp repaired quotient rule for the conformable derivative at `t > 0` with `g t ≠ 0`:
the numerator carries a minus sign rather than a plus sign. -/
theorem conformableDeriv_div_repair {α t : ℝ} {f g : ℝ → ℝ} (ht : 0 < t)
    (hf : ConformableDifferentiableAt α f t) (hg : ConformableDifferentiableAt α g t)
    (hg0 : g t ≠ 0) :
    conformableDeriv α (fun s ↦ f s / g s) t =
      (g t * conformableDeriv α f t - f t * conformableDeriv α g t) / (g t) ^ 2 :=
  conformableDeriv_div ht hf hg hg0

/-- Relation between the conformable derivative and the classical derivative at `t > 0`. -/
theorem conformableDeriv_eq_mul_deriv_paper (α : ℝ) (f : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    conformableDeriv α f t = t ^ (1 - α) * deriv f t :=
  conformableDeriv_eq_mul_deriv α f ht

/-! ### 3. Conformable Chain Rule (Theorem 2.2) -/

/-- Conformable chain rule at `t > 0` for classically differentiable functions `g` at `t` and
`f` at `g t`. -/
theorem conformableDeriv_comp_paper {α t : ℝ} {f g : ℝ → ℝ} (ht : 0 < t)
    (hg : DifferentiableAt ℝ g t) (hf : DifferentiableAt ℝ f (g t)) :
    conformableDeriv α (f ∘ g) t = t ^ (1 - α) * deriv g t * deriv f (g t) :=
  conformableDeriv_comp_of_differentiableAt ht
    ((conformableDifferentiableAt_iff_differentiableAt ht).mpr hg) hf

/-! ### 4. Classical Hirota–Satsuma Limit (`α = β = 1`) -/

/-- At `α = β = 1` and `(x, t)` in the open first quadrant, the coupled conformable KdV system
coincides pointwise with the classical Hirota–Satsuma coupled KdV system. -/
theorem solvesCoupledConformableKdVAt_one_iff (a b : ℝ) (u v : ℝ → ℝ → ℝ) {x t : ℝ}
    (hx : 0 < x) (ht : 0 < t) :
    SolvesCoupledConformableKdVAt a b 1 1 u v x t ↔
      SolvesClassicalHirotaSatsumaAt a b u v x t := by
  rw [solvesCoupledConformableKdVAt_iff, solvesClassicalHirotaSatsumaAt_iff,
    conformableDeriv_one_eq_deriv (fun s ↦ u x s) ht,
    conformableDeriv_one_eq_deriv (fun y ↦ u y t) hx,
    conformableDeriv_one_eq_deriv (fun y ↦ v y t) hx,
    conformableDeriv_one_eq_deriv (fun s ↦ v x s) ht,
    iteratedConformableDeriv_one_eq_iteratedDeriv 3 (fun y ↦ u y t) hx,
    iteratedConformableDeriv_one_eq_iteratedDeriv 3 (fun y ↦ v y t) hx]

/-! ### 5. Traveling-Wave Transformation and PDE–ODE Reduction (–) -/

private theorem travelingWaveCoord_eq_conformableWaveCoord_time (k c α β ξ₀ x : ℝ) :
    (fun s ↦ travelingWaveCoord k c α β ξ₀ x s) =
      conformableWaveCoord c β ((k / α) * x ^ α + ξ₀) := by
  ext s
  simp only [travelingWaveCoord_apply, conformableWaveCoord_apply]
  ring

private theorem travelingWaveCoord_eq_conformableWaveCoord_space (k c α β ξ₀ t : ℝ) :
    (fun y ↦ travelingWaveCoord k c α β ξ₀ y t) =
      conformableWaveCoord k α ((c / β) * t ^ β + ξ₀) := by
  ext y
  simp only [travelingWaveCoord_apply, conformableWaveCoord_apply]
  ring

/-- The time-slice conformable derivative of `travelingWaveCoord` of order `β ≠ 0` at `t > 0`
equals the wave speed `c`. -/
theorem conformableDeriv_travelingWaveCoord_time (k c α β ξ₀ x : ℝ) {t : ℝ}
    (hβ : β ≠ 0) (ht : 0 < t) :
    conformableDeriv β (fun s ↦ travelingWaveCoord k c α β ξ₀ x s) t = c := by
  rw [travelingWaveCoord_eq_conformableWaveCoord_time]
  exact conformableDeriv_conformableWaveCoord c hβ _ ht

/-- The space-slice conformable derivative of `travelingWaveCoord` of order `α ≠ 0` at `x > 0`
equals the wave number `k`. -/
theorem conformableDeriv_travelingWaveCoord_space (k c α β ξ₀ t : ℝ) {x : ℝ}
    (hα : α ≠ 0) (hx : 0 < x) :
    conformableDeriv α (fun y ↦ travelingWaveCoord k c α β ξ₀ y t) x = k := by
  rw [travelingWaveCoord_eq_conformableWaveCoord_space]
  exact conformableDeriv_conformableWaveCoord k hα _ hx

/-- Conformable time derivative of a traveling-wave profile `U (travelingWaveCoord ...)` at
`t > 0`. -/
theorem conformableDeriv_comp_travelingWaveCoord_time (k c α β ξ₀ x : ℝ) {t : ℝ}
    (hβ : β ≠ 0) (ht : 0 < t) {U : ℝ → ℝ}
    (hU : DifferentiableAt ℝ U (travelingWaveCoord k c α β ξ₀ x t)) :
    conformableDeriv β (fun s ↦ U (travelingWaveCoord k c α β ξ₀ x s)) t =
      c * deriv U (travelingWaveCoord k c α β ξ₀ x t) := by
  have heq := travelingWaveCoord_eq_conformableWaveCoord_time k c α β ξ₀ x
  have hU' : DifferentiableAt ℝ U (conformableWaveCoord c β ((k / α) * x ^ α + ξ₀) t) := by
    rwa [← congrFun heq t]
  have hcomp :
      (fun s ↦ U (travelingWaveCoord k c α β ξ₀ x s)) =
        (fun s ↦ U (conformableWaveCoord c β ((k / α) * x ^ α + ξ₀) s)) := by
    ext s
    rw [congrFun heq s]
  rw [hcomp, conformableDeriv_comp_conformableWaveCoord hβ ht hU', ← congrFun heq t]

/-- Conformable space derivative of a traveling-wave profile `U (travelingWaveCoord ...)` at
`x > 0`. -/
theorem conformableDeriv_comp_travelingWaveCoord_space (k c α β ξ₀ t : ℝ) {x : ℝ}
    (hα : α ≠ 0) (hx : 0 < x) {U : ℝ → ℝ}
    (hU : DifferentiableAt ℝ U (travelingWaveCoord k c α β ξ₀ x t)) :
    conformableDeriv α (fun y ↦ U (travelingWaveCoord k c α β ξ₀ y t)) x =
      k * deriv U (travelingWaveCoord k c α β ξ₀ x t) := by
  have heq := travelingWaveCoord_eq_conformableWaveCoord_space k c α β ξ₀ t
  have hU' : DifferentiableAt ℝ U (conformableWaveCoord k α ((c / β) * t ^ β + ξ₀) x) := by
    rwa [← congrFun heq x]
  have hcomp :
      (fun y ↦ U (travelingWaveCoord k c α β ξ₀ y t)) =
        (fun y ↦ U (conformableWaveCoord k α ((c / β) * t ^ β + ξ₀) y)) := by
    ext y
    rw [congrFun heq y]
  rw [hcomp, conformableDeriv_comp_conformableWaveCoord hα hx hU', ← congrFun heq x]

/-- Arbitrary-order iterated conformable space derivative of a traveling-wave profile along
`travelingWaveCoord`: for every `n : ℕ`, `α > 0`, and `x > 0`, the `n`-th iterated spatial
conformable derivative pulls out a factor `k ^ n`. -/
theorem iteratedConformableDeriv_comp_travelingWaveCoord_space
    (n : ℕ) (k c α β ξ₀ t : ℝ) (U : ℝ → ℝ) {x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    iteratedConformableDeriv n α (fun y ↦ U (travelingWaveCoord k c α β ξ₀ y t)) x =
      k ^ n * iteratedDeriv n U (travelingWaveCoord k c α β ξ₀ x t) := by
  rw [FractionalCalculus.iteratedConformableDeriv_khalil_eq_iteratedDeriv_comp_inv hα n _ hx]
  set b₀ : ℝ := (c / β) * t ^ β + ξ₀
  have hpos : 0 < x ^ α / α := div_pos (Real.rpow_pos_of_pos hx α) hα
  have hev :
      ((fun y ↦ U (travelingWaveCoord k c α β ξ₀ y t)) ∘ fun u : ℝ ↦ (α * u) ^ α⁻¹)
        =ᶠ[nhds (x ^ α / α)] (fun u : ℝ ↦ U (k * u + b₀)) := by
    filter_upwards [Ioi_mem_nhds hpos] with u hu
    have hαu : 0 ≤ α * u := le_of_lt (mul_pos hα hu)
    have hpow : ((α * u) ^ α⁻¹) ^ α = α * u := by
      rw [← Real.rpow_mul hαu, inv_mul_cancel₀ hα.ne', Real.rpow_one]
    simp only [Function.comp_apply, travelingWaveCoord_apply, hpow]
    congr 1
    have hαne : α ≠ 0 := hα.ne'
    dsimp [b₀]
    field_simp [hαne]
    ring
  rw [hev.iteratedDeriv_eq n]
  have hfun : (fun u : ℝ ↦ U (k * u + b₀)) = ((fun z : ℝ ↦ U (z + b₀)) <| k * ·) := by rfl
  rw [hfun]
  have hmul := congrFun (TauCeti.iteratedDeriv_comp_mul_left n k (fun z : ℝ ↦ U (z + b₀)))
    (x ^ α / α)
  rw [hmul, smul_eq_mul]
  have hadd := congrFun (iteratedDeriv_comp_add_const (n := n) (f := U) (s := b₀))
    (k * (x ^ α / α))
  rw [hadd]
  have harg : k * (x ^ α / α) + b₀ = travelingWaveCoord k c α β ξ₀ x t := by
    simp only [travelingWaveCoord_apply, b₀]
    ring
  rw [harg]

private theorem neg_div_pow_three_pos {c k : ℝ} (hck : c * k ^ 3 < 0) :
    0 < -(c / k ^ 3) := by
  have hk3 : k ^ 3 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hck
    exact lt_irrefl 0 hck
  have hsq : 0 < (k ^ 3) ^ 2 := sq_pos_of_ne_zero hk3
  have heq : -(c / k ^ 3) = -(c * k ^ 3) / (k ^ 3) ^ 2 := by
    field_simp [hk3]
  rw [heq]
  exact div_pos (neg_pos.mpr hck) hsq

private theorem neg_div_mul_pow_three_pos {a c k : ℝ} (ha : 0 < a) (hck : c * k ^ 3 < 0) :
    0 < -(c / (a * k ^ 3)) := by
  have h2 := neg_div_pow_three_pos hck
  have heq : -(c / (a * k ^ 3)) = (-(c / k ^ 3)) / a := by
    ring
  rw [heq]
  exact div_pos h2 ha

private theorem ne_zero_of_mul_pow_three_neg {c k : ℝ} (hck : c * k ^ 3 < 0) : k ≠ 0 := by
  intro hk
  rw [hk] at hck
  norm_num at hck

/-- Positivity of `\lambda_2 = \sqrt{-c / k^3}` under the standing condition `c * k ^ 3 < 0`. -/
theorem lambda2_pos {c k : ℝ} (hck : c * k ^ 3 < 0) : 0 < lambda2 c k := by
  rw [lambda2_apply]
  exact Real.sqrt_pos.mpr (neg_div_pow_three_pos hck)

/-- Positivity of `\lambda_1 = \sqrt{-c / (a * k^3)}` under `0 < a` and `c * k ^ 3 < 0`. -/
theorem lambda1_pos {a c k : ℝ} (ha : 0 < a) (hck : c * k ^ 3 < 0) : 0 < lambda1 a c k := by
  rw [lambda1_apply]
  exact Real.sqrt_pos.mpr (neg_div_mul_pow_three_pos ha hck)

/-- Squaring identity `(\lambda_2)^2 = -(c / k^3)` under `c * k ^ 3 < 0`. -/
theorem lambda2_sq {c k : ℝ} (hck : c * k ^ 3 < 0) :
    (lambda2 c k) ^ 2 = -(c / k ^ 3) := by
  rw [lambda2_apply]
  exact Real.sq_sqrt (le_of_lt (neg_div_pow_three_pos hck))

/-- Squaring identity `(\lambda_1)^2 = -(c / (a * k^3))` under `0 < a` and `c * k ^ 3 < 0`. -/
theorem lambda1_sq {a c k : ℝ} (ha : 0 < a) (hck : c * k ^ 3 < 0) :
    (lambda1 a c k) ^ 2 = -(c / (a * k ^ 3)) := by
  rw [lambda1_apply]
  exact Real.sq_sqrt (le_of_lt (neg_div_mul_pow_three_pos ha hck))

/-- Exact equivalence between positivity of both wave parameters `\lambda_1, \lambda_2` and the
parameter regime `0 < a` and `c * k ^ 3 < 0`. -/
theorem lambda1_pos_and_lambda2_pos_iff (a c k : ℝ) :
    0 < lambda1 a c k ∧ 0 < lambda2 c k ↔ 0 < a ∧ c * k ^ 3 < 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [lambda1_apply, Real.sqrt_pos] at h1
    rw [lambda2_apply, Real.sqrt_pos] at h2
    have hk3 : k ^ 3 ≠ 0 := by
      intro h0
      rw [h0, div_zero, neg_zero] at h2
      exact lt_irrefl 0 h2
    have hck : c * k ^ 3 < 0 := by
      have hsq : 0 < (k ^ 3) ^ 2 := sq_pos_of_ne_zero hk3
      have hmul : 0 < -(c / k ^ 3) * (k ^ 3) ^ 2 := mul_pos h2 hsq
      have hsimp : -(c / k ^ 3) * (k ^ 3) ^ 2 = -(c * k ^ 3) := by
        field_simp [hk3]
      linarith
    have ha : 0 < a := by
      have hdiv : 0 < (-(c / k ^ 3)) / a := by
        have heq : (-(c / k ^ 3)) / a = -(c / (a * k ^ 3)) := by ring
        rwa [heq]
      by_contra hle
      push Not at hle
      rcases lt_or_eq_of_le hle with hlt | rfl
      · have hneg : (-(c / k ^ 3)) / a < 0 := div_neg_of_pos_of_neg h2 hlt
        linarith
      · rw [div_zero] at hdiv
        exact lt_irrefl 0 hdiv
    exact ⟨ha, hck⟩
  · rintro ⟨ha, hck⟩
    exact ⟨lambda1_pos ha hck, lambda2_pos hck⟩

/-- General traveling-wave PDE-to-ODE equivalence for arbitrary wave parameters `l1, l2` satisfying
`l1 ^ 2 = -(c / (a * k ^ 3))` and `l2 ^ 2 = -(c / k ^ 3)` with `a ≠ 0` and `k ≠ 0`. -/
theorem solvesCoupledConformableKdVAt_travelingWave_iff_of_sq
    {a b k c α β ξ₀ l1 l2 x t : ℝ} {U V : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (ha : a ≠ 0) (hk : k ≠ 0)
    (hl1 : l1 ^ 2 = -(c / (a * k ^ 3))) (hl2 : l2 ^ 2 = -(c / k ^ 3))
    (hx : 0 < x) (ht : 0 < t)
    (hU : DifferentiableAt ℝ U (travelingWaveCoord k c α β ξ₀ x t))
    (hV : DifferentiableAt ℝ V (travelingWaveCoord k c α β ξ₀ x t)) :
    SolvesCoupledConformableKdVAt a b α β
        (fun y s ↦ U (travelingWaveCoord k c α β ξ₀ y s))
        (fun y s ↦ V (travelingWaveCoord k c α β ξ₀ y s)) x t ↔
      SolvesReducedKdVODEAt a b k l1 l2 U V (travelingWaveCoord k c α β ξ₀ x t) := by
  rw [solvesCoupledConformableKdVAt_iff, solvesReducedKdVODEAt_iff]
  rw [conformableDeriv_comp_travelingWaveCoord_time k c α β ξ₀ x hβ.ne' ht hU,
    conformableDeriv_comp_travelingWaveCoord_space k c α β ξ₀ t hα.ne' hx hU,
    conformableDeriv_comp_travelingWaveCoord_space k c α β ξ₀ t hα.ne' hx hV,
    conformableDeriv_comp_travelingWaveCoord_time k c α β ξ₀ x hβ.ne' ht hV,
    iteratedConformableDeriv_comp_travelingWaveCoord_space 3 k c α β ξ₀ t U hα hx,
    iteratedConformableDeriv_comp_travelingWaveCoord_space 3 k c α β ξ₀ t V hα hx]
  set ξ := travelingWaveCoord k c α β ξ₀ x t
  have hk3 : k ^ 3 ≠ 0 := pow_ne_zero 3 hk
  have hak3 : a * k ^ 3 ≠ 0 := mul_ne_zero ha hk3
  have h1 :
      c * deriv U ξ + 6 * a * U ξ * (k * deriv U ξ)
          - 2 * b * V ξ * (k * deriv V ξ) + a * (k ^ 3 * iteratedDeriv 3 U ξ) =
        (a * k ^ 3) *
          (iteratedDeriv 3 U ξ - l1 ^ 2 * deriv U ξ
            + (6 / k ^ 2) * U ξ * deriv U ξ
            - (2 * b / (a * k ^ 2)) * V ξ * deriv V ξ) := by
    rw [hl1]
    field_simp [ha, hk]
    ring
  have h2 :
      c * deriv V ξ + 3 * U ξ * (k * deriv V ξ) + k ^ 3 * iteratedDeriv 3 V ξ =
        k ^ 3 *
          (iteratedDeriv 3 V ξ - l2 ^ 2 * deriv V ξ
            + (3 / k ^ 2) * U ξ * deriv V ξ) := by
    rw [hl2]
    field_simp [hk]
    ring
  rw [h1, h2]
  constructor
  · rintro ⟨heq1, heq2⟩
    exact ⟨(mul_eq_zero.mp heq1).resolve_left hak3, (mul_eq_zero.mp heq2).resolve_left hk3⟩
  · rintro ⟨heq1, heq2⟩
    exact ⟨by rw [heq1, mul_zero], by rw [heq2, mul_zero]⟩

/-- Traveling-wave PDE-to-ODE equivalence for the coupled conformable KdV system with canonical
positive wave parameters `lambda1 a c k` and `lambda2 c k` under `0 < a` and `c * k ^ 3 < 0`. -/
theorem solvesCoupledConformableKdVAt_travelingWave_iff
    {a b k c α β ξ₀ x t : ℝ} {U V : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (ha : 0 < a) (hck : c * k ^ 3 < 0)
    (hx : 0 < x) (ht : 0 < t)
    (hU : DifferentiableAt ℝ U (travelingWaveCoord k c α β ξ₀ x t))
    (hV : DifferentiableAt ℝ V (travelingWaveCoord k c α β ξ₀ x t)) :
    SolvesCoupledConformableKdVAt a b α β
        (fun y s ↦ U (travelingWaveCoord k c α β ξ₀ y s))
        (fun y s ↦ V (travelingWaveCoord k c α β ξ₀ y s)) x t ↔
      SolvesReducedKdVODEAt a b k (lambda1 a c k) (lambda2 c k) U V
        (travelingWaveCoord k c α β ξ₀ x t) :=
  solvesCoupledConformableKdVAt_travelingWave_iff_of_sq hα hβ ha.ne'
    (ne_zero_of_mul_pow_three_neg hck) (lambda1_sq ha hck) (lambda2_sq hck) hx ht hU hV

end

end Papers.arxiv_2011_01471
