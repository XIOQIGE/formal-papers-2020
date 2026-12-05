module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Snowball, Sheehan Olver, "Sparse
   spectral methods for partial differential equations on spherical caps", arXiv:2012.11493,
   https://arxiv.org/abs/2012.11493. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11493.SphericalCapOP

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Three-Dimensional Recurrences and Banded-Block-Banded Jacobi Matrices

Formalizes Section 2.2 (`\label{subsection:jacobimats}`) of Snowball & Olver (`arXiv:2012.11493`):
Lemma 1 (`\label{lemma:Yrecurrence}`), repaired Lemma 2 (`\label{lemma:Qrecurrence}`), and the
banded-block-banded Jacobi matrices $J_x^{(a)}, J_y^{(a)}, J_z^{(a)}$
(`\label{eqn:jacobimatricesdefinitionalt}`).

Main declarations: `flipParity`, `etaCoeff`, Lemma 1 integrals (`integral_Y0_mul_circHarmAngle_*`,
`integral_circHarmAngle_*_mul_*`), Lemma 2 coefficients and recurrences (`jacAlpha1`–`jacAlpha6`,
`jacBeta1`–`jacBeta6`, `jacGamma1`–`jacGamma3`, `{x,y,z}_mul_capFunQ`), and Jacobi blocks
(`capVecQ`, `jacAx`–`jacCz`, `jacMat{X,Y,Z}`, `isBandedBlockBanded_jacMat{X,Y,Z}`,
`jacMat{X,Y,Z}_mulVec_capVecQ`).

Errata: in Lemma 2 (`spherical-caps.tex:220-230`), odd-indexed $\alpha_{n,k,j}^{(a)}$ and
$\beta_{n,k,i,j}^{(a)}$ ($j \in \{1, 3, 5\}$) omit $\omega_R^{(a, 2k)} / \omega_R^{(a, 2(k - 1))}$;
`jacAlphaDown` includes this exact factor.
-/

@[expose] public section

open Finset MeasureTheory MvPolynomial Polynomial Set
open scoped Polynomial Real Matrix

namespace Papers.arxiv_2012_11493

/-! ### Parity flip, coordinate signs, and `η_k` -/

/-- Parity involution $i \mapsto |i - 1|$ on `Fin 2`. -/
def flipParity (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0
@[simp, grind =] theorem flipParity_zero : flipParity 0 = 1 := rfl
@[simp, grind =] theorem flipParity_one : flipParity 1 = 0 := rfl
@[simp, grind =] theorem flipParity_flipParity (i : Fin 2) : flipParity (flipParity i) = i := by
  fin_cases i <;> rfl
theorem flipParity_ne_self (i : Fin 2) : flipParity i ≠ i := by fin_cases i <;> decide
private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
private lemma circHarmHomog_zero_zero : circHarmHomog 0 0 = MvPolynomial.C Y0 := rfl
private lemma circHarmHomog_zero_one : circHarmHomog 0 1 = 0 := rfl
/-- Mode-lowering sign for coordinate `c` (`0` for $x$, `1` for $y$) and parity `i`. -/
def coordSignDown (c i : Fin 2) : ℝ := if c = 0 then 1 else (-1 : ℝ) ^ (i.1 + 1)
/-- Mode-raising sign for coordinate `c` (`0` for $x$, `1` for $y$) and parity `i`. -/
def coordSignUp (c i : Fin 2) : ℝ := if c = 0 then 1 else (-1 : ℝ) ^ i.1
/-- Target parity after multiplication by coordinate `c` (`0` for $x$, `1` for $y$). -/
def coordTargetParity (c i : Fin 2) : Fin 2 := if c = 0 then i else flipParity i
/-- Mode-coupling factor $\eta_k$ from Lemma 2: $0$ ($k < 0$), $Y_0$ ($k = 0$), $1/2$ ($k > 0$). -/
noncomputable def etaCoeff (k : ℤ) : ℝ := if k < 0 then 0 else if k = 0 then Y0 else 1 / 2
theorem etaCoeff_def (k : ℤ) :
    etaCoeff k = if k < 0 then 0 else if k = 0 then Y0 else 1 / 2 := rfl
theorem etaCoeff_of_neg {k : ℤ} (hk : k < 0) : etaCoeff k = 0 := by simp [etaCoeff_def, hk]
@[simp, grind =] theorem etaCoeff_zero : etaCoeff 0 = Y0 := by simp [etaCoeff_def]
theorem etaCoeff_of_pos {k : ℤ} (hk : 0 < k) : etaCoeff k = 1 / 2 := by
  simp [etaCoeff_def, show ¬ k < 0 by omega, show k ≠ 0 by omega]
theorem etaCoeff_nat_pos (k : ℕ) : 0 < etaCoeff (k : ℤ) := by
  cases k with | zero => simpa using Y0_pos | succ _ => rw [etaCoeff_of_pos (by omega)]; norm_num
theorem etaCoeff_nat_ne_zero (k : ℕ) : etaCoeff (k : ℤ) ≠ 0 := (etaCoeff_nat_pos k).ne'

/-! ### Lemma 1: Circular-harmonic multiplication integrals (`\label{lemma:Yrecurrence}`) -/

private lemma intervalIntegrable_circHarmAngle_mul (k j : ℕ) (i h : Fin 2) :
    IntervalIntegrable (fun θ ↦ circHarmAngle k i θ * circHarmAngle j h θ) volume 0 (2 * π) := by
  have hc : ∀ m l, Continuous (circHarmAngle m l) := fun m l ↦ by
    cases m with
    | zero => fin_cases l <;> exact continuous_const
    | succ _ =>
      rcases fin2_cases l with rfl | rfl
      · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
      · exact Real.continuous_sin.comp (continuous_const.mul continuous_id)
  exact ((hc k i).mul (hc j h)).intervalIntegrable 0 (2 * π)
private lemma eta_mul_circHarmAngle (m : ℕ) (l : Fin 2) (θ : ℝ) :
    etaCoeff (m : ℤ) * circHarmAngle m l θ =
      (1 / 2 : ℝ) * (if l = 0 then Real.cos ((m : ℝ) * θ) else Real.sin ((m : ℝ) * θ)) := by
  have hsq : Y0 * Y0 = 1 / 2 := by rw [← sq, Y0_sq]
  cases m with
  | zero => rcases fin2_cases l with rfl | rfl <;>
      simp [circHarmAngle_zero_zero, circHarmAngle_zero_one, hsq]
  | succ _ => rw [etaCoeff_of_pos (by omega)]; rcases fin2_cases l with rfl | rfl <;>
      simp [circHarmAngle_succ_zero, circHarmAngle_succ_one]
private lemma circHarmAngle_mul_trig_eq {k : ℕ} {i : Fin 2} (hi : k = 0 → i = 0)
    (c : Fin 2) (θ : ℝ) :
    circHarmAngle k i θ * (if c = 0 then Real.cos θ else Real.sin θ) =
      (if 1 ≤ k then coordSignDown c i * etaCoeff ((k : ℤ) - 1) *
        circHarmAngle (k - 1) (coordTargetParity c i) θ else 0) +
      coordSignUp c i * etaCoeff (k : ℤ) * circHarmAngle (k + 1) (coordTargetParity c i) θ := by
  match k with
  | 0 => obtain rfl := hi rfl; rcases fin2_cases c with rfl | rfl <;>
      simp [circHarmAngle_zero_zero, circHarmAngle_succ_zero, circHarmAngle_succ_one,
        coordSignUp, coordTargetParity]
  | m + 1 =>
    have hadd : ((m + 1 : ℕ) : ℝ) * θ + θ = ((m + 2 : ℕ) : ℝ) * θ := by push_cast; ring
    have hsub : ((m + 1 : ℕ) : ℝ) * θ - θ = (m : ℝ) * θ := by push_cast; ring
    simp only [Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte, Nat.add_sub_cancel,
      show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, mul_assoc, eta_mul_circHarmAngle,
      etaCoeff_of_pos (show (0 : ℤ) < ((m + 1 : ℕ) : ℤ) by omega)]
    rcases fin2_cases c with rfl | rfl <;> rcases fin2_cases i with rfl | rfl <;>
      simp only [coordSignDown, coordSignUp, coordTargetParity, flipParity_zero, flipParity_one,
        circHarmAngle_succ_zero, circHarmAngle_succ_one, Fin.val_zero, Fin.val_one,
        show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    · linarith [hadd ▸ hsub ▸ Real.two_mul_cos_mul_cos (((m + 1 : ℕ) : ℝ) * θ) θ]
    · linarith [hadd ▸ hsub ▸ Real.two_mul_sin_mul_cos (((m + 1 : ℕ) : ℝ) * θ) θ]
    · have ht := Real.two_mul_sin_mul_cos θ (((m + 1 : ℕ) : ℝ) * θ)
      rw [show θ + ((m + 1 : ℕ) : ℝ) * θ = ((m + 2 : ℕ) : ℝ) * θ by linarith,
        show θ - ((m + 1 : ℕ) : ℝ) * θ = -((m : ℝ) * θ) by linarith, Real.sin_neg] at ht
      linarith
    · linarith [hadd ▸ hsub ▸ Real.two_mul_sin_mul_sin (((m + 1 : ℕ) : ℝ) * θ) θ]
private lemma integral_circHarmAngle_mul_general {k j : ℕ} {i h : Fin 2} (hh : j = 0 → h = 0) :
    ∫ θ in (0 : ℝ)..(2 * π), circHarmAngle k i θ * circHarmAngle j h θ =
      if k = j ∧ i = h then π else 0 := by
  by_cases hvalid : k = 0 → i = 0
  · exact integral_circHarmAngle_mul hvalid hh
  · push Not at hvalid; obtain ⟨rfl, hi1⟩ := hvalid
    obtain rfl : i = 1 := (fin2_cases i).resolve_left hi1
    simp [circHarmAngle_zero_one, show ¬ (0 = j ∧ (1 : Fin 2) = h) from
      fun ⟨h0, h1⟩ ↦ absurd (h1.trans (hh h0.symm)) (by decide)]
private lemma integral_circHarmAngle_mul_trig_unified {k j : ℕ} {i h : Fin 2}
    (hi : k = 0 → i = 0) (hh : j = 0 → h = 0) (c : Fin 2) :
    ∫ θ in (0 : ℝ)..(2 * π),
        circHarmAngle k i θ * circHarmAngle j h θ * (if c = 0 then Real.cos θ else Real.sin θ) =
      if coordTargetParity c i = h then
        π * ((if 1 ≤ k ∧ j = k - 1 then coordSignDown c i * etaCoeff ((k : ℤ) - 1) else 0) +
          (if j = k + 1 then coordSignUp c i * etaCoeff (k : ℤ) else 0)) else 0 := by
  have hfun : (fun θ : ℝ ↦
      circHarmAngle k i θ * circHarmAngle j h θ * (if c = 0 then Real.cos θ else Real.sin θ)) =
      fun θ ↦ (if 1 ≤ k then coordSignDown c i * etaCoeff ((k : ℤ) - 1) else 0) *
          (circHarmAngle (k - 1) (coordTargetParity c i) θ * circHarmAngle j h θ) +
        (coordSignUp c i * etaCoeff (k : ℤ)) *
          (circHarmAngle (k + 1) (coordTargetParity c i) θ * circHarmAngle j h θ) := by
    ext θ; rw [mul_right_comm, circHarmAngle_mul_trig_eq hi c θ]; split_ifs <;> ring
  rw [hfun, intervalIntegral.integral_add
      ((intervalIntegrable_circHarmAngle_mul (k - 1) j _ h).const_mul _)
      ((intervalIntegrable_circHarmAngle_mul (k + 1) j _ h).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_circHarmAngle_mul_general hh, integral_circHarmAngle_mul_general hh]
  by_cases hp : coordTargetParity c i = h <;> by_cases hk : 1 ≤ k <;>
    by_cases h1 : k - 1 = j <;> by_cases h2 : k + 1 = j <;>
    simp only [hp, hk, h1, h2, show j = k - 1 ↔ k - 1 = j from eq_comm,
      show j = k + 1 ↔ k + 1 = j from eq_comm, and_self, and_true, and_false,
      ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add] <;> ring

/-- Unified cosine-multiplication integral for all valid `(k, i)` and `(j, h)`. -/
theorem integral_circHarmAngle_mul_cos_unified {k j : ℕ} {i h : Fin 2}
    (hi : k = 0 → i = 0) (hh : j = 0 → h = 0) :
    ∫ θ in (0 : ℝ)..(2 * π), circHarmAngle k i θ * circHarmAngle j h θ * Real.cos θ =
      if i = h then π * ((if 1 ≤ k ∧ j = k - 1 then etaCoeff ((k : ℤ) - 1) else 0) +
        (if j = k + 1 then etaCoeff (k : ℤ) else 0)) else 0 := by
  simpa [coordTargetParity, coordSignDown, coordSignUp] using
    integral_circHarmAngle_mul_trig_unified hi hh 0
/-- Unified sine-multiplication integral for all valid `(k, i)` and `(j, h)`. -/
theorem integral_circHarmAngle_mul_sin_unified {k j : ℕ} {i h : Fin 2}
    (hi : k = 0 → i = 0) (hh : j = 0 → h = 0) :
    ∫ θ in (0 : ℝ)..(2 * π), circHarmAngle k i θ * circHarmAngle j h θ * Real.sin θ =
      if flipParity i = h then
        π * ((if 1 ≤ k ∧ j = k - 1 then (-1 : ℝ) ^ (i.1 + 1) * etaCoeff ((k : ℤ) - 1) else 0) +
          (if j = k + 1 then (-1 : ℝ) ^ i.1 * etaCoeff (k : ℤ) else 0)) else 0 := by
  simpa [coordTargetParity, coordSignDown, coordSignUp] using
    integral_circHarmAngle_mul_trig_unified hi hh 1
/-- Lemma 1, item 1 (`\label{lemma:Yrecurrence}`). -/
theorem integral_Y0_mul_circHarmAngle_cos {j : ℕ} {h : Fin 2} (hh : j = 0 → h = 0) :
    ∫ θ in (0 : ℝ)..(2 * π), Y0 * circHarmAngle j h θ * Real.cos θ =
      if j = 1 ∧ h = 0 then Y0 * π else 0 := by
  have hu := integral_circHarmAngle_mul_cos_unified (k := 0) (i := 0) (fun _ ↦ rfl) hh
  simp only [circHarmAngle_zero_zero, show ¬ (1 : ℕ) ≤ 0 by decide, false_and, ↓reduceIte,
    zero_add, Nat.cast_zero, etaCoeff_zero, eq_comm (a := (0 : Fin 2))] at hu
  rw [hu]; by_cases hj : j = 1 <;> by_cases hh0 : h = 0 <;> simp [hj, hh0, mul_comm]
/-- Lemma 1, item 2 (`\label{lemma:Yrecurrence}`). -/
theorem integral_Y0_mul_circHarmAngle_sin {j : ℕ} {h : Fin 2} (hh : j = 0 → h = 0) :
    ∫ θ in (0 : ℝ)..(2 * π), Y0 * circHarmAngle j h θ * Real.sin θ =
      if j = 1 ∧ h = 1 then Y0 * π else 0 := by
  have hu := integral_circHarmAngle_mul_sin_unified (k := 0) (i := 0) (fun _ ↦ rfl) hh
  simp only [circHarmAngle_zero_zero, flipParity_zero, show ¬ (1 : ℕ) ≤ 0 by decide, false_and,
    ↓reduceIte, zero_add, Fin.val_zero, pow_zero, one_mul, Nat.cast_zero, etaCoeff_zero,
    eq_comm (a := (1 : Fin 2))] at hu
  rw [hu]; by_cases hj : j = 1 <;> by_cases hh1 : h = 1 <;> simp [hj, hh1, mul_comm]
/-- Lemma 1, item 3 (`\label{lemma:Yrecurrence}`). -/
theorem integral_circHarmAngle_one_mul_cos {j : ℕ} {i h : Fin 2} (hh : j = 0 → h = 0) :
    ∫ θ in (0 : ℝ)..(2 * π), circHarmAngle 1 i θ * circHarmAngle j h θ * Real.cos θ =
      if i = h then π * ((if j = 0 then Y0 else 0) + (if j = 2 then 1 / 2 else 0)) else 0 := by
  rw [integral_circHarmAngle_mul_cos_unified (fun h0 ↦ absurd h0 (by decide)) hh]
  simp only [le_refl, true_and, Nat.sub_self, Nat.cast_one, sub_self, etaCoeff_zero,
    etaCoeff_of_pos (k := 1) (by omega)]
/-- Lemma 1, item 4 (`\label{lemma:Yrecurrence}`). -/
theorem integral_circHarmAngle_one_mul_sin {j : ℕ} {i h : Fin 2} (hh : j = 0 → h = 0) :
    ∫ θ in (0 : ℝ)..(2 * π), circHarmAngle 1 i θ * circHarmAngle j h θ * Real.sin θ =
      if flipParity i = h then π * ((-1 : ℝ) ^ (i.1 + 1) * (if j = 0 then Y0 else 0) +
        (-1 : ℝ) ^ i.1 * (if j = 2 then (1 / 2 : ℝ) else 0)) else 0 := by
  rw [integral_circHarmAngle_mul_sin_unified (fun h0 ↦ absurd h0 (by decide)) hh]
  simp only [le_refl, true_and, Nat.sub_self, Nat.cast_one, sub_self, etaCoeff_zero,
    etaCoeff_of_pos (k := 1) (by omega)]; split_ifs <;> ring
/-- Lemma 1, item 5 (`\label{lemma:Yrecurrence}`). -/
theorem integral_circHarmAngle_mul_cos {k j : ℕ} {i h : Fin 2} (hk : 2 ≤ k) (hh : j = 0 → h = 0) :
    ∫ θ in (0 : ℝ)..(2 * π), circHarmAngle k i θ * circHarmAngle j h θ * Real.cos θ =
      if i = h then (1 / 2 : ℝ) * π * ((if j = k - 1 then 1 else 0) + (if j = k + 1 then 1 else 0))
      else 0 := by
  rw [integral_circHarmAngle_mul_cos_unified (fun h0 ↦ by omega) hh,
    etaCoeff_of_pos (by omega), etaCoeff_of_pos (by omega)]
  simp only [show 1 ≤ k by omega, true_and]; split_ifs <;> ring
/-- Lemma 1, item 6 (`\label{lemma:Yrecurrence}`). -/
theorem integral_circHarmAngle_mul_sin {k j : ℕ} {i h : Fin 2} (hk : 2 ≤ k) (hh : j = 0 → h = 0) :
    ∫ θ in (0 : ℝ)..(2 * π), circHarmAngle k i θ * circHarmAngle j h θ * Real.sin θ =
      if flipParity i = h then (1 / 2 : ℝ) * π * ((-1 : ℝ) ^ (i.1 + 1) *
        (if j = k - 1 then 1 else 0) + (-1 : ℝ) ^ i.1 * (if j = k + 1 then 1 else 0)) else 0 := by
  rw [integral_circHarmAngle_mul_sin_unified (fun h0 ↦ by omega) hh,
    etaCoeff_of_pos (by omega), etaCoeff_of_pos (by omega)]
  simp only [show 1 ≤ k by omega, true_and]; split_ifs <;> ring
/-! ### Lemma 2: Repaired recurrence coefficients (`\label{lemma:Qrecurrence}`) -/

/-- Repaired mode-lowering coefficient coupling $(n, k)$ to $(m, k - 1)$
(including $\omega_R^{(a, 2k)} / \omega_R^{(a, 2(k - 1))}$). -/
noncomputable def jacAlphaDown (α a : ℝ) (n k m : ℕ) : ℝ :=
  if 1 ≤ k ∧ k - 1 ≤ m then
    etaCoeff ((k : ℤ) - 1) * (omegaR α a ((2 * k : ℕ) : ℝ) / omegaR α a ((2 * (k - 1) : ℕ) : ℝ)) *
      innerR α a ((2 * k : ℕ) : ℝ) (polyR α a ((2 * k : ℕ) : ℝ) (n - k))
        (polyR α a ((2 * (k - 1) : ℕ) : ℝ) (m - (k - 1))) else 0
/-- Mode-raising coefficient coupling $(n, k)$ to $(m, k + 1)$. -/
noncomputable def jacAlphaUp (α a : ℝ) (n k m : ℕ) : ℝ :=
  if k + 1 ≤ m then etaCoeff (k : ℤ) * innerR α a ((2 * (k + 1) : ℕ) : ℝ)
      (polyR α a ((2 * k : ℕ) : ℝ) (n - k)) (polyR α a ((2 * (k + 1) : ℕ) : ℝ) (m - (k + 1)))
  else 0
section
variable {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
include hα0 hα1 ha
theorem jacAlphaDown_eq_integral {n k m : ℕ} (hk : 1 ≤ k) (hm : k - 1 ≤ m) :
    jacAlphaDown α a n k m =
      (etaCoeff ((k : ℤ) - 1) / omegaR α a ((2 * (k - 1) : ℕ) : ℝ)) *
        ∫ z in α..1, (polyR α a ((2 * k : ℕ) : ℝ) (n - k)).eval z *
          (polyR α a ((2 * (k - 1) : ℕ) : ℝ) (m - (k - 1))).eval z *
          weightR α a ((2 * k : ℕ) : ℝ) z := by
  have hω := omegaR_ne_zero hα0 hα1 ha (Nat.cast_nonneg (2 * k))
  have hω' := omegaR_ne_zero hα0 hα1 ha (Nat.cast_nonneg (2 * (k - 1)))
  simp only [jacAlphaDown, hk, hm, and_self, ↓reduceIte, innerR_def]; field_simp [hω, hω']
theorem jacAlphaDown_eq_zero_of_lt {n k m : ℕ} (hkn : k ≤ n) (hmn : m + 1 < n) :
    jacAlphaDown α a n k m = 0 := by
  by_cases hcond : 1 ≤ k ∧ k - 1 ≤ m
  · simp only [jacAlphaDown, hcond.1, hcond.2, and_self, ↓reduceIte]
    have hdeg : (polyR α a ((2 * (k - 1) : ℕ) : ℝ) (m - (k - 1))).natDegree < n - k := by
      rw [natDegree_polyR hα0 hα1 ha (Nat.cast_nonneg _)]; omega
    rw [innerR_comm,
      innerR_eq_zero_of_natDegree_lt hα0 hα1 ha (Nat.cast_nonneg _) (Or.inr hdeg), mul_zero]
  · simp only [jacAlphaDown, hcond, ↓reduceIte]
theorem jacAlphaUp_eq_zero_of_lt {n k m : ℕ} (hkn : k ≤ n) (hmn : m + 1 < n) :
    jacAlphaUp α a n k m = 0 := by
  by_cases hm : k + 1 ≤ m
  · simp only [jacAlphaUp, hm, ↓reduceIte, innerR_def]
    let q : ℝ[X] := polyR α a ((2 * (k + 1) : ℕ) : ℝ) (m - (k + 1)) * (1 - Polynomial.X ^ 2)
    have hqdeg : q = 0 ∨ q.natDegree < n - k := Or.inr <| by
      have h1 : (1 - (Polynomial.X : ℝ[X]) ^ 2).natDegree ≤ 2 := by compute_degree!
      have h2 := natDegree_polyR hα0 hα1 ha (Nat.cast_nonneg (2 * (k + 1))) (m - (k + 1))
      have hle : q.natDegree ≤ _ := Polynomial.natDegree_mul_le; omega
    have hcongr : EqOn (fun z : ℝ ↦ (polyR α a ((2 * k : ℕ) : ℝ) (n - k)).eval z *
          (polyR α a ((2 * (k + 1) : ℕ) : ℝ) (m - (k + 1))).eval z *
          weightR α a ((2 * (k + 1) : ℕ) : ℝ) z)
        (fun z : ℝ ↦ q.eval z * (polyR α a ((2 * k : ℕ) : ℝ) (n - k)).eval z *
          weightR α a ((2 * k : ℕ) : ℝ) z) (uIcc α 1) := fun z hz ↦ by
      rw [Set.uIcc_of_le hα1.le] at hz
      have hw : weightR α a ((2 * (k + 1) : ℕ) : ℝ) z =
          (1 - z ^ 2) * weightR α a ((2 * k : ℕ) : ℝ) z := by
        rw [weightR_eq_pow_nat_even (k + 1) (hα0.trans hz.1) hz.2,
          weightR_eq_pow_nat_even k (hα0.trans hz.1) hz.2, pow_succ]; ring
      simp only [q, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_pow, Polynomial.eval_X, hw]; ring
    rw [intervalIntegral.integral_congr hcongr,
      integral_eval_mul_polyR_eq_zero_of_natDegree_lt hα0 hα1 ha (Nat.cast_nonneg _) hqdeg,
      mul_zero, mul_zero]
  · simp only [jacAlphaUp, hm, ↓reduceIte]
end
/-- Repaired $\alpha_{n,k,1}^{(a)}$. -/
noncomputable def jacAlpha1 (α a : ℝ) (n k : ℕ) : ℝ := jacAlphaDown α a n k (n - 1)
/-- Coefficient $\alpha_{n,k,2}^{(a)}$. -/
noncomputable def jacAlpha2 (α a : ℝ) (n k : ℕ) : ℝ := jacAlphaUp α a n k (n - 1)
/-- Repaired $\alpha_{n,k,3}^{(a)}$. -/
noncomputable def jacAlpha3 (α a : ℝ) (n k : ℕ) : ℝ := jacAlphaDown α a n k n
/-- Coefficient $\alpha_{n,k,4}^{(a)}$. -/
noncomputable def jacAlpha4 (α a : ℝ) (n k : ℕ) : ℝ := jacAlphaUp α a n k n
/-- Repaired $\alpha_{n,k,5}^{(a)}$. -/
noncomputable def jacAlpha5 (α a : ℝ) (n k : ℕ) : ℝ := jacAlphaDown α a n k (n + 1)
/-- Coefficient $\alpha_{n,k,6}^{(a)}$. -/
noncomputable def jacAlpha6 (α a : ℝ) (n k : ℕ) : ℝ := jacAlphaUp α a n k (n + 1)
/-- Repaired $\beta_{n,k,i,1}^{(a)}$. -/
noncomputable def jacBeta1 (α a : ℝ) (n k : ℕ) (i : Fin 2) : ℝ :=
  if i = 0 then -jacAlpha1 α a n k else jacAlpha1 α a n k
/-- Coefficient $\beta_{n,k,i,2}^{(a)}$. -/
noncomputable def jacBeta2 (α a : ℝ) (n k : ℕ) (i : Fin 2) : ℝ :=
  if i = 1 then -jacAlpha2 α a n k else jacAlpha2 α a n k
/-- Repaired $\beta_{n,k,i,3}^{(a)}$. -/
noncomputable def jacBeta3 (α a : ℝ) (n k : ℕ) (i : Fin 2) : ℝ :=
  if i = 0 then -jacAlpha3 α a n k else jacAlpha3 α a n k
/-- Coefficient $\beta_{n,k,i,4}^{(a)}$. -/
noncomputable def jacBeta4 (α a : ℝ) (n k : ℕ) (i : Fin 2) : ℝ :=
  if i = 1 then -jacAlpha4 α a n k else jacAlpha4 α a n k
/-- Repaired $\beta_{n,k,i,5}^{(a)}$. -/
noncomputable def jacBeta5 (α a : ℝ) (n k : ℕ) (i : Fin 2) : ℝ :=
  if i = 0 then -jacAlpha5 α a n k else jacAlpha5 α a n k
/-- Coefficient $\beta_{n,k,i,6}^{(a)}$. -/
noncomputable def jacBeta6 (α a : ℝ) (n k : ℕ) (i : Fin 2) : ℝ :=
  if i = 1 then -jacAlpha6 α a n k else jacAlpha6 α a n k
/-- Coefficient $\gamma_{n,k,1}^{(a)} = \beta_{n-k-1}^{(a,2k)}$ (zero if $k = n$). -/
noncomputable def jacGamma1 (α a : ℝ) (n k : ℕ) : ℝ :=
  if k < n then recBetaR α a ((2 * k : ℕ) : ℝ) (n - k - 1) else 0
/-- Coefficient $\gamma_{n,k,2}^{(a)} = \alpha_{n-k}^{(a,2k)}$. -/
noncomputable def jacGamma2 (α a : ℝ) (n k : ℕ) : ℝ := recAlphaR α a ((2 * k : ℕ) : ℝ) (n - k)
/-- Coefficient $\gamma_{n,k,3}^{(a)} = \beta_{n-k}^{(a,2k)}$. -/
noncomputable def jacGamma3 (α a : ℝ) (n k : ℕ) : ℝ := recBetaR α a ((2 * k : ℕ) : ℝ) (n - k)
section
variable {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
include hα0 hα1 ha
theorem jacGamma3_pos (n k : ℕ) : 0 < jacGamma3 α a n k :=
  recBetaR_pos hα0 hα1 ha (Nat.cast_nonneg _) (n - k)
theorem jacGamma3_ne_zero (n k : ℕ) : jacGamma3 α a n k ≠ 0 := (jacGamma3_pos hα0 hα1 ha n k).ne'
/-- On the diagonal $k = n$, $\alpha_{n, n, 6}^{(a)} = \eta_n > 0$. -/
theorem jacAlpha6_diag (n : ℕ) : jacAlpha6 α a n n = etaCoeff (n : ℤ) := by
  rw [jacAlpha6, jacAlphaUp, ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim, Nat.sub_self,
    Nat.sub_self, polyR_zero hα0 hα1 ha (Nat.cast_nonneg _),
    polyR_zero hα0 hα1 ha (Nat.cast_nonneg _), innerR_one_one hα0 hα1 ha (Nat.cast_nonneg _),
    mul_one]
theorem jacAlpha6_diag_pos (n : ℕ) : 0 < jacAlpha6 α a n n := by
  rw [jacAlpha6_diag hα0 hα1 ha n]; exact etaCoeff_nat_pos n
theorem jacAlpha6_diag_ne_zero (n : ℕ) : jacAlpha6 α a n n ≠ 0 :=
  (jacAlpha6_diag_pos hα0 hα1 ha n).ne'
theorem jacBeta6_diag_one (n : ℕ) : jacBeta6 α a n n 1 = -etaCoeff (n : ℤ) := by
  simp [jacBeta6, jacAlpha6_diag hα0 hα1 ha n]
theorem jacBeta6_diag_one_ne_zero (n : ℕ) : jacBeta6 α a n n 1 ≠ 0 := by
  rw [jacBeta6_diag_one hα0 hα1 ha n]; exact neg_ne_zero.mpr (etaCoeff_nat_ne_zero n)
theorem jacBeta6_zero_zero : jacBeta6 α a 0 0 0 = Y0 := by
  simp [jacBeta6, jacAlpha6_diag hα0 hα1 ha 0]
theorem jacBeta6_zero_zero_ne_zero : jacBeta6 α a 0 0 0 ≠ 0 := by
  rw [jacBeta6_zero_zero hα0 hα1 ha]; exact Y0_pos.ne'
/-! ### Lemma 2: Exact multiplication recurrences on $\mathbb{S}^2$ -/
/-- Lemma 2, $z$-multiplication recurrence (`\label{lemma:Qrecurrence}`). -/
theorem z_mul_capFunQ {n k : ℕ} (hk : k ≤ n) (i : Fin 2)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    u.1 2 * capFunQ α a n k i u.1 =
      jacGamma1 α a n k * capFunQ α a (n - 1) k i u.1 +
      jacGamma2 α a n k * capFunQ α a n k i u.1 +
      jacGamma3 α a n k * capFunQ α a (n + 1) k i u.1 := by
  simp only [capFunQ_def, capPolyQ_def, eval_capPolyOfR, show n + 1 - k = n - k + 1 by omega]
  have h1d : u.1 2 * (polyR α a ((2 * k : ℕ) : ℝ) (n - k)).eval (u.1 2) =
      jacGamma1 α a n k * (polyR α a ((2 * k : ℕ) : ℝ) (n - 1 - k)).eval (u.1 2) +
      jacGamma2 α a n k * (polyR α a ((2 * k : ℕ) : ℝ) (n - k)).eval (u.1 2) +
      jacGamma3 α a n k * (polyR α a ((2 * k : ℕ) : ℝ) (n - k + 1)).eval (u.1 2) := by
    have hrec := x_mul_eval_polyR (b := ((2 * k : ℕ) : ℝ)) hα0 hα1 ha (Nat.cast_nonneg _)
      (n - k) (u.1 2)
    by_cases hkn : k < n
    · simp only [jacGamma1, jacGamma2, jacGamma3, hkn, ↓reduceIte,
        show n - 1 - k = n - k - 1 by omega]
      simp only [show n - k ≠ 0 by omega, ↓reduceIte] at hrec; linarith
    · obtain rfl : k = n := by omega
      simp only [jacGamma1, jacGamma2, jacGamma3, lt_irrefl, ↓reduceIte, Nat.sub_self, zero_mul,
        zero_add]; simp only [Nat.sub_self, ↓reduceIte, add_zero] at hrec; linarith
  linear_combination h1d * MvPolynomial.eval ![u.1 0, u.1 1] (circHarmHomog k i)
private lemma capInner_coord_mul_div {n k m j : ℕ} {i h : Fin 2} (hj : j ≤ m)
    (hi : k = 0 → i = 0) (hh : j = 0 → h = 0) (c : Fin 2) :
    capInner α a (fun v ↦ v (Fin.castLE (by decide : 2 ≤ 3) c) * capFunQ α a n k i v)
        (capFunQ α a m j h) / (π * omegaR α a ((2 * j : ℕ) : ℝ)) =
      if coordTargetParity c i = h then
        (if 1 ≤ k ∧ j = k - 1 then coordSignDown c i * jacAlphaDown α a n k m else 0) +
        (if j = k + 1 then coordSignUp c i * jacAlphaUp α a n k m else 0) else 0 := by
  let ic : Fin 3 := Fin.castLE (by decide : 2 ≤ 3) c
  have hpi := Real.pi_ne_zero; have hω := omegaR_ne_zero hα0 hα1 ha (Nat.cast_nonneg (2 * j))
  rw [capInner_eq_iterated_z_theta hα0 hα1 ha
    (f := fun v : EuclideanSpace ℝ (Fin 3) ↦ v ic * capFunQ α a n k i v)
    ((EuclideanSpace.proj ic).continuous.mul (continuous_capFunQ α a n k i))
    (continuous_capFunQ α a m j h)]
  have hstep : ∀ z : ℝ,
      (∫ θ in (0 : ℝ)..(2 * π), capParamZ z θ ic * capFunQ α a n k i (capParamZ z θ) *
          capFunQ α a m j h (capParamZ z θ)) * weightR α a 0 z =
      ((polyR α a ((2 * k : ℕ) : ℝ) (n - k)).eval z *
        (polyR α a ((2 * j : ℕ) : ℝ) (m - j)).eval z * weightR α a ((k + j + 1 : ℕ) : ℝ) z) *
      (∫ θ in (0 : ℝ)..(2 * π), circHarmAngle k i θ * circHarmAngle j h θ *
          if c = 0 then Real.cos θ else Real.sin θ) := fun z ↦ by
    have hfun : (fun θ ↦ capParamZ z θ ic * capFunQ α a n k i (capParamZ z θ) *
          capFunQ α a m j h (capParamZ z θ)) =
        fun θ ↦ ((polyR α a ((2 * k : ℕ) : ℝ) (n - k)).eval z *
          (polyR α a ((2 * j : ℕ) : ℝ) (m - j)).eval z * rho z ^ (k + j + 1)) *
          (circHarmAngle k i θ * circHarmAngle j h θ *
            if c = 0 then Real.cos θ else Real.sin θ) := by
      ext θ; have ht : capParamZ z θ ic = rho z * (if c = 0 then Real.cos θ else Real.sin θ) := by
        rcases fin2_cases c with rfl | rfl <;> simp [ic, capParamZ_zero, capParamZ_one]
      rw [ht, capFunQ_capParamZ, capFunQ_capParamZ, pow_succ, pow_add]; ring
    have hw : rho z ^ (k + j + 1) * weightR α a 0 z = weightR α a ((k + j + 1 : ℕ) : ℝ) z := by
      rw [weightR_def, weightR_def, Real.rpow_zero, mul_one, Real.rpow_natCast, mul_comm]
    rw [hfun, intervalIntegral.integral_const_mul, ← hw]; ring
  simp_rw [hstep, intervalIntegral.integral_mul_const,
    integral_circHarmAngle_mul_trig_unified hi hh c]
  by_cases hih : coordTargetParity c i = h
  · simp only [hih, ↓reduceIte]
    by_cases hdown : 1 ≤ k ∧ j = k - 1
    · rcases hdown with ⟨hk1, rfl⟩
      simp only [hk1, true_and, ↓reduceIte, show k - 1 ≠ k + 1 by omega, add_zero,
        show k + (k - 1) + 1 = 2 * k by omega]
      rw [jacAlphaDown_eq_integral hα0 hα1 ha hk1 hj]; field_simp [hpi, hω]
    · by_cases hup : j = k + 1
      · subst hup; simp only [hdown, ↓reduceIte, zero_add,
          show k + (k + 1) + 1 = 2 * (k + 1) by omega, jacAlphaUp, hj, innerR_def]
        field_simp [hpi, hω]
      · simp [hdown, hup]
  · simp [hih]
end

private lemma sum_capIdxEq_single (α a : ℝ) (m k₀ : ℕ) (i₀ : Fin 2) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (hc : k₀ ≤ m ∨ c = 0) :
    (∑ idx : CapIdxEq m,
      (if idx.1.k = k₀ ∧ idx.1.i = i₀ then c else 0) * capFunQ α a m idx.1.k idx.1.i v) =
    c * capFunQ α a m k₀ i₀ v := by
  by_cases hvalid : k₀ ≤ m ∧ (k₀ = 0 → i₀ = 0)
  · refine (Finset.sum_eq_single_of_mem (s := (Finset.univ : Finset (CapIdxEq m)))
      ⟨⟨m, k₀, i₀, hvalid.1, hvalid.2⟩, rfl⟩ (Finset.mem_univ _) fun idx _ hne ↦ ?_).trans (by simp)
    simp [show ¬ (idx.1.k = k₀ ∧ idx.1.i = i₀) from
      fun ⟨h1, h2⟩ ↦ hne (Subtype.ext (CapIdx.ext idx.2 h1 h2))]
  · rw [Finset.sum_eq_zero fun idx _ ↦ by
      by_cases h : idx.1.k = k₀ ∧ idx.1.i = i₀
      · exact (hvalid ⟨by have := idx.2; have := idx.1.hk; omega,
          fun h0 ↦ by rw [← h.2]; exact idx.1.hi (by omega)⟩).elim
      · simp [h]]
    by_cases hkm : k₀ ≤ m
    · have hk0 : k₀ = 0 ∧ i₀ ≠ 0 := by by_contra h; push Not at h; exact hvalid ⟨hkm, h⟩
      simp [hk0.1, (fin2_cases i₀).resolve_left hk0.2, capFunQ_def, capPolyQ_def, eval_capPolyOfR,
        circHarmHomog_zero_one]
    · rw [hc.resolve_left hkm, zero_mul]
private lemma sum_capIdxEq_mode_pair (α a : ℝ) (m k : ℕ) (i₀ : Fin 2) (cDown cUp : ℝ)
    (v : EuclideanSpace ℝ (Fin 3))
    (hcDownM : ¬ (1 ≤ k ∧ k - 1 ≤ m) → cDown = 0) (hcUpM : ¬ (k + 1 ≤ m) → cUp = 0) :
    (∑ idx : CapIdxEq m,
      (if i₀ = idx.1.i then (if 1 ≤ k ∧ idx.1.k = k - 1 then cDown else 0) +
        (if idx.1.k = k + 1 then cUp else 0) else 0) * capFunQ α a m idx.1.k idx.1.i v) =
    cDown * capFunQ α a m (k - 1) i₀ v + cUp * capFunQ α a m (k + 1) i₀ v := by
  have hDown : k - 1 ≤ m ∨ (if 1 ≤ k then cDown else 0) = 0 := by
    by_cases h : k - 1 ≤ m
    · exact Or.inl h
    · right; by_cases hk : 1 ≤ k <;> simp [hk, hcDownM (by omega)]
  trans (∑ idx : CapIdxEq m, (if idx.1.k = k - 1 ∧ idx.1.i = i₀ then
        (if 1 ≤ k then cDown else 0) else 0) * capFunQ α a m idx.1.k idx.1.i v) +
    (∑ idx : CapIdxEq m,
      (if idx.1.k = k + 1 ∧ idx.1.i = i₀ then cUp else 0) * capFunQ α a m idx.1.k idx.1.i v)
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    by_cases h1 : i₀ = idx.1.i <;> by_cases h2 : 1 ≤ k <;> by_cases h3 : idx.1.k = k - 1 <;>
      by_cases h4 : idx.1.k = k + 1 <;> simp [h1, h2, h3, h4, eq_comm (a := idx.1.i), add_mul]
  · rw [sum_capIdxEq_single α a m (k - 1) i₀ _ v hDown,
      sum_capIdxEq_single α a m (k + 1) i₀ _ v (or_iff_not_imp_left.mpr hcUpM)]
    by_cases hk : 1 ≤ k
    · simp [hk]
    · simp [hk, hcDownM (by omega)]
private lemma coord_mul_capFunQ {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    {n k : ℕ} (hk : k ≤ n) {i : Fin 2} (hi : k = 0 → i = 0)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (c : Fin 2) :
    let t := coordTargetParity c i
    u.1 (Fin.castLE (by decide : 2 ≤ 3) c) * capFunQ α a n k i u.1 =
      (coordSignDown c i * jacAlpha1 α a n k) * capFunQ α a (n - 1) (k - 1) t u.1 +
      (coordSignUp c i * jacAlpha2 α a n k) * capFunQ α a (n - 1) (k + 1) t u.1 +
      (coordSignDown c i * jacAlpha3 α a n k) * capFunQ α a n (k - 1) t u.1 +
      (coordSignUp c i * jacAlpha4 α a n k) * capFunQ α a n (k + 1) t u.1 +
      (coordSignDown c i * jacAlpha5 α a n k) * capFunQ α a (n + 1) (k - 1) t u.1 +
      (coordSignUp c i * jacAlpha6 α a n k) * capFunQ α a (n + 1) (k + 1) t u.1 := by
  intro t
  let P : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.X (Fin.castLE (by decide : 2 ≤ 3) c) * capPolyQ α a n k i
  have hPdeg : P.totalDegree ≤ n + 1 := (MvPolynomial.totalDegree_mul _ _).trans <| by
    have := totalDegree_capPolyQ_le hα0 hα1 ha hk i; rw [MvPolynomial.totalDegree_X]; omega
  have hexp := capPolyQ_basis_expansion hα0 hα1 ha (n + 1) P hPdeg u
  simp_rw [show ∀ v : EuclideanSpace ℝ (Fin 3), MvPolynomial.eval v P =
    v (Fin.castLE (by decide : 2 ≤ 3) c) * capFunQ α a n k i v from
    fun v ↦ by simp [P, capFunQ_def]] at hexp
  rw [hexp, ← Equiv.sum_comp (capIdxLEEquivSigma (n + 1)).symm, Fintype.sum_sigma]
  let F : ℕ → ℝ := fun m ↦ (coordSignDown c i * jacAlphaDown α a n k m) *
      capFunQ α a m (k - 1) t u.1 +
    (coordSignUp c i * jacAlphaUp α a n k m) * capFunQ α a m (k + 1) t u.1
  trans ∑ m : Fin (n + 2), F m.1
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    trans (∑ idx : CapIdxEq m.1, (if t = idx.1.i then
        (if 1 ≤ k ∧ idx.1.k = k - 1 then coordSignDown c i * jacAlphaDown α a n k m.1 else 0) +
        (if idx.1.k = k + 1 then coordSignUp c i * jacAlphaUp α a n k m.1 else 0) else 0) *
        capFunQ α a m.1 idx.1.k idx.1.i u.1)
    · refine Finset.sum_congr rfl fun idx _ ↦ ?_
      change (capInner α a _ (capFunQ α a idx.1.n idx.1.k idx.1.i) /
          (π * omegaR α a ((2 * idx.1.k : ℕ) : ℝ))) * capFunQ α a idx.1.n idx.1.k idx.1.i _ = _
      rw [idx.2, capInner_coord_mul_div hα0 hα1 ha (by have := idx.2; have := idx.1.hk; omega)
        hi idx.1.hi c]
    · exact sum_capIdxEq_mode_pair α a m.1 k t _ _ _
        (fun hc ↦ by simp only [jacAlphaDown, hc, ↓reduceIte, mul_zero])
        (fun hc ↦ by simp only [jacAlphaUp, hc, ↓reduceIte, mul_zero])
  · rw [Fin.sum_univ_eq_sum_range]
    cases n with
    | zero => obtain rfl : k = 0 := by omega
              simp [Finset.sum_range_succ, F, jacAlpha1, jacAlpha2, jacAlpha3, jacAlpha4,
                jacAlpha5, jacAlpha6, jacAlphaDown, jacAlphaUp]
    | succ r =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      have hrest : ∑ x ∈ Finset.range r, F x = 0 := Finset.sum_eq_zero fun x hx ↦ by
        have hxlt : x + 1 < r + 1 := by have := Finset.mem_range.mp hx; omega
        simp [F, jacAlphaDown_eq_zero_of_lt hα0 hα1 ha hk hxlt,
          jacAlphaUp_eq_zero_of_lt hα0 hα1 ha hk hxlt]
      simp only [hrest, zero_add, F, jacAlpha1, jacAlpha2, jacAlpha3, jacAlpha4, jacAlpha5,
        jacAlpha6, Nat.add_sub_cancel]; ring
/-- Lemma 2, $x$-multiplication recurrence (`\label{lemma:Qrecurrence}`, repaired). -/
theorem x_mul_capFunQ {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    {n k : ℕ} (hk : k ≤ n) {i : Fin 2} (hi : k = 0 → i = 0)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    u.1 0 * capFunQ α a n k i u.1 =
      jacAlpha1 α a n k * capFunQ α a (n - 1) (k - 1) i u.1 +
      jacAlpha2 α a n k * capFunQ α a (n - 1) (k + 1) i u.1 +
      jacAlpha3 α a n k * capFunQ α a n (k - 1) i u.1 +
      jacAlpha4 α a n k * capFunQ α a n (k + 1) i u.1 +
      jacAlpha5 α a n k * capFunQ α a (n + 1) (k - 1) i u.1 +
      jacAlpha6 α a n k * capFunQ α a (n + 1) (k + 1) i u.1 := by
  simpa [coordSignDown, coordSignUp, coordTargetParity] using
    coord_mul_capFunQ hα0 hα1 ha hk hi u 0
/-- Lemma 2, $y$-multiplication recurrence (`\label{lemma:Qrecurrence}`, repaired). -/
theorem y_mul_capFunQ {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    {n k : ℕ} (hk : k ≤ n) {i : Fin 2} (hi : k = 0 → i = 0)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    u.1 1 * capFunQ α a n k i u.1 =
      jacBeta1 α a n k i * capFunQ α a (n - 1) (k - 1) (flipParity i) u.1 +
      jacBeta2 α a n k i * capFunQ α a (n - 1) (k + 1) (flipParity i) u.1 +
      jacBeta3 α a n k i * capFunQ α a n (k - 1) (flipParity i) u.1 +
      jacBeta4 α a n k i * capFunQ α a n (k + 1) (flipParity i) u.1 +
      jacBeta5 α a n k i * capFunQ α a (n + 1) (k - 1) (flipParity i) u.1 +
      jacBeta6 α a n k i * capFunQ α a (n + 1) (k + 1) (flipParity i) u.1 := by
  have hbO : ∀ x : ℝ, coordSignDown 1 i * x = if i = 0 then -x else x := fun x ↦ by
    rcases fin2_cases i with rfl | rfl <;> simp [coordSignDown]
  have hbE : ∀ x : ℝ, coordSignUp 1 i * x = if i = 1 then -x else x := fun x ↦ by
    rcases fin2_cases i with rfl | rfl <;> simp [coordSignUp]
  simpa [coordTargetParity, hbO, hbE, jacBeta1, jacBeta2, jacBeta3, jacBeta4, jacBeta5,
    jacBeta6] using coord_mul_capFunQ hα0 hα1 ha hk hi u 1
/-! ### Degree-grouped OP vector and Jacobi block matrices (`\label{subsection:jacobimats}`) -/
private lemma fin_val_degIdxEquiv_cases (n : ℕ) (p : Fin (2 * n + 1)) :
    (((degIdxEquiv n).symm p).1.k = 0 ∧ p.1 = 0 ∧ ((degIdxEquiv n).symm p).1.i.1 = 0) ∨
    (1 ≤ ((degIdxEquiv n).symm p).1.k ∧
      p.1 = 2 * ((degIdxEquiv n).symm p).1.k - 1 + ((degIdxEquiv n).symm p).1.i.1) := by
  set r := (degIdxEquiv n).symm p
  have hp : degIdxEquiv n r = p := (degIdxEquiv n).apply_symm_apply p
  by_cases hk : r.1.k = 0
  · have hi : r.1.i = 0 := r.1.hi hk
    have hr : r = ⟨⟨n, 0, 0, Nat.zero_le n, fun _ ↦ rfl⟩, rfl⟩ :=
      Subtype.ext (CapIdx.ext r.2 hk hi)
    exact Or.inl ⟨hk, congrArg Fin.val (show p = ⟨0, by omega⟩ by
      rw [← hp, hr, degIdxEquiv_apply_zero]), congrArg Fin.val hi⟩
  · have hkn : r.1.k ≤ n := by have := r.2; have := r.1.hk; omega
    have hr : r = ⟨⟨n, r.1.k, r.1.i, hkn, fun h ↦ absurd h hk⟩, rfl⟩ :=
      Subtype.ext (CapIdx.ext r.2 rfl rfl)
    exact Or.inr ⟨by omega, by rw [← hp, hr]; exact degIdxEquiv_apply_pos n _ _ (by omega) hkn⟩
/-- Mode index $k$ recovered from a flattened degree-$m$ position `q : Fin (2 * m + 1)`. -/
theorem degIdxEquiv_symm_k (m : ℕ) (q : Fin (2 * m + 1)) :
    ((degIdxEquiv m).symm q).1.k = if q.1 = 0 then 0 else (q.1 + 1) / 2 := by
  have hi : ((degIdxEquiv m).symm q).1.i.1 ≤ 1 := Nat.le_of_lt_succ ((degIdxEquiv m).symm q).1.i.2
  rcases fin_val_degIdxEquiv_cases m q with ⟨hk, hq, _⟩ | ⟨hk, hq⟩
  · simp [hk, hq]
  · simp only [show q.1 ≠ 0 by omega, ↓reduceIte]; omega
/-- Parity index $i \in \{0, 1\}$ recovered from a flattened degree-$m$ position. -/
theorem degIdxEquiv_symm_i_val (m : ℕ) (q : Fin (2 * m + 1)) :
    ((degIdxEquiv m).symm q).1.i.1 = if q.1 = 0 then 0 else (q.1 + 1) % 2 := by
  have hi : ((degIdxEquiv m).symm q).1.i.1 ≤ 1 := Nat.le_of_lt_succ ((degIdxEquiv m).symm q).1.i.2
  rcases fin_val_degIdxEquiv_cases m q with ⟨_, hq, hi0⟩ | ⟨hk, hq⟩
  · simp [hi0, hq]
  · simp only [show q.1 ≠ 0 by omega, ↓reduceIte]; omega
/-- Degree-$n$ OP vector $\mathbb{Q}_n^{(a)}(u) \in \mathbb{R}^{2n + 1}$ (`degIdxEquiv n`). -/
noncomputable def capVecQ (α a : ℝ) (n : ℕ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : Fin (2 * n + 1) → ℝ :=
  fun p ↦ capFunQ α a n ((degIdxEquiv n).symm p).1.k ((degIdxEquiv n).symm p).1.i u.1
theorem capVecQ_apply (α a : ℝ) (n : ℕ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (p : Fin (2 * n + 1)) :
    capVecQ α a n u p =
      capFunQ α a n ((degIdxEquiv n).symm p).1.k ((degIdxEquiv n).symm p).1.i u.1 := rfl
theorem capVecQ_zero_apply (α a : ℝ) (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : capVecQ α a 0 u 0 = Y0 := by
  have hk : ((degIdxEquiv 0).symm 0).1.k = 0 := by rw [degIdxEquiv_symm_k]; rfl
  have hi : ((degIdxEquiv 0).symm 0).1.i = 0 := Fin.ext <| by rw [degIdxEquiv_symm_i_val]; rfl
  simp [capVecQ_apply, hk, hi, capFunQ_def, capPolyQ_def, eval_capPolyOfR,
    polyR_zero hα0 hα1 ha le_rfl, circHarmHomog_zero_zero]
/-- Generic $x$- or $y$-Jacobi block from degree `n` to `m` (`c = 0` for $x$, `1` for $y$). -/
noncomputable def jacCoordBlock (α a : ℝ) (c : Fin 2) (n m : ℕ) :
    Matrix (Fin (2 * n + 1)) (Fin (2 * m + 1)) ℝ :=
  Matrix.of fun p q ↦
    let r := (degIdxEquiv n).symm p; let col := (degIdxEquiv m).symm q
    if coordTargetParity c r.1.i = col.1.i then
      (if 1 ≤ r.1.k ∧ col.1.k = r.1.k - 1 then
        coordSignDown c r.1.i * jacAlphaDown α a n r.1.k m else 0) +
      (if col.1.k = r.1.k + 1 then coordSignUp c r.1.i * jacAlphaUp α a n r.1.k m else 0)
    else 0
/-- Generic $z$-Jacobi block from degree `n` to degree `m` with mode weight `coeff`. -/
noncomputable def jacZBlock (n m : ℕ) (coeff : ℕ → ℝ) :
    Matrix (Fin (2 * n + 1)) (Fin (2 * m + 1)) ℝ :=
  Matrix.of fun p q ↦
    let r := (degIdxEquiv n).symm p; let col := (degIdxEquiv m).symm q
    if col.1.k = r.1.k ∧ col.1.i = r.1.i then coeff r.1.k else 0
/-- Upper block $A_{x, n}^{(a)}$ of $J_x^{(a)}$. -/
noncomputable def jacAx (α a : ℝ) (n : ℕ) : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 3)) ℝ :=
  jacCoordBlock α a 0 n (n + 1)
/-- Diagonal block $B_{x, n}^{(a)}$ of $J_x^{(a)}$. -/
noncomputable def jacBx (α a : ℝ) (n : ℕ) : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ :=
  jacCoordBlock α a 0 n n
/-- Lower block $C_{x, n}^{(a)}$ of $J_x^{(a)}$ (zero for $n = 0$). -/
noncomputable def jacCx (α a : ℝ) (n : ℕ) : Matrix (Fin (2 * n + 1)) (Fin (2 * (n - 1) + 1)) ℝ :=
  if n = 0 then 0 else jacCoordBlock α a 0 n (n - 1)
/-- Upper block $A_{y, n}^{(a)}$ of $J_y^{(a)}$. -/
noncomputable def jacAy (α a : ℝ) (n : ℕ) : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 3)) ℝ :=
  jacCoordBlock α a 1 n (n + 1)
/-- Diagonal block $B_{y, n}^{(a)}$ of $J_y^{(a)}$. -/
noncomputable def jacBy (α a : ℝ) (n : ℕ) : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ :=
  jacCoordBlock α a 1 n n
/-- Lower block $C_{y, n}^{(a)}$ of $J_y^{(a)}$ (zero for $n = 0$). -/
noncomputable def jacCy (α a : ℝ) (n : ℕ) : Matrix (Fin (2 * n + 1)) (Fin (2 * (n - 1) + 1)) ℝ :=
  if n = 0 then 0 else jacCoordBlock α a 1 n (n - 1)
/-- Upper block $A_{z, n}^{(a)}$ of $J_z^{(a)}$. -/
noncomputable def jacAz (α a : ℝ) (n : ℕ) : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 3)) ℝ :=
  jacZBlock n (n + 1) (jacGamma3 α a n)
/-- Diagonal block $B_{z, n}^{(a)}$ of $J_z^{(a)}$. -/
noncomputable def jacBz (α a : ℝ) (n : ℕ) : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ :=
  jacZBlock n n (jacGamma2 α a n)
/-- Lower block $C_{z, n}^{(a)}$ of $J_z^{(a)}$ (zero for $n = 0$). -/
noncomputable def jacCz (α a : ℝ) (n : ℕ) : Matrix (Fin (2 * n + 1)) (Fin (2 * (n - 1) + 1)) ℝ :=
  if n = 0 then 0 else jacZBlock n (n - 1) (jacGamma1 α a n)
/-- Full block-tridiagonal Jacobi matrix $J_x^{(a)}$. -/
noncomputable def jacMatX (α a : ℝ) (m n : ℕ) : Matrix (Fin (2 * m + 1)) (Fin (2 * n + 1)) ℝ :=
  if n = m + 1 ∨ n = m ∨ m = n + 1 then jacCoordBlock α a 0 m n else 0
/-- Full block-tridiagonal Jacobi matrix $J_y^{(a)}$. -/
noncomputable def jacMatY (α a : ℝ) (m n : ℕ) : Matrix (Fin (2 * m + 1)) (Fin (2 * n + 1)) ℝ :=
  if n = m + 1 ∨ n = m ∨ m = n + 1 then jacCoordBlock α a 1 m n else 0
/-- Full block-tridiagonal Jacobi matrix $J_z^{(a)}$. -/
noncomputable def jacMatZ (α a : ℝ) (m n : ℕ) : Matrix (Fin (2 * m + 1)) (Fin (2 * n + 1)) ℝ :=
  if n = m + 1 then jacZBlock m n (jacGamma3 α a m)
  else if n = m then jacZBlock m n (jacGamma2 α a m)
  else if m = n + 1 then jacZBlock m n (jacGamma1 α a m) else 0
theorem jacCx_def (α a : ℝ) (n : ℕ) :
    jacCx α a n = if n = 0 then 0 else jacCoordBlock α a 0 n (n - 1) := rfl
theorem jacCy_def (α a : ℝ) (n : ℕ) :
    jacCy α a n = if n = 0 then 0 else jacCoordBlock α a 1 n (n - 1) := rfl
theorem jacCz_def (α a : ℝ) (n : ℕ) :
    jacCz α a n = if n = 0 then 0 else jacZBlock n (n - 1) (jacGamma1 α a n) := rfl
theorem jacMatX_def (α a : ℝ) (m n : ℕ) :
    jacMatX α a m n =
      if n = m + 1 ∨ n = m ∨ m = n + 1 then jacCoordBlock α a 0 m n else 0 := rfl
theorem jacMatY_def (α a : ℝ) (m n : ℕ) :
    jacMatY α a m n =
      if n = m + 1 ∨ n = m ∨ m = n + 1 then jacCoordBlock α a 1 m n else 0 := rfl
theorem jacMatZ_def (α a : ℝ) (m n : ℕ) :
    jacMatZ α a m n =
      if n = m + 1 then jacZBlock m n (jacGamma3 α a m)
      else if n = m then jacZBlock m n (jacGamma2 α a m)
      else if m = n + 1 then jacZBlock m n (jacGamma1 α a m) else 0 := rfl
theorem jacCx_zero (α a : ℝ) : jacCx α a 0 = 0 := by simp [jacCx]
theorem jacCy_zero (α a : ℝ) : jacCy α a 0 = 0 := by simp [jacCy]
theorem jacCz_zero (α a : ℝ) : jacCz α a 0 = 0 := by simp [jacCz]
theorem jacAx_apply (α a : ℝ) (n : ℕ) (p : Fin (2 * n + 1)) (q : Fin (2 * n + 3)) :
    let r := (degIdxEquiv n).symm p; let col := (degIdxEquiv (n + 1)).symm q
    jacAx α a n p q = if r.1.i = col.1.i then
      (if 1 ≤ r.1.k ∧ col.1.k = r.1.k - 1 then jacAlpha5 α a n r.1.k else 0) +
      (if col.1.k = r.1.k + 1 then jacAlpha6 α a n r.1.k else 0) else 0 := by
  simp [jacAx, jacCoordBlock, coordTargetParity, coordSignDown, coordSignUp, jacAlpha5, jacAlpha6]
theorem jacAy_apply (α a : ℝ) (n : ℕ) (p : Fin (2 * n + 1)) (q : Fin (2 * n + 3)) :
    let r := (degIdxEquiv n).symm p; let col := (degIdxEquiv (n + 1)).symm q
    jacAy α a n p q = if flipParity r.1.i = col.1.i then
      (if 1 ≤ r.1.k ∧ col.1.k = r.1.k - 1 then jacBeta5 α a n r.1.k r.1.i else 0) +
      (if col.1.k = r.1.k + 1 then jacBeta6 α a n r.1.k r.1.i else 0) else 0 := by
  dsimp only; simp only [jacAy, jacCoordBlock, Matrix.of_apply, coordTargetParity, coordSignDown,
    coordSignUp, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, jacBeta5, jacBeta6, jacAlpha5,
    jacAlpha6]; rcases fin2_cases ((degIdxEquiv n).symm p).1.i with hi | hi <;> simp [hi]
theorem jacAz_apply (α a : ℝ) (n : ℕ) (p : Fin (2 * n + 1)) (q : Fin (2 * n + 3)) :
    jacAz α a n p q =
      if q.1 = p.1 then jacGamma3 α a n ((degIdxEquiv n).symm p).1.k else 0 := by
  simp only [jacAz, jacZBlock, Matrix.of_apply]
  suffices (((degIdxEquiv (n + 1)).symm q).1.k = ((degIdxEquiv n).symm p).1.k ∧
      ((degIdxEquiv (n + 1)).symm q).1.i = ((degIdxEquiv n).symm p).1.i) ↔ q.1 = p.1 by
    simp only [this]
  rw [Fin.ext_iff, degIdxEquiv_symm_k, degIdxEquiv_symm_k, degIdxEquiv_symm_i_val,
    degIdxEquiv_symm_i_val]; by_cases hq : q.1 = 0 <;> by_cases hp : p.1 = 0 <;>
    simp [hq, hp] <;> omega

/-! ### Banded-block-banded structure and block-row identities -/

private lemma hasBandwidth_jacCoordBlock (α a : ℝ) (c : Fin 2) (n m : ℕ) :
    HasBandwidth (jacCoordBlock α a c n m) (if c = 0 then 2 else 3) (if c = 0 then 2 else 3) := by
  intro p q hne; simp only [jacCoordBlock, Matrix.of_apply] at hne
  set r := (degIdxEquiv n).symm p; set col := (degIdxEquiv m).symm q
  have hp : (r.1.k = 0 ∧ p.1 = 0 ∧ r.1.i.1 = 0) ∨
      (1 ≤ r.1.k ∧ p.1 = 2 * r.1.k - 1 + r.1.i.1) := fin_val_degIdxEquiv_cases n p
  have hq : (col.1.k = 0 ∧ q.1 = 0 ∧ col.1.i.1 = 0) ∨
      (1 ≤ col.1.k ∧ q.1 = 2 * col.1.k - 1 + col.1.i.1) := fin_val_degIdxEquiv_cases m q
  have hri : coordTargetParity c r.1.i = col.1.i := by
    by_contra h; exact hne (by simp [r, col, h])
  have hmode : (1 ≤ r.1.k ∧ col.1.k = r.1.k - 1) ∨ col.1.k = r.1.k + 1 := by
    by_contra h; push Not at h
    exact hne (by simp [r, col, hri, show ¬ (1 ≤ r.1.k ∧ col.1.k = r.1.k - 1) from
      fun ⟨a1, a2⟩ ↦ h.1 a1 a2, h.2])
  have hi_le : r.1.i.1 ≤ 1 := Nat.le_of_lt_succ r.1.i.2
  have hc_le : col.1.i.1 ≤ 1 := Nat.le_of_lt_succ col.1.i.2
  rcases fin2_cases c with rfl | rfl
  · have hiv : r.1.i.1 = col.1.i.1 := congrArg Fin.val hri; simp only [↓reduceIte]; omega
  · have hsum : r.1.i.1 + col.1.i.1 = 1 := by
      rw [← hri]; rcases fin2_cases r.1.i with h0 | h1 <;> simp [coordTargetParity, *]
    simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; omega
private lemma hasBandwidth_jacZBlock (n m : ℕ) (coeff : ℕ → ℝ) :
    HasBandwidth (jacZBlock n m coeff) 0 0 := by
  intro p q hne; simp only [jacZBlock, Matrix.of_apply] at hne
  have hcond : ((degIdxEquiv m).symm q).1.k = ((degIdxEquiv n).symm p).1.k ∧
      ((degIdxEquiv m).symm q).1.i = ((degIdxEquiv n).symm p).1.i := by
    by_contra h; exact hne (by simp [h])
  have hp := fin_val_degIdxEquiv_cases n p; have hq := fin_val_degIdxEquiv_cases m q
  rw [hcond.1, hcond.2] at hq; omega
private lemma isBandedBlockBanded_tridiag
    {M : ∀ m n : ℕ, Matrix (Fin (2 * m + 1)) (Fin (2 * n + 1)) ℝ} {lam mu : ℕ}
    (h0 : ∀ m n, ¬ (n = m + 1 ∨ n = m ∨ m = n + 1) → M m n = 0)
    (hb : ∀ m n, HasBandwidth (M m n) lam mu) : IsBandedBlockBanded M 1 1 lam mu :=
  ⟨fun m n hne ↦ by
    by_cases h : n = m + 1 ∨ n = m ∨ m = n + 1
    · omega
    · exact (hne (h0 m n h)).elim, hb⟩
/-- $J_x^{(a)}$ is banded-block-banded with bandwidths `(1, 1)` and `(2, 2)`. -/
theorem isBandedBlockBanded_jacMatX (α a : ℝ) : IsBandedBlockBanded (jacMatX α a) 1 1 2 2 :=
  isBandedBlockBanded_tridiag (fun _ _ h ↦ by simp [jacMatX, h]) fun m n ↦ by
    by_cases h : n = m + 1 ∨ n = m ∨ m = n + 1
    · simpa [jacMatX, h] using hasBandwidth_jacCoordBlock α a 0 m n
    · simp [jacMatX, h]
/-- $J_y^{(a)}$ is banded-block-banded with bandwidths `(1, 1)` and `(3, 3)`. -/
theorem isBandedBlockBanded_jacMatY (α a : ℝ) : IsBandedBlockBanded (jacMatY α a) 1 1 3 3 :=
  isBandedBlockBanded_tridiag (fun _ _ h ↦ by simp [jacMatY, h]) fun m n ↦ by
    by_cases h : n = m + 1 ∨ n = m ∨ m = n + 1
    · simpa [jacMatY, h] using hasBandwidth_jacCoordBlock α a 1 m n
    · simp [jacMatY, h]
/-- $J_z^{(a)}$ is banded-block-banded with bandwidths `(1, 1)` and `(0, 0)`. -/
theorem isBandedBlockBanded_jacMatZ (α a : ℝ) : IsBandedBlockBanded (jacMatZ α a) 1 1 0 0 :=
  isBandedBlockBanded_tridiag
    (fun _ _ h ↦ by push Not at h; simp [jacMatZ, h.1, h.2.1, h.2.2]) fun m n ↦ by
    simp only [jacMatZ]
    split_ifs <;> first | exact hasBandwidth_jacZBlock m n _ | exact hasBandwidth_zero 0 0
private lemma jacCoordBlock_mulVec_capVecQ (α a : ℝ) (c : Fin 2) (n m : ℕ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (p : Fin (2 * n + 1)) :
    let r := (degIdxEquiv n).symm p
    (jacCoordBlock α a c n m *ᵥ capVecQ α a m u) p =
      (coordSignDown c r.1.i * jacAlphaDown α a n r.1.k m) *
        capFunQ α a m (r.1.k - 1) (coordTargetParity c r.1.i) u.1 +
      (coordSignUp c r.1.i * jacAlphaUp α a n r.1.k m) *
        capFunQ α a m (r.1.k + 1) (coordTargetParity c r.1.i) u.1 := by
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (degIdxEquiv m)]
  simp only [jacCoordBlock, Matrix.of_apply, capVecQ_apply, Equiv.symm_apply_apply]
  exact sum_capIdxEq_mode_pair α a m ((degIdxEquiv n).symm p).1.k
    (coordTargetParity c ((degIdxEquiv n).symm p).1.i) _ _ u.1
    (fun hc ↦ by simp only [jacAlphaDown, hc, ↓reduceIte, mul_zero])
    (fun hc ↦ by simp only [jacAlphaUp, hc, ↓reduceIte, mul_zero])
private lemma jacZBlock_mulVec_capVecQ (α a : ℝ) (n m : ℕ) (coeff : ℕ → ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (p : Fin (2 * n + 1))
    (hzero : ((degIdxEquiv n).symm p).1.k ≤ m ∨ coeff ((degIdxEquiv n).symm p).1.k = 0) :
    (jacZBlock n m coeff *ᵥ capVecQ α a m u) p = coeff ((degIdxEquiv n).symm p).1.k *
      capFunQ α a m ((degIdxEquiv n).symm p).1.k ((degIdxEquiv n).symm p).1.i u.1 := by
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (degIdxEquiv m)]
  simp only [jacZBlock, Matrix.of_apply, capVecQ_apply, Equiv.symm_apply_apply]
  exact sum_capIdxEq_single α a m _ _ _ _ hzero
section
variable {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
include hα0 hα1 ha
private lemma jacMatCoord_mulVec_capVecQ (c : Fin 2) (n : ℕ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (if n = 0 then (0 : Matrix (Fin (2 * n + 1)) (Fin (2 * (n - 1) + 1)) ℝ)
        else jacCoordBlock α a c n (n - 1)) *ᵥ capVecQ α a (n - 1) u +
      jacCoordBlock α a c n n *ᵥ capVecQ α a n u +
      jacCoordBlock α a c n (n + 1) *ᵥ capVecQ α a (n + 1) u =
    u.1 (Fin.castLE (by decide : 2 ≤ 3) c) • capVecQ α a n u := by
  ext p
  have hkn : ((degIdxEquiv n).symm p).1.k ≤ n := by
    have := ((degIdxEquiv n).symm p).2; have := ((degIdxEquiv n).symm p).1.hk; omega
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, capVecQ_apply]
  rw [coord_mul_capFunQ hα0 hα1 ha hkn ((degIdxEquiv n).symm p).1.hi u c,
    jacCoordBlock_mulVec_capVecQ α a c n n u p, jacCoordBlock_mulVec_capVecQ α a c n (n + 1) u p]
  by_cases hn0 : n = 0
  · subst hn0; have hk0 : ((degIdxEquiv 0).symm p).1.k = 0 := by omega
    simp only [↓reduceIte, Matrix.zero_mulVec, Pi.zero_apply, jacAlpha1, jacAlpha2, jacAlpha3,
      jacAlpha4, jacAlpha5, jacAlpha6, Nat.zero_sub]
    rw [show jacAlphaDown α a 0 ((degIdxEquiv 0).symm p).1.k 0 = 0 by simp [jacAlphaDown, hk0],
      show jacAlphaUp α a 0 ((degIdxEquiv 0).symm p).1.k 0 = 0 by simp [jacAlphaUp, hk0]]; ring
  · simp only [hn0, ↓reduceIte, jacCoordBlock_mulVec_capVecQ, jacAlpha1, jacAlpha2, jacAlpha3,
      jacAlpha4, jacAlpha5, jacAlpha6]; ring
/-- Block-row identity $J_x^{(a)} \mathbb{Q}^{(a)}(u) = x \mathbb{Q}^{(a)}(u)$. -/
theorem jacMatX_mulVec_capVecQ (n : ℕ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    jacCx α a n *ᵥ capVecQ α a (n - 1) u + jacBx α a n *ᵥ capVecQ α a n u +
      jacAx α a n *ᵥ capVecQ α a (n + 1) u = u.1 0 • capVecQ α a n u :=
  jacMatCoord_mulVec_capVecQ hα0 hα1 ha 0 n u
/-- Block-row identity $J_y^{(a)} \mathbb{Q}^{(a)}(u) = y \mathbb{Q}^{(a)}(u)$. -/
theorem jacMatY_mulVec_capVecQ (n : ℕ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    jacCy α a n *ᵥ capVecQ α a (n - 1) u + jacBy α a n *ᵥ capVecQ α a n u +
      jacAy α a n *ᵥ capVecQ α a (n + 1) u = u.1 1 • capVecQ α a n u :=
  jacMatCoord_mulVec_capVecQ hα0 hα1 ha 1 n u
/-- Block-row identity $J_z^{(a)} \mathbb{Q}^{(a)}(u) = z \mathbb{Q}^{(a)}(u)$. -/
theorem jacMatZ_mulVec_capVecQ (n : ℕ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    jacCz α a n *ᵥ capVecQ α a (n - 1) u + jacBz α a n *ᵥ capVecQ α a n u +
      jacAz α a n *ᵥ capVecQ α a (n + 1) u = u.1 2 • capVecQ α a n u := by
  ext p
  have hkn : ((degIdxEquiv n).symm p).1.k ≤ n := by
    have := ((degIdxEquiv n).symm p).2; have := ((degIdxEquiv n).symm p).1.hk; omega
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, capVecQ_apply]
  rw [z_mul_capFunQ hα0 hα1 ha hkn ((degIdxEquiv n).symm p).1.i u, jacBz, jacAz,
    jacZBlock_mulVec_capVecQ α a n n _ u p (Or.inl hkn),
    jacZBlock_mulVec_capVecQ α a n (n + 1) _ u p (Or.inl (by omega))]
  by_cases hn0 : n = 0
  · subst hn0; simp [jacCz, jacGamma1, show ((degIdxEquiv 0).symm p).1.k = 0 by omega]
  · simp only [jacCz, hn0, ↓reduceIte]; rw [jacZBlock_mulVec_capVecQ α a n (n - 1) _ u p]
    exact or_iff_not_imp_left.mpr fun h ↦ by
      simp [jacGamma1, show ¬ ((degIdxEquiv n).symm p).1.k < n by omega]
end
end Papers.arxiv_2012_11493
