module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh V. Pham, Thang V. Nguyen, Anh T.
   Pham, "A General Conditional BER Expression of Rectangular QAM in the Presence of Phase
   Noise", arXiv:2012.03422 (v1), https://arxiv.org/abs/2012.03422v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03422.PamBer

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conditional Bit-Error Rate of Rectangular QAM with Phase Noise

This module formalizes Section III and the analytical specialization checks of Section IV of
Pham–Nguyen–Pham (`arXiv:2012.03422v1`):

- Rectangular $M_I \times M_Q$ QAM ($M_I = 2^{m_I}$, $M_Q = 2^{m_Q}$) adjacent symbol
  half-distance $d = \sqrt{\frac{3 \log_2(M_I M_Q) E_b}{M_I^2 + M_Q^2 - 2}}$ (Eq. (19)) and
  average symbol energy $E_s = (m_I + m_Q) E_b$.
- Passband phase-noisy waveform demodulation identity (Eq. (20)) yielding the coupled I and Q
  received baseband components $r_I = A_I \cos(\theta_e) - A_Q \sin(\theta_e) + n$ and
  $r_Q = A_I \sin(\theta_e) + A_Q \cos(\theta_e) + n$ (Eqs. (21)–(22)).
- Exact conditional bit-error probabilities $P_{\mathrm{e}}(i_{m_I, k} \mid \theta_e)$ and
  $P_{\mathrm{e}}(q_{m_Q, k} \mid \theta_e)$ and their closed-form $\Psi$-sum expressions
  (Eqs. (23)–(25)).
- Zero-phase-noise ($\theta_e = 0$) reduction for square $M \times M$ QAM to $M$-PAM BER and
  explicit $4$-QAM ($2 \times 2$ QAM) closed-form BER under arbitrary phase noise $\theta_e$.

## Main declarations

- `qamHalfDist`, `qamHalfDist_pos`, `qamHalfDist_square_eq_pamHalfDist`, `qam_avgSymbolEnergy`:
  rectangular QAM symbol half-distance (Eq. (19)) and average symbol energy.
- `qam_passband_demod_identity`, `qamReceivedI`, `qamReceivedQ`: phase-noisy passband
  demodulation (Eqs. (20)–(22)).
- `qamIBitErrorEvent`, `qamQBitErrorEvent`, `qamIBitBerContribution`, `qamQBitBerContribution`,
  `qamConditionalBer`: conditional BER definitions (Eq. (23)).
- `psiEReal`, `qamIBitClosedForm`, `qamQBitClosedForm`, `qamConditionalBerClosedForm`:
  closed-form $\Psi$-sum expressions (Eqs. (23)–(25)).
- `qamIBitBerContribution_eq_closedForm`, `qamQBitBerContribution_eq_closedForm`,
  `qamConditionalBer_eq_closedForm`: main closed-form conditional BER theorems of Section III.
- `squareQamConditionalBer_zero_eq_pamBer`, `qamConditionalBer_two_two`: zero-phase-noise square
  QAM equivalence and $4$-QAM closed-form identity.

## Source correspondence

- `2020.08.14.thanh-working-first-draft-pham-DONE.tex`
  (`arXiv:2012.03422v1`, Section III–IV, Eqs. (18)–(25)):
  - Eqs. (18)–(19): `qamHalfDist`, `qam_avgSymbolEnergy`.
  - Eqs. (20)–(22): `qam_passband_demod_identity`, `qamReceivedI`, `qamReceivedQ`.
  - Eqs. (23)–(25): `qamConditionalBer`, `qamIBitClosedForm`, `qamQBitClosedForm`,
    `qamIBitBerContribution_eq_closedForm`, `qamQBitBerContribution_eq_closedForm`,
    `qamConditionalBer_eq_closedForm`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2012_03422

/-! ### Rectangular QAM half-distance and average symbol energy -/

/-- Half-distance $d = \sqrt{\frac{3 \log_2(M_I M_Q) E_b}{M_I^2 + M_Q^2 - 2}}$ between adjacent
symbols in rectangular $M_I \times M_Q$ QAM (Eq. (19)). -/
noncomputable def qamHalfDist (M_I M_Q : ℕ) (E_b : ℝ) : ℝ :=
  Real.sqrt (3 * Real.logb 2 ((M_I : ℝ) * (M_Q : ℝ)) * E_b / ((M_I : ℝ) ^ 2 + (M_Q : ℝ) ^ 2 - 2))

/-- Defining formula for `qamHalfDist`. -/
theorem qamHalfDist_def (M_I M_Q : ℕ) (E_b : ℝ) :
    qamHalfDist M_I M_Q E_b =
      Real.sqrt
        (3 * Real.logb 2 ((M_I : ℝ) * (M_Q : ℝ)) * E_b / ((M_I : ℝ) ^ 2 + (M_Q : ℝ) ^ 2 - 2)) :=
  rfl

/-- For `1 ≤ m_I`, `1 ≤ m_Q`, and `0 < E_b`, the adjacent rectangular QAM half-distance is
strictly positive. -/
theorem qamHalfDist_pos {m_I m_Q : ℕ} (hmI : 1 ≤ m_I) (hmQ : 1 ≤ m_Q) {E_b : ℝ} (hEb : 0 < E_b) :
    0 < qamHalfDist (2 ^ m_I) (2 ^ m_Q) E_b := by
  rw [qamHalfDist_def, Real.sqrt_pos]
  have hMI_ge : (2 : ℝ) ≤ ((2 ^ m_I : ℕ) : ℝ) := by
    have : 2 ≤ 2 ^ m_I := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m_I := Nat.pow_le_pow_right (by norm_num) hmI
    exact_mod_cast this
  have hMQ_ge : (2 : ℝ) ≤ ((2 ^ m_Q : ℕ) : ℝ) := by
    have : 2 ≤ 2 ^ m_Q := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m_Q := Nat.pow_le_pow_right (by norm_num) hmQ
    exact_mod_cast this
  have hprod_gt : (1 : ℝ) < ((2 ^ m_I : ℕ) : ℝ) * ((2 ^ m_Q : ℕ) : ℝ) := by nlinarith
  have hlog : 0 < Real.logb 2 (((2 ^ m_I : ℕ) : ℝ) * ((2 ^ m_Q : ℕ) : ℝ)) :=
    Real.logb_pos (by norm_num) hprod_gt
  have hden : 0 < (((2 ^ m_I : ℕ) : ℝ) ^ 2 + ((2 ^ m_Q : ℕ) : ℝ) ^ 2 - 2) := by nlinarith
  positivity

/-- For square $M \times M$ QAM (`M_I = M_Q = M`), the rectangular QAM half-distance reduces
identically to the $M$-PAM half-distance `pamHalfDist M E_b`. -/
theorem qamHalfDist_square_eq_pamHalfDist (M : ℕ) (E_b : ℝ) :
    qamHalfDist M M E_b = pamHalfDist M E_b := by
  rw [qamHalfDist_def, pamHalfDist_def]
  congr 1
  have hsq : (M : ℝ) * (M : ℝ) = (M : ℝ) ^ 2 := by ring
  rw [hsq, Real.logb_pow]
  push_cast
  have hnum : 3 * (2 * Real.logb 2 (M : ℝ)) * E_b = 2 * (3 * Real.logb 2 (M : ℝ) * E_b) := by ring
  have hden : (M : ℝ) ^ 2 + (M : ℝ) ^ 2 - 2 = 2 * ((M : ℝ) ^ 2 - 1) := by ring
  rw [hnum, hden]
  exact mul_div_mul_left _ _ (by norm_num)

/-- Average symbol energy of rectangular $2^{m_I} \times 2^{m_Q}$ QAM with half-distance
$d = \mathrm{qamHalfDist}(2^{m_I}, 2^{m_Q}, E_b)$ equals $(m_I + m_Q) E_b$. -/
theorem qam_avgSymbolEnergy {m_I m_Q : ℕ} (hmI : 1 ≤ m_I) (hmQ : 1 ≤ m_Q)
    {E_b : ℝ} (hEb : 0 ≤ E_b) :
    ((2 : ℝ) ^ m_I * (2 : ℝ) ^ m_Q)⁻¹ *
        ∑ i : Fin (2 ^ m_I), ∑ q : Fin (2 ^ m_Q),
          (((pamLevel m_I i : ℝ) * qamHalfDist (2 ^ m_I) (2 ^ m_Q) E_b) ^ 2 +
            ((pamLevel m_Q q : ℝ) * qamHalfDist (2 ^ m_I) (2 ^ m_Q) E_b) ^ 2) =
      ((m_I : ℝ) + (m_Q : ℝ)) * E_b := by
  have hMI_ge : (2 : ℝ) ≤ (2 : ℝ) ^ m_I := by
    have : 2 ≤ 2 ^ m_I := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m_I := Nat.pow_le_pow_right (by norm_num) hmI
    exact_mod_cast this
  have hMQ_ge : (2 : ℝ) ≤ (2 : ℝ) ^ m_Q := by
    have : 2 ≤ 2 ^ m_Q := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m_Q := Nat.pow_le_pow_right (by norm_num) hmQ
    exact_mod_cast this
  have hlog :
      Real.logb 2 (((2 ^ m_I : ℕ) : ℝ) * ((2 ^ m_Q : ℕ) : ℝ)) = (m_I : ℝ) + (m_Q : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_add]
  have hden_pos : 0 < ((2 : ℝ) ^ m_I) ^ 2 + ((2 : ℝ) ^ m_Q) ^ 2 - 2 := by nlinarith
  have hd_sq : (qamHalfDist (2 ^ m_I) (2 ^ m_Q) E_b) ^ 2 =
      3 * ((m_I : ℝ) + (m_Q : ℝ)) * E_b / (((2 : ℝ) ^ m_I) ^ 2 + ((2 : ℝ) ^ m_Q) ^ 2 - 2) := by
    rw [qamHalfDist_def, Real.sq_sqrt]
    · rw [hlog]; push_cast; rfl
    · rw [hlog]; push_cast; positivity
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, mul_pow, pam_sum_sq_levels, hd_sq,
    Nat.cast_pow, Nat.cast_ofNat]
  have hMI_ne : (2 : ℝ) ^ m_I ≠ 0 := pow_ne_zero m_I (by norm_num)
  have hMQ_ne : (2 : ℝ) ^ m_Q ≠ 0 := pow_ne_zero m_Q (by norm_num)
  have hden_ne : ((2 : ℝ) ^ m_I) ^ 2 + ((2 : ℝ) ^ m_Q) ^ 2 - 2 ≠ 0 := ne_of_gt hden_pos
  have h2mI : (2 : ℝ) ^ (2 * m_I) = ((2 : ℝ) ^ m_I) ^ 2 := by rw [two_mul, pow_add]; ring
  have h2mQ : (2 : ℝ) ^ (2 * m_Q) = ((2 : ℝ) ^ m_Q) ^ 2 := by rw [two_mul, pow_add]; ring
  rw [h2mI, h2mQ]
  field_simp [hMI_ne, hMQ_ne, hden_ne]
  ring

/-! ### Phase-noisy passband demodulation and baseband channel model -/

/-- Trigonometric demodulation identity connecting the phase-noisy passband waveform
$A_I \cos(2\pi f_c t + \theta_e) - A_Q \sin(2\pi f_c t + \theta_e)$ (Eq. (20)) to the coupled
in-phase and quadrature baseband components (Eqs. (21)–(22)). -/
theorem qam_passband_demod_identity (A_I A_Q ω θ_e : ℝ) :
    A_I * Real.cos (ω + θ_e) - A_Q * Real.sin (ω + θ_e) =
      (A_I * Real.cos θ_e - A_Q * Real.sin θ_e) * Real.cos ω -
        (A_I * Real.sin θ_e + A_Q * Real.cos θ_e) * Real.sin ω := by
  rw [Real.cos_add, Real.sin_add]
  ring

/-- In-phase (I-channel) received baseband sample
$r_I = A_I \cos(\theta_e) - A_Q \sin(\theta_e) + n$ for symbol pair `(i, q)` (Eq. (21)). -/
noncomputable def qamReceivedI (m_I m_Q : ℕ) (d θ_e : ℝ)
    (i : Fin (2 ^ m_I)) (q : Fin (2 ^ m_Q)) (n : ℝ) : ℝ :=
  (pamLevel m_I i : ℝ) * d * Real.cos θ_e - (pamLevel m_Q q : ℝ) * d * Real.sin θ_e + n

/-- Quadrature (Q-channel) received baseband sample
$r_Q = A_I \sin(\theta_e) + A_Q \cos(\theta_e) + n$ for symbol pair `(i, q)` (Eq. (22)). -/
noncomputable def qamReceivedQ (m_I m_Q : ℕ) (d θ_e : ℝ)
    (i : Fin (2 ^ m_I)) (q : Fin (2 ^ m_Q)) (n : ℝ) : ℝ :=
  (pamLevel m_I i : ℝ) * d * Real.sin θ_e + (pamLevel m_Q q : ℝ) * d * Real.cos θ_e + n

/-- Noise event on which the `k`-th I-channel bit (`1 ≤ k ≤ m_I`) is decoded erroneously for QAM
symbol pair `(i, q)` given phase noise `θ_e`. -/
def qamIBitErrorEvent (m_I m_Q k : ℕ) (hk1 : 1 ≤ k) (hkI : k ≤ m_I) (d θ_e : ℝ)
    (i : Fin (2 ^ m_I)) (q : Fin (2 ^ m_Q)) : Set ℝ :=
  if bitSequence m_I k hk1 hkI i then
    {n : ℝ | inBitZeroRegion m_I k d (qamReceivedI m_I m_Q d θ_e i q n)}
  else
    {n : ℝ | inBitOneRegion m_I k d (qamReceivedI m_I m_Q d θ_e i q n)}

/-- Noise event on which the `k`-th Q-channel bit (`1 ≤ k ≤ m_Q`) is decoded erroneously for QAM
symbol pair `(i, q)` given phase noise `θ_e`. -/
def qamQBitErrorEvent (m_I m_Q k : ℕ) (hk1 : 1 ≤ k) (hkQ : k ≤ m_Q) (d θ_e : ℝ)
    (i : Fin (2 ^ m_I)) (q : Fin (2 ^ m_Q)) : Set ℝ :=
  if bitSequence m_Q k hk1 hkQ q then
    {n : ℝ | inBitZeroRegion m_Q k d (qamReceivedQ m_I m_Q d θ_e i q n)}
  else
    {n : ℝ | inBitOneRegion m_Q k d (qamReceivedQ m_I m_Q d θ_e i q n)}

/-- Conditional BER contribution $P_{\mathrm{e}}(i_{m_I, k} \mid \theta_e)$ of the `k`-th
I-channel bit in rectangular $2^{m_I} \times 2^{m_Q}$ QAM (Eqs. (23)–(24)). -/
noncomputable def qamIBitBerContribution (m_I m_Q k : ℕ) (hk1 : 1 ≤ k) (hkI : k ≤ m_I)
    (d N₀ θ_e : ℝ) (hN : 0 ≤ N₀) : ℝ :=
  (((m_I : ℝ) + (m_Q : ℝ)) * (2 : ℝ) ^ m_I * (2 : ℝ) ^ m_Q)⁻¹ *
    ∑ i : Fin (2 ^ m_I), ∑ q : Fin (2 ^ m_Q),
      (pamNoiseMeasure N₀ hN).real (qamIBitErrorEvent m_I m_Q k hk1 hkI d θ_e i q)

/-- Conditional BER contribution $P_{\mathrm{e}}(q_{m_Q, k} \mid \theta_e)$ of the `k`-th
Q-channel bit in rectangular $2^{m_I} \times 2^{m_Q}$ QAM (Eqs. (23), (25)). -/
noncomputable def qamQBitBerContribution (m_I m_Q k : ℕ) (hk1 : 1 ≤ k) (hkQ : k ≤ m_Q)
    (d N₀ θ_e : ℝ) (hN : 0 ≤ N₀) : ℝ :=
  (((m_I : ℝ) + (m_Q : ℝ)) * (2 : ℝ) ^ m_I * (2 : ℝ) ^ m_Q)⁻¹ *
    ∑ i : Fin (2 ^ m_I), ∑ q : Fin (2 ^ m_Q),
      (pamNoiseMeasure N₀ hN).real (qamQBitErrorEvent m_I m_Q k hk1 hkQ d θ_e i q)

/-- Total conditional BER $P_{\mathrm{QAM}}(\theta_e)$ of rectangular $2^{m_I} \times 2^{m_Q}$
QAM conditioned on phase noise $\theta_e$ (Eq. (23)). -/
noncomputable def qamConditionalBer (m_I m_Q : ℕ) (d N₀ θ_e : ℝ) (hN : 0 ≤ N₀) : ℝ :=
  (∑ k ∈ Finset.Icc 1 m_I,
      if hk : 1 ≤ k ∧ k ≤ m_I then qamIBitBerContribution m_I m_Q k hk.1 hk.2 d N₀ θ_e hN else 0) +
    (∑ k ∈ Finset.Icc 1 m_Q,
      if hk : 1 ≤ k ∧ k ≤ m_Q then qamQBitBerContribution m_I m_Q k hk.1 hk.2 d N₀ θ_e hN else 0)

/-! ### Closed-form Ψ-sum expressions (Eqs. (23)–(25)) -/

/-- Extended-real argument $\alpha (x + y \cos\varphi + z \sin\varphi)$ of
$\Psi(\alpha, x, y, z, \varphi) = \mathrm{erfc}(\alpha(x + y\cos\varphi + z\sin\varphi))$
handling $x = \pm\infty$ via `erealShiftScale`. -/
noncomputable def psiEReal (α : ℝ) (x : EReal) (y z φ : ℝ) : EReal :=
  erealShiftScale α x (y * Real.cos φ + z * Real.sin φ)

/-- Agreement of `erfcEReal (psiEReal α (x : EReal) y z φ)` with `psi α x y z φ` for finite
`x : ℝ`. -/
theorem erfcEReal_psiEReal_coe (α x y z φ : ℝ) :
    erfcEReal (psiEReal α (x : EReal) y z φ) = psi α x y z φ := rfl

/-- Closed-form $\Psi$-sum expression for $P_{\mathrm{e}}(i_{m_I, k} \mid \theta_e)$ in
Eq. (24). -/
noncomputable def qamIBitClosedForm (m_I m_Q k : ℕ) (d N₀ θ_e : ℝ) : ℝ :=
  (2 * ((m_I : ℝ) + (m_Q : ℝ)) * (2 : ℝ) ^ m_I * (2 : ℝ) ^ m_Q)⁻¹ *
    (((pBarZero k).map fun p₀ ↦
        ((jRangeZero p₀ m_I k).map fun j₀ ↦
          ((pOne k).map fun p₁ ↦
            ∑ q : Fin (2 ^ m_Q),
              (erfcEReal (psiEReal (d / Real.sqrt N₀) (deltaLowerOne m_I k p₁)
                (-(bitZeroPos m_I k p₀ j₀ : ℝ)) (pamLevel m_Q q : ℝ) θ_e) -
              erfcEReal (psiEReal (d / Real.sqrt N₀) (deltaUpperOne m_I k p₁)
                (-(bitZeroPos m_I k p₀ j₀ : ℝ)) (pamLevel m_Q q : ℝ) θ_e))).sum).sum).sum +
      ((pBarOne k).map fun p₁ ↦
        ((jRangeOne p₁ m_I k).map fun j₁ ↦
          ((pZero k).map fun p₀ ↦
            ∑ q : Fin (2 ^ m_Q),
              (erfcEReal (psiEReal (d / Real.sqrt N₀) (deltaLowerZero m_I k p₀)
                (-(bitOnePos m_I k p₁ j₁ : ℝ)) (pamLevel m_Q q : ℝ) θ_e) -
              erfcEReal (psiEReal (d / Real.sqrt N₀) (deltaUpperZero m_I k p₀)
                (-(bitOnePos m_I k p₁ j₁ : ℝ)) (pamLevel m_Q q : ℝ) θ_e))).sum).sum).sum)

/-- Closed-form $\Psi$-sum expression for $P_{\mathrm{e}}(q_{m_Q, k} \mid \theta_e)$ in
Eq. (25). -/
noncomputable def qamQBitClosedForm (m_I m_Q k : ℕ) (d N₀ θ_e : ℝ) : ℝ :=
  (2 * ((m_I : ℝ) + (m_Q : ℝ)) * (2 : ℝ) ^ m_I * (2 : ℝ) ^ m_Q)⁻¹ *
    (((pBarZero k).map fun p₀ ↦
        ((jRangeZero p₀ m_Q k).map fun j₀ ↦
          ((pOne k).map fun p₁ ↦
            ∑ i : Fin (2 ^ m_I),
              (erfcEReal (psiEReal (d / Real.sqrt N₀) (deltaLowerOne m_Q k p₁)
                (-(bitZeroPos m_Q k p₀ j₀ : ℝ)) (-(pamLevel m_I i : ℝ)) θ_e) -
              erfcEReal (psiEReal (d / Real.sqrt N₀) (deltaUpperOne m_Q k p₁)
                (-(bitZeroPos m_Q k p₀ j₀ : ℝ)) (-(pamLevel m_I i : ℝ)) θ_e))).sum).sum).sum +
      ((pBarOne k).map fun p₁ ↦
        ((jRangeOne p₁ m_Q k).map fun j₁ ↦
          ((pZero k).map fun p₀ ↦
            ∑ i : Fin (2 ^ m_I),
              (erfcEReal (psiEReal (d / Real.sqrt N₀) (deltaLowerZero m_Q k p₀)
                (-(bitOnePos m_Q k p₁ j₁ : ℝ)) (-(pamLevel m_I i : ℝ)) θ_e) -
              erfcEReal (psiEReal (d / Real.sqrt N₀) (deltaUpperZero m_Q k p₀)
                (-(bitOnePos m_Q k p₁ j₁ : ℝ)) (-(pamLevel m_I i : ℝ)) θ_e))).sum).sum).sum)

/-- Total closed-form conditional BER expression for rectangular $2^{m_I} \times 2^{m_Q}$ QAM
(Eq. (23)). -/
noncomputable def qamConditionalBerClosedForm (m_I m_Q : ℕ) (d N₀ θ_e : ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 m_I, qamIBitClosedForm m_I m_Q k d N₀ θ_e) +
    (∑ k ∈ Finset.Icc 1 m_Q, qamQBitClosedForm m_I m_Q k d N₀ θ_e)

private lemma measurableSet_inScaledIco_offset (l u : EReal) {d : ℝ} (hd : 0 < d) (c : ℝ) :
    MeasurableSet {n : ℝ | inScaledIco l u d (c + n)} := by
  cases l with
  | bot =>
    cases u with
    | bot =>
      have hemp : {n : ℝ | inScaledIco ⊥ (⊥ : EReal) d (c + n)} = ∅ := by
        ext n; simp [inScaledIco_def]
      rw [hemp]; exact MeasurableSet.empty
    | top =>
      have huniv : {n : ℝ | inScaledIco ⊥ (⊤ : EReal) d (c + n)} = univ := by
        ext n; simp [inScaledIco_def]
      rw [huniv]; exact MeasurableSet.univ
    | coe b =>
      have hset : {n : ℝ | inScaledIco ⊥ (b : EReal) d (c + n)} = Iio (b * d - c) := by
        ext n
        simp only [mem_ofPred_eq, inScaledIco_bot_coe hd, mem_Iio]
        constructor <;> intro h <;> linarith
      rw [hset]; exact measurableSet_Iio
  | top =>
    have hemp : {n : ℝ | inScaledIco (⊤ : EReal) u d (c + n)} = ∅ := by
      ext n; simp [inScaledIco_def]
    rw [hemp]; exact MeasurableSet.empty
  | coe a =>
    cases u with
    | bot =>
      have hemp : {n : ℝ | inScaledIco (a : EReal) (⊥ : EReal) d (c + n)} = ∅ := by
        ext n; simp [inScaledIco_def]
      rw [hemp]; exact MeasurableSet.empty
    | top =>
      have hset : {n : ℝ | inScaledIco (a : EReal) ⊤ d (c + n)} = Ici (a * d - c) := by
        ext n
        simp only [mem_ofPred_eq, inScaledIco_coe_top hd, mem_Ici]
        constructor <;> intro h <;> linarith
      rw [hset]; exact measurableSet_Ici
    | coe b =>
      have hset : {n : ℝ | inScaledIco (a : EReal) (b : EReal) d (c + n)} =
          Ico (a * d - c) (b * d - c) := by
        ext n
        simp only [mem_ofPred_eq, inScaledIco_coe_coe hd, mem_Ico]
        constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      rw [hset]; exact measurableSet_Ico

private lemma measurableSet_exists_inScaledIco_offset (L : List ℤ) (lo hi : ℤ → EReal)
    {d : ℝ} (hd : 0 < d) (c : ℝ) :
    MeasurableSet {n : ℝ | ∃ p ∈ L, inScaledIco (lo p) (hi p) d (c + n)} := by
  induction L with
  | nil =>
    have hemp : {n : ℝ | ∃ p ∈ ([] : List ℤ), inScaledIco (lo p) (hi p) d (c + n)} = ∅ := by
      ext n; simp
    rw [hemp]; exact MeasurableSet.empty
  | cons p ps ih =>
    have hunion :
        {n : ℝ | ∃ q ∈ p :: ps, inScaledIco (lo q) (hi q) d (c + n)} =
          {n : ℝ | inScaledIco (lo p) (hi p) d (c + n)} ∪
            {n : ℝ | ∃ q ∈ ps, inScaledIco (lo q) (hi q) d (c + n)} := by
      ext n
      simp only [List.mem_cons, exists_eq_or_imp, mem_ofPred_eq, mem_union]
    rw [hunion]
    exact (measurableSet_inScaledIco_offset (lo p) (hi p) hd c).union ih

private lemma measureReal_exists_inScaledIco_psi (L : List ℤ) (lo hi : ℤ → EReal)
    {d N₀ : ℝ} (hd : 0 < d) (hN : 0 < N₀) (y z φ : ℝ)
    (hbounds : ∀ p ∈ L, lo p ≤ hi p ∧ ¬ (lo p = ⊥ ∧ hi p = ⊤))
    (hdisj : L.Pairwise fun p₁ p₂ ↦
      Disjoint
        {r : ℝ | inScaledIco (lo p₁) (hi p₁) d r}
        {r : ℝ | inScaledIco (lo p₂) (hi p₂) d r}) :
    (pamNoiseMeasure N₀ hN.le).real
        {n : ℝ | ∃ p ∈ L, inScaledIco (lo p) (hi p) d
          (((-y) * Real.cos φ - z * Real.sin φ) * d + n)} =
      (L.map fun p ↦
        (erfcEReal (psiEReal (d / Real.sqrt N₀) (lo p) y z φ) -
          erfcEReal (psiEReal (d / Real.sqrt N₀) (hi p) y z φ)) / 2).sum := by
  induction L with
  | nil =>
    simp
  | cons p ps ih =>
    rw [List.pairwise_cons] at hdisj
    set s : ℝ := (-y) * Real.cos φ - z * Real.sin φ
    have hs_neg : -s = y * Real.cos φ + z * Real.sin φ := by simp only [s]; ring
    have hunion :
        {n : ℝ | ∃ q ∈ p :: ps, inScaledIco (lo q) (hi q) d (s * d + n)} =
          {n : ℝ | inScaledIco (lo p) (hi p) d (s * d + n)} ∪
            {n : ℝ | ∃ q ∈ ps, inScaledIco (lo q) (hi q) d (s * d + n)} := by
      ext n
      simp only [List.mem_cons, exists_eq_or_imp, mem_ofPred_eq, mem_union]
    have hset_disj :
        Disjoint
          {n : ℝ | inScaledIco (lo p) (hi p) d (s * d + n)}
          {n : ℝ | ∃ q ∈ ps, inScaledIco (lo q) (hi q) d (s * d + n)} := by
      rw [Set.disjoint_left]
      intro n hn1 ⟨q, hq, hn2⟩
      exact Set.disjoint_left.mp (hdisj.1 q hq) hn1 hn2
    have hm_enn :
        (pamNoiseMeasure N₀ hN.le)
          ({n : ℝ | inScaledIco (lo p) (hi p) d (s * d + n)} ∪
            {n : ℝ | ∃ q ∈ ps, inScaledIco (lo q) (hi q) d (s * d + n)}) =
        (pamNoiseMeasure N₀ hN.le) {n : ℝ | inScaledIco (lo p) (hi p) d (s * d + n)} +
          (pamNoiseMeasure N₀ hN.le)
            {n : ℝ | ∃ q ∈ ps, inScaledIco (lo q) (hi q) d (s * d + n)} :=
      MeasureTheory.measure_union hset_disj
        (measurableSet_exists_inScaledIco_offset ps lo hi hd (s * d))
    have huniv_ne_top : (pamNoiseMeasure N₀ hN.le) Set.univ ≠ ⊤ := by
      rw [pamNoiseMeasure_def]
      have h1_real : (gaussianReal 0 ⟨N₀ / 2, by positivity⟩).real (Iio 0) = 1 / 2 := by
        rw [gaussianReal_Iio_eq_erfc hN, zero_div, TauCeti.Real.erfc_zero]
        norm_num
      have h2_real : (gaussianReal 0 ⟨N₀ / 2, by positivity⟩).real (Ici 0) = 1 / 2 := by
        rw [gaussianReal_Ici_eq_erfc hN, zero_div, TauCeti.Real.erfc_zero]
      have h1_top : (gaussianReal 0 ⟨N₀ / 2, by positivity⟩) (Iio 0) ≠ ⊤ := by
        intro htop
        rw [MeasureTheory.Measure.real, htop, ENNReal.toReal_top] at h1_real
        norm_num at h1_real
      have h2_top : (gaussianReal 0 ⟨N₀ / 2, by positivity⟩) (Ici 0) ≠ ⊤ := by
        intro htop
        rw [MeasureTheory.Measure.real, htop, ENNReal.toReal_top] at h2_real
        norm_num at h2_real
      have huniv_eq : (Set.univ : Set ℝ) = Iio 0 ∪ Ici 0 := Set.Iio_union_Ici.symm
      rw [huniv_eq]
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h1_top, h2_top⟩)
        (MeasureTheory.measure_union_le _ _)
    have hne1 :
        (pamNoiseMeasure N₀ hN.le) {n : ℝ | inScaledIco (lo p) (hi p) d (s * d + n)} ≠ ⊤ :=
      ne_top_of_le_ne_top huniv_ne_top (MeasureTheory.measure_mono (Set.subset_univ _))
    have hne2 :
        (pamNoiseMeasure N₀ hN.le)
          {n : ℝ | ∃ q ∈ ps, inScaledIco (lo q) (hi q) d (s * d + n)} ≠ ⊤ :=
      ne_top_of_le_ne_top huniv_ne_top (MeasureTheory.measure_mono (Set.subset_univ _))
    have hm :
        (pamNoiseMeasure N₀ hN.le).real
          ({n : ℝ | inScaledIco (lo p) (hi p) d (s * d + n)} ∪
            {n : ℝ | ∃ q ∈ ps, inScaledIco (lo q) (hi q) d (s * d + n)}) =
        (pamNoiseMeasure N₀ hN.le).real {n : ℝ | inScaledIco (lo p) (hi p) d (s * d + n)} +
          (pamNoiseMeasure N₀ hN.le).real
            {n : ℝ | ∃ q ∈ ps, inScaledIco (lo q) (hi q) d (s * d + n)} := by
      simp only [MeasureTheory.Measure.real, hm_enn, ENNReal.toReal_add hne1 hne2]
    obtain ⟨hlu, hne⟩ := hbounds p List.mem_cons_self
    have hhead :
        (pamNoiseMeasure N₀ hN.le).real {n : ℝ | inScaledIco (lo p) (hi p) d (s * d + n)} =
          (erfcEReal (psiEReal (d / Real.sqrt N₀) (lo p) y z φ) -
            erfcEReal (psiEReal (d / Real.sqrt N₀) (hi p) y z φ)) / 2 := by
      rw [pamNoiseMeasure_def, gaussianReal_interval_eq_erfcEReal hN hd hlu hne, psiEReal, hs_neg]
      rfl
    rw [hunion, hm, hhead,
      ih (fun q hq ↦ hbounds q (List.mem_cons_of_mem p hq)) hdisj.2, List.map_cons, List.sum_cons]

private lemma finset_univ_filter_sum_eq_list' {n : ℕ} (P : Fin n → Bool) (f : Fin n → ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i ↦ P i = true), f i) =
      (((List.finRange n).filter P).map f).sum := by
  change ((Finset.univ.filter (fun i : Fin n ↦ P i = true)).val.map f).sum = _
  have hval : (Finset.univ.filter (fun i : Fin n ↦ P i = true)).val =
      (((List.finRange n).filter P : List (Fin n)) : Multiset (Fin n)) := by
    rw [Finset.filter_val, Fin.univ_def]
    simp [Multiset.filter_coe]
  rw [hval, Multiset.map_coe, Multiset.sum_coe]

private lemma list_sum_flatMap' {α : Type*} (L : List α) (f : α → List ℝ) :
    (L.flatMap f).sum = (L.map fun a ↦ (f a).sum).sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp [ih]

private lemma triple_list_sum_div_two' {α β γ : Type*}
    (L₁ : List α) (L₂ : α → List β) (L₃ : α → β → List γ) (f : α → β → γ → ℝ) :
    (L₁.map fun a ↦ ((L₂ a).map fun b ↦ ((L₃ a b).map fun c ↦ f a b c / 2).sum).sum).sum =
      (L₁.map fun a ↦ ((L₂ a).map fun b ↦ ((L₃ a b).map fun c ↦ f a b c).sum).sum).sum / 2 := by
  have h1 : ∀ (L : List γ) (g : γ → ℝ), (L.map fun c ↦ g c / 2).sum = (L.map g).sum / 2 := by
    intro L g; induction L with | nil => simp | cons x xs ih => simp [ih, add_div]
  have h2 : ∀ (L : List β) (g : β → ℝ), (L.map fun b ↦ g b / 2).sum = (L.map g).sum / 2 := by
    intro L g; induction L with | nil => simp | cons x xs ih => simp [ih, add_div]
  have h3 : ∀ (L : List α) (g : α → ℝ), (L.map fun a ↦ g a / 2).sum = (L.map g).sum / 2 := by
    intro L g; induction L with | nil => simp | cons x xs ih => simp [ih, add_div]
  simp only [h1, h2, h3]

private lemma list_map_sum_finset {α : Type*} (L : List α) {ι : Type*} (S : Finset ι)
    (f : α → ι → ℝ) :
    (L.map fun a ↦ ∑ q ∈ S, f a q).sum = ∑ q ∈ S, (L.map fun a ↦ f a q).sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp [ih, Finset.sum_add_distrib]

/-- **Main Theorem 1 of Section III (Eq. (24))**: Conditional BER contribution
$P_{\mathrm{e}}(i_{m_I, k} \mid \theta_e)$ of the `k`-th I-channel bit in rectangular
$2^{m_I} \times 2^{m_Q}$ QAM given phase noise $\theta_e$. -/
theorem qamIBitBerContribution_eq_closedForm {m_I m_Q k : ℕ} (hk1 : 1 ≤ k) (hkI : k ≤ m_I)
    {d N₀ : ℝ} (hd : 0 < d) (hN : 0 < N₀) (θ_e : ℝ) :
    qamIBitBerContribution m_I m_Q k hk1 hkI d N₀ θ_e hN.le =
      qamIBitClosedForm m_I m_Q k d N₀ θ_e := by
  simp only [qamIBitBerContribution]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin (2 ^ m_I) ↦ bitSequence m_I k hk1 hkI i = true)]
  have htrue_sum :
      (∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ m_I) ↦ bitSequence m_I k hk1 hkI i = true),
        ∑ q : Fin (2 ^ m_Q),
          (pamNoiseMeasure N₀ hN.le).real (qamIBitErrorEvent m_I m_Q k hk1 hkI d θ_e i q)) =
      ((pBarOne k).map fun p₁ ↦
        ((jRangeOne p₁ m_I k).map fun j₁ ↦
          ((pZero k).map fun p₀ ↦
            ∑ q : Fin (2 ^ m_Q),
              (erfcEReal (psiEReal (d / Real.sqrt N₀) (deltaLowerZero m_I k p₀)
                (-(bitOnePos m_I k p₁ j₁ : ℝ)) (pamLevel m_Q q : ℝ) θ_e) -
              erfcEReal (psiEReal (d / Real.sqrt N₀) (deltaUpperZero m_I k p₀)
                (-(bitOnePos m_I k p₁ j₁ : ℝ)) (pamLevel m_Q q : ℝ) θ_e)) / 2).sum).sum).sum := by
    have hcongr :
        (∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ m_I) ↦ bitSequence m_I k hk1 hkI i = true),
          ∑ q : Fin (2 ^ m_Q),
            (pamNoiseMeasure N₀ hN.le).real (qamIBitErrorEvent m_I m_Q k hk1 hkI d θ_e i q)) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ m_I) ↦ bitSequence m_I k hk1 hkI i = true),
          ∑ q : Fin (2 ^ m_Q),
            (pamNoiseMeasure N₀ hN.le).real
              {n : ℝ | inBitZeroRegion m_I k d
                (((-(-(pamLevel m_I i : ℝ))) * Real.cos θ_e -
                  (pamLevel m_Q q : ℝ) * Real.sin θ_e) * d + n)}) := by
      refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.mem_filter] at hi
      simp only [qamIBitErrorEvent, hi.2, ↓reduceIte, qamReceivedI]
      congr 2; ext n
      have harg :
          (pamLevel m_I i : ℝ) * d * Real.cos θ_e - (pamLevel m_Q q : ℝ) * d * Real.sin θ_e + n =
          (((-(-(pamLevel m_I i : ℝ))) * Real.cos θ_e -
            (pamLevel m_Q q : ℝ) * Real.sin θ_e) * d + n) := by
        ring
      rw [harg]
    rw [hcongr, finset_univ_filter_sum_eq_list'
      (fun i : Fin (2 ^ m_I) ↦ bitSequence m_I k hk1 hkI i) _]
    have hmap :
        (((List.finRange (2 ^ m_I)).filter (fun i ↦ bitSequence m_I k hk1 hkI i)).map
          (fun i ↦ ∑ q : Fin (2 ^ m_Q),
            (pamNoiseMeasure N₀ hN.le).real
              {n : ℝ | inBitZeroRegion m_I k d
                (((-(-(pamLevel m_I i : ℝ))) * Real.cos θ_e -
                  (pamLevel m_Q q : ℝ) * Real.sin θ_e) * d + n)})) =
        ((((List.finRange (2 ^ m_I)).filter (fun i ↦ bitSequence m_I k hk1 hkI i)).map
          (pamLevel m_I)).map fun s : ℤ ↦
            ∑ q : Fin (2 ^ m_Q),
              (pamNoiseMeasure N₀ hN.le).real
                {n : ℝ | inBitZeroRegion m_I k d
                  (((-(-(s : ℝ))) * Real.cos θ_e -
                    (pamLevel m_Q q : ℝ) * Real.sin θ_e) * d + n)}) := by
      rw [List.map_map]; rfl
    rw [hmap, ← bitOnePos_eq_filter_pamLevel hk1 hkI, List.map_flatMap, list_sum_flatMap']
    congr 1
    refine List.map_congr_left fun p₁ _ ↦ ?_
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun j₁ _ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [list_map_sum_finset]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    exact measureReal_exists_inScaledIco_psi (pZero k) (deltaLowerZero m_I k) (deltaUpperZero m_I k)
      hd hN (-(bitOnePos m_I k p₁ j₁ : ℝ)) (pamLevel m_Q q : ℝ) θ_e
      (fun p₀ hp₀ ↦ deltaZero_bounds hk1 hkI hp₀)
      (inBitZeroRegion_pairwise_disjoint hk1 hkI hd)
  have hfalse_sum :
      (∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ m_I) ↦ ¬ bitSequence m_I k hk1 hkI i = true),
        ∑ q : Fin (2 ^ m_Q),
          (pamNoiseMeasure N₀ hN.le).real (qamIBitErrorEvent m_I m_Q k hk1 hkI d θ_e i q)) =
      ((pBarZero k).map fun p₀ ↦
        ((jRangeZero p₀ m_I k).map fun j₀ ↦
          ((pOne k).map fun p₁ ↦
            ∑ q : Fin (2 ^ m_Q),
              (erfcEReal (psiEReal (d / Real.sqrt N₀) (deltaLowerOne m_I k p₁)
                (-(bitZeroPos m_I k p₀ j₀ : ℝ)) (pamLevel m_Q q : ℝ) θ_e) -
              erfcEReal (psiEReal (d / Real.sqrt N₀) (deltaUpperOne m_I k p₁)
                (-(bitZeroPos m_I k p₀ j₀ : ℝ)) (pamLevel m_Q q : ℝ) θ_e)) / 2).sum).sum).sum := by
    have hcongr :
        (∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ m_I) ↦ ¬ bitSequence m_I k hk1 hkI i = true),
          ∑ q : Fin (2 ^ m_Q),
            (pamNoiseMeasure N₀ hN.le).real (qamIBitErrorEvent m_I m_Q k hk1 hkI d θ_e i q)) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ m_I) ↦ (!bitSequence m_I k hk1 hkI i) = true),
          ∑ q : Fin (2 ^ m_Q),
            (pamNoiseMeasure N₀ hN.le).real
              {n : ℝ | inBitOneRegion m_I k d
                (((-(-(pamLevel m_I i : ℝ))) * Real.cos θ_e -
                  (pamLevel m_Q q : ℝ) * Real.sin θ_e) * d + n)}) := by
      refine Finset.sum_congr (by ext i; simp) fun i hi ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.mem_filter] at hi
      simp only [Bool.not_eq_true'] at hi
      simp only [qamIBitErrorEvent, hi.2, Bool.false_eq_true, ↓reduceIte, qamReceivedI]
      congr 2; ext n
      have harg :
          (pamLevel m_I i : ℝ) * d * Real.cos θ_e - (pamLevel m_Q q : ℝ) * d * Real.sin θ_e + n =
          (((-(-(pamLevel m_I i : ℝ))) * Real.cos θ_e -
            (pamLevel m_Q q : ℝ) * Real.sin θ_e) * d + n) := by
        ring
      rw [harg]
    rw [hcongr, finset_univ_filter_sum_eq_list'
      (fun i : Fin (2 ^ m_I) ↦ !bitSequence m_I k hk1 hkI i) _]
    have hmap :
        (((List.finRange (2 ^ m_I)).filter (fun i ↦ !bitSequence m_I k hk1 hkI i)).map
          (fun i ↦ ∑ q : Fin (2 ^ m_Q),
            (pamNoiseMeasure N₀ hN.le).real
              {n : ℝ | inBitOneRegion m_I k d
                (((-(-(pamLevel m_I i : ℝ))) * Real.cos θ_e -
                  (pamLevel m_Q q : ℝ) * Real.sin θ_e) * d + n)})) =
        ((((List.finRange (2 ^ m_I)).filter (fun i ↦ !bitSequence m_I k hk1 hkI i)).map
          (pamLevel m_I)).map fun s : ℤ ↦
            ∑ q : Fin (2 ^ m_Q),
              (pamNoiseMeasure N₀ hN.le).real
                {n : ℝ | inBitOneRegion m_I k d
                  (((-(-(s : ℝ))) * Real.cos θ_e -
                    (pamLevel m_Q q : ℝ) * Real.sin θ_e) * d + n)}) := by
      rw [List.map_map]; rfl
    rw [hmap, ← bitZeroPos_eq_filter_pamLevel hk1 hkI, List.map_flatMap, list_sum_flatMap']
    congr 1
    refine List.map_congr_left fun p₀ _ ↦ ?_
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun j₀ _ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [list_map_sum_finset]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    exact measureReal_exists_inScaledIco_psi (pOne k) (deltaLowerOne m_I k) (deltaUpperOne m_I k)
      hd hN (-(bitZeroPos m_I k p₀ j₀ : ℝ)) (pamLevel m_Q q : ℝ) θ_e
      (fun p₁ hp₁ ↦ deltaOne_bounds hk1 hkI hp₁)
      (inBitOneRegion_pairwise_disjoint hk1 hkI hd)
  have hhalf_sum : ∀ (S : Finset (Fin (2 ^ m_Q))) (f : Fin (2 ^ m_Q) → ℝ),
      (∑ q ∈ S, f q / 2) = (∑ q ∈ S, f q) / 2 := fun S f ↦ (Finset.sum_div S f 2).symm
  rw [htrue_sum, hfalse_sum]
  simp only [hhalf_sum]
  rw [triple_list_sum_div_two', triple_list_sum_div_two']
  simp only [qamIBitClosedForm, div_eq_mul_inv, mul_inv]
  ring

/-- **Main Theorem 2 of Section III (Eq. (25))**: Conditional BER contribution
$P_{\mathrm{e}}(q_{m_Q, k} \mid \theta_e)$ of the `k`-th Q-channel bit in rectangular
$2^{m_I} \times 2^{m_Q}$ QAM given phase noise $\theta_e$. -/
theorem qamQBitBerContribution_eq_closedForm {m_I m_Q k : ℕ} (hk1 : 1 ≤ k) (hkQ : k ≤ m_Q)
    {d N₀ : ℝ} (hd : 0 < d) (hN : 0 < N₀) (θ_e : ℝ) :
    qamQBitBerContribution m_I m_Q k hk1 hkQ d N₀ θ_e hN.le =
      qamQBitClosedForm m_I m_Q k d N₀ θ_e := by
  simp only [qamQBitBerContribution]
  rw [Finset.sum_comm, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun q : Fin (2 ^ m_Q) ↦ bitSequence m_Q k hk1 hkQ q = true)]
  have htrue_sum :
      (∑ q ∈ Finset.univ.filter (fun q : Fin (2 ^ m_Q) ↦ bitSequence m_Q k hk1 hkQ q = true),
        ∑ i : Fin (2 ^ m_I),
          (pamNoiseMeasure N₀ hN.le).real (qamQBitErrorEvent m_I m_Q k hk1 hkQ d θ_e i q)) =
      ((pBarOne k).map fun p₁ ↦
        ((jRangeOne p₁ m_Q k).map fun j₁ ↦
          ((pZero k).map fun p₀ ↦
            ∑ i : Fin (2 ^ m_I),
              (erfcEReal (psiEReal (d / Real.sqrt N₀) (deltaLowerZero m_Q k p₀)
                (-(bitOnePos m_Q k p₁ j₁ : ℝ)) (-(pamLevel m_I i : ℝ)) θ_e) -
              erfcEReal (psiEReal (d / Real.sqrt N₀) (deltaUpperZero m_Q k p₀)
                (-(bitOnePos m_Q k p₁ j₁ : ℝ))
                (-(pamLevel m_I i : ℝ)) θ_e)) / 2).sum).sum).sum := by
    have hcongr :
        (∑ q ∈ Finset.univ.filter (fun q : Fin (2 ^ m_Q) ↦ bitSequence m_Q k hk1 hkQ q = true),
          ∑ i : Fin (2 ^ m_I),
            (pamNoiseMeasure N₀ hN.le).real (qamQBitErrorEvent m_I m_Q k hk1 hkQ d θ_e i q)) =
        (∑ q ∈ Finset.univ.filter (fun q : Fin (2 ^ m_Q) ↦ bitSequence m_Q k hk1 hkQ q = true),
          ∑ i : Fin (2 ^ m_I),
            (pamNoiseMeasure N₀ hN.le).real
              {n : ℝ | inBitZeroRegion m_Q k d
                (((-(-(pamLevel m_Q q : ℝ))) * Real.cos θ_e -
                  (-(pamLevel m_I i : ℝ)) * Real.sin θ_e) * d + n)}) := by
      refine Finset.sum_congr rfl fun q hq ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mem_filter] at hq
      simp only [qamQBitErrorEvent, hq.2, ↓reduceIte, qamReceivedQ]
      congr 2; ext n
      have harg :
          (pamLevel m_I i : ℝ) * d * Real.sin θ_e + (pamLevel m_Q q : ℝ) * d * Real.cos θ_e + n =
          (((-(-(pamLevel m_Q q : ℝ))) * Real.cos θ_e -
            (-(pamLevel m_I i : ℝ)) * Real.sin θ_e) * d + n) := by
        ring
      rw [harg]
    rw [hcongr, finset_univ_filter_sum_eq_list'
      (fun q : Fin (2 ^ m_Q) ↦ bitSequence m_Q k hk1 hkQ q) _]
    have hmap :
        (((List.finRange (2 ^ m_Q)).filter (fun q ↦ bitSequence m_Q k hk1 hkQ q)).map
          (fun q ↦ ∑ i : Fin (2 ^ m_I),
            (pamNoiseMeasure N₀ hN.le).real
              {n : ℝ | inBitZeroRegion m_Q k d
                (((-(-(pamLevel m_Q q : ℝ))) * Real.cos θ_e -
                  (-(pamLevel m_I i : ℝ)) * Real.sin θ_e) * d + n)})) =
        ((((List.finRange (2 ^ m_Q)).filter (fun q ↦ bitSequence m_Q k hk1 hkQ q)).map
          (pamLevel m_Q)).map fun s : ℤ ↦
            ∑ i : Fin (2 ^ m_I),
              (pamNoiseMeasure N₀ hN.le).real
                {n : ℝ | inBitZeroRegion m_Q k d
                  (((-(-(s : ℝ))) * Real.cos θ_e -
                    (-(pamLevel m_I i : ℝ)) * Real.sin θ_e) * d + n)}) := by
      rw [List.map_map]; rfl
    rw [hmap, ← bitOnePos_eq_filter_pamLevel hk1 hkQ, List.map_flatMap, list_sum_flatMap']
    congr 1
    refine List.map_congr_left fun p₁ _ ↦ ?_
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun j₁ _ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [list_map_sum_finset]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact measureReal_exists_inScaledIco_psi (pZero k) (deltaLowerZero m_Q k) (deltaUpperZero m_Q k)
      hd hN (-(bitOnePos m_Q k p₁ j₁ : ℝ)) (-(pamLevel m_I i : ℝ)) θ_e
      (fun p₀ hp₀ ↦ deltaZero_bounds hk1 hkQ hp₀)
      (inBitZeroRegion_pairwise_disjoint hk1 hkQ hd)
  have hfalse_sum :
      (∑ q ∈ Finset.univ.filter (fun q : Fin (2 ^ m_Q) ↦ ¬ bitSequence m_Q k hk1 hkQ q = true),
        ∑ i : Fin (2 ^ m_I),
          (pamNoiseMeasure N₀ hN.le).real (qamQBitErrorEvent m_I m_Q k hk1 hkQ d θ_e i q)) =
      ((pBarZero k).map fun p₀ ↦
        ((jRangeZero p₀ m_Q k).map fun j₀ ↦
          ((pOne k).map fun p₁ ↦
            ∑ i : Fin (2 ^ m_I),
              (erfcEReal (psiEReal (d / Real.sqrt N₀) (deltaLowerOne m_Q k p₁)
                (-(bitZeroPos m_Q k p₀ j₀ : ℝ)) (-(pamLevel m_I i : ℝ)) θ_e) -
              erfcEReal (psiEReal (d / Real.sqrt N₀) (deltaUpperOne m_Q k p₁)
                (-(bitZeroPos m_Q k p₀ j₀ : ℝ))
                (-(pamLevel m_I i : ℝ)) θ_e)) / 2).sum).sum).sum := by
    have hcongr :
        (∑ q ∈ Finset.univ.filter (fun q : Fin (2 ^ m_Q) ↦ ¬ bitSequence m_Q k hk1 hkQ q = true),
          ∑ i : Fin (2 ^ m_I),
            (pamNoiseMeasure N₀ hN.le).real (qamQBitErrorEvent m_I m_Q k hk1 hkQ d θ_e i q)) =
        (∑ q ∈ Finset.univ.filter (fun q : Fin (2 ^ m_Q) ↦ (!bitSequence m_Q k hk1 hkQ q) = true),
          ∑ i : Fin (2 ^ m_I),
            (pamNoiseMeasure N₀ hN.le).real
              {n : ℝ | inBitOneRegion m_Q k d
                (((-(-(pamLevel m_Q q : ℝ))) * Real.cos θ_e -
                  (-(pamLevel m_I i : ℝ)) * Real.sin θ_e) * d + n)}) := by
      refine Finset.sum_congr (by ext q; simp) fun q hq ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mem_filter] at hq
      simp only [Bool.not_eq_true'] at hq
      simp only [qamQBitErrorEvent, hq.2, Bool.false_eq_true, ↓reduceIte, qamReceivedQ]
      congr 2; ext n
      have harg :
          (pamLevel m_I i : ℝ) * d * Real.sin θ_e + (pamLevel m_Q q : ℝ) * d * Real.cos θ_e + n =
          (((-(-(pamLevel m_Q q : ℝ))) * Real.cos θ_e -
            (-(pamLevel m_I i : ℝ)) * Real.sin θ_e) * d + n) := by
        ring
      rw [harg]
    rw [hcongr, finset_univ_filter_sum_eq_list'
      (fun q : Fin (2 ^ m_Q) ↦ !bitSequence m_Q k hk1 hkQ q) _]
    have hmap :
        (((List.finRange (2 ^ m_Q)).filter (fun q ↦ !bitSequence m_Q k hk1 hkQ q)).map
          (fun q ↦ ∑ i : Fin (2 ^ m_I),
            (pamNoiseMeasure N₀ hN.le).real
              {n : ℝ | inBitOneRegion m_Q k d
                (((-(-(pamLevel m_Q q : ℝ))) * Real.cos θ_e -
                  (-(pamLevel m_I i : ℝ)) * Real.sin θ_e) * d + n)})) =
        ((((List.finRange (2 ^ m_Q)).filter (fun q ↦ !bitSequence m_Q k hk1 hkQ q)).map
          (pamLevel m_Q)).map fun s : ℤ ↦
            ∑ i : Fin (2 ^ m_I),
              (pamNoiseMeasure N₀ hN.le).real
                {n : ℝ | inBitOneRegion m_Q k d
                  (((-(-(s : ℝ))) * Real.cos θ_e -
                    (-(pamLevel m_I i : ℝ)) * Real.sin θ_e) * d + n)}) := by
      rw [List.map_map]; rfl
    rw [hmap, ← bitZeroPos_eq_filter_pamLevel hk1 hkQ, List.map_flatMap, list_sum_flatMap']
    congr 1
    refine List.map_congr_left fun p₀ _ ↦ ?_
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun j₀ _ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [list_map_sum_finset]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact measureReal_exists_inScaledIco_psi (pOne k) (deltaLowerOne m_Q k) (deltaUpperOne m_Q k)
      hd hN (-(bitZeroPos m_Q k p₀ j₀ : ℝ)) (-(pamLevel m_I i : ℝ)) θ_e
      (fun p₁ hp₁ ↦ deltaOne_bounds hk1 hkQ hp₁)
      (inBitOneRegion_pairwise_disjoint hk1 hkQ hd)
  have hhalf_sum : ∀ (S : Finset (Fin (2 ^ m_I))) (f : Fin (2 ^ m_I) → ℝ),
      (∑ i ∈ S, f i / 2) = (∑ i ∈ S, f i) / 2 := fun S f ↦ (Finset.sum_div S f 2).symm
  rw [htrue_sum, hfalse_sum]
  simp only [hhalf_sum]
  rw [triple_list_sum_div_two', triple_list_sum_div_two']
  simp only [qamQBitClosedForm, div_eq_mul_inv, mul_inv]
  ring

/-- **Main Theorem 3 of Section III (Eq. (23))**: Total conditional BER
$P_{\mathrm{QAM}}(\theta_e)$ of rectangular $2^{m_I} \times 2^{m_Q}$ QAM conditioned on phase
noise $\theta_e$ equals `qamConditionalBerClosedForm m_I m_Q d N₀ θ_e`. -/
theorem qamConditionalBer_eq_closedForm (m_I m_Q : ℕ) {d N₀ : ℝ} (hd : 0 < d) (hN : 0 < N₀)
    (θ_e : ℝ) :
    qamConditionalBer m_I m_Q d N₀ θ_e hN.le = qamConditionalBerClosedForm m_I m_Q d N₀ θ_e := by
  simp only [qamConditionalBer, qamConditionalBerClosedForm]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    simp [hk, qamIBitBerContribution_eq_closedForm hk.1 hk.2 hd hN θ_e]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    simp [hk, qamQBitBerContribution_eq_closedForm hk.1 hk.2 hd hN θ_e]

/-! ### Zero-phase-noise square QAM equivalence and 4-QAM specialization -/

/-- Under zero phase noise ($\theta_e = 0$), the conditional BER of square $2^K \times 2^K$ QAM
equals the AWGN BER of $2^K$-PAM with the same half-distance $d$. -/
theorem squareQamConditionalBer_zero_eq_pamBer (K : ℕ) {d N₀ : ℝ} (hN : 0 ≤ N₀) :
    qamConditionalBer K K d N₀ 0 hN = pamBer K d N₀ hN := by
  have hI : ∀ k (hk1 : 1 ≤ k) (hkK : k ≤ K),
      qamIBitBerContribution K K k hk1 hkK d N₀ 0 hN =
        pamBitBerContribution K k hk1 hkK d N₀ hN / 2 := by
    intro k hk1 hkK
    have hterm : ∀ i q,
        qamIBitErrorEvent K K k hk1 hkK d 0 i q = pamBitErrorEvent K k hk1 hkK d i := by
      intro i q
      simp only [qamIBitErrorEvent, pamBitErrorEvent_def, qamReceivedI, pamReceived_def,
        Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero]
    simp only [qamIBitBerContribution, pamBitBerContribution_def, hterm, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
      Nat.cast_pow, Nat.cast_ofNat]
    have h2K_ne : (2 : ℝ) ^ K ≠ 0 := pow_ne_zero K (by norm_num)
    have hK_ne : (K : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (le_trans hk1 hkK)
      linarith
    field_simp [h2K_ne, hK_ne]
    ring
  have hQ : ∀ k (hk1 : 1 ≤ k) (hkK : k ≤ K),
      qamQBitBerContribution K K k hk1 hkK d N₀ 0 hN =
        pamBitBerContribution K k hk1 hkK d N₀ hN / 2 := by
    intro k hk1 hkK
    have hterm : ∀ q i,
        qamQBitErrorEvent K K k hk1 hkK d 0 i q = pamBitErrorEvent K k hk1 hkK d q := by
      intro q i
      simp only [qamQBitErrorEvent, pamBitErrorEvent_def, qamReceivedQ, pamReceived_def,
        Real.cos_zero, Real.sin_zero, mul_one, mul_zero, zero_add]
    simp only [qamQBitBerContribution, pamBitBerContribution_def]
    rw [Finset.sum_comm]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, Nat.cast_pow, Nat.cast_ofNat]
    have h2K_ne : (2 : ℝ) ^ K ≠ 0 := pow_ne_zero K (by norm_num)
    have hK_ne : (K : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (le_trans hk1 hkK)
      linarith
    field_simp [h2K_ne, hK_ne]
    ring
  simp only [qamConditionalBer, pamBer_def]
  have hsum :
      (∑ k ∈ Finset.Icc 1 K,
        if hk : 1 ≤ k ∧ k ≤ K then qamIBitBerContribution K K k hk.1 hk.2 d N₀ 0 hN else 0) +
      (∑ k ∈ Finset.Icc 1 K,
        if hk : 1 ≤ k ∧ k ≤ K then qamQBitBerContribution K K k hk.1 hk.2 d N₀ 0 hN else 0) =
      ∑ k ∈ Finset.Icc 1 K,
        (if hk : 1 ≤ k ∧ k ≤ K then pamBitBerContribution K k hk.1 hk.2 d N₀ hN else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    simp [hk, hI k hk.1 hk.2, hQ k hk.1 hk.2, add_halves]
  exact hsum

private lemma sum_fin_two_pow_one (f : Fin (2 ^ 1) → ℝ) :
    (∑ x : Fin (2 ^ 1), f x) = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  change (∑ x : Fin 2, f x) = _
  rw [Fin.sum_univ_two]
  rfl

/-- Explicit closed-form conditional BER of $4$-QAM ($m_I = m_Q = 1$, $2 \times 2$ QAM) under
arbitrary phase noise $\theta_e$:
$P_{\mathrm{QAM}}(\theta_e) = \frac{1}{4}\bigl(\mathrm{erfc}((d/\sqrt{N_0})(\cos\theta_e$
$+ \sin\theta_e)) + \mathrm{erfc}((d/\sqrt{N_0})(\cos\theta_e - \sin\theta_e))\bigr)$. -/
theorem qamConditionalBer_two_two {d N₀ : ℝ} (hd : 0 < d) (hN : 0 < N₀) (θ_e : ℝ) :
    qamConditionalBer 1 1 d N₀ θ_e hN.le =
      (TauCeti.Real.erfc (d / Real.sqrt N₀ * (Real.cos θ_e + Real.sin θ_e)) +
        TauCeti.Real.erfc (d / Real.sqrt N₀ * (Real.cos θ_e - Real.sin θ_e))) / 4 := by
  rw [qamConditionalBer_eq_closedForm 1 1 hd hN θ_e]
  have h1 :
      TauCeti.Real.erfc (d * (Real.sqrt N₀)⁻¹ * (-Real.cos θ_e + Real.sin θ_e)) =
        2 - TauCeti.Real.erfc (d * (Real.sqrt N₀)⁻¹ * (Real.cos θ_e - Real.sin θ_e)) := by
    have hneg : d * (Real.sqrt N₀)⁻¹ * (-Real.cos θ_e + Real.sin θ_e) =
        -(d * (Real.sqrt N₀)⁻¹ * (Real.cos θ_e - Real.sin θ_e)) := by ring
    rw [hneg, TauCeti.Real.erfc_neg]
  have h2 :
      TauCeti.Real.erfc (d * (Real.sqrt N₀)⁻¹ * (-Real.cos θ_e - Real.sin θ_e)) =
        2 - TauCeti.Real.erfc (d * (Real.sqrt N₀)⁻¹ * (Real.cos θ_e + Real.sin θ_e)) := by
    have hneg : d * (Real.sqrt N₀)⁻¹ * (-Real.cos θ_e - Real.sin θ_e) =
        -(d * (Real.sqrt N₀)⁻¹ * (Real.cos θ_e + Real.sin θ_e)) := by ring
    rw [hneg, TauCeti.Real.erfc_neg]
  simp only [qamConditionalBerClosedForm, qamIBitClosedForm, qamQBitClosedForm,
    Finset.Icc_self, Finset.sum_singleton, pBarZero_one, pBarOne_one, pZero_one, pOne_one,
    jRangeZero_one_one, jRangeOne_one_one, bitZeroPos_one_one, bitOnePos_one_one,
    deltaLowerOne_one_one, deltaUpperOne_one_one, deltaLowerZero_one_one, deltaUpperZero_one_one,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one,
    Int.cast_neg, neg_neg, sum_fin_two_pow_one, pamLevel_def, Nat.cast_zero, Nat.cast_one,
    psiEReal, erealShiftScale_bot, erealShiftScale_top, erfcEReal_bot, erfcEReal_top]
  rw [← EReal.coe_zero]
  simp only [erealShiftScale_coe, erfcEReal_coe]
  norm_num [h1, h2, div_eq_mul_inv]
  have h2' :
      TauCeti.Real.erfc (d * (Real.sqrt N₀)⁻¹ * (-Real.cos θ_e + -Real.sin θ_e)) =
        2 - TauCeti.Real.erfc (d * (Real.sqrt N₀)⁻¹ * (Real.cos θ_e + Real.sin θ_e)) := by
    have hneg : d * (Real.sqrt N₀)⁻¹ * (-Real.cos θ_e + -Real.sin θ_e) =
        -(d * (Real.sqrt N₀)⁻¹ * (Real.cos θ_e + Real.sin θ_e)) := by ring
    rw [hneg, TauCeti.Real.erfc_neg]
  have h3' :
      TauCeti.Real.erfc (d * (Real.sqrt N₀)⁻¹ * (Real.cos θ_e + -Real.sin θ_e)) =
        TauCeti.Real.erfc (d * (Real.sqrt N₀)⁻¹ * (Real.cos θ_e - Real.sin θ_e)) := by
    ring_nf
  rw [h2', h3']
  ring

end Papers.arxiv_2012_03422
