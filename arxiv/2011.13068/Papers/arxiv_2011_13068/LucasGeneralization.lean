module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Patrick Moss and Tom Ward,
"Fibonacci along even powers is (almost) realizable", arXiv:2011.13068 (v1),
https://arxiv.org/abs/2011.13068 (published in Fibonacci Quarterly 60 (2022),
no. 1, 40-47). Original paper copyright (c) 2020 Patrick Moss and Tom Ward,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2011_13068.Realizability

import Mathlib.Data.Nat.Choose.Dvd

/-!
# Generalizations to Integer Lucas Sequences and Companion Sequences

This module formalizes Section 4, Remark (2) and proves the concluding Conjecture unconditionally
in Patrick Moss and Tom Ward, *Fibonacci along even powers is (almost) realizable*
(`arXiv:2011.13068v1`, https://arxiv.org/abs/2011.13068), under standard Lean axioms.

For arbitrary integer parameters $P, Q \in \mathbb{Z}$, we define the companion Lucas sequence
$V_n(P, Q)$ (`lucasCompanionInt`), establish the rational generating-function identities for
$U_n(P, Q)$ (`lucasSeqInt`) and $V_n(P, Q)$ in $\mathbb{Z}[\![X]\!]$, prove that $V_n(P, Q)$ always
satisfies the Dold congruences via finite topological Markov shifts and modular reduction, give the
exact discriminant characterization $P^2 - 4 Q = 1$ for $U_n(P, Q)$ to satisfy the Dold
congruences (noting that $P^2 - 4 Q = -1$ has no integer solutions modulo $4$, while also recording
the disjunction $P^2 - 4 Q = \pm 1$), and prove unconditionally under standard Lean axioms the
paper's concluding conjecture that $((P^2 - 4 Q) U_{n^2}(P, Q))_{n \ge 1}$ satisfies the Dold
congruences for all $P, Q \in \mathbb{Z}$.

## Main declarations

- **Companion Lucas sequence and rational generating functions**:
  - `lucasCompanionInt`, `lucasCompanionInt_def`, `lucasCompanionInt_zero`,
    `lucasCompanionInt_one`, `lucasCompanionInt_add_two`, `lucasCompanionInt_two`,
    `lucasCompanionInt_one_neg_one`.
  - `mul_mk_lucasSeqInt`, `mul_mk_lucasCompanionInt`.
- **Dold congruences for the companion Lucas sequence**:
  - `Dynamics.isRealizable_lucasCompanionInt_nat_neg_nat`,
    `Dynamics.isDoldCongruent_lucasCompanionInt`.
- **Dold congruence characterization for the Lucas sequence**:
  - `Dynamics.isDoldCongruent_pow`, `two_pow_mul_lucasSeqInt_odd`,
    `Nat.Prime.dvd_lucasSeqInt_sub_disc_pow`.
  - `Dynamics.isDoldCongruent_lucasSeqInt_iff`,
    `Dynamics.disc_eq_one_or_neg_one_of_isDoldCongruent_lucasSeqInt`,
    `Dynamics.isDoldCongruent_lucasSeqInt_odd_param`.
- **Unconditional proof of the Section 4 Conjecture**:
  - `Dynamics.isDoldCongruent_disc_mul_lucasSeqInt_sq`.

## Source correspondence

- Section 4, Remark (2), generating functions (`main.tex`, lines 698–705):
  `lucasCompanionInt`, `lucasCompanionInt_one_neg_one`, `mul_mk_lucasSeqInt`,
  `mul_mk_lucasCompanionInt`.
- Section 4, Remark (2), companion Lucas Dold condition (`main.tex`, lines 706–708):
  `Dynamics.isRealizable_lucasCompanionInt_nat_neg_nat`,
  `Dynamics.isDoldCongruent_lucasCompanionInt`.
- Section 4, Remark (2), Lucas sequence discriminant obstruction and odd-parameter family
  (`main.tex`, lines 708–714): `two_pow_mul_lucasSeqInt_odd`,
  `Nat.Prime.dvd_lucasSeqInt_sub_disc_pow`, `Dynamics.isDoldCongruent_pow`,
  `Dynamics.isDoldCongruent_lucasSeqInt_iff`,
  `Dynamics.disc_eq_one_or_neg_one_of_isDoldCongruent_lucasSeqInt`,
  `Dynamics.isDoldCongruent_lucasSeqInt_odd_param`.
- Section 4, concluding Conjecture (`\begin{conjecture}`, `main.tex`, lines 719–722):
  `Dynamics.isDoldCongruent_disc_mul_lucasSeqInt_sq`.
-/

public section

namespace Papers.«arxiv_2011_13068»

/-! ### Part 1: Companion Lucas Sequence and Rational Generating Functions -/

section CompanionAndGeneratingFunctions

/-- The integer companion Lucas sequence $(V_n(P, Q))_{n \ge 0}$ with parameters
$P, Q \in \mathbb{Z}$, defined by $V_0 = 2$, $V_1 = P$, and
$V_{n + 2} = P V_{n + 1} - Q V_n$. -/
@[expose] def lucasCompanionInt (P Q : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => P
  | n + 2 => P * lucasCompanionInt P Q (n + 1) - Q * lucasCompanionInt P Q n

/-- Recursive unfolding equation for `lucasCompanionInt`. -/
theorem lucasCompanionInt_def (P Q : ℤ) (n : ℕ) :
    lucasCompanionInt P Q n = match n with
      | 0 => 2
      | 1 => P
      | n + 2 => P * lucasCompanionInt P Q (n + 1) - Q * lucasCompanionInt P Q n := by
  cases n with | zero => rfl | succ m => cases m <;> rfl

@[simp, grind =]
theorem lucasCompanionInt_zero (P Q : ℤ) : lucasCompanionInt P Q 0 = 2 := rfl

@[simp, grind =]
theorem lucasCompanionInt_one (P Q : ℤ) : lucasCompanionInt P Q 1 = P := rfl

@[simp, grind =]
theorem lucasCompanionInt_add_two (P Q : ℤ) (n : ℕ) :
    lucasCompanionInt P Q (n + 2) =
      P * lucasCompanionInt P Q (n + 1) - Q * lucasCompanionInt P Q n := rfl

/-- Evaluation $V_2(P, Q) = P^2 - 2 Q$. -/
@[grind =]
theorem lucasCompanionInt_two (P Q : ℤ) : lucasCompanionInt P Q 2 = P ^ 2 - 2 * Q := by
  rw [show (2 : ℕ) = 0 + 2 from rfl, lucasCompanionInt_add_two, lucasCompanionInt_one,
    lucasCompanionInt_zero]
  ring

/-- Specialization $V_n(1, -1) = L_n$ identifying `lucasCompanionInt 1 (-1)` with `Nat.lucas`. -/
theorem lucasCompanionInt_one_neg_one (n : ℕ) :
    lucasCompanionInt 1 (-1) n = (Nat.lucas n : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [lucasCompanionInt_zero, Nat.lucas_zero]; rfl
  | one => rw [lucasCompanionInt_one, Nat.lucas_one]; rfl
  | more n ih0 ih1 =>
    rw [lucasCompanionInt_add_two, ih0, ih1, Nat.lucas_add_two]
    push_cast
    ring

private lemma mul_mk_of_lucas_rec (P Q : ℤ) (f : ℕ → ℤ)
    (hrec : ∀ n : ℕ, f (n + 2) = P * f (n + 1) - Q * f n) :
    (1 - PowerSeries.C P * PowerSeries.X + PowerSeries.C Q * PowerSeries.X ^ 2) *
      PowerSeries.mk f =
      PowerSeries.C (f 0) + PowerSeries.C (f 1 - P * f 0) * PowerSeries.X := by
  have hexpand :
      (1 - PowerSeries.C P * PowerSeries.X + PowerSeries.C Q * PowerSeries.X ^ 2) *
        PowerSeries.mk f =
        PowerSeries.mk f - PowerSeries.C P * (PowerSeries.X * PowerSeries.mk f) +
          PowerSeries.C Q * (PowerSeries.X ^ 2 * PowerSeries.mk f) := by ring
  rw [hexpand]
  ext n
  have hX2_eq : PowerSeries.X ^ 2 * PowerSeries.mk f =
      PowerSeries.X * (PowerSeries.X * PowerSeries.mk f) := by ring
  cases n with
  | zero =>
    rw [map_add, map_sub, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hX2_eq, PowerSeries.coeff_zero_X_mul,
      PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_C, PowerSeries.coeff_zero_X]
    ring
  | succ m =>
    cases m with
    | zero =>
      rw [Nat.zero_add, map_add, map_sub, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hX2_eq, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_mk,
        PowerSeries.coeff_C_of_ne_zero one_ne_zero, PowerSeries.coeff_one_X]
      ring
    | succ k =>
      rw [show k + 1 + 1 = k + 2 from rfl, map_add, map_sub, map_add, PowerSeries.coeff_mk,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
        PowerSeries.coeff_X_pow_mul (PowerSeries.mk f) 2 k, PowerSeries.coeff_mk,
        PowerSeries.coeff_C_of_ne_zero (by omega), PowerSeries.coeff_X, ite_eq_right (by omega),
        hrec k]
      ring

/-- Rational generating-function identity for the Lucas sequence $(U_n(P, Q))_{n \ge 0}$ in
$\mathbb{Z}[\![X]\!]$: $(1 - P X + Q X^2) \sum_{n = 0}^\infty U_n(P, Q) X^n = X$. -/
theorem mul_mk_lucasSeqInt (P Q : ℤ) :
    (1 - PowerSeries.C P * PowerSeries.X + PowerSeries.C Q * PowerSeries.X ^ 2) *
      PowerSeries.mk (lucasSeqInt P Q) = PowerSeries.X := by
  rw [mul_mk_of_lucas_rec P Q (lucasSeqInt P Q) (lucasSeqInt_add_two P Q), lucasSeqInt_zero,
    lucasSeqInt_one]
  simp

/-- Rational generating-function identity for the companion Lucas sequence $(V_n(P, Q))_{n \ge 0}$
in $\mathbb{Z}[\![X]\!]$: $(1 - P X + Q X^2) \sum_{n = 0}^\infty V_n(P, Q) X^n = 2 - P X$. -/
theorem mul_mk_lucasCompanionInt (P Q : ℤ) :
    (1 - PowerSeries.C P * PowerSeries.X + PowerSeries.C Q * PowerSeries.X ^ 2) *
      PowerSeries.mk (lucasCompanionInt P Q) = 2 - PowerSeries.C P * PowerSeries.X := by
  rw [mul_mk_of_lucas_rec P Q (lucasCompanionInt P Q) (lucasCompanionInt_add_two P Q),
    lucasCompanionInt_zero, lucasCompanionInt_one, show P - P * 2 = -P by ring, map_neg,
    map_ofNat PowerSeries.C 2]
  ring

private def lucasMatrix (P Q : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then P else -Q) else (if j = 0 then 1 else 0)

private lemma lucasMatrix_sq (P Q : ℤ) :
    lucasMatrix P Q ^ 2 = P • lucasMatrix P Q - Q • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i j
  simp only [lucasMatrix, sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> dsimp <;> ring

private lemma lucasMatrix_pow_add_two (P Q : ℤ) (n : ℕ) :
    lucasMatrix P Q ^ (n + 2) =
      P • lucasMatrix P Q ^ (n + 1) - Q • lucasMatrix P Q ^ n := by
  rw [pow_add, lucasMatrix_sq, mul_sub, Matrix.mul_smul, Matrix.mul_smul, ← pow_succ, mul_one]

private lemma trace_lucasMatrix_pow (P Q : ℤ) (n : ℕ) :
    (lucasMatrix P Q ^ n).trace = lucasCompanionInt P Q n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [pow_zero, lucasCompanionInt_zero, Matrix.trace, Fin.sum_univ_two]
    rfl
  | one =>
    rw [pow_one, lucasCompanionInt_one, Matrix.trace, Fin.sum_univ_two]
    simp [lucasMatrix]
  | more n ih0 ih1 =>
    rw [lucasMatrix_pow_add_two, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      ih1, ih0, lucasCompanionInt_add_two, smul_eq_mul, smul_eq_mul]

private lemma lucasMatrix_pow_one_zero (P Q : ℤ) (n : ℕ) :
    (lucasMatrix P Q ^ n) 1 0 = lucasSeqInt P Q n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [lucasSeqInt_zero]
  | one => simp [lucasMatrix, lucasSeqInt_one]
  | more n ih0 ih1 =>
    rw [lucasMatrix_pow_add_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
      ih1, ih0, lucasSeqInt_add_two, smul_eq_mul, smul_eq_mul]

end CompanionAndGeneratingFunctions

/-! ### Part 2: Dold Congruences for the Companion Lucas Sequence -/

section CompanionDold

private abbrev LucasEdgeAlphabet (a b : ℕ) : Type := Fin a ⊕ Fin b ⊕ Unit

private def lucasEdgeSrc {a b : ℕ} : LucasEdgeAlphabet a b → Fin 2
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr _) => 1

private def lucasEdgeDst {a b : ℕ} : LucasEdgeAlphabet a b → Fin 2
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

private abbrev lucasEdgeRel (a b : ℕ) (e₁ e₂ : LucasEdgeAlphabet a b) : Prop :=
  lucasEdgeDst e₁ = lucasEdgeSrc e₂

private lemma mul_pow_succ_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (U : Matrix α β ℕ) (W : Matrix β α ℕ) (n : ℕ) :
    (U * W) ^ (n + 1) = U * (W * U) ^ n * W := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc (U * W) ^ (n + 2)
        = (U * W) ^ (n + 1) * (U * W) := pow_succ _ (n + 1)
      _ = (U * (W * U) ^ n * W) * (U * W) := by rw [ih]
      _ = U * ((W * U) ^ n * (W * U)) * W := by simp only [Matrix.mul_assoc]
      _ = U * (W * U) ^ (n + 1) * W := by rw [← pow_succ]

private lemma trace_pow_transitionMatrix_lucasEdgeRel (a b : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ((Matrix.transitionMatrix ℕ (lucasEdgeRel a b) ^ n).trace : ℤ) =
      lucasCompanionInt (a : ℤ) (-(b : ℤ)) n := by
  let U : Matrix (LucasEdgeAlphabet a b) (Fin 2) ℕ :=
    Matrix.of fun e v ↦ if lucasEdgeDst e = v then 1 else 0
  let W : Matrix (Fin 2) (LucasEdgeAlphabet a b) ℕ :=
    Matrix.of fun v e ↦ if v = lucasEdgeSrc e then 1 else 0
  have hUW : Matrix.transitionMatrix ℕ (lucasEdgeRel a b) = U * W := by
    ext e₁ e₂
    rw [Matrix.transitionMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two]
    dsimp [U, W, lucasEdgeRel]
    rcases e₁ with _ | (_ | _) <;> rcases e₂ with _ | (_ | _) <;> rfl
  have hWU_cast : (W * U).map (Nat.castRingHom ℤ) = lucasMatrix (a : ℤ) (-(b : ℤ)) := by
    ext i j
    rw [Matrix.map_apply, Matrix.mul_apply]
    simp only [W, U, Matrix.of_apply, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton, lucasEdgeSrc, lucasEdgeDst, lucasMatrix, Nat.coe_castRingHom]
    fin_cases i <;> fin_cases j <;> simp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have htr_nat : (Matrix.transitionMatrix ℕ (lucasEdgeRel a b) ^ (m + 1)).trace =
      ((W * U) ^ (m + 1)).trace := by
    rw [hUW, mul_pow_succ_eq U W m, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_succ']
  rw [htr_nat, ← trace_lucasMatrix_pow (a : ℤ) (-(b : ℤ)) (m + 1), ← hWU_cast]
  have hpow : ((W * U).map (Nat.castRingHom ℤ)) ^ (m + 1) =
      ((W * U) ^ (m + 1)).map (Nat.castRingHom ℤ) := by
    simpa only [RingHom.mapMatrix_apply] using
      ((Nat.castRingHom ℤ).mapMatrix.map_pow (W * U) (m + 1)).symm
  rw [hpow, Matrix.trace, Matrix.trace]
  simp

/-- For all $a, b \in \mathbb{N}$, the companion Lucas sequence
$n \mapsto V_n(a, -b)$ is dynamically realizable, witnessed by a finite two-sided topological
Markov shift on $a + b + 1$ directed edges. -/
theorem Dynamics.isRealizable_lucasCompanionInt_nat_neg_nat (a b : ℕ) :
    Dynamics.IsRealizable (lucasCompanionInt (a : ℤ) (-(b : ℤ))) := by
  rw [Dynamics.isRealizable_iff]
  refine ⟨Dynamics.TwoSidedMarkovSpace (lucasEdgeRel a b),
    ⇑(Dynamics.twoSidedMarkovShift (lucasEdgeRel a b)), fun n hn ↦ ?_⟩
  have hfin :
      (Function.fixedPoints ((⇑(Dynamics.twoSidedMarkovShift (lucasEdgeRel a b)))^[n])).Finite :=
    Set.finite_coe_iff.mp
      (Finite.of_equiv _ (Dynamics.twoSidedMarkovPeriodicEquiv (lucasEdgeRel a b) hn).symm)
  refine ⟨hfin, ?_⟩
  have hcard :
      (Function.fixedPoints ((⇑(Dynamics.twoSidedMarkovShift (lucasEdgeRel a b)))^[n])).ncard =
        (Matrix.transitionMatrix ℕ (lucasEdgeRel a b) ^ n).trace := by
    rw [← Nat.card_coe_set_eq]
    exact Dynamics.card_isPeriodicPt_twoSidedMarkovShift (lucasEdgeRel a b) hn
  rw [hcard, trace_pow_transitionMatrix_lucasEdgeRel a b hn]

private lemma lucasCompanionInt_modEq {P P' Q Q' m : ℤ} (hP : P ≡ P' [ZMOD m])
    (hQ : Q ≡ Q' [ZMOD m]) (d : ℕ) :
    lucasCompanionInt P Q d ≡ lucasCompanionInt P' Q' d [ZMOD m] := by
  induction d using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using hP
  | more d ih0 ih1 =>
    rw [lucasCompanionInt_add_two, lucasCompanionInt_add_two]
    exact (hP.mul ih1).sub (hQ.mul ih0)

/-- For all integers $P, Q \in \mathbb{Z}$, the companion Lucas sequence
$n \mapsto V_n(P, Q)$ satisfies the Dold congruences. -/
theorem Dynamics.isDoldCongruent_lucasCompanionInt (P Q : ℤ) :
    Dynamics.IsDoldCongruent (lucasCompanionInt P Q) := by
  rw [Dynamics.isDoldCongruent_iff]
  intro n hn
  have hnz : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr hn
  let a : ℕ := (P % (n : ℤ)).toNat
  let b : ℕ := ((-Q) % (n : ℤ)).toNat
  have ha_cast : (a : ℤ) = P % (n : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg P hnz.ne')
  have hb_cast : (b : ℤ) = (-Q) % (n : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg (-Q) hnz.ne')
  have hP_mod : P ≡ (a : ℤ) [ZMOD (n : ℤ)] := by
    rw [ha_cast]; exact (Int.mod_modEq P (n : ℤ)).symm
  have hQ_mod : Q ≡ -(b : ℤ) [ZMOD (n : ℤ)] := by
    rw [hb_cast]
    simpa only [neg_neg] using (Int.mod_modEq (-Q) (n : ℤ)).symm.neg
  have hsub : (n : ℤ) ∣ Dynamics.moebiusDivisorSum (lucasCompanionInt (a : ℤ) (-(b : ℤ))) n -
      Dynamics.moebiusDivisorSum (lucasCompanionInt P Q) n := by
    rw [Dynamics.moebiusDivisorSum_apply, Dynamics.moebiusDivisorSum_apply,
      ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun x _ ↦ ?_
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right
      (Int.modEq_iff_dvd.mp (lucasCompanionInt_modEq hP_mod hQ_mod x.2)) _
  have hdvd_ab : (n : ℤ) ∣
      Dynamics.moebiusDivisorSum (lucasCompanionInt (a : ℤ) (-(b : ℤ))) n :=
    (Dynamics.isDoldCongruent_iff _).mp
      (Dynamics.isRealizable_lucasCompanionInt_nat_neg_nat a b).isDoldCongruent n hn
  have hres := dvd_sub hdvd_ab hsub
  rwa [sub_sub_cancel] at hres

end CompanionDold

/-! ### Part 3: Prime-Power Lifting, Binomial Formula, and Characterization for $U_n(P, Q)$ -/

section PrimePowerDoldAndLucasCharacterization

private lemma dvd_of_forall_prime_pow_dvd {n a : ℕ} (hn : 0 < n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p ^ (n.factorization p) ∣ a) : n ∣ a := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 1 with rfl | hn1
    · exact one_dvd a
    · let p : ℕ := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      let k : ℕ := n.factorization p
      have hk_pos : 1 ≤ k := hp.factorization_pos_of_dvd hn.ne' hp_dvd
      have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      let s : ℕ := n / p ^ k
      have hsp : s * p ^ k = n := Nat.div_mul_cancel hpk_dvd
      have hs_pos : 0 < s :=
        Nat.pos_of_ne_zero fun hs0 ↦ hn.ne' (by rw [← hsp, hs0, zero_mul])
      have hps : ¬ p ∣ s := Nat.not_dvd_ordCompl hp hn.ne'
      have hcop : s.Coprime (p ^ k) := (hp.coprime_iff_not_dvd.mpr hps).symm.pow_right k
      have hs_lt : s < n := by
        have hp2 : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
        nlinarith
      have hs_dvd : s ∣ a := by
        refine ih s hs_lt hs_pos fun q hq hqs ↦ ?_
        have hqp : q ≠ p := fun h_eq ↦ hps (h_eq ▸ hqs)
        have hqn : q ∣ n := hqs.trans ⟨p ^ k, hsp.symm⟩
        have hfac : n.factorization q = s.factorization q := by
          rw [← hsp, Nat.factorization_mul hs_pos.ne' (pow_ne_zero k hp.ne_zero),
            Finsupp.add_apply, hp.factorization_pow, Finsupp.single_apply,
            ite_eq_right hqp.symm, add_zero]
        rw [← hfac]
        exact h q hq hqn
      exact hsp ▸ hcop.mul_dvd_of_dvd_of_dvd hs_dvd (h p hp hp_dvd)

private lemma moebiusDivisorSum_mul_prime_pow (f : ℕ → ℤ) {s p k : ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) (hs : 0 < s) (hps : ¬ p ∣ s) :
    Dynamics.moebiusDivisorSum f (s * p ^ k) =
      ∑ d ∈ s.divisors,
        ArithmeticFunction.moebius d * (f ((s / d) * p ^ k) - f ((s / d) * p ^ (k - 1))) := by
  have hn_ne : s * p ^ k ≠ 0 := mul_ne_zero hs.ne' (pow_ne_zero k hp.ne_zero)
  rw [Dynamics.moebiusDivisorSum_apply,
    Nat.sum_divisorsAntidiagonal (f := fun x y ↦ ArithmeticFunction.moebius x * f y)]
  let S₀ : Finset ℕ := s.divisors
  let S₁ : Finset ℕ := s.divisors.image (· * p)
  have hdisj : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun a ha₀ ha₁ ↦ by
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp ha₁
    exact hps ((dvd_mul_left p d).trans (Nat.mem_divisors.mp ha₀).1)
  have hsub : S₀ ∪ S₁ ⊆ (s * p ^ k).divisors := fun a ha ↦ by
    rcases Finset.mem_union.mp ha with ha₀ | ha₁
    · exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp ha₀).1.trans (dvd_mul_right s _), hn_ne⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha₁
      have hdp : d * p ∣ s * p := mul_dvd_mul_right (Nat.mem_divisors.mp hd).1 p
      exact Nat.mem_divisors.mpr
        ⟨hdp.trans (mul_dvd_mul_left s (dvd_pow_self p (by omega))), hn_ne⟩
  have hzero : ∀ a ∈ (s * p ^ k).divisors, a ∉ S₀ ∪ S₁ →
      ArithmeticFunction.moebius a * f ((s * p ^ k) / a) = 0 := fun a ha hnot ↦ by
    have ha_dvd : a ∣ s * p ^ k := (Nat.mem_divisors.mp ha).1
    have hp2_dvd : p * p ∣ a := by
      by_cases hpa : p ∣ a
      · obtain ⟨b, rfl⟩ := hpa
        by_cases hpb : p ∣ b
        · obtain ⟨c, rfl⟩ := hpb
          exact ⟨c, by ring⟩
        · exfalso
          have hb_dvd_mul : b ∣ s * p ^ (k - 1) := by
            have hrhs : s * p ^ k = p * (s * p ^ (k - 1)) := by
              have hpk : p ^ k = p ^ (k - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hk]
              rw [hpk]; ring
            rw [hrhs] at ha_dvd
            exact (mul_dvd_mul_iff_left hp.ne_zero).mp ha_dvd
          have hb_cop : b.Coprime (p ^ (k - 1)) :=
            (hp.coprime_iff_not_dvd.mpr hpb).symm.pow_right (k - 1)
          have hb_s : b ∣ s := hb_cop.dvd_of_dvd_mul_right hb_dvd_mul
          exact hnot (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨b, Nat.mem_divisors.mpr ⟨hb_s, hs.ne'⟩, mul_comm b p⟩))
      · exfalso
        have ha_cop : a.Coprime (p ^ k) := (hp.coprime_iff_not_dvd.mpr hpa).symm.pow_right k
        have ha_s : a ∣ s := ha_cop.dvd_of_dvd_mul_right ha_dvd
        exact hnot (Finset.mem_union_left _ (Nat.mem_divisors.mpr ⟨ha_s, hs.ne'⟩))
    have hnsq : ¬ Squarefree a := fun hsq ↦ hp.ne_one (Nat.isUnit_iff.mp (hsq p hp2_dvd))
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq, zero_mul]
  rw [← Finset.sum_subset hsub hzero, Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ h ↦ mul_right_cancel₀ hp.ne_zero h), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_dvd : d ∣ s := (Nat.mem_divisors.mp hd).1
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hs
  have hdp_cop : d.Coprime p := (hp.coprime_iff_not_dvd.mpr fun hpd ↦ hps (hpd.trans hd_dvd)).symm
  have hmu : ArithmeticFunction.moebius (d * p) = -ArithmeticFunction.moebius d := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hdp_cop,
      ArithmeticFunction.moebius_apply_prime hp, mul_neg_one]
  have hdiv0 : (s * p ^ k) / d = (s / d) * p ^ k := by
    conv_lhs => rw [← Nat.mul_div_cancel' hd_dvd, mul_assoc]
    exact Nat.mul_div_right _ hd_pos
  have hdiv1 : (s * p ^ k) / (d * p) = (s / d) * p ^ (k - 1) := by
    have hpk : p ^ k = p ^ (k - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hk]
    conv_lhs => rw [← Nat.mul_div_cancel' hd_dvd, hpk,
      show d * (s / d) * (p ^ (k - 1) * p) = (d * p) * ((s / d) * p ^ (k - 1)) by ring]
    exact Nat.mul_div_right _ (mul_pos hd_pos hp.pos)
  rw [hmu, hdiv0, hdiv1]
  ring

private lemma isDoldCongruent_of_prime_pow_dvd {f : ℕ → ℤ}
    (hf : ∀ p k m : ℕ, p.Prime → 1 ≤ k → (p : ℤ) ^ k ∣ f (m * p ^ k) - f (m * p ^ (k - 1))) :
    Dynamics.IsDoldCongruent f := by
  rw [Dynamics.isDoldCongruent_iff]
  intro n hn
  rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  refine dvd_of_forall_prime_pow_dvd hn fun p hp hp_dvd ↦ ?_
  let k : ℕ := n.factorization p
  change p ^ k ∣ (Dynamics.moebiusDivisorSum f n).natAbs
  have hk : 1 ≤ k := hp.factorization_pos_of_dvd hn.ne' hp_dvd
  have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
  let s : ℕ := n / p ^ k
  have hsp : s * p ^ k = n := Nat.div_mul_cancel hpk_dvd
  have hs_pos : 0 < s :=
    Nat.pos_of_ne_zero fun hs0 ↦ hn.ne' (by rw [← hsp, hs0, zero_mul])
  have hps : ¬ p ∣ s := Nat.not_dvd_ordCompl hp hn.ne'
  rw [← Int.natCast_dvd_natCast, Nat.cast_pow, Int.dvd_natAbs, ← hsp,
    moebiusDivisorSum_mul_prime_pow f hp hk hs_pos hps]
  exact Finset.dvd_sum fun d _ ↦ dvd_mul_of_dvd_right (hf p k (s / d) hp hk) _

private lemma dvd_pow_prime_sub_of_commute {X Y : Matrix (Fin 2) (Fin 2) ℤ} (hcomm : Commute X Y)
    {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    (hdvd : ∀ i j : Fin 2, (p : ℤ) ^ r ∣ (X - Y) i j) :
    ∀ i j : Fin 2, (p : ℤ) ^ (r + 1) ∣ (X ^ p - Y ^ p) i j := by
  let D : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ (X - Y) i j / (p : ℤ) ^ r
  have hpr_ne : (p : ℤ) ^ r ≠ 0 := pow_ne_zero r (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hD : (p : ℤ) ^ r • D = X - Y := by
    ext i j
    simp only [D, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Int.mul_ediv_cancel' (hdvd i j)]
  have hX : X = (p : ℤ) ^ r • D + Y := by
    rw [hD, sub_add_cancel]
  have hcomm_DY : Commute D Y := by
    have hcomm_sub : Commute (X - Y) Y := hcomm.sub_left (Commute.refl Y)
    rw [← hD] at hcomm_sub
    change D * Y = Y * D
    ext i j
    refine mul_left_cancel₀ hpr_ne ?_
    have h1 : (((p : ℤ) ^ r • D) * Y) i j = (Y * ((p : ℤ) ^ r • D)) i j :=
      congrFun (congrFun hcomm_sub i) j
    simpa only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul] using h1
  have hcomm_smul : Commute ((p : ℤ) ^ r • D) Y := hcomm_DY.smul_left _
  have hexp : X ^ p - Y ^ p = ∑ j ∈ Finset.range p,
      ((p : ℤ) ^ r • D) ^ (j + 1) * Y ^ (p - (j + 1)) * (p.choose (j + 1) : ℕ) := by
    rw [hX, hcomm_smul.add_pow, Finset.sum_range_succ']
    simp
  intro i l
  rw [hexp, Matrix.sum_apply]
  refine Finset.dvd_sum fun j hj ↦ ?_
  have hj_lt : j < p := Finset.mem_range.mp hj
  have hterm : (((p : ℤ) ^ r • D) ^ (j + 1) * Y ^ (p - (j + 1)) * (p.choose (j + 1) : ℕ)) i l =
      ((p.choose (j + 1) : ℤ) * (p : ℤ) ^ (r * (j + 1))) *
        (D ^ (j + 1) * Y ^ (p - (j + 1))) i l := by
    rw [← nsmul_one (p.choose (j + 1)), mul_smul_comm, mul_one, ← Nat.cast_smul_eq_nsmul ℤ,
      smul_pow, ← pow_mul, Matrix.smul_mul, smul_smul, Matrix.smul_apply, smul_eq_mul]
  rw [hterm]
  refine dvd_mul_of_dvd_left ?_ _
  by_cases hjp : j + 1 < p
  · have hch : (p : ℤ) ∣ (p.choose (j + 1) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (hp.dvd_choose_self (by omega) hjp)
    have hpow : (p : ℤ) ^ r ∣ (p : ℤ) ^ (r * (j + 1)) :=
      pow_dvd_pow _ (Nat.le_mul_of_pos_right r (by omega))
    simpa only [pow_succ'] using mul_dvd_mul hch hpow
  · have hjeq : j + 1 = p := by omega
    rw [hjeq]
    have hle : r + 1 ≤ r * p := by
      have hp2 : 2 ≤ p := hp.two_le
      nlinarith
    exact dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) hle) _

private lemma dvd_pow_mul_prime_pow_sub (A : Matrix (Fin 2) (Fin 2) ℤ) {a b p : ℕ}
    (hp : p.Prime) (h0 : ∀ i j : Fin 2, (p : ℤ) ∣ (A ^ a - A ^ b) i j) (t : ℕ) :
    ∀ i j : Fin 2, (p : ℤ) ^ (1 + t) ∣ (A ^ (a * p ^ t) - A ^ (b * p ^ t)) i j := by
  induction t with
  | zero => simpa using h0
  | succ t ih =>
    have hstep := dvd_pow_prime_sub_of_commute (Commute.pow_pow_self A (a * p ^ t) (b * p ^ t))
      hp (by omega : 1 ≤ 1 + t) ih
    intro i j
    simpa only [← pow_mul, mul_assoc, ← pow_succ, Nat.add_assoc] using hstep i j

/-- For every integer $c \in \mathbb{Z}$, the geometric sequence $n \mapsto c^n$ satisfies the Dold
congruences. -/
theorem Dynamics.isDoldCongruent_pow (c : ℤ) : Dynamics.IsDoldCongruent (fun n ↦ c ^ n) := by
  refine isDoldCongruent_of_prime_pow_dvd fun p k m hp hk ↦ ?_
  have : Fact p.Prime := ⟨hp⟩
  let M : Matrix (Fin 2) (Fin 2) ℤ := c • 1
  have hM_pow : ∀ d : ℕ, (M ^ d) 0 0 = c ^ d := fun d ↦ by
    rw [smul_pow, one_pow, Matrix.smul_apply, Matrix.one_apply, ite_eq_left rfl, smul_eq_mul,
      mul_one]
  have h0 : ∀ i j : Fin 2, (p : ℤ) ∣ (M ^ (m * p) - M ^ m) i j := by
    have hcp : (p : ℤ) ∣ (c ^ m) ^ p - c ^ m :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp (by
        push_cast
        exact (ZMod.pow_card ((c : ZMod p) ^ m)).symm)
    intro i j
    simp only [M, smul_pow, one_pow, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    rw [pow_mul c m p]
    by_cases hij : i = j
    · simpa only [ite_eq_left hij, mul_one] using hcp
    · simp [hij]
  have hlift := dvd_pow_mul_prime_pow_sub M hp h0 (k - 1) 0 0
  have heq1 : (m * p) * p ^ (k - 1) = m * p ^ k := by
    rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hk]
  rw [Nat.add_sub_cancel' hk, heq1, Matrix.sub_apply, hM_pow, hM_pow] at hlift
  exact hlift

/-- Odd-index binomial expansion for the integer Lucas sequence: for all $P, Q \in \mathbb{Z}$ and
$s \in \mathbb{N}$,
$2^{2 s} U_{2 s + 1}(P, Q) = \sum_{j = 0}^s \binom{2 s + 1}{2 j + 1} P^{2 (s - j)} (P^2 - 4 Q)^j$.
-/
theorem two_pow_mul_lucasSeqInt_odd (P Q : ℤ) (s : ℕ) :
    (2 : ℤ) ^ (2 * s) * lucasSeqInt P Q (2 * s + 1) =
      ∑ j ∈ Finset.range (s + 1),
        ((2 * s + 1).choose (2 * j + 1) : ℤ) * P ^ (2 * (s - j)) * (P ^ 2 - 4 * Q) ^ j := by
  let B : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then P else -2 * Q) else (if j = 0 then 2 else -P)
  have h2A : (2 : ℤ) • lucasMatrix P Q = B + P • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    ext i j
    simp only [lucasMatrix, B, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> dsimp <;> ring
  have hB_sq : B ^ 2 = (P ^ 2 - 4 * Q) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    ext i j
    simp only [B, sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> dsimp <;> ring
  have hB_even : ∀ j : ℕ, (B ^ (2 * j)) 1 0 = 0 := fun j ↦ by
    rw [pow_mul, hB_sq, smul_pow, one_pow, Matrix.smul_apply, Matrix.one_apply,
      ite_eq_right one_ne_zero, smul_zero]
  have hB_odd : ∀ j : ℕ, (B ^ (2 * j + 1)) 1 0 = 2 * (P ^ 2 - 4 * Q) ^ j := fun j ↦ by
    rw [pow_add, pow_one, pow_mul, hB_sq, smul_pow, one_pow, Matrix.smul_mul, one_mul,
      Matrix.smul_apply, smul_eq_mul]
    simp only [B, Matrix.of_apply, one_ne_zero, ↓reduceIte]
    ring
  have hcomm : Commute B (P • (1 : Matrix (Fin 2) (Fin 2) ℤ)) :=
    (Commute.one_right B).smul_right P
  have hexp := congrFun (congrFun (h2A ▸ hcomm.add_pow (2 * s + 1)) 1) 0
  rw [smul_pow, Matrix.smul_apply, smul_eq_mul, lucasMatrix_pow_one_zero, Matrix.sum_apply] at hexp
  let term : ℕ → ℤ := fun k ↦
    (B ^ k * (P • (1 : Matrix (Fin 2) (Fin 2) ℤ)) ^ (2 * s + 1 - k) *
      ((2 * s + 1).choose k : ℕ)) 1 0
  have hterm : ∀ k : ℕ, term k =
      ((2 * s + 1).choose k : ℤ) * P ^ (2 * s + 1 - k) * (B ^ k) 1 0 := fun k ↦ by
    dsimp [term]
    rw [← nsmul_one ((2 * s + 1).choose k), mul_smul_comm, mul_one, ← Nat.cast_smul_eq_nsmul ℤ,
      smul_pow, one_pow, Matrix.mul_smul, mul_one, smul_smul, Matrix.smul_apply, smul_eq_mul]
  have hsum_pair : ∀ m : ℕ, ∑ k ∈ Finset.range (2 * m), term k =
      ∑ j ∈ Finset.range m, term (2 * j + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, hterm (2 * m), hB_even m, mul_zero, add_zero,
        Finset.sum_range_succ]
  change (2 : ℤ) ^ (2 * s + 1) * lucasSeqInt P Q (2 * s + 1) =
    ∑ k ∈ Finset.range (2 * s + 1 + 1), term k at hexp
  rw [show 2 * s + 1 + 1 = 2 * (s + 1) by omega, hsum_pair (s + 1)] at hexp
  refine mul_left_cancel₀ (two_ne_zero' ℤ) ?_
  calc 2 * ((2 : ℤ) ^ (2 * s) * lucasSeqInt P Q (2 * s + 1))
      = (2 : ℤ) ^ (2 * s + 1) * lucasSeqInt P Q (2 * s + 1) := by rw [pow_succ']; ring
    _ = ∑ j ∈ Finset.range (s + 1), term (2 * j + 1) := hexp
    _ = 2 * ∑ j ∈ Finset.range (s + 1),
          ((2 * s + 1).choose (2 * j + 1) : ℤ) * P ^ (2 * (s - j)) * (P ^ 2 - 4 * Q) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_le : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [hterm (2 * j + 1), hB_odd j, show 2 * s + 1 - (2 * j + 1) = 2 * (s - j) by omega]
        ring

/-- For all integers $P, Q \in \mathbb{Z}$ and every odd prime $p$, $p$ divides
$U_p(P, Q) - (P^2 - 4 Q)^{(p - 1) / 2}$ in $\mathbb{Z}$. -/
theorem Nat.Prime.dvd_lucasSeqInt_sub_disc_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (P Q : ℤ) :
    (p : ℤ) ∣ lucasSeqInt P Q p - (P ^ 2 - 4 * Q) ^ ((p - 1) / 2) := by
  have : Fact p.Prime := ⟨hp⟩
  let s : ℕ := (p - 1) / 2
  have hp_eq : 2 * s + 1 = p := by
    obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2
    omega
  have h2s : 2 * s = p - 1 := by omega
  have hbin := two_pow_mul_lucasSeqInt_odd P Q s
  rw [hp_eq, h2s, Finset.sum_range_succ, Nat.sub_self, mul_zero, pow_zero, mul_one,
    hp_eq, Nat.choose_self, Nat.cast_one, one_mul] at hbin
  have hdvd_sum : (p : ℤ) ∣ ∑ j ∈ Finset.range s,
      (p.choose (2 * j + 1) : ℤ) * P ^ (2 * (s - j)) * (P ^ 2 - 4 * Q) ^ j := by
    refine Finset.dvd_sum fun j hj ↦ ?_
    have hj_lt : j < s := Finset.mem_range.mp hj
    have hch : (p : ℤ) ∣ (p.choose (2 * j + 1) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (hp.dvd_choose_self (by omega) (by omega))
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hch _) _
  have hdvd_2pow_mul : (p : ℤ) ∣
      (2 : ℤ) ^ (p - 1) * lucasSeqInt P Q p - (P ^ 2 - 4 * Q) ^ s := by
    rw [hbin, add_sub_cancel_right]
    exact hdvd_sum
  have h2_ne : (2 : ZMod p) ≠ 0 :=
    Ring.two_ne_zero (R := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  have hdvd_fermat : (p : ℤ) ∣ (2 : ℤ) ^ (p - 1) - 1 :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp (by
      push_cast
      exact (ZMod.pow_card_sub_one_eq_one h2_ne).symm)
  have hdiff : lucasSeqInt P Q p - (P ^ 2 - 4 * Q) ^ ((p - 1) / 2) =
      ((2 : ℤ) ^ (p - 1) * lucasSeqInt P Q p - (P ^ 2 - 4 * Q) ^ s) -
        ((2 : ℤ) ^ (p - 1) - 1) * lucasSeqInt P Q p := by dsimp [s]; ring
  rw [hdiff]
  exact _root_.dvd_sub hdvd_2pow_mul (dvd_mul_of_dvd_left hdvd_fermat (lucasSeqInt P Q p))

private lemma lucasSeqInt_odd_param_eq (k : ℤ) (n : ℕ) :
    lucasSeqInt (2 * k + 1) (k ^ 2 + k) n = (k + 1) ^ n - k ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [lucasSeqInt_zero]
  | one => rw [lucasSeqInt_one]; ring
  | more n ih0 ih1 =>
    rw [lucasSeqInt_add_two, ih0, ih1]
    ring

/-- **Dold Congruence Characterization for Integer Lucas Sequences**: for $P, Q \in \mathbb{Z}$,
the Lucas sequence $n \mapsto U_n(P, Q)$ satisfies the Dold congruences if and only if
$P^2 - 4 Q = 1$. -/
theorem Dynamics.isDoldCongruent_lucasSeqInt_iff (P Q : ℤ) :
    Dynamics.IsDoldCongruent (lucasSeqInt P Q) ↔ P ^ 2 - 4 * Q = 1 := by
  refine ⟨fun hDold ↦ ?_, fun hdisc ↦ ?_⟩
  · have hdvd2 : (2 : ℤ) ∣ Dynamics.moebiusDivisorSum (lucasSeqInt P Q) 2 :=
      (Dynamics.isDoldCongruent_iff _).mp hDold 2 (by decide)
    rw [Dynamics.moebiusDivisorSum_prime _ Nat.prime_two, lucasSeqInt_two,
      lucasSeqInt_one] at hdvd2
    obtain ⟨k, hk⟩ := hdvd2
    have hP : P = 2 * k + 1 := by linarith
    let Δ : ℤ := P ^ 2 - 4 * Q
    obtain ⟨q, hΔ_mod4⟩ : ∃ q : ℤ, Δ = 4 * q + 1 :=
      ⟨k ^ 2 + k - Q, by dsimp [Δ]; rw [hP]; ring⟩
    have hΔ_ne_zero : Δ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by omega)
    have hno_prime : ∀ p : ℕ, p.Prime → ¬ p ∣ Δ.natAbs := fun p hp hp_dvd ↦ by
      have hp_int : (p : ℤ) ∣ Δ := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hp_dvd)
      rcases eq_or_ne p 2 with rfl | hp2
      · have h2_odd : (2 : ℤ) ∣ 4 * q + 1 := hΔ_mod4 ▸ hp_int
        omega
      · have hdvd_dold : (p : ℤ) ∣ lucasSeqInt P Q p - 1 := by
          have h := (Dynamics.isDoldCongruent_iff _).mp hDold p hp.pos
          rwa [Dynamics.moebiusDivisorSum_prime _ hp, lucasSeqInt_one] at h
        have hdvd_luc := Nat.Prime.dvd_lucasSeqInt_sub_disc_pow hp hp2 P Q
        have hdvd_pow_sub : (p : ℤ) ∣ Δ ^ ((p - 1) / 2) - 1 := by
          have h := dvd_sub hdvd_dold hdvd_luc
          rwa [show lucasSeqInt P Q p - 1 - (lucasSeqInt P Q p - Δ ^ ((p - 1) / 2)) =
            Δ ^ ((p - 1) / 2) - 1 by ring] at h
        have hs_ne : (p - 1) / 2 ≠ 0 := by
          have := hp.two_le
          omega
        have hdvd_pow : (p : ℤ) ∣ Δ ^ ((p - 1) / 2) := dvd_pow hp_int hs_ne
        have hdvd_one : (p : ℤ) ∣ 1 := by
          have h := dvd_sub hdvd_pow hdvd_pow_sub
          rwa [sub_sub_cancel] at h
        exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hdvd_one)
    have hnatAbs_one : Δ.natAbs = 1 := by
      by_contra hne1
      exact hno_prime Δ.natAbs.minFac (Nat.minFac_prime hne1) (Nat.minFac_dvd _)
    rcases Int.natAbs_eq_iff.mp hnatAbs_one with h1 | hm1
    · exact h1
    · omega
  · have hP_odd : P = 2 * ((P - 1) / 2) + 1 := by
      have hsq : P ^ 2 = 4 * Q + 1 := by linarith
      rcases Int.even_or_odd P with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exfalso
        have : 4 * m ^ 2 = 4 * Q + 1 := by linear_combination hsq
        omega
      · omega
    let k : ℤ := (P - 1) / 2
    have hP_eq : P = 2 * k + 1 := hP_odd
    have hQ_eq : Q = k ^ 2 + k := by
      have : (2 * k + 1) ^ 2 - 4 * Q = 1 := hP_eq ▸ hdisc
      linarith
    rw [hP_eq, hQ_eq, show lucasSeqInt (2 * k + 1) (k ^ 2 + k) =
      fun n ↦ (k + 1) ^ n - k ^ n from funext (lucasSeqInt_odd_param_eq k)]
    rw [Dynamics.isDoldCongruent_iff]
    intro n hn
    have hsub : Dynamics.moebiusDivisorSum (fun d ↦ (k + 1) ^ d - k ^ d) n =
        Dynamics.moebiusDivisorSum (fun d ↦ (k + 1) ^ d) n -
          Dynamics.moebiusDivisorSum (fun d ↦ k ^ d) n := by
      simp only [Dynamics.moebiusDivisorSum_apply, mul_sub, Finset.sum_sub_distrib]
    rw [hsub]
    exact dvd_sub ((Dynamics.isDoldCongruent_iff _).mp (Dynamics.isDoldCongruent_pow (k + 1)) n hn)
      ((Dynamics.isDoldCongruent_iff _).mp (Dynamics.isDoldCongruent_pow k) n hn)

/-- Discriminant obstruction for $(U_n(P, Q))$: if $n \mapsto U_n(P, Q)$ satisfies the Dold
congruences, then $P^2 - 4 Q = 1$ or $P^2 - 4 Q = -1$. -/
theorem Dynamics.disc_eq_one_or_neg_one_of_isDoldCongruent_lucasSeqInt {P Q : ℤ}
    (h : Dynamics.IsDoldCongruent (lucasSeqInt P Q)) :
    P ^ 2 - 4 * Q = 1 ∨ P ^ 2 - 4 * Q = -1 :=
  Or.inl ((Dynamics.isDoldCongruent_lucasSeqInt_iff P Q).mp h)

/-- For every integer $k \in \mathbb{Z}$, both sequences $U_n(2 k + 1, k^2 + k)$ and
$U_n(-(2 k + 1), k^2 + k)$ satisfy the Dold congruences. -/
theorem Dynamics.isDoldCongruent_lucasSeqInt_odd_param (k : ℤ) :
    Dynamics.IsDoldCongruent (lucasSeqInt (2 * k + 1) (k ^ 2 + k)) ∧
      Dynamics.IsDoldCongruent (lucasSeqInt (-(2 * k + 1)) (k ^ 2 + k)) :=
  ⟨(Dynamics.isDoldCongruent_lucasSeqInt_iff _ _).mpr (by ring),
   (Dynamics.isDoldCongruent_lucasSeqInt_iff _ _).mpr (by ring)⟩

end PrimePowerDoldAndLucasCharacterization

/-! ### Part 4: Unconditional Proof of the Concluding Conjecture -/

section SquaredLucasDold

private def lucasMatrixMod (P Q : ℤ) (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  (Int.castRingHom (ZMod p)).mapMatrix (lucasMatrix P Q)

private lemma lucasMatrixMod_sq (P Q : ℤ) (p : ℕ) :
    lucasMatrixMod P Q p ^ 2 =
      (P : ZMod p) • lucasMatrixMod P Q p -
        (Q : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  ext i j
  simp only [lucasMatrixMod, lucasMatrix, RingHom.mapMatrix_apply, Matrix.map_apply,
    Int.coe_castRingHom, sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> dsimp <;> push_cast <;> ring

private lemma dvd_lucasMatrix_pow_sub_of_lucasMatrixMod_eq (P Q : ℤ) {p a b : ℕ}
    (hmod : lucasMatrixMod P Q p ^ a = lucasMatrixMod P Q p ^ b) :
    ∀ i j : Fin 2, (p : ℤ) ∣ (lucasMatrix P Q ^ a - lucasMatrix P Q ^ b) i j := by
  intro i j
  have hmap : ((Int.castRingHom (ZMod p)).mapMatrix
      (lucasMatrix P Q ^ a - lucasMatrix P Q ^ b)) i j = 0 := by
    rw [map_sub, map_pow, map_pow]
    change (lucasMatrixMod P Q p ^ a - lucasMatrixMod P Q p ^ b) i j = 0
    rw [hmod, sub_self, Matrix.zero_apply]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    (by simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom] using hmap)

private lemma zmod2_eq_zero_or_one : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
private lemma zmod2_zero_sq_sub_four_one_eq_zero : (0 : ZMod 2) ^ 2 - 4 * 1 = 0 := by decide
private lemma zmod2_neg_one_eq_one : (-1 : ZMod 2) = 1 := by decide
private lemma zmod2_sq_sub_four_mul : ∀ x y : ZMod 2, x ^ 2 - 4 * y = 0 → x = 0 := by decide
private lemma zmod2_neg_pow_four : ∀ x : ZMod 2, (-x) ^ 4 = -x := by decide

private lemma zmod2_matrix_pow_four :
    (Matrix.of fun i j : Fin 2 ↦ if i = 0 then (1 : ZMod 2) else if j = 0 then 1 else 0) ^ 4 =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 then (1 : ZMod 2) else if j = 0 then 1 else 0 := by
  decide

private lemma smul_sub_smul_one_sq {R : Type*} [CommRing R] (a b : R)
    (M : Matrix (Fin 2) (Fin 2) R) :
    (a • M - b • 1) ^ 2 = (a ^ 2) • M ^ 2 - (2 * a * b) • M + (b ^ 2) • 1 := by
  rw [sq, sub_mul, mul_sub, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    one_mul, mul_one, one_mul, ← sq]
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma matrix_zmod_add_pow_prime {p : ℕ} (hp : p.Prime)
    {X Y : Matrix (Fin 2) (Fin 2) (ZMod p)} (hcomm : Commute X Y) :
    (X + Y) ^ p = X ^ p + Y ^ p := by
  rw [hcomm.add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
    Nat.cast_one, mul_one]
  have hp_sub : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.pos).symm
  have hsum : ∑ m ∈ Finset.range p, X ^ m * Y ^ (p - m) * (p.choose m : ℕ) = Y ^ p := by
    conv_lhs => rw [congrArg Finset.range hp_sub]
    rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right,
      Nat.cast_one, mul_one]
    have hmid : ∑ k ∈ Finset.range (p - 1),
        X ^ (k + 1) * Y ^ (p - (k + 1)) * (p.choose (k + 1) : ℕ) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk_lt : k + 1 < p := by have := Finset.mem_range.mp hk; omega
        have hch0 : (p.choose (k + 1) : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff _ p).mpr (hp.dvd_choose_self (by omega) hk_lt)
        rw [← nsmul_one (p.choose (k + 1)), mul_smul_comm, mul_one,
          ← Nat.cast_smul_eq_nsmul (ZMod p), hch0, zero_smul]
    rw [hmid, zero_add]
  rw [hsum, add_comm]

private lemma lucasMatrixMod_pow_sq_eq_self (P Q : ℤ) {p : ℕ} (hp : p.Prime)
    (hndvd : ¬ (p : ℤ) ∣ P ^ 2 - 4 * Q) :
    lucasMatrixMod P Q p ^ (p ^ 2) = lucasMatrixMod P Q p := by
  have : Fact p.Prime := ⟨hp⟩
  let Abar : Matrix (Fin 2) (Fin 2) (ZMod p) := lucasMatrixMod P Q p
  let pbar : ZMod p := (P : ZMod p)
  let qbar : ZMod p := (Q : ZMod p)
  let dbar : ZMod p := ((P ^ 2 - 4 * Q : ℤ) : ZMod p)
  have hdbar_ne : dbar ≠ 0 := fun h0 ↦ hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
  have hdbar_eq : dbar = pbar ^ 2 - 4 * qbar := by dsimp [dbar, pbar, qbar]; push_cast; rfl
  have hCH : Abar ^ 2 = pbar • Abar - qbar • 1 := lucasMatrixMod_sq P Q p
  by_cases hq : qbar = 0
  · have hp_ne : pbar ≠ 0 := fun hp0 ↦ hdbar_ne (by rw [hdbar_eq, hp0, hq]; ring)
    have hA_sq : Abar ^ 2 = pbar • Abar := by rw [hCH, hq, zero_smul, sub_zero]
    have hA_pow : ∀ t : ℕ, Abar ^ (t + 1) = pbar ^ t • Abar := fun t ↦ by
      induction t with
      | zero => simp
      | succ t ih => rw [pow_succ, ih, Matrix.smul_mul, ← sq, hA_sq, smul_smul, ← pow_succ]
    have hA_p : Abar ^ p = Abar := by
      rw [congrArg (Abar ^ ·) (show p = (p - 1) + 1 by have := hp.two_le; omega), hA_pow,
        ZMod.pow_card_sub_one_eq_one hp_ne, one_smul]
    change Abar ^ (p ^ 2) = Abar
    rw [sq, pow_mul, hA_p, hA_p]
  · rcases eq_or_ne p 2 with rfl | hp2
    · have hq1 : qbar = 1 := (zmod2_eq_zero_or_one qbar).resolve_left hq
      have hp1 : pbar = 1 := (zmod2_eq_zero_or_one pbar).resolve_left fun hp0 ↦
        hdbar_ne (by rw [hdbar_eq, hp0, hq1]; exact zmod2_zero_sq_sub_four_one_eq_zero)
      let M₂ : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
        Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then 1 else 0
      have hA_eq : Abar = M₂ := by
        ext i j
        simp only [Abar, lucasMatrixMod, lucasMatrix, M₂, RingHom.mapMatrix_apply,
          Matrix.map_apply, Int.coe_castRingHom, Matrix.of_apply]
        fin_cases i <;> fin_cases j <;> dsimp
        · exact hp1
        · rw [Int.cast_neg, show (Q : ZMod 2) = 1 from hq1, zmod2_neg_one_eq_one]
        · exact Int.cast_one
        · exact Int.cast_zero
      change Abar ^ 4 = Abar; rw [hA_eq]; exact zmod2_matrix_pow_four
    · have h2_ne : (2 : ZMod p) ≠ 0 :=
        Ring.two_ne_zero (R := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
      let Bbar : Matrix (Fin 2) (Fin 2) (ZMod p) := (2 : ZMod p) • Abar - pbar • 1
      have h2A : (2 : ZMod p) • Abar = pbar • 1 + Bbar := by dsimp [Bbar]; abel
      have hB_sq : Bbar ^ 2 = dbar • 1 := by
        dsimp [Bbar]; rw [smul_sub_smul_one_sq, hCH, hdbar_eq]; ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul]; ring
      have hcomm : Commute (pbar • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) Bbar :=
        (Commute.one_left Bbar).smul_left pbar
      let s : ℕ := (p - 1) / 2
      have hp_odd : 2 * s + 1 = p := by obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2; omega
      let e : ZMod p := dbar ^ s
      have he_sq : e ^ 2 = 1 := by
        dsimp [e]; rw [← pow_mul, mul_comm, show 2 * s = p - 1 by omega]
        exact ZMod.pow_card_sub_one_eq_one hdbar_ne
      have hBp : Bbar ^ p = e • Bbar := by
        rw [congrArg (Bbar ^ ·) hp_odd.symm, pow_add, pow_one, pow_mul, hB_sq, smul_pow, one_pow,
          Matrix.smul_mul, one_mul]
      have hfrob' : (2 : ZMod p) • Abar ^ p = pbar • 1 + e • Bbar := by
        have hfrob := h2A ▸ matrix_zmod_add_pow_prime hp hcomm
        simpa only [smul_pow, one_pow, ZMod.pow_card, hBp] using hfrob
      rcases sq_eq_one_iff.mp he_sq with he1 | hem1
      · have hAp : Abar ^ p = Abar := by
          have h2eq : (2 : ZMod p) • Abar ^ p = (2 : ZMod p) • Abar := by
            rw [hfrob', he1, one_smul, ← h2A]
          simpa [smul_smul, inv_mul_cancel₀ h2_ne] using congrArg ((2 : ZMod p)⁻¹ • ·) h2eq
        change Abar ^ (p ^ 2) = Abar; rw [sq, pow_mul, hAp, hAp]
      · have h2eq : (2 : ZMod p) • Abar ^ p = (2 : ZMod p) • (pbar • 1 - Abar) := by
          rw [hfrob', hem1, neg_one_smul]; dsimp [Bbar]; ext i j
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
            Matrix.one_apply, smul_eq_mul]; ring
        have hAp : Abar ^ p = pbar • 1 - Abar := by
          simpa [smul_smul, inv_mul_cancel₀ h2_ne] using congrArg ((2 : ZMod p)⁻¹ • ·) h2eq
        have hAp1 : Abar ^ (p + 1) = qbar • 1 := by
          rw [pow_succ, hAp, sub_mul, Matrix.smul_mul, one_mul, ← sq, hCH]; abel
        have hp2_sub : (p + 1) * (p - 1) = p ^ 2 - 1 := by
          have hp1_le : 1 ≤ p := hp.one_lt.le
          zify [hp1_le, show 1 ≤ p ^ 2 by nlinarith]; ring
        have hAp2_sub : Abar ^ (p ^ 2 - 1) = 1 := by
          rw [← hp2_sub, pow_mul, hAp1, smul_pow, one_pow,
            ZMod.pow_card_sub_one_eq_one hq, one_smul]
        change Abar ^ (p ^ 2) = Abar
        have hp2_pos : 1 ≤ p ^ 2 := by have := hp.two_le; nlinarith
        rw [congrArg (Abar ^ ·) (Nat.sub_add_cancel hp2_pos).symm, pow_succ, hAp2_sub, one_mul]

private lemma lucasMatrixMod_pow_cube_eq_pow (P Q : ℤ) {p : ℕ} (hp : p.Prime)
    (hdvd : (p : ℤ) ∣ P ^ 2 - 4 * Q) :
    lucasMatrixMod P Q p ^ (p ^ 3) = lucasMatrixMod P Q p ^ p := by
  have : Fact p.Prime := ⟨hp⟩
  let Abar : Matrix (Fin 2) (Fin 2) (ZMod p) := lucasMatrixMod P Q p
  let pbar : ZMod p := (P : ZMod p)
  let qbar : ZMod p := (Q : ZMod p)
  have hdbar0 : pbar ^ 2 - 4 * qbar = 0 := by
    simpa [pbar, qbar] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
  have hCH : Abar ^ 2 = pbar • Abar - qbar • 1 := lucasMatrixMod_sq P Q p
  rcases eq_or_ne p 2 with rfl | hp2
  · have hp0 : pbar = 0 := zmod2_sq_sub_four_mul pbar qbar hdbar0
    have hA2 : Abar ^ 2 = (-qbar) • 1 := by rw [hCH, hp0, zero_smul, zero_sub, neg_smul]
    change Abar ^ 8 = Abar ^ 2
    rw [show (8 : ℕ) = 2 * 4 from rfl, pow_mul, hA2, smul_pow, one_pow, zmod2_neg_pow_four qbar]
  · have h2_ne : (2 : ZMod p) ≠ 0 :=
      Ring.two_ne_zero (R := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
    let c : ZMod p := (2 : ZMod p)⁻¹ * pbar
    have h2c : 2 * c = pbar := by dsimp [c]; rw [← mul_assoc, mul_inv_cancel₀ h2_ne, one_mul]
    have hc_sq : c ^ 2 = qbar := by
      have h4 : (4 : ZMod p) ≠ 0 := by
        rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2_ne h2_ne
      refine mul_left_cancel₀ h4 ?_
      linear_combination congrArg (· ^ 2) h2c + hdbar0
    let N : Matrix (Fin 2) (Fin 2) (ZMod p) := Abar - c • 1
    have hN_sq : N ^ 2 = 0 := by
      have h1N : N = (1 : ZMod p) • Abar - c • 1 := by simp [N]
      rw [h1N, smul_sub_smul_one_sq, one_pow, one_smul, mul_one, h2c, hc_sq, hCH]; abel
    have hA_split : Abar = c • 1 + N := by dsimp [N]; abel
    have hcomm : Commute (c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) N :=
      (Commute.one_left N).smul_left c
    have hNp : N ^ p = 0 := by
      rw [congrArg (N ^ ·) (Nat.add_sub_of_le hp.two_le).symm, pow_add, hN_sq, zero_mul]
    have hAp : Abar ^ p = c • 1 := by
      calc Abar ^ p
          = (c • 1 + N) ^ p := by rw [← hA_split]
        _ = (c • 1) ^ p + N ^ p := matrix_zmod_add_pow_prime hp hcomm
        _ = c • 1 := by rw [hNp, add_zero, smul_pow, one_pow, ZMod.pow_card]
    change Abar ^ (p ^ 3) = Abar ^ p
    rw [show p ^ 3 = p * p * p by ring, pow_mul, pow_mul, hAp, smul_pow, one_pow, ZMod.pow_card,
      smul_pow, one_pow, ZMod.pow_card]

private lemma prime_pow_dvd_disc_mul_lucasSeqInt_sub (P Q : ℤ) {p k : ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) (N : ℕ) :
    (p : ℤ) ^ k ∣
      (P ^ 2 - 4 * Q) * (lucasSeqInt P Q (N * p ^ (2 * k)) -
        lucasSeqInt P Q (N * p ^ (2 * (k - 1)))) := by
  by_cases hdvd_disc : (p : ℤ) ∣ P ^ 2 - 4 * Q
  · rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [pow_one]; exact dvd_mul_of_dvd_left hdvd_disc _
    · have hmod : lucasMatrixMod P Q p ^ (N * p ^ 3) = lucasMatrixMod P Q p ^ (N * p) := by
        rw [mul_comm N (p ^ 3), pow_mul, lucasMatrixMod_pow_cube_eq_pow P Q hp hdvd_disc,
          ← pow_mul, mul_comm p N]
      have h0 := dvd_lucasMatrix_pow_sub_of_lucasMatrixMod_eq P Q hmod
      have hlift := dvd_pow_mul_prime_pow_sub (lucasMatrix P Q) hp h0 (2 * k - 3) 1 0
      have heq1 : (N * p ^ 3) * p ^ (2 * k - 3) = N * p ^ (2 * k) := by
        rw [mul_assoc, ← pow_add, show 3 + (2 * k - 3) = 2 * k by omega]
      have heq2 : (N * p) * p ^ (2 * k - 3) = N * p ^ (2 * (k - 1)) := by
        rw [mul_assoc, ← pow_succ', show 2 * k - 3 + 1 = 2 * (k - 1) by omega]
      rw [heq1, heq2, Matrix.sub_apply, lucasMatrix_pow_one_zero,
        lucasMatrix_pow_one_zero] at hlift
      exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) hlift) _
  · have hmod : lucasMatrixMod P Q p ^ (N * p ^ 2) = lucasMatrixMod P Q p ^ N := by
      rw [mul_comm N (p ^ 2), pow_mul, lucasMatrixMod_pow_sq_eq_self P Q hp hdvd_disc]
    have h0 := dvd_lucasMatrix_pow_sub_of_lucasMatrixMod_eq P Q hmod
    have hlift := dvd_pow_mul_prime_pow_sub (lucasMatrix P Q) hp h0 (2 * (k - 1)) 1 0
    have heq1 : (N * p ^ 2) * p ^ (2 * (k - 1)) = N * p ^ (2 * k) := by
      rw [mul_assoc, ← pow_add, show 2 + 2 * (k - 1) = 2 * k by omega]
    rw [heq1, Matrix.sub_apply, lucasMatrix_pow_one_zero, lucasMatrix_pow_one_zero] at hlift
    exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) hlift) _

/-- **Moss–Ward Squared Lucas Dold Theorem**: for all integers $P, Q \in \mathbb{Z}$, the
discriminant-scaled squared-index Lucas sequence $n \mapsto (P^2 - 4 Q) U_{n^2}(P, Q)$ satisfies
the Dold congruences. -/
theorem Dynamics.isDoldCongruent_disc_mul_lucasSeqInt_sq (P Q : ℤ) :
    Dynamics.IsDoldCongruent (fun n ↦ (P ^ 2 - 4 * Q) * lucasSeqInt P Q (n ^ 2)) := by
  refine isDoldCongruent_of_prime_pow_dvd fun p k m hp hk ↦ ?_
  rw [show (m * p ^ k) ^ 2 = m ^ 2 * p ^ (2 * k) by ring,
    show (m * p ^ (k - 1)) ^ 2 = m ^ 2 * p ^ (2 * (k - 1)) by ring, ← mul_sub]
  exact prime_pow_dvd_disc_mul_lucasSeqInt_sub P Q hp hk (m ^ 2)

end SquaredLucasDold

end Papers.«arxiv_2011_13068»
