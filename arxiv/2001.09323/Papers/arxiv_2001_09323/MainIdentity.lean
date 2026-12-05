module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Redha Chellal, Farid Bencherif, Mohamed
   Mehbali, "Identity for generalized Bernoulli polynomials", arXiv:2001.09323,
   https://arxiv.org/abs/2001.09323v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2001_09323.GeneralizedBernoulli

/-!
# Main Umbral Identity and Gessel, Nielsen, and Agoh Applications

This module formalizes Section 4 (Main Results) and Sections 4.1–4.2 (Applications 1 and 2) of
Redha Chellal, Farid Bencherif, and Mohamed Mehbali, *"Une identité pour les polynômes de
Bernoulli généralisés"* (`arXiv:2001.09323v1`), proved under standard Lean axioms:

* **Iterated derivative and umbral shift operators**: closed forms for
  $(r!)^{-1} D^r((X + c)^m)$ and $(r!)^{-1} D^{r+1}((X + a)^{\ell + r}(X + b)^{n + r})$ in
  $\mathbb{C}[X]$ and via `zpow` evaluation, together with shift-commutation of $D^r$, $\Delta$,
  and the umbral operator $\Omega_{\gamma}$;
* **Main theorem (, , line 614)**: the shifted reflection identity,
  the polynomial and evaluated forms of the main identity for `genBernoulliPoly α` and the
  bilateral sum `bernoulliSum α n ℓ r lam x (α + s - lam - x)`;
* **Application 1**: specialization to $\alpha = 1$ generalizing Gessel's
  explicit identity for classical Bernoulli polynomials `Polynomial.bernoulli` in both polynomial
  and evaluated `zpow` forms;
* **Application 2 (`Corollaire 1`, )**: shifted specialization generalizing
  Nielsen's identity and Agoh's derivative expansion and generalized Bernoulli polynomial relation.

## Main declarations

- `Papers.arxiv_2001_09323.inv_factorial_smul_derivative_pow_X_add_C_pow`,
  `Papers.arxiv_2001_09323.inv_factorial_smul_derivative_pow_X_pow`,
  `Papers.arxiv_2001_09323.derivative_pow_comp_X_add_C`,
  `Papers.arxiv_2001_09323.derivative_pow_fwdDiffLinearMap`,
  `Papers.arxiv_2001_09323.umbralBernoulliOp_comp_X_add_C`,
  `Papers.arxiv_2001_09323.inv_factorial_smul_derivative_succ_mul_X_add_C_pow`,
  `Papers.arxiv_2001_09323.eval_inv_factorial_smul_derivative_succ_mul_X_add_C_pow`:
  iterated-derivative, Leibniz, and shift-commutation helpers on $\mathbb{C}[X]$.
- `Papers.arxiv_2001_09323.eval_genBernoulliPoly_shifted_sub`,
  `Papers.arxiv_2001_09323.genBernoulliPoly_comp_shifted_sub`,
  `Papers.arxiv_2001_09323.main_identity_poly`,
  `Papers.arxiv_2001_09323.main_identity_eval`,
  `Papers.arxiv_2001_09323.bernoulliSum_main_identity`: shifted reflection identity and
  polynomial, evaluated, and `bernoulliSum` forms of the main umbral identity.
- `Papers.arxiv_2001_09323.application_one_gessel_poly`,
  `Papers.arxiv_2001_09323.application_one_gessel_poly_eval`,
  `Papers.arxiv_2001_09323.bernoulliSum_one_shifted_eq`: classical Gessel generalization for
  `Polynomial.bernoulli` ($\alpha = 1$).
- `Papers.arxiv_2001_09323.corollaire_one_nielsen_agoh_poly`,
  `Papers.arxiv_2001_09323.corollaire_one_nielsen_agoh_eval`,
  `Papers.arxiv_2001_09323.nielsen_identity_derivative_eval`,
  `Papers.arxiv_2001_09323.nielsen_identity_eval`,
  `Papers.arxiv_2001_09323.agoh_derivative_expansion_poly`,
  `Papers.arxiv_2001_09323.agoh_derivative_expansion_eval`,
  `Papers.arxiv_2001_09323.agoh_generalized_identity_poly`,
  `Papers.arxiv_2001_09323.agoh_generalized_identity_eval`,
  `Papers.arxiv_2001_09323.agoh_identity_eval`: generalized Nielsen–Agoh corollary, Nielsen
  specialization, and Agoh derivative/Bernoulli identities.

## Source correspondence

Source file: `An_identity_for_generalized_bernoulli_polynomials.tex`
(`arXiv:2001.09323v1`, lines 527–686):

- Section 4, `Théorème 1` (, , lines 529–606):
  `main_identity_poly`, `main_identity_eval`, `bernoulliSum_main_identity`.
- Section 4, shifted reflection identity (line 614):
  `eval_genBernoulliPoly_shifted_sub`, `genBernoulliPoly_comp_shifted_sub`.
- Section 4.1, Application 1 (, lines 618–646):
  `application_one_gessel_poly`, `application_one_gessel_poly_eval`, `bernoulliSum_one_shifted_eq`.
- Section 4.2, Application 2 (`Corollaire 1`, , lines 647–667):
  `corollaire_one_nielsen_agoh_poly`, `corollaire_one_nielsen_agoh_eval`.
- Section 4.2, Nielsen specialization ($\alpha = 1, m = 1$, lines 669–671):
  `nielsen_identity_derivative_eval`, `nielsen_identity_eval`.
- Section 4.2, Agoh derivative expansion and specialization ($\beta = 0, m = 1$, lines 673–685):
  `agoh_derivative_expansion_poly`, `agoh_derivative_expansion_eval`,
  `agoh_generalized_identity_poly`, `agoh_generalized_identity_eval`, `agoh_identity_eval`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2001_09323

open Finset

/-! ### 1. Iterated derivative, Leibniz, and shift-commutation helpers -/

private lemma derivative_pow_apply (r : ℕ) (P : Polynomial ℂ) :
    (Polynomial.derivative ^ r : Module.End ℂ (Polynomial ℂ)) P = Polynomial.derivative^[r] P := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, Function.iterate_succ_apply']

/-- Divided iterated derivative of a shifted power in $\mathbb{C}[X]$:
$(r!)^{-1} D^r\bigl((X + c)^m\bigr) = \binom{m}{r} (X + c)^{m - r}$. -/
theorem inv_factorial_smul_derivative_pow_X_add_C_pow (c : ℂ) (m r : ℕ) :
    (r.factorial : ℂ)⁻¹ •
      (Polynomial.derivative ^ r : Module.End ℂ (Polynomial ℂ))
        ((Polynomial.X + Polynomial.C c) ^ m) =
      (m.choose r : ℂ) • (Polynomial.X + Polynomial.C c) ^ (m - r) := by
  have hr0 : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  rw [derivative_pow_apply, Polynomial.iterate_derivative_X_add_pow,
    ← Nat.cast_smul_eq_nsmul ℂ, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, smul_smul,
    ← mul_assoc, inv_mul_cancel₀ hr0, one_mul]

/-- Divided iterated derivative of a monomial power $X^{\ell + k + r} \in \mathbb{C}[X]$:
$(r!)^{-1} D^r(X^{\ell + k + r}) = \binom{\ell + k + r}{r} X^{\ell + k}$. -/
theorem inv_factorial_smul_derivative_pow_X_pow (ℓ k r : ℕ) :
    (r.factorial : ℂ)⁻¹ •
      (Polynomial.derivative ^ r : Module.End ℂ (Polynomial ℂ)) (Polynomial.X ^ (ℓ + k + r)) =
      ((ℓ + k + r).choose r : ℂ) • Polynomial.X ^ (ℓ + k) := by
  have h := inv_factorial_smul_derivative_pow_X_add_C_pow 0 (ℓ + k + r) r
  simpa only [Polynomial.C_0, add_zero, Nat.add_sub_cancel] using h

/-- Iterated differentiation commutes with polynomial translation $P \mapsto P(X + c)$ on
$\mathbb{C}[X]$. -/
theorem derivative_pow_comp_X_add_C (P : Polynomial ℂ) (c : ℂ) (r : ℕ) :
    ((Polynomial.derivative ^ r : Module.End ℂ (Polynomial ℂ)) P).comp
        (Polynomial.X + Polynomial.C c) =
      (Polynomial.derivative ^ r : Module.End ℂ (Polynomial ℂ))
        (P.comp (Polynomial.X + Polynomial.C c)) := by
  rw [derivative_pow_apply, derivative_pow_apply]
  induction r generalizing P with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, Polynomial.derivative_comp,
      Polynomial.derivative_X_add_C, one_mul]

/-- Iterated differentiation commutes with the unit forward-difference operator $\Delta$ on
$\mathbb{C}[X]$. -/
theorem derivative_pow_fwdDiffLinearMap (P : Polynomial ℂ) (r : ℕ) :
    (Polynomial.derivative ^ r : Module.End ℂ (Polynomial ℂ)) (Polynomial.fwdDiffLinearMap P) =
      Polynomial.fwdDiffLinearMap
        ((Polynomial.derivative ^ r : Module.End ℂ (Polynomial ℂ)) P) := by
  rw [Polynomial.fwdDiffLinearMap_apply, Polynomial.fwdDiffLinearMap_apply, map_sub,
    ← Polynomial.C_1, ← derivative_pow_comp_X_add_C, Polynomial.C_1]

/-- The umbral Bernoulli operator $\Omega_{\gamma}$ commutes with translation $X \mapsto X + c$
on $\mathbb{C}[X]$. -/
theorem umbralBernoulliOp_comp_X_add_C (γ c : ℂ) (P : Polynomial ℂ) :
    (umbralBernoulliOp γ P).comp (Polynomial.X + Polynomial.C c) =
      umbralBernoulliOp γ (P.comp (Polynomial.X + Polynomial.C c)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.add_comp, hp, hq]
  | monomial n a =>
    rw [← Polynomial.smul_X_eq_monomial, map_smul, Polynomial.smul_comp, Polynomial.smul_comp,
      map_smul, Polynomial.pow_comp, Polynomial.X_comp, umbralBernoulliOp_X_pow,
      umbralBernoulliOp_X_add_C_pow]

private lemma choose_succ_mul_descFactorial_mul_descFactorial
    {ℓ n r j : ℕ} (hj : j ≤ r + 1) :
    (r + 1).choose j * (ℓ + r).descFactorial (r + 1 - j) * (n + r).descFactorial j =
      (r + 1) * r.factorial * ((n + r).choose j * (ℓ + r).choose (r + 1 - j)) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  have hch : (r + 1).choose j * j.factorial * (r + 1 - j).factorial = (r + 1) * r.factorial := by
    rw [Nat.choose_mul_factorial_mul_factorial hj, Nat.factorial_succ]
  calc
    (r + 1).choose j * ((r + 1 - j).factorial * (ℓ + r).choose (r + 1 - j)) *
        (j.factorial * (n + r).choose j)
        = ((r + 1).choose j * j.factorial * (r + 1 - j).factorial) *
            ((n + r).choose j * (ℓ + r).choose (r + 1 - j)) := by ring
    _ = (r + 1) * r.factorial * ((n + r).choose j * (ℓ + r).choose (r + 1 - j)) := by
          rw [hch]

private lemma choose_mul_descFactorial_mul_descFactorial
    {a b r k : ℕ} (hk : k ≤ r) :
    r.choose k * a.descFactorial (r - k) * b.descFactorial k =
      r.factorial * (b.choose k * a.choose (r - k)) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  have hch : r.choose k * k.factorial * (r - k).factorial = r.factorial :=
    Nat.choose_mul_factorial_mul_factorial hk
  calc
    r.choose k * ((r - k).factorial * a.choose (r - k)) * (k.factorial * b.choose k)
        = (r.choose k * k.factorial * (r - k).factorial) * (b.choose k * a.choose (r - k)) := by
          ring
    _ = r.factorial * (b.choose k * a.choose (r - k)) := by rw [hch]

/-- Leibniz expansion in $\mathbb{C}[X]$ for
$(r!)^{-1} D^{r+1}\bigl((X + a)^{\ell + r}(X + b)^{n + r}\bigr)$. -/
theorem inv_factorial_smul_derivative_succ_mul_X_add_C_pow (a b : ℂ) (ℓ n r : ℕ) :
    (r.factorial : ℂ)⁻¹ •
      (Polynomial.derivative ^ (r + 1) : Module.End ℂ (Polynomial ℂ))
        ((Polynomial.X + Polynomial.C a) ^ (ℓ + r) *
          (Polynomial.X + Polynomial.C b) ^ (n + r)) =
      ((r + 1 : ℕ) : ℂ) •
        ∑ j ∈ Finset.range (r + 2),
          Polynomial.C ((Nat.choose (n + r) j : ℂ) * (Nat.choose (ℓ + r) (r + 1 - j) : ℂ)) *
            (Polynomial.X + Polynomial.C a) ^ (ℓ + j - 1) *
              (Polynomial.X + Polynomial.C b) ^ (n + r - j) := by
  have hr0 : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  rw [derivative_pow_apply, Polynomial.iterate_derivative_mul, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ r + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Polynomial.iterate_derivative_X_add_pow, Polynomial.iterate_derivative_X_add_pow]
  simp only [← Nat.cast_smul_eq_nsmul ℂ, smul_mul_assoc, mul_smul_comm, smul_smul]
  have hcomb :
      ((r.factorial : ℂ)⁻¹ *
        (((r + 1).choose j : ℂ) *
          (((n + r).descFactorial j : ℂ) * ((ℓ + r).descFactorial (r + 1 - j) : ℂ)))) =
        ((r + 1 : ℕ) : ℂ) *
          ((Nat.choose (n + r) j : ℂ) * (Nat.choose (ℓ + r) (r + 1 - j) : ℂ)) := by
    have hnat := congrArg (Nat.cast (R := ℂ))
      (choose_succ_mul_descFactorial_mul_descFactorial (ℓ := ℓ) (n := n) hjle)
    push_cast at hnat
    calc
      (r.factorial : ℂ)⁻¹ *
          (((r + 1).choose j : ℂ) *
            (((n + r).descFactorial j : ℂ) * ((ℓ + r).descFactorial (r + 1 - j) : ℂ)))
          = (r.factorial : ℂ)⁻¹ *
              (((r + 1).choose j : ℂ) * ((ℓ + r).descFactorial (r + 1 - j) : ℂ) *
                ((n + r).descFactorial j : ℂ)) := by ring
      _ = (r.factorial : ℂ)⁻¹ *
            ((r.factorial : ℂ) * (((r + 1 : ℕ) : ℂ) *
              ((Nat.choose (n + r) j : ℂ) * (Nat.choose (ℓ + r) (r + 1 - j) : ℂ)))) := by
            rw [hnat]; push_cast; ring
      _ = ((r + 1 : ℕ) : ℂ) *
            ((Nat.choose (n + r) j : ℂ) * (Nat.choose (ℓ + r) (r + 1 - j) : ℂ)) := by
            rw [inv_mul_cancel_left₀ hr0]
  rw [hcomb, ← smul_smul]
  congr 1
  rw [← Polynomial.smul_eq_C_mul, smul_mul_assoc]
  by_cases hℓj : ℓ + j = 0
  · have hℓ0 : ℓ = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hℓ0; subst hj0
    simp
  · have hexp : ℓ + r - (r + 1 - j) = ℓ + j - 1 := by omega
    rw [hexp]

/-- Evaluated Leibniz formula at $x \in \mathbb{C}$ using integer powers `zpow` for
$(r!)^{-1} D^{r+1}\bigl((X + a)^{\ell + r}(X + b)^{n + r}\bigr)(x)$. -/
theorem eval_inv_factorial_smul_derivative_succ_mul_X_add_C_pow (a b x : ℂ) (ℓ n r : ℕ) :
    ((r.factorial : ℂ)⁻¹ •
      (Polynomial.derivative ^ (r + 1) : Module.End ℂ (Polynomial ℂ))
        ((Polynomial.X + Polynomial.C a) ^ (ℓ + r) *
          (Polynomial.X + Polynomial.C b) ^ (n + r))).eval x =
      ((r + 1 : ℕ) : ℂ) *
        ∑ j ∈ Finset.range (r + 2),
          (Nat.choose (n + r) j : ℂ) * (Nat.choose (ℓ + r) (r + 1 - j) : ℂ) *
            (x + a) ^ ((ℓ : ℤ) + (j : ℤ) - 1) *
              (x + b) ^ ((n : ℤ) + (r : ℤ) - (j : ℤ)) := by
  rw [inv_factorial_smul_derivative_succ_mul_X_add_C_pow, Polynomial.eval_smul,
    Polynomial.eval_finsetSum, smul_eq_mul]
  refine congrArg (((r + 1 : ℕ) : ℂ) * ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
  have hjle : j ≤ r + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hℓj : ℓ + j = 0
  · have hℓ0 : ℓ = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hℓ0; subst hj0
    simp
  · by_cases hnr : n + r < j
    · simp [Nat.choose_eq_zero_of_lt hnr]
    · have hnrle : j ≤ n + r := Nat.le_of_not_lt hnr
      have h1 : ((ℓ + j - 1 : ℕ) : ℤ) = (ℓ : ℤ) + (j : ℤ) - 1 := by omega
      have h2 : ((n + r - j : ℕ) : ℤ) = (n : ℤ) + (r : ℤ) - (j : ℤ) := by omega
      rw [← h1, ← h2, zpow_natCast, zpow_natCast]
      simp [mul_assoc]

/-! ### 2. Main umbral identity (, , line 614) -/

/-- Shifted reflection identity for generalized Bernoulli polynomials:
$B_{n+k}^{(\alpha)}(\alpha + s - \lambda - x) = (-1)^{n+k} B_{n+k}^{(\alpha)}(x + \lambda - s)$.
-/
theorem eval_genBernoulliPoly_shifted_sub (α lam x : ℂ) (n k s : ℕ) :
    (genBernoulliPoly α (n + k)).eval (α + (s : ℂ) - lam - x) =
      (-1 : ℂ) ^ (n + k) * (genBernoulliPoly α (n + k)).eval (x + lam - (s : ℂ)) := by
  rw [show α + (s : ℂ) - lam - x = α - (x + lam - (s : ℂ)) by ring, eval_genBernoulliPoly_sub]

/-- Polynomial shifted reflection identity in $\mathbb{C}[X]$:
$B_{n+k}^{(\alpha)}(\alpha + s - \lambda - X) =
(-1)^{n+k} B_{n+k}^{(\alpha)}(X + \lambda - s)$. -/
theorem genBernoulliPoly_comp_shifted_sub (α lam : ℂ) (n k s : ℕ) :
    (genBernoulliPoly α (n + k)).comp (Polynomial.C (α + (s : ℂ) - lam) - Polynomial.X) =
      (-1 : Polynomial ℂ) ^ (n + k) *
        (genBernoulliPoly α (n + k)).comp (Polynomial.X + Polynomial.C (lam - (s : ℂ))) := by
  apply Polynomial.funext
  intro x
  simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one,
    Polynomial.eval_add]
  rw [eval_genBernoulliPoly_shifted_sub, show x + (lam - (s : ℂ)) = x + lam - (s : ℂ) by ring]

private noncomputable def shiftedProdPoly (lam : ℂ) (ℓ n r k : ℕ) : Polynomial ℂ :=
  (Polynomial.X - Polynomial.C (k : ℂ)) ^ (ℓ + r) *
    (Polynomial.X + Polynomial.C lam - Polynomial.C (k : ℂ)) ^ (n + r)

private lemma fwdDiffLinearMap_shiftedProdPoly (lam : ℂ) (ℓ n r : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Polynomial.fwdDiffLinearMap (shiftedProdPoly lam ℓ n r k) =
      shiftedProdPoly lam ℓ n r (k - 1) - shiftedProdPoly lam ℓ n r k := by
  have hkcast : ((k - 1 : ℕ) : ℂ) + 1 = (k : ℂ) := by
    norm_cast
    omega
  rw [Polynomial.fwdDiffLinearMap_apply, shiftedProdPoly, shiftedProdPoly]
  congr 1
  simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.add_comp,
    Polynomial.X_comp, Polynomial.C_comp]
  rw [← hkcast, map_add, map_one]
  congr 2 <;> ring

private lemma fwdDiffLinearMap_sum_Icc_shiftedProdPoly (lam : ℂ) (ℓ n r s : ℕ) :
    Polynomial.fwdDiffLinearMap (∑ k ∈ Finset.Icc 1 s, shiftedProdPoly lam ℓ n r k) =
      shiftedProdPoly lam ℓ n r 0 - shiftedProdPoly lam ℓ n r s := by
  induction s with
  | zero =>
    simp
  | succ s ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ s + 1), map_add, ih,
      fwdDiffLinearMap_shiftedProdPoly lam ℓ n r (by omega), Nat.add_sub_cancel]
    ring

private lemma umbralBernoulliOp_inv_factorial_deriv_shiftedProdPoly_zero
    (α lam : ℂ) (ℓ n r : ℕ) :
    umbralBernoulliOp α
        ((r.factorial : ℂ)⁻¹ •
          (Polynomial.derivative ^ r : Module.End ℂ (Polynomial ℂ))
            (shiftedProdPoly lam ℓ n r 0)) =
      ∑ k ∈ Finset.range (n + r + 1),
        Polynomial.C (lam ^ (n + r - k) * (Nat.choose (n + r) k : ℂ) *
          (Nat.choose (ℓ + k + r) r : ℂ)) * genBernoulliPoly α (ℓ + k) := by
  have hexp :
      shiftedProdPoly lam ℓ n r 0 =
        ∑ k ∈ Finset.range (n + r + 1),
          (lam ^ (n + r - k) * (Nat.choose (n + r) k : ℂ)) • Polynomial.X ^ (ℓ + k + r) := by
    rw [shiftedProdPoly, Nat.cast_zero, Polynomial.C_0, sub_zero, sub_zero, add_pow,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.smul_eq_C_mul, ← Polynomial.C_eq_natCast, ← Polynomial.C_pow, map_mul, map_pow]
    have hpow :
        (Polynomial.X : Polynomial ℂ) ^ (ℓ + r) * Polynomial.X ^ k =
          Polynomial.X ^ (ℓ + k + r) := by
      rw [← pow_add, show ℓ + r + k = ℓ + k + r by omega]
    calc
      Polynomial.X ^ (ℓ + r) *
          (Polynomial.X ^ k * Polynomial.C lam ^ (n + r - k) * Polynomial.C ((n + r).choose k : ℂ))
          = (Polynomial.C lam ^ (n + r - k) * Polynomial.C ((n + r).choose k : ℂ)) *
              (Polynomial.X ^ (ℓ + r) * Polynomial.X ^ k) := by ring
      _ = Polynomial.C lam ^ (n + r - k) * Polynomial.C ((n + r).choose k : ℂ) *
            Polynomial.X ^ (ℓ + k + r) := by rw [hpow, mul_assoc]
  rw [hexp, map_sum, Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul (Polynomial.derivative ^ r : Module.End ℂ (Polynomial ℂ)),
    smul_comm (r.factorial : ℂ)⁻¹, inv_factorial_smul_derivative_pow_X_pow, map_smul, map_smul,
    umbralBernoulliOp_X_pow, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, ← mul_assoc,
    ← map_mul, mul_assoc]

private lemma neg_umbralBernoulliOp_inv_factorial_deriv_shiftedProdPoly_s
    (α lam : ℂ) (ℓ n r s : ℕ) :
    -umbralBernoulliOp α
        ((r.factorial : ℂ)⁻¹ •
          (Polynomial.derivative ^ r : Module.End ℂ (Polynomial ℂ))
            (shiftedProdPoly lam ℓ n r s)) =
      Polynomial.C ((-1 : ℂ) ^ (ℓ + n + r + 1)) *
        ∑ k ∈ Finset.range (ℓ + r + 1),
          Polynomial.C (lam ^ (ℓ + r - k) * (Nat.choose (ℓ + r) k : ℂ) *
            (Nat.choose (n + k + r) r : ℂ)) *
            (genBernoulliPoly α (n + k)).comp
              (Polynomial.C (α + (s : ℂ) - lam) - Polynomial.X) := by
  have hY :
      Polynomial.X - Polynomial.C (s : ℂ) =
        (Polynomial.X + Polynomial.C (lam - (s : ℂ))) + Polynomial.C (-lam) := by
    rw [map_neg, map_sub]
    ring
  have hZ :
      Polynomial.X + Polynomial.C lam - Polynomial.C (s : ℂ) =
        Polynomial.X + Polynomial.C (lam - (s : ℂ)) := by
    rw [map_sub]
    ring
  have hexp :
      shiftedProdPoly lam ℓ n r s =
        ∑ k ∈ Finset.range (ℓ + r + 1),
          ((-lam) ^ (ℓ + r - k) * (Nat.choose (ℓ + r) k : ℂ)) •
            (Polynomial.X + Polynomial.C (lam - (s : ℂ))) ^ (n + k + r) := by
    rw [shiftedProdPoly, hY, hZ, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.smul_eq_C_mul, ← Polynomial.C_eq_natCast, ← Polynomial.C_pow]
    have hpow :
        (Polynomial.X + Polynomial.C (lam - (s : ℂ))) ^ k *
            (Polynomial.X + Polynomial.C (lam - (s : ℂ))) ^ (n + r) =
          (Polynomial.X + Polynomial.C (lam - (s : ℂ))) ^ (n + k + r) := by
      rw [← pow_add, show k + (n + r) = n + k + r by omega]
    rw [map_mul, map_pow]
    calc
      (Polynomial.X + Polynomial.C (lam - (s : ℂ))) ^ k * Polynomial.C (-lam) ^ (ℓ + r - k) *
          Polynomial.C ((ℓ + r).choose k : ℂ) *
            (Polynomial.X + Polynomial.C (lam - (s : ℂ))) ^ (n + r)
          = (Polynomial.C (-lam) ^ (ℓ + r - k) * Polynomial.C ((ℓ + r).choose k : ℂ)) *
              ((Polynomial.X + Polynomial.C (lam - (s : ℂ))) ^ k *
                (Polynomial.X + Polynomial.C (lam - (s : ℂ))) ^ (n + r)) := by ring
      _ = Polynomial.C (-lam) ^ (ℓ + r - k) * Polynomial.C ((ℓ + r).choose k : ℂ) *
            (Polynomial.X + Polynomial.C (lam - (s : ℂ))) ^ (n + k + r) := by
            rw [hpow, mul_assoc]
  rw [hexp, map_sum, Finset.smul_sum, map_sum, ← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ ℓ + r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [map_smul (Polynomial.derivative ^ r : Module.End ℂ (Polynomial ℂ)),
    smul_comm (r.factorial : ℂ)⁻¹, inv_factorial_smul_derivative_pow_X_add_C_pow,
    Nat.add_sub_cancel, map_smul, map_smul, umbralBernoulliOp_X_add_C_pow]
  have href :
      (genBernoulliPoly α (n + k)).comp (Polynomial.X + Polynomial.C (lam - (s : ℂ))) =
        (-1 : Polynomial ℂ) ^ (n + k) *
          (genBernoulliPoly α (n + k)).comp (Polynomial.C (α + (s : ℂ) - lam) - Polynomial.X) := by
    have hcomp := genBernoulliPoly_comp_shifted_sub α lam n k s
    have hmul := congrArg ((-1 : Polynomial ℂ) ^ (n + k) * ·) hcomp
    have hsq : (-1 : Polynomial ℂ) ^ (n + k) * (-1 : Polynomial ℂ) ^ (n + k) = 1 := by
      rw [← mul_pow]
      norm_num
    rw [← mul_assoc, hsq, one_mul] at hmul
    exact hmul.symm
  have hneg : (-lam) ^ (ℓ + r - k) = (-1 : ℂ) ^ (ℓ + r - k) * lam ^ (ℓ + r - k) := by
    rw [neg_eq_neg_one_mul, mul_pow]
  have hsign :
      -((-1 : ℂ) ^ (ℓ + r - k) * (-1 : ℂ) ^ (n + k)) = (-1 : ℂ) ^ (ℓ + n + r + 1) := by
    rw [← pow_add, show ℓ + r - k + (n + k) = ℓ + n + r by omega, pow_succ, mul_neg_one]
  rw [href, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, hneg,
    show (-1 : Polynomial ℂ) ^ (n + k) = Polynomial.C ((-1 : ℂ) ^ (n + k)) by simp]
  calc
    -(Polynomial.C ((-1 : ℂ) ^ (ℓ + r - k) * lam ^ (ℓ + r - k) * ((ℓ + r).choose k : ℂ)) *
        (Polynomial.C ((n + k + r).choose r : ℂ) *
          (Polynomial.C ((-1 : ℂ) ^ (n + k)) *
            (genBernoulliPoly α (n + k)).comp
              (Polynomial.C (α + (s : ℂ) - lam) - Polynomial.X))))
        = Polynomial.C (-((-1 : ℂ) ^ (ℓ + r - k) * (-1 : ℂ) ^ (n + k))) *
            (Polynomial.C (lam ^ (ℓ + r - k) * ((ℓ + r).choose k : ℂ) *
              ((n + k + r).choose r : ℂ)) *
              (genBernoulliPoly α (n + k)).comp
                (Polynomial.C (α + (s : ℂ) - lam) - Polynomial.X)) := by
            simp only [map_neg, map_mul]
            ring
    _ = Polynomial.C ((-1 : ℂ) ^ (ℓ + n + r + 1)) *
          (Polynomial.C (lam ^ (ℓ + r - k) * ((ℓ + r).choose k : ℂ) *
            ((n + k + r).choose r : ℂ)) *
            (genBernoulliPoly α (n + k)).comp
              (Polynomial.C (α + (s : ℂ) - lam) - Polynomial.X)) := by
          rw [hsign]

/-- Polynomial form of the main umbral identity for generalized Bernoulli polynomials in
$\mathbb{C}[X]$. -/
theorem main_identity_poly (α lam : ℂ) (ℓ n r s : ℕ) :
    (∑ k ∈ Finset.range (n + r + 1),
      Polynomial.C (lam ^ (n + r - k) * (Nat.choose (n + r) k : ℂ) *
        (Nat.choose (ℓ + k + r) r : ℂ)) * genBernoulliPoly α (ℓ + k)) +
    Polynomial.C ((-1 : ℂ) ^ (ℓ + n + r + 1)) *
      (∑ k ∈ Finset.range (ℓ + r + 1),
        Polynomial.C (lam ^ (ℓ + r - k) * (Nat.choose (ℓ + r) k : ℂ) *
          (Nat.choose (n + k + r) r : ℂ)) *
          (genBernoulliPoly α (n + k)).comp
            (Polynomial.C (α + (s : ℂ) - lam) - Polynomial.X)) =
    umbralBernoulliOp (α - 1)
      ((r.factorial : ℂ)⁻¹ •
        (Polynomial.derivative ^ (r + 1) : Module.End ℂ (Polynomial ℂ))
          (∑ k ∈ Finset.Icc 1 s,
            (Polynomial.X - Polynomial.C (k : ℂ)) ^ (ℓ + r) *
              (Polynomial.X + Polynomial.C lam - Polynomial.C (k : ℂ)) ^ (n + r))) := by
  let S : Polynomial ℂ := ∑ k ∈ Finset.Icc 1 s, shiftedProdPoly lam ℓ n r k
  let P : Polynomial ℂ :=
    (r.factorial : ℂ)⁻¹ • (Polynomial.derivative ^ r : Module.End ℂ (Polynomial ℂ)) S
  have hinter :
      umbralBernoulliOp α (Polynomial.fwdDiffLinearMap P) =
        umbralBernoulliOp (α - 1) (Polynomial.derivative P) :=
    umbralBernoulliOp_fwdDiffLinearMap_apply α P
  have hLHS :
      umbralBernoulliOp α (Polynomial.fwdDiffLinearMap P) =
        (∑ k ∈ Finset.range (n + r + 1),
          Polynomial.C (lam ^ (n + r - k) * (Nat.choose (n + r) k : ℂ) *
            (Nat.choose (ℓ + k + r) r : ℂ)) * genBernoulliPoly α (ℓ + k)) +
        Polynomial.C ((-1 : ℂ) ^ (ℓ + n + r + 1)) *
          (∑ k ∈ Finset.range (ℓ + r + 1),
            Polynomial.C (lam ^ (ℓ + r - k) * (Nat.choose (ℓ + r) k : ℂ) *
              (Nat.choose (n + k + r) r : ℂ)) *
              (genBernoulliPoly α (n + k)).comp
                (Polynomial.C (α + (s : ℂ) - lam) - Polynomial.X)) := by
    rw [show Polynomial.fwdDiffLinearMap P =
        (r.factorial : ℂ)⁻¹ •
          (Polynomial.derivative ^ r : Module.End ℂ (Polynomial ℂ))
            (Polynomial.fwdDiffLinearMap S) by
          dsimp only [P]
          rw [map_smul, ← derivative_pow_fwdDiffLinearMap],
      show Polynomial.fwdDiffLinearMap S =
        shiftedProdPoly lam ℓ n r 0 - shiftedProdPoly lam ℓ n r s by
          exact fwdDiffLinearMap_sum_Icc_shiftedProdPoly lam ℓ n r s,
      map_sub, smul_sub, map_sub,
      umbralBernoulliOp_inv_factorial_deriv_shiftedProdPoly_zero, sub_eq_add_neg,
      neg_umbralBernoulliOp_inv_factorial_deriv_shiftedProdPoly_s]
  have hRHS :
      umbralBernoulliOp (α - 1) (Polynomial.derivative P) =
        umbralBernoulliOp (α - 1)
          ((r.factorial : ℂ)⁻¹ •
            (Polynomial.derivative ^ (r + 1) : Module.End ℂ (Polynomial ℂ))
              (∑ k ∈ Finset.Icc 1 s,
                (Polynomial.X - Polynomial.C (k : ℂ)) ^ (ℓ + r) *
                  (Polynomial.X + Polynomial.C lam - Polynomial.C (k : ℂ)) ^ (n + r))) := by
    dsimp only [P, S]
    rw [map_smul, ← mul_apply_eq_comp, ← pow_succ']
    rfl
  exact hLHS.symm.trans (hinter.trans hRHS)

/-- Evaluated form of the main umbral identity for generalized Bernoulli polynomials at
$x \in \mathbb{C}$. -/
theorem main_identity_eval (α lam x : ℂ) (ℓ n r s : ℕ) :
    (∑ k ∈ Finset.range (n + r + 1),
      lam ^ (n + r - k) * (Nat.choose (n + r) k : ℂ) *
        (Nat.choose (ℓ + k + r) r : ℂ) * (genBernoulliPoly α (ℓ + k)).eval x) +
    (-1 : ℂ) ^ (ℓ + n + r + 1) *
      (∑ k ∈ Finset.range (ℓ + r + 1),
        lam ^ (ℓ + r - k) * (Nat.choose (ℓ + r) k : ℂ) *
          (Nat.choose (n + k + r) r : ℂ) *
            (genBernoulliPoly α (n + k)).eval (α + (s : ℂ) - lam - x)) =
    (umbralBernoulliOp (α - 1)
      ((r.factorial : ℂ)⁻¹ •
        (Polynomial.derivative ^ (r + 1) : Module.End ℂ (Polynomial ℂ))
          (∑ k ∈ Finset.Icc 1 s,
            (Polynomial.X - Polynomial.C (k : ℂ)) ^ (ℓ + r) *
              (Polynomial.X + Polynomial.C lam - Polynomial.C (k : ℂ)) ^ (n + r)))).eval x := by
  have h := congrArg (Polynomial.eval x) (main_identity_poly α lam ℓ n r s)
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_finsetSum, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
    mul_assoc] using h

/-- Bilateral sum `bernoulliSum` formulation of the main umbral identity at
$z = \alpha + s - \lambda - x$. -/
theorem bernoulliSum_main_identity (α lam x : ℂ) (ℓ n r s : ℕ) :
    bernoulliSum α n ℓ r lam x (α + (s : ℂ) - lam - x) =
      (umbralBernoulliOp (α - 1)
        ((r.factorial : ℂ)⁻¹ •
          (Polynomial.derivative ^ (r + 1) : Module.End ℂ (Polynomial ℂ))
            (∑ k ∈ Finset.Icc 1 s,
              (Polynomial.X - Polynomial.C (k : ℂ)) ^ (ℓ + r) *
                (Polynomial.X + Polynomial.C lam - Polynomial.C (k : ℂ)) ^ (n + r)))).eval x := by
  rw [bernoulliSum_def]
  exact main_identity_eval α lam x ℓ n r s

/-! ### 3. Application 1: generalization of Gessel's identity -/

/-- Polynomial form in $\mathbb{C}[X]$ of the generalization of Gessel's identity to classical
Bernoulli polynomials ($\alpha = 1$). -/
theorem application_one_gessel_poly (lam : ℂ) (ℓ n r s : ℕ) :
    (∑ k ∈ Finset.range (n + r + 1),
      Polynomial.C (lam ^ (n + r - k) * (Nat.choose (n + r) k : ℂ) *
        (Nat.choose (ℓ + k + r) r : ℂ)) *
        (Polynomial.bernoulli (ℓ + k)).map (algebraMap ℚ ℂ)) +
    Polynomial.C ((-1 : ℂ) ^ (ℓ + n + r + 1)) *
      (∑ k ∈ Finset.range (ℓ + r + 1),
        Polynomial.C (lam ^ (ℓ + r - k) * (Nat.choose (ℓ + r) k : ℂ) *
          (Nat.choose (n + k + r) r : ℂ)) *
          ((Polynomial.bernoulli (n + k)).map (algebraMap ℚ ℂ)).comp
            (Polynomial.C (1 + (s : ℂ) - lam) - Polynomial.X)) =
    ((r + 1 : ℕ) : ℂ) •
      ∑ k ∈ Finset.Icc 1 s, ∑ j ∈ Finset.range (r + 2),
        Polynomial.C ((Nat.choose (n + r) j : ℂ) * (Nat.choose (ℓ + r) (r + 1 - j) : ℂ)) *
          (Polynomial.X - Polynomial.C (k : ℂ)) ^ (ℓ + j - 1) *
            (Polynomial.X + Polynomial.C lam - Polynomial.C (k : ℂ)) ^ (n + r - j) := by
  have h := main_identity_poly 1 lam ℓ n r s
  simp only [genBernoulliPoly_one_left, sub_self, umbralBernoulliOp_zero,
    LinearMap.id_apply, map_sum, Finset.smul_sum] at h
  rw [h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm := inv_factorial_smul_derivative_succ_mul_X_add_C_pow (-(k : ℂ)) (lam - (k : ℂ)) ℓ n r
  have ha : Polynomial.X + Polynomial.C (-(k : ℂ)) = Polynomial.X - Polynomial.C (k : ℂ) := by
    rw [map_neg, sub_eq_add_neg]
  have hb :
      Polynomial.X + Polynomial.C (lam - (k : ℂ)) =
        Polynomial.X + Polynomial.C lam - Polynomial.C (k : ℂ) := by
    rw [map_sub, add_sub_assoc]
  rw [ha, hb] at hterm
  exact hterm

/-- Evaluated form of the generalization of Gessel's identity to classical Bernoulli polynomials
`Polynomial.bernoulli` at $x \in \mathbb{C}$, with `zpow` exponents on the right-hand side. -/
theorem application_one_gessel_poly_eval (lam x : ℂ) (ℓ n r s : ℕ) :
    (∑ k ∈ Finset.range (n + r + 1),
      lam ^ (n + r - k) * (Nat.choose (n + r) k : ℂ) *
        (Nat.choose (ℓ + k + r) r : ℂ) *
          Polynomial.aeval x (Polynomial.bernoulli (ℓ + k))) +
    (-1 : ℂ) ^ (ℓ + n + r + 1) *
      (∑ k ∈ Finset.range (ℓ + r + 1),
        lam ^ (ℓ + r - k) * (Nat.choose (ℓ + r) k : ℂ) *
          (Nat.choose (n + k + r) r : ℂ) *
            Polynomial.aeval (1 + (s : ℂ) - lam - x) (Polynomial.bernoulli (n + k))) =
    ((r + 1 : ℕ) : ℂ) *
      ∑ k ∈ Finset.Icc 1 s, ∑ j ∈ Finset.range (r + 2),
        (Nat.choose (n + r) j : ℂ) * (Nat.choose (ℓ + r) (r + 1 - j) : ℂ) *
          (x - (k : ℂ)) ^ ((ℓ : ℤ) + (j : ℤ) - 1) *
            (x + lam - (k : ℂ)) ^ ((n : ℤ) + (r : ℤ) - (j : ℤ)) := by
  have h := main_identity_eval 1 lam x ℓ n r s
  simp only [eval_genBernoulliPoly_one_left, sub_self, umbralBernoulliOp_zero,
    LinearMap.id_apply] at h
  rw [h, map_sum, Finset.smul_sum, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have heval := eval_inv_factorial_smul_derivative_succ_mul_X_add_C_pow
    (-(k : ℂ)) (lam - (k : ℂ)) x ℓ n r
  have ha : Polynomial.X + Polynomial.C (-(k : ℂ)) = Polynomial.X - Polynomial.C (k : ℂ) := by
    rw [map_neg, sub_eq_add_neg]
  have hb :
      Polynomial.X + Polynomial.C (lam - (k : ℂ)) =
        Polynomial.X + Polynomial.C lam - Polynomial.C (k : ℂ) := by
    rw [map_sub, add_sub_assoc]
  rw [ha, hb] at heval
  rw [heval]
  refine congrArg (((r + 1 : ℕ) : ℂ) * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [show x + -(k : ℂ) = x - (k : ℂ) by ring,
    show x + (lam - (k : ℂ)) = x + lam - (k : ℂ) by ring]

/-- Bilateral sum `bernoulliSum 1` form of the generalized Gessel identity at
$z = 1 + s - \lambda - x$. -/
theorem bernoulliSum_one_shifted_eq (lam x : ℂ) (ℓ n r s : ℕ) :
    bernoulliSum 1 n ℓ r lam x (1 + (s : ℂ) - lam - x) =
      ((r + 1 : ℕ) : ℂ) *
        ∑ k ∈ Finset.Icc 1 s, ∑ j ∈ Finset.range (r + 2),
          (Nat.choose (n + r) j : ℂ) * (Nat.choose (ℓ + r) (r + 1 - j) : ℂ) *
            (x - (k : ℂ)) ^ ((ℓ : ℤ) + (j : ℤ) - 1) *
              (x + lam - (k : ℂ)) ^ ((n : ℤ) + (r : ℤ) - (j : ℤ)) := by
  rw [bernoulliSum_one_eq]
  exact application_one_gessel_poly_eval lam x ℓ n r s

/-! ### 4. Application 2: generalizations of Nielsen's and Agoh's identities -/

/-- Polynomial form in $\mathbb{C}[X]$ of the shifted generalized Nielsen–Agoh corollary
($\lambda = m - 2\beta$, $s = 1$, $X \mapsto X + \beta$). -/
theorem corollaire_one_nielsen_agoh_poly (α β : ℂ) (ℓ n m r : ℕ) :
    (∑ k ∈ Finset.range (n + r + 1),
      Polynomial.C (((m : ℂ) - 2 * β) ^ (n + r - k) * (Nat.choose (n + r) k : ℂ) *
        (Nat.choose (ℓ + k + r) r : ℂ)) *
        (genBernoulliPoly α (ℓ + k)).comp (Polynomial.X + Polynomial.C β)) -
    (∑ k ∈ Finset.range (ℓ + r + 1),
      Polynomial.C ((-1 : ℂ) ^ (r + ℓ + k) * ((m : ℂ) - 2 * β) ^ (ℓ + r - k) *
        (Nat.choose (ℓ + r) k : ℂ) * (Nat.choose (n + k + r) r : ℂ)) *
        (genBernoulliPoly α (n + k)).comp
          (Polynomial.X - Polynomial.C β + Polynomial.C (m : ℂ) - 1)) =
    umbralBernoulliOp (α - 1)
      ((r.factorial : ℂ)⁻¹ •
        (Polynomial.derivative ^ (r + 1) : Module.End ℂ (Polynomial ℂ))
          ((Polynomial.X + Polynomial.C β - 1) ^ (ℓ + r) *
            (Polynomial.X - Polynomial.C β + Polynomial.C (m : ℂ) - 1) ^ (n + r))) := by
  have h := congrArg (fun P : Polynomial ℂ ↦ P.comp (Polynomial.X + Polynomial.C β))
    (main_identity_poly α ((m : ℂ) - 2 * β) ℓ n r 1)
  rw [Polynomial.add_comp, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.sum_comp] at h
  have hLHS1 :
      (∑ k ∈ Finset.range (n + r + 1),
        (Polynomial.C (((m : ℂ) - 2 * β) ^ (n + r - k) * (Nat.choose (n + r) k : ℂ) *
          (Nat.choose (ℓ + k + r) r : ℂ)) * genBernoulliPoly α (ℓ + k)).comp
            (Polynomial.X + Polynomial.C β)) =
        ∑ k ∈ Finset.range (n + r + 1),
          Polynomial.C (((m : ℂ) - 2 * β) ^ (n + r - k) * (Nat.choose (n + r) k : ℂ) *
            (Nat.choose (ℓ + k + r) r : ℂ)) *
            (genBernoulliPoly α (ℓ + k)).comp (Polynomial.X + Polynomial.C β) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp]
  have hLHS2 :
      Polynomial.C ((-1 : ℂ) ^ (ℓ + n + r + 1)) *
        (∑ k ∈ Finset.range (ℓ + r + 1),
          (Polynomial.C (((m : ℂ) - 2 * β) ^ (ℓ + r - k) * (Nat.choose (ℓ + r) k : ℂ) *
            (Nat.choose (n + k + r) r : ℂ)) *
            (genBernoulliPoly α (n + k)).comp
              (Polynomial.C (α + ((1 : ℕ) : ℂ) - ((m : ℂ) - 2 * β)) - Polynomial.X)).comp
              (Polynomial.X + Polynomial.C β)) =
        -(∑ k ∈ Finset.range (ℓ + r + 1),
          Polynomial.C ((-1 : ℂ) ^ (r + ℓ + k) * ((m : ℂ) - 2 * β) ^ (ℓ + r - k) *
            (Nat.choose (ℓ + r) k : ℂ) * (Nat.choose (n + k + r) r : ℂ)) *
            (genBernoulliPoly α (n + k)).comp
              (Polynomial.X - Polynomial.C β + Polynomial.C (m : ℂ) - 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.comp_assoc, Polynomial.sub_comp,
      Polynomial.C_comp, Polynomial.X_comp]
    have href :
        (genBernoulliPoly α (n + k)).comp
            (Polynomial.C (α + ((1 : ℕ) : ℂ) - ((m : ℂ) - 2 * β)) -
              (Polynomial.X + Polynomial.C β)) =
          (-1 : Polynomial ℂ) ^ (n + k) *
            (genBernoulliPoly α (n + k)).comp
              (Polynomial.X - Polynomial.C β + Polynomial.C (m : ℂ) - 1) := by
      have hsub :
          Polynomial.C (α + ((1 : ℕ) : ℂ) - ((m : ℂ) - 2 * β)) - (Polynomial.X + Polynomial.C β) =
            (Polynomial.C α - Polynomial.X).comp
              (Polynomial.X - Polynomial.C β + Polynomial.C (m : ℂ) - 1) := by
        rw [Polynomial.sub_comp, Polynomial.C_comp, Polynomial.X_comp]
        simp only [Nat.cast_one, map_add, map_sub, map_mul, map_ofNat, Polynomial.C_1]
        ring
      rw [hsub, ← Polynomial.comp_assoc, genBernoulliPoly_comp_C_sub_X, Polynomial.mul_comp,
        Polynomial.pow_comp, Polynomial.neg_comp, Polynomial.one_comp]
    have hsign :
        (-1 : ℂ) ^ (ℓ + n + r + 1) * (-1 : ℂ) ^ (n + k) = -((-1 : ℂ) ^ (r + ℓ + k)) := by
      rw [← pow_add, show ℓ + n + r + 1 + (n + k) = 2 * n + (r + ℓ + k) + 1 by omega,
        pow_add, pow_add, pow_mul]
      norm_num
    rw [href, show (-1 : Polynomial ℂ) ^ (n + k) = Polynomial.C ((-1 : ℂ) ^ (n + k)) by simp]
    simp only [← mul_assoc, ← map_mul]
    rw [← neg_mul, ← map_neg]
    congr 2
    linear_combination (((m : ℂ) - 2 * β) ^ (ℓ + r - k) * (Nat.choose (ℓ + r) k : ℂ) *
      (Nat.choose (n + k + r) r : ℂ)) * hsign
  have hRHS :
      (umbralBernoulliOp (α - 1)
        ((r.factorial : ℂ)⁻¹ •
          (Polynomial.derivative ^ (r + 1) : Module.End ℂ (Polynomial ℂ))
            (∑ k ∈ Finset.Icc (1 : ℕ) 1,
              (Polynomial.X - Polynomial.C (k : ℂ)) ^ (ℓ + r) *
                (Polynomial.X + Polynomial.C ((m : ℂ) - 2 * β) -
                  Polynomial.C (k : ℂ)) ^ (n + r)))).comp
          (Polynomial.X + Polynomial.C β) =
        umbralBernoulliOp (α - 1)
          ((r.factorial : ℂ)⁻¹ •
            (Polynomial.derivative ^ (r + 1) : Module.End ℂ (Polynomial ℂ))
              ((Polynomial.X + Polynomial.C β - 1) ^ (ℓ + r) *
                (Polynomial.X - Polynomial.C β + Polynomial.C (m : ℂ) - 1) ^ (n + r))) := by
    have hcomp :
        ((Polynomial.X - Polynomial.C ((1 : ℕ) : ℂ)) ^ (ℓ + r) *
          (Polynomial.X + Polynomial.C ((m : ℂ) - 2 * β) -
            Polynomial.C ((1 : ℕ) : ℂ)) ^ (n + r)).comp (Polynomial.X + Polynomial.C β) =
          (Polynomial.X + Polynomial.C β - 1) ^ (ℓ + r) *
            (Polynomial.X - Polynomial.C β + Polynomial.C (m : ℂ) - 1) ^ (n + r) := by
      simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.add_comp,
        Polynomial.X_comp, Polynomial.C_comp]
      simp only [Nat.cast_one, Polynomial.C_1, map_sub, map_mul, map_ofNat]
      congr 2
      ring
    rw [Finset.Icc_self, Finset.sum_singleton, umbralBernoulliOp_comp_X_add_C, Polynomial.smul_comp,
      derivative_pow_comp_X_add_C, hcomp]
  rw [hLHS1, hLHS2, ← sub_eq_add_neg, hRHS] at h
  exact h

/-- Evaluated form at $x \in \mathbb{C}$ of the shifted generalized Nielsen–Agoh corollary. -/
theorem corollaire_one_nielsen_agoh_eval (α β x : ℂ) (ℓ n m r : ℕ) :
    (∑ k ∈ Finset.range (n + r + 1),
      ((m : ℂ) - 2 * β) ^ (n + r - k) * (Nat.choose (n + r) k : ℂ) *
        (Nat.choose (ℓ + k + r) r : ℂ) *
          (genBernoulliPoly α (ℓ + k)).eval (x + β)) -
    (∑ k ∈ Finset.range (ℓ + r + 1),
      (-1 : ℂ) ^ (r + ℓ + k) * ((m : ℂ) - 2 * β) ^ (ℓ + r - k) *
        (Nat.choose (ℓ + r) k : ℂ) * (Nat.choose (n + k + r) r : ℂ) *
          (genBernoulliPoly α (n + k)).eval (x - β + (m : ℂ) - 1)) =
    (umbralBernoulliOp (α - 1)
      ((r.factorial : ℂ)⁻¹ •
        (Polynomial.derivative ^ (r + 1) : Module.End ℂ (Polynomial ℂ))
          ((Polynomial.X + Polynomial.C β - 1) ^ (ℓ + r) *
            (Polynomial.X - Polynomial.C β + Polynomial.C (m : ℂ) - 1) ^ (n + r)))).eval x := by
  have h := congrArg (Polynomial.eval x) (corollaire_one_nielsen_agoh_poly α β ℓ n m r)
  simpa only [Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, mul_assoc] using h

/-- Derivative form of Nielsen's classical Bernoulli polynomial identity
($\alpha = 1, m = 1$). -/
theorem nielsen_identity_derivative_eval (β x : ℂ) (ℓ n r : ℕ) :
    (∑ k ∈ Finset.range (n + r + 1),
      (1 - 2 * β) ^ (n + r - k) * (Nat.choose (n + r) k : ℂ) *
        (Nat.choose (ℓ + k + r) r : ℂ) *
          Polynomial.aeval (x + β) (Polynomial.bernoulli (ℓ + k))) -
    (∑ k ∈ Finset.range (ℓ + r + 1),
      (-1 : ℂ) ^ (r + ℓ + k) * (1 - 2 * β) ^ (ℓ + r - k) *
        (Nat.choose (ℓ + r) k : ℂ) * (Nat.choose (n + k + r) r : ℂ) *
          Polynomial.aeval (x - β) (Polynomial.bernoulli (n + k))) =
    ((r.factorial : ℂ)⁻¹ •
      (Polynomial.derivative ^ (r + 1) : Module.End ℂ (Polynomial ℂ))
        ((Polynomial.X + Polynomial.C β - 1) ^ (ℓ + r) *
          (Polynomial.X - Polynomial.C β) ^ (n + r))).eval x := by
  have h := corollaire_one_nielsen_agoh_eval 1 β x ℓ n 1 r
  simpa only [Nat.cast_one, eval_genBernoulliPoly_one_left, add_sub_cancel_right, sub_self,
    umbralBernoulliOp_zero, LinearMap.id_apply, Polynomial.C_1] using h

/-- Explicit Leibniz `zpow` form of Nielsen's classical Bernoulli polynomial identity
($\alpha = 1, m = 1$). -/
theorem nielsen_identity_eval (β x : ℂ) (ℓ n r : ℕ) :
    (∑ k ∈ Finset.range (n + r + 1),
      (1 - 2 * β) ^ (n + r - k) * (Nat.choose (n + r) k : ℂ) *
        (Nat.choose (ℓ + k + r) r : ℂ) *
          Polynomial.aeval (x + β) (Polynomial.bernoulli (ℓ + k))) -
    (∑ k ∈ Finset.range (ℓ + r + 1),
      (-1 : ℂ) ^ (r + ℓ + k) * (1 - 2 * β) ^ (ℓ + r - k) *
        (Nat.choose (ℓ + r) k : ℂ) * (Nat.choose (n + k + r) r : ℂ) *
          Polynomial.aeval (x - β) (Polynomial.bernoulli (n + k))) =
    ((r + 1 : ℕ) : ℂ) *
      ∑ j ∈ Finset.range (r + 2),
        (Nat.choose (n + r) j : ℂ) * (Nat.choose (ℓ + r) (r + 1 - j) : ℂ) *
          (x + β - 1) ^ ((ℓ : ℤ) + (j : ℤ) - 1) *
            (x - β) ^ ((n : ℤ) + (r : ℤ) - (j : ℤ)) := by
  rw [nielsen_identity_derivative_eval]
  have heval := eval_inv_factorial_smul_derivative_succ_mul_X_add_C_pow (β - 1) (-β) x ℓ n r
  have ha : Polynomial.X + Polynomial.C (β - 1) = Polynomial.X + Polynomial.C β - 1 := by
    rw [map_sub, map_one, add_sub_assoc]
  have hb : Polynomial.X + Polynomial.C (-β) = Polynomial.X - Polynomial.C β := by
    rw [map_neg, sub_eq_add_neg]
  rw [ha, hb] at heval
  rw [heval]
  refine congrArg (((r + 1 : ℕ) : ℂ) * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [show x + (β - 1) = x + β - 1 by ring, show x + -β = x - β by ring]

/-- Agoh's derivative expansion in $\mathbb{C}[X]$ for
$(r!)^{-1} D^{r+1}\bigl((X - 1)^{\ell + r} X^{n + r}\bigr)$. -/
theorem agoh_derivative_expansion_poly (ℓ n r : ℕ) :
    (r.factorial : ℂ)⁻¹ •
      (Polynomial.derivative ^ (r + 1) : Module.End ℂ (Polynomial ℂ))
        ((Polynomial.X - 1) ^ (ℓ + r) * Polynomial.X ^ (n + r)) =
      ((n + r : ℕ) : ℂ) •
        (∑ k ∈ Finset.range (r + 1),
          Polynomial.C ((Nat.choose (n + r - 1) k : ℂ) * (Nat.choose (ℓ + r) (r - k) : ℂ)) *
            Polynomial.X ^ (n + r - k - 1) * (Polynomial.X - 1) ^ (ℓ + k)) +
      ((ℓ + r : ℕ) : ℂ) •
        (∑ k ∈ Finset.range (r + 1),
          Polynomial.C ((Nat.choose (ℓ + r - 1) k : ℂ) * (Nat.choose (n + r) (r - k) : ℂ)) *
            Polynomial.X ^ (n + k) * (Polynomial.X - 1) ^ (ℓ + r - k - 1)) := by
  have hr0 : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hstep1 :
      Polynomial.derivative ((Polynomial.X - 1 : Polynomial ℂ) ^ (ℓ + r) * Polynomial.X ^ (n + r)) =
        ((n + r : ℕ) : ℂ) • (Polynomial.X ^ (n + r - 1) * (Polynomial.X - 1) ^ (ℓ + r)) +
        ((ℓ + r : ℕ) : ℂ) • (Polynomial.X ^ (n + r) * (Polynomial.X - 1) ^ (ℓ + r - 1)) := by
    rw [Polynomial.derivative_mul, ← Polynomial.C_1, Polynomial.derivative_X_sub_C_pow,
      Polynomial.derivative_X_pow, Polynomial.C_1, add_comm]
    simp only [Polynomial.smul_eq_C_mul, Polynomial.C_eq_natCast]
    congr 1 <;> ring
  have hterm1 :
      (r.factorial : ℂ)⁻¹ •
        (Polynomial.derivative ^ r : Module.End ℂ (Polynomial ℂ))
          (Polynomial.X ^ (n + r - 1) * (Polynomial.X - 1) ^ (ℓ + r)) =
        ∑ k ∈ Finset.range (r + 1),
          Polynomial.C ((Nat.choose (n + r - 1) k : ℂ) * (Nat.choose (ℓ + r) (r - k) : ℂ)) *
            Polynomial.X ^ (n + r - k - 1) * (Polynomial.X - 1) ^ (ℓ + k) := by
    rw [mul_comm (Polynomial.X ^ (n + r - 1)), derivative_pow_apply,
      Polynomial.iterate_derivative_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Polynomial.C_1, Polynomial.iterate_derivative_X_sub_pow,
      Polynomial.iterate_derivative_X_pow_eq_smul, Polynomial.C_1]
    simp only [← Nat.cast_smul_eq_nsmul ℂ, smul_mul_assoc, mul_smul_comm, smul_smul]
    have hnat := congrArg (Nat.cast (R := ℂ))
      (choose_mul_descFactorial_mul_descFactorial (a := ℓ + r) (b := n + r - 1) hkle)
    push_cast at hnat
    have hcoeff :
        (r.factorial : ℂ)⁻¹ *
            ((r.choose k : ℂ) * (((n + r - 1).descFactorial k : ℂ) *
              ((ℓ + r).descFactorial (r - k) : ℂ))) =
          (Nat.choose (n + r - 1) k : ℂ) * (Nat.choose (ℓ + r) (r - k) : ℂ) := by
      calc
        (r.factorial : ℂ)⁻¹ *
            ((r.choose k : ℂ) * (((n + r - 1).descFactorial k : ℂ) *
              ((ℓ + r).descFactorial (r - k) : ℂ)))
            = (r.factorial : ℂ)⁻¹ *
                ((r.choose k : ℂ) * ((ℓ + r).descFactorial (r - k) : ℂ) *
                  ((n + r - 1).descFactorial k : ℂ)) := by ring
        _ = (r.factorial : ℂ)⁻¹ *
              ((r.factorial : ℂ) * ((Nat.choose (n + r - 1) k : ℂ) *
                (Nat.choose (ℓ + r) (r - k) : ℂ))) := by
              rw [hnat]
        _ = (Nat.choose (n + r - 1) k : ℂ) * (Nat.choose (ℓ + r) (r - k) : ℂ) := by
              rw [inv_mul_cancel_left₀ hr0]
    rw [hcoeff, ← Polynomial.smul_eq_C_mul, show ℓ + r - (r - k) = ℓ + k by omega,
      Nat.sub_right_comm, mul_comm ((Polynomial.X - 1) ^ (ℓ + k)), smul_mul_assoc]
  have hterm2 :
      (r.factorial : ℂ)⁻¹ •
        (Polynomial.derivative ^ r : Module.End ℂ (Polynomial ℂ))
          (Polynomial.X ^ (n + r) * (Polynomial.X - 1) ^ (ℓ + r - 1)) =
        ∑ k ∈ Finset.range (r + 1),
          Polynomial.C ((Nat.choose (ℓ + r - 1) k : ℂ) * (Nat.choose (n + r) (r - k) : ℂ)) *
            Polynomial.X ^ (n + k) * (Polynomial.X - 1) ^ (ℓ + r - k - 1) := by
    rw [derivative_pow_apply, Polynomial.iterate_derivative_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Polynomial.C_1, Polynomial.iterate_derivative_X_sub_pow,
      Polynomial.iterate_derivative_X_pow_eq_smul, Polynomial.C_1]
    simp only [← Nat.cast_smul_eq_nsmul ℂ, smul_mul_assoc, mul_smul_comm, smul_smul]
    have hnat := congrArg (Nat.cast (R := ℂ))
      (choose_mul_descFactorial_mul_descFactorial (a := n + r) (b := ℓ + r - 1) hkle)
    push_cast at hnat
    have hcoeff :
        (r.factorial : ℂ)⁻¹ *
            ((r.choose k : ℂ) * (((ℓ + r - 1).descFactorial k : ℂ) *
              ((n + r).descFactorial (r - k) : ℂ))) =
          (Nat.choose (ℓ + r - 1) k : ℂ) * (Nat.choose (n + r) (r - k) : ℂ) := by
      calc
        (r.factorial : ℂ)⁻¹ *
            ((r.choose k : ℂ) * (((ℓ + r - 1).descFactorial k : ℂ) *
              ((n + r).descFactorial (r - k) : ℂ)))
            = (r.factorial : ℂ)⁻¹ *
                ((r.choose k : ℂ) * ((n + r).descFactorial (r - k) : ℂ) *
                  ((ℓ + r - 1).descFactorial k : ℂ)) := by ring
        _ = (r.factorial : ℂ)⁻¹ *
              ((r.factorial : ℂ) * ((Nat.choose (ℓ + r - 1) k : ℂ) *
                (Nat.choose (n + r) (r - k) : ℂ))) := by
              rw [hnat]
        _ = (Nat.choose (ℓ + r - 1) k : ℂ) * (Nat.choose (n + r) (r - k) : ℂ) := by
              rw [inv_mul_cancel_left₀ hr0]
    rw [hcoeff, ← Polynomial.smul_eq_C_mul, show n + r - (r - k) = n + k by omega,
      Nat.sub_right_comm, smul_mul_assoc]
  rw [pow_succ, mul_apply_eq_comp]
  change (r.factorial : ℂ)⁻¹ •
      (Polynomial.derivative ^ r : Module.End ℂ (Polynomial ℂ))
        (Polynomial.derivative ((Polynomial.X - 1) ^ (ℓ + r) * Polynomial.X ^ (n + r))) = _
  rw [hstep1, map_add, map_smul, map_smul, smul_add,
    smul_comm (r.factorial : ℂ)⁻¹ ((n + r : ℕ) : ℂ),
    smul_comm (r.factorial : ℂ)⁻¹ ((ℓ + r : ℕ) : ℂ), hterm1, hterm2]

/-- Evaluated `zpow` form at $x \in \mathbb{C}$ of Agoh's derivative expansion. -/
theorem agoh_derivative_expansion_eval (ℓ n r : ℕ) (x : ℂ) :
    ((r.factorial : ℂ)⁻¹ •
      (Polynomial.derivative ^ (r + 1) : Module.End ℂ (Polynomial ℂ))
        ((Polynomial.X - 1) ^ (ℓ + r) * Polynomial.X ^ (n + r))).eval x =
      ((n + r : ℕ) : ℂ) *
        (∑ k ∈ Finset.range (r + 1),
          (Nat.choose (n + r - 1) k : ℂ) * (Nat.choose (ℓ + r) (r - k) : ℂ) *
            x ^ ((n : ℤ) + (r : ℤ) - (k : ℤ) - 1) * (x - 1) ^ (ℓ + k)) +
      ((ℓ + r : ℕ) : ℂ) *
        (∑ k ∈ Finset.range (r + 1),
          (Nat.choose (ℓ + r - 1) k : ℂ) * (Nat.choose (n + r) (r - k) : ℂ) *
            x ^ (n + k) * (x - 1) ^ ((ℓ : ℤ) + (r : ℤ) - (k : ℤ) - 1)) := by
  rw [agoh_derivative_expansion_poly, Polynomial.eval_add, Polynomial.eval_smul,
    Polynomial.eval_smul, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum, smul_eq_mul,
    smul_eq_mul]
  congr 1
  · by_cases hnr : n + r = 0
    · simp [hnr]
    · refine congrArg (((n + r : ℕ) : ℂ) * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
      by_cases hk : n + r - 1 < k
      · simp [Nat.choose_eq_zero_of_lt hk]
      · have hle : k ≤ n + r - 1 := Nat.le_of_not_lt hk
        have hexp : ((n + r - k - 1 : ℕ) : ℤ) = (n : ℤ) + (r : ℤ) - (k : ℤ) - 1 := by omega
        rw [← hexp, zpow_natCast]
        simp [mul_assoc]
  · by_cases hℓr : ℓ + r = 0
    · simp [hℓr]
    · refine congrArg (((ℓ + r : ℕ) : ℂ) * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
      by_cases hk : ℓ + r - 1 < k
      · simp [Nat.choose_eq_zero_of_lt hk]
      · have hle : k ≤ ℓ + r - 1 := Nat.le_of_not_lt hk
        have hexp : ((ℓ + r - k - 1 : ℕ) : ℤ) = (ℓ : ℤ) + (r : ℤ) - (k : ℤ) - 1 := by omega
        rw [← hexp, zpow_natCast]
        simp [mul_assoc]

/-- Polynomial form in $\mathbb{C}[X]$ of Agoh's generalized Bernoulli polynomial identity
($\beta = 0, m = 1$). -/
theorem agoh_generalized_identity_poly (α : ℂ) (ℓ n r : ℕ) :
    (∑ k ∈ Finset.range (n + r + 1),
      Polynomial.C ((Nat.choose (n + r) k : ℂ) * (Nat.choose (ℓ + k + r) r : ℂ)) *
        genBernoulliPoly α (ℓ + k)) -
    (∑ k ∈ Finset.range (ℓ + r + 1),
      Polynomial.C ((-1 : ℂ) ^ (r + ℓ + k) * (Nat.choose (ℓ + r) k : ℂ) *
        (Nat.choose (n + k + r) r : ℂ)) * genBernoulliPoly α (n + k)) =
    umbralBernoulliOp (α - 1)
      (((n + r : ℕ) : ℂ) •
        (∑ k ∈ Finset.range (r + 1),
          Polynomial.C ((Nat.choose (n + r - 1) k : ℂ) * (Nat.choose (ℓ + r) (r - k) : ℂ)) *
            Polynomial.X ^ (n + r - k - 1) * (Polynomial.X - 1) ^ (ℓ + k)) +
      ((ℓ + r : ℕ) : ℂ) •
        (∑ k ∈ Finset.range (r + 1),
          Polynomial.C ((Nat.choose (ℓ + r - 1) k : ℂ) * (Nat.choose (n + r) (r - k) : ℂ)) *
            Polynomial.X ^ (n + k) * (Polynomial.X - 1) ^ (ℓ + r - k - 1))) := by
  have h := corollaire_one_nielsen_agoh_poly α 0 ℓ n 1 r
  simp only [Nat.cast_one, mul_zero, sub_zero, one_pow, one_mul, mul_one, Polynomial.C_0,
    add_zero, add_sub_cancel_right, Polynomial.C_1, Polynomial.comp_X] at h
  rw [h, agoh_derivative_expansion_poly]

/-- Evaluated form at $x \in \mathbb{C}$ of Agoh's generalized Bernoulli polynomial identity
($\beta = 0, m = 1$). -/
theorem agoh_generalized_identity_eval (α x : ℂ) (ℓ n r : ℕ) :
    (∑ k ∈ Finset.range (n + r + 1),
      (Nat.choose (n + r) k : ℂ) * (Nat.choose (ℓ + k + r) r : ℂ) *
        (genBernoulliPoly α (ℓ + k)).eval x) -
    (∑ k ∈ Finset.range (ℓ + r + 1),
      (-1 : ℂ) ^ (r + ℓ + k) * (Nat.choose (ℓ + r) k : ℂ) *
        (Nat.choose (n + k + r) r : ℂ) *
          (genBernoulliPoly α (n + k)).eval x) =
    (umbralBernoulliOp (α - 1)
      (((n + r : ℕ) : ℂ) •
        (∑ k ∈ Finset.range (r + 1),
          Polynomial.C ((Nat.choose (n + r - 1) k : ℂ) * (Nat.choose (ℓ + r) (r - k) : ℂ)) *
            Polynomial.X ^ (n + r - k - 1) * (Polynomial.X - 1) ^ (ℓ + k)) +
      ((ℓ + r : ℕ) : ℂ) •
        (∑ k ∈ Finset.range (r + 1),
          Polynomial.C ((Nat.choose (ℓ + r - 1) k : ℂ) * (Nat.choose (n + r) (r - k) : ℂ)) *
            Polynomial.X ^ (n + k) * (Polynomial.X - 1) ^ (ℓ + r - k - 1)))).eval x := by
  have h := congrArg (Polynomial.eval x) (agoh_generalized_identity_poly α ℓ n r)
  simpa only [Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, mul_assoc] using h

/-- Classical Agoh identity ($\alpha = 1, \beta = 0, m = 1$) for `Polynomial.bernoulli`
evaluated at $x \in \mathbb{C}$ with `zpow` exponents on the right-hand side. -/
theorem agoh_identity_eval (x : ℂ) (ℓ n r : ℕ) :
    (∑ k ∈ Finset.range (n + r + 1),
      (Nat.choose (n + r) k : ℂ) * (Nat.choose (ℓ + k + r) r : ℂ) *
        Polynomial.aeval x (Polynomial.bernoulli (ℓ + k))) -
    (∑ k ∈ Finset.range (ℓ + r + 1),
      (-1 : ℂ) ^ (r + ℓ + k) * (Nat.choose (ℓ + r) k : ℂ) *
        (Nat.choose (n + k + r) r : ℂ) *
          Polynomial.aeval x (Polynomial.bernoulli (n + k))) =
    ((n + r : ℕ) : ℂ) *
      (∑ k ∈ Finset.range (r + 1),
        (Nat.choose (n + r - 1) k : ℂ) * (Nat.choose (ℓ + r) (r - k) : ℂ) *
          x ^ ((n : ℤ) + (r : ℤ) - (k : ℤ) - 1) * (x - 1) ^ (ℓ + k)) +
    ((ℓ + r : ℕ) : ℂ) *
      (∑ k ∈ Finset.range (r + 1),
        (Nat.choose (ℓ + r - 1) k : ℂ) * (Nat.choose (n + r) (r - k) : ℂ) *
          x ^ (n + k) * (x - 1) ^ ((ℓ : ℤ) + (r : ℤ) - (k : ℤ) - 1)) := by
  have h := agoh_generalized_identity_eval 1 x ℓ n r
  simp only [eval_genBernoulliPoly_one_left, sub_self, umbralBernoulliOp_zero,
    LinearMap.id_apply] at h
  rw [h, ← agoh_derivative_expansion_poly, agoh_derivative_expansion_eval]

end Papers.arxiv_2001_09323
