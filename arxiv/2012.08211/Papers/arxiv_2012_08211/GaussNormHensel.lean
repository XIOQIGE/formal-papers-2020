module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Wright, "The H and J functionals in
   the theory of complete exponential sums", arXiv:2012.08211v1, https://arxiv.org/abs/2012.08211v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.NumberTheory.Padics.PadicIntegers

import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# p-adic Gauss Norm and Higher-Order Hensel Lemma

This module formalizes the $p$-adic Gauss norm on $\mathbb{Q}_p[X]$, divided-derivative estimates
via Hasse derivatives, and the higher-order $p$-adic Hensel root-lifting criterion.

## Main declarations

* `Papers.«arxiv-2012.08211».padicGaussNorm`: the $p$-adic Gauss norm
  $\lambda = \max_{0 \le j \le n} |c_j|_p$ of $\varphi \in \mathbb{Q}_p[X]$.
* `Papers.«arxiv-2012.08211».padicGaussNormPlus`: the truncated Gauss norm
  $\lambda_+ = \max(\lambda, 1)$.
* `Papers.«arxiv-2012.08211».hasseDeriv_eval_mul_factorial`: the divided-derivative identity
  $((\mathrm{hasseDeriv}\ k)\ \varphi)(z) \cdot k! = (\varphi^{(k)})(z)$.
* `Papers.«arxiv-2012.08211».norm_eval_hasseDeriv_le_padicGaussNorm`: on $t_0 \in \mathbb{Z}_p$,
  $|((\mathrm{hasseDeriv}\ j)\ \varphi)(t_0)|_p \le \mathrm{padicGaussNorm}\ \varphi$.
* `Papers.«arxiv-2012.08211».padicGaussNorm_iterate_derivative_le`: iterated derivatives do not
  increase the $p$-adic Gauss norm.
* `Papers.«arxiv-2012.08211».exists_root_of_higher_hensel`: higher-order $p$-adic Hensel lemma
  producing a root in the closed unit ball within radius $|\varphi(t_0)\varphi'(t_0)^{-1}|_p$.
* `Papers.«arxiv-2012.08211».exists_eval_eq_zero_of_higher_hensel`: two-part root existence and
  Newton-step distance corollary of `exists_root_of_higher_hensel`.

## Source correspondence

* `arXiv:2012.08211v1`, Section 8 and Section 16:
  Lemma 8.3 corresponds to `exists_root_of_higher_hensel` and
  `exists_eval_eq_zero_of_higher_hensel`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_08211

open Polynomial

section GaussNorm

variable {p : ℕ} [Fact p.Prime]

private lemma norm_natCast_padic_le_one (n : ℕ) : ‖(n : ℚ_[p])‖ ≤ 1 := by
  simpa using Padic.norm_int_le_one (p := p) n

/-- Divisibility $a \mid b$ implies $|b|_p \le |a|_p$. -/
theorem norm_natCast_dvd_ge {a b : ℕ} (hab : a ∣ b) :
    ‖(b : ℚ_[p])‖ ≤ ‖(a : ℚ_[p])‖ := by
  obtain ⟨c, rfl⟩ := hab
  push_cast
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_padic_le_one c)

/-- Finite sum ultrametric bound over $\mathbb{Q}_p$: if every term has norm $\le M$, so does the
sum (for $0 \le M$). -/
theorem norm_sum_padic_le {ι : Type*} (s : Finset ι) (f : ι → ℚ_[p]) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ M) : ‖∑ i ∈ s, f i‖ ≤ M := by
  induction s using Finset.cons_induction with
  | empty => simpa using hM
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact (Padic.nonarchimedean _ _).trans
      (max_le (hf a (Finset.mem_cons_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)))

/-- Strict finite sum ultrametric bound over $\mathbb{Q}_p$: if every term has norm $< M$, so
does the sum (for $0 < M$). -/
theorem norm_sum_padic_lt {ι : Type*} (s : Finset ι) (f : ι → ℚ_[p]) {M : ℝ} (hM : 0 < M)
    (hf : ∀ i ∈ s, ‖f i‖ < M) : ‖∑ i ∈ s, f i‖ < M := by
  induction s using Finset.cons_induction with
  | empty => simpa using hM
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact (Padic.nonarchimedean _ _).trans_lt
      (max_lt (hf a (Finset.mem_cons_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)))

/-- The $p$-adic Gauss norm $\max_{0 \le j \le \deg \varphi} |\varphi_j|_p$ of a polynomial
$\varphi \in \mathbb{Q}_p[X]$, equal to $0$ when $\varphi = 0$. -/
def padicGaussNorm (φ : ℚ_[p][X]) : ℝ :=
  (Finset.range (φ.natDegree + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ ‖φ.coeff j‖)

theorem padicGaussNorm_def (φ : ℚ_[p][X]) :
    padicGaussNorm φ =
      (Finset.range (φ.natDegree + 1)).sup' Finset.nonempty_range_add_one
        (fun j ↦ ‖φ.coeff j‖) := by
  rfl

/-- The truncated $p$-adic Gauss norm $\max(\mathrm{padicGaussNorm}\ \varphi, 1)$ of a polynomial
$\varphi \in \mathbb{Q}_p[X]$. -/
def padicGaussNormPlus (φ : ℚ_[p][X]) : ℝ :=
  max (padicGaussNorm φ) 1

theorem padicGaussNormPlus_def (φ : ℚ_[p][X]) :
    padicGaussNormPlus φ = max (padicGaussNorm φ) 1 := by
  rfl

/-- Every coefficient of $\varphi \in \mathbb{Q}_p[X]$ has $p$-adic norm bounded by
`padicGaussNorm φ`. -/
theorem norm_coeff_le_padicGaussNorm (φ : ℚ_[p][X]) (j : ℕ) :
    ‖φ.coeff j‖ ≤ padicGaussNorm φ := by
  by_cases hj : j ≤ φ.natDegree
  · exact Finset.le_sup' (fun i ↦ ‖φ.coeff i‖) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  · rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hj), norm_zero]
    exact (norm_nonneg (φ.coeff 0)).trans
      (Finset.le_sup' (fun i ↦ ‖φ.coeff i‖) (Finset.mem_range.mpr (Nat.zero_lt_succ _)))

/-- `padicGaussNorm φ` is nonnegative for every $\varphi \in \mathbb{Q}_p[X]$. -/
theorem padicGaussNorm_nonneg (φ : ℚ_[p][X]) : 0 ≤ padicGaussNorm φ :=
  (norm_nonneg (φ.coeff 0)).trans (norm_coeff_le_padicGaussNorm φ 0)

@[simp, grind =]
theorem padicGaussNorm_le_iff {φ : ℚ_[p][X]} {M : ℝ} :
    padicGaussNorm φ ≤ M ↔ ∀ j, ‖φ.coeff j‖ ≤ M := by
  constructor
  · intro h j
    exact (norm_coeff_le_padicGaussNorm φ j).trans h
  · intro h
    exact Finset.sup'_le _ _ fun j _ ↦ h j

@[simp, grind =]
theorem padicGaussNorm_zero : padicGaussNorm (0 : ℚ_[p][X]) = 0 := by
  simp [padicGaussNorm_def]

@[simp, grind =]
theorem padicGaussNorm_C (c : ℚ_[p]) : padicGaussNorm (C c : ℚ_[p][X]) = ‖c‖ := by
  simp [padicGaussNorm_def]

@[simp, grind =]
theorem padicGaussNorm_one : padicGaussNorm (1 : ℚ_[p][X]) = 1 := by
  rw [← C_1, padicGaussNorm_C, norm_one]

@[simp, grind =]
theorem padicGaussNorm_X : padicGaussNorm (X : ℚ_[p][X]) = 1 := by
  apply le_antisymm
  · rw [padicGaussNorm_le_iff]
    intro j
    rw [coeff_X]
    split_ifs <;> simp
  · simpa using norm_coeff_le_padicGaussNorm (X : ℚ_[p][X]) 1

@[simp, grind =]
theorem padicGaussNorm_neg (φ : ℚ_[p][X]) : padicGaussNorm (-φ) = padicGaussNorm φ := by
  simp [padicGaussNorm_def]

@[simp, grind =]
theorem padicGaussNorm_smul (c : ℚ_[p]) (φ : ℚ_[p][X]) :
    padicGaussNorm (c • φ) = ‖c‖ * padicGaussNorm φ := by
  apply le_antisymm
  · rw [padicGaussNorm_le_iff]
    intro j
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_coeff_le_padicGaussNorm φ j) (norm_nonneg c)
  · by_cases hc : c = 0
    · simp [hc]
    · rw [← le_div_iff₀' (norm_pos_iff.mpr hc), padicGaussNorm_le_iff]
      intro j
      rw [le_div_iff₀' (norm_pos_iff.mpr hc)]
      simpa [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, norm_mul] using
        norm_coeff_le_padicGaussNorm (c • φ) j

@[simp, grind =]
theorem padicGaussNorm_eq_zero_iff {φ : ℚ_[p][X]} : padicGaussNorm φ = 0 ↔ φ = 0 := by
  constructor
  · intro h
    ext j
    have hj : ‖φ.coeff j‖ ≤ 0 := h ▸ norm_coeff_le_padicGaussNorm φ j
    simpa using le_antisymm hj (norm_nonneg _)
  · rintro rfl
    exact padicGaussNorm_zero

/-- The $p$-adic Gauss norm of $\varphi$ is strictly positive if and only if $\varphi \ne 0$. -/
theorem padicGaussNorm_pos_iff {φ : ℚ_[p][X]} : 0 < padicGaussNorm φ ↔ φ ≠ 0 := by
  constructor
  · exact fun h ↦ padicGaussNorm_eq_zero_iff.not.mp h.ne'
  · exact fun h ↦ lt_of_le_of_ne (padicGaussNorm_nonneg φ)
      (Ne.symm (padicGaussNorm_eq_zero_iff.not.mpr h))

/-- Ultrametric triangle inequality for the $p$-adic Gauss norm. -/
theorem padicGaussNorm_add_le (φ ψ : ℚ_[p][X]) :
    padicGaussNorm (φ + ψ) ≤ max (padicGaussNorm φ) (padicGaussNorm ψ) := by
  rw [padicGaussNorm_le_iff]
  intro j
  rw [coeff_add]
  exact (Padic.nonarchimedean _ _).trans
    (max_le_max (norm_coeff_le_padicGaussNorm φ j) (norm_coeff_le_padicGaussNorm ψ j))

@[simp, grind =]
theorem padicGaussNormPlus_zero : padicGaussNormPlus (0 : ℚ_[p][X]) = 1 := by
  simp [padicGaussNormPlus_def]

@[simp, grind =]
theorem padicGaussNormPlus_one : padicGaussNormPlus (1 : ℚ_[p][X]) = 1 := by
  simp [padicGaussNormPlus_def]

@[simp, grind =]
theorem padicGaussNormPlus_C (c : ℚ_[p]) : padicGaussNormPlus (C c : ℚ_[p][X]) = max ‖c‖ 1 := by
  simp [padicGaussNormPlus_def]

@[simp, grind =]
theorem padicGaussNormPlus_neg (φ : ℚ_[p][X]) :
    padicGaussNormPlus (-φ) = padicGaussNormPlus φ := by
  simp [padicGaussNormPlus_def]

/-- `1 ≤ padicGaussNormPlus φ` for every $\varphi \in \mathbb{Q}_p[X]$. -/
theorem one_le_padicGaussNormPlus (φ : ℚ_[p][X]) : 1 ≤ padicGaussNormPlus φ :=
  le_max_right _ _

/-- `padicGaussNorm φ ≤ padicGaussNormPlus φ` for every $\varphi \in \mathbb{Q}_p[X]$. -/
theorem padicGaussNorm_le_padicGaussNormPlus (φ : ℚ_[p][X]) :
    padicGaussNorm φ ≤ padicGaussNormPlus φ :=
  le_max_left _ _

/-- `0 < padicGaussNormPlus φ` for every $\varphi \in \mathbb{Q}_p[X]$. -/
theorem padicGaussNormPlus_pos (φ : ℚ_[p][X]) : 0 < padicGaussNormPlus φ :=
  zero_lt_one.trans_le (one_le_padicGaussNormPlus φ)

/-- Evaluating the $k$-th Hasse derivative and multiplying by $k!$ recovers the $k$-th iterated
ordinary derivative at any point $z \in \mathbb{Q}_p$. -/
theorem hasseDeriv_eval_mul_factorial (φ : ℚ_[p][X]) (k : ℕ) (z : ℚ_[p]) :
    (φ.hasseDeriv k).eval z * (k.factorial : ℚ_[p]) = (Polynomial.derivative^[k] φ).eval z := by
  have h := congr_fun (Polynomial.factorial_smul_hasseDeriv (R := ℚ_[p]) (k := k)) φ
  have heval := congr_arg (Polynomial.eval z) h
  simpa [LinearMap.smul_apply, eval_smul, nsmul_eq_mul, mul_comm] using heval

/-- Evaluating $\varphi \in \mathbb{Q}_p[X]$ at any element of the closed unit ball yields norm at
most `padicGaussNorm φ`. -/
theorem norm_eval_le_padicGaussNorm {φ : ℚ_[p][X]} {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) :
    ‖φ.eval x‖ ≤ padicGaussNorm φ := by
  rw [eval_eq_sum_range]
  refine norm_sum_padic_le _ _ (padicGaussNorm_nonneg φ) fun i _ ↦ ?_
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg x) hx)).trans
    (norm_coeff_le_padicGaussNorm φ i)

/-- Taking the $j$-th Hasse derivative does not increase the $p$-adic Gauss norm. -/
theorem padicGaussNorm_hasseDeriv_le (φ : ℚ_[p][X]) (j : ℕ) :
    padicGaussNorm (φ.hasseDeriv j) ≤ padicGaussNorm φ := by
  rw [padicGaussNorm_le_iff]
  intro n
  rw [hasseDeriv_coeff, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_padic_le_one _)).trans
    (norm_coeff_le_padicGaussNorm φ (n + j))

/-- Evaluating the $j$-th Hasse derivative of $\varphi \in \mathbb{Q}_p[X]$ at
$t_0 \in \mathbb{Z}_p$ has norm at most `padicGaussNorm φ`. -/
theorem norm_eval_hasseDeriv_le_padicGaussNorm (φ : ℚ_[p][X]) (j : ℕ) (t₀ : ℤ_[p]) :
    ‖(φ.hasseDeriv j).eval (t₀ : ℚ_[p])‖ ≤ padicGaussNorm φ :=
  (norm_eval_le_padicGaussNorm (by simpa using PadicInt.norm_le_one t₀)).trans
    (padicGaussNorm_hasseDeriv_le φ j)

/-- Iterated ordinary differentiation does not increase the $p$-adic Gauss norm. -/
theorem padicGaussNorm_iterate_derivative_le (φ : ℚ_[p][X]) (k : ℕ) :
    padicGaussNorm (Polynomial.derivative^[k] φ) ≤ padicGaussNorm φ := by
  have h := congr_fun (Polynomial.factorial_smul_hasseDeriv (R := ℚ_[p]) (k := k)) φ
  rw [← h, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℚ_[p], padicGaussNorm_smul]
  exact (mul_le_of_le_one_left (padicGaussNorm_nonneg _) (norm_natCast_padic_le_one _)).trans
    (padicGaussNorm_hasseDeriv_le φ k)

/-- Iterated ordinary differentiation does not increase `padicGaussNormPlus`. -/
theorem padicGaussNormPlus_iterate_derivative_le (φ : ℚ_[p][X]) (k : ℕ) :
    padicGaussNormPlus (Polynomial.derivative^[k] φ) ≤ padicGaussNormPlus φ :=
  max_le_max_right 1 (padicGaussNorm_iterate_derivative_le φ k)

end GaussNorm

section HigherHensel

variable {p : ℕ} [Fact p.Prime]

private lemma coeff_comp_C_mul_X {R : Type*} [CommSemiring R] (P : R[X]) (r : R) (j : ℕ) :
    (P.comp (C r * X)).coeff j = P.coeff j * r ^ j := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ =>
    rw [add_comp, coeff_add, coeff_add, h₁, h₂, add_mul]
  | monomial n a =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, C_mul_X_pow_eq_monomial,
      coeff_monomial_apply, coeff_monomial_apply]
    split_ifs with h
    · subst h; rfl
    · simp

private lemma lift_unit_root_of_normalized_taylor (ψ : ℚ_[p][X]) (h0 : ψ.coeff 0 = 1)
    (h1 : ψ.coeff 1 = 1) (hgt : ∀ j, 2 ≤ j → ‖ψ.coeff j‖ < 1) :
    ∃ u : ℤ_[p], ψ.eval (u : ℚ_[p]) = 0 := by
  have hle : ∀ j, ‖ψ.coeff j‖ ≤ 1 := by
    intro j
    rcases lt_or_ge j 2 with hj | hj
    · interval_cases j <;> simp [h0, h1]
    · exact (hgt j hj).le
  let F : ℤ_[p][X] :=
    ∑ j ∈ Finset.range (ψ.natDegree + 1), monomial j (Padic.lift (ψ.coeff j) (hle j))
  have hFmap : F.map PadicInt.Coe.ringHom = ψ := by
    ext j
    rw [coeff_map, ← lcoeff_apply, map_sum]
    simp only [lcoeff_apply, coeff_monomial_apply, Finset.sum_ite_eq', Finset.mem_range]
    by_cases hj : j < ψ.natDegree + 1
    · simp [hj]
    · simp [hj, coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge fun h ↦ hj (Nat.lt_succ_of_le h))]
  have haeval : ∀ u : ℤ_[p], ((F.aeval u : ℤ_[p]) : ℚ_[p]) = ψ.eval (u : ℚ_[p]) := by
    intro u
    rw [congr_fun (coe_aeval_eq_eval u) F, ← PadicInt.Coe.ringHom_apply, ← eval₂_at_apply,
      ← eval_map, hFmap, PadicInt.Coe.ringHom_apply]
  have haeval_deriv :
      ∀ u : ℤ_[p], ((F.derivative.aeval u : ℤ_[p]) : ℚ_[p]) = ψ.derivative.eval (u : ℚ_[p]) := by
    intro u
    rw [congr_fun (coe_aeval_eq_eval u) F.derivative, ← PadicInt.Coe.ringHom_apply,
      ← eval₂_at_apply, ← eval_map, ← derivative_map, hFmap, PadicInt.Coe.ringHom_apply]
  have heval_lt : ‖F.aeval (-1 : ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_def, haeval, PadicInt.coe_neg, PadicInt.coe_one]
    have hexp :
        ψ.eval (-1 : ℚ_[p]) =
          ∑ i ∈ Finset.range ψ.natDegree, ψ.coeff (i + 2) * (-1 : ℚ_[p]) ^ (i + 2) := by
      rw [ψ.eval_eq_sum_range' (n := ψ.natDegree + 2) (by omega), Finset.sum_range_succ',
        Finset.sum_range_succ', h0, h1]
      ring
    rw [hexp]
    refine norm_sum_padic_lt _ _ zero_lt_one fun i _ ↦ ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one]
    exact hgt (i + 2) (by omega)
  have hderiv_eq : ‖F.derivative.aeval (-1 : ℤ_[p])‖ = 1 := by
    rw [PadicInt.norm_def, haeval_deriv, PadicInt.coe_neg, PadicInt.coe_one]
    have hexp :
        ψ.derivative.eval (-1 : ℚ_[p]) =
          1 + ∑ i ∈ Finset.range ψ.natDegree,
            ψ.derivative.coeff (i + 1) * (-1 : ℚ_[p]) ^ (i + 1) := by
      have hdeg : ψ.derivative.natDegree < ψ.natDegree + 1 :=
        Nat.lt_succ_of_le (ψ.natDegree_derivative_le.trans (Nat.sub_le _ _))
      rw [ψ.derivative.eval_eq_sum_range' hdeg, Finset.sum_range_succ', coeff_derivative, zero_add,
        h1, Nat.cast_zero, zero_add, mul_one, pow_zero, mul_one, add_comm]
    rw [hexp]
    set rem : ℚ_[p] :=
      ∑ i ∈ Finset.range ψ.natDegree, ψ.derivative.coeff (i + 1) * (-1 : ℚ_[p]) ^ (i + 1)
    have hrem : ‖rem‖ < 1 := by
      refine norm_sum_padic_lt _ _ zero_lt_one fun i _ ↦ ?_
      rw [coeff_derivative, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one]
      have hc : ‖ψ.coeff (i + 1 + 1)‖ < 1 := hgt (i + 2) (by omega)
      have hn : ‖((i + 1 : ℕ) + 1 : ℚ_[p])‖ ≤ 1 :=
        (Padic.nonarchimedean _ _).trans (max_le (norm_natCast_padic_le_one _) (by simp))
      exact (mul_le_of_le_one_right (norm_nonneg _) hn).trans_lt hc
    have hne : ‖(1 : ℚ_[p])‖ ≠ ‖rem‖ := by
      rw [norm_one]
      exact hrem.ne'
    rw [Padic.add_eq_max_of_ne hne, norm_one, max_eq_left hrem.le]
  have hhensel : ‖F.aeval (-1 : ℤ_[p])‖ < ‖F.derivative.aeval (-1 : ℤ_[p])‖ ^ 2 := by
    rwa [hderiv_eq, one_pow]
  obtain ⟨u, hu0, -, -, -⟩ := hensels_lemma hhensel
  refine ⟨u, ?_⟩
  rw [← haeval u, hu0, PadicInt.coe_zero]

/-- Higher-order $p$-adic Hensel lemma: if $\varphi \in \mathbb{Q}_p[X]$ and $t_0 \in \mathbb{Z}_p$
have nonvanishing derivatives up to order $L \ge 1$ and satisfy the divided-derivative contraction
conditions on $\delta$ and $\delta_1, \dots, \delta_{L-1}$, then $\varphi$ admits a root
$t \in \mathbb{Q}_p$ in the closed unit ball within $|\varphi(t_0)\varphi'(t_0)^{-1}|_p$ of
$t_0$. -/
theorem exists_root_of_higher_hensel (φ : ℚ_[p][X]) (t₀ : ℤ_[p]) {L : ℕ} (hL : 1 ≤ L)
    (hderiv : ∀ k, 1 ≤ k → k ≤ L → (Polynomial.derivative^[k] φ).eval (t₀ : ℚ_[p]) ≠ 0)
    (hδk : ∀ k, 2 ≤ k → k ≤ L - 1 →
      ‖((Polynomial.derivative^[k + 1] φ).eval (t₀ : ℚ_[p]) *
          ((Polynomial.derivative^[k] φ).eval (t₀ : ℚ_[p]))⁻¹ / (k + 1 : ℚ_[p])) *
        (φ.eval (t₀ : ℚ_[p]) * ((Polynomial.derivative φ).eval (t₀ : ℚ_[p]))⁻¹)‖ ≤ 1)
    (hL2 : 2 ≤ L →
      padicGaussNormPlus φ *
        ‖φ.eval (t₀ : ℚ_[p]) * ((Polynomial.derivative φ).eval (t₀ : ℚ_[p]))⁻¹ *
          ((φ.hasseDeriv L).eval (t₀ : ℚ_[p]))⁻¹‖ ≤ 1 ∧
      ‖((Polynomial.derivative^[1 + 1] φ).eval (t₀ : ℚ_[p]) *
          ((Polynomial.derivative^[1] φ).eval (t₀ : ℚ_[p]))⁻¹ / ((1 : ℕ) + 1 : ℚ_[p])) *
        (φ.eval (t₀ : ℚ_[p]) * ((Polynomial.derivative φ).eval (t₀ : ℚ_[p]))⁻¹)‖ < 1)
    (hL1 : L = 1 →
      padicGaussNormPlus φ *
        ‖φ.eval (t₀ : ℚ_[p]) * ((Polynomial.derivative φ).eval (t₀ : ℚ_[p]))⁻¹ *
          ((φ.hasseDeriv L).eval (t₀ : ℚ_[p]))⁻¹‖ < 1) :
    ∃ t : ℚ_[p], ‖t‖ ≤ 1 ∧ φ.eval t = 0 ∧
      ‖t - (t₀ : ℚ_[p])‖ ≤
        ‖φ.eval (t₀ : ℚ_[p]) * ((Polynomial.derivative φ).eval (t₀ : ℚ_[p]))⁻¹‖ := by
  let z₀ : ℚ_[p] := (t₀ : ℚ_[p])
  by_cases hφ0 : φ.eval z₀ = 0
  · refine ⟨z₀, by simpa [z₀] using PadicInt.norm_le_one t₀, hφ0, ?_⟩
    rw [sub_self, norm_zero]
    exact norm_nonneg _
  have hd1 : (Polynomial.derivative φ).eval z₀ ≠ 0 := by
    simpa using hderiv 1 le_rfl hL
  have hhasse_ne : ∀ k, 1 ≤ k → k ≤ L → (φ.hasseDeriv k).eval z₀ ≠ 0 := by
    intro k hk1 hkL hzero
    have := hasseDeriv_eval_mul_factorial φ k z₀
    rw [hzero, zero_mul] at this
    exact hderiv k hk1 hkL this.symm
  have hHL : (φ.hasseDeriv L).eval z₀ ≠ 0 := hhasse_ne L hL le_rfl
  let r : ℚ_[p] := φ.eval z₀ * ((Polynomial.derivative φ).eval z₀)⁻¹
  let δ : ℝ := ‖r * ((φ.hasseDeriv L).eval z₀)⁻¹‖
  have hgδ_le : padicGaussNormPlus φ * δ ≤ 1 := by
    rcases eq_or_lt_of_le hL with rfl | hL'
    · exact (hL1 rfl).le
    · exact (hL2 hL').1
  have hr_eq : ‖r‖ = δ * ‖(φ.hasseDeriv L).eval z₀‖ := by
    have hδ_norm : δ = ‖r‖ * ‖(φ.hasseDeriv L).eval z₀‖⁻¹ := by
      change ‖r * ((φ.hasseDeriv L).eval z₀)⁻¹‖ = _
      rw [norm_mul, norm_inv]
    rw [hδ_norm, mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hHL), mul_one]
  have hr_le_one : ‖r‖ ≤ 1 := by
    have hHL_le : ‖(φ.hasseDeriv L).eval z₀‖ ≤ padicGaussNormPlus φ :=
      (norm_eval_hasseDeriv_le_padicGaussNorm φ L t₀).trans
        (padicGaussNorm_le_padicGaussNormPlus φ)
    calc
      ‖r‖ = δ * ‖(φ.hasseDeriv L).eval z₀‖ := hr_eq
      _ ≤ δ * padicGaussNormPlus φ := mul_le_mul_of_nonneg_left hHL_le (norm_nonneg _)
      _ = padicGaussNormPlus φ * δ := mul_comm _ _
      _ ≤ 1 := hgδ_le
  let ψ : ℚ_[p][X] := (φ.eval z₀)⁻¹ • (taylor z₀ φ).comp (C r * X)
  have hψ_coeff : ∀ j, ψ.coeff j = (φ.eval z₀)⁻¹ * ((φ.hasseDeriv j).eval z₀ * r ^ j) := by
    intro j
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_comp_C_mul_X, taylor_coeff]
  have hb0 : ψ.coeff 0 = 1 := by
    rw [hψ_coeff 0, hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one, inv_mul_cancel₀ hφ0]
  have hb1 : ψ.coeff 1 = 1 := by
    rw [hψ_coeff 1, hasseDeriv_one, pow_one]
    dsimp [r]
    calc
      (φ.eval z₀)⁻¹ * (φ.derivative.eval z₀ * (φ.eval z₀ * (φ.derivative.eval z₀)⁻¹)) =
          (φ.eval z₀)⁻¹ * φ.eval z₀ * (φ.derivative.eval z₀ * (φ.derivative.eval z₀)⁻¹) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ hφ0, mul_inv_cancel₀ hd1, mul_one]
  have hstep : ∀ k, 1 ≤ k → k ≤ L - 1 →
      ‖ψ.coeff (k + 1)‖ =
        ‖ψ.coeff k‖ *
          ‖((Polynomial.derivative^[k + 1] φ).eval z₀ *
              ((Polynomial.derivative^[k] φ).eval z₀)⁻¹ / (k + 1 : ℚ_[p])) * r‖ := by
    intro k hk1 hkL
    have hk_le_L : k ≤ L := by omega
    have hk1_le_L : k + 1 ≤ L := by omega
    have hHk : (φ.hasseDeriv k).eval z₀ ≠ 0 := hhasse_ne k hk1 hk_le_L
    have hfk_ne : (k.factorial : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1_ne : (k + 1 : ℚ_[p]) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hrel_k := hasseDeriv_eval_mul_factorial φ k z₀
    have hrel_k1 := hasseDeriv_eval_mul_factorial φ (k + 1) z₀
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hrel_k1
    have hratio :
        (φ.hasseDeriv (k + 1)).eval z₀ * ((φ.hasseDeriv k).eval z₀)⁻¹ =
          (Polynomial.derivative^[k + 1] φ).eval z₀ *
            ((Polynomial.derivative^[k] φ).eval z₀)⁻¹ / (k + 1 : ℚ_[p]) := by
      rw [← hrel_k, ← hrel_k1]
      field_simp [hHk, hfk_ne, hk1_ne]
    have hrec :
        ψ.coeff (k + 1) =
          ψ.coeff k * (((φ.hasseDeriv (k + 1)).eval z₀ * ((φ.hasseDeriv k).eval z₀)⁻¹) * r) := by
      rw [hψ_coeff (k + 1), hψ_coeff k, pow_succ]
      calc
        (φ.eval z₀)⁻¹ * ((φ.hasseDeriv (k + 1)).eval z₀ * (r ^ k * r)) =
            (φ.eval z₀)⁻¹ * ((φ.hasseDeriv k).eval z₀ * ((φ.hasseDeriv k).eval z₀)⁻¹ *
              (φ.hasseDeriv (k + 1)).eval z₀ * r ^ k * r) := by
          rw [mul_inv_cancel₀ hHk, one_mul]; ring
        _ = (φ.eval z₀)⁻¹ * ((φ.hasseDeriv k).eval z₀ * r ^ k) *
              ((φ.hasseDeriv (k + 1)).eval z₀ * ((φ.hasseDeriv k).eval z₀)⁻¹ * r) := by ring
    rw [hrec, hratio, norm_mul]
  have htail : ∀ j, L + 1 ≤ j → ‖ψ.coeff j‖ ≤ (padicGaussNormPlus φ * δ) * ‖ψ.coeff L‖ := by
    intro j hj
    have hr_pow : ‖r‖ ^ j ≤ ‖r‖ ^ (L + 1) :=
      pow_le_pow_of_le_one (norm_nonneg r) hr_le_one hj
    have hHj : ‖(φ.hasseDeriv j).eval z₀‖ ≤ padicGaussNormPlus φ :=
      (norm_eval_hasseDeriv_le_padicGaussNorm φ j t₀).trans
        (padicGaussNorm_le_padicGaussNormPlus φ)
    have hcj_norm :
        ‖ψ.coeff j‖ = ‖(φ.eval z₀)⁻¹‖ * (‖(φ.hasseDeriv j).eval z₀‖ * ‖r‖ ^ j) := by
      rw [hψ_coeff j, norm_mul, norm_mul, norm_pow]
    have hcL_norm :
        ‖ψ.coeff L‖ = ‖(φ.eval z₀)⁻¹‖ * (‖(φ.hasseDeriv L).eval z₀‖ * ‖r‖ ^ L) := by
      rw [hψ_coeff L, norm_mul, norm_mul, norm_pow]
    have hδ_norm : δ = ‖r‖ * ‖(φ.hasseDeriv L).eval z₀‖⁻¹ := by
      change ‖r * ((φ.hasseDeriv L).eval z₀)⁻¹‖ = _
      rw [norm_mul, norm_inv]
    rw [hcj_norm, hcL_norm, hδ_norm]
    calc
      ‖(φ.eval z₀)⁻¹‖ * (‖(φ.hasseDeriv j).eval z₀‖ * ‖r‖ ^ j) ≤
          ‖(φ.eval z₀)⁻¹‖ * (padicGaussNormPlus φ * ‖r‖ ^ (L + 1)) := by
        have := (padicGaussNormPlus_pos φ).le
        gcongr
      _ = (padicGaussNormPlus φ * (‖r‖ * ‖(φ.hasseDeriv L).eval z₀‖⁻¹)) *
            (‖(φ.eval z₀)⁻¹‖ * (‖(φ.hasseDeriv L).eval z₀‖ * ‖r‖ ^ L)) := by
        rw [pow_succ]
        have hHL_norm : ‖(φ.hasseDeriv L).eval z₀‖ ≠ 0 := norm_ne_zero_iff.mpr hHL
        field_simp [hHL_norm]
  have hb_lt_one : ∀ j, 2 ≤ j → ‖ψ.coeff j‖ < 1 := by
    rcases eq_or_lt_of_le hL with rfl | hL'
    · intro j hj
      have hbL : ‖ψ.coeff 1‖ = 1 := by rw [hb1, norm_one]
      have hgδ_lt : padicGaussNormPlus φ * δ < 1 := hL1 rfl
      exact (htail j hj).trans_lt (by simpa [hbL] using hgδ_lt)
    · have hδ1_lt :
          ‖((Polynomial.derivative^[1 + 1] φ).eval z₀ *
              ((Polynomial.derivative^[1] φ).eval z₀)⁻¹ / ((1 : ℕ) + 1 : ℚ_[p])) * r‖ < 1 :=
        (hL2 hL').2
      have hmid : ∀ j, 2 ≤ j → j ≤ L → ‖ψ.coeff j‖ < 1 := by
        intro j hj2 hjL
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj2
        clear hj2
        induction m with
        | zero =>
          have h := hstep 1 le_rfl (by omega)
          rw [hb1, norm_one, one_mul] at h
          simpa [h] using hδ1_lt
        | succ m ih =>
          have hmL : 2 + m ≤ L - 1 := by omega
          have h := hstep (2 + m) (by omega) hmL
          have hle1 :
              ‖((Polynomial.derivative^[2 + m + 1] φ).eval z₀ *
                  ((Polynomial.derivative^[2 + m] φ).eval z₀)⁻¹ /
                    ((2 + m : ℕ) + 1 : ℚ_[p])) * r‖ ≤ 1 :=
            hδk (2 + m) (by omega) hmL
          have hprev : ‖ψ.coeff (2 + m)‖ < 1 := ih (by omega)
          rw [show 2 + (m + 1) = 2 + m + 1 by omega, h]
          exact (mul_le_of_le_one_right (norm_nonneg _) hle1).trans_lt hprev
      intro j hj2
      by_cases hjL : j ≤ L
      · exact hmid j hj2 hjL
      · have hbL_lt : ‖ψ.coeff L‖ < 1 := hmid L hL' le_rfl
        exact (htail j (by omega)).trans_lt
          ((mul_le_of_le_one_left (norm_nonneg _) hgδ_le).trans_lt hbL_lt)
  obtain ⟨u, hu⟩ := lift_unit_root_of_normalized_taylor ψ hb0 hb1 hb_lt_one
  let t : ℚ_[p] := z₀ + r * (u : ℚ_[p])
  have ht_eval : φ.eval t = 0 := by
    have hψu : ψ.eval (u : ℚ_[p]) = (φ.eval z₀)⁻¹ * φ.eval t := by
      dsimp [ψ, t]
      rw [eval_smul, smul_eq_mul, eval_comp, eval_mul, eval_C, eval_X, taylor_eval, add_comm]
    rw [hψu, mul_eq_zero, inv_eq_zero] at hu
    exact hu.resolve_left hφ0
  have ht_dist : ‖t - z₀‖ ≤ ‖r‖ := by
    dsimp [t]
    rw [add_sub_cancel_left, norm_mul, PadicInt.norm_coe]
    exact mul_le_of_le_one_right (norm_nonneg r) (PadicInt.norm_le_one u)
  have ht_norm : ‖t‖ ≤ 1 := by
    have hz0_le : ‖z₀‖ ≤ 1 := by simpa [z₀] using PadicInt.norm_le_one t₀
    have hru_le : ‖r * (u : ℚ_[p])‖ ≤ 1 := by
      rw [norm_mul, PadicInt.norm_coe]
      exact (mul_le_of_le_one_right (norm_nonneg r) (PadicInt.norm_le_one u)).trans hr_le_one
    exact (Padic.nonarchimedean z₀ (r * (u : ℚ_[p]))).trans (max_le hz0_le hru_le)
  exact ⟨t, ht_norm, ht_eval, ht_dist⟩

/-- Direct two-part corollary of `exists_root_of_higher_hensel` recording root existence
and the Newton-step distance bound $|t - t_0|_p \le |\varphi(t_0)\varphi'(t_0)^{-1}|_p$. -/
theorem exists_eval_eq_zero_of_higher_hensel (φ : ℚ_[p][X]) (t₀ : ℤ_[p]) {L : ℕ} (hL : 1 ≤ L)
    (hderiv : ∀ k, 1 ≤ k → k ≤ L → (Polynomial.derivative^[k] φ).eval (t₀ : ℚ_[p]) ≠ 0)
    (hδk : ∀ k, 2 ≤ k → k ≤ L - 1 →
      ‖((Polynomial.derivative^[k + 1] φ).eval (t₀ : ℚ_[p]) *
          ((Polynomial.derivative^[k] φ).eval (t₀ : ℚ_[p]))⁻¹ / (k + 1 : ℚ_[p])) *
        (φ.eval (t₀ : ℚ_[p]) * ((Polynomial.derivative φ).eval (t₀ : ℚ_[p]))⁻¹)‖ ≤ 1)
    (hL2 : 2 ≤ L →
      padicGaussNormPlus φ *
        ‖φ.eval (t₀ : ℚ_[p]) * ((Polynomial.derivative φ).eval (t₀ : ℚ_[p]))⁻¹ *
          ((φ.hasseDeriv L).eval (t₀ : ℚ_[p]))⁻¹‖ ≤ 1 ∧
      ‖((Polynomial.derivative^[1 + 1] φ).eval (t₀ : ℚ_[p]) *
          ((Polynomial.derivative^[1] φ).eval (t₀ : ℚ_[p]))⁻¹ / ((1 : ℕ) + 1 : ℚ_[p])) *
        (φ.eval (t₀ : ℚ_[p]) * ((Polynomial.derivative φ).eval (t₀ : ℚ_[p]))⁻¹)‖ < 1)
    (hL1 : L = 1 →
      padicGaussNormPlus φ *
        ‖φ.eval (t₀ : ℚ_[p]) * ((Polynomial.derivative φ).eval (t₀ : ℚ_[p]))⁻¹ *
          ((φ.hasseDeriv L).eval (t₀ : ℚ_[p]))⁻¹‖ < 1) :
    ∃ t : ℚ_[p], φ.eval t = 0 ∧
      ‖t - (t₀ : ℚ_[p])‖ ≤
        ‖φ.eval (t₀ : ℚ_[p]) * ((Polynomial.derivative φ).eval (t₀ : ℚ_[p]))⁻¹‖ := by
  obtain ⟨t, -, ht0, htd⟩ := exists_root_of_higher_hensel φ t₀ hL hderiv hδk hL2 hL1
  exact ⟨t, ht0, htd⟩

end HigherHensel

end Papers.arxiv_2012_08211

end
