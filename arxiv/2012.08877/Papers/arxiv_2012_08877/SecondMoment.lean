module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Julia Brandes and Igor E. Shparlinski, "Two-dimensional Weyl sums failing square-root
cancellation along lines", arXiv:2012.08877v1 (https://arxiv.org/abs/2012.08877v1; Arkiv för
Mathematik 61 (2023), no. 2, Art. 1, DOI: https://doi.org/10.4310/arkiv.2023.v61.n2.a1). Original
paper copyright (c) 2020, 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.BombieriChalkSmith
public import Papers.arxiv_2012_08877.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.NormNum.Prime

/-!
# Difference-Quotient Curve, Second Moment Identity, and Complete Sum Lower Bound

Formalization of the difference-quotient polynomial $\Delta(X_0, X_1)$ associated with
$\varphi \in \mathbb{Z}[X]$, the second moment identity and Bombieri--Chalk--Smith lower bound for
the complete exponential sum $S(p; a - c, a)$, the odd-modulus norm formula for degree-$2$
polynomials, and the existence of a large complete sum modulo $p > (2k)^4$.

## Main declarations

- `Papers.«arxiv_2012_08877».diffQuotPoly`, `Papers.«arxiv_2012_08877».diffQuotPoly_def`,
  `Papers.«arxiv_2012_08877».eval_map_diffQuotPoly_mul`,
  `Papers.«arxiv_2012_08877».eval_map_diffQuotPoly_zero`,
  `Papers.«arxiv_2012_08877».totalDegree_map_diffQuotPoly_le`,
  `Papers.«arxiv_2012_08877».totalDegree_map_diffQuotPoly_eq`,
  `Papers.«arxiv_2012_08877».not_linear_dvd_map_diffQuotPoly`: bivariate difference-quotient
  polynomial
  $\Delta(m, h) = (\varphi(m + h) - \varphi(m) + h)/h$, evaluation identities, exact total degree
  $k - 1$, and absence of vertical linear factors $c X_1 + d$ over $\overline{\mathbb{F}_p}$.
- `Papers.«arxiv_2012_08877».sum_norm_sq_completeLinearPolySum_eq`,
  `Papers.«arxiv_2012_08877».sum_norm_sq_completeLinearPolySum_ge`: exact second moment formula
  expressing
  $\sum_{a=1}^{p-1} |S(p; a - c, a)|^2$ via `MvPolynomial.planeCurveLinearExpSum` along
  $\Delta = 0$, and the lower bound $\ge \frac{1}{3} p^2$ for $p > (2k)^4$.
- `Papers.«arxiv_2012_08877».norm_completeLinearPolySum_deg_two_of_odd`: exact modulus
  $\sqrt{q}$ when
  $\deg \varphi = 2$, $q$ is odd, and $\gcd(c \cdot \mathrm{lc}(\varphi), q) = 1$.
- `Papers.«arxiv_2012_08877».exists_norm_completeLinearPolySum_ge`: existence of $a \in
  \mathbb{Z}$ with
  $p \nmid (a + c)$ and $|S(p; a, a + c)| \ge \frac{1}{3} \sqrt{p}$ for $p > (2k)^4$.
- `Papers.«arxiv_2012_08877».erratum_L2_nonreal`,
  `Papers.«arxiv_2012_08877».erratum_L2_proof_pre_Bom_e_ch`,
  `Papers.«arxiv_2012_08877».erratum_L2_proof_Bom_bd_e_ch`: counterexamples at $\varphi(X) =
  X^2$, $p = 263$,
  $c = 1$ documenting the non-real statement and proof-display discrepancies (see `README.md`).

## Source correspondence

- `main.tex` (`arXiv:2012.08877v1`, Section 2.2):
  - Eq. (2.5): `Papers.«arxiv_2012_08877».diffQuotPoly`,
    `Papers.«arxiv_2012_08877».sum_norm_sq_completeLinearPolySum_eq`.
  - Eq. (2.6): `Papers.«arxiv_2012_08877».totalDegree_map_diffQuotPoly_eq`,
    `Papers.«arxiv_2012_08877».not_linear_dvd_map_diffQuotPoly`,
    `Papers.«arxiv_2012_08877».sum_norm_sq_completeLinearPolySum_ge`.
  - Eq. (2.4): `Papers.«arxiv_2012_08877».sum_norm_sq_completeLinearPolySum_ge`.
  - Lemma 2: `Papers.«arxiv_2012_08877».exists_norm_completeLinearPolySum_ge`,
    `Papers.«arxiv_2012_08877».norm_completeLinearPolySum_deg_two_of_odd`.
-/

public section

open scoped Polynomial
open CircleMethod

namespace Papers.«arxiv_2012_08877»

/-! ### Difference-quotient bivariate polynomial -/

/-- Bivariate difference-quotient polynomial
$\Delta(X_0, X_1) = 1 + \sum_{j=0}^{\deg \varphi} \varphi_j \sum_{r=0}^{j-1}
(X_0 + X_1)^r X_0^{j - 1 - r} \in \mathbb{Z}[X_0, X_1]$ associated with $\varphi \in \mathbb{Z}[X]$,
satisfying $\Delta(m, h) h = \varphi(m + h) - \varphi(m) + h$. -/
@[expose] noncomputable def diffQuotPoly (φ : ℤ[X]) : MvPolynomial (Fin 2) ℤ :=
  1 + ∑ j ∈ Finset.range (φ.natDegree + 1),
    MvPolynomial.C (φ.coeff j) *
      ∑ r ∈ Finset.range j,
        (MvPolynomial.X 0 + MvPolynomial.X 1) ^ r * MvPolynomial.X 0 ^ (j - 1 - r)

/-- Definitional equality for `CircleMethod.diffQuotPoly`. -/
theorem diffQuotPoly_def (φ : ℤ[X]) :
    diffQuotPoly φ =
      1 + ∑ j ∈ Finset.range (φ.natDegree + 1),
        MvPolynomial.C (φ.coeff j) *
          ∑ r ∈ Finset.range j,
            (MvPolynomial.X 0 + MvPolynomial.X 1) ^ r * MvPolynomial.X 0 ^ (j - 1 - r) :=
  rfl

/-- Difference-quotient identity $\Delta(m, h) h = \varphi(m + h) - \varphi(m) + h$ for
$\varphi \in \mathbb{Z}[X]$ and $m, h$ in any commutative ring $R$. -/
theorem eval_map_diffQuotPoly_mul {R : Type*} [CommRing R] (φ : ℤ[X]) (m h : R) :
    MvPolynomial.eval ![m, h] (MvPolynomial.map (Int.castRingHom R) (diffQuotPoly φ)) * h =
      (φ.map (Int.castRingHom R)).eval (m + h) - (φ.map (Int.castRingHom R)).eval m + h := by
  let ι : ℤ →+* R := Int.castRingHom R
  have heval : MvPolynomial.eval ![m, h] (MvPolynomial.map ι (diffQuotPoly φ)) =
      1 + ∑ j ∈ Finset.range (φ.natDegree + 1),
        ι (φ.coeff j) * ∑ r ∈ Finset.range j, (m + h) ^ r * m ^ (j - 1 - r) := by
    simp [diffQuotPoly_def]
  rw [heval, add_mul, one_mul, Finset.sum_mul]
  have hsum : ∑ j ∈ Finset.range (φ.natDegree + 1),
      ι (φ.coeff j) * (∑ r ∈ Finset.range j, (m + h) ^ r * m ^ (j - 1 - r)) * h =
      ∑ j ∈ Finset.range (φ.natDegree + 1), ι (φ.coeff j) * ((m + h) ^ j - m ^ j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hg := geom_sum₂_mul (m + h) m j
    rw [add_sub_cancel_left] at hg
    rw [mul_assoc, hg]
  rw [hsum]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hφ (x : R) : (φ.map ι).eval x =
      ∑ j ∈ Finset.range (φ.natDegree + 1), ι (φ.coeff j) * x ^ j := by
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  rw [hφ (m + h), hφ m]
  ring

/-- Evaluation of `CircleMethod.diffQuotPoly` along $X_1 = 0$: for $\varphi \in \mathbb{Z}[X]$ and
$m$ in any commutative ring $R$, $\Delta(m, 0) = \varphi'(m) + 1$. -/
theorem eval_map_diffQuotPoly_zero {R : Type*} [CommRing R] (φ : ℤ[X]) (m : R) :
    MvPolynomial.eval ![m, 0] (MvPolynomial.map (Int.castRingHom R) (diffQuotPoly φ)) =
      (φ.map (Int.castRingHom R)).derivative.eval m + 1 := by
  let ι : ℤ →+* R := Int.castRingHom R
  have heval : MvPolynomial.eval ![m, 0] (MvPolynomial.map ι (diffQuotPoly φ)) =
      1 + ∑ j ∈ Finset.range (φ.natDegree + 1),
        ι (φ.coeff j) * ((j : R) * m ^ (j - 1)) := by
    simp only [diffQuotPoly_def, map_add, map_one, map_sum, map_mul, map_pow, MvPolynomial.map_C,
      MvPolynomial.map_X, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [geom_sum₂_self]
  have hderiv : (φ.map ι).derivative.eval m =
      ∑ j ∈ Finset.range (φ.natDegree + 1), ι (φ.coeff j) * ((j : R) * m ^ (j - 1)) := by
    rw [Polynomial.derivative_map, Polynomial.eval_map]
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow φ, Polynomial.derivative_sum]
    simp only [Polynomial.derivative_C_mul_X_pow]
    rw [← Polynomial.coe_eval₂RingHom, map_sum]
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, map_natCast]
    ring
  rw [heval, hderiv, add_comm]

private lemma totalDegree_X_le {R σ : Type*} [CommSemiring R] (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  cases subsingleton_or_nontrivial R
  · rw [Subsingleton.elim (MvPolynomial.X i) 0, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le 1
  · exact (MvPolynomial.totalDegree_X i).le

/-- Total degree upper bound $\deg \Delta \le \deg \varphi - 1$ (with truncated natural-number
subtraction) for $\varphi \in \mathbb{Z}[X]$ after scalar extension to any commutative ring $R$. -/
theorem totalDegree_map_diffQuotPoly_le {R : Type*} [CommRing R] (φ : ℤ[X]) :
    (MvPolynomial.map (Int.castRingHom R) (diffQuotPoly φ)).totalDegree ≤ φ.natDegree - 1 := by
  rw [diffQuotPoly_def, map_add, map_one, map_sum]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine MvPolynomial.totalDegree_finsetSum_le fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [map_mul, MvPolynomial.map_C, map_sum]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine MvPolynomial.totalDegree_finsetSum_le fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  rw [map_mul, map_pow, map_pow, map_add, MvPolynomial.map_X, MvPolynomial.map_X]
  have hx01 : (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) R).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le (totalDegree_X_le 0) (totalDegree_X_le 1))
  have hp1 :
      ((MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ r).totalDegree ≤ r :=
    (MvPolynomial.totalDegree_pow _ _).trans (by nlinarith)
  have hp2 :
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ (j - 1 - r)).totalDegree ≤ j - 1 - r :=
    (MvPolynomial.totalDegree_pow _ _).trans (by nlinarith [totalDegree_X_le (R := R) (0 : Fin 2)])
  have hmul := (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hp1 hp2)
  omega

private lemma natDegree_eval₂Hom_X_C_le {R : Type*} [CommRing R] (u : R)
    (p : MvPolynomial (Fin 2) R) :
    (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C u] p).natDegree ≤
      p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [show Polynomial.C (p.coeff s) * (Polynomial.X ^ s 0 * Polynomial.C u ^ s 1) =
      Polynomial.C (p.coeff s * u ^ s 1) * Polynomial.X ^ s 0 by
      rw [← Polynomial.C_pow, Polynomial.C_mul]; ring]
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  have hle : s 0 ≤ s.sum fun _ e ↦ e := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    omega
  exact hle.trans (MvPolynomial.le_totalDegree hs)

private lemma coeff_eval₂Hom_map_diffQuotPoly {R : Type*} [CommRing R] [Nontrivial R]
    {φ : ℤ[X]} (hφ : 2 ≤ φ.natDegree) (u : R) :
    (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C u]
      (MvPolynomial.map (Int.castRingHom R) (diffQuotPoly φ))).coeff (φ.natDegree - 1) =
      (φ.natDegree : R) * ((φ.leadingCoeff : ℤ) : R) := by
  let ι : ℤ →+* R := Int.castRingHom R
  let Φ : MvPolynomial (Fin 2) R →+* Polynomial R :=
    MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C u]
  have hmap0 : MvPolynomial.map ι (diffQuotPoly φ) =
      1 + ∑ j ∈ Finset.range (φ.natDegree + 1),
        MvPolynomial.C (ι (φ.coeff j)) *
          ∑ r ∈ Finset.range j,
            (MvPolynomial.X 0 + MvPolynomial.X 1) ^ r * MvPolynomial.X 0 ^ (j - 1 - r) := by
    simp [diffQuotPoly_def]
  have hmap : Φ (MvPolynomial.map ι (diffQuotPoly φ)) =
      1 + ∑ j ∈ Finset.range (φ.natDegree + 1),
        Polynomial.C (ι (φ.coeff j)) *
          ∑ r ∈ Finset.range j,
            (Polynomial.X + Polynomial.C u) ^ r * Polynomial.X ^ (j - 1 - r) := by
    rw [hmap0]
    simp only [Φ, map_add, map_one, map_sum, map_mul, map_pow, MvPolynomial.eval₂Hom_C,
      MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hmap, Finset.sum_range_succ, Polynomial.coeff_add, Polynomial.coeff_add]
  have h1 : (1 : Polynomial R).coeff (φ.natDegree - 1) = 0 := by
    rw [← Polynomial.C_1, Polynomial.coeff_C, ite_eq_right]
    intro h0
    omega
  have hlt : (∑ j ∈ Finset.range φ.natDegree,
      Polynomial.C (ι (φ.coeff j)) *
        ∑ r ∈ Finset.range j,
          (Polynomial.X + Polynomial.C u) ^ r * Polynomial.X ^ (j - 1 - r)).coeff
        (φ.natDegree - 1) = 0 := by
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    refine (Polynomial.natDegree_mul_le).trans_lt ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine (Polynomial.natDegree_sum_le_of_forall_le (n := j - 1) _ _ fun r hr ↦ ?_).trans_lt
      (by omega)
    rw [Finset.mem_range] at hr
    refine (Polynomial.natDegree_mul_le).trans ?_
    have h1r : ((Polynomial.X + Polynomial.C u) ^ r).natDegree ≤ r :=
      (Polynomial.natDegree_pow_le).trans (by
        have hXC : (Polynomial.X + Polynomial.C u).natDegree ≤ 1 :=
          (Polynomial.natDegree_add_le _ _).trans (by simp)
        nlinarith)
    have h2r : (Polynomial.X ^ (j - 1 - r) : Polynomial R).natDegree ≤ j - 1 - r :=
      Polynomial.natDegree_X_pow_le _
    omega
  rw [h1, hlt, zero_add, zero_add, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  have hlead : ∀ r ∈ Finset.range φ.natDegree,
      ((Polynomial.X + Polynomial.C u) ^ r * Polynomial.X ^ (φ.natDegree - 1 - r)).coeff
        (φ.natDegree - 1) = 1 := fun r hr ↦ by
    rw [Finset.mem_range] at hr
    have hmon1 : ((Polynomial.X + Polynomial.C u) ^ r).Monic :=
      (Polynomial.monic_X_add_C u).pow r
    have hmon2 : (Polynomial.X ^ (φ.natDegree - 1 - r) : Polynomial R).Monic :=
      Polynomial.monic_X_pow _
    have hmon := hmon1.mul hmon2
    have hdeg1 : ((Polynomial.X + Polynomial.C u) ^ r).natDegree = r := by
      rw [(Polynomial.monic_X_add_C u).natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
    have hdeg2 : (Polynomial.X ^ (φ.natDegree - 1 - r) : Polynomial R).natDegree =
        φ.natDegree - 1 - r :=
      Polynomial.natDegree_X_pow _
    have hdeg : ((Polynomial.X + Polynomial.C u) ^ r *
        Polynomial.X ^ (φ.natDegree - 1 - r)).natDegree = φ.natDegree - 1 := by
      rw [hmon1.natDegree_mul' hmon2.ne_zero, hdeg1, hdeg2]
      omega
    have hcoeff_eq :
        ((Polynomial.X + Polynomial.C u) ^ r *
            Polynomial.X ^ (φ.natDegree - 1 - r)).coeff (φ.natDegree - 1) =
          ((Polynomial.X + Polynomial.C u) ^ r *
            Polynomial.X ^ (φ.natDegree - 1 - r)).coeff
              ((Polynomial.X + Polynomial.C u) ^ r *
                Polynomial.X ^ (φ.natDegree - 1 - r)).natDegree :=
      congrArg _ hdeg.symm
    rw [hcoeff_eq, Polynomial.coeff_natDegree]
    exact hmon.leadingCoeff
  rw [Finset.sum_congr rfl hlead, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Polynomial.leadingCoeff]
  change ι (φ.coeff φ.natDegree) * (φ.natDegree : R) =
    (φ.natDegree : R) * ι (φ.coeff φ.natDegree)
  ring

/-- Exact total degree $\deg \Delta = \deg \varphi - 1$ for $\varphi \in \mathbb{Z}[X]$ over any
field $F$ when $\deg \varphi \ge 2$, $(\deg \varphi : F) \ne 0$, and
$(\mathrm{lc}(\varphi) : F) \ne 0$. -/
theorem totalDegree_map_diffQuotPoly_eq {F : Type*} [Field F] (φ : ℤ[X])
    (hφ : 2 ≤ φ.natDegree) (hdeg : (φ.natDegree : F) ≠ 0)
    (hlc : ((φ.leadingCoeff : ℤ) : F) ≠ 0) :
    (MvPolynomial.map (Int.castRingHom F) (diffQuotPoly φ)).totalDegree = φ.natDegree - 1 := by
  refine le_antisymm (totalDegree_map_diffQuotPoly_le φ) ?_
  have hcoeff := coeff_eval₂Hom_map_diffQuotPoly hφ (0 : F)
  have hne : (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C (0 : F)]
      (MvPolynomial.map (Int.castRingHom F) (diffQuotPoly φ))).coeff (φ.natDegree - 1) ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero hdeg hlc
  exact (Polynomial.le_natDegree_of_ne_zero hne).trans (natDegree_eval₂Hom_X_C_le (0 : F) _)

/-- For $\varphi \in \mathbb{Z}[X]$, a prime $p$ with $2 \le \deg \varphi < p$ and
$p \nmid \mathrm{lc}(\varphi)$, $c \in \mathbb{Z}$ with $p \nmid c$, and
$d \in \overline{\mathbb{F}_p}$, the polynomial $\Delta(X_0, X_1)$ over
$\overline{\mathbb{F}_p}$ is not divisible by $0 \cdot X_0 + c X_1 + d$. -/
theorem not_linear_dvd_map_diffQuotPoly (φ : ℤ[X]) (hφ : 2 ≤ φ.natDegree) {p : ℕ} [Fact p.Prime]
    (hp : φ.natDegree < p) (hlc : ¬ (p : ℤ) ∣ φ.leadingCoeff) {c : ℤ} (hc : ¬ (p : ℤ) ∣ c)
    (d : AlgebraicClosure (ZMod p)) :
    ¬ (MvPolynomial.C (0 : AlgebraicClosure (ZMod p)) * MvPolynomial.X 0 +
        MvPolynomial.C (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (c : ZMod p)) *
          MvPolynomial.X 1 +
        MvPolynomial.C d ∣
      MvPolynomial.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))
        (MvPolynomial.map (Int.castRingHom (ZMod p)) (diffQuotPoly φ))) := by
  let Ω := AlgebraicClosure (ZMod p)
  let ι : ZMod p →+* Ω := algebraMap (ZMod p) Ω
  have hc_zmod : (c : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hc_ne : ι (c : ZMod p) ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hc_zmod
  let u : Ω := -d / ι (c : ZMod p)
  let Φ : MvPolynomial (Fin 2) Ω →+* Polynomial Ω :=
    MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C u]
  rintro ⟨q, hq⟩
  have hL : Φ (MvPolynomial.C (0 : Ω) * MvPolynomial.X 0 +
      MvPolynomial.C (ι (c : ZMod p)) * MvPolynomial.X 1 + MvPolynomial.C d) = 0 := by
    simp only [Φ, map_add, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
      Matrix.cons_val_one, Matrix.cons_val_fin_one, map_zero, zero_mul, zero_add]
    rw [← Polynomial.C_mul, ← Polynomial.C_add,
      show ι (c : ZMod p) * u + d = 0 by dsimp [u]; field_simp [hc_ne]; ring,
      Polynomial.C_0]
  have hcomp : ι.comp (Int.castRingHom (ZMod p)) = Int.castRingHom Ω := Subsingleton.elim _ _
  have hmap : MvPolynomial.map ι (MvPolynomial.map (Int.castRingHom (ZMod p)) (diffQuotPoly φ)) =
      MvPolynomial.map (Int.castRingHom Ω) (diffQuotPoly φ) := by
    rw [MvPolynomial.map_map, hcomp]
  have hzero : Φ (MvPolynomial.map (Int.castRingHom Ω) (diffQuotPoly φ)) = 0 := by
    rw [← hmap, hq, map_mul, hL, zero_mul]
  have hcoeff := coeff_eval₂Hom_map_diffQuotPoly hφ u
  change (Φ (MvPolynomial.map (Int.castRingHom Ω) (diffQuotPoly φ))).coeff (φ.natDegree - 1) =
    (φ.natDegree : Ω) * ((φ.leadingCoeff : ℤ) : Ω) at hcoeff
  rw [hzero, Polynomial.coeff_zero] at hcoeff
  have hdeg_zmod : (φ.natDegree : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hp
  have hdeg_ne : (φ.natDegree : Ω) ≠ 0 := by
    have h := (map_ne_zero_iff ι ι.injective).mpr hdeg_zmod
    simpa [ι] using h
  have hlc_zmod : ((φ.leadingCoeff : ℤ) : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hlc_ne : ((φ.leadingCoeff : ℤ) : Ω) ≠ 0 := by
    have h := (map_ne_zero_iff ι ι.injective).mpr hlc_zmod
    simpa [ι] using h
  exact mul_ne_zero hdeg_ne hlc_ne hcoeff.symm

/-! ### Second moment identity and Bombieri--Chalk--Smith lower bound -/

private lemma starRingEnd_stdAddChar {q : ℕ} [NeZero q] (x : ZMod q) :
    starRingEnd ℂ (ZMod.stdAddChar x : ℂ) = (ZMod.stdAddChar (-x) : ℂ) := by
  rw [ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj,
    ← AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply]

private lemma sum_mul_conj_stdAddChar_eq (φ : ℤ[X]) {p : ℕ} [Fact p.Prime] (c : ZMod p) :
    (∑ a : ZMod p,
      (∑ x : ZMod p,
        (ZMod.stdAddChar (a * ((φ.map (Int.castRingHom (ZMod p))).eval x + x) - c * x) : ℂ)) *
      starRingEnd ℂ
        (∑ x : ZMod p,
          (ZMod.stdAddChar (a * ((φ.map (Int.castRingHom (ZMod p))).eval x + x) - c * x) : ℂ))) =
      ∑ m : ZMod p, ∑ h : ZMod p,
        if MvPolynomial.eval ![m, h]
            (MvPolynomial.map (Int.castRingHom (ZMod p)) (diffQuotPoly φ)) * h = 0 then
          (p : ℂ) * (ZMod.stdAddChar (c * h) : ℂ)
        else 0 := by
  let ψ : (ZMod p)[X] := φ.map (Int.castRingHom (ZMod p))
  let Δ : MvPolynomial (Fin 2) (ZMod p) :=
    MvPolynomial.map (Int.castRingHom (ZMod p)) (diffQuotPoly φ)
  let T : ZMod p → ℂ := fun a ↦
    ∑ x : ZMod p, (ZMod.stdAddChar (a * (ψ.eval x + x) - c * x) : ℂ)
  change ∑ a : ZMod p, T a * starRingEnd ℂ (T a) =
    ∑ m : ZMod p, ∑ h : ZMod p,
      if MvPolynomial.eval ![m, h] Δ * h = 0 then (p : ℂ) * (ZMod.stdAddChar (c * h) : ℂ) else 0
  have hexpand : ∑ a : ZMod p, T a * starRingEnd ℂ (T a) =
      ∑ m : ZMod p, ∑ n : ZMod p,
        (∑ a : ZMod p, (ZMod.stdAddChar (a * ((ψ.eval m + m) - (ψ.eval n + n))) : ℂ)) *
          (ZMod.stdAddChar (c * (n - m)) : ℂ) := by
    have hterm (a : ZMod p) : T a * starRingEnd ℂ (T a) =
        ∑ m : ZMod p, ∑ n : ZMod p,
          (ZMod.stdAddChar (a * ((ψ.eval m + m) - (ψ.eval n + n))) : ℂ) *
            (ZMod.stdAddChar (c * (n - m)) : ℂ) := by
      dsimp [T]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [starRingEnd_stdAddChar, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1; ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.sum_mul]
  rw [hexpand]
  have hreindex : ∀ m : ZMod p,
      (∑ n : ZMod p,
        (∑ a : ZMod p, (ZMod.stdAddChar (a * ((ψ.eval m + m) - (ψ.eval n + n))) : ℂ)) *
          (ZMod.stdAddChar (c * (n - m)) : ℂ)) =
        ∑ h : ZMod p,
          (∑ a : ZMod p,
            (ZMod.stdAddChar (a * ((ψ.eval m + m) - (ψ.eval (m + h) + (m + h)))) : ℂ)) *
            (ZMod.stdAddChar (c * h) : ℂ) := fun m ↦ by
    symm
    refine Fintype.sum_equiv (Equiv.addLeft m) _ _ fun h ↦ ?_
    simp [add_sub_cancel_left]
  simp_rw [hreindex]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
  have hdiff : (ψ.eval m + m) - (ψ.eval (m + h) + (m + h)) =
      -(MvPolynomial.eval ![m, h] Δ * h) := by
    have hm := eval_map_diffQuotPoly_mul φ m h
    change MvPolynomial.eval ![m, h] Δ * h = ψ.eval (m + h) - ψ.eval m + h at hm
    rw [hm]
    ring
  have hchar : ∑ a : ZMod p,
      (ZMod.stdAddChar (a * ((ψ.eval m + m) - (ψ.eval (m + h) + (m + h)))) : ℂ) =
      ∑ a : ZMod p, (ZMod.stdAddChar ((-(MvPolynomial.eval ![m, h] Δ * h)) * a) : ℂ) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hdiff]
    congr 1; ring
  rw [hchar, ZMod.sum_stdAddChar_mul]
  by_cases heq : MvPolynomial.eval ![m, h] Δ * h = 0 <;> simp [heq]

private lemma sum_norm_sq_completeLinearPolySum_complex_eq (φ : ℤ[X]) {p : ℕ} [Fact p.Prime]
    (c : ZMod p) :
    ((∑ a : ZMod p,
      ‖∑ x : ZMod p,
        (ZMod.stdAddChar (a * ((φ.map (Int.castRingHom (ZMod p))).eval x + x) - c * x) : ℂ)‖ ^ 2 :
        ℝ) : ℂ) =
      (p : ℂ) ^ 2 + (p : ℂ) *
        ((MvPolynomial.map (Int.castRingHom (ZMod p)) (diffQuotPoly φ)).planeCurveLinearExpSum 0 c -
          ((Finset.univ.filter fun m : ZMod p ↦
            MvPolynomial.eval ![m, 0]
              (MvPolynomial.map (Int.castRingHom (ZMod p)) (diffQuotPoly φ)) = 0).card : ℂ)) := by
  let ψ : (ZMod p)[X] := φ.map (Int.castRingHom (ZMod p))
  let Δ : MvPolynomial (Fin 2) (ZMod p) :=
    MvPolynomial.map (Int.castRingHom (ZMod p)) (diffQuotPoly φ)
  let T : ZMod p → ℂ := fun a ↦
    ∑ x : ZMod p, (ZMod.stdAddChar (a * (ψ.eval x + x) - c * x) : ℂ)
  have hsq_sum : ((∑ a : ZMod p, ‖T a‖ ^ 2 : ℝ) : ℂ) =
      ∑ a : ZMod p, T a * starRingEnd ℂ (T a) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  have hchar_sum : ∑ a : ZMod p, T a * starRingEnd ℂ (T a) =
      ∑ m : ZMod p, ∑ h : ZMod p,
        if MvPolynomial.eval ![m, h] Δ * h = 0 then
          (p : ℂ) * (ZMod.stdAddChar (c * h) : ℂ)
        else 0 :=
    sum_mul_conj_stdAddChar_eq φ c
  change ((∑ a : ZMod p, ‖T a‖ ^ 2 : ℝ) : ℂ) =
    (p : ℂ) ^ 2 + (p : ℂ) * (Δ.planeCurveLinearExpSum 0 c -
      ((Finset.univ.filter fun m : ZMod p ↦ MvPolynomial.eval ![m, 0] Δ = 0).card : ℂ))
  rw [hsq_sum, hchar_sum]
  have hsplit_h : ∀ m : ZMod p,
      (∑ h : ZMod p, if MvPolynomial.eval ![m, h] Δ * h = 0 then
        (p : ℂ) * (ZMod.stdAddChar (c * h) : ℂ) else 0) =
        (p : ℂ) + (p : ℂ) * ∑ h : ZMod p,
          if h ≠ 0 ∧ MvPolynomial.eval ![m, h] Δ = 0 then
            (ZMod.stdAddChar (c * h) : ℂ) else 0 := fun m ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    have h0 : (if MvPolynomial.eval ![m, 0] Δ * 0 = 0 then
        (p : ℂ) * (ZMod.stdAddChar (c * 0) : ℂ) else 0) = (p : ℂ) := by
      simp
    have hrest :
        (∑ h ∈ (Finset.univ : Finset (ZMod p)).erase 0,
          if MvPolynomial.eval ![m, h] Δ * h = 0 then
            (p : ℂ) * (ZMod.stdAddChar (c * h) : ℂ) else 0) =
          (p : ℂ) * ∑ h : ZMod p,
            if h ≠ 0 ∧ MvPolynomial.eval ![m, h] Δ = 0 then
              (ZMod.stdAddChar (c * h) : ℂ) else 0 := by
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
      simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      have hh0 : h ≠ 0 := Finset.ne_of_mem_erase hh
      simp [hh0, mul_eq_zero]
    rw [h0, hrest]
  simp_rw [hsplit_h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, ← sq, ← Finset.mul_sum]
  congr 2
  have hfilt_eq :
      Δ.planeCurveLinearExpSum 0 c =
        ∑ m : ZMod p, ∑ h : ZMod p,
          if MvPolynomial.eval ![m, h] Δ = 0 then (ZMod.stdAddChar (c * h) : ℂ) else 0 := by
    rw [MvPolynomial.planeCurveLinearExpSum_eq_sum_prod, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
    simp [zero_mul, zero_add]
  rw [hfilt_eq]
  have hsplit_zero : ∀ m : ZMod p,
      (∑ h : ZMod p, if MvPolynomial.eval ![m, h] Δ = 0 then
        (ZMod.stdAddChar (c * h) : ℂ) else 0) =
        (∑ h : ZMod p, if h ≠ 0 ∧ MvPolynomial.eval ![m, h] Δ = 0 then
          (ZMod.stdAddChar (c * h) : ℂ) else 0) +
        (if MvPolynomial.eval ![m, 0] Δ = 0 then (1 : ℂ) else 0) := fun m ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    have hne : ∑ h ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        (if MvPolynomial.eval ![m, h] Δ = 0 then (ZMod.stdAddChar (c * h) : ℂ) else 0) =
        ∑ h ∈ (Finset.univ : Finset (ZMod p)).erase 0,
          if h ≠ 0 ∧ MvPolynomial.eval ![m, h] Δ = 0 then
            (ZMod.stdAddChar (c * h) : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      simp [Finset.ne_of_mem_erase hh]
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add, hne, mul_zero,
      AddChar.map_zero_eq_one]
    ring
  simp_rw [hsplit_zero, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  ring

/-- For $\varphi \in \mathbb{Z}[X]$, a prime $p$, and $c \in \mathbb{Z}$ with $p \nmid c$, the
second moment $\sum_{a=1}^{p-1} \|S(p; a - c, a)\|^2$ equals $p^2 + p (\mathrm{Re}(\Sigma) - N_0)$,
where $\Sigma$ is `MvPolynomial.planeCurveLinearExpSum` along $\Delta(m, h) = 0$ over
$\mathbb{F}_p$ with phase $(0, c)$ and $N_0 = \#\{m \in \mathbb{F}_p : \Delta(m, 0) = 0\}$. -/
theorem sum_norm_sq_completeLinearPolySum_eq (φ : ℤ[X]) {p : ℕ} [Fact p.Prime] {c : ℤ}
    (hc : ¬ (p : ℤ) ∣ c) :
    (∑ a ∈ Finset.Icc 1 (p - 1),
      ‖completeLinearPolySum φ p ((a : ℤ) - c) (a : ℤ)‖ ^ 2 : ℝ) =
      (p : ℝ) ^ 2 + (p : ℝ) *
        (((MvPolynomial.map (Int.castRingHom (ZMod p)) (diffQuotPoly φ)).planeCurveLinearExpSum
            0 (c : ZMod p)).re -
          ((Finset.univ.filter fun m : ZMod p ↦
            MvPolynomial.eval ![m, 0]
              (MvPolynomial.map (Int.castRingHom (ZMod p)) (diffQuotPoly φ)) = 0).card : ℝ)) := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  let ψ : (ZMod p)[X] := φ.map (Int.castRingHom (ZMod p))
  let Δ : MvPolynomial (Fin 2) (ZMod p) :=
    MvPolynomial.map (Int.castRingHom (ZMod p)) (diffQuotPoly φ)
  let T : ZMod p → ℂ := fun a ↦
    ∑ x : ZMod p, (ZMod.stdAddChar (a * (ψ.eval x + x) - (c : ZMod p) * x) : ℂ)
  have hc_zmod : (c : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hT_eq : ∀ a : ℕ, completeLinearPolySum φ p ((a : ℤ) - c) (a : ℤ) = T (a : ZMod p) := by
    intro a
    rw [completeLinearPolySum_eq_sum_stdAddChar]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 1
    simp only [Int.cast_sub, Int.cast_natCast, ψ]
    ring
  have hT0 : T 0 = 0 := by
    dsimp [T]
    have hsum : ∑ x : ZMod p, (ZMod.stdAddChar (0 * (ψ.eval x + x) - (c : ZMod p) * x) : ℂ) =
        ∑ x : ZMod p, (ZMod.stdAddChar (-(c : ZMod p) * x) : ℂ) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      congr 1; ring
    rw [hsum, ZMod.sum_stdAddChar_mul, ite_eq_right (neg_ne_zero.mpr hc_zmod)]
  have hsum_zmod :
      (∑ a ∈ Finset.Icc 1 (p - 1),
        ‖completeLinearPolySum φ p ((a : ℤ) - c) (a : ℤ)‖ ^ 2 : ℝ) =
        ∑ a : ZMod p, ‖T a‖ ^ 2 := by
    have hbij :
        ∑ a ∈ Finset.Icc 1 (p - 1), ‖completeLinearPolySum φ p ((a : ℤ) - c) (a : ℤ)‖ ^ 2 =
          ∑ a ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖T a‖ ^ 2 := by
      refine Finset.sum_bij (fun a _ ↦ (a : ZMod p)) (fun a ha ↦ ?_)
        (fun a₁ ha₁ a₂ ha₂ heq ↦ ?_) (fun b hb ↦ ?_) (fun a _ ↦ by rw [hT_eq])
      · rw [Finset.mem_Icc] at ha
        refine Finset.mem_erase.mpr ⟨fun h0 ↦ ?_, Finset.mem_univ _⟩
        rw [ZMod.natCast_eq_zero_iff] at h0
        have := Nat.le_of_dvd ha.1 h0
        omega
      · rw [Finset.mem_Icc] at ha₁ ha₂
        have heq' : (a₁ : ZMod p).val = (a₂ : ZMod p).val := congrArg ZMod.val heq
        rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at heq'
      · obtain ⟨hb0, _⟩ := Finset.mem_erase.mp hb
        have hpos : 1 ≤ b.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero b).mpr hb0)
        exact ⟨b.val, Finset.mem_Icc.mpr ⟨hpos, by have := b.val_lt; omega⟩,
          ZMod.natCast_zmod_val b⟩
    rw [hbij, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), hT0, norm_zero,
      sq, mul_zero, zero_add]
  rw [hsum_zmod]
  have hcomplex := sum_norm_sq_completeLinearPolySum_complex_eq φ (c : ZMod p)
  have hre := congrArg Complex.re hcomplex
  rw [Complex.ofReal_re] at hre
  have hrhs_re :
      ((p : ℂ) ^ 2 + (p : ℂ) * (Δ.planeCurveLinearExpSum 0 (c : ZMod p) -
        ((Finset.univ.filter fun m : ZMod p ↦ MvPolynomial.eval ![m, 0] Δ = 0).card : ℂ))).re =
      (p : ℝ) ^ 2 + (p : ℝ) * ((Δ.planeCurveLinearExpSum 0 (c : ZMod p)).re -
        ((Finset.univ.filter fun m : ZMod p ↦ MvPolynomial.eval ![m, 0] Δ = 0).card : ℝ)) := by
    rw [show (p : ℂ) ^ 2 = (((p : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      show (p : ℂ) = ((p : ℝ) : ℂ) by rfl,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.sub_re, Complex.natCast_re]
  exact hre.trans hrhs_re

/-- Second moment lower bound $\sum_{a=1}^{p-1} \|S(p; a - c, a)\|^2 \ge \frac{1}{3} p^2$ for
$\varphi \in \mathbb{Z}[X]$ of degree $\deg \varphi \ge 2$, a prime $p > (2 \deg \varphi)^4$ with
$p \nmid \mathrm{lc}(\varphi)$, and $c \in \mathbb{Z}$ with $p \nmid c$. -/
theorem sum_norm_sq_completeLinearPolySum_ge (φ : ℤ[X]) (hφ : 2 ≤ φ.natDegree) {p : ℕ}
    (hp : p.Prime) (hp_gt : (2 * φ.natDegree) ^ 4 < p) (hlc : ¬ (p : ℤ) ∣ φ.leadingCoeff)
    {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) :
    (1 / 3 : ℝ) * (p : ℝ) ^ 2 ≤
      ∑ a ∈ Finset.Icc 1 (p - 1),
        ‖completeLinearPolySum φ p ((a : ℤ) - c) (a : ℤ)‖ ^ 2 := by
  have hp_fact : Fact p.Prime := ⟨hp⟩
  let k := φ.natDegree
  let Δ : MvPolynomial (Fin 2) (ZMod p) :=
    MvPolynomial.map (Int.castRingHom (ZMod p)) (diffQuotPoly φ)
  have hk_lt : k < p := by
    have h1 : k < (2 * k) ^ 4 := by
      have hk1 : 1 ≤ k := by omega
      have h2 : k * 1 ≤ k * k := Nat.mul_le_mul_left k hk1
      have h3 : k ≤ k * k * k * k := by nlinarith
      rw [show (2 * k) ^ 4 = 16 * (k * k * k * k) by ring]
      omega
    exact h1.trans hp_gt
  have hdeg_zmod : (k : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hk_lt
  have hlc_zmod : ((φ.leadingCoeff : ℤ) : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hΔ_deg : Δ.totalDegree = k - 1 :=
    totalDegree_map_diffQuotPoly_eq φ hφ hdeg_zmod hlc_zmod
  have hc_zmod : (c : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hb_ne : ((0 : ZMod p), (c : ZMod p)) ≠ (0, 0) := fun h ↦
    hc_zmod (Prod.mk.inj h).2
  have hndvd : ∀ d : AlgebraicClosure (ZMod p),
      ¬ (MvPolynomial.C (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) 0) * MvPolynomial.X 0 +
          MvPolynomial.C (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (c : ZMod p)) *
            MvPolynomial.X 1 + MvPolynomial.C d ∣
        MvPolynomial.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) Δ) := fun d ↦ by
    simpa only [map_zero] using not_linear_dvd_map_diffQuotPoly φ hφ hk_lt hlc hc d
  have hbom : ‖Δ.planeCurveLinearExpSum 0 (c : ZMod p)‖ ≤
      2 * ((k - 1 : ℕ) : ℝ) ^ 2 * Real.sqrt p := by
    simpa [hΔ_deg] using MvPolynomial.norm_planeCurveLinearExpSum_le
      (by omega : 1 ≤ Δ.totalDegree) hb_ne hndvd
  have hre_ge : -(2 * ((k - 1 : ℕ) : ℝ) ^ 2 * Real.sqrt p) ≤
      (Δ.planeCurveLinearExpSum 0 (c : ZMod p)).re := by
    have habs : |(Δ.planeCurveLinearExpSum 0 (c : ZMod p)).re| ≤
        ‖Δ.planeCurveLinearExpSum 0 (c : ZMod p)‖ := Complex.abs_re_le_norm _
    linarith [(abs_le.mp habs).1]
  let Q : (ZMod p)[X] := (φ.map (Int.castRingHom (ZMod p))).derivative + 1
  have hQ_coeff : Q.coeff (k - 1) = (k : ZMod p) * ((φ.leadingCoeff : ℤ) : ZMod p) := by
    dsimp only [Q]
    rw [Polynomial.coeff_add, Polynomial.coeff_one, ite_eq_right (by omega), add_zero,
      Polynomial.coeff_derivative, Polynomial.coeff_map,
      show k - 1 + 1 = k by omega, Polynomial.leadingCoeff,
      show ((k - 1 : ℕ) : ZMod p) + 1 = (k : ZMod p) from by
        rw [← Nat.cast_one (R := ZMod p), ← Nat.cast_add]
        exact congrArg Nat.cast (by omega)]
    change ((φ.coeff k : ℤ) : ZMod p) * (k : ZMod p) = (k : ZMod p) * ((φ.coeff k : ℤ) : ZMod p)
    ring
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by
    have h := hQ_coeff
    rw [h0, Polynomial.coeff_zero] at h
    exact mul_ne_zero hdeg_zmod hlc_zmod h.symm
  have hQ_deg : Q.natDegree ≤ k - 1 := by
    dsimp [Q]
    refine (Polynomial.natDegree_add_le _ _).trans ?_
    rw [Polynomial.natDegree_one, max_eq_left (Nat.zero_le _)]
    exact (Polynomial.natDegree_derivative_le _).trans
      (Nat.sub_le_sub_right Polynomial.natDegree_map_le 1)
  have hcard_le :
      (Finset.univ.filter fun m : ZMod p ↦ MvPolynomial.eval ![m, 0] Δ = 0).card ≤ k - 1 := by
    have hsub : (Finset.univ.filter fun m : ZMod p ↦ MvPolynomial.eval ![m, 0] Δ = 0) ⊆
        Q.roots.toFinset := fun m hm ↦ by
      rw [Finset.mem_filter] at hm
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot]
      dsimp [Q]
      rw [Polynomial.eval_add, Polynomial.eval_one, ← eval_map_diffQuotPoly_zero φ m]
      exact hm.2
    exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
      (Q.card_roots'.trans hQ_deg))
  have hcard_real :
      ((Finset.univ.filter fun m : ZMod p ↦ MvPolynomial.eval ![m, 0] Δ = 0).card : ℝ) ≤
        ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast hcard_le
  rw [sum_norm_sq_completeLinearPolySum_eq φ hc]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have h4k2 : 4 * (k : ℝ) ^ 2 < Real.sqrt p := by
    have hpow : (4 * (k : ℝ) ^ 2) ^ 2 < (p : ℝ) := by
      have hp_real : (2 * (k : ℝ)) ^ 4 < (p : ℝ) := by exact_mod_cast hp_gt
      linarith
    calc 4 * (k : ℝ) ^ 2
        = Real.sqrt ((4 * (k : ℝ) ^ 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ < Real.sqrt p := Real.sqrt_lt_sqrt (by positivity) hpow
  have hsqrt_sq : Real.sqrt p * Real.sqrt p = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hφ
  have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hsqrt_ge16 : 16 < Real.sqrt p := by nlinarith
  have herr_lt : 2 * ((k - 1 : ℕ) : ℝ) ^ 2 * Real.sqrt p + ((k - 1 : ℕ) : ℝ) ≤
      (2 / 3 : ℝ) * (p : ℝ) := by
    rw [hkm1]
    have hp_ge_sqrt : 4 * (k : ℝ) ^ 2 * Real.sqrt p < (p : ℝ) := by
      calc 4 * (k : ℝ) ^ 2 * Real.sqrt p
          < Real.sqrt p * Real.sqrt p := by nlinarith [Real.sqrt_nonneg p]
        _ = (p : ℝ) := hsqrt_sq
    have hslack : 0 ≤ (2 * (k : ℝ) ^ 2 + 12 * (k : ℝ) - 6) * Real.sqrt p - 3 * ((k : ℝ) - 1) := by
      nlinarith
    nlinarith
  have hdiff_le : -(2 / 3 : ℝ) * (p : ℝ) ≤
      (Δ.planeCurveLinearExpSum 0 (c : ZMod p)).re -
        ((Finset.univ.filter fun m : ZMod p ↦ MvPolynomial.eval ![m, 0] Δ = 0).card : ℝ) := by
    linarith
  have hmul : (p : ℝ) * (-(2 / 3 : ℝ) * (p : ℝ)) ≤
      (p : ℝ) * ((Δ.planeCurveLinearExpSum 0 (c : ZMod p)).re -
        ((Finset.univ.filter fun m : ZMod p ↦ MvPolynomial.eval ![m, 0] Δ = 0).card : ℝ)) :=
    mul_le_mul_of_nonneg_left hdiff_le hp_pos.le
  linarith

/-! ### Quadratic modulus evaluation and complete sum lower bound -/

/-- For a quadratic polynomial $\varphi \in \mathbb{Z}[X]$ ($\deg \varphi = 2$), an odd modulus
$q \in \mathbb{N}$, $c \in \mathbb{Z}$ with $\gcd(|c \cdot \mathrm{lc}(\varphi)|, q) = 1$, and any
$a \in \mathbb{Z}$, $\|S(q; a, c)\| = \sqrt{q}$. -/
theorem norm_completeLinearPolySum_deg_two_of_odd {φ : ℤ[X]} (hφ : φ.natDegree = 2) {q : ℕ}
    (hq : Odd q) {c : ℤ} (hc : Nat.Coprime (c * φ.leadingCoeff).natAbs q) (a : ℤ) :
    ‖completeLinearPolySum φ q a c‖ = Real.sqrt q := by
  rw [Polynomial.leadingCoeff, hφ] at hc
  rw [norm_completeLinearPolySum_deg_two_eq hφ, GaussSum.norm_linQuadGaussSum_of_odd _ hq hc]

/-- **Complete Exponential Sum Lower Bound**: if $\varphi \in \mathbb{Z}[X]$ has degree
$k \ge 2$, $p > (2k)^4$ is prime with $p \nmid \mathrm{lc}(\varphi)$, and $c \in \mathbb{Z}$
satisfies $p \nmid c$, then there exists $a \in \mathbb{Z}$ with $p \nmid (a + c)$ and
$\|S(p; a, a + c)\| \ge \frac{1}{3} \sqrt{p}$. -/
theorem exists_norm_completeLinearPolySum_ge (φ : ℤ[X]) (hφ : 2 ≤ φ.natDegree) {p : ℕ}
    (hp : p.Prime) (hp_gt : (2 * φ.natDegree) ^ 4 < p) (hlc : ¬ (p : ℤ) ∣ φ.leadingCoeff)
    {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) :
    ∃ a : ℤ, ¬ (p : ℤ) ∣ (a + c) ∧
      (1 / 3 : ℝ) * Real.sqrt p ≤ ‖completeLinearPolySum φ p a (a + c)‖ := by
  have hmom := sum_norm_sq_completeLinearPolySum_ge φ hφ hp hp_gt hlc hc
  by_contra! hall
  have hsq_lt : ∀ a ∈ Finset.Icc 1 (p - 1),
      ‖completeLinearPolySum φ p ((a : ℤ) - c) (a : ℤ)‖ ^ 2 < (1 / 9 : ℝ) * (p : ℝ) := by
    intro a ha
    rw [Finset.mem_Icc] at ha
    have hndvd : ¬ (p : ℤ) ∣ (((a : ℤ) - c) + c) := by
      rw [sub_add_cancel]
      intro hdvd
      have hnat : p ∣ a := Int.natCast_dvd_natCast.mp hdvd
      have := Nat.le_of_dvd ha.1 hnat
      omega
    have hlt := hall ((a : ℤ) - c) hndvd
    rw [sub_add_cancel] at hlt
    have hrhs : ((1 / 3 : ℝ) * Real.sqrt p) ^ 2 = (1 / 9 : ℝ) * (p : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
      ring
    rw [← hrhs]
    exact pow_lt_pow_left₀ hlt (norm_nonneg _) (by omega)
  have hne : (Finset.Icc 1 (p - 1)).Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by have := hp.two_le; omega⟩⟩
  have hsum_lt := Finset.sum_lt_sum_of_nonempty hne hsq_lt
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum_lt
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hle : (((p - 1 : ℕ) : ℝ)) * ((1 / 9 : ℝ) * (p : ℝ)) ≤ (1 / 9 : ℝ) * (p : ℝ) ^ 2 := by
    have h1 : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr (Nat.sub_le p 1)
    nlinarith
  nlinarith

/-! ### Compiled source discrepancy witnesses -/

/-- Counterexample to the non-absolute-value inequality $S(p; a, a + c) \ge \frac{1}{3} p^{1/2}$
at $\varphi(X) = X^2$, $p = 263$, and $c = 1$: $263$ is prime, $\deg \varphi \ge 2$,
$(2 \deg \varphi)^4 < 263$, $263 \nmid \mathrm{lc}(\varphi)$, and $263 \nmid 1$, yet
$\mathrm{Im}(S(263; a, a + 1)) \ne 0$ for every $a \in \mathbb{Z}$ with $263 \nmid (a + 1)$. -/
theorem erratum_L2_nonreal :
    let φ : ℤ[X] := Polynomial.X ^ 2
    Nat.Prime 263 ∧ 2 ≤ φ.natDegree ∧ (2 * φ.natDegree) ^ 4 < 263 ∧
      ¬ (263 : ℤ) ∣ φ.leadingCoeff ∧ ¬ (263 : ℤ) ∣ (1 : ℤ) ∧
      ∀ a : ℤ, ¬ (263 : ℤ) ∣ (a + 1) →
        (completeLinearPolySum φ 263 a (a + 1)).im ≠ 0 := by
  intro φ
  have hp : Nat.Prime 263 := by norm_num
  have hdeg : φ.natDegree = 2 := Polynomial.natDegree_X_pow 2
  have hlc : φ.leadingCoeff = 1 := by simp [φ]
  refine ⟨hp, by omega, by rw [hdeg]; norm_num, ?_, by decide, ?_⟩
  · rw [hlc]
    decide
  · intro a ha
    have hp_fact : Fact (Nat.Prime 263) := ⟨hp⟩
    have hcop : Nat.Coprime (a + 1).natAbs 263 := by
      refine (hp.coprime_iff_not_dvd.mpr ?_).symm
      intro hdvd
      exact ha (Int.natCast_dvd.mpr hdvd)
    have hodd : Odd 263 := ⟨131, rfl⟩
    have hS : completeLinearPolySum φ 263 a (a + 1) =
        GaussSum.linQuadGaussSum (a + 1) a 263 := by
      rw [completeLinearPolySum_deg_two_eq hdeg]
      have hc0 : φ.coeff 0 = 0 := by simp [φ]
      have hc1 : φ.coeff 1 = 0 := by simp [φ]
      have hc2 : φ.coeff 2 = 1 := by simp [φ]
      simp [hc0, hc1, hc2]
    rw [hS]
    obtain ⟨s, -, hs⟩ := GaussSum.exists_linQuadGaussSum_eq_stdAddChar_mul_quadGaussSum
      a hodd hcop
    rw [hs]
    have ha_zmod : ((a + 1 : ℤ) : ZMod 263) ≠ 0 := by
      rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hquad := ZMod.quadGaussSum_prime (p := 263) (by decide) ha_zmod
    have hpow : Complex.I ^ ((263 - 1) / 2 % 2) = Complex.I := by norm_num
    rw [hquad, hpow]
    set r : ZMod 263 := -(((a + 1 : ℤ) : ZMod 263) * s ^ 2)
    have hr_char : (ZMod.stdAddChar r : ℂ) =
        (Real.cos (2 * Real.pi * (r.val : ℝ) / 263) : ℂ) +
          (Real.sin (2 * Real.pi * (r.val : ℝ) / 263) : ℂ) * Complex.I := by
      have hcoe : r = ((r.val : ℤ) : ZMod 263) := by simp
      conv_lhs => rw [hcoe, ZMod.stdAddChar_coe]
      rw [show (2 : ℂ) * Real.pi * Complex.I * (r.val : ℤ) / (263 : ℕ) =
          ((2 * Real.pi * (r.val : ℝ) / 263 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I]
    rw [hr_char]
    have him : (((Real.cos (2 * Real.pi * (r.val : ℝ) / 263) : ℂ) +
          (Real.sin (2 * Real.pi * (r.val : ℝ) / 263) : ℂ) * Complex.I) *
          ((legendreSym 263 (a + 1) : ℂ) * Complex.I * (Real.sqrt (263 : ℕ) : ℂ))).im =
        Real.cos (2 * Real.pi * (r.val : ℝ) / 263) *
          (legendreSym 263 (a + 1) : ℝ) * Real.sqrt (263 : ℕ) := by
      simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
        Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_mul, mul_one, zero_add, sub_zero]
      ring
    rw [him]
    have hleg_ne : (legendreSym 263 (a + 1) : ℝ) ≠ 0 := by
      exact_mod_cast mt (legendreSym.eq_zero_iff 263 (a + 1)).mp ha_zmod
    have hsqrt_ne : Real.sqrt (263 : ℕ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    refine mul_ne_zero (mul_ne_zero ?_ hleg_ne) hsqrt_ne
    intro hcos0
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos0
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have hreal : 4 * (r.val : ℝ) = 263 * (2 * (k : ℝ) + 1) := by
      have h1 := congrArg (fun x ↦ x * (2 * 263 / Real.pi)) hk
      field_simp [hpi.ne'] at h1 ⊢
      linarith
    have hint : 4 * (r.val : ℤ) = 263 * (2 * k + 1) := by exact_mod_cast hreal
    omega

private lemma eval_diffQuotPoly_X_sq (m h : ℤ) :
    MvPolynomial.eval ![m, h] (diffQuotPoly (Polynomial.X ^ 2)) = 2 * m + h + 1 := by
  simp [diffQuotPoly_def, Finset.sum_range_succ]
  ring

private lemma card_filter_two_mul_add_eq_zero_mod_263 (h : ℕ) :
    ((Finset.Icc (1 : ℕ) 263).filter
      (fun m : ℕ ↦ 2 * (m : ℤ) + (h : ℤ) + 1 ≡ 0 [ZMOD 263])).card = 1 := by
  let t : ZMod 263 := 132 * (-((h : ZMod 263) + 1))
  let m₀ : ℕ := if t.val = 0 then 263 else t.val
  have hm₀_mem : m₀ ∈ Finset.Icc (1 : ℕ) 263 := by
    dsimp [m₀]
    split_ifs with h0
    · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    · have hpos : 1 ≤ t.val := Nat.pos_of_ne_zero h0
      exact Finset.mem_Icc.mpr ⟨hpos, (ZMod.val_lt t).le⟩
  have hm₀_zmod : (m₀ : ZMod 263) = t := by
    dsimp [m₀]
    split_ifs with h0
    · have ht0 : t = 0 := (ZMod.val_eq_zero t).mp h0
      rw [ZMod.natCast_self]
      exact ht0.symm
    · simp
  have hiff : ∀ m ∈ Finset.Icc (1 : ℕ) 263,
      2 * (m : ℤ) + (h : ℤ) + 1 ≡ 0 [ZMOD 263] ↔ m = m₀ := fun m hm ↦ by
    rw [Finset.mem_Icc] at hm
    rw [show (263 : ℤ) = ((263 : ℕ) : ℤ) from rfl,
      ← ZMod.intCast_eq_intCast_iff _ _ 263, Int.cast_zero]
    push_cast
    constructor
    · intro heq
      have hmul : (m : ZMod 263) = t := by
        have hinv : (132 : ZMod 263) * 2 = 1 := by decide
        calc (m : ZMod 263)
            = (132 * 2) * (m : ZMod 263) := by rw [hinv, one_mul]
          _ = 132 * (2 * (m : ZMod 263)) := by ring
          _ = 132 * (-((h : ZMod 263) + 1)) := by
            rw [show 2 * (m : ZMod 263) = -((h : ZMod 263) + 1) by linear_combination heq]
      have hz : (m : ZMod 263) = (m₀ : ZMod 263) := hmul.trans hm₀_zmod.symm
      rcases eq_or_lt_of_le hm.2 with rfl | hm_lt <;>
        rcases eq_or_lt_of_le (Finset.mem_Icc.mp hm₀_mem).2 with hm₀_eq | hm₀_lt
      · exact hm₀_eq.symm
      · have hval := congrArg ZMod.val hz
        rw [ZMod.natCast_self, ZMod.val_zero, ZMod.val_natCast_of_lt hm₀_lt] at hval
        have := (Finset.mem_Icc.mp hm₀_mem).1; omega
      · have hval := congrArg ZMod.val hz
        rw [hm₀_eq, ZMod.natCast_self, ZMod.val_zero, ZMod.val_natCast_of_lt hm_lt] at hval
        omega
      · have hval := congrArg ZMod.val hz
        rwa [ZMod.val_natCast_of_lt hm_lt, ZMod.val_natCast_of_lt hm₀_lt] at hval
    · rintro rfl
      rw [hm₀_zmod]
      dsimp [t]
      have hinv : (2 : ZMod 263) * 132 = 1 := by decide
      calc 2 * (132 * (-((h : ZMod 263) + 1))) + (h : ZMod 263) + 1
          = (2 * 132) * (-((h : ZMod 263) + 1)) + ((h : ZMod 263) + 1) := by ring
        _ = 0 := by rw [hinv]; ring
  have hfilt : (Finset.Icc (1 : ℕ) 263).filter
      (fun m : ℕ ↦ 2 * (m : ℤ) + (h : ℤ) + 1 ≡ 0 [ZMOD 263]) = ({m₀} : Finset ℕ) := by
    ext m
    rw [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hm, hmod⟩ ↦ (hiff m hm).mp hmod,
      fun hm ↦ hm ▸ ⟨hm₀_mem, (hiff m₀ hm₀_mem).mpr rfl⟩⟩
  rw [hfilt, Finset.card_singleton]

/-- Counterexample to the unnormalized phase $e(ch)$ in the second-moment expansion at
$\varphi(X) = X^2$, $p = 263$, and $c = 1$:
$\sum_{a=1}^{262} \|S(263; a - 1, a)\|^2 = 262 \cdot 263$, whereas evaluating the curve sum with
$e(ch) = 1$ gives $263^2 + 263 \cdot 262$, so the two sides are unequal. -/
theorem erratum_L2_proof_pre_Bom_e_ch :
    (∑ a ∈ Finset.Icc (1 : ℕ) (263 - 1),
      ‖completeLinearPolySum (Polynomial.X ^ 2) 263 ((a : ℤ) - 1) (a : ℤ)‖ ^ 2 : ℝ) =
        262 * 263 ∧
      ((263 : ℂ) ^ 2 + (263 : ℂ) * ∑ m ∈ Finset.Icc (1 : ℕ) 263,
        ∑ h ∈ (Finset.Icc (1 : ℕ) (263 - 1)).filter (fun h : ℕ ↦
          MvPolynomial.eval ![(m : ℤ), (h : ℤ)]
            (diffQuotPoly (Polynomial.X ^ 2)) ≡ 0 [ZMOD 263]),
          stdExp (((1 : ℤ) * (h : ℤ) : ℤ) : ℝ)) =
        (263 : ℂ) ^ 2 + 263 * 262 ∧
      ((∑ a ∈ Finset.Icc (1 : ℕ) (263 - 1),
          ‖completeLinearPolySum (Polynomial.X ^ 2) 263 ((a : ℤ) - 1) (a : ℤ)‖ ^ 2 : ℝ) : ℂ) ≠
        (263 : ℂ) ^ 2 + (263 : ℂ) * ∑ m ∈ Finset.Icc (1 : ℕ) 263,
          ∑ h ∈ (Finset.Icc (1 : ℕ) (263 - 1)).filter (fun h : ℕ ↦
            MvPolynomial.eval ![(m : ℤ), (h : ℤ)]
              (diffQuotPoly (Polynomial.X ^ 2)) ≡ 0 [ZMOD 263]),
            stdExp (((1 : ℤ) * (h : ℤ) : ℤ) : ℝ) := by
  have hp : Nat.Prime 263 := by norm_num
  have hdeg : (Polynomial.X ^ 2 : ℤ[X]).natDegree = 2 := Polynomial.natDegree_X_pow 2
  have hlc : (Polynomial.X ^ 2 : ℤ[X]).leadingCoeff = 1 := by simp
  have hlhs :
      (∑ a ∈ Finset.Icc (1 : ℕ) (263 - 1),
        ‖completeLinearPolySum (Polynomial.X ^ 2) 263 ((a : ℤ) - 1) (a : ℤ)‖ ^ 2 : ℝ) =
        262 * 263 := by
    have hterm : ∀ a ∈ Finset.Icc (1 : ℕ) (263 - 1),
        ‖completeLinearPolySum (Polynomial.X ^ 2) 263 ((a : ℤ) - 1) (a : ℤ)‖ ^ 2 = 263 := by
      intro a ha
      rw [Finset.mem_Icc] at ha
      have hcop : Nat.Coprime (((a : ℤ) * (Polynomial.X ^ 2 : ℤ[X]).leadingCoeff).natAbs) 263 := by
        rw [hlc, mul_one, Int.natAbs_natCast]
        exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha.1 (by omega))).symm
      rw [norm_completeLinearPolySum_deg_two_of_odd hdeg (by decide : Odd 263) hcop]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc]
    norm_num
  have hrhs_sum :
      (∑ m ∈ Finset.Icc (1 : ℕ) 263,
        ∑ h ∈ (Finset.Icc (1 : ℕ) (263 - 1)).filter (fun h : ℕ ↦
          MvPolynomial.eval ![(m : ℤ), (h : ℤ)]
            (diffQuotPoly (Polynomial.X ^ 2)) ≡ 0 [ZMOD 263]),
          stdExp (((1 : ℤ) * (h : ℤ) : ℤ) : ℝ)) = 262 := by
    have h1 : ∀ m ∈ Finset.Icc (1 : ℕ) 263,
        ∑ h ∈ (Finset.Icc (1 : ℕ) (263 - 1)).filter (fun h : ℕ ↦
          MvPolynomial.eval ![(m : ℤ), (h : ℤ)]
            (diffQuotPoly (Polynomial.X ^ 2)) ≡ 0 [ZMOD 263]),
          stdExp (((1 : ℤ) * (h : ℤ) : ℤ) : ℝ) =
          ∑ h ∈ Finset.Icc (1 : ℕ) (263 - 1),
            if 2 * (m : ℤ) + (h : ℤ) + 1 ≡ 0 [ZMOD 263] then (1 : ℂ) else 0 := fun m _ ↦ by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [eval_diffQuotPoly_X_sq, stdExp_intCast]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have hinner : ∀ h ∈ Finset.Icc (1 : ℕ) (263 - 1),
        (∑ m ∈ Finset.Icc (1 : ℕ) 263,
          if 2 * (m : ℤ) + (h : ℤ) + 1 ≡ 0 [ZMOD 263] then (1 : ℂ) else 0) = 1 := fun h _ ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
        card_filter_two_mul_add_eq_zero_mod_263 h, Nat.cast_one]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Nat.card_Icc]
    norm_num
  have hrhs :
      ((263 : ℂ) ^ 2 + (263 : ℂ) * ∑ m ∈ Finset.Icc (1 : ℕ) 263,
        ∑ h ∈ (Finset.Icc (1 : ℕ) (263 - 1)).filter (fun h : ℕ ↦
          MvPolynomial.eval ![(m : ℤ), (h : ℤ)]
            (diffQuotPoly (Polynomial.X ^ 2)) ≡ 0 [ZMOD 263]),
          stdExp (((1 : ℤ) * (h : ℤ) : ℤ) : ℝ)) =
        (263 : ℂ) ^ 2 + 263 * 262 := by
    rw [hrhs_sum]
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

/-- Counterexample to the unnormalized phase $e(ch)$ in the plane-curve exponential sum bound at
$\varphi(X) = X^2$ ($k = 2$), $p = 263$, and $c = 1$: summing $e(1 \cdot h) = 1$ over
$(m, h) \in \{1, \dots, 263\}^2$ with $\Delta(m, h) \equiv 0 \pmod{263}$ gives $263$, whereas
$((2 - 1)^2 + 2(2 - 1) - 3)\sqrt{263} + (2 - 1)^2 = 1$, violating the inequality $263 \le 1$. -/
theorem erratum_L2_proof_Bom_bd_e_ch :
    (∑ z ∈ (Finset.Icc (1 : ℕ) 263 ×ˢ Finset.Icc (1 : ℕ) 263).filter (fun z : ℕ × ℕ ↦
        MvPolynomial.eval ![(z.1 : ℤ), (z.2 : ℤ)]
          (diffQuotPoly (Polynomial.X ^ 2)) ≡ 0 [ZMOD 263]),
        stdExp (((1 : ℤ) * (z.2 : ℤ) : ℤ) : ℝ)) = (263 : ℂ) ∧
      ((((2 : ℝ) - 1) ^ 2 + 2 * ((2 : ℝ) - 1) - 3) * Real.sqrt 263 +
        ((2 : ℝ) - 1) ^ 2) = 1 ∧
      ¬ ((∑ z ∈ (Finset.Icc (1 : ℕ) 263 ×ˢ Finset.Icc (1 : ℕ) 263).filter (fun z : ℕ × ℕ ↦
          MvPolynomial.eval ![(z.1 : ℤ), (z.2 : ℤ)]
            (diffQuotPoly (Polynomial.X ^ 2)) ≡ 0 [ZMOD 263]),
          stdExp (((1 : ℤ) * (z.2 : ℤ) : ℤ) : ℝ)).re ≤
        (((2 : ℝ) - 1) ^ 2 + 2 * ((2 : ℝ) - 1) - 3) * Real.sqrt 263 +
          ((2 : ℝ) - 1) ^ 2) := by
  have hlhs :
      (∑ z ∈ (Finset.Icc (1 : ℕ) 263 ×ˢ Finset.Icc (1 : ℕ) 263).filter (fun z : ℕ × ℕ ↦
          MvPolynomial.eval ![(z.1 : ℤ), (z.2 : ℤ)]
            (diffQuotPoly (Polynomial.X ^ 2)) ≡ 0 [ZMOD 263]),
          stdExp (((1 : ℤ) * (z.2 : ℤ) : ℤ) : ℝ)) = (263 : ℂ) := by
    rw [Finset.sum_filter, Finset.sum_product_right]
    have hterm : ∀ h ∈ Finset.Icc (1 : ℕ) 263,
        (∑ m ∈ Finset.Icc (1 : ℕ) 263,
          if MvPolynomial.eval ![(m : ℤ), (h : ℤ)]
              (diffQuotPoly (Polynomial.X ^ 2)) ≡ 0 [ZMOD 263] then
            stdExp (((1 : ℤ) * (h : ℤ) : ℤ) : ℝ)
          else 0) = 1 := fun h _ ↦ by
      have h1 : ∀ m ∈ Finset.Icc (1 : ℕ) 263,
          (if MvPolynomial.eval ![(m : ℤ), (h : ℤ)]
              (diffQuotPoly (Polynomial.X ^ 2)) ≡ 0 [ZMOD 263] then
            stdExp (((1 : ℤ) * (h : ℤ) : ℤ) : ℝ)
          else 0) =
            if 2 * (m : ℤ) + (h : ℤ) + 1 ≡ 0 [ZMOD 263] then (1 : ℂ) else 0 := fun m _ ↦ by
        rw [eval_diffQuotPoly_X_sq, stdExp_intCast]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
        card_filter_two_mul_add_eq_zero_mod_263 h, Nat.cast_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc]
    norm_num
  have hrhs :
      ((((2 : ℝ) - 1) ^ 2 + 2 * ((2 : ℝ) - 1) - 3) * Real.sqrt 263 +
        ((2 : ℝ) - 1) ^ 2) = 1 := by
    ring
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

end Papers.«arxiv_2012_08877»
