module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Tian, Gaofeng Pan, Mustafa A. Kishk,
   and Mohamed-Slim Alouini, "Stochastic Analysis of Cooperative Satellite-UAV Communications",
   arXiv:2010.12875 (v2), https://arxiv.org/abs/2010.12875. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/


public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2010_12875.Defs

import PaperLib.Analysis.Calculus.FaaDiBruno
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Higher-Order Interference Derivatives, RF Coverage, and E2E Outage

Formalizes the Faà di Bruno and Leibniz derivative expansions of the aggregate interference
Laplace-transform exponent $\mathcal{A}(s, d_{kj})$, the Chebyshev–Gauss quadrature coverage
probabilities in the interference-dominated and interference-and-noise regimes, and the
decode-and-forward end-to-end outage probability from Sections IV-B, IV-C, V, and Appendix IV
of `arXiv:2010.12875v2` under standard Lean axioms.

## Main declarations

* `iteratedDeriv_exp_comp_eq_bellFactor`, `rfInterfInnerArg_iteratedDeriv`,
  `rfInterfDelta_iteratedDeriv`, `rfInterfF_iteratedDeriv`, `rfInterfExponent_iteratedDeriv`:
  Faà di Bruno and Leibniz derivative expansions for $\exp(\mathcal{A}(s, d_{kj}))$ and
  $\mathcal{A}^{(n)}(s, d_{kj})$ (Lemmas 6–7, Eqs. (35)–(38), Appendix IV, Eqs. (64)–(68)).
* `rfInterfDomCovProb_eq_chebyshev`, `rfInterfNoise_moment_binomial`,
  `rfInterfNoiseCovProb_eq_chebyshev`, `e2eOutageProb_eq_one_sub_mul`: Chebyshev–Gauss
  quadrature coverage probabilities in the interference-dominated and interference-and-noise
  regimes and decode-and-forward end-to-end outage probability (Theorems 4–5, Corollary 3,
  Eqs. (39)–(41), (44)–(48)).

## Source correspondence

* `single.tex` (`arXiv:2010.12875v2`):
  - Section IV-B (`\label{lemmai2}`, `\label{lemmaans}`, `\label{cprf3}`, Eqs. (35)–(41)):
    `iteratedDeriv_exp_comp_eq_bellFactor`, `rfInterfInnerArg_iteratedDeriv`,
    `rfInterfDelta_iteratedDeriv`, `rfInterfF_iteratedDeriv`,
    `rfInterfExponent_iteratedDeriv`, `rfInterfDomCovProb_eq_chebyshev`.
  - Section IV-C (`\label{cprf4}`, `\label{newI3}`, Eqs. (44)–(45)):
    `rfInterfNoise_moment_binomial`, `rfInterfNoiseCovProb_eq_chebyshev`.
  - Section V (`\label{op}`, Eqs. (46)–(48)): `e2eOutageProb_eq_one_sub_mul`,
    `e2e_min_snr_outage_prob_eq`.
  - Appendix IV (`\label{Asnf1f2}`, `\label{f2}`, `\label{f1nl}`, `\label{deltal}`, `\label{fl}`,
    Eqs. (64)–(68)): `rfInterfInnerArg_iteratedDeriv`, `rfInterfDelta_iteratedDeriv`,
    `rfInterfF_iteratedDeriv`, `rfInterfExponent_iteratedDeriv`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Nat Real Topology

namespace Papers.arxiv_2010_12875

private lemma expPartialBellPoly_eq (n k : ℕ) (x : ℕ → ℝ) :
    expPartialBellPoly n k x =
      ((n.factorial : ℝ) / (k.factorial : ℝ)) * ordBellPoly n k (fun j ↦ x j / (j.factorial : ℝ)) :=
  expPartialBellPoly_eq_ordBellPoly n k x

private lemma rfInterfInnerArgDeriv_eq (m : ℕ) (Ω s α_r b : ℝ) (q : ℕ) :
    rfInterfInnerArgDeriv m Ω s α_r b q =
      (-1 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * ((m : ℝ) * b ^ (α_r / 2) / Ω) *
        s ^ (-(1 + (q : ℤ))) :=
  rfInterfInnerArgDeriv_def m Ω s α_r b q

private lemma rfInterfDeltaDeriv_eq (m : ℕ) (Ω s α_r a b : ℝ) (l : ℕ) :
    rfInterfDeltaDeriv m Ω s α_r a b l =
      ∑ q ∈ Finset.Icc 1 l,
        (((m : ℝ) + a) * (ascPochhammer ℝ q).eval (m : ℝ) / ((m : ℝ) + a + (q : ℝ))) *
          Real.ordinaryHypergeometricPfaff ((m : ℝ) + (q : ℝ)) ((m : ℝ) + a + (q : ℝ))
            ((m : ℝ) + a + (q : ℝ) + 1) (-(m : ℝ) * b ^ (α_r / 2) / (Ω * s)) *
          expPartialBellPoly l q (rfInterfInnerArgDeriv m Ω s α_r b) :=
  rfInterfDeltaDeriv_def m Ω s α_r a b l

private lemma rfInterfF_eq (m : ℕ) (Ω s α_r a b c : ℝ) :
    rfInterfF m Ω s α_r a b c =
      (2 / (((m : ℝ) + a) * α_r)) *
        (Real.ordinaryHypergeometricPfaff (m : ℝ) ((m : ℝ) + a) ((m : ℝ) + a + 1)
            (-(m : ℝ) / (Ω * s) * b ^ (α_r / 2)) * b ^ (((m : ℝ) + a) * α_r / 2) -
         Real.ordinaryHypergeometricPfaff (m : ℝ) ((m : ℝ) + a) ((m : ℝ) + a + 1)
            (-(m : ℝ) / (Ω * s) * c ^ (α_r / 2)) * c ^ (((m : ℝ) + a) * α_r / 2)) :=
  rfInterfF_def m Ω s α_r a b c

private lemma rfInterfFDeriv_eq (m : ℕ) (Ω s α_r a b c : ℝ) (l : ℕ) :
    rfInterfFDeriv m Ω s α_r a b c l =
      if l = 0 then rfInterfF m Ω s α_r a b c
      else (2 / (((m : ℝ) + a) * α_r)) *
        (b ^ (((m : ℝ) + a) * α_r / 2) * rfInterfDeltaDeriv m Ω s α_r a b l -
         c ^ (((m : ℝ) + a) * α_r / 2) * rfInterfDeltaDeriv m Ω s α_r a c l) :=
  rfInterfFDeriv_def m Ω s α_r a b c l

private lemma rfInterfI3_eq (m : ℕ) (Ω s α_r D_min D_max d_kj : ℝ) :
    rfInterfI3 m Ω s α_r D_min D_max d_kj =
      let dMin := (D_min - d_kj) ^ 2
      let dG1 := (D_min + d_kj) ^ 2
      let dG2 := (D_max - d_kj) ^ 2
      let dMax := (D_max + d_kj) ^ 2
      let V1 := rfShellVolume D_min D_max
      ((m : ℝ) / (Ω * s)) ^ m * (Real.pi / (2 * d_kj * V1)) *
        (rfInterfF m Ω s α_r (4 / α_r) dG1 dMin +
         2 * d_kj * rfInterfF m Ω s α_r (3 / α_r) dG1 dMin +
         (d_kj ^ 2 - D_min ^ 2) * rfInterfF m Ω s α_r (2 / α_r) dG1 dMin +
         4 * d_kj * rfInterfF m Ω s α_r (3 / α_r) dG2 dG1 -
         rfInterfF m Ω s α_r (4 / α_r) dMax dG2 +
         2 * d_kj * rfInterfF m Ω s α_r (3 / α_r) dMax dG2 +
         (D_max ^ 2 - d_kj ^ 2) * rfInterfF m Ω s α_r (2 / α_r) dMax dG2) :=
  rfInterfI3_def m Ω s α_r D_min D_max d_kj

private lemma rfInterfExponent_eq (lam_CH : ℝ) (m : ℕ) (Ω s α_r D_min D_max d_kj : ℝ) :
    rfInterfExponent lam_CH m Ω s α_r D_min D_max d_kj =
      lam_CH * rfShellVolume D_min D_max * (rfInterfI3 m Ω s α_r D_min D_max d_kj - 1) :=
  rfInterfExponent_def lam_CH m Ω s α_r D_min D_max d_kj

private lemma rfInterfExponentDeriv_eq (lam_CH : ℝ) (m : ℕ) (Ω s α_r D_min D_max d_kj : ℝ) (n : ℕ) :
    rfInterfExponentDeriv lam_CH m Ω s α_r D_min D_max d_kj n =
      let dMin := (D_min - d_kj) ^ 2
      let dG1 := (D_min + d_kj) ^ 2
      let dG2 := (D_max - d_kj) ^ 2
      let dMax := (D_max + d_kj) ^ 2
      (Real.pi * lam_CH / (2 * d_kj)) * ((m : ℝ) / Ω) ^ m *
        ∑ l ∈ Finset.range (n + 1),
          (n.choose l : ℝ) * (-1 : ℝ) ^ (n - l) * (ascPochhammer ℝ (n - l)).eval (m : ℝ) *
            s ^ (-(m : ℤ) - (n : ℤ) + (l : ℤ)) *
            (rfInterfFDeriv m Ω s α_r (4 / α_r) dG1 dMin l +
             2 * d_kj * rfInterfFDeriv m Ω s α_r (3 / α_r) dG1 dMin l +
             (d_kj ^ 2 - D_min ^ 2) * rfInterfFDeriv m Ω s α_r (2 / α_r) dG1 dMin l +
             4 * d_kj * rfInterfFDeriv m Ω s α_r (3 / α_r) dG2 dG1 l -
             rfInterfFDeriv m Ω s α_r (4 / α_r) dMax dG2 l +
             2 * d_kj * rfInterfFDeriv m Ω s α_r (3 / α_r) dMax dG2 l +
             (D_max ^ 2 - d_kj ^ 2) * rfInterfFDeriv m Ω s α_r (2 / α_r) dMax dG2 l) :=
  rfInterfExponentDeriv_def lam_CH m Ω s α_r D_min D_max d_kj n

private lemma chebyshevHalfWidth_eq (a b : ℝ) : chebyshevHalfWidth a b = (b - a) / 2 :=
  chebyshevHalfWidth_def a b

private lemma chebyshevMidpoint_eq (a b : ℝ) : chebyshevMidpoint a b = (b + a) / 2 :=
  chebyshevMidpoint_def a b

private lemma rfInterfDomCovProb_eq (M_r : ℕ) (lam_CH : ℝ) (m : ℕ) (Ω α_r D D_min D_max γ_th : ℝ) :
    rfInterfDomCovProb M_r lam_CH m Ω α_r D D_min D_max γ_th =
      (3 * Real.pi / (2 * D ^ 2 * (M_r : ℝ))) *
        ∑ p ∈ Finset.range M_r,
          let tp := chebyshevNode M_r p
          let bp := (D / 2) * (tp + 1)
          let sp := (m : ℝ) * γ_th * bp ^ α_r / Ω
          Real.sqrt (1 - tp ^ 2) *
            ∑ i ∈ Finset.range m,
              let mi := m - i - 1
              (-(m : ℝ) * γ_th / Ω) ^ mi * (bp ^ (α_r * (mi : ℝ) + 2) / (mi.factorial : ℝ)) *
                Real.exp (rfInterfExponent lam_CH m Ω sp α_r D_min D_max bp) *
                rfBellFactor lam_CH m Ω sp α_r D_min D_max bp mi :=
  rfInterfDomCovProb_def M_r lam_CH m Ω α_r D D_min D_max γ_th

private lemma rfInterfNoiseCovProb_eq (M_r : ℕ) (lam_CH : ℝ) (m : ℕ)
    (Ω P_R ρ N_R α_r D D_min D_max γ_th : ℝ) :
    rfInterfNoiseCovProb M_r lam_CH m Ω P_R ρ N_R α_r D D_min D_max γ_th =
      (3 * Real.pi / (2 * D ^ 2 * (M_r : ℝ))) *
        ∑ p ∈ Finset.range M_r,
          let tp := chebyshevNode M_r p
          let bp := (D / 2) * (tp + 1)
          let sp := (m : ℝ) * γ_th * bp ^ α_r / Ω
          Real.sqrt (1 - tp ^ 2) *
            ∑ i ∈ Finset.range m,
              let mi := m - i - 1
              ((m : ℝ) * γ_th / Ω) ^ mi * (bp ^ (α_r * (mi : ℝ) + 2) / (mi.factorial : ℝ)) *
                Real.exp (-(m : ℝ) * γ_th * bp ^ α_r * ρ * N_R / (Ω * P_R) +
                  rfInterfExponent lam_CH m Ω sp α_r D_min D_max bp) *
                ∑ u ∈ Finset.range (mi + 1),
                  (mi.choose u : ℝ) * (ρ * N_R / P_R) ^ (mi - u) * (-1 : ℝ) ^ u *
                    rfBellFactor lam_CH m Ω sp α_r D_min D_max bp u :=
  rfInterfNoiseCovProb_def M_r lam_CH m Ω P_R ρ N_R α_r D D_min D_max γ_th

private lemma ascPochhammer_eval_one (n : ℕ) :
    (ascPochhammer ℝ n).eval 1 = (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
/-! ### 3. Faà di Bruno and Leibniz Derivatives of the Interference Exponent (Lemmas 6–7) -/

private lemma iteratedDeriv_zpow_neg (m : ℕ) {s : ℝ} (hs : s ≠ 0) (k : ℕ) :
    iteratedDeriv k (fun u : ℝ ↦ u ^ (-(m : ℤ))) s =
      (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (m : ℝ) * s ^ (-(m : ℤ) - (k : ℤ)) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    have hnhd : iteratedDeriv k (fun u : ℝ ↦ u ^ (-(m : ℤ))) =ᶠ[𝓝 s]
        fun u : ℝ ↦ (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (m : ℝ) * u ^ (-(m : ℤ) - (k : ℤ)) := by
      filter_upwards [isOpen_ne.mem_nhds hs] with u hu; exact ih hu
    have hd : HasDerivAt
        (fun u : ℝ ↦ (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (m : ℝ) * u ^ (-(m : ℤ) - (k : ℤ)))
        ((-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (m : ℝ) *
          (((-(m : ℤ) - (k : ℤ) : ℤ) : ℝ) * s ^ (-(m : ℤ) - (k : ℤ) - 1))) s :=
      (hasDerivAt_zpow (-(m : ℤ) - (k : ℤ)) s (Or.inl hs)).const_mul _
    rw [iteratedDeriv_succ, hnhd.deriv_eq, hd.deriv, ascPochhammer_succ_eval, pow_succ,
      show -(m : ℤ) - (k : ℤ) - 1 = -(m : ℤ) - ((k + 1 : ℕ) : ℤ) by push_cast; ring]
    push_cast; ring

/-- $q$-th derivative of the inner hypergeometric argument $f_3(s, b) = -\frac{m b^{\alpha_r / 2}}
{\Omega s}$ with respect to $s > 0$ (Lemma 7, `single.tex:592`, and Appendix IV,
`single.tex:1282`). -/
theorem rfInterfInnerArg_iteratedDeriv (m : ℕ) {Ω s α_r b : ℝ} (hs : 0 < s) (q : ℕ) :
    iteratedDeriv q (fun u ↦ -(m : ℝ) * b ^ (α_r / 2) / Ω * u⁻¹) s =
      rfInterfInnerArgDeriv m Ω s α_r b q := by
  have hfun : (fun u : ℝ ↦ -(m : ℝ) * b ^ (α_r / 2) / Ω * u⁻¹) =
      fun u : ℝ ↦ (-(m : ℝ) * b ^ (α_r / 2) / Ω) * u ^ (-(1 : ℕ) : ℤ) := by ext u; simp
  rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_zpow_neg 1 hs.ne' q,
    Nat.cast_one, ascPochhammer_eval_one, rfInterfInnerArgDeriv_eq,
    show (-(1 : ℕ) : ℤ) - (q : ℤ) = -(1 + (q : ℤ)) by push_cast; ring, pow_succ]; ring

private lemma iteratedDeriv_ordinaryHypergeometricPfaff (u v w : ℝ)
    (hw : ∀ n : ℕ, w + n ≠ 0) {z : ℝ} (hz : z < 1 / 2) (q : ℕ) :
    iteratedDeriv q (Real.ordinaryHypergeometricPfaff u v w) z =
      (ascPochhammer ℝ q).eval u * (ascPochhammer ℝ q).eval v / (ascPochhammer ℝ q).eval w *
        Real.ordinaryHypergeometricPfaff (u + q) (v + q) (w + q) z := by
  induction q generalizing u v w z with
  | zero => simp
  | succ q ih =>
    have hnhd : iteratedDeriv q (Real.ordinaryHypergeometricPfaff u v w) =ᶠ[𝓝 z]
        fun t ↦ (ascPochhammer ℝ q).eval u * (ascPochhammer ℝ q).eval v /
          (ascPochhammer ℝ q).eval w *
          Real.ordinaryHypergeometricPfaff (u + q) (v + q) (w + q) t := by
      filter_upwards [isOpen_Iio.mem_nhds hz] with t ht; exact ih u v w hw ht
    have hwc : ∀ n : ℕ, (w + (q : ℝ)) + n ≠ 0 := fun n ↦ by
      have h := hw (q + n); push_cast at h; convert h using 1; ring
    have hd := (Real.hasDerivAt_ordinaryHypergeometricPfaff (u + q) (v + q) hwc hz).const_mul
      ((ascPochhammer ℝ q).eval u * (ascPochhammer ℝ q).eval v / (ascPochhammer ℝ q).eval w)
    have hwq : Polynomial.eval w (ascPochhammer ℝ q) ≠ 0 := by
      clear ih hnhd hwc hd z hz
      induction q with
      | zero => simp
      | succ q ihq =>
        rw [ascPochhammer_succ_eval]
        exact mul_ne_zero ihq (by simpa using hw q)
    have hwq1 : w + (q : ℝ) ≠ 0 := by simpa using hwc 0
    rw [iteratedDeriv_succ, hnhd.deriv_eq, hd.deriv,
      ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
      show u + ((q + 1 : ℕ) : ℝ) = u + (q : ℝ) + 1 by push_cast; ring,
      show v + ((q + 1 : ℕ) : ℝ) = v + (q : ℝ) + 1 by push_cast; ring,
      show w + ((q + 1 : ℕ) : ℝ) = w + (q : ℝ) + 1 by push_cast; ring]
    field_simp [hwq, hwq1]

private lemma ascPochhammer_ratio_succ {r : ℝ} (hr : 0 < r) (q : ℕ) :
    (ascPochhammer ℝ q).eval r / (ascPochhammer ℝ q).eval (r + 1) = r / (r + q) := by
  induction q with
  | zero => simp [hr.ne']
  | succ q ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, mul_div_mul_comm, ih,
      Nat.cast_add, Nat.cast_one, show r + ((q : ℝ) + 1) = r + 1 + (q : ℝ) by ring]
    field_simp [show r + (q : ℝ) ≠ 0 by positivity, show r + 1 + (q : ℝ) ≠ 0 by positivity]

private lemma contDiffOn_localize {n : ℕ} {g : ℝ → ℝ} {s : Set ℝ} {x : ℝ}
    (hg : ContDiffOn ℝ n g s) (hs : IsOpen s) (hx : x ∈ s) :
    ∃ g' : ℝ → ℝ, ContDiff ℝ n g' ∧ g =ᶠ[𝓝 x] g' := by
  obtain ⟨ψ, hψ, -, hψone, -, hψs⟩ :=
    isCompact_singleton.exists_contDiff_cutoff_eventuallyEq_one hs (singleton_subset_iff.mpr hx)
  refine ⟨fun y ↦ ψ y • g y,
    hg.contDiff_smul_of_tsupport_subset hs
      (hψ.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn hψs, ?_⟩
  filter_upwards [hψone x rfl] with y hy; simp [hy]

private lemma iteratedDeriv_polynomial_zero (P : Polynomial ℝ) (k : ℕ) :
    iteratedDeriv k (fun t ↦ P.eval t) 0 = (k.factorial : ℝ) * P.coeff k := by
  induction k generalizing P with
  | zero => simp [Polynomial.coeff_zero_eq_eval_zero]
  | succ k ih =>
    have hderiv : deriv (fun t ↦ P.eval t) = fun t ↦ (Polynomial.derivative P).eval t :=
      funext fun t ↦ (P.hasDerivAt t).deriv
    rw [iteratedDeriv_succ', hderiv, ih, Polynomial.coeff_derivative, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]; ring

private lemma polynomial_contDiff (P : Polynomial ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa [Polynomial.eval_add] using hp.add hq
  | monomial n a =>
    simpa [Polynomial.eval_monomial] using contDiff_const.mul (contDiff_id.pow n)

private lemma iteratedDeriv_real_exp (k : ℕ) (x : ℝ) :
    iteratedDeriv k Real.exp x = Real.exp x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ', Real.deriv_exp, ih]

private lemma abs_le_mul_pow_of_iteratedDeriv_eq_zero {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ∀ n : ℕ, (∀ j < n, iteratedDeriv j ψ 0 = 0) →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Metric.ball (0 : ℝ) 1, |ψ t| ≤ M * |t| ^ n := by
  intro n; induction n generalizing ψ with
  | zero =>
    intro _
    obtain ⟨M, hM⟩ :=
      (isCompact_closedBall (0 : ℝ) 1).bddAbove_image hψ.continuous.norm.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun t ht ↦ ?_⟩
    rw [pow_zero, mul_one]
    exact (hM ⟨t, Metric.ball_subset_closedBall ht, rfl⟩).trans (le_max_left M 0)
  | succ n ih =>
    intro h0
    obtain ⟨M, hM0, hM⟩ := ih (contDiff_infty_iff_deriv.mp hψ).2 fun j hj ↦ by
      rw [← iteratedDeriv_succ']; exact h0 (j + 1) (Nat.succ_lt_succ hj)
    refine ⟨M, hM0, fun t ht ↦ ?_⟩
    have hψ0 : ψ 0 = 0 := by simpa using h0 0 (Nat.zero_lt_succ n)
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := ψ) (f' := deriv ψ) (s := segment ℝ 0 t) (C := M * |t| ^ n)
      (fun x _ ↦ ((contDiff_infty_iff_deriv.mp hψ).1 x).hasDerivAt.hasDerivWithinAt)
      (fun x hx ↦ ?_) (convex_segment 0 t) (left_mem_segment ℝ 0 t) (right_mem_segment ℝ 0 t)
    · simpa [hψ0, pow_succ, mul_assoc] using hmv
    · rw [segment_eq_image] at hx; obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hx
      have hxball : (1 - θ) • (0 : ℝ) + θ • t ∈ Metric.ball (0 : ℝ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht ⊢
        rw [smul_zero, zero_add, smul_eq_mul, abs_mul, abs_of_nonneg hθ0]
        nlinarith [abs_nonneg t]
      have hle_t : |(1 - θ) • (0 : ℝ) + θ • t| ≤ |t| := by
        rw [smul_zero, zero_add, smul_eq_mul, abs_mul, abs_of_nonneg hθ0]
        nlinarith [abs_nonneg t]
      exact (hM _ hxball).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hle_t n) hM0)

private lemma iteratedDeriv_eq_of_abs_sub_le_pow_succ {f g : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) {k : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hO : ∀ᶠ t in 𝓝 (0 : ℝ), |f t - g t| ≤ |t| ^ (k + 1) * B) :
    iteratedDeriv k f 0 = iteratedDeriv k g 0 := by
  let diffFn : ℝ → ℝ := fun t ↦ f t - g t
  have hdiff : ContDiff ℝ (⊤ : ℕ∞) diffFn := hf.sub hg
  suffices hzero : ∀ r ≤ k, iteratedDeriv r diffFn 0 = 0 by
    have hsub : iteratedDeriv k diffFn 0 = iteratedDeriv k f 0 - iteratedDeriv k g 0 :=
      iteratedDeriv_sub (hf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
        (hg.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    linarith [hzero k le_rfl]
  intro r hr
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_contra hne
    let c : ℝ := iteratedDeriv r diffFn 0 / (r.factorial : ℝ)
    have hc : c ≠ 0 := div_ne_zero hne (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
    let ψ : ℝ → ℝ := fun t ↦ diffFn t - c * t ^ r
    have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hdiff.sub (contDiff_const.mul (contDiff_id.pow r))
    have hψ0 : ∀ j < r + 1, iteratedDeriv j ψ 0 = 0 := by
      intro j hj
      have hpoly : (fun t : ℝ ↦ c * t ^ r) =
          fun t ↦ (Polynomial.C c * Polynomial.X ^ r).eval t := by
        ext t; simp
      have hsub : iteratedDeriv j ψ 0 =
          iteratedDeriv j diffFn 0 - iteratedDeriv j (fun t : ℝ ↦ c * t ^ r) 0 :=
        iteratedDeriv_sub (hdiff.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
          ((contDiff_const.mul (contDiff_id.pow r)).of_le
            (WithTop.coe_le_coe.mpr le_top)).contDiffAt
      rw [hsub, hpoly, iteratedDeriv_polynomial_zero, Polynomial.coeff_C_mul_X_pow]
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | heq
      · rw [ih j hlt (hlt.le.trans hr), ite_eq_right_iff.mpr (fun h ↦ (hlt.ne h).elim)]; simp
      · subst heq
        rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
        dsimp only [c]
        rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)), sub_self]
    obtain ⟨M, hM0, hM⟩ := abs_le_mul_pow_of_iteratedDeriv_eq_zero hψ (r + 1) hψ0
    obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp hO
    let t : ℝ := min (min (δ / 2) (1 / 2)) (|c| / (2 * (B + M) + 1))
    have ht0 : 0 < t := lt_min (lt_min (half_pos hδ0) (by norm_num))
      (div_pos (abs_pos.mpr hc) (by positivity))
    have ht_lt1 : t < 1 :=
      lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
    have ht_ltδ : t < δ :=
      lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ0))
    have h1 := hδ (y := t) (by simpa [dist_zero_right, abs_of_pos ht0] using ht_ltδ)
    have h2 := hM t (by simpa [Metric.mem_ball, abs_of_pos ht0] using ht_lt1)
    have htri : |c| * t ^ r ≤ |diffFn t| + |ψ t| := by
      rw [← abs_of_pos (pow_pos ht0 r), ← abs_mul,
        show c * t ^ r = diffFn t - ψ t by dsimp only [ψ]; ring]
      exact abs_sub _ _
    have hpow_le : t ^ (k + 1) ≤ t ^ (r + 1) :=
      pow_le_pow_of_le_one ht0.le ht_lt1.le (Nat.succ_le_succ hr)
    have htot : |c| * t ^ r ≤ (B + M) * t ^ (r + 1) := by
      rw [abs_of_pos ht0] at h1 h2; nlinarith [pow_nonneg ht0.le (k + 1)]
    have hdiv : |c| ≤ (B + M) * t :=
      le_of_mul_le_mul_right (htot.trans_eq (by rw [pow_succ]; ring)) (pow_pos ht0 r)
    have hcontra : |c| ≤ (B + M) * (|c| / (2 * (B + M) + 1)) :=
      hdiv.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
    have : |c| * (2 * (B + M) + 1) ≤ (B + M) * |c| := by
      rw [← mul_div_assoc] at hcontra; rwa [le_div_iff₀ (by positivity)] at hcontra
    nlinarith [abs_pos.mpr hc]

private lemma sum_Icc_expPartialBellPoly_eq_faaDiBruno (k : ℕ) (hk : 1 ≤ k) (y : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 k, expPartialBellPoly k n y =
      ∑ ℓ ∈ Analysis.faaDiBrunoPartitions k,
        (Analysis.faaDiBrunoCoeff k ℓ : ℝ) *
          ∏ x ∈ (Finset.Icc 1 k).attach,
            (y x.1) ^ (ℓ ⟨x.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp x.2).2⟩) := by
  let P : Polynomial ℝ :=
    ∑ j ∈ Finset.Icc 1 k, Polynomial.C (y j / (j.factorial : ℝ)) * Polynomial.X ^ j
  have hP0 : P.eval 0 = 0 := by
    dsimp only [P]
    rw [show Polynomial.eval 0 (∑ j ∈ Finset.Icc 1 k, Polynomial.C (y j / (j.factorial : ℝ)) *
      Polynomial.X ^ j) = ∑ j ∈ Finset.Icc 1 k, Polynomial.eval 0
      (Polynomial.C (y j / (j.factorial : ℝ)) * Polynomial.X ^ j) from
      map_sum (Polynomial.evalRingHom 0) _ _]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj0 : j ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hj).1)
    simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hj0]
  have hPj : ∀ j ∈ Finset.Icc 1 k, iteratedDeriv j (fun t ↦ P.eval t) 0 = y j := by
    intro j hj
    rw [iteratedDeriv_polynomial_zero]
    dsimp only [P]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single j
      (fun b _ hbj ↦ by rw [ite_eq_right_iff.mpr (fun h ↦ (hbj h.symm).elim), mul_zero])
      (fun h ↦ (h hj).elim)]
    simp only [↓reduceIte, mul_one]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)]
  have hfaa := Analysis.iteratedDeriv_comp_eq_faaDiBruno (n := k) Real.contDiff_exp
    ((polynomial_contDiff P).of_le (WithTop.coe_le_coe.mpr le_top)) 0
  simp only [Function.comp_def, iteratedDeriv_real_exp, hP0, Real.exp_zero, mul_one] at hfaa
  have hfaa' : iteratedDeriv k (fun t ↦ Real.exp (P.eval t)) 0 =
      ∑ ℓ ∈ Analysis.faaDiBrunoPartitions k,
        (Analysis.faaDiBrunoCoeff k ℓ : ℝ) *
          ∏ x ∈ (Finset.Icc 1 k).attach,
            (y x.1) ^ (ℓ ⟨x.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp x.2).2⟩) := by
    rw [hfaa]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by
      congr 1; exact Finset.prod_congr rfl fun x _ ↦ by rw [hPj x.1 x.2]
  let Q : Polynomial ℝ :=
    ∑ n ∈ Finset.range (k + 1), Polynomial.C ((n.factorial : ℝ)⁻¹) * P ^ n
  let C : ℝ := ∑ j ∈ Finset.Icc 1 k, |y j / (j.factorial : ℝ)|
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hC_pos : 0 < C + 1 := by linarith
  have hTaylor : iteratedDeriv k (fun t ↦ Real.exp (P.eval t)) 0 =
      iteratedDeriv k (fun t ↦ Q.eval t) 0 := by
    refine iteratedDeriv_eq_of_abs_sub_le_pow_succ (Real.contDiff_exp.comp (polynomial_contDiff P))
      (polynomial_contDiff Q) (B := (C + 1) ^ (k + 1) * 2) (by positivity) ?_
    have hP_le : ∀ t : ℝ, |t| ≤ 1 → |P.eval t| ≤ C * |t| := by
      intro t ht1
      dsimp only [P]
      rw [show Polynomial.eval t (∑ j ∈ Finset.Icc 1 k, Polynomial.C (y j / (j.factorial : ℝ)) *
        Polynomial.X ^ j) = ∑ j ∈ Finset.Icc 1 k, Polynomial.eval t
        (Polynomial.C (y j / (j.factorial : ℝ)) * Polynomial.X ^ j) from
        map_sum (Polynomial.evalRingHom t) _ _]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        C, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
      rw [abs_mul, abs_pow]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      conv_rhs => rw [← pow_one |t|]
      exact pow_le_pow_of_le_one (abs_nonneg t) ht1 (Finset.mem_Icc.mp hj).1
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos zero_lt_one hC_pos)] with t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    have ht1 : |t| ≤ 1 := by
      have : 1 / (C + 1) ≤ 1 := (div_le_one hC_pos).mpr (by linarith); linarith
    have hPt1 : |P.eval t| ≤ 1 := by
      have : C * |t| ≤ (C + 1) * (1 / (C + 1)) := by nlinarith [abs_nonneg t]
      rw [mul_one_div_cancel hC_pos.ne'] at this; exact (hP_le t ht1).trans this
    have hexp_b := Real.exp_bound hPt1 (n := k + 1) (Nat.succ_pos k)
    have hexp_b' : |Real.exp (P.eval t) -
        ∑ n ∈ Finset.range (k + 1), (n.factorial : ℝ)⁻¹ * P.eval t ^ n| ≤
        |P.eval t| ^ (k + 1) * (((k + 1).succ : ℝ) / ((k + 1).factorial * (k + 1))) := by
      convert hexp_b using 3
      · refine Finset.sum_congr rfl fun n _ ↦ by ring
      · push_cast; ring
    dsimp only [Q]
    rw [show Polynomial.eval t (∑ n ∈ Finset.range (k + 1),
      Polynomial.C ((n.factorial : ℝ)⁻¹) * P ^ n) = ∑ n ∈ Finset.range (k + 1),
      Polynomial.eval t (Polynomial.C ((n.factorial : ℝ)⁻¹) * P ^ n) from
      map_sum (Polynomial.evalRingHom t) _ _]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
    have h1 : |P.eval t| ^ (k + 1) ≤ (C + 1) ^ (k + 1) * |t| ^ (k + 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((hP_le t ht1).trans (by nlinarith [abs_nonneg t])) _
    have h2 : (((k + 1).succ : ℝ) / ((k + 1).factorial * (k + 1))) ≤ 2 := by
      have hfac1 : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos _)
      have hk1 : (2 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk
      rw [Nat.cast_succ, Nat.cast_add, Nat.cast_one, div_le_iff₀ (by positivity)]; nlinarith
    exact hexp_b'.trans (by
      calc
        |P.eval t| ^ (k + 1) * (((k + 1).succ : ℝ) / ((k + 1).factorial * (k + 1)))
            ≤ ((C + 1) ^ (k + 1) * |t| ^ (k + 1)) * 2 :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = |t| ^ (k + 1) * ((C + 1) ^ (k + 1) * 2) := by ring)
  rw [← hfaa', hTaylor, iteratedDeriv_polynomial_zero]
  dsimp only [Q]
  rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_range_succ', ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_right]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, pow_zero, Polynomial.coeff_one,
    ite_eq_right_iff.mpr (fun h ↦ (Nat.ne_of_gt hk h).elim), mul_zero, add_zero,
    Finset.mul_sum, add_comm 1]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hcoeff := Polynomial.coeff_pow_sum_Icc_of_le (n := k) (M := k)
    (fun j ↦ y j / (j.factorial : ℝ)) le_rfl (n + 1)
  rw [hcoeff, expPartialBellPoly_eq]; ring

private lemma expPartialBellPoly_eq_faaDiBruno_filter {l q : ℕ} (hl : 1 ≤ l)
    (hq : q ∈ Finset.Icc 1 l) (y : ℕ → ℝ) :
    expPartialBellPoly l q y =
      ∑ ℓ ∈ (Analysis.faaDiBrunoPartitions l).filter (fun ℓ ↦ Analysis.faaDiBrunoOrder l ℓ = q),
        (Analysis.faaDiBrunoCoeff l ℓ : ℝ) *
          ∏ x ∈ (Finset.Icc 1 l).attach,
            (y x.1) ^ (ℓ ⟨x.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp x.2).2⟩) := by
  let R : Polynomial ℝ := ∑ n ∈ Finset.Icc 1 l,
    Polynomial.C (expPartialBellPoly l n y) * Polynomial.X ^ n
  let S : Polynomial ℝ := ∑ n ∈ Finset.Icc 1 l,
    Polynomial.C (∑ ℓ ∈ (Analysis.faaDiBrunoPartitions l).filter
      (fun ℓ ↦ Analysis.faaDiBrunoOrder l ℓ = n),
      (Analysis.faaDiBrunoCoeff l ℓ : ℝ) *
        ∏ x ∈ (Finset.Icc 1 l).attach,
          (y x.1) ^ (ℓ ⟨x.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp x.2).2⟩)) * Polynomial.X ^ n
  have hmaps : ∀ ℓ ∈ Analysis.faaDiBrunoPartitions l,
      Analysis.faaDiBrunoOrder l ℓ ∈ Finset.Icc 1 l := by
    intro ℓ hℓ
    obtain ⟨_, hsum⟩ := Analysis.mem_faaDiBrunoPartitions_iff.mp hℓ
    rw [Analysis.faaDiBrunoOrder_def, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · by_contra h0; push Not at h0
      have hall0 : ∀ x ∈ (Finset.Icc 1 l).attach,
          ℓ ⟨x.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp x.2).2⟩ = 0 :=
        Finset.sum_eq_zero_iff.mp (Nat.lt_one_iff.mp h0)
      have hzero : ∑ x ∈ (Finset.Icc 1 l).attach,
          x.1 * ℓ ⟨x.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp x.2).2⟩ = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by rw [hall0 x hx, mul_zero]
      omega
    · calc
        ∑ x ∈ (Finset.Icc 1 l).attach, ℓ ⟨x.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp x.2).2⟩
            ≤ ∑ x ∈ (Finset.Icc 1 l).attach,
                x.1 * ℓ ⟨x.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp x.2).2⟩ := by
              refine Finset.sum_le_sum fun x _ ↦ ?_
              exact Nat.le_mul_of_pos_left _ (Finset.mem_Icc.mp x.2).1
        _ = l := hsum
  have heval : ∀ u : ℝ, R.eval u = S.eval u := by
    intro u
    have hbell := sum_Icc_expPartialBellPoly_eq_faaDiBruno l hl (fun j ↦ u * y j)
    dsimp only [R, S]
    rw [show Polynomial.eval u (∑ n ∈ Finset.Icc 1 l,
      Polynomial.C (expPartialBellPoly l n y) * Polynomial.X ^ n) =
      ∑ n ∈ Finset.Icc 1 l, Polynomial.eval u
        (Polynomial.C (expPartialBellPoly l n y) * Polynomial.X ^ n) from
      map_sum (Polynomial.evalRingHom u) _ _,
      show Polynomial.eval u (∑ n ∈ Finset.Icc 1 l,
        Polynomial.C (∑ ℓ ∈ (Analysis.faaDiBrunoPartitions l).filter
          (fun ℓ ↦ Analysis.faaDiBrunoOrder l ℓ = n),
          (Analysis.faaDiBrunoCoeff l ℓ : ℝ) *
            ∏ x ∈ (Finset.Icc 1 l).attach,
              (y x.1) ^ (ℓ ⟨x.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp x.2).2⟩)) *
          Polynomial.X ^ n) =
        ∑ n ∈ Finset.Icc 1 l, Polynomial.eval u
          (Polynomial.C (∑ ℓ ∈ (Analysis.faaDiBrunoPartitions l).filter
            (fun ℓ ↦ Analysis.faaDiBrunoOrder l ℓ = n),
            (Analysis.faaDiBrunoCoeff l ℓ : ℝ) *
              ∏ x ∈ (Finset.Icc 1 l).attach,
                (y x.1) ^ (ℓ ⟨x.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp x.2).2⟩)) *
            Polynomial.X ^ n) from
      map_sum (Polynomial.evalRingHom u) _ _]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hL : (∑ n ∈ Finset.Icc 1 l, expPartialBellPoly l n y * u ^ n) =
        ∑ n ∈ Finset.Icc 1 l, expPartialBellPoly l n (fun j ↦ u * y j) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [expPartialBellPoly_eq, show (fun j ↦ (u * y j) / (j.factorial : ℝ)) =
        fun j ↦ u * (y j / (j.factorial : ℝ)) by ext j; ring, ordBellPoly_smul]; ring
    rw [hL, hbell, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hord : Analysis.faaDiBrunoOrder l ℓ = n := (Finset.mem_filter.mp hℓ).2
    simp only [mul_pow, Finset.prod_mul_distrib]
    rw [Finset.prod_pow_eq_pow_sum, ← Analysis.faaDiBrunoOrder_def, hord]; ring
  have hRS : R = S := Polynomial.funext heval
  have hcoeff := congrArg (fun P : Polynomial ℝ ↦ P.coeff q) hRS
  simpa [R, S, Polynomial.coeff_sum, Polynomial.C_pow, ← map_prod, ← map_sum, hq] using hcoeff

/-- Faà di Bruno expansion for the $k$-th derivative of $\exp(A(s))$ on an open set where $A$ is
smooth (Lemma 6, Eqs. (35)–(37)). -/
theorem iteratedDeriv_exp_comp_eq_bellFactor {A : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    {s : ℝ} (hs : s ∈ U) (k : ℕ) (hA : ContDiffOn ℝ k A U) :
    iteratedDeriv k (fun u ↦ Real.exp (A u)) s =
      Real.exp (A s) * (if k = 0 then 1 else
        ∑ n ∈ Finset.Icc 1 k, expPartialBellPoly k n (fun j ↦ iteratedDeriv j A s)) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  rw [ite_eq_right_iff.mpr (fun h ↦ (hk0 h).elim)]
  obtain ⟨A', hA'_cd, hA'_eq⟩ := contDiffOn_localize hA hU hs
  have hcomp_eq : (fun u ↦ Real.exp (A u)) =ᶠ[𝓝 s] Real.exp ∘ A' :=
    hA'_eq.mono fun u hu ↦ by simp [hu]
  rw [hcomp_eq.iteratedDeriv_eq k,
    Analysis.iteratedDeriv_comp_eq_faaDiBruno (n := k) Real.contDiff_exp hA'_cd s]
  simp only [iteratedDeriv_real_exp, hA'_eq.self_of_nhds]
  have hsum_eq : (∑ ℓ ∈ Analysis.faaDiBrunoPartitions k,
      (Analysis.faaDiBrunoCoeff k ℓ : ℝ) * Real.exp (A' s) *
        ∏ x ∈ (Finset.Icc 1 k).attach,
          (iteratedDeriv x.1 A' s) ^ (ℓ ⟨x.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp x.2).2⟩)) =
      Real.exp (A' s) * ∑ ℓ ∈ Analysis.faaDiBrunoPartitions k,
        (Analysis.faaDiBrunoCoeff k ℓ : ℝ) *
          ∏ x ∈ (Finset.Icc 1 k).attach,
            (iteratedDeriv x.1 A s) ^ (ℓ ⟨x.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp x.2).2⟩) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hprod : (∏ x ∈ (Finset.Icc 1 k).attach,
        (iteratedDeriv x.1 A' s) ^ (ℓ ⟨x.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp x.2).2⟩)) =
        ∏ x ∈ (Finset.Icc 1 k).attach,
        (iteratedDeriv x.1 A s) ^ (ℓ ⟨x.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp x.2).2⟩) :=
      Finset.prod_congr rfl fun x _ ↦ by rw [hA'_eq.symm.iteratedDeriv_eq x.1]
    rw [hprod]; ring
  rw [hsum_eq, ← sum_Icc_expPartialBellPoly_eq_faaDiBruno k (Nat.pos_of_ne_zero hk0)
    (fun j ↦ iteratedDeriv j A s)]

/-- $l$-th derivative $\Delta^{(l)}(s, a, b)$ ($l \ge 1$) of $s \mapsto {}_2F_1(m, m+a; m+a+1;
-\frac{m b^{\alpha_r/2}}{\Omega s})$ via Faà di Bruno's formula (Lemma 7, `single.tex:588–591`, and
Appendix IV, Eq. (67)). -/
theorem rfInterfDelta_iteratedDeriv (m : ℕ) {Ω s α_r a b : ℝ}
    (hΩ : 0 < Ω) (hs : 0 < s) (hma : 0 < (m : ℝ) + a) (hb : 0 ≤ b) {l : ℕ} (hl : 1 ≤ l) :
    iteratedDeriv l (fun u ↦ Real.ordinaryHypergeometricPfaff (m : ℝ) ((m : ℝ) + a)
      ((m : ℝ) + a + 1) (-(m : ℝ) * b ^ (α_r / 2) / (Ω * u))) s =
      rfInterfDeltaDeriv m Ω s α_r a b l := by
  let g : ℝ → ℝ := fun u ↦ -(m : ℝ) * b ^ (α_r / 2) / Ω * u⁻¹
  have hfun : (fun u ↦ Real.ordinaryHypergeometricPfaff (m : ℝ) ((m : ℝ) + a)
      ((m : ℝ) + a + 1) (-(m : ℝ) * b ^ (α_r / 2) / (Ω * u))) =
      Real.ordinaryHypergeometricPfaff (m : ℝ) ((m : ℝ) + a) ((m : ℝ) + a + 1) ∘ g := by
    ext u; dsimp [g]; ring_nf
  have hgs : g s < 1 / 2 := by
    have hbpow : 0 ≤ b ^ (α_r / 2) := Real.rpow_nonneg hb _
    have hnn : 0 ≤ (m : ℝ) * b ^ (α_r / 2) / Ω * s⁻¹ := by positivity
    have hneg : g s = -((m : ℝ) * b ^ (α_r / 2) / Ω * s⁻¹) := by dsimp [g]; ring
    linarith
  have hg_cd : ContDiffOn ℝ l g (Ioi 0) :=
    contDiffOn_const.mul (contDiffOn_id.inv fun _ hu ↦ ne_of_gt hu)
  obtain ⟨h', hh'_cd, hh'_eq⟩ := contDiffOn_localize
    (Real.contDiffOn_ordinaryHypergeometricPfaff (m : ℝ) ((m : ℝ) + a) ((m : ℝ) + a + 1))
    isOpen_Iio hgs
  obtain ⟨g', hg'_cd, hg'_eq⟩ := contDiffOn_localize hg_cd isOpen_Ioi hs
  have hcomp_eq :
      (Real.ordinaryHypergeometricPfaff (m : ℝ) ((m : ℝ) + a) ((m : ℝ) + a + 1) ∘ g) =ᶠ[𝓝 s]
      h' ∘ g' := by
    have hg_cont : ContinuousAt g s := hg_cd.continuousOn.continuousAt (isOpen_Ioi.mem_nhds hs)
    filter_upwards [hg_cont.eventually hh'_eq, hg'_eq] with u hu1 hu2
    simp only [Function.comp_apply, ← hu2]; exact hu1
  rw [hfun, hcomp_eq.iteratedDeriv_eq l,
    Analysis.iteratedDeriv_comp_eq_faaDiBruno (n := l) hh'_cd hg'_cd s]
  have hc : ∀ n : ℕ, ((m : ℝ) + a + 1) + n ≠ 0 := fun n ↦ by positivity
  have hq_eq : ∀ q : ℕ, iteratedDeriv q h' (g' s) =
      (((m : ℝ) + a) * (ascPochhammer ℝ q).eval (m : ℝ) / ((m : ℝ) + a + (q : ℝ))) *
        Real.ordinaryHypergeometricPfaff ((m : ℝ) + (q : ℝ)) ((m : ℝ) + a + (q : ℝ))
          ((m : ℝ) + a + (q : ℝ) + 1) (-(m : ℝ) * b ^ (α_r / 2) / (Ω * s)) := by
    intro q
    rw [← hg'_eq.self_of_nhds, hh'_eq.symm.iteratedDeriv_eq q,
      iteratedDeriv_ordinaryHypergeometricPfaff _ _ _ hc hgs q,
      mul_div_assoc, div_mul_eq_mul_div, mul_comm ((ascPochhammer ℝ q).eval (m : ℝ)),
      mul_div_assoc, ascPochhammer_ratio_succ hma q,
      show g s = -(m : ℝ) * b ^ (α_r / 2) / (Ω * s) by dsimp [g]; ring]
    ring_nf
  have hg_deriv : ∀ j : ℕ, iteratedDeriv j g' s = rfInterfInnerArgDeriv m Ω s α_r b j := fun j ↦ by
    rw [hg'_eq.symm.iteratedDeriv_eq j]; exact rfInterfInnerArg_iteratedDeriv m hs j
  have hmaps : ∀ ℓ ∈ Analysis.faaDiBrunoPartitions l,
      Analysis.faaDiBrunoOrder l ℓ ∈ Finset.Icc 1 l := by
    intro ℓ hℓ; obtain ⟨_, hsum⟩ := Analysis.mem_faaDiBrunoPartitions_iff.mp hℓ
    rw [Analysis.faaDiBrunoOrder_def, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · by_contra h0; push Not at h0
      have hall0 := Finset.sum_eq_zero_iff.mp (Nat.lt_one_iff.mp h0)
      have hzero : ∑ x ∈ (Finset.Icc 1 l).attach,
          x.1 * ℓ ⟨x.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp x.2).2⟩ = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by rw [hall0 x hx, mul_zero]
      omega
    · calc
        ∑ x ∈ (Finset.Icc 1 l).attach, ℓ ⟨x.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp x.2).2⟩
            ≤ ∑ x ∈ (Finset.Icc 1 l).attach,
                x.1 * ℓ ⟨x.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp x.2).2⟩ :=
              Finset.sum_le_sum fun x _ ↦ Nat.le_mul_of_pos_left _ (Finset.mem_Icc.mp x.2).1
        _ = l := hsum
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, rfInterfDeltaDeriv_eq]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [expPartialBellPoly_eq_faaDiBruno_filter hl hq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hord : Analysis.faaDiBrunoOrder l ℓ = q := (Finset.mem_filter.mp hℓ).2
  rw [hord, hq_eq q]
  simp only [hg_deriv]; ring

/-- $l$-th derivative $\mathcal{F}^{(l)}(a, b, c)$ of `rfInterfF` with respect to $s > 0$
(Lemma 7, `single.tex:577–586`, and Appendix IV, Eq. (68)). -/
theorem rfInterfF_iteratedDeriv (m : ℕ) {Ω s α_r a b c : ℝ}
    (hΩ : 0 < Ω) (hs : 0 < s) (hma : 0 < (m : ℝ) + a) (hb : 0 ≤ b) (hc : 0 ≤ c) (l : ℕ) :
    iteratedDeriv l (fun u ↦ rfInterfF m Ω u α_r a b c) s =
      rfInterfFDeriv m Ω s α_r a b c l := by
  rcases eq_or_ne l 0 with rfl | hl0
  · simp [rfInterfFDeriv_eq]
  have hl : 1 ≤ l := Nat.pos_of_ne_zero hl0
  have hcd : ∀ x : ℝ, 0 ≤ x → ContDiffAt ℝ l
      (fun u ↦ Real.ordinaryHypergeometricPfaff (m : ℝ) ((m : ℝ) + a) ((m : ℝ) + a + 1)
        (-(m : ℝ) * x ^ (α_r / 2) / (Ω * u)) * x ^ (((m : ℝ) + a) * α_r / 2)) s := by
    intro x hx
    let g : ℝ → ℝ := fun u ↦ -(m : ℝ) * x ^ (α_r / 2) / Ω * u⁻¹
    have hgs : g s < 1 / 2 := by
      have hbpow : 0 ≤ x ^ (α_r / 2) := Real.rpow_nonneg hx _
      have hnn : 0 ≤ (m : ℝ) * x ^ (α_r / 2) / Ω * s⁻¹ := by positivity
      have hneg : g s = -((m : ℝ) * x ^ (α_r / 2) / Ω * s⁻¹) := by dsimp [g]; ring
      linarith
    have hg_cd : ContDiffAt ℝ l g s := contDiffAt_const.mul (contDiffAt_id.inv hs.ne')
    have hcomp : ContDiffAt ℝ l
        (Real.ordinaryHypergeometricPfaff (m : ℝ) ((m : ℝ) + a) ((m : ℝ) + a + 1) ∘ g) s :=
      ((Real.contDiffOn_ordinaryHypergeometricPfaff
        (m : ℝ) ((m : ℝ) + a) ((m : ℝ) + a + 1)).contDiffAt
        (isOpen_Iio.mem_nhds hgs)).comp s hg_cd
    exact (hcomp.mul (contDiffAt_const (c := x ^ (((m : ℝ) + a) * α_r / 2)))).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by dsimp [g]; ring_nf)
  have hfun : (fun u ↦ rfInterfF m Ω u α_r a b c) =
      fun u ↦ (2 / (((m : ℝ) + a) * α_r)) *
        (((fun v ↦ Real.ordinaryHypergeometricPfaff (m : ℝ) ((m : ℝ) + a) ((m : ℝ) + a + 1)
            (-(m : ℝ) * b ^ (α_r / 2) / (Ω * v)) * b ^ (((m : ℝ) + a) * α_r / 2)) -
          fun v ↦ Real.ordinaryHypergeometricPfaff (m : ℝ) ((m : ℝ) + a) ((m : ℝ) + a + 1)
            (-(m : ℝ) * c ^ (α_r / 2) / (Ω * v)) * c ^ (((m : ℝ) + a) * α_r / 2)) u) := by
    ext u; simp only [Pi.sub_apply]; rw [rfInterfF_eq]; ring_nf
  rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_sub (hcd b hb) (hcd c hc),
    iteratedDeriv_mul_const_field, iteratedDeriv_mul_const_field,
    rfInterfDelta_iteratedDeriv m hΩ hs hma hb hl, rfInterfDelta_iteratedDeriv m hΩ hs hma hc hl,
    rfInterfFDeriv_eq, ite_eq_right_iff.mpr (fun h ↦ (hl0 h).elim)]
  ring

/-- $n$-th derivative $\mathcal{A}^{(n)}(s, d_{kj})$ ($n \ge 1$) of $\mathcal{A}(s, d_{kj})$ with
respect to $s > 0$ via the general Leibniz rule (Lemma 7, Eq. (38), and Appendix IV,
Eqs. (64)–(68)). -/
theorem rfInterfExponent_iteratedDeriv (lam_CH : ℝ) (m : ℕ) {Ω s α_r D_min D_max d_kj : ℝ}
    (hΩ : 0 < Ω) (hs : 0 < s) (hα : 0 < α_r) (hd : 0 < d_kj)
    (hV1 : rfShellVolume D_min D_max ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    iteratedDeriv n (fun u ↦ rfInterfExponent lam_CH m Ω u α_r D_min D_max d_kj) s =
      rfInterfExponentDeriv lam_CH m Ω s α_r D_min D_max d_kj n := by
  let dMin := (D_min - d_kj) ^ 2; let dG1 := (D_min + d_kj) ^ 2
  let dG2 := (D_max - d_kj) ^ 2; let dMax := (D_max + d_kj) ^ 2
  let f2 : ℝ → ℝ := fun u ↦
    rfInterfF m Ω u α_r (4 / α_r) dG1 dMin +
    2 * d_kj * rfInterfF m Ω u α_r (3 / α_r) dG1 dMin +
    (d_kj ^ 2 - D_min ^ 2) * rfInterfF m Ω u α_r (2 / α_r) dG1 dMin +
    4 * d_kj * rfInterfF m Ω u α_r (3 / α_r) dG2 dG1 -
    rfInterfF m Ω u α_r (4 / α_r) dMax dG2 +
    2 * d_kj * rfInterfF m Ω u α_r (3 / α_r) dMax dG2 +
    (D_max ^ 2 - d_kj ^ 2) * rfInterfF m Ω u α_r (2 / α_r) dMax dG2
  let h : ℝ → ℝ := fun u ↦ ((Real.pi * lam_CH / (2 * d_kj)) * ((m : ℝ) / Ω) ^ m) *
    ((fun v : ℝ ↦ v ^ (-(m : ℤ))) * f2) u
  let c : ℝ → ℝ := fun _ ↦ lam_CH * rfShellVolume D_min D_max
  have hexp_eq : (fun u ↦ rfInterfExponent lam_CH m Ω u α_r D_min D_max d_kj) = h - c := by
    ext u
    simp only [Pi.sub_apply, Pi.mul_apply, h, c]
    rw [rfInterfExponent_eq, rfInterfI3_eq]
    have hpow : ((m : ℝ) / (Ω * u)) ^ m = ((m : ℝ) / Ω) ^ m * u ^ (-(m : ℤ)) := by
      rw [div_mul_eq_div_div, div_pow, div_eq_mul_inv, zpow_neg, zpow_natCast]
    dsimp only [f2, dMin, dG1, dG2, dMax]; rw [hpow]
    field_simp [hd.ne', hV1]
  have hF_cd : ∀ a b c : ℝ, 0 ≤ b → 0 ≤ c →
      ContDiffAt ℝ n (fun u ↦ rfInterfF m Ω u α_r a b c) s := by
    intro a b c hb hc
    have hterm : ∀ x : ℝ, 0 ≤ x → ContDiffAt ℝ n
        (fun u ↦ Real.ordinaryHypergeometricPfaff (m : ℝ) ((m : ℝ) + a) ((m : ℝ) + a + 1)
          (-(m : ℝ) / (Ω * u) * x ^ (α_r / 2)) * x ^ (((m : ℝ) + a) * α_r / 2)) s := by
      intro x hx
      let g : ℝ → ℝ := fun u ↦ -(m : ℝ) / Ω * x ^ (α_r / 2) * u⁻¹
      have hgs : g s < 1 / 2 := by
        have hbpow : 0 ≤ x ^ (α_r / 2) := Real.rpow_nonneg hx _
        have hnn : 0 ≤ (m : ℝ) / Ω * x ^ (α_r / 2) * s⁻¹ := by positivity
        have hneg : g s = -((m : ℝ) / Ω * x ^ (α_r / 2) * s⁻¹) := by dsimp [g]; ring
        linarith
      have hg_cd : ContDiffAt ℝ n g s := contDiffAt_const.mul (contDiffAt_id.inv hs.ne')
      have hcomp : ContDiffAt ℝ n
          (Real.ordinaryHypergeometricPfaff (m : ℝ) ((m : ℝ) + a) ((m : ℝ) + a + 1) ∘ g) s :=
        ((Real.contDiffOn_ordinaryHypergeometricPfaff
          (m : ℝ) ((m : ℝ) + a) ((m : ℝ) + a + 1)).contDiffAt
          (isOpen_Iio.mem_nhds hgs)).comp s hg_cd
      exact (hcomp.mul (contDiffAt_const
        (c := x ^ (((m : ℝ) + a) * α_r / 2)))).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ by dsimp [g]; ring_nf)
    exact (contDiffAt_const.mul ((hterm b hb).sub (hterm c hc))).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by dsimp only; rw [rfInterfF_eq])
  have hf2_cd : ContDiffAt ℝ n f2 s := by
    have hs1 := hF_cd (4 / α_r) dG1 dMin (sq_nonneg _) (sq_nonneg _)
    have hs2 := hF_cd (3 / α_r) dG1 dMin (sq_nonneg _) (sq_nonneg _)
    have hs3 := hF_cd (2 / α_r) dG1 dMin (sq_nonneg _) (sq_nonneg _)
    have hs4 := hF_cd (3 / α_r) dG2 dG1 (sq_nonneg _) (sq_nonneg _)
    have hs5 := hF_cd (4 / α_r) dMax dG2 (sq_nonneg _) (sq_nonneg _)
    have hs6 := hF_cd (3 / α_r) dMax dG2 (sq_nonneg _) (sq_nonneg _)
    have hs7 := hF_cd (2 / α_r) dMax dG2 (sq_nonneg _) (sq_nonneg _)
    exact (((((hs1.add (contDiffAt_const.mul hs2)).add (contDiffAt_const.mul hs3)).add
      (contDiffAt_const.mul hs4)).sub hs5).add (contDiffAt_const.mul hs6)).add
      (contDiffAt_const.mul hs7)
  have hz_cd : ContDiffAt ℝ n (fun v : ℝ ↦ v ^ (-(m : ℤ))) s := by
    have heq : (fun v : ℝ ↦ v ^ (-(m : ℤ))) = fun v : ℝ ↦ (v ^ m)⁻¹ := by
      ext v; simp [zpow_neg]
    rw [heq]; exact (contDiffAt_id.pow m).inv (pow_ne_zero m hs.ne')
  have hf2_deriv : ∀ l : ℕ, iteratedDeriv l f2 s =
      rfInterfFDeriv m Ω s α_r (4 / α_r) dG1 dMin l +
      2 * d_kj * rfInterfFDeriv m Ω s α_r (3 / α_r) dG1 dMin l +
      (d_kj ^ 2 - D_min ^ 2) * rfInterfFDeriv m Ω s α_r (2 / α_r) dG1 dMin l +
      4 * d_kj * rfInterfFDeriv m Ω s α_r (3 / α_r) dG2 dG1 l -
      rfInterfFDeriv m Ω s α_r (4 / α_r) dMax dG2 l +
      2 * d_kj * rfInterfFDeriv m Ω s α_r (3 / α_r) dMax dG2 l +
      (D_max ^ 2 - d_kj ^ 2) * rfInterfFDeriv m Ω s α_r (2 / α_r) dMax dG2 l := by
    intro l
    have hF_cd' : ∀ a b c : ℝ, 0 ≤ b → 0 ≤ c →
        ContDiffAt ℝ l (fun u ↦ rfInterfF m Ω u α_r a b c) s := by
      intro a b c hb hc
      have hterm : ∀ x : ℝ, 0 ≤ x → ContDiffAt ℝ l
          (fun u ↦ Real.ordinaryHypergeometricPfaff (m : ℝ) ((m : ℝ) + a) ((m : ℝ) + a + 1)
            (-(m : ℝ) / (Ω * u) * x ^ (α_r / 2)) * x ^ (((m : ℝ) + a) * α_r / 2)) s := by
        intro x hx
        let g : ℝ → ℝ := fun u ↦ -(m : ℝ) / Ω * x ^ (α_r / 2) * u⁻¹
        have hgs : g s < 1 / 2 := by
          have hbpow : 0 ≤ x ^ (α_r / 2) := Real.rpow_nonneg hx _
          have hnn : 0 ≤ (m : ℝ) / Ω * x ^ (α_r / 2) * s⁻¹ := by positivity
          have hneg : g s = -((m : ℝ) / Ω * x ^ (α_r / 2) * s⁻¹) := by dsimp [g]; ring
          linarith
        have hg_cd : ContDiffAt ℝ l g s := contDiffAt_const.mul (contDiffAt_id.inv hs.ne')
        have hcomp : ContDiffAt ℝ l
            (Real.ordinaryHypergeometricPfaff (m : ℝ) ((m : ℝ) + a) ((m : ℝ) + a + 1) ∘ g) s :=
          ((Real.contDiffOn_ordinaryHypergeometricPfaff
            (m : ℝ) ((m : ℝ) + a) ((m : ℝ) + a + 1)).contDiffAt
            (isOpen_Iio.mem_nhds hgs)).comp s hg_cd
        exact (hcomp.mul (contDiffAt_const
          (c := x ^ (((m : ℝ) + a) * α_r / 2)))).congr_of_eventuallyEq
          (Eventually.of_forall fun u ↦ by dsimp [g]; ring_nf)
      exact (contDiffAt_const.mul ((hterm b hb).sub (hterm c hc))).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ by dsimp only; rw [rfInterfF_eq])
    let t1 : ℝ → ℝ := fun u ↦ rfInterfF m Ω u α_r (4 / α_r) dG1 dMin
    let t2 : ℝ → ℝ := fun u ↦ 2 * d_kj * rfInterfF m Ω u α_r (3 / α_r) dG1 dMin
    let t3 : ℝ → ℝ := fun u ↦ (d_kj ^ 2 - D_min ^ 2) * rfInterfF m Ω u α_r (2 / α_r) dG1 dMin
    let t4 : ℝ → ℝ := fun u ↦ 4 * d_kj * rfInterfF m Ω u α_r (3 / α_r) dG2 dG1
    let t5 : ℝ → ℝ := fun u ↦ rfInterfF m Ω u α_r (4 / α_r) dMax dG2
    let t6 : ℝ → ℝ := fun u ↦ 2 * d_kj * rfInterfF m Ω u α_r (3 / α_r) dMax dG2
    let t7 : ℝ → ℝ := fun u ↦ (D_max ^ 2 - d_kj ^ 2) * rfInterfF m Ω u α_r (2 / α_r) dMax dG2
    have h1 : ContDiffAt ℝ l t1 s := hF_cd' (4 / α_r) dG1 dMin (sq_nonneg _) (sq_nonneg _)
    have h2 : ContDiffAt ℝ l t2 s :=
      contDiffAt_const.mul (hF_cd' (3 / α_r) dG1 dMin (sq_nonneg _) (sq_nonneg _))
    have h3 : ContDiffAt ℝ l t3 s :=
      contDiffAt_const.mul (hF_cd' (2 / α_r) dG1 dMin (sq_nonneg _) (sq_nonneg _))
    have h4 : ContDiffAt ℝ l t4 s :=
      contDiffAt_const.mul (hF_cd' (3 / α_r) dG2 dG1 (sq_nonneg _) (sq_nonneg _))
    have h5 : ContDiffAt ℝ l t5 s := hF_cd' (4 / α_r) dMax dG2 (sq_nonneg _) (sq_nonneg _)
    have h6 : ContDiffAt ℝ l t6 s :=
      contDiffAt_const.mul (hF_cd' (3 / α_r) dMax dG2 (sq_nonneg _) (sq_nonneg _))
    have h7 : ContDiffAt ℝ l t7 s :=
      contDiffAt_const.mul (hF_cd' (2 / α_r) dMax dG2 (sq_nonneg _) (sq_nonneg _))
    have h12 : ContDiffAt ℝ l (t1 + t2) s := h1.add h2
    have h123 : ContDiffAt ℝ l (t1 + t2 + t3) s := h12.add h3
    have h1234 : ContDiffAt ℝ l (t1 + t2 + t3 + t4) s := h123.add h4
    have h12345 : ContDiffAt ℝ l (t1 + t2 + t3 + t4 - t5) s := h1234.sub h5
    have h123456 : ContDiffAt ℝ l (t1 + t2 + t3 + t4 - t5 + t6) s := h12345.add h6
    have hf2_eq : f2 = t1 + t2 + t3 + t4 - t5 + t6 + t7 := rfl
    rw [hf2_eq,
      iteratedDeriv_add h123456 h7,
      iteratedDeriv_add h12345 h6,
      iteratedDeriv_sub h1234 h5,
      iteratedDeriv_add h123 h4,
      iteratedDeriv_add h12 h3,
      iteratedDeriv_add h1 h2]
    dsimp only [t1, t2, t3, t4, t5, t6, t7]
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
      iteratedDeriv_const_mul_field,
      rfInterfF_iteratedDeriv m hΩ hs (by positivity) (sq_nonneg _) (sq_nonneg _) l,
      rfInterfF_iteratedDeriv m hΩ hs (by positivity) (sq_nonneg _) (sq_nonneg _) l,
      rfInterfF_iteratedDeriv m hΩ hs (by positivity) (sq_nonneg _) (sq_nonneg _) l,
      rfInterfF_iteratedDeriv m hΩ hs (by positivity) (sq_nonneg _) (sq_nonneg _) l,
      rfInterfF_iteratedDeriv m hΩ hs (by positivity) (sq_nonneg _) (sq_nonneg _) l,
      rfInterfF_iteratedDeriv m hΩ hs (by positivity) (sq_nonneg _) (sq_nonneg _) l,
      rfInterfF_iteratedDeriv m hΩ hs (by positivity) (sq_nonneg _) (sq_nonneg _) l]
  have hh_cd : ContDiffAt ℝ n h s := contDiffAt_const.mul (hz_cd.mul hf2_cd)
  have hc_cd : ContDiffAt ℝ n c s := contDiffAt_const
  rw [hexp_eq, iteratedDeriv_sub hh_cd hc_cd]
  dsimp only [h, c]
  rw [iteratedDeriv_const, ite_eq_right_iff.mpr (fun h ↦ (Nat.ne_of_gt hn h).elim), sub_zero,
    iteratedDeriv_const_mul_field, iteratedDeriv_mul hz_cd hf2_cd,
    ← Finset.sum_flip, rfInterfExponentDeriv_eq]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [Nat.choose_symm hln, Nat.sub_sub_self hln, iteratedDeriv_zpow_neg m hs.ne' (n - l),
    hf2_deriv l, show -(m : ℤ) - ((n - l : ℕ) : ℤ) = -(m : ℤ) - (n : ℤ) + (l : ℤ) by
      rw [Nat.cast_sub hln]; ring]
  dsimp only [dMin, dG1, dG2, dMax]; ring

/-! ### 4. Interference-Dominated & Interference-and-Noise RF Coverage and E2E Outage -/

private lemma chebyshevNode_gt_neg_one {M p : ℕ} (hp : p ∈ Finset.range M) :
    -1 < chebyshevNode M p := by
  have hpM : p < M := Finset.mem_range.mp hp
  have hM0 : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hpM)
  have hp1 : (2 * (p : ℝ) + 1) < 2 * (M : ℝ) := by
    have : (p : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hpM
    linarith
  have hθ0 : 0 < (2 * (p : ℝ) + 1) / (2 * (M : ℝ)) * Real.pi := by positivity
  have hθπ : (2 * (p : ℝ) + 1) / (2 * (M : ℝ)) * Real.pi < Real.pi :=
    mul_lt_of_lt_one_left Real.pi_pos ((div_lt_one (by positivity)).mpr hp1)
  rw [chebyshevNode_def, ← Real.cos_pi]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi hθ0.le le_rfl hθπ

/-- Chebyshev–Gauss quadrature evaluation of the interference-dominated RF coverage probability
(Theorem 4, Eq. (39)). -/
theorem rfInterfDomCovProb_eq_chebyshev (M_r : ℕ) (lam_CH : ℝ) (m : ℕ)
    {Ω α_r D D_min D_max γ_th : ℝ} (hD : 0 < D) :
    (∑ i ∈ Finset.range m,
      (-(m : ℝ) * γ_th / Ω) ^ (m - i - 1) * (1 / ((m - i - 1).factorial : ℝ)) *
        chebyshevQuadrature M_r 0 D (fun x ↦ x ^ (α_r * ((m - i - 1 : ℕ) : ℝ)) *
          (Real.exp (rfInterfExponent lam_CH m Ω ((m : ℝ) * γ_th * x ^ α_r / Ω)
            α_r D_min D_max x) *
           rfBellFactor lam_CH m Ω ((m : ℝ) * γ_th * x ^ α_r / Ω)
            α_r D_min D_max x (m - i - 1)) *
          ((3 / D ^ 3) * x ^ 2))) =
      rfInterfDomCovProb M_r lam_CH m Ω α_r D D_min D_max γ_th := by
  simp only [chebyshevQuadrature_def, chebyshevHalfWidth_eq, chebyshevMidpoint_eq,
    rfInterfDomCovProb_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have htp1 : 0 < chebyshevNode M_r p + 1 := by linarith [chebyshevNode_gt_neg_one hp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hb_eq : (D - 0) / 2 * chebyshevNode M_r p + (D + 0) / 2 =
      (D / 2) * (chebyshevNode M_r p + 1) := by ring
  rw [hb_eq]
  set bp : ℝ := (D / 2) * (chebyshevNode M_r p + 1)
  have hbp : 0 < bp := by positivity
  have hpow : bp ^ (α_r * ((m - i - 1 : ℕ) : ℝ)) * bp ^ 2 =
      bp ^ (α_r * ((m - i - 1 : ℕ) : ℝ) + 2) := by
    rw [← Real.rpow_natCast bp 2, ← Real.rpow_add hbp, Nat.cast_ofNat]
  calc
    (-(m : ℝ) * γ_th / Ω) ^ (m - i - 1) * (1 / ((m - i - 1).factorial : ℝ)) *
        (Real.pi / (M_r : ℝ) * ((D - 0) / 2) *
          (Real.sqrt (1 - chebyshevNode M_r p ^ 2) *
            (bp ^ (α_r * ((m - i - 1 : ℕ) : ℝ)) *
              (Real.exp (rfInterfExponent lam_CH m Ω ((m : ℝ) * γ_th * bp ^ α_r / Ω)
                α_r D_min D_max bp) *
               rfBellFactor lam_CH m Ω ((m : ℝ) * γ_th * bp ^ α_r / Ω)
                α_r D_min D_max bp (m - i - 1)) *
              ((3 / D ^ 3) * bp ^ 2))))
        = ((Real.pi / (M_r : ℝ) * ((D - 0) / 2)) * (3 / D ^ 3)) *
            Real.sqrt (1 - chebyshevNode M_r p ^ 2) *
            ((-(m : ℝ) * γ_th / Ω) ^ (m - i - 1) *
              ((bp ^ (α_r * ((m - i - 1 : ℕ) : ℝ)) * bp ^ 2) /
                ((m - i - 1).factorial : ℝ)) *
              Real.exp (rfInterfExponent lam_CH m Ω ((m : ℝ) * γ_th * bp ^ α_r / Ω)
                α_r D_min D_max bp) *
              rfBellFactor lam_CH m Ω ((m : ℝ) * γ_th * bp ^ α_r / Ω)
                α_r D_min D_max bp (m - i - 1)) := by ring
    _ = 3 * Real.pi / (2 * D ^ 2 * (M_r : ℝ)) *
          (Real.sqrt (1 - chebyshevNode M_r p ^ 2) *
            ((-(m : ℝ) * γ_th / Ω) ^ (m - i - 1) *
              (bp ^ (α_r * ((m - i - 1 : ℕ) : ℝ) + 2) / ((m - i - 1).factorial : ℝ)) *
              Real.exp (rfInterfExponent lam_CH m Ω ((m : ℝ) * γ_th * bp ^ α_r / Ω)
                α_r D_min D_max bp) *
              rfBellFactor lam_CH m Ω ((m : ℝ) * γ_th * bp ^ α_r / Ω)
                α_r D_min D_max bp (m - i - 1))) := by
        rw [hpow]
        have hpre : (Real.pi / (M_r : ℝ) * ((D - 0) / 2)) * (3 / D ^ 3) =
            3 * Real.pi / (2 * D ^ 2 * (M_r : ℝ)) := by field_simp [hD.ne']; ring
        rw [hpre]; ring

/-- Binomial expansion of the shifted interference-plus-noise exponential moment
$\mathbb{E}_I[(I + \frac{\rho}{P_{\rm R}} N_{\rm R})^k
e^{-s(I + \frac{\rho}{P_{\rm R}} N_{\rm R})}]$
(Section IV-C, Theorem 5 proof, Eq. (45)). -/
theorem rfInterfNoise_moment_binomial (I ρ P_R N_R s : ℝ) (k : ℕ) :
    (I + ρ * N_R / P_R) ^ k * Real.exp (-s * I - s * (ρ * N_R / P_R)) =
      Real.exp (-s * (ρ * N_R / P_R)) *
        ∑ u ∈ Finset.range (k + 1),
          (k.choose u : ℝ) * (ρ * N_R / P_R) ^ (k - u) * (I ^ u * Real.exp (-s * I)) := by
  rw [add_pow, sub_eq_add_neg, Real.exp_add, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ by ring_nf

/-- Chebyshev–Gauss quadrature evaluation of the interference-and-noise RF coverage probability
(Theorem 5, Eq. (44)). -/
theorem rfInterfNoiseCovProb_eq_chebyshev (M_r : ℕ) (lam_CH : ℝ) (m : ℕ)
    {Ω P_R ρ N_R α_r D D_min D_max γ_th : ℝ} (hD : 0 < D) :
    (∑ i ∈ Finset.range m,
      ((m : ℝ) * γ_th / Ω) ^ (m - i - 1) * (1 / ((m - i - 1).factorial : ℝ)) *
        chebyshevQuadrature M_r 0 D (fun x ↦ x ^ (α_r * ((m - i - 1 : ℕ) : ℝ)) *
          (Real.exp (-((m : ℝ) * γ_th * x ^ α_r / Ω) * (ρ * N_R / P_R)) *
            ∑ u ∈ Finset.range (m - i - 1 + 1),
              ((m - i - 1).choose u : ℝ) * (ρ * N_R / P_R) ^ (m - i - 1 - u) * (-1 : ℝ) ^ u *
                (Real.exp (rfInterfExponent lam_CH m Ω ((m : ℝ) * γ_th * x ^ α_r / Ω)
                  α_r D_min D_max x) *
                 rfBellFactor lam_CH m Ω ((m : ℝ) * γ_th * x ^ α_r / Ω)
                  α_r D_min D_max x u)) *
          ((3 / D ^ 3) * x ^ 2))) =
      rfInterfNoiseCovProb M_r lam_CH m Ω P_R ρ N_R α_r D D_min D_max γ_th := by
  simp only [chebyshevQuadrature_def, chebyshevHalfWidth_eq, chebyshevMidpoint_eq,
    rfInterfNoiseCovProb_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have htp1 : 0 < chebyshevNode M_r p + 1 := by linarith [chebyshevNode_gt_neg_one hp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hb_eq : (D - 0) / 2 * chebyshevNode M_r p + (D + 0) / 2 =
      (D / 2) * (chebyshevNode M_r p + 1) := by ring
  rw [hb_eq]
  set bp : ℝ := (D / 2) * (chebyshevNode M_r p + 1)
  have hbp : 0 < bp := by positivity
  have hpow : bp ^ (α_r * ((m - i - 1 : ℕ) : ℝ)) * bp ^ 2 =
      bp ^ (α_r * ((m - i - 1 : ℕ) : ℝ) + 2) := by
    rw [← Real.rpow_natCast bp 2, ← Real.rpow_add hbp, Nat.cast_ofNat]
  have hexp_comb :
      Real.exp (-((m : ℝ) * γ_th * bp ^ α_r / Ω) * (ρ * N_R / P_R)) *
        Real.exp (rfInterfExponent lam_CH m Ω ((m : ℝ) * γ_th * bp ^ α_r / Ω)
          α_r D_min D_max bp) =
      Real.exp (-(m : ℝ) * γ_th * bp ^ α_r * ρ * N_R / (Ω * P_R) +
        rfInterfExponent lam_CH m Ω ((m : ℝ) * γ_th * bp ^ α_r / Ω)
          α_r D_min D_max bp) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpre : (Real.pi / (M_r : ℝ) * ((D - 0) / 2)) * (3 / D ^ 3) =
      3 * Real.pi / (2 * D ^ 2 * (M_r : ℝ)) := by field_simp [hD.ne']; ring
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  calc
    ((m : ℝ) * γ_th / Ω) ^ (m - i - 1) * (1 / ((m - i - 1).factorial : ℝ)) *
        (Real.pi / (M_r : ℝ) * ((D - 0) / 2) *
          (Real.sqrt (1 - chebyshevNode M_r p ^ 2) *
            (bp ^ (α_r * ((m - i - 1 : ℕ) : ℝ)) *
              (Real.exp (-((m : ℝ) * γ_th * bp ^ α_r / Ω) * (ρ * N_R / P_R)) *
                (((m - i - 1).choose u : ℝ) * (ρ * N_R / P_R) ^ (m - i - 1 - u) *
                  (-1 : ℝ) ^ u *
                  (Real.exp (rfInterfExponent lam_CH m Ω ((m : ℝ) * γ_th * bp ^ α_r / Ω)
                    α_r D_min D_max bp) *
                   rfBellFactor lam_CH m Ω ((m : ℝ) * γ_th * bp ^ α_r / Ω)
                    α_r D_min D_max bp u))) *
              ((3 / D ^ 3) * bp ^ 2))))
        = ((Real.pi / (M_r : ℝ) * ((D - 0) / 2)) * (3 / D ^ 3)) *
            Real.sqrt (1 - chebyshevNode M_r p ^ 2) *
            (((m : ℝ) * γ_th / Ω) ^ (m - i - 1) *
              ((bp ^ (α_r * ((m - i - 1 : ℕ) : ℝ)) * bp ^ 2) /
                ((m - i - 1).factorial : ℝ)) *
              (Real.exp (-((m : ℝ) * γ_th * bp ^ α_r / Ω) * (ρ * N_R / P_R)) *
                Real.exp (rfInterfExponent lam_CH m Ω ((m : ℝ) * γ_th * bp ^ α_r / Ω)
                  α_r D_min D_max bp)) *
              (((m - i - 1).choose u : ℝ) * (ρ * N_R / P_R) ^ (m - i - 1 - u) *
                (-1 : ℝ) ^ u *
                rfBellFactor lam_CH m Ω ((m : ℝ) * γ_th * bp ^ α_r / Ω)
                  α_r D_min D_max bp u)) := by ring
    _ = 3 * Real.pi / (2 * D ^ 2 * (M_r : ℝ)) *
          (Real.sqrt (1 - chebyshevNode M_r p ^ 2) *
            (((m : ℝ) * γ_th / Ω) ^ (m - i - 1) *
              (bp ^ (α_r * ((m - i - 1 : ℕ) : ℝ) + 2) / ((m - i - 1).factorial : ℝ)) *
              Real.exp (-(m : ℝ) * γ_th * bp ^ α_r * ρ * N_R / (Ω * P_R) +
                rfInterfExponent lam_CH m Ω ((m : ℝ) * γ_th * bp ^ α_r / Ω)
                  α_r D_min D_max bp) *
              (((m - i - 1).choose u : ℝ) * (ρ * N_R / P_R) ^ (m - i - 1 - u) *
                (-1 : ℝ) ^ u *
                rfBellFactor lam_CH m Ω ((m : ℝ) * γ_th * bp ^ α_r / Ω)
                  α_r D_min D_max bp u))) := by
        rw [hpow, hexp_comb, hpre]; ring

private lemma rfInterfExponent_contDiffAt (lam_CH : ℝ) (m : ℕ) {Ω s α_r D_min D_max d_kj : ℝ}
    (hΩ : 0 < Ω) (hs : 0 < s) (n : ℕ) :
    ContDiffAt ℝ n (fun u ↦ rfInterfExponent lam_CH m Ω u α_r D_min D_max d_kj) s := by
  let dMin := (D_min - d_kj) ^ 2; let dG1 := (D_min + d_kj) ^ 2
  let dG2 := (D_max - d_kj) ^ 2; let dMax := (D_max + d_kj) ^ 2
  let f2 : ℝ → ℝ := fun u ↦
    rfInterfF m Ω u α_r (4 / α_r) dG1 dMin +
    2 * d_kj * rfInterfF m Ω u α_r (3 / α_r) dG1 dMin +
    (d_kj ^ 2 - D_min ^ 2) * rfInterfF m Ω u α_r (2 / α_r) dG1 dMin +
    4 * d_kj * rfInterfF m Ω u α_r (3 / α_r) dG2 dG1 -
    rfInterfF m Ω u α_r (4 / α_r) dMax dG2 +
    2 * d_kj * rfInterfF m Ω u α_r (3 / α_r) dMax dG2 +
    (D_max ^ 2 - d_kj ^ 2) * rfInterfF m Ω u α_r (2 / α_r) dMax dG2
  let c : ℝ → ℝ := fun _ ↦ lam_CH * rfShellVolume D_min D_max
  have hF_cd : ∀ a b c : ℝ, 0 ≤ b → 0 ≤ c →
      ContDiffAt ℝ n (fun u ↦ rfInterfF m Ω u α_r a b c) s := by
    intro a b c hb hc
    have hterm : ∀ x : ℝ, 0 ≤ x → ContDiffAt ℝ n
        (fun u ↦ Real.ordinaryHypergeometricPfaff (m : ℝ) ((m : ℝ) + a) ((m : ℝ) + a + 1)
          (-(m : ℝ) / (Ω * u) * x ^ (α_r / 2)) * x ^ (((m : ℝ) + a) * α_r / 2)) s := by
      intro x hx
      let g : ℝ → ℝ := fun u ↦ -(m : ℝ) / Ω * x ^ (α_r / 2) * u⁻¹
      have hgs : g s < 1 / 2 := by
        have hbpow : 0 ≤ x ^ (α_r / 2) := Real.rpow_nonneg hx _
        have hnn : 0 ≤ (m : ℝ) / Ω * x ^ (α_r / 2) * s⁻¹ := by positivity
        have hneg : g s = -((m : ℝ) / Ω * x ^ (α_r / 2) * s⁻¹) := by dsimp [g]; ring
        linarith
      have hg_cd : ContDiffAt ℝ n g s := contDiffAt_const.mul (contDiffAt_id.inv hs.ne')
      have hcomp : ContDiffAt ℝ n
          (Real.ordinaryHypergeometricPfaff (m : ℝ) ((m : ℝ) + a) ((m : ℝ) + a + 1) ∘ g) s :=
        ((Real.contDiffOn_ordinaryHypergeometricPfaff
          (m : ℝ) ((m : ℝ) + a) ((m : ℝ) + a + 1)).contDiffAt
          (isOpen_Iio.mem_nhds hgs)).comp s hg_cd
      exact (hcomp.mul (contDiffAt_const
        (c := x ^ (((m : ℝ) + a) * α_r / 2)))).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ by dsimp [g]; ring_nf)
    exact (contDiffAt_const.mul ((hterm b hb).sub (hterm c hc))).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by dsimp only; rw [rfInterfF_eq])
  have hf2_cd : ContDiffAt ℝ n f2 s := by
    have hs1 := hF_cd (4 / α_r) dG1 dMin (sq_nonneg _) (sq_nonneg _)
    have hs2 := hF_cd (3 / α_r) dG1 dMin (sq_nonneg _) (sq_nonneg _)
    have hs3 := hF_cd (2 / α_r) dG1 dMin (sq_nonneg _) (sq_nonneg _)
    have hs4 := hF_cd (3 / α_r) dG2 dG1 (sq_nonneg _) (sq_nonneg _)
    have hs5 := hF_cd (4 / α_r) dMax dG2 (sq_nonneg _) (sq_nonneg _)
    have hs6 := hF_cd (3 / α_r) dMax dG2 (sq_nonneg _) (sq_nonneg _)
    have hs7 := hF_cd (2 / α_r) dMax dG2 (sq_nonneg _) (sq_nonneg _)
    exact (((((hs1.add (contDiffAt_const.mul hs2)).add (contDiffAt_const.mul hs3)).add
      (contDiffAt_const.mul hs4)).sub hs5).add (contDiffAt_const.mul hs6)).add
      (contDiffAt_const.mul hs7)
  have hz_cd : ContDiffAt ℝ n (fun v : ℝ ↦ v ^ (-(m : ℤ))) s := by
    have heq : (fun v : ℝ ↦ v ^ (-(m : ℤ))) = fun v : ℝ ↦ (v ^ m)⁻¹ := by
      ext v; simp [zpow_neg]
    rw [heq]; exact (contDiffAt_id.pow m).inv (pow_ne_zero m hs.ne')
  by_cases hV1 : rfShellVolume D_min D_max = 0
  · have hzero : (fun u ↦ rfInterfExponent lam_CH m Ω u α_r D_min D_max d_kj) = fun _ ↦ 0 := by
      ext u; rw [rfInterfExponent_eq, hV1]; ring
    rw [hzero]; exact contDiffAt_const
  · by_cases hd : d_kj = 0
    · have hconst : (fun u ↦ rfInterfExponent lam_CH m Ω u α_r D_min D_max d_kj) =
          fun _ ↦ -(lam_CH * rfShellVolume D_min D_max) := by
        ext u; rw [rfInterfExponent_eq, rfInterfI3_eq, hd]; simp
      rw [hconst]; exact contDiffAt_const
    · have hexp_eq : (fun u ↦ rfInterfExponent lam_CH m Ω u α_r D_min D_max d_kj) =
          (fun u ↦ ((Real.pi * lam_CH / (2 * d_kj)) * ((m : ℝ) / Ω) ^ m) *
            (u ^ (-(m : ℤ)) * f2 u)) - c := by
        ext u
        simp only [Pi.sub_apply, c]
        rw [rfInterfExponent_eq, rfInterfI3_eq]
        have hpow : ((m : ℝ) / (Ω * u)) ^ m = ((m : ℝ) / Ω) ^ m * u ^ (-(m : ℤ)) := by
          rw [div_mul_eq_div_div, div_pow, div_eq_mul_inv, zpow_neg, zpow_natCast]
        dsimp only [f2, dMin, dG1, dG2, dMax]; rw [hpow]
        field_simp [hd, hV1]
      rw [hexp_eq]
      exact (contDiffAt_const.mul (hz_cd.mul hf2_cd)).sub contDiffAt_const

/-- Closed-form Faà di Bruno expansion of $\frac{d^k}{ds^k}\exp(\mathcal{A}(s, d_{kj}))$
combining Lemmas 6 and 7 (Eqs. (35)–(38)). -/
theorem iteratedDeriv_exp_rfInterfExponent (lam_CH : ℝ) (m : ℕ)
    {Ω s α_r D_min D_max d_kj : ℝ}
    (hΩ : 0 < Ω) (hs : 0 < s) (hα : 0 < α_r) (hd : 0 < d_kj)
    (hV1 : rfShellVolume D_min D_max ≠ 0) (k : ℕ) :
    iteratedDeriv k (fun u ↦ Real.exp (rfInterfExponent lam_CH m Ω u α_r D_min D_max d_kj)) s =
      Real.exp (rfInterfExponent lam_CH m Ω s α_r D_min D_max d_kj) *
        rfBellFactor lam_CH m Ω s α_r D_min D_max d_kj k := by
  have hcd : ContDiffOn ℝ k
      (fun u ↦ rfInterfExponent lam_CH m Ω u α_r D_min D_max d_kj) (Ioi 0) :=
    fun u hu ↦ (rfInterfExponent_contDiffAt lam_CH m hΩ hu k).contDiffWithinAt
  rw [iteratedDeriv_exp_comp_eq_bellFactor isOpen_Ioi hs k hcd, rfBellFactor_def]
  congr 1
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  rw [ite_eq_right_iff.mpr (fun h ↦ (hk0 h).elim), ite_eq_right_iff.mpr (fun h ↦ (hk0 h).elim)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [expPartialBellPoly_eq_ordBellPoly]
  congr 1
  refine ordBellPoly_congr fun j hj1 hj2 ↦ ?_
  rw [rfInterfExponent_iteratedDeriv lam_CH m hΩ hs hα hd hV1 hj1]

/-- Exact radial-integral formula for the interference-dominated RF coverage probability in terms
of the $m_i$-th Laplace-functional derivatives $\frac{d^{m_i}}{ds^{m_i}} \exp(\mathcal{A}(s, x))$
(Theorem 4 proof, Eq. (40)). -/
theorem rfInterfDomCovProbExact_eq_integral_iteratedDeriv (lam_CH : ℝ) (m : ℕ)
    {Ω α_r D D_min D_max γ_th : ℝ}
    (hΩ : 0 < Ω) (hα : 0 < α_r) (hD : 0 < D) (hγ : 0 < γ_th)
    (hV1 : rfShellVolume D_min D_max ≠ 0) :
    rfInterfDomCovProbExact lam_CH m Ω α_r D D_min D_max γ_th =
      ∑ i ∈ Finset.range m,
        let mi := m - i - 1
        (-(m : ℝ) * γ_th / Ω) ^ mi * (1 / (mi.factorial : ℝ)) * (3 / D ^ 3) *
          ∫ x in (0 : ℝ)..D,
            x ^ (α_r * (mi : ℝ) + 2) *
              iteratedDeriv mi
                (fun u ↦ Real.exp (rfInterfExponent lam_CH m Ω u α_r D_min D_max x))
                ((m : ℝ) * γ_th * x ^ α_r / Ω) := by
  rw [rfInterfDomCovProbExact_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hm : 1 ≤ m := Nat.lt_of_le_of_lt (Nat.zero_le i) (Finset.mem_range.mp hi)
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  dsimp only
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  refine Filter.Eventually.of_forall fun x hx_mem ↦ ?_
  have hx_pos : 0 < x := by
    rw [uIoc_of_le hD.le] at hx_mem
    exact hx_mem.1
  have hs_pos : 0 < (m : ℝ) * γ_th * x ^ α_r / Ω := by positivity
  rw [iteratedDeriv_exp_rfInterfExponent lam_CH m hΩ hs_pos hα hx_pos hV1 (m - i - 1)]
  ring

/-- Exact radial-integral formula for the interference-and-noise RF coverage probability in terms
of the shifted binomial expansion of $\frac{d^u}{ds^u} \exp(\mathcal{A}(s, x))$
(Theorem 5 proof, Eq. (45)). -/
theorem rfInterfNoiseCovProbExact_eq_integral_iteratedDeriv (lam_CH : ℝ) (m : ℕ)
    {Ω P_R ρ N_R α_r D D_min D_max γ_th : ℝ}
    (hΩ : 0 < Ω) (hα : 0 < α_r) (hD : 0 < D) (hγ : 0 < γ_th)
    (hV1 : rfShellVolume D_min D_max ≠ 0) :
    rfInterfNoiseCovProbExact lam_CH m Ω P_R ρ N_R α_r D D_min D_max γ_th =
      ∑ i ∈ Finset.range m,
        let mi := m - i - 1
        ((m : ℝ) * γ_th / Ω) ^ mi * (1 / (mi.factorial : ℝ)) * (3 / D ^ 3) *
          ∫ x in (0 : ℝ)..D,
            let s := (m : ℝ) * γ_th * x ^ α_r / Ω
            x ^ (α_r * (mi : ℝ) + 2) *
              Real.exp (-s * (ρ * N_R / P_R)) *
              ∑ u ∈ Finset.range (mi + 1),
                (mi.choose u : ℝ) * (ρ * N_R / P_R) ^ (mi - u) * (-1 : ℝ) ^ u *
                  iteratedDeriv u
                    (fun u' ↦ Real.exp (rfInterfExponent lam_CH m Ω u' α_r D_min D_max x)) s := by
  rw [rfInterfNoiseCovProbExact_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hm : 1 ≤ m := Nat.lt_of_le_of_lt (Nat.zero_le i) (Finset.mem_range.mp hi)
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  dsimp only
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  refine Filter.Eventually.of_forall fun x hx_mem ↦ ?_
  have hx_pos : 0 < x := by
    rw [uIoc_of_le hD.le] at hx_mem
    exact hx_mem.1
  have hs_pos : 0 < (m : ℝ) * γ_th * x ^ α_r / Ω := by positivity
  have hexp_eq :
      Real.exp (-(m : ℝ) * γ_th * x ^ α_r * ρ * N_R / (Ω * P_R) +
        rfInterfExponent lam_CH m Ω ((m : ℝ) * γ_th * x ^ α_r / Ω) α_r D_min D_max x) =
      Real.exp (-((m : ℝ) * γ_th * x ^ α_r / Ω) * (ρ * N_R / P_R)) *
        Real.exp (rfInterfExponent lam_CH m Ω ((m : ℝ) * γ_th * x ^ α_r / Ω) α_r D_min D_max x)
          := by
    rw [← Real.exp_add]; congr 1; ring
  have hassoc : ∀ a b c d : ℝ, a * (b * c) * d = (a * b) * (c * d) := fun _ _ _ _ ↦ by ring
  rw [hexp_eq, hassoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [iteratedDeriv_exp_rfInterfExponent lam_CH m hΩ hs_pos hα hx_pos hV1 u]
  ring

/-- End-to-end decode-and-forward outage probability $P_{\mathrm{out},\mathrm{e2e}}(\gamma_{\rm th})
= 1 - P_{\mathrm{cov},\mathrm{SCH}_k}(\gamma_{\rm th}) P_{\mathrm{cov},kj}(\gamma_{\rm th})$
expressed algebraically in terms of link CDFs (Section V, Corollary 3, Eq. (46)). -/
theorem e2eOutageProb_eq_one_sub_mul (F_k F_kj : ℝ) :
    e2eOutageProb (1 - F_k) (1 - F_kj) = 1 - (1 - F_k) * (1 - F_kj) :=
  e2eOutageProb_def (1 - F_k) (1 - F_kj)

/-- End-to-end decode-and-forward outage probability $\Pr\{\min(\gamma_k, \gamma_{kj}) \le
\gamma_{\rm th}\} = 1 - \Pr\{\gamma_k > \gamma_{\rm th}\} \Pr\{\gamma_{kj} > \gamma_{\rm th}\}$
for independent FSO and RF hop SNRs $\gamma_k, \gamma_{kj}$ (Section V, Corollary 3,
Eqs. (46)–(48)). -/
theorem e2e_min_snr_outage_prob_eq {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {γ_k γ_kj : Ω₀ → ℝ} (hindep : ProbabilityTheory.IndepFun γ_k γ_kj P)
    (hγk : Measurable γ_k) (hγkj : Measurable γ_kj) (γ_th : ℝ) :
    P.real {ω | min (γ_k ω) (γ_kj ω) ≤ γ_th} =
      e2eOutageProb (P.real {ω | γ_th < γ_k ω}) (P.real {ω | γ_th < γ_kj ω}) := by
  let A : Set Ω₀ := {ω | γ_th < γ_k ω}
  let B : Set Ω₀ := {ω | γ_th < γ_kj ω}
  have hA : MeasurableSet A := hγk measurableSet_Ioi
  have hB : MeasurableSet B := hγkj measurableSet_Ioi
  have hset : {ω | min (γ_k ω) (γ_kj ω) ≤ γ_th} = (A ∩ B)ᶜ := by
    ext ω
    simp [A, B, min_le_iff]
  have hinter : P (A ∩ B) = P A * P B := by
    change P (γ_k ⁻¹' Ioi γ_th ∩ γ_kj ⁻¹' Ioi γ_th) =
      P (γ_k ⁻¹' Ioi γ_th) * P (γ_kj ⁻¹' Ioi γ_th)
    exact hindep.measure_inter_preimage_eq_mul (Ioi γ_th) (Ioi γ_th)
      measurableSet_Ioi measurableSet_Ioi
  rw [hset, probReal_compl_eq_one_sub (hA.inter hB), measureReal_def, hinter, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def, e2eOutageProb_def]

end Papers.arxiv_2010_12875
