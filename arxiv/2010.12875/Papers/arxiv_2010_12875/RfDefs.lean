module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Tian, Gaofeng Pan, Mustafa A. Kishk,
   and Mohamed-Slim Alouini, "Stochastic Analysis of Cooperative Satellite-UAV Communications",
   arXiv:2010.12875 (v2), https://arxiv.org/abs/2010.12875. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.PfaffExtension
public import PaperLib.Combinatorics.Enumerative.BellPolynomial
public import PaperLib.Combinatorics.Enumerative.LahBell
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2010_12875.FsoDefs
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

/-!
# RF Link and End-to-End Outage Definitions for Cooperative Satellite-UAV Communications

Defines the Nakagami-$m$ RF channel power gain PDF and CDF, 3D ball radial distance density,
interference-free RF SNR CDF and high-SNR asymptotics, spherical interference annulus volume,
hypergeometric shell primitives, partial exponential Bell polynomial derivatives,
interference-dominated and interference-and-noise RF coverage probabilities, and end-to-end
decode-and-forward outage probability from Sections II-B, IV, and V of `arXiv:2010.12875v2`.

## Main declarations

* `nakagamiGainPDF`, `nakagamiGainCDF`, `ballRadiusCDF`, `ballRadiusPDF`, `rfFreeSnrCDF`,
  `rfFreeCovProb`, `rfFreeAsympCovProb`: Nakagami-$m$ power gain distribution, 3D ball radial
  distance density, and interference-free RF coverage and asymptotic formulas (Sections II-B & IV-A,
  Lemma 3, Theorem 3, Corollary 2, Eqs. (12)–(16), (20)–(26)).
* `rfShellVolume`, `rfInterfF`, `rfInterfI3`, `rfInterfExponent`, `expPartialBellPoly`,
  `rfInterfInnerArgDeriv`, `rfInterfDeltaDeriv`, `rfInterfFDeriv`, `rfInterfExponentDeriv`,
  `rfBellFactor`, `rfBellFactorWritten`, `rfInterfDomCovProbExact`, `rfInterfDomCovProb`,
  `rfInterfNoiseCovProbExact`, `rfInterfNoiseCovProb`, `e2eOutageProb`: interference-dominated
  and interference-and-noise RF coverage probabilities and decode-and-forward end-to-end outage
  probability (Sections IV-B, IV-C, V, Lemmas 4–7, Theorems 4–5, Corollary 3, Eqs. (27)–(48)).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Nat Real Topology

namespace Papers.arxiv_2010_12875

/-! ### 1. CH-UAV RF Link: Interference-Free Case (Sections II-B & IV-A) -/

/-- Nakagami-$m$ channel power gain probability density function
$f_g(x) = \left(\frac{m}{\Omega}\right)^m \frac{x^{m-1}}{(m-1)!}
\exp\!\left(-\frac{m}{\Omega}x\right)$ for integer fading parameter $m \ge 1$ and $x > 0$
(Section II-B, Eq. (12)). -/
def nakagamiGainPDF (m : ℕ) (Ω x : ℝ) : ℝ :=
  if 0 < m ∧ 0 < Ω ∧ 0 < x then
    ((m : ℝ) / Ω) ^ m * (x ^ (m - 1) / ((m - 1).factorial : ℝ)) *
      Real.exp (-((m : ℝ) / Ω) * x)
  else 0

/-- Definitional unfolding of `nakagamiGainPDF`. -/
theorem nakagamiGainPDF_def (m : ℕ) (Ω x : ℝ) :
    nakagamiGainPDF m Ω x =
      if 0 < m ∧ 0 < Ω ∧ 0 < x then
        ((m : ℝ) / Ω) ^ m * (x ^ (m - 1) / ((m - 1).factorial : ℝ)) *
          Real.exp (-((m : ℝ) / Ω) * x)
      else 0 := by rfl

/-- Evaluation of `nakagamiGainPDF` on positive parameters and $x > 0$. -/
@[simp, grind =]
theorem nakagamiGainPDF_of_pos {m : ℕ} {Ω x : ℝ} (hm : 0 < m) (hΩ : 0 < Ω) (hx : 0 < x) :
    nakagamiGainPDF m Ω x =
      ((m : ℝ) / Ω) ^ m * (x ^ (m - 1) / ((m - 1).factorial : ℝ)) *
        Real.exp (-((m : ℝ) / Ω) * x) :=
  ite_eq_left_iff.mpr fun h ↦ (h ⟨hm, hΩ, hx⟩).elim

/-- Nakagami-$m$ channel power gain cumulative distribution function
$F_g(x) = 1 - \sum_{i=0}^{m-1} \left(\frac{m}{\Omega}\right)^{m - i - 1} \frac{x^{m - i - 1}}
{(m - i - 1)!}\exp\!\left(-\frac{m}{\Omega}x\right)$ for $x \ge 0$ (Section II-B, Eq. (13)). -/
def nakagamiGainCDF (m : ℕ) (Ω x : ℝ) : ℝ :=
  if x < 0 then 0
  else 1 - ∑ i ∈ Finset.range m,
    let mi := m - i - 1
    ((m : ℝ) / Ω) ^ mi * (x ^ mi / (mi.factorial : ℝ)) * Real.exp (-((m : ℝ) / Ω) * x)

/-- Definitional unfolding of `nakagamiGainCDF`. -/
theorem nakagamiGainCDF_def (m : ℕ) (Ω x : ℝ) :
    nakagamiGainCDF m Ω x =
      if x < 0 then 0
      else 1 - ∑ i ∈ Finset.range m,
        let mi := m - i - 1
        ((m : ℝ) / Ω) ^ mi * (x ^ mi / (mi.factorial : ℝ)) * Real.exp (-((m : ℝ) / Ω) * x) := by rfl

/-- Evaluation of `nakagamiGainCDF` for $x \ge 0$. -/
@[simp, grind =]
theorem nakagamiGainCDF_of_nonneg (m : ℕ) (Ω : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    nakagamiGainCDF m Ω x =
      1 - ∑ i ∈ Finset.range m,
        let mi := m - i - 1
        ((m : ℝ) / Ω) ^ mi * (x ^ mi / (mi.factorial : ℝ)) * Real.exp (-((m : ℝ) / Ω) * x) :=
  ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hx h).elim

/-- Cumulative distribution function $F_{d_{kj}}(x)$ of the Euclidean distance $d_{kj}$ from a
cluster head to a uniformly distributed UAV inside a 3D ball of radius $D$
(Lemma 3 proof, Eq. (16)). -/
def ballRadiusCDF (D x : ℝ) : ℝ :=
  if x < 0 then 0 else if x ≤ D then x ^ 3 / D ^ 3 else 1

/-- Definitional unfolding of `ballRadiusCDF`. -/
theorem ballRadiusCDF_def (D x : ℝ) :
    ballRadiusCDF D x = if x < 0 then 0 else if x ≤ D then x ^ 3 / D ^ 3 else 1 := by rfl

/-- Evaluation of `ballRadiusCDF` on $[0, D]$. -/
theorem ballRadiusCDF_of_mem {D x : ℝ} (hx₀ : 0 ≤ x) (hxD : x ≤ D) :
    ballRadiusCDF D x = x ^ 3 / D ^ 3 :=
  (ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hx₀ h).elim).trans
    (ite_eq_left_iff.mpr fun h ↦ (h hxD).elim)

/-- Evaluation of `ballRadiusCDF` for $x < 0$. -/
theorem ballRadiusCDF_of_neg {D x : ℝ} (hx₀ : x < 0) :
    ballRadiusCDF D x = 0 :=
  ite_eq_left_iff.mpr fun h ↦ (h hx₀).elim

/-- Evaluation of `ballRadiusCDF` for $x > D$ (with $D \ge 0$). -/
theorem ballRadiusCDF_of_gt {D x : ℝ} (hD : 0 ≤ D) (hxD : D < x) :
    ballRadiusCDF D x = 1 :=
  (ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr (hD.trans hxD.le) h).elim).trans
    (ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hxD h).elim)

/-- Probability density function $f_{d_{kj}}(x) = \frac{3}{D^3} x^2$ on $[0, D]$ and $0$
otherwise of the radial distance $d_{kj}$ in a 3D ball of radius $D$ (Lemma 3, Eq. (14)). -/
def ballRadiusPDF (D x : ℝ) : ℝ :=
  if 0 ≤ x ∧ x ≤ D then (3 / D ^ 3) * x ^ 2 else 0

/-- Definitional unfolding of `ballRadiusPDF`. -/
theorem ballRadiusPDF_def (D x : ℝ) :
    ballRadiusPDF D x = if 0 ≤ x ∧ x ≤ D then (3 / D ^ 3) * x ^ 2 else 0 := by rfl

/-- Evaluation of `ballRadiusPDF` inside $[0, D]$. -/
@[simp, grind =]
theorem ballRadiusPDF_of_mem {D x : ℝ} (hx₀ : 0 ≤ x) (hxD : x ≤ D) :
    ballRadiusPDF D x = (3 / D ^ 3) * x ^ 2 :=
  ite_eq_left_iff.mpr fun h ↦ (h ⟨hx₀, hxD⟩).elim

/-- Interference-free CH-UAV SNR cumulative distribution function
$F_{\gamma_{kj}}(x) = 1 - \frac{3}{\alpha_r D^3} \left(\frac{\Omega P_{\rm R}}{m \rho N_{\rm R} x}
\right)^{3 / \alpha_r} \sum_{i=0}^{m-1} \frac{1}{m_i!} \gamma\!\left(m_i + \frac{3}{\alpha_r},
\frac{m \rho N_{\rm R} D^{\alpha_r}}{\Omega P_{\rm R}} x\right)$ where $m_i = m - i - 1$
(Theorem 3, Eq. (21)). -/
def rfFreeSnrCDF (m : ℕ) (Ω P_R ρ N_R α_r D x : ℝ) : ℝ :=
  1 - (3 / (α_r * D ^ 3)) *
    ((Ω * P_R / ((m : ℝ) * ρ * N_R * x)) ^ (3 / α_r)) *
    ∑ i ∈ Finset.range m,
      let mi := m - i - 1
      (1 / (mi.factorial : ℝ)) *
        TauCeti.lowerIncompleteGamma ((mi : ℝ) + 3 / α_r)
          ((m : ℝ) * ρ * N_R * D ^ α_r / (Ω * P_R) * x)

/-- Definitional unfolding of `rfFreeSnrCDF`. -/
theorem rfFreeSnrCDF_def (m : ℕ) (Ω P_R ρ N_R α_r D x : ℝ) :
    rfFreeSnrCDF m Ω P_R ρ N_R α_r D x =
      1 - (3 / (α_r * D ^ 3)) *
        ((Ω * P_R / ((m : ℝ) * ρ * N_R * x)) ^ (3 / α_r)) *
        ∑ i ∈ Finset.range m,
          let mi := m - i - 1
          (1 / (mi.factorial : ℝ)) *
            TauCeti.lowerIncompleteGamma ((mi : ℝ) + 3 / α_r)
              ((m : ℝ) * ρ * N_R * D ^ α_r / (Ω * P_R) * x) := by rfl

/-- Interference-free CH-UAV coverage probability
$P_{\mathrm{cov},kj}(\gamma_{\rm th}) = 1 - F_{\gamma_{kj}}(\gamma_{\rm th})$ (Section IV-A,
Eq. (24)). -/
def rfFreeCovProb (m : ℕ) (Ω P_R ρ N_R α_r D γ_th : ℝ) : ℝ :=
  1 - rfFreeSnrCDF m Ω P_R ρ N_R α_r D γ_th

/-- Definitional unfolding of `rfFreeCovProb`. -/
@[simp, grind =]
theorem rfFreeCovProb_def (m : ℕ) (Ω P_R ρ N_R α_r D γ_th : ℝ) :
    rfFreeCovProb m Ω P_R ρ N_R α_r D γ_th =
      1 - rfFreeSnrCDF m Ω P_R ρ N_R α_r D γ_th := by rfl

/-- High-SNR asymptotic CH-UAV coverage probability
$P_{\mathrm{cov},kj}^{\infty}(\gamma_{\rm th}) = 1 - \frac{3 m^{m-1}}{(m-1)!}
\left(\frac{\rho N_{\rm R} \gamma_{\rm th}}{\Omega P_{\rm R}}\right)^m
\frac{D^{\alpha_r m}}{\alpha_r m + 3}$ in the interference-free case (Section IV-A, Eq. (26)). -/
def rfFreeAsympCovProb (m : ℕ) (Ω P_R ρ N_R α_r D γ_th : ℝ) : ℝ :=
  1 - (3 * (m : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ)) *
    ((ρ * N_R * γ_th / (Ω * P_R)) ^ m) *
    (D ^ (α_r * (m : ℝ)) / (α_r * (m : ℝ) + 3))

/-- Definitional unfolding of `rfFreeAsympCovProb`. -/
theorem rfFreeAsympCovProb_def (m : ℕ) (Ω P_R ρ N_R α_r D γ_th : ℝ) :
    rfFreeAsympCovProb m Ω P_R ρ N_R α_r D γ_th =
      1 - (3 * (m : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ)) *
        ((ρ * N_R * γ_th / (Ω * P_R)) ^ m) *
        (D ^ (α_r * (m : ℝ)) / (α_r * (m : ℝ) + 3)) := by rfl

/-! ### 2. CH-UAV RF Link: Interference-Dominated and Interference-and-Noise Cases -/

/-- Volume $V_1 = \frac{4\pi}{3}(D_{\max}^3 - D_{\min}^3)$ of the 3D spherical interference
annulus (Lemma 5, Eq. (34), and Appendix III, Eq. (59)). -/
def rfShellVolume (D_min D_max : ℝ) : ℝ :=
  (4 * Real.pi / 3) * (D_max ^ 3 - D_min ^ 3)

/-- Definitional unfolding of `rfShellVolume`. -/
theorem rfShellVolume_def (D_min D_max : ℝ) :
    rfShellVolume D_min D_max = (4 * Real.pi / 3) * (D_max ^ 3 - D_min ^ 3) := by rfl

/-- Hypergeometric integral primitive
$\mathcal{F}(a, b, c) = \frac{2}{(m + a)\alpha_r} \left[ {}_2F_1\!\left(m, m + a; m + a + 1;
-\frac{m}{\Omega s} b^{\alpha_r / 2}\right) b^{(m + a)\alpha_r / 2} - {}_2F_1\!\left(m, m + a;
m + a + 1; -\frac{m}{\Omega s} c^{\alpha_r / 2}\right) c^{(m + a)\alpha_r / 2} \right]$
evaluated via the Pfaff analytic continuation `Real.ordinaryHypergeometricPfaff`
(Lemma 5, Eq. (34), and Appendix III, Eq. (63)). -/
def rfInterfF (m : ℕ) (Ω s α_r a b c : ℝ) : ℝ :=
  (2 / (((m : ℝ) + a) * α_r)) *
    (Real.ordinaryHypergeometricPfaff (m : ℝ) ((m : ℝ) + a) ((m : ℝ) + a + 1)
        (-(m : ℝ) / (Ω * s) * b ^ (α_r / 2)) * b ^ (((m : ℝ) + a) * α_r / 2) -
     Real.ordinaryHypergeometricPfaff (m : ℝ) ((m : ℝ) + a) ((m : ℝ) + a + 1)
        (-(m : ℝ) / (Ω * s) * c ^ (α_r / 2)) * c ^ (((m : ℝ) + a) * α_r / 2))

/-- Definitional unfolding of `rfInterfF`. -/
theorem rfInterfF_def (m : ℕ) (Ω s α_r a b c : ℝ) :
    rfInterfF m Ω s α_r a b c =
      (2 / (((m : ℝ) + a) * α_r)) *
        (Real.ordinaryHypergeometricPfaff (m : ℝ) ((m : ℝ) + a) ((m : ℝ) + a + 1)
            (-(m : ℝ) / (Ω * s) * b ^ (α_r / 2)) * b ^ (((m : ℝ) + a) * α_r / 2) -
         Real.ordinaryHypergeometricPfaff (m : ℝ) ((m : ℝ) + a) ((m : ℝ) + a + 1)
            (-(m : ℝ) / (Ω * s) * c ^ (α_r / 2)) * c ^ (((m : ℝ) + a) * α_r / 2)) := by rfl

/-- Single-interferer Laplace-transform expectation $I_3$ over the 3D spherical interference
annulus for given $s > 0$ and CH-UAV distance $d_{kj}$ (Lemma 5, Eq. (34)). -/
def rfInterfI3 (m : ℕ) (Ω s α_r D_min D_max d_kj : ℝ) : ℝ :=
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
     (D_max ^ 2 - d_kj ^ 2) * rfInterfF m Ω s α_r (2 / α_r) dMax dG2)

/-- Definitional unfolding of `rfInterfI3`. -/
theorem rfInterfI3_def (m : ℕ) (Ω s α_r D_min D_max d_kj : ℝ) :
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
         (D_max ^ 2 - d_kj ^ 2) * rfInterfF m Ω s α_r (2 / α_r) dMax dG2) := by rfl

/-- Aggregate interference Laplace-transform exponent $\mathcal{A}(s, d_{kj}) =
\lambda_{\rm CH} V_1 (I_3 - 1)$ such that $\mathbb{E}_I[e^{-sI}] = \exp(\mathcal{A}(s, d_{kj}))$
(Lemmas 5–6, Eqs. (33) and (35)). -/
def rfInterfExponent (lam_CH : ℝ) (m : ℕ) (Ω s α_r D_min D_max d_kj : ℝ) : ℝ :=
  lam_CH * rfShellVolume D_min D_max * (rfInterfI3 m Ω s α_r D_min D_max d_kj - 1)

/-- Definitional unfolding of `rfInterfExponent`. -/
theorem rfInterfExponent_def (lam_CH : ℝ) (m : ℕ) (Ω s α_r D_min D_max d_kj : ℝ) :
    rfInterfExponent lam_CH m Ω s α_r D_min D_max d_kj =
      lam_CH * rfShellVolume D_min D_max * (rfInterfI3 m Ω s α_r D_min D_max d_kj - 1) := by rfl

/-- Partial exponential Bell polynomial
$B_{n,k}(x_1, \dots, x_{n-k+1}) = \frac{n!}{k!} \mathrm{ordBellPoly}\, n\, k\,
(j \mapsto x_j / j!)$ appearing in Faà di Bruno's formula (Lemmas 6–7, Eqs. (35) and (38),
and Appendix IV, Eq. (67)),
reusing `Combinatorics.expPartialBellPoly`. -/
def expPartialBellPoly (n k : ℕ) (x : ℕ → ℝ) : ℝ :=
  Combinatorics.expPartialBellPoly n k x

/-- Definitional unfolding of `expPartialBellPoly` to `Combinatorics.expPartialBellPoly`. -/
theorem expPartialBellPoly_def (n k : ℕ) (x : ℕ → ℝ) :
    expPartialBellPoly n k x = Combinatorics.expPartialBellPoly n k x := by rfl

/-- Representation of `expPartialBellPoly` in terms of `ordBellPoly`. -/
theorem expPartialBellPoly_eq_ordBellPoly (n k : ℕ) (x : ℕ → ℝ) :
    expPartialBellPoly n k x =
      ((n.factorial : ℝ) / (k.factorial : ℝ)) *
        ordBellPoly n k (fun j ↦ x j / (j.factorial : ℝ)) := by
  rw [expPartialBellPoly_def, Combinatorics.expPartialBellPoly_eq_ordBellPoly]
  simp only [eq_ratCast, Rat.cast_div, Rat.cast_natCast]
  refine congr_arg _ (ordBellPoly_congr fun j _ _ ↦ ?_)
  ring

/-- $q$-th derivative $f_3^{(q)}(s, b) = (-1)^{q+1} q! \frac{m b^{\alpha_r / 2}}{\Omega}
s^{-1-q}$ ($q \ge 1$) of the inner hypergeometric argument $f_3(s, b) =
-\frac{m b^{\alpha_r / 2}}{\Omega} s^{-1}$ (Lemma 7, `single.tex:592`, and Appendix IV,
`single.tex:1282`). -/
def rfInterfInnerArgDeriv (m : ℕ) (Ω s α_r b : ℝ) (q : ℕ) : ℝ :=
  (-1 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * ((m : ℝ) * b ^ (α_r / 2) / Ω) *
    s ^ (-(1 + (q : ℤ)))

/-- Definitional unfolding of `rfInterfInnerArgDeriv`. -/
theorem rfInterfInnerArgDeriv_def (m : ℕ) (Ω s α_r b : ℝ) (q : ℕ) :
    rfInterfInnerArgDeriv m Ω s α_r b q =
      (-1 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * ((m : ℝ) * b ^ (α_r / 2) / Ω) *
        s ^ (-(1 + (q : ℤ))) := by rfl

/-- $l$-th derivative $\Delta^{(l)}(s, a, b)$ ($l \ge 1$) of
$s \mapsto {}_2F_1\!\left(m, m + a; m + a + 1; -\frac{m b^{\alpha_r / 2}}{\Omega s}\right)$
computed via Faà di Bruno's formula with rising Pochhammer symbol `(ascPochhammer ℝ q).eval m`
(Lemma 7, `single.tex:588–591`, and Appendix IV, Eq. (67), with repaired rising Pochhammer
definition). -/
def rfInterfDeltaDeriv (m : ℕ) (Ω s α_r a b : ℝ) (l : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 l,
    (((m : ℝ) + a) * (ascPochhammer ℝ q).eval (m : ℝ) / ((m : ℝ) + a + (q : ℝ))) *
      Real.ordinaryHypergeometricPfaff ((m : ℝ) + (q : ℝ)) ((m : ℝ) + a + (q : ℝ))
        ((m : ℝ) + a + (q : ℝ) + 1) (-(m : ℝ) * b ^ (α_r / 2) / (Ω * s)) *
      expPartialBellPoly l q (rfInterfInnerArgDeriv m Ω s α_r b)

/-- Definitional unfolding of `rfInterfDeltaDeriv`. -/
theorem rfInterfDeltaDeriv_def (m : ℕ) (Ω s α_r a b : ℝ) (l : ℕ) :
    rfInterfDeltaDeriv m Ω s α_r a b l =
      ∑ q ∈ Finset.Icc 1 l,
        (((m : ℝ) + a) * (ascPochhammer ℝ q).eval (m : ℝ) / ((m : ℝ) + a + (q : ℝ))) *
          Real.ordinaryHypergeometricPfaff ((m : ℝ) + (q : ℝ)) ((m : ℝ) + a + (q : ℝ))
            ((m : ℝ) + a + (q : ℝ) + 1) (-(m : ℝ) * b ^ (α_r / 2) / (Ω * s)) *
          expPartialBellPoly l q (rfInterfInnerArgDeriv m Ω s α_r b) := by rfl

/-- $l$-th derivative $\mathcal{F}^{(l)}(a, b, c)$ of $\mathcal{F}(a, b, c)$ with respect to
$s$ (Lemma 7, `single.tex:577–586`, and Appendix IV, Eq. (68)). -/
def rfInterfFDeriv (m : ℕ) (Ω s α_r a b c : ℝ) (l : ℕ) : ℝ :=
  if l = 0 then rfInterfF m Ω s α_r a b c
  else (2 / (((m : ℝ) + a) * α_r)) *
    (b ^ (((m : ℝ) + a) * α_r / 2) * rfInterfDeltaDeriv m Ω s α_r a b l -
     c ^ (((m : ℝ) + a) * α_r / 2) * rfInterfDeltaDeriv m Ω s α_r a c l)

/-- Definitional unfolding of `rfInterfFDeriv`. -/
theorem rfInterfFDeriv_def (m : ℕ) (Ω s α_r a b c : ℝ) (l : ℕ) :
    rfInterfFDeriv m Ω s α_r a b c l =
      if l = 0 then rfInterfF m Ω s α_r a b c
      else (2 / (((m : ℝ) + a) * α_r)) *
        (b ^ (((m : ℝ) + a) * α_r / 2) * rfInterfDeltaDeriv m Ω s α_r a b l -
         c ^ (((m : ℝ) + a) * α_r / 2) * rfInterfDeltaDeriv m Ω s α_r a c l) := by rfl

/-- $n$-th derivative $\mathcal{A}^{(n)}(s, d_{kj})$ ($n > 0$) of $\mathcal{A}(s, d_{kj})$ with
respect to $s$ via the general Leibniz rule (Lemma 7, Eq. (38)). -/
def rfInterfExponentDeriv (lam_CH : ℝ) (m : ℕ) (Ω s α_r D_min D_max d_kj : ℝ) (n : ℕ) : ℝ :=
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
         (D_max ^ 2 - d_kj ^ 2) * rfInterfFDeriv m Ω s α_r (2 / α_r) dMax dG2 l)

/-- Definitional unfolding of `rfInterfExponentDeriv`. -/
theorem rfInterfExponentDeriv_def (lam_CH : ℝ) (m : ℕ) (Ω s α_r D_min D_max d_kj : ℝ) (n : ℕ) :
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
             (D_max ^ 2 - d_kj ^ 2) * rfInterfFDeriv m Ω s α_r (2 / α_r) dMax dG2 l) := by rfl

/-- Repaired Bell-polynomial factor $\mathbbm{1}\{k = 0\} + \mathbbm{1}\{k > 0\}
\sum_{n=1}^k B_{k,n}(\mathcal{A}^{(1)}(s, d_{kj}), \dots, \mathcal{A}^{(k-n+1)}(s, d_{kj}))$
for the $k$-th derivative of $\exp(\mathcal{A}(s, d_{kj}))$ (Lemma 6, Eqs. (35)–(37)). -/
def rfBellFactor (lam_CH : ℝ) (m : ℕ) (Ω s α_r D_min D_max d_kj : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1
  else ∑ n ∈ Finset.Icc 1 k,
    expPartialBellPoly k n (rfInterfExponentDeriv lam_CH m Ω s α_r D_min D_max d_kj)

/-- Literal Bell-polynomial factor $1 + \mathbbm{1}\{k > 0\} \sum_{n=1}^k B_{k,n}(\dots)$
printed in Lemma 6, Eq. (35), Theorem 4, Eq. (39), and Theorem 5, Eq. (44). -/
def rfBellFactorWritten (lam_CH : ℝ) (m : ℕ) (Ω s α_r D_min D_max d_kj : ℝ) (k : ℕ) : ℝ :=
  1 + if 0 < k then ∑ n ∈ Finset.Icc 1 k,
    expPartialBellPoly k n (rfInterfExponentDeriv lam_CH m Ω s α_r D_min D_max d_kj)
  else 0

/-- Definitional unfolding of `rfBellFactor`. -/
theorem rfBellFactor_def (lam_CH : ℝ) (m : ℕ) (Ω s α_r D_min D_max d_kj : ℝ) (k : ℕ) :
    rfBellFactor lam_CH m Ω s α_r D_min D_max d_kj k =
      if k = 0 then 1
      else ∑ n ∈ Finset.Icc 1 k,
        expPartialBellPoly k n (rfInterfExponentDeriv lam_CH m Ω s α_r D_min D_max d_kj) := by rfl

/-- Definitional unfolding of `rfBellFactorWritten`. -/
theorem rfBellFactorWritten_def (lam_CH : ℝ) (m : ℕ) (Ω s α_r D_min D_max d_kj : ℝ) (k : ℕ) :
    rfBellFactorWritten lam_CH m Ω s α_r D_min D_max d_kj k =
      1 + if 0 < k then ∑ n ∈ Finset.Icc 1 k,
        expPartialBellPoly k n (rfInterfExponentDeriv lam_CH m Ω s α_r D_min D_max d_kj)
      else 0 := by rfl

/-- Exact radial-integral RF coverage probability in the interference-dominated case
(Theorem 4 proof, Eq. (40), with repaired `rfBellFactor`). -/
def rfInterfDomCovProbExact (lam_CH : ℝ) (m : ℕ) (Ω α_r D D_min D_max γ_th : ℝ) : ℝ :=
  ∑ i ∈ Finset.range m,
    let mi := m - i - 1
    (-(m : ℝ) * γ_th / Ω) ^ mi * (1 / (mi.factorial : ℝ)) * (3 / D ^ 3) *
      ∫ x in (0 : ℝ)..D,
        let s := (m : ℝ) * γ_th * x ^ α_r / Ω
        x ^ (α_r * (mi : ℝ) + 2) *
          Real.exp (rfInterfExponent lam_CH m Ω s α_r D_min D_max x) *
          rfBellFactor lam_CH m Ω s α_r D_min D_max x mi

/-- Definitional unfolding of `rfInterfDomCovProbExact`. -/
theorem rfInterfDomCovProbExact_def (lam_CH : ℝ) (m : ℕ) (Ω α_r D D_min D_max γ_th : ℝ) :
    rfInterfDomCovProbExact lam_CH m Ω α_r D D_min D_max γ_th =
      ∑ i ∈ Finset.range m,
        let mi := m - i - 1
        (-(m : ℝ) * γ_th / Ω) ^ mi * (1 / (mi.factorial : ℝ)) * (3 / D ^ 3) *
          ∫ x in (0 : ℝ)..D,
            let s := (m : ℝ) * γ_th * x ^ α_r / Ω
            x ^ (α_r * (mi : ℝ) + 2) *
              Real.exp (rfInterfExponent lam_CH m Ω s α_r D_min D_max x) *
              rfBellFactor lam_CH m Ω s α_r D_min D_max x mi := by rfl

/-- $M_r$-point Chebyshev–Gauss quadrature RF coverage probability in the interference-dominated
case (Theorem 4, Eq. (39), with repaired `rfBellFactor`). -/
def rfInterfDomCovProb (M_r : ℕ) (lam_CH : ℝ) (m : ℕ) (Ω α_r D D_min D_max γ_th : ℝ) : ℝ :=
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
            rfBellFactor lam_CH m Ω sp α_r D_min D_max bp mi

/-- Definitional unfolding of `rfInterfDomCovProb`. -/
theorem rfInterfDomCovProb_def (M_r : ℕ) (lam_CH : ℝ) (m : ℕ) (Ω α_r D D_min D_max γ_th : ℝ) :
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
                rfBellFactor lam_CH m Ω sp α_r D_min D_max bp mi := by rfl

/-- Exact radial-integral RF coverage probability in the interference-and-noise case
(Theorem 5 proof, Eq. (45), with repaired `rfBellFactor`). -/
def rfInterfNoiseCovProbExact (lam_CH : ℝ) (m : ℕ)
    (Ω P_R ρ N_R α_r D D_min D_max γ_th : ℝ) : ℝ :=
  ∑ i ∈ Finset.range m,
    let mi := m - i - 1
    ((m : ℝ) * γ_th / Ω) ^ mi * (1 / (mi.factorial : ℝ)) * (3 / D ^ 3) *
      ∫ x in (0 : ℝ)..D,
        let s := (m : ℝ) * γ_th * x ^ α_r / Ω
        x ^ (α_r * (mi : ℝ) + 2) *
          Real.exp (-(m : ℝ) * γ_th * x ^ α_r * ρ * N_R / (Ω * P_R) +
            rfInterfExponent lam_CH m Ω s α_r D_min D_max x) *
          ∑ u ∈ Finset.range (mi + 1),
            (mi.choose u : ℝ) * (ρ * N_R / P_R) ^ (mi - u) * (-1 : ℝ) ^ u *
              rfBellFactor lam_CH m Ω s α_r D_min D_max x u

/-- Definitional unfolding of `rfInterfNoiseCovProbExact`. -/
theorem rfInterfNoiseCovProbExact_def (lam_CH : ℝ) (m : ℕ)
    (Ω P_R ρ N_R α_r D D_min D_max γ_th : ℝ) :
    rfInterfNoiseCovProbExact lam_CH m Ω P_R ρ N_R α_r D D_min D_max γ_th =
      ∑ i ∈ Finset.range m,
        let mi := m - i - 1
        ((m : ℝ) * γ_th / Ω) ^ mi * (1 / (mi.factorial : ℝ)) * (3 / D ^ 3) *
          ∫ x in (0 : ℝ)..D,
            let s := (m : ℝ) * γ_th * x ^ α_r / Ω
            x ^ (α_r * (mi : ℝ) + 2) *
              Real.exp (-(m : ℝ) * γ_th * x ^ α_r * ρ * N_R / (Ω * P_R) +
                rfInterfExponent lam_CH m Ω s α_r D_min D_max x) *
              ∑ u ∈ Finset.range (mi + 1),
                (mi.choose u : ℝ) * (ρ * N_R / P_R) ^ (mi - u) * (-1 : ℝ) ^ u *
                  rfBellFactor lam_CH m Ω s α_r D_min D_max x u := by rfl

/-- $M_r$-point Chebyshev–Gauss quadrature RF coverage probability in the interference-and-noise
case (Theorem 5, Eq. (44), with repaired `rfBellFactor`). -/
def rfInterfNoiseCovProb (M_r : ℕ) (lam_CH : ℝ) (m : ℕ)
    (Ω P_R ρ N_R α_r D D_min D_max γ_th : ℝ) : ℝ :=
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
                rfBellFactor lam_CH m Ω sp α_r D_min D_max bp u

/-- Definitional unfolding of `rfInterfNoiseCovProb`. -/
theorem rfInterfNoiseCovProb_def (M_r : ℕ) (lam_CH : ℝ) (m : ℕ)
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
                    rfBellFactor lam_CH m Ω sp α_r D_min D_max bp u := by rfl

/-- End-to-end outage probability $P_{\mathrm{out},\mathrm{e2e}}(\gamma_{\rm th}) =
1 - P_{\mathrm{cov},\mathrm{SCH}_k}(\gamma_{\rm th}) P_{\mathrm{cov},kj}(\gamma_{\rm th})$
under decode-and-forward relaying (Section V, Corollary 3, Eq. (46)). -/
def e2eOutageProb (pCovFso pCovRf : ℝ) : ℝ :=
  1 - pCovFso * pCovRf

/-- Definitional unfolding of `e2eOutageProb`. -/
@[simp, grind =]
theorem e2eOutageProb_def (pCovFso pCovRf : ℝ) :
    e2eOutageProb pCovFso pCovRf = 1 - pCovFso * pCovRf := by rfl

end Papers.arxiv_2010_12875
