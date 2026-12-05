module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amjad Hussain, Naqash Sarfraz, Ferit
   Gürbüz, "Sharp Weak Bounds for p-adic Hardy operators on p-adic Linear Spaces",
   arXiv:2002.08045v1, https://arxiv.org/abs/2002.08045v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.LorentzSpace
public import PaperLib.NumberTheory.Padics.HaarVolume
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Definitions and Function Spaces for $p$-adic Hardy Operators (`arXiv:2002.08045v1`)

Formalizes Section 1 of Amjad Hussain, Naqash Sarfraz, and Ferit Gürbüz,
*Sharp Weak Bounds for $p$-adic Hardy operators on $p$-adic Linear Spaces* (`arXiv:2002.08045v1`):

1. **Weighted $p$-adic weak Lebesgue spaces** (`weightedPadicMeasure`, `weightedWeakLpENorm`,
   `MemWeightedWeakLp`): weak-$L^q(w, \mathbb{Q}_p^n)$ quasinorm via `MeasureTheory.eLorentzNorm`
   and its distribution-function supremum characterization.
2. **$p$-adic central Morrey spaces** (`padicCentralMorreyENorm`, `MemPadicCentralMorrey`,
   Definition 1.1): $\dot{B}^{q,\lambda}(\mathbb{Q}_p^n)$ ($1 \le q < \infty$,
   $-1/q \le \lambda < 0$), its identification with $L^q(\mathbb{Q}_p^n)$ at $\lambda = -1/q$,
   and triviality ($\dot{B}^{q,\lambda}(\mathbb{Q}_p^n) = \{0\}$ a.e.) when $\lambda < -1/q$.
3. **$p$-adic weak central Morrey spaces** (`padicWeakCentralMorreyENorm`,
   `MemPadicWeakCentralMorrey`, Definition 1.2): $W\dot{B}^{q,\lambda}(\mathbb{Q}_p^n)$, its
   identification with $L^{q,\infty}(\mathbb{Q}_p^n)$ at $\lambda = -1/q$, and the continuous
   embedding $\dot{B}^{q,\lambda}(\mathbb{Q}_p^n) \subseteq W\dot{B}^{q,\lambda}(\mathbb{Q}_p^n)$.
4. **$p$-adic fractional Hardy and Hardy operators** (`padicFractionalHardyOp`, `padicHardyOp`)
   and the extremal unit-ball indicator test function (`unitBallIndicator`).

## Main declarations

- `Papers.arxiv_2002_08045.weightedPadicMeasure`, `Papers.arxiv_2002_08045.weightedWeakLpENorm`,
  `Papers.arxiv_2002_08045.MemWeightedWeakLp`,
  `Papers.arxiv_2002_08045.weightedWeakLpENorm_eq_iSup`.
- `Papers.arxiv_2002_08045.padicCentralMorreyBallTerm`,
  `Papers.arxiv_2002_08045.padicCentralMorreyENorm`,
  `Papers.arxiv_2002_08045.MemPadicCentralMorrey`,
  `Papers.arxiv_2002_08045.padicCentralMorreyENorm_neg_inv_eq_eLpNorm`,
  `Papers.arxiv_2002_08045.ae_eq_zero_of_padicCentralMorreyENorm_lt_top_of_lt`.
- `Papers.arxiv_2002_08045.padicWeakCentralMorreyBallTerm`,
  `Papers.arxiv_2002_08045.padicWeakCentralMorreyENorm`,
  `Papers.arxiv_2002_08045.MemPadicWeakCentralMorrey`,
  `Papers.arxiv_2002_08045.padicWeakCentralMorreyENorm_neg_inv_eq_weakLp`,
  `Papers.arxiv_2002_08045.padicWeakCentralMorreyENorm_le_centralMorreyENorm`.
- `Papers.arxiv_2002_08045.padicFractionalHardyOp`, `Papers.arxiv_2002_08045.padicHardyOp`,
  `Papers.arxiv_2002_08045.unitBallIndicator`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2002.08045v1`, Section 1, lines 36–107):
- Section 1, lines 67–73: `weightedPadicMeasure`, `weightedWeakLpENorm`, `MemWeightedWeakLp`,
  `weightedWeakLpENorm_eq_iSup`, `weakLpENorm_eq_weightedWeakLpENorm_one`.
- Section 1, Definition 1.1 (lines 74–78): `padicCentralMorreyBallTerm`, `padicCentralMorreyENorm`,
  `MemPadicCentralMorrey`, `padicCentralMorreyENorm_neg_inv_eq_eLpNorm`,
  `ae_eq_zero_of_padicCentralMorreyENorm_lt_top_of_lt`.
- Section 1, Definition 1.2 (lines 79–86): `padicWeakCentralMorreyBallTerm`,
  `padicWeakCentralMorreyENorm`, `MemPadicWeakCentralMorrey`,
  `padicWeakCentralMorreyENorm_neg_inv_eq_weakLp`,
  `padicWeakCentralMorreyENorm_le_centralMorreyENorm`, `MemPadicCentralMorrey.toWeak`.
- Section 1, lines 100–102: `padicFractionalHardyOp`, `padicHardyOp`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2002_08045

section WeightedWeakLp

variable (p n : ℕ) [hp : Fact (Nat.Prime p)]
  [MeasurableSpace (Fin n → ℚ_[p])] [BorelSpace (Fin n → ℚ_[p])]

/-- The weighted $p$-adic measure $w(\mathbf{x})\,d\mathbf{x}$ on $\mathbb{Q}_p^n$ obtained by
weighting the normalized $p$-adic Haar measure by a nonnegative weight
$w : \mathbb{Q}_p^n \to \mathbb{R}$. -/
@[expose] noncomputable def weightedPadicMeasure (w : (Fin n → ℚ_[p]) → ℝ) :
    Measure (Fin n → ℚ_[p]) :=
  (Padic.padicHaarMeasure p n).withDensity (fun x ↦ ENNReal.ofReal (w x))

/-- The weighted $p$-adic weak Lebesgue functional $\|f\|_{L^{q,\infty}(w,\mathbb{Q}_p^n)} :
\mathbb{R}_{\ge 0\infty}$ realized as the Lorentz `(q, ∞)` quasinorm with respect to
`weightedPadicMeasure p n w`. -/
@[expose] noncomputable def weightedWeakLpENorm {E : Type*} [ENorm E]
    (f : (Fin n → ℚ_[p]) → E) (q : ℝ) (w : (Fin n → ℚ_[p]) → ℝ) : ℝ≥0∞ :=
  eLorentzNorm f (ENNReal.ofReal q) ∞ (weightedPadicMeasure p n w)

/-- Membership in the weighted $p$-adic weak Lebesgue space $L^{q,\infty}(w;\mathbb{Q}_p^n)$. -/
@[expose] def MemWeightedWeakLp {E : Type*} [TopologicalSpace E] [ENorm E]
    (f : (Fin n → ℚ_[p]) → E) (q : ℝ) (w : (Fin n → ℚ_[p]) → ℝ) : Prop :=
  MemLorentz f (ENNReal.ofReal q) ∞ (weightedPadicMeasure p n w)

theorem weightedWeakLpENorm_def {E : Type*} [ENorm E]
    (f : (Fin n → ℚ_[p]) → E) (q : ℝ) (w : (Fin n → ℚ_[p]) → ℝ) :
    weightedWeakLpENorm p n f q w =
      eLorentzNorm f (ENNReal.ofReal q) ∞ (weightedPadicMeasure p n w) :=
  rfl

@[simp]
theorem memWeightedWeakLp_iff {E : Type*} [TopologicalSpace E] [ENorm E]
    {f : (Fin n → ℚ_[p]) → E} {q : ℝ} {w : (Fin n → ℚ_[p]) → ℝ} :
    MemWeightedWeakLp p n f q w ↔
      AEStronglyMeasurable f (weightedPadicMeasure p n w) ∧
        weightedWeakLpENorm p n f q w < ∞ :=
  MeasureTheory.memLorentz_iff

/-- Distribution-function supremum formula for `weightedWeakLpENorm` when `0 < q`:
$\|f\|_{L^{q,\infty}(w,\mathbb{Q}_p^n)} = \sup_{t > 0} t \cdot w(\{x : \|f(x)\| > t\})^{1/q}$. -/
theorem weightedWeakLpENorm_eq_iSup {E : Type*} [NormedAddCommGroup E]
    (f : (Fin n → ℚ_[p]) → E) {q : ℝ} (hq : 0 < q) (w : (Fin n → ℚ_[p]) → ℝ) :
    weightedWeakLpENorm p n f q w =
      ⨆ t ∈ Ioi (0 : ℝ), ENNReal.ofReal t *
        (weightedPadicMeasure p n w {x | t < ‖f x‖}) ^ (1 / q) := by
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hqtop : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  rw [weightedWeakLpENorm_def, eLorentzNorm_top_right_eq_iSup_meas_lt f hq0 hqtop]
  have hexp : ((ENNReal.ofReal q)⁻¹).toReal = 1 / q := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hq.le, one_div]
  rw [hexp]
  refine iSup_congr fun t ↦ iSup_congr fun ht ↦ ?_
  refine congrArg (fun S ↦ ENNReal.ofReal t * (weightedPadicMeasure p n w S) ^ (1 / q)) ?_
  ext x
  simp only [mem_ofPred_eq]
  rw [← ofReal_norm]
  exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_of_lt ht)

/-- When $w \equiv 1$, `weightedPadicMeasure` reduces to the unweighted $p$-adic Haar measure,
so `weightedWeakLpENorm p n f q 1` reduces to $L^{q,\infty}(\mathbb{Q}_p^n)$. -/
theorem weakLpENorm_eq_weightedWeakLpENorm_one {E : Type*} [ENorm E]
    (f : (Fin n → ℚ_[p]) → E) (q : ℝ) :
    eLorentzNorm f (ENNReal.ofReal q) ∞ (Padic.padicHaarMeasure p n) =
      weightedWeakLpENorm p n f q 1 := by
  simp [weightedWeakLpENorm, weightedPadicMeasure]

end WeightedWeakLp

section CentralMorrey

variable (p n : ℕ) [hp : Fact (Nat.Prime p)]
  [MeasurableSpace (Fin n → ℚ_[p])] [BorelSpace (Fin n → ℚ_[p])]

private lemma prime_one_lt_real : (1 : ℝ) < (p : ℝ) := by
  exact_mod_cast hp.out.one_lt

private lemma prime_pos_real : (0 : ℝ) < (p : ℝ) :=
  zero_lt_one.trans (prime_one_lt_real p)

private lemma setLIntegral_closedBall_iUnion_eq {g : (Fin n → ℚ_[p]) → ℝ≥0∞}
    (hg : Measurable g) (μ : Measure (Fin n → ℚ_[p])) :
    (⨆ m : ℕ, ∫⁻ x in closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ (m : ℤ)), g x ∂μ) =
      ∫⁻ x, g x ∂μ := by
  have hunion : (⋃ m : ℕ, closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ (m : ℤ))) = univ := by
    ext x
    simp only [mem_iUnion, mem_closedBall, dist_zero_right, mem_univ, iff_true]
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ‖x‖ (prime_one_lt_real p)
    exact ⟨m, by simpa using hm.le⟩
  have hmono : Monotone fun m : ℕ ↦
      ∫⁻ x in closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ (m : ℤ)), g x ∂μ := by
    intro a b hab
    exact lintegral_mono_set (closedBall_subset_closedBall
      ((zpow_le_zpow_iff_right₀ (prime_one_lt_real p)).mpr (Int.ofNat_le.mpr hab)))
  have hconv : Tendsto (fun m : ℕ ↦
      ∫⁻ x in closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ (m : ℤ)), g x ∂μ) atTop
      (𝓝 (∫⁻ x, g x ∂μ)) := by
    have hind : ∀ m : ℕ, ∫⁻ x in closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ (m : ℤ)), g x ∂μ =
        ∫⁻ x, (closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ (m : ℤ))).indicator g x ∂μ :=
      fun m ↦ (lintegral_indicator measurableSet_closedBall g).symm
    simp_rw [hind]
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun _ ↦ (hg.indicator measurableSet_closedBall).aemeasurable)
      (Filter.Eventually.of_forall fun x a b hab ↦ indicator_le_indicator_of_subset
        (closedBall_subset_closedBall
          ((zpow_le_zpow_iff_right₀ (prime_one_lt_real p)).mpr (Int.ofNat_le.mpr hab)))
        (fun _ ↦ zero_le) x)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have hx : x ∈ ⋃ m : ℕ, closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ (m : ℤ)) := by
      rw [hunion]; exact mem_univ x
    obtain ⟨m₀, hm₀⟩ := mem_iUnion.mp hx
    refine tendsto_atTop_of_eventually_const (i₀ := m₀) fun m hm ↦ ?_
    have hmem : x ∈ closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ (m : ℤ)) :=
      closedBall_subset_closedBall
        ((zpow_le_zpow_iff_right₀ (prime_one_lt_real p)).mpr (Int.ofNat_le.mpr hm)) hm₀
    exact indicator_of_mem hmem g
  exact tendsto_nhds_unique (tendsto_atTop_iSup hmono) hconv

/-- The scaled $L^q$-average term on the closed ball $B_\gamma = \{x \in \mathbb{Q}_p^n :
\|x\| \le p^\gamma\}$ entering the central Morrey norm $\dot{B}^{q,\lambda}(\mathbb{Q}_p^n)$:
$\bigl(|B_\gamma|_H^{-(1 + \lambda q)} \int_{B_\gamma} \|f(x)\|^q \, dx\bigr)^{1/q}$. -/
@[expose] noncomputable def padicCentralMorreyBallTerm {E : Type*} [ENorm E]
    (f : (Fin n → ℚ_[p]) → E) (q lam : ℝ) (γ : ℤ) : ℝ≥0∞ :=
  (ENNReal.ofReal ((p : ℝ) ^ (-((n : ℝ) * (γ : ℝ) * (1 + lam * q)))) *
    ∫⁻ x in closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ), ‖f x‖ₑ ^ q
      ∂(Padic.padicHaarMeasure p n)) ^ (1 / q)

/-- The $p$-adic central Morrey functional $\|f\|_{\dot{B}^{q,\lambda}(\mathbb{Q}_p^n)} :
\mathbb{R}_{\ge 0\infty}$ (Definition 1.1 of `arXiv:2002.08045v1`). -/
@[expose] noncomputable def padicCentralMorreyENorm {E : Type*} [ENorm E]
    (f : (Fin n → ℚ_[p]) → E) (q lam : ℝ) : ℝ≥0∞ :=
  ⨆ γ : ℤ, padicCentralMorreyBallTerm p n f q lam γ

/-- Membership in the $p$-adic central Morrey space $\dot{B}^{q,\lambda}(\mathbb{Q}_p^n)$:
`AEStronglyMeasurable f μ` and `padicCentralMorreyENorm p n f q lam < ∞`. -/
@[expose] def MemPadicCentralMorrey {E : Type*} [TopologicalSpace E] [ENorm E]
    (f : (Fin n → ℚ_[p]) → E) (q lam : ℝ) : Prop :=
  AEStronglyMeasurable f (Padic.padicHaarMeasure p n) ∧
    padicCentralMorreyENorm p n f q lam < ∞

theorem padicCentralMorreyBallTerm_def {E : Type*} [ENorm E]
    (f : (Fin n → ℚ_[p]) → E) (q lam : ℝ) (γ : ℤ) :
    padicCentralMorreyBallTerm p n f q lam γ =
      (ENNReal.ofReal ((p : ℝ) ^ (-((n : ℝ) * (γ : ℝ) * (1 + lam * q)))) *
        ∫⁻ x in closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ), ‖f x‖ₑ ^ q
          ∂(Padic.padicHaarMeasure p n)) ^ (1 / q) :=
  rfl

theorem padicCentralMorreyENorm_def {E : Type*} [ENorm E]
    (f : (Fin n → ℚ_[p]) → E) (q lam : ℝ) :
    padicCentralMorreyENorm p n f q lam = ⨆ γ : ℤ, padicCentralMorreyBallTerm p n f q lam γ :=
  rfl

@[simp]
theorem memPadicCentralMorrey_iff {E : Type*} [TopologicalSpace E] [ENorm E]
    {f : (Fin n → ℚ_[p]) → E} {q lam : ℝ} :
    MemPadicCentralMorrey p n f q lam ↔
      AEStronglyMeasurable f (Padic.padicHaarMeasure p n) ∧
        padicCentralMorreyENorm p n f q lam < ∞ :=
  Iff.rfl

theorem padicCentralMorreyBallTerm_le {E : Type*} [ENorm E]
    (f : (Fin n → ℚ_[p]) → E) (q lam : ℝ) (γ : ℤ) :
    padicCentralMorreyBallTerm p n f q lam γ ≤ padicCentralMorreyENorm p n f q lam :=
  le_iSup (padicCentralMorreyBallTerm p n f q lam) γ

/-- Every function $f \in \dot{B}^{q,\lambda}(\mathbb{Q}_p^n)$ ($0 < q < \infty$) belongs locally to
$L^q(B_\gamma)$ on every closed ball $B_\gamma$. -/
theorem MemPadicCentralMorrey.memLp_closedBall {E : Type*} [TopologicalSpace E]
    [ContinuousENorm E] {f : (Fin n → ℚ_[p]) → E} {q lam : ℝ} (hq : 0 < q)
    (hf : MemPadicCentralMorrey p n f q lam) (γ : ℤ) :
    MemLp f (ENNReal.ofReal q)
      ((Padic.padicHaarMeasure p n).restrict (closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ))) := by
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq).ne'
    ENNReal.ofReal_ne_top hf.1.restrict, ENNReal.toReal_ofReal hq.le]
  have hterm : padicCentralMorreyBallTerm p n f q lam γ < ∞ :=
    (padicCentralMorreyBallTerm_le p n f q lam γ).trans_lt hf.2
  rw [padicCentralMorreyBallTerm_def] at hterm
  have hbase : ENNReal.ofReal ((p : ℝ) ^ (-((n : ℝ) * (γ : ℝ) * (1 + lam * q)))) *
      ∫⁻ x in closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ), ‖f x‖ₑ ^ q
        ∂(Padic.padicHaarMeasure p n) < ∞ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hq)] at hterm
    exact lt_irrefl ∞ hterm
  have hscale_pos : 0 < ENNReal.ofReal ((p : ℝ) ^ (-((n : ℝ) * (γ : ℝ) * (1 + lam * q)))) :=
    ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (prime_pos_real p) _)
  have hint_lt : ∫⁻ x in closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ), ‖f x‖ₑ ^ q
      ∂(Padic.padicHaarMeasure p n) < ∞ := by
    by_contra hint_top
    rw [not_lt, top_le_iff] at hint_top
    rw [hint_top, ENNReal.mul_top hscale_pos.ne'] at hbase
    exact lt_irrefl ∞ hbase
  exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq.le) hint_lt.ne

/-- At the endpoint $\lambda = -1/q$ ($0 < q$), the central Morrey functional coincides with the
global $L^q(\mathbb{Q}_p^n)$ seminorm: $\dot{B}^{q,-1/q}(\mathbb{Q}_p^n) = L^q(\mathbb{Q}_p^n)$.
-/
theorem padicCentralMorreyENorm_neg_inv_eq_eLpNorm {E : Type*} [TopologicalSpace E]
    [ContinuousENorm E] {f : (Fin n → ℚ_[p]) → E}
    (hf : AEStronglyMeasurable f (Padic.padicHaarMeasure p n)) {q : ℝ} (hq : 0 < q) :
    padicCentralMorreyENorm p n f q (-(1 / q)) =
      eLpNorm f (ENNReal.ofReal q) (Padic.padicHaarMeasure p n) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq).ne'
    ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hq.le]
  have hterm : ∀ γ : ℤ, padicCentralMorreyBallTerm p n f q (-(1 / q)) γ =
      (∫⁻ x in closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ), ‖f x‖ₑ ^ q
        ∂(Padic.padicHaarMeasure p n)) ^ (1 / q) := by
    intro γ
    have hexp : 1 + -(1 / q) * q = 0 := by
      have : (1 / q) * q = 1 := one_div_mul_cancel hq.ne'
      linarith
    rw [padicCentralMorreyBallTerm_def, hexp, mul_zero, neg_zero, Real.rpow_zero,
      ENNReal.ofReal_one, one_mul]
  simp_rw [padicCentralMorreyENorm_def, hterm]
  have hsup_nat : (⨆ m : ℕ, ∫⁻ x in closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ (m : ℤ)),
      ‖f x‖ₑ ^ q ∂(Padic.padicHaarMeasure p n)) =
      ∫⁻ x, ‖f x‖ₑ ^ q ∂(Padic.padicHaarMeasure p n) := by
    let g := hf.eNorm.mk (‖f ·‖ₑ)
    have hcongr_ball : ∀ γ : ℤ,
        ∫⁻ x in closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ), ‖f x‖ₑ ^ q
          ∂(Padic.padicHaarMeasure p n) =
        ∫⁻ x in closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ), g x ^ q
          ∂(Padic.padicHaarMeasure p n) := by
      intro γ
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hf.eNorm.ae_eq_mk] with x hx
      exact congrArg (· ^ q) hx
    have hcongr_tot : ∫⁻ x, ‖f x‖ₑ ^ q ∂(Padic.padicHaarMeasure p n) =
        ∫⁻ x, g x ^ q ∂(Padic.padicHaarMeasure p n) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hf.eNorm.ae_eq_mk] with x hx
      exact congrArg (· ^ q) hx
    simp_rw [hcongr_ball, hcongr_tot]
    exact setLIntegral_closedBall_iUnion_eq p n
      (hf.eNorm.measurable_mk.pow_const q) (Padic.padicHaarMeasure p n)
  have hsup_int : (⨆ γ : ℤ, ∫⁻ x in closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ),
      ‖f x‖ₑ ^ q ∂(Padic.padicHaarMeasure p n)) =
      ∫⁻ x, ‖f x‖ₑ ^ q ∂(Padic.padicHaarMeasure p n) := by
    refine le_antisymm ?_ ?_
    · exact iSup_le fun γ ↦ setLIntegral_le_lintegral _ _
    · rw [← hsup_nat]
      exact iSup_le fun m ↦ le_iSup (fun γ : ℤ ↦
        ∫⁻ x in closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ), ‖f x‖ₑ ^ q
          ∂(Padic.padicHaarMeasure p n)) (m : ℤ)
  refine le_antisymm ?_ ?_
  · refine iSup_le fun γ ↦ ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _)
      (one_div_nonneg.mpr hq.le)
  · rw [← hsup_int]
    refine ENNReal.le_of_forall_pos_nnreal_lt fun r hr hlt ↦ ?_
    have hlt' : (r : ℝ≥0∞) ^ q < ⨆ γ : ℤ,
        ∫⁻ x in closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ), ‖f x‖ₑ ^ q
          ∂(Padic.padicHaarMeasure p n) := by
      have hr_eq : ((r : ℝ≥0∞) ^ q) ^ (1 / q) = (r : ℝ≥0∞) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]
      rw [← hr_eq] at hlt
      by_contra hle
      rw [not_lt] at hle
      exact not_lt.mpr (ENNReal.rpow_le_rpow hle (one_div_nonneg.mpr hq.le)) hlt
    obtain ⟨γ, hγ⟩ := lt_iSup_iff.mp hlt'
    refine le_of_lt (lt_of_lt_of_le ?_ (le_iSup (fun γ : ℤ ↦
      (∫⁻ x in closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ), ‖f x‖ₑ ^ q
        ∂(Padic.padicHaarMeasure p n)) ^ (1 / q)) γ))
    have hr_eq : ((r : ℝ≥0∞) ^ q) ^ (1 / q) = (r : ℝ≥0∞) := by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]
    rw [← hr_eq]
    exact ENNReal.rpow_lt_rpow hγ (one_div_pos.mpr hq)

/-- Section 1, Definition 1.1 remark (`main.tex:77`): when $\lambda < -1/q$ ($0 < q$, $n \ge 1$),
every function $f \in \dot{B}^{q,\lambda}(\mathbb{Q}_p^n)$ satisfies $f = 0$ almost everywhere on
$\mathbb{Q}_p^n$. -/
theorem ae_eq_zero_of_padicCentralMorreyENorm_lt_top_of_lt [NeZero n] {E : Type*}
    [NormedAddCommGroup E] {f : (Fin n → ℚ_[p]) → E}
    (hf : AEStronglyMeasurable f (Padic.padicHaarMeasure p n)) {q lam : ℝ} (hq : 0 < q)
    (hlam : lam < -(1 / q)) (hfin : padicCentralMorreyENorm p n f q lam < ∞) :
    f =ᵐ[Padic.padicHaarMeasure p n] 0 := by
  have h1lq : 1 + lam * q < 0 := by
    have : lam * q < -(1 / q) * q := mul_lt_mul_of_pos_right hlam hq
    have hq1 : (1 / q) * q = 1 := one_div_mul_cancel hq.ne'
    linarith
  let M : ℝ := (padicCentralMorreyENorm p n f q lam).toReal + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  have hnorm_le : padicCentralMorreyENorm p n f q lam ≤ ENNReal.ofReal M := by
    calc padicCentralMorreyENorm p n f q lam
        = ENNReal.ofReal (padicCentralMorreyENorm p n f q lam).toReal :=
          (ENNReal.ofReal_toReal hfin.ne).symm
      _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal (by linarith [show (0 : ℝ) ≤ 1 by norm_num])
  have hbound : ∀ m : ℕ,
      ∫⁻ x in closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ (m : ℤ)), ‖f x‖ₑ ^ q
        ∂(Padic.padicHaarMeasure p n) ≤
      ENNReal.ofReal (M ^ q * ((p : ℝ) ^ ((n : ℝ) * (1 + lam * q))) ^ m) := by
    intro m
    let γ : ℤ := (m : ℤ)
    have hterm_le : padicCentralMorreyBallTerm p n f q lam γ ≤ ENNReal.ofReal M :=
      (padicCentralMorreyBallTerm_le p n f q lam γ).trans hnorm_le
    rw [padicCentralMorreyBallTerm_def] at hterm_le
    have hpow_le : ENNReal.ofReal ((p : ℝ) ^ (-((n : ℝ) * (γ : ℝ) * (1 + lam * q)))) *
        ∫⁻ x in closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ), ‖f x‖ₑ ^ q
          ∂(Padic.padicHaarMeasure p n) ≤ ENNReal.ofReal (M ^ q) := by
      have h1 : ((ENNReal.ofReal ((p : ℝ) ^ (-((n : ℝ) * (γ : ℝ) * (1 + lam * q)))) *
          ∫⁻ x in closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ), ‖f x‖ₑ ^ q
            ∂(Padic.padicHaarMeasure p n)) ^ (1 / q)) ^ q ≤ (ENNReal.ofReal M) ^ q :=
        ENNReal.rpow_le_rpow hterm_le hq.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_pos hM_pos] at h1
      exact h1
    have hscale_pos : 0 < ENNReal.ofReal ((p : ℝ) ^ (-((n : ℝ) * (γ : ℝ) * (1 + lam * q)))) :=
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (prime_pos_real p) _)
    rw [← ENNReal.mul_le_mul_iff_left hscale_pos.ne' ENNReal.ofReal_ne_top]
    have hcomm : (∫⁻ x in closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ (m : ℤ)), ‖f x‖ₑ ^ q
          ∂(Padic.padicHaarMeasure p n)) *
        ENNReal.ofReal ((p : ℝ) ^ (-((n : ℝ) * (γ : ℝ) * (1 + lam * q)))) =
        ENNReal.ofReal ((p : ℝ) ^ (-((n : ℝ) * (γ : ℝ) * (1 + lam * q)))) *
          ∫⁻ x in closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ), ‖f x‖ₑ ^ q
            ∂(Padic.padicHaarMeasure p n) :=
      mul_comm _ _
    rw [hcomm, mul_comm (ENNReal.ofReal (M ^ q * _))]
    refine hpow_le.trans_eq ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (prime_pos_real p).le _)]
    congr 1
    rw [← Real.rpow_natCast ((p : ℝ) ^ ((n : ℝ) * (1 + lam * q))),
      ← Real.rpow_mul (prime_pos_real p).le, mul_left_comm,
      ← Real.rpow_add (prime_pos_real p)]
    have hγm : (γ : ℝ) = (m : ℝ) := by simp [γ]
    rw [hγm]
    ring_nf
    simp
  have hr_lt_one : (p : ℝ) ^ ((n : ℝ) * (1 + lam * q)) < 1 := by
    refine Real.rpow_lt_one_of_one_lt_of_neg (prime_one_lt_real p) ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    nlinarith
  have hlim_real : Tendsto (fun m : ℕ ↦
      M ^ q * ((p : ℝ) ^ ((n : ℝ) * (1 + lam * q))) ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (Real.rpow_nonneg (prime_pos_real p).le _) hr_lt_one).const_mul (M ^ q)
  have hlim_enn : Tendsto (fun m : ℕ ↦
      ENNReal.ofReal (M ^ q * ((p : ℝ) ^ ((n : ℝ) * (1 + lam * q))) ^ m)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hlim_real
  have hlim_int : Tendsto (fun m : ℕ ↦
      ∫⁻ x in closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ (m : ℤ)), ‖f x‖ₑ ^ q
        ∂(Padic.padicHaarMeasure p n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_enn
      (fun _ ↦ zero_le) hbound
  have hmono : Monotone fun m : ℕ ↦
      ∫⁻ x in closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ (m : ℤ)), ‖f x‖ₑ ^ q
        ∂(Padic.padicHaarMeasure p n) := by
    intro a b hab
    exact lintegral_mono_set (closedBall_subset_closedBall
      ((zpow_le_zpow_iff_right₀ (prime_one_lt_real p)).mpr (Int.ofNat_le.mpr hab)))
  have hsup_zero : (⨆ m : ℕ,
      ∫⁻ x in closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ (m : ℤ)), ‖f x‖ₑ ^ q
        ∂(Padic.padicHaarMeasure p n)) = 0 :=
    tendsto_nhds_unique (tendsto_atTop_iSup hmono) hlim_int
  let g := hf.eNorm.mk (‖f ·‖ₑ)
  have hcongr_ball : ∀ m : ℕ,
      ∫⁻ x in closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ (m : ℤ)), ‖f x‖ₑ ^ q
        ∂(Padic.padicHaarMeasure p n) =
      ∫⁻ x in closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ (m : ℤ)), g x ^ q
        ∂(Padic.padicHaarMeasure p n) := by
    intro m
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hf.eNorm.ae_eq_mk] with x hx
    exact congrArg (· ^ q) hx
  simp_rw [hcongr_ball] at hsup_zero
  rw [setLIntegral_closedBall_iUnion_eq p n
    (hf.eNorm.measurable_mk.pow_const q) (Padic.padicHaarMeasure p n)] at hsup_zero
  rw [lintegral_eq_zero_iff (hf.eNorm.measurable_mk.pow_const q)] at hsup_zero
  filter_upwards [hf.eNorm.ae_eq_mk, hsup_zero] with x hgx hzero
  have hgx0 : g x = 0 := by
    rcases ENNReal.rpow_eq_zero_iff.mp hzero with ⟨h0, _⟩ | ⟨_, hneg⟩
    · exact h0
    · linarith
  exact eNorm_eq_zero.mp (hgx.trans hgx0)

end CentralMorrey

section WeakCentralMorrey

variable (p n : ℕ) [hp : Fact (Nat.Prime p)]
  [MeasurableSpace (Fin n → ℚ_[p])] [BorelSpace (Fin n → ℚ_[p])]

/-- The scaled weak-$L^q(B_\gamma)$ term on the closed ball $B_\gamma$ entering the weak central
Morrey norm $W\dot{B}^{q,\lambda}(\mathbb{Q}_p^n)$:
$|B_\gamma|_H^{-\lambda - 1/q} \|f\|_{WL^q(B_\gamma)}$. -/
@[expose] noncomputable def padicWeakCentralMorreyBallTerm {E : Type*} [ENorm E]
    (f : (Fin n → ℚ_[p]) → E) (q lam : ℝ) (γ : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal ((p : ℝ) ^ (-((n : ℝ) * (γ : ℝ) * (lam + 1 / q)))) *
    eLorentzNorm f (ENNReal.ofReal q) ∞
      ((Padic.padicHaarMeasure p n).restrict (closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ)))

/-- The $p$-adic weak central Morrey functional $\|f\|_{W\dot{B}^{q,\lambda}(\mathbb{Q}_p^n)} :
\mathbb{R}_{\ge 0\infty}$ (Definition 1.2 of `arXiv:2002.08045v1`). -/
@[expose] noncomputable def padicWeakCentralMorreyENorm {E : Type*} [ENorm E]
    (f : (Fin n → ℚ_[p]) → E) (q lam : ℝ) : ℝ≥0∞ :=
  ⨆ γ : ℤ, padicWeakCentralMorreyBallTerm p n f q lam γ

/-- Membership in the $p$-adic weak central Morrey space $W\dot{B}^{q,\lambda}(\mathbb{Q}_p^n)$:
`AEStronglyMeasurable f μ` and `padicWeakCentralMorreyENorm p n f q lam < ∞`. -/
@[expose] def MemPadicWeakCentralMorrey {E : Type*} [TopologicalSpace E] [ENorm E]
    (f : (Fin n → ℚ_[p]) → E) (q lam : ℝ) : Prop :=
  AEStronglyMeasurable f (Padic.padicHaarMeasure p n) ∧
    padicWeakCentralMorreyENorm p n f q lam < ∞

theorem padicWeakCentralMorreyBallTerm_def {E : Type*} [ENorm E]
    (f : (Fin n → ℚ_[p]) → E) (q lam : ℝ) (γ : ℤ) :
    padicWeakCentralMorreyBallTerm p n f q lam γ =
      ENNReal.ofReal ((p : ℝ) ^ (-((n : ℝ) * (γ : ℝ) * (lam + 1 / q)))) *
        eLorentzNorm f (ENNReal.ofReal q) ∞
          ((Padic.padicHaarMeasure p n).restrict (closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ))) :=
  rfl

theorem padicWeakCentralMorreyENorm_def {E : Type*} [ENorm E]
    (f : (Fin n → ℚ_[p]) → E) (q lam : ℝ) :
    padicWeakCentralMorreyENorm p n f q lam =
      ⨆ γ : ℤ, padicWeakCentralMorreyBallTerm p n f q lam γ :=
  rfl

@[simp]
theorem memPadicWeakCentralMorrey_iff {E : Type*} [TopologicalSpace E] [ENorm E]
    {f : (Fin n → ℚ_[p]) → E} {q lam : ℝ} :
    MemPadicWeakCentralMorrey p n f q lam ↔
      AEStronglyMeasurable f (Padic.padicHaarMeasure p n) ∧
        padicWeakCentralMorreyENorm p n f q lam < ∞ :=
  Iff.rfl

theorem padicWeakCentralMorreyBallTerm_le {E : Type*} [ENorm E]
    (f : (Fin n → ℚ_[p]) → E) (q lam : ℝ) (γ : ℤ) :
    padicWeakCentralMorreyBallTerm p n f q lam γ ≤ padicWeakCentralMorreyENorm p n f q lam :=
  le_iSup (padicWeakCentralMorreyBallTerm p n f q lam) γ

/-- At the endpoint $\lambda = -1/q$ ($0 < q$), the weak central Morrey functional coincides with
the global weak-$L^q(\mathbb{Q}_p^n)$ functional:
$W\dot{B}^{q,-1/q}(\mathbb{Q}_p^n) = L^{q,\infty}(\mathbb{Q}_p^n)$. -/
theorem padicWeakCentralMorreyENorm_neg_inv_eq_weakLp {E : Type*} [NormedAddCommGroup E]
    (f : (Fin n → ℚ_[p]) → E) {q : ℝ} (hq : 0 < q) :
    padicWeakCentralMorreyENorm p n f q (-(1 / q)) =
      eLorentzNorm f (ENNReal.ofReal q) ∞ (Padic.padicHaarMeasure p n) := by
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hqtop : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  have hexp_inv : ((ENNReal.ofReal q)⁻¹).toReal = 1 / q := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hq.le, one_div]
  have hterm : ∀ γ : ℤ, padicWeakCentralMorreyBallTerm p n f q (-(1 / q)) γ =
      eLorentzNorm f (ENNReal.ofReal q) ∞
        ((Padic.padicHaarMeasure p n).restrict (closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ))) := by
    intro γ
    have h0 : -(1 / q) + 1 / q = 0 := neg_add_cancel _
    rw [padicWeakCentralMorreyBallTerm_def, h0, mul_zero, neg_zero, Real.rpow_zero,
      ENNReal.ofReal_one, one_mul]
  simp_rw [padicWeakCentralMorreyENorm_def, hterm,
    eLorentzNorm_top_right_eq_iSup_meas_lt f hq0 hqtop, hexp_inv]
  rw [iSup_comm]
  refine iSup_congr fun t ↦ ?_
  by_cases ht : 0 < t
  · have ht' : t ∈ Ioi (0 : ℝ) := ht
    simp only [iSup_pos ht']
    rw [← ENNReal.mul_iSup]
    refine congrArg (ENNReal.ofReal t * ·) ?_
    have hunion : (⋃ m : ℕ, closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ (m : ℤ))) = univ := by
      ext x
      simp only [mem_iUnion, mem_closedBall, dist_zero_right, mem_univ, iff_true]
      obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ‖x‖ (prime_one_lt_real p)
      exact ⟨m, by simpa using hm.le⟩
    have hmeas_sup : (⨆ γ : ℤ,
        (Padic.padicHaarMeasure p n).restrict (closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ))
          {x | ENNReal.ofReal t < ‖f x‖ₑ}) =
        Padic.padicHaarMeasure p n {x | ENNReal.ofReal t < ‖f x‖ₑ} := by
      refine le_antisymm ?_ ?_
      · exact iSup_le fun γ ↦ Measure.restrict_apply_le _ _
      · have hnat : Padic.padicHaarMeasure p n {x | ENNReal.ofReal t < ‖f x‖ₑ} =
            ⨆ m : ℕ, (Padic.padicHaarMeasure p n).restrict
              (closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ (m : ℤ)))
              {x | ENNReal.ofReal t < ‖f x‖ₑ} := by
          have hinter : (⋃ m : ℕ, {x | ENNReal.ofReal t < ‖f x‖ₑ} ∩
              closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ (m : ℤ))) =
              {x | ENNReal.ofReal t < ‖f x‖ₑ} := by
            rw [← inter_iUnion, hunion, inter_univ]
          have hmono' : Monotone fun m : ℕ ↦
              {x | ENNReal.ofReal t < ‖f x‖ₑ} ∩
                closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ (m : ℤ)) := by
            intro a b hab
            exact inter_subset_inter_right _ (closedBall_subset_closedBall
              ((zpow_le_zpow_iff_right₀ (prime_one_lt_real p)).mpr (Int.ofNat_le.mpr hab)))
          conv_lhs => rw [← hinter, hmono'.measure_iUnion]
          refine iSup_congr fun m ↦ ?_
          rw [Measure.restrict_apply' measurableSet_closedBall]
        rw [hnat]
        exact iSup_le fun m ↦ le_iSup (fun γ : ℤ ↦
          (Padic.padicHaarMeasure p n).restrict (closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ))
            {x | ENNReal.ofReal t < ‖f x‖ₑ}) (m : ℤ)
    rw [← hmeas_sup]
    refine le_antisymm ?_ ?_
    · exact iSup_le fun γ ↦ ENNReal.rpow_le_rpow (le_iSup (fun γ : ℤ ↦
        (Padic.padicHaarMeasure p n).restrict (closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ))
          {x | ENNReal.ofReal t < ‖f x‖ₑ}) γ) (one_div_nonneg.mpr hq.le)
    · refine ENNReal.le_of_forall_pos_nnreal_lt fun r hr hlt ↦ ?_
      have hrq : (r : ℝ≥0∞) ^ q < ⨆ γ : ℤ,
          (Padic.padicHaarMeasure p n).restrict (closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ))
            {x | ENNReal.ofReal t < ‖f x‖ₑ} := by
        have hr_eq : ((r : ℝ≥0∞) ^ q) ^ (1 / q) = (r : ℝ≥0∞) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]
        rw [← hr_eq] at hlt
        by_contra hle
        rw [not_lt] at hle
        exact not_lt.mpr (ENNReal.rpow_le_rpow hle (one_div_nonneg.mpr hq.le)) hlt
      obtain ⟨γ, hγ⟩ := lt_iSup_iff.mp hrq
      refine le_of_lt (lt_of_lt_of_le ?_ (le_iSup (fun γ : ℤ ↦
        ((Padic.padicHaarMeasure p n).restrict (closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ))
          {x | ENNReal.ofReal t < ‖f x‖ₑ}) ^ (1 / q)) γ))
      have hr_eq : ((r : ℝ≥0∞) ^ q) ^ (1 / q) = (r : ℝ≥0∞) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]
      rw [← hr_eq]
      exact ENNReal.rpow_lt_rpow hγ (one_div_pos.mpr hq)
  · simp [ht]

/-- Pointwise dominance of the weak central Morrey functional by the strong central Morrey
functional ($0 < q$): $\|f\|_{W\dot{B}^{q,\lambda}(\mathbb{Q}_p^n)} \le
\|f\|_{\dot{B}^{q,\lambda}(\mathbb{Q}_p^n)}$. -/
theorem padicWeakCentralMorreyENorm_le_centralMorreyENorm {E : Type*} [TopologicalSpace E]
    [ContinuousENorm E] {f : (Fin n → ℚ_[p]) → E}
    (hf : AEStronglyMeasurable f (Padic.padicHaarMeasure p n)) {q : ℝ} (hq : 0 < q) (lam : ℝ) :
    padicWeakCentralMorreyENorm p n f q lam ≤ padicCentralMorreyENorm p n f q lam := by
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hqtop : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  refine iSup_le fun γ ↦ (le_iSup (padicCentralMorreyBallTerm p n f q lam) γ).trans' ?_
  rw [padicWeakCentralMorreyBallTerm_def, padicCentralMorreyBallTerm_def,
    eLorentzNorm_top_right_eq_iSup_meas_lt f hq0 hqtop, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hq.le, one_div]
  have hpref : ENNReal.ofReal ((p : ℝ) ^ (-((n : ℝ) * (γ : ℝ) * (lam + 1 / q)))) =
      (ENNReal.ofReal ((p : ℝ) ^ (-((n : ℝ) * (γ : ℝ) * (1 + lam * q))))) ^ (1 / q) := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (prime_pos_real p) _),
      ← Real.rpow_mul (prime_pos_real p).le]
    congr 2
    have hq_ne : q ≠ 0 := hq.ne'
    field_simp
    ring
  rw [one_div] at hpref
  rw [hpref, ← one_div, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq.le)]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  refine iSup_le fun t ↦ iSup_le fun ht ↦ ?_
  have hcheb : ENNReal.ofReal t *
      ((Padic.padicHaarMeasure p n).restrict (closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ))
        {x | ENNReal.ofReal t < ‖f x‖ₑ}) ^ (1 / q) ≤
      eLpNorm f (ENNReal.ofReal q)
        ((Padic.padicHaarMeasure p n).restrict (closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ))) := by
    have h1 := pow_mul_meas_ge_le_eLpNorm
      ((Padic.padicHaarMeasure p n).restrict (closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ γ)))
      hq0 hqtop (f := f) ((ENNReal.ofReal t) ^ q)
    rw [ENNReal.toReal_ofReal hq.le,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq.le),
      ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one] at h1
    refine (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow (measure_mono ?_)
      (one_div_nonneg.mpr hq.le)) zero_le).trans h1
    intro x hx
    simp only [mem_ofPred_eq] at hx ⊢
    exact ENNReal.rpow_le_rpow hx.le hq.le
  refine hcheb.trans_eq ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hf.restrict, ENNReal.toReal_ofReal hq.le]

/-- Continuous embedding $\dot{B}^{q,\lambda}(\mathbb{Q}_p^n) \subseteq
W\dot{B}^{q,\lambda}(\mathbb{Q}_p^n)$ (`main.tex:85`). -/
theorem MemPadicCentralMorrey.toWeak {E : Type*} [TopologicalSpace E] [ContinuousENorm E]
    {f : (Fin n → ℚ_[p]) → E} {q : ℝ} (hq : 0 < q) {lam : ℝ}
    (hf : MemPadicCentralMorrey p n f q lam) :
    MemPadicWeakCentralMorrey p n f q lam :=
  ⟨hf.1, (padicWeakCentralMorreyENorm_le_centralMorreyENorm p n hf.1 hq lam).trans_lt hf.2⟩

end WeakCentralMorrey

section HardyOperators

variable (p n : ℕ) [hp : Fact (Nat.Prime p)]
  [MeasurableSpace (Fin n → ℚ_[p])] [BorelSpace (Fin n → ℚ_[p])]

/-- The $p$-adic fractional Hardy operator $H_\alpha^p$ (`main.tex:100-101`):
for $\mathbf{x} \in \mathbb{Q}_p^n \setminus \{\mathbf{0}\}$,
$(H_\alpha^p f)(\mathbf{x}) = |\mathbf{x}|_p^{-(n - \alpha)}
\int_{|\mathbf{y}|_p \le |\mathbf{x}|_p} f(\mathbf{y})\,d\mathbf{y}$, extended by $0$ at
$\mathbf{x} = \mathbf{0}$. -/
noncomputable def padicFractionalHardyOp (α : ℝ) (f : (Fin n → ℚ_[p]) → ℂ)
    (x : Fin n → ℚ_[p]) : ℂ := by
  classical
  exact if x = 0 then 0
  else ((‖x‖ ^ (-((n : ℝ) - α)) : ℝ) : ℂ) *
    ∫ y in closedBall (0 : Fin n → ℚ_[p]) ‖x‖, f y ∂(Padic.padicHaarMeasure p n)

/-- The $p$-adic Hardy operator $H^p = H_0^p$ (`main.tex:102`):
$(H^p f)(\mathbf{x}) = |\mathbf{x}|_p^{-n} \int_{|\mathbf{y}|_p \le |\mathbf{x}|_p}
f(\mathbf{y})\,d\mathbf{y}$ for $\mathbf{x} \ne \mathbf{0}$. -/
noncomputable def padicHardyOp (f : (Fin n → ℚ_[p]) → ℂ) (x : Fin n → ℚ_[p]) : ℂ :=
  padicFractionalHardyOp p n 0 f x

@[simp]
theorem padicFractionalHardyOp_zero (α : ℝ) (f : (Fin n → ℚ_[p]) → ℂ) :
    padicFractionalHardyOp p n α f 0 = 0 := by
  classical
  simp [padicFractionalHardyOp]

theorem padicFractionalHardyOp_of_ne_zero (α : ℝ) (f : (Fin n → ℚ_[p]) → ℂ)
    {x : Fin n → ℚ_[p]} (hx : x ≠ 0) :
    padicFractionalHardyOp p n α f x =
      ((‖x‖ ^ (-((n : ℝ) - α)) : ℝ) : ℂ) *
        ∫ y in closedBall (0 : Fin n → ℚ_[p]) ‖x‖, f y ∂(Padic.padicHaarMeasure p n) := by
  classical
  simp [padicFractionalHardyOp, hx]

theorem padicHardyOp_def (f : (Fin n → ℚ_[p]) → ℂ) :
    padicHardyOp p n f = padicFractionalHardyOp p n 0 f := by
  ext x; rfl

@[simp]
theorem padicHardyOp_zero (f : (Fin n → ℚ_[p]) → ℂ) :
    padicHardyOp p n f 0 = 0 :=
  padicFractionalHardyOp_zero p n 0 f

theorem padicHardyOp_of_ne_zero (f : (Fin n → ℚ_[p]) → ℂ)
    {x : Fin n → ℚ_[p]} (hx : x ≠ 0) :
    padicHardyOp p n f x =
      ((‖x‖ ^ (-(n : ℝ)) : ℝ) : ℂ) *
        ∫ y in closedBall (0 : Fin n → ℚ_[p]) ‖x‖, f y ∂(Padic.padicHaarMeasure p n) := by
  simpa [padicHardyOp] using padicFractionalHardyOp_of_ne_zero p n 0 f hx

/-- On each sphere $S_k(0)$, $H_\alpha^p f$ is constant, so $H_\alpha^p f$ is Borel measurable. -/
theorem padicFractionalHardyOp_eq_on_sphere (α : ℝ) (f : (Fin n → ℚ_[p]) → ℂ)
    (k : ℤ) {x : Fin n → ℚ_[p]}
    (hx : x ∈ sphere (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ k)) :
    padicFractionalHardyOp p n α f x =
      ((((p : ℝ) ^ k) ^ (-((n : ℝ) - α)) : ℝ) : ℂ) *
        ∫ y in closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ k), f y
          ∂(Padic.padicHaarMeasure p n) := by
  simp only [mem_sphere, dist_zero_right] at hx
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hx
    exact (zpow_pos (prime_pos_real p) k).ne' hx.symm
  rw [padicFractionalHardyOp_of_ne_zero p n α f hx0, hx]

/-- For every function $f : \mathbb{Q}_p^n \to \mathbb{C}$ ($n \ge 1$), $H_\alpha^p f$ is Borel
measurable. -/
theorem measurable_padicFractionalHardyOp [NeZero n] (α : ℝ) (f : (Fin n → ℚ_[p]) → ℂ) :
    Measurable (padicFractionalHardyOp p n α f) := by
  let term : ℤ → (Fin n → ℚ_[p]) → ℂ := fun k ↦
    (sphere (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ k)).indicator
      (fun _ ↦ ((((p : ℝ) ^ k) ^ (-((n : ℝ) - α)) : ℝ) : ℂ) *
        ∫ y in closedBall (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ k), f y
          ∂(Padic.padicHaarMeasure p n))
  have hterm_meas : ∀ k : ℤ, Measurable (term k) :=
    fun _ ↦ measurable_const.indicator isClosed_sphere.measurableSet
  have hlim : Tendsto (fun N : ℕ ↦ fun x ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), term k x)
      atTop (𝓝 (padicFractionalHardyOp p n α f)) := by
    rw [tendsto_pi_nhds]
    intro x
    by_cases hx : x = 0
    · subst hx
      rw [padicFractionalHardyOp_zero]
      refine tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ ↦ ?_
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hnot : (0 : Fin n → ℚ_[p]) ∉ sphere (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ k) := by
        intro hk
        simp only [mem_sphere, dist_self] at hk
        exact (zpow_pos (prime_pos_real p) k).ne' hk.symm
      exact indicator_of_notMem hnot _
    · obtain ⟨k₀, hk₀, huniq⟩ := Padic.existsUnique_zpow_eq_norm_of_ne_zero (p := p) hx
      rw [padicFractionalHardyOp_eq_on_sphere p n α f k₀ (by simpa [mem_sphere] using hk₀)]
      refine tendsto_atTop_of_eventually_const (i₀ := k₀.natAbs) fun N hN ↦ ?_
      have hk₀_mem : k₀ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
        simp only [Finset.mem_Icc]
        omega
      rw [Finset.sum_eq_single k₀]
      · exact indicator_of_mem (by simpa [mem_sphere] using hk₀) _
      · intro k _ hkne
        have hnot : x ∉ sphere (0 : Fin n → ℚ_[p]) ((p : ℝ) ^ k) := by
          intro hmem
          simp only [mem_sphere, dist_zero_right] at hmem
          exact hkne (huniq k hmem)
        exact indicator_of_notMem hnot _
      · intro hnotmem
        exact absurd hk₀_mem hnotmem
  exact measurable_of_tendsto_metrizable (fun N ↦ Finset.measurable_sum _ fun k _ ↦ hterm_meas k)
    hlim

theorem aestronglyMeasurable_padicFractionalHardyOp [NeZero n] (α : ℝ)
    (f : (Fin n → ℚ_[p]) → ℂ) (ν : Measure (Fin n → ℚ_[p])) :
    AEStronglyMeasurable (padicFractionalHardyOp p n α f) ν :=
  (measurable_padicFractionalHardyOp p n α f).aestronglyMeasurable

theorem aestronglyMeasurable_padicHardyOp [NeZero n]
    (f : (Fin n → ℚ_[p]) → ℂ) (ν : Measure (Fin n → ℚ_[p])) :
    AEStronglyMeasurable (padicHardyOp p n f) ν :=
  aestronglyMeasurable_padicFractionalHardyOp p n 0 f ν

/-- The extremal test function $f_0(\mathbf{x}) = \chi_{B_0}(\mathbf{x})$ (`main.tex:148, 231`). -/
noncomputable def unitBallIndicator : (Fin n → ℚ_[p]) → ℂ :=
  (closedBall (0 : Fin n → ℚ_[p]) 1).indicator 1

omit [MeasurableSpace (Fin n → ℚ_[p])] [BorelSpace (Fin n → ℚ_[p])] in
@[simp]
theorem unitBallIndicator_apply_of_mem {x : Fin n → ℚ_[p]}
    (hx : x ∈ closedBall (0 : Fin n → ℚ_[p]) 1) :
    unitBallIndicator p n x = 1 :=
  indicator_of_mem hx 1

omit [MeasurableSpace (Fin n → ℚ_[p])] [BorelSpace (Fin n → ℚ_[p])] in
@[simp]
theorem unitBallIndicator_apply_of_notMem {x : Fin n → ℚ_[p]}
    (hx : x ∉ closedBall (0 : Fin n → ℚ_[p]) 1) :
    unitBallIndicator p n x = 0 :=
  indicator_of_notMem hx 1

theorem aestronglyMeasurable_unitBallIndicator :
    AEStronglyMeasurable (unitBallIndicator p n) (Padic.padicHaarMeasure p n) :=
  (measurable_const.indicator measurableSet_closedBall).aestronglyMeasurable

/-- The extremal test function $f_0 = \chi_{B_0}$ satisfies $\|f_0\|_{L^1(\mathbb{Q}_p^n)} = 1$
(`main.tex:151`). -/
@[simp]
theorem eLpNorm_unitBallIndicator_one :
    eLpNorm (unitBallIndicator p n) 1 (Padic.padicHaarMeasure p n) = 1 := by
  rw [eLpNorm_one_eq_lintegral_eNorm (aestronglyMeasurable_unitBallIndicator p n)]
  have hfun : (fun x ↦ ‖unitBallIndicator p n x‖ₑ) =
      (closedBall (0 : Fin n → ℚ_[p]) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext x
    by_cases hx : x ∈ closedBall (0 : Fin n → ℚ_[p]) 1 <;> simp [unitBallIndicator, hx]
  rw [hfun, lintegral_indicator_const measurableSet_closedBall,
    Padic.padicHaarMeasure_closedBall_zero_one, one_mul]

theorem memLp_unitBallIndicator_one :
    MemLp (unitBallIndicator p n) 1 (Padic.padicHaarMeasure p n) := by
  rw [memLp_iff, eLpNorm_unitBallIndicator_one]
  exact ENNReal.one_lt_top

end HardyOperators

end Papers.arxiv_2002_08045
