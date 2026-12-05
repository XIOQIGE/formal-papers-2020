module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juancho A. Collera, "Numerical Continuation
   and Bifurcation Analysis in a Harvested Predator-Prey Model with Time Delay using
   DDE-Biftool", arXiv:2009.12666v2, https://arxiv.org/abs/2009.12666, DOI:
   https://doi.org/10.1007/978-981-32-9832-3_12. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_12666.Model
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spectral Stability Criteria, Imaginary Root Elimination, and Positive Root Classification

This module formalizes the spectral stability analysis of the characteristic quasipolynomial and
positive-root classification from Section 2.2 of Juancho A. Collera, *Numerical Continuation and
Bifurcation Analysis in a Harvested Predator-Prey Model with Time Delay using DDE-Biftool*
(`arXiv:2009.12666v2`).

## Main declarations

- `charPoly_zero_delay`, `quadratic_roots_neg_re_iff`, `zero_delay_roots_neg_re_iff`:
  zero-delay reduction $\lambda^2 + (a_1 + a_3)\lambda + (a_2 + a_4) = 0$ and the Routh–Hurwitz
  spectral characterization $(a_1 + a_3) > 0$ and $(a_2 + a_4) > 0$.
- `charPoly_pureImag_iff_trig`: trigonometric system
  $a_4 \cos(\omega\tau) + a_3 \omega \sin(\omega\tau) = \omega^2 - a_2$ and
  $a_4 \sin(\omega\tau) - a_3 \omega \cos(\omega\tau) = a_1 \omega$ for purely imaginary roots
  $\lambda = i\omega$.
- `freqCoeffAlpha`, `freqCoeffBeta`, `freqQuad`, `freqVertex`, `charPoly_pureImag_imp_freqQuad`,
  `no_pureImag_of_no_pos_roots`, `no_pureImag_of_alpha_beta_pos`: elimination of $\tau$ into
  $h(\omega^2) = 0$ with $h(u) = u^2 + \alpha u + \beta$ and delay-independent absence of purely
  imaginary characteristic roots when $h(u)$ has no positive roots or $\alpha > 0$ and $\beta > 0$.
- `posRoots`, `posRootMinus`, `posRootPlus`, `critFreqMinus`, `critFreqPlus`,
  `posRoots_ncard_cases`: complete 6-case classification of the number of positive real roots of
  $h(u) = 0$ (Lemma 1) and explicit positive roots $0 < u_- < \overline{u} < u_+$ when
  $\alpha < 0$, $\beta > 0$, and $h(\overline{u}) < 0$.

## Source correspondence

- `Collera_SEAMS_2018_revised_19_Jan_2019.tex`: Section 2.2 (Eqs. (11)–(18), Lemma 1, Remark 1,
  Eq. (20)).
-/

@[expose] public section

namespace Papers.arxiv_2009_12666

/-- Quadratic frequency polynomial $h(u) = u^2 + \alpha u + \beta$ obtained by setting
$u = \omega^2$ in $\omega^4 + \alpha \omega^2 + \beta = 0$. -/
def freqQuad (α β u : ℝ) : ℝ :=
  u ^ 2 + α * u + β

lemma freqQuad_def (α β u : ℝ) : freqQuad α β u = u ^ 2 + α * u + β := rfl

/-- Abscissa $\overline{u} = -\alpha / 2$ of the vertex $(\overline{u}, h(\overline{u}))$ of the
parabola $h(u) = u^2 + \alpha u + \beta$. -/
noncomputable def freqVertex (α : ℝ) : ℝ :=
  -α / 2

lemma freqVertex_def (α : ℝ) : freqVertex α = -α / 2 := rfl

/-- Vertex identity $h(u) = (u - \overline{u})^2 + h(\overline{u})$. -/
lemma freqQuad_eq_vertex_form (α β u : ℝ) :
    freqQuad α β u = (u - freqVertex α) ^ 2 + freqQuad α β (freqVertex α) := by
  simp only [freqQuad, freqVertex]
  ring

/-- Vertex ordinate formula $h(\overline{u}) = \beta - \alpha^2 / 4$. -/
lemma freqQuad_vertex (α β : ℝ) :
    freqQuad α β (freqVertex α) = β - α ^ 2 / 4 := by
  simp only [freqQuad, freqVertex]
  ring

/-- Set $\{u \in \mathbb{R} \mid u > 0 \land h(u) = 0\}$ of positive real roots of
$h(u) = u^2 + \alpha u + \beta$. -/
def posRoots (α β : ℝ) : Set ℝ :=
  {u : ℝ | 0 < u ∧ freqQuad α β u = 0}

lemma posRoots_def (α β : ℝ) : posRoots α β = {u : ℝ | 0 < u ∧ freqQuad α β u = 0} := rfl

/-- Smaller positive root $u_- = -\alpha / 2 - \sqrt{-h(\overline{u})}$ of $h(u) = 0$ in the
two-root regime $\alpha < 0$, $\beta > 0$, $h(\overline{u}) < 0$. -/
noncomputable def posRootMinus (α β : ℝ) : ℝ :=
  freqVertex α - Real.sqrt (-freqQuad α β (freqVertex α))

lemma posRootMinus_def (α β : ℝ) :
    posRootMinus α β = freqVertex α - Real.sqrt (-freqQuad α β (freqVertex α)) := rfl

/-- Larger positive root $u_+ = -\alpha / 2 + \sqrt{-h(\overline{u})}$ of $h(u) = 0$ in the
two-root regime $\alpha < 0$, $\beta > 0$, $h(\overline{u}) < 0$. -/
noncomputable def posRootPlus (α β : ℝ) : ℝ :=
  freqVertex α + Real.sqrt (-freqQuad α β (freqVertex α))

lemma posRootPlus_def (α β : ℝ) :
    posRootPlus α β = freqVertex α + Real.sqrt (-freqQuad α β (freqVertex α)) := rfl

/-- Lower positive critical frequency $\omega_- = \sqrt{u_-}$. -/
noncomputable def critFreqMinus (α β : ℝ) : ℝ :=
  Real.sqrt (posRootMinus α β)

lemma critFreqMinus_def (α β : ℝ) : critFreqMinus α β = Real.sqrt (posRootMinus α β) := rfl

/-- Upper positive critical frequency $\omega_+ = \sqrt{u_+}$. -/
noncomputable def critFreqPlus (α β : ℝ) : ℝ :=
  Real.sqrt (posRootPlus α β)

lemma critFreqPlus_def (α β : ℝ) : critFreqPlus α β = Real.sqrt (posRootPlus α β) := rfl

/-- Routh–Hurwitz characterization for a monic real quadratic $\lambda^2 + p\lambda + q = 0$:
both complex roots lie in the open left half-plane $\mathrm{Re}(\lambda) < 0$ if and only
if $p > 0$ and $q > 0$. -/
theorem quadratic_roots_neg_re_iff (p q : ℝ) :
    (∀ lam : ℂ, lam ^ 2 + (p : ℂ) * lam + (q : ℂ) = 0 → lam.re < 0) ↔ 0 < p ∧ 0 < q := by
  constructor
  · intro hroots
    by_cases hdisc : 0 ≤ p ^ 2 - 4 * q
    · set s := Real.sqrt (p ^ 2 - 4 * q)
      have hs : s ^ 2 = p ^ 2 - 4 * q := Real.sq_sqrt hdisc
      let r1 : ℝ := (-p + s) / 2
      let r2 : ℝ := (-p - s) / 2
      have hr1_eq : (r1 : ℂ) ^ 2 + (p : ℂ) * (r1 : ℂ) + (q : ℂ) = 0 := by
        exact_mod_cast (show r1 ^ 2 + p * r1 + q = 0 by
          dsimp [r1]; linear_combination hs / 4)
      have hr2_eq : (r2 : ℂ) ^ 2 + (p : ℂ) * (r2 : ℂ) + (q : ℂ) = 0 := by
        exact_mod_cast (show r2 ^ 2 + p * r2 + q = 0 by
          dsimp [r2]; linear_combination hs / 4)
      have hr1 : r1 < 0 := by simpa using hroots (r1 : ℂ) hr1_eq
      have hr2 : r2 < 0 := by simpa using hroots (r2 : ℂ) hr2_eq
      refine ⟨by dsimp [r1, r2] at hr1 hr2; linarith, ?_⟩
      have hmul : 0 < r1 * r2 := mul_pos_of_neg_of_neg hr1 hr2
      have hprod : r1 * r2 = q := by
        dsimp [r1, r2]
        linear_combination -hs / 4
      linarith
    · push Not at hdisc
      set s := Real.sqrt (4 * q - p ^ 2)
      have hs : s ^ 2 = 4 * q - p ^ 2 := Real.sq_sqrt (by linarith)
      let z : ℂ := ⟨-p / 2, s / 2⟩
      have hz_eq : z ^ 2 + (p : ℂ) * z + (q : ℂ) = 0 := by
        apply Complex.ext
        · simp only [sq, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.zero_re, z]
          linear_combination -hs / 4
        · simp only [sq, Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.zero_im, z]
          ring
      have hz : z.re < 0 := hroots z hz_eq
      dsimp [z] at hz
      have hp : 0 < p := by linarith
      have hsq : 0 ≤ p ^ 2 := sq_nonneg p
      exact ⟨hp, by linarith⟩
  · rintro ⟨hp, hq⟩ lam hlam
    have hre : lam.re ^ 2 - lam.im ^ 2 + p * lam.re + q = 0 := by
      have h := congr_arg Complex.re hlam
      simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_re] at h
      linarith
    have him : lam.im * (2 * lam.re + p) = 0 := by
      have h := congr_arg Complex.im hlam
      simp only [sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_im] at h
      linarith
    rcases mul_eq_zero.mp him with him0 | hlin
    · rw [him0] at hre
      by_contra hnonneg
      push Not at hnonneg
      have hsq : 0 ≤ lam.re ^ 2 := sq_nonneg lam.re
      have hmul : 0 ≤ p * lam.re := mul_nonneg (le_of_lt hp) hnonneg
      linarith
    · linarith

/-- Case 1 of Lemma 1: if $\alpha \ge 0$ and $\beta \ge 0$, then $h(u) = u^2 + \alpha u + \beta$
has no positive roots. -/
theorem posRoots_eq_empty_of_nonneg {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    posRoots α β = ∅ := by
  ext u
  simp only [posRoots, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hu
  have h1 : 0 < u ^ 2 := sq_pos_of_pos hu
  have h2 : 0 ≤ α * u := mul_nonneg hα (le_of_lt hu)
  dsimp [freqQuad]
  linarith

/-- Case 2 of Lemma 1: if $\alpha \ge 0$ and $\beta < 0$, then $h(u) = u^2 + \alpha u + \beta$
has a unique positive root. -/
theorem posRoots_ncard_eq_one_of_alpha_nonneg_beta_neg {α β : ℝ} (hα : 0 ≤ α) (hβ : β < 0) :
    Set.ncard (posRoots α β) = 1 := by
  set d := Real.sqrt (α ^ 2 - 4 * β)
  have hd : d ^ 2 = α ^ 2 - 4 * β := Real.sq_sqrt (by nlinarith [sq_nonneg α])
  let u0 : ℝ := (-α + d) / 2
  have hu0_pos : 0 < u0 := by
    have hd_gt : α < d := by
      have : α ^ 2 < d ^ 2 := by linarith
      nlinarith [Real.sqrt_nonneg (α ^ 2 - 4 * β)]
    dsimp [u0]
    linarith
  have hu0_root : freqQuad α β u0 = 0 := by
    dsimp [freqQuad, u0]
    linear_combination hd / 4
  have hset : posRoots α β = {u0} := by
    ext u
    simp only [posRoots, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hu, hroot⟩
      have hdiff : (u - u0) * (u + u0 + α) = 0 := by
        dsimp [freqQuad] at hroot hu0_root
        linarith
      rcases mul_eq_zero.mp hdiff with h1 | h2
      · linarith
      · exfalso
        linarith
    · rintro rfl
      exact ⟨hu0_pos, hu0_root⟩
  rw [hset, Set.ncard_singleton]

/-- Case 3 of Lemma 1: if $\alpha < 0$ and $\beta \le 0$, then $h(u) = u^2 + \alpha u + \beta$
has a unique positive root. -/
theorem posRoots_ncard_eq_one_of_alpha_neg_beta_nonpos {α β : ℝ} (hα : α < 0) (hβ : β ≤ 0) :
    Set.ncard (posRoots α β) = 1 := by
  set d := Real.sqrt (α ^ 2 - 4 * β)
  have hd : d ^ 2 = α ^ 2 - 4 * β := Real.sq_sqrt (by nlinarith [sq_nonneg α])
  let u0 : ℝ := (-α + d) / 2
  have hd_nonneg : 0 ≤ d := Real.sqrt_nonneg _
  have hu0_pos : 0 < u0 := by
    dsimp [u0]
    linarith
  have hu0_root : freqQuad α β u0 = 0 := by
    dsimp [freqQuad, u0]
    linear_combination hd / 4
  have hset : posRoots α β = {u0} := by
    ext u
    simp only [posRoots, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hu, hroot⟩
      have hdiff : (u - u0) * (u + u0 + α) = 0 := by
        dsimp [freqQuad] at hroot hu0_root
        linarith
      rcases mul_eq_zero.mp hdiff with h1 | h2
      · linarith
      · exfalso
        have hd_ge : -α ≤ d := by
          have : (-α) ^ 2 ≤ d ^ 2 := by linarith
          nlinarith
        dsimp [u0] at h2
        linarith
    · rintro rfl
      exact ⟨hu0_pos, hu0_root⟩
  rw [hset, Set.ncard_singleton]

/-- Case 4 of Lemma 1: if $\alpha < 0$, $\beta > 0$, and $h(\overline{u}) > 0$, then $h(u)$ has
no positive roots. -/
theorem posRoots_eq_empty_of_vertex_pos {α β : ℝ}
    (hv : 0 < freqQuad α β (freqVertex α)) :
    posRoots α β = ∅ := by
  ext u
  simp only [posRoots, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro _
  have hform := freqQuad_eq_vertex_form α β u
  have hsq : 0 ≤ (u - freqVertex α) ^ 2 := sq_nonneg _
  linarith

/-- Case 5 of Lemma 1: if $\alpha < 0$, $\beta > 0$, and $h(\overline{u}) = 0$, then the unique
positive root of $h(u)$ is the vertex $\overline{u} = -\alpha / 2$. -/
theorem posRoots_eq_singleton_of_vertex_zero {α β : ℝ} (hα : α < 0)
    (hv : freqQuad α β (freqVertex α) = 0) :
    posRoots α β = {freqVertex α} := by
  ext u
  simp only [posRoots, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hroot⟩
    have hform := freqQuad_eq_vertex_form α β u
    rw [hroot, hv, add_zero] at hform
    have hsub : u - freqVertex α = 0 := sq_eq_zero_iff.mp hform.symm
    linarith
  · rintro rfl
    refine ⟨?_, hv⟩
    dsimp [freqVertex]
    linarith

/-- Case 6 of Lemma 1: when $\alpha < 0$, $\beta > 0$, and $h(\overline{u}) < 0$, the positive
roots satisfy $0 < u_- < \overline{u} < u_+$. -/
theorem posRoots_order_of_vertex_neg {α β : ℝ} (hα : α < 0) (hβ : 0 < β)
    (hv : freqQuad α β (freqVertex α) < 0) :
    0 < posRootMinus α β ∧ posRootMinus α β < freqVertex α ∧
      freqVertex α < posRootPlus α β := by
  set δ := Real.sqrt (-freqQuad α β (freqVertex α))
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by linarith)
  have hδ_sq : δ ^ 2 = -freqQuad α β (freqVertex α) := Real.sq_sqrt (by linarith)
  have hv_eq := freqQuad_vertex α β
  have hu_minus_lt : posRootMinus α β < freqVertex α := by
    dsimp [posRootMinus]
    linarith
  have hu_plus_gt : freqVertex α < posRootPlus α β := by
    dsimp [posRootPlus]
    linarith
  have hv_pos : 0 < freqVertex α := by
    dsimp [freqVertex]
    linarith
  have hprod : posRootMinus α β * posRootPlus α β = β := by
    rw [posRootMinus, posRootPlus]
    calc
      (freqVertex α - δ) * (freqVertex α + δ) = (freqVertex α) ^ 2 - δ ^ 2 := by ring
      _ = (-α / 2) ^ 2 - -(β - α ^ 2 / 4) := by rw [freqVertex, hδ_sq, hv_eq]
      _ = β := by ring
  have hu_plus_pos : 0 < posRootPlus α β := by linarith
  have hu_minus_pos : 0 < posRootMinus α β := by
    by_contra hle
    push Not at hle
    have hnonpos : posRootMinus α β * posRootPlus α β ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hu_plus_pos)
    linarith
  exact ⟨hu_minus_pos, hu_minus_lt, hu_plus_gt⟩

/-- In the two-root regime $\alpha < 0$, $\beta > 0$, $h(\overline{u}) < 0$, the set of
positive roots of $h(u)$ is $\{u_-, u_+\}$ and has cardinality $2$. -/
theorem posRoots_eq_pair_of_vertex_neg {α β : ℝ} (hα : α < 0) (hβ : 0 < β)
    (hv : freqQuad α β (freqVertex α) < 0) :
    posRoots α β = {posRootMinus α β, posRootPlus α β} ∧ Set.ncard (posRoots α β) = 2 := by
  obtain ⟨hm_pos, hm_lt, hp_gt⟩ := posRoots_order_of_vertex_neg hα hβ hv
  set δ := Real.sqrt (-freqQuad α β (freqVertex α))
  have hδ_sq : δ ^ 2 = -freqQuad α β (freqVertex α) := Real.sq_sqrt (by linarith)
  have hset : posRoots α β = {posRootMinus α β, posRootPlus α β} := by
    ext u
    simp only [posRoots, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, hroot⟩
      have hform := freqQuad_eq_vertex_form α β u
      have hsq : (u - freqVertex α) ^ 2 = δ ^ 2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2
      · right
        dsimp [posRootPlus]
        linarith
      · left
        dsimp [posRootMinus]
        linarith
    · rintro (rfl | rfl)
      · refine ⟨hm_pos, ?_⟩
        rw [freqQuad_eq_vertex_form]
        dsimp [posRootMinus]
        linarith
      · refine ⟨by linarith, ?_⟩
        rw [freqQuad_eq_vertex_form]
        dsimp [posRootPlus]
        linarith
  refine ⟨hset, ?_⟩
  rw [hset, Set.ncard_pair (by linarith)]

/-- Complete 6-case classification of the number of positive roots of
$h(u) = u^2 + \alpha u + \beta$ (Lemma 1 of `arXiv:2009.12666v2`). -/
theorem posRoots_ncard_cases (α β : ℝ) :
    (0 ≤ α ∧ 0 ≤ β → Set.ncard (posRoots α β) = 0) ∧
    (0 ≤ α ∧ β < 0 → Set.ncard (posRoots α β) = 1) ∧
    (α < 0 ∧ β ≤ 0 → Set.ncard (posRoots α β) = 1) ∧
    (α < 0 ∧ 0 < β ∧ 0 < freqQuad α β (freqVertex α) → Set.ncard (posRoots α β) = 0) ∧
    (α < 0 ∧ 0 < β ∧ freqQuad α β (freqVertex α) = 0 → Set.ncard (posRoots α β) = 1) ∧
    (α < 0 ∧ 0 < β ∧ freqQuad α β (freqVertex α) < 0 → Set.ncard (posRoots α β) = 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hα, hβ⟩
    rw [posRoots_eq_empty_of_nonneg hα hβ, Set.ncard_empty]
  · rintro ⟨hα, hβ⟩
    exact posRoots_ncard_eq_one_of_alpha_nonneg_beta_neg hα hβ
  · rintro ⟨hα, hβ⟩
    exact posRoots_ncard_eq_one_of_alpha_neg_beta_nonpos hα hβ
  · rintro ⟨_, _, hv⟩
    rw [posRoots_eq_empty_of_vertex_pos hv, Set.ncard_empty]
  · rintro ⟨hα, _, hv⟩
    rw [posRoots_eq_singleton_of_vertex_zero hα hv, Set.ncard_singleton]
  · rintro ⟨hα, hβ, hv⟩
    exact (posRoots_eq_pair_of_vertex_neg hα hβ hv).2

namespace HarvestedPredatorPrey

variable (sys : HarvestedPredatorPrey)

/-- Reduction of the characteristic quasipolynomial at $\tau = 0$ to the quadratic polynomial
$\lambda^2 + (a_1 + a_3)\lambda + (a_2 + a_4)$. -/
theorem charPoly_zero_delay (x y : ℝ) (lam : ℂ) :
    sys.charPoly x y 0 lam =
      lam ^ 2 + ((sys.coeffA1 x y + sys.coeffA3 x y : ℝ) : ℂ) * lam +
        ((sys.coeffA2 x y + sys.coeffA4 x y : ℝ) : ℂ) := by
  simp only [charPoly_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    Complex.ofReal_add]
  ring

/-- Zero-delay spectral stability criterion at $\tau = 0$: all roots of the zero-delay
characteristic polynomial have negative real part if and only if $a_1 + a_3 > 0$ and
$a_2 + a_4 > 0$. -/
theorem zero_delay_roots_neg_re_iff (x y : ℝ) :
    (∀ lam : ℂ, sys.charPoly x y 0 lam = 0 → lam.re < 0) ↔
      0 < sys.coeffA1 x y + sys.coeffA3 x y ∧ 0 < sys.coeffA2 x y + sys.coeffA4 x y := by
  simp only [charPoly_zero_delay]
  exact quadratic_roots_neg_re_iff (sys.coeffA1 x y + sys.coeffA3 x y)
    (sys.coeffA2 x y + sys.coeffA4 x y)

/-- Evaluation of the characteristic quasipolynomial at $\lambda = 0$. -/
theorem charPoly_zero (x y τ : ℝ) :
    sys.charPoly x y τ 0 = ((sys.coeffA2 x y + sys.coeffA4 x y : ℝ) : ℂ) := by
  simp only [charPoly_def, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, neg_zero, zero_mul,
    Complex.exp_zero, mul_one, Complex.ofReal_add]

/-- When $a_2 + a_4 \neq 0$ (in particular when $a_2 + a_4 > 0$), $\lambda = 0$ is never a root
of the characteristic equation for any delay $\tau \in \mathbb{R}$. -/
theorem charPoly_zero_ne_zero {x y : ℝ} (h24 : sys.coeffA2 x y + sys.coeffA4 x y ≠ 0) (τ : ℝ) :
    sys.charPoly x y τ 0 ≠ 0 := by
  rw [sys.charPoly_zero]
  exact Complex.ofReal_ne_zero.mpr h24

/-- Schwarz reflection symmetry
$\Delta(\overline{\lambda}, \tau) = \overline{\Delta(\lambda, \tau)}$ of the characteristic
quasipolynomial. -/
theorem charPoly_conj (x y τ : ℝ) (lam : ℂ) :
    sys.charPoly x y τ (starRingEnd ℂ lam) = starRingEnd ℂ (sys.charPoly x y τ lam) := by
  simp only [charPoly_def, map_add, map_mul, map_pow, map_neg, Complex.conj_ofReal,
    ← Complex.exp_conj]

/-- Complex-conjugate pairing of purely imaginary characteristic roots:
$\Delta(-i\omega, \tau) = 0 \iff \Delta(i\omega, \tau) = 0$. -/
theorem charPoly_neg_pureImag_iff (x y τ ω : ℝ) :
    sys.charPoly x y τ (-Complex.I * (ω : ℂ)) = 0 ↔
      sys.charPoly x y τ (Complex.I * (ω : ℂ)) = 0 := by
  have hconj : starRingEnd ℂ (Complex.I * (ω : ℂ)) = -Complex.I * (ω : ℂ) := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [← hconj, sys.charPoly_conj, map_eq_zero]

/-- Real-and-imaginary decomposition of $\Delta(i\omega, \tau) = 0$: $\lambda = i\omega$ is a
characteristic root if and only if
$a_4 \cos(\omega\tau) + a_3 \omega \sin(\omega\tau) = \omega^2 - a_2$ and
$a_4 \sin(\omega\tau) - a_3 \omega \cos(\omega\tau) = a_1 \omega$. -/
theorem charPoly_pureImag_iff_trig (x y τ ω : ℝ) :
    sys.charPoly x y τ (Complex.I * (ω : ℂ)) = 0 ↔
      sys.coeffA4 x y * Real.cos (ω * τ) + sys.coeffA3 x y * ω * Real.sin (ω * τ) =
          ω ^ 2 - sys.coeffA2 x y ∧
        sys.coeffA4 x y * Real.sin (ω * τ) - sys.coeffA3 x y * ω * Real.cos (ω * τ) =
          sys.coeffA1 x y * ω := by
  have hexp : Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ)) =
      (Real.cos (ω * τ) : ℂ) - (Real.sin (ω * τ) : ℂ) * Complex.I := by
    have harg : -(Complex.I * (ω : ℂ)) * (τ : ℂ) = (-(ω * τ) : ℝ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [Complex.ext_iff]
  simp only [charPoly_def, hexp, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.zero_re, Complex.zero_im, sq]
  constructor
  · rintro ⟨hre, him⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- Coefficient $\alpha = a_1^2 - 2 a_2 - a_3^2$ of the auxiliary quadratic
$h(u) = u^2 + \alpha u + \beta$. -/
def freqCoeffAlpha (x y : ℝ) : ℝ :=
  (sys.coeffA1 x y) ^ 2 - 2 * sys.coeffA2 x y - (sys.coeffA3 x y) ^ 2

/-- Constant term $\beta = a_2^2 - a_4^2$ of the auxiliary quadratic
$h(u) = u^2 + \alpha u + \beta$. -/
def freqCoeffBeta (x y : ℝ) : ℝ :=
  (sys.coeffA2 x y) ^ 2 - (sys.coeffA4 x y) ^ 2

lemma freqCoeffAlpha_def (x y : ℝ) :
    sys.freqCoeffAlpha x y =
      (sys.coeffA1 x y) ^ 2 - 2 * sys.coeffA2 x y - (sys.coeffA3 x y) ^ 2 := rfl

lemma freqCoeffBeta_def (x y : ℝ) :
    sys.freqCoeffBeta x y = (sys.coeffA2 x y) ^ 2 - (sys.coeffA4 x y) ^ 2 := rfl

/-- Eliminating $\tau$ from the purely imaginary characteristic equations shows that
$u = \omega^2$ satisfies $h(u) = u^2 + \alpha u + \beta = 0$. -/
theorem charPoly_pureImag_imp_freqQuad {x y τ ω : ℝ}
    (hroot : sys.charPoly x y τ (Complex.I * (ω : ℂ)) = 0) :
    freqQuad (sys.freqCoeffAlpha x y) (sys.freqCoeffBeta x y) (ω ^ 2) = 0 := by
  obtain ⟨hreal, himag⟩ := (sys.charPoly_pureImag_iff_trig x y τ ω).mp hroot
  have htrig : Real.cos (ω * τ) ^ 2 + Real.sin (ω * τ) ^ 2 = 1 := Real.cos_sq_add_sin_sq (ω * τ)
  have hsq : (ω ^ 2 - sys.coeffA2 x y) ^ 2 + (sys.coeffA1 x y * ω) ^ 2 =
      (sys.coeffA4 x y) ^ 2 + (sys.coeffA3 x y * ω) ^ 2 := by
    calc
      (ω ^ 2 - sys.coeffA2 x y) ^ 2 + (sys.coeffA1 x y * ω) ^ 2
          = (sys.coeffA4 x y * Real.cos (ω * τ) +
              sys.coeffA3 x y * ω * Real.sin (ω * τ)) ^ 2 +
            (sys.coeffA4 x y * Real.sin (ω * τ) -
              sys.coeffA3 x y * ω * Real.cos (ω * τ)) ^ 2 := by
            rw [hreal, himag]
      _ = ((sys.coeffA4 x y) ^ 2 + (sys.coeffA3 x y * ω) ^ 2) *
            (Real.cos (ω * τ) ^ 2 + Real.sin (ω * τ) ^ 2) := by ring
      _ = (sys.coeffA4 x y) ^ 2 + (sys.coeffA3 x y * ω) ^ 2 := by rw [htrig, mul_one]
  dsimp [freqQuad, freqCoeffAlpha, freqCoeffBeta]
  linarith

/-- If $h(u) = u^2 + \alpha u + \beta$ has no positive real root, then the characteristic
quasipolynomial has no nonzero purely imaginary roots for any delay $\tau \in \mathbb{R}$. -/
theorem no_pureImag_of_no_pos_roots {x y : ℝ}
    (hno : ∀ u : ℝ, 0 < u → freqQuad (sys.freqCoeffAlpha x y) (sys.freqCoeffBeta x y) u ≠ 0)
    (τ ω : ℝ) (hω : ω ≠ 0) :
    sys.charPoly x y τ (Complex.I * (ω : ℂ)) ≠ 0 := by
  intro hroot
  have hquad := sys.charPoly_pureImag_imp_freqQuad hroot
  exact hno (ω ^ 2) (sq_pos_of_ne_zero hω) hquad

/-- Delay-independent absence of purely imaginary roots: if $\alpha > 0$ and $\beta > 0$ (indeed
$\alpha \ge 0$ and $\beta \ge 0$), then $\Delta(i\omega, \tau) \neq 0$ for all $\tau \in \mathbb{R}$
and $\omega \neq 0$. -/
theorem no_pureImag_of_alpha_beta_pos {x y : ℝ}
    (hα : 0 < sys.freqCoeffAlpha x y) (hβ : 0 < sys.freqCoeffBeta x y)
    (τ ω : ℝ) (hω : ω ≠ 0) :
    sys.charPoly x y τ (Complex.I * (ω : ℂ)) ≠ 0 := by
  refine sys.no_pureImag_of_no_pos_roots (fun u hu hroot ↦ ?_) τ ω hω
  have hemp := posRoots_eq_empty_of_nonneg (le_of_lt hα) (le_of_lt hβ)
  have hmem : u ∈ posRoots (sys.freqCoeffAlpha x y) (sys.freqCoeffBeta x y) := ⟨hu, hroot⟩
  rw [hemp] at hmem
  exact hmem

end HarvestedPredatorPrey

end Papers.arxiv_2009_12666
