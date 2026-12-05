module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruoyu Sun, Tiantian Fang, Alex Schwing,
   "Towards a Better Global Loss Landscape of GANs", arXiv:2011.04926 (v1),
   https://arxiv.org/abs/2011.04926. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Separable-GAN Function-Space Loss Landscape

Formalization of the general `n`-sample function-space loss landscape for Separable-GANs
(Section 4.1 and Appendix I of Sun, Fang, and Schwing, *Towards a Better Global Loss Landscape
of GANs*, `arXiv:2011.04926v1`) under standard Lean axioms.

## Main declarations

- `sepXi`, `sepXiReal`, `convexOn_sepXiReal`: the auxiliary mode-multiplicity envelope
  `\xi(m) = \sup_{t \in \mathbb{R}} (h_1(t) + m h_2(-t))` and its convexity on `[0, \infty)`.
- `SepAssumption1`, `SepAssumption2`, `SepAssumption3`: standing assumptions on the scalar loss
  functions `h₁, h₂ : ℝ → ℝ`.
- `le_zero_of_sepAssumption1_left`, `le_zero_of_sepAssumption1_right`, `sepXi_zero`,
  `sepXi_nonpos`, `sepXi_le_pred`, `sepXi_antitone`, `mul_sepXi_one_le_sepXi`,
  `strictAntiOn_sepXi`, `sepXi_one_lt_zero`: structural monotonicity and convexity properties
  of `\xi(m)`.
- `empSepDiscObj`, `empSepLoss`, `modeMultiplicity`, `empSepLoss_eq_sum_sepXi`: empirical
  function-space Separable-GAN objective and exact reduction to `\frac{1}{2n}\sum_{i=1}^n \xi(m_i)`.
- `half_sepXi_one_le_empSepLoss`, `empSepLoss_eq_half_sepXi_one_iff`,
  `empSepLoss_lt_neg_half_sepXi_one`: global minimum `\frac{1}{2}\xi(1)` achieved if and only if
  `{y_1, \dots, y_n} = {x_1, \dots, x_n}`, together with the sign comparison against
  `-\frac{1}{2}\xi(1)`.
- `IsStrictLocalMin`, `modeCollapsedSet`, `isLocalMin_empSepLoss_of_forall_mem_range`,
  `isStrictLocalMin_empSepLoss_of_forall_mem_range`,
  `isStrictLocalMin_and_suboptimal_of_mem_modeCollapsedSet`, `ncard_modeCollapsedSet_eq`:
  exponentially many (`n^n - n!`) sub-optimal strict local minima at mode-collapsed configurations.
- `jsScalarLoss`, `sepXi_jsScalarLoss`, `lsRealScalarLoss`, `lsFakeScalarLoss`,
  `sepXi_lsScalarLoss`, `hingeScalarLoss`, `sepXi_hingeScalarLoss`: concrete realizations for
  JS-GAN, LS-GAN, and Hinge-GAN, including the non-strict local minimum plateau of Hinge-GAN
  when `m \ge 2`.

## Source correspondence

- `sec3_main_resut.tex:13-33`, `append4_b_Thm1_proof.tex:94-106`: `sepXi`, `sepXiReal`,
  `SepAssumption1`, `SepAssumption2`, `SepAssumption3`, `sepXi_le_pred`, `mul_sepXi_one_le_sepXi`.
- `sec3_main_resut.tex:35-38`, `append4_b_Thm1_proof.tex:14-32`: `empSepDiscObj`, `empSepLoss`,
  `modeMultiplicity`, `empSepLoss_eq_sum_sepXi`.
- `sec3_main_resut.tex:40-49`, `append4_b_Thm1_proof.tex:33-91`, `append4_d_param.tex:362-400`:
  `half_sepXi_one_le_empSepLoss`, `empSepLoss_eq_half_sepXi_one_iff`,
  `isStrictLocalMin_empSepLoss_of_forall_mem_range`,
  `isStrictLocalMin_and_suboptimal_of_mem_modeCollapsedSet`, `ncard_modeCollapsedSet_eq`.
- `sec3_main_resut.tex:52-54`: `jsScalarLoss`, `lsRealScalarLoss`, `lsFakeScalarLoss`,
  `hingeScalarLoss`, and their landscape specializations.

## Formalization notes

See `README.md` (`## Formalization Notes`) for the full package-wide notes. Specifically for this
module:

- In Section 4.1, Theorem 1(i) (`sec3_main_resut.tex:46`, `arXiv:2011.04926v1`), the global minimal
  value is printed with a leading minus sign as
  `-\frac{1}{2}\sup_{t \in \mathbb{R}}(h_1(t) + h_2(-t))`,
  whereas the proof in Appendix I (`append4_b_Thm1_proof.tex:33,49`) derives and proves the true
  global minimal value `+\frac{1}{2}\xi(1) = \frac{1}{2}\sup_{t \in \mathbb{R}}(h_1(t) + h_2(-t))`
  (which is negative since `h_1, h_2 \le 0`). Both the true global minimum
  (`empSepLoss_eq_half_sepXi_one_iff`) and the strict inequality showing that the sign-inverted
  quantity is never attained (`empSepLoss_lt_neg_half_sepXi_one`) are proved below.
- In Section 4.1, Remark 1 (`sec3_main_resut.tex:53`, `arXiv:2011.04926v1`), it is stated that
  Theorem 1 also applies to Hinge-GAN with `h_1(t) = h_2(t) = -\max\{0, 1 - t\}`. For Hinge-GAN,
  `\xi(0) = 0` and `\xi(m) = -2` for all `m \ge 1` (`sepXi_hingeScalarLoss`), so Assumptions 4.1
  and 4.2 and Theorem 1(i) hold (`empSepLoss_hingeScalarLoss_eq_neg_one_iff`), but Assumption 4.3
  fails for `n \ge 2` because `\xi(2) = -2 = \xi(1)` (`not_sepAssumption3_hingeScalarLoss`), and
  mode-collapsed configurations such as `Y = (x_1, x_1)` for `n = 2` are non-strict local minima
  rather than strict local minima (`isLocalMin_empSepLoss_hingeScalarLoss_collapse`,
  `not_isStrictLocalMin_empSepLoss_hingeScalarLoss_collapse`).
-/

public section

noncomputable section

open Filter Function Set
open scoped Topology

namespace Papers.arxiv_2011_04926

/-! ### Strict local minimum predicate -/

/-- `IsStrictLocalMin f a` means that `f a < f x` for all `x ≠ a` in some neighborhood of `a`. -/
def IsStrictLocalMin {α β : Type*} [TopologicalSpace α] [LT β] (f : α → β) (a : α) : Prop :=
  ∀ᶠ x in 𝓝[≠] a, f a < f x

lemma isStrictLocalMin_def {α β : Type*} [TopologicalSpace α] [LT β] (f : α → β) (a : α) :
    IsStrictLocalMin f a = (∀ᶠ x in 𝓝[≠] a, f a < f x) := by rfl

@[simp]
theorem isStrictLocalMin_iff {α β : Type*} [TopologicalSpace α] [LT β] {f : α → β} {a : α} :
    IsStrictLocalMin f a ↔ ∀ᶠ x in 𝓝 a, x ≠ a → f a < f x := by
  simp [IsStrictLocalMin, eventually_nhdsWithin_iff]

theorem IsStrictLocalMin.isLocalMin {α β : Type*} [TopologicalSpace α] [PartialOrder β]
    {f : α → β} {a : α} (h : IsStrictLocalMin f a) : IsLocalMin f a := by
  rw [IsLocalMin, IsMinFilter]
  filter_upwards [isStrictLocalMin_iff.mp h] with x hx
  by_cases hxa : x = a
  · subst hxa; exact le_rfl
  · exact (hx hxa).le

/-! ### Section 1: Mode-multiplicity envelope `\xi(m)` and Assumptions 4.1–4.3 -/

/-- Auxiliary mode-multiplicity function `\xi(m) = \sup_{t \in \mathbb{R}} (h_1(t) + m h_2(-t))`
for natural number mode multiplicity `m : ℕ`. -/
def sepXi (h₁ h₂ : ℝ → ℝ) (m : ℕ) : ℝ :=
  sSup (Set.range (fun t : ℝ ↦ h₁ t + (m : ℝ) * h₂ (-t)))

lemma sepXi_def (h₁ h₂ : ℝ → ℝ) (m : ℕ) :
    sepXi h₁ h₂ m = sSup (Set.range (fun t : ℝ ↦ h₁ t + (m : ℝ) * h₂ (-t))) := by rfl

/-- Real-parameter extension `\xi(m) = \sup_{t \in \mathbb{R}} (h_1(t) + m h_2(-t))` for `m : ℝ`. -/
def sepXiReal (h₁ h₂ : ℝ → ℝ) (m : ℝ) : ℝ :=
  sSup (Set.range (fun t : ℝ ↦ h₁ t + m * h₂ (-t)))

lemma sepXiReal_def (h₁ h₂ : ℝ → ℝ) (m : ℝ) :
    sepXiReal h₁ h₂ m = sSup (Set.range (fun t : ℝ ↦ h₁ t + m * h₂ (-t))) := by rfl

@[simp]
theorem sepXiReal_natCast (h₁ h₂ : ℝ → ℝ) (m : ℕ) :
    sepXiReal h₁ h₂ (m : ℝ) = sepXi h₁ h₂ m := by rfl

/-- Standing zero-supremum condition on the scalar discriminator losses `h₁` and `h₂`:
both ranges are bounded above and have supremum equal to `0`. -/
def SepAssumption1 (h₁ h₂ : ℝ → ℝ) : Prop :=
  (BddAbove (Set.range h₁) ∧ sSup (Set.range h₁) = 0) ∧
    (BddAbove (Set.range h₂) ∧ sSup (Set.range h₂) = 0)

lemma sepAssumption1_def (h₁ h₂ : ℝ → ℝ) :
    SepAssumption1 h₁ h₂ =
      ((BddAbove (Set.range h₁) ∧ sSup (Set.range h₁) = 0) ∧
        (BddAbove (Set.range h₂) ∧ sSup (Set.range h₂) = 0)) := by rfl

/-- Strict super-linearity assumption on `\xi(m)`: for all `m \in [2, n]`, `\xi(m) > m \xi(1)`. -/
def SepAssumption2 (h₁ h₂ : ℝ → ℝ) (n : ℕ) : Prop :=
  ∀ m : ℕ, 2 ≤ m → m ≤ n → (m : ℝ) * sepXi h₁ h₂ 1 < sepXi h₁ h₂ m

lemma sepAssumption2_def (h₁ h₂ : ℝ → ℝ) (n : ℕ) :
    SepAssumption2 h₁ h₂ n =
      (∀ m : ℕ, 2 ≤ m → m ≤ n → (m : ℝ) * sepXi h₁ h₂ 1 < sepXi h₁ h₂ m) := by rfl

/-- Strict decrease assumption on `\xi(m)`: for all `m \in [1, n]`, `\xi(m) < \xi(m - 1)`. -/
def SepAssumption3 (h₁ h₂ : ℝ → ℝ) (n : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ n → sepXi h₁ h₂ m < sepXi h₁ h₂ (m - 1)

lemma sepAssumption3_def (h₁ h₂ : ℝ → ℝ) (n : ℕ) :
    SepAssumption3 h₁ h₂ n =
      (∀ m : ℕ, 1 ≤ m → m ≤ n → sepXi h₁ h₂ m < sepXi h₁ h₂ (m - 1)) := by rfl

theorem le_zero_of_sepAssumption1_left {h₁ h₂ : ℝ → ℝ} (hA1 : SepAssumption1 h₁ h₂) (t : ℝ) :
    h₁ t ≤ 0 :=
  (le_csSup hA1.1.1 (Set.mem_range_self t)).trans_eq hA1.1.2

theorem le_zero_of_sepAssumption1_right {h₁ h₂ : ℝ → ℝ} (hA1 : SepAssumption1 h₁ h₂) (t : ℝ) :
    h₂ t ≤ 0 :=
  (le_csSup hA1.2.1 (Set.mem_range_self t)).trans_eq hA1.2.2

theorem sepAssumption1_of_le_zero {h₁ h₂ : ℝ → ℝ}
    (hh₁_le : ∀ t, h₁ t ≤ 0) (hh₁_sup : sSup (Set.range h₁) = 0)
    (hh₂_le : ∀ t, h₂ t ≤ 0) (hh₂_sup : sSup (Set.range h₂) = 0) :
    SepAssumption1 h₁ h₂ := by
  refine ⟨⟨⟨0, ?_⟩, hh₁_sup⟩, ⟨⟨0, ?_⟩, hh₂_sup⟩⟩
  · rintro _ ⟨t, rfl⟩; exact hh₁_le t
  · rintro _ ⟨t, rfl⟩; exact hh₂_le t

theorem sepXi_term_le_zero {h₁ h₂ : ℝ → ℝ} (hA1 : SepAssumption1 h₁ h₂) (m : ℕ) (t : ℝ) :
    h₁ t + (m : ℝ) * h₂ (-t) ≤ 0 := by
  have h1 := le_zero_of_sepAssumption1_left hA1 t
  have h2 := le_zero_of_sepAssumption1_right hA1 (-t)
  linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) h2]

theorem bddAbove_range_sepXi_term {h₁ h₂ : ℝ → ℝ} (hA1 : SepAssumption1 h₁ h₂) (m : ℕ) :
    BddAbove (Set.range (fun t : ℝ ↦ h₁ t + (m : ℝ) * h₂ (-t))) :=
  ⟨0, by rintro _ ⟨t, rfl⟩; exact sepXi_term_le_zero hA1 m t⟩

theorem le_sepXi {h₁ h₂ : ℝ → ℝ} (hA1 : SepAssumption1 h₁ h₂) (m : ℕ) (t : ℝ) :
    h₁ t + (m : ℝ) * h₂ (-t) ≤ sepXi h₁ h₂ m :=
  le_csSup (bddAbove_range_sepXi_term hA1 m) (Set.mem_range_self t)

@[simp]
theorem sepXi_zero {h₁ h₂ : ℝ → ℝ} (hA1 : SepAssumption1 h₁ h₂) :
    sepXi h₁ h₂ 0 = 0 := by simp [sepXi, hA1.1.2]

theorem sepXi_nonpos {h₁ h₂ : ℝ → ℝ} (hA1 : SepAssumption1 h₁ h₂) (m : ℕ) :
    sepXi h₁ h₂ m ≤ 0 :=
  csSup_le (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact sepXi_term_le_zero hA1 m t)

theorem sepXi_antitone {h₁ h₂ : ℝ → ℝ} (hA1 : SepAssumption1 h₁ h₂) :
    Antitone (sepXi h₁ h₂) := by
  intro m₁ m₂ hm
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨t, rfl⟩
  have h2 := le_zero_of_sepAssumption1_right hA1 (-t)
  have hmul : (m₂ : ℝ) * h₂ (-t) ≤ (m₁ : ℝ) * h₂ (-t) :=
    mul_le_mul_of_nonpos_right (Nat.cast_le.mpr hm) h2
  exact (add_le_add_right hmul (h₁ t)).trans (le_sepXi hA1 m₁ t)

theorem sepXi_le_pred {h₁ h₂ : ℝ → ℝ} (hA1 : SepAssumption1 h₁ h₂) (m : ℕ) :
    sepXi h₁ h₂ m ≤ sepXi h₁ h₂ (m - 1) :=
  sepXi_antitone hA1 (Nat.sub_le m 1)

theorem mul_sepXi_one_le_sepXi {h₁ h₂ : ℝ → ℝ} (hA1 : SepAssumption1 h₁ h₂) (m : ℕ) :
    (m : ℝ) * sepXi h₁ h₂ 1 ≤ sepXi h₁ h₂ m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [sepXi_zero hA1]
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    have hm_ge_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
    rw [← le_div_iff₀' hm_pos]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    dsimp only
    rw [Nat.cast_one, le_div_iff₀' hm_pos]
    have h1 := le_zero_of_sepAssumption1_left hA1 t
    have hterm := le_sepXi hA1 m t
    have hsub := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hm_ge_one) h1
    linarith

theorem strictAntiOn_sepXi {h₁ h₂ : ℝ → ℝ} {n : ℕ}
    (hA1 : SepAssumption1 h₁ h₂) (hA3 : SepAssumption3 h₁ h₂ n) :
    StrictAntiOn (sepXi h₁ h₂) (Set.Iic n) := fun _ _ b hb hab ↦
  (hA3 b (Nat.one_le_of_lt hab) hb).trans_le (sepXi_antitone hA1 (Nat.le_sub_one_of_lt hab))

theorem sepXi_one_lt_zero {h₁ h₂ : ℝ → ℝ} {n : ℕ}
    (hA1 : SepAssumption1 h₁ h₂) (hA3 : SepAssumption3 h₁ h₂ n) (hn : 1 ≤ n) :
    sepXi h₁ h₂ 1 < 0 := by
  simpa [sepXi_zero hA1] using hA3 1 le_rfl hn

/-- Sufficient condition for strict decrease `\xi(m) < \xi(m - 1)` when `\xi(m)` is attained at a
point `t` with `h₂(-t) < 0`. -/
theorem sepXi_lt_pred_of_eq_at {h₁ h₂ : ℝ → ℝ} (hA1 : SepAssumption1 h₁ h₂)
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : sepXi h₁ h₂ m = h₁ t + (m : ℝ) * h₂ (-t)) (h₂_lt : h₂ (-t) < 0) :
    sepXi h₁ h₂ m < sepXi h₁ h₂ (m - 1) := by
  have hprev := le_sepXi hA1 (m - 1) t
  rw [Nat.cast_sub hm, Nat.cast_one] at hprev
  linarith

/-- Convexity of the mode-multiplicity envelope `m ↦ \xi(m) = \sup_{t \in \mathbb{R}} (h_1(t) +
m h_2(-t))` on `[0, \infty)` as a pointwise supremum of affine functions of `m` (Appendix I,
Remark 1). -/
theorem convexOn_sepXiReal {h₁ h₂ : ℝ → ℝ} (hA1 : SepAssumption1 h₁ h₂) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (sepXiReal h₁ h₂) := by
  refine ⟨convex_Ici 0, fun m₁ hm₁ m₂ hm₂ a b ha hb hab ↦ ?_⟩
  have hbdd : ∀ m ∈ Set.Ici (0 : ℝ), BddAbove (Set.range (fun t : ℝ ↦ h₁ t + m * h₂ (-t))) := by
    intro m hm
    refine ⟨0, ?_⟩
    rintro _ ⟨t, rfl⟩
    have h1 := le_zero_of_sepAssumption1_left hA1 t
    have h2 := le_zero_of_sepAssumption1_right hA1 (-t)
    linarith [mul_nonpos_of_nonneg_of_nonpos hm h2]
  simp only [smul_eq_mul, sepXiReal_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨t, rfl⟩
  have hle₁ : h₁ t + m₁ * h₂ (-t) ≤ sepXiReal h₁ h₂ m₁ :=
    le_csSup (hbdd m₁ hm₁) (Set.mem_range_self t)
  have hle₂ : h₁ t + m₂ * h₂ (-t) ≤ sepXiReal h₁ h₂ m₂ :=
    le_csSup (hbdd m₂ hm₂) (Set.mem_range_self t)
  have hlin : h₁ t + (a * m₁ + b * m₂) * h₂ (-t) =
      a * (h₁ t + m₁ * h₂ (-t)) + b * (h₁ t + m₂ * h₂ (-t)) := by
    linear_combination -h₁ t * hab
  dsimp only
  rw [hlin]
  dsimp [sepXiReal] at hle₁ hle₂
  nlinarith

/-! ### Section 2: Function-space Separable-GAN objective and exact value formula -/

/-- Empirical function-space Separable-GAN inner objective for discriminator `f`:
`\frac{1}{2n} \sum_{i=1}^n (h_1(f(x_i)) + h_2(-f(y_i)))`. -/
def empSepDiscObj {n d : ℕ} (h₁ h₂ : ℝ → ℝ)
    (X Y : Fin n → EuclideanSpace ℝ (Fin d))
    (f : C(EuclideanSpace ℝ (Fin d), ℝ)) : ℝ :=
  (1 / (2 * (n : ℝ))) * ∑ i : Fin n, (h₁ (f (X i)) + h₂ (-f (Y i)))

lemma empSepDiscObj_def {n d : ℕ} (h₁ h₂ : ℝ → ℝ)
    (X Y : Fin n → EuclideanSpace ℝ (Fin d))
    (f : C(EuclideanSpace ℝ (Fin d), ℝ)) :
    empSepDiscObj h₁ h₂ X Y f =
      (1 / (2 * (n : ℝ))) * ∑ i : Fin n, (h₁ (f (X i)) + h₂ (-f (Y i))) := by rfl

/-- Empirical function-space Separable-GAN outer loss `g_{\mathrm{SP}}(Y)`:
`\sup_{f \in C(\mathbb{R}^d, \mathbb{R})}
  \frac{1}{2n} \sum_{i=1}^n (h_1(f(x_i)) + h_2(-f(y_i)))`. -/
def empSepLoss {n d : ℕ} (h₁ h₂ : ℝ → ℝ)
    (X Y : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup (Set.range (empSepDiscObj h₁ h₂ X Y))

lemma empSepLoss_def {n d : ℕ} (h₁ h₂ : ℝ → ℝ)
    (X Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    empSepLoss h₁ h₂ X Y = sSup (Set.range (empSepDiscObj h₁ h₂ X Y)) := by rfl

/-- Mode multiplicity `m_i(Y) = |\{j \in \{1, \dots, n\} : y_j = x_i\}|` of real sample `X i`
in generated configuration `Y`. -/
def modeMultiplicity {n d : ℕ} (X Y : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun j : Fin n ↦ Y j = X i)).card

lemma modeMultiplicity_def {n d : ℕ} (X Y : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    modeMultiplicity X Y i = (Finset.univ.filter (fun j : Fin n ↦ Y j = X i)).card := by rfl

theorem modeMultiplicity_le {n d : ℕ} (X Y : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    modeMultiplicity X Y i ≤ n := by
  simpa [modeMultiplicity] using Finset.card_filter_le (Finset.univ : Finset (Fin n))
    (fun j : Fin n ↦ Y j = X i)

/-- Continuous interpolation on any finite subset of a metric space: given a finite set `S` and any
target function `g : E → ℝ`, there is a continuous map `f : C(E, ℝ)` agreeing with `g` on `S`. -/
private theorem exists_continuousMap_eq_on_finset {E : Type*} [MetricSpace E]
    (S : Finset E) (g : E → ℝ) :
    ∃ f : C(E, ℝ), ∀ z ∈ S, f z = g z := by
  classical
  refine ⟨⟨fun x ↦ ∑ u ∈ S, g u * ∏ w ∈ S.erase u, (dist x w / dist u w), by fun_prop⟩, ?_⟩
  intro z hz
  change (∑ u ∈ S, g u * ∏ w ∈ S.erase u, (dist z w / dist u w)) = g z
  rw [Finset.sum_eq_single z]
  · have hprod : (∏ w ∈ S.erase z, (dist z w / dist z w)) = 1 :=
      Finset.prod_eq_one fun w hw ↦ div_self (dist_ne_zero.mpr (Finset.mem_erase.mp hw).1.symm)
    rw [hprod, mul_one]
  · intro u _ huz
    have hprod : (∏ w ∈ S.erase u, (dist z w / dist u w)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨huz.symm, hz⟩) (by simp)
    rw [hprod, mul_zero]
  · exact fun hz_not ↦ (hz_not hz).elim

/-- Pairwise disjointness of the mode fibers `M_i = \{j : Y j = X i\}` when `X` is injective. -/
private theorem pairwiseDisjoint_modeFibers {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun i : Fin n ↦ Finset.univ.filter (fun j : Fin n ↦ Y j = X i)) := by
  intro i₁ _ i₂ _ hi₁₂
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  exact hi₁₂ (hX ((Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2))

/-- The union of the mode fibers `M_i` is the set of indices `j` with `Y j ∈ Set.range X`. -/
private theorem biUnion_modeFibers_eq_filter {n d : ℕ}
    (X Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    (Finset.univ : Finset (Fin n)).biUnion
      (fun i : Fin n ↦ Finset.univ.filter (fun j : Fin n ↦ Y j = X i)) =
      Finset.univ.filter (fun j : Fin n ↦ ∃ i : Fin n, Y j = X i) := by
  ext j; simp [eq_comm]

/-- Sum of mode multiplicities equals the number of generated points landing in `Set.range X`. -/
theorem sum_modeMultiplicity_eq_card_filter {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin n, modeMultiplicity X Y i =
      (Finset.univ.filter (fun j : Fin n ↦ ∃ i : Fin n, Y j = X i)).card := by
  classical
  rw [← biUnion_modeFibers_eq_filter X Y, Finset.card_biUnion (pairwiseDisjoint_modeFibers hX Y)]
  rfl

theorem sum_modeMultiplicity_le {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin n, modeMultiplicity X Y i ≤ n := by
  rw [sum_modeMultiplicity_eq_card_filter hX Y]
  simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n))
    (fun j : Fin n ↦ ∃ i : Fin n, Y j = X i)

theorem sum_modeMultiplicity_eq_of_forall_mem_range {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    {Y : Fin n → EuclideanSpace ℝ (Fin d)} (hY : ∀ j : Fin n, Y j ∈ Set.range X) :
    ∑ i : Fin n, modeMultiplicity X Y i = n := by
  rw [sum_modeMultiplicity_eq_card_filter hX Y]
  have hfilter :
      Finset.univ.filter (fun j : Fin n ↦ ∃ i : Fin n, Y j = X i) = Finset.univ := by
    rw [Finset.filter_eq_self]
    intro j _; rcases hY j with ⟨i, hi⟩; exact ⟨i, hi.symm⟩
  simp [hfilter]

/-- Algebraic fiber decomposition of the inner discriminator sum into matched modes and unmatched
generated points. -/
private theorem sum_disc_terms_eq_mode_decomp {n d : ℕ} (h₁ h₂ : ℝ → ℝ)
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (Y : Fin n → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∑ i : Fin n, (h₁ (f (X i)) + h₂ (-f (Y i))) =
      (∑ i : Fin n, (h₁ (f (X i)) + (modeMultiplicity X Y i : ℝ) * h₂ (-f (X i)))) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬∃ i : Fin n, Y j = X i), h₂ (-f (Y j)) := by
  classical
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, add_assoc]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun j : Fin n ↦ ∃ i : Fin n, Y j = X i) (f := fun j : Fin n ↦ h₂ (-f (Y j)))]
  congr 1
  rw [← biUnion_modeFibers_eq_filter X Y, Finset.sum_biUnion (pairwiseDisjoint_modeFibers hX Y)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcongr :
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ Y j = X i), h₂ (-f (Y j)) =
        ∑ _j ∈ Finset.univ.filter (fun j : Fin n ↦ Y j = X i), h₂ (-f (X i)) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rfl

/-- Exact reduction of the empirical Separable-GAN outer loss:
`g_{\mathrm{SP}}(Y) = \frac{1}{2n} \sum_{i=1}^n \xi(m_i(Y))`. -/
theorem empSepLoss_eq_sum_sepXi {n d : ℕ} {h₁ h₂ : ℝ → ℝ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (hA1 : SepAssumption1 h₁ h₂) (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    empSepLoss h₁ h₂ X Y =
      (1 / (2 * (n : ℝ))) * ∑ i : Fin n, sepXi h₁ h₂ (modeMultiplicity X Y i) := by
  classical
  rcases eq_or_ne n 0 with rfl | hn0
  · have hrange : Set.range (empSepDiscObj h₁ h₂ X Y) = {0} := by
      ext v; simp [empSepDiscObj, eq_comm]
    simp [empSepLoss, hrange]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hcoeff_pos : (0 : ℝ) < 1 / (2 * (n : ℝ)) := by positivity
    have hupper : ∀ f : C(EuclideanSpace ℝ (Fin d), ℝ),
        empSepDiscObj h₁ h₂ X Y f ≤
          (1 / (2 * (n : ℝ))) * ∑ i : Fin n, sepXi h₁ h₂ (modeMultiplicity X Y i) := by
      intro f
      rw [empSepDiscObj, sum_disc_terms_eq_mode_decomp h₁ h₂ hX Y f]
      refine mul_le_mul_of_nonneg_left ?_ hcoeff_pos.le
      have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
        le_sepXi hA1 (modeMultiplicity X Y i) (f (X i))
      have h2 := Finset.sum_nonpos fun j
        (_ : j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬∃ i : Fin n, Y j = X i)) ↦
        le_zero_of_sepAssumption1_right hA1 (-f (Y j))
      linarith
    have hbdd : BddAbove (Set.range (empSepDiscObj h₁ h₂ X Y)) :=
      ⟨_, by rintro _ ⟨f, rfl⟩; exact hupper f⟩
    have hle : empSepLoss h₁ h₂ X Y ≤
        (1 / (2 * (n : ℝ))) * ∑ i : Fin n, sepXi h₁ h₂ (modeMultiplicity X Y i) :=
      csSup_le (Set.range_nonempty _) (by rintro _ ⟨f, rfl⟩; exact hupper f)
    refine le_antisymm hle (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    have hη_pos : 0 < ε * (n : ℝ) / ((n : ℝ) + 1) := by positivity
    set η : ℝ := ε * (n : ℝ) / ((n : ℝ) + 1)
    have h_exists_t : ∀ i : Fin n, ∃ t : ℝ,
        sepXi h₁ h₂ (modeMultiplicity X Y i) - η <
          h₁ t + (modeMultiplicity X Y i : ℝ) * h₂ (-t) := by
      intro i
      have hlt : sepXi h₁ h₂ (modeMultiplicity X Y i) - η <
          sSup (Set.range (fun t : ℝ ↦ h₁ t + (modeMultiplicity X Y i : ℝ) * h₂ (-t))) := by
        change sepXi h₁ h₂ (modeMultiplicity X Y i) - η < sepXi h₁ h₂ (modeMultiplicity X Y i)
        linarith
      rcases exists_lt_of_lt_csSup (Set.range_nonempty _) hlt with ⟨_, ⟨t, rfl⟩, ht⟩
      exact ⟨t, ht⟩
    choose t ht using h_exists_t
    have h_exists_c : ∃ c : ℝ, -η < h₂ (-c) := by
      have hlt : -η < sSup (Set.range h₂) := by rw [hA1.2.2]; linarith
      rcases exists_lt_of_lt_csSup (Set.range_nonempty _) hlt with ⟨_, ⟨u, rfl⟩, hu⟩
      exact ⟨-u, by simpa using hu⟩
    rcases h_exists_c with ⟨c, hc⟩
    let S : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image X ∪ Finset.univ.image Y
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
      if h : ∃ i : Fin n, X i = z then t (Classical.choose h) else c
    rcases exists_continuousMap_eq_on_finset S g with ⟨f, hf⟩
    have hfX : ∀ i : Fin n, f (X i) = t i := by
      intro i
      rw [hf (X i) (Finset.mem_union_left _ (Finset.mem_image_of_mem X (Finset.mem_univ i)))]
      dsimp only [g]
      split_ifs with hex
      · exact congrArg t (hX (Classical.choose_spec hex))
      · exact (hex ⟨i, rfl⟩).elim
    have hfY : ∀ j : Fin n, (¬∃ i : Fin n, Y j = X i) → f (Y j) = c := by
      intro j hj
      rw [hf (Y j) (Finset.mem_union_right _ (Finset.mem_image_of_mem Y (Finset.mem_univ j)))]
      dsimp only [g]
      split_ifs with hex
      · rcases hex with ⟨i, hi⟩; exact (hj ⟨i, hi.symm⟩).elim
      · rfl
    have hsum_lower :
        (∑ i : Fin n, sepXi h₁ h₂ (modeMultiplicity X Y i)) - 2 * (n : ℝ) * η ≤
          ∑ i : Fin n, (h₁ (f (X i)) + h₂ (-f (Y i))) := by
      rw [sum_disc_terms_eq_mode_decomp h₁ h₂ hX Y f]
      have hpart1 :
          (∑ i : Fin n, sepXi h₁ h₂ (modeMultiplicity X Y i)) - (n : ℝ) * η ≤
            ∑ i : Fin n, (h₁ (f (X i)) + (modeMultiplicity X Y i : ℝ) * h₂ (-f (X i))) := by
        have hstep : ∑ i : Fin n, (sepXi h₁ h₂ (modeMultiplicity X Y i) - η) ≤
            ∑ i : Fin n, (h₁ (f (X i)) + (modeMultiplicity X Y i : ℝ) * h₂ (-f (X i))) :=
          Finset.sum_le_sum fun i _ ↦ by rw [hfX i]; exact (ht i).le
        simpa [Finset.sum_sub_distrib] using hstep
      let U := Finset.univ.filter (fun j : Fin n ↦ ¬∃ i : Fin n, Y j = X i)
      have hU_card : (U.card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset (Fin n))
          (fun j : Fin n ↦ ¬∃ i : Fin n, Y j = X i)).trans (by simp)
      have hpart2 : -(n : ℝ) * η ≤ ∑ j ∈ U, h₂ (-f (Y j)) := by
        have hstep : ∑ _j ∈ U, (-η) ≤ ∑ j ∈ U, h₂ (-f (Y j)) :=
          Finset.sum_le_sum fun j hj ↦ by rw [hfY j (Finset.mem_filter.mp hj).2]; exact hc.le
        simp only [Finset.sum_const, nsmul_eq_mul] at hstep
        nlinarith
      linarith
    have hobj_lower :
        (1 / (2 * (n : ℝ))) * ∑ i : Fin n, sepXi h₁ h₂ (modeMultiplicity X Y i) - η ≤
          empSepDiscObj h₁ h₂ X Y f := by
      rw [empSepDiscObj]
      have hmul := mul_le_mul_of_nonneg_left hsum_lower hcoeff_pos.le
      have hsimpl : (1 / (2 * (n : ℝ))) * (2 * (n : ℝ) * η) = η := by field_simp [hn_pos.ne']
      linarith
    have hη_le_ε : η ≤ ε := by
      dsimp [η]; rw [div_le_iff₀ (by positivity)]; linarith
    have hsup : empSepDiscObj h₁ h₂ X Y f ≤ empSepLoss h₁ h₂ X Y :=
      le_csSup hbdd (Set.mem_range_self f)
    linarith

theorem empSepLoss_nonpos {n d : ℕ} {h₁ h₂ : ℝ → ℝ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (hA1 : SepAssumption1 h₁ h₂) (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    empSepLoss h₁ h₂ X Y ≤ 0 := by
  rw [empSepLoss_eq_sum_sepXi hX hA1 Y]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (Finset.sum_nonpos fun i _ ↦ sepXi_nonpos hA1 (modeMultiplicity X Y i))

/-! ### Section 3: Theorem 1 — Global minimum and `n^n - n!` sub-optimal strict local minima -/

/-- Global lower bound on the Separable-GAN outer loss:
`g_{\mathrm{SP}}(Y) \ge \frac{1}{2} \xi(1)`. -/
theorem half_sepXi_one_le_empSepLoss {n d : ℕ} {h₁ h₂ : ℝ → ℝ}
    (hn : 1 ≤ n) {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (hA1 : SepAssumption1 h₁ h₂) (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    (1 / 2 : ℝ) * sepXi h₁ h₂ 1 ≤ empSepLoss h₁ h₂ X Y := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [empSepLoss_eq_sum_sepXi hX hA1 Y]
  have h1 : ∑ i : Fin n, (modeMultiplicity X Y i : ℝ) * sepXi h₁ h₂ 1 ≤
      ∑ i : Fin n, sepXi h₁ h₂ (modeMultiplicity X Y i) :=
    Finset.sum_le_sum fun i _ ↦ mul_sepXi_one_le_sepXi hA1 (modeMultiplicity X Y i)
  rw [← Finset.sum_mul, ← Nat.cast_sum] at h1
  have hsum_le : ((∑ i : Fin n, modeMultiplicity X Y i : ℕ) : ℝ) ≤ (n : ℝ) :=
    Nat.cast_le.mpr (sum_modeMultiplicity_le hX Y)
  have h2 : (n : ℝ) * sepXi h₁ h₂ 1 ≤
      ((∑ i : Fin n, modeMultiplicity X Y i : ℕ) : ℝ) * sepXi h₁ h₂ 1 :=
    mul_le_mul_of_nonpos_right hsum_le (sepXi_nonpos hA1 1)
  have h4 := mul_le_mul_of_nonneg_left (h2.trans h1) (by positivity : (0 : ℝ) ≤ 1 / (2 * (n : ℝ)))
  have h5 : (1 / (2 * (n : ℝ))) * ((n : ℝ) * sepXi h₁ h₂ 1) = (1 / 2 : ℝ) * sepXi h₁ h₂ 1 := by
    field_simp [hn_pos.ne']
  linarith

/-- Characterization of `Set.range Y = Set.range X` in terms of mode multiplicities when `X` is
injective. -/
theorem range_eq_range_iff_forall_modeMultiplicity_eq_one {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    Set.range Y = Set.range X ↔ ∀ i : Fin n, modeMultiplicity X Y i = 1 := by
  classical
  constructor
  · intro hrange
    have hY_mem : ∀ j : Fin n, Y j ∈ Set.range X := fun j ↦ hrange ▸ Set.mem_range_self j
    have hX_mem : ∀ i : Fin n, 1 ≤ modeMultiplicity X Y i := by
      intro i
      rcases (hrange.symm ▸ Set.mem_range_self i : X i ∈ Set.range Y) with ⟨j, hj⟩
      exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    have hsum := sum_modeMultiplicity_eq_of_forall_mem_range hX hY_mem
    have h_eq : ∀ i ∈ (Finset.univ : Finset (Fin n)), 1 = modeMultiplicity X Y i :=
      (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hX_mem i).mp (by simp [hsum])
    exact fun i ↦ (h_eq i (Finset.mem_univ i)).symm
  · intro hones
    have hsum : ∑ i : Fin n, modeMultiplicity X Y i = n := by simp [hones]
    rw [sum_modeMultiplicity_eq_card_filter hX Y] at hsum
    have hfilter_eq :
        Finset.univ.filter (fun j : Fin n ↦ ∃ i : Fin n, Y j = X i) = Finset.univ :=
      Finset.eq_univ_of_card _ (hsum.trans (Fintype.card_fin n).symm)
    ext z
    constructor
    · rintro ⟨j, rfl⟩
      have hj : j ∈ Finset.univ.filter (fun j : Fin n ↦ ∃ i : Fin n, Y j = X i) := by
        rw [hfilter_eq]; exact Finset.mem_univ j
      rcases (Finset.mem_filter.mp hj).2 with ⟨i, hi⟩
      exact ⟨i, hi.symm⟩
    · rintro ⟨i, rfl⟩
      have hpos : 0 < (Finset.univ.filter (fun j : Fin n ↦ Y j = X i)).card := by
        change 0 < modeMultiplicity X Y i; rw [hones i]; exact Nat.zero_lt_one
      rcases Finset.card_pos.mp hpos with ⟨j, hj⟩
      exact ⟨j, (Finset.mem_filter.mp hj).2⟩

/-- General characterization of the global minimum `\frac{1}{2}\xi(1)` under `sepXi h₁ h₂ 1 < 0`
(which applies both under Assumption 4.3 and directly to Hinge-GAN). -/
theorem empSepLoss_eq_half_sepXi_one_iff_of_sepXi_one_lt_zero {n d : ℕ} {h₁ h₂ : ℝ → ℝ}
    (hn : 1 ≤ n) {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (hA1 : SepAssumption1 h₁ h₂) (hA2 : SepAssumption2 h₁ h₂ n)
    (hXi1 : sepXi h₁ h₂ 1 < 0) (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    empSepLoss h₁ h₂ X Y = (1 / 2 : ℝ) * sepXi h₁ h₂ 1 ↔ Set.range Y = Set.range X := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [range_eq_range_iff_forall_modeMultiplicity_eq_one hX Y]
  constructor
  · intro heq
    rw [empSepLoss_eq_sum_sepXi hX hA1 Y] at heq
    have hsum_eq : ∑ i : Fin n, sepXi h₁ h₂ (modeMultiplicity X Y i) = (n : ℝ) * sepXi h₁ h₂ 1 := by
      have h := congrArg (fun v : ℝ ↦ (2 * (n : ℝ)) * v) heq
      have h1 : (2 * (n : ℝ)) * ((1 / (2 * (n : ℝ))) *
          ∑ i : Fin n, sepXi h₁ h₂ (modeMultiplicity X Y i)) =
          ∑ i : Fin n, sepXi h₁ h₂ (modeMultiplicity X Y i) := by field_simp [hn_pos.ne']
      linarith
    have hterm_le : ∀ i : Fin n,
        (modeMultiplicity X Y i : ℝ) * sepXi h₁ h₂ 1 ≤ sepXi h₁ h₂ (modeMultiplicity X Y i) :=
      fun i ↦ mul_sepXi_one_le_sepXi hA1 (modeMultiplicity X Y i)
    have hsum1 : ((∑ i : Fin n, modeMultiplicity X Y i : ℕ) : ℝ) * sepXi h₁ h₂ 1 ≤
        ∑ i : Fin n, sepXi h₁ h₂ (modeMultiplicity X Y i) := by
      rw [Nat.cast_sum, Finset.sum_mul]; exact Finset.sum_le_sum fun i _ ↦ hterm_le i
    have hsum_le_n : ((∑ i : Fin n, modeMultiplicity X Y i : ℕ) : ℝ) ≤ (n : ℝ) :=
      Nat.cast_le.mpr (sum_modeMultiplicity_le hX Y)
    have hsum2 := mul_le_mul_of_nonpos_right hsum_le_n hXi1.le
    have hsum_card_eq : ∑ i : Fin n, modeMultiplicity X Y i = n := by
      have hcast_eq : ((∑ i : Fin n, modeMultiplicity X Y i : ℕ) : ℝ) = (n : ℝ) := by nlinarith
      exact_mod_cast hcast_eq
    have h_each_eq : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        (modeMultiplicity X Y i : ℝ) * sepXi h₁ h₂ 1 =
          sepXi h₁ h₂ (modeMultiplicity X Y i) := by
      refine (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hterm_le i).mp ?_
      rw [← Finset.sum_mul, ← Nat.cast_sum, hsum_card_eq, hsum_eq]
    have h_le_one : ∀ i : Fin n, modeMultiplicity X Y i ≤ 1 := by
      intro i; by_contra hgt; push Not at hgt
      have hstrict := hA2 (modeMultiplicity X Y i) hgt (modeMultiplicity_le X Y i)
      linarith [h_each_eq i (Finset.mem_univ i)]
    have h_eq_one : ∀ i ∈ (Finset.univ : Finset (Fin n)), modeMultiplicity X Y i = 1 :=
      (Finset.sum_eq_sum_iff_of_le (g := fun _ ↦ (1 : ℕ)) fun i _ ↦ h_le_one i).mp
        (by simpa using hsum_card_eq)
    exact fun i ↦ h_eq_one i (Finset.mem_univ i)
  · intro hones
    rw [empSepLoss_eq_sum_sepXi hX hA1 Y]
    simp only [hones, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']

/-- Theorem 1(i): The global minimal value of `empSepLoss h₁ h₂ X` is `\frac{1}{2}\xi(1)`, achieved
if and only if `\mathrm{range}(Y) = \mathrm{range}(X)`. -/
theorem empSepLoss_eq_half_sepXi_one_iff {n d : ℕ} {h₁ h₂ : ℝ → ℝ}
    (hn : 1 ≤ n) {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (hA1 : SepAssumption1 h₁ h₂) (hA2 : SepAssumption2 h₁ h₂ n) (hA3 : SepAssumption3 h₁ h₂ n)
    (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    empSepLoss h₁ h₂ X Y = (1 / 2 : ℝ) * sepXi h₁ h₂ 1 ↔ Set.range Y = Set.range X :=
  empSepLoss_eq_half_sepXi_one_iff_of_sepXi_one_lt_zero hn hX hA1 hA2
    (sepXi_one_lt_zero hA1 hA3 hn) Y

/-- The sign-inverted formula `-\frac{1}{2}\xi(1) > 0` printed in `sec3_main_resut.tex:46` is
strictly greater than `empSepLoss h₁ h₂ X Y ≤ 0` for every configuration `Y`. -/
theorem empSepLoss_lt_neg_half_sepXi_one {n d : ℕ} {h₁ h₂ : ℝ → ℝ}
    (hn : 1 ≤ n) {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (hA1 : SepAssumption1 h₁ h₂) (hA3 : SepAssumption3 h₁ h₂ n)
    (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    empSepLoss h₁ h₂ X Y < -(1 / 2 : ℝ) * sepXi h₁ h₂ 1 := by
  linarith [empSepLoss_nonpos hX hA1 Y, sepXi_one_lt_zero hA1 hA3 hn]

/-- The set `Q(X)` of mode-collapsed generated configurations `Y`: every `Y_j` lies in
`{X_1, \dots, X_n}`, and `Y_j = Y_k` for some `j ≠ k` (i.e., `Y` is not injective). -/
def modeCollapsedSet {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
  {Y | (∀ i : Fin n, Y i ∈ Set.range X) ∧ ¬Function.Injective Y}

lemma modeCollapsedSet_def {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    modeCollapsedSet X = {Y | (∀ i : Fin n, Y i ∈ Set.range X) ∧ ¬Function.Injective Y} := by rfl

@[simp]
theorem mem_modeCollapsedSet_iff {n d : ℕ} {X Y : Fin n → EuclideanSpace ℝ (Fin d)} :
    Y ∈ modeCollapsedSet X ↔ (∀ i : Fin n, Y i ∈ Set.range X) ∧ ¬Function.Injective Y := by rfl

/-- In a sufficiently small neighborhood of `Y`, no coordinate `Y' j` can newly hit a mode `X i`
that `Y j` did not already occupy. -/
private theorem eventually_eq_mode_imp {n d : ℕ}
    (X Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∀ᶠ Y' : Fin n → EuclideanSpace ℝ (Fin d) in 𝓝 Y,
      ∀ j i : Fin n, Y' j = X i → Y j = X i := by
  rw [eventually_all]; intro j; rw [eventually_all]; intro i
  by_cases hij : Y j = X i
  · exact Eventually.of_forall fun _ _ ↦ hij
  · have hopen : IsOpen {Y' : Fin n → EuclideanSpace ℝ (Fin d) | Y' j ≠ X i} :=
      isOpen_ne.preimage (continuous_apply j)
    exact Filter.mem_of_superset (hopen.mem_nhds hij) fun _ hY' hEq ↦ (hY' hEq).elim

/-- Under Assumption 4.1 alone, every configuration `Y` supported in `Set.range X` is a local
minimum of `empSepLoss h₁ h₂ X`. -/
theorem isLocalMin_empSepLoss_of_forall_mem_range {n d : ℕ} {h₁ h₂ : ℝ → ℝ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (hA1 : SepAssumption1 h₁ h₂) {Y : Fin n → EuclideanSpace ℝ (Fin d)} :
    IsLocalMin (empSepLoss h₁ h₂ X) Y := by
  rw [IsLocalMin, IsMinFilter]
  filter_upwards [eventually_eq_mode_imp X Y] with Y' hY'
  rw [empSepLoss_eq_sum_sepXi hX hA1 Y, empSepLoss_eq_sum_sepXi hX hA1 Y']
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ sepXi_antitone hA1 ?_)
    (by positivity)
  refine Finset.card_le_card fun j hj ↦ ?_
  rw [Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, hY' j i hj.2⟩

/-- Theorem 1(ii), local optimality: if every `Y j ∈ Set.range X`, then under Assumptions 4.1 and
4.3, `Y` is a strict local minimum of `empSepLoss h₁ h₂ X`. -/
theorem isStrictLocalMin_empSepLoss_of_forall_mem_range {n d : ℕ} {h₁ h₂ : ℝ → ℝ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (hA1 : SepAssumption1 h₁ h₂) (hA3 : SepAssumption3 h₁ h₂ n)
    {Y : Fin n → EuclideanSpace ℝ (Fin d)} (hY : ∀ j : Fin n, Y j ∈ Set.range X) :
    IsStrictLocalMin (empSepLoss h₁ h₂ X) Y := by
  rw [isStrictLocalMin_iff]
  filter_upwards [eventually_eq_mode_imp X Y] with Y' hY' hne
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin n, Y' j ≠ Y j := Function.ne_iff.mp hne
  rcases hY j₀ with ⟨i₀, hi₀⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos j₀)
  have hle_mult : ∀ i : Fin n, modeMultiplicity X Y' i ≤ modeMultiplicity X Y i := fun i ↦
    Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hj).1, hY' j i (Finset.mem_filter.mp hj).2⟩
  have hlt_mult : modeMultiplicity X Y' i₀ < modeMultiplicity X Y i₀ := by
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
    · exact fun j hj ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hj).1, hY' j i₀ (Finset.mem_filter.mp hj).2⟩
    · refine ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hi₀.symm⟩, ?_⟩
      rw [Finset.mem_filter]; rintro ⟨_, hEq⟩; exact hj₀ (hEq.trans hi₀)
  rw [empSepLoss_eq_sum_sepXi hX hA1 Y, empSepLoss_eq_sum_sepXi hX hA1 Y']
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  refine Finset.sum_lt_sum (fun i _ ↦ sepXi_antitone hA1 (hle_mult i))
    ⟨i₀, Finset.mem_univ i₀, ?_⟩
  exact strictAntiOn_sepXi hA1 hA3 ((hle_mult i₀).trans (modeMultiplicity_le X Y i₀))
    (modeMultiplicity_le X Y i₀) hlt_mult

/-- A non-injective map `Y : Fin n → EuclideanSpace ℝ (Fin d)` cannot have range equal to that of
an injective map `X : Fin n → EuclideanSpace ℝ (Fin d)`. -/
private theorem range_ne_range_of_not_injective {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    {Y : Fin n → EuclideanSpace ℝ (Fin d)} (hY : ¬Function.Injective Y) :
    Set.range Y ≠ Set.range X := by
  intro hrange
  rw [range_eq_range_iff_forall_modeMultiplicity_eq_one hX Y] at hrange
  apply hY
  intro j₁ j₂ hj
  have hsum : ∑ i : Fin n, modeMultiplicity X Y i = n := by simp [hrange]
  rw [sum_modeMultiplicity_eq_card_filter hX Y] at hsum
  have hfilter :
      Finset.univ.filter (fun j : Fin n ↦ ∃ i : Fin n, Y j = X i) = Finset.univ :=
    Finset.eq_univ_of_card _ (hsum.trans (Fintype.card_fin n).symm)
  have hj₁ : j₁ ∈ Finset.univ.filter (fun j : Fin n ↦ ∃ i : Fin n, Y j = X i) := by
    rw [hfilter]; exact Finset.mem_univ j₁
  rcases (Finset.mem_filter.mp hj₁).2 with ⟨i, hi⟩
  have hcard : (Finset.univ.filter (fun j : Fin n ↦ Y j = X i)).card ≤ 1 := by
    change modeMultiplicity X Y i ≤ 1; rw [hrange i]
  exact Finset.card_le_one.mp hcard
    j₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hi⟩)
    j₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, hj.symm.trans hi⟩)

/-- Theorem 1(ii): Every mode-collapsed configuration `Y ∈ modeCollapsedSet X` is a sub-optimal
strict local minimum of `empSepLoss h₁ h₂ X`. -/
theorem isStrictLocalMin_and_suboptimal_of_mem_modeCollapsedSet {n d : ℕ} {h₁ h₂ : ℝ → ℝ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (hA1 : SepAssumption1 h₁ h₂) (hA2 : SepAssumption2 h₁ h₂ n) (hA3 : SepAssumption3 h₁ h₂ n)
    {Y : Fin n → EuclideanSpace ℝ (Fin d)} (hY : Y ∈ modeCollapsedSet X) :
    IsStrictLocalMin (empSepLoss h₁ h₂ X) Y ∧
      (1 / 2 : ℝ) * sepXi h₁ h₂ 1 < empSepLoss h₁ h₂ X Y := by
  refine ⟨isStrictLocalMin_empSepLoss_of_forall_mem_range hX hA1 hA3 hY.1, ?_⟩
  have hn : 1 ≤ n := by
    by_contra hlt
    have hn0 : n = 0 := by omega
    subst hn0
    exact hY.2 (Function.injective_of_subsingleton Y)
  have hle := half_sepXi_one_le_empSepLoss hn hX hA1 Y
  have hne : empSepLoss h₁ h₂ X Y ≠ (1 / 2 : ℝ) * sepXi h₁ h₂ 1 := by
    rw [ne_eq, empSepLoss_eq_half_sepXi_one_iff hn hX hA1 hA2 hA3 Y]
    exact range_ne_range_of_not_injective hX hY.2
  exact lt_of_le_of_ne hle hne.symm

/-- `modeCollapsedSet X` is the image of non-injective index maps `σ : Fin n → Fin n` under
post-composition with `X`. -/
private theorem modeCollapsedSet_eq_image {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X) :
    modeCollapsedSet X =
      (fun σ : Fin n → Fin n ↦ X ∘ σ) '' {σ : Fin n → Fin n | ¬Function.Injective σ} := by
  ext Y
  constructor
  · rintro ⟨hY_range, hY_inj⟩
    choose σ hσ using hY_range
    have hY_eq : X ∘ σ = Y := funext hσ
    exact ⟨σ, fun hσ_inj ↦ hY_inj (hY_eq ▸ hX.comp hσ_inj), hY_eq⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨fun i ↦ ⟨σ i, rfl⟩, fun hcomp ↦ hσ ((hX.of_comp_iff σ).mp hcomp)⟩

theorem finite_modeCollapsedSet {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    (modeCollapsedSet X).Finite := by
  classical
  refine (Finset.univ.image (fun σ : Fin n → Fin n ↦ X ∘ σ)).finite_toSet.subset ?_
  rintro Y ⟨hY_range, _⟩
  choose σ hσ using hY_range
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, funext hσ⟩)

/-- Theorem 1(ii), cardinality of mode-collapsed configurations: for `n` distinct data points
`X_1, \dots, X_n`, there are `n^n - n!` mode-collapsed configurations in `modeCollapsedSet X`. -/
theorem ncard_modeCollapsedSet_eq {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X) :
    Set.ncard (modeCollapsedSet X) = n ^ n - Nat.factorial n := by
  classical
  rw [modeCollapsedSet_eq_image hX]
  have hcomp_inj : Function.Injective (fun σ : Fin n → Fin n ↦ X ∘ σ) :=
    fun _ _ hEq ↦ funext fun i ↦ hX (congrFun hEq i)
  rw [Set.ncard_image_of_injective _ hcomp_inj]
  have hcompl :
      ({σ : Fin n → Fin n | ¬Function.Injective σ} : Set (Fin n → Fin n)) =
        ({σ : Fin n → Fin n | Function.Injective σ} : Set (Fin n → Fin n))ᶜ := by ext σ; simp
  rw [hcompl, Set.ncard_compl]
  have htotal : Nat.card (Fin n → Fin n) = n ^ n := by simp [Nat.card_eq_fintype_card]
  have hinj_eq :
      ({σ : Fin n → Fin n | Function.Injective σ} : Set (Fin n → Fin n)) =
        Set.range (fun e : Fin n ↪ Fin n ↦ (e : Fin n → Fin n)) := by
    ext σ; exact ⟨fun h ↦ ⟨⟨σ, h⟩, rfl⟩, by rintro ⟨e, rfl⟩; exact e.injective⟩
  have hinj_card :
      Set.ncard ({σ : Fin n → Fin n | Function.Injective σ} : Set (Fin n → Fin n)) =
        Nat.factorial n := by
    rw [hinj_eq, Set.ncard_range_of_injective DFunLike.coe_injective,
      Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin,
      Nat.descFactorial_self]
  rw [htotal, hinj_card]

/-! ### Section 4: Remark 1 — Concrete realizations (JS-GAN, LS-GAN, Hinge-GAN) -/

/-! #### 4.1 JS-GAN (`h_1(t) = h_2(t) = -\log(1 + e^{-t})`) -/

/-- Scalar loss function `h(t) = -\log(1 + e^{-t})` of JS-GAN. -/
def jsScalarLoss (t : ℝ) : ℝ :=
  -Real.log (1 + Real.exp (-t))

lemma jsScalarLoss_def (t : ℝ) :
    jsScalarLoss t = -Real.log (1 + Real.exp (-t)) := by rfl

theorem jsScalarLoss_lt_zero (t : ℝ) : jsScalarLoss t < 0 :=
  neg_lt_zero.mpr (Real.log_pos (by linarith [Real.exp_pos (-t)]))

theorem jsScalarLoss_le_zero (t : ℝ) : jsScalarLoss t ≤ 0 :=
  (jsScalarLoss_lt_zero t).le

theorem sepAssumption1_jsScalarLoss : SepAssumption1 jsScalarLoss jsScalarLoss := by
  have hsup : sSup (Set.range jsScalarLoss) = 0 := by
    have hbdd : BddAbove (Set.range jsScalarLoss) :=
      ⟨0, by rintro _ ⟨t, rfl⟩; exact jsScalarLoss_le_zero t⟩
    refine le_antisymm
      (csSup_le (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact jsScalarLoss_le_zero t))
      (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    have hlog := Real.log_le_sub_one_of_pos (x := 1 + Real.exp (-(-Real.log ε))) (by positivity)
    rw [neg_neg, Real.exp_log hε, add_sub_cancel_left] at hlog
    have hval : -ε ≤ jsScalarLoss (-Real.log ε) := by
      dsimp [jsScalarLoss]; rw [neg_neg, Real.exp_log hε]; linarith
    linarith [le_csSup hbdd (Set.mem_range_self (-Real.log ε))]
  exact sepAssumption1_of_le_zero jsScalarLoss_le_zero hsup jsScalarLoss_le_zero hsup

/-- Exact value of `\xi(m)` for JS-GAN at mode multiplicity `m ≥ 1`:
`\xi(m) = m \log m - (m + 1) \log(m + 1)`, attained at `t = -\log m`. -/
theorem sepXi_jsScalarLoss_eq_at (m : ℕ) (hm : 1 ≤ m) :
    jsScalarLoss (-Real.log (m : ℝ)) + (m : ℝ) * jsScalarLoss (Real.log (m : ℝ)) =
      (m : ℝ) * Real.log (m : ℝ) - ((m : ℝ) + 1) * Real.log ((m : ℝ) + 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  dsimp [jsScalarLoss]
  rw [neg_neg, Real.exp_log hm_pos, Real.exp_neg, Real.exp_log hm_pos]
  have h1 : (1 : ℝ) + ((m : ℝ))⁻¹ = ((m : ℝ) + 1) / (m : ℝ) := by field_simp [hm_pos.ne']
  rw [h1, Real.log_div hm1_pos.ne' hm_pos.ne', add_comm (1 : ℝ) (m : ℝ)]
  ring

/-- Exact closed form of `\xi(m)` for JS-GAN for all `m : ℕ`:
`\xi(m) = m \log m - (m + 1) \log(m + 1)`. -/
theorem sepXi_jsScalarLoss (m : ℕ) :
    sepXi jsScalarLoss jsScalarLoss m =
      (m : ℝ) * Real.log (m : ℝ) - ((m : ℝ) + 1) * Real.log ((m : ℝ) + 1) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [sepXi_zero sepAssumption1_jsScalarLoss]
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hupper : ∀ t : ℝ,
        jsScalarLoss t + (m : ℝ) * jsScalarLoss (-t) ≤
          (m : ℝ) * Real.log (m : ℝ) - ((m : ℝ) + 1) * Real.log ((m : ℝ) + 1) := by
      intro t
      dsimp [jsScalarLoss]; rw [neg_neg]
      have hp_pos : 0 < 1 + Real.exp (-t) := by linarith [Real.exp_pos (-t)]
      have hq_pos : 0 < 1 + Real.exp t := by linarith [Real.exp_pos t]
      set p : ℝ := (1 + Real.exp (-t))⁻¹
      set q : ℝ := (1 + Real.exp t)⁻¹
      have hp : 0 < p := inv_pos.mpr hp_pos
      have hq : 0 < q := inv_pos.mpr hq_pos
      have hpq : p + q = 1 := by
        dsimp [p, q]; rw [Real.exp_neg]
        have he : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
        field_simp [he, hq_pos.ne', hp_pos.ne']; ring
      have h1 := Real.log_le_sub_one_of_pos (mul_pos hm1_pos hp)
      have h2 := Real.log_le_sub_one_of_pos (mul_pos (div_pos hm1_pos hm_pos) hq)
      rw [Real.log_mul hm1_pos.ne' hp.ne', Real.log_inv] at h1
      rw [Real.log_mul (div_pos hm1_pos hm_pos).ne' hq.ne',
        Real.log_div hm1_pos.ne' hm_pos.ne', Real.log_inv] at h2
      have h2m := mul_le_mul_of_nonneg_left h2 hm_pos.le
      have hcancel : (m : ℝ) * ((((m : ℝ) + 1) / (m : ℝ)) * q - 1) =
          ((m : ℝ) + 1) * q - (m : ℝ) := by field_simp [hm_pos.ne']
      have h2m' : (m : ℝ) * Real.log ((m : ℝ) + 1) - (m : ℝ) * Real.log (m : ℝ) -
          (m : ℝ) * Real.log (1 + Real.exp t) ≤ ((m : ℝ) + 1) * q - (m : ℝ) := by linarith
      have hpq_mul : ((m : ℝ) + 1) * p + ((m : ℝ) + 1) * q = (m : ℝ) + 1 := by
        linear_combination ((m : ℝ) + 1) * hpq
      linarith
    refine le_antisymm
      (csSup_le (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact hupper t)) ?_
    rw [← sepXi_jsScalarLoss_eq_at m hm]
    simpa using le_sepXi sepAssumption1_jsScalarLoss m (-Real.log (m : ℝ))

@[simp]
theorem sepXi_jsScalarLoss_one :
    sepXi jsScalarLoss jsScalarLoss 1 = -2 * Real.log 2 := by
  rw [sepXi_jsScalarLoss 1]; norm_num

theorem sepAssumption2_jsScalarLoss (n : ℕ) :
    SepAssumption2 jsScalarLoss jsScalarLoss n := by
  intro m hm _
  have hm_cast : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h0 : jsScalarLoss 0 + (m : ℝ) * jsScalarLoss (-0) = -((m : ℝ) + 1) * Real.log 2 := by
    dsimp [jsScalarLoss]; norm_num; ring
  have hle : -((m : ℝ) + 1) * Real.log 2 ≤ sepXi jsScalarLoss jsScalarLoss m :=
    h0 ▸ le_sepXi sepAssumption1_jsScalarLoss m 0
  rw [sepXi_jsScalarLoss_one]; nlinarith

theorem sepAssumption3_jsScalarLoss (n : ℕ) :
    SepAssumption3 jsScalarLoss jsScalarLoss n := by
  intro m hm _
  refine sepXi_lt_pred_of_eq_at sepAssumption1_jsScalarLoss hm (t := -Real.log (m : ℝ)) ?_
    (jsScalarLoss_lt_zero _)
  rw [sepXi_jsScalarLoss m, ← sepXi_jsScalarLoss_eq_at m hm]; simp

/-- Theorem 1(i) specialized to JS-GAN: the global minimum is `-\log 2`, achieved if and only if
`\mathrm{range}(Y) = \mathrm{range}(X)`. -/
theorem empSepLoss_jsScalarLoss_eq_neg_log_two_iff {n d : ℕ}
    (hn : 1 ≤ n) {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    empSepLoss jsScalarLoss jsScalarLoss X Y = -Real.log 2 ↔ Set.range Y = Set.range X := by
  have hval : (1 / 2 : ℝ) * sepXi jsScalarLoss jsScalarLoss 1 = -Real.log 2 := by
    rw [sepXi_jsScalarLoss_one]; ring
  rw [← hval]
  exact empSepLoss_eq_half_sepXi_one_iff hn hX sepAssumption1_jsScalarLoss
    (sepAssumption2_jsScalarLoss n) (sepAssumption3_jsScalarLoss n) Y

/-- Theorem 1(ii) specialized to JS-GAN: every mode-collapsed configuration `Y ∈ modeCollapsedSet X`
is a sub-optimal strict local minimum with loss strictly exceeding `-\log 2`. -/
theorem isStrictLocalMin_empSepLoss_jsScalarLoss {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    {Y : Fin n → EuclideanSpace ℝ (Fin d)} (hY : Y ∈ modeCollapsedSet X) :
    IsStrictLocalMin (empSepLoss jsScalarLoss jsScalarLoss X) Y ∧
      -Real.log 2 < empSepLoss jsScalarLoss jsScalarLoss X Y := by
  have h := isStrictLocalMin_and_suboptimal_of_mem_modeCollapsedSet hX
    sepAssumption1_jsScalarLoss (sepAssumption2_jsScalarLoss n)
    (sepAssumption3_jsScalarLoss n) hY
  have hval : (1 / 2 : ℝ) * sepXi jsScalarLoss jsScalarLoss 1 = -Real.log 2 := by
    rw [sepXi_jsScalarLoss_one]; ring
  rwa [hval] at h

/-! #### 4.2 LS-GAN (`h_1(t) = -(1 - t)^2, h_2(t) = -t^2`) -/

/-- Real-sample scalar loss `h_1(t) = -(1 - t)^2` of least-squares GAN (LS-GAN). -/
def lsRealScalarLoss (t : ℝ) : ℝ :=
  -(1 - t) ^ 2

lemma lsRealScalarLoss_def (t : ℝ) :
    lsRealScalarLoss t = -(1 - t) ^ 2 := by rfl

/-- Fake-sample scalar loss `h_2(t) = -t^2` of least-squares GAN (LS-GAN). -/
def lsFakeScalarLoss (t : ℝ) : ℝ :=
  -t ^ 2

lemma lsFakeScalarLoss_def (t : ℝ) :
    lsFakeScalarLoss t = -t ^ 2 := by rfl

theorem sepAssumption1_lsScalarLoss : SepAssumption1 lsRealScalarLoss lsFakeScalarLoss := by
  have h1_le : ∀ t : ℝ, lsRealScalarLoss t ≤ 0 := fun t ↦ by
    dsimp [lsRealScalarLoss]; linarith [sq_nonneg (1 - t)]
  have h2_le : ∀ t : ℝ, lsFakeScalarLoss t ≤ 0 := fun t ↦ by
    dsimp [lsFakeScalarLoss]; linarith [sq_nonneg t]
  have h1_sup : sSup (Set.range lsRealScalarLoss) = 0 := by
    refine le_antisymm
      (csSup_le (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact h1_le t)) ?_
    have h0 : lsRealScalarLoss 1 = 0 := by simp [lsRealScalarLoss]
    exact h0 ▸ le_csSup ⟨0, by rintro _ ⟨t, rfl⟩; exact h1_le t⟩ (Set.mem_range_self 1)
  have h2_sup : sSup (Set.range lsFakeScalarLoss) = 0 := by
    refine le_antisymm
      (csSup_le (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact h2_le t)) ?_
    have h0 : lsFakeScalarLoss 0 = 0 := by simp [lsFakeScalarLoss]
    exact h0 ▸ le_csSup ⟨0, by rintro _ ⟨t, rfl⟩; exact h2_le t⟩ (Set.mem_range_self 0)
  exact sepAssumption1_of_le_zero h1_le h1_sup h2_le h2_sup

/-- Exact closed form of `\xi(m)` for LS-GAN:
`\xi(m) = -\frac{m}{m + 1}` for all `m : ℕ`. -/
theorem sepXi_lsScalarLoss (m : ℕ) :
    sepXi lsRealScalarLoss lsFakeScalarLoss m = -(m : ℝ) / ((m : ℝ) + 1) := by
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hident : ∀ t : ℝ,
      lsRealScalarLoss t + (m : ℝ) * lsFakeScalarLoss (-t) =
        -((m : ℝ) + 1) * (t - 1 / ((m : ℝ) + 1)) ^ 2 + (-(m : ℝ) / ((m : ℝ) + 1)) := by
    intro t; dsimp [lsRealScalarLoss, lsFakeScalarLoss]; field_simp [hm1_pos.ne']; ring
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩; dsimp only; rw [hident t]
    linarith [mul_nonneg hm1_pos.le (sq_nonneg (t - 1 / ((m : ℝ) + 1)))]
  · have hat : lsRealScalarLoss (1 / ((m : ℝ) + 1)) +
        (m : ℝ) * lsFakeScalarLoss (-(1 / ((m : ℝ) + 1))) = -(m : ℝ) / ((m : ℝ) + 1) := by
      rw [hident (1 / ((m : ℝ) + 1))]; ring
    exact hat ▸ le_sepXi sepAssumption1_lsScalarLoss m (1 / ((m : ℝ) + 1))

theorem sepAssumption2_lsScalarLoss (n : ℕ) :
    SepAssumption2 lsRealScalarLoss lsFakeScalarLoss n := by
  intro m hm _
  rw [sepXi_lsScalarLoss 1, sepXi_lsScalarLoss m, Nat.cast_one]
  have hm_cast : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h1 : (m : ℝ) * (-(1 : ℝ) / (1 + 1)) = -(m : ℝ) / 2 := by ring
  rw [h1, div_lt_div_iff₀ (by norm_num) hm1_pos]; nlinarith

theorem sepAssumption3_lsScalarLoss (n : ℕ) :
    SepAssumption3 lsRealScalarLoss lsFakeScalarLoss n := by
  intro m hm _
  rw [sepXi_lsScalarLoss m, sepXi_lsScalarLoss (m - 1)]
  have hm_cast : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [Nat.cast_sub hm, Nat.cast_one]
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hm0_pos : (0 : ℝ) < (m : ℝ) - 1 + 1 := by linarith
  rw [div_lt_div_iff₀ hm1_pos hm0_pos]; nlinarith

/-- Theorem 1(i) specialized to LS-GAN: the global minimum is `-1/4`, achieved if and only if
`\mathrm{range}(Y) = \mathrm{range}(X)`. -/
theorem empSepLoss_lsScalarLoss_eq_neg_quarter_iff {n d : ℕ}
    (hn : 1 ≤ n) {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    empSepLoss lsRealScalarLoss lsFakeScalarLoss X Y = -(1 / 4 : ℝ) ↔
      Set.range Y = Set.range X := by
  have hval : (1 / 2 : ℝ) * sepXi lsRealScalarLoss lsFakeScalarLoss 1 = -(1 / 4 : ℝ) := by
    rw [sepXi_lsScalarLoss 1]; norm_num
  rw [← hval]
  exact empSepLoss_eq_half_sepXi_one_iff hn hX sepAssumption1_lsScalarLoss
    (sepAssumption2_lsScalarLoss n) (sepAssumption3_lsScalarLoss n) Y

/-- Theorem 1(ii) specialized to LS-GAN: every mode-collapsed configuration `Y ∈ modeCollapsedSet X`
is a sub-optimal strict local minimum with loss strictly exceeding `-1/4`. -/
theorem isStrictLocalMin_empSepLoss_lsScalarLoss {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    {Y : Fin n → EuclideanSpace ℝ (Fin d)} (hY : Y ∈ modeCollapsedSet X) :
    IsStrictLocalMin (empSepLoss lsRealScalarLoss lsFakeScalarLoss X) Y ∧
      -(1 / 4 : ℝ) < empSepLoss lsRealScalarLoss lsFakeScalarLoss X Y := by
  have h := isStrictLocalMin_and_suboptimal_of_mem_modeCollapsedSet hX
    sepAssumption1_lsScalarLoss (sepAssumption2_lsScalarLoss n)
    (sepAssumption3_lsScalarLoss n) hY
  have hval : (1 / 2 : ℝ) * sepXi lsRealScalarLoss lsFakeScalarLoss 1 = -(1 / 4 : ℝ) := by
    rw [sepXi_lsScalarLoss 1]; norm_num
  rwa [hval] at h

/-! #### 4.3 Hinge-GAN (`h_1(t) = h_2(t) = -\max\{0, 1 - t\}`) -/

/-- Scalar hinge loss `h(t) = -\max\{0, 1 - t\}` of Hinge-GAN. -/
def hingeScalarLoss (t : ℝ) : ℝ :=
  -max 0 (1 - t)

lemma hingeScalarLoss_def (t : ℝ) :
    hingeScalarLoss t = -max 0 (1 - t) := by rfl

theorem hingeScalarLoss_le_zero (t : ℝ) : hingeScalarLoss t ≤ 0 := by
  dsimp [hingeScalarLoss]; linarith [le_max_left (0 : ℝ) (1 - t)]

theorem sepAssumption1_hingeScalarLoss : SepAssumption1 hingeScalarLoss hingeScalarLoss := by
  have hsup : sSup (Set.range hingeScalarLoss) = 0 := by
    refine le_antisymm
      (csSup_le (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact hingeScalarLoss_le_zero t)) ?_
    have h1 : hingeScalarLoss 1 = 0 := by simp [hingeScalarLoss]
    exact h1 ▸ le_csSup ⟨0, by rintro _ ⟨t, rfl⟩; exact hingeScalarLoss_le_zero t⟩
      (Set.mem_range_self 1)
  exact sepAssumption1_of_le_zero hingeScalarLoss_le_zero hsup hingeScalarLoss_le_zero hsup

@[simp]
theorem sepXi_hingeScalarLoss_zero :
    sepXi hingeScalarLoss hingeScalarLoss 0 = 0 :=
  sepXi_zero sepAssumption1_hingeScalarLoss

/-- For Hinge-GAN, `\xi(m) = -2` for all `m ≥ 1` (attained on `[-1, 1]`, in particular at `t = -1`).
-/
theorem sepXi_hingeScalarLoss_of_one_le {m : ℕ} (hm : 1 ≤ m) :
    sepXi hingeScalarLoss hingeScalarLoss m = -2 := by
  have hm_cast : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩; dsimp [hingeScalarLoss]
    have h1 : 1 - t ≤ max 0 (1 - t) := le_max_right 0 (1 - t)
    have h2 : 0 ≤ max 0 (1 - -t) := le_max_left 0 (1 - -t)
    have h3 : 1 + t ≤ max 0 (1 - -t) := by simp [sub_neg_eq_add]
    have h4 : max 0 (1 - -t) ≤ (m : ℝ) * max 0 (1 - -t) := by nlinarith
    linarith
  · have hat : hingeScalarLoss (-1) + (m : ℝ) * hingeScalarLoss (-(-1)) = -2 := by
      dsimp [hingeScalarLoss]; norm_num
    exact hat ▸ le_sepXi sepAssumption1_hingeScalarLoss m (-1)

/-- Closed form of `\xi(m)` for Hinge-GAN for all `m : ℕ`: `0` at `m = 0` and `-2` for `m ≥ 1`. -/
theorem sepXi_hingeScalarLoss (m : ℕ) :
    sepXi hingeScalarLoss hingeScalarLoss m = if m = 0 then 0 else -2 := by
  split_ifs with hm
  · subst hm; exact sepXi_hingeScalarLoss_zero
  · exact sepXi_hingeScalarLoss_of_one_le (Nat.one_le_iff_ne_zero.mpr hm)

theorem sepAssumption2_hingeScalarLoss (n : ℕ) :
    SepAssumption2 hingeScalarLoss hingeScalarLoss n := by
  intro m hm _
  rw [sepXi_hingeScalarLoss_of_one_le le_rfl, sepXi_hingeScalarLoss_of_one_le (by omega)]
  have hm_cast : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  linarith

/-- Theorem 1(i) holds for Hinge-GAN: `empSepLoss hingeScalarLoss hingeScalarLoss X Y ≥ -1` with
equality if and only if `Set.range Y = Set.range X`. -/
theorem neg_one_le_empSepLoss_hingeScalarLoss {n d : ℕ}
    (hn : 1 ≤ n) {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    (-1 : ℝ) ≤ empSepLoss hingeScalarLoss hingeScalarLoss X Y := by
  have h := half_sepXi_one_le_empSepLoss hn hX sepAssumption1_hingeScalarLoss Y
  rw [sepXi_hingeScalarLoss_of_one_le le_rfl] at h
  linarith

theorem empSepLoss_hingeScalarLoss_eq_neg_one_iff {n d : ℕ}
    (hn : 1 ≤ n) {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    empSepLoss hingeScalarLoss hingeScalarLoss X Y = -1 ↔ Set.range Y = Set.range X := by
  have hxi1 : sepXi hingeScalarLoss hingeScalarLoss 1 = -2 :=
    sepXi_hingeScalarLoss_of_one_le le_rfl
  have hval : (1 / 2 : ℝ) * sepXi hingeScalarLoss hingeScalarLoss 1 = -1 := by rw [hxi1]; ring
  rw [← hval]
  exact empSepLoss_eq_half_sepXi_one_iff_of_sepXi_one_lt_zero hn hX
    sepAssumption1_hingeScalarLoss (sepAssumption2_hingeScalarLoss n) (by linarith) Y

/-- For `n ≥ 2`, Hinge-GAN violates Assumption 4.3 because `\xi(2) = -2 = \xi(1)`. -/
theorem not_sepAssumption3_hingeScalarLoss {n : ℕ} (hn : 2 ≤ n) :
    ¬SepAssumption3 hingeScalarLoss hingeScalarLoss n := by
  intro hA3
  have h2 := hA3 2 (by omega) hn
  rw [sepXi_hingeScalarLoss_of_one_le (by omega),
    sepXi_hingeScalarLoss_of_one_le (by omega)] at h2
  exact lt_irrefl (-2 : ℝ) h2

private theorem injective_fin_two_of_ne {α : Type*} {X : Fin 2 → α} (hX : X 0 ≠ X 1) :
    Function.Injective X := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact (hX hij).elim
  · exact (hX hij.symm).elim
  · rfl

/-- Exact value of the 2-point Hinge-GAN loss at the mode-collapsed configuration `![X 0, X 0]`:
`g_{\mathrm{SP}}(![X 0, X 0]) = -1/2 > -1`. -/
theorem empSepLoss_hingeScalarLoss_two_collapse {d : ℕ}
    {X : Fin 2 → EuclideanSpace ℝ (Fin d)} (hX : X 0 ≠ X 1) :
    empSepLoss hingeScalarLoss hingeScalarLoss X ![X 0, X 0] = -(1 / 2 : ℝ) := by
  rw [empSepLoss_eq_sum_sepXi (injective_fin_two_of_ne hX)
    sepAssumption1_hingeScalarLoss ![X 0, X 0], Fin.sum_univ_two]
  have hm0 : modeMultiplicity X ![X 0, X 0] 0 = 2 := by
    have hfilter :
        Finset.univ.filter (fun j : Fin 2 ↦ (![X 0, X 0] : Fin 2 → _) j = X 0) =
          Finset.univ := by ext j; fin_cases j <;> simp
    simp [modeMultiplicity, hfilter]
  have hm1 : modeMultiplicity X ![X 0, X 0] 1 = 0 := by
    rw [modeMultiplicity, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _; fin_cases j <;> simpa using hX
  rw [hm0, hm1, sepXi_hingeScalarLoss_of_one_le (by omega), sepXi_hingeScalarLoss_zero]
  norm_num

/-- For `n = 2` and `X 0 ≠ X 1`, the mode-collapsed configuration `![X 0, X 0]` is a (non-strict)
sub-optimal local minimum of the Hinge-GAN loss. -/
theorem isLocalMin_empSepLoss_hingeScalarLoss_collapse {d : ℕ}
    {X : Fin 2 → EuclideanSpace ℝ (Fin d)} (hX : X 0 ≠ X 1) :
    IsLocalMin (empSepLoss hingeScalarLoss hingeScalarLoss X) ![X 0, X 0] :=
  isLocalMin_empSepLoss_of_forall_mem_range (injective_fin_two_of_ne hX)
    sepAssumption1_hingeScalarLoss

/-- For `n = 2` and `X 0 ≠ X 1`, the mode-collapsed configuration `![X 0, X 0]` is **not** a strict
local minimum of the Hinge-GAN loss: moving the second point slightly toward `X 1` keeps the loss
constant at `-1/2` because `\xi(1) = \xi(2) = -2`. -/
theorem not_isStrictLocalMin_empSepLoss_hingeScalarLoss_collapse {d : ℕ}
    {X : Fin 2 → EuclideanSpace ℝ (Fin d)} (hX : X 0 ≠ X 1) :
    ¬IsStrictLocalMin (empSepLoss hingeScalarLoss hingeScalarLoss X) ![X 0, X 0] := by
  intro hstrict
  let γ : ℝ → Fin 2 → EuclideanSpace ℝ (Fin d) := fun t ↦ ![X 0, X 0 + t • (X 1 - X 0)]
  have hγ_cont : Continuous γ := by
    refine continuous_pi fun j ↦ ?_
    fin_cases j
    · exact continuous_const
    · exact continuous_const.add (continuous_id.smul continuous_const)
  have hγ0 : γ 0 = ![X 0, X 0] := by ext j; fin_cases j <;> simp [γ]
  have hev : ∀ᶠ t : ℝ in 𝓝 0, γ t ≠ ![X 0, X 0] →
      empSepLoss hingeScalarLoss hingeScalarLoss X ![X 0, X 0] <
        empSepLoss hingeScalarLoss hingeScalarLoss X (γ t) := by
    have h1 := isStrictLocalMin_iff.mp hstrict
    rw [← hγ0] at h1
    simpa [hγ0] using (hγ_cont.tendsto 0).eventually h1
  rcases Metric.eventually_nhds_iff.mp hev with ⟨ε, hε, hball⟩
  set t : ℝ := min (ε / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos hε) (by norm_num)
  have ht_lt_ε : dist t 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have ht_lt_one : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hdiff : X 1 - X 0 ≠ 0 := sub_ne_zero.mpr hX.symm
  have hγt_ne_X0 : X 0 + t • (X 1 - X 0) ≠ X 0 := by
    intro hEq
    have hsmul : t • (X 1 - X 0) = 0 := by simpa using congrArg (fun v ↦ v - X 0) hEq
    rcases smul_eq_zero.mp hsmul with ht0 | h0
    · exact ht_pos.ne' ht0
    · exact hdiff h0
  have hγt_ne_X1 : X 0 + t • (X 1 - X 0) ≠ X 1 := by
    intro hEq
    have hsmul : (t - 1) • (X 1 - X 0) = 0 := by
      calc
        (t - 1) • (X 1 - X 0) = t • (X 1 - X 0) - (X 1 - X 0) := by rw [sub_smul, one_smul]
        _ = (X 0 + t • (X 1 - X 0)) - X 1 := by abel
        _ = 0 := sub_eq_zero.mpr hEq
    rcases smul_eq_zero.mp hsmul with ht1 | h0
    · linarith
    · exact hdiff h0
  have hlt := hball ht_lt_ε (fun hEq ↦ hγt_ne_X0 (congrFun hEq 1))
  have hm0 : modeMultiplicity X (γ t) 0 = 1 := by
    have hfilter : Finset.univ.filter (fun j : Fin 2 ↦ γ t j = X 0) = {0} := by
      ext j; fin_cases j
      · simp [γ]
      · simp [γ, hγt_ne_X0]
    simp [modeMultiplicity, hfilter]
  have hm1 : modeMultiplicity X (γ t) 1 = 0 := by
    rw [modeMultiplicity, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _; fin_cases j
    · simpa [γ] using hX
    · simpa [γ] using hγt_ne_X1
  have hloss_γt : empSepLoss hingeScalarLoss hingeScalarLoss X (γ t) = -(1 / 2 : ℝ) := by
    rw [empSepLoss_eq_sum_sepXi (injective_fin_two_of_ne hX)
      sepAssumption1_hingeScalarLoss (γ t), Fin.sum_univ_two, hm0, hm1,
      sepXi_hingeScalarLoss_of_one_le le_rfl, sepXi_hingeScalarLoss_zero]
    norm_num
  rw [empSepLoss_hingeScalarLoss_two_collapse hX, hloss_γt] at hlt
  exact lt_irrefl (-(1 / 2 : ℝ)) hlt

end Papers.arxiv_2011_04926

end
