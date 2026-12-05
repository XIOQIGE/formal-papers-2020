module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaroni Robles, José Sanabria, Rainier
   Sánchez, "On a Generalization of Strongly $\eta$-Convex Functions via Fractal Sets",
   arXiv:2004.06852v1, https://arxiv.org/abs/2004.06852, DOI:
   https://doi.org/10.1142/S0218348X21502030. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2004_06852.GeneralizedConvex

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Hermite–Hadamard–Fejér Inequalities for Generalized Strongly $\eta$-Convex Functions

Formalization of midpoint symmetry, the right-hand and full Hermite–Hadamard–Fejér weighted
inequalities, and the unit-weight and $GSC_\alpha^c([a, b])$ specializations from Section 2 of
Zaroni Robles, José E. Sanabria, and Rainier V. Sánchez C., *On a Generalization of Strongly
$\eta$-Convex Functions via Fractal Sets* (`arXiv:2004.06852v1`).

## Main declarations

- `Papers.arxiv_2004_06852.IsSymmetricAboutMid`: symmetry of a function on `[a, b]` with
  respect to `(a + b) / 2`.
- `Papers.arxiv_2004_06852.isSymmetricAboutMid_def`: definitional unfolding lemma for
  `IsSymmetricAboutMid`.
- `Papers.arxiv_2004_06852.fejer_genStronglyEtaConvex_right`: unconditional right-hand
  Hermite–Hadamard–Fejér weighted inequality for $\eta$-$GSC_\alpha^c([a, b])$.
- `Papers.arxiv_2004_06852.fejer_genStronglyEtaConvex`: full Hermite–Hadamard–Fejér weighted
  inequality for $\eta$-$GSC_\alpha^c([a, b])$ assuming local fractional integrability of
  `x ↦ η (f (a + b - x)) (f x) * w x`.
- `Papers.arxiv_2004_06852.fejer_unit_weight_remark`: unit-weight specialization (`w = 1`)
  recovering the evaluated unit-weight Fejér inequalities and the repaired Hermite–Hadamard chain.
- `Papers.arxiv_2004_06852.fejer_genStronglyConvex_remark`: specialization to
  $\eta(u, v) = u - v$ for generalized strongly convex functions $GSC_\alpha^c([a, b])$.

## Source correspondence

- `main.tex` (`arXiv:2004.06852v1`):
  - Section 2, Definition 2.7 (lines 368–372): `IsSymmetricAboutMid`
  - Section 2, Theorem 2.8 (lines 375–389):
    `fejer_genStronglyEtaConvex_right`, `fejer_genStronglyEtaConvex`
  - Section 2, Remark 2.9 (lines 437–439):
    `fejer_unit_weight_remark`, `fejer_genStronglyConvex_remark`

## Formalization notes

Theorem 2.8 omits the local fractional integrability hypothesis on
`x ↦ η (f (a + b - x)) (f x) * w x` in its lower bound; see `Counterexamples.lean` and
`README.md` (`## Formalization Notes`) for details.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace Papers.arxiv_2004_06852

/-! ### Symmetry with respect to midpoint -/

/-- A function $f : [a, b] \to \mathbb{R}^\alpha$ is symmetric with respect to $\frac{a + b}{2}$
if $f(x) = f(a + b - x)$ for all $x \in [a, b]$. -/
def IsSymmetricAboutMid {α : ℝ} (f : ℝ → FractalReal α) (a b : ℝ) : Prop :=
  ∀ x ∈ Icc a b, f x = f (a + b - x)

theorem isSymmetricAboutMid_def {α : ℝ} (f : ℝ → FractalReal α) (a b : ℝ) :
    IsSymmetricAboutMid f a b ↔ ∀ x ∈ Icc a b, f x = f (a + b - x) :=
  Iff.rfl

/-! ### Hermite–Hadamard–Fejér inequality (and unconditional right-hand bound) -/

/-- Right-hand Hermite–Hadamard–Fejér inequality, which holds unconditionally without requiring
local fractional integrability of `η(f(a + b - x), f(x)) * w(x)`: for `-1 < α`, `a < b`,
`f ∈ η-GSC_α^c([a, b])` with `η` bounded above on `f([a, b]) × f([a, b])`, and symmetric
nonnegative weight `w ∈ I_x^{(α)}[a, b]`,
$${}_a I_b^{(\alpha)} (f w) \le \frac{f(a) + f(b)}{2^\alpha} {}_a I_b^{(\alpha)} w +
\frac{\eta(f(a), f(b)) + \eta(f(b), f(a))}{2^\alpha (b - a)^\alpha}
{}_a I_b^{(\alpha)} ((b - x)^\alpha w(x)) -
c^\alpha {}_a I_b^{(\alpha)} ((b - x)^\alpha (x - a)^\alpha w(x)).$$ -/
theorem fejer_genStronglyEtaConvex_right {α : ℝ} (hα : -1 < α)
    {f : ℝ → FractalReal α} {η : FractalReal α → FractalReal α → FractalReal α} {c a b : ℝ}
    (hab : a < b) (hf : IsGenStronglyEtaConvex f η c (Icc a b))
    {Mη : FractalReal α} (hMη : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, η (f x) (f y) ≤ Mη)
    {w : ℝ → FractalReal α} (hw_nonneg : ∀ x ∈ Icc a b, w x ∈ RalphaNonneg α)
    (hw_symm : IsSymmetricAboutMid w a b)
    (hw_int : IsLocalFracIntegrableOn α w a b) :
    (let Rη := ((η (f a) (f b) + η (f b) (f a)) /
        (FractalReal.ofReal α 2 * FractalReal.ofReal α (b - a))) *
      localFracIntegral α (fun x ↦ FractalReal.ofReal α (b - x) * w x) a b
    localFracIntegral α (fun x ↦ f x * w x) a b ≤
      (f a + f b) / FractalReal.ofReal α 2 * localFracIntegral α w a b + Rη -
        FractalReal.ofReal α c *
          localFracIntegral α (fun x ↦
            FractalReal.ofReal α (b - x) * FractalReal.ofReal α (x - a) * w x) a b) := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hw_ab : IsLocalFracIntegrable α w a b := hw_int.isLocalFracIntegrable hab.le
  have hw_bdd : ∃ Mw : ℝ, ∀ x ∈ Icc a b, |(w x).val| ≤ Mw :=
    bdd_of_hasLocalFracIntegral_symm hα hab.le (fun x hx ↦ (hw_symm x hx).symm)
      hw_ab.hasLocalFracIntegral
  have hf_bdd := hf.bddOn_Icc hab.le hMη
  have hf_cont := hf.continuousOn_Ioo hab.le hMη
  have hfw_int : IsLocalFracIntegrable α (fun x ↦ f x * w x) a b :=
    isLocalFracIntegrable_mul_of_bdd_continuousOn_Ioo hα hab.le hf_bdd hf_cont hw_bdd hw_ab
  have hbx_int : IsLocalFracIntegrable α (fun x ↦ FractalReal.ofReal α (b - x) * w x) a b :=
    isLocalFracIntegrable_mul_of_bdd_continuousOn_Ioo hα hab.le
      ⟨b - a, fun x hx ↦ by
        rw [FractalReal.val_ofReal, abs_of_nonneg (sub_nonneg.mpr hx.2)]
        linarith [hx.1]⟩
      ((FractalReal.continuous_ofReal α).comp (continuous_const.sub continuous_id)).continuousOn
      hw_bdd hw_ab
  have hquad_int : IsLocalFracIntegrable α
      (fun x ↦ (FractalReal.ofReal α (b - x) * FractalReal.ofReal α (x - a)) * w x) a b :=
    isLocalFracIntegrable_mul_of_bdd_continuousOn_Ioo hα hab.le
      ⟨(b - a) ^ 2, fun x hx ↦ by
        rw [FractalReal.val_mul, FractalReal.val_ofReal, FractalReal.val_ofReal,
          abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1))]
        nlinarith [hx.1, hx.2]⟩
      (((FractalReal.continuous_ofReal α).comp (continuous_const.sub continuous_id)).mul
        ((FractalReal.continuous_ofReal α).comp (continuous_id.sub continuous_const))).continuousOn
      hw_bdd hw_ab
  have hxa_int : IsLocalFracIntegrable α (fun x ↦ FractalReal.ofReal α (x - a) * w x) a b :=
    isLocalFracIntegrable_mul_of_bdd_continuousOn_Ioo hα hab.le
      ⟨b - a, fun x hx ↦ by
        rw [FractalReal.val_ofReal, abs_of_nonneg (sub_nonneg.mpr hx.1)]
        linarith [hx.2]⟩
      ((FractalReal.continuous_ofReal α).comp (continuous_id.sub continuous_const)).continuousOn
      hw_bdd hw_ab
  have hcongr_Icc : ∀ {g₁ g₂ : ℝ → FractalReal α} {L : FractalReal α},
      (∀ x ∈ Icc a b, g₁ x = g₂ x) →
      HasLocalFracIntegral α g₁ L a b → HasLocalFracIntegral α g₂ L a b := by
    intro g₁ g₂ L heq hg₁
    rw [hasLocalFracIntegral_of_le hab.le] at hg₁ ⊢
    intro ε hε
    obtain ⟨δ, hδ, hP⟩ := hg₁ ε hε
    refine ⟨δ, hδ, fun P hPm ↦ ?_⟩
    have hsum_eq : localFracLeftSum α g₁ P = localFracLeftSum α g₂ P := by
      simp only [localFracLeftSum_def]
      congr 2
      funext i
      rw [heq _ (P.pts_mem_Icc i.castSucc)]
    rw [← hsum_eq]
    exact hP P hPm
  have hrefl_bx_eq_xa :
      localFracIntegral α (fun x ↦ FractalReal.ofReal α (x - a) * w x) a b =
        localFracIntegral α (fun x ↦ FractalReal.ofReal α (b - x) * w x) a b := by
    have hrefl_int : HasLocalFracIntegral α
        (fun x ↦ FractalReal.ofReal α (b - (a + b - x)) * w (a + b - x))
        (localFracIntegral α (fun x ↦ FractalReal.ofReal α (x - a) * w x) a b) a b := by
      refine hcongr_Icc (fun x hx ↦ ?_) hxa_int.hasLocalFracIntegral
      have hba_x : b - (a + b - x) = x - a := by ring
      rw [hba_x, ← hw_symm x hx]
    exact hasLocalFracIntegral_comp_symm_eq hbx_int.hasLocalFracIntegral hrefl_int
  have hpt1 : ∀ x ∈ Icc a b,
      f x * w x ≤
        f b * w x +
          (η (f a) (f b) / FractalReal.ofReal α (b - a)) * (FractalReal.ofReal α (b - x) * w x) -
          FractalReal.ofReal α c *
            ((FractalReal.ofReal α (b - x) * FractalReal.ofReal α (x - a)) * w x) := by
    intro x hx
    let t : ℝ := (b - x) / (b - a)
    have ht_mem : t ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hx.2) hba_pos.le, (div_le_one hba_pos).mpr (by linarith [hx.1])⟩
    have hpt : t * a + (1 - t) * b = x := by dsimp only [t]; field_simp [hba_pos.ne']; ring
    have hconv := hf.2 a ⟨le_rfl, hab.le⟩ b ⟨hab.le, le_rfl⟩ t ht_mem
    rw [hpt] at hconv
    have hw_nn : 0 ≤ (w x).val := hw_nonneg x hx
    simp only [FractalReal.le_iff_val_le, FractalReal.val_sub, FractalReal.val_add,
      FractalReal.val_mul, FractalReal.val_div, FractalReal.val_ofReal] at hconv ⊢
    have hmul : (f x).val * (w x).val ≤
        ((f b).val + t * (η (f a) (f b)).val - c * t * (1 - t) * (a - b) ^ 2) * (w x).val :=
      mul_le_mul_of_nonneg_right hconv hw_nn
    have h1t : 1 - t = (x - a) / (b - a) := by
      dsimp only [t]; field_simp [hba_pos.ne']; ring
    have ht_eq : t * (1 - t) * (a - b) ^ 2 = (b - x) * (x - a) := by
      rw [h1t]; dsimp only [t]; field_simp [hba_pos.ne']; ring
    have ht_eta : t * (η (f a) (f b)).val * (w x).val =
        (η (f a) (f b)).val / (b - a) * ((b - x) * (w x).val) := by
      dsimp only [t]; ring
    have h_eq : ((f b).val + t * (η (f a) (f b)).val - c * t * (1 - t) * (a - b) ^ 2) *
          (w x).val =
        (f b).val * (w x).val + (η (f a) (f b)).val / (b - a) * ((b - x) * (w x).val) -
          c * ((b - x) * (x - a) * (w x).val) := by
      rw [sub_mul, add_mul,
        show c * t * (1 - t) * (a - b) ^ 2 * (w x).val =
          c * ((t * (1 - t) * (a - b) ^ 2) * (w x).val) by ring,
        ht_eq, ht_eta]
    rw [h_eq] at hmul
    exact hmul
  have hpt2 : ∀ x ∈ Icc a b,
      f x * w x ≤
        f a * w x +
          (η (f b) (f a) / FractalReal.ofReal α (b - a)) * (FractalReal.ofReal α (x - a) * w x) -
          FractalReal.ofReal α c *
            ((FractalReal.ofReal α (b - x) * FractalReal.ofReal α (x - a)) * w x) := by
    intro x hx
    let t : ℝ := (x - a) / (b - a)
    have ht_mem : t ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hx.1) hba_pos.le, (div_le_one hba_pos).mpr (by linarith [hx.2])⟩
    have hpt : t * b + (1 - t) * a = x := by dsimp only [t]; field_simp [hba_pos.ne']; ring
    have hconv := hf.2 b ⟨hab.le, le_rfl⟩ a ⟨le_rfl, hab.le⟩ t ht_mem
    rw [hpt] at hconv
    have hw_nn : 0 ≤ (w x).val := hw_nonneg x hx
    simp only [FractalReal.le_iff_val_le, FractalReal.val_sub, FractalReal.val_add,
      FractalReal.val_mul, FractalReal.val_div, FractalReal.val_ofReal] at hconv ⊢
    have hmul : (f x).val * (w x).val ≤
        ((f a).val + t * (η (f b) (f a)).val - c * t * (1 - t) * (b - a) ^ 2) * (w x).val :=
      mul_le_mul_of_nonneg_right hconv hw_nn
    have h1t : 1 - t = (b - x) / (b - a) := by
      dsimp only [t]; field_simp [hba_pos.ne']; ring
    have ht_eq : t * (1 - t) * (b - a) ^ 2 = (b - x) * (x - a) := by
      rw [h1t]; dsimp only [t]; field_simp [hba_pos.ne']
    have ht_eta : t * (η (f b) (f a)).val * (w x).val =
        (η (f b) (f a)).val / (b - a) * ((x - a) * (w x).val) := by
      dsimp only [t]; ring
    have h_eq : ((f a).val + t * (η (f b) (f a)).val - c * t * (1 - t) * (b - a) ^ 2) *
          (w x).val =
        (f a).val * (w x).val + (η (f b) (f a)).val / (b - a) * ((x - a) * (w x).val) -
          c * ((b - x) * (x - a) * (w x).val) := by
      rw [sub_mul, add_mul,
        show c * t * (1 - t) * (b - a) ^ 2 * (w x).val =
          c * ((t * (1 - t) * (b - a) ^ 2) * (w x).val) by ring,
        ht_eq, ht_eta]
    rw [h_eq] at hmul
    exact hmul
  have hrhs1_int : IsLocalFracIntegrable α (fun x ↦
      f b * w x +
        (η (f a) (f b) / FractalReal.ofReal α (b - a)) * (FractalReal.ofReal α (b - x) * w x) -
        FractalReal.ofReal α c *
          ((FractalReal.ofReal α (b - x) * FractalReal.ofReal α (x - a)) * w x)) a b :=
    ⟨_, ((hw_ab.hasLocalFracIntegral.mul_left (f b)).add
      (hbx_int.hasLocalFracIntegral.mul_left _)).sub
      (hquad_int.hasLocalFracIntegral.mul_left _)⟩
  have hrhs2_int : IsLocalFracIntegrable α (fun x ↦
      f a * w x +
        (η (f b) (f a) / FractalReal.ofReal α (b - a)) * (FractalReal.ofReal α (x - a) * w x) -
        FractalReal.ofReal α c *
          ((FractalReal.ofReal α (b - x) * FractalReal.ofReal α (x - a)) * w x)) a b :=
    ⟨_, ((hw_ab.hasLocalFracIntegral.mul_left (f a)).add
      (hxa_int.hasLocalFracIntegral.mul_left _)).sub
      (hquad_int.hasLocalFracIntegral.mul_left _)⟩
  have hineq1 := localFracIntegral_mono_on hα hab.le hpt1 hfw_int hrhs1_int
  have hineq2 := localFracIntegral_mono_on hα hab.le hpt2 hfw_int hrhs2_int
  rw [localFracIntegral_sub
      ⟨_, (hw_ab.hasLocalFracIntegral.mul_left (f b)).add (hbx_int.hasLocalFracIntegral.mul_left _)⟩
      ⟨_, hquad_int.hasLocalFracIntegral.mul_left _⟩,
    localFracIntegral_add ⟨_, hw_ab.hasLocalFracIntegral.mul_left (f b)⟩
      ⟨_, hbx_int.hasLocalFracIntegral.mul_left _⟩,
    localFracIntegral_mul_left (f b) hw_ab,
    localFracIntegral_mul_left _ hbx_int,
    localFracIntegral_mul_left _ hquad_int] at hineq1
  rw [localFracIntegral_sub
      ⟨_, (hw_ab.hasLocalFracIntegral.mul_left (f a)).add (hxa_int.hasLocalFracIntegral.mul_left _)⟩
      ⟨_, hquad_int.hasLocalFracIntegral.mul_left _⟩,
    localFracIntegral_add ⟨_, hw_ab.hasLocalFracIntegral.mul_left (f a)⟩
      ⟨_, hxa_int.hasLocalFracIntegral.mul_left _⟩,
    localFracIntegral_mul_left (f a) hw_ab,
    localFracIntegral_mul_left _ hxa_int,
    localFracIntegral_mul_left _ hquad_int,
    hrefl_bx_eq_xa] at hineq2
  have hsum_le :
      (2 : ℝ) * (localFracIntegral α (fun x ↦ f x * w x) a b).val ≤
        ((f a).val + (f b).val) * (localFracIntegral α w a b).val +
          (((η (f a) (f b)).val + (η (f b) (f a)).val) / (b - a)) *
            (localFracIntegral α (fun x ↦ FractalReal.ofReal α (b - x) * w x) a b).val -
          2 * c * (localFracIntegral α (fun x ↦
            (FractalReal.ofReal α (b - x) * FractalReal.ofReal α (x - a)) * w x) a b).val := by
    simp only [FractalReal.le_iff_val_le, FractalReal.val_sub, FractalReal.val_add,
      FractalReal.val_mul, FractalReal.val_div, FractalReal.val_ofReal] at hineq1 hineq2
    have hadd_f : (f b).val * (localFracIntegral α w a b).val +
          (f a).val * (localFracIntegral α w a b).val =
        ((f a).val + (f b).val) * (localFracIntegral α w a b).val := by ring
    have hadd_η : (η (f a) (f b)).val / (b - a) *
            (localFracIntegral α (fun x ↦ FractalReal.ofReal α (b - x) * w x) a b).val +
          (η (f b) (f a)).val / (b - a) *
            (localFracIntegral α (fun x ↦ FractalReal.ofReal α (b - x) * w x) a b).val =
        (((η (f a) (f b)).val + (η (f b) (f a)).val) / (b - a)) *
          (localFracIntegral α (fun x ↦ FractalReal.ofReal α (b - x) * w x) a b).val := by ring
    linarith
  dsimp only
  simp only [FractalReal.le_iff_val_le, FractalReal.val_sub, FractalReal.val_add,
    FractalReal.val_mul, FractalReal.val_div, FractalReal.val_ofReal]
  have hhalf_f : ((f a).val + (f b).val) / 2 * (localFracIntegral α w a b).val =
      (((f a).val + (f b).val) * (localFracIntegral α w a b).val) / 2 := by ring
  have hhalf_η : ((η (f a) (f b)).val + (η (f b) (f a)).val) / (2 * (b - a)) *
        (localFracIntegral α (fun x ↦ FractalReal.ofReal α (b - x) * w x) a b).val =
      ((((η (f a) (f b)).val + (η (f b) (f a)).val) / (b - a)) *
        (localFracIntegral α (fun x ↦ FractalReal.ofReal α (b - x) * w x) a b).val) / 2 := by
    field_simp [hba_pos.ne']
  linarith

/-- Hermite–Hadamard–Fejér weighted inequality for generalized strongly $\eta$-convex functions:
for `-1 < α`, `a < b`, `f ∈ η-GSC_α^c([a, b])` with `η` bounded above on `f([a, b]) × f([a, b])`,
symmetric nonnegative weight `w ∈ I_x^{(α)}[a, b]`, and `(x ↦ η(f(a + b - x), f(x)) * w(x))`
locally fractionally integrable on `[a, b]`,
$$f\left(\frac{a+b}{2}\right){}_a I_b^{(\alpha)} w - L_\eta(a, b) +
\frac{c^\alpha}{4^\alpha} {}_a I_b^{(\alpha)}\left((a + b - 2x)^{2\alpha} w(x)\right) \le
{}_a I_b^{(\alpha)} (f w) \le
\frac{f(a) + f(b)}{2^\alpha} {}_a I_b^{(\alpha)} w + R_\eta(a, b) -
c^\alpha {}_a I_b^{(\alpha)}\left((b - x)^\alpha (x - a)^\alpha w(x)\right).$$ -/
theorem fejer_genStronglyEtaConvex {α : ℝ} (hα : -1 < α)
    {f : ℝ → FractalReal α} {η : FractalReal α → FractalReal α → FractalReal α} {c a b : ℝ}
    (hab : a < b) (hf : IsGenStronglyEtaConvex f η c (Icc a b))
    {Mη : FractalReal α} (hMη : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, η (f x) (f y) ≤ Mη)
    {w : ℝ → FractalReal α} (hw_nonneg : ∀ x ∈ Icc a b, w x ∈ RalphaNonneg α)
    (hw_symm : IsSymmetricAboutMid w a b)
    (hw_int : IsLocalFracIntegrableOn α w a b)
    (hηw_int : IsLocalFracIntegrable α (fun x ↦ η (f (a + b - x)) (f x) * w x) a b) :
    (let Lη := (1 / FractalReal.ofReal α 2) *
      localFracIntegral α (fun x ↦ η (f (a + b - x)) (f x) * w x) a b
    let Rη := ((η (f a) (f b) + η (f b) (f a)) /
        (FractalReal.ofReal α 2 * FractalReal.ofReal α (b - a))) *
      localFracIntegral α (fun x ↦ FractalReal.ofReal α (b - x) * w x) a b
    f ((a + b) / 2) * localFracIntegral α w a b - Lη +
        FractalReal.ofReal α c / FractalReal.ofReal α 4 *
          localFracIntegral α (fun x ↦ FractalReal.ofReal α ((a + b - 2 * x) ^ 2) * w x) a b ≤
      localFracIntegral α (fun x ↦ f x * w x) a b ∧
    localFracIntegral α (fun x ↦ f x * w x) a b ≤
      (f a + f b) / FractalReal.ofReal α 2 * localFracIntegral α w a b + Rη -
        FractalReal.ofReal α c *
          localFracIntegral α (fun x ↦
            FractalReal.ofReal α (b - x) * FractalReal.ofReal α (x - a) * w x) a b) := by
  refine ⟨?_, fejer_genStronglyEtaConvex_right hα hab hf hMη hw_nonneg hw_symm hw_int⟩
  have hw_ab : IsLocalFracIntegrable α w a b := hw_int.isLocalFracIntegrable hab.le
  have hw_bdd : ∃ Mw : ℝ, ∀ x ∈ Icc a b, |(w x).val| ≤ Mw :=
    bdd_of_hasLocalFracIntegral_symm hα hab.le (fun x hx ↦ (hw_symm x hx).symm)
      hw_ab.hasLocalFracIntegral
  have hf_bdd := hf.bddOn_Icc hab.le hMη
  have hf_cont := hf.continuousOn_Ioo hab.le hMη
  have hfw_int : IsLocalFracIntegrable α (fun x ↦ f x * w x) a b :=
    isLocalFracIntegrable_mul_of_bdd_continuousOn_Ioo hα hab.le hf_bdd hf_cont hw_bdd hw_ab
  have hsq_int : IsLocalFracIntegrable α
      (fun x ↦ FractalReal.ofReal α ((a + b - 2 * x) ^ 2) * w x) a b :=
    isLocalFracIntegrable_mul_of_bdd_continuousOn_Ioo hα hab.le
      ⟨(b - a) ^ 2, fun x hx ↦ by
        rw [FractalReal.val_ofReal, abs_of_nonneg (sq_nonneg _)]
        have h1 : -(b - a) ≤ a + b - 2 * x := by linarith [hx.2]
        have h2 : a + b - 2 * x ≤ b - a := by linarith [hx.1]
        nlinarith [sq_nonneg (b - a - (a + b - 2 * x)), sq_nonneg (a + b - 2 * x + (b - a))]⟩
      ((FractalReal.continuous_ofReal α).comp
        (((continuous_const.sub (continuous_const.mul continuous_id)).pow 2))).continuousOn
      hw_bdd hw_ab
  have hpt : ∀ x ∈ Icc a b,
      f ((a + b) / 2) * w x ≤
        f x * w x +
          (1 / FractalReal.ofReal α 2) * (η (f (a + b - x)) (f x) * w x) -
          (FractalReal.ofReal α c / FractalReal.ofReal α 4) *
            (FractalReal.ofReal α ((a + b - 2 * x) ^ 2) * w x) := by
    intro x hx
    have hrefl_mem : a + b - x ∈ Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hmid : (1 / 2 : ℝ) * (a + b - x) + (1 - 1 / 2) * x = (a + b) / 2 := by ring
    have hconv := hf.2 (a + b - x) hrefl_mem x hx (1 / 2) (by norm_num)
    rw [hmid] at hconv
    have hw_nn : 0 ≤ (w x).val := hw_nonneg x hx
    simp only [FractalReal.le_iff_val_le, FractalReal.val_sub, FractalReal.val_add,
      FractalReal.val_mul, FractalReal.val_div, FractalReal.val_one, FractalReal.val_ofReal]
      at hconv ⊢
    have hmul := mul_le_mul_of_nonneg_right hconv hw_nn
    have hdiff : ((a + b - x) - x) ^ 2 = (a + b - 2 * x) ^ 2 := by ring
    rw [hdiff] at hmul
    nlinarith [show (f x).val * (w x).val +
        1 / 2 * ((η (f (a + b - x)) (f x)).val * (w x).val) -
        c / 4 * ((a + b - 2 * x) ^ 2 * (w x).val) =
      ((f x).val + 1 / 2 * (η (f (a + b - x)) (f x)).val -
        c * (1 / 2) * (1 - 1 / 2) * (a + b - 2 * x) ^ 2) * (w x).val by ring]
  have hrhs_int : IsLocalFracIntegrable α (fun x ↦
      f x * w x +
        (1 / FractalReal.ofReal α 2) * (η (f (a + b - x)) (f x) * w x) -
        (FractalReal.ofReal α c / FractalReal.ofReal α 4) *
          (FractalReal.ofReal α ((a + b - 2 * x) ^ 2) * w x)) a b :=
    ⟨_, ((hfw_int.hasLocalFracIntegral.add (hηw_int.hasLocalFracIntegral.mul_left _)).sub
      (hsq_int.hasLocalFracIntegral.mul_left _))⟩
  have hlhs_int : IsLocalFracIntegrable α (fun x ↦ f ((a + b) / 2) * w x) a b :=
    ⟨_, hw_ab.hasLocalFracIntegral.mul_left _⟩
  have hineq := localFracIntegral_mono_on hα hab.le hpt hlhs_int hrhs_int
  rw [localFracIntegral_mul_left _ hw_ab,
    localFracIntegral_sub
      ⟨_, hfw_int.hasLocalFracIntegral.add (hηw_int.hasLocalFracIntegral.mul_left _)⟩
      ⟨_, hsq_int.hasLocalFracIntegral.mul_left _⟩,
    localFracIntegral_add hfw_int ⟨_, hηw_int.hasLocalFracIntegral.mul_left _⟩,
    localFracIntegral_mul_left _ hηw_int,
    localFracIntegral_mul_left _ hsq_int] at hineq
  simp only [FractalReal.le_iff_val_le, FractalReal.val_sub, FractalReal.val_add,
    FractalReal.val_mul, FractalReal.val_div, FractalReal.val_one, FractalReal.val_ofReal]
    at hineq ⊢
  linarith

/-! ### Specializations of the Hermite–Hadamard–Fejér inequality -/

/-- Setting the weight `w = 1` in the Hermite–Hadamard–Fejér inequality evaluates the unit-weight
Fejér bounds and directly yields the repaired Hermite–Hadamard inequality chain for
$\eta$-$GSC_\alpha^c([a, b])$. -/
theorem fejer_unit_weight_remark {α : ℝ} (hα : -1 < α)
    {f : ℝ → FractalReal α} {η : FractalReal α → FractalReal α → FractalReal α} {c a b : ℝ}
    (hab : a < b) (hf : IsGenStronglyEtaConvex f η c (Icc a b))
    {Mη : FractalReal α} (hMη : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, η (f x) (f y) ≤ Mη)
    (hη_int : IsLocalFracIntegrable α (fun x ↦ η (f (a + b - x)) (f x)) a b) :
    (let w : ℝ → FractalReal α := fun _ ↦ 1
    let A : ℝ := 1 / (3 * Real.Gamma (1 + α))
    let B : ℝ := 1 / (2 * Real.Gamma (1 + α))
    let lhs := f ((a + b) / 2) - Mη / FractalReal.ofReal α 2
    let mid := (Real.Gamma (1 + α) •
        (localFracIntegral α f a b -
          FractalReal.ofReal α c / FractalReal.ofReal α 4 *
            FractalReal.ofReal α ((b - a) ^ 3) * FractalReal.ofReal α A)) /
      FractalReal.ofReal α (b - a)
    let rhs1 := (f a + f b) / FractalReal.ofReal α 2 +
      Real.Gamma (1 + α) •
        ((η (f a) (f b) + η (f b) (f a)) / FractalReal.ofReal α 2 * FractalReal.ofReal α B -
          FractalReal.ofReal α c * FractalReal.ofReal α ((b - a) ^ 2) *
            FractalReal.ofReal α (B - A))
    let rhs2 := (f a + f b) / FractalReal.ofReal α 2 +
      Real.Gamma (1 + α) •
        (Mη * FractalReal.ofReal α B -
          FractalReal.ofReal α c * FractalReal.ofReal α ((b - a) ^ 2) *
            FractalReal.ofReal α (B - A))
    localFracIntegral α w a b = (Real.Gamma (1 + α))⁻¹ • FractalReal.ofReal α (b - a) ∧
      (f ((a + b) / 2) * localFracIntegral α w a b -
          (1 / FractalReal.ofReal α 2) *
            localFracIntegral α (fun x ↦ η (f (a + b - x)) (f x) * w x) a b +
          FractalReal.ofReal α c / FractalReal.ofReal α 4 *
            localFracIntegral α (fun x ↦ FractalReal.ofReal α ((a + b - 2 * x) ^ 2) * w x) a b ≤
        localFracIntegral α (fun x ↦ f x * w x) a b ∧
      localFracIntegral α (fun x ↦ f x * w x) a b ≤
        (f a + f b) / FractalReal.ofReal α 2 * localFracIntegral α w a b +
          ((η (f a) (f b) + η (f b) (f a)) /
              (FractalReal.ofReal α 2 * FractalReal.ofReal α (b - a))) *
            localFracIntegral α (fun x ↦ FractalReal.ofReal α (b - x) * w x) a b -
          FractalReal.ofReal α c *
            localFracIntegral α (fun x ↦
              FractalReal.ofReal α (b - x) * FractalReal.ofReal α (x - a) * w x) a b) ∧
      (lhs ≤ mid ∧ mid ≤ rhs1 ∧ rhs1 ≤ rhs2)) := by
  have hΓ_pos : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ_ne : Real.Gamma (1 + α) ≠ 0 := hΓ_pos.ne'
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hw_nn : ∀ x ∈ Icc a b, (1 : FractalReal α) ∈ RalphaNonneg α := fun _ _ ↦ zero_le_one
  have hw_symm : IsSymmetricAboutMid (fun _ ↦ (1 : FractalReal α)) a b := fun _ _ ↦ rfl
  have hw_int : IsLocalFracIntegrableOn α (fun _ ↦ (1 : FractalReal α)) a b :=
    fun x _ ↦ ⟨_, hasLocalFracIntegral_const α 1 a x⟩
  have hη1_int : IsLocalFracIntegrable α
      (fun x ↦ η (f (a + b - x)) (f x) * (1 : FractalReal α)) a b := by
    simpa only [mul_one] using hη_int
  have hfejer := fejer_genStronglyEtaConvex hα hab hf hMη hw_nn hw_symm hw_int hη1_int
  have hw_val : localFracIntegral α (fun _ ↦ (1 : FractalReal α)) a b =
      (Real.Gamma (1 + α))⁻¹ • FractalReal.ofReal α (b - a) := by
    simp [localFracIntegral_const]
  refine ⟨hw_val, hfejer, ?_⟩
  have hsq_val :
      localFracIntegral α (fun x ↦ FractalReal.ofReal α ((a + b - 2 * x) ^ 2) * 1) a b =
        (Real.Gamma (1 + α))⁻¹ • FractalReal.ofReal α ((b - a) ^ 3 / 3) := by
    have hbdd : ∃ M : ℝ, ∀ x ∈ Icc a b,
        |(FractalReal.ofReal α ((a + b - 2 * x) ^ 2) * (1 : FractalReal α)).val| ≤ M :=
      ⟨(b - a) ^ 2, fun x hx ↦ by
        rw [mul_one, FractalReal.val_ofReal, abs_of_nonneg (sq_nonneg _)]
        have h1 : -(b - a) ≤ a + b - 2 * x := by linarith [hx.2]
        have h2 : a + b - 2 * x ≤ b - a := by linarith [hx.1]
        nlinarith [sq_nonneg (b - a - (a + b - 2 * x)), sq_nonneg (a + b - 2 * x + (b - a))]⟩
    have hcont : ContinuousOn
        (fun x ↦ FractalReal.ofReal α ((a + b - 2 * x) ^ 2) * (1 : FractalReal α)) (Ioo a b) :=
      (((FractalReal.continuous_ofReal α).comp
        ((continuous_const.sub (continuous_const.mul continuous_id)).pow 2)).mul
        continuous_const).continuousOn
    rw [localFracIntegral_eq_intervalIntegral hα hab.le hbdd hcont]
    congr 1
    have hint_poly : ∫ x in a..b,
        (FractalReal.ofReal α ((a + b - 2 * x) ^ 2) * (1 : FractalReal α)).val =
        (b - a) ^ 3 / 3 := by
      have heq : (fun x : ℝ ↦
            (FractalReal.ofReal α ((a + b - 2 * x) ^ 2) * (1 : FractalReal α)).val) =
          fun x ↦ (a + b) ^ 2 + (-4 * (a + b)) * x + 4 * x ^ 2 := by
        funext x; simp only [mul_one, FractalReal.val_ofReal]; ring
      rw [heq]
      have h0 : IntervalIntegrable (fun _ : ℝ ↦ (a + b) ^ 2) volume a b :=
        intervalIntegrable_const
      have h1 : IntervalIntegrable (fun x : ℝ ↦ (-4 * (a + b)) * x) volume a b :=
        (continuous_const.mul continuous_id).intervalIntegrable a b
      have h2 : IntervalIntegrable (fun x : ℝ ↦ (4 : ℝ) * x ^ 2) volume a b :=
        (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable a b
      rw [intervalIntegral.integral_add (h0.add h1) h2,
        intervalIntegral.integral_add h0 h1,
        intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_const_mul, integral_id,
        intervalIntegral.integral_const_mul, integral_pow]
      norm_num
      ring
    rw [hint_poly]
  have hbx_val :
      localFracIntegral α (fun x ↦ FractalReal.ofReal α (b - x) * 1) a b =
        (Real.Gamma (1 + α))⁻¹ • FractalReal.ofReal α ((b - a) ^ 2 / 2) := by
    have hbdd : ∃ M : ℝ, ∀ x ∈ Icc a b,
        |(FractalReal.ofReal α (b - x) * (1 : FractalReal α)).val| ≤ M :=
      ⟨b - a, fun x hx ↦ by
        rw [mul_one, FractalReal.val_ofReal, abs_of_nonneg (sub_nonneg.mpr hx.2)]
        linarith [hx.1]⟩
    have hcont : ContinuousOn
        (fun x ↦ FractalReal.ofReal α (b - x) * (1 : FractalReal α)) (Ioo a b) :=
      (((FractalReal.continuous_ofReal α).comp
        (continuous_const.sub continuous_id)).mul continuous_const).continuousOn
    rw [localFracIntegral_eq_intervalIntegral hα hab.le hbdd hcont]
    congr 1
    have hint_poly : ∫ x in a..b,
        (FractalReal.ofReal α (b - x) * (1 : FractalReal α)).val = (b - a) ^ 2 / 2 := by
      have heq : (fun x : ℝ ↦ (FractalReal.ofReal α (b - x) * (1 : FractalReal α)).val) =
          fun x ↦ b - x := by
        funext x; simp only [mul_one, FractalReal.val_ofReal]
      have hb : IntervalIntegrable (fun _ : ℝ ↦ b) volume a b := intervalIntegrable_const
      have hx : IntervalIntegrable (fun x : ℝ ↦ x) volume a b :=
        continuous_id.intervalIntegrable a b
      rw [heq, intervalIntegral.integral_sub hb hx,
        intervalIntegral.integral_const, smul_eq_mul, integral_id]
      ring
    rw [hint_poly]
  have hquad_val :
      localFracIntegral α
          (fun x ↦ FractalReal.ofReal α (b - x) * FractalReal.ofReal α (x - a) * 1) a b =
        (Real.Gamma (1 + α))⁻¹ • FractalReal.ofReal α ((b - a) ^ 3 / 6) := by
    have hbdd : ∃ M : ℝ, ∀ x ∈ Icc a b,
        |(FractalReal.ofReal α (b - x) * FractalReal.ofReal α (x - a) *
          (1 : FractalReal α)).val| ≤ M :=
      ⟨(b - a) ^ 2, fun x hx ↦ by
        rw [mul_one, FractalReal.val_mul, FractalReal.val_ofReal, FractalReal.val_ofReal,
          abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1))]
        nlinarith [hx.1, hx.2]⟩
    have hcont : ContinuousOn
        (fun x ↦ FractalReal.ofReal α (b - x) * FractalReal.ofReal α (x - a) *
          (1 : FractalReal α)) (Ioo a b) :=
      ((((FractalReal.continuous_ofReal α).comp (continuous_const.sub continuous_id)).mul
        ((FractalReal.continuous_ofReal α).comp (continuous_id.sub continuous_const))).mul
        continuous_const).continuousOn
    rw [localFracIntegral_eq_intervalIntegral hα hab.le hbdd hcont]
    congr 1
    have hint_poly : ∫ x in a..b,
        (FractalReal.ofReal α (b - x) * FractalReal.ofReal α (x - a) *
          (1 : FractalReal α)).val = (b - a) ^ 3 / 6 := by
      have heq : (fun x : ℝ ↦
            (FractalReal.ofReal α (b - x) * FractalReal.ofReal α (x - a) *
              (1 : FractalReal α)).val) =
          fun x ↦ (-a * b) + (a + b) * x - x ^ 2 := by
        funext x
        simp only [mul_one, FractalReal.val_mul, FractalReal.val_ofReal]
        ring
      rw [heq]
      have h0 : IntervalIntegrable (fun _ : ℝ ↦ -a * b) volume a b := intervalIntegrable_const
      have h1 : IntervalIntegrable (fun x : ℝ ↦ (a + b) * x) volume a b :=
        (continuous_const.mul continuous_id).intervalIntegrable a b
      have h2 : IntervalIntegrable (fun x : ℝ ↦ x ^ 2) volume a b :=
        (continuous_id.pow 2).intervalIntegrable a b
      rw [intervalIntegral.integral_sub (h0.add h1) h2,
        intervalIntegral.integral_add h0 h1,
        intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_const_mul, integral_id, integral_pow]
      norm_num
      ring
    rw [hint_poly]
  have hη_le_int :
      localFracIntegral α (fun x ↦ η (f (a + b - x)) (f x) * (1 : FractalReal α)) a b ≤
        (Real.Gamma (1 + α))⁻¹ • (FractalReal.ofReal α (b - a) * Mη) := by
    have hpt_M : ∀ x ∈ Icc a b, η (f (a + b - x)) (f x) * (1 : FractalReal α) ≤ Mη := by
      intro x hx
      rw [mul_one]
      exact hMη (a + b - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ x hx
    have hM_int : IsLocalFracIntegrable α (fun _ : ℝ ↦ Mη) a b :=
      ⟨_, hasLocalFracIntegral_const α Mη a b⟩
    have hmono := localFracIntegral_mono_on hα hab.le hpt_M hη1_int hM_int
    rwa [localFracIntegral_const, mul_comm Mη (FractalReal.ofReal α (b - a))] at hmono
  have hfw_eq : (fun x ↦ f x * (1 : FractalReal α)) = f := by funext x; exact mul_one (f x)
  obtain ⟨hF_left, hF_right⟩ := hfejer
  rw [hw_val, hsq_val, hfw_eq] at hF_left
  rw [hw_val, hbx_val, hquad_val, hfw_eq] at hF_right
  have hη_ab : (η (f a) (f b)).val ≤ Mη.val := hMη a ⟨le_rfl, hab.le⟩ b ⟨hab.le, le_rfl⟩
  have hη_ba : (η (f b) (f a)).val ≤ Mη.val := hMη b ⟨hab.le, le_rfl⟩ a ⟨le_rfl, hab.le⟩
  have hc_nn : 0 ≤ c := hf.1
  simp only [FractalReal.le_iff_val_le, FractalReal.val_sub, FractalReal.val_add,
    FractalReal.val_mul, FractalReal.val_div, FractalReal.val_smul, FractalReal.val_one,
    FractalReal.val_ofReal] at hF_left hF_right hη_le_int ⊢
  let K : ℝ := Real.Gamma (1 + α) / (b - a)
  have hK_pos : 0 < K := div_pos hΓ_pos hba_pos
  have hK_left := mul_le_mul_of_nonneg_left hF_left hK_pos.le
  have hK_right := mul_le_mul_of_nonneg_left hF_right hK_pos.le
  have hL_id1 : K * ((f ((a + b) / 2)).val * ((Real.Gamma (1 + α))⁻¹ * (b - a)) -
        1 / 2 * (localFracIntegral α (fun x ↦ η (f (a + b - x)) (f x) * 1) a b).val +
        c / 4 * ((Real.Gamma (1 + α))⁻¹ * ((b - a) ^ 3 / 3))) =
      (f ((a + b) / 2)).val -
        K / 2 * (localFracIntegral α (fun x ↦ η (f (a + b - x)) (f x) * 1) a b).val +
        c * (b - a) ^ 2 / 12 := by
    dsimp only [K]; field_simp [hΓ_ne, hba_pos.ne']; ring
  have hL_id2 : K / 2 * ((Real.Gamma (1 + α))⁻¹ * ((b - a) * Mη.val)) = Mη.val / 2 := by
    dsimp only [K]; field_simp [hΓ_ne, hba_pos.ne']
  have hη_scaled : K / 2 * (localFracIntegral α (fun x ↦ η (f (a + b - x)) (f x) * 1) a b).val ≤
      Mη.val / 2 := by
    calc
      K / 2 * (localFracIntegral α (fun x ↦ η (f (a + b - x)) (f x) * 1) a b).val
        ≤ K / 2 * ((Real.Gamma (1 + α))⁻¹ * ((b - a) * Mη.val)) :=
          mul_le_mul_of_nonneg_left hη_le_int (by positivity)
      _ = Mη.val / 2 := hL_id2
  have hmid_id : Real.Gamma (1 + α) * ((localFracIntegral α f a b).val -
        c / 4 * (b - a) ^ 3 * (1 / (3 * Real.Gamma (1 + α)))) / (b - a) =
      K * (localFracIntegral α f a b).val - c * (b - a) ^ 2 / 12 := by
    dsimp only [K]; field_simp [hΓ_ne, hba_pos.ne']; ring
  have hrhs1_id : ((f a).val + (f b).val) / 2 + Real.Gamma (1 + α) *
        (((η (f a) (f b)).val + (η (f b) (f a)).val) / 2 * (1 / (2 * Real.Gamma (1 + α))) -
          c * (b - a) ^ 2 * (1 / (2 * Real.Gamma (1 + α)) - 1 / (3 * Real.Gamma (1 + α)))) =
      K * (((f a).val + (f b).val) / 2 * ((Real.Gamma (1 + α))⁻¹ * (b - a)) +
        ((η (f a) (f b)).val + (η (f b) (f a)).val) / (2 * (b - a)) *
          ((Real.Gamma (1 + α))⁻¹ * ((b - a) ^ 2 / 2)) -
        c * ((Real.Gamma (1 + α))⁻¹ * ((b - a) ^ 3 / 6))) := by
    dsimp only [K]; field_simp [hΓ_ne, hba_pos.ne']; ring
  have hrhs2_id : ((f a).val + (f b).val) / 2 + Real.Gamma (1 + α) *
        (Mη.val * (1 / (2 * Real.Gamma (1 + α))) -
          c * (b - a) ^ 2 * (1 / (2 * Real.Gamma (1 + α)) - 1 / (3 * Real.Gamma (1 + α)))) =
      ((f a).val + (f b).val) / 2 + Mη.val / 2 - c * (b - a) ^ 2 / 6 := by
    field_simp [hΓ_ne]; ring
  have hrhs1_simp : ((f a).val + (f b).val) / 2 + Real.Gamma (1 + α) *
        (((η (f a) (f b)).val + (η (f b) (f a)).val) / 2 * (1 / (2 * Real.Gamma (1 + α))) -
          c * (b - a) ^ 2 * (1 / (2 * Real.Gamma (1 + α)) - 1 / (3 * Real.Gamma (1 + α)))) =
      ((f a).val + (f b).val) / 2 + ((η (f a) (f b)).val + (η (f b) (f a)).val) / 4 -
        c * (b - a) ^ 2 / 6 := by
    field_simp [hΓ_ne]; ring
  have hc_nonneg : 0 ≤ c * (b - a) ^ 2 / 12 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith

/-- Setting $\eta(u, v) = u - v$ in the Hermite–Hadamard–Fejér inequality yields the corresponding
weighted inequality for generalized strongly convex functions $GSC_\alpha^c([a, b])$. -/
theorem fejer_genStronglyConvex_remark {α : ℝ} (hα : -1 < α)
    {f : ℝ → FractalReal α} {c a b : ℝ} (hab : a < b)
    (hf : IsGenStronglyConvex f c (Icc a b))
    {w : ℝ → FractalReal α} (hw_nonneg : ∀ x ∈ Icc a b, w x ∈ RalphaNonneg α)
    (hw_symm : IsSymmetricAboutMid w a b)
    (hw_int : IsLocalFracIntegrableOn α w a b) :
    localFracIntegral α (fun x ↦ (f (a + b - x) - f x) * w x) a b = 0 ∧
      f ((a + b) / 2) * localFracIntegral α w a b +
          FractalReal.ofReal α c / FractalReal.ofReal α 4 *
            localFracIntegral α
              (fun x ↦ FractalReal.ofReal α ((a + b - 2 * x) ^ 2) * w x) a b ≤
        localFracIntegral α (fun x ↦ f x * w x) a b ∧
      localFracIntegral α (fun x ↦ f x * w x) a b ≤
        (f a + f b) / FractalReal.ofReal α 2 * localFracIntegral α w a b -
          FractalReal.ofReal α c *
            localFracIntegral α (fun x ↦
              FractalReal.ofReal α (b - x) * FractalReal.ofReal α (x - a) * w x) a b := by
  have hf' : IsGenStronglyEtaConvex f (fun u v ↦ u - v) c (Icc a b) :=
    (isGenStronglyEtaConvex_sub_iff_isGenStronglyConvex f c (Icc a b)).mpr hf
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hf_upper : ∀ x ∈ Icc a b, (f x).val ≤ max (f a).val (f b).val := by
    intro x hx
    let t : ℝ := (x - a) / (b - a)
    have ht_nn : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hba_pos.le
    have ht_le : t ≤ 1 := (div_le_one hba_pos).mpr (by linarith [hx.2])
    have hpt : t * b + (1 - t) * a = x := by dsimp only [t]; field_simp [hba_pos.ne']; ring
    have hconv := hf.2 b ⟨hab.le, le_rfl⟩ a ⟨le_rfl, hab.le⟩ t ⟨ht_nn, ht_le⟩
    rw [hpt] at hconv
    simp only [FractalReal.le_iff_val_le, FractalReal.val_sub, FractalReal.val_add,
      FractalReal.val_mul, FractalReal.val_ofReal] at hconv
    have hc_nn : 0 ≤ c * t * (1 - t) * (b - a) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg hf.1 ht_nn) (sub_nonneg.mpr ht_le)) (sq_nonneg _)
    have h1 : t * (f b).val ≤ t * max (f a).val (f b).val :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) ht_nn
    have h2 : (1 - t) * (f a).val ≤ (1 - t) * max (f a).val (f b).val :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr ht_le)
    linarith
  have hf_lower : ∀ y ∈ Icc a b,
      2 * (f ((a + b) / 2)).val - max (f a).val (f b).val ≤ (f y).val := by
    intro y hy
    have hrefl_mem : a + b - y ∈ Icc a b := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hmid : (1 / 2 : ℝ) * (a + b - y) + (1 - 1 / 2) * y = (a + b) / 2 := by ring
    have hconv := hf.2 (a + b - y) hrefl_mem y hy (1 / 2) (by norm_num)
    rw [hmid] at hconv
    simp only [FractalReal.le_iff_val_le, FractalReal.val_sub, FractalReal.val_add,
      FractalReal.val_mul, FractalReal.val_ofReal] at hconv
    have hc_nn : 0 ≤ c * (1 / 2) * (1 - 1 / 2) * (a + b - y - y) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg hf.1 (by norm_num)) (by norm_num)) (sq_nonneg _)
    have hup := hf_upper (a + b - y) hrefl_mem
    linarith
  let Mη : FractalReal α :=
    FractalReal.ofReal α (2 * max (f a).val (f b).val - 2 * (f ((a + b) / 2)).val)
  have hMη : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, f x - f y ≤ Mη := by
    intro x hx y hy
    change (f x).val - (f y).val ≤ 2 * max (f a).val (f b).val - 2 * (f ((a + b) / 2)).val
    linarith [hf_upper x hx, hf_lower y hy]
  have hw_ab : IsLocalFracIntegrable α w a b := hw_int.isLocalFracIntegrable hab.le
  have hw_bdd : ∃ Mw : ℝ, ∀ x ∈ Icc a b, |(w x).val| ≤ Mw :=
    bdd_of_hasLocalFracIntegral_symm hα hab.le (fun x hx ↦ (hw_symm x hx).symm)
      hw_ab.hasLocalFracIntegral
  have hf_bdd := hf'.bddOn_Icc hab.le hMη
  have hf_cont := hf'.continuousOn_Ioo hab.le hMη
  have hfw_int : IsLocalFracIntegrable α (fun x ↦ f x * w x) a b :=
    isLocalFracIntegrable_mul_of_bdd_continuousOn_Ioo hα hab.le hf_bdd hf_cont hw_bdd hw_ab
  have hfref_bdd : ∃ M : ℝ, ∀ x ∈ Icc a b, |(f (a + b - x)).val| ≤ M := by
    obtain ⟨M, hM⟩ := hf_bdd
    exact ⟨M, fun x hx ↦ hM _ ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩
  have hfref_cont : ContinuousOn (fun x ↦ f (a + b - x)) (Ioo a b) :=
    hf_cont.comp (continuous_const.sub continuous_id).continuousOn
      fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hfrefw_int : IsLocalFracIntegrable α (fun x ↦ f (a + b - x) * w x) a b :=
    isLocalFracIntegrable_mul_of_bdd_continuousOn_Ioo hα hab.le hfref_bdd hfref_cont hw_bdd hw_ab
  have hdiff_int : IsLocalFracIntegrable α (fun x ↦ (f (a + b - x) - f x) * w x) a b := by
    have heq : (fun x ↦ (f (a + b - x) - f x) * w x) =
        fun x ↦ f (a + b - x) * w x - f x * w x := by funext x; ring
    rw [heq]
    exact ⟨_, hfrefw_int.hasLocalFracIntegral.sub hfw_int.hasLocalFracIntegral⟩
  have hdiff_zero : localFracIntegral α (fun x ↦ (f (a + b - x) - f x) * w x) a b = 0 := by
    have heq : (fun x ↦ (f (a + b - x) - f x) * w x) =
        fun x ↦ f (a + b - x) * w x - f x * w x := by funext x; ring
    have hrefl : HasLocalFracIntegral α (fun x ↦ f (a + b - (a + b - x)) * w (a + b - x))
        (localFracIntegral α (fun x ↦ f x * w x) a b) a b := by
      have hcongr : ∀ x ∈ Icc a b, f x * w x = f (a + b - (a + b - x)) * w (a + b - x) := by
        intro x hx
        rw [show a + b - (a + b - x) = x by ring, ← hw_symm x hx]
      rw [hasLocalFracIntegral_of_le hab.le]
      intro ε hε
      obtain ⟨δ, hδ, hP⟩ := (hasLocalFracIntegral_of_le hab.le).mp hfw_int.hasLocalFracIntegral ε hε
      refine ⟨δ, hδ, fun P hPm ↦ ?_⟩
      have hsum_eq : localFracLeftSum α (fun x ↦ f x * w x) P =
          localFracLeftSum α (fun x ↦ f (a + b - (a + b - x)) * w (a + b - x)) P := by
        simp only [localFracLeftSum_def]
        congr 1
        congr 1
        funext i
        rw [hcongr _ (P.pts_mem_Icc i.castSucc)]
      simpa only [← hsum_eq] using hP P hPm
    have hsym := hasLocalFracIntegral_comp_symm_eq hfrefw_int.hasLocalFracIntegral hrefl
    rw [heq, localFracIntegral_sub hfrefw_int hfw_int, ← hsym, sub_self]
  have hmain := fejer_genStronglyEtaConvex hα hab hf' hMη hw_nonneg hw_symm hw_int hdiff_int
  have hR0 : (f a - f b) + (f b - f a) = 0 := by ring
  dsimp only at hmain
  rw [hdiff_zero, hR0] at hmain
  refine ⟨hdiff_zero, ?_⟩
  simpa only [mul_zero, sub_zero, zero_div, zero_mul, add_zero] using hmain

end Papers.arxiv_2004_06852
