module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kishor D. Kucche, Sagar T. Sutar, "Analysis
   of Nonlinear Fractional Differential Equations Involving Atangana-Baleanu-Caputo Derivative",
   arXiv:2007.09132, https://arxiv.org/abs/2007.09132, DOI:
   https://doi.org/10.1016/j.chaos.2020.110556. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_09132.GlobalComparison
public import Papers.arxiv_2007_09132.LocalExistence

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Global Existence and Uniqueness for Atangana–Baleanu–Caputo FDEs (`arXiv:2007.09132v1`)

Formalizes Section 6 (Theorem 6.2, lines 668–730 of
`main.tex`) for Kishor D. Kucche and Sagar T. Sutar, *Analysis of
Nonlinear Fractional Differential Equations Involving Atangana--Baleanu--Caputo Derivative*,
`arXiv:2007.09132v1`, under standard Lean axioms, together with a finite-time fold-singularity
counterexample without sub-critical local Lipschitz regularity, the sharp repaired global
existence and uniqueness theorem by comparison, and a concrete non-constant global witness.

## Main declarations

- `Papers.arxiv_2007_09132.not_global_abCFDESolution_of_comparison_without_lipschitz`:
  finite-time fold-singularity counterexample refuting the literal global continuation claim of
  Theorem 6.2 when `f` lacks sub-critical local Lipschitz regularity (`L₂ < B(α) / (1 - α)`).
- `Papers.arxiv_2007_09132.exists_global_abCFDESolution_of_comparison`: sharp repaired global
  existence, strict comparison bound `|ω τ| < η τ`, and finite-horizon uniqueness on `[0, ∞)`
  under `f 0 ω₀ = 0` and sub-critical local joint Lipschitz bounds on every `abCylinder T 0 b`.
- `Papers.arxiv_2007_09132.exists_global_abCFDESolution_of_comparison_witness`: concrete
  non-constant global solution witness for `exists_global_abCFDESolution_of_comparison` with
  `ω 1 ≠ 0`.

## Source correspondence

* `main.tex`:
  - Section 6, Theorem 6.2 (lines 668–730):
    `Papers.arxiv_2007_09132.not_global_abCFDESolution_of_comparison_without_lipschitz`,
    `Papers.arxiv_2007_09132.exists_global_abCFDESolution_of_comparison`,
    `Papers.arxiv_2007_09132.exists_global_abCFDESolution_of_comparison_witness`.

## Formalization notes

1. **Statement and proof discrepancies in Theorem 6.2 (lines 668–730,
   `arXiv:2007.09132v1`)**:
   - *Counterexample without sub-critical local Lipschitz regularity*: Theorem 6.2 assumes only
     continuity of `f` and `g ≥ 0` with `|f(τ, ω)| ≤ g(τ, |ω|)`, local existence of a solution
     for `f` starting at `ω₀`, and existence of a global maximal solution `η` for `g` starting at
     `u₀ > |ω₀|`, concluding that `ω` extends to `[0, ∞)`. Taking `B ≡ 1`, `α = 1 / 2`,
     `ω₀ = 0`, `u₀ = 2`,
     `f(τ, ω) = (2 ω² + max(τ, 0)) max(0, min(1, 2 - |ω|))`,
     `g(τ, u) = (2 u² + max(τ, 0)) max(2 - u, 0) + 2 max(u - 2, 0)`, and `η ≡ 2`, both `f` and
     `g` are globally continuous with `g ≥ 0`, `|f(τ, ω)| ≤ g(τ, |ω|)`, `|ω₀| < u₀`, a local
     solution exists on `[0, β]` (`β > 0`), and `η` is the unique global maximal solution of the
     comparison problem; yet the equivalent Volterra equation hits a fold singularity before
     `τ = 1`, so no solution exists on `[0, 1]` or `[0, ∞)`
     (`not_global_abCFDESolution_of_comparison_without_lipschitz`).
   - *Proof gaps in lines 711–728*: the continuation argument invokes unstated Lipschitz bounds
     `L₁, L₂` with `L₂ < B(α) / (1 - α)` (line 713) and attempts to continue by solving an initial
     value problem anchored at `τ = β` (lines 724–728), ignoring the nonlocal memory from `0`.
   - *Sharp repair*: assuming `f(0, ω₀) = 0`, `|f(τ, x)| ≤ g(τ, |x|)`, `|ω₀| < u₀`, a global
     comparison solution `η` on `[0, ∞)`, and a sub-critical joint Lipschitz bound
     `L₂ < B(α) / (1 - α)` on every cylinder `abCylinder T 0 b` (`T > 0, b > 0`), clamping `f`
     to compact cylinders `[0, n + 1] × [-R_n, R_n]` yields unique solutions `ω_n` staying
     strictly inside `|ω_n(τ)| < η(τ)` via the fractional Kato inequality and
     `IsABCFDESolutionOn.abs_lt_of_comparison_lt_zero`; these solutions glue coherently to a
     unique global solution on `[0, ∞)` (`exists_global_abCFDESolution_of_comparison`).
-/

public section

namespace Papers.arxiv_2007_09132

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real Topology

/-! ### Part 1: Finite-Time Fold-Singularity Counterexample to Literal Theorem 6.2 -/

section Counterexample

/-- Finite-time fold-singularity counterexample refuting the literal global continuation claim of
Theorem 6.2 (lines 668–730) without sub-critical local Lipschitz regularity:
with $B \equiv 1$, $\alpha = 1 / 2$, $\omega_0 = 0$, $u_0 = 2$,
$f(\tau, \omega) = (2\omega^2 + \max(\tau, 0)) \max(0, \min(1, 2 - |\omega|))$,
$g(\tau, u) = (2 u^2 + \max(\tau, 0)) \max(2 - u, 0) + 2 \max(u - 2, 0)$, and $\eta \equiv 2$,
all stated hypotheses of Theorem 6.2 hold (including local existence on $[0, \beta]$ for some
$\beta > 0$ and global maximality of $\eta$), yet no solution of the Atangana–Baleanu–Caputo
initial value problem for $f$ exists on $[0, 1]$ or globally on $[0, \infty)$. -/
theorem not_global_abCFDESolution_of_comparison_without_lipschitz :
    let B : ℝ → ℝ := fun _ ↦ 1
    let α : ℝ := 1 / 2
    let ω₀ : ℝ := 0
    let u₀ : ℝ := 2
    let f : ℝ → ℝ → ℝ := fun τ ω ↦ (2 * ω ^ 2 + max τ 0) * max 0 (min 1 (2 - |ω|))
    let g : ℝ → ℝ → ℝ :=
      fun τ u ↦ (2 * u ^ 2 + max τ 0) * max (2 - u) 0 + 2 * max (u - 2) 0
    let η : ℝ → ℝ := fun _ ↦ 2
    IsABNormalization B ∧
      Continuous (Function.uncurry f) ∧
      Continuous (Function.uncurry g) ∧
      (∀ τ ≥ 0, ∀ u ≥ 0, 0 ≤ g τ u) ∧
      (∀ τ ≥ 0, ∀ ω : ℝ, |f τ ω| ≤ g τ |ω|) ∧
      |ω₀| < u₀ ∧
      0 ≤ u₀ ∧
      (∃ β > 0, ∃ ω_loc : ℝ → ℝ, IsABCFDESolutionOn B α β f ω₀ ω_loc) ∧
      IsGlobalMaximalABCFDESolution B α g u₀ η ∧
      (¬ ∃ ω : ℝ → ℝ, IsABCFDESolutionOn B α 1 f ω₀ ω) ∧
      ¬ ∃ ω : ℝ → ℝ, IsGlobalABCFDESolution B α f ω₀ ω := by
  dsimp only
  let B : ℝ → ℝ := fun _ ↦ 1
  let α : ℝ := 1 / 2
  let ω₀ : ℝ := 0
  let u₀ : ℝ := 2
  let f : ℝ → ℝ → ℝ := fun τ ω ↦ (2 * ω ^ 2 + max τ 0) * max 0 (min 1 (2 - |ω|))
  let g : ℝ → ℝ → ℝ :=
    fun τ u ↦ (2 * u ^ 2 + max τ 0) * max (2 - u) 0 + 2 * max (u - 2) 0
  let η : ℝ → ℝ := fun _ ↦ 2
  have hf_cont : Continuous (Function.uncurry f) := by
    change Continuous fun p : ℝ × ℝ ↦
      (2 * p.2 ^ 2 + max p.1 0) * max 0 (min 1 (2 - |p.2|))
    exact ((continuous_const.mul (continuous_snd.pow 2)).add
      (continuous_fst.max continuous_const)).mul
      (continuous_const.max (continuous_const.min (continuous_const.sub continuous_snd.abs)))
  have hg_cont : Continuous (Function.uncurry g) := by
    change Continuous fun p : ℝ × ℝ ↦
      (2 * p.2 ^ 2 + max p.1 0) * max (2 - p.2) 0 + 2 * max (p.2 - 2) 0
    exact (((continuous_const.mul (continuous_snd.pow 2)).add
      (continuous_fst.max continuous_const)).mul
      ((continuous_const.sub continuous_snd).max continuous_const)).add
      (continuous_const.mul ((continuous_snd.sub continuous_const).max continuous_const))
  have hg_nn : ∀ τ ≥ 0, ∀ u ≥ 0, 0 ≤ g τ u := fun _ _ _ _ ↦ by dsimp [g]; positivity
  have hfg : ∀ τ ≥ 0, ∀ ω : ℝ, |f τ ω| ≤ g τ |ω| := fun τ _ ω ↦ by
    dsimp [f, g]
    have hf_nn : 0 ≤ (2 * ω ^ 2 + max τ 0) * max 0 (min 1 (2 - |ω|)) := by positivity
    rw [abs_of_nonneg hf_nn, ← sq_abs ω]
    have hmin : max 0 (min 1 (2 - |ω|)) ≤ max (2 - |ω|) 0 :=
      max_le (le_max_right _ _) ((min_le_right _ _).trans (le_max_left _ _))
    have hmul :
        (2 * |ω| ^ 2 + max τ 0) * max 0 (min 1 (2 - |ω|)) ≤
          (2 * |ω| ^ 2 + max τ 0) * max (2 - |ω|) 0 :=
      mul_le_mul_of_nonneg_left hmin (by positivity)
    linarith [le_max_right (|ω| - 2) 0]
  have hloc : ∃ β > 0, ∃ ω_loc : ℝ → ℝ, IsABCFDESolutionOn B α β f ω₀ ω_loc := by
    have hf_cyl_eq : ∀ p ∈ abCylinder (1 / 8) 0 (1 / 4), f p.1 p.2 = 2 * p.2 ^ 2 + p.1 := by
      intro p hp
      obtain ⟨⟨hp0, -⟩, hp2⟩ := mem_abCylinder_iff.mp hp
      rw [sub_zero] at hp2
      dsimp [f]
      rw [max_eq_left hp0, min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]
    have hf_bdd : ∀ p ∈ abCylinder (1 / 8) 0 (1 / 4), |f p.1 p.2| ≤ 1 / 4 := by
      intro p hp
      rw [hf_cyl_eq p hp]
      obtain ⟨⟨hp0, hp1⟩, hp2⟩ := mem_abCylinder_iff.mp hp
      rw [sub_zero] at hp2
      have hsq : p.2 ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        rw [← sq_abs p.2]
        exact pow_le_pow_left₀ (abs_nonneg _) hp2 2
      have hnn : 0 ≤ 2 * p.2 ^ 2 + p.1 := by positivity
      rw [abs_of_nonneg hnn]
      linarith
    have hf_lip : ∀ p ∈ abCylinder (1 / 8) 0 (1 / 4), ∀ q ∈ abCylinder (1 / 8) 0 (1 / 4),
        |f p.1 p.2 - f q.1 q.2| ≤ 1 * |p.1 - q.1| + 1 * |p.2 - q.2| := by
      intro p hp q hq
      rw [hf_cyl_eq p hp, hf_cyl_eq q hq]
      obtain ⟨-, hp2⟩ := mem_abCylinder_iff.mp hp
      obtain ⟨-, hq2⟩ := mem_abCylinder_iff.mp hq
      rw [sub_zero] at hp2 hq2
      rw [show 2 * p.2 ^ 2 + p.1 - (2 * q.2 ^ 2 + q.1) =
          (p.1 - q.1) + 2 * (p.2 + q.2) * (p.2 - q.2) by ring]
      have hsum : |2 * (p.2 + q.2)| ≤ 1 := by
        calc |2 * (p.2 + q.2)| = 2 * |p.2 + q.2| := by
              rw [abs_mul, abs_of_pos zero_lt_two]
          _ ≤ 2 * (|p.2| + |q.2|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) zero_le_two
          _ ≤ 2 * (1 / 4 + 1 / 4) := by linarith
          _ = 1 := by norm_num
      calc |(p.1 - q.1) + 2 * (p.2 + q.2) * (p.2 - q.2)|
          ≤ |p.1 - q.1| + |2 * (p.2 + q.2) * (p.2 - q.2)| := abs_add_le _ _
        _ = |p.1 - q.1| + |2 * (p.2 + q.2)| * |p.2 - q.2| := by rw [abs_mul]
        _ ≤ 1 * |p.1 - q.1| + 1 * |p.2 - q.2| := by
            rw [one_mul]
            exact add_le_add_right
              (mul_le_mul_of_nonneg_right hsum (abs_nonneg _)) _
    have hf0 : f 0 ω₀ = 0 := by dsimp [f, ω₀]; norm_num
    obtain ⟨ω_loc, hω_loc, -⟩ := exists_local_abCFDESolutionOn (B := B) (α := α)
      (T := 1 / 8) (ω₀ := ω₀) (b := 1 / 4) (M := 1 / 4) (L₁ := 1) (L₂ := 1)
      (by norm_num) (by norm_num) (by norm_num) zero_lt_one (by norm_num) (by norm_num)
      hf_bdd (by dsimp [B, α]; norm_num) hf_lip hf0
    exact ⟨localExistenceHorizon B α (1 / 8) (1 / 4) (1 / 4),
      localExistenceHorizon_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      ω_loc, hω_loc⟩
  have hη_max : IsGlobalMaximalABCFDESolution B α g u₀ η := by
    rw [isGlobalMaximalABCFDESolution_iff]
    refine ⟨fun T hT ↦ ?_, fun u hu τ hτ ↦ ?_⟩
    · rw [isABCFDESolutionOn_iff]
      refine ⟨memSobolevH1Icc_const 0 T 2, fun τ _ ↦ ?_, rfl⟩
      dsimp [B, α, g, η]
      rw [atanganaBaleanuCaputoDeriv_const]
      norm_num
    · let T : ℝ := τ + 1
      have hT : 0 < T := by linarith
      have huT := hu T hT
      obtain ⟨hu_volt, -⟩ :=
        huT.isABVolterraSolutionOn hT.le (by norm_num) (by norm_num) zero_lt_one
      obtain ⟨hu_cont, hu_eq⟩ := isABVolterraSolutionOn_iff.mp hu_volt
      have hg_all_nn : ∀ σ ≥ 0, ∀ x : ℝ, 0 ≤ g σ x := fun _ _ _ ↦ by dsimp [g]; positivity
      have hu_ge2 : ∀ σ ∈ Icc 0 T, 2 ≤ u σ := fun σ hσ ↦ by
        have hvol := hu_eq σ hσ
        have hAB : 0 ≤ atanganaBaleanuIntegral 1 (1 / 2) 0 (fun s ↦ g s (u s)) σ :=
          atanganaBaleanuIntegral_nonneg (by norm_num) (by norm_num) zero_lt_one hσ.1
            fun s hs ↦ hg_all_nn s hs.1 (u s)
        dsimp [B, α, u₀] at hvol
        linarith
      have hg_lin : ∀ σ ∈ Icc 0 T, g σ (u σ) = 2 * (u σ - 2) := fun σ hσ ↦ by
        have h2 := hu_ge2 σ hσ
        dsimp [g]
        rw [max_eq_right (by linarith : 2 - u σ ≤ 0), mul_zero, zero_add,
          max_eq_left (by linarith : 0 ≤ u σ - 2)]
      have hRL : ∀ s ∈ Icc 0 T, riemannLiouvilleIntegral (1 / 2) 0 (fun σ ↦ u σ - 2) s = 0 :=
        fun s hs ↦ by
          have hvol := hu_eq s hs
          dsimp [B, α, u₀] at hvol
          rw [atanganaBaleanuIntegral_def] at hvol
          have hcongr :
              riemannLiouvilleIntegral (1 / 2) 0 (fun σ ↦ g σ (u σ)) s =
                riemannLiouvilleIntegral (1 / 2) 0 (fun σ ↦ 2 * (u σ - 2)) s :=
            riemannLiouvilleIntegral_congr fun σ hσ ↦ hg_lin σ ⟨hσ.1.le, hσ.2.le.trans hs.2⟩
          have hsmul :
              riemannLiouvilleIntegral (1 / 2) 0 (fun σ ↦ 2 * (u σ - 2)) s =
                2 * riemannLiouvilleIntegral (1 / 2) 0 (fun σ ↦ u σ - 2) s := by
            change riemannLiouvilleIntegral (1 / 2) 0 ((2 : ℝ) • fun σ ↦ u σ - 2) s = _
            rw [riemannLiouvilleIntegral_const_smul, smul_eq_mul]
          rw [hg_lin s hs, hcongr, hsmul] at hvol
          simp only [smul_eq_mul] at hvol
          linarith
      have hu_eq2 := eq_zero_of_riemannLiouvilleIntegral_eq_zero_of_nonneg
        (by norm_num : (0 : ℝ) < 1 / 2) hT (hu_cont.sub continuousOn_const)
        (fun s hs ↦ sub_nonneg.mpr (hu_ge2 s hs)) hRL τ ⟨hτ, by linarith⟩
      change u τ - 2 = 0 at hu_eq2
      dsimp [η]
      linarith
  have hnot_one : ¬ ∃ ω : ℝ → ℝ, IsABCFDESolutionOn B α 1 f ω₀ ω := by
    rintro ⟨ω, hω⟩
    obtain ⟨hvolt, -⟩ :=
      hω.isABVolterraSolutionOn zero_le_one (by norm_num) (by norm_num) zero_lt_one
    obtain ⟨hcont, heq⟩ := isABVolterraSolutionOn_iff.mp hvolt
    have h0 : ω 0 = 0 := (isABCFDESolutionOn_iff.mp hω).2.2
    have hf_all_nn : ∀ σ x : ℝ, 0 ≤ f σ x := fun σ x ↦ by dsimp [f]; positivity
    have hRL_nn : ∀ τ ∈ Icc (0 : ℝ) 1,
        0 ≤ riemannLiouvilleIntegral (1 / 2) 0 (fun σ ↦ f σ (ω σ)) τ :=
      fun τ _ ↦ riemannLiouvilleIntegral_nonneg (by norm_num) fun _ _ ↦ hf_all_nn _ _
    have hω_nn : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ ω τ := fun τ hτ ↦ by
      have h1 := heq τ hτ
      dsimp [B, α, ω₀] at h1
      rw [atanganaBaleanuIntegral_def] at h1
      simp only [smul_eq_mul] at h1
      linarith [hf_all_nn τ (ω τ), hRL_nn τ hτ]
    have hω1_lt : ω 1 < 1 := by
      by_contra! hge
      obtain ⟨τ₀, hτ₀, hωτ₀⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hcont
        (show (1 : ℝ) ∈ Icc (ω 0) (ω 1) by rw [h0]; exact ⟨zero_le_one, hge⟩)
      have hτ₀_pos : 0 < τ₀ :=
        lt_of_le_of_ne hτ₀.1 fun hzero ↦ by rw [← hzero, h0] at hωτ₀; norm_num at hωτ₀
      have h1 := heq τ₀ hτ₀
      dsimp [B, α, ω₀] at h1
      rw [atanganaBaleanuIntegral_def] at h1
      simp only [smul_eq_mul] at h1
      have hf_val : f τ₀ (ω τ₀) = 2 + τ₀ := by
        dsimp [f]
        rw [hωτ₀, max_eq_left hτ₀.1]
        norm_num
      rw [hf_val, hωτ₀] at h1
      linarith [hRL_nn τ₀ hτ₀]
    have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hω1_abs : |ω 1| < 1 := abs_lt.mpr ⟨by linarith [hω_nn 1 h1_mem], hω1_lt⟩
    have hf1_val : f 1 (ω 1) = 2 * ω 1 ^ 2 + 1 := by
      dsimp [f]
      rw [max_eq_left zero_le_one, min_eq_left (by linarith : 1 ≤ 2 - |ω 1|),
        max_eq_right zero_le_one, mul_one]
    have h1 := heq 1 h1_mem
    dsimp [B, α, ω₀] at h1
    rw [atanganaBaleanuIntegral_def, hf1_val] at h1
    simp only [smul_eq_mul] at h1
    nlinarith [hRL_nn 1 h1_mem, sq_nonneg (ω 1 - 1 / 2)]
  exact ⟨isABNormalization_const_one, hf_cont, hg_cont, hg_nn, hfg, by norm_num, by norm_num,
    hloc, hη_max, hnot_one, fun ⟨ω, hω⟩ ↦ hnot_one ⟨ω, hω 1 zero_lt_one⟩⟩

end Counterexample

/-! ### Part 2: Sharp Repaired Global Existence and Uniqueness by Comparison -/

section RepairedGlobalExistence

private lemma eta_bound_on_Icc
    {B : ℝ → ℝ} {α T ω₀ u₀ : ℝ} {g : ℝ → ℝ → ℝ} {η : ℝ → ℝ}
    (hT : 0 < T) (hη : IsGlobalABCFDESolution B α g u₀ η) (hinit : |ω₀| < u₀) :
    ∃ R > 0, ∀ τ ∈ Icc 0 T, |η τ| ≤ R := by
  have hηT := hη T hT
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hηT.1.continuousOn
  have hR_pos : 0 < R := by
    have h0 := hR 0 ⟨le_rfl, hT.le⟩
    rw [Real.norm_eq_abs, (isABCFDESolutionOn_iff.mp hηT).2.2] at h0
    have h_abs : |ω₀| < |u₀| := hinit.trans_le (le_abs_self u₀)
    linarith [abs_nonneg ω₀]
  exact ⟨R, hR_pos, fun τ hτ ↦ by simpa only [Real.norm_eq_abs] using hR τ hτ⟩

private lemma eqOn_of_comparison_of_locallyLipschitz
    {B : ℝ → ℝ} {α T ω₀ u₀ : ℝ} {f g : ℝ → ℝ → ℝ} {η v₁ v₂ : ℝ → ℝ}
    (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α)
    (hfg : ∀ τ ≥ 0, ∀ x : ℝ, |f τ x| ≤ g τ |x|)
    (hη : IsGlobalABCFDESolution B α g u₀ η) (hinit : |ω₀| < u₀)
    (hf_lip : ∀ T > 0, ∀ b > 0, ∃ L₁ L₂ : ℝ, L₂ < B α / (1 - α) ∧
      ∀ p ∈ abCylinder T 0 b, ∀ q ∈ abCylinder T 0 b,
        |f p.1 p.2 - f q.1 q.2| ≤ L₁ * |p.1 - q.1| + L₂ * |p.2 - q.2|)
    (hv₁ : IsABCFDESolutionOn B α T f ω₀ v₁) (hv₂ : IsABCFDESolutionOn B α T f ω₀ v₂) :
    EqOn v₁ v₂ (Icc 0 T) := by
  obtain ⟨R, hR_pos, hR_bd⟩ := eta_bound_on_Icc hT hη hinit
  obtain ⟨L₁, L₂, hL₂, hlip⟩ := hf_lip T hT R hR_pos
  have hv₁_lt := hv₁.abs_lt_of_comparison_lt_zero hα0 hα1 hB (hη T hT)
    (fun τ hτ x _ ↦ hfg τ hτ.1 x) hinit
  have hv₂_lt := hv₂.abs_lt_of_comparison_lt_zero hα0 hα1 hB (hη T hT)
    (fun τ hτ x _ ↦ hfg τ hτ.1 x) hinit
  have hcyl₁ : ∀ τ ∈ Icc 0 T, |v₁ τ - 0| ≤ R := fun τ hτ ↦ by
    rw [sub_zero]
    exact (hv₁_lt τ hτ).le.trans ((le_abs_self _).trans (hR_bd τ hτ))
  have hcyl₂ : ∀ τ ∈ Icc 0 T, |v₂ τ - 0| ≤ R := fun τ hτ ↦ by
    rw [sub_zero]
    exact (hv₂_lt τ hτ).le.trans ((le_abs_self _).trans (hR_bd τ hτ))
  exact hv₁.eqOn_of_mem_abCylinder hv₂ hα0 hα1 hB hcyl₁ hcyl₂ hL₂ hlip

/-- Sharp repaired Theorem 6.2: assume $0 < \alpha < 1$, $B(\alpha) > 0$,
$f(0, \omega_0) = 0$, $|f(\tau, x)| \le g(\tau, |x|)$ for all $\tau \ge 0$ and $x \in \mathbb{R}$,
$\eta$ is a global solution of ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha u = g(\tau, u)$ with
$u(0) = u_0 > |\omega_0|$, and $f$ satisfies a sub-critical joint Lipschitz condition on every
compact cylinder `abCylinder T 0 b` ($T > 0$, $b > 0$) with $L_2 < B(\alpha) / (1 - \alpha)$.
Then there exists a global solution $\omega$ of the Atangana–Baleanu–Caputo initial value problem
on $[0, \infty)$ satisfying $|\omega(\tau)| < \eta(\tau)$ for all $\tau \ge 0$, unique on every
compact interval $[0, T]$ ($T > 0$). -/
theorem exists_global_abCFDESolution_of_comparison
    {B : ℝ → ℝ} {α ω₀ u₀ : ℝ} {f g : ℝ → ℝ → ℝ} {η : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α) (hf0 : f 0 ω₀ = 0)
    (hfg : ∀ τ ≥ 0, ∀ x : ℝ, |f τ x| ≤ g τ |x|)
    (hη : IsGlobalABCFDESolution B α g u₀ η) (hinit : |ω₀| < u₀)
    (hf_lip : ∀ T > 0, ∀ b > 0, ∃ L₁ L₂ : ℝ, L₂ < B α / (1 - α) ∧
      ∀ p ∈ abCylinder T 0 b, ∀ q ∈ abCylinder T 0 b,
        |f p.1 p.2 - f q.1 q.2| ≤ L₁ * |p.1 - q.1| + L₂ * |p.2 - q.2|) :
    ∃ ω : ℝ → ℝ,
      IsGlobalABCFDESolution B α f ω₀ ω ∧
        (∀ τ ≥ 0, |ω τ| < η τ) ∧
        ∀ T > 0, ∀ v : ℝ → ℝ, IsABCFDESolutionOn B α T f ω₀ v → EqOn v ω (Icc 0 T) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hex : ∀ n : ℕ, ∃ ω_n : ℝ → ℝ,
      IsABCFDESolutionOn B α ((n : ℝ) + 1) f ω₀ ω_n ∧
        ∀ τ ∈ Icc 0 ((n : ℝ) + 1), |ω_n τ| < η τ := by
    intro n
    let T_n : ℝ := (n : ℝ) + 1
    have hTn_pos : 0 < T_n := by dsimp [T_n]; positivity
    obtain ⟨R_n, hRn_pos, hRn_bd⟩ := eta_bound_on_Icc hTn_pos hη hinit
    obtain ⟨L₁, L₂, hL₂, hlip⟩ := hf_lip T_n hTn_pos R_n hRn_pos
    let fExt : ℝ → ℝ → ℝ := fun τ x ↦ f τ (abClamp 0 R_n x)
    have hfExt0 : fExt 0 ω₀ = 0 := by
      have h0_mem : (0 : ℝ) ∈ Icc 0 T_n := ⟨le_rfl, hTn_pos.le⟩
      have h0_bd := hRn_bd 0 h0_mem
      rw [(isABCFDESolutionOn_iff.mp (hη T_n hTn_pos)).2.2] at h0_bd
      have hω0_bd : |ω₀ - 0| ≤ R_n := by
        rw [sub_zero]
        exact hinit.le.trans ((le_abs_self u₀).trans h0_bd)
      dsimp [fExt]
      rw [abClamp_eq_of_abs_sub_le hω0_bd, hf0]
    have hfExt_lip : ∀ τ₁ ∈ Icc 0 T_n, ∀ τ₂ ∈ Icc 0 T_n, ∀ x y : ℝ,
        |fExt τ₁ x - fExt τ₂ y| ≤ max L₁ 0 * |τ₁ - τ₂| + max L₂ 0 * |x - y| :=
      fun τ₁ h₁ τ₂ h₂ x y ↦ abClamp_lipschitz_ext le_rfl hRn_pos.le hlip h₁ h₂ x y
    obtain ⟨ω_n, hω_n_ext, -, -, -⟩ := exists_unique_isABVolterraSolutionOn_of_lipschitz
      hTn_pos.le hα0 hα1 hB (max_lt hL₂ (div_pos hB h1α)) hfExt_lip hfExt0
    have hfg_ext : ∀ τ ∈ Icc 0 T_n, ∀ x : ℝ, |x| ≤ η τ → |fExt τ x| ≤ g τ |x| := by
      intro τ hτ x hx
      have hx_bd : |x - 0| ≤ R_n := by
        rw [sub_zero]
        exact hx.trans ((le_abs_self _).trans (hRn_bd τ hτ))
      dsimp [fExt]
      rw [abClamp_eq_of_abs_sub_le hx_bd]
      exact hfg τ hτ.1 x
    have hω_n_lt := hω_n_ext.abs_lt_of_comparison_lt_zero hα0 hα1 hB (hη T_n hTn_pos)
      hfg_ext hinit
    obtain ⟨hH1, hderiv, h0⟩ := isABCFDESolutionOn_iff.mp hω_n_ext
    refine ⟨ω_n, isABCFDESolutionOn_iff.mpr ⟨hH1, fun τ hτ ↦ ?_, h0⟩, hω_n_lt⟩
    have hbd : |ω_n τ - 0| ≤ R_n := by
      rw [sub_zero]
      exact (hω_n_lt τ hτ).le.trans ((le_abs_self _).trans (hRn_bd τ hτ))
    have hd := hderiv τ hτ
    dsimp [fExt] at hd
    rwa [abClamp_eq_of_abs_sub_le hbd] at hd
  let ω_sol : ℕ → ℝ → ℝ := fun n ↦ Classical.choose (hex n)
  have hω_sol : ∀ n : ℕ, IsABCFDESolutionOn B α ((n : ℝ) + 1) f ω₀ (ω_sol n) :=
    fun n ↦ (Classical.choose_spec (hex n)).1
  have hω_lt : ∀ n : ℕ, ∀ τ ∈ Icc 0 ((n : ℝ) + 1), |ω_sol n τ| < η τ :=
    fun n ↦ (Classical.choose_spec (hex n)).2
  have hcoh : ∀ {m n : ℕ}, m ≤ n → EqOn (ω_sol m) (ω_sol n) (Icc 0 ((m : ℝ) + 1)) := by
    intro m n hmn
    have hm_pos : 0 < (m : ℝ) + 1 := by positivity
    have hm_le : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hmn
    exact eqOn_of_comparison_of_locallyLipschitz hm_pos hα0 hα1 hB hfg hη hinit hf_lip
      (hω_sol m) ((hω_sol n).mono hm_pos.le hm_le)
  let ω : ℝ → ℝ := fun τ ↦ ω_sol (Nat.floor (max τ 0)) τ
  have hω_eqOn : ∀ T > 0, EqOn (ω_sol (Nat.floor T)) ω (Icc 0 T) := by
    intro T _ τ hτ
    have hfl_le : Nat.floor (max τ 0) ≤ Nat.floor T := by
      rw [max_eq_left hτ.1]
      exact Nat.floor_mono hτ.2
    have hτ_mem : τ ∈ Icc 0 ((Nat.floor (max τ 0) : ℝ) + 1) := by
      rw [max_eq_left hτ.1]
      exact ⟨hτ.1, (Nat.lt_floor_add_one τ).le⟩
    exact (hcoh hfl_le hτ_mem).symm
  have hω_glob : IsGlobalABCFDESolution B α f ω₀ ω := by
    intro T hT
    have hT_le : T ≤ (Nat.floor T : ℝ) + 1 := (Nat.lt_floor_add_one T).le
    exact ((hω_sol (Nat.floor T)).mono hT.le hT_le).congr hT.le (hω_eqOn T hT)
  refine ⟨ω, hω_glob, fun τ hτ ↦ ?_, fun T hT v hv ↦ ?_⟩
  · have hτ_mem : τ ∈ Icc 0 ((Nat.floor (max τ 0) : ℝ) + 1) := by
      rw [max_eq_left hτ]
      exact ⟨hτ, (Nat.lt_floor_add_one τ).le⟩
    exact hω_lt (Nat.floor (max τ 0)) τ hτ_mem
  · exact eqOn_of_comparison_of_locallyLipschitz hT hα0 hα1 hB hfg hη hinit hf_lip
      hv (hω_glob T hT)

end RepairedGlobalExistence

/-! ### Part 3: Concrete Non-Constant Witness for Repaired Theorem 6.2 -/

section Witness

/-- Concrete non-constant witness for `exists_global_abCFDESolution_of_comparison`: taking
$B \equiv 1$, $\alpha = 1 / 2$, $\omega_0 = 0$, $u_0 = 1$,
$f(\tau, x) = \frac{\tau \cos x}{4(1 + \tau^2)}$, and $g(\tau, u) = \max(\tau, 0) / 4$, the
explicit comparison trajectory
$\eta(\tau) = 1 + ({}^{\mathrm{AB}}_0 I_\tau^{1 / 2} (\sigma \mapsto \max(\sigma, 0) / 4))(\tau)$
solves the comparison problem on $[0, \infty)$, $|f(\tau, x)| \le g(\tau, |x|)$ on
$[0, \infty) \times \mathbb{R}$, $f$ satisfies the sub-critical cylinder Lipschitz condition on
every `abCylinder T 0 b` with $L_1 = 1 / 4$ and $L_2 = 1 / 8 < 2$, and the unique global solution
$\omega$ satisfies $|\omega(\tau)| < \eta(\tau)$ for all $\tau \ge 0$ and $\omega(1) \ne 0$. -/
theorem exists_global_abCFDESolution_of_comparison_witness :
    let B : ℝ → ℝ := fun _ ↦ 1
    let α : ℝ := 1 / 2
    let ω₀ : ℝ := 0
    let u₀ : ℝ := 1
    let f : ℝ → ℝ → ℝ := fun τ x ↦ (τ * Real.cos x) / (4 * (1 + τ ^ 2))
    let g : ℝ → ℝ → ℝ := fun τ _ ↦ max τ 0 / 4
    let η : ℝ → ℝ :=
      fun τ ↦ 1 + atanganaBaleanuIntegral 1 (1 / 2) 0 (fun σ ↦ max σ 0 / 4) τ
    IsABNormalization B ∧
      f 0 ω₀ = 0 ∧
      |ω₀| < u₀ ∧
      (∀ τ ≥ 0, ∀ x : ℝ, |f τ x| ≤ g τ |x|) ∧
      (∀ T > 0, ∀ b > 0, ∃ L₁ L₂ : ℝ, L₂ < B α / (1 - α) ∧
        ∀ p ∈ abCylinder T 0 b, ∀ q ∈ abCylinder T 0 b,
          |f p.1 p.2 - f q.1 q.2| ≤ L₁ * |p.1 - q.1| + L₂ * |p.2 - q.2|) ∧
      IsGlobalABCFDESolution B α g u₀ η ∧
      ∃ ω : ℝ → ℝ,
        IsGlobalABCFDESolution B α f ω₀ ω ∧
          (∀ τ ≥ 0, |ω τ| < η τ) ∧
          (∀ T > 0, ∀ v : ℝ → ℝ, IsABCFDESolutionOn B α T f ω₀ v → EqOn v ω (Icc 0 T)) ∧
          ω 1 ≠ 0 := by
  dsimp only
  let B : ℝ → ℝ := fun _ ↦ 1
  let α : ℝ := 1 / 2
  let ω₀ : ℝ := 0
  let u₀ : ℝ := 1
  let f : ℝ → ℝ → ℝ := fun τ x ↦ (τ * Real.cos x) / (4 * (1 + τ ^ 2))
  let g : ℝ → ℝ → ℝ := fun τ _ ↦ max τ 0 / 4
  let k : ℝ → ℝ := fun σ ↦ max σ 0 / 4
  let η : ℝ → ℝ := fun τ ↦ 1 + atanganaBaleanuIntegral 1 (1 / 2) 0 k τ
  have hf0 : f 0 ω₀ = 0 := by dsimp [f, ω₀]; ring
  have hinit : |ω₀| < u₀ := by dsimp [ω₀, u₀]; norm_num
  have hfg : ∀ τ ≥ 0, ∀ x : ℝ, |f τ x| ≤ g τ |x| := fun τ hτ x ↦ by
    dsimp [f, g]
    have hden : (4 : ℝ) ≤ 4 * (1 + τ ^ 2) := by nlinarith [sq_nonneg τ]
    rw [abs_div, abs_mul, abs_of_nonneg hτ, abs_of_pos (by positivity : 0 < 4 * (1 + τ ^ 2)),
      max_eq_left hτ]
    calc τ * |Real.cos x| / (4 * (1 + τ ^ 2))
        ≤ τ * 1 / (4 * (1 + τ ^ 2)) := by gcongr; exact Real.abs_cos_le_one x
      _ = τ / (4 * (1 + τ ^ 2)) := by ring
      _ ≤ τ / 4 := div_le_div_of_nonneg_left hτ (by norm_num) hden
  have hf_lip : ∀ T > 0, ∀ b > 0, ∃ L₁ L₂ : ℝ, L₂ < B α / (1 - α) ∧
      ∀ p ∈ abCylinder T 0 b, ∀ q ∈ abCylinder T 0 b,
        |f p.1 p.2 - f q.1 q.2| ≤ L₁ * |p.1 - q.1| + L₂ * |p.2 - q.2| := by
    intro _ _ _ _
    refine ⟨1 / 4, 1 / 8, by dsimp [B, α]; norm_num, fun p _ q _ ↦ ?_⟩
    let φ : ℝ → ℝ := fun τ ↦ τ / (4 * (1 + τ ^ 2))
    have hφ_bd : ∀ τ : ℝ, |φ τ| ≤ 1 / 8 := fun τ ↦ by
      dsimp [φ]
      rw [abs_div, abs_of_pos (by positivity : 0 < 4 * (1 + τ ^ 2)), div_le_div_iff₀
        (by positivity : 0 < 4 * (1 + τ ^ 2)) (by norm_num : (0 : ℝ) < 8)]
      nlinarith [sq_nonneg (|τ| - 1), sq_abs τ]
    have hφ_lip : ∀ τ₁ τ₂ : ℝ, |φ τ₁ - φ τ₂| ≤ (1 / 4) * |τ₁ - τ₂| := fun τ₁ τ₂ ↦ by
      have h1 : 0 < 1 + τ₁ ^ 2 := by positivity
      have h2 : 0 < 1 + τ₂ ^ 2 := by positivity
      have hnum : |1 - τ₁ * τ₂| ≤ (1 + τ₁ ^ 2) * (1 + τ₂ ^ 2) := by
        have hsq : |τ₁ * τ₂| ≤ (τ₁ ^ 2 + τ₂ ^ 2) / 2 := by
          rw [abs_mul]
          nlinarith [sq_nonneg (|τ₁| - |τ₂|), sq_abs τ₁, sq_abs τ₂]
        have htri : |1 - τ₁ * τ₂| ≤ 1 + |τ₁ * τ₂| := by
          simpa only [sub_eq_add_neg, abs_one, abs_neg] using abs_add_le (1 : ℝ) (-(τ₁ * τ₂))
        nlinarith [sq_nonneg τ₁, sq_nonneg τ₂]
      dsimp [φ]
      rw [show τ₁ / (4 * (1 + τ₁ ^ 2)) - τ₂ / (4 * (1 + τ₂ ^ 2)) =
          ((τ₁ - τ₂) * (1 - τ₁ * τ₂)) / (4 * (1 + τ₁ ^ 2) * (1 + τ₂ ^ 2)) by
        field_simp [h1.ne', h2.ne']; ring]
      rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 4 * (1 + τ₁ ^ 2) * (1 + τ₂ ^ 2)),
        div_le_iff₀ (by positivity : 0 < 4 * (1 + τ₁ ^ 2) * (1 + τ₂ ^ 2))]
      calc |τ₁ - τ₂| * |1 - τ₁ * τ₂|
          ≤ |τ₁ - τ₂| * ((1 + τ₁ ^ 2) * (1 + τ₂ ^ 2)) :=
            mul_le_mul_of_nonneg_left hnum (abs_nonneg _)
        _ = 1 / 4 * |τ₁ - τ₂| * (4 * (1 + τ₁ ^ 2) * (1 + τ₂ ^ 2)) := by ring
    dsimp [f]
    rw [show p.1 * Real.cos p.2 / (4 * (1 + p.1 ^ 2)) -
          q.1 * Real.cos q.2 / (4 * (1 + q.1 ^ 2)) =
        (φ p.1 - φ q.1) * Real.cos p.2 + φ q.1 * (Real.cos p.2 - Real.cos q.2) by
      dsimp [φ]; ring]
    have hb1 : |(φ p.1 - φ q.1) * Real.cos p.2| ≤ (1 / 4) * |p.1 - q.1| := by
      rw [abs_mul]
      calc |φ p.1 - φ q.1| * |Real.cos p.2|
          ≤ (1 / 4 * |p.1 - q.1|) * 1 :=
            mul_le_mul (hφ_lip p.1 q.1) (Real.abs_cos_le_one p.2) (abs_nonneg _) (by norm_num)
        _ = 1 / 4 * |p.1 - q.1| := mul_one _
    have hb2 : |φ q.1 * (Real.cos p.2 - Real.cos q.2)| ≤ (1 / 8) * |p.2 - q.2| := by
      rw [abs_mul]
      exact mul_le_mul (hφ_bd q.1) (Real.abs_cos_sub_cos_le p.2 q.2) (abs_nonneg _) (by norm_num)
    exact (abs_add_le _ _).trans (add_le_add hb1 hb2)
  have hη_glob : IsGlobalABCFDESolution B α g u₀ η := by
    intro T hT
    have hk0 : k 0 = 0 := by dsimp [k]; simp
    have hk_lip : LipschitzOnWith (1 / 4 : ℝ≥0) k (Icc 0 T) := by
      refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
      dsimp [k]
      rw [← sub_div, abs_div, show |(4 : ℝ)| = 4 by norm_num]
      have hmax : |max x 0 - max y 0| ≤ |x - y| := by
        rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
        · simp [max_eq_right hx, max_eq_right hy]
        · rw [max_eq_right hx, max_eq_left hy, abs_of_nonpos (by linarith),
            abs_of_nonpos (by linarith)]
          linarith
        · rw [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx,
            abs_of_nonneg (by linarith)]
          linarith
        · simp [max_eq_left hx, max_eq_left hy]
      linarith
    have hk_u : LipschitzOnWith (1 / 4 : ℝ≥0) k (uIcc 0 T) := by rwa [uIcc_of_le hT.le]
    have hk_ac : AbsolutelyContinuousOnInterval k 0 T := hk_u.absolutelyContinuousOnInterval
    have hAB_lip := lipschitzOnWith_atanganaBaleanuIntegral (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num) zero_lt_one hT.le hk_lip hk0
    have hη_sob : MemSobolevH1Icc 0 T η :=
      (memSobolevH1Icc_const 0 T 1).add (memSobolevH1Icc_of_lipschitzOnWith hAB_lip hT.le)
    refine isABCFDESolutionOn_iff.mpr ⟨hη_sob, fun τ hτ ↦ ?_, ?_⟩
    · dsimp [B, α, η, g]
      exact atanganaBaleanuCaputoDeriv_atanganaBaleanuIntegral (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num) one_ne_zero hT.le hk_ac hk0 1 hτ
    · dsimp [η, u₀]
      rw [atanganaBaleanuIntegral_same, hk0, smul_zero, add_zero]
  obtain ⟨ω, hω_glob, hω_lt, hω_uniq⟩ := exists_global_abCFDESolution_of_comparison
    (by norm_num) (by norm_num) zero_lt_one hf0 hfg hη_glob hinit hf_lip
  have hη_lt_pi : ∀ τ ∈ Icc (0 : ℝ) 1, η τ < Real.pi / 2 := fun τ hτ ↦ by
    have hG1 : Real.Gamma (1 / 2 + 1) = (1 / 2) * Real.sqrt Real.pi := by
      rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    have hG1_gt : (1 / 2 : ℝ) < Real.Gamma (1 / 2 + 1) := by
      rw [hG1]
      have hsqrt : 1 < Real.sqrt Real.pi := Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_three])
      linarith
    have hrl_le :
        |riemannLiouvilleIntegral (1 / 2) 0 k τ| ≤
          (1 / 4) * τ ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2 + 1) := by
      simpa only [Real.norm_eq_abs, sub_zero] using
        norm_riemannLiouvilleIntegral_le (f := k) (α := 1 / 2) (a := 0) (x := τ) (M := 1 / 4)
          (by norm_num) hτ.1 fun σ hσ ↦ by
            have hσ1 : σ ≤ 1 := hσ.2.le.trans hτ.2
            change |max σ 0 / 4| ≤ 1 / 4
            rw [max_eq_left hσ.1.le, abs_of_nonneg (by linarith [hσ.1])]
            linarith
    have hτ_pow : τ ^ (1 / 2 : ℝ) ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow hτ.1 hτ.2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hrl_half : riemannLiouvilleIntegral (1 / 2) 0 k τ < 1 / 2 := by
      have h1 : (1 / 4) * τ ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2 + 1) ≤
          (1 / 4 : ℝ) / Real.Gamma (1 / 2 + 1) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      have h2 : (1 / 4 : ℝ) / Real.Gamma (1 / 2 + 1) < (1 / 4 : ℝ) / (1 / 2) :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) hG1_gt
      linarith [(le_abs_self _).trans hrl_le]
    have hk_le : k τ ≤ 1 / 4 := by
      dsimp [k]; rw [max_eq_left hτ.1]; linarith [hτ.2]
    dsimp [η]
    rw [atanganaBaleanuIntegral_def]
    simp only [smul_eq_mul]
    linarith [Real.pi_gt_three]
  have hcos_pos : ∀ σ ∈ Icc (0 : ℝ) 1, 0 < Real.cos (ω σ) := fun σ hσ ↦ by
    have hbd : |ω σ| < Real.pi / 2 := (hω_lt σ hσ.1).trans (hη_lt_pi σ hσ)
    exact Real.cos_pos_of_mem_Ioo (abs_lt.mp hbd)
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hf_nn : ∀ σ ∈ Icc (0 : ℝ) 1, 0 ≤ f σ (ω σ) := fun σ hσ ↦ by
    dsimp [f]
    exact div_nonneg (mul_nonneg hσ.1 (hcos_pos σ hσ).le) (by positivity)
  have hf1_pos : 0 < f 1 (ω 1) := by
    dsimp [f]
    exact div_pos (mul_pos zero_lt_one (hcos_pos 1 h1_mem)) (by positivity)
  have hω1_pos : 0 < ω 1 := by
    obtain ⟨hvolt, -⟩ := (hω_glob 1 zero_lt_one).isABVolterraSolutionOn
      zero_le_one (by norm_num) (by norm_num) zero_lt_one
    have h1 := (isABVolterraSolutionOn_iff.mp hvolt).2 1 h1_mem
    dsimp [B, α, ω₀] at h1
    rw [atanganaBaleanuIntegral_def] at h1
    simp only [smul_eq_mul] at h1
    have hrl_nn : 0 ≤ riemannLiouvilleIntegral (1 / 2) 0 (fun σ ↦ f σ (ω σ)) 1 :=
      riemannLiouvilleIntegral_nonneg (by norm_num) fun σ hσ ↦ hf_nn σ (Ioo_subset_Icc_self hσ)
    linarith
  exact ⟨isABNormalization_const_one, hf0, hinit, hfg, hf_lip, hη_glob,
    ω, hω_glob, hω_lt, hω_uniq, hω1_pos.ne'⟩

end Witness

end Papers.arxiv_2007_09132
