module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Rocha, "Lp-improving properties of
   certain singular measures on the Heisenberg group", arXiv:2001.06936v2,
   https://arxiv.org/abs/2001.06936v2. Original paper copyright (c) 2020 Pablo Rocha, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2001_06936.RightConvolution

import Papers.arxiv_2001_06936.TypeSetNecessary

/-!
# Closed Triangle and Trapezoid Regions for the Type Set $E_{\nu_\gamma}$

This module formalizes the optimal vertices, the closed type triangle ($\gamma = 0$), the closed
fractional type trapezoid ($0 < \gamma < 2n$), their half-plane characterizations by Eqs. (4)–(5),
and the upper-bound inclusions $E_{\nu_0} \subseteq \mathrm{typeTriangle}\,n$ and
$E_{\nu_\gamma} \subseteq \mathrm{typeTrapezoid}\,n\,\gamma$ from Section 1 of Pablo Rocha,
*"$L^p$-improving properties of certain singular measures on the Heisenberg group"*
(`arXiv:2001.06936v2`).

## Main declarations

- `Papers.arxiv_2001_06936.bestVertex`, `Papers.arxiv_2001_06936.typeTriangle`,
  `Papers.arxiv_2001_06936.mem_typeTriangle_iff`.
- `Papers.arxiv_2001_06936.vertexD`, `Papers.arxiv_2001_06936.vertexDPrime`,
  `Papers.arxiv_2001_06936.typeTrapezoid`,
  `Papers.arxiv_2001_06936.mem_typeTrapezoid_iff`.
- `Papers.arxiv_2001_06936.typeSet_nuZero_subset_typeTriangle`,
  `Papers.arxiv_2001_06936.typeSet_nuGamma_subset_typeTrapezoid`.

## Source correspondence

- `main.tex` (`arXiv:2001.06936v2`):
  - Section 1 (`\label{restriccion 1}`, `\label{restriccion 2}`, `L131–L155`):
    closed triangle and trapezoid regions and necessary upper-bound inclusions.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2001_06936

/-! ### Closed Triangle and Trapezoid Regions -/

section Regions

/-- Optimal off-diagonal vertex $\left(\frac{2n+1}{2n+2}, \frac{1}{2n+2}\right)$ of $E_{\nu_0}$. -/
noncomputable def bestVertex (n : ℕ) : ℝ × ℝ :=
  ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2), 1 / (2 * (n : ℝ) + 2))

/-- Definitional unfolding of `bestVertex`. -/
theorem bestVertex_def (n : ℕ) :
    bestVertex n = ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2), 1 / (2 * (n : ℝ) + 2)) := by rfl

@[simp]
theorem bestVertex_fst (n : ℕ) :
    (bestVertex n).1 = (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2) := by rfl

@[simp]
theorem bestVertex_snd (n : ℕ) : (bestVertex n).2 = 1 / (2 * (n : ℝ) + 2) := by rfl

/-- Closed triangle in $[0, 1]^2$ with vertices $(0, 0)$, $(1, 1)$, and `bestVertex n`. -/
noncomputable def typeTriangle (n : ℕ) : Set (ℝ × ℝ) :=
  convexHull ℝ {(0, 0), (1, 1), bestVertex n}

/-- Definitional unfolding of `typeTriangle`. -/
theorem typeTriangle_def (n : ℕ) :
    typeTriangle n = convexHull ℝ {(0, 0), (1, 1), bestVertex n} := by rfl

private lemma mem_convex_three {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E}
    (hC : Convex ℝ C) {v₀ v₁ v₂ : E} (hv₀ : v₀ ∈ C) (hv₁ : v₁ ∈ C) (hv₂ : v₂ ∈ C)
    {w₀ w₁ w₂ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hsum : w₀ + w₁ + w₂ = 1) :
    w₀ • v₀ + w₁ • v₁ + w₂ • v₂ ∈ C := by
  rcases eq_or_lt_of_le (add_nonneg hw₁ hw₂) with h12_zero | h12_pos
  · have hw₁0 : w₁ = 0 := by linarith
    have hw₂0 : w₂ = 0 := by linarith
    have hw₀1 : w₀ = 1 := by linarith
    simpa [hw₀1, hw₁0, hw₂0] using hv₀
  · have hq : (w₁ / (w₁ + w₂)) • v₁ + (w₂ / (w₁ + w₂)) • v₂ ∈ C :=
      hC hv₁ hv₂ (div_nonneg hw₁ h12_pos.le) (div_nonneg hw₂ h12_pos.le)
        (by rw [← add_div, div_self h12_pos.ne'])
    have hp := hC hv₀ hq hw₀ h12_pos.le (by linarith)
    have heq : w₀ • v₀ + (w₁ + w₂) • ((w₁ / (w₁ + w₂)) • v₁ + (w₂ / (w₁ + w₂)) • v₂) =
        w₀ • v₀ + w₁ • v₁ + w₂ • v₂ := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12_pos.ne',
        mul_div_cancel₀ _ h12_pos.ne', add_assoc]
    rwa [heq] at hp

/-- Half-plane characterization of `typeTriangle n` for $1 \le n$ by the three inequalities of
Eq. (4) (`\label{restriccion 1}`). -/
theorem mem_typeTriangle_iff {n : ℕ} (hn : 1 ≤ n) {z : ℝ × ℝ} :
    z ∈ typeTriangle n ↔
      z.2 ≤ z.1 ∧ (2 * (n : ℝ) + 1) * z.1 - 2 * (n : ℝ) ≤ z.2 ∧
        z.1 / (2 * (n : ℝ) + 1) ≤ z.2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2n1 : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have h2n2 : (0 : ℝ) < 2 * (n : ℝ) + 2 := by positivity
  let H : Set (ℝ × ℝ) := {w | w.2 ≤ w.1 ∧ (2 * (n : ℝ) + 1) * w.1 - 2 * (n : ℝ) ≤ w.2 ∧
    w.1 / (2 * (n : ℝ) + 1) ≤ w.2}
  have hH_conv : Convex ℝ H := by
    intro u hu v hv a b ha hb hab
    rcases hu with ⟨hu₁, hu₂, hu₃⟩
    rcases hv with ⟨hv₁, hv₂, hv₃⟩
    rw [div_le_iff₀ h2n1] at hu₃ hv₃
    refine ⟨?_, ?_, ?_⟩
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      nlinarith
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have h2n : 2 * (n : ℝ) = (a + b) * (2 * (n : ℝ)) := by rw [hab, one_mul]
      nlinarith
    · rw [div_le_iff₀ h2n1]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      nlinarith
  constructor
  · intro hz
    refine convexHull_min (fun w hw ↦ ?_) hH_conv hz
    rcases hw with rfl | rfl | rfl
    · exact ⟨le_rfl, by linarith, by simp⟩
    · refine ⟨le_rfl, by linarith, ?_⟩
      rw [div_le_iff₀ h2n1]; linarith
    · refine ⟨by simp only [bestVertex]; rw [div_le_div_iff_of_pos_right h2n2]; linarith, ?_, ?_⟩
      · simp only [bestVertex]
        rw [le_div_iff₀ h2n2]
        have : ((2 * (n : ℝ) + 1) * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) - 2 * (n : ℝ)) *
            (2 * (n : ℝ) + 2) = 1 := by field_simp [h2n2.ne']; ring
        linarith
      · simp only [bestVertex]
        rw [div_le_iff₀ h2n1]
        have : (1 / (2 * (n : ℝ) + 2)) * (2 * (n : ℝ) + 1) =
            (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2) := by ring
        linarith
  · rintro ⟨h₁, h₂, h₃⟩
    rw [div_le_iff₀ h2n1] at h₃
    let w₀ : ℝ := (2 * (n : ℝ) + z.2 - (2 * (n : ℝ) + 1) * z.1) / (2 * (n : ℝ))
    let w₁ : ℝ := ((2 * (n : ℝ) + 1) * z.2 - z.1) / (2 * (n : ℝ))
    let w₂ : ℝ := (2 * (n : ℝ) + 2) * (z.1 - z.2) / (2 * (n : ℝ))
    have hw₀ : 0 ≤ w₀ := div_nonneg (by linarith) (by positivity)
    have hw₁ : 0 ≤ w₁ := div_nonneg (by linarith) (by positivity)
    have hw₂ : 0 ≤ w₂ := div_nonneg (mul_nonneg h2n2.le (sub_nonneg.mpr h₁)) (by positivity)
    have hsum : w₀ + w₁ + w₂ = 1 := by dsimp [w₀, w₁, w₂]; field_simp [hn_pos.ne']; ring
    have hcomb : w₀ • ((0, 0) : ℝ × ℝ) + w₁ • ((1, 1) : ℝ × ℝ) + w₂ • bestVertex n = z := by
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, bestVertex_fst, w₀, w₁, w₂]
        field_simp [hn_pos.ne', h2n2.ne']; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, bestVertex_snd, w₀, w₁, w₂]
        field_simp [hn_pos.ne', h2n2.ne']; ring
    rw [← hcomb, typeTriangle_def]
    exact mem_convex_three (convex_convexHull ℝ _)
      (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) hw₀ hw₁ hw₂ hsum

/-- Vertex
$D = \left(\frac{4n^2 + 2n + \gamma}{2n(2n+2)}, \frac{2n + (2n+1)\gamma}{2n(2n+2)}\right)$
of the fractional type trapezoid. -/
noncomputable def vertexD (n : ℕ) (γ : ℝ) : ℝ × ℝ :=
  ((4 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + γ) / (2 * (n : ℝ) * (2 * (n : ℝ) + 2)),
    (2 * (n : ℝ) + (2 * (n : ℝ) + 1) * γ) / (2 * (n : ℝ) * (2 * (n : ℝ) + 2)))

/-- Definitional unfolding of `vertexD`. -/
theorem vertexD_def (n : ℕ) (γ : ℝ) :
    vertexD n γ =
      ((4 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + γ) / (2 * (n : ℝ) * (2 * (n : ℝ) + 2)),
        (2 * (n : ℝ) + (2 * (n : ℝ) + 1) * γ) / (2 * (n : ℝ) * (2 * (n : ℝ) + 2))) := by rfl

@[simp]
theorem vertexD_fst (n : ℕ) (γ : ℝ) :
    (vertexD n γ).1 =
      (4 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + γ) / (2 * (n : ℝ) * (2 * (n : ℝ) + 2)) := by rfl

@[simp]
theorem vertexD_snd (n : ℕ) (γ : ℝ) :
    (vertexD n γ).2 =
      (2 * (n : ℝ) + (2 * (n : ℝ) + 1) * γ) / (2 * (n : ℝ) * (2 * (n : ℝ) + 2)) := by rfl

/-- Dual vertex $D' = (1 - 1/q_D, 1 - 1/p_D)$ symmetric to $D$ across $1/q = 1 - 1/p$. -/
noncomputable def vertexDPrime (n : ℕ) (γ : ℝ) : ℝ × ℝ :=
  (1 - (vertexD n γ).2, 1 - (vertexD n γ).1)

/-- Definitional unfolding of `vertexDPrime`. -/
theorem vertexDPrime_def (n : ℕ) (γ : ℝ) :
    vertexDPrime n γ = (1 - (vertexD n γ).2, 1 - (vertexD n γ).1) := by rfl

@[simp]
theorem vertexDPrime_fst (n : ℕ) (γ : ℝ) : (vertexDPrime n γ).1 = 1 - (vertexD n γ).2 := by rfl

@[simp]
theorem vertexDPrime_snd (n : ℕ) (γ : ℝ) : (vertexDPrime n γ).2 = 1 - (vertexD n γ).1 := by rfl

/-- Closed trapezoid in $[0, 1]^2$ with vertices $(0, 0)$, $(1, 1)$, $D$, and $D'$. -/
noncomputable def typeTrapezoid (n : ℕ) (γ : ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ {(0, 0), (1, 1), vertexD n γ, vertexDPrime n γ}

/-- Definitional unfolding of `typeTrapezoid`. -/
theorem typeTrapezoid_def (n : ℕ) (γ : ℝ) :
    typeTrapezoid n γ = convexHull ℝ {(0, 0), (1, 1), vertexD n γ, vertexDPrime n γ} := by rfl

/-- Half-plane characterization of `typeTrapezoid n γ` for $1 \le n$ and $0 < \gamma < 2n$ by the
four inequalities of Eqs. (4) and (5) (`\label{restriccion 1}`, `\label{restriccion 2}`). -/
theorem mem_typeTrapezoid_iff {n : ℕ} (hn : 1 ≤ n) {γ : ℝ} (hγ₀ : 0 < γ) (hγ : γ < 2 * n)
    {z : ℝ × ℝ} :
    z ∈ typeTrapezoid n γ ↔
      z.2 ≤ z.1 ∧ (2 * (n : ℝ) + 1) * z.1 - 2 * (n : ℝ) ≤ z.2 ∧
        z.1 / (2 * (n : ℝ) + 1) ≤ z.2 ∧
          z.1 - (2 * (n : ℝ) - γ) / (2 * (n : ℝ) + 2) ≤ z.2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2n1 : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have h2n2 : (0 : ℝ) < 2 * (n : ℝ) + 2 := by positivity
  have hsub_pos : 0 < 2 * (n : ℝ) - γ := sub_pos.mpr hγ
  have hD_L1 : (2 * (n : ℝ) + 1) * (vertexD n γ).2 - (vertexD n γ).1 = γ := by
    simp only [vertexD_fst, vertexD_snd]; field_simp [hn_pos.ne', h2n2.ne']; ring
  have hD_L2 : 2 * (n : ℝ) + (vertexD n γ).2 - (2 * (n : ℝ) + 1) * (vertexD n γ).1 = 0 := by
    simp only [vertexD_fst, vertexD_snd]; field_simp [hn_pos.ne', h2n2.ne']; ring
  have hD_diff : (vertexD n γ).1 - (vertexD n γ).2 = (2 * (n : ℝ) - γ) / (2 * (n : ℝ) + 2) := by
    simp only [vertexD_fst, vertexD_snd]; field_simp [hn_pos.ne', h2n2.ne']; ring
  have hD'_L1 : (2 * (n : ℝ) + 1) * (vertexDPrime n γ).2 - (vertexDPrime n γ).1 = 0 := by
    simp only [vertexDPrime_fst, vertexDPrime_snd]; linarith [hD_L2]
  have hD'_L2 : 2 * (n : ℝ) + (vertexDPrime n γ).2 - (2 * (n : ℝ) + 1) * (vertexDPrime n γ).1 =
      γ := by
    simp only [vertexDPrime_fst, vertexDPrime_snd]; linarith [hD_L1]
  have hD'_diff : (vertexDPrime n γ).1 - (vertexDPrime n γ).2 =
      (2 * (n : ℝ) - γ) / (2 * (n : ℝ) + 2) := by
    simp only [vertexDPrime_fst, vertexDPrime_snd]; linarith [hD_diff]
  let H : Set (ℝ × ℝ) := {w | w.2 ≤ w.1 ∧ (2 * (n : ℝ) + 1) * w.1 - 2 * (n : ℝ) ≤ w.2 ∧
    w.1 / (2 * (n : ℝ) + 1) ≤ w.2 ∧ w.1 - (2 * (n : ℝ) - γ) / (2 * (n : ℝ) + 2) ≤ w.2}
  have hH_conv : Convex ℝ H := by
    intro u hu v hv a b ha hb hab
    rcases hu with ⟨hu₁, hu₂, hu₃, hu₄⟩
    rcases hv with ⟨hv₁, hv₂, hv₃, hv₄⟩
    rw [div_le_iff₀ h2n1] at hu₃ hv₃
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      nlinarith
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have h2n : 2 * (n : ℝ) = (a + b) * (2 * (n : ℝ)) := by rw [hab, one_mul]
      nlinarith
    · rw [div_le_iff₀ h2n1]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      nlinarith
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have hc : (2 * (n : ℝ) - γ) / (2 * (n : ℝ) + 2) =
          (a + b) * ((2 * (n : ℝ) - γ) / (2 * (n : ℝ) + 2)) := by rw [hab, one_mul]
      nlinarith
  constructor
  · intro hz
    refine convexHull_min (fun w hw ↦ ?_) hH_conv hz
    have hfrac_pos : 0 ≤ (2 * (n : ℝ) - γ) / (2 * (n : ℝ) + 2) := div_nonneg hsub_pos.le h2n2.le
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨le_rfl, by linarith, by simp, by linarith⟩
    · refine ⟨le_rfl, by linarith, ?_, by linarith⟩
      rw [div_le_iff₀ h2n1]; linarith
    · refine ⟨by linarith [hD_diff], by linarith [hD_L2], ?_, by linarith [hD_diff]⟩
      rw [div_le_iff₀ h2n1]; linarith [hD_L1, hγ₀]
    · refine ⟨by linarith [hD'_diff], by linarith [hD'_L2, hγ₀], ?_, by linarith [hD'_diff]⟩
      rw [div_le_iff₀ h2n1]; linarith [hD'_L1]
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    rw [div_le_iff₀ h2n1] at h₃
    let s : ℝ := (2 * (n : ℝ) + 2) * (z.1 - z.2) / (2 * (n : ℝ) - γ)
    have hs₀ : 0 ≤ s := div_nonneg (mul_nonneg h2n2.le (sub_nonneg.mpr h₁)) hsub_pos.le
    have hs₁ : s ≤ 1 := by
      dsimp [s]
      rw [div_le_one hsub_pos]
      have h₄' : z.1 - z.2 ≤ (2 * (n : ℝ) - γ) / (2 * (n : ℝ) + 2) := by linarith
      rwa [le_div_iff₀' h2n2] at h₄'
    let L₁ : ℝ := (2 * (n : ℝ) + 1) * z.2 - z.1
    let L₂ : ℝ := 2 * (n : ℝ) + z.2 - (2 * (n : ℝ) + 1) * z.1
    have hL₁ : 0 ≤ L₁ := by dsimp [L₁]; linarith
    have hL₂ : 0 ≤ L₂ := by dsimp [L₂]; linarith
    have hL_sum : L₁ + L₂ = (1 - s) * (2 * (n : ℝ)) + s * γ := by
      dsimp [L₁, L₂, s]; field_simp [hsub_pos.ne']; ring
    have hL_pos : 0 < L₁ + L₂ := by
      rw [hL_sum]
      rcases eq_or_lt_of_le hs₀ with hs_zero | hs_pos
      · rw [← hs_zero]; linarith
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs₁) (by positivity))
          (mul_pos hs_pos hγ₀)
    let t : ℝ := L₁ / (L₁ + L₂)
    have ht₀ : 0 ≤ t := div_nonneg hL₁ hL_pos.le
    have ht₁ : t ≤ 1 := (div_le_one hL_pos).mpr (by linarith)
    have hconv_T : Convex ℝ (typeTrapezoid n γ) := convex_convexHull ℝ _
    let P₀ : ℝ × ℝ := (1 - t) • ((0, 0) : ℝ × ℝ) + t • ((1, 1) : ℝ × ℝ)
    let P₁ : ℝ × ℝ := (1 - t) • vertexDPrime n γ + t • vertexD n γ
    let Q : ℝ × ℝ := (1 - s) • P₀ + s • P₁
    have hP₀_mem : P₀ ∈ typeTrapezoid n γ :=
      hconv_T (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
        (sub_nonneg.mpr ht₁) ht₀ (sub_add_cancel 1 t)
    have hP₁_mem : P₁ ∈ typeTrapezoid n γ :=
      hconv_T (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp))
        (sub_nonneg.mpr ht₁) ht₀ (sub_add_cancel 1 t)
    have hQ_mem : Q ∈ typeTrapezoid n γ :=
      hconv_T hP₀_mem hP₁_mem (sub_nonneg.mpr hs₁) hs₀ (sub_add_cancel 1 s)
    have hQ_L1 : (2 * (n : ℝ) + 1) * Q.2 - Q.1 = L₁ := by
      have hP₀_1 : (2 * (n : ℝ) + 1) * P₀.2 - P₀.1 = 2 * (n : ℝ) * t := by
        simp only [P₀, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      have hP₁_1 : (2 * (n : ℝ) + 1) * P₁.2 - P₁.1 = γ * t := by
        simp only [P₁, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        linarith [congrArg ((1 - t) * ·) hD'_L1, congrArg (t * ·) hD_L1]
      have hQ_step : (2 * (n : ℝ) + 1) * Q.2 - Q.1 =
          (1 - s) * ((2 * (n : ℝ) + 1) * P₀.2 - P₀.1) +
            s * ((2 * (n : ℝ) + 1) * P₁.2 - P₁.1) := by
        simp only [Q, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [hQ_step, hP₀_1, hP₁_1]
      calc (1 - s) * (2 * (n : ℝ) * t) + s * (γ * t)
          = ((1 - s) * (2 * (n : ℝ)) + s * γ) * t := by ring
        _ = (L₁ + L₂) * (L₁ / (L₁ + L₂)) := by rw [← hL_sum]
        _ = L₁ := mul_div_cancel₀ _ hL_pos.ne'
    have hQ_L2 : 2 * (n : ℝ) + Q.2 - (2 * (n : ℝ) + 1) * Q.1 = L₂ := by
      have hP₀_2 : 2 * (n : ℝ) + P₀.2 - (2 * (n : ℝ) + 1) * P₀.1 = 2 * (n : ℝ) * (1 - t) := by
        simp only [P₀, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      have hP₁_2 : 2 * (n : ℝ) + P₁.2 - (2 * (n : ℝ) + 1) * P₁.1 = γ * (1 - t) := by
        simp only [P₁, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        have hsum_t : 2 * (n : ℝ) = ((1 - t) + t) * (2 * (n : ℝ)) := by ring
        linear_combination (1 - t) * hD'_L2 + t * hD_L2 + hsum_t
      have hQ_step : 2 * (n : ℝ) + Q.2 - (2 * (n : ℝ) + 1) * Q.1 =
          (1 - s) * (2 * (n : ℝ) + P₀.2 - (2 * (n : ℝ) + 1) * P₀.1) +
            s * (2 * (n : ℝ) + P₁.2 - (2 * (n : ℝ) + 1) * P₁.1) := by
        simp only [Q, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      have h1t : 1 - t = L₂ / (L₁ + L₂) := by
        dsimp [t]; rw [one_sub_div hL_pos.ne', add_sub_cancel_left]
      rw [hQ_step, hP₀_2, hP₁_2]
      calc (1 - s) * (2 * (n : ℝ) * (1 - t)) + s * (γ * (1 - t))
          = ((1 - s) * (2 * (n : ℝ)) + s * γ) * (1 - t) := by ring
        _ = (L₁ + L₂) * (L₂ / (L₁ + L₂)) := by rw [← hL_sum, h1t]
        _ = L₂ := mul_div_cancel₀ _ hL_pos.ne'
    have hdet_pos : (0 : ℝ) < (2 * (n : ℝ) + 1) ^ 2 - 1 := by nlinarith
    have hQ_eq : Q = z := by
      dsimp [L₁, L₂] at hQ_L1 hQ_L2
      have h1 : ((2 * (n : ℝ) + 1) ^ 2 - 1) * (Q.1 - z.1) = 0 := by
        linear_combination hQ_L1 - (2 * (n : ℝ) + 1) * hQ_L2
      have h2 : ((2 * (n : ℝ) + 1) ^ 2 - 1) * (Q.2 - z.2) = 0 := by
        linear_combination (2 * (n : ℝ) + 1) * hQ_L1 - hQ_L2
      ext
      · exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hdet_pos.ne')
      · exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hdet_pos.ne')
    rwa [← hQ_eq]

/-- Upper-bound inclusion $E_{\nu_0} \subseteq \mathrm{typeTriangle}\,n$ (`main.tex` L154–L155). -/
theorem typeSet_nuZero_subset_typeTriangle {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η) :
    typeSet n (nuGamma A η 0) ⊆ typeTriangle n := by
  intro z hz
  have h2n : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  rw [mem_typeTriangle_iff hn]
  exact ⟨typeSet_nuGamma_snd_le_fst hn A hη le_rfl h2n hz,
    typeSet_nuGamma_steep_lower hn A hη le_rfl h2n hz,
    typeSet_nuGamma_gentle_lower hn A hη le_rfl h2n hz⟩

/-- Upper-bound inclusion $E_{\nu_\gamma} \subseteq \mathrm{typeTrapezoid}\,n\,\gamma$ for
$0 < \gamma < 2n$ (`main.tex` L154). -/
theorem typeSet_nuGamma_subset_typeTrapezoid {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ : γ < 2 * n) :
    typeSet n (nuGamma A η γ) ⊆ typeTrapezoid n γ := by
  intro z hz
  rw [mem_typeTrapezoid_iff hn hγ₀ hγ]
  exact ⟨typeSet_nuGamma_snd_le_fst hn A hη hγ₀.le hγ hz,
    typeSet_nuGamma_steep_lower hn A hη hγ₀.le hγ hz,
    typeSet_nuGamma_gentle_lower hn A hη hγ₀.le hγ hz,
    typeSet_nuGamma_fractional_lower hn A hη hγ₀.le hγ hz⟩

end Regions

end Papers.arxiv_2001_06936
