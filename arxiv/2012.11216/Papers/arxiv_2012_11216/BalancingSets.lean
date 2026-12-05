module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Hofmann, Christopher Hofmann,
   Peter Mathé, and Robert Plato, "Nonlinear Tikhonov regularization in Hilbert scales with
   oversmoothing penalty: inspecting balancing principles", arXiv:2012.11216 (v1),
   https://arxiv.org/abs/2012.11216v1 (DOI: 10.1201/9781003050575-4). Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
   Section 5). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2012_11216.QuasiOptimality

/-!
# Lepskiĭ Balancing Sets, Inclusions, and Telescoping Error Bounds

This module formalizes the three Lepskiĭ-type balancing sets ($H_\delta$, $\widetilde{H}_\delta$,
$\widehat{H}_\delta$) and their selected parameters $\alpha_* = \max H$, set inclusions with the
oracle set $M_\delta$, and the telescoping preparation bounds from Section 3.2 and Section 3.3 of
`arXiv:2012.11216v1`.

## Main declarations

* `Papers.arxiv_2012_11216.balancingSetFirst`, `Papers.arxiv_2012_11216.balancingSetStd`,
  `Papers.arxiv_2012_11216.balancingSetThird`: the three balancing sets $H_\delta$,
  $\widetilde{H}_\delta$, $\widehat{H}_\delta$.
* `Papers.arxiv_2012_11216.balancingParamFirst`, `Papers.arxiv_2012_11216.balancingParamStd`,
  `Papers.arxiv_2012_11216.balancingParamThird`: selected parameters $\max H$.
* `Papers.arxiv_2012_11216.oracleSet_subset_balancingSetThird`,
  `Papers.arxiv_2012_11216.oracleSet_subset_balancingSetFirst`,
  `Papers.arxiv_2012_11216.oracleSet_subset_balancingSetStd`: oracle-set inclusions.
* `Papers.arxiv_2012_11216.balancingParamFirst_error_le`,
  `Papers.arxiv_2012_11216.balancingParamStd_error_le`,
  `Papers.arxiv_2012_11216.balancingParamThird_error_le`: step bounds at $\alpha \le \alpha_*$.

## Source correspondence

* `hhmp.tex`, Section 3.2 (,
  , , lines 853–948), Lemma 2 (,
  lines 969–1017), proof of Theorem 2 (, lines 1055–1086), Remark 3
  (, lines 1224–1233), and Section 3.3 (lines 1290–1291):
  `balancingSetFirst`, `balancingSetStd`, `balancingSetThird`, `balancingParamFirst`,
  `balancingParamStd`, `balancingParamThird`, `balancingSetThird_subset_balancingSetFirst`,
  `balancingSetThird_subset_balancingSetStd`, `oracleSet_subset_balancingSetThird`,
  `oracleSet_subset_balancingSetFirst`, `oracleSet_subset_balancingSetStd`,
  `balancingParamFirst_error_le`, `balancingParamStd_error_le`, `balancingParamThird_error_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2012_11216

section BalancingSets

variable {X : Type*} [SeminormedAddCommGroup X]

/-- First version of the balancing set `H_δ`: grid points `α_k` (`0 ≤ k ≤ N`) with adjacent
differences `‖x_{α_j} - x_{α_{j-1}}‖ ≤ τL * (δ / lam(α_{j-1}))` for all `1 ≤ j ≤ k`. -/
noncomputable def balancingSetFirst (α₀ q : ℝ) (N : ℕ) (xReg : ℝ → X) (lam : ℝ → ℝ)
    (τL δ : ℝ) : Finset ℝ := by
  classical
  exact ((Finset.range (N + 1)).filter fun k ↦ ∀ j, 1 ≤ j → j ≤ k →
    ‖xReg (geomGridPoint α₀ q j) - xReg (geomGridPoint α₀ q (j - 1))‖ ≤
      τL * (δ / lam (geomGridPoint α₀ q (j - 1)))).image (geomGridPoint α₀ q)

/-- Standard version of the balancing set `\widetilde{H}_δ`: grid points `α_k` (`0 ≤ k ≤ N`) with
`‖x_{α_k} - x_{α_j}‖ ≤ τL * (δ / lam(α_j))` for all `0 ≤ j < k`. -/
noncomputable def balancingSetStd (α₀ q : ℝ) (N : ℕ) (xReg : ℝ → X) (lam : ℝ → ℝ)
    (τL δ : ℝ) : Finset ℝ := by
  classical
  exact ((Finset.range (N + 1)).filter fun k ↦ ∀ j, j < k →
    ‖xReg (geomGridPoint α₀ q k) - xReg (geomGridPoint α₀ q j)‖ ≤
      τL * (δ / lam (geomGridPoint α₀ q j))).image (geomGridPoint α₀ q)

/-- Third version of the balancing set `\widehat{H}_δ`: grid points `α_k` (`0 ≤ k ≤ N`) with
`‖x_{α_i} - x_{α_j}‖ ≤ τL * (δ / lam(α_i))` for all `0 ≤ i < j ≤ k`. -/
noncomputable def balancingSetThird (α₀ q : ℝ) (N : ℕ) (xReg : ℝ → X) (lam : ℝ → ℝ)
    (τL δ : ℝ) : Finset ℝ := by
  classical
  exact ((Finset.range (N + 1)).filter fun k ↦ ∀ i j, i < j → j ≤ k →
    ‖xReg (geomGridPoint α₀ q i) - xReg (geomGridPoint α₀ q j)‖ ≤
      τL * (δ / lam (geomGridPoint α₀ q i))).image (geomGridPoint α₀ q)

theorem mem_balancingSetFirst_iff {α₀ q : ℝ} {N : ℕ} {xReg : ℝ → X} {lam : ℝ → ℝ} {τL δ α : ℝ} :
    α ∈ balancingSetFirst α₀ q N xReg lam τL δ ↔ ∃ k ≤ N, geomGridPoint α₀ q k = α ∧
      ∀ j, 1 ≤ j → j ≤ k → ‖xReg (geomGridPoint α₀ q j) - xReg (geomGridPoint α₀ q (j - 1))‖ ≤
        τL * (δ / lam (geomGridPoint α₀ q (j - 1))) := by
  classical
  simp only [balancingSetFirst, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff]
  exact exists_congr fun _ ↦ ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h3, h2⟩, fun ⟨h1, h3, h2⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩

theorem mem_balancingSetStd_iff {α₀ q : ℝ} {N : ℕ} {xReg : ℝ → X} {lam : ℝ → ℝ} {τL δ α : ℝ} :
    α ∈ balancingSetStd α₀ q N xReg lam τL δ ↔ ∃ k ≤ N, geomGridPoint α₀ q k = α ∧
      ∀ j, j < k → ‖xReg (geomGridPoint α₀ q k) - xReg (geomGridPoint α₀ q j)‖ ≤
        τL * (δ / lam (geomGridPoint α₀ q j)) := by
  classical
  simp only [balancingSetStd, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff]
  exact exists_congr fun _ ↦ ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h3, h2⟩, fun ⟨h1, h3, h2⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩

theorem mem_balancingSetThird_iff {α₀ q : ℝ} {N : ℕ} {xReg : ℝ → X} {lam : ℝ → ℝ} {τL δ α : ℝ} :
    α ∈ balancingSetThird α₀ q N xReg lam τL δ ↔ ∃ k ≤ N, geomGridPoint α₀ q k = α ∧
      ∀ i j, i < j → j ≤ k → ‖xReg (geomGridPoint α₀ q i) - xReg (geomGridPoint α₀ q j)‖ ≤
        τL * (δ / lam (geomGridPoint α₀ q i)) := by
  classical
  simp only [balancingSetThird, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff]
  exact exists_congr fun _ ↦ ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h3, h2⟩, fun ⟨h1, h3, h2⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩

/-- `balancingSetFirst` is a subset of `geomGrid`. -/
theorem balancingSetFirst_subset_geomGrid (α₀ q : ℝ) (N : ℕ) (xReg : ℝ → X) (lam : ℝ → ℝ)
    (τL δ : ℝ) : balancingSetFirst α₀ q N xReg lam τL δ ⊆ geomGrid α₀ q N :=
  fun _ hα ↦ let ⟨_, hk, h, _⟩ := mem_balancingSetFirst_iff.mp hα; h ▸ geomGridPoint_mem_geomGrid hk

/-- `balancingSetStd` is a subset of `geomGrid`. -/
theorem balancingSetStd_subset_geomGrid (α₀ q : ℝ) (N : ℕ) (xReg : ℝ → X) (lam : ℝ → ℝ)
    (τL δ : ℝ) : balancingSetStd α₀ q N xReg lam τL δ ⊆ geomGrid α₀ q N :=
  fun _ hα ↦ let ⟨_, hk, h, _⟩ := mem_balancingSetStd_iff.mp hα; h ▸ geomGridPoint_mem_geomGrid hk

/-- `balancingSetThird` is a subset of `geomGrid`. -/
theorem balancingSetThird_subset_geomGrid (α₀ q : ℝ) (N : ℕ) (xReg : ℝ → X) (lam : ℝ → ℝ)
    (τL δ : ℝ) : balancingSetThird α₀ q N xReg lam τL δ ⊆ geomGrid α₀ q N :=
  fun _ hα ↦ let ⟨_, hk, h, _⟩ := mem_balancingSetThird_iff.mp hα; h ▸ geomGridPoint_mem_geomGrid hk

/-- The initial grid point `geomGridPoint α₀ q 0 = α₀` belongs to `balancingSetFirst`. -/
theorem geomGridPoint_zero_mem_balancingSetFirst (α₀ q : ℝ) (N : ℕ) (xReg : ℝ → X)
    (lam : ℝ → ℝ) (τL δ : ℝ) : geomGridPoint α₀ q 0 ∈ balancingSetFirst α₀ q N xReg lam τL δ :=
  mem_balancingSetFirst_iff.mpr ⟨0, Nat.zero_le N, rfl, fun _ hj1 hj0 ↦ by omega⟩

/-- The initial grid point `geomGridPoint α₀ q 0 = α₀` belongs to `balancingSetStd`. -/
theorem geomGridPoint_zero_mem_balancingSetStd (α₀ q : ℝ) (N : ℕ) (xReg : ℝ → X)
    (lam : ℝ → ℝ) (τL δ : ℝ) : geomGridPoint α₀ q 0 ∈ balancingSetStd α₀ q N xReg lam τL δ :=
  mem_balancingSetStd_iff.mpr ⟨0, Nat.zero_le N, rfl, fun _ hj0 ↦ by omega⟩

/-- The initial grid point `geomGridPoint α₀ q 0 = α₀` belongs to `balancingSetThird`. -/
theorem geomGridPoint_zero_mem_balancingSetThird (α₀ q : ℝ) (N : ℕ) (xReg : ℝ → X)
    (lam : ℝ → ℝ) (τL δ : ℝ) : geomGridPoint α₀ q 0 ∈ balancingSetThird α₀ q N xReg lam τL δ :=
  mem_balancingSetThird_iff.mpr ⟨0, Nat.zero_le N, rfl, fun _ _ hij hj0 ↦ by omega⟩

/-- `balancingSetFirst` is unconditionally nonempty. -/
theorem balancingSetFirst_nonempty (α₀ q : ℝ) (N : ℕ) (xReg : ℝ → X) (lam : ℝ → ℝ)
    (τL δ : ℝ) : (balancingSetFirst α₀ q N xReg lam τL δ).Nonempty :=
  ⟨geomGridPoint α₀ q 0, geomGridPoint_zero_mem_balancingSetFirst α₀ q N xReg lam τL δ⟩

/-- `balancingSetStd` is unconditionally nonempty. -/
theorem balancingSetStd_nonempty (α₀ q : ℝ) (N : ℕ) (xReg : ℝ → X) (lam : ℝ → ℝ)
    (τL δ : ℝ) : (balancingSetStd α₀ q N xReg lam τL δ).Nonempty :=
  ⟨geomGridPoint α₀ q 0, geomGridPoint_zero_mem_balancingSetStd α₀ q N xReg lam τL δ⟩

/-- `balancingSetThird` is unconditionally nonempty. -/
theorem balancingSetThird_nonempty (α₀ q : ℝ) (N : ℕ) (xReg : ℝ → X) (lam : ℝ → ℝ)
    (τL δ : ℝ) : (balancingSetThird α₀ q N xReg lam τL δ).Nonempty :=
  ⟨geomGridPoint α₀ q 0, geomGridPoint_zero_mem_balancingSetThird α₀ q N xReg lam τL δ⟩

/-- Regularization parameter `α_* = max H_δ` selected by the first balancing principle. -/
noncomputable def balancingParamFirst (α₀ q : ℝ) (N : ℕ) (xReg : ℝ → X) (lam : ℝ → ℝ)
    (τL δ : ℝ) : ℝ :=
  (balancingSetFirst α₀ q N xReg lam τL δ).max' (balancingSetFirst_nonempty α₀ q N xReg lam τL δ)

theorem balancingParamFirst_def (α₀ q : ℝ) (N : ℕ) (xReg : ℝ → X) (lam : ℝ → ℝ) (τL δ : ℝ) :
    balancingParamFirst α₀ q N xReg lam τL δ = (balancingSetFirst α₀ q N xReg lam τL δ).max'
      (balancingSetFirst_nonempty α₀ q N xReg lam τL δ) := rfl

/-- Regularization parameter `α_* = max \widetilde{H}_δ` selected by the standard balancing
principle. -/
noncomputable def balancingParamStd (α₀ q : ℝ) (N : ℕ) (xReg : ℝ → X) (lam : ℝ → ℝ)
    (τL δ : ℝ) : ℝ :=
  (balancingSetStd α₀ q N xReg lam τL δ).max' (balancingSetStd_nonempty α₀ q N xReg lam τL δ)

theorem balancingParamStd_def (α₀ q : ℝ) (N : ℕ) (xReg : ℝ → X) (lam : ℝ → ℝ) (τL δ : ℝ) :
    balancingParamStd α₀ q N xReg lam τL δ = (balancingSetStd α₀ q N xReg lam τL δ).max'
      (balancingSetStd_nonempty α₀ q N xReg lam τL δ) := rfl

/-- Regularization parameter `α_* = max \widehat{H}_δ` selected by the third balancing principle. -/
noncomputable def balancingParamThird (α₀ q : ℝ) (N : ℕ) (xReg : ℝ → X) (lam : ℝ → ℝ)
    (τL δ : ℝ) : ℝ :=
  (balancingSetThird α₀ q N xReg lam τL δ).max' (balancingSetThird_nonempty α₀ q N xReg lam τL δ)

theorem balancingParamThird_def (α₀ q : ℝ) (N : ℕ) (xReg : ℝ → X) (lam : ℝ → ℝ) (τL δ : ℝ) :
    balancingParamThird α₀ q N xReg lam τL δ = (balancingSetThird α₀ q N xReg lam τL δ).max'
      (balancingSetThird_nonempty α₀ q N xReg lam τL δ) := rfl

/-- Membership of `balancingParamFirst` in `balancingSetFirst`. -/
theorem balancingParamFirst_mem (α₀ q : ℝ) (N : ℕ) (xReg : ℝ → X) (lam : ℝ → ℝ) (τL δ : ℝ) :
    balancingParamFirst α₀ q N xReg lam τL δ ∈ balancingSetFirst α₀ q N xReg lam τL δ :=
  Finset.max'_mem _ _

/-- Membership of `balancingParamStd` in `balancingSetStd`. -/
theorem balancingParamStd_mem (α₀ q : ℝ) (N : ℕ) (xReg : ℝ → X) (lam : ℝ → ℝ) (τL δ : ℝ) :
    balancingParamStd α₀ q N xReg lam τL δ ∈ balancingSetStd α₀ q N xReg lam τL δ :=
  Finset.max'_mem _ _

/-- Membership of `balancingParamThird` in `balancingSetThird`. -/
theorem balancingParamThird_mem (α₀ q : ℝ) (N : ℕ) (xReg : ℝ → X) (lam : ℝ → ℝ) (τL δ : ℝ) :
    balancingParamThird α₀ q N xReg lam τL δ ∈ balancingSetThird α₀ q N xReg lam τL δ :=
  Finset.max'_mem _ _

/-- Any element of `balancingSetFirst` is at most `balancingParamFirst`. -/
theorem le_balancingParamFirst {α₀ q : ℝ} {N : ℕ} {xReg : ℝ → X} {lam : ℝ → ℝ} {τL δ α : ℝ}
    (hα : α ∈ balancingSetFirst α₀ q N xReg lam τL δ) :
    α ≤ balancingParamFirst α₀ q N xReg lam τL δ := Finset.le_max' _ _ hα

/-- Any element of `balancingSetStd` is at most `balancingParamStd`. -/
theorem le_balancingParamStd {α₀ q : ℝ} {N : ℕ} {xReg : ℝ → X} {lam : ℝ → ℝ} {τL δ α : ℝ}
    (hα : α ∈ balancingSetStd α₀ q N xReg lam τL δ) :
    α ≤ balancingParamStd α₀ q N xReg lam τL δ := Finset.le_max' _ _ hα

/-- Any element of `balancingSetThird` is at most `balancingParamThird`. -/
theorem le_balancingParamThird {α₀ q : ℝ} {N : ℕ} {xReg : ℝ → X} {lam : ℝ → ℝ} {τL δ α : ℝ}
    (hα : α ∈ balancingSetThird α₀ q N xReg lam τL δ) :
    α ≤ balancingParamThird α₀ q N xReg lam τL δ := Finset.le_max' _ _ hα

/-- `α₀` is at most `balancingParamFirst`. -/
theorem α₀_le_balancingParamFirst (α₀ q : ℝ) (N : ℕ) (xReg : ℝ → X) (lam : ℝ → ℝ) (τL δ : ℝ) :
    α₀ ≤ balancingParamFirst α₀ q N xReg lam τL δ := by
  have h := le_balancingParamFirst (geomGridPoint_zero_mem_balancingSetFirst α₀ q N xReg lam τL δ)
  rwa [geomGridPoint_zero] at h

/-- `α₀` is at most `balancingParamStd`. -/
theorem α₀_le_balancingParamStd (α₀ q : ℝ) (N : ℕ) (xReg : ℝ → X) (lam : ℝ → ℝ) (τL δ : ℝ) :
    α₀ ≤ balancingParamStd α₀ q N xReg lam τL δ := by
  have h := le_balancingParamStd (geomGridPoint_zero_mem_balancingSetStd α₀ q N xReg lam τL δ)
  rwa [geomGridPoint_zero] at h

/-- `α₀` is at most `balancingParamThird`. -/
theorem α₀_le_balancingParamThird (α₀ q : ℝ) (N : ℕ) (xReg : ℝ → X) (lam : ℝ → ℝ) (τL δ : ℝ) :
    α₀ ≤ balancingParamThird α₀ q N xReg lam τL δ := by
  have h := le_balancingParamThird (geomGridPoint_zero_mem_balancingSetThird α₀ q N xReg lam τL δ)
  rwa [geomGridPoint_zero] at h

/-! ### Set inclusions between the oracle set and the three balancing sets -/

/-- Unconditional inclusion `\widehat{H}_δ ⊆ H_δ`. -/
theorem balancingSetThird_subset_balancingSetFirst (α₀ q : ℝ) (N : ℕ) (xReg : ℝ → X)
    (lam : ℝ → ℝ) (τL δ : ℝ) :
    balancingSetThird α₀ q N xReg lam τL δ ⊆ balancingSetFirst α₀ q N xReg lam τL δ := by
  intro α hα; obtain ⟨k, hk, rfl, hpair⟩ := mem_balancingSetThird_iff.mp hα
  refine mem_balancingSetFirst_iff.mpr ⟨k, hk, rfl, fun j hj1 hjk ↦ ?_⟩
  rw [norm_sub_rev]; exact hpair (j - 1) j (Nat.sub_lt hj1 zero_lt_one) hjk

/-- Unconditional inclusion `\widehat{H}_δ ⊆ \widetilde{H}_δ`. -/
theorem balancingSetThird_subset_balancingSetStd (α₀ q : ℝ) (N : ℕ) (xReg : ℝ → X)
    (lam : ℝ → ℝ) (τL δ : ℝ) :
    balancingSetThird α₀ q N xReg lam τL δ ⊆ balancingSetStd α₀ q N xReg lam τL δ := by
  intro α hα; obtain ⟨k, hk, rfl, hpair⟩ := mem_balancingSetThird_iff.mp hα
  refine mem_balancingSetStd_iff.mpr ⟨k, hk, rfl, fun j hjk ↦ ?_⟩
  rw [norm_sub_rev]; exact hpair j k hjk le_rfl

/-- Inclusion `M_δ ⊆ \widehat{H}_δ` of the oracle set in the third balancing set whenever
`(σ + 1) * (1 + q ^ (-κ)) ≤ τL`. -/
theorem oracleSet_subset_balancingSetThird {xdag : X} {α₀ q : ℝ} {N : ℕ} {xReg : ℝ → X}
    {φ : ℝ → ℝ} {K₂ κ σ τL δ : ℝ}
    (hα₀ : 0 < α₀) (hq : 1 < q) (hφ : IsIndexFunction φ) (hK₂ : 0 < K₂) (hκ : 0 < κ)
    (hσ : 0 < σ) (hδ : 0 ≤ δ)
    (herr : ∀ α > 0, ‖xReg α - xdag‖ ≤ φ α + δ / noiseLambda K₂ κ α)
    (hτL : (σ + 1) * (1 + q ^ (-κ)) ≤ τL) :
    oracleSet α₀ q N φ (noiseLambda K₂ κ) σ δ ⊆
      balancingSetThird α₀ q N xReg (noiseLambda K₂ κ) τL δ := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hlam := isIndexFunction_noiseLambda hK₂ hκ
  intro α hα
  obtain ⟨hgrid, hlow_k⟩ := mem_oracleSet_iff.mp hα
  obtain ⟨k, hkN, rfl⟩ := mem_geomGrid_iff.mp hgrid
  have hk_oracle : geomGridPoint α₀ q k ∈ oracleSet α₀ q N φ (noiseLambda K₂ κ) σ δ :=
    mem_oracleSet_iff.mpr ⟨geomGridPoint_mem_geomGrid hkN, hlow_k⟩
  refine mem_balancingSetThird_iff.mpr ⟨k, hkN, rfl, fun i j hij hjk ↦ ?_⟩
  have hi_low := (mem_oracleSet_iff.mp
    (geomGridPoint_mem_oracleSet_of_le hα₀ hq hφ hlam hσ.le hδ (hij.le.trans hjk) hk_oracle)).2
  have hj_low := (mem_oracleSet_iff.mp
    (geomGridPoint_mem_oracleSet_of_le hα₀ hq hφ hlam hσ.le hδ hjk hk_oracle)).2
  set αi := geomGridPoint α₀ q i
  set αj := geomGridPoint α₀ q j
  have hαi_pos : 0 < αi := geomGridPoint_pos hα₀ hq_pos i
  have hαj_pos : 0 < αj := geomGridPoint_pos hα₀ hq_pos j
  have hqαi_le_αj : q * αi ≤ αj := by
    change q * geomGridPoint α₀ q i ≤ geomGridPoint α₀ q j
    rw [← geomGridPoint_succ]; exact (geomGridPoint_le_iff hα₀ hq).mpr (Nat.succ_le_of_lt hij)
  have hdiv_αj_le : δ / noiseLambda K₂ κ αj ≤ q ^ (-κ) * (δ / noiseLambda K₂ κ αi) := by
    calc
      δ / noiseLambda K₂ κ αj ≤ δ / noiseLambda K₂ κ (q * αi) :=
        div_le_div_of_nonneg_left hδ (noiseLambda_pos hK₂ κ (mul_pos hq_pos hαi_pos))
          (hlam.monotoneOn (mul_pos hq_pos hαi_pos) hαj_pos hqαi_le_αj)
      _ = q ^ (-κ) * (δ / noiseLambda K₂ κ αi) := by
        rw [noiseLambda_mul hq_pos.le hαi_pos.le, Real.rpow_neg hq_pos.le,
          div_mul_eq_div_div_swap, inv_mul_eq_div]
  have htri : ‖xReg αi - xReg αj‖ ≤ ‖xReg αi - xdag‖ + ‖xReg αj - xdag‖ := by
    simpa only [sub_sub_sub_cancel_right] using norm_sub_le (xReg αi - xdag) (xReg αj - xdag)
  calc
    ‖xReg αi - xReg αj‖ ≤ (φ αi + δ / noiseLambda K₂ κ αi) + (φ αj + δ / noiseLambda K₂ κ αj) :=
      htri.trans (add_le_add (herr αi hαi_pos) (herr αj hαj_pos))
    _ ≤ (σ + 1) * (δ / noiseLambda K₂ κ αi) + (σ + 1) * (δ / noiseLambda K₂ κ αj) := by linarith
    _ ≤ (σ + 1) * (δ / noiseLambda K₂ κ αi) +
          (σ + 1) * (q ^ (-κ) * (δ / noiseLambda K₂ κ αi)) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hdiv_αj_le (by linarith)) _
    _ = ((σ + 1) * (1 + q ^ (-κ))) * (δ / noiseLambda K₂ κ αi) := by ring
    _ ≤ τL * (δ / noiseLambda K₂ κ αi) :=
      mul_le_mul_of_nonneg_right hτL (div_nonneg hδ (noiseLambda_nonneg hK₂ κ hαi_pos.le))

/-- Inclusion `M_δ ⊆ H_δ` whenever `(σ + 1) * (1 + q ^ (-κ)) ≤ τL`. -/
theorem oracleSet_subset_balancingSetFirst {xdag : X} {α₀ q : ℝ} {N : ℕ} {xReg : ℝ → X}
    {φ : ℝ → ℝ} {K₂ κ σ τL δ : ℝ}
    (hα₀ : 0 < α₀) (hq : 1 < q) (hφ : IsIndexFunction φ) (hK₂ : 0 < K₂) (hκ : 0 < κ)
    (hσ : 0 < σ) (hδ : 0 ≤ δ)
    (herr : ∀ α > 0, ‖xReg α - xdag‖ ≤ φ α + δ / noiseLambda K₂ κ α)
    (hτL : (σ + 1) * (1 + q ^ (-κ)) ≤ τL) :
    oracleSet α₀ q N φ (noiseLambda K₂ κ) σ δ ⊆
      balancingSetFirst α₀ q N xReg (noiseLambda K₂ κ) τL δ :=
  (oracleSet_subset_balancingSetThird hα₀ hq hφ hK₂ hκ hσ hδ herr hτL).trans
    (balancingSetThird_subset_balancingSetFirst α₀ q N xReg (noiseLambda K₂ κ) τL δ)

/-- Inclusion `M_δ ⊆ \widetilde{H}_δ` whenever `(σ + 1) * (1 + q ^ (-κ)) ≤ τL`. -/
theorem oracleSet_subset_balancingSetStd {xdag : X} {α₀ q : ℝ} {N : ℕ} {xReg : ℝ → X}
    {φ : ℝ → ℝ} {K₂ κ σ τL δ : ℝ}
    (hα₀ : 0 < α₀) (hq : 1 < q) (hφ : IsIndexFunction φ) (hK₂ : 0 < K₂) (hκ : 0 < κ)
    (hσ : 0 < σ) (hδ : 0 ≤ δ)
    (herr : ∀ α > 0, ‖xReg α - xdag‖ ≤ φ α + δ / noiseLambda K₂ κ α)
    (hτL : (σ + 1) * (1 + q ^ (-κ)) ≤ τL) :
    oracleSet α₀ q N φ (noiseLambda K₂ κ) σ δ ⊆
      balancingSetStd α₀ q N xReg (noiseLambda K₂ κ) τL δ :=
  (oracleSet_subset_balancingSetThird hα₀ hq hφ hK₂ hκ hσ hδ herr hτL).trans
    (balancingSetThird_subset_balancingSetStd α₀ q N xReg (noiseLambda K₂ κ) τL δ)

/-! ### Step (18) error estimates, Corollary 1, and Theorem 2 -/

private lemma q_rpow_neg_lt_one {q κ : ℝ} (hq : 1 < q) (hκ : 0 < κ) :
    q ^ (-κ) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg hq (neg_neg_of_pos hκ)

private lemma tuning_sigma_spec {q κ τL : ℝ} (hq : 1 < q)
    (hτL : 1 + q ^ (-κ) < τL) :
    let σ := min (τL / (1 + q ^ (-κ)) - 1) 1
    0 < σ ∧ σ ≤ 1 ∧ (σ + 1) * (1 + q ^ (-κ)) ≤ τL := by
  intro σ
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have h1q_pos : 0 < 1 + q ^ (-κ) := by linarith [Real.rpow_pos_of_pos hq_pos (-κ)]
  have hdiv_gt : 1 < τL / (1 + q ^ (-κ)) := (one_lt_div h1q_pos).mpr hτL
  have hσ_pos : 0 < σ := lt_min (sub_pos.mpr hdiv_gt) zero_lt_one
  have hσ_le_one : σ ≤ 1 := min_le_right _ _
  have hσ_le_div : σ + 1 ≤ τL / (1 + q ^ (-κ)) := by
    have hmin : σ ≤ τL / (1 + q ^ (-κ)) - 1 := min_le_left _ _
    linarith
  exact ⟨hσ_pos, hσ_le_one, (le_div_iff₀ h1q_pos).mp hσ_le_div⟩

/-- Preparation step for the first balancing principle: for every `α ∈ Δ_δ` with
`α ≤ balancingParamFirst`, the error `‖xReg balancingParamFirst - xdag‖` is bounded by
`φ α + (1 + τL / (1 - q ^ (-κ))) * (δ / noiseLambda K₂ κ α)`. -/
theorem balancingParamFirst_error_le {xdag : X} {α₀ q : ℝ} {N : ℕ} {xReg : ℝ → X} {φ : ℝ → ℝ}
    {K₂ κ τL δ α : ℝ}
    (hα₀ : 0 < α₀) (hq : 1 < q) (hK₂ : 0 < K₂) (hκ : 0 < κ) (hτL : 0 ≤ τL) (hδ : 0 ≤ δ)
    (herr : ∀ β > 0, ‖xReg β - xdag‖ ≤ φ β + δ / noiseLambda K₂ κ β)
    (hα_mem : α ∈ geomGrid α₀ q N)
    (hα_le : α ≤ balancingParamFirst α₀ q N xReg (noiseLambda K₂ κ) τL δ) :
    ‖xReg (balancingParamFirst α₀ q N xReg (noiseLambda K₂ κ) τL δ) - xdag‖ ≤
      φ α + (1 + τL / (1 - q ^ (-κ))) * (δ / noiseLambda K₂ κ α) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hr_pos : 0 < q ^ (-κ) := Real.rpow_pos_of_pos hq_pos (-κ)
  have hr_lt_one : q ^ (-κ) < 1 := q_rpow_neg_lt_one hq hκ
  have h1mr_pos : 0 < 1 - q ^ (-κ) := sub_pos.mpr hr_lt_one
  obtain ⟨k, _, rfl⟩ := mem_geomGrid_iff.mp hα_mem
  obtain ⟨kStar, _, hkStar_eq, hstep⟩ :=
    mem_balancingSetFirst_iff.mp
      (balancingParamFirst_mem α₀ q N xReg (noiseLambda K₂ κ) τL δ)
  rw [← hkStar_eq] at hα_le ⊢
  have hk_le : k ≤ kStar := (geomGridPoint_le_iff hα₀ hq).mp hα_le
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk_le
  set αk := geomGridPoint α₀ q k
  have hαk_pos : 0 < αk := geomGridPoint_pos hα₀ hq_pos k
  have hdiv_nonneg : 0 ≤ δ / noiseLambda K₂ κ αk :=
    div_nonneg hδ (noiseLambda_nonneg hK₂ κ hαk_pos.le)
  have htelescope : ∀ n : ℕ, n ≤ m →
      ‖xReg (geomGridPoint α₀ q (k + n)) - xdag‖ ≤
        ‖xReg αk - xdag‖ +
          (τL * (δ / noiseLambda K₂ κ αk)) *
            ((Finset.range n).sum fun j ↦ (q ^ (-κ)) ^ j) := by
    intro n hn
    induction n with
    | zero =>
      simp [αk]
    | succ n ih =>
      have hn_le : n ≤ m := Nat.le_of_succ_le hn
      have htri : ‖xReg (geomGridPoint α₀ q (k + (n + 1))) - xdag‖ ≤
          ‖xReg (geomGridPoint α₀ q (k + n)) - xdag‖ +
            ‖xReg (geomGridPoint α₀ q (k + n + 1)) - xReg (geomGridPoint α₀ q (k + n))‖ := by
        calc
          ‖xReg (geomGridPoint α₀ q (k + (n + 1))) - xdag‖
              = ‖(xReg (geomGridPoint α₀ q (k + n)) - xdag) +
                  (xReg (geomGridPoint α₀ q (k + n + 1)) -
                    xReg (geomGridPoint α₀ q (k + n)))‖ := by
                have hidx : k + (n + 1) = k + n + 1 := by omega
                rw [hidx]
                abel_nf
          _ ≤ ‖xReg (geomGridPoint α₀ q (k + n)) - xdag‖ +
                ‖xReg (geomGridPoint α₀ q (k + n + 1)) -
                  xReg (geomGridPoint α₀ q (k + n))‖ := norm_add_le _ _
      have hj_step := hstep (k + n + 1) (by omega) (by omega)
      have hsub_idx : k + n + 1 - 1 = k + n := by omega
      rw [hsub_idx] at hj_step
      have hratio : δ / noiseLambda K₂ κ (geomGridPoint α₀ q (k + n)) =
          (δ / noiseLambda K₂ κ αk) * (q ^ (-κ)) ^ n := by
        have hgrid_rel : geomGridPoint α₀ q (k + n) = q ^ n * αk := by
          dsimp only [αk]
          rw [geomGridPoint_def, geomGridPoint_def, pow_add]
          ring
        rw [hgrid_rel, noiseLambda_mul (pow_nonneg hq_pos.le n) hαk_pos.le,
          ← Real.rpow_natCast q n, ← Real.rpow_mul hq_pos.le,
          div_mul_eq_div_div_swap]
        have hpow_eq : (q ^ (-κ)) ^ n = (q ^ ((n : ℝ) * κ))⁻¹ := by
          rw [← Real.rpow_natCast (q ^ (-κ)) n, ← Real.rpow_mul hq_pos.le,
            show -κ * (n : ℝ) = -((n : ℝ) * κ) by ring, Real.rpow_neg hq_pos.le]
        rw [hpow_eq, div_eq_mul_inv]
      rw [Finset.sum_range_succ]
      have hih := ih hn_le
      calc
        ‖xReg (geomGridPoint α₀ q (k + (n + 1))) - xdag‖
            ≤ ‖xReg (geomGridPoint α₀ q (k + n)) - xdag‖ +
                τL * (δ / noiseLambda K₂ κ (geomGridPoint α₀ q (k + n))) :=
          htri.trans (add_le_add_right hj_step _)
        _ ≤ (‖xReg αk - xdag‖ +
              (τL * (δ / noiseLambda K₂ κ αk)) *
                ((Finset.range n).sum fun j ↦ (q ^ (-κ)) ^ j)) +
              τL * ((δ / noiseLambda K₂ κ αk) * (q ^ (-κ)) ^ n) := by
          rw [hratio]
          exact add_le_add_left hih _
        _ = ‖xReg αk - xdag‖ +
              (τL * (δ / noiseLambda K₂ κ αk)) *
                (((Finset.range n).sum fun j ↦ (q ^ (-κ)) ^ j) + (q ^ (-κ)) ^ n) := by ring
  have hgeom_sum : ((Finset.range m).sum fun j ↦ (q ^ (-κ)) ^ j) ≤ 1 / (1 - q ^ (-κ)) := by
    have hmul_sum : (1 - q ^ (-κ)) * ((Finset.range m).sum fun j ↦ (q ^ (-κ)) ^ j) =
        1 - (q ^ (-κ)) ^ m := by
      have h := geom_sum_mul_neg (q ^ (-κ)) m
      linarith
    have hle_one : (1 - q ^ (-κ)) * ((Finset.range m).sum fun j ↦ (q ^ (-κ)) ^ j) ≤ 1 := by
      rw [hmul_sum]
      linarith [pow_nonneg hr_pos.le m]
    exact (le_div_iff₀ h1mr_pos).mpr (by linarith)
  calc
    ‖xReg (geomGridPoint α₀ q (k + m)) - xdag‖
        ≤ ‖xReg αk - xdag‖ +
            (τL * (δ / noiseLambda K₂ κ αk)) *
              ((Finset.range m).sum fun j ↦ (q ^ (-κ)) ^ j) := htelescope m le_rfl
    _ ≤ (φ αk + δ / noiseLambda K₂ κ αk) +
          (τL * (δ / noiseLambda K₂ κ αk)) * (1 / (1 - q ^ (-κ))) :=
      add_le_add (herr αk hαk_pos)
        (mul_le_mul_of_nonneg_left hgeom_sum (mul_nonneg hτL hdiv_nonneg))
    _ = φ αk + (1 + τL / (1 - q ^ (-κ))) * (δ / noiseLambda K₂ κ αk) := by ring

/-- Preparation step for the standard balancing principle: for every `α ∈ Δ_δ` with
`α ≤ balancingParamStd`, the error `‖xReg balancingParamStd - xdag‖` is bounded by
`φ α + (1 + τL) * (δ / noiseLambda K₂ κ α)`. -/
theorem balancingParamStd_error_le {xdag : X} {α₀ q : ℝ} {N : ℕ} {xReg : ℝ → X} {φ : ℝ → ℝ}
    {K₂ κ τL δ α : ℝ}
    (hα₀ : 0 < α₀) (hq : 1 < q) (hK₂ : 0 < K₂) (hτL : 0 ≤ τL) (hδ : 0 ≤ δ)
    (herr : ∀ β > 0, ‖xReg β - xdag‖ ≤ φ β + δ / noiseLambda K₂ κ β)
    (hα_mem : α ∈ geomGrid α₀ q N)
    (hα_le : α ≤ balancingParamStd α₀ q N xReg (noiseLambda K₂ κ) τL δ) :
    ‖xReg (balancingParamStd α₀ q N xReg (noiseLambda K₂ κ) τL δ) - xdag‖ ≤
      φ α + (1 + τL) * (δ / noiseLambda K₂ κ α) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  obtain ⟨j, _, rfl⟩ := mem_geomGrid_iff.mp hα_mem
  obtain ⟨k, _, hk_eq, hstep⟩ :=
    mem_balancingSetStd_iff.mp
      (balancingParamStd_mem α₀ q N xReg (noiseLambda K₂ κ) τL δ)
  rw [← hk_eq] at hα_le ⊢
  have hjk : j ≤ k := (geomGridPoint_le_iff hα₀ hq).mp hα_le
  set αj := geomGridPoint α₀ q j
  have hαj_pos : 0 < αj := geomGridPoint_pos hα₀ hq_pos j
  have hdiv_nonneg : 0 ≤ δ / noiseLambda K₂ κ αj :=
    div_nonneg hδ (noiseLambda_nonneg hK₂ κ hαj_pos.le)
  rcases eq_or_lt_of_le hjk with rfl | hj_lt
  · calc
      ‖xReg αj - xdag‖ ≤ φ αj + δ / noiseLambda K₂ κ αj := herr αj hαj_pos
      _ ≤ φ αj + (1 + τL) * (δ / noiseLambda K₂ κ αj) := by
        nlinarith
  · have htri : ‖xReg (geomGridPoint α₀ q k) - xdag‖ ≤
        ‖xReg αj - xdag‖ + ‖xReg (geomGridPoint α₀ q k) - xReg αj‖ := by
      calc
        ‖xReg (geomGridPoint α₀ q k) - xdag‖
            = ‖(xReg αj - xdag) + (xReg (geomGridPoint α₀ q k) - xReg αj)‖ := by abel_nf
        _ ≤ ‖xReg αj - xdag‖ + ‖xReg (geomGridPoint α₀ q k) - xReg αj‖ := norm_add_le _ _
    have hcomp := hstep j hj_lt
    calc
      ‖xReg (geomGridPoint α₀ q k) - xdag‖
          ≤ (φ αj + δ / noiseLambda K₂ κ αj) + τL * (δ / noiseLambda K₂ κ αj) :=
        htri.trans (add_le_add (herr αj hαj_pos) hcomp)
      _ = φ αj + (1 + τL) * (δ / noiseLambda K₂ κ αj) := by ring

/-- Preparation step for the third balancing principle: for every `α ∈ Δ_δ` with
`α ≤ balancingParamThird`, the error `‖xReg balancingParamThird - xdag‖` is bounded by
`φ α + (1 + τL) * (δ / noiseLambda K₂ κ α)`. -/
theorem balancingParamThird_error_le {xdag : X} {α₀ q : ℝ} {N : ℕ} {xReg : ℝ → X} {φ : ℝ → ℝ}
    {K₂ κ τL δ α : ℝ}
    (hα₀ : 0 < α₀) (hq : 1 < q) (hK₂ : 0 < K₂) (hτL : 0 ≤ τL) (hδ : 0 ≤ δ)
    (herr : ∀ β > 0, ‖xReg β - xdag‖ ≤ φ β + δ / noiseLambda K₂ κ β)
    (hα_mem : α ∈ geomGrid α₀ q N)
    (hα_le : α ≤ balancingParamThird α₀ q N xReg (noiseLambda K₂ κ) τL δ) :
    ‖xReg (balancingParamThird α₀ q N xReg (noiseLambda K₂ κ) τL δ) - xdag‖ ≤
      φ α + (1 + τL) * (δ / noiseLambda K₂ κ α) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  obtain ⟨j, _, rfl⟩ := mem_geomGrid_iff.mp hα_mem
  obtain ⟨k, _, hk_eq, hstep⟩ :=
    mem_balancingSetThird_iff.mp
      (balancingParamThird_mem α₀ q N xReg (noiseLambda K₂ κ) τL δ)
  rw [← hk_eq] at hα_le ⊢
  have hjk : j ≤ k := (geomGridPoint_le_iff hα₀ hq).mp hα_le
  set αj := geomGridPoint α₀ q j
  have hαj_pos : 0 < αj := geomGridPoint_pos hα₀ hq_pos j
  have hdiv_nonneg : 0 ≤ δ / noiseLambda K₂ κ αj :=
    div_nonneg hδ (noiseLambda_nonneg hK₂ κ hαj_pos.le)
  rcases eq_or_lt_of_le hjk with rfl | hj_lt
  · calc
      ‖xReg αj - xdag‖ ≤ φ αj + δ / noiseLambda K₂ κ αj := herr αj hαj_pos
      _ ≤ φ αj + (1 + τL) * (δ / noiseLambda K₂ κ αj) := by
        nlinarith
  · have htri : ‖xReg (geomGridPoint α₀ q k) - xdag‖ ≤
        ‖xReg αj - xdag‖ + ‖xReg αj - xReg (geomGridPoint α₀ q k)‖ := by
      calc
        ‖xReg (geomGridPoint α₀ q k) - xdag‖
            = ‖(xReg αj - xdag) - (xReg αj - xReg (geomGridPoint α₀ q k))‖ := by abel_nf
        _ ≤ ‖xReg αj - xdag‖ + ‖xReg αj - xReg (geomGridPoint α₀ q k)‖ := norm_sub_le _ _
    have hcomp := hstep j k hj_lt le_rfl
    calc
      ‖xReg (geomGridPoint α₀ q k) - xdag‖
          ≤ (φ αj + δ / noiseLambda K₂ κ αj) + τL * (δ / noiseLambda K₂ κ αj) :=
        htri.trans (add_le_add (herr αj hαj_pos) hcomp)
      _ = φ αj + (1 + τL) * (δ / noiseLambda K₂ κ αj) := by ring

end BalancingSets

end Papers.arxiv_2012_11216
