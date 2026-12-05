module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Elena Braverman, Conall Kelly, and Alexandra Rodkina, "Stabilization of cycles with stochastic
prediction-based and target-oriented control", arXiv:2012.11086 (v1),
https://arxiv.org/abs/2012.11086. Original paper copyright (c) 2020 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Probability.StrongLaw
import Mathlib.Topology.UniformSpace.Compact

/-!
# General Pulsed Stochastic Stabilization Around Zero

This module formalizes the general local and global stabilization framework for pulsed
stochastically controlled scalar difference equations around an equilibrium at zero, together
with Kolmogorov's strong law of large numbers for 1-indexed i.i.d. sequences and the standing
noise and Lipschitz control assumptions.

## Main declarations

- `Papers.arxiv_2012_11086.kolmogorov_slln`: 1-indexed Kolmogorov strong law of large numbers.
- `Papers.arxiv_2012_11086.IsBoundedIID`: bounded 1-indexed i.i.d. perturbation sequence.
- `Papers.arxiv_2012_11086.LocalLipAtZero`: local Lipschitz-type growth condition at zero.
- `Papers.arxiv_2012_11086.IsPulsedControlSol` and `Papers.arxiv_2012_11086.pulsedControlSol`:
  pulsed stochastically controlled recurrence and its canonical recursive solution.
- `Papers.arxiv_2012_11086.LocalControlBound` and
  `Papers.arxiv_2012_11086.LocalControlBound.exists_u1_log_bound`: local multiplicative control
  bound and its continuity extension from `u = 0` to `[0, u₁]`.
- `Papers.arxiv_2012_11086.pulsedControl_local_stab_of_nonneg_modulus`,
  `Papers.arxiv_2012_11086.pulsedControl_sure_stab_of_bound`,
  `Papers.arxiv_2012_11086.pulsedControl_global_stab_of_nonneg_modulus`,
  `Papers.arxiv_2012_11086.pulsedControl_global_sure_stab_of_bound`: flexible local and global
  stochastic and sure stabilization engines.
- `Papers.arxiv_2012_11086.pulsedControl_local_stab` and
  `Papers.arxiv_2012_11086.pulsedControl_sure_stab`: local stochastic stabilization and sure
  stabilization for pulsed stochastic control.

## Source correspondence

Formalizes the results from `arXiv:2012.11086v1`:
- Lemma I.1: `Papers.arxiv_2012_11086.kolmogorov_slln`
- Assumption I.2: `Papers.arxiv_2012_11086.IsBoundedIID`
- Assumption II.1: `Papers.arxiv_2012_11086.LocalLipAtZero`
- Eq. (7): `Papers.arxiv_2012_11086.IsPulsedControlSol`, `Papers.arxiv_2012_11086.pulsedControlSol`
- Assumption II.2: `Papers.arxiv_2012_11086.LocalControlBound`
- Remark II.3: `Papers.arxiv_2012_11086.LocalControlBound.exists_u1_log_bound`
- Theorem II.4: `Papers.arxiv_2012_11086.pulsedControl_local_stab`,
  `Papers.arxiv_2012_11086.pulsedControl_sure_stab`

## Formalization notes

No source adjustments are needed in this module; see `Papers/arxiv-2012.11086/README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.«arxiv_2012_11086»

open MeasureTheory ProbabilityTheory Filter Topology Function

/-! ### Kolmogorov's Strong Law of Large Numbers -/

private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, f i = ∑ i ∈ Finset.range n, f (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)), Finset.sum_range_succ, ih]

/-- Kolmogorov's strong law of large numbers for 1-indexed partial sums: if `(v n)_{n ≥ 1}` is
pairwise independent, identically distributed, and integrable, then
`(∑ i ∈ Icc 1 n, v i ω) / n → ∫ ω, v 1 ω ∂μ` almost surely. -/
theorem kolmogorov_slln {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (v : ℕ → Ω → ℝ)
    (hint : Integrable (v 1) μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on (fun n ↦ v (n + 1))))
    (hident : ∀ n, 1 ≤ n → IdentDistrib (v n) (v 1) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.Icc 1 n, v i ω) / (n : ℝ)) atTop
      (𝓝 (∫ ω, v 1 ω ∂μ)) := by
  have hlaw := strong_law_ae_real (fun n ↦ v (n + 1)) hint hindep
    (fun i ↦ hident (i + 1) (Nat.succ_le_succ (Nat.zero_le i)))
  filter_upwards [hlaw] with ω hω
  exact hω.congr fun n ↦ by rw [sum_Icc_one_eq_sum_range]

/-! ### Bounded i.i.d. Perturbations -/

/-- A 1-indexed sequence `(ξ n)_{n ≥ 1}` of real-valued random variables that is measurable,
pairwise independent, identically distributed, and bounded by `1` in absolute value. -/
def IsBoundedIID {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ξ : ℕ → Ω → ℝ) : Prop :=
  (∀ n, 1 ≤ n → Measurable (ξ n)) ∧
    Pairwise ((· ⟂ᵢ[μ] ·) on (fun n ↦ ξ (n + 1))) ∧
    (∀ n, 1 ≤ n → IdentDistrib (ξ n) (ξ 1) μ μ) ∧
    (∀ n ω, 1 ≤ n → |ξ n ω| ≤ 1)

theorem isBoundedIID_def {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ → Ω → ℝ} :
    IsBoundedIID μ ξ ↔
      (∀ n, 1 ≤ n → Measurable (ξ n)) ∧
        Pairwise ((· ⟂ᵢ[μ] ·) on (fun n ↦ ξ (n + 1))) ∧
        (∀ n, 1 ≤ n → IdentDistrib (ξ n) (ξ 1) μ μ) ∧
        (∀ n ω, 1 ≤ n → |ξ n ω| ≤ 1) :=
  Iff.rfl

theorem IsBoundedIID.measurable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (h : IsBoundedIID μ ξ) {n : ℕ} (hn : 1 ≤ n) : Measurable (ξ n) :=
  h.1 n hn

theorem IsBoundedIID.indepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (h : IsBoundedIID μ ξ) : Pairwise ((· ⟂ᵢ[μ] ·) on (fun n ↦ ξ (n + 1))) :=
  h.2.1

theorem IsBoundedIID.identDistrib {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (h : IsBoundedIID μ ξ) {n : ℕ} (hn : 1 ≤ n) : IdentDistrib (ξ n) (ξ 1) μ μ :=
  h.2.2.1 n hn

theorem IsBoundedIID.abs_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (h : IsBoundedIID μ ξ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) : |ξ n ω| ≤ 1 :=
  h.2.2.2 n ω hn

/-- Construct `IsBoundedIID` from mutual independence (`ProbabilityTheory.iIndepFun`). -/
theorem IsBoundedIID.of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (hmeas : ∀ n, 1 ≤ n → Measurable (ξ n))
    (hindep : iIndepFun (fun n ↦ ξ (n + 1)) μ)
    (hident : ∀ n, 1 ≤ n → IdentDistrib (ξ n) (ξ 1) μ μ)
    (hbdd : ∀ n ω, 1 ≤ n → |ξ n ω| ≤ 1) : IsBoundedIID μ ξ :=
  ⟨hmeas, fun _ _ hij ↦ hindep.indepFun hij, hident, hbdd⟩

/-- Any injective subsequence of a bounded i.i.d. sequence preserving `1 ≤ n` is bounded i.i.d. -/
theorem IsBoundedIID.subseq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (h : IsBoundedIID μ ξ) {φ : ℕ → ℕ} (hφ_inj : Function.Injective φ)
    (hφ_pos : ∀ n, 1 ≤ n → 1 ≤ φ n) : IsBoundedIID μ (fun n ↦ ξ (φ n)) := by
  refine ⟨fun n hn ↦ h.measurable (hφ_pos n hn), ?_, ?_,
    fun n ω hn ↦ h.abs_le_one (hφ_pos n hn) ω⟩
  · intro i j hij
    have hi : 1 ≤ φ (i + 1) := hφ_pos (i + 1) (Nat.succ_le_succ (Nat.zero_le i))
    have hj : 1 ≤ φ (j + 1) := hφ_pos (j + 1) (Nat.succ_le_succ (Nat.zero_le j))
    have hne : φ (i + 1) - 1 ≠ φ (j + 1) - 1 := by
      intro heq
      apply hij
      have hφeq : φ (i + 1) = φ (j + 1) := by omega
      exact Nat.succ.inj (hφ_inj hφeq)
    have hind := h.indepFun hne
    have hsi : φ (i + 1) - 1 + 1 = φ (i + 1) := Nat.sub_add_cancel hi
    have hsj : φ (j + 1) - 1 + 1 = φ (j + 1) := Nat.sub_add_cancel hj
    simpa only [Function.onFun, hsi, hsj] using hind
  · intro n hn
    exact (h.identDistrib (hφ_pos n hn)).trans (h.identDistrib (hφ_pos 1 le_rfl)).symm

/-- Sampling a bounded i.i.d. sequence at every `k`-th step (`k ≥ 1`) preserves `IsBoundedIID`. -/
theorem IsBoundedIID.subseq_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (h : IsBoundedIID μ ξ) {k : ℕ} (hk : 1 ≤ k) : IsBoundedIID μ (fun n ↦ ξ (n * k)) :=
  h.subseq (mul_left_injective₀ (by omega)) (fun _ hn ↦ Nat.mul_pos hn hk)

/-! ### Local Lipschitz Growth Condition at Zero -/

/-- Local Lipschitz-type bound `|g z| ≤ L * |z|` for `|z| ≤ u₀`, with `0 < u₀` and `1 ≤ L`. -/
def LocalLipAtZero (g : ℝ → ℝ) (u₀ L : ℝ) : Prop :=
  0 < u₀ ∧ 1 ≤ L ∧ ∀ z, |z| ≤ u₀ → |g z| ≤ L * |z|

theorem localLipAtZero_def {g : ℝ → ℝ} {u₀ L : ℝ} :
    LocalLipAtZero g u₀ L ↔ 0 < u₀ ∧ 1 ≤ L ∧ ∀ z, |z| ≤ u₀ → |g z| ≤ L * |z| :=
  Iff.rfl

theorem LocalLipAtZero.u0_pos {g : ℝ → ℝ} {u₀ L : ℝ} (h : LocalLipAtZero g u₀ L) : 0 < u₀ :=
  h.1

theorem LocalLipAtZero.one_le_L {g : ℝ → ℝ} {u₀ L : ℝ} (h : LocalLipAtZero g u₀ L) : 1 ≤ L :=
  h.2.1

theorem LocalLipAtZero.L_pos {g : ℝ → ℝ} {u₀ L : ℝ} (h : LocalLipAtZero g u₀ L) : 0 < L :=
  lt_of_lt_of_le zero_lt_one h.2.1

theorem LocalLipAtZero.bound {g : ℝ → ℝ} {u₀ L : ℝ} (h : LocalLipAtZero g u₀ L) {z : ℝ}
    (hz : |z| ≤ u₀) : |g z| ≤ L * |z| :=
  h.2.2 z hz

/-- Any function satisfying `LocalLipAtZero` fixes zero. -/
theorem LocalLipAtZero.map_zero {g : ℝ → ℝ} {u₀ L : ℝ} (h : LocalLipAtZero g u₀ L) : g 0 = 0 := by
  have h0 := h.bound (z := 0) (by simpa using h.u0_pos.le)
  simpa using h0

/-- Shrinking the radius preserves `LocalLipAtZero`. -/
theorem LocalLipAtZero.shrink {g : ℝ → ℝ} {u₀ L u₁ : ℝ} (h : LocalLipAtZero g u₀ L)
    (hu₁ : 0 < u₁) (hle : u₁ ≤ u₀) : LocalLipAtZero g u₁ L :=
  ⟨hu₁, h.one_le_L, fun _ hz ↦ h.bound (hz.trans hle)⟩

/-! ### Pulsed Stochastically Controlled Recurrence -/

/-- Predicate stating that `z` solves the pulsed stochastically controlled recurrence applying
`G (z n ω) α l (ξ (n + 1) ω)` when `k ∣ n + 1` and `g (z n ω)` otherwise. -/
def IsPulsedControlSol {Ω : Type*} (g : ℝ → ℝ) (G : ℝ → ℝ → ℝ → ℝ → ℝ)
    (k : ℕ) (α l : ℝ) (ξ : ℕ → Ω → ℝ) (z : ℕ → Ω → ℝ) : Prop :=
  ∀ (n : ℕ) (ω : Ω),
    z (n + 1) ω = if k ∣ (n + 1) then G (z n ω) α l (ξ (n + 1) ω) else g (z n ω)

theorem isPulsedControlSol_def {Ω : Type*} {g : ℝ → ℝ} {G : ℝ → ℝ → ℝ → ℝ → ℝ}
    {k : ℕ} {α l : ℝ} {ξ z : ℕ → Ω → ℝ} :
    IsPulsedControlSol g G k α l ξ z ↔
      ∀ (n : ℕ) (ω : Ω),
        z (n + 1) ω = if k ∣ (n + 1) then G (z n ω) α l (ξ (n + 1) ω) else g (z n ω) :=
  Iff.rfl

/-- Canonical recursive solution to the pulsed stochastically controlled recurrence with initial
condition `z₀`. -/
@[expose] def pulsedControlSol {Ω : Type*} (g : ℝ → ℝ) (G : ℝ → ℝ → ℝ → ℝ → ℝ)
    (k : ℕ) (α l : ℝ) (ξ : ℕ → Ω → ℝ) (z₀ : Ω → ℝ) : ℕ → Ω → ℝ
  | 0, ω => z₀ ω
  | n + 1, ω =>
    if k ∣ (n + 1) then G (pulsedControlSol g G k α l ξ z₀ n ω) α l (ξ (n + 1) ω)
    else g (pulsedControlSol g G k α l ξ z₀ n ω)

@[simp]
theorem pulsedControlSol_zero {Ω : Type*} (g : ℝ → ℝ) (G : ℝ → ℝ → ℝ → ℝ → ℝ)
    (k : ℕ) (α l : ℝ) (ξ : ℕ → Ω → ℝ) (z₀ : Ω → ℝ) (ω : Ω) :
    pulsedControlSol g G k α l ξ z₀ 0 ω = z₀ ω :=
  rfl

@[simp]
theorem pulsedControlSol_succ {Ω : Type*} (g : ℝ → ℝ) (G : ℝ → ℝ → ℝ → ℝ → ℝ)
    (k : ℕ) (α l : ℝ) (ξ : ℕ → Ω → ℝ) (z₀ : Ω → ℝ) (n : ℕ) (ω : Ω) :
    pulsedControlSol g G k α l ξ z₀ (n + 1) ω =
      if k ∣ (n + 1) then G (pulsedControlSol g G k α l ξ z₀ n ω) α l (ξ (n + 1) ω)
      else g (pulsedControlSol g G k α l ξ z₀ n ω) :=
  rfl

/-- `pulsedControlSol` satisfies `IsPulsedControlSol`. -/
@[simp]
theorem isPulsedControlSol_pulsedControlSol {Ω : Type*} (g : ℝ → ℝ) (G : ℝ → ℝ → ℝ → ℝ → ℝ)
    (k : ℕ) (α l : ℝ) (ξ : ℕ → Ω → ℝ) (z₀ : Ω → ℝ) :
    IsPulsedControlSol g G k α l ξ (pulsedControlSol g G k α l ξ z₀) :=
  fun _ _ ↦ rfl

theorem IsPulsedControlSol.step_dvd {Ω : Type*} {g : ℝ → ℝ} {G : ℝ → ℝ → ℝ → ℝ → ℝ}
    {k : ℕ} {α l : ℝ} {ξ z : ℕ → Ω → ℝ} (hz : IsPulsedControlSol g G k α l ξ z)
    {n : ℕ} (hdvd : k ∣ n + 1) (ω : Ω) :
    z (n + 1) ω = G (z n ω) α l (ξ (n + 1) ω) := by
  simpa [hdvd] using hz n ω

theorem IsPulsedControlSol.step_not_dvd {Ω : Type*} {g : ℝ → ℝ} {G : ℝ → ℝ → ℝ → ℝ → ℝ}
    {k : ℕ} {α l : ℝ} {ξ z : ℕ → Ω → ℝ} (hz : IsPulsedControlSol g G k α l ξ z)
    {n : ℕ} (hndvd : ¬ k ∣ n + 1) (ω : Ω) :
    z (n + 1) ω = g (z n ω) := by
  simpa [hndvd] using hz n ω

/-- Any solution of the pulsed control recurrence coincides with `pulsedControlSol` started from
`z 0`. -/
theorem IsPulsedControlSol.eq_pulsedControlSol {Ω : Type*} {g : ℝ → ℝ} {G : ℝ → ℝ → ℝ → ℝ → ℝ}
    {k : ℕ} {α l : ℝ} {ξ z : ℕ → Ω → ℝ} (hz : IsPulsedControlSol g G k α l ξ z) :
    z = pulsedControlSol g G k α l ξ (z 0) := by
  funext n ω
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hz n ω, pulsedControlSol_succ, ih]

/-! ### Local Control Bound Assumption and Continuity Extension -/

/-- Local multiplicative control bound on `G` with continuous positive local Lipschitz envelope `ℒ`,
uniform upper bound `M`, and negative logarithmic expectation condition at `u = 0`. -/
def LocalControlBound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (G : ℝ → ℝ → ℝ → ℝ → ℝ) (ℒ : ℝ → ℝ → ℝ → ℝ → ℝ) (ξ : ℕ → Ω → ℝ)
    (u₀ L l₀ M α l : ℝ) (k : ℕ) : Prop :=
  0 < l₀ ∧ 0 ≤ α ∧ α < 1 ∧ 0 ≤ l ∧ l ≤ l₀ ∧ 0 < M ∧
  ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ ℒ p.1 p.2.1 p.2.2.1 p.2.2.2)
    (Set.Icc 0 1 ×ˢ Set.Icc 0 l₀ ×ˢ Set.Icc (-1) 1 ×ˢ Set.Ici 0) ∧
  (∀ a ∈ Set.Icc 0 1, ∀ b ∈ Set.Icc 0 l₀, ∀ v ∈ Set.Icc (-1) 1, ∀ u ∈ Set.Ici (0 : ℝ),
    0 < ℒ a b v u) ∧
  (∀ z a b v u, 0 ≤ a → a < 1 → 0 ≤ b → b ≤ l₀ → |v| ≤ 1 →
    |z| ≤ u → u ≤ u₀ → |G z a b v| ≤ ℒ a b v u * |z|) ∧
  (∀ a b v u, 0 ≤ a → a < 1 → 0 ≤ b → b ≤ l₀ → |v| ≤ 1 →
    0 ≤ u → u ≤ u₀ → ℒ a b v u ≤ M) ∧
  -(∫ ω, Real.log (ℒ α l (ξ 1 ω) 0) ∂μ) > ((k : ℝ) - 1) * Real.log L

theorem localControlBound_def {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : ℝ → ℝ → ℝ → ℝ → ℝ} {ℒ : ℝ → ℝ → ℝ → ℝ → ℝ} {ξ : ℕ → Ω → ℝ}
    {u₀ L l₀ M α l : ℝ} {k : ℕ} :
    LocalControlBound μ G ℒ ξ u₀ L l₀ M α l k ↔
      0 < l₀ ∧ 0 ≤ α ∧ α < 1 ∧ 0 ≤ l ∧ l ≤ l₀ ∧ 0 < M ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ ℒ p.1 p.2.1 p.2.2.1 p.2.2.2)
        (Set.Icc 0 1 ×ˢ Set.Icc 0 l₀ ×ˢ Set.Icc (-1) 1 ×ˢ Set.Ici 0) ∧
      (∀ a ∈ Set.Icc 0 1, ∀ b ∈ Set.Icc 0 l₀, ∀ v ∈ Set.Icc (-1) 1, ∀ u ∈ Set.Ici (0 : ℝ),
        0 < ℒ a b v u) ∧
      (∀ z a b v u, 0 ≤ a → a < 1 → 0 ≤ b → b ≤ l₀ → |v| ≤ 1 →
        |z| ≤ u → u ≤ u₀ → |G z a b v| ≤ ℒ a b v u * |z|) ∧
      (∀ a b v u, 0 ≤ a → a < 1 → 0 ≤ b → b ≤ l₀ → |v| ≤ 1 →
        0 ≤ u → u ≤ u₀ → ℒ a b v u ≤ M) ∧
      -(∫ ω, Real.log (ℒ α l (ξ 1 ω) 0) ∂μ) > ((k : ℝ) - 1) * Real.log L :=
  Iff.rfl

section LocalControlBoundProj

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {G : ℝ → ℝ → ℝ → ℝ → ℝ} {ℒ : ℝ → ℝ → ℝ → ℝ → ℝ} {ξ : ℕ → Ω → ℝ}
  {u₀ L l₀ M α l : ℝ} {k : ℕ}

theorem LocalControlBound.l0_pos (h : LocalControlBound μ G ℒ ξ u₀ L l₀ M α l k) : 0 < l₀ :=
  h.1

theorem LocalControlBound.alpha_nonneg (h : LocalControlBound μ G ℒ ξ u₀ L l₀ M α l k) : 0 ≤ α :=
  h.2.1

theorem LocalControlBound.alpha_lt_one (h : LocalControlBound μ G ℒ ξ u₀ L l₀ M α l k) : α < 1 :=
  h.2.2.1

theorem LocalControlBound.l_nonneg (h : LocalControlBound μ G ℒ ξ u₀ L l₀ M α l k) : 0 ≤ l :=
  h.2.2.2.1

theorem LocalControlBound.l_le_l0 (h : LocalControlBound μ G ℒ ξ u₀ L l₀ M α l k) : l ≤ l₀ :=
  h.2.2.2.2.1

theorem LocalControlBound.M_pos (h : LocalControlBound μ G ℒ ξ u₀ L l₀ M α l k) : 0 < M :=
  h.2.2.2.2.2.1

theorem LocalControlBound.continuousOn (h : LocalControlBound μ G ℒ ξ u₀ L l₀ M α l k) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ ℒ p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 l₀ ×ˢ Set.Icc (-1) 1 ×ˢ Set.Ici 0) :=
  h.2.2.2.2.2.2.1

theorem LocalControlBound.pos (h : LocalControlBound μ G ℒ ξ u₀ L l₀ M α l k)
    {a b v u : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 l₀)
    (hv : v ∈ Set.Icc (-1) 1) (hu : u ∈ Set.Ici (0 : ℝ)) : 0 < ℒ a b v u :=
  h.2.2.2.2.2.2.2.1 a ha b hb v hv u hu

theorem LocalControlBound.bound (h : LocalControlBound μ G ℒ ξ u₀ L l₀ M α l k)
    {z a b v u : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b) (hb1 : b ≤ l₀)
    (hv : |v| ≤ 1) (hz : |z| ≤ u) (hu : u ≤ u₀) : |G z a b v| ≤ ℒ a b v u * |z| :=
  h.2.2.2.2.2.2.2.2.1 z a b v u ha0 ha1 hb0 hb1 hv hz hu

theorem LocalControlBound.le_M (h : LocalControlBound μ G ℒ ξ u₀ L l₀ M α l k)
    {a b v u : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b) (hb1 : b ≤ l₀)
    (hv : |v| ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ u₀) : ℒ a b v u ≤ M :=
  h.2.2.2.2.2.2.2.2.2.1 a b v u ha0 ha1 hb0 hb1 hv hu0 hu1

theorem LocalControlBound.log_expectation_gt (h : LocalControlBound μ G ℒ ξ u₀ L l₀ M α l k) :
    -(∫ ω, Real.log (ℒ α l (ξ 1 ω) 0) ∂μ) > ((k : ℝ) - 1) * Real.log L :=
  h.2.2.2.2.2.2.2.2.2.2

end LocalControlBoundProj

private lemma clamp_mem_Icc (v : ℝ) : max (-1 : ℝ) (min 1 v) ∈ Set.Icc (-1 : ℝ) 1 := by
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

private lemma clamp_eq_of_abs_le_one {v : ℝ} (hv : |v| ≤ 1) : max (-1 : ℝ) (min 1 v) = v := by
  rcases abs_le.mp hv with ⟨h1, h2⟩
  rw [min_eq_right h2, max_eq_right h1]

private lemma integrable_log_L_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G : ℝ → ℝ → ℝ → ℝ → ℝ} {ℒ : ℝ → ℝ → ℝ → ℝ → ℝ} {ξ : ℕ → Ω → ℝ}
    {u₀ L l₀ M α l u : ℝ} {k : ℕ}
    (hξ : IsBoundedIID μ ξ) (hG : LocalControlBound μ G ℒ ξ u₀ L l₀ M α l k)
    (hu : u ∈ Set.Icc 0 u₀) :
    Integrable (fun ω ↦ Real.log (ℒ α l (ξ 1 ω) u)) μ := by
  have hcont_clamp : Continuous (fun v : ℝ ↦ Real.log (ℒ α l (max (-1) (min 1 v)) u)) := by
    have hmap : Continuous (fun v : ℝ ↦ (α, l, max (-1 : ℝ) (min 1 v), u)) :=
      continuous_const.prodMk (continuous_const.prodMk
        ((continuous_const.max (continuous_const.min continuous_id)).prodMk continuous_const))
    have hLcont : Continuous (fun v : ℝ ↦ ℒ α l (max (-1) (min 1 v)) u) :=
      hG.continuousOn.comp_continuous hmap fun v ↦
        ⟨⟨hG.alpha_nonneg, hG.alpha_lt_one.le⟩, ⟨hG.l_nonneg, hG.l_le_l0⟩,
          clamp_mem_Icc v, hu.1⟩
    exact hLcont.log fun v ↦ (hG.pos ⟨hG.alpha_nonneg, hG.alpha_lt_one.le⟩
      ⟨hG.l_nonneg, hG.l_le_l0⟩ (clamp_mem_Icc v) hu.1).ne'
  have hmeas : Measurable (fun ω ↦ Real.log (ℒ α l (ξ 1 ω) u)) := by
    have heq : (fun ω ↦ Real.log (ℒ α l (ξ 1 ω) u)) =
        (fun v ↦ Real.log (ℒ α l (max (-1) (min 1 v)) u)) ∘ ξ 1 := by
      funext ω
      simp only [Function.comp_apply, clamp_eq_of_abs_le_one (hξ.abs_le_one le_rfl ω)]
    rw [heq]
    exact hcont_clamp.measurable.comp (hξ.measurable le_rfl)
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := isCompact_Icc.exists_isMinOn
    (⟨(0 : ℝ), by norm_num, by norm_num⟩ : (Set.Icc (-1 : ℝ) 1).Nonempty)
    (hG.continuousOn.comp
      (continuous_const.prodMk (continuous_const.prodMk
        (continuous_id.prodMk continuous_const))).continuousOn
      fun v hv ↦ ⟨⟨hG.alpha_nonneg, hG.alpha_lt_one.le⟩, ⟨hG.l_nonneg, hG.l_le_l0⟩, hv, hu.1⟩)
  have hpos₀ : 0 < ℒ α l v₀ u :=
    hG.pos ⟨hG.alpha_nonneg, hG.alpha_lt_one.le⟩ ⟨hG.l_nonneg, hG.l_le_l0⟩ hv₀_mem hu.1
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (max |Real.log (ℒ α l v₀ u)| |Real.log M|) (Eventually.of_forall fun ω ↦ ?_)
  have hv_mem : ξ 1 ω ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (hξ.abs_le_one le_rfl ω)
  have hlo : Real.log (ℒ α l v₀ u) ≤ Real.log (ℒ α l (ξ 1 ω) u) :=
    Real.log_le_log hpos₀ (hv₀_min hv_mem)
  have hhi : Real.log (ℒ α l (ξ 1 ω) u) ≤ Real.log M :=
    Real.log_le_log
      (hG.pos ⟨hG.alpha_nonneg, hG.alpha_lt_one.le⟩ ⟨hG.l_nonneg, hG.l_le_l0⟩ hv_mem hu.1)
      (hG.le_M hG.alpha_nonneg hG.alpha_lt_one hG.l_nonneg hG.l_le_l0
        (hξ.abs_le_one le_rfl ω) hu.1 hu.2)
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · exact le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le _) hlo)
  · exact le_trans hhi (le_trans (le_abs_self _) (le_max_right _ _))

/-- Continuity of `ℒ` in `u` extends the negative logarithmic expectation condition from `u = 0`
to a uniform neighborhood `[0, u₁]` with `u₁ ∈ (0, u₀]`. -/
theorem LocalControlBound.exists_u1_log_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : ℝ → ℝ} {G : ℝ → ℝ → ℝ → ℝ → ℝ} {ℒ : ℝ → ℝ → ℝ → ℝ → ℝ}
    {ξ : ℕ → Ω → ℝ} {u₀ L l₀ M α l : ℝ} {k : ℕ}
    (hG : LocalControlBound μ G ℒ ξ u₀ L l₀ M α l k)
    (hg : LocalLipAtZero g u₀ L) (hξ : IsBoundedIID μ ξ) :
    ∃ u₁ ∈ Set.Ioc 0 u₀, ∀ u ∈ Set.Icc 0 u₁,
      -(∫ ω, Real.log (ℒ α l (ξ 1 ω) u) ∂μ) > ((k : ℝ) - 1) * Real.log L := by
  let K : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc 0 u₀
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let F : ℝ × ℝ → ℝ := fun p ↦ Real.log (ℒ α l p.1 p.2)
  have hF_cont : ContinuousOn F K := by
    have hL_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ℒ α l p.1 p.2) K :=
      hG.continuousOn.comp
        (continuous_const.prodMk (continuous_const.prodMk
          (continuous_fst.prodMk continuous_snd))).continuousOn
        fun p hp ↦ ⟨⟨hG.alpha_nonneg, hG.alpha_lt_one.le⟩, ⟨hG.l_nonneg, hG.l_le_l0⟩,
          hp.1, hp.2.1⟩
    exact hL_cont.log fun p hp ↦ (hG.pos ⟨hG.alpha_nonneg, hG.alpha_lt_one.le⟩
      ⟨hG.l_nonneg, hG.l_le_l0⟩ hp.1 hp.2.1).ne'
  have hF_unif : UniformContinuousOn F K := hK_compact.uniformContinuousOn_of_continuous hF_cont
  let δ : ℝ := (-(∫ ω, Real.log (ℒ α l (ξ 1 ω) 0) ∂μ) - ((k : ℝ) - 1) * Real.log L) / 2
  have hδ_pos : 0 < δ := by
    have hgt := hG.log_expectation_gt
    dsimp only [δ]
    linarith
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp hF_unif δ hδ_pos
  refine ⟨min u₀ (η / 2), ⟨lt_min hg.u0_pos (half_pos hη_pos), min_le_left _ _⟩, ?_⟩
  intro u hu
  have hu_mem : u ∈ Set.Icc 0 u₀ := ⟨hu.1, hu.2.trans (min_le_left _ _)⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 u₀ := ⟨le_rfl, hg.u0_pos.le⟩
  have hint_u : Integrable (fun ω ↦ Real.log (ℒ α l (ξ 1 ω) u)) μ :=
    integrable_log_L_of_mem_Icc hξ hG hu_mem
  have hint_0 : Integrable (fun ω ↦ Real.log (ℒ α l (ξ 1 ω) 0)) μ :=
    integrable_log_L_of_mem_Icc hξ hG h0_mem
  have hpw : ∀ ω, Real.log (ℒ α l (ξ 1 ω) u) ≤ Real.log (ℒ α l (ξ 1 ω) 0) + δ := by
    intro ω
    have hv : ξ 1 ω ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (hξ.abs_le_one le_rfl ω)
    have hdist : dist (ξ 1 ω, u) (ξ 1 ω, (0 : ℝ)) < η := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg hu.1,
        max_eq_right hu.1]
      exact lt_of_le_of_lt (hu.2.trans (min_le_right _ _)) (half_lt_self hη_pos)
    have hclose := hη (ξ 1 ω, u) ⟨hv, hu_mem⟩ (ξ 1 ω, 0) ⟨hv, h0_mem⟩ hdist
    rw [Real.dist_eq] at hclose
    have := (abs_lt.mp hclose).2
    dsimp only [F] at this
    linarith
  have hint_le : ∫ ω, Real.log (ℒ α l (ξ 1 ω) u) ∂μ ≤
      (∫ ω, Real.log (ℒ α l (ξ 1 ω) 0) ∂μ) + δ := by
    calc ∫ ω, Real.log (ℒ α l (ξ 1 ω) u) ∂μ
        ≤ ∫ ω, (Real.log (ℒ α l (ξ 1 ω) 0) + δ) ∂μ :=
          integral_mono hint_u (hint_0.add (integrable_const δ)) hpw
      _ = (∫ ω, Real.log (ℒ α l (ξ 1 ω) 0) ∂μ) + δ := by
          rw [integral_add hint_0 (integrable_const δ), integral_const, probReal_univ, one_smul]
  have hgt := hG.log_expectation_gt
  dsimp only [δ] at hint_le
  linarith

/-! ### Shared SLLN Event and Asymptotic Helper Lemmas -/

private lemma not_dvd_mul_add_succ {k m j : ℕ} (hj : j + 1 < k) : ¬ k ∣ m * k + j + 1 := by
  intro hdvd
  have h1 : k ∣ j + 1 := by
    have h2 : k ∣ m * k := dvd_mul_left k m
    have h3 : m * k + (j + 1) = m * k + j + 1 := by omega
    rw [← h3] at hdvd
    exact (Nat.dvd_add_right h2).mp hdvd
  have hle := Nat.le_of_dvd (Nat.succ_pos j) h1
  omega

private lemma IsPulsedControlSol.step_block_end {Ω : Type*} {g : ℝ → ℝ}
    {G : ℝ → ℝ → ℝ → ℝ → ℝ} {k : ℕ} {α l : ℝ} {ξ z : ℕ → Ω → ℝ}
    (hz : IsPulsedControlSol g G k α l ξ z) (hk : 1 ≤ k) (m : ℕ) (ω : Ω) :
    z ((m + 1) * k) ω = G (z (m * k + (k - 1)) ω) α l (ξ ((m + 1) * k) ω) := by
  have hend_eq : m * k + (k - 1) + 1 = (m + 1) * k := by
    have : (m + 1) * k = m * k + k := Nat.succ_mul m k
    omega
  have hdvd : k ∣ m * k + (k - 1) + 1 := by
    rw [hend_eq]
    exact dvd_mul_left k (m + 1)
  rw [← hend_eq]
  exact hz.step_dvd hdvd ω

private lemma global_inner_bound {Ω : Type*} {g : ℝ → ℝ} {G : ℝ → ℝ → ℝ → ℝ → ℝ}
    {k : ℕ} {L α l : ℝ} {ξ z : ℕ → Ω → ℝ}
    (hL : 0 ≤ L) (hg : ∀ x, |g x| ≤ L * |x|) (hz : IsPulsedControlSol g G k α l ξ z)
    (m : ℕ) (ω : Ω) :
    ∀ j, j ≤ k - 1 → |z (m * k + j) ω| ≤ L ^ j * |z (m * k) ω| := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep : z (m * k + j + 1) ω = g (z (m * k + j) ω) :=
      hz.step_not_dvd (not_dvd_mul_add_succ (by omega)) ω
    calc |z (m * k + (j + 1)) ω|
        = |g (z (m * k + j) ω)| := by rw [← Nat.add_assoc, hstep]
      _ ≤ L * |z (m * k + j) ω| := hg _
      _ ≤ L * (L ^ j * |z (m * k) ω|) :=
          mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hj)) hL
      _ = L ^ (j + 1) * |z (m * k) ω| := by rw [pow_succ']; ring

private lemma tendsto_zero_of_exp_block_bound {k : ℕ} (N₁ : ℕ) {lam_bar : ℝ} (C : ℝ)
    {z : ℕ → ℝ} (hk : 1 ≤ k) (hlam : 0 < lam_bar)
    (hbdd : ∀ m, N₁ ≤ m → ∀ j, j ≤ k - 1 →
      |z (m * k + j)| ≤ C * Real.exp (-lam_bar * (m : ℝ))) :
    Tendsto z atTop (𝓝 0) := by
  have hdiv : Tendsto (fun n : ℕ ↦ ((n / k : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Nat.tendsto_div_const_atTop (by omega))
  have hmul : Tendsto (fun n : ℕ ↦ -lam_bar * ((n / k : ℕ) : ℝ)) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam) hdiv
  have hexp : Tendsto (fun n : ℕ ↦ C * Real.exp (-lam_bar * ((n / k : ℕ) : ℝ))) atTop (𝓝 0) := by
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp hmul).const_mul C
  refine squeeze_zero_norm' ?_ hexp
  filter_upwards [eventually_ge_atTop (N₁ * k)] with n hn
  have hm_ge : N₁ ≤ n / k := (Nat.le_div_iff_mul_le (by omega)).mpr hn
  have hj_le : n % k ≤ k - 1 := by
    have := Nat.mod_lt n (by omega : 0 < k)
    omega
  have hn_eq : (n / k) * k + n % k = n := by
    rw [mul_comm]
    exact Nat.div_add_mod n k
  rw [Real.norm_eq_abs]
  simpa only [hn_eq] using hbdd (n / k) hm_ge (n % k) hj_le

private lemma tendsto_zero_of_pow_block_bound {k : ℕ} {q : ℝ} (C : ℝ) {z : ℕ → ℝ}
    (hk : 1 ≤ k) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hbdd : ∀ m, ∀ j, j ≤ k - 1 → |z (m * k + j)| ≤ C * q ^ m) :
    Tendsto z atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ ↦ C * q ^ (n / k)) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp
      (Nat.tendsto_div_const_atTop (by omega : k ≠ 0))
    simpa [mul_zero] using h1.const_mul C
  refine squeeze_zero_norm (fun n ↦ ?_) hpow
  have hj_le : n % k ≤ k - 1 := by
    have := Nat.mod_lt n (by omega : 0 < k)
    omega
  have hn_eq : (n / k) * k + n % k = n := by
    rw [mul_comm]
    exact Nat.div_add_mod n k
  rw [Real.norm_eq_abs]
  simpa only [hn_eq] using hbdd (n / k) (n % k) hj_le

/-- Regularization via `φ v + ε` and Kolmogorov's SLLN produce a measurable event `Ω_γ` of
probability exceeding `1 - γ` and an index `N` on which the pulsed product decays exponentially. -/
private lemma exists_slln_modulus_event
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → ℝ} {L M γ : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hL : 1 ≤ L) (hξ : IsBoundedIID μ ξ)
    (φ : ℝ → ℝ) (hφ_meas : Measurable φ)
    (hφ_bounds : ∀ v, |v| ≤ 1 → 0 ≤ φ v ∧ φ v ≤ M)
    (hφ_pos_ae : ∀ᵐ ω ∂μ, 0 < φ (ξ 1 ω))
    (hφ_int : Integrable (fun ω ↦ Real.log (φ (ξ 1 ω))) μ)
    (hlog : -(∫ ω, Real.log (φ (ξ 1 ω)) ∂μ) > ((k : ℝ) - 1) * Real.log L)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ ε > 0, ∃ lam_bar > 0, ∃ N : ℕ, ∃ Ω_γ : Set Ω,
      MeasurableSet Ω_γ ∧ 1 - γ < μ.real Ω_γ ∧
      ∀ ω ∈ Ω_γ, ∀ m, N + 1 ≤ m →
        L ^ ((k - 1) * m) * ∏ i ∈ Finset.Icc 1 m, (φ (ξ (i * k) ω) + ε) ≤
          Real.exp (-lam_bar * (m : ℝ)) := by
  -- Step 1: Choose `ε > 0` by Dominated Convergence so `ψ v = φ v + ε` preserves the log bound.
  let seq : ℕ → ℝ := fun r ↦ 1 / ((r : ℝ) + 1)
  have hseq_pos : ∀ r : ℕ, 0 < seq r := fun r ↦ by
    dsimp only [seq]; positivity
  have hseq_le : ∀ r : ℕ, seq r ≤ 1 := fun r ↦ by
    dsimp only [seq]
    rw [div_le_one (by positivity)]
    linarith
  have hseq_tendsto : Tendsto seq atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hdom_int : Integrable (fun ω ↦ |Real.log (φ (ξ 1 ω))| + |Real.log (M + 1)|) μ :=
    hφ_int.abs.add (integrable_const _)
  have hint_conv : Tendsto (fun r : ℕ ↦ ∫ ω, Real.log (φ (ξ 1 ω) + seq r) ∂μ) atTop
      (𝓝 (∫ ω, Real.log (φ (ξ 1 ω)) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ |Real.log (φ (ξ 1 ω))| + |Real.log (M + 1)|) ?_ hdom_int ?_ ?_
    · intro r
      exact (Real.measurable_log.comp
        ((hφ_meas.comp (hξ.measurable le_rfl)).add measurable_const)).aestronglyMeasurable
    · intro r
      filter_upwards [hφ_pos_ae] with ω hωpos
      have hhi_val : φ (ξ 1 ω) + seq r ≤ M + 1 :=
        add_le_add (hφ_bounds (ξ 1 ω) (hξ.abs_le_one le_rfl ω)).2 (hseq_le r)
      have hlo : Real.log (φ (ξ 1 ω)) ≤ Real.log (φ (ξ 1 ω) + seq r) :=
        Real.log_le_log hωpos (by linarith [hseq_pos r])
      have hhi : Real.log (φ (ξ 1 ω) + seq r) ≤ Real.log (M + 1) :=
        Real.log_le_log (by linarith [hseq_pos r]) hhi_val
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · linarith [neg_abs_le (Real.log (φ (ξ 1 ω))), abs_nonneg (Real.log (M + 1))]
      · linarith [le_abs_self (Real.log (M + 1)), abs_nonneg (Real.log (φ (ξ 1 ω)))]
    · filter_upwards [hφ_pos_ae] with ω hωpos
      have hadd : Tendsto (fun r : ℕ ↦ φ (ξ 1 ω) + seq r) atTop (𝓝 (φ (ξ 1 ω))) := by
        simpa [add_zero] using hseq_tendsto.const_add (φ (ξ 1 ω))
      exact (Real.continuousAt_log hωpos.ne').tendsto.comp hadd
  have hlt : ∫ ω, Real.log (φ (ξ 1 ω)) ∂μ < -(((k : ℝ) - 1) * Real.log L) := by linarith
  obtain ⟨r, hr⟩ := (hint_conv.eventually (gt_mem_nhds hlt)).exists
  let ε : ℝ := seq r
  have hε_pos : 0 < ε := hseq_pos r
  let ψ : ℝ → ℝ := fun v ↦ φ v + ε
  have hψ_meas : Measurable ψ := hφ_meas.add measurable_const
  have hψ_lo : ∀ v, |v| ≤ 1 → ε ≤ ψ v := fun v hv ↦ by
    dsimp only [ψ]; linarith [(hφ_bounds v hv).1]
  have hψ_hi : ∀ v, |v| ≤ 1 → ψ v ≤ M + ε := fun v hv ↦ by
    dsimp only [ψ]; linarith [(hφ_bounds v hv).2]
  have hψ_pos : ∀ v, |v| ≤ 1 → 0 < ψ v := fun v hv ↦ lt_of_lt_of_le hε_pos (hψ_lo v hv)
  -- Step 2: Apply Kolmogorov's SLLN to `i ↦ Real.log (ψ (ξ (i * k) ω))`.
  let lam : ℝ := -(∫ ω, Real.log (ψ (ξ 1 ω)) ∂μ)
  have hlam_gt : lam > ((k : ℝ) - 1) * Real.log L := by
    dsimp only [lam, ψ, ε]; linarith
  let lam_bar : ℝ := (lam - ((k : ℝ) - 1) * Real.log L) / 2
  have hlam_bar_pos : 0 < lam_bar := by dsimp only [lam_bar]; linarith
  let v : ℕ → Ω → ℝ := fun i ω ↦ Real.log (ψ (ξ (i * k) ω))
  have hξk : IsBoundedIID μ (fun n ↦ ξ (n * k)) := hξ.subseq_mul hk
  have hf_meas : Measurable (fun x : ℝ ↦ Real.log (ψ x)) := Real.measurable_log.comp hψ_meas
  have hv_int : Integrable (v 1) μ := by
    refine Integrable.of_bound (hf_meas.comp (hξk.measurable le_rfl)).aestronglyMeasurable
      (max |Real.log ε| |Real.log (M + ε)|) (Eventually.of_forall fun ω ↦ ?_)
    have hξ1 : |ξ (1 * k) ω| ≤ 1 := hξk.abs_le_one le_rfl ω
    have hlo : Real.log ε ≤ v 1 ω := Real.log_le_log hε_pos (hψ_lo _ hξ1)
    have hhi : v 1 ω ≤ Real.log (M + ε) := Real.log_le_log (hψ_pos _ hξ1) (hψ_hi _ hξ1)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · exact le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le _) hlo)
    · exact le_trans hhi (le_trans (le_abs_self _) (le_max_right _ _))
  have hv_indep : Pairwise ((· ⟂ᵢ[μ] ·) on (fun n ↦ v (n + 1))) :=
    fun _ _ hij ↦ (hξk.indepFun hij).comp hf_meas hf_meas
  have hv_ident : ∀ n, 1 ≤ n → IdentDistrib (v n) (v 1) μ μ :=
    fun n hn ↦ (hξk.identDistrib hn).comp hf_meas
  have hv_mean : ∫ ω, v 1 ω ∂μ = -lam := by
    have hid : IdentDistrib (v 1) (fun ω ↦ Real.log (ψ (ξ 1 ω))) μ μ :=
      (hξ.identDistrib (by omega : 1 ≤ 1 * k)).comp hf_meas
    rw [hid.integral_eq]
    dsimp only [lam]
    ring
  have hslln : ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ ↦ (∑ i ∈ Finset.Icc 1 m, v i ω) / (m : ℝ)) atTop
      (𝓝 (-lam)) := by
    simpa only [hv_mean] using kolmogorov_slln v hv_int hv_indep hv_ident
  -- Step 3: Build increasing measurable events `A N` and pick `N` with `1 - γ < μ.real (A N)`.
  let A : ℕ → Set Ω := fun N ↦
    {ω : Ω | ∀ m, N + 1 ≤ m →
      ∑ i ∈ Finset.Icc 1 m, v i ω ≤ (-lam + lam_bar) * (m : ℝ)}
  have hA_meas : ∀ N, MeasurableSet (A N) := by
    intro N
    have hAeq : A N = ⋂ m : ℕ, ⋂ (_ : N + 1 ≤ m),
        {ω : Ω | ∑ i ∈ Finset.Icc 1 m, v i ω ≤ (-lam + lam_bar) * (m : ℝ)} := by
      ext ω; simp [A]
    rw [hAeq]
    refine MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦ ?_
    have hsum_meas : Measurable (fun ω ↦ ∑ i ∈ Finset.Icc 1 m, v i ω) :=
      Finset.measurable_sum _ fun i hi ↦
        hf_meas.comp (hξk.measurable (Finset.mem_Icc.mp hi).1)
    exact measurableSet_le hsum_meas measurable_const
  have hA_mono : Monotone A := fun N₁ N₂ hN ω hω m hm ↦ hω m (by omega)
  have hUnion_ae : ∀ᵐ ω ∂μ, ω ∈ ⋃ N : ℕ, A N := by
    filter_upwards [hslln] with ω hω
    have hlt' : -lam < -lam + lam_bar := by linarith
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hω.eventually (gt_mem_nhds hlt'))
    refine Set.mem_iUnion.mpr ⟨N₀, fun m hm ↦ ?_⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv_le : (∑ i ∈ Finset.Icc 1 m, v i ω) / (m : ℝ) ≤ -lam + lam_bar :=
      (hN₀ m (by omega)).le
    exact (div_le_iff₀ hm_pos).mp hdiv_le
  have hUnion_meas : μ (⋃ N : ℕ, A N) = 1 := by
    have hcompl : μ (⋃ N : ℕ, A N)ᶜ = 0 := ae_iff.mp hUnion_ae
    have h1 := measure_compl (MeasurableSet.iUnion hA_meas) (measure_ne_top μ _)
    rw [measure_univ] at h1
    rw [h1] at hcompl
    exact prob_le_one.antisymm (tsub_eq_zero_iff_le.mp hcompl)
  have htend : Tendsto (fun N ↦ μ (A N)) atTop (𝓝 1) := by
    rw [← hUnion_meas]
    exact tendsto_measure_iUnion_atTop hA_mono
  have htend_real : Tendsto (fun N ↦ μ.real (A N)) atTop (𝓝 1) := by
    have h := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp htend
    simpa only [Function.comp_def, Measure.real, ENNReal.toReal_one] using h
  obtain ⟨N, hN⟩ := (htend_real.eventually (lt_mem_nhds (by linarith [hγ.1] : 1 - γ < 1))).exists
  refine ⟨ε, hε_pos, lam_bar, hlam_bar_pos, N, A N, hA_meas N, hN, ?_⟩
  intro ω hω m hm
  have hsum_le : ∑ i ∈ Finset.Icc 1 m, v i ω ≤ (-lam + lam_bar) * (m : ℝ) := hω m hm
  have hprod_eq : ∏ i ∈ Finset.Icc 1 m, ψ (ξ (i * k) ω) =
      Real.exp (∑ i ∈ Finset.Icc 1 m, v i ω) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    exact (Real.exp_log (hψ_pos _ (hξk.abs_le_one hi1 ω))).symm
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hLpow : L ^ ((k - 1) * m) = Real.exp ((((k - 1) * m : ℕ) : ℝ) * Real.log L) := by
    rw [Real.exp_nat_mul, Real.exp_log hL_pos]
  rw [show (∏ i ∈ Finset.Icc 1 m, (φ (ξ (i * k) ω) + ε)) =
    ∏ i ∈ Finset.Icc 1 m, ψ (ξ (i * k) ω) from rfl, hprod_eq, hLpow, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk, Nat.cast_one]
  have hexp_eq : (((k - 1) * m : ℕ) : ℝ) * Real.log L + (-lam + lam_bar) * (m : ℝ) =
      -lam_bar * (m : ℝ) := by
    push_cast [Nat.cast_mul]
    rw [hk_cast]
    dsimp only [lam_bar]
    ring
  linarith

/-! ### Core Local and Global Stabilization Engines -/

/-- Local stochastic stabilization under a measurable nonnegative random modulus `φ` whose
logarithmic expectation satisfies `-𝔼[ln φ(ξ₁)] > (k - 1) ln L`. -/
theorem pulsedControl_local_stab_of_nonneg_modulus
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : ℝ → ℝ} {G : ℝ → ℝ → ℝ → ℝ → ℝ} {ξ : ℕ → Ω → ℝ}
    {u₀ L u₁ M α l γ : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hg : LocalLipAtZero g u₀ L) (hξ : IsBoundedIID μ ξ)
    (hu₁_pos : 0 < u₁) (hu₁_le : u₁ ≤ u₀)
    (φ : ℝ → ℝ) (hφ_meas : Measurable φ)
    (hφ_bounds : ∀ v, |v| ≤ 1 → 0 ≤ φ v ∧ φ v ≤ M)
    (hG_bound : ∀ z v, |v| ≤ 1 → |z| ≤ u₁ → |G z α l v| ≤ φ v * |z|)
    (hφ_pos_ae : ∀ᵐ ω ∂μ, 0 < φ (ξ 1 ω))
    (hφ_int : Integrable (fun ω ↦ Real.log (φ (ξ 1 ω))) μ)
    (hlog : -(∫ ω, Real.log (φ (ξ 1 ω)) ∂μ) > ((k : ℝ) - 1) * Real.log L)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ δ₀ > 0, ∃ Ω_γ, MeasurableSet Ω_γ ∧ 1 - γ < μ.real Ω_γ ∧
      ∀ z, IsPulsedControlSol g G k α l ξ z → (∀ ω, |z 0 ω| ≤ δ₀) →
        ∀ ω ∈ Ω_γ, Tendsto (fun n ↦ z n ω) atTop (𝓝 0) := by
  obtain ⟨ε, hε_pos, lam_bar, hlam_bar_pos, N, Ω_γ, hΩ_meas, hΩ_prob, hΩ_decay⟩ :=
    exists_slln_modulus_event hk hg.one_le_L hξ φ hφ_meas hφ_bounds hφ_pos_ae hφ_int hlog hγ
  let ψ : ℝ → ℝ := fun v ↦ φ v + ε
  let Mbar : ℝ := max 1 (M + ε)
  have hMbar_ge_one : 1 ≤ Mbar := le_max_left _ _
  have hψ_nonneg : ∀ v, |v| ≤ 1 → 0 ≤ ψ v := fun v hv ↦ by
    dsimp only [ψ]; linarith [(hφ_bounds v hv).1]
  have hψ_le_Mbar : ∀ v, |v| ≤ 1 → ψ v ≤ Mbar := fun v hv ↦
    le_trans (by dsimp only [ψ]; linarith [(hφ_bounds v hv).2]) (le_max_right _ _)
  let B : ℝ := Mbar * L ^ (k - 1)
  have hL_pow_ge_one : 1 ≤ L ^ (k - 1) := one_le_pow₀ hg.one_le_L
  have hB_ge_Lpow : L ^ (k - 1) ≤ B := by
    dsimp only [B]
    nlinarith
  have hB_ge_one : 1 ≤ B := le_trans hL_pow_ge_one hB_ge_Lpow
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge_one
  let N₁ : ℕ := N + 1
  let δ₀ : ℝ := u₁ / B ^ N₁
  have hδ₀_pos : 0 < δ₀ := div_pos hu₁_pos (pow_pos hB_pos N₁)
  refine ⟨δ₀, hδ₀_pos, Ω_γ, hΩ_meas, hΩ_prob, ?_⟩
  intro z hz hz₀ ω hω
  have hG_ψ : ∀ x v, |v| ≤ 1 → |x| ≤ u₁ → |G x α l v| ≤ ψ v * |x| := fun x v hv hx ↦
    (hG_bound x v hv hx).trans (mul_le_mul_of_nonneg_right
      (by dsimp only [ψ]; linarith) (abs_nonneg x))
  have hLpow_δ₀ : L ^ (k - 1) * |z 0 ω| ≤ u₁ := by
    have hBN₁ : L ^ (k - 1) ≤ B ^ N₁ :=
      hB_ge_Lpow.trans (le_self_pow₀ hB_ge_one (Nat.succ_ne_zero N))
    calc L ^ (k - 1) * |z 0 ω|
        ≤ B ^ N₁ * δ₀ := mul_le_mul hBN₁ (hz₀ ω) (abs_nonneg _) (pow_nonneg hB_pos.le N₁)
      _ = u₁ := mul_div_cancel₀ u₁ (pow_pos hB_pos N₁).ne'
  -- Block induction over `m`: maintain both the exact product bound and the `u₁` confinement.
  have hblock : ∀ m : ℕ,
      |z (m * k) ω| ≤ L ^ ((k - 1) * m) * (∏ i ∈ Finset.Icc 1 m, ψ (ξ (i * k) ω)) * |z 0 ω| ∧
      L ^ (k - 1) * |z (m * k) ω| ≤ u₁ ∧
      ∀ j, j ≤ k - 1 → |z (m * k + j) ω| ≤ L ^ j * |z (m * k) ω| := by
    -- Helper proving the inner `j`-loop given `L ^ (k - 1) * |z (m * k) ω| ≤ u₁`.
    have hinner : ∀ m : ℕ, L ^ (k - 1) * |z (m * k) ω| ≤ u₁ →
        ∀ j, j ≤ k - 1 → |z (m * k + j) ω| ≤ L ^ j * |z (m * k) ω| := by
      intro m hmu j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have hj' : j ≤ k - 1 := Nat.le_of_succ_le hj
        have hprev := ih hj'
        have hprev_le_u₁ : |z (m * k + j) ω| ≤ u₁ := by
          calc |z (m * k + j) ω|
              ≤ L ^ j * |z (m * k) ω| := hprev
            _ ≤ L ^ (k - 1) * |z (m * k) ω| :=
                mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hg.one_le_L hj') (abs_nonneg _)
            _ ≤ u₁ := hmu
        have hstep : z (m * k + j + 1) ω = g (z (m * k + j) ω) :=
          hz.step_not_dvd (not_dvd_mul_add_succ (by omega)) ω
        calc |z (m * k + (j + 1)) ω|
            = |g (z (m * k + j) ω)| := by rw [← Nat.add_assoc, hstep]
          _ ≤ L * |z (m * k + j) ω| := hg.bound (hprev_le_u₁.trans hu₁_le)
          _ ≤ L * (L ^ j * |z (m * k) ω|) := mul_le_mul_of_nonneg_left hprev hg.L_pos.le
          _ = L ^ (j + 1) * |z (m * k) ω| := by rw [pow_succ']; ring
    intro m
    induction m with
    | zero =>
      refine ⟨by simp, by simpa using hLpow_δ₀, hinner 0 (by simpa using hLpow_δ₀)⟩
    | succ m ih =>
      rcases ih with ⟨hprod_m, hmu_m, hinner_m⟩
      have hpre_bound : |z (m * k + (k - 1)) ω| ≤ L ^ (k - 1) * |z (m * k) ω| :=
        hinner_m (k - 1) le_rfl
      have hpre_le_u₁ : |z (m * k + (k - 1)) ω| ≤ u₁ := hpre_bound.trans hmu_m
      have hξ_step : |ξ ((m + 1) * k) ω| ≤ 1 :=
        hξ.abs_le_one (Nat.mul_pos (Nat.succ_pos m) hk) ω
      have hprod_succ : |z ((m + 1) * k) ω| ≤
          L ^ ((k - 1) * (m + 1)) * (∏ i ∈ Finset.Icc 1 (m + 1), ψ (ξ (i * k) ω)) * |z 0 ω| := by
        calc |z ((m + 1) * k) ω|
            = |G (z (m * k + (k - 1)) ω) α l (ξ ((m + 1) * k) ω)| := by
              rw [hz.step_block_end hk m ω]
          _ ≤ ψ (ξ ((m + 1) * k) ω) * |z (m * k + (k - 1)) ω| :=
              hG_ψ _ _ hξ_step hpre_le_u₁
          _ ≤ ψ (ξ ((m + 1) * k) ω) * (L ^ (k - 1) * |z (m * k) ω|) :=
              mul_le_mul_of_nonneg_left hpre_bound (hψ_nonneg _ hξ_step)
          _ ≤ ψ (ξ ((m + 1) * k) ω) * (L ^ (k - 1) *
              (L ^ ((k - 1) * m) * (∏ i ∈ Finset.Icc 1 m, ψ (ξ (i * k) ω)) * |z 0 ω|)) := by
              refine mul_le_mul_of_nonneg_left ?_ (hψ_nonneg _ hξ_step)
              exact mul_le_mul_of_nonneg_left hprod_m (pow_nonneg hg.L_pos.le _)
          _ = L ^ ((k - 1) * (m + 1)) *
              (∏ i ∈ Finset.Icc 1 (m + 1), ψ (ξ (i * k) ω)) * |z 0 ω| := by
              rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)),
                Nat.mul_succ, pow_add]
              ring
      have hmu_succ : L ^ (k - 1) * |z ((m + 1) * k) ω| ≤ u₁ := by
        by_cases hm_lt : m + 1 < N₁
        · have hprod_B : L ^ ((k - 1) * (m + 1)) *
              (∏ i ∈ Finset.Icc 1 (m + 1), ψ (ξ (i * k) ω)) ≤ B ^ (m + 1) := by
            have hprod_Mbar : ∏ i ∈ Finset.Icc 1 (m + 1), ψ (ξ (i * k) ω) ≤ Mbar ^ (m + 1) := by
              calc ∏ i ∈ Finset.Icc 1 (m + 1), ψ (ξ (i * k) ω)
                  ≤ ∏ _i ∈ Finset.Icc 1 (m + 1), Mbar := by
                    refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) (fun i hi ↦ ?_)
                    · exact hψ_nonneg _ (hξ.abs_le_one
                        (Nat.mul_pos (Finset.mem_Icc.mp hi).1 hk) ω)
                    · exact hψ_le_Mbar _ (hξ.abs_le_one
                        (Nat.mul_pos (Finset.mem_Icc.mp hi).1 hk) ω)
                _ = Mbar ^ (m + 1) := by simp
            calc L ^ ((k - 1) * (m + 1)) * (∏ i ∈ Finset.Icc 1 (m + 1), ψ (ξ (i * k) ω))
                ≤ L ^ ((k - 1) * (m + 1)) * Mbar ^ (m + 1) :=
                  mul_le_mul_of_nonneg_left hprod_Mbar (pow_nonneg hg.L_pos.le _)
              _ = B ^ (m + 1) := by dsimp only [B]; rw [mul_pow, pow_mul]; ring
          have hB_step : L ^ (k - 1) * B ^ (m + 1) ≤ B ^ N₁ := by
            calc L ^ (k - 1) * B ^ (m + 1)
                ≤ B * B ^ (m + 1) := mul_le_mul_of_nonneg_right hB_ge_Lpow (pow_nonneg hB_pos.le _)
              _ = B ^ (m + 2) := by rw [← pow_succ']
              _ ≤ B ^ N₁ := pow_le_pow_right₀ hB_ge_one (by omega)
          calc L ^ (k - 1) * |z ((m + 1) * k) ω|
              ≤ L ^ (k - 1) * (B ^ (m + 1) * |z 0 ω|) := by
                refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hg.L_pos.le _)
                exact hprod_succ.trans (mul_le_mul_of_nonneg_right hprod_B (abs_nonneg _))
            _ = (L ^ (k - 1) * B ^ (m + 1)) * |z 0 ω| := by ring
            _ ≤ B ^ N₁ * δ₀ :=
                mul_le_mul hB_step (hz₀ ω) (abs_nonneg _) (pow_nonneg hB_pos.le _)
            _ = u₁ := mul_div_cancel₀ u₁ (pow_pos hB_pos N₁).ne'
        · have hm_ge : N + 1 ≤ m + 1 := by omega
          have hdec := hΩ_decay ω hω (m + 1) hm_ge
          have hexp_le : Real.exp (-lam_bar * ((m + 1 : ℕ) : ℝ)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (m + 1)])
          have hzm_le : |z ((m + 1) * k) ω| ≤ |z 0 ω| := by
            calc |z ((m + 1) * k) ω|
                ≤ Real.exp (-lam_bar * ((m + 1 : ℕ) : ℝ)) * |z 0 ω| :=
                  hprod_succ.trans (mul_le_mul_of_nonneg_right hdec (abs_nonneg _))
              _ ≤ 1 * |z 0 ω| := mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)
              _ = |z 0 ω| := one_mul _
          exact (mul_le_mul_of_nonneg_left hzm_le (pow_nonneg hg.L_pos.le _)).trans hLpow_δ₀
      exact ⟨hprod_succ, hmu_succ, hinner (m + 1) hmu_succ⟩
  -- Conclude convergence to `0` from the exponential bound for `m ≥ N₁`.
  refine tendsto_zero_of_exp_block_bound N₁ (L ^ (k - 1) * |z 0 ω|) hk hlam_bar_pos
    fun m hm j hj ↦ ?_
  rcases hblock m with ⟨hprod, -, hinner⟩
  calc |z (m * k + j) ω|
      ≤ L ^ j * |z (m * k) ω| := hinner j hj
    _ ≤ L ^ (k - 1) * |z (m * k) ω| :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hg.one_le_L hj) (abs_nonneg _)
    _ ≤ L ^ (k - 1) * (Real.exp (-lam_bar * (m : ℝ)) * |z 0 ω|) :=
        mul_le_mul_of_nonneg_left
          (hprod.trans (mul_le_mul_of_nonneg_right (hΩ_decay ω hω m hm) (abs_nonneg _)))
          (pow_nonneg hg.L_pos.le _)
    _ = L ^ (k - 1) * |z 0 ω| * Real.exp (-lam_bar * (m : ℝ)) := by ring

/-- Deterministic sure local stabilization when the uniform pulsed contraction factor satisfies
`M * L ^ (k - 1) < 1`. -/
theorem pulsedControl_sure_stab_of_bound
    {Ω : Type*} {g : ℝ → ℝ} {G : ℝ → ℝ → ℝ → ℝ → ℝ} {ξ z : ℕ → Ω → ℝ}
    {u₀ L u₁ M α l : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hg : LocalLipAtZero g u₀ L)
    (hu₁_pos : 0 < u₁) (hu₁_le : u₁ ≤ u₀) (hM : 0 ≤ M)
    (hML : M * L ^ (k - 1) < 1)
    (hξ : ∀ n ω, 1 ≤ n → |ξ n ω| ≤ 1)
    (hG_bound : ∀ z v, |v| ≤ 1 → |z| ≤ u₁ → |G z α l v| ≤ M * |z|)
    (hz : IsPulsedControlSol g G k α l ξ z)
    (hz₀ : ∀ ω, |z 0 ω| ≤ u₁ / L ^ (k - 1)) :
    ∀ ω, Tendsto (fun n ↦ z n ω) atTop (𝓝 0) := by
  intro ω
  let q : ℝ := M * L ^ (k - 1)
  have hq0 : 0 ≤ q := mul_nonneg hM (pow_nonneg hg.L_pos.le _)
  have hLpow_pos : 0 < L ^ (k - 1) := pow_pos hg.L_pos _
  have hblock : ∀ m : ℕ,
      |z (m * k) ω| ≤ q ^ m * (u₁ / L ^ (k - 1)) ∧
      ∀ j, j ≤ k - 1 → |z (m * k + j) ω| ≤ q ^ m * u₁ := by
    have hinner : ∀ m : ℕ, |z (m * k) ω| ≤ q ^ m * (u₁ / L ^ (k - 1)) →
        ∀ j, j ≤ k - 1 → |z (m * k + j) ω| ≤ L ^ j * |z (m * k) ω| ∧
          |z (m * k + j) ω| ≤ q ^ m * u₁ := by
      intro m hm j hj
      induction j with
      | zero =>
        refine ⟨by simp, ?_⟩
        calc |z (m * k + 0) ω|
            = |z (m * k) ω| := by simp
          _ ≤ q ^ m * (u₁ / L ^ (k - 1)) := hm
          _ ≤ q ^ m * u₁ := mul_le_mul_of_nonneg_left
              (div_le_self hu₁_pos.le (one_le_pow₀ hg.one_le_L)) (pow_nonneg hq0 m)
      | succ j ih =>
        have hj' : j ≤ k - 1 := Nat.le_of_succ_le hj
        rcases ih hj' with ⟨hpow_j, hq_j⟩
        have hprev_le_u₁ : |z (m * k + j) ω| ≤ u₁ :=
          hq_j.trans (mul_le_of_le_one_left hu₁_pos.le (pow_le_one₀ hq0 hML.le))
        have hstep : z (m * k + j + 1) ω = g (z (m * k + j) ω) :=
          hz.step_not_dvd (not_dvd_mul_add_succ (by omega)) ω
        have hpow_succ : |z (m * k + (j + 1)) ω| ≤ L ^ (j + 1) * |z (m * k) ω| := by
          calc |z (m * k + (j + 1)) ω|
              = |g (z (m * k + j) ω)| := by rw [← Nat.add_assoc, hstep]
            _ ≤ L * |z (m * k + j) ω| := hg.bound (hprev_le_u₁.trans hu₁_le)
            _ ≤ L * (L ^ j * |z (m * k) ω|) := mul_le_mul_of_nonneg_left hpow_j hg.L_pos.le
            _ = L ^ (j + 1) * |z (m * k) ω| := by rw [pow_succ']; ring
        refine ⟨hpow_succ, ?_⟩
        calc |z (m * k + (j + 1)) ω|
            ≤ L ^ (k - 1) * |z (m * k) ω| :=
              hpow_succ.trans (mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ hg.one_le_L hj) (abs_nonneg _))
          _ ≤ L ^ (k - 1) * (q ^ m * (u₁ / L ^ (k - 1))) :=
              mul_le_mul_of_nonneg_left hm hLpow_pos.le
          _ = q ^ m * u₁ := by field_simp [hLpow_pos.ne']
    intro m
    induction m with
    | zero =>
      have h0 : |z (0 * k) ω| ≤ q ^ 0 * (u₁ / L ^ (k - 1)) := by simpa using hz₀ ω
      exact ⟨h0, fun j hj ↦ (hinner 0 h0 j hj).2⟩
    | succ m ih =>
      rcases ih with ⟨hm_le, hinner_m⟩
      have hpre_q : |z (m * k + (k - 1)) ω| ≤ q ^ m * u₁ := hinner_m (k - 1) le_rfl
      have hpre_u₁ : |z (m * k + (k - 1)) ω| ≤ u₁ :=
        hpre_q.trans (mul_le_of_le_one_left hu₁_pos.le (pow_le_one₀ hq0 hML.le))
      have hsucc : |z ((m + 1) * k) ω| ≤ q ^ (m + 1) * (u₁ / L ^ (k - 1)) := by
        calc |z ((m + 1) * k) ω|
            = |G (z (m * k + (k - 1)) ω) α l (ξ ((m + 1) * k) ω)| := by
              rw [hz.step_block_end hk m ω]
          _ ≤ M * |z (m * k + (k - 1)) ω| :=
              hG_bound _ _ (hξ _ ω (Nat.mul_pos (Nat.succ_pos m) hk)) hpre_u₁
          _ ≤ M * (q ^ m * u₁) := mul_le_mul_of_nonneg_left hpre_q hM
          _ = q ^ (m + 1) * (u₁ / L ^ (k - 1)) := by
              rw [pow_succ']
              dsimp only [q]
              field_simp [hLpow_pos.ne']
      exact ⟨hsucc, fun j hj ↦ (hinner (m + 1) hsucc j hj).2⟩
  refine tendsto_zero_of_pow_block_bound u₁ hk hq0 hML fun m j hj ↦ ?_
  simpa only [mul_comm] using (hblock m).2 j hj

/-- Global stochastic stabilization under global Lipschitz/multiplicative bounds for any initial
condition `z 0`. -/
theorem pulsedControl_global_stab_of_nonneg_modulus
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : ℝ → ℝ} {G : ℝ → ℝ → ℝ → ℝ → ℝ} {ξ : ℕ → Ω → ℝ}
    {L M α l γ : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hL : 1 ≤ L) (hg : ∀ z, |g z| ≤ L * |z|)
    (hξ : IsBoundedIID μ ξ)
    (φ : ℝ → ℝ) (hφ_meas : Measurable φ)
    (hφ_bounds : ∀ v, |v| ≤ 1 → 0 ≤ φ v ∧ φ v ≤ M)
    (hG_bound : ∀ z v, |v| ≤ 1 → |G z α l v| ≤ φ v * |z|)
    (hφ_pos_ae : ∀ᵐ ω ∂μ, 0 < φ (ξ 1 ω))
    (hφ_int : Integrable (fun ω ↦ Real.log (φ (ξ 1 ω))) μ)
    (hlog : -(∫ ω, Real.log (φ (ξ 1 ω)) ∂μ) > ((k : ℝ) - 1) * Real.log L)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ Ω_γ, MeasurableSet Ω_γ ∧ 1 - γ < μ.real Ω_γ ∧
      ∀ z, IsPulsedControlSol g G k α l ξ z →
        ∀ ω ∈ Ω_γ, Tendsto (fun n ↦ z n ω) atTop (𝓝 0) := by
  obtain ⟨ε, hε_pos, lam_bar, hlam_bar_pos, N, Ω_γ, hΩ_meas, hΩ_prob, hΩ_decay⟩ :=
    exists_slln_modulus_event hk hL hξ φ hφ_meas hφ_bounds hφ_pos_ae hφ_int hlog hγ
  let ψ : ℝ → ℝ := fun v ↦ φ v + ε
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hψ_nonneg : ∀ v, |v| ≤ 1 → 0 ≤ ψ v := fun v hv ↦ by
    dsimp only [ψ]; linarith [(hφ_bounds v hv).1]
  refine ⟨Ω_γ, hΩ_meas, hΩ_prob, ?_⟩
  intro z hz ω hω
  have hG_ψ : ∀ x v, |v| ≤ 1 → |G x α l v| ≤ ψ v * |x| := fun x v hv ↦
    (hG_bound x v hv).trans (mul_le_mul_of_nonneg_right
      (by dsimp only [ψ]; linarith) (abs_nonneg x))
  have hinner := fun m ↦ global_inner_bound hL_pos.le hg hz m ω
  have hprod : ∀ m : ℕ,
      |z (m * k) ω| ≤ L ^ ((k - 1) * m) * (∏ i ∈ Finset.Icc 1 m, ψ (ξ (i * k) ω)) * |z 0 ω| := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hξ_step : |ξ ((m + 1) * k) ω| ≤ 1 :=
        hξ.abs_le_one (Nat.mul_pos (Nat.succ_pos m) hk) ω
      calc |z ((m + 1) * k) ω|
          = |G (z (m * k + (k - 1)) ω) α l (ξ ((m + 1) * k) ω)| := by
            rw [hz.step_block_end hk m ω]
        _ ≤ ψ (ξ ((m + 1) * k) ω) * |z (m * k + (k - 1)) ω| := hG_ψ _ _ hξ_step
        _ ≤ ψ (ξ ((m + 1) * k) ω) * (L ^ (k - 1) * |z (m * k) ω|) :=
            mul_le_mul_of_nonneg_left (hinner m (k - 1) le_rfl) (hψ_nonneg _ hξ_step)
        _ ≤ ψ (ξ ((m + 1) * k) ω) * (L ^ (k - 1) *
            (L ^ ((k - 1) * m) * (∏ i ∈ Finset.Icc 1 m, ψ (ξ (i * k) ω)) * |z 0 ω|)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left ih (pow_nonneg hL_pos.le _)) (hψ_nonneg _ hξ_step)
        _ = L ^ ((k - 1) * (m + 1)) *
            (∏ i ∈ Finset.Icc 1 (m + 1), ψ (ξ (i * k) ω)) * |z 0 ω| := by
            rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)),
              Nat.mul_succ, pow_add]
            ring
  refine tendsto_zero_of_exp_block_bound (N + 1) (L ^ (k - 1) * |z 0 ω|) hk hlam_bar_pos
    fun m hm j hj ↦ ?_
  calc |z (m * k + j) ω|
      ≤ L ^ j * |z (m * k) ω| := hinner m j hj
    _ ≤ L ^ (k - 1) * |z (m * k) ω| :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL hj) (abs_nonneg _)
    _ ≤ L ^ (k - 1) * (Real.exp (-lam_bar * (m : ℝ)) * |z 0 ω|) :=
        mul_le_mul_of_nonneg_left
          ((hprod m).trans (mul_le_mul_of_nonneg_right (hΩ_decay ω hω m hm) (abs_nonneg _)))
          (pow_nonneg hL_pos.le _)
    _ = L ^ (k - 1) * |z 0 ω| * Real.exp (-lam_bar * (m : ℝ)) := by ring

/-- Global sure stabilization under global Lipschitz/multiplicative bounds when
`M * L ^ (k - 1) < 1`, holding for every sample path and every initial condition. -/
theorem pulsedControl_global_sure_stab_of_bound
    {Ω : Type*} {g : ℝ → ℝ} {G : ℝ → ℝ → ℝ → ℝ → ℝ} {ξ z : ℕ → Ω → ℝ}
    {L M α l : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hL : 1 ≤ L) (hg : ∀ z, |g z| ≤ L * |z|)
    (hM : 0 ≤ M) (hML : M * L ^ (k - 1) < 1)
    (hξ : ∀ n ω, 1 ≤ n → |ξ n ω| ≤ 1)
    (hG_bound : ∀ z v, |v| ≤ 1 → |G z α l v| ≤ M * |z|)
    (hz : IsPulsedControlSol g G k α l ξ z) :
    ∀ ω, Tendsto (fun n ↦ z n ω) atTop (𝓝 0) := by
  intro ω
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  let q : ℝ := M * L ^ (k - 1)
  have hq0 : 0 ≤ q := mul_nonneg hM (pow_nonneg hL_pos.le _)
  have hinner := fun m ↦ global_inner_bound hL_pos.le hg hz m ω
  have hprod : ∀ m : ℕ, |z (m * k) ω| ≤ q ^ m * |z 0 ω| := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc |z ((m + 1) * k) ω|
          = |G (z (m * k + (k - 1)) ω) α l (ξ ((m + 1) * k) ω)| := by
            rw [hz.step_block_end hk m ω]
        _ ≤ M * |z (m * k + (k - 1)) ω| :=
            hG_bound _ _ (hξ _ ω (Nat.mul_pos (Nat.succ_pos m) hk))
        _ ≤ M * (L ^ (k - 1) * |z (m * k) ω|) :=
            mul_le_mul_of_nonneg_left (hinner m (k - 1) le_rfl) hM
        _ = q * |z (m * k) ω| := by dsimp only [q]; ring
        _ ≤ q * (q ^ m * |z 0 ω|) := mul_le_mul_of_nonneg_left ih hq0
        _ = q ^ (m + 1) * |z 0 ω| := by rw [pow_succ']; ring
  refine tendsto_zero_of_pow_block_bound (L ^ (k - 1) * |z 0 ω|) hk hq0 hML fun m j hj ↦ ?_
  calc |z (m * k + j) ω|
      ≤ L ^ j * |z (m * k) ω| := hinner m j hj
    _ ≤ L ^ (k - 1) * |z (m * k) ω| :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL hj) (abs_nonneg _)
    _ ≤ L ^ (k - 1) * (q ^ m * |z 0 ω|) :=
        mul_le_mul_of_nonneg_left (hprod m) (pow_nonneg hL_pos.le _)
    _ = (L ^ (k - 1) * |z 0 ω|) * q ^ m := by ring

/-! ### General Pulsed Stochastic Stabilization Theorems -/

/-- Local stabilization of the zero equilibrium by pulsed stochastic control: for every
`γ ∈ (0, 1)`, there exist `δ₀ > 0` and a measurable event `Ω_γ` of probability strictly greater
than `1 - γ` such that every solution with `|z 0 ω| ≤ δ₀` converges to `0` on `Ω_γ`. -/
theorem pulsedControl_local_stab
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : ℝ → ℝ} {G : ℝ → ℝ → ℝ → ℝ → ℝ} {ℒ : ℝ → ℝ → ℝ → ℝ → ℝ} {ξ : ℕ → Ω → ℝ}
    {u₀ L l₀ M α l γ : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hg : LocalLipAtZero g u₀ L) (hξ : IsBoundedIID μ ξ)
    (hG : LocalControlBound μ G ℒ ξ u₀ L l₀ M α l k)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ δ₀ > 0, ∃ Ω_γ, MeasurableSet Ω_γ ∧ 1 - γ < μ.real Ω_γ ∧
      ∀ z, IsPulsedControlSol g G k α l ξ z → (∀ ω, |z 0 ω| ≤ δ₀) →
        ∀ ω ∈ Ω_γ, Tendsto (fun n ↦ z n ω) atTop (𝓝 0) := by
  obtain ⟨u₁, hu₁_mem, hu₁_log⟩ := hG.exists_u1_log_bound hg hξ
  have hu₁_pos : 0 < u₁ := hu₁_mem.1
  have hu₁_le : u₁ ≤ u₀ := hu₁_mem.2
  let φ : ℝ → ℝ := fun v ↦ ℒ α l (max (-1) (min 1 v)) u₁
  have hφ_cont : Continuous φ :=
    hG.continuousOn.comp_continuous
      (continuous_const.prodMk (continuous_const.prodMk
        ((continuous_const.max (continuous_const.min continuous_id)).prodMk continuous_const)))
      fun v ↦ ⟨⟨hG.alpha_nonneg, hG.alpha_lt_one.le⟩, ⟨hG.l_nonneg, hG.l_le_l0⟩,
        clamp_mem_Icc v, hu₁_pos.le⟩
  have hφ_eq : ∀ v, |v| ≤ 1 → φ v = ℒ α l v u₁ := fun v hv ↦ by
    dsimp only [φ]
    rw [clamp_eq_of_abs_le_one hv]
  have hφ_xi1 : (fun ω ↦ Real.log (φ (ξ 1 ω))) = fun ω ↦ Real.log (ℒ α l (ξ 1 ω) u₁) := by
    funext ω
    rw [hφ_eq (ξ 1 ω) (hξ.abs_le_one le_rfl ω)]
  refine pulsedControl_local_stab_of_nonneg_modulus (M := M) hk hg hξ hu₁_pos hu₁_le
    φ hφ_cont.measurable ?_ ?_ ?_ ?_ ?_ hγ
  · intro v hv
    rw [hφ_eq v hv]
    exact ⟨(hG.pos ⟨hG.alpha_nonneg, hG.alpha_lt_one.le⟩ ⟨hG.l_nonneg, hG.l_le_l0⟩
      (abs_le.mp hv) hu₁_pos.le).le,
      hG.le_M hG.alpha_nonneg hG.alpha_lt_one hG.l_nonneg hG.l_le_l0 hv hu₁_pos.le hu₁_le⟩
  · intro z v hv hz
    rw [hφ_eq v hv]
    exact hG.bound hG.alpha_nonneg hG.alpha_lt_one hG.l_nonneg hG.l_le_l0 hv hz hu₁_le
  · refine Eventually.of_forall fun ω ↦ ?_
    rw [hφ_eq (ξ 1 ω) (hξ.abs_le_one le_rfl ω)]
    exact hG.pos ⟨hG.alpha_nonneg, hG.alpha_lt_one.le⟩ ⟨hG.l_nonneg, hG.l_le_l0⟩
      (abs_le.mp (hξ.abs_le_one le_rfl ω)) hu₁_pos.le
  · rw [hφ_xi1]
    exact integrable_log_L_of_mem_Icc hξ hG ⟨hu₁_pos.le, hu₁_le⟩
  · rw [hφ_xi1]
    exact hu₁_log u₁ ⟨hu₁_pos.le, le_rfl⟩

/-- Sure stabilization of the zero equilibrium by pulsed stochastic control when the uniform
contraction condition `M * L ^ (k - 1) < 1` holds and `|z 0 ω| ≤ u₀ / L ^ (k - 1)`. -/
theorem pulsedControl_sure_stab
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : ℝ → ℝ} {G : ℝ → ℝ → ℝ → ℝ → ℝ} {ℒ : ℝ → ℝ → ℝ → ℝ → ℝ} {ξ z : ℕ → Ω → ℝ}
    {u₀ L l₀ M α l : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hg : LocalLipAtZero g u₀ L) (hξ : IsBoundedIID μ ξ)
    (hG : LocalControlBound μ G ℒ ξ u₀ L l₀ M α l k)
    (hML : M * L ^ (k - 1) < 1)
    (hz : IsPulsedControlSol g G k α l ξ z)
    (hz₀ : ∀ ω, |z 0 ω| ≤ u₀ / L ^ (k - 1)) :
    ∀ ω, Tendsto (fun n ↦ z n ω) atTop (𝓝 0) := by
  refine pulsedControl_sure_stab_of_bound hk hg hg.u0_pos le_rfl hG.M_pos.le hML
    (fun n ω hn ↦ hξ.abs_le_one hn ω) ?_ hz hz₀
  intro x v hv hx
  calc |G x α l v|
      ≤ ℒ α l v u₀ * |x| :=
        hG.bound hG.alpha_nonneg hG.alpha_lt_one hG.l_nonneg hG.l_le_l0 hv hx le_rfl
    _ ≤ M * |x| := mul_le_mul_of_nonneg_right
        (hG.le_M hG.alpha_nonneg hG.alpha_lt_one hG.l_nonneg hG.l_le_l0 hv hg.u0_pos.le le_rfl)
        (abs_nonneg x)

end Papers.«arxiv_2012_11086»
