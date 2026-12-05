module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jincheng Dai, Jinnan Piao, Kai Niu,
   "Progressive Rate-Filling: A Framework for Agile Construction of Multilevel Polar-Coded
   Modulation", arXiv:2011.10308 (v1), https://arxiv.org/abs/2011.10308. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2011_10308.MultistageMLCSCCoding
public import PaperLib.InformationTheory.Coding.PolarCode.PolarizationTheorem

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Capacity-Based Progressive Rate-Filling (`RF-I`): Consistence Property and Capacity Achievement

This module formalizes Section III-A of Dai, Piao, and Niu,
*Progressive Rate-Filling: A Framework for Agile Construction of Multilevel Polar-Coded
Modulation* (`arXiv:2011.10308v1`) on canonical `InformationTheory` carriers (`DiscreteChannel`,
`symCapacity`, `IsChannelUpgraded`, `polarizedSubchannel`, `goodPolarIndices`,
`bhattacharyyaGoodIndices`, `ChannelBlockCode`, `avgBlockError`, and `IsAchievableAvgRate`):

1. **Proposition 1 (Eq. (7))**:
   capacity-based component rate allocation `rfIComponentRate`, identity
   $R_k = m R \cdot I(\overline{W}_k) / I(\overline{W}) = I(\overline{W}_k)$, and rate sum/mean
   laws (`rfIComponentRate_eq_symCapacity`, `sum_rfIComponentRate_eq_mul`,
   `mean_rfIComponentRate_eq`).
2. **Definition 1 — Consistence Property & Polar Code Nesting**:
   `HasConsistenceProperty W' W'' φ`, proof that stochastic upgrading `IsChannelUpgraded W' W''`
   implies consistence (`IsChannelUpgraded.prefixChannel`, `IsChannelUpgraded.bitSubchannel`,
   `IsChannelUpgraded.hasConsistenceProperty`), subchannel capacity monotonicity, and polar code
   nesting (`HasConsistenceProperty.goodPolarIndices_subset`,
   `HasConsistenceProperty.bhattacharyyaGoodIndices_subset`).
3. **Theorem 1 (`rfI_capacity_achieving`, `tendsto_rfI_totalCodingRate`,
   `isAchievableAvgRate_of_rfI`, `exists_mlcSCBlockCode_sequence_of_rfI`)**: capacity-threshold
   and Bhattacharyya-threshold rate-filling information sets `rfIPolarInfoSets` and
   `rfICapacityInfoSets`, nested polar index inclusions, component and sum-rate convergence to
   $I(\overline{W}_k)$ and $m R \le I(W)$, exponential vanishing of average block decoding error
   (`avgBlockError W (C n) ≤ (m / 2) * (1 / 2) ^ n → 0`), total coding rate convergence to $R$,
   and Shannon achievability `IsAchievableAvgRate W R'`.
4. **Non-vacuity witnesses**: `exists_qpsk_rfI_capacity_achieving_witness` and
   `exists_noisy_qpsk_rfI_witness`.
-/


public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter InformationTheory Topology

namespace Papers.arxiv_2011_10308

/-! ### 1. Proposition 1: Capacity-based rate-filling allocation (Eq. (7)) -/

section Proposition1

/-- Capacity-based rate-filling allocated rate
$R_k = m R \cdot \frac{I(\overline{W}_k)}{I(\overline{W})}$ for the $k$-th component polar code
(Proposition 1, Eq. (7)). -/
@[expose] def rfIComponentRate {X Ybar : Type*} [Fintype X] [Nonempty X] [Fintype Ybar] {m : ℕ}
    (Wbar : DiscreteChannel X Ybar) (φ : (Fin m → ZMod 2) → X) (R : ℝ) (k : Fin m) : ℝ :=
  (m : ℝ) * R * (symCapacity (bitSubchannel Wbar φ k) / symCapacity Wbar)

/-- Definitional unfolding of `rfIComponentRate`. -/
lemma rfIComponentRate_def {X Ybar : Type*} [Fintype X] [Nonempty X] [Fintype Ybar] {m : ℕ}
    (Wbar : DiscreteChannel X Ybar) (φ : (Fin m → ZMod 2) → X) (R : ℝ) (k : Fin m) :
    rfIComponentRate Wbar φ R k =
      (m : ℝ) * R * (symCapacity (bitSubchannel Wbar φ k) / symCapacity Wbar) :=
  rfl

/-- **Proposition 1 (Eq. (7))**: when the surrogate channel
$\overline{W}$ matches the target sum-rate $I(\overline{W}) = m R \ne 0$, the allocated rate of
the $k$-th component polar code satisfies $R_k = I(\overline{W}_k)$. -/
theorem rfIComponentRate_eq_symCapacity {X Ybar : Type*} [Fintype X] [Nonempty X] [Fintype Ybar]
    {m : ℕ} (Wbar : DiscreteChannel X Ybar) (φ : (Fin m → ZMod 2) → X) (R : ℝ)
    (hcap : symCapacity Wbar = (m : ℝ) * R) (hne : symCapacity Wbar ≠ 0) (k : Fin m) :
    rfIComponentRate Wbar φ R k = symCapacity (bitSubchannel Wbar φ k) := by
  rw [rfIComponentRate_def, ← hcap, mul_div_cancel₀ _ hne]

/-- For any bijective symbol mapper $\varphi : (\mathrm{Fin}\,m \to \mathrm{ZMod}\,2) \simeq X$
and surrogate channel $\overline{W}$ with $I(\overline{W}) \ne 0$, the allocated component rates
sum to the target sum-rate: $\sum_{k=1}^m R_k = m R$. -/
theorem sum_rfIComponentRate_eq_mul {X Ybar : Type*} [Fintype X] [Nonempty X] [Fintype Ybar]
    {m : ℕ} (Wbar : DiscreteChannel X Ybar) (φ : (Fin m → ZMod 2) ≃ X) (R : ℝ)
    (hne : symCapacity Wbar ≠ 0) :
    (∑ k : Fin m, rfIComponentRate Wbar φ R k) = (m : ℝ) * R := by
  simp_rw [rfIComponentRate_def, ← Finset.mul_sum, ← Finset.sum_div,
    sum_bitSubchannel_symCapacity_eq Wbar φ, div_self hne, mul_one]

/-- When $m \ne 0$ and $I(\overline{W}) \ne 0$, the mean of the allocated component rates equals
the target coding rate $R$: $\frac{1}{m} \sum_{k=1}^m R_k = R$. -/
theorem mean_rfIComponentRate_eq {X Ybar : Type*} [Fintype X] [Nonempty X] [Fintype Ybar]
    {m : ℕ} (Wbar : DiscreteChannel X Ybar) (φ : (Fin m → ZMod 2) ≃ X) (R : ℝ)
    (hm : m ≠ 0) (hne : symCapacity Wbar ≠ 0) :
    (∑ k : Fin m, rfIComponentRate Wbar φ R k) / (m : ℝ) = R := by
  rw [sum_rfIComponentRate_eq_mul Wbar φ R hne,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hm)]

end Proposition1

/-! ### 2. Definition 1: Consistence property and polar code nesting -/

section ConsistenceProperty

/-- **Consistence Property** (Definition 1): two modulation channels $W'$ and
$W''$ with symbol mapper $\varphi : (\mathrm{Fin}\,m \to \mathrm{ZMod}\,2) \to X$ satisfy the
consistence property if $W' \succeq W''$ (`IsChannelUpgraded W' W''`) and each split bit
subchannel satisfies $W'_k \succeq W''_k$ for all $k \in \mathrm{Fin}\,m$. -/
@[expose] def HasConsistenceProperty {X Y' Y'' : Type*} {m : ℕ}
    (W' : DiscreteChannel X Y') (W'' : DiscreteChannel X Y'')
    (φ : (Fin m → ZMod 2) → X) : Prop :=
  IsChannelUpgraded W' W'' ∧
    ∀ k : Fin m, IsChannelUpgraded (bitSubchannel W' φ k) (bitSubchannel W'' φ k)

/-- Definitional unfolding of `HasConsistenceProperty`. -/
lemma hasConsistenceProperty_def {X Y' Y'' : Type*} {m : ℕ}
    (W' : DiscreteChannel X Y') (W'' : DiscreteChannel X Y'')
    (φ : (Fin m → ZMod 2) → X) :
    HasConsistenceProperty W' W'' φ =
      (IsChannelUpgraded W' W'' ∧
        ∀ k : Fin m, IsChannelUpgraded (bitSubchannel W' φ k) (bitSubchannel W'' φ k)) :=
  rfl

/-- Characterization of `HasConsistenceProperty`. -/
@[simp]
theorem hasConsistenceProperty_iff {X Y' Y'' : Type*} {m : ℕ}
    (W' : DiscreteChannel X Y') (W'' : DiscreteChannel X Y'')
    (φ : (Fin m → ZMod 2) → X) :
    HasConsistenceProperty W' W'' φ ↔
      IsChannelUpgraded W' W'' ∧
        ∀ k : Fin m, IsChannelUpgraded (bitSubchannel W' φ k) (bitSubchannel W'' φ k) :=
  Iff.rfl

/-- Under `HasConsistenceProperty W' W'' φ`, each split bit subchannel satisfies
$I(W''_k) \le I(W'_k)$. -/
theorem HasConsistenceProperty.symCapacity_bitSubchannel_le {X Y' Y'' : Type*}
    [Fintype Y'] [Fintype Y''] {m : ℕ}
    {W' : DiscreteChannel X Y'} {W'' : DiscreteChannel X Y''}
    {φ : (Fin m → ZMod 2) → X} (h : HasConsistenceProperty W' W'' φ) (k : Fin m) :
    symCapacity (bitSubchannel W'' φ k) ≤ symCapacity (bitSubchannel W' φ k) :=
  (h.2 k).symCapacity_le

/-- Stochastic channel upgrading is preserved by prefix-conditioning `prefixChannel`. -/
theorem IsChannelUpgraded.prefixChannel {X Y' Y'' : Type*} {m r : ℕ}
    {W' : DiscreteChannel X Y'} {W'' : DiscreteChannel X Y''}
    (h : IsChannelUpgraded W' W'') (φ : (Fin m → ZMod 2) → X) (hr : r ≤ m) :
    IsChannelUpgraded (prefixChannel W' φ hr) (prefixChannel W'' φ hr) := by
  rcases (isChannelUpgraded_iff W' W'').mp h with ⟨Q, hQ⟩
  refine (isChannelUpgraded_iff _ _).mpr ⟨Q, fun bPre ↦ ?_⟩
  simp only [prefixChannel_def, hQ, PMF.bind_bind]

/-- Stochastic channel upgrading is preserved by each modulation-partition bit subchannel
`bitSubchannel`. -/
theorem IsChannelUpgraded.bitSubchannel {X Y' Y'' : Type*} {m : ℕ}
    {W' : DiscreteChannel X Y'} {W'' : DiscreteChannel X Y''}
    (h : IsChannelUpgraded W' W'') (φ : (Fin m → ZMod 2) → X) (k : Fin m) :
    IsChannelUpgraded (bitSubchannel W' φ k) (bitSubchannel W'' φ k) := by
  rcases (isChannelUpgraded_iff _ _).mp (IsChannelUpgraded.prefixChannel h φ k.is_lt) with ⟨Q, hQ⟩
  refine (isChannelUpgraded_iff _ _).mpr ⟨fun p ↦ (Q p.1).map fun y'' ↦ (y'', p.2), fun bk ↦ ?_⟩
  simp only [bitSubchannel_def, hQ, PMF.bind_bind]
  refine congrArg ((PMF.uniformFintype (Fin k.val → ZMod 2)).bind ·) (funext fun bPre ↦ ?_)
  simp only [PMF.map, Function.comp_apply, PMF.bind_bind, PMF.pure_bind]

/-- Any stochastically upgraded modulation channel pair `IsChannelUpgraded W' W''` automatically
satisfies `HasConsistenceProperty W' W'' φ` for every symbol mapper `φ`. -/
theorem IsChannelUpgraded.hasConsistenceProperty {X Y' Y'' : Type*} {m : ℕ}
    {W' : DiscreteChannel X Y'} {W'' : DiscreteChannel X Y''}
    (h : IsChannelUpgraded W' W'') (φ : (Fin m → ZMod 2) → X) :
    HasConsistenceProperty W' W'' φ :=
  ⟨h, fun k ↦ IsChannelUpgraded.bitSubchannel h φ k⟩

/-- Under `HasConsistenceProperty W' W'' φ`, every two-stage MLC-PCM bit polarized subchannel
satisfies $I(W''_k{}^{(i)}) \le I(W'_k{}^{(i)})$. -/
theorem HasConsistenceProperty.symCapacity_mlcPolarizedSubchannel_le {X Y' Y'' : Type*}
    [Fintype Y'] [Fintype Y''] {m : ℕ}
    {W' : DiscreteChannel X Y'} {W'' : DiscreteChannel X Y''}
    {φ : (Fin m → ZMod 2) → X} (h : HasConsistenceProperty W' W'' φ)
    (n : ℕ) (k : Fin m) (i : Fin (2 ^ n)) :
    symCapacity (mlcPolarizedSubchannel W'' φ n k i) ≤
      symCapacity (mlcPolarizedSubchannel W' φ n k i) := by
  rw [mlcPolarizedSubchannel_symCapacity_eq, mlcPolarizedSubchannel_symCapacity_eq]
  exact ((h.2 k).polarizedSubchannel n i).symCapacity_le

/-- **MLC-PCM Polar Code Nesting (Capacity Criterion)**: under `HasConsistenceProperty W Wbar φ`,
for every level `k`, polarization depth `n`, and margin `δ`,
`goodPolarIndices (bitSubchannel Wbar φ k) n δ ⊆ goodPolarIndices (bitSubchannel W φ k) n δ`. -/
theorem HasConsistenceProperty.goodPolarIndices_subset {X Y Ybar : Type*}
    [Fintype Y] [Fintype Ybar] {m : ℕ}
    {W : DiscreteChannel X Y} {Wbar : DiscreteChannel X Ybar}
    {φ : (Fin m → ZMod 2) → X} (h : HasConsistenceProperty W Wbar φ)
    (k : Fin m) (n : ℕ) (δ : ℝ) :
    goodPolarIndices (bitSubchannel Wbar φ k) n δ ⊆
      goodPolarIndices (bitSubchannel W φ k) n δ :=
  (h.2 k).goodPolarIndices_subset n δ

/-- **MLC-PCM Polar Code Nesting (Bhattacharyya Criterion)**: under
`HasConsistenceProperty W Wbar φ`, for every level `k`, polarization depth `n`, and threshold `τ`,
`bhattacharyyaGoodIndices (bitSubchannel Wbar φ k) n τ ⊆
  bhattacharyyaGoodIndices (bitSubchannel W φ k) n τ`. -/
theorem HasConsistenceProperty.bhattacharyyaGoodIndices_subset {X Y Ybar : Type*}
    [Fintype Y] [Fintype Ybar] {m : ℕ}
    {W : DiscreteChannel X Y} {Wbar : DiscreteChannel X Ybar}
    {φ : (Fin m → ZMod 2) → X} (h : HasConsistenceProperty W Wbar φ)
    (k : Fin m) (n : ℕ) (τ : ℝ) :
    bhattacharyyaGoodIndices (bitSubchannel Wbar φ k) n τ ⊆
      bhattacharyyaGoodIndices (bitSubchannel W φ k) n τ :=
  (h.2 k).bhattacharyyaGoodIndices_subset n τ

end ConsistenceProperty

/-! ### 4. Theorem 1: Capacity-achieving property of capacity-based rate-filling (`RF-I`) -/

section Theorem1

/-- Bhattacharyya-based rate-filling information sets
$\mathcal{A}_k(n) = \{i \in \mathrm{Fin}\,2^n \mid Z(\overline{W}_k^{(i)}) < 4^{-n}\}$
selected from the surrogate channel $\overline{W}$ (Theorem 1, Section III-A). -/
@[expose] def rfICapacityInfoSets {X Ybar : Type*} [Fintype Ybar] {m : ℕ}
    (Wbar : DiscreteChannel X Ybar) (φ : (Fin m → ZMod 2) → X) (n : ℕ) (k : Fin m) :
    Finset (Fin (2 ^ n)) :=
  bhattacharyyaGoodIndices (bitSubchannel Wbar φ k) n ((4 : ℝ) ^ n)⁻¹

/-- Definitional unfolding of `rfICapacityInfoSets`. -/
lemma rfICapacityInfoSets_def {X Ybar : Type*} [Fintype Ybar] {m : ℕ}
    (Wbar : DiscreteChannel X Ybar) (φ : (Fin m → ZMod 2) → X) (n : ℕ) (k : Fin m) :
    rfICapacityInfoSets Wbar φ n k =
      bhattacharyyaGoodIndices (bitSubchannel Wbar φ k) n ((4 : ℝ) ^ n)⁻¹ :=
  rfl

/-- Capacity-threshold rate-filling good index sets
$\mathcal{S}(\overline{W}_k, \delta) = \{i \in \mathrm{Fin}\,2^n \mid 1 - \delta <
I(\overline{W}_k^{(i)})\}$
(Theorem 1 proof, Section III-A, `WCL2020.tex:178`). -/
@[expose] def rfIPolarInfoSets {X Ybar : Type*} [Fintype Ybar] {m : ℕ}
    (Wbar : DiscreteChannel X Ybar) (φ : (Fin m → ZMod 2) → X) (n : ℕ) (δ : ℝ) (k : Fin m) :
    Finset (Fin (2 ^ n)) :=
  goodPolarIndices (bitSubchannel Wbar φ k) n δ

/-- Definitional unfolding of `rfIPolarInfoSets`. -/
lemma rfIPolarInfoSets_def {X Ybar : Type*} [Fintype Ybar] {m : ℕ}
    (Wbar : DiscreteChannel X Ybar) (φ : (Fin m → ZMod 2) → X) (n : ℕ) (δ : ℝ) (k : Fin m) :
    rfIPolarInfoSets Wbar φ n δ k = goodPolarIndices (bitSubchannel Wbar φ k) n δ :=
  rfl

private lemma tendsto_sum_fin {m : ℕ} {f : ℕ → Fin m → ℝ} {l : Fin m → ℝ}
    (hf : ∀ k : Fin m, Tendsto (fun n ↦ f n k) atTop (𝓝 (l k))) :
    Tendsto (fun n ↦ ∑ k : Fin m, f n k) atTop (𝓝 (∑ k : Fin m, l k)) := by
  induction m with
  | zero => simp
  | succ m ih =>
      simp_rw [Fin.sum_univ_succ]
      exact (hf 0).add (ih fun k ↦ hf k.succ)

/-- **Theorem 1 (Section III-A, `WCL2020.tex:172-181`) — Capacity-Achieving Property of
`RF-I`**: for any modulation channel `W` and sum-rate-matched surrogate `Wbar`
($I(\overline{W}) = m R$) satisfying `HasConsistenceProperty W Wbar φ` with bijective symbol
mapper `φ : (Fin m → ZMod 2) ≃ X`:
1. For every `δ ∈ (0, 1)`, the surrogate capacity-good sets `rfIPolarInfoSets Wbar φ n δ k` nest
   inside `goodPolarIndices (bitSubchannel W φ k) n δ`, every selected synthetic channel has
   $1 - \delta < I(W_k^{(i)}) \le 1$, each component rate converges to $I(\overline{W}_k)$, and the
   sum-rate converges to $m R \le I(W)$.
2. For the Bhattacharyya rate-filling sets `A n := rfICapacityInfoSets Wbar φ n`, `A n k` nests
   inside `bhattacharyyaGoodIndices (bitSubchannel W φ k) n ((4 : ℝ) ^ n)⁻¹` (and eventually
   inside `goodPolarIndices (bitSubchannel W φ k) n δ` for any `δ > 0`), each component rate
   converges to $I(\overline{W}_k)$, the sum-rate converges to $m R$, and there exist
   multistage SC polar block codes `C n` with `avgBlockError W (C n) ≤ (m / 2) * (1 / 2) ^ n →
     0`. -/
theorem rfI_capacity_achieving {X Y Ybar : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    [Fintype Ybar] {m : ℕ} (W : DiscreteChannel X Y) (Wbar : DiscreteChannel X Ybar)
    (φ : (Fin m → ZMod 2) ≃ X) (R : ℝ)
    (hWbar : symCapacity Wbar = (m : ℝ) * R)
    (hcons : HasConsistenceProperty W Wbar φ) :
    (∀ {δ : ℝ}, 0 < δ → δ < 1 →
      (∀ (n : ℕ) (k : Fin m),
        rfIPolarInfoSets Wbar φ n δ k ⊆ goodPolarIndices (bitSubchannel W φ k) n δ) ∧
      (∀ (n : ℕ) (k : Fin m) (i : Fin (2 ^ n)),
        i ∈ rfIPolarInfoSets Wbar φ n δ k →
          1 - δ < symCapacity (mlcPolarizedSubchannel W φ n k i) ∧
            symCapacity (mlcPolarizedSubchannel W φ n k i) ≤ 1) ∧
      (∀ k : Fin m,
        Tendsto (fun n ↦ componentRate (2 ^ n) (rfIPolarInfoSets Wbar φ n δ) k)
          atTop (𝓝 (symCapacity (bitSubchannel Wbar φ k)))) ∧
      Tendsto (fun n ↦ sumRate (2 ^ n) (rfIPolarInfoSets Wbar φ n δ))
        atTop (𝓝 ((m : ℝ) * R))) ∧
    ((m : ℝ) * R ≤ symCapacity W) ∧
    (∀ (n : ℕ) (k : Fin m),
      rfICapacityInfoSets Wbar φ n k ⊆
        bhattacharyyaGoodIndices (bitSubchannel W φ k) n ((4 : ℝ) ^ n)⁻¹) ∧
    (∀ {δ : ℝ}, 0 < δ → ∀ k : Fin m,
      ∀ᶠ n in atTop,
        rfICapacityInfoSets Wbar φ n k ⊆ goodPolarIndices (bitSubchannel W φ k) n δ) ∧
    (∀ k : Fin m,
      Tendsto (fun n ↦ componentRate (2 ^ n) (rfICapacityInfoSets Wbar φ n) k)
        atTop (𝓝 (symCapacity (bitSubchannel Wbar φ k)))) ∧
    Tendsto (fun n ↦ sumRate (2 ^ n) (rfICapacityInfoSets Wbar φ n))
      atTop (𝓝 ((m : ℝ) * R)) ∧
    ∃ C : ∀ n, ChannelBlockCode X Y (2 ^ n)
        (2 ^ totalInfoBits (rfICapacityInfoSets Wbar φ n)),
      (∀ n, avgBlockError W (C n) ≤ (m : ℝ) / 2 * (1 / 2 : ℝ) ^ n) ∧
      Tendsto (fun n ↦ avgBlockError W (C n)) atTop (𝓝 0) := by
  have hsum_cap : (∑ k : Fin m, symCapacity (bitSubchannel Wbar φ k)) = (m : ℝ) * R := by
    rw [sum_bitSubchannel_symCapacity_eq Wbar φ, hWbar]
  have hcap_le : (m : ℝ) * R ≤ symCapacity W := by
    rw [← hWbar]; exact hcons.1.symCapacity_le
  refine ⟨?_, hcap_le, ?_, ?_, ?_, ?_, ?_⟩
  · intro δ hδ0 hδ1
    have hnest : ∀ (n : ℕ) (k : Fin m),
        rfIPolarInfoSets Wbar φ n δ k ⊆ goodPolarIndices (bitSubchannel W φ k) n δ :=
      fun n k ↦ hcons.goodPolarIndices_subset k n δ
    have hcomp_lim : ∀ k : Fin m,
        Tendsto (fun n ↦ componentRate (2 ^ n) (rfIPolarInfoSets Wbar φ n δ) k)
          atTop (𝓝 (symCapacity (bitSubchannel Wbar φ k))) := fun k ↦ by
      have hlim := tendsto_goodPolarIndices_fraction (bitSubchannel Wbar φ k) hδ0 hδ1
      simpa [componentRate_def, rfIPolarInfoSets_def, Nat.cast_pow, Nat.cast_ofNat] using hlim
    refine ⟨hnest, ?_, hcomp_lim, ?_⟩
    · intro n k i hi
      have hiW : i ∈ goodPolarIndices (bitSubchannel W φ k) n δ := hnest n k hi
      rw [mem_goodPolarIndices_iff] at hiW
      rw [mlcPolarizedSubchannel_symCapacity_eq]
      exact ⟨hiW, symCapacity_le_one _⟩
    · simp_rw [← sum_componentRate_eq_sumRate]
      rw [← hsum_cap]
      exact tendsto_sum_fin hcomp_lim
  · intro n k
    exact hcons.bhattacharyyaGoodIndices_subset k n ((4 : ℝ) ^ n)⁻¹
  · intro δ hδ0 k
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpow4 : Tendsto (fun n : ℕ ↦ (2 / Real.log 2) * ((4 : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
      simpa [inv_pow] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (4 : ℝ)⁻¹ < 1)).const_mul
          (2 / Real.log 2)
    filter_upwards [(tendsto_order.mp hpow4).2 δ hδ0] with n hn i hi
    have hiW : i ∈ bhattacharyyaGoodIndices (bitSubchannel W φ k) n ((4 : ℝ) ^ n)⁻¹ :=
      hcons.bhattacharyyaGoodIndices_subset k n ((4 : ℝ) ^ n)⁻¹ hi
    rw [mem_bhattacharyyaGoodIndices_iff] at hiW
    rw [mem_goodPolarIndices_iff]
    have hcap := one_sub_symCapacity_le_bhattacharyyaCoeff
      (polarizedSubchannel (bitSubchannel W φ k) n i)
    have hmul := mul_lt_mul_of_pos_left hiW (by positivity : (0 : ℝ) < 2 / Real.log 2)
    linarith
  · intro k
    have hlim := tendsto_bhattacharyyaGoodIndices_fraction (bitSubchannel Wbar φ k)
    simpa [componentRate_def, rfICapacityInfoSets_def, Nat.cast_pow, Nat.cast_ofNat] using hlim
  · simp_rw [← sum_componentRate_eq_sumRate]
    rw [← hsum_cap]
    exact tendsto_sum_fin fun k ↦ by
      have hlim := tendsto_bhattacharyyaGoodIndices_fraction (bitSubchannel Wbar φ k)
      simpa [componentRate_def, rfICapacityInfoSets_def, Nat.cast_pow, Nat.cast_ofNat] using hlim
  · choose C hC using fun n ↦
      exists_mlcSCBlockCode_avgBlockError_le W φ n (rfICapacityInfoSets Wbar φ n)
    have herr_le : ∀ n, avgBlockError W (C n) ≤ (m : ℝ) / 2 * (1 / 2 : ℝ) ^ n := fun n ↦ by
      have hsum_k :
          (∑ k : Fin m, ∑ i ∈ rfICapacityInfoSets Wbar φ n k,
            bhattacharyyaCoeff (polarizedSubchannel (bitSubchannel W φ k) n i) 0 1) ≤
            (m : ℝ) * (1 / 2 : ℝ) ^ n := by
        calc
          _ ≤ ∑ _k : Fin m, (1 / 2 : ℝ) ^ n := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            calc
              ∑ i ∈ rfICapacityInfoSets Wbar φ n k,
                  bhattacharyyaCoeff (polarizedSubchannel (bitSubchannel W φ k) n i) 0 1 ≤
                ∑ _i ∈ rfICapacityInfoSets Wbar φ n k, ((4 : ℝ) ^ n)⁻¹ := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                have hiW := hcons.bhattacharyyaGoodIndices_subset k n ((4 : ℝ) ^ n)⁻¹ hi
                exact (mem_bhattacharyyaGoodIndices_iff.mp hiW).le
              _ = ((rfICapacityInfoSets Wbar φ n k).card : ℝ) * ((4 : ℝ) ^ n)⁻¹ := by
                rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (2 ^ n : ℝ) * ((4 : ℝ) ^ n)⁻¹ := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin (2 ^ n))
              _ = (1 / 2 : ℝ) ^ n := by
                rw [show (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n by
                  rw [← mul_pow]; norm_num, one_div, inv_pow]
                field_simp
          _ = (m : ℝ) * (1 / 2 : ℝ) ^ n := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc
        avgBlockError W (C n) ≤
            (1 / 2 : ℝ) * ∑ k : Fin m, ∑ i ∈ rfICapacityInfoSets Wbar φ n k,
              bhattacharyyaCoeff (polarizedSubchannel (bitSubchannel W φ k) n i) 0 1 := hC n
        _ ≤ (1 / 2 : ℝ) * ((m : ℝ) * (1 / 2 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left hsum_k (by norm_num)
        _ = (m : ℝ) / 2 * (1 / 2 : ℝ) ^ n := by ring
    have htend_rhs : Tendsto (fun n : ℕ ↦ (m : ℝ) / 2 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul
          ((m : ℝ) / 2)
    refine ⟨C, herr_le, squeeze_zero (fun n ↦ ?_) herr_le htend_rhs⟩
    exact avgBlockError_nonneg W (C n) (Nat.two_pow_pos _)

/-- Under the assumptions of Theorem 1 with $0 < m$, the total MLC-PCM coding rate
$R_n = K(n) / (m \cdot 2^n)$ of the capacity-based rate-filling construction converges to $R$. -/
theorem tendsto_rfI_totalCodingRate {X Ybar : Type*} [Fintype X] [Nonempty X]
    [Fintype Ybar] {m : ℕ} (hm : 0 < m) (Wbar : DiscreteChannel X Ybar)
    (φ : (Fin m → ZMod 2) ≃ X) (R : ℝ)
    (hWbar : symCapacity Wbar = (m : ℝ) * R) :
    Tendsto (fun n ↦ totalCodingRate (2 ^ n) (rfICapacityInfoSets Wbar φ n))
      atTop (𝓝 R) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsum_cap : (∑ k : Fin m, symCapacity (bitSubchannel Wbar φ k)) = (m : ℝ) * R := by
    rw [sum_bitSubchannel_symCapacity_eq Wbar φ, hWbar]
  have hsum : Tendsto (fun n ↦ sumRate (2 ^ n) (rfICapacityInfoSets Wbar φ n))
      atTop (𝓝 ((m : ℝ) * R)) := by
    simp_rw [← sum_componentRate_eq_sumRate]
    rw [← hsum_cap]
    exact tendsto_sum_fin fun k ↦ by
      have hlim := tendsto_bhattacharyyaGoodIndices_fraction (bitSubchannel Wbar φ k)
      simpa [componentRate_def, rfICapacityInfoSets_def, Nat.cast_pow, Nat.cast_ofNat] using hlim
  have hdiv := hsum.div_const (m : ℝ)
  rw [mul_div_cancel_left₀ _ hm_ne] at hdiv
  refine hdiv.congr fun n ↦ ?_
  rw [sumRate_eq_mul_totalCodingRate (2 ^ n) (rfICapacityInfoSets Wbar φ n) hm.ne',
    mul_div_cancel_left₀ _ hm_ne]

/-- Every sum-rate $0 \le R' < m R$ below the `RF-I` target sum-rate
$m R = I(\overline{W}) \le I(W)$ is operationally achievable under average block decoding error
(`IsAchievableAvgRate W R'`). -/
theorem isAchievableAvgRate_of_rfI {X Y Ybar : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    [Fintype Ybar] {m : ℕ} (W : DiscreteChannel X Y) (Wbar : DiscreteChannel X Ybar)
    (φ : (Fin m → ZMod 2) ≃ X) (R R' : ℝ)
    (hWbar : symCapacity Wbar = (m : ℝ) * R)
    (hcons : HasConsistenceProperty W Wbar φ)
    (hR'0 : 0 ≤ R') (hR' : R' < (m : ℝ) * R) :
    IsAchievableAvgRate W R' := by
  have hcap_le : (m : ℝ) * R ≤ symCapacity W :=
    (rfI_capacity_achieving W Wbar φ R hWbar hcons).2.1
  exact isAchievableAvgRate_of_lt_infoCapacity hR'0
    ((hR'.trans_le hcap_le).trans_le (symCapacity_le_infoCapacity W))

/-- Any target sum-rate $R' < m R$ is achieved by an explicit sequence of multistage
successive-cancellation MLC-PCM polar block codes `C n` at block-lengths $N = 2^n$, with
`R' ≤ Real.logb 2 (2 ^ totalInfoBits (rfICapacityInfoSets Wbar φ n)) / (2 ^ n : ℝ)` eventually
and `avgBlockError W (C n) ≤ (m : ℝ) / 2 * (1 / 2 : ℝ) ^ n → 0`. -/
theorem exists_mlcSCBlockCode_sequence_of_rfI {X Y Ybar : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Fintype Ybar] {m : ℕ} (W : DiscreteChannel X Y) (Wbar : DiscreteChannel X Ybar)
    (φ : (Fin m → ZMod 2) ≃ X) (R R' : ℝ)
    (hWbar : symCapacity Wbar = (m : ℝ) * R)
    (hcons : HasConsistenceProperty W Wbar φ)
    (hR' : R' < (m : ℝ) * R) :
    ∃ C : ∀ n, ChannelBlockCode X Y (2 ^ n)
        (2 ^ totalInfoBits (rfICapacityInfoSets Wbar φ n)),
      (∀ᶠ n in atTop,
        R' ≤ Real.logb 2 ((2 ^ totalInfoBits (rfICapacityInfoSets Wbar φ n) : ℕ) : ℝ) /
          (2 ^ n : ℝ)) ∧
      (∀ n, avgBlockError W (C n) ≤ (m : ℝ) / 2 * (1 / 2 : ℝ) ^ n) ∧
      Tendsto (fun n ↦ avgBlockError W (C n)) atTop (𝓝 0) := by
  rcases rfI_capacity_achieving W Wbar φ R hWbar hcons with
    ⟨_, _, _, _, _, hsum_tend, C, hC_le, hC_tend⟩
  refine ⟨C, ?_, hC_le, hC_tend⟩
  exact ((tendsto_order.mp hsum_tend).1 R' hR').mono fun n hn ↦ by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
      mul_one]
    simpa [sumRate_def] using le_of_lt hn

end Theorem1

/-! ### 5. Non-vacuity witnesses on QPSK (`m = 2`) -/

section QPSKWitnesses

/-- Concrete QPSK (`m = 2`) non-vacuity witness comparing noiseless QPSK ($I(W) = 2$) against
half-erasure QPSK ($I(\overline{W}) = 1 = 2 \cdot (1 / 2)$): verifies `HasConsistenceProperty`,
Proposition 1 component rate equality, sum-rate and total coding rate convergence, and explicit
multistage SC polar block codes with `avgBlockError W (C n) ≤ (1 / 2) ^ n → 0`. -/
theorem exists_qpsk_rfI_capacity_achieving_witness :
    ∃ (W : DiscreteChannel (Fin 2 → ZMod 2) (Fin 2 → ZMod 2))
      (Wbar : DiscreteChannel (Fin 2 → ZMod 2) (Option (Fin 2 → ZMod 2))),
      let φ := Equiv.refl (Fin 2 → ZMod 2)
      HasConsistenceProperty W Wbar φ ∧
      symCapacity W = 2 ∧
      symCapacity Wbar = (2 : ℝ) * (1 / 2) ∧
      (∀ k : Fin 2, rfIComponentRate Wbar φ (1 / 2) k = symCapacity (bitSubchannel Wbar φ k)) ∧
      Tendsto (fun n ↦ sumRate (2 ^ n) (rfICapacityInfoSets Wbar φ n)) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ totalCodingRate (2 ^ n) (rfICapacityInfoSets Wbar φ n))
        atTop (𝓝 (1 / 2)) ∧
      ∃ C : ∀ n, ChannelBlockCode (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) (2 ^ n)
          (2 ^ totalInfoBits (rfICapacityInfoSets Wbar φ n)),
        (∀ n, avgBlockError W (C n) ≤ (1 / 2 : ℝ) ^ n) ∧
        Tendsto (fun n ↦ avgBlockError W (C n)) atTop (𝓝 0) := by
  let X := Fin 2 → ZMod 2
  let φ : (Fin 2 → ZMod 2) ≃ X := Equiv.refl X
  let W : DiscreteChannel X X := fun x ↦ PMF.pure x
  let Q : DiscreteChannel X (Option X) := fun x ↦
    (PMF.uniformFintype Bool).bind fun b ↦
      if b then PMF.pure (some x) else PMF.pure none
  let Wbar : DiscreteChannel X (Option X) := fun x ↦ (W x).bind Q
  have hup : IsChannelUpgraded W Wbar := (isChannelUpgraded_iff W Wbar).mpr ⟨Q, fun _ ↦ rfl⟩
  have hcons : HasConsistenceProperty W Wbar φ := IsChannelUpgraded.hasConsistenceProperty hup φ
  have hcardX : Fintype.card X = 2 ^ 2 := by
    simp [X, Fintype.card_pi, ZMod.card]
  have hW_apply : ∀ x y : X, (W x y).toReal = if y = x then 1 else 0 := fun x y ↦ by
    by_cases hyx : y = x
    · subst hyx; simp [W]
    · simp [W, hyx]
  have hcapW : symCapacity W = 2 := by
    rw [symCapacity_eq_sum_of_card_eq_two_pow W hcardX]
    have hpt : ∀ x x' : X,
        (1 / (2 : ℝ) ^ 2) * (W x x').toReal *
          Real.logb 2 ((W x x').toReal /
            (∑ x'' : X, (1 / (2 : ℝ) ^ 2) * (W x'' x').toReal)) =
          if x = x' then (1 / 2 : ℝ) else 0 := fun x x' ↦ by
      by_cases hxx' : x = x'
      · subst hxx'
        have hsum : (∑ x'' : X, (1 / (2 : ℝ) ^ 2) * (W x'' x).toReal) = 1 / 4 := by
          rw [Finset.sum_eq_single x]
          · rw [hW_apply]; norm_num
          · intro x'' _ hne; rw [hW_apply, ite_eq_right hne.symm]; ring
          · intro hx; exact False.elim (hx (Finset.mem_univ _))
        rw [hsum, hW_apply, ite_eq_left rfl, mul_one, ite_eq_left rfl]
        rw [show (1 : ℝ) / (1 / 4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
          Real.logb_rpow (by norm_num) (by norm_num)]
        norm_num
      · rw [hW_apply, ite_eq_right (Ne.symm hxx'), ite_eq_right hxx']
        simp
    simp_rw [hpt, Finset.sum_ite_eq, Finset.mem_univ, ite_eq_left trivial, Finset.sum_const,
      Finset.card_univ, hcardX]
    norm_num
  have hWbar_some : ∀ (x x' : X),
      (Wbar x (some x')).toReal = if x = x' then (1 / 2 : ℝ) else 0 := fun x x' ↦ by
    have hWbar_eq : Wbar x = Q x := PMF.pure_bind x Q
    rw [hWbar_eq, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    simp only [PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ite_eq_left trivial,
      ite_eq_right Bool.false_ne_true]
    by_cases hxx' : x = x'
    · subst hxx'
      rw [ite_eq_left rfl, PMF.pure_apply_self, mul_one, PMF.pure_apply,
        ite_eq_right (by simp), mul_zero, add_zero, ENNReal.toReal_inv,
        ENNReal.toReal_ofNat, one_div]
    · rw [ite_eq_right hxx', PMF.pure_apply, ite_eq_right (by simp [Ne.symm hxx']),
        PMF.pure_apply, ite_eq_right (by simp)]
      simp
  have hWbar_none : ∀ x : X, (Wbar x none).toReal = 1 / 2 := fun x ↦ by
    have hWbar_eq : Wbar x = Q x := PMF.pure_bind x Q
    rw [hWbar_eq, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    simp [PMF.uniformFintype_apply]
  have hcapWbar : symCapacity Wbar = (2 : ℝ) * (1 / 2) := by
    rw [symCapacity_eq_sum_of_card_eq_two_pow Wbar hcardX]
    simp_rw [Fintype.sum_option, Finset.sum_add_distrib]
    have hnone_sum :
        (∑ x : X, (1 / (2 : ℝ) ^ 2) * (Wbar x none).toReal *
          Real.logb 2 ((Wbar x none).toReal /
            (∑ x' : X, (1 / (2 : ℝ) ^ 2) * (Wbar x' none).toReal))) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hden : (∑ x' : X, (1 / (2 : ℝ) ^ 2) * (Wbar x' none).toReal) = 1 / 2 := by
        simp_rw [hWbar_none, Finset.sum_const, Finset.card_univ, hcardX, nsmul_eq_mul]
        norm_num
      rw [hWbar_none, hden, div_self (by norm_num), Real.logb_one, mul_zero]
    rw [hnone_sum, zero_add]
    have hsome_pt : ∀ x x' : X,
        (1 / (2 : ℝ) ^ 2) * (Wbar x (some x')).toReal *
          Real.logb 2 ((Wbar x (some x')).toReal /
            (∑ x'' : X, (1 / (2 : ℝ) ^ 2) * (Wbar x'' (some x')).toReal)) =
          if x = x' then (1 / 4 : ℝ) else 0 := fun x x' ↦ by
      by_cases hxx' : x = x'
      · subst hxx'
        have hden : (∑ x'' : X, (1 / (2 : ℝ) ^ 2) * (Wbar x'' (some x)).toReal) = 1 / 8 := by
          rw [Finset.sum_eq_single x]
          · rw [hWbar_some, ite_eq_left rfl]; norm_num
          · intro x'' _ hne; rw [hWbar_some, ite_eq_right hne]; ring
          · intro hx; exact False.elim (hx (Finset.mem_univ _))
        rw [hWbar_some, ite_eq_left rfl, hden, ite_eq_left rfl]
        rw [show (1 / 2 : ℝ) / (1 / 8 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
          Real.logb_rpow (by norm_num) (by norm_num)]
        norm_num
      · rw [hWbar_some, ite_eq_right hxx', ite_eq_right hxx']
        simp
    simp_rw [hsome_pt, Finset.sum_ite_eq, Finset.mem_univ, ite_eq_left trivial, Finset.sum_const,
      Finset.card_univ, hcardX]
    norm_num
  have hneWbar : symCapacity Wbar ≠ 0 := by rw [hcapWbar]; norm_num
  have hrfi := rfI_capacity_achieving W Wbar φ (1 / 2) hcapWbar hcons
  have hrate := tendsto_rfI_totalCodingRate (by norm_num : 0 < 2) Wbar φ (1 / 2) hcapWbar
  rcases hrfi with ⟨_, _, _, _, _, hsum_tend, C, hC_le, hC_tend⟩
  have hsum_tend' : Tendsto (fun n ↦ sumRate (2 ^ n) (rfICapacityInfoSets Wbar φ n))
      atTop (𝓝 1) := by
    convert hsum_tend using 2
    norm_num
  refine ⟨W, Wbar, hcons, hcapW, hcapWbar,
    fun k ↦ rfIComponentRate_eq_symCapacity Wbar φ (1 / 2) hcapWbar hneWbar k,
    hsum_tend', hrate, C,
    fun n ↦ (hC_le n).trans_eq (by norm_num), hC_tend⟩

/-- Strictly noisy QPSK (`m = 2`) non-vacuity witness comparing `BSC(1/10) × BSC(1/10)` against
`BSC(1/4) × BSC(1/4)`: witnesses $0 < 2 R = I(\overline{W}) < I(W) < 2$,
`HasConsistenceProperty W Wbar φ`, Proposition 1 rate equality, sum-rate and total coding rate
convergence, and multistage SC polar block codes with `avgBlockError W (C n) ≤ (1 / 2) ^ n → 0`. -/
theorem exists_noisy_qpsk_rfI_witness :
    ∃ (W Wbar : DiscreteChannel (Fin 2 → ZMod 2) (Fin 2 → Bool)) (R : ℝ),
      let φ := Equiv.refl (Fin 2 → ZMod 2)
      0 < (2 : ℝ) * R ∧
      symCapacity Wbar = (2 : ℝ) * R ∧
      symCapacity Wbar < symCapacity W ∧
      symCapacity W < 2 ∧
      HasConsistenceProperty W Wbar φ ∧
      (∀ k : Fin 2, rfIComponentRate Wbar φ R k = symCapacity (bitSubchannel Wbar φ k)) ∧
      Tendsto (fun n ↦ sumRate (2 ^ n) (rfICapacityInfoSets Wbar φ n))
        atTop (𝓝 ((2 : ℝ) * R)) ∧
      Tendsto (fun n ↦ totalCodingRate (2 ^ n) (rfICapacityInfoSets Wbar φ n))
        atTop (𝓝 R) ∧
      ∃ C : ∀ n, ChannelBlockCode (Fin 2 → ZMod 2) (Fin 2 → Bool) (2 ^ n)
          (2 ^ totalInfoBits (rfICapacityInfoSets Wbar φ n)),
        (∀ n, avgBlockError W (C n) ≤ (1 / 2 : ℝ) ^ n) ∧
        Tendsto (fun n ↦ avgBlockError W (C n)) atTop (𝓝 0) := by
  let e : ZMod 2 ≃ Bool :=
    { toFun := fun b ↦ b.val == 1
      invFun := fun b ↦ if b then 1 else 0
      left_inv := fun b ↦ by fin_cases b <;> rfl
      right_inv := fun b ↦ by cases b <;> rfl }
  let B1 := binarySymmetricChannel (1 / 10 : ℝ) (by norm_num) (by norm_num)
  let B2 := binarySymmetricChannel (1 / 4 : ℝ) (by norm_num) (by norm_num)
  let V1 : DiscreteChannel (ZMod 2) Bool := fun b ↦ B1 (e b)
  let V2 : DiscreteChannel (ZMod 2) Bool := fun b ↦ B2 (e b)
  let W : DiscreteChannel (Fin 2 → ZMod 2) (Fin 2 → Bool) := dmcExtend 2 V1
  let Wbar : DiscreteChannel (Fin 2 → ZMod 2) (Fin 2 → Bool) := dmcExtend 2 V2
  let φ : (Fin 2 → ZMod 2) ≃ (Fin 2 → ZMod 2) := Equiv.refl _
  let R : ℝ := symCapacity Wbar / 2
  have hupB : IsChannelUpgraded B1 B2 :=
    isChannelUpgraded_binarySymmetricChannel (by norm_num) (by norm_num) (by norm_num)
  have hupV : IsChannelUpgraded V1 V2 := by
    rcases (isChannelUpgraded_iff B1 B2).mp hupB with ⟨Q, hQ⟩
    exact (isChannelUpgraded_iff V1 V2).mpr ⟨Q, fun b ↦ hQ (e b)⟩
  have hupW : IsChannelUpgraded W Wbar := hupV.dmcExtend 2
  have hcons : HasConsistenceProperty W Wbar φ := IsChannelUpgraded.hasConsistenceProperty hupW φ
  have hcap_single : ∀ (B : DiscreteChannel Bool Bool),
      symCapacity (fun b : ZMod 2 ↦ B (e b)) = symCapacity B := fun B ↦ by
    have hcongr := symCapacity_congr B e (Equiv.refl Bool)
    have hfun : (fun b : ZMod 2 ↦ (B (e b)).map (Equiv.refl Bool)) = fun b ↦ B (e b) := by
      funext b; exact PMF.map_id (B (e b))
    rwa [hfun] at hcongr
  have hcapV1 : symCapacity V1 = 1 - Real.qaryEntropyBase 2 (1 / 10 : ℝ) := by
    rw [hcap_single B1, symCapacity_binarySymmetricChannel]
  have hcapV2 : symCapacity V2 = 1 - Real.qaryEntropyBase 2 (1 / 4 : ℝ) := by
    rw [hcap_single B2, symCapacity_binarySymmetricChannel]
  have hcapW_eq : symCapacity W = 2 * symCapacity V1 := by
    simpa [W] using symCapacity_dmcExtend 2 V1
  have hcapWbar_eq : symCapacity Wbar = 2 * symCapacity V2 := by
    simpa [Wbar] using symCapacity_dmcExtend 2 V2
  have hWbar_R : symCapacity Wbar = (2 : ℝ) * R := by
    dsimp [R]; ring
  have hpos_R : 0 < (2 : ℝ) * R := by
    rw [← hWbar_R, hcapWbar_eq, hcapV2]
    have hlt1 : Real.qaryEntropyBase 2 (1 / 4 : ℝ) < 1 :=
      Real.qaryEntropyBase_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hstrict : symCapacity Wbar < symCapacity W := by
    rw [hcapWbar_eq, hcapW_eq, hcapV2, hcapV1]
    have hmono : Real.qaryEntropyBase 2 (1 / 10 : ℝ) < Real.qaryEntropyBase 2 (1 / 4 : ℝ) :=
      Real.qaryEntropyBase_strictMonoOn (le_refl 2)
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    linarith
  have hlt2 : symCapacity W < 2 := by
    rw [hcapW_eq, hcapV1]
    have hpos_ent : 0 < Real.qaryEntropyBase 2 (1 / 10 : ℝ) :=
      Real.qaryEntropyBase_pos (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hneWbar : symCapacity Wbar ≠ 0 := by rw [hWbar_R]; exact hpos_R.ne'
  have hrfi := rfI_capacity_achieving W Wbar φ R hWbar_R hcons
  have hrate := tendsto_rfI_totalCodingRate (by norm_num : 0 < 2) Wbar φ R hWbar_R
  rcases hrfi with ⟨_, _, _, _, _, hsum_tend, C, hC_le, hC_tend⟩
  refine ⟨W, Wbar, R, hpos_R, hWbar_R, hstrict, hlt2, hcons,
    fun k ↦ rfIComponentRate_eq_symCapacity Wbar φ R hWbar_R hneWbar k,
    hsum_tend, hrate, C,
    fun n ↦ (hC_le n).trans_eq (by norm_num), hC_tend⟩

end QPSKWitnesses

end Papers.arxiv_2011_10308

end
