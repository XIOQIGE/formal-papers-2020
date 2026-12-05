module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ranvir Rana, Sreeram Kannan, David Tse,
   Pramod Viswanath, "Free2Shard: Adaptive-adversary-resistant sharding via Dynamic Self
   Allocation", arXiv:2005.09610 (v1), https://arxiv.org/abs/2005.09610. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Dynamic Self-Allocation Game and Target Set Definitions

This module defines the vector dynamic Stackelberg game and Euclidean target geometry from
Section 3 (`dynamicSA.tex`) of `arXiv:2005.09610v1`:

- **Allocation simplices**: `IsHonestAlloc`, `IsSubHonestAlloc`, `IsAdvAlloc`, `IsSubAdvAlloc`,
  and the uniform baseline `uniformAlloc`.
- **Per-shard and time-averaged honest fractions**: `honestFrac` and `avgHonestFrac`.
- **Sequential game execution**: non-anticipative `HonestPolicy` / `SubHonestPolicy` and
  adaptive `AdvStrategy`, with `playPrefix`, `playGame`, `gameHonest`, `gameAdv`,
  `gameAvgFrac`, `worstAvgFrac`, `policyWorstCaseValue` ($\psi_{f_t}(T)$), and `optValue`
  ($\psi(T)$).
- **Target convex set and projection**: `targetSet` ($C_h = [h, 1]^K$), `projTargetSet`,
  `shortfallVec` ($u_i = (h - r_i)^+$), and `distSqTargetSet`.

## Main declarations

- `Papers.arxiv_2005_09610.IsHonestAlloc`, `Papers.arxiv_2005_09610.IsSubHonestAlloc`,
  `Papers.arxiv_2005_09610.IsAdvAlloc`, `Papers.arxiv_2005_09610.IsSubAdvAlloc`.
- `Papers.arxiv_2005_09610.honestFrac`, `Papers.arxiv_2005_09610.avgHonestFrac`.
- `Papers.arxiv_2005_09610.HonestPolicy`, `Papers.arxiv_2005_09610.SubHonestPolicy`,
  `Papers.arxiv_2005_09610.AdvStrategy`, `Papers.arxiv_2005_09610.playGame`,
  `Papers.arxiv_2005_09610.policyWorstCaseValue`, `Papers.arxiv_2005_09610.optValue`.
- `Papers.arxiv_2005_09610.targetSet`, `Papers.arxiv_2005_09610.projTargetSet`,
  `Papers.arxiv_2005_09610.shortfallVec`, `Papers.arxiv_2005_09610.distSqTargetSet`.
- `Papers.arxiv_2005_09610.standing_game_nonempty`: joint non-vacuity witness for the
  standing game assumptions.

## Source correspondence

- `dynamicSA.tex:9-34`, `\eqref{eqn:main_function}`: vector dynamic game, `honestFrac`,
  `avgHonestFrac`, `HonestPolicy`, `AdvStrategy`, `policyWorstCaseValue`, `optValue`.
- `dynamicSA.tex:109-132`, `proofs.tex:163-175`: `targetSet`, `projTargetSet`, `shortfallVec`,
  `distSqTargetSet`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2005_09610

open scoped BigOperators

/-! ### Allocation simplices -/

/-- A valid honest allocation across `K` shards summing to total honest power `γ`. -/
def IsHonestAlloc (K : ℕ) (γ : ℝ) (g : Fin K → ℝ) : Prop :=
  (∀ i, 0 ≤ g i) ∧ ∑ i, g i = γ

@[simp]
theorem isHonestAlloc_iff {K : ℕ} {γ : ℝ} {g : Fin K → ℝ} :
    IsHonestAlloc K γ g ↔ (∀ i, 0 ≤ g i) ∧ ∑ i, g i = γ :=
  Iff.rfl

/-- A valid sub-allocation across `K` shards with total honest power at most `γ`. -/
def IsSubHonestAlloc (K : ℕ) (γ : ℝ) (g : Fin K → ℝ) : Prop :=
  (∀ i, 0 ≤ g i) ∧ ∑ i, g i ≤ γ

@[simp]
theorem isSubHonestAlloc_iff {K : ℕ} {γ : ℝ} {g : Fin K → ℝ} :
    IsSubHonestAlloc K γ g ↔ (∀ i, 0 ≤ g i) ∧ ∑ i, g i ≤ γ :=
  Iff.rfl

/-- A valid adversarial allocation across `K` shards summing to total adversarial power `β`. -/
def IsAdvAlloc (K : ℕ) (β : ℝ) (b : Fin K → ℝ) : Prop :=
  (∀ i, 0 ≤ b i) ∧ ∑ i, b i = β

@[simp]
theorem isAdvAlloc_iff {K : ℕ} {β : ℝ} {b : Fin K → ℝ} :
    IsAdvAlloc K β b ↔ (∀ i, 0 ≤ b i) ∧ ∑ i, b i = β :=
  Iff.rfl

/-- A valid sub-allocation for the adversary across `K` shards summing to at most `β`. -/
def IsSubAdvAlloc (K : ℕ) (β : ℝ) (b : Fin K → ℝ) : Prop :=
  (∀ i, 0 ≤ b i) ∧ ∑ i, b i ≤ β

@[simp]
theorem isSubAdvAlloc_iff {K : ℕ} {β : ℝ} {b : Fin K → ℝ} :
    IsSubAdvAlloc K β b ↔ (∀ i, 0 ≤ b i) ∧ ∑ i, b i ≤ β :=
  Iff.rfl

theorem IsHonestAlloc.nonneg {K : ℕ} {γ : ℝ} {g : Fin K → ℝ}
    (hg : IsHonestAlloc K γ g) (i : Fin K) : 0 ≤ g i :=
  hg.1 i

theorem IsHonestAlloc.sum_eq {K : ℕ} {γ : ℝ} {g : Fin K → ℝ}
    (hg : IsHonestAlloc K γ g) : ∑ i, g i = γ :=
  hg.2

theorem IsHonestAlloc.le_total {K : ℕ} {γ : ℝ} {g : Fin K → ℝ}
    (hg : IsHonestAlloc K γ g) (i : Fin K) : g i ≤ γ := by
  calc
    g i ≤ ∑ j, g j := Finset.single_le_sum (fun j _ ↦ hg.1 j) (Finset.mem_univ i)
    _ = γ := hg.2

theorem IsHonestAlloc.isSubHonestAlloc {K : ℕ} {γ : ℝ} {g : Fin K → ℝ}
    (hg : IsHonestAlloc K γ g) : IsSubHonestAlloc K γ g :=
  ⟨hg.1, hg.2.le⟩

theorem IsSubHonestAlloc.nonneg {K : ℕ} {γ : ℝ} {g : Fin K → ℝ}
    (hg : IsSubHonestAlloc K γ g) (i : Fin K) : 0 ≤ g i :=
  hg.1 i

theorem IsSubHonestAlloc.sum_le {K : ℕ} {γ : ℝ} {g : Fin K → ℝ}
    (hg : IsSubHonestAlloc K γ g) : ∑ i, g i ≤ γ :=
  hg.2

theorem IsSubHonestAlloc.le_total {K : ℕ} {γ : ℝ} {g : Fin K → ℝ}
    (hg : IsSubHonestAlloc K γ g) (i : Fin K) : g i ≤ γ := by
  calc
    g i ≤ ∑ j, g j := Finset.single_le_sum (fun j _ ↦ hg.1 j) (Finset.mem_univ i)
    _ ≤ γ := hg.2

theorem IsAdvAlloc.nonneg {K : ℕ} {β : ℝ} {b : Fin K → ℝ}
    (hb : IsAdvAlloc K β b) (i : Fin K) : 0 ≤ b i :=
  hb.1 i

theorem IsAdvAlloc.sum_eq {K : ℕ} {β : ℝ} {b : Fin K → ℝ}
    (hb : IsAdvAlloc K β b) : ∑ i, b i = β :=
  hb.2

theorem IsAdvAlloc.le_total {K : ℕ} {β : ℝ} {b : Fin K → ℝ}
    (hb : IsAdvAlloc K β b) (i : Fin K) : b i ≤ β := by
  calc
    b i ≤ ∑ j, b j := Finset.single_le_sum (fun j _ ↦ hb.1 j) (Finset.mem_univ i)
    _ = β := hb.2

theorem IsAdvAlloc.isSubAdvAlloc {K : ℕ} {β : ℝ} {b : Fin K → ℝ}
    (hb : IsAdvAlloc K β b) : IsSubAdvAlloc K β b :=
  ⟨hb.1, hb.2.le⟩

theorem IsSubAdvAlloc.nonneg {K : ℕ} {β : ℝ} {b : Fin K → ℝ}
    (hb : IsSubAdvAlloc K β b) (i : Fin K) : 0 ≤ b i :=
  hb.1 i

theorem IsSubAdvAlloc.sum_le {K : ℕ} {β : ℝ} {b : Fin K → ℝ}
    (hb : IsSubAdvAlloc K β b) : ∑ i, b i ≤ β :=
  hb.2

/-- Uniform allocation of total power `c` across `K` shards. -/
noncomputable def uniformAlloc (K : ℕ) (c : ℝ) : Fin K → ℝ :=
  fun _ ↦ c / (K : ℝ)

theorem uniformAlloc_def (K : ℕ) (c : ℝ) :
    uniformAlloc K c = fun _ ↦ c / (K : ℝ) := by
  unfold uniformAlloc; rfl

@[simp]
theorem uniformAlloc_apply (K : ℕ) (c : ℝ) (i : Fin K) :
    uniformAlloc K c i = c / (K : ℝ) := by
  unfold uniformAlloc; rfl

/-- Uniform allocation is a valid honest allocation whenever `K > 0` and `γ ≥ 0`. -/
theorem isHonestAlloc_uniformAlloc {K : ℕ} (hK : 0 < K) {γ : ℝ} (hγ : 0 ≤ γ) :
    IsHonestAlloc K γ (uniformAlloc K γ) := by
  refine ⟨fun _ ↦ div_nonneg hγ (Nat.cast_nonneg K), ?_⟩
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  simp only [uniformAlloc_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  exact mul_div_cancel₀ _ hKr

/-- Uniform allocation is a valid adversarial allocation whenever `K > 0` and `β ≥ 0`. -/
theorem isAdvAlloc_uniformAlloc {K : ℕ} (hK : 0 < K) {β : ℝ} (hβ : 0 ≤ β) :
    IsAdvAlloc K β (uniformAlloc K β) := by
  refine ⟨fun _ ↦ div_nonneg hβ (Nat.cast_nonneg K), ?_⟩
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  simp only [uniformAlloc_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  exact mul_div_cancel₀ _ hKr

/-! ### Per-round and time-averaged honest fractions -/

/-- Honest fraction in shard `i` under honest allocation `g` and adversarial allocation `b`,
with totalized value `0` when both `g i` and `b i` vanish. -/
noncomputable def honestFrac {K : ℕ} (g b : Fin K → ℝ) (i : Fin K) : ℝ :=
  g i / (g i + b i)

theorem honestFrac_def {K : ℕ} (g b : Fin K → ℝ) :
    honestFrac g b = fun i ↦ g i / (g i + b i) := by
  unfold honestFrac; rfl

@[simp]
theorem honestFrac_apply {K : ℕ} (g b : Fin K → ℝ) (i : Fin K) :
    honestFrac g b i = g i / (g i + b i) := by
  unfold honestFrac; rfl

theorem honestFrac_nonneg {K : ℕ} {g b : Fin K → ℝ} {i : Fin K}
    (hg : 0 ≤ g i) (hb : 0 ≤ b i) : 0 ≤ honestFrac g b i :=
  div_nonneg hg (add_nonneg hg hb)

theorem honestFrac_le_one {K : ℕ} {g b : Fin K → ℝ} {i : Fin K}
    (hg : 0 ≤ g i) (hb : 0 ≤ b i) : honestFrac g b i ≤ 1 := by
  rw [honestFrac_apply]
  rcases eq_or_lt_of_le (add_nonneg hg hb) with hzero | hpos
  · have hgi : g i = 0 := by linarith
    simp [hgi]
  · exact (div_le_one hpos).mpr (le_add_of_nonneg_right hb)

theorem honestFrac_mem_Icc {K : ℕ} {g b : Fin K → ℝ} {i : Fin K}
    (hg : 0 ≤ g i) (hb : 0 ≤ b i) : honestFrac g b i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨honestFrac_nonneg hg hb, honestFrac_le_one hg hb⟩

theorem honestFrac_zero_left {K : ℕ} {g b : Fin K → ℝ} {i : Fin K} (h : g i = 0) :
    honestFrac g b i = 0 := by
  simp [honestFrac_apply, h]

theorem honestFrac_mono_left {g₁ g₂ b : ℝ} (hg₁ : 0 ≤ g₁) (hg₁₂ : g₁ ≤ g₂) (hb : 0 ≤ b) :
    g₁ / (g₁ + b) ≤ g₂ / (g₂ + b) := by
  rcases eq_or_lt_of_le (add_nonneg hg₁ hb) with h0 | hpos1
  · have hg10 : g₁ = 0 := by linarith
    rw [hg10, zero_div]
    exact div_nonneg (hg₁.trans hg₁₂) (add_nonneg (hg₁.trans hg₁₂) hb)
  · have hpos2 : 0 < g₂ + b := by linarith
    rw [div_le_div_iff₀ hpos1 hpos2]
    nlinarith

theorem honestFrac_antitone_right {g b₁ b₂ : ℝ} (hg : 0 ≤ g) (hb₁ : 0 ≤ b₁) (hb₁₂ : b₁ ≤ b₂) :
    g / (g + b₂) ≤ g / (g + b₁) := by
  rcases eq_or_lt_of_le hg with rfl | hg_pos
  · simp
  · exact div_le_div_of_nonneg_left hg_pos.le (by linarith) (by linarith)

/-- Time-averaged honest fraction of shard `i` over the first `t` rounds (`0` through `t - 1`). -/
noncomputable def avgHonestFrac {K : ℕ} (g b : ℕ → Fin K → ℝ) (t : ℕ) (i : Fin K) : ℝ :=
  (∑ j ∈ Finset.range t, honestFrac (g j) (b j) i) / (t : ℝ)

theorem avgHonestFrac_def {K : ℕ} (g b : ℕ → Fin K → ℝ) (t : ℕ) :
    avgHonestFrac g b t =
      fun i ↦ (∑ j ∈ Finset.range t, honestFrac (g j) (b j) i) / (t : ℝ) := by
  unfold avgHonestFrac; rfl

@[simp]
theorem avgHonestFrac_zero {K : ℕ} (g b : ℕ → Fin K → ℝ) (i : Fin K) :
    avgHonestFrac g b 0 i = 0 := by
  simp [avgHonestFrac]

theorem avgHonestFrac_apply {K : ℕ} (g b : ℕ → Fin K → ℝ) (t : ℕ) (i : Fin K) :
    avgHonestFrac g b t i = (∑ j ∈ Finset.range t, honestFrac (g j) (b j) i) / (t : ℝ) := by
  unfold avgHonestFrac; rfl

theorem avgHonestFrac_nonneg {K : ℕ} {g b : ℕ → Fin K → ℝ} {i : Fin K}
    (hg : ∀ j, 0 ≤ g j i) (hb : ∀ j, 0 ≤ b j i) (t : ℕ) :
    0 ≤ avgHonestFrac g b t i := by
  rw [avgHonestFrac_apply]
  exact div_nonneg (Finset.sum_nonneg fun j _ ↦ honestFrac_nonneg (hg j) (hb j))
    (Nat.cast_nonneg t)

theorem avgHonestFrac_le_one {K : ℕ} {g b : ℕ → Fin K → ℝ} {i : Fin K}
    (hg : ∀ j, 0 ≤ g j i) (hb : ∀ j, 0 ≤ b j i) (t : ℕ) :
    avgHonestFrac g b t i ≤ 1 := by
  rw [avgHonestFrac_apply]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · have htr : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    rw [div_le_one htr]
    calc
      ∑ j ∈ Finset.range t, honestFrac (g j) (b j) i
        ≤ ∑ _j ∈ Finset.range t, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ honestFrac_le_one (hg j) (hb j)
      _ = (t : ℝ) := by simp

theorem avgHonestFrac_succ_rec {K : ℕ} (g b : ℕ → Fin K → ℝ) (t : ℕ) (i : Fin K) :
    ((t + 1 : ℕ) : ℝ) * avgHonestFrac g b (t + 1) i =
      (t : ℝ) * avgHonestFrac g b t i + honestFrac (g t) (b t) i := by
  rw [avgHonestFrac_apply, avgHonestFrac_apply]
  have h1 : ((t + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ h1, Finset.sum_range_succ]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · have h0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ht)
    rw [mul_div_cancel₀ _ h0]

/-! ### Dynamic game policies, execution, and minimax values -/

/-- A non-anticipative honest allocation policy `f_t` choosing a valid honest allocation in
round `t` from the past `t` rounds of honest and adversarial allocations. -/
structure HonestPolicy (K : ℕ) (γ : ℝ) where
  /-- Allocation chosen at round `t` given past `t`-round history. -/
  choose : (t : ℕ) → (Fin t → (Fin K → ℝ) × (Fin K → ℝ)) → (Fin K → ℝ)
  /-- Every chosen allocation lies in the honest allocation simplex. -/
  valid : ∀ t hist, IsHonestAlloc K γ (choose t hist)

/-- A non-anticipative sub-budget honest allocation policy choosing `∑ g_i ≤ γ`. -/
structure SubHonestPolicy (K : ℕ) (γ : ℝ) where
  /-- Sub-allocation chosen at round `t` given past `t`-round history. -/
  choose : (t : ℕ) → (Fin t → (Fin K → ℝ) × (Fin K → ℝ)) → (Fin K → ℝ)
  /-- Every chosen allocation has nonnegative coordinates summing to at most `γ`. -/
  valid : ∀ t hist, IsSubHonestAlloc K γ (choose t hist)

/-- Coerce a full-budget `HonestPolicy` to a `SubHonestPolicy`. -/
def HonestPolicy.toSubHonestPolicy {K : ℕ} {γ : ℝ} (f : HonestPolicy K γ) :
    SubHonestPolicy K γ where
  choose := f.choose
  valid t hist := (f.valid t hist).isSubHonestAlloc

/-- An adaptive adversarial strategy choosing `β(t)` after observing the past history and the
current round's honest allocation `γ(t)`. -/
structure AdvStrategy (K : ℕ) (β : ℝ) where
  /-- Adversarial allocation chosen at round `t` given past history and `g(t)`. -/
  choose : (t : ℕ) → (Fin t → (Fin K → ℝ) × (Fin K → ℝ)) → (Fin K → ℝ) → (Fin K → ℝ)
  /-- Every chosen allocation lies in the adversarial allocation simplex. -/
  valid : ∀ t hist g, IsAdvAlloc K β (choose t hist g)

/-- The static uniform honest policy `γ_i(t) = γ / K`. -/
noncomputable def staticUniformPolicy (K : ℕ) (hK : 0 < K) (γ : ℝ) (hγ : 0 ≤ γ) :
    HonestPolicy K γ where
  choose _ _ := uniformAlloc K γ
  valid _ _ := isHonestAlloc_uniformAlloc hK hγ

@[simp]
theorem staticUniformPolicy_choose (K : ℕ) (hK : 0 < K) (γ : ℝ) (hγ : 0 ≤ γ)
    (t : ℕ) (hist : Fin t → (Fin K → ℝ) × (Fin K → ℝ)) :
    (staticUniformPolicy K hK γ hγ).choose t hist = uniformAlloc K γ := by
  unfold staticUniformPolicy; rfl

/-- The static uniform adversarial strategy `β_i(t) = β / K`. -/
noncomputable def uniformAdvStrategy (K : ℕ) (hK : 0 < K) (β : ℝ) (hβ : 0 ≤ β) :
    AdvStrategy K β where
  choose _ _ _ := uniformAlloc K β
  valid _ _ _ := isAdvAlloc_uniformAlloc hK hβ

@[simp]
theorem uniformAdvStrategy_choose (K : ℕ) (hK : 0 < K) (β : ℝ) (hβ : 0 ≤ β)
    (t : ℕ) (hist : Fin t → (Fin K → ℝ) × (Fin K → ℝ)) (g : Fin K → ℝ) :
    (uniformAdvStrategy K hK β hβ).choose t hist g = uniformAlloc K β := by
  unfold uniformAdvStrategy; rfl

/-- Execute the first `t` rounds (`0` to `t - 1`) of the dynamic game under `(f, a)`. -/
def playPrefix {K : ℕ} {γ β : ℝ} (f : HonestPolicy K γ) (a : AdvStrategy K β) :
    (t : ℕ) → Fin t → (Fin K → ℝ) × (Fin K → ℝ)
  | 0 => Fin.elim0
  | t + 1 =>
    Fin.snoc (playPrefix f a t)
      (let hist := playPrefix f a t
       let g := f.choose t hist
       (g, a.choose t hist g))

/-- Outcome `(γ(t), β(t))` of round `t` under `(f, a)`. -/
def playGame {K : ℕ} {γ β : ℝ} (f : HonestPolicy K γ) (a : AdvStrategy K β) (t : ℕ) :
    (Fin K → ℝ) × (Fin K → ℝ) :=
  let hist := playPrefix f a t
  let g := f.choose t hist
  (g, a.choose t hist g)

@[simp]
theorem playPrefix_zero {K : ℕ} {γ β : ℝ} (f : HonestPolicy K γ) (a : AdvStrategy K β) :
    playPrefix f a 0 = Fin.elim0 := by
  unfold playPrefix; rfl

theorem playPrefix_succ_castSucc {K : ℕ} {γ β : ℝ} (f : HonestPolicy K γ)
    (a : AdvStrategy K β) (t : ℕ) (i : Fin t) :
    playPrefix f a (t + 1) i.castSucc = playPrefix f a t i := by
  rw [playPrefix]
  exact Fin.snoc_castSucc _ _ i

@[simp]
theorem playPrefix_succ_last {K : ℕ} {γ β : ℝ} (f : HonestPolicy K γ)
    (a : AdvStrategy K β) (t : ℕ) :
    playPrefix f a (t + 1) (Fin.last t) = playGame f a t := by
  unfold playPrefix playGame
  exact Fin.snoc_last _ _

theorem playPrefix_eq_playGame {K : ℕ} {γ β : ℝ} (f : HonestPolicy K γ)
    (a : AdvStrategy K β) (t : ℕ) (i : Fin t) :
    playPrefix f a t i = playGame f a i.1 := by
  induction t with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · simpa [playPrefix_succ_castSucc] using ih j

/-- Honest allocation produced at round `t` by `(f, a)`. -/
def gameHonest {K : ℕ} {γ β : ℝ} (f : HonestPolicy K γ) (a : AdvStrategy K β)
    (t : ℕ) : Fin K → ℝ :=
  (playGame f a t).1

/-- Adversarial allocation produced at round `t` by `(f, a)`. -/
def gameAdv {K : ℕ} {γ β : ℝ} (f : HonestPolicy K γ) (a : AdvStrategy K β)
    (t : ℕ) : Fin K → ℝ :=
  (playGame f a t).2

theorem gameHonest_eq {K : ℕ} {γ β : ℝ} (f : HonestPolicy K γ)
    (a : AdvStrategy K β) (t : ℕ) :
    gameHonest f a t = f.choose t (playPrefix f a t) := by
  unfold gameHonest playGame; rfl

theorem gameAdv_eq {K : ℕ} {γ β : ℝ} (f : HonestPolicy K γ)
    (a : AdvStrategy K β) (t : ℕ) :
    gameAdv f a t = a.choose t (playPrefix f a t) (gameHonest f a t) := by
  unfold gameAdv gameHonest playGame; rfl

theorem gameHonest_valid {K : ℕ} {γ β : ℝ} (f : HonestPolicy K γ)
    (a : AdvStrategy K β) (t : ℕ) :
    IsHonestAlloc K γ (gameHonest f a t) := by
  rw [gameHonest_eq]
  exact f.valid t (playPrefix f a t)

theorem gameAdv_valid {K : ℕ} {γ β : ℝ} (f : HonestPolicy K γ)
    (a : AdvStrategy K β) (t : ℕ) :
    IsAdvAlloc K β (gameAdv f a t) := by
  rw [gameAdv_eq]
  exact a.valid t (playPrefix f a t) (gameHonest f a t)

/-- Time-averaged honest fraction vector after `t` rounds under `(f, a)`. -/
noncomputable def gameAvgFrac {K : ℕ} {γ β : ℝ} (f : HonestPolicy K γ)
    (a : AdvStrategy K β) (t : ℕ) : Fin K → ℝ :=
  avgHonestFrac (gameHonest f a) (gameAdv f a) t

theorem gameAvgFrac_def {K : ℕ} {γ β : ℝ} (f : HonestPolicy K γ)
    (a : AdvStrategy K β) (t : ℕ) :
    gameAvgFrac f a t = avgHonestFrac (gameHonest f a) (gameAdv f a) t := by
  unfold gameAvgFrac; rfl

@[simp]
theorem gameAvgFrac_apply {K : ℕ} {γ β : ℝ} (f : HonestPolicy K γ)
    (a : AdvStrategy K β) (t : ℕ) (i : Fin K) :
    gameAvgFrac f a t i = avgHonestFrac (gameHonest f a) (gameAdv f a) t i := by
  unfold gameAvgFrac; rfl

/-- Worst-shard value across `K > 0` shards, using `Finset.inf'` to avoid totalization. -/
noncomputable def worstAvgFrac (K : ℕ) (hK : 0 < K) (v : Fin K → ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hK)) v

theorem worstAvgFrac_def (K : ℕ) (hK : 0 < K) (v : Fin K → ℝ) :
    worstAvgFrac K hK v =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hK)) v := by
  unfold worstAvgFrac; rfl

theorem worstAvgFrac_le {K : ℕ} (hK : 0 < K) (v : Fin K → ℝ) (i : Fin K) :
    worstAvgFrac K hK v ≤ v i := by
  rw [worstAvgFrac_def]
  exact Finset.inf'_le v (Finset.mem_univ i)

theorem le_worstAvgFrac_iff {K : ℕ} (hK : 0 < K) {v : Fin K → ℝ} {c : ℝ} :
    c ≤ worstAvgFrac K hK v ↔ ∀ i, c ≤ v i := by
  simp [worstAvgFrac_def, Finset.le_inf'_iff]

theorem worstAvgFrac_le_avg {K : ℕ} (hK : 0 < K) (v : Fin K → ℝ) :
    worstAvgFrac K hK v ≤ (∑ i : Fin K, v i) / (K : ℝ) := by
  have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  rw [le_div_iff₀ hKr]
  calc
    worstAvgFrac K hK v * (K : ℝ)
      = ∑ _i : Fin K, worstAvgFrac K hK v := by simp [mul_comm]
    _ ≤ ∑ i : Fin K, v i := Finset.sum_le_sum fun i _ ↦ worstAvgFrac_le hK v i

/-- Worst-shard time-averaged honest fraction after `T` rounds under `(f, a)`. -/
noncomputable def gameWorstAvgFrac {K : ℕ} (hK : 0 < K) {γ β : ℝ}
    (f : HonestPolicy K γ) (a : AdvStrategy K β) (T : ℕ) : ℝ :=
  worstAvgFrac K hK (gameAvgFrac f a T)

theorem gameWorstAvgFrac_def {K : ℕ} (hK : 0 < K) {γ β : ℝ}
    (f : HonestPolicy K γ) (a : AdvStrategy K β) (T : ℕ) :
    gameWorstAvgFrac hK f a T = worstAvgFrac K hK (gameAvgFrac f a T) := by
  unfold gameWorstAvgFrac; rfl

theorem gameWorstAvgFrac_nonneg {K : ℕ} (hK : 0 < K) {γ β : ℝ}
    (f : HonestPolicy K γ) (a : AdvStrategy K β) (T : ℕ) :
    0 ≤ gameWorstAvgFrac hK f a T := by
  rw [gameWorstAvgFrac_def, le_worstAvgFrac_iff]
  intro i
  exact avgHonestFrac_nonneg (fun j ↦ (gameHonest_valid f a j).nonneg i)
    (fun j ↦ (gameAdv_valid f a j).nonneg i) T

theorem gameWorstAvgFrac_le_one {K : ℕ} (hK : 0 < K) {γ β : ℝ}
    (f : HonestPolicy K γ) (a : AdvStrategy K β) (T : ℕ) :
    gameWorstAvgFrac hK f a T ≤ 1 := by
  let i0 : Fin K := ⟨0, hK⟩
  rw [gameWorstAvgFrac_def]
  exact (worstAvgFrac_le hK (gameAvgFrac f a T) i0).trans
    (avgHonestFrac_le_one (fun j ↦ (gameHonest_valid f a j).nonneg i0)
      (fun j ↦ (gameAdv_valid f a j).nonneg i0) T)

/-- Worst-case guaranteed time-averaged honest fraction `ψ_{f_t}(T)` for honest policy `f`. -/
noncomputable def policyWorstCaseValue {K : ℕ} (hK : 0 < K) {γ : ℝ} (β : ℝ)
    (f : HonestPolicy K γ) (T : ℕ) : ℝ :=
  sInf (Set.range fun a : AdvStrategy K β ↦ gameWorstAvgFrac hK f a T)

theorem policyWorstCaseValue_def {K : ℕ} (hK : 0 < K) {γ : ℝ} (β : ℝ)
    (f : HonestPolicy K γ) (T : ℕ) :
    policyWorstCaseValue hK β f T =
      sInf (Set.range fun a : AdvStrategy K β ↦ gameWorstAvgFrac hK f a T) := by
  unfold policyWorstCaseValue; rfl

theorem policyWorstCaseValue_le_game {K : ℕ} (hK : 0 < K) {γ β : ℝ}
    (f : HonestPolicy K γ) (a : AdvStrategy K β) (T : ℕ) :
    policyWorstCaseValue hK β f T ≤ gameWorstAvgFrac hK f a T := by
  rw [policyWorstCaseValue_def]
  refine csInf_le ⟨0, ?_⟩ ⟨a, rfl⟩
  rintro _ ⟨a', rfl⟩
  exact gameWorstAvgFrac_nonneg hK f a' T

theorem le_policyWorstCaseValue_iff {K : ℕ} (hK : 0 < K) {γ β : ℝ}
    (hβ : 0 ≤ β) (f : HonestPolicy K γ) (T : ℕ) {c : ℝ} :
    c ≤ policyWorstCaseValue hK β f T ↔
      ∀ a : AdvStrategy K β, c ≤ gameWorstAvgFrac hK f a T := by
  refine ⟨fun hc a ↦ hc.trans (policyWorstCaseValue_le_game hK f a T), fun hc ↦ ?_⟩
  rw [policyWorstCaseValue_def]
  refine le_csInf ⟨_, ⟨uniformAdvStrategy K hK β hβ, rfl⟩⟩ ?_
  rintro _ ⟨a, rfl⟩
  exact hc a

theorem policyWorstCaseValue_nonneg {K : ℕ} (hK : 0 < K) {γ β : ℝ}
    (hβ : 0 ≤ β) (f : HonestPolicy K γ) (T : ℕ) :
    0 ≤ policyWorstCaseValue hK β f T :=
  (le_policyWorstCaseValue_iff hK hβ f T).mpr fun a ↦ gameWorstAvgFrac_nonneg hK f a T

theorem policyWorstCaseValue_le_one {K : ℕ} (hK : 0 < K) {γ β : ℝ}
    (hβ : 0 ≤ β) (f : HonestPolicy K γ) (T : ℕ) :
    policyWorstCaseValue hK β f T ≤ 1 :=
  (policyWorstCaseValue_le_game hK f (uniformAdvStrategy K hK β hβ) T).trans
    (gameWorstAvgFrac_le_one hK f _ T)

/-- Optimal minimax worst-shard honest fraction `ψ(T)` over all non-anticipative honest
policies `HonestPolicy K γ`. -/
noncomputable def optValue (K : ℕ) (hK : 0 < K) (γ β : ℝ) (T : ℕ) : ℝ :=
  sSup (Set.range fun f : HonestPolicy K γ ↦ policyWorstCaseValue hK β f T)

theorem optValue_def (K : ℕ) (hK : 0 < K) (γ β : ℝ) (T : ℕ) :
    optValue K hK γ β T =
      sSup (Set.range fun f : HonestPolicy K γ ↦ policyWorstCaseValue hK β f T) := by
  unfold optValue; rfl

theorem policyWorstCaseValue_le_optValue {K : ℕ} (hK : 0 < K) {γ β : ℝ}
    (hβ : 0 ≤ β) (f : HonestPolicy K γ) (T : ℕ) :
    policyWorstCaseValue hK β f T ≤ optValue K hK γ β T := by
  rw [optValue_def]
  refine le_csSup ⟨1, ?_⟩ ⟨f, rfl⟩
  rintro _ ⟨f', rfl⟩
  exact policyWorstCaseValue_le_one hK hβ f' T

theorem optValue_le_iff {K : ℕ} (hK : 0 < K) {γ β : ℝ}
    (hγ : 0 ≤ γ) (T : ℕ) {c : ℝ} :
    optValue K hK γ β T ≤ c ↔
      ∀ f : HonestPolicy K γ, policyWorstCaseValue hK β f T ≤ c := by
  have h_le_one : ∀ f' : HonestPolicy K γ, policyWorstCaseValue hK β f' T ≤ 1 := by
    intro f'
    by_cases hβ : 0 ≤ β
    · exact policyWorstCaseValue_le_one hK hβ f' T
    · have hempty : IsEmpty (AdvStrategy K β) := ⟨fun a ↦ by
        have hvalid := a.valid 0 Fin.elim0 (fun _ ↦ 0)
        have hnonneg : 0 ≤ ∑ i, a.choose 0 Fin.elim0 (fun _ ↦ 0) i :=
          Finset.sum_nonneg fun i _ ↦ hvalid.1 i
        linarith [hvalid.2]⟩
      have hrange : (Set.range fun a : AdvStrategy K β ↦ gameWorstAvgFrac hK f' a T) = ∅ :=
        Set.range_eq_empty _
      rw [policyWorstCaseValue_def, hrange, Real.sInf_empty]
      norm_num
  rw [optValue_def]
  refine ⟨fun hc f ↦ ?_, fun hc ↦ ?_⟩
  · refine le_trans (le_csSup ⟨1, ?_⟩ (Set.mem_range_self f)) hc
    rintro _ ⟨f', rfl⟩
    exact h_le_one f'
  · refine csSup_le ⟨_, ⟨staticUniformPolicy K hK γ hγ, rfl⟩⟩ ?_
    rintro _ ⟨f, rfl⟩
    exact hc f

/-! ### Target convex set `C_h`, projection, and shortfall vector -/

/-- Target hypercube `C_h = [h, 1]^K` in `EuclideanSpace ℝ (Fin K)`. -/
def targetSet (K : ℕ) (h : ℝ) : Set (EuclideanSpace ℝ (Fin K)) :=
  {x | ∀ i, x i ∈ Set.Icc h 1}

@[simp]
theorem mem_targetSet_iff {K : ℕ} {h : ℝ} {x : EuclideanSpace ℝ (Fin K)} :
    x ∈ targetSet K h ↔ ∀ i, h ≤ x i ∧ x i ≤ 1 :=
  Iff.rfl

theorem convex_targetSet (K : ℕ) (h : ℝ) : Convex ℝ (targetSet K h) := by
  intro x hx y hy a b ha hb hab i
  obtain ⟨hx0, hx1⟩ := mem_targetSet_iff.mp hx i
  obtain ⟨hy0, hy1⟩ := mem_targetSet_iff.mp hy i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Set.mem_Icc]
  constructor <;> nlinarith

theorem isClosed_targetSet (K : ℕ) (h : ℝ) : IsClosed (targetSet K h) := by
  have h_eq : targetSet K h = ⋂ i : Fin K, {x : EuclideanSpace ℝ (Fin K) | x i ∈ Set.Icc h 1} := by
    ext x
    simp [targetSet]
  rw [h_eq]
  refine isClosed_iInter fun i ↦ ?_
  exact isClosed_Icc.preimage (EuclideanSpace.proj i).continuous

/-- Coordinatewise Euclidean projection onto the hypercube `C_h = [h, 1]^K`. -/
noncomputable def projTargetSet (K : ℕ) (h : ℝ) (x : EuclideanSpace ℝ (Fin K)) :
    EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 (fun i ↦ min 1 (max h (x i)))

theorem projTargetSet_def (K : ℕ) (h : ℝ) (x : EuclideanSpace ℝ (Fin K)) :
    projTargetSet K h x = WithLp.toLp 2 (fun i ↦ min 1 (max h (x i))) := by
  unfold projTargetSet; rfl

@[simp]
theorem projTargetSet_apply (K : ℕ) (h : ℝ) (x : EuclideanSpace ℝ (Fin K)) (i : Fin K) :
    projTargetSet K h x i = min 1 (max h (x i)) := by
  unfold projTargetSet; rfl

theorem projTargetSet_mem_of_le_one {K : ℕ} {h : ℝ} (hh : h ≤ 1)
    (x : EuclideanSpace ℝ (Fin K)) :
    projTargetSet K h x ∈ targetSet K h := by
  intro i
  simp only [projTargetSet_apply, Set.mem_Icc]
  exact ⟨le_min hh (le_max_left _ _), min_le_left _ _⟩

/-- `projTargetSet` is the unique nearest point in `C_h = [h, 1]^K` for any `h ≤ 1`. -/
theorem projTargetSet_is_nearest {K : ℕ} {h : ℝ} (hh : h ≤ 1)
    (x : EuclideanSpace ℝ (Fin K)) {y : EuclideanSpace ℝ (Fin K)} (hy : y ∈ targetSet K h) :
    ‖x - projTargetSet K h x‖ ≤ ‖x - y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hyi := hy i
  simp only [PiLp.sub_apply, projTargetSet_apply]
  have hpi : |x i - min 1 (max h (x i))| ≤ |x i - y i| := by
    rcases le_total (x i) h with hxh | hhx
    · have hmax : max h (x i) = h := max_eq_left hxh
      have hmin : min 1 h = h := min_eq_right hh
      rw [hmax, hmin, abs_of_nonpos (sub_nonpos.mpr hxh),
        abs_of_nonpos (sub_nonpos.mpr (hxh.trans hyi.1))]
      linarith [hyi.1]
    · rcases le_total (x i) 1 with hx1 | h1x
      · have hmax : max h (x i) = x i := max_eq_right hhx
        have hmin : min 1 (x i) = x i := min_eq_right hx1
        rw [hmax, hmin, sub_self, abs_zero]
        exact abs_nonneg _
      · have hmax : max h (x i) = x i := max_eq_right hhx
        have hmin : min 1 (x i) = 1 := min_eq_left h1x
        rw [hmax, hmin, abs_of_nonneg (sub_nonneg.mpr h1x),
          abs_of_nonneg (sub_nonneg.mpr (hyi.2.trans h1x))]
        linarith [hyi.2]
  simpa only [sq_abs] using sq_le_sq.mpr hpi

/-- Shortfall vector `u_i = (h - r_i)^+` relative to target `h`. -/
def shortfallVec {K : ℕ} (h : ℝ) (r : Fin K → ℝ) : Fin K → ℝ :=
  fun i ↦ max (h - r i) 0

theorem shortfallVec_def {K : ℕ} (h : ℝ) (r : Fin K → ℝ) :
    shortfallVec h r = fun i ↦ max (h - r i) 0 := by
  unfold shortfallVec; rfl

@[simp]
theorem shortfallVec_apply {K : ℕ} (h : ℝ) (r : Fin K → ℝ) (i : Fin K) :
    shortfallVec h r i = max (h - r i) 0 := by
  unfold shortfallVec; rfl

theorem shortfallVec_nonneg {K : ℕ} (h : ℝ) (r : Fin K → ℝ) (i : Fin K) :
    0 ≤ shortfallVec h r i :=
  le_max_right _ _

/-- Squared Euclidean distance from `r` to `C_h`. -/
noncomputable def distSqTargetSet (K : ℕ) (h : ℝ) (r : Fin K → ℝ) : ℝ :=
  ‖WithLp.toLp 2 r - projTargetSet K h (WithLp.toLp 2 r)‖ ^ 2

theorem distSqTargetSet_def (K : ℕ) (h : ℝ) (r : Fin K → ℝ) :
    distSqTargetSet K h r = ‖WithLp.toLp 2 r - projTargetSet K h (WithLp.toLp 2 r)‖ ^ 2 := by
  unfold distSqTargetSet; rfl

theorem distSqTargetSet_nonneg (K : ℕ) (h : ℝ) (r : Fin K → ℝ) :
    0 ≤ distSqTargetSet K h r :=
  sq_nonneg _

theorem projTargetSet_sub_eq_shortfall {K : ℕ} {h : ℝ} (hh : h ≤ 1)
    {r : Fin K → ℝ} (hr : ∀ i, r i ≤ 1) (i : Fin K) :
    projTargetSet K h (WithLp.toLp 2 r) i - r i = shortfallVec h r i := by
  simp only [projTargetSet_apply, shortfallVec_apply]
  change min 1 (max h (r i)) - r i = max (h - r i) 0
  have hmin : min 1 (max h (r i)) = max h (r i) := min_eq_right (max_le hh (hr i))
  rw [hmin]
  rcases le_total (r i) h with hrh | hhr
  · rw [max_eq_left hrh, max_eq_left (sub_nonneg.mpr hrh)]
  · rw [max_eq_right hhr, max_eq_right (sub_nonpos.mpr hhr), sub_self]

theorem distSqTargetSet_eq_sum_sq_shortfall {K : ℕ} {h : ℝ} (hh : h ≤ 1)
    {r : Fin K → ℝ} (hr : ∀ i, r i ≤ 1) :
    distSqTargetSet K h r = ∑ i : Fin K, (shortfallVec h r i) ^ 2 := by
  rw [distSqTargetSet_def, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub := projTargetSet_sub_eq_shortfall hh hr i
  simp only [PiLp.sub_apply]
  change (r i - projTargetSet K h (WithLp.toLp 2 r) i) ^ 2 = (shortfallVec h r i) ^ 2
  rw [← hsub]
  ring

theorem distSqTargetSet_le_sum_sq_sub {K : ℕ} {h : ℝ} (hh : h ≤ 1)
    {r y : Fin K → ℝ} (hy : WithLp.toLp 2 y ∈ targetSet K h) :
    distSqTargetSet K h r ≤ ∑ i : Fin K, (r i - y i) ^ 2 := by
  have hnear := projTargetSet_is_nearest hh (WithLp.toLp 2 r) hy
  have hsq : distSqTargetSet K h r ≤ ‖WithLp.toLp 2 r - WithLp.toLp 2 y‖ ^ 2 := by
    rw [distSqTargetSet_def]
    exact sq_le_sq' (by linarith [norm_nonneg (WithLp.toLp 2 r -
      projTargetSet K h (WithLp.toLp 2 r))]) hnear
  rwa [EuclideanSpace.real_norm_sq_eq] at hsq

theorem shortfall_le_sqrt_distSq {K : ℕ} (hK : 0 < K) {h : ℝ} (hh : h ≤ 1)
    {r : Fin K → ℝ} (hr : ∀ i, r i ≤ 1) :
    h - worstAvgFrac K hK r ≤ √(distSqTargetSet K h r) := by
  rcases le_or_gt (h - worstAvgFrac K hK r) 0 with hnonpos | hpos
  · exact hnonpos.trans (Real.sqrt_nonneg _)
  · rw [distSqTargetSet_eq_sum_sq_shortfall hh hr]
    refine Real.le_sqrt_of_sq_le ?_
    have hne : (Finset.univ : Finset (Fin K)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hK)
    obtain ⟨i0, hi0_mem, hi0_eq⟩ := Finset.exists_mem_eq_inf' hne r
    have hw : worstAvgFrac K hK r = r i0 := by
      rw [worstAvgFrac_def]
      exact hi0_eq
    have hshort : shortfallVec h r i0 = h - worstAvgFrac K hK r := by
      rw [shortfallVec_apply, hw]
      exact max_eq_left (by linarith)
    calc
      (h - worstAvgFrac K hK r) ^ 2
        = (shortfallVec h r i0) ^ 2 := by rw [hshort]
      _ ≤ ∑ i : Fin K, (shortfallVec h r i) ^ 2 :=
          Finset.single_le_sum (fun i _ ↦ sq_nonneg _) hi0_mem

/-- Joint non-vacuity witness: standing game parameters `(K = 2, γ = 1/2, β = 1/2, T = 10)`
admit valid honest and adversarial strategies with `policyWorstCaseValue` matching `1/2`. -/
theorem standing_game_nonempty :
    ∃ (K T : ℕ) (hK : 0 < K) (γ β : ℝ) (f : HonestPolicy K γ) (a : AdvStrategy K β),
      0 < γ ∧ 0 < β ∧ γ + β = 1 ∧ 0 < T ∧
      0 ≤ policyWorstCaseValue hK β f T ∧
      gameWorstAvgFrac hK f a T = 1 / 2 ∧
      projTargetSet K γ (WithLp.toLp 2 (gameAvgFrac f a T)) ∈ targetSet K γ := by
  have hK : (0 : ℕ) < 2 := by decide
  let f := staticUniformPolicy 2 hK (1 / 2) (by norm_num)
  let a := uniformAdvStrategy 2 hK (1 / 2) (by norm_num)
  refine ⟨2, 10, hK, 1 / 2, 1 / 2, f, a, by norm_num, by norm_num, by norm_num,
    by decide, policyWorstCaseValue_nonneg hK (by norm_num) f 10, ?_,
    projTargetSet_mem_of_le_one (by norm_num) _⟩
  have hr : ∀ t i, honestFrac (gameHonest f a t) (gameAdv f a t) i = 1 / 2 := by
    intro t i
    rw [honestFrac_apply, gameHonest_eq, gameAdv_eq]
    simp [f, a]
  have havg : ∀ i, gameAvgFrac f a 10 i = 1 / 2 := by
    intro i
    rw [gameAvgFrac_apply, avgHonestFrac_apply]
    simp only [hr]
    norm_num
  rw [gameWorstAvgFrac_def, worstAvgFrac_def]
  have hfun : gameAvgFrac f a 10 = fun _ ↦ (1 / 2 : ℝ) := funext havg
  rw [hfun]
  simp

end Papers.arxiv_2005_09610
