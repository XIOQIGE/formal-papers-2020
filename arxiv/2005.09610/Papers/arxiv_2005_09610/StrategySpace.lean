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

public import Papers.arxiv_2005_09610.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Strategy Space Inequalities and Top-`s` Allocations

This module formalizes the strategy space inequalities, top-`s` order-statistics truncation,
floored distributed allocation policy `f2sDistAlloc`, and Case-1 discrepancy witnesses for the
`1/(1+q/γ)` normalization factor from `dynamicSA.tex` and `proofs.tex` of `arXiv:2005.09610v1`:

- **Cauchy–Schwarz adversarial lower bound**: `sum_weighted_honestFrac_ge_sq` proves
  $(\sum_i \sqrt{u_i g_i})^2 \le (\sum_i u_i \frac{g_i}{g_i + b_i}) \sum_i (g_i + b_i)$ for all
  nonnegative `u, g, b`, yielding `sum_weighted_honestFrac_ge_sq_of_subAlloc` under
  `γ + β ≤ 1`, together with the Lagrangian interiority attainability lemma
  `sum_weighted_honestFrac_attainable`.
- **Top-`s` order-statistics truncation (`eqn:ssi1`)**: `topSSet`, `truncShortfall`, and
  `f2sTopSAlloc` satisfy `topSSet_card`, `topSSet_mem_le`, `topSSet_sum_ge`,
  `isHonestAlloc_f2sTopSAlloc`, and `eqn_ssi1`.
- **Projected / floored top-`s` allocation (`eq:trip`, Modified SSI)**: `f2sDistAlloc`
  satisfies `f2sDistAlloc_ge_floor_of_mem`, `isSubHonestAlloc_f2sDistAlloc`, and
  `modified_strategy_space_ineq` with the exact factor `1 / (1 + q / γ)`.
- **Parameterizations and Case-1 discrepancies**: `distAlloc_floor_eq_of_repaired_q` gives the sharp
  choice `q = γ * b / (γ - b)` (`0 ≤ b < γ`), while `distAlloc_floor_ge_iff_half_le` proves
  that `q = b / (1 - 2 * b)` (`0 < b < 1 / 2`) satisfies the `b / s` floor bound if and only
  if `γ ≥ 1 / 2`. Counterexamples `erratum_dynamicSA_line212_factor_false` and
  `erratum_proofs_line112_small_gamma_false` witness the source misstatements.

## Main declarations

- `Papers.arxiv_2005_09610.sum_weighted_honestFrac_ge_sq`,
  `Papers.arxiv_2005_09610.sum_weighted_honestFrac_ge_sq_of_subAlloc`,
  `Papers.arxiv_2005_09610.sum_weighted_honestFrac_attainable`.
- `Papers.arxiv_2005_09610.topSSet`, `Papers.arxiv_2005_09610.truncShortfall`,
  `Papers.arxiv_2005_09610.f2sTopSAlloc`,
  `Papers.arxiv_2005_09610.isHonestAlloc_f2sTopSAlloc`,
  `Papers.arxiv_2005_09610.eqn_ssi1`.
- `Papers.arxiv_2005_09610.f2sDistAlloc`,
  `Papers.arxiv_2005_09610.f2sDistAlloc_ge_floor_of_mem`,
  `Papers.arxiv_2005_09610.isSubHonestAlloc_f2sDistAlloc`,
  `Papers.arxiv_2005_09610.modified_strategy_space_ineq`.
- `Papers.arxiv_2005_09610.distAlloc_floor_eq_of_repaired_q`,
  `Papers.arxiv_2005_09610.distAlloc_floor_ge_iff_half_le`,
  `Papers.arxiv_2005_09610.erratum_dynamicSA_line212_factor_false`,
  `Papers.arxiv_2005_09610.erratum_proofs_line112_small_gamma_false`,
  `Papers.arxiv_2005_09610.strategySpace_nonempty`.

## Source correspondence

- `proofs.tex:66-83`: `sum_weighted_honestFrac_ge_sq`, `sum_weighted_honestFrac_attainable`.
- `dynamicSA.tex:217-220`, `proofs.tex:85-100`, `\eqref{eqn:ssi1}`, `\eqref{eqn:ssp}`:
  `topSSet`, `truncShortfall`, `f2sTopSAlloc`, `eqn_ssi1`.
- `dynamicSA.tex:189-225`, `proofs.tex:102-120`, `\eqref{eq:trip}`: `f2sDistAlloc`,
  `isSubHonestAlloc_f2sDistAlloc`, `modified_strategy_space_ineq`,
  `distAlloc_floor_eq_of_repaired_q`, `distAlloc_floor_ge_iff_half_le`.

## Formalization notes

- Case 1 (`dynamicSA.tex:212`): writes `1 / (1 - 2 * q)` instead of `1 / (1 + 2 * q)` (or
  `1 / (1 + q / γ)`); for `q = 1 / 4`, `s = K > 0`, `γ = 1 / 2`, this yields `1 > γ`,
  contradicting `\eqref{eq:info_theoretic_1}` (`erratum_dynamicSA_line212_factor_false`).
- Case 1 (`proofs.tex:112, 118, 161`, cf. `systemView.tex:24`): uses `q / γ ≤ 2 * q` and
  `1 / (1 + q / γ) ≥ 1 / (1 + 2 * q) = 1 - 2 * b`, which holds for `b > 0` if and only if
  `γ ≥ 1 / 2`, failing for small minority `γ = 1 / 10` (`distAlloc_floor_ge_iff_half_le`,
  `erratum_proofs_line112_small_gamma_false`).
-/

public section

namespace Papers.arxiv_2005_09610

open scoped BigOperators

/-! ### Cauchy–Schwarz adversarial lower bound -/

/-- For any nonnegative weight vector `u`, honest allocation `g`, and adversarial allocation `b`,
Cauchy–Schwarz gives `(∑ i, √(u i * g i)) ^ 2 ≤ (∑ i, u i * honestFrac g b i) * ∑ i, (g i + b i)`.
Unlike the unconstrained Lagrange stationary-point calculation, this holds uniformly for all
`b ≥ 0`, even when boundary constraints `b_i = 0` are active. -/
theorem sum_weighted_honestFrac_ge_sq {K : ℕ} {u g b : Fin K → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hg : ∀ i, 0 ≤ g i) (hb : ∀ i, 0 ≤ b i) :
    (∑ i : Fin K, √(u i * g i)) ^ 2 ≤
      (∑ i : Fin K, u i * honestFrac g b i) * ∑ i : Fin K, (g i + b i) := by
  let A : Fin K → ℝ := fun i ↦ √(u i * honestFrac g b i)
  let B : Fin K → ℝ := fun i ↦ √(g i + b i)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K)) A B
  have hAB : ∀ i : Fin K, A i * B i = √(u i * g i) := by
    intro i
    have hfrac : 0 ≤ u i * honestFrac g b i :=
      mul_nonneg (hu i) (honestFrac_nonneg (hg i) (hb i))
    have hsum : 0 ≤ g i + b i := add_nonneg (hg i) (hb i)
    rcases eq_or_lt_of_le hsum with h0 | hpos
    · have hg0 : g i = 0 := by linarith [hg i, hb i]
      have hb0 : b i = 0 := by linarith [hg i, hb i]
      simp [A, B, hg0, hb0]
    · dsimp only [A, B]
      rw [← Real.sqrt_mul hfrac, honestFrac_apply]
      congr 1
      field_simp [hpos.ne']
  have hA2 : ∀ i : Fin K, A i ^ 2 = u i * honestFrac g b i := fun i ↦
    Real.sq_sqrt (mul_nonneg (hu i) (honestFrac_nonneg (hg i) (hb i)))
  have hB2 : ∀ i : Fin K, B i ^ 2 = g i + b i := fun i ↦
    Real.sq_sqrt (add_nonneg (hg i) (hb i))
  calc
    (∑ i : Fin K, √(u i * g i)) ^ 2
      = (∑ i : Fin K, A i * B i) ^ 2 := by
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ (hAB i).symm
    _ ≤ (∑ i : Fin K, A i ^ 2) * ∑ i : Fin K, B i ^ 2 := hCS
    _ = (∑ i : Fin K, u i * honestFrac g b i) * ∑ i : Fin K, (g i + b i) := by
          congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by first | exact hA2 i | exact hB2 i

/-- Upper-bounded total power variant of `sum_weighted_honestFrac_ge_sq`. -/
theorem sum_weighted_honestFrac_ge_sq_of_sum_le {K : ℕ} {u g b : Fin K → ℝ} {M : ℝ}
    (hu : ∀ i, 0 ≤ u i) (hg : ∀ i, 0 ≤ g i) (hb : ∀ i, 0 ≤ b i)
    (hM : ∑ i : Fin K, (g i + b i) ≤ M) :
    (∑ i : Fin K, √(u i * g i)) ^ 2 ≤ (∑ i : Fin K, u i * honestFrac g b i) * M := by
  have hnonneg : 0 ≤ ∑ i : Fin K, u i * honestFrac g b i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hu i) (honestFrac_nonneg (hg i) (hb i))
  exact (sum_weighted_honestFrac_ge_sq hu hg hb).trans (mul_le_mul_of_nonneg_left hM hnonneg)

/-- Cauchy–Schwarz adversarial lower bound under sub-budget honest and adversarial allocations
with `γ + β ≤ 1`: `(∑ i, √(u i * g i)) ^ 2 ≤ ∑ i, u i * honestFrac g b i`. -/
theorem sum_weighted_honestFrac_ge_sq_of_subAlloc {K : ℕ} {γ β : ℝ} {u g b : Fin K → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hg : IsSubHonestAlloc K γ g) (hb : IsSubAdvAlloc K β b)
    (hγβ : γ + β ≤ 1) :
    (∑ i : Fin K, √(u i * g i)) ^ 2 ≤ ∑ i : Fin K, u i * honestFrac g b i := by
  have hsum : ∑ i : Fin K, (g i + b i) ≤ 1 := by
    rw [Finset.sum_add_distrib]
    exact (add_le_add hg.sum_le hb.sum_le).trans hγβ
  simpa only [mul_one] using sum_weighted_honestFrac_ge_sq_of_sum_le hu hg.nonneg hb.nonneg hsum

/-- Companion Lagrangian attainability lemma: when `S := ∑ i, √(u i * g i) > 0` and the
interiority condition `∀ i, S * g i ≤ (γ + β) * √(u i * g i)` holds, the explicit allocation
`b i := (γ + β) * √(u i * g i) / S - g i` lies in `IsAdvAlloc K β b` and achieves exact
equality in the Cauchy–Schwarz lower bound. -/
theorem sum_weighted_honestFrac_attainable {K : ℕ} {γ β : ℝ} {u g : Fin K → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hg : IsHonestAlloc K γ g)
    (hS : 0 < ∑ i : Fin K, √(u i * g i))
    (hint : ∀ i, (∑ j : Fin K, √(u j * g j)) * g i ≤ (γ + β) * √(u i * g i)) :
    let S : ℝ := ∑ j : Fin K, √(u j * g j)
    let b : Fin K → ℝ := fun i ↦ (γ + β) * √(u i * g i) / S - g i
    IsAdvAlloc K β b ∧ 0 < γ + β ∧
      (∑ i : Fin K, u i * honestFrac g b i) * (γ + β) = S ^ 2 := by
  intro S b
  have hb_nonneg : ∀ i, 0 ≤ b i := fun i ↦ by
    rw [show b i = (γ + β) * √(u i * g i) / S - g i from rfl, sub_nonneg, le_div_iff₀ hS,
      mul_comm (g i) S]
    exact hint i
  have hb_sum : ∑ i : Fin K, b i = β := by
    simp only [b, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    change (γ + β) * S / S - ∑ i : Fin K, g i = β
    rw [mul_div_cancel_right₀ _ hS.ne', hg.sum_eq]
    ring
  have hpos_sum : 0 < γ + β := by
    by_contra hle
    have hnonpos : γ + β ≤ 0 := le_of_not_gt hle
    have hle0 : ∀ i, S * g i ≤ 0 := fun i ↦
      (hint i).trans (mul_nonpos_of_nonpos_of_nonneg hnonpos (Real.sqrt_nonneg _))
    have hg0 : ∀ i, g i = 0 := fun i ↦
      le_antisymm (nonpos_of_mul_nonpos_right (hle0 i) hS) (hg.nonneg i)
    have hS0 : S = 0 := by simp [S, hg0]
    linarith
  have hterm : ∀ i : Fin K, u i * honestFrac g b i = S / (γ + β) * √(u i * g i) := by
    intro i
    rcases eq_or_lt_of_le (hg.nonneg i) with hg0 | hgpos
    · simp [← hg0]
    · have hint_pos : 0 < (γ + β) * √(u i * g i) := lt_of_lt_of_le (mul_pos hS hgpos) (hint i)
      have hsqrt_pos : 0 < √(u i * g i) := pos_of_mul_pos_right hint_pos hpos_sum.le
      have hden : g i + b i = (γ + β) * √(u i * g i) / S := by dsimp [b]; ring
      have hsq : √(u i * g i) ^ 2 = u i * g i :=
        Real.sq_sqrt (mul_nonneg (hu i) (hg.nonneg i))
      rw [honestFrac_apply, hden]
      field_simp [hpos_sum.ne', hsqrt_pos.ne', hS.ne']
      nlinarith [hsq]
  refine ⟨isAdvAlloc_iff.mpr ⟨hb_nonneg, hb_sum⟩, hpos_sum, ?_⟩
  simp only [hterm, ← Finset.mul_sum]
  change (S / (γ + β) * S) * (γ + β) = S ^ 2
  field_simp [hpos_sum.ne']

/-! ### Top-`s` order-statistics truncation (`eqn:ssi1`) -/

private def topSRel {K : ℕ} (u : Fin K → ℝ) (a b : Fin K) : Prop :=
  u b < u a ∨ (u b = u a ∧ a ≤ b)

private theorem topSRel_trans {K : ℕ} (u : Fin K → ℝ) : IsTrans (Fin K) (topSRel u) where
  trans _ _ _ hab hbc := by
    rcases hab with hab | ⟨_, hab_le⟩ <;> rcases hbc with hbc | ⟨_, hbc_le⟩
    · exact Or.inl (lt_trans hbc hab)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, hab_le.trans hbc_le⟩

private theorem topSRel_antisymm {K : ℕ} (u : Fin K → ℝ) : Std.Antisymm (topSRel u) where
  antisymm _ _ hab hba := by
    rcases hab with hab | ⟨_, hab_le⟩ <;> rcases hba with hba | ⟨_, hba_le⟩
    · linarith
    · linarith
    · linarith
    · exact le_antisymm hab_le hba_le

private theorem topSRel_total {K : ℕ} (u : Fin K → ℝ) : Std.Total (topSRel u) where
  total a b := by
    rcases lt_trichotomy (u a) (u b) with hlt | heq | hgt
    · exact Or.inr (Or.inl hlt)
    · rcases le_total a b with hab | hba
      · exact Or.inl (Or.inr ⟨heq.symm, hab⟩)
      · exact Or.inr (Or.inr ⟨heq, hba⟩)
    · exact Or.inl (Or.inl hgt)

private theorem topSRel_le {K : ℕ} {u : Fin K → ℝ} {a b : Fin K} (h : topSRel u a b) :
    u b ≤ u a := by
  rcases h with h | ⟨h, _⟩ <;> linarith

private noncomputable def topSList {K : ℕ} (u : Fin K → ℝ) : List (Fin K) :=
  @Finset.sort (Fin K) Finset.univ (topSRel u)
    (Classical.decRel _) (topSRel_trans u) (topSRel_antisymm u) (topSRel_total u)

private theorem topSList_nodup {K : ℕ} (u : Fin K → ℝ) : (topSList u).Nodup := by
  classical
  exact @Finset.sort_nodup (Fin K) Finset.univ (topSRel u)
    (Classical.decRel _) (topSRel_trans u) (topSRel_antisymm u) (topSRel_total u)

private theorem topSList_length {K : ℕ} (u : Fin K → ℝ) : (topSList u).length = K := by
  classical
  rw [topSList, @Finset.length_sort (Fin K) Finset.univ (topSRel u)
    (Classical.decRel _) (topSRel_trans u) (topSRel_antisymm u) (topSRel_total u),
    Finset.card_fin]

private theorem mem_topSList {K : ℕ} (u : Fin K → ℝ) (i : Fin K) : i ∈ topSList u := by
  classical
  rw [topSList, @Finset.mem_sort (Fin K) Finset.univ (topSRel u)
    (Classical.decRel _) (topSRel_trans u) (topSRel_antisymm u) (topSRel_total u)]
  exact Finset.mem_univ i

private theorem topSList_pairwise {K : ℕ} (u : Fin K → ℝ) :
    (topSList u).Pairwise (topSRel u) := by
  classical
  exact @Finset.pairwise_sort (Fin K) Finset.univ (topSRel u)
    (Classical.decRel _) (topSRel_trans u) (topSRel_antisymm u) (topSRel_total u)

/-- Indices of the highest `s` order statistics of `u : Fin K → ℝ` (ties broken by index). -/
noncomputable def topSSet {K : ℕ} (s : ℕ) (u : Fin K → ℝ) : Finset (Fin K) :=
  ((topSList u).take s).toFinset

theorem topSSet_card {K : ℕ} (s : ℕ) (u : Fin K → ℝ) : (topSSet s u).card = min s K := by
  rw [topSSet, List.toFinset_card_of_nodup (List.Pairwise.take (topSList_nodup u)),
    List.length_take, topSList_length]

theorem topSSet_card_le {K : ℕ} (s : ℕ) (u : Fin K → ℝ) : (topSSet s u).card ≤ s :=
  (topSSet_card s u).le.trans (min_le_left s K)

theorem topSSet_card_le_dim {K : ℕ} (s : ℕ) (u : Fin K → ℝ) : (topSSet s u).card ≤ K :=
  (topSSet_card s u).le.trans (min_le_right s K)

@[simp]
theorem topSSet_zero {K : ℕ} (u : Fin K → ℝ) : topSSet 0 u = ∅ := by
  rw [← Finset.card_eq_zero, topSSet_card, Nat.zero_min]

theorem topSSet_eq_univ_of_le {K s : ℕ} (hKs : K ≤ s) (u : Fin K → ℝ) :
    topSSet s u = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [topSSet_card, Fintype.card_fin, min_eq_right hKs]

theorem topSSet_nonempty {K s : ℕ} (hs : 0 < s) (hK : 0 < K) (u : Fin K → ℝ) :
    (topSSet s u).Nonempty := by
  rw [← Finset.card_pos, topSSet_card]
  exact lt_min hs hK

/-- Any index in `topSSet s u` has `u`-value at least as large as any index outside
`topSSet s u`. -/
theorem topSSet_mem_le {K : ℕ} {s : ℕ} {u : Fin K → ℝ} {i j : Fin K}
    (hi : i ∈ topSSet s u) (hj : j ∉ topSSet s u) : u j ≤ u i := by
  rw [topSSet, List.mem_toFinset] at hi hj
  have hj_drop : j ∈ (topSList u).drop s := by
    have hj_mem : j ∈ (topSList u).take s ++ (topSList u).drop s := by
      rw [List.take_append_drop]
      exact mem_topSList u j
    exact (List.mem_append.mp hj_mem).resolve_left hj
  have hp : ((topSList u).take s ++ (topSList u).drop s).Pairwise (topSRel u) := by
    rw [List.take_append_drop]
    exact topSList_pairwise u
  exact topSRel_le ((List.pairwise_append.mp hp).2.2 i hi j hj_drop)

/-- The top-`s` sum dominates `(s / K)` times the total sum whenever `s ≤ K`. -/
theorem topSSet_sum_ge {K s : ℕ} (hsK : s ≤ K) (u : Fin K → ℝ) :
    (s : ℝ) / (K : ℝ) * (∑ i : Fin K, u i) ≤ ∑ i ∈ topSSet s u, u i := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · have hK : 0 < K := lt_of_lt_of_le hs hsK
    let S : Finset (Fin K) := topSSet s u
    have hSne : S.Nonempty := topSSet_nonempty hs hK u
    have hScard : S.card = s := by
      rw [show S = topSSet s u from rfl, topSSet_card, min_eq_left hsK]
    let m : ℝ := S.inf' hSne u
    have hm_le_sum : (s : ℝ) * m ≤ ∑ i ∈ S, u i := by
      have h1 : ∑ _i ∈ S, m ≤ ∑ i ∈ S, u i := Finset.sum_le_sum fun i hi ↦ Finset.inf'_le u hi
      simpa only [Finset.sum_const, hScard, nsmul_eq_mul] using h1
    have hsum_compl_le : ∑ j ∈ Sᶜ, u j ≤ ((K : ℝ) - (s : ℝ)) * m := by
      have h1 : ∑ j ∈ Sᶜ, u j ≤ ∑ _j ∈ Sᶜ, m :=
        Finset.sum_le_sum fun j hj ↦
          Finset.le_inf' hSne _ fun i hi ↦ topSSet_mem_le hi (Finset.mem_compl.mp hj)
      rw [Finset.sum_const, Finset.card_compl, Fintype.card_fin, hScard,
        nsmul_eq_mul, Nat.cast_sub hsK] at h1
      exact h1
    have hmul : (s : ℝ) * (∑ i : Fin K, u i) ≤ (K : ℝ) * (∑ i ∈ S, u i) := by
      have hs_nonneg : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      have hKs_nonneg : (0 : ℝ) ≤ (K : ℝ) - (s : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hsK)
      calc
        (s : ℝ) * (∑ i : Fin K, u i)
          = (s : ℝ) * (∑ i ∈ S, u i) + (s : ℝ) * (∑ j ∈ Sᶜ, u j) := by
              rw [← Finset.sum_add_sum_compl S u]; ring
        _ ≤ (s : ℝ) * (∑ i ∈ S, u i) + (s : ℝ) * (((K : ℝ) - (s : ℝ)) * m) := by
              linarith [mul_le_mul_of_nonneg_left hsum_compl_le hs_nonneg]
        _ = (s : ℝ) * (∑ i ∈ S, u i) + ((K : ℝ) - (s : ℝ)) * ((s : ℝ) * m) := by ring
        _ ≤ (s : ℝ) * (∑ i ∈ S, u i) + ((K : ℝ) - (s : ℝ)) * (∑ i ∈ S, u i) := by
              linarith [mul_le_mul_of_nonneg_left hm_le_sum hKs_nonneg]
        _ = (K : ℝ) * (∑ i ∈ S, u i) := by ring
    have hKr_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    calc
      (s : ℝ) / (K : ℝ) * (∑ i : Fin K, u i)
        = ((s : ℝ) * (∑ i : Fin K, u i)) / (K : ℝ) := by ring
      _ ≤ ∑ i ∈ S, u i := (div_le_iff₀ hKr_pos).mpr (by linarith)

/-- Truncated shortfall vector keeping only the top `s` order statistics of `u`. -/
noncomputable def truncShortfall {K : ℕ} (s : ℕ) (u : Fin K → ℝ) (i : Fin K) : ℝ :=
  if i ∈ topSSet s u then u i else 0

theorem truncShortfall_def {K : ℕ} (s : ℕ) (u : Fin K → ℝ) :
    truncShortfall s u = fun i ↦ if i ∈ topSSet s u then u i else 0 := by
  unfold truncShortfall; rfl

@[simp]
theorem truncShortfall_apply {K : ℕ} (s : ℕ) (u : Fin K → ℝ) (i : Fin K) :
    truncShortfall s u i = if i ∈ topSSet s u then u i else 0 := by
  unfold truncShortfall; rfl

theorem truncShortfall_of_mem {K : ℕ} {s : ℕ} {u : Fin K → ℝ} {i : Fin K}
    (hi : i ∈ topSSet s u) : truncShortfall s u i = u i := by simp [hi]

theorem truncShortfall_of_not_mem {K : ℕ} {s : ℕ} {u : Fin K → ℝ} {i : Fin K}
    (hi : i ∉ topSSet s u) : truncShortfall s u i = 0 := by simp [hi]

theorem truncShortfall_nonneg {K : ℕ} (s : ℕ) {u : Fin K → ℝ} (hu : ∀ i, 0 ≤ u i) (i : Fin K) :
    0 ≤ truncShortfall s u i := by
  rw [truncShortfall_apply]; split_ifs <;> first | exact hu i | exact le_rfl

theorem truncShortfall_le {K : ℕ} (s : ℕ) {u : Fin K → ℝ} (hu : ∀ i, 0 ≤ u i) (i : Fin K) :
    truncShortfall s u i ≤ u i := by
  rw [truncShortfall_apply]; split_ifs <;> first | exact le_rfl | exact hu i

theorem sum_truncShortfall_eq {K : ℕ} (s : ℕ) (u : Fin K → ℝ) :
    ∑ i : Fin K, truncShortfall s u i = ∑ i ∈ topSSet s u, u i := by
  simp only [truncShortfall_apply]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem sum_truncShortfall_ge {K s : ℕ} (hsK : s ≤ K) (u : Fin K → ℝ) :
    (s : ℝ) / (K : ℝ) * (∑ i : Fin K, u i) ≤ ∑ i : Fin K, truncShortfall s u i := by
  rw [sum_truncShortfall_eq]; exact topSSet_sum_ge hsK u

/-- Ideal top-`s` normalized honest allocation `g̃_i = γ * (ũ_i / ∑_j ũ_j)` (defaulting to
uniform weight on `topSSet s u` when the truncated shortfall sum vanishes and `0 < s`). -/
noncomputable def f2sTopSAlloc (K s : ℕ) (γ : ℝ) (u : Fin K → ℝ) : Fin K → ℝ := by
  classical
  exact if 0 < ∑ i, truncShortfall s u i then
    fun i ↦ γ * (truncShortfall s u i / ∑ j, truncShortfall s u j)
  else if 0 < s then
    fun i ↦ if i ∈ topSSet s u then γ / (min s K : ℝ) else 0
  else
    fun _ ↦ 0

theorem f2sTopSAlloc_of_sum_pos {K s : ℕ} (γ : ℝ) {u : Fin K → ℝ}
    (hpos : 0 < ∑ i, truncShortfall s u i) (i : Fin K) :
    f2sTopSAlloc K s γ u i = γ * (truncShortfall s u i / ∑ j, truncShortfall s u j) := by
  classical
  unfold f2sTopSAlloc
  rw [ite_eq_left_iff.mpr fun nh ↦ absurd hpos nh]

theorem f2sTopSAlloc_of_sum_nonpos {K s : ℕ} (hs : 0 < s) (γ : ℝ) {u : Fin K → ℝ}
    (hnonpos : ∑ i, truncShortfall s u i ≤ 0) (i : Fin K) :
    f2sTopSAlloc K s γ u i = if i ∈ topSSet s u then γ / (min s K : ℝ) else 0 := by
  classical
  unfold f2sTopSAlloc
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hnonpos),
    ite_eq_left_iff.mpr fun nh ↦ absurd hs nh]

@[simp]
theorem f2sTopSAlloc_zero {K : ℕ} (γ : ℝ) (u : Fin K → ℝ) (i : Fin K) :
    f2sTopSAlloc K 0 γ u i = 0 := by
  classical
  have hsum : ∑ j, truncShortfall 0 u j = 0 := by simp
  unfold f2sTopSAlloc
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by rw [hsum]; exact lt_irrefl 0),
    ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.lt_irrefl 0)]

theorem f2sTopSAlloc_nonneg {K s : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) {u : Fin K → ℝ}
    (hu : ∀ i, 0 ≤ u i) (i : Fin K) :
    0 ≤ f2sTopSAlloc K s γ u i := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · rcases lt_or_ge 0 (∑ j, truncShortfall s u j) with hpos | hnonpos
    · rw [f2sTopSAlloc_of_sum_pos γ hpos]
      exact mul_nonneg hγ (div_nonneg (truncShortfall_nonneg s hu i) hpos.le)
    · rw [f2sTopSAlloc_of_sum_nonpos hs γ hnonpos]
      split_ifs <;> positivity

theorem f2sTopSAlloc_eq_zero_of_not_mem {K s : ℕ} (γ : ℝ) {u : Fin K → ℝ} {i : Fin K}
    (hi : i ∉ topSSet s u) : f2sTopSAlloc K s γ u i = 0 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · rcases lt_or_ge 0 (∑ j, truncShortfall s u j) with hpos | hnonpos
    · rw [f2sTopSAlloc_of_sum_pos γ hpos, truncShortfall_of_not_mem hi, zero_div, mul_zero]
    · rw [f2sTopSAlloc_of_sum_nonpos hs γ hnonpos, ite_eq_right_iff.mpr fun hh ↦ absurd hh hi]

/-- `f2sTopSAlloc` is a valid honest allocation whenever `0 < s ≤ K`, `0 ≤ γ`, and `u ≥ 0`. -/
theorem isHonestAlloc_f2sTopSAlloc {K s : ℕ} (hs : 0 < s) (hsK : s ≤ K) {γ : ℝ} (hγ : 0 ≤ γ)
    {u : Fin K → ℝ} (hu : ∀ i, 0 ≤ u i) :
    IsHonestAlloc K γ (f2sTopSAlloc K s γ u) := by
  refine isHonestAlloc_iff.mpr ⟨f2sTopSAlloc_nonneg hγ hu, ?_⟩
  rcases lt_or_ge 0 (∑ i, truncShortfall s u i) with hpos | hnonpos
  · simp only [f2sTopSAlloc_of_sum_pos γ hpos, ← Finset.mul_sum, ← Finset.sum_div]
    rw [div_self hpos.ne', mul_one]
  · simp only [f2sTopSAlloc_of_sum_nonpos hs γ hnonpos]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, topSSet_card, min_eq_left hsK, nsmul_eq_mul,
      min_eq_left (Nat.cast_le.mpr hsK)]
    exact mul_div_cancel₀ γ (Nat.cast_ne_zero.mpr hs.ne')

/-- Truncated strategy space inequality before relating `∑ truncShortfall` to `∑ u`. -/
theorem sum_weighted_honestFrac_f2sTopSAlloc_ge {K s : ℕ} (hs : 0 < s) (hsK : s ≤ K)
    {γ β : ℝ} (hγ : 0 ≤ γ) (hγβ : γ + β ≤ 1)
    {u b : Fin K → ℝ} (hu : ∀ i, 0 ≤ u i) (hb : IsSubAdvAlloc K β b) :
    γ * (∑ i : Fin K, truncShortfall s u i) ≤
      ∑ i : Fin K, u i * honestFrac (f2sTopSAlloc K s γ u) b i := by
  let T : ℝ := ∑ j : Fin K, truncShortfall s u j
  have hT_nonneg : 0 ≤ T := Finset.sum_nonneg fun j _ ↦ truncShortfall_nonneg s hu j
  rcases eq_or_lt_of_le hT_nonneg with hT0 | hTpos
  · rw [show ∑ i : Fin K, truncShortfall s u i = 0 from hT0.symm, mul_zero]
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hu i) (honestFrac_nonneg (f2sTopSAlloc_nonneg hγ hu i) (hb.nonneg i))
  · let g := f2sTopSAlloc K s γ u
    have hg_alloc : IsHonestAlloc K γ g := isHonestAlloc_f2sTopSAlloc hs hsK hγ hu
    have hCS := sum_weighted_honestFrac_ge_sq_of_subAlloc hu hg_alloc.isSubHonestAlloc hb hγβ
    have hsqrt : ∀ i : Fin K, √(u i * g i) = √(γ / T) * truncShortfall s u i := by
      intro i
      have hgi : g i = γ * (truncShortfall s u i / T) := f2sTopSAlloc_of_sum_pos γ hTpos i
      by_cases hi : i ∈ topSSet s u
      · rw [hgi, truncShortfall_of_mem hi]
        rw [show u i * (γ * (u i / T)) = (γ / T) * (u i) ^ 2 by ring,
          Real.sqrt_mul (div_nonneg hγ hTpos.le), Real.sqrt_sq (hu i)]
      · rw [hgi, truncShortfall_of_not_mem hi, zero_div, mul_zero, mul_zero, mul_zero,
          Real.sqrt_zero]
    have hsq_eq : (∑ i : Fin K, √(u i * g i)) ^ 2 = γ * T := by
      simp only [hsqrt, ← Finset.mul_sum]
      change (√(γ / T) * T) ^ 2 = γ * T
      rw [mul_pow, Real.sq_sqrt (div_nonneg hγ hTpos.le)]
      field_simp [hTpos.ne']
    simpa only [hsq_eq] using hCS

/-- Strategy space inequality: the top-`s` normalized allocation achieves at least
`(s / K) * γ * ∑ i, u i` against every valid adversarial sub-allocation. -/
theorem eqn_ssi1 {K s : ℕ} (hs : 0 < s) (hsK : s ≤ K) {γ β : ℝ}
    (hγ : 0 ≤ γ) (hγβ : γ + β ≤ 1)
    {u b : Fin K → ℝ} (hu : ∀ i, 0 ≤ u i) (hb : IsSubAdvAlloc K β b) :
    (s : ℝ) / (K : ℝ) * γ * (∑ i : Fin K, u i) ≤
      ∑ i : Fin K, u i * honestFrac (f2sTopSAlloc K s γ u) b i := by
  have h1 := sum_truncShortfall_ge hsK u
  have h2 := sum_weighted_honestFrac_f2sTopSAlloc_ge hs hsK hγ hγβ hu hb
  calc
    (s : ℝ) / (K : ℝ) * γ * (∑ i : Fin K, u i)
      = γ * ((s : ℝ) / (K : ℝ) * (∑ i : Fin K, u i)) := by ring
    _ ≤ γ * (∑ i : Fin K, truncShortfall s u i) := mul_le_mul_of_nonneg_left h1 hγ
    _ ≤ ∑ i : Fin K, u i * honestFrac (f2sTopSAlloc K s γ u) b i := h2

/-! ### Floored top-`s` allocation (`eq:trip`) and Modified SSI -/

/-- Projected / floored top-`s` distributed allocation policy `f2sDistAlloc`: scales the top-`s`
coordinates floored at `q / s` by `1 / (1 + q / γ)`. -/
noncomputable def f2sDistAlloc (K s : ℕ) (γ q : ℝ) (u : Fin K → ℝ) (i : Fin K) : ℝ :=
  let gTilde := f2sTopSAlloc K s γ u
  (1 / (1 + q / γ)) * (if i ∈ topSSet s u then max (q / (s : ℝ)) (gTilde i) else 0)

theorem f2sDistAlloc_def (K s : ℕ) (γ q : ℝ) (u : Fin K → ℝ) :
    f2sDistAlloc K s γ q u = fun i ↦
      (1 / (1 + q / γ)) *
        (if i ∈ topSSet s u then max (q / (s : ℝ)) (f2sTopSAlloc K s γ u i) else 0) := by
  unfold f2sDistAlloc; rfl

@[simp]
theorem f2sDistAlloc_apply (K s : ℕ) (γ q : ℝ) (u : Fin K → ℝ) (i : Fin K) :
    f2sDistAlloc K s γ q u i =
      (1 / (1 + q / γ)) *
        (if i ∈ topSSet s u then max (q / (s : ℝ)) (f2sTopSAlloc K s γ u i) else 0) := by
  unfold f2sDistAlloc; rfl

theorem f2sDistAlloc_nonneg {K s : ℕ} {γ q : ℝ} (hγ : 0 ≤ γ) (hq : 0 ≤ q)
    {u : Fin K → ℝ} (hu : ∀ i, 0 ≤ u i) (i : Fin K) :
    0 ≤ f2sDistAlloc K s γ q u i := by
  rw [f2sDistAlloc_apply]
  refine mul_nonneg (by positivity) ?_
  split_ifs
  · exact le_max_of_le_right (f2sTopSAlloc_nonneg hγ hu i)
  · exact le_rfl

theorem f2sDistAlloc_eq_zero_of_not_mem {K s : ℕ} (γ q : ℝ) {u : Fin K → ℝ} {i : Fin K}
    (hi : i ∉ topSSet s u) : f2sDistAlloc K s γ q u i = 0 := by simp [hi]

theorem f2sDistAlloc_ge_floor_of_mem {K s : ℕ} {γ q : ℝ} (hγ : 0 ≤ γ) (hq : 0 ≤ q)
    {u : Fin K → ℝ} {i : Fin K} (hi : i ∈ topSSet s u) :
    (q / (s : ℝ)) / (1 + q / γ) ≤ f2sDistAlloc K s γ q u i := by
  rw [f2sDistAlloc_apply, ite_eq_left_iff.mpr fun nh ↦ absurd hi nh,
    div_eq_mul_one_div, mul_comm (q / (s : ℝ))]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)

/-- `f2sDistAlloc` satisfies the sub-budget honest simplex constraint `IsSubHonestAlloc K γ`. -/
theorem isSubHonestAlloc_f2sDistAlloc {K s : ℕ} (hs : 0 < s) (hsK : s ≤ K)
    {γ q : ℝ} (hγ : 0 < γ) (hq : 0 ≤ q) {u : Fin K → ℝ} (hu : ∀ i, 0 ≤ u i) :
    IsSubHonestAlloc K γ (f2sDistAlloc K s γ q u) := by
  refine isSubHonestAlloc_iff.mpr ⟨f2sDistAlloc_nonneg hγ.le hq hu, ?_⟩
  let gTilde := f2sTopSAlloc K s γ u
  have hgTilde : IsHonestAlloc K γ gTilde := isHonestAlloc_f2sTopSAlloc hs hsK hγ.le hu
  have hterm : ∀ i : Fin K,
      (if i ∈ topSSet s u then max (q / (s : ℝ)) (gTilde i) else 0) ≤
        (if i ∈ topSSet s u then q / (s : ℝ) else 0) + gTilde i := fun i ↦ by
    split_ifs
    · exact max_le (le_add_of_nonneg_right (hgTilde.nonneg i))
        (le_add_of_nonneg_left (div_nonneg hq (Nat.cast_nonneg s)))
    · simpa only [zero_add] using hgTilde.nonneg i
  have hsum_ind : ∑ i : Fin K, (if i ∈ topSSet s u then q / (s : ℝ) else 0) = q := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, topSSet_card, min_eq_left hsK, nsmul_eq_mul]
    exact mul_div_cancel₀ q (Nat.cast_ne_zero.mpr hs.ne')
  have hsum_le : ∑ i : Fin K, f2sDistAlloc K s γ q u i ≤ (1 / (1 + q / γ)) * (q + γ) := by
    simp only [f2sDistAlloc_apply, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      ∑ i : Fin K, (if i ∈ topSSet s u then max (q / (s : ℝ)) (gTilde i) else 0)
        ≤ ∑ i : Fin K, ((if i ∈ topSSet s u then q / (s : ℝ) else 0) + gTilde i) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = q + γ := by rw [Finset.sum_add_distrib, hsum_ind, hgTilde.sum_eq]
  have hnorm : (1 / (1 + q / γ)) * (q + γ) = γ := by
    have hpos : 0 < γ + q := add_pos_of_pos_of_nonneg hγ hq
    field_simp [hγ.ne', hpos.ne']; ring
  exact hsum_le.trans_eq hnorm

theorem f2sDistAlloc_ge_scaled_f2sTopSAlloc {K s : ℕ} {γ q : ℝ} (hγ : 0 ≤ γ) (hq : 0 ≤ q)
    (u : Fin K → ℝ) (i : Fin K) :
    (1 / (1 + q / γ)) * f2sTopSAlloc K s γ u i ≤ f2sDistAlloc K s γ q u i := by
  rw [f2sDistAlloc_apply]
  by_cases hi : i ∈ topSSet s u
  · rw [ite_eq_left_iff.mpr fun nh ↦ absurd hi nh]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  · rw [ite_eq_right_iff.mpr fun hh ↦ absurd hh hi,
      f2sTopSAlloc_eq_zero_of_not_mem γ hi, mul_zero]

theorem honestFrac_f2sDistAlloc_ge {K s : ℕ} {γ q : ℝ} (hγ : 0 ≤ γ) (hq : 0 ≤ q)
    {u b : Fin K → ℝ} (hu : ∀ i, 0 ≤ u i) (hb : ∀ i, 0 ≤ b i) (i : Fin K) :
    (1 / (1 + q / γ)) * honestFrac (f2sTopSAlloc K s γ u) b i ≤
      honestFrac (f2sDistAlloc K s γ q u) b i := by
  let α : ℝ := 1 / (1 + q / γ)
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ 1 := by
    dsimp [α]; rw [div_le_one (by positivity)]; linarith [div_nonneg hq hγ]
  let gTilde := f2sTopSAlloc K s γ u
  have hgTilde_nonneg : 0 ≤ gTilde i := f2sTopSAlloc_nonneg hγ hu i
  have hscaled_le : α * gTilde i ≤ f2sDistAlloc K s γ q u i :=
    f2sDistAlloc_ge_scaled_f2sTopSAlloc hγ hq u i
  rcases eq_or_lt_of_le hgTilde_nonneg with hg0 | hgpos
  · rw [honestFrac_zero_left hg0.symm, mul_zero]
    exact honestFrac_nonneg (f2sDistAlloc_nonneg hγ hq hu i) (hb i)
  · have hden1 : 0 < α * gTilde i + b i :=
      add_pos_of_pos_of_nonneg (mul_pos hα_pos hgpos) (hb i)
    have hden2 : α * gTilde i + b i ≤ gTilde i + b i := by
      linarith [mul_le_of_le_one_left hgpos.le hα_le]
    have hstep1 : α * honestFrac gTilde b i ≤ (α * gTilde i) / (α * gTilde i + b i) := by
      rw [honestFrac_apply, mul_div_assoc']
      exact div_le_div_of_nonneg_left (mul_nonneg hα_pos.le hgpos.le) hden1 hden2
    have hstep2 :
        (α * gTilde i) / (α * gTilde i + b i) ≤ honestFrac (f2sDistAlloc K s γ q u) b i := by
      rw [honestFrac_apply]
      exact honestFrac_mono_left (mul_nonneg hα_pos.le hgpos.le) hscaled_le (hb i)
    exact hstep1.trans hstep2

/-- Modified strategy space inequality (sharp `1 / (1 + q / γ)` normalization): for any
valid adversarial sub-allocation `b` with `γ + β ≤ 1`,
`(1 / (1 + q / γ)) * (s / K) * γ * ∑ i, u i ≤ ∑ i, u i * honestFrac (f2sDistAlloc K s γ q u) b i`.
-/
theorem modified_strategy_space_ineq {K s : ℕ} (hs : 0 < s) (hsK : s ≤ K)
    {γ q β : ℝ} (hγ : 0 < γ) (hq : 0 ≤ q) (hγβ : γ + β ≤ 1)
    {u b : Fin K → ℝ} (hu : ∀ i, 0 ≤ u i) (hb : IsSubAdvAlloc K β b) :
    (1 / (1 + q / γ)) * ((s : ℝ) / (K : ℝ)) * γ * (∑ i : Fin K, u i) ≤
      ∑ i : Fin K, u i * honestFrac (f2sDistAlloc K s γ q u) b i := by
  have hssi := eqn_ssi1 hs hsK hγ.le hγβ hu hb
  have hα : 0 ≤ 1 / (1 + q / γ) := by positivity
  calc
    (1 / (1 + q / γ)) * ((s : ℝ) / (K : ℝ)) * γ * (∑ i : Fin K, u i)
      = (1 / (1 + q / γ)) * ((s : ℝ) / (K : ℝ) * γ * (∑ i : Fin K, u i)) := by ring
    _ ≤ (1 / (1 + q / γ)) * ∑ i : Fin K, u i * honestFrac (f2sTopSAlloc K s γ u) b i :=
        mul_le_mul_of_nonneg_left hssi hα
    _ = ∑ i : Fin K, u i * ((1 / (1 + q / γ)) * honestFrac (f2sTopSAlloc K s γ u) b i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i : Fin K, u i * honestFrac (f2sDistAlloc K s γ q u) b i :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (honestFrac_f2sDistAlloc_ge hγ.le hq hu hb.nonneg i) (hu i)

/-! ### Parameterization lemmas and Case-1 discrepancy witnesses -/

/-- Repaired exact parameterization: for `0 ≤ b < γ` and `0 < s ≤ K`, setting
`q = γ * b / (γ - b)` makes the normalization factor `1 - b / γ` and achieves the exact floor
`(q / s) / (1 + q / γ) = b / s` on every top-`s` coordinate, with modified SSI constant
`(1 - b / γ) * (s / K) * γ`. -/
theorem distAlloc_floor_eq_of_repaired_q {K s : ℕ} (hs : 0 < s) (hsK : s ≤ K)
    {γ b : ℝ} (hb0 : 0 ≤ b) (hbγ : b < γ) :
    let q : ℝ := γ * b / (γ - b)
    0 ≤ q ∧
      1 / (1 + q / γ) = 1 - b / γ ∧
      (q / (s : ℝ)) / (1 + q / γ) = b / (s : ℝ) ∧
      (∀ (u : Fin K → ℝ) (i : Fin K), i ∈ topSSet s u →
        b / (s : ℝ) ≤ f2sDistAlloc K s γ q u i) ∧
      (∀ {β : ℝ} {u adv : Fin K → ℝ}, γ + β ≤ 1 → (∀ i, 0 ≤ u i) →
        IsSubAdvAlloc K β adv →
        (1 - b / γ) * ((s : ℝ) / (K : ℝ)) * γ * (∑ i : Fin K, u i) ≤
          ∑ i : Fin K, u i * honestFrac (f2sDistAlloc K s γ q u) adv i) := by
  intro q
  have hγ : 0 < γ := lt_of_le_of_lt hb0 hbγ
  have hsub : 0 < γ - b := sub_pos.mpr hbγ
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hsr : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  have hnorm : 1 / (1 + q / γ) = 1 - b / γ := by
    dsimp [q]; field_simp [hγ.ne', hsub.ne']; ring
  have hfloor : (q / (s : ℝ)) / (1 + q / γ) = b / (s : ℝ) := by
    dsimp [q]; field_simp [hγ.ne', hsub.ne', hsr]; ring
  refine ⟨hq, hnorm, hfloor, ?_, ?_⟩
  · intro u i hi; rw [← hfloor]; exact f2sDistAlloc_ge_floor_of_mem hγ.le hq hi
  · intro β u adv hγβ hu hadv
    rw [← hnorm]; exact modified_strategy_space_ineq hs hsK hγ hq hγβ hu hadv

/-- Exact domain characterization of the `q = b / (1 - 2 * b)` parameterization
(`0 < b < 1 / 2`, `0 < γ`, `0 < s`): both the floor bound `(q / s) / (1 + q / γ) ≥ b / s` and
the normalization bound `1 / (1 + q / γ) ≥ 1 - 2 * b` hold if and only if `1 / 2 ≤ γ`. -/
theorem distAlloc_floor_ge_iff_half_le {s : ℕ} (hs : 0 < s) {γ b : ℝ}
    (hγ : 0 < γ) (hb0 : 0 < b) (hb_half : b < 1 / 2) :
    let q : ℝ := b / (1 - 2 * b)
    (b / (s : ℝ) ≤ (q / (s : ℝ)) / (1 + q / γ) ↔ 1 / 2 ≤ γ) ∧
      (1 - 2 * b ≤ 1 / (1 + q / γ) ↔ 1 / 2 ≤ γ) := by
  intro q
  have h12b : 0 < 1 - 2 * b := by linarith
  have hq_pos : 0 < q := div_pos hb0 h12b
  have hden_pos : 0 < 1 + q / γ := by positivity
  have hsr_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hq_mul : (1 - 2 * b) * q = b := mul_div_cancel₀ b h12b.ne'
  have h1 : b / (s : ℝ) ≤ (q / (s : ℝ)) / (1 + q / γ) ↔ 1 / 2 ≤ γ := by
    rw [le_div_iff₀ hden_pos, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hsr_pos]
    have hdiff : (b * (1 + q / γ) - q) * (γ * (1 - 2 * b)) = b ^ 2 * (1 - 2 * γ) := by
      calc
        (b * (1 + q / γ) - q) * (γ * (1 - 2 * b))
          = b * γ * (1 - 2 * b) + b * ((1 - 2 * b) * q) - γ * ((1 - 2 * b) * q) := by
              field_simp [hγ.ne']
        _ = b * γ * (1 - 2 * b) + b * b - γ * b := by rw [hq_mul]
        _ = b ^ 2 * (1 - 2 * γ) := by ring
    have hden_mul_pos : 0 < γ * (1 - 2 * b) := mul_pos hγ h12b
    constructor
    · intro hle
      have hprod : b ^ 2 * (1 - 2 * γ) ≤ 0 := by
        rw [← hdiff]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hden_mul_pos.le
      linarith [nonpos_of_mul_nonpos_right hprod (sq_pos_of_pos hb0)]
    · intro hhalf
      have hprod : (b * (1 + q / γ) - q) * (γ * (1 - 2 * b)) ≤ 0 := by
        rw [hdiff]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) (by linarith)
      linarith [nonpos_of_mul_nonpos_left hprod hden_mul_pos]
  have h2 : 1 - 2 * b ≤ 1 / (1 + q / γ) ↔ 1 / 2 ≤ γ := by
    have hinv : 1 - 2 * b = 1 / (1 + 2 * q) := by
      have h12q_pos : 0 < 1 + 2 * q := by positivity
      rw [eq_div_iff h12q_pos.ne']
      calc
        (1 - 2 * b) * (1 + 2 * q) = 1 - 2 * b + 2 * ((1 - 2 * b) * q) := by ring
        _ = 1 := by rw [hq_mul]; ring
    rw [hinv, one_div_le_one_div (by positivity) hden_pos]
    constructor
    · intro hle
      have hqγ : q / γ ≤ 2 * q := by linarith
      have hinvγ : 1 / γ ≤ 2 := by
        have := div_le_div_of_nonneg_right hqγ hq_pos.le
        rw [div_div_cancel_left₀ hq_pos.ne'] at this
        simpa [mul_div_assoc, div_self hq_pos.ne'] using this
      rw [one_div_le hγ (by norm_num)] at hinvγ
      linarith
    · intro hhalf
      have hinvγ : 1 / γ ≤ 2 := (one_div_le hγ (by norm_num)).mpr (by linarith)
      have hqγ : q / γ ≤ 2 * q :=
        calc
          q / γ = q * (1 / γ) := by ring
          _ ≤ q * 2 := mul_le_mul_of_nonneg_left hinvγ hq_pos.le
          _ = 2 * q := by ring
      linarith
  exact ⟨h1, h2⟩

/-- Counterexample showing that the misprinted normalization factor `1 / (1 - 2 * q)` produces
`(1 / (1 - 2 * q)) * (s / K) * γ = 1 > γ` at `q = 1 / 4`, `s = K > 0`, and `γ = 1 / 2`,
contradicting the information-theoretic upper bound `γ`. -/
theorem erratum_dynamicSA_line212_factor_false {K : ℕ} (hK : 0 < K) :
    let s : ℕ := K
    let q : ℝ := 1 / 4
    let γ : ℝ := 1 / 2
    (1 / (1 - 2 * q)) * ((s : ℝ) / (K : ℝ)) * γ = 1 ∧
      γ < (1 / (1 - 2 * q)) * ((s : ℝ) / (K : ℝ)) * γ := by
  intro s q γ
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  dsimp [s, q, γ]
  constructor <;> · field_simp; norm_num

/-- Counterexample showing that in the minority-honest regime `γ = 1 / 10` with `q = 1 / 10`
(`b = 1 / 12`), the actual normalization factor `1 / (1 + q / γ) = 1 / 2` is strictly smaller
than `1 / (1 + 2 * q) = 5 / 6`, so the achieved floor `(q / s) / (1 + q / γ)` falls strictly
below `b / s`. -/
theorem erratum_proofs_line112_small_gamma_false :
    let γ : ℝ := 1 / 10
    let q : ℝ := 1 / 10
    let b : ℝ := 1 / 12
    q = b / (1 - 2 * b) ∧
      1 - 2 * b = 1 / (1 + 2 * q) ∧
      1 / (1 + q / γ) = (1 / 2 : ℝ) ∧
      1 / (1 + 2 * q) = (5 / 6 : ℝ) ∧
      1 / (1 + q / γ) < 1 / (1 + 2 * q) ∧
      ∀ {s : ℕ}, 0 < s → (q / (s : ℝ)) / (1 + q / γ) < b / (s : ℝ) := by
  intro γ q b
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro s hs
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  dsimp [γ, q, b]
  rw [show ((1 / 10 : ℝ) / (s : ℝ)) / (1 + (1 / 10) / (1 / 10)) = (1 / 20) / (s : ℝ) by ring]
  exact div_lt_div_of_pos_right (by norm_num) hs_pos

/-! ### Joint non-vacuity witness -/

/-- Non-vacuity witness for the strategy space inequalities and top-`s` allocations at
`(K = 4, s = 2, γ = 1 / 2, β = 1 / 2, q = 1 / 10)`. -/
theorem strategySpace_nonempty :
    ∃ (K s : ℕ) (γ β q : ℝ) (u b : Fin K → ℝ),
      0 < s ∧ s ≤ K ∧ 0 < γ ∧ 0 < β ∧ γ + β = 1 ∧ 0 < q ∧
      (∀ i, 0 ≤ u i) ∧
      IsHonestAlloc K γ (f2sTopSAlloc K s γ u) ∧
      IsSubHonestAlloc K γ (f2sDistAlloc K s γ q u) ∧
      IsAdvAlloc K β b ∧
      (topSSet s u).card = s ∧
      (∃ i ∈ topSSet s u, (q / (s : ℝ)) / (1 + q / γ) ≤ f2sDistAlloc K s γ q u i) ∧
      (s : ℝ) / (K : ℝ) * γ * (∑ i : Fin K, u i) ≤
        ∑ i : Fin K, u i * honestFrac (f2sTopSAlloc K s γ u) b i ∧
      (1 / (1 + q / γ)) * ((s : ℝ) / (K : ℝ)) * γ * (∑ i : Fin K, u i) ≤
        ∑ i : Fin K, u i * honestFrac (f2sDistAlloc K s γ q u) b i := by
  let u : Fin 4 → ℝ := ![1 / 2, 1 / 3, 1 / 4, 1 / 8]
  let b : Fin 4 → ℝ := uniformAlloc 4 (1 / 2)
  have hu : ∀ i : Fin 4, 0 ≤ u i := fun i ↦ by fin_cases i <;> norm_num [u]
  have hb : IsAdvAlloc 4 (1 / 2) b := isAdvAlloc_uniformAlloc (by decide) (by norm_num)
  obtain ⟨i0, hi0⟩ := topSSet_nonempty (s := 2) (by decide) (by decide) u
  refine ⟨4, 2, 1 / 2, 1 / 2, 1 / 10, u, b,
    by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, hu,
    isHonestAlloc_f2sTopSAlloc (by decide) (by decide) (by norm_num) hu,
    isSubHonestAlloc_f2sDistAlloc (by decide) (by decide) (by norm_num) (by norm_num) hu,
    hb, ?_, ⟨i0, hi0, f2sDistAlloc_ge_floor_of_mem (by norm_num) (by norm_num) hi0⟩,
    eqn_ssi1 (by decide) (by decide) (by norm_num) (by norm_num) hu hb.isSubAdvAlloc,
    modified_strategy_space_ineq (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num) hu hb.isSubAdvAlloc⟩
  rw [topSSet_card]
  decide

end Papers.arxiv_2005_09610
