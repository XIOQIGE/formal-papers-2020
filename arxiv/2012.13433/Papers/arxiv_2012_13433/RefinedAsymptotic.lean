module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aliaksei Semchankau, Dmitry Shabanov, Ilya
   Shkredov, "Number of $A+B\ne C$ solutions in abelian groups and application to counting
   independent sets in hypergraphs", arXiv:2012.13433, https://arxiv.org/abs/2012.13433.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_13433.ChernoffShift
public import Papers.arxiv_2012_13433.PollardGeneral
public import Papers.arxiv_2012_13433.StructuralCovering

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum

/-!
# Refined Asymptotic Bounds for Sum-Avoiding Triples

Formalization of the refined second-order asymptotic formula
$$\#\{(A, B, C) : A + B \ne C\} = 3 \cdot 4^{|G|} + 3|G| \cdot 3^{|G|} + O((3 - c_*)^{|G|})$$
in prime-order cyclic groups $\mathbb{Z}/p\mathbb{Z}$
(Section 5, Theorem 11 / `\label{t:A+B=C_new}`)
and in arbitrary finite abelian groups $G$ (Section 6, Theorem 13 and Remark 3):

1. **Small-set regime (`2 ≤ min(|A|, |B|, |C|) ≤ ε₀ |G|`)**
   (`card_sumAvoidingTriple_pair_second_le`, `card_sumAvoidingTriple_two_le_min_le_eps_le`):
   by $S_3$ symmetry and translation so that $\{0, -b\} \subseteq B$ for $b \ne 0$, the
   cycle-matching bound (`sum_two_pow_sub_card_union_vadd_le`) yields at most
   $3 \cdot (297/100)^{|G|}$ triples in this regime for $\varepsilon_0 = 10^{-4}$.
2. **Dense three-step Bohr-covering cascade (`ε₀ |G| < min(|A|, |B|, |C|)`)**
   (`card_dense_sumAvoidingTriple_refined_le`): iterating Lemma 1
   (`exists_subset_sdiff_disjoint_popularSub`) and Proposition 2
   (`exists_bohrUnion_cover_disjoint_popularAdd_group`) three times produces structured Bohr-union
   approximations $W_A, W_B, W_C$ and small remainder sets $A', Y_A, B', Y_B, Y_C$; combining
   with the Green–Ruzsa popular-sumset bound (`card_add_card_add_card_le_of_disjoint_popularSumset`)
   gives $|W_A \setminus Y_A| + |W_B \setminus Y_B| + |W_C \setminus Y_C| \le (25/16)|G|$ and an
   overall upper bound $O((2995/1000)^{|G|})$.
3. **Refined asymptotics and index-2 sharpness witness**
   (`exists_const_sumAvoidingTripleCount_refined_sub_le`,
   `exists_const_sumAvoidingTripleCount_zmod_prime_refined_sub_le`,
   `card_sumAvoidingTriple_index_two_ge`): combining the empty-set count, the minimum-size-1
   count $3|G| \cdot 3^{|G|} + O(|G|^2 2^{|G|})$, and the $O((3 - c_*)^{|G|})$ bounds for both
   the small-set and dense regimes, plus the $(2\sqrt{2})^{|G|}$ dense construction when $G$
   contains an index-2 subgroup.

## Main declarations

- `Papers.arxiv_2012_13433.card_sumAvoidingTriple_pair_second_le`
- `Papers.arxiv_2012_13433.card_sumAvoidingTriple_two_le_min_le_eps_le`
- `Papers.arxiv_2012_13433.card_dense_sumAvoidingTriple_refined_le`
- `Papers.arxiv_2012_13433.exists_const_sumAvoidingTripleCount_refined_sub_le`
- `Papers.arxiv_2012_13433.exists_const_sumAvoidingTripleCount_zmod_prime_refined_sub_le`
- `Papers.arxiv_2012_13433.card_sumAvoidingTriple_index_two_ge`

## Source correspondence

- `main.tex` (`arXiv:2012.13433`):
  - Section 5, Theorem 11 (`\label{t:A+B=C_new}`, lines 805–924):
    `card_sumAvoidingTriple_pair_second_le`, `card_sumAvoidingTriple_two_le_min_le_eps_le`,
    `exists_const_sumAvoidingTripleCount_zmod_prime_refined_sub_le`.
  - Section 6, Theorem 13 (lines 997–1018):
    `card_dense_sumAvoidingTriple_refined_le`, `exists_const_sumAvoidingTripleCount_refined_sub_le`.
  - Section 6, Remark 3 (lines 1020–1026): `card_sumAvoidingTriple_index_two_ge`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_2012_13433

/-! ### Elementary Exponential and Polynomial-vs-Exponential Helpers -/

section Helpers

private lemma nat_pow_mul_rpow_le_const_refined {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (d : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ N : ℕ, (N : ℝ) ^ d * r ^ N ≤ M := by
  induction d generalizing r with
  | zero =>
    refine ⟨1, zero_lt_one, fun N ↦ ?_⟩
    simp only [pow_zero, one_mul]
    exact pow_le_one₀ hr0.le hr1.le
  | succ d ih =>
    set s : ℝ := Real.sqrt r
    have hs0 : 0 < s := Real.sqrt_pos.mpr hr0
    have hs1 : s < 1 := by
      calc s = Real.sqrt r := rfl
        _ < Real.sqrt 1 := Real.sqrt_lt_sqrt hr0.le hr1
        _ = 1 := Real.sqrt_one
    obtain ⟨M₀, hM₀, hbd₀⟩ := ih hs0 hs1
    have hs_sq : s ^ 2 = r := Real.sq_sqrt hr0.le
    have h1s : 0 < 1 - s := by linarith
    have hs_lin : ∀ N : ℕ, (N : ℝ) * s ^ N ≤ 1 / (1 - s) := by
      intro N
      have hgeom : (N : ℝ) * s ^ N ≤ ∑ k ∈ Finset.range (N + 1), s ^ k := by
        have h1 : ∑ _k ∈ Finset.range N, s ^ N ≤ ∑ k ∈ Finset.range N, s ^ k :=
          Finset.sum_le_sum fun k hk ↦
            pow_le_pow_of_le_one hs0.le hs1.le (Nat.le_of_lt (Finset.mem_range.mp hk))
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
        have hnonneg : 0 ≤ s ^ N := pow_nonneg hs0.le N
        have hsplit : ∑ k ∈ Finset.range (N + 1), s ^ k =
            (∑ k ∈ Finset.range N, s ^ k) + s ^ N := Finset.sum_range_succ _ N
        linarith
      have hsum_eq : ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), s ^ k) * (1 - s) = 1 - s ^ (n + 1) := by
        intro n
        induction n with
        | zero => simp
        | succ k ihk =>
          rw [Finset.sum_range_succ, add_mul, ihk]
          ring
      have hsum_le : ∑ k ∈ Finset.range (N + 1), s ^ k ≤ 1 / (1 - s) := by
        rw [le_div_iff₀ h1s, hsum_eq N]
        have : 0 ≤ s ^ (N + 1) := pow_nonneg hs0.le (N + 1)
        linarith
      exact hgeom.trans hsum_le
    refine ⟨(1 / (1 - s)) * M₀, by positivity, fun N ↦ ?_⟩
    have hrN : r ^ N = s ^ N * s ^ N := by
      rw [← mul_pow, ← sq, hs_sq]
    calc (N : ℝ) ^ (d + 1) * r ^ N
        = ((N : ℝ) * s ^ N) * ((N : ℝ) ^ d * s ^ N) := by rw [hrN]; ring
      _ ≤ (1 / (1 - s)) * M₀ :=
          mul_le_mul (hs_lin N) (hbd₀ N) (by positivity) (by positivity)

private lemma card_finset_card_le_bound_refined {α : Type*} [Fintype α] (D : ℕ) :
    #((Finset.univ : Finset (Finset α)).filter fun S ↦ #S ≤ D) ≤
      (D + 1) * (Fintype.card α + 1) ^ D := by
  classical
  set M := Fintype.card α
  have hsub : (Finset.univ : Finset (Finset α)).filter (fun S ↦ #S ≤ D) ⊆
      (Finset.range (D + 1)).biUnion (fun k ↦ (Finset.univ : Finset α).powersetCard k) := by
    intro S hS
    rw [Finset.mem_biUnion]
    exact ⟨#S, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hS).2),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
  calc #((Finset.univ : Finset (Finset α)).filter fun S ↦ #S ≤ D)
      ≤ #((Finset.range (D + 1)).biUnion (fun k ↦ (Finset.univ : Finset α).powersetCard k)) :=
        Finset.card_le_card hsub
    _ ≤ ∑ k ∈ Finset.range (D + 1), #((Finset.univ : Finset α).powersetCard k) :=
        Finset.card_biUnion_le
    _ = ∑ k ∈ Finset.range (D + 1), M.choose k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.card_powersetCard, Finset.card_univ]
    _ ≤ ∑ _k ∈ Finset.range (D + 1), (M + 1) ^ D := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkD : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        calc M.choose k ≤ M ^ k := Nat.choose_le_pow M k
          _ ≤ (M + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ M) k
          _ ≤ (M + 1) ^ D := Nat.pow_le_pow_right (by omega) hkD
    _ = (D + 1) * (M + 1) ^ D := by
        simp [Finset.sum_const, Finset.card_range]

private lemma sum_choose_le_rpow_base_refined {m E : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hE : (E : ℝ) ≤ r * (m : ℝ)) :
    (∑ j ∈ Finset.range (E + 1), (m.choose j : ℝ)) ≤ (Real.exp 1 / r) ^ (r * (m : ℝ)) := by
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hpow_le : ∀ j ∈ Finset.range (E + 1), r ^ (r * (m : ℝ)) ≤ r ^ j := by
    intro j hj
    have hj_le : (j : ℝ) ≤ r * (m : ℝ) :=
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans hE
    rw [← Real.rpow_natCast r j]
    exact Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hj_le
  have hEm : E ≤ m := by
    have : (E : ℝ) ≤ (m : ℝ) := by
      have h1 := hE.trans (mul_le_mul_of_nonneg_right hr1 hm_nonneg)
      rwa [one_mul] at h1
    exact Nat.cast_le.mp this
  have hsum_le : r ^ (r * (m : ℝ)) * ∑ j ∈ Finset.range (E + 1), (m.choose j : ℝ) ≤
      Real.exp (r * (m : ℝ)) := by
    calc r ^ (r * (m : ℝ)) * ∑ j ∈ Finset.range (E + 1), (m.choose j : ℝ)
        = ∑ j ∈ Finset.range (E + 1), (m.choose j : ℝ) * r ^ (r * (m : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ j ∈ Finset.range (E + 1), (m.choose j : ℝ) * r ^ j :=
          Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hpow_le j hj) (Nat.cast_nonneg _)
      _ ≤ ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * r ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.add_le_add_right hEm 1)) (fun _ _ _ ↦ by positivity)
      _ = (r + 1) ^ m := by
          rw [add_pow]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [one_pow, mul_one, mul_comm]
      _ ≤ (Real.exp r) ^ m := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp r) m
      _ = Real.exp ((m : ℝ) * r) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (r * (m : ℝ)) := by ring_nf
  have hr_pos : 0 < r ^ (r * (m : ℝ)) := Real.rpow_pos_of_pos hr0 _
  calc (∑ j ∈ Finset.range (E + 1), (m.choose j : ℝ))
      ≤ Real.exp (r * (m : ℝ)) / r ^ (r * (m : ℝ)) := (le_div_iff₀' hr_pos).mpr hsum_le
    _ = ((Real.exp 1) ^ (r * (m : ℝ))) / r ^ (r * (m : ℝ)) := by rw [← Real.exp_mul, one_mul]
    _ = (Real.exp 1 / r) ^ (r * (m : ℝ)) :=
        (Real.div_rpow (Real.exp_pos 1).le hr0.le _).symm

private lemma card_subset_of_card_le_bound {α : Type*} [Fintype α]
    (U : Finset α) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (#(U.powerset.filter fun E ↦ (#E : ℝ) ≤ r * (Fintype.card α : ℝ)) : ℝ) ≤
      ((Real.exp 1 / r) ^ r) ^ Fintype.card α := by
  classical
  set N := Fintype.card α
  set E_max := ⌊r * (N : ℝ)⌋₊
  let ESet := U.powerset.filter fun E ↦ (#E : ℝ) ≤ r * (N : ℝ)
  have hmap : ∀ E ∈ ESet, #E ∈ Finset.range (E_max + 1) := fun E hE ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (Finset.mem_filter.mp hE).2))
  have hnat : #ESet ≤ ∑ j ∈ Finset.range (E_max + 1), N.choose j := by
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hsub : ESet.filter (fun E ↦ #E = j) ⊆ (Finset.univ : Finset α).powersetCard j := by
      intro E hE
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hE).2⟩
    calc #(ESet.filter fun E ↦ #E = j)
        ≤ #((Finset.univ : Finset α).powersetCard j) := Finset.card_le_card hsub
      _ = N.choose j := by rw [Finset.card_powersetCard, Finset.card_univ]
  have hreal : (#ESet : ℝ) ≤ ∑ j ∈ Finset.range (E_max + 1), (N.choose j : ℝ) := by
    exact_mod_cast hnat
  calc (#ESet : ℝ)
      ≤ (Real.exp 1 / r) ^ (r * (N : ℝ)) :=
        hreal.trans (sum_choose_le_rpow_base_refined hr0 hr1 (Nat.floor_le (by positivity)))
    _ = ((Real.exp 1 / r) ^ r) ^ (N : ℝ) := by rw [Real.rpow_mul (by positivity)]
    _ = ((Real.exp 1 / r) ^ r) ^ N := Real.rpow_natCast _ N

private lemma exp_div_eps_zero_rpow_le :
    (Real.exp 1 / (1 / 10000 : ℝ)) ^ (1 / 10000 : ℝ) ≤ 45 / 44 := by
  have hlog : Real.log (10000 : ℝ) ≤ 200 := by
    have h1 : Real.log (10000 : ℝ) = 2 * Real.log (100 : ℝ) := by
      have : (10000 : ℝ) = (100 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]; norm_num
    have h2 : Real.log (100 : ℝ) ≤ 99 :=
      (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    linarith
  have harg : (1 / 10000 : ℝ) * Real.log (Real.exp 1 / (1 / 10000 : ℝ)) ≤ 1 / 45 := by
    have hdiv : Real.exp 1 / (1 / 10000 : ℝ) = Real.exp 1 * 10000 := by ring
    rw [hdiv, Real.log_mul (Real.exp_ne_zero 1) (by norm_num), Real.log_exp]
    linarith
  have hexp_inv : Real.exp (1 / 45 : ℝ) ≤ 45 / 44 := by
    have h1 : (44 / 45 : ℝ) ≤ Real.exp (-(1 / 45 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 45 : ℝ))]
    rw [Real.exp_neg] at h1
    have hpos : (0 : ℝ) < Real.exp (1 / 45 : ℝ) := Real.exp_pos _
    rw [le_inv_comm₀ (by norm_num) hpos] at h1
    linarith
  rw [Real.rpow_def_of_pos (by positivity), mul_comm]
  exact (Real.exp_le_exp.mpr harg).trans hexp_inv

private lemma exp_div_small_rpow_le :
    (Real.exp 1 / (1 / 100000 : ℝ)) ^ (1 / 100000 : ℝ) ≤ (2 : ℝ) ^ (1 / 640 : ℝ) := by
  have hexp1 : Real.exp 1 < 2.7183 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h1 : Real.exp 1 / (1 / 100000 : ℝ) ≤ (2 : ℝ) ^ (19 : ℝ) := by
    have h2 : Real.exp 1 / (1 / 100000 : ℝ) ≤ 271830 := by linarith
    have h3 : (271830 : ℝ) ≤ (2 : ℝ) ^ (19 : ℕ) := by norm_num
    exact h2.trans (by exact_mod_cast h3)
  calc (Real.exp 1 / (1 / 100000 : ℝ)) ^ (1 / 100000 : ℝ)
      ≤ ((2 : ℝ) ^ (19 : ℝ)) ^ (1 / 100000 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    _ = (2 : ℝ) ^ ((19 : ℝ) * (1 / 100000 : ℝ)) := by rw [← Real.rpow_mul (by norm_num)]
    _ ≤ (2 : ℝ) ^ (1 / 640 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)

end Helpers

/-! ### Small-Set Regime (`2 ≤ min(|A|, |B|, |C|) ≤ ε₀ |G|`) -/

section SmallSetRegime

/-- For any finite additive abelian group `G` and any subset `B ⊆ G` with `#B ≥ 2`, the number of
pairs `(A, C)` of subsets of `G` with `IsSumAvoidingTriple A B C` is at most
`(29 / 10 : ℝ) ^ Fintype.card G`. -/
theorem card_sumAvoidingTriple_pair_second_le {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {B : Finset G} (hB2 : 2 ≤ #B) :
    (#{AC : Finset G × Finset G | IsSumAvoidingTriple AC.1 B AC.2} : ℝ) ≤
      (29 / 10 : ℝ) ^ Fintype.card G := by
  obtain ⟨b₁, hb₁, b₂, hb₂, hbne⟩ := Finset.one_lt_card.mp (by omega : 1 < #B)
  set b : G := b₁ - b₂
  have hb0 : b ≠ 0 := sub_ne_zero.mpr hbne
  have hsub_pair : ({0, -b} : Finset G) ⊆ (-b₁) +ᵥ B := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Finset.mem_vadd_finset.mpr ⟨b₁, hb₁, neg_add_cancel b₁⟩
    · rw [Finset.mem_singleton.mp hx']
      exact Finset.mem_vadd_finset.mpr ⟨b₂, hb₂, by change -b₁ + b₂ = -(b₁ - b₂); abel⟩
  let ℱ₁ := (Finset.univ : Finset (Finset G × Finset G)).filter
    fun AC ↦ IsSumAvoidingTriple AC.1 B AC.2
  let ℱ₂ := (Finset.univ : Finset (Finset G × Finset G)).filter
    fun AC ↦ IsSumAvoidingTriple AC.1 ({0, -b} : Finset G) AC.2
  have hinj : Set.InjOn (fun AC : Finset G × Finset G ↦ (AC.1, (-b₁) +ᵥ AC.2)) (ℱ₁ : Set _) := by
    intro ⟨A₁, C₁⟩ _ ⟨A₂, C₂⟩ _ heq
    have h1 := Prod.mk.inj heq
    exact Prod.ext h1.1 (vadd_left_cancel (-b₁) h1.2)
  have hmaps : Set.MapsTo (fun AC : Finset G × Finset G ↦ (AC.1, (-b₁) +ᵥ AC.2))
      (ℱ₁ : Set _) (ℱ₂ : Set _) := by
    intro ⟨A, C⟩ hAC
    have htr := (Finset.mem_filter.mp hAC).2
    have htr' := (isSumAvoidingTriple_vadd_right (-b₁) A B C).mp htr
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha x hx c hc ↦ ?_⟩
    exact htr' a ha x (hsub_pair hx) c hc
  have hcard_le : #ℱ₁ ≤ #ℱ₂ := Finset.card_le_card_of_injOn _ hmaps hinj
  have hℱ₂_eq : #ℱ₂ = ∑ C : Finset G,
      #{A : Finset G | IsSumAvoidingTriple A ({0, -b} : Finset G) C} := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    refine Finset.card_nbij' (fun AC ↦ AC.1) (fun A ↦ (A, C))
      (fun AC hAC ↦ ?_) (fun A hA ↦ ?_) (fun AC hAC ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [ℱ₂, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hAC ⊢
      rw [hAC.2] at hAC; exact hAC.1
    · simp only [ℱ₂, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        and_true] at hA ⊢
      exact hA
    · simp only [Finset.mem_coe, Finset.mem_filter] at hAC; ext <;> simp [hAC.2]
  have hreal_ℱ₂ : (#ℱ₂ : ℝ) ≤ (29 / 10 : ℝ) ^ Fintype.card G := by
    rw [hℱ₂_eq, Nat.cast_sum]
    have hterm : ∀ C : Finset G,
        (#{A : Finset G | IsSumAvoidingTriple A ({0, -b} : Finset G) C} : ℝ) =
          (2 : ℝ) ^ (Fintype.card G - #(C ∪ (b +ᵥ C))) := by
      intro C
      exact_mod_cast card_filter_isSumAvoidingTriple_pair b C
    rw [Finset.sum_congr rfl fun C _ ↦ hterm C]
    exact sum_two_pow_sub_card_union_vadd_le hb0
  exact (Nat.cast_le.mpr hcard_le).trans hreal_ℱ₂

/-- **Small-set regime bound (Section 5, eq. `\eqref{eq:ac}`)**: in any finite additive abelian
group `G` of order `N = Fintype.card G`, the number of sum-avoiding triples `(A, B, C)` with
`2 ≤ min #A (min #B #C)` and `min #A (min #B #C) ≤ (1 / 10000) * N` is at most
`3 * (297 / 100 : ℝ) ^ N`. -/
theorem card_sumAvoidingTriple_two_le_min_le_eps_le (G : Type*) [AddCommGroup G] [Fintype G]
    [DecidableEq G] :
    (#{t ∈ (Finset.univ : Finset (Finset G × Finset G × Finset G)) |
        2 ≤ min #t.1 (min #t.2.1 #t.2.2) ∧
          (min #t.1 (min #t.2.1 #t.2.2) : ℝ) ≤ (1 / 10000 : ℝ) * (Fintype.card G : ℝ) ∧
          IsSumAvoidingTriple t.1 t.2.1 t.2.2} : ℝ) ≤
      3 * (297 / 100 : ℝ) ^ Fintype.card G := by
  set N := Fintype.card G
  set ε₀ : ℝ := 1 / 10000
  let SmallB := (Finset.univ : Finset (Finset G)).filter
    fun B ↦ 2 ≤ #B ∧ (#B : ℝ) ≤ ε₀ * (N : ℝ)
  let TriB := (Finset.univ : Finset (Finset G × Finset G × Finset G)).filter
    fun t ↦ t.2.1 ∈ SmallB ∧ IsSumAvoidingTriple t.1 t.2.1 t.2.2
  let TriA := (Finset.univ : Finset (Finset G × Finset G × Finset G)).filter
    fun t ↦ t.1 ∈ SmallB ∧ IsSumAvoidingTriple t.1 t.2.1 t.2.2
  let TriC := (Finset.univ : Finset (Finset G × Finset G × Finset G)).filter
    fun t ↦ t.2.2 ∈ SmallB ∧ IsSumAvoidingTriple t.1 t.2.1 t.2.2
  let AllSmall := (Finset.univ : Finset (Finset G × Finset G × Finset G)).filter
    fun t ↦ 2 ≤ min #t.1 (min #t.2.1 #t.2.2) ∧
      (min #t.1 (min #t.2.1 #t.2.2) : ℝ) ≤ ε₀ * (N : ℝ) ∧
      IsSumAvoidingTriple t.1 t.2.1 t.2.2
  have hsub : AllSmall ⊆ TriA ∪ TriB ∪ TriC := by
    intro ⟨A, B, C⟩ ht
    obtain ⟨_, hmin2, hmin_le, htr⟩ := Finset.mem_filter.mp ht
    simp only [TriA, TriB, TriC, SmallB, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    have hA2 : 2 ≤ #A := le_trans hmin2 (min_le_left _ _)
    have hB2 : 2 ≤ #B := le_trans hmin2 ((min_le_right _ _).trans (min_le_left _ _))
    have hC2 : 2 ≤ #C := le_trans hmin2 ((min_le_right _ _).trans (min_le_right _ _))
    rcases le_total #A (min #B #C) with hA_min | hBC_min
    · have hA_min_r : (#A : ℝ) ≤ min (#B : ℝ) (#C : ℝ) := by exact_mod_cast hA_min
      rw [min_eq_left hA_min_r] at hmin_le
      exact Or.inl (Or.inl ⟨⟨hA2, hmin_le⟩, htr⟩)
    · have hBC_min_r : min (#B : ℝ) (#C : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hBC_min
      rw [min_eq_right hBC_min_r] at hmin_le
      rcases le_total #B #C with hB_min | hC_min
      · have hB_min_r : (#B : ℝ) ≤ (#C : ℝ) := by exact_mod_cast hB_min
        rw [min_eq_left hB_min_r] at hmin_le
        exact Or.inl (Or.inr ⟨⟨hB2, hmin_le⟩, htr⟩)
      · have hC_min_r : (#C : ℝ) ≤ (#B : ℝ) := by exact_mod_cast hC_min
        rw [min_eq_right hC_min_r] at hmin_le
        exact Or.inr ⟨⟨hC2, hmin_le⟩, htr⟩
  have hTriA_eq : #TriA = #TriB := by
    refine Finset.card_nbij' (fun t ↦ (t.2.1, t.1, t.2.2)) (fun t ↦ (t.2.1, t.1, t.2.2))
      (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    · simp only [TriA, TriB, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨ht.1, isSumAvoidingTriple_comm.mp ht.2⟩
    · simp only [TriA, TriB, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨ht.1, isSumAvoidingTriple_comm.mp ht.2⟩
  have hTriC_eq : #TriC = #TriB := by
    refine Finset.card_nbij' (fun t ↦ (-t.1, t.2.2, t.2.1)) (fun t ↦ (-t.1, t.2.2, t.2.1))
      (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun _ _ ↦ by ext <;> simp) (fun _ _ ↦ by ext <;> simp)
    · simp only [TriC, TriB, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨ht.1, isSumAvoidingTriple_neg_swap_right.mp ht.2⟩
    · simp only [TriC, TriB, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨ht.1, isSumAvoidingTriple_neg_swap_right.mp ht.2⟩
  have hTriB_decomp : #TriB = ∑ B ∈ SmallB,
      #{AC : Finset G × Finset G | IsSumAvoidingTriple AC.1 B AC.2} := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun t : Finset G × Finset G × Finset G ↦ t.2.1)
      (t := SmallB) (fun t ht ↦ (Finset.mem_filter.mp ht).2.1)]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    refine Finset.card_nbij' (fun t ↦ (t.1, t.2.2)) (fun AC ↦ (AC.1, B, AC.2))
      (fun t ht ↦ ?_) (fun AC hAC ↦ ?_) (fun t ht ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [TriB, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      rw [← ht.2]; exact ht.1.2
    · simp only [TriB, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        and_true] at hAC ⊢
      exact ⟨hB, hAC⟩
    · simp only [Finset.mem_coe, Finset.mem_filter] at ht; ext <;> simp [ht.2]
  have hSmallB_sub : SmallB ⊆ (Finset.univ : Finset G).powerset.filter
      fun B ↦ (#B : ℝ) ≤ ε₀ * (N : ℝ) := fun B hB ↦
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ B),
      (Finset.mem_filter.mp hB).2.2⟩
  have hSmallB_le : (#SmallB : ℝ) ≤ ((Real.exp 1 / ε₀) ^ ε₀) ^ N :=
    (Nat.cast_le.mpr (Finset.card_le_card hSmallB_sub)).trans
      (card_subset_of_card_le_bound Finset.univ (by dsimp [ε₀]; norm_num) (by dsimp [ε₀]; norm_num))
  have hTriB_real : (#TriB : ℝ) ≤ (297 / 100 : ℝ) ^ N := by
    rw [hTriB_decomp, Nat.cast_sum]
    calc ∑ B ∈ SmallB, (#{AC : Finset G × Finset G | IsSumAvoidingTriple AC.1 B AC.2} : ℝ)
        ≤ ∑ _B ∈ SmallB, (29 / 10 : ℝ) ^ N :=
          Finset.sum_le_sum fun B hB ↦
            card_sumAvoidingTriple_pair_second_le (Finset.mem_filter.mp hB).2.1
      _ = (#SmallB : ℝ) * (29 / 10 : ℝ) ^ N := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Real.exp 1 / ε₀) ^ ε₀) ^ N * (29 / 10 : ℝ) ^ N :=
          mul_le_mul_of_nonneg_right hSmallB_le (by positivity)
      _ ≤ (45 / 44 : ℝ) ^ N * (29 / 10 : ℝ) ^ N :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) exp_div_eps_zero_rpow_le N) (by positivity)
      _ = ((45 / 44 : ℝ) * (29 / 10 : ℝ)) ^ N := (mul_pow _ _ N).symm
      _ ≤ (297 / 100 : ℝ) ^ N := pow_le_pow_left₀ (by positivity) (by norm_num) N
  have hnat_union : #AllSmall ≤ #TriA + #TriB + #TriC :=
    (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (by gcongr; exact Finset.card_union_le _ _))
  have hreal_union : (#AllSmall : ℝ) ≤ (#TriA : ℝ) + (#TriB : ℝ) + (#TriC : ℝ) := by
    exact_mod_cast hnat_union
  have hA_real : (#TriA : ℝ) = (#TriB : ℝ) := by exact_mod_cast hTriA_eq
  have hC_real : (#TriC : ℝ) = (#TriB : ℝ) := by exact_mod_cast hTriC_eq
  linarith

end SmallSetRegime

/-! ### Dense Three-Step Bohr-Covering Cascade (`ε₀ |G| < min(|A|, |B|, |C|)`) -/

section DenseRegime

private lemma addConvolution_comm_apply {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (x : G) : A.addConvolution B x = B.addConvolution A x := by
  unfold Finset.addConvolution
  refine Finset.card_nbij' (fun p ↦ (p.2, p.1)) (fun p ↦ (p.2, p.1)) ?_ ?_
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · intro p hp; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, add_comm p.2 p.1 ▸ hp.2⟩
  · intro p hp; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, add_comm p.2 p.1 ▸ hp.2⟩

private noncomputable def cascadeD (eps alpha : ℝ) : ℕ :=
  ⌊2 * eps⁻¹ ^ 2 * Real.logb 2 (1 / alpha)⌋₊

private noncomputable def cascadeK (delta : ℝ) (D : ℕ) : ℕ :=
  ⌊(48 * Real.pi * max 1 (D : ℝ) / delta) ^ D⌋₊

private lemma exists_bohr_step
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hN : 100000 ≤ Fintype.card G) {A B C : Finset G}
    (δ ε α_min c_min : ℝ)
    (hα_min : 0 < α_min) (hα_gt : α_min * (Fintype.card G : ℝ) < #A)
    (hB_gt : (1 / 30000 : ℝ) * (Fintype.card G : ℝ) < #B)
    (hc_gt : c_min * (Fintype.card G : ℝ) < #C)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hnum : 9 * ε ^ 2 * δ⁻¹ ^ 2 ≤ 1 / 100000)
    (hdisj : Disjoint C (popularSumset A B δ)) :
    ∃ (Y W : Finset G) (Γ : Finset (AddChar G ℂ)) (S : Finset G),
      C \ Y ⊆ W ∧
      (#Y : ℝ) ≤ (1 / 100000 : ℝ) * (Fintype.card G : ℝ) ∧
      #Γ ≤ cascadeD ε α_min ∧
      #S ≤ cascadeK δ (cascadeD ε α_min) ∧
      W = S.biUnion (fun s ↦ s +ᵥ AddChar.bohrFinset Γ
        ((δ / 6) * (((#A : ℝ) / (Fintype.card G : ℝ)) *
          ((#B : ℝ) / (Fintype.card G : ℝ))) ^ (-(1 : ℝ) / 2) / max 1 (#Γ : ℝ))) ∧
      Disjoint (W \ Y) (popularSumset A B (2 * δ)) ∧
      (c_min - 1 / 100000) * (Fintype.card G : ℝ) < #(W \ Y) := by
  set N : ℝ := (Fintype.card G : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (by omega)
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by
    by_contra h0; push Not at h0; rw [Nat.le_zero.mp h0] at hα_gt; simp at hα_gt
    nlinarith)
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by
    by_contra h0; push Not at h0; rw [Nat.le_zero.mp h0] at hB_gt; simp at hB_gt; linarith)
  set α : ℝ := (#A : ℝ) / N
  set β : ℝ := (#B : ℝ) / N
  have hα_eq : (#A : ℝ) = α * N := (div_mul_cancel₀ _ hN_pos.ne').symm
  have hβ_eq : (#B : ℝ) = β * N := (div_mul_cancel₀ _ hN_pos.ne').symm
  have hα_gt' : α_min < α := (lt_div_iff₀ hN_pos).mpr hα_gt
  have hα_le1 : α ≤ 1 :=
    (div_le_one hN_pos).mpr (by dsimp [N]; exact_mod_cast Finset.card_le_univ A)
  have hβ_le1 : β ≤ 1 :=
    (div_le_one hN_pos).mpr (by dsimp [N]; exact_mod_cast Finset.card_le_univ B)
  have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hN_pos.le
  have hβ0 : 0 ≤ β := div_nonneg (Nat.cast_nonneg _) hN_pos.le
  obtain ⟨Y, W, Γ, S, hCY, hY_card, hΓ_dim, hW_def, _, hS_exp, hW_disj⟩ :=
    exists_bohrUnion_cover_disjoint_popularAdd_group hA_ne hB_ne hα_eq hβ_eq
      hδ0 hε0 hε1 hdisj
  rw [(two_mul δ).symm] at hW_disj
  have hY_le : (#Y : ℝ) ≤ (1 / 100000 : ℝ) * N := by
    have h1 : 9 * ε ^ 2 * α ^ 2 * β * δ⁻¹ ^ 2 ≤ 1 / 100000 := by
      have ha2 : α ^ 2 ≤ 1 := by nlinarith
      have hc0 : 0 ≤ 9 * ε ^ 2 * δ⁻¹ ^ 2 := by
        exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)
      calc 9 * ε ^ 2 * α ^ 2 * β * δ⁻¹ ^ 2
          = 9 * ε ^ 2 * δ⁻¹ ^ 2 * (α ^ 2 * β) := by ring
        _ ≤ 9 * ε ^ 2 * δ⁻¹ ^ 2 * (1 * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul ha2 hβ_le1 hβ0 zero_le_one) hc0
        _ ≤ 1 / 100000 := by linarith
    exact hY_card.trans (mul_le_mul_of_nonneg_right h1 hN_pos.le)
  have hΓ_le : #Γ ≤ cascadeD ε α_min := by
    dsimp [cascadeD]
    refine hΓ_dim.trans (Nat.floor_mono ?_)
    have hα_pos : 0 < α := lt_trans hα_min hα_gt'
    have hlog_le : Real.logb 2 (1 / α) ≤ Real.logb 2 (1 / α_min) :=
      (Real.logb_le_logb (by norm_num) (one_div_pos.mpr hα_pos) (one_div_pos.mpr hα_min)).mpr
        (one_div_le_one_div_of_le hα_min hα_gt'.le)
    exact mul_le_mul_of_nonneg_left hlog_le (mul_nonneg (by norm_num) (sq_nonneg _))
  have hS_le : #S ≤ cascadeK δ (cascadeD ε α_min) := by
    dsimp [cascadeK]
    set D := cascadeD ε α_min
    refine Nat.le_floor (hS_exp.trans ?_)
    have hsq1 : Real.sqrt (α * β) ≤ 1 := by
      refine (Real.sqrt_le_sqrt ?_).trans_eq Real.sqrt_one
      nlinarith
    have hmax : max 1 (#Γ : ℝ) ≤ max 1 (D : ℝ) := max_le_max_left 1 (by exact_mod_cast hΓ_le)
    have hpi : 0 ≤ 48 * Real.pi := mul_nonneg (by norm_num) Real.pi_pos.le
    have hmax0 : 0 ≤ max 1 (#Γ : ℝ) := le_trans zero_le_one (le_max_left 1 _)
    have hnum_le : 48 * Real.pi * max 1 (#Γ : ℝ) * Real.sqrt (α * β) ≤
        48 * Real.pi * max 1 (D : ℝ) := by
      calc 48 * Real.pi * max 1 (#Γ : ℝ) * Real.sqrt (α * β)
          ≤ 48 * Real.pi * max 1 (#Γ : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hsq1 (mul_nonneg hpi hmax0)
        _ ≤ 48 * Real.pi * max 1 (D : ℝ) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left hmax hpi
    have hbase_le : 48 * Real.pi * max 1 (#Γ : ℝ) * Real.sqrt (α * β) / δ ≤
        48 * Real.pi * max 1 (D : ℝ) / δ := div_le_div_of_nonneg_right hnum_le hδ0.le
    have hbase0 : 0 ≤ 48 * Real.pi * max 1 (#Γ : ℝ) * Real.sqrt (α * β) / δ :=
      div_nonneg (mul_nonneg (mul_nonneg hpi hmax0) (Real.sqrt_nonneg _)) hδ0.le
    calc (48 * Real.pi * max 1 (#Γ : ℝ) * Real.sqrt (α * β) / δ) ^ #Γ
        ≤ (48 * Real.pi * max 1 (D : ℝ) / δ) ^ #Γ := pow_le_pow_left₀ hbase0 hbase_le #Γ
      _ ≤ (48 * Real.pi * max 1 (D : ℝ) / δ) ^ D := by
          refine pow_le_pow_right₀ ?_ hΓ_le
          have h48 : (1 : ℝ) ≤ 48 * Real.pi * max 1 (D : ℝ) := by
            have h2 := mul_le_mul_of_nonneg_left Real.two_le_pi (by norm_num : (0 : ℝ) ≤ 48)
            have h3 := mul_le_mul_of_nonneg_left (le_max_left 1 (D : ℝ)) hpi
            linarith
          rw [le_div_iff₀ hδ0]; linarith
  have hWY_gt : (c_min - 1 / 100000) * N < #(W \ Y) := by
    have hsub : C \ Y ⊆ W \ Y := Finset.subset_sdiff.mpr ⟨hCY, Finset.disjoint_sdiff.symm⟩
    have h1 : #C ≤ #(W \ Y) + #Y := by
      calc #C = #(C \ Y) + #(C ∩ Y) := (Finset.card_sdiff_add_card_inter C Y).symm
        _ ≤ #(W \ Y) + #Y := Nat.add_le_add (Finset.card_le_card hsub)
            (Finset.card_le_card Finset.inter_subset_right)
    have h2 : (#C : ℝ) ≤ (#(W \ Y) : ℝ) + (#Y : ℝ) := by exact_mod_cast h1
    linarith
  exact ⟨Y, W, Γ, S, hCY, hY_le, hΓ_le, hS_le, hW_def, hW_disj, hWY_gt⟩

private lemma exists_three_step_bohr_cascade
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hN : 100000 ≤ Fintype.card G) {A B C : Finset G}
    (hA_gt : (1 / 10000 : ℝ) * (Fintype.card G : ℝ) < #A)
    (hB_gt : (1 / 10000 : ℝ) * (Fintype.card G : ℝ) < #B)
    (hC_gt : (1 / 10000 : ℝ) * (Fintype.card G : ℝ) < #C)
    (htr : IsSumAvoidingTriple A B C) :
    let D_C : ℕ := cascadeD (1 / 10 ^ 32) (1 / 10000)
    let D_A : ℕ := cascadeD (1 / 10 ^ 23) (1 / 30000)
    let D_B : ℕ := cascadeD (1 / 10 ^ 14) (1 / 50000)
    let K_C : ℕ := cascadeK ((1 / 10 ^ 28 : ℝ) / 2) D_C
    let K_A : ℕ := cascadeK (1 / 10 ^ 19) D_A
    let K_B : ℕ := cascadeK (2 / 10 ^ 10) D_B
    ∃ (Γ_C Γ_A Γ_B : Finset (AddChar G ℂ)) (S_C S_A S_B : Finset G)
      (m₁_C m₂_C m₁_A m₂_A m₁_B m₂_B : ℕ),
      #Γ_C ≤ D_C ∧ #S_C ≤ K_C ∧
      #Γ_A ≤ D_A ∧ #S_A ≤ K_A ∧
      #Γ_B ≤ D_B ∧ #S_B ≤ K_B ∧
      m₁_C ∈ Finset.Icc 1 (Fintype.card G) ∧ m₂_C ∈ Finset.Icc 1 (Fintype.card G) ∧
      m₁_A ∈ Finset.Icc 1 (Fintype.card G) ∧ m₂_A ∈ Finset.Icc 1 (Fintype.card G) ∧
      m₁_B ∈ Finset.Icc 1 (Fintype.card G) ∧ m₂_B ∈ Finset.Icc 1 (Fintype.card G) ∧
      let N : ℝ := (Fintype.card G : ℝ)
      let W_C : Finset G := S_C.biUnion fun s ↦ s +ᵥ AddChar.bohrFinset Γ_C
        (((1 / 10 ^ 28 : ℝ) / 2 / 6) * (((m₁_C : ℝ) / N) * ((m₂_C : ℝ) / N)) ^ (-(1 : ℝ) / 2) /
          max 1 (#Γ_C : ℝ))
      let W_A : Finset G := S_A.biUnion fun s ↦ s +ᵥ AddChar.bohrFinset Γ_A
        (((1 / 10 ^ 19 : ℝ) / 6) * (((m₁_A : ℝ) / N) * ((m₂_A : ℝ) / N)) ^ (-(1 : ℝ) / 2) /
          max 1 (#Γ_A : ℝ))
      let W_B : Finset G := S_B.biUnion fun s ↦ s +ᵥ AddChar.bohrFinset Γ_B
        (((2 / 10 ^ 10 : ℝ) / 6) * (((m₁_B : ℝ) / N) * ((m₂_B : ℝ) / N)) ^ (-(1 : ℝ) / 2) /
          max 1 (#Γ_B : ℝ))
      ∃ (A' Y_A B' Y_B Y_C : Finset G),
        A' ⊆ A ∧ (#A' : ℝ) ≤ (1 / 100000 : ℝ) * N ∧
        (A \ A') \ Y_A ⊆ W_A ∧ (#Y_A : ℝ) ≤ (1 / 100000 : ℝ) * N ∧
        B' ⊆ -B ∧ (#B' : ℝ) ≤ (1 / 100000 : ℝ) * N ∧
        ((-B) \ B') \ Y_B ⊆ W_B ∧ (#Y_B : ℝ) ≤ (1 / 100000 : ℝ) * N ∧
        C \ Y_C ⊆ W_C ∧ (#Y_C : ℝ) ≤ (1 / 100000 : ℝ) * N ∧
        (#(W_A \ Y_A) : ℝ) + (#(W_B \ Y_B) : ℝ) + (#(W_C \ Y_C) : ℝ) ≤ (25 / 16 : ℝ) * N := by
  intro D_C D_A D_B K_C K_A K_B
  set N : ℝ := (Fintype.card G : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (by omega)
  have hG_gt1 : 1 < Fintype.card G := by omega
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by
    by_contra h0; push Not at h0; rw [Nat.le_zero.mp h0] at hA_gt; simp at hA_gt; linarith)
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by
    by_contra h0; push Not at h0; rw [Nat.le_zero.mp h0] at hB_gt; simp at hB_gt; linarith)
  have hC_disj0 : Disjoint C (popularSumset A B ((1 / 10 ^ 28 : ℝ) / 2)) := by
    rw [Finset.disjoint_left]; intro c hc hpop
    have h1 := mem_popularSumset_iff.mp hpop
    have h2 : c ∉ A + B := Finset.disjoint_left.mp
      ((isSumAvoidingTriple_iff_disjoint A B C).mp htr).symm hc
    rw [Finset.addConvolution_eq_zero.mpr h2, Nat.cast_zero] at h1
    have : 0 < ((1 / 10 ^ 28 : ℝ) / 2) * N := by positivity
    linarith
  -- Step 1: Cover C
  obtain ⟨Y_C, W_C, Γ_C, S_C, hCY_C, hYC_le, hΓC_le, hSC_le, hWC_def, hWC_disj0, hWC'_gt0⟩ :=
    exists_bohr_step hN ((1 / 10 ^ 28 : ℝ) / 2) (1 / 10 ^ 32) (1 / 10000) (1 / 10000)
      (by norm_num) hA_gt (by linarith) hC_gt
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hC_disj0
  set W_C' : Finset G := W_C \ Y_C
  have hWC'_gt : (1 / 30000 : ℝ) * N < #W_C' := by linarith
  have hWC'_ne : W_C'.Nonempty := Finset.card_pos.mp (by
    by_contra h0; push Not at h0; rw [Nat.le_zero.mp h0] at hWC'_gt; simp at hWC'_gt; linarith)
  have hWC_disj : Disjoint W_C' (popularSumset A B (1 / 10 ^ 28 : ℝ)) := by
    convert hWC_disj0 using 2; norm_num
  -- Step 2: Lemma 1 on (A, B, W_C'), then cover A \ A'
  obtain ⟨A', hA'_sub, hA'_card, hA1_disj0⟩ :=
    exists_subset_sdiff_disjoint_popularSub hA_ne (by norm_num) (by norm_num)
      (show (1 : ℝ) < 100000 by norm_num) hA_gt.le hWC_disj
  have hA'_le : (#A' : ℝ) ≤ (1 / 100000 : ℝ) * N := by
    have hAN : (#A : ℝ) ≤ N := by dsimp [N]; exact_mod_cast Finset.card_le_univ A
    calc (#A' : ℝ) ≤ (#A : ℝ) / 100000 := hA'_card
      _ ≤ N / 100000 := div_le_div_of_nonneg_right hAN (by norm_num)
      _ = (1 / 100000 : ℝ) * N := by ring
  set A₁ : Finset G := A \ A'
  have hA1_gt : (1 / 30000 : ℝ) * N < #A₁ := by
    have h1 : (#A₁ : ℝ) + (#A' : ℝ) = (#A : ℝ) :=
      by exact_mod_cast Finset.card_sdiff_add_card_eq_card hA'_sub
    linarith
  have hA1_disj : Disjoint A₁ (popularSumset W_C' (-B) (1 / 10 ^ 19 : ℝ)) := by
    convert hA1_disj0 using 2; norm_num
  have hnegB_gt : (1 / 10000 : ℝ) * N < #(-B) := by rw [Finset.card_neg]; exact hB_gt
  obtain ⟨Y_A, W_A, Γ_A, S_A, hAY_A, hYA_le, hΓA_le, hSA_le, hWA_def, hWA_disj, hWA'_gt0⟩ :=
    exists_bohr_step hN (1 / 10 ^ 19) (1 / 10 ^ 23) (1 / 30000) (1 / 30000)
      (by norm_num) hWC'_gt (by linarith) hA1_gt
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA1_disj
  set W_A' : Finset G := W_A \ Y_A
  have hWA'_gt : (1 / 50000 : ℝ) * N < #W_A' := by linarith
  have hWA'_ne : W_A'.Nonempty := Finset.card_pos.mp (by
    by_contra h0; push Not at h0; rw [Nat.le_zero.mp h0] at hWA'_gt; simp at hWA'_gt; linarith)
  -- Step 3: Lemma 1 on (-B, W_C', W_A'), then cover (-B) \ B'
  have hWA_disj_comm : Disjoint W_A' (popularSumset (-B) W_C' (2 * (1 / 10 ^ 19 : ℝ))) := by
    rw [Finset.disjoint_left] at hWA_disj ⊢
    intro x hx hpop
    apply hWA_disj hx
    rw [mem_popularSumset_iff, addConvolution_comm_apply] at hpop
    exact mem_popularSumset_iff.mpr hpop
  obtain ⟨B', hB'_sub, hB'_card, hB1_disj0⟩ :=
    exists_subset_sdiff_disjoint_popularSub hB_ne.neg (by norm_num) (by norm_num)
      (show (1 : ℝ) < 100000 by norm_num) hnegB_gt.le hWA_disj_comm
  have hB'_le : (#B' : ℝ) ≤ (1 / 100000 : ℝ) * N := by
    have hBN : (#(-B) : ℝ) ≤ N := by dsimp [N]; exact_mod_cast Finset.card_le_univ (-B)
    calc (#B' : ℝ) ≤ (#(-B) : ℝ) / 100000 := hB'_card
      _ ≤ N / 100000 := div_le_div_of_nonneg_right hBN (by norm_num)
      _ = (1 / 100000 : ℝ) * N := by ring
  set B₁ : Finset G := (-B) \ B'
  have hB1_gt : (1 / 30000 : ℝ) * N < #B₁ := by
    have h1 : (#B₁ : ℝ) + (#B' : ℝ) = (#(-B) : ℝ) :=
      by exact_mod_cast Finset.card_sdiff_add_card_eq_card hB'_sub
    linarith
  have hB1_disj : Disjoint B₁ (popularSumset W_A' (-W_C') (2 / 10 ^ 10 : ℝ)) := by
    convert hB1_disj0 using 2; norm_num
  have hnegWC'_gt : (1 / 30000 : ℝ) * N < #(-W_C') := by rw [Finset.card_neg]; exact hWC'_gt
  obtain ⟨Y_B, W_B, Γ_B, S_B, hBY_B, hYB_le, hΓB_le, hSB_le, hWB_def, hWB_disj, hWB'_gt0⟩ :=
    exists_bohr_step hN (2 / 10 ^ 10) (1 / 10 ^ 14) (1 / 50000) (1 / 30000)
      (by norm_num) hWA'_gt hnegWC'_gt hB1_gt
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hB1_disj
  set W_B' : Finset G := W_B \ Y_B
  have hWB'_gt : (1 / 50000 : ℝ) * N < #W_B' := by linarith
  have hWB'_ne : W_B'.Nonempty := Finset.card_pos.mp (by
    by_contra h0; push Not at h0; rw [Nat.le_zero.mp h0] at hWB'_gt; simp at hWB'_gt; linarith)
  -- Step 4: Green-Ruzsa bound on (W_B', W_A', -W_C')
  have hsqrt : Real.sqrt (2 * (2 / 10 ^ 10 : ℝ)) = 1 / 50000 := by
    rw [show 2 * (2 / 10 ^ 10 : ℝ) = (1 / 50000 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hgr := card_add_card_add_card_le_of_disjoint_popularSumset hG_gt1 W_B' W_A' (-W_C') hWB'_ne
    (by norm_num) (by norm_num) (by rw [hsqrt]; exact hWA'_gt)
    (by rw [hsqrt, Finset.card_neg]; linarith) hWB_disj
  rw [hsqrt, Finset.card_neg] at hgr
  have hsum_W_le : (#W_A' : ℝ) + (#W_B' : ℝ) + (#W_C' : ℝ) ≤ (25 / 16 : ℝ) * N := by linarith
  refine ⟨Γ_C, Γ_A, Γ_B, S_C, S_A, S_B, #A, #B, #W_C', #(-B), #W_A', #(-W_C'),
    hΓC_le, hSC_le, hΓA_le, hSA_le, hΓB_le, hSB_le,
    Finset.mem_Icc.mpr ⟨hA_ne.card_pos, Finset.card_le_univ _⟩,
    Finset.mem_Icc.mpr ⟨hB_ne.card_pos, Finset.card_le_univ _⟩,
    Finset.mem_Icc.mpr ⟨hWC'_ne.card_pos, Finset.card_le_univ _⟩,
    Finset.mem_Icc.mpr ⟨hB_ne.neg.card_pos, Finset.card_le_univ _⟩,
    Finset.mem_Icc.mpr ⟨hWA'_ne.card_pos, Finset.card_le_univ _⟩,
    Finset.mem_Icc.mpr ⟨hWC'_ne.neg.card_pos, Finset.card_le_univ _⟩,
    A', Y_A, B', Y_B, Y_C, hA'_sub, hA'_le, hWA_def ▸ hAY_A, hYA_le,
    hB'_sub, hB'_le, hWB_def ▸ hBY_B, hYB_le, hWC_def ▸ hCY_C, hYC_le, ?_⟩
  rw [← hWA_def, ← hWB_def, ← hWC_def]
  exact hsum_W_le

/-- **Dense-regime exponential bound (Sections 5–6)**: for any finite additive abelian group `G`
of order `N = Fintype.card G ≥ 100000`, there exist constants `C_dense > 0` and `D_dense : ℕ`
(independent of `G`) such that the number of sum-avoiding triples `(A, B, C)` with
`(1 / 10000) * N < min #A (min #B #C)` is at most
`C_dense * (N + 1) ^ D_dense * ((2 : ℝ) ^ (101 / 64 : ℝ)) ^ N`. -/
theorem card_dense_sumAvoidingTriple_refined_le :
    ∃ (C_dense : ℝ) (D_dense : ℕ), 0 < C_dense ∧
      ∀ (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G],
        100000 ≤ Fintype.card G →
        (#{t ∈ (Finset.univ : Finset (Finset G × Finset G × Finset G)) |
            (1 / 10000 : ℝ) * (Fintype.card G : ℝ) < min #t.1 (min #t.2.1 #t.2.2) ∧
              IsSumAvoidingTriple t.1 t.2.1 t.2.2} : ℝ) ≤
          C_dense * ((Fintype.card G : ℝ) + 1) ^ D_dense *
            ((2 : ℝ) ^ (101 / 64 : ℝ)) ^ Fintype.card G := by
  let D_C : ℕ := cascadeD (1 / 10 ^ 32) (1 / 10000)
  let D_A : ℕ := cascadeD (1 / 10 ^ 23) (1 / 30000)
  let D_B : ℕ := cascadeD (1 / 10 ^ 14) (1 / 50000)
  let K_C : ℕ := cascadeK ((1 / 10 ^ 28 : ℝ) / 2) D_C
  let K_A : ℕ := cascadeK (1 / 10 ^ 19) D_A
  let K_B : ℕ := cascadeK (2 / 10 ^ 10) D_B
  refine ⟨((D_C : ℝ) + 1) * ((K_C : ℝ) + 1) * ((D_A : ℝ) + 1) * ((K_A : ℝ) + 1) *
      ((D_B : ℝ) + 1) * ((K_B : ℝ) + 1),
    D_C + K_C + D_A + K_A + D_B + K_B + 6, by positivity, fun G _ _ _ hN100k ↦ ?_⟩
  set N := Fintype.card G
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let ℱ := (Finset.univ : Finset (Finset G × Finset G × Finset G)).filter
    fun t ↦ (1 / 10000 : ℝ) * (N : ℝ) < min #t.1 (min #t.2.1 #t.2.2) ∧
      IsSumAvoidingTriple t.1 t.2.1 t.2.2
  let ΓCSet := (Finset.univ : Finset (Finset (AddChar G ℂ))).filter fun Γ ↦ #Γ ≤ D_C
  let ΓASet := (Finset.univ : Finset (Finset (AddChar G ℂ))).filter fun Γ ↦ #Γ ≤ D_A
  let ΓBSet := (Finset.univ : Finset (Finset (AddChar G ℂ))).filter fun Γ ↦ #Γ ≤ D_B
  let SCSet := (Finset.univ : Finset (Finset G)).filter fun S ↦ #S ≤ K_C
  let SASet := (Finset.univ : Finset (Finset G)).filter fun S ↦ #S ≤ K_A
  let SBSet := (Finset.univ : Finset (Finset G)).filter fun S ↦ #S ≤ K_B
  let MSet := Finset.Icc 1 N ×ˢ Finset.Icc 1 N
  let ParamSet := (ΓCSet ×ˢ SCSet ×ˢ MSet) ×ˢ (ΓASet ×ˢ SASet ×ˢ MSet) ×ˢ (ΓBSet ×ˢ SBSet ×ˢ MSet)
  let W_C_of : Finset (AddChar G ℂ) × Finset G × ℕ × ℕ → Finset G := fun q ↦
    q.2.1.biUnion fun s ↦ s +ᵥ AddChar.bohrFinset q.1
      (((1 / 10 ^ 28 : ℝ) / 2 / 6) *
        (((q.2.2.1 : ℝ) / (N : ℝ)) * ((q.2.2.2 : ℝ) / (N : ℝ))) ^ (-(1 : ℝ) / 2) /
          max 1 (#q.1 : ℝ))
  let W_A_of : Finset (AddChar G ℂ) × Finset G × ℕ × ℕ → Finset G := fun q ↦
    q.2.1.biUnion fun s ↦ s +ᵥ AddChar.bohrFinset q.1
      (((1 / 10 ^ 19 : ℝ) / 6) *
        (((q.2.2.1 : ℝ) / (N : ℝ)) * ((q.2.2.2 : ℝ) / (N : ℝ))) ^ (-(1 : ℝ) / 2) /
          max 1 (#q.1 : ℝ))
  let W_B_of : Finset (AddChar G ℂ) × Finset G × ℕ × ℕ → Finset G := fun q ↦
    q.2.1.biUnion fun s ↦ s +ᵥ AddChar.bohrFinset q.1
      (((2 / 10 ^ 10 : ℝ) / 6) *
        (((q.2.2.1 : ℝ) / (N : ℝ)) * ((q.2.2.2 : ℝ) / (N : ℝ))) ^ (-(1 : ℝ) / 2) /
          max 1 (#q.1 : ℝ))
  let GoodTriple :
      (Finset (AddChar G ℂ) × Finset G × ℕ × ℕ) ×
      (Finset (AddChar G ℂ) × Finset G × ℕ × ℕ) ×
      (Finset (AddChar G ℂ) × Finset G × ℕ × ℕ) →
      Finset G × Finset G × Finset G → Prop := fun p t ↦
    ∃ (A' Y_A B' Y_B Y_C : Finset G),
      A' ⊆ t.1 ∧ (#A' : ℝ) ≤ (1 / 100000 : ℝ) * (N : ℝ) ∧
      (t.1 \ A') \ Y_A ⊆ W_A_of p.2.1 ∧ (#Y_A : ℝ) ≤ (1 / 100000 : ℝ) * (N : ℝ) ∧
      B' ⊆ -t.2.1 ∧ (#B' : ℝ) ≤ (1 / 100000 : ℝ) * (N : ℝ) ∧
      ((-t.2.1) \ B') \ Y_B ⊆ W_B_of p.2.2 ∧ (#Y_B : ℝ) ≤ (1 / 100000 : ℝ) * (N : ℝ) ∧
      t.2.2 \ Y_C ⊆ W_C_of p.1 ∧ (#Y_C : ℝ) ≤ (1 / 100000 : ℝ) * (N : ℝ) ∧
      (#(W_A_of p.2.1 \ Y_A) : ℝ) + (#(W_B_of p.2.2 \ Y_B) : ℝ) + (#(W_C_of p.1 \ Y_C) : ℝ) ≤
        (25 / 16 : ℝ) * (N : ℝ)
  have hℱ_sub : ℱ ⊆ ParamSet.biUnion fun p ↦ ℱ.filter (GoodTriple p) := by
    intro ⟨A, B, C⟩ ht
    obtain ⟨_, hmin_gt, htr⟩ := Finset.mem_filter.mp ht
    have hA_gt : (1 / 10000 : ℝ) * (N : ℝ) < #A :=
      lt_of_lt_of_le hmin_gt (by exact_mod_cast min_le_left _ _)
    have hB_gt : (1 / 10000 : ℝ) * (N : ℝ) < #B :=
      lt_of_lt_of_le hmin_gt
        (by exact_mod_cast (min_le_right _ _).trans (min_le_left _ _))
    have hC_gt : (1 / 10000 : ℝ) * (N : ℝ) < #C :=
      lt_of_lt_of_le hmin_gt
        (by exact_mod_cast (min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨Γ_C, Γ_A, Γ_B, S_C, S_A, S_B, m₁_C, m₂_C, m₁_A, m₂_A, m₁_B, m₂_B,
      hΓC, hSC, hΓA, hSA, hΓB, hSB, hm1C, hm2C, hm1A, hm2A, hm1B, hm2B, hrest⟩ :=
      exists_three_step_bohr_cascade hN100k hA_gt hB_gt hC_gt htr
    refine Finset.mem_biUnion.mpr
      ⟨((Γ_C, S_C, m₁_C, m₂_C), (Γ_A, S_A, m₁_A, m₂_A), (Γ_B, S_B, m₁_B, m₂_B)),
       Finset.mem_product.mpr
         ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΓC⟩,
            Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSC⟩,
              Finset.mem_product.mpr ⟨hm1C, hm2C⟩⟩⟩,
          Finset.mem_product.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΓA⟩,
               Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSA⟩,
                 Finset.mem_product.mpr ⟨hm1A, hm2A⟩⟩⟩,
             Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΓB⟩,
               Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSB⟩,
                 Finset.mem_product.mpr ⟨hm1B, hm2B⟩⟩⟩⟩⟩,
       Finset.mem_filter.mpr ⟨ht, hrest⟩⟩
  have hfiber_le : ∀ p ∈ ParamSet,
      (#(ℱ.filter (GoodTriple p)) : ℝ) ≤ ((2 : ℝ) ^ (101 / 64 : ℝ)) ^ N := by
    intro p _
    let SmallSet := (Finset.univ : Finset G).powerset.filter
      fun E ↦ (#E : ℝ) ≤ (1 / 100000 : ℝ) * (N : ℝ)
    let RemSet := (SmallSet ×ˢ SmallSet) ×ˢ (SmallSet ×ˢ SmallSet) ×ˢ SmallSet
    have hSmall_le : (#SmallSet : ℝ) ≤ ((2 : ℝ) ^ (1 / 640 : ℝ)) ^ N :=
      (card_subset_of_card_le_bound Finset.univ (by norm_num) (by norm_num)).trans
        (pow_le_pow_left₀ (by positivity) exp_div_small_rpow_le N)
    have hRem_le : (#RemSet : ℝ) ≤ ((2 : ℝ) ^ (1 / 128 : ℝ)) ^ N := by
      have hcardR : (#RemSet : ℝ) = (#SmallSet : ℝ) ^ 5 := by
        simp only [RemSet, Finset.card_product, Nat.cast_mul]; ring
      rw [hcardR]
      calc (#SmallSet : ℝ) ^ 5 ≤ (((2 : ℝ) ^ (1 / 640 : ℝ)) ^ N) ^ 5 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hSmall_le 5
        _ = ((2 : ℝ) ^ (1 / 640 : ℝ)) ^ (N * 5) := (pow_mul _ N 5).symm
        _ = (((2 : ℝ) ^ (1 / 640 : ℝ)) ^ 5) ^ N := by rw [mul_comm N 5, pow_mul]
        _ = ((2 : ℝ) ^ (1 / 128 : ℝ)) ^ N := by
            congr 1
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 640 : ℝ)) 5, ← Real.rpow_mul (by norm_num)]
            norm_num
    let Fiber := ℱ.filter (GoodTriple p)
    have hrem_map : ∀ t ∈ Fiber, ∃ r ∈ RemSet,
        (t.1 \ r.1.1) \ r.1.2 ⊆ W_A_of p.2.1 ∧
        ((-t.2.1) \ r.2.1.1) \ r.2.1.2 ⊆ W_B_of p.2.2 ∧
        t.2.2 \ r.2.2 ⊆ W_C_of p.1 ∧
        (#(W_A_of p.2.1 \ r.1.2) : ℝ) + (#(W_B_of p.2.2 \ r.2.1.2) : ℝ) +
          (#(W_C_of p.1 \ r.2.2) : ℝ) ≤ (25 / 16 : ℝ) * (N : ℝ) := by
      intro t ht
      obtain ⟨A', Y_A, B', Y_B, Y_C, _, hA', hYA_cov, hYA, _, hB', hYB_cov, hYB,
        hYC_cov, hYC, hWsum⟩ := (Finset.mem_filter.mp ht).2
      refine ⟨((A', Y_A), (B', Y_B), Y_C), ?_, hYA_cov, hYB_cov, hYC_cov, hWsum⟩
      simp only [RemSet, SmallSet, Finset.mem_product, Finset.mem_filter, Finset.mem_powerset,
        Finset.subset_univ, true_and]
      exact ⟨⟨hA', hYA⟩, ⟨hB', hYB⟩, hYC⟩
    let GoodRem := RemSet.filter fun r ↦
      (#(W_A_of p.2.1 \ r.1.2) : ℝ) + (#(W_B_of p.2.2 \ r.2.1.2) : ℝ) +
        (#(W_C_of p.1 \ r.2.2) : ℝ) ≤ (25 / 16 : ℝ) * (N : ℝ)
    have hFiber_sub : Fiber ⊆ GoodRem.biUnion fun r ↦ Fiber.filter fun t ↦
        (t.1 \ r.1.1) \ r.1.2 ⊆ W_A_of p.2.1 ∧
        ((-t.2.1) \ r.2.1.1) \ r.2.1.2 ⊆ W_B_of p.2.2 ∧
        t.2.2 \ r.2.2 ⊆ W_C_of p.1 := by
      intro t ht
      obtain ⟨r, hr, h1, h2, h3, h4⟩ := hrem_map t ht
      exact Finset.mem_biUnion.mpr
        ⟨r, Finset.mem_filter.mpr ⟨hr, h4⟩, Finset.mem_filter.mpr ⟨ht, h1, h2, h3⟩⟩
    have hrem_fiber : ∀ r ∈ GoodRem,
        (#(Fiber.filter fun t ↦
          (t.1 \ r.1.1) \ r.1.2 ⊆ W_A_of p.2.1 ∧
          ((-t.2.1) \ r.2.1.1) \ r.2.1.2 ⊆ W_B_of p.2.2 ∧
          t.2.2 \ r.2.2 ⊆ W_C_of p.1) : ℝ) ≤ ((2 : ℝ) ^ (25 / 16 + 1 / 128 : ℝ)) ^ N := by
      intro r hr
      let WA' := W_A_of p.2.1 \ r.1.2
      let WB' := W_B_of p.2.2 \ r.2.1.2
      let WC' := W_C_of p.1 \ r.2.2
      let SubFiber := Fiber.filter fun t ↦
        (t.1 \ r.1.1) \ r.1.2 ⊆ W_A_of p.2.1 ∧
        ((-t.2.1) \ r.2.1.1) \ r.2.1.2 ⊆ W_B_of p.2.2 ∧
        t.2.2 \ r.2.2 ⊆ W_C_of p.1
      let Box := r.1.1.powerset ×ˢ r.1.2.powerset ×ˢ WA'.powerset ×ˢ
        r.2.1.1.powerset ×ˢ r.2.1.2.powerset ×ˢ WB'.powerset ×ˢ
        r.2.2.powerset ×ˢ WC'.powerset
      let Φ : Finset G × Finset G × Finset G →
          Finset G × Finset G × Finset G × Finset G × Finset G × Finset G × Finset G × Finset G :=
        fun t ↦ (t.1 ∩ r.1.1, (t.1 \ r.1.1) ∩ r.1.2, t.1 ∩ WA',
          (-t.2.1) ∩ r.2.1.1, ((-t.2.1) \ r.2.1.1) ∩ r.2.1.2, (-t.2.1) ∩ WB',
          t.2.2 ∩ r.2.2, t.2.2 ∩ WC')
      have hrecon : ∀ (X A' Y W : Finset G), (X \ A') \ Y ⊆ W →
          X = (X ∩ A') ∪ ((X \ A') ∩ Y) ∪ (X ∩ (W \ Y)) := by
        intro X A' Y W hcov
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · intro hx
          by_cases hxA : x ∈ A'
          · exact Or.inl (Or.inl ⟨hx, hxA⟩)
          · by_cases hxY : x ∈ Y
            · exact Or.inl (Or.inr ⟨⟨hx, hxA⟩, hxY⟩)
            · have hxW := hcov (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hx, hxA⟩, hxY⟩)
              exact Or.inr ⟨hx, hxW, hxY⟩
        · rintro ((⟨hx, _⟩ | ⟨⟨hx, _⟩, _⟩) | ⟨hx, _⟩) <;> exact hx
      have hinj : Set.InjOn Φ (SubFiber : Set _) := by
        intro ⟨A₁, B₁, C₁⟩ ht1 ⟨A₂, B₂, C₂⟩ ht2 heq
        have hp1 := (Finset.mem_filter.mp ht1).2
        have hp2 := (Finset.mem_filter.mp ht2).2
        have h1 := Prod.mk.inj heq
        have h2 := Prod.mk.inj h1.2
        have h3 := Prod.mk.inj h2.2
        have h4 := Prod.mk.inj h3.2
        have h5 := Prod.mk.inj h4.2
        have h6 := Prod.mk.inj h5.2
        have h7 := Prod.mk.inj h6.2
        have hA_eq : A₁ = A₂ := by
          rw [hrecon A₁ r.1.1 r.1.2 (W_A_of p.2.1) hp1.1,
            hrecon A₂ r.1.1 r.1.2 (W_A_of p.2.1) hp2.1]
          dsimp only [Φ, WA'] at h1 h2 h3
          rw [h1.1, h2.1, h3.1]
        have hB_eq : B₁ = B₂ := neg_injective (by
          rw [hrecon (-B₁) r.2.1.1 r.2.1.2 (W_B_of p.2.2) hp1.2.1,
            hrecon (-B₂) r.2.1.1 r.2.1.2 (W_B_of p.2.2) hp2.2.1]
          dsimp only [Φ, WB'] at h4 h5 h6
          rw [h4.1, h5.1, h6.1])
        have hC_cov1 : (C₁ \ ∅) \ r.2.2 ⊆ W_C_of p.1 := by simpa using hp1.2.2
        have hC_cov2 : (C₂ \ ∅) \ r.2.2 ⊆ W_C_of p.1 := by simpa using hp2.2.2
        have hC_eq : C₁ = C₂ := by
          rw [hrecon C₁ ∅ r.2.2 (W_C_of p.1) hC_cov1,
            hrecon C₂ ∅ r.2.2 (W_C_of p.1) hC_cov2]
          dsimp only [Φ, WC'] at h7
          simp only [Finset.inter_empty, Finset.sdiff_empty, Finset.empty_union, h7.1, h7.2]
        exact Prod.ext hA_eq (Prod.ext hB_eq hC_eq)
      have hmaps : Set.MapsTo Φ (SubFiber : Set _) (Box : Set _) := by
        intro ⟨A, B, C⟩ _
        simp only [Φ, Box, Finset.mem_coe, Finset.mem_product, Finset.mem_powerset]
        exact ⟨Finset.inter_subset_right, Finset.inter_subset_right, Finset.inter_subset_right,
          Finset.inter_subset_right, Finset.inter_subset_right, Finset.inter_subset_right,
          Finset.inter_subset_right, Finset.inter_subset_right⟩
      have hnat_sub : #SubFiber ≤ #Box := Finset.card_le_card_of_injOn Φ hmaps hinj
      have hBox_card : #Box = 2 ^ (#r.1.1 + #r.1.2 + #WA' + #r.2.1.1 + #r.2.1.2 + #WB' +
          #r.2.2 + #WC') := by
        simp only [Box, Finset.card_product, Finset.card_powerset]; ring
      obtain ⟨hr_rem, hWsum⟩ := Finset.mem_filter.mp hr
      simp only [RemSet, SmallSet, Finset.mem_product, Finset.mem_filter] at hr_rem
      have hexp_le : ((#r.1.1 + #r.1.2 + #WA' + #r.2.1.1 + #r.2.1.2 + #WB' +
          #r.2.2 + #WC' : ℕ) : ℝ) ≤ (25 / 16 + 1 / 128 : ℝ) * (N : ℝ) := by
        push_cast
        have h1 := hr_rem.1.1.2; have h2 := hr_rem.1.2.2; have h3 := hr_rem.2.1.1.2
        have h4 := hr_rem.2.1.2.2; have h5 := hr_rem.2.2.2; linarith
      calc (#SubFiber : ℝ) ≤ (#Box : ℝ) := by exact_mod_cast hnat_sub
        _ = (2 : ℝ) ^ (#r.1.1 + #r.1.2 + #WA' + #r.2.1.1 + #r.2.1.2 + #WB' +
              #r.2.2 + #WC') := by rw [hBox_card]; norm_num
        _ = (2 : ℝ) ^ ((#r.1.1 + #r.1.2 + #WA' + #r.2.1.1 + #r.2.1.2 + #WB' +
              #r.2.2 + #WC' : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
        _ ≤ (2 : ℝ) ^ ((25 / 16 + 1 / 128 : ℝ) * (N : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
        _ = ((2 : ℝ) ^ (25 / 16 + 1 / 128 : ℝ)) ^ (N : ℝ) := by rw [Real.rpow_mul (by norm_num)]
        _ = ((2 : ℝ) ^ (25 / 16 + 1 / 128 : ℝ)) ^ N := Real.rpow_natCast _ N
    have hGood_le : (#GoodRem : ℝ) ≤ ((2 : ℝ) ^ (1 / 128 : ℝ)) ^ N :=
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans hRem_le
    have hnat_fib : #Fiber ≤ ∑ r ∈ GoodRem, #(Fiber.filter fun t ↦
        (t.1 \ r.1.1) \ r.1.2 ⊆ W_A_of p.2.1 ∧
        ((-t.2.1) \ r.2.1.1) \ r.2.1.2 ⊆ W_B_of p.2.2 ∧
        t.2.2 \ r.2.2 ⊆ W_C_of p.1) :=
      (Finset.card_le_card hFiber_sub).trans Finset.card_biUnion_le
    calc (#Fiber : ℝ)
        ≤ ∑ r ∈ GoodRem, (#(Fiber.filter fun t ↦
            (t.1 \ r.1.1) \ r.1.2 ⊆ W_A_of p.2.1 ∧
            ((-t.2.1) \ r.2.1.1) \ r.2.1.2 ⊆ W_B_of p.2.2 ∧
            t.2.2 \ r.2.2 ⊆ W_C_of p.1) : ℝ) := by exact_mod_cast hnat_fib
      _ ≤ ∑ _r ∈ GoodRem, ((2 : ℝ) ^ (25 / 16 + 1 / 128 : ℝ)) ^ N :=
          Finset.sum_le_sum hrem_fiber
      _ = (#GoodRem : ℝ) * ((2 : ℝ) ^ (25 / 16 + 1 / 128 : ℝ)) ^ N := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 : ℝ) ^ (1 / 128 : ℝ)) ^ N * ((2 : ℝ) ^ (25 / 16 + 1 / 128 : ℝ)) ^ N :=
          mul_le_mul_of_nonneg_right hGood_le (by positivity)
      _ = ((2 : ℝ) ^ (1 / 128 : ℝ) * (2 : ℝ) ^ (25 / 16 + 1 / 128 : ℝ)) ^ N :=
          (mul_pow _ _ N).symm
      _ = ((2 : ℝ) ^ (101 / 64 : ℝ)) ^ N := by
          congr 1; rw [← Real.rpow_add (by norm_num)]; norm_num
  have hParam_le : (#ParamSet : ℝ) ≤
      ((D_C : ℝ) + 1) * ((K_C : ℝ) + 1) * ((D_A : ℝ) + 1) * ((K_A : ℝ) + 1) *
        ((D_B : ℝ) + 1) * ((K_B : ℝ) + 1) *
        ((N : ℝ) + 1) ^ (D_C + K_C + D_A + K_A + D_B + K_B + 6) := by
    have hCharN : Fintype.card (AddChar G ℂ) + 1 ≤ N + 1 :=
      Nat.add_le_add_right (AddChar.card_addChar_le G ℂ) 1
    have hΓC : #ΓCSet ≤ (D_C + 1) * (N + 1) ^ D_C :=
      (card_finset_card_le_bound_refined (α := AddChar G ℂ) D_C).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hCharN D_C))
    have hΓA : #ΓASet ≤ (D_A + 1) * (N + 1) ^ D_A :=
      (card_finset_card_le_bound_refined (α := AddChar G ℂ) D_A).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hCharN D_A))
    have hΓB : #ΓBSet ≤ (D_B + 1) * (N + 1) ^ D_B :=
      (card_finset_card_le_bound_refined (α := AddChar G ℂ) D_B).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hCharN D_B))
    have hSC : #SCSet ≤ (K_C + 1) * (N + 1) ^ K_C :=
      card_finset_card_le_bound_refined (α := G) K_C
    have hSA : #SASet ≤ (K_A + 1) * (N + 1) ^ K_A :=
      card_finset_card_le_bound_refined (α := G) K_A
    have hSB : #SBSet ≤ (K_B + 1) * (N + 1) ^ K_B :=
      card_finset_card_le_bound_refined (α := G) K_B
    have hM : #MSet ≤ (N + 1) ^ 2 := by
      simp only [MSet, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]; nlinarith
    have hnatP : #ParamSet ≤
        (((D_C + 1) * (N + 1) ^ D_C) * (((K_C + 1) * (N + 1) ^ K_C) * (N + 1) ^ 2)) *
        ((((D_A + 1) * (N + 1) ^ D_A) * (((K_A + 1) * (N + 1) ^ K_A) * (N + 1) ^ 2)) *
         (((D_B + 1) * (N + 1) ^ D_B) * (((K_B + 1) * (N + 1) ^ K_B) * (N + 1) ^ 2))) := by
      simp only [ParamSet, Finset.card_product]
      exact Nat.mul_le_mul
        (Nat.mul_le_mul hΓC (Nat.mul_le_mul hSC hM))
        (Nat.mul_le_mul
          (Nat.mul_le_mul hΓA (Nat.mul_le_mul hSA hM))
          (Nat.mul_le_mul hΓB (Nat.mul_le_mul hSB hM)))
    have hrealP : (#ParamSet : ℝ) ≤
        (((D_C : ℝ) + 1) * ((N : ℝ) + 1) ^ D_C) *
        ((((K_C : ℝ) + 1) * ((N : ℝ) + 1) ^ K_C) * ((N : ℝ) + 1) ^ 2) *
        ((((D_A : ℝ) + 1) * ((N : ℝ) + 1) ^ D_A) *
         ((((K_A : ℝ) + 1) * ((N : ℝ) + 1) ^ K_A) * ((N : ℝ) + 1) ^ 2) *
         (((D_B : ℝ) + 1) * ((N : ℝ) + 1) ^ D_B) *
         ((((K_B : ℝ) + 1) * ((N : ℝ) + 1) ^ K_B) * ((N : ℝ) + 1) ^ 2)) := by
      have hcast : (#ParamSet : ℝ) ≤
          ((((D_C + 1) * (N + 1) ^ D_C) * (((K_C + 1) * (N + 1) ^ K_C) * (N + 1) ^ 2)) *
           ((((D_A + 1) * (N + 1) ^ D_A) * (((K_A + 1) * (N + 1) ^ K_A) * (N + 1) ^ 2)) *
            (((D_B + 1) * (N + 1) ^ D_B) * (((K_B + 1) * (N + 1) ^ K_B) * (N + 1) ^ 2))) : ℕ) :=
        Nat.cast_le.mpr hnatP
      push_cast at hcast; linarith
    refine hrealP.trans_eq ?_
    generalize D_C = dC, K_C = kC, D_A = dA, K_A = kA, D_B = dB, K_B = kB
    have hring : (((dC : ℝ) + 1) * ((N : ℝ) + 1) ^ dC) *
          ((((kC : ℝ) + 1) * ((N : ℝ) + 1) ^ kC) * ((N : ℝ) + 1) ^ 2) *
          ((((dA : ℝ) + 1) * ((N : ℝ) + 1) ^ dA) *
           ((((kA : ℝ) + 1) * ((N : ℝ) + 1) ^ kA) * ((N : ℝ) + 1) ^ 2) *
           (((dB : ℝ) + 1) * ((N : ℝ) + 1) ^ dB) *
           ((((kB : ℝ) + 1) * ((N : ℝ) + 1) ^ kB) * ((N : ℝ) + 1) ^ 2)) =
        ((dC : ℝ) + 1) * ((kC : ℝ) + 1) * ((dA : ℝ) + 1) * ((kA : ℝ) + 1) *
          ((dB : ℝ) + 1) * ((kB : ℝ) + 1) *
          (((N : ℝ) + 1) ^ dC * ((N : ℝ) + 1) ^ kC * ((N : ℝ) + 1) ^ 2 *
           ((N : ℝ) + 1) ^ dA * ((N : ℝ) + 1) ^ kA * ((N : ℝ) + 1) ^ 2 *
           ((N : ℝ) + 1) ^ dB * ((N : ℝ) + 1) ^ kB * ((N : ℝ) + 1) ^ 2) := by ring
    rw [hring]; congr 1; simp only [← pow_add]; congr 1; omega
  have hnat_all : #ℱ ≤ ∑ p ∈ ParamSet, #(ℱ.filter (GoodTriple p)) :=
    (Finset.card_le_card hℱ_sub).trans Finset.card_biUnion_le
  calc (#ℱ : ℝ) ≤ ∑ p ∈ ParamSet, (#(ℱ.filter (GoodTriple p)) : ℝ) := by exact_mod_cast hnat_all
    _ ≤ ∑ _p ∈ ParamSet, ((2 : ℝ) ^ (101 / 64 : ℝ)) ^ N := Finset.sum_le_sum hfiber_le
    _ = (#ParamSet : ℝ) * ((2 : ℝ) ^ (101 / 64 : ℝ)) ^ N := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((D_C : ℝ) + 1) * ((K_C : ℝ) + 1) * ((D_A : ℝ) + 1) * ((K_A : ℝ) + 1) *
          ((D_B : ℝ) + 1) * ((K_B : ℝ) + 1) *
          ((N : ℝ) + 1) ^ (D_C + K_C + D_A + K_A + D_B + K_B + 6) *
          ((2 : ℝ) ^ (101 / 64 : ℝ)) ^ N := mul_le_mul_of_nonneg_right hParam_le (by positivity)

end DenseRegime

/-! ### Refined Second-Order Asymptotic Formulas and Index-2 Sharpness -/

section RefinedAsymptotics

private lemma two_rpow_101_div_64_le : (2 : ℝ) ^ (101 / 64 : ℝ) ≤ 299 / 100 := by
  have h1 : (2 : ℝ) ^ (101 : ℕ) ≤ (299 / 100 : ℝ) ^ (64 : ℕ) := by norm_num
  have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 64)
  rw [← Real.rpow_natCast 2 101, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast (299 / 100 : ℝ) 64, ← Real.rpow_mul (by norm_num)] at h2
  norm_num at h2; exact h2

private lemma card_sumAvoidingTriple_min_eq_one_le (G : Type*) [AddCommGroup G] [Fintype G]
    [DecidableEq G] :
    (#{t ∈ (Finset.univ : Finset (Finset G × Finset G × Finset G)) |
        t.1.Nonempty ∧ t.2.1.Nonempty ∧ t.2.2.Nonempty ∧
          min #t.1 (min #t.2.1 #t.2.2) = 1 ∧
          IsSumAvoidingTriple t.1 t.2.1 t.2.2} : ℝ) ≤
      3 * (Fintype.card G : ℝ) * (3 : ℝ) ^ Fintype.card G + 3 * (Fintype.card G : ℝ) := by
  set N := Fintype.card G
  let SingT := (Finset.univ : Finset (Finset G × Finset G × Finset G)).filter
    fun t ↦ t.1.Nonempty ∧ t.2.1.Nonempty ∧ t.2.2.Nonempty ∧
      min #t.1 (min #t.2.1 #t.2.2) = 1 ∧ IsSumAvoidingTriple t.1 t.2.1 t.2.2
  let S₁ := (Finset.univ : Finset (Finset G × Finset G × Finset G)).filter
    fun t ↦ #t.1 = 1 ∧ t.2.1.Nonempty ∧ t.2.2.Nonempty ∧ IsSumAvoidingTriple t.1 t.2.1 t.2.2
  let S₂ := (Finset.univ : Finset (Finset G × Finset G × Finset G)).filter
    fun t ↦ t.1.Nonempty ∧ #t.2.1 = 1 ∧ t.2.2.Nonempty ∧ IsSumAvoidingTriple t.1 t.2.1 t.2.2
  let S₃ := (Finset.univ : Finset (Finset G × Finset G × Finset G)).filter
    fun t ↦ t.1.Nonempty ∧ t.2.1.Nonempty ∧ #t.2.2 = 1 ∧ IsSumAvoidingTriple t.1 t.2.1 t.2.2
  have hsub : SingT ⊆ S₁ ∪ S₂ ∪ S₃ := by
    intro ⟨A, B, C⟩ ht
    obtain ⟨_, hA, hB, hC, hmin, htr⟩ := Finset.mem_filter.mp ht
    simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [Nat.min_def] at hmin
    split_ifs at hmin
    · exact Or.inl (Or.inl ⟨hmin, hB, hC, htr⟩)
    · exact Or.inl (Or.inr ⟨hA, hmin, hC, htr⟩)
    · exact Or.inl (Or.inl ⟨hmin, hB, hC, htr⟩)
    · exact Or.inr ⟨hA, hB, hmin, htr⟩
  have hS₁ : #S₁ = N * (3 ^ N + 1 - 2 * 2 ^ N) := card_sumAvoidingTriple_card_left_eq_one G
  have hS₂ : #S₂ = #S₁ := by
    refine Finset.card_nbij' (fun t ↦ (t.2.1, t.1, t.2.2)) (fun t ↦ (t.2.1, t.1, t.2.2))
      (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) <;>
    · simp only [S₂, S₁, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨ht.2.1, ht.1, ht.2.2.1, isSumAvoidingTriple_comm.mp ht.2.2.2⟩
  have hS₃ : #S₃ = #S₁ := by
    refine Finset.card_nbij' (fun t ↦ (t.2.2, -t.2.1, t.1)) (fun t ↦ (t.2.2, -t.2.1, t.1))
      (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun _ _ ↦ by ext <;> simp) (fun _ _ ↦ by ext <;> simp) <;>
    · simp only [S₃, S₁, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨ht.2.2.1, ht.2.1.neg, ht.1, isSumAvoidingTriple_neg_swap_left.mp ht.2.2.2⟩
  have hS₁_le : #S₁ ≤ N * (3 ^ N + 1) := by rw [hS₁]; exact Nat.mul_le_mul_left N (Nat.sub_le _ _)
  have hnat_le : #SingT ≤ 3 * (N * (3 ^ N + 1)) := by
    calc #SingT ≤ #(S₁ ∪ S₂ ∪ S₃) := Finset.card_le_card hsub
      _ ≤ #(S₁ ∪ S₂) + #S₃ := Finset.card_union_le _ _
      _ ≤ #S₁ + #S₂ + #S₃ := by gcongr; exact Finset.card_union_le _ _
      _ = 3 * #S₁ := by rw [hS₂, hS₃]; ring
      _ ≤ 3 * (N * (3 ^ N + 1)) := Nat.mul_le_mul_left 3 hS₁_le
  have hreal : (#SingT : ℝ) ≤ ((3 * (N * (3 ^ N + 1)) : ℕ) : ℝ) := by exact_mod_cast hnat_le
  push_cast at hreal; linarith

private def refinedThreshold : ℕ := 100000

private theorem refinedThreshold_eq : refinedThreshold = 100000 := rfl

/-- **Refined second-order asymptotic in general finite abelian groups** (Section 6, Theorem 13):
there exist absolute constants `c_star ∈ (0, 3)` and `C_star > 0` such that for every finite
additive abelian group `G` of order `N = Fintype.card G`,
`|(sumAvoidingTripleCount G : ℝ) - (3 * 4 ^ N + 3 * N * 3 ^ N)| ≤ C_star * (3 - c_star) ^ N`. -/
theorem exists_const_sumAvoidingTripleCount_refined_sub_le :
    ∃ c_star > 0, c_star < 3 ∧ ∃ C_star > 0,
      ∀ (G : Type*) [AddCommGroup G] [Fintype G],
        |(sumAvoidingTripleCount G : ℝ) -
          (3 * (4 : ℝ) ^ Fintype.card G +
            3 * (Fintype.card G : ℝ) * (3 : ℝ) ^ Fintype.card G)| ≤
          C_star * (3 - c_star) ^ Fintype.card G := by
  obtain ⟨C_dense, D_dense, hC_dense_pos, hdense⟩ := card_dense_sumAvoidingTriple_refined_le
  set base_dense : ℝ := (2 : ℝ) ^ (101 / 64 : ℝ)
  set c_star : ℝ := 5 / 1000
  set B_star : ℝ := 3 - c_star
  have hc_pos : 0 < c_star := by dsimp [c_star]; norm_num
  have hc_lt3 : c_star < 3 := by dsimp [c_star]; norm_num
  have hB_eq : B_star = 2995 / 1000 := by dsimp [B_star, c_star]; norm_num
  have hB_pos : 0 < B_star := by rw [hB_eq]; norm_num
  have hB_gt1 : 1 < B_star := by rw [hB_eq]; norm_num
  set ρ_dense : ℝ := (299 / 100 : ℝ) / B_star
  have hρd0 : 0 < ρ_dense := by dsimp [ρ_dense, B_star, c_star]; norm_num
  have hρd1 : ρ_dense < 1 := by dsimp [ρ_dense, B_star, c_star]; norm_num
  obtain ⟨M_dense, hMd_pos, hMd_bd⟩ := nat_pow_mul_rpow_le_const_refined hρd0 hρd1 D_dense
  set ρ_two : ℝ := 2 / B_star
  have hρ2_0 : 0 < ρ_two := by dsimp [ρ_two, B_star, c_star]; norm_num
  have hρ2_1 : ρ_two < 1 := by dsimp [ρ_two, B_star, c_star]; norm_num
  obtain ⟨M_lin2, hMl2_pos, hMl2_bd⟩ := nat_pow_mul_rpow_le_const_refined hρ2_0 hρ2_1 1
  obtain ⟨M_sq2, hMs2_pos, hMs2_bd⟩ := nat_pow_mul_rpow_le_const_refined hρ2_0 hρ2_1 2
  set ρ_one : ℝ := 1 / B_star
  have hρ1_0 : 0 < ρ_one := by dsimp [ρ_one, B_star, c_star]; norm_num
  have hρ1_1 : ρ_one < 1 := by dsimp [ρ_one, B_star, c_star]; norm_num
  obtain ⟨M_lin1, hMl1_pos, hMl1_bd⟩ := nat_pow_mul_rpow_le_const_refined hρ1_0 hρ1_1 1
  set C_small_box : ℝ := (8 : ℝ) ^ refinedThreshold + 3 * (4 : ℝ) ^ refinedThreshold +
    3 * (refinedThreshold : ℝ) * (3 : ℝ) ^ refinedThreshold
  set C_upper : ℝ := 3 * M_lin1 + 3 + C_dense * (2 : ℝ) ^ D_dense * M_dense
  set C_lower : ℝ := 6 * M_lin2 + 3 * M_sq2 + 3
  set C_star : ℝ := max C_small_box (max C_upper C_lower)
  refine ⟨c_star, hc_pos, hc_lt3, C_star, by positivity, fun G _ _ ↦ ?_⟩
  classical
  set N := Fintype.card G
  have h1_le_B : 1 ≤ B_star ^ N := one_le_pow₀ hB_gt1.le
  by_cases hN100k : N < refinedThreshold
  · have hcnt_le : (sumAvoidingTripleCount G : ℝ) ≤ (8 : ℝ) ^ refinedThreshold := by
      rw [sumAvoidingTripleCount_def]
      have h1 : #{t ∈ (Finset.univ : Finset (Finset G × Finset G × Finset G)) |
          IsSumAvoidingTriple t.1 t.2.1 t.2.2} ≤ 8 ^ N :=
        (Finset.card_filter_le _ _).trans_eq (by
          simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_finset, N]
          rw [← mul_pow, ← mul_pow]; norm_num)
      have h2 : (sumAvoidingTripleCount G : ℝ) ≤ (8 : ℝ) ^ N := by
        rw [sumAvoidingTripleCount_def]; exact_mod_cast h1
      exact h2.trans (pow_le_pow_right₀ (by norm_num) hN100k.le)
    have hmain_le : 3 * (4 : ℝ) ^ N + 3 * (N : ℝ) * (3 : ℝ) ^ N ≤
        3 * (4 : ℝ) ^ refinedThreshold +
          3 * (refinedThreshold : ℝ) * (3 : ℝ) ^ refinedThreshold := by
      have h4 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hN100k.le
      have h3 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hN100k.le
      have hN_r : (N : ℝ) ≤ (refinedThreshold : ℝ) := by exact_mod_cast hN100k.le
      have hN3 := mul_le_mul hN_r h3 (by positivity) (by positivity)
      linarith
    have habs : |(sumAvoidingTripleCount G : ℝ) -
        (3 * (4 : ℝ) ^ N + 3 * (N : ℝ) * (3 : ℝ) ^ N)| ≤ C_small_box := by
      have hcnt0 : (0 : ℝ) ≤ (sumAvoidingTripleCount G : ℝ) := Nat.cast_nonneg _
      have hmain0 : 0 ≤ 3 * (4 : ℝ) ^ N + 3 * (N : ℝ) * (3 : ℝ) ^ N := by positivity
      have h8pos : (0 : ℝ) ≤ (8 : ℝ) ^ refinedThreshold := by positivity
      have h4pos : (0 : ℝ) ≤ 3 * (4 : ℝ) ^ refinedThreshold +
          3 * (refinedThreshold : ℝ) * (3 : ℝ) ^ refinedThreshold := by positivity
      rw [abs_le]; dsimp [C_small_box]; constructor <;> linarith
    have hC_ge : C_small_box ≤ C_star := le_max_left _ _
    have hmul : C_small_box * 1 ≤ C_star * B_star ^ N :=
      mul_le_mul hC_ge h1_le_B zero_le_one (by positivity)
    linarith
  rw [refinedThreshold_eq] at hN100k
  push Not at hN100k
  -- Lower bound from empty and singleton triples
  have hlb_nat := sumAvoidingTripleCount_ge_empty_add_singleton G
  have hlb_err : (6 * (N : ℝ) + 3 * (N : ℝ) ^ 2 + 3) * (2 : ℝ) ^ N ≤ C_lower * B_star ^ N := by
    have h2_split : (2 : ℝ) ^ N = ρ_two ^ N * B_star ^ N := by
      dsimp [ρ_two]; rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero N hB_pos.ne')]
    have h2_le_B : (2 : ℝ) ^ N ≤ B_star ^ N :=
      pow_le_pow_left₀ (by norm_num) (by rw [hB_eq]; norm_num) N
    have hlin : (N : ℝ) * (2 : ℝ) ^ N ≤ M_lin2 * B_star ^ N := by
      rw [h2_split, ← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      simpa using hMl2_bd N
    have hsq : (N : ℝ) ^ 2 * (2 : ℝ) ^ N ≤ M_sq2 * B_star ^ N := by
      rw [h2_split, ← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      simpa using hMs2_bd N
    dsimp [C_lower]; nlinarith [show (0 : ℝ) ≤ B_star ^ N by positivity]
  have hlb : 3 * (4 : ℝ) ^ N + 3 * (N : ℝ) * (3 : ℝ) ^ N - C_lower * B_star ^ N ≤
      (sumAvoidingTripleCount G : ℝ) := by
    by_cases hsub0 : 3 * 4 ^ N + 3 * N * 3 ^ N ≤ (6 * N + 3 * N ^ 2 + 3) * 2 ^ N
    · have hsub_r : 3 * (4 : ℝ) ^ N + 3 * (N : ℝ) * (3 : ℝ) ^ N ≤
          (6 * (N : ℝ) + 3 * (N : ℝ) ^ 2 + 3) * (2 : ℝ) ^ N := by exact_mod_cast hsub0
      have hcnt0 : (0 : ℝ) ≤ (sumAvoidingTripleCount G : ℝ) := Nat.cast_nonneg _
      linarith
    · push Not at hsub0
      have hcast : ((3 * 4 ^ N + 3 * N * 3 ^ N - (6 * N + 3 * N ^ 2 + 3) * 2 ^ N + 1 : ℕ) : ℝ) ≤
          (sumAvoidingTripleCount G : ℝ) := by exact_mod_cast hlb_nat
      rw [Nat.cast_add, Nat.cast_sub hsub0.le] at hcast
      push_cast at hcast; linarith
  -- Upper bound via four-part partition
  let AllT := (Finset.univ : Finset (Finset G × Finset G × Finset G)).filter
    fun t ↦ IsSumAvoidingTriple t.1 t.2.1 t.2.2
  let EmptyT := AllT.filter fun t ↦ t.1 = ∅ ∨ t.2.1 = ∅ ∨ t.2.2 = ∅
  let SingT := AllT.filter fun t ↦
    t.1.Nonempty ∧ t.2.1.Nonempty ∧ t.2.2.Nonempty ∧ min #t.1 (min #t.2.1 #t.2.2) = 1
  let SmallT := AllT.filter fun t ↦
    2 ≤ min #t.1 (min #t.2.1 #t.2.2) ∧
      (min #t.1 (min #t.2.1 #t.2.2) : ℝ) ≤ (1 / 10000 : ℝ) * (N : ℝ)
  let DenseT := AllT.filter fun t ↦
    (1 / 10000 : ℝ) * (N : ℝ) < min #t.1 (min #t.2.1 #t.2.2)
  have hAll_sub : AllT ⊆ EmptyT ∪ SingT ∪ SmallT ∪ DenseT := by
    intro ⟨A, B, C⟩ ht
    simp only [AllT, EmptyT, SingT, SmallT, DenseT, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and] at ht ⊢
    by_cases hemp : A = ∅ ∨ B = ∅ ∨ C = ∅
    · exact Or.inl (Or.inl (Or.inl ⟨ht, hemp⟩))
    · push Not at hemp
      have hmin1 : 1 ≤ min #A (min #B #C) := by
        have := hemp.1.card_pos; have := hemp.2.1.card_pos; have := hemp.2.2.card_pos; omega
      by_cases h1 : min #A (min #B #C) = 1
      · exact Or.inl (Or.inl (Or.inr ⟨ht, hemp.1, hemp.2.1, hemp.2.2, h1⟩))
      · by_cases hsm : (min #A (min #B #C) : ℝ) ≤ (1 / 10000 : ℝ) * (N : ℝ)
        · exact Or.inl (Or.inr ⟨ht, by omega, hsm⟩)
        · have hsm' : ¬((min #A (min #B #C) : ℕ) : ℝ) ≤ (1 / 10000 : ℝ) * (N : ℝ) := by
            push_cast; exact hsm
          exact Or.inr ⟨ht, lt_of_not_ge hsm'⟩
  have hEmpty_card : (#EmptyT : ℝ) ≤ 3 * (4 : ℝ) ^ N := by
    have heq : EmptyT = (Finset.univ : Finset (Finset G × Finset G × Finset G)).filter
        fun t ↦ (t.1 = ∅ ∨ t.2.1 = ∅ ∨ t.2.2 = ∅) ∧ IsSumAvoidingTriple t.1 t.2.1 t.2.2 := by
      ext t; simp only [EmptyT, AllT, Finset.mem_filter]; tauto
    rw [heq, card_sumAvoidingTriple_has_empty]
    have h1 : 3 * 4 ^ N - 3 * 2 ^ N + 1 ≤ 3 * 4 ^ N := by
      have : 1 ≤ 3 * 2 ^ N := Nat.mul_pos (by norm_num) Nat.one_le_two_pow
      have : 3 * 2 ^ N ≤ 3 * 4 ^ N := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by omega) N)
      omega
    exact_mod_cast h1
  have hSing_card : (#SingT : ℝ) ≤ 3 * (N : ℝ) * (3 : ℝ) ^ N + 3 * M_lin1 * B_star ^ N := by
    have heq : SingT = (Finset.univ : Finset (Finset G × Finset G × Finset G)).filter
        fun t ↦ t.1.Nonempty ∧ t.2.1.Nonempty ∧ t.2.2.Nonempty ∧
          min #t.1 (min #t.2.1 #t.2.2) = 1 ∧ IsSumAvoidingTriple t.1 t.2.1 t.2.2 := by
      ext t; simp only [SingT, AllT, Finset.mem_filter]; tauto
    have h1_split : (1 : ℝ) = ρ_one ^ N * B_star ^ N := by
      dsimp [ρ_one]; rw [div_pow, one_pow, one_div_mul_cancel (pow_ne_zero N hB_pos.ne')]
    have hN_B : (N : ℝ) ≤ M_lin1 * B_star ^ N := by
      calc (N : ℝ) = ((N : ℝ) ^ 1 * ρ_one ^ N) * B_star ^ N := by
            rw [mul_assoc, ← h1_split]; ring
        _ ≤ M_lin1 * B_star ^ N := mul_le_mul_of_nonneg_right (hMl1_bd N) (by positivity)
    rw [heq]; linarith [card_sumAvoidingTriple_min_eq_one_le G]
  have hSmall_card : (#SmallT : ℝ) ≤ 3 * B_star ^ N := by
    have heq : SmallT = (Finset.univ : Finset (Finset G × Finset G × Finset G)).filter
        fun t ↦ 2 ≤ min #t.1 (min #t.2.1 #t.2.2) ∧
          (min #t.1 (min #t.2.1 #t.2.2) : ℝ) ≤ (1 / 10000 : ℝ) * (N : ℝ) ∧
          IsSumAvoidingTriple t.1 t.2.1 t.2.2 := by
      ext t; simp only [SmallT, AllT, Finset.mem_filter]; tauto
    rw [heq]
    have hpow : (297 / 100 : ℝ) ^ N ≤ B_star ^ N :=
      pow_le_pow_left₀ (by norm_num) (by rw [hB_eq]; norm_num) N
    nlinarith [card_sumAvoidingTriple_two_le_min_le_eps_le G]
  have hDense_card : (#DenseT : ℝ) ≤ C_dense * (2 : ℝ) ^ D_dense * M_dense * B_star ^ N := by
    have heq : DenseT = (Finset.univ : Finset (Finset G × Finset G × Finset G)).filter
        fun t ↦ (1 / 10000 : ℝ) * (N : ℝ) < min #t.1 (min #t.2.1 #t.2.2) ∧
          IsSumAvoidingTriple t.1 t.2.1 t.2.2 := by
      ext t; simp only [DenseT, AllT, Finset.mem_filter]; tauto
    rw [heq]
    have hN1_le : ((N : ℝ) + 1) ≤ 2 * (N : ℝ) := by
      have : (100000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN100k
      linarith
    have hpow_N1 : ((N : ℝ) + 1) ^ D_dense ≤ (2 : ℝ) ^ D_dense * (N : ℝ) ^ D_dense := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hN1_le D_dense
    have hbase_le : base_dense ^ N ≤ (299 / 100 : ℝ) ^ N :=
      pow_le_pow_left₀ (by positivity) two_rpow_101_div_64_le N
    have h299_split : (299 / 100 : ℝ) ^ N = ρ_dense ^ N * B_star ^ N := by
      calc (299 / 100 : ℝ) ^ N = (ρ_dense * B_star) ^ N := by
            dsimp [ρ_dense]; rw [div_mul_cancel₀ _ hB_pos.ne']
        _ = ρ_dense ^ N * B_star ^ N := mul_pow _ _ N
    calc (#((Finset.univ : Finset (Finset G × Finset G × Finset G)).filter
            fun t ↦ (1 / 10000 : ℝ) * (N : ℝ) < min #t.1 (min #t.2.1 #t.2.2) ∧
              IsSumAvoidingTriple t.1 t.2.1 t.2.2) : ℝ)
        ≤ C_dense * ((N : ℝ) + 1) ^ D_dense * base_dense ^ N := hdense G hN100k
      _ ≤ C_dense * ((2 : ℝ) ^ D_dense * (N : ℝ) ^ D_dense) * (299 / 100 : ℝ) ^ N :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow_N1 hC_dense_pos.le) hbase_le
            (by positivity) (by positivity)
      _ = C_dense * (2 : ℝ) ^ D_dense * ((N : ℝ) ^ D_dense * ρ_dense ^ N) * B_star ^ N := by
          rw [h299_split]; ring
      _ ≤ C_dense * (2 : ℝ) ^ D_dense * M_dense * B_star ^ N :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hMd_bd N) (by positivity)) (by positivity)
  have hnat_all : #AllT ≤ #EmptyT + #SingT + #SmallT + #DenseT :=
    (Finset.card_le_card hAll_sub).trans
      ((Finset.card_union_le _ _).trans (by
        gcongr
        exact (Finset.card_union_le _ _).trans (by gcongr; exact Finset.card_union_le _ _)))
  have hreal_all : (#AllT : ℝ) ≤ (#EmptyT : ℝ) + (#SingT : ℝ) + (#SmallT : ℝ) + (#DenseT : ℝ) := by
    exact_mod_cast hnat_all
  have hub : (sumAvoidingTripleCount G : ℝ) ≤
      3 * (4 : ℝ) ^ N + 3 * (N : ℝ) * (3 : ℝ) ^ N + C_upper * B_star ^ N := by
    rw [sumAvoidingTripleCount_def]; dsimp [AllT] at hreal_all; dsimp [C_upper]; linarith
  have hCu_le : C_upper ≤ C_star := (le_max_left _ _).trans (le_max_right _ _)
  have hCl_le : C_lower ≤ C_star := (le_max_right _ _).trans (le_max_right _ _)
  rw [abs_le]; constructor <;> nlinarith [show (0 : ℝ) ≤ B_star ^ N by positivity]

/-- **Refined second-order asymptotic in prime-order cyclic groups** (Section 5, Theorem 11 /
`\label{t:A+B=C_new}`): there exist absolute constants `c_star ∈ (0, 3)` and `C_star > 0` such
that for every prime `p`,
`|(sumAvoidingTripleCount (ZMod p) : ℝ) - (3 * 4 ^ p + 3 * p * 3 ^ p)| ≤`
`C_star * (3 - c_star) ^ p`. -/
theorem exists_const_sumAvoidingTripleCount_zmod_prime_refined_sub_le :
    ∃ c_star > 0, c_star < 3 ∧ ∃ C_star > 0,
      ∀ (p : ℕ) [Fact (Nat.Prime p)],
        |(sumAvoidingTripleCount (ZMod p) : ℝ) -
          (3 * (4 : ℝ) ^ p + 3 * (p : ℝ) * (3 : ℝ) ^ p)| ≤
          C_star * (3 - c_star) ^ p := by
  obtain ⟨c_star, hc_pos, hc_lt3, C_star, hC_pos, hgen⟩ :=
    exists_const_sumAvoidingTripleCount_refined_sub_le
  refine ⟨c_star, hc_pos, hc_lt3, C_star, hC_pos, fun p _ ↦ ?_⟩
  simpa [ZMod.card p] using hgen (ZMod p)

/-- **Index-2 dense sharpness lower bound** (Section 6, Remark 3): if a finite additive abelian
group `G` of order `N = Fintype.card G` has a subgroup `H` of index `2`, then taking
`A, B ⊆ H` and `C ⊆ G \ H` yields at least `(2 * Real.sqrt 2) ^ N` sum-avoiding triples. -/
theorem card_sumAvoidingTriple_index_two_ge {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) (hidx : H.index = 2) :
    (2 * Real.sqrt 2) ^ Fintype.card G ≤ (sumAvoidingTripleCount G : ℝ) := by
  classical
  have hmul : H.index * Nat.card H = Nat.card G := AddSubgroup.index_mul_card H
  rw [hidx, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hmul
  let Hfin : Finset G := Finset.univ.filter fun x ↦ x ∈ H
  let Hcomp : Finset G := Finset.univ.filter fun x ↦ x ∉ H
  have hHfin_card : #Hfin = Fintype.card H :=
    (Fintype.card_subtype (fun x : G ↦ x ∈ H)).symm
  have hHcomp_card : #Hcomp = Fintype.card H := by
    have hsum : #Hfin + #Hcomp = Fintype.card G := by
      have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun x : G ↦ x ∈ H)
      simpa [Hfin, Hcomp, Finset.card_univ] using h1
    omega
  let Box := Hfin.powerset ×ˢ Hfin.powerset ×ˢ Hcomp.powerset
  have hBox_sub : Box ⊆ (Finset.univ : Finset (Finset G × Finset G × Finset G)).filter
      fun t ↦ IsSumAvoidingTriple t.1 t.2.1 t.2.2 := by
    intro ⟨A, B, C⟩ hABC
    simp only [Box, Hfin, Hcomp, Finset.mem_product, Finset.mem_powerset, Finset.subset_iff,
      Finset.mem_filter, Finset.mem_univ, true_and] at hABC ⊢
    intro a ha b hb c hc hab
    have hmemH : c ∈ H := hab ▸ H.add_mem (hABC.1 ha) (hABC.2.1 hb)
    exact hABC.2.2 hc hmemH
  have hnat : 2 ^ (3 * Fintype.card H) ≤ sumAvoidingTripleCount G := by
    rw [sumAvoidingTripleCount_def]
    calc 2 ^ (3 * Fintype.card H) = #Box := by
          simp only [Box, Finset.card_product, Finset.card_powerset, hHfin_card, hHcomp_card]
          rw [← pow_add, ← pow_add]; congr 1; ring
      _ ≤ #{t ∈ (Finset.univ : Finset (Finset G × Finset G × Finset G)) |
            IsSumAvoidingTriple t.1 t.2.1 t.2.2} := Finset.card_le_card hBox_sub
  have hreal : ((2 : ℝ) ^ (3 * Fintype.card H)) ≤ (sumAvoidingTripleCount G : ℝ) := by
    exact_mod_cast hnat
  have hbase_sq : (2 * Real.sqrt 2) ^ 2 = (8 : ℝ) := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hpow_eq : (2 * Real.sqrt 2) ^ Fintype.card G = (2 : ℝ) ^ (3 * Fintype.card H) := by
    rw [← hmul, pow_mul, hbase_sq, show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← pow_mul]
  rwa [hpow_eq]

end RefinedAsymptotics

end Papers.arxiv_2012_13433
