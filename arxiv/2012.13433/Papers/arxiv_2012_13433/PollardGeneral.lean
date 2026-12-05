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

public import PaperLib.Combinatorics.Additive.Kneser
public import PaperLib.Combinatorics.Additive.PollardDenseConvolution
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Order.Atoms
public import Papers.arxiv_2012_13433.Defs

import Mathlib.GroupTheory.Index
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pollard and Green–Ruzsa Popular Sumset Bounds

Formalization of Pollard's popular-sumset cardinality lower bound in prime cyclic groups
$\mathbb{Z}/p\mathbb{Z}$ (Section 4, Theorem 8 / `\label{t:Pollard}`) and the Green–Ruzsa
generalization to arbitrary finite abelian groups (Section 6, Theorem 12 /
`\label{t:general_Pollard}` and Remark 4 / `\label{r:wa_wb_wc}`):

1. **Pollard popular-sumset lower bound in `ZMod p`** (`card_popularSumset_zmod_sub_one_ge`,
   `card_popularSumset_zmod_ge`): for prime $p$, $A, B \subseteq \mathbb{Z}/p\mathbb{Z}$, and
   $\varepsilon \in (0, 1)$ with $\sqrt{\varepsilon} p < |A|, |B|$,
   $$|A +_\varepsilon B| \ge \min(p, |A| + |B|) - 2p\sqrt{\varepsilon} - 1,$$
   and whenever $1 \le \sqrt{\varepsilon} p$ the ceiling rounding term is absorbed so
   $$|A +_\varepsilon B| \ge \min(p, |A| + |B|) - 2p\sqrt{\varepsilon}.$$
2. **Maximal-cardinality proper subgroups** (`isCoatom_of_maxCard_proper_addSubgroup`,
   `exists_isCoatom_addSubgroup_two_mul_card_le`): every finite abelian group $G$ with $|G| > 1$
   admits a proper subgroup $H < \top$ maximizing $|H|$ among proper subgroups; any such $H$ is
   a coatom (`IsCoatom H`) and satisfies $2|H| \le |G|$.
3. **Green–Ruzsa popular-sumset sum bound** (`sum_card_popularAdd_ge_of_proper_subgroups`):
   extending Proposition 6.1 of Green–Ruzsa, for any finite abelian group $G$ with maximum-size
   proper subgroup $H$, subsets $A, B \subseteq G$, and $1 \le r \le \min(|A|, |B|)$,
   $$r \cdot \min\bigl(|G|, |A| + |B| - |H| - r + 1\bigr) \le \sum_{i=1}^r |A +_i B|.$$
4. **General abelian Pollard bound and disjoint triple sum bound**
   (`card_popularSumset_ge_of_maxCardProperAddSubgroup`,
   `card_add_card_add_card_le_of_disjoint_popularSumset`): deducing
   $$|A +_\varepsilon B| \ge \min(|G|, |A| + |B| - |H|) - 3\sqrt{\varepsilon}|G|$$
   and concluding that any subsets $W_a, W_b, W_c \subseteq G$ with $W_a \ne \emptyset$,
   $|W_b|, |W_c| > \sqrt{\delta}|G|$, and $W_a \cap (W_b +_\delta W_c) = \emptyset$ satisfy
   $$|W_a| + |W_b| + |W_c| \le \left(\frac{3}{2} + 3\sqrt{\delta}\right)|G|.$$

## Main declarations

- `Papers.arxiv_2012_13433.card_popularSumset_zmod_sub_one_ge`
- `Papers.arxiv_2012_13433.card_popularSumset_zmod_ge`
- `Papers.arxiv_2012_13433.exists_card_popularSumset_zmod7_witness`
- `Papers.arxiv_2012_13433.isCoatom_of_maxCard_proper_addSubgroup`
- `Papers.arxiv_2012_13433.exists_isCoatom_addSubgroup_two_mul_card_le`
- `Papers.arxiv_2012_13433.sum_card_popularAdd_ge_of_proper_subgroups`
- `Papers.arxiv_2012_13433.card_popularSumset_ge_of_maxCardProperAddSubgroup`
- `Papers.arxiv_2012_13433.exists_card_popularSumset_zmod6_witness`
- `Papers.arxiv_2012_13433.card_add_card_add_card_le_of_disjoint_popularSumset`

## Source correspondence

- `main.tex` (`arXiv:2012.13433`):
  - Section 4, Theorem 8 (`\label{t:Pollard}`, lines 576–583):
    `card_popularSumset_zmod_sub_one_ge`, `card_popularSumset_zmod_ge`,
    `exists_card_popularSumset_zmod7_witness`.
  - Section 6, Theorem 12 (`\label{t:general_Pollard}`, lines 969–978):
    `sum_card_popularAdd_ge_of_proper_subgroups`,
    `card_popularSumset_ge_of_maxCardProperAddSubgroup`,
    `exists_card_popularSumset_zmod6_witness`.
  - Section 6, Remark 4 (`\label{r:wa_wb_wc}`, lines 980–990):
    `exists_isCoatom_addSubgroup_two_mul_card_le`,
    `card_add_card_add_card_le_of_disjoint_popularSumset`.

## Formalization Notes

- Theorem 8 (`\label{t:Pollard}`, line 580) omits the `- 1` rounding term arising from the
  ceiling parameter $r = \lceil \sqrt{\varepsilon} p \rceil < \sqrt{\varepsilon} p + 1$ when
  $\sqrt{\varepsilon} p < 1/2$ (e.g., for $p = 7$, $\varepsilon = 1/400$, and $A = B = \{0\}$,
  $|A +_\varepsilon B| = 1 < 1.3 = \min(7, 2) - 2 \cdot 7 \sqrt{\varepsilon}$). Both the
  unconditional `- 1` bound (`card_popularSumset_zmod_sub_one_ge`) and the exact bound under
  `1 ≤ Real.sqrt ε * p` (`card_popularSumset_zmod_ge`) are proved below.
- Theorem 12 (`\label{t:general_Pollard}`, line 972) states the bound for a "maximal proper
  subgroup" $H$, which in the Green–Ruzsa source denotes a proper subgroup of maximum
  cardinality (`∀ K < ⊤, Nat.card K ≤ Nat.card H`); in composite groups such as
  $\mathbb{Z}/6\mathbb{Z}$, an arbitrary coatom of smaller order (such as $\{0, 3\}$ of order $2$)
  does not suffice.
- Remark 4 (`\label{r:wa_wb_wc}`, line 981) assumes $|W_a| \ge \varepsilon N > 0$, so
  $W_a$ is nonempty (`hWa : W_a.Nonempty`).
-/

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_2012_13433

/-! ### Capped-sum upper bound via `popularSumset` -/

section PopularSumsetCap

private lemma sum_min_addConvolution_le_popularSumset {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A B : Finset G) (r : ℕ) {ε : ℝ} (hε0 : 0 < ε) :
    (∑ x : G, (min r (A.addConvolution B x) : ℝ)) ≤
      (#(popularSumset A B ε) : ℝ) * (r : ℝ) + ε * (Fintype.card G : ℝ) ^ 2 := by
  let S : Finset G := popularSumset A B ε
  have hpart : (∑ x : G, (min r (A.addConvolution B x) : ℝ)) =
      (∑ x ∈ S, (min r (A.addConvolution B x) : ℝ)) +
        (∑ x ∈ Finset.univ \ S, (min r (A.addConvolution B x) : ℝ)) := by
    rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ S)]
  have hS_le : (∑ x ∈ S, (min r (A.addConvolution B x) : ℝ)) ≤ (#S : ℝ) * (r : ℝ) := by
    calc (∑ x ∈ S, (min r (A.addConvolution B x) : ℝ))
        ≤ ∑ _x ∈ S, (r : ℝ) :=
          sum_le_sum fun x _ ↦ by exact_mod_cast min_le_left r (A.addConvolution B x)
      _ = (#S : ℝ) * (r : ℝ) := by simp
  have hSc_le : (∑ x ∈ Finset.univ \ S, (min r (A.addConvolution B x) : ℝ)) ≤
      ((Fintype.card G : ℝ) - (#S : ℝ)) * (ε * (Fintype.card G : ℝ)) := by
    have hterm : ∀ x ∈ Finset.univ \ S,
        (min r (A.addConvolution B x) : ℝ) ≤ ε * (Fintype.card G : ℝ) := fun x hx ↦ by
      have hxS : x ∉ popularSumset A B ε := (mem_sdiff.mp hx).2
      rw [mem_popularSumset_iff, not_le] at hxS
      exact (by exact_mod_cast min_le_right r (A.addConvolution B x) :
        (min r (A.addConvolution B x) : ℝ) ≤ (A.addConvolution B x : ℝ)).trans hxS.le
    calc (∑ x ∈ Finset.univ \ S, (min r (A.addConvolution B x) : ℝ))
        ≤ ∑ _x ∈ Finset.univ \ S, (ε * (Fintype.card G : ℝ)) := sum_le_sum hterm
      _ = ((Fintype.card G - #S : ℕ) : ℝ) * (ε * (Fintype.card G : ℝ)) := by
          rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset (subset_univ S), card_univ]
      _ = ((Fintype.card G : ℝ) - (#S : ℝ)) * (ε * (Fintype.card G : ℝ)) := by
          rw [Nat.cast_sub (card_le_univ S)]
  have hnonneg : 0 ≤ (#S : ℝ) * (ε * (Fintype.card G : ℝ)) := by positivity
  rw [hpart]; linarith [show ((Fintype.card G : ℝ) - (#S : ℝ)) * (ε * (Fintype.card G : ℝ)) =
    ε * (Fintype.card G : ℝ) ^ 2 - (#S : ℝ) * (ε * (Fintype.card G : ℝ)) by ring]

private lemma div_bound_of_le_ceil {ε N : ℝ} {r : ℕ} (hε0 : 0 < ε) (hx0 : 0 ≤ Real.sqrt ε * N)
    (hr : 0 < (r : ℝ)) (hx_le : Real.sqrt ε * N ≤ (r : ℝ)) :
    ε * N ^ 2 / (r : ℝ) ≤ Real.sqrt ε * N := by
  have hsq : ε * N ^ 2 = (Real.sqrt ε * N) ^ 2 := by rw [mul_pow, Real.sq_sqrt hε0.le]
  rw [hsq, div_le_iff₀ hr]; nlinarith

end PopularSumsetCap

/-! ### Section 4: Pollard's Popular-Sumset Lower Bound in `ZMod p` (Theorem 8) -/

section PollardZMod

/-- **Pollard's popular-sumset lower bound in `ZMod p`** (unconditional ceiling-rounded form,
cf. Theorem 8 / `\label{t:Pollard}`): for a prime `p`, finite subsets `A, B ⊆ ZMod p`, and
`ε ∈ (0, 1)` with `Real.sqrt ε * p < #A` and `Real.sqrt ε * p < #B`,
`min p (#A + #B) - 2 * p * Real.sqrt ε - 1 ≤ #(popularSumset A B ε)`. -/
theorem card_popularSumset_zmod_sub_one_ge {p : ℕ} [Fact p.Prime]
    (A B : Finset (ZMod p)) {ε : ℝ} (hε0 : 0 < ε) (_hε1 : ε < 1)
    (hA : Real.sqrt ε * (p : ℝ) < (#A : ℝ))
    (hB : Real.sqrt ε * (p : ℝ) < (#B : ℝ)) :
    min (p : ℝ) ((#A : ℝ) + (#B : ℝ)) - 2 * (p : ℝ) * Real.sqrt ε - 1 ≤
      (#(popularSumset A B ε) : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  set x : ℝ := Real.sqrt ε * (p : ℝ)
  have hx_pos : 0 < x := mul_pos (Real.sqrt_pos.mpr hε0) hp_pos
  set r : ℕ := ⌈x⌉₊
  have hrA : r ≤ #A := Nat.ceil_le.mpr hA.le
  have hrB : r ≤ #B := Nat.ceil_le.mpr hB.le
  have hr_cast_pos : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le hx_pos (Nat.le_ceil x)
  have hpollard : (r : ℝ) * (min (p : ℝ) ((#A + #B - r : ℕ) : ℝ)) ≤
      ∑ z : ZMod p, (min r (A.addConvolution B z) : ℝ) := by
    have hcast : ((r * min p (#A + #B - r) : ℕ) : ℝ) ≤
        ((∑ z : ZMod p, min r (A.addConvolution B z) : ℕ) : ℝ) := by
      exact_mod_cast ZMod.pollard_sum_min (A := A) (B := B) hrA hrB
    simpa [Nat.cast_min] using hcast
  have hcap := sum_min_addConvolution_le_popularSumset A B r hε0
  rw [ZMod.card p] at hcap
  have hsub_cast : ((#A + #B - r : ℕ) : ℝ) = (#A : ℝ) + (#B : ℝ) - (r : ℝ) := by
    rw [Nat.cast_sub (hrA.trans (Nat.le_add_right _ _)), Nat.cast_add]
  have hmin_ge : min (p : ℝ) ((#A : ℝ) + (#B : ℝ)) - (r : ℝ) ≤
      min (p : ℝ) ((#A + #B - r : ℕ) : ℝ) := by
    rw [hsub_cast]
    exact le_min (by linarith [min_le_left (p : ℝ) ((#A : ℝ) + (#B : ℝ))])
      (by linarith [min_le_right (p : ℝ) ((#A : ℝ) + (#B : ℝ))])
  have hcomb : (r : ℝ) * (min (p : ℝ) ((#A : ℝ) + (#B : ℝ)) - (r : ℝ)) ≤
      (#(popularSumset A B ε) : ℝ) * (r : ℝ) + ε * (p : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_left hmin_ge hr_cast_pos.le).trans (hpollard.trans hcap)
  have hdiv : min (p : ℝ) ((#A : ℝ) + (#B : ℝ)) - (r : ℝ) ≤
      (#(popularSumset A B ε) : ℝ) + ε * (p : ℝ) ^ 2 / (r : ℝ) := by
    calc min (p : ℝ) ((#A : ℝ) + (#B : ℝ)) - (r : ℝ)
        ≤ ((#(popularSumset A B ε) : ℝ) * (r : ℝ) + ε * (p : ℝ) ^ 2) / (r : ℝ) :=
          (le_div_iff₀ hr_cast_pos).mpr (by rwa [mul_comm])
      _ = (#(popularSumset A B ε) : ℝ) + ε * (p : ℝ) ^ 2 / (r : ℝ) := by
          field_simp [hr_cast_pos.ne']
  have hdiv_bound := div_bound_of_le_ceil hε0 hx_pos.le hr_cast_pos (Nat.le_ceil x)
  have hr_lt_x1 : (r : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_pos.le
  have h2x : 2 * (p : ℝ) * Real.sqrt ε = 2 * x := by dsimp [x]; ring
  linarith

/-- **Pollard's popular-sumset lower bound in `ZMod p`** (Theorem 8 / `\label{t:Pollard}`):
for a prime `p`, finite subsets `A, B ⊆ ZMod p`, and `ε ∈ (0, 1)` with `1 ≤ Real.sqrt ε * p`,
`Real.sqrt ε * p < #A`, and `Real.sqrt ε * p < #B`,
`min p (#A + #B) - 2 * p * Real.sqrt ε ≤ #(popularSumset A B ε)`. -/
theorem card_popularSumset_zmod_ge {p : ℕ} [Fact p.Prime]
    (A B : Finset (ZMod p)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hεp : 1 ≤ Real.sqrt ε * (p : ℝ))
    (hA : Real.sqrt ε * (p : ℝ) < (#A : ℝ))
    (hB : Real.sqrt ε * (p : ℝ) < (#B : ℝ)) :
    min (p : ℝ) ((#A : ℝ) + (#B : ℝ)) - 2 * (p : ℝ) * Real.sqrt ε ≤
      (#(popularSumset A B ε) : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  set α : ℝ := Real.sqrt ε; set x : ℝ := α * (p : ℝ)
  set M : ℕ := min p (#A + #B); set S : ℕ := #(popularSumset A B ε)
  have h2x : 2 * (p : ℝ) * Real.sqrt ε = 2 * x := by dsimp [x, α]; ring
  have hMp : (M : ℝ) ≤ (p : ℝ) := by exact_mod_cast min_le_left p (#A + #B)
  rw [show min (p : ℝ) ((#A : ℝ) + (#B : ℝ)) = (M : ℝ) by simp [M, Nat.cast_min]]
  by_cases hεp_le : ε * (p : ℝ) ≤ 1
  · have hsub : A + B ⊆ popularSumset A B ε := fun z hz ↦ by
      rw [mem_popularSumset_iff, ZMod.card p]
      exact hεp_le.trans (by exact_mod_cast Nat.succ_le_of_lt (addConvolution_pos.mpr hz))
    have hpol1 : min p (#A + #B - 1) ≤ #(A + B) := by
      have h1 : 1 ≤ #A := by exact_mod_cast (lt_of_le_of_lt hεp hA).le
      have h2 : 1 ≤ #B := by exact_mod_cast (lt_of_le_of_lt hεp hB).le
      simpa [popularAdd_one] using ZMod.pollard (A := A) (B := B) (r := 1) h1 h2
    have hMS : (M : ℝ) ≤ (S : ℝ) + 1 := by
      have hcard_le : #(A + B) ≤ S := card_le_card hsub
      exact_mod_cast (show M ≤ S + 1 by dsimp [M]; omega)
    linarith [show (1 : ℝ) ≤ x from hεp]
  · push Not at hεp_le
    by_cases h2α : 1 ≤ 2 * α
    · have hSnonneg : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
      nlinarith [show 2 * x = (2 * α) * (p : ℝ) by dsimp [x]; ring]
    · push Not at h2α
      by_cases h2x_hi : (p : ℝ) - 1 < 2 * x
      · have hS_pos : 1 ≤ S := by
          by_contra hS0
          have hEmpty : popularSumset A B ε = ∅ := card_eq_zero.mp (by omega)
          have hlt_all : ∀ z : ZMod p, (A.addConvolution B z : ℝ) < ε * (p : ℝ) := fun z ↦ by
            have hz : z ∉ popularSumset A B ε := by rw [hEmpty]; exact notMem_empty z
            rw [mem_popularSumset_iff, ZMod.card p, not_le] at hz; exact hz
          have hsum_lt : (∑ z : ZMod p, (A.addConvolution B z : ℝ)) <
              (p : ℝ) * (ε * (p : ℝ)) :=
            (sum_lt_sum_of_nonempty univ_nonempty fun z _ ↦ hlt_all z).trans_eq (by simp)
          have hsum_eq : (∑ z : ZMod p, (A.addConvolution B z : ℝ)) = (#A : ℝ) * (#B : ℝ) := by
            exact_mod_cast sum_addConvolution_eq_mul A B
          have hx2 : (p : ℝ) * (ε * (p : ℝ)) = x ^ 2 := by
            dsimp [x, α]; rw [mul_pow, Real.sq_sqrt hε0.le]; ring
          nlinarith [show 0 < x from by linarith]
        have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS_pos
        linarith
      · push Not at h2x_hi
        set r : ℕ := ⌈x⌉₊; set k : ℕ := ⌈ε * (p : ℝ)⌉₊
        have hrA : r ≤ #A := Nat.ceil_le.mpr hA.le
        have hrB : r ≤ #B := Nat.ceil_le.mpr hB.le
        have h2r_le_p : 2 * r ≤ p := by
          have hr_lt : (r : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
          have hlt_nat : 2 * r < p + 1 := by exact_mod_cast (by push_cast; linarith :
            ((2 * r : ℕ) : ℝ) < ((p + 1 : ℕ) : ℝ))
          omega
        have hk_ge2 : 2 ≤ k := by
          have hnot : ¬ k ≤ 1 := by rw [Nat.ceil_le]; push_cast; linarith
          omega
        have hk_lt : (k : ℝ) < ε * (p : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
        have hkr_le : k ≤ r := by
          have hε_lt_α : ε < α := by
            calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε0.le).symm
              _ < Real.sqrt ε := Real.sqrt_lt_sqrt (sq_nonneg ε) (by nlinarith)
          exact Nat.ceil_le.mpr ((mul_le_mul_of_nonneg_right hε_lt_α.le hp_pos.le).trans
            (Nat.le_ceil x))
        have hpol_nat := ZMod.pollard_sum_min (A := A) (B := B) hrA hrB
        have hsum_le : ∑ z : ZMod p, min r (A.addConvolution B z) ≤
            r * S + (p - S) * (k - 1) := by
          have hpart : (∑ z : ZMod p, min r (A.addConvolution B z)) =
              (∑ z ∈ popularSumset A B ε, min r (A.addConvolution B z)) +
                (∑ z ∈ Finset.univ \ popularSumset A B ε, min r (A.addConvolution B z)) := by
            rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ _)]
          have h1 : ∑ z ∈ popularSumset A B ε, min r (A.addConvolution B z) ≤ r * S :=
            (sum_le_sum fun _ _ ↦ min_le_left _ _).trans (by simp [S, mul_comm])
          have h2 : ∑ z ∈ Finset.univ \ popularSumset A B ε, min r (A.addConvolution B z) ≤
              (p - S) * (k - 1) := by
            have hterm : ∀ z ∈ Finset.univ \ popularSumset A B ε,
                min r (A.addConvolution B z) ≤ k - 1 := fun z hz ↦ by
              have hzS : z ∉ popularSumset A B ε := (mem_sdiff.mp hz).2
              rw [popularSumset_eq_popularAdd A B hε0, ZMod.card p,
                mem_popularAdd_of_pos (by omega), not_le] at hzS
              exact (min_le_right r _).trans (by omega)
            exact (sum_le_sum hterm).trans
              (by rw [sum_const, card_sdiff_popularSumset, ZMod.card p, smul_eq_mul])
          omega
        have hS_le_p : S ≤ p := (card_le_univ _).trans_eq (ZMod.card p)
        have h2r_le_M : 2 * r ≤ M := le_min h2r_le_p (by omega)
        have hquad_nat : (r - k + 1) * M ≤ (r - k + 1) * S + r ^ 2 + (p - 2 * r) * (k - 1) := by
          have hstep : r * (M - r) ≤ r * S + (p - S) * (k - 1) :=
            (Nat.mul_le_mul_left r (by dsimp [M]; omega)).trans (hpol_nat.trans hsum_le)
          zify [show r ≤ M by omega, show k ≤ r by omega, show 1 ≤ k by omega,
            show S ≤ p by omega, show 2 * r ≤ p by omega] at hstep ⊢
          nlinarith
        have hquad_real : ((r - k + 1 : ℕ) : ℝ) * (M : ℝ) ≤
            ((r - k + 1 : ℕ) : ℝ) * (S : ℝ) + (r : ℝ) ^ 2 +
              ((p - 2 * r : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hquad_nat
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hkr_le, Nat.cast_sub h2r_le_p,
          Nat.cast_sub (by omega : 1 ≤ k)] at hquad_real
        push_cast at hquad_real
        set θ : ℝ := (r : ℝ) - x
        have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Nat.le_ceil x)
        have hθ1 : θ < 1 := by linarith [Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ x)]
        have hk1_lt : (k : ℝ) - 1 < α * x := by
          have : ε * (p : ℝ) = α * x := by
            dsimp [x, α]; rw [← mul_assoc, Real.mul_self_sqrt hε0.le]
          linarith
        have hden_pos : 0 < (r : ℝ) - (k : ℝ) + 1 := by
          have : (k : ℝ) - 1 < (r : ℝ) := hk1_lt.trans_le (by nlinarith [Nat.le_ceil x])
          linarith
        have hp2r_nonneg : 0 ≤ (p : ℝ) - 2 * (r : ℝ) + 2 * x := by
          have : ((2 * r : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast h2r_le_p
          push_cast at this; linarith
        have hbound : (r : ℝ) ^ 2 + ((p : ℝ) - 2 * (r : ℝ) + 2 * x) * ((k : ℝ) - 1) ≤
            (2 * x) * (r : ℝ) := by
          have h1 : ((p : ℝ) - 2 * (r : ℝ) + 2 * x) * ((k : ℝ) - 1) ≤
              ((p : ℝ) - 2 * (r : ℝ) + 2 * x) * (α * x) :=
            mul_le_mul_of_nonneg_left hk1_lt.le hp2r_nonneg
          have h1ax : 1 < α * x := by
            have : ε * (p : ℝ) = α * x := by
              dsimp [x, α]; rw [← mul_assoc, Real.mul_self_sqrt hε0.le]
            linarith
          have hr_eq : (r : ℝ) = x + θ := by dsimp [θ]; ring
          have hαp : α * (p : ℝ) = x := rfl
          rw [hr_eq] at h1 ⊢; nlinarith
        have hcancel := le_of_mul_le_mul_left (by linarith :
          ((r : ℝ) - (k : ℝ) + 1) * (M : ℝ) ≤ ((r : ℝ) - (k : ℝ) + 1) * ((S : ℝ) + 2 * x)) hden_pos
        linarith

private lemma card_zmod7_triple : #({0, 1, 2} : Finset (ZMod 7)) = 3 := by decide

/-- Concrete non-vacuity and tightness witness for `card_popularSumset_zmod_ge` in `ZMod 7`:
taking `ε = 1 / 16` (`Real.sqrt ε * 7 = 7 / 4 ≥ 1`) and `A = B = {0, 1, 2}`, all hypotheses hold
and `min 7 (#A + #B) - 2 * 7 * Real.sqrt (1 / 16) = 5 / 2 ≤ 5 = #(popularSumset A B (1 / 16))`. -/
theorem exists_card_popularSumset_zmod7_witness :
    ∃ (A B : Finset (ZMod 7)) (ε : ℝ),
      0 < ε ∧ ε < 1 ∧ 1 ≤ Real.sqrt ε * (7 : ℝ) ∧
      Real.sqrt ε * (7 : ℝ) < (#A : ℝ) ∧
      Real.sqrt ε * (7 : ℝ) < (#B : ℝ) ∧
      min (7 : ℝ) ((#A : ℝ) + (#B : ℝ)) - 2 * (7 : ℝ) * Real.sqrt ε ≤
        (#(popularSumset A B ε) : ℝ) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hsqrt : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
    rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨{0, 1, 2}, {0, 1, 2}, 1 / 16, by norm_num, by norm_num,
    by rw [hsqrt]; norm_num, by rw [hsqrt, card_zmod7_triple]; norm_num,
    by rw [hsqrt, card_zmod7_triple]; norm_num, ?_⟩
  exact card_popularSumset_zmod_ge {0, 1, 2} {0, 1, 2} (by norm_num) (by norm_num)
    (by rw [hsqrt]; norm_num) (by rw [hsqrt, card_zmod7_triple]; norm_num)
    (by rw [hsqrt, card_zmod7_triple]; norm_num)

private lemma addConvolution_singleton_zero_zmod7 (x : ZMod 7) :
    ({0} : Finset (ZMod 7)).addConvolution {0} x = if x = 0 then 1 else 0 := by
  rw [← Finset.card_add_eq]
  fin_cases x <;> decide

/-- Counterexample in `ZMod 7` showing that the `- 1` rounding term in
`card_popularSumset_zmod_sub_one_ge` (Theorem 8) cannot be omitted when
`Real.sqrt ε * p < 1 / 2`: for `ε = 1 / 400` and `A = B = {0}`,
`#(popularSumset A B ε) = 1 < 1.3 = min 7 (#A + #B) - 2 * 7 * Real.sqrt ε`. -/
theorem exists_card_popularSumset_zmod7_counterexample :
    ∃ (A B : Finset (ZMod 7)) (ε : ℝ),
      0 < ε ∧ ε < 1 ∧
      Real.sqrt ε * (7 : ℝ) < (#A : ℝ) ∧
      Real.sqrt ε * (7 : ℝ) < (#B : ℝ) ∧
      (#(popularSumset A B ε) : ℝ) <
        min (7 : ℝ) ((#A : ℝ) + (#B : ℝ)) - 2 * (7 : ℝ) * Real.sqrt ε := by
  have hsqrt : Real.sqrt (1 / 400 : ℝ) = 1 / 20 := by
    rw [show (1 / 400 : ℝ) = (1 / 20) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpop : popularSumset ({0} : Finset (ZMod 7)) ({0} : Finset (ZMod 7)) (1 / 400) = {0} := by
    ext x
    rw [mem_popularSumset_iff, ZMod.card 7, addConvolution_singleton_zero_zmod7,
      Finset.mem_singleton]
    split_ifs with h
    · exact ⟨fun _ ↦ h, fun _ ↦ by norm_num⟩
    · exact ⟨fun h' ↦ by norm_num at h', fun h' ↦ absurd h' h⟩
  refine ⟨{0}, {0}, 1 / 400, by norm_num, by norm_num,
    by rw [hsqrt, Finset.card_singleton]; norm_num,
    by rw [hsqrt, Finset.card_singleton]; norm_num, ?_⟩
  rw [hpop, Finset.card_singleton, hsqrt]
  norm_num

end PollardZMod

/-! ### Section 6: Maximal Proper Subgroups and Green–Ruzsa General Abelian Pollard Bound -/

section GreenRuzsa

/-- Any proper additive subgroup `H < ⊤` of maximum cardinality in a finite additive abelian
group `G` is a maximal proper subgroup (`IsCoatom H`). -/
theorem isCoatom_of_maxCard_proper_addSubgroup {G : Type*} [AddCommGroup G] [Finite G]
    {H : AddSubgroup G} (hH_proper : H < ⊤)
    (hH_max : ∀ K : AddSubgroup G, K < ⊤ → Nat.card K ≤ Nat.card H) :
    IsCoatom H := by
  refine ⟨ne_of_lt hH_proper, fun K hHK ↦ ?_⟩
  by_contra hK_ne_top
  have hle : Nat.card K ≤ Nat.card H := hH_max K (lt_top_iff_ne_top.mpr hK_ne_top)
  obtain ⟨x, hxK, hxH⟩ := IsConcreteLE.exists_of_lt hHK
  let f : H → K := fun y ↦ ⟨y.1, hHK.le y.2⟩
  have hinj : Function.Injective f := fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : K → G) h)
  have : Fintype H := Fintype.ofFinite H
  have : Fintype K := Fintype.ofFinite K
  have hle_HK : Nat.card H ≤ Nat.card K := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective f hinj
  have hlt : Nat.card H < Nat.card K := lt_of_le_of_ne hle_HK fun hcard_eq ↦ by
    have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by
      rwa [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]⟩
    obtain ⟨y, hy⟩ := hbij.2 ⟨x, hxK⟩
    have hyx : y.1 = x := congrArg (Subtype.val : K → G) hy
    exact hxH (hyx ▸ y.2)
  omega

/-- Every nontrivial finite additive abelian group `G` (`1 < Fintype.card G`) admits a proper
subgroup `H` (`IsCoatom H`) maximizing `Nat.card H` among all proper subgroups and satisfying
`2 * Nat.card H ≤ Fintype.card G`. -/
theorem exists_isCoatom_addSubgroup_two_mul_card_le (G : Type*) [AddCommGroup G] [Fintype G]
    (hG : 1 < Fintype.card G) :
    ∃ H : AddSubgroup G,
      IsCoatom H ∧
      (∀ K : AddSubgroup G, K < ⊤ → Nat.card K ≤ Nat.card H) ∧
      2 * Nat.card H ≤ Fintype.card G := by
  classical
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp hG
  let S : Finset (AddSubgroup G) := Finset.univ.filter fun K ↦ K < ⊤
  obtain ⟨H, hHS, hH_max_S⟩ :=
    exists_max_image S (fun K ↦ Nat.card K) ⟨⊥, mem_filter.mpr ⟨mem_univ ⊥, bot_lt_top⟩⟩
  have hH_proper : H < ⊤ := (mem_filter.mp hHS).2
  have hH_max : ∀ K : AddSubgroup G, K < ⊤ → Nat.card K ≤ Nat.card H := fun K hK ↦
    hH_max_S K (mem_filter.mpr ⟨mem_univ K, hK⟩)
  refine ⟨H, isCoatom_of_maxCard_proper_addSubgroup hH_proper hH_max, hH_max, ?_⟩
  have hidx_mul : H.index * Nat.card H = Fintype.card G :=
    (AddSubgroup.index_mul_card H).trans Nat.card_eq_fintype_card
  have hidx_ne_one : H.index ≠ 1 := by
    rw [ne_eq, AddSubgroup.index_eq_one]; exact ne_of_lt hH_proper
  have hidx_pos : 0 < H.index := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hidx_mul; omega
  calc 2 * Nat.card H ≤ H.index * Nat.card H := Nat.mul_le_mul_right _ (by omega)
    _ = Fintype.card G := hidx_mul

private lemma base_case_r_one_of_maxCardProper {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {H : AddSubgroup G}
    (hH_max : ∀ K : AddSubgroup G, K < ⊤ → Nat.card K ≤ Nat.card H)
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    min (Fintype.card G) (#A + #B - Nat.card H - 1 + 1) ≤
      ∑ x : G, min 1 (A.addConvolution B x) := by
  have hsum1 : (∑ x : G, min 1 (A.addConvolution B x)) = #(A + B) := by
    have hterm : ∀ x : G, min 1 (A.addConvolution B x) = if x ∈ A + B then 1 else 0 := fun x ↦ by
      by_cases hx : x ∈ A + B
      · simp [hx, min_eq_left (Nat.succ_le_of_lt (addConvolution_pos.mpr hx))]
      · simp [hx, addConvolution_eq_zero.mpr hx]
    simp_rw [hterm, sum_boole, Nat.cast_id]; congr 1; ext x; simp
  rw [hsum1]
  by_cases hleH : #A + #B ≤ Nat.card H
  · have hzero : #A + #B - Nat.card H - 1 + 1 = 1 := by omega
    rw [hzero]; exact (min_le_right _ _).trans (hA.add hB).card_pos
  · have heq : #A + #B - Nat.card H - 1 + 1 = #A + #B - Nat.card H := by omega
    rw [heq]
    set K : AddSubgroup G := AddAction.stabilizer G (A + B)
    by_cases hK_top : K = ⊤
    · have hAB_univ : A + B = Finset.univ := by
        rw [eq_univ_iff_forall]; intro g; obtain ⟨z₀, hz₀⟩ := hA.add hB
        have hmem : g - z₀ ∈ K := by rw [hK_top]; exact trivial
        have hact : (g - z₀) +ᵥ (A + B) = A + B := AddAction.mem_stabilizer_iff.mp hmem
        rw [← hact]; exact mem_vadd_finset.mpr ⟨z₀, hz₀, by simp⟩
      rw [hAB_univ, card_univ]; exact min_le_left _ _
    · have hK_le_H : Nat.card K ≤ Nat.card H := hH_max K (lt_top_iff_ne_top.mpr hK_top)
      have hkneser := Finset.card_add_card_le_card_add_add_natCard_stabilizer hA hB
      change #A + #B ≤ #(A + B) + Nat.card K at hkneser
      exact (min_le_right _ _).trans (by omega)

private lemma coset_contained_case_of_maxCardProper {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {H : AddSubgroup G}
    (hH_max : ∀ K : AddSubgroup G, K < ⊤ → Nat.card K ≤ Nat.card H)
    {A B : Finset G} {r : ℕ} (hr2 : 2 ≤ r) (hrA : r ≤ #A) (hrB : r ≤ #B)
    (hA_lt : #A < Fintype.card G)
    (hB_coset : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₂ - b₁ ∈ AddAction.stabilizer G A) :
    r * min (Fintype.card G) (#A + #B - Nat.card H - r + 1) ≤
      ∑ x : G, min r (A.addConvolution B x) := by
  classical
  have hA_ne : A.Nonempty := card_pos.mp (by omega)
  have hB_ne : B.Nonempty := card_pos.mp (by omega)
  set K_A : AddSubgroup G := AddAction.stabilizer G A
  have hKA_ne_top : K_A ≠ ⊤ := by
    intro htop
    have hA_univ : A = Finset.univ := by
      rw [eq_univ_iff_forall]; intro g; obtain ⟨a₀, ha₀⟩ := hA_ne
      have hmem : g - a₀ ∈ K_A := by rw [htop]; exact trivial
      have hact : (g - a₀) +ᵥ A = A := AddAction.mem_stabilizer_iff.mp hmem
      rw [← hact]; exact mem_vadd_finset.mpr ⟨a₀, ha₀, by simp⟩
    rw [hA_univ, card_univ] at hA_lt; exact lt_irrefl _ hA_lt
  have hKA_le_H : Nat.card K_A ≤ Nat.card H := hH_max K_A (lt_top_iff_ne_top.mpr hKA_ne_top)
  obtain ⟨b₀, hb₀⟩ := hB_ne
  have hB_le_KA : #B ≤ Nat.card K_A := by
    let f : B → K_A := fun b ↦ ⟨b.1 - b₀, hB_coset b₀ hb₀ b.1 b.2⟩
    have hinj : Function.Injective f := fun _ _ h ↦
      Subtype.ext (sub_left_inj.mp (congrArg (Subtype.val : K_A → G) h))
    simpa [Nat.card_eq_fintype_card] using Fintype.card_le_of_injective f hinj
  have hconv_ge_r : ∀ x ∈ A + B, r ≤ A.addConvolution B x := fun x hx ↦ by
    obtain ⟨a₀, ha₀, b₀', hb₀', rfl⟩ := mem_add.mp hx
    have hsub_inj : B.image (fun b ↦ (a₀ + b₀' - b, b)) ⊆
        (A ×ˢ B).filter fun ab ↦ ab.1 + ab.2 = a₀ + b₀' := by
      intro p hp
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hp
      rw [mem_filter, mem_product]
      refine ⟨⟨?_, hb⟩, sub_add_cancel _ _⟩
      have hact : (b₀' - b) +ᵥ A = A :=
        AddAction.mem_stabilizer_iff.mp (hB_coset b hb b₀' hb₀')
      rw [← hact]; refine mem_vadd_finset.mpr ⟨a₀, ha₀, ?_⟩; simp only [vadd_eq_add]; abel
    rw [← card_add_eq]
    have hle := card_le_card hsub_inj
    rw [card_image_of_injective B fun _ _ h ↦ (Prod.mk.inj h).2] at hle
    exact hrB.trans hle
  have hsum_eq : ∑ x : G, min r (A.addConvolution B x) = r * #(A + B) := by
    have hsub : ∑ x : G, min r (A.addConvolution B x) =
        ∑ x ∈ A + B, min r (A.addConvolution B x) :=
      (sum_subset (subset_univ _) fun x _ hx ↦ by
        rw [addConvolution_eq_zero.mpr hx, Nat.min_zero]).symm
    rw [hsub]
    exact (sum_congr rfl fun x hx ↦ min_eq_left (hconv_ge_r x hx)).trans (by simp [mul_comm])
  have hA_le_AB : #A ≤ #(A + B) := by
    calc #A = #(b₀ +ᵥ A) := (card_vadd_finset b₀ A).symm
      _ ≤ #(A + B) := card_le_card fun z hz ↦ by
          obtain ⟨a, ha, rfl⟩ := mem_vadd_finset.mp hz
          exact mem_add.mpr ⟨a, ha, b₀, hb₀, add_comm a b₀⟩
  have htarget : min (Fintype.card G) (#A + #B - Nat.card H - r + 1) ≤ #(A + B) :=
    (min_le_right _ _).trans ((by omega : #A + #B - Nat.card H - r + 1 ≤ #A).trans hA_le_AB)
  rw [hsum_eq]; exact Nat.mul_le_mul_left r htarget

private lemma dyson_split_nat_ineq {a' r r' h : ℕ} (ha' : 1 ≤ a') (hh : 1 ≤ h) (hr' : r' ≤ r) :
    r * (a' + r' - h - r + 1) ≤ a' * r' + (r - r') * (a' - h - r + 1) := by
  by_cases h1 : h + r ≤ a'
  · have h2' : h + r ≤ a' + r' + 1 := by omega
    have h1' : h + r ≤ a' + 1 := by omega
    have heq1 : a' + r' - h - r + 1 = a' + r' + 1 - (h + r) := by omega
    have heq2 : a' - h - r + 1 = a' + 1 - (h + r) := by omega
    rw [heq1, heq2]; zify [h2', h1', hr']; nlinarith
  · have hzero2 : a' - h - r = 0 := by omega
    rw [hzero2, zero_add, mul_one]
    by_cases h2 : h + r ≤ a' + r'
    · by_cases ha_le_r : a' ≤ r
      · have hle1 : a' + r' - h - r + 1 ≤ a' + r' - r := by omega
        refine (Nat.mul_le_mul_left r hle1).trans ?_
        zify [show r ≤ a' + r' by omega, hr', ha_le_r]; nlinarith
      · have hle2 : a' + r' - h - r + 1 ≤ r' := by omega
        calc r * (a' + r' - h - r + 1) ≤ r * r' := Nat.mul_le_mul_left r hle2
          _ ≤ a' * r' := Nat.mul_le_mul_right r' (by omega)
          _ ≤ a' * r' + (r - r') := Nat.le_add_right _ _
    · have hzero1 : a' + r' - h - r = 0 := by omega
      rw [hzero1, zero_add, mul_one]
      have hprod : r' ≤ a' * r' := Nat.le_mul_of_pos_left r' ha'
      omega

/-- **Green–Ruzsa popular-sumset sum bound** (Proposition 6.1 of Green–Ruzsa, cited in
Section 6 of `arXiv:2012.13433`): for a finite additive abelian group `G`, a proper subgroup
`H < ⊤` maximizing `Nat.card H` among all proper subgroups, subsets `A, B ⊆ G`, and
`1 ≤ r ≤ min #A #B`,
`r * min (Fintype.card G) (#A + #B - Nat.card H - r + 1) ≤`
`∑ i ∈ Finset.Icc 1 r, #(A.popularAdd B i)`. -/
theorem sum_card_popularAdd_ge_of_proper_subgroups {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {H : AddSubgroup G} (_hH_proper : H < ⊤)
    (hH_max : ∀ K : AddSubgroup G, K < ⊤ → Nat.card K ≤ Nat.card H)
    (A₀ B₀ : Finset G) {r₀ : ℕ} (hr1₀ : 1 ≤ r₀) (hrA₀ : r₀ ≤ #A₀) (hrB₀ : r₀ ≤ #B₀) :
    r₀ * min (Fintype.card G) (#A₀ + #B₀ - Nat.card H - r₀ + 1) ≤
      ∑ i ∈ Finset.Icc 1 r₀, #(A₀.popularAdd B₀ i) := by
  rw [sum_card_popularAdd_univ]
  have hH_pos : 1 ≤ Nat.card H := Nat.card_pos
  have : Fintype H := Fintype.ofFinite H
  have hH_le_G : Nat.card H ≤ Fintype.card G := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_subtype_le (fun x ↦ x ∈ H)
  have hmain : ∀ n : ℕ, ∀ (A B : Finset G) (r : ℕ),
      #B = n → 1 ≤ r → r ≤ #A → r ≤ #B →
      r * min (Fintype.card G) (#A + #B - Nat.card H - r + 1) ≤
        ∑ x : G, min r (A.addConvolution B x) := by
    intro n
    refine Nat.strong_induction_on n fun n ih A B r hBn hr1 hrA hrB ↦ ?_
    subst hBn
    rcases eq_or_lt_of_le hr1 with rfl | hr2
    · rw [one_mul]; exact base_case_r_one_of_maxCardProper hH_max
        (card_pos.mp (Nat.succ_le_iff.mp hrA)) (card_pos.mp (Nat.succ_le_iff.mp hrB))
    by_cases hBr : #B = r
    · have hmin : ∀ x : G, min r (A.addConvolution B x) = A.addConvolution B x := fun x ↦
        min_eq_right (addConvolution_le_card_right.trans_eq hBr)
      simp_rw [hmin]; rw [sum_addConvolution_eq_mul, hBr, mul_comm #A r]
      exact Nat.mul_le_mul_left r ((min_le_right _ _).trans (by omega))
    by_cases hAG : #A = Fintype.card G
    · have hA_univ : A = Finset.univ := eq_univ_of_card A hAG
      have hmin : ∀ x : G, min r (A.addConvolution B x) = r := fun x ↦ by
        rw [hA_univ, univ_addConvolution]; exact min_eq_left hrB
      simp_rw [hmin, sum_const, card_univ, smul_eq_mul, mul_comm (Fintype.card G) r]
      exact Nat.mul_le_mul_left r (min_le_left _ _)
    have hB_gt : r < #B := lt_of_le_of_ne hrB (Ne.symm hBr)
    have hA_lt : #A < Fintype.card G := lt_of_le_of_ne (card_le_univ A) hAG
    by_cases hB_coset : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₂ - b₁ ∈ AddAction.stabilizer G A
    · exact coset_contained_case_of_maxCardProper hH_max hr2 hrA hrB hA_lt hB_coset
    push Not at hB_coset
    obtain ⟨b₁, hb₁, b₂, hb₂, hdiff_not⟩ := hB_coset
    have ha_exists : ∃ a ∈ A, a + (b₂ - b₁) ∉ A := by
      by_contra hall; push Not at hall
      have hsub : (b₂ - b₁) +ᵥ A ⊆ A := fun z hz ↦ by
        obtain ⟨a, ha, rfl⟩ := mem_vadd_finset.mp hz; simpa [vadd_eq_add, add_comm] using hall a ha
      exact hdiff_not (AddAction.mem_stabilizer_iff.mpr
        (eq_of_subset_of_card_le hsub (le_of_eq (card_vadd_finset _ A).symm)))
    obtain ⟨a, haA, had⟩ := ha_exists
    let e : G := a - b₁
    let A' : Finset G := (addDysonETransform e (A, B)).1
    let B' : Finset G := (addDysonETransform e (A, B)).2
    have hb₁' : b₁ ∈ B' := by
      simp only [B', addDysonETransform_snd, mem_inter, mem_vadd_finset, vadd_eq_add]
      exact ⟨hb₁, a, haA, by simp [e]⟩
    have hb₂' : b₂ ∉ B' := by
      simp only [B', addDysonETransform_snd, mem_inter, mem_vadd_finset, vadd_eq_add]
      rintro ⟨_, a', ha', hba⟩
      have ha'_eq : a' = a + (b₂ - b₁) := by
        have h1 : a' = b₂ + e := by rw [← hba]; abel
        rw [h1]; simp only [e]; abel
      exact had (ha'_eq ▸ ha')
    have hB'_lt : #B' < #B := card_lt_card ⟨inter_subset_left, fun hsub ↦ hb₂' (hsub hb₂)⟩
    have hcard_sum : #A' + #B' = #A + #B := addDysonETransform.card e (A, B)
    have hA_le_A' : #A ≤ #A' := card_le_card subset_union_left
    by_cases hrB' : r ≤ #B'
    · have hih := ih #B' hB'_lt A' B' r rfl hr1 (hrA.trans hA_le_A') hrB'
      rw [hcard_sum] at hih
      exact hih.trans (sum_le_sum fun x _ ↦
        min_le_min_left r (addConvolution_dysonETransform_le A B e x))
    · push Not at hrB'
      let r' : ℕ := #B'
      let A₁ : Finset G := A \ (e +ᵥ B); let B₁ : Finset G := B \ ((-e) +ᵥ A)
      have hA₀_card : #(A ∩ (e +ᵥ B)) = r' := by
        have hA₀_eq : A ∩ (e +ᵥ B) = e +ᵥ B' := by
          ext y; simp only [B', addDysonETransform_snd, mem_inter, mem_vadd_finset, vadd_eq_add]
          constructor
          · rintro ⟨hyA, b, hbB, rfl⟩; exact ⟨b, ⟨hbB, e + b, hyA, by abel⟩, rfl⟩
          · rintro ⟨b, ⟨hbB, a', ha'A, hba⟩, rfl⟩
            have : e + b = a' := by rw [← hba]; abel
            exact ⟨this ▸ ha'A, b, hbB, rfl⟩
        rw [hA₀_eq, card_vadd_finset]
      have hA₁_card : #A₁ + r' = #A := by
        rw [← hA₀_card, add_comm]; exact card_inter_add_card_sdiff A (e +ᵥ B)
      have hB₁_card : #B₁ + r' = #B := by
        rw [show r' = #(B ∩ ((-e) +ᵥ A)) from rfl, add_comm]
        exact card_inter_add_card_sdiff B ((-e) +ᵥ A)
      have hr'_pos : 1 ≤ r' := card_pos.mpr ⟨b₁, hb₁'⟩
      have hB₁_lt : #B₁ < #B := by rw [← hB₁_card]; exact Nat.lt_add_of_pos_right hr'_pos
      have hih := ih #B₁ hB₁_lt A₁ B₁ (r - r') rfl (by omega) (by omega) (by omega)
      have hA'_le_G : #A' ≤ Fintype.card G := card_le_univ A'
      have hsum_eq : #A₁ + #B₁ - Nat.card H - (r - r') + 1 = #A' - Nat.card H - r + 1 := by
        dsimp [r'] at hA₁_card hB₁_card ⊢; omega
      rw [hsum_eq, min_eq_right (by omega)] at hih
      have hpt : ∀ x : G,
          A'.addConvolution B' x + min (r - r') (A₁.addConvolution B₁ x) ≤
            min r (A.addConvolution B x) := fun x ↦ by
        rw [addConvolution_dysonETransform_add A B e x]
        have hle : A'.addConvolution B' x ≤ r' := addConvolution_le_card_right
        exact le_min (by omega) (Nat.add_le_add_left (min_le_right _ _) _)
      have hsum_step : #A' * r' + (r - r') * (#A' - Nat.card H - r + 1) ≤
          ∑ x : G, min r (A.addConvolution B x) := by
        calc #A' * r' + (r - r') * (#A' - Nat.card H - r + 1)
            = (∑ x : G, A'.addConvolution B' x) + (r - r') * (#A' - Nat.card H - r + 1) := by
              rw [sum_addConvolution_eq_mul]
          _ ≤ (∑ x : G, A'.addConvolution B' x) +
                ∑ x : G, min (r - r') (A₁.addConvolution B₁ x) := Nat.add_le_add_left hih _
          _ = ∑ x : G, (A'.addConvolution B' x + min (r - r') (A₁.addConvolution B₁ x)) := by
              rw [← sum_add_distrib]
          _ ≤ ∑ x : G, min r (A.addConvolution B x) := sum_le_sum fun x _ ↦ hpt x
      have halg : r * (#A + #B - Nat.card H - r + 1) ≤
          #A' * r' + (r - r') * (#A' - Nat.card H - r + 1) := by
        rw [← hcard_sum]
        exact dyson_split_nat_ineq (by omega : 1 ≤ #A') hH_pos (by omega : r' ≤ r)
      calc r * min (Fintype.card G) (#A + #B - Nat.card H - r + 1)
          ≤ r * (#A + #B - Nat.card H - r + 1) := Nat.mul_le_mul_left r (min_le_right _ _)
        _ ≤ #A' * r' + (r - r') * (#A' - Nat.card H - r + 1) := halg
        _ ≤ ∑ x : G, min r (A.addConvolution B x) := hsum_step
  exact hmain #B₀ A₀ B₀ r₀ rfl hr1₀ hrA₀ hrB₀

/-- **Green–Ruzsa general abelian Pollard popular-sumset bound** (Theorem 12 /
`\label{t:general_Pollard}`): for a finite additive abelian group `G`, a proper subgroup `H < ⊤`
maximizing `Nat.card H` among all proper subgroups, subsets `A, B ⊆ G`, and `ε ∈ (0, 1)` with
`Real.sqrt ε * Fintype.card G < #A` and `Real.sqrt ε * Fintype.card G < #B`,
`min (Fintype.card G) (#A + #B - Nat.card H) - 3 * Real.sqrt ε * Fintype.card G ≤`
`#(popularSumset A B ε)`. -/
theorem card_popularSumset_ge_of_maxCardProperAddSubgroup {G : Type*} [AddCommGroup G] [Fintype G]
    {H : AddSubgroup G} (hH_proper : H < ⊤)
    (hH_max : ∀ K : AddSubgroup G, K < ⊤ → Nat.card K ≤ Nat.card H)
    (A B : Finset G) {ε : ℝ} (hε0 : 0 < ε) (_hε1 : ε < 1)
    (hA : Real.sqrt ε * (Fintype.card G : ℝ) < (#A : ℝ))
    (hB : Real.sqrt ε * (Fintype.card G : ℝ) < (#B : ℝ)) :
    min (Fintype.card G : ℝ) ((#A : ℝ) + (#B : ℝ) - (Nat.card H : ℝ)) -
        3 * Real.sqrt ε * (Fintype.card G : ℝ) ≤
      (#(popularSumset A B ε) : ℝ) := by
  classical
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have : Fintype H := Fintype.ofFinite H
  have hH_le_G : Nat.card H ≤ Fintype.card G := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_subtype_le (fun x ↦ x ∈ H)
  set N : ℝ := (Fintype.card G : ℝ); set α : ℝ := Real.sqrt ε; set x : ℝ := α * N
  have hx_pos : 0 < x := mul_pos (Real.sqrt_pos.mpr hε0) hG_pos
  set r : ℕ := ⌈x⌉₊
  have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hrA : r ≤ #A := Nat.ceil_le.mpr hA.le
  have hrB : r ≤ #B := Nat.ceil_le.mpr hB.le
  have hr_cast_pos : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le hx_pos (Nat.le_ceil x)
  have hgr := sum_card_popularAdd_ge_of_proper_subgroups hH_proper hH_max A B hr1 hrA hrB
  rw [sum_card_popularAdd_univ] at hgr
  have hgr_real : (r : ℝ) * (min (Fintype.card G) (#A + #B - Nat.card H - r + 1) : ℕ) ≤
      ∑ z : G, (min r (A.addConvolution B z) : ℝ) := by
    exact_mod_cast hgr
  have hcap := sum_min_addConvolution_le_popularSumset A B r hε0
  have hmin_ge : min N ((#A : ℝ) + (#B : ℝ) - (Nat.card H : ℝ)) - x ≤
      ((min (Fintype.card G) (#A + #B - Nat.card H - r + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_min]
    refine le_min (by linarith [min_le_left N ((#A : ℝ) + (#B : ℝ) - (Nat.card H : ℝ))]) ?_
    have hcast_ge : (#A : ℝ) + (#B : ℝ) - (Nat.card H : ℝ) - (r : ℝ) + 1 ≤
        ((#A + #B - Nat.card H - r + 1 : ℕ) : ℝ) := by
      by_cases hbound : Nat.card H + r ≤ #A + #B
      · rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : r ≤ #A + #B - Nat.card H),
          Nat.cast_sub (by omega : Nat.card H ≤ #A + #B), Nat.cast_add]
      · have hle_real : (#A : ℝ) + (#B : ℝ) + 1 ≤ (Nat.card H : ℝ) + (r : ℝ) := by
          exact_mod_cast (by omega : #A + #B + 1 ≤ Nat.card H + r)
        have hnonneg : (0 : ℝ) ≤ ((#A + #B - Nat.card H - r + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
    linarith [min_le_right N ((#A : ℝ) + (#B : ℝ) - (Nat.card H : ℝ)),
      Nat.ceil_lt_add_one hx_pos.le]
  have hcomb : (r : ℝ) * (min N ((#A : ℝ) + (#B : ℝ) - (Nat.card H : ℝ)) - x) ≤
      (#(popularSumset A B ε) : ℝ) * (r : ℝ) + ε * N ^ 2 :=
    (mul_le_mul_of_nonneg_left hmin_ge hr_cast_pos.le).trans (hgr_real.trans hcap)
  have hdiv : min N ((#A : ℝ) + (#B : ℝ) - (Nat.card H : ℝ)) - x ≤
      (#(popularSumset A B ε) : ℝ) + ε * N ^ 2 / (r : ℝ) := by
    calc min N ((#A : ℝ) + (#B : ℝ) - (Nat.card H : ℝ)) - x
        ≤ ((#(popularSumset A B ε) : ℝ) * (r : ℝ) + ε * N ^ 2) / (r : ℝ) :=
          (le_div_iff₀ hr_cast_pos).mpr (by rwa [mul_comm])
      _ = (#(popularSumset A B ε) : ℝ) + ε * N ^ 2 / (r : ℝ) := by
          field_simp [hr_cast_pos.ne']
  have hdiv_bound := div_bound_of_le_ceil hε0 hx_pos.le hr_cast_pos (Nat.le_ceil x)
  change ε * N ^ 2 / (r : ℝ) ≤ x at hdiv_bound
  have h3x : 3 * Real.sqrt ε * (Fintype.card G : ℝ) = 3 * x := by dsimp [x, α, N]; ring
  linarith [show 0 < x from hx_pos]

private lemma card_zmod6_even : #({0, 2, 4} : Finset (ZMod 6)) = 3 := by decide

/-- Concrete non-vacuity and sharpness witness for
`card_popularSumset_ge_of_maxCardProperAddSubgroup` in `ZMod 6`, where the index-`2` subgroup
`H = {0, 2, 4}` has cardinality `3` and `A = B = {0, 2, 4}` yields `A +_ε B = {0, 2, 4}`. -/
theorem exists_card_popularSumset_zmod6_witness :
    ∃ (H : AddSubgroup (ZMod 6)) (A B : Finset (ZMod 6)) (ε : ℝ),
      H < ⊤ ∧ (∀ K : AddSubgroup (ZMod 6), K < ⊤ → Nat.card K ≤ Nat.card H) ∧
      Nat.card H = 3 ∧ 0 < ε ∧ ε < 1 ∧
      Real.sqrt ε * (Fintype.card (ZMod 6) : ℝ) < (#A : ℝ) ∧
      Real.sqrt ε * (Fintype.card (ZMod 6) : ℝ) < (#B : ℝ) ∧
      min (Fintype.card (ZMod 6) : ℝ) ((#A : ℝ) + (#B : ℝ) - (Nat.card H : ℝ)) -
          3 * Real.sqrt ε * (Fintype.card (ZMod 6) : ℝ) ≤
        (#(popularSumset A B ε) : ℝ) := by
  obtain ⟨H, hH_coatom, hH_max, hH_two⟩ :=
    exists_isCoatom_addSubgroup_two_mul_card_le (ZMod 6) (by decide)
  have hH_proper : H < ⊤ := lt_top_iff_ne_top.mpr hH_coatom.1
  have hH_card3 : Nat.card H = 3 := by
    let K₀ : AddSubgroup (ZMod 6) :=
      { carrier := {x : ZMod 6 | x = 0 ∨ x = 2 ∨ x = 4}
        zero_mem' := by decide, add_mem' := by decide, neg_mem' := by decide }
    have hK0 : K₀ < ⊤ := by
      rw [lt_top_iff_ne_top]; intro htop
      have h1 : (1 : ZMod 6) ∈ K₀ := by rw [htop]; exact trivial
      change (1 : ZMod 6) = 0 ∨ (1 : ZMod 6) = 2 ∨ (1 : ZMod 6) = 4 at h1; revert h1; decide
    have hK0_card : Nat.card K₀ = 3 := by
      let eqv : ({0, 2, 4} : Finset (ZMod 6)) ≃ K₀ :=
          { toFun := fun x ↦ ⟨x.1, by
              have hx := x.2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              exact hx⟩
            invFun := fun y ↦ ⟨y.1, by
              have hy : y.1 = 0 ∨ y.1 = 2 ∨ y.1 = 4 := y.2
              simp only [Finset.mem_insert, Finset.mem_singleton]
              exact hy⟩
            left_inv := fun _ ↦ by ext; rfl
            right_inv := fun _ ↦ by ext; rfl }
      rw [← Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_coe]; exact card_zmod6_even
    have hge3 : 3 ≤ Nat.card H := hK0_card ▸ hH_max K₀ hK0
    rw [ZMod.card 6] at hH_two; omega
  have hsqrt : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
    rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨H, {0, 2, 4}, {0, 2, 4}, 1 / 16, hH_proper, hH_max, hH_card3,
    by norm_num, by norm_num,
    by rw [ZMod.card 6, hsqrt, card_zmod6_even]; norm_num,
    by rw [ZMod.card 6, hsqrt, card_zmod6_even]; norm_num, ?_⟩
  exact card_popularSumset_ge_of_maxCardProperAddSubgroup hH_proper hH_max
    {0, 2, 4} {0, 2, 4} (by norm_num) (by norm_num)
    (by rw [ZMod.card 6, hsqrt, card_zmod6_even]; norm_num)
    (by rw [ZMod.card 6, hsqrt, card_zmod6_even]; norm_num)

private lemma zmod6_mem_of_one_mem {K : AddSubgroup (ZMod 6)} (h1 : (1 : ZMod 6) ∈ K) (x : ZMod 6) :
    x ∈ K := by
  have h2 : (2 : ZMod 6) ∈ K := by
    have := K.add_mem h1 h1
    rwa [show (1 : ZMod 6) + 1 = 2 by decide] at this
  have h3 : (3 : ZMod 6) ∈ K := by
    have := K.add_mem h2 h1
    rwa [show (2 : ZMod 6) + 1 = 3 by decide] at this
  have h4 : (4 : ZMod 6) ∈ K := by
    have := K.add_mem h3 h1
    rwa [show (3 : ZMod 6) + 1 = 4 by decide] at this
  have h5 : (5 : ZMod 6) ∈ K := by
    have := K.add_mem h4 h1
    rwa [show (4 : ZMod 6) + 1 = 5 by decide] at this
  fin_cases x
  · exact K.zero_mem
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

private lemma addConvolution_even_zmod6 (x : ZMod 6) :
    ({0, 2, 4} : Finset (ZMod 6)).addConvolution {0, 2, 4} x =
      if x ∈ ({0, 2, 4} : Finset (ZMod 6)) then 3 else 0 := by
  rw [← Finset.card_add_eq]
  fin_cases x <;> decide

/-- Counterexample in `ZMod 6` showing that Theorem 12 requires a
proper subgroup of maximum cardinality rather than an arbitrary inclusion-maximal proper subgroup
(`IsCoatom H`): `H = {0, 3}` is a coatom of cardinality `2`, and for `A = B = {0, 2, 4}` and
`ε = 1 / 400`, `#(popularSumset A B ε) = 3 < 3.1 = min 6 (#A + #B - |H|) - 3 * √ε * 6`. -/
theorem exists_card_popularSumset_zmod6_coatom_counterexample :
    ∃ (H : AddSubgroup (ZMod 6)) (A B : Finset (ZMod 6)) (ε : ℝ),
      IsCoatom H ∧ 0 < ε ∧ ε < 1 ∧
      Real.sqrt ε * (Fintype.card (ZMod 6) : ℝ) < (#A : ℝ) ∧
      Real.sqrt ε * (Fintype.card (ZMod 6) : ℝ) < (#B : ℝ) ∧
      (#(popularSumset A B ε) : ℝ) <
        min (Fintype.card (ZMod 6) : ℝ) ((#A : ℝ) + (#B : ℝ) - (Nat.card H : ℝ)) -
          3 * Real.sqrt ε * (Fintype.card (ZMod 6) : ℝ) := by
  let H : AddSubgroup (ZMod 6) :=
    { carrier := {x : ZMod 6 | x = 0 ∨ x = 3}
      zero_mem' := by decide, add_mem' := by decide, neg_mem' := by decide }
  have hH_proper : H < ⊤ := by
    rw [lt_top_iff_ne_top]; intro htop
    have h1 : (1 : ZMod 6) ∈ H := by rw [htop]; exact trivial
    change (1 : ZMod 6) = 0 ∨ (1 : ZMod 6) = 3 at h1; revert h1; decide
  have hH_coatom : IsCoatom H := by
    refine ⟨ne_of_lt hH_proper, fun K hHK ↦ ?_⟩
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, hyK, hyH⟩ := IsConcreteLE.exists_of_lt hHK
    change ¬ (y = 0 ∨ y = 3) at hyH
    have h3 : (3 : ZMod 6) ∈ K := hHK.le (Or.inr rfl)
    have h1 : (1 : ZMod 6) ∈ K := by
      fin_cases y
      · exfalso; exact hyH (Or.inl rfl)
      · exact hyK
      · have h5 : (5 : ZMod 6) ∈ K := by convert K.add_mem hyK h3 using 1; decide
        convert K.neg_mem h5 using 1; decide
      · exfalso; exact hyH (Or.inr rfl)
      · convert K.add_mem hyK h3 using 1; decide
      · convert K.neg_mem hyK using 1; decide
    exact zmod6_mem_of_one_mem h1 x
  have hH_card : Nat.card H = 2 := by
    let eqv : ({0, 3} : Finset (ZMod 6)) ≃ H :=
      { toFun := fun x ↦ ⟨x.1, by
          have hx := x.2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          exact hx⟩
        invFun := fun y ↦ ⟨y.1, by
          have hy : y.1 = 0 ∨ y.1 = 3 := y.2
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact hy⟩
        left_inv := fun _ ↦ by ext; rfl
        right_inv := fun _ ↦ by ext; rfl }
    rw [← Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_coe]; decide
  have hsqrt : Real.sqrt (1 / 400 : ℝ) = 1 / 20 := by
    rw [show (1 / 400 : ℝ) = (1 / 20) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpop : popularSumset ({0, 2, 4} : Finset (ZMod 6)) ({0, 2, 4} : Finset (ZMod 6))
      (1 / 400) = {0, 2, 4} := by
    ext x
    rw [mem_popularSumset_iff, ZMod.card 6, addConvolution_even_zmod6]
    split_ifs with h
    · exact ⟨fun _ ↦ h, fun _ ↦ by norm_num⟩
    · exact ⟨fun h' ↦ by norm_num at h', fun h' ↦ absurd h' h⟩
  refine ⟨H, {0, 2, 4}, {0, 2, 4}, 1 / 400, hH_coatom, by norm_num, by norm_num,
    by rw [ZMod.card 6, hsqrt, card_zmod6_even]; norm_num,
    by rw [ZMod.card 6, hsqrt, card_zmod6_even]; norm_num, ?_⟩
  rw [hpop, card_zmod6_even, hH_card, ZMod.card 6, hsqrt]
  norm_num

/-- **Disjoint popular-sumset triple cardinality bound** (Section 6, Remark 4 /
`\label{r:wa_wb_wc}`): in any finite additive abelian group `G` with `1 < Fintype.card G`, if
subsets `W_a, W_b, W_c ⊆ G` satisfy `W_a.Nonempty`, `Real.sqrt δ * Fintype.card G < #W_b`,
`Real.sqrt δ * Fintype.card G < #W_c`, and `Disjoint W_a (popularSumset W_b W_c δ)` for some
`δ ∈ (0, 1)`, then
`(#W_a : ℝ) + (#W_b : ℝ) + (#W_c : ℝ) ≤ (3 / 2 + 3 * Real.sqrt δ) * (Fintype.card G : ℝ)`. -/
theorem card_add_card_add_card_le_of_disjoint_popularSumset {G : Type*} [AddCommGroup G]
    [Fintype G] (hG : 1 < Fintype.card G) (W_a W_b W_c : Finset G)
    (hWa : W_a.Nonempty) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hWb : Real.sqrt δ * (Fintype.card G : ℝ) < (#W_b : ℝ))
    (hWc : Real.sqrt δ * (Fintype.card G : ℝ) < (#W_c : ℝ))
    (hdisj : Disjoint W_a (popularSumset W_b W_c δ)) :
    (#W_a : ℝ) + (#W_b : ℝ) + (#W_c : ℝ) ≤
      (3 / 2 + 3 * Real.sqrt δ) * (Fintype.card G : ℝ) := by
  classical
  set N : ℝ := (Fintype.card G : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨H, hH_coatom, hH_max, hH_two⟩ := exists_isCoatom_addSubgroup_two_mul_card_le G hG
  have hH_proper : H < ⊤ := lt_top_iff_ne_top.mpr hH_coatom.1
  have hH_half : (Nat.card H : ℝ) ≤ N / 2 := by
    have h1 : (2 * Nat.card H : ℝ) ≤ N := by dsimp [N]; exact_mod_cast hH_two
    linarith
  have hWa_le : (#W_a : ℝ) ≤ N - (#(popularSumset W_b W_c δ) : ℝ) := by
    have hcard : #W_a ≤ Fintype.card G - #(popularSumset W_b W_c δ) := by
      rw [← card_sdiff_popularSumset]
      exact card_le_card (Finset.subset_sdiff.mpr ⟨subset_univ W_a, hdisj⟩)
    have hreal : (#W_a : ℝ) ≤ ((Fintype.card G - #(popularSumset W_b W_c δ) : ℕ) : ℝ) := by
      exact_mod_cast hcard
    rwa [Nat.cast_sub (card_le_univ _)] at hreal
  have hgp := card_popularSumset_ge_of_maxCardProperAddSubgroup hH_proper hH_max
    W_b W_c hδ0 hδ1 hWb hWc
  change min N ((#W_b : ℝ) + (#W_c : ℝ) - (Nat.card H : ℝ)) - 3 * Real.sqrt δ * N ≤
    (#(popularSumset W_b W_c δ) : ℝ) at hgp
  by_cases hbranch : (#W_b : ℝ) + (#W_c : ℝ) - (Nat.card H : ℝ) ≤ N
  · rw [min_eq_right hbranch] at hgp
    linarith [show (3 / 2 + 3 * Real.sqrt δ) * N = N + N / 2 + 3 * Real.sqrt δ * N by ring]
  · push Not at hbranch
    rw [min_eq_left hbranch.le] at hgp
    by_cases hδ_half : 1 / 2 ≤ δ
    · have hsqrt_gt : 1 / 2 < Real.sqrt δ := by
        calc (1 / 2 : ℝ) ≤ δ := hδ_half
          _ = Real.sqrt (δ ^ 2) := (Real.sqrt_sq hδ0.le).symm
          _ < Real.sqrt δ := Real.sqrt_lt_sqrt (sq_nonneg δ) (by nlinarith)
      have hWa_N : (#W_a : ℝ) ≤ N := by dsimp [N]; exact_mod_cast card_le_univ W_a
      have hWb_N : (#W_b : ℝ) ≤ N := by dsimp [N]; exact_mod_cast card_le_univ W_b
      have hWc_N : (#W_c : ℝ) ≤ N := by dsimp [N]; exact_mod_cast card_le_univ W_c
      nlinarith
    · push Not at hδ_half
      obtain ⟨a₀, ha₀⟩ := hWa
      have ha₀_not : a₀ ∉ popularSumset W_b W_c δ := Finset.disjoint_left.mp hdisj ha₀
      rw [mem_popularSumset_iff, not_le] at ha₀_not
      let W_c' : Finset G := W_c.image fun c ↦ a₀ - c
      have hconv_eq : W_b.addConvolution W_c a₀ = #(W_b ∩ W_c') := by
        rw [← card_add_eq]
        refine card_nbij' (fun p ↦ p.1) (fun b ↦ (b, a₀ - b))
          (fun p hp ↦ ?_) (fun b hb ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
        · rw [mem_coe, mem_filter, mem_product] at hp; rw [mem_coe, mem_inter, mem_image]
          exact ⟨hp.1.1, p.2, hp.1.2, by rw [← hp.2]; abel⟩
        · rw [mem_coe, mem_inter, mem_image] at hb; rw [mem_coe, mem_filter, mem_product]
          obtain ⟨hbB, c, hcC, hcb⟩ := hb
          exact ⟨⟨hbB, by dsimp; rwa [show a₀ - b = c by rw [← hcb]; abel]⟩, by dsimp; abel⟩
        · rw [mem_coe, mem_filter] at hp; ext
          · rfl
          · dsimp; rw [← hp.2]; abel
      have hWc'_card : #W_c' = #W_c := card_image_of_injective W_c sub_right_injective
      have hbc_sum : #W_b + #W_c ≤ Fintype.card G + W_b.addConvolution W_c a₀ := by
        rw [hconv_eq, ← hWc'_card, ← card_union_add_card_inter W_b W_c']
        exact Nat.add_le_add_right (card_le_univ _) _
      have hbc_real : (#W_b : ℝ) + (#W_c : ℝ) ≤ N + δ * N := by
        have h1 : (#W_b : ℝ) + (#W_c : ℝ) ≤ N + (W_b.addConvolution W_c a₀ : ℝ) := by
          dsimp [N]; exact_mod_cast hbc_sum
        change (W_b.addConvolution W_c a₀ : ℝ) < δ * N at ha₀_not; linarith
      have hδN : δ * N ≤ (1 / 2) * N := mul_le_mul_of_nonneg_right hδ_half.le hN_pos.le
      linarith [show (3 / 2 + 3 * Real.sqrt δ) * N = N + (1 / 2) * N + 3 * Real.sqrt δ * N by ring]

end GreenRuzsa

end Papers.arxiv_2012_13433
