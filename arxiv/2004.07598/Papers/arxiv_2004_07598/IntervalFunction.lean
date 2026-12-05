module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, "A uniform set with fewer
   than expected arithmetic progressions of length 4", arXiv:2004.07598 (v2),
   https://arxiv.org/abs/2004.07598, DOI: https://doi.org/10.1007/s10474-020-01072-z. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_07598.CubeProjection
public import Papers.arxiv_2004_07598.Defs

/-!
# Interval-Function Construction with Negative 4-AP Expectation on `ZMod N`

This module constructs Gowers's $\pm 1$-valued interval-combination function `gowersF` on
$\mathbb{Z}_N = \mathbb{Z}/N\mathbb{Z}$ (`ZMod N`) by lifting the integer sign function
`gowersIntSign` from $\{1, \dots, 300\}$ to disjoint cyclic intervals of length
$t = \lfloor N / 1200 \rfloor$, from W. T. Gowers, *A uniform set with fewer than expected
arithmetic progressions of length 4* (`arXiv:2004.07598v2`):

1. **Block length and well-separated cyclic intervals**:
   `gowersBlockLen` ($t = N / 1200$) and `gowersBlock`
   ($I_k = \{(2k - 1)t + 1, \dots, 2kt\} \bmod N$ for $1 \le k \le 300$). For $N \ge 6000$, the
   intervals $I_1, \dots, I_{300}$ are pairwise disjoint, have cardinality $t \ge N / 1500$, lie
   inside $\{1, \dots, \lfloor N / 2 \rfloor\}$, and are pairwise non-adjacent ($x \in I_{k_1}
   \implies x + 1 \notin I_{k_2}$ for $k_1 \ne k_2$).
2. **Gowers's interval function and 64-interval decomposition**:
   `gowersF` ($F(x) = f(k)$ on $I_k$ and $0$ otherwise), taking values in $\{-1, 0, 1\}$,
   vanishing at $0$, decomposing explicitly into $64$ pairwise disjoint, pairwise non-adjacent
   cyclic intervals of length $t$ (`exists_gowersF_64_intervals`), and satisfying
   `isSignedIntervalComb_gowersF`.
3. **Exact 4-AP expectation and Corollary 2**:
   `intAP4Count` counts $4$-term arithmetic progressions $(r, r + \delta, r + 2\delta,
   r + 3\delta)$ in $\{1, \dots, t\}$ and satisfies $t^2 / 3 \le p$
   (`sq_div_three_le_intAP4Count`). The $4$-AP expectation of `gowersF` factors exactly
   as $\mathbb{E}_{x, d \in \mathbb{Z}_N} F(x) F(x + d) F(x + 2d) F(x + 3d) = (p / N^2) \cdot (-72)$
   (`expectAP4_gowersF_eq`), yielding the quantitative bound $\le -1 / 100000$
   (`expectAP4_gowersF_le`) and establishing
   `corollary2_exists_signed_interval_comb_ap4_neg`.

## Main declarations

* `gowersBlockLen`, `gowersBlock`: block length $t = \lfloor N / 1200 \rfloor$ and
  disjoint cyclic intervals $I_k = \{(2k - 1)t + 1, \dots, 2kt\}$ in `ZMod N`.
* `gowersBlock_disjoint`, `gowersBlock_not_adjacent`: pairwise disjointness and
  non-adjacency of the blocks $I_1, \dots, I_{300}$ for $N \ge 6000$.
* `gowersF`, `exists_gowersF_64_intervals`, `isSignedIntervalComb_gowersF`:
  the signed interval-combination function $F : \mathbb{Z}_N \to \{-1, 0, 1\}$ and its explicit
  $64$-interval decomposition.
* `intAP4Count`, `sq_div_three_le_intAP4Count`: count of $4$-term arithmetic progressions
  in $\{1, \dots, t\}$ and the lower bound $t^2 / 3 \le p$.
* `expectAP4_gowersF_eq`, `expectAP4_gowersF_le`: exact factorization of
  $\mathbb{E}_{x, d} F(x) F(x + d) F(x + 2d) F(x + 3d)$ and the quantitative upper bound
  $-1 / 100000$.
* `corollary2_exists_signed_interval_comb_ap4_neg`: existence of an absolute constant $c > 0$
  and $\pm 1$-combinations of disjoint intervals of length at least $N / 1500$ with $4$-AP
  expectation at most $-c$ for all sufficiently large $N$.

## Source correspondence

* `quadraticexample.tex` (`arXiv:2004.07598v2`):
  - Section 2, Corollary 2, lines 237–239 (block length $t$ and intervals $I_k$):
    `gowersBlockLen`, `gowersBlock`, `gowersBlock_disjoint`,
    `gowersBlock_not_adjacent`.
  - Section 2, Corollary 2, lines 260–265 ($4$-AP count $p \ge t^2 / 3$ in $\{1, \dots, t\}$):
    `intAP4Count`, `sq_div_three_le_intAP4Count`.
  - Section 2, Corollary 2, lines 267–275 (function $F$, exact factorization
    $\mathbb{E}_{x, d} F(x) F(x + d) F(x + 2d) F(x + 3d) = p N^{-2} (-72)$, and quantitative bound
    $-1 / 100000$):
    `gowersF`, `exists_gowersF_64_intervals`, `isSignedIntervalComb_gowersF`,
    `expectAP4_gowersF_eq`, `expectAP4_gowersF_le`.
  - Section 2, Corollary 2, lines 230–236:
    `corollary2_exists_signed_interval_comb_ap4_neg`.
-/

public section

open scoped BigOperators Finset

namespace Papers.arxiv_2004_07598

open ZMod

/-! ### Block Length and Disjoint Cyclic Intervals -/

section Blocks

/-- Block length $t = \lfloor N / 1200 \rfloor$ used to lift the integer sign function from
$\{1, \dots, 300\}$ to disjoint cyclic intervals in `ZMod N`. -/
def gowersBlockLen (N : ℕ) : ℕ :=
  N / 1200

/-- Definitional formula for `gowersBlockLen`. -/
theorem gowersBlockLen_def (N : ℕ) :
    gowersBlockLen N = N / 1200 := by
  rfl

/-- For `6000 ≤ N`, the block length `gowersBlockLen N` is at least `5`. -/
theorem five_le_gowersBlockLen {N : ℕ} (hN : 6000 ≤ N) :
    5 ≤ gowersBlockLen N := by
  rw [gowersBlockLen_def]; omega

/-- For `6000 ≤ N`, `gowersBlockLen N` is at least `N / 1500` as a real number. -/
theorem div_1500_le_gowersBlockLen {N : ℕ} (hN : 6000 ≤ N) :
    (N : ℝ) / 1500 ≤ (gowersBlockLen N : ℝ) := by
  have hreal : (N : ℝ) ≤ 1500 * (gowersBlockLen N : ℝ) := by
    exact_mod_cast (show N ≤ 1500 * gowersBlockLen N by rw [gowersBlockLen_def]; omega)
  linarith

/-- For every `N`, `gowersBlockLen N` is at most `N / 1200` as a real number. -/
theorem gowersBlockLen_le_div_1200 (N : ℕ) :
    (gowersBlockLen N : ℝ) ≤ (N : ℝ) / 1200 := by
  have hreal : 1200 * (gowersBlockLen N : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (show 1200 * gowersBlockLen N ≤ N by rw [gowersBlockLen_def]; omega)
  linarith

/-- The total span `600 * gowersBlockLen N` of the `300` intervals is at most `N / 2`. -/
theorem six_hundred_mul_gowersBlockLen_le_half (N : ℕ) :
    600 * gowersBlockLen N ≤ N / 2 := by
  rw [gowersBlockLen_def]; omega

/-- The $k$-th cyclic interval $I_k = \{(2k - 1)t + 1, \dots, 2kt\} \bmod N$ of length
$t = \lfloor N / 1200 \rfloor$ in `ZMod N`. -/
def gowersBlock (N : ℕ) (k : ℕ) : Finset (ZMod N) :=
  cyclicInterval (((2 * k - 1) * gowersBlockLen N + 1 : ℕ) : ZMod N) (gowersBlockLen N)

/-- Definitional formula for `gowersBlock`. -/
theorem gowersBlock_def (N : ℕ) (k : ℕ) :
    gowersBlock N k =
      cyclicInterval (((2 * k - 1) * gowersBlockLen N + 1 : ℕ) : ZMod N) (gowersBlockLen N) := by
  rfl

/-- Every block `gowersBlock N k` (`[NeZero N]`) is a cyclic interval in `ZMod N`. -/
theorem isCyclicInterval_gowersBlock {N : ℕ} [NeZero N] (k : ℕ) :
    IsCyclicInterval (gowersBlock N k) := by
  rw [gowersBlock_def]; exact isCyclicInterval_cyclicInterval _ _

/-- For `6000 ≤ N`, every block `gowersBlock N k` has exact cardinality
`gowersBlockLen N`. -/
theorem card_gowersBlock {N : ℕ} (hN : 6000 ≤ N) (k : ℕ) :
    #(gowersBlock N k) = gowersBlockLen N := by
  rw [gowersBlock_def]
  exact card_cyclicInterval _ (by rw [gowersBlockLen_def]; omega)

private lemma block_start_add_len {k t : ℕ} (hk : 1 ≤ k) :
    (2 * k - 1) * t + t = 2 * k * t := by
  have h : 2 * k - 1 + 1 = 2 * k := by omega
  calc (2 * k - 1) * t + t = (2 * k - 1 + 1) * t := by ring
    _ = 2 * k * t := by rw [h]

/-- Exact residue-value characterization of membership in `gowersBlock N k` for `6000 ≤ N`
and `1 ≤ k ≤ 300`: `x ∈ gowersBlock N k` if and only if
`(2 * k - 1) * t + 1 ≤ x.val ≤ 2 * k * t`. -/
theorem mem_gowersBlock_iff_val {N : ℕ} (hN : 6000 ≤ N) {k : ℕ} (hk1 : 1 ≤ k) (hk300 : k ≤ 300)
    (x : ZMod N) :
    x ∈ gowersBlock N k ↔
      (2 * k - 1) * gowersBlockLen N + 1 ≤ x.val ∧ x.val ≤ 2 * k * gowersBlockLen N := by
  have ht : 5 ≤ gowersBlockLen N := five_le_gowersBlockLen hN
  have hhalf : 600 * gowersBlockLen N ≤ N / 2 := six_hundred_mul_gowersBlockLen_le_half N
  have hle600 : 2 * k * gowersBlockLen N ≤ 600 * gowersBlockLen N :=
    Nat.mul_le_mul_right _ (by omega)
  have hspan := block_start_add_len (t := gowersBlockLen N) hk1
  have : NeZero N := ⟨by omega⟩
  rw [gowersBlock_def, mem_cyclicInterval_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [← Nat.cast_add, ZMod.val_natCast_of_lt (by omega)]; omega
  · rintro ⟨hlo, hhi⟩
    refine ⟨x.val - ((2 * k - 1) * gowersBlockLen N + 1), by omega, ?_⟩
    rw [← Nat.cast_add, show (2 * k - 1) * gowersBlockLen N + 1 +
      (x.val - ((2 * k - 1) * gowersBlockLen N + 1)) = x.val by omega, ZMod.natCast_zmod_val]

private lemma block_gap_of_lt {k₁ k₂ t : ℕ} (hlt : k₁ < k₂) :
    2 * k₁ * t + t ≤ (2 * k₂ - 1) * t := by
  calc 2 * k₁ * t + t = (2 * k₁ + 1) * t := by ring
    _ ≤ (2 * k₂ - 1) * t := Nat.mul_le_mul_right t (by omega)

/-- Distinct blocks `gowersBlock N k₁` and `gowersBlock N k₂` (`1 ≤ k₁, k₂ ≤ 300`) are
disjoint whenever `6000 ≤ N`. -/
theorem gowersBlock_disjoint {N : ℕ} (hN : 6000 ≤ N) {k₁ k₂ : ℕ}
    (hk₁1 : 1 ≤ k₁) (hk₁300 : k₁ ≤ 300) (hk₂1 : 1 ≤ k₂) (hk₂300 : k₂ ≤ 300) (hne : k₁ ≠ k₂) :
    Disjoint (gowersBlock N k₁) (gowersBlock N k₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_gowersBlock_iff_val hN hk₁1 hk₁300] at hx₁
  rw [mem_gowersBlock_iff_val hN hk₂1 hk₂300] at hx₂
  have ht : 5 ≤ gowersBlockLen N := five_le_gowersBlockLen hN
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := block_gap_of_lt (t := gowersBlockLen N) hlt; omega
  · have := block_gap_of_lt (t := gowersBlockLen N) hgt; omega

/-- Distinct blocks `gowersBlock N k₁` and `gowersBlock N k₂` (`1 ≤ k₁, k₂ ≤ 300`) are
separated by at least one residue mod `N`, so `x ∈ gowersBlock N k₁` implies
`x + 1 ∉ gowersBlock N k₂`. -/
theorem gowersBlock_not_adjacent {N : ℕ} (hN : 6000 ≤ N) {k₁ k₂ : ℕ}
    (hk₁1 : 1 ≤ k₁) (hk₁300 : k₁ ≤ 300) (hk₂1 : 1 ≤ k₂) (hk₂300 : k₂ ≤ 300) (hne : k₁ ≠ k₂)
    {x : ZMod N} (hx : x ∈ gowersBlock N k₁) :
    x + 1 ∉ gowersBlock N k₂ := by
  intro hx'
  rw [mem_gowersBlock_iff_val hN hk₁1 hk₁300] at hx
  rw [mem_gowersBlock_iff_val hN hk₂1 hk₂300] at hx'
  have ht : 5 ≤ gowersBlockLen N := five_le_gowersBlockLen hN
  have hhalf : 600 * gowersBlockLen N ≤ N / 2 := six_hundred_mul_gowersBlockLen_le_half N
  have hle600 : 2 * k₁ * gowersBlockLen N ≤ 600 * gowersBlockLen N :=
    Nat.mul_le_mul_right _ (by omega)
  have : NeZero N := ⟨by omega⟩
  have hx1_val : (x + 1).val = x.val + 1 := by
    calc (x + 1).val = (((x.val + 1 : ℕ) : ZMod N)).val := by
          rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
      _ = x.val + 1 := ZMod.val_natCast_of_lt (by omega)
  rw [hx1_val] at hx'
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := block_gap_of_lt (t := gowersBlockLen N) hlt; omega
  · have := block_gap_of_lt (t := gowersBlockLen N) hgt; omega

end Blocks

/-! ### Gowers's Interval Function and 64-Interval Decomposition -/

section IntervalFunction

/-- Gowers's $\{-1, 0, 1\}$-valued interval-combination function on `ZMod N`, equal to
`gowersIntSign k` on each block `gowersBlock N k` ($1 \le k \le 300$) and `0` outside
their union. -/
noncomputable def gowersF (N : ℕ) (x : ZMod N) : ℝ :=
  ∑ k ∈ Finset.Icc (1 : ℕ) 300,
    (gowersIntSign (k : ℤ) : ℝ) * ((gowersBlock N k : Set (ZMod N)).indicator 1 x)

/-- Definitional formula for `gowersF`. -/
theorem gowersF_def (N : ℕ) (x : ZMod N) :
    gowersF N x =
      ∑ k ∈ Finset.Icc (1 : ℕ) 300,
        (gowersIntSign (k : ℤ) : ℝ) * ((gowersBlock N k : Set (ZMod N)).indicator 1 x) := by
  rfl

/-- On each block `gowersBlock N k` ($1 \le k \le 300$, $N \ge 6000$), `gowersF N`
evaluates to `gowersIntSign k`. -/
theorem gowersF_apply_of_mem_block {N : ℕ} (hN : 6000 ≤ N) {k : ℕ}
    (hk1 : 1 ≤ k) (hk300 : k ≤ 300) {x : ZMod N} (hx : x ∈ gowersBlock N k) :
    gowersF N x = (gowersIntSign (k : ℤ) : ℝ) := by
  rw [gowersF_def, Finset.sum_eq_single k]
  · have hmem : x ∈ (gowersBlock N k : Set (ZMod N)) := hx; simp [hmem]
  · intro j hj hne
    rw [Finset.mem_Icc] at hj
    have hnot : x ∉ (gowersBlock N j : Set (ZMod N)) :=
      Finset.disjoint_left.mp (gowersBlock_disjoint hN hk1 hk300 hj.1 hj.2 hne.symm) hx
    simp [hnot]
  · exact fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨hk1, hk300⟩) hnot

/-- Outside the union of the blocks `gowersBlock N k` ($1 \le k \le 300$), `gowersF N`
vanishes identically. -/
theorem gowersF_eq_zero_of_notMem_blocks {N : ℕ} {x : ZMod N}
    (hx : ∀ k ∈ Finset.Icc (1 : ℕ) 300, x ∉ gowersBlock N k) :
    gowersF N x = 0 := by
  rw [gowersF_def]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hnot : x ∉ (gowersBlock N k : Set (ZMod N)) := hx k hk; simp [hnot]

/-- For `6000 ≤ N`, `gowersF N 0 = 0`. -/
theorem gowersF_zero_at_zero {N : ℕ} (hN : 6000 ≤ N) :
    gowersF N 0 = 0 := by
  refine gowersF_eq_zero_of_notMem_blocks fun k hk hmem ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [mem_gowersBlock_iff_val hN hk.1 hk.2, ZMod.val_zero] at hmem; omega

/-- For `6000 ≤ N`, `gowersF N` takes values in `{-1, 0, 1}` everywhere. -/
theorem gowersF_mem_signs {N : ℕ} (hN : 6000 ≤ N) (x : ZMod N) :
    gowersF N x ∈ ({-1, 0, 1} : Set ℝ) := by
  by_cases hex : ∃ k ∈ Finset.Icc (1 : ℕ) 300, x ∈ gowersBlock N k
  · rcases hex with ⟨k, hk, hmem⟩
    rw [Finset.mem_Icc] at hk
    rw [gowersF_apply_of_mem_block hN hk.1 hk.2 hmem]
    have hs := gowersIntSign_mem_signs (k : ℤ)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs ⊢
    rcases hs with h | h | h <;> simp [h]
  · push Not at hex; rw [gowersF_eq_zero_of_notMem_blocks hex]; simp

/-- Explicit $64$-interval decomposition of `gowersF N` for `6000 ≤ N`: `64` pairwise disjoint,
pairwise non-adjacent cyclic intervals of exact cardinality `gowersBlockLen N` with $\pm 1$
signs summing pointwise to `gowersF N`. -/
theorem exists_gowersF_64_intervals {N : ℕ} [NeZero N] (hN : 6000 ≤ N) :
    ∃ (I : Fin 64 → Finset (ZMod N)) (ε : Fin 64 → ℝ),
      Pairwise (fun i j ↦ Disjoint (I i) (I j)) ∧
      (∀ i, IsCyclicInterval (I i)) ∧
      (∀ i, #(I i) = gowersBlockLen N) ∧
      (∀ i, ε i ∈ ({-1, 1} : Set ℝ)) ∧
      (∀ i j, i ≠ j → ∀ x ∈ I i, x + 1 ∉ I j) ∧
      (∀ x : ZMod N, gowersF N x = ∑ i : Fin 64, ε i * (I i : Set (ZMod N)).indicator 1 x) := by
  let S : Finset ℤ := (Finset.Icc (1 : ℤ) 300).filter (fun n ↦ gowersIntSign n ≠ 0)
  let e : S ≃ Fin 64 := S.equivFinOfCardEq card_gowersIntSign_support
  let idx : Fin 64 → ℕ := fun i ↦ (e.symm i).1.toNat
  have hidx_bounds : ∀ i : Fin 64, 1 ≤ idx i ∧ idx i ≤ 300 := fun i ↦ by
    have hm := (Finset.mem_filter.mp (e.symm i).2).1
    rw [Finset.mem_Icc] at hm; dsimp only [idx]; omega
  have hidx_coe : ∀ i : Fin 64, ((idx i : ℕ) : ℤ) = (e.symm i).1 := fun i ↦ by
    have hm := (Finset.mem_filter.mp (e.symm i).2).1
    rw [Finset.mem_Icc] at hm; exact Int.toNat_of_nonneg (by omega)
  have hidx_inj : Function.Injective idx := fun i j hij ↦
    e.symm.injective (Subtype.ext (by rw [← hidx_coe i, ← hidx_coe j, hij]))
  refine ⟨fun i ↦ gowersBlock N (idx i), fun i ↦ (gowersIntSign (e.symm i).1 : ℝ),
    fun i j hij ↦ gowersBlock_disjoint hN (hidx_bounds i).1 (hidx_bounds i).2
      (hidx_bounds j).1 (hidx_bounds j).2 (fun h ↦ hij (hidx_inj h)),
    fun i ↦ isCyclicInterval_gowersBlock (idx i),
    fun i ↦ card_gowersBlock hN (idx i), ?_,
    fun i j hij _ hx ↦ gowersBlock_not_adjacent hN (hidx_bounds i).1 (hidx_bounds i).2
      (hidx_bounds j).1 (hidx_bounds j).2 (fun h ↦ hij (hidx_inj h)) hx, ?_⟩
  · intro i
    have hne : gowersIntSign (e.symm i).1 ≠ 0 := (Finset.mem_filter.mp (e.symm i).2).2
    have hs := gowersIntSign_mem_signs (e.symm i).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs ⊢
    rcases hs with h | h | h
    · left; exact_mod_cast h
    · exact absurd h hne
    · right; exact_mod_cast h
  · intro x; rw [gowersF_def]
    let S_nat : Finset ℕ :=
      (Finset.Icc (1 : ℕ) 300).filter (fun k ↦ gowersIntSign (k : ℤ) ≠ 0)
    have hfilt :
        ∑ k ∈ Finset.Icc (1 : ℕ) 300,
          (gowersIntSign (k : ℤ) : ℝ) * ((gowersBlock N k : Set (ZMod N)).indicator 1 x) =
        ∑ k ∈ S_nat,
          (gowersIntSign (k : ℤ) : ℝ) * ((gowersBlock N k : Set (ZMod N)).indicator 1 x) := by
      have hsub : S_nat ⊆ Finset.Icc (1 : ℕ) 300 := Finset.filter_subset _ _
      rw [← Finset.sum_subset hsub]
      intro k hk hnot
      have h0 : gowersIntSign (k : ℤ) = 0 := by
        by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hk, hne⟩)
      simp [h0]
    rw [hfilt]
    refine (Finset.sum_nbij (fun i : Fin 64 ↦ idx i) ?_ (fun _ _ _ _ h ↦ hidx_inj h) ?_ ?_).symm
    · intro i _
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (hidx_bounds i), ?_⟩
      rw [hidx_coe i]; exact (Finset.mem_filter.mp (e.symm i).2).2
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk
      have hkS : (k : ℤ) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hk.2⟩
      refine ⟨e ⟨(k : ℤ), hkS⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      dsimp only [idx]; rw [Equiv.symm_apply_apply]; exact Int.toNat_natCast k
    · intro i _; rw [hidx_coe i]

/-- For `6000 ≤ N`, `gowersF N` is a $\pm 1$-combination of characteristic functions of at most
`64` disjoint cyclic intervals of length at least `N / 1500`. -/
theorem isSignedIntervalComb_gowersF {N : ℕ} [NeZero N] (hN : 6000 ≤ N) :
    IsSignedIntervalComb (gowersF N) 64 ((N : ℝ) / 1500) := by
  rw [isSignedIntervalComb_iff]
  rcases exists_gowersF_64_intervals hN with ⟨I, ε, hdisj, hint, hcard, hε, _, hsum⟩
  exact ⟨64, I, ε, le_rfl, hdisj, hint,
    fun i ↦ by rw [hcard i]; exact div_1500_le_gowersBlockLen hN, hε, hsum⟩

end IntervalFunction

/-! ### Integer 4-AP Count and Exact Expectation Formula -/

section AP4Evaluation

/-- Number of $4$-term arithmetic progressions $(r, r + \delta, r + 2\delta, r + 3\delta)$ inside
$\{1, \dots, t\}$ (allowing $\delta = 0$ and negative $\delta$). -/
def intAP4Count (t : ℕ) : ℕ :=
  ((Finset.Icc (1 : ℤ) (t : ℤ) ×ˢ Finset.Icc (-(t : ℤ)) (t : ℤ)).filter
    fun p ↦ p.1 + p.2 ∈ Finset.Icc (1 : ℤ) (t : ℤ) ∧
      p.1 + 2 * p.2 ∈ Finset.Icc (1 : ℤ) (t : ℤ) ∧
      p.1 + 3 * p.2 ∈ Finset.Icc (1 : ℤ) (t : ℤ)).card

/-- Definitional formula for `ZMod.intAP4Count`. -/
theorem intAP4Count_def (t : ℕ) :
    intAP4Count t =
      ((Finset.Icc (1 : ℤ) (t : ℤ) ×ˢ Finset.Icc (-(t : ℤ)) (t : ℤ)).filter
        fun p ↦ p.1 + p.2 ∈ Finset.Icc (1 : ℤ) (t : ℤ) ∧
          p.1 + 2 * p.2 ∈ Finset.Icc (1 : ℤ) (t : ℤ) ∧
          p.1 + 3 * p.2 ∈ Finset.Icc (1 : ℤ) (t : ℤ)).card := by
  rfl

private def intAP4Set (t : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (1 : ℤ) (t : ℤ) ×ˢ Finset.Icc (-(t : ℤ)) (t : ℤ)).filter
    fun p ↦ p.1 + p.2 ∈ Finset.Icc (1 : ℤ) (t : ℤ) ∧
      p.1 + 2 * p.2 ∈ Finset.Icc (1 : ℤ) (t : ℤ) ∧
      p.1 + 3 * p.2 ∈ Finset.Icc (1 : ℤ) (t : ℤ)

private lemma card_intAP4Set (t : ℕ) : (intAP4Set t).card = intAP4Count t := by rfl

private lemma intAP4Set_subset (t : ℕ) :
    intAP4Set t ⊆ Finset.Icc (1 : ℤ) (t : ℤ) ×ˢ Finset.Icc (-(t : ℤ)) (t : ℤ) :=
  Finset.filter_subset _ _

private lemma mem_intAP4Set_iff (t : ℕ) (p : ℤ × ℤ) :
    p ∈ intAP4Set t ↔
      1 ≤ p.1 ∧ p.1 ≤ (t : ℤ) ∧ 1 ≤ p.1 + 3 * p.2 ∧ p.1 + 3 * p.2 ≤ (t : ℤ) := by
  simp only [intAP4Set, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

/-- Lower bound $t^2 / 3 \le p$ on the number of $4$-term arithmetic progressions in
$\{1, \dots, t\}$. -/
theorem sq_div_three_le_intAP4Count (t : ℕ) :
    (t : ℝ) ^ 2 / 3 ≤ (intAP4Count t : ℝ) := by
  let S : Finset ℤ := Finset.Icc (1 : ℤ) (t : ℤ)
  let R (m : ℤ) : Finset ℤ := S.filter (fun a ↦ a % 3 = m)
  let pairs : Finset (ℤ × ℤ) := (S ×ˢ S).filter (fun q ↦ (q.2 - q.1) % 3 = 0)
  have hbij_card : pairs.card = intAP4Count t := by
    rw [← card_intAP4Set]
    refine Finset.card_bij (fun q _ ↦ (q.1, (q.2 - q.1) / 3)) ?_ ?_ ?_
    · intro q hq
      simp only [pairs, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
      rw [mem_intAP4Set_iff]; omega
    · intro q₁ hq₁ q₂ hq₂ heq
      rw [Finset.mem_filter] at hq₁ hq₂; simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.1 (by omega)
    · intro p hp
      rw [mem_intAP4Set_iff] at hp
      refine ⟨(p.1, p.1 + 3 * p.2), ?_, Prod.ext rfl (by omega)⟩
      simp only [pairs, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]; omega
  have hpart : S = R 0 ∪ (R 1 ∪ R 2) := by
    ext a; simp only [R, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ha; have hm : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
      rcases hm with h | h | h
      · exact Or.inl ⟨ha, h⟩
      · exact Or.inr (Or.inl ⟨ha, h⟩)
      · exact Or.inr (Or.inr ⟨ha, h⟩)
    · rintro (⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
  have hsum_c : (R 0).card + (R 1).card + (R 2).card = t := by
    have hd0 : Disjoint (R 0) (R 1 ∪ R 2) := Finset.disjoint_left.mpr fun a h0 h12 ↦ by
      simp only [R, Finset.mem_union, Finset.mem_filter] at h0 h12; omega
    have hd12 : Disjoint (R 1) (R 2) := Finset.disjoint_left.mpr fun a h1 h2 ↦ by
      simp only [R, Finset.mem_filter] at h1 h2; omega
    have hS : S.card = t := by simp only [S, Int.card_Icc]; omega
    rw [← hS, hpart, Finset.card_union_of_disjoint hd0, Finset.card_union_of_disjoint hd12,
      add_assoc]
  have hpairs_eq : pairs = (R 0 ×ˢ R 0) ∪ ((R 1 ×ˢ R 1) ∪ (R 2 ×ˢ R 2)) := by
    ext ⟨a, b⟩; simp only [pairs, R, Finset.mem_union, Finset.mem_product, Finset.mem_filter]
    constructor
    · rintro ⟨⟨ha, hb⟩, hmod⟩; have hm : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
      rcases hm with h | h | h
      · exact Or.inl ⟨⟨ha, h⟩, ⟨hb, by omega⟩⟩
      · exact Or.inr (Or.inl ⟨⟨ha, h⟩, ⟨hb, by omega⟩⟩)
      · exact Or.inr (Or.inr ⟨⟨ha, h⟩, ⟨hb, by omega⟩⟩)
    · rintro (⟨⟨ha, _⟩, ⟨hb, _⟩⟩ | ⟨⟨ha, _⟩, ⟨hb, _⟩⟩ | ⟨⟨ha, _⟩, ⟨hb, _⟩⟩) <;>
        exact ⟨⟨ha, hb⟩, by omega⟩
  have hpairs_card :
      pairs.card = (R 0).card * (R 0).card + (R 1).card * (R 1).card + (R 2).card * (R 2).card := by
    have hd0 : Disjoint (R 0 ×ˢ R 0) ((R 1 ×ˢ R 1) ∪ (R 2 ×ˢ R 2)) :=
      Finset.disjoint_left.mpr fun ⟨a, b⟩ h0 h12 ↦ by
        simp only [R, Finset.mem_union, Finset.mem_product, Finset.mem_filter] at h0 h12; omega
    have hd12 : Disjoint (R 1 ×ˢ R 1) (R 2 ×ˢ R 2) :=
      Finset.disjoint_left.mpr fun ⟨a, b⟩ h1 h2 ↦ by
        simp only [R, Finset.mem_product, Finset.mem_filter] at h1 h2; omega
    rw [hpairs_eq, Finset.card_union_of_disjoint hd0, Finset.card_union_of_disjoint hd12,
      Finset.card_product, Finset.card_product, Finset.card_product, add_assoc]
  have hc0 : ((R 0).card : ℝ) + ((R 1).card : ℝ) + ((R 2).card : ℝ) = (t : ℝ) := by
    exact_mod_cast hsum_c
  have hp_real :
      (intAP4Count t : ℝ) =
        ((R 0).card : ℝ) ^ 2 + ((R 1).card : ℝ) ^ 2 + ((R 2).card : ℝ) ^ 2 := by
    rw [← hbij_card, hpairs_card]; push_cast; ring
  rw [hp_real, ← hc0]
  nlinarith [sq_nonneg (((R 0).card : ℝ) - ((R 1).card : ℝ)),
    sq_nonneg (((R 1).card : ℝ) - ((R 2).card : ℝ)),
    sq_nonneg (((R 2).card : ℝ) - ((R 0).card : ℝ))]

private lemma mul_add_eq_zero_of_abs_lt {a m r : ℤ} (ha : 0 < a) (hr1 : -a < r) (hr2 : r < a)
    (h : a * m + r = 0) : m = 0 ∧ r = 0 := by
  have hm : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : m ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ m := by omega
      nlinarith
  exact ⟨hm, by rw [hm, mul_zero, zero_add] at h; exact h⟩

private lemma val_ap3_eq_zero {N : ℕ} [NeZero N] {x d : ZMod N}
    (hx1 : 1 ≤ x.val) (hx2 : x.val ≤ N / 2)
    (hxd1 : 1 ≤ (x + d).val) (hxd2 : (x + d).val ≤ N / 2)
    (hx2d1 : 1 ≤ (x + 2 * d).val) (hx2d2 : (x + 2 * d).val ≤ N / 2) :
    (x.val : ℤ) - 2 * ((x + d).val : ℤ) + ((x + 2 * d).val : ℤ) = 0 := by
  have hmod :
      ((((x.val : ℤ) - 2 * ((x + d).val : ℤ) + ((x + 2 * d).val : ℤ)) : ℤ) : ZMod N) = 0 := by
    push_cast; simp only [ZMod.natCast_zmod_val]; ring
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hmod
  rcases hmod with ⟨q, hq⟩
  have hNpos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast NeZero.pos N
  have hN2 : 2 * ((N / 2 : ℕ) : ℤ) ≤ (N : ℤ) := by omega
  have hzero := mul_add_eq_zero_of_abs_lt hNpos
    (r := -((x.val : ℤ) - 2 * ((x + d).val : ℤ) + ((x + 2 * d).val : ℤ)))
    (m := q) (by omega) (by omega) (by linarith)
  omega

private lemma block_coords_unique {t k₁ k₂ r₁ r₂ : ℤ} (ht : 0 < t)
    (hr₁1 : 1 ≤ r₁) (hr₁2 : r₁ ≤ t) (hr₂1 : 1 ≤ r₂) (hr₂2 : r₂ ≤ t)
    (heq : (2 * k₁ - 1) * t + r₁ = (2 * k₂ - 1) * t + r₂) : k₁ = k₂ ∧ r₁ = r₂ := by
  have h := mul_add_eq_zero_of_abs_lt (a := 2 * t) (m := k₁ - k₂) (r := r₁ - r₂)
    (by omega) (by omega) (by omega) (by linarith)
  omega

private lemma block_ap3_split {t k₀ k₁ k₂ r₀ r₁ r₂ : ℤ} (ht : 0 < t)
    (hr₀1 : 1 ≤ r₀) (hr₀2 : r₀ ≤ t) (hr₁1 : 1 ≤ r₁) (hr₁2 : r₁ ≤ t)
    (hr₂1 : 1 ≤ r₂) (hr₂2 : r₂ ≤ t)
    (heq : ((2 * k₀ - 1) * t + r₀) - 2 * ((2 * k₁ - 1) * t + r₁) +
      ((2 * k₂ - 1) * t + r₂) = 0) :
    k₀ - 2 * k₁ + k₂ = 0 ∧ r₀ - 2 * r₁ + r₂ = 0 :=
  mul_add_eq_zero_of_abs_lt (a := 2 * t) (m := k₀ - 2 * k₁ + k₂) (r := r₀ - 2 * r₁ + r₂)
    (by omega) (by omega) (by omega) (by linarith)

private lemma gowersF_of_int_formula {N : ℕ} (hN : 6000 ≤ N)
    {k r : ℤ} (hk1 : 1 ≤ k) (hk300 : k ≤ 300)
    (hr1 : 1 ≤ r) (hrt : r ≤ (gowersBlockLen N : ℤ)) :
    gowersF N (((2 * k - 1) * (gowersBlockLen N : ℤ) + r : ℤ) : ZMod N) =
      (gowersIntSign k : ℝ) := by
  have ht5 : 5 ≤ gowersBlockLen N := five_le_gowersBlockLen hN
  have hhalf : 600 * gowersBlockLen N ≤ N / 2 := six_hundred_mul_gowersBlockLen_le_half N
  have hk_nat : 1 ≤ k.toNat ∧ k.toNat ≤ 300 := by omega
  have hr_nat : 1 ≤ r.toNat ∧ r.toNat ≤ gowersBlockLen N := by omega
  have hspan :
      (2 * k.toNat - 1) * gowersBlockLen N + gowersBlockLen N = 2 * k.toNat * gowersBlockLen N :=
    block_start_add_len hk_nat.1
  let m : ℕ := (2 * k.toNat - 1) * gowersBlockLen N + r.toNat
  have hm_eq : (m : ℤ) = (2 * k - 1) * (gowersBlockLen N : ℤ) + r := by
    have h1 : 1 ≤ 2 * k.toNat := by omega
    dsimp only [m]; push_cast [h1]
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
  have hle600 : 2 * k.toNat * gowersBlockLen N ≤ 600 * gowersBlockLen N :=
    Nat.mul_le_mul_right _ (by omega)
  have hmem : (((2 * k - 1) * (gowersBlockLen N : ℤ) + r : ℤ) : ZMod N) ∈
      gowersBlock N k.toNat := by
    rw [mem_gowersBlock_iff_val hN hk_nat.1 hk_nat.2, ← hm_eq, Int.cast_natCast,
      ZMod.val_natCast_of_lt (by omega)]
    omega
  rw [gowersF_apply_of_mem_block hN hk_nat.1 hk_nat.2 hmem, Int.toNat_of_nonneg (by omega)]

private lemma sum_intAP4Set_gowersIntSign {M : ℕ} (hM : M = 300) :
    ∑ q ∈ intAP4Set M,
      (gowersIntSign q.1 : ℝ) * (gowersIntSign (q.1 + q.2) : ℝ) *
        (gowersIntSign (q.1 + 2 * q.2) : ℝ) * (gowersIntSign (q.1 + 3 * q.2) : ℝ) =
      -72 := by
  have hZ :
      ∑ q ∈ intAP4Set M,
        gowersIntSign q.1 * gowersIntSign (q.1 + q.2) *
          gowersIntSign (q.1 + 2 * q.2) * gowersIntSign (q.1 + 3 * q.2) = -72 := by
    rw [Finset.sum_subset (intAP4Set_subset M)]
    · rw [Finset.sum_product, hM]
      simpa only [Nat.cast_ofNat] using sum_ap4_gowersIntSign_eq
    · intro q hq hnot
      have hbad : ¬(1 ≤ q.1 + 3 * q.2 ∧ q.1 + 3 * q.2 ≤ 300) := by
        intro h
        rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hq
        exact hnot ((mem_intAP4Set_iff M q).mpr ⟨hq.1.1, hq.1.2, by omega, by omega⟩)
      simp [gowersIntSign_eq_zero_of_not_Icc hbad]
  have hR : ((∑ q ∈ intAP4Set M,
      gowersIntSign q.1 * gowersIntSign (q.1 + q.2) *
        gowersIntSign (q.1 + 2 * q.2) * gowersIntSign (q.1 + 3 * q.2) : ℤ) : ℝ) =
      ((-72 : ℤ) : ℝ) := congrArg (Int.cast : ℤ → ℝ) hZ
  simpa [Int.cast_sum, Int.cast_mul] using hR

private def blockAP4Map (N : ℕ) (qp : (ℤ × ℤ) × (ℤ × ℤ)) : ZMod N × ZMod N :=
  ((((2 * qp.1.1 - 1) * (gowersBlockLen N : ℤ) + qp.2.1 : ℤ) : ZMod N),
   (((2 * qp.1.2 * (gowersBlockLen N : ℤ) + qp.2.2 : ℤ) : ZMod N)))

private lemma blockAP4Map_term (N : ℕ) (qp : (ℤ × ℤ) × (ℤ × ℤ)) (j : ℤ) :
    (blockAP4Map N qp).1 + (j : ZMod N) * (blockAP4Map N qp).2 =
      (((2 * (qp.1.1 + j * qp.1.2) - 1) * (gowersBlockLen N : ℤ) +
        (qp.2.1 + j * qp.2.2) : ℤ) : ZMod N) := by
  dsimp only [blockAP4Map]; push_cast; ring

private lemma block_zmod_coords_unique {N : ℕ} (hN : 6000 ≤ N) {k₁ k₂ r₁ r₂ : ℤ}
    (hk₁1 : 1 ≤ k₁) (hk₁2 : k₁ ≤ 300) (hk₂1 : 1 ≤ k₂) (hk₂2 : k₂ ≤ 300)
    (hr₁1 : 1 ≤ r₁) (hr₁2 : r₁ ≤ (gowersBlockLen N : ℤ))
    (hr₂1 : 1 ≤ r₂) (hr₂2 : r₂ ≤ (gowersBlockLen N : ℤ))
    (hmod : (((2 * k₁ - 1) * (gowersBlockLen N : ℤ) + r₁ : ℤ) : ZMod N) =
      (((2 * k₂ - 1) * (gowersBlockLen N : ℤ) + r₂ : ℤ) : ZMod N)) :
    k₁ = k₂ ∧ r₁ = r₂ := by
  have ht5 : 5 ≤ gowersBlockLen N := five_le_gowersBlockLen hN
  have htZ : (5 : ℤ) ≤ (gowersBlockLen N : ℤ) := by exact_mod_cast ht5
  have hhalf : 600 * gowersBlockLen N ≤ N / 2 := six_hundred_mul_gowersBlockLen_le_half N
  have hdvd : (N : ℤ) ∣ (((2 * k₁ - 1) * (gowersBlockLen N : ℤ) + r₁) -
      ((2 * k₂ - 1) * (gowersBlockLen N : ℤ) + r₂)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]; exact sub_eq_zero.mpr hmod
  rcases hdvd with ⟨m, hm⟩
  have h1 : 1 ≤ (2 * k₁ - 1) * (gowersBlockLen N : ℤ) + r₁ ∧
      (2 * k₁ - 1) * (gowersBlockLen N : ℤ) + r₁ ≤ 600 * (gowersBlockLen N : ℤ) := by
    constructor <;> nlinarith
  have h2 : 1 ≤ (2 * k₂ - 1) * (gowersBlockLen N : ℤ) + r₂ ∧
      (2 * k₂ - 1) * (gowersBlockLen N : ℤ) + r₂ ≤ 600 * (gowersBlockLen N : ℤ) := by
    constructor <;> nlinarith
  have hdiff0 := mul_add_eq_zero_of_abs_lt (a := (N : ℤ)) (by omega)
    (m := m) (r := -(((2 * k₁ - 1) * (gowersBlockLen N : ℤ) + r₁) -
      ((2 * k₂ - 1) * (gowersBlockLen N : ℤ) + r₂)))
    (by omega) (by omega) (by linarith)
  exact block_coords_unique (by omega) hr₁1 hr₁2 hr₂1 hr₂2 (by linarith)

private lemma blockAP4Map_injOn {N M : ℕ} (hN : 6000 ≤ N) (hM : M = 300)
    {q q' p p' : ℤ × ℤ} (hq : q ∈ intAP4Set M) (hp : p ∈ intAP4Set (gowersBlockLen N))
    (hq' : q' ∈ intAP4Set M) (hp' : p' ∈ intAP4Set (gowersBlockLen N))
    (heq : blockAP4Map N (q, p) = blockAP4Map N (q', p')) : (q, p) = (q', p') := by
  have hqb := (mem_intAP4Set_iff M q).mp hq
  have hqb' := (mem_intAP4Set_iff M q').mp hq'
  have hpb := (mem_intAP4Set_iff (gowersBlockLen N) p).mp hp
  have hpb' := (mem_intAP4Set_iff (gowersBlockLen N) p').mp hp'
  have hfirst := block_zmod_coords_unique hN hqb.1 (by omega) hqb'.1 (by omega)
    hpb.1 hpb.2.1 hpb'.1 hpb'.2.1 (congrArg Prod.fst heq)
  have hsec_mod :
      ((((2 * (q.1 + q.2) - 1) * (gowersBlockLen N : ℤ) + (p.1 + p.2) : ℤ) : ZMod N)) =
      ((((2 * (q'.1 + q'.2) - 1) * (gowersBlockLen N : ℤ) + (p'.1 + p'.2) : ℤ) : ZMod N)) := by
    have ha := blockAP4Map_term N (q, p) 1
    have hb := blockAP4Map_term N (q', p') 1
    simp only [Int.cast_one, one_mul] at ha hb
    rw [← ha, ← hb, heq]
  have hsecond := block_zmod_coords_unique hN (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) hsec_mod
  have hq_eq : q = q' := Prod.ext hfirst.1 (by omega)
  have hp_eq : p = p' := Prod.ext hfirst.2 (by omega)
  exact Prod.ext hq_eq hp_eq

private lemma exists_block_of_gowersF_ne_zero {N : ℕ} {y : ZMod N}
    (hy : gowersF N y ≠ 0) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 300 ∧ y ∈ gowersBlock N k := by
  by_contra h; push Not at h
  exact hy (gowersF_eq_zero_of_notMem_blocks fun k hk ↦ by
    rw [Finset.mem_Icc] at hk; exact h k hk.1 hk.2)

private lemma block_offset_bounds {k t v : ℕ} (hk : 1 ≤ k)
    (hlo : (2 * k - 1) * t + 1 ≤ v) (hhi : v ≤ 2 * k * t) :
    1 ≤ (v : ℤ) - (2 * (k : ℤ) - 1) * (t : ℤ) ∧
    (v : ℤ) - (2 * (k : ℤ) - 1) * (t : ℤ) ≤ (t : ℤ) := by
  have hk2 : 1 ≤ 2 * k := by omega
  have hloZ : ((2 * k - 1 : ℕ) : ℤ) * (t : ℤ) + 1 ≤ (v : ℤ) := by exact_mod_cast hlo
  have hhiZ : (v : ℤ) ≤ 2 * (k : ℤ) * (t : ℤ) := by exact_mod_cast hhi
  rw [Nat.cast_sub hk2, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hloZ
  constructor <;> linarith

private lemma blockAP4Map_surj {N M : ℕ} [NeZero N] (hN : 6000 ≤ N) (hM : M = 300)
    (xd : ZMod N × ZMod N)
    (hne : gowersF N xd.1 * gowersF N (xd.1 + xd.2) *
      gowersF N (xd.1 + 2 * xd.2) * gowersF N (xd.1 + 3 * xd.2) ≠ 0) :
    ∃ qp ∈ intAP4Set M ×ˢ intAP4Set (gowersBlockLen N), blockAP4Map N qp = xd := by
  rcases xd with ⟨x, d⟩; dsimp only at hne
  have ht5 : 5 ≤ gowersBlockLen N := five_le_gowersBlockLen hN
  have hhalf : 600 * gowersBlockLen N ≤ N / 2 := six_hundred_mul_gowersBlockLen_le_half N
  rcases exists_block_of_gowersF_ne_zero (y := x) (fun h ↦ hne (by simp [h])) with
    ⟨k₀, hk₀1, hk₀2, hb₀⟩
  rcases exists_block_of_gowersF_ne_zero (y := x + d) (fun h ↦ hne (by simp [h])) with
    ⟨k₁, hk₁1, hk₁2, hb₁⟩
  rcases exists_block_of_gowersF_ne_zero (y := x + 2 * d) (fun h ↦ hne (by simp [h])) with
    ⟨k₂, hk₂1, hk₂2, hb₂⟩
  rcases exists_block_of_gowersF_ne_zero (y := x + 3 * d) (fun h ↦ hne (by simp [h])) with
    ⟨k₃, hk₃1, hk₃2, hb₃⟩
  rw [mem_gowersBlock_iff_val hN hk₀1 hk₀2] at hb₀
  rw [mem_gowersBlock_iff_val hN hk₁1 hk₁2] at hb₁
  rw [mem_gowersBlock_iff_val hN hk₂1 hk₂2] at hb₂
  rw [mem_gowersBlock_iff_val hN hk₃1 hk₃2] at hb₃
  have hle_half : ∀ {k v : ℕ}, k ≤ 300 → v ≤ 2 * k * gowersBlockLen N → v ≤ N / 2 :=
    fun hk hv ↦ le_trans hv (le_trans (Nat.mul_le_mul_right _ (by omega)) hhalf)
  have hap012 := val_ap3_eq_zero (x := x) (d := d) (by omega) (hle_half hk₀2 hb₀.2)
    (by omega) (hle_half hk₁2 hb₁.2) (by omega) (hle_half hk₂2 hb₂.2)
  have hshift2 : (x + d) + d = x + 2 * d := by ring
  have hshift3 : (x + d) + 2 * d = x + 3 * d := by ring
  have hap123 := val_ap3_eq_zero (x := x + d) (d := d) (by omega) (hle_half hk₁2 hb₁.2)
    (by rw [hshift2]; omega) (by rw [hshift2]; exact hle_half hk₂2 hb₂.2)
    (by rw [hshift3]; omega) (by rw [hshift3]; exact hle_half hk₃2 hb₃.2)
  rw [hshift2, hshift3] at hap123
  let r₀ : ℤ := (x.val : ℤ) - (2 * (k₀ : ℤ) - 1) * (gowersBlockLen N : ℤ)
  let r₁ : ℤ := ((x + d).val : ℤ) - (2 * (k₁ : ℤ) - 1) * (gowersBlockLen N : ℤ)
  let r₂ : ℤ := ((x + 2 * d).val : ℤ) - (2 * (k₂ : ℤ) - 1) * (gowersBlockLen N : ℤ)
  let r₃ : ℤ := ((x + 3 * d).val : ℤ) - (2 * (k₃ : ℤ) - 1) * (gowersBlockLen N : ℤ)
  have hr₀ : 1 ≤ r₀ ∧ r₀ ≤ (gowersBlockLen N : ℤ) := block_offset_bounds hk₀1 hb₀.1 hb₀.2
  have hr₁ : 1 ≤ r₁ ∧ r₁ ≤ (gowersBlockLen N : ℤ) := block_offset_bounds hk₁1 hb₁.1 hb₁.2
  have hr₂ : 1 ≤ r₂ ∧ r₂ ≤ (gowersBlockLen N : ℤ) := block_offset_bounds hk₂1 hb₂.1 hb₂.2
  have hr₃ : 1 ≤ r₃ ∧ r₃ ≤ (gowersBlockLen N : ℤ) := block_offset_bounds hk₃1 hb₃.1 hb₃.2
  have hs012 := block_ap3_split (t := (gowersBlockLen N : ℤ)) (k₀ := k₀) (k₁ := k₁) (k₂ := k₂)
    (r₀ := r₀) (r₁ := r₁) (r₂ := r₂) (by omega) hr₀.1 hr₀.2 hr₁.1 hr₁.2 hr₂.1 hr₂.2
    (by dsimp only [r₀, r₁, r₂]; linarith)
  have hs123 := block_ap3_split (t := (gowersBlockLen N : ℤ)) (k₀ := k₁) (k₁ := k₂) (k₂ := k₃)
    (r₀ := r₁) (r₁ := r₂) (r₂ := r₃) (by omega) hr₁.1 hr₁.2 hr₂.1 hr₂.2 hr₃.1 hr₃.2
    (by dsimp only [r₁, r₂, r₃]; linarith)
  refine ⟨(((k₀ : ℤ), (k₁ : ℤ) - (k₀ : ℤ)), (r₀, r₁ - r₀)), ?_, ?_⟩
  · rw [Finset.mem_product, mem_intAP4Set_iff, mem_intAP4Set_iff]; dsimp only
    have hr3_eq : r₀ + 3 * (r₁ - r₀) = r₃ := by linarith [hs012.2, hs123.2]
    rw [hr3_eq]; exact ⟨by omega, ⟨hr₀.1, hr₀.2, hr₃.1, hr₃.2⟩⟩
  · ext1
    · dsimp only [blockAP4Map, r₀]
      have hx : (2 * (k₀ : ℤ) - 1) * (gowersBlockLen N : ℤ) +
          ((x.val : ℤ) - (2 * (k₀ : ℤ) - 1) * (gowersBlockLen N : ℤ)) = (x.val : ℤ) := by ring
      rw [hx, Int.cast_natCast, ZMod.natCast_zmod_val]
    · dsimp only [blockAP4Map, r₀, r₁]
      have hd : 2 * ((k₁ : ℤ) - (k₀ : ℤ)) * (gowersBlockLen N : ℤ) +
          (((x + d).val : ℤ) - (2 * (k₁ : ℤ) - 1) * (gowersBlockLen N : ℤ) -
            ((x.val : ℤ) - (2 * (k₀ : ℤ) - 1) * (gowersBlockLen N : ℤ))) =
          ((x + d).val : ℤ) - (x.val : ℤ) := by ring
      rw [hd]; push_cast; simp only [ZMod.natCast_zmod_val, add_sub_cancel_left]

private lemma sum_ap4_gowersF_eq_aux {N M : ℕ} [NeZero N] (hN : 6000 ≤ N) (hM : M = 300) :
    ∑ x : ZMod N, ∑ d : ZMod N,
      gowersF N x * gowersF N (x + d) * gowersF N (x + 2 * d) * gowersF N (x + 3 * d) =
        (intAP4Count (gowersBlockLen N) : ℝ) * (-72) := by
  classical
  let S : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := intAP4Set M ×ˢ intAP4Set (gowersBlockLen N)
  rw [← Finset.sum_product']
  have hsub : S.image (blockAP4Map N) ⊆ (Finset.univ : Finset (ZMod N)) ×ˢ Finset.univ :=
    Finset.subset_univ _
  have hzero : ∀ xd ∈ (Finset.univ : Finset (ZMod N)) ×ˢ Finset.univ,
      xd ∉ S.image (blockAP4Map N) →
      gowersF N xd.1 * gowersF N (xd.1 + xd.2) *
        gowersF N (xd.1 + 2 * xd.2) * gowersF N (xd.1 + 3 * xd.2) = 0 := by
    intro xd _ hnot; by_contra hne
    rcases blockAP4Map_surj hN hM xd hne with ⟨qp, hqp, rfl⟩
    exact hnot (Finset.mem_image_of_mem _ hqp)
  have hinj : Set.InjOn (blockAP4Map N) (S : Set ((ℤ × ℤ) × (ℤ × ℤ))) := by
    intro ⟨q, p⟩ hqp ⟨q', p'⟩ hqp' heq
    rw [Finset.mem_coe, Finset.mem_product] at hqp hqp'
    exact blockAP4Map_injOn hN hM hqp.1 hqp.2 hqp'.1 hqp'.2 heq
  rw [← Finset.sum_subset hsub hzero, Finset.sum_image hinj]
  have hcongr :
      ∑ qp ∈ S,
        gowersF N (blockAP4Map N qp).1 *
          gowersF N ((blockAP4Map N qp).1 + (blockAP4Map N qp).2) *
          gowersF N ((blockAP4Map N qp).1 + 2 * (blockAP4Map N qp).2) *
          gowersF N ((blockAP4Map N qp).1 + 3 * (blockAP4Map N qp).2) =
      ∑ qp ∈ S,
        (gowersIntSign qp.1.1 : ℝ) * (gowersIntSign (qp.1.1 + qp.1.2) : ℝ) *
          (gowersIntSign (qp.1.1 + 2 * qp.1.2) : ℝ) *
          (gowersIntSign (qp.1.1 + 3 * qp.1.2) : ℝ) := by
    refine Finset.sum_congr rfl fun ⟨q, p⟩ hqp ↦ ?_
    rw [Finset.mem_product] at hqp
    have hq := (mem_intAP4Set_iff M q).mp hqp.1
    have hp := (mem_intAP4Set_iff (gowersBlockLen N) p).mp hqp.2
    have h0 : (blockAP4Map N (q, p)).1 =
        (((2 * q.1 - 1) * (gowersBlockLen N : ℤ) + p.1 : ℤ) : ZMod N) := rfl
    have h1 := blockAP4Map_term N (q, p) 1
    have h2 := blockAP4Map_term N (q, p) 2
    have h3 := blockAP4Map_term N (q, p) 3
    simp only [Int.cast_one, one_mul, Int.cast_ofNat] at h1 h2 h3
    rw [h1, h2, h3, h0,
      gowersF_of_int_formula hN hq.1 (by omega) hp.1 hp.2.1,
      gowersF_of_int_formula hN (by omega) (by omega) (by omega) (by omega),
      gowersF_of_int_formula hN (by omega) (by omega) (by omega) (by omega),
      gowersF_of_int_formula hN hq.2.2.1 (by omega) hp.2.2.1 hp.2.2.2]
  rw [hcongr]
  dsimp only [S]
  rw [Finset.sum_product]
  simp only [Finset.sum_const, nsmul_eq_mul, card_intAP4Set, ← Finset.mul_sum,
    sum_intAP4Set_gowersIntSign hM]

/-- Exact formula for the $4$-term arithmetic progression expectation of `gowersF N` for
`6000 ≤ N`:
$\mathbb{E}_{x, d \in \mathbb{Z}_N} F(x) F(x + d) F(x + 2d) F(x + 3d) = (p / N^2) \cdot (-72)$,
where $p = \mathrm{intAP4Count}(\lfloor N / 1200 \rfloor)$. -/
theorem expectAP4_gowersF_eq {N : ℕ} [NeZero N] (hN : 6000 ≤ N) :
    expectAP4 (gowersF N) =
      ((intAP4Count (gowersBlockLen N) : ℝ) / (N : ℝ) ^ 2) * (-72) := by
  rw [expectAP4_apply]
  simp only [Fintype.expect_eq_sum_div_card, ZMod.card, ← Finset.sum_div, div_div, ← sq]
  rw [sum_ap4_gowersF_eq_aux hN rfl, mul_div_right_comm]

/-- Quantitative upper bound `expectAP4 (gowersF N) ≤ -1 / 100000` for `6000 ≤ N`. -/
theorem expectAP4_gowersF_le {N : ℕ} [NeZero N] (hN : 6000 ≤ N) :
    expectAP4 (gowersF N) ≤ -(1 / 100000 : ℝ) := by
  rw [expectAP4_gowersF_eq hN]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show (0 : ℕ) < N by omega)
  have ht_ge : (N : ℝ) / 1500 ≤ (gowersBlockLen N : ℝ) := div_1500_le_gowersBlockLen hN
  have hp_ge : (gowersBlockLen N : ℝ) ^ 2 / 3 ≤ (intAP4Count (gowersBlockLen N) : ℝ) :=
    sq_div_three_le_intAP4Count (gowersBlockLen N)
  have hsq : ((N : ℝ) / 1500) ^ 2 ≤ (gowersBlockLen N : ℝ) ^ 2 := by nlinarith
  have hdiv : (1 : ℝ) / (3 * 1500 ^ 2) ≤ (intAP4Count (gowersBlockLen N) : ℝ) / (N : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos hN_pos)]
    nlinarith
  linarith

/-- There exist an absolute constant $c > 0$ and a threshold $N_0 \in \mathbb{N}$ such that for
every $N \ge N_0$ there is a function $F : \mathbb{Z}_N \to \{-1, 0, 1\}$ that is a
$\pm 1$-combination of characteristic functions of disjoint cyclic intervals of length at least
$N / 1500$ and satisfies
$\mathbb{E}_{x, d \in \mathbb{Z}_N} F(x) F(x + d) F(x + 2d) F(x + 3d) \le -c$. -/
theorem corollary2_exists_signed_interval_comb_ap4_neg :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      ∃ F : ZMod N → ℝ,
        (∀ x, F x ∈ ({-1, 0, 1} : Set ℝ)) ∧
        (∃ m : ℕ, IsSignedIntervalComb F m ((N : ℝ) / 1500)) ∧
        expectAP4 F ≤ -c :=
  ⟨1 / 100000, by norm_num, 6000, fun N _ hN ↦
    ⟨gowersF N, gowersF_mem_signs hN, ⟨64, isSignedIntervalComb_gowersF hN⟩,
      expectAP4_gowersF_le hN⟩⟩

end AP4Evaluation

/-! ### Block Separation and Short-Step Sign Persistence -/

section BlockSeparation

/-- For `6000 ≤ N` and `r ≤ 4`, any two blocks containing `x` and `x + r` must have the same
index `k₁ = k₂`, because distinct blocks are separated by at least `gowersBlockLen N ≥ 5`. -/
theorem gowersBlock_eq_of_add_nat_mem {N : ℕ} (hN : 6000 ≤ N) {k₁ k₂ r : ℕ}
    (hk₁1 : 1 ≤ k₁) (hk₁300 : k₁ ≤ 300) (hk₂1 : 1 ≤ k₂) (hk₂300 : k₂ ≤ 300) (hr : r ≤ 4)
    {x : ZMod N} (hx : x ∈ gowersBlock N k₁) (hxr : x + (r : ZMod N) ∈ gowersBlock N k₂) :
    k₁ = k₂ := by
  rw [mem_gowersBlock_iff_val hN hk₁1 hk₁300] at hx
  rw [mem_gowersBlock_iff_val hN hk₂1 hk₂300] at hxr
  have ht : 5 ≤ gowersBlockLen N := five_le_gowersBlockLen hN
  have hhalf : 600 * gowersBlockLen N ≤ N / 2 := six_hundred_mul_gowersBlockLen_le_half N
  have hle600 : 2 * k₁ * gowersBlockLen N ≤ 600 * gowersBlockLen N :=
    Nat.mul_le_mul_right _ (by omega)
  have : NeZero N := ⟨by omega⟩
  have hxr_val : (x + (r : ZMod N)).val = x.val + r := by
    calc
      (x + (r : ZMod N)).val = (((x.val + r : ℕ) : ZMod N)).val := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
      _ = x.val + r := ZMod.val_natCast_of_lt (by omega)
  rw [hxr_val] at hxr
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := block_gap_of_lt (t := gowersBlockLen N) hlt; omega
  · have := block_gap_of_lt (t := gowersBlockLen N) hgt; omega

/-- If `6000 ≤ N`, `r ≤ 4`, and both `gowersF N x` and `gowersF N (x + r)` are nonzero, then
they are equal (they lie in the same block `gowersBlock N k`). -/
theorem gowersF_eq_of_add_nat_ne_zero {N : ℕ} (hN : 6000 ≤ N) {r : ℕ} (hr : r ≤ 4)
    {x : ZMod N} (hx : gowersF N x ≠ 0) (hxr : gowersF N (x + (r : ZMod N)) ≠ 0) :
    gowersF N (x + (r : ZMod N)) = gowersF N x := by
  rcases exists_block_of_gowersF_ne_zero hx with ⟨k₁, hk₁1, hk₁300, hmem₁⟩
  rcases exists_block_of_gowersF_ne_zero hxr with ⟨k₂, hk₂1, hk₂300, hmem₂⟩
  have hk_eq : k₁ = k₂ :=
    gowersBlock_eq_of_add_nat_mem hN hk₁1 hk₁300 hk₂1 hk₂300 hr hmem₁ hmem₂
  subst hk_eq
  rw [gowersF_apply_of_mem_block hN hk₁1 hk₁300 hmem₂,
    gowersF_apply_of_mem_block hN hk₁1 hk₁300 hmem₁]

/-- Subtraction-shifted form of `gowersF_eq_of_add_nat_ne_zero`: for `6000 ≤ N` and `r ≤ 4`,
if `gowersF N (x - r) ≠ 0` and `gowersF N x ≠ 0`, then `gowersF N x = gowersF N (x - r)`. -/
theorem gowersF_eq_of_sub_nat_ne_zero {N : ℕ} (hN : 6000 ≤ N) {r : ℕ} (hr : r ≤ 4)
    {x : ZMod N} (hx : gowersF N x ≠ 0) (hxr : gowersF N (x - (r : ZMod N)) ≠ 0) :
    gowersF N x = gowersF N (x - (r : ZMod N)) := by
  have hx' : gowersF N ((x - (r : ZMod N)) + (r : ZMod N)) ≠ 0 := by
    simpa [sub_add_cancel] using hx
  simpa [sub_add_cancel] using gowersF_eq_of_add_nat_ne_zero hN hr hxr hx'

/-- Any cyclic interval `cyclicInterval a len` (`len ≤ N`) on which `gowersF N` is everywhere
nonzero lies inside a single block `gowersBlock N k`, and therefore has cardinality at most
`gowersBlockLen N`. -/
theorem card_cyclicInterval_le_gowersBlockLen_of_gowersF_ne_zero {N : ℕ} (hN : 6000 ≤ N)
    {a : ZMod N} {len : ℕ}
    (hne : ∀ j < len, gowersF N (a + (j : ZMod N)) ≠ 0) :
    #(cyclicInterval a len) ≤ gowersBlockLen N := by
  rcases Nat.eq_zero_or_pos len with rfl | hlen_pos
  · simp
  · rcases exists_block_of_gowersF_ne_zero (hne 0 hlen_pos) with ⟨k, hk1, hk300, hmem0⟩
    have hmem_step : ∀ j < len, a + (j : ZMod N) ∈ gowersBlock N k := by
      intro j hj
      induction j with
      | zero => simpa using hmem0
      | succ m ih =>
        have hm_mem : a + (m : ZMod N) ∈ gowersBlock N k := ih (Nat.lt_of_succ_lt hj)
        have hsucc_ne : gowersF N (a + ((m + 1 : ℕ) : ZMod N)) ≠ 0 := hne (m + 1) hj
        rcases exists_block_of_gowersF_ne_zero hsucc_ne with ⟨k', hk'1, hk'300, hmem_succ⟩
        have hadd : (a + (m : ZMod N)) + (1 : ℕ) = a + ((m + 1 : ℕ) : ZMod N) := by
          push_cast; ring
        have hk_eq := gowersBlock_eq_of_add_nat_mem hN hk1 hk300 hk'1 hk'300
          (r := 1) (by omega) hm_mem (hadd ▸ hmem_succ)
        rwa [hk_eq]
    have hsub : cyclicInterval a len ⊆ gowersBlock N k := by
      intro y hy
      rcases mem_cyclicInterval_iff.mp hy with ⟨j, hj, rfl⟩
      exact hmem_step j hj
    exact (Finset.card_le_card hsub).trans_eq (card_gowersBlock hN k)

end BlockSeparation

end Papers.arxiv_2004_07598

