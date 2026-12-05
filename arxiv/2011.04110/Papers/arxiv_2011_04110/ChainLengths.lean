module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro Mattarei, "Constituents of graded
   Lie algebras of maximal class and chain lengths of thin Lie algebras", arXiv:2011.04110 (v1),
   https://arxiv.org/abs/2011.04110v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_04110.ThinDiamonds

import Mathlib.Algebra.CharP.Defs

/-!
# Chain-Length Bounds and Exact Values Past the Second Diamond

Formalization of the post-theorem chain-length results in Section 4 (,
lines 810–855) of `Chain_lengths.tex` (`arXiv:2011.04110v1`)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_04110.secondDiamondChainLength_eq_pred_of_two_mul_sub_one_of_odd_char`:
  $h = p^e - 1$ when $k = 2p^e - 1$ and $p \neq 2$.
* `Papers.arxiv_2011_04110.secondDiamondChainLength_bounds_of_char_two`:
  $2^e - 1 \le h \le 2 \cdot 2^e$ when $k = 2^{e + 1} - 1$ ($e \ge 2$) in characteristic $2$.
* `Papers.arxiv_2011_04110.secondDiamondChainLength_bounds_of_prime_pow`:
  $(p^e - 1) / 2 \le h \le p^e$ when $k = p^e > 3$.
* `Papers.arxiv_2011_04110.secondDiamondChainLength_eq_two_of_eq_five`:
  $h = 2$ when $k = 5$ and $p \neq 2, 5$.

## Source correspondence

Formalizes Section 4 (, lines 810–855) of
`Chain_lengths.tex` (`arXiv:2011.04110v1`):

* Lines 818–830: `secondDiamondChainLength_eq_pred_of_two_mul_sub_one_of_odd_char`.
* Lines 833–834: `secondDiamondChainLength_bounds_of_char_two`.
* Line 839: `secondDiamondChainLength_bounds_of_prime_pow`.
* Lines 851–852: `secondDiamondChainLength_eq_two_of_eq_five`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_04110

private theorem prime_cast_ne_zero {F : Type*} [Field F] {p q : ℕ} [CharP F p]
    (hq : q.Prime) (hpq : p ≠ q) : (q : F) ≠ 0 := by
  intro h0
  have hdvd : p ∣ q := (CharP.cast_eq_zero_iff F p q).mp h0
  rcases CharP.char_is_prime_or_zero F p with hp | rfl
  · rcases (Nat.dvd_prime hq).mp hdvd with rfl | rfl
    · exact hp.ne_one rfl
    · exact hpq rfl
  · exact absurd hdvd (by omega)

/-- In odd characteristic $p > 0$, if $k = 2p^e - 1$ ($e \ge 1$), then $h = p^e - 1$. -/
theorem secondDiamondChainLength_eq_pred_of_two_mul_sub_one_of_odd_char {F L : Type*} [Field F]
    [LieRing L] [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hthin : IsThinLieAlgebra F ℒ)
    (hmet : IsQuotientLCSMetabelian F L (secondDiamondDegree F ℒ))
    {p : ℕ} [CharP F p] (hp_pos : 0 < p) (hp2 : p ≠ 2) {e : ℕ} (he : 1 ≤ e)
    (hk : secondDiamondDegree F ℒ = 2 * p ^ e - 1)
    {x y : L} (hbasis : IsStandardThinBasis F ℒ x y) :
    secondDiamondChainLength F (secondDiamondPredElem F ℒ x y) x y =
      ((p ^ e - 1 : ℕ) : WithTop ℕ) := by
  have hp_prime : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right (by omega)
  have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
  set q := p ^ e
  have hp_le_q : p ≤ q := Nat.le_self_pow (by omega : e ≠ 0) p
  have hq3 : 3 ≤ q := le_trans hp3 hp_le_q
  have hk3 : 3 < secondDiamondDegree F ℒ := by omega
  let v := secondDiamondPredElem F ℒ x y
  have hlow : ((q - 1 : ℕ) : WithTop ℕ) ≤ secondDiamondChainLength F v x y := by
    have hl := half_pred_secondDiamondDegree_le_chainLength hthin hmet hk3 hbasis
    rwa [hk, show (2 * q - 1 - 1) / 2 = q - 1 by omega] at hl
  have h2_ne : (2 : F) ≠ 0 := prime_cast_ne_zero Nat.prime_two hp2
  have hq0 : (q : F) = 0 := by
    simp only [q, Nat.cast_pow, CharP.cast_eq_zero F p, zero_pow (by omega : e ≠ 0)]
  have hqm1 : ((q - 1 : ℕ) : F) = -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, hq0, zero_sub]
  have hnot_gt_q : ¬ ((q : WithTop ℕ) < secondDiamondChainLength F v x y) := by
    intro hgt_q
    have hrec := secondDiamond_choose_rec hthin hmet hk3 hbasis (j := q - 1) (by omega)
      (by rw [show q - 1 + 1 = q by omega]; exact hgt_q)
    rw [show q - 1 + 1 = q by omega, hk, show (2 * q - 1 - 1) / 2 = q - 1 by omega] at hrec
    obtain ⟨hc1, hc2⟩ := choose_two_mul_prime_pow_sub_one_zmod hp_prime he
    let φ : ZMod p →+* F := ZMod.castHom (dvd_refl p) F
    have hc1F : (((2 * q - 1).choose (q - 1) : ℕ) : F) = 1 := by simpa [φ, q] using congrArg φ hc1
    have hc2F : (((2 * q - 1).choose q : ℕ) : F) = 1 := by simpa [φ, q] using congrArg φ hc2
    rw [hc2F, hc1F, hqm1, mul_one] at hrec
    have h20 : (2 : F) = 0 := by
      calc (2 : F) = (1 : F) - (-1 : F) := by ring
        _ = (1 : F) - (1 : F) := by rw [← hrec]
        _ = 0 := sub_self _
    exact h2_ne h20
  have hne_top := secondDiamondChainLength_ne_top hthin hmet hk3 hbasis
  obtain ⟨h, hh⟩ := WithTop.ne_top_iff_exists.mp hne_top
  rw [← hh] at hlow hnot_gt_q ⊢
  have hle_q : h ≤ q := Nat.le_of_not_lt (fun hlt ↦ hnot_gt_q (WithTop.coe_lt_coe.mpr hlt))
  have hge_qm1 : q - 1 ≤ h := WithTop.coe_le_coe.mp hlow
  rcases Nat.eq_or_lt_of_le hge_qm1 with h_eq | h_gt
  · exact congrArg Nat.cast h_eq.symm
  · exfalso
    have h_eq_q : h = q := by omega
    subst h
    obtain ⟨_, hvy_van, hvy_ne⟩ := secondDiamondChainLength_eq_coe_iff.mp hh.symm
    have hvy_all : ∀ i : ℕ, i < q - 1 → ⁅iterBracket F ⁅v, y⁆ x i, y⁆ = 0 := fun i hi ↦ by
      cases i with
      | zero =>
        rw [iterBracket_zero]
        exact bracket_bracket_secondDiamondPredElem_y_y hthin hmet hk3 hbasis
      | succ r => exact hvy_van (r + 1) (by omega) hi
    obtain ⟨c, hc⟩ := bracket_bracket_secondDiamondPredElem_x_x_mem_span hthin hmet hk3 hbasis
    have hyqy : ⁅iterBracket F y x (q - 1), y⁆ = 0 :=
      iterBracket_y_x_bracket_y_eq_zero_of_thin hthin hmet hbasis (q - 1) (by omega)
    have hjac0 : ⁅v, ⁅iterBracket F y x (q - 1), y⁆⁆ = 0 := by rw [hyqy, lie_zero]
    rw [leibniz_lie, ← lie_skew (iterBracket F y x (q - 1)) ⁅v, y⁆] at hjac0
    have hterm1 : ⁅v, iterBracket F y x (q - 1)⁆ = 0 := by
      rw [generalized_jacobi v y x (q - 1),
        show q - 1 + 1 = 2 + (q - 2) by omega, Finset.sum_range_add]
      have htail : ∑ i ∈ Finset.range (q - 2),
          ((-1 : F) ^ (2 + i) * ((q - 1).choose (2 + i) : F)) •
            iterBracket F ⁅iterBracket F v x (2 + i), y⁆ x (q - 1 - (2 + i)) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        dsimp only [v]
        rw [iterBracket_add, iterBracket_succ, iterBracket_succ, iterBracket_zero,
          hc, iterBracket_smul_left,
          show iterBracket F ⁅⁅secondDiamondPredElem F ℒ x y, y⁆, x⁆ x i =
            iterBracket F ⁅secondDiamondPredElem F ℒ x y, y⁆ x (i + 1) by
            rw [show i + 1 = 1 + i by omega, iterBracket_add, iterBracket_one],
          smul_lie, hvy_all (i + 1) (by omega), smul_zero, iterBracket_zero_left, smul_zero]
      have h01 : ∑ i ∈ Finset.range 2,
          ((-1 : F) ^ i * ((q - 1).choose i : F)) •
            iterBracket F ⁅iterBracket F v x i, y⁆ x (q - 1 - i) = 0 := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, iterBracket_zero,
          Nat.sub_zero, one_smul, pow_one, Nat.choose_one_right, iterBracket_one, hqm1]
        have hshift : iterBracket F ⁅⁅v, y⁆, x⁆ x (q - 1 - 1) = iterBracket F ⁅v, y⁆ x (q - 1) := by
          symm
          rw [show q - 1 = 1 + (q - 1 - 1) by omega, iterBracket_add, iterBracket_one]
          exact congrArg (iterBracket F ⁅⁅v, y⁆, x⁆ x) (by omega)
        rw [bracket_bracket_secondDiamondPredElem_x_y hthin hmet hk3 hbasis,
          hk, show (2 * q - 1 - 1) / 2 = q - 1 by omega, hqm1, iterBracket_smul_left, hshift,
          ← smul_assoc, smul_eq_mul]
        nth_rw 1 [← one_smul F (iterBracket F ⁅v, y⁆ x (q - 1))]
        rw [← add_smul]
        have hc0 : (1 : F) + -1 * -1 * -1 = 0 := by ring
        rw [hc0, zero_smul]
      rw [h01, htail, add_zero]
    have hterm2 : ⁅⁅v, y⁆, iterBracket F y x (q - 1)⁆ = ⁅iterBracket F ⁅v, y⁆ x (q - 1), y⁆ := by
      rw [generalized_jacobi ⁅v, y⁆ y x (q - 1),
        show q - 1 + 1 = (q - 1) + 1 from rfl, Finset.sum_range_succ]
      have hprev : ∑ i ∈ Finset.range (q - 1),
          ((-1 : F) ^ i * ((q - 1).choose i : F)) •
            iterBracket F ⁅iterBracket F ⁅v, y⁆ x i, y⁆ x (q - 1 - i) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_range] at hi; rw [hvy_all i hi, iterBracket_zero_left, smul_zero]
      have hq_odd : Odd q := (hp_prime.odd_of_ne_two hp2).pow
      obtain ⟨r, hr⟩ := hq_odd
      have hpow1 : (-1 : F) ^ (q - 1) = 1 := Even.neg_one_pow ⟨r, by omega⟩
      rw [hprev, zero_add, hpow1, Nat.choose_self, Nat.cast_one, mul_one, one_smul,
        Nat.sub_self, iterBracket_zero]
    rw [hterm1, zero_lie, zero_add, hterm2, neg_eq_zero] at hjac0
    exact hvy_ne hjac0

/-- In characteristic $2$, if $k = 2^{e + 1} - 1$ ($e \ge 2$), then
$2^e - 1 \le h \le 2 \cdot 2^e$. -/
theorem secondDiamondChainLength_bounds_of_char_two {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hthin : IsThinLieAlgebra F ℒ)
    (hmet : IsQuotientLCSMetabelian F L (secondDiamondDegree F ℒ))
    {p : ℕ} [CharP F p] (hp2 : p = 2) {e : ℕ} (he : 2 ≤ e)
    (hk : secondDiamondDegree F ℒ = 2 ^ (e + 1) - 1)
    {x y : L} (hbasis : IsStandardThinBasis F ℒ x y) :
    ((2 ^ e - 1 : ℕ) : WithTop ℕ) ≤
        secondDiamondChainLength F (secondDiamondPredElem F ℒ x y) x y ∧
      secondDiamondChainLength F (secondDiamondPredElem F ℒ x y) x y ≤
        ((2 * 2 ^ e : ℕ) : WithTop ℕ) := by
  have hp_prime : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right (by omega)
  have h1 : 1 ≤ 2 ^ e := by
    have hq := pow_pos hp_prime.pos e
    rwa [hp2] at hq
  have hk3 : 3 < secondDiamondDegree F ℒ := by
    have h2e : 8 ≤ 2 ^ (e + 1) :=
      le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ he))
    rw [hk]; omega
  have hlow := half_pred_secondDiamondDegree_le_chainLength hthin hmet hk3 hbasis
  have hup := secondDiamondChainLength_le_succ hthin hmet hk3 hbasis
  have hhalf : (secondDiamondDegree F ℒ - 1) / 2 = 2 ^ e - 1 := by
    rw [hk, pow_succ']; omega
  have hsucc : secondDiamondDegree F ℒ + 1 = 2 * 2 ^ e := by
    rw [hk, pow_succ']; omega
  rw [hhalf] at hlow; rw [hsucc] at hup
  exact ⟨hlow, hup⟩

/-- When $k = p^e > 3$ in prime characteristic $p > 0$, we have
$(p^e - 1) / 2 \le h \le p^e$. -/
theorem secondDiamondChainLength_bounds_of_prime_pow {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hthin : IsThinLieAlgebra F ℒ)
    (hmet : IsQuotientLCSMetabelian F L (secondDiamondDegree F ℒ))
    {p : ℕ} [CharP F p] (hp_pos : 0 < p) {e : ℕ}
    (hk : secondDiamondDegree F ℒ = p ^ e) (hk3 : 3 < secondDiamondDegree F ℒ)
    {x y : L} (hbasis : IsStandardThinBasis F ℒ x y) :
    (((p ^ e - 1) / 2 : ℕ) : WithTop ℕ) ≤
        secondDiamondChainLength F (secondDiamondPredElem F ℒ x y) x y ∧
      secondDiamondChainLength F (secondDiamondPredElem F ℒ x y) x y ≤
        ((p ^ e : ℕ) : WithTop ℕ) := by
  have hp_prime : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right (by omega)
  have he1 : 1 ≤ e := by
    by_contra he0
    have he_eq : e = 0 := by omega
    subst he_eq; simp only [pow_zero] at hk
    have hlt := hp_prime.one_lt
    omega
  have hlow := half_pred_secondDiamondDegree_le_chainLength hthin hmet hk3 hbasis
  rw [hk] at hlow
  refine ⟨hlow, ?_⟩
  by_contra hnotle
  push Not at hnotle
  have hrec := secondDiamond_choose_rec hthin hmet hk3 hbasis (j := p ^ e - 1) (by omega)
    (by rw [show p ^ e - 1 + 1 = p ^ e by omega]; exact hnotle)
  rw [show p ^ e - 1 + 1 = p ^ e by omega, hk, Nat.choose_self, Nat.cast_one] at hrec
  rw [(Nat.choose_symm (by omega : p ^ e - 1 ≤ p ^ e)).symm,
    show p ^ e - (p ^ e - 1) = 1 by omega, Nat.choose_one_right,
    Nat.cast_pow, CharP.cast_eq_zero F p, zero_pow (by omega : e ≠ 0), mul_zero] at hrec
  exact one_ne_zero hrec

/-- When $k = 5$ and $p \neq 2, 5$, we have $h = 2$. -/
theorem secondDiamondChainLength_eq_two_of_eq_five {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hthin : IsThinLieAlgebra F ℒ)
    (hmet : IsQuotientLCSMetabelian F L (secondDiamondDegree F ℒ))
    {p : ℕ} [CharP F p] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hk : secondDiamondDegree F ℒ = 5)
    {x y : L} (hbasis : IsStandardThinBasis F ℒ x y) :
    secondDiamondChainLength F (secondDiamondPredElem F ℒ x y) x y = (2 : WithTop ℕ) := by
  have hk3 : 3 < secondDiamondDegree F ℒ := by omega
  let v := secondDiamondPredElem F ℒ x y
  have hlow : (2 : WithTop ℕ) ≤ secondDiamondChainLength F v x y := by
    have hl := half_pred_secondDiamondDegree_le_chainLength hthin hmet hk3 hbasis
    rwa [hk, show (5 - 1) / 2 = 2 by omega] at hl
  have h2_ne : (2 : F) ≠ 0 := prime_cast_ne_zero Nat.prime_two hp2
  have h5_ne : (5 : F) ≠ 0 := prime_cast_ne_zero (by decide) hp5
  have hnot_gt3 : ¬ ((3 : WithTop ℕ) < secondDiamondChainLength F v x y) := by
    intro hgt3
    have hrec := secondDiamond_choose_rec hthin hmet hk3 hbasis (j := 2) (by omega) hgt3
    rw [hk, show (5 - 1) / 2 = 2 by omega, show (5 : ℕ).choose 3 = 10 by decide,
      show (5 : ℕ).choose 2 = 10 by decide] at hrec
    have h10 : (10 : F) = 0 := by
      calc (10 : F) = ((2 : ℕ) : F) * ((10 : ℕ) : F) - ((10 : ℕ) : F) := by norm_num
        _ = ((10 : ℕ) : F) - ((10 : ℕ) : F) := by rw [← hrec]
        _ = 0 := sub_self _
    have h10' : (2 : F) * (5 : F) = 0 := by
      calc (2 : F) * (5 : F) = (10 : F) := by norm_num
        _ = 0 := h10
    exact mul_ne_zero h2_ne h5_ne h10'
  have hne_top := secondDiamondChainLength_ne_top hthin hmet hk3 hbasis
  obtain ⟨h, hh⟩ := WithTop.ne_top_iff_exists.mp hne_top
  rw [← hh] at hlow hnot_gt3 ⊢
  have hle3 : h ≤ 3 := Nat.le_of_not_lt (fun hlt ↦ hnot_gt3 (WithTop.coe_lt_coe.mpr hlt))
  have hge2 : 2 ≤ h := WithTop.coe_le_coe.mp hlow
  rcases Nat.eq_or_lt_of_le hge2 with h_eq | h_gt
  · exact congrArg Nat.cast h_eq.symm
  · exfalso
    have h_eq3 : h = 3 := by omega
    subst h
    obtain ⟨_, hvyxy0, hvyxxy_ne⟩ := secondDiamondChainLength_eq_coe_iff.mp hh.symm
    have hvyxy0' : ⁅⁅⁅v, y⁆, x⁆, y⁆ = 0 := by
      have h1 := hvyxy0 1 Nat.zero_lt_one (by decide)
      rwa [iterBracket_one] at h1
    have hvyxxy_ne' : ⁅⁅⁅⁅v, y⁆, x⁆, x⁆, y⁆ ≠ 0 := by
      rw [show 3 - 1 = 1 + 1 by omega, iterBracket_succ, iterBracket_one] at hvyxxy_ne
      exact hvyxxy_ne
    obtain ⟨c, hc⟩ := bracket_bracket_secondDiamondPredElem_x_x_mem_span hthin hmet hk3 hbasis
    have hyxxy0 : ⁅iterBracket F y x 2, y⁆ = 0 :=
      iterBracket_y_x_bracket_y_eq_zero_of_thin hthin hmet hbasis 2 (by omega)
    have hjac0 : ⁅v, ⁅iterBracket F y x 2, y⁆⁆ = 0 := by rw [hyxxy0, lie_zero]
    rw [leibniz_lie, ← lie_skew (iterBracket F y x 2) ⁅v, y⁆] at hjac0
    have hvxy_eq : ⁅⁅v, x⁆, y⁆ = (2 : F) • ⁅⁅v, y⁆, x⁆ := by
      have hd := bracket_bracket_secondDiamondPredElem_x_y hthin hmet hk3 hbasis
      rwa [hk, show (5 - 1) / 2 = 2 by omega] at hd
    have hterm1 : ⁅v, iterBracket F y x 2⁆ = (-3 : F) • ⁅⁅⁅v, y⁆, x⁆, x⁆ := by
      rw [generalized_jacobi v y x 2,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have hc0 : iterBracket F ⁅iterBracket F v x 0, y⁆ x (2 - 0) = ⁅⁅⁅v, y⁆, x⁆, x⁆ := by
        rw [iterBracket_zero, Nat.sub_zero, show (2 : ℕ) = 1 + 1 from rfl,
          iterBracket_succ, iterBracket_one]
      have hc1 : iterBracket F ⁅iterBracket F v x 1, y⁆ x (2 - 1) =
          (2 : F) • ⁅⁅⁅v, y⁆, x⁆, x⁆ := by
        rw [show (2 - 1 : ℕ) = 1 from rfl, iterBracket_one, iterBracket_one, hvxy_eq, smul_lie]
      have hc2 : iterBracket F ⁅iterBracket F v x 2, y⁆ x (2 - 2) = 0 := by
        dsimp only [v]
        rw [Nat.sub_self, iterBracket_zero, show (2 : ℕ) = 1 + 1 from rfl,
          iterBracket_succ, iterBracket_one, hc, smul_lie, hvyxy0', smul_zero]
      rw [hc0, hc1, hc2]
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_smul, pow_one,
        Nat.choose_one_right, Nat.cast_ofNat, Nat.choose_self, smul_zero, add_zero]
      module
    have hterm2 : ⁅⁅v, y⁆, iterBracket F y x 2⁆ = ⁅⁅⁅⁅v, y⁆, x⁆, x⁆, y⁆ := by
      rw [generalized_jacobi ⁅v, y⁆ y x 2,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have hd0 : iterBracket F ⁅iterBracket F ⁅v, y⁆ x 0, y⁆ x (2 - 0) = 0 := by
        rw [iterBracket_zero, bracket_bracket_secondDiamondPredElem_y_y hthin hmet hk3 hbasis,
          iterBracket_zero_left]
      have hd1 : iterBracket F ⁅iterBracket F ⁅v, y⁆ x 1, y⁆ x (2 - 1) = 0 := by
        rw [show (2 - 1 : ℕ) = 1 from rfl, iterBracket_one, iterBracket_one, hvyxy0', zero_lie]
      have hd2 : iterBracket F ⁅iterBracket F ⁅v, y⁆ x 2, y⁆ x (2 - 2) =
          ⁅⁅⁅⁅v, y⁆, x⁆, x⁆, y⁆ := by
        rw [Nat.sub_self, iterBracket_zero, show (2 : ℕ) = 1 + 1 from rfl,
          iterBracket_succ, iterBracket_one]
      rw [hd0, hd1, hd2]
      simp only [Nat.choose_self, Nat.cast_one, mul_one, smul_zero, add_zero, zero_add]
      have hpow2 : (-1 : F) ^ (2 : ℕ) = 1 := by norm_num
      rw [hpow2, one_smul]
    rw [hterm1, hterm2, smul_lie] at hjac0
    have h4_term : (-4 : F) • ⁅⁅⁅⁅v, y⁆, x⁆, x⁆, y⁆ = 0 := by
      calc (-4 : F) • ⁅⁅⁅⁅v, y⁆, x⁆, x⁆, y⁆
          = (-3 : F) • ⁅⁅⁅⁅v, y⁆, x⁆, x⁆, y⁆ + -⁅⁅⁅⁅v, y⁆, x⁆, x⁆, y⁆ := by module
        _ = 0 := hjac0
    have hm4_ne : (-4 : F) ≠ 0 := by
      rw [neg_ne_zero]
      have h4_eq : (4 : F) = (2 : F) * (2 : F) := by norm_num
      rw [h4_eq]
      exact mul_ne_zero h2_ne h2_ne
    exact smul_ne_zero hm4_ne hvyxxy_ne' h4_term

end Papers.arxiv_2011_04110
