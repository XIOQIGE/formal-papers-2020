module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir Dahari, Nati Linial, "Hyperpaths", arXiv:2011.09936 (arXiv:2011.09936v1),
https://arxiv.org/abs/2011.09936. Original paper copyright (c) 2020 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Papers.arxiv_2011_09936.Defs

/-!
# Face Counts, `1`-Dimensional Cycle Structure, and Preliminaries for `X_{d, n, c}`

Section 1 and Section 2 results for the algebraic simplicial complexes `X_{d, n, c}` of Dahari and
Linial (`arXiv:2011.09936v1`):

1. **Exact `d`-face counts**:
   - When `c ≠ -(d : ZMod n)` and `c ≠ 1`, `X_{d, n, c}` has `C(n - 1, d)` `d`-faces
     (`card_realizationCell_hyperpathComplex`).
   - When `c = 1` and `(1 : ZMod n) ≠ -(d : ZMod n)` (equivalently `¬ n ∣ d + 1`), `X_{d, n, 1}`
     satisfies `(d + 1) * |X_{d, n, 1}| = C(n - 1, d)` (`card_realizationCell_hyperpathComplex_one`
     and `card_realizationCell_hyperpathComplex_one_rat`).
   - When `n ∣ d + 1` (so `(1 : ZMod n) = -(d : ZMod n)`), e.g. `n = 3, d = 2, c = 1`,
     `X_{2, 3, 1}` has `1` `2`-face whereas `C(3 - 1, 2) / (2 + 1) = 1 / 3`
     (`claim_right_number_counterexample`).
2. **Codimension-one face degree bound & hyperpath equivalence**:
   - Every `(d - 1)`-face of `X_{d, n, c}` (`c ≠ 0`) lies in at most `d + 1` `d`-faces
     (`faceDegree_hyperpathComplex_le`), so for `c ≠ 0`, `X_{d, n, c}` is a hyperpath iff
     it is a hypertree (`isHyperpath_iff_isHypertree_hyperpathComplex`).
3. **One-dimensional cycle decomposition**:
   - Edges of `X_{1, n, c}` (`c ≠ 0, 1, -1`) are `{x, -c⁻¹ * x}` for `x ≠ 0`
     (`mem_hyperpathComplex_one_edge_iff`); vertex `0` is isolated
     (`faceDegree_zero_hyperpathComplex_one`), nonzero vertices have degree `2`
     (`faceDegree_ne_zero_hyperpathComplex_one`), multiplicative orbits under `-c⁻¹` have size
     `orderOf (-c⁻¹)` with `(n - 1) / orderOf (-c⁻¹)` orbits
     (`card_orbit_neg_inv_hyperpathComplex_one`, `num_orbits_neg_inv_hyperpathComplex_one`), and
     `X_{1, n, c}` is not a hypertree for primes `n > 2` (`not_isHypertree_hyperpathComplex_one`).
4. **Number-theoretic and simplicial preliminaries**:
   - Order of powers in `𝔽_n^*` (`Papers.arxiv_2011_09936.orderOf_zpow_units_zmod`), generator
     characterization and count `φ(n - 1)`
     (`Papers.arxiv_2011_09936.zpowers_eq_top_iff_orderOf`,
     `Papers.arxiv_2011_09936.card_generators_units_zmod`), and full-column-rank /
     trivial-homology characterizations of `X_{2, n, c}` via `boundaryOperatorMatrix 2 n c`
     (`isHypertree_two_iff_rank_eq`, `isHyperpath_two_iff_rank_eq`,
     `isHypertree_two_iff_ker_eq_bot`).
5. **Running Example `X_{2, 13, 5}`**:
   - `66` `2`-faces (`card_realizationCell_hyperpathComplex_2_13_5`), explicit faces
     `{0, 1, 5}`, `{2, 3, 12}`, `{2, 9, 3}` (`runningExample_2_13_5_faces`), edge `{1, 5}` in
     `3` `2`-faces (`faceDegree_runningExample_1_5`), edge `{1, 4}` in `2` `2`-faces
     (`faceDegree_runningExample_1_4`), and non-face verification (`runningExample_nonface_4_1`).

## Main declarations

- `Papers.arxiv_2011_09936.card_realizationCell_hyperpathComplex`,
  `Papers.arxiv_2011_09936.card_realizationCell_hyperpathComplex_one`,
  `Papers.arxiv_2011_09936.card_realizationCell_hyperpathComplex_one_rat`,
  `Papers.arxiv_2011_09936.claim_right_number_counterexample`.
- `Papers.arxiv_2011_09936.faceDegree_hyperpathComplex_le`,
  `Papers.arxiv_2011_09936.isHyperpath_iff_isHypertree_hyperpathComplex`.
- `Papers.arxiv_2011_09936.mem_hyperpathComplex_one_edge_iff`,
  `Papers.arxiv_2011_09936.faceDegree_zero_hyperpathComplex_one`,
  `Papers.arxiv_2011_09936.faceDegree_ne_zero_hyperpathComplex_one`,
  `Papers.arxiv_2011_09936.card_orbit_neg_inv_hyperpathComplex_one`,
  `Papers.arxiv_2011_09936.num_orbits_neg_inv_hyperpathComplex_one`,
  `Papers.arxiv_2011_09936.not_isHypertree_hyperpathComplex_one`.
- `Papers.arxiv_2011_09936.orderOf_zpow_units_zmod`,
  `Papers.arxiv_2011_09936.zpowers_eq_top_iff_orderOf`,
  `Papers.arxiv_2011_09936.card_generators_units_zmod`.
- `Papers.arxiv_2011_09936.isHypertree_two_iff_rank_eq`,
  `Papers.arxiv_2011_09936.isHyperpath_two_iff_rank_eq`,
  `Papers.arxiv_2011_09936.isHypertree_two_iff_ker_eq_bot`.
- `Papers.arxiv_2011_09936.card_realizationCell_hyperpathComplex_2_13_5`,
  `Papers.arxiv_2011_09936.runningExample_2_13_5_faces`,
  `Papers.arxiv_2011_09936.faceDegree_runningExample_1_5`,
  `Papers.arxiv_2011_09936.faceDegree_runningExample_1_4`,
  `Papers.arxiv_2011_09936.runningExample_nonface_4_1`.

## Source correspondence

- `arXiv:2011.09936v1`, Section 1: Running Example (lines 86–88, 116–118), Claim 1.3
  (lines 93–108), `1`-dimensional case (line 112), hyperpath face-degree bound (line 114),
  and `2`-dimensional boundary matrix `A_{n, c}` (lines 123, 182).
- `arXiv:2011.09936v1`, Section 2.1: Lemma 2.1 (lines 153–162) and generator count
  `φ(n - 1)` (lines 164–168).

## Formalization Notes

- In `arXiv:2011.09936v1`, Section 1, Claim 1.3 (lines 93–95), the second sentence states without
  excluding `c = -d` that for `d ≥ 1` and prime `n`, `X_{d, n, 1}` has `C(n - 1, d) / (d + 1)`
  `d`-faces. When `n ∣ d + 1` (equivalently `(1 : ZMod n) = -(d : ZMod n)`), this expression is
  not an integer and disagrees with the face count: for `n = 3, d = 2, c = 1`, `X_{2, 3, 1}` has
  `1` `2`-face (`{0, 1, 2}`) while `C(2, 2) / 3 = 1 / 3` (`claim_right_number_counterexample`).
  Adding `(1 : ZMod n) ≠ -(d : ZMod n)` yields the exact count
  (`card_realizationCell_hyperpathComplex_one_rat`).
-/

@[expose] public section

namespace Papers.arxiv_2011_09936

open AbstractSimplicialComplex
open scoped Papers.arxiv_2011_09936

/-! ### 1. Exact `d`-face counts for `X_{d, n, c}` -/

section FaceCounts

/-- Finset of `(d + 1)`-element subsets of `ZMod n` satisfying `IsLinearHyperpathFace c`. -/
private def linearFaceFinset (d n : ℕ) [NeZero n] (c : ZMod n) : Finset (Finset (ZMod n)) :=
  ((Finset.univ : Finset (ZMod n)).powersetCard (d + 1)).filter (IsLinearHyperpathFace c)

private theorem card_realizationCell_eq_card_linearFaceFinset {d n : ℕ} (hd : 1 ≤ d)
    [NeZero n] (c : ZMod n) :
    Nat.card ((hyperpathComplex d n c).RealizationCell d) = (linearFaceFinset d n c).card := by
  let e : (hyperpathComplex d n c).RealizationCell d ≃ {σ // σ ∈ linearFaceFinset d n c} :=
    { toFun := fun σ ↦ ⟨σ.1.1, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, σ.2⟩,
          isLinearHyperpathFace_of_realizationCell hd σ⟩⟩
      invFun := fun σ ↦
        have h := Finset.mem_filter.mp σ.2
        have hcard : σ.1.card = d + 1 := (Finset.mem_powersetCard.mp h.1).2
        ⟨⟨σ.1, (mem_hyperpathComplex_iff_of_card_eq hd hcard).mpr h.2⟩, hcard⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Finset of `(d + 1)`-element subsets of `ZMod n` with zero sum (`∑ x ∈ σ, x = 0`). -/
private def zeroSumFaceFinset (d n : ℕ) [NeZero n] : Finset (Finset (ZMod n)) :=
  ((Finset.univ : Finset (ZMod n)).powersetCard (d + 1)).filter (fun σ ↦ ∑ x ∈ σ, x = 0)

private theorem linearFaceFinset_one_eq_zeroSumFaceFinset (d n : ℕ) [NeZero n] :
    linearFaceFinset d n 1 = zeroSumFaceFinset d n := by
  ext σ
  simp only [linearFaceFinset, zeroSumFaceFinset, Finset.mem_filter, Finset.mem_powersetCard,
    isLinearHyperpathFace_iff, sub_self, zero_mul, zero_add]
  refine and_congr_right fun ⟨_, hcard⟩ ↦ ?_
  have hne : σ.Nonempty := Finset.card_pos.mp (by omega)
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hne.choose, hne.choose_spec, h⟩⟩

private theorem mul_card_zeroSumFaceFinset {d n : ℕ} [Fact n.Prime]
    (hd1 : ((d + 1 : ℕ) : ZMod n) ≠ 0) :
    (d + 1) * (zeroSumFaceFinset d n).card = (n - 1).choose d := by
  classical
  have hp : n.Prime := Fact.out
  have hn_pos : 0 < n := hp.pos
  let P := (Finset.univ : Finset (ZMod n)).powersetCard (d + 1)
  let prodSet := (zeroSumFaceFinset d n) ×ˢ (Finset.univ : Finset (ZMod n))
  let shift (a : ZMod n) (σ : Finset (ZMod n)) : Finset (ZMod n) := σ.image (· + a)
  have hshift_card (a : ZMod n) (σ : Finset (ZMod n)) : (shift a σ).card = σ.card :=
    Finset.card_image_of_injective σ (add_left_injective a)
  have hshift_sum (a : ZMod n) (σ : Finset (ZMod n)) :
      ∑ x ∈ shift a σ, x = (∑ x ∈ σ, x) + (σ.card : ZMod n) * a := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ add_left_injective a h), Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul]
  have hshift_add (a b : ZMod n) (σ : Finset (ZMod n)) :
      shift b (shift a σ) = shift (a + b) σ := by
    ext x; simp only [shift, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, by ring⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z + a, ⟨z, hz, rfl⟩, by ring⟩
  have hshift_zero (σ : Finset (ZMod n)) : shift 0 σ = σ := by ext x; simp [shift]
  have hP_eq : P = prodSet.image (fun p ↦ shift p.2 p.1) := by
    ext τ
    simp only [P, prodSet, zeroSumFaceFinset, Finset.mem_powersetCard, Finset.mem_univ,
      Finset.mem_image, Finset.mem_product, Finset.mem_filter, and_true, Prod.exists]
    constructor
    · rintro ⟨_, hcard⟩
      let a : ZMod n := (∑ x ∈ τ, x) * ((d + 1 : ℕ) : ZMod n)⁻¹
      refine ⟨shift (-a) τ, a, ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩, ?_⟩
      · rw [hshift_card, hcard]
      · rw [hshift_sum, hcard]
        calc (∑ x ∈ τ, x) + ((d + 1 : ℕ) : ZMod n) * -a
            = (∑ x ∈ τ, x) * (1 - ((d + 1 : ℕ) : ZMod n) * ((d + 1 : ℕ) : ZMod n)⁻¹) := by
              dsimp only [a]; ring
          _ = 0 := by rw [mul_inv_cancel₀ hd1, sub_self, mul_zero]
      · rw [hshift_add, neg_add_cancel, hshift_zero]
    · rintro ⟨σ, a, ⟨⟨_, hcard⟩, _⟩, rfl⟩
      exact ⟨Finset.subset_univ _, by rw [hshift_card, hcard]⟩
  have hinj : Set.InjOn (fun p : Finset (ZMod n) × ZMod n ↦ shift p.2 p.1) prodSet := by
    rintro ⟨σ₁, a₁⟩ h₁ ⟨σ₂, a₂⟩ h₂ heq
    have h1 := Finset.mem_filter.mp (Finset.mem_product.mp h₁).1
    have h2 := Finset.mem_filter.mp (Finset.mem_product.mp h₂).1
    have hc1 : σ₁.card = d + 1 := (Finset.mem_powersetCard.mp h1.1).2
    have hc2 : σ₂.card = d + 1 := (Finset.mem_powersetCard.mp h2.1).2
    have ha : a₁ = a₂ := by
      have hs := congrArg (fun s : Finset (ZMod n) ↦ ∑ x ∈ s, x) heq
      rw [hshift_sum, hshift_sum, h1.2, h2.2, zero_add, zero_add, hc1, hc2] at hs
      exact mul_left_cancel₀ hd1 hs
    subst ha
    have hσ : σ₁ = σ₂ := by
      have hsub := congrArg (shift (-a₁)) heq
      simpa only [hshift_add, add_neg_cancel, hshift_zero] using hsub
    exact Prod.ext hσ rfl
  have hcard_prod : (zeroSumFaceFinset d n).card * n = n.choose (d + 1) := by
    have hc := congrArg Finset.card hP_eq
    rw [Finset.card_image_of_injOn hinj] at hc
    simpa [P, prodSet, Finset.card_product, Finset.card_powersetCard, Finset.card_univ,
      ZMod.card] using hc.symm
  have hchoose : n * (n - 1).choose d = n.choose (d + 1) * (d + 1) := by
    have hn1 : n = (n - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm
    conv_lhs => rw [hn1]
    conv_rhs => rw [hn1]
    exact Nat.add_one_mul_choose_eq (n - 1) d
  exact Nat.eq_of_mul_eq_mul_right hn_pos (by
    calc ((d + 1) * (zeroSumFaceFinset d n).card) * n
        = (d + 1) * ((zeroSumFaceFinset d n).card * n) := by ring
      _ = n.choose (d + 1) * (d + 1) := by rw [hcard_prod, mul_comm]
      _ = (n - 1).choose d * n := by rw [← hchoose, mul_comm])

private theorem card_pointed_linearFace {d n : ℕ} [Fact n.Prime] {c : ZMod n} (hc1 : c ≠ 1) :
    (linearFaceFinset d n c).card =
      (((Finset.univ : Finset (ZMod n)).powersetCard d ×ˢ (Finset.univ : Finset (ZMod n))).filter
        (fun p : Finset (ZMod n) × ZMod n ↦ p.2 ∉ p.1 ∧ c * p.2 + ∑ x ∈ p.1, x = 0)).card := by
  classical
  let Q := (((Finset.univ : Finset (ZMod n)).powersetCard d ×ˢ
      (Finset.univ : Finset (ZMod n))).filter
    (fun p : Finset (ZMod n) × ZMod n ↦ p.2 ∉ p.1 ∧ c * p.2 + ∑ x ∈ p.1, x = 0))
  have heq : linearFaceFinset d n c = Q.image (fun p ↦ insert p.2 p.1) := by
    ext σ
    simp only [linearFaceFinset, Q, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.mem_univ, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨⟨_, hcard⟩, y, hy, hsum⟩
      refine ⟨σ.erase y, y, ⟨⟨⟨Finset.subset_univ _, ?_⟩, trivial⟩, Finset.notMem_erase y σ, ?_⟩,
        Finset.insert_erase hy⟩
      · rw [Finset.card_erase_of_mem hy, hcard]; omega
      · have hsplit := Finset.add_sum_erase σ (fun x ↦ x) hy
        rw [← hsplit] at hsum; linear_combination hsum
    · rintro ⟨τ, y, ⟨⟨⟨_, hcard⟩, _⟩, hnot, hsum⟩, rfl⟩
      refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hnot, hcard]⟩,
        y, Finset.mem_insert_self y τ, ?_⟩
      rw [Finset.sum_insert hnot]; linear_combination hsum
  have hinj : Set.InjOn (fun p : Finset (ZMod n) × ZMod n ↦ insert p.2 p.1) Q := by
    rintro ⟨τ₁, y₁⟩ h₁ ⟨τ₂, y₂⟩ h₂ hins
    dsimp only at hins
    have h1 := (Finset.mem_filter.mp h₁).2
    have h2 := (Finset.mem_filter.mp h₂).2
    have hy : y₁ = y₂ := by
      have hs₁ : (c - 1) * y₁ + ∑ x ∈ insert y₁ τ₁, x = 0 := by
        rw [Finset.sum_insert h1.1]; linear_combination h1.2
      have hs₂ : (c - 1) * y₂ + ∑ x ∈ insert y₁ τ₁, x = 0 := by
        rw [hins, Finset.sum_insert h2.1]; linear_combination h2.2
      exact unique_special_vertex_of_ne_one hc1 hs₁ hs₂
    subst hy
    have hτ : τ₁ = τ₂ := by
      have he := congrArg (Finset.erase · y₁) hins
      simpa only [Finset.erase_insert h1.1, Finset.erase_insert h2.1] using he
    exact Prod.ext hτ rfl
  rw [heq, Finset.card_image_of_injOn hinj]

private theorem card_linearFaceFinset_of_ne {d n : ℕ} [Fact n.Prime] (hd : 1 ≤ d)
    {c : ZMod n} (hc_neg : c ≠ -(d : ZMod n)) (hc_one : c ≠ 1) :
    (linearFaceFinset d n c).card = (n - 1).choose d := by
  classical
  have hp : n.Prime := Fact.out
  induction d generalizing c with
  | zero => omega
  | succ m ih =>
    rw [card_pointed_linearFace hc_one]
    cases m with
    | zero =>
      simp only [Nat.reduceAdd, Nat.choose_one_right]
      let S : Finset (ZMod n) := Finset.univ.erase 0
      have hcard_S : S.card = n - 1 := by
        simp [S, Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod n)), ZMod.card]
      by_cases hc0 : c = 0
      · subst hc0
        have heq : (((Finset.univ : Finset (ZMod n)).powersetCard 1 ×ˢ
              (Finset.univ : Finset (ZMod n))).filter
            (fun p : Finset (ZMod n) × ZMod n ↦
              p.2 ∉ p.1 ∧ (0 : ZMod n) * p.2 + ∑ x ∈ p.1, x = 0)) =
            S.image (fun y ↦ (({0} : Finset (ZMod n)), y)) := by
          ext ⟨τ, y⟩
          simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
            Finset.mem_univ, and_true, zero_mul, zero_add, Finset.mem_image, Finset.mem_erase,
            Prod.mk.injEq]
          constructor
          · rintro ⟨⟨_, hcard1⟩, hnot, hsum⟩
            obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
            have hx0 : x = 0 := by simpa [hx] using hsum
            subst hx hx0
            exact ⟨y, Finset.mem_singleton.not.mp hnot, rfl, rfl⟩
          · rintro ⟨_, hy0, rfl, rfl⟩
            exact ⟨⟨Finset.subset_univ _, Finset.card_singleton 0⟩, by simp [hy0], by simp⟩
        rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), hcard_S]
      · have heq : (((Finset.univ : Finset (ZMod n)).powersetCard 1 ×ˢ
              (Finset.univ : Finset (ZMod n))).filter
            (fun p : Finset (ZMod n) × ZMod n ↦
              p.2 ∉ p.1 ∧ c * p.2 + ∑ x ∈ p.1, x = 0)) =
            S.image (fun x ↦ (({x} : Finset (ZMod n)), -c⁻¹ * x)) := by
          ext ⟨τ, y⟩
          simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
            Finset.mem_univ, and_true, Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨_, hcard1⟩, hnot, hsum⟩
            obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard1
            rw [Finset.sum_singleton] at hsum
            have hy_eq : y = -c⁻¹ * x := by
              calc y = c⁻¹ * (c * y) := by rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
                _ = c⁻¹ * (-x) := by congr 1; linear_combination hsum
                _ = -c⁻¹ * x := by ring
            have hx0 : x ≠ 0 := by
              intro h0; subst h0
              simp only [mul_zero] at hy_eq
              exact hnot (by simp [hy_eq])
            exact ⟨x, hx0, rfl, hy_eq.symm⟩
          · rintro ⟨x, hx0, rfl, rfl⟩
            have hy_ne : -c⁻¹ * x ≠ x := by
              intro h
              have h1 := congrArg (c * ·) h
              have h2 : c * (-c⁻¹ * x) = -x := by
                calc c * (-c⁻¹ * x) = -(c * c⁻¹) * x := by ring
                  _ = -x := by rw [mul_inv_cancel₀ hc0, neg_one_mul]
              rw [h2] at h1
              have hmul : (c + 1) * x = 0 := by linear_combination -h1
              have hc_add : c + 1 ≠ 0 := fun h0 ↦ hc_neg (by
                simp only [Nat.zero_add, Nat.cast_one]; linear_combination h0)
              exact hx0 ((mul_eq_zero.mp hmul).resolve_left hc_add)
            refine ⟨⟨Finset.subset_univ _, Finset.card_singleton x⟩,
              Finset.mem_singleton.not.mpr hy_ne, ?_⟩
            rw [Finset.sum_singleton]
            calc c * (-c⁻¹ * x) + x = (1 - c * c⁻¹) * x := by ring
              _ = 0 := by rw [mul_inv_cancel₀ hc0, sub_self, zero_mul]
        have hinj : Function.Injective (fun x : ZMod n ↦ (({x} : Finset (ZMod n)), -c⁻¹ * x)) :=
          fun _ _ h ↦ Finset.singleton_injective (Prod.mk.inj h).1
        rw [heq, Finset.card_image_of_injective _ hinj, hcard_S]
    | succ k =>
      by_cases hc0 : c = 0
      · subst hc0
        have hk2_ne : ((k + 2 : ℕ) : ZMod n) ≠ 0 := by
          intro h0
          have hcast : ((k + 1 + 1 : ℕ) : ZMod n) = ((k + 2 : ℕ) : ZMod n) := rfl
          apply hc_neg
          rw [hcast, h0, neg_zero]
        by_cases hdn : n ≤ k + 2
        · have hempty : (((Finset.univ : Finset (ZMod n)).powersetCard (k + 2) ×ˢ
              (Finset.univ : Finset (ZMod n))).filter
            (fun p : Finset (ZMod n) × ZMod n ↦
              p.2 ∉ p.1 ∧ (0 : ZMod n) * p.2 + ∑ x ∈ p.1, x = 0)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            rintro ⟨τ, y⟩ hmem ⟨hnot, _⟩
            have hcard_τ : τ.card = k + 2 :=
              (Finset.mem_powersetCard.mp (Finset.mem_product.mp hmem).1).2
            have hle := Finset.card_le_card (Finset.subset_univ τ)
            rw [Finset.card_univ, ZMod.card] at hle
            have hτ_univ : τ = Finset.univ :=
              Finset.eq_of_subset_of_card_le (Finset.subset_univ τ)
                (by rw [Finset.card_univ, ZMod.card, hcard_τ]; omega)
            exact hnot (hτ_univ ▸ Finset.mem_univ y)
          rw [hempty, Finset.card_empty, Nat.choose_eq_zero_of_lt (by omega)]
        · push Not at hdn
          let Q := (((Finset.univ : Finset (ZMod n)).powersetCard (k + 2) ×ˢ
              (Finset.univ : Finset (ZMod n))).filter
            (fun p : Finset (ZMod n) × ZMod n ↦
              p.2 ∉ p.1 ∧ (0 : ZMod n) * p.2 + ∑ x ∈ p.1, x = 0))
          have hQ_eq : Q = (zeroSumFaceFinset (k + 1) n).biUnion
              (fun τ ↦ (Finset.univ \ τ).map
                ⟨fun y ↦ (τ, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩) := by
            ext ⟨τ, y⟩
            simp only [Q, zeroSumFaceFinset, Finset.mem_filter, Finset.mem_product,
              Finset.mem_powersetCard, Finset.mem_univ, and_true, zero_mul, zero_add,
              Finset.mem_biUnion, Finset.mem_map, Finset.mem_sdiff]
            exact ⟨fun ⟨hτ, hnot, hsum⟩ ↦ ⟨τ, ⟨hτ, hsum⟩, y, ⟨trivial, hnot⟩, rfl⟩,
              fun ⟨_, ⟨hτ, hsum⟩, _, ⟨_, hnot⟩, hpair⟩ ↦ by
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair; exact ⟨hτ, hnot, hsum⟩⟩
          have hcard_Q : Q.card = (zeroSumFaceFinset (k + 1) n).card * (n - (k + 2)) := by
            rw [hQ_eq, Finset.card_biUnion]
            · simp only [Finset.card_map]
              have hconst : ∀ τ ∈ zeroSumFaceFinset (k + 1) n,
                  (Finset.univ \ τ).card = n - (k + 2) := fun τ hτ ↦ by
                have hc : τ.card = k + 2 :=
                  (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hτ).1).2
                rw [Finset.card_sdiff_of_subset (Finset.subset_univ τ), Finset.card_univ,
                  ZMod.card, hc]
              rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
            · intro τ₁ _ τ₂ _ hne
              refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
              rw [Finset.mem_map] at hp₁ hp₂
              obtain ⟨_, _, rfl⟩ := hp₁
              obtain ⟨_, _, hpair⟩ := hp₂
              exact hne (Prod.mk.inj hpair).1.symm
          change Q.card = (n - 1).choose (k + 2)
          rw [hcard_Q]
          have hzero := mul_card_zeroSumFaceFinset (d := k + 1) hk2_ne
          have hchoose : (n - 1).choose (k + 2) * (k + 2) =
              (n - 1).choose (k + 1) * (n - (k + 2)) := by
            have h := Nat.choose_succ_right_eq (n - 1) (k + 1)
            rwa [show n - 1 - (k + 1) = n - (k + 2) by omega] at h
          exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos (k + 1)) (by
            calc (zeroSumFaceFinset (k + 1) n).card * (n - (k + 2)) * (k + 2)
                = ((k + 2) * (zeroSumFaceFinset (k + 1) n).card) * (n - (k + 2)) := by ring
              _ = (n - 1).choose (k + 1) * (n - (k + 2)) := by rw [hzero]
              _ = (n - 1).choose (k + 2) * (k + 2) := hchoose.symm)
      · let P := (Finset.univ : Finset (ZMod n)).powersetCard (k + 2)
        let Q := (P ×ˢ (Finset.univ : Finset (ZMod n))).filter
          (fun p : Finset (ZMod n) × ZMod n ↦ p.2 ∉ p.1 ∧ c * p.2 + ∑ x ∈ p.1, x = 0)
        let Pgood := P.filter (fun τ ↦ -c⁻¹ * (∑ x ∈ τ, x) ∉ τ)
        let Pbad := P.filter (fun τ ↦ -c⁻¹ * (∑ x ∈ τ, x) ∈ τ)
        have hQ_eq : Q = Pgood.image (fun τ ↦ (τ, -c⁻¹ * ∑ x ∈ τ, x)) := by
          ext ⟨τ, y⟩
          simp only [Q, Pgood, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
            Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨hτ, hnot, hsum⟩
            have hy_eq : y = -c⁻¹ * ∑ x ∈ τ, x := by
              calc y = c⁻¹ * (c * y) := by rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
                _ = c⁻¹ * (-(∑ x ∈ τ, x)) := by congr 1; linear_combination hsum
                _ = -c⁻¹ * ∑ x ∈ τ, x := by ring
            exact ⟨τ, ⟨hτ, hy_eq ▸ hnot⟩, rfl, hy_eq.symm⟩
          · rintro ⟨τ', ⟨hτ, hnot⟩, rfl, rfl⟩
            refine ⟨hτ, hnot, ?_⟩
            calc c * (-c⁻¹ * ∑ x ∈ τ', x) + ∑ x ∈ τ', x
                = (1 - c * c⁻¹) * ∑ x ∈ τ', x := by ring
              _ = 0 := by rw [mul_inv_cancel₀ hc0, sub_self, zero_mul]
        have hQ_card : Q.card = Pgood.card := by
          rw [hQ_eq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
        have hPbad_eq : Pbad = linearFaceFinset (k + 1) n (c + 1) := by
          ext τ
          simp only [Pbad, linearFaceFinset, P, Finset.mem_filter, isLinearHyperpathFace_iff]
          refine and_congr_right fun _ ↦ ?_
          constructor
          · intro hmem
            refine ⟨-c⁻¹ * ∑ x ∈ τ, x, hmem, ?_⟩
            calc (c + 1 - 1) * (-c⁻¹ * ∑ x ∈ τ, x) + ∑ x ∈ τ, x
                = (1 - c * c⁻¹) * ∑ x ∈ τ, x := by ring
              _ = 0 := by rw [mul_inv_cancel₀ hc0, sub_self, zero_mul]
          · rintro ⟨y, hy, hsum⟩
            have hy_eq : y = -c⁻¹ * ∑ x ∈ τ, x := by
              have hcy : c * y + ∑ x ∈ τ, x = 0 := by linear_combination hsum
              calc y = c⁻¹ * (c * y) := by rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
                _ = c⁻¹ * (-(∑ x ∈ τ, x)) := by congr 1; linear_combination hcy
                _ = -c⁻¹ * ∑ x ∈ τ, x := by ring
            exact hy_eq ▸ hy
        have hc1_neg : c + 1 ≠ -((k + 1 : ℕ) : ZMod n) := fun h ↦ hc_neg (by
          simp only [Nat.cast_add, Nat.cast_one] at h ⊢; linear_combination h)
        have hc1_one : c + 1 ≠ 1 := fun h ↦ hc0 (by linear_combination h)
        have hbad_card : Pbad.card = (n - 1).choose (k + 1) :=
          hPbad_eq ▸ ih (Nat.succ_pos k) hc1_neg hc1_one
        have hsplit : Pbad.card + Pgood.card = P.card :=
          Finset.card_filter_add_card_filter_not (s := P)
            (p := fun τ ↦ -c⁻¹ * (∑ x ∈ τ, x) ∈ τ)
        have hP_card : P.card = n.choose (k + 2) := by
          simp [P, Finset.card_powersetCard, Finset.card_univ, ZMod.card]
        have hpascal : n.choose (k + 2) = (n - 1).choose (k + 1) + (n - 1).choose (k + 2) := by
          have hn1 : n = (n - 1) + 1 := (Nat.sub_add_cancel hp.pos).symm
          conv_lhs => rw [hn1]
          exact Nat.choose_succ_succ (n - 1) (k + 1)
        change Q.card = (n - 1).choose (k + 2)
        rw [hQ_card]
        omega

/-- For `d ≥ 1`, prime `n`, and `c ∈ 𝔽_n` with `c ≠ -d` and `c ≠ 1`, the complex `X_{d, n, c}` has
`C(n - 1, d)` faces of dimension `d`. -/
theorem card_realizationCell_hyperpathComplex {d n : ℕ} [Fact n.Prime] (hd : 1 ≤ d)
    {c : ZMod n} (hc_neg : c ≠ -(d : ZMod n)) (hc_one : c ≠ 1) :
    Nat.card ((hyperpathComplex d n c).RealizationCell d) = (n - 1).choose d := by
  rw [card_realizationCell_eq_card_linearFaceFinset hd c,
    card_linearFaceFinset_of_ne hd hc_neg hc_one]

/-- For `d ≥ 1`, prime `n`, and `(1 : ZMod n) ≠ -(d : ZMod n)` (equivalently `¬ n ∣ d + 1`), the
number of `d`-faces of `X_{d, n, 1}` satisfies `(d + 1) * |X_{d, n, 1}| = C(n - 1, d)`. -/
theorem card_realizationCell_hyperpathComplex_one {d n : ℕ} [Fact n.Prime] (hd : 1 ≤ d)
    (hc_neg : (1 : ZMod n) ≠ -(d : ZMod n)) :
    (d + 1) * Nat.card ((hyperpathComplex d n 1).RealizationCell d) = (n - 1).choose d := by
  have hd1 : ((d + 1 : ℕ) : ZMod n) ≠ 0 := by
    intro h0
    apply hc_neg
    rw [Nat.cast_add, Nat.cast_one] at h0
    linear_combination h0
  rw [card_realizationCell_eq_card_linearFaceFinset hd 1,
    linearFaceFinset_one_eq_zeroSumFaceFinset]
  exact mul_card_zeroSumFaceFinset hd1

/-- Rational form of the `c = 1` face count: when `d ≥ 1`, `n` is prime, and
`(1 : ZMod n) ≠ -(d : ZMod n)` (equivalently `¬ n ∣ d + 1`), `X_{d, n, 1}` has
`C(n - 1, d) / (d + 1)` `d`-faces. -/
theorem card_realizationCell_hyperpathComplex_one_rat {d n : ℕ} [Fact n.Prime] (hd : 1 ≤ d)
    (hc_neg : (1 : ZMod n) ≠ -(d : ZMod n)) :
    (Nat.card ((hyperpathComplex d n 1).RealizationCell d) : ℚ) =
      ((n - 1).choose d : ℚ) / (d + 1 : ℚ) := by
  have hmul : ((d + 1 : ℚ) * (Nat.card ((hyperpathComplex d n 1).RealizationCell d) : ℚ)) =
      ((n - 1).choose d : ℚ) := by
    exact_mod_cast card_realizationCell_hyperpathComplex_one hd hc_neg
  have hd1_ne : (d + 1 : ℚ) ≠ 0 := by positivity
  exact (eq_div_iff hd1_ne).mpr (by linarith)

/-- Concrete counterexample showing that the `c = 1` sentence in the face-count claim requires
`(1 : ZMod n) ≠ -(d : ZMod n)` (`¬ n ∣ d + 1`): for prime `n = 3`, `d = 2 ≥ 1`, and `c = 1 ∈ 𝔽_3`
(where `1 = -2` in `ZMod 3`), `X_{2, 3, 1}` has `1` `2`-face (`{0, 1, 2}`), whereas
`C(3 - 1, 2) / (2 + 1) = 1 / 3`. -/
theorem claim_right_number_counterexample :
    Nat.Prime 3 ∧ 1 ≤ 2 ∧
      Nat.card ((hyperpathComplex 2 3 1).RealizationCell 2) = 1 ∧
      (Nat.card ((hyperpathComplex 2 3 1).RealizationCell 2) : ℚ) ≠
        ((3 - 1).choose 2 : ℚ) / (2 + 1 : ℚ) := by
  have hcard : Nat.card ((hyperpathComplex 2 3 1).RealizationCell 2) = 1 := by
    rw [card_realizationCell_eq_card_linearFaceFinset (by omega) 1,
      linearFaceFinset_one_eq_zeroSumFaceFinset]
    dsimp only [zeroSumFaceFinset]
    decide
  refine ⟨by decide, by omega, hcard, ?_⟩
  rw [hcard]
  norm_num

end FaceCounts

/-! ### 2. Codimension-one face degree bound and hyperpath equivalence -/

section HyperpathBound

/-- In `X_{d, n, c}` with `d ≥ 1`, prime `n`, and `c ≠ 0`, every `d`-element subset `τ ⊆ ZMod n`
is contained in at most `d + 1` faces of dimension `d`: an added vertex `y ∉ τ` either satisfies
`c * y + ∑_{x ∈ τ} x = 0` or `y = -(c - 1) * x_j - ∑_{x ∈ τ} x` for some `x_j ∈ τ`. -/
theorem faceDegree_hyperpathComplex_le {d n : ℕ} [Fact n.Prime] (hd : 1 ≤ d)
    {c : ZMod n} (hc0 : c ≠ 0) (τ : Finset (ZMod n)) (hτ : τ.card = d) :
    (hyperpathComplex d n c).faceDegree d τ ≤ d + 1 := by
  classical
  rw [faceDegree_eq_card_filter]
  let cand : Finset (ZMod n) :=
    insert (-c⁻¹ * ∑ x ∈ τ, x) (τ.image (fun x ↦ -((c - 1) * x + ∑ z ∈ τ, z)))
  let candFaces : Finset (Finset (ZMod n)) := cand.image (fun y ↦ insert y τ)
  have hsub : Finset.univ.filter (fun σ : Finset (ZMod n) ↦
        σ ∈ hyperpathComplex d n c ∧ σ.card = d + 1 ∧ τ ⊆ σ) ⊆ candFaces := by
    intro σ hσ
    obtain ⟨_, hmem, hcard, hτσ⟩ := Finset.mem_filter.mp hσ
    have hlin : IsLinearHyperpathFace c σ := (mem_hyperpathComplex_iff_of_card_eq hd hcard).mp hmem
    have hdiff_pos : 0 < (σ \ τ).card := by
      rw [Finset.card_sdiff_of_subset hτσ, hcard, hτ]; omega
    obtain ⟨y, hy_sdiff⟩ := Finset.card_pos.mp hdiff_pos
    obtain ⟨hyσ, hy_not_τ⟩ := Finset.mem_sdiff.mp hy_sdiff
    have hσ_eq : σ = insert y τ := by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hyσ hτσ)
      rw [hcard, Finset.card_insert_of_notMem hy_not_τ, hτ]
    rw [Finset.mem_image]
    refine ⟨y, ?_, hσ_eq.symm⟩
    obtain ⟨w, hwσ, hw_sum⟩ := hlin
    rw [hσ_eq, Finset.sum_insert hy_not_τ] at hw_sum
    rw [hσ_eq, Finset.mem_insert] at hwσ
    simp only [cand, Finset.mem_insert, Finset.mem_image]
    rcases hwσ with rfl | hwτ
    · left
      have hcy : c * w + ∑ x ∈ τ, x = 0 := by linear_combination hw_sum
      calc w = c⁻¹ * (c * w) := by rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
        _ = c⁻¹ * (-(∑ x ∈ τ, x)) := by congr 1; linear_combination hcy
        _ = -c⁻¹ * ∑ x ∈ τ, x := by ring
    · right
      exact ⟨w, hwτ, by linear_combination -hw_sum⟩
  calc (Finset.univ.filter (fun σ : Finset (ZMod n) ↦
          σ ∈ hyperpathComplex d n c ∧ σ.card = d + 1 ∧ τ ⊆ σ)).card
      ≤ candFaces.card := Finset.card_le_card hsub
    _ ≤ cand.card := Finset.card_image_le
    _ ≤ (τ.image (fun x ↦ -((c - 1) * x + ∑ z ∈ τ, z))).card + 1 := Finset.card_insert_le _ _
    _ ≤ τ.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    _ = d + 1 := by rw [hτ]

/-- For `d ≥ 1`, prime `n`, and `c ≠ 0`, `X_{d, n, c}` is a `d`-dimensional hyperpath if and only if
it is a `d`-dimensional hypertree. -/
theorem isHyperpath_iff_isHypertree_hyperpathComplex {d n : ℕ} [Fact n.Prime] (hd : 1 ≤ d)
    {c : ZMod n} (hc0 : c ≠ 0) :
    (hyperpathComplex d n c).IsHyperpath d ↔ (hyperpathComplex d n c).IsHypertree d := by
  rw [isHyperpath_def]
  refine ⟨And.left, fun htree ↦ ⟨htree, fun τ ↦ ?_⟩⟩
  have hcard : τ.1.1.card = d := by
    have := τ.2; omega
  exact faceDegree_hyperpathComplex_le hd hc0 τ.1.1 hcard

end HyperpathBound

/-! ### 3. One-dimensional case `X_{1, n, c}`: disjoint cycles of length `orderOf (-c⁻¹)` -/

section OneDimensionalCase

private theorem mul_neg_inv_mul {n : ℕ} [Fact n.Prime] {c : ZMod n} (hc0 : c ≠ 0) (x : ZMod n) :
    c * (-c⁻¹ * x) = -x := by
  calc c * (-c⁻¹ * x) = -(c * c⁻¹) * x := by ring
    _ = -x := by rw [mul_inv_cancel₀ hc0, neg_one_mul]

private theorem ne_neg_inv_mul {n : ℕ} [Fact n.Prime] {c : ZMod n} (hc0 : c ≠ 0)
    (hc_neg1 : c ≠ -1) {x : ZMod n} (hx0 : x ≠ 0) : x ≠ -c⁻¹ * x := by
  intro h
  have h1 := (congrArg (c * ·) h).trans (mul_neg_inv_mul hc0 x)
  have hmul : (c + 1) * x = 0 := by linear_combination h1
  exact hx0 ((mul_eq_zero.mp hmul).resolve_left (fun h0 ↦ hc_neg1 (by linear_combination h0)))

/-- For prime `n` and `c ≠ 0, -1`, a `2`-element subset `σ ⊆ ZMod n` is an edge of `X_{1, n, c}`
if and only if `σ = {x, -c⁻¹ * x}` for some nonzero `x : ZMod n`. -/
theorem mem_hyperpathComplex_one_edge_iff {n : ℕ} [Fact n.Prime] {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) {σ : Finset (ZMod n)} (hcard : σ.card = 2) :
    σ ∈ hyperpathComplex 1 n c ↔ ∃ x : ZMod n, x ≠ 0 ∧ σ = {x, -c⁻¹ * x} := by
  rw [mem_hyperpathComplex_iff_of_card_eq (by omega) hcard, isLinearHyperpathFace_iff]
  constructor
  · rintro ⟨y, hy, hsum⟩
    have hcard_er : (σ.erase y).card = 1 := by rw [Finset.card_erase_of_mem hy, hcard]
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hcard_er
    have hxy : x ≠ y := (Finset.mem_erase.mp (by rw [hx_eq]; simp : x ∈ σ.erase y)).1
    have hσ_eq : σ = {x, y} := by ext z; rw [← Finset.insert_erase hy, hx_eq]; simp [or_comm]
    rw [hσ_eq, Finset.sum_pair hxy] at hsum
    have hy_val : y = -c⁻¹ * x := by
      calc y = c⁻¹ * (c * y) := by rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
        _ = c⁻¹ * (-x) := by congr 1; linear_combination hsum
        _ = -c⁻¹ * x := by ring
    have hx0 : x ≠ 0 := fun h0 ↦ hxy (h0.trans (by simp [h0] at hy_val; exact hy_val.symm))
    exact ⟨x, hx0, hσ_eq.trans (by rw [hy_val])⟩
  · rintro ⟨x, hx0, rfl⟩
    refine ⟨-c⁻¹ * x, by simp, ?_⟩
    rw [Finset.sum_pair (ne_neg_inv_mul hc0 hc_neg1 hx0)]
    calc (c - 1) * (-c⁻¹ * x) + (x + -c⁻¹ * x) = (1 - c * c⁻¹) * x := by ring
      _ = 0 := by rw [mul_inv_cancel₀ hc0, sub_self, zero_mul]

/-- In `X_{1, n, c}` with prime `n` and `c ≠ 0, -1`, vertex `0` is isolated
(`faceDegree 1 {0} = 0`). -/
theorem faceDegree_zero_hyperpathComplex_one {n : ℕ} [Fact n.Prime] {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) :
    (hyperpathComplex 1 n c).faceDegree 1 ({0} : Finset (ZMod n)) = 0 := by
  classical
  rw [faceDegree_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _ ⟨hmem, hcard, h0sub⟩
  obtain ⟨x, hx0, rfl⟩ := (mem_hyperpathComplex_one_edge_iff hc0 hc_neg1 hcard).mp hmem
  have h0mem := h0sub (Finset.mem_singleton_self 0)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0mem
  rcases h0mem with h | h
  · exact hx0 h.symm
  · exact hx0 ((mul_eq_zero.mp h.symm).resolve_left (neg_ne_zero.mpr (inv_ne_zero hc0)))

/-- In `X_{1, n, c}` with prime `n` and `c ≠ 0, 1, -1`, every nonzero vertex `x ∈ 𝔽_n^*` has edge
degree `2`, with incident edges `{x, -c⁻¹ * x}` and `{x, -c * x}`. -/
theorem faceDegree_ne_zero_hyperpathComplex_one {n : ℕ} [Fact n.Prime] {c : ZMod n}
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc_neg1 : c ≠ -1) {x : ZMod n} (hx0 : x ≠ 0) :
    (hyperpathComplex 1 n c).faceDegree 1 ({x} : Finset (ZMod n)) = 2 := by
  classical
  rw [faceDegree_eq_card_filter]
  let e₁ : Finset (ZMod n) := {x, -c⁻¹ * x}
  let e₂ : Finset (ZMod n) := {x, -c * x}
  have hne1 : x ≠ -c⁻¹ * x := ne_neg_inv_mul hc0 hc_neg1 hx0
  have hne2 : x ≠ -c * x := fun h ↦ hx0 ((mul_eq_zero.mp
    (show (c + 1) * x = 0 by linear_combination h)).resolve_left
    (fun h0 ↦ hc_neg1 (by linear_combination h0)))
  have he12 : e₁ ≠ e₂ := by
    intro heq
    have hmem : -c⁻¹ * x ∈ e₂ := heq ▸ (by simp [e₁])
    simp only [e₂, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact hne1 h.symm
    · have h1 := (congrArg (c * ·) h).symm.trans (mul_neg_inv_mul hc0 x)
      have hsq : (c - 1) * (c + 1) * x = 0 := by linear_combination -h1
      have hc_prod : (c - 1) * (c + 1) ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr hc1) (fun h0 ↦ hc_neg1 (by linear_combination h0))
      exact hx0 ((mul_eq_zero.mp hsq).resolve_left hc_prod)
  have hfilt : Finset.univ.filter (fun σ : Finset (ZMod n) ↦
        σ ∈ hyperpathComplex 1 n c ∧ σ.card = 2 ∧ ({x} : Finset (ZMod n)) ⊆ σ) =
      {e₁, e₂} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.singleton_subset_iff,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hmem, hcard, hxσ⟩
      obtain ⟨z, _, rfl⟩ := (mem_hyperpathComplex_one_edge_iff hc0 hc_neg1 hcard).mp hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxσ
      rcases hxσ with rfl | hxz
      · exact Or.inl rfl
      · right
        have hz_eq : z = -c * x := by
          have hcz := mul_neg_inv_mul hc0 z
          rw [← hxz] at hcz
          linear_combination hcz
        rw [← hxz, hz_eq]; ext w; simp [e₂, or_comm]
    · rintro (rfl | rfl)
      · exact ⟨(mem_hyperpathComplex_one_edge_iff hc0 hc_neg1 (Finset.card_pair hne1)).mpr
          ⟨x, hx0, rfl⟩, Finset.card_pair hne1, Finset.mem_insert_self x _⟩
      · have hcx0 : -c * x ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hc0) hx0
        have he2_eq : e₂ = {-c * x, -c⁻¹ * (-c * x)} := by
          have hcancel : -c⁻¹ * (-c * x) = x := by
            calc -c⁻¹ * (-c * x) = (c⁻¹ * c) * x := by ring
              _ = x := by rw [inv_mul_cancel₀ hc0, one_mul]
          rw [hcancel]; ext w; simp [e₂, or_comm]
        exact ⟨(mem_hyperpathComplex_one_edge_iff hc0 hc_neg1 (Finset.card_pair hne2)).mpr
          ⟨-c * x, hcx0, he2_eq⟩, Finset.card_pair hne2, Finset.mem_insert_self x _⟩
  rw [hfilt, Finset.card_pair he12]

/-- Each cycle in `X_{1, n, c}` on `𝔽_n^* = (ZMod n)ˣ` generated by multiplying by `-c⁻¹` has size
`orderOf (-c⁻¹)`. -/
theorem card_orbit_neg_inv_hyperpathComplex_one {n : ℕ} [Fact n.Prime]
    (c u : (ZMod n)ˣ) :
    Nat.card (MulAction.orbit (Subgroup.zpowers (-c⁻¹)) u) = orderOf (-c⁻¹ : (ZMod n)ˣ) := by
  have hfree : ∀ (g : Subgroup.zpowers (-c⁻¹)) (x : (ZMod n)ˣ), g • x = x → g = 1 := fun g x hgx ↦
    Subtype.ext (mul_right_cancel ((Subgroup.smul_def g x).symm.trans (hgx.trans (one_mul x).symm)))
  let e : Subgroup.zpowers (-c⁻¹) ≃ MulAction.orbit (Subgroup.zpowers (-c⁻¹)) u :=
    Equiv.ofBijective (fun g ↦ ⟨g • u, ⟨g, rfl⟩⟩)
      ⟨fun g₁ g₂ h ↦ inv_mul_eq_one.mp (hfree _ u (by
        rw [mul_smul, inv_smul_eq_iff]; exact (congrArg Subtype.val h).symm)),
      fun ⟨_, g, hg⟩ ↦ ⟨g, Subtype.ext hg⟩⟩
  rw [← Nat.card_congr e, Nat.card_zpowers]

/-- Number of disjoint multiplicative cycles of `-c⁻¹` partitioning `𝔽_n^* = (ZMod n)ˣ`:
`|𝔽_n^* / ⟨-c⁻¹⟩| = (n - 1) / orderOf (-c⁻¹)` with `orderOf (-c⁻¹) ∣ n - 1`. -/
theorem num_orbits_neg_inv_hyperpathComplex_one {n : ℕ} [Fact n.Prime] (c : (ZMod n)ˣ) :
    orderOf (-c⁻¹ : (ZMod n)ˣ) ∣ n - 1 ∧
      Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers (-c⁻¹)) (ZMod n)ˣ) =
        (n - 1) / orderOf (-c⁻¹ : (ZMod n)ˣ) := by
  have hp : n.Prime := Fact.out
  have hcard_units : Nat.card (ZMod n)ˣ = n - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hdvd : orderOf (-c⁻¹ : (ZMod n)ˣ) ∣ n - 1 := by
    rw [← hcard_units]
    exact orderOf_dvd_natCard (-c⁻¹)
  refine ⟨hdvd, ?_⟩
  let H := Subgroup.zpowers (-c⁻¹ : (ZMod n)ˣ)
  let e : MulAction.orbitRel.Quotient H (ZMod n)ˣ ≃ (ZMod n)ˣ ⧸ H :=
    Quotient.congr (Equiv.refl _) (fun x y ↦ by
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, QuotientGroup.leftRel_apply]
      constructor
      · rintro ⟨⟨g, hg⟩, rfl⟩
        change (g * y)⁻¹ * y ∈ H
        have hinv : (g * y)⁻¹ * y = g⁻¹ := by
          rw [mul_inv_rev, mul_comm y⁻¹ g⁻¹, mul_assoc, inv_mul_cancel, mul_one]
        rw [hinv]
        exact H.inv_mem hg
      · intro hxy
        refine ⟨⟨(x⁻¹ * y)⁻¹, H.inv_mem hxy⟩, ?_⟩
        change (x⁻¹ * y)⁻¹ * y = x
        rw [mul_inv_rev, inv_inv, mul_comm y⁻¹ x, mul_assoc, inv_mul_cancel, mul_one])
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup H
  rw [hcard_units, Nat.card_zpowers] at hlag
  have hord_pos : 0 < orderOf (-c⁻¹ : (ZMod n)ˣ) := orderOf_pos (-c⁻¹)
  rw [Nat.card_congr e]
  exact Nat.eq_of_mul_eq_mul_right hord_pos (hlag.symm.trans (Nat.div_mul_cancel hdvd).symm)

/-- For every odd prime `n` (`2 < n`) and `c ≠ 0, -1`, `X_{1, n, c}` is disconnected (vertex `0` is
isolated while `1 ≠ 0`), so `β_0(X_{1, n, c}; ℚ) ≥ 2` and `X_{1, n, c}` is not a `1`-hypertree. -/
theorem not_isHypertree_hyperpathComplex_one {n : ℕ} [Fact n.Prime] (hn2 : 2 < n)
    {c : ZMod n} (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) :
    ¬ (hyperpathComplex 1 n c).IsHypertree 1 := by
  intro htree
  let K := hyperpathComplex 1 n c
  have hfull := (K.isHypertree_iff_full_acyclic (by omega)).mp htree
  have hb0 : K.bettiNumber ℚ 0 = 1 := hfull.2.2.2.1
  -- Construct a linear functional `φ : OrderedSimplicialChain K ℚ 0 →ₗ[ℚ] ℚ × ℚ` vanishing on
  -- `im ∂_0` (`(z ↦ z {0}, z ↦ ∑_{v ≠ 0} z {v})`) that is surjective!
  let v0 : K.RealizationCell 0 := RealizationCell.vertex K 0
  let v1 : K.RealizationCell 0 := RealizationCell.vertex K 1
  have hv01 : v0 ≠ v1 := by
    intro h
    have hval := congrArg (fun d : K.RealizationCell 0 ↦ d.1.1) h
    simp only [v0, v1, RealizationCell.vertex_val, Finset.singleton_inj] at hval
    have h10 : (1 : ZMod n) ≠ 0 := by
      have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
      exact one_ne_zero
    exact h10 hval.symm
  let φ : TauCeti.OrderedSimplicialChain K ℚ 0 →ₗ[ℚ] ℚ × ℚ :=
    Finsupp.linearCombination ℚ (fun v : K.RealizationCell 0 ↦
      if v = v0 then ((1 : ℚ), (0 : ℚ)) else ((0 : ℚ), (1 : ℚ)))
  have hφ_bd : ∀ e : K.RealizationCell 1,
      φ (TauCeti.OrderedSimplicialChain.boundary (K := K) ℚ 0 (Finsupp.single e 1)) = 0 := by
    intro e
    have h0_not_mem : (0 : ZMod n) ∉ e.1.1 := by
      obtain ⟨x, hx0, hx_eq⟩ := (mem_hyperpathComplex_one_edge_iff hc0 hc_neg1 e.2).mp e.1.2
      rw [hx_eq]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨hx0.symm, fun h ↦ hx0 ?_⟩
      have hinv : -c⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hc0)
      exact (mul_eq_zero.mp h.symm).resolve_left hinv
    have hface_ne : ∀ j : Fin 2, e.face j ≠ v0 := by
      intro j hj
      have hsub := e.face_val_subset j
      rw [hj, RealizationCell.vertex_val, Finset.singleton_subset_iff] at hsub
      exact h0_not_mem hsub
    rw [TauCeti.OrderedSimplicialChain.boundary_single, Fin.sum_univ_two, map_add,
      map_smul, map_smul]
    simp [φ, Finsupp.linearCombination_single, hface_ne 0, hface_ne 1]
  have hrange_le : LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℚ 0) ≤
      LinearMap.ker φ := by
    rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker, ← z.sum_single]
    simp only [Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    rw [← Finsupp.smul_single_one, map_smul, map_smul, hφ_bd e, smul_zero]
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨a, b⟩
    refine ⟨Finsupp.single v0 a + Finsupp.single v1 b, ?_⟩
    simp [φ, Finsupp.linearCombination_single, hv01.symm]
  have hker_out : LinearMap.ker (K.orderedOutBoundary ℚ 0) = ⊤ := by ext x; simp
  let ψ : K.SimplicialHomology ℚ 0 →ₗ[ℚ] ℚ × ℚ :=
    Submodule.liftQ _ (φ.comp (LinearMap.ker (K.orderedOutBoundary ℚ 0)).subtype) (by
      rintro ⟨x, _⟩ hx
      rw [Submodule.mem_comap, Submodule.coe_subtype] at hx
      exact LinearMap.mem_ker.mp (hrange_le hx))
  have hψ_surj : Function.Surjective ψ := by
    intro p
    obtain ⟨w, rfl⟩ := hφ_surj p
    refine ⟨Submodule.Quotient.mk ⟨w, hker_out ▸ Submodule.mem_top⟩, rfl⟩
  have hle : Module.finrank ℚ (ℚ × ℚ) ≤ Module.finrank ℚ (K.SimplicialHomology ℚ 0) :=
    LinearMap.finrank_le_finrank_of_surjective hψ_surj
  rw [Module.finrank_prod, Module.finrank_self, ← K.bettiNumber_def ℚ 0, hb0] at hle
  omega

end OneDimensionalCase

/-! ### 4. Number-theoretic preliminaries on `𝔽_n^*` -/

/-- For prime `n`, `x ∈ 𝔽_n^*`, and any integer `j : ℤ`,
`orderOf (x ^ j) = orderOf x / gcd(|j|, orderOf x)`. -/
theorem orderOf_zpow_units_zmod {n : ℕ} [Fact n.Prime] (x : (ZMod n)ˣ) (j : ℤ) :
    orderOf (x ^ j) = orderOf x / Nat.gcd j.natAbs (orderOf x) := by
  rw [orderOf_zpow, Nat.gcd_comm]

/-- An element `x ∈ 𝔽_n^*` generates the multiplicative group `(ZMod n)ˣ` if and only if
`orderOf x = n - 1`. -/
theorem zpowers_eq_top_iff_orderOf {n : ℕ} [Fact n.Prime] (x : (ZMod n)ˣ) :
    Subgroup.zpowers x = ⊤ ↔ orderOf x = n - 1 := by
  have hp : n.Prime := Fact.out
  have hcard : Nat.card (ZMod n)ˣ = n - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  constructor
  · intro htop
    rw [← hcard, ← Nat.card_zpowers, htop, Subgroup.card_top]
  · intro hord
    have hmul := Subgroup.index_mul_card (Subgroup.zpowers x)
    rw [Nat.card_zpowers, hord, hcard] at hmul
    have hpos : 0 < n - 1 := Nat.sub_pos_of_lt hp.one_lt
    have hidx : (Subgroup.zpowers x).index = 1 :=
      Nat.eq_of_mul_eq_mul_right hpos (hmul.trans (one_mul _).symm)
    exact Subgroup.index_eq_one.mp hidx

/-- For prime `n`, the multiplicative group `𝔽_n^* = (ZMod n)ˣ` has `φ(n - 1)` generators
(elements of order `n - 1`). -/
theorem card_generators_units_zmod {n : ℕ} [Fact n.Prime] :
    (Finset.univ.filter (fun x : (ZMod n)ˣ ↦ orderOf x = n - 1)).card =
      Nat.totient (n - 1) := by
  have hp : n.Prime := Fact.out
  have hcard : Fintype.card (ZMod n)ˣ = n - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hdvd : n - 1 ∣ Fintype.card (ZMod n)ˣ := by rw [hcard]
  exact IsCyclic.card_orderOf_eq_totient hdvd

/-! ### 5. `2`-dimensional boundary matrix criteria and Running Example `X_{2, 13, 5}` -/

section TwoDimensionalAndRunningExample

/-- For prime `n` and `c ∈ 𝔽_n` with `c ≠ -2` and `c ≠ 1`, `X_{2, n, c}` is a `2`-hypertree if and
only if its rational boundary operator matrix `A_{n, c} = boundaryOperatorMatrix 2 n c` has rank
`C(n - 1, 2)`. -/
theorem isHypertree_two_iff_rank_eq {n : ℕ} [Fact n.Prime] {c : ZMod n}
    (hc_neg2 : c ≠ -2) (hc1 : c ≠ 1)
    [Fintype ((hyperpathComplex 2 n c).RealizationCell 2)] :
    (hyperpathComplex 2 n c).IsHypertree 2 ↔
      (boundaryOperatorMatrix 2 n c).rank = (n - 1).choose 2 := by
  have hdim := isAtMostDim_hyperpathComplex (d := 2) (n := n) (by omega) c
  have hskel := hasFullSkeleton_hyperpathComplex (d := 2) (n := n) (by omega) c
  have hc_neg : c ≠ -((2 : ℕ) : ZMod n) := by simpa using hc_neg2
  have hcard : Nat.card ((hyperpathComplex 2 n c).RealizationCell 2) =
      (Fintype.card (ZMod n) - 1).choose 2 := by
    rw [ZMod.card]
    exact card_realizationCell_hyperpathComplex (by omega) hc_neg hc1
  rw [isHypertree_iff_rank_boundaryMatrix (by omega) hdim hskel hcard, ZMod.card,
    boundaryOperatorMatrix_two]

/-- For prime `n` and `c ∈ 𝔽_n` with `c ≠ 0, 1, -2`, `X_{2, n, c}` is a `2`-hyperpath if and only
if its rational boundary operator matrix `A_{n, c} = boundaryOperatorMatrix 2 n c` has full column
rank `C(n - 1, 2)`. -/
theorem isHyperpath_two_iff_rank_eq {n : ℕ} [Fact n.Prime] {c : ZMod n}
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc_neg2 : c ≠ -2)
    [Fintype ((hyperpathComplex 2 n c).RealizationCell 2)] :
    (hyperpathComplex 2 n c).IsHyperpath 2 ↔
      (boundaryOperatorMatrix 2 n c).rank = (n - 1).choose 2 := by
  rw [isHyperpath_iff_isHypertree_hyperpathComplex (by omega) hc0,
    isHypertree_two_iff_rank_eq hc_neg2 hc1]

/-- For prime `n` and `c ∈ 𝔽_n` with `c ≠ -2` and `c ≠ 1`, `X_{2, n, c}` is a `2`-hypertree if and
only if `H_2(X_{2, n, c}; ℚ)` (the right kernel of `∂_2`) is trivial. -/
theorem isHypertree_two_iff_ker_eq_bot {n : ℕ} [Fact n.Prime] {c : ZMod n}
    (hc_neg2 : c ≠ -2) (hc1 : c ≠ 1) :
    (hyperpathComplex 2 n c).IsHypertree 2 ↔
      LinearMap.ker
        (TauCeti.OrderedSimplicialChain.boundary (K := hyperpathComplex 2 n c) ℚ 1) = ⊥ := by
  have hdim := isAtMostDim_hyperpathComplex (d := 2) (n := n) (by omega) c
  have hskel := hasFullSkeleton_hyperpathComplex (d := 2) (n := n) (by omega) c
  have hc_neg : c ≠ -((2 : ℕ) : ZMod n) := by simpa using hc_neg2
  have hcard : Nat.card ((hyperpathComplex 2 n c).RealizationCell 2) =
      (Fintype.card (ZMod n) - 1).choose 2 := by
    rw [ZMod.card]
    exact card_realizationCell_hyperpathComplex (by omega) hc_neg hc1
  exact isHypertree_iff_ker_eq_bot (by omega) hdim hskel hcard

/-- Running Example (`d = 2, n = 13, c = 5`): `X_{2, 13, 5}` has `C(12, 2) = 66` `2`-faces. -/
theorem card_realizationCell_hyperpathComplex_2_13_5 :
    Nat.card ((hyperpathComplex 2 13 5).RealizationCell 2) = 66 := by
  have h1 : (5 : ZMod 13) ≠ -((2 : ℕ) : ZMod 13) := by decide
  have h2 : (5 : ZMod 13) ≠ 1 := by decide
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  rw [card_realizationCell_hyperpathComplex (by omega) h1 h2]
  decide

/-- Running Example (`d = 2, n = 13, c = 5`): `{0, 1, 5}`, `{2, 3, 12}`, and `{2, 9, 3}` are
`2`-faces in `X_{2, 13, 5}`. -/
theorem runningExample_2_13_5_faces :
    ({0, 1, 5} : Finset (ZMod 13)) ∈ hyperpathComplex 2 13 5 ∧
      ({2, 3, 12} : Finset (ZMod 13)) ∈ hyperpathComplex 2 13 5 ∧
      ({2, 9, 3} : Finset (ZMod 13)) ∈ hyperpathComplex 2 13 5 := by
  decide

private theorem faceDegree_two_pair_eq_card_filter {n : ℕ} [NeZero n] (c a b : ZMod n)
    (hab : a ≠ b) :
    (hyperpathComplex 2 n c).faceDegree 2 ({a, b} : Finset (ZMod n)) =
      ((Finset.univ : Finset (ZMod n)).filter (fun y ↦ y ≠ a ∧ y ≠ b ∧
        IsLinearHyperpathFace c ({a, b, y} : Finset (ZMod n)))).card := by
  classical
  rw [faceDegree_eq_card_filter]
  let S := (Finset.univ : Finset (ZMod n)).filter (fun y ↦ y ≠ a ∧ y ≠ b ∧
    IsLinearHyperpathFace c ({a, b, y} : Finset (ZMod n)))
  have hcard3 : ∀ y : ZMod n, y ≠ a → y ≠ b → ({a, b, y} : Finset (ZMod n)).card = 3 :=
    fun y hya hyb ↦ by
      have h1 : a ∉ ({b, y} : Finset (ZMod n)) := by simp [hab, hya.symm]
      change (insert a ({b, y} : Finset (ZMod n))).card = 3
      rw [Finset.card_insert_of_notMem h1, Finset.card_pair hyb.symm]
  have hinj : Set.InjOn (fun y : ZMod n ↦ ({a, b, y} : Finset (ZMod n))) S := by
    intro y₁ hy₁ y₂ _ heq
    obtain ⟨_, h₁a, h₁b, _⟩ := Finset.mem_filter.mp hy₁
    have hmem : y₁ ∈ ({a, b, y₂} : Finset (ZMod n)) := by
      change ({a, b, y₁} : Finset (ZMod n)) = {a, b, y₂} at heq
      exact heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self y₁))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact False.elim (h₁a rfl)
    · exact False.elim (h₁b rfl)
    · rfl
  have heq : Finset.univ.filter (fun σ : Finset (ZMod n) ↦
        σ ∈ hyperpathComplex 2 n c ∧ σ.card = 3 ∧ ({a, b} : Finset (ZMod n)) ⊆ σ) =
      S.image (fun y ↦ ({a, b, y} : Finset (ZMod n))) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_image]
    constructor
    · rintro ⟨hmem, hcard, hsub⟩
      have hlin := (mem_hyperpathComplex_iff_of_card_eq (by omega) hcard).mp hmem
      have hdiff : (σ \ {a, b}).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub, hcard, Finset.card_pair hab]
      obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hdiff
      obtain ⟨hyσ, hynot⟩ := Finset.mem_sdiff.mp (by rw [hy_eq]; simp : y ∈ σ \ {a, b})
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hynot
      have hσ_eq : ({a, b, y} : Finset (ZMod n)) = σ :=
        Finset.eq_of_subset_of_card_le (fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact hsub (by simp)
          · exact hsub (by simp)
          · exact hyσ) (by rw [hcard3 y hynot.1 hynot.2, hcard])
      exact ⟨y, ⟨hynot.1, hynot.2, hσ_eq.symm ▸ hlin⟩, hσ_eq⟩
    · rintro ⟨y, ⟨hya, hyb, hlin⟩, rfl⟩
      have hc3 := hcard3 y hya hyb
      exact ⟨(mem_hyperpathComplex_iff_of_card_eq (by omega) hc3).mpr hlin, hc3, fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto⟩
  rw [heq, Finset.card_image_of_injOn hinj]

/-- Running Example (`d = 2, n = 13, c = 5`): the edge `{1, 5}` lies in `3` `2`-faces of
`X_{2, 13, 5}`, namely `{5, 1, 4}`, `{0, 1, 5}`, and `{5, 3, 1}`. -/
theorem faceDegree_runningExample_1_5 :
    ({5, 1, 4} : Finset (ZMod 13)) ∈ hyperpathComplex 2 13 5 ∧
      ({5, 3, 1} : Finset (ZMod 13)) ∈ hyperpathComplex 2 13 5 ∧
      (hyperpathComplex 2 13 5).faceDegree 2 ({1, 5} : Finset (ZMod 13)) = 3 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [faceDegree_two_pair_eq_card_filter 5 1 5 (by decide)]
  decide

/-- Running Example (`d = 2, n = 13, c = 5`): the edge `{1, 4}` lies in `2` `2`-faces of
`X_{2, 13, 5}`, namely `{1, 4, 12}` and `{5, 1, 4}`. -/
theorem faceDegree_runningExample_1_4 :
    ({1, 4, 12} : Finset (ZMod 13)) ∈ hyperpathComplex 2 13 5 ∧
      ({5, 1, 4} : Finset (ZMod 13)) ∈ hyperpathComplex 2 13 5 ∧
      (hyperpathComplex 2 13 5).faceDegree 2 ({1, 4} : Finset (ZMod 13)) = 2 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [faceDegree_two_pair_eq_card_filter 5 1 4 (by decide)]
  decide

/-- Running Example (`d = 2, n = 13, c = 5`): although `(4 : ZMod 13) + 4 + 5 * 1 = 0`, the repeated
tuple `{4, 4, 1} = {4, 1}` has cardinality `2 < 3` and therefore does not yield a `2`-face. -/
theorem runningExample_nonface_4_1 :
    (4 : ZMod 13) + 4 + 5 * 1 = 0 ∧
      ({4, 4, 1} : Finset (ZMod 13)).card = 2 := by
  decide

end TwoDimensionalAndRunningExample

end Papers.arxiv_2011_09936
