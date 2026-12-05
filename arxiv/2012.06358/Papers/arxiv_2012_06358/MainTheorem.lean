module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Bellin, "Degrees in random uniform
   minimal factorizations", arXiv:2012.06358, https://arxiv.org/abs/2012.06358, DOI:
   https://doi.org/10.1016/j.disc.2021.112715. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2012_06358.SecondGenFunc

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Exact Joint Degree Distribution and Asymptotic Law in Uniform Minimal Factorizations

This module completes, under standard Lean axioms, the exact enumeration and probability law of
the joint occurrence counts `(\mathbb{T}_1^{(n)}, \mathbb{T}_2^{(n)})` of vertices `1` and `2` in a
uniform random minimal factorization of the `n`-cycle (`arXiv:2012.06358`, Section 1 and
Section 4.3), together with the Féray–Kortchemski asymptotic limit as `n \to \infty` and concrete
benchmark evaluations:

1. **Joint degree counts and uniform probabilities**: fiber counts on `\mathfrak{M}_n` and
   `\mathfrak{C}_n`, transfer along `factorizationToCayleyEquiv`, degree positivity (`2 ≤ n`),
   uniform-measure ratio `p_{i,j}^n = \mathrm{count} / n^{n-2}`, and `[x^i y^j] G_n(x, y, 1)`.
2. **Bivariate coefficient extraction in `(MvPolynomial (Fin 2) ℚ)⟦X⟧`**: expanding
   `expNegMulLambertWNeg r`, cancelling `Y_0 - X_0` via `geom_sum₂_mul`, and extracting
   `[X_0^i X_1^j]` (`expNegMulLambertWNeg_one_mul_jointDegreeEgf`).
3. **Exact finite-`n` joint distribution**: closed-form laws on `\mathfrak{M}_{n+1}` (`i + j ≤ n`),
   interior `\mathfrak{M}_n` (`i + j < n`), boundary `1 / n^{n-2}` (`n = i + j`), vanishing above
   `n` (`n < i + j`), and random-variable pushforward form.
4. **Féray–Kortchemski asymptotic limit (`tendsto_prob_statT`)**: convergence as `n \to \infty` to
   `e^{-2} ((i + j - 2) / (i + j - 1)! + (i + j - 1) / (i! j!) - (i + j - 1) / (i + j)!)`.
5. **Counterexamples and intended-domain benchmarks**: explicit verification at
   `(n, i, j) = (2, 1, 1), (3, 1, 1), (4, 1, 2), (5, 2, 2)`.

## Main declarations

- `jointDegreeCount`, `jointTreeDegreeCount`, `jointDegreeCount_eq_jointTreeDegreeCount`,
  `jointDegreeProb`, `jointDegreeProb_eq_count_div`, `jointDegreeProb_eq_cayleyTree`,
  `coeff_evalGenG_z_one`
- `expNegMulLambertWNeg_one_mul_jointDegreeEgf`, `jointDegreeCount_succ_eq_rat`
- `prob_statT_succ_eq`, `jointDegreeProb_succ_eq`, `prob_statT_eq_of_lt`,
  `jointDegreeCount_add_self`, `prob_statT_eq_of_add_eq`, `prob_statT_eq`,
  `jointDegreeCount_eq_zero_of_lt`, `prob_statT_eq_zero_of_lt`,
  `prob_random_minimalFactorization_statT_eq`
- `tendsto_prob_statT`
- `paperUnshiftedFormula`, `unrepaired_main_formula_false_three_one_one`,
  `unrepaired_main_formula_false_two_one_one`, `jointDegreeCount_four_one_two`,
  `jointDegreeProb_four_one_two`, `jointDegreeCount_five_two_two`, `jointDegreeProb_five_two_two`,
  `exists_minimalFactorization_five_two_two`

## Source correspondence

Source file: `main.tex` (`arXiv:2012.06358`)

- Section 1 (Introduction, lines 73–86): `prob_statT_succ_eq`, `prob_statT_eq_of_lt`,
  `prob_statT_eq_of_add_eq`, `prob_statT_eq`, `prob_random_minimalFactorization_statT_eq`,
  `tendsto_prob_statT`.
- Section 4.3 (`proof main thm`, lines 601–653): `jointDegreeProb`,
  `jointDegreeProb_eq_cayleyTree`, `coeff_evalGenG_z_one`,
  `expNegMulLambertWNeg_one_mul_jointDegreeEgf`, `jointDegreeCount_succ_eq_rat`.

## Formalization Notes

In `main.tex` (`arXiv:2012.06358`), Section 1 (lines 78–85) and
Section 4.3 (lines 620–652), extracting the coefficient `[t^n]` from the generating series
`\sum_{n \ge 1} p_{i,j}^{n+1} \frac{(n+1)^{n-1}}{n!} t^n` determines
`p_{i,j}^{n+1} = \mathbb{P}(\mathbb{T}_1^{(n+1)} = i, \mathbb{T}_2^{(n+1)} = j)` rather than
`p_{i,j}^n = \mathbb{P}(\mathbb{T}_1^{(n)} = i, \mathbb{T}_2^{(n)} = j)` (`prob_statT_succ_eq`).
Consequently, on `\mathfrak{M}_n` the joint law is obtained by shifting `n \mapsto n - 1` in the
interior regime `i + j < n` (`prob_statT_eq_of_lt`) and equals `1 / n^{n-2}` at the boundary
`n = i + j` (`prob_statT_eq_of_add_eq`). In particular, at `(n, i, j) = (3, 1, 1)` (where all
exponents are nonnegative) the true probability is `1 / 3` whereas the unshifted formula evaluates
to `3 / 16 = p_{1,1}^4` (`unrepaired_main_formula_false_three_one_one`), and at the boundary
`(n, i, j) = (2, 1, 1)` the true probability is `1` whereas the unshifted formula evaluates to
`1 / 3 = p_{1,1}^3` (`unrepaired_main_formula_false_two_one_one`). In addition, the intermediate
Section 4.3 displays (lines 625 and 629) write `+ (-W(-t))^{i+j} / (i+j)!` in place of
`- (-W(-t))^{i+j} / (i+j)!` (`expNegMulLambertWNeg_one_mul_jointDegreeEgf`).
-/

@[expose] public section

open scoped PowerSeries

namespace Papers.arxiv_2012_06358

/-! ### 1. Joint Degree Counts and Uniform Probabilities -/

/-- Number of minimal factorizations `f ∈ \mathfrak{M}_n` in which `1` appears `i` times and `2`
appears `j` times. -/
noncomputable def jointDegreeCount (n i j : ℕ) : ℕ :=
  (Finset.univ.filter fun f : MinimalFactorization n ↦ statT f 1 = i ∧ statT f 2 = j).card

theorem jointDegreeCount_def (n i j : ℕ) :
    jointDegreeCount n i j =
      (Finset.univ.filter fun f : MinimalFactorization n ↦ statT f 1 = i ∧ statT f 2 = j).card :=
  rfl

/-- Number of Cayley trees `t ∈ \mathfrak{C}_n` with `\deg_1(t) = i` and `\deg'_2(t) = j`. -/
noncomputable def jointTreeDegreeCount (n i j : ℕ) : ℕ :=
  (Finset.univ.filter fun t : CayleyTree n ↦ treeDeg t 1 = i ∧ degPrimeTwo t = j).card

theorem jointTreeDegreeCount_def (n i j : ℕ) :
    jointTreeDegreeCount n i j =
      (Finset.univ.filter fun t : CayleyTree n ↦ treeDeg t 1 = i ∧ degPrimeTwo t = j).card := rfl

/-- Bijective equality between joint transposition-degree counts on `\mathfrak{M}_n` and joint
`(deg_1, deg'_2)` counts on `\mathfrak{C}_n` for `2 ≤ n`. -/
theorem jointDegreeCount_eq_jointTreeDegreeCount {n : ℕ} (hn : 2 ≤ n) (i j : ℕ) :
    jointDegreeCount n i j = jointTreeDegreeCount n i j := by
  rw [jointDegreeCount_def, jointTreeDegreeCount_def]
  let e := factorizationToCayleyEquiv hn
  refine Finset.card_bij (fun f _ ↦ e f) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
  · intro f hf; rw [Finset.mem_filter] at hf ⊢
    exact ⟨Finset.mem_univ _, (statT_one_eq_treeDeg hn f).symm.trans hf.2.1,
      (statT_two_eq_degPrimeTwo hn f).symm.trans hf.2.2⟩
  · intro t ht; rw [Finset.mem_filter] at ht
    refine ⟨e.symm t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, e.apply_symm_apply t⟩
    · rw [statT_one_eq_treeDeg hn, show factorizationToCayleyEquiv hn (e.symm t) = t from
        e.apply_symm_apply t, ht.2.1]
    · rw [statT_two_eq_degPrimeTwo hn, show factorizationToCayleyEquiv hn (e.symm t) = t from
        e.apply_symm_apply t, ht.2.2]

private lemma walk_nonempty_neighborSet {V : Type*} {G : SimpleGraph V} :
    ∀ {u w : V}, u ≠ w → G.Walk u w → (G.neighborSet u).Nonempty
  | _, _, hne, .nil => (hne rfl).elim
  | _, _, _, .cons hadj _ => ⟨_, hadj⟩

private lemma treeDeg_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) (t : CayleyTree n) (v : vertexSet n) :
    1 ≤ treeDeg t v.1 := by
  rw [treeDeg_coe]
  obtain ⟨w, hvw⟩ : ∃ w : vertexSet n, v ≠ w := by
    by_cases hv1 : v.1 = 1
    · exact ⟨⟨2, two_mem_vertexSet hn⟩, fun h ↦ by
        have hval := congrArg Subtype.val h; dsimp only at hval; omega⟩
    · exact ⟨⟨1, one_mem_vertexSet (by omega)⟩, fun h ↦ hv1 (congrArg Subtype.val h)⟩
  obtain ⟨p⟩ := t.2.connected.preconnected v w
  exact (Set.ncard_pos (Set.toFinite _)).mpr (walk_nonempty_neighborSet hvw p)

/-- Vertex `1` appears at least once in any minimal factorization on `2 ≤ n` elements. -/
theorem statT_one_pos {n : ℕ} (hn : 2 ≤ n) (f : MinimalFactorization n) : 1 ≤ statT f 1 := by
  rw [statT_one_eq_treeDeg hn]; exact treeDeg_pos_of_two_le hn _ ⟨1, one_mem_vertexSet (by omega)⟩

/-- Vertex `2` appears at least once in any minimal factorization on `2 ≤ n` elements. -/
theorem statT_two_pos {n : ℕ} (hn : 2 ≤ n) (f : MinimalFactorization n) : 1 ≤ statT f 2 := by
  rw [statT_two_eq_degPrimeTwo hn, degPrimeTwo_of_two_le hn]
  exact treeDeg_pos_of_two_le hn _ (lastGreedyVertex hn _)

/-- Probability `p_{i,j}^n = \mathbb{P}(\mathbb{T}_1^{(n)} = i, \mathbb{T}_2^{(n)} = j)` under the
uniform probability measure on `MinimalFactorization n`. -/
noncomputable def jointDegreeProb (n i j : ℕ) : ℝ :=
  (ProbabilityTheory.uniformOn (Set.univ : Set (MinimalFactorization n))).real
    {f | statT f 1 = i ∧ statT f 2 = j}

theorem jointDegreeProb_def (n i j : ℕ) :
    jointDegreeProb n i j =
      (ProbabilityTheory.uniformOn (Set.univ : Set (MinimalFactorization n))).real
        {f | statT f 1 = i ∧ statT f 2 = j} := rfl

private lemma uniformOn_univ_real_eq_card_div {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (P : α → Prop) [DecidablePred P] :
    (ProbabilityTheory.uniformOn (Set.univ : Set α)).real {x | P x} =
      ((Finset.univ.filter P).card : ℝ) / (Fintype.card α : ℝ) := by
  rw [MeasureTheory.measureReal_def, ProbabilityTheory.uniformOn_univ,
    MeasureTheory.Measure.count_apply_finite _ (Set.toFinite _), ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  congr 2
  exact Finset.card_bij (fun x _ ↦ x)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩)
    (fun _ _ _ _ h ↦ h) (fun x hx ↦ ⟨x, by simpa using (Finset.mem_filter.mp hx).2, rfl⟩)

/-- Ratio formula `p_{i,j}^n = \mathrm{jointDegreeCount}\ n\ i\ j / n^{n - 2}` for `2 ≤ n`. -/
theorem jointDegreeProb_eq_count_div {n : ℕ} (hn : 2 ≤ n) (i j : ℕ) :
    jointDegreeProb n i j = (jointDegreeCount n i j : ℝ) / (n : ℝ) ^ (n - 2) := by
  classical
  rw [jointDegreeProb_def, uniformOn_univ_real_eq_card_div, card_minimalFactorization hn,
    Nat.cast_pow, jointDegreeCount_def]

/-- Reformulation of `jointDegreeProb n i j` (`2 ≤ n`) as the uniform probability on `CayleyTree n`
that `\deg_1(T_n) = i` and `\deg'_2(T_n) = j`. -/
theorem jointDegreeProb_eq_cayleyTree {n : ℕ} (hn : 2 ≤ n) (i j : ℕ) :
    jointDegreeProb n i j =
      (ProbabilityTheory.uniformOn (Set.univ : Set (CayleyTree n))).real
        {t | treeDeg t 1 = i ∧ degPrimeTwo t = j} := by
  classical
  rw [jointDegreeProb_eq_count_div hn, uniformOn_univ_real_eq_card_div,
    card_cayleyTree (by omega), Nat.cast_pow, jointDegreeCount_eq_jointTreeDegreeCount hn,
    jointTreeDegreeCount_def]

private noncomputable abbrev bivarX : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
private noncomputable abbrev bivarY : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
private noncomputable abbrev bivarDeg (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j

private lemma coeff_bivar_monomial (u v i j : ℕ) :
    (bivarX ^ u * bivarY ^ v).coeff (bivarDeg i j) = if u = i ∧ v = j then 1 else 0 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
  have heq_iff : bivarDeg u v = bivarDeg i j ↔ u = i ∧ v = j := by
    refine ⟨fun h ↦ ?_, fun ⟨hu, hv⟩ ↦ by subst hu hv; rfl⟩
    have h0 := DFunLike.congr_fun h 0; have h1 := DFunLike.congr_fun h 1
    simp only [bivarDeg, Finsupp.add_apply, Finsupp.single_apply] at h0 h1
    exact ⟨by simpa using h0, by simpa using h1⟩
  simp [bivarDeg, heq_iff]

/-- Bivariate monomial extraction `[X_0^i X_1^j] G_n(X_0, X_1, 1) = jointDegreeCount n i j` in
`MvPolynomial (Fin 2) ℚ`. -/
theorem coeff_evalGenG_z_one (n i j : ℕ) :
    (evalGenG n (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) (MvPolynomial.X 1) 1).coeff
      (Finsupp.single 0 i + Finsupp.single 1 j) = (jointDegreeCount n i j : ℚ) := by
  rw [evalGenG_def, MvPolynomial.coeff_sum]
  simp only [one_pow, mul_one, coeff_bivar_monomial, Finset.sum_boole, jointDegreeCount_def]

/-! ### 2. Bivariate Coefficient Extraction in `(MvPolynomial (Fin 2) ℚ)⟦X⟧` -/

private lemma coeff_pow_eq_zero_of_lt {R : Type*} [CommSemiring R] {f : R⟦X⟧}
    (hf0 : PowerSeries.constantCoeff f = 0) :
    ∀ {k m : ℕ}, m < k → PowerSeries.coeff m (f ^ k) = 0
  | 0, _, hmk => (Nat.not_lt_zero _ hmk).elim
  | k + 1, m, hmk => by
    rw [pow_succ', PowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hsum : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
    rcases eq_or_ne p.1 0 with hp1 | hp1
    · rw [hp1, PowerSeries.coeff_zero_eq_constantCoeff, hf0, zero_mul]
    · rw [coeff_pow_eq_zero_of_lt hf0 (by omega : p.2 < k), mul_zero]

private lemma coeff_pow_self_of_coeff_one {R : Type*} [CommSemiring R] {f : R⟦X⟧}
    (hf0 : PowerSeries.constantCoeff f = 0) (hf1 : PowerSeries.coeff 1 f = 1) :
    ∀ k : ℕ, PowerSeries.coeff k (f ^ k) = 1
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ', PowerSeries.coeff_mul, Finset.sum_eq_single (1, k) (fun p hp hne ↦ ?_)
      (fun h ↦ (h (Finset.mem_antidiagonal.mpr (Nat.add_comm 1 k))).elim),
      hf1, coeff_pow_self_of_coeff_one hf0 hf1 k, one_mul]
    have hsum : p.1 + p.2 = k + 1 := Finset.mem_antidiagonal.mp hp
    rcases eq_or_ne p.1 0 with hp1 | hp1
    · rw [hp1, PowerSeries.coeff_zero_eq_constantCoeff, hf0, zero_mul]
    · rcases eq_or_ne p.1 1 with hp1' | hp1'
      · exact (hne (Prod.ext hp1' (by omega))).elim
      · rw [coeff_pow_eq_zero_of_lt hf0 (by omega : p.2 < k), mul_zero]

private lemma coeff_expNegMulLambertWNeg_bivarPoly (r : MvPolynomial (Fin 2) ℚ) (m : ℕ) :
    PowerSeries.coeff m (expNegMulLambertWNeg r) =
      ∑ k ∈ Finset.range (m + 1), MvPolynomial.C ((1 / (k.factorial : ℚ)) *
        PowerSeries.coeff m (PowerSeries.rootedTreeSeries ℚ ^ k)) * r ^ k := by
  let b : (MvPolynomial (Fin 2) ℚ)⟦X⟧ :=
    PowerSeries.C r * PowerSeries.rootedTreeSeries (MvPolynomial (Fin 2) ℚ)
  have hb0 : PowerSeries.constantCoeff b = 0 := by simp [b]
  have hpow : ∀ k : ℕ, b ^ k = PowerSeries.C (r ^ k) *
      (PowerSeries.rootedTreeSeries ℚ ^ k).map
        (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 2) ℚ) := fun k ↦ by
    have hmap := (PowerSeries.map_rootedTreeSeries
      (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 2) ℚ)).symm
    rw [show b = PowerSeries.C r * PowerSeries.rootedTreeSeries _ from rfl, mul_pow,
      ← map_pow PowerSeries.C r k, hmap, ← map_pow]
  have hcoeff_b : ∀ k : ℕ, PowerSeries.coeff m (b ^ k) =
      MvPolynomial.C (PowerSeries.coeff m (PowerSeries.rootedTreeSeries ℚ ^ k)) * r ^ k :=
    fun k ↦ by rw [hpow k, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, mul_comm]
  rw [expNegMulLambertWNeg_def, PowerSeries.coeff_subst' (.of_constantCoeff_zero' hb0) _ m,
    finsum_eq_sum_of_support_subset _ (s := Finset.range (m + 1))]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PowerSeries.coeff_exp, hcoeff_b k, Algebra.smul_def]
    change MvPolynomial.C (1 / (k.factorial : ℚ)) *
        (MvPolynomial.C (PowerSeries.coeff m (PowerSeries.rootedTreeSeries ℚ ^ k)) * r ^ k) = _
    rw [← mul_assoc, ← map_mul]
  · intro k hk; rw [Function.mem_support] at hk; by_contra hmem
    rw [Finset.mem_coe, Finset.mem_range, not_lt] at hmem
    exact hk (by rw [coeff_pow_eq_zero_of_lt hb0 (by omega : m < k), smul_zero])

private lemma coeff_div_sub_bivarPoly (m : ℕ) :
    let c : ℕ → ℚ := fun k ↦
      (1 / (k.factorial : ℚ)) * PowerSeries.coeff m (PowerSeries.rootedTreeSeries ℚ ^ k)
    PowerSeries.coeff m
        (expNegMulLambertWNeg (1 : MvPolynomial (Fin 2) ℚ) * genGEgf bivarX bivarY 1) =
      bivarX * bivarY * (∑ k ∈ Finset.range (m + 1),
          MvPolynomial.C (c k) * ∑ a ∈ Finset.range k, bivarY ^ a * bivarX ^ (k - 1 - a)) -
        (∑ k ∈ Finset.range (m + 1),
          MvPolynomial.C (c k) * ∑ a ∈ Finset.range (k + 1), bivarY ^ a * bivarX ^ (k - a)) +
        ∑ k ∈ Finset.range (m + 1), MvPolynomial.C (c k) * (bivarX + bivarY) ^ k := by
  dsimp only
  let c : ℕ → ℚ := fun k ↦
    (1 / (k.factorial : ℚ)) * PowerSeries.coeff m (PowerSeries.rootedTreeSeries ℚ ^ k)
  have hYX_ne : bivarY - bivarX ≠ 0 := fun h ↦ by
    have hev := congrArg (MvPolynomial.eval ![(0 : ℚ), 1]) h; norm_num [bivarX, bivarY] at hev
  apply mul_left_cancel₀ hYX_ne
  have hm := congrArg (PowerSeries.coeff m) sub_mul_expNegMulLambertWNeg_one_mul_genGEgf_z_one
  rw [PowerSeries.coeff_C_mul, map_add, map_add, PowerSeries.coeff_C_mul, map_sub, map_sub,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    coeff_expNegMulLambertWNeg_bivarPoly bivarY m, coeff_expNegMulLambertWNeg_bivarPoly bivarX m,
    coeff_expNegMulLambertWNeg_bivarPoly (bivarX + bivarY) m] at hm
  change (bivarY - bivarX) * PowerSeries.coeff m
    (expNegMulLambertWNeg (1 : MvPolynomial (Fin 2) ℚ) * genGEgf bivarX bivarY 1) = _ at hm
  rw [hm]
  have h1 : bivarX * bivarY * (∑ k ∈ Finset.range (m + 1), MvPolynomial.C (c k) * bivarY ^ k -
        ∑ k ∈ Finset.range (m + 1), MvPolynomial.C (c k) * bivarX ^ k) =
      (bivarY - bivarX) * (bivarX * bivarY * ∑ k ∈ Finset.range (m + 1),
        MvPolynomial.C (c k) * ∑ a ∈ Finset.range k, bivarY ^ a * bivarX ^ (k - 1 - a)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      linear_combination -bivarX * bivarY * MvPolynomial.C (c k) * geom_sum₂_mul bivarY bivarX k
  have h2 : bivarX * (∑ k ∈ Finset.range (m + 1), MvPolynomial.C (c k) * bivarX ^ k) -
        bivarY * (∑ k ∈ Finset.range (m + 1), MvPolynomial.C (c k) * bivarY ^ k) =
      -(bivarY - bivarX) * ∑ k ∈ Finset.range (m + 1),
        MvPolynomial.C (c k) * ∑ a ∈ Finset.range (k + 1), bivarY ^ a * bivarX ^ (k - a) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hg := geom_sum₂_mul bivarY bivarX (k + 1)
    simp only [Nat.add_sub_cancel, pow_succ'] at hg
    linear_combination MvPolynomial.C (c k) * hg
  rw [h1, h2]; ring

private lemma coeff_first_geom_bivar {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (k : ℕ) :
    (bivarX * bivarY * ∑ a ∈ Finset.range k, bivarY ^ a * bivarX ^ (k - 1 - a)).coeff
      (bivarDeg i j) = if k = i + j - 1 then 1 else 0 := by
  rw [Finset.mul_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ a ∈ Finset.range k,
      (bivarX * bivarY * (bivarY ^ a * bivarX ^ (k - 1 - a))).coeff (bivarDeg i j) =
        if k = i + j - 1 ∧ a = j - 1 then 1 else 0 := fun a ha ↦ by
    have hak : a < k := Finset.mem_range.mp ha
    have hmul : bivarX * bivarY * (bivarY ^ a * bivarX ^ (k - 1 - a)) =
        bivarX ^ (k - 1 - a + 1) * bivarY ^ (a + 1) := by simp only [pow_succ]; ring
    rw [hmul, coeff_bivar_monomial]
    simp [show (k - 1 - a + 1 = i ∧ a + 1 = j) ↔ (k = i + j - 1 ∧ a = j - 1) by omega]
  rw [Finset.sum_congr rfl hterm]; split_ifs with hk
  · subst hk
    rw [Finset.sum_eq_single (j - 1) (fun a _ hne ↦ by simp [hne])
      (fun hmem ↦ (hmem (Finset.mem_range.mpr (by omega))).elim)]; simp
  · exact Finset.sum_eq_zero fun a _ ↦ by simp [hk]

private lemma coeff_second_geom_bivar (i j k : ℕ) :
    (∑ a ∈ Finset.range (k + 1), bivarY ^ a * bivarX ^ (k - a)).coeff (bivarDeg i j) =
      if k = i + j then 1 else 0 := by
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ a ∈ Finset.range (k + 1),
      (bivarY ^ a * bivarX ^ (k - a)).coeff (bivarDeg i j) =
        if k = i + j ∧ a = j then 1 else 0 := fun a ha ↦ by
    have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [mul_comm, coeff_bivar_monomial]
    simp [show (k - a = i ∧ a = j) ↔ (k = i + j ∧ a = j) by omega]
  rw [Finset.sum_congr rfl hterm]; split_ifs with hk
  · subst hk
    rw [Finset.sum_eq_single j (fun a _ hne ↦ by simp [hne])
      (fun hmem ↦ (hmem (Finset.mem_range.mpr (by omega))).elim)]; simp
  · exact Finset.sum_eq_zero fun a _ ↦ by simp [hk]

private lemma coeff_add_pow_bivar (i j k : ℕ) :
    ((bivarX + bivarY) ^ k).coeff (bivarDeg i j) =
      if k = i + j then ((i + j).choose i : ℚ) else 0 := by
  rw [add_pow, MvPolynomial.coeff_sum]
  have hterm : ∀ a ∈ Finset.range (k + 1),
      (bivarX ^ a * bivarY ^ (k - a) * (k.choose a : MvPolynomial (Fin 2) ℚ)).coeff
        (bivarDeg i j) = if k = i + j ∧ a = i then ((i + j).choose i : ℚ) else 0 := fun a ha ↦ by
    have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [show (k.choose a : MvPolynomial (Fin 2) ℚ) = MvPolynomial.C (k.choose a : ℚ) by simp,
      mul_comm _ (MvPolynomial.C _), MvPolynomial.coeff_C_mul, coeff_bivar_monomial]
    have hiff : (a = i ∧ k - a = j) ↔ (k = i + j ∧ a = i) := by omega
    split_ifs with h1 h2 h2
    · obtain ⟨rfl, rfl⟩ := h2; simp
    · exact (h2 (hiff.mp h1)).elim
    · exact (h1 (hiff.mpr h2)).elim
    · simp
  rw [Finset.sum_congr rfl hterm]; split_ifs with hk
  · subst hk
    rw [Finset.sum_eq_single i (fun a _ hne ↦ by simp [hne])
      (fun hmem ↦ (hmem (Finset.mem_range.mpr (by omega))).elim)]; simp
  · exact Finset.sum_eq_zero fun a _ ↦ by simp [hk]

private lemma sum_range_coeff_treePow (m r : ℕ) :
    (∑ k ∈ Finset.range (m + 1),
        (1 / (k.factorial : ℚ)) * PowerSeries.coeff m (PowerSeries.rootedTreeSeries ℚ ^ k) *
          if k = r then (1 : ℚ) else 0) =
      (1 / (r.factorial : ℚ)) * PowerSeries.coeff m (PowerSeries.rootedTreeSeries ℚ ^ r) := by
  by_cases hrm : r ≤ m
  · rw [Finset.sum_eq_single r (fun k _ hne ↦ by simp [hne])
      (fun hmem ↦ (hmem (Finset.mem_range.mpr (by omega))).elim)]; simp
  · rw [Finset.sum_eq_zero fun k hk ↦ ?_,
      coeff_pow_eq_zero_of_lt (PowerSeries.constantCoeff_rootedTreeSeries ℚ) (by omega : m < r),
      mul_zero]
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp [show k ≠ r by omega]

private lemma bivar_coeff_add (p q : MvPolynomial (Fin 2) ℚ) (μ : Fin 2 →₀ ℕ) :
    (p + q).coeff μ = p.coeff μ + q.coeff μ := by simp [AddMonoidAlgebra.coeff_add]

private lemma bivar_coeff_sub (p q : MvPolynomial (Fin 2) ℚ) (μ : Fin 2 →₀ ℕ) :
    (p - q).coeff μ = p.coeff μ - q.coeff μ := by simp [AddMonoidAlgebra.coeff_sub]

/-- **Exact exponential generating series of `jointDegreeCount (m + 1) i j`** (`1 ≤ i`, `1 ≤ j`)
in `ℚ⟦X⟧` prior to multiplying by `e^{W(-X)}`. -/
theorem expNegMulLambertWNeg_one_mul_jointDegreeEgf {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    expNegMulLambertWNeg (1 : ℚ) *
        PowerSeries.mk (fun m ↦
          if m = 0 then 0 else (1 / (m.factorial : ℚ)) * (jointDegreeCount (m + 1) i j : ℚ)) =
      PowerSeries.C (1 / ((i.factorial : ℚ) * (j.factorial : ℚ))) *
          PowerSeries.rootedTreeSeries ℚ ^ (i + j) +
        PowerSeries.C (1 / ((i + j - 1).factorial : ℚ)) *
          PowerSeries.rootedTreeSeries ℚ ^ (i + j - 1) -
        PowerSeries.C (1 / ((i + j).factorial : ℚ)) *
          PowerSeries.rootedTreeSeries ℚ ^ (i + j) := by
  refine PowerSeries.ext fun m ↦ ?_
  have hdiv := congrArg (fun p : MvPolynomial (Fin 2) ℚ ↦ p.coeff (bivarDeg i j))
    (coeff_div_sub_bivarPoly m)
  dsimp only at hdiv
  have hlhs :
      (PowerSeries.coeff m (expNegMulLambertWNeg (1 : MvPolynomial (Fin 2) ℚ) *
        genGEgf bivarX bivarY 1)).coeff (bivarDeg i j) =
      PowerSeries.coeff m (expNegMulLambertWNeg (1 : ℚ) * PowerSeries.mk (fun k ↦
        if k = 0 then 0 else (1 / (k.factorial : ℚ)) * (jointDegreeCount (k + 1) i j : ℚ))) := by
    have hmap1 : expNegMulLambertWNeg (1 : MvPolynomial (Fin 2) ℚ) =
        (expNegMulLambertWNeg (1 : ℚ)).map (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 2) ℚ) := by
      simp
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hmap1, PowerSeries.coeff_map, MvPolynomial.coeff_C_mul, PowerSeries.coeff_mk]
    congr 1; rcases eq_or_ne p.2 0 with hp2 | hp2
    · simp [hp2]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hp2 h).elim,
        coeff_genGEgf_of_pos bivarX bivarY 1 (Nat.one_le_iff_ne_zero.mpr hp2)]
      change (MvPolynomial.C (1 / (p.2.factorial : ℚ)) *
        evalGenG (p.2 + 1) bivarX bivarY 1).coeff (bivarDeg i j) = _
      rw [MvPolynomial.coeff_C_mul, coeff_evalGenG_z_one]
  rw [hlhs] at hdiv
  rw [hdiv, bivar_coeff_add, bivar_coeff_sub, Finset.mul_sum, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  let cm : ℕ → ℚ := fun k ↦
    (1 / (k.factorial : ℚ)) * PowerSeries.coeff m (PowerSeries.rootedTreeSeries ℚ ^ k)
  have hs1 : (∑ k ∈ Finset.range (m + 1),
      (bivarX * bivarY * (MvPolynomial.C (cm k) *
        ∑ a ∈ Finset.range k, bivarY ^ a * bivarX ^ (k - 1 - a))).coeff (bivarDeg i j)) =
      cm (i + j - 1) := by
    have hcongr : ∀ k ∈ Finset.range (m + 1),
        (bivarX * bivarY * (MvPolynomial.C (cm k) *
          ∑ a ∈ Finset.range k, bivarY ^ a * bivarX ^ (k - 1 - a))).coeff (bivarDeg i j) =
        cm k * if k = i + j - 1 then 1 else 0 := fun k _ ↦ by
      have hcomm : bivarX * bivarY * (MvPolynomial.C (cm k) *
            ∑ a ∈ Finset.range k, bivarY ^ a * bivarX ^ (k - 1 - a)) =
          MvPolynomial.C (cm k) *
            (bivarX * bivarY * ∑ a ∈ Finset.range k, bivarY ^ a * bivarX ^ (k - 1 - a)) := by ring
      rw [hcomm, MvPolynomial.coeff_C_mul, coeff_first_geom_bivar hi hj k]
    rw [Finset.sum_congr rfl hcongr]; exact sum_range_coeff_treePow m (i + j - 1)
  have hs2 : (∑ k ∈ Finset.range (m + 1),
      (MvPolynomial.C (cm k) *
        ∑ a ∈ Finset.range (k + 1), bivarY ^ a * bivarX ^ (k - a)).coeff (bivarDeg i j)) =
      cm (i + j) := by
    rw [Finset.sum_congr rfl fun k _ ↦ by
      rw [MvPolynomial.coeff_C_mul, coeff_second_geom_bivar i j k]]
    exact sum_range_coeff_treePow m (i + j)
  have hs3 : (∑ k ∈ Finset.range (m + 1),
      (MvPolynomial.C (cm k) * (bivarX + bivarY) ^ k).coeff (bivarDeg i j)) =
      (1 / ((i.factorial : ℚ) * (j.factorial : ℚ))) *
        PowerSeries.coeff m (PowerSeries.rootedTreeSeries ℚ ^ (i + j)) := by
    have hcongr : ∀ k ∈ Finset.range (m + 1),
        (MvPolynomial.C (cm k) * (bivarX + bivarY) ^ k).coeff (bivarDeg i j) =
        ((i + j).choose i : ℚ) * (cm k * if k = i + j then 1 else 0) := fun k _ ↦ by
      rw [MvPolynomial.coeff_C_mul, coeff_add_pow_bivar i j k]; split_ifs <;> ring
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, sum_range_coeff_treePow]
    have hchoose : ((i + j).choose i : ℚ) * (1 / ((i + j).factorial : ℚ)) =
        1 / ((i.factorial : ℚ) * (j.factorial : ℚ)) := by
      have hfi : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hfj : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hfij : ((i + j).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i + j))
      have hch : ((i + j).choose i : ℚ) * (i.factorial : ℚ) * (j.factorial : ℚ) =
          ((i + j).factorial : ℚ) := by
        simpa [Nat.add_sub_cancel_left] using
          (by exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j) :
            ((i + j).choose i : ℚ) * (i.factorial : ℚ) * ((i + j - i).factorial : ℚ) =
              ((i + j).factorial : ℚ))
      field_simp [hfi, hfj, hfij]; rw [← hch]
    linear_combination PowerSeries.coeff m (PowerSeries.rootedTreeSeries ℚ ^ (i + j)) * hchoose
  change _ = _
  rw [hs1, hs2, hs3, map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul]; dsimp only [cm]; ring

private lemma jointDegreeEgf_eq {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    PowerSeries.mk (fun m ↦
        if m = 0 then 0 else (1 / (m.factorial : ℚ)) * (jointDegreeCount (m + 1) i j : ℚ)) =
      PowerSeries.C (1 / ((i.factorial : ℚ) * (j.factorial : ℚ)) - 1 / ((i + j).factorial : ℚ)) *
        (expNegMulLambertWNeg (-1 : ℚ) * PowerSeries.rootedTreeSeries ℚ ^ (i + j)) +
      PowerSeries.C (1 / ((i + j - 1).factorial : ℚ)) *
        (expNegMulLambertWNeg (-1 : ℚ) * PowerSeries.rootedTreeSeries ℚ ^ (i + j - 1)) := by
  have hmul := congrArg (expNegMulLambertWNeg (-1 : ℚ) * ·)
    (expNegMulLambertWNeg_one_mul_jointDegreeEgf hi hj)
  rw [← mul_assoc, expNegMulLambertWNeg_neg_mul_self (1 : ℚ), one_mul] at hmul
  rw [hmul, map_sub]; ring

private lemma coeff_exp_lambertWNeg_mul_rootedTreeSeries_pow_of_lt {ℓ m : ℕ}
    (hm : 1 ≤ m) (hml : m < ℓ) :
    PowerSeries.coeff m
      (expNegMulLambertWNeg (-1 : ℚ) * PowerSeries.rootedTreeSeries ℚ ^ ℓ) = 0 := by
  rw [expNegMulLambertWNeg_neg_one_mul_rootedTreeSeries_pow (by omega : 1 ≤ ℓ)]
  conv_lhs => rw [← Nat.sub_add_cancel hm]
  rw [PowerSeries.coeff_succ_X_mul]
  exact coeff_pow_eq_zero_of_lt (PowerSeries.constantCoeff_rootedTreeSeries ℚ) (by omega)

private lemma coeff_exp_lambertWNeg_mul_rootedTreeSeries_pow_self {m : ℕ} (hm : 1 ≤ m) :
    PowerSeries.coeff m
      (expNegMulLambertWNeg (-1 : ℚ) * PowerSeries.rootedTreeSeries ℚ ^ m) = 1 := by
  rw [expNegMulLambertWNeg_neg_one_mul_rootedTreeSeries_pow hm]
  conv_lhs => rw [← Nat.sub_add_cancel hm]
  rw [PowerSeries.coeff_succ_X_mul]
  exact coeff_pow_self_of_coeff_one (PowerSeries.constantCoeff_rootedTreeSeries ℚ)
    (PowerSeries.coeff_one_rootedTreeSeries ℚ) (m - 1)

/-- Exact rational closed form for `jointDegreeCount (n + 1) i j` (`1 ≤ i`, `1 ≤ j`, `i + j ≤ n`).
-/
theorem jointDegreeCount_succ_eq_rat {n i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hn : i + j ≤ n) :
    (jointDegreeCount (n + 1) i j : ℚ) =
      ((n.factorial : ℚ) * ((n : ℚ) - 1) ^ ((n : ℤ) - i - j - 1) / ((n - i - j).factorial : ℚ)) *
        ((((i : ℚ) + j - 2) * ((n : ℚ) - 1)) /
            (((i + j - 1).factorial : ℚ) * ((n : ℚ) - i - j + 1)) +
          ((i : ℚ) + j - 1) / ((i.factorial : ℚ) * (j.factorial : ℚ)) -
          ((i : ℚ) + j - 1) / ((i + j).factorial : ℚ)) := by
  have hn2 : 2 ≤ n := by omega
  have hm := congrArg (PowerSeries.coeff n) (jointDegreeEgf_eq hi hj)
  rw [PowerSeries.coeff_mk, ite_eq_right_iff.mpr fun _ ↦ by omega, map_add,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    coeff_exp_lambertWNeg_mul_rootedTreeSeries_pow_of_two_le (by omega) hn hn2,
    coeff_exp_lambertWNeg_mul_rootedTreeSeries_pow_of_two_le (by omega) (by omega) hn2] at hm
  have hn1_ne : (n : ℚ) - 1 ≠ 0 := by have : (2 : ℚ) ≤ n := (by exact_mod_cast hn2); linarith
  have hfn_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfij1_ne : ((i + j - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfsub_ne : ((n - i - j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnij1_ne : (n : ℚ) - i - j + 1 ≠ 0 := by
    have : (i : ℚ) + j ≤ n := (by exact_mod_cast hn); linarith
  have hzpow := zpow_add_one₀ hn1_ne ((n : ℤ) - i - j - 1)
  have hcast_ij : ((i + j : ℕ) : ℚ) - 1 = (i : ℚ) + j - 1 := by push_cast; ring
  have hcast_ij1 : ((i + j - 1 : ℕ) : ℚ) - 1 = (i : ℚ) + j - 2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ i + j), Nat.cast_add, Nat.cast_one]; ring
  have hfac_succ : (((n - i - j) + 1).factorial : ℚ) =
      ((n : ℚ) - i - j + 1) * ((n - i - j).factorial : ℚ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub (by omega : j ≤ n - i), Nat.cast_sub (by omega : i ≤ n)]
  rw [show n - (i + j) = n - i - j by omega, show n - (i + j - 1) = (n - i - j) + 1 by omega,
    show (n : ℤ) - ((i + j : ℕ) : ℤ) - 1 = (n : ℤ) - i - j - 1 by omega,
    show (n : ℤ) - ((i + j - 1 : ℕ) : ℤ) - 1 = ((n : ℤ) - i - j - 1) + 1 by omega,
    hzpow, hcast_ij, hcast_ij1, hfac_succ] at hm
  apply mul_left_cancel₀ (one_div_ne_zero hfn_ne)
  rw [hm]; field_simp [hfn_ne, hfij1_ne, hfsub_ne, hnij1_ne]; ring

/-! ### 3. Main Joint Distribution Theorems -/

/-- **Exact joint distribution on `\mathfrak{M}_{n+1}` (`jointDegreeProb` form)** for `1 ≤ i`,
`1 ≤ j`, and `i + j ≤ n`. -/
theorem jointDegreeProb_succ_eq {n i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hn : i + j ≤ n) :
    jointDegreeProb (n + 1) i j =
      ((n.factorial : ℝ) * ((n : ℝ) - 1) ^ ((n : ℤ) - i - j - 1) /
          (((n - i - j).factorial : ℝ) * ((n : ℝ) + 1) ^ (n - 1))) *
        ((((i : ℝ) + j - 2) * ((n : ℝ) - 1)) /
            (((i + j - 1).factorial : ℝ) * ((n : ℝ) - i - j + 1)) +
          ((i : ℝ) + j - 1) / ((i.factorial : ℝ) * (j.factorial : ℝ)) -
          ((i : ℝ) + j - 1) / ((i + j).factorial : ℝ)) := by
  have hq := congrArg (Rat.cast : ℚ → ℝ) (jointDegreeCount_succ_eq_rat hi hj hn)
  push_cast at hq
  rw [jointDegreeProb_eq_count_div (by omega : 2 ≤ n + 1) i j,
    show n + 1 - 2 = n - 1 by omega, Nat.cast_add, Nat.cast_one, hq]; ring

/-- **Exact joint distribution on `\mathfrak{M}_{n+1}` (uniform-measure form)** for `1 ≤ i`,
`1 ≤ j`, and `i + j ≤ n`. -/
theorem prob_statT_succ_eq {n i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hn : i + j ≤ n) :
    (ProbabilityTheory.uniformOn (Set.univ : Set (MinimalFactorization (n + 1)))).real
      {f | statT f 1 = i ∧ statT f 2 = j} =
      ((n.factorial : ℝ) * ((n : ℝ) - 1) ^ ((n : ℤ) - i - j - 1) /
          (((n - i - j).factorial : ℝ) * ((n : ℝ) + 1) ^ (n - 1))) *
        ((((i : ℝ) + j - 2) * ((n : ℝ) - 1)) /
            (((i + j - 1).factorial : ℝ) * ((n : ℝ) - i - j + 1)) +
          ((i : ℝ) + j - 1) / ((i.factorial : ℝ) * (j.factorial : ℝ)) -
          ((i : ℝ) + j - 1) / ((i + j).factorial : ℝ)) :=
  jointDegreeProb_succ_eq hi hj hn

/-- **Fixed-`n` interior joint distribution (`i + j < n`)**: for `1 ≤ i`, `1 ≤ j`, and `i + j < n`,
the uniform probability on `MinimalFactorization n` is given by the `(n - 1)`-shifted formula. -/
theorem prob_statT_eq_of_lt {n i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hn : i + j < n) :
    (ProbabilityTheory.uniformOn (Set.univ : Set (MinimalFactorization n))).real
      {f | statT f 1 = i ∧ statT f 2 = j} =
      (((n - 1).factorial : ℝ) * ((n : ℝ) - 2) ^ ((n : ℤ) - i - j - 2) /
          (((n - 1 - i - j).factorial : ℝ) * (n : ℝ) ^ (n - 2))) *
        ((((i : ℝ) + j - 2) * ((n : ℝ) - 2)) /
            (((i + j - 1).factorial : ℝ) * ((n : ℝ) - i - j)) +
          ((i : ℝ) + j - 1) / ((i.factorial : ℝ) * (j.factorial : ℝ)) -
          ((i : ℝ) + j - 1) / ((i + j).factorial : ℝ)) := by
  have hsucc := prob_statT_succ_eq hi hj (by omega : i + j ≤ n - 1)
  have hc : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rwa [show n - 1 + 1 = n by omega, hc, show (n : ℝ) - 1 - 1 = (n : ℝ) - 2 by ring,
    show (n : ℝ) - 1 + 1 = (n : ℝ) by ring,
    show (n : ℝ) - 1 - i - j + 1 = (n : ℝ) - i - j by ring,
    show ((n - 1 : ℕ) : ℤ) - i - j - 1 = (n : ℤ) - i - j - 2 by omega,
    show n - 1 - 1 = n - 2 by omega] at hsucc

/-- **Boundary degree count (`n = i + j`)**: for `1 ≤ i`, `1 ≤ j`, and `n = i + j`, there is a
unique minimal factorization `f ∈ \mathfrak{M}_n` with `\mathbb{T}_1(f) = i` and
`\mathbb{T}_2(f) = j`. -/
theorem jointDegreeCount_add_self {n i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hn : n = i + j) :
    jointDegreeCount n i j = 1 := by
  subst hn; let m : ℕ := i + j - 1; have hm1 : 1 ≤ m := by omega
  have hcoeff := congrArg (PowerSeries.coeff m) (jointDegreeEgf_eq hi hj)
  rw [PowerSeries.coeff_mk, ite_eq_right_iff.mpr fun _ ↦ by omega,
    show m + 1 = i + j by omega, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    coeff_exp_lambertWNeg_mul_rootedTreeSeries_pow_of_lt hm1 (by omega : m < i + j),
    coeff_exp_lambertWNeg_mul_rootedTreeSeries_pow_self hm1, mul_zero, zero_add, mul_one] at hcoeff
  have hfac_ne : (1 : ℚ) / (m.factorial : ℚ) ≠ 0 :=
    one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  exact_mod_cast (mul_left_cancel₀ hfac_ne (by rw [hcoeff, mul_one]) :
    (jointDegreeCount (i + j) i j : ℚ) = 1)

/-- **Boundary joint probability (`n = i + j`)**: for `1 ≤ i`, `1 ≤ j`, and `n = i + j`, the
uniform probability on `MinimalFactorization n` equals `1 / n^{n - 2}`. -/
theorem prob_statT_eq_of_add_eq {n i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hn : n = i + j) :
    (ProbabilityTheory.uniformOn (Set.univ : Set (MinimalFactorization n))).real
      {f | statT f 1 = i ∧ statT f 2 = j} = 1 / (n : ℝ) ^ (n - 2) := by
  rw [← jointDegreeProb_def, jointDegreeProb_eq_count_div (by omega : 2 ≤ n),
    jointDegreeCount_add_self hi hj hn, Nat.cast_one]

/-- **Unified fixed-`n` joint distribution (`i + j ≤ n`)** across boundary and interior regimes. -/
theorem prob_statT_eq {n i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hn : i + j ≤ n) :
    (ProbabilityTheory.uniformOn (Set.univ : Set (MinimalFactorization n))).real
      {f | statT f 1 = i ∧ statT f 2 = j} =
      if n = i + j then 1 / (n : ℝ) ^ (n - 2)
      else (((n - 1).factorial : ℝ) * ((n : ℝ) - 2) ^ ((n : ℤ) - i - j - 2) /
          (((n - 1 - i - j).factorial : ℝ) * (n : ℝ) ^ (n - 2))) *
        ((((i : ℝ) + j - 2) * ((n : ℝ) - 2)) /
            (((i + j - 1).factorial : ℝ) * ((n : ℝ) - i - j)) +
          ((i : ℝ) + j - 1) / ((i.factorial : ℝ) * (j.factorial : ℝ)) -
          ((i : ℝ) + j - 1) / ((i + j).factorial : ℝ)) := by
  split_ifs with heq
  · exact prob_statT_eq_of_add_eq hi hj heq
  · exact prob_statT_eq_of_lt hi hj (by omega)

/-- **Vanishing above `n` (`jointDegreeCount` form)**: for `2 ≤ n` and `n < i + j`,
`jointDegreeCount n i j = 0`. -/
theorem jointDegreeCount_eq_zero_of_lt {n i j : ℕ} (hn : 2 ≤ n) (hlt : n < i + j) :
    jointDegreeCount n i j = 0 := by
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [jointDegreeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro f _ ⟨hf1, _⟩; have := statT_one_pos hn f; omega
  · rcases eq_or_ne j 0 with rfl | hj0
    · rw [jointDegreeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f _ ⟨_, hf2⟩; have := statT_two_pos hn f; omega
    · have hi : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi0
      have hj : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
      let m : ℕ := n - 1; have hm1 : 1 ≤ m := by omega
      have hcoeff := congrArg (PowerSeries.coeff m) (jointDegreeEgf_eq hi hj)
      rw [PowerSeries.coeff_mk, ite_eq_right_iff.mpr fun _ ↦ by omega,
        show m + 1 = n by omega, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        coeff_exp_lambertWNeg_mul_rootedTreeSeries_pow_of_lt hm1 (by omega : m < i + j),
        coeff_exp_lambertWNeg_mul_rootedTreeSeries_pow_of_lt hm1 (by omega : m < i + j - 1),
        mul_zero, mul_zero, add_zero] at hcoeff
      have hfac_ne : (1 : ℚ) / (m.factorial : ℚ) ≠ 0 :=
        one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
      exact_mod_cast (mul_left_cancel₀ hfac_ne (by rw [hcoeff, mul_zero]) :
        (jointDegreeCount n i j : ℚ) = 0)

/-- **Vanishing above `n` (uniform-probability form)** for `2 ≤ n` and `n < i + j`. -/
theorem prob_statT_eq_zero_of_lt {n i j : ℕ} (hn : 2 ≤ n) (hlt : n < i + j) :
    (ProbabilityTheory.uniformOn (Set.univ : Set (MinimalFactorization n))).real
      {f | statT f 1 = i ∧ statT f 2 = j} = 0 := by
  rw [← jointDegreeProb_def, jointDegreeProb_eq_count_div hn,
    jointDegreeCount_eq_zero_of_lt hn hlt, Nat.cast_zero, zero_div]

private lemma aemeasurable_of_map_eq_uniformOn {n : ℕ} (hn : 2 ≤ n) {Ω : Type*}
    [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {X : Ω → MinimalFactorization n}
    (hX : MeasureTheory.Measure.map X μ = ProbabilityTheory.uniformOn Set.univ) :
    AEMeasurable X μ := by
  by_cases hn2 : n = 2
  · subst hn2
    have _ : Subsingleton (MinimalFactorization 2) := Fintype.card_le_one_iff_subsingleton.mp
      (by rw [card_minimalFactorization (by decide)]; decide)
    refine (?_ : Measurable X).aemeasurable; intro s _
    rcases Set.eq_empty_or_nonempty (X ⁻¹' s) with he | ⟨ω₀, hω₀⟩
    · rw [he]; exact MeasurableSet.empty
    · have huniv : X ⁻¹' s = Set.univ := by
        ext ω; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
        rwa [Subsingleton.elim (X ω) (X ω₀)]
      rw [huniv]; exact MeasurableSet.univ
  · have hn3 : 3 ≤ n := by omega
    by_contra hnot
    have _ : Nonempty (MinimalFactorization n) := nonempty_minimalFactorization hn
    rcases eq_or_ne μ 0 with rfl | hμ
    · have huniv := congrArg (fun ν : MeasureTheory.Measure (MinimalFactorization n) ↦
        ν Set.univ) hX
      rw [MeasureTheory.Measure.map_zero, FunLike.coe_zero, Pi.zero_apply,
        ProbabilityTheory.uniformOn_of_univ Set.finite_univ Set.univ_nonempty] at huniv
      exact zero_ne_one huniv
    · have hdirac := MeasureTheory.Measure.map_of_not_aemeasurable_of_ne_zero hnot hμ
      rw [hX] at hdirac; let f₀ : MinimalFactorization n := Classical.ofNonempty
      have hsing := congrArg (fun ν : MeasureTheory.Measure (MinimalFactorization n) ↦ ν {f₀})
        hdirac
      rw [MeasureTheory.Measure.dirac_apply' f₀ (MeasurableSet.singleton f₀),
        Set.indicator_of_mem (Set.mem_singleton f₀), Pi.one_apply,
        ProbabilityTheory.uniformOn_univ, MeasureTheory.Measure.count_singleton,
        card_minimalFactorization hn] at hsing
      have hcard_ge : 3 ≤ n ^ (n - 2) := le_trans (by rw [pow_one]; exact hn3 : 3 ≤ n ^ 1)
        (Nat.pow_le_pow_right (by omega) (by omega))
      have hne_one : (1 : ENNReal) / ((n ^ (n - 2) : ℕ) : ENNReal) ≠ 1 := by
        rw [ENNReal.div_eq_inv_mul, mul_one, ne_eq, ENNReal.inv_eq_one, Nat.cast_eq_one]; omega
      exact hne_one hsing

/-- **Random-variable joint degree distribution** for any `X : Ω → MinimalFactorization n` with
pushforward law `ProbabilityTheory.uniformOn Set.univ` (`1 ≤ i`, `1 ≤ j`, `i + j ≤ n`). -/
theorem prob_random_minimalFactorization_statT_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {n i j : ℕ} {X : Ω → MinimalFactorization n}
    (hX : MeasureTheory.Measure.map X μ = ProbabilityTheory.uniformOn Set.univ)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hn : i + j ≤ n) :
    μ.real {ω | statT (X ω) 1 = i ∧ statT (X ω) 2 = j} =
      if n = i + j then 1 / (n : ℝ) ^ (n - 2)
      else (((n - 1).factorial : ℝ) * ((n : ℝ) - 2) ^ ((n : ℤ) - i - j - 2) /
          (((n - 1 - i - j).factorial : ℝ) * (n : ℝ) ^ (n - 2))) *
        ((((i : ℝ) + j - 2) * ((n : ℝ) - 2)) /
            (((i + j - 1).factorial : ℝ) * ((n : ℝ) - i - j)) +
          ((i : ℝ) + j - 1) / ((i.factorial : ℝ) * (j.factorial : ℝ)) -
          ((i : ℝ) + j - 1) / ((i + j).factorial : ℝ)) := by
  have hae : AEMeasurable X μ := aemeasurable_of_map_eq_uniformOn (by omega) hX
  let S : Set (MinimalFactorization n) := {f | statT f 1 = i ∧ statT f 2 = j}
  change μ.real (X ⁻¹' S) = _
  rw [← MeasureTheory.map_measureReal_apply_of_aemeasurable hae
    (DiscreteMeasurableSpace.forall_measurableSet S), hX]
  exact prob_statT_eq hi hj hn

/-! ### 4. Féray–Kortchemski Asymptotic Limit as `n → ∞` -/

private lemma factorial_div_factorial_eq_prod_sub (m : ℕ) :
    ∀ {r : ℕ}, r ≤ m →
      ((m - r).factorial : ℝ) * (∏ k ∈ Finset.range r, ((m - k : ℕ) : ℝ)) = (m.factorial : ℝ)
  | 0, _ => by simp
  | r + 1, hr => by
    have hstep : ((m - (r + 1)).factorial : ℝ) * ((m - r : ℕ) : ℝ) = ((m - r).factorial : ℝ) := by
      rw [show m - r = (m - (r + 1)) + 1 by omega, Nat.factorial_succ, Nat.cast_mul, mul_comm]
    rw [Finset.prod_range_succ, ← factorial_div_factorial_eq_prod_sub m (by omega : r ≤ m)]
    linear_combination (∏ k ∈ Finset.range r, ((m - k : ℕ) : ℝ)) * hstep

private lemma tendsto_one_add_const_div_nat (a : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ 1 + a / (n : ℝ)) Filter.atTop (nhds 1) := by
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)) :
      Filter.Tendsto (fun n : ℕ ↦ a / (n : ℝ)) Filter.atTop (nhds 0))
  rwa [add_zero] at h1

private lemma tendsto_nat_add_div_nat_add (a b : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + a) / ((n : ℝ) + b)) Filter.atTop (nhds 1) := by
  have hdiv := (tendsto_one_add_const_div_nat a).div (tendsto_one_add_const_div_nat b) one_ne_zero
  rw [div_one] at hdiv; refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (-b) + 1)] with n hn
  dsimp only [Pi.div_apply]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hnb_pos : (0 : ℝ) < (n : ℝ) + b := by
    have := Nat.le_ceil (-b); have : (Nat.ceil (-b) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  field_simp [hn_pos.ne', hnb_pos.ne']

private lemma tendsto_prod_range_one {g : ℕ → ℕ → ℝ}
    (hg : ∀ k : ℕ, Filter.Tendsto (g k) Filter.atTop (nhds 1)) :
    ∀ r : ℕ, Filter.Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.range r, g k n) Filter.atTop (nhds 1)
  | 0 => by simp
  | r + 1 => by
    have hmul := (tendsto_prod_range_one hg r).mul (hg r); rw [mul_one] at hmul
    exact hmul.congr fun n ↦ (Finset.prod_range_succ (fun k ↦ g k n) r).symm

private lemma tendsto_sub_two_div_pow_sub_two :
    Filter.Tendsto (fun n : ℕ ↦ (((n : ℝ) - 2) / (n : ℝ)) ^ (n - 2))
      Filter.atTop (nhds (Real.exp (-2))) := by
  have hbase : Filter.Tendsto (fun n : ℕ ↦ (1 + (-2 : ℝ) / (n : ℝ)) ^ 2) Filter.atTop (nhds 1) := by
    have hp := (tendsto_one_add_const_div_nat (-2 : ℝ)).pow 2; rwa [one_pow] at hp
  have hquot := (Real.tendsto_one_add_div_pow_exp (-2 : ℝ)).div hbase one_ne_zero
  rw [div_one] at hquot; refine hquot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  dsimp only [Pi.div_apply]
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  have hsub_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have h1_eq : 1 + (-2 : ℝ) / (n : ℝ) = ((n : ℝ) - 2) / (n : ℝ) := by field_simp [hn_ne]; ring
  have hbase_ne : ((n : ℝ) - 2) / (n : ℝ) ≠ 0 := div_ne_zero hsub_pos.ne' hn_ne
  rw [h1_eq, show (((n : ℝ) - 2) / (n : ℝ)) ^ n =
      (((n : ℝ) - 2) / (n : ℝ)) ^ (n - 2) * (((n : ℝ) - 2) / (n : ℝ)) ^ 2 by
      rw [← pow_add, show n - 2 + 2 = n by omega],
    mul_div_cancel_right₀ _ (pow_ne_zero 2 hbase_ne)]

/-- **Féray–Kortchemski asymptotic joint degree distribution**: for fixed `1 ≤ i` and `1 ≤ j`, as
`n → ∞`, `\mathbb{P}(\mathbb{T}_1^{(n)} = i, \mathbb{T}_2^{(n)} = j)` converges to
`e^{-2} ((i + j - 2) / (i + j - 1)! + (i + j - 1) / (i! j!) - (i + j - 1) / (i + j)!)`. -/
theorem tendsto_prob_statT {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    Filter.Tendsto
      (fun n : ℕ ↦ (ProbabilityTheory.uniformOn (Set.univ : Set (MinimalFactorization n))).real
        {f | statT f 1 = i ∧ statT f 2 = j})
      Filter.atTop
      (nhds (Real.exp (-2) *
        (((i : ℝ) + j - 2) / ((i + j - 1).factorial : ℝ) +
          ((i : ℝ) + j - 1) / ((i.factorial : ℝ) * (j.factorial : ℝ)) -
          ((i : ℝ) + j - 1) / ((i + j).factorial : ℝ)))) := by
  let L : ℕ := i + j
  let c₁ : ℝ := ((i : ℝ) + j - 2) / ((i + j - 1).factorial : ℝ)
  let cConst : ℝ := ((i : ℝ) + j - 1) / ((i.factorial : ℝ) * (j.factorial : ℝ)) -
    ((i : ℝ) + j - 1) / ((i + j).factorial : ℝ)
  let fAsymp : ℕ → ℝ := fun n ↦
    ((∏ k ∈ Finset.range L, (((n : ℝ) - 1 - k) / ((n : ℝ) - 2))) *
        (((n : ℝ) - 2) / (n : ℝ)) ^ (n - 2)) *
      (c₁ * (((n : ℝ) - 2) / ((n : ℝ) - i - j)) + cConst)
  have hprod : Filter.Tendsto
      (fun n : ℕ ↦ ∏ k ∈ Finset.range L, (((n : ℝ) - 1 - k) / ((n : ℝ) - 2)))
      Filter.atTop (nhds 1) :=
    tendsto_prod_range_one (fun k ↦ by
      have heq : (fun n : ℕ ↦ ((n : ℝ) - 1 - k) / ((n : ℝ) - 2)) =
          fun n : ℕ ↦ ((n : ℝ) + (-1 - (k : ℝ))) / ((n : ℝ) + (-2)) := by ext n; ring_nf
      rw [heq]; exact tendsto_nat_add_div_nat_add (-1 - (k : ℝ)) (-2)) L
  have hrat_shift : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) - 2) / ((n : ℝ) - i - j))
      Filter.atTop (nhds 1) := by
    have heq : (fun n : ℕ ↦ ((n : ℝ) - 2) / ((n : ℝ) - i - j)) =
        fun n : ℕ ↦ ((n : ℝ) + (-2)) / ((n : ℝ) + (-((i : ℝ) + j))) := by ext n; ring_nf
    rw [heq]; exact tendsto_nat_add_div_nat_add (-2) (-((i : ℝ) + j))
  have htendsto_f : Filter.Tendsto fAsymp Filter.atTop
      (nhds (Real.exp (-2) * (((i : ℝ) + j - 2) / ((i + j - 1).factorial : ℝ) +
        ((i : ℝ) + j - 1) / ((i.factorial : ℝ) * (j.factorial : ℝ)) -
        ((i : ℝ) + j - 1) / ((i + j).factorial : ℝ)))) := by
    have hpre := hprod.mul tendsto_sub_two_div_pow_sub_two
    have hinner := ((tendsto_const_nhds (x := c₁)).mul hrat_shift).add
      (tendsto_const_nhds (x := cConst))
    convert hpre.mul hinner using 2; dsimp only [c₁, cConst]; ring
  refine htendsto_f.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (L + 3)] with n hn
  rw [prob_statT_eq_of_lt hi hj (by omega : i + j < n)]; dsimp only [fAsymp, c₁, cConst]
  have hn5 : (5 : ℝ) ≤ (n : ℝ) := by
    have : 2 ≤ L := by omega
    exact_mod_cast (show 5 ≤ n by omega)
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  have hn2_ne : (n : ℝ) - 2 ≠ 0 := by linarith
  have hnij_ne : (n : ℝ) - i - j ≠ 0 := by
    have : (L : ℝ) + 3 ≤ (n : ℝ) := by exact_mod_cast hn
    have : (L : ℝ) = (i : ℝ) + j := by dsimp [L]; push_cast; rfl
    linarith
  have hfac_ne : ((n - 1 - i - j).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfall : (((n - 1).factorial : ℝ) / ((n - 1 - i - j).factorial : ℝ)) =
      ∏ k ∈ Finset.range L, ((n : ℝ) - 1 - k) := by
    rw [div_eq_iff hfac_ne, mul_comm, show n - 1 - i - j = (n - 1) - L by omega,
      ← factorial_div_factorial_eq_prod_sub (n - 1) (by omega : L ≤ n - 1)]
    congr 1; refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hkL : k < L := Finset.mem_range.mp hk
    rw [Nat.cast_sub (by omega : k ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hpre_eq : ((∏ k ∈ Finset.range L, (((n : ℝ) - 1 - k) / ((n : ℝ) - 2))) *
        (((n : ℝ) - 2) / (n : ℝ)) ^ (n - 2)) =
      (((n - 1).factorial : ℝ) * ((n : ℝ) - 2) ^ ((n : ℤ) - i - j - 2)) /
        (((n - 1 - i - j).factorial : ℝ) * (n : ℝ) ^ (n - 2)) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, div_pow,
      show ((n : ℝ) - 2) ^ (n - 2) = ((n : ℝ) - 2) ^ L * ((n : ℝ) - 2) ^ (n - 2 - L) by
        rw [← pow_add, show L + (n - 2 - L) = n - 2 by omega],
      show (n : ℤ) - i - j - 2 = ((n - 2 - L : ℕ) : ℤ) by dsimp [L]; omega,
      zpow_natCast, ← hfall]
    field_simp [pow_ne_zero L hn2_ne, pow_ne_zero (n - 2) hn_ne, hfac_ne]
  rw [hpre_eq]; congr 1
  have hfij1_ne : ((i + j - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hfij1_ne, hnij_ne]; ring

/-! ### 5. Compiling Erratum Counterexamples and Intended-Domain Benchmarks -/

/-- Literal unshifted formula written in the source statement, which equals
`jointDegreeProb (n + 1) i j` rather than `jointDegreeProb n i j`. -/
noncomputable def paperUnshiftedFormula (n i j : ℕ) : ℝ :=
  ((n.factorial : ℝ) * ((n : ℝ) - 1) ^ ((n : ℤ) - i - j - 1) /
      (((n - i - j).factorial : ℝ) * ((n : ℝ) + 1) ^ (n - 1))) *
    ((((i : ℝ) + j - 2) * ((n : ℝ) - 1)) /
        (((i + j - 1).factorial : ℝ) * ((n : ℝ) - i - j + 1)) +
      ((i : ℝ) + j - 1) / ((i.factorial : ℝ) * (j.factorial : ℝ)) -
      ((i : ℝ) + j - 1) / ((i + j).factorial : ℝ))

theorem paperUnshiftedFormula_def (n i j : ℕ) :
    paperUnshiftedFormula n i j =
      ((n.factorial : ℝ) * ((n : ℝ) - 1) ^ ((n : ℤ) - i - j - 1) /
          (((n - i - j).factorial : ℝ) * ((n : ℝ) + 1) ^ (n - 1))) *
        ((((i : ℝ) + j - 2) * ((n : ℝ) - 1)) /
            (((i + j - 1).factorial : ℝ) * ((n : ℝ) - i - j + 1)) +
          ((i : ℝ) + j - 1) / ((i.factorial : ℝ) * (j.factorial : ℝ)) -
          ((i : ℝ) + j - 1) / ((i + j).factorial : ℝ)) := rfl

/-- For `1 ≤ i`, `1 ≤ j`, and `i + j ≤ n`, `paperUnshiftedFormula n i j` equals
`jointDegreeProb (n + 1) i j`. -/
theorem paperUnshiftedFormula_eq_jointDegreeProb_succ {n i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hn : i + j ≤ n) :
    paperUnshiftedFormula n i j = jointDegreeProb (n + 1) i j :=
  (jointDegreeProb_succ_eq hi hj hn).symm

/-- On `\mathfrak{M}_3`, the joint probability `p_{1,1}^3` equals `1 / 3`. -/
theorem jointDegreeProb_three_one_one : jointDegreeProb 3 1 1 = 1 / 3 := by
  rw [jointDegreeProb_def, prob_statT_eq_of_lt le_rfl le_rfl (by decide)]; norm_num [Nat.factorial]

/-- At `(n, i, j) = (3, 1, 1)`, `paperUnshiftedFormula 3 1 1 = 3 / 16` (`= p_{1,1}^4`). -/
theorem paperUnshiftedFormula_three_one_one : paperUnshiftedFormula 3 1 1 = 3 / 16 := by
  rw [paperUnshiftedFormula_def]; norm_num [Nat.factorial]

/-- Interior counterexample at `(n, i, j) = (3, 1, 1)` (`1 + 1 < 3`, nonnegative exponents):
`jointDegreeProb 3 1 1 = 1 / 3 ≠ 3 / 16`. -/
theorem unrepaired_main_formula_false_three_one_one :
    jointDegreeProb 3 1 1 ≠ paperUnshiftedFormula 3 1 1 := by
  rw [jointDegreeProb_three_one_one, paperUnshiftedFormula_three_one_one]; norm_num

/-- On `\mathfrak{M}_2`, the boundary joint probability `p_{1,1}^2` equals `1`. -/
theorem jointDegreeProb_two_one_one : jointDegreeProb 2 1 1 = 1 := by
  rw [jointDegreeProb_def, prob_statT_eq_of_add_eq le_rfl le_rfl rfl]; norm_num

/-- At `(n, i, j) = (2, 1, 1)`, `paperUnshiftedFormula 2 1 1 = 1 / 3` (`= p_{1,1}^3`). -/
theorem paperUnshiftedFormula_two_one_one : paperUnshiftedFormula 2 1 1 = 1 / 3 := by
  rw [paperUnshiftedFormula_def]; norm_num [Nat.factorial]

/-- Boundary counterexample at `(n, i, j) = (2, 1, 1)`: `jointDegreeProb 2 1 1 = 1 ≠ 1 / 3`. -/
theorem unrepaired_main_formula_false_two_one_one :
    jointDegreeProb 2 1 1 ≠ paperUnshiftedFormula 2 1 1 := by
  rw [jointDegreeProb_two_one_one, paperUnshiftedFormula_two_one_one]; norm_num

/-- On `\mathfrak{M}_4`, exactly `5` minimal factorizations satisfy `\mathbb{T}_1 = 1` and
`\mathbb{T}_2 = 2`. -/
theorem jointDegreeCount_four_one_two : jointDegreeCount 4 1 2 = 5 := by
  have h := jointDegreeCount_succ_eq_rat (n := 3) (i := 1) (j := 2) le_rfl (by decide) (by decide)
  norm_num [Nat.factorial] at h; exact_mod_cast h

/-- On `\mathfrak{M}_4`, the uniform joint probability `p_{1,2}^4` equals `5 / 16`. -/
theorem jointDegreeProb_four_one_two : jointDegreeProb 4 1 2 = 5 / 16 := by
  rw [jointDegreeProb_eq_count_div (by decide : 2 ≤ 4), jointDegreeCount_four_one_two]; norm_num

/-- On `\mathfrak{M}_5`, exactly `13` minimal factorizations satisfy `\mathbb{T}_1 = 2` and
`\mathbb{T}_2 = 2`. -/
theorem jointDegreeCount_five_two_two : jointDegreeCount 5 2 2 = 13 := by
  have h := jointDegreeCount_succ_eq_rat (n := 4) (i := 2) (j := 2) (by decide) (by decide)
    (by decide)
  norm_num [Nat.factorial] at h; exact_mod_cast h

/-- On `\mathfrak{M}_5`, the uniform joint probability `p_{2,2}^5` equals `13 / 125`. -/
theorem jointDegreeProb_five_two_two : jointDegreeProb 5 2 2 = 13 / 125 := by
  rw [jointDegreeProb_eq_count_div (by decide : 2 ≤ 5), jointDegreeCount_five_two_two]; norm_num

/-- Non-vacuity witness on `\mathfrak{M}_5`: there exists a minimal factorization of `(1 2 3 4 5)`
in which both `1` and `2` appear in exactly `2` transpositions. -/
theorem exists_minimalFactorization_five_two_two :
    ∃ f : MinimalFactorization 5, statT f 1 = 2 ∧ statT f 2 = 2 := by
  have hpos : 0 < (Finset.univ.filter fun f : MinimalFactorization 5 ↦
      statT f 1 = 2 ∧ statT f 2 = 2).card := by
    rw [← jointDegreeCount_def, jointDegreeCount_five_two_two]; decide
  obtain ⟨f, hf⟩ := Finset.card_pos.mp hpos; exact ⟨f, (Finset.mem_filter.mp hf).2⟩

end Papers.arxiv_2012_06358

end
