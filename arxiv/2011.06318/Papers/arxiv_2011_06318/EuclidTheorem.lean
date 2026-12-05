module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Charles Alba and Nathan Hill (listed as Nathan Roy in arXiv metadata), "The Farey Sequence,
Stern-Brocot Tree and Euclid's Theorem", arXiv:2011.06318v1 (2020-11-12),
https://arxiv.org/abs/2011.06318. Original paper copyright (c) 2020 the authors, licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (CC BY 4.0 Section 5,
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors or licensor is implied. See README.md. -/

public import Papers.arxiv_2011_06318.FareySequence
public import Papers.arxiv_2011_06318.SternBrocotTree

/-!
# Reduced Fractions, Uniqueness in the Stern–Brocot Tree, and Euclid's GCD Theorem

This module formalizes Section 4 (`lines 182–259`) of Charles Alba and Nathan Hill (listed as
Nathan Roy in arXiv metadata), *The Farey Sequence, Stern-Brocot Tree and Euclid's Theorem*
(`arXiv:2011.06318v1`, `paper_template.tex`), under standard Lean axioms:

1. **Reduced Form (Definition 4.1, `lines 190–193`)**:
   `Papers.arxiv_2011_06318.IsReducedForm` formalizes reduced integer pairs `(m, n)` via `n ≠ 0`
   and `Int.gcd m n = 1`, with decidability, coprimality equivalence, canonical reduced-pair
   compatibility, and positive/negative concrete witnesses.
2. **Bézout Identities from Stern–Brocot Unimodularity (Theorem 4.2, `lines 195–205`)**:
   proves the base case `k = 1` (`Papers.arxiv_2011_06318.unitSternBrocotLevel_one`,
   `Papers.arxiv_2011_06318.theorem_1_base_case_one`), inductive mediant unimodularity
   (`Papers.arxiv_2011_06318.areFareyNeighbors_mediant_step`), and Bézout representations directly
   from adjacent unimodular neighbors both in the unit-interval level sets
   (`Papers.arxiv_2011_06318.theorem_1_unitLevel_pair`,
   `Papers.arxiv_2011_06318.theorem_1_unitSternBrocot`) and in the positive-rational Stern–Brocot
   tree (`Papers.arxiv_2011_06318.theorem_1_fullSternBrocot_pair`,
   `Papers.arxiv_2011_06318.theorem_1_fullSternBrocot`) without using `Int.gcd_eq_gcd_ab` or
   `euclidGcd`, together with a discrepancy witness for arbitrary ordered pairs
   (`Papers.arxiv_2011_06318.errata_not_farey_det_le_one_of_ordered`).
3. **Consecutive Child Pairs vs. Level-Adjacent Fractions (Definition 4.3, `lines 207–210`)**:
   formalizes direct parent-child adjacency in the unit and full trees
   (`Papers.arxiv_2011_06318.AreConsecutiveChildPair`,
   `Papers.arxiv_2011_06318.AreConsecutiveFullChildPair`), adjacent elements within level sets
   (`Papers.arxiv_2011_06318.AreLevelAdjacent`), proves that both notions yield
   `Rat.AreFareyNeighbors` and every parent-child pair is level-adjacent at depth `w.length + 2`,
   and records separating witnesses at $S_3$.
4. **Reduced Appearance, Euclidean Descent Bound, and Uniqueness (Theorem 4.4, `lines 213–249`)**:
   proves the unimodular mediant equations and descent bound
   (`Papers.arxiv_2011_06318.theorem_2_mediant_equations`,
   `Papers.arxiv_2011_06318.theorem_2_descent_bound`), reducedness and uniqueness in the
   unit-interval tree (`Papers.arxiv_2011_06318.unitLevel_reducedForm`,
   `Papers.arxiv_2011_06318.unitLevel_nodup_rat`,
   `Papers.arxiv_2011_06318.theorem_2_unitSternBrocot`), the repaired $(0, \infty)$
   appearance-and-uniqueness theorems (`Papers.arxiv_2011_06318.theorem_2_fullSternBrocot`,
   `Papers.arxiv_2011_06318.theorem_2_fullSternBrocot_rat`), and the $[0, 1]$ domain witness
   `Papers.arxiv_2011_06318.errata_two_notMem_sbLevelSet`.
5. **Stern–Brocot Proof of Euclid's GCD Theorem (Theorem 4.5, `lines 252–259`)**:
   proves the Bézout theorem for positive coprime integers via `[0, 1]` level-set membership
   (`Papers.arxiv_2011_06318.theorem_3_pos_via_unitSternBrocot`) and for all coprime integers
   `m, n : ℤ` via the full Stern–Brocot tree (`Papers.arxiv_2011_06318.theorem_3_euclid_gcd`,
   `Papers.arxiv_2011_06318.gcdTheorem_of_sternBrocot`), plus the negative-rational boundary
   witness `Papers.arxiv_2011_06318.errata_neg_three_fifths_notMem_trees`.

## Main declarations

- `Papers.arxiv_2011_06318.IsReducedForm`, `Papers.arxiv_2011_06318.isReducedForm_def`,
  `Papers.arxiv_2011_06318.isReducedForm_iff`,
  `Papers.arxiv_2011_06318.instDecidableIsReducedForm`,
  `Papers.arxiv_2011_06318.isReducedForm_iff_isCoprime`,
  `Papers.arxiv_2011_06318.isReducedForm_of_isUnitReducedPair`,
  `Papers.arxiv_2011_06318.isReducedForm_reducedPair`,
  `Papers.arxiv_2011_06318.isReducedForm_three_five`,
  `Papers.arxiv_2011_06318.not_isReducedForm_two_four`,
  `Papers.arxiv_2011_06318.not_isReducedForm_one_zero`
- `Papers.arxiv_2011_06318.unitSternBrocotLevel_one`,
  `Papers.arxiv_2011_06318.theorem_1_base_case_one`,
  `Papers.arxiv_2011_06318.areFareyNeighbors_mediant_step`,
  `Papers.arxiv_2011_06318.theorem_1_unitLevel_pair`,
  `Papers.arxiv_2011_06318.theorem_1_unitSternBrocot`,
  `Papers.arxiv_2011_06318.theorem_1_fullSternBrocot_pair`,
  `Papers.arxiv_2011_06318.theorem_1_fullSternBrocot`,
  `Papers.arxiv_2011_06318.errata_not_farey_det_le_one_of_ordered`
- `Papers.arxiv_2011_06318.AreConsecutiveChildPair`,
  `Papers.arxiv_2011_06318.areConsecutiveChildPair_def`,
  `Papers.arxiv_2011_06318.areConsecutiveChildPair_iff`,
  `Papers.arxiv_2011_06318.areConsecutiveChildPair_iff_adj`,
  `Papers.arxiv_2011_06318.AreConsecutiveFullChildPair`,
  `Papers.arxiv_2011_06318.areConsecutiveFullChildPair_def`,
  `Papers.arxiv_2011_06318.areConsecutiveFullChildPair_iff`,
  `Papers.arxiv_2011_06318.areConsecutiveFullChildPair_iff_adj`,
  `Papers.arxiv_2011_06318.AreLevelAdjacent`,
  `Papers.arxiv_2011_06318.areLevelAdjacent_def`,
  `Papers.arxiv_2011_06318.areLevelAdjacent_iff`,
  `Papers.arxiv_2011_06318.areLevelAdjacent_iff_exists_idx`,
  `Papers.arxiv_2011_06318.areFareyNeighbors_of_areLevelAdjacent`,
  `Papers.arxiv_2011_06318.areLevelAdjacent_of_isChild_unitTree`,
  `Papers.arxiv_2011_06318.exists_areLevelAdjacent_of_areConsecutiveChildPair`,
  `Papers.arxiv_2011_06318.areFareyNeighbors_of_areConsecutiveChildPair`,
  `Papers.arxiv_2011_06318.areFareyNeighbors_of_areConsecutiveFullChildPair`,
  `Papers.arxiv_2011_06318.errata_areLevelAdjacent_not_areConsecutiveChildPair`,
  `Papers.arxiv_2011_06318.errata_areConsecutiveChildPair_not_areLevelAdjacent`
- `Papers.arxiv_2011_06318.theorem_2_mediant_equations`,
  `Papers.arxiv_2011_06318.theorem_2_descent_bound`,
  `Papers.arxiv_2011_06318.unitLevel_reducedForm`,
  `Papers.arxiv_2011_06318.unitLevel_nodup_rat`,
  `Papers.arxiv_2011_06318.nodup_map_pairToRat_unitLevel`,
  `Papers.arxiv_2011_06318.theorem_2_unitSternBrocot`,
  `Papers.arxiv_2011_06318.theorem_2_fullSternBrocot`,
  `Papers.arxiv_2011_06318.theorem_2_fullSternBrocot_rat`,
  `Papers.arxiv_2011_06318.errata_two_notMem_sbLevelSet`
- `Papers.arxiv_2011_06318.theorem_3_pos_via_unitSternBrocot`,
  `Papers.arxiv_2011_06318.theorem_3_euclid_gcd`,
  `Papers.arxiv_2011_06318.gcdTheorem_of_sternBrocot`,
  `Papers.arxiv_2011_06318.errata_neg_three_fifths_notMem_trees`

## Source correspondence

Coverage of Section 4 (`lines 182–259`) of `paper_template.tex` (`arXiv:2011.06318v1`):

- Definition 4.1 (Reduced Form, `lines 190–193`):
  `Papers.arxiv_2011_06318.IsReducedForm`, `Papers.arxiv_2011_06318.isReducedForm_def`,
  `Papers.arxiv_2011_06318.isReducedForm_iff`,
  `Papers.arxiv_2011_06318.instDecidableIsReducedForm`,
  `Papers.arxiv_2011_06318.isReducedForm_iff_isCoprime`,
  `Papers.arxiv_2011_06318.isReducedForm_of_isUnitReducedPair`,
  `Papers.arxiv_2011_06318.isReducedForm_reducedPair`,
  `Papers.arxiv_2011_06318.isReducedForm_three_five`,
  `Papers.arxiv_2011_06318.not_isReducedForm_two_four`,
  `Papers.arxiv_2011_06318.not_isReducedForm_one_zero`.
- Theorem 4.2 (`lines 195–205`):
  `Papers.arxiv_2011_06318.unitSternBrocotLevel_one`,
  `Papers.arxiv_2011_06318.theorem_1_base_case_one`,
  `Papers.arxiv_2011_06318.areFareyNeighbors_mediant_step`,
  `Papers.arxiv_2011_06318.theorem_1_unitLevel_pair`,
  `Papers.arxiv_2011_06318.theorem_1_unitSternBrocot`,
  `Papers.arxiv_2011_06318.theorem_1_fullSternBrocot_pair`,
  `Papers.arxiv_2011_06318.theorem_1_fullSternBrocot`,
  `Papers.arxiv_2011_06318.errata_not_farey_det_le_one_of_ordered`.
- Definition 4.3 (Consecutive, `lines 207–210`):
  `Papers.arxiv_2011_06318.AreConsecutiveChildPair`,
  `Papers.arxiv_2011_06318.areConsecutiveChildPair_def`,
  `Papers.arxiv_2011_06318.areConsecutiveChildPair_iff`,
  `Papers.arxiv_2011_06318.areConsecutiveChildPair_iff_adj`,
  `Papers.arxiv_2011_06318.AreConsecutiveFullChildPair`,
  `Papers.arxiv_2011_06318.areConsecutiveFullChildPair_def`,
  `Papers.arxiv_2011_06318.areConsecutiveFullChildPair_iff`,
  `Papers.arxiv_2011_06318.areConsecutiveFullChildPair_iff_adj`,
  `Papers.arxiv_2011_06318.AreLevelAdjacent`,
  `Papers.arxiv_2011_06318.areLevelAdjacent_def`,
  `Papers.arxiv_2011_06318.areLevelAdjacent_iff`,
  `Papers.arxiv_2011_06318.areLevelAdjacent_iff_exists_idx`,
  `Papers.arxiv_2011_06318.areFareyNeighbors_of_areLevelAdjacent`,
  `Papers.arxiv_2011_06318.areLevelAdjacent_of_isChild_unitTree`,
  `Papers.arxiv_2011_06318.exists_areLevelAdjacent_of_areConsecutiveChildPair`,
  `Papers.arxiv_2011_06318.areFareyNeighbors_of_areConsecutiveChildPair`,
  `Papers.arxiv_2011_06318.areFareyNeighbors_of_areConsecutiveFullChildPair`,
  `Papers.arxiv_2011_06318.errata_areLevelAdjacent_not_areConsecutiveChildPair`,
  `Papers.arxiv_2011_06318.errata_areConsecutiveChildPair_not_areLevelAdjacent`.
- Theorem 4.4 (`lines 213–249`):
  `Papers.arxiv_2011_06318.theorem_2_mediant_equations`,
  `Papers.arxiv_2011_06318.theorem_2_descent_bound`,
  `Papers.arxiv_2011_06318.unitLevel_reducedForm`,
  `Papers.arxiv_2011_06318.unitLevel_nodup_rat`,
  `Papers.arxiv_2011_06318.nodup_map_pairToRat_unitLevel`,
  `Papers.arxiv_2011_06318.theorem_2_unitSternBrocot`,
  `Papers.arxiv_2011_06318.theorem_2_fullSternBrocot`,
  `Papers.arxiv_2011_06318.theorem_2_fullSternBrocot_rat`,
  `Papers.arxiv_2011_06318.errata_two_notMem_sbLevelSet`.
- Theorem 4.5 (`lines 252–259`):
  `Papers.arxiv_2011_06318.theorem_3_pos_via_unitSternBrocot`,
  `Papers.arxiv_2011_06318.theorem_3_euclid_gcd`,
  `Papers.arxiv_2011_06318.gcdTheorem_of_sternBrocot`,
  `Papers.arxiv_2011_06318.errata_neg_three_fifths_notMem_trees`.

## Formalization notes

- **Unimodular determinant claim in Theorem 4.2 (`line 203`, `arXiv:2011.06318v1`)**: the proof
  asserts that $0 \le m_1 / n_1 \le m_2 / n_2 \le 1$ gives $0 \le n_1 m_2 - m_1 n_2 \le 1$, which
  holds only for adjacent pairs in $S_k$ rather than arbitrary ordered fractions in $[0, 1]$
  (`errata_not_farey_det_le_one_of_ordered`). Line 204 also has a typographical `n_2` for `m_2` in
  `n_1(m_1 + n_2) - m_1(n_1 + n_2)`.
- **Consecutive fractions vs. level adjacency (Definition 4.3, `lines 207–210`,
  `arXiv:2011.06318v1`)**: Definition 4.3 defines consecutive fractions via direct parent-child
  edges (`AreConsecutiveChildPair`), whereas level-insertion proofs use adjacent elements of $S_k$
  (`AreLevelAdjacent`). Both imply `Rat.AreFareyNeighbors`, and every direct parent-child pair is
  level-adjacent at depth `w.length + 2`, yet the two relations diverge at $S_3$
  (`errata_areLevelAdjacent_not_areConsecutiveChildPair`,
  `errata_areConsecutiveChildPair_not_areLevelAdjacent`).
- **Domain scope and proof typos in Theorems 4.4–4.5 (`lines 213–259`, `arXiv:2011.06318v1`)**:
  $S_0 = \{0, 1\}$ generates only $[0, 1] \cap \mathbb{Q}$ (`errata_two_notMem_sbLevelSet`), while
  Theorem 4.4's proof applies to all positive reduced fractions $a / b$ (`a, b > 0`), and negative
  coprime fractions lie outside both the `[0, 1]` and $(0, \infty)$ trees
  (`errata_neg_three_fifths_notMem_trees`) so Theorem 4.5 requires sign and zero reductions. Lines
  237 and 240 also contain typos (`m_1 n` for `m_1 b` and `m_1 a` for `n_1 a`), and line 233's
  `m_1 n_2 b < a n_1 n_2` requires `n_2 > 0` whereas cross-multiplication holds for `n_2 ≥ 0`
  (`theorem_2_descent_bound`).
-/

@[expose] public section

namespace Papers.arxiv_2011_06318

open PaperLib

/-! ### Definition 4.1: Reduced Form -/

/-- A pair `(m, n) : ℤ × ℤ` represents a fraction in reduced form if `n ≠ 0` and
`Int.gcd m n = 1`. -/
def IsReducedForm (m n : ℤ) : Prop :=
  n ≠ 0 ∧ Int.gcd m n = 1

/-- Definitional characterization of `Papers.arxiv_2011_06318.IsReducedForm`. -/
lemma isReducedForm_def (m n : ℤ) : IsReducedForm m n ↔ n ≠ 0 ∧ Int.gcd m n = 1 :=
  Iff.rfl

/-- Unfolding equivalence for `Papers.arxiv_2011_06318.IsReducedForm`. -/
@[simp, grind =]
lemma isReducedForm_iff {m n : ℤ} : IsReducedForm m n ↔ n ≠ 0 ∧ Int.gcd m n = 1 :=
  Iff.rfl

/-- Decidability instance for `Papers.arxiv_2011_06318.IsReducedForm`. -/
instance instDecidableIsReducedForm (m n : ℤ) : Decidable (IsReducedForm m n) :=
  inferInstanceAs (Decidable (n ≠ 0 ∧ Int.gcd m n = 1))

/-- Characterization of `Papers.arxiv_2011_06318.IsReducedForm` via nonzero denominator and Bézout
coprimality `IsCoprime m n`. -/
theorem isReducedForm_iff_isCoprime {m n : ℤ} : IsReducedForm m n ↔ n ≠ 0 ∧ IsCoprime m n := by
  rw [isReducedForm_iff, Int.isCoprime_iff_gcd_eq_one]

/-- Every unit reduced pair `u : ℤ × ℤ` is in reduced form. -/
theorem isReducedForm_of_isUnitReducedPair {u : ℤ × ℤ} (hu : Int.IsUnitReducedPair u) :
    IsReducedForm u.1 u.2 :=
  isReducedForm_iff.mpr ⟨hu.denom_pos.ne', hu.gcd_eq_one⟩

/-- The canonical reduced pair `r.reducedPair` of any `r : ℚ` is in reduced form. -/
theorem isReducedForm_reducedPair (r : ℚ) : IsReducedForm r.reducedPair.1 r.reducedPair.2 :=
  isReducedForm_iff.mpr ⟨(Rat.reducedPair_snd_pos r).ne', Rat.gcd_reducedPair r⟩

/-- Concrete positive witness: `(3, 5)` is in reduced form. -/
theorem isReducedForm_three_five : IsReducedForm 3 5 := by
  decide

/-- Concrete negative witness: `(2, 4)` is not in reduced form. -/
theorem not_isReducedForm_two_four : ¬ IsReducedForm 2 4 := by
  decide

/-- Concrete zero-denominator witness: `(1, 0)` is not in reduced form. -/
theorem not_isReducedForm_one_zero : ¬ IsReducedForm 1 0 := by
  decide

/-! ### Theorem 4.2: Bézout Identities from Stern–Brocot Unimodularity -/

/-- Explicit evaluation of the level-$1$ unit Stern–Brocot list:
`Rat.unitSternBrocotLevel 1 = [(0, 1), (1, 2), (1, 1)]`. -/
theorem unitSternBrocotLevel_one : Rat.unitSternBrocotLevel 1 = [(0, 1), (1, 2), (1, 1)] := by
  rw [Rat.unitSternBrocotLevel_succ, Rat.unitSternBrocotLevel_zero, sternMediantStep_cons_cons,
    sternMediantStep_singleton]
  norm_num

/-- Base case `k = 1` for Theorem 4.2: `Rat.unitSternBrocotLevel 1` is `[(0, 1), (1, 2), (1, 1)]`
with unimodular determinants `(1)(1) - (0)(2) = 1` and `(1)(2) - (1)(1) = 1`. -/
theorem theorem_1_base_case_one :
    Rat.unitSternBrocotLevel 1 = [(0, 1), (1, 2), (1, 1)] ∧
      Int.AreFareyNeighbors (0, 1) (1, 2) ∧ Int.AreFareyNeighbors (1, 2) (1, 1) := by
  refine ⟨unitSternBrocotLevel_one, ?_, ?_⟩
  · rw [Int.areFareyNeighbors_iff]
    norm_num
  · rw [Int.areFareyNeighbors_iff]
    norm_num

/-- Inductive unimodular step identity: if `u` and `v` are Farey neighbors, then `u` and
`Int.fareyMediant u v` are Farey neighbors, and `Int.fareyMediant u v` and `v` are Farey
neighbors. -/
theorem areFareyNeighbors_mediant_step {u v : ℤ × ℤ} (h : Int.AreFareyNeighbors u v) :
    Int.AreFareyNeighbors u (Int.fareyMediant u v) ∧
      Int.AreFareyNeighbors (Int.fareyMediant u v) v :=
  ⟨h.left_fareyMediant, h.fareyMediant_right⟩

/-- Every pair `(m, n)` appearing in `Rat.unitSternBrocotLevel k` is in reduced form and admits
`x, y : ℤ` with `m * x + n * y = 1`, obtained directly from an adjacent Farey neighbor at level
`k`. -/
theorem theorem_1_unitLevel_pair {k : ℕ} {m n : ℤ}
    (hmem : (m, n) ∈ Rat.unitSternBrocotLevel k) :
    IsReducedForm m n ∧ ∃ x y : ℤ, m * x + n * y = 1 := by
  refine ⟨isReducedForm_of_isUnitReducedPair (Rat.isUnitReducedPair_unitSternBrocotLevel hmem), ?_⟩
  rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, hi_eq⟩
  have hlen : (Rat.unitSternBrocotLevel k).length = 2 ^ k + 1 := Rat.length_unitSternBrocotLevel k
  have hi_le : i ≤ 2 ^ k := by omega
  rcases lt_or_eq_of_le hi_le with hi_lt | rfl
  · have hneigh := Rat.areFareyNeighbors_unitSternBrocotLevel k i hi_lt hi (by omega)
    rw [hi_eq, Int.areFareyNeighbors_iff] at hneigh
    refine ⟨-((Rat.unitSternBrocotLevel k)[i + 1]'(by omega)).2,
      ((Rat.unitSternBrocotLevel k)[i + 1]'(by omega)).1, ?_⟩
    linear_combination hneigh
  · have hpos : 0 < 2 ^ k := pow_pos (by decide) k
    have hj_lt : 2 ^ k - 1 < 2 ^ k := Nat.sub_lt hpos Nat.one_pos
    have hsucc : 2 ^ k - 1 + 1 = 2 ^ k := Nat.sub_add_cancel hpos
    have hneigh := Rat.areFareyNeighbors_unitSternBrocotLevel k (2 ^ k - 1) hj_lt
      (by omega) (by rw [hsucc]; exact hi)
    have heq' : (Rat.unitSternBrocotLevel k)[2 ^ k - 1 + 1]'(by rw [hsucc]; exact hi) = (m, n) := by
      simpa [hsucc] using hi_eq
    rw [heq', Int.areFareyNeighbors_iff] at hneigh
    refine ⟨((Rat.unitSternBrocotLevel k)[2 ^ k - 1]'(by omega)).2,
      -((Rat.unitSternBrocotLevel k)[2 ^ k - 1]'(by omega)).1, ?_⟩
    linear_combination hneigh

/-- If `(m : ℚ) / n` appears in some unit-interval Stern–Brocot level set `sbLevelSet k` and
`(m, n)` is in reduced form, then there exist `x, y : ℤ` with `m * x + n * y = 1`. -/
theorem theorem_1_unitSternBrocot {m n : ℤ} (hmem : ∃ k : ℕ, (m : ℚ) / n ∈ sbLevelSet k)
    (hred : IsReducedForm m n) : ∃ x y : ℤ, m * x + n * y = 1 := by
  rcases hmem with ⟨k, hk⟩
  rw [sbLevelSet_def, Rat.unitSternBrocotSet_def, List.mem_toFinset, List.mem_map] at hk
  rcases hk with ⟨p, hp_mem, hp_eq⟩
  have hp_red : (Int.pairToRat p).reducedPair = p :=
    (Rat.isUnitReducedPair_unitSternBrocotLevel hp_mem).reducedPair_pairToRat
  rcases isReducedForm_iff.mp hred with ⟨hn_ne, hgcd⟩
  rcases hn_ne.lt_or_gt with hn_neg | hn_pos
  · have hpos : 0 < -n := neg_pos.mpr hn_neg
    have hgcd_neg : Int.gcd (-m) (-n) = 1 := by
      simpa [Int.gcd_def, Int.natAbs_neg] using hgcd
    have hrat_eq : Int.pairToRat (-m, -n) = Int.pairToRat p := by
      rw [hp_eq, Int.pairToRat_mk]
      push_cast
      field_simp [Int.cast_ne_zero.mpr hn_ne]
    have hpair_eq : (-m, -n) = p := by
      calc
        (-m, -n) = (Int.pairToRat (-m, -n)).reducedPair :=
          (Rat.reducedPair_pairToRat (u := (-m, -n)) hpos hgcd_neg).symm
        _ = (Int.pairToRat p).reducedPair := by rw [hrat_eq]
        _ = p := hp_red
    have hp_bez := (theorem_1_unitLevel_pair (hpair_eq ▸ hp_mem)).2
    rcases hp_bez with ⟨x, y, hxy⟩
    exact ⟨-x, -y, by linear_combination hxy⟩
  · have hrat_eq : Int.pairToRat (m, n) = Int.pairToRat p := by
      rw [hp_eq, Int.pairToRat_mk]
    have hpair_eq : (m, n) = p := by
      calc
        (m, n) = (Int.pairToRat (m, n)).reducedPair :=
          (Rat.reducedPair_pairToRat (u := (m, n)) hn_pos hgcd).symm
        _ = (Int.pairToRat p).reducedPair := by rw [hrat_eq]
        _ = p := hp_red
    exact (theorem_1_unitLevel_pair (hpair_eq ▸ hp_mem)).2

/-- Every Stern–Brocot vertex pair `Int.sternBrocotPair w` is in reduced form and admits
`x, y : ℤ` with `(Int.sternBrocotPair w).1 * x + (Int.sternBrocotPair w).2 * y = 1`. -/
theorem theorem_1_fullSternBrocot_pair (w : List Bool) :
    IsReducedForm (Int.sternBrocotPair w).1 (Int.sternBrocotPair w).2 ∧
      ∃ x y : ℤ, (Int.sternBrocotPair w).1 * x + (Int.sternBrocotPair w).2 * y = 1 :=
  ⟨isReducedForm_iff.mpr ⟨(Int.sternBrocotPair_snd_pos w).ne', Int.gcd_sternBrocotPair_eq_one w⟩,
    Int.exists_bezout_sternBrocotPair w⟩

/-- If `(m : ℚ) / n` appears as a positive Stern–Brocot value `Rat.sternBrocotVal w` and `(m, n)`
is in reduced form, then there exist `x, y : ℤ` with `m * x + n * y = 1`. -/
theorem theorem_1_fullSternBrocot {m n : ℤ}
    (hmem : ∃ w : List Bool, (Rat.sternBrocotVal w : ℚ) = (m : ℚ) / n)
    (hred : IsReducedForm m n) : ∃ x y : ℤ, m * x + n * y = 1 := by
  rcases hmem with ⟨w, hw⟩
  rcases isReducedForm_iff.mp hred with ⟨hn_ne, hgcd⟩
  rcases hn_ne.lt_or_gt with hn_neg | hn_pos
  · have hpos : 0 < -n := neg_pos.mpr hn_neg
    have hgcd_neg : Int.gcd (-m) (-n) = 1 := by
      simpa [Int.gcd_def, Int.natAbs_neg] using hgcd
    have hrat_eq : Int.pairToRat (-m, -n) = (Rat.sternBrocotVal w : ℚ) := by
      rw [hw, Int.pairToRat_mk]
      push_cast
      field_simp [Int.cast_ne_zero.mpr hn_ne]
    have hpair_eq : (-m, -n) = Int.sternBrocotPair w := by
      calc
        (-m, -n) = (Int.pairToRat (-m, -n)).reducedPair :=
          (Rat.reducedPair_pairToRat (u := (-m, -n)) hpos hgcd_neg).symm
        _ = (Rat.sternBrocotVal w).1.reducedPair := by rw [hrat_eq]
        _ = Int.sternBrocotPair w := Rat.reducedPair_sternBrocotVal w
    rcases (theorem_1_fullSternBrocot_pair w).2 with ⟨x, y, hxy⟩
    rw [← hpair_eq] at hxy
    exact ⟨-x, -y, by linear_combination hxy⟩
  · have hrat_eq : Int.pairToRat (m, n) = (Rat.sternBrocotVal w : ℚ) := by
      rw [hw, Int.pairToRat_mk]
    have hpair_eq : (m, n) = Int.sternBrocotPair w := by
      calc
        (m, n) = (Int.pairToRat (m, n)).reducedPair :=
          (Rat.reducedPair_pairToRat (u := (m, n)) hn_pos hgcd).symm
        _ = (Rat.sternBrocotVal w).1.reducedPair := by rw [hrat_eq]
        _ = Int.sternBrocotPair w := Rat.reducedPair_sternBrocotVal w
    rcases (theorem_1_fullSternBrocot_pair w).2 with ⟨x, y, hxy⟩
    rw [← hpair_eq] at hxy
    exact ⟨x, y, hxy⟩

/-- Determinant counterexample for arbitrary ordered reduced fractions in `sbLevelSet 2`: `1 / 3`
and `1 / 1` satisfy `0 ≤ 1 / 3 < 1 / 1 ≤ 1` with positive reduced denominators and
`3 * 1 ≠ 1 * 1`, yet `1 < 3 * 1 - 1 * 1`. -/
theorem errata_not_farey_det_le_one_of_ordered :
    ((1 : ℚ) / (3 : ℤ)) ∈ sbLevelSet 2 ∧ ((1 : ℚ) / (1 : ℤ)) ∈ sbLevelSet 2 ∧
      IsReducedForm 1 3 ∧ IsReducedForm 1 1 ∧ (0 : ℤ) < 3 ∧ (0 : ℤ) < 1 ∧
      (0 : ℚ) ≤ (1 : ℚ) / (3 : ℤ) ∧ (1 : ℚ) / (3 : ℤ) < (1 : ℚ) / (1 : ℤ) ∧
      (1 : ℚ) / (1 : ℤ) ≤ 1 ∧ (3 : ℤ) * 1 ≠ 1 * 1 ∧ 1 < (3 : ℤ) * 1 - 1 * 1 := by
  have hs2 : sbLevelSet 2 = {0, 1 / 3, 1 / 2, 2 / 3, 1} := sbLevelSet_two
  refine ⟨?_, ?_, by decide, by decide, by omega, by omega, by norm_num, by norm_num,
    by norm_num, by omega, by omega⟩
  · rw [hs2]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    norm_num
  · rw [hs2]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    norm_num

/-! ### Definition 4.3: Consecutive Child Pairs and Level-Adjacent Fractions -/

/-- Direct parent-child relation in the unit-interval Stern–Brocot tree `(0, 1) ∩ ℚ`: one of
`p, q` is a direct child of the other in `(Rat.unitSternBrocotGraph, ⟨1 / 2, _⟩)`. -/
def AreConsecutiveChildPair (p q : {x : ℚ // 0 < x ∧ x < 1}) : Prop :=
  Rat.isTree_unitSternBrocotGraph.IsChild ⟨1 / 2, by norm_num⟩ p q ∨
    Rat.isTree_unitSternBrocotGraph.IsChild ⟨1 / 2, by norm_num⟩ q p

/-- Definitional characterization of `Papers.arxiv_2011_06318.AreConsecutiveChildPair`. -/
lemma areConsecutiveChildPair_def (p q : {x : ℚ // 0 < x ∧ x < 1}) :
    AreConsecutiveChildPair p q ↔
      Rat.isTree_unitSternBrocotGraph.IsChild ⟨1 / 2, by norm_num⟩ p q ∨
        Rat.isTree_unitSternBrocotGraph.IsChild ⟨1 / 2, by norm_num⟩ q p :=
  Iff.rfl

/-- Unfolding characterization of `Papers.arxiv_2011_06318.AreConsecutiveChildPair`. -/
@[simp, grind =]
lemma areConsecutiveChildPair_iff {p q : {x : ℚ // 0 < x ∧ x < 1}} :
    AreConsecutiveChildPair p q ↔
      Rat.isTree_unitSternBrocotGraph.IsChild ⟨1 / 2, by norm_num⟩ p q ∨
        Rat.isTree_unitSternBrocotGraph.IsChild ⟨1 / 2, by norm_num⟩ q p :=
  Iff.rfl

/-- Two rationals in `(0, 1) ∩ ℚ` form a consecutive child pair if and only if they are adjacent in
`Rat.unitSternBrocotGraph`. -/
theorem areConsecutiveChildPair_iff_adj (p q : {x : ℚ // 0 < x ∧ x < 1}) :
    AreConsecutiveChildPair p q ↔ Rat.unitSternBrocotGraph.Adj p q := by
  rw [areConsecutiveChildPair_iff, isChild_unitTree_iff, isChild_unitTree_iff,
    Rat.unitSternBrocotGraph_adj_iff_child, unitLeftChild_def, unitRightChild_def]
  tauto

/-- Direct parent-child relation in the full positive-rational Stern–Brocot tree `ℚ_{>0}`: one of
`p, q` is a direct child of the other in `(Rat.sternBrocotGraph, ⟨1, one_pos⟩)`. -/
def AreConsecutiveFullChildPair (p q : {x : ℚ // 0 < x}) : Prop :=
  Rat.isTree_sternBrocotGraph.IsChild ⟨1, one_pos⟩ p q ∨
    Rat.isTree_sternBrocotGraph.IsChild ⟨1, one_pos⟩ q p

/-- Definitional characterization of `Papers.arxiv_2011_06318.AreConsecutiveFullChildPair`. -/
lemma areConsecutiveFullChildPair_def (p q : {x : ℚ // 0 < x}) :
    AreConsecutiveFullChildPair p q ↔
      Rat.isTree_sternBrocotGraph.IsChild ⟨1, one_pos⟩ p q ∨
        Rat.isTree_sternBrocotGraph.IsChild ⟨1, one_pos⟩ q p :=
  Iff.rfl

/-- Unfolding characterization of `Papers.arxiv_2011_06318.AreConsecutiveFullChildPair`. -/
@[simp, grind =]
lemma areConsecutiveFullChildPair_iff {p q : {x : ℚ // 0 < x}} :
    AreConsecutiveFullChildPair p q ↔
      Rat.isTree_sternBrocotGraph.IsChild ⟨1, one_pos⟩ p q ∨
        Rat.isTree_sternBrocotGraph.IsChild ⟨1, one_pos⟩ q p :=
  Iff.rfl

/-- Two positive rationals form a consecutive child pair in the full tree if and only if they are
adjacent in `Rat.sternBrocotGraph`. -/
theorem areConsecutiveFullChildPair_iff_adj (p q : {x : ℚ // 0 < x}) :
    AreConsecutiveFullChildPair p q ↔ Rat.sternBrocotGraph.Adj p q := by
  rw [areConsecutiveFullChildPair_iff, isChild_fullTree_iff, isChild_fullTree_iff,
    Rat.sternBrocotGraph_adj_iff_child, fullLeftChild_def, fullRightChild_def]
  tauto

/-- Two rationals `p, q : ℚ` are adjacent at Stern–Brocot level `k` if `p < q`, both lie in
`sbLevelSet k`, and no element of `sbLevelSet k` lies strictly between `p` and `q`. -/
def AreLevelAdjacent (k : ℕ) (p q : ℚ) : Prop :=
  p < q ∧ p ∈ sbLevelSet k ∧ q ∈ sbLevelSet k ∧ ∀ x ∈ sbLevelSet k, ¬ (p < x ∧ x < q)

/-- Definitional characterization of `Papers.arxiv_2011_06318.AreLevelAdjacent`. -/
lemma areLevelAdjacent_def (k : ℕ) (p q : ℚ) :
    AreLevelAdjacent k p q ↔
      p < q ∧ p ∈ sbLevelSet k ∧ q ∈ sbLevelSet k ∧ ∀ x ∈ sbLevelSet k, ¬ (p < x ∧ x < q) :=
  Iff.rfl

/-- Unfolding characterization of `Papers.arxiv_2011_06318.AreLevelAdjacent`. -/
@[simp, grind =]
lemma areLevelAdjacent_iff {k : ℕ} {p q : ℚ} :
    AreLevelAdjacent k p q ↔
      p < q ∧ p ∈ sbLevelSet k ∧ q ∈ sbLevelSet k ∧ ∀ x ∈ sbLevelSet k, ¬ (p < x ∧ x < q) :=
  Iff.rfl

private lemma strictMono_unitLevel_pairToRat (k : ℕ) :
    StrictMono (fun i : Fin (2 ^ k + 1) ↦
      Int.pairToRat ((Rat.unitSternBrocotLevel k)[i.1]'(by
        rw [Rat.length_unitSternBrocotLevel]; omega))) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  have h1 := Rat.isUnitReducedPair_unitSternBrocotLevel (List.getElem_mem
    (by rw [Rat.length_unitSternBrocotLevel]; omega : i.1 < (Rat.unitSternBrocotLevel k).length))
  have h2 := Rat.isUnitReducedPair_unitSternBrocotLevel (List.getElem_mem
    (by rw [Rat.length_unitSternBrocotLevel]; omega :
      i.1 + 1 < (Rat.unitSternBrocotLevel k).length))
  exact Int.pairToRat_lt_of_areFareyNeighbors
    (Rat.areFareyNeighbors_unitSternBrocotLevel k i.1 i.2
      (by rw [Rat.length_unitSternBrocotLevel]; omega)
      (by rw [Rat.length_unitSternBrocotLevel]; omega))
    h1.denom_pos h2.denom_pos

private lemma mem_sbLevelSet_iff_exists_idx {k : ℕ} {r : ℚ} :
    r ∈ sbLevelSet k ↔ ∃ i : Fin (2 ^ k + 1),
      Int.pairToRat ((Rat.unitSternBrocotLevel k)[i.1]'(by
        rw [Rat.length_unitSternBrocotLevel]; omega)) = r := by
  rw [sbLevelSet_def, Rat.unitSternBrocotSet_def, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases List.mem_iff_getElem.mp hp with ⟨i, hi, rfl⟩
    exact ⟨⟨i, by rwa [Rat.length_unitSternBrocotLevel] at hi⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, List.getElem_mem _, rfl⟩

private lemma list_getElem_eq_of_idx {α : Type*} {l : List α} {i j : ℕ}
    (hij : i = j) (hi : i < l.length) (hj : j < l.length) :
    l[i]'hi = l[j]'hj := by
  subst hij
  rfl

/-- Equivalence between `AreLevelAdjacent k p q` and `(p, q)` appearing as consecutive entries in
`Rat.unitSternBrocotLevel k`. -/
theorem areLevelAdjacent_iff_exists_idx (k : ℕ) (p q : ℚ) :
    AreLevelAdjacent k p q ↔
      ∃ (i : ℕ) (hi : i + 1 < (Rat.unitSternBrocotLevel k).length),
        Int.pairToRat (Rat.unitSternBrocotLevel k)[i] = p ∧
          Int.pairToRat (Rat.unitSternBrocotLevel k)[i + 1] = q := by
  let f : Fin (2 ^ k + 1) → ℚ := fun i ↦
    Int.pairToRat ((Rat.unitSternBrocotLevel k)[i.1]'(by
      rw [Rat.length_unitSternBrocotLevel]; omega))
  have hf : StrictMono f := strictMono_unitLevel_pairToRat k
  have hlen : (Rat.unitSternBrocotLevel k).length = 2 ^ k + 1 := Rat.length_unitSternBrocotLevel k
  rw [areLevelAdjacent_iff]
  constructor
  · rintro ⟨hpq, hp, hq, hno⟩
    rcases mem_sbLevelSet_iff_exists_idx.mp hp with ⟨i, rfl⟩
    rcases mem_sbLevelSet_iff_exists_idx.mp hq with ⟨j, rfl⟩
    have hij : i < j := hf.lt_iff_lt.mp hpq
    have hj_eq : j.1 = i.1 + 1 := by
      by_contra hne
      have hlt : i.1 + 1 < j.1 := by simp only [Fin.lt_def] at hij; omega
      let mid : Fin (2 ^ k + 1) := ⟨i.1 + 1, by omega⟩
      have hmid_mem : f mid ∈ sbLevelSet k := mem_sbLevelSet_iff_exists_idx.mpr ⟨mid, rfl⟩
      exact hno (f mid) hmid_mem
        ⟨hf (show i < mid by simp [Fin.lt_def, mid]),
         hf (show mid < j by simp [Fin.lt_def, mid, hlt])⟩
    refine ⟨i.1, by rw [hlen]; omega, rfl, ?_⟩
    congr 1
    exact list_getElem_eq_of_idx hj_eq.symm _ _
  · rintro ⟨i, hi, hp_eq, hq_eq⟩
    have hi1 : i + 1 < 2 ^ k + 1 := by rwa [← hlen]
    have hp_f : f ⟨i, by omega⟩ = p := by simpa [f] using hp_eq
    have hq_f : f ⟨i + 1, hi1⟩ = q := by simpa [f] using hq_eq
    refine ⟨hp_f ▸ hq_f ▸ hf (show (⟨i, by omega⟩ : Fin (2 ^ k + 1)) < ⟨i + 1, hi1⟩ by
        simp [Fin.lt_def]),
      hp_f ▸ mem_sbLevelSet_iff_exists_idx.mpr ⟨⟨i, by omega⟩, rfl⟩,
      hq_f ▸ mem_sbLevelSet_iff_exists_idx.mpr ⟨⟨i + 1, hi1⟩, rfl⟩, fun x hx ⟨hpx, hxq⟩ ↦ ?_⟩
    rcases mem_sbLevelSet_iff_exists_idx.mp hx with ⟨j, rfl⟩
    have hpx' : f ⟨i, by omega⟩ < f j := by rwa [hp_f]
    have hxq' : f j < f ⟨i + 1, hi1⟩ := by rwa [hq_f]
    have h1 : (⟨i, by omega⟩ : Fin (2 ^ k + 1)) < j := hf.lt_iff_lt.mp hpx'
    have h2 : j < (⟨i + 1, hi1⟩ : Fin (2 ^ k + 1)) := hf.lt_iff_lt.mp hxq'
    simp only [Fin.lt_def] at h1 h2
    omega

/-- Any level-adjacent pair `AreLevelAdjacent k p q` satisfies `Rat.AreFareyNeighbors p q`. -/
theorem areFareyNeighbors_of_areLevelAdjacent {k : ℕ} {p q : ℚ} (h : AreLevelAdjacent k p q) :
    Rat.AreFareyNeighbors p q := by
  rcases (areLevelAdjacent_iff_exists_idx k p q).mp h with ⟨i, hi, rfl, rfl⟩
  have h1 := Rat.isUnitReducedPair_unitSternBrocotLevel (List.getElem_mem (Nat.lt_of_succ_lt hi))
  have h2 := Rat.isUnitReducedPair_unitSternBrocotLevel (List.getElem_mem hi)
  have hlen : (Rat.unitSternBrocotLevel k).length = 2 ^ k + 1 := Rat.length_unitSternBrocotLevel k
  have hi_lt : i < 2 ^ k := by omega
  rw [Rat.areFareyNeighbors_iff_int, h1.reducedPair_pairToRat, h2.reducedPair_pairToRat]
  exact Rat.areFareyNeighbors_unitSternBrocotLevel k i hi_lt (Nat.lt_of_succ_lt hi) hi

private lemma unitSternBrocotLevel_getElem_two_mul_step (n k : ℕ) (hk : k ≤ 2 ^ n)
    (h1 : 2 * k < (Rat.unitSternBrocotLevel (n + 1)).length)
    (h2 : k < (Rat.unitSternBrocotLevel n).length := by
      rw [Rat.length_unitSternBrocotLevel]; omega) :
    (Rat.unitSternBrocotLevel (n + 1))[2 * k]'h1 = (Rat.unitSternBrocotLevel n)[k]'h2 := by
  simp only [Rat.unitSternBrocotLevel_def] at h1 h2 ⊢
  exact sternRowGen_getElem_two_mul ((0, 1) : ℤ × ℤ) (1, 1) n k hk h1

private lemma unitSternBrocotLevel_getElem_odd_eq_pair (w : List Bool) {n : ℕ}
    (hn : n = w.length + 1)
    (hidx : 2 * Nat.sternWordIdx w + 1 < (Rat.unitSternBrocotLevel n).length) :
    (Rat.unitSternBrocotLevel n)[2 * Nat.sternWordIdx w + 1]'hidx =
      Int.unitSternBrocotPair w := by
  subst hn
  simp only [Rat.unitSternBrocotLevel_def] at hidx ⊢
  exact (Nat.unitSternBrocotPair_eq_sternRowGen w hidx).symm

/-- Every direct parent-child edge in `(Rat.unitSternBrocotGraph, ⟨1 / 2, _⟩)` gives a pair that
is level-adjacent at depth `(Rat.unitSternBrocotEquiv.symm p).length + 2`. -/
theorem areLevelAdjacent_of_isChild_unitTree {p q : {x : ℚ // 0 < x ∧ x < 1}}
    (h : Rat.isTree_unitSternBrocotGraph.IsChild ⟨1 / 2, by norm_num⟩ p q) :
    (q < p ∧ AreLevelAdjacent ((Rat.unitSternBrocotEquiv.symm p).length + 2) q.1 p.1) ∨
      (p < q ∧ AreLevelAdjacent ((Rat.unitSternBrocotEquiv.symm p).length + 2) p.1 q.1) := by
  set w := Rat.unitSternBrocotEquiv.symm p
  set k := Nat.sternWordIdx w
  have hk : k < 2 ^ w.length := Nat.sternWordIdx_lt_two_pow w
  have hp_val : Rat.unitSternBrocotVal w = p := Rat.unitSternBrocotEquiv_symm_apply_eq p
  have hlen : (Rat.unitSternBrocotLevel (w.length + 2)).length = 2 ^ (w.length + 2) + 1 :=
    Rat.length_unitSternBrocotLevel (w.length + 2)
  have hbound : 4 * k + 3 < (Rat.unitSternBrocotLevel (w.length + 2)).length := by
    have hpow : 2 ^ (w.length + 2) = 4 * 2 ^ w.length := by ring
    rw [hlen, hpow]
    omega
  have hp_idx : (Rat.unitSternBrocotLevel (w.length + 2))[4 * k + 2]'(by omega) =
      Int.unitSternBrocotPair w := by
    have harg : 4 * k + 2 = 2 * (2 * k + 1) := by omega
    have h2k1 : 2 * k + 1 ≤ 2 ^ (w.length + 1) := by rw [pow_succ']; omega
    have h2k1_lt : 2 * k + 1 < (Rat.unitSternBrocotLevel (w.length + 1)).length := by
      rw [Rat.length_unitSternBrocotLevel, pow_succ']; omega
    have h2mul_lt : 2 * (2 * k + 1) < (Rat.unitSternBrocotLevel (w.length + 2)).length := by
      omega
    have heq := unitSternBrocotLevel_getElem_two_mul_step (w.length + 1) (2 * k + 1) h2k1
      h2mul_lt h2k1_lt
    rw [list_getElem_eq_of_idx harg (by omega) h2mul_lt, heq,
      unitSternBrocotLevel_getElem_odd_eq_pair w rfl h2k1_lt]
  have hp_rat : Int.pairToRat ((Rat.unitSternBrocotLevel (w.length + 2))[4 * k + 2]'(by omega)) =
      p.1 := by
    rw [hp_idx, ← Rat.coe_unitSternBrocotVal, hp_val]
  rcases (isChild_unitTree_iff p q).mp h with rfl | rfl
  · left
    refine ⟨unitLeftChild_lt p, ?_⟩
    have hq_idx : (Rat.unitSternBrocotLevel (w.length + 2))[4 * k + 1]'(by omega) =
        Int.unitSternBrocotPair (false :: w) := by
      have harg : 4 * k + 1 = 2 * Nat.sternWordIdx (false :: w) + 1 := by
        rw [Nat.sternWordIdx_false_cons]; omega
      have hidx' : 2 * Nat.sternWordIdx (false :: w) + 1 <
          (Rat.unitSternBrocotLevel (w.length + 2)).length := by
        omega
      rw [list_getElem_eq_of_idx harg (by omega) hidx',
        unitSternBrocotLevel_getElem_odd_eq_pair (false :: w) (by simp) hidx']
    have hq_rat :
        Int.pairToRat ((Rat.unitSternBrocotLevel (w.length + 2))[4 * k + 1]'(by omega)) =
          (unitLeftChild p).1 := by
      rw [hq_idx, ← Rat.coe_unitSternBrocotVal, unitLeftChild_def,
        Rat.unitSternBrocotLeftChild_def]
    exact (areLevelAdjacent_iff_exists_idx (w.length + 2) (unitLeftChild p).1 p.1).mpr
      ⟨4 * k + 1, by omega, hq_rat, hp_rat⟩
  · right
    refine ⟨lt_unitRightChild p, ?_⟩
    have hq_idx : (Rat.unitSternBrocotLevel (w.length + 2))[4 * k + 3]'(by omega) =
        Int.unitSternBrocotPair (true :: w) := by
      have harg : 4 * k + 3 = 2 * Nat.sternWordIdx (true :: w) + 1 := by
        rw [Nat.sternWordIdx_true_cons]; omega
      have hidx' : 2 * Nat.sternWordIdx (true :: w) + 1 <
          (Rat.unitSternBrocotLevel (w.length + 2)).length := by
        omega
      rw [list_getElem_eq_of_idx harg (by omega) hidx',
        unitSternBrocotLevel_getElem_odd_eq_pair (true :: w) (by simp) hidx']
    have hq_rat :
        Int.pairToRat ((Rat.unitSternBrocotLevel (w.length + 2))[4 * k + 3]'(by omega)) =
          (unitRightChild p).1 := by
      rw [hq_idx, ← Rat.coe_unitSternBrocotVal, unitRightChild_def,
        Rat.unitSternBrocotRightChild_def]
    exact (areLevelAdjacent_iff_exists_idx (w.length + 2) p.1 (unitRightChild p).1).mpr
      ⟨4 * k + 2, hbound, hp_rat, hq_rat⟩

/-- Every direct parent-child pair in the unit-interval tree is level-adjacent at some level `k`.
-/
theorem exists_areLevelAdjacent_of_areConsecutiveChildPair {p q : {x : ℚ // 0 < x ∧ x < 1}}
    (h : AreConsecutiveChildPair p q) :
    ∃ k : ℕ, AreLevelAdjacent k p.1 q.1 ∨ AreLevelAdjacent k q.1 p.1 := by
  rcases areConsecutiveChildPair_iff.mp h with h1 | h2
  · rcases areLevelAdjacent_of_isChild_unitTree h1 with ⟨_, hadj⟩ | ⟨_, hadj⟩
    · exact ⟨_, Or.inr hadj⟩
    · exact ⟨_, Or.inl hadj⟩
  · rcases areLevelAdjacent_of_isChild_unitTree h2 with ⟨_, hadj⟩ | ⟨_, hadj⟩
    · exact ⟨_, Or.inl hadj⟩
    · exact ⟨_, Or.inr hadj⟩

/-- Every ordered consecutive child pair `p < q` in the unit-interval Stern–Brocot tree satisfies
`Rat.AreFareyNeighbors p.1 q.1`. -/
theorem areFareyNeighbors_of_areConsecutiveChildPair {p q : {x : ℚ // 0 < x ∧ x < 1}}
    (h : AreConsecutiveChildPair p q) (hpq : p < q) : Rat.AreFareyNeighbors p.1 q.1 := by
  rcases exists_areLevelAdjacent_of_areConsecutiveChildPair h with ⟨k, h1 | h2⟩
  · exact areFareyNeighbors_of_areLevelAdjacent h1
  · exact False.elim (lt_asymm hpq ((areLevelAdjacent_iff.mp h2).1))

/-- Every ordered consecutive child pair `p < q` in the full positive-rational Stern–Brocot tree
satisfies `Rat.AreFareyNeighbors p.1 q.1`. -/
theorem areFareyNeighbors_of_areConsecutiveFullChildPair {p q : {x : ℚ // 0 < x}}
    (h : AreConsecutiveFullChildPair p q) (hpq : p < q) : Rat.AreFareyNeighbors p.1 q.1 := by
  rw [areConsecutiveFullChildPair_iff, isChild_fullTree_iff, isChild_fullTree_iff] at h
  have hL : ∀ x : {x : ℚ // 0 < x}, Rat.AreFareyNeighbors (fullLeftChild x).1 x.1 := by
    intro x
    set w := Rat.sternBrocotEquiv.symm x
    have hbr := Int.areFareyNeighbors_sternBrocotInterval w
    have hx_val : Rat.sternBrocotVal w = x := Rat.sternBrocotEquiv_symm_apply_eq x
    rw [Rat.areFareyNeighbors_iff_int, fullLeftChild_def, Rat.sternBrocotLeftChild_def,
      Rat.reducedPair_sternBrocotVal, ← hx_val, Rat.reducedPair_sternBrocotVal,
      Rat.sternBrocotEquiv_symm_sternBrocotVal, Int.sternBrocotPair_def,
      Int.sternBrocotInterval_false_cons, Int.fareyLeftSubinterval_fst,
      Int.fareyLeftSubinterval_snd, ← Int.sternBrocotPair_def w]
    exact hbr.left_fareyMediant.fareyMediant_right
  have hR : ∀ x : {x : ℚ // 0 < x}, Rat.AreFareyNeighbors x.1 (fullRightChild x).1 := by
    intro x
    set w := Rat.sternBrocotEquiv.symm x
    have hbr := Int.areFareyNeighbors_sternBrocotInterval w
    have hx_val : Rat.sternBrocotVal w = x := Rat.sternBrocotEquiv_symm_apply_eq x
    rw [Rat.areFareyNeighbors_iff_int, fullRightChild_def, Rat.sternBrocotRightChild_def,
      ← hx_val, Rat.reducedPair_sternBrocotVal, Rat.reducedPair_sternBrocotVal,
      Rat.sternBrocotEquiv_symm_sternBrocotVal, Int.sternBrocotPair_def w,
      Int.sternBrocotPair_def (true :: w), Int.sternBrocotInterval_true_cons,
      Int.fareyRightSubinterval_fst, Int.fareyRightSubinterval_snd, ← Int.sternBrocotPair_def w]
    exact hbr.fareyMediant_right.left_fareyMediant
  rcases h with (rfl | rfl) | (rfl | rfl)
  · exact False.elim (lt_asymm hpq (fullLeftChild_lt p))
  · exact hR p
  · exact hL q
  · exact False.elim (lt_asymm hpq (lt_fullRightChild q))

private lemma unitSternBrocotLevel_two :
    Rat.unitSternBrocotLevel 2 = [(0, 1), (1, 3), (1, 2), (2, 3), (1, 1)] := by
  rw [Rat.unitSternBrocotLevel_succ, unitSternBrocotLevel_one, sternMediantStep_cons_cons,
    sternMediantStep_cons_cons, sternMediantStep_singleton]
  norm_num

private lemma unitSternBrocotLevel_three :
    Rat.unitSternBrocotLevel 3 =
      [(0, 1), (1, 4), (1, 3), (2, 5), (1, 2), (3, 5), (2, 3), (3, 4), (1, 1)] := by
  rw [Rat.unitSternBrocotLevel_succ, unitSternBrocotLevel_two, sternMediantStep_cons_cons,
    sternMediantStep_cons_cons, sternMediantStep_cons_cons, sternMediantStep_cons_cons,
    sternMediantStep_singleton]
  norm_num

private lemma unitSternBrocotVal_true_false_eq :
    Rat.unitSternBrocotVal [true, false] = ⟨2 / 5, by norm_num⟩ := by
  ext
  rw [Rat.coe_unitSternBrocotVal, Int.unitSternBrocotPair_def,
    Int.unitSternBrocotInterval_true_cons, Int.unitSternBrocotInterval_false_cons,
    Int.unitSternBrocotInterval_nil, Int.fareyRightSubinterval_fst, Int.fareyRightSubinterval_snd,
    Int.fareyLeftSubinterval_fst, Int.fareyLeftSubinterval_snd, Int.unitFareyInterval_fst,
    Int.unitFareyInterval_snd, Int.fareyMediant_mk, Int.fareyMediant_mk, Int.fareyMediant_mk,
    Int.pairToRat_mk]
  norm_num

/-- Separating witness at $S_3$: `2 / 5` and `1 / 2` are level-adjacent in `S_3` (hence
`Rat.AreFareyNeighbors (2 / 5) (1 / 2)`), yet they do not form a direct parent-child pair in
`Rat.unitSternBrocotGraph`. -/
theorem errata_areLevelAdjacent_not_areConsecutiveChildPair :
    AreLevelAdjacent 3 (2 / 5) (1 / 2) ∧ Rat.AreFareyNeighbors (2 / 5) (1 / 2) ∧
      ¬ AreConsecutiveChildPair ⟨2 / 5, by norm_num⟩ ⟨1 / 2, by norm_num⟩ := by
  have hadj : AreLevelAdjacent 3 (2 / 5) (1 / 2) := by
    rw [areLevelAdjacent_iff_exists_idx]
    refine ⟨3, by rw [unitSternBrocotLevel_three]; decide, ?_, ?_⟩
    · simp only [unitSternBrocotLevel_three, List.getElem_cons_succ, List.getElem_cons_zero,
        Int.pairToRat_mk]
      norm_num
    · simp only [unitSternBrocotLevel_three, List.getElem_cons_succ, List.getElem_cons_zero,
        Int.pairToRat_mk]
      norm_num
  refine ⟨hadj, areFareyNeighbors_of_areLevelAdjacent hadj, ?_⟩
  rw [areConsecutiveChildPair_iff_adj, Rat.unitSternBrocotGraph_adj_iff,
    show Rat.unitSternBrocotEquiv.symm ⟨2 / 5, by norm_num⟩ = [true, false] by
      rw [← unitSternBrocotVal_true_false_eq, Rat.unitSternBrocotEquiv_symm_unitSternBrocotVal],
    show Rat.unitSternBrocotEquiv.symm ⟨1 / 2, by norm_num⟩ = [] by
      rw [← Rat.unitSternBrocotVal_nil, Rat.unitSternBrocotEquiv_symm_unitSternBrocotVal]]
  rintro (⟨b, hb⟩ | ⟨b, hb⟩) <;> simp at hb

/-- Separating witness at $S_3$: `1 / 2` and `1 / 3` form a direct parent-child pair in
`Rat.unitSternBrocotGraph`, yet `1 / 3` and `1 / 2` are not level-adjacent at `S_3` because
`2 / 5 ∈ sbLevelSet 3` lies strictly between them. -/
theorem errata_areConsecutiveChildPair_not_areLevelAdjacent :
    AreConsecutiveChildPair ⟨1 / 2, by norm_num⟩ ⟨1 / 3, by norm_num⟩ ∧
      ¬ AreLevelAdjacent 3 (1 / 3) (1 / 2) := by
  refine ⟨(areConsecutiveChildPair_iff_adj _ _).mpr unitTree_adj_one_half_one_third, ?_⟩
  intro h
  have hno := (areLevelAdjacent_iff.mp h).2.2.2
  have hmem : (2 / 5 : ℚ) ∈ sbLevelSet 3 := by
    rw [sbLevelSet_def, Rat.unitSternBrocotSet_def, List.mem_toFinset, List.mem_map]
    refine ⟨(2, 5), ?_, by rw [Int.pairToRat_mk]; norm_num⟩
    rw [unitSternBrocotLevel_three]
    simp
  exact hno (2 / 5) hmem (by norm_num)

/-! ### Theorem 4.4: Mediant Equations, Descent Bound, Reducedness, and Uniqueness -/

/-- The unimodular mediant equations `(1) ↔ (2)` and `(1) ↔ (3)` together with strict mediant
bracketing for positive denominators. -/
theorem theorem_2_mediant_equations (m₁ n₁ m₂ n₂ : ℤ) :
    (n₁ * (m₁ + m₂) - (n₁ + n₂) * m₁ = m₂ * n₁ - m₁ * n₂) ∧
      (m₂ * (n₁ + n₂) - (m₁ + m₂) * n₂ = m₂ * n₁ - m₁ * n₂) ∧
      ((n₁ * (m₁ + m₂) - (n₁ + n₂) * m₁ = 1 ↔ m₂ * n₁ - m₁ * n₂ = 1) ∧
        (m₂ * (n₁ + n₂) - (m₁ + m₂) * n₂ = 1 ↔ m₂ * n₁ - m₁ * n₂ = 1)) ∧
      (0 < n₁ → 0 < n₂ → (m₁ : ℚ) / n₁ < (m₂ : ℚ) / n₂ →
        (m₁ : ℚ) / n₁ < ((m₁ + m₂ : ℚ) / (n₁ + n₂)) ∧
          ((m₁ + m₂ : ℚ) / (n₁ + n₂)) < (m₂ : ℚ) / n₂) := by
  refine ⟨by ring, by ring, ⟨by constructor <;> intro h <;> linear_combination h,
    by constructor <;> intro h <;> linear_combination h⟩, ?_⟩
  intro hn₁ hn₂ hlt
  exact mediant_property_pairs hn₁ hn₂ hlt

/-- Exact integer descent identity and step bound: if `m₂ * n₁ - m₁ * n₂ = 1` with `0 ≤ m₁`,
`0 < n₁`, `0 < m₂`, `0 ≤ n₂` and `(a, b)` satisfies `m₁ * b < a * n₁` and `a * n₂ < m₂ * b`,
then `0 < a`, `0 < b`, `1 ≤ n₁ * a - m₁ * b`, `1 ≤ m₂ * b - n₂ * a`, and
`(m₂ + n₂) * (n₁ * a - m₁ * b) + (m₁ + n₁) * (m₂ * b - n₂ * a) = a + b`, giving
`m₁ + n₁ + m₂ + n₂ ≤ a + b`. -/
theorem theorem_2_descent_bound {m₁ n₁ m₂ n₂ a b : ℤ}
    (hdet : m₂ * n₁ - m₁ * n₂ = 1) (hm₁ : 0 ≤ m₁) (hn₁ : 0 < n₁)
    (hm₂ : 0 < m₂) (hn₂ : 0 ≤ n₂)
    (hleft : m₁ * b < a * n₁) (hright : a * n₂ < m₂ * b) :
    0 < a ∧ 0 < b ∧ 1 ≤ n₁ * a - m₁ * b ∧ 1 ≤ m₂ * b - n₂ * a ∧
      (m₂ + n₂) * (n₁ * a - m₁ * b) + (m₁ + n₁) * (m₂ * b - n₂ * a) = a + b ∧
      m₁ + n₁ + m₂ + n₂ ≤ a + b := by
  have hleft' : m₁ * b < n₁ * a := by linarith
  have hright' : n₂ * a < m₂ * b := by linarith
  have hu : 1 ≤ n₁ * a - m₁ * b := by omega
  have hv : 1 ≤ m₂ * b - n₂ * a := by omega
  have ha_eq : m₂ * (n₁ * a - m₁ * b) + m₁ * (m₂ * b - n₂ * a) = a := by
    linear_combination a * hdet
  have hb_eq : n₁ * (m₂ * b - n₂ * a) + n₂ * (n₁ * a - m₁ * b) = b := by
    linear_combination b * hdet
  have ha : 0 < a := by nlinarith
  have hb : 0 < b := by nlinarith
  have hid : (m₂ + n₂) * (n₁ * a - m₁ * b) + (m₁ + n₁) * (m₂ * b - n₂ * a) = a + b := by
    linear_combination (a + b) * hdet
  have hsum : m₁ + n₁ + m₂ + n₂ ≤ a + b := by nlinarith
  exact ⟨ha, hb, hu, hv, hid, hsum⟩

/-- Every pair `(m, n) ∈ Rat.unitSternBrocotLevel k` is in reduced form. -/
theorem unitLevel_reducedForm {k : ℕ} {m n : ℤ} (hmem : (m, n) ∈ Rat.unitSternBrocotLevel k) :
    IsReducedForm m n :=
  isReducedForm_of_isUnitReducedPair (Rat.isUnitReducedPair_unitSternBrocotLevel hmem)

/-- Distinct entries of `Rat.unitSternBrocotLevel k` evaluate to distinct rational numbers under
`Int.pairToRat`. -/
theorem unitLevel_nodup_rat (k : ℕ) :
    (Rat.unitSternBrocotLevel k).Pairwise (fun u v ↦ Int.pairToRat u ≠ Int.pairToRat v) := by
  have hf := strictMono_unitLevel_pairToRat k
  have hlen : (Rat.unitSternBrocotLevel k).length = 2 ^ k + 1 := Rat.length_unitSternBrocotLevel k
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hij_fin : (⟨i, by omega⟩ : Fin (2 ^ k + 1)) < ⟨j, by omega⟩ := by
    simp only [Fin.lt_def]
    exact hij
  exact (hf hij_fin).ne

/-- Mapping `Int.pairToRat` over `Rat.unitSternBrocotLevel k` produces a duplicate-free list. -/
theorem nodup_map_pairToRat_unitLevel (k : ℕ) :
    ((Rat.unitSternBrocotLevel k).map Int.pairToRat).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact unitLevel_nodup_rat k

/-- Every `r ∈ Set.Icc (0 : ℚ) 1` appears in `sbLevelSet (r.den - 1)` in reduced form
`r.reducedPair ∈ Rat.unitSternBrocotLevel (r.den - 1)`, appears uniquely in every level
`Rat.unitSternBrocotLevel k` it belongs to, and for `0 < r < 1` appears at a unique binary word
`w : List Bool` (satisfying `w.length + 2 ≤ r.den`) and in a unique new-level set `sbNewSet n`. -/
theorem theorem_2_unitSternBrocot {r : ℚ} (hr : r ∈ Set.Icc (0 : ℚ) 1) :
    r ∈ sbLevelSet (r.den - 1) ∧
      r.reducedPair ∈ Rat.unitSternBrocotLevel (r.den - 1) ∧
      IsReducedForm r.num (r.den : ℤ) ∧
      (∀ k : ℕ, r ∈ sbLevelSet k →
        ∃! i : Fin (Rat.unitSternBrocotLevel k).length,
          Int.pairToRat (Rat.unitSternBrocotLevel k)[i.1] = r) ∧
      (∀ k : ℕ, ∀ u ∈ Rat.unitSternBrocotLevel k, Int.pairToRat u = r → u = r.reducedPair) ∧
      (0 < r ∧ r < 1 →
        (∃! w : List Bool, (Rat.unitSternBrocotVal w : ℚ) = r) ∧
        (∀ w : List Bool, (Rat.unitSternBrocotVal w : ℚ) = r →
          Int.unitSternBrocotPair w = r.reducedPair ∧ w.length + 2 ≤ r.den) ∧
        (∃! n : ℕ, r ∈ sbNewSet n)) := by
  have hmem_level : r ∈ sbLevelSet (r.den - 1) := by
    rw [sbLevelSet_def]
    refine Rat.fareyFinset_subset_unitSternBrocotSet r.den_pos ?_
    exact Rat.mem_fareyFinset.mpr ⟨hr, le_rfl⟩
  have huniq_pair :
      ∀ k : ℕ, ∀ u ∈ Rat.unitSternBrocotLevel k, Int.pairToRat u = r → u = r.reducedPair := by
    intro k u hu_mem hu_eq
    have hu_red := Rat.isUnitReducedPair_unitSternBrocotLevel hu_mem
    rw [← hu_eq, hu_red.reducedPair_pairToRat]
  have hred_mem : r.reducedPair ∈ Rat.unitSternBrocotLevel (r.den - 1) := by
    have hmem_set := hmem_level
    rw [sbLevelSet_def, Rat.unitSternBrocotSet_def, List.mem_toFinset, List.mem_map] at hmem_set
    rcases hmem_set with ⟨u, hu_mem, hu_eq⟩
    rwa [← huniq_pair (r.den - 1) u hu_mem hu_eq]
  have huniq_idx : ∀ k : ℕ, r ∈ sbLevelSet k →
      ∃! i : Fin (Rat.unitSternBrocotLevel k).length,
        Int.pairToRat (Rat.unitSternBrocotLevel k)[i.1] = r := by
    intro k hk
    rw [sbLevelSet_def, Rat.unitSternBrocotSet_def, List.mem_toFinset, List.mem_map] at hk
    rcases hk with ⟨u, hu_mem, hu_eq⟩
    rcases List.mem_iff_getElem.mp hu_mem with ⟨i, hi, rfl⟩
    refine ⟨⟨i, hi⟩, hu_eq, fun j hj ↦ ?_⟩
    have hpw := List.pairwise_iff_getElem.mp (unitLevel_nodup_rat k)
    ext
    rcases lt_trichotomy j.1 i with hji | hji | hij
    · exact False.elim ((hpw j.1 i j.2 hi hji) (hj.trans hu_eq.symm))
    · exact hji
    · exact False.elim ((hpw i j.1 hi j.2 hij) (hu_eq.trans hj.symm))
  refine ⟨hmem_level, hred_mem, isReducedForm_reducedPair r, huniq_idx, huniq_pair, ?_⟩
  rintro ⟨hr0, hr1⟩
  let r' : {x : ℚ // 0 < x ∧ x < 1} := ⟨r, hr0, hr1⟩
  let w₀ := Rat.unitSternBrocotEquiv.symm r'
  have hw₀_val : (Rat.unitSternBrocotVal w₀ : ℚ) = r :=
    congrArg Subtype.val (Rat.unitSternBrocotEquiv_symm_apply_eq r')
  have hval_uniq : ∀ w : List Bool, (Rat.unitSternBrocotVal w : ℚ) = r → w = w₀ := by
    intro w hw
    apply Rat.unitSternBrocotVal_injective
    ext
    exact hw.trans hw₀_val.symm
  refine ⟨⟨w₀, hw₀_val, hval_uniq⟩, fun w hw ↦ ?_,
    ⟨w₀.length, mem_sbNewSet_iff.mpr ⟨w₀, rfl, hw₀_val⟩, fun n hn ↦ ?_⟩⟩
  · have hw_eq : w = w₀ := hval_uniq w hw
    refine ⟨?_, ?_⟩
    · rw [← hw, ← Rat.reducedPair_unitSternBrocotVal w]
    · rw [hw_eq]
      exact Rat.length_unitSternBrocotEquiv_symm_add_two_le r'
  · rcases mem_sbNewSet_iff.mp hn with ⟨w, rfl, hw⟩
    exact congrArg List.length (hval_uniq w hw)

/-- Repaired $(0, \infty)$ Theorem 4.4 on coprime positive integer pairs `(a, b)`: every pair with
`0 < a`, `0 < b`, and `IsReducedForm a b` appears at a unique binary word `w : List Bool` with
`Int.sternBrocotPair w = (a, b)`, depth bound `w.length + 2 ≤ a.natAbs + b.natAbs`, and
`(Rat.sternBrocotVal w : ℚ) = (a : ℚ) / b`. -/
theorem theorem_2_fullSternBrocot {a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hred : IsReducedForm a b) :
    (∃! w : List Bool, Int.sternBrocotPair w = (a, b)) ∧
      ∀ w : List Bool, Int.sternBrocotPair w = (a, b) →
        w.length + 2 ≤ a.natAbs + b.natAbs ∧ (Rat.sternBrocotVal w : ℚ) = (a : ℚ) / b := by
  let q : {x : ℚ // 0 < x} := ⟨(a : ℚ) / b, div_pos (Int.cast_pos.mpr ha) (Int.cast_pos.mpr hb)⟩
  have hgcd : Int.gcd a b = 1 := (isReducedForm_iff.mp hred).2
  have hq_red : q.1.reducedPair = (a, b) := by
    simpa only [Int.pairToRat_mk] using Rat.reducedPair_pairToRat (u := (a, b)) hb hgcd
  have hq_num : q.1.num = a := by
    simpa only [Rat.reducedPair_fst] using congrArg Prod.fst hq_red
  have hq_den : (q.1.den : ℤ) = b := by
    simpa only [Rat.reducedPair_snd] using congrArg Prod.snd hq_red
  have hq_den_nat : q.1.den = b.natAbs := by omega
  obtain ⟨w₀, hw₀, hw₀_len⟩ := Rat.exists_sternBrocotVal_eq q
  have hw₀_pair : Int.sternBrocotPair w₀ = (a, b) := by
    rw [← Rat.reducedPair_sternBrocotVal w₀, hw₀, hq_red]
  have huniq : ∀ w : List Bool, Int.sternBrocotPair w = (a, b) → w = w₀ := by
    intro w hw
    apply Rat.sternBrocotVal_injective
    rw [hw₀]
    ext
    rw [Rat.coe_sternBrocotVal, hw, Int.pairToRat_mk]
  refine ⟨⟨w₀, hw₀_pair, huniq⟩, fun w hw ↦ ?_⟩
  rw [hq_num, hq_den_nat] at hw₀_len
  rw [huniq w hw]
  exact ⟨hw₀_len, congrArg Subtype.val hw₀⟩

/-- Repaired $(0, \infty)$ Theorem 4.4 on positive rationals `q : ℚ` (`0 < q`): `q` appears at a
unique binary word `w : List Bool`, with `Int.sternBrocotPair w = q.reducedPair` and
`w.length + 2 ≤ q.num.natAbs + q.den`. -/
theorem theorem_2_fullSternBrocot_rat {q : ℚ} (hq : 0 < q) :
    (∃! w : List Bool, (Rat.sternBrocotVal w : ℚ) = q) ∧
      ∀ w : List Bool, (Rat.sternBrocotVal w : ℚ) = q →
        Int.sternBrocotPair w = q.reducedPair ∧ w.length + 2 ≤ q.num.natAbs + q.den := by
  let q' : {x : ℚ // 0 < x} := ⟨q, hq⟩
  obtain ⟨w₀, hw₀, hw₀_len⟩ := Rat.exists_sternBrocotVal_eq q'
  have hw₀_coe : (Rat.sternBrocotVal w₀ : ℚ) = q := congrArg Subtype.val hw₀
  have huniq : ∀ w : List Bool, (Rat.sternBrocotVal w : ℚ) = q → w = w₀ := by
    intro w hw
    apply Rat.sternBrocotVal_injective
    ext
    exact hw.trans hw₀_coe.symm
  refine ⟨⟨w₀, hw₀_coe, huniq⟩, fun w hw ↦ ?_⟩
  refine ⟨?_, ?_⟩
  · rw [← hw, ← Rat.reducedPair_sternBrocotVal w]
  · rwa [huniq w hw]

/-- Domain witness for the $[0, 1]$ tree: `(2 : ℚ) / 1` (in reduced form `(2, 1)` with `2 > 0`,
`1 > 0`) never appears in any level set `sbLevelSet n`. -/
theorem errata_two_notMem_sbLevelSet : ∀ n : ℕ, ((2 : ℚ) / 1) ∉ sbLevelSet n := by
  intro n hmem
  have hin : ((2 : ℚ) / 1) ∈ (⋃ k : ℕ, (sbLevelSet k : Set ℚ)) :=
    Set.mem_iUnion.mpr ⟨n, Finset.mem_coe.mpr hmem⟩
  rw [iUnion_sbLevelSet, Set.mem_Icc] at hin
  norm_num at hin

/-! ### Theorem 4.5: Stern–Brocot Proof of Euclid's GCD Theorem -/

/-- Bézout identity for positive coprime integers `0 < a, 0 < b` with `Int.gcd a b = 1`, proved
strictly via `[0, 1]` level-set membership `sbLevelSet` and `theorem_1_unitSternBrocot`. -/
theorem theorem_3_pos_via_unitSternBrocot {a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hgcd : Int.gcd a b = 1) : ∃ x y : ℤ, a * x + b * y = 1 := by
  have haQ : (0 : ℚ) < (a : ℚ) := Int.cast_pos.mpr ha
  have hbQ : (0 : ℚ) < (b : ℚ) := Int.cast_pos.mpr hb
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hmem_Icc : (a : ℚ) / b ∈ Set.Icc (0 : ℚ) 1 :=
      ⟨div_nonneg haQ.le hbQ.le, (div_le_one hbQ).mpr (Int.cast_le.mpr hab.le)⟩
    rw [← iUnion_sbLevelSet, Set.mem_iUnion] at hmem_Icc
    rcases hmem_Icc with ⟨k, hk⟩
    exact theorem_1_unitSternBrocot ⟨k, Finset.mem_coe.mp hk⟩
      (isReducedForm_iff.mpr ⟨hb.ne', hgcd⟩)
  · have hmem_Icc : (a : ℚ) / a ∈ Set.Icc (0 : ℚ) 1 :=
      ⟨div_nonneg haQ.le haQ.le, (div_le_one haQ).mpr le_rfl⟩
    rw [← iUnion_sbLevelSet, Set.mem_iUnion] at hmem_Icc
    rcases hmem_Icc with ⟨k, hk⟩
    exact theorem_1_unitSternBrocot ⟨k, Finset.mem_coe.mp hk⟩
      (isReducedForm_iff.mpr ⟨ha.ne', hgcd⟩)
  · have hmem_Icc : (b : ℚ) / a ∈ Set.Icc (0 : ℚ) 1 :=
      ⟨div_nonneg hbQ.le haQ.le, (div_le_one haQ).mpr (Int.cast_le.mpr hba.le)⟩
    rw [← iUnion_sbLevelSet, Set.mem_iUnion] at hmem_Icc
    rcases hmem_Icc with ⟨k, hk⟩
    have hgcd_ba : Int.gcd b a = 1 := by rwa [Int.gcd_comm]
    rcases theorem_1_unitSternBrocot ⟨k, Finset.mem_coe.mp hk⟩
        (isReducedForm_iff.mpr ⟨ha.ne', hgcd_ba⟩) with ⟨x, y, hxy⟩
    exact ⟨y, x, by linear_combination hxy⟩

/-- Euclid's GCD theorem for all coprime integers `m, n : ℤ`, proved from the full Stern–Brocot
tree via `theorem_2_fullSternBrocot` and `theorem_1_fullSternBrocot_pair` (without using
`Int.gcd_eq_gcd_ab` or `euclidGcd`). -/
theorem theorem_3_euclid_gcd (m n : ℤ) (hgcd : Int.gcd m n = 1) :
    ∃ x y : ℤ, m * x + n * y = 1 := by
  by_cases hm0 : m = 0
  · subst hm0
    have hn_abs : n.natAbs = 1 := by simpa using hgcd
    rcases Int.natAbs_eq n with hn1 | hn1
    · exact ⟨0, 1, by rw [hn1, hn_abs]; norm_num⟩
    · exact ⟨0, -1, by rw [hn1, hn_abs]; norm_num⟩
  · by_cases hn0 : n = 0
    · subst hn0
      have hm_abs : m.natAbs = 1 := by simpa using hgcd
      rcases Int.natAbs_eq m with hm1 | hm1
      · exact ⟨1, 0, by rw [hm1, hm_abs]; norm_num⟩
      · exact ⟨-1, 0, by rw [hm1, hm_abs]; norm_num⟩
    · have ha : 0 < (m.natAbs : ℤ) := Int.natCast_pos.mpr (Int.natAbs_pos.mpr hm0)
      have hb : 0 < (n.natAbs : ℤ) := Int.natCast_pos.mpr (Int.natAbs_pos.mpr hn0)
      have hgcd_abs : Int.gcd (m.natAbs : ℤ) (n.natAbs : ℤ) = 1 := by
        rw [Int.gcd_def, Int.natAbs_natCast, Int.natAbs_natCast, ← Int.gcd_def]
        exact hgcd
      have hred_abs : IsReducedForm (m.natAbs : ℤ) (n.natAbs : ℤ) :=
        isReducedForm_iff.mpr ⟨hb.ne', hgcd_abs⟩
      obtain ⟨⟨w, hw, -⟩, -⟩ := theorem_2_fullSternBrocot ha hb hred_abs
      obtain ⟨-, u, v, huv⟩ := theorem_1_fullSternBrocot_pair w
      rw [hw] at huv
      dsimp only at huv
      refine ⟨if 0 ≤ m then u else -u, if 0 ≤ n then v else -v, ?_⟩
      rcases le_or_gt 0 m with hm_ge | hm_lt <;> rcases le_or_gt 0 n with hn_ge | hn_lt
      · have hm_eq : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm_ge
        have hn_eq : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg hn_ge
        rw [hm_eq, hn_eq] at huv
        simp only [hm_ge, hn_ge, ↓reduceIte]
        exact huv
      · have hm_eq : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm_ge
        have hn_eq : (n.natAbs : ℤ) = -n := by omega
        rw [hm_eq, hn_eq] at huv
        simp only [hm_ge, not_le_of_gt hn_lt, ↓reduceIte]
        linear_combination huv
      · have hm_eq : (m.natAbs : ℤ) = -m := by omega
        have hn_eq : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg hn_ge
        rw [hm_eq, hn_eq] at huv
        simp only [not_le_of_gt hm_lt, hn_ge, ↓reduceIte]
        linear_combination huv
      · have hm_eq : (m.natAbs : ℤ) = -m := by omega
        have hn_eq : (n.natAbs : ℤ) = -n := by omega
        rw [hm_eq, hn_eq] at huv
        simp only [not_le_of_gt hm_lt, not_le_of_gt hn_lt, ↓reduceIte]
        linear_combination huv

/-- The Stern–Brocot proof establishes Theorem 1.6 (GCD theorem) for all coprime integers
`m, n : ℤ`: if `Int.gcd m n = 1`, then there exist `x, y : ℤ` such that `x * m + y * n = 1`. -/
theorem gcdTheorem_of_sternBrocot (m n : ℤ) (hgcd : Int.gcd m n = 1) :
    ∃ x y : ℤ, x * m + y * n = 1 := by
  obtain ⟨x, y, hxy⟩ := theorem_3_euclid_gcd m n hgcd
  exact ⟨x, y, by linear_combination hxy⟩

/-- Negative-rational witness: `(-3 : ℚ) / 5` lies outside both the positive Stern–Brocot tree
and all unit-interval level sets `sbLevelSet n`, showing why negative coprime pairs require sign
reduction before applying the positive tree theorems. -/
theorem errata_neg_three_fifths_notMem_trees :
    ((-3 : ℚ) / 5) ∉ Set.range (fun w ↦ (Rat.sternBrocotVal w : ℚ)) ∧
      ∀ n : ℕ, ((-3 : ℚ) / 5) ∉ sbLevelSet n := by
  constructor
  · rintro ⟨w, hw⟩
    dsimp only at hw
    have hpos : (0 : ℚ) < (Rat.sternBrocotVal w : ℚ) := (Rat.sternBrocotVal w).2
    rw [hw] at hpos
    norm_num at hpos
  · intro n hn
    have hin : ((-3 : ℚ) / 5) ∈ (⋃ k : ℕ, (sbLevelSet k : Set ℚ)) :=
      Set.mem_iUnion.mpr ⟨n, Finset.mem_coe.mpr hn⟩
    rw [iUnion_sbLevelSet, Set.mem_Icc] at hin
    norm_num at hin

end Papers.arxiv_2011_06318
