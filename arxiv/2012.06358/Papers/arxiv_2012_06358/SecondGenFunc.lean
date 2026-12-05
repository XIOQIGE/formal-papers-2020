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

public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.Localization.FractionRing
public import Papers.arxiv_2012_06358.CayleyBijection
public import Papers.arxiv_2012_06358.FirstGenFunc
public import Papers.arxiv_2012_06358.Symmetry

/-!
# Exponential Generating Function of the Second Cayley-Tree Generating Function

This module formalizes, under standard Lean axioms, the max-label tree-cutting recurrence,
antisymmetrized binomial-tree convolution, and exponential generating series of `G_n(x, y, z)` for
minimal factorizations of the `n`-cycle (`arXiv:2012.06358`, Section 4.2):

1. **Tree-cutting recurrence (`evalGenG_succ_eq`)**: cutting the edge incident to `n + 1` in
   `CayleyTree (n + 1)` rooted at `1` expresses `G_{n+1}(x, y, z)` via `F_n(y)`, `G_a(x, y, z)`
   weighted by `cayleyTreeCount (n + 1 - a) = (n + 1 - a)^{n - 1 - a}`, and
   `F_a(x, 1, z) F_{n + 1 - a}(y)`.
2. **Antisymmetrized convolution (`mul_convolution_evalGenG_eq`, `convolution_evalGenG_eq`)**:
   combining `evalGenG_succ_eq` with `evalGenG_swap` and Abel's third binomial variant evaluates
   `(y - x) \sum_{k=1}^m \binom{m}{k} (m - k + 1)^{m - k - 1} G_{k+1}(x, y, z)`.
3. **Repaired exponential generating series (`genGEgf`)**: recognizing `(j + 1)^{j - 1} / j!` as
   the coefficient of `e^{-W(-X)}` (`expNegMulLambertWNeg 1`) yields the repaired series identities
   in `ℚ`-algebra form (`mul_expNegMulLambertWNeg_one_mul_genGEgf`), characteristic-zero field form
   (`expNegMulLambertWNeg_one_mul_genGEgf`), unconditional rational-function form over
   `TrivarRatFunc` (`expNegMulLambertWNeg_one_mul_genGEgf_ratFunc`), `e^{-W(-X)}`-free series and
   closed-form coefficient formulas (`sub_mul_genGEgf`, `mul_sub_mul_evalGenG_eq`,
   `sub_mul_evalGenG_eq`), and the `z = 1` bivariate polynomial specialization
   (`sub_mul_expNegMulLambertWNeg_one_mul_genGEgf_z_one`).
4. **Counterexamples (`unrepaired_prop14_false_at_two_three_one`,
   `unrepaired_prop14_ratFunc_false`)**: explicit refutations of the un-repaired `e^X` prefactor at
   `(x, y, z) = (2, 3, 1)` (`68 ≠ 74` at `[X^3]`) and in `TrivarRatFunc⟦X⟧`.

## Main declarations

- `Papers.arxiv_2012_06358.cayleyTreeCount`, `Papers.arxiv_2012_06358.evalGenG_succ_eq`
- `Papers.arxiv_2012_06358.sum_choose_evalGenF_y_one_mul_evalGenFUnivar`,
  `Papers.arxiv_2012_06358.mul_convolution_evalGenG_eq`,
  `Papers.arxiv_2012_06358.convolution_evalGenG_eq`
- `Papers.arxiv_2012_06358.genGEgf`,
  `Papers.arxiv_2012_06358.mul_expNegMulLambertWNeg_one_mul_genGEgf`,
  `Papers.arxiv_2012_06358.expNegMulLambertWNeg_one_mul_genGEgf`,
  `Papers.arxiv_2012_06358.TrivarRatFunc`,
  `Papers.arxiv_2012_06358.expNegMulLambertWNeg_one_mul_genGEgf_ratFunc`,
  `Papers.arxiv_2012_06358.sub_mul_genGEgf`, `Papers.arxiv_2012_06358.sub_mul_evalGenG_eq`,
  `Papers.arxiv_2012_06358.sub_mul_expNegMulLambertWNeg_one_mul_genGEgf_z_one`
- `Papers.arxiv_2012_06358.unrepaired_prop14_false_at_two_three_one`,
  `Papers.arxiv_2012_06358.unrepaired_prop14_ratFunc_false`

## Source correspondence

Source file: `main.tex` (`arXiv:2012.06358`)

- Section 4.2 (`comp EGF of gn`, Proposition `computation of gn`, `exp gen function of gn`):
  `evalGenG_succ_eq`, `sum_choose_evalGenF_y_one_mul_evalGenFUnivar`, `convolution_evalGenG_eq`,
  `genGEgf`, `expNegMulLambertWNeg_one_mul_genGEgf`, `expNegMulLambertWNeg_one_mul_genGEgf_ratFunc`,
  `sub_mul_genGEgf`, `sub_mul_evalGenG_eq`.
- Section 4.3 (`proof main thm`, `z = 1` specialization):
  `sub_mul_expNegMulLambertWNeg_one_mul_genGEgf_z_one`.

## Formalization Notes

In `main.tex` (`arXiv:2012.06358`), Section 4.2, Proof of
Proposition 14 (line 544), summing the first two `t₂`-independent summands `(|A| - 2) x^{\deg_1}
y^{\deg'_2} z^{|L_1|}` and `x^{\deg_1 + 1} y^{\deg'_2} z^{|L_1|}` over `t₂ ∈ \mathfrak{C}_B`
(`|B| = n + 1 - a`) introduces a factor `|\mathfrak{C}_{n + 1 - a}| = (n + 1 - a)^{n - 1 - a}` that
is omitted in the displayed recurrence for `G_{n+1}(x, y, z)`. Retaining this factor replaces `e^t`
on the left-hand side of Proposition 14 (Equation (6)) by `e^{-W(-t)}` (`expNegMulLambertWNeg 1`),
as verified at `(x, y, z) = (2, 3, 1)` (`68 ≠ 74` at `[t^3]`,
`unrepaired_prop14_false_at_two_three_one`) and over `ℚ(x, y, z)⟦X⟧`
(`unrepaired_prop14_ratFunc_false`). In addition, the intermediate Abel-sum displays in lines
560–567 transpose `x` and `y` in their subtracted boundary terms, whereas `u_{n-1}(x, y, z)` in
lines 575–577 uses the untransposed boundary terms (`sum_choose_evalGenF_y_one_mul_evalGenFUnivar`).
-/

@[expose] public section

open scoped PowerSeries

namespace Papers.arxiv_2012_06358

/-! ### 1. Tree-Cutting Recurrence for `G_{n+1}(x, y, z)` -/

/-- Enumeration count `m ^ (m - 2)` of labeled Cayley trees on `m` vertices (`1` for `m = 1, 2`). -/
def cayleyTreeCount (m : ℕ) : ℕ := m ^ (m - 2)

theorem cayleyTreeCount_def (m : ℕ) : cayleyTreeCount m = m ^ (m - 2) := rfl

@[simp, grind =] theorem cayleyTreeCount_one : cayleyTreeCount 1 = 1 := rfl
@[simp, grind =] theorem cayleyTreeCount_two : cayleyTreeCount 2 = 1 := rfl

/-- For `1 ≤ m`, `Fintype.card (CayleyTree m)` equals `cayleyTreeCount m`. -/
theorem card_cayleyTree_eq_cayleyTreeCount {m : ℕ} (hm : 1 ≤ m) :
    Fintype.card (CayleyTree m) = cayleyTreeCount m := card_cayleyTree hm

/-- For any nonempty finite vertex set `B ⊆ ℕ`, `Fintype.card (CayleyTreeOn B)` equals
`cayleyTreeCount B.card`. -/
theorem card_cayleyTreeOn_eq_cayleyTreeCount {B : Finset ℕ} (hB : B.Nonempty) :
    Fintype.card (CayleyTreeOn B) = cayleyTreeCount B.card := card_cayleyTreeOn hB

private lemma sum_cayleyTreeOn_pow_treeDeg {B : Finset ℕ} (v : B) {R : Type*} [CommRing R]
    (y : R) : (∑ t : CayleyTreeOn B, y ^ treeDeg t v.1) = evalGenFUnivar B.card y := by
  classical
  have hB : 1 ≤ B.card := Finset.card_pos.mpr ⟨v.1, v.2⟩
  let φ₀ : B ≃ vertexSet B.card := (finsetOrderIsoVertexSet B).toEquiv
  let e : B ≃ vertexSet B.card := φ₀.trans (Equiv.swap (φ₀ v) ⟨1, one_mem_vertexSet hB⟩)
  have hev : (e v).1 = 1 := by simp [e]
  rw [evalGenFUnivar_def, ← Equiv.sum_comp (mapCayleyTreeOn e)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hd := treeDeg_mapCayleyTreeOn e t v; rw [hev] at hd; rw [hd]

/-- **Max-label tree-cutting recurrence for `G_{n+1}(x, y, z)`**: for every `1 ≤ n` and elements
`x, y, z` in any commutative ring `R`, cutting the edge incident to `n + 1` in trees rooted at `1`
decomposes `G_{n+1}(x, y, z)` into the `|A| = 1` contribution `x y z F_n(y)` plus the sum over
`2 ≤ a ≤ n` of `\binom{n - 1}{a - 1}` times `(n + 1 - a)^{n - 1 - a} (a - 2 + x) G_a(x, y, z) +
y z F_a(x, 1, z) F_{n + 1 - a}(y)`. -/
theorem evalGenG_succ_eq {n : ℕ} (hn : 1 ≤ n) {R : Type*} [CommRing R] (x y z : R) :
    evalGenG (n + 1) x y z =
      x * y * z * evalGenFUnivar n y +
        ∑ a ∈ Finset.Icc 2 n,
          ((n - 1).choose (a - 1) : R) *
            ((cayleyTreeCount (n + 1 - a) : R) * (((a : R) - 2 + x) * evalGenG a x y z) +
              y * z * evalGenF a x 1 z * evalGenFUnivar (n + 1 - a) y) := by
  have hn2 : 2 ≤ n + 1 := by omega
  have h1mem : 1 ∈ vertexSet (n + 1) := one_mem_vertexSet (by omega)
  have hnmem : n + 1 ∈ vertexSet (n + 1) := self_mem_vertexSet (by omega)
  have h1ne : 1 ≠ n + 1 := by omega
  let w : CayleyTree (n + 1) → R := fun t ↦
    x ^ treeDeg t 1 * y ^ degPrimeTwo t * z ^ (greedyPath t 1).card
  have hsum : evalGenG (n + 1) x y z =
      ∑ P : CutPartition (vertexSet (n + 1)) 1 (n + 1),
        ∑ t₁ : CayleyTreeOn P.left, ∑ t₂ : CayleyTreeOn P.right, ∑ u : P.left,
          w (glueCutTree P t₁ t₂ u) := by
    rw [evalGenG_eq_evalTreeGenG hn2 x y z, evalTreeGenG_def,
      ← Equiv.sum_comp (cutTreeEquiv h1mem hnmem h1ne), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
    exact Finset.sum_congr rfl fun u _ ↦ by simp [w, cutTreeEquiv_apply]
  have hP1 : ∀ (P : CutPartition (vertexSet (n + 1)) 1 (n + 1)), P.left.card = 1 →
      (∑ t₁ : CayleyTreeOn P.left, ∑ t₂ : CayleyTreeOn P.right, ∑ u : P.left,
        w (glueCutTree P t₁ t₂ u)) = x * y * z * evalGenFUnivar n y := by
    intro P hcard1
    have hcardR : P.right.card = n := by
      have htot := P.card_left_add_card_right; rw [card_vertexSet, hcard1] at htot; omega
    have hterm : ∀ (t₁ : CayleyTreeOn P.left) (t₂ : CayleyTreeOn P.right) (u : P.left),
        w (glueCutTree P t₁ t₂ u) = x * y * z * y ^ treeDeg t₂ (n + 1) := fun t₁ t₂ u ↦ by
      obtain ⟨hd, hg, hp⟩ := glueCutTree_max_card_one_stats hn2 P hcard1 t₁ t₂ u
      dsimp only [w]; rw [hd, hg, hp, pow_one, pow_one, pow_succ]; ring
    have hu_sum : ∀ (t₁ : CayleyTreeOn P.left) (t₂ : CayleyTreeOn P.right),
        (∑ u : P.left, w (glueCutTree P t₁ t₂ u)) = x * y * z * y ^ treeDeg t₂ (n + 1) :=
      fun _ _ ↦ by
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hcard1, one_smul]
    simp_rw [hu_sum, ← Finset.mul_sum,
      sum_cayleyTreeOn_pow_treeDeg (⟨n + 1, P.target_mem⟩ : P.right) y, hcardR,
      Finset.sum_const, Finset.card_univ, card_cayleyTreeOn P.left_nonempty, hcard1]; simp
  have hP2 : ∀ {a : ℕ} (ha : a ∈ Finset.Icc 2 n)
      (P : CutPartition (vertexSet (n + 1)) 1 (n + 1)) (hcard : P.left.card = a),
      (∑ t₁ : CayleyTreeOn P.left, ∑ t₂ : CayleyTreeOn P.right, ∑ u : P.left,
        w (glueCutTree P t₁ t₂ u)) =
        (cayleyTreeCount (n + 1 - a) : R) * (((a : R) - 2 + x) * evalGenG a x y z) +
          y * z * evalGenF a x 1 z * evalGenFUnivar (n + 1 - a) y := by
    intro a ha P hcard; classical
    obtain ⟨ha2, _⟩ := Finset.mem_Icc.mp ha
    have hcard_ge2 : 2 ≤ P.left.card := by omega
    have hcardR : P.right.card = n + 1 - a := by
      have htot := P.card_left_add_card_right; rw [card_vertexSet, hcard] at htot; omega
    let wG : CayleyTreeOn P.left → R := fun t₁ ↦
      x ^ treeDeg t₁ 1 *
        y ^ treeDeg t₁ ((greedyPathList t₁ ⟨1, P.root_mem⟩).getLast
          (greedyPathList_left_one_ne_nil P hcard_ge2 t₁)).1 *
        z ^ (greedyPath t₁ 1).card
    have hu_sum : ∀ (t₁ : CayleyTreeOn P.left) (t₂ : CayleyTreeOn P.right),
        (∑ u : P.left, w (glueCutTree P t₁ t₂ u)) =
        ((a : R) - 2 + x) * wG t₁ +
          y * z * (x ^ treeDeg t₁ 1 * z ^ (greedyPath t₁ 1).card) * y ^ treeDeg t₂ (n + 1) := by
      intro t₁ t₂
      let v₁ : P.left := ⟨1, P.root_mem⟩
      let vStar : P.left := (greedyPathList t₁ v₁).getLast
        (greedyPathList_left_one_ne_nil P hcard_ge2 t₁)
      have hne_v : v₁ ≠ vStar := ne_of_lt
        (lt_of_mem_greedyPathList
          (List.getLast_mem (greedyPathList_left_one_ne_nil P hcard_ge2 t₁)))
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₁),
        ← Finset.add_sum_erase (Finset.univ.erase v₁) _
          (Finset.mem_erase.mpr ⟨hne_v.symm, Finset.mem_univ vStar⟩)]
      obtain ⟨hd1, hg1, hp1⟩ := glueCutTree_max_attach_one_stats hn2 P hcard_ge2 t₁ t₂
      obtain ⟨hdS, hgS, hpS⟩ := glueCutTree_max_attach_last_stats hn2 P hcard_ge2 t₁ t₂
      have hother : (∑ u ∈ (Finset.univ.erase v₁).erase vStar, w (glueCutTree P t₁ t₂ u)) =
          ((a : R) - 2) * wG t₁ := by
        have hcongr : (∑ u ∈ (Finset.univ.erase v₁).erase vStar, w (glueCutTree P t₁ t₂ u)) =
            ∑ _u ∈ (Finset.univ.erase v₁).erase vStar, wG t₁ :=
          Finset.sum_congr rfl fun u hu ↦ by
            obtain ⟨huS, hu1'⟩ := Finset.mem_erase.mp hu
            obtain ⟨hdu, hgu, hpu⟩ := glueCutTree_max_attach_other_stats hn2 P hcard_ge2 t₁ t₂ u
              (Finset.mem_erase.mp hu1').1 huS
            dsimp only [w, wG, vStar, v₁]; rw [hdu, hgu, hpu]
        have hcard_er : ((Finset.univ.erase v₁).erase vStar).card = a - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_v.symm, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_coe, hcard]
          omega
        rw [hcongr, Finset.sum_const, hcard_er, nsmul_eq_mul, Nat.cast_sub ha2, Nat.cast_ofNat]
      dsimp only [w, wG, vStar, v₁] at hother ⊢
      rw [hd1, hg1, hp1, hdS, hgS, hpS, hother, pow_succ, pow_succ, pow_succ]; ring
    have ht₂_sum : ∀ t₁ : CayleyTreeOn P.left,
        (∑ t₂ : CayleyTreeOn P.right, ∑ u : P.left, w (glueCutTree P t₁ t₂ u)) =
        (cayleyTreeCount (n + 1 - a) : R) * (((a : R) - 2 + x) * wG t₁) +
          y * z * evalGenFUnivar (n + 1 - a) y *
            (x ^ treeDeg t₁ 1 * z ^ (greedyPath t₁ 1).card) := fun t₁ ↦ by
      simp_rw [hu_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        card_cayleyTreeOn_eq_cayleyTreeCount P.right_nonempty, hcardR, nsmul_eq_mul,
        ← Finset.mul_sum, sum_cayleyTreeOn_pow_treeDeg (⟨n + 1, P.target_mem⟩ : P.right) y, hcardR]
      ring
    simp_rw [ht₂_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    let φ := finsetOrderIsoVertexSet P.left
    have hminL : ∀ u : P.left, (⟨1, P.root_mem⟩ : P.left) ≤ u := fun u ↦
      Subtype.mk_le_mk.mpr (mem_vertexSet_iff.mp (P.left_subset u.2)).1
    have hφ1 : (φ ⟨1, P.root_mem⟩).1 = 1 := finsetOrderIsoVertexSet_min hminL
    have hd_map (t₁ : CayleyTreeOn P.left) :
        treeDeg (mapCayleyTreeOn φ.toEquiv t₁) 1 = treeDeg t₁ 1 := by
      simpa [hφ1] using treeDeg_mapCayleyTreeOn φ.toEquiv t₁ ⟨1, P.root_mem⟩
    have hg_map (t₁ : CayleyTreeOn P.left) :
        (greedyPath (mapCayleyTreeOn φ.toEquiv t₁) 1).card = (greedyPath t₁ 1).card := by
      simpa [hφ1] using card_greedyPath_mapCayleyTreeOn φ t₁ ⟨1, P.root_mem⟩
    have hsumG : (∑ t₁ : CayleyTreeOn P.left, wG t₁) = evalGenG a x y z := by
      rw [evalGenG_eq_evalTreeGenG ha2 x y z, ← hcard, evalTreeGenG_def,
        ← Equiv.sum_comp (mapCayleyTreeOn φ.toEquiv)]
      exact Finset.sum_congr rfl fun t₁ _ ↦ by
        dsimp only [wG]
        rw [hd_map, hg_map, degPrimeTwo_mapCayleyTreeOn_finsetOrderIsoVertexSet hcard_ge2 t₁ hminL]
    have hsumF : (∑ t₁ : CayleyTreeOn P.left, x ^ treeDeg t₁ 1 * z ^ (greedyPath t₁ 1).card) =
        evalGenF a x 1 z := by
      rw [← hcard, evalGenF_def, ← Equiv.sum_comp (mapCayleyTreeOn φ.toEquiv)]
      exact Finset.sum_congr rfl fun t₁ _ ↦ by rw [hd_map, hg_map, one_pow, mul_one]
    rw [hsumG, hsumF]; ring
  rw [hsum, sum_cutPartition_by_card, card_vertexSet, Nat.add_sub_cancel]
  have hicc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hicc, Finset.sum_insert (by simp)]; congr 1
  · rw [Finset.sum_congr rfl fun P _ ↦ hP1 P.1 P.2, Finset.sum_const, Finset.card_univ,
      card_cutPartition_left_card_eq h1mem hnmem h1ne le_rfl]; simp
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    obtain ⟨ha2, _⟩ := Finset.mem_Icc.mp ha
    rw [Finset.sum_congr rfl fun P _ ↦ hP2 ha P.1 P.2, Finset.sum_const, Finset.card_univ,
      card_cutPartition_left_card_eq h1mem hnmem h1ne (by omega), card_vertexSet,
      show n + 1 - 2 = n - 1 by omega, nsmul_eq_mul]

/-- Closed form of `G_2(x, y, z)`: on `2` vertices, `G_2(x, y, z) = x y z`. -/
theorem evalGenG_two {R : Type*} [CommRing R] (x y z : R) : evalGenG 2 x y z = x * y * z := by
  simpa using evalGenG_succ_eq (le_rfl : 1 ≤ 1) x y z

/-- Closed form of `G_3(x, y, z)`: on `3` vertices, `G_3(x, y, z) = x y z (x + y + z)`. -/
theorem evalGenG_three {R : Type*} [CommRing R] (x y z : R) :
    evalGenG 3 x y z = x * y * z * (x + y + z) := by
  rw [evalGenG_succ_eq (by decide : 1 ≤ 2) x y z, evalGenFUnivar_eq (le_rfl : 2 ≤ 2) y,
    show Finset.Icc 2 2 = {2} by rfl, Finset.sum_singleton, evalGenG_two,
    evalGenF_y_one (le_rfl : 2 ≤ 2) x z]
  simp; ring

/-! ### 2. Antisymmetrized Binomial-Tree Convolution Identity -/

/-- Closed-form Abel convolution of `F_a(x, 1, z) F_{n + 1 - a}(y)` for `2 ≤ n` over a field `K`
with `x + z - 1 ≠ 0`:
`\sum_{a=2}^n \binom{n - 1}{a - 1} F_a(x, 1, z) F_{n + 1 - a}(y) =
  x z (x + y + z - 1) / (x + z - 1) * (x + y + z + n - 2)^{n - 2} -
  x y z (y + n - 1)^{n - 2} / (x + z - 1)`. -/
theorem sum_choose_evalGenF_y_one_mul_evalGenFUnivar {n : ℕ} (hn : 2 ≤ n) {K : Type*} [Field K]
    (x y z : K) (hx : x + z - 1 ≠ 0) :
    (∑ a ∈ Finset.Icc 2 n,
      ((n - 1).choose (a - 1) : K) * evalGenF a x 1 z * evalGenFUnivar (n + 1 - a) y) =
      x * z * (x + y + z - 1) / (x + z - 1) * (x + y + z + (n : K) - 2) ^ (n - 2) -
        x * y * z * (y + (n : K) - 1) ^ (n - 2) / (x + z - 1) := by
  rcases eq_or_ne y 0 with rfl | hy
  · have hicc : Finset.Icc 2 n = insert n (Finset.Icc 2 (n - 1)) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hicc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hrest : (∑ a ∈ Finset.Icc 2 (n - 1),
        ((n - 1).choose (a - 1) : K) * evalGenF a x 1 z * evalGenFUnivar (n + 1 - a) (0 : K)) =
        0 := Finset.sum_eq_zero fun a ha ↦ by
      obtain ⟨_, han⟩ := Finset.mem_Icc.mp ha
      rw [evalGenFUnivar_eq (by omega : 2 ≤ n + 1 - a) (0 : K), zero_mul, mul_zero]
    rw [hrest, add_zero, Nat.choose_self, Nat.cast_one, one_mul,
      show n + 1 - n = 1 by omega, evalGenFUnivar_one_vertex, mul_one, evalGenF_y_one hn x z]
    field_simp [hx]; ring
  · have hm : 1 ≤ n - 1 := by omega
    have hbij : (∑ a ∈ Finset.Icc 2 n,
        ((n - 1).choose (a - 1) : K) * evalGenF a x 1 z * evalGenFUnivar (n + 1 - a) y) =
        x * y * z * ∑ k ∈ Finset.Icc 1 (n - 1),
          ((n - 1).choose k : K) * ((x + z - 1) + k) ^ ((k : ℤ) - 1) *
            (((n - 1 : ℕ) : K) - k + y) ^ (((n - 1 : ℕ) : ℤ) - k - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun a _ ↦ a - 1)
        (fun a ha ↦ by
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp ha; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun a₁ ha₁ a₂ ha₂ _ ↦ by
          have := (Finset.mem_Icc.mp ha₁).1; have := (Finset.mem_Icc.mp ha₂).1; omega)
        (fun k hk ↦ ⟨k + 1, by
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun a ha ↦ ?_)
      obtain ⟨ha2, han⟩ := Finset.mem_Icc.mp ha
      rw [evalGenF_y_one ha2 x z, evalGenFUnivar_zpow (by omega : 1 ≤ n + 1 - a) hy,
        show (((a - 1 : ℕ) : ℤ) - 1) = ((a - 2 : ℕ) : ℤ) by omega, zpow_natCast,
        show (((n - 1 : ℕ) : ℤ) - ((a - 1 : ℕ) : ℤ) - 1) = (((n + 1 - a : ℕ) : ℤ) - 2) by omega,
        show (x + z - 1) + ((a - 1 : ℕ) : K) = x + z + (a : K) - 2 by
          rw [Nat.cast_sub (by omega : 1 ≤ a)]; ring,
        show ((n - 1 : ℕ) : K) - ((a - 1 : ℕ) : K) + y = ((n + 1 - a : ℕ) : K) - 1 + y by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ a),
            Nat.cast_sub (by omega : a ≤ n + 1), Nat.cast_add]; ring]
      ring
    rw [hbij]
    have habel := abel_variant_three_of_pos hm hx hy
    have hrange : Finset.range (n - 1 + 1) = insert 0 (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp)] at habel
    have h0 : (((n - 1).choose 0 : K) * ((x + z - 1) + ((0 : ℕ) : K)) ^ (((0 : ℕ) : ℤ) - 1) *
        (((n - 1 : ℕ) : K) - ((0 : ℕ) : K) + y) ^ (((n - 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - 1)) =
        (y + (n : K) - 1) ^ (n - 2) / (x + z - 1) := by
      simp only [Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, add_zero, one_mul, zero_sub,
        zpow_neg_one, show (((n - 1 : ℕ) : ℤ) - 0 - 1) = ((n - 2 : ℕ) : ℤ) by omega, zpow_natCast,
        show ((n - 1 : ℕ) : K) - 0 + y = y + (n : K) - 1 by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]; ring]
      ring
    rw [h0] at habel
    rw [eq_sub_of_add_eq' habel,
      show x + z - 1 + y + ((n - 1 : ℕ) : K) = x + y + z + (n : K) - 2 by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; ring,
      show n - 1 - 1 = n - 2 by omega]
    field_simp [hx, hy]; ring

private lemma antisym_convolution_evalGenG_eq {m : ℕ} (hm : 1 ≤ m) {R : Type*} [CommRing R]
    (x y z : R) :
    (y - x) * (∑ k ∈ Finset.Icc 1 m,
      (m.choose k : R) * (cayleyTreeCount (m - k + 1) : R) * evalGenG (k + 1) x y z) =
      x * y * z * (evalGenFUnivar (m + 1) y - evalGenFUnivar (m + 1) x) +
        z * ∑ a ∈ Finset.Icc 2 (m + 1),
          (m.choose (a - 1) : R) *
            (y * evalGenF a x 1 z * evalGenFUnivar (m + 2 - a) y -
              x * evalGenF a y 1 z * evalGenFUnivar (m + 2 - a) x) := by
  have hn1 : 1 ≤ m + 1 := by omega
  have hrec_xy := evalGenG_succ_eq hn1 x y z
  have hrec_yx := evalGenG_succ_eq hn1 y x z
  rw [evalGenG_swap (by omega : 2 ≤ m + 2) y x z] at hrec_yx
  have hdiff : evalGenG (m + 2) x y z - evalGenG (m + 2) x y z = 0 := sub_self _
  conv_lhs at hdiff => lhs; rw [hrec_yx]
  conv_lhs at hdiff => rhs; rw [hrec_xy]
  simp only [show m + 1 - 1 = m by omega] at hdiff
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib] at hdiff
  have hsum_split :
      (∑ a ∈ Finset.Icc 2 (m + 1),
        ((m.choose (a - 1) : R) *
          ((cayleyTreeCount (m + 1 + 1 - a) : R) * (((a : R) - 2 + y) * evalGenG a y x z) +
            x * z * evalGenF a y 1 z * evalGenFUnivar (m + 1 + 1 - a) x) -
        (m.choose (a - 1) : R) *
          ((cayleyTreeCount (m + 1 + 1 - a) : R) * (((a : R) - 2 + x) * evalGenG a x y z) +
            y * z * evalGenF a x 1 z * evalGenFUnivar (m + 1 + 1 - a) y))) =
      (y - x) * (∑ a ∈ Finset.Icc 2 (m + 1),
        (m.choose (a - 1) : R) * (cayleyTreeCount (m + 2 - a) : R) * evalGenG a x y z) -
      z * ∑ a ∈ Finset.Icc 2 (m + 1),
        (m.choose (a - 1) : R) *
          (y * evalGenF a x 1 z * evalGenFUnivar (m + 2 - a) y -
            x * evalGenF a y 1 z * evalGenFUnivar (m + 2 - a) x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [evalGenG_swap (Finset.mem_Icc.mp ha).1 y x z, show m + 1 + 1 - a = m + 2 - a by omega]
    ring
  rw [hsum_split] at hdiff
  have hbij : (∑ k ∈ Finset.Icc 1 m,
      (m.choose k : R) * (cayleyTreeCount (m - k + 1) : R) * evalGenG (k + 1) x y z) =
      ∑ a ∈ Finset.Icc 2 (m + 1),
        (m.choose (a - 1) : R) * (cayleyTreeCount (m + 2 - a) : R) * evalGenG a x y z := by
    refine Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ by
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun a ha ↦ ⟨a - 1, by
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp ha
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by
        have := (Finset.mem_Icc.mp ha).1; omega⟩)
      (fun k hk ↦ by
        obtain ⟨_, hkm⟩ := Finset.mem_Icc.mp hk
        rw [Nat.add_sub_cancel, show m - k + 1 = m + 2 - (k + 1) by omega])
  rw [hbij]; linear_combination hdiff

private lemma aeval_int_evalGenG (r : ℕ) {R : Type*} [CommRing R] (x y z : R) :
    MvPolynomial.aeval (R := ℤ) ![x, y, z]
      (evalGenG r (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)) =
      evalGenG r x y z := by
  rw [evalGenG_def, evalGenG_def, map_sum]
  exact Finset.sum_congr rfl fun f _ ↦ by simp

/-- **Universal cleared-denominator convolution identity for `G_{k+1}`**: for every `m : ℕ` and
elements `x, y, z` in any commutative ring `R`,
`(x + z - 1)(y + z - 1)(y - x) \sum_{k=1}^m \binom{m}{k} (m - k + 1)^{m - k - 1} G_{k+1}(x, y, z)`
equals `0` when `m = 0`, and for `1 ≤ m` equals
`x y z ((y + z - 1) y (x - 1) (y + m)^{m - 1} - (x + z - 1) x (y - 1) (x + m)^{m - 1} +
  z (y - x) (x + y + z - 1) (x + y + z + m - 1)^{m - 1})`. -/
theorem mul_convolution_evalGenG_eq (m : ℕ) {R : Type*} [CommRing R] (x y z : R) :
    (x + z - 1) * (y + z - 1) *
      ((y - x) * ∑ k ∈ Finset.Icc 1 m,
        (m.choose k : R) * (cayleyTreeCount (m - k + 1) : R) * evalGenG (k + 1) x y z) =
      if m = 0 then 0
      else x * y * z *
        ((y + z - 1) * y * (x - 1) * (y + (m : R)) ^ (m - 1) -
          (x + z - 1) * x * (y - 1) * (x + (m : R)) ^ (m - 1) +
          z * (y - x) * (x + y + z - 1) * (x + y + z + (m : R) - 1) ^ (m - 1)) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (hm0 h).elim]
    have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    let Pz := MvPolynomial (Fin 3) ℤ
    let K := FractionRing Pz
    let ι : Pz →+* K := algebraMap Pz K
    have hinj : Function.Injective ι := IsFractionRing.injective Pz K
    let X₀ : Pz := MvPolynomial.X 0
    let Y₀ : Pz := MvPolynomial.X 1
    let Z₀ : Pz := MvPolynomial.X 2
    have hXZ1 : ι X₀ + ι Z₀ - 1 ≠ 0 := fun h ↦ by
      have hp : X₀ + Z₀ - 1 = 0 := hinj (by rw [map_zero, map_sub, map_add, map_one]; exact h)
      have hev := congrArg (MvPolynomial.eval ![1, 0, 1]) hp; simp [X₀, Z₀] at hev
    have hYZ1 : ι Y₀ + ι Z₀ - 1 ≠ 0 := fun h ↦ by
      have hp : Y₀ + Z₀ - 1 = 0 := hinj (by rw [map_zero, map_sub, map_add, map_one]; exact h)
      have hev := congrArg (MvPolynomial.eval ![0, 1, 1]) hp; simp [Y₀, Z₀] at hev
    have hconvK := antisym_convolution_evalGenG_eq hm (ι X₀) (ι Y₀) (ι Z₀)
    have hsplit_sum :
        (∑ a ∈ Finset.Icc 2 (m + 1),
          (m.choose (a - 1) : K) *
            (ι Y₀ * evalGenF a (ι X₀) 1 (ι Z₀) * evalGenFUnivar (m + 2 - a) (ι Y₀) -
              ι X₀ * evalGenF a (ι Y₀) 1 (ι Z₀) * evalGenFUnivar (m + 2 - a) (ι X₀))) =
        ι Y₀ * (∑ a ∈ Finset.Icc 2 (m + 1),
          ((m + 1 - 1).choose (a - 1) : K) * evalGenF a (ι X₀) 1 (ι Z₀) *
            evalGenFUnivar (m + 1 + 1 - a) (ι Y₀)) -
        ι X₀ * (∑ a ∈ Finset.Icc 2 (m + 1),
          ((m + 1 - 1).choose (a - 1) : K) * evalGenF a (ι Y₀) 1 (ι Z₀) *
            evalGenFUnivar (m + 1 + 1 - a) (ι X₀)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [Nat.add_sub_cancel, show m + 1 + 1 - a = m + 2 - a by omega]; ring
    rw [hsplit_sum,
      sum_choose_evalGenF_y_one_mul_evalGenFUnivar (by omega : 2 ≤ m + 1) (ι X₀) (ι Y₀) (ι Z₀) hXZ1,
      sum_choose_evalGenF_y_one_mul_evalGenFUnivar (by omega : 2 ≤ m + 1) (ι Y₀) (ι X₀) (ι Z₀) hYZ1,
      evalGenFUnivar_eq (by omega : 2 ≤ m + 1) (ι Y₀),
      evalGenFUnivar_eq (by omega : 2 ≤ m + 1) (ι X₀)] at hconvK
    have hmulK :
        (ι X₀ + ι Z₀ - 1) * (ι Y₀ + ι Z₀ - 1) *
          ((ι Y₀ - ι X₀) * ∑ k ∈ Finset.Icc 1 m,
            (m.choose k : K) * (cayleyTreeCount (m - k + 1) : K) *
              evalGenG (k + 1) (ι X₀) (ι Y₀) (ι Z₀)) =
        ι X₀ * ι Y₀ * ι Z₀ *
          ((ι Y₀ + ι Z₀ - 1) * ι Y₀ * (ι X₀ - 1) * (ι Y₀ + (m : K)) ^ (m - 1) -
            (ι X₀ + ι Z₀ - 1) * ι X₀ * (ι Y₀ - 1) * (ι X₀ + (m : K)) ^ (m - 1) +
            ι Z₀ * (ι Y₀ - ι X₀) * (ι X₀ + ι Y₀ + ι Z₀ - 1) *
              (ι X₀ + ι Y₀ + ι Z₀ + (m : K) - 1) ^ (m - 1)) := by
      rw [hconvK]
      simp only [Nat.cast_add, Nat.cast_one, show m + 1 - 2 = m - 1 by omega]
      rw [show (m : K) + 1 - 1 + ι Y₀ = ι Y₀ + (m : K) by ring,
        show (m : K) + 1 - 1 + ι X₀ = ι X₀ + (m : K) by ring,
        show ι X₀ + ι Y₀ + ι Z₀ + ((m : K) + 1) - 2 = ι X₀ + ι Y₀ + ι Z₀ + (m : K) - 1 by ring,
        show ι Y₀ + ι X₀ + ι Z₀ - 1 = ι X₀ + ι Y₀ + ι Z₀ - 1 by ring,
        show ι Y₀ + ι X₀ + ι Z₀ + ((m : K) + 1) - 2 = ι X₀ + ι Y₀ + ι Z₀ + (m : K) - 1 by ring,
        show ι Y₀ + ((m : K) + 1) - 1 = ι Y₀ + (m : K) by ring,
        show ι X₀ + ((m : K) + 1) - 1 = ι X₀ + (m : K) by ring]
      field_simp [hXZ1, hYZ1]; ring
    let lhsPz : Pz := (X₀ + Z₀ - 1) * (Y₀ + Z₀ - 1) *
      ((Y₀ - X₀) * ∑ k ∈ Finset.Icc 1 m,
        (m.choose k : Pz) * (cayleyTreeCount (m - k + 1) : Pz) * evalGenG (k + 1) X₀ Y₀ Z₀)
    let rhsPz : Pz := X₀ * Y₀ * Z₀ *
      ((Y₀ + Z₀ - 1) * Y₀ * (X₀ - 1) * (Y₀ + (m : Pz)) ^ (m - 1) -
        (X₀ + Z₀ - 1) * X₀ * (Y₀ - 1) * (X₀ + (m : Pz)) ^ (m - 1) +
        Z₀ * (Y₀ - X₀) * (X₀ + Y₀ + Z₀ - 1) * (X₀ + Y₀ + Z₀ + (m : Pz) - 1) ^ (m - 1))
    have hPz : lhsPz = rhsPz := hinj <| by
      have hmapG : ∀ r : ℕ, ι (evalGenG r X₀ Y₀ Z₀) = evalGenG r (ι X₀) (ι Y₀) (ι Z₀) :=
        fun _ ↦ by simp [evalGenG_def]
      simpa [lhsPz, rhsPz, hmapG] using hmulK
    have hev := congrArg (MvPolynomial.aeval (R := ℤ) ![x, y, z]) hPz
    dsimp only [lhsPz, rhsPz, X₀, Y₀, Z₀] at hev
    simp only [map_mul, map_add, map_sub, map_pow, map_one, map_natCast, map_sum,
      MvPolynomial.aeval_X, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hev
    have hsum_ev : (∑ k ∈ Finset.Icc 1 m, (m.choose k : R) * (cayleyTreeCount (m - k + 1) : R) *
        MvPolynomial.aeval (R := ℤ) ![x, y, z]
          (evalGenG (k + 1) (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2))) =
        ∑ k ∈ Finset.Icc 1 m,
          (m.choose k : R) * (cayleyTreeCount (m - k + 1) : R) * evalGenG (k + 1) x y z :=
      Finset.sum_congr rfl fun k _ ↦ by rw [aeval_int_evalGenG]
    rwa [hsum_ev] at hev

/-- **Field rational convolution identity for `G_{k+1}`**: for `1 ≤ m` and `x, y, z` in a field `K`
with `x + z - 1 ≠ 0` and `y + z - 1 ≠ 0`,
`(y - x) \sum_{k=1}^m \binom{m}{k} (m - k + 1)^{m - k - 1} G_{k+1}(x, y, z) = u_m(x, y, z)`. -/
theorem convolution_evalGenG_eq {m : ℕ} (hm : 1 ≤ m) {K : Type*} [Field K] (x y z : K)
    (hx : x + z - 1 ≠ 0) (hy : y + z - 1 ≠ 0) :
    (y - x) * ∑ k ∈ Finset.Icc 1 m,
      (m.choose k : K) * (cayleyTreeCount (m - k + 1) : K) * evalGenG (k + 1) x y z =
      x * y ^ 2 * z * (x - 1) / (x + z - 1) * (y + (m : K)) ^ (m - 1) -
        x ^ 2 * y * z * (y - 1) / (y + z - 1) * (x + (m : K)) ^ (m - 1) +
        x * y * z ^ 2 * (y - x) * (x + y + z - 1) / ((x + z - 1) * (y + z - 1)) *
          (x + y + z + (m : K) - 1) ^ (m - 1) := by
  apply mul_left_cancel₀ (mul_ne_zero hx hy)
  rw [mul_convolution_evalGenG_eq m x y z, ite_eq_right_iff.mpr fun _ ↦ by omega]
  field_simp [hx, hy]

/-! ### 3. Repaired Exponential Generating Series of `G_{n+1}` -/

/-- Exponential generating series `\sum_{n \ge 1} \frac{G_{n+1}(x, y, z)}{n!} X^n` of the second
Cayley-tree generating function over a commutative `ℚ`-algebra `R`. -/
noncomputable def genGEgf {R : Type*} [CommRing R] [Algebra ℚ R] (x y z : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if n = 0 then 0 else algebraMap ℚ R (1 / (n.factorial : ℚ)) * evalGenG (n + 1) x y z

theorem genGEgf_def {R : Type*} [CommRing R] [Algebra ℚ R] (x y z : R) :
    genGEgf x y z = PowerSeries.mk fun n ↦
      if n = 0 then 0 else algebraMap ℚ R (1 / (n.factorial : ℚ)) * evalGenG (n + 1) x y z := rfl

@[simp, grind =] theorem constantCoeff_genGEgf {R : Type*} [CommRing R] [Algebra ℚ R] (x y z : R) :
    PowerSeries.constantCoeff (genGEgf x y z) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, genGEgf_def, PowerSeries.coeff_mk]; simp

@[simp, grind =] theorem coeff_zero_genGEgf {R : Type*} [CommRing R] [Algebra ℚ R] (x y z : R) :
    PowerSeries.coeff 0 (genGEgf x y z) = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_genGEgf]

/-- For `1 ≤ n`, the `X^n`-coefficient of `genGEgf x y z` is `(1 / n!) * evalGenG (n + 1) x y z`. -/
theorem coeff_genGEgf_of_pos {R : Type*} [CommRing R] [Algebra ℚ R] (x y z : R) {n : ℕ}
    (hn : 1 ≤ n) : PowerSeries.coeff n (genGEgf x y z) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * evalGenG (n + 1) x y z := by
  rw [genGEgf_def, PowerSeries.coeff_mk, ite_eq_right_iff.mpr fun _ ↦ by omega]

private lemma coeff_expNegMulLambertWNeg_one {R : Type*} [CommRing R] [Algebra ℚ R] (j : ℕ) :
    PowerSeries.coeff j (expNegMulLambertWNeg (1 : R)) =
      algebraMap ℚ R (1 / (j.factorial : ℚ)) * (cayleyTreeCount (j + 1) : R) := by
  rcases eq_or_ne j 0 with rfl | hj0
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · rw [coeff_expNegMulLambertWNeg_of_pos (1 : R) (Nat.one_le_iff_ne_zero.mpr hj0), one_mul,
      cayleyTreeCount_def, show j + 1 - 2 = j - 1 by omega, Nat.cast_pow, Nat.cast_add,
      Nat.cast_one]

private lemma coeff_expNegMulLambertWNeg_one_mul_genGEgf {R : Type*} [CommRing R] [Algebra ℚ R]
    (x y z : R) (m : ℕ) : PowerSeries.coeff m (expNegMulLambertWNeg (1 : R) * genGEgf x y z) =
      if m = 0 then 0 else algebraMap ℚ R (1 / (m.factorial : ℚ)) *
        ∑ k ∈ Finset.Icc 1 m,
          (m.choose k : R) * (cayleyTreeCount (m - k + 1) : R) * evalGenG (k + 1) x y z := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hm0 h).elim, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k ↦
        PowerSeries.coeff j (expNegMulLambertWNeg (1 : R)) * PowerSeries.coeff k (genGEgf x y z)),
      ← Finset.sum_range_reflect _ (m + 1)]
    have hrange : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp), Nat.add_sub_cancel, Nat.sub_zero, Nat.sub_self,
      coeff_zero_genGEgf, mul_zero, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
    rw [show m - (m - k) = k by omega, coeff_expNegMulLambertWNeg_one (m - k),
      coeff_genGEgf_of_pos x y z hk1]
    have hq : (1 / ((m - k).factorial : ℚ)) * (1 / (k.factorial : ℚ)) =
        (1 / (m.factorial : ℚ)) * (m.choose k : ℚ) := by
      have hfm : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hfk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hfmk : ((m - k).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
      have hch : (m.choose k : ℚ) * (k.factorial : ℚ) * ((m - k).factorial : ℚ) =
          (m.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
      field_simp [hfm, hfk, hfmk]; rw [← hch]; ring
    have halg : algebraMap ℚ R (1 / ((m - k).factorial : ℚ)) *
        algebraMap ℚ R (1 / (k.factorial : ℚ)) =
        algebraMap ℚ R (1 / (m.factorial : ℚ)) * (m.choose k : R) := by
      rw [← map_mul, hq, map_mul, map_natCast]
    linear_combination ((cayleyTreeCount (m - k + 1) : R) * evalGenG (k + 1) x y z) * halg

/-- **Universal `ℚ`-algebra cleared-denominator exponential generating series of `G_{n+1}`** over
any commutative `ℚ`-algebra `R`. -/
theorem mul_expNegMulLambertWNeg_one_mul_genGEgf {R : Type*} [CommRing R] [Algebra ℚ R]
    (x y z : R) :
    PowerSeries.C ((x + z - 1) * (y + z - 1) * (y - x)) *
        (expNegMulLambertWNeg (1 : R) * genGEgf x y z) =
      PowerSeries.C (x * y * z * (x - 1) * (y + z - 1)) * expNegMulLambertWNeg y -
        PowerSeries.C (x * y * z * (y - 1) * (x + z - 1)) * expNegMulLambertWNeg x +
        PowerSeries.C (x * y * z ^ 2 * (y - x)) * expNegMulLambertWNeg (x + y + z - 1) := by
  refine PowerSeries.ext fun m ↦ ?_
  rw [PowerSeries.coeff_C_mul, coeff_expNegMulLambertWNeg_one_mul_genGEgf,
    map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [↓reduceIte, mul_zero, PowerSeries.coeff_zero_eq_constantCoeff,
      constantCoeff_expNegMulLambertWNeg, mul_one]; ring
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    rw [ite_eq_right_iff.mpr fun h ↦ (hm0 h).elim, coeff_expNegMulLambertWNeg_of_pos y hm,
      coeff_expNegMulLambertWNeg_of_pos x hm, coeff_expNegMulLambertWNeg_of_pos (x + y + z - 1) hm]
    have hconv := mul_convolution_evalGenG_eq m x y z
    rw [ite_eq_right_iff.mpr fun h ↦ (hm0 h).elim] at hconv
    rw [show (m : R) + y = y + (m : R) by ring, show (m : R) + x = x + (m : R) by ring,
      show (m : R) + (x + y + z - 1) = x + y + z + (m : R) - 1 by ring]
    linear_combination algebraMap ℚ R (1 / (m.factorial : ℚ)) * hconv

/-- **Field rational exponential generating series of `G_{n+1}`** over any characteristic-zero field
`K` for `x + z - 1 ≠ 0` and `y + z - 1 ≠ 0`. -/
theorem expNegMulLambertWNeg_one_mul_genGEgf {K : Type*} [Field K] [CharZero K] (x y z : K)
    (hx : x + z - 1 ≠ 0) (hy : y + z - 1 ≠ 0) :
    expNegMulLambertWNeg (1 : K) * PowerSeries.C (y - x) * genGEgf x y z =
      PowerSeries.C (x * y * z * (x - 1) / (x + z - 1)) * expNegMulLambertWNeg y -
        PowerSeries.C (x * y * z * (y - 1) / (y + z - 1)) * expNegMulLambertWNeg x +
        PowerSeries.C (x * y * z ^ 2 * (y - x) / ((x + z - 1) * (y + z - 1))) *
          expNegMulLambertWNeg (x + y + z - 1) := by
  rw [mul_comm (expNegMulLambertWNeg (1 : K)), mul_assoc]; refine PowerSeries.ext fun m ↦ ?_
  have hm := congrArg (PowerSeries.coeff m) (mul_expNegMulLambertWNeg_one_mul_genGEgf x y z)
  rw [PowerSeries.coeff_C_mul, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul] at hm ⊢
  apply mul_left_cancel₀ (mul_ne_zero hx hy); field_simp [hx, hy]; linear_combination hm

/-- Trivariate rational function field `ℚ(x, y, z) = FractionRing (MvPolynomial (Fin 3) ℚ)`. -/
abbrev TrivarRatFunc : Type := FractionRing (MvPolynomial (Fin 3) ℚ)

/-- First indeterminate `x` in `TrivarRatFunc = ℚ(x, y, z)`. -/
noncomputable def ratX : TrivarRatFunc :=
  algebraMap (MvPolynomial (Fin 3) ℚ) TrivarRatFunc (MvPolynomial.X 0)
/-- Second indeterminate `y` in `TrivarRatFunc = ℚ(x, y, z)`. -/
noncomputable def ratY : TrivarRatFunc :=
  algebraMap (MvPolynomial (Fin 3) ℚ) TrivarRatFunc (MvPolynomial.X 1)
/-- Third indeterminate `z` in `TrivarRatFunc = ℚ(x, y, z)`. -/
noncomputable def ratZ : TrivarRatFunc :=
  algebraMap (MvPolynomial (Fin 3) ℚ) TrivarRatFunc (MvPolynomial.X 2)

theorem ratX_def : ratX = algebraMap (MvPolynomial (Fin 3) ℚ) TrivarRatFunc (MvPolynomial.X 0) :=
  rfl
theorem ratY_def : ratY = algebraMap (MvPolynomial (Fin 3) ℚ) TrivarRatFunc (MvPolynomial.X 1) :=
  rfl
theorem ratZ_def : ratZ = algebraMap (MvPolynomial (Fin 3) ℚ) TrivarRatFunc (MvPolynomial.X 2) :=
  rfl

/-- Characteristic-zero instance on `TrivarRatFunc`. -/
instance instCharZeroTrivarRatFunc : CharZero TrivarRatFunc :=
  ⟨fun _ _ h ↦ Nat.cast_injective (R := ℚ) <|
    ((IsFractionRing.injective (MvPolynomial (Fin 3) ℚ) TrivarRatFunc).comp
      (MvPolynomial.C_injective (Fin 3) ℚ)) (by simpa using h)⟩

/-- In `TrivarRatFunc`, `ratX + ratZ - 1 ≠ 0`. -/
theorem ratX_add_ratZ_sub_one_ne_zero : ratX + ratZ - 1 ≠ 0 := fun h ↦ by
  have hp : (MvPolynomial.X 0 + MvPolynomial.X 2 - 1 : MvPolynomial (Fin 3) ℚ) = 0 :=
    IsFractionRing.injective (MvPolynomial (Fin 3) ℚ) TrivarRatFunc
      (by simpa [ratX_def, ratZ_def] using h)
  have hev := congrArg (MvPolynomial.eval ![(1 : ℚ), 0, 1]) hp; norm_num at hev

/-- In `TrivarRatFunc`, `ratY + ratZ - 1 ≠ 0`. -/
theorem ratY_add_ratZ_sub_one_ne_zero : ratY + ratZ - 1 ≠ 0 := fun h ↦ by
  have hp : (MvPolynomial.X 1 + MvPolynomial.X 2 - 1 : MvPolynomial (Fin 3) ℚ) = 0 :=
    IsFractionRing.injective (MvPolynomial (Fin 3) ℚ) TrivarRatFunc
      (by simpa [ratY_def, ratZ_def] using h)
  have hev := congrArg (MvPolynomial.eval ![(0 : ℚ), 1, 1]) hp; norm_num at hev

/-- **Unconditional formal rational-function power-series identity for `G_{n+1}`**: in
`TrivarRatFunc⟦X⟧ = ℚ(x, y, z)⟦X⟧`, `e^{-W(-X)} (y - x) \sum_{n \ge 1} \frac{G_{n+1}(x, y, z)}{n!}
X^n` equals the repaired Lambert-`W` linear combination. -/
theorem expNegMulLambertWNeg_one_mul_genGEgf_ratFunc :
    expNegMulLambertWNeg (1 : TrivarRatFunc) * PowerSeries.C (ratY - ratX) *
        genGEgf ratX ratY ratZ =
      PowerSeries.C (ratX * ratY * ratZ * (ratX - 1) / (ratX + ratZ - 1)) *
          expNegMulLambertWNeg ratY -
        PowerSeries.C (ratX * ratY * ratZ * (ratY - 1) / (ratY + ratZ - 1)) *
          expNegMulLambertWNeg ratX +
        PowerSeries.C (ratX * ratY * ratZ ^ 2 * (ratY - ratX) /
            ((ratX + ratZ - 1) * (ratY + ratZ - 1))) *
          expNegMulLambertWNeg (ratX + ratY + ratZ - 1) :=
  expNegMulLambertWNeg_one_mul_genGEgf ratX ratY ratZ
    ratX_add_ratZ_sub_one_ne_zero ratY_add_ratZ_sub_one_ne_zero

/-- Universal cleared-denominator exponential generating series of `G_{n+1}` without the
`e^{-W(-X)}` prefactor, obtained by multiplying through by `e^{W(-X)} = expNegMulLambertWNeg (-1)`.
-/
theorem mul_sub_mul_genGEgf {R : Type*} [CommRing R] [Algebra ℚ R] (x y z : R) :
    PowerSeries.C ((x + z - 1) * (y + z - 1) * (y - x)) * genGEgf x y z =
      PowerSeries.C (x * y * z * (x - 1) * (y + z - 1)) * expNegMulLambertWNeg (y - 1) -
        PowerSeries.C (x * y * z * (y - 1) * (x + z - 1)) * expNegMulLambertWNeg (x - 1) +
        PowerSeries.C (x * y * z ^ 2 * (y - x)) * expNegMulLambertWNeg (x + y + z - 2) := by
  let c : R := (x + z - 1) * (y + z - 1) * (y - x)
  have hmul := congrArg (expNegMulLambertWNeg (-1 : R) * ·)
    (mul_expNegMulLambertWNeg_one_mul_genGEgf x y z)
  have hshift (a r : R) : expNegMulLambertWNeg (-1 : R) *
      (PowerSeries.C a * expNegMulLambertWNeg r) =
      PowerSeries.C a * expNegMulLambertWNeg (r - 1) := by
    rw [← mul_assoc, mul_comm (expNegMulLambertWNeg (-1 : R)), mul_assoc,
      ← expNegMulLambertWNeg_add]; congr 2; ring
  calc
    PowerSeries.C c * genGEgf x y z
      = PowerSeries.C c * ((expNegMulLambertWNeg (-1 : R) * expNegMulLambertWNeg 1) *
          genGEgf x y z) := by rw [expNegMulLambertWNeg_neg_mul_self 1, one_mul]
    _ = expNegMulLambertWNeg (-1 : R) *
          (PowerSeries.C c * (expNegMulLambertWNeg 1 * genGEgf x y z)) := by ring
    _ = _ := by
      rw [hmul, mul_add, mul_sub, hshift, hshift, hshift,
        show x + y + z - 1 - 1 = x + y + z - 2 by ring]

/-- **Explicit exponential generating series of `(y - x) G_{n+1}`**: over any characteristic-zero
field `K`, for `x, y, z : K` with `x + z - 1 ≠ 0` and `y + z - 1 ≠ 0`, `(y - x) \sum_{n \ge 1}
\frac{G_{n+1}(x, y, z)}{n!} X^n` equals the `e^{-W(-X)}`-free Lambert-`W` linear combination. -/
theorem sub_mul_genGEgf {K : Type*} [Field K] [CharZero K] (x y z : K)
    (hx : x + z - 1 ≠ 0) (hy : y + z - 1 ≠ 0) :
    PowerSeries.C (y - x) * genGEgf x y z =
      PowerSeries.C (x * y * z * (x - 1) / (x + z - 1)) * expNegMulLambertWNeg (y - 1) -
        PowerSeries.C (x * y * z * (y - 1) / (y + z - 1)) * expNegMulLambertWNeg (x - 1) +
        PowerSeries.C (x * y * z ^ 2 * (y - x) / ((x + z - 1) * (y + z - 1))) *
          expNegMulLambertWNeg (x + y + z - 2) := by
  refine PowerSeries.ext fun m ↦ ?_
  have hm := congrArg (PowerSeries.coeff m) (mul_sub_mul_genGEgf x y z)
  rw [PowerSeries.coeff_C_mul, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul] at hm ⊢
  apply mul_left_cancel₀ (mul_ne_zero hx hy); field_simp [hx, hy]; linear_combination hm

/-- Universal cleared-denominator closed-form formula for `(y - x) G_n(x, y, z)` (`2 ≤ n`) over any
commutative ring `R`. -/
theorem mul_sub_mul_evalGenG_eq {n : ℕ} (hn : 2 ≤ n) {R : Type*} [CommRing R] (x y z : R) :
    (x + z - 1) * (y + z - 1) * ((y - x) * evalGenG n x y z) =
      x * y * z *
        ((x - 1) * (y - 1) *
          ((y + z - 1) * (y + (n : R) - 2) ^ (n - 2) -
            (x + z - 1) * (x + (n : R) - 2) ^ (n - 2)) +
          z * (y - x) * (x + y + z - 2) * (x + y + z + (n : R) - 3) ^ (n - 2)) := by
  let Pq := MvPolynomial (Fin 3) ℚ
  let Xq : Pq := MvPolynomial.X 0
  let Yq : Pq := MvPolynomial.X 1
  let Zq : Pq := MvPolynomial.X 2
  have hm : 1 ≤ n - 1 := by omega
  have hcoeff := congrArg (PowerSeries.coeff (n - 1)) (mul_sub_mul_genGEgf Xq Yq Zq)
  rw [PowerSeries.coeff_C_mul, coeff_genGEgf_of_pos Xq Yq Zq hm, show n - 1 + 1 = n by omega,
    map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    coeff_expNegMulLambertWNeg_of_pos (Yq - 1) hm, coeff_expNegMulLambertWNeg_of_pos (Xq - 1) hm,
    coeff_expNegMulLambertWNeg_of_pos (Xq + Yq + Zq - 2) hm,
    show n - 1 - 1 = n - 2 by omega] at hcoeff
  have hfac_ne : algebraMap ℚ Pq (1 / ((n - 1).factorial : ℚ)) ≠ 0 := fun hc ↦
    one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      ((RingHom.injective (algebraMap ℚ Pq)) (hc.trans (map_zero _).symm))
  have hPq : (Xq + Zq - 1) * (Yq + Zq - 1) * ((Yq - Xq) * evalGenG n Xq Yq Zq) =
      Xq * Yq * Zq * ((Xq - 1) * (Yq - 1) *
        ((Yq + Zq - 1) * (Yq + (n : Pq) - 2) ^ (n - 2) -
          (Xq + Zq - 1) * (Xq + (n : Pq) - 2) ^ (n - 2)) +
        Zq * (Yq - Xq) * (Xq + Yq + Zq - 2) * (Xq + Yq + Zq + (n : Pq) - 3) ^ (n - 2)) := by
    apply mul_left_cancel₀ hfac_ne
    rw [show ((n - 1 : ℕ) : Pq) + (Yq - 1) = Yq + (n : Pq) - 2 by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; ring,
      show ((n - 1 : ℕ) : Pq) + (Xq - 1) = Xq + (n : Pq) - 2 by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; ring,
      show ((n - 1 : ℕ) : Pq) + (Xq + Yq + Zq - 2) = Xq + Yq + Zq + (n : Pq) - 3 by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; ring] at hcoeff
    linear_combination hcoeff
  let Pz := MvPolynomial (Fin 3) ℤ
  let Xz : Pz := MvPolynomial.X 0
  let Yz : Pz := MvPolynomial.X 1
  let Zz : Pz := MvPolynomial.X 2
  let lhsPz : Pz := (Xz + Zz - 1) * (Yz + Zz - 1) * ((Yz - Xz) * evalGenG n Xz Yz Zz)
  let rhsPz : Pz := Xz * Yz * Zz * ((Xz - 1) * (Yz - 1) *
      ((Yz + Zz - 1) * (Yz + (n : Pz) - 2) ^ (n - 2) -
        (Xz + Zz - 1) * (Xz + (n : Pz) - 2) ^ (n - 2)) +
      Zz * (Yz - Xz) * (Xz + Yz + Zz - 2) * (Xz + Yz + Zz + (n : Pz) - 3) ^ (n - 2))
  have hPz : lhsPz = rhsPz := by
    apply MvPolynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
    have hmapG : MvPolynomial.map (algebraMap ℤ ℚ) (evalGenG n Xz Yz Zz) =
        evalGenG n Xq Yq Zq := by
      rw [evalGenG_def, evalGenG_def, map_sum]
      exact Finset.sum_congr rfl fun f _ ↦ by simp [Xz, Yz, Zz, Xq, Yq, Zq]
    rw [← hmapG] at hPq; dsimp only [lhsPz, rhsPz, Xz, Yz, Zz, Xq, Yq, Zq] at hPq ⊢
    simp only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat, map_natCast,
      MvPolynomial.map_X]; exact hPq
  have hev := congrArg (MvPolynomial.aeval (R := ℤ) ![x, y, z]) hPz
  dsimp only [lhsPz, rhsPz, Xz, Yz, Zz] at hev
  simp only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat, map_natCast,
    MvPolynomial.aeval_X, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hev
  rwa [aeval_int_evalGenG] at hev

/-- **Explicit closed-form formula for `(y - x) G_n(x, y, z)`** (`2 ≤ n`, `x + z - 1 ≠ 0`,
`y + z - 1 ≠ 0`) over any field `K`. -/
theorem sub_mul_evalGenG_eq {n : ℕ} (hn : 2 ≤ n) {K : Type*} [Field K] (x y z : K)
    (hx : x + z - 1 ≠ 0) (hy : y + z - 1 ≠ 0) :
    (y - x) * evalGenG n x y z =
      x * y * z * (x - 1) * (y - 1) *
          ((y + (n : K) - 2) ^ (n - 2) / (x + z - 1) -
            (x + (n : K) - 2) ^ (n - 2) / (y + z - 1)) +
        x * y * z ^ 2 * (y - x) * (x + y + z - 2) / ((x + z - 1) * (y + z - 1)) *
          (x + y + z + (n : K) - 3) ^ (n - 2) := by
  apply mul_left_cancel₀ (mul_ne_zero hx hy)
  rw [mul_sub_mul_evalGenG_eq hn x y z]; field_simp [hx, hy]

/-- **Exact `z = 1` bivariate polynomial EGF** over `MvPolynomial (Fin 2) ℚ` with
`X₀ = MvPolynomial.X 0` and `Y₀ = MvPolynomial.X 1`. -/
theorem sub_mul_expNegMulLambertWNeg_one_mul_genGEgf_z_one :
    let X₀ : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
    let Y₀ : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
    PowerSeries.C (Y₀ - X₀) *
        (expNegMulLambertWNeg (1 : MvPolynomial (Fin 2) ℚ) * genGEgf X₀ Y₀ 1) =
      PowerSeries.C (X₀ * Y₀) * (expNegMulLambertWNeg Y₀ - expNegMulLambertWNeg X₀) +
        (PowerSeries.C X₀ * expNegMulLambertWNeg X₀ -
          PowerSeries.C Y₀ * expNegMulLambertWNeg Y₀) +
        PowerSeries.C (Y₀ - X₀) * expNegMulLambertWNeg (X₀ + Y₀) := by
  dsimp only
  let X₀ : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
  let Y₀ : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
  change PowerSeries.C (Y₀ - X₀) *
      (expNegMulLambertWNeg (1 : MvPolynomial (Fin 2) ℚ) * genGEgf X₀ Y₀ 1) =
    PowerSeries.C (X₀ * Y₀) * (expNegMulLambertWNeg Y₀ - expNegMulLambertWNeg X₀) +
      (PowerSeries.C X₀ * expNegMulLambertWNeg X₀ - PowerSeries.C Y₀ * expNegMulLambertWNeg Y₀) +
      PowerSeries.C (Y₀ - X₀) * expNegMulLambertWNeg (X₀ + Y₀)
  have hXY_ne : X₀ * Y₀ ≠ 0 := mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1)
  refine PowerSeries.ext fun m ↦ ?_
  have hm := congrArg (PowerSeries.coeff m) (mul_expNegMulLambertWNeg_one_mul_genGEgf X₀ Y₀ 1)
  simp only [add_sub_cancel_right, one_pow, mul_one] at hm
  rw [PowerSeries.coeff_C_mul, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul] at hm
  rw [PowerSeries.coeff_C_mul, map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    map_sub, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  apply mul_left_cancel₀ hXY_ne; linear_combination hm

/-- Universal `z = 1` exponential generating series over any commutative `ℚ`-algebra `R`. -/
theorem sub_mul_expNegMulLambertWNeg_one_mul_genGEgf_z_one_eval
    {R : Type*} [CommRing R] [Algebra ℚ R] (x y : R) :
    PowerSeries.C (y - x) * (expNegMulLambertWNeg (1 : R) * genGEgf x y 1) =
      PowerSeries.C (x * y) * (expNegMulLambertWNeg y - expNegMulLambertWNeg x) +
        (PowerSeries.C x * expNegMulLambertWNeg x - PowerSeries.C y * expNegMulLambertWNeg y) +
        PowerSeries.C (y - x) * expNegMulLambertWNeg (x + y) := by
  let φ : MvPolynomial (Fin 2) ℚ →+* R := (MvPolynomial.aeval ![x, y]).toRingHom
  have hmap := congrArg (PowerSeries.map φ) sub_mul_expNegMulLambertWNeg_one_mul_genGEgf_z_one
  have hmapG : (genGEgf (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) (MvPolynomial.X 1) 1).map φ =
      genGEgf x y 1 := by
    refine PowerSeries.ext fun m ↦ ?_
    rw [PowerSeries.coeff_map]; rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      rw [coeff_genGEgf_of_pos _ _ _ hm, coeff_genGEgf_of_pos _ _ _ hm, map_mul]; congr 1
      · exact AlgHom.commutes (MvPolynomial.aeval ![x, y]) _
      · change MvPolynomial.aeval ![x, y] (evalGenG (m + 1) _ _ 1) = evalGenG (m + 1) x y 1
        rw [evalGenG_def, evalGenG_def, map_sum]; exact Finset.sum_congr rfl fun f _ ↦ by simp
  simp only [map_mul, map_add, map_sub, PowerSeries.map_C, map_expNegMulLambertWNeg, hmapG] at hmap
  simpa [φ] using hmap

/-! ### 4. Compiling Counterexamples to the Un-Repaired `e^X` Prefactor -/

/-- At `(x, y, z) = (2, 3, 1)`, `G_2(2, 3, 1) = 6`. -/
theorem evalGenG_two_at_two_three_one : evalGenG 2 (2 : ℚ) 3 1 = 6 := by rw [evalGenG_two]; norm_num
/-- At `(x, y, z) = (2, 3, 1)`, `G_3(2, 3, 1) = 36`. -/
theorem evalGenG_three_at_two_three_one : evalGenG 3 (2 : ℚ) 3 1 = 36 := by
  rw [evalGenG_three]; norm_num
/-- At `(x, y, z) = (2, 3, 1)`, `G_4(2, 3, 1) = 282`. -/
theorem evalGenG_four_at_two_three_one : evalGenG 4 (2 : ℚ) 3 1 = 282 := by
  have h := sub_mul_evalGenG_eq (by decide : 2 ≤ 4) (2 : ℚ) 3 1 (by norm_num) (by norm_num)
  norm_num at h; linarith

/-- At `(x, y, z) = (2, 3, 1)`, the `[X^3]`-coefficient of the un-repaired `e^X`-prefactored
left-hand side equals `68`. -/
theorem coeff_three_unrepaired_lhs_at_two_three_one :
    PowerSeries.coeff 3
      (PowerSeries.exp ℚ * PowerSeries.C ((3 : ℚ) - 2) * genGEgf (2 : ℚ) 3 1) = 68 := by
  rw [show ((3 : ℚ) - 2) = 1 by norm_num, map_one, mul_one, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      PowerSeries.coeff i (PowerSeries.exp ℚ) * PowerSeries.coeff j (genGEgf (2 : ℚ) 3 1))]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    PowerSeries.coeff_exp, coeff_genGEgf_of_pos (2 : ℚ) 3 1 (by decide : 1 ≤ 3),
    coeff_genGEgf_of_pos (2 : ℚ) 3 1 (by decide : 1 ≤ 2),
    coeff_genGEgf_of_pos (2 : ℚ) 3 1 (by decide : 1 ≤ 1),
    Algebra.algebraMap_self, RingHom.id_apply]
  norm_num [Nat.factorial, evalGenG_two_at_two_three_one, evalGenG_three_at_two_three_one,
    evalGenG_four_at_two_three_one]

/-- At `(x, y, z) = (2, 3, 1)`, the `[X^3]`-coefficient of the Lambert-`W` right-hand side equals
`74`. -/
theorem coeff_three_prop14_rhs_at_two_three_one :
    PowerSeries.coeff 3
      (PowerSeries.C ((2 : ℚ) * 3 * 1 * (2 - 1) / (2 + 1 - 1)) * expNegMulLambertWNeg (3 : ℚ) -
        PowerSeries.C ((2 : ℚ) * 3 * 1 * (3 - 1) / (3 + 1 - 1)) * expNegMulLambertWNeg (2 : ℚ) +
        PowerSeries.C ((2 : ℚ) * 3 * 1 ^ 2 * (3 - 2) / ((2 + 1 - 1) * (3 + 1 - 1))) *
          expNegMulLambertWNeg ((2 : ℚ) + 3 + 1 - 1)) = 74 := by
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul,
    coeff_expNegMulLambertWNeg_of_pos _ (by decide : 1 ≤ 3),
    Algebra.algebraMap_self, RingHom.id_apply]
  norm_num [Nat.factorial]

/-- Counterexample at `(x, y, z) = (2, 3, 1)` (`x + z - 1 ≠ 0`, `y + z - 1 ≠ 0`, `y - x ≠ 0`)
refuting the un-repaired `e^X` prefactor on the left-hand side of the EGF for `G_{n+1}`. -/
theorem unrepaired_prop14_false_at_two_three_one :
    PowerSeries.exp ℚ * PowerSeries.C ((3 : ℚ) - 2) * genGEgf (2 : ℚ) 3 1 ≠
      PowerSeries.C ((2 : ℚ) * 3 * 1 * (2 - 1) / (2 + 1 - 1)) * expNegMulLambertWNeg (3 : ℚ) -
        PowerSeries.C ((2 : ℚ) * 3 * 1 * (3 - 1) / (3 + 1 - 1)) * expNegMulLambertWNeg (2 : ℚ) +
        PowerSeries.C ((2 : ℚ) * 3 * 1 ^ 2 * (3 - 2) / ((2 + 1 - 1) * (3 + 1 - 1))) *
          expNegMulLambertWNeg ((2 : ℚ) + 3 + 1 - 1) := by
  intro heq; have hc := congrArg (PowerSeries.coeff 3) heq
  rw [coeff_three_unrepaired_lhs_at_two_three_one, coeff_three_prop14_rhs_at_two_three_one] at hc
  norm_num at hc

/-- Packaged rational counterexample witnessing non-degenerate parameters `x, y, z : ℚ` with
`x + z - 1 ≠ 0`, `y + z - 1 ≠ 0`, and `y - x ≠ 0` at which the un-repaired `e^X` identity fails. -/
theorem exists_unrepaired_prop14_counterexample :
    ∃ x y z : ℚ, x + z - 1 ≠ 0 ∧ y + z - 1 ≠ 0 ∧ y - x ≠ 0 ∧
      PowerSeries.exp ℚ * PowerSeries.C (y - x) * genGEgf x y z ≠
        PowerSeries.C (x * y * z * (x - 1) / (x + z - 1)) * expNegMulLambertWNeg y -
          PowerSeries.C (x * y * z * (y - 1) / (y + z - 1)) * expNegMulLambertWNeg x +
          PowerSeries.C (x * y * z ^ 2 * (y - x) / ((x + z - 1) * (y + z - 1))) *
            expNegMulLambertWNeg (x + y + z - 1) :=
  ⟨2, 3, 1, by norm_num, by norm_num, by norm_num, unrepaired_prop14_false_at_two_three_one⟩

/-- Formal rational-function refutation in `TrivarRatFunc⟦X⟧ = ℚ(x, y, z)⟦X⟧` of the un-repaired
`e^X` prefactor on the left-hand side of the exponential generating series for `G_{n+1}`. -/
theorem unrepaired_prop14_ratFunc_false :
    PowerSeries.exp TrivarRatFunc * PowerSeries.C (ratY - ratX) * genGEgf ratX ratY ratZ ≠
      PowerSeries.C (ratX * ratY * ratZ * (ratX - 1) / (ratX + ratZ - 1)) *
          expNegMulLambertWNeg ratY -
        PowerSeries.C (ratX * ratY * ratZ * (ratY - 1) / (ratY + ratZ - 1)) *
          expNegMulLambertWNeg ratX +
        PowerSeries.C (ratX * ratY * ratZ ^ 2 * (ratY - ratX) /
            ((ratX + ratZ - 1) * (ratY + ratZ - 1))) *
          expNegMulLambertWNeg (ratX + ratY + ratZ - 1) := by
  intro heq
  have hdiff : (PowerSeries.exp TrivarRatFunc - expNegMulLambertWNeg (1 : TrivarRatFunc)) *
      (PowerSeries.C (ratY - ratX) * genGEgf ratX ratY ratZ) = 0 := by
    rw [sub_mul, ← mul_assoc, ← mul_assoc, heq, expNegMulLambertWNeg_one_mul_genGEgf_ratFunc,
      sub_self]
  have hc3 := congrArg (PowerSeries.coeff 3) hdiff
  rw [map_zero, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      PowerSeries.coeff i (PowerSeries.exp TrivarRatFunc - expNegMulLambertWNeg 1) *
        PowerSeries.coeff j (PowerSeries.C (ratY - ratX) * genGEgf ratX ratY ratZ))] at hc3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    PowerSeries.coeff_C_mul, coeff_genGEgf_of_pos ratX ratY ratZ (by decide : 1 ≤ 1)] at hc3
  simp only [map_sub, PowerSeries.coeff_exp, PowerSeries.coeff_zero_eq_constantCoeff,
    constantCoeff_expNegMulLambertWNeg,
    coeff_expNegMulLambertWNeg_of_pos (1 : TrivarRatFunc) (by decide : 1 ≤ 1),
    coeff_expNegMulLambertWNeg_of_pos (1 : TrivarRatFunc) (by decide : 1 ≤ 2)] at hc3
  rw [show (1 + 1 : ℕ) = 2 from rfl, evalGenG_two] at hc3
  norm_num [Nat.factorial] at hc3
  have hprod : (ratY - ratX) * (ratX * ratY * ratZ) = 0 := by
    rcases hc3 with h | (h | h) | h <;> simp [h]
  have hpoly : ((MvPolynomial.X 1 - MvPolynomial.X 0) *
      (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) : MvPolynomial (Fin 3) ℚ) = 0 :=
    IsFractionRing.injective (MvPolynomial (Fin 3) ℚ) TrivarRatFunc
      (by simpa [ratX_def, ratY_def, ratZ_def] using hprod)
  have hev := congrArg (MvPolynomial.eval ![(1 : ℚ), 2, 1]) hpoly; norm_num at hev

end Papers.arxiv_2012_06358

end
