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

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2012_06358.AbelLambert
public import Papers.arxiv_2012_06358.Defs
public import Papers.arxiv_2012_06358.TreeCutting

import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing

/-!
# First Generating Function $F_n(x, y, z)$ and Caraceni's Symmetry

This module formalizes under standard Lean axioms the closed-form computation of the first
trivariate generating function
$F_n(x, y, z) = \sum_{t \in \mathfrak{C}_n} x^{\deg_1(t)} y^{\deg_2(t)} z^{|L_1(t)|}$ and the
resulting distributional symmetry of $(\deg_1(T_n), |L_1(T_n)|, \deg_2(T_n))$ for a uniform random
Cayley tree $T_n$:

1. **Univariate formula $F_n(x)$ and Angel--Martin's $y = 1$ specialization $F_n(x, 1, z)$**:
   Moon-multinomial derivation of $F_n(x) = x (n - 1 + x)^{n - 2}$ (`evalGenFUnivar_eq` and field
   `zpow` extension `evalGenFUnivar_zpow`) and inductive max-label tree-cutting proof of
   $F_n(x, 1, z) = x z (x + z + n - 2)^{n - 2}$ (`evalGenF_y_one`).
2. **Closed form of $F_n(x, y, z)$**: vertex-`2` tree-cutting decomposition combined with Abel's
   binomial variants over `FractionRing (MvPolynomial (Fin 3) ℤ)` yielding both the universal
   `CommRing` cleared-denominator identity `mul_evalGenF_eq` and the exact field rational formula
   `evalGenF_eq` for $n \ge 3$ whenever $z + y - 1 \ne 0$, together with the `zpow` boundary cases
   $(y = 1, n = 2)$ and $(y = z = 1, n = 1)$.
3. **Caraceni's distributional symmetry**: $(y, z)$-symmetry `evalGenF_swap` and `genF_swap`,
   exact equality of joint fiber cardinalities `card_filter_cayleyTree_deg_greedyPath_eq`, and
   equality of laws `map_uniform_cayleyTree_deg_greedyPath_eq` and
   `identDistrib_cayleyTree_deg_greedyPath` under the uniform measure on `CayleyTree n`.

## Main declarations

- `Papers.arxiv_2012_06358.evalGenFUnivar_eq`,
  `Papers.arxiv_2012_06358.evalGenFUnivar_zpow`,
  `Papers.arxiv_2012_06358.evalGenF_y_one`,
  `Papers.arxiv_2012_06358.mul_evalGenF_eq`,
  `Papers.arxiv_2012_06358.evalGenF_eq`,
  `Papers.arxiv_2012_06358.evalGenF_two_y_one_eq_zpow`,
  `Papers.arxiv_2012_06358.evalGenF_one_one_one_eq_zpow`
- `Papers.arxiv_2012_06358.evalGenF_swap`, `Papers.arxiv_2012_06358.genF_swap`,
  `Papers.arxiv_2012_06358.card_filter_cayleyTree_deg_greedyPath_eq`,
  `Papers.arxiv_2012_06358.map_uniform_cayleyTree_deg_greedyPath_eq`,
  `Papers.arxiv_2012_06358.identDistrib_cayleyTree_deg_greedyPath`

## Source correspondence

Source file: `main.tex`

- Section 3 (`computation of fn`, `formula fn`, `prop computation of fn`): `evalGenFUnivar_eq`,
  `evalGenFUnivar_zpow`, `evalGenF_y_one`, `mul_evalGenF_eq`, `evalGenF_eq`,
  `evalGenF_two_y_one_eq_zpow`, `evalGenF_one_one_one_eq_zpow`.
- Section 3 (`coro`): `evalGenF_swap`, `genF_swap`, `card_filter_cayleyTree_deg_greedyPath_eq`,
  `map_uniform_cayleyTree_deg_greedyPath_eq`, `identDistrib_cayleyTree_deg_greedyPath`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_06358

/-! ### 1. Univariate Formula $F_n(x)$ and Angel--Martin's $y = 1$ Formula $F_n(x, 1, z)$ -/

/-- Closed form of the univariate Cayley-tree degree generating function: for `2 ≤ n` and any
commutative ring `R`, `F_n(x) = x * ((n : R) - 1 + x) ^ (n - 2)`. -/
theorem evalGenFUnivar_eq {n : ℕ} (hn : 2 ≤ n) {R : Type*} [CommRing R] (x : R) :
    evalGenFUnivar n x = x * ((n : R) - 1 + x) ^ (n - 2) := by
  classical
  let V := ↥(vertexSet n)
  have hcardV : Fintype.card V = n := by rw [Fintype.card_coe, card_vertexSet]
  have hV2 : 2 ≤ Fintype.card V := by omega
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let v₁ : V := ⟨1, one_mem_vertexSet (by omega)⟩
  let Anti := ↥(Finset.piAntidiag (Finset.univ : Finset V) (n - 2))
  let degMap : CayleyTree n → Anti := fun t ↦
    ⟨fun v ↦ (t.1.neighborSet v).ncard - 1, Finset.mem_piAntidiag.mpr
      ⟨t.2.sum_ncard_neighborSet_sub_one.trans (by rw [hcardV]), fun v _ ↦ Finset.mem_univ v⟩⟩
  have hfib_card : ∀ f : Anti,
      Fintype.card {t : CayleyTree n // degMap t = f} =
        Nat.multinomial Finset.univ f.1 := fun f ↦ by
    have heq : {t : CayleyTree n // degMap t = f} ≃
        {T : SimpleGraph V // T.IsTree ∧ ∀ v : V, (T.neighborSet v).ncard = f.1 v + 1} :=
      { toFun := fun ⟨t, ht⟩ ↦ ⟨t.1, t.2, fun v ↦ by
          have hv : (t.1.neighborSet v).ncard - 1 = f.1 v := congrFun (congrArg Subtype.val ht) v
          have := t.2.pos_ncard_neighborSet v; omega⟩
        invFun := fun ⟨T, hT, hf⟩ ↦ ⟨⟨T, hT⟩, Subtype.ext <| funext fun v ↦ by
          dsimp only [degMap]; rw [hf v]; rfl⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    rw [← Nat.card_eq_fintype_card, Nat.card_congr heq,
      SimpleGraph.natCard_isTree_ncard_neighborSet_eq_succ hV2 f.1, hcardV,
      ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_piAntidiag.mp f.2).1).elim]
  rw [evalGenFUnivar_def, ← Equiv.sum_comp (Equiv.sigmaFiberEquiv degMap), Fintype.sum_sigma]
  have hterm : ∀ f : Anti,
      (∑ t : {t : CayleyTree n // degMap t = f}, x ^ treeDeg t.1 1) =
        (Nat.multinomial Finset.univ f.1 : R) * (x * x ^ f.1 v₁) := fun f ↦ by
    have hdeg1 : ∀ t : {t : CayleyTree n // degMap t = f}, treeDeg t.1 1 = f.1 v₁ + 1 :=
      fun ⟨t, ht⟩ ↦ by
        rw [treeDeg_of_mem t v₁.2]
        have hv : (t.1.neighborSet v₁).ncard - 1 = f.1 v₁ := congrFun (congrArg Subtype.val ht) v₁
        have hp : 0 < (t.1.neighborSet v₁).ncard := t.2.pos_ncard_neighborSet v₁
        change (t.1.neighborSet v₁).ncard = f.1 v₁ + 1; omega
    have hconst : (∑ t : {t : CayleyTree n // degMap t = f}, x ^ treeDeg t.1 1) =
        ∑ _t : {t : CayleyTree n // degMap t = f}, (x * x ^ f.1 v₁) :=
      Finset.sum_congr rfl fun t _ ↦ by rw [hdeg1 t, pow_succ']
    rw [hconst, Finset.sum_const, Finset.card_univ, hfib_card f, nsmul_eq_mul]
  have hsum_hterm : (∑ f : Anti,
      ∑ t : {t : CayleyTree n // degMap t = f},
        x ^ treeDeg (Equiv.sigmaFiberEquiv degMap ⟨f, t⟩) 1) =
      ∑ f : Anti, (Nat.multinomial Finset.univ f.1 : R) * (x * x ^ f.1 v₁) :=
    Finset.sum_congr rfl fun f _ ↦ hterm f
  rw [hsum_hterm]
  have hfactor : (∑ f : Anti, (Nat.multinomial Finset.univ f.1 : R) * (x * x ^ f.1 v₁)) =
      x * ∑ f ∈ Finset.piAntidiag (Finset.univ : Finset V) (n - 2),
        (Nat.multinomial Finset.univ f : R) *
          ∏ v ∈ (Finset.univ : Finset V), (if v = v₁ then x else 1) ^ f v := by
    rw [Finset.sum_coe_sort (Finset.piAntidiag (Finset.univ : Finset V) (n - 2))
      (fun f ↦ (Nat.multinomial Finset.univ f : R) * (x * x ^ f v₁)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hprod : (∏ v ∈ (Finset.univ : Finset V), (if v = v₁ then x else 1) ^ f v) = x ^ f v₁ := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₁),
        ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      have h1 : (∏ v ∈ Finset.univ.erase v₁, (if v = v₁ then x else 1) ^ f v) = 1 :=
        Finset.prod_eq_one fun v hv ↦ by
          rw [ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_erase.mp hv).1 h).elim, one_pow]
      rw [h1, mul_one]
    rw [hprod]; ring
  rw [hfactor, ← Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset V)
    (fun v : V ↦ if v = v₁ then x else (1 : R)) (n - 2)]
  have hsum_base : (∑ v ∈ (Finset.univ : Finset V), (if v = v₁ then x else (1 : R))) =
      (n : R) - 1 + x := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₁),
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    have h1 : (∑ v ∈ Finset.univ.erase v₁, (if v = v₁ then x else (1 : R))) =
        ∑ _v ∈ Finset.univ.erase v₁, (1 : R) :=
      Finset.sum_congr rfl fun v hv ↦
        ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_erase.mp hv).1 h).elim
    rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v₁),
      Finset.card_univ, hcardV, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega), Nat.cast_one]; ring
  rw [hsum_base]

/-- Field `zpow` extension of `F_n(x)`: for every `1 ≤ n` and `x ≠ 0` in a field `F`,
`F_n(x) = x * ((n : F) - 1 + x) ^ ((n : ℤ) - 2)` (including `n = 1` via `x * x⁻¹ = 1`). -/
theorem evalGenFUnivar_zpow {n : ℕ} (hn : 1 ≤ n) {F : Type*} [Field F] {x : F} (hx : x ≠ 0) :
    evalGenFUnivar n x = x * ((n : F) - 1 + x) ^ ((n : ℤ) - 2) := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · rw [evalGenFUnivar_one_vertex, Nat.cast_one, sub_self, zero_add,
      show ((1 : ℕ) : ℤ) - 2 = -1 by omega, zpow_neg_one, mul_inv_cancel₀ hx]
  · rw [evalGenFUnivar_eq hgt x, show (n : ℤ) - 2 = ((n - 2 : ℕ) : ℤ) by omega, zpow_natCast]

private lemma evalGenF_y_one_recurrence {n : ℕ} (hn : 2 ≤ n) {R : Type*} [CommRing R]
    (x z : R) :
    evalGenF n x 1 z = x * z * ((n - 1 : ℕ) : R) ^ (n - 3) +
      ∑ a ∈ Finset.Icc 2 (n - 1),
        ((n - 2).choose (a - 1) : R) * ((n - a : ℕ) : R) ^ (n - a - 2) *
          (x + z + ((a - 2 : ℕ) : R)) * evalGenF a x 1 z := by
  have h1mem : 1 ∈ vertexSet n := one_mem_vertexSet (by omega)
  have hnmem : n ∈ vertexSet n := self_mem_vertexSet (by omega)
  have h1ne : 1 ≠ n := by omega
  have hsum : evalGenF n x 1 z =
      ∑ P : CutPartition (vertexSet n) 1 n,
        ∑ t₁ : CayleyTreeOn P.left, ∑ t₂ : CayleyTreeOn P.right, ∑ u : P.left,
          x ^ treeDeg (glueCutTree P t₁ t₂ u) 1 *
            z ^ (greedyPath (glueCutTree P t₁ t₂ u) 1).card := by
    rw [evalGenF_def, ← Equiv.sum_comp (cutTreeEquiv h1mem hnmem h1ne), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
    exact Finset.sum_congr rfl fun u _ ↦ by simp [cutTreeEquiv_apply]
  have hP1 : ∀ (P : CutPartition (vertexSet n) 1 n), P.left.card = 1 →
      (∑ t₁ : CayleyTreeOn P.left, ∑ t₂ : CayleyTreeOn P.right, ∑ u : P.left,
        x ^ treeDeg (glueCutTree P t₁ t₂ u) 1 *
          z ^ (greedyPath (glueCutTree P t₁ t₂ u) 1).card) =
        x * z * ((n - 1 : ℕ) : R) ^ (n - 3) := by
    intro P hcard1
    have hcardR : P.right.card = n - 1 := by
      have htot := P.card_left_add_card_right; rw [card_vertexSet, hcard1] at htot; omega
    have hterm : ∀ (t₁ : CayleyTreeOn P.left) (t₂ : CayleyTreeOn P.right) (u : P.left),
        x ^ treeDeg (glueCutTree P t₁ t₂ u) 1 *
          z ^ (greedyPath (glueCutTree P t₁ t₂ u) 1).card = x * z := fun t₁ t₂ u ↦ by
      obtain ⟨hd, hg, -⟩ := glueCutTree_max_card_one_stats hn P hcard1 t₁ t₂ u
      rw [hd, hg, pow_one, pow_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hcard1, one_smul,
      card_cayleyTreeOn P.right_nonempty, card_cayleyTreeOn P.left_nonempty, hcard1, hcardR,
      nsmul_eq_mul, Nat.cast_pow, show n - 1 - 2 = n - 3 by omega]; ring
  have hP2 : ∀ {a : ℕ} (ha : a ∈ Finset.Icc 2 (n - 1))
      (P : CutPartition (vertexSet n) 1 n) (hcard : P.left.card = a),
      (∑ t₁ : CayleyTreeOn P.left, ∑ t₂ : CayleyTreeOn P.right, ∑ u : P.left,
        x ^ treeDeg (glueCutTree P t₁ t₂ u) 1 *
          z ^ (greedyPath (glueCutTree P t₁ t₂ u) 1).card) =
        ((n - a : ℕ) : R) ^ (n - a - 2) * (x + z + ((a - 2 : ℕ) : R)) * evalGenF a x 1 z := by
    intro a ha P hcard; classical
    obtain ⟨ha2, _⟩ := Finset.mem_Icc.mp ha
    have hcard_ge2 : 2 ≤ P.left.card := by omega
    have hcardR : P.right.card = n - a := by
      have htot := P.card_left_add_card_right; rw [card_vertexSet, hcard] at htot; omega
    have hu_sum : ∀ (t₁ : CayleyTreeOn P.left) (t₂ : CayleyTreeOn P.right),
        (∑ u : P.left,
          x ^ treeDeg (glueCutTree P t₁ t₂ u) 1 *
            z ^ (greedyPath (glueCutTree P t₁ t₂ u) 1).card) =
        (x + z + ((a - 2 : ℕ) : R)) * (x ^ treeDeg t₁ 1 * z ^ (greedyPath t₁ 1).card) := by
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
      obtain ⟨hd1, hg1, -⟩ := glueCutTree_max_attach_one_stats hn P hcard_ge2 t₁ t₂
      obtain ⟨hdS, hgS, -⟩ := glueCutTree_max_attach_last_stats hn P hcard_ge2 t₁ t₂
      have hother : (∑ u ∈ (Finset.univ.erase v₁).erase vStar,
          x ^ treeDeg (glueCutTree P t₁ t₂ u) 1 *
            z ^ (greedyPath (glueCutTree P t₁ t₂ u) 1).card) =
          ((a - 2 : ℕ) : R) * (x ^ treeDeg t₁ 1 * z ^ (greedyPath t₁ 1).card) := by
        have hcongr : (∑ u ∈ (Finset.univ.erase v₁).erase vStar,
            x ^ treeDeg (glueCutTree P t₁ t₂ u) 1 *
              z ^ (greedyPath (glueCutTree P t₁ t₂ u) 1).card) =
            ∑ _u ∈ (Finset.univ.erase v₁).erase vStar,
              (x ^ treeDeg t₁ 1 * z ^ (greedyPath t₁ 1).card) :=
          Finset.sum_congr rfl fun u hu ↦ by
            obtain ⟨huS, hu1'⟩ := Finset.mem_erase.mp hu
            obtain ⟨hdu, hgu, -⟩ := glueCutTree_max_attach_other_stats hn P hcard_ge2 t₁ t₂ u
              (Finset.mem_erase.mp hu1').1 huS
            rw [hdu, hgu]
        have hcard_er : ((Finset.univ.erase v₁).erase vStar).card = a - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_v.symm, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_coe, hcard]
          omega
        rw [hcongr, Finset.sum_const, hcard_er, nsmul_eq_mul]
      rw [hd1, hg1, hdS, hgS, hother, pow_succ, pow_succ]; ring
    simp_rw [hu_sum, Finset.sum_const, Finset.card_univ, card_cayleyTreeOn P.right_nonempty,
      hcardR, nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum]
    let φ := finsetOrderIsoVertexSet P.left
    have hφ1 : (φ ⟨1, P.root_mem⟩).1 = 1 := finsetOrderIsoVertexSet_min fun w ↦
      Subtype.mk_le_mk.mpr (mem_vertexSet_iff.mp (P.left_subset w.2)).1
    have hsum_t₁ : (∑ t₁ : CayleyTreeOn P.left, x ^ treeDeg t₁ 1 * z ^ (greedyPath t₁ 1).card) =
        evalGenF a x 1 z := by
      have heq_a : (∑ t₁ : CayleyTreeOn P.left, x ^ treeDeg t₁ 1 * z ^ (greedyPath t₁ 1).card) =
          evalGenF P.left.card x 1 z := by
        rw [evalGenF_def, ← Equiv.sum_comp (mapCayleyTreeOn φ.toEquiv)]
        refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
        have hd : treeDeg (mapCayleyTreeOn φ.toEquiv t₁) 1 = treeDeg t₁ 1 := by
          simpa [hφ1] using treeDeg_mapCayleyTreeOn φ.toEquiv t₁ ⟨1, P.root_mem⟩
        have hg : (greedyPath (mapCayleyTreeOn φ.toEquiv t₁) 1).card =
            (greedyPath t₁ 1).card := by
          simpa [hφ1] using card_greedyPath_mapCayleyTreeOn φ t₁ ⟨1, P.root_mem⟩
        rw [hd, hg, one_pow, mul_one]
      rw [heq_a, hcard]
    rw [hsum_t₁]; ring
  rw [hsum, sum_cutPartition_by_card, card_vertexSet]
  have hicc : Finset.Icc 1 (n - 1) = insert 1 (Finset.Icc 2 (n - 1)) := by
    ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hicc, Finset.sum_insert (by simp)]
  congr 1
  · have hc1 : (∑ P : {P : CutPartition (vertexSet n) 1 n // P.left.card = 1},
        ∑ t₁ : CayleyTreeOn P.1.left, ∑ t₂ : CayleyTreeOn P.1.right, ∑ u : P.1.left,
          x ^ treeDeg (glueCutTree P.1 t₁ t₂ u) 1 *
            z ^ (greedyPath (glueCutTree P.1 t₁ t₂ u) 1).card) =
        ∑ _P : {P : CutPartition (vertexSet n) 1 n // P.left.card = 1},
          (x * z * ((n - 1 : ℕ) : R) ^ (n - 3)) :=
      Finset.sum_congr rfl fun P _ ↦ hP1 P.1 P.2
    rw [hc1, Finset.sum_const, Finset.card_univ,
      card_cutPartition_left_card_eq h1mem hnmem h1ne le_rfl]; simp
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    obtain ⟨ha2, _⟩ := Finset.mem_Icc.mp ha
    have hca : (∑ P : {P : CutPartition (vertexSet n) 1 n // P.left.card = a},
        ∑ t₁ : CayleyTreeOn P.1.left, ∑ t₂ : CayleyTreeOn P.1.right, ∑ u : P.1.left,
          x ^ treeDeg (glueCutTree P.1 t₁ t₂ u) 1 *
            z ^ (greedyPath (glueCutTree P.1 t₁ t₂ u) 1).card) =
        ∑ _P : {P : CutPartition (vertexSet n) 1 n // P.left.card = a},
          (((n - a : ℕ) : R) ^ (n - a - 2) * (x + z + ((a - 2 : ℕ) : R)) * evalGenF a x 1 z) :=
      Finset.sum_congr rfl fun P _ ↦ hP2 ha P.1 P.2
    rw [hca, Finset.sum_const, Finset.card_univ,
      card_cutPartition_left_card_eq h1mem hnmem h1ne (by omega), card_vertexSet, nsmul_eq_mul]
    ring

/-- **Angel--Martin's $y = 1$ specialization of $F_n$**: for every `2 ≤ n` and elements `x, z` of
any commutative ring `R`, `F_n(x, 1, z) = x * z * (x + z + (n : R) - 2) ^ (n - 2)`. -/
theorem evalGenF_y_one {n : ℕ} (hn : 2 ≤ n) {R : Type*} [CommRing R] (x z : R) :
    evalGenF n x 1 z = x * z * (x + z + (n : R) - 2) ^ (n - 2) := by
  let Pz := MvPolynomial (Fin 2) ℤ
  let K := FractionRing Pz
  let ι : Pz →+* K := algebraMap Pz K
  have hinj : Function.Injective ι := IsFractionRing.injective Pz K
  let X₀ : Pz := MvPolynomial.X 0; let Z₀ : Pz := MvPolynomial.X 1
  have hind : ∀ m : ℕ, 2 ≤ m →
      evalGenF m (ι X₀) 1 (ι Z₀) =
        ι X₀ * ι Z₀ * (ι X₀ + ι Z₀ + (m : K) - 2) ^ (m - 2) := by
    intro m hm
    induction m using Nat.strongRecOn with
    | ind m ih =>
      rcases eq_or_lt_of_le hm with rfl | hgt
      · rw [evalGenF_y_one_recurrence le_rfl (ι X₀) (ι Z₀)]; simp
      · rw [evalGenF_y_one_recurrence (by omega) (ι X₀) (ι Z₀)]
        have hstep : (∑ a ∈ Finset.Icc 2 (m - 1),
            ((m - 2).choose (a - 1) : K) * ((m - a : ℕ) : K) ^ (m - a - 2) *
              (ι X₀ + ι Z₀ + ((a - 2 : ℕ) : K)) * evalGenF a (ι X₀) 1 (ι Z₀)) =
            ι X₀ * ι Z₀ * ∑ k ∈ Finset.Icc 1 (m - 2),
              ((m - 2).choose k : K) * ((ι X₀ + ι Z₀ - 1) + k) ^ k *
                (((m - 2 : ℕ) : K) - k + 1) ^ (((m - 2 : ℕ) : ℤ) - k - 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun a _ ↦ a - 1)
            (fun a ha ↦ by
              obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp ha
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (fun a₁ ha₁ a₂ ha₂ heq ↦ by
              have := (Finset.mem_Icc.mp ha₁).1; have := (Finset.mem_Icc.mp ha₂).1; omega)
            (fun k hk ↦ ⟨k + 1, by
              obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
            (fun a ha ↦ ?_)
          obtain ⟨ha2, ham⟩ := Finset.mem_Icc.mp ha
          rw [ih a (by omega) ha2]
          have hbase1 :
              ι X₀ + ι Z₀ + ((a - 2 : ℕ) : K) = (ι X₀ + ι Z₀ - 1) + ((a - 1 : ℕ) : K) := by
            rw [Nat.cast_sub ha2, Nat.cast_sub (by omega : 1 ≤ a)]; ring
          have hbase2 : ι X₀ + ι Z₀ + (a : K) - 2 = (ι X₀ + ι Z₀ - 1) + ((a - 1 : ℕ) : K) := by
            rw [Nat.cast_sub (by omega : 1 ≤ a)]; ring
          have hpow : (ι X₀ + ι Z₀ - 1 + ((a - 1 : ℕ) : K)) ^ (a - 1) =
              (ι X₀ + ι Z₀ - 1 + ((a - 1 : ℕ) : K)) *
                (ι X₀ + ι Z₀ - 1 + ((a - 1 : ℕ) : K)) ^ (a - 2) := by
            rw [show a - 1 = a - 2 + 1 by omega, pow_succ']
          rw [hbase1, hbase2, hpow]
          rcases eq_or_lt_of_le ham with rfl | hlt
          · have hma : m - (m - 1) = 1 := by omega
            have hexp : (((m - 2 : ℕ) : ℤ) - ((m - 1 - 1 : ℕ) : ℤ) - 1) = -1 := by omega
            have hb3 : (((m - 2 : ℕ) : K) - ((m - 1 - 1 : ℕ) : K) + 1) = 1 := by
              rw [show m - 1 - 1 = m - 2 by omega]; ring
            rw [hma, Nat.cast_one, one_pow, hexp, hb3, zpow_neg_one, inv_one]; ring
          · have hexp : (((m - 2 : ℕ) : ℤ) - ((a - 1 : ℕ) : ℤ) - 1) =
                ((m - a - 2 : ℕ) : ℤ) := by omega
            have hb3 : (((m - 2 : ℕ) : K) - ((a - 1 : ℕ) : K) + 1) = ((m - a : ℕ) : K) := by
              rw [Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_sub (by omega : 1 ≤ a),
                Nat.cast_sub (by omega : a ≤ m)]; ring
            rw [hexp, hb3, zpow_natCast]; ring
        rw [hstep]
        have habel := abel_variant_two (m - 2) (ι X₀ + ι Z₀ - 1) (one_ne_zero : (1 : K) ≠ 0)
        have hrange : Finset.range (m - 2 + 1) = insert 0 (Finset.Icc 1 (m - 2)) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hrange, Finset.sum_insert (by simp), div_one] at habel
        have h0_term : (((m - 2).choose 0 : K) * (ι X₀ + ι Z₀ - 1 + ((0 : ℕ) : K)) ^ 0 *
            (((m - 2 : ℕ) : K) - ((0 : ℕ) : K) + 1) ^ (((m - 2 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - 1)) =
            ((m - 1 : ℕ) : K) ^ (m - 3) := by
          have hb : ((m - 2 : ℕ) : K) - 0 + 1 = ((m - 1 : ℕ) : K) := by
            rw [Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_sub (by omega : 1 ≤ m)]; ring
          have hexp : (((m - 2 : ℕ) : ℤ) - 0 - 1) = ((m - 3 : ℕ) : ℤ) := by omega
          simp only [Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, pow_zero, mul_one,
            one_mul, hb, hexp, zpow_natCast]
        rw [h0_term] at habel
        have hsum_eq : (∑ k ∈ Finset.Icc 1 (m - 2),
            ((m - 2).choose k : K) * ((ι X₀ + ι Z₀ - 1) + k) ^ k *
              (((m - 2 : ℕ) : K) - k + 1) ^ (((m - 2 : ℕ) : ℤ) - k - 1)) =
            (ι X₀ + ι Z₀ - 1 + 1 + ((m - 2 : ℕ) : K)) ^ (m - 2) - ((m - 1 : ℕ) : K) ^ (m - 3) :=
          eq_sub_of_add_eq' habel
        rw [hsum_eq]
        have htot : ι X₀ + ι Z₀ - 1 + 1 + ((m - 2 : ℕ) : K) = ι X₀ + ι Z₀ + (m : K) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ m)]; ring
        rw [htot]; ring
  have hpoly_map : ι (evalGenF n X₀ 1 Z₀) =
      ι (X₀ * Z₀ * (X₀ + Z₀ + (n : Pz) - 2) ^ (n - 2)) := by
    have hlhs : ι (evalGenF n X₀ 1 Z₀) = evalGenF n (ι X₀) 1 (ι Z₀) := by
      simp [evalGenF_def]
    rw [hlhs, hind n hn]; simp [map_ofNat]
  have hpoly : evalGenF n X₀ 1 Z₀ = X₀ * Z₀ * (X₀ + Z₀ + (n : Pz) - 2) ^ (n - 2) := hinj hpoly_map
  let φ : Pz →+* R := (MvPolynomial.aeval (R := ℤ) ![x, z]).toRingHom
  have hev := congrArg φ hpoly
  have hlhs : φ (evalGenF n X₀ 1 Z₀) = evalGenF n x 1 z := by
    change MvPolynomial.aeval ![x, z] (evalGenF n X₀ 1 Z₀) = evalGenF n x 1 z
    rw [evalGenF_def, evalGenF_def, map_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by simp [X₀, Z₀]
  have hrhs : φ (X₀ * Z₀ * (X₀ + Z₀ + (n : Pz) - 2) ^ (n - 2)) =
      x * z * (x + z + (n : R) - 2) ^ (n - 2) := by
    change MvPolynomial.aeval ![x, z] (X₀ * Z₀ * (X₀ + Z₀ + (n : Pz) - 2) ^ (n - 2)) = _
    simp [X₀, Z₀]
  exact hlhs.symm.trans (hev.trans hrhs)

/-! ### 2. Closed-Form Formula for $F_n(x, y, z)$ -/

private lemma evalGenF_one_vertex {R : Type*} [CommRing R] (x y z : R) :
    evalGenF 1 x y z = 1 := by
  have h1 : 1 ∈ vertexSet 1 := one_mem_vertexSet le_rfl
  rw [evalGenF_def]
  have hsum : (∑ t : CayleyTree 1, x ^ treeDeg t 1 * y ^ treeDeg t 2 * z ^ (greedyPath t 1).card) =
      ∑ _t : CayleyTree 1, (1 : R) := Finset.sum_congr rfl fun t _ ↦ by
    have hd1 : treeDeg t 1 = 0 := by
      rw [treeDeg_of_mem t h1]
      have hempty : t.1.neighborSet ⟨1, h1⟩ = ∅ := by
        ext w; simp only [SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
        intro hadj; have hw := mem_vertexSet_iff.mp w.2
        exact hadj.ne (Subtype.ext (by omega : 1 = w.1))
      rw [hempty, Set.ncard_empty]
    have hd2 : treeDeg t 2 = 0 := treeDeg_of_notMem t (by simp)
    have hg1 : (greedyPath t 1).card = 0 := by
      have hc := card_greedyPath_coe t ⟨1, h1⟩; dsimp only at hc
      have hnil : greedyPathList t ⟨1, h1⟩ = [] :=
        greedyPathList_eq_nil_iff.mpr fun w _ ↦
          Subtype.mk_le_mk.mpr (by have := (mem_vertexSet_iff.mp w.2).2; omega)
      rw [hc, hnil, List.length_nil]
    rw [hd1, hd2, hg1, pow_zero, pow_zero, pow_zero, mul_one, mul_one]
  rw [hsum, Finset.sum_const, Finset.card_univ, card_cayleyTree le_rfl]; simp

private lemma evalGenF_two_vertices {R : Type*} [CommRing R] (x y z : R) :
    evalGenF 2 x y z = x * y * z := by
  have h1 : 1 ∈ vertexSet 2 := one_mem_vertexSet (by omega)
  have h2 : 2 ∈ vertexSet 2 := self_mem_vertexSet (by omega)
  have h12 : 1 ≠ 2 := by omega
  rw [evalGenF_def, ← Equiv.sum_comp (cutTreeEquiv h1 h2 h12), Fintype.sum_sigma]
  have hP_uniq : ∀ P : CutPartition (vertexSet 2) 1 2, P.left.card = 1 ∧ P.right.card = 1 :=
    fun P ↦ by
      have hb := P.card_left_bounds; rw [card_vertexSet] at hb
      have htot := P.card_left_add_card_right; rw [card_vertexSet] at htot; omega
  have hsumP : ∀ P : CutPartition (vertexSet 2) 1 2,
      (∑ x_1 : CayleyTreeOn P.left × CayleyTreeOn P.right × P.left,
        x ^ treeDeg (cutTreeEquiv h1 h2 h12 ⟨P, x_1⟩) 1 *
          y ^ treeDeg (cutTreeEquiv h1 h2 h12 ⟨P, x_1⟩) 2 *
          z ^ (greedyPath (cutTreeEquiv h1 h2 h12 ⟨P, x_1⟩) 1).card) = x * y * z := fun P ↦ by
    obtain ⟨hcL, hcR⟩ := hP_uniq P
    rw [Fintype.sum_prod_type]
    have hterm : ∀ (t₁ : CayleyTreeOn P.left) (t₂ : CayleyTreeOn P.right) (u : P.left),
        x ^ treeDeg (glueCutTree P t₁ t₂ u) 1 *
          y ^ treeDeg (glueCutTree P t₁ t₂ u) 2 *
          z ^ (greedyPath (glueCutTree P t₁ t₂ u) 1).card = x * y * z := fun t₁ t₂ u ↦ by
      obtain ⟨hd1, hg1, -⟩ := glueCutTree_max_card_one_stats le_rfl P hcL t₁ t₂ u
      have hd2_0 : treeDeg t₂ 2 = 0 := by
        rw [treeDeg_of_mem t₂ P.target_mem]
        obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcR
        have hb2 : 2 = b := Finset.mem_singleton.mp (by rw [← hb]; exact P.target_mem)
        have hempty : t₂.1.neighborSet ⟨2, P.target_mem⟩ = ∅ := by
          ext w; simp only [SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
          intro hadj
          have hwb : w.1 = b := Finset.mem_singleton.mp (by rw [← hb]; exact w.2)
          exact hadj.ne (Subtype.ext (hb2.trans hwb.symm))
        rw [hempty, Set.ncard_empty]
      rw [hd1, treeDeg_glueCutTree_target P t₁ t₂ u, hd2_0, hg1, pow_one, pow_one, pow_one]
    have hinner : ∀ t₁ : CayleyTreeOn P.left,
        (∑ x_2 : CayleyTreeOn P.right × P.left,
          x ^ treeDeg (cutTreeEquiv h1 h2 h12 ⟨P, t₁, x_2⟩) 1 *
            y ^ treeDeg (cutTreeEquiv h1 h2 h12 ⟨P, t₁, x_2⟩) 2 *
            z ^ (greedyPath (cutTreeEquiv h1 h2 h12 ⟨P, t₁, x_2⟩) 1).card) = x * y * z :=
      fun t₁ ↦ by
        rw [Fintype.sum_prod_type]
        simp_rw [cutTreeEquiv_apply, hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
          hcL, one_smul, card_cayleyTreeOn P.right_nonempty, hcR]; simp
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, card_cayleyTreeOn P.left_nonempty, hcL]
    simp
  simp_rw [hsumP, Finset.sum_const]
  have hcardP : (Finset.univ : Finset (CutPartition (vertexSet 2) 1 2)).card = 1 := by
    rw [Finset.card_univ]
    have hsub : Fintype.card (CutPartition (vertexSet 2) 1 2) =
        Fintype.card {P : CutPartition (vertexSet 2) 1 2 // P.left.card = 1} :=
      Fintype.card_congr ⟨fun P ↦ ⟨P, (hP_uniq P).1⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [hsub, card_cutPartition_left_card_eq h1 h2 h12 le_rfl, card_vertexSet]; rfl
  rw [hcardP, one_smul]

private lemma evalGenF_cut_two_decomp {n : ℕ} (hn : 3 ≤ n) {R : Type*} [CommRing R]
    (x y z : R) :
    evalGenF n x y z =
      x * y * z * ∑ a ∈ Finset.Icc 1 (n - 1),
        ((n - 2).choose (a - 1) : R) * evalGenFUnivar a x * evalGenF (n - a) y 1 z +
      y * ∑ a ∈ Finset.Icc 2 (n - 1),
        ((n - 2).choose (a - 1) : R) * ((a - 1 : ℕ) : R) *
          evalGenF a x 1 z * evalGenFUnivar (n - a) y := by
  classical
  have h1mem : 1 ∈ vertexSet n := one_mem_vertexSet (by omega)
  have h2mem : 2 ∈ vertexSet n := mem_vertexSet_iff.mpr ⟨by omega, by omega⟩
  have h12 : 1 ≠ 2 := by omega
  have hsum : evalGenF n x y z =
      (∑ P : CutPartition (vertexSet n) 1 2,
        ∑ t₁ : CayleyTreeOn P.left, ∑ t₂ : CayleyTreeOn P.right,
          x ^ treeDeg (glueCutTree P t₁ t₂ ⟨1, P.root_mem⟩) 1 *
            y ^ treeDeg (glueCutTree P t₁ t₂ ⟨1, P.root_mem⟩) 2 *
            z ^ (greedyPath (glueCutTree P t₁ t₂ ⟨1, P.root_mem⟩) 1).card) +
      (∑ P : CutPartition (vertexSet n) 1 2,
        ∑ t₁ : CayleyTreeOn P.left, ∑ t₂ : CayleyTreeOn P.right,
          ∑ u ∈ Finset.univ.erase (⟨1, P.root_mem⟩ : P.left),
            x ^ treeDeg (glueCutTree P t₁ t₂ u) 1 *
              y ^ treeDeg (glueCutTree P t₁ t₂ u) 2 *
              z ^ (greedyPath (glueCutTree P t₁ t₂ u) 1).card) := by
    rw [← Finset.sum_add_distrib, evalGenF_def, ← Equiv.sum_comp (cutTreeEquiv h1mem h2mem h12),
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
    rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
    simp_rw [cutTreeEquiv_apply]
    exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨1, P.root_mem⟩ : P.left))).symm
  have hpartA : ∀ {a : ℕ} (_ha : a ∈ Finset.Icc 1 (n - 1))
      (P : CutPartition (vertexSet n) 1 2) (hcard : P.left.card = a),
      (∑ t₁ : CayleyTreeOn P.left, ∑ t₂ : CayleyTreeOn P.right,
        x ^ treeDeg (glueCutTree P t₁ t₂ ⟨1, P.root_mem⟩) 1 *
          y ^ treeDeg (glueCutTree P t₁ t₂ ⟨1, P.root_mem⟩) 2 *
          z ^ (greedyPath (glueCutTree P t₁ t₂ ⟨1, P.root_mem⟩) 1).card) =
        x * y * z * evalGenFUnivar a x * evalGenF (n - a) y 1 z := by
    intro a _ P hcard
    have hcardR : P.right.card = n - a := by
      have htot := P.card_left_add_card_right; rw [card_vertexSet, hcard] at htot; omega
    have htermA : ∀ (t₁ : CayleyTreeOn P.left) (t₂ : CayleyTreeOn P.right),
        x ^ treeDeg (glueCutTree P t₁ t₂ ⟨1, P.root_mem⟩) 1 *
          y ^ treeDeg (glueCutTree P t₁ t₂ ⟨1, P.root_mem⟩) 2 *
          z ^ (greedyPath (glueCutTree P t₁ t₂ ⟨1, P.root_mem⟩) 1).card =
        (x * y * z) * x ^ treeDeg t₁ 1 * (y ^ treeDeg t₂ 2 * z ^ (greedyPath t₂ 2).card) :=
      fun t₁ t₂ ↦ by
        obtain ⟨hd1, hd2, hg1⟩ := glueCutTree_two_attach_one_stats P t₁ t₂ ⟨1, P.root_mem⟩ rfl
        rw [hd1, hd2, hg1, pow_succ, pow_succ, pow_succ]; ring
    simp_rw [htermA, ← Finset.mul_sum]
    let φL := finsetOrderIsoVertexSet P.left
    have hφL1 : (φL ⟨1, P.root_mem⟩).1 = 1 := finsetOrderIsoVertexSet_min fun w ↦
      Subtype.mk_le_mk.mpr (mem_vertexSet_iff.mp (P.left_subset w.2)).1
    have hsumL : (∑ t₁ : CayleyTreeOn P.left, x ^ treeDeg t₁ 1) = evalGenFUnivar a x := by
      have heq : (∑ t₁ : CayleyTreeOn P.left, x ^ treeDeg t₁ 1) = evalGenFUnivar P.left.card x := by
        rw [evalGenFUnivar_def, ← Equiv.sum_comp (mapCayleyTreeOn φL.toEquiv)]
        refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
        have hd : treeDeg (mapCayleyTreeOn φL.toEquiv t₁) 1 = treeDeg t₁ 1 := by
          simpa [hφL1] using treeDeg_mapCayleyTreeOn φL.toEquiv t₁ ⟨1, P.root_mem⟩
        rw [hd]
      rw [heq, hcard]
    let φR := finsetOrderIsoVertexSet P.right
    have hminR : ∀ w : P.right, (⟨2, P.target_mem⟩ : P.right) ≤ w := fun w ↦ by
      have hw_ge1 : 1 ≤ w.1 := (mem_vertexSet_iff.mp (P.right_subset w.2)).1
      have hw_ne1 : w.1 ≠ 1 := fun h ↦
        P.root_notMem_right (by convert w.2; exact h.symm)
      exact Subtype.mk_le_mk.mpr (by omega)
    have hφR2 : (φR ⟨2, P.target_mem⟩).1 = 1 := finsetOrderIsoVertexSet_min hminR
    have hsumR : (∑ t₂ : CayleyTreeOn P.right, y ^ treeDeg t₂ 2 * z ^ (greedyPath t₂ 2).card) =
        evalGenF (n - a) y 1 z := by
      have heq : (∑ t₂ : CayleyTreeOn P.right, y ^ treeDeg t₂ 2 * z ^ (greedyPath t₂ 2).card) =
          evalGenF P.right.card y 1 z := by
        rw [evalGenF_def, ← Equiv.sum_comp (mapCayleyTreeOn φR.toEquiv)]
        refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
        have hd : treeDeg (mapCayleyTreeOn φR.toEquiv t₂) 1 = treeDeg t₂ 2 := by
          simpa [hφR2] using treeDeg_mapCayleyTreeOn φR.toEquiv t₂ ⟨2, P.target_mem⟩
        have hg : (greedyPath (mapCayleyTreeOn φR.toEquiv t₂) 1).card =
            (greedyPath t₂ 2).card := by
          simpa [hφR2] using card_greedyPath_mapCayleyTreeOn φR t₂ ⟨2, P.target_mem⟩
        rw [hd, hg, one_pow, mul_one]
      rw [heq, hcardR]
    rw [hsumR, ← Finset.sum_mul, ← Finset.mul_sum, hsumL]
  have hpartB : ∀ {a : ℕ} (_ha : a ∈ Finset.Icc 1 (n - 1))
      (P : CutPartition (vertexSet n) 1 2) (hcard : P.left.card = a),
      (∑ t₁ : CayleyTreeOn P.left, ∑ t₂ : CayleyTreeOn P.right,
        ∑ u ∈ Finset.univ.erase (⟨1, P.root_mem⟩ : P.left),
          x ^ treeDeg (glueCutTree P t₁ t₂ u) 1 *
            y ^ treeDeg (glueCutTree P t₁ t₂ u) 2 *
            z ^ (greedyPath (glueCutTree P t₁ t₂ u) 1).card) =
        y * ((a - 1 : ℕ) : R) * evalGenF a x 1 z * evalGenFUnivar (n - a) y := by
    intro a _ P hcard
    have hcardR : P.right.card = n - a := by
      have htot := P.card_left_add_card_right; rw [card_vertexSet, hcard] at htot; omega
    have hu_sum : ∀ (t₁ : CayleyTreeOn P.left) (t₂ : CayleyTreeOn P.right),
        (∑ u ∈ Finset.univ.erase (⟨1, P.root_mem⟩ : P.left),
          x ^ treeDeg (glueCutTree P t₁ t₂ u) 1 *
            y ^ treeDeg (glueCutTree P t₁ t₂ u) 2 *
            z ^ (greedyPath (glueCutTree P t₁ t₂ u) 1).card) =
        y * ((a - 1 : ℕ) : R) * (x ^ treeDeg t₁ 1 * z ^ (greedyPath t₁ 1).card) *
          y ^ treeDeg t₂ 2 := fun t₁ t₂ ↦ by
      have hcongr : (∑ u ∈ Finset.univ.erase (⟨1, P.root_mem⟩ : P.left),
          x ^ treeDeg (glueCutTree P t₁ t₂ u) 1 *
            y ^ treeDeg (glueCutTree P t₁ t₂ u) 2 *
            z ^ (greedyPath (glueCutTree P t₁ t₂ u) 1).card) =
          ∑ _u ∈ Finset.univ.erase (⟨1, P.root_mem⟩ : P.left),
            (y * (x ^ treeDeg t₁ 1 * z ^ (greedyPath t₁ 1).card) * y ^ treeDeg t₂ 2) :=
        Finset.sum_congr rfl fun u hu ↦ by
          have hu_ne : u.1 ≠ 1 := Subtype.coe_ne_coe.mpr (Finset.mem_erase.mp hu).1
          obtain ⟨hd1, hd2, hg1⟩ := glueCutTree_two_attach_ne_one_stats P t₁ t₂ u hu_ne
          rw [hd1, hd2, hg1, pow_succ]; ring
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_coe, hcard, nsmul_eq_mul]; ring
    simp_rw [hu_sum, ← Finset.mul_sum]
    let φL := finsetOrderIsoVertexSet P.left
    have hφL1 : (φL ⟨1, P.root_mem⟩).1 = 1 := finsetOrderIsoVertexSet_min fun w ↦
      Subtype.mk_le_mk.mpr (mem_vertexSet_iff.mp (P.left_subset w.2)).1
    have hsumL : (∑ t₁ : CayleyTreeOn P.left, x ^ treeDeg t₁ 1 * z ^ (greedyPath t₁ 1).card) =
        evalGenF a x 1 z := by
      have heq : (∑ t₁ : CayleyTreeOn P.left, x ^ treeDeg t₁ 1 * z ^ (greedyPath t₁ 1).card) =
          evalGenF P.left.card x 1 z := by
        rw [evalGenF_def, ← Equiv.sum_comp (mapCayleyTreeOn φL.toEquiv)]
        refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
        have hd : treeDeg (mapCayleyTreeOn φL.toEquiv t₁) 1 = treeDeg t₁ 1 := by
          simpa [hφL1] using treeDeg_mapCayleyTreeOn φL.toEquiv t₁ ⟨1, P.root_mem⟩
        have hg : (greedyPath (mapCayleyTreeOn φL.toEquiv t₁) 1).card =
            (greedyPath t₁ 1).card := by
          simpa [hφL1] using card_greedyPath_mapCayleyTreeOn φL t₁ ⟨1, P.root_mem⟩
        rw [hd, hg, one_pow, mul_one]
      rw [heq, hcard]
    let φR := finsetOrderIsoVertexSet P.right
    have hminR : ∀ w : P.right, (⟨2, P.target_mem⟩ : P.right) ≤ w := fun w ↦ by
      have hw_ge1 : 1 ≤ w.1 := (mem_vertexSet_iff.mp (P.right_subset w.2)).1
      have hw_ne1 : w.1 ≠ 1 := fun h ↦
        P.root_notMem_right (by convert w.2; exact h.symm)
      exact Subtype.mk_le_mk.mpr (by omega)
    have hφR2 : (φR ⟨2, P.target_mem⟩).1 = 1 := finsetOrderIsoVertexSet_min hminR
    have hsumR : (∑ t₂ : CayleyTreeOn P.right, y ^ treeDeg t₂ 2) = evalGenFUnivar (n - a) y := by
      have heq : (∑ t₂ : CayleyTreeOn P.right, y ^ treeDeg t₂ 2) =
          evalGenFUnivar P.right.card y := by
        rw [evalGenFUnivar_def, ← Equiv.sum_comp (mapCayleyTreeOn φR.toEquiv)]
        refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
        have hd : treeDeg (mapCayleyTreeOn φR.toEquiv t₂) 1 = treeDeg t₂ 2 := by
          simpa [hφR2] using treeDeg_mapCayleyTreeOn φR.toEquiv t₂ ⟨2, P.target_mem⟩
        rw [hd]
      rw [heq, hcardR]
    rw [hsumR, ← Finset.sum_mul, ← Finset.mul_sum, hsumL]
  rw [hsum, sum_cutPartition_by_card, sum_cutPartition_by_card, card_vertexSet]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    obtain ⟨ha1, _⟩ := Finset.mem_Icc.mp ha
    have hca : (∑ P : {P : CutPartition (vertexSet n) 1 2 // P.left.card = a},
        ∑ t₁ : CayleyTreeOn P.1.left, ∑ t₂ : CayleyTreeOn P.1.right,
          x ^ treeDeg (glueCutTree P.1 t₁ t₂ ⟨1, P.1.root_mem⟩) 1 *
            y ^ treeDeg (glueCutTree P.1 t₁ t₂ ⟨1, P.1.root_mem⟩) 2 *
            z ^ (greedyPath (glueCutTree P.1 t₁ t₂ ⟨1, P.1.root_mem⟩) 1).card) =
        ∑ _P : {P : CutPartition (vertexSet n) 1 2 // P.left.card = a},
          (x * y * z * evalGenFUnivar a x * evalGenF (n - a) y 1 z) :=
      Finset.sum_congr rfl fun P _ ↦ hpartA ha P.1 P.2
    rw [hca, Finset.sum_const, Finset.card_univ,
      card_cutPartition_left_card_eq h1mem h2mem h12 ha1, card_vertexSet, nsmul_eq_mul]; ring
  · have hicc : Finset.Icc 1 (n - 1) = insert 1 (Finset.Icc 2 (n - 1)) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hicc, Finset.sum_insert (by simp)]
    have h1_zero : (∑ P : {P : CutPartition (vertexSet n) 1 2 // P.left.card = 1},
        ∑ t₁ : CayleyTreeOn P.1.left, ∑ t₂ : CayleyTreeOn P.1.right,
          ∑ u ∈ Finset.univ.erase (⟨1, P.1.root_mem⟩ : P.1.left),
            x ^ treeDeg (glueCutTree P.1 t₁ t₂ u) 1 *
              y ^ treeDeg (glueCutTree P.1 t₁ t₂ u) 2 *
              z ^ (greedyPath (glueCutTree P.1 t₁ t₂ u) 1).card) = 0 := by
      refine Finset.sum_eq_zero fun P _ ↦ ?_
      rw [hpartB (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) P.1 P.2]; simp
    rw [h1_zero, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    obtain ⟨ha2, _⟩ := Finset.mem_Icc.mp ha
    have hca : (∑ P : {P : CutPartition (vertexSet n) 1 2 // P.left.card = a},
        ∑ t₁ : CayleyTreeOn P.1.left, ∑ t₂ : CayleyTreeOn P.1.right,
          ∑ u ∈ Finset.univ.erase (⟨1, P.1.root_mem⟩ : P.1.left),
            x ^ treeDeg (glueCutTree P.1 t₁ t₂ u) 1 *
              y ^ treeDeg (glueCutTree P.1 t₁ t₂ u) 2 *
              z ^ (greedyPath (glueCutTree P.1 t₁ t₂ u) 1).card) =
        ∑ _P : {P : CutPartition (vertexSet n) 1 2 // P.left.card = a},
          (y * ((a - 1 : ℕ) : R) * evalGenF a x 1 z * evalGenFUnivar (n - a) y) :=
      Finset.sum_congr rfl fun P _ ↦ hpartB (Finset.mem_Icc.mpr ⟨by omega,
        (Finset.mem_Icc.mp ha).2⟩) P.1 P.2
    rw [hca, Finset.sum_const, Finset.card_univ,
      card_cutPartition_left_card_eq h1mem h2mem h12 (by omega), card_vertexSet, nsmul_eq_mul]; ring

/-- Universal cleared-denominator closed form of $F_n(x, y, z)$ over any commutative ring `R`:
for every `3 ≤ n` and `x, y, z : R`,
`(z + y - 1) * F_n(x, y, z) = x * y * z * (x * ((n : R) - 2 + x) ^ (n - 3) * (z + y - 1 - y * z) +
  (x + y + z + (n : R) - 3) ^ (n - 3) * (((n : R) - 2 + y * z) * (z + y - 1) + x * y * z))`. -/
theorem mul_evalGenF_eq {n : ℕ} (hn : 3 ≤ n) {R : Type*} [CommRing R] (x y z : R) :
    (z + y - 1) * evalGenF n x y z =
      x * y * z * (x * ((n : R) - 2 + x) ^ (n - 3) * (z + y - 1 - y * z) +
        (x + y + z + (n : R) - 3) ^ (n - 3) *
          (((n : R) - 2 + y * z) * (z + y - 1) + x * y * z)) := by
  let Pz := MvPolynomial (Fin 3) ℤ
  let K := FractionRing Pz
  let ι : Pz →+* K := algebraMap Pz K
  have hinj : Function.Injective ι := IsFractionRing.injective Pz K
  let X₀ : Pz := MvPolynomial.X 0; let Y₀ : Pz := MvPolynomial.X 1; let Z₀ : Pz := MvPolynomial.X 2
  have hXK : ι X₀ ≠ 0 := fun h ↦ MvPolynomial.X_ne_zero 0 (hinj (h.trans (map_zero ι).symm))
  have hYK : ι Y₀ ≠ 0 := fun h ↦ MvPolynomial.X_ne_zero 1 (hinj (h.trans (map_zero ι).symm))
  have hYZ1_poly : Z₀ + Y₀ - 1 ≠ 0 := by
    intro h
    have hev := congrArg (MvPolynomial.eval ![0, 1, 1]) h
    simp [Y₀, Z₀] at hev
  have hYZ1 : ι Z₀ + ι Y₀ - 1 ≠ 0 := fun h ↦ hYZ1_poly <| hinj <| by
    rw [map_zero, map_sub, map_add, map_one]; exact h
  have hSumA : ι Y₀ * (∑ a ∈ Finset.Icc 2 (n - 1),
      ((n - 2).choose (a - 1) : K) * ((a - 1 : ℕ) : K) *
        evalGenF a (ι X₀) 1 (ι Z₀) * evalGenFUnivar (n - a) (ι Y₀)) =
      ((n - 2 : ℕ) : K) * ι X₀ * ι Y₀ * ι Z₀ *
        (ι X₀ + ι Y₀ + ι Z₀ + (n : K) - 3) ^ (n - 3) := by
    have hbijA : (∑ a ∈ Finset.Icc 2 (n - 1),
        ((n - 2).choose (a - 1) : K) * ((a - 1 : ℕ) : K) *
          evalGenF a (ι X₀) 1 (ι Z₀) * evalGenFUnivar (n - a) (ι Y₀)) =
        ((n - 2 : ℕ) : K) * ι X₀ * ι Y₀ * ι Z₀ * ∑ k ∈ Finset.range (n - 3 + 1),
          ((n - 3).choose k : K) * ((ι X₀ + ι Z₀) + k) ^ k *
            (((n - 3 : ℕ) : K) - k + ι Y₀) ^ (((n - 3 : ℕ) : ℤ) - k - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun a _ ↦ a - 2)
        (fun a ha ↦ by
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp ha; exact Finset.mem_range.mpr (by omega))
        (fun a₁ ha₁ a₂ ha₂ heq ↦ by
          have := (Finset.mem_Icc.mp ha₁).1; have := (Finset.mem_Icc.mp ha₂).1; omega)
        (fun k hk ↦ ⟨k + 2, Finset.mem_Icc.mpr
          ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩)
        (fun a ha ↦ ?_)
      obtain ⟨ha2, han⟩ := Finset.mem_Icc.mp ha
      rw [evalGenF_y_one ha2, evalGenFUnivar_zpow (by omega) hYK]
      have hchoose_nat : (n - 2).choose (a - 1) * (a - 1) = (n - 2) * (n - 3).choose (a - 2) := by
        have h1 : n - 2 = (n - 3) + 1 := by omega
        have h2 : a - 1 = (a - 2) + 1 := by omega
        rw [h1, h2, Nat.add_one_mul_choose_eq]
      have hchoose : ((n - 2).choose (a - 1) : K) * ((a - 1 : ℕ) : K) =
          ((n - 2 : ℕ) : K) * ((n - 3).choose (a - 2) : K) := by
        simpa [Nat.cast_mul] using congrArg (Nat.cast (R := K)) hchoose_nat
      have hb1 : ι X₀ + ι Z₀ + (a : K) - 2 = (ι X₀ + ι Z₀) + ((a - 2 : ℕ) : K) := by
        rw [Nat.cast_sub ha2]; ring
      have hb2 : ((n - a : ℕ) : K) - 1 + ι Y₀ = ((n - 3 : ℕ) : K) - ((a - 2 : ℕ) : K) + ι Y₀ := by
        rw [Nat.cast_sub (by omega : a ≤ n), Nat.cast_sub ha2, Nat.cast_sub hn]; ring
      have hexp : (((n - a : ℕ) : ℤ) - 2) = (((n - 3 : ℕ) : ℤ) - ((a - 2 : ℕ) : ℤ) - 1) := by
        omega
      rw [hchoose, hb1, hb2, hexp]; ring
    rw [hbijA, abel_variant_two (n - 3) (ι X₀ + ι Z₀) hYK]
    have htot : ι X₀ + ι Z₀ + ι Y₀ + ((n - 3 : ℕ) : K) = ι X₀ + ι Y₀ + ι Z₀ + (n : K) - 3 := by
      rw [Nat.cast_sub hn]; ring
    rw [htot]; field_simp [hYK]
  have hSumB : ι X₀ * ι Y₀ * ι Z₀ * (∑ a ∈ Finset.Icc 1 (n - 1),
      ((n - 2).choose (a - 1) : K) * evalGenFUnivar a (ι X₀) * evalGenF (n - a) (ι Y₀) 1 (ι Z₀)) =
      (ι X₀) ^ 2 * ι Y₀ * ι Z₀ * (ι X₀ + (n : K) - 2) ^ (n - 3) +
        (ι X₀) ^ 2 * (ι Y₀) ^ 2 * (ι Z₀) ^ 2 / (ι Z₀ + ι Y₀ - 1) *
          ((ι X₀ + ι Y₀ + ι Z₀ + (n : K) - 3) ^ (n - 3) - (ι X₀ + (n : K) - 2) ^ (n - 3)) +
        ι X₀ * (ι Y₀) ^ 2 * (ι Z₀) ^ 2 * (ι X₀ + ι Y₀ + ι Z₀ + (n : K) - 3) ^ (n - 3) := by
    have hicc_split : Finset.Icc 1 (n - 1) = insert (n - 1) (Finset.Icc 1 (n - 2)) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotMem_top : n - 1 ∉ Finset.Icc 1 (n - 2) := by simp only [Finset.mem_Icc]; omega
    rw [hicc_split, Finset.sum_insert hnotMem_top, mul_add]
    have htop : ι X₀ * ι Y₀ * ι Z₀ * (((n - 2).choose (n - 1 - 1) : K) *
        evalGenFUnivar (n - 1) (ι X₀) * evalGenF (n - (n - 1)) (ι Y₀) 1 (ι Z₀)) =
        (ι X₀) ^ 2 * ι Y₀ * ι Z₀ * (ι X₀ + (n : K) - 2) ^ (n - 3) := by
      rw [show n - 1 - 1 = n - 2 by omega, Nat.choose_self, Nat.cast_one,
        show n - (n - 1) = 1 by omega, evalGenF_one_vertex, evalGenFUnivar_eq (by omega),
        show n - 1 - 2 = n - 3 by omega, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      ring
    rw [htop]
    have hbijB : ι X₀ * ι Y₀ * ι Z₀ * (∑ a ∈ Finset.Icc 1 (n - 2),
        ((n - 2).choose (a - 1) : K) * evalGenFUnivar a (ι X₀) *
          evalGenF (n - a) (ι Y₀) 1 (ι Z₀)) =
        (ι X₀) ^ 2 * (ι Y₀) ^ 2 * (ι Z₀) ^ 2 * ∑ k ∈ Finset.range (n - 3 + 1),
          ((n - 2).choose k : K) * (ι X₀ + k) ^ ((k : ℤ) - 1) *
            ((ι Y₀ + ι Z₀ + ((n - 3 : ℕ) : K)) - k) ^ (n - 3 - k) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_bij (fun a _ ↦ a - 1)
        (fun a ha ↦ by
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp ha; exact Finset.mem_range.mpr (by omega))
        (fun a₁ ha₁ a₂ ha₂ heq ↦ by
          have := (Finset.mem_Icc.mp ha₁).1; have := (Finset.mem_Icc.mp ha₂).1; omega)
        (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr
          ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩)
        (fun a ha ↦ ?_)
      obtain ⟨ha1, han2⟩ := Finset.mem_Icc.mp ha
      rw [evalGenFUnivar_zpow ha1 hXK, evalGenF_y_one (by omega)]
      have hb1 : (a : K) - 1 + ι X₀ = ι X₀ + ((a - 1 : ℕ) : K) := by
        rw [Nat.cast_sub ha1]; ring
      have hexp1 : (a : ℤ) - 2 = ((a - 1 : ℕ) : ℤ) - 1 := by omega
      have hb2 : ι Y₀ + ι Z₀ + ((n - a : ℕ) : K) - 2 =
          (ι Y₀ + ι Z₀ + ((n - 3 : ℕ) : K)) - ((a - 1 : ℕ) : K) := by
        rw [Nat.cast_sub (by omega : a ≤ n), Nat.cast_sub hn, Nat.cast_sub ha1]; ring
      have hexp2 : n - a - 2 = n - 3 - (a - 1) := by omega
      rw [hb1, hexp1, hb2, hexp2]; ring
    rw [hbijB]
    have hpascal_sum : (∑ k ∈ Finset.range (n - 3 + 1),
        ((n - 2).choose k : K) * (ι X₀ + k) ^ ((k : ℤ) - 1) *
          ((ι Y₀ + ι Z₀ + ((n - 3 : ℕ) : K)) - k) ^ (n - 3 - k)) =
        (∑ k ∈ Finset.range (n - 3 + 1),
          ((n - 3).choose k : K) * (ι X₀ + k) ^ ((k : ℤ) - 1) *
            ((ι Y₀ + ι Z₀ + ((n - 3 : ℕ) : K)) - k) ^ (n - 3 - k)) +
        (∑ j ∈ Finset.range (n - 3),
          ((n - 3).choose j : K) * ((ι X₀ + 1) + j) ^ j *
            (((n - 3 : ℕ) : K) - j + (ι Z₀ + ι Y₀ - 1)) ^ (n - 3 - 1 - j)) := by
      have hrange0 : Finset.range (n - 3 + 1) = insert 0 (Finset.Icc 1 (n - 3)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hrange0, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have h0_eq : (((n - 2).choose 0 : K) * (ι X₀ + ((0 : ℕ) : K)) ^ (((0 : ℕ) : ℤ) - 1) *
          ((ι Y₀ + ι Z₀ + ((n - 3 : ℕ) : K)) - ((0 : ℕ) : K)) ^ (n - 3 - 0)) =
          (((n - 3).choose 0 : K) * (ι X₀ + ((0 : ℕ) : K)) ^ (((0 : ℕ) : ℤ) - 1) *
            ((ι Y₀ + ι Z₀ + ((n - 3 : ℕ) : K)) - ((0 : ℕ) : K)) ^ (n - 3 - 0)) := by simp
      have hsplit_icc : (∑ k ∈ Finset.Icc 1 (n - 3),
          ((n - 2).choose k : K) * (ι X₀ + k) ^ ((k : ℤ) - 1) *
            ((ι Y₀ + ι Z₀ + ((n - 3 : ℕ) : K)) - k) ^ (n - 3 - k)) =
          (∑ k ∈ Finset.Icc 1 (n - 3),
            ((n - 3).choose k : K) * (ι X₀ + k) ^ ((k : ℤ) - 1) *
              ((ι Y₀ + ι Z₀ + ((n - 3 : ℕ) : K)) - k) ^ (n - 3 - k)) +
          (∑ k ∈ Finset.Icc 1 (n - 3),
            ((n - 3).choose (k - 1) : K) * (ι X₀ + k) ^ ((k : ℤ) - 1) *
              ((ι Y₀ + ι Z₀ + ((n - 3 : ℕ) : K)) - k) ^ (n - 3 - k)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
        have hp : (n - 2).choose k = (n - 3).choose k + (n - 3).choose (k - 1) := by
          conv_lhs => rw [show n - 2 = (n - 3) + 1 by omega, show k = (k - 1) + 1 by omega]
          rw [Nat.choose_succ_succ, add_comm, show (k - 1).succ = k by omega]
        push_cast [hp]; ring
      rw [h0_eq, hsplit_icc, ← add_assoc]; congr 1
      refine Finset.sum_bij (fun k _ ↦ k - 1)
        (fun k hk ↦ by
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk; exact Finset.mem_range.mpr (by omega))
        (fun k₁ hk₁ k₂ hk₂ heq ↦ by
          have := (Finset.mem_Icc.mp hk₁).1; have := (Finset.mem_Icc.mp hk₂).1; omega)
        (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr
          ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
        (fun k hk ↦ ?_)
      obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
      have hexp1 : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
      have hb1 : ι X₀ + (k : K) = (ι X₀ + 1) + ((k - 1 : ℕ) : K) := by
        rw [Nat.cast_sub hk1]; ring
      have hb2 : (ι Y₀ + ι Z₀ + ((n - 3 : ℕ) : K)) - (k : K) =
          ((n - 3 : ℕ) : K) - ((k - 1 : ℕ) : K) + (ι Z₀ + ι Y₀ - 1) := by
        rw [Nat.cast_sub hk1]; ring
      have hexp2 : n - 3 - k = n - 3 - 1 - (k - 1) := by omega
      rw [hexp1, zpow_natCast, hb1, hb2, hexp2]
    rw [hpascal_sum, mul_add]
    have hV1 := abel_variant_one (n - 3) (ι Y₀ + ι Z₀ + ((n - 3 : ℕ) : K)) hXK
    have hV1_tot : ι X₀ + (ι Y₀ + ι Z₀ + ((n - 3 : ℕ) : K)) =
        ι X₀ + ι Y₀ + ι Z₀ + (n : K) - 3 := by
      rw [Nat.cast_sub hn]; ring
    rw [hV1_tot] at hV1
    have hV2_part : (∑ j ∈ Finset.range (n - 3),
        ((n - 3).choose j : K) * ((ι X₀ + 1) + j) ^ j *
          (((n - 3 : ℕ) : K) - j + (ι Z₀ + ι Y₀ - 1)) ^ (n - 3 - 1 - j)) =
        ((ι X₀ + ι Y₀ + ι Z₀ + (n : K) - 3) ^ (n - 3) - (ι X₀ + (n : K) - 2) ^ (n - 3)) /
          (ι Z₀ + ι Y₀ - 1) := by
      have hV2 := abel_variant_two (n - 3) (ι X₀ + 1) hYZ1
      rw [Finset.sum_range_succ] at hV2
      have hcongr : (∑ j ∈ Finset.range (n - 3),
          ((n - 3).choose j : K) * ((ι X₀ + 1) + j) ^ j *
            (((n - 3 : ℕ) : K) - j + (ι Z₀ + ι Y₀ - 1)) ^ (((n - 3 : ℕ) : ℤ) - j - 1)) =
          ∑ j ∈ Finset.range (n - 3),
            ((n - 3).choose j : K) * ((ι X₀ + 1) + j) ^ j *
              (((n - 3 : ℕ) : K) - j + (ι Z₀ + ι Y₀ - 1)) ^ (n - 3 - 1 - j) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hlt := Finset.mem_range.mp hj
        have hexp : (((n - 3 : ℕ) : ℤ) - (j : ℤ) - 1) = ((n - 3 - 1 - j : ℕ) : ℤ) := by omega
        rw [hexp, zpow_natCast]
      have htop_V2 : (((n - 3).choose (n - 3) : K) * ((ι X₀ + 1) + ((n - 3 : ℕ) : K)) ^ (n - 3) *
          (((n - 3 : ℕ) : K) - ((n - 3 : ℕ) : K) + (ι Z₀ + ι Y₀ - 1)) ^
            (((n - 3 : ℕ) : ℤ) - ((n - 3 : ℕ) : ℤ) - 1)) =
          (ι X₀ + (n : K) - 2) ^ (n - 3) / (ι Z₀ + ι Y₀ - 1) := by
        have hb : (ι X₀ + 1) + ((n - 3 : ℕ) : K) = ι X₀ + (n : K) - 2 := by
          rw [Nat.cast_sub hn]; ring
        have hexp : (((n - 3 : ℕ) : ℤ) - ((n - 3 : ℕ) : ℤ) - 1) = -1 := by omega
        rw [Nat.choose_self, Nat.cast_one, one_mul, hb, sub_self, zero_add, hexp, zpow_neg_one,
          div_eq_mul_inv]
      have htot_V2 : (ι X₀ + 1) + (ι Z₀ + ι Y₀ - 1) + ((n - 3 : ℕ) : K) =
          ι X₀ + ι Y₀ + ι Z₀ + (n : K) - 3 := by
        rw [Nat.cast_sub hn]; ring
      rw [hcongr, htop_V2, htot_V2] at hV2
      rw [eq_sub_of_add_eq hV2, sub_div]
    rw [hV1, hV2_part]
    field_simp [hXK, hYZ1]; ring
  have hK_eq : (ι Z₀ + ι Y₀ - 1) * evalGenF n (ι X₀) (ι Y₀) (ι Z₀) =
      ι X₀ * ι Y₀ * ι Z₀ *
        (ι X₀ * ((n : K) - 2 + ι X₀) ^ (n - 3) * (ι Z₀ + ι Y₀ - 1 - ι Y₀ * ι Z₀) +
          (ι X₀ + ι Y₀ + ι Z₀ + (n : K) - 3) ^ (n - 3) *
            (((n : K) - 2 + ι Y₀ * ι Z₀) * (ι Z₀ + ι Y₀ - 1) + ι X₀ * ι Y₀ * ι Z₀)) := by
    rw [evalGenF_cut_two_decomp hn, hSumA, hSumB]
    have hcomm : ι X₀ + (n : K) - 2 = (n : K) - 2 + ι X₀ := by ring
    have hn2_cast : ((n - 2 : ℕ) : K) = (n : K) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ n)]; simp
    rw [hcomm, hn2_cast]
    field_simp [hYZ1]; ring
  have hpoly_map : ι ((Z₀ + Y₀ - 1) * evalGenF n X₀ Y₀ Z₀) =
      ι (X₀ * Y₀ * Z₀ * (X₀ * ((n : Pz) - 2 + X₀) ^ (n - 3) * (Z₀ + Y₀ - 1 - Y₀ * Z₀) +
        (X₀ + Y₀ + Z₀ + (n : Pz) - 3) ^ (n - 3) *
          (((n : Pz) - 2 + Y₀ * Z₀) * (Z₀ + Y₀ - 1) + X₀ * Y₀ * Z₀))) := by
    have hlhs : ι ((Z₀ + Y₀ - 1) * evalGenF n X₀ Y₀ Z₀) =
        (ι Z₀ + ι Y₀ - 1) * evalGenF n (ι X₀) (ι Y₀) (ι Z₀) := by
      simp [evalGenF_def]
    rw [hlhs, hK_eq]; simp [map_ofNat]
  have hpoly := hinj hpoly_map
  let φ : Pz →+* R := (MvPolynomial.aeval (R := ℤ) ![x, y, z]).toRingHom
  have hev := congrArg φ hpoly
  have hlhs : φ ((Z₀ + Y₀ - 1) * evalGenF n X₀ Y₀ Z₀) = (z + y - 1) * evalGenF n x y z := by
    change MvPolynomial.aeval ![x, y, z] ((Z₀ + Y₀ - 1) * evalGenF n X₀ Y₀ Z₀) = _
    rw [map_mul, evalGenF_def, evalGenF_def, map_sum]
    congr 1
    · simp [Y₀, Z₀]
    · exact Finset.sum_congr rfl fun t _ ↦ by simp [X₀, Y₀, Z₀]
  have hrhs : φ (X₀ * Y₀ * Z₀ * (X₀ * ((n : Pz) - 2 + X₀) ^ (n - 3) * (Z₀ + Y₀ - 1 - Y₀ * Z₀) +
      (X₀ + Y₀ + Z₀ + (n : Pz) - 3) ^ (n - 3) *
        (((n : Pz) - 2 + Y₀ * Z₀) * (Z₀ + Y₀ - 1) + X₀ * Y₀ * Z₀))) =
      x * y * z * (x * ((n : R) - 2 + x) ^ (n - 3) * (z + y - 1 - y * z) +
        (x + y + z + (n : R) - 3) ^ (n - 3) *
          (((n : R) - 2 + y * z) * (z + y - 1) + x * y * z)) := by
    change MvPolynomial.aeval ![x, y, z] _ = _
    simp [X₀, Y₀, Z₀]
  exact hlhs.symm.trans (hev.trans hrhs)

/-- **Closed-form rational formula for $F_n(x, y, z)$**: over any field `F`, for every `3 ≤ n` and
`x, y, z : F` with `z + y - 1 ≠ 0`,
`F_n(x, y, z) = x * y * z * (x * ((n : F) - 2 + x) ^ (n - 3) * (1 - y * z / (z + y - 1)) +
  (x + y + z + (n : F) - 3) ^ (n - 3) * ((n : F) - 2 + y * z + x * y * z / (z + y - 1)))`. -/
theorem evalGenF_eq {n : ℕ} (hn : 3 ≤ n) {F : Type*} [Field F] (x y z : F)
    (hyz : z + y - 1 ≠ 0) :
    evalGenF n x y z =
      x * y * z * (x * ((n : F) - 2 + x) ^ (n - 3) * (1 - y * z / (z + y - 1)) +
        (x + y + z + (n : F) - 3) ^ (n - 3) *
          ((n : F) - 2 + y * z + x * y * z / (z + y - 1))) := by
  apply mul_left_cancel₀ hyz
  rw [mul_evalGenF_eq hn x y z]
  field_simp [hyz]

/-- Boundary verification of the rational formula for $F_n(x, y, z)$ in `zpow` form at
`(y = 1, n = 2)`: for `x, z ≠ 0` and `x + z ≠ 0` in a field `F`, both `F_2(x, 1, z)` and the `n =
2, y = 1` specialization of the `zpow` RHS equal `x * z`. -/
theorem evalGenF_two_y_one_eq_zpow {F : Type*} [Field F] {x z : F}
    (hx : x ≠ 0) (hz : z ≠ 0) (hxz : x + z ≠ 0) :
    evalGenF 2 x 1 z =
      x * 1 * z * (x * ((2 : F) - 2 + x) ^ ((2 : ℤ) - 3) * (1 - 1 * z / (z + 1 - 1)) +
        (x + 1 + z + (2 : F) - 3) ^ ((2 : ℤ) - 3) *
          ((2 : F) - 2 + 1 * z + x * 1 * z / (z + 1 - 1))) := by
  rw [evalGenF_two_vertices]
  have h1 : (2 : F) - 2 + x = x := by ring
  have h2 : x + 1 + z + (2 : F) - 3 = x + z := by ring
  have h3 : z + (1 : F) - 1 = z := by ring
  have hexp : (2 : ℤ) - 3 = -1 := by omega
  rw [h1, h2, h3, hexp, zpow_neg_one, zpow_neg_one]
  field_simp [hx, hz, hxz]; ring

/-- Boundary verification of the rational formula for $F_n(x, y, z)$ in `zpow` form at
`(y = 1, z = 1, n = 1)`: for `x ≠ 0` in a field `F`, both `F_1(x, 1, 1)` and the
`n = 1, y = 1, z = 1` specialization of the `zpow` RHS equal `1`. -/
theorem evalGenF_one_one_one_eq_zpow {F : Type*} [Field F] {x : F} (hx : x ≠ 0) :
    evalGenF 1 x 1 1 =
      x * 1 * 1 * (x * ((1 : F) - 2 + x) ^ ((1 : ℤ) - 3) * (1 - 1 * 1 / (1 + 1 - 1)) +
        (x + 1 + 1 + (1 : F) - 3) ^ ((1 : ℤ) - 3) *
          ((1 : F) - 2 + 1 * 1 + x * 1 * 1 / (1 + 1 - 1))) := by
  rw [evalGenF_one_vertex]
  have h1 : (1 : F) - 2 + x = x - 1 := by ring
  have h2 : x + 1 + 1 + (1 : F) - 3 = x := by ring
  have h3 : (1 : F) + 1 - 1 = 1 := by ring
  have hexp : (1 : ℤ) - 3 = -2 := by omega
  have hpow : x ^ (-2 : ℤ) = (x ^ 2)⁻¹ := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  have hzero : 1 - (1 : F) * 1 / 1 = 0 := by ring
  rw [h1, h2, h3, hzero, mul_zero, zero_add, hexp, hpow]
  field_simp [hx]; ring

/-! ### 3. Caraceni's Symmetry (`evalGenF_swap`, `genF_swap`, and Distributional Symmetry) -/

/-- **$(y, z)$-symmetry of $F_n(x, y, z)$**: for every `n : ℕ` and any commutative ring `R`,
`evalGenF n x y z = evalGenF n x z y`. -/
theorem evalGenF_swap (n : ℕ) {R : Type*} [CommRing R] (x y z : R) :
    evalGenF n x y z = evalGenF n x z y := by
  rcases n with _ | n
  · rw [evalGenF_def, evalGenF_def]
    refine Finset.sum_congr rfl fun t _ ↦ False.elim ?_
    have _ : Nonempty (vertexSet 0) := t.2.nonempty
    have hc := Fintype.card_pos (α := vertexSet 0)
    rw [Fintype.card_coe, card_vertexSet] at hc; omega
  · rcases n with _ | n
    · rw [evalGenF_one_vertex, evalGenF_one_vertex]
    · rcases n with _ | n
      · rw [evalGenF_two_vertices, evalGenF_two_vertices]; ring
      · have hn3 : 3 ≤ n + 3 := by omega
        let Pz := MvPolynomial (Fin 3) ℤ
        let X₀ : Pz := MvPolynomial.X 0
        let Y₀ : Pz := MvPolynomial.X 1
        let Z₀ : Pz := MvPolynomial.X 2
        have h1 := mul_evalGenF_eq hn3 X₀ Y₀ Z₀
        have h2 := mul_evalGenF_eq hn3 X₀ Z₀ Y₀
        have hmul_eq : (Z₀ + Y₀ - 1) * evalGenF (n + 3) X₀ Y₀ Z₀ =
            (Z₀ + Y₀ - 1) * evalGenF (n + 3) X₀ Z₀ Y₀ := by
          have hcomm : Y₀ + Z₀ - 1 = Z₀ + Y₀ - 1 := by ring
          rw [hcomm] at h2; rw [h1, h2]; ring
        have hYZ1_ne : Z₀ + Y₀ - 1 ≠ 0 := by
          intro h
          have hev := congrArg (MvPolynomial.eval ![0, 1, 1]) h
          simp [Y₀, Z₀] at hev
        have hpoly : evalGenF (n + 3) X₀ Y₀ Z₀ = evalGenF (n + 3) X₀ Z₀ Y₀ :=
          mul_left_cancel₀ hYZ1_ne hmul_eq
        let φ : Pz →+* R := (MvPolynomial.aeval (R := ℤ) ![x, y, z]).toRingHom
        have hev := congrArg φ hpoly
        have hlhs : φ (evalGenF (n + 3) X₀ Y₀ Z₀) = evalGenF (n + 3) x y z := by
          change MvPolynomial.aeval ![x, y, z] (evalGenF (n + 3) X₀ Y₀ Z₀) = _
          rw [evalGenF_def, evalGenF_def, map_sum]
          exact Finset.sum_congr rfl fun t _ ↦ by simp [X₀, Y₀, Z₀]
        have hrhs : φ (evalGenF (n + 3) X₀ Z₀ Y₀) = evalGenF (n + 3) x z y := by
          change MvPolynomial.aeval ![x, y, z] (evalGenF (n + 3) X₀ Z₀ Y₀) = _
          rw [evalGenF_def, evalGenF_def, map_sum]
          exact Finset.sum_congr rfl fun t _ ↦ by simp [X₀, Y₀, Z₀]
        exact hlhs.symm.trans (hev.trans hrhs)

/-- Polynomial $(X_1, X_2)$-symmetry of `genF n ∈ MvPolynomial (Fin 3) ℚ`. -/
theorem genF_swap (n : ℕ) :
    MvPolynomial.rename (Equiv.swap (1 : Fin 3) 2) (genF n) = genF n := by
  have hlhs : MvPolynomial.rename (Equiv.swap (1 : Fin 3) 2) (genF n) =
      evalGenF n (MvPolynomial.X 0) (MvPolynomial.X 2) (MvPolynomial.X 1) := by
    rw [genF_def, evalGenF_def, map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [MvPolynomial.rename_X, Equiv.swap_apply_of_ne_of_ne]
  have hrhs : genF n = evalGenF n (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) :=
    rfl
  rw [hlhs, hrhs, evalGenF_swap]

/-- Exact fiber-cardinality symmetry on `CayleyTree n`: for every `n, a, b, c : ℕ`, the number of
Cayley trees `t : CayleyTree n` with `(treeDeg t 1, (greedyPath t 1).card, treeDeg t 2) = (a, b, c)`
equals the number with `(treeDeg t 1, treeDeg t 2, (greedyPath t 1).card) = (a, b, c)`. -/
theorem card_filter_cayleyTree_deg_greedyPath_eq (n a b c : ℕ) :
    (Finset.univ.filter fun t : CayleyTree n ↦
      treeDeg t 1 = a ∧ (greedyPath t 1).card = b ∧ treeDeg t 2 = c).card =
    (Finset.univ.filter fun t : CayleyTree n ↦
      treeDeg t 1 = a ∧ treeDeg t 2 = b ∧ (greedyPath t 1).card = c).card := by
  let m₁ : Fin 3 →₀ ℕ :=
    Finsupp.single 0 a + Finsupp.single 1 c + Finsupp.single 2 b
  let m₂ : Fin 3 →₀ ℕ :=
    Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c
  have hmon : ∀ (t : CayleyTree n) (u v w : ℕ),
      ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) ^ treeDeg t 1 *
        MvPolynomial.X 1 ^ treeDeg t 2 * MvPolynomial.X 2 ^ (greedyPath t 1).card).coeff
          (Finsupp.single 0 u + Finsupp.single 1 v + Finsupp.single 2 w) =
        if treeDeg t 1 = u ∧ treeDeg t 2 = v ∧ (greedyPath t 1).card = w then 1 else 0 := by
    intro t u v w
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, one_mul, MvPolynomial.coeff_monomial]
    have heq_iff :
        Finsupp.single (0 : Fin 3) (treeDeg t 1) + Finsupp.single 1 (treeDeg t 2) +
          Finsupp.single 2 (greedyPath t 1).card =
        Finsupp.single 0 u + Finsupp.single 1 v + Finsupp.single 2 w ↔
        treeDeg t 1 = u ∧ treeDeg t 2 = v ∧ (greedyPath t 1).card = w := by
      constructor
      · intro h
        have h0 := DFunLike.congr_fun h 0
        have h1 := DFunLike.congr_fun h 1
        have h2 := DFunLike.congr_fun h 2
        simp only [Finsupp.add_apply, Finsupp.single_apply] at h0 h1 h2
        exact ⟨by simpa using h0, by simpa using h1, by simpa using h2⟩
      · rintro ⟨rfl, rfl, rfl⟩; rfl
    simp [heq_iff]
  have hc1 : (genF n).coeff m₁ =
      ((Finset.univ.filter fun t : CayleyTree n ↦
        treeDeg t 1 = a ∧ (greedyPath t 1).card = b ∧ treeDeg t 2 = c).card : ℚ) := by
    rw [genF_def, MvPolynomial.coeff_sum]
    simp_rw [m₁, hmon, Finset.sum_boole]
    congr 1; congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hc2 : (genF n).coeff m₂ =
      ((Finset.univ.filter fun t : CayleyTree n ↦
        treeDeg t 1 = a ∧ treeDeg t 2 = b ∧ (greedyPath t 1).card = c).card : ℚ) := by
    rw [genF_def, MvPolynomial.coeff_sum]
    simp_rw [m₂, hmon, Finset.sum_boole]
  have hswap_coeff : (genF n).coeff m₁ = (genF n).coeff m₂ := by
    conv_lhs => rw [← genF_swap n]
    have hren := MvPolynomial.coeff_rename_mapDomain (Equiv.swap (1 : Fin 3) 2)
      (Equiv.swap (1 : Fin 3) 2).injective (genF n) m₂
    have hmap : m₂.mapDomain (Equiv.swap (1 : Fin 3) 2) = m₁ := by
      dsimp only [m₁, m₂]
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
        Finsupp.mapDomain_single, Finsupp.mapDomain_single,
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
        Equiv.swap_apply_left, Equiv.swap_apply_right]
      abel
    rwa [hmap] at hren
  exact Nat.cast_injective (R := ℚ) (hc1.symm.trans (hswap_coeff.trans hc2))

/-- **Caraceni's distributional symmetry (pushforward-measure form)**: under the uniform probability
measure `uniformOn Set.univ` on `CayleyTree n`, the triples `(deg_1(T_n), |L_1(T_n)|, deg_2(T_n))`
and `(deg_1(T_n), deg_2(T_n), |L_1(T_n)|)` have identical pushforward laws on `ℕ × ℕ × ℕ`. -/
theorem map_uniform_cayleyTree_deg_greedyPath_eq (n : ℕ) :
    MeasureTheory.Measure.map
      (fun t : CayleyTree n ↦ (treeDeg t 1, (greedyPath t 1).card, treeDeg t 2))
      (ProbabilityTheory.uniformOn Set.univ) =
    MeasureTheory.Measure.map
      (fun t : CayleyTree n ↦ (treeDeg t 1, treeDeg t 2, (greedyPath t 1).card))
      (ProbabilityTheory.uniformOn Set.univ) := by
  classical
  let μ : MeasureTheory.Measure (CayleyTree n) := ProbabilityTheory.uniformOn Set.univ
  let f₁ : CayleyTree n → ℕ × ℕ × ℕ := fun t ↦ (treeDeg t 1, (greedyPath t 1).card, treeDeg t 2)
  let f₂ : CayleyTree n → ℕ × ℕ × ℕ := fun t ↦ (treeDeg t 1, treeDeg t 2, (greedyPath t 1).card)
  refine MeasureTheory.Measure.ext_of_singleton fun ⟨a, b, c⟩ ↦ ?_
  rw [MeasureTheory.Measure.map_apply (measurable_of_countable f₁) (MeasurableSet.singleton _),
    MeasureTheory.Measure.map_apply (measurable_of_countable f₂) (MeasurableSet.singleton _)]
  by_cases hne : Nonempty (CayleyTree n)
  · have hunif : ∀ S : Set (CayleyTree n),
        μ S = (S.toFinset.card : ENNReal) / (Fintype.card (CayleyTree n) : ENNReal) := fun S ↦ by
      rw [show μ = ProbabilityTheory.uniformOn Set.univ from rfl,
        ProbabilityTheory.uniformOn_univ,
        MeasureTheory.Measure.count_apply_finite _ (Set.toFinite S)]
      congr 2
      exact Finset.card_bij (fun x _ ↦ x) (fun x hx ↦ by simpa using hx)
        (fun _ _ _ _ h ↦ h) (fun x hx ↦ ⟨x, by simpa using hx, rfl⟩)
    rw [hunif, hunif]
    congr 2
    have hs1 : (f₁ ⁻¹' {(a, b, c)}).toFinset =
        Finset.univ.filter fun t : CayleyTree n ↦
          treeDeg t 1 = a ∧ (greedyPath t 1).card = b ∧ treeDeg t 2 = c := by
      ext t; simp [f₁]
    have hs2 : (f₂ ⁻¹' {(a, b, c)}).toFinset =
        Finset.univ.filter fun t : CayleyTree n ↦
          treeDeg t 1 = a ∧ treeDeg t 2 = b ∧ (greedyPath t 1).card = c := by
      ext t; simp [f₂]
    rw [hs1, hs2, card_filter_cayleyTree_deg_greedyPath_eq]
  · have hempty1 : f₁ ⁻¹' {(a, b, c)} = ∅ := by
      ext t; exact False.elim (hne ⟨t⟩)
    have hempty2 : f₂ ⁻¹' {(a, b, c)} = ∅ := by
      ext t; exact False.elim (hne ⟨t⟩)
    rw [hempty1, hempty2]

/-- **Caraceni's distributional symmetry (`IdentDistrib` form)**: under the uniform measure on
`CayleyTree n`, `(deg_1(T_n), |L_1(T_n)|, deg_2(T_n))` and `(deg_1(T_n), deg_2(T_n), |L_1(T_n)|)`
are identically distributed. -/
theorem identDistrib_cayleyTree_deg_greedyPath (n : ℕ) :
    ProbabilityTheory.IdentDistrib
      (fun t : CayleyTree n ↦ (treeDeg t 1, (greedyPath t 1).card, treeDeg t 2))
      (fun t : CayleyTree n ↦ (treeDeg t 1, treeDeg t 2, (greedyPath t 1).card))
      (ProbabilityTheory.uniformOn Set.univ)
      (ProbabilityTheory.uniformOn Set.univ) :=
  { aemeasurable_fst := (measurable_of_countable _).aemeasurable
    aemeasurable_snd := (measurable_of_countable _).aemeasurable
    map_eq := map_uniform_cayleyTree_deg_greedyPath_eq n }

end Papers.arxiv_2012_06358
