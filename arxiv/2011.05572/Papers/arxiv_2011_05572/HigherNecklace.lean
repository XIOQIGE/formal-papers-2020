module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor Hyde, "Euler characteristic of the
   space of real multivariate irreducible polynomials", Proc. Amer. Math. Soc. (2022-03-07),
   arXiv:2011.05572v1, https://arxiv.org/abs/2011.05572, https://doi.org/10.1090/proc/15849.
   Original paper copyright (c) 2020 Trevor Hyde, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.RationalHomotopy.Halperin
public import PaperLib.RingTheory.PowerSeries.BinomialEuler
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Papers.arxiv_2011_05572.BalancedBase
public import Papers.arxiv_2011_05572.PolyStratification

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Vector
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Higher Necklace Polynomials, Higher Cyclotomic Identity, and Cyclotomic Evaluations

This module formalizes Sections 2 and 4 of Trevor Hyde,
*Euler characteristic of the space of real multivariate irreducible polynomials*
(`arXiv:2011.05572v1`, `main.tex`).

## Main declarations

* `Papers.arxiv_2011_05572.polyCountPoly`, `Papers.arxiv_2011_05572.polyCountPoly_zero`,
  `Papers.arxiv_2011_05572.eval_polyCountPoly`,
  `Papers.arxiv_2011_05572.eval_one_polyCountPoly`,
  `Papers.arxiv_2011_05572.polyCountPoly_one_var`:
  The polynomials `P_{d,n}(x) ∈ ℚ[x]` counting monic degree-`d` polynomials in `n` variables,
  their evaluations at arbitrary scalars and at `1`, and their univariate specialization `x ^ d`.
* `Papers.arxiv_2011_05572.card_polyLe_fintype`,
  `Papers.arxiv_2011_05572.card_poly_eq_eval_polyCountPoly`:
  Finite-field point counts of `PolyLe d n K` and `Poly d n K`.
* `Papers.arxiv_2011_05572.higherNecklacePoly`,
  `Papers.arxiv_2011_05572.higher_cyclotomic_identity`,
  `Papers.arxiv_2011_05572.higher_cyclotomic_identity_unique`,
  `Papers.arxiv_2011_05572.higher_cyclotomic_identity_one_var`:
  The higher necklace polynomials `M_{d,n}(x) ∈ ℚ[x]`, the Higher Cyclotomic Identity in
  `(Polynomial ℚ)⟦X⟧`, uniqueness of its exponent sequence, and the classical `n = 1`
  cyclotomic identity.
* `Papers.arxiv_2011_05572.card_irr_eq_eval_higherNecklacePoly`,
  `Papers.arxiv_2011_05572.polyCountPoly_eq_sum_partitions`:
  Finite-field point counts of `Irr d n K` via unique factorization and the partition expansion
  expressing `P_{d,n}(x)` in terms of `M_{j,n}(x)`.
* `Papers.arxiv_2011_05572.eval_one_higherNecklacePoly`:
  Evaluation of `M_{d,n}(1)` for `d, n ≥ 1` (`n` if `d = 1`, and `0` otherwise).
* `Papers.arxiv_2011_05572.aeval_primitiveRoot_higherNecklacePoly_pow`,
  `Papers.arxiv_2011_05572.aeval_primitiveRoot_higherNecklacePoly_of_not_pow`,
  `Papers.arxiv_2011_05572.eventually_cyclotomic_dvd_higherNecklacePoly`:
  Evaluations of `M_{d,n}(ζ_p)` at primitive `p`-th roots of unity in terms of the balanced
  base-`p` expansion of `n`, and eventual divisibility of `M_{d,n}(x)` by `cyclotomic p ℚ`.

## Source correspondence

* Finite-field point counts and Equation `(2.3)` (`main.tex`, lines 235–248):
  `Papers.arxiv_2011_05572.polyCountPoly`,
  `Papers.arxiv_2011_05572.card_poly_eq_eval_polyCountPoly`,
  `Papers.arxiv_2011_05572.card_irr_eq_eval_higherNecklacePoly`,
  `Papers.arxiv_2011_05572.polyCountPoly_eq_sum_partitions`.
* Theorem 2.4 (`main.tex`, lines 303–309) and Theorem 1.6 (`main.tex`, lines 192–203):
  `Papers.arxiv_2011_05572.higherNecklacePoly`,
  `Papers.arxiv_2011_05572.higher_cyclotomic_identity`,
  `Papers.arxiv_2011_05572.higher_cyclotomic_identity_unique`,
  `Papers.arxiv_2011_05572.higher_cyclotomic_identity_one_var`.
* Equation `(3.1)` (`main.tex`, lines 387–390):
  `Papers.arxiv_2011_05572.eval_polyCountPoly`.
* Theorem 4.4 (`main.tex`, lines 476–487) and Theorem 1.5 (`main.tex`, lines 177–183):
  `Papers.arxiv_2011_05572.aeval_primitiveRoot_higherNecklacePoly_pow`,
  `Papers.arxiv_2011_05572.aeval_primitiveRoot_higherNecklacePoly_of_not_pow`,
  `Papers.arxiv_2011_05572.eventually_cyclotomic_dvd_higherNecklacePoly`.
* Proposition 4.7 (`main.tex`, lines 626–632):
  `Papers.arxiv_2011_05572.eval_one_higherNecklacePoly`.

## Formalization notes

In the proof of Theorem 4.4 (`main.tex`, lines 604 and 612), the base-`p` digit product
factorization is indexed over `k ≥ 0` rather than `k ≥ 1`; see `README.md` (`## Formalization
Notes`) and `Papers/arxiv_2011_05572/Counterexamples.lean`.
-/

@[expose] public section

open scoped PowerSeries Cyclotomic LinearAlgebra.Projectivization

namespace Papers.arxiv_2011_05572

/-! ### 1. Counting polynomials `P_{d,n}(x)` and basic evaluations -/

/-- The polynomial `P_{d,n}(x) ∈ ℚ[x]` interpolating the number of monic polynomials of total
degree `d` in `n` variables over a finite field, equal to `1` for `d = 0` and
`[Nat.choose (d + n) n]_x - [Nat.choose (d + n - 1) n]_x` for `1 ≤ d`. -/
noncomputable def polyCountPoly (d n : ℕ) : Polynomial ℚ :=
  if d = 0 then 1
  else (Polynomial.geomSumPoly (Nat.choose (d + n) n)).map (Int.castRingHom ℚ) -
    (Polynomial.geomSumPoly (Nat.choose (d + n - 1) n)).map (Int.castRingHom ℚ)

/-- Definitional expansion of `polyCountPoly`. -/
theorem polyCountPoly_def (d n : ℕ) :
    polyCountPoly d n =
      if d = 0 then 1
      else (Polynomial.geomSumPoly (Nat.choose (d + n) n)).map (Int.castRingHom ℚ) -
        (Polynomial.geomSumPoly (Nat.choose (d + n - 1) n)).map (Int.castRingHom ℚ) :=
  rfl

/-- In degree `0`, `polyCountPoly 0 n = 1`. -/
@[simp, grind =]
theorem polyCountPoly_zero (n : ℕ) : polyCountPoly 0 n = 1 := by
  simp [polyCountPoly_def]

/-- Expansion of `polyCountPoly d n` for `1 ≤ d` as a difference of geometric sum polynomials. -/
theorem polyCountPoly_of_one_le {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    polyCountPoly d n =
      (Polynomial.geomSumPoly (Nat.choose (d + n) n)).map (Int.castRingHom ℚ) -
        (Polynomial.geomSumPoly (Nat.choose (d + n - 1) n)).map (Int.castRingHom ℚ) := by
  have hd0 : d ≠ 0 := by omega
  simp [polyCountPoly_def, hd0]

private lemma aeval_map_int_geomSumPoly {L : Type*} [CommRing L] [Algebra ℚ L] (m : ℕ) (x : L) :
    Polynomial.aeval x ((Polynomial.geomSumPoly m).map (Int.castRingHom ℚ)) =
      ∑ i ∈ Finset.range m, x ^ i := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.geomSumPoly_def]
  have hring : (algebraMap ℚ L).comp (Int.castRingHom ℚ) = Int.castRingHom L :=
    Subsingleton.elim _ _
  rw [hring]
  change Polynomial.eval₂RingHom (Int.castRingHom L) x (∑ s ∈ Finset.range m, Polynomial.X ^ s) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

/-- Evaluation of `polyCountPoly d n` at an element `x` of a `ℚ`-algebra `L` for `1 ≤ d`. -/
theorem aeval_polyCountPoly {L : Type*} [CommRing L] [Algebra ℚ L] {d : ℕ} (hd : 1 ≤ d)
    (n : ℕ) (x : L) :
    Polynomial.aeval x (polyCountPoly d n) =
      (∑ i ∈ Finset.range (Nat.choose (d + n) n), x ^ i) -
        (∑ i ∈ Finset.range (Nat.choose (d + n - 1) n), x ^ i) := by
  rw [polyCountPoly_of_one_le hd n, map_sub, aeval_map_int_geomSumPoly, aeval_map_int_geomSumPoly]

/-- Evaluation of `polyCountPoly d n` at `x : ℚ` for `1 ≤ d` (Equation `(3.1)` / `eqn P exp`). -/
theorem eval_polyCountPoly {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (x : ℚ) :
    (polyCountPoly d n).eval x =
      (∑ i ∈ Finset.range (Nat.choose (d + n) n), x ^ i) -
        (∑ i ∈ Finset.range (Nat.choose (d + n - 1) n), x ^ i) := by
  simpa using aeval_polyCountPoly hd n x

/-- Evaluating `polyCountPoly d n` at `1` yields `(Nat.choose (d + n - 1) d : ℚ)` for `1 ≤ d`. -/
theorem eval_one_polyCountPoly {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (polyCountPoly d n).eval 1 = (Nat.choose (d + n - 1) d : ℚ) := by
  rw [polyCountPoly_of_one_le hd n, Polynomial.eval_sub]
  have heval1 : ∀ m : ℕ,
      ((Polynomial.geomSumPoly m).map (Int.castRingHom ℚ)).eval 1 = (m : ℚ) := by
    intro m
    have h := aeval_map_int_geomSumPoly m (1 : ℚ)
    simp only [Polynomial.coe_aeval_eq_eval, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one] at h
    exact h
  rw [heval1, heval1]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.choose_eq_zero_of_lt (by omega : d - 1 < d)]
  · have hdn : d + n = (d + n - 1) + 1 := by omega
    have hn1 : n = (n - 1) + 1 := by omega
    have hchoose : Nat.choose (d + n) n =
        Nat.choose (d + n - 1) (n - 1) + Nat.choose (d + n - 1) n := by
      conv_lhs => rw [hdn, hn1, Nat.choose_succ_succ]
      rw [Nat.succ_eq_add_one, ← hn1]
    have hsymm : Nat.choose (d + n - 1) (n - 1) = Nat.choose (d + n - 1) d := by
      rw [← Nat.choose_symm (by omega : n - 1 ≤ d + n - 1)]
      congr 1
      omega
    rw [hchoose, hsymm, Nat.cast_add]
    ring

private lemma eval_one_polyCountPoly_eq_multichoose (d n : ℕ) :
    (polyCountPoly d n).eval 1 = Ring.multichoose (n : ℚ) d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [eval_one_polyCountPoly hd n, Ring.multichoose_eq]
    have hcast : (n : ℚ) + (d : ℚ) - 1 = ((d + n - 1 : ℕ) : ℚ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add]
      ring
    rw [hcast, Ring.choose_natCast]

/-- In `n = 1` variable, `polyCountPoly d 1 = Polynomial.X ^ d` for every `d : ℕ`. -/
theorem polyCountPoly_one_var (d : ℕ) : polyCountPoly d 1 = Polynomial.X ^ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [polyCountPoly_of_one_le hd 1]
    have h1 : d + 1 - 1 = d := by omega
    rw [h1, Nat.choose_one_right, Nat.choose_one_right, Polynomial.geomSumPoly_succ,
      Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X]
    ring

/-! ### 2. Finite-field point counts of `PolyLe d n K` and `Poly d n K` -/

/-- Constructive finiteness of `PolyLe d n K` over a finite field `K`. -/
noncomputable instance instFintypePolyLe (d n : ℕ) (K : Type*) [Field K] [Fintype K] :
    Fintype (PolyLe d n K) := by
  have : Finite (MvPolyLe d n K) :=
    Finite.of_equiv (FinMonomLe d n → K) (mvPolyLeLinearEquiv d n K).symm.toEquiv
  exact @Fintype.ofFinite _ (Projectivization.finite_of_finite K (MvPolyLe d n K))

/-- Constructive finiteness of `Poly d n K` over a finite field `K`. -/
noncomputable instance instFintypePoly (d n : ℕ) (K : Type*) [Field K] [Fintype K] :
    Fintype (Poly d n K) :=
  Fintype.ofFinite (Poly d n K)

/-- Constructive finiteness of `Irr d n K` over a finite field `K`. -/
noncomputable instance instFintypeIrr (d n : ℕ) (K : Type*) [Field K] [Fintype K] :
    Fintype (Irr d n K) :=
  Fintype.ofFinite (Irr d n K)

/-- Over a finite field `K`, the cardinality of `PolyLe d n K` is the geometric sum
`∑ i ∈ Finset.range (Nat.choose (d + n) n), Fintype.card K ^ i`. -/
theorem card_polyLe_fintype (d n : ℕ) (K : Type*) [Field K] [Fintype K] :
    Fintype.card (PolyLe d n K) =
      ∑ i ∈ Finset.range (Nat.choose (d + n) n), Fintype.card K ^ i := by
  rw [Fintype.card_eq_nat_card]
  change Nat.card (ℙ K (MvPolyLe d n K)) = _
  rw [Projectivization.card_of_finrank K (MvPolyLe d n K) (finrank_mvPolyLe d n K)]
  simp only [← Fintype.card_eq_nat_card]

/-- Over a finite field `K`,
`(Fintype.card (Poly d n K) : ℚ) = (polyCountPoly d n).eval (Fintype.card K : ℚ)`. -/
theorem card_poly_eq_eval_polyCountPoly (d n : ℕ) (K : Type*) [Field K] [Fintype K] :
    (Fintype.card (Poly d n K) : ℚ) = (polyCountPoly d n).eval (Fintype.card K : ℚ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [polyCountPoly_zero, Polynomial.eval_one, Fintype.card_eq_nat_card]
    have huniv : Nat.card (Poly 0 n K) = Nat.card (PolyLe 0 n K) := by
      rw [poly_zero_eq_univ]
      exact Nat.card_congr (Equiv.Set.univ (PolyLe 0 n K))
    rw [huniv, ← Fintype.card_eq_nat_card, card_polyLe_fintype]
    simp
  · classical
    have hcomp : Fintype.card (Poly d n K) + Fintype.card (PolyLe (d - 1) n K) =
        Fintype.card (PolyLe d n K) := by
      rw [Fintype.card_eq_nat_card, poly_eq_compl_range_polyLeInclusion hd n K]
      let S := Set.range (polyLeInclusion (Nat.sub_le d 1) (n := n) (K := K))
      change Nat.card (Sᶜ : Set (PolyLe d n K)) + Fintype.card (PolyLe (d - 1) n K) =
        Fintype.card (PolyLe d n K)
      have hcard_compl :
          Nat.card (Sᶜ : Set (PolyLe d n K)) + Nat.card S = Fintype.card (PolyLe d n K) := by
        rw [← Fintype.card_eq_nat_card, ← Fintype.card_eq_nat_card,
          Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Set.mem_compl_iff _ _),
          Fintype.card_subtype_compl (fun x ↦ x ∈ S)]
        exact Nat.sub_add_cancel (Fintype.card_subtype_le (fun x ↦ x ∈ S))
      have hcard_range : Nat.card S = Fintype.card (PolyLe (d - 1) n K) := by
        rw [← Fintype.card_eq_nat_card]
        exact Fintype.card_congr
          (Equiv.ofInjective _ (polyLeInclusion_injective (Nat.sub_le d 1) (n := n) (K := K))).symm
      omega
    have hcast : (Fintype.card (Poly d n K) : ℚ) =
        (Fintype.card (PolyLe d n K) : ℚ) - (Fintype.card (PolyLe (d - 1) n K) : ℚ) := by
      have hq := congrArg (Nat.cast : ℕ → ℚ) hcomp
      rw [Nat.cast_add] at hq
      linarith
    rw [hcast, card_polyLe_fintype, card_polyLe_fintype,
      eval_polyCountPoly hd n (Fintype.card K : ℚ)]
    have hsub : d - 1 + n = d + n - 1 := by omega
    rw [hsub, Nat.cast_sum, Nat.cast_sum]
    simp

/-! ### 3. Higher necklace polynomials and the Higher Cyclotomic Identity -/

/-- The `d`-th higher necklace polynomial `M_{d,n}(x) ∈ ℚ[x]` in `n` variables, defined via
unique Euler-product exponent extraction from the sequence `k ↦ polyCountPoly k n`. -/
noncomputable def higherNecklacePoly (d n : ℕ) : Polynomial ℚ :=
  PowerSeries.eulerProdExponent (fun k : ℕ ↦ polyCountPoly k n) d

/-- Definitional expansion of `higherNecklacePoly`. -/
theorem higherNecklacePoly_def (d n : ℕ) :
    higherNecklacePoly d n = PowerSeries.eulerProdExponent (fun k : ℕ ↦ polyCountPoly k n) d :=
  rfl

/-- In degree `0`, `higherNecklacePoly 0 n = 0`. -/
@[simp, grind =]
theorem higherNecklacePoly_zero (n : ℕ) : higherNecklacePoly 0 n = 0 :=
  PowerSeries.eulerProdExponent_zero _

/-- **Higher Cyclotomic Identity** (`thm higher cyclo`, `thm higher cyclo intro`): for every `n`,
`∑_{d ≥ 0} P_{d,n}(x) t^d = ∏_{j ≥ 1} (1 - t^j)^{-M_{j,n}(x)}` in `(Polynomial ℚ)⟦X⟧`. -/
theorem higher_cyclotomic_identity (n : ℕ) :
    PowerSeries.mk (fun d ↦ polyCountPoly d n) =
      PowerSeries.eulerProdBinomial (fun j ↦ higherNecklacePoly j n) :=
  PowerSeries.mk_eq_eulerProdBinomial_eulerProdExponent
    (fun d ↦ polyCountPoly d n) (polyCountPoly_zero n)

/-- Uniqueness of the exponent sequence in the Higher Cyclotomic Identity. -/
theorem higher_cyclotomic_identity_unique (n : ℕ) {b : ℕ → Polynomial ℚ} (hb0 : b 0 = 0)
    (hb : PowerSeries.mk (fun d ↦ polyCountPoly d n) = PowerSeries.eulerProdBinomial b) :
    b = fun j ↦ higherNecklacePoly j n :=
  PowerSeries.eq_eulerProdExponent_of_eq hb0 hb

/-- Classical cyclotomic identity (`n = 1` specialization of the Higher Cyclotomic Identity). -/
theorem higher_cyclotomic_identity_one_var :
    PowerSeries.mk (fun d ↦ (Polynomial.X : Polynomial ℚ) ^ d) =
      PowerSeries.eulerProdBinomial (fun j ↦ higherNecklacePoly j 1) := by
  simpa [polyCountPoly_one_var] using higher_cyclotomic_identity 1

/-! ### 4. Partition expansion and finite-field point counts of `Irr d n K` -/

/-- **Equation (2.3)** (`eqn unique fac polys`): `polyCountPoly d n` expands over partitions `μ` of
`d` as `∑ μ : Nat.Partition d, ∏ j ∈ range d, Ring.multichoose (M_{j+1,n}) (μ.parts.count (j+1))`.
-/
theorem polyCountPoly_eq_sum_partitions (d n : ℕ) :
    polyCountPoly d n =
      ∑ μ : Nat.Partition d,
        PowerSeries.partitionMultichooseProd (fun j ↦ higherNecklacePoly j n) μ := by
  rw [← PowerSeries.coeff_eulerProdBinomial, ← higher_cyclotomic_identity n, PowerSeries.coeff_mk]

private lemma card_partitionIrrSpace_eq (d n : ℕ) (K : Type*) [Field K] [Fintype K]
    (μ : Nat.Partition d) [Fintype (PartitionIrrSpace d n K μ)] :
    (Fintype.card (PartitionIrrSpace d n K μ) : ℚ) =
      PowerSeries.partitionMultichooseProd (fun j ↦ (Fintype.card (Irr j n K) : ℚ)) μ := by
  classical
  rw [PowerSeries.partitionMultichooseProd_def, Fintype.card_eq_nat_card, Nat.card_pi,
    Fin.prod_univ_eq_prod_range (fun j ↦
      Nat.card (Sym (Irr (j + 1) n K) (μ.parts.count (j + 1)))),
    Nat.cast_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Fintype.card_eq_nat_card, Sym.card_sym_eq_choose]
  by_cases hcnt : μ.parts.count (j + 1) = 0
  · simp [hcnt]
  · rw [Ring.multichoose_eq]
    have hcast : (Fintype.card (Irr (j + 1) n K) : ℚ) + (μ.parts.count (j + 1) : ℚ) - 1 =
        ((Fintype.card (Irr (j + 1) n K) + μ.parts.count (j + 1) - 1 : ℕ) : ℚ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add]
      ring
    rw [hcast, Ring.choose_natCast]

/-- Over a finite field `K`,
`(Fintype.card (Irr d n K) : ℚ) = (higherNecklacePoly d n).eval (Fintype.card K : ℚ)`. -/
theorem card_irr_eq_eval_higherNecklacePoly (d n : ℕ) (K : Type*) [Field K] [Fintype K] :
    (Fintype.card (Irr d n K) : ℚ) = (higherNecklacePoly d n).eval (Fintype.card K : ℚ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : IsEmpty (Irr 0 n K) := Set.isEmpty_coe_sort.mpr (irr_zero_eq_empty n K)
    rw [Fintype.card_eq_zero, higherNecklacePoly_zero]
    simp
  · classical
    let q : ℚ := Fintype.card K
    let b₁ : ℕ → ℚ := fun j ↦ (Fintype.card (Irr j n K) : ℚ)
    let b₂ : ℕ → ℚ := fun j ↦ (higherNecklacePoly j n).eval q
    have heuler : PowerSeries.eulerProdBinomial b₁ = PowerSeries.eulerProdBinomial b₂ := by
      ext m
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · have h1 : PowerSeries.coeff m (PowerSeries.eulerProdBinomial b₁) =
            (polyCountPoly m n).eval q := by
          rw [PowerSeries.coeff_eulerProdBinomial, ← card_poly_eq_eval_polyCountPoly m n K,
            Fintype.card_congr (ufdDecompositionEquiv m n hm K).symm, Fintype.card_sigma,
            Nat.cast_sum]
          exact Finset.sum_congr rfl fun μ _ ↦ (card_partitionIrrSpace_eq m n K μ).symm
        have hmap := congrArg (PowerSeries.coeff m)
          (congrArg (PowerSeries.map (Polynomial.evalRingHom q)) (higher_cyclotomic_identity n))
        rw [PowerSeries.map_eulerProdBinomial, PowerSeries.coeff_map, PowerSeries.coeff_mk] at hmap
        exact h1.trans hmap
    exact PowerSeries.eq_of_eulerProdBinomial_eq heuler hd

/-! ### 5. Evaluation at `x = 1` (Proposition 4.7) -/

/-- **Proposition 4.7** (`prop eval 1`): for `d, n ≥ 1`,
`(higherNecklacePoly d n).eval 1 = if d = 1 then (n : ℚ) else 0`. -/
theorem eval_one_higherNecklacePoly {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    (higherNecklacePoly d n).eval 1 = if d = 1 then (n : ℚ) else 0 := by
  have h1 : PowerSeries.mk (fun k ↦ (polyCountPoly k n).eval 1) =
      PowerSeries.eulerProdBinomial (fun j ↦ (higherNecklacePoly j n).eval 1) := by
    have hmap := congrArg (PowerSeries.map (Polynomial.evalRingHom (1 : ℚ)))
      (higher_cyclotomic_identity n)
    rw [PowerSeries.map_eulerProdBinomial] at hmap
    refine Eq.trans ?_ hmap
    ext k
    simp
  have h2 : PowerSeries.mk (fun k ↦ (polyCountPoly k n).eval 1) =
      PowerSeries.eulerProdBinomial (Function.update (0 : ℕ → ℚ) 1 (n : ℚ)) := by
    rw [PowerSeries.eulerProdBinomial_update_zero 1 one_ne_zero (n : ℚ),
      PowerSeries.invOneSubXPowBinomial_one_left]
    ext k
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_invOneSubPowBinomial,
      eval_one_polyCountPoly_eq_multichoose]
  have heq : PowerSeries.eulerProdBinomial (fun j ↦ (higherNecklacePoly j n).eval 1) =
      PowerSeries.eulerProdBinomial (Function.update (0 : ℕ → ℚ) 1 (n : ℚ)) :=
    h1.symm.trans h2
  have hval := PowerSeries.eq_of_eulerProdBinomial_eq heq hd
  have hupd : Function.update (0 : ℕ → ℚ) 1 (n : ℚ) d = if d = 1 then (n : ℚ) else 0 := by
    by_cases hd1 : d = 1
    · subst hd1
      have : n - 1 + 1 = n := Nat.sub_add_cancel hn
      simp
    · rw [Function.update_of_ne hd1]
      simp [hd1]
  exact hval.trans hupd

/-! ### 6. Evaluations at prime-order roots of unity and cyclotomic divisibility (Theorem 4.4) -/

private lemma eulerProdBinomial_sum_range {R : Type*} [CommRing R] [BinomialRing R]
    (m : ℕ) (f : ℕ → ℕ → R) :
    PowerSeries.eulerProdBinomial (∑ u ∈ Finset.range m, f u) =
      ∏ u ∈ Finset.range m, PowerSeries.eulerProdBinomial (f u) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ, PowerSeries.eulerProdBinomial_add, ih]

private lemma div_pow_sub_mul_pow_eq_sub {p d u a : ℕ} (hp : 0 < p) (ha : a * p ^ u ≤ d) :
    (d - a * p ^ u) / p ^ u = d / p ^ u - a := by
  have ha_le : a ≤ d / p ^ u := (Nat.le_div_iff_mul_le (pow_pos hp u)).mpr ha
  have hdecomp : d = d % p ^ u + (d / p ^ u - a) * p ^ u + a * p ^ u := by
    have h2 := Nat.div_add_mod d (p ^ u)
    have hmul : (d / p ^ u - a) * p ^ u + a * p ^ u = p ^ u * (d / p ^ u) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel ha_le, mul_comm]
    omega
  have hsub : d - a * p ^ u = d % p ^ u + (d / p ^ u - a) * p ^ u := by omega
  rw [hsub, Nat.add_mul_div_right _ _ (pow_pos hp u),
    Nat.div_eq_of_lt (Nat.mod_lt _ (pow_pos hp u)), zero_add]

private lemma div_pow_sub_mod_mul_pow_self {p d u : ℕ} (hp : 0 < p) :
    ((d - ((d / p ^ u) % p) * p ^ u) / p ^ u) % p = 0 := by
  have hmul_le : ((d / p ^ u) % p) * p ^ u ≤ d :=
    le_trans (Nat.mul_le_mul_right _ (Nat.mod_le _ _)) (Nat.div_mul_le_self d (p ^ u))
  rw [div_pow_sub_mul_pow_eq_sub hp hmul_le]
  have hdiv_mod : d / p ^ u - (d / p ^ u) % p = p * ((d / p ^ u) / p) := by
    have := Nat.div_add_mod (d / p ^ u) p
    omega
  rw [hdiv_mod, Nat.mul_mod_right]

private lemma div_pow_sub_mod_mul_pow_ne {p d u v : ℕ} (hp : 0 < p) (hvu : v ≠ u) :
    ((d - ((d / p ^ u) % p) * p ^ u) / p ^ v) % p = (d / p ^ v) % p := by
  let a₀ : ℕ := (d / p ^ u) % p
  have hmul_le : a₀ * p ^ u ≤ d :=
    le_trans (Nat.mul_le_mul_right _ (Nat.mod_le _ _)) (Nat.div_mul_le_self d (p ^ u))
  rcases lt_trichotomy v u with hlt | rfl | hgt
  · have hpow : p ^ u = p ^ (u - v) * p ^ v := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlt)]
    have hd_eq : d = (d - a₀ * p ^ u) + (a₀ * p ^ (u - v)) * p ^ v := by
      calc
        d = (d - a₀ * p ^ u) + a₀ * p ^ u := (Nat.sub_add_cancel hmul_le).symm
        _ = (d - a₀ * p ^ u) + (a₀ * p ^ (u - v)) * p ^ v := by rw [hpow]; ring
    have hdiv_v : d / p ^ v = (d - a₀ * p ^ u) / p ^ v + a₀ * p ^ (u - v) := by
      conv_lhs => rw [hd_eq]
      exact Nat.add_mul_div_right _ _ (pow_pos hp v)
    rw [hdiv_v, Nat.add_mod]
    have hp_dvd : p ∣ a₀ * p ^ (u - v) :=
      dvd_mul_of_dvd_right (dvd_pow_self p (by omega : u - v ≠ 0)) a₀
    rw [Nat.dvd_iff_mod_eq_zero.mp hp_dvd, add_zero, Nat.mod_mod]
  · exact absurd rfl hvu
  · obtain ⟨w, rfl⟩ : ∃ w, v = u + (w + 1) := ⟨v - u - 1, by omega⟩
    rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      div_pow_sub_mul_pow_eq_sub hp hmul_le]
    have hsub_u : d / p ^ u - a₀ = ((d / p ^ u) / p) * p := by
      have hdiv_mod := Nat.div_add_mod (d / p ^ u) p
      have hmul_comm : p * (d / p ^ u / p) = (d / p ^ u / p) * p := mul_comm _ _
      dsimp [a₀]
      omega
    rw [hsub_u, pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ hp,
      Nat.div_div_eq_div_mul]

private lemma div_pow_sub_mul_pow_mod_ne_zero {p d u a : ℕ} (hp : 0 < p) (ha : a < p)
    (hle : a * p ^ u ≤ d) (hne : a ≠ (d / p ^ u) % p) :
    ((d - a * p ^ u) / p ^ u) % p ≠ 0 := by
  rw [div_pow_sub_mul_pow_eq_sub hp hle]
  have ha_le : a ≤ d / p ^ u := (Nat.le_div_iff_mul_le (pow_pos hp u)).mpr hle
  have hdm := Nat.div_add_mod (d / p ^ u) p
  have hmod_lt : (d / p ^ u) % p < p := Nat.mod_lt _ hp
  intro hzero
  obtain ⟨q, hq⟩ := Nat.dvd_iff_mod_eq_zero.mpr hzero
  rcases lt_trichotomy q (d / p ^ u / p) with hlt | rfl | hgt
  · have hmul_le : p * (q + 1) ≤ p * (d / p ^ u / p) := Nat.mul_le_mul_left p hlt
    rw [Nat.mul_add, mul_one] at hmul_le
    omega
  · omega
  · have hmul_le : p * (d / p ^ u / p + 1) ≤ p * q := Nat.mul_le_mul_left p hgt
    rw [Nat.mul_add, mul_one] at hmul_le
    omega

private lemma mk_pComp_mul_prod_geomSum_eq_mk_one {L : Type*} [CommRing L] (p : ℕ) (hp : 0 < p)
    (S : Finset ℕ) :
    PowerSeries.mk (fun d : ℕ ↦
        if ∀ u ∈ S, (d / p ^ u) % p = 0 then (1 : L) else 0) *
      (∏ u ∈ S, ∑ a ∈ Finset.range p, (PowerSeries.X : L⟦X⟧) ^ (a * p ^ u)) =
      PowerSeries.mk 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    ext d
    simp
  | insert u S hu ih =>
    rw [Finset.prod_insert hu, ← mul_assoc]
    have hstep :
        PowerSeries.mk (fun d : ℕ ↦
            if ∀ v ∈ insert u S, (d / p ^ v) % p = 0 then (1 : L) else 0) *
          (∑ a ∈ Finset.range p, (PowerSeries.X : L⟦X⟧) ^ (a * p ^ u)) =
        PowerSeries.mk (fun d : ℕ ↦
            if ∀ v ∈ S, (d / p ^ v) % p = 0 then (1 : L) else 0) := by
      ext d
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk]
      let r₀ : ℕ := ((d / p ^ u) % p) * p ^ u
      let s₀ : ℕ := d - r₀
      have hr₀_le : r₀ ≤ d :=
        le_trans (Nat.mul_le_mul_right _ (Nat.mod_le _ _)) (Nat.div_mul_le_self d (p ^ u))
      have hmem₀ : (s₀, r₀) ∈ Finset.antidiagonal d :=
        Finset.mem_antidiagonal.mpr (Nat.sub_add_cancel hr₀_le)
      rw [Finset.sum_eq_single (s₀, r₀)]
      · rw [PowerSeries.coeff_mk, map_sum]
        simp only [PowerSeries.coeff_X_pow]
        have hgeom : (∑ a ∈ Finset.range p, if r₀ = a * p ^ u then (1 : L) else 0) = 1 := by
          rw [Finset.sum_eq_single ((d / p ^ u) % p)]
          · simp [r₀]
          · intro a _ ha
            have hne : r₀ ≠ a * p ^ u :=
              fun h ↦ ha (Nat.mul_right_cancel (pow_pos hp u) h.symm)
            simp [hne]
          · intro hnot
            exact absurd (Finset.mem_range.mpr (Nat.mod_lt _ hp)) hnot
        rw [hgeom, mul_one]
        congr 1
        refine propext ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
        · have hv' := h v (Finset.mem_insert_of_mem hv)
          rwa [div_pow_sub_mod_mul_pow_ne hp (fun hvu ↦ hu (by rwa [← hvu]))] at hv'
        · rcases Finset.mem_insert.mp hv with rfl | hvS
          · exact div_pow_sub_mod_mul_pow_self hp
          · rw [div_pow_sub_mod_mul_pow_ne hp (fun hvu ↦ hu (by rwa [← hvu]))]
            exact h v hvS
      · intro x hx hne
        rw [Finset.mem_antidiagonal] at hx
        have hx2_ne : x.2 ≠ r₀ := by
          intro h2
          apply hne
          ext <;> dsimp <;> omega
        rw [PowerSeries.coeff_mk, map_sum]
        simp only [PowerSeries.coeff_X_pow]
        by_cases hex : ∃ a ∈ Finset.range p, x.2 = a * p ^ u
        · obtain ⟨a, ha, hax⟩ := hex
          have ha_ne : a ≠ (d / p ^ u) % p := fun h ↦ hx2_ne (by rw [hax, h])
          have hle : a * p ^ u ≤ d := by omega
          have hnonzero := div_pow_sub_mul_pow_mod_ne_zero hp (Finset.mem_range.mp ha) hle ha_ne
          have hx1_eq : x.1 = d - a * p ^ u := by omega
          have hnot_all : ¬ ∀ v ∈ insert u S, (x.1 / p ^ v) % p = 0 := fun hall ↦
            hnonzero (hx1_eq ▸ hall u (Finset.mem_insert_self u S))
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_all, zero_mul]
        · push Not at hex
          have hsum0 : (∑ a ∈ Finset.range p, if x.2 = a * p ^ u then (1 : L) else 0) = 0 :=
            Finset.sum_eq_zero fun a ha ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hex a ha)
          rw [hsum0, mul_zero]
      · intro hnot
        exact absurd hmem₀ hnot
    rw [hstep, ih]

private lemma balanced_not_digit_max_of_ge {p n : ℕ} (hp : p.Prime) {k : List ℕ}
    (hk : IsBalancedBaseExpansion p n k) (hn : 1 ≤ n) :
    ∀ u : ℕ, k.sum ≤ u → (n / p ^ u) % p ≠ p - 1 := by
  let I : ℕ → Prop := fun u ↦ (n / p ^ u) % p = p - 1
  have hstep : ∀ u : ℕ, k.sum + 1 ≤ u → (I u ↔ I (u + 1)) := by
    intro u hu
    have hu1_not : u + 1 ∉ k := fun hmem ↦
      not_lt_of_ge (List.le_sum_of_mem hmem) (by omega)
    have hcoeff0 : balancedCoeff k (u + 1) = 0 := balancedCoeff_eq_zero_of_not_mem hu1_not
    rw [balancedCoeff_eq_sub_indicator hp.two_le hk (u + 1)] at hcoeff0
    simp only [Nat.add_pos_right _ zero_lt_one, Nat.add_sub_cancel, true_and] at hcoeff0
    by_cases h1 : I u <;> by_cases h2 : I (u + 1) <;> simp_all [I]
  have hge_succ : ∀ u : ℕ, k.sum + 1 ≤ u → ¬ I u := by
    intro u hu hIu
    have hshift : ∀ t : ℕ, I (u + t) := by
      intro t
      induction t with
      | zero => simpa using hIu
      | succ t ih => exact (hstep (u + t) (by omega)).mp ih
    have hbig := hshift (n + 1)
    have hlt_pow : n < p ^ (u + (n + 1)) :=
      lt_of_lt_of_le (by omega) (Nat.lt_pow_self hp.one_lt).le
    have hdiv0 : n / p ^ (u + (n + 1)) = 0 := Nat.div_eq_of_lt hlt_pow
    have hne : (0 : ℕ) % p ≠ p - 1 := by rw [Nat.zero_mod]; have := hp.two_le; omega
    exact hne (by simpa [I, hdiv0] using hbig)
  have hnot_sum : ¬ I k.sum := by
    have hkne : k ≠ [] := by
      rintro rfl
      have hn0 : (n : ℤ) = 0 := by simpa [isBalancedBaseExpansion_def] using hk.2.2
      omega
    have hklen_pos : 0 < k.length := List.length_pos_of_ne_nil hkne
    let u₀ : ℕ := k[k.length - 1]
    have hodd_last : Odd (k.length - 1) := by
      obtain ⟨m, hm⟩ := even_iff_exists_two_mul.mp hk.1
      rw [hm] at hklen_pos ⊢
      refine ⟨m - 1, ?_⟩
      omega
    have hlast_coeff : balancedCoeff k u₀ = 1 := by
      have hget := balancedCoeff_get hk.2.1 ⟨k.length - 1, Nat.sub_lt hklen_pos zero_lt_one⟩
      dsimp only [Fin.getElem_fin] at hget
      dsimp only [u₀]
      rw [hget]
      exact hodd_last.add_one.neg_one_pow
    have hnot_u₀ : ¬ I u₀ := by
      intro hIu₀
      rw [balancedCoeff_eq_sub_indicator hp.two_le hk u₀] at hlast_coeff
      simp only [I] at hIu₀
      simp only [hIu₀, ↓reduceIte] at hlast_coeff
      split_ifs at hlast_coeff <;> omega
    have hle_sum : u₀ ≤ k.sum :=
      List.le_sum_of_mem (List.getElem_mem (Nat.sub_lt hklen_pos zero_lt_one))
    have hstep_gt : ∀ u : ℕ, u₀ < u → (I (u - 1) ↔ I u) := by
      intro u hu
      have hnot_mem : u ∉ k := by
        intro hmem
        obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
        have hle_last : k[i] ≤ u₀ := by
          rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hi) with hidx | hidx
          · simp [u₀, hidx]
          · exact ((List.pairwise_iff_getElem.mp hk.2.1) i (k.length - 1) hi
              (Nat.sub_lt hklen_pos zero_lt_one) hidx).le
        omega
      have hcoeff0 : balancedCoeff k u = 0 := balancedCoeff_eq_zero_of_not_mem hnot_mem
      rw [balancedCoeff_eq_sub_indicator hp.two_le hk u] at hcoeff0
      have hupos : 0 < u := by omega
      simp only [hupos, true_and] at hcoeff0
      by_cases h1 : I (u - 1) <;> by_cases h2 : I u <;> simp_all [I]
    have hnot_ge_u₀ : ∀ t : ℕ, ¬ I (u₀ + t) := by
      intro t
      induction t with
      | zero => simpa using hnot_u₀
      | succ t ih =>
        intro hsucc
        have hprev := (hstep_gt (u₀ + t + 1) (by omega)).mpr hsucc
        exact ih (by simpa using hprev)
    have hsum_eq : u₀ + (k.sum - u₀) = k.sum := Nat.add_sub_cancel' hle_sum
    rw [← hsum_eq]
    exact hnot_ge_u₀ (k.sum - u₀)
  intro u hu
  rcases eq_or_lt_of_le hu with rfl | hgt
  · exact hnot_sum
  · exact hge_succ u (by omega)

private lemma aeval_primitiveRoot_higherNecklacePoly_eq {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    {k : List ℕ} (hk : IsBalancedBaseExpansion p n k) {L : Type*} [Field L] [CharZero L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) {j : ℕ} (hj : 1 ≤ j) :
    Polynomial.aeval ζ (higherNecklacePoly j n) =
      ∑ e ∈ Finset.range (k.sum + 1), if j = p ^ e then (balancedCoeff k e : L) else 0 := by
  classical
  have hp : p.Prime := Fact.out
  have hζp : ζ ^ p = 1 := hζ.pow_eq_one
  have hζ1 : ζ ≠ 1 := hζ.ne_one hp.one_lt
  let M : ℕ := k.sum + 1
  let I : ℕ → Prop := fun u ↦ (n / p ^ u) % p = p - 1
  have hnotI_ge : ∀ u : ℕ, k.sum ≤ u → ¬ I u := balanced_not_digit_max_of_ge hp hk hn
  let S : Finset ℕ := (Finset.range k.sum).filter I
  have hpcomp_iff : ∀ d : ℕ, IsPComplementary p d n ↔ ∀ u ∈ S, (d / p ^ u) % p = 0 := by
    intro d
    have hdigits_n : ∀ u : ℕ, (n / p ^ u) % p = 0 ∨ (n / p ^ u) % p = p - 1 :=
      (forall_digits_eq_zero_or_sub_one_iff hp.two_le).mp
        ((hasBalancedBaseExpansion_iff_digits hp.two_le).mp ⟨k, hk⟩)
    refine ⟨fun hcomp u hu ↦ ?_, fun hall u ↦ ?_⟩
    · have hIu : I u := (Finset.mem_filter.mp hu).2
      have hne0 : (n / p ^ u) % p ≠ 0 := by
        dsimp [I] at hIu
        have := hp.two_le
        omega
      exact (hcomp u).resolve_right hne0
    · by_cases hu_lt : u < k.sum
      · by_cases hIu : I u
        · exact Or.inl (hall u (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu_lt, hIu⟩))
        · exact Or.inr ((hdigits_n u).resolve_right hIu)
      · exact Or.inr ((hdigits_n u).resolve_right (hnotI_ge u (by omega)))
  let β : ℕ → L := fun r ↦
    ∑ e ∈ Finset.range M, if r = p ^ e then (balancedCoeff k e : L) else 0
  have heuler_neg :
      PowerSeries.eulerProdBinomial (-β) =
        ∏ u ∈ Finset.range k.sum,
          (if I u then ∑ a ∈ Finset.range p, (PowerSeries.X : L⟦X⟧) ^ (a * p ^ u) else 1) := by
    have hneg_sum : -β = ∑ u ∈ Finset.range M,
        Function.update (0 : ℕ → L) (p ^ u) (-(balancedCoeff k u : L)) := by
      ext r
      simp only [β, Pi.neg_apply, Finset.sum_apply, Function.update_apply, Pi.zero_apply,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      split_ifs <;> simp
    rw [hneg_sum, eulerProdBinomial_sum_range]
    have hfactor : ∀ u ∈ Finset.range M,
        PowerSeries.eulerProdBinomial
          (Function.update (0 : ℕ → L) (p ^ u) (-(balancedCoeff k u : L))) =
        PowerSeries.invOneSubXPowBinomial (p ^ u) (pow_ne_zero u hp.ne_zero)
          (if I u then (1 : L) else 0) *
        PowerSeries.invOneSubXPowBinomial (p ^ u) (pow_ne_zero u hp.ne_zero)
          (-(if 0 < u ∧ I (u - 1) then (1 : L) else 0)) := by
      intro u _
      rw [PowerSeries.eulerProdBinomial_update_zero (p ^ u) (pow_ne_zero u hp.ne_zero),
        ← PowerSeries.invOneSubXPowBinomial_add]
      congr 1
      have hbc := congrArg (Int.cast : ℤ → L) (balancedCoeff_eq_sub_indicator hp.two_le hk u)
      simp only [Int.cast_sub, apply_ite (Int.cast : ℤ → L), Int.cast_one, Int.cast_zero] at hbc
      rw [hbc]
      ring
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib]
    have hprod1 :
        (∏ u ∈ Finset.range M,
          PowerSeries.invOneSubXPowBinomial (p ^ u) (pow_ne_zero u hp.ne_zero)
            (if I u then (1 : L) else 0)) =
        ∏ u ∈ Finset.range k.sum,
          PowerSeries.invOneSubXPowBinomial (p ^ u) (pow_ne_zero u hp.ne_zero)
            (if I u then (1 : L) else 0) := by
      dsimp [M]
      rw [Finset.prod_range_succ,
        ite_eq_right_iff.mpr fun h ↦ absurd h (hnotI_ge k.sum le_rfl),
        PowerSeries.invOneSubXPowBinomial_zero, mul_one]
    have hprod2 :
        (∏ u ∈ Finset.range M,
          PowerSeries.invOneSubXPowBinomial (p ^ u) (pow_ne_zero u hp.ne_zero)
            (-(if 0 < u ∧ I (u - 1) then (1 : L) else 0))) =
        ∏ u ∈ Finset.range k.sum,
          PowerSeries.invOneSubXPowBinomial (p ^ (u + 1)) (pow_ne_zero (u + 1) hp.ne_zero)
            (-(if I u then (1 : L) else 0)) := by
      dsimp [M]
      rw [Finset.prod_range_succ']
      simp
    rw [hprod1, hprod2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    by_cases hIu : I u
    · simp only [hIu, ↓reduceIte, PowerSeries.invOneSubXPowBinomial_neg_one]
      have hgeom : (1 - (PowerSeries.X : L⟦X⟧) ^ (p ^ (u + 1))) =
          (1 - (PowerSeries.X : L⟦X⟧) ^ (p ^ u)) *
            ∑ a ∈ Finset.range p, (PowerSeries.X : L⟦X⟧) ^ (a * p ^ u) := by
        have hmul_geom := mul_neg_geom_sum ((PowerSeries.X : L⟦X⟧) ^ (p ^ u)) p
        have hpow_eq : ((PowerSeries.X : L⟦X⟧) ^ (p ^ u)) ^ p =
            (PowerSeries.X : L⟦X⟧) ^ (p ^ (u + 1)) := by
          rw [← pow_mul, ← pow_succ]
        rw [hpow_eq] at hmul_geom
        rw [← hmul_geom]
        congr 1
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← pow_mul, mul_comm]
      rw [hgeom, ← mul_assoc, PowerSeries.invOneSubXPowBinomial_one, one_mul]
    · simp [hIu]
  let c : ℕ → L := fun d ↦ ∑ i ∈ Finset.range (Nat.choose (d + n) n), ζ ^ i
  let F : L⟦X⟧ := PowerSeries.mk fun d ↦ Polynomial.aeval ζ (polyCountPoly d n)
  have hF_eq : F = (1 - PowerSeries.X) * PowerSeries.mk c := by
    ext d
    rcases d with _ | m
    · simp [F, c, polyCountPoly_zero, Nat.choose_self]
    · rw [PowerSeries.coeff_mk, aeval_polyCountPoly (Nat.succ_pos m) n ζ,
        sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_mk]
      simp [c]
  have hc_eq : PowerSeries.mk c =
      PowerSeries.mk fun d : ℕ ↦ if ∀ u ∈ S, (d / p ^ u) % p = 0 then (1 : L) else 0 := by
    ext d
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    dsimp [c]
    rw [geom_sum_choose_add_eq_ite hζp hζ1 ⟨k, hk⟩]
    simp [hpcomp_iff]
  have hprod_one : F * PowerSeries.eulerProdBinomial (-β) = 1 := by
    rw [hF_eq, hc_eq, mul_assoc, heuler_neg, ← Finset.prod_filter]
    change (1 - PowerSeries.X) *
      (PowerSeries.mk (fun d : ℕ ↦ if ∀ u ∈ S, (d / p ^ u) % p = 0 then (1 : L) else 0) *
        ∏ u ∈ S, ∑ a ∈ Finset.range p, (PowerSeries.X : L⟦X⟧) ^ (a * p ^ u)) = 1
    rw [mk_pComp_mul_prod_geomSum_eq_mk_one p hp.pos S, mul_comm,
      PowerSeries.mk_one_mul_one_sub_eq_one]
  have hF_euler : F = PowerSeries.eulerProdBinomial β := by
    calc
      F = F * (PowerSeries.eulerProdBinomial (-β) * PowerSeries.eulerProdBinomial β) := by
        rw [PowerSeries.eulerProdBinomial_neg_mul, mul_one]
      _ = (F * PowerSeries.eulerProdBinomial (-β)) * PowerSeries.eulerProdBinomial β := by
        rw [mul_assoc]
      _ = PowerSeries.eulerProdBinomial β := by rw [hprod_one, one_mul]
  have hmap := congrArg (PowerSeries.map (Polynomial.aeval ζ).toRingHom)
    (higher_cyclotomic_identity n)
  rw [PowerSeries.map_eulerProdBinomial] at hmap
  have hF_map : F = PowerSeries.eulerProdBinomial
      (fun r ↦ Polynomial.aeval ζ (higherNecklacePoly r n)) := by
    refine Eq.trans ?_ hmap
    ext r
    simp [F]
  exact PowerSeries.eq_of_eulerProdBinomial_eq (hF_map.symm.trans hF_euler) hj

/-- **Theorem 4.4 (first part)** and **Theorem 1.5 (first part)** (`thm balanced`,
`thm neck eval intro`): for a prime `p`, `n ≥ 1` with balanced base-`p` expansion `k`, and a
primitive `p`-th root of unity `ζ` in a characteristic-zero field `L`,
`Polynomial.aeval ζ (higherNecklacePoly (p ^ e) n) = balancedCoeff k e`. -/
theorem aeval_primitiveRoot_higherNecklacePoly_pow {p e n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    {k : List ℕ} (hk : IsBalancedBaseExpansion p n k) {L : Type*} [Field L] [CharZero L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) :
    Polynomial.aeval ζ (higherNecklacePoly (p ^ e) n) = (balancedCoeff k e : L) := by
  have hp : p.Prime := Fact.out
  rw [aeval_primitiveRoot_higherNecklacePoly_eq hn hk hζ (Nat.one_le_pow e p hp.pos)]
  by_cases he : e < k.sum + 1
  · rw [Finset.sum_eq_single e]
    · simp
    · intro u _ hu
      have hne : p ^ e ≠ p ^ u :=
        fun h ↦ hu ((Nat.pow_right_injective hp.two_le h).symm)
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_range.mpr he) hnot
  · have he_not : e ∉ k := fun hmem ↦
      not_lt_of_ge (List.le_sum_of_mem hmem) (by omega)
    rw [balancedCoeff_eq_zero_of_not_mem he_not, Int.cast_zero]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hu_lt : u < k.sum + 1 := Finset.mem_range.mp hu
    have hne : p ^ e ≠ p ^ u :=
      fun h ↦ absurd (Nat.pow_right_injective hp.two_le h) (by omega)
    simp [hne]

/-- **Theorem 4.4 (second part)** and **Theorem 1.5 (second part)** (`thm balanced`,
`thm neck eval intro`): if `d ≥ 1` is not a power of `p`, then
`Polynomial.aeval ζ (higherNecklacePoly d n) = 0`. -/
theorem aeval_primitiveRoot_higherNecklacePoly_of_not_pow {p d n : ℕ} [Fact p.Prime]
    (hd : 1 ≤ d) (hn : 1 ≤ n) (hbal : HasBalancedBaseExpansion p n)
    (hnot : ∀ e : ℕ, d ≠ p ^ e) {L : Type*} [Field L] [CharZero L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) :
    Polynomial.aeval ζ (higherNecklacePoly d n) = 0 := by
  obtain ⟨k, hk⟩ := hbal
  rw [aeval_primitiveRoot_higherNecklacePoly_eq hn hk hζ hd]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  simp [hnot u]

/-- **Theorem 4.4 (cyclotomic divisibility)** (`thm balanced`, line 486): whenever `n ≥ 1` has a
balanced base-`p` expansion, `Polynomial.cyclotomic p ℚ` divides `higherNecklacePoly d n` for all
sufficiently large `d`. -/
theorem eventually_cyclotomic_dvd_higherNecklacePoly {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    (hbal : HasBalancedBaseExpansion p n) :
    ∀ᶠ d in Filter.atTop, Polynomial.cyclotomic p ℚ ∣ higherNecklacePoly d n := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ (CyclotomicField p ℚ)
    (Set.mem_singleton p) hp.ne_zero
  obtain ⟨k, hk⟩ := hbal
  refine Filter.eventually_atTop.mpr ⟨p ^ (k.sum + 1) + 1, fun d hd ↦ ?_⟩
  rw [Polynomial.cyclotomic_eq_minpoly_rat hζ hp.pos, minpoly.dvd_iff]
  by_cases hpow : ∃ e : ℕ, d = p ^ e
  · obtain ⟨e, rfl⟩ := hpow
    have he_gt : k.sum < e := by
      by_contra hle
      have hpow_le : p ^ e ≤ p ^ (k.sum + 1) :=
        Nat.pow_le_pow_right hp.pos (by omega)
      omega
    have he_not_mem : e ∉ k := fun hmem ↦
      not_lt_of_ge (List.le_sum_of_mem hmem) he_gt
    rw [aeval_primitiveRoot_higherNecklacePoly_pow hn hk hζ,
      balancedCoeff_eq_zero_of_not_mem he_not_mem, Int.cast_zero]
  · push Not at hpow
    exact aeval_primitiveRoot_higherNecklacePoly_of_not_pow (by omega) hn ⟨k, hk⟩ hpow hζ

end Papers.arxiv_2011_05572
