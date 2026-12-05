module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Kenison, Richard Lipton, Joël
   Ouaknine, James Worrell, "On the Skolem Problem and Prime Powers", arXiv:2006.07432 (v1),
   https://arxiv.org/abs/2006.07432, DOI: https://doi.org/10.1145/3373207.3404036. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_07432.BinaryPolyTime

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PartitionReduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Complexity of Cyclotomic Skolem Reductions and NP-Hardness

Bit-level polynomial-time computability of the cyclotomic selector reductions
`subsetSumCyclotomicLRS` and `primeSubsetSumCyclotomicLRS`, establishing unconditional
NP-hardness of the Cyclotomic Skolem Problem and the Prime/Odd-Prime Cyclotomic Skolem
Problems under standard Lean axioms.

## Main declarations

- **Polynomial-time computability & Karp reductions**:
  `computableInPolyTime_subsetSumCyclotomicLRS`,
  `polyTimeManyOneReducible_subsetSum_cyclotomicSkolem`,
  `computableInPolyTime_primeSubsetSumCyclotomicLRS`,
  `polyTimeManyOneReducible_subsetSum_primeCyclotomicSkolem`,
  `polyTimeManyOneReducible_subsetSum_oddPrimeCyclotomicSkolem`.
- **Main NP-hardness theorems**: `cyclotomicSkolemLanguage_isNPHard`,
  `primeCyclotomicSkolemLanguage_isNPHard`, `oddPrimeCyclotomicSkolemLanguage_isNPHard`.
- **Concrete non-vacuity separation**: `skolem_hardness_witness_separation`.

## Source correspondence

- `Skolem-arXiv2020.tex` (`arXiv:2006.07432v1`), Section 5:
  Theorem 5.4 and Theorem 5.6.
-/

public section

namespace Papers.arxiv_2006_07432

open Computability Polynomial

/-! ### Private Polynomial-Time Combinator Shorthands -/

section PolyTimeHelpers
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma papp {f g : α → List Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea (id : List Bool → List Bool) g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
end PolyTimeHelpers

/-! ### Private Algebraic and Bit-Level Lemmas -/

private lemma natListLen_le_length (L : List Bool) : natListLen L ≤ L.length := by
  rw [natListLen_def]
  have h := List.length_filter_le (fun p ↦ !L.getD (2 * p) false) (List.range (L.length / 2))
  rw [List.length_range] at h; omega

private lemma length_encodeBinaryNat_le_half (ds : List ℕ) {i : ℕ} (hi : i < ds.length) :
    (encodeBinaryNat ds[i]).length ≤ (encodeBinaryNatList ds).length / 2 := by
  rw [← natListElemBitLen_encodeBinaryNatList ds hi, natListElemBitLen_def, natListElemStart_def]
  have hle := List.length_filter_le
    (fun p ↦ decide (natListDelimsBefore (encodeBinaryNatList ds) p < i + 1))
    (List.range ((encodeBinaryNatList ds).length / 2))
  rw [List.length_range] at hle; omega

private lemma encodeSignedInt_bits_props (z : ℤ) :
    (encodeBinaryNat (encodeSignedInt z)).getD 0 false = decide (z < 0) ∧
    (∀ j, (encodeBinaryNat (encodeSignedInt z)).getD (j + 1) false =
      (encodeBinaryNat z.natAbs).getD j false) ∧
    (encodeBinaryNat z.natAbs).length ≤ (encodeBinaryNat (encodeSignedInt z)).length := by
  rw [encodeSignedInt_def]
  by_cases hz : 0 ≤ z
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hz h, decide_eq_false (by omega)]
    rcases Nat.eq_zero_or_pos z.natAbs with h0 | hpos
    · simp [h0]
    · rw [encodeBinaryNat_two_mul hpos]; exact ⟨rfl, fun _ ↦ rfl, by simp⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz, decide_eq_true (by omega),
      encodeBinaryNat_two_mul_add_one]; exact ⟨rfl, fun _ ↦ rfl, by simp⟩

private lemma sum_range_getD_encodeBinaryNat_of_le {n W : ℕ}
    (hlen : (encodeBinaryNat n).length ≤ W) :
    (∑ j ∈ Finset.range W, if (encodeBinaryNat n).getD j false then 2 ^ j else 0) = n := by
  have hsub : (∑ j ∈ Finset.range (encodeBinaryNat n).length,
        if (encodeBinaryNat n).getD j false then 2 ^ j else 0) =
      ∑ j ∈ Finset.range W, if (encodeBinaryNat n).getD j false then 2 ^ j else 0 :=
    Finset.sum_subset (Finset.range_mono hlen) fun j _ hjn ↦ by
      have hge : (encodeBinaryNat n).length ≤ j := by simp only [Finset.mem_range] at hjn; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; simp
  rw [← hsub, ← bitsToNat_def, bitsToNat_encodeBinaryNat]

private lemma sum_range_getD_encodeBinaryNat {n W : ℕ} (hn : n < 2 ^ W) :
    (∑ j ∈ Finset.range W, if (encodeBinaryNat n).getD j false then 2 ^ j else 0) = n := by
  have hex : (∑ j ∈ Finset.range W, if (encodeBinaryNat n).getD j false then 2 ^ j else 0) =
      ∑ j ∈ Finset.range (max W (encodeBinaryNat n).length),
        if (encodeBinaryNat n).getD j false then 2 ^ j else 0 :=
    Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun j _ hjn ↦ by
      have hjW : W ≤ j := by simp only [Finset.mem_range] at hjn; omega
      cases hb : (encodeBinaryNat n).getD j false; · simp
      have hjlen : j < (encodeBinaryNat n).length := by
        by_contra hge; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hb
        cases hb
      have hle := Finset.single_le_sum
        (f := fun i ↦ if (encodeBinaryNat n).getD i false then 2 ^ i else 0)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hjlen)
      rw [hb, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ← bitsToNat_def,
        bitsToNat_encodeBinaryNat] at hle
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hjW; omega
  rw [hex]; exact sum_range_getD_encodeBinaryNat_of_le (le_max_right _ _)

private lemma length_flatMap_range_const (n W : ℕ) (f : ℕ → List Bool)
    (hf : ∀ k < n, (f k).length = W) : ((List.range n).flatMap f).length = n * W := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, ih (fun k hk ↦ hf k (by omega)),
      hf n (Nat.lt_succ_self n), Nat.add_one_mul]

private lemma getD_flatMap_range_const (n W : ℕ) (f : ℕ → List Bool)
    (hf : ∀ k < n, (f k).length = W) {k j : ℕ} (hk : k < n) (hj : j < W) :
    ((List.range n).flatMap f).getD (k * W + j) false = (f k).getD j false := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    have hlen := length_flatMap_range_const n W f fun i hi ↦ hf i (by omega)
    by_cases hkn : k < n
    · have hidx : k * W + j < ((List.range n).flatMap f).length := by
        rw [hlen]; have := Nat.mul_le_mul_right W hkn; rw [Nat.add_one_mul] at this; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hidx,
        ← List.getD_eq_getElem?_getD]
      exact ih (fun i hi ↦ hf i (by omega)) hkn
    · obtain rfl : n = k := by omega
      have hge : ((List.range n).flatMap f).length ≤ n * W + j := by rw [hlen]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hlen,
        Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]

private lemma prodPrimeSumPoly_append_singleton (ps : List ℕ) (p : ℕ) :
    prodPrimeSumPoly (ps ++ [p]) = primeSumPoly p * prodPrimeSumPoly ps := by
  rw [prodPrimeSumPoly_def, prodPrimeSumPoly_def, List.map_append, List.prod_append,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_comm]

private lemma coeff_primeSumPoly_mul (p : ℕ) (Q : ℤ[X]) (k : ℕ) :
    (primeSumPoly p * Q).coeff k =
      ∑ r ∈ Finset.range p, if r ≤ k then Q.coeff (k - r) else 0 := by
  rw [primeSumPoly_def]; induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, add_mul, Polynomial.coeff_add, ih, Finset.sum_range_succ,
      Polynomial.coeff_X_pow_mul']

private lemma toNat_coeff_primeSumPoly_mul (p : ℕ) (Q : ℤ[X]) (hQ : ∀ j, 0 ≤ Q.coeff j) (k : ℕ) :
    ((primeSumPoly p * Q).coeff k).toNat =
      ∑ r ∈ Finset.range p, if r ≤ k then (Q.coeff (k - r)).toNat else 0 := by
  have hnonneg : 0 ≤ (primeSumPoly p * Q).coeff k := by
    rw [coeff_primeSumPoly_mul]
    exact Finset.sum_nonneg fun r _ ↦ by split_ifs <;> [exact hQ (k - r); exact le_rfl]
  refine Int.ofNat.inj ?_
  rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.toNat_of_nonneg hnonneg,
    coeff_primeSumPoly_mul, Nat.cast_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by
    split_ifs <;> [exact (Int.toNat_of_nonneg (hQ (k - r))).symm; rfl]

private lemma prod_map_range_le {pf : ℕ → ℕ} {t P : ℕ} (hP : ∀ i < t, pf i ≤ P) :
    ((List.range t).map pf).prod ≤ P ^ t := by
  induction t with | zero => simp | succ t ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, pow_succ]
    exact Nat.mul_le_mul (ih fun i hi ↦ hP i (by omega)) (hP t (Nat.lt_succ_self t))

private lemma sum_sub_one_map_range_le {pf : ℕ → ℕ} {t P : ℕ} (hP : ∀ i < t, pf i ≤ P) :
    (((List.range t).map pf).map (· - 1)).sum ≤ t * P := by
  induction t with | zero => simp | succ t ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Nat.add_one_mul]
    have := ih fun i hi ↦ hP i (by omega); have := hP t (Nat.lt_succ_self t); omega

private lemma length_flatMap_replicate_range (pf : ℕ → ℕ) (m : ℕ) :
    ((List.range m).flatMap (fun i ↦ List.replicate (pf i - 1) true)).length =
      (((List.range m).map pf).map (· - 1)).sum := by
  induction m with | zero => simp | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_replicate, ih, List.map_append,
      List.map_append, List.sum_append, List.map_cons, List.map_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]

private lemma flatMap_ofFn_eq_flatMap_range {d : ℕ} (v : Fin d → ℤ) (g : ℕ → List Bool)
    (hg : ∀ k (hk : k < d),
      g k = wrapBinaryNat (encodeBinaryNat (encodeSignedInt (v ⟨k, hk⟩)))) :
    ((List.ofFn v).map encodeSignedInt).flatMap (fun n ↦ wrapBinaryNat (encodeBinaryNat n)) =
      (List.range d).flatMap g := by
  have hof : List.ofFn v = (List.range d).map (fun k ↦ if hk : k < d then v ⟨k, hk⟩ else 0) :=
    List.ext_getElem (by simp) fun k hk _ ↦ by simp only [List.length_ofFn] at hk; simp [hk]
  rw [hof, List.map_map, List.flatMap_map]
  refine List.flatMap_congr fun k hk ↦ ?_
  have hkd : k < d := List.mem_range.mp hk
  simp only [Function.comp_apply, hkd, ↓reduceDIte]; exact (hg k hkd).symm

/-! ### Part 1: Bit-Level DP for `prodPrimeSumPoly` and Recurrence Coefficients -/

private def selM (L : List Bool) : ℕ := natListLen L - 1
private def selPmax (L : List Bool) : ℕ := 16 * (selM L + 3) * (selM L + 3)
private def selB (L : List Bool) : ℕ := (selM L + 1) * selPmax L + 2
private def selOrd (pf : ℕ → ℕ) (L : List Bool) : ℕ :=
  1 + ((List.range (selM L)).flatMap (fun i ↦ List.replicate (pf i - 1) true)).length
private def dpBit (x : ((((List Bool × ℕ) × List Bool) × ℕ) × ℕ) × ℕ) : Bool :=
  decide (x.1.2 ≤ x.1.1.2) && x.1.1.1.2.getD ((x.1.1.2 - x.1.2) * selB x.1.1.1.1.1 + x.2) false
private def dpChunk (pf : ℕ → ℕ) (p : ((List Bool × ℕ) × List Bool) × ℕ) : List Bool :=
  multiSumBitsFixed (fun q ↦ pf q.1.1.2) (fun q ↦ selB q.1.1.1) (fun q ↦ selB q.1.1.1) dpBit p
private def dpInit (L : List Bool) : List Bool :=
  (List.range (selB L * selB L)).map (fun idx ↦ decide (idx = 0))
private def dpStep (pf : ℕ → ℕ) (q : (List Bool × ℕ) × List Bool) : List Bool :=
  (List.range (selB q.1.1)).flatMap (fun k ↦ dpChunk pf (q, k))
private def dpTable (pf : ℕ → ℕ) (L : List Bool) : List Bool :=
  iterUnary (dpStep pf) dpInit L (selM L)
private def dpSlice (pf : ℕ → ℕ) (p : List Bool × ℕ) : List Bool :=
  (List.range (selB p.1)).map (fun j ↦ (dpTable pf p.1).getD (p.2 * selB p.1 + j) false)
private def coeffElem (pf : ℕ → ℕ) (p : List Bool × ℕ) : List Bool :=
  wrapBinaryNat (encodeBinaryNat (encodeSignedInt
    ((bitsToNat (dpSlice pf p) : ℤ) -
      ((if p.2 = 0 then 0 else bitsToNat (dpSlice pf (p.1, p.2 - 1))) : ℤ))))
private def coeffPart (pf : ℕ → ℕ) (L : List Bool) : List Bool :=
  (List.range (selOrd pf L)).flatMap (fun k ↦ coeffElem pf (L, k))

private lemma getD_dpChunk (pf : ℕ → ℕ) (p : ((List Bool × ℕ) × List Bool) × ℕ)
    {j : ℕ} (hj : j < selB p.1.1.1) :
    (dpChunk pf p).getD j false = (encodeBinaryNat
      (multiSumVal (fun q ↦ pf q.1.1.2) (fun q ↦ selB q.1.1.1) dpBit p)).getD j false := by
  rw [dpChunk, multiSumBitsFixed_def, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by simpa using hj)]; simp

private lemma computableInPolyTime_selOrd {pf : ℕ → ℕ}
    (hpf : ComputableInPolyTime unaryUnit unaryUnit pf) :
    ComputableInPolyTime (id : List Bool → List Bool) unaryUnit (selOrd pf) := by
  let encL := (id : List Bool → List Bool)
  have hm : ComputableInPolyTime encL unaryUnit selM :=
    psub computableInPolyTime_natListLen (pconst 1)
  exact padd (pconst 1) ((hm.build_flatMap_bool
    (((psub (psnd.comp hpf) (pconst 1)).prodMk (pconst true)).comp
      computableInPolyTime_list_replicate)).comp (computableInPolyTime_length encL))

private lemma computableInPolyTime_coeffPart {pf : ℕ → ℕ}
    (hpf : ComputableInPolyTime unaryUnit unaryUnit pf) :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (coeffPart pf) := by
  let encL := (id : List Bool → List Bool)
  let encLN := encodeProdList encL unaryUnit
  let encStep := encodeProdList encLN encL
  let encStepK := encodeProdList encStep unaryUnit
  let encBit := encodeProdList (encodeProdList encStepK unaryUnit) unaryUnit
  have hm : ComputableInPolyTime encL unaryUnit selM :=
    psub computableInPolyTime_natListLen (pconst 1)
  have hPmax : ComputableInPolyTime encL unaryUnit selPmax :=
    pmul (pmul (pconst 16) (padd hm (pconst 3))) (padd hm (pconst 3))
  have hB : ComputableInPolyTime encL unaryUnit selB :=
    padd (pmul (padd hm (pconst 1)) hPmax) (pconst 2)
  have hchunk : ComputableInPolyTime encStepK encL (dpChunk pf) := by
    have hcnt : ComputableInPolyTime encStepK unaryUnit (fun p ↦ pf p.1.1.2) :=
      (pfst.comp (pfst.comp psnd)).comp hpf
    have hwd : ComputableInPolyTime encStepK unaryUnit (fun p ↦ selB p.1.1.1) :=
      (pfst.comp (pfst.comp pfst)).comp hB
    have hL : ComputableInPolyTime encBit encL (fun x ↦ x.1.1.1.1.1) :=
      pfst.comp (pfst.comp (pfst.comp (pfst.comp pfst)))
    have hst : ComputableInPolyTime encBit encL (fun x ↦ x.1.1.1.2) :=
      pfst.comp (pfst.comp (pfst.comp psnd))
    have hk : ComputableInPolyTime encBit unaryUnit (fun x ↦ x.1.1.2) :=
      pfst.comp (pfst.comp psnd)
    have hr : ComputableInPolyTime encBit unaryUnit (fun x ↦ x.1.2) := pfst.comp psnd
    have hbit : ComputableInPolyTime encBit encodeBool dpBit :=
      (ple hr hk).and (pgetD hst (padd (pmul (psub hk hr) (hL.comp hB)) psnd))
    exact computableInPolyTime_multiSumBitsFixed hcnt hwd hwd hbit
  have hinit : ComputableInPolyTime encL encL dpInit :=
    (pmul hB hB).build_bool_list (peq psnd (pconst 0))
  have hstep : ComputableInPolyTime encStep encL (dpStep pf) :=
    ((pfst.comp pfst).comp hB).build_flatMap_bool hchunk
  have hlen : ∀ (L : List Bool) (t : ℕ),
      (iterUnary (dpStep pf) dpInit L t).length = selB L * selB L := fun L t ↦ by
    cases t with
    | zero => simp [dpInit]
    | succ t =>
      rw [iterUnary_succ]
      exact length_flatMap_range_const (selB L) (selB L)
        (fun k ↦ dpChunk pf (((L, t), iterUnary (dpStep pf) dpInit L t), k))
        fun _ _ ↦ length_multiSumBitsFixed _ _ _ _ _
  let qP : ℕ[X] := Polynomial.C 16 * (Polynomial.X + Polynomial.C 3) ^ 2
  let qB : ℕ[X] := (Polynomial.X + Polynomial.C 1) * qP + Polynomial.C 2
  have htab : ComputableInPolyTime encL encL (dpTable pf) :=
    hm.iterate_unary hinit hstep (qB * qB) fun L t _ ↦ by
      rw [hlen L t, Polynomial.eval_mul]
      have hmL : selM L ≤ L.length := by have := natListLen_le_length L; dsimp only [selM]; omega
      have hPle : selPmax L ≤ qP.eval L.length := by
        simp only [qP, selPmax, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_add, Polynomial.eval_X, sq]
        have h1 : selM L + 3 ≤ L.length + 3 := by omega
        calc
          16 * (selM L + 3) * (selM L + 3) = 16 * ((selM L + 3) * (selM L + 3)) := by ring
          _ ≤ 16 * ((L.length + 3) * (L.length + 3)) :=
            Nat.mul_le_mul_left 16 (Nat.mul_le_mul h1 h1)
      have hBle : selB L ≤ qB.eval L.length := by
        simp only [qB, selB, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_C]
        exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) hPle) 2
      exact Nat.mul_le_mul hBle hBle
  have hslice : ComputableInPolyTime encLN encL (dpSlice pf) :=
    (pfst.comp hB).build_bool_list
      (pgetD ((pfst.comp pfst).comp htab)
        (padd (pmul (pfst.comp psnd) ((pfst.comp pfst).comp hB)) psnd))
  have hPc : ComputableInPolyTime encLN encL
      (fun p ↦ encodeBinaryNat (bitsToNat (dpSlice pf p))) :=
    (hslice.comp computableInPolyTime_trimTrailingFalse).of_eq fun p ↦
      trimTrailingFalse_eq_encodeBinaryNat (dpSlice pf p)
  have hNc : ComputableInPolyTime encLN encL
      (fun p ↦ encodeBinaryNat (if p.2 = 0 then 0 else bitsToNat (dpSlice pf (p.1, p.2 - 1)))) :=
    (ComputableInPolyTime.ite (peq psnd (pconst 0)) (pconst [])
      (((pfst.prodMk (psub psnd (pconst 1))).comp hslice).comp
        computableInPolyTime_trimTrailingFalse)).of_eq fun ⟨L, k⟩ ↦ by
      dsimp only [Function.comp_apply]
      by_cases hk : k = 0
      · simp [hk]
      · simp only [↓reduceIte, hk]
        exact trimTrailingFalse_eq_encodeBinaryNat (dpSlice pf (L, k - 1))
  exact (computableInPolyTime_selOrd hpf).build_flatMap_bool
    (((computableInPolyTime_encodeSignedSub hPc hNc).comp
      computableInPolyTime_wrapBinaryNat).of_eq fun p ↦ by
        dsimp only [Function.comp_apply, coeffElem]
        by_cases hp : p.2 = 0 <;> simp [hp])

private lemma coeffPart_correct {pf : ℕ → ℕ}
    (hpf_pos : ∀ i, 0 < pf i) (hpf_le : ∀ i, pf i ≤ 16 * (i + 3) ^ 2) (a : List ℤ) (b : ℤ) :
    let ps := (List.range a.length).map pf
    ((List.ofFn (LinearRecurrence.ofMonic (cyclotomicSelectorPoly ps)).coeffs).map
      encodeSignedInt).flatMap (fun n ↦ wrapBinaryNat (encodeBinaryNat n)) =
      coeffPart pf (encodeSubsetSum (a, b)) := by
  intro ps; set L : List Bool := encodeSubsetSum (a, b)
  have hlenL : natListLen L = a.length + 1 := by
    dsimp only [L]; rw [encodeSubsetSum_def, encodeIntList_def, natListLen_encodeBinaryNatList]
    simp
  have hmL : selM L = a.length := by dsimp only [selM]; omega
  have hps_pos : ∀ p ∈ ps, 0 < p := fun p hp ↦ by
    rcases List.mem_map.mp hp with ⟨i, _, rfl⟩; exact hpf_pos i
  have hpf_bound : ∀ i < a.length, pf i ≤ selPmax L := fun i hi ↦ by
    have h1 := hpf_le i; have h2 : i + 3 ≤ a.length + 3 := by omega
    dsimp only [selPmax]; rw [hmL]
    calc
      pf i ≤ 16 * (i + 3) ^ 2 := h1
      _ = 16 * ((i + 3) * (i + 3)) := by rw [sq]
      _ ≤ 16 * ((a.length + 3) * (a.length + 3)) := Nat.mul_le_mul_left 16 (Nat.mul_le_mul h2 h2)
      _ = 16 * (a.length + 3) * (a.length + 3) := by ring
  have hPmax_pos : 1 ≤ selPmax L := by dsimp only [selPmax]; nlinarith
  have hord_eq : selOrd pf L = (cyclotomicSelectorPoly ps).natDegree := by
    rw [cyclotomicSelectorPoly_natDegree hps_pos]
    dsimp only [selOrd]; rw [hmL, length_flatMap_replicate_range]
  have hord_lt_B : selOrd pf L < selB L := by
    rw [hord_eq, cyclotomicSelectorPoly_natDegree hps_pos]
    have hsum := sum_sub_one_map_range_le hpf_bound
    dsimp only [selB, ps]; rw [hmL, Nat.add_one_mul]; omega
  have hcoeff_lt : ∀ t ≤ a.length, ∀ k,
      ((prodPrimeSumPoly ((List.range t).map pf)).coeff k).toNat < 2 ^ selB L := by
    intro t ht k
    have hnonneg := coeff_prodPrimeSumPoly_nonneg ((List.range t).map pf) k
    have hle := coeff_prodPrimeSumPoly_le_prod ((List.range t).map pf) k
    have hnat : ((prodPrimeSumPoly ((List.range t).map pf)).coeff k).toNat ≤
        ((List.range t).map pf).prod := by omega
    have hprod : ((List.range t).map pf).prod ≤ selPmax L ^ t :=
      prod_map_range_le fun i hi ↦ hpf_bound i (by omega)
    have hpow1 : selPmax L ^ t ≤ selPmax L ^ a.length := Nat.pow_le_pow_right hPmax_pos ht
    have hpow2 : selPmax L ^ a.length ≤ (2 ^ selPmax L) ^ a.length :=
      Nat.pow_le_pow_left Nat.lt_two_pow_self.le a.length
    rw [← pow_mul] at hpow2
    have hlt : 2 ^ (selPmax L * a.length) < 2 ^ selB L := by
      refine Nat.pow_lt_pow_right (by decide) ?_
      dsimp only [selB]; rw [hmL, Nat.add_one_mul, mul_comm (selPmax L)]; omega
    exact lt_of_le_of_lt (hnat.trans (hprod.trans (hpow1.trans hpow2))) hlt
  have hdpInv : ∀ t ≤ a.length, ∀ k < selB L, ∀ j < selB L,
      (iterUnary (dpStep pf) dpInit L t).getD (k * selB L + j) false =
        (encodeBinaryNat ((prodPrimeSumPoly ((List.range t).map pf)).coeff k).toNat).getD j
          false := by
    intro t; induction t with
    | zero =>
      intro _ k hk j hj
      simp only [iterUnary_zero, dpInit, List.range_zero, List.map_nil, prodPrimeSumPoly_nil,
        Polynomial.coeff_one]
      have hidx : k * selB L + j < selB L * selB L := by
        have : (k + 1) * selB L ≤ selB L * selB L := Nat.mul_le_mul_right (selB L) hk
        rw [Nat.add_one_mul] at this; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by simpa using hidx)]
      simp only [List.getElem_range, Option.map_some, Option.getD_some]
      cases k with
      | zero =>
        simp only [zero_mul, zero_add, ↓reduceIte, Int.toNat_one]
        rw [show (1 : ℕ) = 2 * 0 + 1 by rfl, encodeBinaryNat_two_mul_add_one 0,
          encodeBinaryNat_zero]; cases j <;> rfl
      | succ k' =>
        have hB_pos : 0 < selB L := by dsimp only [selB]; omega
        simp [hB_pos.ne']
    | succ t ih =>
      intro ht k hk j hj
      rw [iterUnary_succ, dpStep, getD_flatMap_range_const (selB L) (selB L)
        (fun k' ↦ dpChunk pf (((L, t), iterUnary (dpStep pf) dpInit L t), k'))
        (fun _ _ ↦ length_multiSumBitsFixed _ _ _ _ _) hk hj,
        getD_dpChunk pf (((L, t), iterUnary (dpStep pf) dpInit L t), k) hj]
      congr 2
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil,
        prodPrimeSumPoly_append_singleton,
        toNat_coeff_primeSumPoly_mul (pf t) (prodPrimeSumPoly ((List.range t).map pf))
          (coeff_prodPrimeSumPoly_nonneg _) k, multiSumVal_def]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hrk : r ≤ k
      · simp only [dpBit, hrk, decide_true, Bool.true_and, ↓reduceIte]
        have hkr : k - r < selB L := by omega
        rw [Finset.sum_congr rfl fun j' hj' ↦ by
          rw [ih (by omega) (k - r) hkr j' (Finset.mem_range.mp hj')]]
        exact sum_range_getD_encodeBinaryNat (hcoeff_lt t (by omega) (k - r))
      · simp [dpBit, hrk]
  have hslice_val : ∀ k < selB L,
      bitsToNat (dpSlice pf (L, k)) = ((prodPrimeSumPoly ps).coeff k).toNat := fun k hk ↦ by
    have hlen : (dpSlice pf (L, k)).length = selB L := by simp [dpSlice]
    rw [bitsToNat_def, hlen]
    refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans
      (sum_range_getD_encodeBinaryNat (hcoeff_lt a.length le_rfl k))
    have hjB : j < selB L := Finset.mem_range.mp hj
    have hbit : (dpSlice pf (L, k)).getD j false =
        (encodeBinaryNat ((prodPrimeSumPoly ps).coeff k).toNat).getD j false := by
      dsimp only [dpSlice]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by simpa using hjB)]
      simp only [List.getElem_range, Option.map_some, Option.getD_some]
      dsimp only [dpTable]; rw [hmL]; exact hdpInv a.length le_rfl k hk j hjB
    simp only [hbit]
  dsimp only [coeffPart]
  rw [hord_eq, ← LinearRecurrence.ofMonic_order (cyclotomicSelectorPoly ps)]
  refine flatMap_ofFn_eq_flatMap_range _ (fun k ↦ coeffElem pf (L, k)) fun k hk ↦ ?_
  have hkd : k < (cyclotomicSelectorPoly ps).natDegree := by
    rwa [LinearRecurrence.ofMonic_order] at hk
  have hkB : k < selB L := by rw [← hord_eq] at hkd; exact lt_trans hkd hord_lt_B
  dsimp only [coeffElem]; rw [LinearRecurrence.ofMonic_coeffs]; congr 3
  cases k with
  | zero =>
    simp only [↓reduceIte, sub_zero, hslice_val 0 hkB, coeff_cyclotomicSelectorPoly_zero, neg_neg]
    exact Int.toNat_of_nonneg (coeff_prodPrimeSumPoly_nonneg ps 0)
  | succ k' =>
    have hk'B : k' < selB L := by omega
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      hslice_val (k' + 1) hkB, hslice_val k' hk'B, coeff_cyclotomicSelectorPoly_succ, neg_sub]
    rw [Int.toNat_of_nonneg (coeff_prodPrimeSumPoly_nonneg ps (k' + 1)),
      Int.toNat_of_nonneg (coeff_prodPrimeSumPoly_nonneg ps k')]

/-! ### Part 2: Bit-Level Computation of Initial Values -/

private def initBitPos (pf : ℕ → ℕ) (sel : ℕ → ℕ → Bool)
    (x : ((List Bool × ℕ) × ℕ) × ℕ) : Bool :=
  (if decide (x.1.2 = 0) then !natListElemBit x.1.1.1 0 0
    else sel (pf (x.1.2 - 1)) x.1.1.2 && natListElemBit x.1.1.1 x.1.2 0) &&
    natListElemBit x.1.1.1 x.1.2 (x.2 + 1)
private def initBitNeg (pf : ℕ → ℕ) (sel : ℕ → ℕ → Bool)
    (x : ((List Bool × ℕ) × ℕ) × ℕ) : Bool :=
  (if decide (x.1.2 = 0) then natListElemBit x.1.1.1 0 0
    else sel (pf (x.1.2 - 1)) x.1.1.2 && !natListElemBit x.1.1.1 x.1.2 0) &&
    natListElemBit x.1.1.1 x.1.2 (x.2 + 1)
private def initElem (pf : ℕ → ℕ) (sel : ℕ → ℕ → Bool) (p : List Bool × ℕ) : List Bool :=
  wrapBinaryNat (encodeBinaryNat (encodeSignedInt
    ((multiSumVal (fun q ↦ natListLen q.1) (fun q ↦ q.1.length / 2) (initBitPos pf sel) p : ℤ) -
     (multiSumVal (fun q ↦ natListLen q.1) (fun q ↦ q.1.length / 2) (initBitNeg pf sel) p : ℤ))))
private def initPart (pf : ℕ → ℕ) (sel : ℕ → ℕ → Bool) (L : List Bool) : List Bool :=
  (List.range (selOrd pf L)).flatMap (fun n ↦ initElem pf sel (L, n))

private lemma computableInPolyTime_initPart {pf : ℕ → ℕ} {sel : ℕ → ℕ → Bool}
    (hpf : ComputableInPolyTime unaryUnit unaryUnit pf)
    (hsel : ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) encodeBool
      (fun q : ℕ × ℕ ↦ sel q.1 q.2)) :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (initPart pf sel) := by
  let encL := (id : List Bool → List Bool)
  let encLN := encodeProdList encL unaryUnit
  let encIB := encodeProdList (encodeProdList encLN unaryUnit) unaryUnit
  have hcnt : ComputableInPolyTime encLN unaryUnit (fun p ↦ natListLen p.1) :=
    pfst.comp computableInPolyTime_natListLen
  have hwd : ComputableInPolyTime encLN unaryUnit (fun p ↦ p.1.length / 2) :=
    pdiv (pfst.comp (computableInPolyTime_length encL)) (pconst 2)
  have hL : ComputableInPolyTime encIB encL (fun x ↦ x.1.1.1) := pfst.comp (pfst.comp pfst)
  have hn : ComputableInPolyTime encIB unaryUnit (fun x ↦ x.1.1.2) := pfst.comp (pfst.comp psnd)
  have hidx : ComputableInPolyTime encIB unaryUnit (fun x ↦ x.1.2) := pfst.comp psnd
  have hsign0 :=
    ((hL.prodMk (pconst 0)).prodMk (pconst 0)).comp computableInPolyTime_natListElemBit
  have hsigni := ((hL.prodMk hidx).prodMk (pconst 0)).comp computableInPolyTime_natListElemBit
  have hmag := ((hL.prodMk hidx).prodMk (padd psnd (pconst 1))).comp
    computableInPolyTime_natListElemBit
  have hsel' := (((psub hidx (pconst 1)).comp hpf).prodMk hn).comp hsel
  have hP := computableInPolyTime_encodeBinaryNat_multiSum hcnt hwd
    ((ComputableInPolyTime.ite (peq hidx (pconst 0)) hsign0.not (hsel'.and hsigni)).and hmag)
  have hN := computableInPolyTime_encodeBinaryNat_multiSum hcnt hwd
    ((ComputableInPolyTime.ite (peq hidx (pconst 0)) hsign0 (hsel'.and hsigni.not)).and hmag)
  exact (computableInPolyTime_selOrd hpf).build_flatMap_bool
    (((computableInPolyTime_encodeSignedSub hP hN).comp
      computableInPolyTime_wrapBinaryNat).of_eq fun p ↦ by
        dsimp only [Function.comp_apply, initElem]; rfl)

private lemma initPart_correct {pf : ℕ → ℕ} {sel : ℕ → ℕ → Bool}
    (hpf_pos : ∀ i, 0 < pf i) (a : List ℤ) (b : ℤ) {d : ℕ}
    (hd : d = (cyclotomicSelectorPoly ((List.range a.length).map pf)).natDegree) (v : Fin d → ℤ)
    (hv : ∀ j : Fin d,
      v j = b - ∑ i : Fin a.length, a[i] * (if sel (pf i.1) j.1 then 1 else 0)) :
    ((List.ofFn v).map encodeSignedInt).flatMap (fun n ↦ wrapBinaryNat (encodeBinaryNat n)) =
      initPart pf sel (encodeSubsetSum (a, b)) := by
  set zs : List ℤ := b :: a; set ds : List ℕ := zs.map encodeSignedInt
  set L : List Bool := encodeSubsetSum (a, b)
  have hL_eq : L = encodeBinaryNatList ds := by
    dsimp only [L]; rw [encodeSubsetSum_def, encodeIntList_def]
  have hlenL : natListLen L = a.length + 1 := by
    rw [hL_eq, natListLen_encodeBinaryNatList]; simp [ds, zs]
  have hmL : selM L = a.length := by dsimp only [selM]; omega
  have hps_pos : ∀ p ∈ (List.range a.length).map pf, 0 < p := fun p hp ↦ by
    rcases List.mem_map.mp hp with ⟨i, _, rfl⟩; exact hpf_pos i
  have hord_eq : selOrd pf L = d := by
    rw [hd, cyclotomicSelectorPoly_natDegree hps_pos]
    dsimp only [selOrd]; rw [hmL, length_flatMap_replicate_range]
  dsimp only [initPart]; rw [hord_eq]
  refine flatMap_ofFn_eq_flatMap_range v (fun n ↦ initElem pf sel (L, n)) fun n hn ↦ ?_
  dsimp only [initElem]; rw [hv ⟨n, hn⟩]; congr 3
  have hmag_sum : ∀ idx (hidx : idx < zs.length),
      (∑ j ∈ Finset.range (L.length / 2),
        if natListElemBit L idx (j + 1) then 2 ^ j else 0) = zs[idx].natAbs := fun idx hidx ↦ by
    have hidx_ds : idx < ds.length := by simpa [ds] using hidx
    have hlen_le : (encodeBinaryNat zs[idx].natAbs).length ≤ L.length / 2 := by
      have h1 := (encodeSignedInt_bits_props zs[idx]).2.2
      have h2 := length_encodeBinaryNat_le_half ds hidx_ds
      simp only [ds, List.getElem_map] at h2; rw [hL_eq]; exact h1.trans h2
    have hbits : ∀ j, natListElemBit L idx (j + 1) =
        (encodeBinaryNat zs[idx].natAbs).getD j false := fun j ↦ by
      rw [hL_eq, natListElemBit_encodeBinaryNatList ds hidx_ds (j + 1)]
      simp only [ds, List.getElem_map]; exact (encodeSignedInt_bits_props zs[idx]).2.1 j
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [hbits j]]
    exact sum_range_getD_encodeBinaryNat_of_le hlen_le
  have hsign_bit : ∀ idx (hidx : idx < zs.length),
      natListElemBit L idx 0 = decide (zs[idx] < 0) := fun idx hidx ↦ by
    have hidx_ds : idx < ds.length := by simpa [ds] using hidx
    rw [hL_eq, natListElemBit_encodeBinaryNatList ds hidx_ds 0]
    simp only [ds, List.getElem_map]; exact (encodeSignedInt_bits_props zs[idx]).1
  have hcond_sum : ∀ (c : Bool) (idx : ℕ) (hidx : idx < zs.length),
      (∑ j ∈ Finset.range (L.length / 2),
        if (c && natListElemBit L idx (j + 1)) then 2 ^ j else 0) =
      if c then zs[idx].natAbs else 0 := fun c idx hidx ↦ by
    cases c <;> simp [hmag_sum idx hidx]
  have hPN_eval : ∀ (flag : Bool → Bool) (bit : ((List Bool × ℕ) × ℕ) × ℕ → Bool),
      (∀ idx j, bit (((L, n), idx), j) =
        ((if decide (idx = 0) then flag (natListElemBit L 0 0)
          else sel (pf (idx - 1)) n && !(flag (natListElemBit L idx 0))) &&
        natListElemBit L idx (j + 1))) →
      multiSumVal (fun q ↦ natListLen q.1) (fun q ↦ q.1.length / 2) bit (L, n) =
        (if flag (decide (b < 0)) then b.natAbs else 0) +
        ∑ i ∈ Finset.range a.length,
          if sel (pf i) n && !(flag (decide (a[i]! < 0))) then a[i]!.natAbs else 0 := by
    intro flag bit hbit
    rw [multiSumVal_def, hlenL, Finset.sum_range_succ', add_comm]; congr 1
    · simp only [hbit, decide_true, ↓reduceIte, hcond_sum _ 0 (by simp [zs]),
        hsign_bit 0 (by simp [zs]), zs, List.getElem_cons_zero]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i < a.length := Finset.mem_range.mp hi
      have hidx : i + 1 < zs.length := by simp [zs]; omega
      simp only [hbit, Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte,
        Nat.add_sub_cancel, hcond_sum _ (i + 1) hidx, hsign_bit (i + 1) hidx, zs,
        List.getElem_cons_succ, getElem!_pos a i hi']
  have hP := hPN_eval Bool.not (initBitPos pf sel) fun idx j ↦ by simp [initBitPos]
  have hN := hPN_eval id (initBitNeg pf sel) fun _ _ ↦ rfl
  simp only [Bool.not_not, id_eq] at hP hN
  rw [hP, hN, Nat.cast_add, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
  have hz_split : ∀ z : ℤ, ((if !decide (z < 0) then z.natAbs else 0 : ℕ) : ℤ) -
      ((if decide (z < 0) then z.natAbs else 0 : ℕ) : ℤ) = z := fun z ↦ by
    by_cases hz : z < 0
    · simp only [hz, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Nat.cast_zero, zero_sub]
      rw [Int.ofNat_natAbs_of_nonpos (le_of_lt hz), neg_neg]
    · simp only [hz, decide_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        Nat.cast_zero, sub_zero]
      exact Int.natAbs_of_nonneg (not_lt.mp hz)
  have hb_split := hz_split b
  have hsum_split :
      (∑ i ∈ Finset.range a.length,
          ((if sel (pf i) n && decide (a[i]! < 0) then a[i]!.natAbs else 0 : ℕ) : ℤ)) -
        (∑ i ∈ Finset.range a.length,
          ((if sel (pf i) n && !decide (a[i]! < 0) then a[i]!.natAbs else 0 : ℕ) : ℤ)) =
      -(∑ i : Fin a.length, a[i] * if sel (pf i.1) n then 1 else 0) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [getElem!_pos a i.1 i.isLt]
    cases hs : sel (pf i.1) n
    · simp
    · simpa [Fin.getElem_fin, neg_sub] using congrArg Neg.neg (hz_split a[i])
  linarith

private theorem computableInPolyTime_selectorCyclotomicLRS
    (pf : ℕ → ℕ) (sel : ℕ → ℕ → Bool)
    (hpf_pos : ∀ i, 0 < pf i) (hpf_le : ∀ i, pf i ≤ 16 * (i + 3) ^ 2)
    (hpf_poly : ComputableInPolyTime unaryUnit unaryUnit pf)
    (hsel_poly : ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) encodeBool
      (fun q : ℕ × ℕ ↦ sel q.1 q.2))
    (f : List ℤ × ℤ → CyclotomicLRS)
    (hrec : ∀ inst, (f inst).recurrence =
      LinearRecurrence.ofMonic (cyclotomicSelectorPoly ((List.range inst.1.length).map pf)))
    (hinit : ∀ inst (j : Fin (f inst).recurrence.order),
      (f inst).init j =
        inst.2 - ∑ i : Fin inst.1.length, inst.1[i] * (if sel (pf i.1) j.1 then 1 else 0)) :
    ComputableInPolyTime encodeSubsetSum encodeCyclotomicLRS f := by
  refine (papp (computableInPolyTime_coeffPart hpf_poly)
    (computableInPolyTime_initPart hpf_poly hsel_poly)).reencode fun ⟨a, b⟩ ↦ ?_
  rw [encodeCyclotomicLRS_def, encodeIntList_def, List.map_append, encodeBinaryNatList_eq_flatMap,
    List.flatMap_append]; congr 1
  · rw [congrArg (fun E : LinearRecurrence ℤ ↦ List.ofFn E.coeffs) (hrec (a, b))]
    exact coeffPart_correct hpf_pos hpf_le a b
  · exact initPart_correct hpf_pos a b
      (by rw [hrec (a, b), LinearRecurrence.ofMonic_order]) (f (a, b)).init (hinit (a, b))

/-! ### Part 3: Main Complexity and NP-Hardness Theorems -/

/-- The zero-residue cyclotomic Skolem reduction `subsetSumCyclotomicLRS` is computable in
polynomial time under the canonical binary encodings `encodeSubsetSum` and
`encodeCyclotomicLRS`. -/
theorem computableInPolyTime_subsetSumCyclotomicLRS :
    Computability.ComputableInPolyTime encodeSubsetSum encodeCyclotomicLRS
      subsetSumCyclotomicLRS := by
  refine computableInPolyTime_selectorCyclotomicLRS (Nat.nth Nat.Prime)
    (fun p n ↦ decide (n % p = 0))
    (fun i ↦ (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i).pos)
    (fun i ↦ (nth_prime_le_poly i).trans
      (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 2)))
    computableInPolyTime_nth_prime_unary (peq (pmod psnd pfst) (pconst 0)) subsetSumCyclotomicLRS
    (fun inst ↦ by rw [subsetSumCyclotomicLRS_recurrence, firstPrimes_def]) fun inst j ↦ ?_
  rw [subsetSumCyclotomicLRS_init, subsetSumSeq_def]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [selectorZero_def]; congr 1
  by_cases hd : Nat.nth Nat.Prime i.1 ∣ j.1
  · simp [hd, Nat.dvd_iff_mod_eq_zero.mp hd]
  · simp [hd, mt Nat.dvd_of_mod_eq_zero hd]

/-- `subsetSumLanguage` is polynomial-time many-one reducible to `cyclotomicSkolemLanguage`. -/
theorem polyTimeManyOneReducible_subsetSum_cyclotomicSkolem :
    Computability.PolyTimeManyOneReducible encodeSubsetSum encodeCyclotomicLRS
      subsetSumLanguage cyclotomicSkolemLanguage :=
  polyTimeManyOneReducible_iff.mpr ⟨subsetSumCyclotomicLRS,
    computableInPolyTime_subsetSumCyclotomicLRS,
    fun inst ↦ (subsetSumCyclotomicLRS_mem_iff inst).symm⟩

/-- The Cyclotomic Skolem Problem is NP-hard under the canonical binary encoding
`encodeCyclotomicLRS`. -/
theorem cyclotomicSkolemLanguage_isNPHard :
    Computability.IsNPHard encodeCyclotomicLRS cyclotomicSkolemLanguage :=
  Computability.IsNPHard.of_threeSAT_reducible
    ((Computability.polyTimeManyOneReducible_threeSAT_partition.trans
      polyTimeManyOneReducible_partition_subsetSum).trans
      polyTimeManyOneReducible_subsetSum_cyclotomicSkolem)

/-- The unit-residue odd-prime cyclotomic Skolem reduction `primeSubsetSumCyclotomicLRS` is
computable in polynomial time under `encodeSubsetSum` and `encodeCyclotomicLRS`. -/
theorem computableInPolyTime_primeSubsetSumCyclotomicLRS :
    Computability.ComputableInPolyTime encodeSubsetSum encodeCyclotomicLRS
      primeSubsetSumCyclotomicLRS := by
  refine computableInPolyTime_selectorCyclotomicLRS oddPrime (fun p n ↦ decide (n % p = 1))
    (fun i ↦ (oddPrime_prime i).pos) oddPrime_le_poly computableInPolyTime_oddPrime_unary
    (peq (pmod psnd pfst) (pconst 1)) primeSubsetSumCyclotomicLRS
    (fun inst ↦ by
      rw [primeSubsetSumCyclotomicLRS_recurrence, firstOddPrimes_def]; congr 2
      exact List.map_congr_left fun i _ ↦ (oddPrime_def i).symm)
    fun inst j ↦ ?_
  rw [primeSubsetSumCyclotomicLRS_init, primeSubsetSumSeq_def]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [oddPrime_def, selectorOne_def]
  by_cases h1 : j.1 % Nat.nth Nat.Prime (i.1 + 1) = 1 <;> simp [h1]

/-- `subsetSumLanguage` is polynomial-time many-one reducible to
`primeCyclotomicSkolemLanguage`. -/
theorem polyTimeManyOneReducible_subsetSum_primeCyclotomicSkolem :
    Computability.PolyTimeManyOneReducible encodeSubsetSum encodeCyclotomicLRS
      subsetSumLanguage primeCyclotomicSkolemLanguage :=
  polyTimeManyOneReducible_iff.mpr ⟨primeSubsetSumCyclotomicLRS,
    computableInPolyTime_primeSubsetSumCyclotomicLRS,
    fun inst ↦ (primeSubsetSumCyclotomicLRS_mem_iff inst).symm⟩

/-- `subsetSumLanguage` is polynomial-time many-one reducible to
`oddPrimeCyclotomicSkolemLanguage`. -/
theorem polyTimeManyOneReducible_subsetSum_oddPrimeCyclotomicSkolem :
    Computability.PolyTimeManyOneReducible encodeSubsetSum encodeCyclotomicLRS
      subsetSumLanguage oddPrimeCyclotomicSkolemLanguage :=
  polyTimeManyOneReducible_iff.mpr ⟨primeSubsetSumCyclotomicLRS,
    computableInPolyTime_primeSubsetSumCyclotomicLRS,
    fun inst ↦ (primeSubsetSumCyclotomicLRS_mem_odd_iff inst).symm⟩

/-- The Prime Cyclotomic Skolem Problem is NP-hard under the canonical binary encoding
`encodeCyclotomicLRS`. -/
theorem primeCyclotomicSkolemLanguage_isNPHard :
    Computability.IsNPHard encodeCyclotomicLRS primeCyclotomicSkolemLanguage :=
  Computability.IsNPHard.of_threeSAT_reducible
    ((Computability.polyTimeManyOneReducible_threeSAT_partition.trans
      polyTimeManyOneReducible_partition_subsetSum).trans
      polyTimeManyOneReducible_subsetSum_primeCyclotomicSkolem)

/-- The Odd-Prime Cyclotomic Skolem Problem is NP-hard under the canonical binary encoding
`encodeCyclotomicLRS`. -/
theorem oddPrimeCyclotomicSkolemLanguage_isNPHard :
    Computability.IsNPHard encodeCyclotomicLRS oddPrimeCyclotomicSkolemLanguage :=
  Computability.IsNPHard.of_threeSAT_reducible
    ((Computability.polyTimeManyOneReducible_threeSAT_partition.trans
      polyTimeManyOneReducible_partition_subsetSum).trans
      polyTimeManyOneReducible_subsetSum_oddPrimeCyclotomicSkolem)

/-- Concrete YES and NO separation witnesses showing non-vacuity of `subsetSumLanguage`,
`cyclotomicSkolemLanguage`, `primeCyclotomicSkolemLanguage`, and
`oddPrimeCyclotomicSkolemLanguage`. -/
theorem skolem_hardness_witness_separation :
    ((([2, 3] : List ℤ), (5 : ℤ)) ∈ subsetSumLanguage ∧
      (([2, 4] : List ℤ), (3 : ℤ)) ∉ subsetSumLanguage) ∧
    (subsetSumCyclotomicLRS (([2, 3] : List ℤ), (5 : ℤ)) ∈ cyclotomicSkolemLanguage ∧
      subsetSumCyclotomicLRS (([2, 4] : List ℤ), (3 : ℤ)) ∉ cyclotomicSkolemLanguage) ∧
    (primeSubsetSumCyclotomicLRS (([2, 3] : List ℤ), (5 : ℤ)) ∈ primeCyclotomicSkolemLanguage ∧
      primeSubsetSumCyclotomicLRS (([2, 4] : List ℤ), (3 : ℤ)) ∉ primeCyclotomicSkolemLanguage) ∧
    (primeSubsetSumCyclotomicLRS (([2, 3] : List ℤ), (5 : ℤ)) ∈
        oddPrimeCyclotomicSkolemLanguage ∧
      primeSubsetSumCyclotomicLRS (([2, 4] : List ℤ), (3 : ℤ)) ∉
        oddPrimeCyclotomicSkolemLanguage) := by
  have hyes : (([2, 3] : List ℤ), (5 : ℤ)) ∈ subsetSumLanguage :=
    mem_subsetSumLanguage_iff.mpr ⟨Finset.univ, by decide⟩
  have hno : (([2, 4] : List ℤ), (3 : ℤ)) ∉ subsetSumLanguage := by
    rw [mem_subsetSumLanguage_iff]; rintro ⟨S, hS⟩
    have hdvd : (2 : ℤ) ∣ ∑ i ∈ S, ([2, 4] : List ℤ)[i] :=
      Finset.dvd_sum fun ⟨k, hi⟩ _ ↦ by
        rcases k with _ | _ | _ <;> [simp; simp; simp at hi]
    rw [hS] at hdvd; exact absurd hdvd (by decide)
  exact ⟨⟨hyes, hno⟩,
    ⟨(subsetSumCyclotomicLRS_mem_iff _).mpr hyes,
      fun h ↦ hno ((subsetSumCyclotomicLRS_mem_iff _).mp h)⟩,
    ⟨(primeSubsetSumCyclotomicLRS_mem_iff _).mpr hyes,
      fun h ↦ hno ((primeSubsetSumCyclotomicLRS_mem_iff _).mp h)⟩,
    ⟨(primeSubsetSumCyclotomicLRS_mem_odd_iff _).mpr hyes,
      fun h ↦ hno ((primeSubsetSumCyclotomicLRS_mem_odd_iff _).mp h)⟩⟩

end Papers.arxiv_2006_07432
