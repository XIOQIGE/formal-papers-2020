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

public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.Partition
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Papers.arxiv_2006_07432.HardnessAlgebra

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
# Binary Encodings, Polynomial-Time Binary Arithmetic, and Subset Sum NP-Hardness

Canonical binary encodings for signed integers, integer lists, Subset Sum instances, and
cyclotomic linear recurrence sequences; polynomial-time unary prime enumeration; polynomial-time
parsing of `Computability.encodeBinaryNatList`; polynomial-time binary multi-operand addition and
signed subtraction; and an unconditional polynomial-time many-one reduction from `Partition` to
`SubsetSum` establishing `IsNPHard encodeSubsetSum subsetSumLanguage` under standard Lean axioms.

## Main declarations

- **Canonical binary encodings**: `encodeSignedInt`, `encodeIntList`, `encodeSubsetSum`,
  `encodeCyclotomicLRS`, `wrapBinaryNat`, `encodeBinaryNat_two_mul`,
  `encodeBinaryNat_two_mul_add_one`, injectivity theorems, and
  `computableInPolyTime_wrapBinaryNat`.
- **Unary prime computation**: `computableInPolyTime_isPrime_unary`,
  `computableInPolyTime_nth_prime_unary`, `computableInPolyTime_oddPrime_unary`.
- **Parsing `encodeBinaryNatList`**: `natListLen`, `natListDelimsBefore`, `natListElemStart`,
  `natListElemBitLen`, `natListElemBit`, correctness on `encodeBinaryNatList`, and polynomial-time
  computability theorems.
- **Binary multi-operand arithmetic**: `bitsToNat`, `lastTruePlusOne`, `trimTrailingFalse`,
  `multiSumVal`, `multiSumBitsFixed`, `computableInPolyTime_trimTrailingFalse`,
  `computableInPolyTime_multiSumBitsFixed`, `computableInPolyTime_encodeBinaryNat_multiSum`,
  `computableInPolyTime_encodeSignedSub`.
- **Subset Sum NP-hardness**: `partitionToSubsetSum`, `partitionToSubsetSum_mem_iff`,
  `computableInPolyTime_partitionToSubsetSum`, `polyTimeManyOneReducible_partition_subsetSum`,
  `subsetSumLanguage_isNPHard`.
-/

public section

namespace Papers.arxiv_2006_07432

open Computability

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
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma pcons {b : α → Bool} {f : α → List Bool} (hb : ComputableInPolyTime ea encodeBool b)
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ b x :: f x) :=
  (hb.prodMk hf).comp computableInPolyTime_list_cons
private lemma papp {f g : α → List Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea (id : List Bool → List Bool) g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma count_range_lt_eq (n k : ℕ) (hkn : k ≤ n) :
    ((List.range n).filter (fun i ↦ decide (i < k))).length = k := by
  induction n with
  | zero => simp [show k = 0 by omega]
  | succ n ih =>
    by_cases h : k ≤ n
    · simp only [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil, show decide (n < k) = false by simp; omega]
      simpa using ih h
    · obtain rfl : k = n + 1 := by omega
      rw [List.filter_eq_self.mpr fun i hi ↦ by
        simp only [List.mem_range] at hi; simp [hi], List.length_range]

private lemma list_range_add (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]

end PolyTimeHelpers

/-! ### Section 1: Canonical Binary Encodings -/

/-- Zigzag bijection `ℤ → ℕ` mapping `n ≥ 0` to `2 * n` and `-n < 0` to `2 * n + 1`. -/
def encodeSignedInt (z : ℤ) : ℕ := if 0 ≤ z then 2 * z.natAbs else 2 * z.natAbs + 1

theorem encodeSignedInt_def (z : ℤ) :
    encodeSignedInt z = if 0 ≤ z then 2 * z.natAbs else 2 * z.natAbs + 1 := by rfl

theorem encodeSignedInt_ofNat (n : ℕ) : encodeSignedInt (n : ℤ) = 2 * n := by
  simp [encodeSignedInt_def]

theorem encodeSignedInt_neg_of_pos {n : ℕ} (hn : 0 < n) :
    encodeSignedInt (-(n : ℤ)) = 2 * n + 1 := by
  rw [encodeSignedInt_def, ite_eq_right_iff.mpr (by omega)]; simp

theorem encodeSignedInt_injective : Function.Injective encodeSignedInt := fun z₁ z₂ h ↦ by
  simp only [encodeSignedInt_def] at h; split_ifs at h <;> omega

theorem encodeBinaryNat_two_mul {n : ℕ} (hn : 0 < n) :
    Computability.encodeBinaryNat (2 * n) = false :: Computability.encodeBinaryNat n := by
  rw [encodeBinaryNat_def, encodeBinaryNat_def]; exact Nat.bit0_bits n hn.ne'

theorem encodeBinaryNat_two_mul_add_one (n : ℕ) :
    Computability.encodeBinaryNat (2 * n + 1) = true :: Computability.encodeBinaryNat n := by
  rw [encodeBinaryNat_def, encodeBinaryNat_def]; exact Nat.bit1_bits n

private lemma encodeBinaryNat_eq_cons (n : ℕ) (hn : n ≠ 0) :
    encodeBinaryNat n = decide (n % 2 = 1) :: encodeBinaryNat (n / 2) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [encodeBinaryNat_two_mul (by omega : 0 < k)]; simp [show 2 * k / 2 = k by omega]
  · rw [encodeBinaryNat_two_mul_add_one k]; simp [show (2 * k + 1) / 2 = k by omega]

private lemma headD_encodeBinaryNat (n : ℕ) :
    (encodeBinaryNat n).headD false = decide (n % 2 = 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [encodeBinaryNat_eq_cons n hn]; rfl

/-- Canonical prefix-free binary encoding of a list of integers via `encodeSignedInt`. -/
def encodeIntList (zs : List ℤ) : List Bool :=
  Computability.encodeBinaryNatList (zs.map encodeSignedInt)

theorem encodeIntList_def (zs : List ℤ) :
    encodeIntList zs = Computability.encodeBinaryNatList (zs.map encodeSignedInt) := by rfl

theorem encodeIntList_injective : Function.Injective encodeIntList :=
  encodeBinaryNatList_injective.comp (List.map_injective_iff.mpr encodeSignedInt_injective)

/-- Canonical binary encoding of a Subset Sum instance `(a, b)` as `encodeIntList (b :: a)`. -/
def encodeSubsetSum (inst : List ℤ × ℤ) : List Bool := encodeIntList (inst.2 :: inst.1)

theorem encodeSubsetSum_def (inst : List ℤ × ℤ) :
    encodeSubsetSum inst = encodeIntList (inst.2 :: inst.1) := by rfl

theorem encodeSubsetSum_injective : Function.Injective encodeSubsetSum := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have hlist := encodeIntList_injective h
  simp only [List.cons.injEq] at hlist
  exact Prod.ext hlist.2 hlist.1

/-- Canonical binary encoding of a `CyclotomicLRS` from its recurrence coefficients and initial
values. -/
def encodeCyclotomicLRS (L : CyclotomicLRS) : List Bool :=
  encodeIntList (List.ofFn L.recurrence.coeffs ++ List.ofFn L.init)

theorem encodeCyclotomicLRS_def (L : CyclotomicLRS) :
    encodeCyclotomicLRS L =
      encodeIntList (List.ofFn L.recurrence.coeffs ++ List.ofFn L.init) := by rfl

theorem encodeCyclotomicLRS_injective : Function.Injective encodeCyclotomicLRS := by
  rintro ⟨⟨d₁, c₁⟩, i₁, h₁⟩ ⟨⟨d₂, c₂⟩, i₂, h₂⟩ h
  have hlist := encodeIntList_injective h
  have hlen := congrArg List.length hlist
  simp only [List.length_append, List.length_ofFn] at hlen
  obtain rfl : d₁ = d₂ := by omega
  obtain ⟨hc, hi⟩ := List.append_inj hlist (by simp)
  obtain rfl := List.ofFn_injective hc
  obtain rfl := List.ofFn_injective hi
  rfl

/-- Delimited 2-bit framing of a bit-list `bs`, inserting `true` before each bit and terminating
with `[false, false]`. -/
def wrapBinaryNat (bs : List Bool) : List Bool :=
  bs.flatMap (fun b ↦ [true, b]) ++ [false, false]

theorem wrapBinaryNat_def (bs : List Bool) :
    wrapBinaryNat bs = bs.flatMap (fun b ↦ [true, b]) ++ [false, false] := by rfl

theorem encodeBinaryNatList_eq_flatMap (ds : List ℕ) :
    Computability.encodeBinaryNatList ds =
      ds.flatMap (fun d ↦ wrapBinaryNat (Computability.encodeBinaryNat d)) := by
  rw [encodeBinaryNatList_def]; rfl

theorem computableInPolyTime_wrapBinaryNat :
    Computability.ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      wrapBinaryNat := by
  have hpair : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun p : List Bool × ℕ ↦ [true, p.1.getD p.2 false]) :=
    pcons (pconst true) (pcons computableInPolyTime_list_getD (pconst []))
  have hbody :=
    (computableInPolyTime_length (id : List Bool → List Bool)).build_flatMap_bool hpair
  refine (papp hbody (pconst [false, false])).of_eq fun bs ↦ ?_
  rw [wrapBinaryNat_def]; congr 1
  have hbs : bs = (List.range bs.length).map (fun j ↦ bs.getD j false) :=
    List.ext_getElem (by simp) fun j hj _ ↦ by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hj)]
  conv_rhs => rw [hbs, List.flatMap_map]
  rfl

/-! ### Section 2: Unary Prime Computation in Polynomial Time -/

theorem computableInPolyTime_isPrime_unary :
    Computability.ComputableInPolyTime Computability.unaryUnit Computability.encodeBool
      (fun n ↦ decide n.Prime) := by
  have hge2 := ple (pconst 2) (computableInPolyTime_id unaryUnit)
  have hdiv : ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) encodeBool
      (fun p : ℕ × ℕ ↦ decide (p.2 < 2) || !decide (p.1 % p.2 = 0)) :=
    (plt psnd (pconst 2)).or (peq computableInPolyTime_mod_unary (pconst 0)).not
  refine (hge2.and ((computableInPolyTime_id unaryUnit).forall_lt hdiv)).of_eq fun n ↦
    Bool.eq_iff_iff.mpr ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, id_eq]
  refine ⟨fun ⟨hn2, hall⟩ ↦ Nat.prime_def_lt.mpr ⟨hn2, fun d hd hdv ↦ ?_⟩, fun hp ↦
    ⟨hp.two_le, fun d hd ↦ if h2 : d < 2 then Or.inl h2 else Or.inr fun hm ↦ ?_⟩⟩
  · have hdlt : d < 2 := (hall d hd).resolve_right (not_not.mpr (Nat.mod_eq_zero_of_dvd hdv))
    have hdne0 : d ≠ 0 := fun h0 ↦ by rw [h0, zero_dvd_iff] at hdv; omega
    omega
  · rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hm) with rfl | rfl <;> omega

private lemma length_filter_range_prime (m : ℕ) :
    ((List.range m).filter (fun q ↦ decide q.Prime)).length = Nat.count Nat.Prime m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Nat.count_succ]
    by_cases hm : m.Prime <;> simp [hm]

theorem computableInPolyTime_nth_prime_unary :
    Computability.ComputableInPolyTime Computability.unaryUnit Computability.unaryUnit
      (Nat.nth Nat.Prime) := by
  let B : ℕ → ℕ := fun k ↦ 16 * ((k + 2) * (k + 2)) + 1
  have hk2 := padd (computableInPolyTime_id unaryUnit) (pconst 2)
  have hB : ComputableInPolyTime unaryUnit unaryUnit B :=
    padd (pmul (pconst 16) (pmul hk2 hk2)) (pconst 1)
  have hpi : ComputableInPolyTime unaryUnit unaryUnit
      (fun n ↦ ((List.range (n + 1)).filter (fun q ↦ decide q.Prime)).length) :=
    computableInPolyTime_succ_unary.count_lt (psnd.comp computableInPolyTime_isPrime_unary)
  refine (hB.count_lt (ple (psnd.comp hpi) pfst)).of_eq fun k ↦ ?_
  have hiff : ∀ n, ((List.range (n + 1)).filter (fun q ↦ decide q.Prime)).length ≤ k ↔
      n < Nat.nth Nat.Prime k := fun n ↦ by
    rw [length_filter_range_prime]
    refine ⟨fun hle ↦ ?_, fun hlt ↦ ?_⟩
    · by_contra! hge
      have hpk : (Nat.nth Nat.Prime k).Prime :=
        Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
      have hmono := Nat.count_monotone Nat.Prime (show Nat.nth Nat.Prime k + 1 ≤ n + 1 by omega)
      rw [Nat.count_succ, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime,
        ite_eq_left_iff.mpr fun h ↦ absurd hpk h] at hmono
      omega
    · have hmono := Nat.count_monotone Nat.Prime (show n + 1 ≤ Nat.nth Nat.Prime k by omega)
      rwa [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] at hmono
  dsimp only [Function.comp_apply]
  rw [show (fun n ↦ decide (((List.range (n + 1)).filter (fun q ↦ decide q.Prime)).length ≤ k)) =
      (fun n ↦ decide (n < Nat.nth Nat.Prime k)) from
      funext fun n ↦ decide_eq_decide.mpr (hiff n)]
  have hleB : Nat.nth Nat.Prime k ≤ B k := by
    have hpoly := nth_prime_le_poly k; dsimp only [B]; rw [sq] at hpoly; omega
  exact count_range_lt_eq (B k) (Nat.nth Nat.Prime k) hleB

theorem computableInPolyTime_oddPrime_unary :
    Computability.ComputableInPolyTime Computability.unaryUnit Computability.unaryUnit oddPrime :=
  (computableInPolyTime_succ_unary.comp computableInPolyTime_nth_prime_unary).of_eq fun k ↦
    (oddPrime_def k).symm

/-! ### Section 3: Parsing `encodeBinaryNatList` in Polynomial Time -/

/-- Number of 2-bit delimiter blocks in `L` (recovering `ds.length` on
`encodeBinaryNatList ds`). -/
def natListLen (L : List Bool) : ℕ :=
  ((List.range (L.length / 2)).filter (fun p ↦ !L.getD (2 * p) false)).length

theorem natListLen_def (L : List Bool) :
    natListLen L =
      ((List.range (L.length / 2)).filter (fun p ↦ !L.getD (2 * p) false)).length := by rfl

/-- Number of 2-bit delimiter blocks in `L` strictly preceding block index `p`. -/
def natListDelimsBefore (L : List Bool) (p : ℕ) : ℕ :=
  ((List.range p).filter (fun q ↦ !L.getD (2 * q) false)).length

theorem natListDelimsBefore_def (L : List Bool) (p : ℕ) :
    natListDelimsBefore L p = ((List.range p).filter (fun q ↦ !L.getD (2 * q) false)).length := by
  rfl

/-- Starting 2-bit block index of the `i`-th element in `L`. -/
def natListElemStart (L : List Bool) (i : ℕ) : ℕ :=
  ((List.range (L.length / 2)).filter (fun p ↦ decide (natListDelimsBefore L p < i))).length

theorem natListElemStart_def (L : List Bool) (i : ℕ) :
    natListElemStart L i =
      ((List.range (L.length / 2)).filter
        (fun p ↦ decide (natListDelimsBefore L p < i))).length := by rfl

/-- Bit-length of the `i`-th encoded natural number in `L`. -/
def natListElemBitLen (L : List Bool) (i : ℕ) : ℕ :=
  natListElemStart L (i + 1) - natListElemStart L i - 1

theorem natListElemBitLen_def (L : List Bool) (i : ℕ) :
    natListElemBitLen L i = natListElemStart L (i + 1) - natListElemStart L i - 1 := by rfl

/-- The `j`-th bit (default `false`) of the `i`-th encoded natural number in `L`. -/
def natListElemBit (L : List Bool) (i j : ℕ) : Bool :=
  decide (j < natListElemBitLen L i) && L.getD (2 * (natListElemStart L i + j) + 1) false

theorem natListElemBit_def (L : List Bool) (i j : ℕ) :
    natListElemBit L i j =
      (decide (j < natListElemBitLen L i) && L.getD (2 * (natListElemStart L i + j) + 1) false) :=
  by rfl

private lemma enc_len_props (ds : List ℕ) :
    (encodeBinaryNatList ds).length % 2 = 0 ∧
      ∀ d, (encodeBinaryNatList (d :: ds)).length / 2 =
        (encodeBinaryNat d).length + 1 + (encodeBinaryNatList ds).length / 2 := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length :=
    fun bs ↦ by induction bs with | nil => rfl | cons _ _ ih => simp; omega
  have hev : ∀ l, (encodeBinaryNatList l).length % 2 = 0 := fun l ↦ by
    induction l with
    | nil => simp
    | cons d ds ih =>
      rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]; simp; omega
  exact ⟨hev ds, fun d ↦ by
    have := hev ds
    rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]; simp; omega⟩

private lemma getD_enc_cons (d : ℕ) (ds : List ℕ) (p : ℕ) :
    (p < (encodeBinaryNat d).length →
      (encodeBinaryNatList (d :: ds)).getD (2 * p) false = true ∧
      (encodeBinaryNatList (d :: ds)).getD (2 * p + 1) false = (encodeBinaryNat d).getD p false) ∧
    (encodeBinaryNatList (d :: ds)).getD (2 * (encodeBinaryNat d).length) false = false ∧
    (encodeBinaryNatList (d :: ds)).getD (2 * ((encodeBinaryNat d).length + 1 + p)) false =
      (encodeBinaryNatList ds).getD (2 * p) false ∧
    (encodeBinaryNatList (d :: ds)).getD (2 * ((encodeBinaryNat d).length + 1 + p) + 1) false =
      (encodeBinaryNatList ds).getD (2 * p + 1) false := by
  have haux : ∀ (bs r : List Bool) (q : ℕ),
      (q < bs.length → (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q) false = true ∧
        (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q + 1) false = bs.getD q false) ∧
      (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * bs.length + q) false = r.getD q false := by
    intro bs r
    induction bs with
    | nil => intro q; exact ⟨fun h ↦ by simp at h, by simp⟩
    | cons b bs ih =>
      intro q; refine ⟨fun hq ↦ ?_, ?_⟩
      · cases q with
        | zero => simp
        | succ q' =>
          simpa [show 2 * (q' + 1) = 2 * q' + 2 by omega,
            show 2 * (q' + 1) + 1 = (2 * q' + 1) + 2 by omega] using (ih q').1 (by simpa using hq)
      · simpa [show 2 * (bs.length + 1) + q = (2 * bs.length + q) + 2 by omega] using (ih q).2
  rw [encodeBinaryNatList_cons, List.append_assoc]
  have h0 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) 0).2
  have hr1 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) (2 * p + 2)).2
  have hr2 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) (2 * p + 3)).2
  refine ⟨(haux _ _ p).1, by simpa using h0,
    by simpa [show 2 * ((encodeBinaryNat d).length + 1 + p) =
      2 * (encodeBinaryNat d).length + (2 * p + 2) by omega] using hr1,
    by simpa [show 2 * ((encodeBinaryNat d).length + 1 + p) + 1 =
      2 * (encodeBinaryNat d).length + (2 * p + 3) by omega] using hr2⟩

private lemma natListDelimsBefore_cons_le (d : ℕ) (ds : List ℕ) {p : ℕ}
    (hp : p ≤ (encodeBinaryNat d).length) :
    natListDelimsBefore (encodeBinaryNatList (d :: ds)) p = 0 := by
  rw [natListDelimsBefore_def, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro q hq
  rw [((getD_enc_cons d ds q).1 (by have := List.mem_range.mp hq; omega)).1]; simp

private lemma natListDelimsBefore_cons_add (d : ℕ) (ds : List ℕ) (q : ℕ) :
    natListDelimsBefore (encodeBinaryNatList (d :: ds)) ((encodeBinaryNat d).length + 1 + q) =
      1 + natListDelimsBefore (encodeBinaryNatList ds) q := by
  let m := (encodeBinaryNat d).length
  let f (r : ℕ) := !((encodeBinaryNatList (d :: ds)).getD (2 * r) false)
  have h1 : ((List.range m).filter f).length = 0 := by
    simpa [natListDelimsBefore_def, f, m] using natListDelimsBefore_cons_le d ds le_rfl
  have h2 : ([m].filter f).length = 1 := by
    simp only [List.filter_cons, List.filter_nil, f, m, (getD_enc_cons d ds 0).2.1,
      Bool.not_false]
    rfl
  have h3 : (((List.range q).map (m + 1 + ·)).filter f).length =
      natListDelimsBefore (encodeBinaryNatList ds) q := by
    rw [natListDelimsBefore_def, List.filter_map, List.length_map]
    congr 1; exact List.filter_congr fun r _ ↦ by
      dsimp only [Function.comp_def, f]; rw [(getD_enc_cons d ds r).2.2.1]
  rw [natListDelimsBefore_def, list_range_add (m + 1), List.range_succ, List.filter_append,
    List.filter_append, List.length_append, List.length_append]
  change ((List.range m).filter f).length + ([m].filter f).length +
    (((List.range q).map (m + 1 + ·)).filter f).length = _
  rw [h1, h2, h3]

theorem natListLen_encodeBinaryNatList (ds : List ℕ) :
    natListLen (Computability.encodeBinaryNatList ds) = ds.length := by
  induction ds with
  | nil => simp [natListLen_def]
  | cons d ds ih =>
    have hEq : natListLen (encodeBinaryNatList (d :: ds)) =
        natListDelimsBefore (encodeBinaryNatList (d :: ds))
          ((encodeBinaryNatList (d :: ds)).length / 2) := rfl
    rw [hEq, (enc_len_props ds).2 d, natListDelimsBefore_cons_add]
    change 1 + natListLen (encodeBinaryNatList ds) = ds.length + 1
    rw [ih]; omega

private lemma natListElemStart_zero (L : List Bool) : natListElemStart L 0 = 0 := by
  simp [natListElemStart_def]

private lemma natListElemStart_cons_succ (d : ℕ) (ds : List ℕ) (i : ℕ) :
    natListElemStart (encodeBinaryNatList (d :: ds)) (i + 1) =
      (encodeBinaryNat d).length + 1 + natListElemStart (encodeBinaryNatList ds) i := by
  let m := (encodeBinaryNat d).length
  rw [natListElemStart_def, (enc_len_props ds).2 d, list_range_add (m + 1), List.filter_append,
    List.length_append]
  have h1 : ((List.range (m + 1)).filter
      (fun p ↦ decide (natListDelimsBefore (encodeBinaryNatList (d :: ds)) p < i + 1))).length =
      m + 1 := by
    rw [List.filter_eq_self.mpr fun p hp ↦ ?_, List.length_range]
    rw [natListDelimsBefore_cons_le d ds (by have := List.mem_range.mp hp; omega)]; simp
  have h2 : (((List.range ((encodeBinaryNatList ds).length / 2)).map (m + 1 + ·)).filter
      (fun p ↦ decide (natListDelimsBefore (encodeBinaryNatList (d :: ds)) p < i + 1))).length =
      natListElemStart (encodeBinaryNatList ds) i := by
    rw [natListElemStart_def, List.filter_map, List.length_map]; congr 1
    refine List.filter_congr fun q _ ↦ ?_
    dsimp only [Function.comp_def, m]
    rw [natListDelimsBefore_cons_add d ds q]
    exact decide_eq_decide.mpr (by omega)
  rw [h1, h2]

theorem natListElemBitLen_encodeBinaryNatList (ds : List ℕ) {i : ℕ} (hi : i < ds.length) :
    natListElemBitLen (Computability.encodeBinaryNatList ds) i =
      (Computability.encodeBinaryNat ds[i]).length := by
  induction ds generalizing i with
  | nil => simp at hi
  | cons d ds ih =>
    cases i with
    | zero =>
      rw [natListElemBitLen_def, natListElemStart_cons_succ, natListElemStart_zero,
        natListElemStart_zero]; simp
    | succ i' =>
      rw [natListElemBitLen_def, natListElemStart_cons_succ, natListElemStart_cons_succ]
      have hih := ih (by simpa using hi)
      rw [natListElemBitLen_def] at hih
      simpa [Nat.add_sub_add_left] using hih

theorem natListElemBit_encodeBinaryNatList (ds : List ℕ) {i : ℕ} (hi : i < ds.length) (j : ℕ) :
    natListElemBit (Computability.encodeBinaryNatList ds) i j =
      (Computability.encodeBinaryNat ds[i]).getD j false := by
  induction ds generalizing i with
  | nil => simp at hi
  | cons d ds ih =>
    cases i with
    | zero =>
      rw [natListElemBit_def, natListElemBitLen_encodeBinaryNatList (d :: ds) hi,
        natListElemStart_zero, Nat.zero_add]
      simp only [List.getElem_cons_zero]
      by_cases hj : j < (encodeBinaryNat d).length
      · rw [decide_eq_true hj, Bool.true_and, ((getD_enc_cons d ds j).1 hj).2]
      · rw [decide_eq_false hj, Bool.false_and, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega)]; rfl
    | succ i' =>
      have hi' : i' < ds.length := by simpa using hi
      rw [natListElemBit_def, natListElemBitLen_encodeBinaryNatList (d :: ds) hi,
        natListElemStart_cons_succ]
      have hih := ih hi'
      rw [natListElemBit_def, natListElemBitLen_encodeBinaryNatList ds hi'] at hih
      simp only [List.getElem_cons_succ]
      rw [show (encodeBinaryNat d).length + 1 + natListElemStart (encodeBinaryNatList ds) i' + j =
        (encodeBinaryNat d).length + 1 + (natListElemStart (encodeBinaryNatList ds) i' + j) by
        omega, (getD_enc_cons d ds _).2.2.2]
      exact hih

theorem computableInPolyTime_natListLen :
    Computability.ComputableInPolyTime (id : List Bool → List Bool) Computability.unaryUnit
      natListLen :=
  (pdiv (computableInPolyTime_length (id : List Bool → List Bool)) (pconst 2)).count_lt
    (pgetD pfst (pmul (pconst 2) psnd)).not

theorem computableInPolyTime_natListDelimsBefore :
    Computability.ComputableInPolyTime
      (Computability.encodeProdList (id : List Bool → List Bool) Computability.unaryUnit)
      Computability.unaryUnit (fun p ↦ natListDelimsBefore p.1 p.2) :=
  psnd.count_lt (pgetD (pfst.comp pfst) (pmul (pconst 2) psnd)).not

theorem computableInPolyTime_natListElemStart :
    Computability.ComputableInPolyTime
      (Computability.encodeProdList (id : List Bool → List Bool) Computability.unaryUnit)
      Computability.unaryUnit (fun p ↦ natListElemStart p.1 p.2) :=
  (pdiv (pfst.comp (computableInPolyTime_length (id : List Bool → List Bool)))
    (pconst 2)).count_lt
    (plt (((pfst.comp pfst).prodMk psnd).comp computableInPolyTime_natListDelimsBefore)
      (pfst.comp psnd))

theorem computableInPolyTime_natListElemBitLen :
    Computability.ComputableInPolyTime
      (Computability.encodeProdList (id : List Bool → List Bool) Computability.unaryUnit)
      Computability.unaryUnit (fun p ↦ natListElemBitLen p.1 p.2) :=
  psub (psub ((pfst.prodMk (padd psnd (pconst 1))).comp computableInPolyTime_natListElemStart)
    computableInPolyTime_natListElemStart) (pconst 1)

theorem computableInPolyTime_natListElemBit :
    Computability.ComputableInPolyTime
      (Computability.encodeProdList
        (Computability.encodeProdList (id : List Bool → List Bool) Computability.unaryUnit)
        Computability.unaryUnit)
      Computability.encodeBool (fun p ↦ natListElemBit p.1.1 p.1.2 p.2) :=
  (plt psnd (pfst.comp computableInPolyTime_natListElemBitLen)).and
    (pgetD (pfst.comp pfst)
      (padd (pmul (pconst 2) (padd (pfst.comp computableInPolyTime_natListElemStart) psnd))
        (pconst 1)))

/-! ### Section 4: Polynomial-Time Binary Multi-Operand Addition and Signed Subtraction -/

/-- Natural number represented in LSB-first binary by a bit-list `bs`. -/
def bitsToNat (bs : List Bool) : ℕ :=
  ∑ j ∈ Finset.range bs.length, if bs.getD j false then 2 ^ j else 0

theorem bitsToNat_def (bs : List Bool) :
    bitsToNat bs = ∑ j ∈ Finset.range bs.length, if bs.getD j false then 2 ^ j else 0 := by rfl

@[simp]
theorem bitsToNat_nil : bitsToNat [] = 0 := by simp [bitsToNat_def]

theorem bitsToNat_cons (b : Bool) (bs : List Bool) :
    bitsToNat (b :: bs) = (if b then 1 else 0) + 2 * bitsToNat bs := by
  rw [bitsToNat_def, bitsToNat_def, List.length_cons, Finset.sum_range_succ']
  simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, pow_succ']
  rw [add_comm, Finset.mul_sum]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

private lemma bitsToNat_lt_two_pow (bs : List Bool) : bitsToNat bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih => rw [bitsToNat_cons, List.length_cons, pow_succ']; cases b <;> simp <;> omega

theorem bitsToNat_encodeBinaryNat (n : ℕ) : bitsToNat (Computability.encodeBinaryNat n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [encodeBinaryNat_eq_cons n hn, bitsToNat_cons,
        ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))]
      by_cases hmod : n % 2 = 1 <;> simp [hmod] <;> omega

/-- One plus the largest index of a `true` bit in `bs`, or `0` if `bs` contains no `true` bits. -/
def lastTruePlusOne (bs : List Bool) : ℕ :=
  (Computability.iterUnary
    (fun p ↦ if p.1.1.getD p.1.2 false then List.replicate (p.1.2 + 1) true else p.2)
    (fun _ ↦ []) bs bs.length).length

theorem lastTruePlusOne_def (bs : List Bool) :
    lastTruePlusOne bs =
      (Computability.iterUnary
        (fun p ↦ if p.1.1.getD p.1.2 false then List.replicate (p.1.2 + 1) true else p.2)
        (fun _ ↦ []) bs bs.length).length := by rfl

/-- Trims all trailing `false` bits from an LSB-first bit-list `bs`. -/
def trimTrailingFalse (bs : List Bool) : List Bool :=
  (List.range (lastTruePlusOne bs)).map (fun j ↦ bs.getD j false)

theorem trimTrailingFalse_def (bs : List Bool) :
    trimTrailingFalse bs = (List.range (lastTruePlusOne bs)).map (fun j ↦ bs.getD j false) := by
  rfl

private lemma lastTruePlusOne_step_props (bs : List Bool) (k : ℕ) :
    let len := (iterUnary
      (fun p ↦ if p.1.1.getD p.1.2 false then List.replicate (p.1.2 + 1) true else p.2)
      (fun _ ↦ []) bs k).length
    len ≤ k ∧ (∀ j, len ≤ j → j < k → bs.getD j false = false) ∧
      (0 < len → bs.getD (len - 1) false = true) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih; rw [iterUnary_succ]
    by_cases hb : bs.getD k false = true
    · simp only [hb, ↓reduceIte, List.length_replicate]
      exact ⟨le_rfl, fun _ hj1 hj2 ↦ by omega, fun _ ↦ by simpa using hb⟩
    · have hbf : bs.getD k false = false := Bool.eq_false_iff.mpr hb
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by omega, fun j hj1 hj2 ↦ ?_, h3⟩
      by_cases hjk : j < k
      · exact h2 j hj1 hjk
      · have hjk' : j = k := by omega
        subst hjk'; exact hbf

private lemma eq_encodeBinaryNat_of_top_true (cs : List Bool)
    (htop : 0 < cs.length → cs.getD (cs.length - 1) false = true) :
    cs = encodeBinaryNat (bitsToNat cs) := by
  induction cs with
  | nil => simp
  | cons b cs' ih =>
    cases cs' with
    | nil =>
      obtain rfl : b = true := htop (by simp)
      have h1 : bitsToNat [true] = 1 := by simp [bitsToNat_cons]
      rw [h1, show (1 : ℕ) = 2 * 0 + 1 by rfl, encodeBinaryNat_two_mul_add_one 0,
        encodeBinaryNat_zero]
    | cons c cs'' =>
      have hih := ih fun _ ↦ by simpa [List.length_cons] using htop (by simp)
      have hpos : 0 < bitsToNat (c :: cs'') := by
        by_contra h0
        rw [show bitsToNat (c :: cs'') = 0 by omega, encodeBinaryNat_zero] at hih; cases hih
      rw [bitsToNat_cons]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, encodeBinaryNat_two_mul hpos, ← hih]
      · simp only [↓reduceIte, add_comm 1, encodeBinaryNat_two_mul_add_one, ← hih]

theorem trimTrailingFalse_eq_encodeBinaryNat (bs : List Bool) :
    trimTrailingFalse bs = Computability.encodeBinaryNat (bitsToNat bs) := by
  obtain ⟨hle, hzero, htop⟩ := lastTruePlusOne_step_props bs bs.length
  change lastTruePlusOne bs ≤ bs.length at hle
  change ∀ j, lastTruePlusOne bs ≤ j → j < bs.length → bs.getD j false = false at hzero
  change 0 < lastTruePlusOne bs → bs.getD (lastTruePlusOne bs - 1) false = true at htop
  have hbits_eq : bitsToNat (trimTrailingFalse bs) = bitsToNat bs := by
    rw [trimTrailingFalse_def, bitsToNat_def, bitsToNat_def, List.length_map, List.length_range]
    have hcongr : ∑ j ∈ Finset.range (lastTruePlusOne bs),
        (if ((List.range (lastTruePlusOne bs)).map (fun k ↦ bs.getD k false)).getD j false
          then 2 ^ j else 0) =
        ∑ j ∈ Finset.range (lastTruePlusOne bs), if bs.getD j false then 2 ^ j else 0 :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by simpa using Finset.mem_range.mp hj)]; simp
    rw [hcongr]
    refine Finset.sum_subset (Finset.range_mono hle) fun j hj hjn ↦ ?_
    have hj1 := Finset.mem_range.mp hj
    have hj2 : lastTruePlusOne bs ≤ j := by simp only [Finset.mem_range] at hjn; omega
    rw [hzero j hj2 hj1]; simp
  rw [← hbits_eq]
  refine eq_encodeBinaryNat_of_top_true (trimTrailingFalse bs) fun hpos ↦ ?_
  rw [trimTrailingFalse_def, List.length_map, List.length_range] at hpos ⊢
  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by rw [List.length_range]; omega)]
  simpa using htop hpos

private lemma getD_encodeBinaryNat_bitsToNat (bs : List Bool) (j : ℕ) :
    (encodeBinaryNat (bitsToNat bs)).getD j false = bs.getD j false := by
  rw [← trimTrailingFalse_eq_encodeBinaryNat, trimTrailingFalse_def]
  obtain ⟨hle, hzero, _⟩ := lastTruePlusOne_step_props bs bs.length
  change lastTruePlusOne bs ≤ bs.length at hle
  change ∀ k, lastTruePlusOne bs ≤ k → k < bs.length → bs.getD k false = false at hzero
  by_cases hj : j < lastTruePlusOne bs
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by simpa using hj)]; simp
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
    by_cases hjb : j < bs.length
    · exact (hzero j (by omega) hjb).symm
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

theorem computableInPolyTime_trimTrailingFalse :
    Computability.ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      trimTrailingFalse := by
  let step : (List Bool × ℕ) × List Bool → List Bool :=
    fun p ↦ if p.1.1.getD p.1.2 false then List.replicate (p.1.2 + 1) true else p.2
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit)
        (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    ComputableInPolyTime.ite (pfst.comp computableInPolyTime_list_getD)
      (((padd (pfst.comp psnd) (pconst 1)).prodMk (pconst true)).comp
        computableInPolyTime_list_replicate)
      psnd
  have hlast : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit lastTruePlusOne :=
    ((computableInPolyTime_length (id : List Bool → List Bool)).iterate_unary (pconst []) hstep
      Polynomial.X fun bs j hj ↦ by
        simp only [Polynomial.eval_X, id_eq]
        exact (lastTruePlusOne_step_props bs j).1.trans hj).comp
      (computableInPolyTime_length (id : List Bool → List Bool))
  exact hlast.build_bool_list computableInPolyTime_list_getD

/-- Exact natural-number value of a multi-operand binary sum with `count x` operands of bit-width
`width x` whose `(i, j)`-th bit is `bit ((x, i), j)`. -/
def multiSumVal {α : Type*} (count width : α → ℕ) (bit : (α × ℕ) × ℕ → Bool) (x : α) : ℕ :=
  ∑ i ∈ Finset.range (count x), ∑ j ∈ Finset.range (width x),
    if bit ((x, i), j) then 2 ^ j else 0

theorem multiSumVal_def {α : Type*} (count width : α → ℕ) (bit : (α × ℕ) × ℕ → Bool) (x : α) :
    multiSumVal count width bit x =
      ∑ i ∈ Finset.range (count x), ∑ j ∈ Finset.range (width x),
        if bit ((x, i), j) then 2 ^ j else 0 := by rfl

private lemma multiSumVal_lt_two_pow {α : Type*} (count width : α → ℕ)
    (bit : (α × ℕ) × ℕ → Bool) (x : α) :
    multiSumVal count width bit x < 2 ^ (width x + count x) := by
  have hinner : ∀ i, (∑ j ∈ Finset.range (width x), if bit ((x, i), j) then 2 ^ j else 0) ≤
      2 ^ width x := fun i ↦ by
    let bs : List Bool := (List.range (width x)).map (fun j ↦ bit ((x, i), j))
    have hEq : (∑ j ∈ Finset.range (width x), if bit ((x, i), j) then 2 ^ j else 0) =
        bitsToNat bs := by
      rw [bitsToNat_def]; simp only [bs, List.length_map, List.length_range]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by simpa using Finset.mem_range.mp hj)]; simp
    rw [hEq]; exact (bitsToNat_lt_two_pow bs).le.trans (by simp [bs])
  have hle : multiSumVal count width bit x ≤ count x * 2 ^ width x := by
    rw [multiSumVal_def]
    exact (Finset.sum_le_sum fun i _ ↦ hinner i).trans (by simp)
  have hlt : count x * 2 ^ width x < 2 ^ count x * 2 ^ width x :=
    Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.pos_of_ne_zero (by positivity))
  exact hle.trans_lt (by rwa [← pow_add, add_comm (count x)] at hlt)

/-- Fixed-width `outWidth x`-bit LSB-first binary output of `multiSumVal`. -/
def multiSumBitsFixed {α : Type*} (count width outWidth : α → ℕ)
    (bit : (α × ℕ) × ℕ → Bool) (x : α) : List Bool :=
  (List.range (outWidth x)).map
    (fun j ↦ (Computability.encodeBinaryNat (multiSumVal count width bit x)).getD j false)

theorem multiSumBitsFixed_def {α : Type*} (count width outWidth : α → ℕ)
    (bit : (α × ℕ) × ℕ → Bool) (x : α) :
    multiSumBitsFixed count width outWidth bit x =
      (List.range (outWidth x)).map
        (fun j ↦ (Computability.encodeBinaryNat (multiSumVal count width bit x)).getD j false) :=
  by rfl

@[simp]
theorem length_multiSumBitsFixed {α : Type*} (count width outWidth : α → ℕ)
    (bit : (α × ℕ) × ℕ → Bool) (x : α) :
    (multiSumBitsFixed count width outWidth bit x).length = outWidth x := by
  simp [multiSumBitsFixed_def]

theorem getD_multiSumBitsFixed {α : Type*} (count width outWidth : α → ℕ)
    (bit : (α × ℕ) × ℕ → Bool) (x : α) {j : ℕ} (hj : j < outWidth x) :
    (multiSumBitsFixed count width outWidth bit x).getD j false =
      (Computability.encodeBinaryNat (multiSumVal count width bit x)).getD j false := by
  rw [multiSumBitsFixed_def, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by simpa using hj)]; simp

private lemma length_encodeBinaryNat_le_of_lt_two_pow {n W : ℕ} (hn : n < 2 ^ W) :
    (encodeBinaryNat n).length ≤ W := by
  induction n using Nat.strong_induction_on generalizing W with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · cases W with
      | zero => omega
      | succ W =>
        rw [encodeBinaryNat_eq_cons n hn0, List.length_cons]
        have hhalf : n / 2 < 2 ^ W := by rw [pow_succ'] at hn; omega
        exact Nat.succ_le_succ (ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by decide))
          hhalf)

theorem bitsToNat_multiSumBitsFixed {α : Type*} (count width outWidth : α → ℕ)
    (bit : (α × ℕ) × ℕ → Bool) (x : α) (hlt : multiSumVal count width bit x < 2 ^ outWidth x) :
    bitsToNat (multiSumBitsFixed count width outWidth bit x) = multiSumVal count width bit x := by
  have hlen : (encodeBinaryNat (multiSumVal count width bit x)).length ≤ outWidth x :=
    length_encodeBinaryNat_le_of_lt_two_pow hlt
  rw [bitsToNat_def, length_multiSumBitsFixed]
  have hcongr : ∑ j ∈ Finset.range (outWidth x),
      (if (multiSumBitsFixed count width outWidth bit x).getD j false then 2 ^ j else 0) =
      ∑ j ∈ Finset.range (outWidth x),
        if (encodeBinaryNat (multiSumVal count width bit x)).getD j false then 2 ^ j else 0 :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [getD_multiSumBitsFixed count width outWidth bit x (Finset.mem_range.mp hj)]
  rw [hcongr]
  conv_rhs => rw [← bitsToNat_encodeBinaryNat (multiSumVal count width bit x), bitsToNat_def]
  refine (Finset.sum_subset (Finset.range_mono hlen) fun j _ hjn ↦ ?_).symm
  have hge : (encodeBinaryNat (multiSumVal count width bit x)).length ≤ j := by
    simp only [Finset.mem_range] at hjn; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; simp

private def multiSumCol {α : Type*} (count width : α → ℕ) (bit : (α × ℕ) × ℕ → Bool)
    (x : α) (j : ℕ) : ℕ :=
  ((List.range (count x)).filter (fun i ↦ decide (j < width x) && bit ((x, i), j))).length

private def multiSumCarry {α : Type*} (count width : α → ℕ) (bit : (α × ℕ) × ℕ → Bool)
    (x : α) : ℕ → ℕ
  | 0 => 0
  | j + 1 => (multiSumCarry count width bit x j + multiSumCol count width bit x j) / 2

private def multiSumBitAux {α : Type*} (count width : α → ℕ) (bit : (α × ℕ) × ℕ → Bool)
    (x : α) (j : ℕ) : Bool :=
  decide ((multiSumCarry count width bit x j + multiSumCol count width bit x j) % 2 = 1)

private lemma multiSumCarry_le {α : Type*} (count width : α → ℕ) (bit : (α × ℕ) × ℕ → Bool)
    (x : α) (j : ℕ) : multiSumCarry count width bit x j ≤ count x := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    rw [multiSumCarry]
    have hcol : multiSumCol count width bit x j ≤ count x := by
      simpa [multiSumCol] using List.length_filter_le _ (List.range (count x))
    omega

private lemma sum_col_carry_identity (c k : ℕ → ℕ) (hk0 : k 0 = 0)
    (hk : ∀ j, k (j + 1) = (k j + c j) / 2) (m : ℕ) :
    (∑ j ∈ Finset.range m, ((k j + c j) % 2) * 2 ^ j) + k m * 2 ^ m =
      ∑ j ∈ Finset.range m, c j * 2 ^ j := by
  induction m with
  | zero => simp [hk0]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hk m, pow_succ']
    have hmul : (2 * ((k m + c m) / 2) + (k m + c m) % 2) * 2 ^ m = (k m + c m) * 2 ^ m :=
      congrArg (· * 2 ^ m) (Nat.div_add_mod (k m + c m) 2)
    linarith

private lemma multiSumCol_eq_sum {α : Type*} (count width : α → ℕ) (bit : (α × ℕ) × ℕ → Bool)
    (x : α) (j : ℕ) (hj : j < width x) :
    multiSumCol count width bit x j * 2 ^ j =
      ∑ i ∈ Finset.range (count x), if bit ((x, i), j) then 2 ^ j else 0 := by
  have hlen : ∀ m, ((List.range m).filter (fun i ↦ bit ((x, i), j))).length =
      ∑ i ∈ Finset.range m, if bit ((x, i), j) then 1 else 0 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.sum_range_succ]
      cases hb : bit ((x, m), j) <;> simp [hb]
  have hcol : multiSumCol count width bit x j =
      ∑ i ∈ Finset.range (count x), if bit ((x, i), j) then 1 else 0 := by
    rw [multiSumCol, show (fun i ↦ decide (j < width x) && bit ((x, i), j)) =
      (fun i ↦ bit ((x, i), j)) from funext fun i ↦ by simp [hj]]
    exact hlen (count x)
  rw [hcol, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

private lemma multiSumBitAux_eq_getD {α : Type*} (count width : α → ℕ)
    (bit : (α × ℕ) × ℕ → Bool) (x : α) (j : ℕ) :
    multiSumBitAux count width bit x j =
      (encodeBinaryNat (multiSumVal count width bit x)).getD j false := by
  let M := max (j + 1) (width x + count x)
  have hjM : j < M := by omega
  have hwM : width x ≤ M := by omega
  have hvalLt : multiSumVal count width bit x < 2 ^ M :=
    (multiSumVal_lt_two_pow count width bit x).trans_le
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have hcolSum : ∑ k ∈ Finset.range M, multiSumCol count width bit x k * 2 ^ k =
      multiSumVal count width bit x := by
    have hcut : ∑ k ∈ Finset.range M, multiSumCol count width bit x k * 2 ^ k =
        ∑ k ∈ Finset.range (width x), multiSumCol count width bit x k * 2 ^ k := by
      refine (Finset.sum_subset (Finset.range_mono hwM) fun k _ hkn ↦ ?_).symm
      have hge : width x ≤ k := by simp only [Finset.mem_range] at hkn; omega
      simp [multiSumCol, show ¬ k < width x by omega]
    rw [hcut, multiSumVal_def, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k hk ↦
      multiSumCol_eq_sum count width bit x k (Finset.mem_range.mp hk)
  let bs : List Bool := (List.range M).map (multiSumBitAux count width bit x)
  have hbsVal : bitsToNat bs =
      ∑ k ∈ Finset.range M,
        ((multiSumCarry count width bit x k + multiSumCol count width bit x k) % 2) * 2 ^ k := by
    rw [bitsToNat_def]; simp only [bs, List.length_map, List.length_range]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by simpa using Finset.mem_range.mp hk)]
    simp only [List.getElem_range, Option.map_some, Option.getD_some, multiSumBitAux]
    have hlt2 := Nat.mod_lt (multiSumCarry count width bit x k + multiSumCol count width bit x k)
      (by decide : 0 < 2)
    by_cases h1 : (multiSumCarry count width bit x k + multiSumCol count width bit x k) % 2 = 1
    · simp [h1]
    · simp [show (multiSumCarry count width bit x k + multiSumCol count width bit x k) % 2 = 0 by
        omega]
  have hid := sum_col_carry_identity (multiSumCol count width bit x)
    (multiSumCarry count width bit x) rfl (fun _ ↦ rfl) M
  rw [← hbsVal, hcolSum] at hid
  have hcarry0 : multiSumCarry count width bit x M = 0 := by
    by_contra hne
    have hmul : 2 ^ M ≤ multiSumCarry count width bit x M * 2 ^ M :=
      Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hne)
    omega
  rw [hcarry0, zero_mul, add_zero] at hid
  rw [← hid, getD_encodeBinaryNat_bitsToNat, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by simpa using hjM)]; simp

theorem computableInPolyTime_multiSumBitsFixed {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {count width outWidth : α → ℕ} {bit : (α × ℕ) × ℕ → Bool}
    (hcount : Computability.ComputableInPolyTime ea Computability.unaryUnit count)
    (hwidth : Computability.ComputableInPolyTime ea Computability.unaryUnit width)
    (houtWidth : Computability.ComputableInPolyTime ea Computability.unaryUnit outWidth)
    (hbit : Computability.ComputableInPolyTime
      (Computability.encodeProdList
        (Computability.encodeProdList ea Computability.unaryUnit)
        Computability.unaryUnit)
      Computability.encodeBool bit) :
    Computability.ComputableInPolyTime ea (id : List Bool → List Bool)
      (multiSumBitsFixed count width outWidth bit) := by
  let enc1 := encodeProdList ea unaryUnit
  have hcol : ComputableInPolyTime enc1 unaryUnit
      (fun p : α × ℕ ↦ multiSumCol count width bit p.1 p.2) :=
    (pfst.comp hcount).count_lt
      ((plt (pfst.comp psnd) ((pfst.comp pfst).comp hwidth)).and
        ((((pfst.comp pfst).prodMk psnd).prodMk (pfst.comp psnd)).comp hbit))
  let step : ((α × ℕ) × ℕ) × List Bool → List Bool :=
    fun q ↦ List.replicate ((q.2.length + multiSumCol count width bit q.1.1.1 q.1.2) / 2) true
  have hinv : ∀ (p : α × ℕ) (k : ℕ),
      iterUnary step (fun _ ↦ []) p k =
        List.replicate (multiSumCarry count width bit p.1 k) true := fun p k ↦ by
    induction k with
    | zero => simp [multiSumCarry]
    | succ k ih => rw [iterUnary_succ, ih]; simp [step, multiSumCarry]
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList enc1 unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    ((pdiv (padd (psnd.comp (computableInPolyTime_length (id : List Bool → List Bool)))
      (((pfst.comp (pfst.comp pfst)).prodMk (pfst.comp psnd)).comp hcol)) (pconst 2)).prodMk
      (pconst true)).comp computableInPolyTime_list_replicate
  rcases hcount.exists_output_length_poly with ⟨Bc, hBc⟩
  have hcarry : ComputableInPolyTime enc1 unaryUnit
      (fun p : α × ℕ ↦ multiSumCarry count width bit p.1 p.2) :=
    ((psnd.iterate_unary (ea := enc1) (pconst []) hstep Bc fun p k _ ↦ by
      rw [hinv p k, List.length_replicate]
      refine (multiSumCarry_le count width bit p.1 k).trans ?_
      have hb := hBc p.1; simp only [length_unaryUnit] at hb
      exact hb.trans (Bc.monotone_eval_nat (by simp [enc1, length_encodeProdList]))).comp
      (computableInPolyTime_length (id : List Bool → List Bool))).of_eq fun p ↦ by simp [hinv]
  have hbitAux : ComputableInPolyTime enc1 encodeBool
      (fun p : α × ℕ ↦ multiSumBitAux count width bit p.1 p.2) :=
    peq (pmod (padd hcarry hcol) (pconst 2)) (pconst 1)
  exact (houtWidth.build_bool_list hbitAux).of_eq fun x ↦ by
    rw [multiSumBitsFixed_def]
    exact List.map_congr_left fun j _ ↦ multiSumBitAux_eq_getD count width bit x j

theorem computableInPolyTime_encodeBinaryNat_multiSum {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {count width : α → ℕ} {bit : (α × ℕ) × ℕ → Bool}
    (hcount : Computability.ComputableInPolyTime ea Computability.unaryUnit count)
    (hwidth : Computability.ComputableInPolyTime ea Computability.unaryUnit width)
    (hbit : Computability.ComputableInPolyTime
      (Computability.encodeProdList
        (Computability.encodeProdList ea Computability.unaryUnit)
        Computability.unaryUnit)
      Computability.encodeBool bit) :
    Computability.ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ Computability.encodeBinaryNat (multiSumVal count width bit x)) :=
  ((computableInPolyTime_multiSumBitsFixed hcount hwidth (padd hwidth hcount) hbit).comp
    computableInPolyTime_trimTrailingFalse).of_eq fun x ↦ by
      dsimp only [Function.comp_apply]
      rw [trimTrailingFalse_eq_encodeBinaryNat,
        bitsToNat_multiSumBitsFixed count width (fun x ↦ width x + count x) bit x
          (multiSumVal_lt_two_pow count width bit x)]

private def prefixNat (bs : List Bool) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, if bs.getD j false then 2 ^ j else 0

private lemma prefixNat_lt_two_pow (bs : List Bool) (k : ℕ) : prefixNat bs k < 2 ^ k := by
  induction k with
  | zero => simp [prefixNat]
  | succ k ih =>
    rw [prefixNat, Finset.sum_range_succ, pow_succ']
    change prefixNat bs k + (if bs.getD k false then 2 ^ k else 0) < 2 * 2 ^ k
    split_ifs <;> omega

private lemma prefixNat_eq_bitsToNat {bs : List Bool} {k : ℕ} (hk : bs.length ≤ k) :
    prefixNat bs k = bitsToNat bs := by
  rw [prefixNat, bitsToNat_def]
  refine (Finset.sum_subset (Finset.range_mono hk) fun j _ hjn ↦ ?_).symm
  have hge : bs.length ≤ j := by simp only [Finset.mem_range] at hjn; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; simp

private lemma computableInPolyTime_bitsLt :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      encodeBool (fun p : List Bool × List Bool ↦ decide (bitsToNat p.1 < bitsToNat p.2)) := by
  let enc := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  let encS := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  let step : ((List Bool × List Bool) × ℕ) × List Bool → List Bool := fun q ↦
    let a := q.1.1.1.getD q.1.2 false; let b := q.1.1.2.getD q.1.2 false
    [if a == b then q.2.headD false else b]
  have hinv : ∀ (p : List Bool × List Bool) (k : ℕ),
      iterUnary step (fun _ ↦ [false]) p k = [decide (prefixNat p.1 k < prefixNat p.2 k)] := by
    intro ⟨A, B⟩ k
    induction k with
    | zero => simp [prefixNat]
    | succ k ih =>
      rw [iterUnary_succ, ih]; dsimp only [step, List.headD_cons]
      have hA := prefixNat_lt_two_pow A k; have hB := prefixNat_lt_two_pow B k
      have hpA : prefixNat A (k + 1) = prefixNat A k + if A.getD k false then 2 ^ k else 0 := by
        simp [prefixNat, Finset.sum_range_succ]
      have hpB : prefixNat B (k + 1) = prefixNat B k + if B.getD k false then 2 ^ k else 0 := by
        simp [prefixNat, Finset.sum_range_succ]
      cases ha : A.getD k false <;> cases hb : B.getD k false <;>
        simp only [ha, hb, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, add_zero]
          at hpA hpB ⊢
      · congr 1; exact decide_eq_decide.mpr (by omega)
      · rw [show (false == true) = false by rfl]; simp [show prefixNat A (k + 1) <
          prefixNat B (k + 1) by omega]
      · rw [show (true == false) = false by rfl]; simp [show ¬ prefixNat A (k + 1) <
          prefixNat B (k + 1) by omega]
      · congr 1; exact decide_eq_decide.mpr (by omega)
  have ha : ComputableInPolyTime encS encodeBool
      (fun q : ((List Bool × List Bool) × ℕ) × List Bool ↦ q.1.1.1.getD q.1.2 false) :=
    pgetD (pfst.comp (pfst.comp pfst)) (pfst.comp psnd)
  have hb : ComputableInPolyTime encS encodeBool
      (fun q : ((List Bool × List Bool) × ℕ) × List Bool ↦ q.1.1.2.getD q.1.2 false) :=
    pgetD (pfst.comp (pfst.comp psnd)) (pfst.comp psnd)
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool) step :=
    (ComputableInPolyTime.ite (ha.beq_bool hb)
      (psnd.comp computableInPolyTime_list_headD) hb).comp
      computableInPolyTime_list_encodeBool_to_list
  have hbound : ComputableInPolyTime enc unaryUnit
      (fun p : List Bool × List Bool ↦ p.1.length + p.2.length) :=
    padd (pfst.comp (computableInPolyTime_length (id : List Bool → List Bool)))
      (psnd.comp (computableInPolyTime_length (id : List Bool → List Bool)))
  exact ((hbound.iterate_unary (ea := enc) (pconst [false]) hstep (Polynomial.C 1) fun p k _ ↦ by
    rw [hinv p k]; simp).comp computableInPolyTime_list_headD).of_eq fun ⟨A, B⟩ ↦ by
      dsimp only [Function.comp_apply]
      rw [hinv (A, B) (A.length + B.length), List.headD_cons,
        prefixNat_eq_bitsToNat (Nat.le_add_right A.length B.length),
        prefixNat_eq_bitsToNat (Nat.le_add_left B.length A.length)]

private def subBorrow (A B : List Bool) : ℕ → Bool
  | 0 => false
  | k + 1 =>
    let a := A.getD k false; let b := B.getD k false; let r := subBorrow A B k
    (!a && (b || r)) || (b && r)

private def subDiffBit (A B : List Bool) (k : ℕ) : Bool :=
  !(A.getD k false == B.getD k false) != subBorrow A B k

private lemma sub_bits_identity (A B : List Bool) (k : ℕ) :
    (∑ j ∈ Finset.range k, if subDiffBit A B j then 2 ^ j else 0) + prefixNat B k =
      prefixNat A k + (if subBorrow A B k then 2 ^ k else 0) := by
  induction k with
  | zero => simp [prefixNat, subBorrow]
  | succ k ih =>
    rw [Finset.sum_range_succ, prefixNat, Finset.sum_range_succ, prefixNat, Finset.sum_range_succ,
      pow_succ']
    change ((∑ j ∈ Finset.range k, if subDiffBit A B j then 2 ^ j else 0) +
        (if subDiffBit A B k then 2 ^ k else 0)) +
        (prefixNat B k + if B.getD k false then 2 ^ k else 0) =
      (prefixNat A k + if A.getD k false then 2 ^ k else 0) +
        if subBorrow A B (k + 1) then 2 * 2 ^ k else 0
    have hstep : (if subDiffBit A B k then 2 ^ k else 0) + (if B.getD k false then 2 ^ k else 0) +
        (if subBorrow A B k then 2 ^ k else 0) =
        (if A.getD k false then 2 ^ k else 0) +
          (if subBorrow A B (k + 1) then 2 * 2 ^ k else 0) := by
      have hbit : ∀ a b r : Bool,
          (if (!(a == b) != r) then 2 ^ k else 0) + (if b then 2 ^ k else 0) +
            (if r then 2 ^ k else 0) =
          (if a then 2 ^ k else 0) + (if ((!a && (b || r)) || (b && r)) then 2 * 2 ^ k else 0) :=
        fun a b r ↦ by cases a <;> cases b <;> cases r <;> simp <;> omega
      exact hbit (A.getD k false) (B.getD k false) (subBorrow A B k)
    omega

private lemma computableInPolyTime_binSubRaw :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool)
      (fun p : List Bool × List Bool ↦
        trimTrailingFalse ((List.range (p.1.length + p.2.length)).map (subDiffBit p.1 p.2))) := by
  let enc := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  let enc1 := encodeProdList enc unaryUnit
  let encS := encodeProdList (encodeProdList enc1 unaryUnit) (id : List Bool → List Bool)
  let step : (((List Bool × List Bool) × ℕ) × ℕ) × List Bool → List Bool := fun q ↦
    let a := q.1.1.1.1.getD q.1.2 false; let b := q.1.1.1.2.getD q.1.2 false
    let r := q.2.headD false
    [(!a && (b || r)) || (b && r)]
  have hinv : ∀ (q : (List Bool × List Bool) × ℕ) (k : ℕ),
      iterUnary step (fun _ ↦ [false]) q k = [subBorrow q.1.1 q.1.2 k] := fun ⟨_, _⟩ k ↦ by
    induction k with | zero => simp [subBorrow] | succ k ih => rw [iterUnary_succ, ih]; rfl
  have ha : ComputableInPolyTime encS encodeBool
      (fun q : (((List Bool × List Bool) × ℕ) × ℕ) × List Bool ↦ q.1.1.1.1.getD q.1.2 false) :=
    pgetD (pfst.comp (pfst.comp (pfst.comp pfst))) (pfst.comp psnd)
  have hb : ComputableInPolyTime encS encodeBool
      (fun q : (((List Bool × List Bool) × ℕ) × ℕ) × List Bool ↦ q.1.1.1.2.getD q.1.2 false) :=
    pgetD (pfst.comp (pfst.comp (pfst.comp psnd))) (pfst.comp psnd)
  have hr : ComputableInPolyTime encS encodeBool
      (fun q : (((List Bool × List Bool) × ℕ) × ℕ) × List Bool ↦ q.2.headD false) :=
    psnd.comp computableInPolyTime_list_headD
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool) step :=
    ((ha.not.and (hb.or hr)).or (hb.and hr)).comp computableInPolyTime_list_encodeBool_to_list
  have hbor : ComputableInPolyTime enc1 encodeBool
      (fun p : (List Bool × List Bool) × ℕ ↦ subBorrow p.1.1 p.1.2 p.2) :=
    ((psnd.iterate_unary (ea := enc1) (pconst [false]) hstep (Polynomial.C 1) fun q k _ ↦ by
      rw [hinv q k]; simp).comp computableInPolyTime_list_headD).of_eq fun q ↦ by
        dsimp only [Function.comp_apply]; rw [hinv q q.2]; rfl
  have hdiff : ComputableInPolyTime enc1 encodeBool
      (fun p : (List Bool × List Bool) × ℕ ↦ subDiffBit p.1.1 p.1.2 p.2) :=
    (((pgetD (pfst.comp pfst) psnd).beq_bool (pgetD (pfst.comp psnd) psnd)).not.beq_bool
      hbor).not.of_eq fun ⟨⟨A, B⟩, k⟩ ↦ by
        dsimp only [Function.comp_apply, subDiffBit]
        cases A.getD k false <;> cases B.getD k false <;> cases subBorrow A B k <;> rfl
  have hW : ComputableInPolyTime enc unaryUnit
      (fun p : List Bool × List Bool ↦ p.1.length + p.2.length) :=
    padd (pfst.comp (computableInPolyTime_length (id : List Bool → List Bool)))
      (psnd.comp (computableInPolyTime_length (id : List Bool → List Bool)))
  exact (hW.build_bool_list (ea := enc) hdiff).comp computableInPolyTime_trimTrailingFalse

private lemma binSubRaw_eq_encodeBinaryNat {A B : List Bool} (hle : bitsToNat B ≤ bitsToNat A) :
    trimTrailingFalse ((List.range (A.length + B.length)).map (subDiffBit A B)) =
      encodeBinaryNat (bitsToNat A - bitsToNat B) := by
  let W := A.length + B.length
  let ds := (List.range W).map (subDiffBit A B)
  have hds : bitsToNat ds = ∑ j ∈ Finset.range W, if subDiffBit A B j then 2 ^ j else 0 := by
    rw [bitsToNat_def]; simp only [ds, List.length_map, List.length_range]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by simpa using Finset.mem_range.mp hj)]; simp
  have hid := sub_bits_identity A B W
  rw [← hds, prefixNat_eq_bitsToNat (Nat.le_add_right A.length B.length),
    prefixNat_eq_bitsToNat (Nat.le_add_left B.length A.length)] at hid
  have hlt : bitsToNat ds < 2 ^ W := by
    simpa [ds, List.length_map, List.length_range] using bitsToNat_lt_two_pow ds
  have hbor0 : subBorrow A B W = false := by
    by_contra htrue
    rw [Bool.eq_true_of_not_eq_false htrue] at hid; simp only [↓reduceIte] at hid; omega
  rw [hbor0] at hid; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hid
  rw [trimTrailingFalse_eq_encodeBinaryNat]
  change encodeBinaryNat (bitsToNat ds) = _; congr 1; omega

theorem computableInPolyTime_encodeSignedSub {α αΓ : Type}
    {ea : α → List αΓ} {P N : α → ℕ}
    (hP : Computability.ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ Computability.encodeBinaryNat (P x)))
    (hN : Computability.ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ Computability.encodeBinaryNat (N x))) :
    Computability.ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ Computability.encodeBinaryNat (encodeSignedInt ((P x : ℤ) - (N x : ℤ)))) := by
  let enc := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  have hswap : ComputableInPolyTime enc enc (fun p : List Bool × List Bool ↦ (p.2, p.1)) :=
    psnd.prodMk pfst
  have hsigned : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : List Bool × List Bool ↦
        encodeBinaryNat (encodeSignedInt ((bitsToNat p.1 : ℤ) - (bitsToNat p.2 : ℤ)))) := by
    refine (ComputableInPolyTime.ite computableInPolyTime_bitsLt
      (pcons (pconst true) (hswap.comp computableInPolyTime_binSubRaw))
      (ComputableInPolyTime.ite (hswap.comp computableInPolyTime_bitsLt)
        (pcons (pconst false) computableInPolyTime_binSubRaw)
        (pconst []))).of_eq fun ⟨A, B⟩ ↦ ?_
    change (if decide (bitsToNat A < bitsToNat B) then
        true :: trimTrailingFalse ((List.range (B.length + A.length)).map (subDiffBit B A))
      else if decide (bitsToNat B < bitsToNat A) then
        false :: trimTrailingFalse ((List.range (A.length + B.length)).map (subDiffBit A B))
      else []) = encodeBinaryNat (encodeSignedInt ((bitsToNat A : ℤ) - (bitsToNat B : ℤ)))
    by_cases hlt : bitsToNat A < bitsToNat B
    · rw [decide_eq_true hlt, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        binSubRaw_eq_encodeBinaryNat (by omega),
        show (bitsToNat A : ℤ) - (bitsToNat B : ℤ) = -((bitsToNat B - bitsToNat A : ℕ) : ℤ) by
          omega,
        encodeSignedInt_neg_of_pos (by omega), encodeBinaryNat_two_mul_add_one]
    · rw [decide_eq_false hlt, ite_eq_right_iff.mpr fun h ↦ by cases h]
      by_cases hgt : bitsToNat B < bitsToNat A
      · rw [decide_eq_true hgt, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          binSubRaw_eq_encodeBinaryNat (by omega),
          show (bitsToNat A : ℤ) - (bitsToNat B : ℤ) = ((bitsToNat A - bitsToNat B : ℕ) : ℤ) by
            omega,
          encodeSignedInt_ofNat, encodeBinaryNat_two_mul (by omega)]
      · rw [decide_eq_false hgt, ite_eq_right_iff.mpr fun h ↦ (by cases h),
          show (bitsToNat A : ℤ) - (bitsToNat B : ℤ) = ((0 : ℕ) : ℤ) by omega,
          encodeSignedInt_ofNat]; simp
  exact ((hP.prodMk hN).comp hsigned).of_eq fun x ↦ by simp [bitsToNat_encodeBinaryNat]

/-! ### Section 5: `Partition ≤_p SubsetSum` and NP-Hardness of `subsetSumLanguage` -/

/-- Karp reduction from `Computability.partitionLanguage` to `subsetSumLanguage`. -/
def partitionToSubsetSum (ds : List ℕ) : List ℤ × ℤ :=
  if ds.sum % 2 = 0 then (ds.map Int.ofNat, (ds.sum / 2 : ℤ)) else ([], 1)

theorem partitionToSubsetSum_def (ds : List ℕ) :
    partitionToSubsetSum ds =
      if ds.sum % 2 = 0 then (ds.map Int.ofNat, (ds.sum / 2 : ℤ)) else ([], 1) := by rfl

theorem partitionToSubsetSum_mem_iff (ds : List ℕ) :
    partitionToSubsetSum ds ∈ subsetSumLanguage ↔ ds ∈ Computability.partitionLanguage := by
  rw [partitionToSubsetSum_def, mem_partitionLanguage_iff_twoWayPartitionImb_eq_zero,
    Finset.twoWayPartitionImb_eq_zero_iff]
  have hsum_fin : (∑ i : Fin ds.length, ds[i]) = ds.sum := by simp [Fin.sum_univ_getElem]
  by_cases heven : ds.sum % 2 = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd heven h, mem_subsetSumLanguage_iff]; dsimp only
    let e : Fin (ds.map Int.ofNat).length ≃ Fin ds.length := finCongr (List.length_map _)
    constructor
    · rintro ⟨S, hS⟩
      let E : Finset (Fin ds.length) := S.map e.toEmbedding
      have hES : (∑ i ∈ E, (ds[i] : ℤ)) = (ds.sum / 2 : ℤ) := by
        rw [← hS, Finset.sum_map]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [e]
      have hEN : ∑ i ∈ E, ds[i] = ds.sum / 2 :=
        Int.ofNat.inj (by simpa using hES : ((∑ i ∈ E, ds[i] : ℕ) : ℤ) = ((ds.sum / 2 : ℕ) : ℤ))
      have hcompl : (∑ i ∈ E, ds[i]) + (∑ i ∈ Eᶜ, ds[i]) = ds.sum := by
        rw [Finset.sum_add_sum_compl E (fun i : Fin ds.length ↦ ds[i]), hsum_fin]
      exact ⟨E, by exact_mod_cast (by omega : ∑ i ∈ E, ds[i] = ∑ i ∈ Eᶜ, ds[i])⟩
    · rintro ⟨E, hE⟩
      have hEN : ∑ i ∈ E, ds[i] = ∑ i ∈ Eᶜ, ds[i] := by exact_mod_cast hE
      have hcompl : (∑ i ∈ E, ds[i]) + (∑ i ∈ Eᶜ, ds[i]) = ds.sum := by
        rw [Finset.sum_add_sum_compl E (fun i : Fin ds.length ↦ ds[i]), hsum_fin]
      refine ⟨E.map e.symm.toEmbedding, ?_⟩
      rw [Finset.sum_map]; simp only [Equiv.toEmbedding_apply]
      have hEq : (∑ i ∈ E, (ds.map Int.ofNat)[e.symm i]) = ((∑ i ∈ E, ds[i] : ℕ) : ℤ) := by
        rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [e]
      rw [hEq, show ∑ i ∈ E, ds[i] = ds.sum / 2 by omega]; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heven, mem_subsetSumLanguage_iff]; dsimp only
    constructor
    · rintro ⟨S, hS⟩
      have hS0 : S = ∅ := by ext i; exact Fin.elim0 (i.cast (by simp))
      rw [hS0, Finset.sum_empty] at hS; omega
    · rintro ⟨E, hE⟩
      have hEN : ∑ i ∈ E, ds[i] = ∑ i ∈ Eᶜ, ds[i] := by exact_mod_cast hE
      have hcompl : (∑ i ∈ E, ds[i]) + (∑ i ∈ Eᶜ, ds[i]) = ds.sum := by
        rw [Finset.sum_add_sum_compl E (fun i : Fin ds.length ↦ ds[i]), hsum_fin]
      omega

theorem computableInPolyTime_partitionToSubsetSum :
    Computability.ComputableInPolyTime Computability.encodeBinaryNatList encodeSubsetSum
      partitionToSubsetSum := by
  let width : List Bool → ℕ := fun L ↦ L.length / 2
  have hwidth : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit width :=
    pdiv (computableInPolyTime_length (id : List Bool → List Bool)) (pconst 2)
  have hsumBits := computableInPolyTime_encodeBinaryNat_multiSum computableInPolyTime_natListLen
    hwidth computableInPolyTime_natListElemBit
  let enc1 := encodeProdList (id : List Bool → List Bool) unaryUnit
  have helemBits := computableInPolyTime_natListElemBitLen.build_bool_list (ea := enc1)
    computableInPolyTime_natListElemBit
  have hdoubled :=
    (ComputableInPolyTime.ite (plt (pconst 0) computableInPolyTime_natListElemBitLen)
      (pcons (pconst false) helemBits) (pconst [])).comp computableInPolyTime_wrapBinaryNat
  have hfull := ComputableInPolyTime.ite (hsumBits.comp computableInPolyTime_list_headD).not
    (papp (hsumBits.comp computableInPolyTime_wrapBinaryNat)
      (computableInPolyTime_natListLen.build_flatMap_bool hdoubled))
    (pconst (encodeSubsetSum ([], 1)))
  refine hfull.reencode fun ds ↦ ?_
  set L := encodeBinaryNatList ds
  have hval :
      multiSumVal natListLen width (fun p ↦ natListElemBit p.1.1 p.1.2 p.2) L = ds.sum := by
    rw [multiSumVal_def, natListLen_encodeBinaryNatList]
    have hterm : ∀ i ∈ Finset.range ds.length,
        (∑ j ∈ Finset.range (width L), if natListElemBit L i j then 2 ^ j else 0) = ds[i]! := by
      intro i hi; have hi' : i < ds.length := Finset.mem_range.mp hi
      have hlen_le : (encodeBinaryNat ds[i]).length ≤ width L := by
        rw [← natListElemBitLen_encodeBinaryNatList ds hi', natListElemBitLen_def,
          natListElemStart_def]
        have hle := List.length_filter_le
          (fun p ↦ decide (natListDelimsBefore (encodeBinaryNatList ds) p < i + 1))
          (List.range ((encodeBinaryNatList ds).length / 2))
        rw [List.length_range] at hle; dsimp only [width, L]; omega
      rw [Finset.sum_congr rfl fun j _ ↦ by rw [natListElemBit_encodeBinaryNatList ds hi' j]]
      have hsub : (∑ j ∈ Finset.range (width L),
            if (encodeBinaryNat ds[i]).getD j false then 2 ^ j else 0) =
          bitsToNat (encodeBinaryNat ds[i]) := by
        rw [bitsToNat_def]
        refine (Finset.sum_subset (Finset.range_mono hlen_le) fun j _ hjn ↦ ?_).symm
        have hge : (encodeBinaryNat ds[i]).length ≤ j := by
          simp only [Finset.mem_range] at hjn; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; simp
      rw [hsub, bitsToNat_encodeBinaryNat, getElem!_pos ds i hi']
    rw [Finset.sum_congr rfl hterm]
    have hsum_get : ∀ l : List ℕ, ∑ i ∈ Finset.range l.length, l[i]! = l.sum := fun l ↦ by
      induction l with
      | nil => simp
      | cons d l ih =>
        rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, add_comm]
        simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, ih]
    exact hsum_get ds
  simp only [Function.comp_apply, hval, headD_encodeBinaryNat]
  rw [partitionToSubsetSum_def]
  by_cases heven : ds.sum % 2 = 0
  · have hflag : (!decide (ds.sum % 2 = 1)) = true := by simp [heven]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd heven h, ite_eq_left_iff.mpr fun h ↦ absurd hflag h,
      encodeSubsetSum_def, encodeIntList_def]; dsimp only
    rw [List.map_cons, encodeBinaryNatList_cons, ← wrapBinaryNat_def]
    have htarget : encodeSignedInt (ds.sum / 2 : ℤ) = ds.sum := by
      rw [show (ds.sum / 2 : ℤ) = ((ds.sum / 2 : ℕ) : ℤ) by simp, encodeSignedInt_ofNat]; omega
    rw [htarget]; congr 1
    rw [natListLen_encodeBinaryNatList, encodeBinaryNatList_eq_flatMap, List.map_map,
      List.flatMap_map]
    have hds_eq : ds = (List.range ds.length).map (fun i ↦ ds[i]!) :=
      List.ext_getElem (by simp) fun i hi _ ↦ by
        simp only [List.getElem_map, List.getElem_range, getElem!_pos ds i hi]
    conv_lhs => rw [hds_eq, List.flatMap_map]
    refine List.flatMap_congr fun i hi ↦ ?_
    have hi' : i < ds.length := List.mem_range.mp hi
    dsimp only [Function.comp_def]
    rw [getElem!_pos ds i hi', Int.ofNat_eq_natCast, encodeSignedInt_ofNat,
      natListElemBitLen_encodeBinaryNatList ds hi']; congr 1
    have hbits : (List.range (encodeBinaryNat ds[i]).length).map (fun j ↦ natListElemBit L i j) =
        encodeBinaryNat ds[i] :=
      List.ext_getElem (by simp) fun j hj _ ↦ by
        simp only [List.length_map, List.length_range] at hj
        simp only [List.getElem_map, List.getElem_range]
        rw [natListElemBit_encodeBinaryNatList ds hi' j, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hj]; rfl
    rw [hbits]
    rcases Nat.eq_zero_or_pos ds[i] with h0 | hpos
    · simp [h0]
    · have hlen_pos : 0 < (encodeBinaryNat ds[i]).length := by
        by_contra hlen0
        have hz : (encodeBinaryNat ds[i]).length = 0 := by omega
        have heq := encodeBinaryNat_injective
          ((List.length_eq_zero_iff.mp hz).trans encodeBinaryNat_zero.symm)
        omega
      rw [decide_eq_true hlen_pos, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        encodeBinaryNat_two_mul hpos]
  · have hflag : (!decide (ds.sum % 2 = 1)) = false := by
      simp [show ds.sum % 2 = 1 by omega]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h heven,
      ite_eq_right_iff.mpr fun h ↦ by rw [hflag] at h; cases h]

theorem polyTimeManyOneReducible_partition_subsetSum :
    Computability.PolyTimeManyOneReducible Computability.encodeBinaryNatList encodeSubsetSum
      Computability.partitionLanguage subsetSumLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨partitionToSubsetSum, computableInPolyTime_partitionToSubsetSum,
      fun ds ↦ (partitionToSubsetSum_mem_iff ds).symm⟩

theorem subsetSumLanguage_isNPHard :
    Computability.IsNPHard encodeSubsetSum subsetSumLanguage :=
  Computability.IsNPHard.of_threeSAT_reducible
    (Computability.polyTimeManyOneReducible_threeSAT_partition.trans
      polyTimeManyOneReducible_partition_subsetSum)

end Papers.arxiv_2006_07432
