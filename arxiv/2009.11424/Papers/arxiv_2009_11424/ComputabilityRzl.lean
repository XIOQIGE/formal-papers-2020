module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anggha Nugraha, Maarten McKubre-Jordens,
   Hannes Diener, "Na\"ive Infinitesimal Analysis: Its Construction and Its Properties",
   arXiv:2009.11424, https://arxiv.org/abs/2009.11424. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_11424.ComputabilityReal
import Mathlib.Data.List.GetD
import Mathlib.RingTheory.HahnSeries.Multiplication

/-!
# Type-2 Representation and Computable Arithmetic on $\mathbb{R}^{Z_<}$

This module formalizes the canonical Type-2 representation `rzlRep : Weihrauch.Representation Rzl`,
the computable subset `IsComputableRzl` ($\mathbb{R}_c^{Z_<}$), concrete examples (`0`, `1`, `eps`,
`omega`, `funnyRzl`), and Type-2 computability of addition, negation, subtraction, and
multiplication on $\mathbb{R}^{Z_<}$, yielding the subring `computableRzlSubring`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2009_11424

open Computability Weihrauch

/-! ### Private Combinators for Computable Finite Sums and Prefix Stability -/

private abbrev encodeRatRzl (q : ℚ) : ℕ := @Encodable.encode ℚ Primcodable.toEncodable q

private theorem ofNat_encodeRatRzl (q : ℚ) : Denumerable.ofNat ℚ (encodeRatRzl q) = q :=
  Denumerable.ofNat_encode q

private theorem nat_pair_lt_sq (a b : ℕ) : Nat.pair a b < (a + b + 1) ^ 2 := by
  rw [Nat.pair]
  split_ifs with h <;> nlinarith

private theorem nat_le_two_pow_rzl (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
  exact_mod_cast Nat.lt_two_pow_self.le

private theorem computable_natSq : Computable fun n : ℕ ↦ n ^ 2 :=
  (Primrec.nat_mul.to_comp.comp Computable.id Computable.id).of_eq fun n ↦ (sq n).symm

private theorem getD_prefix_eq {u v : List ℕ} {i : ℕ} (huv : u <+: v) (hi : i < u.length) :
    v.getD i 0 = u.getD i 0 := by
  have hlen := huv.length_le
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by omega), huv.getElem hi]

private def natRangeSum {α : Type*} (g : α → ℕ → ℕ) (a : α) : ℕ → ℕ
  | 0 => 0
  | n + 1 => natRangeSum g a n + g a n

private theorem natRangeSum_eq_finset {α : Type*} (g : α → ℕ → ℕ) (a : α) :
    ∀ n : ℕ, natRangeSum g a n = ∑ i ∈ Finset.range n, g a i
  | 0 => by simp [natRangeSum]
  | n + 1 => by simp [natRangeSum, Finset.sum_range_succ, natRangeSum_eq_finset g a n]

private theorem computable_natRangeSum {α : Type*} [Primcodable α] {g : α → ℕ → ℕ}
    (hg : Computable₂ g) : Computable₂ (natRangeSum g) := by
  have hrec := Computable.nat_rec (α := α × ℕ) Computable.snd (Computable.const 0)
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (hg.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))).to₂
  refine Computable₂.mk <| hrec.of_eq fun ⟨a, n⟩ ↦ ?_
  dsimp only
  induction n with
  | zero => rfl
  | succ k ih => dsimp only; rw [natRangeSum, ih]

private def ratRangeSum {α : Type*} (g : α → ℕ → ℚ) (a : α) : ℕ → ℚ
  | 0 => 0
  | n + 1 => ratRangeSum g a n + g a n

private theorem ratRangeSum_eq_finset {α : Type*} (g : α → ℕ → ℚ) (a : α) :
    ∀ n : ℕ, ratRangeSum g a n = ∑ i ∈ Finset.range n, g a i
  | 0 => by simp [ratRangeSum]
  | n + 1 => by simp [ratRangeSum, Finset.sum_range_succ, ratRangeSum_eq_finset g a n]

private theorem computable_ratRangeSum {α : Type*} [Primcodable α] {g : α → ℕ → ℚ}
    (hg : Computable₂ g) : Computable₂ (ratRangeSum g) := by
  have hrec := Computable.nat_rec (α := α × ℕ) Computable.snd (Computable.const (0 : ℚ))
    (computable_rat_add.comp (Computable.snd.comp Computable.snd)
      (hg.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))).to₂
  refine Computable₂.mk <| hrec.of_eq fun ⟨a, n⟩ ↦ ?_
  dsimp only
  induction n with
  | zero => rfl
  | succ k ih => dsimp only; rw [ratRangeSum, ih]

/-! ### Representation `rzlRep` and Computable Elements $\mathbb{R}_c^{Z_<}$ -/

/-- Predicate characterizing valid Baire-space codes for elements of `Rzl`: `p 0` records the
offset `k : ℕ` of infinite coordinates before index `0`, and each stream
`unpairSeq (tailSeq p) n` is a rapid Cauchy sequence of rationals for coordinate `n - k`. -/
def IsRzlCode (p : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, Computability.IsRapidCauchyRat (Weihrauch.unpairSeq (Weihrauch.tailSeq p) n)

theorem isRzlCode_def (p : ℕ → ℕ) :
    IsRzlCode p =
      ∀ n : ℕ, Computability.IsRapidCauchyRat (Weihrauch.unpairSeq (Weihrauch.tailSeq p) n) := by
  rfl

@[simp]
theorem isRzlCode_iff {p : ℕ → ℕ} :
    IsRzlCode p ↔
      ∀ n : ℕ, Computability.IsRapidCauchyRat (Weihrauch.unpairSeq (Weihrauch.tailSeq p) n) :=
  Iff.rfl

/-- Evaluate a valid `Rzl` code `p` to the corresponding element of `Rzl`. -/
noncomputable def evalRzlCode (p : ℕ → ℕ) (hp : IsRzlCode p) : Rzl :=
  ofLeftFinite
    (fun z ↦
      if z < -(p 0 : ℤ) then 0
      else (Computability.cauchyRepReal
        (Weihrauch.unpairSeq (Weihrauch.tailSeq p) (z + (p 0 : ℤ)).toNat)).get
        (Computability.dom_cauchyRepReal_iff.mpr (isRzlCode_iff.mp hp _)))
    (-(p 0 : ℤ))
    (fun z hz ↦ by simp [hz])

theorem evalRzlCode_def (p : ℕ → ℕ) (hp : IsRzlCode p) :
    evalRzlCode p hp =
      ofLeftFinite
        (fun z ↦
          if z < -(p 0 : ℤ) then 0
          else (Computability.cauchyRepReal
            (Weihrauch.unpairSeq (Weihrauch.tailSeq p) (z + (p 0 : ℤ)).toNat)).get
            (Computability.dom_cauchyRepReal_iff.mpr (isRzlCode_iff.mp hp _)))
        (-(p 0 : ℤ))
        (fun z hz ↦ by simp [hz]) := by
  rfl

@[simp]
theorem coeff_evalRzlCode_lt (p : ℕ → ℕ) (hp : IsRzlCode p) {z : ℤ} (hz : z < -(p 0 : ℤ)) :
    coeff (evalRzlCode p hp) z = 0 := by
  simp [evalRzlCode, hz]

theorem coeff_evalRzlCode_mem (p : ℕ → ℕ) (hp : IsRzlCode p) (n : ℕ) :
    coeff (evalRzlCode p hp) ((n : ℤ) - (p 0 : ℤ)) ∈
      Computability.cauchyRepReal (Weihrauch.unpairSeq (Weihrauch.tailSeq p) n) := by
  have hnot : ¬ ((n : ℤ) - (p 0 : ℤ) < -(p 0 : ℤ)) := by omega
  have hto : ((n : ℤ) - (p 0 : ℤ) + (p 0 : ℤ)).toNat = n := by
    rw [sub_add_cancel]; exact Int.toNat_natCast n
  simp only [evalRzlCode, coeff_ofLeftFinite, hnot, ↓reduceIte, hto]
  exact Part.get_mem _

/-- Canonical Type-2 representation of `Rzl` pairing an offset `k = p 0` with a sequence of rapid
Cauchy names for the coordinates `coeff x (n - k)`. -/
noncomputable def rzlRep : Weihrauch.Representation Rzl where
  toPFun p := ⟨IsRzlCode p, evalRzlCode p⟩
  surjective x := by
    rcases exists_coeff_eq_zero_below x with ⟨k₀, hk₀⟩
    set k : ℕ := (-k₀).toNat
    have hk_below : ∀ z < -(k : ℤ), coeff x z = 0 := fun z hz ↦ hk₀ z (by omega)
    choose u hu using fun n : ℕ ↦ cauchyRepReal.surjective (coeff x ((n : ℤ) - (k : ℤ)))
    let p : ℕ → ℕ := Weihrauch.prependNat k (Weihrauch.pairSeq u)
    have hp0 : p 0 = k := prependNat_zero k _
    have hp_unpair : ∀ n, unpairSeq (tailSeq p) n = u n := fun n ↦ by
      simp [p, tailSeq_prependNat, unpairSeq_pairSeq]
    have hcode : IsRzlCode p := isRzlCode_iff.mpr fun n ↦ by
      rw [hp_unpair n, ← dom_cauchyRepReal_iff]
      exact Part.dom_iff_mem.mpr ⟨coeff x ((n : ℤ) - (k : ℤ)), hu n⟩
    refine ⟨p, hcode, ?_⟩
    ext z
    by_cases hz : z < -(k : ℤ)
    · rw [coeff_evalRzlCode_lt p hcode (by rwa [hp0]), hk_below z hz]
    · set n : ℕ := (z + (k : ℤ)).toNat
      have hz_eq : z = (n : ℤ) - (k : ℤ) := by omega
      rw [hz_eq]
      have h1 := coeff_evalRzlCode_mem p hcode n
      rw [hp0, hp_unpair n] at h1
      exact Part.mem_unique h1 (hu n)

theorem rzlRep_apply_def (p : ℕ → ℕ) : rzlRep p = ⟨IsRzlCode p, evalRzlCode p⟩ := by
  rfl

/-- Membership characterization for `rzlRep`. -/
@[simp]
theorem mem_rzlRep_iff {p : ℕ → ℕ} {x : Rzl} :
    x ∈ rzlRep p ↔
      (∀ z < -(p 0 : ℤ), coeff x z = 0) ∧
      ∀ n : ℕ, coeff x ((n : ℤ) - (p 0 : ℤ)) ∈
        Computability.cauchyRepReal (Weihrauch.unpairSeq (Weihrauch.tailSeq p) n) := by
  rw [rzlRep_apply_def]
  constructor
  · rintro ⟨hcode, rfl⟩
    exact ⟨fun z hz ↦ coeff_evalRzlCode_lt p hcode hz, coeff_evalRzlCode_mem p hcode⟩
  · rintro ⟨hbelow, hmem⟩
    have hcode : IsRzlCode p := isRzlCode_iff.mpr fun n ↦
      dom_cauchyRepReal_iff.mp (Part.dom_iff_mem.mpr ⟨_, hmem n⟩)
    refine ⟨hcode, ?_⟩
    ext z
    by_cases hz : z < -(p 0 : ℤ)
    · rw [coeff_evalRzlCode_lt p hcode hz, hbelow z hz]
    · set n : ℕ := (z + (p 0 : ℤ)).toNat
      have hz_eq : z = (n : ℤ) - (p 0 : ℤ) := by omega
      rw [hz_eq]
      exact Part.mem_unique (coeff_evalRzlCode_mem p hcode n) (hmem n)

/-- Predicate asserting that an element of `Rzl` is computable
($\mathbf{z} \in \mathbb{R}_c^{Z_<}$). -/
def IsComputableRzl (x : Rzl) : Prop :=
  rzlRep.IsComputablePoint x

theorem isComputableRzl_def (x : Rzl) :
    IsComputableRzl x = rzlRep.IsComputablePoint x := by
  rfl

/-- Characterization of `IsComputableRzl` in terms of an offset `k : ℕ` and a computable
two-argument rational approximation function `μ : ℕ → ℕ → ℚ`. -/
theorem isComputableRzl_iff (x : Rzl) :
    IsComputableRzl x ↔
      ∃ (k : ℕ) (μ : ℕ → ℕ → ℚ), Computable₂ μ ∧
        (∀ z < -(k : ℤ), coeff x z = 0) ∧
        ∀ n ℓ : ℕ, |coeff x ((n : ℤ) - (k : ℤ)) - (μ n ℓ : ℝ)| ≤ (2 : ℝ) ^ (-(ℓ : ℤ)) := by
  rw [isComputableRzl_def, Representation.isComputablePoint_iff]
  constructor
  · rintro ⟨p, hp, hxp⟩
    rw [mem_rzlRep_iff] at hxp
    refine ⟨p 0, fun n ℓ ↦ Denumerable.ofNat ℚ (p (Nat.pair n ℓ + 1)), ?_, hxp.1, fun n ℓ ↦ ?_⟩
    · exact ((Computable.ofNat ℚ).comp
        (hp.comp (Computable.succ.comp
          (Primrec₂.natPair.to_comp.comp Computable.fst Computable.snd)))).to₂
    · simpa [unpairSeq_apply, tailSeq_apply] using
        abs_sub_ofNat_le_of_mem_cauchyRepReal (hxp.2 n) ℓ
  · rintro ⟨k, μ, hμ, hbelow, happrox⟩
    let ps : ℕ → ℕ → ℕ := fun n ℓ ↦ encodeRatRzl (μ n (ℓ + 1))
    have hps : Computable₂ ps :=
      (Computable.encode.comp
        (hμ.comp Computable.fst (Computable.succ.comp Computable.snd))).to₂
    let p : ℕ → ℕ := prependTag k (tupleStream ps)
    have hp : Computable p := computable_prependTag k (computable_tupleStream hps)
    refine ⟨p, hp, mem_rzlRep_iff.mpr ⟨?_, fun n ↦ ?_⟩⟩
    · simpa [p, prependTag_zero] using hbelow
    · rw [show p 0 = k from prependTag_zero k _, tailSeq_prependTag, unpairSeq_tupleStream]
      apply mem_cauchyRepReal_of_abs_sub_le
      intro ℓ
      dsimp only [ps]
      rw [ofNat_encodeRatRzl]
      simpa [show -((ℓ : ℤ) + 1) = -((ℓ + 1 : ℕ) : ℤ) by push_cast; ring] using
        happrox n (ℓ + 1)

/-! ### Basic Examples of Computable Elements in `Rzl` -/

/-- `0 : Rzl` is computable. -/
theorem isComputableRzl_zero : IsComputableRzl 0 := by
  rw [isComputableRzl_iff]
  refine ⟨0, fun _ _ ↦ 0, (Computable.const (0 : ℚ)).to₂, fun _ _ ↦ coeff_zero _, fun n ℓ ↦ ?_⟩
  simp

/-- `1 : Rzl` is computable. -/
theorem isComputableRzl_one : IsComputableRzl 1 := by
  rw [isComputableRzl_iff]
  refine ⟨0, fun n _ ↦ if n = 0 then 1 else 0, ?_, fun z hz ↦ by simp [show z ≠ 0 by omega],
    fun n ℓ ↦ ?_⟩
  · exact Computable₂.mk <| (Computable.cond (α := ℕ × ℕ)
      (Primrec.eq.decide.to_comp.comp Computable.fst (Computable.const 0))
      (Computable.const (1 : ℚ)) (Computable.const (0 : ℚ))).of_eq
      fun ⟨n, _⟩ ↦ by simp [Bool.cond_eq_ite]
  · by_cases hn : n = 0 <;> simp [hn]

/-- The canonical positive infinitesimal `eps` is computable. -/
theorem isComputableRzl_eps : IsComputableRzl eps := by
  rw [isComputableRzl_iff]
  refine ⟨0, fun n _ ↦ if n = 1 then 1 else 0, ?_, fun z hz ↦ by simp [show z ≠ 1 by omega],
    fun n ℓ ↦ ?_⟩
  · exact Computable₂.mk <| (Computable.cond (α := ℕ × ℕ)
      (Primrec.eq.decide.to_comp.comp Computable.fst (Computable.const 1))
      (Computable.const (1 : ℚ)) (Computable.const (0 : ℚ))).of_eq
      fun ⟨n, _⟩ ↦ by simp [Bool.cond_eq_ite]
  · by_cases hn : n = 1 <;> simp [hn]

/-- The canonical positive infinity `omega` is computable. -/
theorem isComputableRzl_omega : IsComputableRzl omega := by
  rw [isComputableRzl_iff]
  refine ⟨1, fun n _ ↦ if n = 0 then 1 else 0, ?_, fun z hz ↦ by simp [show z ≠ -1 by omega],
    fun n ℓ ↦ ?_⟩
  · exact Computable₂.mk <| (Computable.cond (α := ℕ × ℕ)
      (Primrec.eq.decide.to_comp.comp Computable.fst (Computable.const 0))
      (Computable.const (1 : ℚ)) (Computable.const (0 : ℚ))).of_eq
      fun ⟨n, _⟩ ↦ by simp [Bool.cond_eq_ite]
  · by_cases hn : n = 0
    · subst hn; simp
    · have hne : (n : ℤ) - 1 ≠ -1 := by omega
      simp [hn, hne]

/-- The element $\sum_{n \ge 0} (n + 1) e \varepsilon^n$ in `Rzl`. -/
noncomputable def funnyRzl : Rzl :=
  ofLeftFinite (fun z ↦ if 0 ≤ z then ((z.toNat + 1 : ℕ) : ℝ) * Real.exp 1 else 0) 0
    (fun z hz ↦ by simp [not_le.mpr hz])

theorem funnyRzl_def :
    funnyRzl = ofLeftFinite (fun z ↦ if 0 ≤ z then ((z.toNat + 1 : ℕ) : ℝ) * Real.exp 1 else 0) 0
      (fun z hz ↦ by simp [not_le.mpr hz]) := by
  rfl

@[simp]
theorem coeff_funnyRzl (z : ℤ) :
    coeff funnyRzl z = if 0 ≤ z then ((z.toNat + 1 : ℕ) : ℝ) * Real.exp 1 else 0 :=
  coeff_ofLeftFinite _ 0 _ z

/-- The series `funnyRzl` is a computable element of `Rzl`. -/
theorem isComputableRzl_funnyRzl : IsComputableRzl funnyRzl := by
  rw [isComputableRzl_iff]
  refine ⟨0, fun n ℓ ↦ ((n + 1 : ℕ) : ℚ) * expOneApprox (ℓ + n + 5), ?_,
    fun z hz ↦ by simp [show ¬ 0 ≤ z by omega], fun n ℓ ↦ ?_⟩
  · exact (computable_rat_mul.comp
      (computable_rat_ofNat.comp (Computable.succ.comp Computable.fst))
      (computable_expOneApprox.comp
        (Primrec.nat_add.to_comp.comp
          (Primrec.nat_add.to_comp.comp Computable.snd Computable.fst)
          (Computable.const 5)))).to₂
  · simp only [Nat.cast_zero, sub_zero, coeff_funnyRzl, Nat.cast_nonneg, ↓reduceIte,
      Int.toNat_natCast, Rat.cast_mul, Rat.cast_natCast]
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    have hexp := abs_exp_one_sub_approx_le (ℓ + n + 1)
    have hidx : ℓ + n + 1 + 4 = ℓ + n + 5 := by omega
    rw [hidx] at hexp
    calc (((n + 1 : ℕ) : ℝ)) * |Real.exp 1 - (expOneApprox (ℓ + n + 5) : ℝ)|
        ≤ (((n + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (-((ℓ + n + 1 : ℕ) + 1 : ℤ)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (-((ℓ + n + 1 : ℕ) + 1 : ℤ)) :=
          mul_le_mul_of_nonneg_right (nat_le_two_pow_rzl (n + 1)) (zpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ (-(ℓ : ℤ) - 1) := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; push_cast; ring
      _ ≤ (2 : ℝ) ^ (-(ℓ : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- Sample coordinate evaluations for `1 : Rzl`. -/
theorem example_one_coeffs :
    coeff 1 0 = 1 ∧ coeff 1 (-56) = 0 ∧ coeff 1 2454 = 0 := by
  simp

/-- Sample negative-index coordinate evaluation for `funnyRzl`. -/
theorem example_funnyRzl_neg_coeff : coeff funnyRzl (-12964) = 0 := by
  simp

/-! ### Computability of Arithmetic Operations on `Rzl` -/

/-- Addition on `Rzl` is `(rzlRep.prod rzlRep, rzlRep)`-computable. -/
theorem isComputableMap_rzlAdd :
    Computability.IsComputableMap (rzlRep.prod rzlRep) rzlRep
      (((fun xy : Rzl × Rzl ↦ xy.1 + xy.2) : Rzl × Rzl → Rzl) : _ →. _) := by
  let idx1 : List ℕ → ℕ → ℕ → ℕ := fun w n m ↦
    let k1 := w.getD 0 0; let k2 := w.getD 1 0; let k := max k1 k2
    2 * (Nat.pair (n - (k - k1)) (m + 2) + 1)
  let idx2 : List ℕ → ℕ → ℕ → ℕ := fun w n m ↦
    let k1 := w.getD 0 0; let k2 := w.getD 1 0; let k := max k1 k2
    2 * (Nat.pair (n - (k - k2)) (m + 2) + 1) + 1
  let req : List ℕ → ℕ → ℕ := fun w j ↦
    match j with
    | 0 => 2
    | t + 1 =>
      let n := t.unpair.1; let m := t.unpair.2
      max 2 (max (idx1 w n m + 1) (idx2 w n m + 1))
  let out : List ℕ → ℕ → ℕ := fun w j ↦
    match j with
    | 0 => max (w.getD 0 0) (w.getD 1 0)
    | t + 1 =>
      let n := t.unpair.1; let m := t.unpair.2
      let k1 := w.getD 0 0; let k2 := w.getD 1 0; let k := max k1 k2
      let d1 : ℚ := if n < k - k1 then 0 else Denumerable.ofNat ℚ (w.getD (idx1 w n m) 0)
      let d2 : ℚ := if n < k - k2 then 0 else Denumerable.ofNat ℚ (w.getD (idx2 w n m) 0)
      encodeRatRzl (d1 + d2)
  let F : (ℕ → ℕ) → ℕ → ℕ := fun p j ↦
    match j with
    | 0 => max (p 0) (p 1)
    | t + 1 =>
      let n := t.unpair.1; let m := t.unpair.2
      let k1 := p 0; let k2 := p 1; let k := max k1 k2
      let d1 : ℚ := if n < k - k1 then 0
        else Denumerable.ofNat ℚ (p (2 * (Nat.pair (n - (k - k1)) (m + 2) + 1)))
      let d2 : ℚ := if n < k - k2 then 0
        else Denumerable.ofNat ℚ (p (2 * (Nat.pair (n - (k - k2)) (m + 2) + 1) + 1))
      encodeRatRzl (d1 + d2)
  have hk1 : Computable fun q : List ℕ × ℕ ↦ q.1.getD 0 0 :=
    (Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst (Computable.const 0)
  have hk2 : Computable fun q : List ℕ × ℕ ↦ q.1.getD 1 0 :=
    (Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst (Computable.const 1)
  have hmax : Computable fun q : List ℕ × ℕ ↦ max (q.1.getD 0 0) (q.1.getD 1 0) :=
    Primrec.nat_max.to_comp.comp hk1 hk2
  have hreq_comp : Computable₂ req := by
    have hstep : Computable fun q : (List ℕ × ℕ) × (ℕ × ℕ) ↦
        max 2 (max (idx1 q.1.1 q.2.1.unpair.1 q.2.1.unpair.2 + 1)
          (idx2 q.1.1 q.2.1.unpair.1 q.2.1.unpair.2 + 1)) := by
      have hw : Computable fun q : (List ℕ × ℕ) × (ℕ × ℕ) ↦ q.1.1 :=
        Computable.fst.comp Computable.fst
      have hq1 : Computable fun q : (List ℕ × ℕ) × (ℕ × ℕ) ↦ q.1.1.getD 0 0 :=
        (Primrec.list_getD (0 : ℕ)).to_comp.comp hw (Computable.const 0)
      have hq2 : Computable fun q : (List ℕ × ℕ) × (ℕ × ℕ) ↦ q.1.1.getD 1 0 :=
        (Primrec.list_getD (0 : ℕ)).to_comp.comp hw (Computable.const 1)
      have hqk : Computable fun q : (List ℕ × ℕ) × (ℕ × ℕ) ↦
          max (q.1.1.getD 0 0) (q.1.1.getD 1 0) :=
        Primrec.nat_max.to_comp.comp hq1 hq2
      have hn : Computable fun q : (List ℕ × ℕ) × (ℕ × ℕ) ↦ q.2.1.unpair.1 :=
        Computable.fst.comp (Primrec.unpair.to_comp.comp (Computable.fst.comp Computable.snd))
      have hm : Computable fun q : (List ℕ × ℕ) × (ℕ × ℕ) ↦ q.2.1.unpair.2 :=
        Computable.snd.comp (Primrec.unpair.to_comp.comp (Computable.fst.comp Computable.snd))
      have hi1 : Computable fun q : (List ℕ × ℕ) × (ℕ × ℕ) ↦
          idx1 q.1.1 q.2.1.unpair.1 q.2.1.unpair.2 :=
        Primrec.nat_mul.to_comp.comp (Computable.const 2)
          (Computable.succ.comp (Primrec₂.natPair.to_comp.comp
            (Primrec.nat_sub.to_comp.comp hn (Primrec.nat_sub.to_comp.comp hqk hq1))
            (Primrec.nat_add.to_comp.comp hm (Computable.const 2))))
      have hi2 : Computable fun q : (List ℕ × ℕ) × (ℕ × ℕ) ↦
          idx2 q.1.1 q.2.1.unpair.1 q.2.1.unpair.2 :=
        Computable.succ.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2)
          (Computable.succ.comp (Primrec₂.natPair.to_comp.comp
            (Primrec.nat_sub.to_comp.comp hn (Primrec.nat_sub.to_comp.comp hqk hq2))
            (Primrec.nat_add.to_comp.comp hm (Computable.const 2)))))
      exact Primrec.nat_max.to_comp.comp (Computable.const 2)
        (Primrec.nat_max.to_comp.comp (Computable.succ.comp hi1) (Computable.succ.comp hi2))
    exact Computable₂.mk <|
      (Computable.nat_rec (α := List ℕ × ℕ) Computable.snd (Computable.const 2) hstep.to₂).of_eq
        fun ⟨w, j⟩ ↦ by cases j <;> rfl
  have hout_comp : Computable₂ out := by
    have hstep : Computable fun q : (List ℕ × ℕ) × (ℕ × ℕ) ↦ out q.1.1 (q.2.1 + 1) := by
      have hw : Computable fun q : (List ℕ × ℕ) × (ℕ × ℕ) ↦ q.1.1 :=
        Computable.fst.comp Computable.fst
      have hq1 : Computable fun q : (List ℕ × ℕ) × (ℕ × ℕ) ↦ q.1.1.getD 0 0 :=
        (Primrec.list_getD (0 : ℕ)).to_comp.comp hw (Computable.const 0)
      have hq2 : Computable fun q : (List ℕ × ℕ) × (ℕ × ℕ) ↦ q.1.1.getD 1 0 :=
        (Primrec.list_getD (0 : ℕ)).to_comp.comp hw (Computable.const 1)
      have hqk : Computable fun q : (List ℕ × ℕ) × (ℕ × ℕ) ↦
          max (q.1.1.getD 0 0) (q.1.1.getD 1 0) :=
        Primrec.nat_max.to_comp.comp hq1 hq2
      have hn : Computable fun q : (List ℕ × ℕ) × (ℕ × ℕ) ↦ q.2.1.unpair.1 :=
        Computable.fst.comp (Primrec.unpair.to_comp.comp (Computable.fst.comp Computable.snd))
      have hm : Computable fun q : (List ℕ × ℕ) × (ℕ × ℕ) ↦ q.2.1.unpair.2 :=
        Computable.snd.comp (Primrec.unpair.to_comp.comp (Computable.fst.comp Computable.snd))
      have hi1 : Computable fun q : (List ℕ × ℕ) × (ℕ × ℕ) ↦
          idx1 q.1.1 q.2.1.unpair.1 q.2.1.unpair.2 :=
        Primrec.nat_mul.to_comp.comp (Computable.const 2)
          (Computable.succ.comp (Primrec₂.natPair.to_comp.comp
            (Primrec.nat_sub.to_comp.comp hn (Primrec.nat_sub.to_comp.comp hqk hq1))
            (Primrec.nat_add.to_comp.comp hm (Computable.const 2))))
      have hi2 : Computable fun q : (List ℕ × ℕ) × (ℕ × ℕ) ↦
          idx2 q.1.1 q.2.1.unpair.1 q.2.1.unpair.2 :=
        Computable.succ.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2)
          (Computable.succ.comp (Primrec₂.natPair.to_comp.comp
            (Primrec.nat_sub.to_comp.comp hn (Primrec.nat_sub.to_comp.comp hqk hq2))
            (Primrec.nat_add.to_comp.comp hm (Computable.const 2)))))
      have hd1 : Computable fun q : (List ℕ × ℕ) × (ℕ × ℕ) ↦
          if q.2.1.unpair.1 < max (q.1.1.getD 0 0) (q.1.1.getD 1 0) - q.1.1.getD 0 0 then (0 : ℚ)
          else Denumerable.ofNat ℚ (q.1.1.getD (idx1 q.1.1 q.2.1.unpair.1 q.2.1.unpair.2) 0) :=
        (Computable.cond
          (Primrec.nat_lt.decide.to_comp.comp hn (Primrec.nat_sub.to_comp.comp hqk hq1))
          (Computable.const (0 : ℚ))
          ((Computable.ofNat ℚ).comp
            ((Primrec.list_getD (0 : ℕ)).to_comp.comp hw hi1))).of_eq
          fun _ ↦ by simp [Bool.cond_eq_ite]
      have hd2 : Computable fun q : (List ℕ × ℕ) × (ℕ × ℕ) ↦
          if q.2.1.unpair.1 < max (q.1.1.getD 0 0) (q.1.1.getD 1 0) - q.1.1.getD 1 0 then (0 : ℚ)
          else Denumerable.ofNat ℚ (q.1.1.getD (idx2 q.1.1 q.2.1.unpair.1 q.2.1.unpair.2) 0) :=
        (Computable.cond
          (Primrec.nat_lt.decide.to_comp.comp hn (Primrec.nat_sub.to_comp.comp hqk hq2))
          (Computable.const (0 : ℚ))
          ((Computable.ofNat ℚ).comp
            ((Primrec.list_getD (0 : ℕ)).to_comp.comp hw hi2))).of_eq
          fun _ ↦ by simp [Bool.cond_eq_ite]
      exact (Computable.encode.comp (computable_rat_add.comp hd1 hd2)).of_eq fun _ ↦ rfl
    exact Computable₂.mk <|
      (Computable.nat_rec (α := List ℕ × ℕ) Computable.snd hmax hstep.to₂).of_eq
        fun ⟨w, j⟩ ↦ by cases j <;> rfl
  have hF_comp : IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (F p)) := by
    refine IsType2Computable.of_req_out hreq_comp hout_comp ?_ ?_ ?_
    · intro u v j huv hle
      cases j with
      | zero => rfl
      | succ t =>
        have h2 : 2 ≤ u.length := le_trans (le_max_left _ _) hle
        have h0 := getD_prefix_eq huv (show 0 < u.length by omega)
        have h1 := getD_prefix_eq huv (show 1 < u.length by omega)
        simp only [req, idx1, idx2, h0, h1]
    · intro u v j huv hle
      cases j with
      | zero =>
        dsimp only [req] at hle
        have h0 := getD_prefix_eq huv (show 0 < u.length by omega)
        have h1 := getD_prefix_eq huv (show 1 < u.length by omega)
        simp only [out, h0, h1]
      | succ t =>
        have h2 : 2 ≤ u.length := le_trans (le_max_left _ _) hle
        have hi1 : idx1 u t.unpair.1 t.unpair.2 < u.length := by
          have := le_trans (le_max_right _ _) hle; omega
        have hi2 : idx2 u t.unpair.1 t.unpair.2 < u.length := by
          have := le_trans (le_max_right _ _) hle; omega
        have h0 := getD_prefix_eq huv (show 0 < u.length by omega)
        have h1 := getD_prefix_eq huv (show 1 < u.length by omega)
        have hidx1_eq : idx1 v t.unpair.1 t.unpair.2 = idx1 u t.unpair.1 t.unpair.2 := by
          simp only [idx1, h0, h1]
        have hidx2_eq : idx2 v t.unpair.1 t.unpair.2 = idx2 u t.unpair.1 t.unpair.2 := by
          simp only [idx2, h0, h1]
        simp only [out, h0, h1, hidx1_eq, hidx2_eq, getD_prefix_eq huv hi1, getD_prefix_eq huv hi2]
    · intro p j
      cases j with
      | zero =>
        refine ⟨2, le_rfl, ?_⟩
        simp only [out, F, getD_prefixWord p (show 0 < 2 by omega) 0,
          getD_prefixWord p (show 1 < 2 by omega) 0]
      | succ t =>
        set n := t.unpair.1; set m := t.unpair.2
        set k1 := p 0; set k2 := p 1; set k := max k1 k2
        set i1 := 2 * (Nat.pair (n - (k - k1)) (m + 2) + 1)
        set i2 := 2 * (Nat.pair (n - (k - k2)) (m + 2) + 1) + 1
        set N := max 2 (max (i1 + 1) (i2 + 1))
        have h0 : (prefixWord p N).getD 0 0 = k1 := getD_prefixWord p (by omega) 0
        have h1 : (prefixWord p N).getD 1 0 = k2 := getD_prefixWord p (by omega) 0
        have hi1_eq : idx1 (prefixWord p N) n m = i1 := by simp only [idx1, h0, h1, k, i1]
        have hi2_eq : idx2 (prefixWord p N) n m = i2 := by simp only [idx2, h0, h1, k, i2]
        refine ⟨N, ?_, ?_⟩
        · simp only [req, hi1_eq, hi2_eq, n, m, N, le_refl]
        · simp only [out, F, h0, h1, hi1_eq, hi2_eq,
            getD_prefixWord p (show i1 < N by omega) 0,
            getD_prefixWord p (show i2 < N by omega) 0, n, m, k, k1, k2, i1, i2]
  rw [isComputableMap_iff]
  refine ⟨fun p ↦ Part.some (F p), hF_comp, isRealizer_lift_iff.mpr fun p xy hxy ↦ ?_⟩
  refine ⟨F p, Part.mem_some (F p), mem_rzlRep_iff.mpr ?_⟩
  obtain ⟨hx, hy⟩ := Representation.mem_prod_iff.mp hxy
  rw [mem_rzlRep_iff] at hx hy
  set k1 := p 0; set k2 := p 1; set k := max k1 k2
  have heven0 : evenSubseq p 0 = k1 := by simp [evenSubseq_apply, k1]
  have hodd0 : oddSubseq p 0 = k2 := by simp [oddSubseq_apply, k2]
  have hF0 : F p 0 = k := rfl
  refine ⟨fun z hz ↦ ?_, fun n ↦ ?_⟩
  · rw [coeff_add, hx.1 z (by rw [heven0]; omega), hy.1 z (by rw [hodd0]; omega), add_zero]
  · rw [hF0, coeff_add]
    apply mem_cauchyRepReal_of_abs_sub_le
    intro m
    have hFm : unpairSeq (tailSeq (F p)) n m = F p (Nat.pair n m + 1) := by
      simp [unpairSeq_apply, tailSeq_apply]
    rw [hFm]
    set r1 : ℚ := if n < k - k1 then 0 else
      Denumerable.ofNat ℚ (p (2 * (Nat.pair (n - (k - k1)) (m + 2) + 1)))
    set r2 : ℚ := if n < k - k2 then 0 else
      Denumerable.ofNat ℚ (p (2 * (Nat.pair (n - (k - k2)) (m + 2) + 1) + 1))
    have hq_eq : Denumerable.ofNat ℚ (F p (Nat.pair n m + 1)) = r1 + r2 := by
      simp only [F, Nat.unpair_pair, ofNat_encodeRatRzl, k, k1, k2, r1, r2]
    rw [hq_eq, Rat.cast_add]
    have hx_err : |coeff xy.1 ((n : ℤ) - (k : ℤ)) - (r1 : ℝ)| ≤
        (2 : ℝ) ^ (-((m + 2 : ℕ) : ℤ)) := by
      dsimp only [r1]
      by_cases hlt : n < k - k1
      · simp only [hlt, ↓reduceIte, Rat.cast_zero, sub_zero]
        rw [hx.1 ((n : ℤ) - (k : ℤ)) (by rw [heven0]; omega), abs_zero]
        exact zpow_nonneg (by norm_num) _
      · simp only [hlt, ↓reduceIte]
        have hz : ((n : ℤ) - (k : ℤ)) = ((n - (k - k1) : ℕ) : ℤ) - (evenSubseq p 0 : ℤ) := by
          rw [heven0]; omega
        rw [hz]
        simpa [unpairSeq_apply, tailSeq_apply, evenSubseq_apply] using
          abs_sub_ofNat_le_of_mem_cauchyRepReal (hx.2 (n - (k - k1))) (m + 2)
    have hy_err : |coeff xy.2 ((n : ℤ) - (k : ℤ)) - (r2 : ℝ)| ≤
        (2 : ℝ) ^ (-((m + 2 : ℕ) : ℤ)) := by
      dsimp only [r2]
      by_cases hlt : n < k - k2
      · simp only [hlt, ↓reduceIte, Rat.cast_zero, sub_zero]
        rw [hy.1 ((n : ℤ) - (k : ℤ)) (by rw [hodd0]; omega), abs_zero]
        exact zpow_nonneg (by norm_num) _
      · simp only [hlt, ↓reduceIte]
        have hz : ((n : ℤ) - (k : ℤ)) = ((n - (k - k2) : ℕ) : ℤ) - (oddSubseq p 0 : ℤ) := by
          rw [hodd0]; omega
        rw [hz]
        simpa [unpairSeq_apply, tailSeq_apply, oddSubseq_apply] using
          abs_sub_ofNat_le_of_mem_cauchyRepReal (hy.2 (n - (k - k2))) (m + 2)
    have hpow : (2 : ℝ) ^ (-((m + 2 : ℕ) : ℤ)) + (2 : ℝ) ^ (-((m + 2 : ℕ) : ℤ)) =
        (2 : ℝ) ^ (-((m : ℤ) + 1)) := by
      rw [show -((m + 2 : ℕ) : ℤ) = -((m : ℤ) + 1) - 1 by push_cast; ring,
        zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      ring
    calc |(coeff xy.1 ((n : ℤ) - (k : ℤ)) + coeff xy.2 ((n : ℤ) - (k : ℤ))) -
            ((r1 : ℝ) + (r2 : ℝ))|
        = |(coeff xy.1 ((n : ℤ) - (k : ℤ)) - (r1 : ℝ)) +
            (coeff xy.2 ((n : ℤ) - (k : ℤ)) - (r2 : ℝ))| := by
          ring_nf
      _ ≤ |coeff xy.1 ((n : ℤ) - (k : ℤ)) - (r1 : ℝ)| +
            |coeff xy.2 ((n : ℤ) - (k : ℤ)) - (r2 : ℝ)| :=
          abs_add_le _ _
      _ ≤ (2 : ℝ) ^ (-((m + 2 : ℕ) : ℤ)) + (2 : ℝ) ^ (-((m + 2 : ℕ) : ℤ)) :=
          add_le_add hx_err hy_err
      _ = (2 : ℝ) ^ (-((m : ℤ) + 1)) := hpow

/-- Additive negation on `Rzl` is `(rzlRep, rzlRep)`-computable. -/
theorem isComputableMap_rzlNeg :
    Computability.IsComputableMap rzlRep rzlRep (((- ·) : Rzl → Rzl) : _ →. _) := by
  let req : List ℕ → ℕ → ℕ := fun _ j ↦ j + 1
  let out : List ℕ → ℕ → ℕ := fun w j ↦
    match j with
    | 0 => w.getD 0 0
    | t + 1 => encodeRatRzl (-Denumerable.ofNat ℚ (w.getD (t + 1) 0))
  let F : (ℕ → ℕ) → ℕ → ℕ := fun p j ↦
    match j with
    | 0 => p 0
    | t + 1 => encodeRatRzl (-Denumerable.ofNat ℚ (p (t + 1)))
  have hreq_comp : Computable₂ req := (Computable.succ.comp Computable.snd).to₂
  have hout_comp : Computable₂ out := by
    have hstep : Computable fun q : (List ℕ × ℕ) × (ℕ × ℕ) ↦
        encodeRatRzl (-Denumerable.ofNat ℚ (q.1.1.getD (q.2.1 + 1) 0)) :=
      Computable.encode.comp (computable_rat_neg.comp ((Computable.ofNat ℚ).comp
        ((Primrec.list_getD (0 : ℕ)).to_comp.comp (Computable.fst.comp Computable.fst)
          (Computable.succ.comp (Computable.fst.comp Computable.snd)))))
    exact Computable₂.mk <| (Computable.nat_rec (α := List ℕ × ℕ) Computable.snd
      ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst (Computable.const 0))
      hstep.to₂).of_eq fun ⟨w, j⟩ ↦ by cases j <;> rfl
  have hF_comp : IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (F p)) := by
    refine IsType2Computable.of_req_out hreq_comp hout_comp (fun _ _ _ _ _ ↦ rfl) ?_ ?_
    · intro u v j huv hle
      dsimp only [req] at hle
      cases j with
      | zero => simp only [out, getD_prefix_eq huv (show 0 < u.length by omega)]
      | succ t => simp only [out, getD_prefix_eq huv (show t + 1 < u.length by omega)]
    · intro p j
      refine ⟨j + 1, le_rfl, ?_⟩
      cases j with
      | zero => simp only [out, F, getD_prefixWord p (show 0 < 1 by omega) 0]
      | succ t => simp only [out, F, getD_prefixWord p (show t + 1 < t + 2 by omega) 0]
  rw [isComputableMap_iff]
  refine ⟨fun p ↦ Part.some (F p), hF_comp, isRealizer_lift_iff.mpr fun p x hx ↦ ?_⟩
  refine ⟨F p, Part.mem_some (F p), mem_rzlRep_iff.mpr ?_⟩
  rw [mem_rzlRep_iff] at hx
  refine ⟨fun z hz ↦ by simp [hx.1 z hz], fun n ↦ ?_⟩
  rw [coeff_neg, show F p 0 = p 0 from rfl, mem_cauchyRepReal_iff]
  obtain ⟨hrap, htend⟩ := mem_cauchyRepReal_iff.mp (hx.2 n)
  have hcoord : ∀ m, (Denumerable.ofNat ℚ (unpairSeq (tailSeq (F p)) n m) : ℝ) =
      -(Denumerable.ofNat ℚ (unpairSeq (tailSeq p) n m) : ℝ) := fun m ↦ by
    simp only [unpairSeq_apply, tailSeq_apply, F, ofNat_encodeRatRzl, Rat.cast_neg]
  refine ⟨isRapidCauchyRat_iff.mpr fun a b hab ↦ ?_, ?_⟩
  · rw [hcoord a, hcoord b,
      show -_ - -_ = -((Denumerable.ofNat ℚ (unpairSeq (tailSeq p) n a) : ℝ) -
        (Denumerable.ofNat ℚ (unpairSeq (tailSeq p) n b) : ℝ)) by ring, abs_neg]
    exact isRapidCauchyRat_iff.mp hrap hab
  · simp_rw [hcoord]
    exact htend.neg

/-- Subtraction on `Rzl` is `(rzlRep.prod rzlRep, rzlRep)`-computable. -/
theorem isComputableMap_rzlSub :
    Computability.IsComputableMap (rzlRep.prod rzlRep) rzlRep
      (((fun xy : Rzl × Rzl ↦ xy.1 - xy.2) : Rzl × Rzl → Rzl) : _ →. _) := by
  have h := isComputableMap_rzlAdd.comp_total
    (IsComputableMap.prodMk_total (isComputableMap_fst rzlRep rzlRep)
      (isComputableMap_rzlNeg.comp_total (isComputableMap_snd rzlRep rzlRep)))
  have heq : ((fun xy : Rzl × Rzl ↦ xy.1 + xy.2) ∘
        fun z : Rzl × Rzl ↦ (z.1, ((- ·) ∘ Prod.snd) z)) =
      fun xy : Rzl × Rzl ↦ xy.1 - xy.2 := by
    funext ⟨x, y⟩; simp [sub_eq_add_neg]
  rwa [heq] at h

private theorem coeff_mul_shifted {x y : Rzl} {k₁ k₂ : ℕ}
    (hx : ∀ z < -(k₁ : ℤ), coeff x z = 0) (hy : ∀ z < -(k₂ : ℤ), coeff y z = 0) (n : ℕ) :
    coeff (x * y) ((n : ℤ) - ((k₁ + k₂ : ℕ) : ℤ)) =
      ∑ i ∈ Finset.range (n + 1),
        coeff x ((i : ℤ) - (k₁ : ℤ)) * coeff y (((n - i : ℕ) : ℤ) - (k₂ : ℤ)) := by
  simp_rw [coeff_def] at hx hy ⊢
  change ((ofLex x) * (ofLex y)).coeff ((n : ℤ) - ((k₁ + k₂ : ℕ) : ℤ)) = _
  rw [HahnSeries.coeff_mul]
  let e : ℕ → ℤ × ℤ := fun i ↦ ((i : ℤ) - (k₁ : ℤ), ((n - i : ℕ) : ℤ) - (k₂ : ℤ))
  have hinj : Set.InjOn e (Finset.range (n + 1) : Set ℕ) := by
    intro a _ b _ h
    have := congrArg Prod.fst h
    dsimp only [e] at this; omega
  rw [← Finset.sum_image (f := fun ij : ℤ × ℤ ↦ (ofLex x).coeff ij.1 * (ofLex y).coeff ij.2) hinj]
  refine Finset.sum_subset_zero_on_sdiff (fun ij hij ↦ ?_) (fun ij hij ↦ ?_) (fun ij _ ↦ rfl)
  · simp only [Finset.mem_image, Finset.mem_range]
    have hmem := Finset.mem_antidiagonal.mp hij
    have ha : -(k₁ : ℤ) ≤ ij.1 := not_lt.mp fun hlt ↦ hmem.1 (hx ij.1 hlt)
    have hb : -(k₂ : ℤ) ≤ ij.2 := not_lt.mp fun hlt ↦ hmem.2.1 (hy ij.2 hlt)
    have hsum : ij.1 + ij.2 = (n : ℤ) - ((k₁ + k₂ : ℕ) : ℤ) := hmem.2.2
    refine ⟨(ij.1 + (k₁ : ℤ)).toNat, by omega, ?_⟩
    ext <;> dsimp only [e] <;> omega
  · simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_range] at hij
    rcases hij with ⟨⟨i, hi, rfl⟩, hnot⟩
    by_contra hne
    have h1 : (ofLex x).coeff ((i : ℤ) - (k₁ : ℤ)) ≠ 0 := left_ne_zero_of_mul hne
    have h2 : (ofLex y).coeff (((n - i : ℕ) : ℤ) - (k₂ : ℤ)) ≠ 0 := right_ne_zero_of_mul hne
    apply hnot
    exact Finset.mem_antidiagonal.mpr ⟨h1, h2, by dsimp only [e]; omega⟩

private def rzlMulTermBound (w : List ℕ) (n i : ℕ) : ℕ :=
  let q1 := Denumerable.ofNat ℚ (w.getD (2 * (Nat.pair i 0 + 1)) 0)
  let q2 := Denumerable.ofNat ℚ (w.getD (2 * (Nat.pair (n - i) 0 + 1) + 1) 0)
  q1.num.natAbs + q2.num.natAbs + 3

private def rzlMulPrec (w : List ℕ) (n m : ℕ) : ℕ :=
  m + 1 + natRangeSum (fun wn i ↦ rzlMulTermBound wn.1 wn.2 i) (w, n) (n + 1)

private def rzlMulRatSum (w : List ℕ) (n L : ℕ) : ℚ :=
  ratRangeSum (fun p i ↦
    Denumerable.ofNat ℚ (p.1.getD (2 * (Nat.pair i p.2.2 + 1)) 0) *
      Denumerable.ofNat ℚ (p.1.getD (2 * (Nat.pair (p.2.1 - i) p.2.2 + 1) + 1) 0))
    (w, n, L) (n + 1)

private theorem computable_rzlMulPrec :
    Computable fun q : List ℕ × (ℕ × ℕ) ↦ rzlMulPrec q.1 q.2.1 q.2.2 := by
  have hbound_comp : Computable₂ fun (wn : List ℕ × ℕ) (i : ℕ) ↦
      rzlMulTermBound wn.1 wn.2 i := by
    have hq1 : Computable fun q : (List ℕ × ℕ) × ℕ ↦
        (Denumerable.ofNat ℚ (q.1.1.getD (2 * (Nat.pair q.2 0 + 1)) 0)).num.natAbs :=
      primrec_int_natAbs.to_comp.comp (computable_rat_num.comp ((Computable.ofNat ℚ).comp
        ((Primrec.list_getD (0 : ℕ)).to_comp.comp (Computable.fst.comp Computable.fst)
          (Primrec.nat_mul.to_comp.comp (Computable.const 2)
            (Computable.succ.comp (Primrec₂.natPair.to_comp.comp Computable.snd
              (Computable.const 0)))))))
    have hq2 : Computable fun q : (List ℕ × ℕ) × ℕ ↦
        (Denumerable.ofNat ℚ
          (q.1.1.getD (2 * (Nat.pair (q.1.2 - q.2) 0 + 1) + 1) 0)).num.natAbs :=
      primrec_int_natAbs.to_comp.comp (computable_rat_num.comp ((Computable.ofNat ℚ).comp
        ((Primrec.list_getD (0 : ℕ)).to_comp.comp (Computable.fst.comp Computable.fst)
          (Computable.succ.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2)
            (Computable.succ.comp (Primrec₂.natPair.to_comp.comp
              (Primrec.nat_sub.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)
              (Computable.const 0))))))))
    exact (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp hq1 hq2)
      (Computable.const 3)).to₂
  exact Primrec.nat_add.to_comp.comp
    (Computable.succ.comp (Computable.snd.comp Computable.snd))
    ((computable_natRangeSum hbound_comp).comp
      (Computable.fst.pair (Computable.fst.comp Computable.snd))
      (Computable.succ.comp (Computable.fst.comp Computable.snd)))

private theorem computable_rzlMulRatSum :
    Computable fun q : List ℕ × (ℕ × ℕ) ↦ rzlMulRatSum q.1 q.2.1 q.2.2 := by
  have hterm : Computable₂ fun (p : List ℕ × (ℕ × ℕ)) (i : ℕ) ↦
      Denumerable.ofNat ℚ (p.1.getD (2 * (Nat.pair i p.2.2 + 1)) 0) *
        Denumerable.ofNat ℚ (p.1.getD (2 * (Nat.pair (p.2.1 - i) p.2.2 + 1) + 1) 0) := by
    have hf1 : Computable fun q : (List ℕ × (ℕ × ℕ)) × ℕ ↦
        Denumerable.ofNat ℚ (q.1.1.getD (2 * (Nat.pair q.2 q.1.2.2 + 1)) 0) :=
      (Computable.ofNat ℚ).comp ((Primrec.list_getD (0 : ℕ)).to_comp.comp
        (Computable.fst.comp Computable.fst)
        (Primrec.nat_mul.to_comp.comp (Computable.const 2)
          (Computable.succ.comp (Primrec₂.natPair.to_comp.comp Computable.snd
            (Computable.snd.comp (Computable.snd.comp Computable.fst))))))
    have hf2 : Computable fun q : (List ℕ × (ℕ × ℕ)) × ℕ ↦
        Denumerable.ofNat ℚ (q.1.1.getD (2 * (Nat.pair (q.1.2.1 - q.2) q.1.2.2 + 1) + 1) 0) :=
      (Computable.ofNat ℚ).comp ((Primrec.list_getD (0 : ℕ)).to_comp.comp
        (Computable.fst.comp Computable.fst)
        (Computable.succ.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2)
          (Computable.succ.comp (Primrec₂.natPair.to_comp.comp
            (Primrec.nat_sub.to_comp.comp
              (Computable.fst.comp (Computable.snd.comp Computable.fst)) Computable.snd)
            (Computable.snd.comp (Computable.snd.comp Computable.fst)))))))
    exact (computable_rat_mul.comp hf1 hf2).to₂
  exact (computable_ratRangeSum hterm).comp Computable.id
    (Computable.succ.comp (Computable.fst.comp Computable.snd))

private def rzlMulPrecP (p : ℕ → ℕ) (n m : ℕ) : ℕ :=
  m + 1 + ∑ i ∈ Finset.range (n + 1),
    ((Denumerable.ofNat ℚ (p (2 * (Nat.pair i 0 + 1)))).num.natAbs +
      (Denumerable.ofNat ℚ (p (2 * (Nat.pair (n - i) 0 + 1) + 1))).num.natAbs + 3)

private def rzlMulRealizer (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => p 0 + p 1
  | t + 1 =>
    let n := t.unpair.1; let m := t.unpair.2
    let L := rzlMulPrecP p n m
    encodeRatRzl (∑ i ∈ Finset.range (n + 1),
      Denumerable.ofNat ℚ (p (2 * (Nat.pair i L + 1))) *
        Denumerable.ofNat ℚ (p (2 * (Nat.pair (n - i) L + 1) + 1)))

private def rzlMulReq (w : List ℕ) : ℕ → ℕ
  | 0 => 2
  | t + 1 =>
    let n := t.unpair.1; let m := t.unpair.2
    2 * ((n + rzlMulPrec w n m + 1) ^ 2 + 1) + 2

private def rzlMulOut (w : List ℕ) : ℕ → ℕ
  | 0 => w.getD 0 0 + w.getD 1 0
  | t + 1 =>
    let n := t.unpair.1; let m := t.unpair.2
    encodeRatRzl (rzlMulRatSum w n (rzlMulPrec w n m))

private theorem computable_rzlMulReq : Computable₂ rzlMulReq := by
  have hzero : Computable fun q : List ℕ × ℕ ↦ decide (q.2 = 0) :=
    Primrec.eq.decide.to_comp.comp Computable.snd (Computable.const 0)
  have ht : Computable fun q : List ℕ × ℕ ↦ q.2 - 1 :=
    Primrec.nat_sub.to_comp.comp Computable.snd (Computable.const 1)
  have harg : Computable fun q : List ℕ × ℕ ↦ (q.1, (q.2 - 1).unpair) :=
    Computable.fst.pair (Primrec.unpair.to_comp.comp ht)
  have hprec_q : Computable fun q : List ℕ × ℕ ↦
      rzlMulPrec q.1 (q.2 - 1).unpair.1 (q.2 - 1).unpair.2 :=
    computable_rzlMulPrec.comp harg
  have hn_q : Computable fun q : List ℕ × ℕ ↦ (q.2 - 1).unpair.1 :=
    Computable.fst.comp (Primrec.unpair.to_comp.comp ht)
  have hbase : Computable fun q : List ℕ × ℕ ↦
      (q.2 - 1).unpair.1 + rzlMulPrec q.1 (q.2 - 1).unpair.1 (q.2 - 1).unpair.2 + 1 :=
    Computable.succ.comp (Primrec.nat_add.to_comp.comp hn_q hprec_q)
  have hsucc : Computable fun q : List ℕ × ℕ ↦
      2 * (((q.2 - 1).unpair.1 + rzlMulPrec q.1 (q.2 - 1).unpair.1 (q.2 - 1).unpair.2 + 1) ^ 2 +
        1) + 2 :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 2)
        (Computable.succ.comp (computable_natSq.comp hbase)))
      (Computable.const 2)
  exact Computable₂.mk <|
    (Computable.cond hzero (Computable.const 2) hsucc).of_eq fun ⟨w, j⟩ ↦ by
      cases j <;> simp [rzlMulReq]

private theorem computable_rzlMulOutSuccRat :
    Computable fun q : List ℕ × ℕ ↦
      rzlMulRatSum q.1 (q.2 - 1).unpair.1
        (rzlMulPrec q.1 (q.2 - 1).unpair.1 (q.2 - 1).unpair.2) := by
  have ht : Computable fun q : List ℕ × ℕ ↦ q.2 - 1 :=
    Primrec.nat_sub.to_comp.comp Computable.snd (Computable.const 1)
  have harg : Computable fun q : List ℕ × ℕ ↦ (q.1, (q.2 - 1).unpair) :=
    Computable.fst.pair (Primrec.unpair.to_comp.comp ht)
  have hprec_q : Computable fun q : List ℕ × ℕ ↦
      rzlMulPrec q.1 (q.2 - 1).unpair.1 (q.2 - 1).unpair.2 :=
    computable_rzlMulPrec.comp harg
  have hn_q : Computable fun q : List ℕ × ℕ ↦ (q.2 - 1).unpair.1 :=
    Computable.fst.comp (Primrec.unpair.to_comp.comp ht)
  refine @Computable.comp (List ℕ × ℕ) (List ℕ × (ℕ × ℕ)) ℚ _ _ _
    (fun q ↦ rzlMulRatSum q.1 q.2.1 q.2.2)
    (fun q ↦ (q.1, ((q.2 - 1).unpair.1, rzlMulPrec q.1 (q.2 - 1).unpair.1 (q.2 - 1).unpair.2)))
    computable_rzlMulRatSum ?_
  exact Computable.fst.pair (hn_q.pair hprec_q)

private theorem computable_rzlMulOutSucc :
    Computable fun q : List ℕ × ℕ ↦
      encodeRatRzl (rzlMulRatSum q.1 (q.2 - 1).unpair.1
        (rzlMulPrec q.1 (q.2 - 1).unpair.1 (q.2 - 1).unpair.2)) :=
  Computable.encode.comp computable_rzlMulOutSuccRat

private theorem computable_rzlMulOut : Computable₂ rzlMulOut := by
  have hzero : Computable fun q : List ℕ × ℕ ↦ decide (q.2 = 0) :=
    Primrec.eq.decide.to_comp.comp Computable.snd (Computable.const 0)
  have h0 : Computable fun q : List ℕ × ℕ ↦ q.1.getD 0 0 + q.1.getD 1 0 :=
    Primrec.nat_add.to_comp.comp
      ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst (Computable.const 0))
      ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst (Computable.const 1))
  exact Computable₂.mk <|
    (Computable.cond hzero h0 computable_rzlMulOutSucc).of_eq fun ⟨w, j⟩ ↦ by
      cases j with
      | zero => rfl
      | succ t => simp only [rzlMulOut, Nat.add_sub_cancel, Nat.succ_ne_zero, decide_false,
          Bool.cond_false]

private theorem rzlMulPrec_prefix_eq {u v : List ℕ} {n m : ℕ} (huv : u <+: v)
    (hle : 2 * ((n + rzlMulPrec u n m + 1) ^ 2 + 1) + 2 ≤ u.length) :
    rzlMulPrec v n m = rzlMulPrec u n m := by
  simp only [rzlMulPrec, natRangeSum_eq_finset]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsq1 : Nat.pair i 0 < (n + rzlMulPrec u n m + 1) ^ 2 :=
    (nat_pair_lt_sq i 0).trans_le (Nat.pow_le_pow_left (by omega) 2)
  have hsq2 : Nat.pair (n - i) 0 < (n + rzlMulPrec u n m + 1) ^ 2 :=
    (nat_pair_lt_sq (n - i) 0).trans_le (Nat.pow_le_pow_left (by omega) 2)
  simp only [rzlMulTermBound,
    getD_prefix_eq huv (show 2 * (Nat.pair i 0 + 1) < u.length by omega),
    getD_prefix_eq huv (show 2 * (Nat.pair (n - i) 0 + 1) + 1 < u.length by omega)]

private theorem isType2Computable_rzlMulRealizer :
    IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (rzlMulRealizer p)) := by
  refine IsType2Computable.of_req_out computable_rzlMulReq computable_rzlMulOut ?_ ?_ ?_
  · intro u v j huv hle
    cases j with
    | zero => rfl
    | succ t => simp only [rzlMulReq, rzlMulPrec_prefix_eq huv hle]
  · intro u v j huv hle
    cases j with
    | zero =>
      dsimp only [rzlMulReq] at hle
      simp only [rzlMulOut, getD_prefix_eq huv (show 0 < u.length by omega),
        getD_prefix_eq huv (show 1 < u.length by omega)]
    | succ t =>
      dsimp only [rzlMulReq] at hle
      set n := t.unpair.1; set m := t.unpair.2
      have hp_eq : rzlMulPrec v n m = rzlMulPrec u n m := rzlMulPrec_prefix_eq huv hle
      change encodeRatRzl (rzlMulRatSum v n (rzlMulPrec v n m)) =
        encodeRatRzl (rzlMulRatSum u n (rzlMulPrec u n m))
      rw [hp_eq]
      simp only [rzlMulRatSum, ratRangeSum_eq_finset]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      set L := rzlMulPrec u n m
      have hsq1 : Nat.pair i L < (n + L + 1) ^ 2 :=
        (nat_pair_lt_sq i L).trans_le (Nat.pow_le_pow_left (by omega) 2)
      have hsq2 : Nat.pair (n - i) L < (n + L + 1) ^ 2 :=
        (nat_pair_lt_sq (n - i) L).trans_le (Nat.pow_le_pow_left (by omega) 2)
      rw [getD_prefix_eq huv (show 2 * (Nat.pair i L + 1) < u.length by omega),
        getD_prefix_eq huv (show 2 * (Nat.pair (n - i) L + 1) + 1 < u.length by omega)]
  · intro p j
    cases j with
    | zero =>
      refine ⟨2, le_rfl, ?_⟩
      simp only [rzlMulOut, rzlMulRealizer, getD_prefixWord p (show 0 < 2 by omega) 0,
        getD_prefixWord p (show 1 < 2 by omega) 0]
    | succ t =>
      set n := t.unpair.1; set m := t.unpair.2
      set L := rzlMulPrecP p n m
      set N := 2 * ((n + L + 1) ^ 2 + 1) + 2
      have hL_eq : rzlMulPrec (prefixWord p N) n m = L := by
        simp only [rzlMulPrec, natRangeSum_eq_finset, L, rzlMulPrecP]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hsq1 : Nat.pair i 0 < (n + L + 1) ^ 2 :=
          (nat_pair_lt_sq i 0).trans_le (Nat.pow_le_pow_left (by omega) 2)
        have hsq2 : Nat.pair (n - i) 0 < (n + L + 1) ^ 2 :=
          (nat_pair_lt_sq (n - i) 0).trans_le (Nat.pow_le_pow_left (by omega) 2)
        simp only [rzlMulTermBound,
          getD_prefixWord p (show 2 * (Nat.pair i 0 + 1) < N by omega) 0,
          getD_prefixWord p (show 2 * (Nat.pair (n - i) 0 + 1) + 1 < N by omega) 0]
      refine ⟨N, by simp only [rzlMulReq, hL_eq, n, m, N, le_refl], ?_⟩
      simp only [rzlMulOut, hL_eq, rzlMulRatSum, ratRangeSum_eq_finset, rzlMulRealizer, n, m, L]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsq1 : Nat.pair i L < (n + L + 1) ^ 2 :=
        (nat_pair_lt_sq i L).trans_le (Nat.pow_le_pow_left (by omega) 2)
      have hsq2 : Nat.pair (n - i) L < (n + L + 1) ^ 2 :=
        (nat_pair_lt_sq (n - i) L).trans_le (Nat.pow_le_pow_left (by omega) 2)
      rw [getD_prefixWord p (show 2 * (Nat.pair i L + 1) < N by omega) 0,
        getD_prefixWord p (show 2 * (Nat.pair (n - i) L + 1) + 1 < N by omega) 0]

/-- Multiplication on `Rzl` is `(rzlRep.prod rzlRep, rzlRep)`-computable. -/
theorem isComputableMap_rzlMul :
    Computability.IsComputableMap (rzlRep.prod rzlRep) rzlRep
      (((fun xy : Rzl × Rzl ↦ xy.1 * xy.2) : Rzl × Rzl → Rzl) : _ →. _) := by
  rw [isComputableMap_iff]
  refine ⟨fun p ↦ Part.some (rzlMulRealizer p), isType2Computable_rzlMulRealizer,
    isRealizer_lift_iff.mpr fun p xy hxy ↦ ?_⟩
  refine ⟨rzlMulRealizer p, Part.mem_some (rzlMulRealizer p), mem_rzlRep_iff.mpr ?_⟩
  obtain ⟨hx, hy⟩ := Representation.mem_prod_iff.mp hxy
  rw [mem_rzlRep_iff] at hx hy
  set k1 := p 0; set k2 := p 1
  have hx_below : ∀ z < -(k1 : ℤ), coeff xy.1 z = 0 := by
    simpa [evenSubseq_apply, k1] using hx.1
  have hy_below : ∀ z < -(k2 : ℤ), coeff xy.2 z = 0 := by
    simpa [oddSubseq_apply, k2] using hy.1
  have hF0 : rzlMulRealizer p 0 = k1 + k2 := rfl
  refine ⟨fun z hz ↦ ?_, fun n ↦ ?_⟩
  · rw [hF0, Nat.cast_add, neg_add] at hz
    exact coeff_mul_eq_zero_of_below hx_below hy_below hz
  · rw [hF0, coeff_mul_shifted hx_below hy_below n]
    apply mem_cauchyRepReal_of_abs_sub_le
    intro m
    set L := rzlMulPrecP p n m
    have hFm : unpairSeq (tailSeq (rzlMulRealizer p)) n m =
        rzlMulRealizer p (Nat.pair n m + 1) := by
      simp [unpairSeq_apply, tailSeq_apply]
    rw [hFm]
    simp only [rzlMulRealizer, Nat.unpair_pair, ofNat_encodeRatRzl, Rat.cast_sum, Rat.cast_mul]
    rw [← Finset.sum_sub_distrib]
    set S : ℕ := ∑ i ∈ Finset.range (n + 1),
      ((Denumerable.ofNat ℚ (p (2 * (Nat.pair i 0 + 1)))).num.natAbs +
        (Denumerable.ofNat ℚ (p (2 * (Nat.pair (n - i) 0 + 1) + 1))).num.natAbs + 3)
    have hL : L = m + 1 + S := rfl
    have hrat_le : ∀ q : ℚ, |(q : ℝ)| ≤ (q.num.natAbs : ℝ) := fun q ↦ by
      rw [Rat.cast_def, abs_div, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast,
        abs_of_pos (Nat.cast_pos.mpr q.den_pos)]
      exact div_le_self (by positivity) (by exact_mod_cast q.den_pos)
    have hterm_err : ∀ i ∈ Finset.range (n + 1),
        |coeff xy.1 ((i : ℤ) - (k1 : ℤ)) * coeff xy.2 (((n - i : ℕ) : ℤ) - (k2 : ℤ)) -
          (Denumerable.ofNat ℚ (p (2 * (Nat.pair i L + 1))) : ℝ) *
            (Denumerable.ofNat ℚ (p (2 * (Nat.pair (n - i) L + 1) + 1)) : ℝ)| ≤
        (((Denumerable.ofNat ℚ (p (2 * (Nat.pair i 0 + 1)))).num.natAbs +
          (Denumerable.ofNat ℚ (p (2 * (Nat.pair (n - i) 0 + 1) + 1))).num.natAbs + 3 : ℕ) : ℝ) *
          (2 : ℝ) ^ (-(L : ℤ)) := by
      intro i _
      set a := coeff xy.1 ((i : ℤ) - (k1 : ℤ))
      set b := coeff xy.2 (((n - i : ℕ) : ℤ) - (k2 : ℤ))
      set q1L : ℚ := Denumerable.ofNat ℚ (p (2 * (Nat.pair i L + 1)))
      set q2L : ℚ := Denumerable.ofNat ℚ (p (2 * (Nat.pair (n - i) L + 1) + 1))
      set q10 : ℚ := Denumerable.ofNat ℚ (p (2 * (Nat.pair i 0 + 1)))
      set q20 : ℚ := Denumerable.ofNat ℚ (p (2 * (Nat.pair (n - i) 0 + 1) + 1))
      have haL : |a - (q1L : ℝ)| ≤ (2 : ℝ) ^ (-(L : ℤ)) := by
        simpa [a, k1, q1L, unpairSeq_apply, tailSeq_apply, evenSubseq_apply] using
          abs_sub_ofNat_le_of_mem_cauchyRepReal (hx.2 i) L
      have hbL : |b - (q2L : ℝ)| ≤ (2 : ℝ) ^ (-(L : ℤ)) := by
        simpa [b, k2, q2L, unpairSeq_apply, tailSeq_apply, oddSubseq_apply] using
          abs_sub_ofNat_le_of_mem_cauchyRepReal (hy.2 (n - i)) L
      have ha0 : |a - (q10 : ℝ)| ≤ 1 := by
        simpa [a, k1, q10, unpairSeq_apply, tailSeq_apply, evenSubseq_apply] using
          abs_sub_ofNat_le_of_mem_cauchyRepReal (hx.2 i) 0
      have hb0 : |b - (q20 : ℝ)| ≤ 1 := by
        simpa [b, k2, q20, unpairSeq_apply, tailSeq_apply, oddSubseq_apply] using
          abs_sub_ofNat_le_of_mem_cauchyRepReal (hy.2 (n - i)) 0
      have h2L_le1 : (2 : ℝ) ^ (-(L : ℤ)) ≤ 1 := by
        rw [zpow_neg, zpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      have ha_bd : |a| ≤ (q10.num.natAbs : ℝ) + 1 := by
        have := abs_sub_abs_le_abs_sub a (q10 : ℝ)
        linarith [hrat_le q10]
      have hq2L_bd : |(q2L : ℝ)| ≤ (q20.num.natAbs : ℝ) + 2 := by
        have h1 := abs_sub_abs_le_abs_sub (q2L : ℝ) b
        have h2 := abs_sub_abs_le_abs_sub b (q20 : ℝ)
        rw [abs_sub_comm] at h1
        linarith [hrat_le q20]
      calc |a * b - (q1L : ℝ) * (q2L : ℝ)|
          = |a * (b - (q2L : ℝ)) + (a - (q1L : ℝ)) * (q2L : ℝ)| := by ring_nf
        _ ≤ |a * (b - (q2L : ℝ))| + |(a - (q1L : ℝ)) * (q2L : ℝ)| := abs_add_le _ _
        _ = |a| * |b - (q2L : ℝ)| + |a - (q1L : ℝ)| * |(q2L : ℝ)| := by rw [abs_mul, abs_mul]
        _ ≤ |a| * (2 : ℝ) ^ (-(L : ℤ)) + (2 : ℝ) ^ (-(L : ℤ)) * |(q2L : ℝ)| :=
            add_le_add (mul_le_mul_of_nonneg_left hbL (abs_nonneg _))
              (mul_le_mul_of_nonneg_right haL (abs_nonneg _))
        _ = (|a| + |(q2L : ℝ)|) * (2 : ℝ) ^ (-(L : ℤ)) := by ring
        _ ≤ ((q10.num.natAbs + q20.num.natAbs + 3 : ℕ) : ℝ) * (2 : ℝ) ^ (-(L : ℤ)) := by
            apply mul_le_mul_of_nonneg_right _ (zpow_nonneg (by norm_num) _)
            push_cast; linarith
    calc |∑ i ∈ Finset.range (n + 1),
            (coeff xy.1 ((i : ℤ) - (k1 : ℤ)) * coeff xy.2 (((n - i : ℕ) : ℤ) - (k2 : ℤ)) -
              (Denumerable.ofNat ℚ (p (2 * (Nat.pair i L + 1))) : ℝ) *
                (Denumerable.ofNat ℚ (p (2 * (Nat.pair (n - i) L + 1) + 1)) : ℝ))|
        ≤ ∑ i ∈ Finset.range (n + 1),
            |coeff xy.1 ((i : ℤ) - (k1 : ℤ)) * coeff xy.2 (((n - i : ℕ) : ℤ) - (k2 : ℤ)) -
              (Denumerable.ofNat ℚ (p (2 * (Nat.pair i L + 1))) : ℝ) *
                (Denumerable.ofNat ℚ (p (2 * (Nat.pair (n - i) L + 1) + 1)) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (n + 1),
            (((Denumerable.ofNat ℚ (p (2 * (Nat.pair i 0 + 1)))).num.natAbs +
              (Denumerable.ofNat ℚ (p (2 * (Nat.pair (n - i) 0 + 1) + 1))).num.natAbs + 3 : ℕ) :
              ℝ) * (2 : ℝ) ^ (-(L : ℤ)) := Finset.sum_le_sum hterm_err
      _ = (S : ℝ) * (2 : ℝ) ^ (-(L : ℤ)) := by rw [← Finset.sum_mul]; simp [S]
      _ ≤ (2 : ℝ) ^ S * (2 : ℝ) ^ (-(L : ℤ)) :=
          mul_le_mul_of_nonneg_right (nat_le_two_pow_rzl S) (zpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ (-((m : ℤ) + 1)) := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), hL]
          congr 1; push_cast; ring

private theorem isComputablePoint_rzlProd {x y : Rzl}
    (hx : IsComputableRzl x) (hy : IsComputableRzl y) :
    (rzlRep.prod rzlRep).IsComputablePoint (x, y) := by
  rw [isComputableRzl_def, Representation.isComputablePoint_iff] at hx hy
  obtain ⟨p₁, hp₁, hxp₁⟩ := hx
  obtain ⟨p₂, hp₂, hyp₂⟩ := hy
  exact Representation.isComputablePoint_iff.mpr
    ⟨pairStream p₁ p₂, computable_pairStream hp₁ hp₂,
      Representation.mem_prod_iff.mpr ⟨by simpa [evenSubseq_pairStream] using hxp₁,
        by simpa [oddSubseq_pairStream] using hyp₂⟩⟩

private theorem isComputableRzl_mul {x y : Rzl}
    (hx : IsComputableRzl x) (hy : IsComputableRzl y) : IsComputableRzl (x * y) := by
  rw [isComputableRzl_def]
  change rzlRep.IsComputablePoint ((fun xy : Rzl × Rzl ↦ xy.1 * xy.2) (x, y))
  exact isComputableMap_rzlMul.isComputablePoint_apply (isComputablePoint_rzlProd hx hy)

private theorem isComputableRzl_add {x y : Rzl}
    (hx : IsComputableRzl x) (hy : IsComputableRzl y) : IsComputableRzl (x + y) := by
  rw [isComputableRzl_def]
  exact isComputableMap_rzlAdd.isComputablePoint_apply (isComputablePoint_rzlProd hx hy)

private theorem isComputableRzl_neg {x : Rzl} (hx : IsComputableRzl x) :
    IsComputableRzl (-x) := by
  rw [isComputableRzl_def] at hx ⊢
  exact isComputableMap_rzlNeg.isComputablePoint_apply hx

/-- The subring $\mathbb{R}_c^{Z_<}$ of computable elements of `Rzl`. -/
noncomputable def computableRzlSubring : Subring Rzl where
  carrier := {x : Rzl | IsComputableRzl x}
  mul_mem' hx hy := isComputableRzl_mul hx hy
  one_mem' := isComputableRzl_one
  add_mem' hx hy := isComputableRzl_add hx hy
  zero_mem' := isComputableRzl_zero
  neg_mem' hx := isComputableRzl_neg hx

theorem computableRzlSubring_def :
    (computableRzlSubring : Set Rzl) = {x : Rzl | IsComputableRzl x} := by
  rfl

@[simp]
theorem mem_computableRzlSubring_iff {x : Rzl} :
    x ∈ computableRzlSubring ↔ IsComputableRzl x :=
  Iff.rfl

/-- Arithmetic examples involving `eps`, `omega`, and `1`, together with their computability. -/
theorem example_arith_eps_omega_one :
    (IsComputableRzl (eps + omega + 1) ∧
      coeff (eps + omega + 1) (-1) = 1 ∧
      coeff (eps + omega + 1) 0 = 1 ∧
      coeff (eps + omega + 1) 1 = 1) ∧
    (IsComputableRzl (eps - omega + 1) ∧
      coeff (eps - omega + 1) (-1) = -1 ∧
      coeff (eps - omega + 1) 0 = 1 ∧
      coeff (eps - omega + 1) 1 = 1) ∧
    (eps * omega + 1 = ofReal 2 ∧ IsComputableRzl (eps * omega + 1)) ∧
    (eps * (-eps) + 1 = 1 - eps ^ 2 ∧ IsComputableRzl (eps * (-eps) + 1)) := by
  have he : eps ∈ computableRzlSubring := isComputableRzl_eps
  have ho : omega ∈ computableRzlSubring := isComputableRzl_omega
  have h1 : (1 : Rzl) ∈ computableRzlSubring := isComputableRzl_one
  refine ⟨⟨add_mem (add_mem he ho) h1, by simp, by simp, by simp⟩,
    ⟨add_mem (sub_mem he ho) h1, by simp, by simp, by simp⟩, ⟨?_, add_mem (mul_mem he ho) h1⟩,
    ⟨by ring, add_mem (mul_mem he (neg_mem he)) h1⟩⟩
  rw [eps_mul_omega]
  ext z
  by_cases hz : z = 0 <;> simp [hz]; norm_num

end Papers.arxiv_2009_11424
