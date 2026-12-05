module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oksana Bezushchak, "Spectra of locally
   matrix algebras", arXiv:2011.08264, https://arxiv.org/abs/2011.08264. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.SimpleRing.NonunitalLocallyMatrix
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.Sub.WithTop
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.PNat.Prime

/-!
# Definitions and Basic API for Spectra of Locally Matrix Algebras

This module formalizes the core definitions from Sections 1–5 of Oksana Bezushchak,
*Spectra of locally matrix algebras* (`arXiv:2011.08264`):

* Finite-divisor sets `omegaSet s` (`Ω(s)`), exact division `divNat s b`, rational scaling
  `ratMul a b s`, finite divisibility `FinDivides`, and rational connectedness
  `RationallyConnected` on `TauCeti.Supernatural`.
* Saturated subsets `IsSaturated S` of `TauCeti.Supernatural`, and the canonical families
  `natIntervalSet n`, `natSet`, `satInftySet s`, `satClosedSet r s`, and `satOpenSet r s`.
* Multiplicity bounds `multBound S s b` (`r_s(b)`) and the finite- vs. infinite-type dichotomy
  (`IsInfiniteType`, `IsFiniteType`).
* The spectrum `spec F A` of a (possibly non-unital) locally matrix algebra `A`, idempotent order
  `idemLe`/`idemLt`, and approximative corners `IsApproximativeCorner`.

## Main declarations

* `Papers.arxiv_2011_08264.omegaSet`, `Papers.arxiv_2011_08264.divNat`,
  `Papers.arxiv_2011_08264.ratMul`
* `Papers.arxiv_2011_08264.FinDivides`, `Papers.arxiv_2011_08264.RationallyConnected`,
  `Papers.arxiv_2011_08264.IsSaturated`
* `Papers.arxiv_2011_08264.spec`, `Papers.arxiv_2011_08264.natIntervalSet`,
  `Papers.arxiv_2011_08264.natSet`, `Papers.arxiv_2011_08264.satInftySet`,
  `Papers.arxiv_2011_08264.satClosedSet`, `Papers.arxiv_2011_08264.satOpenSet`
* `Papers.arxiv_2011_08264.multBound`, `Papers.arxiv_2011_08264.multBoundNat`,
  `Papers.arxiv_2011_08264.IsInfiniteType`, `Papers.arxiv_2011_08264.IsFiniteType`
* `Papers.arxiv_2011_08264.idemLe`, `Papers.arxiv_2011_08264.idemLt`,
  `Papers.arxiv_2011_08264.IsApproximativeCorner`

## Source correspondence

* `main.tex` (`arXiv:2011.08264`, Sections 2–5).

## Formalization Notes

None in definitions; `IsSaturated` makes explicit the paper's tacit nonemptiness assumption
(`S.Nonempty`).
-/

public section

namespace Papers.arxiv_2011_08264

open TauCeti (Supernatural)
open TauCeti.Supernatural

section SupernaturalArithmetic

/-- The set `Ω(s)` of all positive integers dividing a Steinitz number `s`. -/
@[expose] def omegaSet (s : Supernatural) : Set ℕ+ :=
  { n : ℕ+ | ofNat n ≤ s }

/-- Definitional unfolding of `omegaSet`. -/
theorem omegaSet_def (s : Supernatural) :
    omegaSet s = { n : ℕ+ | ofNat n ≤ s } := rfl

/-- Membership characterization for `omegaSet`. -/
@[simp] theorem mem_omegaSet_iff {s : Supernatural} {n : ℕ+} :
    n ∈ omegaSet s ↔ ofNat n ≤ s := Iff.rfl

/-- `1` always belongs to `omegaSet s`. -/
theorem one_mem_omegaSet (s : Supernatural) : (1 : ℕ+) ∈ omegaSet s := by
  rw [mem_omegaSet_iff, ofNat_one, one_eq_bot]; exact bot_le

/-- Divisors of elements of `omegaSet s` belong to `omegaSet s`. -/
theorem mem_omegaSet_of_dvd {s : Supernatural} {m n : ℕ+}
    (hmn : m ∣ n) (hn : n ∈ omegaSet s) : m ∈ omegaSet s :=
  (ofNat_le_ofNat_iff.mpr hmn).trans (mem_omegaSet_iff.mp hn)

/-- `omegaSet s` is closed under least common multiples. -/
theorem lcm_mem_omegaSet {s : Supernatural} {m n : ℕ+}
    (hm : m ∈ omegaSet s) (hn : n ∈ omegaSet s) : PNat.lcm m n ∈ omegaSet s := by
  rw [mem_omegaSet_iff, ofNat_lcm]
  exact sup_le hm hn

/-- Every natural number `ofNat n` has `n ∈ omegaSet (ofNat n)`. -/
theorem self_mem_omegaSet_ofNat (n : ℕ+) : n ∈ omegaSet (ofNat n) :=
  mem_omegaSet_iff.mpr le_rfl

/-- Exact division `s / b` of a Steinitz number `s` by a positive integer `b`, subtracting
prime exponents at every prime (leaving `⊤` unchanged). -/
@[expose] def divNat (s : Supernatural) (b : ℕ+) : Supernatural :=
  ofFun fun p ↦ s p - ofNat b p

/-- Definitional unfolding of `divNat`. -/
theorem divNat_def (s : Supernatural) (b : ℕ+) :
    divNat s b = ofFun fun p ↦ s p - ofNat b p := rfl

/-- Prime-exponent evaluation of `divNat s b`. -/
@[simp] theorem divNat_apply (s : Supernatural) (b : ℕ+) (p : Nat.Primes) :
    divNat s b p = s p - ofNat b p := ofFun_apply _ p

/-- Dividing by `1` leaves `s` unchanged. -/
@[simp] theorem divNat_one (s : Supernatural) : divNat s 1 = s := by
  ext p; rw [divNat_apply, ofNat_one, one_apply, tsub_zero]

/-- When `b ∈ omegaSet s`, multiplying `divNat s b` by `ofNat b` recovers `s`. -/
theorem ofNat_mul_divNat {s : Supernatural} {b : ℕ+} (hb : b ∈ omegaSet s) :
    ofNat b * divNat s b = s := by
  ext p
  rw [Supernatural.mul_apply, divNat_apply, add_comm]
  exact tsub_add_cancel_of_le (le_iff.mp hb p)

/-- Cancellation of `ofNat b` in `Supernatural`: since every prime exponent of `ofNat b` is
finite, `ofNat b * s₁ = ofNat b * s₂` implies `s₁ = s₂`. -/
theorem ofNat_mul_left_cancel (b : ℕ+) {s₁ s₂ : Supernatural}
    (h : ofNat b * s₁ = ofNat b * s₂) : s₁ = s₂ := by
  ext p
  have hp := congrArg (fun u : Supernatural ↦ u p) h
  rw [Supernatural.mul_apply, Supernatural.mul_apply] at hp
  have hne : ofNat b p ≠ ⊤ := by rw [ofNat_apply]; exact ENat.natCast_ne_top _
  exact le_antisymm ((ENat.add_le_add_iff_left hne).mp hp.le)
    ((ENat.add_le_add_iff_left hne).mp hp.ge)

/-- Cancellation of `s` when all prime exponents of `s` are finite. -/
theorem ofNat_mul_right_cancel {s : Supernatural} (hs : ∀ p, s p ≠ ⊤) {a b : ℕ+}
    (h : ofNat a * s = ofNat b * s) : a = b := by
  apply ofNat_injective
  ext p
  have hp := congrArg (fun u : Supernatural ↦ u p) h
  rw [Supernatural.mul_apply, Supernatural.mul_apply] at hp
  exact le_antisymm ((ENat.add_le_add_iff_right (hs p)).mp hp.le)
    ((ENat.add_le_add_iff_right (hs p)).mp hp.ge)

/-- Characterization of `divNat s b` when `b ∈ omegaSet s`. -/
theorem eq_divNat_iff {s t : Supernatural} {b : ℕ+} (hb : b ∈ omegaSet s) :
    t = divNat s b ↔ ofNat b * t = s := by
  refine ⟨fun h ↦ h ▸ ofNat_mul_divNat hb, fun h ↦ ?_⟩
  exact ofNat_mul_left_cancel b (h.trans (ofNat_mul_divNat hb).symm)

/-- Dividing `ofNat m` by a divisor `b ∣ m` yields `ofNat (m / b)`. -/
theorem divNat_ofNat_eq {m b : ℕ+} (hbm : b ∣ m) :
    divNat (ofNat m) b = ofNat (⟨(m : ℕ) / (b : ℕ), Nat.div_pos (Nat.le_of_dvd m.pos
      (PNat.dvd_iff.mp hbm)) b.pos⟩ : ℕ+) := by
  let q : ℕ+ := ⟨(m : ℕ) / (b : ℕ), Nat.div_pos (Nat.le_of_dvd m.pos
    (PNat.dvd_iff.mp hbm)) b.pos⟩
  change divNat (ofNat m) b = ofNat q
  symm
  rw [eq_divNat_iff (mem_omegaSet_of_dvd hbm (self_mem_omegaSet_ofNat m)), ← ofNat_mul]
  congr 1
  exact PNat.eq (Nat.mul_div_cancel' (PNat.dvd_iff.mp hbm))

/-- Divisibility by `c` in `divNat s b` matches divisibility by `b * c` in `s`. -/
theorem mem_omegaSet_divNat_iff {s : Supernatural} {b c : ℕ+} (hb : b ∈ omegaSet s) :
    c ∈ omegaSet (divNat s b) ↔ b * c ∈ omegaSet s := by
  simp only [mem_omegaSet_iff, ofNat_mul, le_iff, Supernatural.mul_apply, divNat_apply]
  refine ⟨fun hc p ↦ ?_, fun hbc p ↦ ?_⟩
  · have hle := add_le_add_left (hc p) (ofNat b p)
    rw [tsub_add_cancel_of_le (le_iff.mp hb p)] at hle
    rwa [add_comm]
  · have hne : ofNat b p ≠ ⊤ := by rw [ofNat_apply]; exact ENat.natCast_ne_top _
    have h1 : ofNat b p + ofNat c p ≤ ofNat b p + (s p - ofNat b p) := by
      rw [add_comm (ofNat b p) (s p - ofNat b p), tsub_add_cancel_of_le (le_iff.mp hb p)]
      exact hbc p
    exact (ENat.add_le_add_iff_left hne).mp h1

/-- Iterated division `divNat (divNat s b) c = divNat s (b * c)`. -/
theorem divNat_divNat (s : Supernatural) (b c : ℕ+) :
    divNat (divNat s b) c = divNat s (b * c) := by
  ext p
  simp only [divNat_apply, ofNat_mul, Supernatural.mul_apply]
  exact tsub_tsub (s p) (ofNat b p) (ofNat c p)

/-- Rational scaling `(a / b) * s` of a Steinitz number `s`. -/
@[expose] def ratMul (a b : ℕ+) (s : Supernatural) : Supernatural :=
  ofNat a * divNat s b

/-- Definitional unfolding of `ratMul`. -/
theorem ratMul_def (a b : ℕ+) (s : Supernatural) :
    ratMul a b s = ofNat a * divNat s b := rfl

/-- Scaling by `(a, 1)` is multiplication by `ofNat a`. -/
@[simp] theorem ratMul_one_right (a : ℕ+) (s : Supernatural) :
    ratMul a 1 s = ofNat a * s := by
  rw [ratMul_def, divNat_one]

/-- Scaling by `(1, b)` is `divNat s b`. -/
@[simp] theorem ratMul_one_left (b : ℕ+) (s : Supernatural) :
    ratMul 1 b s = divNat s b := by
  rw [ratMul_def, ofNat_one, one_mul]

/-- Scaling by `(1, 1)` is the identity. -/
theorem ratMul_one_one (s : Supernatural) :
    ratMul 1 1 s = s := by
  rw [ratMul_one_right, ofNat_one, one_mul]

/-- When `b ∈ omegaSet s`, `ofNat b * ratMul a b s = ofNat a * s`. -/
theorem ofNat_mul_ratMul {s : Supernatural} {a b : ℕ+} (hb : b ∈ omegaSet s) :
    ofNat b * ratMul a b s = ofNat a * s := by
  rw [ratMul_def, mul_left_comm, ofNat_mul_divNat hb]

/-- Characterization of `t = ratMul a b s` when `b ∈ omegaSet s`. -/
theorem eq_ratMul_iff {s t : Supernatural} {a b : ℕ+} (hb : b ∈ omegaSet s) :
    t = ratMul a b s ↔ ofNat b * t = ofNat a * s := by
  refine ⟨fun h ↦ h ▸ ofNat_mul_ratMul hb, fun h ↦ ?_⟩
  exact ofNat_mul_left_cancel b (h.trans (ofNat_mul_ratMul hb).symm)

/-- Dividing `ratMul a b s` by `a` recovers `divNat s b`. -/
theorem divNat_ratMul_left (a b : ℕ+) (s : Supernatural) :
    divNat (ratMul a b s) a = divNat s b := by
  apply ofNat_mul_left_cancel a
  have ha : a ∈ omegaSet (ratMul a b s) := by
    rw [mem_omegaSet_iff, ratMul_def]
    intro p; rw [Supernatural.mul_apply]; exact le_self_add
  rw [ofNat_mul_divNat ha, ratMul_def]

/-- Scaling by `(k * a, k * b)` agrees with `(a, b)` whenever `k * b ∈ omegaSet s`. -/
theorem ratMul_mul_left {s : Supernatural} (k a b : ℕ+) (hkb : k * b ∈ omegaSet s) :
    ratMul (k * a) (k * b) s = ratMul a b s := by
  have hb : b ∈ omegaSet s := mem_omegaSet_of_dvd (dvd_mul_left b k) hkb
  symm
  rw [eq_ratMul_iff hkb, ofNat_mul, mul_assoc, ofNat_mul, mul_assoc, ofNat_mul_ratMul hb]

/-- A Steinitz number `t = ratMul a b s` with `b ∈ omegaSet s` is natural iff `s` is natural. -/
theorem isNatural_ratMul_iff {s : Supernatural} {a b : ℕ+} (hb : b ∈ omegaSet s) :
    (ratMul a b s).IsNatural ↔ s.IsNatural := by
  have hba : ofNat b * ratMul a b s = ofNat a * s := ofNat_mul_ratMul hb
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases isNatural_def.mp h with ⟨m, hm⟩
    rw [← hm, ← ofNat_mul] at hba
    rcases isNatural_iff.mp (isNatural_ofNat (b * m)) with ⟨hfin, htop⟩
    rw [isNatural_iff]
    refine ⟨hfin.subset fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · rw [mem_support] at hp ⊢
      intro h0
      have heq := congrArg (fun u : Supernatural ↦ u p) hba
      rw [Supernatural.mul_apply, h0] at heq
      have hne : ofNat a p + s p ≠ 0 := by
        intro hsum
        exact hp (add_eq_zero.mp hsum).2
      exact hne heq.symm
    · have heq := congrArg (fun u : Supernatural ↦ u p) hba
      rw [Supernatural.mul_apply, hp, add_top] at heq
      exact htop p heq
  · rcases isNatural_def.mp h with ⟨m, hm⟩
    rw [← hm, ← ofNat_mul] at hba
    rcases isNatural_iff.mp (isNatural_ofNat (a * m)) with ⟨hfin, htop⟩
    rw [isNatural_iff]
    refine ⟨hfin.subset fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · rw [mem_support] at hp ⊢
      intro h0
      have heq := congrArg (fun u : Supernatural ↦ u p) hba
      rw [Supernatural.mul_apply, h0] at heq
      have hne : ratMul a b (ofNat m) p ≠ 0 := by rwa [hm]
      have hsum : ofNat b p + ratMul a b (ofNat m) p ≠ 0 := fun hs ↦ hne (add_eq_zero.mp hs).2
      exact hsum heq
    · have heq := congrArg (fun u : Supernatural ↦ u p) hba
      rw [Supernatural.mul_apply, hm, hp, add_top] at heq
      exact htop p heq.symm

/-- If `∀ p, s p ≠ ⊤`, then every `t = ratMul a b s` with `b ∈ omegaSet s` also has finite prime
exponents. -/
theorem ratMul_ne_top {s : Supernatural} (hs : ∀ p, s p ≠ ⊤) {a b : ℕ+}
    (hb : b ∈ omegaSet s) (p : Nat.Primes) : ratMul a b s p ≠ ⊤ := by
  intro hp
  have heq := congrArg (fun u : Supernatural ↦ u p) (ofNat_mul_ratMul (a := a) hb)
  rw [Supernatural.mul_apply, Supernatural.mul_apply, hp, add_top] at heq
  have ha : ofNat a p ≠ ⊤ := by rw [ofNat_apply]; exact ENat.natCast_ne_top _
  exact (WithTop.add_eq_top.mp heq.symm).elim ha (hs p)

/-- Cancellation of `divNat` in `ratMul` when dividing by a divisor `c ∈ omegaSet (ratMul a b s)`:
setting `d = gcd a c`, `a = d * a'`, `c = d * c'`, we obtain `b * c' ∈ omegaSet s` and
`divNat (ratMul a b s) c = ratMul a' (b * c') s`. -/
theorem divNat_ratMul_eq {s : Supernatural} {a b c : ℕ+} (hb : b ∈ omegaSet s)
    (hc : c ∈ omegaSet (ratMul a b s)) :
    let d : ℕ+ := PNat.gcd a c
    let a' : ℕ+ := ⟨(a : ℕ) / (d : ℕ), Nat.div_pos (Nat.le_of_dvd a.pos
      (PNat.dvd_iff.mp (PNat.gcd_dvd_left a c))) d.pos⟩
    let c' : ℕ+ := ⟨(c : ℕ) / (d : ℕ), Nat.div_pos (Nat.le_of_dvd c.pos
      (PNat.dvd_iff.mp (PNat.gcd_dvd_right a c))) d.pos⟩
    b * c' ∈ omegaSet s ∧ divNat (ratMul a b s) c = ratMul a' (b * c') s := by
  intro d a' c'
  have ha_eq : d * a' = a :=
    PNat.eq (Nat.mul_div_cancel' (PNat.dvd_iff.mp (PNat.gcd_dvd_left a c)))
  have hc_eq : d * c' = c :=
    PNat.eq (Nat.mul_div_cancel' (PNat.dvd_iff.mp (PNat.gcd_dvd_right a c)))
  have hcop : Nat.Coprime (a' : ℕ) (c' : ℕ) :=
    Nat.coprime_div_gcd_div_gcd (PNat.gcd a c).pos
  have hc'_le : ofNat c' ≤ ofNat a' * divNat s b := by
    have h1 : ofNat d * ofNat c' ≤ ofNat d * (ofNat a' * divNat s b) := by
      rw [← ofNat_mul, hc_eq, ← mul_assoc, ← ofNat_mul, ha_eq]
      exact hc
    intro p
    have hp := le_iff.mp h1 p
    rw [Supernatural.mul_apply, Supernatural.mul_apply] at hp
    have hd_ne : ofNat d p ≠ ⊤ := by rw [ofNat_apply]; exact ENat.natCast_ne_top _
    exact (ENat.add_le_add_iff_left hd_ne).mp hp
  have hc'_omega : c' ∈ omegaSet (divNat s b) := by
    rw [mem_omegaSet_iff]
    intro p
    by_cases hdiv : (p : ℕ) ∣ (c' : ℕ)
    · have hndiv : ¬ (p : ℕ) ∣ (a' : ℕ) := fun ha_div ↦
        p.2.not_dvd_one (hcop.symm ▸ Nat.dvd_gcd hdiv ha_div)
      have ha0 : ofNat a' p = 0 := by
        rw [ofNat_apply_eq_factorization, Nat.factorization_eq_zero_of_not_dvd hndiv, Nat.cast_zero]
      have hp := le_iff.mp hc'_le p
      rwa [Supernatural.mul_apply, ha0, zero_add] at hp
    · rw [ofNat_apply_eq_factorization, Nat.factorization_eq_zero_of_not_dvd hdiv, Nat.cast_zero]
      exact bot_le
  have hbc' : b * c' ∈ omegaSet s := (mem_omegaSet_divNat_iff hb).mp hc'_omega
  refine ⟨hbc', ?_⟩
  apply ofNat_mul_left_cancel c
  have hco : c ∈ omegaSet (ratMul a b s) := hc
  rw [ofNat_mul_divNat hco]
  apply ofNat_mul_left_cancel b
  calc
    ofNat b * ratMul a b s
      = ofNat a * s := ofNat_mul_ratMul hb
    _ = ofNat d * (ofNat a' * s) := by rw [← ha_eq, ofNat_mul, mul_assoc]
    _ = ofNat d * (ofNat (b * c') * ratMul a' (b * c') s) := by
          rw [ofNat_mul_ratMul hbc']
    _ = ofNat d * ((ofNat b * ofNat c') * ratMul a' (b * c') s) := by rw [ofNat_mul]
    _ = ofNat b * ((ofNat d * ofNat c') * ratMul a' (b * c') s) := by
          simp only [mul_assoc, mul_left_comm (ofNat d) (ofNat b)]
    _ = ofNat b * (ofNat c * ratMul a' (b * c') s) := by rw [← ofNat_mul, hc_eq]

end SupernaturalArithmetic

section SaturatedDefs

/-- Finite divisibility `s₁ ∣_fin s₂`: there exists `b ∈ Ω(s₂)` such that `ofNat b * s₁ = s₂`. -/
@[expose] def FinDivides (s₁ s₂ : Supernatural) : Prop :=
  ∃ b ∈ omegaSet s₂, ofNat b * s₁ = s₂

/-- Definitional unfolding of `FinDivides`. -/
theorem finDivides_def (s₁ s₂ : Supernatural) :
    FinDivides s₁ s₂ = ∃ b ∈ omegaSet s₂, ofNat b * s₁ = s₂ := rfl

/-- Characterization of `FinDivides`: `s₁ = divNat s₂ b` for some `b ∈ omegaSet s₂`. -/
@[simp] theorem finDivides_iff {s₁ s₂ : Supernatural} :
    FinDivides s₁ s₂ ↔ ∃ b ∈ omegaSet s₂, s₁ = divNat s₂ b := by
  refine ⟨fun ⟨b, hb, h⟩ ↦ ⟨b, hb, (eq_divNat_iff hb).mpr h⟩,
    fun ⟨b, hb, h⟩ ↦ ⟨b, hb, (eq_divNat_iff hb).mp h⟩⟩

/-- Reflexivity of `FinDivides`. -/
theorem finDivides_refl (s : Supernatural) : FinDivides s s :=
  ⟨1, one_mem_omegaSet s, by rw [ofNat_one, one_mul]⟩

/-- Rational connectedness of two Steinitz numbers `s₁, s₂`: `ofNat b * s₂ = ofNat a * s₁` for some
`a, b : ℕ+`. -/
@[expose] def RationallyConnected (s₁ s₂ : Supernatural) : Prop :=
  ∃ a b : ℕ+, ofNat b * s₂ = ofNat a * s₁

/-- Definitional unfolding of `RationallyConnected`. -/
theorem rationallyConnected_def (s₁ s₂ : Supernatural) :
    RationallyConnected s₁ s₂ = ∃ a b : ℕ+, ofNat b * s₂ = ofNat a * s₁ := rfl

/-- Characterization of `RationallyConnected` using `divNat` and `ratMul`: there exist coprime
`a, b : ℕ+` with `b ∈ omegaSet s₁` and `s₂ = ratMul a b s₁`. -/
theorem rationallyConnected_iff_reduced {s₁ s₂ : Supernatural} :
    RationallyConnected s₁ s₂ ↔
      ∃ a b : ℕ+, Nat.Coprime (a : ℕ) (b : ℕ) ∧ b ∈ omegaSet s₁ ∧ s₂ = ratMul a b s₁ := by
  refine ⟨fun ⟨a, b, hab⟩ ↦ ?_, fun ⟨a, b, _, hb, h⟩ ↦ ⟨a, b, (eq_ratMul_iff hb).mp h⟩⟩
  let g : ℕ+ := PNat.gcd a b
  let a' : ℕ+ := ⟨(a : ℕ) / (g : ℕ), Nat.div_pos (Nat.le_of_dvd a.pos
    (PNat.dvd_iff.mp (PNat.gcd_dvd_left a b))) g.pos⟩
  let b' : ℕ+ := ⟨(b : ℕ) / (g : ℕ), Nat.div_pos (Nat.le_of_dvd b.pos
    (PNat.dvd_iff.mp (PNat.gcd_dvd_right a b))) g.pos⟩
  have ha_eq : g * a' = a :=
    PNat.eq (Nat.mul_div_cancel' (PNat.dvd_iff.mp (PNat.gcd_dvd_left a b)))
  have hb_eq : g * b' = b :=
    PNat.eq (Nat.mul_div_cancel' (PNat.dvd_iff.mp (PNat.gcd_dvd_right a b)))
  have hcop : Nat.Coprime (a' : ℕ) (b' : ℕ) :=
    Nat.coprime_div_gcd_div_gcd (PNat.gcd a b).pos
  have hred : ofNat b' * s₂ = ofNat a' * s₁ := by
    apply ofNat_mul_left_cancel g
    rw [← mul_assoc, ← ofNat_mul, hb_eq, ← mul_assoc, ← ofNat_mul, ha_eq]
    exact hab
  have hb'_mem : b' ∈ omegaSet s₁ := by
    rw [mem_omegaSet_iff]
    intro p
    by_cases hdiv : (p : ℕ) ∣ (b' : ℕ)
    · have hndiv : ¬ (p : ℕ) ∣ (a' : ℕ) := fun ha_div ↦
        p.2.not_dvd_one (hcop ▸ Nat.dvd_gcd ha_div hdiv)
      have ha0 : ofNat a' p = 0 := by
        rw [ofNat_apply_eq_factorization, Nat.factorization_eq_zero_of_not_dvd hndiv, Nat.cast_zero]
      have hp := congrArg (fun u : Supernatural ↦ u p) hred
      rw [Supernatural.mul_apply, Supernatural.mul_apply, ha0, zero_add] at hp
      rw [← hp]
      exact le_self_add
    · rw [ofNat_apply_eq_factorization, Nat.factorization_eq_zero_of_not_dvd hdiv, Nat.cast_zero]
      exact bot_le
  exact ⟨a', b', hcop, hb'_mem, (eq_ratMul_iff hb'_mem).mpr hred⟩

/-- Reflexivity of `RationallyConnected`. -/
theorem rationallyConnected_refl (s : Supernatural) : RationallyConnected s s :=
  ⟨1, 1, rfl⟩

/-- Symmetry of `RationallyConnected`. -/
theorem rationallyConnected_symm {s₁ s₂ : Supernatural} (h : RationallyConnected s₁ s₂) :
    RationallyConnected s₂ s₁ := by
  rcases h with ⟨a, b, hab⟩
  exact ⟨b, a, hab.symm⟩

/-- Transitivity of `RationallyConnected`. -/
theorem rationallyConnected_trans {s₁ s₂ s₃ : Supernatural}
    (h₁₂ : RationallyConnected s₁ s₂) (h₂₃ : RationallyConnected s₂ s₃) :
    RationallyConnected s₁ s₃ := by
  rcases h₁₂ with ⟨a₁, b₁, hab₁⟩
  rcases h₂₃ with ⟨a₂, b₂, hab₂⟩
  refine ⟨a₂ * a₁, b₂ * b₁, ?_⟩
  rw [ofNat_mul, mul_assoc, mul_left_comm (ofNat b₂), hab₂, ← mul_assoc,
    mul_comm (ofNat b₁), mul_assoc, hab₁, ← mul_assoc, ← ofNat_mul]

/-- A subset `S ⊆ Supernatural` is **saturated** if it is nonempty and satisfies:
(1) any two elements of `S` are rationally connected;
(2) `S` is downward closed under finite divisibility `FinDivides`;
(3) whenever `s ∈ S` and `ofNat n * s ∈ S` (`n : ℕ+`), `ofNat i * s ∈ S` for all `1 ≤ i ≤ n`. -/
@[expose] def IsSaturated (S : Set Supernatural) : Prop :=
  S.Nonempty ∧
    (∀ s₁ ∈ S, ∀ s₂ ∈ S, RationallyConnected s₁ s₂) ∧
    (∀ s₁ s₂ : Supernatural, s₂ ∈ S → FinDivides s₁ s₂ → s₁ ∈ S) ∧
    (∀ s ∈ S, ∀ n : ℕ+, ofNat n * s ∈ S → ∀ i : ℕ+, i ≤ n → ofNat i * s ∈ S)

/-- Definitional unfolding of `IsSaturated`. -/
theorem isSaturated_def (S : Set Supernatural) :
    IsSaturated S =
      (S.Nonempty ∧
        (∀ s₁ ∈ S, ∀ s₂ ∈ S, RationallyConnected s₁ s₂) ∧
        (∀ s₁ s₂ : Supernatural, s₂ ∈ S → FinDivides s₁ s₂ → s₁ ∈ S) ∧
        (∀ s ∈ S, ∀ n : ℕ+, ofNat n * s ∈ S → ∀ i : ℕ+, i ≤ n → ofNat i * s ∈ S)) := rfl

/-- Characterization of `IsSaturated`. -/
@[simp] theorem isSaturated_iff {S : Set Supernatural} :
    IsSaturated S ↔
      S.Nonempty ∧
        (∀ s₁ ∈ S, ∀ s₂ ∈ S, RationallyConnected s₁ s₂) ∧
        (∀ s₁ s₂ : Supernatural, s₂ ∈ S → FinDivides s₁ s₂ → s₁ ∈ S) ∧
        (∀ s ∈ S, ∀ n : ℕ+, ofNat n * s ∈ S → ∀ i : ℕ+, i ≤ n → ofNat i * s ∈ S) := Iff.rfl

/-- Finite natural interval `{1, 2, ..., n}` embedded in `Supernatural`. -/
@[expose] def natIntervalSet (n : ℕ+) : Set Supernatural :=
  { s : Supernatural | ∃ k : ℕ+, k ≤ n ∧ s = ofNat k }

/-- Definitional unfolding of `natIntervalSet`. -/
theorem natIntervalSet_def (n : ℕ+) :
    natIntervalSet n = { s : Supernatural | ∃ k : ℕ+, k ≤ n ∧ s = ofNat k } := rfl

/-- Membership characterization for `natIntervalSet`. -/
@[simp] theorem mem_natIntervalSet_iff {n : ℕ+} {s : Supernatural} :
    s ∈ natIntervalSet n ↔ ∃ k : ℕ+, k ≤ n ∧ s = ofNat k := Iff.rfl

/-- The set `ℕ` of all positive integers embedded in `Supernatural`. -/
@[expose] def natSet : Set Supernatural :=
  { s : Supernatural | s.IsNatural }

/-- Definitional unfolding of `natSet`. -/
theorem natSet_def : natSet = { s : Supernatural | s.IsNatural } := rfl

/-- Membership characterization for `natSet`. -/
@[simp] theorem mem_natSet_iff {s : Supernatural} :
    s ∈ natSet ↔ s.IsNatural := Iff.rfl

/-- The infinite-type saturated set `S(∞, s) = { (a / b) * s | a ∈ ℕ+, b ∈ Ω(s) }`. -/
@[expose] def satInftySet (s : Supernatural) : Set Supernatural :=
  { t : Supernatural | ∃ a b : ℕ+, b ∈ omegaSet s ∧ t = ratMul a b s }

/-- Definitional unfolding of `satInftySet`. -/
theorem satInftySet_def (s : Supernatural) :
    satInftySet s = { t : Supernatural | ∃ a b : ℕ+, b ∈ omegaSet s ∧ t = ratMul a b s } := rfl

/-- Membership characterization for `satInftySet`. -/
@[simp] theorem mem_satInftySet_iff {s t : Supernatural} :
    t ∈ satInftySet s ↔ ∃ a b : ℕ+, b ∈ omegaSet s ∧ t = ratMul a b s := Iff.rfl

/-- `satInftySet s` coincides with the rational connectedness class of `s`. -/
theorem mem_satInftySet_iff_rationallyConnected {s t : Supernatural} :
    t ∈ satInftySet s ↔ RationallyConnected s t := by
  refine ⟨fun ⟨a, b, hb, h⟩ ↦ ⟨a, b, (eq_ratMul_iff hb).mp h⟩, fun h ↦ ?_⟩
  rcases rationallyConnected_iff_reduced.mp h with ⟨a, b, _, hb, ht⟩
  exact ⟨a, b, hb, ht⟩

/-- The closed-bound saturated set `S(r, s) = { (a / b) * s | a, b ∈ ℕ+, b ∈ Ω(s), a ≤ r b }`. -/
@[expose] def satClosedSet (r : ℝ) (s : Supernatural) : Set Supernatural :=
  { t : Supernatural | ∃ a b : ℕ+, b ∈ omegaSet s ∧ ((a : ℕ) : ℝ) ≤ r * (b : ℕ) ∧
    t = ratMul a b s }

/-- Definitional unfolding of `satClosedSet`. -/
theorem satClosedSet_def (r : ℝ) (s : Supernatural) :
    satClosedSet r s = { t : Supernatural |
      ∃ a b : ℕ+, b ∈ omegaSet s ∧ ((a : ℕ) : ℝ) ≤ r * (b : ℕ) ∧ t = ratMul a b s } := rfl

/-- Membership characterization for `satClosedSet`. -/
@[simp] theorem mem_satClosedSet_iff {r : ℝ} {s t : Supernatural} :
    t ∈ satClosedSet r s ↔
      ∃ a b : ℕ+, b ∈ omegaSet s ∧ ((a : ℕ) : ℝ) ≤ r * (b : ℕ) ∧ t = ratMul a b s := Iff.rfl

/-- The strict-bound saturated set `S⁺(r, s) = { (a / b) * s | a, b ∈ ℕ+, b ∈ Ω(s), a < r b }`. -/
@[expose] def satOpenSet (r : ℝ) (s : Supernatural) : Set Supernatural :=
  { t : Supernatural | ∃ a b : ℕ+, b ∈ omegaSet s ∧ ((a : ℕ) : ℝ) < r * (b : ℕ) ∧
    t = ratMul a b s }

/-- Definitional unfolding of `satOpenSet`. -/
theorem satOpenSet_def (r : ℝ) (s : Supernatural) :
    satOpenSet r s = { t : Supernatural |
      ∃ a b : ℕ+, b ∈ omegaSet s ∧ ((a : ℕ) : ℝ) < r * (b : ℕ) ∧ t = ratMul a b s } := rfl

/-- Membership characterization for `satOpenSet`. -/
@[simp] theorem mem_satOpenSet_iff {r : ℝ} {s t : Supernatural} :
    t ∈ satOpenSet r s ↔
      ∃ a b : ℕ+, b ∈ omegaSet s ∧ ((a : ℕ) : ℝ) < r * (b : ℕ) ∧ t = ratMul a b s := Iff.rfl

end SaturatedDefs

section MultiplicityBounds

/-- The multiplicity bound `r_s(b) = sup { i ≥ 1 | i * (s / b) ∈ S }` in `ℕ∞`. -/
@[expose] noncomputable def multBound (S : Set Supernatural) (s : Supernatural) (b : ℕ+) : ℕ∞ :=
  ⨆ (i : ℕ+) (_ : ofNat i * divNat s b ∈ S), ((i : ℕ) : ℕ∞)

/-- Definitional unfolding of `multBound`. -/
theorem multBound_def (S : Set Supernatural) (s : Supernatural) (b : ℕ+) :
    multBound S s b =
      ⨆ (i : ℕ+) (_ : ofNat i * divNat s b ∈ S), ((i : ℕ) : ℕ∞) := rfl

/-- Natural-number value of `multBound S s b` when finite. -/
@[expose] noncomputable def multBoundNat (S : Set Supernatural) (s : Supernatural) (b : ℕ+) : ℕ :=
  (multBound S s b).toNat

/-- Definitional unfolding of `multBoundNat`. -/
theorem multBoundNat_def (S : Set Supernatural) (s : Supernatural) (b : ℕ+) :
    multBoundNat S s b = (multBound S s b).toNat := rfl

/-- A saturated set `S` is of **infinite type** if there exist `s₀ ∈ S` and `b₀ ∈ Ω(s₀)` with
`multBound S s₀ b₀ = ⊤`. -/
@[expose] def IsInfiniteType (S : Set Supernatural) : Prop :=
  ∃ s₀ ∈ S, ∃ b₀ ∈ omegaSet s₀, multBound S s₀ b₀ = ⊤

/-- Definitional unfolding of `IsInfiniteType`. -/
theorem isInfiniteType_def (S : Set Supernatural) :
    IsInfiniteType S = ∃ s₀ ∈ S, ∃ b₀ ∈ omegaSet s₀, multBound S s₀ b₀ = ⊤ := rfl

/-- Characterization of `IsInfiniteType`. -/
@[simp] theorem isInfiniteType_iff {S : Set Supernatural} :
    IsInfiniteType S ↔ ∃ s₀ ∈ S, ∃ b₀ ∈ omegaSet s₀, multBound S s₀ b₀ = ⊤ := Iff.rfl

/-- A saturated set `S` is of **finite type** if for all `s ∈ S` and `b ∈ Ω(s)`,
`multBound S s b ≠ ⊤`. -/
@[expose] def IsFiniteType (S : Set Supernatural) : Prop :=
  ∀ s ∈ S, ∀ b ∈ omegaSet s, multBound S s b ≠ ⊤

/-- Definitional unfolding of `IsFiniteType`. -/
theorem isFiniteType_def (S : Set Supernatural) :
    IsFiniteType S = ∀ s ∈ S, ∀ b ∈ omegaSet s, multBound S s b ≠ ⊤ := rfl

/-- `IsFiniteType S ↔ ¬ IsInfiniteType S`. -/
@[simp] theorem isFiniteType_iff_not_isInfiniteType {S : Set Supernatural} :
    IsFiniteType S ↔ ¬ IsInfiniteType S := by
  rw [isFiniteType_def, isInfiniteType_def]
  push Not
  rfl

end MultiplicityBounds

section AlgebraSpectrum

/-- The **spectrum** `Spec(A)` of a (possibly non-unital) locally matrix `F`-algebra `A`,
consisting of the Steinitz numbers `Algebra.steinitzNumber F he.Corner` of all nonzero idempotent
corners `he.Corner` of `A`. -/
@[expose] def spec (F A : Type*) [Field F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] : Set Supernatural :=
  { s : Supernatural | ∃ (e : A) (he : IsIdempotentElem e), e ≠ 0 ∧
    Algebra.steinitzNumber F he.Corner = s }

/-- Definitional unfolding of `spec`. -/
theorem spec_def (F A : Type*) [Field F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] :
    spec F A = { s : Supernatural | ∃ (e : A) (he : IsIdempotentElem e), e ≠ 0 ∧
      Algebra.steinitzNumber F he.Corner = s } := rfl

/-- Membership characterization for `spec F A`. -/
@[simp] theorem mem_spec_iff {F A : Type*} [Field F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] {s : Supernatural} :
    s ∈ spec F A ↔ ∃ (e : A) (he : IsIdempotentElem e), e ≠ 0 ∧
      Algebra.steinitzNumber F he.Corner = s := Iff.rfl

/-- Idempotent order `f ≤ e` (`e ≥ f` iff `f ∈ e A e`, equivalently `e * f = f ∧ f * e = f`). -/
@[expose] def idemLe {A : Type*} [Mul A] (f e : A) : Prop :=
  e * f = f ∧ f * e = f

/-- Definitional unfolding of `idemLe`. -/
theorem idemLe_def {A : Type*} [Mul A] (f e : A) :
    idemLe f e = (e * f = f ∧ f * e = f) := rfl

/-- Characterization of `idemLe f e` via `Subsemigroup.corner e`. -/
@[simp] theorem idemLe_iff_mem_corner {A : Type*} [Semigroup A] {f e : A}
    (he : IsIdempotentElem e) :
    idemLe f e ↔ f ∈ Subsemigroup.corner e :=
  (Subsemigroup.mem_corner_iff he).symm

/-- Strict idempotent order `f < e` (`f ≤ e` and `f ≠ e`). -/
@[expose] def idemLt {A : Type*} [Mul A] (f e : A) : Prop :=
  idemLe f e ∧ f ≠ e

/-- Definitional unfolding of `idemLt`. -/
theorem idemLt_def {A : Type*} [Mul A] (f e : A) :
    idemLt f e = (idemLe f e ∧ f ≠ e) := rfl

/-- A non-unital subalgebra `C` of `A` is an **approximative corner** of `A` if it is the union
of an increasing chain of corners `e_0 A e_0 ⊆ e_1 A e_1 ⊆ ⋯` with `e_i ≠ 0`. -/
@[expose] def IsApproximativeCorner {F A : Type*} [Field F] [NonUnitalRing A] [Module F A]
    (C : NonUnitalSubalgebra F A) : Prop :=
  ∃ e : ℕ → A, (∀ i, IsIdempotentElem (e i)) ∧ (∀ i, e i ≠ 0) ∧
    (∀ i, (Subsemigroup.corner (e i) : Set A) ⊆ Subsemigroup.corner (e (i + 1))) ∧
    (C : Set A) = ⋃ i : ℕ, (Subsemigroup.corner (e i) : Set A)

/-- Definitional unfolding of `IsApproximativeCorner`. -/
theorem isApproximativeCorner_def {F A : Type*} [Field F] [NonUnitalRing A] [Module F A]
    (C : NonUnitalSubalgebra F A) :
    IsApproximativeCorner C =
      (∃ e : ℕ → A, (∀ i, IsIdempotentElem (e i)) ∧ (∀ i, e i ≠ 0) ∧
        (∀ i, (Subsemigroup.corner (e i) : Set A) ⊆ Subsemigroup.corner (e (i + 1))) ∧
        (C : Set A) = ⋃ i : ℕ, (Subsemigroup.corner (e i) : Set A)) := rfl

/-- Characterization of `IsApproximativeCorner`. -/
@[simp] theorem isApproximativeCorner_iff {F A : Type*} [Field F] [NonUnitalRing A] [Module F A]
    {C : NonUnitalSubalgebra F A} :
    IsApproximativeCorner C ↔
      ∃ e : ℕ → A, (∀ i, IsIdempotentElem (e i)) ∧ (∀ i, e i ≠ 0) ∧
        (∀ i, (Subsemigroup.corner (e i) : Set A) ⊆ Subsemigroup.corner (e (i + 1))) ∧
        (C : Set A) = ⋃ i : ℕ, (Subsemigroup.corner (e i) : Set A) := Iff.rfl

end AlgebraSpectrum

end Papers.arxiv_2011_08264
